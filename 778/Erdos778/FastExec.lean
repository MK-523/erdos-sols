import Init

/-! Native verifier for the K₁₀ certificate. This module deliberately only
imports Init. The K₄ and K₅ tables are supplied by the caller. -/
namespace Erdos778.Exec

def full : Nat := 2^45 - 1

def free (r b i : Nat) : Bool := decide (i < 45) && !((r ||| b).testBit i)
def claim (m i : Nat) : Nat := m ||| (1 <<< i)

def hasFour (fours : Array Nat) (b j : Nat) : Bool :=
  match fours[j]? with
  | none => false
  | some t => decide (t &&& b = t)

@[inline] def vertexImage (p i : Nat) : Nat := ((p.toUInt64 >>> (4*i.toUInt64)) &&& 15).toNat

@[specialize] private def scatter (f : Nat → Nat) (m : UInt64) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | i+1, acc =>
    scatter f m i (if (1 &&& (m >>> i.toUInt64)).toNat != 0
      then acc ||| (1 <<< (f i).toUInt64) else acc)

def validPerm (p : Nat) : Bool :=
  (scatter (vertexImage p) 1023 10 0).toNat == 1023

@[inline] private def blockStart (j : Nat) : Nat := ((j.toUInt64 * (j.toUInt64-1)) >>> 1).toNat

@[inline] private def high (i : Nat) : Fin 10 :=
  if i < 10 then
    if i < 3 then (if i = 0 then 1 else 2)
    else (if i < 6 then 3 else 4)
  else if i < 21 then (if i < 15 then 5 else 6)
  else if i < 28 then 7 else (if i < 36 then 8 else 9)

@[inline] private def low (i : Nat) : Fin 10 :=
  ⟨(i - blockStart (high i).val) % 10, Nat.mod_lt _ (by decide)⟩

@[inline] private def address (x y : Nat) : Nat :=
  if x < y then blockStart y + x else blockStart x + y

@[inline] private def edgeImage (p i : Nat) : Nat :=
  address (vertexImage p (low i)) (vertexImage p (high i))

def relabel (p r : Nat) : Nat := (scatter (edgeImage p) r.toUInt64 45 0).toNat

@[inline] private def peel (m : Nat) : Nat := m % (1 <<< m.log2)

private theorem peel_lt {m : Nat} (hm : m ≠ 0) : peel m < m := by
  have h : 2 ^ m.log2 ≤ m := by
    cases Nat.lt_or_ge m (2 ^ m.log2) with
    | inl h => exact False.elim ((Nat.lt_irrefl _) ((Nat.log2_lt hm).mpr h))
    | inr h => exact h
  rw [peel, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) h

private def sweep (m k : Nat) (g : Array Nat) : Nat × Array Nat :=
  if _h : m = 0 then (1 <<< k, g)
  else
    let p := sweep (peel m) (k-1) g
    (p.1,p.2.modify m.log2 (· + p.1))
termination_by m
decreasing_by exact peel_lt _h

@[inline] private def freeMask (r b : Nat) := full ^^^ (r ||| b)

@[inline] private def addTarget (b f : Nat) (p : Nat × Array Nat) (t : Nat) : Nat × Array Nat :=
  if t &&& b = 0 then
    let q := sweep (t &&& f) 10 p.2
    (p.1 + q.1, q.2)
  else p

/-- Total scaled red potential and an exposure at every free index. -/
def stats (fiveMasks : List Nat) (r b : Nat) : Nat × Array Nat :=
  fiveMasks.foldl (addTarget b (freeMask r b)) (0, Array.replicate 45 0)

/-- Maximum of the gain array. -/
def maxGain (g : Array Nat) : Nat := g.foldl max 0

def positions : List Nat := List.range 45

def alive (r b : Nat) := positions.any (free r b)

def best (g : Array Nat) : Nat :=
  positions.foldl (fun k j => if g[k]?.getD 0 < g[j]?.getD 0 then j else k) 0

/-- Alice to move once Bob has his K4. -/
def guard5 (fiveMasks : List Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k+1, r, b =>
    let w := stats fiveMasks r b
    decide (w.1 + maxGain w.2 < 1024) ||
    (alive r b && positions.all fun i =>
      !free r b i || decide (w.1 + w.2[i]?.getD 0 < 1024) ||
      let a := claim r i
      let j := best (stats fiveMasks a b).2
      free a b j && guard5 fiveMasks k a (claim b j))

@[inline] def digit (a : ByteArray) (i : Nat) : Nat := (a[i]?.getD 0).toNat - 48

def read (a : ByteArray) (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => digit a i ||| (read a (i+1) k <<< 6)

def count (a : ByteArray) := read a 8 5
def start (k : Nat) := 13+156*k
def reds (a : ByteArray) (k : Nat) := read a (start k) 8
def blues (a : ByteArray) (k : Nat) := read a (start k+8) 8
def jump (a : ByteArray) (k : Nat) := 13+156*count a + read a (start k+16) 5

def atRow (a : ByteArray) (k r b : Nat) : Bool :=
  decide (k < count a) && decide (reds a k = r) && decide (blues a k = b)

def finish (fours : Array Nat) (fiveMasks : List Nat) (r b j : Nat) : Bool := hasFour fours b j && guard5 fiveMasks 23 r b

def follow (fours : Array Nat) (fiveMasks : List Nat) (a : ByteArray) (j p r b : Nat) : Bool :=
  validPerm p &&
    let rr := relabel p r
    let bb := relabel p b
    if j < 2^29 then atRow a j rr bb
    else finish fours fiveMasks rr bb (j - 2^29)

def answer (fours : Array Nat) (fiveMasks : List Nat) (a : ByteArray) (pos aux r b : Nat) : Bool :=
  let x := digit a pos
  free r b x &&
    let h := read a (pos+1) 2
    let c := claim b x
    if h < 210 then finish fours fiveMasks r c h
    else
      let off := aux+12*(h-210)
      follow fours fiveMasks a (read a off 5) (read a (off+5) 7) r c

def verifyRow (fours : Array Nat) (fiveMasks : List Nat) (a : ByteArray) (k : Nat) : Bool :=
  let r := reds a k
  let b := blues a k
  let base := start k+21
  let aux := jump a k
  decide (r &&& b = 0) && alive r b &&
    positions.all (fun i => !free r b i || answer fours fiveMasks a (base+3*i) aux (claim r i) b)

def verifyOpening (fours : Array Nat) (fiveMasks : List Nat) (a : ByteArray) (r b : Nat) : Bool :=
  let x := digit a 0
  free r b x && validPerm (read a 1 7) &&
    atRow a 0 (relabel (read a 1 7) r) (relabel (read a 1 7) (claim b x)) &&
    (List.range (count a)).all (verifyRow fours fiveMasks a)

end Erdos778.Exec
