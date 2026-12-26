import Interface
import Quotient

/-! Splitting a cycle into three residue classes. The index 3i+r denotes
residue r of cycle i. -/
namespace E552
open PowerTrace

namespace Split93

variable {G : Rows} {u : W} {ν : Nat → Nat} {v : Nat → Int → Nat}

def triple (i : Nat) : W := [3*i, 3*i+1, 3*i+2]
def inds (u : W) := u.flatMap triple

def positions (q r : Nat) : W := (List.range q).map fun k => r + k*3

def group (ν : Nat → Nat) (v : Nat → Int → Nat) (i : Nat) : W :=
  (positions (ν (i/3) / 3) (i%3)).map (fun a : Nat => v (i/3) a)

def matrix (G : Rows) (ν : Nat → Nat) (v : Nat → Int → Nat) : Matrix :=
  fun i j => overlap (group ν v j) (G (v (i/3) ↑(i%3)))

theorem mem_inds {i : Nat} : i ∈ inds u ↔ i/3 ∈ u := by
  unfold inds
  constructor
  · intro h
    obtain ⟨j, hj, ht⟩ := List.mem_flatMap.mp h
    simp [triple] at ht
    rw [show i / 3 = j by omega]
    exact hj
  · intro h
    apply List.mem_flatMap.mpr
    refine ⟨i/3, h, ?_⟩
    simp [triple]
    omega

theorem clean_inds (nd : u.Nodup) : (inds u).Nodup := by
  induction u with
  | nil => simp [inds]
  | cons i us ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    change (triple i ++ inds us).Nodup
    apply List.nodup_append.mpr
    refine ⟨?_, ih tail, ?_⟩
    · simp [triple]
    · intro a ha b hb e
      simp [triple] at ha
      have here := mem_inds.mp hb
      rw [show b/3 = i by omega] at here
      contradiction

private theorem regroup (xs ys zs as' bs cs : W) :
    ((xs ++ as') ++ ((ys ++ bs) ++ (zs ++ cs))).Perm
      ((xs ++ (ys ++ zs)) ++ (as' ++ (bs ++ cs))) := by
  simp only [List.append_assoc]
  apply List.Perm.append_left
  refine (List.perm_append_comm_assoc as' ys _).trans ?_
  apply List.Perm.append_left
  simpa only [List.append_assoc] using List.perm_append_comm_assoc (as' ++ bs) zs cs

theorem splitPerm (q : Nat) :
    (positions q 0 ++ (positions q 1 ++ positions q 2)).Perm (List.range (q * 3)) := by
  induction q with
  | zero => exact .rfl
  | succ q ih =>
    have pos (r : Nat) : positions (q+1) r = positions q r ++ [q*3+r] := by
      simp [positions, List.range_succ, Nat.add_comm r (q*3)]
    rw [pos, pos, pos, Nat.succ_mul, List.range_add]
    refine (regroup _ _ _ _ _ _).trans ?_
    exact ih.append (List.Perm.refl [q*3+0,q*3+1,q*3+2])

theorem groupPerm (ν : Nat → Nat) (v : Nat → Int → Nat) (j : Nat) (dv : 3 ∣ ν j) :
    (group ν v (3*j) ++ (group ν v (3*j+1) ++ group ν v (3*j+2))).Perm
      (cell v ν j) := by
  have eq : ν j / 3 * 3 = ν j := by omega
  have p := (splitPerm (ν j / 3)).map (fun a => v j (a : Nat))
  rw [eq, List.map_append, List.map_append] at p
  unfold group cell
  rw [show 3*j/3 = j by omega, show (3*j+1)/3 = j by omega, show (3*j+2)/3 = j by omega,
    show 3*j%3 = 0 by omega, show (3*j+1)%3 = 1 by omega, show (3*j+2)%3 = 2 by omega]
  exact p

theorem globalPerm (dv : ∀ i ∈ u, 3 ∣ ν i) :
    ((inds u).flatMap (group ν v)).Perm (u.flatMap (cell v ν)) := by
  induction u with
  | nil => exact .rfl
  | cons i us ih =>
    change ((triple i ++ inds us).flatMap _).Perm (cell v ν i ++ us.flatMap _)
    rw [List.flatMap_append]
    apply List.Perm.append
    · simpa only [triple, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
        groupPerm ν v i (dv i (by simp))
    · exact ih (fun j hj => dv j (List.mem_cons.mpr (.inr hj)))

theorem mem_group {i x : Nat} (d : 3 ∣ ν (i/3)) :
    x ∈ group ν v i ↔ ∃ t : Nat, t < ν (i/3) ∧ t%3 = i%3 ∧ v (i/3) t = x := by
  unfold group positions
  constructor
  · intro hx
    obtain ⟨a, ha, hx⟩ := List.mem_map.mp hx
    obtain ⟨k, hk, ha⟩ := List.mem_map.mp ha
    have bound := List.mem_range.mp hk
    exact ⟨a, by omega, by omega, hx⟩
  · rintro ⟨t, ht, he, hx⟩
    exact List.mem_map.mpr ⟨t, List.mem_map.mpr
      ⟨t/3, List.mem_range.mpr (by omega), by omega⟩, hx⟩

theorem sample (c : Cycles93 G u ν v) {i : Nat} (hi : i ∈ inds u) :
    v (i/3) ↑(i%3) ∈ group ν v i := by
  have lo := c.lower _ (mem_inds.mp hi)
  unfold group positions
  exact List.mem_map.mpr ⟨i%3, List.mem_map.mpr
    ⟨0, List.mem_range.mpr (by omega), by simp⟩, rfl⟩

theorem partition (c : Cycles93 G u ν v) (dv : ∀ i ∈ u, 3 ∣ ν i) :
    Partition93 (inds u) (group ν v) := by
  refine ⟨clean_inds c.nd, ?_, (globalPerm dv).trans c.cover⟩
  intro i hi
  exact List.ne_nil_of_mem (sample c hi)

/-- Counting neighbors by summing indicator entries at step three. -/
theorem classOverlap (G : Rows) (ν : Nat → Nat) (v : Nat → Int → Nat) (k t j : Nat) :
    overlap (group ν v j) (G (v k t)) =
      WaveBlock.classSum (waveBit G v k (j/3)) 3 (ν (j/3)/3) t (j%3) := by
  unfold group positions WaveBlock.classSum
  rw [List.map_map]
  induction List.range (ν (j/3)/3) with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : v (j/3) ↑(j%3 + a*3) ∈ G (v k t)
    · simp only [overlap, List.map_cons, List.sum_cons, List.filter_cons, Function.comp_apply,
        waveBit, blockBit, h, decide_true, if_true, List.length_cons] at *
      omega
    · simp only [overlap, List.map_cons, List.sum_cons, List.filter_cons, Function.comp_apply,
        waveBit, blockBit, h, decide_false, if_false, Bool.false_eq_true, Nat.zero_add] at *
      exact ih

theorem counts
    (b : ∀ i ∈ u, ∀ j ∈ u, WaveBlock (ν i) (ν j) (waveBit G v i j))
    (dv : ∀ i ∈ u, 3 ∣ ν i) :
    Counts G (inds u) (group ν v) (matrix G ν v) := by
  intro i hi x hx j hj
  have ki := mem_inds.mp hi
  have kj := mem_inds.mp hj
  obtain ⟨t, _, ht, rfl⟩ := (mem_group (dv _ ki)).mp hx
  unfold matrix
  rw [classOverlap, classOverlap]
  have d := dv _ kj
  exact (b _ ki _ kj).classCounts (by decide) (by omega) (by omega) _

/-- The sum over all fine indices can be grouped in triples. -/
theorem total_inds (u : W) (f : Nat → Nat) :
    total (inds u) f = total u (fun i => f (3*i) + f (3*i+1) + f (3*i+2)) := by
  induction u with
  | nil => rfl
  | cons i us ih =>
    change f (3*i) + (f (3*i+1) + (f (3*i+2) + total (inds us) f)) =
      _ + total us _
    simp only [ih, Nat.add_assoc]

theorem pick (nd : u.Nodup) {j : Nat} (hj : j ∈ u) (f : Nat → Nat) :
    total (inds u) (fun b => if b/3 = j then f b else 0) =
      f (3*j) + f (3*j+1) + f (3*j+2) := by
  induction u with
  | nil => simp at hj
  | cons i us ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    let g (b : Nat) := if b/3 = j then f b else 0
    change g (3*i) + (g (3*i+1) + (g (3*i+2) + total (inds us) g)) = _
    have e₀ : 3*i/3 = i := by omega
    have e₁ : (3*i+1)/3 = i := by omega
    have e₂ : (3*i+2)/3 = i := by omega
    by_cases he : i = j
    · have z : total (inds us) g = 0 := by
        rw [← total_zero (inds us)]
        apply total_congr
        intro a ha
        have ne : a/3 ≠ j := by
          intro eq
          have := mem_inds.mp ha
          rw [eq, ← he] at this
          contradiction
        exact if_neg ne
      rw [z]
      simp only [g, e₀, e₁, e₂, if_pos he, Nat.add_zero, Nat.add_assoc]
      rw [he]
    · have rest := ih tail ((List.mem_cons.mp hj).resolve_left (Ne.symm he))
      simp only [g, e₀, e₁, e₂, if_neg he, Nat.zero_add]
      exact rest

theorem folded (c : Cycles93 G u ν v) (hc : Counts G u (cell v ν) (coarse G ν v))
    (dv : ∀ i ∈ u, 3 ∣ ν i) :
    Folded u (inds u) (coarse G ν v) (matrix G ν v) (fun i => i/3) := by
  refine ⟨fun _ hi => mem_inds.mp hi, ?_, ?_⟩
  · intro j hj
    exact pick c.nd hj (fun _ => 1)
  · intro i hi j hj
    have k := mem_inds.mp hi
    have inside : v (i/3) ↑(i%3) ∈ cell v ν (i/3) := by
      have lo := c.lower _ k
      exact List.mem_map.mpr ⟨i%3, List.mem_range.mpr (by omega), rfl⟩
    rw [pick c.nd hj (matrix G ν v i), ← hc _ k _ inside _ hj]
    have p := ((groupPerm ν v j (dv _ hj)).filter
      (fun y => decide (y ∈ G (v (i/3) ↑(i%3))))).length_eq
    simpa only [matrix, overlap, List.filter_append, List.length_append, Nat.add_assoc] using p

/-- A position can be recognized by its cycle index and residue. -/
theorem locate (c : Cycles93 G u ν v) (dv : ∀ i ∈ u, 3 ∣ ν i)
    {k j : Nat} (hk : k ∈ u) (hj : j ∈ inds u) (t : Nat) (ht : t < ν k) :
    v k t ∈ group ν v j ↔ j/3 = k ∧ j%3 = t%3 := by
  have loc : ∀ a : Nat, a/3 = k → a%3 = t%3 → v k t ∈ group ν v a := by
    intro a ha hr
    have d : 3 ∣ ν (a/3) := by rw [ha]; exact dv k hk
    apply (mem_group d).mpr
    rw [ha]
    exact ⟨t, ht, hr.symm, rfl⟩
  constructor
  · intro hx
    let a := 3*k + t%3
    have ha : a/3 = k := by unfold a; omega
    have hr : a%3 = t%3 := by unfold a; omega
    have mem : a ∈ inds u := mem_inds.mpr (ha.symm ▸ hk)
    have e := (partition c dv).disjoint hj mem hx (loc a ha hr)
    exact e.symm ▸ And.intro ha hr
  · rintro ⟨ha, hr⟩
    exact loc j ha hr

/-- The immediate predecessor and successor may cross the chosen origin. -/
theorem aroundMem (c : Cycles93 G u ν v) (dv : ∀ i ∈ u, 3 ∣ ν i)
    {k j : Nat} (hk : k ∈ u) (hj : j ∈ inds u) (t : Int) (lo : -1 ≤ t) (hi : t ≤ ν k) :
    v k t ∈ group ν v j ↔ j/3 = k ∧ (↑(j%3) : Int) = t%3 := by
  have lower := c.lower _ hk
  have d := dv _ hk
  have wrap : ∃ r : Nat, r < ν k ∧ v k t = v k r ∧ (↑(r%3) : Int) = t%3 := by
    by_cases neg : t < 0
    · refine ⟨ν k - 1, by omega, ?_, by omega⟩
      rw [show (↑(ν k - 1) : Int) = t + ν k by omega, c.period _ hk t]
    by_cases top : t = ν k
    · refine ⟨0, by omega, ?_, by omega⟩
      rw [show t = (0 : Int) + ν k by omega, c.period _ hk 0]
      rfl
    · refine ⟨t.toNat, by omega, ?_, by omega⟩
      rw [Int.toNat_of_nonneg (by omega)]
  obtain ⟨r, hr, val, res⟩ := wrap
  rw [val, locate c dv hk hj r hr]
  omega

private theorem twoMem (a b : Nat) (xs : W) :
    overlap [a,b] xs = (if a ∈ xs then 1 else 0) + (if b ∈ xs then 1 else 0) := by
  by_cases ha : a ∈ xs <;> by_cases hb : b ∈ xs <;> simp [overlap, ha, hb]

theorem missing (h : Valid93 G) (c : Cycles93 G u ν v) (dv : ∀ i ∈ u, 3 ∣ ν i)
    (i : Nat) (hi : i ∈ inds u) (x : Nat) (hx : x ∈ group ν v i)
    (j : Nat) (hj : j ∈ inds u) :
    overlap (group ν v j) (defect 93 G x) + (if i = j then 1 else 0) =
      blockIndicator (fun k => k/3) i j := by
  have ki := mem_inds.mp hi
  have p := partition c dv
  have bx := p.bounded hi hx
  rw [overlap_symm (p.clean j hj) ((defect_simple h.g).nodup x bx)]
  obtain ⟨t, ht, hr, rfl⟩ := (mem_group (dv _ ki)).mp hx
  have e := (((c.idx _ ki).around t).filter (fun z => decide (z ∈ group ν v j))).length_eq
  change overlap _ (group ν v j) = overlap _ (group ν v j) at e
  rw [e, twoMem]
  have left := aroundMem c dv ki hj (↑t - 1) (by omega) (by omega)
  have right := aroundMem c dv ki hj (↑t + 1) (by omega) (by omega)
  simp only [left, right, blockIndicator]
  split <;> split <;> split <;> split <;> omega

/-- Simultaneous translation along a cycle identifies its three diagonal counts. -/
theorem diag (h : Valid93 G) (c : Cycles93 G u ν v) {i : Nat} (hi : i ∈ inds u) :
    matrix G ν v i i =
      WaveBlock.classSum (waveBit G v (i/3) (i/3)) 3 (ν (i/3)/3) 0 0 := by
  unfold matrix
  rw [classOverlap]
  apply WaveBlock.diagonalClassSum
  intro a b
  have e := cycle_circulant h.g h.u h.reg (by decide) (by decide)
    (c.idx _ (mem_inds.mp hi)) a b 1
  unfold waveBit blockBit
  simp only [Int.natCast_add, Int.natCast_one, e]

theorem div (h : Valid93 G) (c : Cycles93 G u ν v) : 3 ∣ tr (inds u) (matrix G ν v) := by
  let f (j : Nat) := WaveBlock.classSum (waveBit G v j j) 3 (ν j/3) 0 0
  refine ⟨total u f, ?_⟩
  unfold tr
  rw [total_inds, ← total_mul]
  apply total_congr
  intro j hj
  have term (i : Nat) (e : i/3 = j) : matrix G ν v i i = f j := by
    have mem : i ∈ inds u := mem_inds.mpr (e.symm ▸ hj)
    rw [diag h c mem, e]
  rw [term (3*j) (by omega), term (3*j+1) (by omega), term (3*j+2) (by omega)]
  omega

end Split93

/-- Refine by positions modulo three on every cycle. -/
theorem refine93 {G : Rows} {u : W} {ν : Nat → Nat} {v : Nat → Int → Nat}
    (h : Valid93 G) (c : Cycles93 G u ν v)
    (b : ∀ i ∈ u, ∀ j ∈ u, WaveBlock (ν i) (ν j) (waveBit G v i j))
    (hc : Counts G u (cell v ν) (coarse G ν v)) (dv : ∀ i ∈ u, 3 ∣ ν i) :
    ∃ w s D π, Refinement93 G u (coarse G ν v) w s D π :=
  ⟨Split93.inds u, Split93.group ν v, Split93.matrix G ν v, fun i => i/3,
    Split93.partition c dv, Split93.counts b dv, Split93.missing h c dv,
    Split93.folded c hc dv, Split93.div h c⟩

end E552

#print axioms E552.refine93

