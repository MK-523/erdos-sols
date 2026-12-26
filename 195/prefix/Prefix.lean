import Lean
/-!
The metaprogram at the end reads a trace of applications, synthesizes
ordinary proof terms and submits each as a theorem to the Lean kernel.
No SAT solver, evaluation axiom or external proof oracle is used by Lean.
-/
open Lean Elab Command
namespace Erdos195.Prefix

def ix (x : Int) : Nat := (2*x+1).natAbs / 2

structure Data where
  t : Nat → Nat
  inj : Function.Injective t
  front : ∀ i j, i < 69 → 69 ≤ j → j ≤ 342 → t i < t j
  free : ∀ a b : Int, a ≠ b → t (ix a) ≤ t (ix b) →
    t (ix b) ≤ t (ix (2*b-a)) → t (ix (2*b-a)) ≤ t (ix (3*b-2*a)) → False

def edge (s : Data) (i j : Nat) : Prop := s.t i < s.t j

theorem flip (s : Data) (i j : Nat) (ne : decide (i ≠ j) = true)
    (h : edge s i j → False) : edge s j i := by
  have e : s.t i ≠ s.t j := fun p => of_decide_eq_true ne (s.inj p)
  have ng : ¬ s.t i < s.t j := h
  unfold edge at *
  omega

theorem cycle (s : Data) (i j k : Nat)
    (p : edge s i j) (q : edge s j k) (r : edge s k i) : False :=
  Nat.lt_asymm (Nat.lt_trans p q) r

def test (s : Data) (i j : Nat) : Prop :=
  if i = j ∨ 69 ≤ j then True else edge s i j

theorem usable {s : Data} {i j : Nat} (a : i < 69) (b : j ≤ 342) (p : test s i j) :
    s.t i ≤ s.t j := by
  unfold test at p
  split at p
  · rename_i h
    rcases h with e|q
    · rw [e]; omega
    exact Nat.le_of_lt (s.front _ _ a q b)
  exact Nat.le_of_lt p

theorem progression (s : Data) (a b : Int)
    (h : decide (a ≠ b ∧ ix a < 69 ∧ ix b < 69 ∧ ix (2*b-a) < 69) = true)
    (u : test s (ix a) (ix b)) (v : test s (ix b) (ix (2*b-a)))
    (w : test s (ix (2*b-a)) (ix (3*b-2*a))) : False := by
  obtain ⟨d,p,q,r⟩ := of_decide_eq_true h
  have ld : ix (3*b-2*a) ≤ 342 := by unfold ix at *; omega
  exact s.free _ _ d (usable p (by omega) u) (usable q (by omega) v) (usable r ld w)

private def reflTrue : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

private def cmp (s : Expr) (x : Nat) : Expr :=
  mkApp3 (mkConst ``edge) s (mkRawNatLit (x/69)) (mkRawNatLit (x%69))

private def lemmaName (n : Nat) : Name := .num `Erdos195.Prefix.step n

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def build (row : Array Int) (n : Nat) : CoreM Unit := do
  let t := row.map Int.toNat
  let m := t[0]!
  let mut ty := mkConst ``False
  for j in [:m] do
    ty := mkForall `u .default (cmp (mkBVar (m-1-j)) t[m-j]!) ty
  let mut value := mkConst ``False
  let s := mkBVar m
  if t[m+1]! == 0 then
    value := mkApp7 (mkConst ``cycle) s (mkRawNatLit t[m+2]!) (mkRawNatLit t[m+3]!)
      (mkRawNatLit t[m+4]!) (mkBVar 2) (mkBVar (2-t[m+5]!)) (mkBVar (2-t[m+6]!))
  else if t[m+1]! == 1 then
    let a := row[m+2]!
    let b := row[m+3]!
    let mut q := mkApp4 (mkConst ``progression) s (mkIntLit a) (mkIntLit b) reflTrue
    let mut j := 0
    for i in [:3] do
      let x := a + (i : Int)*(b-a)
      if ix x == ix (x+b-a) || ix (x+b-a) >= 69 then
        q := mkApp q (mkConst ``True.intro)
      else
        q := mkApp q (mkBVar (m-1-j))
        j := j+1
    value := q
  else
    let mut lets : Array (Expr × Expr) := #[]
    let mut i := m+2
    while i < t.size do
      let u := t[i]!
      let prior := t[i+1]!
      let k := m+lets.size
      let d := if u == 0 then k else k+1
      let mut term := mkApp (mkConst (lemmaName prior)) (mkBVar d)
      i := i+2
      let arity := t[i]!
      i := i+1
      for _ in [:arity] do
        term := mkApp term (mkBVar (d-1-t[i]!))
        i := i+1
      if u == 0 then
        value := term
      else
        let v := mkBVar k
        let byFlip := mkApp5 (mkConst ``flip) v (mkRawNatLit (u/69))
          (mkRawNatLit (u%69)) reflTrue (mkLambda `z .default (cmp v u) term)
        lets := lets.push (cmp v ((u%69)*69 + u/69),byFlip)
    for p in lets.reverse do
      value := mkLet `f p.1 p.2 value
  for j in [:m] do
    value := mkLambda `u .default (cmp (mkBVar (m-1-j)) t[m-j]!) value
  let obj := mkConst ``Data
  addDecl (.thmDecl {
    name := if m == 0 then `Erdos195.Prefix.impossible else lemmaName n
    levelParams := []
    type := mkForall `s .default obj ty
    value := mkLambda `s .default obj value })

run_cmd do
  let text ← IO.FS.readFile "terms.txt"
  let mut i := 0
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    let row := ((line.splitOn " ").map fun s => s.toInt!).toArray
    liftCoreM <| build row i
    i := i+1

#print axioms impossible
end Erdos195.Prefix
