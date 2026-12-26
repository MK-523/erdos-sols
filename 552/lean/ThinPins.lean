import Pins
import PosSelect

namespace E552.Thin
open E552.Defect E552.Reg

variable {n k c d : Nat} {R : Rows} {L : List Nat} {X Y Z : Nat → Nat}

private def mark (L : List Nat) (X Y : Nat → Nat) (x y : Nat) : Prop :=
  ∃ i ∈ L, sameLink x y (X i) (Y i)

private theorem mark_swap {x y : Nat} (m : mark L X Y x y) : mark L X Y y x := by
  obtain ⟨i,hi,h⟩ := m
  refine ⟨i,hi,?_⟩
  exact h.elim (fun p => .inr ⟨p.2,p.1⟩) (fun p => .inl ⟨p.2,p.1⟩)

private def neighbors (L : List Nat) (X Y : Nat → Nat) (x : Nat) :=
  ((L.filter fun i => decide (X i = x)).map Y) ++
    ((L.filter fun i => decide (Y i = x)).map X)

private theorem marked {x y : Nat} (e : mark L X Y x y) : y ∈ neighbors L X Y x := by
  obtain ⟨i,hi,m⟩ := e
  apply List.mem_append.mpr
  rcases m with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact .inl (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,decide_eq_true hx.symm⟩,hy.symm⟩)
  · exact .inr (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,decide_eq_true hx.symm⟩,hy.symm⟩)

private theorem single_occurrence (nd : (L.map X).Nodup) (x : Nat) :
    (L.filter fun i => decide (X i = x)).length ≤ 1 := by
  let F := L.filter fun i => decide (X i = x)
  have sub : F.map X ⊆ [x] := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact List.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp hi).2)
  have fd : (F.map X).Nodup := (List.filter_sublist.map X).nodup nd
  have e := fd.length_le_of_subset sub
  rwa [List.length_map,List.length_singleton] at e

private noncomputable def restrict (R : Rows) (P : Nat → Nat → Prop) : Rows := by
  classical
  exact fun x => (R x).filter fun y => decide (P x y)

private theorem restrict_mem {P : Nat → Nat → Prop} {x y : Nat} :
    y ∈ restrict R P x ↔ y ∈ R x ∧ P x y := by
  classical
  simp [restrict]

private theorem restrict_sub (R : Rows) (P : Nat → Nat → Prop) (x : Nat) :
    restrict R P x ⊆ R x := fun _ h => (restrict_mem.mp h).1

private theorem restrict_simple (s : Simple n R) {P : Nat → Nat → Prop}
    (sym : ∀ x y, P x y → P y x) : Simple n (restrict R P) where
  nodup := fun x hx => List.filter_sublist.nodup (s.nodup x hx)
  bound := fun x hx y h => s.bound x hx y (restrict_mem.mp h).1
  loopless := fun x hx h => s.loopless x hx (restrict_mem.mp h).1
  symm := fun x hx y h => restrict_mem.mpr
    (And.imp (s.symm _ hx _) (sym x y) (restrict_mem.mp h))

private theorem separated {x y : Nat} (sel : Selection n R L X Y Z)
    (j : mark L X (fun i => mid R (X i) (Z i)) x y)
    (h : mark L Y (fun i => mid R (Y i) (Z i)) x y ∨
         mark L Z (fun i => mid R (Y i) (Z i)) x y) : False := by
  obtain ⟨i,hi,xy⟩ := j
  rcases h with ⟨j,hj,p⟩|⟨j,hj,p⟩ <;>
    have sep := sel.apart i hi j hj <;> unfold sameLink at xy p <;> grind

/-- Pin the last two edges of each selected path and exclude its first
    edge. Uniqueness of common neighbors excludes alternative two-step
    connections on the first side. -/
theorem pin_paths
    (s : Simple (k^2) R) (u : UniqueCommon (k^2) R)
    (deg : ∀ x, x<k^2 → (R x).length=d+100) (loss : d=k-c)
    (_hc : 100≤c) (par : k^2*d%2=0) (large : strong_threshold (c+1000)<k)
    (_nd : L.Nodup) (pairs : PairList (k^2) L X Y) (sel : Selection (k^2) R L X Y Z) :
    ∃ H : Rows, Simple (k^2) H ∧ (∀ x, x<k^2 → H x ⊆ R x) ∧
      (∀ x, x<k^2 → (H x).length=d) ∧
      ∀ i ∈ L, Gap H (X i) (Z i) ∧ ¬ Gap H (Y i) (Z i) := by
  let U := fun i => mid R (X i) (Z i)
  let P := fun i => mid R (Y i) (Z i)
  let keep := fun x y => mark L Y P x y ∨ mark L Z P x y
  let K := restrict R keep
  let J := restrict R (mark L X U)
  have sk : Simple (k^2) K :=
    restrict_simple s (fun _ _ h => Or.imp mark_swap mark_swap h)
  have sj : Simple (k^2) J := restrict_simple s (fun _ _ => mark_swap)
  have pins : Pres.Pins (k^2) R K J := by
    refine ⟨sk,sj,fun x _ => restrict_sub _ _ x,fun x _ => restrict_sub _ _ x,?_⟩
    intro x _ y jy ky
    exact separated sel (restrict_mem.mp jy).2 (restrict_mem.mp ky).2
  have capK (x) (hx : x<k^2) : (K x).length ≤ 193 := by
    have sub : K x ⊆ neighbors L Y P x ++ neighbors L Z P x := by
      intro y hy
      exact List.mem_append.mpr (Or.imp marked marked (restrict_mem.mp hy).2)
    have e := (sk.nodup x hx).length_le_of_subset sub
    simp only [neighbors,P,List.length_append,List.length_map] at e
    have := single_occurrence pairs.ny x
    have := sel.upper x
    have := sel.center x
    omega
  have capJ (x) (hx : x<k^2) : (J x).length ≤ 65 := by
    have sub : J x ⊆ neighbors L X U x := fun _ h => marked (restrict_mem.mp h).2
    have e := (sj.nodup x hx).length_le_of_subset sub
    simp only [neighbors,U,List.length_append,List.length_map] at e
    have := single_occurrence pairs.nx x
    have := sel.lower x
    omega
  have big : 101*(c+1000)<k := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) large
  have even : S (V (k^2)) (fun _ => d) % 2 = 0 := by
    rw [S_const,List.length_range]
    exact par
  have realize : Pres.Realizes (k^2) R K J (fun _ => d) := by
    apply Pres.extend s u pins _ _ _ _ even (by omega) large
    · exact fun x hx => Nat.le_trans (capK x hx) (by omega)
    · intro x hx
      have := capK x hx
      omega
    · intro x hx
      have := capJ x hx
      rw [deg x hx]
      omega
    · intro x hx
      rw [deg x hx]
      omega
  obtain ⟨H,sh,sub,eq,inc,out⟩ := realize
  refine ⟨H,sh,sub,eq,?_⟩
  intro i hi
  obtain ⟨zb,xz,_,_,_,_,ux,uz,py,pz⟩ := paths_spec (sel.path i hi)
  have xb := pairs.bx i hi
  have yb := pairs.by' i hi
  have j : U i ∈ J (X i) := restrict_mem.mpr ⟨ux,i,hi,.inl ⟨rfl,rfl⟩⟩
  have a : P i ∈ K (Y i) := restrict_mem.mpr ⟨py,.inl ⟨i,hi,.inl ⟨rfl,rfl⟩⟩⟩
  have b : P i ∈ K (Z i) := restrict_mem.mpr ⟨pz,.inr ⟨i,hi,.inl ⟨rfl,rfl⟩⟩⟩
  refine ⟨⟨xz,?_⟩,fun gap => gap.2 ⟨_,inc _ yb a,inc _ zb b⟩⟩
  rintro ⟨w,xw,zw⟩
  have e : w = U i := u _ xb _ zb xz w (sub _ xb xw) (sub _ zb zw) _ ux uz
  exact out _ xb _ j (e ▸ xw)

#print axioms pin_paths
end E552.Thin
