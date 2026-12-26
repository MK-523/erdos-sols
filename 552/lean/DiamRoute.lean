import PresSplit
import DiamBase

namespace E552.Diam
open E552.Defect E552.PosSpec

variable {N x y v w i j z : Nat} {G H : Rows}

private theorem loss_gap (u : UniqueCommon N G)
    (sub : ∀ x, x<N → H x ⊆ G x)
    (xb : x<N) (zb : z<N) (ne : x ≠ z)
    (ix : i ∈ G x) (iz : i ∈ G z) (deleted : i ∉ H x) :
    z ∈ D N H x := by
  refine mem_D.mpr ⟨zb,ne,?_⟩
  rintro ⟨t,tx,tz⟩
  have eq := u x xb z zb ne t (sub x xb tx) (sub z zb tz) i ix iz
  exact deleted (eq ▸ tx)

def shared (N : Nat) (H : Rows) (x y : Nat) :=
  (D N H x).filter fun z => decide (z ∈ D N H y)

def via (N : Nat) (G H : Rows) (x y : Nat) (C : List Nat) :=
  (shared N H x y).filter fun z => decide (0 < hits G C z)

/-- Count the exceptional neighbors of y that give no short path. -/
theorem count {C : List Nat} (s : Simple N G) (u : UniqueCommon N G)
    (sub : ∀ x, x<N → H x ⊆ G x)
    (xb : x<N) (yb : y<N) (ne : x ≠ y)
    (ix : i ∈ G x) (jx : j ∈ G x) (iy : i ∉ G y) (jy : j ∉ G y)
    (di : i ∉ H x) (dj : j ∉ H x) (ic : i ∈ C) (jc : j ∈ C) :
    (Pres.Minus G H y).length ≤ 1 + overlap N G i j + (via N G H x y C).length := by
  let P := Pres.Minus G H y
  let T := (D N G i).filter fun v => decide (v ∈ D N G j)
  let L := via N G H x y C
  have np : P.Nodup := List.filter_sublist.nodup (s.nodup y yb)
  have psub : P ⊆ G y := fun _ h => (Pres.minus_mem.mp h).1
  have bp : Valid N P := fun a ha => s.bound y yb a (psub ha)
  have bl : Valid N L := fun a ha => (mem_D.mp (List.mem_filter.mp (List.mem_filter.mp ha).1).1).1
  have zm (z) : z ∈ L ↔ z ∈ D N H x ∧ z ∈ D N H y ∧ 0 < hits G C z := by simp only [L,via,shared,List.mem_filter,decide_eq_true_eq,and_assoc]
  have trivial (z) (zb : z<N) (yz : y≠z) : hits G P z ≤ 1 := by
    have e : (P.filter fun v => decide (v ∈ G z)) ⊆
        ((G y).filter fun v => decide (v ∈ G z)) := by
      intro a ha
      exact List.mem_filter.mpr ⟨psub (List.mem_filter.mp ha).1,(List.mem_filter.mp ha).2⟩
    exact Nat.le_trans ((List.filter_sublist.nodup np).length_le_of_subset e)
      (common_le_one s u yb zb yz)
  have cov (v) (hv : v ∈ P) (out : v ∉ G x) (miss : hits G L v = 0) :
      v ∈ T := by
    obtain ⟨vy,dv⟩ := Pres.minus_mem.mp hv
    have f (a) (ac : a ∈ C) (ax : a ∈ G x) (ay : a ∉ G y) (da : a ∉ H x) :
        v ∈ D N G a := by
      refine mem_D.mpr ⟨bp v hv,fun e => ay (e.symm ▸ vy),?_⟩
      rintro ⟨z,za,zv⟩
      have az := s.symm a (s.bound x xb a ax) z za
      have vz := s.symm v (bp v hv) z zv
      have zb := s.bound v (bp v hv) z zv
      have xz : x ≠ z := fun e => out (e.symm ▸ vz)
      have yz : y ≠ z := fun e => ay (e.symm ▸ az)
      have zl := (zm z).mpr ⟨loss_gap u sub xb zb xz ax az da,loss_gap u sub yb zb yz vy vz dv,
        hit_pos.mpr ⟨a,ac,az⟩⟩
      have yes : 0 < hits G L v := hit_pos.mpr ⟨z,zl,zv⟩
      omega
    exact List.mem_filter.mpr ⟨f i ic ix iy di,decide_eq_true (f j jc jx jy dj)⟩
  have top : S P (fun _ => 1) ≤ S P (fun v =>
      (if v ∈ G x then 1 else 0)+(if v ∈ T then 1 else 0)+hits G L v) := by
    refine S_le fun v hv => ?_
    by_cases vx : v ∈ G x
    · rw [if_pos vx]; omega
    by_cases vt : v ∈ T
    · rw [if_pos vt]; omega
    have : hits G L v ≠ 0 := fun e => vt (cov v hv vx e)
    omega
  rw [S_const,Nat.mul_one,S_add,S_add,← hits_eq,S_mem,hits_swap s bp bl] at top
  have lt : S L (hits G P) ≤ L.length := by
    conv => rhs; rw [← Nat.mul_one L.length, ← S_const]
    exact S_le fun z hz => trivial z (bl z hz) (mem_D.mp ((zm z).mp hz).2.1).2.1
  have ht : (P.filter fun v => decide (v ∈ T)).length ≤ T.length :=
    (List.filter_sublist.nodup np).length_le_of_subset
      (fun _ hv => of_decide_eq_true (List.mem_filter.mp hv).2)
  change P.length ≤ 1 + T.length + L.length
  have := trivial x xb (Ne.symm ne)
  omega
end E552.Diam
