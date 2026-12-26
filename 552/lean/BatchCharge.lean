import PresSplit
import DiamRoute

namespace E552.Batch
open E552.Diam E552.Defect E552.PosSpec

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

/-- Count the exceptional neighbors of y that give no short path. -/
theorem charge (s : Simple N G) (u : UniqueCommon N G)
    (sub : ∀ x, x<N → H x ⊆ G x)
    (xb : x<N) (yb : y<N) (ne : x ≠ y)
    (ix : i ∈ G x) (iy : i ∉ G y) 
    (di : i ∉ H x) :
    (Pres.Minus G H y).length ≤ 1 + hits (D N G) (Pres.Minus G H y) i + hits G (shared N H x y) i := by
  let P := Pres.Minus G H y
  let T := D N G i
  let L := (shared N H x y).filter fun z => decide (z ∈ G i)
  have np : P.Nodup := List.filter_sublist.nodup (s.nodup y yb)
  have psub : P ⊆ G y := fun _ h => (Pres.minus_mem.mp h).1
  have bp : Valid N P := fun a ha => s.bound y yb a (psub ha)
  have bl : Valid N L := fun a ha => (mem_D.mp (List.mem_filter.mp (List.mem_filter.mp ha).1).1).1
  have zm (z) : z ∈ L ↔ z ∈ D N H x ∧ z ∈ D N H y ∧ z ∈ G i := by simp only [L,shared,List.mem_filter,decide_eq_true_eq,and_assoc]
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
    refine mem_D.mpr ⟨bp v hv,fun e => iy (e.symm ▸ vy),?_⟩
    rintro ⟨z,zi,zv⟩
    have iz := s.symm i (s.bound x xb i ix) z zi
    have vz := s.symm v (bp v hv) z zv
    have zb := s.bound v (bp v hv) z zv
    have xz : x ≠ z := fun e => out (e.symm ▸ vz)
    have yz : y ≠ z := fun e => iy (e.symm ▸ iz)
    have zl := (zm z).mpr ⟨loss_gap u sub xb zb xz ix iz di,loss_gap u sub yb zb yz vy vz dv,zi⟩
    have yes : 0 < hits G L v := hit_pos.mpr ⟨z,zl,zv⟩
    omega
  have top : S P (fun _ => 1) ≤ S P (fun v =>
      (if v ∈ G x then 1 else 0)+(if v ∈ T then 1 else 0)+hits G L v) := by
    refine S_le fun v hv => ?_
    by_cases vx : v ∈ G x
    · rw [if_pos vx]; omega
    by_cases vt : v ∈ T
    · rw [if_pos vt]; omega
    have : hits G L v ≠ 0 := fun e => vt (cov v hv vx e)
    omega
  rw [S_const,Nat.mul_one,S_add,S_add,← hits_eq,← hits_eq,hits_swap s bp bl] at top
  have lt : S L (hits G P) ≤ L.length := by
    conv => rhs; rw [← Nat.mul_one L.length, ← S_const]
    exact S_le fun z hz => trivial z (bl z hz) (mem_D.mp ((zm z).mp hz).2.1).2.1
  change P.length ≤ 1 + hits (D N G) P i + L.length
  have := trivial x xb (Ne.symm ne)
  unfold T at *
  omega
end E552.Batch
