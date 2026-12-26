import APDensity

namespace Credit357
open Finset
variable {S : ℕ → ℕ} {m n l w d a r c : ℕ}

/-- A stretch of w+1 consecutive progression terms certifies w clean
cells. The last term excludes insertions in the final cell. -/
theorem clean_stretch (g : Increasing S m n) (hp : 0 < d) (hw : l+w < m)
    (eqs : ∀ i ≤ w, S (l+i+1)-S (l+i) = d*(a+1+i)+r) :
    defects S m d r a w = 0 := by
  classical
  rw [defects,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  rw [cellHoles,mem_filter,mem_Icc] at hx
  obtain ⟨⟨left,right⟩,miss⟩ := hx
  apply miss
  let i := x-(a+1)
  have id : a+1+i = x := Nat.add_sub_of_le left
  have cur := eqs i (by omega)
  have nxt := eqs (i+1) (by omega)
  rw [id] at cur
  rw [← Nat.add_assoc l i 1, ← Nat.add_assoc (a+1) i 1, id, Nat.mul_succ] at nxt
  refine ⟨mem_image.mpr ⟨l+i, mem_range.mpr (by omega), cur⟩,?_⟩
  intro z hz hz'
  obtain ⟨lo,hi⟩ := mem_Icc.mp hz
  obtain ⟨j,hj,eq⟩ := mem_image.mp hz'
  have lt : l+i < j :=
    gen_run_order g (by omega) (by rw [cur,eq]; exact lo)
  have pos : 0 < d*x+r+d := hp.trans_le (Nat.le_add_left d _)
  have up : z < d*x+r+d := hi.trans_lt (Nat.sub_lt pos (by decide))
  have gt : j < l+i+1 :=
    gen_run_order g (mem_range.mp hj) (by rw [nxt,eq,Nat.add_right_comm (d*x)]; exact up)
  omega

/-- Write the first term in quotient and remainder form. The first
certified cell has index (c + d*l)/d, which is positive by assumption. -/
theorem affine_stretch (g : Increasing S m n) (hp : 0 < d) (hw : l+w < m)
    (start : d ≤ c+d*l)
    (eqs : ∀ i, l ≤ i → i ≤ l+w → S (i+1)-S i = c+d*i) :
    defects S m d ((c+d*l)%d) ((c+d*l)/d-1) w = 0 := by
  apply clean_stretch g hp hw
  intro i hi
  have pos : 1 ≤ (c+d*l)/d := (Nat.le_div_iff_mul_le hp).mpr (by simpa using start)
  rw [eqs (l+i) (by omega) (by omega), Nat.sub_add_cancel pos,
    Nat.mul_add d l i, Nat.mul_add d ((c+d*l)/d) i]
  have decomp := Nat.mod_add_div (c+d*l) d
  omega

#print axioms clean_stretch
#print axioms affine_stretch
end Credit357
