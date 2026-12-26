import NetworkCharge
namespace E552.Network
open E552.Defect E552.PosSpec
variable {N x y z : Nat} {G H : Rows} {X : List Nat}

/-- Every selected neighbor except possibly one can be paired with
all but one of the deleted neighbors of y, minus the cross-defect count. -/
theorem routes (s : Simple N G) (u : UniqueCommon N G)
    (sub : ∀ x, x<N → H x ⊆ G x)
    (xb : x<N) (yb : y<N) (ne : x ≠ y)
    (nx : X.Nodup) (inc : X ⊆ G x) (out : ∀ i ∈ X, i ∉ H x) :
    let Y := Pres.Minus G H y
    X.length*Y.length ≤ X.length+Y.length+S Y (hits (D N G) X)+overlap N G H x y := by
  intro Y
  have bx : Valid N X := fun a ha => s.bound x xb a (inc ha)
  have by' : Valid N Y := fun a ha => s.bound y yb a (Pres.minus_mem.mp ha).1
  let L := both N G H x y
  have bl : Valid N L := fun z hz => (mem_L.mp (List.mem_filter.mp hz).1).1
  have trivial (z) (zb : z<N) (xz : x≠z) : hits G X z ≤ 1 := by
    have e : (X.filter fun v => decide (v ∈ G z)) ⊆
        ((G x).filter fun v => decide (v ∈ G z)) := by
      intro a ha
      exact List.mem_filter.mpr ⟨inc (List.mem_filter.mp ha).1,(List.mem_filter.mp ha).2⟩
    exact Nat.le_trans ((List.filter_sublist.nodup nx).length_le_of_subset e)
      (common_le_one s u xb zb xz)
  have top : S X (fun _ => Y.length) ≤ S X (fun i =>
      1 + Y.length*(if i ∈ G y then 1 else 0) +
      hits (D N G) Y i + hits G L i) := by
    refine S_le fun i hi => ?_
    by_cases iy : i ∈ G y
    · rw [if_pos iy,Nat.mul_one]; omega
    · rw [if_neg iy,Nat.mul_zero,Nat.add_zero]
      exact charge s u sub xb yb ne (inc hi) iy (out i hi)
  rw [S_const,S_add,S_add,S_add,S_const,Nat.mul_one,S_mul,← hits_eq,
    hits_swap (simple_D N G) bx by',hits_swap s bx bl] at top
  have one : S L (hits G X) ≤ overlap N G H x y := by
    change _ ≤ L.length
    conv => rhs; rw [← Nat.mul_one L.length, ← S_const]
    exact S_le fun z hz => trivial z (bl z hz) (mem_L.mp (List.mem_filter.mp hz).1).2.1
  have r := Nat.mul_le_mul_left Y.length (trivial y yb ne)
  rw [Nat.mul_one] at r
  omega

end E552.Network
