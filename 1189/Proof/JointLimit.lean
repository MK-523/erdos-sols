import JointBuild
import JointSupply
import SharpDeficit

/-! # The sharp limit for the least maximum modulus
This discharges the entire arithmetic and grid construction for every schedule. -/
namespace E1189
open Filter Topology Dense.Concrete

theorem physical_rows : Physical := by
  intro t b x s m P₀ n v a hb hs
  exact a.build v hb (v.capacity a.base hb a.frame a.full a.std a.part hs
    (a.capacity_large v hb hs))

theorem dense_rows : Sharp.DenseRows := dense_from_rows physical_rows

theorem sharp_limit :
    Tendsto (fun k : ℕ => (leastModulus k : ℝ) / k) atTop (𝓝 (1 / (1 - Real.log 2))) :=
  Sharp.sharp_of_dense_rows dense_rows

theorem sublinear_deficit :
    Tendsto (fun k : ℕ => (deficit k : ℝ) / k) atTop (𝓝 0) :=
  sharp_iff_sublinear.mp sharp_limit

#print axioms physical_rows
#print axioms dense_rows
#print axioms sharp_limit
#print axioms sublinear_deficit
end E1189
