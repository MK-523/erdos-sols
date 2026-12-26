import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Arithmetic in the two-colour cut criterion for Erdős #1082.
The geometric counting hypotheses are proved separately in Cut.md.
All sizes and counts are integers, so the conclusion is equivalent to
k ≥ ceil((a+b)/2). No real geometry is formalized in this file. -/
namespace Erdos1082

theorem cut_bound {a b k u v : ℤ}
    (hb : 0 < b) (hab : b ≤ a)
    (hu : a - 1 ≤ 2*u)
    (hk : u + v ≤ k)
    (hquota : a*b ≤ a*v + b*u) :
    a+b-1 < 2*k := by
  have ha : 0 < a := lt_of_lt_of_le hb hab
  have h : 0 ≤ (a-b)*(2*u - (a-1)) :=
    mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hu)
  have h' : 0 ≤ a*(k-(u+v)) :=
    mul_nonneg ha.le (sub_nonneg.mpr hk)
  have hfinal : 0 < a*(2*k-(a+b-1)) := by
    nlinarith only [hb, h, h', hquota]
  exact sub_pos.mp (pos_of_mul_pos_right hfinal ha.le)

#print axioms cut_bound
end Erdos1082
