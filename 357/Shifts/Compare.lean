import Upper
import Distinct
import Positive

open Finset
noncomputable section
namespace Echo357
set_option maxHeartbeats 3000000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

lemma at_origin (b : G → ℝ) : (wave b 0).re = ∑ r, b r := by
  simp [wave,Complex.re_sum]

theorem compare_moments {X : Finset G} {n K : ℝ} {b : G → ℝ} {k : ℕ}
    (thin : Thin X) (hn : 0 < n) (size : (X.card:ℝ) ≤ n)
    (eq : K = (N:ℝ)/n^2) (kp : 1 ≤ K)
    (hb : ∀ r, 0 ≤ b r) (sym : ∀ r, b (-r) = b r)
    (cap : ∀ r, b r ≤ ‖coeff X r‖^2/n^2)
    (small : ∀ r, k * b r ^ 2 ≤ (∑ z, b z ^ 2)/2)
    (diag : (k:ℝ)*((∑ r, b r)+2*K)^(2*k) ≤ n) :
    (k.factorial:ℝ)*(((∑ z, b z ^ 2)/2)^k) ≤ (4*K^2)^k*2 := by
  let h : G → ℝ := fun x => (wave b x).re
  have ex : ∀ x, (h x : ℂ) = wave b x := real_wave sym
  have orig : h 0 = ∑ r, b r := at_origin b
  have hp : 0 ≤ h 0 := by rw [orig]; exact sum_nonneg (fun r _ => hb r)
  have lower := Power357.distinct_moment b k hb small
  have low : (k.factorial:ℝ)*(((∑ z, b z ^ 2)/2)^k) ≤ ∑ r, (powers b k r)^2 := lower
  have odd := positive_odd hb ex
  let R := ((N:ℝ)/n)*(h 0+2*K)^(2*k)
  have np : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have kn : 0 ≤ K := by linarith
  have re : (k:ℝ)*R ≤ (N:ℝ) := by
    calc
      _ = ((N:ℝ)/n)*((k:ℝ)*((∑ r, b r)+2*K)^(2*k)) := by unfold R; rw [orig]; ring
      _ ≤ ((N:ℝ)/n)*n := mul_le_mul_of_nonneg_left diag (by positivity)
      _ = _ := div_mul_cancel₀ _ hn.ne'
  have test (j : ℕ) (hj : j < k) :
      (∑ x, h x * testP h K j x) ≤ K*(∑ x, testP h K j x) + R := by
    have v := positive_test thin hn size hb cap ex (show 0 ≤ 2*K by positivity) j
    rw [← eq] at v
    apply v.trans
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (origin_bound kp hp hj) (by positivity))
  have upper := bound_moment kp (show 0 ≤ R by unfold R; positivity) k odd test
  unfold mom at upper
  rw [even_wave b h k ex] at upper
  apply le_of_mul_le_mul_left _ np
  exact (mul_le_mul_of_nonneg_left low np.le).trans (upper.trans (by
    linarith only [mul_le_mul_of_nonneg_left re (show 0 ≤ (4*K^2)^k by positivity)]))

lemma atom {K e : ℝ} {k : ℕ} (kp : 1 ≤ K) (ep : 0 < e) (es : e ≤ 1)
    (u : (k:ℝ)*e ≤ 129*K) {a : ℝ} (ap : 0 ≤ a) (au : a ≤ (e/16)^2) :
    k*a^2 ≤ e*K/8 := by
  have kn : 0 ≤ K := by linarith
  calc
    _ ≤ (k:ℝ)*((e/16)^2)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap au 2) (by positivity)
    _ = ((k:ℝ)*e) * (e^3/65536) := by ring
    _ ≤ 129*K * (e^3/65536) := mul_le_mul_of_nonneg_right u (by positivity)
    _ ≤ e*K/8 := by
      have h := pow_le_one₀ ep.le es (n:=2)
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ e*K by positivity),
        mul_nonneg ep.le kn]

#print axioms compare_moments
end Echo357
