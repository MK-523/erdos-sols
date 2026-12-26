import Analytic
import DualLogs
import PrimeTransfer

/-! Transfer the triangular prime estimate to every row and then to the
count. The constants do not depend on the row or the size. -/
noncomputable section
namespace E1189.Second
open Finset Real Filter Topology
set_option maxHeartbeats 1800000

def priceValue (g : ℕ → ℝ) (n r : ℕ) : ℝ :=
  Dual.optimum r (Dual.bank ((range (n+1+1)).filter Nat.Prime) (n+1) g)

variable {K B C D : ℝ} {g f : ℕ → ℝ}

theorem row_estimate (hP : Dual.integrated Real.log K)
    (hg : Gains g (logsOf g) radius B) (hu : ∀ j, g j ≤ 1)
    (hx : ∀ x : ℝ, 1 < x → log x ^ 3 ≤ √x*C)
    (hy : ∀ x : ℝ, 1 < x → log x ^ 6 ≤ √x*D) :
    ∀ᶠ n : ℕ in atTop, RowBound root lg (priceValue g n) n (amp (tau g) n)
      (offset (tau g) (beta g (logsOf g))) (log (log n))
      (Dual.rowConstant K (boundM g B)) := by
  have ht := hg.tau_pos
  filter_upwards [eventually_regular (offset (tau g) (beta g (logsOf g))),
    loglog_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    loglog_atTop.eventually (eventually_ge_atTop |log (tau g)|),
    eventual_scale ht hy, eventual_moments hg hx, eventually_ge_atTop 2]
      with n hreg hw hc hs hm hn
  have vp := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast (show 1<n by omega))
  obtain ⟨ha,ha'⟩ := amp_info ht vp
  obtain ⟨_,_,hd,hd',_⟩ := parameters hreg
  intro r hr hrn he
  dsimp only [lg,root,offset]
  intro h1 h2
  have z := Dual.logExpansion hP hg.pos hu ht hr hrn ha ha' hs.2
    hreg.large hw hreg.slow hc (gap_bound hn hr he) hm h1 h2
  exact Dual.logRow hr ha h1 h2 hd hd' z

theorem second_estimate (hP : PrimeKernel.TriangularError)
    (hg : Gains g (logsOf g) radius B) (hu : ∀ j, g j ≤ 1)
    (hx : ∀ x : ℝ, 1 < x → log x ^ 3 ≤ √x*C)
    (hy : ∀ x : ℝ, 1 < x → log x ^ 6 ≤ √x*D)
    (hm : ∀ n, Monotone (priceValue g n)) (hnn : ∀ n r, 0 ≤ priceValue g n r)
    (herr : ∀ᶠ n : ℕ in atTop,
      |f n - ∑ i ∈ range n, priceValue g n (i+1)| ≤ 28*n*(log n)^2) :
    Formula f (tau g) (beta g (logsOf g)) := by
  obtain ⟨K,hK,hP⟩ := hP
  have hp : Dual.integrated Real.log K := ⟨hK,hP⟩
  have hM : 0 ≤ boundM g B :=
    div_nonneg (div_nonneg hg.nn (zero_le_one.trans (radius_ge _))) hg.tau_pos.le
  exact uniform hg.tau_pos (Dual.rowConstant_nn hK hM) hy hm hnn herr
    (row_estimate hp hg hu hx hy)

#print axioms second_estimate
end E1189.Second
