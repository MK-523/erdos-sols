import Certificate
import Rectangle
import Unequal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Long case of the general bound for Erdős 982

Variables in this file are multiplied by 10⁶, so all endpoints are
integers. The input consists of the inequalities (6)–(8), with the
weaker conditional form of (7) from Additive.md. No geometric
hypotheses are built into the rectangle calculation.
-/

namespace Erdos982.Long

open Erdos982.Rectangle Erdos982.Certificate

set_option maxHeartbeats 2000000

def rejects (w W l t u : ℝ) : Prop :=
  let e := W-u
  let y := min (2*t) (max (2*l) (3*w-415500))
  let L := 16*(-158359750000+753500*w) + 8*(415500-3*w)*y + 4*y^2
    - 5*(max 0 (3*t-2*w))^2
  let V := 4*(-158359750000+753500*u) + 4*(415500-3*u)*e - e^2
    + (4*415500-2*W)*l-l^2
  let T := 7*V-5*e^2
  417037 ≤ w+l ∨
   (165926 ≤ u ∧ u ≤ W ∧ W ≤ 242410 ∧ 0 ≤ l ∧
    (4*415500-2*417037)*(u-165926)+3*(u-165926)^2 < (2*u-W)^2 ∧
    (4*t^2 < V ∨
      ((215000 ≤ w ∨ t ≤ 190000) ∧
       (0 < L ∨
        (4*33^2*e^2 < 56^2*V ∧
          ((t < e ∨ 28*(t-e)^2 < T) ∨ 0 < T*t^2+7*L*(t-e)^2))))))

theorem lift_test {w W l t u : ℤ} (h : test w W l t u = true) :
    rejects w W l t u := by
  simp only [test, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc] at h
  unfold rejects
  dsimp only
  exact_mod_cast h

/-- Feasibility after multiplying all lengths in parameter space by 10⁶.
The normalization is homogeneous of degree two for A, V, R, L. -/
structure Feasible (u w j z : ℝ) : Prop where
  mu : 165926 ≤ u
  uw : u ≤ w
  domain : w + j < 417037
  wlo : 211000 ≤ w
  whi : w ≤ 242410
  zlo : 0 ≤ z
  zhi : z ≤ j
  six : R 415500 417037 165926 u w ≤ 0
  seven : 215000 ≤ w ∨ j ≤ 190000 →
    L (-158359750000) 753500 415500 w j ≤ -z^2/4
  eight_a : V (-158359750000) 753500 415500 u w j ≤ z^2
  eight_b : V (-158359750000) 753500 415500 u w j + 3*R 415500 417037 165926 u w ≤
    (z-(w-u))^2 + 5*(w-u)^2/28

private theorem conflict {v L₀ V₄ L₁₆ e z t : ℝ}
    (he : 0 ≤ e) (hz : 0 ≤ z) (ht : z ≤ t)
    (hl : L₀ ≤ -z^2/4) (hv : v ≤ z^2)
    (hb : v ≤ (z-e)^2 + 5*e^2/28)
    (h4 : V₄ = 4*v) (h16 : L₁₆ ≤ 16*L₀)
    (htest : 0 < L₁₆ ∨ (4*33^2*e^2 < 56^2*V₄ ∧
      ((t < e ∨ 28*(t-e)^2 < 7*V₄-5*e^2) ∨
        0 < (7*V₄-5*e^2)*t^2+7*L₁₆*(t-e)^2))) : False := by
  rcases htest with hbad | ⟨hs, hbig⟩
  · linarith only [hl, sq_nonneg z, h16, hbad]
  rcases Unequal.alternatives he hz ht hl hv hb with h | ⟨h1,h2,h3⟩
  · linarith only [hs,h4,h]
  rcases hbig with (ha|ha)|ha
  · exact (not_lt.mpr h1) ha
  · linarith only [ha,h4,h2]
  · rw [h4] at ha
    linarith only [h3,ha, mul_le_mul_of_nonneg_right h16 (sq_nonneg (t-e))]

theorem leaf {u w j z w₀ W l t U : ℝ} (f : Feasible u w j z)
    (hw₀ : w₀ ≤ w) (hW : w ≤ W) (hl : l ≤ j) (ht : j ≤ t)
    (h : rejects w₀ W l t U) : False := by
  rcases h with hdom | ⟨hU,hUW,hupper,hl₀,hreject,hcase⟩
  · linarith only [hdom, hw₀, hl, f.domain]
  have hsix := f.six
  unfold R at hsix
  have hlt : U < u := rejected_endpoint (c := 415500) (x := 417037)
    (by norm_num) f.mu f.uw hW (by linarith only [hupper]) hUW
    (by linarith only [hsix]) hreject
  have hv := V_lower (A := -158359750000) (B := 753500) (c := 415500)
    hlt.le f.uw hW hl₀ hl (by linarith only [f.domain])
    (by linarith only [hU]) (by linarith only [hupper,hU])
  have hval := hv.trans f.eight_a
  have hej : z ≤ t := f.zhi.trans ht
  have h4 : 4*(-158359750000+753500*U) + 4*(415500-3*U)*(W-U) - (W-U)^2
      + (4*415500-2*W)*l-l^2 = 4*V (-158359750000) 753500 415500 U W l := by
    unfold V
    ring
  rcases hcase with hbad | ⟨hcond,hfinal⟩
  · linarith only [hbad, hval, h4, pow_le_pow_left₀ f.zlo hej 2]
  have hseven := f.seven (hcond.imp (fun h => h.trans hw₀) (fun h => ht.trans h))
  have h16 := L_lower (A := -158359750000) (B := 753500) (c := 415500)
    hw₀ hl ht (by linarith only [f.wlo,f.domain])
  unfold clipped at h16
  have hR : 0 ≤ R 415500 417037 165926 U W := by
    unfold R
    linarith only [hreject]
  have he := coupled_V_lower hlt.le f.uw hW hl
    (by linarith only [hupper, f.domain, f.wlo])
    (by linarith only [hU, f.domain, f.wlo, f.zhi])
    (by linarith only [hU, hupper, f.domain, f.wlo, f.zhi]) hR f.eight_b
  exact conflict (sub_nonneg.mpr hUW) f.zlo hej hseven hval he h4 h16 hfinal

/-- A feasible real point in a verified rectangle is impossible. Closed
children meet, so no lattice or rationality hypothesis is required. -/
theorem exclude {u w j z : ℝ} (f : Feasible u w j z) (p : Tree)
    {a b l t : ℤ} (ok : verify p a b l t = true)
    (h1 : (a : ℝ) ≤ w) (h2 : w ≤ (b : ℝ))
    (h3 : (l : ℝ) ≤ j) (h4 : j ≤ (t : ℝ)) : False := by
  induction p generalizing a b l t with
  | leaf U =>
    rw [verify] at ok
    exact leaf f h1 h2 h3 h4 (lift_test ok)
  | splitW mid p q ih1 ih2 =>
    rw [verify, Bool.and_eq_true] at ok
    rcases le_total w (mid : ℝ) with h|h
    · exact ih1 ok.1 h1 h h3 h4
    · exact ih2 ok.2 h h2 h3 h4
  | splitL mid p q ih1 ih2 =>
    rw [verify, Bool.and_eq_true] at ok
    rcases le_total j (mid : ℝ) with h|h
    · exact ih1 ok.1 h1 h2 h3 h
    · exact ih2 ok.2 h1 h2 h h4

/-- The numerical long case, with the conditional radius-block inequality. -/
theorem impossible {u w j z : ℝ} (f : Feasible u w j z) : False := by
  have hj : j ≤ 206037 := by linarith only [f.domain,f.wlo]
  exact exclude f cover checked (by norm_num; exact f.wlo) (by norm_num; exact f.whi)
    (by norm_num; exact f.zlo.trans f.zhi) (by norm_num; exact hj)

#print axioms impossible

end Erdos982.Long
