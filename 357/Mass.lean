import Cells

noncomputable section
namespace Echo357
open Finset
set_option maxHeartbeats 2000000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

private lemma large_coeff {T : Finset G} {r : G} (tn : T.Nonempty)
    (h : ∀ a ∈ T, ∀ b ∈ T,
      ‖ZMod.stdAddChar (r*a) - ZMod.stdAddChar (r*b)‖ ≤ (1:ℝ)/4) :
    (T.card : ℝ) / 2 ≤ ‖coeff T r‖ := by
  obtain ⟨x,hx⟩ := tn
  let z := ZMod.stdAddChar (r*x)
  have hx' : ‖∑ _a ∈ T, z‖ = (T.card:ℝ) := by
    rw [sum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
    unfold z
    rw [AddChar.norm_apply, mul_one]
  have diff : ‖(∑ _a ∈ T, z) - coeff T r‖ ≤ (T.card:ℝ) / 4 := by
    unfold coeff
    rw [← sum_sub_distrib]
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ T, (1:ℝ)/4 := sum_le_sum (fun a ha => h x hx a ha)
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  have aux := norm_sub_norm_le (∑ _a ∈ T, z) (coeff T r)
  rw [hx'] at aux
  linarith

theorem cell_energy (C R : Finset G) (hC : Thin C) (hn : 1024^R.card * C.card ≤ N) :
    (∑ r ∈ R, ‖coeff C r‖ ^ 2) ≤ 8 * (N:ℝ) := by
  obtain ⟨T,_,size,h⟩ := phase_cell R (univ : Finset G) id
  rw [card_univ,ZMod.card] at size
  have ht : 0 < T.card := by
    by_contra! bad
    have z : T.card = 0 := by omega
    rw [z,mul_zero] at size
    exact Nat.not_le_of_gt (NeZero.pos N) size
  have tc : C.card ≤ T.card :=
    Nat.le_of_mul_le_mul_left (hn.trans size) (by positivity)
  have ct : (C.card:ℝ) ≤ (T.card:ℝ) := by exact_mod_cast tc
  have tp : (0:ℝ) < T.card := by exact_mod_cast ht
  apply le_of_mul_le_mul_right _ (show 0 < ((T.card:ℝ)/2)^2 by positivity)
  calc
    _ = ∑ r ∈ R, ‖coeff C r‖^2 * ((T.card:ℝ)/2)^2 := by rw [sum_mul]
    _ ≤ ∑ r ∈ R, ‖cross C T r‖^2 := by
      refine sum_le_sum fun r hr => ?_
      rw [abs_cross,mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity)
        (large_coeff (card_pos.mp ht) (fun a ha b hb => h a ha b hb r hr)) _
    _ ≤ ∑ r : G, ‖cross C T r‖^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ ≤ _ := mixed hC T
    _ ≤ (N:ℝ)*T.card*(T.card+(T.card:ℝ)) := by gcongr
    _ = _ := by ring

end Echo357
#print axioms Echo357.cell_energy

