import Power
import Mathlib.Analysis.Real.Sqrt

open Finset
noncomputable section
namespace Echo357
set_option maxHeartbeats 3200000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

lemma size_cut {A : Finset G} {n e : ℝ} (h : Thin A)
    (np : 0 < n) (ep : 0 < e) (an : A.card ≤ n) (ms : (N:ℝ) ≤ 5*n^2) :
    ((high A (e*n/16)).card:ℝ)*e^4 ≤ 655360 := by
  have h' := high_size h (show 0 ≤ e*n/16 by positivity)
  have r : (N:ℝ)*A.card*(A.card+(A.card:ℝ)) ≤ 5*n^2*n*(n+n) := by gcongr
  apply le_of_mul_le_mul_right _ (show 0 < n^4 by positivity)
  linarith only [h',r]

/-- A parameter-only finite power bound. Take m as large as the
diagonal inequality permits. The required dimension J depends on e only. -/
theorem uniform_power {A B C D : Finset G} {n J k : ℕ} {e m : ℝ}
    (hA : Thin A) (hB : Thin B) (hC : Thin C) (hD : Thin D)
    (hn : 0 < n) (ep : 0 < e) (es : e ≤ 1) (mp : 1 ≤ m)
    (an : A.card ≤ n) (bn : B.card ≤ n) (cn : C.card ≤ n) (dn : D.card ≤ n)
    (lo : n^2 ≤ N) (hi : N ≤ 5*n^2)
    (l : 128*((N:ℝ)/n^2) ≤ k*e) (u : (k:ℝ)*e ≤ 129*((N:ℝ)/n^2))
    (rank : 1966080 ≤ (J:ℝ)*e^4) (size : 1024^J ≤ n)
    (fine : 320 ≤ e^2*m) (diag : (k:ℝ)*(20*m)^(2*k) ≤ n) :
    (high A (e*n/16)).card ≤ J ∧
    ∃ E : Finset G, e^2*m*E.card ≤ 640*n ∧
      ∀ t ∉ E, |(N:ℝ)*hits A B C D t - predict A B C D (e*n/16) t| ≤ e*N*n^2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have ml : (n:ℝ)^2 ≤ N := by exact_mod_cast lo
  have ms : (N:ℝ) ≤ 5*(n:ℝ)^2 := by exact_mod_cast hi
  have a : (A.card:ℝ) ≤ n := by exact_mod_cast an
  have b : (B.card:ℝ) ≤ n := by exact_mod_cast bn
  have c : (C.card:ℝ) ≤ n := by exact_mod_cast cn
  have d : (D.card:ℝ) ≤ n := by exact_mod_cast dn
  constructor
  · have w : ((high A (e*n/16)).card:ℝ) ≤ J :=
      le_of_mul_le_mul_right (by linarith only [size_cut hA np ep a ms,rank])
        (show 0 < e^4 by positivity)
    exact_mod_cast w
  have dim : (bigSet B C D n e).card ≤ J := by
    have s1 := card_union_le (high B (e*n/16)) (high C (e*n/16))
    have s2 := card_union_le (high B (e*n/16) ∪ high C (e*n/16)) (high D (e*n/16))
    have q : (high B (e*n/16)).card + (high C (e*n/16)).card +
        (high D (e*n/16)).card ≤ J := by
      have r : ((high B (e*n/16)).card:ℝ) + (high C (e*n/16)).card +
          (high D (e*n/16)).card ≤ J := by
        apply le_of_mul_le_mul_right _ (show 0 < e^4 by positivity)
        linarith only [size_cut hB np ep b ms,size_cut hC np ep c ms,
          size_cut hD np ep d ms,rank]
      exact_mod_cast r
    unfold bigSet
    omega
  have lim := (Nat.pow_le_pow_right (by decide : 0 < 1024) dim).trans size
  have absN : n*n ≤ N := by rwa [← sq]
  let y := √(1/m)
  have pm : 0 < m := by linarith
  have yp : 0 < y := by unfold y; positivity
  have yy : y^2 = 1/m := Real.sq_sqrt (by positivity)
  have tiny : 320*y^2 ≤ e^2 := by
    rw [yy, ← mul_div_assoc,mul_one]
    exact (div_le_iff₀ pm).mpr fine
  let K := (N:ℝ)/(n:ℝ)^2
  have kl : K ≤ 5 := (div_le_iff₀ (by positivity)).mpr ms
  have kn : 0 ≤ K := by unfold K; positivity
  have gd : (k:ℝ)*(2*K/y^2+2*K)^(2*k) ≤ n := by
    have sub : 2*K/y^2+2*K ≤ 20*m := by
      rw [yy,one_div,div_inv_eq_mul]
      linarith only [kl,mp,mul_le_mul_of_nonneg_right kl pm.le]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) sub _) (Nat.cast_nonneg k)).trans diag
  obtain ⟨E,w,v⟩ := power_predictor hA hB hC hD np ep es yp a b c d ml ms
    (show K = _ from rfl) l u tiny gd ((Nat.mul_le_mul lim bn).trans absN)
    ((Nat.mul_le_mul lim cn).trans absN)
  refine ⟨E,?_,v⟩
  rw [yy,←mul_div_assoc,mul_one] at w
  linarith only [(le_div_iff₀ pm).mp w]

#print axioms uniform_power
end Echo357
