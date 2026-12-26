import Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset
noncomputable section
namespace Echo357
set_option maxHeartbeats 3600000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

/-- The order, frequency count and threshold are chosen independently
of the four sets. The order M can be taken as ceil (640/e). -/
theorem power_saving {A B C D : Finset G} {n J M : ℕ} {e : ℝ}
    (hA : Thin A) (hB : Thin B) (hC : Thin C) (hD : Thin D)
    (hn : 0 < n) (ep : 0 < e) (es : e ≤ 1)
    (an : A.card ≤ n) (bn : B.card ≤ n) (cn : C.card ≤ n) (dn : D.card ≤ n)
    (lo : n^2 ≤ N) (hi : N ≤ 5*n^2)
    (ord : 640 ≤ (M:ℝ)*e) (rank : 1966080 ≤ (J:ℝ)*e^4)
    (size : 1024^J ≤ n) (large : (M:ℝ)*(6400/e^2)^(2*M) ≤ n) :
    (high A (e*n/16)).card ≤ J ∧
    ∃ E : Finset G,
      e^2*E.card ≤ 12800*(M:ℝ)^((↑(2*M:ℕ):ℝ)⁻¹) * (n:ℝ)^(1-(↑(2*M:ℕ):ℝ)⁻¹) ∧
      ∀ t ∉ E, |(N:ℝ)*hits A B C D t - predict A B C D (e*n/16) t| ≤ e*N*n^2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have mn : 0 < M := by
    by_contra! z
    rw [show M = 0 by omega,Nat.cast_zero,zero_mul] at ord
    norm_num at ord
  have mp : 0 < (M:ℝ) := by exact_mod_cast mn
  have zz : 2*M ≠ 0 := by omega
  let K := (N:ℝ)/(n:ℝ)^2
  have one : 1 ≤ K := by
    unfold K
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast lo
  have five : K ≤ 5 := by
    unfold K
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hi
  let k := ⌈128*K/e⌉₊
  have l : 128*K ≤ k*e := (div_le_iff₀ ep).mp (Nat.le_ceil _)
  have u : (k:ℝ)*e ≤ 129*K := by
    have p : 0 ≤ 128*K/e := div_nonneg (by linarith) ep.le
    have b := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one p) ep
    rw [add_mul,div_mul_cancel₀ _ ep.ne'] at b
    unfold k
    linarith only [b,es,one]
  have km : k ≤ M := Nat.ceil_le.mpr ((div_le_iff₀ ep).mpr (by linarith only [five,ord]))
  let a := (↑(2*M:ℕ):ℝ)⁻¹
  let z := ((n:ℝ)/M)^a
  let m := z/20
  have zp : 0 < z := by unfold z; positivity
  have zpwr : z^(2*M) = (n:ℝ)/M := Real.rpow_inv_natCast_pow (by positivity) zz
  have lg : 6400/e^2 ≤ z := by
    apply le_of_pow_le_pow_left₀ zz zp.le
    rw [zpwr]
    exact (le_div_iff₀ mp).mpr (by rw [mul_comm];exact large)
  have fine : 320 ≤ e^2*m := by
    have := (div_le_iff₀ (by positivity : 0 < e^2)).mp lg
    unfold m
    linarith only [this]
  have mg : 1 ≤ m := by
    have p := pow_le_one₀ ep.le es (n:=2)
    have q : 0 ≤ m := by unfold m; positivity
    linarith only [mul_le_mul_of_nonneg_right p q,fine]
  have diag : (k:ℝ)*(20*m)^(2*k) ≤ n := by
    calc
      _ ≤ (M:ℝ)*(20*m)^(2*M) := by
        apply mul_le_mul (by exact_mod_cast km) (pow_le_pow_right₀ (by linarith) (by omega))
          (by positivity) mp.le
      _ = (n:ℝ) := by
        rw [show 20*m=z by unfold m;ring,zpwr,mul_div_cancel₀ _ mp.ne']
  obtain ⟨r,E,c,w⟩ := uniform_power hA hB hC hD hn ep es mg an bn cn dn lo hi l u rank size fine diag
  refine ⟨r,E,?_,w⟩
  have c' : e^2*E.card*z ≤ 12800*(n:ℝ) := by
    unfold m at c
    linarith only [c]
  apply le_of_mul_le_mul_right _ zp
  refine c'.trans (le_of_eq ?_)
  change _ = 12800*(M:ℝ)^a * (n:ℝ)^(1-a) * ((n:ℝ)/M)^a
  rw [Real.rpow_sub np,Real.rpow_one,Real.div_rpow np.le mp.le]
  have u1 : (M:ℝ)^a ≠ 0 := by positivity
  have u2 : (n:ℝ)^a ≠ 0 := by positivity
  rw [show 12800*(M:ℝ)^a*((n:ℝ)/(n:ℝ)^a)*((n:ℝ)^a/(M:ℝ)^a) =
      12800*n * (((M:ℝ)^a/(M:ℝ)^a)*((n:ℝ)^a/(n:ℝ)^a)) by ring,
    div_self u1,div_self u2,mul_one,mul_one]

#print axioms power_saving
end Echo357
