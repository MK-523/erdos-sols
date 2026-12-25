import Exact
import Mathlib.Algebra.BigOperators.Ring.Finset
/-! A window of 2^k consecutive test points suffices, regardless of modulus sizes.
Use integer-valued translating functions in place of complex roots of unity. -/
namespace E1189.Packed
open Finset
set_option maxHeartbeats 1400000
namespace Window
abbrev Vec := ℕ → ℤ

def bump (T : Finset ℕ) (v : Vec) : Vec := fun d => if d ∈ T then v d + 1 else v d

theorem bump_comm (S T : Finset ℕ) (v : Vec) : bump S (bump T v) = bump T (bump S v) := by
  funext d
  by_cases a : d ∈ S <;> by_cases b : d ∈ T <;> simp [bump,a,b]

theorem propagate (A : Finset (Finset ℕ)) (f : Finset ℕ → ℕ → Vec → ℤ)
    (step : ∀ T x v, f T (x+1) v = f T x (bump T v))
    (start : ∀ x < A.card, ∀ v, (∑ T ∈ A, f T x v) = 0) :
    ∀ x v, (∑ T ∈ A, f T x v) = 0 := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp
  | @insert C A h ih =>
    let g := fun T x v => f T (x+1) v - f T x (bump C v)
    have gs : ∀ T x v, g T (x+1) v = g T x (bump T v) := by
      intro T x v
      unfold g
      rw [step T (x+1),step T x (bump C v),bump_comm T C]
    have eq (x : ℕ) (v : Vec) : (∑ T ∈ A, g T x v) =
        (∑ T ∈ insert C A, f T (x+1) v) - (∑ T ∈ insert C A, f T x (bump C v)) := by
      unfold g
      rw [sum_sub_distrib,sum_insert h,sum_insert h,step C]
      omega
    rw [card_insert_of_notMem h] at start
    have init : ∀ x < A.card, ∀ v, (∑ T ∈ A, g T x v) = 0 := by
      intro x hx v
      rw [eq,start _ (by omega),start _ (by omega),sub_self]
    intro x
    induction x with
    | zero => exact start 0 (by omega)
    | succ x hx =>
      intro v
      have r := ih g gs init x v
      rw [eq,hx,sub_zero] at r
      exact r

def atom (v : Vec) (d x : ℕ) : ℤ := (v d + x) % (d:ℤ)

variable (S : Finset ℕ) (a : ℕ → ℕ)

def value (x : ℕ) (v : Vec) : ℤ := ∏ d ∈ S, (atom v d x - atom v d (a d))

def term (T : Finset ℕ) (x : ℕ) (v : Vec) : ℤ :=
  (∏ d ∈ T, atom v d x) * ∏ d ∈ S \ T, -atom v d (a d)

theorem expand (x : ℕ) (v : Vec) : value S a x v = ∑ T ∈ S.powerset, term S a T x v := by
  unfold value term
  simp only [sub_eq_add_neg]
  exact prod_add (fun d => atom v d x) (fun d => -atom v d (a d)) S

theorem shift (T : Finset ℕ) (x : ℕ) (v : Vec) :
    term S a T (x+1) v = term S a T x (bump T v) := by
  unfold term
  refine congrArg₂ (· * ·) (prod_congr rfl ?_) (prod_congr rfl ?_)
  · intro d hd
    simp only [atom,bump,if_pos hd,Nat.cast_add,Nat.cast_one]
    congr 1
    omega
  intro d hd
  simp only [atom,bump,if_neg (mem_sdiff.mp hd).2]

theorem vanish {x : ℕ} (v : Vec) {d : ℕ} (hd : d ∈ S)
    (hit : (x:ℤ) ≡ (a d:ℤ) [ZMOD (d:ℤ)]) : value S a x v = 0 :=
  prod_eq_zero hd (sub_eq_zero.mpr (hit.add_left (v d)))

theorem detect {x : ℕ} (h : value S a x (fun _ => 0) = 0) :
    ∃ d ∈ S, (x:ℤ) ≡ (a d:ℤ) [ZMOD (d:ℤ)] := by
  by_contra! no
  have nz : value S a x (fun _ => 0) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro d hd
    simp only [atom,zero_add,ne_eq,sub_eq_zero]
    exact no d hd
  exact nz h

theorem complete (start : ∀ x : ℕ, x < 2^S.card → ∃ d ∈ S, (x:ℤ) ≡ (a d:ℤ) [ZMOD (d:ℤ)]) :
    ∀ x : ℕ, ∃ d ∈ S, (x:ℤ) ≡ (a d:ℤ) [ZMOD (d:ℤ)] := by
  have init : ∀ x < S.powerset.card, ∀ v, (∑ T ∈ S.powerset, term S a T x v) = 0 := by
    rw [card_powerset]
    intro x hx v
    obtain ⟨d,hd,e⟩ := start x hx
    rw [←expand]
    exact vanish S a v hd e
  intro x
  apply detect S a
  rw [expand]
  exact propagate _ _ (shift S a) init _ _

end Window

theorem covers_short {S : Finset ℕ} {k R : ℕ} (v : Valid S) (len : S.card ≤ k)
    (hr : 2^k ≤ R) (a : ℕ → ℕ) (cover : ∀ x < R, ∃ d ∈ S, ∃ q : ℕ, d*q + a d = x) :
    Covers S := by
  have start : ∀ x : ℕ, x < 2^S.card → ∃ d ∈ S, (x:ℤ) ≡ (a d:ℤ) [ZMOD (d:ℤ)] := by
    intro x hx
    obtain ⟨d,hd,q,e⟩ := cover x (hx.trans_le ((Nat.pow_le_pow_right (by decide) len).trans hr))
    refine ⟨d,hd,?_⟩
    unfold Int.ModEq
    rw [←e,Nat.cast_add,Nat.cast_mul,add_comm,Int.add_mul_emod_self_left]
  refine ⟨fun d => a d, fun x => ?_⟩
  have good : ∀ d ∈ S.toList, 1 < d := fun d hd => v d (Finset.mem_toList.mp hd)
  have pos : (0 : ℤ) < period S.toList := Int.natCast_pos.mpr (period_pos S.toList good)
  have hm := Int.emod_nonneg x pos.ne'
  obtain ⟨d,hd,e⟩ := Window.complete S a start (x % (period S.toList : ℤ)).toNat
  have dv : (d : ℤ) ∣ ↑(period S.toList) :=
    Int.natCast_dvd_natCast.mpr (dvd_period (Finset.mem_toList.mpr hd))
  refine ⟨d,hd,?_⟩
  unfold Int.ModEq at *
  rw [← Int.emod_emod_of_dvd x dv,←Int.toNat_of_nonneg hm]
  exact e

#print axioms Window.propagate
#print axioms covers_short
end E1189.Packed
