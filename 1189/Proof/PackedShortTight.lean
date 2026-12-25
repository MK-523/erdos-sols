import PackedShort

/-! The universal consecutive window length `2^k` is best possible, even when
we allow a completely different assignment of residues after testing the window. -/
namespace E1189.Packed
open Finset

private theorem small_dyadic (k x : ℕ) (h : x < 2^k-1) :
    ∃ i < k, ∃ q : ℕ, 2^(i+1)*q + (2^i-1) = x := by
  induction k generalizing x with
  | zero => simp at h
  | succ k ih =>
    have rem := Nat.mod_add_div x 2
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · exact ⟨0,by omega,x/2,by norm_num; omega⟩
    rw [pow_succ'] at h
    obtain ⟨i,hi,q,e⟩ := ih (x/2) (by omega)
    refine ⟨i+1,by omega,q,?_⟩
    rw [pow_succ' 2 (i+1), Nat.mul_assoc]
    have pos := Nat.two_pow_pos i
    rw [pow_succ' 2 i] at e ⊢
    omega

private theorem missing_dyadic (a : ℕ → ℤ) (k : ℕ) :
    ∃ x : ℤ, ∀ i < k, ¬ x ≡ a (2^(i+1)) [ZMOD ((2^(i+1) : ℕ) : ℤ)] := by
  induction k with
  | zero => exact ⟨0,fun i hi => by omega⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := ih
    by_cases c : x ≡ a (2^(k+1)) [ZMOD ((2^(k+1) : ℕ) : ℤ)]
    · refine ⟨x + (↑(2^k : ℕ) : ℤ),fun i hi eq => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with u | u
      · have same : x ≡ x + (↑(2^k : ℕ) : ℤ) [ZMOD ((2^(i+1) : ℕ) : ℤ)] := by
          rw [Int.modEq_iff_dvd,add_sub_cancel_left]
          exact Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow _ u)
        exact hx i u (same.trans eq)
      · subst i
        have dvd := (c.trans eq.symm).dvd
        rw [add_sub_cancel_left] at dvd
        have ge := Nat.le_of_dvd (Nat.two_pow_pos k) (Int.natCast_dvd_natCast.mp dvd)
        exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k)).not_ge ge
    refine ⟨x,fun i hi => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with u | u
    · exact hx _ u
    subst i
    exact c

theorem window_sharp (k : ℕ) :
    ∃ (S : Finset ℕ) (a : ℕ → ℕ), Valid S ∧ S.card = k ∧ ¬ Covers S ∧
      ∀ x < 2^k-1, ∃ d ∈ S, ∃ q : ℕ, d*q + a d = x := by
  let S := (range k).image (fun i => 2^(i+1) : ℕ → ℕ)
  refine ⟨S,fun d => d/2-1,?_,?_,?_,?_⟩
  · intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact Nat.one_lt_two_pow (by omega)
  · have inj : Function.Injective (fun i => 2^(i+1) : ℕ → ℕ) :=
      fun _ _ e => Nat.succ.inj (Nat.pow_right_injective (by decide : 2 ≤ 2) e)
    unfold S
    rw [card_image_of_injective _ inj,card_range]
  · rintro ⟨a,ha⟩
    obtain ⟨x,hx⟩ := missing_dyadic a k
    obtain ⟨d,hd,eq⟩ := ha x
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact hx i (mem_range.mp hi) eq
  intro x hx
  obtain ⟨i,hi,q,e⟩ := small_dyadic k x hx
  refine ⟨2^(i+1),mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩,q,?_⟩
  have E : 2^(i+1)/2 = 2^i := by rw [pow_succ,Nat.mul_div_cancel _ (by decide)]
  simpa only [E] using e

#print axioms window_sharp
end E1189.Packed
