import PackedLaneDigit

/-! Counting solutions of a linear divisibility test by two remainders. -/
namespace E1189.Pure
open Finset
set_option maxHeartbeats 1600000

def measured (a b : ℕ) : ℕ :=
  let X := a+2
  (((X^b)^a - 1)/(X^b-1)) % (X^a-1) % X

private theorem add_rems {m n : ℕ} {f g : ℕ → ℕ} (h : ∀ i, f i ≡ g i [MOD m]) :
    (∑ i ∈ range n, f i) ≡ (∑ i ∈ range n, g i) [MOD m] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact ih.add (h n)

theorem measured_spec {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    measured a b = ((range a).filter (fun i => a ∣ b*i)).card := by
  let X := a+2
  have big : 1 < X := by unfold X;omega
  have pos : 0 < X := by omega
  have ht : 1 < X^a := Nat.one_lt_pow ha.ne' big
  have wrap : X^a ≡ 1 [MOD X^a-1] :=
    ((Nat.modEq_iff_dvd' ht.le).mpr (dvd_refl _)).symm
  have red (i : ℕ) : (X^b)^i ≡ X^(b*i%a) [MOD X^a-1] := by
    have h := (wrap.pow (b*i/a)).mul_right (X^(b*i%a))
    rw [one_pow,one_mul,←pow_mul,←pow_add,Nat.div_add_mod] at h
    rwa [←pow_mul]
  let S := ∑ i ∈ range a, X^(b*i%a)
  have small : S < X^a - 1 := by
    have bd : S ≤ a * X^(a-1) := by
      have step (n : ℕ) : (∑ i ∈ range n, X^(b*i%a)) ≤ n * X^(a-1) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [sum_range_succ,Nat.succ_mul]
          exact Nat.add_le_add ih (Nat.pow_le_pow_right pos
            (by have := Nat.mod_lt (b*n) ha;omega))
      exact step a
    have eq : X^a = a*X^(a-1) + 2*X^(a-1) := by
      rw [←add_mul,show a+2 = X from rfl,←pow_succ',Nat.sub_add_cancel ha]
    have ex : 0 < X^(a-1) := Nat.pow_pos pos
    omega
  have strip (i : ℕ) : X^(b*i%a) ≡ (if a ∣ b*i then 1 else 0) [MOD X] := by
    split
    · next h => rw [Nat.mod_eq_zero_of_dvd h,pow_zero]
    · next h =>
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self X
        (fun e => h (Nat.dvd_of_mod_eq_zero e)))
  change (((X^b)^a - 1)/(X^b-1)) % (X^a-1) % X = _
  rw [Packed.geo_sum (Nat.one_lt_pow hb.ne' big),
    show (∑ i ∈ range a, (X^b)^i) % (X^a-1) = S % (X^a-1) from add_rems red,
    Nat.mod_eq_of_lt small]
  have e : S % X = (∑ i ∈ range a, if a ∣ b*i then 1 else 0) % X := add_rems strip
  rw [e,←sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,Nat.mod_eq_of_lt]
  exact (card_filter_le (range a) (fun i => a ∣ b*i)).trans_lt
    (show (range a).card < X by rw [card_range];unfold X;omega)


theorem measured_fact {a b d u : ℕ} (ha : 0 < a) (hb : 0 < b) (e : a = d*u)
    (dv : d ∣ b) (hc : u.Coprime b) : measured a b = d := by
  have hu : 0 < u := Nat.pos_of_dvd_of_pos (show u ∣ a by rw [e];exact dvd_mul_left _ _) ha
  have h : ((range a).filter (fun i => a ∣ b*i)) = (range d).image (fun j => u*j) := by
    ext i
    rw [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hi,div⟩
      have du : u ∣ a := by rw [e];exact dvd_mul_left _ _
      obtain ⟨j,rfl⟩ := hc.dvd_of_dvd_mul_left (dvd_trans du div)
      rw [e,Nat.mul_comm d] at hi
      exact ⟨j,mem_range.mpr (Nat.lt_of_mul_lt_mul_left hi),rfl⟩
    rintro ⟨j,hj,rfl⟩
    rw [e,Nat.mul_comm d,Nat.mul_left_comm b]
    exact ⟨Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hu,
      Nat.mul_dvd_mul_left u (dvd_mul_of_dvd_left dv _)⟩
  rw [measured_spec ha hb,h,card_image_of_injective _ (fun _ _ h => Nat.mul_left_cancel hu h),
    card_range]

#print axioms measured_fact
end E1189.Pure
