import FixedLanguage

/-! Eliminate remainder, bitwise union, and exclusive-or from the operation set. -/
namespace E1189

inductive Basic : (ℕ → ℕ) → Prop
  | var : Basic (fun k => k)
  | lit (c : ℕ) : Basic (fun _ => c)
  | add {f g : ℕ → ℕ} : Basic f → Basic g → Basic (fun k => f k + g k)
  | sub {f g : ℕ → ℕ} : Basic f → Basic g → Basic (fun k => f k - g k)
  | mul {f g : ℕ → ℕ} : Basic f → Basic g → Basic (fun k => f k * g k)
  | div {f g : ℕ → ℕ} : Basic f → Basic g → Basic (fun k => f k / g k)
  | pow {f g : ℕ → ℕ} : Basic f → Basic g → Basic (fun k => f k ^ g k)
  | band {f g : ℕ → ℕ} : Basic f → Basic g → Basic (fun k => f k &&& g k)

namespace Basic
set_option maxHeartbeats 1200000

private theorem low_bit (x : ℕ) : (x.testBit 0).toNat = x % 2 := by
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;> simp [h]

private theorem sum_by_bits (a b c d : ℕ)
    (e : ∀ j, (a.testBit j).toNat + (b.testBit j).toNat =
      (c.testBit j).toNat + (d.testBit j).toNat) : a+b = c+d := by
  suffices h : ∀ n, a < n → b < n → c < n → d < n → a+b = c+d by
    exact h (a+b+c+d+1) (by omega) (by omega) (by omega) (by omega)
  intro n
  induction n generalizing a b c d with
  | zero => omega
  | succ n ih =>
    intro ha hb hc hd
    by_cases u : n = 0
    · omega
    have hi := ih (a/2) (b/2) (c/2) (d/2) (by
      intro j
      simpa only [Nat.testBit_succ] using e j.succ)
      (by omega) (by omega) (by omega) (by omega)
    have lo := e 0
    simp only [low_bit] at lo
    omega

theorem or_eq (x y : ℕ) : (x ||| y) = x+y - (x &&& y) := by
  have e : (x ||| y) + (x &&& y) = x + y := by
    apply sum_by_bits
    intro j
    rw [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit j <;> cases y.testBit j <;> decide
  omega

theorem xor_eq (x y : ℕ) : (x ^^^ y) = (x ||| y) - (x &&& y) := by
  have e : (x ^^^ y) + (x &&& y) = (x ||| y) + 0 := by
    apply sum_by_bits
    intro j
    rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
    cases x.testBit j <;> cases y.testBit j <;> decide
  omega

theorem of_term {f : ℕ → ℕ} (h : Term f) : Basic f := by
  induction h with
  | var => exact var
  | lit n => exact lit n
  | add _ _ a b => exact add a b
  | sub _ _ a b => exact sub a b
  | mul _ _ a b => exact mul a b
  | div _ _ a b => exact div a b
  | pow _ _ a b => exact pow a b
  | band _ _ a b => exact band a b
  | mod _ _ a b =>
    simp only [Nat.mod_eq_sub_div_mul]
    exact sub a (mul (div a b) b)
  | bor _ _ a b =>
    simp only [or_eq]
    exact sub (add a b) (band a b)
  | bxor _ _ a b =>
    simp only [xor_eq,or_eq]
    exact sub (sub (add a b) (band a b)) (band a b)

end Basic

theorem basic_membership : Basic explicitM := Basic.of_term membership

#print axioms basic_membership
end E1189
