import PowerPeriod
import Isolate

namespace E552.Gap

theorem isolated_two_power (c L : Nat) :
    ∃ n : Nat, L < n ∧ c < 2^n ∧
      ∀ i : Nat, 1 ≤ i → i ≤ c →
        ¬ IsPrimePower (2^n-i) ∧ ¬ IsPrimePower (2^n+i) :=
  isolate_using (fun {_} odd big => odd_period odd big) c L

theorem endpoint_size (k c d q : Nat)
    (hq : q = k+c+1) (hd : k = d+c) :
    q*d + c^2 = k^2 + d := by
  rw [hq, hd]
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul]
  rw [Nat.mul_comm c d]
  omega

theorem endpoint_window (c L : Nat) :
    ∃ n k d : Nat, L < n ∧ c^2 ≤ 2^n ∧
      2^n = k+c+1 ∧ k = d+c ∧ 0 < d ∧
      2^n * d + c^2 = k^2 + d ∧
      ∀ x, k ≤ x → x ≤ k+c → ¬ IsPrimePower x := by
  obtain ⟨n,hn,hq,h⟩ := isolated_two_power (c*c+2*c+2) L
  let k := 2^n-(c+1)
  let d := k-c
  have he : 2^n = k+c+1 := by dsimp [k]; omega
  have hd : k = d+c := by dsimp [d]; omega
  refine ⟨n,k,d,hn,by rw [Nat.pow_two]; omega,he,hd,by omega,
      endpoint_size k c d (2^n) he hd,?_⟩
  intro x hxl hxu
  have hh := (h (2^n-x) (by omega) (by omega)).1
  rwa [show 2^n-(2^n-x) = x by omega] at hh

#print axioms E552.Gap.isolated_two_power
#print axioms E552.Gap.endpoint_window
end E552.Gap
