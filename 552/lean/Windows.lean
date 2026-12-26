import Tower
import TowersGap
import FermatLift
import SmallDivisor

namespace E552.Gap

theorem tower_window (c L : Nat) :
    ∃ r t : Nat, L < r ∧ 0 < t ∧
      ∀ n i : Nat, 0 < i → i ≤ c → ¬ IsPrimePower (size (r+t*n)-i) := by
  exact large_progression (fun {_} hp ho a => fermat_lift hp ho a)
    (fun {_ _} hx ho hr => small_divisor hx ho hr) c L

theorem tower_lower (r c : Nat) (big : c^2 + 2*c + 2 < size r) :
    let k := size r-(c+1)
    ¬ Forces (k^2+(k-c)) (k^2) := by
  obtain ⟨K, F, ⟨all⟩⟩ := tower r
  letI : CharTwoField K := F
  intro k
  apply field_lower (q := size r) (c := c) (k := k) (d := k-c) all
  · apply endpoint_size <;> dsimp [k] <;> omega
  · change k-c+1 ≤ size r ∧ (c = 0 ∨ k-c+2 ≤ size r)
    dsimp [k]
    omega
  · change c^2 ≤ size r
    omega

theorem every_offset (L w : Nat) :
    ∃ r t : Nat, L < r ∧ 0 < t ∧
      ∀ n : Nat, let q := size (r+t*n)
      (∀ i, 0 < i → i ≤ w+1 → ¬ IsPrimePower (q-i)) ∧
      (∀ c, c ≤ w → let k := q-(c+1)
        c < k ∧ (∀ x, k ≤ x → x ≤ k+c → ¬ IsPrimePower x) ∧
        ¬ Forces (k^2+(k-c)) (k^2)) := by
  obtain ⟨r,t,h,hp,ht⟩ := tower_window (w+1) (L + w^2 + 2*w + 2)
  refine ⟨r,t,by omega,hp,?_⟩
  intro n q
  refine ⟨ht n,?_⟩
  intro c hc k
  have lo : r+t*n < q :=
    Nat.lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self
  have c2 : c^2 ≤ w^2 := by
    rw [Nat.pow_two,Nat.pow_two]
    exact Nat.mul_le_mul hc hc
  have big : c^2+2*c+2 < q := by omega
  refine ⟨by dsimp [k]; omega,?_,tower_lower _ _ big⟩
  intro x hxl hxu
  dsimp [k] at hxl hxu
  have no := ht n (q-x) (by omega) (by omega)
  change ¬ IsPrimePower (q-(q-x)) at no
  rwa [show q-(q-x) = x by omega] at no

#print axioms E552.Gap.tower_window
#print axioms E552.Gap.tower_lower
#print axioms E552.Gap.every_offset
end E552.Gap
