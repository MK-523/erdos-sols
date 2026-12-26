import CollisionCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! An elementary finite sieve. Multiply the exceptional set by numbers
congruent to one modulo B, working modulo a common multiple N. -/
namespace Credit357
open Finset
set_option maxHeartbeats 3000000
variable {A : Finset ℕ} {N B H K p q x : ℕ}

def Escapes (H K x : ℕ) : Prop := ∀ d : ℕ, H ≤ d → d ≤ K → d%2=1 → ¬d ∣ x

def dilateSet (A : Finset ℕ) (N p : ℕ) : Finset ℕ := A.image (fun x => p*x%N)

theorem dilate_size (np : 0 < N) (pp : 0 < p) (sub : ∀ x ∈ A, x < N) :
    A.card ≤ p * (dilateSet A N p).card := by
  have count : p * (dilateSet A N p).card = ((range p) ×ˢ dilateSet A N p).card := by simp
  rw [count]
  apply card_le_card_of_injOn (fun x : ℕ => (p*x/N,p*x%N))
  · intro x hx
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul np).mpr
      (Nat.mul_lt_mul_of_pos_left (sub x hx) pp)),mem_image_of_mem _ hx⟩
  · intro x _ y _ eq
    obtain ⟨e,f⟩ := Prod.mk.inj eq
    have h := Nat.mod_add_div (p*x) N
    rw [e,f,Nat.mod_add_div] at h
    exact Nat.eq_of_mul_eq_mul_left pp h.symm

lemma escape_gcd (smooth : ∀ d, 0 < d → d < H → d ∣ B)
    (even : 2 ∣ B) (t : ℕ) (size : B*t+1 ≤ K)
    (esc : Escapes H K x) : Nat.gcd (B*t+1) x = 1 := by
  let g := Nat.gcd (B*t+1) x
  have d : g ∣ B*t+1 := Nat.gcd_dvd_left _ _
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have odd : g%2=1 := by
    by_contra! no
    have e : 2 ∣ g := Nat.dvd_of_mod_eq_zero (by omega)
    have a := Nat.mod_eq_zero_of_dvd (e.trans d)
    have b := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left even t)
    omega
  have small : g < H := by
    by_contra! big
    exact esc g big ((Nat.le_of_dvd (by omega) d).trans size) odd (Nat.gcd_dvd_right _ _)
  have c : g ∣ B*t := dvd_mul_of_dvd_left (smooth g gp small) t
  have one : g ∣ 1 := (Nat.dvd_add_iff_right c).mpr d
  exact Nat.eq_one_of_dvd_one one

lemma dilate_divisor (pn : p ∣ N)
    (good : ∀ x ∈ A, Nat.gcd p x = 1) {z : ℕ}
    (hp : z ∈ dilateSet A N p) (hq : z ∈ dilateSet A N q) : p ∣ q := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hp
  obtain ⟨b,hb,eq⟩ := mem_image.mp hq
  have d : p ∣ q*b := by
    apply (Nat.dvd_mod_iff pn).mp
    rw [eq]
    exact (Nat.dvd_mod_iff pn).mpr (Nat.dvd_mul_right _ _)
  have h := Nat.dvd_gcd (Nat.dvd_mul_left p q) d
  rw [Nat.mul_comm q p, Nat.mul_comm q b, Nat.gcd_mul_right, good b hb, Nat.one_mul] at h
  exact h

#print axioms dilate_size
#print axioms escape_gcd
#print axioms dilate_divisor
end Credit357
