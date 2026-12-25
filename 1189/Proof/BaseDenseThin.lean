import BaseDenseAux

/-! # A uniform small-density bound for individual medium groups

The primes in one short bin all divide the same central binomial
coefficient. Hence the ratio of the bin cardinality to its least
prime is arbitrarily small, with a fully integral threshold.
-/
namespace E1189.Dense.Numeric
open Finset SharpTail Aux
set_option maxHeartbeats 2400000
variable {t b x K p q a m n A : ℕ} {s : Scale t} {P : Finset ℕ}


theorem not_factorial (hp : Nat.Prime p) (hn : n < p) : ¬p ∣ n.factorial := by
  induction n with
  | zero => exact hp.not_dvd_one
  | succ n ih =>
    intro dv
    rw [Nat.factorial_succ] at dv
    exact (hp.dvd_mul.mp dv).elim
      (fun h => hn.not_ge (Nat.le_of_dvd (Nat.succ_pos n) h)) (ih (by omega))

theorem middle_dvd (hp : Nat.Prime p) (lo : n < p) (hi : p ≤ 2*n) :
    p ∣ (2*n).choose n := by
  have h := Nat.dvd_factorial hp.pos hi
  rw [←Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega),
    show 2*n-n=n by omega] at h
  exact (hp.dvd_mul.mp ((hp.dvd_mul.mp h).resolve_right (not_factorial hp lo))).resolve_right
    (not_factorial hp lo)

theorem product_dvd {z : ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (hd : ∀ p ∈ P, p ∣ z) :
    (∏ p ∈ P,p) ∣ z := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P h ih =>
    have pr : ∀ q ∈ P, Nat.Prime q := fun _ hq => hp _ (mem_insert_of_mem hq)
    have cop : p.Coprime (∏ q ∈ P,q) :=
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes (hp _ (mem_insert_self _ _)) (pr q hq)).mpr (by rintro rfl;contradiction)
    rw [prod_insert h]
    exact cop.mul_dvd_of_dvd_of_dvd (hd _ (mem_insert_self _ _))
      (ih pr (fun _ hq => hd _ (mem_insert_of_mem hq)))

theorem short_thin (hp : ∀ p ∈ P, Nat.Prime p) (big : ∀ p ∈ P, 2^a ≤ p)
    (lo : ∀ p ∈ P, n < p) (hi : ∀ p ∈ P, p ≤ 2*n) : a * P.card ≤ 2*n := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul]
  apply (pow_card_le_prod _ (fun p => p) _ big).trans
  apply le_trans _ (Nat.choose_le_two_pow (2*n) n)
  exact Nat.le_of_dvd (Nat.choose_pos (by omega : n ≤ 2*n))
    (product_dvd hp (fun p h => middle_dvd (hp p h) (lo p h) (hi p h)))

theorem medium_thin {c d : ℕ} (M : Medium b d c K t x) (hk : 2 ≤ K) (hd : 1 ≤ d)
    (hb : 8 ≤ b) (ha : 2^(2*a) ≤ b)
    {i : M.ι} (hi : i ∈ M.I) (hq : q ∈ M.G i) :
    a * (M.G i).card ≤ q := by
  have mem (p : ℕ) (hp : p ∈ M.G i) : p ∈ band (b^d) (b^c) := by
    rw [←M.exact_band]
    exact mem_biUnion.mpr ⟨i,hi,hp⟩
  have big (p) (hp : p ∈ M.G i) : b ≤ p :=
    (Nat.le_self_pow (by omega : d ≠ 0) _).trans (mem_Ioc.mp (mem_filter.mp (mem p hp)).1).1.le
  have rate (p) (hp : p ∈ M.G i) : 2 * M.U i ≤ 3*p := by
    have h := (M.fits i hi p hp).2
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < K)
    rw [Nat.mul_left_comm K 2,Nat.mul_left_comm K 3]
    rw [Nat.add_mul,one_mul] at h
    have := Nat.mul_le_mul_right p hk
    omega
  have bound := short_thin (P:=M.G i) (a:=2*a) (n:=M.U i/2+1)
    (fun _ h => band_prime (mem _ h)) (fun _ h => ha.trans (big _ h))
    (fun p h => by have := big _ h;have := rate _ h;omega)
    (fun p h => by have := (M.fits i hi p h).1;omega)
  rw [Nat.mul_assoc] at bound
  have := rate q hq
  have := big q hq
  omega

#print axioms medium_thin
end E1189.Dense.Numeric
