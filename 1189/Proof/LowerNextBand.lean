import LowerNextCount
import PrimeBands
import Root

/-!
# An additive correction of order at least x^(2/3−ε)

For each integer t≥2 the primal sieve leaves at least
x^((4t−4)/(6t)) additional missing moduli for all sufficiently
large x. This is expressed using integer powers. The previous
finite candidate bound was based on primes above √x.
-/
noncomputable section
namespace E1189.SharpPool
open Finset
open scoped Classical
set_option maxHeartbeats 1500000

variable {x d p q : ℕ}


open E1189.Simple FactorialSieve
variable {u s r k t : ℕ}

/-- For any fixed positive r, sufficiently large u gives at least
u^r/(2(r+1)) primes in (u^r,u^(r+1)]. -/
theorem abundant (hr : 1 ≤ r) (hs : 16*r ≤ s) (hu : 2 ≤ u) (su : s^(2*s) ≤ u) :
    u^r ≤ 2*(r+1)*(band u r).card := by
  let n := (u^r)^2
  have root : n.sqrt = u^r := Nat.sqrt_eq' _
  have pos : 0 < u := by omega
  have yl : u^(r+1) ≤ n := by
    unfold n
    rw [← pow_mul]
    exact Nat.pow_le_pow_right pos (by omega)
  have pp := prefixBound (n:=n) (i:=1) (b:=u) (r:=r) (s:=s)
    hu hr (by decide) hr (by omega) su rfl (by omega) yl
  let A := n.factorial.primeFactors.filter (fun p => n.sqrt < p ∧ p ≤ u^(r+1))
  have incl : A ⊆ band u r := by
    intro p hp
    obtain ⟨hm,hp,hp'⟩ := mem_filter.mp hp
    rw [root] at hp
    exact mem_band.mpr ⟨Nat.prime_of_mem_primeFactors hm,hp,hp'⟩
  have z : (∑ p ∈ A, depth u r p * (u^(r+1)/p)) ≤ (r+1)*u*(band u r).card := by
    rw [Nat.mul_comm ((r+1)*u) _,← smul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset incl)
    apply sum_le_sum
    intro p hp
    obtain ⟨pr,lo,hi⟩ := mem_band.mp (incl hp)
    apply Nat.mul_le_mul ((depth_le_iff r _ hu pr.one_lt).mpr hi)
    apply Nat.le_of_mul_le_mul_right _ pr.pos
    exact (Nat.div_mul_le_self _ _).trans (by rw [pow_succ']; exact Nat.mul_le_mul_left _ lo.le)
  rw [Nat.mul_one] at pp
  have pay := pp.trans (Nat.add_le_add_left (Nat.mul_le_mul_left s z) _)
  have err := Nat.mul_le_mul_right (u^(r+1)) hs
  rw [show 16*r = 2*(8*r) by omega, Nat.mul_assoc 2] at err
  apply Nat.le_of_mul_le_mul_left _ (show 0 < s by omega)
  apply Nat.le_of_mul_le_mul_right _ pos
  have e1 : s * u^r * u = s * u^(r+1) := by rw [pow_succ,Nat.mul_assoc]
  have e2 : s * (2*(r+1)*(band u r).card) * u = 2*(s*((r+1)*u*(band u r).card)) := by ring
  rw [e1,e2]
  omega

theorem window (ht : 2 ≤ t) (hu : 2 ≤ u) (xl : u^(6*t) ≤ x) (xh : x ≤ 2*u^(6*t))
    (ph : p ∈ band u (2*t+1)) :
    p ∈ primes x ∧ x / ban x p ≥ u^(2*t-4) ∧ p ∉ largePrimes x := by
  obtain ⟨pr,lo,hi⟩ := mem_band.mp ph
  have pos : 0 < u := by omega
  have sq : p^2 * u^(2*t-4) ≤ x := by
    apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi 2))
    rw [← pow_mul, ← pow_add,show (2*t+1+1)*2 + (2*t-4) = 6*t by omega]
    exact xl
  have pl : p^2 ≤ x := (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)).trans sq
  have high : x < p^2 * (p+1) := by
    have h := Nat.pow_le_pow_left lo.le 3
    rw [← pow_mul] at h
    have ch : 2*u^(6*t) ≤ u^((2*t+1)*3) := by
      apply le_trans (Nat.mul_le_mul_right _ hu)
      rw [← pow_succ']
      exact Nat.pow_le_pow_right pos (by omega)
    apply lt_of_le_of_lt (xh.trans (ch.trans h))
    rw [show (3:ℕ)=2+1 by decide,pow_succ]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.pow_pos pr.pos)
  refine ⟨mem_primes.mpr ⟨pr,(Nat.le_self_pow (by decide : 2 ≠ 0) p).trans pl⟩,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le (pr.pos.trans_le (ban_large x pr))).mpr
    rw [Nat.mul_comm]
    apply le_trans _ sq
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.pow_pos pr.pos) (ban_dvd (e:=1) high))
  · intro mem
    exact (mem_filter.mp mem).2.2.not_ge (by rwa [pow_two] at pl)

#print axioms abundant
#print axioms window
end E1189.SharpPool
