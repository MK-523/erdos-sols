import SharpTailSquareLoss
import WideBaseSupply

/-! # Factorization of the retained moduli

Outside the explicitly counted losses, the small part divides the constructed
period, and the remaining prime factors occur once each, in distinct bins.
-/
noncomputable section
namespace E1189.SharpTail
open Finset
set_option maxHeartbeats 1500000
variable {P : Finset ℕ} {x A B p q : ℕ}

open scoped Classical
open Chain Chain.Digits Construct.Data.WideBase
variable {n y z : ℕ} {E : Finset ℕ}

/-- All prime factors strictly above a cutoff. -/
def outer (n y : ℕ) := n.primeFactors.filter (y < ·)

def piece (n y z : ℕ) := (outer n y).filter (· ≤ z)

theorem smooth_dvd (n y : ℕ) : smooth y n ∣ n := by
  by_cases h : n = 0
  · rw [h]
    exact dvd_zero _
  apply dvd_trans (prod_dvd_prod_of_subset _ n.primeFactors
    (fun p => p^n.factorization p) (filter_subset _ _))
  exact dvd_of_eq (Nat.prod_primeFactors_pow_factorization h).symm

theorem smooth_pos (n y : ℕ) : 0 < smooth y n :=
  prod_pos fun _ hq => Nat.pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).pos

private theorem small_factor {s : Finset ℕ} (h : ∀ q ∈ s, q.Prime ∧ q ≤ y)
    (hp : p.Prime) (dv : p ∣ ∏ q ∈ s, q^n.factorization q) : p ≤ y := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty] at dv; exact (hp.not_dvd_one dv).elim
  | @insert q s hq ih =>
    rw [prod_insert hq] at dv
    rcases hp.dvd_mul.mp dv with a|a
    · obtain ⟨pr,le⟩ := h q (mem_insert_self _ _)
      exact ((Nat.dvd_prime pr).mp (hp.dvd_of_dvd_pow a)).resolve_left hp.ne_one ▸ le
    · exact ih (fun r hr => h r (mem_insert_of_mem hr)) a

theorem prime_of_smooth (hp : p.Prime) (dv : p ∣ smooth y n) : p ≤ y :=
  small_factor (n:=n) (fun _ h => ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp h).1,
    (mem_filter.mp h).2⟩) hp dv

theorem smooth_period (hn : n ∈ Icc 1 x) (he : n ∉ touched x E)
    (ho : n ∉ overflow x y (band 0 y)) :
    smooth y n ∣ D (expo y) (ns E y) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p j hp hj
  by_cases h : j = 0
  · simp [h]
  have pd := dvd_trans (dvd_pow_self _ h) hj
  have le := prime_of_smooth hp pd
  have dis : p ∉ E := fun ep => he (mem_filter.mpr ⟨hn,p,ep,dvd_trans pd (smooth_dvd _ _)⟩)
  have exp : j ≤ expo y p := by
    by_contra! gt
    have large : 2*y < p^(expo y p+1) := Nat.lt_pow_succ_log_self hp.one_lt _
    have mem : p ∈ band 0 y := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,le⟩,hp⟩
    exact ho (mem_filter.mpr ⟨hn,p,mem,_,large,
      dvd_trans (Nat.pow_dvd_pow _ gt) (dvd_trans hj (smooth_dvd _ _))⟩)
  exact dvd_trans (Nat.pow_dvd_pow _ exp) (top_dvd _ (mem_ns.mpr ⟨hp,le,dis⟩))

theorem exponent_one (hn : n ∈ Icc 1 x) (hs : n ∉ squares x y)
    (hp : p ∈ outer n y) : n.factorization p = 1 := by
  obtain ⟨mem,py⟩ := mem_filter.mp hp
  obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp mem
  have pos := pr.factorization_pos_of_dvd ne dv
  have power : p^n.factorization p ∣ n := by
    apply dvd_trans (dvd_prod_of_mem (fun q => q^n.factorization q) mem)
    exact dvd_of_eq (Nat.prod_primeFactors_pow_factorization ne).symm
  by_contra h
  have big : 2 ≤ n.factorization p := by omega
  exact hs (mem_filter.mpr ⟨hn,p,py,dvd_trans (pow_dvd_pow p big) power⟩)

theorem decompose (hn : n ∈ Icc 1 x) (hs : n ∉ squares x y) :
    n = smooth y n * ∏ p ∈ outer n y, p := by
  have h := Nat.prod_primeFactors_pow_factorization (Nat.ne_of_gt (mem_Icc.mp hn).1)
  rw [← prod_filter_mul_prod_filter_not _ (· ≤ y)] at h
  simp only [not_le] at h
  refine h.trans (congrArg (smooth y n * ·) (prod_congr rfl ?_))
  intro p hp
  simp [exponent_one hn hs hp]

theorem decompose_split (hn : n ∈ Icc 1 x) (hs : n ∉ squares x y) (hy : y ≤ z) :
    n = smooth y n * (∏ q ∈ piece n y z, q) * ∏ p ∈ outer n z, p := by
  refine (decompose hn hs).trans ?_
  rw [mul_assoc, ← prod_filter_mul_prod_filter_not (outer n y) (· ≤ z)]
  have h : (outer n y).filter (fun p => ¬p ≤ z) = outer n z := by
    ext p
    simp only [outer,mem_filter]
    exact ⟨fun ⟨⟨m,_⟩,lt⟩ => ⟨m,lt_of_not_ge lt⟩,
      fun ⟨m,lt⟩ => ⟨⟨m,hy.trans_lt lt⟩,lt.not_ge⟩⟩
  rw [h]
  rfl

theorem outer_dvd (n y : ℕ) : (∏ p ∈ outer n y, p) ∣ n :=
  dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p) (filter_subset _ _))
    (Nat.prod_primeFactors_dvd n)

theorem outer_size (hn : n ∈ Icc 1 x) :
    (y+1)^(outer n y).card ≤ x := by
  rw [← prod_const]
  apply le_trans _ ((Nat.le_of_dvd (mem_Icc.mp hn).1 (outer_dvd n y)).trans (mem_Icc.mp hn).2)
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => (mem_filter.mp hp).2

theorem outer_card {d : ℕ} (hn : n ∈ Icc 1 x) (hx : x < (y+1)^(d+1)) :
    (outer n y).card ≤ d := by
  by_contra! gt
  exact hx.not_ge ((Nat.pow_le_pow_right (Nat.succ_pos y) gt).trans (outer_size hn))

theorem outer_in_band (hn : n ∈ Icc 1 x) : outer n y ⊆ band y x := by
  intro p hp
  obtain ⟨mem,lt⟩ := mem_filter.mp hp
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp mem
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt,
    (Nat.le_of_dvd (mem_Icc.mp hn).1 dv).trans (mem_Icc.mp hn).2⟩,pr⟩

theorem piece_in_band : piece n y z ⊆ band y z := by
  intro p hp
  obtain ⟨mem,le⟩ := mem_filter.mp hp
  obtain ⟨mem,lt⟩ := mem_filter.mp mem
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt,le⟩,Nat.prime_of_mem_primeFactors mem⟩

variable {ι : Type} {I : Finset ι} {G : ι → Finset ℕ} {i : ι}

theorem bin_unique (hn : n ∈ Icc 1 x) (no : n ∉ collisions x I G) (hi : i ∈ I)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (ap : p ∈ G i) (aq : q ∈ G i) : p = q := by
  by_contra ne
  obtain ⟨pr,pd,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨qr,qd,_⟩ := Nat.mem_primeFactors.mp hq
  have dv := ((Nat.coprime_primes pr qr).mpr ne).mul_dvd_of_dvd_of_dvd pd qd
  have mem : p*q ∈ products (G i) :=
    mem_image.mpr ⟨(p,q),mem_product.mpr ⟨ap,aq⟩,rfl⟩
  exact no (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hn,_,mem,dv⟩⟩)

theorem bin_inj (hn : n ∈ Icc 1 x) (no : n ∉ collisions x I G)
    (grp : ℕ → ι) (hpr : P ⊆ n.primeFactors)
    (h : ∀ p ∈ P, grp p ∈ I ∧ p ∈ G (grp p)) : Set.InjOn grp ↑P := by
  intro p hp q hq he
  exact bin_unique hn no (h p hp).1 (hpr hp) (hpr hq) (h p hp).2
    (he.symm ▸ (h q hq).2)

#print axioms bin_inj
#print axioms outer_card
#print axioms smooth_period
#print axioms decompose_split
end E1189.SharpTail
