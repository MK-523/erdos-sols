import Linear

/-!
# Prime contributions through a fixed geometric cutoff

The factorization of y! is split at the same threshold √n for every y.
The contribution above this threshold is bounded using integral powers of b.
The comparison with L!, where L = 2s b^r, accounts for all smaller primes.
-/
namespace E1189.FactorialSieve
open Finset
set_option maxHeartbeats 3000000

/-- Least positive level j with p ≤ b^j for b ≥ 2. The common grid
parameter r does not enter the evaluation of the level. -/
def depth (b _r p : ℕ) : ℕ := Nat.log b (p-1) + 1

theorem le_pow_depth {b : ℕ} (hb : 2 ≤ b) (r p : ℕ) : p ≤ b^(depth b r p) := by
  unfold depth
  have h := Nat.lt_pow_succ_log_self (show 1 < b from hb) (p-1)
  rw [Nat.succ_eq_add_one] at h
  omega

theorem depth_le_iff {b p : ℕ} (r j : ℕ) (hb : 2 ≤ b) (hp : 1 < p) :
    depth b r p ≤ j ↔ p ≤ b^j := by
  unfold depth
  rw [← Nat.lt_iff_add_one_le, Nat.log_lt_iff_lt_pow (show 1 < b from hb) (by omega : p-1 ≠ 0)]
  omega

private theorem smallPrefix {y t L : ℕ} (hy : 0 < y) (ht : t ≤ L) (hL : L ≤ y) :
    (∏ p ∈ y.factorial.primeFactors with p ≤ t, p ^ y.factorial.factorization p)^L ≤
      L.factorial^y * (y^y)^t := by
  let A := y.factorial.primeFactors.filter (· ≤ t)
  have sub : A ⊆ L.factorial.primeFactors := by
    intro p hp
    obtain ⟨mem,hp⟩ := mem_filter.mp hp
    have prime := Nat.prime_of_mem_primeFactors mem
    exact Nat.mem_primeFactors.mpr ⟨prime,Nat.dvd_factorial prime.pos (hp.trans ht),Nat.factorial_ne_zero _⟩
  have cnt : A.card ≤ t := by
    have bound : A ⊆ Ico 1 (t+1) := by
      intro p hp
      obtain ⟨mem,hp⟩ := mem_filter.mp hp
      exact mem_Ico.mpr ⟨(Nat.prime_of_mem_primeFactors mem).pos,Nat.lt_succ_of_le hp⟩
    simpa using card_le_card bound
  have lim : (∏ p ∈ A, p ^ L.factorial.factorization p) ≤ L.factorial := by
    have id : (∏ p ∈ L.factorial.primeFactors, p ^ L.factorial.factorization p) = L.factorial :=
      Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero L)
    apply le_trans _ id.le
    exact prod_le_prod_of_subset_of_one_le' sub
      (fun p hp _ => Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos)
  rw [← prod_pow]
  calc
    _ ≤ ∏ p ∈ A, (p ^ L.factorial.factorization p) ^ y * y ^ y := by
      apply prod_le_prod'
      intro p hp
      exact valPowBound (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1) hy hL
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_pow,prod_const]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lim _) (Nat.pow_le_pow_right (Nat.pow_pos hy) cnt)

private theorem largePrefix {b n y : ℕ} (r : ℕ) (hb : 2 ≤ b) (hyn : y ≤ n) :
    (∏ p ∈ y.factorial.primeFactors with ¬ p ≤ n.sqrt, p ^ y.factorial.factorization p) ≤
      b^(∑ p ∈ n.factorial.primeFactors with n.sqrt < p ∧ p ≤ y, depth b r p * (y/p)) := by
  let D := y.factorial.primeFactors.filter (fun p => ¬ p ≤ n.sqrt)
  let P := n.factorial.primeFactors.filter (fun p => n.sqrt < p ∧ p ≤ y)
  have sub : D ⊆ P := by
    intro p hp
    obtain ⟨mem,hp⟩ := mem_filter.mp hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp mem
    have py := primeFactor_le pr dv
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_factorial pr.pos (py.trans hyn),
      Nat.factorial_ne_zero _⟩,Nat.gt_of_not_le hp,py⟩
  calc
    _ ≤ ∏ p ∈ P, p ^ y.factorial.factorization p :=
      prod_le_prod_of_subset_of_one_le' sub
        (fun p hp _ => Nat.pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos)
    _ ≤ ∏ p ∈ P, b ^ (depth b r p * (y/p)) := by
      apply prod_le_prod'
      intro p hp
      obtain ⟨mem,lo,_⟩ := mem_filter.mp hp
      have hl : n < p*p := Nat.gt_of_not_le (fun h => (Nat.not_le_of_gt lo) (Nat.le_sqrt.mpr h))
      rw [valLarge (Nat.prime_of_mem_primeFactors mem) (hyn.trans_lt hl), Nat.pow_mul]
      exact Nat.pow_le_pow_left (le_pow_depth hb r p) _
    _ = _ := prod_pow_eq_pow_sum _ _ _

private theorem factorialPrefix {b n y L : ℕ} (r : ℕ) (hb : 2 ≤ b) (hy : 0 < y)
    (hyn : y ≤ n) (ht : n.sqrt ≤ L) (hL : L ≤ y) :
    y.factorial^L ≤ (L^L)^y * (y^y)^n.sqrt *
      (b^(∑ p ∈ n.factorial.primeFactors with n.sqrt < p ∧ p ≤ y, depth b r p * (y/p)))^L := by
  have split : (∏ p ∈ y.factorial.primeFactors, p ^ y.factorial.factorization p) = y.factorial :=
    Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero y)
  rw [← prod_filter_mul_prod_filter_not _ (fun p => p ≤ n.sqrt)] at split
  calc
    _ = _ := congrArg (fun z => z^L) split.symm
    _ ≤ _ := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul ((smallPrefix hy ht hL).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.factorial_le_pow L) _)))
        (Nat.pow_le_pow_left (largePrefix r hb hyn) _)

private theorem upperPrefix {b y L s t r i M : ℕ} (hy : y = b^(r+i))
    (hypos : 0 < y) (ht : t*s ≤ L) (hl : L^s ≤ b^(r*s+1)) :
    ((L^L)^y * (y^y)^t * (b^M)^L)^s ≤
      b^(((r*s+1)*y + (r+i)*y + s*M)*L) := by
  calc
    _ = ((L^s)^L)^y * (y^y)^(t*s) * ((b^M)^L)^s := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_right_comm (L^L) y,
        Nat.pow_right_comm L L, Nat.pow_mul (y^y) t s]
    _ ≤ ((b^(r*s+1))^L)^y * (y^y)^L * ((b^M)^L)^s := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left hl L) y)
        (Nat.pow_le_pow_right (Nat.pow_pos hypos) ht))
    _ = _ := by
      rw [hy]
      simp only [← Nat.pow_mul,← Nat.pow_add]
      congr 1
      ring

private theorem lowerPrefix {b r i s y : ℕ} (hs : 2 ≤ s) (hy : y = b^(r+i))
    (hy1 : 1 < y) (hbig : s^(2*s) ≤ y) :
    b^((r+i)*((s-1)*(y-y/s))) ≤ y.factorial^s := by
  rw [Nat.pow_mul, ← hy]
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm s 2]
  exact lowerFactorial hs hy1 hbig

private theorem compareExponents {r i s y M : ℕ} (hr : 1 ≤ r) (hir : i ≤ r) (hs : 2 ≤ s)
    (e : (r+i)*((s-1)*(y-y/s)) ≤ (r*s+1)*y + (r+i)*y + s*M) :
    s*i*y ≤ 8*r*y + s*M := by
  have trunc : s*y ≤ (s-1)*(y-y/s) + 2*y := by
    have id : (s-1)*(y-y/s) + (y-y/s) + s*(y/s) = s*y := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ s),
          ← Nat.mul_add, Nat.sub_add_cancel (Nat.div_le_self _ _)]
    have div := Nat.mul_div_le y s
    have small := Nat.sub_le y (y/s)
    omega
  have bound : r*s*y + s*i*y ≤ r*s*y + (3*(r+i)+1)*y + s*M := by
    calc
      _ = (r+i)*(s*y) := by ring
      _ ≤ (r+i)*((s-1)*(y-y/s)+2*y) := Nat.mul_le_mul_left _ trunc
      _ = (r+i)*((s-1)*(y-y/s)) + (r+i)*(2*y) := by ring
      _ ≤ ((r*s+1)*y + (r+i)*y + s*M) + (r+i)*(2*y) := Nat.add_le_add_right e _
      _ = _ := by ring
  have extra := Nat.mul_le_mul_right y (show 3*(r+i)+1 ≤ 8*r by omega)
  omega

/-- A weighted lower bound on the initial segment ending at b^(r+i)
of the prime factors larger than √n. The loss 8r is uniform in i. -/
theorem prefixBound {b r i s n y : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r) (hi : 1 ≤ i)
    (hir : i ≤ r) (hs : 2 ≤ s) (hbig : s^(2*s) ≤ b) (hy : y = b^(r+i))
    (ht : n.sqrt ≤ 2*b^r) (hyn : y ≤ n) :
    s*i*y ≤ 8*r*y + s*(∑ p ∈ n.factorial.primeFactors with n.sqrt < p ∧ p ≤ y,
      depth b r p * (y/p)) := by
  let L := 2*s*b^r
  let M := ∑ p ∈ n.factorial.primeFactors with n.sqrt < p ∧ p ≤ y, depth b r p * (y/p)
  have bp : 0 < b := by omega
  have sp : 0 < s := by omega
  have by₀ : b ≤ y := by
    rw [hy]
    exact Nat.le_self_pow (by omega) _
  have hy1 : 1 < y := by omega
  have h2 : 2*s ≤ s^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hs
  have h2b : 2*s ≤ b := h2.trans ((Nat.pow_le_pow_right sp (by omega : 2 ≤ 2*s)).trans hbig)
  have hL : L ≤ y := by
    unfold L
    rw [hy,Nat.pow_add,Nat.mul_comm (2*s)]
    exact Nat.mul_le_mul_left _ (h2b.trans (Nat.le_self_pow (by omega) _))
  have pos : 0 < L := Nat.mul_pos (by omega) (Nat.pow_pos bp)
  have ts : n.sqrt*s ≤ L := (Nat.mul_le_mul_right _ ht).trans (by unfold L; exact le_of_eq (by ring))
  have htl := (Nat.le_mul_of_pos_right n.sqrt sp).trans ts
  have hl : L^s ≤ b^(r*s+1) := by
    unfold L
    rw [Nat.mul_pow,← Nat.pow_mul,pow_succ']
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left h2 s).trans
      (by rw [← Nat.pow_mul]; exact hbig))
  have powers : b^(((r+i)*((s-1)*(y-y/s)))*L) ≤
      b^(((r*s+1)*y + (r+i)*y + s*M)*L) := by
    rw [Nat.pow_mul]
    refine (Nat.pow_le_pow_left (lowerPrefix hs hy hy1 (hbig.trans by₀)) L).trans ?_
    rw [Nat.pow_right_comm y.factorial]
    exact (Nat.pow_le_pow_left (factorialPrefix r hb (by omega) hyn htl hL) s).trans
      (upperPrefix hy (by omega) ts hl)
  exact compareExponents hr hir hs
    (Nat.le_of_mul_le_mul_right ((Nat.pow_le_pow_iff_right hb).mp powers) pos)

#print axioms prefixBound
end E1189.FactorialSieve
