import DenseRound

/-! # The explicit admissible factors before integer interpolation -/
noncomputable section
namespace E1189.Dense
open Finset SharpTail Chain.Digits Construct.Data.WideBase
open scoped Classical
set_option maxHeartbeats 2000000
variable {t b x n : ℕ} {s : Scale t} {E : Finset ℕ}

structure BigTuple (s : Scale t) (b : ℕ) (P : Finset ℕ) : Prop where
  allowed : Allowed s (support b P)
  separate : Set.InjOn (group b) ↑P
  primes : ∀ p ∈ P, p ∈ primesAt b (group b p)

structure MidTuple (s : Scale t) (m : Partition s b x) (Q : Finset ℕ) : Prop where
  used : Q.Nonempty
  separate : Set.InjOn m.group ↑Q
  primes : ∀ q ∈ Q, m.group q ∈ m.I ∧ q ∈ m.G (m.group q)

def Fits (s : Scale t) (m : Partition s b x) (E P : Finset ℕ) (J : Finset m.ι) (z : ℕ) :=
  1 ≤ z ∧ z ≤ b^s.a ∧ z ∣ D (expo (b^s.d)) (ns E (b^s.d)) ∧
    z * (∏ j ∈ J, m.U j) * (∏ p ∈ P, p) ≤ x

def Usable (s : Scale t) (m : Partition s b x) (E : Finset ℕ) (n : ℕ) :=
  ∃ (P Q : Finset ℕ) (z : ℕ), BigTuple s b P ∧ MidTuple s m Q ∧
    Fits s m E P (Q.image m.group) z ∧ n = z*(∏ q ∈ Q,q)*(∏ p ∈ P,p)

variable {m : Partition s b x}

theorem Retained.usable (h : Retained s b x E (collisions x m.I m.G) n) :
    Usable s m E n := by
  let P := outer n (b^s.c)
  let Q := piece n (b^s.d) (b^s.c)
  have := s.bounds
  have ht := s.tol
  have bin (q) (hq : q ∈ Q) : m.group q ∈ m.I ∧ q ∈ m.G (m.group q) :=
    m.member q (piece_in_band hq)
  have sub : Q ⊆ n.primeFactors := (filter_subset _ _).trans (filter_subset _ _)
  have inj := bin_inj h.mem h.medium m.group sub bin
  have eq := decompose_split h.mem h.square (Nat.pow_le_pow_right h.base.pos
    (by omega : s.d ≤ s.c))
  refine ⟨P,Q,smooth (b^s.d) n,⟨h.allowed,h.large_inj,fun _ hp => (h.large_bin hp).2⟩,
    ⟨h.nonempty,inj,bin⟩,⟨smooth_pos _ _,h.short.le,smooth_period h.mem h.aux h.noOverflow,?_⟩,eq⟩
  rw [prod_image inj]
  have count : Q.card ≤ 2*s.r := by
    apply (card_le_card (show Q ⊆ outer n (b^s.d) from filter_subset _ _)).trans
    apply h.base.count h.mem
    have hi := Nat.mul_le_mul_right (2*s.r) (show 2 ≤ s.d by omega)
    omega
  apply inflate ht (show 0 < K₀ s by unfold K₀; positivity)
    (Nat.mul_le_mul_left _ (show Q.card ≤ 2*s.r+4 by omega)) h.upper eq
  exact fun q hq => (m.fits _ (bin q hq).1 _ (bin q hq).2).2

def available (s : Scale t) (m : Partition s b x) (E : Finset ℕ) :=
  (pool x).filter (Usable s m E)

theorem available_size (m : Partition s b x) (h : s.At b x)
    (aux : Budget t x (touched x E)) :
    t*(pool x).card ≤ t*(available s m E).card + 13*x := by
  let M := collisions x m.I m.G
  have sub : kept s b x E M ⊆ available s m E := by
    intro n hn
    have g := retain h hn
    exact mem_filter.mpr ⟨g.pool,Retained.usable (m:=m) g⟩
  have med : Budget t x M := by simpa [Budget,M] using m.loss
  apply (kept_size h aux med).trans
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_card sub)) _

#print axioms Retained.usable
#print axioms available_size
end E1189.Dense
