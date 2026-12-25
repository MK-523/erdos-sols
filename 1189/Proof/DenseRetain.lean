import DenseTail
import LowerNextStable

/-! # Exact properties retained by the density argument -/
noncomputable section
namespace E1189.Dense
open Finset SharpTail
open scoped Classical
set_option maxHeartbeats 2000000
variable {t b x n p : ℕ} {s : Scale t} {E M : Finset ℕ}

structure Retained (s : Scale t) (b x : ℕ) (E M : Finset ℕ) (n : ℕ) : Prop where
  base : s.At b x
  pool : n ∈ E1189.pool x
  mem : n ∈ Icc 1 x
  stripe : n ∉ touched x (Dense.stripe s b)
  separate : n ∉ largeCollisions s b x
  square : n ∉ squares x (b^s.d)
  aux : n ∉ touched x E
  noOverflow : n ∉ overflowSet x (b^s.d)
  medium : n ∉ M
  heavy : b^(2*s.β) < smooth (b^s.c) n
  light : smooth (b^s.c) n < b^s.B
  short : smooth (b^s.d) n < b^s.a
  largest : smooth (b^(5*s.B)) n < b^(2*s.r-1)
  lower : b^(2*s.r-1) ≤ n
  upper : n ≤ (t-1)*x/t

theorem retain (h : s.At b x) (m : n ∈ kept s b x E M) : Retained s b x E M n := by
  obtain ⟨pool,no⟩ := mem_sdiff.mp m
  have g := (SharpPool.pool_iff h.limit).mp pool
  have mem : n ∈ Icc 1 x := mem_Icc.mpr ⟨g.1.le,g.2.1⟩
  simp only [bad,mem_union,not_or,small,high,mem_filter,mem,true_and,not_le,
    mem_range,not_lt,upper,mem_Ioc,g.2.1,and_true] at no
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h'⟩,i⟩,j⟩,k⟩,l⟩ := no
  exact ⟨h,pool,mem,a,b,c,d,e,f,g,h',i,j,k,l⟩

def group (b p : ℕ) := Nat.log b (p-1)

theorem group_lt (j : ℕ) (hb : 2 ≤ b) (hp : Nat.Prime p) :
    group b p < j ↔ p ≤ b^j :=
  FactorialSieve.depth_le_iff 0 j hb hp.one_lt

theorem bin_range (hb : 2 ≤ b) (hp : Nat.Prime p) :
    p ∈ primesAt b (group b p) := by
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,hp⟩
  · exact lt_of_not_ge fun le => (lt_irrefl _) ((group_lt _ hb hp).mpr le)
  · exact (group_lt _ hb hp).mp (Nat.lt_succ_self _)

namespace Retained
theorem large_bin (h : Retained s b x E M n) (hp : p ∈ outer n (b^s.c)) :
    group b p ∈ indices s ∧ p ∈ primesAt b (group b p) := by
  obtain ⟨mem,lo⟩ := mem_filter.mp hp
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp mem
  have top : p ≤ b^(s.r+1) := by
    have g := (SharpPool.pool_iff h.base.limit).mp h.pool
    have z := g.2.2 p pr 0 (by simpa using dv)
    rw [pow_one] at z
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [←pow_mul,pow_two]
    apply (Nat.mul_le_mul_left p (Nat.le_succ p)).trans
    exact z.trans (h.base.top.trans (Nat.pow_le_pow_right h.base.pos (by omega)))
  have cut : p ≤ b^(s.r-s.c) := by
    by_contra! gt
    exact h.stripe (mem_filter.mpr ⟨h.mem,p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt,top⟩,pr⟩,dv⟩)
  refine ⟨mem_Ico.mpr ⟨?_,(group_lt _ h.base.base pr).mpr cut⟩,bin_range h.base.base pr⟩
  exact le_of_not_gt fun lt => lo.not_ge ((group_lt _ h.base.base pr).mp lt)

theorem large_inj (h : Retained s b x E M n) :
    Set.InjOn (group b) ↑(outer n (b^s.c)) :=
  bin_inj h.mem h.separate (group b) (filter_subset _ _) (fun _ hp => h.large_bin hp)

theorem decomp (h : Retained s b x E M n) :
    n = smooth (b^s.c) n * ∏ p ∈ outer n (b^s.c), p := by
  apply decompose h.mem
  intro z
  obtain ⟨mem,p,lt,dv⟩ := mem_filter.mp z
  have := s.bounds
  exact h.square (mem_filter.mpr ⟨mem,p,
    lt_of_le_of_lt (Nat.pow_le_pow_right h.base.pos (by omega)) lt,dv⟩)

theorem nonempty (h : Retained s b x E M n) : (piece n (b^s.d) (b^s.c)).Nonempty := by
  have := s.bounds
  by_contra hyp
  have sp := decompose_split h.mem h.square
    (Nat.pow_le_pow_right h.base.pos (by omega : s.d ≤ s.c))
  rw [not_nonempty_iff_eq_empty.mp hyp,prod_empty,mul_one] at sp
  have pos : 0 < ∏ p ∈ outer n (b^s.c), p := prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
  have eq := Nat.eq_of_mul_eq_mul_right pos (sp.symm.trans h.decomp)
  have l := h.short
  rw [eq] at l
  exact h.heavy.not_ge (l.le.trans (Nat.pow_le_pow_right h.base.pos (by omega)))

#print axioms large_inj
#print axioms nonempty
end Retained
end E1189.Dense
