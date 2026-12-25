import DenseInterval
import JointPlan
import JointForwardGrid

/-! # Reindexing prime groups by finite selector slots -/
noncomputable section
namespace E1189.Dense.Concrete
open Finset SharpTail Joint
open scoped Classical
set_option maxHeartbeats 2200000
variable {t x : ℕ}

def count (s : Scale t) := s.r-s.c-s.c
def N (s : Scale t) (b j : ℕ) :=
  if j < count s then (primesAt b (s.c+j)).card else 1
abbrev I (s : Scale t) (b : ℕ) := Extra.Prime (count s) (N s b)

def decode (s : Scale t) (b : ℕ) (i : Fin (count s)) :
    Fin (N s b i.val) ≃ ↥(primesAt b (s.c+i.val)) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,N,if_pos i.isLt])).symm

def p (s : Scale t) (b : ℕ) (i : I s b) := (decode s b i.1 i.2).val

variable {s : Scale t} {b : ℕ}
abbrev J (m : Partition s b x) := ↥m.I
abbrev Q (m : Partition s b x) (j : J m) := ↥(m.G j.val)
def q (m : Partition s b x) (z : Sigma (Q m)) := z.2.val
abbrev g (i : I s b) := i.1.val

theorem indices_eq (s : Scale t) (i : ℕ) : s.c+i ∈ indices s ↔ i < count s := by
  simp only [indices,count,mem_Ico]
  omega

theorem p_mem (i : I s b) : p s b i ∈ primesAt b (s.c+g i) :=
  (decode s b i.1 i.2).property

theorem p_label (hb : 2 ≤ b) (i : I s b) : group b (p s b i) = s.c+g i :=
  label hb (p_mem i)

theorem p_inj (s : Scale t) (hb : 2 ≤ b) : Function.Injective (p s b) := by
  rintro ⟨i,a⟩ ⟨j,d⟩ eq
  have key := congrArg (group b) eq
  rw [p_label hb,p_label hb] at key
  have e : i = j := Fin.ext (Nat.add_left_cancel key)
  subst j
  have e := (decode s b i).injective (Subtype.ext eq : decode s b i a = decode s b i d)
  rw [e]

theorem p_range (hb : 2 ≤ b) (i : I s b) :
    p s b i ∈ band (b^s.c) (b^(s.r-s.c)) := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp (p_mem i)).1
  have m := mem_Ico.mp ((indices_eq _ _).mpr i.1.isLt)
  have pos : 0 < b := by omega
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_le_of_lt
    (Nat.pow_le_pow_right pos m.1) lo,hi.trans (Nat.pow_le_pow_right pos m.2)⟩,
    band_prime (p_mem i)⟩

theorem p_surj {r : ℕ} (mem : r ∈ primesAt b (group b r)) (idx : group b r ∈ indices s) :
    ∃ i : I s b, p s b i = r := by
  have m := mem_Ico.mp idx
  let i : Fin (count s) := ⟨group b r-s.c,by unfold count;omega⟩
  have eq : s.c+i.val = group b r := by unfold i;simp;omega
  let a : ↥(primesAt b (s.c+i.val)) := ⟨r,by rw [eq];exact mem⟩
  exact ⟨⟨i,(decode s b i).symm a⟩,congrArg Subtype.val ((decode s b i).apply_symm_apply a)⟩

variable (m : Partition s b x)

theorem q_mem (z : Sigma (Q m)) : q m z ∈ band (b^s.d) (b^s.c) := by
  rw [←m.exact_band]
  exact mem_biUnion.mpr ⟨z.1.val,z.1.property,z.2.property⟩

theorem q_inj : Function.Injective (q m) := by
  rintro ⟨i,a⟩ ⟨j,d⟩ eq
  have key : i = j := by
    apply Subtype.ext
    by_contra ne
    have z : a.val = d.val := eq
    exact disjoint_left.mp (m.dis i.property j.property ne) a.property (z.symm ▸ d.property)
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext eq : a = d)

structure Data (E P₀ : Finset ℕ) (n : Row m → ℕ) where
  base : s.At b x
  big : primeThreshold s.r ≤ b
  initial : P₀ ∈ anchor s b
  u : ℕ
  fine : Aux.Fine s.r s.c t (K₀ s) b u
  bounds : ∀ w ∈ rows m, minimum m P₀ w ≤ n w ∧ n w ≤ maximum m E w

variable {m} {E P₀ : Finset ℕ} {n : Row m → ℕ}
namespace Data
variable (a : Data m E P₀ n)
include a

theorem positive (j) : 0 < N s b j := by
  rw [N]
  split
  · next h =>
      exact (Nat.pow_pos a.base.pos).trans_le (large_supply a.base a.big ((indices_eq _ _).mpr h))
  · exact Nat.zero_lt_one

set_option linter.unusedSectionVars false in
theorem count_pos : 0 < count s := by
  have := s.bounds
  unfold count
  omega

omit a in
theorem qp (m : Partition s b x) (j : J m) : 0 < Fintype.card (Q m j) := by
  rw [Fintype.card_coe]
  exact card_pos.mpr (m.inhabited _ j.property)

def select (v : Book.Choices (N s b)) (j : ℕ) : I s b :=
  if h : j < count s then ⟨⟨j,h⟩,v j⟩ else ⟨⟨0,a.count_pos⟩,v 0⟩

theorem select_eq (v : Book.Choices (N s b)) (j : ℕ) (h : j < count s) :
    a.select v j = ⟨⟨j,h⟩,v j⟩ := by rw [select,dif_pos h]

end Data
#print axioms p_inj
#print axioms q_inj
end E1189.Dense.Concrete
