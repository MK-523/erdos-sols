import DenseCapacity

/-! # Reserving interpolation positions using only two adjacent large bins -/
noncomputable section
namespace E1189.Dense
open Filter Finset SharpTail
open scoped Classical
set_option maxHeartbeats 2100000
variable {t b x i p q : ℕ} {s : Scale t} {P E : Finset ℕ}

def anchor (s : Scale t) (b : ℕ) := (tuples s b).filter fun P =>
  (∏ p ∈ P,p) * b^s.c ≤ b^(2*s.r)

theorem label {j : ℕ} (hb : 2 ≤ b) (m : p ∈ primesAt b j) : group b p = j := by
  have pr := band_prime m
  obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp m).1
  have := (group_lt _ hb pr).mpr hi
  have ne : ¬ group b p < j := fun h => lo.not_ge ((group_lt _ hb pr).mp h)
  omega

theorem two_point (h : s.At b x) (i₁ : i+2 = s.r-s.c)
    (a : p ∈ primesAt b i) (d : q ∈ primesAt b (i+1)) :
    {p,q} ∈ anchor s b := by
  have u := label h.base a
  have v := label h.base d
  have pq : p ≠ q := fun eq => (show i ≠ i+1 by omega)
    (u.symm.trans ((congrArg (group b) eq).trans v))
  have := s.bounds
  have := s.beta
  have := s.tol
  have := s.depth
  have B := (Nat.mul_le_mul_right s.c (by omega : 6 ≤ 3*t)).trans s.level
  have D : 2 ≤ s.D := by
    by_contra! lt
    have bnd := Nat.mul_le_mul_left s.c (show s.D ≤ 1 by omega)
    have := s.size
    omega
  have support_eq : support b {p,q} = {i,i+1} := by simp [support,u,v]
  have sub : Allowed s (support b {p,q}) := by
    rw [support_eq]
    have card : ({i,i+1} : Finset ℕ).card = 2 := by simp
    have sum : (∑ l ∈ ({i,i+1} : Finset ℕ),l) = i+(i+1) := by simp
    refine ⟨?_,card.ge,by omega,by omega,by omega,i,mem_insert_self _ _,by omega⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|r
    · exact mem_Ico.mpr ⟨by omega,by omega⟩
    · have := mem_singleton.mp r
      exact mem_Ico.mpr ⟨by omega,by omega⟩
  apply mem_filter.mpr
  refine ⟨mem_tuples h ⟨sub,?_,?_⟩,?_⟩
  · intro p' hp q' hq eq
    simp only [mem_coe,mem_insert,mem_singleton] at hp hq
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> first | rfl | omega
  · intro r hr
    rcases mem_insert.mp hr with rfl|e
    · rw [u]; exact a
    · rw [mem_singleton.mp e,v]; exact d
  · rw [prod_insert (by simpa using pq : p ∉ ({q}:Finset ℕ)),prod_singleton]
    have bounds := Nat.mul_le_mul (mem_Ioc.mp (mem_filter.mp a).1).2
      (mem_Ioc.mp (mem_filter.mp d).1).2
    apply (Nat.mul_le_mul_right _ bounds).trans
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right h.pos (by omega)

def primeThreshold (r : ℕ) := (16*r)^(2*(16*r))

theorem large_supply (_h : s.At b x) (hb : primeThreshold s.r ≤ b)
    {i : ℕ} (hi : i ∈ indices s) :
    b^(i-1) ≤ (primesAt b i).card := by
  obtain ⟨lo,up⟩ := mem_Ico.mp hi
  have := s.bounds
  apply primesAt_card (by omega)
  apply le_trans _ hb
  apply (Nat.pow_le_pow_left (by omega : 16*i ≤ 16*s.r) _).trans
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem anchor_count (h : s.At b x) (hb : primeThreshold s.r ≤ b) :
    b^(2*s.B+1) < (anchor s b).card := by
  let i := s.r-s.c-2
  have := s.bounds
  have lo : i+2 = s.r-s.c := by unfold i;omega
  have l := large_supply h hb (i:=i) (mem_Ico.mpr ⟨by omega,by omega⟩)
  have u := large_supply h hb (i:=i+1) (mem_Ico.mpr ⟨by omega,by omega⟩)
  obtain ⟨p,hp⟩ := card_pos.mp ((Nat.pow_pos h.pos).trans_le l)
  let f := fun q : ℕ => ({p,q} : Finset ℕ)
  have inj : Set.InjOn f ↑(primesAt b (i+1)) := by
    intro q hq r _ eq
    have neq : q ≠ p := fun e => by
      have l₁ := label h.base hp
      have l₂ := label h.base (show q ∈ primesAt b (i+1) from hq)
      rw [e,l₁] at l₂
      omega
    have mem : q ∈ f r := eq ▸ (show q ∈ f q by simp [f])
    exact mem_singleton.mp ((mem_insert.mp mem).resolve_left neq)
  have sub : (primesAt b (i+1)).image f ⊆ anchor s b := by
    intro P hP
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hP
    exact two_point h lo hp hq
  have lim := card_le_card sub
  rw [card_image_of_injOn inj] at lim
  apply lt_of_lt_of_le _ (u.trans lim)
  exact (Nat.pow_lt_pow_iff_right (show 1 < b from h.base)).mpr (by omega)

#print axioms anchor_count
end E1189.Dense
