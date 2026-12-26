import Diagonal
import ListEntropy

/-! Relate the literal ordered pair count to the maximum and list count
in the parent project. -/
namespace Credit357
open Finset
set_option maxHeartbeats 2800000
variable {m n : ℕ}

theorem good_nat {P : ℕ → ℤ} (v : Count357.Good n m P) :
    ∃ S, Increasing S m n ∧ (collisions S m).card = 0 := by
  have nonneg (i : ℕ) (hi : i ≤ m) : 0 ≤ P i := by
    induction i with
    | zero => rw [v.1]
    | succ i ih =>
      have h := ih (by omega)
      have u := (v.2.1 i hi).1
      unfold Count357.step at u
      omega
  let S := fun i => (P i).toNat
  have link (i : ℕ) (hi : i < m) :
      S i < S (i+1) ∧ S (i+1) ≤ S i + n ∧
      ((S (i+1)-S i : ℕ) : ℤ) = Count357.step P i := by
    have := nonneg i (by omega)
    have u := v.2.1 i hi
    unfold Count357.step at u ⊢
    unfold S
    omega
  have g : Increasing S m n := by
    refine ⟨by simp [S,v.1],fun i h => (link i h).1,fun i h => (link i h).2.1,?_⟩
    intro i j ij jm
    have := (link i (by omega)).2.2
    have := (link j jm).2.2
    have := v.2.2.1 i j ij jm
    omega
  refine ⟨S,g,card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)⟩
  rintro ⟨i,j,p,l⟩ h
  simp only [collisions,mem_filter,mem_product,mem_range] at h
  obtain ⟨⟨_,hj,_,hl⟩,ij,pl,ne,eq⟩ := h
  have := strict g ij (by omega)
  have := strict g pl (by omega)
  have link' (t : ℕ) (ht : t ≤ m) : (S t : ℤ) = P t := Int.toNat_of_nonneg (nonneg t ht)
  have := link' i (by omega)
  have := link' j (by omega)
  have := link' p (by omega)
  have := link' l (by omega)
  obtain ⟨e,f⟩ := v.2.2.2 i j p l ij (by omega) pl (by omega) (by omega)
  exact ne (Prod.ext e f)

theorem good_int {S : ℕ → ℕ} (g : Increasing S m n) (h : (collisions S m).card = 0) :
    Count357.Good n m (fun i => S i) := by
  refine ⟨by simp [g.zero],?_,?_,?_⟩
  · intro i im
    have := g.pos i im
    have := g.cap i im
    simp only [Count357.step]
    omega
  · intro i j ij jm
    have := g.inc i j ij jm
    have := g.pos i (by omega)
    have := g.pos j jm
    simp only [Count357.step]
    omega
  · intro i j p l ij jm pl lm eq
    change (S j : ℤ) - S i = (S l : ℤ) - S p at eq
    by_contra no
    have ne : (i,j) ≠ (p,l) := by simpa using no
    have mem : (i,j,p,l) ∈ collisions S m := by
      simp only [collisions,mem_filter,mem_product,mem_range]
      exact ⟨⟨by omega,by omega,by omega,by omega⟩,ij,pl,ne,by omega⟩
    exact (notMem_empty _) (card_eq_zero.mp h ▸ mem)

theorem one_iff_sublinear : OneTarget ↔ Count357.Sublinear := by
  constructor
  · intro h d hd
    obtain ⟨N,t⟩ := h d hd
    refine ⟨N,?_⟩
    intro n hn m P v
    obtain ⟨S,g,z⟩ := good_nat v
    by_contra! big
    have := t hn big.le g
    omega
  · intro h d hd
    obtain ⟨N,t⟩ := h (d+1) (by omega)
    refine ⟨N+1,?_⟩
    intro S m n hn den g
    by_contra! z
    have u := t n (by omega) m _ (good_int g (by omega))
    rw [Nat.succ_mul] at u
    by_cases hm : m = 0
    · simp [hm] at den
      omega
    · omega

theorem growth_of_diagonal {f : ℕ → ℕ} (fg : Grows f) (test : DiagonalTest f) :
    (∀ d : ℕ, 0 < d → ∃ N, ∀ n ≥ N, d*Count357.f n ≤ n) ∧ Count357.Subexponential := by
  have h := one_iff_sublinear.mp (half_one (super_half (diagonal_super fg test)))
  refine ⟨?_,Count357.equivalent.mp h⟩
  intro d hd
  obtain ⟨N,t⟩ := h d hd
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨S,v⟩ := Count357.attained n
  exact t n hn _ S v

theorem local_iff_growth : LocalTarget ↔ Count357.Subexponential :=
  one_local.symm.trans (one_iff_sublinear.trans Count357.equivalent)

#print axioms one_iff_sublinear
#print axioms growth_of_diagonal
#print axioms local_iff_growth
end Credit357
