import BaseDenseMedium

/-! # Subdividing each dyadic interval into equal-width bins -/
namespace E1189.SharpTail
open Finset
set_option maxHeartbeats 1500000
variable {P : Finset ℕ} {b d c K t x m n p q : ℕ} {i : ℕ × ℕ}

namespace Dyadic

def key (K p : ℕ) := (Nat.log 2 p, 2*K*p / 2^(Nat.log 2 p))
def slice (P : Finset ℕ) (K : ℕ) (i : ℕ × ℕ) := P.filter (fun p => key K p = i)
def top (P : Finset ℕ) (K : ℕ) (i : ℕ × ℕ) := (slice P K i).sup id

theorem width (hp : 0 < p) (h : key K q = key K p) :
    2*K*q < 2*K*p + p := by
  obtain ⟨a,b⟩ := Prod.mk.inj h
  rw [a] at b
  let z := 2^(Nat.log 2 p)
  have pos : 0 < z := Nat.pow_pos (by decide)
  have le : z ≤ p := Nat.pow_log_le_self _ hp.ne'
  have l := Nat.mod_lt (2*K*q) pos
  have main := Nat.mod_add_div (2*K*q) z
  change 2*K*q / z = 2*K*p / z at b
  rw [b] at main
  have := Nat.mul_div_le (2*K*p) z
  omega

theorem count (hk : 0 < K) (bound : ∀ p ∈ P, p ≤ n) :
    (P.image (key K)).card ≤ 4*K*(Nat.log 2 n+1) := by
  rw [Nat.mul_comm,←card_range (4*K),←card_range (Nat.log 2 n+1),←card_product]
  apply card_le_card
  intro i hi
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (show Nat.log 2 p ≤ Nat.log 2 n from Nat.log_mono_right (bound p hp))),
    mem_range.mpr ?_⟩
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mpr
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  rw [pow_succ'] at h
  apply (Nat.mul_lt_mul_of_pos_left h (by omega : 0 < 2*K)).trans_eq
  ring

theorem present (hi : i ∈ P.image (key K)) : (slice P K i).Nonempty := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  exact ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩

theorem exact_union (P : Finset ℕ) (K : ℕ) :
    (P.image (key K)).biUnion (slice P K) = P := by
  ext p
  rw [mem_biUnion]
  exact ⟨fun ⟨_,_,h⟩ => (mem_filter.mp h).1,fun h =>
    ⟨_,mem_image_of_mem _ h,mem_filter.mpr ⟨h,rfl⟩⟩⟩

theorem disjoint (P : Finset ℕ) (K : ℕ) :
    Set.PairwiseDisjoint (↑(P.image (key K)) : Set (ℕ × ℕ)) (slice P K) := by
  intro i _ j _ ne
  exact disjoint_left.mpr fun _ a b => ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)

theorem contains_top (hi : i ∈ P.image (key K)) : top P K i ∈ slice P K i := by
  obtain ⟨q,hq,h⟩ := exists_max_image _ id (present hi)
  have e : top P K i = q := le_antisymm (Finset.sup_le_iff.mpr h) (le_sup (f:=id) hq)
  exact e.symm ▸ hq

theorem fit (hi : i ∈ P.image (key K)) (pos : ∀ p ∈ P, 0 < p)
    (hp : p ∈ slice P K i) : p ≤ top P K i ∧ K * top P K i ≤ (K+1) * p := by
  have h := width (pos p (mem_filter.mp hp).1)
    ((mem_filter.mp (contains_top hi)).2.trans (mem_filter.mp hp).2.symm)
  rw [Nat.mul_assoc,Nat.mul_assoc] at h
  rw [Nat.add_mul,one_mul]
  exact ⟨le_sup (f:=id) hp, by omega⟩

theorem price (hi : i ∈ P.image (key K)) (big : ∀ p ∈ P, 2*K ≤ p)
    (pos : ∀ p ∈ P, 0 < p) (hp : p ∈ slice P K i) :
    K * (slice P K i).card ≤ p := by
  obtain ⟨m,hm,low⟩ := exists_min_image (slice P K i) id (present hi)
  have u : m ≤ p := low _ hp
  have l := big m (mem_filter.mp hm).1
  have w := width (pos m (mem_filter.mp hm).1)
    ((mem_filter.mp (contains_top hi)).2.trans (mem_filter.mp hm).2.symm)
  have sub : slice P K i ⊆ Icc m (top P K i) :=
    fun _ h => mem_Icc.mpr ⟨low _ h,le_sup (f:=id) h⟩
  have h := card_le_card sub
  rw [Nat.card_Icc] at h
  have a : m ≤ top P K i := le_sup (f:=id) hm
  have h' := Nat.mul_le_mul_left K (show (slice P K i).card + m ≤ top P K i+1 by omega)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at h'
  rw [Nat.mul_assoc,Nat.mul_assoc] at w
  omega

#print axioms price
end Dyadic
end E1189.SharpTail
