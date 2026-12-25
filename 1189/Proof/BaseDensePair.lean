import BaseDensePartition
import SharpSmallMeanSupply

/-! # Reserving a two-prime medium group for the size adjustment -/
namespace E1189.SharpTail
open Finset
set_option maxHeartbeats 1500000
variable {P : Finset ℕ} {b d c K t x m n p q : ℕ} {i : ℕ × ℕ}

namespace Dyadic

theorem log_scaled (b d : ℕ) (hb : 0 < b) (hd : 0 < d) :
    Nat.log 2 (b^d)+1 ≤ b*d := by
  apply Nat.log_lt_of_lt_pow (Nat.pow_pos hb).ne'
  rw [pow_mul]
  exact Nat.pow_lt_pow_left Nat.lt_two_pow_self hd.ne'

theorem pair_key (hd : 3 ≤ d) (hk : 0 < K) (hb : 4*K*(d+2) < b)
    (hs : (16*d)^(2*(16*d)) ≤ b) :
    ∃ p ∈ primesAt b d, ∃ q ∈ primesAt b d, p ≠ q ∧ key K p = key K q := by
  have h : ((primesAt b d).image (key K)).card < (primesAt b d).card := by
    have ub : ∀ p ∈ primesAt b d, p ≤ b^(d+1) := fun _ h =>
      (mem_Ioc.mp (mem_filter.mp h).1).2
    apply (count hk ub).trans_lt
    apply (Nat.mul_le_mul_left _ (log_scaled b (d+1) (by omega) (by omega))).trans_lt
    rw [Nat.mul_comm b,←Nat.mul_assoc]
    have small : 4*K*(d+1) < b := (Nat.mul_le_mul_left _ (show d+1 ≤ d+2 by omega)).trans_lt hb
    apply (Nat.mul_lt_mul_of_pos_right small (by omega : 0 < b)).trans_le
    rw [←pow_two]
    exact (Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 2 ≤ d-1)).trans
      (primesAt_card (r:=d) (by omega) hs)
  exact exists_ne_map_eq_of_card_lt_of_maps_to (f:=key K) h (fun _ m => mem_image_of_mem _ m)

theorem position (hk : 0 < K) (hp : p ≤ n) :
    key K p ∈ range (Nat.log 2 n+1) ×ˢ range (4*K) := by
  refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    (show Nat.log 2 p ≤ Nat.log 2 n from Nat.log_mono_right hp)),mem_range.mpr ?_⟩
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mpr
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  rw [pow_succ'] at h
  apply (Nat.mul_lt_mul_of_pos_left h (by omega : 0 < 2*K)).trans_eq
  ring

def sectionOf (P : Finset ℕ) (u : ℕ → ℕ × ℕ) (i : ℕ × ℕ) :=
  P.filter (fun q => u q = i)

variable {u : ℕ → ℕ × ℕ}

theorem section_ne (hi : i ∈ P.image u) : (sectionOf P u i).Nonempty := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  exact ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩

theorem sup_mem (hi : i ∈ P.image u) : (sectionOf P u i).sup id ∈ sectionOf P u i := by
  obtain ⟨q,hq,h⟩ := exists_max_image _ id (section_ne hi)
  have e : (sectionOf P u i).sup id = q := le_antisymm (Finset.sup_le_iff.mpr h) (le_sup (f:=id) hq)
  exact e.symm ▸ hq

theorem section_sub (refine : ∀ p ∈ P, ∀ q ∈ P, u p = u q → key K p = key K q)
    (hp : p ∈ sectionOf P u i) : sectionOf P u i ⊆ slice P K (key K p) := by
  intro q hq
  obtain ⟨qp,qe⟩ := mem_filter.mp hq
  obtain ⟨pp,pe⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨qp,refine _ qp _ pp (qe.trans pe.symm)⟩

theorem section_price (refines : ∀ p ∈ P, ∀ q ∈ P, u p = u q → key K p = key K q)
    (big : ∀ p ∈ P, 2*K ≤ p) (pos : ∀ p ∈ P, 0 < p) (hp : p ∈ sectionOf P u i) :
    K * (sectionOf P u i).card ≤ p := by
  have sub := section_sub refines hp
  apply (Nat.mul_le_mul_left _ (card_le_card sub)).trans
  exact price (mem_image_of_mem _ (mem_filter.mp hp).1) big pos (sub hp)

theorem section_fits (refines : ∀ p ∈ P, ∀ q ∈ P, u p = u q → key K p = key K q)
    (pos : ∀ p ∈ P, 0 < p) (hi : i ∈ P.image u) (hp : p ∈ sectionOf P u i) :
    p ≤ (sectionOf P u i).sup id ∧ K * (sectionOf P u i).sup id ≤ (K+1) * p := by
  have h := section_sub refines hp (sup_mem hi)
  have w := width (pos p (mem_filter.mp hp).1) (mem_filter.mp h).2
  rw [Nat.mul_assoc,Nat.mul_assoc] at w
  rw [Nat.add_mul,one_mul]
  exact ⟨le_sup (f:=id) hp,by omega⟩

theorem split_exists (hd : 3 ≤ d) (hc : d < c) (hk : 0 < K) (hb : 4*K*(d+2) < b)
    (hs : (16*d)^(2*(16*d)) ≤ b) :
    let P := band (b^d) (b^c)
    ∃ u : ℕ → ℕ × ℕ, (∀ p ∈ P, ∀ q ∈ P, u p = u q → key K p = key K q) ∧
      (P.image u).card ≤ 4*K*(Nat.log 2 (b^c)+1) ∧
      ∃ i ∈ P.image u, (sectionOf P u i).card = 2 ∧ (sectionOf P u i).sup id ≤ b^(d+1) := by
  intro P
  have sub : primesAt b d ⊆ P := by
    intro p hp
    obtain ⟨m,pr⟩ := mem_filter.mp hp
    obtain ⟨l,h⟩ := mem_Ioc.mp m
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,h.trans (Nat.pow_le_pow_right (by omega : 0 < b) hc)⟩,pr⟩
  obtain ⟨p,hp,q,hq,ne,same⟩ := pair_key hd hk hb hs
  let S : Finset ℕ := {p,q}
  have inside : S ⊆ primesAt b d := by
    intro z hz
    simp only [S,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hp
    · exact hq
  let v := fun z => if z ∈ S then (0,0) else key K z
  have nonzero : ∀ z ∈ P, key K z ≠ (0,0) := by
    intro z hz zero
    have h := Nat.log_pos (by decide : 1 < 2) (band_prime hz).two_le
    exact h.ne' (congrArg Prod.fst zero)
  have at_zero (z : ℕ) (hz : z ∈ P) : v z = (0,0) ↔ z ∈ S := by
    unfold v
    by_cases h : z ∈ S <;> simp [h,nonzero _ hz]
  have const (z : ℕ) (hz : z ∈ S) : key K z = key K q := by
    simp only [S,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact same
    · rfl
  have eq : sectionOf P v (0,0) = S := by
    ext z
    rw [sectionOf,mem_filter]
    exact ⟨fun ⟨h,e⟩ => (at_zero _ h).mp e, fun h =>
      ⟨sub (inside h),(at_zero _ (sub (inside h))).mpr h⟩⟩
  refine ⟨v,?_,?_,(0,0),?_,?_,?_⟩
  · intro y hy z hz he
    by_cases h : y ∈ S
    · exact (const _ h).trans (const z ((at_zero z hz).mp (he.symm.trans ((at_zero y hy).mpr h)))).symm
    have hn : z ∉ S := fun m => h ((at_zero _ hy).mp (he.trans ((at_zero _ hz).mpr m)))
    simpa [v,h,hn] using he
  · rw [Nat.mul_comm,←card_range (4*K),←card_range (Nat.log 2 (b^c)+1),←card_product]
    apply card_le_card
    intro j hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    unfold v
    split
    · exact mem_product.mpr ⟨mem_range.mpr (Nat.succ_pos _),mem_range.mpr (by dsimp;omega)⟩
    · exact position hk (mem_Ioc.mp (mem_filter.mp hz).1).2
  · exact mem_image.mpr ⟨p,sub hp,(at_zero _ (sub hp)).mpr (by simp [S])⟩
  · simp [eq,S,ne]
  · rw [eq]
    exact Finset.sup_le_iff.mpr fun _ h => (mem_Ioc.mp (mem_filter.mp (inside h)).1).2

#print axioms split_exists
end Dyadic
end E1189.SharpTail
