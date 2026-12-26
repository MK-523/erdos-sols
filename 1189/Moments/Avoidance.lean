import Structure1189
import PackedShort

/-!
Inclusion-exclusion over missed points with s additional unused symbols
per modulus. Each ordinary residue remains a distinct option.
-/
namespace E1189.Moments
open Finset
open scoped Classical

def holes (T : Finset ℕ) (d : ℕ) := (T.image fun x => x % d).card

def z (S X : Finset ℕ) (s : ℕ) : ℚ :=
  ∑ T ∈ X.powerset, (-1:ℚ)^T.card * ∏ d ∈ S, ((d:ℚ) + s - holes T d)

noncomputable def good (S X : Finset ℕ) (s : ℕ) :=
  (S.pi (fun d => range (d+s))).filter fun a =>
    ∀ x ∈ X, ∃ d, ∃ h : d ∈ S, a d h = x % d

private def assignments (S : Finset ℕ) (s : ℕ) := S.pi (fun d => range (d+s))

private theorem avoid {S X T : Finset ℕ} (s : ℕ) (hT : T ⊆ X) :
    ((assignments S s).filter fun a => T ⊆ Incidence.misses X a) =
      S.pi (fun d => range (d+s) \ T.image (fun x => x%d)) := by
  ext a
  rw [mem_filter,mem_pi]
  constructor
  · rintro ⟨ha,hm⟩ d hd
    refine mem_sdiff.mpr ⟨mem_pi.mp ha d hd,?_⟩
    intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    exact (mem_filter.mp (hm hx)).2 d hd he
  intro h
  refine ⟨mem_pi.mpr (fun d hd => (mem_sdiff.mp (h d hd)).1),?_⟩
  intro x hx
  refine mem_filter.mpr ⟨hT hx,fun d hd he => ?_⟩
  exact (mem_sdiff.mp (h d hd)).2 (mem_image.mpr ⟨x,hx,he⟩)

private theorem avoid_card {S X T : Finset ℕ} (hv : Valid S) (s : ℕ) (hT : T ⊆ X) :
    (((assignments S s).filter fun a => T ⊆ Incidence.misses X a).card : ℚ) =
      ∏ d ∈ S, ((d:ℚ) + s - holes T d) := by
  rw [avoid s hT,card_pi,Nat.cast_prod]
  refine prod_congr rfl (fun d hd => ?_)
  have sub : T.image (fun x => x%d) ⊆ range (d+s) := by
    intro r hr
    obtain ⟨x,_,rfl⟩ := mem_image.mp hr
    have hm := Nat.mod_lt x (lt_trans Nat.zero_lt_one (hv d hd))
    exact mem_range.mpr (by omega)
  rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),card_range,Nat.cast_add,holes]

private theorem hit {S X : Finset ℕ} (a : ∀ d, d ∈ S → ℕ) :
    Incidence.misses X a = ∅ ↔ ∀ x ∈ X, ∃ d, ∃ h : d ∈ S, a d h = x % d := by
  constructor
  · intro he x hx
    by_contra hm
    have hl : x ∈ Incidence.misses X a :=
      mem_filter.mpr ⟨hx,fun d hd h => hm ⟨d,hd,h.symm⟩⟩
    exact (notMem_empty x) (he ▸ hl)
  intro h
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx,hm⟩ := mem_filter.mp hx
  obtain ⟨d,hd,he⟩ := h x hx
  exact hm d hd he.symm

theorem z_eq {S X : Finset ℕ} (hv : Valid S) (s : ℕ) :
    z S X s = ((good S X s).card : ℚ) := by
  unfold z
  calc
    _ = ∑ T ∈ X.powerset, ∑ a ∈ assignments S s,
          if T ⊆ Incidence.misses X a then (-1 : ℚ)^T.card else 0 := by
      refine sum_congr rfl (fun T hT => ?_)
      rw [← avoid_card hv s (mem_powerset.mp hT),← sum_filter,sum_const,
        nsmul_eq_mul,mul_comm]
    _ = ∑ a ∈ assignments S s, if Incidence.misses X a = ∅ then (1 : ℚ) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      exact_mod_cast Incidence.cancel (show Incidence.misses X a ⊆ X from filter_subset _ _)
    _ = _ := by
      simp_rw [hit]
      exact sum_boole _ _

theorem good_le {S X : Finset ℕ} {k : ℕ} (hk : S.card = k)
    (hb : ∀ d ∈ S, d ≤ 2^k) {s : ℕ} (hs : s ≤ 2) :
    (good S X s).card ≤ (2^k + 2)^k := by
  unfold good
  apply (card_filter_le _ _).trans
  rw [card_pi]
  calc
    _ ≤ ∏ _d ∈ S, (2^k + 2) := prod_le_prod' fun d hd => by
      rw [card_range]
      exact Nat.add_le_add (hb d hd) hs
    _ = _ := by rw [prod_const,hk]

#print axioms z_eq
#print axioms good_le

end E1189.Moments
