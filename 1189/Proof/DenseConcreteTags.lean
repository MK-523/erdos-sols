import DenseConcreteLift
noncomputable section
namespace E1189.Dense.Concrete
open Finset SharpTail Joint
open scoped Classical
set_option maxHeartbeats 2200000
variable {t x b : ℕ} {s : Scale t} {m : Partition s b x}
variable {E P₀ P : Finset ℕ} {n : Row m → ℕ}

def used (m : Partition s b x) (V : Finset m.ι) := univ.filter fun j : J m => j.val ∈ V

theorem used_image {V : Finset m.ι} (sub : V ⊆ m.I) :
    (used m V).image Subtype.val = V := by
  ext j
  exact ⟨fun h => by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hi).2,fun h =>
      mem_image.mpr ⟨⟨j,sub h⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩⟩

theorem used_card {V : Finset m.ι} (sub : V ⊆ m.I) : (used m V).card = V.card := by
  rw [←card_image_of_injective _ Subtype.val_injective,used_image sub]

theorem used_mult {V : Finset m.ι} (sub : V ⊆ m.I) :
    (∏ j ∈ used m V, Fintype.card (Q m j)) = mult m V := by
  conv_rhs => rw [mult,←used_image sub,prod_image Subtype.val_injective.injOn]
  apply prod_congr rfl
  intro j _
  exact Fintype.card_coe _

def quota (m : Partition s b x) (n : Row m → ℕ) (P : Finset ℕ) (V : Finset m.ι) :=
  if V = ∅ then grid s b P - ∑ W ∈ subsets m, n (P,W) else n (P,V)

def tags (m : Partition s b x) (n : Row m → ℕ) (P : Finset ℕ) :=
  (insert ∅ (subsets m)).sigma fun V => range (quota m n P V)

theorem not_empty (m : Partition s b x) : ∅ ∉ subsets m := by simp [subsets]

abbrev Big (s : Scale t) (b : ℕ) := ↥(tuples s b)
abbrev Tag (P : Big s b) (m : Partition s b x) (n : Row m → ℕ) := ↥(tags m n P.val)
abbrev Active (P : Big s b) (m : Partition s b x) (n : Row m → ℕ) (e : Tag P m n) :=
  used m e.val.1

theorem sub {P : Big s b} (e : Tag P m n) : e.val.1 ⊆ m.I := by
  rcases mem_insert.mp (mem_sigma.mp e.property).1 with h|h
  · rw [h]; exact empty_subset _
  exact mem_powerset.mp (mem_filter.mp h).1

namespace Data
variable (a : Data m E P₀ n)
include a

theorem strictly (P : Big s b) :
    (∑ V ∈ subsets m, n (P.val,V)) < grid s b P.val :=
  lt_of_le_of_lt (sum_le_sum fun _ hV =>
    (a.bounds _ (mem_product.mpr ⟨P.property,hV⟩)).2) (spaces m a.base a.fine E P.property)

theorem count_tags (P : Big s b) : Fintype.card (Tag P m n) = grid s b P.val := by
  have h := a.strictly P
  rw [Fintype.card_coe,tags,card_sigma,sum_insert (not_empty _)]
  simp only [card_range]
  rw [show quota m n P.val ∅ = grid s b P.val - ∑ W ∈ subsets m, n (P.val,W) by simp [quota]]
  have eq : (∑ V ∈ subsets m, quota m n P.val V) = ∑ V ∈ subsets m, n (P.val,V) := by
    refine sum_congr rfl fun V hV => if_neg (mem_filter.mp hV).2.ne_empty
  rw [eq,Nat.sub_add_cancel h.le]

def slot (P : Big s b) : Tag P m n ≃ Fin (grid s b P.val) :=
  Fintype.equivFinOfCardEq (a.count_tags P)

theorem tag_bound {P : Big s b} (e : Tag P m n) :
    (Active P m n e).card ≤ 2*s.r ∧
      (∏ j ∈ Active P m n e, Fintype.card (Q m j)) ≤ x := by
  rw [Active,used_card (sub e),used_mult (sub e)]
  by_cases z : e.val.1 = ∅
  · have := a.base.limit
    simp [z,mult]
    omega
  have hv := (mem_insert.mp (mem_sigma.mp e.property).1).resolve_left z
  have u := mem_range.mp (mem_sigma.mp e.property).2
  rw [quota,if_neg z] at u
  have row : (P.val,e.val.1) ∈ rows m := mem_product.mpr ⟨P.property,hv⟩
  have p := lt_of_le_of_lt (Nat.zero_le _) (u.trans_le (a.bounds _ row).2)
  refine ⟨subset_length m a.base hv P.property p,?_⟩
  exact (step_bound m a.base row p).trans ((Nat.pow_le_pow_right a.base.pos
    (by have := s.bounds;omega : 2*s.B+1 ≤ 2*s.r)).trans a.base.left)
#print axioms tag_bound
end Data
end E1189.Dense.Concrete
