import DenseConcreteLayout

/-! # Exact cardinality of the schedule after copying -/
noncomputable section
namespace E1189.Dense.Concrete
open Finset SharpTail Joint
open scoped Classical
set_option maxHeartbeats 2800000
variable {t x b : ℕ} {s : Scale t} {m : Partition s b x}
variable {E P₀ : Finset ℕ} {n : Row m → ℕ}

theorem word_count (u : Cell m n) : Fintype.card (Word u) = mult m u.2.val.1 := by
  rw [Fintype.card_pi]
  exact (prod_attach (mask u) (fun j => Fintype.card (Q m j))).trans (used_mult (sub u.2))

def mass (m : Partition s b x) (n : Row m → ℕ) (P : Finset ℕ) :=
  grid s b P - (∑ V ∈ subsets m, n (P,V)) + ∑ V ∈ subsets m,n (P,V)*mult m V

theorem mass_count (P : Big s b) :
    (∑ e : Tag P m n, mult m e.val.1) = mass m n P.val := by
  have attach := sum_attach (tags m n P.val) (fun o => mult m o.1)
  apply attach.trans
  rw [tags,sum_sigma,sum_insert (not_empty m)]
  simp only [sum_const,card_range,smul_eq_mul]
  have empty : quota m n P.val ∅ * mult m ∅ =
      grid s b P.val - (∑ V ∈ subsets m, n (P.val,V)) := by simp [quota,mult]
  rw [empty,mass]
  congr 1
  apply sum_congr rfl
  intro V hV
  rw [quota,if_neg (mem_filter.mp hV).2.ne_empty]

namespace Data
variable (a : Data m E P₀ n)

theorem count_mass : a.book.labels.card = ∑ P ∈ tuples s b, mass m n P := by
  change (univ.image (code (m:=m) (n:=n))).card = _
  rw [card_image_of_injective _ code_inj,card_univ,Fintype.card_sigma]
  simp only [word_count]
  rw [Fintype.sum_sigma]
  apply Eq.trans _ (sum_attach (tuples s b) (mass m n))
  apply sum_congr rfl
  intro P _
  exact mass_count P

theorem label_count (v : ℕ) :
    v + a.book.labels.card =
      SharpFill.actual (rows m) v (positions s b) (copies m) n := by
  have add : (∑ P ∈ tuples s b, (grid s b P - (∑ V ∈ subsets m,n (P,V)))) +
      (∑ P ∈ tuples s b, ∑ V ∈ subsets m,n (P,V)) = positions s b := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro P hp
    exact Nat.sub_add_cancel (a.strictly ⟨P,hp⟩).le
  rw [a.count_mass,SharpFill.actual,SharpFill.value,rows,sum_product,sum_product]
  unfold mass
  rw [sum_add_distrib,←add,Nat.add_sub_cancel,Nat.add_assoc]
  rfl

#print axioms label_count
end Data
end E1189.Dense.Concrete
