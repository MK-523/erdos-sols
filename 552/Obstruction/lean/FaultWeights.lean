import FaultSum

namespace Square.Fault
section
open Classical

variable {α β : Type} {k t F : Nat} {I : α → β → Prop}

private theorem twice_product (a b : Nat) : a*b + a*b ≤ a*a + b*b := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm c a]
    omega
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm c b]
    omega

private theorem at_most_one {A : List α} (nd : A.Nodup)
    {P : α → Prop} (uniq : ∀ x y, P x → P y → x = y) :
    (part A P).length ≤ 1 := by
  by_cases h : ∃ a, P a
  · obtain ⟨a,ha⟩ := h
    have sub : part A P ⊆ [a] := by
      intro x hx
      exact List.mem_singleton.mpr (uniq x a (memPart.mp hx).2 ha)
    exact (ndPart nd P).length_le_of_subset sub
  · have sub : part A P ⊆ [] := fun x hx => False.elim (h ⟨x,(memPart.mp hx).2⟩)
    exact Nat.le_trans ((ndPart nd P).length_le_of_subset sub) (by simp)

private theorem one_sum {A : List α} (nd : A.Nodup)
    (P : α → Prop) [DecidablePred P] (uniq : ∀ x y, P x → P y → x = y) (c : Nat) :
    S A (fun x => if P x then c else 0) ≤ c := by
  rw [← S_part A P (fun _ => c),S_const]
  have le := Nat.mul_le_mul_right c (at_most_one nd uniq)
  rwa [Nat.one_mul] at le

private theorem outer_product (U : List α) (f : α → Nat) :
    S U (fun x => S U (fun y => f x * f y)) = S U f * S U f := by
  calc
    _ = S U (fun x => S U f * f x) :=
      S_eq fun x _ => by rw [S_mul,Nat.mul_comm]
    _ = _ := S_mul _ _ _

/-- After expanding the square of a line weight, the diagonal terms
    cost at most t times that weight. -/
private theorem single_line {U : List α} (nu : U.Nodup)
    (f : α → Nat) (cap : ∀ x ∈ U, f x ≤ t) :
    t * S U f ≤ t*t + S U (fun x => S U (fun y => if x ≠ y then f x*f y else 0)) := by
  let pair := fun x y => if x ≠ y then f x*f y else 0
  have le : S U (fun x => S U (fun y => f x*f y)) ≤
      S U (fun x => t*f x + S U (pair x)) := by
    refine S_le fun x hx => ?_
    have diag : S U (fun y => if x = y then f x*f x else 0) ≤ t*f x :=
      Nat.le_trans (one_sum nu (fun y => x = y) (fun _ _ e h => e.symm.trans h) _)
        (Nat.mul_le_mul_right _ (cap _ hx))
    apply Nat.le_trans _ (Nat.add_le_add_right diag (S U (pair x)))
    rw [← S_add]
    refine S_le fun y _ => ?_
    by_cases e : x = y <;> simp [pair,e]
  rw [outer_product,S_add,S_mul] at le
  have h := twice_product t (S U f)
  change t * S U f ≤ t*t + S U (fun x => S U (pair x))
  omega

/-- Ordered pairs of distinct points are charged on at most one line. -/
private theorem pair_budget {U : List α} {W : List β} {w : α → Nat}
    (p : Plane k I) (nw : W.Nodup) :
    S W (fun l => S U (fun x => S U (fun y =>
      if x ≠ y then (if I x l then w x else 0)*(if I y l then w y else 0) else 0))) ≤
    S U w * S U w := by
  rw [S_swap,← outer_product]
  refine S_le fun x _ => ?_
  rw [S_swap]
  refine S_le fun y _ => ?_
  by_cases ne : x ≠ y
  · let P := fun l => I x l ∧ I y l
    have uniq : ∀ l m, P l → P m → l = m :=
      fun _ _ a b => p.rect ne a.1 b.1 a.2 b.2
    apply Nat.le_trans _ (one_sum nw P uniq (w x*w y))
    refine S_le fun l _ => ?_
    by_cases a : I x l <;> by_cases b : I y l <;> simp [P,ne,a,b]
  · simp [ne,S_const]

/-- A weighted incidence estimate using only uniqueness of joining lines. -/
theorem weight_bound {U : List α} {W : List β} {w : α → Nat} (p : Plane k I)
    (nu : U.Nodup) (nw : W.Nodup) (capw : ∀ x ∈ U, w x ≤ t)
    (mass : S U w ≤ F) (len : W.length ≤ F) :
    t * (S W (fun l => S (part U (fun x => I x l)) w)) ≤ F*t*t + F*F := by
  let f := fun l x => if I x l then w x else 0
  let D := fun l => S U (fun x => S U (fun y => if x ≠ y then f l x*f l y else 0))
  have pairs : S W D ≤ F*F :=
    Nat.le_trans (pair_budget p nw) (Nat.mul_le_mul mass mass)
  have cap (l) (x) (hx : x ∈ U) : f l x ≤ t := by
    by_cases e : I x l
    · simpa [f,e] using capw x hx
    · simp [f,e]
  calc
    _ ≤ S W (fun l => t*t + D l) := by
      rw [← S_mul]
      refine S_le fun l _ => ?_
      rw [S_part]
      exact single_line nu (f l) (cap l)
    _ ≤ _ := by
      rw [S_add,S_const,Nat.mul_assoc F t t]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ len) pairs

end
#print axioms Square.Fault.weight_bound
end Square.Fault
