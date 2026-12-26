import Init

namespace E552.Ball

variable {α : Type}

/-- Enumerate the sublists of a fixed ground list in its original order. -/
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | a::A => subsets A ++ (subsets A).map (List.cons a)

theorem size (A : List α) : (subsets A).length=2^A.length := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [subsets,List.length_append,List.length_map,ih,List.length_cons,
      Nat.pow_succ,Nat.mul_two]

private theorem filter_mem (A : List α) (p : α → Bool) :
    A.filter p ∈ subsets A := by
  induction A with
  | nil => simp [subsets]
  | cons a A ih =>
    rw [List.filter_cons,subsets,List.mem_append]
    split
    · exact .inr (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact .inl ih

theorem member {A U : List α} (na : A.Nodup) (sub : U ⊆ A) :
    ∃ W ∈ subsets A, W ⊆ U ∧ U ⊆ W ∧ W.length ≤ U.length := by
  classical
  let p := fun a => decide (a ∈ U)
  have w : A.filter p ⊆ U := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  exact ⟨A.filter p,filter_mem A p,w,
    fun _ h => List.mem_filter.mpr ⟨sub h,decide_eq_true h⟩,
    (List.filter_sublist.nodup na).length_le_of_subset w⟩

private theorem weighted (b : Nat) (A : List α) (t : Nat) :
    ((subsets A).map fun W => b^(A.length+t-W.length)).sum =
      b^t*(b+1)^A.length := by
  induction A generalizing t with
  | nil => simp [subsets]
  | cons a A ih =>
    rw [subsets,List.map_append,List.sum_append,List.map_map,List.length_cons]
    have one : (fun W : List α => b^(A.length+1+t-W.length)) =
        (fun W => b^(A.length+(t+1)-W.length)) := by
      funext W
      congr 1
      omega
    have two : (fun W : List α => b^(A.length+1+t-W.length)) ∘ List.cons a =
        (fun W => b^(A.length+t-W.length)) := by
      funext W
      simp only [Function.comp_apply,List.length_cons]
      congr 1
      omega
    rw [one]
    have two' : (fun W : List α => b^(A.length+(t+1)-W.length)) ∘ List.cons a =
        (fun W => b^(A.length+t-W.length)) := by rw [← one]; exact two
    rw [two',ih,ih,Nat.pow_succ b t,Nat.pow_succ (b+1)]
    grind only

private theorem weighted_lower (b r l : Nat) (hb : 0<b) (L : List (List α)) :
    b^l * (L.filter fun W => decide (W.length≤r)).length ≤
      (L.map fun W => b^(l+r-W.length)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    split
    · next h =>
      have i : a.length≤r := of_decide_eq_true h
      rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
      exact Nat.add_le_add (Nat.pow_le_pow_right hb (by omega)) ih
    · exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- An integral version of the geometric-series upper bound. -/
private theorem geometric {b i : Nat} (hi : i≤b) :
    (b+1)^i*(b-i) ≤ b^i*b := by
  induction i with
  | zero => simp
  | succ i ih =>
    have eq : b-i = (b-(i+1))+1 := by omega
    have one : (b+1)*(b-(i+1)) ≤ b*(b-i) := by
      rw [eq,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
      omega
    rw [Nat.pow_succ,Nat.mul_assoc]
    have step := Nat.mul_le_mul_left ((b+1)^i) one
    refine Nat.le_trans step ?_
    rw [Nat.mul_left_comm, Nat.pow_succ, Nat.mul_comm (b^i) b, Nat.mul_assoc]
    exact Nat.mul_le_mul_left b (ih (by omega))

private theorem block (k : Nat) (pos : 0<k) :
    (2*k+1)^k ≤ (2*k)^k*2 := by
  have a := geometric (b:=2*k) (i:=k) (by omega)
  rw [show 2*k-k=k by omega,← Nat.mul_assoc] at a
  exact Nat.le_of_mul_le_mul_right a pos

theorem ballSize {A : List α} {k N r : Nat} (pos : 0<k) (len : A.length ≤ k*N) :
    ((subsets A).filter fun W => decide (W.length ≤ r)).length ≤ (2*k)^r * 2^N := by
  let b := 2*k
  have bp : 0<b := by unfold b; omega
  have h := weighted_lower b r A.length bp (subsets A)
  rw [weighted] at h
  have top : (b+1)^(k*N) ≤ b^(k*N)*2^N := by
    have u := Nat.pow_le_pow_left (block k pos) N
    rw [Nat.mul_pow ((2*k)^k),← Nat.pow_mul,← Nat.pow_mul] at u
    exact u
  let d := k*N-A.length
  have eq : A.length+d = k*N := Nat.add_sub_of_le len
  have adjust : b^d*(b+1)^A.length ≤ (b+1)^(k*N) := by
    have e := Nat.mul_le_mul_left ((b+1)^A.length)
      (Nat.pow_le_pow_left (Nat.le_succ b) d)
    rw [← Nat.pow_add,eq,Nat.mul_comm] at e
    exact e
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=k*N) bp)
  have step := Nat.mul_le_mul_left (b^d) h
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_comm d,eq,
    Nat.mul_left_comm (b^d) (b^r)] at step
  refine Nat.le_trans step (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans adjust top)) ?_)
  rw [Nat.mul_left_comm]
  exact Nat.le_refl _

#print axioms size
#print axioms member
#print axioms ballSize
end E552.Ball
