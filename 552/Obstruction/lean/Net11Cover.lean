import Net11Count

namespace E552.Frame
open E552.Defect E552.PosSpec
variable {N d x k c B r : Nat} {G W F : Rows} {L C : List Nat}

/-- Vertices which miss at least one parallel class. -/
def exceptional (N : Nat) (C : List Nat) (F W : Rows) :=
  (V N).filter fun x => C.any fun a => decide (x ∉ (F a).flatMap W)

theorem exceptional_iff :
    x ∈ exceptional N C F W ↔ x<N ∧ ∃ a ∈ C, ∀ i ∈ F a, x ∉ W i := by
  simp [exceptional,V,List.mem_flatMap]

private theorem one_class (nd : L.Nodup)
    (rows : ∀ i ∈ L, (W i).Nodup ∧ Valid N (W i) ∧ d+1≤(W i).length)
    (dis : ∀ i ∈ L, ∀ j ∈ L, i≠j → ∀ x ∈ W i, x ∉ W j) :
    S (V N) (fun x => if x ∉ L.flatMap W then 1 else 0) + L.length*(d+1) ≤ N := by
  have nf : (L.flatMap W).Nodup := by
    induction L with
    | nil => simp
    | cons i L ih =>
      have sub : L ⊆ i::L := fun _ h => List.mem_cons_of_mem _ h
      have hi : i ∈ i::L := by simp
      obtain ⟨out,no⟩ := List.nodup_cons.mp nd
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨(rows i hi).1,ih no (fun j h => rows j (sub h))
        (fun j h t ht => dis j (sub h) t (sub ht)),?_⟩
      intro x hx y hy eq
      obtain ⟨j,hj,yj⟩ := List.mem_flatMap.mp hy
      exact dis i hi j (sub hj) (fun e => out (e.symm ▸ hj)) x hx (eq.symm ▸ yj)
  have sub : L.flatMap W ⊆ V N := by
    intro y hy
    obtain ⟨j,hj,yj⟩ := List.mem_flatMap.mp hy
    exact List.mem_range.mpr ((rows j hj).2.1 y yj)
  have tot : L.length*(d+1) ≤ (L.flatMap W).length := by
    rw [List.length_flatMap,← S_const]
    exact S_le fun i hi => (rows i hi).2.2
  refine Nat.le_trans (Nat.add_le_add_left tot _) ?_
  rw [← Nat.mul_one (L.flatMap W).length,← S_const,
    S_sub nf List.nodup_range sub,← S_add]
  have v : N = S (V N) (fun _ => 1) := by rw [S_const,Nat.mul_one,List.length_range]
  conv => rhs; rw [v]
  refine S_le fun y _ => ?_
  by_cases e : y ∈ L.flatMap W <;> simp [e]

theorem exceptions (nl : (C.flatMap F).Nodup) (lf : ∀ a ∈ C, (F a).length=d)
    (rows : ∀ i ∈ C.flatMap F, (W i).Nodup ∧ Valid N (W i) ∧ d+1≤(W i).length)
    (dis : ∀ a ∈ C, ∀ i ∈ F a, ∀ j ∈ F a, i≠j → ∀ x ∈ W i, x ∉ W j) :
    (exceptional N C F W).length + C.length*(d*(d+1)) ≤ C.length*N := by
  let f := fun x a => if x ∉ (F a).flatMap W then 1 else 0
  have nf : ∀ a ∈ C, (F a).Nodup := (List.pairwise_flatMap.mp nl).1
  have low : (exceptional N C F W).length ≤ S (V N) (fun x => S C (f x)) := by
    unfold exceptional
    conv => lhs; rw [← Nat.mul_one (List.filter _ _).length,← S_const,S_filter]
    refine S_le fun x _ => ?_
    split
    · next miss =>
      obtain ⟨a,ha,m⟩ := List.any_eq_true.mp miss
      have out : x ∉ (F a).flatMap W := of_decide_eq_true m
      have pos : 0 < S C (f x) := by
        apply Nat.pos_of_ne_zero
        intro zero
        have z : S C (fun _ => 0)=S C (f x) := by rw [S_const,Nat.mul_zero,zero]
        have eq := each_eq (fun i _ => Nat.zero_le (f x i)) z a ha
        unfold f at eq
        rw [if_pos out] at eq
        omega
      exact pos
    · exact Nat.zero_le _
  refine Nat.le_trans (Nat.add_le_add_right low _) ?_
  rw [S_swap (V N) C f,← S_const C (d*(d+1)),← S_add,← S_const C N]
  refine S_le fun a ha => ?_
  have h := one_class (N:=N) (d:=d) (W:=W) (nf a ha)
    (fun i hi => rows i (List.mem_flatMap.mpr ⟨a,ha,hi⟩)) (dis a ha)
  rw [lf a ha] at h
  exact h


private theorem error_bound {z : Nat} (ck : c≤k) (dk : d=k-c) (rc : r≤2*c)
    (h : z+r*(d*(d+1)) ≤ r*k^2) : z ≤ 4*c^2*k := by
  have dk' : d ≤ k := by omega
  have sum : k=d+c := by omega
  have sq : k^2 ≤ d*(d+1)+2*c*k := by
    calc
      k^2 = (d+c)*k := by rw [← sum,Nat.pow_two]
      _ = k*d+c*k := by rw [Nat.add_mul,Nat.mul_comm d k]
      _ = (d+c)*d+c*k := by rw [← sum]
      _ = d*d+c*d+c*k := by rw [Nat.add_mul]
      _ ≤ _ := by
        have b := Nat.mul_le_mul_left c dk'
        rw [Nat.mul_assoc 2 c k, Nat.mul_add d d 1,Nat.mul_one]
        omega
  have a := Nat.mul_le_mul_left r sq
  rw [Nat.mul_add r] at a
  have v := Nat.mul_le_mul_right (2*c*k) rc
  rw [← Nat.mul_assoc (2*c), Nat.mul_mul_mul_comm 2 c 2 c,← Nat.pow_two c,show (2:Nat)*2=4 by decide] at v
  omega

/-- Under the square-order threshold at least 207/209 of all vertices
lie on a line in every one of the parallel classes simultaneously. -/
theorem full_coverage (cl : Classes (k^2) (k-c) r G) (rc : r≤2*c) (big : 418*c^2≤k) :
    ∃ (C : List Nat) (F W : Rows),
      C.Nodup ∧ C.length=r ∧ (∀ a ∈ C, (F a).length=k-c) ∧
      ValidLines (k^2) (k-c) G (C.flatMap F) W ∧
      (∀ a ∈ C, ∀ i ∈ F a, ∀ j ∈ F a, i≠j → ∀ x ∈ W i, x ∉ W j) ∧
      (exceptional (k^2) C F W).length + r*((k-c)*(k-c+1)) ≤ r*k^2 ∧
      (exceptional (k^2) C F W).length ≤ 4*c^2*k ∧
      209*(exceptional (k^2) C F W).length ≤ 2*k^2 := by
  obtain ⟨C,F,W,nc,lc,nl,lf,rows,dis,cross⟩ := cl
  have q := exceptions (N:=k^2) nl lf
    (fun i hi => ⟨(rows i hi).1,(rows i hi).2.1,(rows i hi).2.2.1⟩) dis
  rw [lc] at q
  have ck : c≤k := by
    by_cases h : c=0
    · omega
    have u := Nat.mul_le_mul_left c (show 1≤c by omega)
    rw [Nat.mul_one,← Nat.pow_two] at u
    omega
  have b := error_bound ck rfl rc q
  refine ⟨C,F,W,nc,lc,lf,⟨nl,rows,cross⟩,dis,q,b,?_⟩
  have v := Nat.mul_le_mul_right k big
  rw [Nat.mul_assoc 418] at v
  rw [Nat.mul_assoc 4] at b
  rw [← Nat.pow_two k] at v
  omega

#print axioms exceptional_iff
#print axioms exceptions
#print axioms full_coverage
end E552.Frame
