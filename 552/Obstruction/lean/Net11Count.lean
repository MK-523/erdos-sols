import Net11Frame

namespace E552.Frame
open E552.Defect E552.PosSpec
variable {N d x k c B r : Nat} {G W : Rows} {L : List Nat}

/-- Exact number of distinct ordered edges of the defect graph covered
by one or more of these lines. -/
def covered (N : Nat) (G : Rows) (L : List Nat) (W : Rows) :=
  S (V N) fun x => S (D N G x) fun y =>
    if ∃ i ∈ L, x ∈ W i ∧ y ∈ W i then 1 else 0

def uncovered (N : Nat) (G : Rows) (L : List Nat) (W : Rows) :=
  S (V N) fun x => S (D N G x) fun y =>
    if ∃ i ∈ L, x ∈ W i ∧ y ∈ W i then 0 else 1

def Total (N : Nat) (G : Rows) := S (V N) fun x => (D N G x).length

theorem partition (N : Nat) (G : Rows) (L : List Nat) (W : Rows) :
    covered N G L W + uncovered N G L W = Total N G := by
  unfold covered uncovered Total
  rw [← S_add]
  refine S_eq fun x _ => ?_
  rw [← S_add]
  conv => rhs; rw [← Nat.mul_one (D N G x).length,← S_const]
  exact S_eq fun y _ => by split <;> rfl

def ValidLines (N d : Nat) (G : Rows) (L : List Nat) (W : Rows) : Prop :=
  L.Nodup ∧ (∀ i ∈ L, (W i).Nodup ∧ Valid N (W i) ∧ d+1≤(W i).length ∧
      ∀ x ∈ W i, ∀ y ∈ W i, x≠y → Gap G x y) ∧
    (∀ i ∈ L, ∀ j ∈ L, i≠j →
      ∀ x ∈ W i, x ∈ W j → ∀ y ∈ W i, y ∈ W j → x=y)

private theorem single_count (v : ValidLines N d G L W) (x y : Nat) (ne : x≠y) :
    (if ∃ i ∈ L, x ∈ W i ∧ y ∈ W i then 1 else 0) =
      S L (fun i => if x ∈ W i ∧ y ∈ W i then 1 else 0) := by
  by_cases e : ∃ i ∈ L, x ∈ W i ∧ y ∈ W i
  · rw [if_pos e]
    obtain ⟨i,hi,ix,iy⟩ := e
    have sub : [i] ⊆ L := by simpa
    have o : 1 = S [i] (fun _ => 1) := rfl
    conv => lhs; rw [o,S_sub (by simp) v.1 sub]
    refine S_eq fun j hj => ?_
    by_cases ij : i=j
    · subst j
      simp [ix,iy]
    have no : ¬(x ∈ W j ∧ y ∈ W j) := fun h =>
      ne (v.2.2 i hi j hj ij x ix h.1 y iy h.2)
    rw [if_neg no,if_neg (fun e => ij (List.mem_singleton.mp e).symm)]
  · rw [if_neg e,S_eq (g:=fun _ => 0) (fun i hi => if_neg (fun h => e ⟨i,hi,h⟩)),
      S_const,Nat.mul_zero]

private theorem line_count (v : ValidLines N d G L W) {i : Nat} (hi : i ∈ L) :
    S (V N) (fun x => S (D N G x) (fun y =>
        if x ∈ W i ∧ y ∈ W i then 1 else 0)) = (W i).length*((W i).length-1) := by
  obtain ⟨nw,bw,_,cl⟩ := v.2.1 i hi
  have sub : W i ⊆ V N := fun x hx => List.mem_range.mpr (bw _ hx)
  rw [← S_const (W i),S_sub nw List.nodup_range sub]
  refine S_eq fun x hx => ?_
  by_cases xi : x ∈ W i
  · have xb := bw _ xi
    rw [if_pos xi]
    have val : x ∉ D N G x := (simple_D N G).loopless x xb
    have nd : (x::D N G x).Nodup := List.nodup_cons.mpr ⟨val,(simple_D N G).nodup x xb⟩
    have inc : W i ⊆ x :: D N G x := by
      intro y hy
      by_cases h : x=y
      · exact List.mem_cons.mpr (.inl h.symm)
      exact List.mem_cons.mpr (.inr (mem_D.mpr ⟨bw _ hy,cl x xi y hy h⟩))
    have eq := S_sub nw nd inc (fun _ => 1)
    rw [S_const,Nat.mul_one,S_cons,if_pos xi] at eq
    simp only [xi,true_and]
    omega
  · simp only [xi,false_and,if_false,S_const,Nat.mul_zero]

theorem exact_count (v : ValidLines N d G L W) :
    covered N G L W = S L (fun i => (W i).length*((W i).length-1)) := by
  unfold covered
  let f := fun x y i => if x ∈ W i ∧ y ∈ W i then 1 else 0
  have row (x) (_ : x ∈ V N) :
      S (D N G x) (fun y => if ∃ i ∈ L, x ∈ W i ∧ y ∈ W i then 1 else 0) =
      S L (fun i => S (D N G x) fun y => f x y i) := by
    rw [← S_swap (D N G x) L (f x)]
    exact S_eq fun y hy => single_count v x y (mem_D.mp hy).2.1
  rw [S_eq row,S_swap (V N) L (fun x i => S (D N G x) fun y => f x y i)]
  exact S_eq fun i hi => line_count v hi

theorem count_lower (v : ValidLines N d G L W) :
    L.length*((d+1)*d) ≤ covered N G L W := by
  rw [exact_count v,← S_const]
  refine S_le fun i hi => ?_
  have h := (v.2.1 i hi).2.2.1
  exact Nat.mul_le_mul h (by omega)

theorem class_count (cl : Classes N d r G) :
    ∃ (L : List Nat) (W : Rows), L.length=r*d ∧ ValidLines N d G L W ∧
      r*d*((d+1)*d) ≤ covered N G L W := by
  obtain ⟨C,F,W,_,lc,nl,lf,ln,_,cross⟩ := cl
  have sz : (C.flatMap F).length = r*d := by
    rw [List.length_flatMap]
    change S C (fun v => (F v).length) = r*d
    rw [S_eq (g:=fun _ => d) lf,S_const,lc]
  have v : ValidLines N d G (C.flatMap F) W := ⟨nl,ln,cross⟩
  exact ⟨C.flatMap F,W,sz,v,by rw [← sz]; exact count_lower v⟩

end E552.Frame
