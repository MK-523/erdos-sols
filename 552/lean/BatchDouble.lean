import BatchCharge

namespace E552.Batch
open E552.Defect E552.PosSpec E552.Diam
variable {N x y z t p : Nat} {G H : Rows} {X Y A B : List Nat}

private theorem nodup_shared (N : Nat) (H : Rows) (x y : Nat) :
    (shared N H x y).Nodup :=
  List.filter_sublist.nodup (List.filter_sublist.nodup List.nodup_range)

private theorem valid_shared (N : Nat) (H : Rows) (x y : Nat) :
    Valid N (shared N H x y) :=
  fun _ hz => (mem_D.mp (List.mem_filter.mp hz).1).1

private theorem one_hit (s : Simple N G) (u : UniqueCommon N G)
    (xb : x<N) (zb : z<N) (ne : x≠z) (nx : X.Nodup) (inc : X ⊆ G x) :
    hits G X z ≤ 1 := by
  have e : (X.filter fun v => decide (v ∈ G z)) ⊆
      ((G x).filter fun v => decide (v ∈ G z)) := by
    intro a ha
    exact List.mem_filter.mpr ⟨inc (List.mem_filter.mp ha).1,(List.mem_filter.mp ha).2⟩
  exact Nat.le_trans ((List.filter_sublist.nodup nx).length_le_of_subset e)
    (common_le_one s u xb zb ne)

private def trimmed (G : Rows) (X : List Nat) (y : Nat) :=
  X.filter fun i => decide (i ∉ G y)

private theorem one_way (s : Simple N G) (u : UniqueCommon N G)
    (sub : ∀ x, x<N → H x ⊆ G x)
    (xb : x<N) (yb : y<N) (ne : x ≠ y)
    (nx : X.Nodup) (inc : X ⊆ G x) (out : ∀ i ∈ X, i ∉ H x) :
    let P := Pres.Minus G H y
    X.length*P.length ≤ X.length+P.length+S P (hits (D N G) X) +
      S (shared N H x y) (hits G (trimmed G X y)) := by
  intro P
  have bx : Valid N X := fun a ha => s.bound x xb a (inc ha)
  have bp : Valid N P := fun a ha => s.bound y yb a (Pres.minus_mem.mp ha).1
  let L := shared N H x y
  have bl : Valid N L := valid_shared _ _ _ _
  have ba : Valid N (trimmed G X y) := fun a ha => bx a (List.mem_filter.mp ha).1
  have top : S X (fun _ => P.length) ≤ S X (fun i =>
      1 + P.length*(if i ∈ G y then 1 else 0) +
      hits (D N G) P i + (if decide (i ∉ G y) then hits G L i else 0)) := by
    refine S_le fun i hi => ?_
    by_cases iy : i ∈ G y
    · rw [if_pos iy,Nat.mul_one]; omega
    · rw [if_neg iy,Nat.mul_zero,Nat.add_zero,if_pos (decide_eq_true iy)]
      exact charge s u sub xb yb ne (inc hi) iy (out i hi)
  have e := hits_swap s ba bl
  unfold trimmed at e
  rw [S_filter] at e
  rw [S_const,S_add,S_add,S_add,S_const,Nat.mul_one,S_mul,← hits_eq,
    hits_swap (simple_D N G) bx bp,e] at top
  have r := Nat.mul_le_mul_left P.length (one_hit s u xb yb ne nx inc)
  rw [Nat.mul_one] at r
  change _ ≤ _ + S L (hits G (X.filter fun i => decide (i ∉ G y)))
  omega

/-- A shared witness counted from both ends joins a pair from A × B.
    The two sets are disjoint, so each pair can arise at most once. -/
private theorem duplicate (s : Simple N G) (u : UniqueCommon N G)
    (ba : Valid N A) (bb : Valid N B) (dis : ∀ i ∈ A, ∀ j ∈ B, i ≠ j) :
    S (shared N H x y) (fun z => hits G A z * hits G B z) ≤ A.length*B.length := by
  let L := shared N H x y
  have sub : L ⊆ V N := fun i hi => List.mem_range.mpr (valid_shared N H x y i hi)
  calc
    _ ≤ S (V N) (fun z => hits G A z * hits G B z) := by
      rw [S_sub (nodup_shared N H x y) List.nodup_range sub]
      exact S_le fun _ _ => by split <;> omega
    _ = S B (fun i => S (G i) (hits G A)) := (weighted s bb _).symm
    _ ≤ _ := by
      rw [Nat.mul_comm,← S_const]
      refine S_le fun i hi => ?_
      rw [hits_swap s (s.bound i (bb i hi)) ba]
      conv => rhs; rw [← Nat.mul_one A.length, ← S_const]
      exact S_le fun j hj => common_le_one s u (bb i hi) (ba j hj) (Ne.symm (dis j hj i hi))

private theorem double_sum (s : Simple N G) (u : UniqueCommon N G)
    (xb : x<N) (yb : y<N)
    (na : A.Nodup) (sa : A ⊆ G x) (nb : B.Nodup) (sb : B ⊆ G y)
    (dis : ∀ i ∈ A, ∀ j ∈ B, i ≠ j) :
    S (shared N H x y) (hits G A) + S (shared N H y x) (hits G B) ≤
      A.length*B.length + overlap N H x y := by
  let L := shared N H x y
  have ba : Valid N A := fun i hi => s.bound x xb i (sa hi)
  have bb : Valid N B := fun i hi => s.bound y yb i (sb hi)
  have e : (shared N H y x).Perm L := by
    apply (List.perm_ext_iff_of_nodup (nodup_shared N H y x) (nodup_shared N H x y)).mpr
    intro z
    simp [shared,and_comm]
  have eq : S (shared N H y x) (hits G B) = S L (hits G B) := (e.map _).sum_nat
  rw [eq,← S_add]
  have bound : S L (fun z => hits G A z + hits G B z) ≤
      S L (fun z => hits G A z * hits G B z + 1) := by
    refine S_le fun z hz => ?_
    have zb := valid_shared N H x y z hz
    obtain ⟨zx,zy⟩ := List.mem_filter.mp hz
    have ha := one_hit s u xb zb (mem_D.mp zx).2.1 na sa
    have hb := one_hit s u yb zb (mem_D.mp (of_decide_eq_true zy)).2.1 nb sb
    by_cases p : hits G A z = 0
    · rw [p,Nat.zero_mul]; omega
    · rw [show hits G A z = 1 by omega,Nat.one_mul]; omega
  rw [S_add L _ (fun _ => 1),S_const,Nat.mul_one] at bound
  exact Nat.le_trans bound (Nat.add_le_add_right (duplicate (H:=H) (x:=x) (y:=y) s u ba bb dis) _)

/-- Count the selected-deleted pairs in each direction. The only shared
    witnesses have selected neighbors at both ends, so at most t² are
    counted twice. -/
theorem routes_double (s : Simple N G) (u : UniqueCommon N G)
    (sub : ∀ x, x<N → H x ⊆ G x)
    (xb : x<N) (yb : y<N) (ne : x ≠ y)
    (nx : X.Nodup) (inc : X ⊆ G x) (out : ∀ i ∈ X, i ∉ H x)
    (ny : Y.Nodup) (inc' : Y ⊆ G y) (out' : ∀ i ∈ Y, i ∉ H y)
    (tx : X.length=t) (ty : Y.length=t)
    (px : (Pres.Minus G H x).length=p) (py : (Pres.Minus G H y).length=p) :
    2*(t*p) ≤ 2*(t+p) + S (Pres.Minus G H y) (hits (D N G) X) +
      S (Pres.Minus G H x) (hits (D N G) Y) + t*t + overlap N H x y := by
  let A := trimmed G X y
  let B := trimmed G Y x
  have ax : A ⊆ X := List.filter_sublist.subset
  have by' : B ⊆ Y := List.filter_sublist.subset
  have na : A.Nodup := List.filter_sublist.nodup nx
  have nb : B.Nodup := List.filter_sublist.nodup ny
  have dis : ∀ i ∈ A, ∀ j ∈ B, i ≠ j := by
    rintro i hi j hj rfl
    exact (of_decide_eq_true (List.mem_filter.mp hi).2) (inc' (by' hj))
  have h := double_sum (H:=H) s u xb yb na (fun _ h => inc (ax h))
    nb (fun _ h => inc' (by' h)) dis
  have bound := Nat.mul_le_mul (na.length_le_of_subset ax) (nb.length_le_of_subset by')
  have l := one_way s u sub xb yb ne nx inc out
  have r := one_way s u sub yb xb (Ne.symm ne) ny inc' out'
  dsimp only [A,B] at h bound
  dsimp only at l r
  rw [tx,ty] at bound
  rw [tx,py] at l
  rw [ty,px] at r
  omega

#print axioms routes_double
end E552.Batch
