import Net11Gap
import Select11

namespace E552.Reserve
open E552.Defect E552.Network E552.Thin
abbrev Arc := Nat × Nat

theorem map_nd {α β : Type} {L : List α} (nd : L.Nodup) {f : α → β}
    (inj : ∀ a ∈ L, ∀ b ∈ L, f a=f b → a=b) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨fresh,nt⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih nt (fun a ha b hb => inj a (List.mem_cons_of_mem _ ha)
      b (List.mem_cons_of_mem _ hb))⟩
    intro h
    obtain ⟨a,ha,e⟩ := List.mem_map.mp h
    have ex := inj a (List.mem_cons_of_mem _ ha) x (by simp) e
    exact fresh (ex ▸ ha)

theorem filter_map {α β : Type} (L : List α) (f : α → β) (p : β → Bool) :
    ((L.map f).filter p).length = (L.filter fun i => p (f i)).length := by
  induction L with
  | nil => rfl
  | cons a L ih => cases h : p (f a) <;> simp [h,ih]

variable {N x y z d g p q r k m s t : Nat} {G H : Rows}

def ends (G : Rows) (x y : Nat) :=
  (G y).filter fun z => decide (0 < hits G (G x) z)

def bundle (G : Rows) (x y : Nat) : List Arc :=
  (ends G x y).map fun z => (mid G x z,z)

theorem ends_size (sg : Simple N G) (u : UniqueCommon N G)
    (xb : x<N) (yb : y<N) (off : y ∉ G x) :
    (ends G x y).length = walks3 G x y := by
  unfold walks3 ends
  have a := S_filter (G y) (fun z => decide (0 < hits G (G x) z)) (fun _ => 1)
  rw [S_const,Nat.mul_one] at a
  rw [a]
  refine S_eq fun v hv => ?_
  have ne : x≠v := fun e => off (e.symm ▸ sg.symm y yb v hv)
  have le := common_le_one sg u xb (sg.bound y yb v hv) ne
  simp only [decide_eq_true_eq]
  split <;> omega

theorem arc_info (hz : z ∈ ends G x y) :
    z ∈ G y ∧ mid G x z ∈ G x ∧ mid G x z ∈ G z := by
  obtain ⟨zy,h⟩ := List.mem_filter.mp hz
  have pos := of_decide_eq_true h
  let M := (G x).filter (fun v => decide (v ∈ G z))
  have w : mid G x z ∈ M := by
    change M.headD 0 ∈ M
    change 0 < M.length at pos
    cases e : M with
    | nil => rw [e] at pos; exact False.elim (Nat.ne_of_gt pos rfl)
    | cons v T => simp
  exact ⟨zy,(List.mem_filter.mp w).1, of_decide_eq_true (List.mem_filter.mp w).2⟩

theorem internal_bound (sg : Simple N G) (u : UniqueCommon N G)
    (xb : x<N) (yb : y<N) (off : y ∉ G x)
    {Z : List Nat} (nd : Z.Nodup) (sel : Z ⊆ ends G x y)
    (sh : Simple N H) (keep : ∀ z ∈ Z, mid G x z ∈ H z) :
    Z.length ≤ walks3 H x y + (Pres.Minus G H x).length + (Pres.Minus G H y).length := by
  let J := Pres.Minus G H
  have inj : ∀ i ∈ Z, ∀ j ∈ Z, mid G x i = mid G x j → i=j := by
    intro i hi j hj eq
    obtain ⟨iy,ax,ai⟩ := arc_info (sel hi)
    obtain ⟨jy,_,bj⟩ := arc_info (sel hj)
    have ab := sg.bound x xb _ ax
    exact u y yb _ ab (fun e => off (e.symm ▸ ax)) i iy
      (sg.symm i (sg.bound y yb i iy) _ ai) j jy
      (sg.symm j (sg.bound y yb j jy) _ (eq.symm ▸ bj))
  let A := Z.filter (fun z => decide (z ∈ H y))
  let B := Z.filter (fun z => decide (mid G x z ∈ J x))
  let C := Z.filter (fun z => decide (z ∈ J y))
  have a : S A (hits H (H x)) ≤ walks3 H x y := by
    have sa : A ⊆ H y := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
    rw [S_sub (List.filter_sublist.nodup nd) (sh.nodup y yb) sa]
    exact S_le fun _ _ => by split <;> omega
  have b : B.length ≤ (J x).length := by
    have n : B.Nodup := List.filter_sublist.nodup nd
    have bsub : B ⊆ Z := List.filter_sublist.subset
    have nm : (B.map (mid G x)).Nodup := map_nd n (fun i h j h' => inj i (bsub h) j (bsub h'))
    rw [← List.length_map (f:=mid G x)]
    apply nm.length_le_of_subset
    intro i hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    exact of_decide_eq_true (List.mem_filter.mp hv).2
  have e : C.length ≤ (J y).length :=
    (List.filter_sublist.nodup nd : C.Nodup).length_le_of_subset
      (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have w : S Z (fun _ => 1) ≤ S Z (fun z =>
      (if z ∈ H y then hits H (H x) z else 0) +
      (if mid G x z ∈ J x then 1 else 0) + (if z ∈ J y then 1 else 0)) := by
    refine S_le fun z hz => ?_
    obtain ⟨zy,ix,_⟩ := arc_info (sel hz)
    by_cases hy : z ∈ H y
    · rw [if_pos hy]
      by_cases hx : mid G x z ∈ H x
      · have ep := hit_pos.mpr (show ∃ i, i ∈ H x ∧ i ∈ H z from ⟨_,hx,keep _ hz⟩)
        omega
      · rw [if_pos (show mid G x z ∈ J x from Pres.minus_mem.mpr ⟨ix,hx⟩)]
        omega
    · rw [if_pos (show z ∈ J y from Pres.minus_mem.mpr ⟨zy,hy⟩)]
      omega
  unfold A at a
  rw [S_filter] at a
  simp only [decide_eq_true_eq] at a
  rw [S_const,Nat.mul_one,S_add,S_add,S_mem] at w
  have eb := S_filter Z (fun z => decide (mid G x z ∈ J x)) (fun _ => 1)
  rw [S_const,Nat.mul_one] at eb
  simp only [decide_eq_true_eq] at eb
  unfold B at b
  unfold C at e
  change Z.length ≤ walks3 H x y + (J x).length + (J y).length
  omega
end E552.Reserve
