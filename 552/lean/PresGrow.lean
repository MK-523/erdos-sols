import PresBase

/-! Growth along edges unused by a spanning subgraph. -/

namespace E552.Pres
open E552.Defect E552.Reg

variable {N x y : Nat} {G R : Rows} {f : Nat → Nat}

private def unused (G R : Rows) (x : Nat) :=
  (G x).filter fun y => decide (y ∉ R x)

private theorem unused_mem : y ∈ unused G R x ↔ Free G R x y := by
  simp [unused,Free]

private theorem unused_simple (g : Simple N G) (r : Simple N R) :
    Simple N (unused G R) where
  nodup := fun x hx => List.filter_sublist.nodup (g.nodup x hx)
  bound := fun x hx y hy => g.bound x hx y (unused_mem.mp hy).1
  loopless := fun x hx h => g.loopless x hx (unused_mem.mp h).1
  symm := by
    intro x hx y hy
    obtain ⟨e,ne⟩ := unused_mem.mp hy
    exact unused_mem.mpr ⟨g.symm x hx y e,fun f => ne (r.symm y (g.bound x hx y e) x f)⟩

private theorem unused_len (g : Simple N G) (r : Sub N G R f) (hx : x < N) :
    (unused G R x).length + (R x).length = (G x).length := by
  have nd : (unused G R x ++ R x).Nodup := by
    refine List.nodup_append.mpr ⟨List.filter_sublist.nodup (g.nodup x hx),r.1.nodup x hx,?_⟩
    intro a ha b hb e
    exact (unused_mem.mp ha).2 (e.symm ▸ hb)
  have perm : (unused G R x ++ R x).Perm (G x) := by
    apply (List.perm_ext_iff_of_nodup nd (g.nodup x hx)).mpr
    intro a
    rw [List.mem_append,unused_mem]
    constructor
    · exact fun h => h.elim And.left (fun h' => r.2.1 x hx h')
    · intro h
      by_cases h' : a ∈ R x
      · exact Or.inr h'
      · exact Or.inl ⟨h,h'⟩
  exact List.length_append.symm.trans perm.length_eq

private theorem count_members (L : List Nat) (A : List Nat) (nd : L.Nodup) :
    S L (fun y => if y ∈ A then 1 else 0) ≤ A.length := by
  rw [S_mem]
  exact (List.filter_sublist.nodup nd).length_le_of_subset
    (fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2)

private theorem outside_len (L F : List Nat) (nd : L.Nodup) :
    L.length ≤ (L.filter fun x => decide (x ∉ F)).length + F.length := by
  have e : S L (fun x => (if x ∈ F then 1 else 0) + (if x ∉ F then 1 else 0)) =
      S L (fun _ => 1) := S_eq fun x _ => by by_cases h : x ∈ F <;> simp [h]
  have a := count_members L F nd
  have b := S_filter L (fun x => decide (x ∉ F)) (fun _ => 1)
  simp only [S_const,Nat.mul_one,decide_eq_true_eq] at b
  rw [S_add,S_const,Nat.mul_one] at e
  omega

/-- Every tight vertex has an unused edge, and the unused graph has
maximum degree at most C. Excluding F costs at most C times its size. -/
theorem grow {n C : Nat} {A : List Nat}
    (s : Simple n G) (r : Sub n G R f) (lo : ∀ x, x < n → f x+1 ≤ (G x).length)
    (hi : ∀ x, x < n → (G x).length ≤ f x+C) (nd : A.Nodup) (bd : Valid n A)
    (tightA : ∀ a ∈ A, (R a).length = f a) (F : List Nat) :
    ∃ B : List Nat, B.Nodup ∧ Valid n B ∧ A.length ≤ C*(B.length+F.length) ∧
      ∀ b ∈ B, b ∉ F ∧ ∃ a ∈ A, Free G R a b := by
  let H := unused G R
  have h : Simple n H := unused_simple s r.1
  let D := (V n).filter fun b => decide (0 < hits H A b)
  let B := D.filter fun b => decide (b ∉ F)
  have dn : D.Nodup := List.filter_sublist.nodup List.nodup_range
  have bn : B.Nodup := List.filter_sublist.nodup dn
  have md (b) : b ∈ D ↔ b < n ∧ 0 < hits H A b := by simp [D,V]
  have mb (b) : b ∈ B ↔ b ∈ D ∧ b ∉ F := by simp [B]
  have bv : Valid n B := fun b hb => ((md b).mp ((mb b).mp hb).1).1
  refine ⟨B,bn,bv,?_,?_⟩
  · have lower : S A (fun _ => 1) ≤ S A (hits H (V n)) := by
      refine S_le fun a ha => ?_
      have av := bd a ha
      rw [hits_all h av]
      have e : (H a).length + (R a).length = (G a).length := unused_len s r av
      rw [tightA a ha] at e
      have := lo a av
      omega
    rw [S_const,Nat.mul_one,hits_swap h bd (validV n)] at lower
    have upper : S (V n) (hits H A) ≤ S (V n) (fun b => C * (if b ∈ D then 1 else 0)) := by
      refine S_le fun b hb => ?_
      have bv := List.mem_range.mp hb
      by_cases big : 0 < hits H A b
      · rw [if_pos ((md b).mpr ⟨bv,big⟩),Nat.mul_one,hits_row h bv nd bd]
        have e : (H b).length + (R b).length = (G b).length := unused_len s r bv
        have := hi b bv
        have := r.2.2 b bv
        have le' : S (H b) (fun y => if y ∈ A then 1 else 0) ≤ (H b).length := by
          rw [S_mem]
          exact List.filter_sublist.length_le
        omega
      · omega
    rw [S_mul] at upper
    have len : D.length ≤ B.length + F.length := outside_len D F dn
    exact Nat.le_trans lower (Nat.le_trans upper (Nat.mul_le_mul_left C
      (Nat.le_trans (count_members _ _ List.nodup_range) len)))
  · intro b hb
    obtain ⟨db,bf⟩ := (mb b).mp hb
    obtain ⟨a,ha,ab⟩ := hit_pos.mp ((md b).mp db).2
    exact ⟨bf,a,ha,unused_mem.mp (h.symm b (bv b hb) a ab)⟩

/-- The first shift can be made at q distinct endpoints. Uniqueness of
common neighbors guarantees that the chosen endpoints do not collide. -/
theorem launch {n q : Nat} (s : Simple n G) (u : UniqueCommon n G) (r : Sub n G R f)
    (lo : ∀ x, x < n → f x+1 ≤ (G x).length) (hx : x < n)
    (ta : ∀ a ∈ R x, (R a).length = f a) (F : List Nat)
    (size : F.length+(q+F.length) ≤ f x) :
    ∃ B : List Nat, B.Nodup ∧ Valid n B ∧ B.length=q ∧
      ∀ b ∈ B, b ∉ F ∧ ∃ a ∈ R x, a ∉ F ∧ Free G R a b := by
  classical
  let A := (R x).filter fun a => decide (a ∉ F)
  have ma (a) : a ∈ A ↔ a ∈ R x ∧ a ∉ F := by simp [A]
  have an : A.Nodup := List.filter_sublist.nodup (r.1.nodup x hx)
  have va (a) (ha : a ∈ A) : a<n := r.1.bound x hx a ((ma a).mp ha).1
  have ch (a : Nat) : ∃ b : Nat, a ∈ A → Free G R a b := by
    by_cases e : a ∈ A
    · apply Classical.byContradiction
      intro no
      have sub : G a ⊆ R a := by
        intro j hj
        exact Classical.byContradiction fun ne => no ⟨j, fun _ => ⟨hj,ne⟩⟩
      have h := (s.nodup a (va a e)).length_le_of_subset sub
      rw [ta a ((ma a).mp e).1] at h
      exact Nat.not_le_of_gt (lo a (va a e)) h
    exact ⟨0,fun h => False.elim (e h)⟩
  let step := fun a => Classical.choose (ch a)
  have ok (a) : a ∈ A → Free G R a (step a) := Classical.choose_spec (ch a)
  have good (a) (h : a ∈ A) : step a < n := s.bound a (va a h) _ (ok _ h).1
  have nd : (A.map step).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ an
    intro a b ha hb ne e
    have xa := ((ma _).mp ha).1
    have xb := ((ma _).mp hb).1
    have xf : x ≠ step a := fun eq => (ok a ha).2 (eq ▸ r.1.symm x hx a xa)
    have fa : a ∈ G (step a) := s.symm _ (va _ ha) _ (ok _ ha).1
    have fb : b ∈ G (step a) := e.symm ▸ s.symm _ (va _ hb) _ (ok _ hb).1
    exact ne (u x hx _ (good a ha) xf a (r.2.1 _ hx xa) fa b (r.2.1 _ hx xb) fb)
  have skip (L : List Nat) (h : L.Nodup) :
      L.length ≤ (L.filter fun b => decide (b ∉ F)).length + F.length := by
    have sub : L ⊆ (L.filter fun b => decide (b ∉ F)) ++ F := by
      intro b hb
      by_cases eb : b ∈ F <;> simp [eb,hb]
    simpa only [List.length_append] using h.length_le_of_subset sub
  let D := (A.map step).filter fun b => decide (b ∉ F)
  have big : q ≤ D.length := by
    have p : (R x).length ≤ A.length + F.length := skip _ (r.1.nodup x hx)
    have h : (A.map step).length ≤ D.length + F.length := skip _ nd
    rw [List.length_map] at h
    have := r.2.2 x hx
    omega
  have md (b) : b ∈ D → (∃ a ∈ A, step a = b) ∧ b ∉ F := by simp [D]
  refine ⟨D.take q,(List.take_sublist _ _).nodup (List.filter_sublist.nodup nd),
    ?_,by simp [Nat.min_eq_left big],?_⟩
  · intro b hb
    obtain ⟨⟨a,h,rfl⟩,_⟩ := md b (List.mem_of_mem_take hb)
    exact good _ h
  · intro b hb
    obtain ⟨⟨a,h,rfl⟩,nf⟩ := md b (List.mem_of_mem_take hb)
    exact ⟨nf,a,((ma _).mp h).1,((ma _).mp h).2,ok _ h⟩

#print axioms E552.Pres.grow
#print axioms E552.Pres.launch
end E552.Pres
