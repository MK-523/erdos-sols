import Defect

/-!
A finite-list version of Hall's theorem. To match a new left vertex we grow
a set of possible unmatched vertices. Hall's inequality always supplies a
fresh right vertex until the assignment can be completed.
-/
namespace E552.Batch
open E552.Defect

section Hall
variable {α β : Type} [DecidableEq α]
variable {L : List α} {E : α → β → Prop}

def Hall (L : List α) (E : α → β → Prop) :=
  ∀ A : List α, A.Nodup → A ⊆ L → ∀ B : List β,
    (∀ x ∈ A, ∀ y, E x y → y ∈ B) → A.length ≤ B.length

def Matching (L : List α) (E : α → β → Prop) (f : α → β) :=
  (∀ x ∈ L, E x (f x)) ∧ ∀ x ∈ L, ∀ y ∈ L, f x = f y → x=y

private def Hole (L : List α) (E : α → β → Prop) (x : α) (f : α → β) :=
  (∀ y ∈ L, y ≠ x → E y (f y)) ∧
  ∀ y ∈ L, y ≠ x → ∀ z ∈ L, z ≠ x → f y = f z → y=z

private def OpenSet (L : List α) (E : α → β → Prop) (A : List α) (B : List β)
    (f : α → β) :=
  ∀ x ∈ A, ∃ h, Hole L E x h ∧
    (∀ z ∈ A, z ≠ x → h z ∈ B) ∧ (∀ z ∈ L, z ∉ A → h z = f z)

private def put (h : α → β) (x : α) (b : β) (y : α) :=
  if y=x then b else h y

private theorem shift {x : α} {b : β} {h : α → β}
    (e : E x b) (old : Hole L E x h) (y : α)
    (vac : ∀ z ∈ L, z ≠ x → h z = b → z=y) :
    Hole L E y (put h x b) := by
  constructor
  · intro z hz _
    by_cases q : z=x
    · subst z; simpa [put] using e
    · rw [put,if_neg q]; exact old.1 _ hz q
  · intro z hz zy w hw wy eq
    by_cases zx : z=x
    · by_cases wx : w=x
      · exact zx.trans wx.symm
      · rw [put,if_pos zx,put,if_neg wx] at eq
        exact False.elim (wy (vac w hw wx eq.symm))
    · by_cases wx : w=x
      · rw [put,if_neg zx,put,if_pos wx] at eq
        exact False.elim (zy (vac z hz zx eq))
      · rw [put,if_neg zx,put,if_neg wx] at eq
        exact old.2 _ hz zx _ hw wx eq

private theorem finish {x : α} {b : β} {h : α → β}
    (e : E x b) (old : Hole L E x h)
    (vac : ∀ z ∈ L, z ≠ x → h z ≠ b) :
    Matching L E (put h x b) := by
  constructor
  · intro z hz
    by_cases q : z=x
    · subst z; simpa [put] using e
    · rw [put,if_neg q]; exact old.1 _ hz q
  · intro z hz w hw eq
    by_cases zx : z=x
    · by_cases wx : w=x
      · exact zx.trans wx.symm
      · rw [put,if_pos zx,put,if_neg wx] at eq
        exact False.elim (vac w hw wx eq.symm)
    · by_cases wx : w=x
      · rw [put,if_neg zx,put,if_pos wx] at eq
        exact False.elim (vac z hz zx eq)
      · rw [put,if_neg zx,put,if_neg wx] at eq
        exact old.2 _ hz zx _ hw wx eq

private theorem augment (hall : Hall L E) (f : α → β) (n : Nat)
    (A : List α) (B : List β) (nd : A.Nodup) (sub : A ⊆ L) (short : B.length < A.length)
    (live : OpenSet L E A B f) (rem : L.length ≤ A.length+n) :
    ∃ h, Matching L E h := by
  classical
  induction n using Nat.strongRecOn generalizing A B with
  | ind n ih =>
    have fresh : ∃ x ∈ A, ∃ b, E x b ∧ b ∉ B := by
      apply Classical.byContradiction
      intro no
      exact Nat.not_le_of_gt short (hall A nd sub B fun x hx b e =>
        Classical.byContradiction fun t => no ⟨x,hx,b,e,t⟩)
    obtain ⟨x,hx,b,e,out⟩ := fresh
    obtain ⟨h,old,inside,away⟩ := live x hx
    by_cases busy : ∃ y ∈ L, y ≠ x ∧ h y = b
    · obtain ⟨y,yl,yx,hit⟩ := busy
      have yn : y ∉ A := fun ya => out (hit ▸ inside y ya yx)
      have nd' := List.nodup_cons.mpr ⟨yn,nd⟩
      have sub' : y::A ⊆ L := fun _ hz => (List.mem_cons.mp hz).elim (fun eq => eq.symm ▸ yl) (@sub _)
      have len := nd'.length_le_of_subset sub'
      rw [List.length_cons] at len
      have pos : 0<n := by omega
      have live' : OpenSet L E (y::A) (b::B) f := by
        intro z hz
        rcases List.mem_cons.mp hz with zy|za
        · subst z
          have next := shift e old y (fun w hw wx wb => old.2 w hw wx y yl yx (wb.trans hit.symm))
          refine ⟨_,next,?_,?_⟩
          · intro w hw wy
            by_cases wx : w=x
            · rw [put,if_pos wx]; simp
            have wa := (List.mem_cons.mp hw).resolve_left wy
            rw [put,if_neg wx]
            exact List.mem_cons_of_mem _ (inside w wa wx)
          · intro w hw wn
            have wa : w ∉ A := fun a => wn (List.mem_cons_of_mem _ a)
            have wx : w ≠ x := fun eq => wa (eq.symm ▸ hx)
            rw [put,if_neg wx]
            exact away w hw wa
        · obtain ⟨g,prev,inner,outer⟩ := live z za
          refine ⟨g,prev,?_,?_⟩
          · intro w hw wz
            rcases List.mem_cons.mp hw with wy|wa
            · rw [wy,outer y yl yn,← away y yl yn,hit]; simp
            · exact List.mem_cons_of_mem _ (inner w wa wz)
          · intro w hw wn
            exact outer w hw (fun wa => wn (List.mem_cons_of_mem _ wa))
      exact ih (n-1) (by omega) _ _ nd' sub'
        (by simp only [List.length_cons]; omega) live' (by rw [List.length_cons]; omega)
    · exact ⟨_,finish e old fun y hy yx eq => busy ⟨y,hy,yx,eq⟩⟩

theorem hall_match [Inhabited β] (nd : L.Nodup) (hall : Hall L E) : ∃ f, Matching L E f := by
  induction L with
  | nil => exact ⟨fun _ => default,by simp [Matching]⟩
  | cons x L ih =>
    rw [List.nodup_cons] at nd
    obtain ⟨f,hf⟩ := ih nd.2 (fun A na sub => hall A na
      (fun _ h => List.mem_cons_of_mem _ (sub h)))
    have start : OpenSet (x::L) E [x] [] f := by
      intro y hy
      obtain rfl := List.mem_singleton.mp hy
      refine ⟨f,⟨?_,?_⟩,?_,fun _ _ _ => rfl⟩
      · exact fun z hz ne => hf.1 z ((List.mem_cons.mp hz).resolve_left ne)
      · exact fun z hz ne w hw we => hf.2 z ((List.mem_cons.mp hz).resolve_left ne)
          w ((List.mem_cons.mp hw).resolve_left we)
      · simp
    exact augment hall f L.length [x] [] (by simp) (by simp) (by simp) start (by simp [Nat.add_comm])

end Hall

variable {N g : Nat} {G R : Rows}

private theorem incoming (s : Simple N G) (deg : ∀ x, x<N → (G x).length=g)
    {A : List Nat} (nd : A.Nodup) (ba : Valid N A) (y : Nat) :
    S A (fun x => if y ∈ G x then 1 else 0) ≤ g := by
  by_cases hy : y<N
  · calc
      _ = hits G A y := by
        rw [hits_eq]
        exact S_eq fun x hx => by
          simp only [show y ∈ G x ↔ x ∈ G y from ⟨s.symm x (ba x hx) y,s.symm y hy x⟩]
      _ ≤ (G y).length :=
        (List.filter_sublist.nodup nd).length_le_of_subset
          (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
      _ = g := deg y hy
  · calc
      _ = S A (fun _ => 0) := S_eq fun x hx => if_neg (fun h => hy (s.bound x (ba x hx) y h))
      _ ≤ g := by rw [S_const,Nat.mul_zero]; exact Nat.zero_le _

private theorem cover (s : Simple N G) (deg : ∀ x, x<N → (G x).length=g)
    (sub : ∀ x, x<N → R x ⊆ G x) (nd : ∀ x, x<N → (R x).Nodup)
    {A : List Nat} (na : A.Nodup) (ba : Valid N A)
    (B : List Nat) (cov : ∀ x ∈ A, R x ⊆ B) :
    S A (fun x => (R x).length) ≤ B.length*g := by
  calc
    _ ≤ S A (hits G B) := by
      refine S_le fun x hx => (nd x (ba x hx)).length_le_of_subset ?_
      intro y hy
      exact List.mem_filter.mpr ⟨cov x hx hy,decide_eq_true (sub x (ba x hx) hy)⟩
    _ = S A (fun x => S B (fun y => if y ∈ G x then 1 else 0)) :=
      S_eq fun _ _ => hits_eq _ _ _
    _ = S B (fun y => S A (fun x => if y ∈ G x then 1 else 0)) :=
      S_swap _ _ (fun x y => if y ∈ G x then 1 else 0)
    _ ≤ S B (fun _ => g) := S_le fun y _ => incoming s deg na ba y
    _ = _ := S_const _ _

private theorem nd_map {α β : Type} {L : List α} {f : α → β}
    (nd : L.Nodup) (inj : ∀ i ∈ L, ∀ j ∈ L, f i = f j → i=j) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨b,hb,e⟩ := List.mem_map.mp h
      have ba := inj b (by simp [hb]) a (by simp) e
      exact nd.1 (ba ▸ hb)
    · exact ih nd.2 fun i hi j hj => inj i (List.mem_cons_of_mem _ hi) j
        (List.mem_cons_of_mem _ hj)

private def side (B : List (Nat × Bool)) (c : Bool) :=
  (B.filter (fun p => decide (p.2=c))).map Prod.fst

private theorem partition (B : List (Nat × Bool)) :
    (side B true).length + (side B false).length = B.length := by
  induction B with
  | nil => rfl
  | cons z B ih =>
    unfold side at ih ⊢
    cases e : z.2 <;> simp [e] at ih ⊢ <;> omega

/-- Each vertex chooses one admissible neighbor and no neighbor receives
more than two choices. Admissibility may depend on the direction. -/
theorem assign (s : Simple N G) (deg : ∀ x, x<N → (G x).length=g)
    (gp : 0<g) (sub : ∀ x, x<N → R x ⊆ G x) (nd : ∀ x, x<N → (R x).Nodup)
    (lo : ∀ x, x<N → (G x).length ≤ 2*(R x).length) :
    ∃ f : Nat → Nat, (∀ x, x<N → f x ∈ R x) ∧
      ∀ v, ((List.range N).filter (fun x => decide (f x=v))).length ≤ 2 := by
  let E := fun (x : Nat) (p : Nat × Bool) => p.1 ∈ R x
  have hall : Hall (V N) E := by
    intro A na sa B cov
    have ba : Valid N A := fun _ h => List.mem_range.mp (sa h)
    have e (b : Bool) : S A (fun x => (R x).length) ≤ (side B b).length*g := by
      refine cover s deg sub nd na ba _ ?_
      intro x hx y hy
      exact List.mem_map.mpr ⟨(y,b),List.mem_filter.mpr
        ⟨cov x hx (y,b) hy,by simp⟩,rfl⟩
    have l : S A (fun _ => g) ≤ S A (fun x => 2*(R x).length) :=
      S_le fun x hx => Nat.le_trans (Nat.le_of_eq (deg x (ba x hx)).symm) (lo x (ba x hx))
    rw [S_const,S_mul,Nat.two_mul] at l
    apply Nat.le_of_mul_le_mul_right _ gp
    have h := Nat.add_le_add (e true) (e false)
    rw [← Nat.add_mul,partition] at h
    exact Nat.le_trans l h
  obtain ⟨f,hf,inj⟩ := hall_match List.nodup_range hall
  refine ⟨fun x => (f x).1,fun x hx => hf x (List.mem_range.mpr hx),fun v => ?_⟩
  let L := (V N).filter (fun x => decide ((f x).1=v))
  have nf : (L.map f).Nodup := nd_map (List.filter_sublist.nodup List.nodup_range)
    (fun x hx y hy => inj x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1)
  have contained : L.map f ⊆ [(v,false),(v,true)] := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    have h : (f x).1=v := of_decide_eq_true (List.mem_filter.mp hx).2
    rw [← h]
    cases e : f x with
    | mk u b => cases b <;> simp
  have ub := nf.length_le_of_subset contained
  rw [List.length_map] at ub
  exact ub

end E552.Batch
