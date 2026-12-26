import PBase

namespace Square.Fault

variable {α β : Type} {k f : Nat} {I : α → β → Prop}

noncomputable def part (l : List α) (p : α → Prop) : List α := by
  classical
  exact l.filter (fun x => decide (p x))

@[simp] theorem memPart {a : α} {l : List α} {p : α → Prop} :
    a ∈ part l p ↔ a ∈ l ∧ p a := by
  classical
  simp [part]

theorem ndPart {l : List α} (nd : l.Nodup) (p : α → Prop) :
    (part l p).Nodup := List.filter_sublist.nodup nd

theorem splitLen (l : List α) (p : α → Prop) :
    (part l p).length + (part l (fun x => ¬p x)).length = l.length := by
  classical
  have h := (List.filter_append_perm (l := l) (fun x => decide (p x))).length_eq
  simpa [part,List.length_append] using h

/-- Each omitted line has at least three exceptional points. -/
def Crowded (I : α → β → Prop) (X : List α) (D : List β) :=
  ∀ l ∈ D, ∀ a b, ∃ z ∈ X, I z l ∧ z ≠ a ∧ z ≠ b

theorem pencil (p : Plane k I) {X : List α} {D : List β}
    (many : Crowded I X D) (nd : D.Nodup) {b : α} (hb : b ∈ X) :
    2*(part D (I b)).length + 1 ≤ X.length := by
  let T := part D (I b)
  have ex : ∀ l, ∃ a c, l ∈ T →
      a ∈ X ∧ c ∈ X ∧ I a l ∧ I c l ∧ a ≠ b ∧ c ≠ b ∧ a ≠ c := by
    intro l
    by_cases h : l ∈ T
    · have hl := (memPart.mp h).1
      obtain ⟨a,ha,ia,na,_⟩ := many l hl b b
      obtain ⟨c,hc,ic,nc,e⟩ := many l hl b a
      exact ⟨a,c,fun _ => ⟨ha,hc,ia,ic,na,nc,e.symm⟩⟩
    · exact ⟨b,b,fun e => False.elim (h e)⟩
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice ex
  obtain ⟨c,hc⟩ := Classical.axiomOfChoice ha
  let F := fun l => [a l,c l]
  have info : ∀ l ∈ T, ∀ x ∈ F l, x ∈ X ∧ I x l ∧ x ≠ b := by
    intro l hl x hx
    obtain ⟨u,v,w,y,z,t,_⟩ := hc l hl
    rcases List.mem_cons.mp hx with rfl | h
    · exact ⟨u,w,z⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨v,y,t⟩
  have nt : T.Nodup := ndPart nd _
  have no : (T.flatMap F).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro l hl
      have ne := (hc l hl).2.2.2.2.2.2
      simp [F, ne]
    · apply nt.imp_of_mem
      rintro l m hl hm ne x hx _ hy rfl
      obtain ⟨_,xl,xb⟩ := info l hl x hx
      exact ne (p.rect xb xl (info m hm x hy).2.1 (memPart.mp hl).2 (memPart.mp hm).2)
  have ok : ∀ x ∈ T.flatMap F, x ∈ X ∧ x ≠ b := by
    intro x hx
    obtain ⟨l,hl,h⟩ := List.mem_flatMap.mp hx
    exact ⟨(info _ hl _ h).1,(info _ hl _ h).2.2⟩
  have all : (b :: T.flatMap F).Nodup := List.nodup_cons.mpr ⟨fun h => (ok b h).2 rfl,no⟩
  have sub : b :: T.flatMap F ⊆ X := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact hb
    · exact (ok _ h).1
  have le := all.length_le_of_subset sub
  have len : (T.flatMap F).length = 2*T.length := by
    rw [List.length_flatMap]
    change (T.map (Function.const β 2)).sum = _
    rw [List.map_const,List.sum_replicate_nat,Nat.mul_comm]
  rw [List.length_cons,len] at le
  exact le

/-- Project all but the center onto a clean line. Lines off the center
must cover the other k points of this line. -/
theorem project (p : Plane k I) {b : α} {m : β} {Y : List β}
    (on : I b m) (outside : m ∉ Y)
    (cover : ∀ z, I z m → z ≠ b → ∃ l ∈ Y, I z l) :
    (part Y (I b)).length + k ≤ Y.length := by
  let T := part Y (fun l => ¬ I b l)
  have ex : ∀ l, ∃ z, l ∈ T → I z m ∧ I z l := by
    intro l
    by_cases h : m = l
    · exact ⟨b,fun _ => ⟨on,h ▸ on⟩⟩
    · obtain ⟨z,hz⟩ := p.meet m l h
      exact ⟨z,fun _ => hz⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice ex
  obtain ⟨zs,nd,len,mem⟩ := p.cols m
  have sub : zs ⊆ b :: T.map g := by
    intro z hz
    have zm := (mem z).mp hz
    apply List.mem_cons.mpr
    by_cases e : z = b
    · exact .inl e
    obtain ⟨l,hl,zl⟩ := cover z zm e
    have ne : m ≠ l := fun eq => outside (eq.symm ▸ hl)
    have ht : l ∈ T := memPart.mpr ⟨hl,fun bl => ne (p.rect e zm zl on bl)⟩
    exact .inr (List.mem_map.mpr ⟨l,ht,
      p.dual.rect ne (hg l ht).1 zm (hg l ht).2 zl⟩)
  have le := nd.length_le_of_subset sub
  rw [List.length_cons,List.length_map] at le
  have h : (part Y (I b)).length + T.length = Y.length := splitLen _ _
  omega

/-- X and Y are the omitted labels augmented with the faulty labels.
If there are few faults then no point in X lies on more than f+1 lines of Y. -/
theorem cap (p : Plane k I) {X : List α} {D C : List β}
    (many : Crowded I X D) (nd : D.Nodup) (dl : D.length = k+1)
    (xl : X.length ≤ k+1+f) (cl : C.length ≤ f)
    (cover : ∀ x, ∃ l ∈ D++C, I x l)
    (small : 3*f < k+2) {b : α} (hb : b ∈ X) :
    (part (D++C) (I b)).length ≤ f+1 := by
  have crowded := pencil p many nd hb
  obtain ⟨ms,nm,len,mem⟩ := p.rows b
  let T := part D (I b) ++ C
  have free : ∃ m ∈ ms, m ∉ T := by
    apply Classical.byContradiction
    intro no
    have sub : ms ⊆ T := fun {m} hm =>
      Classical.byContradiction fun h => no ⟨m,hm,h⟩
    have le := nm.length_le_of_subset sub
    simp only [T,List.length_append] at le
    omega
  obtain ⟨m,hm,off⟩ := free
  have bm := (mem m).mp hm
  have out : m ∉ D++C := by
    intro h
    apply off
    apply List.mem_append.mpr
    exact (List.mem_append.mp h).imp_left fun h => memPart.mpr ⟨h,bm⟩
  have h := project p bm out (fun z _ _ => cover z)
  rw [List.length_append] at h
  omega

theorem squareBound (p : Plane k I) {B : List α} {Y : List β}
    (nb : B.Nodup) (lb : B.length = k+1)
    (join : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ∀ l, I a l → I b l → l ∈ Y)
    (rp : ∀ b ∈ B, (part Y (I b)).length ≤ f+1)
    (rl : ∀ l ∈ Y, (part B (fun x => I x l)).length ≤ f+1) :
    k ≤ f*(f+1) := by
  classical
  obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos (by omega : 0 < B.length)
  let T := part Y (I a)
  let F := fun l => (part B (fun x => I x l)).erase a
  have len : ∀ L : List β, L ⊆ T → (L.flatMap F).length ≤ f*L.length := by
    intro L
    induction L with
    | nil => simp
    | cons l L ih =>
      intro sub
      have hl := memPart.mp (sub List.mem_cons_self)
      have mem : a ∈ part B (fun x => I x l) := memPart.mpr ⟨ha,hl.2⟩
      have one : (F l).length ≤ f := by
        dsimp [F]
        rw [List.length_erase_of_mem mem]
        have := rl l hl.1
        omega
      have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      omega
  have sub : B.erase a ⊆ T.flatMap F := by
    intro b hb
    obtain ⟨ne,mem⟩ := nb.mem_erase_iff.mp hb
    obtain ⟨l,bl,al⟩ := p.join b a ne
    exact List.mem_flatMap.mpr ⟨l,memPart.mpr ⟨join b mem a ha ne l bl al,al⟩,
      (List.mem_erase_of_ne ne).mpr (memPart.mpr ⟨mem,bl⟩)⟩
  have le := (nb.erase a).length_le_of_subset sub
  rw [List.length_erase_of_mem ha,lb,Nat.add_sub_cancel] at le
  exact Nat.le_trans le (Nat.le_trans (len T (fun _ h => h)) (Nat.mul_le_mul_left f (rp a ha)))

end Square.Fault
