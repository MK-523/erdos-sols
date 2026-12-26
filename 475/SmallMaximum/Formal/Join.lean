import Std

namespace S475
open List

abbrev Word := List Int

def Pick (v U : Word) : Prop := ∃ rest, (v ++ rest).Perm U

def Free (U : Word) : Prop :=
  ∀ v, Pick v U → v.sum = 0 → v = []

def Inactive (U T : Word) : Prop :=
  ∀ v, Pick v U → v.sum = 0 → ∀ x ∈ v, x ∉ T

def Inside (v U : Word) : Prop := ∃ p q, U = p ++ v ++ q

variable {a b c d x y z p q v U T : Word}

theorem pickInside (h : Inside v a) (g : a.Perm U) : Pick v U := by
  obtain ⟨p,q,rfl⟩ := h
  refine ⟨p ++ q, ?_⟩
  rw [← append_assoc]
  exact (perm_append_comm.append_right q).trans g

theorem splitInside (h : Inside v (a ++ b)) :
    Inside v a ∨ Inside v b ∨
      ∃ p q x y : Word, v = x ++ y ∧ x ≠ [] ∧ y ≠ [] ∧
        a = p ++ x ∧ b = y ++ q := by
  obtain ⟨p,q,g⟩ := h
  rcases append_eq_append_iff.mp g with ⟨t, ht, hb⟩ | ⟨t, ht, _⟩
  · rcases append_eq_append_iff.mp ht with ⟨u,hu,hu'⟩ | ⟨u,hu,hu'⟩
    · -- a ends after p. The interval can straddle the cut.
      by_cases e : u = []
      · right; left
        subst u
        simp only [append_nil, nil_append] at hu hu'
        exact ⟨[],q, by rw [hu', nil_append, hb]⟩
      by_cases f : t = []
      · left
        subst t
        rw [append_nil] at ht
        exact ⟨p,[], by rw [append_nil, ht]⟩
      exact Or.inr (Or.inr ⟨p,q,u,t,hu',e,f,hu,hb⟩)
    · right; left
      exact ⟨u,q, by rw [hb,hu']⟩
  · exact Or.inl ⟨p,t,ht⟩

theorem commonEnd (ha : a ≠ []) (hb : b ≠ []) (g : p ++ a = q ++ b) :
    ∃ x : Int, x ∈ a ∧ x ∈ b := by
  rcases append_eq_append_iff.mp g with ⟨_,_,h⟩ | ⟨_,_,h⟩
  · exact ⟨_, by rw [h,mem_append]; exact Or.inr (getLast_mem hb), getLast_mem hb⟩
  · exact ⟨_, getLast_mem ha, by rw [h,mem_append]; exact Or.inr (getLast_mem ha)⟩

theorem localize (ht : T ≠ []) (g : Inside v (a ++ T ++ b))
    (no : ∀ x ∈ v, x ∉ T) : Inside v a ∨ Inside v b ∨ v = [] := by
  rcases splitInside g with h|h|⟨p,q,x,y,rfl,hx,_,e,_⟩
  · rcases splitInside h with h|h|⟨p,q,x,y,rfl,_,hy,_,e⟩
    · exact Or.inl h
    · right; right
      obtain ⟨r,s,hs⟩ := h
      by_cases hv : v = []
      · exact hv
      exact False.elim (no _ (getLast_mem hv) (by
        rw [hs,mem_append,mem_append]
        exact Or.inl (Or.inr (getLast_mem hv))))
    · have m := getLast_mem hy
      exact False.elim (no _ (mem_append.mpr (.inr m))
        (by rw [e]; exact mem_append.mpr (.inl m)))
  · exact Or.inr (Or.inl h)
  · obtain ⟨r,l,n⟩ := commonEnd ht hx e
    exact False.elim (no r (mem_append.mpr (.inl n)) l)

theorem scanPrefix {z w : Int} (h : w ∈ v.scanl (· + ·) z) :
    ∃ p q : Word, v = p ++ q ∧ w = z + p.sum := by
  induction v generalizing z with
  | nil =>
    simp at h
    exact ⟨[],[],rfl,by simp [h]⟩
  | cons x xs ih =>
    rw [scanl_cons,mem_cons] at h
    rcases h with h|h
    · exact ⟨[],x::xs,rfl,by simp [h]⟩
    obtain ⟨p,q,h,e⟩ := ih h
    exact ⟨x::p,q,by simp [h],by rw [e,sum_cons]; omega⟩

theorem scanSimple (z : Int) (h : ∀ v, Inside v U → v.sum = 0 → v = []) :
    (U.scanl (· + ·) z).Nodup := by
  induction U generalizing z with
  | nil => simp
  | cons x xs ih =>
    rw [scanl_cons,nodup_cons]
    constructor
    · intro hz
      obtain ⟨p,q,g,e⟩ := scanPrefix hz
      have := h (x::p) ⟨[],q,by simp [g]⟩ (by rw [sum_cons]; omega)
      contradiction
    · apply ih
      intro v hv
      obtain ⟨p,q,g⟩ := hv
      exact h v ⟨x::p,q,by simp [g]⟩

theorem joinedSimple {A B C : Word} (h : (a ++ b ++ c).Perm U)
    (pa : a.Perm A) (pb : b.Perm B) (pc : c.Perm C)
    (fa : Free A) (fc : Free C) (mid : B ≠ []) (inactive : Inactive U B) :
    ((a ++ b ++ c).scanl (· + ·) 0).Nodup := by
  apply scanSimple
  intro v hv sum
  have hb : b ≠ [] := by
    intro hnil
    rw [hnil] at pb
    exact mid (List.eq_nil_of_length_eq_zero (by simpa using pb.length_eq.symm))
  have avoid := inactive v (pickInside hv h) sum
  rcases localize hb hv (fun x hx hxb => avoid x hx (pb.mem_iff.mp hxb)) with l|r|e
  · exact fa v (pickInside l pa) sum
  · exact fc v (pickInside r pc) sum
  · exact e

theorem permSum {a b : Word} (e : a.Perm b) : a.sum = b.sum := by
  induction e with
  | nil => rfl
  | cons x _ h => simp [h]
  | swap => simp only [sum_cons]; omega
  | trans _ _ h g => exact h.trans g

theorem boundedJoin {z m s : Int}
    (l : ∀ x ∈ a.scanl (· + ·) z, -m ≤ x ∧ x ≤ m+s)
    (r : ∀ x ∈ b.scanl (· + ·) (z+a.sum), -m ≤ x ∧ x ≤ m+s) :
    ∀ x ∈ (a ++ b).scanl (· + ·) z, -m ≤ x ∧ x ≤ m+s := by
  have add : ∀ (w : Word) (i : Int), w.foldl (· + ·) i = i+w.sum := by
    intro w i
    induction w generalizing i with
    | nil => simp
    | cons h t ih =>
      rw [foldl_cons,ih,sum_cons,Int.add_assoc]
  intro x hx
  rw [scanl_append,add,mem_append] at hx
  exact hx.elim (l x) (fun hr => r x (mem_of_mem_tail hr))


end S475
