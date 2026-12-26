import Defect

namespace E552.Block
open E552.Defect

variable {N m u a b : Nat} {G R M : Rows}

private def ins (R : Rows) (a b x : Nat) : List Nat :=
  if x = a then b :: R x else if x = b then a :: R x else R x

private def edge (u a x y : Nat) : Prop :=
  (x = u ∧ y = a) ∨ (x = a ∧ y = u)

private theorem flip {x y : Nat} : edge u a x y → edge u a y x := by
  rintro (h|h)
  · exact .inr ⟨h.2,h.1⟩
  · exact .inl ⟨h.2,h.1⟩

private theorem ins_mem (a b x y : Nat) :
    y ∈ ins R a b x ↔ y ∈ R x ∨ edge a b x y := by
  unfold ins edge
  split
  · rw [List.mem_cons]; grind
  · split
    · rw [List.mem_cons]; grind
    · grind

private theorem ins_simple (s : Simple N R) (ha : a < N) (hb : b < N)
    (ne : a ≠ b) (fr : b ∉ R a) : Simple N (ins R a b) where
  nodup := by
    intro x hx
    unfold ins
    split
    · subst x
      exact List.nodup_cons.mpr ⟨fr,s.nodup _ ha⟩
    · split
      · subst x
        exact List.nodup_cons.mpr ⟨fun e => fr (s.symm b hb a e),s.nodup _ hb⟩
      · exact s.nodup x hx
  bound := by
    intro x hx y hy
    rcases (ins_mem a b x y).mp hy with e|e|e
    · exact s.bound x hx y e
    · exact e.2.symm ▸ hb
    · exact e.2.symm ▸ ha
  loopless := by
    intro x hx h
    rcases (ins_mem a b x x).mp h with e|e|e
    · exact s.loopless x hx e
    · exact ne (e.1.symm.trans e.2)
    · exact ne (e.2.symm.trans e.1)
  symm := by
    intro x hx y hy
    exact (ins_mem a b y x).mpr
      (Or.imp (s.symm x hx y) flip ((ins_mem a b x y).mp hy))

def Eligible (N m : Nat) (R M : Rows) : Prop :=
  Simple N M ∧ (∀ x, x<N → M x ⊆ R x) ∧ ∀ x, x<N → (M x).length ≤ m

def Maximal (N m : Nat) (R M : Rows) : Prop :=
  ∀ x, x<N → ∀ y, y<N → (M x).length < m → (M y).length < m →
    y ∈ R x → x ∈ R y → y ∈ M x

/-- Greedily insert mutually permitted edges until no further insertion is legal. -/
theorem maximal (s : Simple N G) (sub : ∀ x, x<N → R x ⊆ G x) (m : Nat) :
    ∃ M, Eligible N m R M ∧ Maximal N m R M := by
  let deficit := fun (T : Rows) x => m - (T x).length
  have solve : ∀ n, ∀ M, Eligible N m R M → S (V N) (deficit M) = n →
      ∃ T, Eligible N m R T ∧ Maximal N m R T := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro T ok mass
      by_cases done : Maximal N m R T
      · exact ⟨T,ok,done⟩
      unfold Maximal at done
      simp only [Classical.not_forall] at done
      obtain ⟨x,hx,y,hy,lx,ly,ex,ey,no⟩ := done
      have ne : x ≠ y := fun e => s.loopless x hx (e.symm ▸ sub x hx ex)
      let T' := ins T x y
      have ext : Eligible N m R T' := by
        refine ⟨ins_simple ok.1 hx hy ne no,?_,?_⟩
        · intro i hi j hj
          rcases (ins_mem x y i j).mp hj with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ok.2.1 i hi h
          · exact ex
          · exact ey
        · intro i hi
          unfold T' ins
          split
          · subst i
            exact lx
          · split
            · subst i
              exact ly
            · exact ok.2.2 i hi
      have less (i) (_ : i ∈ V N) : deficit T' i ≤ deficit T i := by
        unfold deficit T' ins
        split
        · rw [List.length_cons]; omega
        · split <;> simp only [List.length_cons,Nat.le_refl] <;> omega
      have decrease : S (V N) (deficit T') < n := by
        rw [← mass]
        have le := S_le less
        apply Nat.lt_of_le_of_ne le
        intro eq
        have v := each_eq less eq x (List.mem_range.mpr hx)
        simp only [deficit,T',ins,if_true,List.length_cons] at v
        omega
      exact ih _ decrease T' ext rfl
  let E : Rows := fun _ => []
  have ok : Eligible N m R E := by
    refine ⟨?_,fun _ _ => List.nil_subset _,?_⟩
    · constructor <;> simp [E]
    · simp [E]
  exact solve _ E ok rfl

end E552.Block
