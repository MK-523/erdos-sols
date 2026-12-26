import ThinExample

namespace Erdos195.Thin
set_option maxHeartbeats 3000000

/-- Delete the last value of every ordered nonconstant progression. -/
def Last (f : Nat → Int) (d : Int) :=
  ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ f l = d ∧ Merge.AP (f i) (f j) (f k) (f l)

def Sparse (S : Int → Prop) (F : Nat → Nat) :=
  ∀ K : Nat, ∃ L : Nat, ∀ N : Nat, L ≤ N →
    ∀ l : List Int, l.Nodup →
      (∀ x ∈ l, S x ∧ x.natAbs ≤ N) → l.length*K ≤ F N

theorem selectPairs (f : Nat → Int) (N : Nat)
    (radius : ∀ i j k l, i < j → j < k → k < l → Merge.AP (f i) (f j) (f k) (f l) →
      2*(f i).natAbs < (f j-f i).natAbs)
    (l : List Int) (nd : l.Nodup) (ok : ∀ x ∈ l, Last f x ∧ x.natAbs ≤ N) :
    ∃ p : List (Int × Int), p.Nodup ∧ p.length=l.length ∧
      ∀ x ∈ p, Shell.InBox f N x.1 x.2 ∧ 3*x.2-2*x.1 ∈ l := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
    obtain ⟨p,np,len,sub⟩ := ih distinct (fun x hx => ok _ (List.mem_cons_of_mem _ hx))
    obtain ⟨⟨i,j,k,m,u,v,w,e,h⟩,b⟩ := ok a (by simp)
    have r := radius _ _ _ _ u v w h
    have g := h.2.1
    have t := h.2.2
    have eq : 3*f j-2*f i=a := by omega
    refine ⟨(f i,f j)::p, List.nodup_cons.mpr ⟨?_,np⟩,by simp [len],?_⟩
    · intro q
      have ht : 3*f j-2*f i ∈ l := (sub _ q).2
      rw [eq] at ht
      exact fresh ht
    · intro x hx
      rcases List.mem_cons.mp hx with e'|e'
      · subst x
        exact ⟨⟨i,j,k,m,u,v,w,rfl,rfl,h,by omega,by omega,by omega,by omega⟩,
          List.mem_cons.mpr (.inl eq)⟩
      · exact ⟨(sub x e').1,List.mem_cons_of_mem _ (sub x e').2⟩

theorem thinLast {f : Nat → Int} {F : Nat → Nat} (counts : Counts f F)
    (radius : ∀ i j k l, i < j → j < k → k < l → Merge.AP (f i) (f j) (f k) (f l) →
      2*(f i).natAbs < (f j-f i).natAbs) : Sparse (Last f) F := by
  intro K
  obtain ⟨L,h⟩ := counts K
  refine ⟨L,?_⟩
  intro N u l nd ok
  obtain ⟨p,np,len,sub⟩ := selectPairs f N radius l nd ok
  rw [←len]
  exact h N u p np (fun x hx => (sub x hx).1)

/-- A full bijection and an exceptional subset of density zero.
Every progression ends in that subset, so its complement, read
in the induced one-sided order, contains no ordered progression. -/
theorem densityOne :
    ∃ (f : Nat → Int) (S : Int → Prop),
      Function.Injective f ∧ (∀ x, ∃ i, f i=x) ∧ Sparse S (fun n => n) ∧
      ∀ i j k l, i < j → j < k → k < l → ¬S (f l) → ¬Merge.AP (f i) (f j) (f k) (f l) := by
  obtain ⟨f,inj,onto,_,c,h⟩ := few (fun _ => 0)
  refine ⟨f,Last f,inj,onto,thinLast c ?_,?_⟩
  · intro i j k l u v w p
    simpa only [Nat.zero_add] using h i j k l u v w p
  · intro i j k l u v w no p
    exact no ⟨i,j,k,l,u,v,w,rfl,p⟩

#print axioms densityOne
end Erdos195.Thin
