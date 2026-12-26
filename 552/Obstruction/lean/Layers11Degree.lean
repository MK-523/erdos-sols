import Layers11Graph
namespace Square.Layers
open E552.Gap CharTwoField Quadratic Aff
open Square.Critical (plusOne translate inv_nz inv_again sizeSubtype)
open Square.General Square.Star
variable {K : Type} [CharTwoField K] {q c m h n : Nat} {M : Plan K q c m}

variable {V : Type} {L : Labels M h} {F : Family M h}
open General.Vertex Star.Node

variable (B : BaseGraph L F V n)


private theorem without {A : Type} {p r : A → Prop} (full : Size p n) (small : Size r h)
    (sub : ∀ x, r x → p x) : Size (fun x => p x ∧ ¬r x) (n-h) := by
  classical
  obtain ⟨X,nd,len,mem⟩ := full
  let Y := X.filter (fun x => decide (r x))
  let Z := X.filter (fun x => decide (¬r x))
  have part : Size r Y.length := by
    refine ⟨Y,List.filter_sublist.nodup nd,rfl,?_⟩
    intro x
    simp only [Y,List.mem_filter,mem,decide_eq_true_eq]
    exact ⟨And.right,fun z => ⟨sub x z,z⟩⟩
  have total := (List.filter_append_perm (l:=X) (fun x => decide (r x))).length_eq
  have eq : Y.length+Z.length=n := by
    simpa [Y,Z,len] using total
  rw [part.unique small] at eq
  exact ⟨Z,List.filter_sublist.nodup nd,by omega,fun x => by simp [Z,mem]⟩

private theorem combine {A C : Type} {p : A → Prop} {r : C → Prop} {s : A ⊕ C → Prop}
    (sx : Size p n) (sy : Size r h) (sl : ∀ x, s (.inl x) ↔ p x) (sr : ∀ y, s (.inr y) ↔ r y) :
    Size s (n+h) := by
  obtain ⟨X,nx,lx,mx⟩ := sx.image (Sum.inl (β:=C)) (fun _ _ _ _ e => Sum.inl.inj e)
  obtain ⟨Y,ny,ly,my⟩ := sy.image (Sum.inr (α:=A)) (fun _ _ _ _ e => Sum.inr.inj e)
  refine ⟨X++Y,List.nodup_append.mpr ⟨nx,ny,?_⟩,by rw [List.length_append,lx,ly],?_⟩
  · intro x hx y hy
    obtain ⟨_,_,rfl⟩ := (mx _).mp hx
    obtain ⟨_,_,rfl⟩ := (my _).mp hy
    simp
  · intro z; cases z <;> simp [mx,my,sl,sr]

theorem countRemoved (a : Axis M) (t : NZ K) : Size (removed B (B.old a t)) h := by
  apply parametrized (fins h) (left B a t)
  · intro i j eq
    exact F.sep a (oldInj B eq).1
  intro w
  constructor
  · rintro ⟨b,u,eq,i,rfl⟩
    obtain ⟨rfl,rfl⟩ := oldInj B eq
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩; exact ⟨a,t,rfl,i,rfl⟩

theorem countAdded (a : Axis M) (t : NZ K) : Size (added B (B.old a t)) h := by
  apply parametrized (fins h) (right L a t)
  · exact fun _ _ eq => (Prod.mk.inj eq).1
  intro w
  constructor
  · rintro ⟨b,u,eq,i,rfl⟩
    obtain ⟨rfl,rfl⟩ := oldInj B eq
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩; exact ⟨a,t,rfl,i,rfl⟩

theorem degreeOld (bound : h≤q-2*c) (v : V) :
    Size (connect B (.inl v)) (q-2*c) := by
  by_cases row : ∃ a t, B.old a t=v
  · obtain ⟨a,t,rfl⟩ := row
    have sub (v w : V) (p : removed B v w) : B.adj v w := by
      obtain ⟨b,u,rfl,i,rfl⟩ := p
      exact B.available _ _ _
    have size := without (B.deg _) (countRemoved B a t) (sub _)
    have total := combine (s:=connect B (.inl (B.old a t))) size (countAdded B a t)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    rwa [Nat.sub_add_cancel bound] at total
  · obtain ⟨X,nd,len,mem⟩ := (B.deg v).image (Sum.inl (β:=Fin h × NZ K))
      (fun _ _ _ _ e => Sum.inl.inj e)
    have none (w) : ¬removed B v w := fun ⟨a,t,e,_⟩ => row ⟨a,t,e⟩
    have skip (w) : ¬added B v w := fun ⟨a,t,e,_⟩ => row ⟨a,t,e⟩
    refine ⟨X,nd,len,?_⟩
    intro z; cases z <;> simp [connect,mem,none,skip]

theorem degreeMore (bound : h≤q-2*c) (v : More K V h) :
    Size (connect B v) (q-2*c) := by
  rcases v with v | ⟨i,u⟩
  · exact degreeOld B bound v
  apply parametrized (axisCount M) (fun a => Sum.inl (B.old a (cross L i a u)))
    (fun _ _ e => (oldInj B (Sum.inl.inj e)).1)
  intro y
  constructor
  · cases y with
    | inr _ => exact False.elim
    | inl v =>
      rintro ⟨a,t,rfl,j,eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨a,by rw [cross_twice]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a,cross L i a u,rfl,i,by rw [right,cross_twice]⟩

end Square.Layers
#print axioms Square.Layers.degreeMore
