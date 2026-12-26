import General11Degree
namespace Square.General
open E552.Gap CharTwoField Quadratic Aff
open Square.Critical (plusOne translate inv_nz inv_again sizeSubtype)
variable {K : Type} [CharTwoField K] {q c m : Nat}

variable {M : Plan K q c m}

open Vertex


section
variable {A B C : Type} {n l : Nat}

def cart (X : List A) (Y : List B) := X.flatMap (fun x => Y.map (Prod.mk x))

theorem cartND {X : List A} {Y : List B} (nx : X.Nodup) (ny : Y.Nodup) :
    (cart X Y).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · exact fun a _ => List.pairwise_map.mpr (ny.imp fun ne h => ne (Prod.mk.inj h).2)
  · apply nx.imp
    intro a b ne v hv w hw eq
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hw
    exact ne (Prod.mk.inj eq).1

theorem cartAll {X : List A} {Y : List B} (ax : ∀ x, x∈X) (ay : ∀ y, y∈Y) (z : A × B) :
    z ∈ cart X Y := List.mem_flatMap.mpr ⟨z.1,ax _,List.mem_map.mpr ⟨z.2,ay _,rfl⟩⟩

theorem prodSize (a : Size (fun _ : A => True) n) (b : Size (fun _ : B => True) l) :
    Size (fun _ : A × B => True) (n*l) := by
  obtain ⟨X,nx,lx,ax⟩ := a
  obtain ⟨Y,ny,ly,ay⟩ := b
  refine ⟨cart X Y,cartND nx ny,?_,fun z => iff_true_intro
    (cartAll (fun x => (ax x).mpr trivial) (fun y => (ay y).mpr trivial) z)⟩
  rw [cart,List.length_flatMap]
  have eq : (fun x => (Y.map (Prod.mk x)).length)=Function.const A l := by
    funext x; simp [ly]
  rw [eq,List.map_const,List.sum_replicate_nat,lx]

theorem sumSize (a : Size (fun _ : A => True) n) (b : Size (fun _ : B => True) l)
    (f : A → C) (g : B → C) (i : Inj f) (j : Inj g) (disj : ∀ x y, f x ≠ g y)
    (onto : ∀ z, (∃ x, f x = z) ∨ ∃ y, g y = z) :
    Size (fun _ : C => True) (n+l) := by
  obtain ⟨p,np,len,mp⟩ := a.range i
  obtain ⟨r,nr,cnt,mr⟩ := b.range j
  refine ⟨p ++ r, List.nodup_append.mpr ⟨np,nr,?_⟩, by rw [List.length_append,len,cnt], ?_⟩
  · intro x hx y hy
    obtain ⟨u,rfl⟩ := (mp _).mp hx
    obtain ⟨v,rfl⟩ := (mr _).mp hy
    exact disj u v
  · intro z
    rw [List.mem_append,mp,mr]
    exact iff_true_intro (onto z)

theorem optionSize (a : Size (fun _ : A => True) n) :
    Size (fun _ : Option A => True) (n+1) := by
  apply sumSize a (show Size (fun _ : Unit => True) 1 from ⟨[()],by simp⟩)
    some (fun _ => none)
  · exact fun _ _ h => Option.some.inj h
  · exact fun _ _ _ => rfl
  · simp
  · intro y; cases y <;> simp
end

def aux : NZ K ⊕ Strip M → Vertex M
  | .inl x => dir x
  | .inr s => ext s

theorem vertexCount (M : Plan K q c m) (e : Elements K q) :
    Size (fun _ : Vertex M => True) ((q-2*c)*(q-1)+((q-1)+m)) := by
  have mix : Size (fun _ : NZ K ⊕ Strip M => True) ((q-1)+m) := by
    apply sumSize (nzCount e) (stripCount M) Sum.inl Sum.inr
    · exact fun _ _ h => Sum.inl.inj h
    · exact fun _ _ h => Sum.inr.inj h
    · simp
    · intro y; cases y <;> simp
  apply sumSize (prodSize (axisCount M) (nzCount e)) mix (fun x => reg x.1 x.2) aux
  · exact fun _ _ h => Prod.ext (reg.inj h).1 (reg.inj h).2
  · intro x y; cases x <;> cases y <;> simp [aux]
  · intro x y; cases y <;> simp [aux]
  · intro v
    cases v with
    | reg a t => exact .inl ⟨(a,t),rfl⟩
    | dir x => exact .inr ⟨.inl x,rfl⟩
    | ext s => exact .inr ⟨.inr s,rfl⟩

end Square.General
