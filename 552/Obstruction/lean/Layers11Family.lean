import Layers11Align
namespace Square.Layers
open E552.Gap CharTwoField Quadratic Aff
open Square.Critical (plusOne translate inv_nz inv_again sizeSubtype)
open Square.General Square.Star
variable {K : Type} [CharTwoField K] {q c m h n : Nat} {M : Plan K q c m}


private theorem pairEven {A : Type} (f : A → A) (fi : ∀ x, f (f x)=x)
    (fm : ∀ x, f x≠x) (L : List A) (nl : L.Nodup) (cl : ∀ a ∈ L, f a ∈ L) :
    ∃ v, L.length=2*v := by
  classical
  by_cases emp : L=[]
  · exact ⟨0,by rw [emp]; rfl⟩
  obtain ⟨a,ha⟩ := L.exists_mem_of_ne_nil emp
  let U := (L.erase a).erase (f a)
  have mu (x) : x∈U ↔ x≠f a ∧ x≠a ∧ x∈L := by
    unfold U; rw [(nl.erase a).mem_erase_iff,nl.mem_erase_iff]
  have cu (x) (h : x∈U) : f x∈U := by
    obtain ⟨z,y,l⟩ := (mu _).mp h
    exact (mu _).mpr ⟨fun e => y ((fi x).symm.trans ((congrArg f e).trans (fi a))),
      fun e => z ((fi x).symm.trans (congrArg f e)),cl x l⟩
  have lu : U.length+2=L.length := by
    have le := (show [f a,a].Nodup by simp [fm]).length_le_of_subset
      (show [f a,a]⊆L by simp [List.subset_def,ha,cl _ ha])
    unfold U
    rw [List.length_erase_of_mem (nl.mem_erase_iff.mpr ⟨fm a,cl a ha⟩),
      List.length_erase_of_mem ha]
    simp at le
    omega
  obtain ⟨v,eq⟩ := pairEven f fi fm U ((nl.erase _).erase _) cu
  exact ⟨v+1,by omega⟩
termination_by L.length
decreasing_by change U.length < L.length; omega

theorem evenField (e : Elements K q) : ∃ v, q=2*v := by
  have ne (x : K) : x+1≠x := by
    intro h
    have eq := translate x
    rw [h,add_self] at eq
    exact zero_ne_one eq
  rw [←e.count]
  exact pairEven (fun x => x+1) plusOne ne e.elems e.nd (fun _ _ => e.all _)

/-- Matching zero is the shift operation. Each further round is a
perfect matching disjoint from it and all the other rounds. -/
structure Family (M : Plan K q c m) (h : Nat) where
  play : Fin h → Match M
  sep : ∀ a, Inj (fun i => (play i).mate a)

theorem family (M : Plan K q c m) (e : Elements K q) (size : 4≤q-2*c)
    (le : h+2≤q-2*c) : Nonempty (Family M h) := by
  let n := q-2*c-1
  have odd : ∃ w, n=2*w+1 := by
    obtain ⟨v,eq⟩ := evenField e
    exact ⟨v-c-1,by unfold n; omega⟩
  let z : Fin n := ⟨0,by unfold n; omega⟩
  let ix : Fin h → Fin n := fun j => ⟨j.val+1,by unfold n; omega⟩
  have cod : Size (fun _ : Option (Fin n) => True) (q-2*c) := by
    have eq : n+1=q-2*c := by unfold n; omega
    exact eq ▸ optionSize (fins n)
  obtain ⟨f,u,inj,zero,back⟩ := alignment shift (round z) none
    (fun x => Subtype.ext (plusOne _)) (roundInv _) moved (roundMove odd _)
    (axisCount M) cod
  let g := fun i a => u (round (ix i) (f a))
  have rg (i) (a) : f (g i a)=round (ix i) (f a) := back _
  have play (i) : ∃ P : Match M, P.mate=g i := by
    refine ⟨⟨g i,?_,?_,?_⟩,rfl⟩
    · intro a; apply inj; rw [rg,rg,roundInv]
    · intro a eq
      have e' := congrArg f eq
      rw [rg] at e'
      exact roundMove odd _ _ e'
    · intro a eq
      have e' := congrArg f eq
      rw [rg,zero] at e'
      have clash := congrArg Fin.val (roundInj odd _ e')
      simp [ix,z] at clash
  obtain ⟨P,hP⟩ := Classical.axiomOfChoice play
  refine ⟨⟨P,?_⟩⟩
  intro a i j eq
  change (P i).mate a=(P j).mate a at eq
  rw [hP,hP] at eq
  have e' := congrArg f eq
  rw [rg,rg] at e'
  have clash := congrArg Fin.val (roundInj odd _ e')
  exact Fin.ext (Nat.succ.inj clash)

end Square.Layers
#print axioms Square.Layers.family
