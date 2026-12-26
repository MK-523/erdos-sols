import PosChoosePaths
import PosNoConflict

namespace E552.Thin
open E552.Defect Colours

private abbrev Tag := Nat × Bool
private abbrev layer (t : Bool) (L : List Nat) := L.map (fun i => (i,t))
private def both (L : List Nat) := layer false L ++ layer true L

private theorem member (L : List Nat) (p : Tag) :
    p ∈ both L ↔ p.1 ∈ L := by
  rcases p with ⟨i,t⟩
  cases t <;> simp [both,layer]

private theorem distinct {L : List Nat} (nd : L.Nodup) : (both L).Nodup := by
  have one (t) : (layer t L).Nodup := by
    induction L with
    | nil => simp [layer]
    | cons i L ih =>
      rw [List.nodup_cons] at nd
      simp [layer,List.nodup_cons,nd.1,show (L.map (fun j => (j,t))).Nodup from ih nd.2]
  refine List.nodup_append.mpr ⟨one _, one _, ?_⟩
  intro p hp q hq e
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
  cases e

private def conflict (G : Rows) (X Y : Nat → Nat) (i : Tag) (a : Colours.Option)
    (j : Tag) (b : Colours.Option) :=
  bad G X Y i.1 a j.1 b ∨ (i.1=j.1 ∧ a.1=b.1)

private instance (G : Rows) (X Y : Nat → Nat) (i : Tag) (a : Colours.Option)
    (j : Tag) (b : Colours.Option) : Decidable (conflict G X Y i a j b) := by
  unfold conflict
  infer_instance

private theorem symmetric (G : Rows) (X Y : Nat → Nat) (i : Tag) (a : Colours.Option)
    (j : Tag) (b : Colours.Option) :
    conflict G X Y i a j b → conflict G X Y j b i a :=
  Or.imp (sym _ _ _ _ _ _ _) (fun e => ⟨e.1.symm,e.2.symm⟩)

private theorem extra (M : List Colours.Option) (p q : Colours.Option → Prop)
    [DecidablePred p] [DecidablePred q] :
    (M.filter (fun a => decide (p a ∨ q a))).length ≤
      (M.filter (fun a => decide (p a))).length + (M.filter (fun a => decide (q a))).length := by
  induction M with
  | nil => simp
  | cons a M ih =>
    by_cases hp : p a <;> by_cases hq : q a <;>
      simp only [List.filter_cons,decide_eq_true_eq,hp,hq,true_or,false_or,if_true,
        if_false,List.length_cons] <;> omega

private theorem centre_count (l : List Nat) (u : Nat) :
    ((paint l).filter (fun q => decide (u=q.1))).length =
      (l.filter (fun z => decide (u=z))).length*262144 := by
  have base (z : Nat) (q : Colours.Option) (h : q ∈ paint [z]) : q.1 = z :=
    List.mem_singleton.mp (mem.mp h).1
  induction l with
  | nil => simp [paint]
  | cons z l ih =>
    have e : paint (z::l) = paint [z] ++ paint l := by simp [paint]
    rw [e,List.filter_append,List.length_append,ih]
    by_cases eq : u=z
    · rw [List.filter_eq_self.mpr (fun q h => decide_eq_true (eq.trans (base z q h).symm)),
        amount, List.length_singleton, Nat.one_mul, List.filter_cons_of_pos (by simp [eq]), List.length_cons, Nat.succ_mul,
        Nat.add_comm]
    · rw [List.filter_eq_nil_iff.mpr (fun q h => by simp [base z q h,eq]),
        List.filter_cons_of_neg (by simp [eq]),List.length_nil, Nat.zero_add]

variable {G : Rows} {X Y : Nat → Nat} {L : List Nat} {k c : Nat}

private theorem one_copy (i : Tag) (a : Colours.Option) (j : Tag) :
    ((opts (k^2) G X Y j.1).filter (fun b => decide (conflict G X Y i a j b))).length ≤
      ((opts (k^2) G X Y j.1).filter (fun b => decide (bad G X Y i.1 a j.1 b))).length +
       (if j.1 ∈ [i.1] then 262144 else 0) := by
  refine Nat.le_trans (extra _ (bad G X Y i.1 a j.1)
    (fun b => i.1=j.1 ∧ a.1=b.1)) (Nat.add_le_add_left ?_ _)
  by_cases e : i.1 = j.1
  · simp only [e,true_and,List.mem_singleton,if_true,opts,centre_count]
    let l := paths (k^2) G (X j.1) (Y j.1)
    have sub : l.filter (fun z => decide (a.1=z)) ⊆ [a.1] :=
      fun z h => List.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp h).2).symm
    have n : (l.filter (fun z => decide (a.1=z))).Nodup :=
      List.filter_sublist.nodup (paths_nodup _ _ _ _)
    have le := Nat.mul_le_mul_right 262144 (n.length_le_of_subset sub)
    rw [List.length_singleton, Nat.one_mul] at le
    exact le
  · simp [e,Ne.symm e]


private theorem doubled (L : List Nat) (f : Tag → Nat) :
    ((both L).map f).sum = S L (fun i => f (i,false)) + S L (fun i => f (i,true)) := by
  simp [both,layer,S,List.map_map,Function.comp_def]

private theorem pair_conflicts (s : Simple (k^2) G)
    (reg : ∀ v, v<k^2 → (G v).length = k-c) (hk : 100000 ≤ k)
    (pairs : PairList (k^2) L X Y) (i : Tag) (hi : i ∈ both L)
    (a : Colours.Option) (m : a ∈ opts (k^2) G X Y i.1) :
    2*((both L).map (fun j => ((opts (k^2) G X Y j.1).filter
      (fun b => decide (conflict G X Y i a j b))).length)).sum ≤ 65536*(k^2) := by
  have sub : [i.1] ⊆ L := by simpa using (member L i).mp hi
  have t : S L (fun j => if j ∈ [i.1] then 262144 else 0) = 262144 := by
    rw [← S_sub (by simp) (nd_index pairs.nx) sub (fun _ => 262144),
      S_const,List.length_singleton,Nat.one_mul]
  have old := conflict_count_tight s reg pairs hk m
  have line (b : Bool) : 2*S L (fun j => ((opts (k^2) G X Y j).filter
      (fun r => decide (conflict G X Y i a (j,b) r))).length) ≤ 30000*(k^2)+524288 := by
    have e := S_le (C:=L) (fun j _ => one_copy (k:=k) (G:=G) (X:=X) (Y:=Y) i a (j,b))
    dsimp only at e
    rw [S_add,t] at e
    unfold S at e ⊢
    omega
  have big : 100000*100000 ≤ k^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hk hk
  rw [doubled]
  have e1 := line false
  have e2 := line true
  dsimp only
  omega


/-- Two compatible selections with distinct central vertices at every index. -/
theorem choose_twice (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (reg : ∀ v, v<k^2 → (G v).length = k-c) (big : 1000*(c+1) ≤ k)
    (hk : 100000 ≤ k) (pairs : PairList (k^2) L X Y) :
    ∃ Z W, Selection (k^2) G L X Y Z ∧ Selection (k^2) G L X Y W ∧
      (∀ i ∈ L, Z i ≠ W i) ∧ NoConflict G L X Y Z W ∧ NoConflict G L X Y W Z := by
  have nd := nd_index pairs.nx
  have pq : 0 < 65536*(k^2) := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have lo (i : Tag) (hi : i ∈ both L) :
      2*(65536*(k^2)) ≤ (opts (k^2) G X Y i.1).length := by
    have il := (member _ _).mp hi
    have h := paths_many s u reg big (pairs.bx _ il) (pairs.by' _ il) (pairs.ne _ il)
    unfold opts
    rw [amount]
    omega
  obtain ⟨f,hf,safe⟩ := E552.PosChoice.transversal
    (opt:=fun i : Tag => opts (k^2) G X Y i.1)
    (distinct nd) (symmetric G X Y) pq lo (pair_conflicts s reg hk pairs)
  let Z := fun b i => (f (i,b)).1
  have lift (i) (hi : i ∈ L) (b) : (i,b) ∈ both L := (member _ _).mpr hi
  have ok (b) : Selection (k^2) G L X Y (Z b) := by
    refine selection_of_colours (f:=fun i => f (i,b)) nd (fun i hi => hf _ (lift i hi b)) ?_
    intro i hi j hj ne h
    exact safe _ (lift i hi b) _ (lift j hj b) (fun e => ne (congrArg Prod.fst e)) (Or.inl h)
  have disjoint (b c : Bool) (ne : b ≠ c) : NoConflict G L X Y (Z b) (Z c) := by
    intro i hi j hj
    have e : ¬ bad G X Y i (f (i,b)) j (f (j,c)) := fun h =>
      safe _ (lift i hi b) _ (lift j hj c) (fun eq => ne (congrArg Prod.snd eq)) (Or.inl h)
    unfold bad sameLink at e
    unfold Z
    grind
  refine ⟨Z false,Z true,ok _,ok _,?_,disjoint _ _ (by decide),disjoint _ _ (by decide)⟩
  intro i hi e
  exact safe _ (lift i hi false) _ (lift i hi true) (by simp) (Or.inr ⟨rfl,e⟩)

end E552.Thin
