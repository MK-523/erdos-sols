import Erdos778.Assemble

/-! # A move-dependent choice between local strategies
Before the first attack the defender has not committed to a pairing.
A symmetry of the board can send that attack to a representative.
Each representative has a table for an active subgame and a pairing
for the remaining cells. -/
namespace Erdos778.Local
open Finset Replay

variable {q u : Task} {S I : Cells} {y : Cell 11}

def byPair (D T : Cells) (f : Cell 11 → Cell 11) : Prop :=
  ∃ x ∈ T ∩ D, f x ∈ T ∩ D ∧ f x ≠ x ∧ f (f x) = x

instance (D T : Cells) (f : Cell 11 → Cell 11) : Decidable (byPair D T f) := by
  unfold byPair
  infer_instance

def projects (q u : Task) (y : Cell 11) (D : Cells) (f : Cell 11 → Cell 11) : Bool :=
  (u.make.all fun t => q.make.any fun v => decide (v ⊆ t)) &&
    q.stop.all (fun t =>
      decide (y ∈ t) || (u.stop.any fun v => decide (v ⊆ t)) || decide (byPair D t f))

theorem local_move {f : Cell 11 → Cell 11} (hy : y ∈ S)
    (sub : I ⊆ S.erase y) (h : Win u {y} I)
    (ok : projects q u y (S.erase y \ I) f = true) :
    Force S.card true S (goal q) := by
  let D := S.erase y \ I
  have sd : Disjoint I D := disjoint_sdiff
  have eq : I ∪ D = S.erase y := union_sdiff_of_subset sub
  have other : Force D.card false D (fun _ a => AvoidsPairs f a) := force_avoidsPairs f rfl
  have op : Favorable (fun (_ a : Cells) => AvoidsPairs f a) := by
    intro a b c d _ v hg i hi ne back hp
    exact hg i (v hi) ne back (v hp)
  have hp : Favorable (fun (a _ : Cells) => wins u ({y} ∪ a) = true) := by
    intro a b c d s _ g
    exact wins_mono g (union_subset_union (Subset.refl _) s)
  have both := combine h other sd hp op
  rw [eq] at both
  have len : S.card = (S.erase y).card + 1 := by
    rw [card_erase_of_mem hy]
    have := card_pos.mpr (show S.Nonempty from ⟨y,hy⟩)
    omega
  rw [len,Force]
  refine ⟨y,hy,adapt rfl ?_ both⟩
  intro a b hu _ z
  have own : wins u (insert y a) = true := by
    have g : wins u ({y} ∪ (a ∩ I)) = true := z.1
    rw [singleton_union] at g
    exact wins_mono g (insert_subset_insert _ inter_subset_left)
  change wins q (insert y a) = true
  simp only [wins,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,decide_eq_true_eq] at own ⊢
  simp only [projects,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,
    List.all_eq_true,decide_eq_true_eq] at ok
  constructor
  · obtain ⟨t,ht,hs⟩ := own.1
    obtain ⟨v,hv,hvt⟩ := ok.1 t ht
    exact ⟨v,hv,hvt.trans hs⟩
  intro t ht dis
  rcases ok.2 t ht with (mem | ⟨v,hv,hvt⟩) | pair
  · exact disjoint_left.mp dis mem (mem_insert_self ..)
  · exact own.2 v hv (dis.mono_left hvt)
  have red (e : Cell 11) (mem : e ∈ t ∩ D) : e ∈ b ∩ D := by
    obtain ⟨het,hed⟩ := mem_inter.mp mem
    have he : e ∈ a ∪ b := by rw [hu]; exact (mem_sdiff.mp hed).1
    exact mem_inter.mpr ⟨(mem_union.mp he).resolve_left
      (fun g => disjoint_left.mp dis het (mem_insert_of_mem g)),hed⟩
  obtain ⟨i,hi,hf,ne,back⟩ := pair
  exact z.2 i (red i hi) ne back (red _ hf)

def acts (q : Task) (p : Equiv.Perm (Fin 11)) : Bool :=
  (q.make.all fun t => q.make.any fun v => decide (permute p v = t)) &&
    q.stop.all (fun t => decide (permute p t ∈ q.stop))

theorem take_back {p : Equiv.Perm (Fin 11)} (ok : acts q p = true)
    (a : Cells) (win : wins q (permute p a) = true) : wins q a = true := by
  simp only [acts,wins,Bool.and_eq_true,List.any_eq_true,
    List.all_eq_true,decide_eq_true_eq] at ok win ⊢
  constructor
  · obtain ⟨t,ht,hs⟩ := win.1
    obtain ⟨v,hv,rfl⟩ := ok.1 t ht
    refine ⟨v,hv,?_⟩
    intro x hx
    obtain ⟨y,hy,eq⟩ := mem_image.mp (hs (mem_image_of_mem _ hx))
    exact Sym2.map.injective p.injective eq ▸ hy
  intro t ht dis
  apply win.2 _ (ok.2 t ht)
  exact disjoint_left.mpr (by
    intro x hx ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,eq⟩ := mem_image.mp ha
    exact disjoint_left.mp dis hi ((Sym2.map.injective p.injective eq) ▸ hj))

def reduce (S : Cells) (q : Task) (a b : Cell 11) (ms : List (Move 11)) : Bool :=
  decide (S.Nonempty ∧ S ⊆ (ms.map Move.x).toFinset) &&
    ms.all (fun m => decide ((m.y = a ∨ m.y = b) ∧
      permute m.p (S.erase m.x) = S.erase m.y) && acts q m.p)

def responds (S : Cells) (q : Task) (x : Cell 11) :=
  Force (S.erase x).card true (S.erase x) (goal q)

theorem reduce_sound {a b : Cell 11} {ms : List (Move 11)}
    (ok : reduce S q a b ms = true)
    (ha : responds S q a) (hb : responds S q b) :
    Force S.card false S (goal q) := by
  simp only [reduce,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  generalize he : S.card = k
  cases k with
  | zero => exact False.elim (ok.1.1.ne_empty (card_eq_zero.mp he))
  | succ k =>
    rw [Force]
    intro x hx
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (ok.1.2 hx))
    obtain ⟨⟨which,eq⟩,good⟩ := ok.2 m hm
    have h : responds S q m.y := which.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)
    unfold responds at h
    rw [← eq,permute,card_image_of_injective _ (Sym2.map.injective m.p.injective),
      card_erase_of_mem hx,he,Nat.add_sub_cancel] at h
    refine pull _ (Sym2.map.injective m.p.injective) ?_ h
    intro w _ z
    exact take_back good w z

end Erdos778.Local
