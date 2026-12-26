import Erdos778.Game

/-! # Blocking a family of targets by potential

The left player moves first on the remaining board and wants to stop
the right player from completing any member of a list of targets.
The right player already owns B, and S consists of all free cells.
Multiplication by 2^m makes all weights integral for m at least the
maximum number of free cells in a target. The statement is valid for
smaller m too, since truncating subtraction only increases the weights.
-/

namespace Erdos778
open Finset
variable {E : Type} [DecidableEq E]

def targetWeight (m : ℕ) (B S T : Finset E) : ℕ :=
  if T ⊆ B ∪ S then 2 ^ (m - (T ∩ S).card) else 0

def potential (m : ℕ) (B S : Finset E) (L : List (Finset E)) : ℕ :=
  (L.map (targetWeight m B S)).sum

private def atCell (m : ℕ) (B S : Finset E) (x : E) (T : Finset E) : ℕ :=
  if x ∈ T then targetWeight m B S T else 0

def exposure (m : ℕ) (B S : Finset E) (L : List (Finset E)) (x : E) : ℕ :=
  (L.map (atCell m B S x)).sum

/-- A single target disappears at a left hit. Otherwise it can gain
at most its old weight, and only if the right reply hits it. -/
private theorem weight_round (m : ℕ) (B S T : Finset E) (x y : E)
    (hx : x ∉ B) (hy : y ∈ S.erase x) :
    targetWeight m (insert y B) ((S.erase x).erase y) T + atCell m B S x T ≤
    targetWeight m B S T + atCell m B S y T := by
  obtain ⟨hne,hyS⟩ := mem_erase.mp hy
  unfold atCell
  by_cases hnew : T ⊆ insert y B ∪ (S.erase x).erase y
  · have hxT : x ∉ T := by
      intro h
      have hx' := hnew h
      simp [Ne.symm hne,hx] at hx'
    have hold : T ⊆ B ∪ S := by
      intro e he
      rcases mem_union.mp (hnew he) with h | h
      · rcases mem_insert.mp h with rfl | hb
        · exact mem_union.mpr (Or.inr hyS)
        · exact mem_union.mpr (Or.inl hb)
      · exact mem_union.mpr (Or.inr (mem_erase.mp (mem_erase.mp h).2).2)
    have hxt : x ∉ T ∩ S := by simp [hxT]
    simp only [if_neg hxT, Nat.add_zero, targetWeight, if_pos hold, if_pos hnew,
      inter_erase, erase_eq_of_notMem hxt]
    by_cases hyT : y ∈ T
    · rw [if_pos hyT, card_erase_of_mem (mem_inter.mpr ⟨hyT,hyS⟩),
        ← Nat.mul_two, ← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · have hyt : y ∉ T ∩ S := by simp [hyT]
      rw [if_neg hyT, erase_eq_of_notMem hyt, Nat.add_zero]
  · have hz : targetWeight m (insert y B) ((S.erase x).erase y) T = 0 :=
      if_neg hnew
    rw [hz, Nat.zero_add]
    split <;> omega

theorem potential_round (m : ℕ) (B S : Finset E) (L : List (Finset E))
    (x y : E) (hx : x ∉ B) (hy : y ∈ S.erase x) :
    potential m (insert y B) ((S.erase x).erase y) L + exposure m B S L x ≤
    potential m B S L + exposure m B S L y := by
  induction L with
  | nil => simp [potential, exposure]
  | cons T L ih =>
    have h := weight_round m B S T x y hx hy
    simp only [potential, exposure, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem maxCell (S : Finset E) (f : E → ℕ) (hs : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, f y ≤ f x := by
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert x S _ ih =>
    by_cases h : S.Nonempty
    · obtain ⟨z,hz,hmax⟩ := ih h
      by_cases hle : f z ≤ f x
      · refine ⟨x,mem_insert_self ..,?_⟩
        intro y hy
        rcases mem_insert.mp hy with rfl | hy'
        · exact le_rfl
        · exact Nat.le_trans (hmax y hy') hle
      · refine ⟨z,mem_insert_of_mem hz,?_⟩
        intro y hy
        rcases mem_insert.mp hy with rfl | hy'
        · omega
        · exact hmax y hy'
    · have hS : S = ∅ := eq_empty_of_forall_notMem (fun y hy => h ⟨y,hy⟩)
      simp [hS]

private theorem noComplete {m : ℕ} {B S : Finset E} {L : List (Finset E)}
    (d : Disjoint S B) (h : potential m B S L < 2 ^ m) :
    ∀ T ∈ L, ¬ T ⊆ B := by
  induction L with
  | nil => simp
  | cons T L ih =>
    have ht : potential m B S (T :: L) = targetWeight m B S T + potential m B S L := by
      simp [potential]
    rw [ht] at h
    intro U hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · intro hU
      have hs : U ⊆ B ∪ S := fun _ he => mem_union.mpr (Or.inl (hU he))
      have he : U ∩ S = ∅ := eq_empty_of_forall_notMem (by
        intro z hz
        obtain ⟨hzU,hzS⟩ := mem_inter.mp hz
        exact disjoint_left.mp d hzS (hU hzU))
      simp [targetWeight, hs, he] at h
      omega
    · exact ih (by omega) U hu'

/-- Every target is denied to the right player when the scaled
potential is below the weight of one completed target. -/
theorem potential_blocks {m k : ℕ} {B S : Finset E} {L : List (Finset E)}
    (sz : S.card = k) (d : Disjoint S B) (h : potential m B S L < 2 ^ m) :
    Force k true S (fun _ b => ∀ T ∈ L, ¬ T ⊆ B ∪ b) := by
  induction k using Nat.strongRecOn generalizing S B with
  | ind k ih =>
    have h0 := noComplete d h
    cases k with
    | zero => simpa only [Force, union_empty] using h0
    | succ k =>
      obtain ⟨x,hx,hmax⟩ :=
        maxCell S (exposure m B S L) (card_pos.mp (by omega))
      rw [Force]
      refine ⟨x,hx,?_⟩
      cases k with
      | zero => simpa only [Force,takeL,union_empty] using h0
      | succ j =>
        rw [Force]
        intro y hy
        have hr := potential_round m B S L x y (disjoint_left.mp d hx) hy
        have hm := hmax y (mem_erase.mp hy).2
        have sz' : ((S.erase x).erase y).card = j := by
          rw [card_erase_of_mem hy,card_erase_of_mem hx,sz]
          omega
        have d' : Disjoint ((S.erase x).erase y) (insert y B) := by
          refine disjoint_insert_right.mpr ⟨notMem_erase y (S.erase x),disjoint_left.mpr ?_⟩
          intro z hz
          exact disjoint_left.mp d (mem_erase.mp (mem_erase.mp hz).2).2
        have hh := ih j (by omega) sz' d' (by omega)
        have eq : takeR (takeL (fun _ b => ∀ T ∈ L, ¬ T ⊆ B ∪ b) x) y =
            (fun _ b => ∀ T ∈ L, ¬ T ⊆ insert y B ∪ b) := by
          funext a b
          simp only [takeR, takeL, insert_union, union_insert]
        rw [eq]
        exact hh

end Erdos778
