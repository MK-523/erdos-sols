import Erdos778.Replay

/-! # Certificates of a strict win from a partially played board

At Alice's turn one legal move is prescribed. A row either proves that
move wins against every completion, or links every possible Bob reply
to a smaller certified position. The checker is independent of the search. -/
namespace Erdos778.Attack
open Finset Replay
variable {n : ℕ} [NeZero n] {r b : Edges n}

omit [NeZero n] in
theorem move_red {x : Cell n} (hx : x ∈ remaining r b)
    (h : Defend r b false) : Defend (insert x r) b true := by
  unfold Defend at *
  rw [after_red]
  have hs : (remaining r b).card = ((remaining r b).erase x).card+1 := by
    rw [card_erase_of_mem hx]
    have := card_pos.mpr (show (remaining r b).Nonempty from ⟨x,hx⟩)
    omega
  rw [hs,Force] at h
  have g := h x hx
  change Force _ _ _ (fun u v => score (r ∪ insert x v) ≤ score (b ∪ u)) at g
  simpa only [insert_union,union_insert] using g

omit [NeZero n] in
theorem blue_choice (hn : remaining r b ≠ ∅)
    (h : Defend r b true) :
    ∃ y ∈ remaining r b, Defend r (insert y b) false := by
  unfold Defend at *
  generalize he : (remaining r b).card = k at h
  cases k with
  | zero => exact False.elim (hn (card_eq_zero.mp he))
  | succ k =>
    rw [Force] at h
    obtain ⟨y,hy,g⟩ := h
    refine ⟨y,hy,?_⟩
    rw [after_blue,card_erase_of_mem hy,he,Nat.add_sub_cancel]
    change Force _ _ _ (fun u v => score (r ∪ v) ≤ score (b ∪ insert y u)) at g
    simpa only [insert_union,union_insert] using g

/-- Red has a four-clique and intersects every possible blue four-clique. -/
theorem locked {U : Finset (Fin n)} (hd : Disjoint r b)
    (hc : U.card = 4) (hr : cliqueEdges U ⊆ r)
    (hh : ∀ T ∈ cliqueTargets n 4, ¬Disjoint T r) : ¬ Defend r b true := by
  intro h
  obtain ⟨a,c,hu,_,_,_,hle,_⟩ :=
    meet (S := remaining r b) rfl h (force_avoidsPairs id rfl)
  have high : 4 ≤ score (r ∪ c) := by
    rw [← hc]
    exact blue_lower (Subset.trans hr subset_union_left)
  have low : score (b ∪ a) ≤ 3 := by
    apply score_of_blocked_targets (cliqueTargets_cover n 4)
    intro T ht hsub
    apply hh T ht
    apply disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp (hsub hx) with hb | ha
    · exact disjoint_left.mp hd hy hb
    · have hm : x ∈ remaining r b := by rw [← hu]; exact mem_union.mpr (Or.inl ha)
      exact (mem_sdiff.mp hm).2 (mem_union.mpr (Or.inl hy))
  exact (Nat.not_succ_le_self 3) (high.trans (hle.trans low))

def links : List ℕ → List (Cell n × ℕ)
  | y::k::l => (cell y,k) :: links l
  | _ => []

def correct (t : Rows n) (r b : Edges n) (p : Cell n × ℕ) : Bool :=
  let a := t[p.2]?.getD default
  decide (p.2 < t.size ∧ a.red = r ∧ a.blue = insert p.1 b)

def finalCheck (r b : Edges n) (m : ℕ) : Bool :=
  let U := blueSet n m
  decide (Disjoint r b ∧ U.card = 4 ∧ cliqueEdges U ⊆ r) &&
    (cliqueTargets n 4).all (fun T => decide (¬Disjoint T r))

def valid (t : Rows n) (a : Row n) : Bool :=
  let x : Cell n := cell (a.data.headD 0)
  let r := insert x a.red
  let l := a.data.drop 1
  decide (x ∈ remaining a.red a.blue) &&
    if a.leaf then finalCheck r a.blue (l.headD 0)
    else
      let ms : List (Cell n × ℕ) := links l
      let S := remaining r a.blue
      decide (S ≠ ∅ ∧ S ⊆ (ms.map Prod.fst).toFinset) && ms.all (correct t r a.blue)

def check (t : Rows n) (r b : Edges n) : Bool :=
  t.toList.any (fun a => decide (a.red = r ∧ a.blue = b)) && t.toList.all (valid t)

theorem row_sound {t : Rows n} (ok : ∀ a ∈ t.toList, valid t a = true)
    (a : Row n) (ha : a ∈ t.toList) : ¬ Defend a.red a.blue false := by
  generalize he : (remaining a.red a.blue).card = k
  induction k using Nat.strongRecOn generalizing a with
  | ind k ih =>
    have v := ok a ha
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
    obtain ⟨hx,h⟩ := v
    intro g
    have d := move_red hx g
    split at h
    · simp only [finalCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
      exact locked h.1.1 h.1.2.1 h.1.2.2 h.2 d
    · simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
      obtain ⟨y,hy,dy⟩ := blue_choice h.1.1 d
      obtain ⟨p,hp,hpy⟩ := List.mem_map.mp (List.mem_toFinset.mp (h.1.2 hy))
      subst y
      have okp := h.2 p hp
      simp only [correct,decide_eq_true_eq] at okp
      obtain ⟨hi,hr,hb⟩ := okp
      let z := t[p.2]?.getD default
      have hz : z ∈ t.toList := by
        have eq : z = t[p.2] := by simp [z,hi]
        rw [eq]
        exact Array.mem_toList_iff.mpr (Array.getElem_mem hi)
      apply ih _ ?_ z hz rfl
      · unfold z
        rwa [hr,hb]
      unfold z
      rw [hr,hb,after_blue,card_erase_of_mem hy,after_red,card_erase_of_mem hx,he]
      have := card_pos.mpr (show (remaining a.red a.blue).Nonempty from ⟨_,hx⟩)
      omega

theorem sound {t : Rows n} (h : check t r b = true) :
    FirstWins n 1 1 (fun R B => score B < score R) (remaining r b).card true r b := by
  simp only [check,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨a,ha,rfl,rfl⟩,ok⟩ := h
  exact Classical.byContradiction fun g => row_sound ok a ha ((defend_iff _ _ false).mpr g)

end Erdos778.Attack
