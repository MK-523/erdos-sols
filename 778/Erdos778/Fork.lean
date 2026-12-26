import Erdos778.Certificate

/-! # Immediate and two-move clique threats

Bob can spend a move creating a 4-clique if Alice's reply leaves
the scaled 5-clique potential below the blocking threshold. A fork
spends at most two moves, so the second reply costs at most twice
the maximum initial exposure. -/
namespace Erdos778
open Finset

section Exposure
variable {E : Type} [DecidableEq E]

/-- Maximum exposure over the free cells, or zero on an empty board. -/
def maxExposure (m : ℕ) (B S : Finset E) (L : List (Finset E)) : ℕ :=
  S.sup (exposure m B S L)

theorem exposure_le_max {m : ℕ} {B S : Finset E} {L : List (Finset E)} {x : E}
    (hx : x ∈ S) : exposure m B S L x ≤ maxExposure m B S L :=
  Finset.le_sup hx

private theorem exposure_cons (m : ℕ) (B S T : Finset E) (L : List (Finset E)) (x : E) :
    exposure m B S (T :: L) x =
      (if x ∈ T then targetWeight m B S T else 0) + exposure m B S L x := by
  simp only [exposure, List.map_cons, List.sum_cons]
  rfl

private theorem exposure_singleton (m : ℕ) (B S T : Finset E) (x : E) :
    exposure m B S [T] x ≤ targetWeight m B S T := by
  rw [exposure_cons]
  have h : exposure m B S [] x = 0 := by simp [exposure]
  rw [h, Nat.add_zero]
  split <;> omega

/-- A reply can at most double the weight of any surviving target.
Apply the one-round inequality to a singleton list of targets. -/
private theorem targetWeight_round_le (m : ℕ) (B S T : Finset E) (x y : E)
    (hx : x ∉ B) (hy : y ∈ S.erase x) :
    targetWeight m (insert y B) ((S.erase x).erase y) T ≤ 2 * targetWeight m B S T := by
  have h := potential_round m B S [T] x y hx hy
  simp only [potential,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at h
  have := exposure_singleton m B S T y
  omega

theorem exposure_round_le (m : ℕ) (B S : Finset E) (L : List (Finset E)) (x y z : E)
    (hx : x ∉ B) (hy : y ∈ S.erase x) :
    exposure m (insert y B) ((S.erase x).erase y) L z ≤ 2 * exposure m B S L z := by
  induction L with
  | nil => simp [exposure]
  | cons T L ih =>
    rw [exposure_cons, exposure_cons m B S]
    have := targetWeight_round_le m B S T x y hx hy
    split <;> omega

theorem maxExposure_round_le (m : ℕ) (B S : Finset E) (L : List (Finset E)) (x y : E)
    (hx : x ∉ B) (hy : y ∈ S.erase x) :
    maxExposure m (insert y B) ((S.erase x).erase y) L ≤ 2 * maxExposure m B S L := by
  apply Finset.sup_le_iff.mpr
  intro z hz
  have hzS : z ∈ S := (mem_erase.mp (mem_erase.mp hz).2).2
  exact (exposure_round_le m B S L x y z hx hy).trans
    (Nat.mul_le_mul_left 2 (exposure_le_max hzS))

theorem potential_round_le (m : ℕ) (B S : Finset E) (L : List (Finset E)) (x y : E)
    (hx : x ∉ B) (hy : y ∈ S.erase x) :
    potential m (insert y B) ((S.erase x).erase y) L ≤
      potential m B S L + maxExposure m B S L := by
  have h := potential_round m B S L x y hx hy
  have hmax : exposure m B S L y ≤ maxExposure m B S L := exposure_le_max (mem_erase.mp hy).2
  omega


private theorem targetWeight_red_le (m : ℕ) (B S T : Finset E) (y : E) (hy : y ∈ S) :
    targetWeight m (insert y B) (S.erase y) T ≤
      targetWeight m B S T + (if y ∈ T then targetWeight m B S T else 0) := by
  by_cases hnew : T ⊆ insert y B ∪ S.erase y
  · have hold : T ⊆ B ∪ S := by
      intro e he
      rcases mem_union.mp (hnew he) with h | h
      · rcases mem_insert.mp h with rfl | hb
        · exact mem_union.mpr (Or.inr hy)
        · exact mem_union.mpr (Or.inl hb)
      · exact mem_union.mpr (Or.inr (mem_erase.mp h).2)
    simp only [targetWeight, if_pos hold, if_pos hnew, inter_erase]
    by_cases hyT : y ∈ T
    · rw [if_pos hyT,card_erase_of_mem (mem_inter.mpr ⟨hyT,hy⟩),
        ← Nat.mul_two, ← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · have hyt : y ∉ T ∩ S := by simp [hyT]
      rw [if_neg hyT,erase_eq_of_notMem hyt,Nat.add_zero]
  · have hz : targetWeight m (insert y B) (S.erase y) T = 0 := if_neg hnew
    rw [hz]
    exact Nat.zero_le _

/-- Cost of one red move without a preceding blue block. -/
theorem potential_red_le (m : ℕ) (B S : Finset E) (L : List (Finset E)) (y : E)
    (hy : y ∈ S) :
    potential m (insert y B) (S.erase y) L ≤ potential m B S L + exposure m B S L y := by
  induction L with
  | nil => simp [potential,exposure]
  | cons T L ih =>
    rw [exposure_cons]
    have h := targetWeight_red_le m B S T y hy
    simp only [potential, List.map_cons, List.sum_cons] at ih ⊢
    omega

end Exposure

variable {n : ℕ} {r b : Finset (Edge n)} {x y z : Edge n}

private theorem legal_after_round (legal : r ∪ b ⊆ boardEdges n) (apart : Disjoint r b)
    (hx : x ∈ remaining r b) (hy : y ∈ remaining r (insert x b)) :
    insert y r ∪ insert x b ⊆ boardEdges n ∧ Disjoint (insert y r) (insert x b) := by
  rw [after_blue] at hy
  obtain ⟨hne,hy'⟩ := mem_erase.mp hy
  obtain ⟨hxB,hxU⟩ := mem_sdiff.mp hx
  obtain ⟨hyB,hyU⟩ := mem_sdiff.mp hy'
  simp only [mem_union, not_or] at hxU hyU
  constructor
  · intro e he
    rcases mem_union.mp he with h | h
    · rcases mem_insert.mp h with h | h
      · exact h.symm ▸ hyB
      · exact legal (mem_union.mpr (Or.inl h))
    · rcases mem_insert.mp h with h | h
      · exact h.symm ▸ hxB
      · exact legal (mem_union.mpr (Or.inr h))
  · exact disjoint_insert_left.mpr
      ⟨fun he => hyU.2 ((mem_insert.mp he).resolve_left hne),
       disjoint_insert_right.mpr ⟨hxU.1,apart⟩⟩

/-- In a defensive search, Alice's proposed move can be discharged
directly when its individual exposure fits in the remaining budget. -/
theorem red_reply_leaf (legal : r ∪ b ⊆ boardEdges n) (apart : Disjoint r b)
    (hx : x ∈ remaining r b) (hscore : 4 ≤ score b)
    (small : potential 10 r (remaining r b) (cliqueTargets n 5) +
      exposure 10 r (remaining r b) (cliqueTargets n 5) x < 2^10) :
    Defend (insert x r) b true := by
  obtain ⟨hxB,hxU⟩ := mem_sdiff.mp hx
  have legal' : insert x r ∪ b ⊆ boardEdges n := by
    rw [insert_union]
    exact insert_subset hxB legal
  have apart' : Disjoint (insert x r) b :=
    disjoint_insert_left.mpr ⟨fun h => hxU (mem_union.mpr (Or.inr h)),apart⟩
  apply (defend_iff _ _ _).mpr
  refine potential_leaf (k := 4) (m := 10) legal' apart' (cliqueTargets_cover n 5)
    ?_ (Or.inl hscore)
  rw [after_red]
  exact lt_of_le_of_lt (potential_red_le 10 r (remaining r b) (cliqueTargets n 5) x hx) small

/-- If Bob already has a 4-clique, the same one-gain test works
with Alice to move. This includes the terminal position. -/
theorem blue_four_leaf (legal : r ∪ b ⊆ boardEdges n) (apart : Disjoint r b)
    (hscore : 4 ≤ score b)
    (small : potential 10 r (remaining r b) (cliqueTargets n 5) +
      maxExposure 10 r (remaining r b) (cliqueTargets n 5) < 2^10) :
    Defend r b false := by
  apply all_red
  · intro x hx
    apply red_reply_leaf legal apart hx hscore
    exact lt_of_le_of_lt (Nat.add_le_add_left (exposure_le_max hx) _) small
  · intro hempty
    have hm : potential 10 r (remaining r b) (cliqueTargets n 5) < 2^10 := by omega
    have h : Defend r b true := by
      apply (defend_iff _ _ _).mpr
      exact potential_leaf (k := 4) legal apart (cliqueTargets_cover n 5) hm (Or.inl hscore)
    simpa only [Defend,hempty,card_empty,Force,union_empty] using h

/-- Bob completes a 4-clique immediately, then switches to defense.
The bound includes the cost of one arbitrary red reply. -/
theorem immediate_net_leaf (legal : r ∪ b ⊆ boardEdges n) (apart : Disjoint r b)
    (hx : x ∈ remaining r b) (hscore : 4 ≤ score (insert x b))
    (small : potential 10 r (remaining r b) (cliqueTargets n 5) -
      exposure 10 r (remaining r b) (cliqueTargets n 5) x +
      maxExposure 10 r (remaining r b) (cliqueTargets n 5) < 2^10) :
    Defend r b true := by
  refine one_blue hx (all_red ?_ ?_)
  · intro u hu
    obtain ⟨legal',apart'⟩ := legal_after_round legal apart hx hu
    apply (defend_iff _ _ _).mpr
    refine potential_leaf (k := 4) (m := 10) legal' apart' (cliqueTargets_cover n 5)
      ?_ (Or.inl hscore)
    have hxR : x ∉ r := fun h => (mem_sdiff.mp hx).2 (mem_union.mpr (Or.inl h))
    rw [after_blue] at hu
    rw [after_red, after_blue]
    have hcost := potential_round 10 r (remaining r b) (cliqueTargets n 5) x u hxR hu
    have hmax : exposure 10 r (remaining r b) (cliqueTargets n 5) u ≤
        maxExposure 10 r (remaining r b) (cliqueTargets n 5) :=
      exposure_le_max (mem_erase.mp hu).2
    omega
  · intro empty
    rw [after_blue] at empty
    have size : (remaining r b).card = 1 := by
      rw [← card_erase_add_one hx, empty, card_empty]
    have free : Disjoint (remaining r b) (r ∪ b) := disjoint_sdiff.symm
    have hmax : exposure 10 r (remaining r b) (cliqueTargets n 5) x ≤
        maxExposure 10 r (remaining r b) (cliqueTargets n 5) := exposure_le_max hx
    have low : potential 10 r (remaining r b) (cliqueTargets n 5) < 2^10 := by omega
    have h := potential_blocks size (disjoint_union_right.mp free).1 low
    rw [Force] at h
    obtain ⟨w,_,h'⟩ := h
    rw [Force] at h'
    change ∀ T ∈ cliqueTargets n 5, ¬ T ⊆ r ∪ ∅ at h'
    rw [union_empty] at h'
    exact (score_of_blocked_targets (k := 4) (cliqueTargets_cover n 5) h').trans hscore

/-- A convenient version using the unreduced initial potential. -/
theorem immediate_leaf (legal : r ∪ b ⊆ boardEdges n) (apart : Disjoint r b)
    (hx : x ∈ remaining r b) (hscore : 4 ≤ score (insert x b))
    (small : potential 10 r (remaining r b) (cliqueTargets n 5) +
      maxExposure 10 r (remaining r b) (cliqueTargets n 5) < 2^10) :
    Defend r b true := by
  apply immediate_net_leaf legal apart hx hscore
  omega

/-- Taking x gives Bob two distinct winning completions. Alice can take
at most one. The two red replies cost at most three initial exposures. -/
theorem fork_net_leaf (legal : r ∪ b ⊆ boardEdges n) (apart : Disjoint r b)
    (hx : x ∈ remaining r b) (hy : y ∈ remaining r b) (hz : z ∈ remaining r b)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hscoreXY : 4 ≤ score (insert y (insert x b)))
    (hscoreXZ : 4 ≤ score (insert z (insert x b)))
    (small : potential 10 r (remaining r b) (cliqueTargets n 5) -
      exposure 10 r (remaining r b) (cliqueTargets n 5) x +
      3 * maxExposure 10 r (remaining r b) (cliqueTargets n 5) < 2^10) :
    Defend r b true := by
  refine one_blue hx (all_red ?_ ?_)
  · intro u hu
    obtain ⟨legal',apart'⟩ := legal_after_round legal apart hx hu
    have hxR : x ∉ r := fun h => (mem_sdiff.mp hx).2 (mem_union.mpr (Or.inl h))
    rw [after_blue] at hu
    have fork : ∃ v ∈ remaining (insert u r) (insert x b),
        4 ≤ score (insert v (insert x b)) := by
      rw [after_red, after_blue]
      by_cases h : y = u
      · subst u
        exact ⟨z,mem_erase.mpr ⟨hyz.symm,mem_erase.mpr ⟨hxz.symm,hz⟩⟩,hscoreXZ⟩
      · exact ⟨y,mem_erase.mpr ⟨h,mem_erase.mpr ⟨hxy.symm,hy⟩⟩,hscoreXY⟩
    obtain ⟨v,hv,hscore⟩ := fork
    refine immediate_leaf legal' apart' hv hscore ?_
    rw [after_red, after_blue]
    have hmax : exposure 10 r (remaining r b) (cliqueTargets n 5) u ≤
        maxExposure 10 r (remaining r b) (cliqueTargets n 5) :=
      exposure_le_max (mem_erase.mp hu).2
    have h1 := potential_round 10 r (remaining r b) (cliqueTargets n 5) x u hxR hu
    have h2 := maxExposure_round_le 10 r (remaining r b) (cliqueTargets n 5) x u hxR hu
    omega
  · intro empty
    have hm : y ∈ remaining r (insert x b) := by
      rw [after_blue]
      exact mem_erase.mpr ⟨hxy.symm,hy⟩
    rw [empty] at hm
    exact False.elim (notMem_empty _ hm)

/-- The original potential plus three maximal red gains suffices. -/
theorem fork_leaf (legal : r ∪ b ⊆ boardEdges n) (apart : Disjoint r b)
    (hx : x ∈ remaining r b) (hy : y ∈ remaining r b) (hz : z ∈ remaining r b)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hscoreXY : 4 ≤ score (insert y (insert x b)))
    (hscoreXZ : 4 ≤ score (insert z (insert x b)))
    (small : potential 10 r (remaining r b) (cliqueTargets n 5) +
      3 * maxExposure 10 r (remaining r b) (cliqueTargets n 5) < 2^10) :
    Defend r b true := by
  apply fork_net_leaf legal apart hx hy hz hxy hxz hyz hscoreXY hscoreXZ
  omega

end Erdos778

