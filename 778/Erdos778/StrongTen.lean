import Batteries.Tactic.OpenPrivate
import Erdos778.Ten
import Erdos778.Openings

/-! # The joint guarantee in the ten-vertex certificates

The original checker is unchanged. At every accepted leaf Bob already
owns a four-clique. The potential argument guarantees that Alice never
owns a five-clique. We retain both inequalities throughout the proof
of the strategy table, including relabelings and the opening moves. -/
namespace Erdos778.Bits
open Finset

open private first_edge second_edge red_mask blue_mask two_red from Erdos778.Openings

private def Hold (r b : Finset (Edge 10)) (turn : Bool) : Prop :=
  Force (remaining r b).card turn (remaining r b)
    (fun u v => 4 ≤ score (b ∪ u) ∧ score (r ∪ v) ≤ 4)

section Position
variable {r b : Finset (Edge 10)} {turn : Bool} {x : Edge 10}

private theorem hold_perm (p : Equiv.Perm (Fin 10))
    (h : Hold (permute p r) (permute p b) turn) : Hold r b turn := by
  unfold Hold at *
  rw [remaining_perm,card_image_of_injective _ (Sym2.map.injective p.injective)] at h
  refine pull _ (Sym2.map.injective p.injective) ?_ h
  intro u v
  unfold permute
  rw [← image_union,← image_union,score_rename p,score_rename p]
  exact id

private theorem every_red (step : ∀ x ∈ remaining r b, Hold (insert x r) b true)
    (done : remaining r b = ∅ → 4 ≤ score b ∧ score r ≤ 4) : Hold r b false := by
  unfold Hold
  generalize hs : (remaining r b).card = k
  cases k with
  | zero =>
    rw [Force,union_empty,union_empty]
    exact done (card_eq_zero.mp hs)
  | succ k =>
    rw [Force]
    intro x hx
    have g := step x hx
    unfold Hold at g
    rw [after_red,card_erase_of_mem hx,hs,Nat.add_sub_cancel] at g
    change Force k true ((remaining r b).erase x)
      (fun u v => 4 ≤ score (b ∪ u) ∧ score (r ∪ insert x v) ≤ 4)
    simpa only [union_insert,insert_union] using g

private theorem some_blue (hx : x ∈ remaining r b) (h : Hold r (insert x b) false) :
    Hold r b true := by
  unfold Hold at *
  rw [after_blue] at h
  rw [← card_erase_add_one hx,Force]
  refine ⟨x,hx,?_⟩
  change Force ((remaining r b).erase x).card false ((remaining r b).erase x)
    (fun u v => 4 ≤ score (b ∪ insert x u) ∧ score (r ∪ v) ≤ 4)
  simpa only [union_insert,insert_union] using h

/-- Bob already has the required clique. The blocking strategy never
needs to increase his own score. -/
private theorem low (four : 4 ≤ score b)
    (small : potential 10 r (remaining r b) (cliqueTargets 10 5) < 2^10) : Hold r b true := by
  have free : Disjoint (remaining r b) (r ∪ b) := disjoint_sdiff.symm
  unfold Hold
  refine adapt rfl ?_ (potential_blocks rfl (disjoint_union_right.mp free).1 small)
  intro blue red _ _ blocked
  exact ⟨four.trans (score_mono subset_union_left),
    score_of_blocked_targets (k := 4) (cliqueTargets_cover 10 5) blocked⟩

private theorem low_after_red (hx : x ∈ remaining r b) (four : 4 ≤ score b)
    (small : potential 10 r (remaining r b) (cliqueTargets 10 5) +
      exposure 10 r (remaining r b) (cliqueTargets 10 5) x < 2^10) :
    Hold (insert x r) b true := by
  apply low four
  rw [after_red]
  exact lt_of_le_of_lt (potential_red_le 10 r (remaining r b) (cliqueTargets 10 5) x hx) small

private theorem low_all (four : 4 ≤ score b)
    (small : potential 10 r (remaining r b) (cliqueTargets 10 5) +
      maxExposure 10 r (remaining r b) (cliqueTargets 10 5) < 2^10) :
    Hold r b false := by
  apply every_red
  · intro x hx
    apply low_after_red hx four
    exact lt_of_le_of_lt (Nat.add_le_add_left (exposure_le_max hx) _) small
  · intro empty
    have h := low (r := r) four (by omega)
    simpa only [Hold,empty,card_empty,Force,union_empty] using h

end Position

/- The move checks and induction below follow Board, Guard and Ten
with the stronger terminal goal. All decoded data are the same. -/

private theorem hold_red {r b : ℕ} (alive : ∃ i, free r b i = true)
    (hs : ∀ i, free r b i = true → Hold (decode (claim r i)) (decode b) true) :
    Hold (decode r) (decode b) false := by
  apply every_red
  · intro e he
    obtain ⟨i,hi,rfl⟩ := exists_cell (mem_sdiff.mp he).1
    simpa only [decode_claim r hi] using hs i (free_iff.mpr ⟨hi,he⟩)
  · intro hempty
    obtain ⟨i,hi⟩ := alive
    exact False.elim (notMem_empty _ (hempty ▸ (free_iff.mp hi).2 : cell i ∈ (∅ : Finset (Edge 10))))

private theorem hold_blue {r b i : ℕ} (hi : free r b i = true)
    (h : Hold (decode r) (decode (claim b i)) false) :
    Hold (decode r) (decode b) true := by
  rw [decode_claim _ (free_iff.mp hi).1] at h
  exact some_blue (free_iff.mp hi).2 h

private theorem hold_guard {k r b : ℕ} (hd : Disjoint (decode r) (decode b))
    (four : 4 ≤ score (decode b)) (h : guard5 k r b = true) :
    Hold (decode r) (decode b) false := by
  induction k generalizing r b with
  | zero => simp [guard5] at h
  | succ k ih =>
    rw [guard5] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq,Bool.and_eq_true,List.all_eq_true] at h
    rcases h with small | ⟨live,branch⟩
    · apply low_all four
      rw [stats_potential hd] at small
      have g := maxExposure_le_gain hd
      omega
    apply hold_red (alive_sound live)
    intro i hi
    obtain ⟨lt,mem⟩ := free_iff.mp hi
    rcases branch i (List.mem_range.mpr lt) with (bad|low)|⟨hj,hrec⟩
    · simp [hi] at bad
    · rw [decode_claim _ lt]
      apply low_after_red mem four
      rw [stats_potential hd,stats_exposure hd lt mem] at low
      exact low
    · apply hold_blue hj
      apply ih (blue_apart (red_apart hd hi) hj) _ hrec
      rw [decode_claim _ (free_iff.mp hj).1]
      exact four.trans (score_mono (subset_insert ..))

private theorem hold_finish {r b j : ℕ} (hd : Disjoint (decode r) (decode b))
    (h : finish r b j = true) : Hold (decode r) (decode b) false := by
  rw [finish,Bool.and_eq_true] at h
  obtain ⟨g,q⟩ := h
  exact hold_guard hd (hasFour_sound g) q

private def PriorRows (a : ByteArray) (m : ℕ) : Prop :=
  ∀ j r b, atRow a j r b = true → size r b < m → Hold (decode r) (decode b) false

private theorem hold_follow {a : ByteArray} {j p r b m : ℕ} (ih : PriorRows a m)
    (hd : Disjoint (decode r) (decode b)) (sm : size r b < m)
    (h : follow a j p r b = true) : Hold (decode r) (decode b) false := by
  unfold follow at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hp,hh⟩ := h
  obtain ⟨π,hπ⟩ := relabel_spec p hp
  apply hold_perm π
  rw [←hπ,←hπ]
  dsimp only at hh
  split at hh
  · exact ih _ _ _ hh (by rwa [size_perm _ _ _ hp])
  · exact hold_finish (perm_legal hp hd) hh

private theorem hold_answer {a : ByteArray} {pos aux r b m : ℕ} (ih : PriorRows a m)
    (hd : Disjoint (decode r) (decode b)) (sm : size r b < m)
    (h : answer a pos aux r b = true) : Hold (decode r) (decode b) true := by
  unfold answer at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hx,hh⟩ := h
  apply hold_blue hx
  have g := blue_apart hd hx
  split at hh
  · exact hold_finish g hh
  · refine hold_follow ih g ?_ hh
    unfold size at sm ⊢
    rw [decode_claim _ (free_iff.mp hx).1,after_blue,card_erase_of_mem (free_iff.mp hx).2]
    omega

private theorem hold_rows {a : ByteArray} (h : ∀ j < count a, verifyRow a j = true)
    (j r b : ℕ) (hj : atRow a j r b = true) : Hold (decode r) (decode b) false := by
  generalize hm : size r b = m
  induction m using Nat.strongRecOn generalizing j r b with
  | ind m ih =>
    have low : PriorRows a m := fun j r b g hlt => ih _ hlt j r b g rfl
    simp only [atRow,Bool.and_eq_true,decide_eq_true_eq] at hj
    obtain ⟨⟨lt,rfl⟩,rfl⟩ := hj
    have v := h j lt
    simp only [verifyRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true] at v
    obtain ⟨⟨dis,live⟩,ok⟩ := v
    apply hold_red (alive_sound live)
    intro i hi
    obtain ⟨hlt,mem⟩ := free_iff.mp hi
    rcases ok i (List.mem_range.mpr hlt) with no | yes
    · simp [hi] at no
    apply hold_answer low (red_apart (apart_of_test dis) hi) _ yes
    unfold size at hm ⊢
    rw [decode_claim _ hlt,after_red,card_erase_of_mem mem]
    have := card_pos.mpr (show (remaining (decode (reds a j)) (decode (blues a j))).Nonempty
      from ⟨cell i,mem⟩)
    omega

private theorem hold_opening {a : ByteArray} {r b : ℕ} (h : verifyOpening a r b = true) :
    Hold (decode r) (decode b) true := by
  simp only [verifyOpening,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨hx,hp⟩,hr⟩,ok⟩ := h
  apply hold_blue hx
  obtain ⟨π,hπ⟩ := relabel_spec _ hp
  apply hold_perm π
  rw [←hπ,←hπ]
  exact hold_rows ok _ _ _ hr

private theorem hold_start
    (h02 : Hold (decode (1 ||| (1 <<< 1))) (decode 32) true)
    (h04 : Hold (decode (1 ||| (1 <<< 6))) (decode 32) true)
    (h24 : Hold (decode (1 ||| (1 <<< 8))) (decode 32) true)
    (h45 : Hold (decode (1 ||| (1 <<< 14))) (decode 32) true) :
    Hold ∅ ∅ false := by
  rw [two_red (i := 1) (by decide), blue_mask] at h02
  rw [two_red (i := 6) (by decide), blue_mask] at h04
  rw [two_red (i := 8) (by decide), blue_mask] at h24
  rw [two_red (i := 14) (by decide), blue_mask] at h45
  have h23 : Hold (decode 1) (decode 32) false := by
    apply hold_red ⟨1,by decide⟩
    intro i hi
    obtain ⟨hlt,hfree⟩ := free_iff.mp hi
    have h := (mem_sdiff.mp hfree).2
    rw [red_mask, blue_mask, mem_union, mem_singleton, mem_singleton] at h
    obtain ⟨p,h0,h5,g⟩ := second_edge (cell i) (cell_mem hlt)
      (fun e => h (Or.inl e)) (fun e => h (Or.inr e))
    apply hold_perm p
    rw [decode_claim 1 hlt, red_mask, blue_mask]
    simp only [permute, image_insert, image_singleton, h0, h5]
    rcases g with g | g | g | g
    · rw [g]
      exact h02
    · rw [g]
      exact h04
    · rw [g]
      exact h24
    · rw [g]
      exact h45
  have h01 : Hold (decode 1) (decode 0) true :=
    hold_blue (i := 5) (by decide) h23
  rw [← decode_empty]
  apply hold_red ⟨0,by decide⟩
  intro i hi
  have hlt := (free_iff.mp hi).1
  obtain ⟨p,hp⟩ := first_edge (cell i) (cell_mem hlt)
  apply hold_perm p
  rw [decode_claim 0 hlt, decode_empty]
  rw [red_mask, decode_empty] at h01
  simpa [permute, hp] using h01

/-- On K₁₀, these four accepted certificates guarantee, with a single
second-player strategy, a blue four-clique and no red five-clique. -/
theorem strong_ten {a02 a04 a24 a45 : ByteArray}
    (h02 : verifyOpening a02 (1 ||| (1 <<< 1)) 32 = true)
    (h04 : verifyOpening a04 (1 ||| (1 <<< 6)) 32 = true)
    (h24 : verifyOpening a24 (1 ||| (1 <<< 8)) 32 = true)
    (h45 : verifyOpening a45 (1 ||| (1 <<< 14)) 32 = true) :
    Force (boardEdges 10).card false (boardEdges 10)
      (fun b r => 4 ≤ score b ∧ score r ≤ 4) := by
  have s02 := hold_opening (a := a02) (r := 1 ||| (1 <<< 1)) (b := 32) h02
  have s04 := hold_opening (a := a04) (r := 1 ||| (1 <<< 6)) (b := 32) h04
  have s24 := hold_opening (a := a24) (r := 1 ||| (1 <<< 8)) (b := 32) h24
  have s45 := hold_opening (a := a45) (r := 1 ||| (1 <<< 14)) (b := 32) h45
  have h := hold_start s02 s04 s24 s45
  simpa only [Hold,remaining,empty_union,sdiff_empty] using h

end Erdos778.Bits
