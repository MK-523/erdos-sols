import Erdos778.Board
import Erdos778.FastWeights

namespace Erdos778.Bits
open Finset

def positions : List ℕ := List.range 45

def alive (r b : ℕ) := positions.any (free r b)

theorem alive_sound {r b : ℕ} (h : alive r b = true) : ∃ i, free r b i = true := by
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  exact ⟨i,hi⟩

def best (g : Array ℕ) : ℕ :=
  positions.foldl (fun k j => if g[k]?.getD 0 < g[j]?.getD 0 then j else k) 0

/-- Alice to move once Bob has his K4. -/
def guard5 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k+1, r, b =>
    let w := stats r b
    decide (w.1 + maxGain w.2 < 1024) ||
    (alive r b && positions.all fun i =>
      !free r b i || decide (w.1 + w.2[i]?.getD 0 < 1024) ||
      let a := claim r i
      let j := best (stats a b).2
      free a b j && guard5 k a (claim b j))

theorem guard5_sound {k r b : ℕ} (hd : Disjoint (decode r) (decode b))
    (four : 4 ≤ score (decode b)) (h : guard5 k r b = true) :
    Defend (decode r) (decode b) false := by
  induction k generalizing r b with
  | zero => simp [guard5] at h
  | succ k ih =>
    rw [guard5] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq,Bool.and_eq_true,List.all_eq_true] at h
    rcases h with small | ⟨live,branch⟩
    · apply blue_four_leaf (board_legal _ _) hd four
      rw [stats_potential hd] at small
      have g := maxExposure_le_gain hd
      omega
    apply red_all (alive_sound live)
    intro i hi
    obtain ⟨lt,mem⟩ := free_iff.mp hi
    rcases branch i (List.mem_range.mpr lt) with (bad|low)|⟨hj,hrec⟩
    · simp [hi] at bad
    · rw [decode_claim _ lt]
      apply red_reply_leaf (board_legal _ _) hd mem four
      rw [stats_potential hd,stats_exposure hd lt mem] at low
      exact low
    · apply blue_one hj
      apply ih (blue_apart (red_apart hd hi) hj) _ hrec
      rw [decode_claim _ (free_iff.mp hj).1]
      exact four.trans (score_mono (subset_insert ..))

end Erdos778.Bits

