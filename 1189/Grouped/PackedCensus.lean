import Typical1189
import SparseSplit
import SparseHistogram
import SampleSize

/-! Only visit records realized by a packed description. A representative
is allowed to have a different description from the one that generated
its record. No feasibility tests occur in generating the records. -/

noncomputable section
namespace E1189.Grouped
open Finset Expanded ArithmeticGap BlockCount Filter Real Topology
open scoped Classical
set_option maxHeartbeats 1400000

def packedInput (V : Finset ℕ) (n : ℕ) :=
  ((PackedFamily.raw n).image PackedFamily.decode).filter fun S =>
    S ⊆ V ∧ S.card = n

lemma packed_sub (V : Finset ℕ) (n : ℕ) : packedInput V n ⊆ V.powersetCard n :=
  fun _ hs => mem_powersetCard.mpr (mem_filter.mp hs).2

lemma packed_support {V : Finset ℕ} (hv : Valid V) (n : ℕ) :
    ∀ S ∈ V.powersetCard n, score S ≠ 0 → S ∈ packedInput V n := by
  intro S hs h
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hs
  have irr : Irred S := by
    by_contra hi
    exact h ((score_eq (fun d hd => hv d (sub hd))).trans (if_neg hi))
  exact mem_filter.mpr ⟨mem_image.mpr (PackedFamily.mem irr card),sub,card⟩

def run (V : Finset ℕ) (n : ℕ) : ℕ :=
  let X := fixed (upper V n) V
  let Y := moving (upper V n) V
  let F := packedInput V n
  ∑ L ∈ cores F X, sparseCensus Y (key (upper V n) (lower V n) (floorSize n) L)
    (tails F X L) (fun S => score (L ∪ S))

def evaluations (V : Finset ℕ) (n : ℕ) : ℕ :=
  let X := fixed (upper V n) V
  let Y := moving (upper V n) V
  let F := packedInput V n
  ∑ L ∈ cores F X, ((tails F X L).image
    (record Y (key (upper V n) (lower V n) (floorSize n) L))).card

theorem run_eq {V : Finset ℕ} (hv : Valid V) (n : ℕ) :
    run V n = countOn V n := by
  let A := upper V n
  let B := lower V n
  let X := fixed A V
  let Y := moving A V
  let F := packedInput V n
  have sub : F ⊆ V.powersetCard n := packed_sub V n
  have ho := packed_support hv n
  have dis : Disjoint X Y := separate (A:=A) (V:=V) (Subset.refl _) (Subset.refl _)
  have eq : X ∪ Y = V := partition A V
  have hsum : (∑ S ∈ V.powersetCard n, score S) = countOn V n := by
    rw [countOn_eq hv]
    have hc : ((V.powersetCard n).filter Irred).card = ∑ _S ∈ (V.powersetCard n).filter Irred, (1:ℕ) := by simp
    rw [hc,sum_filter]
    exact sum_congr rfl fun S h => score_eq (fun d hd => hv d ((mem_powersetCard.mp h).1 hd))
  rw [← hsum,← split_sparse dis eq sub score ho]
  apply sum_congr rfl
  intro L hl
  obtain ⟨hL,le⟩ := core_mem sub hl
  apply sparseCensus_eq _ _ _ _ _ (tails_sub eq sub)
  · intro S hs hw
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
    apply tails_mem dis hL hs
    apply ho _ (mem_powersetCard.mpr ⟨sub_rows hL hs,?_⟩) hw
    rw [card_union_of_disjoint (separate hL hs),hc,Nat.add_sub_of_le le]
  intro S hs T ht f hf
  obtain ⟨hs,cs⟩ := mem_powersetCard.mp hs
  have ht := (mem_powersetCard.mp ht).1
  have hi := invariant (setup hv n) hL hs ht
    (by rw [cs,Nat.add_sub_of_le le]; exact scale n) f hf
  rw [score_eq (fun d hd => hv d (sub_rows hL hs hd)),
    score_eq (fun d hd => hv d (sub_rows hL ht hd)),hi]

theorem eval_raw (V : Finset ℕ) (n : ℕ) : evaluations V n ≤ (PackedFamily.raw n).card := by
  let F := packedInput V n
  let X := fixed (upper V n) V
  calc
    _ ≤ ∑ L ∈ cores F X, (tails F X L).card := sum_le_sum fun _ _ => card_image_le
    _ ≤ F.card := tails_bound F X
    _ ≤ _ := (card_filter_le _ _).trans card_image_le

theorem eval_upper (V : Finset ℕ) {n : ℕ} (hn : 10 ≤ n) :
    (evaluations V n : ℝ) ≤ (Results.I n : ℝ) * exp (53 * n * (log n)^2) :=
  (Nat.cast_le.mpr (eval_raw V n)).trans (PackedFamily.bound hn)

theorem packed_all (n : ℕ) : run (domain (Hyper.periods n)) n = Results.I n :=
  (run_eq (valid_domain _) n).trans (exact_all n)

theorem packed_typical (n : ℕ) : run (typical n) n = deterministic n :=
  run_eq (valid_typical n) n

#print axioms run_eq
#print axioms eval_upper
#print axioms packed_all
#print axioms packed_typical
end E1189.Grouped

