import SimpleInstance
import Certificate

/-!
# Accumulating first-digit contributions from the prime bands

The forty-one disjoint bands with indices from 5 through 45 all lie
inside the base and avoid the excluded set. A lower bound of three
quarters of H(u) on each band yields a total of at least 30 H(u).
-/
noncomputable section
namespace E1189.Simple
open Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 2400000
variable {u p r : ℕ}

theorem band_base (h : Huge u) (a : Choice u) (lo : 5 ≤ r)
    (hi : r ≤ 45) (hp : p ∈ band u r) :
    p ∈ SimpleBase.ns a.E (u^46) := by
  obtain ⟨pr,gt,le⟩ := mem_band.mp hp
  have large := (Nat.pow_le_pow_right h.pos lo).trans_lt gt
  exact SimpleBase.mem_ns.mpr ⟨pr,le.trans (Nat.pow_le_pow_right h.pos (by omega)),
    fun ep => large.not_ge (a.E_small _ ep)⟩

private theorem first_eq_sum (f : ℕ → ℕ → Finset ℕ) {ps : List ℕ} (ok : ps.Nodup) :
    Digits.first f ps = ∑ p ∈ ps.toFinset, reciprocal (f p 0) / (p:ℚ) := by
  induction ps with
  | nil => simp [Digits.first]
  | cons p ps ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp ok
    rw [Digits.first,ih tail,List.toFinset_cons,sum_insert (by simpa using fresh),add_comm]

private theorem bands_disjoint (h : Huge u) :
    (↑(Icc 5 45) : Set ℕ).PairwiseDisjoint (band u) := by
  have sep {i j p : ℕ} (lt : i < j) (hi : p ∈ band u i) (hj : p ∈ band u j) : False :=
    (mem_band.mp hj).2.1.not_ge
      ((mem_band.mp hi).2.2.trans (Nat.pow_le_pow_right h.pos lt))
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro p hi hj
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact sep lt hi hj
  · exact sep gt hj hi

theorem mass_sum (h : Huge u) (a : Choice u)
    (each : ∀ r, 5 ≤ r → r ≤ 45 → (3/4:ℚ) * harmonic u ≤
      ∑ p ∈ band u r, reciprocal (Digits.prefixSet (SimpleBase.expo (u^46))
        (SimpleBase.ns a.E (u^46)) p) / (p:ℚ)) :
    30 * harmonic u ≤ Digits.baseline (SimpleBase.expo (u^46)) (SimpleBase.ns a.E (u^46)) := by
  let B := SimpleBase.ns a.E (u^46)
  let f := fun p => reciprocal (Digits.prefixSet (SimpleBase.expo (u^46)) B p) / (p:ℚ)
  have incl : (Icc 5 45).biUnion (band u) ⊆ B.toFinset := by
    intro p hp
    obtain ⟨r,hr,inr⟩ := mem_biUnion.mp hp
    obtain ⟨lo,hi⟩ := mem_Icc.mp hr
    exact List.mem_toFinset.mpr (band_base h a lo hi inr)
  have sub : ∑ p ∈ (Icc 5 45).biUnion (band u), f p ≤ ∑ p ∈ B.toFinset, f p :=
    sum_le_sum_of_subset_of_nonneg incl (fun p _ _ =>
      div_nonneg (Digits.nonnegative _) (Nat.cast_nonneg _))
  rw [sum_biUnion (bands_disjoint h)] at sub
  have ge : (∑ _r ∈ Icc 5 45, (3/4:ℚ) * harmonic u) ≤ ∑ p ∈ B.toFinset, f p := by
    apply le_trans _ sub
    apply sum_le_sum
    intro r hr
    obtain ⟨lo,hi⟩ := mem_Icc.mp hr
    exact each r lo hi
  rw [sum_const,Nat.card_Icc,nsmul_eq_mul] at ge
  rw [Digits.baseline,first_eq_sum _ (SimpleBase.order _ _).nodup]
  have nonneg : 0 ≤ harmonic u := by
    unfold harmonic
    exact sum_nonneg (fun _ _ =>
      div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg _) zero_le_one))
  change 30 * harmonic u ≤ ∑ p ∈ B.toFinset, f p
  change (↑(41 : ℕ) : ℚ) * (3/4 * harmonic u) ≤ _ at ge
  push_cast at ge
  linarith

#print axioms band_base
#print axioms mass_sum
end E1189.Simple
