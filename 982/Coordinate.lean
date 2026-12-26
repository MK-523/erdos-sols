import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős 982 under two coordinate inequalities

For a finite subset of the Euclidean plane, assume that the absolute vertical
coordinate decreases weakly and the squared radius increases weakly with the
absolute horizontal coordinate. Every point maximizing the latter coordinate
has at most two other points at each distance, hence at least half the number
of points, rounded down, in distinct positive distances. Convexity is unnecessary.
-/

namespace Erdos982.Coordinate

abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- Both inequalities are imposed also when the absolute abscissae agree. -/
def Criterion (S : Finset Point) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, |a 0| ≤ |b 0| →
    |b 1| ≤ |a 1| ∧ a 0 ^ 2 + a 1 ^ 2 ≤ b 0 ^ 2 + b 1 ^ 2

/-- The two half-planes are separated at zero, with the axis in the upper one. -/
private lemma vertical {T U V : ℝ} (hu : |T| ≤ |U|) (hv : |T| ≤ |V|)
    (hside : 0 ≤ U ↔ 0 ≤ V) (hUV : |V| ≤ |U|) :
    |2 * T * (V - U)| ≤ U ^ 2 - V ^ 2 := by
  have hsum : 2 * |T| ≤ |U + V| := by
    by_cases h : 0 ≤ U
    · have k := hside.mp h
      rw [abs_of_nonneg (add_nonneg h k)]
      rw [abs_of_nonneg h] at hu
      rw [abs_of_nonneg k] at hv
      linarith
    · have k := lt_of_not_ge (mt hside.mpr h)
      have h' := lt_of_not_ge h
      rw [abs_of_neg (add_neg h' k)]
      rw [abs_of_neg h'] at hu
      rw [abs_of_neg k] at hv
      linarith
  calc
    |2 * T * (V - U)| = 2 * |T| * |V - U| := by
      rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    _ ≤ |U + V| * |V - U| := mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
    _ = U ^ 2 - V ^ 2 := by
      rw [← abs_mul, show (U + V) * (V - U) = -(U ^ 2 - V ^ 2) by ring,
        abs_neg, abs_of_nonneg (sub_nonneg.mpr (sq_le_sq.mpr hUV))]

/-- With the targets ordered by absolute abscissa, a tie in one half-plane
forces equality of their horizontal coordinates. The pin may have either sign. -/
private lemma horizontal {C T u U v V : ℝ}
    (hu : |u| ≤ |C|) (hv : |v| ≤ |C|) (htu : |T| ≤ |U|) (htv : |T| ≤ |V|)
    (hside : 0 ≤ U ↔ 0 ≤ V) (hUV : |V| ≤ |U|)
    (hn : u ^ 2 + U ^ 2 ≤ v ^ 2 + V ^ 2)
    (hd : (C - u) ^ 2 + (T - U) ^ 2 = (C - v) ^ 2 + (T - V) ^ 2) :
    u = v := by
  have he : 2 * C * (v - u) =
      (v ^ 2 + V ^ 2 - (u ^ 2 + U ^ 2)) - 2 * T * (V - U) := by linarith
  have hbound : 2 * |C| * |v - u| ≤ |v + u| * |v - u| := by
    calc
      2 * |C| * |v - u| = |2 * C * (v - u)| := by
        rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      _ = |(v ^ 2 + V ^ 2 - (u ^ 2 + U ^ 2)) - 2 * T * (V - U)| := by rw [he]
      _ ≤ |v ^ 2 + V ^ 2 - (u ^ 2 + U ^ 2)| + |2 * T * (V - U)| :=
        abs_sub _ _
      _ ≤ (v ^ 2 + V ^ 2 - (u ^ 2 + U ^ 2)) + (U ^ 2 - V ^ 2) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hn)]
        exact add_le_add le_rfl (vertical htu htv hside hUV)
      _ = (v + u) * (v - u) := by ring
      _ ≤ |v + u| * |v - u| := by rw [← abs_mul]; exact le_abs_self _
  by_contra hne
  have hsum : |v + u| < 2 * |C| := by
    obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
    obtain ⟨hv₁, hv₂⟩ := abs_le.mp hv
    rw [abs_lt]
    rcases lt_or_gt_of_ne hne with h | h <;> constructor <;> linarith
  exact (not_lt.mpr hbound)
    (mul_lt_mul_of_pos_right hsum (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))))

variable {S : Finset Point} {p : Point}

/-- Distances to targets in either one of the two half-planes are injective. -/
theorem same_side (hs : Criterion S) (hp : p ∈ S)
    (hmax : ∀ a ∈ S, |a 0| ≤ |p 0|) {a b : Point} (ha : a ∈ S) (hb : b ∈ S)
    (hside : 0 ≤ a 1 ↔ 0 ≤ b 1) (hd : dist p a = dist p b) : a = b := by
  have hd2 := congrArg (fun z : ℝ => z ^ 2) hd
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs] at hd2
  have ma := hmax a ha
  have mb := hmax b hb
  have ta := (hs a ha p hp ma).1
  have tb := (hs b hb p hp mb).1
  have h0 : a 0 = b 0 := by
    rcases le_total |a 0| |b 0| with h | h
    · obtain ⟨h1, h2⟩ := hs a ha b hb h
      exact horizontal ma mb ta tb hside h1 h2 hd2
    · obtain ⟨h1, h2⟩ := hs b hb a ha h
      exact (horizontal mb ma tb ta hside.symm h1 h2 hd2.symm).symm
  have hab := congrArg abs h0
  have h1 := le_antisymm (hs b hb a ha hab.ge).1 (hs a ha b hb hab.le).1
  apply PiLp.ext
  refine Fin.forall_fin_two.mpr ⟨h0, ?_⟩
  by_cases h : 0 ≤ a 1
  · rwa [abs_of_nonneg h, abs_of_nonneg (hside.mp h)] at h1
  · rw [abs_of_neg (lt_of_not_ge h), abs_of_neg (lt_of_not_ge (mt hside.mpr h))] at h1
    exact neg_inj.mp h1

open scoped Classical

/-- No radius about a pin of maximal absolute abscissa occurs more than twice. -/
theorem multiplicity_le_two (hs : Criterion S) (hp : p ∈ S)
    (hmax : ∀ a ∈ S, |a 0| ≤ |p 0|) (r : ℝ) :
    ((S.erase p).filter (fun z => dist p z = r)).card ≤ 2 := by
  let T := (S.erase p).filter (fun z => dist p z = r)
  have h : T.card ≤ (Finset.univ : Finset Bool).card := by
    apply Finset.card_le_card_of_injOn (fun z : Point => decide (0 ≤ z 1))
    · intro z _
      exact Finset.mem_univ _
    · intro a ha b hb he
      obtain ⟨ha', hda⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb', hdb⟩ := Finset.mem_filter.mp hb
      have hsides : 0 ≤ a 1 ↔ 0 ≤ b 1 := by simpa using he
      exact same_side hs hp hmax (Finset.mem_erase.mp ha').2
        (Finset.mem_erase.mp hb').2 hsides (hda.trans hdb.symm)
  simpa [T] using h

/-- The cardinality is taken on the actual Euclidean distances, excluding the pin. -/
theorem at_maximum (hs : Criterion S) (hp : p ∈ S)
    (hmax : ∀ a ∈ S, |a 0| ≤ |p 0|) :
    S.card / 2 ≤ ((S.erase p).image (dist p)).card := by
  have h : (S.erase p).card ≤ 2 * ((S.erase p).image (dist p)).card :=
    Finset.card_le_mul_card_image_of_maps_to (f := dist p)
      (fun z hz => Finset.mem_image_of_mem _ hz) 2
      (fun r _ => multiplicity_le_two hs hp hmax r)
  rw [Finset.card_erase_of_mem hp] at h
  omega

/-- The coordinate criterion implies the sharp bound at some point of any nonempty sample. -/
theorem exists_pin (hs : Criterion S) (hne : S.Nonempty) :
    ∃ p ∈ S, S.card / 2 ≤ ((S.erase p).image (dist p)).card := by
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image (fun a => |a 0|) hne
  exact ⟨p, hp, at_maximum hs hp hmax⟩

#print axioms Erdos982.Coordinate.multiplicity_le_two
#print axioms Erdos982.Coordinate.at_maximum
#print axioms Erdos982.Coordinate.exists_pin

end Erdos982.Coordinate
