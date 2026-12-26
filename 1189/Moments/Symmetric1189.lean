import Structure1189

/-!
# Rational elementary symmetric coefficients

The recurrence multiplies by one linear factor at a time. Keeping degrees
zero through k in a table suffices for the requested coefficient.
-/

namespace E1189.Moments
open Finset

private def coeffs (w : ℕ → ℚ) : List ℕ → ℕ → ℚ
  | [], k => if k = 0 then 1 else 0
  | _ :: _, 0 => 1
  | d :: ds, k+1 => coeffs w ds (k+1) + w d * coeffs w ds k

/-- Coefficient of t^k in the product of the factors 1 + w(d)t. -/
def elem (V : Finset ℕ) (w : ℕ → ℚ) (k : ℕ) : ℚ :=
  coeffs w (V.sort (· ≤ ·)) k

private theorem coeffs_eq (w : ℕ → ℚ) (ds : List ℕ) (hn : ds.Nodup) (k : ℕ) :
    coeffs w ds k = ∑ S ∈ ds.toFinset.powersetCard k, ∏ d ∈ S, w d := by
  induction ds generalizing k with
  | nil =>
    cases k with
    | zero => simp [coeffs]
    | succ k => simp [coeffs, (powersetCard_eq_empty (s := (∅:Finset ℕ)) (n := k+1)).mpr (by simp)]
  | cons d ds ih =>
    obtain ⟨h,hn⟩ := List.nodup_cons.mp hn
    have hd : d ∉ ds.toFinset := by simpa
    cases k with
    | zero => simp [coeffs]
    | succ k =>
      have notmem : ∀ S ∈ ds.toFinset.powersetCard k, d ∉ S :=
        fun S hS h' => hd ((mem_powersetCard.mp hS).1 h')
      have dis : Disjoint (ds.toFinset.powersetCard (k+1))
          ((ds.toFinset.powersetCard k).image (insert d)) := by
        rw [disjoint_left]
        rintro S hS hT
        obtain ⟨T,_,rfl⟩ := mem_image.mp hT
        exact hd ((mem_powersetCard.mp hS).1 (mem_insert_self _ _))
      have inj : Set.InjOn (insert d) (↑(ds.toFinset.powersetCard k) : Set (Finset ℕ)) := by
        intro V hV W hW he
        simpa [notmem V hV, notmem W hW] using congrArg (fun T : Finset ℕ => T.erase d) he
      rw [coeffs, ih hn, ih hn, List.toFinset_cons, powersetCard_succ_insert hd, sum_union dis,
          sum_image inj, mul_sum]
      congr 1
      exact sum_congr rfl fun S hS => (prod_insert (f:=w) (notmem S hS)).symm

theorem elem_eq (V : Finset ℕ) (w : ℕ → ℚ) (k : ℕ) :
    elem V w k = ∑ S ∈ V.powersetCard k, ∏ d ∈ S, w d := by
  rw [elem, coeffs_eq w _ (sort_nodup _ _), sort_toFinset]

#print axioms elem_eq
end E1189.Moments
