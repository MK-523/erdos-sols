import TenFeed
import Narrow
noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 5000
set_option linter.unusedSectionVars false
variable {u s k x : ℕ}
variable {a : Choice u} {R : Big u → ℕ} {t : Big u → Q u → ℕ} {p₀ : Big u}
set_option exponentiation.threshold 50000


theorem simultaneous : ∃ K : ℕ, ∀ k ≥ K, Compressed k (979*k/100) (19/80 * harmonic k) := by
  obtain ⟨s,w,hs,hz,hw⟩ := sharper_exists
  refine ⟨Wide.start w,fun k hk => ?_⟩
  obtain ⟨u,h,su,⟨a⟩,k0,k1,k2⟩ := range_fit hz hw hk
  have full : k ≤ (form a topR topT).count := by
    have cr := crossBound h hs su (form a topR topT) rfl (fun _ => rfl)
    have mix := mixedBound h hs su (form a topR topT) (fun _ _ => rfl) (fun _ => rfl)
    unfold Construct.Data.count
    omega
  obtain ⟨R,t,p₀,rl,ru,atp,sz⟩ := interpolate h a k0 full
  obtain ⟨c,bd⟩ := forceTen h atp rl ru a
  let d := form a R t
  have baseOk := foundationTen h a k2
  have st := (feedTen h a ru atp k2).material baseOk
  have lb : 19/80 * harmonic k ≤
      Digits.baseline (WideBase.expo (u^600)) (WideBase.ns a.E (u^600)) +
      requiredMass d.outsideProduct (Digits.mandatory (WideBase.expo (u^600))
        (WideBase.ns a.E (u^600)) (fun _ => 0) (d.H 0)) := by
    apply le_add_of_le_of_nonneg
    · linarith only [baselineTen h hs su a, harm_top (k:=k) (u:=u) (by omega)]
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  have endpt := synthesis baseOk bd st sz lb
  obtain ⟨T,sub,lg,dense,ne,abundant,_⟩ := many_twins h a ru atp k0 sz
    (largeWidth h a R t) (cop h a R t) k2
  refine ⟨endpt.witness,endpt.minimum,endpt.reciprocalMaximum,?_⟩
  apply le_trans _ (Nat.pow_le_pow_left endpt.count 130)
  apply st.rows_ok.exponential T sub lg dense abundant
  intro r hr
  apply (Digits.mandatory_card _ _ _ _ _).trans
  simp [ne r hr]

#print axioms simultaneous
end E1189.Ten
