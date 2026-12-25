import WideSlots
import WideStep
noncomputable section
namespace E1189.Wide
open Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {u r w k s : ℕ}


theorem simultaneous : ∃ K : ℕ, ∀ k ≥ K, Compressed k (14*k) (43/100 * harmonic k) := by
  obtain ⟨s,w,hs,hz,hw⟩ := sharper_exists
  refine ⟨start w,fun k hk => ?_⟩
  obtain ⟨u,h,su,⟨a⟩,k0,k1,k2⟩ := sharper_scales hz hw hk
  obtain ⟨d,c,eq,b,ap,bd,sz⟩ := sharper_instance_at h hs su a k0 k1
  have base := compact_base h a.E_large a.E_card k2
  have feed := slots h b eq (compact_feed h a.E_large a.E_small a.E_card b ap k2)
  have st := feed.material base
  have lb : 43/100 * harmonic k ≤
      Digits.baseline (WideBase.expo (u^800)) (WideBase.ns a.E (u^800)) +
      requiredMass d.outsideProduct (Digits.mandatory (WideBase.expo (u^800))
        (WideBase.ns a.E (u^800)) (cut u) (d.H 0)) := by
    linarith only [baseline_strong h hs su a,harm_top (k:=k) (u:=u) (by omega),
      bonus d.outsideProduct (d.H 0) h hs su a (pool_sub h b eq)]
  have endpt := synthesis base bd st sz lb
  obtain ⟨T,sub,large,many,info⟩ := d.wideMany b.large b.cop
  have density := heavy h b.num b.gate b.Hhi b.phi b.med b.r2
    b.thi (WideBase.count_le h.big a.E) k0 sz many
  refine ⟨endpt.witness,endpt.minimum,endpt.reciprocalMaximum,?_⟩
  apply le_trans _ (Nat.pow_le_pow_left endpt.count 130)
  apply st.rows_ok.exponential T sub large density
  · intro r hr
    obtain ⟨p,q,rfl,e,ne⟩ := info r hr
    rw [e]
    exact compact_cross b a.E_large a.E_card k2 p q
  · intro r hr
    obtain ⟨p,q,rfl,e,ne⟩ := info r hr
    apply (Digits.mandatory_card _ _ _ _ _).trans
    simp [cut,ne,avoid h eq p q]

#print axioms simultaneous
end E1189.Wide
