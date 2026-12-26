import Prune11
import Dense11
import Cover11

namespace E552.Counting
open E552.Defect

variable {k c z g d i m N : Nat} {G K R : Rows} {L : List Rows}

/-- For every permissible sequence length, some residual graph admits
only a small fraction of the original candidate list. -/
theorem thinList (eq : N=k^2) (kp : 0<k) (hc : 1≤c) (big : 100*c*c*c ≤ k)
    (hd : k=d+c) (ng : g≤k) (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (r : Reg.Sub N G R (d+1))
    (pins : Reg.Sub N R K 0) (budget : ∀ x, x<N → (K x).length ≤ z)
    (small : 32*c*c*z ≤ k) (vol : Reg.Vol N R + 2*i = N*g)
    (cap : 2*(i+m) + N*(d+2) ≤ N*g) (good : ∀ J ∈ L, Reg.Sub N R J d) :
    ∃ T : Rows, ∃ M : List Rows, Reg.Sub N R T (d+1) ∧ Reg.Sub N T K 0 ∧
      k^m*M.length ≤ (32*c*c*c)^m*L.length ∧
      ∀ J ∈ L, Reg.Sub N T J d → J ∈ M := by
  induction m generalizing i R L with
  | zero => exact ⟨R,L,⟨r.1,fun _ _ _ h => h,r.2.2⟩,pins,by simp,fun _ h _ => h⟩
  | succ m ih =>
    obtain ⟨A,na,ba,lo,hi⟩ := richPins eq hc big hd ng s u deg r vol (by omega) pins budget small
    have pos : 0<N := eq.symm ▸ Nat.pow_pos kp
    have up (x) (hx : x<N) : (R x).length ≤ d+c := by
      have := (r.1.nodup x hx).length_le_of_subset (r.2.1 _ hx)
      rw [deg _ hx] at this
      omega
    obtain ⟨T,M,rt,tk,cut,len,mg,keep⟩ := prune pos kp r.1 up r.2.2 pins good na ba lo hi
    have gt : Reg.Sub N G T (d+1) :=
      ⟨rt.1,fun x hx => (rt.2.1 x hx).trans (r.2.1 x hx),rt.2.2⟩
    obtain ⟨U,Q,gu,uk,card,keep'⟩ := ih (i:=i+1) gt tk (by omega) (by omega) mg
    refine ⟨U,Q,⟨gu.1,fun x hx => (gu.2.1 x hx).trans (rt.2.1 x hx),gu.2.2⟩,uk,?_,?_⟩
    · rw [Nat.pow_succ,Nat.pow_succ]
      calc
        _ = k*(k^m*Q.length) := by ac_rfl
        _ ≤ k*((32*c*c*c)^m*M.length) := Nat.mul_le_mul_left k card
        _ = (32*c*c*c)^m*(k*M.length) := by ac_rfl
        _ ≤ (32*c*c*c)^m*(32*c*c*c*L.length) := Nat.mul_le_mul_left _ len
        _ = _ := by ac_rfl
    · intro J hj ju
      -- U is contained in T by the strengthened inductive conclusion.
      exact keep' J (keep J hj ⟨ju.1,fun x hx => (ju.2.1 x hx).trans (gu.2.1 x hx),ju.2.2⟩) ju

end E552.Counting
