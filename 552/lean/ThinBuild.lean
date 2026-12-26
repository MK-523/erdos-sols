import ThinConnect
import ThinPins
import PosChoosePaths
import PosSpecThin
import ThinSharp

namespace E552.Thin
open E552.Defect E552.Reg E552.PosComb E552.PosSpec
variable {k a d c : Nat} {G H : Rows}

def threshold (c : Nat) :=
  64*(2*c+301)*(2*c+301) + strong_threshold (c+1000) +
    1000*(c+1) + 100000 + c^2

theorem inherited {N : Nat} (u : UniqueCommon N G) (sub : ∀ x, x<N → H x ⊆ G x) :
    UniqueCommon N H := by
  intro x hx y hy ne i ix iy j jx jy
  exact u x hx y hy ne i (sub x hx ix) (sub y hy iy) j (sub x hx jx) (sub y hy jy)

set_option maxRecDepth 8192 in
theorem build (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length = k-a)
    (ac : 4*a+1000 ≤ c) (lim : threshold c < k) (par : k^2*(k-c)%2=0) :
    ∃ H, Simple (k^2) H ∧ UniqueCommon (k^2) H ∧ (∀ x, x<k^2 → H x ⊆ G x) ∧
      (∀ x, x<k^2 → (H x).length = k-c) ∧
      MaxConnected (k^2) (k-c) H ∧ Flat (k^2) ((4*a+7)*k) H := by
  unfold threshold at lim
  have ck : c ≤ k := by omega
  have large : largeEnough k c := by
    apply Nat.lt_of_le_of_lt _ lim
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  let d := k-c
  have ev : k^2*(d+100)%2=0 := by
    unfold d
    rw [Nat.mul_add]
    omega
  have lt : strong_threshold (c+1000)<k := by omega
  obtain ⟨R,⟨t,sub,_⟩,reg⟩ := regularize s u
    (fun x hx => by rw [deg x hx]; unfold d; omega)
    (fun x hx => by rw [deg x hx]; unfold d; omega)
    ev (by omega) (by unfold d; omega) lt
  have ur := inherited u sub
  have un : UniquePartner (k^2) d R :=
    fun xb yb zb => unique_candidate s u deg t sub reg ac ck rfl large xb yb zb
  obtain ⟨L,Y,nd,pairs,covers⟩ := enumerate un
  have re (x) (hx : x<k^2) : (R x).length = k-(c-100) := by
    rw [reg x hx]
    unfold d
    omega
  obtain ⟨Z,sel⟩ := choose_paths t ur re (by omega) (by omega) pairs
  obtain ⟨H,sh,sr,eq,hit⟩ := pin_paths t ur reg (c:=c) rfl (by omega) par lt nd pairs sel
  have works : SplitAll (k^2) d R H := by
    intro x y xb yb cand
    obtain ⟨mem,rfl⟩ := covers x y xb yb cand
    obtain ⟨zb,_,yz,_⟩ := paths_spec (sel.path x mem)
    exact ⟨Z x,zb,Ne.symm yz,hit x mem⟩
  have sg : ∀ x, x<k^2 → H x ⊆ G x := fun x hx _ h => sub x hx (sr x hx h)
  exact ⟨H,sh,inherited u sg,sg,eq,max_connected s u deg sh sg eq sr ac ck rfl large works,
    thin_flat s u deg sh sg eq ac (by omega)⟩

#print axioms build
end E552.Thin
