import SuperConnect
import ThinPinsTwo
import PosTwice
import SuperMax
import ThinBuild
import PosSpecThin
import ThinSharp

namespace E552.Super
open E552.Thin
open E552.Defect E552.Reg E552.PosComb E552.PosSpec
variable {k a d c : Nat} {G H : Rows}

def threshold (c : Nat) :=
  64*(2*c+601)*(2*c+601) + strong_threshold (c+1000) +
    1000*(c+1) + 100000 + c^2

set_option maxRecDepth 8192 in
theorem finish {R : Rows} (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length = k-a)
    (ac : 4*a+2000 ≤ c) (lim : threshold c < k) (par : k^2*(k-c)%2=0)
    (t : Simple (k^2) R) (sub : ∀ x, x<k^2 → R x ⊆ G x)
    (reg : ∀ x, x<k^2 → (R x).length = k-c+200) :
    ∃ H, Simple (k^2) H ∧ UniqueCommon (k^2) H ∧ (∀ x, x<k^2 → H x ⊆ R x) ∧
      (∀ x, x<k^2 → (H x).length = k-c) ∧
      MaxConnected (k^2) (k-c) H ∧ SuperConnected (k^2) (k-c) H ∧
      Flat (k^2) ((4*a+7)*k) H := by
  unfold threshold at lim
  have ck : c ≤ k := by omega
  have large : largeEnough k c := by
    apply Nat.lt_of_le_of_lt _ lim
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  let d := k-c
  have lt : strong_threshold (c+1000)<k := by omega
  have ur := inherited u sub
  have un : UniquePartner (k^2) d R :=
    fun xb yb zb => unique_candidate s u deg t sub reg ac ck rfl large xb yb zb
  obtain ⟨L,Y,nd,pairs,covers⟩ := enumerate un
  have re (x) (hx : x<k^2) : (R x).length = k-(c-200) := by
    rw [reg x hx]
    omega
  obtain ⟨Z,W,sel,sel2,diff,zw,wz⟩ := choose_twice t ur re (by omega) (by omega) pairs
  obtain ⟨H,sh,sr,eq,hit⟩ := pin_paths_twice t ur reg (c:=c) rfl (by omega) par lt nd pairs sel sel2 zw wz
  have works : SplitAll (k^2) d R H := by
    intro x y xb yb cand
    obtain ⟨mem,rfl⟩ := covers x y xb yb cand
    obtain ⟨zb,_,yz,_⟩ := paths_spec (sel.path x mem)
    obtain ⟨wb,_,yw,_⟩ := paths_spec (sel2.path x mem)
    exact ⟨Z x,W x,diff x mem,⟨zb,Ne.symm yz,(hit x mem).1⟩,wb,Ne.symm yw,(hit x mem).2⟩
  have sg : ∀ x, x<k^2 → H x ⊆ G x := fun x hx _ h => sub x hx (sr x hx h)
  have uh := inherited u sg
  have sup := super_connected s u deg sh sg eq sr ac ck rfl large works
  exact ⟨H,sh,uh,sr,eq,implies_max sh uh eq sup,sup,
    thin_flat s u deg sh sg eq (by omega) (by omega)⟩

set_option maxRecDepth 8192 in
theorem build (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length = k-a)
    (ac : 4*a+2000 ≤ c) (lim : threshold c < k) (par : k^2*(k-c)%2=0) :
    ∃ H, Simple (k^2) H ∧ UniqueCommon (k^2) H ∧ (∀ x, x<k^2 → H x ⊆ G x) ∧
      (∀ x, x<k^2 → (H x).length = k-c) ∧
      MaxConnected (k^2) (k-c) H ∧ SuperConnected (k^2) (k-c) H ∧
      Flat (k^2) ((4*a+7)*k) H := by
  unfold threshold at lim
  have ck : c ≤ k := by omega
  let d := k-c
  have ev : k^2*(d+200)%2=0 := by
    unfold d
    rw [Nat.mul_add]
    omega
  have lt : strong_threshold (c+1000)<k := by omega
  obtain ⟨R,⟨t,sub,_⟩,reg⟩ := regularize s u
    (fun x hx => by rw [deg x hx]; unfold d; omega)
    (fun x hx => by rw [deg x hx]; unfold d; omega)
    ev (by omega) (by unfold d; omega) lt
  obtain ⟨H,sh,uh,sr,rest⟩ := finish s u deg ac lim par t sub reg
  exact ⟨H,sh,uh,fun x hx _ e => sub x hx (sr x hx e),rest⟩

#print axioms build
end E552.Super
