import NetworkFlow
import GrowthStart
import GrowthLimit

namespace E552.Network
open E552.Defect E552.PosSpec E552.Reg E552.Block
variable {k m c a : Nat} {G H : Rows}

def DirectedBound (k c m : Nat) (G H : Rows) :=
  ∀ x, x<k^2 → ∀ y, y<k^2 → x≠y →
    m*(c^2) ≤ (m+1)*overlap (k^2) G H x y

theorem common (u : UniqueCommon (k^2) G)
    (sg : ∀ x, x<k^2 → H x ⊆ G x)
    (b : DirectedBound k c m G H) : CommonBound k c m H := by
  intro x xb y yb ne
  refine Nat.le_trans (b x xb y yb ne) (Nat.mul_le_mul_left _ ?_)
  have nd : (both (k^2) G H x y).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup List.nodup_range)
  apply nd.length_le_of_subset
  intro z hz
  obtain ⟨zx,zy⟩ := List.mem_filter.mp hz
  exact List.mem_filter.mpr ⟨sub_D u sg xb zx,decide_eq_true
    (sub_D u sg yb (of_decide_eq_true zy))⟩

set_option maxRecDepth 8192 in
theorem factor (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=k-a)
    (ac : start a m ≤ c) (lim : limit m c ≤ k) (par : k^2*(k-c)%2=0) :
    ∃ H, Simple (k^2) H ∧ UniqueCommon (k^2) H ∧ (∀ x, x<k^2 → H x ⊆ G x) ∧
      (∀ x, x<k^2 → (H x).length=k-c) ∧
      Thin.MaxConnected (k^2) (k-c) H ∧ Super.SuperConnected (k^2) (k-c) H ∧
      Flat (k^2) ((4*a+7)*k) H ∧ CommonBound k c m H ∧ DirectedBound k c m G H := by
  let r := rate m
  let l := (c-a-201)/(r+1)
  let t := r*l
  have pos : 0<r := by unfold r rate; omega
  have low := ample ac
  have dims := limits (s:=r) (t:=t) (l:=l) ac rfl rfl rfl
  unfold limit at lim
  have ck : c ≤ k := by omega
  have big : Super.threshold c < k := by omega
  have high : strong_threshold (c-200+1000) < k := by omega
  have cap : 1000000*(a+r+1)*r^2 ≤ k := by
    have le := Nat.mul_le_mul_right (r^2)
      (Nat.mul_le_mul_left 1000000 (show a+r+1 ≤ c+r+1 by omega))
    unfold r at *
    omega
  have room : 100*(1000*r)*t ≤ k-a := by
    have le := Nat.mul_le_mul_left (100*(1000*r)) dims.2.1
    unfold r at *
    omega
  obtain ⟨F,P,inc,nd,len,sp,fp,pg,bnd,cost⟩ :=
    FastBlock.select_many s u deg (a:=a) rfl pos cap (l:=l) room dims.2.2.2
  have par' : k^2*(k-(c-200))%2=0 := by
    rw [show k-(c-200) = k-c+200 by omega,Nat.mul_add]
    omega
  obtain ⟨R,sr,rsub,reg,out⟩ := pin s u deg dims.1 par' high sp pg bnd
  have eq (x) (hx : x<k^2) : (R x).length=k-c+200 := by rw [reg x hx]; omega
  obtain ⟨H,sh,uh,sub,final,mx,sup,flat⟩ := Super.finish s u deg low big par sr rsub eq
  have sg (x) (hx : x<k^2) : H x ⊆ G x := fun _ h => rsub x hx (sub x hx h)
  have del (x) (hx : x<k^2) (z) (hz : z ∈ F x) : z ∉ H x :=
    fun e => out x hx z (fp x hx hz) (sub x hx e)
  refine ⟨H,sh,uh,sg,final,mx,sup,flat,?_⟩
  suffices d : DirectedBound k c m G H from ⟨common u sg d,d⟩
  intro x xb y yb ne
  obtain ⟨e,le,b⟩ := flow s u deg sh sg final ck xb yb ne
    (nd x xb) (inc x xb) (del x xb) (len x xb) (A:=budget a r) (cost x xb)
  exact near_one ac (s:=r) (t:=t) (l:=l) rfl rfl rfl rfl le b

#print axioms factor
end E552.Network
