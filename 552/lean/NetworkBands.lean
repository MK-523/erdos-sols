import NetworkSparse
import NetworkBoost
import NetworkUpper
import NetworkFactor

namespace E552.Network
open E552.Defect E552.PosSpec E552.Reg E552.Block
variable {k m c a : Nat} {G H : Rows}

/-- The two intervals are distinguished by one bit, visible from T alone. -/
def Bands (k c m a : Nat) (T : Rows) : Prop :=
  ∀ x, x<k^2 → ∀ y, y<k^2 → x≠y →
    let p := c-a
    let h := hits T (T x) y
    let offset := if y ∈ T x ∧ x ∈ T y then k-a-2 else 0
    ∃ v : Nat, h = v + offset ∧ m*c^2 ≤ (m+1)*v ∧
      v ≤ (if y ∈ T x ∧ x ∈ T y then (p-1)^2 else p^2)

private theorem sqsub {p : Nat} (hp : 0 < p) :
    (p-1)^2 + (p+p) = p*p + 1 := by
  cases p with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel,Nat.pow_two,
      Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

set_option maxRecDepth 8192 in
theorem band_factor (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=k-a)
    (ac : start a m ≤ c) (lim : limit m c ≤ k) (par : k^2*(k-c)%2=0) :
    ∃ H, Simple (k^2) H ∧ UniqueCommon (k^2) H ∧ (∀ x, x<k^2 → H x ⊆ G x) ∧
      (∀ x, x<k^2 → (H x).length=k-c) ∧
      Thin.MaxConnected (k^2) (k-c) H ∧ Super.SuperConnected (k^2) (k-c) H ∧
      Flat (k^2) ((4*a+7)*k) H ∧ CommonBound k c m H ∧ DirectedBound k c m G H ∧
      Bands k c m a (L (k^2) G H) ∧ Sparse k c m G H := by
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
  have eq : k-a = k-c+(c-a) := by omega
  have pieces : Bands k c m a (L (k^2) G H) := by
    intro x xb y yb ne
    dsimp only
    have top := upper_sharp s u deg sh sg final eq xb yb ne
    by_cases mu : y ∈ L (k^2) G H x ∧ x ∈ L (k^2) G H y
    · rw [if_pos mu,if_pos mu] at top ⊢
      obtain ⟨_,joint⟩ := (reciprocal_iff u xb yb).mp mu
      obtain ⟨e,le,b⟩ := flow_boost s u deg sh sg final ck xb yb ne
        (nd x xb) (inc x xb) (del x xb) (len x xb) (A:=budget a r) (cost x xb) joint
      have ge := reciprocal_lower s u deg xb yb mu
      let v := overlap (k^2) G H x y - (k-a-2)
      have back : overlap (k^2) G H x y = v + (k-a-2) := (Nat.sub_add_cancel ge).symm
      refine ⟨v,back,near_one ac (s:=r) (t:=t) (l:=l) rfl rfl rfl rfl le (by unfold t; omega),?_⟩
      have aux := sqsub (p:=c-a) (by omega)
      omega
    · rw [if_neg mu,if_neg mu] at top ⊢
      obtain ⟨e,le,b⟩ := flow s u deg sh sg final ck xb yb ne
        (nd x xb) (inc x xb) (del x xb) (len x xb) (A:=budget a r) (cost x xb)
      refine ⟨overlap (k^2) G H x y,rfl,near_one ac (s:=r) (t:=t) (l:=l) rfl rfl rfl rfl le b,?_⟩
      rw [Nat.pow_two (c-a)]
      omega
  have db : DirectedBound k c m G H := by
    intro x xb y yb ne
    obtain ⟨v,h,lo,_⟩ := pieces x xb y yb ne
    exact Nat.le_trans lo (Nat.mul_le_mul_left _ (show v ≤ hits (L (k^2) G H)
      (L (k^2) G H x) y by omega))
  refine ⟨H,sh,uh,sg,final,mx,sup,flat,common u sg db,db,pieces,?_⟩
  intro x hx Y ny by' cy
  obtain ⟨sp',lp⟩ := Pres.minus s sh sg
  have lx := lp x hx
  rw [deg x hx,final x hx] at lx
  exact sparse_bound ac (s:=r) (t:=t) (l:=l) rfl rfl rfl (nd x hx)
    (fun i hi => s.bound x hx i (inc x hx hi)) (len x hx) (sp'.nodup x hx)
    (fun i hi => Pres.minus_mem.mpr ⟨inc x hx hi,del x hx i hi⟩)
    (by omega) (cost x hx) ny by' cy

#print axioms band_factor
end E552.Network
