import NetworkPrecision
import NetworkTriple
import NetworkPowers

namespace E552.Network
open E552.Defect E552.PosSpec E552.Block

/-- Vertices selected by the triple-intersection test on T alone. -/
def line (N p : Nat) (T : Rows) (x y : Nat) :=
  (V N).filter fun z => decide (p*p <
    ((V N).filter fun v => [x,y,z].all fun w => decide (v ∈ T w)).length)

def Lines (N p : Nat) (T : Rows) :=
  ∀ x, x<N → ∀ y, y<N → y ∈ T x → x ∈ T y →
    (line N p T x y).length=p ∧
    ∀ z ∈ line N p T x y, ∀ w ∈ line N p T x y, z ≠ w → w ∈ T z ∧ z ∈ T w

variable {N p g d k m b c : Nat} {G H : Rows}

theorem lines (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (sh : Simple N H)
    (sub : ∀ x, x<N → H x ⊆ G x) (reg : ∀ x, x<N → (H x).length=d)
    (loss : g=d+p) (large : p*p+4≤g) : Lines N p (L N G H) := by
  intro x xb y yb xy yx
  obtain ⟨ne,i,ix,iy⟩ := (reciprocal_iff u xb yb).mp ⟨xy,yx⟩
  obtain ⟨perm,_,_⟩ := recover_pair s u deg sh sub reg loss xb yb ne large ix iy
  obtain ⟨sp,lp⟩ := Pres.minus s sh sub
  have ib := sp.bound x xb i ix
  constructor
  · change (recovered N p G H x y).length=p
    rw [← perm.length_eq]
    have eq := lp i ib
    rw [deg i ib,reg i ib] at eq
    omega
  · intro z hz w hw zw
    have iz := perm.mem_iff.mpr (show z ∈ recovered N p G H x y from hz)
    have iw := perm.mem_iff.mpr (show w ∈ recovered N p G H x y from hw)
    exact (reciprocal_iff u (sp.bound i ib z iz) (sp.bound i ib w iw)).mpr
      ⟨zw,i,sp.symm i ib z iz,sp.symm i ib w iw⟩

theorem enough (ac : start b m ≤ c) (lim : limit m c ≤ k) :
    (c-b)*(c-b)+4≤k-b := by
  have h := ample ac
  have sq := Nat.mul_le_mul (Nat.sub_le c b) (Nat.sub_le c b)
  rw [← Nat.pow_two c] at sq
  unfold limit Super.threshold at lim
  omega

/-- A single subgraph has the cut, spectral, intersection and sparsity
    guarantees. The input order threshold is uniform in m and b. -/
theorem full_factor (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=k-b)
    (loss : start b 0*(m+1)^4 ≤ c) (size : 418*c^2 ≤ k)
    (par : k^2*(k-c)%2=0) :
    ∃ H, Simple (k^2) H ∧ UniqueCommon (k^2) H ∧ (∀ x, x<k^2 → H x ⊆ G x) ∧
      (∀ x, x<k^2 → (H x).length=k-c) ∧
      Thin.MaxConnected (k^2) (k-c) H ∧ Super.SuperConnected (k^2) (k-c) H ∧
      Flat (k^2) ((4*b+7)*k) H ∧ CommonBound k c (accuracy m) H ∧
      DirectedBound k c (accuracy m) G H ∧ Bands k c (accuracy m) b (L (k^2) G H) ∧
      Lines (k^2) (c-b) (L (k^2) G H) ∧ Sparse k c m G H := by
  have low := Nat.le_trans (start_bound b m) loss
  have high := Nat.le_trans (limit_tight low) size
  have ac := ample low
  have ck : c+2≤k := by unfold limit Super.threshold at high; omega
  obtain ⟨H,t,v,sub,reg,mx,sup,flat,_,_,band,sparse⟩ := band_factor s u deg low high par
  obtain ⟨sharp,db⟩ := precise s u deg t sub reg low ck band sparse
  exact ⟨H,t,v,sub,reg,mx,sup,flat,common u sub db,db,sharp,
    lines s u deg t sub reg (by omega) (enough low high),sparse⟩

#print axioms full_factor
end E552.Network
