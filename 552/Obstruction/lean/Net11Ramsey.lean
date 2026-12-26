import Net11Gap
import DesignRamsey
namespace E552.WalkTest
open E552.Defect E552.PosSpec E552.Unrestricted E552.Reg E552.Design

def Inside (k c m b : Nat) (H : Rows) : Prop :=
  let r := rowsize k c b
  ∃ T : Rows, (∀ x, x<k^2 → (T x).Nodup ∧ T x ⊆ D (k^2) H x ∧ (T x).length=r) ∧
    (∀ z, z<k^2 → ((V (k^2)).filter fun y => decide (z ∈ T y)).length=r) ∧
    (∀ x, x<k^2 → ∀ y, y<k^2 → x≠y → m*c^2 ≤ (m+1)*hits T (T x) y) ∧
    Network.Lines (k^2) (c-b) T ∧
    Network.Bands k c (Network.accuracy m) b T ∧
    (∀ x, x<k^2 →
      ((T x).filter fun y => decide (x ∈ T y)).length = (c-b)*((c-b)-1)) ∧
    (∀ x, x<k^2 → (Network.decoded (k^2) (c-b) H T x).length=c-b ∧
      ∀ i, i<k^2 →
      (i ∈ Network.decoded (k^2) (c-b) H T x →
         hits H (T x) i=k-c ∧ i≠x ∧ Network.walks3 H x i=0) ∧
      (i ∉ Network.decoded (k^2) (c-b) H T x → hits H (T x) i ≤ c-b)) ∧
    ∀ x, x<k^2 → S (V (k^2)) (fun y => if x=y then 0 else hits T (T x) y) = r*(r-1)

def Host (k c m b : Nat) : Prop :=
  ∃ H : Rows, Simple (k^2) H ∧ UniqueCommon (k^2) H ∧
    (∀ x, x<k^2 → (H x).length=k-c) ∧ 2 ≤ k-c ∧
    Thin.MaxConnected (k^2) (k-c) H ∧ Super.SuperConnected (k^2) (k-c) H ∧
    Flat (k^2) ((4*b+7)*k) H ∧ Block.CommonBound k c m H ∧ Inside k c m b H ∧
    ∀ x, x<k^2 →
      c-b ≤ ((Network.fewWalks (k^2) 0 H x).filter fun i => decide (i≠x)).length ∧
      (Network.fewWalks (k^2) (100*c) H x).length ≤ 2*c+1

theorem forget {k c m b : Nat} (h : Host k c m b) : RegularHost (k^2) (k-c) := by
  obtain ⟨H,s,u,reg,_⟩ := h
  exact ⟨H,s,u,reg⟩

theorem improve {k c m a : Nat} (ac : Block.start a m ≤ c)
    (large : Block.limit m c ≤ k) (par : k^2*(k-c)%2=0)
    (h : RegularHost (k^2) (k-a)) : Host k c m a := by
  obtain ⟨G,s,u,deg⟩ := h
  obtain ⟨H,t,v,sub,reg,mx,sup,flat,many,dir,bands,sparse⟩ := Network.band_factor s u deg ac large par
  have ck : 2 ≤ k-c := by unfold Block.limit Super.threshold at large; omega
  have am := Block.ample ac
  have diff : k-a = k-c+(c-a) := by omega
  have oo (x) (hx : x<k^2) : (Network.L (k^2) G H x).length = rowsize k c a :=
    Network.outdegree s u deg t sub reg diff hx
  have ii (x) (hx : x<k^2) :
      ((V (k^2)).filter fun y => decide (x ∈ Network.L (k^2) G H y)).length=rowsize k c a :=
    Network.indegree s u deg t sub reg diff hx
  have pd : c-a < k-c := by unfold Block.limit Super.threshold at large; omega
  have cl : 3*c^2+4*c+(2*c+2)*(100*c)<k := by
    unfold Block.limit Super.threshold at large
    have m₁ : 200*(c*c)+200*c = (2*c+2)*(100*c) := by
      rw [Nat.add_mul (2*c),Nat.mul_assoc 2 c (100*c),Nat.mul_left_comm c 100 c]; omega
    have m₂ : 64*((2*c+601)*(2*c+601))=256*(c*c)+153856*c+23116864 := by
      rw [Nat.add_mul (2*c),Nat.mul_add (2*c),Nat.mul_add 601,Nat.mul_assoc 2 c (2*c),
        Nat.mul_left_comm c 2 c,Nat.mul_comm (2*c) 601]; omega
    rw [Nat.mul_assoc 64, Nat.pow_two] at large
    rw [Nat.pow_two]
    omega
  refine ⟨H,t,v,reg,ck,mx,sup,flat,many,⟨Network.L (k^2) G H,
    fun x hx => ⟨Network.nodup_L _ _ _ _,Network.sub_D u sub hx,oo x hx⟩,
    ii,dir,Network.lines s u deg t sub reg diff (Network.enough ac large),
    (Network.precise s u deg t sub reg ac (by omega) bands sparse).1,fun _ hx => Network.reciprocal_degree s u deg t sub reg diff hx,?_,
    fun _ hx => Network.mean_row oo ii hx⟩,?_⟩
  · intro x xb
    obtain ⟨sp,lp⟩ := Pres.minus s t sub
    have dec := Network.decoded_correct s u deg t sub reg diff pd xb
    have len := lp x xb
    rw [deg x xb, reg x xb] at len
    refine ⟨by rw [← dec.length_eq]; omega,?_⟩
    intro i ib
    refine ⟨fun h => ?_,fun h => ?_⟩
    · have de := dec.mem_iff.mpr h
      exact ⟨Network.exact_score t sub reg ib de,fun e => sp.loopless x xb (e ▸ de),
        Network.removed_no_walk u t sub xb ib de⟩
    · exact Nat.le_of_not_gt (fun high => h (Network.mem_decoded.mpr ⟨ib,high⟩))
  · intro x xb
    exact ⟨Network.many_zero s u deg t sub reg diff xb,Network.few_walks_cap t v reg xb cl⟩

/-- A single starting loss governs all approximation levels and all
larger degree losses. The threshold on k is at most quadratic in c. -/
theorem bounded_iff_uniform :
    ¬ UnboundedSaving ↔ ∃ b L : Nat, ∀ m c k : Nat, Block.start b 0*(m+1)^4 ≤ c →
      L ≤ k → 418*c^2 ≤ k → k^2*(k-c)%2=0 → Host k c m b := by
  constructor
  · intro h
    obtain ⟨a,all⟩ := all_admissible.mp h
    obtain ⟨L,R⟩ := all (2*a+1) (by omega)
    refine ⟨2*a+1,L,?_⟩
    intro m c k hc hk big par
    have enough := Nat.le_trans (Block.start_bound (2*a+1) m) hc
    exact improve enough (Nat.le_trans (Block.limit_tight enough) big) par
      (R k hk (odd_loss_parity k a))
  · rintro ⟨b,L,all⟩
    apply all_admissible.mpr
    refine ⟨Block.start b 0*(1+1)^4, fun c hc => ⟨L+418*c^2,?_⟩⟩
    intro k hk par
    exact forget (all 1 c k (Nat.le_of_lt hc) (by omega) (by omega) par)

open E552.Strong
/-- Unrestricted Erdős 552(ii) expressed using only the stronger class. -/
theorem iff_blocks (Q W J : Nat → Nat) :
    UnboundedSaving ↔ ∀ a L : Nat, ∃ k : Nat, L ≤ k ∧ loss a (Q a)+1 ≤ k ∧
      k % stride (2*W a+J a+2) = W a+2 ∧
      (∀ x : Nat, k-W a ≤ x → x ≤ k+J a+W a → ¬ Gap.IsPrimePower x) ∧
      ∀ j : Nat, j ≤ J a → ¬ Host (k+j) (loss a (Q a)) (Q a+1) (2*a+1) := by
  constructor
  · intro h a L
    obtain ⟨k,hk,_,rem,bad⟩ := prescribed_block h (half a (Q a)) (J a)
      (L+W a+3+loss a (Q a)) _ _ (stride_size (W a) (J a))
    exact ⟨k,by omega,by omega,rem,factorial_window rem (by omega),
      fun j hj H => bad j hj (forget H)⟩
  · intro h
    apply Classical.byContradiction
    intro no
    obtain ⟨a,all⟩ := all_admissible.mp no
    obtain ⟨L,R⟩ := all (2*a+1) (by omega)
    let c := loss a (Q a)
    obtain ⟨k,hk,_,_,_,bad⟩ := h a (L+Block.limit (Q a+1) c)
    have ac : Block.start (2*a+1) (Q a+1) ≤ c := by unfold c loss half; omega
    exact bad 0 (Nat.zero_le _) (improve (c:=c) ac (by omega)
      (odd_loss_parity k (half a (Q a))) (R k (by omega) (odd_loss_parity k a)))

#print axioms bounded_iff_uniform
#print axioms iff_blocks
end E552.WalkTest


