import FixedGood
namespace E1189.Packed.Fixed
set_option maxHeartbeats 1800000
variable {B k z D h a x q i w U V : ℕ}

def winMask (J L R k w V : ℕ) :=
  collapse J L (R*(R*(k*w))) (every (J*L) R (R*(k*w))
    (collapse (J*L*R) R (k*w) (collapse (J*L*R*R) k w V)))

def lawMask (J L R k w U : ℕ) :=
  every J L (R*(R*(k*w))) (every (J*L) R (R*(k*w))
    (every (J*L*R) R (k*w) (every (J*L*R*R) k w U)))

def span (B k w : ℕ) := B^k*(2^k*(2^k*(k*w)))

def pass (B k w U V : ℕ) :=
  let J := B*B^k*(k+1)
  let F := span B k w
  lawMask J (B^k) (2^k) k w U &&&
    rev (J*F) (winMask J (B^k) (2^k) k w V ^^^ stripe (J*F) (k+1) F k)

def flags (B k w U V : ℕ) :=
  collapse B (B^k) ((k+1)*span B k w)
    (every (B*B^k) (k+1) (span B k w) (pass B k w U V))

def Sound (B k w U V : ℕ) :=
  ∀ z < B, ∀ D < B^k, ∀ h < k+1, ∀ a < B^k, ∀ x < 2^k, ∀ q < 2^k, ∀ i < k,
    let t := edge w (address B k z D h a x q i)
    (U.testBit t = true ↔ Legal B z D h i) ∧ (V.testBit t = true ↔ Matches B D h a x q i)

theorem win_spec (hk : 0<k) (hw : 0<w) (H : Sound B k w U V)
    (hz : z<B) (hd : D<B^k) (hh : h<k+1) :
    (winMask (B*B^k*(k+1)) (B^k) (2^k) k w V).testBit
      (edge (span B k w) ((z*B^k+D)*(k+1)+h)) = true ↔ Success B k D h := by
  have hb : 0<B := by omega
  have hj := inner_lt (inner_lt hz hd) hh
  rw [winMask,span,collapse_spec (by positivity) (by positivity) hj,Success]
  apply exists_congr
  intro a
  apply and_congr_right
  intro ha
  rw [every_spec (by positivity) (by positivity) (inner_lt hj ha)]
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  have ht := inner_lt (inner_lt hj ha) hx
  rw [collapse_spec (by positivity) (by positivity) ht]
  apply exists_congr
  intro q
  apply and_congr_right
  intro hq
  rw [collapse_spec hw hk (inner_lt ht hq)]
  exact exists_congr fun i => and_congr_right fun hi => (H z hz D hd h hh a ha x hx q hq i hi).2

theorem legal_spec (hk : 0<k) (hw : 0<w) (H : Sound B k w U V)
    (hz : z<B) (hd : D<B^k) (hh : h<k+1) :
    (lawMask (B*B^k*(k+1)) (B^k) (2^k) k w U).testBit
      (edge (span B k w) ((z*B^k+D)*(k+1)+h)) = true ↔ ∀ i < k, Legal B z D h i := by
  have hb : 0<B := by omega
  have hj := inner_lt (inner_lt hz hd) hh
  rw [lawMask,span,every_spec (by positivity) (by positivity) hj]
  have E : ∀ a < B^k, ∀ x < 2^k, ∀ q < 2^k, ∀ i < k,
      U.testBit (edge w (address B k z D h a x q i)) = true ↔ Legal B z D h i :=
    fun a ha x hx q hq i hi => (H z hz D hd h hh a ha x hx q hq i hi).1
  constructor
  · intro t
    have v : 0 < 2^k := by positivity
    have u : 0 < B^k := by positivity
    have e := t 0 u
    rw [every_spec (by positivity) v (inner_lt hj u)] at e
    have f := e 0 v
    rw [every_spec (by positivity) v (inner_lt (inner_lt hj u) v)] at f
    have g := f 0 v
    rw [every_spec hw hk (inner_lt (inner_lt (inner_lt hj u) v) v)] at g
    exact fun i hi => (E 0 u 0 v 0 v i hi).mp (g i hi)
  · intro t a ha
    rw [every_spec (by positivity) (by positivity) (inner_lt hj ha)]
    intro x hx
    rw [every_spec (by positivity) (by positivity) (inner_lt (inner_lt hj ha) hx)]
    intro q hq
    rw [every_spec hw hk (inner_lt (inner_lt (inner_lt hj ha) hx) hq)]
    exact fun i hi => (E a ha x hx q hq i hi).mpr (t i hi)

theorem same_bit {u v : Bool} : (¬ u ≠ v) ↔ (u = true ↔ v = true) := by
  cases u <;> cases v <;> simp

theorem pass_spec (hk : 0<k) (hw : 0<w) (H : Sound B k w U V)
    (hz : z<B) (hd : D<B^k) (hh : h<k+1) :
    (pass B k w U V).testBit (edge (span B k w) ((z*B^k+D)*(k+1)+h)) = true ↔
    (∀ i < k, Legal B z D h i) ∧ (Success B k D h ↔ h=k) := by
  have hb : 0<B := by omega
  have hf : 0 < span B k w := by unfold span; positivity
  have ht := edge_lt hf (inner_lt (inner_lt hz hd) hh)
  unfold pass
  dsimp only
  rw [band_spec,legal_spec hk hw H hz hd hh,rev_spec ht,bxor_spec,same_bit,
    win_spec hk hw H hz hd hh,stripe_spec hf (by omega) (by omega) ht,edge_div _ hf,
    Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hh]

def strideZ (B k w : ℕ) := B^k*((k+1)*span B k w)

theorem flags_spec (hk : 5≤k) (hw : 0<w) (H : Sound B k w U V) (hz : z<B) :
    (flags B k w U V).testBit (edge (strideZ B k w) z) = true ↔ leastModulus k + z < B := by
  have hb : 0<B := by omega
  have kp : 0<k := by omega
  have hf : 0 < span B k w := by unfold span; positivity
  rw [flags,strideZ,collapse_spec (by positivity) (by positivity) hz,←Short.meaning hb hk hz]
  apply exists_congr
  intro D
  apply and_congr_right
  intro hd
  rw [every_spec hf (by positivity) (inner_lt hz hd),← all_good hd]
  exact forall_congr' fun h => forall_congr' fun hh => pass_spec kp hw H hz hd hh

#print axioms flags_spec
end E1189.Packed.Fixed
