import FixedHit
import FixedLaw
import FixedFlags
import FixedCount
import Maximum
import PackedShortTight

/-! An exact, fixed-length expression for the minimum in Erdős problem 1189.
All parameters and operations in the expression are natural numbers.
The auxiliary lemmas allow smaller input bounds when available. -/
namespace E1189.Packed.Fixed
set_option maxHeartbeats 1800000
variable {B k z D h a x q i w U V : ℕ}

def value (p k : ℕ) :=
  let B := 2^p
  let s := width p k
  readout B (strideZ B k s) (flags B k s (law p k) (hit p k))

theorem sound {p : ℕ} (hk : 5≤k) : Sound (2^p) k (width p k) (law p k) (hit p k) := by
  intro z hz D hD h hh a ha x hx q hq i hi
  exact ⟨law_spec hk hz hD hh ha hx hq hi, hit_spec hk hz hD hh ha hx hq hi⟩

theorem stride_big (hk : 5≤k) (hb : 0<B) (hw : 0<w) : B < strideZ B k w := by
  have kp : 0<k := by omega
  have e : 0<span B k w := by unfold span; positivity
  have d : B ≤ B^k := Nat.le_pow kp
  have t : 1 < (k+1)*span B k w :=
    lt_of_lt_of_le (by omega : 1<k+1) (Nat.le_mul_of_pos_right _ e)
  exact d.trans_lt (by simpa only [mul_one,strideZ] using
    Nat.mul_lt_mul_of_pos_left t (by positivity : 0 < B^k))

theorem value_eq {p : ℕ} (hk : 5≤k) (hb : leastModulus k < 2^p) :
    value p k = leastModulus k := by
  have hw : 0 < width p k := by unfold width; omega
  have big := stride_big hk (by positivity : 0 < 2^p) hw
  have lt := Nat.lt_two_pow_self (n:=strideZ (2^p) k (width p k))
  exact readout_spec (by omega) (by omega) hb (fun _ hz => flags_spec hk hw (sound hk) hz)

theorem bound (hk : 5 ≤ k) : leastModulus k < 2^k := by
  obtain ⟨S,hi,hc,hl⟩ := witness k hk
  have h := (exact_minimum k hk).2 (show S.sup id ∈ Largest k from ⟨S,hi,hc,rfl⟩)
  apply lt_of_le_of_lt (h.trans hl)
  unfold cap
  calc
    _ < 2^5 * 2^(k-5) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 2^k := by rw [←pow_add, Nat.add_sub_of_le hk]

end E1189.Packed.Fixed

namespace E1189

/-- Fixed number of operations on natural numbers of unrestricted size.
Only the inputs k ≥ 5 correspond to a minimum. -/
def explicitM (k : ℕ) : ℕ := Packed.Fixed.value k k

theorem explicit_eq (k : ℕ) (hk : 5 ≤ k) : explicitM k = leastModulus k :=
  Packed.Fixed.value_eq hk (Packed.Fixed.bound hk)

theorem explicit_minimum (k : ℕ) (hk : 5 ≤ k) : IsLeast (Largest k) (explicitM k) := by
  rw [explicit_eq k hk]
  exact exact_minimum k hk

theorem all_sizes (k n : ℕ) : IsLeast (Largest k) n ↔ 5 ≤ k ∧ n = explicitM k := by
  constructor
  · intro h
    have hk := (nonempty_iff k).mp ⟨n,h.1⟩
    exact ⟨hk,h.unique (explicit_minimum k hk)⟩
  · rintro ⟨hk,rfl⟩
    exact explicit_minimum k hk

theorem examples_small : explicitM 5 = 12 ∧ explicitM 6 = 24 :=
  ⟨(explicit_eq 5 le_rfl).trans m5,(explicit_eq 6 (by decide)).trans m6⟩

#print axioms explicit_minimum
#print axioms all_sizes
#print axioms examples_small
#print axioms Packed.window_sharp
end E1189

