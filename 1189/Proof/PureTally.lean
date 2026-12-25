import FixedBasis

/-! A bounded system of equalities with exactly as many solutions as a bitwise intersection. -/
namespace E1189.Pure.Tally
open Finset Packed
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
variable {x y n i q r s t u v a b : ℕ}

def EqBits (x y i q r s t u v a b : ℕ) : Prop :=
  x=(2*q+1)*2^i+r ∧ r+s+1=2^i ∧ y=(2*t+1)*2^i+u ∧ u+v+1=2^i ∧ a+b+1=2^i

private def Pick (x i q r s : ℕ) : Prop := x=(2*q+1)*2^i+r ∧ r+s+1=2^i

private theorem decode (h : Pick x i q r s) :
    x.testBit i = true ∧ q = x/2^i/2 ∧ r = x%2^i ∧ s = 2^i-1-x%2^i := by
  have pos := Nat.two_pow_pos i
  obtain ⟨e,f⟩ := h
  have hr : r < 2^i := by omega
  have dv : x / 2^i = 2*q+1 := by
    rw [e,add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt hr,zero_add]
  have md : x % 2^i = r := by rw [e,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hr]
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,dv,md]
  omega

private theorem encode (h : x.testBit i = true) :
    Pick x i (x/2^i/2) (x%2^i) (2^i-1-x%2^i) := by
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at h
  have md := Nat.mod_lt x (Nat.two_pow_pos i)
  refine ⟨?_,by omega⟩
  rw [show 2*(x/2^i/2)+1 = x/2^i by omega,mul_comm,Nat.div_add_mod]

private theorem active (h : x.testBit i = true) : 2^i ≤ x :=
  le_of_not_gt fun lt => by rw [Nat.testBit_lt_two_pow lt] at h;contradiction

private theorem slice (hx : x < n) (i c : ℕ) :
    (∑ q ∈ range n, ∑ r ∈ range n, ∑ s ∈ range n,
      if Pick x i q r s then c else 0) = if x.testBit i then c else 0 := by
  by_cases h : x.testBit i = true
  · have hq := Nat.div_le_self x (2^i)
    have hr := Nat.mod_lt x (Nat.two_pow_pos i)
    have lg := (active h).trans_lt hx
    have iff (q r s : ℕ) : Pick x i q r s ↔
        q = x/2^i/2 ∧ r = x%2^i ∧ s = 2^i-1-x%2^i := by
      refine ⟨fun e => (decode e).2,?_⟩
      rintro ⟨rfl,rfl,rfl⟩
      exact encode h
    rw [if_pos h,sum_eq_single_of_mem (x/2^i/2) (mem_range.mpr (by omega))]
    · rw [sum_eq_single_of_mem (x%2^i) (mem_range.mpr (by omega))]
      · rw [sum_eq_single_of_mem (2^i-1-x%2^i) (mem_range.mpr (by omega))]
        · exact if_pos (encode h)
        intro s _ hs
        simp [iff,hs]
      intro r _ hr
      simp [iff,hr]
    intro q _ hq
    simp [iff,hq]
  have no (q r s : ℕ) : ¬ Pick x i q r s := fun e => h (decode e).1
  simp [no,h]

private theorem many (m : ℕ) (hm : m ≤ n) :
    (∑ a ∈ range n, ∑ b ∈ range n, if a+b+1=m then 1 else 0) = m := by
  have row (a : ℕ) : (∑ b ∈ range n, if a+b+1=m then 1 else 0) =
      if a < m then 1 else 0 := by
    by_cases h : a < m
    · rw [sum_eq_single_of_mem (m-1-a) (mem_range.mpr (by omega))]
      · simp [h,show a+(m-1-a)+1=m by omega]
      exact fun b _ hb => if_neg (by omega)
    have ne (b : ℕ) : a+b+1 ≠ m := by omega
    simp [ne,h]
  simp only [row]
  have e : (range n).filter (· < m) = range m := by ext a;simp;omega
  rw [←sum_filter,e,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,mul_one]

private theorem tally_at (hx : x<n) (hy : y<n) (i : ℕ) :
    (∑ q ∈ range n, ∑ r ∈ range n, ∑ s ∈ range n, ∑ t ∈ range n, ∑ u ∈ range n,
      ∑ v ∈ range n, ∑ a ∈ range n, ∑ b ∈ range n,
      if EqBits x y i q r s t u v a b then 1 else 0) = digit 2 (x &&& y) i * 2^i := by
  let C := ∑ a ∈ range n, ∑ b ∈ range n, if a+b+1=2^i then 1 else 0
  have split (q r s t u v : ℕ) :
      (∑ a ∈ range n, ∑ b ∈ range n, if EqBits x y i q r s t u v a b then 1 else 0) =
      if Pick x i q r s then (if Pick y i t u v then C else 0) else 0 := by
    have e (a b : ℕ) :
        EqBits x y i q r s t u v a b ↔ Pick x i q r s ∧ Pick y i t u v ∧ a+b+1=2^i := by
      simp only [EqBits,Pick,and_assoc]
    by_cases h : Pick x i q r s
    · by_cases l : Pick y i t u v
      · simp [e,h,l,C]
      simp [e,h,l]
    simp [e,h]
  have Q (q r s : ℕ) :
      (∑ t ∈ range n, ∑ u ∈ range n, ∑ v ∈ range n, ∑ a ∈ range n, ∑ b ∈ range n,
        if EqBits x y i q r s t u v a b then 1 else 0) =
      if Pick x i q r s then (if y.testBit i then C else 0) else 0 := by
    simp only [split]
    by_cases h : Pick x i q r s
    · simp only [if_pos h]
      exact slice hy i C
    simp [h]
  simp only [Q,slice hx]
  have a : digit 2 (x &&& y) i = 1 ↔ x.testBit i = true ∧ y.testBit i = true := by
    rw [←Packed.band_spec,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
    rfl
  rcases Nat.mod_two_eq_zero_or_one ((x &&& y) / 2^i) with l|l
  · change digit 2 (x &&& y) i = 0 at l
    rw [l,zero_mul]
    by_cases h : x.testBit i = true
    · have no : ¬ y.testBit i = true := fun f => Nat.zero_ne_one (l.symm.trans (a.mpr ⟨h,f⟩))
      simp [h,no]
    simp [h]
  change digit 2 (x &&& y) i = 1 at l
  obtain ⟨h,g⟩ := a.mp l
  rw [if_pos h,if_pos g,l,one_mul]
  exact many _ ((active h).trans hx.le)

theorem count_bits {x y n : ℕ} (hx : x<n) (hy : y<n) :
    (∑ i ∈ range n, ∑ q ∈ range n, ∑ r ∈ range n, ∑ s ∈ range n, ∑ t ∈ range n,
      ∑ u ∈ range n, ∑ v ∈ range n, ∑ a ∈ range n, ∑ b ∈ range n,
      if EqBits x y i q r s t u v a b then 1 else 0) = x &&& y := by
  simp only [tally_at hx hy]
  exact sum_digit (by decide : 1 < 2)
    (Nat.and_le_left.trans_lt (hx.trans Nat.lt_two_pow_self))

#print axioms count_bits
end E1189.Pure.Tally
