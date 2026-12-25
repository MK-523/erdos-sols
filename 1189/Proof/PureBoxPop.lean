import PureBox
import PureDigits
/-! Iterating the blockwise binary digit count over a nine-dimensional box. -/
namespace E1189.Pure
open Finset
set_option maxHeartbeats 2700000
set_option maxRecDepth 6000

private theorem concat {n W : ℕ} {f : ℕ → ℕ}
    (hf : ∀ i < n, f i < 2^W) :
    word n (2^W) f < 2^(W*n) ∧
    pop (word n (2^W) f) = ∑ i ∈ range n, pop (f i) := by
  unfold word
  induction n with
  | zero => simp [pop]
  | succ n ih =>
    obtain ⟨lo,e⟩ := ih (fun i hi => hf i (by omega))
    have h := Nat.mul_le_mul_left (2^(W*n)) (hf n (Nat.lt_succ_self n))
    rw [Nat.mul_succ] at h
    rw [sum_range_succ,sum_range_succ,←pow_mul,Nat.mul_comm (f n)]
    constructor
    · rw [Nat.mul_succ W n,pow_add]
      omega
    rw [pop_join lo,e]

private theorem layer {w n r : ℕ} {f c : ℕ → ℕ}
    (hf : ∀ i < n, f i < 2^(2*w*n^r) ∧ pop (f i) = w * c i) :
    word n (2^(2*w*n^r)) f < 2^(2*w*n^(r+1)) ∧
    pop (word n (2^(2*w*n^r)) f) = w * ∑ i ∈ range n, c i := by
  have h := concat (f:=f) (fun i hi => (hf i hi).1)
  rw [pow_succ n r,←Nat.mul_assoc (2*w),h.2,mul_sum]
  exact ⟨h.1,sum_congr rfl (fun i hi => (hf i (mem_range.mp hi)).2)⟩

theorem box_pop {n w : ℕ} {f : Nine} (hw : 0 < w)
    (hf : ∀ i < n, ∀ q < n, ∀ r < n, ∀ s < n, ∀ t < n, ∀ u < n, ∀ v < n, ∀ a < n, ∀ b < n, 
      f i q r s t u v a b < 2^w) :
    pop (box n w (fun i q r s t u v a b => (2^w-1) * f i q r s t u v a b)) =
      w * (∑ i ∈ range n, ∑ q ∈ range n, ∑ r ∈ range n, ∑ s ∈ range n, 
      ∑ t ∈ range n, ∑ u ∈ range n, ∑ v ∈ range n, ∑ a ∈ range n, ∑ b ∈ range n, 
      if f i q r s t u v a b = 0 then 0 else 1) := by
  suffices h :
      box n w (fun i q r s t u v a b => (2^w-1) * f i q r s t u v a b) < 2^(2*w*n^9) ∧
      pop (box n w (fun i q r s t u v a b => (2^w-1) * f i q r s t u v a b)) =
      w * (∑ i ∈ range n, ∑ q ∈ range n, ∑ r ∈ range n, ∑ s ∈ range n, 
      ∑ t ∈ range n, ∑ u ∈ range n, ∑ v ∈ range n, ∑ a ∈ range n, ∑ b ∈ range n, 
      if f i q r s t u v a b = 0 then 0 else 1) from h.2
  unfold box
  refine layer (r:=8) (fun i hi => ?_)
  refine layer (r:=7) (fun q hq => ?_)
  refine layer (r:=6) (fun r hr => ?_)
  refine layer (r:=5) (fun s hs => ?_)
  refine layer (r:=4) (fun t ht => ?_)
  refine layer (r:=3) (fun u hu => ?_)
  refine layer (r:=2) (fun v hv => ?_)
  refine layer (r:=1) (fun a ha => ?_)
  refine layer (r:=0) (fun b hb => ?_)
  have h := hf i hi q hq r hr s hs t ht u hu v hv a ha b hb
  have p : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  constructor
  · rw [pow_zero,Nat.mul_one,two_mul,pow_add]
    exact (Nat.mul_le_mul_left _ h.le).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by omega : 2^w-1 < 2^w) (by omega))
  rw [pop_stamp h]
  split <;> simp

#print axioms box_pop
end E1189.Pure
