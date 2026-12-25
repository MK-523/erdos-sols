import PureCode
namespace E1189.Pure
open Finset Packed
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {n X Y : ℕ → ℕ}

def overlap (x y : ℕ) :=
  let n := x+y+1
  n^9 - pop (code x y) / (100*n)

theorem ar_overlap (hx : Arith X) (hy : Arith Y) : Arith (fun k => overlap (X k) (Y k)) := by
  have hn := (hx.add hy).add (.lit 1)
  exact (hn.pow (.lit 9)).sub ((ar_pop (ar_code hx hy)).div ((Arith.lit 100).mul hn))

theorem overlap_count (x y : ℕ) :
    let n := x+y+1
    overlap x y = (∑ i ∈ range n, ∑ q ∈ range n, ∑ r ∈ range n, ∑ s ∈ range n, ∑ t ∈ range n, ∑ u ∈ range n, ∑ v ∈ range n, ∑ a ∈ range n, ∑ b ∈ range n, 
      if residual x y i q r s t u v a b = 0 then 1 else 0) := by
  let n := x+y+1
  have tot : (∑ i ∈ range n, ∑ q ∈ range n, ∑ r ∈ range n, ∑ s ∈ range n, ∑ t ∈ range n, ∑ u ∈ range n, ∑ v ∈ range n, ∑ a ∈ range n, ∑ b ∈ range n, 
      if residual x y i q r s t u v a b = 0 then 1 else 0) + (∑ i ∈ range n, ∑ q ∈ range n, ∑ r ∈ range n, ∑ s ∈ range n, ∑ t ∈ range n, ∑ u ∈ range n, ∑ v ∈ range n, ∑ a ∈ range n, ∑ b ∈ range n, 
      if residual x y i q r s t u v a b = 0 then 0 else 1) = n^9 := by
    have aux (d : ℕ) : (if d=0 then 1 else 0) + (if d=0 then 0 else 1) = 1 := by
      split <;> simp
    simp only [←sum_add_distrib,aux,sum_const,card_range,smul_eq_mul]
    ring
  unfold overlap
  dsimp only
  have hw : 0 < 100*n := by unfold n; omega
  rw [num_hits x y,Nat.mul_div_cancel_left _ hw,←tot,Nat.add_sub_cancel]

#print axioms overlap_count
end E1189.Pure
