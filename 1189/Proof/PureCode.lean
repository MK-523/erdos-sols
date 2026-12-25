import PureExpand
import PureBoxPop
import PurePop
namespace E1189.Pure
open Finset Packed
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {n X Y : ℕ → ℕ}

def code (x y : ℕ) :=
  let n := x+y+1
  let w := 100*n
  box n w (fun i q r s t u v a b => (2^w-1) * residual x y i q r s t u v a b)

theorem ar_code (hx : Arith X) (hy : Arith Y) : Arith (fun k => code (X k) (Y k)) := by
  let d := fun k => X k + Y k + 1
  let w := fun k => 100 * d k
  have hn : Arith d := (hx.add hy).add (.lit 1)
  have hw : Arith w := (Arith.lit 100).mul hn
  have np : ∀ k, 0 < d k := by intro k; unfold d; omega
  have wp : ∀ k, 0 < w k := by intro k; unfold w; have := np k; omega
  have t := packed_residual hn hw np wp hx hy
  have q := (((Arith.lit 2).pow hw).sub (.lit 1)).mul t
  unfold code
  simp only [box,word_scale]
  exact q

theorem num_hits (x y : ℕ) :
    let n := x+y+1
    pop (code x y) = 100*n * (∑ i ∈ range n, ∑ q ∈ range n, ∑ r ∈ range n, ∑ s ∈ range n, ∑ t ∈ range n, ∑ u ∈ range n, ∑ v ∈ range n, ∑ a ∈ range n, ∑ b ∈ range n, 
      if residual x y i q r s t u v a b = 0 then 0 else 1) := by
  exact box_pop (by omega) (residual_bound (by omega) (by omega))

#print axioms ar_code
#print axioms num_hits
end E1189.Pure
