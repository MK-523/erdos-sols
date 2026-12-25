import PureMono
import PureResidual
namespace E1189.Pure
open Finset Packed
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {n X Y : ℕ → ℕ}

theorem packed_residual {w : ℕ → ℕ}
    (hn : Arith n) (hw : Arith w) (np : ∀ k, 0<n k) (wp : ∀ k, 0<w k)
    (hX : Arith X) (hY : Arith Y) :
    PackedFn n w (fun k => residual (X k) (Y k)) := by
  have o : Feature (fun _ => 1) := feature_one
  have l : Feature (fun i => i) := feature_id
  have l2 : Feature (fun i => i*i) := feature_sq
  have j : Feature (fun i => 2^i) := feature_pow 2 (by decide)
  have j2 : Feature (fun i => 4^i) := feature_pow 4 (by decide)
  have e := Arith.lit 1
  have w1 := boxed hn hw np wp (Arith.mul (Arith.mul e hX) hX) o o o o o o o o o
  have w2 := boxed hn hw np wp (Arith.lit 4) j2 l2 o o o o o o o
  have w3 := boxed hn hw np wp (Arith.lit 4) j2 l o o o o o o o
  have w4 := boxed hn hw np wp (Arith.lit 4) j l l o o o o o o
  have w5 := boxed hn hw np wp (Arith.lit 5) j2 o o o o o o o o
  have w6 := boxed hn hw np wp (Arith.lit 2) j o l o o o o o o
  have w7 := boxed hn hw np wp (Arith.lit 2) o o l2 o o o o o o
  have w8 := boxed hn hw np wp (Arith.lit 2) o o l l o o o o o
  have w9 := boxed hn hw np wp (Arith.lit 2) o o l o o o o o o
  have w10 := boxed hn hw np wp e o o o l2 o o o o o
  have w11 := boxed hn hw np wp (Arith.lit 2) o o o l o o o o o
  have w12 := boxed hn hw np wp (Arith.lit 3) o o o o o o o o o
  have w13 := boxed hn hw np wp (Arith.mul (Arith.mul e hY) hY) o o o o o o o o o
  have w14 := boxed hn hw np wp (Arith.lit 4) j2 o o o l2 o o o o
  have w15 := boxed hn hw np wp (Arith.lit 4) j2 o o o l o o o o
  have w16 := boxed hn hw np wp (Arith.lit 4) j o o o l l o o o
  have w17 := boxed hn hw np wp (Arith.lit 2) j o o o o l o o o
  have w18 := boxed hn hw np wp (Arith.lit 2) o o o o o l2 o o o
  have w19 := boxed hn hw np wp (Arith.lit 2) o o o o o l l o o
  have w20 := boxed hn hw np wp (Arith.lit 2) o o o o o l o o o
  have w21 := boxed hn hw np wp e o o o o o o l2 o o
  have w22 := boxed hn hw np wp (Arith.lit 2) o o o o o o l o o
  have w23 := boxed hn hw np wp e o o o o o o o l2 o
  have w24 := boxed hn hw np wp (Arith.lit 2) o o o o o o o l l
  have w25 := boxed hn hw np wp (Arith.lit 2) o o o o o o o l o
  have w26 := boxed hn hw np wp e o o o o o o o o l2
  have w27 := boxed hn hw np wp (Arith.lit 2) o o o o o o o o l
  have w28 := boxed hn hw np wp (Arith.mul (Arith.lit 4) hX) j l o o o o o o o
  have w29 := boxed hn hw np wp (Arith.mul (Arith.lit 2) hX) j o o o o o o o o
  have w30 := boxed hn hw np wp (Arith.mul (Arith.lit 2) hX) o o l o o o o o o
  have w31 := boxed hn hw np wp (Arith.lit 2) j o l o o o o o o
  have w32 := boxed hn hw np wp (Arith.lit 2) j o o l o o o o o
  have w33 := boxed hn hw np wp (Arith.lit 6) j o o o o o o o o
  have w34 := boxed hn hw np wp (Arith.mul (Arith.lit 4) hY) j o o o l o o o o
  have w35 := boxed hn hw np wp (Arith.mul (Arith.lit 2) hY) j o o o o o o o o
  have w36 := boxed hn hw np wp (Arith.mul (Arith.lit 2) hY) o o o o o l o o o
  have w37 := boxed hn hw np wp (Arith.lit 2) j o o o o l o o o
  have w38 := boxed hn hw np wp (Arith.lit 2) j o o o o o l o o
  have w39 := boxed hn hw np wp (Arith.lit 2) j o o o o o o l o
  have w40 := boxed hn hw np wp (Arith.lit 2) j o o o o o o o l
  refine minus ?_ (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus w1 w2) w3) w4) w5) w6) w7) w8) w9) w10) w11) w12) w13) w14) w15) w16) w17) w18) w19) w20) w21) w22) w23) w24) w25) w26) w27) (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus w28 w29) w30) w31) w32) w33) w34) w35) w36) w37) w38) w39) w40)
  intro k i q r s t u v a b
  simp only [residual,one_mul,mul_one,show 4^i = (2^i)^2 from by rw [←pow_mul,Nat.mul_comm,pow_mul]; rfl]
  calc
    _ = (gap (X k) ((2*q+1)*2^i+r) + 2*(X k)*((2*q+1)*2^i+r)) +
        (gap ((r+s+1)) (2^i) + 2*((r+s+1))*(2^i)) +
        (gap (Y k) ((2*t+1)*2^i+u) + 2*(Y k)*((2*t+1)*2^i+u)) +
        (gap ((u+v+1)) (2^i) + 2*((u+v+1))*(2^i)) +
        (gap ((a+b+1)) (2^i) + 2*((a+b+1))*(2^i)) := by ring
    _ = _ := by simp only [gap_add]; ring

#print axioms packed_residual
end E1189.Pure
