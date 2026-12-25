import PureWord
namespace E1189.Pure
open Finset Packed
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {n X Y : ℕ → ℕ}

abbrev Nine := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def box (n w : ℕ) (f : Nine) :=
  word n (2^(2*w*n^8)) (fun i =>
  word n (2^(2*w*n^7)) (fun q =>
  word n (2^(2*w*n^6)) (fun r =>
  word n (2^(2*w*n^5)) (fun s =>
  word n (2^(2*w*n^4)) (fun t =>
  word n (2^(2*w*n^3)) (fun u =>
  word n (2^(2*w*n^2)) (fun v =>
  word n (2^(2*w*n^1)) (fun a =>
  word n (2^(2*w*n^0)) (fun b => f i q r s t u v a b)))))))))

end E1189.Pure
