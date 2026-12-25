import PureBox
namespace E1189.Pure
open Finset Packed
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {n X Y : ℕ → ℕ}

variable {w c : ℕ → ℕ}

theorem word_right (n X b : ℕ) (g : ℕ → ℕ) :
    word n X (fun i => g i*b) = word n X g * b := by
  rw [Nat.mul_comm _ b,←word_scale]
  simp only [Nat.mul_comm b]

def PackedFn (n w : ℕ → ℕ) (f : ℕ → Nine) := Arith (fun k => box (n k) (w k) (f k))

theorem plus {f g : ℕ → Nine} (a : PackedFn n w f) (b : PackedFn n w g) :
    PackedFn n w (fun k i q r s t u v a b => f k i q r s t u v a b + g k i q r s t u v a b) := by
  unfold PackedFn
  simp only [box,word_add]
  exact Arith.add a b

theorem boxed {fi fq fr fs ft fu fv fa fb : ℕ → ℕ}
    (hn : Arith n) (hw : Arith w) (np : ∀ k, 0<n k) (wp : ∀ k, 0<w k)
    (hc : Arith c)
    (hfi : Feature fi) (hfq : Feature fq) (hfr : Feature fr) (hfs : Feature fs) (hft : Feature ft) (hfu : Feature fu) (hfv : Feature fv) (hfa : Feature fa) (hfb : Feature fb) :
    PackedFn n w (fun k i q r s t u v a b => c k * fi i * fq q * fr r * fs s * ft t * fu u * fv v * fa a * fb b) := by
  have T (j : ℕ) {g : ℕ → ℕ} (hg : Feature g) :=
    hg hn ((Arith.lit 2).pow (((Arith.lit 2).mul hw).mul (hn.pow (.lit j)))) (fun k =>
      Nat.one_lt_two_pow (by have := np k; have := wp k; positivity))
  unfold PackedFn
  simp only [box,word_right,word_scale]
  exact hc |>.mul (T 8 hfi) |>.mul (T 7 hfq) |>.mul (T 6 hfr) |>.mul (T 5 hfs) |>.mul (T 4 hft) |>.mul (T 3 hfu) |>.mul (T 2 hfv) |>.mul (T 1 hfa) |>.mul (T 0 hfb)

theorem minus {f g F : ℕ → Nine}
    (h : ∀ k i q r s t u v a b, f k i q r s t u v a b + g k i q r s t u v a b = F k i q r s t u v a b)
    (a : PackedFn n w F) (b : PackedFn n w g) : PackedFn n w f := by
  have E (k : ℕ) : box (n k) (w k) (f k) + box (n k) (w k) (g k) =
      box (n k) (w k) (F k) := by
    have H : F k = (fun i q r s t u v a b => f k i q r s t u v a b + g k i q r s t u v a b) := by
      funext i q r s t u v a b
      exact (h k i q r s t u v a b).symm
    rw [H]
    simp only [box,word_add]
  have H : (fun k => box (n k) (w k) (f k)) =
      fun k => box (n k) (w k) (F k) - box (n k) (w k) (g k) := by
    funext k
    have := E k
    omega
  unfold PackedFn
  rw [H]
  exact Arith.sub a b

end E1189.Pure
