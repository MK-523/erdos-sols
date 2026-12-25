import DataTree

/-! Compile the count of simultaneous set bits into explicit expression data.
The proof indices give the semantics of each intermediate expression.
The value of the compiler is syntax, independent of the numerical input. -/

namespace E1189.Build.Core
open Finset Packed E1189.Pure
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {n X Y w c : ℕ → ℕ}


/-- Smart constructors with the same interface as the wider arithmetic syntax. -/
abbrev Code.var := E1189.Build.Core.var
abbrev Code.lit := E1189.Build.Core.lit

abbrev Code.add {f g : ℕ → ℕ} (a : Code f) (b : Code g) := E1189.Build.Core.add a b
abbrev Code.sub {f g : ℕ → ℕ} (a : Code f) (b : Code g) := E1189.Build.Core.sub a b
abbrev Code.mul {f g : ℕ → ℕ} (a : Code f) (b : Code g) := E1189.Build.Core.mul a b
abbrev Code.div {f g : ℕ → ℕ} (a : Code f) (b : Code g) := E1189.Build.Core.divide a b
abbrev Code.mod {f g : ℕ → ℕ} (a : Code f) (b : Code g) := E1189.Build.Core.rem a b
abbrev Code.pow {f g : ℕ → ℕ} (a : Code f) (b : Code g) := E1189.Build.Core.pow a b

def mkFeature (g : ℕ → ℕ) : Type := ∀ {n X : ℕ → ℕ},
    Code n → Code X → (∀ k, 1 < X k) → Code (fun k => word (n k) (X k) g)

def mkFeatureOne : mkFeature (fun _ => 1) := by
  intro n X hn hx h
  have E (k : ℕ) : word (n k) (X k) (fun _ => 1) = (X k^n k-1)/(X k-1) := by
    simp [word,geo_sum (h k)]
  simp_rw [E]
  exact ((hx.pow hn).sub (lit 1)).div (hx.sub (lit 1))

def mkFeatureId : mkFeature (fun i => i) := by
  intro n X hn hx h
  have E (k : ℕ) : word (n k) (X k) (fun i => i) = rising (X k) (n k) := (rising_sum (h k)).symm
  simp_rw [E]
  unfold rising
  exact ((hn.mul (hx.pow hn)).sub (hx.mul
    (((hx.pow hn).sub (lit 1)).div (hx.sub (lit 1))))).div (hx.sub (lit 1))

def mkFeatureSq : mkFeature (fun i => i*i) := by
  intro n X hn hx h
  have T := mkFeatureId hn hx h
  have S := mkFeatureOne hn hx h
  have E (k : ℕ) := word_two (h k) (n k)
  simp_rw [E,fun k => rising_sum (h k),fun k => geo_sum (h k)]
  simp only [word,one_mul] at T S
  exact (((hn.mul hn).mul (hx.pow hn)).sub (hx.mul (((lit 2).mul T).add S))).div (hx.sub (lit 1))

def mkFeaturePow (c : ℕ) (hc : 0 < c) : mkFeature (fun i => c^i) := by
  intro n X hn hx h
  have H (k : ℕ) : 1 < c * X k := (h k).trans_le (Nat.le_mul_of_pos_left _ hc)
  have T := mkFeatureOne hn ((lit c).mul hx) H
  simpa only [word,one_mul,mul_pow] using T

def mkPackedfn (n w : ℕ → ℕ) (f : ℕ → Nine) := Code (fun k => box (n k) (w k) (f k))

def mkPlus {f g : ℕ → Nine} (a : mkPackedfn n w f) (b : mkPackedfn n w g) :
    mkPackedfn n w (fun k i q r s t u v a b => f k i q r s t u v a b + g k i q r s t u v a b) := by
  unfold mkPackedfn
  simp only [box,word_add]
  exact Code.add a b

def AxisWord (n w : ℕ → ℕ) (j : ℕ) (g : ℕ → ℕ) :=
  Code (fun k => word (n k) (2^(2*w k*(n k)^j)) g)

def mkBoxed {fi fq fr fs ft fu fv fa fb : ℕ → ℕ}
    (hc : Code c)
    (hfi : AxisWord n w 8 fi) (hfq : AxisWord n w 7 fq) (hfr : AxisWord n w 6 fr) (hfs : AxisWord n w 5 fs) (hft : AxisWord n w 4 ft) (hfu : AxisWord n w 3 fu) (hfv : AxisWord n w 2 fv) (hfa : AxisWord n w 1 fa) (hfb : AxisWord n w 0 fb) :
    mkPackedfn n w (fun k i q r s t u v a b => c k * fi i * fq q * fr r * fs s * ft t * fu u * fv v * fa a * fb b) := by
  unfold mkPackedfn
  simp only [box,word_right,word_scale]
  unfold AxisWord at *
  exact hc |>.mul hfi |>.mul hfq |>.mul hfr |>.mul hfs |>.mul hft |>.mul hfu |>.mul hfv |>.mul hfa |>.mul hfb

def mkMinus {f g F : ℕ → Nine}
    (h : ∀ k i q r s t u v a b, f k i q r s t u v a b + g k i q r s t u v a b = F k i q r s t u v a b)
    (a : mkPackedfn n w F) (b : mkPackedfn n w g) : mkPackedfn n w f := by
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
  unfold mkPackedfn
  rw [H]
  exact Code.sub a b

def mkPackedResidual {w : ℕ → ℕ}
    (hn : Code n) (hw : Code w) (np : ∀ k, 0<n k) (wp : ∀ k, 0<w k)
    (hX : Code X) (hY : Code Y) :
    mkPackedfn n w (fun k => residual (X k) (Y k)) := by
  have o : mkFeature (fun _ => 1) := mkFeatureOne
  have l : mkFeature (fun i => i) := mkFeatureId
  have l2 : mkFeature (fun i => i*i) := mkFeatureSq
  have j : mkFeature (fun i => 2^i) := mkFeaturePow 2 (by decide)
  have j2 : mkFeature (fun i => 4^i) := mkFeaturePow 4 (by decide)
  have e := Code.lit 1
  -- Build each one-dimensional geometric series once, then reuse it.
  have T (j : ℕ) {g : ℕ → ℕ} (hg : mkFeature g) : AxisWord n w j g :=
    hg hn ((Code.lit 2).pow (((Code.lit 2).mul hw).mul (hn.pow (.lit j)))) (fun k =>
      Nat.one_lt_two_pow (by have := np k; have := wp k; positivity))
  let j2_8 := T 8 j2
  let j_8 := T 8 j
  let l2_0 := T 0 l2
  let l2_1 := T 1 l2
  let l2_2 := T 2 l2
  let l2_3 := T 3 l2
  let l2_4 := T 4 l2
  let l2_5 := T 5 l2
  let l2_6 := T 6 l2
  let l2_7 := T 7 l2
  let l_0 := T 0 l
  let l_1 := T 1 l
  let l_2 := T 2 l
  let l_3 := T 3 l
  let l_4 := T 4 l
  let l_5 := T 5 l
  let l_6 := T 6 l
  let l_7 := T 7 l
  let o_0 := T 0 o
  let o_1 := T 1 o
  let o_2 := T 2 o
  let o_3 := T 3 o
  let o_4 := T 4 o
  let o_5 := T 5 o
  let o_6 := T 6 o
  let o_7 := T 7 o
  let o_8 := T 8 o
  have w1 := mkBoxed (Code.mul (Code.mul e hX) hX) o_8 o_7 o_6 o_5 o_4 o_3 o_2 o_1 o_0
  have w2 := mkBoxed (Code.lit 4) j2_8 l2_7 o_6 o_5 o_4 o_3 o_2 o_1 o_0
  have w3 := mkBoxed (Code.lit 4) j2_8 l_7 o_6 o_5 o_4 o_3 o_2 o_1 o_0
  have w4 := mkBoxed (Code.lit 4) j_8 l_7 l_6 o_5 o_4 o_3 o_2 o_1 o_0
  have w5 := mkBoxed (Code.lit 5) j2_8 o_7 o_6 o_5 o_4 o_3 o_2 o_1 o_0
  have w6 := mkBoxed (Code.lit 2) j_8 o_7 l_6 o_5 o_4 o_3 o_2 o_1 o_0
  have w7 := mkBoxed (Code.lit 2) o_8 o_7 l2_6 o_5 o_4 o_3 o_2 o_1 o_0
  have w8 := mkBoxed (Code.lit 2) o_8 o_7 l_6 l_5 o_4 o_3 o_2 o_1 o_0
  have w9 := mkBoxed (Code.lit 2) o_8 o_7 l_6 o_5 o_4 o_3 o_2 o_1 o_0
  have w10 := mkBoxed e o_8 o_7 o_6 l2_5 o_4 o_3 o_2 o_1 o_0
  have w11 := mkBoxed (Code.lit 2) o_8 o_7 o_6 l_5 o_4 o_3 o_2 o_1 o_0
  have w12 := mkBoxed (Code.lit 3) o_8 o_7 o_6 o_5 o_4 o_3 o_2 o_1 o_0
  have w13 := mkBoxed (Code.mul (Code.mul e hY) hY) o_8 o_7 o_6 o_5 o_4 o_3 o_2 o_1 o_0
  have w14 := mkBoxed (Code.lit 4) j2_8 o_7 o_6 o_5 l2_4 o_3 o_2 o_1 o_0
  have w15 := mkBoxed (Code.lit 4) j2_8 o_7 o_6 o_5 l_4 o_3 o_2 o_1 o_0
  have w16 := mkBoxed (Code.lit 4) j_8 o_7 o_6 o_5 l_4 l_3 o_2 o_1 o_0
  have w17 := mkBoxed (Code.lit 2) j_8 o_7 o_6 o_5 o_4 l_3 o_2 o_1 o_0
  have w18 := mkBoxed (Code.lit 2) o_8 o_7 o_6 o_5 o_4 l2_3 o_2 o_1 o_0
  have w19 := mkBoxed (Code.lit 2) o_8 o_7 o_6 o_5 o_4 l_3 l_2 o_1 o_0
  have w20 := mkBoxed (Code.lit 2) o_8 o_7 o_6 o_5 o_4 l_3 o_2 o_1 o_0
  have w21 := mkBoxed e o_8 o_7 o_6 o_5 o_4 o_3 l2_2 o_1 o_0
  have w22 := mkBoxed (Code.lit 2) o_8 o_7 o_6 o_5 o_4 o_3 l_2 o_1 o_0
  have w23 := mkBoxed e o_8 o_7 o_6 o_5 o_4 o_3 o_2 l2_1 o_0
  have w24 := mkBoxed (Code.lit 2) o_8 o_7 o_6 o_5 o_4 o_3 o_2 l_1 l_0
  have w25 := mkBoxed (Code.lit 2) o_8 o_7 o_6 o_5 o_4 o_3 o_2 l_1 o_0
  have w26 := mkBoxed e o_8 o_7 o_6 o_5 o_4 o_3 o_2 o_1 l2_0
  have w27 := mkBoxed (Code.lit 2) o_8 o_7 o_6 o_5 o_4 o_3 o_2 o_1 l_0
  have w28 := mkBoxed (Code.mul (Code.lit 4) hX) j_8 l_7 o_6 o_5 o_4 o_3 o_2 o_1 o_0
  have w29 := mkBoxed (Code.mul (Code.lit 2) hX) j_8 o_7 o_6 o_5 o_4 o_3 o_2 o_1 o_0
  have w30 := mkBoxed (Code.mul (Code.lit 2) hX) o_8 o_7 l_6 o_5 o_4 o_3 o_2 o_1 o_0
  have w31 := mkBoxed (Code.lit 2) j_8 o_7 l_6 o_5 o_4 o_3 o_2 o_1 o_0
  have w32 := mkBoxed (Code.lit 2) j_8 o_7 o_6 l_5 o_4 o_3 o_2 o_1 o_0
  have w33 := mkBoxed (Code.lit 6) j_8 o_7 o_6 o_5 o_4 o_3 o_2 o_1 o_0
  have w34 := mkBoxed (Code.mul (Code.lit 4) hY) j_8 o_7 o_6 o_5 l_4 o_3 o_2 o_1 o_0
  have w35 := mkBoxed (Code.mul (Code.lit 2) hY) j_8 o_7 o_6 o_5 o_4 o_3 o_2 o_1 o_0
  have w36 := mkBoxed (Code.mul (Code.lit 2) hY) o_8 o_7 o_6 o_5 o_4 l_3 o_2 o_1 o_0
  have w37 := mkBoxed (Code.lit 2) j_8 o_7 o_6 o_5 o_4 l_3 o_2 o_1 o_0
  have w38 := mkBoxed (Code.lit 2) j_8 o_7 o_6 o_5 o_4 o_3 l_2 o_1 o_0
  have w39 := mkBoxed (Code.lit 2) j_8 o_7 o_6 o_5 o_4 o_3 o_2 l_1 o_0
  have w40 := mkBoxed (Code.lit 2) j_8 o_7 o_6 o_5 o_4 o_3 o_2 o_1 l_0
  refine mkMinus ?_ (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus w1 w2) w3) w4) w5) w6) w7) w8) w9) w10) w11) w12) w13) w14) w15) w16) w17) w18) w19) w20) w21) w22) w23) w24) w25) w26) w27) (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus (mkPlus w28 w29) w30) w31) w32) w33) w34) w35) w36) w37) w38) w39) w40)
  intro k i q r s t u v a b
  simp only [residual,one_mul,mul_one,show 4^i = (2^i)^2 from by rw [←pow_mul,Nat.mul_comm,pow_mul]; rfl]
  calc
    _ = (gap (X k) ((2*q+1)*2^i+r) + 2*(X k)*((2*q+1)*2^i+r)) +
        (gap ((r+s+1)) (2^i) + 2*((r+s+1))*(2^i)) +
        (gap (Y k) ((2*t+1)*2^i+u) + 2*(Y k)*((2*t+1)*2^i+u)) +
        (gap ((u+v+1)) (2^i) + 2*((u+v+1))*(2^i)) +
        (gap ((a+b+1)) (2^i) + 2*((a+b+1))*(2^i)) := by ring
    _ = _ := by simp only [gap_add]; ring

def mkArVal {f : ℕ → ℕ} (hf : Code f) : Code (fun k => padicValNat 2 (f k)) := by
  simp only [←valuation_spec]
  have a := hf.add ((Code.lit 0).pow hf)
  have X := a.add (Code.lit 2)
  have b := (Code.lit 2).pow a
  have t := X.pow b
  have g := ((((t.pow a).sub (Code.lit 1)).div (t.sub (Code.lit 1))).mod
    ((X.pow a).sub (Code.lit 1))).mod X
  have m := ((Code.lit 2).pow X).sub (Code.lit 1)
  exact ((g.pow X).mod (m.pow (Code.lit 2))).div m

def mkArCentral {f : ℕ → ℕ} (hf : Code f) :
    Code (fun k => (f k + f k).choose (f k)) := by
  have hm := Code.add hf hf
  have hQ := Code.pow (Code.lit 2) (Code.add hm (Code.lit 1))
  have z := Code.mod (Code.div (Code.pow (Code.add hQ (Code.lit 1)) hm)
    (Code.pow hQ hf)) hQ
  have eq (n : ℕ) :
      (2^(n+n+1)+1)^(n+n) / (2^(n+n+1))^n % 2^(n+n+1) = (n+n).choose n :=
    binomial_digit (Nat.le_add_right n n)
  simpa only [eq] using z

def mkArPop {f : ℕ → ℕ} (hf : Code f) : Code (fun k => pop (f k)) := by
  simpa only [pop_central] using mkArVal (mkArCentral hf)

def mkArCode (hx : Code X) (hy : Code Y) : Code (fun k => code (X k) (Y k)) := by
  let d := fun k => X k + Y k + 1
  let w := fun k => 100 * d k
  have hn : Code d := (hx.add hy).add (.lit 1)
  have hw : Code w := (Code.lit 100).mul hn
  have np : ∀ k, 0 < d k := by intro k; unfold d; omega
  have wp : ∀ k, 0 < w k := by intro k; unfold w; have := np k; omega
  have t := mkPackedResidual hn hw np wp hx hy
  have q := (((Code.lit 2).pow hw).sub (.lit 1)).mul t
  unfold code
  simp only [box,word_scale]
  exact q

def mkArOverlap (hx : Code X) (hy : Code Y) : Code (fun k => overlap (X k) (Y k)) := by
  have hn := (hx.add hy).add (.lit 1)
  exact (hn.pow (.lit 9)).sub ((mkArPop (mkArCode hx hy)).div ((Code.lit 100).mul hn))

def Code.band (hx : Code X) (hy : Code Y) : Code (fun k => X k &&& Y k) := by
  simp_rw [← overlap_eq]
  exact mkArOverlap hx hy

#print axioms Code.band
end E1189.Build.Core
