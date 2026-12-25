import FixedAll

/-! A syntactic certificate for the fixed formula.
The index of Term is the function denoted by the expression. Each constructor is
one permitted node, with no iteration, oracle, or arbitrary function application. -/
namespace E1189

inductive Term : (ℕ → ℕ) → Prop
  | var : Term (fun k => k)
  | lit (c : ℕ) : Term (fun _ => c)
  | add {f g : ℕ → ℕ} : Term f → Term g → Term (fun k => f k + g k)
  | sub {f g : ℕ → ℕ} : Term f → Term g → Term (fun k => f k - g k)
  | mul {f g : ℕ → ℕ} : Term f → Term g → Term (fun k => f k * g k)
  | div {f g : ℕ → ℕ} : Term f → Term g → Term (fun k => f k / g k)
  | mod {f g : ℕ → ℕ} : Term f → Term g → Term (fun k => f k % g k)
  | pow {f g : ℕ → ℕ} : Term f → Term g → Term (fun k => f k ^ g k)
  | band {f g : ℕ → ℕ} : Term f → Term g → Term (fun k => f k &&& g k)
  | bor {f g : ℕ → ℕ} : Term f → Term g → Term (fun k => f k ||| g k)
  | bxor {f g : ℕ → ℕ} : Term f → Term g → Term (fun k => f k ^^^ g k)

namespace Term
open Packed Packed.Fixed Packed.Convolution
set_option maxHeartbeats 1200000

theorem of_stripe {N b s r : ℕ → ℕ}
    (hN : Term N) (hb : Term b) (hs : Term s) (hr : Term r) :
    Term (fun t => stripe (N t) (b t) (s t) (r t)) := by
  have result := mul (div (sub (pow (lit 2) (mul (mul hs hb) hN)) (lit 1)) (sub (pow (lit 2) (mul
    hs hb)) (lit 1))) (mul (sub (pow (lit 2) hs) (lit 1)) (pow (lit 2) (mul hs hr)))
  exact result

theorem of_ones {N : ℕ → ℕ}
    (hN : Term N) :
    Term (fun t => ones (N t)) := by
  have result := sub (pow (lit 2) hN) (lit 1)
  exact result

theorem of_rev {N w : ℕ → ℕ}
    (hN : Term N) (hw : Term w) :
    Term (fun t => rev (N t) (w t)) := by
  have result := bxor (of_ones hN) hw
  exact result

theorem of_lowMask {N b : ℕ → ℕ}
    (hN : Term N) (hb : Term b) :
    Term (fun t => lowMask (N t) (b t)) := by
  have result := bxor (sub (pow (lit 2) (mul hN hb)) (lit 1)) (of_stripe (mul hN hb) hb (lit 1)
    (sub hb (lit 1)))
  exact result

theorem of_anyBit {N b w : ℕ → ℕ}
    (hN : Term N) (hb : Term b) (hw : Term w) :
    Term (fun t => anyBit (N t) (b t) (w t)) := by
  have result := bor hw (add (band hw (of_lowMask hN hb)) (of_lowMask hN hb))
  exact result

theorem of_marker {N s : ℕ → ℕ}
    (hN : Term N) (hs : Term s) :
    Term (fun t => marker (N t) (s t)) := by
  have result := of_stripe (mul hN hs) hs (lit 1) (sub hs (lit 1))
  exact result

theorem of_collapse {N b s w : ℕ → ℕ}
    (hN : Term N) (hb : Term b) (hs : Term s) (hw : Term w) :
    Term (fun t => collapse (N t) (b t) (s t) (w t)) := by
  have result := of_anyBit hN (mul hb hs) (band (of_marker (mul hN hb) hs) hw)
  exact result

theorem of_every {N b s w : ℕ → ℕ}
    (hN : Term N) (hb : Term b) (hs : Term s) (hw : Term w) :
    Term (fun t => every (N t) (b t) (s t) (w t)) := by
  have result := of_rev (mul hN (mul hb hs)) (of_collapse hN hb hs (of_rev (mul (mul hN hb) hs)
    hw))
  exact result

theorem of_G {N Q s : ℕ → ℕ}
    (hN : Term N) (hQ : Term Q) (hs : Term s) :
    Term (fun t => G (N t) (Q t) (s t)) := by
  have result := div (sub (pow (pow hQ hs) hN) (lit 1)) (sub (pow hQ hs) (lit 1))
  exact result

theorem of_mask {N Q s : ℕ → ℕ}
    (hN : Term N) (hQ : Term Q) (hs : Term s) :
    Term (fun t => mask (N t) (Q t) (s t)) := by
  have result := mul (sub hQ (lit 1)) (of_G hN hQ hs)
  exact result

theorem of_pmul {N w X Y : ℕ → ℕ}
    (hN : Term N) (hw : Term w) (hX : Term X) (hY : Term Y) :
    Term (fun t => pmul (N t) (w t) (X t) (Y t)) := by
  have hQ := pow (lit 2) hw
  have hA := band (mul hY (of_G hN hQ hN)) (of_mask hN hQ (add hN (lit 1)))
  have hD := band (mul hX hA) (of_mask hN hQ (add hN (lit 2)))
  have result := mod (div (mul hD (of_G hN hQ (add hN (lit 1)))) (pow hQ (mul (add hN (lit 1))
    (sub hN (lit 1))))) (pow hQ hN)
  exact result

theorem of_pmul' {N w X Y : ℕ → ℕ}
    (hN : Term N) (hw : Term w) (hX : Term X) (hY : Term Y) :
    Term (fun t => pmul' (N t) (w t) (X t) (Y t)) := by
  have result := of_pmul hN hw (mod hX (pow (pow (lit 2) hw) hN)) (mod hY (pow (pow (lit 2) hw)
    hN))
  exact result

theorem of_laneCycle {N Q s b Y : ℕ → ℕ}
    (hN : Term N) (hQ : Term Q) (hs : Term s) (hb : Term b) (hY : Term Y) :
    Term (fun t => laneCycle (N t) (Q t) (s t) (b t) (Y t)) := by
  have hR := pow hQ hs
  have result := mod (mul (mul (div (sub (pow hQ hs) (lit 1)) (sub hQ (lit 1))) hY) (div (sub (pow
    (pow hR hb) hN) (lit 1)) (sub (pow hR hb) (lit 1)))) (pow hQ hN)
  exact result

theorem of_rising {R b : ℕ → ℕ}
    (hR : Term R) (hb : Term b) :
    Term (fun t => rising (R t) (b t)) := by
  have result := div (sub (mul hb (pow hR hb)) (mul hR (div (sub (pow hR hb) (lit 1)) (sub hR (lit
    1))))) (sub hR (lit 1))
  exact result

theorem of_falling {R b B : ℕ → ℕ}
    (hR : Term R) (hb : Term b) (hB : Term B) :
    Term (fun t => falling (R t) (b t) (B t)) := by
  have result := add (div (sub (pow hR hb) (pow hB hb)) (sub hR hB)) (div (lit 1) (add (sub hR hB)
    (lit 1)))
  exact result

theorem of_ladder {N w s b : ℕ → ℕ}
    (hN : Term N) (hw : Term w) (hs : Term s) (hb : Term b) :
    Term (fun t => ladder (N t) (w t) (s t) (b t)) := by
  have result := of_laneCycle hN (pow (lit 2) hw) hs hb (of_rising (pow (pow (lit 2) hw) hs) hb)
  exact result

theorem of_ladderPow {N w s b B : ℕ → ℕ}
    (hN : Term N) (hw : Term w) (hs : Term s) (hb : Term b) (hB : Term B) :
    Term (fun t => ladderPow (N t) (w t) (s t) (b t) (B t)) := by
  have result := of_laneCycle hN (pow (lit 2) hw) hs hb (of_falling (pow (pow (lit 2) hw) hs) hb
    hB)
  exact result

theorem of_equalLane {N w X Y : ℕ → ℕ}
    (hN : Term N) (hw : Term w) (hX : Term X) (hY : Term Y) :
    Term (fun t => equalLane (N t) (w t) (X t) (Y t)) := by
  have result := of_rev (mul hN hw) (of_anyBit hN hw (bxor hX hY))
  exact result

theorem of_maskLane {N w r : ℕ → ℕ}
    (hN : Term N) (hw : Term w) (hr : Term r) :
    Term (fun t => maskLane (N t) (w t) (r t)) := by
  have result := mul (of_stripe hN hw (lit 1) (lit 0)) (sub (pow (lit 2) hr) (lit 1))
  exact result

theorem of_cropLane {N w u r X : ℕ → ℕ}
    (hN : Term N) (hw : Term w) (hu : Term u) (hr : Term r) (hX : Term X) :
    Term (fun t => cropLane (N t) (w t) (u t) (r t) (X t)) := by
  have result := band (div hX (pow (lit 2) hu)) (of_maskLane hN hw hr)
  exact result

theorem of_total {B k : ℕ → ℕ}
    (hB : Term B) (hk : Term k) :
    Term (fun t => total (B t) (k t)) := by
  have result := mul (mul (mul (mul (mul (mul hB (pow hB hk)) (add hk (lit 1))) (pow hB hk)) (pow
    (lit 2) hk)) (pow (lit 2) hk)) hk
  exact result

theorem of_width {p k : ℕ → ℕ}
    (hp : Term p) (hk : Term k) :
    Term (fun t => width (p t) (k t)) := by
  have result := add (mul (lit 2) (add (mul hp (add hk (lit 1))) hk)) (lit 2)
  exact result

theorem of_extract {N w p r D P : ℕ → ℕ}
    (hN : Term N) (hw : Term w) (hp : Term p) (hr : Term r) (hD : Term D) (hP : Term P) :
    Term (fun t => extract (N t) (w t) (p t) (r t) (D t) (P t)) := by
  have result := of_cropLane hN hw (mul hp (sub hr (lit 1))) hp (of_pmul' hN hw hD hP)
  exact result

theorem of_legality {N w p I H Di Dh Z : ℕ → ℕ}
    (hN : Term N) (hw : Term w) (hp : Term p) (hI : Term I) (hH : Term H) (hDi : Term Di) (hDh : Term
    Dh) (hZ : Term Z) :
    Term (fun t => legality (N t) (w t) (p t) (I t) (H t) (Di t) (Dh t) (Z t)) := by
  have result := band (of_rev (mul hN hw) (of_equalLane hN hw (of_cropLane hN hw (lit 1) hp hDi)
    (lit 0))) (band (of_equalLane hN hw (of_cropLane hN hw hp (lit 1) (add hDi hZ)) (lit 0))
    (bor (of_equalLane hN hw hI hH) (of_rev (mul hN hw) (of_equalLane hN hw hDi hDh))))
  exact result

theorem of_matchesMask {N w I H M Ai X : ℕ → ℕ}
    (hN : Term N) (hw : Term w) (hI : Term I) (hH : Term H) (hM : Term M) (hAi : Term Ai) (hX : Term X)
    :
    Term (fun t => matchesMask (N t) (w t) (I t) (H t) (M t) (Ai t) (X t)) := by
  have result := band (of_rev (mul hN hw) (of_equalLane hN hw hI hH)) (of_equalLane hN hw (add hM
    hAi) hX)
  exact result

theorem of_law {p k : ℕ → ℕ}
    (hp : Term p) (hk : Term k) :
    Term (fun t => law (p t) (k t)) := by
  have hB := pow (lit 2) hp
  have hL := pow hB hk
  have hN := of_total hB hk
  have hw := of_width hp hk
  have hs := mul (mul (mul hk (pow (lit 2) hk)) (pow (lit 2) hk)) hL
  have hI := of_ladder hN hw (lit 1) hk
  have hH := of_ladder hN hw hs (add hk (lit 1))
  have hM := of_ladder hN hw (mul hs (add hk (lit 1))) hL
  have hZ := of_ladder hN hw (mul (mul hs (add hk (lit 1))) hL) hB
  have hPi' := of_ladderPow hN hw (lit 1) hk hB
  have hPh := of_ladderPow hN hw hs (add hk (lit 1)) hB
  have hDi := of_extract hN hw hp hk hM hPi'
  have hDh := of_extract hN hw hp (add hk (lit 1)) hM hPh
  have result := of_legality hN hw hp hI hH hDi hDh hZ
  exact result

theorem of_hit {p k : ℕ → ℕ}
    (hp : Term p) (hk : Term k) :
    Term (fun t => hit (p t) (k t)) := by
  have hB := pow (lit 2) hp
  have hN := of_total hB hk
  have hw := of_width hp hk
  have hI := of_ladder hN hw (lit 1) hk
  have hQ := of_ladder hN hw hk (pow (lit 2) hk)
  have hX := of_ladder hN hw (mul hk (pow (lit 2) hk)) (pow (lit 2) hk)
  have hA := of_ladder hN hw (mul (mul hk (pow (lit 2) hk)) (pow (lit 2) hk)) (pow hB hk)
  have hH := of_ladder hN hw (mul (mul (mul hk (pow (lit 2) hk)) (pow (lit 2) hk)) (pow hB hk)) (add hk (lit 1))
  have hD := of_ladder hN hw (mul (mul (mul (mul hk (pow (lit 2) hk)) (pow (lit 2) hk)) (pow hB hk)) (add hk (lit 1))) (pow hB hk)
  have hP := of_ladderPow hN hw (lit 1) hk hB
  have hDi := of_extract hN hw hp hk hD hP
  have hAi := of_extract hN hw hp hk hA hP
  have hM := of_pmul' hN hw hDi hQ
  have result := of_matchesMask hN hw hI hH hM hAi hX
  exact result

theorem of_winMask {J L R k w V : ℕ → ℕ}
    (hJ : Term J) (hL : Term L) (hR : Term R) (hk : Term k) (hw : Term w) (hV : Term V) :
    Term (fun t => winMask (J t) (L t) (R t) (k t) (w t) (V t)) := by
  have result := of_collapse hJ hL (mul hR (mul hR (mul hk hw))) (of_every (mul hJ hL) hR (mul hR
    (mul hk hw)) (of_collapse (mul (mul hJ hL) hR) hR (mul hk hw) (of_collapse (mul (mul (mul hJ
    hL) hR) hR) hk hw hV)))
  exact result

theorem of_lawMask {J L R k w U : ℕ → ℕ}
    (hJ : Term J) (hL : Term L) (hR : Term R) (hk : Term k) (hw : Term w) (hU : Term U) :
    Term (fun t => lawMask (J t) (L t) (R t) (k t) (w t) (U t)) := by
  have result := of_every hJ hL (mul hR (mul hR (mul hk hw))) (of_every (mul hJ hL) hR (mul hR
    (mul hk hw)) (of_every (mul (mul hJ hL) hR) hR (mul hk hw) (of_every (mul (mul (mul hJ hL)
    hR) hR) hk hw hU)))
  exact result

theorem of_span {B k w : ℕ → ℕ}
    (hB : Term B) (hk : Term k) (hw : Term w) :
    Term (fun t => span (B t) (k t) (w t)) := by
  have result := mul (pow hB hk) (mul (pow (lit 2) hk) (mul (pow (lit 2) hk) (mul hk hw)))
  exact result

theorem of_pass {B k w U V : ℕ → ℕ}
    (hB : Term B) (hk : Term k) (hw : Term w) (hU : Term U) (hV : Term V) :
    Term (fun t => pass (B t) (k t) (w t) (U t) (V t)) := by
  have hJ := mul (mul hB (pow hB hk)) (add hk (lit 1))
  have hF := of_span hB hk hw
  have result := band (of_lawMask hJ (pow hB hk) (pow (lit 2) hk) hk hw hU) (of_rev (mul hJ hF)
    (bxor (of_winMask hJ (pow hB hk) (pow (lit 2) hk) hk hw hV) (of_stripe (mul hJ hF) (add hk
    (lit 1)) hF hk)))
  exact result

theorem of_flags {B k w U V : ℕ → ℕ}
    (hB : Term B) (hk : Term k) (hw : Term w) (hU : Term U) (hV : Term V) :
    Term (fun t => flags (B t) (k t) (w t) (U t) (V t)) := by
  have result := of_collapse hB (pow hB hk) (mul (add hk (lit 1)) (of_span hB hk hw)) (of_every
    (mul hB (pow hB hk)) (add hk (lit 1)) (of_span hB hk hw) (of_pass hB hk hw hU hV))
  exact result

theorem of_strideZ {B k w : ℕ → ℕ}
    (hB : Term B) (hk : Term k) (hw : Term w) :
    Term (fun t => strideZ (B t) (k t) (w t)) := by
  have result := mul (pow hB hk) (mul (add hk (lit 1)) (of_span hB hk hw))
  exact result

theorem of_readout {B S V : ℕ → ℕ}
    (hB : Term B) (hS : Term S) (hV : Term V) :
    Term (fun t => readout (B t) (S t) (V t)) := by
  have result := sub hB (mod (div (band (band hV (of_marker hB hS)) (of_ones (mul hB hS))) (pow
    (lit 2) (sub hS (lit 1)))) (sub (pow (lit 2) hS) (lit 1)))
  exact result

theorem of_value {p k : ℕ → ℕ}
    (hp : Term p) (hk : Term k) :
    Term (fun t => value (p t) (k t)) := by
  have hB := pow (lit 2) hp
  have hs := of_width hp hk
  have result := of_readout hB (of_strideZ hB hk hs) (of_flags hB hk hs (of_law hp hk) (of_hit hp
    hk))
  exact result

end Term

theorem membership : Term explicitM :=
  Term.of_value Term.var Term.var

#print axioms membership
end E1189
