import Std

/-!
Finite certificate for bounded radial distortion. Each deduction uses
transitivity, totality, radial separation or four-term AP avoidance.
A SAT solver suggested the deductions. The kernel verifies them directly.
-/
namespace Erdos195.Radial

def Avoids (t : Int → Nat) : Prop :=
  ∀ a b c d : Int, a+c=2*b → b+d=2*c → a≠b →
    t a < t b → t b < t c → t c < t d → False

private theorem cycle {a b c : Nat} (h1 : a < b) (h2 : b < c) (h3 : c < a) : False :=
  Nat.lt_asymm (Nat.lt_trans h1 h2) h3

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem finite_obstruction (t : Int → Nat)
    (inj : ∀ a b, t a = t b → a=b) (avoid : Avoids t)
    (base : ∀ a : Int, a ≠ 0 → t 0 < t a)
    (jump : ∀ a b : Int, a ≠ 0 → 37*a.natAbs ≤ 12*b.natAbs → t a < t b) : False := by
  have flip (a b : Int) (ne : a ≠ b) (H : t b < t a → False) : t a < t b := by
    have neq : t a ≠ t b := fun e => ne (inj _ _ e)
    have : ¬ t b < t a := H
    omega
  have p153739 : t 10 < t 23 → t 23 < t 36 → False := by
    intro h0 h1
    have w0 := jump (-3) 10 (by decide) (by decide)
    exact avoid (-3) 10 23 36 (by decide) (by decide) (by decide) w0 h0 h1
  have p153783 : t 12 < t 27 → t 27 < t 42 → False := by
    intro h0 h1
    have w0 := jump (-3) 12 (by decide) (by decide)
    exact avoid (-3) 12 27 42 (by decide) (by decide) (by decide) w0 h0 h1
  have p154240 : t 7 < t 16 → t 16 < t 25 → False := by
    intro h0 h1
    have w0 := jump (-2) 7 (by decide) (by decide)
    exact avoid (-2) 7 16 25 (by decide) (by decide) (by decide) w0 h0 h1
  have p154255 : t 8 < t 18 → t 18 < t 28 → False := by
    intro h0 h1
    have w0 := jump (-2) 8 (by decide) (by decide)
    exact avoid (-2) 8 18 28 (by decide) (by decide) (by decide) w0 h0 h1
  have p154272 : t 9 < t 20 → t 20 < t 31 → False := by
    intro h0 h1
    have w0 := jump (-2) 9 (by decide) (by decide)
    exact avoid (-2) 9 20 31 (by decide) (by decide) (by decide) w0 h0 h1
  have p154312 : t 11 < t 24 → t 24 < t 37 → False := by
    intro h0 h1
    have w0 := jump (-2) 11 (by decide) (by decide)
    exact avoid (-2) 11 24 37 (by decide) (by decide) (by decide) w0 h0 h1
  have p154335 : t 12 < t 26 → t 26 < t 40 → False := by
    intro h0 h1
    have w0 := jump (-2) 12 (by decide) (by decide)
    exact avoid (-2) 12 26 40 (by decide) (by decide) (by decide) w0 h0 h1
  have p154792 : t 4 < t 9 → t 9 < t 14 → False := by
    intro h0 h1
    have w0 := jump (-1) 4 (by decide) (by decide)
    exact avoid (-1) 4 9 14 (by decide) (by decide) (by decide) w0 h0 h1
  have p154801 : t 5 < t 11 → t 11 < t 17 → False := by
    intro h0 h1
    have w0 := jump (-1) 5 (by decide) (by decide)
    exact avoid (-1) 5 11 17 (by decide) (by decide) (by decide) w0 h0 h1
  have p154812 : t 6 < t 13 → t 13 < t 20 → False := by
    intro h0 h1
    have w0 := jump (-1) 6 (by decide) (by decide)
    exact avoid (-1) 6 13 20 (by decide) (by decide) (by decide) w0 h0 h1
  have p154840 : t 8 < t 17 → t 17 < t 26 → False := by
    intro h0 h1
    have w0 := jump (-1) 8 (by decide) (by decide)
    exact avoid (-1) 8 17 26 (by decide) (by decide) (by decide) w0 h0 h1
  have p154857 : t 9 < t 19 → t 19 < t 29 → False := by
    intro h0 h1
    have w0 := jump (-1) 9 (by decide) (by decide)
    exact avoid (-1) 9 19 29 (by decide) (by decide) (by decide) w0 h0 h1
  have p154920 : t 12 < t 25 → t 25 < t 38 → False := by
    intro h0 h1
    have w0 := jump (-1) 12 (by decide) (by decide)
    exact avoid (-1) 12 25 38 (by decide) (by decide) (by decide) w0 h0 h1
  have p155398 : t 6 < t 11 → t 11 < t 16 → False := by
    intro h0 h1
    have w0 := jump 1 6 (by decide) (by decide)
    exact avoid 1 6 11 16 (by decide) (by decide) (by decide) w0 h0 h1
  have p155411 : t 7 < t 13 → t 13 < t 19 → False := by
    intro h0 h1
    have w0 := jump 1 7 (by decide) (by decide)
    exact avoid 1 7 13 19 (by decide) (by decide) (by decide) w0 h0 h1
  have p155443 : t 9 < t 17 → t 17 < t 25 → False := by
    intro h0 h1
    have w0 := jump 1 9 (by decide) (by decide)
    exact avoid 1 9 17 25 (by decide) (by decide) (by decide) w0 h0 h1
  have p155965 : t 7 < t 12 → t 12 < t 17 → False := by
    intro h0 h1
    have w0 := jump 2 7 (by decide) (by decide)
    exact avoid 2 7 12 17 (by decide) (by decide) (by decide) w0 h0 h1
  have p155980 : t 8 < t 14 → t 14 < t 20 → False := by
    intro h0 h1
    have w0 := jump 2 8 (by decide) (by decide)
    exact avoid 2 8 14 20 (by decide) (by decide) (by decide) w0 h0 h1
  have p155997 : t 9 < t 16 → t 16 < t 23 → False := by
    intro h0 h1
    have w0 := jump 2 9 (by decide) (by decide)
    exact avoid 2 9 16 23 (by decide) (by decide) (by decide) w0 h0 h1
  have p156037 : t 11 < t 20 → t 20 < t 29 → False := by
    intro h0 h1
    have w0 := jump 2 11 (by decide) (by decide)
    exact avoid 2 11 20 29 (by decide) (by decide) (by decide) w0 h0 h1
  have p156520 : t 10 < t 17 → t 17 < t 24 → False := by
    intro h0 h1
    have w0 := jump 3 10 (by decide) (by decide)
    exact avoid 3 10 17 24 (by decide) (by decide) (by decide) w0 h0 h1
  have p156541 : t 11 < t 19 → t 19 < t 27 → False := by
    intro h0 h1
    have w0 := jump 3 11 (by decide) (by decide)
    exact avoid 3 11 19 27 (by decide) (by decide) (by decide) w0 h0 h1
  have p156589 : t 13 < t 23 → t 23 < t 33 → False := by
    intro h0 h1
    have w0 := jump 3 13 (by decide) (by decide)
    exact avoid 3 13 23 33 (by decide) (by decide) (by decide) w0 h0 h1
  have p157109 : t 16 < t 28 → t 28 < t 40 → False := by
    intro h0 h1
    have w0 := jump 4 16 (by decide) (by decide)
    exact avoid 4 16 28 40 (by decide) (by decide) (by decide) w0 h0 h1
  have p157488 : t 17 < t 29 → t 29 < t 41 → False := by
    intro h0 h1
    have w0 := jump 5 17 (by decide) (by decide)
    exact avoid 5 17 29 41 (by decide) (by decide) (by decide) w0 h0 h1
  have p158679 : t 11 < t 5 → t 13 < t 6 → t 10 < t 24 → False := by
    intro h0 h1 h2
    have w0 := jump 6 22 (by decide) (by decide)
    have w1 := jump 6 23 (by decide) (by decide)
    have w2 := jump 3 13 (by decide) (by decide)
    have w3 := jump 2 10 (by decide) (by decide)
    have w4 := jump 4 13 (by decide) (by decide)
    have w5 := jump 2 11 (by decide) (by decide)
    have w6 := jump 5 18 (by decide) (by decide)
    have w7 := jump 5 16 (by decide) (by decide)
    have w8 := jump (-3) (-10) (by decide) (by decide)
    have w9 := jump 1 4 (by decide) (by decide)
    have w10 := jump (-10) (-40) (by decide) (by decide)
    have w11 := jump (-2) (-8) (by decide) (by decide)
    have w12 := jump (-1) 4 (by decide) (by decide)
    have w13 := jump (-8) (-35) (by decide) (by decide)
    have w14 := jump (-8) (-27) (by decide) (by decide)
    have w15 := jump (-1) (-14) (by decide) (by decide)
    have w16 := jump (-2) (-7) (by decide) (by decide)
    have w17 := jump (-7) (-23) (by decide) (by decide)
    have w18 := jump (-5) (-17) (by decide) (by decide)
    have w19 := jump 1 (-11) (by decide) (by decide)
    have w20 := jump (-3) (-14) (by decide) (by decide)
    have w21 := flip 4 6 (by decide) (fun z => cycle z w4 h1)
    have w22 := flip 4 2 (by decide) (fun z => avoid 0 2 4 6 (by decide) (by decide) (by decide) (base 2 (by decide)) z w21)
    have w23 := flip 4 11 (by decide) (fun z => cycle w22 w5 z)
    have w24 := flip 4 10 (by decide) (fun z => cycle w22 w3 z)
    have w25 := flip (-1) 2 (by decide) (fun z => cycle z w12 w22)
    have w26 := flip 13 23 (by decide) (fun z => cycle h1 w1 z)
    have w27 := flip 3 (-7) (by decide) (fun z => avoid (-7) 3 13 23 (by decide) (by decide) (by decide) z w2 w26)
    have w28 := flip 13 22 (by decide) (fun z => cycle h1 w0 z)
    have w29 := flip 4 (-5) (by decide) (fun z => avoid (-5) 4 13 22 (by decide) (by decide) (by decide) z w4 w28)
    have w30 := flip 2 5 (by decide) (fun z => cycle z w5 h0)
    have w31 := flip 11 18 (by decide) (fun z => cycle h0 w6 z)
    have w32 := flip 8 5 (by decide) (fun z => avoid (-1) 2 5 8 (by decide) (by decide) (by decide) w25 w30 z)
    have w33 := flip 4 (-3) (by decide) (fun z => avoid (-3) 4 11 18 (by decide) (by decide) (by decide) z w23 w31)
    have w34 := flip 8 16 (by decide) (fun z => cycle w32 w7 z)
    have w35 := flip (-17) (-10) (by decide) (fun z => avoid 4 (-3) (-10) (-17) (by decide) (by decide) (by decide) w33 w8 z)
    have w36 := flip (-1) (-3) (by decide) (fun z => cycle z w12 w33)
    have w37 := flip 1 (-3) (by decide) (fun z => cycle z w9 w33)
    have w38 := flip 24 16 (by decide) (fun z => avoid 0 8 16 24 (by decide) (by decide) (by decide) (base 8 (by decide)) w34 z)
    have w39 := flip (-17) (-40) (by decide) (fun z => cycle z w35 w10)
    have w40 := flip 10 16 (by decide) (fun z => cycle z h2 w38)
    have w41 := flip 4 (-2) (by decide) (fun z => avoid (-2) 4 10 16 (by decide) (by decide) (by decide) z w24 w40)
    have w42 := flip (-14) (-8) (by decide) (fun z => avoid 4 (-2) (-8) (-14) (by decide) (by decide) (by decide) w41 w11 z)
    have w43 := flip (-1) (-2) (by decide) (fun z => cycle z w12 w41)
    have w44 := flip (-14) (-35) (by decide) (fun z => cycle z w42 w13)
    have w45 := flip (-14) (-27) (by decide) (fun z => cycle z w42 w14)
    have w46 := flip (-3) (-2) (by decide) (fun z => avoid 0 (-1) (-2) (-3) (by decide) (by decide) (by decide) (base (-1) (by decide)) w43 z)
    have w47 := flip (-40) (-27) (by decide) (fun z => avoid (-1) (-14) (-27) (-40) (by decide) (by decide) (by decide) w15 w45 z)
    have w48 := flip (-3) (-7) (by decide) (fun z => cycle z w46 w16)
    have w49 := flip (-17) (-27) (by decide) (fun z => cycle w47 z w39)
    have w50 := flip (-11) (-7) (by decide) (fun z => avoid 1 (-3) (-7) (-11) (by decide) (by decide) (by decide) w37 w48 z)
    have w51 := flip (-17) (-7) (by decide) (fun z => avoid 3 (-7) (-17) (-27) (by decide) (by decide) (by decide) w27 z w49)
    have w52 := flip (-11) (-23) (by decide) (fun z => cycle z w50 w17)
    have w53 := flip (-5) (-7) (by decide) (fun z => cycle w51 z w18)
    have w54 := flip (-35) (-23) (by decide) (fun z => avoid 1 (-11) (-23) (-35) (by decide) (by decide) (by decide) w19 w52 z)
    have w55 := flip (-5) (-3) (by decide) (fun z => avoid (-1) (-3) (-5) (-7) (by decide) (by decide) (by decide) w36 z w53)
    have w56 := flip (-14) (-23) (by decide) (fun z => cycle w54 z w44)
    have w57 := flip (-5) (-14) (by decide) (fun z => cycle z w55 w20)
    exact avoid 4 (-5) (-14) (-23) (by decide) (by decide) (by decide) w29 w57 w56
  have p158691 : t 26 < t 17 → t 7 < t 20 → t 11 < t 26 → t 10 < t 26 → False := by
    intro h0 h1 h2 h3
    have w0 := jump 5 19 (by decide) (by decide)
    have w1 := jump 5 24 (by decide) (by decide)
    have w2 := jump 10 37 (by decide) (by decide)
    have w3 := jump 12 37 (by decide) (by decide)
    have w4 := jump 7 27 (by decide) (by decide)
    have w5 := jump 13 42 (by decide) (by decide)
    have w6 := flip 10 17 (by decide) (fun z => cycle z h3 h0)
    have w7 := flip 11 17 (by decide) (fun z => cycle z h2 h0)
    have w8 := flip 24 17 (by decide) (fun z => p156520 w6 z)
    have w9 := flip 11 5 (by decide) (fun z => p154801 z w7)
    have w10 := flip 11 19 (by decide) (fun z => cycle w9 w0 z)
    have w11 := flip 11 24 (by decide) (fun z => cycle w9 w1 z)
    have w12 := flip 27 19 (by decide) (fun z => p156541 w10 z)
    have w13 := flip 37 24 (by decide) (fun z => p154312 w11 z)
    have w14 := flip 10 24 (by decide) (fun z => cycle z w2 w13)
    have w15 := flip 12 24 (by decide) (fun z => cycle z w3 w13)
    have w16 := flip 6 13 (by decide) (fun z => p158679 w9 z w14)
    have w17 := flip 12 17 (by decide) (fun z => cycle z w15 w8)
    have w18 := flip 20 13 (by decide) (fun z => p154812 w16 z)
    have w19 := flip 12 7 (by decide) (fun z => p155965 z w17)
    have w20 := flip 7 13 (by decide) (fun z => cycle z h1 w18)
    have w21 := flip 12 27 (by decide) (fun z => cycle w19 w4 z)
    have w22 := flip 19 13 (by decide) (fun z => p155411 w20 z)
    have w23 := flip 42 27 (by decide) (fun z => p153783 w21 z)
    have w24 := flip 27 13 (by decide) (fun z => cycle w22 z w12)
    exact cycle w24 w5 w23
  have p158699 : t 20 < t 9 → t 11 < t 26 → False := by
    intro h0 h1
    have w0 := jump 4 20 (by decide) (by decide)
    have w1 := jump 6 20 (by decide) (by decide)
    have w2 := jump 9 29 (by decide) (by decide)
    have w3 := jump 1 5 (by decide) (by decide)
    have w4 := jump 9 28 (by decide) (by decide)
    have w5 := jump 9 33 (by decide) (by decide)
    have w6 := jump 3 11 (by decide) (by decide)
    have w7 := jump 3 12 (by decide) (by decide)
    have w8 := jump 3 14 (by decide) (by decide)
    have w9 := jump 3 17 (by decide) (by decide)
    have w10 := jump 5 20 (by decide) (by decide)
    have w11 := jump 11 42 (by decide) (by decide)
    have w12 := jump 12 42 (by decide) (by decide)
    have w13 := jump 11 38 (by decide) (by decide)
    have w14 := jump (-4) (-14) (by decide) (by decide)
    have w15 := jump 4 18 (by decide) (by decide)
    have w16 := jump (-5) (-16) (by decide) (by decide)
    have w17 := jump (-7) (-27) (by decide) (by decide)
    have w18 := jump 8 25 (by decide) (by decide)
    have w19 := jump 2 (-7) (by decide) (by decide)
    have w20 := jump 3 16 (by decide) (by decide)
    have w21 := jump 7 22 (by decide) (by decide)
    have w22 := jump (-2) (-10) (by decide) (by decide)
    have w23 := jump (-1) 6 (by decide) (by decide)
    have w24 := jump (-4) (-18) (by decide) (by decide)
    have w25 := jump (-2) (-7) (by decide) (by decide)
    have w26 := jump (-7) (-25) (by decide) (by decide)
    have w27 := jump (-7) (-24) (by decide) (by decide)
    have w28 := jump 3 (-11) (by decide) (by decide)
    have w29 := jump 2 (-11) (by decide) (by decide)
    have w30 := jump (-10) (-39) (by decide) (by decide)
    have w31 := jump (-9) (-37) (by decide) (by decide)
    have w32 := jump 1 (-4) (by decide) (by decide)
    have w33 := jump 2 (-9) (by decide) (by decide)
    have w34 := flip 4 9 (by decide) (fun z => cycle z w0 h0)
    have w35 := flip 5 9 (by decide) (fun z => cycle z w10 h0)
    have w36 := flip 6 9 (by decide) (fun z => cycle z w1 h0)
    have w37 := flip 20 29 (by decide) (fun z => cycle h0 w2 z)
    have w38 := flip 14 9 (by decide) (fun z => p154792 w34 z)
    have w39 := flip 1 (-3) (by decide) (fun z => avoid (-3) 1 5 9 (by decide) (by decide) (by decide) z w3 w35)
    have w40 := flip 6 3 (by decide) (fun z => avoid 0 3 6 9 (by decide) (by decide) (by decide) (base 3 (by decide)) z w36)
    have w41 := flip 20 11 (by decide) (fun z => p156037 z w37)
    have w42 := flip 14 28 (by decide) (fun z => cycle w38 w4 z)
    have w43 := flip 14 33 (by decide) (fun z => cycle w38 w5 z)
    have w44 := flip (-1) 3 (by decide) (fun z => cycle z w23 w40)
    have w45 := flip 6 11 (by decide) (fun z => cycle w40 w6 z)
    have w46 := flip 6 12 (by decide) (fun z => cycle w40 w7 z)
    have w47 := flip 6 14 (by decide) (fun z => cycle w40 w8 z)
    have w48 := flip 6 16 (by decide) (fun z => cycle w40 w20 z)
    have w49 := flip 6 17 (by decide) (fun z => cycle w40 w9 z)
    have w50 := flip 5 11 (by decide) (fun z => cycle z w10 w41)
    have w51 := flip 42 28 (by decide) (fun z => avoid 0 14 28 42 (by decide) (by decide) (by decide) (base 14 (by decide)) w42 z)
    have w52 := flip 16 11 (by decide) (fun z => p155398 w45 z)
    have w53 := flip 18 12 (by decide) (fun z => avoid 0 6 12 18 (by decide) (by decide) (by decide) (base 6 (by decide)) w46 z)
    have w54 := flip 17 11 (by decide) (fun z => p154801 w50 z)
    have w55 := flip 11 28 (by decide) (fun z => cycle z w11 w51)
    have w56 := flip 12 28 (by decide) (fun z => cycle z w12 w51)
    have w57 := flip 16 38 (by decide) (fun z => cycle w52 w13 z)
    have w58 := flip 16 26 (by decide) (fun z => cycle w52 h1 z)
    have w59 := flip 18 28 (by decide) (fun z => cycle w53 w56 z)
    have w60 := flip 17 28 (by decide) (fun z => cycle w54 w55 z)
    have w61 := flip 6 (-4) (by decide) (fun z => avoid (-4) 6 16 26 (by decide) (by decide) (by decide) z w48 w58)
    have w62 := flip 18 8 (by decide) (fun z => p154255 z w59)
    have w63 := flip 6 (-5) (by decide) (fun z => avoid (-5) 6 17 28 (by decide) (by decide) (by decide) z w49 w60)
    have w64 := flip (-24) (-14) (by decide) (fun z => avoid 6 (-4) (-14) (-24) (by decide) (by decide) (by decide) w61 w14 z)
    have w65 := flip 4 8 (by decide) (fun z => cycle z w15 w62)
    have w66 := flip (-27) (-16) (by decide) (fun z => avoid 6 (-5) (-16) (-27) (by decide) (by decide) (by decide) w63 w16 z)
    have w67 := flip 12 8 (by decide) (fun z => avoid 0 4 8 12 (by decide) (by decide) (by decide) (base 4 (by decide)) w65 z)
    have w68 := flip (-7) (-16) (by decide) (fun z => cycle w66 z w17)
    have w69 := flip 12 25 (by decide) (fun z => cycle w67 w18 z)
    have w70 := flip (-25) (-16) (by decide) (fun z => avoid 2 (-7) (-16) (-25) (by decide) (by decide) (by decide) w19 w68 z)
    have w71 := flip 38 25 (by decide) (fun z => p154920 w69 z)
    have w72 := flip 16 25 (by decide) (fun z => cycle z w57 w71)
    have w73 := flip 16 7 (by decide) (fun z => p154240 z w72)
    have w74 := flip 3 7 (by decide) (fun z => cycle z w20 w73)
    have w75 := flip 11 7 (by decide) (fun z => avoid (-1) 3 7 11 (by decide) (by decide) (by decide) w44 w74 z)
    have w76 := flip 11 22 (by decide) (fun z => cycle w75 w21 z)
    have w77 := flip 33 22 (by decide) (fun z => avoid 0 11 22 33 (by decide) (by decide) (by decide) (base 11 (by decide)) w76 z)
    have w78 := flip 14 22 (by decide) (fun z => cycle z w43 w77)
    have w79 := flip 6 (-2) (by decide) (fun z => avoid (-2) 6 14 22 (by decide) (by decide) (by decide) z w47 w78)
    have w80 := flip (-18) (-10) (by decide) (fun z => avoid 6 (-2) (-10) (-18) (by decide) (by decide) (by decide) w79 w22 z)
    have w81 := flip (-1) (-2) (by decide) (fun z => cycle z w23 w79)
    have w82 := flip (-4) (-10) (by decide) (fun z => cycle w80 z w24)
    have w83 := flip (-3) (-2) (by decide) (fun z => avoid 0 (-1) (-2) (-3) (by decide) (by decide) (by decide) (base (-1) (by decide)) w81 z)
    have w84 := flip (-3) (-7) (by decide) (fun z => cycle z w83 w25)
    have w85 := flip (-11) (-7) (by decide) (fun z => avoid 1 (-3) (-7) (-11) (by decide) (by decide) (by decide) w39 w84 z)
    have w86 := flip (-11) (-25) (by decide) (fun z => cycle z w85 w26)
    have w87 := flip (-11) (-24) (by decide) (fun z => cycle z w85 w27)
    have w88 := flip (-39) (-25) (by decide) (fun z => avoid 3 (-11) (-25) (-39) (by decide) (by decide) (by decide) w28 w86 z)
    have w89 := flip (-37) (-24) (by decide) (fun z => avoid 2 (-11) (-24) (-37) (by decide) (by decide) (by decide) w29 w87 z)
    have w90 := flip (-10) (-25) (by decide) (fun z => cycle w88 z w30)
    have w91 := flip (-9) (-24) (by decide) (fun z => cycle w89 z w31)
    have w92 := flip (-10) (-16) (by decide) (fun z => cycle w70 z w90)
    have w93 := flip (-9) (-14) (by decide) (fun z => cycle w64 z w91)
    have w94 := flip (-4) 2 (by decide) (fun z => avoid 2 (-4) (-10) (-16) (by decide) (by decide) (by decide) z w82 w92)
    have w95 := flip (-9) (-4) (by decide) (fun z => avoid 1 (-4) (-9) (-14) (by decide) (by decide) (by decide) w32 z w93)
    exact cycle w95 w94 w33
  have p158701 : t 12 < t 8 → t 30 < t 11 → False := by
    intro h0 h1
    have w0 := jump 7 30 (by decide) (by decide)
    have w1 := jump 8 30 (by decide) (by decide)
    have w2 := jump 5 30 (by decide) (by decide)
    have w3 := jump 11 40 (by decide) (by decide)
    have w4 := jump 6 30 (by decide) (by decide)
    have w5 := jump 11 38 (by decide) (by decide)
    have w6 := jump 8 25 (by decide) (by decide)
    have w7 := jump 8 26 (by decide) (by decide)
    have w8 := jump 8 29 (by decide) (by decide)
    have w9 := jump 3 16 (by decide) (by decide)
    have w10 := jump 5 17 (by decide) (by decide)
    have w11 := jump (-1) (-5) (by decide) (by decide)
    have w12 := jump (-1) 6 (by decide) (by decide)
    have w13 := jump 2 12 (by decide) (by decide)
    have w14 := jump (-5) (-16) (by decide) (by decide)
    have w15 := jump (-2) (-9) (by decide) (by decide)
    have w16 := jump 6 19 (by decide) (by decide)
    have w17 := flip 6 11 (by decide) (fun z => cycle z w4 h1)
    have w18 := flip 16 11 (by decide) (fun z => p155398 w17 z)
    have w19 := flip 16 38 (by decide) (fun z => cycle w18 w5 z)
    have w20 := flip 5 11 (by decide) (fun z => cycle z w2 h1)
    have w21 := flip 17 11 (by decide) (fun z => p154801 w20 z)
    have w22 := flip 17 40 (by decide) (fun z => cycle w21 w3 z)
    have w23 := flip 8 11 (by decide) (fun z => cycle z w1 h1)
    have w24 := flip 7 11 (by decide) (fun z => cycle z w0 h1)
    have w25 := flip 12 25 (by decide) (fun z => cycle h0 w6 z)
    have w26 := flip 12 26 (by decide) (fun z => cycle h0 w7 z)
    have w27 := flip 12 29 (by decide) (fun z => cycle h0 w8 z)
    have w28 := flip 38 25 (by decide) (fun z => p154920 w25 z)
    have w29 := flip 40 26 (by decide) (fun z => p154335 w26 z)
    have w30 := flip 16 25 (by decide) (fun z => cycle z w19 w28)
    have w31 := flip 17 26 (by decide) (fun z => cycle z w22 w29)
    have w32 := flip 16 7 (by decide) (fun z => p154240 z w30)
    have w33 := flip 17 8 (by decide) (fun z => p154840 z w31)
    have w34 := flip 3 7 (by decide) (fun z => cycle z w9 w32)
    have w35 := flip 5 8 (by decide) (fun z => cycle z w10 w33)
    have w36 := flip 3 (-1) (by decide) (fun z => avoid (-1) 3 7 11 (by decide) (by decide) (by decide) z w34 w24)
    have w37 := flip 5 2 (by decide) (fun z => avoid 2 5 8 11 (by decide) (by decide) (by decide) z w35 w23)
    have w38 := flip (-9) (-5) (by decide) (fun z => avoid 3 (-1) (-5) (-9) (by decide) (by decide) (by decide) w36 w11 z)
    have w39 := flip 3 6 (by decide) (fun z => cycle w36 w12 z)
    have w40 := flip 5 12 (by decide) (fun z => cycle w37 w13 z)
    have w41 := flip (-9) (-16) (by decide) (fun z => cycle z w38 w14)
    have w42 := flip 9 6 (by decide) (fun z => avoid 0 3 6 9 (by decide) (by decide) (by decide) (base 3 (by decide)) w39 z)
    have w43 := flip (-2) 5 (by decide) (fun z => avoid 5 (-2) (-9) (-16) (by decide) (by decide) (by decide) z w15 w41)
    have w44 := flip 9 19 (by decide) (fun z => cycle w42 w16 z)
    have w45 := flip 19 12 (by decide) (fun z => avoid (-2) 5 12 19 (by decide) (by decide) (by decide) w43 w40 z)
    have w46 := flip 29 19 (by decide) (fun z => p154857 w44 z)
    exact cycle w45 w27 w46
  have p158706 : t 12 < t 8 → t 29 < t 20 → t 11 < t 26 → False := by
    intro h0 h1 h2
    have w0 := jump 7 31 (by decide) (by decide)
    have w1 := jump 8 26 (by decide) (by decide)
    have w2 := jump 10 40 (by decide) (by decide)
    have w3 := jump 8 25 (by decide) (by decide)
    have w4 := jump 8 29 (by decide) (by decide)
    have w5 := jump 4 17 (by decide) (by decide)
    have w6 := jump 5 17 (by decide) (by decide)
    have w7 := jump 13 41 (by decide) (by decide)
    have w8 := jump 1 5 (by decide) (by decide)
    have w9 := jump 9 33 (by decide) (by decide)
    have w10 := jump 3 13 (by decide) (by decide)
    have w11 := jump 4 13 (by decide) (by decide)
    have w12 := jump 6 23 (by decide) (by decide)
    have w13 := jump 6 19 (by decide) (by decide)
    have w14 := jump (-1) 4 (by decide) (by decide)
    have w15 := jump 2 12 (by decide) (by decide)
    have w16 := jump 2 14 (by decide) (by decide)
    have w17 := jump (-2) (-9) (by decide) (by decide)
    have w18 := jump (-1) 5 (by decide) (by decide)
    have w19 := jump (-4) (-13) (by decide) (by decide)
    have w20 := jump (-5) (-16) (by decide) (by decide)
    have w21 := jump (-1) (-5) (by decide) (by decide)
    have w22 := jump (-2) (-7) (by decide) (by decide)
    have w23 := jump (-9) (-33) (by decide) (by decide)
    have w24 := jump (-7) (-22) (by decide) (by decide)
    have w25 := flip 9 20 (by decide) (fun z => p158699 z h2)
    have w26 := flip 31 20 (by decide) (fun z => p154272 w25 z)
    have w27 := flip 7 20 (by decide) (fun z => cycle z w0 w26)
    have w28 := flip 12 26 (by decide) (fun z => cycle h0 w1 z)
    have w29 := flip 12 29 (by decide) (fun z => cycle h0 w4 z)
    have w30 := flip 40 26 (by decide) (fun z => p154335 w28 z)
    have w31 := flip 10 26 (by decide) (fun z => cycle z w2 w30)
    have w32 := flip 17 26 (by decide) (fun z => p158691 z w27 h2 w31)
    have w33 := flip 17 8 (by decide) (fun z => p154840 z w32)
    have w34 := flip 5 8 (by decide) (fun z => cycle z w6 w33)
    have w35 := flip 17 25 (by decide) (fun z => cycle w33 w3 z)
    have w36 := flip 17 29 (by decide) (fun z => cycle w33 w4 z)
    have w37 := flip 17 9 (by decide) (fun z => p155443 z w35)
    have w38 := flip 41 29 (by decide) (fun z => p157488 w36 z)
    have w39 := flip 4 9 (by decide) (fun z => cycle z w5 w37)
    have w40 := flip 5 9 (by decide) (fun z => cycle z w6 w37)
    have w41 := flip 13 29 (by decide) (fun z => cycle z w7 w38)
    have w42 := flip 14 9 (by decide) (fun z => p154792 w39 z)
    have w43 := flip 1 (-3) (by decide) (fun z => avoid (-3) 1 5 9 (by decide) (by decide) (by decide) z w8 w40)
    have w44 := flip 13 20 (by decide) (fun z => cycle z w41 h1)
    have w45 := flip 14 33 (by decide) (fun z => cycle w42 w9 z)
    have w46 := flip 13 6 (by decide) (fun z => p154812 z w44)
    have w47 := flip 3 6 (by decide) (fun z => cycle z w10 w46)
    have w48 := flip 4 6 (by decide) (fun z => cycle z w11 w46)
    have w49 := flip 13 23 (by decide) (fun z => cycle w46 w12 z)
    have w50 := flip 9 6 (by decide) (fun z => avoid 0 3 6 9 (by decide) (by decide) (by decide) (base 3 (by decide)) w47 z)
    have w51 := flip 4 2 (by decide) (fun z => avoid 0 2 4 6 (by decide) (by decide) (by decide) (base 2 (by decide)) z w48)
    have w52 := flip 33 23 (by decide) (fun z => p156589 w49 z)
    have w53 := flip 9 19 (by decide) (fun z => cycle w50 w13 z)
    have w54 := flip (-1) 2 (by decide) (fun z => cycle z w14 w51)
    have w55 := flip 14 23 (by decide) (fun z => cycle z w45 w52)
    have w56 := flip 29 19 (by decide) (fun z => p154857 w53 z)
    have w57 := flip 5 2 (by decide) (fun z => avoid (-1) 2 5 8 (by decide) (by decide) (by decide) w54 z w34)
    have w58 := flip 12 19 (by decide) (fun z => cycle z w29 w56)
    have w59 := flip 5 12 (by decide) (fun z => cycle w57 w15 z)
    have w60 := flip 5 14 (by decide) (fun z => cycle w57 w16 z)
    have w61 := flip 5 (-2) (by decide) (fun z => avoid (-2) 5 12 19 (by decide) (by decide) (by decide) z w59 w58)
    have w62 := flip 5 (-4) (by decide) (fun z => avoid (-4) 5 14 23 (by decide) (by decide) (by decide) z w60 w55)
    have w63 := flip (-16) (-9) (by decide) (fun z => avoid 5 (-2) (-9) (-16) (by decide) (by decide) (by decide) w61 w17 z)
    have w64 := flip (-1) (-2) (by decide) (fun z => cycle z w18 w61)
    have w65 := flip (-22) (-13) (by decide) (fun z => avoid 5 (-4) (-13) (-22) (by decide) (by decide) (by decide) w62 w19 z)
    have w66 := flip (-5) (-9) (by decide) (fun z => cycle w63 z w20)
    have w67 := flip (-3) (-2) (by decide) (fun z => avoid 0 (-1) (-2) (-3) (by decide) (by decide) (by decide) (base (-1) (by decide)) w64 z)
    have w68 := flip (-13) (-9) (by decide) (fun z => avoid (-1) (-5) (-9) (-13) (by decide) (by decide) (by decide) w21 w66 z)
    have w69 := flip (-3) (-7) (by decide) (fun z => cycle z w67 w22)
    have w70 := flip (-13) (-33) (by decide) (fun z => cycle z w68 w23)
    have w71 := flip (-11) (-7) (by decide) (fun z => avoid 1 (-3) (-7) (-11) (by decide) (by decide) (by decide) w43 w69 z)
    have w72 := flip (-22) (-33) (by decide) (fun z => cycle z w65 w70)
    have w73 := flip (-11) (-22) (by decide) (fun z => cycle z w71 w24)
    exact avoid 0 (-11) (-22) (-33) (by decide) (by decide) (by decide) (base (-11) (by decide)) w73 w72
  have p158707 : t 11 < t 26 → t 11 < t 30 → False := by
    intro h0 h1
    have w0 := jump 7 31 (by decide) (by decide)
    have w1 := jump 10 31 (by decide) (by decide)
    have w2 := jump 4 14 (by decide) (by decide)
    have w3 := jump 4 17 (by decide) (by decide)
    have w4 := jump 6 26 (by decide) (by decide)
    have w5 := jump 5 16 (by decide) (by decide)
    have w6 := jump 2 11 (by decide) (by decide)
    have w7 := flip 9 20 (by decide) (fun z => p158699 z h0)
    have w8 := flip 31 20 (by decide) (fun z => p154272 w7 z)
    have w9 := flip 7 20 (by decide) (fun z => cycle z w0 w8)
    have w10 := flip 10 20 (by decide) (fun z => cycle z w1 w8)
    have w11 := flip 30 20 (by decide) (fun z => avoid 0 10 20 30 (by decide) (by decide) (by decide) (base 10 (by decide)) w10 z)
    have w12 := flip 11 20 (by decide) (fun z => cycle z h1 w11)
    have w13 := flip 29 20 (by decide) (fun z => p156037 w12 z)
    have w14 := flip 8 12 (by decide) (fun z => p158706 z w13 h0)
    have w15 := flip 8 4 (by decide) (fun z => avoid 0 4 8 12 (by decide) (by decide) (by decide) (base 4 (by decide)) z w14)
    have w16 := flip 8 14 (by decide) (fun z => cycle w15 w2 z)
    have w17 := flip 8 17 (by decide) (fun z => cycle w15 w3 z)
    have w18 := flip 20 14 (by decide) (fun z => p155980 w16 z)
    have w19 := flip 26 17 (by decide) (fun z => p154840 w17 z)
    have w20 := flip 10 14 (by decide) (fun z => cycle z w10 w18)
    have w21 := flip 11 17 (by decide) (fun z => cycle z h0 w19)
    have w22 := flip 26 10 (by decide) (fun z => p158691 w19 w9 h0 z)
    have w23 := flip 11 5 (by decide) (fun z => p154801 z w21)
    have w24 := flip 6 10 (by decide) (fun z => cycle z w4 w22)
    have w25 := flip 11 16 (by decide) (fun z => cycle w23 w5 z)
    have w26 := flip 6 2 (by decide) (fun z => avoid 2 6 10 14 (by decide) (by decide) (by decide) z w24 w20)
    have w27 := flip 11 6 (by decide) (fun z => p155398 z w25)
    exact cycle w26 w6 w27
  have p158709 : t 26 < t 11 → t 8 < t 4 → False := by
    intro h0 h1
    have w0 := jump 4 14 (by decide) (by decide)
    have w1 := jump 4 18 (by decide) (by decide)
    have w2 := jump 7 26 (by decide) (by decide)
    have w3 := jump 11 40 (by decide) (by decide)
    have w4 := jump 11 36 (by decide) (by decide)
    have w5 := jump 6 26 (by decide) (by decide)
    have w6 := jump 12 40 (by decide) (by decide)
    have w7 := jump 12 42 (by decide) (by decide)
    have w8 := jump 9 28 (by decide) (by decide)
    have w9 := jump 4 20 (by decide) (by decide)
    have w10 := jump 6 23 (by decide) (by decide)
    have w11 := jump 10 31 (by decide) (by decide)
    have w12 := jump 1 6 (by decide) (by decide)
    have w13 := jump 2 9 (by decide) (by decide)
    have w14 := jump 2 7 (by decide) (by decide)
    have w15 := jump (-1) 6 (by decide) (by decide)
    have w16 := flip 8 18 (by decide) (fun z => cycle h1 w1 z)
    have w17 := flip 28 18 (by decide) (fun z => p154255 w16 z)
    have w18 := flip 8 14 (by decide) (fun z => cycle h1 w0 z)
    have w19 := flip 20 14 (by decide) (fun z => p155980 w18 z)
    have w20 := flip 6 11 (by decide) (fun z => cycle z w5 h0)
    have w21 := flip 7 11 (by decide) (fun z => cycle z w2 h0)
    have w22 := flip 26 40 (by decide) (fun z => cycle h0 w3 z)
    have w23 := flip 16 11 (by decide) (fun z => p155398 w20 z)
    have w24 := flip 26 12 (by decide) (fun z => p154335 z w22)
    have w25 := flip 16 36 (by decide) (fun z => cycle w23 w4 z)
    have w26 := flip 6 12 (by decide) (fun z => cycle z w5 w24)
    have w27 := flip 18 12 (by decide) (fun z => avoid 0 6 12 18 (by decide) (by decide) (by decide) (base 6 (by decide)) w26 z)
    have w28 := flip 18 40 (by decide) (fun z => cycle w27 w6 z)
    have w29 := flip 18 42 (by decide) (fun z => cycle w27 w7 z)
    have w30 := flip 28 40 (by decide) (fun z => cycle w17 w28 z)
    have w31 := flip 28 42 (by decide) (fun z => cycle w17 w29 z)
    have w32 := flip 28 16 (by decide) (fun z => p157109 z w30)
    have w33 := flip 28 14 (by decide) (fun z => avoid 0 14 28 42 (by decide) (by decide) (by decide) (base 14 (by decide)) z w31)
    have w34 := flip 9 16 (by decide) (fun z => cycle z w8 w32)
    have w35 := flip 9 14 (by decide) (fun z => cycle z w8 w33)
    have w36 := flip 23 16 (by decide) (fun z => p155997 w34 z)
    have w37 := flip 9 4 (by decide) (fun z => p154792 z w35)
    have w38 := flip 23 36 (by decide) (fun z => cycle w36 w25 z)
    have w39 := flip 9 20 (by decide) (fun z => cycle w37 w9 z)
    have w40 := flip 23 10 (by decide) (fun z => p153739 z w38)
    have w41 := flip 31 20 (by decide) (fun z => p154272 w39 z)
    have w42 := flip 6 10 (by decide) (fun z => cycle z w10 w40)
    have w43 := flip 10 20 (by decide) (fun z => cycle z w11 w41)
    have w44 := flip 10 14 (by decide) (fun z => cycle z w43 w19)
    have w45 := flip 6 2 (by decide) (fun z => avoid 2 6 10 14 (by decide) (by decide) (by decide) z w42 w44)
    have w46 := flip 1 2 (by decide) (fun z => cycle z w12 w45)
    have w47 := flip 6 9 (by decide) (fun z => cycle w45 w13 z)
    have w48 := flip 3 2 (by decide) (fun z => avoid 0 1 2 3 (by decide) (by decide) (by decide) (base 1 (by decide)) w46 z)
    have w49 := flip 6 3 (by decide) (fun z => avoid 0 3 6 9 (by decide) (by decide) (by decide) (base 3 (by decide)) z w47)
    have w50 := flip 3 7 (by decide) (fun z => cycle w48 w14 z)
    have w51 := flip (-1) 3 (by decide) (fun z => cycle z w15 w49)
    exact avoid (-1) 3 7 11 (by decide) (by decide) (by decide) w51 w50 w21
  have p158710 : t 8 < t 4 → False := by
    intro h0
    have w0 := jump 4 17 (by decide) (by decide)
    have w1 := jump 5 30 (by decide) (by decide)
    have w2 := flip 8 17 (by decide) (fun z => cycle h0 w0 z)
    have w3 := flip 26 17 (by decide) (fun z => p154840 w2 z)
    have w4 := flip 11 26 (by decide) (fun z => p158709 z h0)
    have w5 := flip 30 11 (by decide) (fun z => p158707 w4 z)
    have w6 := flip 11 17 (by decide) (fun z => cycle z w4 w3)
    have w7 := flip 5 11 (by decide) (fun z => cycle z w1 w5)
    exact p154801 w7 w6
  have p158711 : t 8 < t 12 → False := by
    intro h0
    have w0 := flip 4 8 (by decide) (fun z => p158710 z)
    exact avoid 0 4 8 12 (by decide) (by decide) (by decide) (base 4 (by decide)) w0 h0
  have p158727 : t 26 < t 12 → False := by
    intro h0
    have w0 := flip 12 8 (by decide) (fun z => p158711 z)
    have w1 := jump 8 26 (by decide) (by decide)
    exact cycle w0 w1 h0
  have p158736 : t 30 < t 11 → False := by
    intro h0
    have w0 := flip 12 8 (by decide) (fun z => p158711 z)
    exact p158701 w0 h0
  have p158738 : t 26 < t 40 → False := by
    intro h0
    have w0 := flip 12 26 (by decide) (fun z => p158727 z)
    exact p154335 w0 h0
  have p158740 : t 11 < t 26 → False := by
    intro h0
    have w0 := flip 11 30 (by decide) (fun z => p158736 z)
    exact p158707 h0 w0
  have w0 := flip 26 11 (by decide) (fun z => p158740 z)
  have w1 := flip 40 26 (by decide) (fun z => p158738 z)
  have w2 := jump 11 40 (by decide) (by decide)
  exact cycle w0 w2 w1

private theorem escape (t : Int → Nat) (inj : ∀ a b, t a = t b → a=b)
    (B : Nat) : ∃ R : Nat, ∀ x : Int, t x ≤ B → x.natAbs ≤ R := by
  induction B with
  | zero =>
    by_cases h : ∃ a, t a = 0
    · obtain ⟨a,ha⟩ := h
      refine ⟨a.natAbs, fun x hx => ?_⟩
      rw [inj x a (by omega)]
      exact Nat.le_refl _
    · exact ⟨0, fun x hx => (h ⟨x, by omega⟩).elim⟩
  | succ B ih =>
    obtain ⟨R,hR⟩ := ih
    by_cases h : ∃ a, t a = B+1
    · obtain ⟨a,ha⟩ := h
      refine ⟨R+a.natAbs, fun x hx => ?_⟩
      by_cases g : t x ≤ B
      · have := hR x g
        omega
      · rw [inj x a (by omega)]
        omega
    · refine ⟨R, fun x hx => hR x ?_⟩
      have g : t x ≠ B+1 := fun e => h ⟨x,e⟩
      omega

theorem radial_inversion (t : Int → Nat)
    (inj : ∀ a b, t a = t b → a=b) (avoid : Avoids t) (N : Nat) :
    ∃ x y : Int, N < x.natAbs ∧ 37*x.natAbs ≤ 12*y.natAbs ∧ t y < t x := by
  obtain ⟨R,hR⟩ := escape t inj (t 0)
  let k : Int := ↑(N+R+1)
  have hk : k ≠ 0 := by unfold k; omega
  have big (a : Int) (ha : a ≠ 0) : N+R < (a*k).natAbs := by
    rw [Int.natAbs_mul]
    have h := Nat.le_mul_of_pos_left k.natAbs (show 0 < a.natAbs by omega)
    unfold k at *
    omega
  have apart (a b : Int) (ne : a ≠ b) : a*k ≠ b*k :=
    fun e => ne (Int.eq_of_mul_eq_mul_right hk e)
  let u : Int → Nat := fun a => t (a*k)
  apply Classical.byContradiction
  intro bad
  apply finite_obstruction u
  · exact fun _ _ e => Int.eq_of_mul_eq_mul_right hk (inj _ _ e)
  · intro a b c d hab hbc ne
    apply avoid (a*k) (b*k) (c*k) (d*k)
    · rw [← Int.add_mul, hab, Int.mul_assoc]
    · rw [← Int.add_mul, hbc, Int.mul_assoc]
    · exact apart a b ne
  · intro a ha
    unfold u
    rw [Int.zero_mul]
    have := big a ha
    have h := hR (a*k)
    omega
  · intro a b ha h
    have hbig := big a ha
    have ne : a ≠ b := by intro e; rw [← e] at h; omega
    have neq : u a ≠ u b := fun e => apart a b ne (inj _ _ e)
    have nlt : ¬ u b < u a := by
      intro e
      apply bad
      refine ⟨a*k,b*k,by omega,?_,e⟩
      rw [Int.natAbs_mul, Int.natAbs_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ h
    omega

#print axioms finite_obstruction
#print axioms radial_inversion
end Erdos195.Radial

