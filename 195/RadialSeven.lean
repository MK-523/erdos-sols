import Std

/-!
A certificate that a four-term-progression-free enumeration must reverse
the expected radial order by a factor of at least 7/2 arbitrarily far out.

The p-lemmas record deductions from RadialProof.jsonl. Each p-lemma
negates a forbidden conjunction of strict rank inequalities. Every
use of a numerical premise is checked by definitional reduction. The
proof is independent of any SAT solver, data file or native computation.
-/
namespace Erdos195.RadialSeven

def Avoids (t : Int → Nat) : Prop :=
  ∀ a b c d : Int, a+c=2*b → b+d=2*c → a≠b →
    t a < t b → t b < t c → t c < t d → False

private theorem cycle {a b c : Nat} (h1 : a < b) (h2 : b < c) (h3 : c < a) : False :=
  Nat.lt_asymm (Nat.lt_trans h1 h2) h3

private structure Inputs (t : Int → Nat) : Prop where
  inj : ∀ a b, t a = t b → a=b
  avoid : Avoids t
  base : ∀ a : Int, a ≠ 0 → t 0 < t a
  jump : ∀ a b : Int, a ≠ 0 → (a.natAbs ≤ 64 ∧ b.natAbs ≤ 64 ∧ 7*a.natAbs ≤ 2*b.natAbs) → t a < t b

namespace Inputs
variable {t : Int → Nat}

private theorem start (s : Inputs t) (a : Int) (h : decide (a ≠ 0) = true) :
    t 0 < t a :=
  s.base a (of_decide_eq_true h)

private theorem far (s : Inputs t) (a b : Int) (ha : decide (a ≠ 0) = true)
    (h : decide ((a.natAbs ≤ 64 ∧ b.natAbs ≤ 64 ∧ 7*a.natAbs ≤ 2*b.natAbs)) = true) : t a < t b :=
  s.jump a b (of_decide_eq_true ha) (of_decide_eq_true h)

private theorem noAP (s : Inputs t) (a b c d : Int)
    (h : a+c=2*b) (g : b+d=2*c) (e : decide (a ≠ b) = true) :
    t a < t b → t b < t c → t c < t d → False :=
  s.avoid a b c d h g (of_decide_eq_true e)

private theorem flip (s : Inputs t) (a b : Int)
    (ne : decide (a ≠ b) = true) (H : t b < t a → False) : t a < t b := by
  have neq : t a ≠ t b := fun e => of_decide_eq_true ne (s.inj _ _ e)
  have : ¬ t b < t a := H
  omega

end Inputs

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

private theorem p423385 {t : Int → Nat} (s : Inputs t) : t 9 < t 6 → t (-25) < t 9 → False := by
  intro h0 h1
  have w0 := s.far 6 (-25) rfl rfl
  exact cycle w0 h1 h0

private theorem p423406 {t : Int → Nat} (s : Inputs t) : t 17 < t 7 → t (-25) < t 17 → False := by
  intro h0 h1
  have w0 := s.far 7 (-25) rfl rfl
  exact cycle w0 h1 h0

private theorem p423485 {t : Int → Nat} (s : Inputs t) : t 9 < t 6 → t (-24) < t 9 → False := by
  intro h0 h1
  have w0 := s.far 6 (-24) rfl rfl
  exact cycle w0 h1 h0

private theorem p423576 {t : Int → Nat} (s : Inputs t) : t 16 < t 6 → t (-23) < t 16 → False := by
  intro h0 h1
  have w0 := s.far 6 (-23) rfl rfl
  exact cycle w0 h1 h0

private theorem p423961 {t : Int → Nat} (s : Inputs t) : t 5 < t 3 → t (-17) < t 5 → False := by
  intro h0 h1
  have w0 := s.far 3 (-17) rfl rfl
  exact cycle w0 h1 h0

private theorem p424013 {t : Int → Nat} (s : Inputs t) : t 8 < t 4 → t (-16) < t 8 → False := by
  intro h0 h1
  have w0 := s.far 4 (-16) rfl rfl
  exact cycle w0 h1 h0

private theorem p424123 {t : Int → Nat} (s : Inputs t) : t 5 < t 3 → t (-13) < t 5 → False := by
  intro h0 h1
  have w0 := s.far 3 (-13) rfl rfl
  exact cycle w0 h1 h0

private theorem p424144 {t : Int → Nat} (s : Inputs t) : t 4 < t 2 → t (-12) < t 4 → False := by
  intro h0 h1
  have w0 := s.far 2 (-12) rfl rfl
  exact cycle w0 h1 h0

private theorem p424150 {t : Int → Nat} (s : Inputs t) : t 6 < t 3 → t (-12) < t 6 → False := by
  intro h0 h1
  have w0 := s.far 3 (-12) rfl rfl
  exact cycle w0 h1 h0

private theorem p424151 {t : Int → Nat} (s : Inputs t) : t 7 < t 3 → t (-12) < t 7 → False := by
  intro h0 h1
  have w0 := s.far 3 (-12) rfl rfl
  exact cycle w0 h1 h0

private theorem p424170 {t : Int → Nat} (s : Inputs t) : t 4 < t 2 → t (-11) < t 4 → False := by
  intro h0 h1
  have w0 := s.far 2 (-11) rfl rfl
  exact cycle w0 h1 h0

private theorem p424175 {t : Int → Nat} (s : Inputs t) : t 5 < t 3 → t (-11) < t 5 → False := by
  intro h0 h1
  have w0 := s.far 3 (-11) rfl rfl
  exact cycle w0 h1 h0

private theorem p424176 {t : Int → Nat} (s : Inputs t) : t 6 < t 3 → t (-11) < t 6 → False := by
  intro h0 h1
  have w0 := s.far 3 (-11) rfl rfl
  exact cycle w0 h1 h0

private theorem p424193 {t : Int → Nat} (s : Inputs t) : t 5 < t 2 → t (-10) < t 5 → False := by
  intro h0 h1
  have w0 := s.far 2 (-10) rfl rfl
  exact cycle w0 h1 h0

private theorem p424207 {t : Int → Nat} (s : Inputs t) : t 5 < t 2 → t (-9) < t 5 → False := by
  intro h0 h1
  have w0 := s.far 2 (-9) rfl rfl
  exact cycle w0 h1 h0

private theorem p424221 {t : Int → Nat} (s : Inputs t) : t 5 < t 2 → t (-8) < t 5 → False := by
  intro h0 h1
  have w0 := s.far 2 (-8) rfl rfl
  exact cycle w0 h1 h0

private theorem p424236 {t : Int → Nat} (s : Inputs t) : t 6 < t 2 → t (-7) < t 6 → False := by
  intro h0 h1
  have w0 := s.far 2 (-7) rfl rfl
  exact cycle w0 h1 h0

private theorem p424238 {t : Int → Nat} (s : Inputs t) : t 2 < t (-1) → t (-6) < t 2 → False := by
  intro h0 h1
  have w0 := s.far (-1) (-6) rfl rfl
  exact cycle w0 h1 h0

private theorem p424254 {t : Int → Nat} (s : Inputs t) : t 2 < t 1 → t (-4) < t 2 → False := by
  intro h0 h1
  have w0 := s.far 1 (-4) rfl rfl
  exact cycle w0 h1 h0

private theorem p424256 {t : Int → Nat} (s : Inputs t) : t 14 < t 32 → t 32 < t 50 → False := by
  intro h0 h1
  have w0 := s.far (-4) 14 rfl rfl
  exact s.noAP (-4) 14 32 50 rfl rfl rfl w0 h0 h1

private theorem p424261 {t : Int → Nat} (s : Inputs t) : t 11 < t 25 → t 25 < t 39 → False := by
  intro h0 h1
  have w0 := s.far (-3) 11 rfl rfl
  exact s.noAP (-3) 11 25 39 rfl rfl rfl w0 h0 h1

private theorem p424262 {t : Int → Nat} (s : Inputs t) : t 12 < t 27 → t 27 < t 42 → False := by
  intro h0 h1
  have w0 := s.far (-3) 12 rfl rfl
  exact s.noAP (-3) 12 27 42 rfl rfl rfl w0 h0 h1

private theorem p424263 {t : Int → Nat} (s : Inputs t) : t 13 < t 29 → t 29 < t 45 → False := by
  intro h0 h1
  have w0 := s.far (-3) 13 rfl rfl
  exact s.noAP (-3) 13 29 45 rfl rfl rfl w0 h0 h1

private theorem p424264 {t : Int → Nat} (s : Inputs t) : t 14 < t 31 → t 31 < t 48 → False := by
  intro h0 h1
  have w0 := s.far (-3) 14 rfl rfl
  exact s.noAP (-3) 14 31 48 rfl rfl rfl w0 h0 h1

private theorem p424267 {t : Int → Nat} (s : Inputs t) : t 17 < t 37 → t 37 < t 57 → False := by
  intro h0 h1
  have w0 := s.far (-3) 17 rfl rfl
  exact s.noAP (-3) 17 37 57 rfl rfl rfl w0 h0 h1

private theorem p424270 {t : Int → Nat} (s : Inputs t) : t 7 < t 16 → t 16 < t 25 → False := by
  intro h0 h1
  have w0 := s.far (-2) 7 rfl rfl
  exact s.noAP (-2) 7 16 25 rfl rfl rfl w0 h0 h1

private theorem p424271 {t : Int → Nat} (s : Inputs t) : t 8 < t 18 → t 18 < t 28 → False := by
  intro h0 h1
  have w0 := s.far (-2) 8 rfl rfl
  exact s.noAP (-2) 8 18 28 rfl rfl rfl w0 h0 h1

private theorem p424272 {t : Int → Nat} (s : Inputs t) : t 9 < t 20 → t 20 < t 31 → False := by
  intro h0 h1
  have w0 := s.far (-2) 9 rfl rfl
  exact s.noAP (-2) 9 20 31 rfl rfl rfl w0 h0 h1

private theorem p424274 {t : Int → Nat} (s : Inputs t) : t 11 < t 24 → t 24 < t 37 → False := by
  intro h0 h1
  have w0 := s.far (-2) 11 rfl rfl
  exact s.noAP (-2) 11 24 37 rfl rfl rfl w0 h0 h1

private theorem p424276 {t : Int → Nat} (s : Inputs t) : t 13 < t 28 → t 28 < t 43 → False := by
  intro h0 h1
  have w0 := s.far (-2) 13 rfl rfl
  exact s.noAP (-2) 13 28 43 rfl rfl rfl w0 h0 h1

private theorem p424277 {t : Int → Nat} (s : Inputs t) : t 14 < t 30 → t 30 < t 46 → False := by
  intro h0 h1
  have w0 := s.far (-2) 14 rfl rfl
  exact s.noAP (-2) 14 30 46 rfl rfl rfl w0 h0 h1

private theorem p424278 {t : Int → Nat} (s : Inputs t) : t 15 < t 32 → t 32 < t 49 → False := by
  intro h0 h1
  have w0 := s.far (-2) 15 rfl rfl
  exact s.noAP (-2) 15 32 49 rfl rfl rfl w0 h0 h1

private theorem p424282 {t : Int → Nat} (s : Inputs t) : t 19 < t 40 → t 40 < t 61 → False := by
  intro h0 h1
  have w0 := s.far (-2) 19 rfl rfl
  exact s.noAP (-2) 19 40 61 rfl rfl rfl w0 h0 h1

private theorem p424283 {t : Int → Nat} (s : Inputs t) : t 20 < t 42 → t 42 < t 64 → False := by
  intro h0 h1
  have w0 := s.far (-2) 20 rfl rfl
  exact s.noAP (-2) 20 42 64 rfl rfl rfl w0 h0 h1

private theorem p424284 {t : Int → Nat} (s : Inputs t) : t 4 < t 9 → t 9 < t 14 → False := by
  intro h0 h1
  have w0 := s.far (-1) 4 rfl rfl
  exact s.noAP (-1) 4 9 14 rfl rfl rfl w0 h0 h1

private theorem p424285 {t : Int → Nat} (s : Inputs t) : t 5 < t 11 → t 11 < t 17 → False := by
  intro h0 h1
  have w0 := s.far (-1) 5 rfl rfl
  exact s.noAP (-1) 5 11 17 rfl rfl rfl w0 h0 h1

private theorem p424286 {t : Int → Nat} (s : Inputs t) : t 6 < t 13 → t 13 < t 20 → False := by
  intro h0 h1
  have w0 := s.far (-1) 6 rfl rfl
  exact s.noAP (-1) 6 13 20 rfl rfl rfl w0 h0 h1

private theorem p424287 {t : Int → Nat} (s : Inputs t) : t 7 < t 15 → t 15 < t 23 → False := by
  intro h0 h1
  have w0 := s.far (-1) 7 rfl rfl
  exact s.noAP (-1) 7 15 23 rfl rfl rfl w0 h0 h1

private theorem p424288 {t : Int → Nat} (s : Inputs t) : t 8 < t 17 → t 17 < t 26 → False := by
  intro h0 h1
  have w0 := s.far (-1) 8 rfl rfl
  exact s.noAP (-1) 8 17 26 rfl rfl rfl w0 h0 h1

private theorem p424289 {t : Int → Nat} (s : Inputs t) : t 9 < t 19 → t 19 < t 29 → False := by
  intro h0 h1
  have w0 := s.far (-1) 9 rfl rfl
  exact s.noAP (-1) 9 19 29 rfl rfl rfl w0 h0 h1

private theorem p424290 {t : Int → Nat} (s : Inputs t) : t 10 < t 21 → t 21 < t 32 → False := by
  intro h0 h1
  have w0 := s.far (-1) 10 rfl rfl
  exact s.noAP (-1) 10 21 32 rfl rfl rfl w0 h0 h1

private theorem p424291 {t : Int → Nat} (s : Inputs t) : t 11 < t 23 → t 23 < t 35 → False := by
  intro h0 h1
  have w0 := s.far (-1) 11 rfl rfl
  exact s.noAP (-1) 11 23 35 rfl rfl rfl w0 h0 h1

private theorem p424292 {t : Int → Nat} (s : Inputs t) : t 12 < t 25 → t 25 < t 38 → False := by
  intro h0 h1
  have w0 := s.far (-1) 12 rfl rfl
  exact s.noAP (-1) 12 25 38 rfl rfl rfl w0 h0 h1

private theorem p424293 {t : Int → Nat} (s : Inputs t) : t 13 < t 27 → t 27 < t 41 → False := by
  intro h0 h1
  have w0 := s.far (-1) 13 rfl rfl
  exact s.noAP (-1) 13 27 41 rfl rfl rfl w0 h0 h1

private theorem p424295 {t : Int → Nat} (s : Inputs t) : t 15 < t 31 → t 31 < t 47 → False := by
  intro h0 h1
  have w0 := s.far (-1) 15 rfl rfl
  exact s.noAP (-1) 15 31 47 rfl rfl rfl w0 h0 h1

private theorem p424296 {t : Int → Nat} (s : Inputs t) : t 16 < t 33 → t 33 < t 50 → False := by
  intro h0 h1
  have w0 := s.far (-1) 16 rfl rfl
  exact s.noAP (-1) 16 33 50 rfl rfl rfl w0 h0 h1

private theorem p424298 {t : Int → Nat} (s : Inputs t) : t 18 < t 37 → t 37 < t 56 → False := by
  intro h0 h1
  have w0 := s.far (-1) 18 rfl rfl
  exact s.noAP (-1) 18 37 56 rfl rfl rfl w0 h0 h1

private theorem p424299 {t : Int → Nat} (s : Inputs t) : t 19 < t 39 → t 39 < t 59 → False := by
  intro h0 h1
  have w0 := s.far (-1) 19 rfl rfl
  exact s.noAP (-1) 19 39 59 rfl rfl rfl w0 h0 h1

private theorem p424301 {t : Int → Nat} (s : Inputs t) : t 4 < t 7 → t 7 < t 10 → False := by
  intro h0 h1
  have w0 := s.far 1 4 rfl rfl
  exact s.noAP 1 4 7 10 rfl rfl rfl w0 h0 h1

private theorem p424302 {t : Int → Nat} (s : Inputs t) : t 5 < t 9 → t 9 < t 13 → False := by
  intro h0 h1
  have w0 := s.far 1 5 rfl rfl
  exact s.noAP 1 5 9 13 rfl rfl rfl w0 h0 h1

private theorem p424303 {t : Int → Nat} (s : Inputs t) : t 6 < t 11 → t 11 < t 16 → False := by
  intro h0 h1
  have w0 := s.far 1 6 rfl rfl
  exact s.noAP 1 6 11 16 rfl rfl rfl w0 h0 h1

private theorem p424304 {t : Int → Nat} (s : Inputs t) : t 7 < t 13 → t 13 < t 19 → False := by
  intro h0 h1
  have w0 := s.far 1 7 rfl rfl
  exact s.noAP 1 7 13 19 rfl rfl rfl w0 h0 h1

private theorem p424305 {t : Int → Nat} (s : Inputs t) : t 8 < t 15 → t 15 < t 22 → False := by
  intro h0 h1
  have w0 := s.far 1 8 rfl rfl
  exact s.noAP 1 8 15 22 rfl rfl rfl w0 h0 h1

private theorem p424306 {t : Int → Nat} (s : Inputs t) : t 9 < t 17 → t 17 < t 25 → False := by
  intro h0 h1
  have w0 := s.far 1 9 rfl rfl
  exact s.noAP 1 9 17 25 rfl rfl rfl w0 h0 h1

private theorem p424309 {t : Int → Nat} (s : Inputs t) : t 12 < t 23 → t 23 < t 34 → False := by
  intro h0 h1
  have w0 := s.far 1 12 rfl rfl
  exact s.noAP 1 12 23 34 rfl rfl rfl w0 h0 h1

private theorem p424310 {t : Int → Nat} (s : Inputs t) : t 13 < t 25 → t 25 < t 37 → False := by
  intro h0 h1
  have w0 := s.far 1 13 rfl rfl
  exact s.noAP 1 13 25 37 rfl rfl rfl w0 h0 h1

private theorem p424311 {t : Int → Nat} (s : Inputs t) : t 14 < t 27 → t 27 < t 40 → False := by
  intro h0 h1
  have w0 := s.far 1 14 rfl rfl
  exact s.noAP 1 14 27 40 rfl rfl rfl w0 h0 h1

private theorem p424313 {t : Int → Nat} (s : Inputs t) : t 16 < t 31 → t 31 < t 46 → False := by
  intro h0 h1
  have w0 := s.far 1 16 rfl rfl
  exact s.noAP 1 16 31 46 rfl rfl rfl w0 h0 h1

private theorem p424317 {t : Int → Nat} (s : Inputs t) : t 20 < t 39 → t 39 < t 58 → False := by
  intro h0 h1
  have w0 := s.far 1 20 rfl rfl
  exact s.noAP 1 20 39 58 rfl rfl rfl w0 h0 h1

private theorem p424319 {t : Int → Nat} (s : Inputs t) : t 22 < t 43 → t 43 < t 64 → False := by
  intro h0 h1
  have w0 := s.far 1 22 rfl rfl
  exact s.noAP 1 22 43 64 rfl rfl rfl w0 h0 h1

private theorem p424321 {t : Int → Nat} (s : Inputs t) : t 8 < t 14 → t 14 < t 20 → False := by
  intro h0 h1
  have w0 := s.far 2 8 rfl rfl
  exact s.noAP 2 8 14 20 rfl rfl rfl w0 h0 h1

private theorem p424322 {t : Int → Nat} (s : Inputs t) : t 9 < t 16 → t 16 < t 23 → False := by
  intro h0 h1
  have w0 := s.far 2 9 rfl rfl
  exact s.noAP 2 9 16 23 rfl rfl rfl w0 h0 h1

private theorem p424323 {t : Int → Nat} (s : Inputs t) : t 10 < t 18 → t 18 < t 26 → False := by
  intro h0 h1
  have w0 := s.far 2 10 rfl rfl
  exact s.noAP 2 10 18 26 rfl rfl rfl w0 h0 h1

private theorem p424324 {t : Int → Nat} (s : Inputs t) : t 11 < t 20 → t 20 < t 29 → False := by
  intro h0 h1
  have w0 := s.far 2 11 rfl rfl
  exact s.noAP 2 11 20 29 rfl rfl rfl w0 h0 h1

private theorem p424325 {t : Int → Nat} (s : Inputs t) : t 12 < t 22 → t 22 < t 32 → False := by
  intro h0 h1
  have w0 := s.far 2 12 rfl rfl
  exact s.noAP 2 12 22 32 rfl rfl rfl w0 h0 h1

private theorem p424326 {t : Int → Nat} (s : Inputs t) : t 13 < t 24 → t 24 < t 35 → False := by
  intro h0 h1
  have w0 := s.far 2 13 rfl rfl
  exact s.noAP 2 13 24 35 rfl rfl rfl w0 h0 h1

private theorem p424327 {t : Int → Nat} (s : Inputs t) : t 14 < t 26 → t 26 < t 38 → False := by
  intro h0 h1
  have w0 := s.far 2 14 rfl rfl
  exact s.noAP 2 14 26 38 rfl rfl rfl w0 h0 h1

private theorem p424329 {t : Int → Nat} (s : Inputs t) : t 16 < t 30 → t 30 < t 44 → False := by
  intro h0 h1
  have w0 := s.far 2 16 rfl rfl
  exact s.noAP 2 16 30 44 rfl rfl rfl w0 h0 h1

private theorem p424333 {t : Int → Nat} (s : Inputs t) : t 20 < t 38 → t 38 < t 56 → False := by
  intro h0 h1
  have w0 := s.far 2 20 rfl rfl
  exact s.noAP 2 20 38 56 rfl rfl rfl w0 h0 h1

private theorem p424336 {t : Int → Nat} (s : Inputs t) : t 11 < t 19 → t 19 < t 27 → False := by
  intro h0 h1
  have w0 := s.far 3 11 rfl rfl
  exact s.noAP 3 11 19 27 rfl rfl rfl w0 h0 h1

private theorem p424337 {t : Int → Nat} (s : Inputs t) : t 12 < t 21 → t 21 < t 30 → False := by
  intro h0 h1
  have w0 := s.far 3 12 rfl rfl
  exact s.noAP 3 12 21 30 rfl rfl rfl w0 h0 h1

private theorem p424339 {t : Int → Nat} (s : Inputs t) : t 14 < t 25 → t 25 < t 36 → False := by
  intro h0 h1
  have w0 := s.far 3 14 rfl rfl
  exact s.noAP 3 14 25 36 rfl rfl rfl w0 h0 h1

private theorem p424340 {t : Int → Nat} (s : Inputs t) : t 15 < t 27 → t 27 < t 39 → False := by
  intro h0 h1
  have w0 := s.far 3 15 rfl rfl
  exact s.noAP 3 15 27 39 rfl rfl rfl w0 h0 h1

private theorem p424341 {t : Int → Nat} (s : Inputs t) : t 16 < t 29 → t 29 < t 42 → False := by
  intro h0 h1
  have w0 := s.far 3 16 rfl rfl
  exact s.noAP 3 16 29 42 rfl rfl rfl w0 h0 h1

private theorem p424345 {t : Int → Nat} (s : Inputs t) : t 20 < t 37 → t 37 < t 54 → False := by
  intro h0 h1
  have w0 := s.far 3 20 rfl rfl
  exact s.noAP 3 20 37 54 rfl rfl rfl w0 h0 h1

private theorem p424346 {t : Int → Nat} (s : Inputs t) : t 21 < t 39 → t 39 < t 57 → False := by
  intro h0 h1
  have w0 := s.far 3 21 rfl rfl
  exact s.noAP 3 21 39 57 rfl rfl rfl w0 h0 h1

private theorem p424348 {t : Int → Nat} (s : Inputs t) : t 23 < t 43 → t 43 < t 63 → False := by
  intro h0 h1
  have w0 := s.far 3 23 rfl rfl
  exact s.noAP 3 23 43 63 rfl rfl rfl w0 h0 h1

private theorem p424350 {t : Int → Nat} (s : Inputs t) : t 15 < t 26 → t 26 < t 37 → False := by
  intro h0 h1
  have w0 := s.far 4 15 rfl rfl
  exact s.noAP 4 15 26 37 rfl rfl rfl w0 h0 h1

private theorem p424351 {t : Int → Nat} (s : Inputs t) : t 16 < t 28 → t 28 < t 40 → False := by
  intro h0 h1
  have w0 := s.far 4 16 rfl rfl
  exact s.noAP 4 16 28 40 rfl rfl rfl w0 h0 h1

private theorem p424355 {t : Int → Nat} (s : Inputs t) : t 20 < t 36 → t 36 < t 52 → False := by
  intro h0 h1
  have w0 := s.far 4 20 rfl rfl
  exact s.noAP 4 20 36 52 rfl rfl rfl w0 h0 h1

private theorem p424364 {t : Int → Nat} (s : Inputs t) : t 22 < t 39 → t 39 < t 56 → False := by
  intro h0 h1
  have w0 := s.far 5 22 rfl rfl
  exact s.noAP 5 22 39 56 rfl rfl rfl w0 h0 h1

private theorem p424403 {t : Int → Nat} (s : Inputs t) : t (-22) < t (-14) → t (-30) < t (-20) → t (-8) < t (-22) → t (-10) < t (-22) → t 10 < t (-10) → t (-2) < t (-6) → False := by
  intro h0 h1 h2 h3 h4 h5
  have w0 := s.far (-2) (-8) rfl rfl
  have w1 := s.far (-14) (-50) rfl rfl
  have w2 := s.far (-6) (-30) rfl rfl
  have w3 := Nat.lt_trans h2 h0
  have w4 := Nat.lt_trans h3 h0
  have w5 := s.flip (-20) (-14) rfl (fun z => s.noAP (-2) (-8) (-14) (-20) rfl rfl rfl w0 w3 z)
  have w6 := s.flip (-10) (-6) rfl (fun z => s.noAP (-2) (-6) (-10) (-14) rfl rfl rfl h5 z w4)
  have w7 := Nat.lt_trans w5 w1
  have w8 := Nat.lt_trans w6 w2
  have w9 := Nat.lt_trans h1 w7
  exact s.noAP 10 (-10) (-30) (-50) rfl rfl rfl h4 w8 w9

private theorem p424419 {t : Int → Nat} (s : Inputs t) : t 20 < t 7 → t 25 < t 40 → False := by
  intro h0 h1
  have w0 := s.far 4 20 rfl rfl
  have w1 := s.far 7 30 rfl rfl
  have w2 := s.far 7 25 rfl rfl
  have w3 := s.far (-5) 20 rfl rfl
  have w4 := Nat.lt_trans w0 h0
  have w5 := Nat.lt_trans h0 w1
  have w6 := s.flip 10 7 rfl (fun z => p424301 s w4 z)
  have w7 := s.flip 20 10 rfl (fun z => s.noAP 0 10 20 30 rfl rfl rfl (s.start 10 rfl) z w5)
  have w8 := Nat.lt_trans w6 w2
  have w9 := Nat.lt_trans w3 w7
  exact s.noAP (-5) 10 25 40 rfl rfl rfl w9 w8 h1

private theorem p424423 {t : Int → Nat} (s : Inputs t) : t 10 < t 31 → t 8 < t (-16) → t 2 < t (-6) → t (-2) < t (-6) → t 31 < t 16 → t 26 < t 42 → t 31 < t 20 → t (-2) < t 4 → t 20 < t 50 → t 2 < t (-4) → t 25 < t 40 → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have w0 := s.far 4 25 rfl rfl
  have w1 := s.far 4 26 rfl rfl
  have w2 := s.far 4 30 rfl rfl
  have w3 := s.far (-5) (-20) rfl rfl
  have w4 := s.far (-2) 10 rfl rfl
  have w5 := s.far (-6) (-22) rfl rfl
  have w6 := s.far (-10) (-35) rfl rfl
  have w7 := s.far (-10) (-38) rfl rfl
  have w8 := s.far (-8) (-38) rfl rfl
  have w9 := s.far (-6) (-28) rfl rfl
  have w10 := s.far (-4) (-14) rfl rfl
  have w11 := s.far (-10) (-42) rfl rfl
  have w12 := s.far (-2) (-10) rfl rfl
  have w13 := s.far 1 (-4) rfl rfl
  have w14 := s.far (-10) (-40) rfl rfl
  have w15 := s.far (-5) (-18) rfl rfl
  have w16 := s.far (-4) (-16) rfl rfl
  have w17 := s.far 2 (-8) rfl rfl
  have w18 := s.far (-18) (-64) rfl rfl
  have w19 := Nat.lt_trans h0 h4
  have w20 := Nat.lt_trans h0 h6
  have w21 := s.flip 10 4 rfl (fun z => s.noAP (-2) 4 10 16 rfl rfl rfl h7 z w19)
  have w22 := s.flip 30 20 rfl (fun z => s.noAP 0 10 20 30 rfl rfl rfl (s.start 10 rfl) w20 z)
  have w23 := Nat.lt_trans w21 w0
  have w24 := Nat.lt_trans w21 w1
  have w25 := Nat.lt_trans w21 w2
  have w26 := Nat.lt_trans w22 h8
  have w27 := s.flip 10 (-5) rfl (fun z => s.noAP (-5) 10 25 40 rfl rfl rfl z w23 h10)
  have w28 := s.flip 10 (-6) rfl (fun z => s.noAP (-6) 10 26 42 rfl rfl rfl z w24 h5)
  have w29 := s.flip 10 (-10) rfl (fun z => s.noAP (-10) 10 30 50 rfl rfl rfl z w25 w26)
  have w30 := s.flip (-35) (-20) rfl (fun z => s.noAP 10 (-5) (-20) (-35) rfl rfl rfl w27 w3 z)
  have w31 := Nat.lt_trans w4 w27
  have w32 := s.flip (-38) (-22) rfl (fun z => s.noAP 10 (-6) (-22) (-38) rfl rfl rfl w28 w5 z)
  have w33 := Nat.lt_trans w6 w30
  have w34 := Nat.lt_trans w7 w32
  have w35 := Nat.lt_trans w8 w32
  have w36 := s.flip (-30) (-20) rfl (fun z => s.noAP 0 (-10) (-20) (-30) rfl rfl rfl (s.start (-10) rfl) w33 z)
  have w37 := s.flip (-14) (-22) rfl (fun z => p424403 s z w36 w35 w34 w29 h3)
  have w38 := s.flip (-14) (-6) rfl (fun z => s.noAP 2 (-6) (-14) (-22) rfl rfl rfl h2 z w37)
  have w39 := Nat.lt_trans w38 w9
  have w40 := Nat.lt_trans w10 w38
  have w41 := s.flip (-42) (-28) rfl (fun z => s.noAP 0 (-14) (-28) (-42) rfl rfl rfl (s.start (-14) rfl) w39 z)
  have w42 := s.flip (-4) (-2) rfl (fun z => s.noAP 0 (-2) (-4) (-6) rfl rfl rfl (s.start (-2) rfl) z w40)
  have w43 := Nat.lt_trans w11 w41
  have w44 := Nat.lt_trans w42 w12
  have w45 := Nat.lt_trans w13 w42
  have w46 := s.flip (-16) (-10) rfl (fun z => s.noAP 2 (-4) (-10) (-16) rfl rfl rfl h9 w44 z)
  have w47 := s.flip (-8) (-5) rfl (fun z => s.noAP 1 (-2) (-5) (-8) rfl rfl rfl w45 w31 z)
  have w48 := Nat.lt_trans w46 w14
  have w49 := Nat.lt_trans w46 w43
  have w50 := Nat.lt_trans w47 w15
  have w51 := s.flip (-64) (-40) rfl (fun z => s.noAP 8 (-16) (-40) (-64) rfl rfl rfl h1 w48 z)
  have w52 := s.flip (-40) (-28) rfl (fun z => s.noAP (-4) (-16) (-28) (-40) rfl rfl rfl w16 w49 z)
  have w53 := s.flip (-28) (-18) rfl (fun z => s.noAP 2 (-8) (-18) (-28) rfl rfl rfl w17 w50 z)
  have w54 := Nat.lt_trans w18 w51
  exact cycle w52 w53 w54

private theorem p424463 {t : Int → Nat} (s : Inputs t) : t 16 < t 5 → t 5 < t 14 → t 5 < t 7 → t 14 < t 9 → False := by
  intro h0 h1 h2 h3
  have w0 := s.far (-4) 16 rfl rfl
  have w1 := s.far 3 16 rfl rfl
  have w2 := s.far 6 23 rfl rfl
  have w3 := s.far 1 6 rfl rfl
  have w4 := Nat.lt_trans w0 h0
  have w5 := Nat.lt_trans w1 h0
  have w6 := s.flip 23 14 rfl (fun z => s.noAP (-4) 5 14 23 rfl rfl rfl w4 h1 z)
  have w7 := s.flip 3 1 rfl (fun z => s.noAP 1 3 5 7 rfl rfl rfl z w5 h2)
  have w8 := Nat.lt_trans w2 w6
  have w9 := Nat.lt_trans w7 w3
  have w10 := Nat.lt_trans w8 h3
  exact s.noAP 0 3 6 9 rfl rfl rfl (s.start 3 rfl) w9 w10

private theorem p424466 {t : Int → Nat} (s : Inputs t) : t (-6) < t (-4) → t (-17) < t (-42) → t (-17) < t (-44) → t (-17) < t (-49) → t (-16) < t (-40) → t 3 < t (-6) → t 4 < t (-6) → t 16 < t (-23) → t 14 < t (-24) → t 5 < t (-9) → t 5 < t (-6) → t 16 < t 7 → t 20 < t 9 → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have w0 := s.far 9 35 rfl rfl
  have w1 := s.far 9 36 rfl rfl
  have w2 := s.far 4 20 rfl rfl
  have w3 := s.far 18 64 rfl rfl
  have w4 := s.far (-4) 16 rfl rfl
  have w5 := s.far 7 31 rfl rfl
  have w6 := s.far 5 18 rfl rfl
  have w7 := s.far 7 30 rfl rfl
  have w8 := s.far 9 44 rfl rfl
  have w9 := s.far 4 16 rfl rfl
  have w10 := s.far 7 27 rfl rfl
  have w11 := s.far 7 29 rfl rfl
  have w12 := s.far 9 42 rfl rfl
  have w13 := s.far 5 20 rfl rfl
  have w14 := s.far 11 39 rfl rfl
  have w15 := s.far (-3) 16 rfl rfl
  have w16 := s.far (-4) (-17) rfl rfl
  have w17 := s.far (-4) (-16) rfl rfl
  have w18 := s.far (-4) (-15) rfl rfl
  have w19 := s.far (-7) (-26) rfl rfl
  have w20 := s.far 2 (-7) rfl rfl
  have w21 := s.far (-8) (-28) rfl rfl
  have w22 := s.far (-7) (-28) rfl rfl
  have w23 := s.far 1 (-7) rfl rfl
  have w24 := s.far (-15) (-64) rfl rfl
  have w25 := s.far (-4) (-21) rfl rfl
  have w26 := s.far (-14) (-59) rfl rfl
  have w27 := s.far (-10) (-37) rfl rfl
  have w28 := s.far (-9) (-34) rfl rfl
  have w29 := Nat.lt_trans w15 h11
  have w30 := Nat.lt_trans h12 w12
  have w31 := Nat.lt_trans h11 w11
  have w32 := s.flip 42 29 rfl (fun z => p424341 s w31 z)
  have w33 := Nat.lt_trans w30 w32
  have w34 := s.flip 20 11 rfl (fun z => p424324 s z w33)
  have w35 := Nat.lt_trans w13 w34
  have w36 := s.flip 17 11 rfl (fun z => p424285 s w35 z)
  have w37 := Nat.lt_trans w36 w14
  have w38 := Nat.lt_trans w9 h11
  have w39 := s.flip 10 7 rfl (fun z => p424301 s w38 z)
  have w40 := Nat.lt_trans w39 w10
  have w41 := Nat.lt_trans h12 w8
  have w42 := Nat.lt_trans h11 w7
  have w43 := s.flip 44 30 rfl (fun z => p424329 s w42 z)
  have w44 := Nat.lt_trans w41 w43
  have w45 := s.flip 20 10 rfl (fun z => s.noAP 0 10 20 30 rfl rfl rfl (s.start 10 rfl) z w44)
  have w46 := Nat.lt_trans w13 w45
  have w47 := s.flip 15 10 rfl (fun z => s.noAP 0 5 10 15 rfl rfl rfl (s.start 5 rfl) w46 z)
  have w48 := Nat.lt_trans w47 w40
  have w49 := s.flip 39 27 rfl (fun z => p424340 s w48 z)
  have w50 := Nat.lt_trans w37 w49
  have w51 := s.flip 17 7 rfl (fun z => s.noAP (-3) 7 17 27 rfl rfl rfl w29 z w50)
  have w52 := s.flip 17 (-25) rfl (fun z => p423406 s w51 z)
  have w53 := Nat.lt_trans w4 h11
  have w54 := s.flip 64 42 rfl (fun z => p424283 s w30 z)
  have w55 := Nat.lt_trans w3 w54
  have w56 := Nat.lt_trans w55 w32
  have w57 := s.flip 18 7 rfl (fun z => s.noAP (-4) 7 18 29 rfl rfl rfl w53 z w56)
  have w58 := Nat.lt_trans w57 w5
  have w59 := s.flip 5 (-8) rfl (fun z => s.noAP (-8) 5 18 31 rfl rfl rfl z w6 w58)
  have w60 := Nat.lt_trans h12 w1
  have w61 := s.flip 4 (-12) rfl (fun z => s.noAP (-12) 4 20 36 rfl rfl rfl z w2 w60)
  have w62 := Nat.lt_trans h12 w0
  have w63 := s.flip 5 (-10) rfl (fun z => s.noAP (-10) 5 20 35 rfl rfl rfl z w13 w62)
  have w64 := Nat.lt_trans h0 w16
  have w65 := Nat.lt_trans h0 w17
  have w66 := Nat.lt_trans h0 w18
  have w67 := s.flip (-28) (-17) rfl (fun z => s.noAP 5 (-6) (-17) (-28) rfl rfl rfl h10 w64 z)
  have w68 := s.flip (-26) (-16) rfl (fun z => s.noAP 4 (-6) (-16) (-26) rfl rfl rfl h6 w65 z)
  have w69 := s.flip (-24) (-15) rfl (fun z => s.noAP 3 (-6) (-15) (-24) rfl rfl rfl h5 w66 z)
  have w70 := Nat.lt_trans w67 h2
  have w71 := Nat.lt_trans w67 h3
  have w72 := Nat.lt_trans w67 h1
  have w73 := Nat.lt_trans w19 w68
  have w74 := Nat.lt_trans h8 w69
  have w75 := s.flip (-28) (-12) rfl (fun z => s.noAP 4 (-12) (-28) (-44) rfl rfl rfl w61 z w70)
  have w76 := s.flip (-7) 14 rfl (fun z => s.noAP 14 (-7) (-28) (-49) rfl rfl rfl z w22 w71)
  have w77 := s.flip (-28) (-14) rfl (fun z => s.noAP 0 (-14) (-28) (-42) rfl rfl rfl (s.start (-14) rfl) z w72)
  have w78 := s.flip (-25) (-16) rfl (fun z => s.noAP 2 (-7) (-16) (-25) rfl rfl rfl w20 w73 z)
  have w79 := Nat.lt_trans w76 w74
  have w80 := Nat.lt_trans w21 w75
  have w81 := Nat.lt_trans w22 w77
  have w82 := Nat.lt_trans w78 h4
  have w83 := s.flip (-23) (-15) rfl (fun z => s.noAP 1 (-7) (-15) (-23) rfl rfl rfl w23 w79 z)
  have w84 := s.flip (-8) (-4) rfl (fun z => s.noAP 0 (-4) (-8) (-12) rfl rfl rfl (s.start (-4) rfl) z w80)
  have w85 := s.flip (-21) (-14) rfl (fun z => s.noAP 0 (-7) (-14) (-21) rfl rfl rfl (s.start (-7) rfl) w81 z)
  have w86 := s.flip (-25) (-10) rfl (fun z => s.noAP 5 (-10) (-25) (-40) rfl rfl rfl w63 z w82)
  have w87 := Nat.lt_trans w83 w24
  have w88 := Nat.lt_trans w84 w25
  have w89 := Nat.lt_trans w85 w26
  have w90 := Nat.lt_trans w52 w86
  have w91 := s.flip (-34) (-21) rfl (fun z => s.noAP 5 (-8) (-21) (-34) rfl rfl rfl w59 w88 z)
  have w92 := s.flip (-64) (-37) rfl (fun z => s.noAP 17 (-10) (-37) (-64) rfl rfl rfl w90 w27 z)
  have w93 := Nat.lt_trans w91 w89
  have w94 := Nat.lt_trans w87 w92
  have w95 := s.flip (-9) 16 rfl (fun z => s.noAP 16 (-9) (-34) (-59) rfl rfl rfl z w28 w93)
  have w96 := s.flip (-23) (-9) rfl (fun z => s.noAP 5 (-9) (-23) (-37) rfl rfl rfl h9 z w94)
  exact cycle w96 w95 h7

private theorem p424472 {t : Int → Nat} (s : Inputs t) : t (-5) < t (-3) → t (-16) < t (-42) → t 6 < t (-7) → t (-24) < t (-61) → t 5 < t (-5) → t 5 < t (-11) → t 5 < t (-17) → t 6 < t (-5) → t 6 < t (-9) → t 1 < t (-3) → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have w0 := s.far (-3) (-16) rfl rfl
  have w1 := s.far 1 (-5) rfl rfl
  have w2 := s.far (-3) (-11) rfl rfl
  have w3 := s.far (-16) (-63) rfl rfl
  have w4 := s.far (-11) (-39) rfl rfl
  have w5 := s.far (-11) (-41) rfl rfl
  have w6 := s.far 3 (-12) rfl rfl
  have w7 := s.far 3 (-19) rfl rfl
  have w8 := s.far (-12) (-43) rfl rfl
  have w9 := s.far 1 (-13) rfl rfl
  have w10 := s.far (-7) (-27) rfl rfl
  have w11 := s.far (-5) (-24) rfl rfl
  have w12 := s.far (-6) (-27) rfl rfl
  have w13 := s.far (-1) (-5) rfl rfl
  have w14 := s.far 1 (-6) rfl rfl
  have w15 := s.far (-3) (-20) rfl rfl
  have w16 := s.far (-9) (-33) rfl rfl
  have w17 := Nat.lt_trans h0 w0
  have w18 := Nat.lt_trans h0 w2
  have w19 := Nat.lt_trans h4 h0
  have w20 := s.flip (-27) (-16) rfl (fun z => s.noAP 6 (-5) (-16) (-27) rfl rfl rfl h7 w17 z)
  have w21 := s.flip (-17) (-11) rfl (fun z => s.noAP 1 (-5) (-11) (-17) rfl rfl rfl w1 w18 z)
  have w22 := s.flip (-19) (-11) rfl (fun z => s.noAP 5 (-3) (-11) (-19) rfl rfl rfl w19 w2 z)
  have w23 := Nat.lt_trans w20 w3
  have w24 := Nat.lt_trans w20 h1
  have w25 := Nat.lt_trans w21 w4
  have w26 := Nat.lt_trans w22 w5
  have w27 := s.flip (-27) (-12) rfl (fun z => s.noAP 3 (-12) (-27) (-42) rfl rfl rfl w6 z w24)
  have w28 := s.flip (-61) (-39) rfl (fun z => s.noAP 5 (-17) (-39) (-61) rfl rfl rfl h6 w25 z)
  have w29 := s.flip (-63) (-41) rfl (fun z => s.noAP 3 (-19) (-41) (-63) rfl rfl rfl w7 w26 z)
  have w30 := Nat.lt_trans w27 w8
  have w31 := Nat.lt_trans h3 w28
  have w32 := Nat.lt_trans w23 w29
  have w33 := s.flip (-27) (-11) rfl (fun z => s.noAP 5 (-11) (-27) (-43) rfl rfl rfl h5 z w30)
  have w34 := s.flip (-24) (-9) rfl (fun z => s.noAP 6 (-9) (-24) (-39) rfl rfl rfl h8 z w31)
  have w35 := s.flip (-27) (-13) rfl (fun z => s.noAP 1 (-13) (-27) (-41) rfl rfl rfl w9 z w32)
  have w36 := Nat.lt_trans w10 w33
  have w37 := Nat.lt_trans w11 w34
  have w38 := Nat.lt_trans w12 w35
  have w39 := s.flip (-7) (-3) rfl (fun z => s.noAP 1 (-3) (-7) (-11) rfl rfl rfl h9 z w36)
  have w40 := s.flip (-13) (-9) rfl (fun z => s.noAP (-1) (-5) (-9) (-13) rfl rfl rfl w13 w37 z)
  have w41 := s.flip (-20) (-13) rfl (fun z => s.noAP 1 (-6) (-13) (-20) rfl rfl rfl w14 w38 z)
  have w42 := Nat.lt_trans w39 w15
  have w43 := Nat.lt_trans w40 w16
  have w44 := Nat.lt_trans w41 w43
  exact s.noAP 6 (-7) (-20) (-33) rfl rfl rfl h2 w42 w44

private theorem p424473 {t : Int → Nat} (s : Inputs t) : t 6 < t (-3) → t 6 < t (-7) → t (-24) < t (-61) → t 5 < t (-5) → t 5 < t (-11) → t 5 < t (-17) → t 6 < t (-5) → t 6 < t (-9) → t 6 < t (-11) → t 4 < t (-7) → t 1 < t (-2) → t 1 < t (-3) → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have w0 := s.far (-3) (-12) rfl rfl
  have w1 := s.far (-1) 6 rfl rfl
  have w2 := s.far (-12) (-42) rfl rfl
  have w3 := s.far (-6) (-21) rfl rfl
  have w4 := s.far (-16) (-63) rfl rfl
  have w5 := s.far (-12) (-45) rfl rfl
  have w6 := s.far (-5) (-18) rfl rfl
  have w7 := s.far (-2) (-7) rfl rfl
  have w8 := s.far (-8) (-29) rfl rfl
  have w9 := s.far 2 (-8) rfl rfl
  have w10 := s.far (-7) (-28) rfl rfl
  have w11 := s.flip (-21) (-12) rfl (fun z => s.noAP 6 (-3) (-12) (-21) rfl rfl rfl h0 w0 z)
  have w12 := Nat.lt_trans w1 h0
  have w13 := Nat.lt_trans w11 w2
  have w14 := Nat.lt_trans w3 w11
  have w15 := s.flip (-63) (-42) rfl (fun z => s.noAP 0 (-21) (-42) (-63) rfl rfl rfl (s.start (-21) rfl) w13 z)
  have w16 := s.flip (-18) (-12) rfl (fun z => s.noAP 0 (-6) (-12) (-18) rfl rfl rfl (s.start (-6) rfl) w14 z)
  have w17 := Nat.lt_trans w4 w15
  have w18 := Nat.lt_trans w16 w5
  have w19 := s.flip (-3) (-5) rfl (fun z => p424472 s z w17 h1 h2 h3 h4 h5 h6 h7 h11)
  have w20 := s.flip (-1) 1 rfl (fun z => s.noAP 1 (-1) (-3) (-5) rfl rfl rfl z w12 w19)
  have w21 := s.flip (-7) (-5) rfl (fun z => s.noAP (-1) (-3) (-5) (-7) rfl rfl rfl w12 w19 z)
  have w22 := Nat.lt_trans w20 h10
  have w23 := Nat.lt_trans w21 w6
  have w24 := s.flip (-3) (-2) rfl (fun z => s.noAP 0 (-1) (-2) (-3) rfl rfl rfl (s.start (-1) rfl) w22 z)
  have w25 := s.flip (-29) (-18) rfl (fun z => s.noAP 4 (-7) (-18) (-29) rfl rfl rfl h9 w23 z)
  have w26 := Nat.lt_trans w24 w7
  have w27 := Nat.lt_trans w8 w25
  have w28 := s.flip (-11) (-7) rfl (fun z => s.noAP 1 (-3) (-7) (-11) rfl rfl rfl h11 w26 z)
  have w29 := s.flip (-28) (-18) rfl (fun z => s.noAP 2 (-8) (-18) (-28) rfl rfl rfl w9 w27 z)
  have w30 := Nat.lt_trans w28 w10
  have w31 := Nat.lt_trans w29 w18
  exact s.noAP 6 (-11) (-28) (-45) rfl rfl rfl h8 w30 w31

private theorem p424475 {t : Int → Nat} (s : Inputs t) : t 6 < t (-7) → t (-6) < t (-14) → t (-24) < t (-60) → t (-24) < t (-61) → t 5 < t (-5) → t 5 < t (-11) → t 5 < t (-13) → t 5 < t (-17) → t 6 < t (-6) → t 6 < t (-5) → t 6 < t (-8) → t 6 < t (-9) → t 6 < t (-11) → t 6 < t (-12) → t 4 < t (-7) → t 4 < t (-9) → t 1 < t (-2) → t 1 < t (-3) → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have w0 := s.far (-7) (-27) rfl rfl
  have w1 := s.far (-6) (-24) rfl rfl
  have w2 := s.far (-6) (-22) rfl rfl
  have w3 := s.far 1 (-4) rfl rfl
  have w4 := s.far (-12) (-43) rfl rfl
  have w5 := s.far (-8) (-35) rfl rfl
  have w6 := s.far (-4) (-20) rfl rfl
  have w7 := s.far (-4) (-18) rfl rfl
  have w8 := s.far 3 (-18) rfl rfl
  have w9 := s.far (-2) (-8) rfl rfl
  have w10 := s.far 2 (-9) rfl rfl
  have w11 := s.far (-6) (-39) rfl rfl
  have w12 := s.far (-14) (-49) rfl rfl
  have w13 := s.far (-8) (-31) rfl rfl
  have w14 := s.far (-6) (-30) rfl rfl
  have w15 := s.far (-13) (-48) rfl rfl
  have w16 := s.flip (-3) 6 rfl (fun z => p424473 s z h0 h3 h4 h5 h7 h9 h11 h12 h14 h16 h17)
  have w17 := Nat.lt_trans w16 h10
  have w18 := Nat.lt_trans w16 h0
  have w19 := Nat.lt_trans w16 h8
  have w20 := s.flip (-11) (-7) rfl (fun z => s.noAP 1 (-3) (-7) (-11) rfl rfl rfl h17 w18 z)
  have w21 := s.flip (-9) (-6) rfl (fun z => s.noAP 0 (-3) (-6) (-9) rfl rfl rfl (s.start (-3) rfl) w19 z)
  have w22 := Nat.lt_trans w20 w0
  have w23 := Nat.lt_trans w21 w1
  have w24 := Nat.lt_trans w21 w2
  have w25 := Nat.lt_trans w10 w21
  have w26 := Nat.lt_trans w21 h1
  have w27 := s.flip (-43) (-27) rfl (fun z => s.noAP 5 (-11) (-27) (-43) rfl rfl rfl h5 w22 z)
  have w28 := s.flip (-39) (-24) rfl (fun z => s.noAP 6 (-9) (-24) (-39) rfl rfl rfl h11 w23 z)
  have w29 := s.flip (-35) (-22) rfl (fun z => s.noAP 4 (-9) (-22) (-35) rfl rfl rfl h15 w24 z)
  have w30 := s.flip (-22) (-14) rfl (fun z => s.noAP 2 (-6) (-14) (-22) rfl rfl rfl w25 h1 z)
  have w31 := s.flip (-9) (-4) rfl (fun z => s.noAP 1 (-4) (-9) (-14) rfl rfl rfl w3 z w26)
  have w32 := Nat.lt_trans w4 w27
  have w33 := Nat.lt_trans w28 h2
  have w34 := Nat.lt_trans w5 w29
  have w35 := Nat.lt_trans w34 w30
  have w36 := Nat.lt_trans w31 w6
  have w37 := Nat.lt_trans w31 w7
  have w38 := s.flip (-39) (-18) rfl (fun z => s.noAP 3 (-18) (-39) (-60) rfl rfl rfl w8 z w33)
  have w39 := s.flip (-20) (-14) rfl (fun z => s.noAP (-2) (-8) (-14) (-20) rfl rfl rfl w9 w35 z)
  have w40 := s.flip (-31) (-20) rfl (fun z => s.noAP 2 (-9) (-20) (-31) rfl rfl rfl w10 w36 z)
  have w41 := s.flip (-27) (-18) rfl (fun z => s.noAP 0 (-9) (-18) (-27) rfl rfl rfl (s.start (-9) rfl) w37 z)
  have w42 := Nat.lt_trans w11 w38
  have w43 := Nat.lt_trans w39 w12
  have w44 := Nat.lt_trans w40 w43
  have w45 := Nat.lt_trans w32 w41
  have w46 := s.flip (-30) (-18) rfl (fun z => s.noAP 6 (-6) (-18) (-30) rfl rfl rfl h8 w42 z)
  have w47 := s.flip (-31) (-13) rfl (fun z => s.noAP 5 (-13) (-31) (-49) rfl rfl rfl h6 z w44)
  have w48 := s.flip (-12) (-6) rfl (fun z => s.noAP 0 (-6) (-12) (-18) rfl rfl rfl (s.start (-6) rfl) z w45)
  have w49 := Nat.lt_trans w13 w47
  have w50 := Nat.lt_trans w48 w14
  have w51 := s.flip (-18) (-13) rfl (fun z => s.noAP (-3) (-8) (-13) (-18) rfl rfl rfl w17 w49 z)
  have w52 := s.flip (-48) (-30) rfl (fun z => s.noAP 6 (-12) (-30) (-48) rfl rfl rfl h13 w50 z)
  have w53 := Nat.lt_trans w46 w51
  exact cycle w52 w53 w15

private theorem p424476 {t : Int → Nat} (s : Inputs t) : t 6 < t 3 → t 3 < t (-9) → t 4 < t (-7) → t 3 < t (-8) → t 4 < t (-9) → t 15 < t 25 → t 18 < t 30 → t 5 < t 7 → t 17 < t 28 → t 1 < t (-2) → t 16 < t 26 → t 1 < t (-3) → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have w0 := s.far 1 6 rfl rfl
  have w1 := s.far 3 16 rfl rfl
  have w2 := s.far 3 17 rfl rfl
  have w3 := s.far 3 18 rfl rfl
  have w4 := s.far 3 15 rfl rfl
  have w5 := s.far (-4) (-14) rfl rfl
  have w6 := s.far (-14) (-61) rfl rfl
  have w7 := s.far (-14) (-60) rfl rfl
  have w8 := s.far (-6) (-24) rfl rfl
  have w9 := s.far 1 4 rfl rfl
  have w10 := s.flip 6 (-12) rfl (fun z => p424150 s h0 z)
  have w11 := s.flip 6 (-11) rfl (fun z => p424176 s h0 z)
  have w12 := Nat.lt_trans h0 h1
  have w13 := Nat.lt_trans w0 h0
  have w14 := Nat.lt_trans h0 w1
  have w15 := Nat.lt_trans h0 w2
  have w16 := Nat.lt_trans h0 w3
  have w17 := Nat.lt_trans h0 h3
  have w18 := s.flip 5 3 rfl (fun z => s.noAP 1 3 5 7 rfl rfl rfl w13 z h7)
  have w19 := s.flip 6 (-4) rfl (fun z => s.noAP (-4) 6 16 26 rfl rfl rfl z w14 h10)
  have w20 := s.flip 6 (-5) rfl (fun z => s.noAP (-5) 6 17 28 rfl rfl rfl z w15 h8)
  have w21 := s.flip 6 (-6) rfl (fun z => s.noAP (-6) 6 18 30 rfl rfl rfl z w16 h6)
  have w22 := s.flip 5 (-17) rfl (fun z => p423961 s w18 z)
  have w23 := s.flip 5 (-13) rfl (fun z => p424123 s w18 z)
  have w24 := s.flip 5 (-11) rfl (fun z => p424175 s w18 z)
  have w25 := Nat.lt_trans w18 w4
  have w26 := s.flip (-24) (-14) rfl (fun z => s.noAP 6 (-4) (-14) (-24) rfl rfl rfl w19 w5 z)
  have w27 := s.flip 5 (-5) rfl (fun z => s.noAP (-5) 5 15 25 rfl rfl rfl z w25 h5)
  have w28 := Nat.lt_trans w26 w6
  have w29 := Nat.lt_trans w26 w7
  have w30 := Nat.lt_trans w8 w26
  have w31 := s.flip (-7) 6 rfl (fun z => p424475 s z w30 w29 w28 w27 w24 w23 w22 w21 w20 w17 w12 w11 w10 h2 h4 h9 h11)
  have w32 := s.flip 2 6 rfl (fun z => p424236 s z w31)
  have w33 := Nat.lt_trans h2 w31
  have w34 := Nat.lt_trans w32 h0
  have w35 := s.flip 4 2 rfl (fun z => s.noAP 0 2 4 6 rfl rfl rfl (s.start 2 rfl) z w33)
  have w36 := s.flip 2 1 rfl (fun z => s.noAP 0 1 2 3 rfl rfl rfl (s.start 1 rfl) z w34)
  exact cycle w36 w9 w35

private theorem p424478 {t : Int → Nat} (s : Inputs t) : t 5 < t 14 → t 16 < t 7 → t 20 < t 9 → False := by
  intro h0 h1 h2
  have w0 := s.far 9 35 rfl rfl
  have w1 := s.far 6 23 rfl rfl
  have w2 := s.far 6 24 rfl rfl
  have w3 := s.far 4 14 rfl rfl
  have w4 := s.far (-4) 20 rfl rfl
  have w5 := s.far (-3) 20 rfl rfl
  have w6 := s.far 7 33 rfl rfl
  have w7 := s.far 12 50 rfl rfl
  have w8 := s.far 3 12 rfl rfl
  have w9 := s.far (-1) 5 rfl rfl
  have w10 := s.far (-16) (-61) rfl rfl
  have w11 := s.far (-11) (-40) rfl rfl
  have w12 := s.far 2 (-19) rfl rfl
  have w13 := s.far (-15) (-61) rfl rfl
  have w14 := s.far (-11) (-49) rfl rfl
  have w15 := s.far (-11) (-44) rfl rfl
  have w16 := s.far (-1) 4 rfl rfl
  have w17 := s.far 2 13 rfl rfl
  have w18 := s.far 7 27 rfl rfl
  have w19 := s.far 3 15 rfl rfl
  have w20 := s.far 4 15 rfl rfl
  have w21 := s.far 4 20 rfl rfl
  have w22 := s.far 3 14 rfl rfl
  have w23 := s.far 11 44 rfl rfl
  have w24 := s.far 4 17 rfl rfl
  have w25 := s.far 9 44 rfl rfl
  have w26 := s.far (-5) 20 rfl rfl
  have w27 := s.far 7 25 rfl rfl
  have w28 := s.far 15 60 rfl rfl
  have w29 := s.far 7 30 rfl rfl
  have w30 := s.far 7 29 rfl rfl
  have w31 := s.far 9 42 rfl rfl
  have w32 := s.far 18 64 rfl rfl
  have w33 := s.far (-4) 16 rfl rfl
  have w34 := s.far 5 18 rfl rfl
  have w35 := s.far 7 28 rfl rfl
  have w36 := s.far 9 40 rfl rfl
  have w37 := s.far 17 60 rfl rfl
  have w38 := s.far 4 16 rfl rfl
  have w39 := s.far 1 4 rfl rfl
  have w40 := s.far 7 26 rfl rfl
  have w41 := s.far 1 5 rfl rfl
  have w42 := s.far 6 21 rfl rfl
  have w43 := s.far 5 20 rfl rfl
  have w44 := s.far (-3) (-11) rfl rfl
  have w45 := s.far (-5) (-19) rfl rfl
  have w46 := s.far 1 (-5) rfl rfl
  have w47 := s.far (-11) (-42) rfl rfl
  have w48 := s.far (-4) 15 rfl rfl
  have w49 := s.far (-2) (-7) rfl rfl
  have w50 := s.far (-1) (-4) rfl rfl
  have w51 := s.far (-7) (-25) rfl rfl
  have w52 := s.far 2 (-7) rfl rfl
  have w53 := s.far (-3) (-16) rfl rfl
  have w54 := s.far (-3) (-15) rfl rfl
  have w55 := Nat.lt_trans w43 h2
  have w56 := s.flip 13 9 rfl (fun z => p424302 s w55 z)
  have w57 := s.flip 1 (-3) rfl (fun z => s.noAP (-3) 1 5 9 rfl rfl rfl z w41 w55)
  have w58 := Nat.lt_trans h1 w40
  have w59 := Nat.lt_trans w38 h1
  have w60 := s.flip 1 (-2) rfl (fun z => s.noAP (-2) 1 4 7 rfl rfl rfl z w39 w59)
  have w61 := Nat.lt_trans h2 w36
  have w62 := s.flip 60 40 rfl (fun z => s.noAP 0 20 40 60 rfl rfl rfl (s.start 20 rfl) w61 z)
  have w63 := Nat.lt_trans w37 w62
  have w64 := Nat.lt_trans h1 w35
  have w65 := s.flip 40 28 rfl (fun z => p424351 s w64 z)
  have w66 := Nat.lt_trans w63 w65
  have w67 := Nat.lt_trans w33 h1
  have w68 := Nat.lt_trans h2 w31
  have w69 := s.flip 64 42 rfl (fun z => p424283 s w68 z)
  have w70 := Nat.lt_trans w32 w69
  have w71 := Nat.lt_trans h1 w30
  have w72 := s.flip 42 29 rfl (fun z => p424341 s w71 z)
  have w73 := Nat.lt_trans w70 w72
  have w74 := s.flip 18 7 rfl (fun z => s.noAP (-4) 7 18 29 rfl rfl rfl w67 z w73)
  have w75 := Nat.lt_trans w34 w74
  have w76 := Nat.lt_trans w74 w29
  have w77 := Nat.lt_trans w28 w62
  have w78 := s.flip 10 7 rfl (fun z => p424301 s w59 z)
  have w79 := Nat.lt_trans w78 w27
  have w80 := Nat.lt_trans h2 w25
  have w81 := Nat.lt_trans h1 w29
  have w82 := s.flip 44 30 rfl (fun z => p424329 s w81 z)
  have w83 := Nat.lt_trans w80 w82
  have w84 := s.flip 20 10 rfl (fun z => s.noAP 0 10 20 30 rfl rfl rfl (s.start 10 rfl) z w83)
  have w85 := Nat.lt_trans w26 w84
  have w86 := s.flip 40 25 rfl (fun z => s.noAP (-5) 10 25 40 rfl rfl rfl w85 w79 z)
  have w87 := Nat.lt_trans w77 w86
  have w88 := Nat.lt_trans w23 w82
  have w89 := Nat.lt_trans w68 w72
  have w90 := s.flip 20 11 rfl (fun z => p424324 s z w89)
  have w91 := Nat.lt_trans w43 w90
  have w92 := s.flip 17 11 rfl (fun z => p424285 s w91 z)
  have w93 := Nat.lt_trans w92 w88
  have w94 := s.flip 4 (-9) rfl (fun z => s.noAP (-9) 4 17 30 rfl rfl rfl z w24 w93)
  have w95 := Nat.lt_trans w21 h2
  have w96 := s.flip 14 9 rfl (fun z => p424284 s w95 z)
  have w97 := Nat.lt_trans w96 w36
  have w98 := Nat.lt_trans w97 w86
  have w99 := s.flip 3 (-8) rfl (fun z => s.noAP (-8) 3 14 25 rfl rfl rfl z w22 w98)
  have w100 := Nat.lt_trans w78 w40
  have w101 := Nat.lt_trans w43 w84
  have w102 := s.flip 15 10 rfl (fun z => s.noAP 0 5 10 15 rfl rfl rfl (s.start 5 rfl) w101 z)
  have w103 := Nat.lt_trans w102 w100
  have w104 := s.flip 4 (-7) rfl (fun z => s.noAP (-7) 4 15 26 rfl rfl rfl z w20 w103)
  have w105 := Nat.lt_trans w78 w18
  have w106 := Nat.lt_trans w102 w105
  have w107 := s.flip 3 (-9) rfl (fun z => s.noAP (-9) 3 15 27 rfl rfl rfl z w19 w106)
  have w108 := s.flip 3 6 rfl (fun z => p424476 s z w107 w104 w99 w94 w87 w76 w75 w66 w60 w58 w57)
  have w109 := s.flip 9 6 rfl (fun z => s.noAP 0 3 6 9 rfl rfl rfl (s.start 3 rfl) w108 z)
  have w110 := Nat.lt_trans w109 w42
  have w111 := Nat.lt_trans w56 w110
  have w112 := Nat.lt_trans w97 w65
  have w113 := s.flip 42 28 rfl (fun z => s.noAP 0 14 28 42 rfl rfl rfl (s.start 14 rfl) w112 z)
  have w114 := Nat.lt_trans w70 w113
  have w115 := s.flip 18 8 rfl (fun z => p424271 s z w114)
  have w116 := Nat.lt_trans w34 w115
  have w117 := Nat.lt_trans w95 w109
  have w118 := s.flip 4 2 rfl (fun z => s.noAP 0 2 4 6 rfl rfl rfl (s.start 2 rfl) z w117)
  have w119 := Nat.lt_trans w16 w118
  have w120 := s.flip 5 2 rfl (fun z => s.noAP (-1) 2 5 8 rfl rfl rfl w119 z w116)
  have w121 := Nat.lt_trans w120 w17
  have w122 := s.flip 5 (-3) rfl (fun z => s.noAP (-3) 5 13 21 rfl rfl rfl z w121 w111)
  have w123 := s.flip (-19) (-11) rfl (fun z => s.noAP 5 (-3) (-11) (-19) rfl rfl rfl w122 w44 z)
  have w124 := Nat.lt_trans w45 w123
  have w125 := s.flip (-17) (-11) rfl (fun z => s.noAP 1 (-5) (-11) (-17) rfl rfl rfl w46 w124 z)
  have w126 := Nat.lt_trans w125 w47
  have w127 := Nat.lt_trans w125 w15
  have w128 := Nat.lt_trans w125 w14
  have w129 := Nat.lt_trans w123 w11
  have w130 := s.flip (-61) (-40) rfl (fun z => s.noAP 2 (-19) (-40) (-61) rfl rfl rfl w12 w129 z)
  have w131 := Nat.lt_trans w13 w130
  have w132 := Nat.lt_trans w10 w130
  have w133 := s.flip 5 (-9) rfl (fun z => p424207 s w120 z)
  have w134 := Nat.lt_trans w9 w122
  have w135 := Nat.lt_trans h1 w6
  have w136 := s.flip 50 33 rfl (fun z => p424296 s w135 z)
  have w137 := Nat.lt_trans w7 w136
  have w138 := Nat.lt_trans w5 h2
  have w139 := s.flip 33 21 rfl (fun z => s.noAP (-3) 9 21 33 rfl rfl rfl w138 w110 z)
  have w140 := Nat.lt_trans w137 w139
  have w141 := s.flip 3 (-6) rfl (fun z => s.noAP (-6) 3 12 21 rfl rfl rfl z w8 w140)
  have w142 := Nat.lt_trans w4 h2
  have w143 := Nat.lt_trans w142 w109
  have w144 := s.flip 16 6 rfl (fun z => s.noAP (-4) 6 16 26 rfl rfl rfl w143 z w58)
  have w145 := s.flip 16 (-23) rfl (fun z => p423576 s w144 z)
  have w146 := Nat.lt_trans w109 w2
  have w147 := Nat.lt_trans w96 w146
  have w148 := s.flip 4 (-6) rfl (fun z => s.noAP (-6) 4 14 24 rfl rfl rfl z w3 w147)
  have w149 := Nat.lt_trans w109 w1
  have w150 := Nat.lt_trans w96 w149
  have w151 := s.flip 9 (-24) rfl (fun z => p423485 s w109 z)
  have w152 := Nat.lt_trans w96 w151
  have w153 := Nat.lt_trans h1 w18
  have w154 := Nat.lt_trans h2 w0
  have w155 := s.flip 5 (-10) rfl (fun z => s.noAP (-10) 5 20 35 rfl rfl rfl z w43 w154)
  have w156 := s.flip 5 16 rfl (fun z => p424463 s z h0 w75 w96)
  have w157 := s.flip 5 (-6) rfl (fun z => s.noAP (-6) 5 16 27 rfl rfl rfl z w156 w153)
  have w158 := s.flip 5 (-4) rfl (fun z => s.noAP (-4) 5 14 23 rfl rfl rfl z h0 w150)
  have w159 := Nat.lt_trans w158 w48
  have w160 := s.flip 5 (-5) rfl (fun z => s.noAP (-5) 5 15 25 rfl rfl rfl z w159 w87)
  have w161 := s.flip (-4) (-6) rfl (fun z => p424466 s z w126 w127 w128 w132 w141 w148 w145 w152 w133 w157 h1 h2)
  have w162 := s.flip (-4) (-2) rfl (fun z => s.noAP 0 (-2) (-4) (-6) rfl rfl rfl (s.start (-2) rfl) z w161)
  have w163 := Nat.lt_trans w162 w49
  have w164 := s.flip (-10) (-7) rfl (fun z => s.noAP (-1) (-4) (-7) (-10) rfl rfl rfl w50 w163 z)
  have w165 := Nat.lt_trans w164 w51
  have w166 := s.flip (-40) (-25) rfl (fun z => s.noAP 5 (-10) (-25) (-40) rfl rfl rfl w155 w165 z)
  have w167 := Nat.lt_trans w132 w166
  have w168 := Nat.lt_trans w131 w166
  have w169 := s.flip (-16) (-7) rfl (fun z => s.noAP 2 (-7) (-16) (-25) rfl rfl rfl w52 z w167)
  have w170 := s.flip (-15) (-5) rfl (fun z => s.noAP 5 (-5) (-15) (-25) rfl rfl rfl w160 z w168)
  have w171 := Nat.lt_trans w53 w169
  have w172 := Nat.lt_trans w54 w170
  have w173 := s.flip (-11) (-7) rfl (fun z => s.noAP 1 (-3) (-7) (-11) rfl rfl rfl w57 w171 z)
  have w174 := s.flip (-7) (-5) rfl (fun z => s.noAP (-1) (-3) (-5) (-7) rfl rfl rfl w134 w172 z)
  exact cycle w173 w174 w124

private theorem p424479 {t : Int → Nat} (s : Inputs t) : t 16 < t 7 → t 20 < t 9 → False := by
  intro h0 h1
  have w0 := s.far 9 44 rfl rfl
  have w1 := s.far 1 5 rfl rfl
  have w2 := s.far 4 20 rfl rfl
  have w3 := s.far 15 60 rfl rfl
  have w4 := s.far 9 40 rfl rfl
  have w5 := s.far 17 60 rfl rfl
  have w6 := s.far 9 42 rfl rfl
  have w7 := s.far 18 64 rfl rfl
  have w8 := s.far (-4) 16 rfl rfl
  have w9 := s.far 4 16 rfl rfl
  have w10 := s.far 7 28 rfl rfl
  have w11 := s.far 7 29 rfl rfl
  have w12 := s.far 1 4 rfl rfl
  have w13 := s.far 7 25 rfl rfl
  have w14 := s.far 7 26 rfl rfl
  have w15 := s.far 7 27 rfl rfl
  have w16 := s.far 11 44 rfl rfl
  have w17 := s.far 7 30 rfl rfl
  have w18 := s.far (-5) 20 rfl rfl
  have w19 := s.far 5 20 rfl rfl
  have w20 := s.far 5 18 rfl rfl
  have w21 := s.far 4 17 rfl rfl
  have w22 := s.far 3 14 rfl rfl
  have w23 := s.far 4 15 rfl rfl
  have w24 := s.far 3 15 rfl rfl
  have w25 := s.far (-1) 4 rfl rfl
  have w26 := s.far 2 14 rfl rfl
  have w27 := Nat.lt_trans h1 w6
  have w28 := s.flip 64 42 rfl (fun z => p424283 s w27 z)
  have w29 := Nat.lt_trans w7 w28
  have w30 := Nat.lt_trans h1 w4
  have w31 := s.flip 60 40 rfl (fun z => s.noAP 0 20 40 60 rfl rfl rfl (s.start 20 rfl) w30 z)
  have w32 := Nat.lt_trans w5 w31
  have w33 := Nat.lt_trans w3 w31
  have w34 := Nat.lt_trans w2 h1
  have w35 := s.flip 14 9 rfl (fun z => p424284 s w34 z)
  have w36 := Nat.lt_trans w35 w4
  have w37 := Nat.lt_trans w19 h1
  have w38 := s.flip 1 (-3) rfl (fun z => s.noAP (-3) 1 5 9 rfl rfl rfl z w1 w37)
  have w39 := Nat.lt_trans h1 w0
  have w40 := Nat.lt_trans w8 h0
  have w41 := Nat.lt_trans w9 h0
  have w42 := Nat.lt_trans h0 w14
  have w43 := Nat.lt_trans h0 w10
  have w44 := Nat.lt_trans h0 w11
  have w45 := Nat.lt_trans h0 w17
  have w46 := s.flip 1 (-2) rfl (fun z => s.noAP (-2) 1 4 7 rfl rfl rfl z w12 w41)
  have w47 := s.flip 10 7 rfl (fun z => p424301 s w41 z)
  have w48 := s.flip 40 28 rfl (fun z => p424351 s w43 z)
  have w49 := s.flip 42 29 rfl (fun z => p424341 s w44 z)
  have w50 := s.flip 44 30 rfl (fun z => p424329 s w45 z)
  have w51 := Nat.lt_trans w47 w13
  have w52 := Nat.lt_trans w47 w14
  have w53 := Nat.lt_trans w47 w15
  have w54 := Nat.lt_trans w36 w48
  have w55 := Nat.lt_trans w32 w48
  have w56 := Nat.lt_trans w27 w49
  have w57 := Nat.lt_trans w29 w49
  have w58 := Nat.lt_trans w16 w50
  have w59 := Nat.lt_trans w39 w50
  have w60 := s.flip 42 28 rfl (fun z => s.noAP 0 14 28 42 rfl rfl rfl (s.start 14 rfl) w54 z)
  have w61 := s.flip 20 11 rfl (fun z => p424324 s z w56)
  have w62 := s.flip 18 7 rfl (fun z => s.noAP (-4) 7 18 29 rfl rfl rfl w40 z w57)
  have w63 := s.flip 20 10 rfl (fun z => s.noAP 0 10 20 30 rfl rfl rfl (s.start 10 rfl) z w59)
  have w64 := Nat.lt_trans w29 w60
  have w65 := Nat.lt_trans w19 w61
  have w66 := Nat.lt_trans w20 w62
  have w67 := Nat.lt_trans w62 w17
  have w68 := Nat.lt_trans w18 w63
  have w69 := Nat.lt_trans w19 w63
  have w70 := s.flip 18 8 rfl (fun z => p424271 s z w64)
  have w71 := s.flip 17 11 rfl (fun z => p424285 s w65 z)
  have w72 := s.flip 40 25 rfl (fun z => s.noAP (-5) 10 25 40 rfl rfl rfl w68 w51 z)
  have w73 := s.flip 15 10 rfl (fun z => s.noAP 0 5 10 15 rfl rfl rfl (s.start 5 rfl) w69 z)
  have w74 := Nat.lt_trans w20 w70
  have w75 := Nat.lt_trans w71 w58
  have w76 := Nat.lt_trans w36 w72
  have w77 := Nat.lt_trans w33 w72
  have w78 := Nat.lt_trans w73 w52
  have w79 := Nat.lt_trans w73 w53
  have w80 := s.flip 4 (-9) rfl (fun z => s.noAP (-9) 4 17 30 rfl rfl rfl z w21 w75)
  have w81 := s.flip 3 (-8) rfl (fun z => s.noAP (-8) 3 14 25 rfl rfl rfl z w22 w76)
  have w82 := s.flip 4 (-7) rfl (fun z => s.noAP (-7) 4 15 26 rfl rfl rfl z w23 w78)
  have w83 := s.flip 3 (-9) rfl (fun z => s.noAP (-9) 3 15 27 rfl rfl rfl z w24 w79)
  have w84 := s.flip 3 6 rfl (fun z => p424476 s z w83 w82 w81 w80 w77 w67 w66 w55 w46 w42 w38)
  have w85 := s.flip 9 6 rfl (fun z => s.noAP 0 3 6 9 rfl rfl rfl (s.start 3 rfl) w84 z)
  have w86 := Nat.lt_trans w34 w85
  have w87 := s.flip 4 2 rfl (fun z => s.noAP 0 2 4 6 rfl rfl rfl (s.start 2 rfl) z w86)
  have w88 := Nat.lt_trans w25 w87
  have w89 := s.flip 5 2 rfl (fun z => s.noAP (-1) 2 5 8 rfl rfl rfl w88 z w74)
  have w90 := s.flip 14 5 rfl (fun z => p424478 s z h0 h1)
  exact cycle w89 w26 w90

private theorem p424480 {t : Int → Nat} (s : Inputs t) : t 18 < t 8 → t 20 < t 9 → False := by
  intro h0 h1
  have w0 := s.far 9 37 rfl rfl
  have w1 := s.far 11 54 rfl rfl
  have w2 := s.far 5 20 rfl rfl
  have w3 := s.far 3 19 rfl rfl
  have w4 := s.far 3 18 rfl rfl
  have w5 := s.far 1 5 rfl rfl
  have w6 := s.far (-6) (-26) rfl rfl
  have w7 := s.far (-6) 21 rfl rfl
  have w8 := s.far 9 38 rfl rfl
  have w9 := s.far 16 56 rfl rfl
  have w10 := s.far 12 50 rfl rfl
  have w11 := s.far 4 18 rfl rfl
  have w12 := s.far 6 25 rfl rfl
  have w13 := s.far (-1) 6 rfl rfl
  have w14 := s.far 2 7 rfl rfl
  have w15 := s.far 1 6 rfl rfl
  have w16 := s.far 9 39 rfl rfl
  have w17 := s.far 16 58 rfl rfl
  have w18 := s.far 9 36 rfl rfl
  have w19 := s.far 11 52 rfl rfl
  have w20 := s.far 7 25 rfl rfl
  have w21 := s.far 4 20 rfl rfl
  have w22 := s.far 9 32 rfl rfl
  have w23 := s.far 6 21 rfl rfl
  have w24 := s.far 9 40 rfl rfl
  have w25 := s.far 16 60 rfl rfl
  have w26 := s.far 9 33 rfl rfl
  have w27 := s.far (-6) (-21) rfl rfl
  have w28 := s.far 1 (-10) rfl rfl
  have w29 := s.far (-8) (-32) rfl rfl
  have w30 := s.far 5 18 rfl rfl
  have w31 := s.far 8 29 rfl rfl
  have w32 := s.far (-1) (-4) rfl rfl
  have w33 := s.far (-4) (-15) rfl rfl
  have w34 := s.far (-2) 7 rfl rfl
  have w35 := s.far (-4) (-20) rfl rfl
  have w36 := s.far (-4) (-14) rfl rfl
  have w37 := s.far (-15) (-64) rfl rfl
  have w38 := s.far (-9) (-33) rfl rfl
  have w39 := s.far 2 (-20) rfl rfl
  have w40 := s.far 2 (-9) rfl rfl
  have w41 := s.far (-2) (-8) rfl rfl
  have w42 := s.far (-12) (-42) rfl rfl
  have w43 := s.far (-14) (-50) rfl rfl
  have w44 := s.far (-4) (-31) rfl rfl
  have w45 := Nat.lt_trans h1 w26
  have w46 := Nat.lt_trans h1 w24
  have w47 := s.flip 60 40 rfl (fun z => s.noAP 0 20 40 60 rfl rfl rfl (s.start 20 rfl) w46 z)
  have w48 := Nat.lt_trans w25 w47
  have w49 := s.flip 7 16 rfl (fun z => p424479 s z h1)
  have w50 := s.flip 25 16 rfl (fun z => p424270 s w49 z)
  have w51 := Nat.lt_trans w50 w48
  have w52 := s.flip 7 20 rfl (fun z => p424419 s z w51)
  have w53 := s.flip 7 (-6) rfl (fun z => s.noAP (-6) 7 20 33 rfl rfl rfl z w52 w45)
  have w54 := Nat.lt_trans w34 w53
  have w55 := Nat.lt_trans w21 h1
  have w56 := s.flip 14 9 rfl (fun z => p424284 s w55 z)
  have w57 := Nat.lt_trans w56 w22
  have w58 := Nat.lt_trans h1 w18
  have w59 := s.flip 52 36 rfl (fun z => p424355 s w58 z)
  have w60 := Nat.lt_trans w19 w59
  have w61 := Nat.lt_trans h1 w16
  have w62 := s.flip 58 39 rfl (fun z => p424317 s w61 z)
  have w63 := Nat.lt_trans w17 w62
  have w64 := Nat.lt_trans w50 w63
  have w65 := s.flip 25 11 rfl (fun z => p424261 s z w64)
  have w66 := Nat.lt_trans w65 w60
  have w67 := s.flip 25 14 rfl (fun z => p424339 s z w66)
  have w68 := Nat.lt_trans w20 w67
  have w69 := s.flip 21 14 rfl (fun z => s.noAP 0 7 14 21 rfl rfl rfl (s.start 7 rfl) w68 z)
  have w70 := Nat.lt_trans w69 w57
  have w71 := s.flip 21 10 rfl (fun z => p424290 s z w70)
  have w72 := Nat.lt_trans w23 w71
  have w73 := Nat.lt_trans w20 w65
  have w74 := Nat.lt_trans w12 w67
  have w75 := Nat.lt_trans w74 w56
  have w76 := s.flip 6 3 rfl (fun z => s.noAP 0 3 6 9 rfl rfl rfl (s.start 3 rfl) z w75)
  have w77 := Nat.lt_trans w13 w76
  have w78 := s.flip 7 3 rfl (fun z => s.noAP (-1) 3 7 11 rfl rfl rfl w77 z w73)
  have w79 := Nat.lt_trans w14 w78
  have w80 := s.flip 2 1 rfl (fun z => s.noAP 0 1 2 3 rfl rfl rfl (s.start 1 rfl) z w79)
  have w81 := Nat.lt_trans w80 w15
  have w82 := s.flip 2 (-2) rfl (fun z => s.noAP (-2) 2 6 10 rfl rfl rfl z w81 w72)
  have w83 := s.flip (-10) (-6) rfl (fun z => s.noAP 2 (-2) (-6) (-10) rfl rfl rfl w82 w54 z)
  have w84 := Nat.lt_trans w83 w27
  have w85 := s.flip (-32) (-21) rfl (fun z => s.noAP 1 (-10) (-21) (-32) rfl rfl rfl w28 w84 z)
  have w86 := Nat.lt_trans w29 w85
  have w87 := s.flip 50 32 rfl (fun z => p424256 s w57 z)
  have w88 := Nat.lt_trans w10 w87
  have w89 := Nat.lt_trans h1 w8
  have w90 := s.flip 56 38 rfl (fun z => p424333 s w89 z)
  have w91 := Nat.lt_trans w9 w90
  have w92 := Nat.lt_trans w50 w91
  have w93 := s.flip 25 12 rfl (fun z => p424292 s z w92)
  have w94 := Nat.lt_trans w12 w93
  have w95 := s.flip 18 12 rfl (fun z => s.noAP 0 6 12 18 rfl rfl rfl (s.start 6 rfl) w94 z)
  have w96 := Nat.lt_trans w95 w88
  have w97 := s.flip 4 (-10) rfl (fun z => s.noAP (-10) 4 18 32 rfl rfl rfl z w11 w96)
  have w98 := Nat.lt_trans w53 w7
  have w99 := Nat.lt_trans w98 w71
  have w100 := s.flip 7 4 rfl (fun z => p424301 s z w99)
  have w101 := Nat.lt_trans w14 w100
  have w102 := s.flip 6 4 rfl (fun z => s.noAP 0 2 4 6 rfl rfl rfl (s.start 2 rfl) w101 z)
  have w103 := Nat.lt_trans w102 w97
  have w104 := Nat.lt_trans w83 w6
  have w105 := s.flip (-42) (-26) rfl (fun z => s.noAP 6 (-10) (-26) (-42) rfl rfl rfl w103 w104 z)
  have w106 := Nat.lt_trans w97 w83
  have w107 := Nat.lt_trans w80 w5
  have w108 := Nat.lt_trans w78 w4
  have w109 := s.flip 7 (-12) rfl (fun z => p424151 s w78 z)
  have w110 := Nat.lt_trans w76 w3
  have w111 := Nat.lt_trans w2 h1
  have w112 := s.flip 13 9 rfl (fun z => p424302 s w111 z)
  have w113 := Nat.lt_trans w112 w22
  have w114 := Nat.lt_trans h1 w0
  have w115 := s.flip 54 37 rfl (fun z => p424345 s w114 z)
  have w116 := Nat.lt_trans w1 w115
  have w117 := Nat.lt_trans w65 w116
  have w118 := s.flip 25 13 rfl (fun z => p424310 s z w117)
  have w119 := Nat.lt_trans w20 w118
  have w120 := s.flip 19 13 rfl (fun z => p424304 s w119 z)
  have w121 := Nat.lt_trans w120 w113
  have w122 := s.flip 6 (-7) rfl (fun z => s.noAP (-7) 6 19 32 rfl rfl rfl z w110 w121)
  have w123 := Nat.lt_trans w30 h0
  have w124 := Nat.lt_trans h0 w31
  have w125 := s.flip 2 (-1) rfl (fun z => s.noAP (-1) 2 5 8 rfl rfl rfl z w107 w123)
  have w126 := s.flip 7 (-4) rfl (fun z => s.noAP (-4) 7 18 29 rfl rfl rfl z w108 w124)
  have w127 := s.flip (-7) (-4) rfl (fun z => s.noAP 2 (-1) (-4) (-7) rfl rfl rfl w125 w32 z)
  have w128 := s.flip (-26) (-15) rfl (fun z => s.noAP 7 (-4) (-15) (-26) rfl rfl rfl w126 w33 z)
  have w129 := Nat.lt_trans w34 w126
  have w130 := Nat.lt_trans w127 w35
  have w131 := Nat.lt_trans w127 w36
  have w132 := Nat.lt_trans w128 w37
  have w133 := s.flip (-6) (-4) rfl (fun z => s.noAP 0 (-2) (-4) (-6) rfl rfl rfl (s.start (-2) rfl) w129 z)
  have w134 := s.flip (-33) (-20) rfl (fun z => s.noAP 6 (-7) (-20) (-33) rfl rfl rfl w122 w130 z)
  have w135 := s.flip (-21) (-14) rfl (fun z => s.noAP 0 (-7) (-14) (-21) rfl rfl rfl (s.start (-7) rfl) w131 z)
  have w136 := Nat.lt_trans w105 w132
  have w137 := Nat.lt_trans w106 w133
  have w138 := Nat.lt_trans w38 w134
  have w139 := Nat.lt_trans w86 w135
  have w140 := s.flip (-42) (-20) rfl (fun z => s.noAP 2 (-20) (-42) (-64) rfl rfl rfl w39 z w136)
  have w141 := s.flip (-31) (-20) rfl (fun z => s.noAP 2 (-9) (-20) (-31) rfl rfl rfl w40 w138 z)
  have w142 := s.flip (-20) (-14) rfl (fun z => s.noAP (-2) (-8) (-14) (-20) rfl rfl rfl w41 w139 z)
  have w143 := Nat.lt_trans w42 w140
  have w144 := Nat.lt_trans w141 w142
  have w145 := s.flip (-12) (-4) rfl (fun z => s.noAP 4 (-4) (-12) (-20) rfl rfl rfl w137 z w143)
  have w146 := Nat.lt_trans w144 w43
  have w147 := Nat.lt_trans w145 w44
  exact s.noAP 7 (-12) (-31) (-50) rfl rfl rfl w109 w147 w146

private theorem p424481 {t : Int → Nat} (s : Inputs t) : t 20 < t 9 → False := by
  intro h0
  have w0 := s.far 5 20 rfl rfl
  have w1 := s.far 9 33 rfl rfl
  have w2 := s.far 9 36 rfl rfl
  have w3 := s.far 9 37 rfl rfl
  have w4 := s.far 9 38 rfl rfl
  have w5 := s.far 9 39 rfl rfl
  have w6 := s.far 9 40 rfl rfl
  have w7 := s.far 9 32 rfl rfl
  have w8 := s.far 9 34 rfl rfl
  have w9 := s.far 11 52 rfl rfl
  have w10 := s.far 11 54 rfl rfl
  have w11 := s.far 16 56 rfl rfl
  have w12 := s.far 16 58 rfl rfl
  have w13 := s.far 16 60 rfl rfl
  have w14 := s.far 12 50 rfl rfl
  have w15 := s.far (-2) 7 rfl rfl
  have w16 := s.far 6 25 rfl rfl
  have w17 := s.far 7 25 rfl rfl
  have w18 := s.far 4 18 rfl rfl
  have w19 := s.far (-1) 6 rfl rfl
  have w20 := s.far 4 19 rfl rfl
  have w21 := s.far 6 21 rfl rfl
  have w22 := s.far 2 7 rfl rfl
  have w23 := s.far 1 6 rfl rfl
  have w24 := s.far (-6) (-28) rfl rfl
  have w25 := s.far (-6) (-22) rfl rfl
  have w26 := s.far 2 (-10) rfl rfl
  have w27 := s.far (-8) (-34) rfl rfl
  have w28 := s.far 4 20 rfl rfl
  have w29 := s.far (-4) (-16) rfl rfl
  have w30 := s.far (-2) 8 rfl rfl
  have w31 := s.far (-11) (-46) rfl rfl
  have w32 := s.far (-1) (-6) rfl rfl
  have w33 := s.far (-4) (-14) rfl rfl
  have w34 := s.far (-6) (-30) rfl rfl
  have w35 := s.far (-4) (-20) rfl rfl
  have w36 := s.far (-14) (-49) rfl rfl
  have w37 := s.far (-2) (-8) rfl rfl
  have w38 := Nat.lt_trans w28 h0
  have w39 := Nat.lt_trans w0 h0
  have w40 := Nat.lt_trans h0 w7
  have w41 := Nat.lt_trans h0 w1
  have w42 := Nat.lt_trans h0 w2
  have w43 := Nat.lt_trans h0 w3
  have w44 := Nat.lt_trans h0 w4
  have w45 := Nat.lt_trans h0 w5
  have w46 := Nat.lt_trans h0 w6
  have w47 := s.flip 14 9 rfl (fun z => p424284 s w38 z)
  have w48 := s.flip 13 9 rfl (fun z => p424302 s w39 z)
  have w49 := s.flip 52 36 rfl (fun z => p424355 s w42 z)
  have w50 := s.flip 54 37 rfl (fun z => p424345 s w43 z)
  have w51 := s.flip 56 38 rfl (fun z => p424333 s w44 z)
  have w52 := s.flip 58 39 rfl (fun z => p424317 s w45 z)
  have w53 := s.flip 60 40 rfl (fun z => s.noAP 0 20 40 60 rfl rfl rfl (s.start 20 rfl) w46 z)
  have w54 := Nat.lt_trans w47 w7
  have w55 := Nat.lt_trans w48 w8
  have w56 := Nat.lt_trans w9 w49
  have w57 := Nat.lt_trans w10 w50
  have w58 := Nat.lt_trans w11 w51
  have w59 := Nat.lt_trans w12 w52
  have w60 := Nat.lt_trans w13 w53
  have w61 := s.flip 50 32 rfl (fun z => p424256 s w54 z)
  have w62 := Nat.lt_trans w14 w61
  have w63 := s.flip 7 16 rfl (fun z => p424479 s z h0)
  have w64 := s.flip 25 16 rfl (fun z => p424270 s w63 z)
  have w65 := Nat.lt_trans w64 w59
  have w66 := Nat.lt_trans w64 w58
  have w67 := Nat.lt_trans w64 w60
  have w68 := s.flip 25 11 rfl (fun z => p424261 s z w65)
  have w69 := s.flip 25 12 rfl (fun z => p424292 s z w66)
  have w70 := s.flip 7 20 rfl (fun z => p424419 s z w67)
  have w71 := Nat.lt_trans w17 w68
  have w72 := Nat.lt_trans w68 w56
  have w73 := Nat.lt_trans w68 w57
  have w74 := Nat.lt_trans w16 w69
  have w75 := s.flip 7 (-6) rfl (fun z => s.noAP (-6) 7 20 33 rfl rfl rfl z w70 w41)
  have w76 := s.flip 25 14 rfl (fun z => p424339 s z w72)
  have w77 := s.flip 25 13 rfl (fun z => p424310 s z w73)
  have w78 := s.flip 18 12 rfl (fun z => s.noAP 0 6 12 18 rfl rfl rfl (s.start 6 rfl) w74 z)
  have w79 := Nat.lt_trans w15 w75
  have w80 := Nat.lt_trans w22 w75
  have w81 := Nat.lt_trans w16 w76
  have w82 := Nat.lt_trans w17 w76
  have w83 := Nat.lt_trans w17 w77
  have w84 := Nat.lt_trans w78 w62
  have w85 := Nat.lt_trans w81 w47
  have w86 := s.flip 21 14 rfl (fun z => s.noAP 0 7 14 21 rfl rfl rfl (s.start 7 rfl) w82 z)
  have w87 := s.flip 19 13 rfl (fun z => p424304 s w83 z)
  have w88 := s.flip 4 (-10) rfl (fun z => s.noAP (-10) 4 18 32 rfl rfl rfl z w18 w84)
  have w89 := s.flip 6 3 rfl (fun z => s.noAP 0 3 6 9 rfl rfl rfl (s.start 3 rfl) z w85)
  have w90 := Nat.lt_trans w86 w54
  have w91 := Nat.lt_trans w87 w55
  have w92 := Nat.lt_trans w19 w89
  have w93 := s.flip 21 10 rfl (fun z => p424290 s z w90)
  have w94 := s.flip 4 (-11) rfl (fun z => s.noAP (-11) 4 19 34 rfl rfl rfl z w20 w91)
  have w95 := s.flip 7 3 rfl (fun z => s.noAP (-1) 3 7 11 rfl rfl rfl w92 z w71)
  have w96 := Nat.lt_trans w21 w93
  have w97 := Nat.lt_trans w22 w95
  have w98 := s.flip 2 1 rfl (fun z => s.noAP 0 1 2 3 rfl rfl rfl (s.start 1 rfl) z w97)
  have w99 := s.flip 2 (-4) rfl (fun z => p424254 s w98 z)
  have w100 := Nat.lt_trans w98 w23
  have w101 := s.flip 2 (-2) rfl (fun z => s.noAP (-2) 2 6 10 rfl rfl rfl z w100 w96)
  have w102 := s.flip (-10) (-6) rfl (fun z => s.noAP 2 (-2) (-6) (-10) rfl rfl rfl w101 w79 z)
  have w103 := Nat.lt_trans w102 w24
  have w104 := Nat.lt_trans w102 w25
  have w105 := s.flip (-34) (-22) rfl (fun z => s.noAP 2 (-10) (-22) (-34) rfl rfl rfl w26 w104 z)
  have w106 := Nat.lt_trans w27 w105
  have w107 := s.flip 8 18 rfl (fun z => p424480 s z h0)
  have w108 := Nat.lt_trans w107 w78
  have w109 := s.flip 8 4 rfl (fun z => s.noAP 0 4 8 12 rfl rfl rfl (s.start 4 rfl) z w108)
  have w110 := Nat.lt_trans w109 w28
  have w111 := Nat.lt_trans w109 w94
  have w112 := Nat.lt_trans w109 w88
  have w113 := s.flip 8 (-4) rfl (fun z => s.noAP (-4) 8 20 32 rfl rfl rfl z w110 w40)
  have w114 := s.flip (-46) (-28) rfl (fun z => s.noAP 8 (-10) (-28) (-46) rfl rfl rfl w112 w103 z)
  have w115 := s.flip (-28) (-16) rfl (fun z => s.noAP 8 (-4) (-16) (-28) rfl rfl rfl w113 w29 z)
  have w116 := Nat.lt_trans w30 w113
  have w117 := Nat.lt_trans w31 w114
  have w118 := Nat.lt_trans w117 w115
  have w119 := Nat.lt_trans w103 w115
  have w120 := s.flip (-6) (-4) rfl (fun z => s.noAP 0 (-2) (-4) (-6) rfl rfl rfl (s.start (-2) rfl) w116 z)
  have w121 := s.flip (-11) (-6) rfl (fun z => s.noAP (-1) (-6) (-11) (-16) rfl rfl rfl w32 z w118)
  have w122 := s.flip (-10) (-4) rfl (fun z => s.noAP 2 (-4) (-10) (-16) rfl rfl rfl w99 z w119)
  have w123 := Nat.lt_trans w120 w33
  have w124 := Nat.lt_trans w121 w34
  have w125 := Nat.lt_trans w122 w35
  have w126 := s.flip (-22) (-14) rfl (fun z => s.noAP 2 (-6) (-14) (-22) rfl rfl rfl w80 w123 z)
  have w127 := s.flip (-49) (-30) rfl (fun z => s.noAP 8 (-11) (-30) (-49) rfl rfl rfl w111 w124 z)
  have w128 := s.flip (-30) (-20) rfl (fun z => s.noAP 0 (-10) (-20) (-30) rfl rfl rfl (s.start (-10) rfl) w125 z)
  have w129 := Nat.lt_trans w106 w126
  have w130 := Nat.lt_trans w36 w127
  have w131 := s.flip (-20) (-14) rfl (fun z => s.noAP (-2) (-8) (-14) (-20) rfl rfl rfl w37 w129 z)
  exact cycle w128 w131 w130

private theorem p424482 {t : Int → Nat} (s : Inputs t) : t 20 < t 31 → False := by
  intro h0
  have w0 := s.flip 9 20 rfl (fun z => p424481 s z)
  exact p424272 s w0 h0

private theorem p424486 {t : Int → Nat} (s : Inputs t) : t 20 < t 6 → False := by
  intro h0
  have w0 := s.flip 31 20 rfl (fun z => p424482 s z)
  have w1 := s.far 6 31 rfl rfl
  exact cycle h0 w1 w0

private theorem p424487 {t : Int → Nat} (s : Inputs t) : t 20 < t 7 → False := by
  intro h0
  have w0 := s.flip 31 20 rfl (fun z => p424482 s z)
  have w1 := s.far 7 31 rfl rfl
  exact cycle h0 w1 w0

private theorem p424488 {t : Int → Nat} (s : Inputs t) : t 20 < t 8 → False := by
  intro h0
  have w0 := s.flip 31 20 rfl (fun z => p424482 s z)
  have w1 := s.far 8 31 rfl rfl
  exact cycle h0 w1 w0

private theorem p424489 {t : Int → Nat} (s : Inputs t) : t (-12) < t 9 → t 20 < t 14 → False := by
  intro h0 h1
  have w0 := s.far 14 51 rfl rfl
  have w1 := s.flip 9 20 rfl (fun z => p424481 s z)
  have w2 := s.far 4 30 rfl rfl
  have w3 := s.far 4 20 rfl rfl
  have w4 := s.far 10 36 rfl rfl
  have w5 := Nat.lt_trans w1 h1
  have w6 := s.flip 9 4 rfl (fun z => p424284 s z w5)
  have w7 := Nat.lt_trans w6 w2
  have w8 := Nat.lt_trans h1 w0
  have w9 := s.flip 51 30 rfl (fun z => s.noAP (-12) 9 30 51 rfl rfl rfl h0 w7 z)
  have w10 := Nat.lt_trans h0 w6
  have w11 := Nat.lt_trans w8 w9
  have w12 := s.flip 36 20 rfl (fun z => s.noAP (-12) 4 20 36 rfl rfl rfl w10 w3 z)
  have w13 := s.flip 20 10 rfl (fun z => s.noAP 0 10 20 30 rfl rfl rfl (s.start 10 rfl) z w11)
  exact cycle w13 w4 w12

private theorem p424492 {t : Int → Nat} (s : Inputs t) : t (-22) < t (-11) → t 11 < t 29 → t 20 < t 14 → t (-7) < t (-4) → False := by
  intro h0 h1 h2 h3
  have w0 := s.far (-4) (-16) rfl rfl
  have w1 := s.far 2 (-7) rfl rfl
  have w2 := s.far (-16) (-64) rfl rfl
  have w3 := s.far (-4) (-15) rfl rfl
  have w4 := s.far 1 (-7) rfl rfl
  have w5 := s.far (-15) (-60) rfl rfl
  have w6 := s.far 14 49 rfl rfl
  have w7 := s.flip 31 20 rfl (fun z => p424482 s z)
  have w8 := s.flip 9 20 rfl (fun z => p424481 s z)
  have w9 := s.far 4 19 rfl rfl
  have w10 := s.far (-11) (-43) rfl rfl
  have w11 := s.far (-11) (-41) rfl rfl
  have w12 := s.far (-1) (-22) rfl rfl
  have w13 := s.far (-3) (-22) rfl rfl
  have w14 := s.far (-7) (-25) rfl rfl
  have w15 := s.far (-5) (-23) rfl rfl
  have w16 := s.far 13 47 rfl rfl
  have w17 := s.far 7 31 rfl rfl
  have w18 := Nat.lt_trans w8 h2
  have w19 := s.flip 9 4 rfl (fun z => p424284 s z w18)
  have w20 := Nat.lt_trans w19 w9
  have w21 := s.flip 29 19 rfl (fun z => p424289 s w20 z)
  have w22 := Nat.lt_trans h2 w6
  have w23 := Nat.lt_trans w7 w22
  have w24 := Nat.lt_trans h3 w3
  have w25 := s.flip (-23) (-15) rfl (fun z => s.noAP 1 (-7) (-15) (-23) rfl rfl rfl w4 w24 z)
  have w26 := Nat.lt_trans w25 w5
  have w27 := Nat.lt_trans h3 w0
  have w28 := s.flip (-25) (-16) rfl (fun z => s.noAP 2 (-7) (-16) (-25) rfl rfl rfl w1 w27 z)
  have w29 := Nat.lt_trans w28 w2
  have w30 := Nat.lt_trans h0 w10
  have w31 := Nat.lt_trans h0 w11
  have w32 := s.flip (-64) (-43) rfl (fun z => s.noAP (-1) (-22) (-43) (-64) rfl rfl rfl w12 w30 z)
  have w33 := s.flip (-60) (-41) rfl (fun z => s.noAP (-3) (-22) (-41) (-60) rfl rfl rfl w13 w31 z)
  have w34 := Nat.lt_trans w29 w32
  have w35 := Nat.lt_trans w26 w33
  have w36 := s.flip (-7) 11 rfl (fun z => s.noAP 11 (-7) (-25) (-43) rfl rfl rfl z w14 w34)
  have w37 := s.flip (-5) 13 rfl (fun z => s.noAP 13 (-5) (-23) (-41) rfl rfl rfl z w15 w35)
  have w38 := s.flip 47 29 rfl (fun z => s.noAP (-7) 11 29 47 rfl rfl rfl w36 h1 z)
  have w39 := s.flip 31 13 rfl (fun z => s.noAP (-5) 13 31 49 rfl rfl rfl w37 z w23)
  have w40 := Nat.lt_trans w16 w38
  have w41 := Nat.lt_trans w17 w39
  have w42 := Nat.lt_trans w40 w21
  exact p424304 s w41 w42

private theorem p424493 {t : Int → Nat} (s : Inputs t) : t 11 < t 29 → t 20 < t 14 → t 2 < t (-1) → t (-2) < t 5 → False := by
  intro h0 h1 h2 h3
  have w0 := s.far (-14) (-54) rfl rfl
  have w1 := s.far (-1) (-4) rfl rfl
  have w2 := s.far (-4) (-14) rfl rfl
  have w3 := s.far (-6) (-21) rfl rfl
  have w4 := s.far (-14) (-49) rfl rfl
  have w5 := s.far 14 50 rfl rfl
  have w6 := s.flip 31 20 rfl (fun z => p424482 s z)
  have w7 := s.flip 9 20 rfl (fun z => p424481 s z)
  have w8 := s.far 4 19 rfl rfl
  have w9 := s.far (-1) (-17) rfl rfl
  have w10 := s.far (-7) (-33) rfl rfl
  have w11 := s.far (-9) (-33) rfl rfl
  have w12 := s.far (-8) (-33) rfl rfl
  have w13 := s.far (-2) (-7) rfl rfl
  have w14 := s.far (-1) (-9) rfl rfl
  have w15 := s.far 1 (-8) rfl rfl
  have w16 := s.far (-12) (-45) rfl rfl
  have w17 := s.far (-12) (-43) rfl rfl
  have w18 := s.far (-7) (-26) rfl rfl
  have w19 := s.far (-7) (-25) rfl rfl
  have w20 := s.far 5 31 rfl rfl
  have w21 := s.far 12 47 rfl rfl
  have w22 := s.flip 9 (-12) rfl (fun z => p424489 s z h1)
  have w23 := Nat.lt_trans w7 h1
  have w24 := s.flip 9 4 rfl (fun z => p424284 s z w23)
  have w25 := Nat.lt_trans w24 w8
  have w26 := s.flip 29 19 rfl (fun z => p424289 s w25 z)
  have w27 := Nat.lt_trans h1 w5
  have w28 := Nat.lt_trans w6 w27
  have w29 := s.flip 2 (-6) rfl (fun z => p424238 s h2 z)
  have w30 := s.flip (-7) (-4) rfl (fun z => s.noAP 2 (-1) (-4) (-7) rfl rfl rfl h2 w1 z)
  have w31 := Nat.lt_trans w30 w2
  have w32 := s.flip (-21) (-14) rfl (fun z => s.noAP 0 (-7) (-14) (-21) rfl rfl rfl (s.start (-7) rfl) w31 z)
  have w33 := Nat.lt_trans w3 w32
  have w34 := s.flip (-22) (-14) rfl (fun z => s.noAP 2 (-6) (-14) (-22) rfl rfl rfl w29 w33 z)
  have w35 := Nat.lt_trans w34 w4
  have w36 := Nat.lt_trans w34 w0
  have w37 := s.flip (-11) (-22) rfl (fun z => p424492 s z h0 h1 w30)
  have w38 := s.flip (-33) (-22) rfl (fun z => s.noAP 0 (-11) (-22) (-33) rfl rfl rfl (s.start (-11) rfl) w37 z)
  have w39 := Nat.lt_trans w38 w36
  have w40 := Nat.lt_trans w38 w35
  have w41 := s.flip (-33) (-12) rfl (fun z => s.noAP 9 (-12) (-33) (-54) rfl rfl rfl w22 z w39)
  have w42 := s.flip (-33) (-17) rfl (fun z => s.noAP (-1) (-17) (-33) (-49) rfl rfl rfl w9 z w40)
  have w43 := Nat.lt_trans w10 w41
  have w44 := Nat.lt_trans w11 w42
  have w45 := Nat.lt_trans w12 w42
  have w46 := s.flip (-17) (-12) rfl (fun z => s.noAP (-2) (-7) (-12) (-17) rfl rfl rfl w13 w43 z)
  have w47 := s.flip (-25) (-17) rfl (fun z => s.noAP (-1) (-9) (-17) (-25) rfl rfl rfl w14 w44 z)
  have w48 := s.flip (-26) (-17) rfl (fun z => s.noAP 1 (-8) (-17) (-26) rfl rfl rfl w15 w45 z)
  have w49 := Nat.lt_trans w46 w16
  have w50 := Nat.lt_trans w46 w17
  have w51 := Nat.lt_trans w48 w49
  have w52 := Nat.lt_trans w47 w50
  have w53 := s.flip (-7) 12 rfl (fun z => s.noAP 12 (-7) (-26) (-45) rfl rfl rfl z w18 w51)
  have w54 := s.flip (-7) 11 rfl (fun z => s.noAP 11 (-7) (-25) (-43) rfl rfl rfl z w19 w52)
  have w55 := s.flip 31 12 rfl (fun z => s.noAP (-7) 12 31 50 rfl rfl rfl w53 z w28)
  have w56 := s.flip 47 29 rfl (fun z => s.noAP (-7) 11 29 47 rfl rfl rfl w54 h0 z)
  have w57 := Nat.lt_trans w20 w55
  have w58 := Nat.lt_trans w21 w56
  have w59 := s.flip 19 12 rfl (fun z => s.noAP (-2) 5 12 19 rfl rfl rfl h3 w57 z)
  exact cycle w59 w58 w26

private theorem p424497 {t : Int → Nat} (s : Inputs t) : t (-6) < t (-4) → t 1 < t (-3) → t (-4) < t (-11) → t 40 < t 63 → t 3 < t (-5) → t 1 < t (-2) → t 34 < t 23 → t 38 < t 26 → t 4 < t (-6) → t 14 < t 34 → False := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have w0 := s.far (-4) (-16) rfl rfl
  have w1 := s.far (-4) 14 rfl rfl
  have w2 := s.far (-4) 17 rfl rfl
  have w3 := s.far (-1) (-6) rfl rfl
  have w4 := s.far (-7) (-26) rfl rfl
  have w5 := s.far 15 54 rfl rfl
  have w6 := s.far 8 40 rfl rfl
  have w7 := s.far (-11) (-45) rfl rfl
  have w8 := s.far 2 (-7) rfl rfl
  have w9 := s.far 17 61 rfl rfl
  have w10 := s.far (-5) (-25) rfl rfl
  have w11 := s.far (-3) (-12) rfl rfl
  have w12 := s.far 7 38 rfl rfl
  have w13 := s.far (-2) (-7) rfl rfl
  have w14 := Nat.lt_trans h0 w0
  have w15 := Nat.lt_trans h0 w1
  have w16 := Nat.lt_trans h0 w2
  have w17 := Nat.lt_trans h0 h2
  have w18 := s.flip (-26) (-16) rfl (fun z => s.noAP 4 (-6) (-16) (-26) rfl rfl rfl h8 w14 z)
  have w19 := s.flip 54 34 rfl (fun z => s.noAP (-6) 14 34 54 rfl rfl rfl w15 h9 z)
  have w20 := s.flip 40 17 rfl (fun z => s.noAP (-6) 17 40 63 rfl rfl rfl w16 z h3)
  have w21 := s.flip (-16) (-11) rfl (fun z => s.noAP (-1) (-6) (-11) (-16) rfl rfl rfl w3 w17 z)
  have w22 := Nat.lt_trans w4 w18
  have w23 := Nat.lt_trans w5 w19
  have w24 := Nat.lt_trans w6 w20
  have w25 := Nat.lt_trans w21 w7
  have w26 := Nat.lt_trans w22 w21
  have w27 := s.flip (-25) (-16) rfl (fun z => s.noAP 2 (-7) (-16) (-25) rfl rfl rfl w8 w22 z)
  have w28 := Nat.lt_trans w23 h6
  have w29 := s.flip 26 17 rfl (fun z => p424288 s w24 z)
  have w30 := Nat.lt_trans w27 w25
  have w31 := s.flip (-7) (-3) rfl (fun z => s.noAP 1 (-3) (-7) (-11) rfl rfl rfl h1 z w26)
  have w32 := s.flip 15 7 rfl (fun z => p424287 s z w28)
  have w33 := Nat.lt_trans w29 w9
  have w34 := s.flip (-5) 15 rfl (fun z => s.noAP 15 (-5) (-25) (-45) rfl rfl rfl z w10 w30)
  have w35 := Nat.lt_trans w31 w11
  have w36 := Nat.lt_trans w32 w12
  have w37 := Nat.lt_trans h7 w33
  have w38 := s.flip (-2) 3 rfl (fun z => s.noAP 3 (-2) (-7) (-12) rfl rfl rfl z w13 w35)
  have w39 := s.flip 15 (-8) rfl (fun z => s.noAP (-8) 15 38 61 rfl rfl rfl z w36 w37)
  have w40 := Nat.lt_trans w38 h4
  have w41 := Nat.lt_trans w34 w39
  exact s.noAP 1 (-2) (-5) (-8) rfl rfl rfl h5 w40 w41

private theorem p424498 {t : Int → Nat} (s : Inputs t) : t 14 < t 8 → t 8 < t 5 → False := by
  intro h0 h1
  have w0 := s.far 5 19 rfl rfl
  have w1 := s.far 5 21 rfl rfl
  have w2 := s.far 5 22 rfl rfl
  have w3 := s.far 5 23 rfl rfl
  have w4 := s.far 5 24 rfl rfl
  have w5 := s.far 5 26 rfl rfl
  have w6 := s.far 5 27 rfl rfl
  have w7 := s.far 5 18 rfl rfl
  have w8 := s.far (-3) 14 rfl rfl
  have w9 := s.far 8 28 rfl rfl
  have w10 := s.far 8 30 rfl rfl
  have w11 := s.far 8 34 rfl rfl
  have w12 := s.far 8 39 rfl rfl
  have w13 := s.flip 8 20 rfl (fun z => p424488 s z)
  have w14 := s.far 9 42 rfl rfl
  have w15 := s.far 10 42 rfl rfl
  have w16 := s.far 11 42 rfl rfl
  have w17 := s.far 11 46 rfl rfl
  have w18 := s.far 13 46 rfl rfl
  have w19 := s.far (-2) 12 rfl rfl
  have w20 := s.far 3 11 rfl rfl
  have w21 := s.far 18 63 rfl rfl
  have w22 := s.far 18 64 rfl rfl
  have w23 := s.far 7 26 rfl rfl
  have w24 := s.far 4 14 rfl rfl
  have w25 := s.far 2 11 rfl rfl
  have w26 := s.far 2 12 rfl rfl
  have w27 := s.far (-4) 14 rfl rfl
  have w28 := s.far 1 4 rfl rfl
  have w29 := s.far (-2) (-12) rfl rfl
  have w30 := s.far (-2) (-8) rfl rfl
  have w31 := s.far (-1) (-4) rfl rfl
  have w32 := s.far (-5) (-20) rfl rfl
  have w33 := s.far (-8) (-41) rfl rfl
  have w34 := s.far (-2) (-7) rfl rfl
  have w35 := s.far 1 (-20) rfl rfl
  have w36 := s.far (-2) (-13) rfl rfl
  have w37 := s.far (-2) (-9) rfl rfl
  have w38 := s.far (-7) (-26) rfl rfl
  have w39 := s.far (-16) (-62) rfl rfl
  have w40 := s.far (-1) (-5) rfl rfl
  have w41 := s.far (-6) (-21) rfl rfl
  have w42 := s.far (-3) (-16) rfl rfl
  have w43 := Nat.lt_trans h1 w7
  have w44 := s.flip 28 18 rfl (fun z => p424271 s w43 z)
  have w45 := Nat.lt_trans h1 w6
  have w46 := Nat.lt_trans h1 w5
  have w47 := Nat.lt_trans h1 w4
  have w48 := Nat.lt_trans h1 w3
  have w49 := Nat.lt_trans h1 w2
  have w50 := Nat.lt_trans h1 w1
  have w51 := Nat.lt_trans h1 w0
  have w52 := Nat.lt_trans w8 h0
  have w53 := Nat.lt_trans w24 h0
  have w54 := Nat.lt_trans h0 w9
  have w55 := Nat.lt_trans h0 w10
  have w56 := Nat.lt_trans h0 w11
  have w57 := Nat.lt_trans h0 w12
  have w58 := Nat.lt_trans h0 w47
  have w59 := Nat.lt_trans h0 w50
  have w60 := Nat.lt_trans h0 w49
  have w61 := Nat.lt_trans h0 w46
  have w62 := Nat.lt_trans h0 w45
  have w63 := s.flip 30 19 rfl (fun z => s.noAP (-3) 8 19 30 rfl rfl rfl w52 w51 z)
  have w64 := s.flip 12 8 rfl (fun z => s.noAP 0 4 8 12 rfl rfl rfl (s.start 4 rfl) w53 z)
  have w65 := s.flip 42 28 rfl (fun z => s.noAP 0 14 28 42 rfl rfl rfl (s.start 14 rfl) w54 z)
  have w66 := s.flip 46 30 rfl (fun z => p424277 s w55 z)
  have w67 := s.flip 4 (-6) rfl (fun z => s.noAP (-6) 4 14 24 rfl rfl rfl z w24 w58)
  have w68 := s.flip 14 7 rfl (fun z => s.noAP 0 7 14 21 rfl rfl rfl (s.start 7 rfl) z w59)
  have w69 := s.flip 38 26 rfl (fun z => p424327 s w61 z)
  have w70 := s.flip 40 27 rfl (fun z => p424311 s w62 z)
  have w71 := Nat.lt_trans w64 w43
  have w72 := Nat.lt_trans w64 w48
  have w73 := Nat.lt_trans w64 w13
  have w74 := Nat.lt_trans w14 w65
  have w75 := Nat.lt_trans w15 w65
  have w76 := Nat.lt_trans w16 w65
  have w77 := Nat.lt_trans w17 w66
  have w78 := Nat.lt_trans w18 w66
  have w79 := Nat.lt_trans w24 w68
  have w80 := s.flip 12 6 rfl (fun z => s.noAP 0 6 12 18 rfl rfl rfl (s.start 6 rfl) z w71)
  have w81 := s.flip 34 23 rfl (fun z => p424309 s w72 z)
  have w82 := Nat.lt_trans w74 w44
  have w83 := Nat.lt_trans w75 w44
  have w84 := Nat.lt_trans w76 w44
  have w85 := Nat.lt_trans w77 w63
  have w86 := Nat.lt_trans w78 w63
  have w87 := s.flip 1 (-2) rfl (fun z => s.noAP (-2) 1 4 7 rfl rfl rfl z w28 w79)
  have w88 := Nat.lt_trans w19 w80
  have w89 := s.flip 27 18 rfl (fun z => s.noAP 0 9 18 27 rfl rfl rfl (s.start 9 rfl) w82 z)
  have w90 := s.flip 26 18 rfl (fun z => p424323 s w83 z)
  have w91 := s.flip 3 (-5) rfl (fun z => s.noAP (-5) 3 11 19 rfl rfl rfl z w20 w85)
  have w92 := s.flip 13 7 rfl (fun z => p424304 s z w86)
  have w93 := s.flip 14 6 rfl (fun z => s.noAP (-2) 6 14 22 rfl rfl rfl w88 z w60)
  have w94 := Nat.lt_trans w89 w21
  have w95 := Nat.lt_trans w90 w22
  have w96 := Nat.lt_trans w92 w23
  have w97 := Nat.lt_trans w24 w93
  have w98 := Nat.lt_trans w70 w94
  have w99 := s.flip 39 26 rfl (fun z => s.noAP 0 13 26 39 rfl rfl rfl (s.start 13 rfl) w96 z)
  have w100 := s.flip 4 2 rfl (fun z => s.noAP 0 2 4 6 rfl rfl rfl (s.start 2 rfl) z w97)
  have w101 := Nat.lt_trans w99 w95
  have w102 := s.flip 4 (-11) rfl (fun z => p424170 s w100 z)
  have w103 := Nat.lt_trans w100 w25
  have w104 := Nat.lt_trans w100 w26
  have w105 := s.flip 14 (-11) rfl (fun z => s.noAP (-11) 14 39 64 rfl rfl rfl z w57 w101)
  have w106 := s.flip 4 (-3) rfl (fun z => s.noAP (-3) 4 11 18 rfl rfl rfl z w103 w84)
  have w107 := s.flip 4 (-4) rfl (fun z => s.noAP (-4) 4 12 20 rfl rfl rfl z w104 w73)
  have w108 := Nat.lt_trans w27 w105
  have w109 := Nat.lt_trans w28 w106
  have w110 := s.flip (-4) (-6) rfl (fun z => p424497 s z w109 w108 w98 w91 w87 w81 w69 w67 w56)
  have w111 := s.flip (-4) (-2) rfl (fun z => s.noAP 0 (-2) (-4) (-6) rfl rfl rfl (s.start (-2) rfl) z w110)
  have w112 := Nat.lt_trans w111 w29
  have w113 := Nat.lt_trans w111 w30
  have w114 := Nat.lt_trans w31 w111
  have w115 := s.flip (-20) (-12) rfl (fun z => s.noAP 4 (-4) (-12) (-20) rfl rfl rfl w107 w112 z)
  have w116 := s.flip (-12) (-8) rfl (fun z => s.noAP 0 (-4) (-8) (-12) rfl rfl rfl (s.start (-4) rfl) w113 z)
  have w117 := s.flip (-3) (-2) rfl (fun z => s.noAP 0 (-1) (-2) (-3) rfl rfl rfl (s.start (-1) rfl) w114 z)
  have w118 := Nat.lt_trans w32 w115
  have w119 := Nat.lt_trans w116 w33
  have w120 := Nat.lt_trans w118 w116
  have w121 := Nat.lt_trans w117 w34
  have w122 := Nat.lt_trans w115 w119
  have w123 := s.flip (-5) (-2) rfl (fun z => s.noAP 1 (-2) (-5) (-8) rfl rfl rfl w87 z w120)
  have w124 := s.flip (-11) (-7) rfl (fun z => s.noAP 1 (-3) (-7) (-11) rfl rfl rfl w109 w121 z)
  have w125 := s.flip (-62) (-41) rfl (fun z => s.noAP 1 (-20) (-41) (-62) rfl rfl rfl w35 w122 z)
  have w126 := Nat.lt_trans w123 w36
  have w127 := Nat.lt_trans w123 w37
  have w128 := Nat.lt_trans w124 w38
  have w129 := Nat.lt_trans w39 w125
  have w130 := s.flip (-21) (-13) rfl (fun z => s.noAP 3 (-5) (-13) (-21) rfl rfl rfl w91 w126 z)
  have w131 := s.flip (-13) (-9) rfl (fun z => s.noAP (-1) (-5) (-9) (-13) rfl rfl rfl w40 w127 z)
  have w132 := s.flip (-41) (-26) rfl (fun z => s.noAP 4 (-11) (-26) (-41) rfl rfl rfl w102 w128 z)
  have w133 := Nat.lt_trans w41 w130
  have w134 := Nat.lt_trans w133 w131
  have w135 := Nat.lt_trans w129 w132
  have w136 := s.flip (-6) (-3) rfl (fun z => s.noAP 0 (-3) (-6) (-9) rfl rfl rfl (s.start (-3) rfl) z w134)
  have w137 := s.flip (-16) (-6) rfl (fun z => s.noAP 4 (-6) (-16) (-26) rfl rfl rfl w67 z w135)
  exact cycle w137 w136 w42

private theorem p424499 {t : Int → Nat} (s : Inputs t) : t (-4) < t (-2) → t 8 < t 5 → False := by
  intro h0 h1
  have w0 := s.far 2 8 rfl rfl
  have w1 := s.far 14 56 rfl rfl
  have w2 := s.far 14 49 rfl rfl
  have w3 := s.flip 31 20 rfl (fun z => p424482 s z)
  have w4 := s.far 4 22 rfl rfl
  have w5 := s.far 4 19 rfl rfl
  have w6 := s.flip 9 20 rfl (fun z => p424481 s z)
  have w7 := s.far 4 17 rfl rfl
  have w8 := s.far 17 61 rfl rfl
  have w9 := s.far (-2) (-10) rfl rfl
  have w10 := s.far (-2) (-7) rfl rfl
  have w11 := s.far 1 (-4) rfl rfl
  have w12 := s.far (-2) 8 rfl rfl
  have w13 := s.far (-2) 9 rfl rfl
  have w14 := s.far (-1) (-4) rfl rfl
  have w15 := s.flip 8 20 rfl (fun z => p424488 s z)
  have w16 := s.far (-10) (-40) rfl rfl
  have w17 := s.far 10 35 rfl rfl
  have w18 := s.far (-7) (-28) rfl rfl
  have w19 := s.far (-4) (-16) rfl rfl
  have w20 := s.far 8 32 rfl rfl
  have w21 := s.far (-18) (-64) rfl rfl
  have w22 := s.far 2 (-8) rfl rfl
  have w23 := s.far (-5) (-18) rfl rfl
  have w24 := s.far 5 25 rfl rfl
  have w25 := s.far (-2) 10 rfl rfl
  have w26 := s.far (-2) 11 rfl rfl
  have w27 := s.far (-2) 12 rfl rfl
  have w28 := s.far (-2) 13 rfl rfl
  have w29 := s.far 7 31 rfl rfl
  have w30 := s.far 11 40 rfl rfl
  have w31 := s.far 13 46 rfl rfl
  have w32 := s.far 5 27 rfl rfl
  have w33 := s.far 12 43 rfl rfl
  have w34 := s.far 5 29 rfl rfl
  have w35 := s.flip 8 14 rfl (fun z => p424498 s z h1)
  have w36 := s.flip 20 14 rfl (fun z => p424321 s w35 z)
  have w37 := Nat.lt_trans w6 w36
  have w38 := s.flip 9 4 rfl (fun z => p424284 s z w37)
  have w39 := Nat.lt_trans w38 w7
  have w40 := s.flip 25 17 rfl (fun z => p424306 s w39 z)
  have w41 := Nat.lt_trans w40 w8
  have w42 := Nat.lt_trans w38 w5
  have w43 := s.flip 29 19 rfl (fun z => p424289 s w42 z)
  have w44 := Nat.lt_trans w38 w4
  have w45 := Nat.lt_trans w36 w2
  have w46 := Nat.lt_trans w3 w45
  have w47 := Nat.lt_trans w36 w1
  have w48 := s.flip 2 (-4) rfl (fun z => s.noAP (-4) 2 8 14 rfl rfl rfl z w0 w35)
  have w49 := Nat.lt_trans w12 h1
  have w50 := Nat.lt_trans h0 w9
  have w51 := Nat.lt_trans h0 w10
  have w52 := Nat.lt_trans w11 h0
  have w53 := Nat.lt_trans h0 w12
  have w54 := Nat.lt_trans h0 w13
  have w55 := s.flip (-16) (-10) rfl (fun z => s.noAP 2 (-4) (-10) (-16) rfl rfl rfl w48 w50 z)
  have w56 := s.flip (-10) (-7) rfl (fun z => s.noAP (-1) (-4) (-7) (-10) rfl rfl rfl w14 w51 z)
  have w57 := s.flip 32 20 rfl (fun z => s.noAP (-4) 8 20 32 rfl rfl rfl w53 w15 z)
  have w58 := s.flip 35 22 rfl (fun z => s.noAP (-4) 9 22 35 rfl rfl rfl w54 w44 z)
  have w59 := Nat.lt_trans w55 w16
  have w60 := Nat.lt_trans w55 w56
  have w61 := Nat.lt_trans w57 w45
  have w62 := Nat.lt_trans w57 w47
  have w63 := Nat.lt_trans w17 w58
  have w64 := Nat.lt_trans w60 w18
  have w65 := s.flip 32 15 rfl (fun z => p424278 s z w61)
  have w66 := s.flip 8 (-16) rfl (fun z => s.noAP (-16) 8 32 56 rfl rfl rfl z w20 w62)
  have w67 := s.flip (-40) (-28) rfl (fun z => s.noAP (-4) (-16) (-28) (-40) rfl rfl rfl w19 w64 z)
  have w68 := Nat.lt_trans w20 w65
  have w69 := s.flip (-64) (-40) rfl (fun z => s.noAP 8 (-16) (-40) (-64) rfl rfl rfl w66 w59 z)
  have w70 := Nat.lt_trans w69 w67
  have w71 := s.flip 22 15 rfl (fun z => p424305 s w68 z)
  have w72 := Nat.lt_trans w21 w70
  have w73 := Nat.lt_trans w63 w71
  have w74 := s.flip (-18) (-8) rfl (fun z => s.noAP 2 (-8) (-18) (-28) rfl rfl rfl w22 z w72)
  have w75 := s.flip 10 5 rfl (fun z => s.noAP 0 5 10 15 rfl rfl rfl (s.start 5 rfl) z w73)
  have w76 := Nat.lt_trans w23 w74
  have w77 := Nat.lt_trans w75 w24
  have w78 := s.flip (-5) (-2) rfl (fun z => s.noAP 1 (-2) (-5) (-8) rfl rfl rfl w52 z w76)
  have w79 := Nat.lt_trans w78 w25
  have w80 := Nat.lt_trans w78 w26
  have w81 := Nat.lt_trans w78 w27
  have w82 := Nat.lt_trans w78 w28
  have w83 := s.flip 40 25 rfl (fun z => s.noAP (-5) 10 25 40 rfl rfl rfl w79 w77 z)
  have w84 := s.flip 31 13 rfl (fun z => s.noAP (-5) 13 31 49 rfl rfl rfl w82 z w46)
  have w85 := Nat.lt_trans w30 w83
  have w86 := Nat.lt_trans w83 w41
  have w87 := Nat.lt_trans w29 w84
  have w88 := Nat.lt_trans w85 w40
  have w89 := s.flip 40 19 rfl (fun z => p424282 s z w86)
  have w90 := s.flip 19 13 rfl (fun z => p424304 s w87 z)
  have w91 := s.flip 11 5 rfl (fun z => p424285 s z w88)
  have w92 := Nat.lt_trans w30 w89
  have w93 := Nat.lt_trans w90 w31
  have w94 := Nat.lt_trans w91 w32
  have w95 := s.flip 27 19 rfl (fun z => p424336 s w92 z)
  have w96 := Nat.lt_trans w43 w93
  have w97 := s.flip 43 27 rfl (fun z => s.noAP (-5) 11 27 43 rfl rfl rfl w80 w94 z)
  have w98 := s.flip 29 12 rfl (fun z => s.noAP (-5) 12 29 46 rfl rfl rfl w81 z w96)
  have w99 := Nat.lt_trans w33 w97
  have w100 := Nat.lt_trans w34 w98
  have w101 := Nat.lt_trans w99 w95
  exact s.noAP (-2) 5 12 19 rfl rfl rfl w49 w100 w101

private theorem p424500 {t : Int → Nat} (s : Inputs t) : t (-5) < t (-2) → t 11 < t 19 → t 8 < t 5 → False := by
  intro h0 h1 h2
  have w0 := s.far (-2) 8 rfl rfl
  have w1 := s.far 14 49 rfl rfl
  have w2 := s.flip 31 20 rfl (fun z => p424482 s z)
  have w3 := s.far 3 11 rfl rfl
  have w4 := s.far (-2) (-9) rfl rfl
  have w5 := s.far (-2) 7 rfl rfl
  have w6 := s.far (-2) 11 rfl rfl
  have w7 := s.far (-2) 12 rfl rfl
  have w8 := s.far (-2) 13 rfl rfl
  have w9 := s.far (-1) (-5) rfl rfl
  have w10 := s.far 6 31 rfl rfl
  have w11 := s.far 7 27 rfl rfl
  have w12 := s.flip 7 20 rfl (fun z => p424487 s z)
  have w13 := s.far 13 46 rfl rfl
  have w14 := s.far 12 43 rfl rfl
  have w15 := s.far 5 29 rfl rfl
  have w16 := s.flip 27 19 rfl (fun z => p424336 s h1 z)
  have w17 := s.flip 3 (-5) rfl (fun z => s.noAP (-5) 3 11 19 rfl rfl rfl z w3 h1)
  have w18 := s.flip 8 14 rfl (fun z => p424498 s z h2)
  have w19 := s.flip 20 14 rfl (fun z => p424321 s w18 z)
  have w20 := Nat.lt_trans w19 w1
  have w21 := Nat.lt_trans w2 w20
  have w22 := Nat.lt_trans w0 h2
  have w23 := Nat.lt_trans h0 w4
  have w24 := Nat.lt_trans h0 w5
  have w25 := Nat.lt_trans h0 w6
  have w26 := Nat.lt_trans h0 w7
  have w27 := Nat.lt_trans h0 w8
  have w28 := s.flip (-1) 3 rfl (fun z => s.noAP 3 (-1) (-5) (-9) rfl rfl rfl z w9 w23)
  have w29 := Nat.lt_trans w17 w24
  have w30 := s.flip 31 13 rfl (fun z => s.noAP (-5) 13 31 49 rfl rfl rfl w27 z w21)
  have w31 := s.flip 11 7 rfl (fun z => s.noAP (-1) 3 7 11 rfl rfl rfl w28 w29 z)
  have w32 := Nat.lt_trans w10 w30
  have w33 := Nat.lt_trans w31 w11
  have w34 := Nat.lt_trans w31 w12
  have w35 := s.flip 20 13 rfl (fun z => p424286 s w32 z)
  have w36 := s.flip 43 27 rfl (fun z => s.noAP (-5) 11 27 43 rfl rfl rfl w25 w33 z)
  have w37 := s.flip 29 20 rfl (fun z => p424324 s w34 z)
  have w38 := Nat.lt_trans w35 w13
  have w39 := Nat.lt_trans w14 w36
  have w40 := Nat.lt_trans w37 w38
  have w41 := Nat.lt_trans w39 w16
  have w42 := s.flip 29 12 rfl (fun z => s.noAP (-5) 12 29 46 rfl rfl rfl w26 z w40)
  have w43 := s.flip 12 5 rfl (fun z => s.noAP (-2) 5 12 19 rfl rfl rfl w22 z w41)
  exact cycle w43 w15 w42

private theorem p424501 {t : Int → Nat} (s : Inputs t) : t 43 < t 27 → t (-8) < t (-5) → t 8 < t 5 → False := by
  intro h0 h1 h2
  have w0 := s.far 14 50 rfl rfl
  have w1 := s.flip 6 20 rfl (fun z => p424486 s z)
  have w2 := s.flip 7 20 rfl (fun z => p424487 s z)
  have w3 := s.far 14 49 rfl rfl
  have w4 := s.far 4 16 rfl rfl
  have w5 := s.far 18 63 rfl rfl
  have w6 := s.flip 9 20 rfl (fun z => p424481 s z)
  have w7 := s.far 4 18 rfl rfl
  have w8 := s.far 18 64 rfl rfl
  have w9 := s.far (-4) (-14) rfl rfl
  have w10 := s.far (-5) (-18) rfl rfl
  have w11 := s.far 2 (-8) rfl rfl
  have w12 := s.far 10 43 rfl rfl
  have w13 := s.far 2 10 rfl rfl
  have w14 := s.far 11 43 rfl rfl
  have w15 := s.far 12 43 rfl rfl
  have w16 := s.far (-2) 12 rfl rfl
  have w17 := s.far 6 21 rfl rfl
  have w18 := s.far 6 32 rfl rfl
  have w19 := s.far (-14) (-55) rfl rfl
  have w20 := s.far 11 42 rfl rfl
  have w21 := s.far 6 30 rfl rfl
  have w22 := s.far 14 52 rfl rfl
  have w23 := s.far 8 29 rfl rfl
  have w24 := s.far (-3) 11 rfl rfl
  have w25 := s.far (-8) (-28) rfl rfl
  have w26 := s.far (-13) (-48) rfl rfl
  have w27 := s.far (-5) (-22) rfl rfl
  have w28 := s.far (-10) (-39) rfl rfl
  have w29 := s.far 2 (-10) rfl rfl
  have w30 := s.far (-8) (-34) rfl rfl
  have w31 := Nat.lt_trans h1 w10
  have w32 := s.flip (-28) (-18) rfl (fun z => s.noAP 2 (-8) (-18) (-28) rfl rfl rfl w11 w31 z)
  have w33 := s.flip (-2) (-4) rfl (fun z => p424499 s z h2)
  have w34 := s.flip (-6) (-4) rfl (fun z => s.noAP 0 (-2) (-4) (-6) rfl rfl rfl (s.start (-2) rfl) w33 z)
  have w35 := Nat.lt_trans w34 w9
  have w36 := s.flip 8 14 rfl (fun z => p424498 s z h2)
  have w37 := s.flip 20 14 rfl (fun z => p424321 s w36 z)
  have w38 := Nat.lt_trans w6 w37
  have w39 := s.flip 9 4 rfl (fun z => p424284 s z w38)
  have w40 := Nat.lt_trans w39 w7
  have w41 := s.flip 27 18 rfl (fun z => s.noAP 0 9 18 27 rfl rfl rfl (s.start 9 rfl) w40 z)
  have w42 := Nat.lt_trans w41 w8
  have w43 := Nat.lt_trans w41 w5
  have w44 := Nat.lt_trans w39 w4
  have w45 := s.flip 23 16 rfl (fun z => p424322 s w44 z)
  have w46 := Nat.lt_trans w2 w37
  have w47 := s.flip 21 14 rfl (fun z => s.noAP 0 7 14 21 rfl rfl rfl (s.start 7 rfl) w46 z)
  have w48 := Nat.lt_trans w47 w3
  have w49 := Nat.lt_trans w1 w37
  have w50 := Nat.lt_trans w37 w0
  have w51 := Nat.lt_trans w12 h0
  have w52 := Nat.lt_trans w15 h0
  have w53 := Nat.lt_trans h0 w43
  have w54 := Nat.lt_trans h0 w42
  have w55 := Nat.lt_trans w51 w41
  have w56 := s.flip 42 27 rfl (fun z => p424262 s w52 z)
  have w57 := Nat.lt_trans w52 w41
  have w58 := s.flip 43 23 rfl (fun z => p424348 s z w53)
  have w59 := s.flip 43 22 rfl (fun z => p424319 s z w54)
  have w60 := s.flip 2 (-6) rfl (fun z => s.noAP (-6) 2 10 18 rfl rfl rfl z w13 w55)
  have w61 := Nat.lt_trans w56 w42
  have w62 := s.flip 12 6 rfl (fun z => s.noAP 0 6 12 18 rfl rfl rfl (s.start 6 rfl) z w57)
  have w63 := Nat.lt_trans w14 w58
  have w64 := Nat.lt_trans w15 w59
  have w65 := s.flip (-22) (-14) rfl (fun z => s.noAP 2 (-6) (-14) (-22) rfl rfl rfl w60 w35 z)
  have w66 := s.flip 42 20 rfl (fun z => p424283 s z w61)
  have w67 := Nat.lt_trans w16 w62
  have w68 := Nat.lt_trans w62 w17
  have w69 := Nat.lt_trans w62 w18
  have w70 := Nat.lt_trans w63 w45
  have w71 := s.flip 32 22 rfl (fun z => p424325 s w64 z)
  have w72 := Nat.lt_trans w65 w19
  have w73 := Nat.lt_trans w20 w66
  have w74 := s.flip 22 14 rfl (fun z => s.noAP (-2) 6 14 22 rfl rfl rfl w67 w49 z)
  have w75 := s.flip 30 21 rfl (fun z => p424337 s w68 z)
  have w76 := s.flip 11 6 rfl (fun z => p424303 s z w70)
  have w77 := Nat.lt_trans w71 w74
  have w78 := s.flip 29 20 rfl (fun z => p424324 s w73 z)
  have w79 := Nat.lt_trans w75 w48
  have w80 := Nat.lt_trans w76 w21
  have w81 := Nat.lt_trans w77 w22
  have w82 := Nat.lt_trans w78 w50
  have w83 := s.flip 11 (-8) rfl (fun z => s.noAP (-8) 11 30 49 rfl rfl rfl z w80 w79)
  have w84 := s.flip 12 (-8) rfl (fun z => s.noAP (-8) 12 32 52 rfl rfl rfl z w69 w81)
  have w85 := s.flip 8 (-13) rfl (fun z => s.noAP (-13) 8 29 50 rfl rfl rfl z w23 w82)
  have w86 := Nat.lt_trans w24 w83
  have w87 := s.flip (-48) (-28) rfl (fun z => s.noAP 12 (-8) (-28) (-48) rfl rfl rfl w84 w25 z)
  have w88 := Nat.lt_trans w84 h1
  have w89 := Nat.lt_trans w26 w87
  have w90 := s.flip (-39) (-22) rfl (fun z => s.noAP 12 (-5) (-22) (-39) rfl rfl rfl w88 w27 z)
  have w91 := Nat.lt_trans w89 w32
  have w92 := Nat.lt_trans w28 w90
  have w93 := s.flip (-13) (-8) rfl (fun z => s.noAP (-3) (-8) (-13) (-18) rfl rfl rfl w86 z w91)
  have w94 := s.flip (-34) (-22) rfl (fun z => s.noAP 2 (-10) (-22) (-34) rfl rfl rfl w29 w92 z)
  have w95 := Nat.lt_trans w93 w30
  have w96 := Nat.lt_trans w94 w72
  exact s.noAP 8 (-13) (-34) (-55) rfl rfl rfl w85 w95 w96

private theorem p424502 {t : Int → Nat} (s : Inputs t) : t 11 < t 27 → t (-8) < t (-5) → t 8 < t 5 → False := by
  intro h0 h1 h2
  have w0 := s.far 5 18 rfl rfl
  have w1 := s.far 18 63 rfl rfl
  have w2 := s.far 2 8 rfl rfl
  have w3 := s.far 14 50 rfl rfl
  have w4 := s.far (-2) 9 rfl rfl
  have w5 := s.far 16 59 rfl rfl
  have w6 := s.flip 9 20 rfl (fun z => p424481 s z)
  have w7 := s.far 4 16 rfl rfl
  have w8 := s.far 5 23 rfl rfl
  have w9 := s.far 16 56 rfl rfl
  have w10 := s.far (-4) (-14) rfl rfl
  have w11 := s.far (-5) (-22) rfl rfl
  have w12 := s.far (-5) 23 rfl rfl
  have w13 := s.far (-5) 24 rfl rfl
  have w14 := s.far 10 35 rfl rfl
  have w15 := s.far 10 37 rfl rfl
  have w16 := s.far 13 46 rfl rfl
  have w17 := s.far 4 20 rfl rfl
  have w18 := s.far 4 28 rfl rfl
  have w19 := s.far 4 30 rfl rfl
  have w20 := s.far 2 10 rfl rfl
  have w21 := s.far (-5) (-20) rfl rfl
  have w22 := s.far (-2) (-8) rfl rfl
  have w23 := s.far (-14) (-50) rfl rfl
  have w24 := s.far (-14) (-54) rfl rfl
  have w25 := s.far 3 (-16) rfl rfl
  have w26 := s.far (-10) (-35) rfl rfl
  have w27 := s.far (-4) (-30) rfl rfl
  have w28 := s.flip 27 43 rfl (fun z => p424501 s z h1 h2)
  have w29 := Nat.lt_trans h1 w11
  have w30 := s.flip (-2) (-4) rfl (fun z => p424499 s z h2)
  have w31 := s.flip (-6) (-4) rfl (fun z => s.noAP 0 (-2) (-4) (-6) rfl rfl rfl (s.start (-2) rfl) w30 z)
  have w32 := Nat.lt_trans w31 w10
  have w33 := Nat.lt_trans h2 w8
  have w34 := s.flip 8 14 rfl (fun z => p424498 s z h2)
  have w35 := s.flip 20 14 rfl (fun z => p424321 s w34 z)
  have w36 := Nat.lt_trans w6 w35
  have w37 := s.flip 9 4 rfl (fun z => p424284 s z w36)
  have w38 := Nat.lt_trans w37 w7
  have w39 := s.flip 23 16 rfl (fun z => p424322 s w38 z)
  have w40 := Nat.lt_trans w33 w39
  have w41 := s.flip 24 16 rfl (fun z => s.noAP 0 8 16 24 rfl rfl rfl (s.start 8 rfl) w40 z)
  have w42 := Nat.lt_trans w41 w9
  have w43 := Nat.lt_trans w39 w5
  have w44 := Nat.lt_trans w4 w37
  have w45 := Nat.lt_trans w35 w3
  have w46 := s.flip 2 (-4) rfl (fun z => s.noAP (-4) 2 8 14 rfl rfl rfl z w2 w34)
  have w47 := Nat.lt_trans h2 w0
  have w48 := s.flip 28 18 rfl (fun z => p424271 s w47 z)
  have w49 := Nat.lt_trans w48 w1
  have w50 := s.flip 11 (-5) rfl (fun z => s.noAP (-5) 11 27 43 rfl rfl rfl z h0 w28)
  have w51 := s.flip 59 43 rfl (fun z => s.noAP 11 27 43 59 rfl rfl rfl h0 w28 z)
  have w52 := Nat.lt_trans w50 w12
  have w53 := Nat.lt_trans w50 w13
  have w54 := Nat.lt_trans w43 w51
  have w55 := s.flip 35 23 rfl (fun z => p424291 s w52 z)
  have w56 := s.flip 37 24 rfl (fun z => p424274 s w53 z)
  have w57 := s.flip 63 43 rfl (fun z => p424348 s w54 z)
  have w58 := Nat.lt_trans w14 w55
  have w59 := Nat.lt_trans w56 w42
  have w60 := Nat.lt_trans w49 w57
  have w61 := Nat.lt_trans w58 w39
  have w62 := s.flip 37 18 rfl (fun z => p424298 s z w59)
  have w63 := s.flip 28 13 rfl (fun z => p424276 s z w60)
  have w64 := s.flip 10 4 rfl (fun z => s.noAP (-2) 4 10 16 rfl rfl rfl w44 z w61)
  have w65 := Nat.lt_trans w15 w62
  have w66 := Nat.lt_trans w63 w16
  have w67 := Nat.lt_trans w64 w17
  have w68 := Nat.lt_trans w64 w18
  have w69 := Nat.lt_trans w64 w19
  have w70 := s.flip 2 (-6) rfl (fun z => s.noAP (-6) 2 10 18 rfl rfl rfl z w20 w65)
  have w71 := s.flip 10 (-8) rfl (fun z => s.noAP (-8) 10 28 46 rfl rfl rfl z w68 w66)
  have w72 := s.flip 30 20 rfl (fun z => s.noAP 0 10 20 30 rfl rfl rfl (s.start 10 rfl) w67 z)
  have w73 := s.flip (-22) (-14) rfl (fun z => s.noAP 2 (-6) (-14) (-22) rfl rfl rfl w70 w32 z)
  have w74 := Nat.lt_trans w71 h1
  have w75 := Nat.lt_trans w72 w45
  have w76 := Nat.lt_trans w29 w73
  have w77 := s.flip (-35) (-20) rfl (fun z => s.noAP 10 (-5) (-20) (-35) rfl rfl rfl w74 w21 z)
  have w78 := s.flip 10 (-10) rfl (fun z => s.noAP (-10) 10 30 50 rfl rfl rfl z w69 w75)
  have w79 := s.flip (-20) (-14) rfl (fun z => s.noAP (-2) (-8) (-14) (-20) rfl rfl rfl w22 w76 z)
  have w80 := Nat.lt_trans w26 w77
  have w81 := Nat.lt_trans w77 w79
  have w82 := Nat.lt_trans w79 w23
  have w83 := s.flip (-30) (-20) rfl (fun z => s.noAP 0 (-10) (-20) (-30) rfl rfl rfl (s.start (-10) rfl) w80 z)
  have w84 := Nat.lt_trans w81 w24
  have w85 := Nat.lt_trans w83 w82
  have w86 := s.flip (-35) (-16) rfl (fun z => s.noAP 3 (-16) (-35) (-54) rfl rfl rfl w25 z w84)
  have w87 := s.flip (-30) (-10) rfl (fun z => s.noAP 10 (-10) (-30) (-50) rfl rfl rfl w78 z w85)
  have w88 := Nat.lt_trans w26 w86
  have w89 := Nat.lt_trans w27 w87
  exact s.noAP 2 (-4) (-10) (-16) rfl rfl rfl w46 w89 w88

private theorem p424503 {t : Int → Nat} (s : Inputs t) : t (-8) < t (-5) → t 8 < t 5 → False := by
  intro h0 h1
  have w0 := s.far 5 22 rfl rfl
  have w1 := s.far 5 24 rfl rfl
  have w2 := s.far 2 8 rfl rfl
  have w3 := s.far 14 50 rfl rfl
  have w4 := s.far 14 49 rfl rfl
  have w5 := s.far 4 24 rfl rfl
  have w6 := s.far 4 29 rfl rfl
  have w7 := s.far 4 19 rfl rfl
  have w8 := s.far 4 16 rfl rfl
  have w9 := s.far 5 23 rfl rfl
  have w10 := s.flip 9 20 rfl (fun z => p424481 s z)
  have w11 := s.far 4 17 rfl rfl
  have w12 := s.far 5 25 rfl rfl
  have w13 := s.far (-4) (-20) rfl rfl
  have w14 := s.far (-4) (-14) rfl rfl
  have w15 := s.far (-5) (-24) rfl rfl
  have w16 := s.far (-5) (-22) rfl rfl
  have w17 := s.far 5 27 rfl rfl
  have w18 := s.far 6 27 rfl rfl
  have w19 := s.far 11 41 rfl rfl
  have w20 := s.far 11 42 rfl rfl
  have w21 := s.far 11 39 rfl rfl
  have w22 := s.far 11 40 rfl rfl
  have w23 := s.far (-5) 27 rfl rfl
  have w24 := s.far 7 27 rfl rfl
  have w25 := s.far 13 46 rfl rfl
  have w26 := s.far 13 49 rfl rfl
  have w27 := s.far (-2) 9 rfl rfl
  have w28 := s.far 2 9 rfl rfl
  have w29 := s.far (-11) (-40) rfl rfl
  have w30 := s.flip 31 20 rfl (fun z => p424482 s z)
  have w31 := s.far 5 31 rfl rfl
  have w32 := s.far (-2) (-8) rfl rfl
  have w33 := s.far (-14) (-51) rfl rfl
  have w34 := s.far 10 36 rfl rfl
  have w35 := s.far (-4) (-16) rfl rfl
  have w36 := s.far (-9) (-34) rfl rfl
  have w37 := s.far (-8) (-28) rfl rfl
  have w38 := s.far 2 (-9) rfl rfl
  have w39 := s.far (-1) (-6) rfl rfl
  have w40 := s.far (-6) (-31) rfl rfl
  have w41 := s.flip (-2) (-4) rfl (fun z => p424499 s z h1)
  have w42 := s.flip (-6) (-4) rfl (fun z => s.noAP 0 (-2) (-4) (-6) rfl rfl rfl (s.start (-2) rfl) w41 z)
  have w43 := Nat.lt_trans w42 w14
  have w44 := Nat.lt_trans w42 w13
  have w45 := Nat.lt_trans h1 w12
  have w46 := s.flip 8 14 rfl (fun z => p424498 s z h1)
  have w47 := s.flip 20 14 rfl (fun z => p424321 s w46 z)
  have w48 := Nat.lt_trans w10 w47
  have w49 := s.flip 9 4 rfl (fun z => p424284 s z w48)
  have w50 := Nat.lt_trans w49 w11
  have w51 := s.flip 25 17 rfl (fun z => p424306 s w50 z)
  have w52 := Nat.lt_trans w45 w51
  have w53 := s.flip 26 17 rfl (fun z => p424288 s w52 z)
  have w54 := Nat.lt_trans h1 w9
  have w55 := Nat.lt_trans w49 w8
  have w56 := s.flip 23 16 rfl (fun z => p424322 s w55 z)
  have w57 := Nat.lt_trans w54 w56
  have w58 := s.flip 24 16 rfl (fun z => s.noAP 0 8 16 24 rfl rfl rfl (s.start 8 rfl) w57 z)
  have w59 := Nat.lt_trans w49 w7
  have w60 := s.flip 29 19 rfl (fun z => p424289 s w59 z)
  have w61 := Nat.lt_trans w49 w6
  have w62 := Nat.lt_trans w49 w5
  have w63 := Nat.lt_trans w27 w49
  have w64 := Nat.lt_trans w47 w4
  have w65 := Nat.lt_trans w30 w64
  have w66 := Nat.lt_trans w47 w3
  have w67 := s.flip 2 (-4) rfl (fun z => s.noAP (-4) 2 8 14 rfl rfl rfl z w2 w46)
  have w68 := Nat.lt_trans h1 w17
  have w69 := Nat.lt_trans h1 w1
  have w70 := Nat.lt_trans h1 w0
  have w71 := Nat.lt_trans h0 w15
  have w72 := Nat.lt_trans h0 w16
  have w73 := s.flip 27 11 rfl (fun z => p424502 s z h0 h1)
  have w74 := Nat.lt_trans w17 w73
  have w75 := Nat.lt_trans w18 w73
  have w76 := Nat.lt_trans w73 w21
  have w77 := Nat.lt_trans w73 w19
  have w78 := Nat.lt_trans w73 w20
  have w79 := s.flip 17 11 rfl (fun z => p424285 s w74 z)
  have w80 := s.flip 16 11 rfl (fun z => p424303 s w75 z)
  have w81 := s.flip 27 15 rfl (fun z => p424340 s z w76)
  have w82 := s.flip 27 13 rfl (fun z => p424293 s z w77)
  have w83 := s.flip 27 12 rfl (fun z => p424262 s z w78)
  have w84 := Nat.lt_trans w79 w22
  have w85 := Nat.lt_trans w79 w20
  have w86 := Nat.lt_trans w80 w21
  have w87 := Nat.lt_trans w80 w22
  have w88 := Nat.lt_trans w68 w81
  have w89 := Nat.lt_trans w23 w82
  have w90 := Nat.lt_trans w24 w82
  have w91 := Nat.lt_trans w68 w83
  have w92 := Nat.lt_trans w51 w84
  have w93 := Nat.lt_trans w53 w85
  have w94 := Nat.lt_trans w58 w86
  have w95 := Nat.lt_trans w58 w87
  have w96 := s.flip 22 15 rfl (fun z => p424305 s w88 z)
  have w97 := s.flip 31 13 rfl (fun z => s.noAP (-5) 13 31 49 rfl rfl rfl w89 z w65)
  have w98 := s.flip 19 13 rfl (fun z => p424304 s w90 z)
  have w99 := s.flip 8 4 rfl (fun z => s.noAP 0 4 8 12 rfl rfl rfl (s.start 4 rfl) z w91)
  have w100 := s.flip 9 (-6) rfl (fun z => s.noAP (-6) 9 24 39 rfl rfl rfl z w62 w94)
  have w101 := s.flip 8 (-8) rfl (fun z => s.noAP (-8) 8 24 40 rfl rfl rfl z w69 w95)
  have w102 := Nat.lt_trans w97 w25
  have w103 := Nat.lt_trans w98 w26
  have w104 := s.flip 8 (-16) rfl (fun z => p424013 s w99 z)
  have w105 := Nat.lt_trans w27 w100
  have w106 := Nat.lt_trans w28 w100
  have w107 := s.flip (-40) (-24) rfl (fun z => s.noAP 8 (-8) (-24) (-40) rfl rfl rfl w101 w71 z)
  have w108 := s.flip 31 16 rfl (fun z => p424313 s z w102)
  have w109 := Nat.lt_trans w60 w103
  have w110 := s.flip (-22) (-14) rfl (fun z => s.noAP 2 (-6) (-14) (-22) rfl rfl rfl w106 w43 z)
  have w111 := Nat.lt_trans w29 w107
  have w112 := s.flip 31 10 rfl (fun z => p424423 s z w104 w106 w105 w108 w93 w30 w63 w66 w67 w92)
  have w113 := s.flip 9 (-11) rfl (fun z => s.noAP (-11) 9 29 49 rfl rfl rfl z w61 w109)
  have w114 := Nat.lt_trans w72 w110
  have w115 := Nat.lt_trans w31 w112
  have w116 := s.flip (-20) (-14) rfl (fun z => s.noAP (-2) (-8) (-14) (-20) rfl rfl rfl w32 w114 z)
  have w117 := s.flip 15 10 rfl (fun z => s.noAP 0 5 10 15 rfl rfl rfl (s.start 5 rfl) w115 z)
  have w118 := Nat.lt_trans w116 w33
  have w119 := Nat.lt_trans w117 w34
  have w120 := Nat.lt_trans w96 w119
  have w121 := s.flip 8 (-6) rfl (fun z => s.noAP (-6) 8 22 36 rfl rfl rfl z w70 w120)
  have w122 := Nat.lt_trans w121 w42
  have w123 := s.flip (-34) (-20) rfl (fun z => s.noAP 8 (-6) (-20) (-34) rfl rfl rfl w121 w44 z)
  have w124 := s.flip (-28) (-16) rfl (fun z => s.noAP 8 (-4) (-16) (-28) rfl rfl rfl w122 w35 z)
  have w125 := Nat.lt_trans w36 w123
  have w126 := Nat.lt_trans w37 w124
  have w127 := s.flip (-31) (-20) rfl (fun z => s.noAP 2 (-9) (-20) (-31) rfl rfl rfl w38 w125 z)
  have w128 := s.flip (-24) (-16) rfl (fun z => s.noAP 0 (-8) (-16) (-24) rfl rfl rfl (s.start (-8) rfl) w126 z)
  have w129 := Nat.lt_trans w127 w118
  have w130 := Nat.lt_trans w111 w128
  have w131 := s.flip (-31) (-11) rfl (fun z => s.noAP 9 (-11) (-31) (-51) rfl rfl rfl w113 z w129)
  have w132 := s.flip (-11) (-6) rfl (fun z => s.noAP (-1) (-6) (-11) (-16) rfl rfl rfl w39 z w130)
  exact cycle w131 w132 w40

private theorem p424504 {t : Int → Nat} (s : Inputs t) : t (-5) < t (-2) → t 8 < t 5 → False := by
  intro h0 h1
  have w0 := s.far 4 24 rfl rfl
  have w1 := s.far 2 9 rfl rfl
  have w2 := s.flip 9 20 rfl (fun z => p424481 s z)
  have w3 := s.far 4 16 rfl rfl
  have w4 := s.far 5 23 rfl rfl
  have w5 := s.far 16 59 rfl rfl
  have w6 := s.far (-4) (-15) rfl rfl
  have w7 := s.far (-2) (-10) rfl rfl
  have w8 := s.far 11 39 rfl rfl
  have w9 := s.far (-2) 9 rfl rfl
  have w10 := s.flip (-2) (-4) rfl (fun z => p424499 s z h1)
  have w11 := s.flip (-6) (-4) rfl (fun z => s.noAP 0 (-2) (-4) (-6) rfl rfl rfl (s.start (-2) rfl) w10 z)
  have w12 := Nat.lt_trans w11 w6
  have w13 := Nat.lt_trans h1 w4
  have w14 := s.flip 8 14 rfl (fun z => p424498 s z h1)
  have w15 := s.flip 20 14 rfl (fun z => p424321 s w14 z)
  have w16 := Nat.lt_trans w2 w15
  have w17 := s.flip 9 4 rfl (fun z => p424284 s z w16)
  have w18 := Nat.lt_trans w17 w3
  have w19 := s.flip 23 16 rfl (fun z => p424322 s w18 z)
  have w20 := Nat.lt_trans w13 w19
  have w21 := s.flip 24 16 rfl (fun z => s.noAP 0 8 16 24 rfl rfl rfl (s.start 8 rfl) w20 z)
  have w22 := Nat.lt_trans w21 w5
  have w23 := s.flip 2 (-5) rfl (fun z => s.noAP (-5) 2 9 16 rfl rfl rfl z w1 w18)
  have w24 := Nat.lt_trans w17 w0
  have w25 := Nat.lt_trans h0 w7
  have w26 := Nat.lt_trans w23 h0
  have w27 := s.flip 19 11 rfl (fun z => p424500 s h0 z h1)
  have w28 := s.flip (-15) (-10) rfl (fun z => s.noAP 0 (-5) (-10) (-15) rfl rfl rfl (s.start (-5) rfl) w25 z)
  have w29 := Nat.lt_trans w27 w8
  have w30 := Nat.lt_trans w12 w28
  have w31 := s.flip 59 39 rfl (fun z => p424299 s w29 z)
  have w32 := s.flip (-6) (-2) rfl (fun z => s.noAP 2 (-2) (-6) (-10) rfl rfl rfl w26 z w30)
  have w33 := Nat.lt_trans w22 w31
  have w34 := Nat.lt_trans w32 w9
  exact s.noAP (-6) 9 24 39 rfl rfl rfl w34 w24 w33

private theorem p424505 {t : Int → Nat} (s : Inputs t) : t (-6) < t 9 → t 8 < t 5 → False := by
  intro h0 h1
  have w0 := s.far 14 49 rfl rfl
  have w1 := s.far 14 52 rfl rfl
  have w2 := s.flip 7 20 rfl (fun z => p424487 s z)
  have w3 := s.far 14 51 rfl rfl
  have w4 := s.far (-2) 9 rfl rfl
  have w5 := s.far 4 24 rfl rfl
  have w6 := s.far 4 29 rfl rfl
  have w7 := s.far 14 53 rfl rfl
  have w8 := s.flip 31 20 rfl (fun z => p424482 s z)
  have w9 := s.far 16 56 rfl rfl
  have w10 := s.far 16 57 rfl rfl
  have w11 := s.far 16 58 rfl rfl
  have w12 := s.flip 9 20 rfl (fun z => p424481 s z)
  have w13 := s.far 4 16 rfl rfl
  have w14 := s.far 5 23 rfl rfl
  have w15 := s.far 16 59 rfl rfl
  have w16 := s.far (-8) (-33) rfl rfl
  have w17 := s.far (-8) (-32) rfl rfl
  have w18 := s.far (-8) (-31) rfl rfl
  have w19 := s.far 1 6 rfl rfl
  have w20 := s.flip 6 20 rfl (fun z => p424486 s z)
  have w21 := s.far 14 55 rfl rfl
  have w22 := s.far 1 (-6) rfl rfl
  have w23 := s.far (-12) (-51) rfl rfl
  have w24 := s.far (-5) (-20) rfl rfl
  have w25 := s.far 10 39 rfl rfl
  have w26 := s.far 11 39 rfl rfl
  have w27 := s.far 4 31 rfl rfl
  have w28 := s.far 6 31 rfl rfl
  have w29 := s.far 6 33 rfl rfl
  have w30 := s.far 3 11 rfl rfl
  have w31 := s.far (-13) (-55) rfl rfl
  have w32 := s.far (-13) (-53) rfl rfl
  have w33 := s.far 1 (-10) rfl rfl
  have w34 := s.far (-5) (-18) rfl rfl
  have w35 := s.far (-10) (-38) rfl rfl
  have w36 := s.far (-6) (-21) rfl rfl
  have w37 := s.far (-5) (-21) rfl rfl
  have w38 := s.far (-4) (-21) rfl rfl
  have w39 := s.far (-1) (-5) rfl rfl
  have w40 := s.far 8 32 rfl rfl
  have w41 := s.flip 8 14 rfl (fun z => p424498 s z h1)
  have w42 := s.flip 20 14 rfl (fun z => p424321 s w41 z)
  have w43 := Nat.lt_trans w20 w42
  have w44 := s.flip (-5) (-8) rfl (fun z => p424503 s z h1)
  have w45 := s.flip (-2) (-5) rfl (fun z => p424504 s z h1)
  have w46 := s.flip (-2) 1 rfl (fun z => s.noAP 1 (-2) (-5) (-8) rfl rfl rfl z w45 w44)
  have w47 := Nat.lt_trans w46 w19
  have w48 := s.flip 22 14 rfl (fun z => s.noAP (-2) 6 14 22 rfl rfl rfl w47 w43 z)
  have w49 := Nat.lt_trans w48 w21
  have w50 := Nat.lt_trans w46 w22
  have w51 := s.flip (-11) (-8) rfl (fun z => s.noAP (-2) (-5) (-8) (-11) rfl rfl rfl w45 w44 z)
  have w52 := Nat.lt_trans w51 w18
  have w53 := Nat.lt_trans w51 w17
  have w54 := Nat.lt_trans w51 w16
  have w55 := s.flip (-2) (-4) rfl (fun z => p424499 s z h1)
  have w56 := s.flip (-6) (-4) rfl (fun z => s.noAP 0 (-2) (-4) (-6) rfl rfl rfl (s.start (-2) rfl) w55 z)
  have w57 := Nat.lt_trans h1 w14
  have w58 := Nat.lt_trans w12 w42
  have w59 := s.flip 9 4 rfl (fun z => p424284 s z w58)
  have w60 := Nat.lt_trans w59 w13
  have w61 := s.flip 23 16 rfl (fun z => p424322 s w60 z)
  have w62 := Nat.lt_trans w57 w61
  have w63 := s.flip 24 16 rfl (fun z => s.noAP 0 8 16 24 rfl rfl rfl (s.start 8 rfl) w62 z)
  have w64 := Nat.lt_trans w63 w15
  have w65 := Nat.lt_trans w63 w11
  have w66 := Nat.lt_trans w63 w10
  have w67 := Nat.lt_trans w63 w9
  have w68 := Nat.lt_trans w42 w7
  have w69 := Nat.lt_trans w8 w68
  have w70 := Nat.lt_trans w59 w27
  have w71 := s.flip 9 (-13) rfl (fun z => s.noAP (-13) 9 31 53 rfl rfl rfl z w70 w69)
  have w72 := Nat.lt_trans w59 w6
  have w73 := Nat.lt_trans w59 w5
  have w74 := Nat.lt_trans w4 w59
  have w75 := Nat.lt_trans w2 w42
  have w76 := s.flip 21 14 rfl (fun z => s.noAP 0 7 14 21 rfl rfl rfl (s.start 7 rfl) w75 z)
  have w77 := Nat.lt_trans w76 w3
  have w78 := Nat.lt_trans w42 w1
  have w79 := Nat.lt_trans w8 w78
  have w80 := Nat.lt_trans w42 w3
  have w81 := Nat.lt_trans w8 w80
  have w82 := s.flip 9 (-12) rfl (fun z => p424489 s z w42)
  have w83 := Nat.lt_trans w42 w0
  have w84 := s.flip 39 24 rfl (fun z => s.noAP (-6) 9 24 39 rfl rfl rfl h0 w73 z)
  have w85 := Nat.lt_trans h0 w82
  have w86 := Nat.lt_trans h0 w71
  have w87 := Nat.lt_trans w25 w84
  have w88 := Nat.lt_trans w26 w84
  have w89 := Nat.lt_trans w84 w67
  have w90 := Nat.lt_trans w84 w66
  have w91 := Nat.lt_trans w84 w65
  have w92 := Nat.lt_trans w84 w64
  have w93 := s.flip (-18) (-12) rfl (fun z => s.noAP 0 (-6) (-12) (-18) rfl rfl rfl (s.start (-6) rfl) w85 z)
  have w94 := s.flip (-20) (-13) rfl (fun z => s.noAP 1 (-6) (-13) (-20) rfl rfl rfl w22 w86 z)
  have w95 := Nat.lt_trans w87 w63
  have w96 := Nat.lt_trans w88 w63
  have w97 := s.flip 39 22 rfl (fun z => p424364 s z w89)
  have w98 := s.flip 39 21 rfl (fun z => p424346 s z w90)
  have w99 := s.flip 39 20 rfl (fun z => p424317 s z w91)
  have w100 := s.flip 39 19 rfl (fun z => p424299 s z w92)
  have w101 := Nat.lt_trans w93 w23
  have w102 := Nat.lt_trans w24 w94
  have w103 := s.flip 10 4 rfl (fun z => s.noAP (-2) 4 10 16 rfl rfl rfl w74 z w95)
  have w104 := s.flip 11 6 rfl (fun z => p424303 s z w96)
  have w105 := Nat.lt_trans w26 w97
  have w106 := Nat.lt_trans w25 w98
  have w107 := Nat.lt_trans w26 w99
  have w108 := Nat.lt_trans w26 w100
  have w109 := Nat.lt_trans w103 w27
  have w110 := Nat.lt_trans w104 w28
  have w111 := Nat.lt_trans w104 w29
  have w112 := s.flip 33 22 rfl (fun z => s.noAP 0 11 22 33 rfl rfl rfl (s.start 11 rfl) w105 z)
  have w113 := s.flip 32 21 rfl (fun z => p424290 s w106 z)
  have w114 := s.flip 29 20 rfl (fun z => p424324 s w107 z)
  have w115 := s.flip 3 (-5) rfl (fun z => s.noAP (-5) 3 11 19 rfl rfl rfl z w30 w108)
  have w116 := s.flip 10 (-11) rfl (fun z => s.noAP (-11) 10 31 52 rfl rfl rfl z w109 w79)
  have w117 := s.flip 11 (-9) rfl (fun z => s.noAP (-9) 11 31 51 rfl rfl rfl z w110 w81)
  have w118 := Nat.lt_trans w112 w49
  have w119 := Nat.lt_trans w113 w77
  have w120 := Nat.lt_trans w114 w83
  have w121 := s.flip (-21) (-13) rfl (fun z => s.noAP 3 (-5) (-13) (-21) rfl rfl rfl w115 w102 z)
  have w122 := s.flip (-53) (-32) rfl (fun z => s.noAP 10 (-11) (-32) (-53) rfl rfl rfl w116 w53 z)
  have w123 := Nat.lt_trans w30 w117
  have w124 := s.flip 11 (-11) rfl (fun z => s.noAP (-11) 11 33 55 rfl rfl rfl z w111 w118)
  have w125 := s.flip 9 (-11) rfl (fun z => s.noAP (-11) 9 29 49 rfl rfl rfl z w72 w120)
  have w126 := Nat.lt_trans w121 w31
  have w127 := Nat.lt_trans w121 w32
  have w128 := s.flip (-55) (-33) rfl (fun z => s.noAP 11 (-11) (-33) (-55) rfl rfl rfl w124 w54 z)
  have w129 := s.flip (-51) (-31) rfl (fun z => s.noAP 9 (-11) (-31) (-51) rfl rfl rfl w125 w52 z)
  have w130 := Nat.lt_trans w127 w122
  have w131 := Nat.lt_trans w126 w128
  have w132 := Nat.lt_trans w101 w129
  have w133 := s.flip (-21) (-10) rfl (fun z => s.noAP 1 (-10) (-21) (-32) rfl rfl rfl w33 z w130)
  have w134 := s.flip (-21) (-9) rfl (fun z => s.noAP 3 (-9) (-21) (-33) rfl rfl rfl w123 z w131)
  have w135 := s.flip (-5) 8 rfl (fun z => s.noAP 8 (-5) (-18) (-31) rfl rfl rfl z w34 w132)
  have w136 := Nat.lt_trans w133 w35
  have w137 := Nat.lt_trans w36 w134
  have w138 := Nat.lt_trans w37 w134
  have w139 := Nat.lt_trans w115 w135
  have w140 := s.flip (-4) 13 rfl (fun z => s.noAP 13 (-4) (-21) (-38) rfl rfl rfl z w38 w136)
  have w141 := s.flip (-6) (-3) rfl (fun z => s.noAP 0 (-3) (-6) (-9) rfl rfl rfl (s.start (-3) rfl) z w137)
  have w142 := s.flip (-1) 3 rfl (fun z => s.noAP 3 (-1) (-5) (-9) rfl rfl rfl z w39 w138)
  have w143 := Nat.lt_trans w56 w140
  have w144 := Nat.lt_trans w50 w141
  have w145 := s.flip 32 13 rfl (fun z => s.noAP (-6) 13 32 51 rfl rfl rfl w143 z w119)
  have w146 := s.flip (-2) (-1) rfl (fun z => s.noAP 0 (-1) (-2) (-3) rfl rfl rfl (s.start (-1) rfl) z w144)
  have w147 := Nat.lt_trans w40 w145
  have w148 := Nat.lt_trans w146 w142
  exact s.noAP (-2) 3 8 13 rfl rfl rfl w148 w139 w147

private theorem p424506 {t : Int → Nat} (s : Inputs t) : t 8 < t 5 → False := by
  intro h0
  have w0 := s.far (-4) (-14) rfl rfl
  have w1 := s.far (-8) (-30) rfl rfl
  have w2 := s.far 2 9 rfl rfl
  have w3 := s.far (-4) (-17) rfl rfl
  have w4 := s.far (-14) (-54) rfl rfl
  have w5 := s.far (-14) (-51) rfl rfl
  have w6 := s.far (-14) (-49) rfl rfl
  have w7 := s.far 1 (-5) rfl rfl
  have w8 := s.far (-5) (-25) rfl rfl
  have w9 := s.far (-5) (-23) rfl rfl
  have w10 := s.far (-5) (-22) rfl rfl
  have w11 := s.far 3 (-11) rfl rfl
  have w12 := s.far 1 (-11) rfl rfl
  have w13 := s.far (-8) (-39) rfl rfl
  have w14 := s.far (-10) (-35) rfl rfl
  have w15 := s.far 3 (-15) rfl rfl
  have w16 := s.far (-1) (-17) rfl rfl
  have w17 := s.far (-7) (-33) rfl rfl
  have w18 := s.far (-9) (-33) rfl rfl
  have w19 := s.far (-2) (-7) rfl rfl
  have w20 := s.far 1 (-7) rfl rfl
  have w21 := s.far (-1) (-9) rfl rfl
  have w22 := s.far (-12) (-42) rfl rfl
  have w23 := s.flip 8 14 rfl (fun z => p424498 s z h0)
  have w24 := s.flip 20 14 rfl (fun z => p424321 s w23 z)
  have w25 := s.flip 9 (-12) rfl (fun z => p424489 s z w24)
  have w26 := s.flip (-2) (-4) rfl (fun z => p424499 s z h0)
  have w27 := s.flip (-6) (-4) rfl (fun z => s.noAP 0 (-2) (-4) (-6) rfl rfl rfl (s.start (-2) rfl) w26 z)
  have w28 := Nat.lt_trans w27 w0
  have w29 := s.flip (-5) (-8) rfl (fun z => p424503 s z h0)
  have w30 := s.flip (-2) (-5) rfl (fun z => p424504 s z h0)
  have w31 := s.flip (-11) (-8) rfl (fun z => s.noAP (-2) (-5) (-8) (-11) rfl rfl rfl w30 w29 z)
  have w32 := Nat.lt_trans w31 w1
  have w33 := s.flip 9 (-6) rfl (fun z => p424505 s z h0)
  have w34 := Nat.lt_trans w2 w33
  have w35 := Nat.lt_trans w33 w27
  have w36 := s.flip (-22) (-14) rfl (fun z => s.noAP 2 (-6) (-14) (-22) rfl rfl rfl w34 w28 z)
  have w37 := s.flip (-30) (-17) rfl (fun z => s.noAP 9 (-4) (-17) (-30) rfl rfl rfl w35 w3 z)
  have w38 := Nat.lt_trans w36 w4
  have w39 := Nat.lt_trans w36 w5
  have w40 := Nat.lt_trans w36 w6
  have w41 := Nat.lt_trans w32 w37
  have w42 := s.flip (-11) (-5) rfl (fun z => s.noAP 1 (-5) (-11) (-17) rfl rfl rfl w7 z w41)
  have w43 := Nat.lt_trans w42 w8
  have w44 := Nat.lt_trans w42 w9
  have w45 := Nat.lt_trans w42 w10
  have w46 := s.flip (-39) (-25) rfl (fun z => s.noAP 3 (-11) (-25) (-39) rfl rfl rfl w11 w43 z)
  have w47 := s.flip (-35) (-23) rfl (fun z => s.noAP 1 (-11) (-23) (-35) rfl rfl rfl w12 w44 z)
  have w48 := s.flip (-33) (-22) rfl (fun z => s.noAP 0 (-11) (-22) (-33) rfl rfl rfl (s.start (-11) rfl) w45 z)
  have w49 := Nat.lt_trans w13 w46
  have w50 := Nat.lt_trans w14 w47
  have w51 := Nat.lt_trans w48 w38
  have w52 := Nat.lt_trans w48 w39
  have w53 := Nat.lt_trans w48 w40
  have w54 := s.flip (-33) (-12) rfl (fun z => s.noAP 9 (-12) (-33) (-54) rfl rfl rfl w25 z w51)
  have w55 := s.flip (-33) (-15) rfl (fun z => s.noAP 3 (-15) (-33) (-51) rfl rfl rfl w15 z w52)
  have w56 := s.flip (-33) (-17) rfl (fun z => s.noAP (-1) (-17) (-33) (-49) rfl rfl rfl w16 z w53)
  have w57 := Nat.lt_trans w17 w54
  have w58 := Nat.lt_trans w17 w55
  have w59 := Nat.lt_trans w18 w56
  have w60 := s.flip (-17) (-12) rfl (fun z => s.noAP (-2) (-7) (-12) (-17) rfl rfl rfl w19 w57 z)
  have w61 := s.flip (-23) (-15) rfl (fun z => s.noAP 1 (-7) (-15) (-23) rfl rfl rfl w20 w58 z)
  have w62 := s.flip (-25) (-17) rfl (fun z => s.noAP (-1) (-9) (-17) (-25) rfl rfl rfl w21 w59 z)
  have w63 := Nat.lt_trans w60 w22
  have w64 := Nat.lt_trans w50 w61
  have w65 := Nat.lt_trans w62 w63
  have w66 := s.flip (-10) (-5) rfl (fun z => s.noAP 0 (-5) (-10) (-15) rfl rfl rfl (s.start (-5) rfl) z w64)
  have w67 := s.flip (-8) 9 rfl (fun z => s.noAP 9 (-8) (-25) (-42) rfl rfl rfl z w49 w65)
  have w68 := Nat.lt_trans w66 w29
  have w69 := Nat.lt_trans w67 w33
  exact s.noAP (-10) (-8) (-6) (-4) rfl rfl rfl w68 w69 w27

private theorem p424513 {t : Int → Nat} (s : Inputs t) : t 20 < t 13 → t 2 < t 5 → False := by
  intro h0 h1
  have w0 := s.flip 5 8 rfl (fun z => p424506 s z)
  have w1 := s.far 8 29 rfl rfl
  have w2 := s.far 13 48 rfl rfl
  have w3 := s.flip 9 20 rfl (fun z => p424481 s z)
  have w4 := s.flip 31 20 rfl (fun z => p424482 s z)
  have w5 := s.far (-2) 9 rfl rfl
  have w6 := s.far 8 31 rfl rfl
  have w7 := s.flip 11 8 rfl (fun z => s.noAP 2 5 8 11 rfl rfl rfl h1 w0 z)
  have w8 := Nat.lt_trans w7 w1
  have w9 := s.flip 2 (-1) rfl (fun z => s.noAP (-1) 2 5 8 rfl rfl rfl z h1 w0)
  have w10 := Nat.lt_trans h0 w2
  have w11 := Nat.lt_trans w3 h0
  have w12 := Nat.lt_trans w4 w10
  have w13 := s.flip 9 5 rfl (fun z => p424302 s z w11)
  have w14 := s.flip 31 14 rfl (fun z => p424264 s z w12)
  have w15 := Nat.lt_trans w5 w13
  have w16 := Nat.lt_trans w6 w14
  have w17 := s.flip 14 20 rfl (fun z => p424493 s w8 z w9 w15)
  exact p424321 s w16 w17

private theorem p424514 {t : Int → Nat} (s : Inputs t) : t 2 < t 5 → False := by
  intro h0
  have w0 := s.flip 5 8 rfl (fun z => p424506 s z)
  have w1 := s.far 8 29 rfl rfl
  have w2 := s.far (-1) (-4) rfl rfl
  have w3 := s.far (-1) 4 rfl rfl
  have w4 := s.far (-4) 14 rfl rfl
  have w5 := s.far 4 15 rfl rfl
  have w6 := s.far (-3) 13 rfl rfl
  have w7 := s.far 6 24 rfl rfl
  have w8 := s.far 15 56 rfl rfl
  have w9 := s.far 10 35 rfl rfl
  have w10 := s.far 8 35 rfl rfl
  have w11 := s.far (-2) 10 rfl rfl
  have w12 := s.flip 11 8 rfl (fun z => s.noAP 2 5 8 11 rfl rfl rfl h0 w0 z)
  have w13 := s.flip 2 (-1) rfl (fun z => s.noAP (-1) 2 5 8 rfl rfl rfl z h0 w0)
  have w14 := Nat.lt_trans w12 w1
  have w15 := s.flip (-7) (-4) rfl (fun z => s.noAP 2 (-1) (-4) (-7) rfl rfl rfl w13 w2 z)
  have w16 := Nat.lt_trans w13 w3
  have w17 := Nat.lt_trans w15 w4
  have w18 := s.flip 6 4 rfl (fun z => s.noAP 0 2 4 6 rfl rfl rfl (s.start 2 rfl) w16 z)
  have w19 := Nat.lt_trans w18 w5
  have w20 := s.flip 13 20 rfl (fun z => p424513 s z h0)
  have w21 := s.flip 13 6 rfl (fun z => p424286 s z w20)
  have w22 := Nat.lt_trans w6 w21
  have w23 := Nat.lt_trans w21 w7
  have w24 := s.flip 24 15 rfl (fun z => s.noAP (-3) 6 15 24 rfl rfl rfl w22 w19 z)
  have w25 := s.flip 35 24 rfl (fun z => p424326 s w23 z)
  have w26 := Nat.lt_trans w24 w8
  have w27 := Nat.lt_trans w9 w25
  have w28 := Nat.lt_trans w25 w26
  have w29 := Nat.lt_trans w27 w24
  have w30 := s.flip 35 14 rfl (fun z => s.noAP (-7) 14 35 56 rfl rfl rfl w17 z w28)
  have w31 := s.flip 10 5 rfl (fun z => s.noAP 0 5 10 15 rfl rfl rfl (s.start 5 rfl) z w29)
  have w32 := Nat.lt_trans w10 w30
  have w33 := Nat.lt_trans w11 w31
  have w34 := s.flip 20 14 rfl (fun z => p424321 s w32 z)
  exact p424493 s w14 w34 w13 w33

private theorem p424522 {t : Int → Nat} (s : Inputs t) : t (-10) < t 5 → False := by
  intro h0
  have w0 := s.flip 5 2 rfl (fun z => p424514 s z)
  exact p424193 s w0 h0

private theorem p424523 {t : Int → Nat} (s : Inputs t) : t (-9) < t 5 → False := by
  intro h0
  have w0 := s.flip 5 2 rfl (fun z => p424514 s z)
  exact p424207 s w0 h0

private theorem p424524 {t : Int → Nat} (s : Inputs t) : t (-8) < t 5 → False := by
  intro h0
  have w0 := s.flip 5 2 rfl (fun z => p424514 s z)
  exact p424221 s w0 h0

private theorem p424527 {t : Int → Nat} (s : Inputs t) : t 2 < t 1 → False := by
  intro h0
  have w0 := s.flip 5 2 rfl (fun z => p424514 s z)
  have w1 := s.far 1 5 rfl rfl
  exact cycle h0 w1 w0

private theorem p424529 {t : Int → Nat} (s : Inputs t) : t 9 < t 5 → False := by
  intro h0
  have w0 := s.flip 5 2 rfl (fun z => p424514 s z)
  have w1 := s.far 2 9 rfl rfl
  exact cycle w0 w1 h0

private theorem p424530 {t : Int → Nat} (s : Inputs t) : t 10 < t 5 → False := by
  intro h0
  have w0 := s.flip 5 2 rfl (fun z => p424514 s z)
  have w1 := s.far 2 10 rfl rfl
  exact cycle w0 w1 h0

private theorem p424531 {t : Int → Nat} (s : Inputs t) : t 11 < t 5 → False := by
  intro h0
  have w0 := s.flip 5 2 rfl (fun z => p424514 s z)
  have w1 := s.far 2 11 rfl rfl
  exact cycle w0 w1 h0

private theorem p424533 {t : Int → Nat} (s : Inputs t) : t 13 < t 5 → False := by
  intro h0
  have w0 := s.flip 5 2 rfl (fun z => p424514 s z)
  have w1 := s.far 2 13 rfl rfl
  exact cycle w0 w1 h0

private theorem p424535 {t : Int → Nat} (s : Inputs t) : t 15 < t 5 → False := by
  intro h0
  have w0 := s.flip 5 2 rfl (fun z => p424514 s z)
  have w1 := s.far 2 15 rfl rfl
  exact cycle w0 w1 h0

private theorem p424536 {t : Int → Nat} (s : Inputs t) : t 16 < t 5 → False := by
  intro h0
  have w0 := s.flip 5 2 rfl (fun z => p424514 s z)
  have w1 := s.far 2 16 rfl rfl
  exact cycle w0 w1 h0

private theorem p424538 {t : Int → Nat} (s : Inputs t) : t 2 < t 3 → False := by
  intro h0
  have w0 := s.flip 1 2 rfl (fun z => p424527 s z)
  exact s.noAP 0 1 2 3 rfl rfl rfl (s.start 1 rfl) w0 h0

private theorem p424540 {t : Int → Nat} (s : Inputs t) : t 9 < t 13 → False := by
  intro h0
  have w0 := s.flip 5 9 rfl (fun z => p424529 s z)
  exact p424302 s w0 h0

private theorem p424541 {t : Int → Nat} (s : Inputs t) : t 10 < t 15 → False := by
  intro h0
  have w0 := s.flip 5 10 rfl (fun z => p424530 s z)
  exact s.noAP 0 5 10 15 rfl rfl rfl (s.start 5 rfl) w0 h0

private theorem p424542 {t : Int → Nat} (s : Inputs t) : t 11 < t 17 → False := by
  intro h0
  have w0 := s.flip 5 11 rfl (fun z => p424531 s z)
  exact p424285 s w0 h0

private theorem p424549 {t : Int → Nat} (s : Inputs t) : t 9 < t 3 → False := by
  intro h0
  have w0 := s.flip 3 2 rfl (fun z => p424538 s z)
  have w1 := s.far 2 9 rfl rfl
  exact cycle w0 w1 h0

private theorem p424580 {t : Int → Nat} (s : Inputs t) : t 20 < t 13 → False := by
  intro h0
  have w0 := s.flip 13 9 rfl (fun z => p424540 s z)
  have w1 := s.flip 9 20 rfl (fun z => p424481 s z)
  exact cycle w0 w1 h0

private theorem p424602 {t : Int → Nat} (s : Inputs t) : t 35 < t 15 → False := by
  intro h0
  have w0 := s.flip 15 10 rfl (fun z => p424541 s z)
  have w1 := s.far 10 35 rfl rfl
  exact cycle w0 w1 h0

private theorem p424604 {t : Int → Nat} (s : Inputs t) : t 37 < t 15 → False := by
  intro h0
  have w0 := s.flip 15 10 rfl (fun z => p424541 s z)
  have w1 := s.far 10 37 rfl rfl
  exact cycle w0 w1 h0

private theorem p424606 {t : Int → Nat} (s : Inputs t) : t 39 < t 15 → False := by
  intro h0
  have w0 := s.flip 15 10 rfl (fun z => p424541 s z)
  have w1 := s.far 10 39 rfl rfl
  exact cycle w0 w1 h0

private theorem p424612 {t : Int → Nat} (s : Inputs t) : t 45 < t 15 → False := by
  intro h0
  have w0 := s.flip 15 10 rfl (fun z => p424541 s z)
  have w1 := s.far 10 45 rfl rfl
  exact cycle w0 w1 h0

private theorem p424643 {t : Int → Nat} (s : Inputs t) : t 39 < t 17 → False := by
  intro h0
  have w0 := s.flip 17 11 rfl (fun z => p424542 s z)
  have w1 := s.far 11 39 rfl rfl
  exact cycle w0 w1 h0

private theorem p424664 {t : Int → Nat} (s : Inputs t) : t 6 < t 13 → False := by
  intro h0
  have w0 := s.flip 13 20 rfl (fun z => p424580 s z)
  exact p424286 s h0 w0

private theorem p424676 {t : Int → Nat} (s : Inputs t) : t 6 < t (-3) → False := by
  intro h0
  have w0 := s.flip 13 6 rfl (fun z => p424664 s z)
  have w1 := s.far (-3) 13 rfl rfl
  exact cycle h0 w1 w0

private theorem p424679 {t : Int → Nat} (s : Inputs t) : t 6 < t 3 → False := by
  intro h0
  have w0 := s.flip 13 6 rfl (fun z => p424664 s z)
  have w1 := s.far 3 13 rfl rfl
  exact cycle h0 w1 w0

private theorem p424680 {t : Int → Nat} (s : Inputs t) : t 21 < t 13 → False := by
  intro h0
  have w0 := s.flip 13 6 rfl (fun z => p424664 s z)
  have w1 := s.far 6 21 rfl rfl
  exact cycle w0 w1 h0

private theorem p424683 {t : Int → Nat} (s : Inputs t) : t 24 < t 13 → False := by
  intro h0
  have w0 := s.flip 13 6 rfl (fun z => p424664 s z)
  have w1 := s.far 6 24 rfl rfl
  exact cycle w0 w1 h0

private theorem p424684 {t : Int → Nat} (s : Inputs t) : t 25 < t 13 → False := by
  intro h0
  have w0 := s.flip 13 6 rfl (fun z => p424664 s z)
  have w1 := s.far 6 25 rfl rfl
  exact cycle w0 w1 h0

private theorem p424685 {t : Int → Nat} (s : Inputs t) : t 26 < t 13 → False := by
  intro h0
  have w0 := s.flip 13 6 rfl (fun z => p424664 s z)
  have w1 := s.far 6 26 rfl rfl
  exact cycle w0 w1 h0

private theorem p424688 {t : Int → Nat} (s : Inputs t) : t 29 < t 13 → False := by
  intro h0
  have w0 := s.flip 13 6 rfl (fun z => p424664 s z)
  have w1 := s.far 6 29 rfl rfl
  exact cycle w0 w1 h0

private theorem p424692 {t : Int → Nat} (s : Inputs t) : t 6 < t 9 → False := by
  intro h0
  have w0 := s.flip 3 6 rfl (fun z => p424679 s z)
  exact s.noAP 0 3 6 9 rfl rfl rfl (s.start 3 rfl) w0 h0

private theorem p424693 {t : Int → Nat} (s : Inputs t) : t (-3) < t 5 → False := by
  intro h0
  have w0 := s.flip 13 21 rfl (fun z => p424680 s z)
  have w1 := s.flip 5 13 rfl (fun z => p424533 s z)
  exact s.noAP (-3) 5 13 21 rfl rfl rfl h0 w1 w0

private theorem p424694 {t : Int → Nat} (s : Inputs t) : t 21 < t 29 → False := by
  intro h0
  have w0 := s.flip 13 21 rfl (fun z => p424680 s z)
  have w1 := s.flip 5 13 rfl (fun z => p424533 s z)
  exact s.noAP 5 13 21 29 rfl rfl rfl w1 w0 h0

private theorem p424696 {t : Int → Nat} (s : Inputs t) : t 24 < t 35 → False := by
  intro h0
  have w0 := s.flip 13 24 rfl (fun z => p424683 s z)
  exact p424326 s w0 h0

private theorem p424697 {t : Int → Nat} (s : Inputs t) : t 25 < t 37 → False := by
  intro h0
  have w0 := s.flip 13 25 rfl (fun z => p424684 s z)
  exact p424310 s w0 h0

private theorem p424698 {t : Int → Nat} (s : Inputs t) : t 26 < t 39 → False := by
  intro h0
  have w0 := s.flip 13 26 rfl (fun z => p424685 s z)
  exact s.noAP 0 13 26 39 rfl rfl rfl (s.start 13 rfl) w0 h0

private theorem p424701 {t : Int → Nat} (s : Inputs t) : t 29 < t 45 → False := by
  intro h0
  have w0 := s.flip 13 29 rfl (fun z => p424688 s z)
  exact p424263 s w0 h0

private theorem p424708 {t : Int → Nat} (s : Inputs t) : t (-25) < t 9 → False := by
  intro h0
  have w0 := s.flip 9 6 rfl (fun z => p424692 s z)
  exact p423385 s w0 h0

private theorem p424709 {t : Int → Nat} (s : Inputs t) : t (-24) < t 9 → False := by
  intro h0
  have w0 := s.flip 9 6 rfl (fun z => p424692 s z)
  exact p423485 s w0 h0

private theorem p424716 {t : Int → Nat} (s : Inputs t) : t 24 < t 9 → False := by
  intro h0
  have w0 := s.flip 9 6 rfl (fun z => p424692 s z)
  have w1 := s.far 6 24 rfl rfl
  exact cycle w0 w1 h0

private theorem p424724 {t : Int → Nat} (s : Inputs t) : t (-11) < t (-19) → False := by
  intro h0
  have w0 := s.flip 5 (-3) rfl (fun z => p424693 s z)
  have w1 := s.far (-3) (-11) rfl rfl
  exact s.noAP 5 (-3) (-11) (-19) rfl rfl rfl w0 w1 h0

private theorem p424730 {t : Int → Nat} (s : Inputs t) : t 21 < t 45 → False := by
  intro h0
  have w0 := s.flip 29 21 rfl (fun z => p424694 s z)
  have w1 := s.flip 45 29 rfl (fun z => p424701 s z)
  exact cycle w0 h0 w1

private theorem p424743 {t : Int → Nat} (s : Inputs t) : t 24 < t 15 → False := by
  intro h0
  have w0 := s.flip 35 24 rfl (fun z => p424696 s z)
  have w1 := s.flip 15 35 rfl (fun z => p424602 s z)
  exact cycle h0 w1 w0

private theorem p424747 {t : Int → Nat} (s : Inputs t) : t 25 < t 8 → False := by
  intro h0
  have w0 := s.flip 37 25 rfl (fun z => p424697 s z)
  have w1 := s.far 8 37 rfl rfl
  exact cycle h0 w1 w0

private theorem p424749 {t : Int → Nat} (s : Inputs t) : t 25 < t 15 → False := by
  intro h0
  have w0 := s.flip 37 25 rfl (fun z => p424697 s z)
  have w1 := s.flip 15 37 rfl (fun z => p424604 s z)
  exact cycle h0 w1 w0

private theorem p424757 {t : Int → Nat} (s : Inputs t) : t 26 < t 15 → False := by
  intro h0
  have w0 := s.flip 39 26 rfl (fun z => p424698 s z)
  have w1 := s.flip 15 39 rfl (fun z => p424606 s z)
  exact cycle h0 w1 w0

private theorem p424758 {t : Int → Nat} (s : Inputs t) : t 26 < t 17 → False := by
  intro h0
  have w0 := s.flip 39 26 rfl (fun z => p424698 s z)
  have w1 := s.flip 17 39 rfl (fun z => p424643 s z)
  exact cycle h0 w1 w0

private theorem p424811 {t : Int → Nat} (s : Inputs t) : t (-40) < t (-19) → False := by
  intro h0
  have w0 := s.flip (-19) (-11) rfl (fun z => p424724 s z)
  have w1 := s.far (-11) (-40) rfl rfl
  exact cycle h0 w0 w1

private theorem p424813 {t : Int → Nat} (s : Inputs t) : t (-11) < t (-5) → False := by
  intro h0
  have w0 := s.flip (-19) (-11) rfl (fun z => p424724 s z)
  have w1 := s.far (-5) (-19) rfl rfl
  exact cycle w0 h0 w1

private theorem p424852 {t : Int → Nat} (s : Inputs t) : t 21 < t 12 → False := by
  intro h0
  have w0 := s.flip 45 21 rfl (fun z => p424730 s z)
  have w1 := s.far 12 45 rfl rfl
  exact cycle h0 w1 w0

private theorem p424853 {t : Int → Nat} (s : Inputs t) : t 21 < t 15 → False := by
  intro h0
  have w0 := s.flip 45 21 rfl (fun z => p424730 s z)
  have w1 := s.flip 15 45 rfl (fun z => p424612 s z)
  exact cycle h0 w1 w0

private theorem p424857 {t : Int → Nat} (s : Inputs t) : t 6 < t 15 → False := by
  intro h0
  have w0 := s.flip 15 24 rfl (fun z => p424743 s z)
  have w1 := s.flip (-3) 6 rfl (fun z => p424676 s z)
  exact s.noAP (-3) 6 15 24 rfl rfl rfl w1 h0 w0

private theorem p424859 {t : Int → Nat} (s : Inputs t) : t (-5) < t 5 → False := by
  intro h0
  have w0 := s.flip 15 25 rfl (fun z => p424749 s z)
  have w1 := s.flip 5 15 rfl (fun z => p424535 s z)
  exact s.noAP (-5) 5 15 25 rfl rfl rfl h0 w1 w0

private theorem p424862 {t : Int → Nat} (s : Inputs t) : t 26 < t 37 → False := by
  intro h0
  have w0 := s.flip 15 26 rfl (fun z => p424757 s z)
  exact p424350 s w0 h0

private theorem p424863 {t : Int → Nat} (s : Inputs t) : t 8 < t 17 → False := by
  intro h0
  have w0 := s.flip 17 26 rfl (fun z => p424758 s z)
  exact p424288 s h0 w0

private theorem p424869 {t : Int → Nat} (s : Inputs t) : t (-40) < t (-61) → False := by
  intro h0
  have w0 := s.flip (-19) (-40) rfl (fun z => p424811 s z)
  have w1 := s.far 2 (-19) rfl rfl
  exact s.noAP 2 (-19) (-40) (-61) rfl rfl rfl w1 w0 h0

private theorem p424871 {t : Int → Nat} (s : Inputs t) : t (-11) < t (-17) → False := by
  intro h0
  have w0 := s.flip (-5) (-11) rfl (fun z => p424813 s z)
  have w1 := s.far 1 (-5) rfl rfl
  exact s.noAP 1 (-5) (-11) (-17) rfl rfl rfl w1 w0 h0

private theorem p424874 {t : Int → Nat} (s : Inputs t) : t (-6) < t 3 → False := by
  intro h0
  have w0 := s.flip 12 21 rfl (fun z => p424852 s z)
  have w1 := s.far 3 12 rfl rfl
  exact s.noAP (-6) 3 12 21 rfl rfl rfl h0 w1 w0

private theorem p424876 {t : Int → Nat} (s : Inputs t) : t 9 < t 15 → False := by
  intro h0
  have w0 := s.flip 15 21 rfl (fun z => p424853 s z)
  have w1 := s.flip 3 9 rfl (fun z => p424549 s z)
  exact s.noAP 3 9 15 21 rfl rfl rfl w1 h0 w0

private theorem p424891 {t : Int → Nat} (s : Inputs t) : t 6 < t (-4) → False := by
  intro h0
  have w0 := s.flip 15 6 rfl (fun z => p424857 s z)
  have w1 := s.far (-4) 15 rfl rfl
  exact cycle h0 w1 w0

private theorem p424892 {t : Int → Nat} (s : Inputs t) : t 6 < t 4 → False := by
  intro h0
  have w0 := s.flip 15 6 rfl (fun z => p424857 s z)
  have w1 := s.far 4 15 rfl rfl
  exact cycle h0 w1 w0

private theorem p424896 {t : Int → Nat} (s : Inputs t) : t 31 < t 15 → False := by
  intro h0
  have w0 := s.flip 15 6 rfl (fun z => p424857 s z)
  have w1 := s.far 6 31 rfl rfl
  exact cycle w0 w1 h0

private theorem p424915 {t : Int → Nat} (s : Inputs t) : t 37 < t 17 → False := by
  intro h0
  have w0 := s.flip 17 8 rfl (fun z => p424863 s z)
  have w1 := s.far 8 37 rfl rfl
  exact cycle w0 w1 h0

private theorem p424931 {t : Int → Nat} (s : Inputs t) : t (-40) < t (-16) → False := by
  intro h0
  have w0 := s.flip (-61) (-40) rfl (fun z => p424869 s z)
  have w1 := s.far (-16) (-61) rfl rfl
  exact cycle w0 h0 w1

private theorem p424932 {t : Int → Nat} (s : Inputs t) : t (-40) < t (-15) → False := by
  intro h0
  have w0 := s.flip (-61) (-40) rfl (fun z => p424869 s z)
  have w1 := s.far (-15) (-61) rfl rfl
  exact cycle w0 h0 w1

private theorem p424955 {t : Int → Nat} (s : Inputs t) : t (-49) < t (-17) → False := by
  intro h0
  have w0 := s.flip (-17) (-11) rfl (fun z => p424871 s z)
  have w1 := s.far (-11) (-49) rfl rfl
  exact cycle h0 w0 w1

private theorem p424960 {t : Int → Nat} (s : Inputs t) : t (-44) < t (-17) → False := by
  intro h0
  have w0 := s.flip (-17) (-11) rfl (fun z => p424871 s z)
  have w1 := s.far (-11) (-44) rfl rfl
  exact cycle h0 w0 w1

private theorem p424962 {t : Int → Nat} (s : Inputs t) : t (-42) < t (-17) → False := by
  intro h0
  have w0 := s.flip (-17) (-11) rfl (fun z => p424871 s z)
  have w1 := s.far (-11) (-42) rfl rfl
  exact cycle h0 w0 w1

private theorem p424988 {t : Int → Nat} (s : Inputs t) : t 9 < t 4 → False := by
  intro h0
  have w0 := s.flip 15 9 rfl (fun z => p424876 s z)
  have w1 := s.far 4 15 rfl rfl
  exact cycle h0 w1 w0

private theorem p424989 {t : Int → Nat} (s : Inputs t) : t 2 < t 4 → False := by
  intro h0
  have w0 := s.flip 4 6 rfl (fun z => p424892 s z)
  exact s.noAP 0 2 4 6 rfl rfl rfl (s.start 2 rfl) h0 w0

private theorem p424993 {t : Int → Nat} (s : Inputs t) : t 31 < t 47 → False := by
  intro h0
  have w0 := s.flip 15 31 rfl (fun z => p424896 s z)
  exact p424295 s w0 h0

private theorem p425001 {t : Int → Nat} (s : Inputs t) : t 37 < t 57 → False := by
  intro h0
  have w0 := s.flip 17 37 rfl (fun z => p424915 s z)
  exact p424267 s w0 h0

private theorem p425010 {t : Int → Nat} (s : Inputs t) : t 25 < t 17 → False := by
  intro h0
  have w0 := s.flip 17 8 rfl (fun z => p424863 s z)
  have w1 := s.flip 8 25 rfl (fun z => p424747 s z)
  exact cycle w0 w1 h0

private theorem p425021 {t : Int → Nat} (s : Inputs t) : t 9 < t 14 → False := by
  intro h0
  have w0 := s.flip 4 9 rfl (fun z => p424988 s z)
  exact p424284 s w0 h0

private theorem p425023 {t : Int → Nat} (s : Inputs t) : t (-12) < t 4 → False := by
  intro h0
  have w0 := s.flip 4 2 rfl (fun z => p424989 s z)
  exact p424144 s w0 h0

private theorem p425026 {t : Int → Nat} (s : Inputs t) : t 7 < t 4 → False := by
  intro h0
  have w0 := s.flip 4 2 rfl (fun z => p424989 s z)
  have w1 := s.far 2 7 rfl rfl
  exact cycle w0 w1 h0

private theorem p425027 {t : Int → Nat} (s : Inputs t) : t 12 < t 4 → False := by
  intro h0
  have w0 := s.flip 4 2 rfl (fun z => p424989 s z)
  have w1 := s.far 2 12 rfl rfl
  exact cycle w0 w1 h0

private theorem p425047 {t : Int → Nat} (s : Inputs t) : t 31 < t 12 → False := by
  intro h0
  have w0 := s.flip 47 31 rfl (fun z => p424993 s z)
  have w1 := s.far 12 47 rfl rfl
  exact cycle h0 w1 w0

private theorem p425086 {t : Int → Nat} (s : Inputs t) : t 37 < t 16 → False := by
  intro h0
  have w0 := s.flip 57 37 rfl (fun z => p425001 s z)
  have w1 := s.far 16 57 rfl rfl
  exact cycle h0 w1 w0

private theorem p425097 {t : Int → Nat} (s : Inputs t) : t 9 < t 17 → False := by
  intro h0
  have w0 := s.flip 17 25 rfl (fun z => p425010 s z)
  exact p424306 s h0 w0

private theorem p425144 {t : Int → Nat} (s : Inputs t) : t (-24) < t 14 → False := by
  intro h0
  have w0 := s.flip 14 9 rfl (fun z => p425021 s z)
  have w1 := s.flip 9 (-24) rfl (fun z => p424709 s z)
  exact cycle w1 h0 w0

private theorem p425147 {t : Int → Nat} (s : Inputs t) : t 24 < t 14 → False := by
  intro h0
  have w0 := s.flip 14 9 rfl (fun z => p425021 s z)
  have w1 := s.flip 9 24 rfl (fun z => p424716 s z)
  exact cycle w0 w1 h0

private theorem p425158 {t : Int → Nat} (s : Inputs t) : t (-2) < t 1 → False := by
  intro h0
  have w0 := s.flip 4 7 rfl (fun z => p425026 s z)
  have w1 := s.far 1 4 rfl rfl
  exact s.noAP (-2) 1 4 7 rfl rfl rfl h0 w1 w0

private theorem p425171 {t : Int → Nat} (s : Inputs t) : t 20 < t 12 → False := by
  intro h0
  have w0 := s.flip 12 31 rfl (fun z => p425047 s z)
  have w1 := s.flip 31 20 rfl (fun z => p424482 s z)
  exact cycle h0 w0 w1

private theorem p425192 {t : Int → Nat} (s : Inputs t) : t 25 < t 16 → False := by
  intro h0
  have w0 := s.flip 16 37 rfl (fun z => p425086 s z)
  have w1 := s.flip 37 25 rfl (fun z => p424697 s z)
  exact cycle h0 w0 w1

private theorem p425208 {t : Int → Nat} (s : Inputs t) : t 26 < t 16 → False := by
  intro h0
  have w0 := s.flip 16 37 rfl (fun z => p425086 s z)
  have w1 := s.flip 37 26 rfl (fun z => p424862 s z)
  exact cycle h0 w0 w1

private theorem p425265 {t : Int → Nat} (s : Inputs t) : t (-25) < t 17 → False := by
  intro h0
  have w0 := s.flip 17 9 rfl (fun z => p425097 s z)
  have w1 := s.flip 9 (-25) rfl (fun z => p424708 s z)
  exact cycle w1 h0 w0

private theorem p425279 {t : Int → Nat} (s : Inputs t) : t (-6) < t 4 → False := by
  intro h0
  have w0 := s.flip 14 24 rfl (fun z => p425147 s z)
  have w1 := s.far 4 14 rfl rfl
  exact s.noAP (-6) 4 14 24 rfl rfl rfl h0 w1 w0

private theorem p425304 {t : Int → Nat} (s : Inputs t) : t (-4) < t 4 → False := by
  intro h0
  have w0 := s.flip 12 20 rfl (fun z => p425171 s z)
  have w1 := s.flip 4 12 rfl (fun z => p425027 s z)
  exact s.noAP (-4) 4 12 20 rfl rfl rfl h0 w1 w0

private theorem p425311 {t : Int → Nat} (s : Inputs t) : t 7 < t 16 → False := by
  intro h0
  have w0 := s.flip 16 25 rfl (fun z => p425192 s z)
  exact p424270 s h0 w0

private theorem p425315 {t : Int → Nat} (s : Inputs t) : t 6 < t 16 → False := by
  intro h0
  have w0 := s.flip 16 26 rfl (fun z => p425208 s z)
  have w1 := s.flip (-4) 6 rfl (fun z => p424891 s z)
  exact s.noAP (-4) 6 16 26 rfl rfl rfl w1 h0 w0

private theorem p425354 {t : Int → Nat} (s : Inputs t) : t (-23) < t 16 → False := by
  intro h0
  have w0 := s.flip 16 6 rfl (fun z => p425315 s z)
  exact p423576 s w0 h0

private theorem p425360 {t : Int → Nat} (s : Inputs t) : t (-4) < t (-2) → False := by
  intro h0
  have w0 := s.far (-2) (-12) rfl rfl
  have w1 := s.far (-2) (-8) rfl rfl
  have w2 := s.far (-2) (-7) rfl rfl
  have w3 := s.flip 4 (-4) rfl (fun z => p425304 s z)
  have w4 := s.far (-1) (-4) rfl rfl
  have w5 := s.far (-5) (-20) rfl rfl
  have w6 := s.far (-7) (-25) rfl rfl
  have w7 := s.flip 5 (-10) rfl (fun z => p424522 s z)
  have w8 := s.flip 1 (-2) rfl (fun z => p425158 s z)
  have w9 := s.flip (-15) (-40) rfl (fun z => p424932 s z)
  have w10 := s.far (-2) (-15) rfl rfl
  have w11 := s.flip 5 (-5) rfl (fun z => p424859 s z)
  have w12 := Nat.lt_trans h0 w0
  have w13 := Nat.lt_trans h0 w1
  have w14 := Nat.lt_trans h0 w2
  have w15 := s.flip (-20) (-12) rfl (fun z => s.noAP 4 (-4) (-12) (-20) rfl rfl rfl w3 w12 z)
  have w16 := s.flip (-12) (-8) rfl (fun z => s.noAP 0 (-4) (-8) (-12) rfl rfl rfl (s.start (-4) rfl) w13 z)
  have w17 := s.flip (-10) (-7) rfl (fun z => s.noAP (-1) (-4) (-7) (-10) rfl rfl rfl w4 w14 z)
  have w18 := Nat.lt_trans w5 w15
  have w19 := Nat.lt_trans w17 w6
  have w20 := Nat.lt_trans w18 w16
  have w21 := s.flip (-40) (-25) rfl (fun z => s.noAP 5 (-10) (-25) (-40) rfl rfl rfl w7 w19 z)
  have w22 := s.flip (-5) (-2) rfl (fun z => s.noAP 1 (-2) (-5) (-8) rfl rfl rfl w8 z w20)
  have w23 := Nat.lt_trans w9 w21
  have w24 := Nat.lt_trans w22 w10
  exact s.noAP 5 (-5) (-15) (-25) rfl rfl rfl w11 w24 w23

private theorem p425398 {t : Int → Nat} (s : Inputs t) : t 27 < t 16 → False := by
  intro h0
  have w0 := s.flip 16 7 rfl (fun z => p425311 s z)
  have w1 := s.far 7 27 rfl rfl
  exact cycle w0 w1 h0

private theorem p425429 {t : Int → Nat} (s : Inputs t) : t (-4) < t (-6) → False := by
  intro h0
  have w0 := s.flip (-2) (-4) rfl (fun z => p425360 s z)
  exact s.noAP 0 (-2) (-4) (-6) rfl rfl rfl (s.start (-2) rfl) w0 h0

private theorem p425435 {t : Int → Nat} (s : Inputs t) : t (-6) < t 5 → False := by
  intro h0
  have w0 := s.flip 16 27 rfl (fun z => p425398 s z)
  have w1 := s.flip 5 16 rfl (fun z => p424536 s z)
  exact s.noAP (-6) 5 16 27 rfl rfl rfl h0 w1 w0

private theorem p425450 {t : Int → Nat} (s : Inputs t) : t (-17) < t (-6) → False := by
  intro h0
  have w0 := s.flip (-6) (-4) rfl (fun z => p425429 s z)
  have w1 := s.far (-4) (-17) rfl rfl
  exact cycle h0 w0 w1

private theorem p425451 {t : Int → Nat} (s : Inputs t) : t (-16) < t (-6) → False := by
  intro h0
  have w0 := s.flip (-6) (-4) rfl (fun z => p425429 s z)
  have w1 := s.far (-4) (-16) rfl rfl
  exact cycle h0 w0 w1

private theorem p425452 {t : Int → Nat} (s : Inputs t) : t (-15) < t (-6) → False := by
  intro h0
  have w0 := s.flip (-6) (-4) rfl (fun z => p425429 s z)
  have w1 := s.far (-4) (-15) rfl rfl
  exact cycle h0 w0 w1

private theorem p425491 {t : Int → Nat} (s : Inputs t) : t (-17) < t (-28) → False := by
  intro h0
  have w0 := s.flip (-6) (-17) rfl (fun z => p425450 s z)
  have w1 := s.flip 5 (-6) rfl (fun z => p425435 s z)
  exact s.noAP 5 (-6) (-17) (-28) rfl rfl rfl w1 w0 h0

private theorem p425492 {t : Int → Nat} (s : Inputs t) : t (-16) < t (-26) → False := by
  intro h0
  have w0 := s.flip (-6) (-16) rfl (fun z => p425451 s z)
  have w1 := s.flip 4 (-6) rfl (fun z => p425279 s z)
  exact s.noAP 4 (-6) (-16) (-26) rfl rfl rfl w1 w0 h0

private theorem p425493 {t : Int → Nat} (s : Inputs t) : t (-15) < t (-24) → False := by
  intro h0
  have w0 := s.flip (-6) (-15) rfl (fun z => p425452 s z)
  have w1 := s.flip 3 (-6) rfl (fun z => p424874 s z)
  exact s.noAP 3 (-6) (-15) (-24) rfl rfl rfl w1 w0 h0

private theorem p425627 {t : Int → Nat} (s : Inputs t) : t (-49) < t (-28) → False := by
  intro h0
  have w0 := s.flip (-28) (-17) rfl (fun z => p425491 s z)
  have w1 := s.flip (-17) (-49) rfl (fun z => p424955 s z)
  exact cycle h0 w0 w1

private theorem p425632 {t : Int → Nat} (s : Inputs t) : t (-44) < t (-28) → False := by
  intro h0
  have w0 := s.flip (-28) (-17) rfl (fun z => p425491 s z)
  have w1 := s.flip (-17) (-44) rfl (fun z => p424960 s z)
  exact cycle h0 w0 w1

private theorem p425634 {t : Int → Nat} (s : Inputs t) : t (-42) < t (-28) → False := by
  intro h0
  have w0 := s.flip (-28) (-17) rfl (fun z => p425491 s z)
  have w1 := s.flip (-17) (-42) rfl (fun z => p424962 s z)
  exact cycle h0 w0 w1

private theorem p425683 {t : Int → Nat} (s : Inputs t) : t (-16) < t (-7) → False := by
  intro h0
  have w0 := s.flip (-26) (-16) rfl (fun z => p425492 s z)
  have w1 := s.far (-7) (-26) rfl rfl
  exact cycle w0 h0 w1

private theorem p425750 {t : Int → Nat} (s : Inputs t) : t (-15) < t 14 → False := by
  intro h0
  have w0 := s.flip (-24) (-15) rfl (fun z => p425493 s z)
  have w1 := s.flip 14 (-24) rfl (fun z => p425144 s z)
  exact cycle w0 h0 w1

private theorem p425925 {t : Int → Nat} (s : Inputs t) : t 14 < t (-7) → False := by
  intro h0
  have w0 := s.flip (-28) (-49) rfl (fun z => p425627 s z)
  have w1 := s.far (-7) (-28) rfl rfl
  exact s.noAP 14 (-7) (-28) (-49) rfl rfl rfl h0 w1 w0

private theorem p425927 {t : Int → Nat} (s : Inputs t) : t (-12) < t (-28) → False := by
  intro h0
  have w0 := s.flip (-28) (-44) rfl (fun z => p425632 s z)
  have w1 := s.flip 4 (-12) rfl (fun z => p425023 s z)
  exact s.noAP 4 (-12) (-28) (-44) rfl rfl rfl w1 h0 w0

private theorem p425929 {t : Int → Nat} (s : Inputs t) : t (-14) < t (-28) → False := by
  intro h0
  have w0 := s.flip (-28) (-42) rfl (fun z => p425634 s z)
  exact s.noAP 0 (-14) (-28) (-42) rfl rfl rfl (s.start (-14) rfl) h0 w0

private theorem p425930 {t : Int → Nat} (s : Inputs t) : t (-16) < t (-25) → False := by
  intro h0
  have w0 := s.flip (-7) (-16) rfl (fun z => p425683 s z)
  have w1 := s.far 2 (-7) rfl rfl
  exact s.noAP 2 (-7) (-16) (-25) rfl rfl rfl w1 w0 h0

private theorem p425979 {t : Int → Nat} (s : Inputs t) : t (-15) < t (-7) → False := by
  intro h0
  have w0 := s.flip 14 (-15) rfl (fun z => p425750 s z)
  have w1 := s.flip (-7) 14 rfl (fun z => p425925 s z)
  exact cycle h0 w1 w0

private theorem p426116 {t : Int → Nat} (s : Inputs t) : t (-12) < t (-8) → False := by
  intro h0
  have w0 := s.flip (-28) (-12) rfl (fun z => p425927 s z)
  have w1 := s.far (-8) (-28) rfl rfl
  exact cycle w0 h0 w1

private theorem p426151 {t : Int → Nat} (s : Inputs t) : t (-14) < t (-7) → False := by
  intro h0
  have w0 := s.flip (-28) (-14) rfl (fun z => p425929 s z)
  have w1 := s.far (-7) (-28) rfl rfl
  exact cycle w0 h0 w1

private theorem p426191 {t : Int → Nat} (s : Inputs t) : t (-40) < t (-25) → False := by
  intro h0
  have w0 := s.flip (-25) (-16) rfl (fun z => p425930 s z)
  have w1 := s.flip (-16) (-40) rfl (fun z => p424931 s z)
  exact cycle h0 w0 w1

private theorem p426240 {t : Int → Nat} (s : Inputs t) : t (-15) < t (-23) → False := by
  intro h0
  have w0 := s.flip (-7) (-15) rfl (fun z => p425979 s z)
  have w1 := s.far 1 (-7) rfl rfl
  exact s.noAP 1 (-7) (-15) (-23) rfl rfl rfl w1 w0 h0

private theorem p426284 {t : Int → Nat} (s : Inputs t) : t (-4) < t (-8) → False := by
  intro h0
  have w0 := s.flip (-8) (-12) rfl (fun z => p426116 s z)
  exact s.noAP 0 (-4) (-8) (-12) rfl rfl rfl (s.start (-4) rfl) h0 w0

private theorem p426294 {t : Int → Nat} (s : Inputs t) : t (-14) < t (-21) → False := by
  intro h0
  have w0 := s.flip (-7) (-14) rfl (fun z => p426151 s z)
  exact s.noAP 0 (-7) (-14) (-21) rfl rfl rfl (s.start (-7) rfl) w0 h0

private theorem p426296 {t : Int → Nat} (s : Inputs t) : t (-10) < t (-25) → False := by
  intro h0
  have w0 := s.flip (-25) (-40) rfl (fun z => p426191 s z)
  have w1 := s.flip 5 (-10) rfl (fun z => p424522 s z)
  exact s.noAP 5 (-10) (-25) (-40) rfl rfl rfl w1 h0 w0

private theorem p426307 {t : Int → Nat} (s : Inputs t) : t (-64) < t (-23) → False := by
  intro h0
  have w0 := s.flip (-23) (-15) rfl (fun z => p426240 s z)
  have w1 := s.far (-15) (-64) rfl rfl
  exact cycle h0 w0 w1

private theorem p426449 {t : Int → Nat} (s : Inputs t) : t (-21) < t (-8) → False := by
  intro h0
  have w0 := s.flip (-8) (-4) rfl (fun z => p426284 s z)
  have w1 := s.far (-4) (-21) rfl rfl
  exact cycle h0 w0 w1

private theorem p426563 {t : Int → Nat} (s : Inputs t) : t (-59) < t (-21) → False := by
  intro h0
  have w0 := s.flip (-21) (-14) rfl (fun z => p426294 s z)
  have w1 := s.far (-14) (-59) rfl rfl
  exact cycle h0 w0 w1

private theorem p426639 {t : Int → Nat} (s : Inputs t) : t (-10) < t 17 → False := by
  intro h0
  have w0 := s.flip (-25) (-10) rfl (fun z => p426296 s z)
  have w1 := s.flip 17 (-25) rfl (fun z => p425265 s z)
  exact cycle w0 h0 w1

private theorem p426856 {t : Int → Nat} (s : Inputs t) : t (-21) < t (-34) → False := by
  intro h0
  have w0 := s.flip (-8) (-21) rfl (fun z => p426449 s z)
  have w1 := s.flip 5 (-8) rfl (fun z => p424524 s z)
  exact s.noAP 5 (-8) (-21) (-34) rfl rfl rfl w1 w0 h0

private theorem p426915 {t : Int → Nat} (s : Inputs t) : t (-37) < t (-64) → False := by
  intro h0
  have w0 := s.flip 17 (-10) rfl (fun z => p426639 s z)
  have w1 := s.far (-10) (-37) rfl rfl
  exact s.noAP 17 (-10) (-37) (-64) rfl rfl rfl w0 w1 h0

private theorem p426959 {t : Int → Nat} (s : Inputs t) : t (-59) < t (-34) → False := by
  intro h0
  have w0 := s.flip (-34) (-21) rfl (fun z => p426856 s z)
  have w1 := s.flip (-21) (-59) rfl (fun z => p426563 s z)
  exact cycle h0 w0 w1

private theorem p427264 {t : Int → Nat} (s : Inputs t) : t (-37) < t (-23) → False := by
  intro h0
  have w0 := s.flip (-64) (-37) rfl (fun z => p426915 s z)
  have w1 := s.flip (-23) (-64) rfl (fun z => p426307 s z)
  exact cycle w0 h0 w1

private theorem p427383 {t : Int → Nat} (s : Inputs t) : t 16 < t (-9) → False := by
  intro h0
  have w0 := s.flip (-34) (-59) rfl (fun z => p426959 s z)
  have w1 := s.far (-9) (-34) rfl rfl
  exact s.noAP 16 (-9) (-34) (-59) rfl rfl rfl h0 w1 w0

private theorem p427500 {t : Int → Nat} (s : Inputs t) : t (-9) < t (-23) → False := by
  intro h0
  have w0 := s.flip (-23) (-37) rfl (fun z => p427264 s z)
  have w1 := s.flip 5 (-9) rfl (fun z => p424523 s z)
  exact s.noAP 5 (-9) (-23) (-37) rfl rfl rfl w1 h0 w0

theorem finite_obstruction (t : Int → Nat)
    (inj : ∀ a b, t a = t b → a=b) (avoid : Avoids t)
    (base : ∀ a : Int, a ≠ 0 → t 0 < t a)
    (jump : ∀ a b : Int, a ≠ 0 → (a.natAbs ≤ 64 ∧ b.natAbs ≤ 64 ∧ 7*a.natAbs ≤ 2*b.natAbs) → t a < t b) : False := by
  have s : Inputs t := ⟨inj, avoid, base, jump⟩
  have w0 := s.flip (-23) (-9) rfl (fun z => p427500 s z)
  have w1 := s.flip (-9) 16 rfl (fun z => p427383 s z)
  have w2 := s.flip 16 (-23) rfl (fun z => p425354 s z)
  exact cycle w0 w1 w2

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

/-- The obstruction occurs at every sufficiently large scale at each fixed center. -/
theorem every_large_scale (t : Int → Nat)
    (inj : ∀ a b, t a = t b → a=b) (avoid : Avoids t) (s : Int) :
    ∃ R : Nat, ∀ k : Int, R < k.natAbs →
      ∃ a b : Int, a ≠ 0 ∧ b ≠ 0 ∧ a.natAbs ≤ 64 ∧ b.natAbs ≤ 64 ∧
        7*a.natAbs ≤ 2*b.natAbs ∧ t (s + b*k) < t (s + a*k) := by
  obtain ⟨R,hR⟩ := escape t inj (t s)
  refine ⟨R+s.natAbs, ?_⟩
  intro k hk
  have nk : k ≠ 0 := by omega
  have big (a : Int) (ha : a ≠ 0) : R < (s + a*k).natAbs := by
    have h : k.natAbs ≤ (a*k).natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (show 0 < a.natAbs by omega)
    omega
  have separate (a b : Int) (eq : s + a*k = s + b*k) : a = b :=
    Int.eq_of_mul_eq_mul_right nk (by omega)
  let u : Int → Nat := fun a => t (s+a*k)
  apply Classical.byContradiction
  intro bad
  apply finite_obstruction u
  · exact fun a b e => separate a b (inj _ _ e)
  · intro a b c d hab hbc ne
    apply avoid (s+a*k) (s+b*k) (s+c*k) (s+d*k)
    · have g : a*k+c*k = 2*(b*k) := by rw [← Int.add_mul, hab, Int.mul_assoc]
      omega
    · have g : b*k+d*k = 2*(c*k) := by rw [← Int.add_mul, hbc, Int.mul_assoc]
      omega
    · exact fun e => ne (separate _ _ e)
  · intro a ha
    change t (s+0*k) < t (s+a*k)
    rw [Int.zero_mul, Int.add_zero]
    have := big a ha
    have h := hR (s+a*k)
    omega
  · intro a b ha h
    obtain ⟨hu,hv,hw⟩ := h
    have ne : a ≠ b := by intro e; rw [← e] at hw; omega
    have hb : b ≠ 0 := by omega
    have neq : u a ≠ u b := fun e => ne (separate _ _ (inj _ _ e))
    have nlt : ¬ u b < u a := fun e => bad ⟨a,b,ha,hb,hu,hv,hw,e⟩
    omega

theorem radial_inversion (t : Int → Nat)
    (inj : ∀ a b, t a = t b → a=b) (avoid : Avoids t) (N : Nat) :
    ∃ x y : Int, N < x.natAbs ∧ 7*x.natAbs ≤ 2*y.natAbs ∧ t y < t x := by
  obtain ⟨R,hR⟩ := every_large_scale t inj avoid 0
  let k : Int := ↑(R+N+1)
  obtain ⟨a,b,ha,_,_,_,h,e⟩ := hR k (by unfold k; omega)
  rw [Int.zero_add, Int.zero_add] at e
  refine ⟨a*k,b*k,?_,?_,e⟩
  · rw [Int.natAbs_mul]
    have g := Nat.le_mul_of_pos_left k.natAbs (show 0 < a.natAbs by omega)
    have : N < k.natAbs := by unfold k; omega
    omega
  · rw [Int.natAbs_mul, Int.natAbs_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h

#print axioms finite_obstruction
#print axioms every_large_scale
#print axioms radial_inversion
end Erdos195.RadialSeven
