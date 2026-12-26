import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The 32 alternatives in Case 3 of the 0.4155 argument

Validation status (2026-12-25). Lean 4.33.1 checked the integer theorem
'verified' below, with only propext reported by the axiom check. The local
executor disconnected during the full replay. The subsequent real-variable
lemmas and theorem 'short_impossible' await a clean build. This file does
not derive the initial inequalities from planar geometry.

The normalized variables in the note are multiplied by N = 10^6 throughout
this file. Thus every displayed quadratic is in units of N². The two weights
lam and mu are integers in units of 1/10000. The eight tangent parameters
are already in units of 1/N.

The certificate uses elementary integer arithmetic, followed by rational
inequalities over the reals. Keeping P - 6u fixed makes the weighted
quadratic concave in u. It therefore suffices to complete squares at the
two endpoints. No floating point calculations enter the proof.
-/

namespace Erdos982.Short

set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

structure Mode where
  v : Bool
  d : Bool
  r : Bool
  q : Bool
  i : Bool

structure Params where
  lam : ℤ
  mu : ℤ
  p : ℤ
  q : ℤ
  t : ℤ
  s : ℤ
  k : ℤ
  l : ℤ
  d : ℤ
  e : ℤ

def table (m : Mode) : Params :=
  if m.v then ⟨25904,64307,37800,21700,15500,17000,40800,60200,50300,34400⟩
  else if m.i then ⟨22268,58764,30400,18800,11300,36600,52500,52500,39400,23400⟩
  else if !m.d then ⟨33364,91629,40200,17500,13500,44100,50800,50700,44800,44700⟩
  else if !m.q then ⟨27663,64855,40900,13900,14300,47100,50400,50700,46600,33900⟩
  else ⟨27618,71412,37900,14300,12000,46100,51300,51400,46300,32300⟩

structure Aff where
  c : ℤ
  u : ℤ
  h : ℤ
  p : ℤ
  a : ℤ
  b : ℤ
  r : ℤ

def plus (x y : Aff) : Aff :=
  ⟨x.c+y.c, x.u+y.u, x.h+y.h, x.p+y.p, x.a+y.a, x.b+y.b, x.r+y.r⟩

def pick {α : Type} (f : Bool) (x y : α) : α := if f then y else x

/-- Four times each of the affine arguments of the supporting lines. -/
def v₁ : Aff := ⟨-484820, 3, 0, 0, 1, 0,-1⟩
def v₂ : Aff := ⟨-631640, 4, 0, 0, 2, 0, 0⟩
def d₁ : Aff := ⟨0, 2, 0,-1,-1, 0, 2⟩
def d₂ : Aff := ⟨338000, 2, 0,-2,-2, 0, 2⟩
def r₁ : Aff := ⟨2331852,-4,-3, 0, 0,-1, 0⟩
def r₂ : Aff := ⟨2669852,-4,-4, 0, 0,-2, 0⟩
def q₁ : Aff := ⟨0, 2, 1,-2, 0, 1,-2⟩
def q₂ : Aff := ⟨338000, 2, 0,-2, 0, 2,-2⟩
def i₁ : Aff := ⟨0, 2, 0,-1,-1, 0, 2⟩
def i₂ : Aff := ⟨2338000, 0,-4,-2,-2, 0, 4⟩

/-- For x encoding four times a tangent argument, this represents
80 w (2 y (x/4) - y²) when f = 40 w. -/
def line (f y : ℤ) (x : Aff) : Aff :=
  ⟨f*y*(x.c-2*y), f*y*x.u, f*y*x.h, f*y*x.p, f*y*x.a, f*y*x.b, f*y*x.r⟩

def base (t : Params) : Aff :=
  ⟨80*(-158359750000*10000 - 129798750000*(t.lam+t.mu) + t.mu*582963^2),
   80*(338000*10000-2*t.mu*582963), t.mu*(80*415500-120*582963),
   80*415500*(10000+t.lam), 0, -40*582963*t.mu, 0⟩

def xpart (m : Mode) (t : Params) : Aff :=
  plus (plus (line (40*t.lam) t.k v₁) (line (80*t.lam) t.l (pick m.v v₁ v₂)))
       (plus (line (40*t.lam) t.d d₁) (line (80*t.lam) t.e (pick m.d d₁ d₂)))

def ypart (m : Mode) (t : Params) : Aff :=
  plus (plus (line (80*t.mu) t.p (pick m.r r₁ r₂)) (line (40*t.mu) t.q q₁))
       (plus (line (80*t.mu) t.t (pick m.q q₁ q₂)) (line (20*t.mu) t.s (pick m.i i₁ i₂)))

def linear (m : Mode) (t : Params) : Aff := plus (base t) (plus (xpart m t) (ypart m t))

def fixU (t : Params) (f : Aff) (U : ℤ) : Aff :=
  ⟨f.c + f.u*U + (3200000+80*t.mu)*U^2, 0, f.h + 120*t.mu*U,
   f.p - 4000000*U, f.a, f.b + 40*t.mu*U, f.r⟩

def ceilCost (z d : ℤ) : ℤ := z/d + 1

def cost (t : Params) (f : Aff) : ℤ :=
  ceilCost (96*f.h^2 + (5*f.b-3*f.h)^2) (9600*t.mu) +
  ceilCost (f.p^2) (80*(40000-t.lam)) +
  ceilCost (f.a^2) (240*t.lam) +
  ceilCost (f.r^2) 520000

def valid (m : Mode) : Prop :=
  let t := table m
  let f := linear m t
  let l := fixU t f 230500
  let r := fixU t f 242410
  0 < t.mu ∧ 0 < t.lam ∧ t.lam < 40000 ∧ 100000+t.mu ≤ 9*t.lam ∧
  cost t l < l.c ∧ cost t r < r.c

instance (m : Mode) : Decidable (valid m) := by unfold valid; infer_instance

theorem verified (m : Mode) : valid m := by
  rcases m with ⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> decide +kernel

#print axioms verified

noncomputable section

def eval (f : Aff) (u H P a b r : ℝ) : ℝ :=
  f.c + f.u*u + f.h*H + f.p*P + f.a*a + f.b*b + f.r*r

def quad (t : Params) (H P a b r : ℝ) : ℝ :=
  t.mu*((5*H+3*b)^2 + 96*b^2) +
  20*(40000-(t.lam : ℝ))*P^2 + 60*(t.lam : ℝ)*a^2 + 130000*r^2

def form (t : Params) (f : Aff) (u H P a b r : ℝ) : ℝ :=
  eval f u H P a b r + quad t H P a b r +
  (3200000+80*(t.mu : ℝ))*u^2 - 4000000*u*P + t.mu*u*(120*H+40*b)

theorem cost_bound (z : ℤ) {d : ℤ} (hd : 0 < d) :
    z ≤ d * ceilCost z d := by
  unfold ceilCost
  linarith only [Int.ediv_mul_add_emod z d, Int.emod_lt_of_pos z hd]

theorem square_bound {A B C : ℝ} (x : ℝ) (hA : 0 < A)
    (h : B^2 ≤ 4*A*C) : 0 ≤ A*x^2 + B*x + C := by
  by_contra! hn
  linarith only [mul_neg_of_pos_of_neg hA hn, sq_nonneg (2*A*x+B),h]

theorem two_square_bound {μ h b C : ℝ} (H y : ℝ) (hμ : 0 < μ)
    (hc : 96*h^2+(5*b-3*h)^2 ≤ 9600*μ*C) :
    0 ≤ μ*((5*H+3*y)^2 + 96*y^2) + h*H + b*y + C := by
  by_contra! hn
  linarith only [mul_neg_of_pos_of_neg hμ hn, hc, sq_nonneg (10*μ*(5*H+3*y)+h),
    sq_nonneg (960*μ*y+5*b-3*h)]


private theorem cast_le {x y : ℤ} (h : x ≤ y) : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast h
private theorem cast_lt {x y : ℤ} (h : x < y) : (x : ℝ) < (y : ℝ) := by exact_mod_cast h

theorem endpoint_raw (t : Params) (f : Aff) (H P a b r : ℝ)
    (hμ : 0 < t.mu) (hlam : 0 < t.lam) (hlam' : t.lam < 40000)
    (hc : cost t f < f.c) :
    0 < eval f 0 H P a b r + quad t H P a b r := by
  have hμr : 0 < (t.mu : ℝ) := by exact_mod_cast hμ
  have hlamr : 0 < (t.lam : ℝ) := by exact_mod_cast hlam
  have hlamr' : (t.lam : ℝ) < 40000 := by exact_mod_cast hlam'
  have hb := cost_bound (96*f.h^2 + (5*f.b-3*f.h)^2) (show (0:ℤ) < 9600*t.mu by linarith)
  have hp := cost_bound (f.p^2) (show (0:ℤ) < 80*(40000-t.lam) by linarith)
  have ha := cost_bound (f.a^2) (show (0:ℤ) < 240*t.lam by linarith)
  have hr := cost_bound (f.r^2) (show (0:ℤ) < 520000 by norm_num)
  have cb := cast_le hb
  have cp := cast_le hp
  have ca := cast_le ha
  have cr := cast_le hr
  have cc := cast_lt hc
  unfold cost at cc
  push_cast at cb cp ca cr cc
  have bs := two_square_bound H b hμr cb
  have ps := square_bound (A := 20*(40000-(t.lam : ℝ))) (B := (f.p : ℝ))
    (C := (ceilCost (f.p^2) (80*(40000-t.lam)) : ℝ)) P (by linarith) (by linarith only [cp])
  have as' := square_bound (A := 60*(t.lam : ℝ)) (B := (f.a : ℝ))
    (C := (ceilCost (f.a^2) (240*t.lam) : ℝ)) a (by linarith) (by linarith only [ca])
  have rs := square_bound (A := 130000) (B := (f.r : ℝ))
    (C := (ceilCost (f.r^2) 520000 : ℝ)) r (by norm_num) (by linarith only [cr])
  unfold eval quad
  linarith only [cc,bs,ps,as',rs]

theorem endpoint (t : Params) (f : Aff) (U : ℤ) (H P a b r : ℝ)
    (hμ : 0 < t.mu) (hlam : 0 < t.lam) (hlam' : t.lam < 40000)
    (hc : cost t (fixU t f U) < (fixU t f U).c) :
    0 < form t f U H P a b r := by
  have heq : form t f U H P a b r = eval (fixU t f U) 0 H P a b r + quad t H P a b r := by
    simp only [form,eval,fixU]
    push_cast
    ring
  rw [heq]
  exact endpoint_raw t (fixU t f U) H P a b r hμ hlam hlam' hc

/-- A concave quadratic on an interval is bounded below by an endpoint. -/
theorem concave_min {A B C l v u : ℝ} (hA : A ≤ 0) (hl : l ≤ u) (hv : u ≤ v)
    (h₁ : 0 < A*l^2+B*l+C) (h₂ : 0 < A*v^2+B*v+C) :
    0 < A*u^2+B*u+C := by
  rcases le_total 0 (2*A*u+B) with h|h
  · have hd : 0 ≤ A*(u+l)+B := by
      linarith only [h,mul_nonpos_of_nonpos_of_nonneg hA (sub_nonneg.mpr hl)]
    linarith only [h₁,mul_nonneg (sub_nonneg.mpr hl) hd]
  · have hd : A*(v+u)+B ≤ 0 := by
      linarith only [h,mul_nonpos_of_nonpos_of_nonneg hA (sub_nonneg.mpr hv)]
    linarith only [h₂,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv) hd]

theorem positive (m : Mode) (u H P a b r : ℝ) (hl : 230500 ≤ u) (hh : u ≤ 242410) :
    0 < form (table m) (linear m (table m)) u H P a b r := by
  let t := table m
  let f := linear m t
  let P₀ := P - 6*u
  let A : ℝ := 80*(100000 + (t.mu : ℝ) - 9*(t.lam : ℝ))
  let B : ℝ := f.u + 6*(f.p : ℝ) + 240*(40000-(t.lam : ℝ))*P₀ -
               4000000*P₀ + t.mu*(120*H+40*b)
  let C := form t f 0 H P₀ a b r
  have expand (v : ℝ) : form t f v H (P₀+6*v) a b r = A*v^2+B*v+C := by
    unfold A B C form eval quad
    ring
  have ok : 0 < t.mu ∧ 0 < t.lam ∧ t.lam < 40000 ∧ 100000+t.mu ≤ 9*t.lam ∧
      cost t (fixU t f 230500) < (fixU t f 230500).c ∧
      cost t (fixU t f 242410) < (fixU t f 242410).c := verified m
  obtain ⟨hμ,hlam,hlam',hs,cl,ch⟩ := ok
  have slope : 100000 + (t.mu : ℝ) ≤ 9*(t.lam : ℝ) := by exact_mod_cast hs
  have hlo := endpoint t f 230500 H (P₀+6*230500) a b r hμ hlam hlam' cl
  have hhi := endpoint t f 242410 H (P₀+6*242410) a b r hμ hlam hlam' ch
  push_cast at hlo hhi
  rw [expand] at hlo hhi
  have final := concave_min (A := A) (by unfold A; linarith only [slope]) hl hh hlo hhi
  rw [← expand, show P₀ + 6*u = P by unfold P₀; ring] at final
  exact final

#print axioms positive

/-- Unpacking the integer linear forms into scaled real inequalities. -/
theorem eval_plus (x y : Aff) (u H P a b r : ℝ) :
    eval (plus x y) u H P a b r = eval x u H P a b r + eval y u H P a b r := by
  simp only [eval,plus]
  push_cast
  ring

def T (v : ℝ) (p : ℤ) : ℝ := 2*(p:ℝ)*v - (p:ℝ)^2

def arg (x : Aff) (u H P a b r : ℝ) : ℝ := eval x u H P a b r / 4

theorem eval_line (f y : ℤ) (x : Aff) (u H P a b r : ℝ) :
    eval (line f y x) u H P a b r = 2*(f:ℝ)*T (arg x u H P a b r) y := by
  simp only [line,T,arg,eval]
  push_cast
  ring

/-- True chooses the second entry of a minimum. -/
def smaller (x y : ℝ) : Bool := if y < x then true else false

def branch (u H P a b r : ℝ) : Mode :=
  let g := fun f => arg f u H P a b r
  ⟨smaller (g v₁) (g v₂), smaller (g d₁) (g d₂), smaller (g r₁) (g r₂),
    smaller (g q₁) (g q₂), smaller (g i₁) (g i₂)⟩

theorem pick_arg (x y : Aff) (u H P a b r : ℝ) :
    arg (pick (smaller (arg x u H P a b r) (arg y u H P a b r)) x y) u H P a b r =
      min (arg x u H P a b r) (arg y u H P a b r) := by
  by_cases h : arg y u H P a b r < arg x u H P a b r
  · simp [smaller,pick,h,min_eq_right h.le]
  · simp [smaller,pick,h,min_eq_left (le_of_not_gt h)]

def D (y : ℝ) : ℝ := (584500-y/2)^2 + 4*(84500:ℝ)^2 - (1000000-y)^2/2

/-- Left side of (9) multiplied by N². -/
def C (u P r : ℝ) : ℝ :=
  -158359750000 + 753500*u + (415500-3*u)*(P-u) + (P-u)^2 + 13*r^2/80

/-- Left side of (10) multiplied by N². -/
def X (t : Params) (u H P a b r : ℝ) : ℝ :=
  let g := fun f => arg f u H P a b r
  D P + 3*a^2/4 + T (g v₁) t.k + 2*T (min (g v₁) (g v₂)) t.l +
    T (g d₁) t.d + 2*T (min (g d₁) (g d₂)) t.e

/-- Left side of (11) multiplied by N². -/
def Y (t : Params) (u H P a b r : ℝ) : ℝ :=
  let g := fun f => arg f u H P a b r
  D H + 5*b^2/4 + (g r₁)^2 + 2*T (min (g r₁) (g r₂)) t.p +
    T (g q₁) t.q + 2*T (min (g q₁) (g q₂)) t.t + T (min (g i₁) (g i₂)) t.s/2

theorem r₁_eq (u H P a b r : ℝ) :
    arg r₁ u H P a b r = (H-b)/4 - (u+H+417037-1000000) := by
  simp only [arg,eval,r₁]
  push_cast
  ring

theorem base_identity (t : Params) (u H P a b r : ℝ) :
    form t (base t) u H P a b r =
      80 * (10000*C u P r + (t.lam:ℝ)*(D P + 3*a^2/4) +
        (t.mu:ℝ)*(D H + 5*b^2/4 + (arg r₁ u H P a b r)^2)) := by
  rw [r₁_eq]
  simp only [form,eval,base,quad,C,D]
  push_cast
  ring

theorem weighted_identity (t : Params) (u H P a b r : ℝ) :
    form t (linear (branch u H P a b r) t) u H P a b r =
    80 * (10000*C u P r + (t.lam:ℝ)*X t u H P a b r + (t.mu:ℝ)*Y t u H P a b r) := by
  have id : form t (linear (branch u H P a b r) t) u H P a b r =
      form t (base t) u H P a b r +
        eval (xpart (branch u H P a b r) t) u H P a b r +
        eval (ypart (branch u H P a b r) t) u H P a b r := by
    simp only [form,linear,eval_plus]
    ring
  rw [id,base_identity]
  simp only [xpart,ypart,eval_plus,eval_line,branch,pick_arg,X,Y]
  push_cast
  ring

/-- The real inequalities (9)–(11) are inconsistent even on the closed
interval 0.2305 ≤ u/N ≤ 0.24241. The other real variables are unrestricted. -/
theorem short_impossible (u H P a b r : ℝ) (hl : 230500 ≤ u) (hh : u ≤ 242410)
    (hC : C u P r ≤ 0)
    (hX : X (table (branch u H P a b r)) u H P a b r ≤ 0)
    (hY : Y (table (branch u H P a b r)) u H P a b r ≤ 0) : False := by
  have h := positive (branch u H P a b r) u H P a b r hl hh
  rw [weighted_identity] at h
  have ok := verified (branch u H P a b r)
  unfold valid at ok
  have hμ := cast_lt ok.1
  have hlam := cast_lt ok.2.1
  rw [Int.cast_zero] at hμ hlam
  linarith only [h,hC,mul_nonpos_of_nonneg_of_nonpos hlam.le hX,
    mul_nonpos_of_nonneg_of_nonpos hμ.le hY]

#print axioms short_impossible

end

end Erdos982.Short
