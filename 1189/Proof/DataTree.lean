import DataExpr
/-! # A constructive translation to a three-operation expression tree

Each intermediate result contains the tree, its semantics and a bound on its
value. The bound depends on the syntax alone. It lets the compiler implement
ordinary addition and protect every divisor, even in intermediate expressions. -/

namespace E1189.Build
open E1189.Pure

set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

namespace Core

def tower : ℕ → Tree
  | 0 => .input
  | n+1 => .exp (tower n)

theorem tower_ok (n : ℕ) : (tower n).valid := by
  induction n with
  | zero => trivial
  | succ _ h => exact h

theorem tower_mono {n m : ℕ} (h : n ≤ m) (k : ℕ) : (tower n).eval k ≤ (tower m).eval k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans Nat.lt_two_pow_self.le

structure Code (f : ℕ → ℕ) where
  t : Tree
  ok : t.valid
  eval : t.eval = f
  rank : ℕ
  bound : ∀ k, f k ≤ (tower rank).eval k
  ceiling : Tree
  cached : ceiling = tower rank

variable {f g : ℕ → ℕ}

def var : Code (fun k => k) := ⟨.input, trivial, rfl, 0, fun _ => le_rfl,.input,rfl⟩

def sub (a : Code f) (b : Code g) : Code (fun k => f k - g k) :=
  ⟨.sub a.t b.t, ⟨a.ok,b.ok⟩, by funext k; simp only [Tree.eval,a.eval,b.eval],
    a.rank, fun k => (Nat.sub_le _ _).trans (a.bound k),a.ceiling,a.cached⟩

def exp (a : Code f) : Code (fun k => 2 ^ f k) :=
  ⟨.exp a.t, a.ok, by funext k; simp only [Tree.eval,a.eval],
    a.rank+1, fun k => Nat.pow_le_pow_right (by decide) (a.bound k),
    .exp a.ceiling,by rw [a.cached]; rfl⟩

def quot (a : Code f) (b : Code g) (p : ∀ k, 0 < g k) : Code (fun k => f k / g k) :=
  ⟨.div a.t b.t, ⟨a.ok,b.ok,by rw [b.eval]; exact p⟩,
    by funext k; simp only [Tree.eval,a.eval,b.eval],
    a.rank, fun k => (Nat.div_le_self _ _).trans (a.bound k),a.ceiling,a.cached⟩

/-- Use the stored ceiling from the larger operand. This keeps common towers
shared during construction of the expression. -/
def cap (a : Code f) (b : Code g) : Tree :=
  .exp (.exp (if a.rank ≤ b.rank then b.ceiling else a.ceiling))

theorem cap_eq (a : Code f) (b : Code g) :
    cap a b = tower (max a.rank b.rank + 2) := by
  unfold cap
  by_cases h : a.rank ≤ b.rank
  · rw [if_pos h,b.cached,max_eq_right h]; rfl
  rw [if_neg h,a.cached,max_eq_left (le_of_not_ge h)]
  rfl

def big (a : Code f) (b : Code g) : Code (cap a b).eval :=
  ⟨cap a b,by rw [cap_eq]; exact tower_ok _,rfl,max a.rank b.rank + 2,
    by rw [cap_eq]; exact fun _ => le_rfl,cap a b,cap_eq a b⟩

theorem above (a : Code f) (b : Code g) (k : ℕ) :
    f k + f k < (cap a b).eval k ∧ g k + g k < (cap a b).eval k := by
  let v := (tower (max a.rank b.rank)).eval k
  have l : f k ≤ v := (a.bound k).trans (tower_mono (le_max_left ..) k)
  have r : g k ≤ v := (b.bound k).trans (tower_mono (le_max_right ..) k)
  rw [cap_eq]
  change f k + f k < 2^(2^v) ∧ g k + g k < 2^(2^v)
  have h := Nat.lt_two_pow_self (n:=v)
  have hm := Nat.pow_le_pow_right (by decide : 0<2) h
  rw [pow_succ] at hm
  omega

def add (a : Code f) (b : Code g) : Code (fun k => f k + g k) := by
  let c := big a b
  have e (k : ℕ) :
      (cap a b).eval k - ((cap a b).eval k - f k - g k) = f k + g k := by
    obtain ⟨l,r⟩ := above a b k
    omega
  simpa only [e] using sub c (sub (sub c a) b)

def zero : Code (fun _ => 0) := by simpa only [Nat.sub_self] using sub var var
def one : Code (fun _ => 1) := by simpa only [pow_zero] using exp zero

def lit : (n : ℕ) → Code (fun _ => n)
  | 0 => zero
  | n+1 => add (lit n) one

def divide (a : Code f) (b : Code g) : Code (fun k => f k / g k) := by
  let A := (cap a b).eval
  let d (k : ℕ) := A k - (A k / 2^(1-g k) - g k)
  let c := big a b
  let hd : Code d := sub c (sub (quot c (exp (sub one b)) (fun _ => Nat.two_pow_pos _)) b)
  have ok (k : ℕ) : 0 < d k ∧ f k / d k = f k / g k := by
    obtain ⟨l,r⟩ := above a b k
    change f k + f k < A k at l
    change g k + g k < A k at r
    unfold d
    by_cases z : g k = 0
    · rw [z,Nat.sub_zero,pow_one,Nat.div_zero]
      exact ⟨by omega,Nat.div_eq_of_lt (by omega)⟩
    rw [show 1-g k=0 by omega,pow_zero,Nat.div_one,
      show A k - (A k - g k) = g k by omega]
    exact ⟨by omega,rfl⟩
  have eq : (fun k => f k / d k) = (fun k => f k / g k) := funext (fun k => (ok k).2)
  exact eq ▸ quot a hd (fun k => (ok k).1)

private theorem recover {M u : ℕ} (sq : u*u < M) : M / (M / u) = u := by
  by_cases z : u = 0
  · simp [z]
  have p : 0 < u := by omega
  have h := (Nat.le_div_iff_mul_le p).mpr sq.le
  have low := Nat.mod_lt M p
  have eq := Nat.div_add_mod M u
  apply Nat.div_eq_of_lt_le
  · omega
  rw [Nat.succ_mul]
  omega

def mul (hf : Code f) (hg : Code g) : Code (fun k => f k * g k) := by
  have aux (x y : ℕ) : 2^((x+y)+(x+y)) / (2^((x+y)+(x+y)) / x / y) = x*y := by
    rw [Nat.div_div_eq_div_mul]
    have h : x*y < 2^(x+y) := by
      rw [pow_add]
      exact (Nat.mul_le_mul_left x Nat.lt_two_pow_self.le).trans_lt
        (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _))
    apply recover
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ h.le).trans_lt
      (Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _))
  have big := exp (add (add hf hg) (add hf hg))
  simpa only [aux] using divide big (divide (divide big hf) hg)

def rem (hf : Code f) (hg : Code g) : Code (fun k => f k % g k) := by
  simp only [Nat.mod_eq_sub_div_mul]
  exact sub hf (mul (divide hf hg) hg)

private def scale (x y : ℕ) := x*y+x+1

private theorem lower (x y : ℕ) : x^y < 2^(scale x y) - x := by
  have a : x^y ≤ 2^(x*y+x) := by
    refine le_trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le y) ?_
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have b : x < 2^(x*y+x) := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  rw [scale,pow_succ]
  omega

private theorem exponent (x y : ℕ) :
    2^(scale x y * y) % (2^(scale x y)-x) = x^y := by
  have h := lower x y
  have p : x ≤ 2^(scale x y) := by omega
  have r : 2^(scale x y) ≡ x [MOD 2^(scale x y)-x] :=
    ((Nat.modEq_iff_dvd' p).mpr (dvd_refl _)).symm
  rw [pow_mul]
  exact Eq.trans (r.pow y) (Nat.mod_eq_of_lt h)

def pow (hf : Code f) (hg : Code g) : Code (fun k => f k ^ g k) := by
  have hs : Code (fun k => scale (f k) (g k)) := add (add (mul hf hg) hf) (lit 1)
  simpa only [exponent] using rem (exp (mul hs hg)) (sub (exp hs) hf)


def translate : {f : ℕ → ℕ} → Expr f → Code f
  | _, .var => var
  | _, .lit n => lit n
  | _, .add a b => add (translate a) (translate b)
  | _, .sub a b => sub (translate a) (translate b)
  | _, .mul a b => mul (translate a) (translate b)
  | _, .div a b => divide (translate a) (translate b)
  | _, .mod a b => rem (translate a) (translate b)
  | _, .pow a b => pow (translate a) (translate b)

end Core

/-- Construct the tree itself together with its correctness and positivity guarantees. -/
def compile {f : ℕ → ℕ} (h : Expr f) : {t : Tree // t.valid ∧ t.eval = f} :=
  let c := Core.translate h
  ⟨c.t,c.ok,c.eval⟩

#print axioms compile
end E1189.Build

