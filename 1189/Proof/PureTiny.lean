import PureDef

/-! An optional reduction of the arithmetic vocabulary.
Use just the input, truncated subtraction, floor division,
and binary exponentiation with fixed base 2. -/
namespace E1189.Pure

inductive Tiny : (ℕ → ℕ) → Prop
  | var : Tiny (fun k => k)
  | sub {f g : ℕ → ℕ} : Tiny f → Tiny g → Tiny (fun k => f k - g k)
  | div {f g : ℕ → ℕ} : Tiny f → Tiny g → Tiny (fun k => f k / g k)
  | exp {f : ℕ → ℕ} : Tiny f → Tiny (fun k => 2 ^ f k)

namespace Tiny
set_option maxHeartbeats 1800000
variable {f g : ℕ → ℕ}

theorem lit (n : ℕ) : Tiny (fun _ => n) := by
  have z : Tiny (fun _ => 0) := by simpa only [Nat.sub_self] using sub var var
  have o : Tiny (fun _ => 1) := by simpa only [pow_zero] using exp z
  induction n with
  | zero => exact z
  | succ n ih =>
    have e : 2^n - (2^n - n - 1) = n+1 := by
      have := Nat.lt_two_pow_self (n:=n)
      omega
    simpa only [e] using sub (exp ih) (sub (sub (exp ih) ih) o)

theorem upper (hf : Tiny f) (hg : Tiny g) (vg : ∀ k, k ≤ g k) :
    ∃ v, Tiny v ∧ (∀ k, f k ≤ v k) ∧ ∀ k, g k ≤ v k := by
  induction hf with
  | var => exact ⟨g,hg,vg,fun _ => le_rfl⟩
  | sub _ _ ih _ =>
    obtain ⟨v,h,l,r⟩ := ih
    exact ⟨v,h,fun k => (Nat.sub_le _ _).trans (l k),r⟩
  | div _ _ ih _ =>
    obtain ⟨v,h,l,r⟩ := ih
    exact ⟨v,h,fun k => (Nat.div_le_self _ _).trans (l k),r⟩
  | exp _ ih =>
    obtain ⟨v,h,l,r⟩ := ih
    exact ⟨_,exp h,fun k => Nat.pow_le_pow_right (by decide) (l k),
      fun k => (r k).trans Nat.lt_two_pow_self.le⟩

theorem add (hf : Tiny f) (hg : Tiny g) : Tiny (fun k => f k + g k) := by
  obtain ⟨w,hw,gw,idw⟩ := upper hg var (fun _ => le_rfl)
  obtain ⟨v,hv,fv,wv⟩ := upper hf hw idw
  have e (k : ℕ) : 2^(2^v k) - (2^(2^v k) - f k - g k) = f k + g k := by
    have a := Nat.lt_two_pow_self (n:=v k)
    have b := Nat.pow_le_pow_right (by decide : 0<2) a
    rw [pow_succ] at b
    have := fv k
    have := (gw k).trans (wv k)
    omega
  simpa only [e] using sub (exp (exp hv)) (sub (sub (exp (exp hv)) hf) hg)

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

theorem mul (hf : Tiny f) (hg : Tiny g) : Tiny (fun k => f k * g k) := by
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
  simpa only [aux] using div big (div (div big hf) hg)

theorem rem (hf : Tiny f) (hg : Tiny g) : Tiny (fun k => f k % g k) := by
  simp only [Nat.mod_eq_sub_div_mul]
  exact sub hf (mul (div hf hg) hg)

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

theorem pow (hf : Tiny f) (hg : Tiny g) : Tiny (fun k => f k ^ g k) := by
  have hs : Tiny (fun k => scale (f k) (g k)) := add (add (mul hf hg) hf) (lit 1)
  simpa only [exponent] using rem (exp (mul hs hg)) (sub (exp hs) hf)

theorem of_arith (h : Arith f) : Tiny f := by
  induction h with
  | var => exact var
  | lit n => exact lit n
  | add _ _ a b => exact add a b
  | sub _ _ a b => exact sub a b
  | mul _ _ a b => exact mul a b
  | div _ _ a b => exact div a b
  | pow _ _ a b => exact pow a b
  | mod _ _ a b => exact rem a b

end Tiny

#print axioms Tiny.of_arith
end E1189.Pure
