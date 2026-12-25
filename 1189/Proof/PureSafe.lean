import PureTiny

/-! Eliminate even the dependence on the convention for division by zero. -/
namespace E1189.Pure

inductive Safe : (ℕ → ℕ) → Prop
  | var : Safe (fun k => k)
  | sub {f g : ℕ → ℕ} : Safe f → Safe g → Safe (fun k => f k - g k)
  | div {f g : ℕ → ℕ} : Safe f → Safe g → (∀ k, 0 < g k) → Safe (fun k => f k / g k)
  | exp {f : ℕ → ℕ} : Safe f → Safe (fun k => 2 ^ f k)

namespace Safe
set_option maxHeartbeats 1800000
variable {f g : ℕ → ℕ}

theorem lit (n : ℕ) : Safe (fun _ => n) := by
  have z : Safe (fun _ => 0) := by simpa only [Nat.sub_self] using sub var var
  have o : Safe (fun _ => 1) := by simpa only [pow_zero] using exp z
  induction n with
  | zero => exact z
  | succ n ih =>
    have e : 2^n - (2^n - n - 1) = n+1 := by
      have := Nat.lt_two_pow_self (n:=n)
      omega
    simpa only [e] using sub (exp ih) (sub (sub (exp ih) ih) o)

theorem upper (hf : Safe f) (hg : Safe g) (vg : ∀ k, k ≤ g k) :
    ∃ v, Safe v ∧ (∀ k, f k ≤ v k) ∧ ∀ k, g k ≤ v k := by
  induction hf with
  | var => exact ⟨g,hg,vg,fun _ => le_rfl⟩
  | sub _ _ ih _ =>
    obtain ⟨v,h,l,r⟩ := ih
    exact ⟨v,h,fun k => (Nat.sub_le _ _).trans (l k),r⟩
  | div _ _ _ ih _ =>
    obtain ⟨v,h,l,r⟩ := ih
    exact ⟨v,h,fun k => (Nat.div_le_self _ _).trans (l k),r⟩
  | exp _ ih =>
    obtain ⟨v,h,l,r⟩ := ih
    exact ⟨_,exp h,fun k => Nat.pow_le_pow_right (by decide) (l k),
      fun k => (r k).trans Nat.lt_two_pow_self.le⟩

/-- At a zero divisor replace it by a number greater than the dividend.
The inner divisor is always a power of two. -/
theorem replace_divisor (hf : Safe f) (hg : Safe g) : Safe (fun k => f k / g k) := by
  obtain ⟨w,hw,gw,idw⟩ := upper hg var (fun _ => le_rfl)
  obtain ⟨v,hv,fv,wv⟩ := upper hf hw idw
  let A (k : ℕ) := 2^(2^v k)
  have big (k : ℕ) : v k + v k < A k := by
    have a := Nat.lt_two_pow_self (n:=v k)
    have b := Nat.pow_le_pow_right (by decide : 0<2) a
    rw [pow_succ] at b
    unfold A
    omega
  let d (k : ℕ) := A k - (A k / 2^(1-g k) - g k)
  have ha : Safe A := exp (exp hv)
  have hd : Safe d :=
    sub ha (sub (div ha (exp (sub (lit 1) hg)) (fun _ => Nat.two_pow_pos _)) hg)
  have ok (k : ℕ) : 0 < d k ∧ f k / d k = f k / g k := by
    have h := big k
    have x := fv k
    have y := (gw k).trans (wv k)
    unfold d
    by_cases z : g k = 0
    · rw [z,Nat.sub_zero,pow_one,Nat.div_zero]
      exact ⟨by omega,Nat.div_eq_of_lt (by omega)⟩
    rw [show 1-g k=0 by omega,pow_zero,Nat.div_one,
      show A k - (A k - g k) = g k by omega]
    exact ⟨by omega,rfl⟩
  have eq : (fun k => f k / d k) = (fun k => f k / g k) := funext (fun k => (ok k).2)
  exact eq ▸ div hf hd (fun k => (ok k).1)

theorem of_tiny (h : Tiny f) : Safe f := by
  induction h with
  | var => exact var
  | sub _ _ a b => exact sub a b
  | div _ _ a b => exact replace_divisor a b
  | exp _ a => exact exp a

theorem of_arith (h : Arith f) : Safe f := of_tiny (Tiny.of_arith h)

end Safe

#print axioms Safe.of_arith
end E1189.Pure
