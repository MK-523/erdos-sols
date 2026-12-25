import PureValGeo
import PureDef

/-! Read the exponent of two in a positive integer by fixed arithmetic. -/
namespace E1189.Pure
set_option maxHeartbeats 1500000

private theorem exponent_le {a : ℕ} (ha : 0 < a) : padicValNat 2 a ≤ a :=
  Nat.lt_two_pow_self.le.trans (Nat.le_of_dvd ha pow_padicValNat_dvd)

theorem measured_pow {a : ℕ} (ha : 0 < a) : measured a (2^a) = 2^(padicValNat 2 a) := by
  obtain ⟨u,e⟩ := (show 2^(padicValNat 2 a) ∣ a from pow_padicValNat_dvd)
  have no : ¬ 2 ∣ u := by
    intro h
    apply pow_succ_padicValNat_not_dvd (p:=2) ha.ne'
    exact dvd_trans (show 2^(padicValNat 2 a+1) ∣ 2^(padicValNat 2 a)*u from by
      rw [pow_succ]
      exact Nat.mul_dvd_mul_left _ h) (dvd_of_eq e.symm)
  exact measured_fact ha (Nat.two_pow_pos _) e (Nat.pow_dvd_pow _ (exponent_le ha))
    ((Nat.prime_two.coprime_iff_not_dvd.mpr no).symm.pow_right _)

private theorem linear (m n : ℕ) : (m+1)^n ≡ n*m+1 [MOD m^2] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    have e : (n*m+1)*(m+1) = n*m^2 + ((n+1)*m+1) := by ring
    rw [pow_succ]
    apply (ih.mul_right (m+1)).trans
    rw [e]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (m^2) n)).add_right _
      |>.trans (by rw [zero_add])

def rawVal (a : ℕ) :=
  let m := 2^(a+2)-1
  measured a (2^a) ^ (a+2) % (m^2) / m

theorem rawVal_spec {a : ℕ} (ha : 0 < a) : rawVal a = padicValNat 2 a := by
  let m := 2^(a+2)-1
  let v := padicValNat 2 a
  have e : 2^(a+2) = m+1 := (Nat.sub_add_cancel (Nat.two_pow_pos _)).symm
  have big : a+2 < 2^(a+2) := Nat.lt_two_pow_self
  have vl : v ≤ a := exponent_le ha
  have sm : v*m+1 < m^2 := by
    have u := Nat.mul_le_mul_right m (show v+1 ≤ m by omega)
    rw [Nat.succ_mul] at u
    rw [pow_two]
    omega
  change measured a (2^a) ^ (a+2) % (m^2) / m = _
  rw [measured_pow ha,←pow_mul,mul_comm,pow_mul,e,
    show (m+1)^v % (m^2) = (v*m+1) % (m^2) from linear m v,
    Nat.mod_eq_of_lt sm,add_comm,Nat.add_mul_div_right _ _ (show 0<m by omega),
    Nat.div_eq_of_lt (by omega : 1 < m),zero_add]

def valuation (a : ℕ) := rawVal (a+0^a)

theorem valuation_spec (a : ℕ) : valuation a = padicValNat 2 a := by
  by_cases h : a = 0
  · subst a
    simp [valuation,rawVal_spec (a:=1) Nat.one_pos]
  rw [valuation,zero_pow h,add_zero,rawVal_spec (Nat.pos_of_ne_zero h)]

theorem ar_val {f : ℕ → ℕ} (hf : Arith f) : Arith (fun k => padicValNat 2 (f k)) := by
  simp only [←valuation_spec]
  have a := hf.add ((Arith.lit 0).pow hf)
  have X := a.add (Arith.lit 2)
  have b := (Arith.lit 2).pow a
  have t := X.pow b
  have g := ((((t.pow a).sub (Arith.lit 1)).div (t.sub (Arith.lit 1))).mod
    ((X.pow a).sub (Arith.lit 1))).mod X
  have m := ((Arith.lit 2).pow X).sub (Arith.lit 1)
  exact ((g.pow X).mod (m.pow (Arith.lit 2))).div m

#print axioms ar_val
end E1189.Pure
