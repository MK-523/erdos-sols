import Endpoint

namespace E552.Gap

def FermatLiftLaw : Prop :=
  ∀ {p : Nat}, Prime p → p % 2 = 1 → ∀ a : Nat, p^(a+1) ∣ 2^((p-1)*p^a)-1

def SmallDivisorLaw : Prop :=
  ∀ {x r : Nat}, x % 2 = 1 → 1 < x → (¬ 2^(r+1) ∣ x-1) →
    ∃ p : Nat, Prime p ∧ p%2 = 1 ∧ p ∣ x ∧ ¬ 2^(r+1) ∣ p-1

private theorem strip {n r : Nat} (h : ¬ 2^(r+1) ∣ n) :
    ∃ u : Nat, u%2 = 1 ∧ n ∣ 2^r * u := by
  induction r generalizing n with
  | zero =>
    have odd : n%2 = 1 := by
      have t : ¬ 2 ∣ n := by simpa using h
      rw [Nat.dvd_iff_mod_eq_zero] at t
      omega
    exact ⟨n,odd,by simp⟩
  | succ r ih =>
    rcases Nat.mod_two_eq_zero_or_one n with e | o
    · obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero e
      have hh : ¬ 2^(r+1) ∣ m := by
        intro hc
        apply h
        rw [Nat.pow_succ 2 (r+1),Nat.mul_comm (2^(r+1))]
        exact Nat.mul_dvd_mul_left 2 hc
      obtain ⟨u,hu,hd⟩ := ih hh
      refine ⟨u,hu,?_⟩
      rw [Nat.pow_succ,Nat.mul_comm (2^r),Nat.mul_assoc]
      exact Nat.mul_dvd_mul_left _ hd
    · exact ⟨n,o,Nat.dvd_mul_left _ _⟩

private theorem prime_base {p q e : Nat} (hp : Prime p) (hq : Prime q)
    (h : p ∣ q^e) : p = q := by
  suffices t : p ∣ q by
    obtain ⟨m, hm⟩ := t
    rcases hq.2 p m ⟨1,by simpa using hm.symm⟩ with hqp | hqm
    · exact Nat.dvd_antisymm ⟨m,hm⟩ hqp
    · have hp2 := hp.1
      have hq2 := hq.1
      have hmpos : m > 0 := by
        apply Nat.pos_of_ne_zero
        intro he
        rw [he,Nat.mul_zero] at hm
        omega
      have t := Nat.le_of_dvd hmpos hqm
      have v := Nat.mul_le_mul_right m hp2
      omega
  induction e with
  | zero =>
    rw [Nat.pow_zero,Nat.dvd_one] at h
    have := hp.1
    omega
  | succ e ih =>
    rw [Nat.pow_succ] at h
    exact (hp.2 _ _ h).elim ih id

private theorem larger_bad {p x y : Nat} (hp : Prime p) (hx : 1 < x)
    (div : p ∣ x) (large : x < y) (same : p^(x+1) ∣ y-x) :
    ¬ IsPrimePower y := by
  have dv : p ∣ p^(x+1) := by
    rw [Nat.pow_succ]
    exact Nat.dvd_mul_left _ _
  have py := (Nat.dvd_sub_iff_left (Nat.le_of_lt large) div).mp (Nat.dvd_trans dv same)
  rintro ⟨q,e,hq,eq⟩
  have qp := prime_base hp hq (eq ▸ py : p ∣ q^e)
  subst q
  have hp2 := hp.1
  have h1 : x < p^(x+1) := by
    have := Nat.lt_pow_self (n := x+1) (a := p) hp2
    omega
  have h2 := Nat.le_of_dvd (show 0 < y-x by omega) same
  have h3 : x+1 ≤ e := by
    apply Classical.byContradiction
    intro hl
    have := Nat.pow_lt_pow_right hp2 (show e < x+1 by omega)
    omega
  have py' : p^(x+1) ∣ y := by rw [eq]; exact Nat.pow_dvd_pow _ h3
  have hx' := (Nat.dvd_sub_iff_right (Nat.le_of_lt large) py').mp same
  have := Nat.le_of_dvd (show 0 < x by omega) hx'
  omega

def size (r : Nat) : Nat := 2^(2^r)

private theorem sz_inc {r r' : Nat} (h : r < r') : size r < size r' :=
  Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) h)

private theorem sz_even (r : Nat) : size r % 2 = 0 := pow_even (Nat.two_pow_pos _)

private theorem sz_div (r : Nat) : 2^(r+1) ∣ size r :=
  Nat.pow_dvd_pow 2 Nat.lt_two_pow_self

private theorem window_period (lift : FermatLiftLaw) (small : SmallDivisorLaw)
    {i r : Nat} (lt : i+1 < 2^r) (io : i%2 = 1) :
    ∃ v : Nat, v > 0 ∧ ∀ n : Nat, n > 0 →
      ¬ IsPrimePower (size (r+v*n)-i) := by
  let x := size r-i
  have st : 2^r ≤ size r :=
    Nat.pow_le_pow_right (by decide) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hx : 1 < x := by dsimp [x]; omega
  have xo : x%2 = 1 := by
    have := sz_even r
    dsimp [x]
    omega
  have bad : ¬ 2^(r+1) ∣ x-1 := by
    intro h
    have t := Nat.dvd_sub (sz_div r) h
    rw [show size r - (x-1) = i+1 by dsimp [x]; omega] at t
    have t' := Nat.le_of_dvd (by omega : 0 < i+1) t
    rw [Nat.pow_succ] at t'
    omega
  obtain ⟨p,hp,po,div,hl⟩ := small xo hx bad
  obtain ⟨u,uo,hu⟩ := strip hl
  have mo : u * p^x % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod p x 2, po, Nat.one_pow, uo]
  have mb : 1 < u*p^x := by
    have hpow := Nat.lt_pow_self (n := x) hp.1
    have hm := Nat.mul_le_mul_right (p^x) (show 1 ≤ u by omega)
    rw [Nat.one_mul] at hm
    omega
  obtain ⟨v,hv,hperiod⟩ := odd_period mo mb
  refine ⟨v,hv,?_⟩
  intro n hn
  have inc := sz_inc (show r < r+v*n from Nat.lt_add_of_pos_right (Nat.mul_pos hv hn))
  apply larger_bad hp hx div (by dsimp [x]; omega)
  rw [show size (r+v*n)-i-x = size (r+v*n)-size r by dsimp [x]; omega]
  have dvd : (p-1)*p^x ∣ 2^(r+v*n) - 2^r := by
    rw [Nat.pow_add, show 2^r * 2^(v*n) - 2^r = 2^r * (2^(v*n)-1) by
      rw [Nat.mul_sub,Nat.mul_one]]
    have h := Nat.mul_dvd_mul_right hu (p^x)
    rw [Nat.mul_assoc] at h
    exact Nat.dvd_trans h (Nat.mul_dvd_mul_left _ (period_mul hperiod n))
  obtain ⟨t,ht⟩ := dvd
  have mon := Nat.pow_le_pow_right (n:=2) (by decide) (show r ≤ r+v*n by omega)
  have hdiff : 2^(r+v*n) = 2^r + ((p-1)*p^x)*t := by omega
  unfold size
  rw [hdiff,Nat.pow_add 2 (2^r),show
    2^2^r * 2^((p-1)*p^x*t) - 2^2^r = 2^2^r * (2^((p-1)*p^x*t) - 1)
    by rw [Nat.mul_sub,Nat.mul_one]]
  exact Nat.dvd_mul_left_of_dvd (period_mul (lift hp po x) t) _

private theorem even_prior {r i : Nat} (lt : i+1 < 2^r) (pos : 0 < i)
    (ev : i%2 = 0) : ¬ IsPrimePower (size r-i) := by
  have h0 := sz_even r
  have l : 2^r ≤ 2^(2^r-1) :=
    Nat.pow_le_pow_right (by decide) (by have := Nat.lt_two_pow_self (n:=r); omega)
  have h : size r = 2^(2^r-1+1) := by
    unfold size
    rw [Nat.sub_add_cancel (Nat.two_pow_pos r)]
  have w : size r = 2^(2^r-1)*2 := h.trans (Nat.pow_succ 2 (2^r-1))
  exact even_bad (r := 2^r-1) (by omega) (by omega) (by omega)

theorem large_progression (lift : FermatLiftLaw) (small : SmallDivisorLaw)
    (c L : Nat) : ∃ r t : Nat, L < r ∧ 0 < t ∧
    ∀ n i : Nat, 0 < i → i ≤ c → ¬ IsPrimePower (size (r+t*n)-i) := by
  induction c generalizing L with
  | zero => exact ⟨L+1,1,by omega,by decide,fun _ _ h l => by omega⟩
  | succ c ih =>
    obtain ⟨r,t,hr,ht,prior⟩ := ih (L+c+2)
    have lt : c+1+1 < 2^r := by have := Nat.lt_two_pow_self (n := r); omega
    rcases Nat.mod_two_eq_zero_or_one (c+1) with e | o
    · refine ⟨r,t,by omega,ht,?_⟩
      intro n i hp hc
      by_cases h : i ≤ c
      · exact prior n i hp h
      · have hm := Nat.pow_le_pow_right (n := 2) (by decide) (show r ≤ r+t*n by omega)
        exact even_prior (by omega) hp (by omega)
    · obtain ⟨v,hv,vd⟩ := window_period lift small lt o
      refine ⟨r+t*v,t*v,by omega,Nat.mul_pos ht hv,?_⟩
      intro n i hp hc
      rw [Nat.add_assoc, Nat.add_comm (t*v), ← Nat.mul_succ]
      by_cases h : i ≤ c
      · rw [Nat.mul_assoc]
        exact prior _ i hp h
      · rw [show i = c+1 by omega,Nat.mul_comm t v, Nat.mul_assoc]
        exact vd (t*(n+1)) (Nat.mul_pos ht (by omega))

end E552.Gap
