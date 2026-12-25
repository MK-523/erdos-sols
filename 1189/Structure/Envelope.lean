import Minimum1189

/-! The entropy envelope for products of prime-power heights. Dual prices are
nonnegative real numbers. The original budget charges p−1 per digit, whereas a
short-support matching may only charge p−b. The difference costs at most
b log(n+1)+(b−1)(1+log(n+1)) per modulus in logarithmic units. -/

namespace E1189.Envelope
open Finset
noncomputable section
set_option maxHeartbeats 1600000

def primes (n : ℕ) : Finset ℕ := (range (n+1)).filter Nat.Prime

/-- The profit from raising an exponent from j to j+1. -/
def profit (j : ℕ) : ℝ := Real.log ((j:ℝ)+1+1) - Real.log ((j:ℝ)+1)

def surplus (n p : ℕ) (a : ℝ) : ℝ :=
  ∑ j ∈ range n, max (profit j - a * ↑(p-1)) 0

def price (n r : ℕ) (a : ℝ) : ℝ :=
  a*r + ∑ p ∈ primes n, surplus n p a

/-- Fractional knapsack, in dual form. -/
def value (n r : ℕ) : ℝ := ⨅ a : {a : ℝ // 0 ≤ a}, price n r a.val

def error (n b : ℕ) : ℝ :=
  (b:ℝ) * Real.log ((n:ℝ)+1) + ↑(b-1) * (1+Real.log ((n:ℝ)+1))

theorem profit_bounds (j : ℕ) :
    1 / ((j:ℝ)+1+1) ≤ profit j ∧ profit j ≤ 1 / ((j:ℝ)+1) := by
  let x := (j:ℝ)+1
  have hx : 0 < x := by unfold x; positivity
  have hx' : 0 < x+1 := by positivity
  have c := Real.log_le_sub_one_of_pos (div_pos hx hx')
  have d := Real.log_le_sub_one_of_pos (div_pos hx' hx)
  rw [Real.log_div hx.ne' hx'.ne'] at c
  rw [Real.log_div hx'.ne' hx.ne',add_div,div_self hx.ne'] at d
  have e : x/(x+1)+1/(x+1) = 1 := by rw [← add_div,div_self hx'.ne']
  change 1 / (x+1) ≤ Real.log (x+1) - Real.log x ∧
    Real.log (x+1) - Real.log x ≤ 1/x
  constructor <;> linarith

theorem profits (m : ℕ) : ∑ j ∈ range m, profit j = Real.log ((m:ℝ)+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,profit,Nat.cast_succ]
    ring

theorem surplus_nn (n p : ℕ) (a : ℝ) : 0 ≤ surplus n p a :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem price_nn (n r : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ price n r a :=
  add_nonneg (mul_nonneg ha (Nat.cast_nonneg _))
    (sum_nonneg (fun p _ => surplus_nn n p a))

theorem value_le_price (n r : ℕ) {a : ℝ} (ha : 0 ≤ a) : value n r ≤ price n r a := by
  have hb : BddBelow (Set.range (fun a : {a : ℝ // 0 ≤ a} => price n r a.val)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨a,rfl⟩
    exact price_nn _ _ a.property
  exact ciInf_le hb ⟨a,ha⟩

theorem value_nonneg (n r : ℕ) : 0 ≤ value n r := by
  have : Nonempty {a : ℝ // 0 ≤ a} := ⟨⟨0, le_rfl⟩⟩
  exact le_ciInf (fun a => price_nn _ _ a.property)

theorem value_mono (n : ℕ) : Monotone (value n) := by
  intro r s hs
  have : Nonempty {a : ℝ // 0 ≤ a} := ⟨⟨0, le_rfl⟩⟩
  refine le_ciInf fun a => (value_le_price n r a.property).trans ?_
  unfold price
  exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) a.property) le_rfl

theorem error_ge_zero (n b : ℕ) : 0 ≤ error n b := by
  have hl := Real.log_nonneg (show 1 ≤ (n:ℝ)+1 by simp)
  unfold error
  positivity

private theorem active_cost {a : ℝ} (ha : 0 ≤ a) {d : ℕ} (hd : 0 < d)
    (J : Finset ℕ) (h : ∀ j ∈ J, a * d < profit j) :
    J.card * a ≤ 1 / (d : ℝ) := by
  rcases J.eq_empty_or_nonempty with hz|hne
  · rw [hz,card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨m,hm,hmax⟩ := exists_max_image J id hne
  have sub : J ⊆ range (m+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hmax i hi))
  have hc := card_le_card sub
  rw [card_range] at hc
  have hc' : (J.card:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hc
  have b := (le_div_iff₀ (by positivity : 0 < (m:ℝ)+1)).mp
    ((h _ hm).le.trans (profit_bounds m).2)
  apply (le_div_iff₀ (by positivity : 0 < (d:ℝ))).mpr
  rw [mul_assoc,mul_comm]
  exact (mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ a*d)).trans b

theorem one_prime (n p b h : ℕ) (hh : h ≤ n) (hb : 1 ≤ b) (hp : b < p)
    (a : ℝ) (ha : 0 ≤ a) :
    Real.log ((h:ℝ)+1) ≤ a * ↑((p-b)*h) + surplus n p a +
      ↑(b-1) * (1 / (↑(p-b) : ℝ)) := by
  let J := (range h).filter fun j => a * ↑(p-b) < profit j
  have active := active_cost ha (show 0 < p-b by omega) J
    (fun j hj => (mem_filter.mp hj).2)
  let f := fun j => max (profit j - a * ↑(p-1)) 0
  have hp' : (↑(p-1) : ℝ) = ↑(p-b) + ↑(b-1) := by
    exact_mod_cast (show p-1=p-b+(b-1) by omega)
  have term (j : ℕ) : profit j ≤ a * ↑(p-b) + f j +
      (if a * ↑(p-b) < profit j then ↑(b-1) * a else 0) := by
    split
    · have g : profit j - a * ↑(p-1) ≤ f j := le_max_left _ _
      rw [hp'] at g
      linarith
    · have g : 0 ≤ f j := le_max_right _ _
      linarith
  have hs : ∑ j ∈ range h, f j ≤ surplus n p a :=
    sum_le_sum_of_subset_of_nonneg (range_mono hh) fun _ _ _ => le_max_right _ _
  rw [← profits]
  refine (sum_le_sum (s:=range h) fun j _ => term j).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_mul]
  change (h:ℝ) * (a * ↑(p-b)) + _ + (J.card:ℝ) * (↑(b-1) * a) ≤ _
  have c := mul_le_mul_of_nonneg_left active (Nat.cast_nonneg (α:=ℝ) (b-1))
  linarith only [c,hs]

theorem harmonic_upper (n : ℕ) :
    ∑ j ∈ range n, 1 / ((j:ℝ)+1) ≤ 1 + Real.log ((n:ℝ)+1) := by
  calc
    _ ≤ ∑ j ∈ range (n+1), 1 / ((j:ℝ)+1) :=
      sum_le_sum_of_subset_of_nonneg (range_mono n.le_succ) (fun _ _ _ => by positivity)
    _ = (∑ j ∈ range n, 1 / ((j:ℝ)+1+1)) + 1 := by
      rw [sum_range_succ']
      simp
    _ ≤ _ := by
      rw [← profits, add_comm (1:ℝ)]
      exact add_le_add (sum_le_sum fun j _ => (profit_bounds j).1) le_rfl

private theorem reciprocal_bound (n b : ℕ) (Q : Finset ℕ)
    (hq : ∀ p ∈ Q, b < p ∧ p ≤ n) :
    ∑ p ∈ Q, 1 / (↑(p-b) : ℝ) ≤ 1 + Real.log ((n:ℝ)+1) := by
  let f (p : ℕ) := p-b-1
  have inj : Set.InjOn f Q := by
    intro i hi j hj h
    have := hq _ hi
    have := hq _ hj
    unfold f at h
    omega
  have sub : Q.image f ⊆ range n := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    apply mem_range.mpr
    have := hq _ hp
    unfold f
    omega
  calc
    _ = ∑ j ∈ Q.image f, 1 / ((j:ℝ)+1) := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro p hp
      have he : p-b = f p + 1 := by have := hq p hp; unfold f; omega
      rw [he,Nat.cast_add,Nat.cast_one]
    _ ≤ ∑ j ∈ range n, 1 / ((j:ℝ)+1) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ _ := harmonic_upper n

theorem logs_bound (n b r : ℕ) (P : Finset ℕ) (h : ℕ → ℕ) (hb : 1 ≤ b)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ n) (hh : ∀ p ∈ P, h p ≤ n)
    (hr : ∑ p ∈ P, (p-b)*h p ≤ r) :
    ∑ p ∈ P, Real.log ((h p:ℝ)+1) ≤ value n r + error n b := by
  have : Nonempty {a : ℝ // 0 ≤ a} := ⟨⟨0, le_rfl⟩⟩
  apply sub_le_iff_le_add.mp
  apply le_ciInf
  intro a'
  let a := a'.val
  have ha : 0 ≤ a := a'.property
  let Q := P.filter fun p => b < p
  let R := P.filter fun p => ¬b < p
  have hq : ∀ p ∈ Q, b < p ∧ p ≤ n := by
    intro p hp'
    obtain ⟨h1,h2⟩ := mem_filter.mp hp'
    exact ⟨h2,(hp p h1).2⟩
  have qsub : Q ⊆ P := filter_subset _ _
  have qpr : Q ⊆ primes n := by
    intro p h1
    obtain ⟨u,v⟩ := hp p (qsub h1)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le v),u⟩
  have qcost : ∑ p ∈ Q, a * ↑((p-b)*h p) ≤ a * r := by
    rw [← mul_sum,← Nat.cast_sum]
    apply mul_le_mul_of_nonneg_left _ ha
    exact_mod_cast (sum_le_sum_of_subset_of_nonneg (f:=fun p => (p-b)*h p) qsub
      (fun _ _ _ => Nat.zero_le _)).trans hr
  have qsur : ∑ p ∈ Q, surplus n p a ≤ ∑ p ∈ primes n, surplus n p a :=
    sum_le_sum_of_subset_of_nonneg qpr fun _ _ _ => surplus_nn _ _ _
  have qtotal : ∑ p ∈ Q, Real.log ((h p:ℝ)+1) ≤ price n r a +
      ↑(b-1) * (1+Real.log ((n:ℝ)+1)) := by
    refine (sum_le_sum (s:=Q) fun p hp' => one_prime n p b (h p)
      (hh p (qsub hp')) hb (hq p hp').1 a ha).trans ?_
    rw [sum_add_distrib,sum_add_distrib]
    refine add_le_add (add_le_add qcost qsur) ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (reciprocal_bound n b Q hq) (by positivity)
  have rcard : R.card ≤ b := by
    have sub : R ⊆ Icc 1 b := by
      intro p h1
      obtain ⟨u,v⟩ := mem_filter.mp h1
      have := (hp p u).1.two_le
      exact mem_Icc.mpr (by omega)
    have z := card_le_card sub
    rw [Nat.card_Icc] at z
    omega
  have rtotal : ∑ p ∈ R, Real.log ((h p:ℝ)+1) ≤ (b:ℝ) * Real.log ((n:ℝ)+1) := by
    have step (p) (h1 : p ∈ R) : Real.log ((h p:ℝ)+1) ≤ Real.log ((n:ℝ)+1) :=
      Real.log_le_log (by positivity) (add_le_add
        (by exact_mod_cast hh p (mem_filter.mp h1).1) le_rfl)
    refine (sum_le_sum step).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast rcard) (Real.log_nonneg (by simp))
  rw [← sum_filter_add_sum_filter_not P (fun p => b < p)]
  change (∑ p ∈ Q, Real.log ((h p:ℝ)+1)) + (∑ p ∈ R, Real.log ((h p:ℝ)+1)) -
    error n b ≤ price n r a
  unfold error
  linarith only [qtotal,rtotal]

theorem prefix_bound (n b r : ℕ) (P : Finset ℕ) (h : ℕ → ℕ) (hb : 1 ≤ b)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ n) (hh : ∀ p ∈ P, h p ≤ n)
    (hr : ∑ p ∈ P, (p-b)*h p ≤ r) :
    ((∏ p ∈ P, (h p + 1) : ℕ) : ℝ) ≤ Real.exp (value n r + error n b) := by
  rw [Nat.cast_prod]
  have pos (i : ℕ) (_ : i ∈ P) : (0:ℝ) < ↑(h i+1) := by positivity
  apply (Real.log_le_iff_le_exp (prod_pos pos)).mp
  rw [Real.log_prod (fun i hi => (pos i hi).ne')]
  push_cast
  exact logs_bound n b r P h hb hp hh hr

#print axioms prefix_bound
end
end E1189.Envelope
