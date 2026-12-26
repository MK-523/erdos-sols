import PairSampling

/-! Sample an arbitrary interval of integer ranks by padding a residue ring with
as many whole copies of the interval as fit. A discarded tail accounts for
less than half the ring. No assumption on gaps between primes is needed. -/
noncomputable section
namespace E1189.Sampling
open Finset PairSampling
variable {p : ℕ} [NeZero p]

def times (p t : ℕ) : Finset (ZMod p) :=
  (range t).image (fun i : ℕ => (i : ZMod p))

omit [NeZero p] in
theorem times_card {t : ℕ} (ht : t ≤ p) : (times p t).card = t := by
  unfold times
  rw [card_image_of_injOn,card_range]
  intro i hi j hj he
  simpa only [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le ht),
    ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le ht)] using congrArg ZMod.val he

def pad (p m : ℕ) [NeZero p] (A : Finset ℕ) : Finset (ZMod p) :=
  univ.filter fun z => z.val / m < p / m ∧ z.val % m ∈ A

lemma cells {m p : ℕ} {i j : ℕ} (hi : i < m) (hj : j < p / m) :
    i + m * j < p := by
  calc
    _ < m * (j+1) := by rw [Nat.mul_succ]; omega
    _ ≤ m * (p / m) := Nat.mul_le_mul_left _ hj
    _ ≤ _ := Nat.mul_div_le p m

theorem pad_card {m : ℕ} {A : Finset ℕ} (hm : 0 < m) (ha : A ⊆ range m) :
    (pad p m A).card = A.card * (p / m) := by
  let f := fun x : ℕ × ℕ => ((x.1 + m*x.2 : ℕ) : ZMod p)
  have inv (x : ℕ × ℕ) (hx : x ∈ A ×ˢ range (p/m)) :
      ((f x).val % m, (f x).val / m) = x := by
    have hi := mem_range.mp (ha (mem_product.mp hx).1)
    have hj := mem_range.mp (mem_product.mp hx).2
    simp only [f,ZMod.val_natCast_of_lt (cells hi hj),
      Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hm,
      Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi,zero_add]
  have eq : pad p m A = (A ×ˢ range (p/m)).image f := by
    ext z
    simp only [pad,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨hj,hi⟩
      refine ⟨(z.val % m,z.val / m),mem_product.mpr ⟨hi,mem_range.mpr hj⟩,?_⟩
      simp only [f,Nat.mod_add_div,ZMod.natCast_zmod_val]
    rintro ⟨x,hx,rfl⟩
    have he := inv x hx
    have mem : ((f x).val % m, (f x).val / m) ∈ A ×ˢ range (p/m) := by rw [he]; exact hx
    exact ⟨mem_range.mp (mem_product.mp mem).2,(mem_product.mp mem).1⟩
  rw [eq,card_image_of_injOn,card_product,card_range]
  intro x hx y hy e
  exact (inv x hx).symm.trans (by rw [e,inv y hy])

lemma padding {m p : ℕ} (hm : 0 < m) (hp : m ≤ p) :
    p ≤ 2 * (p / m) * m := by
  have h := Nat.lt_div_mul_add (a:=p) hm
  have h' := Nat.mul_le_mul_right m (Nat.div_pos hp hm)
  rw [mul_assoc]
  omega

def estimate (m t : ℕ) (A : Finset ℕ) (s : ZMod p × ZMod p) : ℝ :=
  (hits (times p t) (pad p m A) s : ℝ) * p / ((t : ℝ) * ((p / m : ℕ) : ℝ))

def errors (p m t n : ℕ) [NeZero p] (A : Finset ℕ) :=
  bad (times p t) (pad p m A) (1 / ((2:ℝ)^n))

theorem accurate {m t n : ℕ} {A : Finset ℕ} (hm : 0 < m) (hp : m ≤ p) (ht : 0 < t)
    (htp : t ≤ p) (ha : A ⊆ range m) (hA : 0 < A.card)
    {s : ZMod p × ZMod p} (hs : s ∉ errors p m t n A) :
    |estimate m t A s / A.card - 1| ≤ 1 / ((2:ℝ)^n) := by
  have h := Nat.div_pos hp hm
  simp only [errors,bad,mem_filter,mem_univ,true_and,not_lt,
    times_card htp,pad_card hm ha,Nat.cast_mul] at hs
  unfold estimate
  rw [div_div,mul_assoc,mul_comm ((p / m : ℕ) : ℝ),div_sub_one (by positivity),
    abs_div,abs_of_pos (by positivity : (0:ℝ) < (t:ℝ) * (A.card * ((p / m : ℕ) : ℝ))),
    div_le_iff₀ (by positivity)]
  exact hs

private lemma transfer {b p d t a m c : ℝ} (hp : 0 < p) (hd : 0 < d)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : b * (t * (a * c)) * (1/d)^2 ≤ p^3)
    (u : p ≤ 2*c*m) (v : 2*m*d^3 ≤ t*a) : b*d ≤ p^2 := by
  have l : p*d^3 ≤ t*(a*c) := by
    linarith only [mul_le_mul_of_nonneg_right u (pow_nonneg hd.le 3),mul_le_mul_of_nonneg_right v hc]
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h
  apply le_of_mul_le_mul_right _ (show 0 < p*d^2 by positivity)
  linarith only [(mul_le_mul_of_nonneg_left l hb).trans h]

theorem errors_bound {m t n : ℕ} {A : Finset ℕ} (hm : 0 < m) (hp : m ≤ p) (ht : 0 < t)
    (htp : t ≤ p) (ha : A ⊆ range m) (hA : 0 < A.card)
    (hu : ∀ i ∈ times p t, ∀ j ∈ times p t, i ≠ j → IsUnit (i - j))
    (hd : 2 * (m:ℝ) * ((2:ℝ)^n)^3 ≤ (t:ℝ) * A.card) :
    ((errors p m t n A).card : ℝ) * 2^n ≤ (p:ℝ)^2 := by
  have hc := Nat.div_pos hp hm
  have hP : 0 < (p:ℝ) := Nat.cast_pos.mpr (hm.trans_le hp)
  have hc' : 0 < ((p / m : ℕ) : ℝ) := Nat.cast_pos.mpr hc
  have a : (times p t).Nonempty := card_pos.mp (by rw [times_card htp]; exact ht)
  have b : (pad p m A).Nonempty := card_pos.mp (by rw [pad_card hm ha]; positivity)
  have H := bad_bound a b (show (0:ℝ) < 1 / (2:ℝ)^n by positivity) hu
  rw [times_card htp, pad_card hm ha,Nat.cast_mul] at H
  have d : (p:ℝ) ≤ 2 * ((p / m : ℕ) : ℝ) * m := by exact_mod_cast padding hm hp
  exact transfer hP (by positivity) (Nat.cast_nonneg _) hc'.le H d hd

#print axioms errors_bound
#print axioms accurate
end E1189.Sampling

