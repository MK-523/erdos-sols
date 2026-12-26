import Finish
/-! A packing obstruction to almost-periods for a corrected triple convolution. -/
open Finset Count357 Echo357
open scoped ComplexConjugate
noncomputable section
namespace Jump357
set_option maxHeartbeats 3400000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

lemma averaging (A B : Finset G) :
    (A.card:ℝ)^4 * (B.card:ℝ)^2 ≤
      N * ∑ i ∈ B, ∑ j ∈ B, (hits A A A A (i-j):ℝ) := by
  have eq : ∑ r : G, ‖coeff A r‖^4 * ‖coeff B r‖^2 =
      (N:ℝ) * ∑ i ∈ B, ∑ j ∈ B, (hits A A A A (i-j):ℝ) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
    have e (r : G) : ((‖coeff A r‖^4 * ‖coeff B r‖^2:ℝ) : ℂ) =
        signal A A A A r * conj (cross B B r) := by
      unfold signal cross
      rw [Complex.mul_conj (coeff A r),Complex.mul_conj (coeff B r), Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
      simp only [Complex.conj_ofReal]
      simp only [Complex.ofReal_mul,Complex.ofReal_pow]
      ring
    simp_rw [← Complex.ofReal_mul, e]
    simp only [expand B B, sum_product, map_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp_rw [count_four]
  rw [← eq]
  have a : ‖coeff A 0‖ = (A.card:ℝ) := by simp [coeff]
  have b : ‖coeff B 0‖ = (B.card:ℝ) := by simp [coeff]
  simpa only [a,b] using single_le_sum
    (f := fun r => ‖coeff A r‖^4 * ‖coeff B r‖^2)
    (fun _ _ => by positivity) (mem_univ (0 : G))

def triple (A : Finset G) (z : G) : ℝ :=
  (∑ x ∈ A ×ˢ A, ∑ w ∈ A, if x.1-x.2+w=z then (1:ℝ) else 0) -
    (2*(A.card:ℝ)-1) * (if z ∈ A then 1 else 0)

omit [NeZero N] in
lemma unfold_count (A : Finset G) (t : G) :
    (hits A A A A t : ℝ) = (∑ a ∈ A, triple A (a+t)) +
      (2*(A.card:ℝ)-1) * (rep A t:ℝ) := by
  have e : (rep A t:ℝ) = ∑ a ∈ A, if a+t ∈ A then (1:ℝ) else 0 := by
    simp only [rep,card_filter,sum_product,Nat.cast_sum,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp [sub_eq_iff_eq_add',add_comm]
  rw [e,mul_sum]
  unfold triple
  rw [sum_sub_distrib,sub_add_cancel]
  unfold hits
  simp only [sum_product,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm (s:=A) (t:=A) (f:=fun a x => ∑ y ∈ A, ∑ w ∈ A,
    if x-y+w=a+t then (1:ℝ) else 0)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s:=A) (t:=A) (f:=fun a y => ∑ w ∈ A,
    if x-y+w=a+t then (1:ℝ) else 0)]
  refine sum_congr rfl fun y _ => sum_congr rfl fun a _ => sum_congr rfl fun w _ => ?_
  have c : x-y-(a-w)=t ↔ x-y+w=a+t := by
    rw [show x-y-(a-w)= x-y+w-a by ring, sub_eq_iff_eq_add']
  simp only [c]


def Slow (A : Finset G) (h : G) (L : ℝ) : Prop :=
  ∀ E : Finset G, E.card = A.card →
    |∑ z ∈ E, (triple A (z+h) - triple A z)| ≤ L

def row (A : Finset G) (t : G) := ∑ a ∈ A, triple A (a+t)

variable {A : Finset (ZMod N)} {h : ZMod N} {L : ℝ}
omit [NeZero N] in
lemma steps (s : Slow A h L) (z : G) (k : ℕ) :
    |row A (z+k • h) - row A z| ≤ k * L := by
  have unit (y : G) : |row A (y+h) - row A y| ≤ L := by
    have inj : Set.InjOn (fun a : G => a+y) ↑A :=
      fun _ _ _ _ e => add_right_cancel e
    have v := s (A.image (fun a => a+y)) (card_image_iff.mpr inj)
    rw [sum_image inj,sum_sub_distrib] at v
    simpa only [row,add_assoc] using v
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul h k,← add_assoc,Nat.cast_succ,add_mul,one_mul]
    exact (abs_sub_le _ (row A (z+k • h)) _).trans
      ((add_le_add (unit _) ih).trans_eq (add_comm _ _))

omit [NeZero N] in
lemma hit_bound (a : Thin A) (s : Slow A h L) (l : 0 ≤ L)
    {K : ℕ} (inj : Set.InjOn (fun i : ℕ => i • h) ↑(range K))
    {i j : ℕ} (hi : i ∈ range K) (hj : j ∈ range K) :
    (hits A A A A (i • h-j • h) : ℝ) ≤
      (if i = j then 2*(A.card:ℝ)^2 else 0) + (3*A.card + 2*K*L) := by
  have cap : (hits A A A A 0:ℝ) ≤ (A.card:ℝ)*(A.card+(A.card:ℝ)) := by
    exact_mod_cast hbound a A
  split_ifs with eq
  · rw [eq,sub_self]
    linarith only [cap, Nat.cast_nonneg (α:=ℝ) A.card,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) l]
  have ne : i • h - j • h ≠ 0 := sub_ne_zero.mpr (fun x => eq (inj hi hj x))
  have rare : (rep A (i • h - j • h):ℝ) ≤ 1 := by exact_mod_cast one_rep a ne
  have norm : row A 0 ≤ A.card := by
    rw [unfold_count,rep_zero] at cap
    unfold row
    linarith only [cap]
  have x := (abs_le.mp (steps (N:=N) s (0 : G) i)).2
  rw [zero_add] at x
  have y := (abs_le.mp (steps (N:=N) s (i • h - j • h) j)).1
  rw [sub_add_cancel] at y
  have il : (i:ℝ) ≤ K := by exact_mod_cast (mem_range.mp hi).le
  have jl : (j:ℝ) ≤ K := by exact_mod_cast (mem_range.mp hj).le
  rw [unfold_count]
  change row A (i • h-j • h) + _ ≤ _
  linarith only [norm,x,y,mul_le_mul_of_nonneg_right il l,mul_le_mul_of_nonneg_right jl l,
    mul_le_mul_of_nonneg_left rare (Nat.cast_nonneg (α:=ℝ) A.card),
    Nat.cast_nonneg (α:=ℝ) (rep A (i • h - j • h))]


theorem packing (a : Thin A) (s : Slow A h L) (l : 0 ≤ L)
    {K : ℕ} (inj : Set.InjOn (fun i : ℕ => i • h) ↑(range K)) :
    (A.card:ℝ)^4 * (K:ℝ)^2 ≤
      N * (2*K*(A.card:ℝ)^2 + (K:ℝ)^2*(3*A.card+2*K*L)) := by
  have v := averaging A ((range K).image fun i => i • h)
  rw [card_image_iff.mpr inj,card_range,sum_image inj] at v
  apply v.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ i ∈ range K, ∑ j ∈ range K,
        ((if i = j then 2*(A.card:ℝ)^2 else 0) + (3*A.card + 2*K*L)) := by
      refine sum_le_sum fun i hi => ?_
      rw [sum_image inj]
      exact sum_le_sum fun j hj => hit_bound a s l inj hi hj
    _ = ∑ _ ∈ range K, (2*(A.card:ℝ)^2 + K*(3*A.card + 2*K*L)) := by
      refine sum_congr rfl fun i hi => ?_
      simp [sum_add_distrib, mem_range.mp hi,mul_add]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]; ring

theorem obstruction (a : Thin A) (s : Slow A h L) (l : 0 ≤ L)
    {d K : ℕ} (hd : 0 < d) (hk : K = 8*d)
    (inj : Set.InjOn (fun i : ℕ => i • h) ↑(range K))
    (many : 24*d ≤ A.card) (density : (N:ℝ) < 2*d*(A.card:ℝ)^2)
    (small : 16*(d:ℝ)*K*L ≤ (A.card:ℝ)^2) : False := by
  have p := packing a s l inj
  have km : (K:ℝ) = 8*d := by exact_mod_cast hk
  have hm : 24*(d:ℝ) ≤ A.card := by exact_mod_cast many
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have mp : 0 < (A.card:ℝ) := by linarith
  have kp : 0 < (K:ℝ) := by linarith
  have b : 2*(d:ℝ)*(2*K*(A.card:ℝ)^2 + (K:ℝ)^2*(3*A.card+2*K*L))
      ≤ (K:ℝ)^2 * (A.card:ℝ)^2 := by
    rw [km] at small ⊢
    linarith only [mul_le_mul_of_nonneg_left small (sq_nonneg (d:ℝ)),
      mul_le_mul_of_nonneg_left hm (show 0 ≤ (d:ℝ)^2*A.card by positivity)]
  have w := mul_lt_mul_of_pos_right density
    (show 0 < 2*(K:ℝ)*(A.card:ℝ)^2 + (K:ℝ)^2*(3*A.card+2*K*L) by positivity)
  linarith only [p,w,mul_le_mul_of_nonneg_right b (sq_nonneg (A.card:ℝ))]


/-- A bound on the total number of difference coincidences, including trivial ones. -/
def LowEnergy (A : Finset G) : Prop :=
  hits A A A A 0 ≤ A.card * (A.card + A.card)

/-- Missing input, restricted to low energy. Without this restriction the proposed
    assertion fails for prefix marks 0, 1, 4, ..., m². See Squares.md. -/
def LowEnergyTarget : Prop :=
  ∀ d : ℕ, 0 < d → ∃ cutoff, ∀ n ≥ cutoff, ∀ m T,
    Finish357.StrictData n m T → n < d*m → LowEnergy (Finish357.points n m T) →
    ∃ (h : ZMod (Finish357.modulus n m)) (L : ℝ), 0 ≤ L ∧
      16*(d:ℝ)*(↑(8*d:ℕ):ℝ)*L ≤ ((m:ℝ)+1)^2 ∧
      Set.InjOn (fun i : ℕ => i • h) ↑(range (8*d)) ∧
      Slow (Finish357.points n m T) h L

theorem sufficient (hyp : LowEnergyTarget) : Sublinear := by
  intro d hd
  obtain ⟨u,hu⟩ := hyp d hd
  refine ⟨max u (d*(24*d)), fun n hn m T g => ?_⟩
  by_contra! dense
  have low : d*(24*d) ≤ n := le_trans (le_max_right _ _) hn
  have big : 24*d < m := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt low dense)
  have w := to_marks g
  have a : GoodMarks (fun i => (T i).toNat) m (m*n) := by
    refine ⟨?_,w.rising,w.unique⟩
    intro i hi
    apply Int.toNat_le.mpr
    push_cast
    exact (sizes g i hi).2.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hi) (Int.natCast_nonneg _))
  have large : 2*(m*n) < Finish357.modulus n m := Nat.lt_succ_self _
  have rng : ∀ i ∈ range (m+1), i ≤ m := fun i hi => Nat.le_of_lt_succ (mem_range.mp hi)
  have card : (Finish357.points n m T).card = m+1 :=
    (Finish357.short_card a large rng).trans (card_range _)
  have thin : Thin (Finish357.points n m T) := Finish357.short_thin a large rng
  have energy : LowEnergy (Finish357.points n m T) := hbound thin _
  obtain ⟨h,L,l,b,inj,s⟩ := hu n (le_trans (le_max_left _ _) hn) m T
    ⟨g.1,g.2.1,g.2.2.1⟩ dense energy
  apply obstruction (A:=Finish357.points n m T) thin s l hd rfl inj
  · rw [card]; omega
  · rw [card,Nat.cast_add,Nat.cast_one]
    have dd : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    have h' : (n:ℝ) < d*(m:ℝ) := by exact_mod_cast dense
    unfold Finish357.modulus
    push_cast
    linarith only [dd,mul_le_mul_of_nonneg_left h'.le (Nat.cast_nonneg m),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg m)]
  · rw [card,Nat.cast_add,Nat.cast_one]
    exact b

theorem finish (hyp : LowEnergyTarget) :
    Asymptotics.IsLittleO Filter.atTop (fun n : ℕ => (f n:ℝ)) (fun n : ℕ => (n:ℝ))
      ∧ Subexponential := by
  have s := equivalent.mp (sufficient hyp)
  exact ⟨growth_iff.mpr s,s⟩

#print axioms averaging
#print axioms packing
#print axioms obstruction
#print axioms finish
end Jump357
