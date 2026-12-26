import Correlation
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Echo357
set_option maxHeartbeats 2400000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def wave (b : G → ℝ) (x : G) : ℂ :=
  ∑ r : G, (b r:ℂ)*ZMod.stdAddChar (r*x)

def powers (b : G → ℝ) (j : ℕ) (x : G) : ℝ :=
  ∑ f : Fin j → G, if (∑ i, f i) = x then ∏ i, b (f i) else 0

theorem real_wave {b : G → ℝ} (sym : ∀ r, b (-r) = b r) (x : G) :
    ((wave b x).re : ℂ) = wave b x := by
  apply Complex.conj_eq_iff_re.mp
  unfold wave
  rw [map_sum]
  apply Fintype.sum_equiv (Equiv.neg G)
  intro r
  change conj _ = (b (-r):ℂ)*ZMod.stdAddChar (-r*x)
  rw [map_mul,Complex.conj_ofReal,flip,sym,neg_mul]

lemma sumPhase {j : ℕ} (f : Fin j → G) (x : G) (s : Finset (Fin j)) :
    ZMod.stdAddChar ((∑ i ∈ s, f i)*x) = ∏ i ∈ s, ZMod.stdAddChar (f i*x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha,add_mul,AddChar.map_add_eq_mul,ih]

lemma powWave (b : G → ℝ) (j : ℕ) (x : G) :
    wave b x ^ j = wave (powers b j) x := by
  have ex := Fintype.prod_sum (κ:=fun _ : Fin j => G)
    (fun (_ : Fin j) r => (b r : ℂ)*ZMod.stdAddChar (r*x))
  rw [prod_const,card_univ,Fintype.card_fin] at ex
  unfold wave powers
  rw [ex]
  simp only [Complex.ofReal_sum, sum_mul]
  rw [sum_comm (s := (univ : Finset G))]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_eq_single_of_mem (∑ i, f i) (mem_univ _)]
  · rw [if_pos rfl,Complex.ofReal_prod,sumPhase,prod_mul_distrib]
  · intro y _ ne
    rw [if_neg (Ne.symm ne),Complex.ofReal_zero,zero_mul]

lemma parsevalWave (d : G → ℝ) :
    (∑ x, wave d x * conj (wave d x)) = (N:ℂ) * ↑(∑ r, (d r)^2) := by
  unfold wave
  simp only [map_sum, sum_mul, map_mul, Complex.conj_ofReal]
  rw [sum_comm,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [mul_sum]
  rw [sum_comm]
  have term (t x : G) :
      (d r:ℂ)*ZMod.stdAddChar (r*x)*((d t:ℂ)*conj (ZMod.stdAddChar (t*x))) =
        (d r:ℂ)*(d t:ℂ)*ZMod.stdAddChar (x*(r-t)) := by
    rw [flip, show x*(r-t)=r*x+-(t*x) by ring, AddChar.map_add_eq_mul]
    ring
  simp_rw [term, ← mul_sum,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N),ZMod.card]
  rw [sum_eq_single_of_mem r (mem_univ _)]
  · simp; ring
  · intro y _ ne
    simp [sub_ne_zero.mpr (Ne.symm ne)]

theorem even_wave (b : G → ℝ) (h : G → ℝ) (j : ℕ)
    (ex : ∀ x, (h x:ℂ) = wave b x) :
    ∑ x, h x^(2*j) = (N:ℝ) * ∑ r, (powers b j r)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,← parsevalWave,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← powWave,← ex,← Complex.ofReal_pow,Complex.conj_ofReal,← Complex.ofReal_mul,
    mul_comm 2 j,pow_mul,sq]

#print axioms even_wave
end Echo357
