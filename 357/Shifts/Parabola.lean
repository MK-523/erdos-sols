import Bridge
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Sqrt
/-! A strictly convex scaling limit and distinct differences can coexist.
The gaps fail strict increase in the original integer list. -/
open Echo357
namespace Profile357
set_option maxHeartbeats 2500000
def base (p j : ℕ) := 2*p*j + (j^2)%p
def ix (p i : ℕ) := i + i^2/p
def S (p i : ℕ) := base p (ix p i)
variable {p : ℕ}

lemma base_bounds (hp : 0 < p) (j : ℕ) :
    2*p*j ≤ base p j ∧ base p j < 2*p*j+p := by
  have := Nat.mod_lt (j^2) hp
  unfold base
  omega

lemma base_rise (hp : 0 < p) : StrictMono (base p) := by
  intro i j h
  have a := (base_bounds hp i).2
  have b := (base_bounds hp j).1
  have z : 2*p*(i+1) ≤ 2*p*j := Nat.mul_le_mul_left _ h
  rw [Nat.mul_add,Nat.mul_one] at z
  omega

theorem base_unique [Fact p.Prime] (hp : 2 < p) {i j k l : ℕ}
    (ij : i < j) (jp : j < p) (kl : k < l) (lp : l < p)
    (eq : base p j - base p i = base p l - base p k) : i=k ∧ j=l := by
  have pp : 0 < p := by omega
  have ij' := base_rise pp ij
  have kl' := base_rise pp kl
  have e : base p j + base p k = base p l + base p i := by omega
  have w : j+k = l+i := by
    have a := base_bounds pp i
    have b := base_bounds pp j
    have c := base_bounds pp k
    have d := base_bounds pp l
    rcases lt_trichotomy (j+k) (l+i) with h|h|h
    · have z := Nat.mul_le_mul_left (2*p) (show j+k+1 ≤ l+i from h)
      simp only [Nat.mul_add,Nat.mul_one] at z
      omega
    · exact h
    · have z := Nat.mul_le_mul_left (2*p) (show l+i+1 ≤ j+k from h)
      simp only [Nat.mul_add,Nat.mul_one] at z
      omega
  have sqs := congrArg (fun t : ℕ => (t : ZMod p)) e
  simp only [base,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_mul,zero_add,
    ZMod.natCast_mod,Nat.cast_pow] at sqs
  have zs := congrArg (fun t : ℕ => (t : ZMod p)) w
  simp only [Nat.cast_add] at zs
  have dl : (j:ZMod p)-i = l-k := sub_eq_sub_iff_add_eq_add.mpr zs
  have nn : (j:ZMod p)-i ≠ 0 := sub_ne_zero.mpr (fun f =>
    ij.ne' (recover_nat jp (by omega) f))
  have sums : (j:ZMod p)+i = l+k := by
    apply mul_left_cancel₀ nn
    calc
      _ = (j:ZMod p)^2-i^2 := by ring
      _ = (l:ZMod p)^2-k^2 := sub_eq_sub_iff_add_eq_add.mpr sqs
      _ = _ := by rw [dl]; ring
  have two : (2:ZMod p) ≠ 0 := by
    have h : ((2:ℕ):ZMod p) ≠ ((0:ℕ):ZMod p) :=
      fun f => (by have := recover_nat hp pp f;omega)
    simpa using h
  have ei : (i:ZMod p) = k := by
    apply mul_left_cancel₀ two
    calc
      _ = ((j:ZMod p)+i)-(j-i) := by ring
      _ = _ := by rw [sums,dl];ring
  have h : i = k := recover_nat (by omega) (by omega) ei
  exact ⟨h,by omega⟩

lemma ix_rise (p : ℕ) : StrictMono (ix p) := by
  intro i j h
  exact Nat.add_lt_add_of_lt_of_le h
    (Nat.div_le_div_right (Nat.pow_le_pow_left h.le 2))

lemma under (hp : 2 < p) {i : ℕ} (hi : i ≤ p/2) : ix p i < p := by
  by_cases z : i = 0
  · subst i; simp [ix];omega
  have lim : i^2/p < i :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr (by
      rw [sq]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  unfold ix
  omega

theorem shape (hp : 0 < p) (i : ℕ) :
    2*p*i + 2*i^2 < S p i + 2*p ∧ S p i < 2*p*i + 2*i^2 + p := by
  have a := base_bounds hp (ix p i)
  have b := Nat.mod_add_div (i^2) p
  have c := Nat.mod_lt (i^2) hp
  have d : 2*p*ix p i = 2*p*i+2*(p*(i^2/p)) := by unfold ix;ring
  unfold S; omega

theorem good [Fact p.Prime] (hp : 2 < p) : GoodMarks (S p) (p/2) (2*p^2) := by
  have pp : 0 < p := by omega
  constructor
  · intro i hi
    have a := (base_bounds pp (ix p i)).2
    have b := Nat.mul_le_mul_left (2*p) (show ix p i+1 ≤ p from under hp hi)
    rw [Nat.mul_add,Nat.mul_one] at b
    unfold S
    rw [sq,← Nat.mul_assoc];omega
  · intro i j ij _
    exact base_rise pp (ix_rise p ij)
  · intro i j k l ij jp kl lp eq
    have h := base_unique hp (ix_rise p ij) (under hp jp) (ix_rise p kl) (under hp lp) eq
    exact ⟨(ix_rise p).injective h.1,(ix_rise p).injective h.2⟩

#print axioms shape
#print axioms good

theorem gaps (hp : 2 < p) (i : ℕ) (hi : i+1 ≤ p/2) :
    p < S p (i+1) - S p i ∧ S p (i+1) - S p i < 5*p := by
  have pp : 0 < p := by omega
  have d : (i+1)^2 / p ≤ i^2/p+1 := by
    have h : (i+1)^2 ≤ i^2 + p*1 := by nlinarith [show 2*(i+1) ≤ p by omega]
    have b := Nat.div_le_div_right (c:=p) h
    rw [Nat.add_mul_div_left _ _ pp] at b
    exact b
  have lo : ix p i + 1 ≤ ix p (i+1) := ix_rise p (Nat.lt_succ_self i)
  have up : ix p (i+1) ≤ ix p i + 2 := by unfold ix;omega
  have l := Nat.mul_le_mul_left (2*p) lo
  have u := Nat.mul_le_mul_left (2*p) up
  rw [Nat.mul_add,Nat.mul_one] at l
  rw [Nat.mul_add] at u
  have r := base_bounds pp (ix p i)
  have s := base_bounds pp (ix p (i+1))
  unfold S
  omega

theorem reversal (hp : 26 ≤ p) :
    ∃ r, r+2 ≤ p/2 ∧ S p (r+2)-S p (r+1) < S p (r+1)-S p r := by
  let r := Nat.sqrt (p-1)
  have pp : 0 < p := by omega
  have mn : 5 ≤ r := Nat.le_sqrt.mpr (by omega)
  have a : r*r ≤ p-1 := Nat.sqrt_le _
  have b : p-1 < (r+1)*(r+1) := Nat.lt_succ_sqrt _
  have c : r^2 < p := by rw [sq]; omega
  have d : p ≤ (r+1)^2 := by rw [sq];omega
  have e : (r+2)^2 < 2*p := by nlinarith [show 5*r ≤ r*r from Nat.mul_le_mul_right _ mn]
  have f : r+2 ≤ p/2 := by
    have := Nat.mul_le_mul_right r mn
    omega
  have aux (i : ℕ) (left : p ≤ i^2) (right : i^2 < 2*p) : i^2/p = 1 := by
    have h : 1 ≤ i^2/p := (Nat.le_div_iff_mul_le pp).mpr (by simpa)
    have g : i^2/p < 2 := (Nat.div_lt_iff_lt_mul pp).mpr right
    omega
  have a1 : ix p r = r := by unfold ix;rw [Nat.div_eq_of_lt c, Nat.add_zero]
  have a2 : ix p (r+1) = r+2 := by
    unfold ix; rw [aux (r+1) d (by nlinarith)]
  have a3 : ix p (r+2) = r+3 := by
    unfold ix; rw [aux (r+2) (by nlinarith) e]
  have x := base_bounds pp r
  have y := base_bounds pp (r+2)
  have z := base_bounds pp (r+3)
  simp only [Nat.mul_add] at y z
  refine ⟨r,f,?_⟩
  unfold S; rw [a1,a2,a3]; omega

#print axioms gaps
#print axioms reversal
end Profile357

namespace Profile357
/-- Even the full comparison between a block and its translate holds
whenever the product of the block length and translation is large. -/
theorem wide {p : ℕ} (hp : 0 < p) (i h d : ℕ) (large : 3*p ≤ 2*h*d) :
    S p (i+h)-S p i < S p (i+d+h)-S p (i+d) := by
  have rise : StrictMono (S p) := (base_rise hp).comp (ix_rise p)
  have e := rise.monotone (Nat.le_add_right i h)
  have a := (shape hp i).1
  have b := (shape hp (i+h)).2
  have c := (shape hp (i+d)).2
  have f := (shape hp (i+d+h)).1
  have inc : S p (i+h)+S p (i+d) < S p (i+d+h)+S p i := by
    nlinarith only [a,b,c,f,large]
  omega
#print axioms wide
end Profile357
