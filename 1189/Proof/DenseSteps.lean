import DenseAnchor
import SharpFill

/-! # Step sizes and unit changes in the numerical family -/
noncomputable section
namespace E1189.Dense
open Filter Finset SharpTail
open scoped Classical
set_option maxHeartbeats 2200000
variable {t b x : ℕ} {s : Scale t} {P E P₀ : Finset ℕ}
variable (m : Partition s b x)

abbrev Row := Finset ℕ × Finset m.ι
def rows := tuples s b ×ˢ subsets m
def minimum (P₀ : Finset ℕ) (w : Row m) := if w.1 = P₀ ∧ w.2.card = 1 then 1 else 0
def maximum (E : Finset ℕ) (w : Row m) := (caps m E w.1 w.2).card
def copies (w : Row m) := mult m w.2

theorem high_eq (E : Finset ℕ) :
    SharpFill.value (rows m) (copies m) (maximum m E) = capacity m E := by
  rw [SharpFill.value,rows,sum_product]
  rfl

theorem copies_pos (w : Row m) (hw : w ∈ rows m) : 1 ≤ copies m w := by
  have sub := mem_powerset.mp (mem_filter.mp (mem_product.mp hw).2).1
  exact prod_pos fun j hj => card_pos.mpr (m.inhabited j (sub hj))

theorem usable_anchor (h : s.At b x) (ha : P ∈ anchor s b) (E : Finset ℕ)
    {j : m.ι} (hj : j ∈ m.I) : 1 ≤ maximum m E (P,{j}) := by
  apply card_pos.mpr
  have lim := (mem_filter.mp ha).2
  have u : 1 ≤ b^s.a := Nat.pow_pos h.pos
  refine ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,u⟩,le_rfl,u,one_dvd _,?_⟩⟩
  change 1 * (∏ i ∈ ({j} : Finset m.ι),m.U i) * (∏ p ∈ P,p) ≤ x
  rw [prod_singleton,one_mul,mul_comm]
  exact (Nat.mul_le_mul_left _ (m.top _ hj)).trans (lim.trans h.left)

theorem floor_ok (h : s.At b x) (ha : P₀ ∈ anchor s b) (E : Finset ℕ)
    (w : Row m) (hw : w ∈ rows m) : minimum m P₀ w ≤ maximum m E w := by
  rcases w with ⟨P,J⟩
  unfold minimum
  split
  · next cond =>
      obtain ⟨rfl,card⟩ := show P=P₀ ∧ J.card=1 from cond
      obtain ⟨j,rfl⟩ := card_eq_one.mp card
      apply usable_anchor m h ha
      exact mem_powerset.mp (mem_filter.mp (mem_product.mp hw).2).1 (mem_singleton_self _)
  · exact Nat.zero_le _

theorem mult_le (_h : s.At b x) {J : Finset m.ι} (hj : J ⊆ m.I) :
    mult m J ≤ (∏ j ∈ J,m.U j) := by
  have kp : 0 < K₀ s := by have := s.tol; unfold K₀; positivity
  apply prod_le_prod'
  intro i hi
  exact (Nat.le_mul_of_pos_left _ kp).trans (m.price i (hj hi))

theorem step_bound (h : s.At b x) {w : Row m} (hw : w ∈ rows m)
    (step : 0 < maximum m E w) : copies m w ≤ b^(2*s.B+1) := by
  obtain ⟨lp,lj⟩ := mem_product.mp hw
  have P := (mem_filter.mp lp).2
  have hj := mem_powerset.mp (mem_filter.mp lj).1
  obtain ⟨z,hz⟩ := card_pos.mp step
  obtain ⟨_,z1,_,_,cost⟩ := mem_filter.mp hz
  have lo := (support_bounds h.base w.1 (fun p hp => band_prime (P.primes p hp)) P.separate).1
  have a : b^(2*s.r-2*s.B) ≤ ∏ p ∈ w.1,p :=
    (Nat.pow_le_pow_right h.pos (Nat.sub_le_iff_le_add.mpr P.allowed.low)).trans lo
  have c : copies m w ≤ z * ∏ j ∈ w.2, m.U j :=
    (mult_le m h hj).trans (Nat.le_mul_of_pos_left _ z1)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos h.pos : 0 < b^(2*s.r-2*s.B))
  apply ((Nat.mul_le_mul c a).trans cost).trans
  rw [←pow_add,show (2*s.B+1)+(2*s.r-2*s.B) = 2*s.r+1 by have := s.bounds; omega]
  exact h.top

theorem reserve (h : s.At b x) (hb : primeThreshold s.r ≤ b)
    {j : m.ι} (hj : j ∈ m.I) (pair : (m.G j).card = 2)
    (P₀ E : Finset ℕ) :
    b^(2*s.B+1) ≤ ∑ w ∈ rows m with copies m w = 2, (maximum m E w - minimum m P₀ w) := by
  let A := ((anchor s b).erase P₀) ×ˢ ({ {j} } : Finset (Finset m.ι))
  have sub : A ⊆ (rows m).filter (fun w => copies m w = 2) := by
    rintro ⟨P,J⟩ hw
    obtain ⟨hp,hJ⟩ := mem_product.mp hw
    obtain ⟨_,ha⟩ := mem_erase.mp hp
    change J ∈ ({ {j} } : Finset (Finset m.ι)) at hJ
    rw [mem_singleton] at hJ
    subst J
    have members : ({j} : Finset m.ι) ⊆ m.I := singleton_subset_iff.mpr hj
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp ha).1,
      mem_filter.mpr ⟨mem_powerset.mpr members,singleton_nonempty j⟩⟩,
      by simp [copies,mult,pair]⟩
  apply le_trans _ (sum_le_sum_of_subset sub)
  calc
    _ ≤ A.card := by
      rw [show A.card = ((anchor s b).erase P₀).card by unfold A; rw [card_product,card_singleton,mul_one]]
      have := anchor_count h hb
      by_cases mem : P₀ ∈ anchor s b
      · rw [card_erase_of_mem mem]; omega
      · rw [erase_eq_of_notMem mem]; omega
    _ = ∑ _w ∈ A,(1:ℕ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      rintro ⟨P,J⟩ hw
      obtain ⟨hp,hJ⟩ := mem_product.mp hw
      obtain ⟨ne,ha⟩ := mem_erase.mp hp
      change J ∈ ({ {j} } : Finset (Finset m.ι)) at hJ
      rw [mem_singleton] at hJ
      subst J
      change P ≠ P₀ at ne
      simp only [minimum,ne,false_and,if_false,Nat.sub_zero]
      exact usable_anchor m h ha E hj

#print axioms reserve
#print axioms floor_ok
#print axioms step_bound
end E1189.Dense
