import ProfileLoss
import ShortRatio

/-! Digit positions of the lcm are exactly the positions reached by
some modulus. Thus the weighted budget and entropy apply to its profile. -/
namespace E1189.Envelope
open Finset Layers
noncomputable section
set_option maxHeartbeats 2000000

theorem lcm_present {S : Finset ℕ} (h : Valid S) {p j : ℕ} (hp : p.Prime)
    (hj : j < (S.lcm id).factorization p) : Short.Present S (p,j) := by
  induction S using Finset.induction_on with
  | empty => simp at hj
  | @insert d S hd ih =>
    have hd' : d ≠ 0 := (lt_trans Nat.zero_lt_one (h _ (mem_insert_self ..))).ne'
    have h' : Valid S := fun _ ha => h _ (mem_insert_of_mem ha)
    have nz : S.lcm id ≠ 0 := lcm_ne_zero_iff.mpr fun _ ha =>
      (lt_trans Nat.zero_lt_one (h' _ ha)).ne'
    rw [lcm_insert] at hj
    change j < (Nat.lcm d (S.lcm id)).factorization p at hj
    rw [Nat.factorization_lcm hd' nz,Finsupp.sup_apply] at hj
    rcases lt_sup_iff.mp hj with dj|sj
    · exact ⟨hp,d,mem_insert_self ..,(hp.pow_dvd_iff_le_factorization hd').mpr dj⟩
    obtain ⟨_,a,ha,dv⟩ := ih h' sj
    exact ⟨hp,a,mem_insert_of_mem ha,dv⟩

theorem lcm_expense {S : Finset ℕ} (irr : Irred S) :
    expense (S.card+1) (S.lcm id).factorization ≤ S.card := by
  let row (p : ℕ) := (range ((S.lcm id).factorization p)).image (fun i => (p,i))
  let P := primes (S.card+1)
  have dis : Set.PairwiseDisjoint (↑P) row := by
    intro p _ q _ ne
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    obtain ⟨j,_,eq⟩ := mem_image.mp hu
    exact ne (congrArg Prod.fst eq.symm)
  have f : ∀ t ∈ P.biUnion row, Short.Present S t := by
    intro t ht
    obtain ⟨p,hp,hu⟩ := mem_biUnion.mp ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact lcm_present irr.1 (prime_mem.mp hp).1 (mem_range.mp hi)
  have g := (Short.costBound irr _ f).2
  rw [sum_biUnion dis] at g
  refine le_trans (le_of_eq (sum_congr rfl ?_)) g
  intro p _
  unfold row
  rw [sum_image (fun _ _ _ _ eq => congrArg Prod.snd eq)]
  simp [mul_comm]

theorem lcm_bounded {S : Finset ℕ} (irr : Irred S) :
    ∀ p ∈ primes (S.card+1), (S.lcm id).factorization p ≤ S.card+1 := by
  intro p hp
  have pp := (prime_mem.mp hp).1.two_le
  have bound := lcm_expense irr
  have step := single_le_sum (f:=fun p => (p-1)*(S.lcm id).factorization p)
    (fun _ _ => Nat.zero_le _) hp
  have le := Nat.mul_le_mul_right ((S.lcm id).factorization p)
    (show 1 ≤ p-1 by omega)
  unfold expense at bound
  omega

theorem lcm_entropy {S : Finset ℕ} (irr : Irred S) :
    entropy (S.card+1) (S.lcm id).factorization = Real.log (S.lcm id).divisors.card := by
  have nz : S.lcm id ≠ 0 := lcm_ne_zero_iff.mpr fun _ hd =>
    (lt_trans Nat.zero_lt_one (irr.1 _ hd)).ne'
  have sub : (S.lcm id).primeFactors ⊆ primes (S.card+1) := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos : 0 < (S.lcm id).factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa using hp))
    have l := Short.bounds irr (lcm_present irr.1 pr pos)
    exact prime_mem.mpr ⟨pr,l.1⟩
  have e : (S.lcm id).divisors.card = ∏ p ∈ primes (S.card+1),
      ((S.lcm id).factorization p + 1) := by
    rw [Nat.card_divisors nz]
    refine prod_subset sub ?_
    intro p _ hp
    have h : p ∉ (S.lcm id).factorization.support := by simpa using hp
    rw [Finsupp.notMem_support_iff.mp h,zero_add]
  rw [e,Nat.cast_prod,Real.log_prod (fun _ _ => by positivity)]
  simp only [entropy,Nat.cast_add,Nat.cast_one]

#print axioms lcm_entropy
#print axioms lcm_bounded
end
end E1189.Envelope
