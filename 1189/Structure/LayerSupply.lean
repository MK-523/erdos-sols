import LayerLower
import Envelope
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace E1189.Layers
open Finset
set_option maxHeartbeats 1600000

lemma count_factor {ps : List ℕ} (h : ∀ q ∈ ps, Nat.Prime q) (p : ℕ) :
    ps.prod.factorization p = ps.count p := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    have hq := h _ (List.mem_cons_self ..)
    have hs : ∀ x ∈ qs, Nat.Prime x := fun _ hx => h _ (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons, Nat.factorization_mul hq.ne_zero (stocks _ hs).2.ne',
      Finsupp.add_apply, ih hs, hq.factorization, Finsupp.single_apply, List.count_cons]
    simp [add_comm]

lemma divisor_on {ps : List ℕ} (h : ∀ q ∈ ps, Nat.Prime q)
    (P : Finset ℕ) (hs : ∀ q ∈ ps, q ∈ P) :
    ps.prod.divisors.card = ∏ p ∈ P, (ps.count p+1) := by
  have e (p : ℕ) : p ∈ ps.prod.primeFactors ↔ p ∈ ps := by
    rw [← List.count_pos_iff, ← count_factor h, Nat.pos_iff_ne_zero, ne_eq, Nat.factorization_eq_zero_iff,
      Nat.mem_primeFactors, ne_eq]
    tauto
  rw [Nat.card_divisors (stocks _ h).2.ne']
  simp_rw [count_factor h]
  apply prod_subset (fun p hp => hs p ((e _).mp hp))
  intro p _ hp
  have h0 : ¬0 < ps.count p := fun c => hp ((e p).mpr (List.count_pos_iff.mp c))
  omega

theorem divisor_value {n : ℕ} {ps : List ℕ} (h : ∀ p ∈ ps, p ∈ Envelope.primes n) :
    ps.prod.divisors.card = ∏ p ∈ Envelope.primes n, (ps.count p+1) :=
  divisor_on (fun p hp => (mem_filter.mp (h p hp)).2) _ h

theorem layer_exact {ps : List ℕ} {p : ℕ} (h : ∀ q ∈ ps, Nat.Prime q) (hp : p.Prime)
    (P : Finset ℕ) (hs : ∀ q ∈ ps, q ∈ P) (pm : p ∈ P) :
    (layer ps.prod p).card = ∏ q ∈ P.erase p, (ps.count q + 1) := by
  have s := Nat.divisors_subset_of_dvd (Nat.mul_ne_zero (stocks _ h).2.ne' hp.ne_zero)
    (dvd_mul_right ps.prod p)
  have h' : ∀ q ∈ p :: ps, Nat.Prime q := by simp [hp]; exact h
  have s' : ∀ q ∈ p :: ps, q ∈ P := by simp [pm]; exact hs
  have eq : (∏ q ∈ P.erase p, ((p::ps).count q + 1)) =
      ∏ q ∈ P.erase p, (ps.count q + 1) := by
    apply prod_congr rfl
    intro q hq
    simp [Ne.symm (mem_erase.mp hq).1]
  unfold layer
  suffices h0 : #((ps.prod * p).divisors \ ps.prod.divisors) + ps.prod.divisors.card =
      (∏ q ∈ P.erase p, (ps.count q + 1)) + ps.prod.divisors.card from Nat.add_right_cancel h0
  rw [card_sdiff_add_card_eq_card s,Nat.mul_comm ps.prod p,← List.prod_cons,divisor_on h' P s',
    divisor_on h P hs,← prod_erase_mul _ _ pm,← prod_erase_mul P (fun q => ps.count q + 1) pm,eq]
  simp
  ring

theorem layer_value {ps : List ℕ} {p : ℕ} (h : ∀ q ∈ ps, Nat.Prime q) (hp : p.Prime) :
    (layer ps.prod p).card * (ps.count p+1) = ps.prod.divisors.card := by
  let P := insert p ps.toFinset
  have hs : ∀ q ∈ ps, q ∈ P := fun _ hq => mem_insert_of_mem (List.mem_toFinset.mpr hq)
  have pm : p ∈ P := mem_insert_self ..
  rw [layer_exact h hp P hs pm,divisor_on h P hs,prod_erase_mul _ _ pm]

lemma layer_at_least {ps : List ℕ} {p q : ℕ} (h : ∀ q ∈ ps, Nat.Prime q) (hp : p.Prime)
    (ne : q ≠ p) : ps.count q + 1 ≤ (layer ps.prod p).card := by
  let P := insert q (insert p ps.toFinset)
  have hs : ∀ r ∈ ps, r ∈ P :=
    fun _ hr => mem_insert_of_mem (mem_insert_of_mem (List.mem_toFinset.mpr hr))
  have pm : p ∈ P := mem_insert_of_mem (mem_insert_self ..)
  rw [layer_exact h hp P hs pm]
  exact Finset.single_le_prod' (f := fun r => ps.count r+1)
    (fun _ _ => Nat.succ_pos _) (mem_erase.mpr ⟨ne,mem_insert_self ..⟩)

theorem enough {ps : List ℕ} {p : ℕ} (h : ∀ q ∈ ps, Nat.Prime q) (hp : p.Prime)
    (h2 : p-2 ≤ ps.count 2) : p-1 ≤ (layer ps.prod p).card := by
  by_cases he : 2 = p
  · subst p
    have := layer_at_least h hp (q:=3) (by decide)
    omega
  have := layer_at_least h hp he
  omega

theorem padded {n : ℕ} {ps : List ℕ} (h : ∀ q ∈ ps, Nat.Prime q) (h3 : 3 ∈ ps)
    (hn : cost ps+2 ≤ n) : product ps ≤ numberOfSets n := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m generalizing ps with
  | zero =>
    have three := List.count_pos_iff.mpr h3
    have t := layer_at_least h Nat.prime_two (q:=3) (by decide)
    have lower := layer_lower ps h 2 Nat.prime_two
    rw [show 2-1=1 by decide,Nat.choose_one_right, show cost ps+1+1=n by omega] at lower
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans lower
  | succ m ih =>
    have h' : ∀ q ∈ (2::ps), Nat.Prime q := by simp [Nat.prime_two]; exact h
    have z := ih h' (List.mem_cons_of_mem _ h3) (by rw [cost]; omega)
    have t := layer_at_least h Nat.prime_two (q:=3) (by decide)
    rw [product,show 2-1=1 by decide,Nat.choose_one_right] at z
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans z

#print axioms layer_value
#print axioms enough
#print axioms padded
end E1189.Layers
