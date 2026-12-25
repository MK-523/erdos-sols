import LowerNextPeel
import Mathlib.Data.Nat.Factorization.Basic

/-! # The prime-power condition exactly describes the candidate pool -/
noncomputable section
namespace E1189.SharpPool
open Finset
open scoped Classical
set_option maxHeartbeats 1500000

variable {x d p q : ℕ}


def Good (x d : ℕ) : Prop :=
  1 < d ∧ d ≤ x ∧ ∀ p, Nat.Prime p → ∀ e : ℕ, p^(e+1) ∣ d → p^(e+1)*(p+1) ≤ x

theorem divisor {n : ℕ} (adm : Good x d) (lo : 1 < n) (dv : n ∣ d) : Good x n :=
  ⟨lo, (Nat.le_of_dvd (lt_trans Nat.zero_lt_one adm.1) dv).trans adm.2.1,
    fun p pr e he => adm.2.2 p pr e (dvd_trans he dv)⟩

def factors (p : ℕ) := insert (p+1) (Icc 1 (p-1))

theorem quantity (pr : Nat.Prime p) : (factors p).card = p := by
  have t := pr.two_le
  rw [factors,card_insert_of_notMem, Nat.card_Icc]
  · omega
  · simp only [mem_Icc]; omega

theorem mult_good {m : ℕ} (big : 12 ≤ x) (hp : Nat.Prime p) (e : ℕ)
    (room : p^(e+1)*(p+1) ≤ x) (hm : m ∈ factors p) :
    Good x (p^(e+1)*m) := by
  have eb : p ≤ p^(e+1) := Nat.le_self_pow (by omega) _
  have lo := hp.two_le
  have info : m = p+1 ∨ 1 ≤ m ∧ m ≤ p-1 := by
    simpa only [factors,mem_insert,mem_Icc] using hm
  have pos : 0 < m := by omega
  have pm : ¬p ∣ m := by
    intro dv
    rcases info with rfl|lt
    · exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr dv)
    · have := Nat.le_of_dvd pos dv
      omega
  refine ⟨hp.one_lt.trans_le (eb.trans (Nat.le_mul_of_pos_right _ pos)),
    (Nat.mul_le_mul_left _ (show m ≤ p+1 by omega)).trans room,?_⟩
  intro r pr k dv
  by_cases eq : r = p
  · subst r
    have key := ((hp.coprime_iff_not_dvd.mpr pm).pow_left (k+1)).dvd_of_dvd_mul_right dv
    exact (Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.pow_pos hp.pos) key)).trans room
  have cop := ((Nat.coprime_primes pr hp).mpr eq).pow_right (e+1)
  have key := (cop.pow_left (k+1)).dvd_of_dvd_mul_left dv
  have h := Nat.le_of_dvd pos key
  have rle : r ≤ r^(k+1) := Nat.le_self_pow (by omega) _
  by_cases le : r < p
  · apply le_trans _ room
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  have eqr : r = p + 1 := by omega
  have p2 : p = 2 := by
    rcases hp.eq_two_or_odd with eqp|po
    · exact eqp
    rcases pr.eq_two_or_odd with eqp|ro <;> omega
  have h3 : r = 3 := by omega
  rw [h3] at h ⊢
  omega

theorem plenty {V : Finset ℕ} (big : 12 ≤ x) (ad : ∀ d, Good x d → d ∈ V)
    (hp : p.Prime) (e : ℕ) (room : p^(e+1)*(p+1) ≤ x) :
    p ≤ (inside V (p^(e+1))).card := by
  apply (quantity hp).symm.le.trans
  apply card_le_card_of_injOn (fun m => p^(e+1)*m)
  · intro m hm
    exact mem_filter.mpr ⟨ad _ (mult_good big hp e room hm),dvd_mul_right _ _⟩
  · intro i _ j _ h
    exact Nat.mul_left_cancel (Nat.pow_pos hp.pos) h

theorem stable {V : Finset ℕ} (big : 12 ≤ x) (ad : ∀ n, Good x n → n ∈ V)
    (adm : Good x d) (q : ℕ) (_hq : 1 < q) : d ∈ peel V q := by
  rw [peel]
  split
  case isFalse => exact ad _ adm
  case isTrue sep =>
    refine mem_filter.mpr ⟨ad _ adm,?_⟩
    intro dv
    let L := period (elems (outside V q))
    have obstruct (i : ℕ) (pos : 0 < i) (le : i ≤ (inside V q).card)
        (hit : q ∣ i*L) : False := by
      have eq := sep i (mem_range.mpr (by omega)) 0 (mem_range.mpr (by omega))
        (by simpa only [zero_mul, Nat.zero_mod] using Nat.mod_eq_zero_of_dvd hit)
      omega
    have nd : ¬q ∣ L := by
      intro key
      exact obstruct 1 Nat.zero_lt_one
        (card_pos.mpr ⟨d,mem_filter.mpr ⟨ad _ adm,dv⟩⟩) (by rwa [one_mul])
    have proper (n : ℕ) (lo : 1 < n) (nv : n ∣ q) (ne : n ≠ q) : n ∣ L := by
      have dn : ¬q ∣ n := fun h => ne (Nat.dvd_antisymm nv h)
      exact dvd_period (mem_elems.mpr (mem_filter.mpr
        ⟨ad _ (divisor adm lo (dvd_trans nv dv)),dn⟩))
    rw [Nat.dvd_iff_prime_pow_dvd_dvd] at nd
    push Not at nd
    obtain ⟨p,a,pr,pa,pna⟩ := nd
    cases a with
    | zero => exact pna (by simp)
    | succ e =>
      have pe : 1 < p^(e+1) := pr.one_lt.trans_le (Nat.le_self_pow (by omega) _)
      have eq : p^(e+1) = q := by
        by_contra ne
        exact pna (proper _ pe pa ne)
      have top : p^e ∣ L := by
        by_cases e0 : e = 0
        · simp [e0]
        have pp : 1 < p^e := pr.one_lt.trans_le (Nat.le_self_pow e0 _)
        apply proper _ pp
        · rw [← eq,pow_succ]
          exact dvd_mul_right _ _
        · rw [← eq]
          exact ((Nat.pow_lt_pow_iff_right pr.one_lt).mpr (by omega)).ne
      have key := plenty big ad pr e (adm.2.2 p pr e (dvd_trans pa dv))
      rw [eq] at key
      apply obstruct p pr.pos key
      rw [← eq,pow_succ']
      exact Nat.mul_dvd_mul_left _ top

theorem pool_iff (big : 12 ≤ x) : d ∈ pool x ↔ Good x d := by
  constructor
  · intro hd
    obtain ⟨lo,hi⟩ := mem_source.mp (prune_sub (source x) (elems (source x)).reverse hd)
    exact ⟨lo,hi,fun _ pr e h => necessary hd pr e h⟩
  intro adm
  have step (ds : List ℕ) (valid : ∀ q ∈ ds, 1 < q)
      {V : Finset ℕ} (ad : ∀ n, Good x n → n ∈ V) : d ∈ prune V ds := by
    induction ds generalizing V with
    | nil => exact ad _ adm
    | cons q ds ih =>
      exact ih (fun t ht => valid t (List.mem_cons_of_mem _ ht))
        (fun _ hg => stable big ad hg q (valid q (by simp)))
  apply step (elems (source x)).reverse
  · intro q h
    exact (mem_source.mp (mem_elems.mp (List.mem_reverse.mp h))).1
  · exact fun n h => mem_source.mpr ⟨h.1,h.2.1⟩

#print axioms pool_iff
end E1189.SharpPool
