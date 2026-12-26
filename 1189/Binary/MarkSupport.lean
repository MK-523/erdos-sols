import Moments1189

/-!
# Reading the two supports

For a set of k moduli the number of assignments is strictly smaller
than 2^width. An ordinary count and a difference give complementary
tests. This file relates their two positive-support counts directly.
-/
noncomputable section
namespace E1189.Binary
open Finset Moments
open scoped Classical
set_option maxHeartbeats 1200000

def width (k : ℕ) := (k+2)*k+1

lemma degree_lt (k : ℕ) : degree k < 2^(width k) := by
  have h : 2^k + 2 ≤ (2:ℕ)^(k+2) := by
    have h1 : 0 < (2:ℕ)^k := by positivity
    rw [pow_add]
    omega
  unfold degree width
  rw [pow_succ,pow_mul]
  have he := Nat.pow_le_pow_left h k
  have hp : 0 < ((2:ℕ)^(k+2))^k := by positivity
  omega

def hits (k s : ℕ) (S : Finset ℕ) := (good S (range (2^k)) s).card
def extra (k : ℕ) (S : Finset ℕ) := hits k 2 S - hits k 1 S
def mark (m n : ℕ) := if n = 0 then 0 else m

lemma hits_lt {V : Finset ℕ} {k s : ℕ} (hb : ∀ d ∈ V, d ≤ 2^k) (hs : s ≤ 2) :
    ∀ S ∈ V.powersetCard k, hits k s S < 2^(width k) := by
  intro S hS
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hS
  exact lt_of_le_of_lt (good_le card (fun d hd => hb d (sub hd)) hs) (degree_lt k)

lemma mark_eq {S : Finset ℕ} {k : ℕ} (h : Valid S) (hc : S.card = k) (m : ℕ) :
    mark m (hits k 1 S) = mark m (extra k S) + (if Irred S then m else 0) := by
  have ha : 0 < hits k 1 S ↔ Covers S := good_pos h hc
  have hb : 0 < extra k S ↔ ∃ U ⊂ S, Covers U := by
    have hlt : 0 < extra k S ↔ hits k 1 S < hits k 2 S := by unfold extra; omega
    exact hlt.trans (spare_lt h hc)
  by_cases hi : Irred S
  · have hn : extra k S = 0 := by
      by_contra! pos
      obtain ⟨U,hu,cov⟩ := hb.mp (Nat.pos_of_ne_zero pos)
      exact hi.2.2 U hu cov
    simp [mark,hi,hn,(ha.mpr hi.2.1).ne']
  rw [if_neg hi,add_zero]
  have same : 0 < hits k 1 S ↔ 0 < extra k S := by
    rw [ha,hb]
    constructor
    · intro hcov
      by_contra no
      exact hi ⟨h,hcov,fun U hu cov => no ⟨U,hu,cov⟩⟩
    rintro ⟨U,hu,cov⟩
    exact mono hu.1 cov
  have equ : hits k 1 S = 0 ↔ extra k S = 0 := by omega
  simp only [mark,equ]

lemma mark_total {V : Finset ℕ} (hv : Valid V) (k m : ℕ) :
    (∑ S ∈ V.powersetCard k, mark m (hits k 1 S)) =
      (∑ S ∈ V.powersetCard k, mark m (extra k S)) +
      ((V.powersetCard k).filter Irred).card * m := by
  have h : ((V.powersetCard k).filter Irred).card * m =
      ∑ _S ∈ (V.powersetCard k).filter Irred, m := by simp
  rw [h,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hS
  exact mark_eq (fun d hd => hv d (sub hd)) card m

#print axioms degree_lt
#print axioms mark_total
end E1189.Binary
