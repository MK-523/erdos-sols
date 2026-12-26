import Saving
open Finset
noncomputable section
namespace Echo357
set_option maxHeartbeats 3600000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def costExp (n M : ℕ) := 12800*(M:ℝ)^((↑(2*M:ℕ):ℝ)⁻¹) * (n:ℝ)^(1-(↑(2*M:ℕ):ℝ)⁻¹)
def gainTerm (C P : Finset G) (x : ℝ) (t : G) :=
  (N:ℝ)*hits C P C P t - predict C P C P x t

theorem win_union {C P : Finset G} {n J M : ℕ} {e : ℝ}
    (hC : Thin C) (hP : Thin P)
    (hn : 0 < n) (ep : 0 < e) (es : e ≤ 1)
    (cn : C.card ≤ n) (pn : P.card ≤ n)
    (lo : n^2 ≤ N) (hi : N ≤ 5*n^2)
    (ord : 640 ≤ (M:ℝ)*e) (rank : 1966080 ≤ (J:ℝ)*e^4)
    (size : 1024^J ≤ n) (large : (M:ℝ)*(6400/e^2)^(2*M) ≤ n)
    {ι : Type} [DecidableEq ι] (B : Finset ι) (b : G → ι) :
    (high C (e*n/16)).card ≤ J ∧
    ∃ E : Finset G,
      e^2*E.card ≤ ((B.card:ℝ)+1)*costExp n M ∧
      ∀ t ∉ E, -(((B.card:ℝ)+1)*(e*N*n^2)) ≤
        gainTerm C P (e*n/16) t - ∑ i ∈ B, gainTerm C (windows P b i) (e*n/16) t := by
  obtain ⟨r,F,c,f⟩ := power_saving hC hP hC hP hn ep es cn pn cn pn lo hi ord rank size large
  have h (i : ι) : ∃ E : Finset G, e^2*E.card ≤ costExp n M ∧
      ∀ t ∉ E, |gainTerm C (windows P b i) (e*n/16) t| ≤ e*N*n^2 := by
    have sub : windows P b i ⊆ P := filter_subset _ _
    have wi := thin_restrict sub hP
    have wn := (card_le_card sub).trans pn
    exact (power_saving hC wi hC wi hn ep es cn wn cn wn lo hi ord rank size large).2
  let T (i : ι) := (h i).choose
  have ce (i : ι) : e^2*(T i).card ≤ costExp n M := (h i).choose_spec.1
  refine ⟨r,F ∪ B.biUnion T,?_,?_⟩
  · have h1 : ((F ∪ B.biUnion T).card:ℝ) ≤ F.card + ∑ i ∈ B, ((T i).card:ℝ) := by
      exact_mod_cast (card_union_le F (B.biUnion T)).trans
        (Nat.add_le_add_left (card_biUnion_le) F.card)
    have h2 : (∑ i ∈ B, e^2*(T i).card) ≤ ∑ _ ∈ B, costExp n M :=
      sum_le_sum fun i _ => ce i
    rw [← mul_sum,sum_const,nsmul_eq_mul] at h2
    change e^2*(F.card:ℝ) ≤ costExp n M at c
    linarith only [c,h2,mul_le_mul_of_nonneg_left h1 (sq_nonneg e)]
  intro t ht
  have h1 := (abs_le.mp (f t (fun a => ht (mem_union_left _ a)))).1
  change -(e*N*n^2) ≤ gainTerm C P (e*n/16) t at h1
  have h2 : (∑ i ∈ B, gainTerm C (windows P b i) (e*n/16) t) ≤ ∑ _ ∈ B, e*N*n^2 := by
    refine sum_le_sum fun i hi' => (abs_le.mp ((h i).choose_spec.2 t ?_)).2
    exact fun a => ht (mem_union_right _ (mem_biUnion.mpr ⟨i,hi',a⟩))
  rw [sum_const,nsmul_eq_mul] at h2
  linarith only [h1,h2]

#print axioms win_union
end Echo357
