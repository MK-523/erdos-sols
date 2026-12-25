import ProfileCount
import Sparse

/-! A bound on the number of periods in the explicit sparse formula. -/
namespace E1189.Window
open Finset Real Filter Topology
set_option maxHeartbeats 2000000

theorem candidate {n N : ℕ} (h : N ∈ candidates n) : Envelope.Candidate n N := by
  obtain ⟨mem,retain⟩ := mem_filter.mp h
  obtain ⟨nz,charge,_⟩ := Hyper.retained_spec.mp mem
  have b := Hyper.factors_bound (mem_filter.mp mem).1
  rw [Hyper.factors,List.length_reverse] at b
  refine ⟨nz,?_,retain⟩
  intro p hp
  have eq := Layers.count_factor (ps:=N.primeFactorsList)
    (fun _ hm => Nat.prime_of_mem_primeFactorsList hm) p
  rw [Nat.prod_primeFactorsList nz] at eq
  rw [eq] at hp ⊢
  have l := List.count_pos_iff.mp (Nat.pos_of_ne_zero hp)
  have step (ps : List ℕ) (hm : p ∈ ps) : p-1 ≤ (ps.map fun q => q-1).sum := by
    induction ps with
    | nil => contradiction
    | cons q ps ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp hm with rfl|u
      · omega
      have := ih u
      omega
  have lo := (step _ l).trans charge
  exact ⟨Envelope.prime_mem.mpr ⟨Nat.prime_of_mem_primeFactorsList l,by omega⟩,
    List.count_le_length.trans (b.trans (Nat.le_succ _))⟩

theorem candidates_card {n : ℕ} (hn : 1 ≤ n) :
    (candidates n).card ≤ ((n+2)^2 + 1)^(2 * ⌈√(Envelope.roundedRadius n)⌉₊) := by
  have a := Nat.le_ceil (√(Envelope.roundedRadius n))
  have b := pow_le_pow_left₀ (Real.sqrt_nonneg _) a 2
  rw [Real.sq_sqrt (by unfold Envelope.roundedRadius Envelope.root8; positivity)] at b
  exact Envelope.candidates_bound hn b _ fun _ h => candidate h

#print axioms candidates_card
end E1189.Window
