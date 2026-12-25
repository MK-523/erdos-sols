import BaseDenseFine

/-! # Simultaneous auxiliary coordinates for all large and medium groups -/
namespace E1189.Dense.Aux
open Finset Chain Chain.Digits Construct.Data Construct.Data.WideBase BaseDense SharpTail
set_option maxHeartbeats 2100000
variable {r c t b x u K : ℕ} {s : Scale t} {I J : Type}


structure Coordinates (s : Scale t) (b K : ℕ) (I J : Type) [Fintype I] [Fintype J] where
  u : ℕ
  fine : Fine s.r s.c t K b u
  gates : Fintype.card I ≤ s.r
  selectors : Fintype.card J ≤ s.r + 4*K*(Nat.log 2 (b^s.c)+1)
  prime : Index s.r s.c I J ↪ ℕ
  mem : ∀ i, prime i ∈ primesAt u (A s.r)

variable [Fintype I] [Fintype J]

theorem coordinates (hb : cutoff s.r s.c t K ≤ b) (hi : Fintype.card I ≤ s.r)
    (hj : Fintype.card J ≤ s.r + 4*K*(Nat.log 2 (b^s.c)+1)) :
    Nonempty (Coordinates s b K I J) := by
  have := s.bounds
  obtain ⟨u,h⟩ := refine_scale hb
  have room : Fintype.card (Index s.r s.c I J) ≤ Fintype.card ↥(primesAt u (A s.r)) := by
    rw [Fintype.card_coe]
    exact (h.count (by omega) hi hj).trans h.primes
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le room
  exact ⟨⟨u,h,hi,hj,e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩⟩

namespace Coordinates
variable (v : Coordinates s b K I J)

def E := univ.image v.prime
def gate (i : I) := v.prime (.inl i)
def axis (j : J) (a : Fin (digits s.r s.c)) := v.prime (.inr (j,a))
def G := ∏ i, v.gate i
def H (j : J) := ∏ a, v.axis j a

theorem all_prime (i : Index s.r s.c I J) : (v.prime i).Prime := band_prime (v.mem _)
theorem mem_E (i : Index s.r s.c I J) : v.prime i ∈ v.E := mem_image_of_mem _ (mem_univ i)
theorem u_pos : 0 < v.u := by have := v.fine.big;omega

theorem interval (i : Index s.r s.c I J) :
    v.u ^ A s.r < v.prime i ∧ v.prime i ≤ v.u ^ (A s.r+1) :=
  mem_Ioc.mp (mem_filter.mp (v.mem i)).1

theorem size : v.E.card ≤ v.u^2 := by
  have := s.bounds
  rw [E,card_image_of_injective _ v.prime.injective,card_univ]
  exact v.fine.count (by omega) v.gates v.selectors

theorem small : v.E.card ≤ b := v.size.trans v.fine.to_base

theorem least : ∀ p ∈ v.E, v.u^3 ≤ p := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact (Nat.pow_le_pow_right v.u_pos (by have := A_large s.r;omega : 3 ≤ A s.r)).trans
    (v.interval i).1.le

theorem most : ∀ p ∈ v.E, p ≤ b := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact (v.interval i).2.trans ((Nat.pow_le_pow_right v.u_pos (L_large _)).trans v.fine.left)

theorem gate_bound : v.G ≤ b := by
  apply (prod_le_pow_card univ v.gate (v.u^(A s.r+1))
    (fun i _ => (v.interval (.inl i)).2)).trans
  rw [card_univ,←pow_mul]
  apply le_trans _ v.fine.left
  exact Nat.pow_le_pow_right v.u_pos
    ((Nat.mul_le_mul_left _ v.gates).trans (gate_exponent _))

theorem gate_scale : v.G ≤ b^(s.c/8) := by
  have := s.bounds
  have := s.floor
  have := s.tol
  exact v.gate_bound.trans (Nat.le_self_pow (by omega : s.c/8 ≠ 0) _)

theorem selector_lower (j : J) : 2*b^(s.r-s.c) ≤ v.H j := by
  apply le_trans _ (pow_card_le_prod univ (v.axis j) (v.u^A s.r)
    (fun a _ => (v.interval (.inr (j,a))).1.le))
  rw [card_univ,Fintype.card_fin]
  apply (Nat.mul_le_mul (by have := v.fine.big;omega : 2 ≤ v.u)
    (Nat.pow_le_pow_left v.fine.right _)).trans
  rw [←pow_mul,←pow_mul,←pow_succ']
  exact Nat.pow_le_pow_right v.u_pos (digit_lower _ _)

theorem selector_upper (j : J) : v.H j ≤ b^(s.r-s.c+1) := by
  apply (prod_le_pow_card univ (v.axis j) (v.u^(A s.r+1))
    (fun a _ => (v.interval (.inr (j,a))).2)).trans
  rw [card_univ,Fintype.card_fin,←pow_mul]
  apply (Nat.pow_le_pow_right v.u_pos (digit_upper _ _)).trans
  rw [pow_mul]
  exact Nat.pow_le_pow_left v.fine.left _

theorem selector_scale (j : J) : v.H j ≤ b^(s.r-s.c/2) := by
  have := s.bounds
  have pos := (Nat.pow_pos v.u_pos).trans_le v.fine.left
  exact (v.selector_upper j).trans (Nat.pow_le_pow_right pos (by omega))

#print axioms coordinates
#print axioms gate_scale
#print axioms selector_lower
#print axioms selector_scale
end Coordinates
end E1189.Dense.Aux
