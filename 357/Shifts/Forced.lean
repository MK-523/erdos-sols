import Windows
import Off
import Bohr
open Finset
noncomputable section
namespace Echo357
set_option maxHeartbeats 3600000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem forced_exception {C P X : Finset G} {n J M : ℕ} {e : ℝ}
    (h : Thin X) (cx : C ⊆ X) (px : P ⊆ X) (sep : Disjoint C P)
    (hn : 0 < n) (ep : 0 < e) (es : e ≤ 1)
    (cn : C.card ≤ n) (pn : P.card ≤ n)
    (lo : n^2 ≤ N) (hi : N ≤ 5*n^2)
    (ord : 640 ≤ (M:ℝ)*e) (rank : 1966080 ≤ (J:ℝ)*e^4)
    (size : 1024^J ≤ n) (large : (M:ℝ)*(6400/e^2)^(2*M) ≤ n)
    {ι : Type} [DecidableEq ι] (B : Finset ι) (b : G → ι) (labels : ∀ x ∈ P, b x ∈ B)
    (low : e*n/16 < C.card) {Z : ℝ} (pos : 0 < Z)
    (pay : Z + ((B.card:ℝ)+1)*(e*N*n^2) +
        8*N*(∑ i ∈ B, ((windows P b i).card:ℝ)^2) ≤ (C.card:ℝ)^2*(P.card:ℝ)^2) :
    (high C (e*n/16)).card ≤ J ∧
    ∃ E : Finset G,
      e^2*E.card ≤ ((B.card:ℝ)+1)*costExp n M ∧ 0 ∈ E ∧ offHits C P b 0 = 0 ∧
      ∀ t ∉ E, (∀ r ∈ high C (e*n/16), 0 ≤ (ZMod.stdAddChar (r*t)).re) →
        Z ≤ (N:ℝ)*offHits C P b t := by
  have hC := thin_restrict cx h
  have hP := thin_restrict px h
  obtain ⟨r,E,c,u⟩ := win_union hC hP hn ep es cn pn lo hi ord rank size large B b
  have enough : 1024^(high C (e*n/16)).card*C.card ≤ N := by
    rw [sq] at lo
    exact (Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide : 0 < 1024) r).trans size) cn).trans lo
  have good (t : G) (ht : t ∉ E)
      (ph : ∀ r ∈ high C (e*n/16), 0 ≤ (ZMod.stdAddChar (r*t)).re) :
      Z ≤ (N:ℝ)*offHits C P b t := by
    have g := bohr_gain C P B b hC enough low t ph
    have z := u t ht
    unfold gainTerm at z
    rw [sum_sub_distrib,← mul_sum,split_hits C P B b labels t,Nat.cast_add,Nat.cast_sum] at z
    linarith only [g,z,pay]
  have z := off_zero b h cx px sep
  refine ⟨r,E,c,?_,z,good⟩
  by_contra bad
  have v := good 0 bad (by intros; simp)
  rw [z,Nat.cast_zero,mul_zero] at v
  exact pos.not_ge v

#print axioms forced_exception
end Echo357
