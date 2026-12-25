import SharpProfileInverse

/-! # A finite summation formula for the two inverse bounds
Count pairs (k,t) with the prime-only test passing and the pool test
failing. The truncation on the left is exact at every height X.
-/
noncomputable section
namespace E1189.SharpPool
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {k x y X : ℕ}

theorem profile_mono (h : x ≤ y) : profile x ≤ profile y := by
  rw [profile_eq,profile_eq]
  apply card_le_card
  intro n hn
  obtain ⟨m,hp⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨Icc_subset_Icc le_rfl h m,fun p pr dv => (hp p pr dv).trans h⟩

theorem candidates_mono (hx : 12 ≤ x) (h : x ≤ y) :
    (pool x).card ≤ (pool y).card := by
  apply card_le_card
  intro n hn
  obtain ⟨l,u,p⟩ := (pool_iff hx).mp hn
  exact (pool_iff (hx.trans h)).mpr ⟨l,u.trans h,fun q pr e dv => (p q pr e dv).trans h⟩

theorem prime_cut (hk : 12 ≤ k) : primeInv k ≤ x ↔ k ≤ profile x := by
  have s := prime_spec (k:=k) (by omega)
  exact ⟨fun le => le_trans s.1 (profile_mono le),fun h => s.2 h⟩

theorem pool_cut (hk : 12 ≤ k) : poolInv k ≤ x ↔ k ≤ (pool x).card := by
  have s := pool_inv_spec (k:=k) (by omega)
  have ⟨a,b,_⟩ := inv_order (k:=k) (by omega)
  exact ⟨fun le => le_trans s.1 (candidates_mono (hk.trans (a.trans b)) le),fun h => s.2 h⟩

def rectangle (k x : ℕ) := if k ≤ profile x ∧ (pool x).card < k then 1 else 0

theorem row_sum (X : ℕ) (hk : 12 ≤ k) :
    ∑ x ∈ Ico 12 X, rectangle k x = min X (poolInv k) - min X (primeInv k) := by
  have ⟨a,b,_⟩ := inv_order (k:=k) (by omega)
  have eq : ((Ico 12 X).filter fun x => k ≤ profile x ∧ (pool x).card < k) =
      Ico (primeInv k) (min X (poolInv k)) := by
    ext x
    simp only [mem_filter,mem_Ico,← prime_cut hk,← not_le (a:=k) (b:=(pool x).card),
      ← pool_cut hk]
    omega
  unfold rectangle
  rw [← sum_filter,eq,sum_const,smul_eq_mul,mul_one,Nat.card_Ico]
  omega

theorem col_sum (le : x ≤ X) :
    ∑ k ∈ Ico 12 (profile X+1), rectangle k x =
      profile x - max 11 (pool x).card := by
  have := profile_mono le
  have eq : ((Ico 12 (profile X+1)).filter fun k => k ≤ profile x ∧ (pool x).card < k) =
      Ioc (max 11 (pool x).card) (profile x) := by
    ext k
    simp only [mem_filter,mem_Ico,mem_Ioc]
    omega
  unfold rectangle
  rw [← sum_filter,eq,sum_const,smul_eq_mul,mul_one,Nat.card_Ioc]

theorem area (X : ℕ) :
    ∑ k ∈ Ico 12 (profile X+1), (min X (poolInv k) - min X (primeInv k)) =
    ∑ x ∈ Ico 12 X, (profile x - max 11 (pool x).card) := by
  calc
    _ = ∑ k ∈ Ico 12 (profile X+1), ∑ x ∈ Ico 12 X, rectangle k x :=
      sum_congr rfl fun _ hk => (row_sum X (mem_Ico.mp hk).1).symm
    _ = ∑ x ∈ Ico 12 X, ∑ k ∈ Ico 12 (profile X+1), rectangle k x := sum_comm
    _ = _ := sum_congr rfl fun _ hx => col_sum (mem_Ico.mp hx).2.le

#print axioms area
end E1189.SharpPool
