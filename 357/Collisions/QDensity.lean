import QSieve
import QSelect
import Mathlib.Data.Nat.Factorial.Basic

/-! Many distinct means realized at every odd length in a sufficiently
large but fixed interval force arbitrarily large linear collision counts. -/
namespace Credit357
open Finset
set_option maxHeartbeats 3400000

def radiusBound (C H : ℕ) :=
  let B := Nat.factorial H
  B*2^(8*B*C)+1

variable {S : ℕ → ℕ} {m n H C t K : ℕ} {A : Finset ℕ}

lemma escape_count (ht : 2 ≤ H) (size : radiusBound C H ≤ K)
    (big : Nat.factorial K ≤ n) (sub : ∀ x ∈ A, x ≤ n)
    (esc : ∀ x ∈ A, Escapes H K x) : 2*C*A.card ≤ n := by
  let B := Nat.factorial H
  let M := Nat.factorial K
  let N := (n/M+1)*M
  have mp : 0 < M := Nat.factorial_pos _
  have bp : 0 < B := Nat.factorial_pos _
  have reach : n < N := (Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self _)
  have top : N ≤ 2*n := by
    unfold N
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self n M
    change M ≤ n at big
    omega
  have res : (8*B*C)*A.card ≤ 2*B*N :=
    odd_sieve (N:=N) (A:=A) (H:=H) (K:=K) (R:=8*B*C) bp (Nat.dvd_factorial (by decide) ht)
      (fun _ hp h => Nat.dvd_factorial hp h.le) size (by omega)
      (fun _ dp dk => (Nat.dvd_factorial dp dk).trans (Nat.dvd_mul_left M (n/M+1)))
      (fun x hx => lt_of_le_of_lt (sub x hx) reach) esc
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*B by omega)
  calc
    4*B*(2*C*A.card) = (8*B*C)*A.card := by rw [show 8=4*2 by decide]; ac_rfl
    _ ≤ 2*B*N := res
    _ ≤ 2*B*(2*n) := Nat.mul_le_mul_left _ top
    _ = 4*B*n := by rw [show 4=2*2 by decide]; ac_rfl

theorem many_means (ht : 2 ≤ H) (level : 8*(C^2*(t+1)) < H)
    (size : radiusBound C H ≤ K) (big : Nat.factorial K ≤ n)
    (hn : H ≤ n) (sub : ∀ x ∈ A, 0 < x ∧ x ≤ n) (density : n ≤ C*A.card)
    (real : ∀ x ∈ A, ∀ d : ℕ, H ≤ d → d ≤ K → d%2=1 → realizes S m x d) :
    t*n < (collisions S m).card := by
  classical
  let E := A.filter (Escapes H K)
  let G := A \ E
  have incl : G ⊆ A := fun _ h => (mem_sdiff.mp h).1
  have card := card_sdiff_add_card_eq_card (show E ⊆ A from filter_subset _ _)
  change G.card + E.card = A.card at card
  have small := escape_count (C:=C) (A:=E) ht size big
    (fun x hx => (sub x (mem_filter.mp hx).1).2) (fun _ hx => (mem_filter.mp hx).2)
  have mass : n ≤ 2*C*G.card := by
    rw [← card,Nat.mul_add] at density
    rw [Nat.mul_assoc] at small ⊢
    omega
  have cap : G.card ≤ n := by
    have cover : G ⊆ Icc 1 n := fun x hx => mem_Icc.mpr (sub x (incl hx))
    have b := card_le_card cover
    rw [Nat.card_Icc] at b
    omega
  have good (x : ℕ) (hx : x ∈ G) : ∃ d : ℕ, H ≤ d ∧ d ≤ K ∧ d%2=1 ∧ d ∣ x := by
    by_contra none
    apply (mem_sdiff.mp hx).2
    exact mem_filter.mpr ⟨incl hx, fun d h k o v => none ⟨d,h,k,o,v⟩⟩
  exact q_force (by omega) hn level mass cap
    (quotient_bound G (by omega) (fun x hx => sub x (incl hx)) good
      (fun x hx => real x (incl hx)))

#print axioms escape_count
#print axioms many_means
end Credit357
