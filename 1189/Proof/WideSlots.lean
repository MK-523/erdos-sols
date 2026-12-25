import WideBonus
noncomputable section
namespace E1189.Wide
open Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {u r w k s : ℕ}

open Chain.Digits
variable {d : Data (Fin 17) (Big u) Unit}

theorem single_budget (h : Huge u) (b : d.WideRows u) (eq : ∀ p, d.p p = p.val)
    (p : Big u) : u^800 ≤ d.singles p := by
  have a : d.A p ≤ u^796 := by simpa [Construct.Data.A] using b.thi p
  have := b.hlim p
  have t := b.Rhi p
  have s := Bigger h (show 801 < 802 by decide)
  have hp := (prime_range h p).2.1
  have e := b.power (show 796 ≤ 801 by decide)
  have f := b.power (show 398 ≤ 801 by decide)
  have g := b.power (show 800 ≤ 801 by decide)
  rw [singles,eq]
  omega

theorem pool_sub (h : Huge u) (b : d.WideRows u) (eq : ∀ p, d.p p = p.val) :
    pool u ⊆ rows d.outsideProduct := by
  intro r hr
  let p : Big u := ⟨r,hr⟩
  exact (d.row_iff b.large b.cop r).mpr ⟨d.bigBlock p,
    (Nat.pow_pos h.pos).trans_le (single_budget h b eq p), (WideRows.big_product d p).trans (eq p)⟩

theorem avoid (h : Huge u) (eq : ∀ p, d.p p = p.val) (p q : Big u) :
    d.p p * d.p q ∉ pool u := by
  rw [eq,eq]
  intro hr
  have t : p.val*q.val ≤ u^1193 := (prime_range h ⟨_,hr⟩).2.2
  have e : u^1193 ≤ u^802 * u^802 := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right h.pos (by decide)
  exact (Nat.not_lt.mpr (t.trans e)) (Nat.mul_lt_mul_of_lt_of_lt
    (prime_range h p).2.1 (prime_range h q).2.1)

theorem slots {ns : List ℕ} {e : ℕ → ℕ} {x : ℕ}
    (h : Huge u) (b : d.WideRows u) (eq : ∀ p, d.p p = p.val)
    (old : d.Feed ns e x (d.H 0) (fun _ => 0)) :
    d.Feed ns e x (d.H 0) (cut u) := by
  refine {old with slots := ?_}
  intro r hr
  by_cases hit : r ∈ pool u
  · let p : Big u := ⟨r,hit⟩
    have hi : r ≤ u^1193 := (prime_range h p).2.2
    have ne : r ≠ d.H 0 := by
      exact ne_of_lt (hi.trans_lt ((Nat.pow_lt_pow_right (by have := h.big; omega : 1 < u)
        (show 1193 < 1194 by decide)).trans_le (b.Hlo 0)))
    have er : d.blockProduct (d.bigBlock p) = r := (WideRows.big_product d p).trans (eq p)
    rw [cut,if_pos hit,if_neg ne,add_zero,← er,d.fiber_count b.large b.cop]
    exact single_budget h b eq p
  · rw [cut,if_neg hit]
    exact old.slots r hr

#print axioms slots
end E1189.Wide
