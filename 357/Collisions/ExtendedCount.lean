import RunCount

namespace Credit357
open Finset

def expanded (S : ℕ → ℕ) (m q t k : ℕ) : Prop :=
  2*k ≤ t ∧
  (∀ x ∈ Icc (q*t-(q+1)*k) (q*t+q+(q+1)*k), x ∈ values S m) ∧
  (∀ x ∈ Icc ((q+1)*t+1-q*k) ((q+1)*t+q+q*k), x ∈ values S m)

noncomputable def wideSet (S : ℕ → ℕ) (m a b q k : ℕ) : Finset ℕ := by
  classical
  exact (targets a b q).filter (fun t => expanded S m q t k)

private def spoiled (H : Finset ℕ) (k d : ℕ) : Finset ℕ :=
  (range (4*k+2) ×ˢ H).image (fun p => p.2/d + p.1 - (2*k+1))

private lemma spoiled_card (H : Finset ℕ) (k d : ℕ) :
    (spoiled H k d).card ≤ (4*k+2)*H.card := by
  unfold spoiled
  refine card_image_le.trans ?_
  rw [card_product,card_range]

/-- All entries in the indicated interval around d*t are present if the
interval lies in (a,b] and no hole maps back to this target. -/
private lemma outside_spoiled {S : ℕ → ℕ} {m a b k d t : ℕ} (dp : 0 < d)
    (left : a < d*(t-2*k)) (right : d*(t+1+2*k) ≤ b)
    (ok : t ∉ spoiled (Icc (a+1) b \ values S m) k d)
    (x : ℕ) (xl : d*(t-2*k) ≤ x) (xr : x ≤ d*(t+1+2*k)) : x ∈ values S m := by
  by_contra miss
  have hole : x ∈ Icc (a+1) b \ values S m :=
    mem_sdiff.mpr ⟨mem_Icc.mpr ⟨left.trans_le xl, xr.trans right⟩,miss⟩
  have lb : t-2*k ≤ x/d := (Nat.le_div_iff_mul_le dp).mpr (by
    rw [Nat.mul_comm]; exact xl)
  have ub : x/d < t+1+2*k+1 := (Nat.div_lt_iff_lt_mul dp).mpr (by
    rw [Nat.mul_comm,Nat.mul_succ]; omega)
  apply ok
  refine mem_image.mpr ⟨(t+2*k+1-x/d,x),mem_product.mpr ⟨mem_range.mpr ?_,hole⟩,?_⟩
  · dsimp
    omega
  · dsimp
    omega

/-- Trimming both endpoints by 2k targets puts both expanded windows
inside (a,b]. Every missing value then costs at most 4k+2 targets on
each side. -/
theorem wide_count (S : ℕ → ℕ) (m a b q k : ℕ) (qp : 0 < q) :
    b/(q+1) ≤ a/q + (wideSet S m a b q k).card +
      12*(k+1)*((Icc (a+1) b \ values S m).card+1) := by
  classical
  let H := Icc (a+1) b \ values S m
  let J := Icc (a/q+1+2*k) (b/(q+1)-1-2*k)
  have qp' : 0 < q+1 := Nat.succ_pos _
  have cover : J ⊆ (wideSet S m a b q k ∪ spoiled H k q) ∪ spoiled H k (q+1) := by
    intro t ht
    obtain ⟨lo,hi⟩ := mem_Icc.mp ht
    have apos := Nat.zero_le (a/q)
    have left : a < q*(t-2*k) := by
      rw [Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul qp).mp (by omega)
    have right : (q+1)*(t+1+2*k) ≤ b := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le qp').mp (by omega)
    have inc := Nat.le_succ q
    have pad : (q+1)*k ≤ q*(2*k) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have pad' : q*k ≤ (q+1)*(2*k) := Nat.mul_le_mul inc (by omega)
    rw [mem_union,mem_union]
    by_cases upper : t ∈ spoiled H k (q+1)
    · exact Or.inr upper
    by_cases lower : t ∈ spoiled H k q
    · exact Or.inl (Or.inr lower)
    refine Or.inl (Or.inl ?_)
    rw [wideSet,mem_filter]
    refine ⟨mem_Icc.mpr (by omega),by omega,?_,?_⟩
    · intro x hx
      obtain ⟨xl,xr⟩ := mem_Icc.mp hx
      refine outside_spoiled qp left ((Nat.mul_le_mul_right _ inc).trans right)
        lower x ?_ ?_
      · rw [Nat.mul_sub]
        omega
      · rw [Nat.mul_add,Nat.mul_succ]
        omega
    · intro x hx
      obtain ⟨xl,xr⟩ := mem_Icc.mp hx
      refine outside_spoiled qp' (left.trans_le (Nat.mul_le_mul_right _ inc)) right
        upper x ?_ ?_
      · rw [Nat.mul_sub]
        omega
      · rw [Nat.mul_add,Nat.mul_succ]
        omega
  have bound : J.card ≤ (wideSet S m a b q k).card + (4*k+2)*H.card + (4*k+2)*H.card :=
    (card_le_card cover).trans <| (card_union_le _ _).trans <| Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add_left (spoiled_card H k q) _))
      (spoiled_card H k (q+1))
  unfold J at bound
  rw [Nat.card_Icc,Nat.add_mul,Nat.mul_assoc 4 k] at bound
  change b/(q+1) ≤ a/q + (wideSet S m a b q k).card + 12*(k+1)*(H.card+1)
  rw [Nat.mul_assoc 12,Nat.mul_add (k+1),Nat.add_mul k]
  omega

#print axioms wide_count
end Credit357
