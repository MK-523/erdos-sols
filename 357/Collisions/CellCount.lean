import RunCount

namespace Credit357
open Finset

def cellActive (P : ℕ → Prop) (q p u v k t : ℕ) : Prop :=
    3*(k+1) ≤ t ∧
    (∀ y ∈ Icc (q*t+u-p*(k+1)) (q*t+u+p*(k+1)), P y) ∧
    (∀ y ∈ Icc (p*t+v-p*(k+1)) (p*t+v+p*(k+1)), P y)

noncomputable def cellSet (P : ℕ → Prop) (a b q p u v k : ℕ) : Finset ℕ := by
  classical
  exact (Icc (a/q+1) (b/p-1)).filter (cellActive P q p u v k)

lemma mem_cellSet {P : ℕ → Prop} {a b q p u v k t : ℕ} :
    t ∈ cellSet P a b q p u v k ↔ (a/q+1 ≤ t ∧ t ≤ b/p-1) ∧
      cellActive P q p u v k t := by
  classical
  rw [cellSet,mem_filter,mem_Icc]

noncomputable def cellHoles (P : ℕ → Prop) (a b : ℕ) : Finset ℕ := by
  classical
  exact (Icc (a+1) b).filter (fun y => ¬P y)

private def blocked (H : Finset ℕ) (r d : ℕ) : Finset ℕ :=
  (Icc 1 (2*r) ×ˢ H).image (fun z => z.2/d + z.1 - r)

private lemma blocked_card (H : Finset ℕ) (r d : ℕ) :
    (blocked H r d).card ≤ (2*r)*H.card := by
  unfold blocked
  refine card_image_le.trans ?_
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel]

/-- If a missing value lies in [d(t-r),d(t+r)), then the index t is
among at most 2r candidates obtained from its quotient by d. -/
private lemma outside_blocked {P : ℕ → Prop} {a b d r t : ℕ} (dp : 0 < d)
    (left : a < d*(t-r)) (right : d*(t+r) ≤ b)
    (ok : t ∉ blocked (cellHoles P a b) r d) (y : ℕ)
    (yl : d*(t-r) ≤ y) (yr : y < d*(t+r)) : P y := by
  classical
  by_contra miss
  have hole : y ∈ cellHoles P a b := by
    rw [cellHoles,mem_filter]
    exact ⟨mem_Icc.mpr ⟨left.trans_le yl, yr.le.trans right⟩,miss⟩
  have low : t-r ≤ y/d := (Nat.le_div_iff_mul_le dp).mpr (by
    rw [Nat.mul_comm]; exact yl)
  have high : y/d < t+r := (Nat.div_lt_iff_lt_mul dp).mpr (by
    rw [Nat.mul_comm]; exact yr)
  apply ok
  refine mem_image.mpr ⟨(t+r-y/d,y),mem_product.mpr ⟨mem_Icc.mpr ?_,hole⟩,?_⟩
  · dsimp
    omega
  · dsimp
    omega

/-- Two windows of common radius p(k+1) around shifted multiples of q
and p. Discarding 6(k+1) indices at each end keeps both windows inside
(a,b]. Each missing value then blocks at most 12(k+1) indices per window. -/
theorem cell_count (P : ℕ → Prop) (a b q p u v k : ℕ)
    (qp : 0 < q) (ord : q ≤ p) (size : p ≤ 3*q) (uv : u ≤ v) (vp : v < p) :
    b/p ≤ a/q + (cellSet P a b q p u v k).card +
      24*(k+1)*((cellHoles P a b).card+1) := by
  classical
  let r := 6*(k+1)
  let H := cellHoles P a b
  let J := Icc (a/q+1+r) (b/p-r)
  have pp : 0 < p := qp.trans_le ord
  have rp : 3*(k+1) ≤ r := by unfold r; omega
  have pad : p*(k+1)+p ≤ q*r := by
    calc
      p*(k+1)+p = p*(k+2) := (Nat.mul_succ p (k+1)).symm
      _ ≤ (3*q)*(k+2) := Nat.mul_le_mul_right _ size
      _ = q*(3*(k+2)) := by ac_rfl
      _ ≤ q*r := Nat.mul_le_mul_left _ (by unfold r; omega)
  have pad' : p*(k+1)+p ≤ p*r := pad.trans (Nat.mul_le_mul_right _ ord)
  have cover : J ⊆ (cellSet P a b q p u v k ∪ blocked H r q) ∪ blocked H r p := by
    intro t ht
    obtain ⟨lo,hi⟩ := mem_Icc.mp ht
    have apos := Nat.zero_le (a/q)
    have left : a < q*(t-r) := by
      rw [Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul qp).mp (by omega)
    have right : p*(t+r) ≤ b := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le pp).mp (by omega)
    rw [mem_union,mem_union]
    by_cases upper : t ∈ blocked H r p
    · exact Or.inr upper
    by_cases lower : t ∈ blocked H r q
    · exact Or.inl (Or.inr lower)
    refine Or.inl (Or.inl ?_)
    refine mem_cellSet.mpr ⟨by omega,by omega,?_,?_⟩
    · intro y hy
      obtain ⟨yl,yr⟩ := mem_Icc.mp hy
      refine outside_blocked qp left ((Nat.mul_le_mul_right _ ord).trans right)
        lower y ?_ ?_
      · rw [Nat.mul_sub]
        omega
      · rw [Nat.mul_add]
        omega
    · intro y hy
      obtain ⟨yl,yr⟩ := mem_Icc.mp hy
      refine outside_blocked pp (left.trans_le (Nat.mul_le_mul_right _ ord)) right
        upper y ?_ ?_
      · rw [Nat.mul_sub]
        omega
      · rw [Nat.mul_add]
        omega
  have bound : J.card ≤ (cellSet P a b q p u v k).card + (2*r)*H.card + (2*r)*H.card :=
    (card_le_card cover).trans <| (card_union_le _ _).trans <| Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add_left (blocked_card H r q) _))
      (blocked_card H r p)
  unfold J at bound
  rw [Nat.card_Icc,Nat.mul_assoc 2 r] at bound
  unfold r at bound
  rw [Nat.mul_assoc 6] at bound
  change b/p ≤ a/q + (cellSet P a b q p u v k).card + 24*(k+1)*(H.card+1)
  rw [Nat.mul_assoc 24,Nat.mul_add (k+1)]
  omega

#print axioms cell_count
end Credit357
