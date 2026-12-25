import Against
noncomputable section
namespace E1189.Construct.Data.Against
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq Q] [LinearOrder P] {d : Data I P Q}
variable (a : d.Against)

/-! # Domain accounting from arbitrary reassignment

All estimates use the concrete unary, trigger and mixed label sets.
Availability, axis, prescribed target, and repetitions are accounted for
before projecting to the large-prime coordinate.
-/

/-- If two assignments of the local coordinates differ, the shared
matches cannot include any trigger from a differing axis. -/
theorem overlap (p : P) (v w : Option (Fin 20) → ℕ) (j : Option (Fin 20))
    (diff : v j ≠ w j) :
    (a.matching p v).card + (a.matching p w).card +
      (univ.filter fun u => d.axis p u = j).card ≤ 2 * d.h p := by
  let L := a.matching p v
  let M := a.matching p w
  let J := univ.filter fun u => d.axis p u = j
  have dis : Disjoint (L ∩ M) J := by
    apply disjoint_left.mpr
    intro u hu hj
    have he := (mem_filter.mp hj).2
    have hv := (mem_filter.mp (mem_inter.mp hu).1).2
    have hw := (mem_filter.mp (mem_inter.mp hu).2).2
    unfold matchTrig at hv hw
    apply diff
    rw [← he]
    exact hv.symm.trans hw
  have upper := card_le_univ ((L ∩ M) ∪ J)
  rw [card_union_of_disjoint dis, Fintype.card_fin] at upper
  have lower := card_le_univ (L ∪ M)
  rw [Fintype.card_fin] at lower
  have add := card_union_add_card_inter L M
  change L.card + M.card + J.card ≤ 2 * d.h p
  omega

theorem unique (tall : ∀ p, 200 ≤ d.h p)
    (balanced : ∀ p j, d.h p / 21 ≤ (univ.filter fun u => d.axis p u = j).card) :
    ∀ i p, d.group p = i → ∀ x y v w,
      a.eligible i p x v → a.eligible i p y w → x = y ∧ v = w := by
  intro i p _ x y v w e f
  unfold eligible at e f
  have same (j : Option (Fin 20)) :
      localVal (d:=d) (i:=i) x v j = localVal (d:=d) (i:=i) y w j := by
    by_contra off
    have cap := a.overlap p _ _ j off
    have hb := balanced p j
    have hp := tall p
    omega
  exact ⟨Fin.ext (same none), funext fun j => same (some j)⟩

theorem from_missing {p : P} (none : a.missing p = 0) :
    (∀ u, a.on (d.single ⟨p,u⟩)) ∧ (∀ u, a.on (d.trigger ⟨p,u⟩)) := by
  unfold missing at none
  have single : a.singlesOn p = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,Fintype.card_fin]
    omega
  have trig : a.trigOn p = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,Fintype.card_fin]
    omega
  constructor
  · intro u
    have hm : u ∈ a.singlesOn p := single.symm ▸ mem_univ _
    exact (mem_filter.mp hm).2
  · intro u
    have hm : u ∈ a.trigOn p := trig.symm ▸ mem_univ _
    exact (mem_filter.mp hm).2

theorem cutMixed_le (p : P) (o : a.Outcome) :
    (a.cutMixed p o).card ≤ Random.X a.hit p o := by
  unfold cutMixed Random.X hit
  exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

theorem raw (w : d.Gate) (s : I → Vector) (o : a.Outcome) (p : P) :
    d.p p ≤ (a.dom w s o p).card + (a.singlesOn p).card +
      (a.matching p (localVal (d:=d) (i:=d.group p) (w (d.group p)) (s (d.group p)))).card +
      Random.X a.hit p o := by
  let v := localVal (d:=d) (i:=d.group p) (w (d.group p)) (s (d.group p))
  let old := a.cutSingle p ∪ a.cutTrig p v
  let all := old ∪ a.cutMixed p o
  have sub : range (d.p p) ⊆ a.dom w s o p ∪ all := by
    intro x hx
    by_cases h : x ∈ all
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  have cap := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at cap
  have c1 : (a.cutSingle p).card ≤ (a.singlesOn p).card := card_image_le
  have c2 : (a.cutTrig p v).card ≤ (a.matching p v).card := card_image_le
  have c3 := a.cutMixed_le p o
  have m : old.card ≤ (a.cutSingle p).card + (a.cutTrig p v).card := card_union_le _ _
  have k : all.card ≤ old.card + (a.cutMixed p o).card := card_union_le _ _
  change d.p p ≤ (a.dom w s o p).card + (a.singlesOn p).card + (a.matching p v).card +
      Random.X a.hit p o
  omega

theorem account (ok : d.Fits) (w : d.Gate) (s : I → Vector) (o : a.Outcome) (p : P) :
    d.R p + Random.A d.t p + a.missing p ≤ (a.dom w s o p).card + Random.X a.hit p o := by
  have raw := a.raw w s o p
  let v := localVal (d:=d) (i:=d.group p) (w (d.group p)) (s (d.group p))
  have hits : (a.matching p v).card ≤ (a.trigOn p).card := card_filter_le _ _
  have hu := card_le_univ (a.singlesOn p)
  have ht := card_le_univ (a.trigOn p)
  rw [Fintype.card_fin] at hu ht
  have h : d.singles p + d.h p + d.A p + d.R p = d.p p := by
    have hi := ok.large p
    unfold singles
    omega
  change d.R p + d.A p + a.missing p ≤ _
  unfold missing
  dsimp [v] at hits
  omega

theorem space (ok : d.Fits) (room : P → ℕ) (maxR : ℕ)
    (big : ∀ q, d.R q ≤ maxR)
    (margin : ∀ p, 100 * (room p + d.R p * (2 * maxR)) ≤ d.h p)
    (w : d.Gate) (s : I → Vector) (o : a.Outcome) (p : P)
    (light : 100 * Random.X a.hit p o < d.h p)
    (ne : ¬ a.eligible (d.group p) p (w (d.group p)) (s (d.group p)))
    (F : Finset P) (few : F.card ≤ 2) :
    room p + d.R p * (∑ q ∈ F, d.R q) ≤ (a.dom w s o p).card := by
  have ub : (∑ q ∈ F, d.R q) ≤ 2 * maxR := by
    apply le_trans (sum_le_card_nsmul _ _ maxR (fun i _ => big i))
    rw [nsmul_eq_mul]
    simp only [Nat.cast_id]
    exact Nat.mul_le_mul_right _ few
  apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (d.R p) ub) (room p))
  have raw := a.raw w s o p
  have h : d.singles p + d.h p + d.A p + d.R p = d.p p := by
    have hi := ok.large p
    unfold singles
    omega
  have hu := card_le_univ (a.singlesOn p)
  rw [Fintype.card_fin] at hu
  unfold eligible at ne
  have mg := margin p
  omega

#print axioms unique
#print axioms from_missing
#print axioms account
#print axioms space

end E1189.Construct.Data.Against

