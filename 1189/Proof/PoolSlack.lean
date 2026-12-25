import ExtendedPool
/-! For systems of at least 26 moduli the candidate-pool size bound
can always be strengthened by three. -/
namespace E1189.HighLow
open Finset

set_option maxHeartbeats 50000000
set_option maxRecDepth 64000

def W60 := insert 60 G
def A60 := u55 ∪ W60

theorem core_restriction {S : Finset ℕ} (hs : Irred S) (large : 26 ≤ S.card) :
    (S ∩ A60).card ≤ 24 := by
  by_contra more
  have split : S ∩ A60 ⊆ (S ∩ u55) ∪ W60 := by
    intro d hd
    obtain ⟨hin,h⟩ := mem_inter.mp hd
    exact mem_union.mpr ((mem_union.mp h).imp_left (fun h' => mem_inter.mpr ⟨hin,h'⟩))
  have b := (card_le_card split).trans (card_union_le _ _)
  have nw : W60.card = 8 := by decide +kernel
  have nu : u55.card = 19 := by decide +kernel
  have proper : S ∩ u55 ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,by
    intro eq
    have h := card_le_card (show S ∩ u55 ⊆ u55 from inter_subset_right)
    rw [eq] at h
    omega⟩
  obtain ⟨d,hd,e⟩ := core_shape (hs.2.2 _ proper) inter_subset_right (by omega)
  have num : ∀ d ∈ ({3,4,6} : Finset ℕ), (coreSet d).card = 17 := by decide +kernel
  rw [e] at split
  have bound := card_union_le (coreSet d) W60
  rw [num d hd] at bound
  have eq : S ∩ A60 = coreSet d ∪ W60 := eq_of_subset_of_card_le split (by omega)
  have sub : coreSet d ∪ W60 ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨by
    rw [← eq]; exact inter_subset_left, by
    intro same; rw [same] at bound; omega⟩
  apply hs.2.2 _ sub
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · exact mono (by decide +kernel) augmented3
  · exact mono (by decide +kernel) augmented4
  · exact mono (by decide +kernel) augmented6

theorem survives : ∀ q ∈ range 61, 1 < q → 0 < (inside A60 q).card →
    ∃ i ∈ range ((inside A60 q).card+1), 0 < i ∧
      q ∣ i * period (elems (outside A60 q)) := by decide +kernel

theorem period_divides_val {L : ℕ} (ds : List ℕ)
    (dv : ∀ n ∈ ds, n ∣ L) : period ds ∣ L := by
  induction ds with
  | nil => exact one_dvd _
  | cons d ds ih =>
    rw [period]
    exact Nat.lcm_dvd (dv _ (by simp)) (ih (fun n hn => dv n (List.mem_cons_of_mem _ hn)))

theorem A60_stable {V : Finset ℕ} (sub : A60 ⊆ V) {q : ℕ} (hq : 1 < q) :
    A60 ⊆ peel V q := by
  unfold peel
  split
  case isFalse => exact sub
  case isTrue sep =>
    intro d hd
    refine mem_filter.mpr ⟨sub hd, ?_⟩
    intro dv
    have small : ∀ d ∈ A60, 1 < d ∧ d ≤ 60 := by decide +kernel
    have qd := Nat.le_of_dvd (show 0 < d by have := small d hd; omega) dv
    have bound : q ∈ range 61 := mem_range.mpr (by have := small d hd; omega)
    have pos : 0 < (inside A60 q).card := card_pos.mpr ⟨d,mem_filter.mpr ⟨hd,dv⟩⟩
    obtain ⟨i,hi,hpos,hdiv⟩ := survives q bound hq pos
    have big : (inside A60 q).card ≤ (inside V q).card := card_le_card (filter_subset_filter _ sub)
    have per : period (elems (outside A60 q)) ∣ period (elems (outside V q)) := by
      apply period_divides_val
      intro n hn
      exact dvd_period (mem_elems.mpr (filter_subset_filter _ sub (mem_elems.mp hn)))
    have hit := dvd_trans hdiv (Nat.mul_dvd_mul_left i per)
    have eq := sep i (mem_range.mpr (by have := mem_range.mp hi; omega))
      0 (mem_range.mpr (by omega)) (by simp [Nat.mod_eq_zero_of_dvd hit])
    omega

theorem A60_pool {x : ℕ} (big : 60 ≤ x) : A60 ⊆ pool x := by
  have step {V : Finset ℕ} (ds : List ℕ) (valid : ∀ q ∈ ds, 1 < q)
      (sub : A60 ⊆ V) : A60 ⊆ prune V ds := by
    induction ds generalizing V with
    | nil => exact sub
    | cons q qs ih =>
      exact ih (fun n hn => valid n (List.mem_cons_of_mem _ hn))
        (A60_stable sub (valid q (by simp)))
  unfold pool
  dsimp only
  apply step
  · intro q hq
    exact (mem_filter.mp (mem_elems.mp (List.mem_reverse.mp hq))).2
  · intro d hd
    have small : ∀ n ∈ A60, 1 < n ∧ n ≤ 60 := by decide +kernel
    obtain ⟨lo,hi⟩ := small d hd
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),lo⟩

theorem pool_slack {k x v : ℕ} (hk : 26 ≤ k) (hv : v ∈ Largest k) (vx : v ≤ x) :
    k + 3 ≤ (pool x).card := by
  have bound := lower26 hk hv
  obtain ⟨S,hs,hc,rfl⟩ := hv
  have sub : S ∪ A60 ⊆ pool x := union_subset ((pool_spec hs).mpr vx) (A60_pool (by omega))
  have h := card_le_card sub
  have c := card_union_add_card_inter S A60
  have a : A60.card = 27 := by decide +kernel
  have b := core_restriction hs (by omega)
  omega

#print axioms pool_slack
end E1189.HighLow
