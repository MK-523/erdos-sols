import LargeGap
namespace E1189.HighLow
open Finset E1189.Zones

theorem rowEq {N : Finset ℕ} {a : ℕ → ℤ} {x y d m : ℕ}
    (hx : d ∈ Active T N a 3 x) (hy : d ∈ Active T N a 3 y) (div : m ∣ d/3) :
    x % m = y % m := by
  have xt := res_of_hit (mem_filter.mp hx).2.2
  have yt := res_of_hit (mem_filter.mp hy).2.2
  rw [← Nat.mod_mod_of_dvd x div, xt, ← yt, Nat.mod_mod_of_dvd y div]

theorem allT {N : Finset ℕ} {a : ℕ → ℤ} {x : ℕ}
    (big : 3 ≤ (Active T N a 3 x).card) : Active T N a 3 x = T :=
  eq_of_subset_of_card_le (filter_subset _ _) (by rw [show T.card = 3 by decide]; exact big)

theorem same6 {N : Finset ℕ} {a : ℕ → ℤ} {x y : ℕ}
    (hx : 2 ≤ (Active T N a 3 x).card) (hy : 3 ≤ (Active T N a 3 y).card) :
    x%6 = y%6 := by
  have found : ∃ d ∈ Active T N a 3 x, d ≠ 9 := by
    by_contra no
    have sub : Active T N a 3 x ⊆ {9} := by
      intro d hd
      exact mem_singleton.mpr (by by_contra h; exact no ⟨d,hd,h⟩)
    have := card_le_card sub
    rw [card_singleton] at this
    omega
  obtain ⟨d,hd,ne⟩ := found
  have ht := (mem_filter.mp hd).1
  have test : ∀ z ∈ T, z ≠ 9 → 6 ∣ z/3 := by decide
  exact rowEq hd (by rw [allT hy]; exact ht) (test d ht ne)

theorem same3 {N : Finset ℕ} {a : ℕ → ℤ} {x y : ℕ}
    (hx : 2 ≤ (Active T N a 3 x).card) (hy : 2 ≤ (Active T N a 3 y).card) :
    x%3 = y%3 := by
  let R := Active T N a 3 x
  let S := Active T N a 3 y
  have sub : R ∪ S ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
  have bound := card_le_card sub
  rw [show T.card = 3 by decide] at bound
  change 2 ≤ R.card at hx
  change 2 ≤ S.card at hy
  have := card_union_add_card_inter R S
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (R ∩ S).card by omega)
  obtain ⟨a1,b1⟩ := mem_inter.mp hd
  have test : ∀ z ∈ T, 3 ∣ z/3 := by decide
  exact rowEq a1 b1 (test d (mem_filter.mp a1).1)

theorem zone_bound {a : ℕ → ℤ} {N W : Finset ℕ} (hN : N ⊆ U)
    (n15 : res a 15 3 = 0) (n40 : res a 40 8 = 0) (hw : W ⊆ range 24)
    (gridTest : ∀ x ∈ W, 3 ≤ (Active T N a 3 x).card ∨ 5 ≤ (Active F N a 5 x).card ∨
     (45 ∈ N ∧ 2 ≤ (Active T N a 3 x).card ∧ 4 ≤ (Active F N a 5 x).card)) :
    W.card ≤ 5 := by
  have zero : 0 ∉ N := fun h => (by decide : 0 ∉ U) (hN h)
  have scoreOk := scoreBound N a n15 n40 0 zero
  have l2 := res_lt a 10 2 (by decide)
  have l4 := res_lt a 20 4 (by decide)
  have l6 := res_lt a 30 6 (by decide)
  have e0 : 0 ∈ insert 0 F := mem_insert_self _ _
  by_cases full : ∃ y ∈ W, 3 ≤ (Active T N a 3 y).card
  · obtain ⟨y, _, hy⟩ := full
    let Z := fullZone 0 (res a 10 2) (res a 20 4) (res a 30 6) (y%12)
    have sub : W ⊆ Z := by
      intro x hx
      refine mem_filter.mpr ⟨hw hx, ?_⟩
      rcases gridTest x hx with hr | hc | ⟨_,hr,hc⟩
      · left
        exact rowEq (d := 36) (by rw [allT hr]; decide) (by rw [allT hy]; decide) (by decide)
      · exact .inr (.inl (hc.trans (scoreOk x)))
      · exact .inr (.inr ⟨by rw [Nat.mod_mod_of_dvd y (by decide : 6 ∣ 12)]; exact same6 hr hy,
          hc.trans (scoreOk x)⟩)
    have cert := certFull _ e0 _ l2 _ l4 _ l6 (y%12) (mem_range.mpr (Nat.mod_lt _ (by decide)))
    have size := card_le_card sub
    by_contra too
    have eq : Z.card = 5 := (cert (show 5 ≤ Z.card by omega)).1
    omega
  · obtain ⟨r, hr, eq⟩ : ∃ r ∈ range 3, ∀ x ∈ W, 2 ≤ (Active T N a 3 x).card → x%3 = r := by
      by_cases some : ∃ y ∈ W, 2 ≤ (Active T N a 3 y).card
      · obtain ⟨y, _, hy⟩ := some
        exact ⟨y%3, mem_range.mpr (Nat.mod_lt _ (by decide)), fun _ _ hx => same3 hx hy⟩
      · exact ⟨0, by decide, fun x hx h => (some ⟨x,hx,h⟩).elim⟩
    let Z := partialZone 0 (res a 10 2) (res a 20 4) (res a 30 6) r 3
    have sub : W ⊆ Z := by
      intro x hx
      refine mem_filter.mpr ⟨hw hx, ?_⟩
      rcases gridTest x hx with ht | hc | ⟨_,ht,hc⟩
      · exact (full ⟨x,hx,ht⟩).elim
      · exact .inl (hc.trans (scoreOk x))
      · exact .inr ⟨eq x hx ht,hc.trans (scoreOk x)⟩
    have cert := certPartial _ e0 _ l2 _ l4 _ l6 r hr
    have size := card_le_card sub
    by_contra too
    have ht : Z.card = 5 := (cert (show 5 ≤ Z.card by omega)).1
    omega
