import Upper

namespace E552.Gap

/-- Equality in the two-step bound forces regularity and a common
    neighbor for every pair of distinct vertices. -/
theorem full_pairs {q N : Nat} {G : Rows} (h : Avoid N ((q-1)^2) G)
    (ord : N = (q-1)^2 + q) (q2 : 2 ≤ q) :
    (∀ x, x < N → (G x).length = q) ∧
    (∀ x, x < N → ∀ y, y < N → x ≠ y → ∃ z, z ∈ G x ∧ z ∈ G y) := by
  have size : q * (q - 1) + 1 = N := by
    have mul := Nat.succ_mul (q-1) (q-1)
    rw [show (q-1).succ = q by omega] at mul
    rw [mul, ord, Nat.pow_two]
    omega
  have high : ∀ x, x < N → q ≤ (G x).length := by
    intro x hx
    have := h.high x hx
    omega
  have reg : ∀ x, x < N → (G x).length = q := by
    intro x hx
    have step := twoStep h ord x hx
    have upper : (G x).length * (q - 1) ≤ q * (q - 1) := by omega
    exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right upper (by omega)) (high x hx)
  refine ⟨reg, ?_⟩
  intro x hx y hy hxy
  let L := x :: (G x).flatMap (fun z => (G z).erase x)
  have nd : L.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, branches h x hx (G x) (h.nodup x hx) (fun _ e => e)⟩
    intro hm
    obtain ⟨z, hz, hmz⟩ := List.mem_flatMap.mp hm
    exact (h.nodup z (h.bound x hx z hz)).not_mem_erase hmz
  have sub : L ⊆ List.range N := by
    intro w hw
    apply List.mem_range.mpr
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hx
    · obtain ⟨z, hz, hwz⟩ := List.mem_flatMap.mp hw
      exact h.bound z (h.bound x hx z hz) w (List.mem_of_mem_erase hwz)
  have count (zs : List Nat) (hs : zs ⊆ G x) :
      (zs.flatMap (fun z => (G z).erase x)).length = zs.length * (q-1) := by
    induction zs with
    | nil => simp
    | cons z zs ih =>
      have hz : z ∈ G x := hs (List.mem_cons.mpr (.inl rfl))
      have rest : zs ⊆ G x := fun _ e => hs (List.mem_cons.mpr (.inr e))
      rw [List.flatMap_cons, List.length_append, List.length_erase_of_mem (h.symm x hx z hz),
          reg z (h.bound x hx z hz), ih rest, List.length_cons, Nat.succ_mul, Nat.add_comm]
  have len : L.length = N := by
    unfold L
    rw [List.length_cons, count (G x) (fun _ e => e), reg x hx]
    exact size
  have mem : y ∈ L := by
    by_cases hm : y ∈ L
    · exact hm
    exfalso
    have hd : (y :: L).Nodup := List.nodup_cons.mpr ⟨hm, nd⟩
    have hs : y :: L ⊆ List.range N := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact List.mem_range.mpr hy
      · exact sub hw
    have bound := hd.length_le_of_subset hs
    rw [List.length_cons, len, List.length_range] at bound
    omega
  rcases List.mem_cons.mp mem with eq | hm
  · exact False.elim (hxy eq.symm)
  · obtain ⟨z, hz, hyz⟩ := List.mem_flatMap.mp hm
    exact ⟨z, hz, h.symm z (h.bound x hx z hz) y (List.mem_of_mem_erase hyz)⟩

end E552.Gap
