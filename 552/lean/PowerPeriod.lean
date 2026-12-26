import Init

namespace E552.Gap

/-- Among m+1 powers of 2 some two have the same residue.
For odd m the earlier power can be cancelled from their difference. -/
theorem odd_period {m : Nat} (odd : m % 2 = 1) (big : 1 < m) :
    ∃ t : Nat, 0 < t ∧ m ∣ 2^t - 1 := by
  have cop : Nat.Coprime m 2 := by
    apply Nat.Coprime.symm
    change Nat.gcd 2 m = 1
    rw [Nat.gcd_rec, odd, Nat.gcd_one_left]
  let residue := fun i : Nat => 2^i % m
  let powers := (List.range (m + 1)).map residue
  have sub : powers ⊆ List.range m := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    exact List.mem_range.mpr (Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one big))
  apply Classical.byContradiction
  intro bad
  have nd : powers.Nodup := by
    unfold powers List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ List.pairwise_lt_range
    intro i j hij eq
    change 2^i % m = 2^j % m at eq
    have diff : 2^j - 2^i = m * (2^j / m) - m * (2^i / m) := by
      have h := Nat.mod_add_div (2^i) m
      rw [eq] at h
      have e := Nat.add_sub_add_left (2^j % m) (m * (2^j / m)) (m * (2^i / m))
      rw [Nat.mod_add_div, h] at e
      exact e
    apply bad
    refine ⟨j-i, Nat.sub_pos_of_lt hij, (cop.pow_right i).dvd_of_dvd_mul_left ?_⟩
    rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hij), diff]
    exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  have h := nd.length_le_of_subset sub
  simp only [powers, List.length_map, List.length_range] at h
  exact Nat.not_succ_le_self m h

end E552.Gap
