import PowerSplit

namespace E552.Gap

private def units (p : Nat) : List Nat :=
  (List.range (p - 1)).map Nat.succ

private theorem units_mem {p x : Nat} : x ∈ units p ↔ 0 < x ∧ x < p := by
  rw [units, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have := List.mem_range.mp hy
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩

private theorem units_nodup (p : Nat) : (units p).Nodup := by
  rw [units, List.Nodup, List.pairwise_map]
  exact List.Pairwise.imp (fun h e => h (Nat.succ.inj e)) List.nodup_range

private theorem twice_cases {x p : Nat} (hx : x < p) :
    2*x % p = 2*x ∨ 2*x % p = 2*x - p ∧ p ≤ 2*x := by
  by_cases h : 2*x < p
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · have h' := Nat.le_of_not_gt h
    exact Or.inr ⟨(Nat.mod_eq_sub_mod h').trans (Nat.mod_eq_of_lt (by omega)), h'⟩

/-- Doubling permutes 1 through p-1 whenever p is odd. -/
private theorem twice_perm {p : Nat} (odd : p % 2 = 1) :
    ((units p).map (fun x => 2*x % p)).Perm (units p) := by
  let f := fun x : Nat => 2*x % p
  have sub : (units p).map f ⊆ units p := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hy0, hyp⟩ := units_mem.mp hy
    apply units_mem.mpr
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    change 0 < 2*y % p
    rcases twice_cases hyp with h | ⟨h, h'⟩ <;> omega
  have nd : ((units p).map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (units_nodup p)
    intro x y hx hy ne e
    have hx' := (units_mem.mp hx).2
    have hy' := (units_mem.mp hy).2
    change 2*x % p = 2*y % p at e
    rcases twice_cases hx' with h | ⟨h, h'⟩ <;>
      rcases twice_cases hy' with k | ⟨k, k'⟩ <;> omega
  apply (List.perm_ext_iff_of_nodup nd (units_nodup p)).mpr
  intro x
  refine ⟨fun h => sub h, ?_⟩
  intro hx
  apply Classical.byContradiction
  intro h
  have nd' : (x :: (units p).map f).Nodup := List.nodup_cons.mpr ⟨h,nd⟩
  have sub' : x :: (units p).map f ⊆ units p := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h'
    · exact hx
    · exact sub h'
  have hlen := nd'.length_le_of_subset sub'
  simp only [List.length_cons, List.length_map] at hlen
  exact Nat.not_succ_le_self _ hlen

private theorem perm_prod {l l' : List Nat} (h : l.Perm l') : l.prod = l'.prod := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [List.prod_cons, List.prod_cons, ih]
  | swap x y l => simp only [List.prod_cons, Nat.mul_left_comm y x]
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem double_prod (p : Nat) (l : List Nat) :
    (l.map (fun x => 2*x % p)).prod % p = (2^l.length * l.prod) % p := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, List.prod_cons,
      Nat.pow_succ', Nat.mul_assoc, Nat.mul_left_comm (2^l.length) x, ← Nat.mul_assoc]
    rw [Nat.mul_mod, Nat.mod_mod, ih, ← Nat.mul_mod]

private theorem prod_not_dvd {p : Nat} (hp : Prime p) (l : List Nat)
    (hl : ∀ x ∈ l, 0 < x ∧ x < p) : ¬p ∣ l.prod := by
  induction l with
  | nil =>
    intro h
    have := Nat.dvd_one.mp h
    have := hp.1
    omega
  | cons x l ih =>
    intro h
    rcases hp.2 x l.prod h with h1 | h2
    · obtain ⟨hx,hlx⟩ := hl x (List.mem_cons.mpr (Or.inl rfl))
      exact Nat.not_le_of_lt hlx (Nat.le_of_dvd hx h1)
    · exact ih (fun y hy => hl y (List.mem_cons.mpr (Or.inr hy))) h2

private theorem sub_dvd {p x y : Nat} (h : x % p = y % p) : p ∣ x - y := by
  have hi := Nat.mod_add_div x p
  rw [h] at hi
  have e := Nat.add_sub_add_left (y % p) (p * (x / p)) (p * (y / p))
  rw [hi, Nat.mod_add_div] at e
  rw [e]
  exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

private theorem fermat_two {p : Nat} (hp : Prime p) (odd : p % 2 = 1) :
    p ∣ 2^(p-1) - 1 := by
  have h := double_prod p (units p)
  have len : (units p).length = p-1 := by rw [units, List.length_map, List.length_range]
  rw [perm_prod (twice_perm odd), len] at h
  have e : p ∣ (2^(p-1) - 1) * (units p).prod := by
    rw [Nat.sub_mul, Nat.one_mul]
    exact sub_dvd h.symm
  exact (hp.2 _ _ e).resolve_right
    (prod_not_dvd hp (units p) (fun _ h' => units_mem.mp h'))

/-- The remainder after the linear term is a nonnegative multiple of t^2. -/
private theorem linear_expansion (t n : Nat) :
    ∃ z : Nat, (1+t)^n = 1 + n*t + t*t*z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z + n + z*t, ?_⟩
    rw [Nat.pow_succ, hz, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul,
      Nat.one_mul, Nat.succ_mul, Nat.mul_add, Nat.mul_add]
    rw [Nat.mul_assoc n t t, Nat.mul_comm n (t*t), Nat.mul_assoc (t*t) z t]
    omega

private theorem lift_step {p x a : Nat} (hx : 0 < x) (h : p^(a+1) ∣ x-1) :
    p^(a+2) ∣ x^p-1 := by
  obtain ⟨z,hz⟩ := linear_expansion (x-1) p
  rw [Nat.add_sub_of_le hx, Nat.add_assoc] at hz
  rw [hz, Nat.add_sub_cancel_left]
  apply Nat.dvd_add
  · rw [Nat.pow_succ']
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) h
  · apply Nat.dvd_mul_right_of_dvd
    apply Nat.dvd_trans (Nat.pow_dvd_pow p (show a+2 ≤ (a+1)+(a+1) by omega))
    rw [Nat.pow_add]
    exact Nat.mul_dvd_mul h h

theorem fermat_lift {p : Nat} (hp : Prime p) (odd : p % 2 = 1) (a : Nat) :
    p^(a+1) ∣ 2^((p-1)*p^a) - 1 := by
  induction a with
  | zero =>
    rw [Nat.pow_one, Nat.pow_zero, Nat.mul_one]
    exact fermat_two hp odd
  | succ a ih =>
    rw [Nat.pow_succ p a, ← Nat.mul_assoc, Nat.pow_mul]
    exact lift_step (Nat.pow_pos (by decide)) ih

end E552.Gap
