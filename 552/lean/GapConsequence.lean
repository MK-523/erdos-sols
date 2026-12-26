import ExactWindows

/-!
Translate the tower-index result into ordinary integer intervals. The interval
ends at b, and b+1 is a power of two. Every k in the interval has a witness
at offset b-k. This rules out a particular class of proposed sufficient
conditions for square Ramsey savings. It leaves the unrestricted existence
of arbitrarily large savings open.
-/
namespace E552.Gap

private theorem two_prime : Prime 2 := by
  refine ⟨Nat.le_refl 2, ?_⟩
  intro x y h
  by_cases hx : 2 ∣ x
  · exact Or.inl hx
  by_cases hy : 2 ∣ y
  · exact Or.inr hy
  have mx : x % 2 = 1 := by omega
  have my : y % 2 = 1 := by omega
  have hm := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod, mx, my] at hm
  contradiction

/-- All w+1 integers in [b-w,b] exceed L and are free of prime powers.
The upper endpoint has an exact Ramsey value. Each center k in the interval
has a graph avoiding both targets on k^2 + k - (b-k) vertices. -/
theorem exact_interval (L w : Nat) :
    ∃ b : Nat, L + w < b ∧ IsPrimePower (b+1) ∧
      (∀ x, b-w ≤ x → x ≤ b → ¬ IsPrimePower x) ∧
      RamseyEq (b^2) (b^2+b+1) ∧
      (∀ k, b-w ≤ k → k ≤ b →
        b-k < k ∧ ExistsAvoid (k^2+k-(b-k)) (k^2)) := by
  obtain ⟨r,t,hr,_,hw⟩ := exact_windows (L+w+1) w
  let q := 2^(2^(r+t*0))
  have hq : r+t*0 < q := Nat.lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self
  obtain ⟨value,gap,profile⟩ := hw 0
  let b := q-1
  have qb : b+1 = q := by dsimp [b]; omega
  refine ⟨b,by omega,⟨2,2^(r+t*0),two_prime,qb⟩,?_,?_,?_⟩
  · intro x hx hxb
    have bad := gap (q-x) (by omega) (by omega)
    change ¬ IsPrimePower (q-(q-x)) at bad
    rwa [show q-(q-x) = x by omega] at bad
  · change RamseyEq (b^2) (b^2+q) at value
    rwa [Nat.add_assoc, qb]
  · intro k hk hkb
    have pr := profile (b-k) (by omega)
    let z := q-(b-k+1)
    change b-k < z ∧ _ ∧ ¬ Forces (z^2+(z-(b-k))) (z^2) at pr
    have zk : z = k := by dsimp [z]; omega
    rw [zk] at pr
    refine ⟨pr.1,?_⟩
    rw [show k^2+k-(b-k) = k^2+(k-(b-k)) by omega]
    exact Classical.byContradiction fun no => pr.2.2 (forces_iff.mpr no)

/-- Even with any fixed extra margin on the left, the prime-power-free
interval can end at k+c while the square saving is strictly below c.
The first subsequent prime power lies exactly one step beyond the interval. -/
theorem gap_counterexample (L left c : Nat) :
    ∃ k : Nat, L < k-left ∧ c < k ∧
      (∀ x, k-left ≤ x → x ≤ k+c → ¬ IsPrimePower x) ∧
      IsPrimePower (k+c+1) ∧
      RamseyEq ((k+c)^2) ((k+c)^2+(k+c)+1) ∧
      ¬ Forces (k^2+k-c) (k^2) := by
  obtain ⟨b,hb,pp,gap,value,profile⟩ := exact_interval L (left+c)
  let k := b-c
  have kc : k+c = b := by dsimp [k]; omega
  have diff : b-k = c := by omega
  obtain ⟨small,witness⟩ := profile k (by omega) (by omega)
  rw [diff] at small witness
  refine ⟨k,by omega,small,?_,?_,?_,fun h => forces_iff.mp h witness⟩
  · intro x hx hy
    exact gap x (by omega) (by omega)
  · rwa [kc]
  · rwa [kc]

/-- A test based only on the absence of prime powers in [k-left,k+right]
that eventually guarantees a saving of c must have right at least c+1.
This is a necessary condition. No sufficiency for wider intervals is asserted. -/
theorem necessary_right_extension (left right c : Nat)
    (claim : ∃ L : Nat, ∀ k : Nat, L < k → c < k →
      (∀ x, k-left ≤ x → x ≤ k+right → ¬ IsPrimePower x) →
      Forces (k^2+k-c) (k^2)) :
    c < right := by
  obtain ⟨L,test⟩ := claim
  obtain ⟨k,hk,hc,gap,_,_,avoid⟩ := gap_counterexample L left c
  apply Decidable.byContradiction
  intro h
  exact avoid (test k (by omega) hc (fun x lo hi => gap x lo (by omega)))

#print axioms E552.Gap.exact_interval
#print axioms E552.Gap.gap_counterexample
#print axioms E552.Gap.necessary_right_extension
end E552.Gap

