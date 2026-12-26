import Lean.Elab.Tactic.Omega

/-! Integer combination of the explicit finite inequalities in Triad.md.
The inputs from the enumerations remain hypotheses. -/
namespace Triad357

/-- Here u is an upper bound on the number of early endpoints. -/
theorem combine {n k u PF PB PW H R : Nat}
    (first : 12*k + PF + PW + 6*R ≤ 6*n + 12*u + 72)
    (f : 11*n ≤ 50*PF + 4500)
    (b : 33*n ≤ 400*PB + 36000)
    (w : 11*n ≤ 100*PW + 6700)
    (vacancies : 12*H + PB ≤ PF + 6)
    (triad : n ≤ 16*(4*H + 6*R + 122)) :
    225*k ≤ 106*n + 225*u + 6750 := by
  omega

/-- Apply the unrounded tick estimates to F, B′ and W. -/
theorem price_bounds {n PF PB PW : Nat}
    (f : 11 * (9*n/5 - 3*n/2) ≤ 15*PF + 1324)
    (b : 11 * (9*n/5 - 27*n/16) ≤ 15*PB + 1324)
    (w : 11 * (2*n - 9*n/5) ≤ 20*PW + 1320) :
    11*n ≤ 50*PF + 4450 ∧ 33*n ≤ 400*PB + 35600 ∧
    11*n ≤ 100*PW + 6600 := by
  omega

theorem sharper {n k u PF PB PW H R : Nat}
    (first : 12*k + PF + PW + 6*R ≤ 6*n + 12*u + 72)
    (f : 11*n ≤ 50*PF + 4450)
    (b : 33*n ≤ 400*PB + 35600)
    (w : 11*n ≤ 100*PW + 6600)
    (vacancies : 12*H + PB ≤ PF + 6)
    (triad : n ≤ 16*(4*H + 6*R + 27)) :
    225*k ≤ 106*n + 225*u + 4800 := by
  omega

/-- Integer form of u + 1/3 ≤ √(2n), including the empty prefix. -/
theorem early {n u : Nat} (pos : 0 < n) (h : u*(u+1) ≤ 2*n) :
    (3*u+1)*(3*u+1) ≤ 18*n := by
  by_cases hu : u = 0
  · subst u
    omega
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at h ⊢
  rw [Nat.mul_mul_mul_comm 3 u 3 u]
  omega

/-- Exact integer form of k ≤ 106n/225 + √(2n) + 21. -/
theorem bound21 {n k u PF PB PW H R : Nat}
    (pos : 0 < n) (h : u*(u+1) ≤ 2*n)
    (first : 12*k + PF + PW + 6*R ≤ 6*n + 12*u + 72)
    (f : 11 * (9*n/5 - 3*n/2) ≤ 15*PF + 1324)
    (b : 11 * (9*n/5 - 27*n/16) ≤ 15*PB + 1324)
    (w : 11 * (2*n - 9*n/5) ≤ 20*PW + 1320)
    (vacancies : 12*H + PB ≤ PF + 6)
    (triad : n ≤ 16*(4*H + 6*R + 27)) :
    (225*k - (106*n + 225*21))^2 ≤ 225^2*(2*n) := by
  obtain ⟨ff, bb, ww⟩ := price_bounds f b w
  have ha := sharper first ff bb ww vacancies triad
  have hd : 225*k - (106*n + 225*21) ≤ 75*(3*u+1) := by omega
  rw [Nat.pow_two]
  refine Nat.le_trans (Nat.mul_le_mul hd hd) ?_
  rw [Nat.mul_mul_mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left (75*75) (early pos h)) (by omega)

/-- Prefix decomposition. After a successful local prefix, induction
is applied to the tail. A final remainder shorter than 120 costs 119. -/
theorem cover {A : Nat → Nat}
    (nonneg : ∀ s t, s ≤ t → A s ≤ A t)
    (lo hi : Nat) (ord : lo ≤ hi)
    (localbound : ∀ s, lo ≤ s → s + 120 ≤ hi →
      ∃ j, 1 ≤ j ∧ j ≤ 120 ∧ A s + j ≤ A (s+j)) :
    A lo + hi ≤ A hi + lo + 119 := by
  suffices aux : ∀ n s, hi = s + n → lo ≤ s → A s + hi ≤ A hi + s + 119 from
    aux (hi-lo) lo (by omega) (by omega)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s eq hs
    by_cases h : s + 120 ≤ hi
    · obtain ⟨j,h1,h2,hj⟩ := localbound s hs h
      have tail := ih (n-j) (by omega) (s+j) (by omega) (by omega)
      omega
    · have := nonneg s hi (by omega)
      omega

/-- When the finite search also bounds the deficit on every short
failure, use that bound to cover the remainder. A is cumulative cost. -/
theorem cover_checked {A : Nat → Nat} (lo hi : Nat) (ord : lo ≤ hi)
    (scan : ∀ s, lo ≤ s → s < hi →
      (∃ j, 1 ≤ j ∧ j ≤ 120 ∧ s+j ≤ hi ∧ A s + j ≤ A (s+j)) ∨
      (hi < s + 120 ∧ A s + hi ≤ A hi + s + 25)) :
    A lo + hi ≤ A hi + lo + 25 := by
  suffices aux : ∀ n s, hi = s + n → lo ≤ s → A s + hi ≤ A hi + s + 25 from
    aux (hi-lo) lo (by omega) (by omega)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s eq hs
    by_cases endpt : s = hi
    · subst s
      omega
    rcases scan s hs (by omega) with ⟨j,h1,_,h2,h3⟩ | ⟨_,stop⟩
    · have tail := ih (n-j) (by omega) (s+j) (by omega) (by omega)
      omega
    · exact stop

/-- Account for both endpoints of I_* when deriving (2) from the scan. -/
theorem vacancy_bound {n H R : Nat} {A : Nat → Nat} {lo hi : Nat}
    (left : lo = n/2 + 1) (right : hi = max lo (9*n/16))
    (budget : A hi ≤ A lo + 4*H + 6*R)
    (scan : ∀ s, lo ≤ s → s < hi →
      (∃ j, 1 ≤ j ∧ j ≤ 120 ∧ s+j ≤ hi ∧ A s + j ≤ A (s+j)) ∨
      (hi < s + 120 ∧ A s + hi ≤ A hi + s + 25)) :
    n ≤ 16*(4*H + 6*R + 27) := by
  have cover_bound := cover_checked lo hi (by omega) scan
  omega

/-- Interval occupancy after the finite scan and disjoint-run estimate. -/
theorem local_count {A B C D K T g R L : Nat}
    (small : A ≤ L)
    (vacancies : R + B + C + g ≤ K + 1)
    (width : 3*K ≤ 4*L + 3)
    (available : D ≤ 21*g + 20*(T-D+1))
    (inside : D ≤ T)
    (test : L ≤ 4*(L-A) + 6*R + 25) :
    4*A + 6*(B+C+g) ≤ 11*L + 37 ∧ 21*D ≤ 21*g + 20*(T+1) := by
  omega

end Triad357

#print axioms Triad357.combine
#print axioms Triad357.price_bounds
#print axioms Triad357.sharper
#print axioms Triad357.early
#print axioms Triad357.bound21
#print axioms Triad357.cover
#print axioms Triad357.cover_checked
#print axioms Triad357.vacancy_bound
#print axioms Triad357.local_count
