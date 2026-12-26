import Interface

namespace E552.PowerTrace

theorem total_mono {u : W} {f g : Nat → Nat} (h : ∀ i ∈ u, f i ≤ g i) :
    total u f ≤ total u g := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons a u ih =>
    exact Nat.add_le_add (h a (by simp)) (ih fun i hi => h i (List.mem_cons.mpr (.inr hi)))

private theorem term_le {u : W} {a : Nat} (ha : a ∈ u) (f : Nat → Nat) :
    f a ≤ total u f := by
  induction u with
  | nil => simp at ha
  | cons x u ih =>
    change f a ≤ f x + total u f
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · have := ih ha
      omega

private theorem total_parity {u : W} {f g : Nat → Nat}
    (h : ∀ i ∈ u, f i % 2 = g i % 2) : total u f % 2 = total u g % 2 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change (f a + total u f) % 2 = (g a + total u g) % 2
    rw [Nat.add_mod, Nat.add_mod (g a), h a (by simp), ih fun i hi => h i (by simp [hi])]

private theorem total_two (u : W) : total u (fun _ => 2) = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change 2 + total u (fun _ => 2) = 2 * (u.length + 1)
    omega

/-- The hypotheses describe adjacency counts on cycles. The last condition
bounds the number of neighbors shared with a single nontrivial shift. -/
structure CycleData (u : W) (ν : Nat → Nat) (C : Matrix) : Prop where
  nd : u.Nodup
  lower : ∀ i ∈ u, 3 ≤ ν i
  size : total u ν = 93
  rows : ∀ i ∈ u, total u (C i) = 10
  sq : ∀ i ∈ u, ∀ j ∈ u, mul u C C i j = (if i = j then 7 else 0) + ν j
  diag : ∀ i ∈ u, C i i ≤ 2
  balance : ∀ i ∈ u, ∀ j ∈ u, ν i * C i j = ν j * C j i
  comparable : ∀ i ∈ u, ∀ j ∈ u, 0 < C i j → ν i ∣ ν j ∨ ν j ∣ ν i
  sparse : ∀ i ∈ u, ∀ t, 0 < t → t < ν i →
    total u (fun j => if ν j ∣ t then C i j else 0) ≤ 1

namespace CycleData
variable {u : W} {ν : Nat → Nat} {C : Matrix} (h : CycleData u ν C)
include h

private theorem reverse {i j : Nat} (hi : i ∈ u) (hj : j ∈ u) (hit : 0 < C i j) :
    0 < C j i := by
  have pos := Nat.mul_pos (show 0 < ν i by have := h.lower i hi; omega) hit
  rw [h.balance i hi j hj] at pos
  exact Nat.pos_of_mul_pos_left pos

private theorem short {i j : Nat} (hi : i ∈ u) (hj : j ∈ u) (lt : ν j < ν i) :
    C i j ≤ 1 := by
  have p := h.lower j hj
  have t := term_le hj (fun k => if ν k ∣ ν j then C i k else 0)
  simp only [if_pos (Nat.dvd_refl _)] at t
  exact Nat.le_trans t (h.sparse i hi (ν j) (by omega) lt)

private theorem minimalDvd {i j : Nat} (hi : i ∈ u) (hj : j ∈ u)
    (mn : MinimalLength83 (u.map ν) (ν i)) (hit : 0 < C i j) : ν i ∣ ν j := by
  rcases h.comparable i hi j hj hit with ok | rev
  · exact ok
  have low := mn.2 (ν j) (List.mem_map.mpr ⟨j,hj,rfl⟩) rev
  have p := h.lower i hi
  have eq := Nat.le_antisymm low (Nat.le_of_dvd (by omega) rev)
  rw [eq]
  exact Nat.dvd_refl _

theorem odd (a : Nat) (mn : MinimalLength83 (u.map ν) a) : a % 2 = 1 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mn.1
  have eq : mul u C C i i % 2 = total u (C i) % 2 := by
    apply total_parity
    intro j hj
    by_cases pos : 0 < C i j
    · have dv := h.minimalDvd hi hj mn pos
      have p := h.lower j hj
      have le := Nat.le_of_dvd (by omega) dv
      rcases Nat.eq_or_lt_of_le le with same | longer
      · have bp := h.balance i hi j hj
        rw [same] at bp
        have eq := Nat.mul_left_cancel (by omega) bp
        rw [← eq,Nat.mul_mod]
        have bits : C i j % 2 = 0 ∨ C i j % 2 = 1 := by omega
        rcases bits with b | b <;> rw [b] <;> decide
      · have p' := h.reverse hi hj pos
        have q := h.short hj hi longer
        rw [show C j i = 1 by omega, Nat.mul_one]
    · rw [show C i j = 0 by omega, Nat.zero_mul]
  rw [h.sq i hi i hi, if_pos rfl,h.rows i hi] at eq
  omega

theorem small (a : Nat) (mn : MinimalLength83 (u.map ν) a)
    (exception : ∃ n ∈ u.map ν, ¬ a ∣ n) : a ≤ 10 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mn.1
  obtain ⟨n,hn,notdvd⟩ := exception
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
  have ne : x ≠ i := by rintro rfl; exact notdvd (Nat.dvd_refl _)
  have le : mul u C C x i ≤ total u (C x) := by
    apply total_mono
    intro j hj
    by_cases y : 0 < C j i
    · have dv := h.minimalDvd hi hj mn (h.reverse hj hi y)
      have p := h.lower j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_dvd (by omega) dv) with same | lt
      · have zero : C x j = 0 := by
          by_cases hit : 0 < C x j
          · have mj : MinimalLength83 (u.map ν) (ν j) := same ▸ mn
            have d := h.minimalDvd hj hx mj (h.reverse hx hj hit)
            rw [← same] at d
            exact False.elim (notdvd d)
          · omega
        simp [zero]
      · exact Nat.le_trans (Nat.mul_le_mul_left _ (h.short hj hi lt)) (by simp)
    · simp [show C j i = 0 by omega]
  simpa only [h.sq x hx i hi,if_neg ne,Nat.zero_add,h.rows x hx] using le

omit h in
private theorem primeStep {a : Nat} (lo : 3 ≤ a) (hi : a ≤ 10) (odd : a % 2 = 1) :
    ∃ p, 1 < p ∧ p ∣ a ∧ ∀ m, a ∣ m → ∀ n, n ∣ m → ¬ a ∣ n → n ∣ m / p := by
  let p := if a = 9 then 3 else a
  have cases : a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 := by omega
  have dp : p ∣ a := by
    unfold p
    rcases cases with e | e | e | e <;> rw [e] <;> decide
  refine ⟨p, by unfold p; split <;> omega, dp, ?_⟩
  intro m am n nm an
  rw [Nat.dvd_div_iff_mul_dvd (Nat.dvd_trans dp am)]
  obtain ⟨k,rfl⟩ := nm
  have test : ∀ x y : Fin 10, x.val % a ≠ 0 → (x.val * y.val) % a = 0 → y.val % p = 0 := by
    unfold p
    rcases cases with e | e | e | e <;> rw [e] <;> decide +kernel
  have rem : (n % a * (k % a)) % a = 0 := by
    rw [← Nat.mul_mod, Nat.mod_eq_zero_of_dvd am]
  have step := test ⟨n % a, by have := Nat.mod_lt n (show 0 < a by omega); omega⟩
    ⟨k % a, by have := Nat.mod_lt k (show 0 < a by omega); omega⟩
    (by simpa only [Nat.mod_mod] using mt Nat.dvd_of_mod_eq_zero an) rem
  change k % a % p = 0 at step
  rw [Nat.mod_mod_of_dvd k dp] at step
  obtain ⟨t,eq⟩ := Nat.dvd_of_mod_eq_zero step
  refine ⟨t, ?_⟩
  rw [eq,← Nat.mul_assoc,Nat.mul_comm n p]

omit h in
private theorem exceptSum (u : W) (ν : Nat → Nat) (a : Nat) :
    (exceptionalLengths83 (u.map ν) a).sum =
      total u (fun x => if a ∣ ν x then 0 else ν x) := by
  unfold exceptionalLengths83 total
  induction u with
  | nil => rfl
  | cons x u ih =>
    simp only [decide_not] at ih
    by_cases test : a ∣ ν x <;> simp [test,ih]

theorem few (a : Nat) (mn : MinimalLength83 (u.map ν) a) (small : a ≤ 10) :
    (exceptionalLengths83 (u.map ν) a).sum ≤ 10 := by
  have odd := h.odd a mn
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mn.1
  obtain ⟨p,hp,dp,shift⟩ := primeStep (h.lower i hi) small odd
  have bound (j : Nat) (hj : j ∈ u) (hit : 0 < C i j) :
      total u (fun x => if ν i ∣ ν x then 0 else C j x) ≤ 1 := by
    have ij := h.minimalDvd hi hj mn hit
    have pos := h.lower j hj
    have le := Nat.le_of_dvd (show 0 < ν j by omega) (Nat.dvd_trans dp ij)
    refine Nat.le_trans ?_ (h.sparse j hj (ν j / p) (Nat.div_pos le (by omega))
      (Nat.div_lt_self (by omega) hp))
    apply total_mono
    intro x hx
    by_cases dv : ν i ∣ ν x
    · simp [dv]
    by_cases e : 0 < C j x
    · have xj := (h.comparable j hj x hx e).resolve_left (fun d => dv (Nat.dvd_trans ij d))
      rw [if_neg dv, if_pos (shift (ν j) ij (ν x) xj dv)]
      exact Nat.le_refl _
    · simp [show C j x = 0 by omega]
  rw [exceptSum]
  calc
    _ = total u (fun x => total u (fun j => C i j * (if ν i ∣ ν x then 0 else C j x))) := by
      apply total_congr
      intro x hx
      by_cases d : ν i ∣ ν x
      · simp [d]
      · have ne : i ≠ x := by rintro rfl; exact d (Nat.dvd_refl _)
        simpa only [if_neg d, if_neg ne, Nat.zero_add, mul] using (h.sq i hi x hx).symm
    _ ≤ total u (C i) := by
      rw [exchange]
      apply total_mono
      intro j hj
      rw [total_mul]
      by_cases hit : 0 < C i j
      · exact Nat.le_trans (Nat.mul_le_mul_left _ (bound j hj hit)) (by simp)
      · simp [show C i j = 0 by omega]
    _ = 10 := h.rows i hi

omit h in
private theorem trBound {w : W} {D : Matrix} {π : Nat → Nat}
    (nd : u.Nodup) (nw : w.Nodup) (f : Folded u w C D π) :
    traces w D 1 ≤ 3 * traces u C 1 := by
  rw [← f.blockTrace nd nw 1]
  change total w (fun i => D i i) ≤ total w (fun i => total w
    (fun b => D i b * blockIndicator π b i))
  apply total_mono
  intro i hi
  have e := term_le hi (fun b => D i b * blockIndicator π b i)
  simpa [blockIndicator] using e

theorem obstruction
    (refineCounts : (∀ i ∈ u, 3 ∣ ν i) →
      ∃ (w : W) (ξ : Nat → Nat) (D : Matrix) (π : Nat → Nat),
      w.Nodup ∧ total w ξ = 93 ∧ (∀ i ∈ w, total w (D i) = 10) ∧
      (∀ i ∈ w, ∀ j ∈ w, mul w D D i j + blockIndicator π i j =
        (if i = j then 10 else 0) + ξ j) ∧ Folded u w C D π ∧ 3 ∣ tr w D) : False := by
  have lower : ∀ n ∈ u.map ν, 3 ≤ n := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
    exact h.lower i hi
  refine cycleTraceEndgame83 (L := u.map ν) h.size lower h.odd h.small h.few
    (cycleRec83 h.nd h.size h.rows h.sq) (frobenius61 C h.nd) ?_ ?_
  · rw [List.length_map,← total_two]
    exact total_mono h.diag
  · intro dv
    obtain ⟨w,ξ,D,π,nw,sz,rows,sq,f,div⟩ :=
      refineCounts (fun i hi => dv (ν i) (List.mem_map.mpr ⟨i,hi,rfl⟩))
    exact ⟨traces w D, refinedRec83 nw sz rows sq (f.blockTrace h.nd nw),
      frobenius61 D nw, trBound h.nd nw f, div⟩

end CycleData
end E552.PowerTrace
#print axioms E552.PowerTrace.CycleData.obstruction

