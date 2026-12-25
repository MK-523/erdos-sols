import SharpLowerLimit

/-! # Translating eventual intervals to a sharp upper bound and back

The proposition below asks for an actual irreducible set for every
admissible pair of integers. The argument leaves this construction as an
explicit hypothesis for the forward direction.
-/

namespace E1189
open Finset Filter

def FullWindow (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < a/2 →
  ∀ᶠ x : ℕ in atTop, ∀ k : ℕ, ε * (x:ℝ) ≤ k → (k:ℝ) ≤ (a-ε) * (x:ℝ) →
    ∃ S : Finset ℕ, Irred S ∧ S.card = k ∧ ∀ d ∈ S, d ≤ x

theorem height_iff {k x : ℕ} (hk : 5 ≤ k) :
    leastModulus k ≤ x ↔ (∃ S : Finset ℕ, Irred S ∧ S.card = k ∧ ∀ d ∈ S, d ≤ x) := by
  obtain ⟨⟨S,hS,hkS,e⟩,least⟩ := exact_minimum k hk
  constructor
  · intro h
    exact ⟨S,hS,hkS,fun d hd => (le_sup (f:=id) hd).trans (e.trans_le h)⟩
  · rintro ⟨T,hT,ht,b⟩
    exact (least (show T.sup id ∈ Largest k from ⟨T,hT,ht,rfl⟩)).trans (Finset.sup_le_iff.mpr b)

theorem FullWindow.upper {a : ℝ} (h : FullWindow a) (ha : 0 < a) {c : ℝ}
    (hc : 1/a < c) :
    ∀ᶠ k : ℕ in atTop, (leastModulus k : ℝ) / (k:ℝ) < c := by
  have cp : 0 < c := (by positivity : 0 < 1/a).trans hc
  have low := (one_div_lt ha cp).mp hc
  let ε := min ((a-1/c)/2) (1/(2*c))
  have ep : 0 < ε := lt_min (by linarith) (by positivity)
  have sm : ε ≤ (a-1/c)/2 := min_le_left _ _
  have ub : ε < a/2 := by linarith [show 0 < 1/c by positivity]
  have le : ε * c ≤ 1 := by
    apply (le_div_iff₀ cp).mp
    exact (min_le_right _ _).trans (one_div_le_one_div_of_le cp (by linarith))
  have ap : 0 < a-ε := by linarith
  have gap : 0 < c - 1/(a-ε) := sub_pos.mpr ((one_div_lt ap cp).mpr (by linarith))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h ε ep ub)
  obtain ⟨K,hK⟩ := exists_nat_gt (max (1 / (c - 1/(a-ε))) ((M:ℝ)*(a-ε)))
  refine eventually_atTop.mpr ⟨max 5 K,fun k hk => ?_⟩
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hmax := max_lt_iff.mp (hK.trans_le (show (K:ℝ) ≤ k by exact_mod_cast (show K ≤ k by omega)))
  let x := ⌈(k:ℝ)/(a-ε)⌉₊
  have xlow : (k:ℝ)/(a-ε) ≤ x := Nat.le_ceil _
  have xM : M ≤ x := by
    exact_mod_cast ((le_div_iff₀ ap).mpr hmax.2.le).trans xlow
  have hi : (x:ℝ) < c*k := by
    have gt := (div_lt_iff₀ gap).mp hmax.1
    have xc : (x:ℝ) < (k:ℝ)/(a-ε)+1 := Nat.ceil_lt_add_one (by positivity)
    rw [mul_sub,mul_one_div,mul_comm (k:ℝ) c] at gt
    linarith
  have l : ε * (x:ℝ) ≤ k := by
    refine (mul_le_mul_of_nonneg_left hi.le ep.le).trans ?_
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right le kp.le).trans (one_mul _).le
  have r : (k:ℝ) ≤ (a-ε)*(x:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ ap).mp xlow
  have height := (height_iff (k:=k) (by omega)).mpr (hM x xM k l r)
  exact (div_lt_iff₀ kp).mpr ((show (leastModulus k:ℝ) ≤ x by exact_mod_cast height).trans_lt hi)

theorem fullWindow_of_upper {a : ℝ}
    (h : ∀ c : ℝ, 1/a < c → ∀ᶠ k : ℕ in atTop, (leastModulus k : ℝ) / (k:ℝ) < c) :
    FullWindow a := by
  intro ε ep es
  have ap : 0 < a-ε := by linarith
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h (1/(a-ε))
    (one_div_lt_one_div_of_lt ap (by linarith)))
  obtain ⟨X,hX⟩ := exists_nat_gt (((max K 5:ℕ):ℝ)/ε)
  refine eventually_atTop.mpr ⟨X,fun x hx k kl kr => ?_⟩
  have high : max K 5 ≤ k := by
    have ub := (div_lt_iff₀ ep).mp (hX.trans_le (show (X:ℝ) ≤ x by exact_mod_cast hx))
    rw [mul_comm] at ub
    exact_mod_cast ub.le.trans kl
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have step := (div_lt_iff₀ kp).mp (hK k (by omega))
  have top : (leastModulus k:ℝ) ≤ x := by
    apply step.le.trans
    rw [mul_comm,mul_one_div]
    exact (div_le_iff₀ ap).mpr (by rwa [mul_comm])
  apply (height_iff (by omega)).mp
  exact_mod_cast top

#print axioms FullWindow.upper
#print axioms fullWindow_of_upper
end E1189
