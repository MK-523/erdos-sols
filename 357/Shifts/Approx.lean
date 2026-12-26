import Zero
noncomputable section
namespace Echo357
open Finset
set_option maxHeartbeats 3000000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

/-- Mirrors exceptions on the other side of the trigonometric sum. -/
lemma absolute_tail {A B C D : Finset G} (T : Finset G)
    (hB : Thin B) (hD : Thin D) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u)
    (bad : (∀ t ∈ T, (N:ℝ)*hits A B C D t + u ≤ predict A B C D s t) ∨
           (∀ t ∈ T, predict A B C D s t + u ≤ (N:ℝ)*hits A B C D t)) :
    (T.card:ℝ)*u^2 ≤ s^2 * ((N:ℝ)*C.card*(B.card+(C.card:ℝ))) *
      ((N:ℝ)*(D.card+(T.card:ℝ))) := by
  rcases bad with h|h
  · exact exceptions T hB hD hs hu h
  by_cases emp : T = ∅
  · rw [emp,card_empty,Nat.cast_zero,zero_mul]
    positivity
  have tp : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr emp)
  let R := (high A s)ᶜ
  have h1 : (T.card:ℝ)*u ≤ ‖∑ t ∈ T, omitted A B C D R t‖ := by
    calc
      _ = ∑ _ ∈ T, u := by simp
      _ ≤ ∑ t ∈ T, (omitted A B C D R t).re := by
        refine sum_le_sum fun t ht => ?_
        unfold R
        rw [← total_error]
        linarith [h t ht]
      _ ≤ _ := by rw [← Complex.re_sum]; exact Complex.re_le_norm _
  have sm (r : G) (hr : r ∈ R) : ‖coeff A r‖ ≤ s := by
    by_contra! b
    exact mem_compl.mp hr (mem_filter.mpr ⟨mem_univ _,b⟩)
  have sq := (pow_le_pow_left₀ (by positivity) h1 2).trans (tail_square T R hB hD hs sm)
  apply le_of_mul_le_mul_left _ tp
  convert sq using 1 <;> ring

lemma numerical_tail {n e y L M t : ℝ}
    (np : 0 < n) (_ep : 0 < e) (tp : 0 ≤ t) (mp : 0 < M) (lp : 0 < L)
    (ms : M ≤ 5*n^2) (cut : L*y^2 ≤ 9*M) (budget : 720 ≤ e^2*L)
    (h : t*(e*M*n^2/2)^2 ≤ y^2*(M*n*(n+n))*(M*(n+t))) :
    e^2*L*t ≤ 720*n := by
  have cc : L*y^2 ≤ 45*n^2 := by linarith
  have b := mul_le_mul_of_nonneg_right cc
    (show 0 ≤ (M*n*(n+n))*(M*(n+t)) by positivity)
  have u : e^2*L*t ≤ 360*(n+t) := by
    apply le_of_mul_le_mul_right _ (show 0 < M^2*n^4 by positivity)
    linarith only [b,mul_le_mul_of_nonneg_left h lp.le]
  linarith only [u,mul_le_mul_of_nonneg_right budget tp]

theorem two_tail {A B C D : Finset G} {n e y L : ℝ}
    (hB : Thin B) (hD : Thin D) (np : 0 < n) (ep : 0 < e) (yp : 0 ≤ y) (lp : 0 < L)
    (bn : B.card ≤ n) (cn : C.card ≤ n) (dn : D.card ≤ n)
    (ms : (N:ℝ) ≤ 5*n^2) (cut : L*y^2 ≤ 9*(N:ℝ)) (budget : 720 ≤ e^2*L) :
    ∃ E : Finset G, e^2*L*E.card ≤ 1440*n ∧
      ∀ t ∉ E, |(N:ℝ)*hits A B C D t - predict A B C D y t| ≤ e*N*n^2/2 := by
  let u := e*N*n^2/2
  let P := univ.filter (fun t => (N:ℝ)*hits A B C D t + u ≤ predict A B C D y t)
  let Q := univ.filter (fun t => predict A B C D y t + u ≤ (N:ℝ)*hits A B C D t)
  have step (T : Finset G)
      (bad : (∀ t ∈ T, (N:ℝ)*hits A B C D t + u ≤ predict A B C D y t) ∨
             (∀ t ∈ T, predict A B C D y t + u ≤ (N:ℝ)*hits A B C D t)) :
      e^2*L*T.card ≤ 720*n := by
    apply numerical_tail np ep (by positivity) (by exact_mod_cast NeZero.pos N) lp ms cut budget
    apply (absolute_tail T hB hD yp (show 0 ≤ u by unfold u; positivity) bad).trans
    gcongr
  have p := step P (Or.inl (fun _ h => (mem_filter.mp h).2))
  have q := step Q (Or.inr (fun _ h => (mem_filter.mp h).2))
  refine ⟨P ∪ Q,?_,?_⟩
  · have hh : ((P ∪ Q).card:ℝ) ≤ (P.card:ℝ)+Q.card := by exact_mod_cast card_union_le P Q
    linarith only [p,q,mul_le_mul_of_nonneg_left hh (show 0 ≤ e^2*L by positivity)]
  intro t ht
  simp only [P,Q,mem_union,mem_filter,mem_univ,true_and,not_or,not_le] at ht
  change |(N:ℝ)*hits A B C D t - predict A B C D y t| ≤ u
  exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩

#print axioms two_tail
end Echo357
