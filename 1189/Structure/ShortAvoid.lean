import LayerLower

/-! A two-choice avoidance lemma. Each unresolved prime digit has p-2 forbidden
values. A family of extra boxes of total projected binary weight below one
cannot block the remaining assignments. The proof works directly over Z. -/
noncomputable section
namespace E1189.Short
open Finset Expanded
open scoped Classical
set_option maxHeartbeats 1800000

abbrev Ax := E1189.Expanded.Digit
def slots2 (t : Ax) : Finset Slot := {t} ×ˢ range (t.1-2)
def footprint (J : Finset Ax) (d : ℕ) := J.filter (fun t => radius t ∣ d)
def weight (J : Finset Ax) (d : ℕ) : ℚ := (1/2 : ℚ) ^ (footprint J d).card

lemma standard2 {t : Ax} (ht : t.1.Prime) {s : Slot} (hs : s ∈ slots2 t) : standard s := by
  obtain ⟨eq,le⟩ := mem_product.mp hs
  have := mem_range.mp le
  unfold standard
  rw [mem_singleton.mp eq]
  exact ⟨ht,by omega⟩

lemma two_lifts {t : Ax} (ht : t.1.Prime) {L : ℕ} (nd : ¬ radius t ∣ L)
    (x : ℤ) (b : Slot → ℤ) :
    ∃ y z : ℤ, x ≡ y [ZMOD (L:ℤ)] ∧ x ≡ z [ZMOD (L:ℤ)] ∧
      ¬ y ≡ z [ZMOD (radius t : ℤ)] ∧
      (∀ s ∈ slots2 t, ¬y ≡ b s [ZMOD (radius t : ℤ)]) ∧
      (∀ s ∈ slots2 t, ¬z ≡ b s [ZMOD (radius t : ℤ)]) := by
  have first (s) (h : s ∈ slots2 t) : s.1 = t := mem_singleton.mp (mem_product.mp h).1
  obtain ⟨y,xy,ay⟩ := avoid (slots2 t) (fun s h => standard2 ht h)
    (fun s hs => by rw [first s hs]; exact nd) x b
  let u : Slot := (t,t.1-2)
  have hu : standard u := ⟨ht,by change t.1-2 < t.1-1; have := ht.two_le; omega⟩
  have fresh : u ∉ slots2 t := fun h => (lt_irrefl _ (mem_range.mp (mem_product.mp h).2))
  let c := fun s => if s = u then y else b s
  have ax (s) (hs : s ∈ insert u (slots2 t)) : s.1 = t := by
    rcases mem_insert.mp hs with rfl|h
    · rfl
    · exact first s h
  obtain ⟨z,xz,az⟩ := avoid (insert u (slots2 t)) (fun s hs => by
      rcases mem_insert.mp hs with rfl|h
      · exact hu
      · exact standard2 ht h)
    (fun s hs => by rw [ax s hs]; exact nd) x c
  refine ⟨y,z,xy,xz,?_,?_,?_⟩
  · intro h
    exact az u (mem_insert_self ..) (by simpa [c,u] using h.symm)
  · intro s hs
    simpa only [first s hs] using ay s hs
  · intro s hs
    have ne : s ≠ u := by rintro rfl; exact fresh hs
    simpa only [c,if_neg ne,first s hs] using az s (mem_insert_of_mem hs)

def live (t : Ax) (a : ℕ → ℤ) (x : ℤ) (d : ℕ) :=
  radius t ∣ d → x ≡ a d [ZMOD (radius t : ℤ)]

theorem choose_lift (J : Finset Ax) (t : Ax) (ht : t ∈ J)
    (a : ℕ → ℤ) (D : Finset ℕ) (mass : ∑ d ∈ D, weight J d < 1)
    {x y : ℤ} (ne : ¬x ≡ y [ZMOD (radius t : ℤ)]) :
    ∑ d ∈ D.filter (live t a x), weight (J.erase t) d < 1 ∨
    ∑ d ∈ D.filter (live t a y), weight (J.erase t) d < 1 := by
  let W := J.erase t
  have wf d : footprint W d = (footprint J d).erase t := by
    ext s
    simp [footprint,W,and_assoc]
  have one d (_ : d ∈ D) :
      (if live t a x d then weight W d else 0) +
      (if live t a y d then weight W d else 0) ≤ 2 * weight J d := by
    have w : 0 ≤ weight W d := by unfold weight; positivity
    by_cases h : radius t ∣ d
    · have e : weight J d = weight W d * (1/2) := by
        unfold weight
        rw [wf d,← pow_succ,card_erase_add_one (show t ∈ footprint J d from mem_filter.mpr ⟨ht,h⟩)]
      have nd : ¬ (live t a x d ∧ live t a y d) :=
        fun q => ne ((q.1 h).trans (q.2 h).symm)
      rw [e]
      split_ifs <;> first | linarith | tauto
    · have e : weight W d = weight J d := by
        unfold weight
        rw [wf d,erase_eq_of_notMem (show t ∉ footprint J d from fun q => h (mem_filter.mp q).2)]
      have ex : live t a x d := fun q => (h q).elim
      have ey : live t a y d := fun q => (h q).elim
      rw [if_pos ex,if_pos ey,e,two_mul]
  have b := sum_le_sum one
  rw [sum_add_distrib,← mul_sum,← sum_filter,← sum_filter] at b
  change ∑ d ∈ D.filter (live t a x), weight W d < 1 ∨
    ∑ d ∈ D.filter (live t a y), weight W d < 1
  by_contra! h
  linarith [h.1,h.2]

theorem avoid_long (J : Finset Ax) (h : ∀ s ∈ J, s.1.Prime)
    (L : ℕ) (nd : ∀ s ∈ J, ¬radius s ∣ L) (x : ℤ)
    (a : ℕ → ℤ) (b : Slot → ℤ) (D : Finset ℕ)
    (mass : ∑ d ∈ D, weight J d < 1) :
    ∃ z : ℤ, x ≡ z [ZMOD (L:ℤ)] ∧
      (∀ t ∈ J, ∀ u ∈ slots2 t, ¬z ≡ b u [ZMOD (radius t : ℤ)]) ∧
      ∀ d ∈ D, ¬z ≡ a d [ZMOD (d : ℤ)] := by
  induction J using Finset.strongInductionOn generalizing L x D with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with rfl|hne
    · simp [weight,footprint] at mass
      exact ⟨x,Int.ModEq.refl _,by simp,by simp [mass]⟩
    obtain ⟨t,ht,lo⟩ := exists_min_image J (fun s => s.2) hne
    have ht' := h _ ht
    obtain ⟨y,z,xy,xz,ne,ay,az⟩ := two_lifts ht' (nd _ ht) x b
    let W := J.erase t
    let M := Nat.lcm L (radius t)
    have nw (u) (hu : u ∈ W) : ¬radius u ∣ M := by
      obtain ⟨nt,hj⟩ := mem_erase.mp hu
      have prime := h _ hj
      intro dv
      rcases power_lcm prime (u.2+1) L (radius t) dv with bad|bad
      · exact nd _ hj bad
      have st : standard (u,0) := ⟨prime,by change 0 < u.1-1; have := prime.two_le; omega⟩
      have st' : standard (t,0) := ⟨ht',by change 0 < t.1-1; have := ht'.two_le; omega⟩
      exact divide_radius st st' (lo _ hj) (Ne.symm nt) bad
    obtain ⟨v,xv,av,mv⟩ : ∃ v : ℤ, x ≡ v [ZMOD (L:ℤ)] ∧
        (∀ s ∈ slots2 t, ¬v ≡ b s [ZMOD (radius t : ℤ)]) ∧
        ∑ d ∈ D.filter (live t a v), weight W d < 1 := by
      rcases choose_lift J t ht a D mass ne with hy|hz
      · exact ⟨y,xy,ay,hy⟩
      · exact ⟨z,xz,az,hz⟩
    obtain ⟨w,vw,aw,no⟩ := ih W (erase_ssubset ht) (fun u hu => h _ (mem_of_mem_erase hu))
      M nw v _ mv
    have tie := vw.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right L (radius t)))
    refine ⟨w,xv.trans (vw.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left _ _))),?_,?_⟩
    · intro u hu
      rcases eq_or_ne u t with rfl|neq
      · exact fun s hs e => av s hs (tie.trans e)
      exact aw u (mem_erase.mpr ⟨neq,hu⟩)
    · intro d hd hit
      have lt : live t a v d := fun dv => tie.trans (hit.of_dvd (Int.natCast_dvd_natCast.mpr dv))
      exact no d (mem_filter.mpr ⟨hd,lt⟩) hit

#print axioms avoid_long
end E1189.Short
