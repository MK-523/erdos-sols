import Mass
import Forcing

noncomputable section
namespace Echo357
open Finset
set_option maxHeartbeats 2400000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

omit [NeZero N] in
lemma thin_restrict {P Q : Finset G} (e : P ⊆ Q) (h : Thin Q) :
    Thin P := fun x a y b u c v d => h x (e a) y (e b) u (e c) v (e d)

omit [NeZero N] in
lemma remote_pairs {C P X : Finset G} (h : Thin X)
    (cx : C ⊆ X) (px : P ⊆ X) (sep : Disjoint C P) :
    hits C P C P 0 = C.card * P.card := by
  classical
  have inner (a : G × G) (ha : a ∈ C ×ˢ P) :
      (∑ b ∈ C ×ˢ P, if a.1-a.2-(b.1-b.2)=0 then 1 else 0) = (1:ℕ) := by
    rw [sum_eq_single_of_mem a ha]
    · simp
    · intro b hb ne
      apply if_neg
      intro e
      obtain ⟨a1,a2⟩ := mem_product.mp ha
      obtain ⟨b1,b2⟩ := mem_product.mp hb
      have neq : a.1 ≠ a.2 := fun z => disjoint_left.mp sep a1 (z.symm ▸ a2)
      have q := h _ (cx a1) _ (px a2) _ (cx b1) _ (px b2) (sub_eq_zero.mp e) neq
      exact ne (Prod.ext q.1 q.2).symm
  unfold hits
  rw [sum_congr rfl inner]
  simp

lemma remote_energy {C P X : Finset G} (h : Thin X)
    (cx : C ⊆ X) (px : P ⊆ X) (sep : Disjoint C P) :
    ∑ r : G, ‖cross C P r‖^2 = (N:ℝ) * (C.card * (P.card:ℝ)) := by
  rw [norm_square,remote_pairs h cx px sep,Nat.cast_mul]

variable {ι : Type} [DecidableEq ι]

def windows (P : Finset G) (label : G → ι) (i : ι) : Finset G :=
  P.filter fun a => label a = i

def dispersion (C P : Finset G) (B : Finset ι) (label : G → ι) (r : G) : ℝ :=
  (∑ i ∈ B, ‖cross C (windows P label i) r‖^2) - ‖cross C P r‖^2

lemma dispersion_sum {C P X : Finset G} (h : Thin X) (cx : C ⊆ X)
    (px : P ⊆ X) (sep : Disjoint C P)
    {B : Finset ι} {label : G → ι} (labels : ∀ x ∈ P, label x ∈ B) :
    ∑ r : G, dispersion C P B label r = 0 := by
  have count : (P.card:ℝ) = ∑ i ∈ B, ((windows P label i).card:ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise labels
  have e (i : ι) : ∑ r : G, ‖cross C (windows P label i) r‖^2 =
      (N:ℝ) * (C.card * ((windows P label i).card:ℝ)) := by
    have w : windows P label i ⊆ P := filter_subset _ _
    exact remote_energy h cx (w.trans px) (sep.mono_right w)
  unfold dispersion
  rw [sum_sub_distrib, sum_comm, remote_energy h cx px sep, count]
  simp only [e, mul_sum, sub_self]

/-- The contribution of any set of frequencies containing zero.
No coefficient bound is needed on the individual small windows. -/
lemma dispersion_head (C P R : Finset G) (B : Finset ι)
    (label : G → ι) (zero : 0 ∈ R) :
    (∑ r ∈ R, dispersion C P B label r) ≤
      (∑ r ∈ R, ‖coeff C r‖^2) * (∑ i ∈ B, ((windows P label i).card:ℝ)^2)
        - (C.card:ℝ)^2 * (P.card:ℝ)^2 := by
  unfold dispersion
  rw [sum_sub_distrib, sum_mul]
  apply sub_le_sub
  · refine sum_le_sum fun r _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [abs_cross, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (coeff_bound _ r) 2) (sq_nonneg _)
  · have s := single_le_sum (f:=fun r => ‖cross C P r‖^2)
      (fun r _ => sq_nonneg _) zero
    apply le_trans _ s
    simp [abs_cross,coeff,mul_pow]

/-- Cancellation in the complement of every sufficiently small set of modes,
even after forcing an arbitrary additional set of modes into the head if its
energy is sufficiently small. -/
theorem forced_dispersion {C P X : Finset G} (h : Thin X) (cx : C ⊆ X)
    (px : P ⊆ X) (sep : Disjoint C P)
    {B : Finset ι} {label : G → ι} (labels : ∀ x ∈ P, label x ∈ B)
    (R : Finset G) (zero : 0 ∈ R) (small : 1024^R.card*C.card ≤ N) :
    (C.card:ℝ)^2 * (P.card:ℝ)^2 -
      8*N*(∑ i ∈ B, ((windows P label i).card:ℝ)^2) ≤
        ∑ r ∈ Rᶜ, dispersion C P B label r := by
  have z := sum_add_sum_compl R (dispersion C P B label)
  rw [dispersion_sum h cx px sep labels] at z
  have e := dispersion_head C P R B label zero
  have u := cell_energy C R (thin_restrict cx h) small
  have v := mul_le_mul_of_nonneg_right u (show
    0 ≤ ∑ i ∈ B, ((windows P label i).card:ℝ)^2 from
    sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [z,e,v]

#print axioms dispersion_sum
#print axioms forced_dispersion

lemma point_parseval (P : Finset G) : ∑ r : G, ‖coeff P r‖^2 = (N:ℝ)*P.card := by
  have h := norm_square P ({0} : Finset G)
  have e : hits P {0} P {0} 0 = P.card := by
    simp only [hits, sum_product, sum_singleton, sub_zero, sub_eq_zero]
    simp
  rw [e] at h
  simpa [cross,coeff] using h

def localMass (P : Finset G) (B : Finset ι) (label : G → ι) (r : G) :=
    ∑ i ∈ B, ‖coeff (windows P label i) r‖^2

lemma local_parseval {P : Finset G} {B : Finset ι} {label : G → ι}
    (labels : ∀ x ∈ P, label x ∈ B) :
    ∑ r : G, localMass P B label r = (N:ℝ)*P.card := by
  have count : (P.card:ℝ) = ∑ i ∈ B, ((windows P label i).card:ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise labels
  unfold localMass
  rw [sum_comm,count,mul_sum]
  simp only [point_parseval]

lemma dispersion_eq (C P : Finset G) (B : Finset ι) (label : G → ι) (r : G) :
    dispersion C P B label r =
    ‖coeff C r‖^2*(localMass P B label r - ‖coeff P r‖^2) := by
  simp only [dispersion,abs_cross,mul_pow,localMass,mul_sub,mul_sum]

def band (C P R : Finset G) (B : Finset ι) (label : G → ι)
    (s t : ℝ) : Finset G :=
  Rᶜ.filter fun r => s < ‖coeff C r‖^2 ∧
    t < localMass P B label r - ‖coeff P r‖^2

lemma band_loss {C P R : Finset G} {B : Finset ι} {label : G → ι}
    (labels : ∀ x ∈ P, label x ∈ B)
    {s t : ℝ} (sp : 0 ≤ s) (tp : 0 ≤ t) :
    (∑ r ∈ Rᶜ, dispersion C P B label r) ≤
      (∑ r ∈ band C P R B label s t, dispersion C P B label r)
        + (s*(N*P.card)+t*(N*C.card)) := by
  have sub : band C P R B label s t ⊆ Rᶜ := filter_subset _ _
  rw [←sum_sdiff sub, add_comm _ (∑ r ∈ band C P R B label s t, dispersion C P B label r)]
  apply add_le_add_right
  rw [←local_parseval labels, ←point_parseval C, mul_sum, mul_sum, ←sum_add_distrib]
  have mpos (r : G) : 0 ≤ localMass P B label r := sum_nonneg (fun _ _ => sq_nonneg _)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (Rᶜ \ band C P R B label s t))
    (fun r _ _ => add_nonneg (mul_nonneg sp (mpos r)) (mul_nonneg tp (sq_nonneg _))))
  refine sum_le_sum fun r hr => ?_
  obtain ⟨a,b⟩ := mem_sdiff.mp hr
  rw [dispersion_eq,mul_sub]
  by_cases low : s < ‖coeff C r‖^2
  · have d : localMass P B label r - ‖coeff P r‖^2 ≤ t :=
      le_of_not_gt (fun g => b (mem_filter.mpr ⟨a,low,g⟩))
    have q := mul_le_mul_of_nonneg_left d (sq_nonneg ‖coeff C r‖)
    linarith only [q,mul_nonneg sp (mpos r)]
  · have q := mul_le_mul_of_nonneg_right (le_of_not_gt low) (mpos r)
    linarith only [q,mul_nonneg tp (sq_nonneg ‖coeff C r‖),
      mul_nonneg (sq_nonneg ‖coeff C r‖) (sq_nonneg ‖coeff P r‖)]

/-- A finite necessary condition for Sidon mark sets, directly at zero shift.
One can exclude any small family of Fourier modes, and keep only frequencies
with large modulus on C and large negative cross-correlation between windows. -/
theorem zero_band {C P X : Finset G} (h : Thin X) (cx : C ⊆ X)
    (px : P ⊆ X) (sep : Disjoint C P)
    {B : Finset ι} {label : G → ι} (labels : ∀ x ∈ P, label x ∈ B)
    (R : Finset G) (zero : 0 ∈ R) (small : 1024^R.card*C.card ≤ N)
    {s t : ℝ} (sp : 0 ≤ s) (tp : 0 ≤ t) :
    (C.card:ℝ)^2 * (P.card:ℝ)^2 -
      8*N*(∑ i ∈ B, ((windows P label i).card:ℝ)^2) -
      N*(s*P.card+t*C.card) ≤
      ∑ r ∈ band C P R B label s t,
        ‖coeff C r‖^2*(localMass P B label r - ‖coeff P r‖^2) := by
  have z := (forced_dispersion h cx px sep labels R zero small).trans (band_loss labels sp tp)
  simp only [dispersion_eq] at z
  linarith only [z]

#print axioms point_parseval
#print axioms band_loss
#print axioms zero_band

def bigModes (C P : Finset G) (B : Finset ι) (label : G → ι) (U : ℝ) : Finset G :=
  univ.filter fun r => U < ‖coeff C r‖^2 + localMass P B label r

lemma bigModes_lt {C P X : Finset G} (h : Thin X)
    (cx : C ⊆ X) (px : P ⊆ X)
    (B : Finset ι) (label : G → ι) {U : ℝ} {L : ℕ}
    (lp : 0 < L) (room : 1024^L * X.card ≤ N)
    (ub : 8*N*((B.card:ℝ)+1) ≤ L*U) :
    (bigModes C P B label U).card < L := by
  by_contra! big
  obtain ⟨R,sub,rs⟩ := exists_subset_card_eq big
  have each (D : Finset G) (dx : D ⊆ X) : ∑ r ∈ R, ‖coeff D r‖^2 ≤ 8*(N:ℝ) := by
    apply cell_energy _ _ (thin_restrict dx h)
    rw [rs]
    exact (Nat.mul_le_mul_left _ (card_le_card dx)).trans room
  have localSum : ∑ r ∈ R, localMass P B label r ≤ B.card*(8*(N:ℝ)) := by
    unfold localMass
    rw [sum_comm]
    calc
      _ ≤ ∑ _i ∈ B, 8*(N:ℝ) := sum_le_sum (fun i _ =>
        each (windows P label i) ((filter_subset _ _).trans px))
      _ = _ := by simp
  have rise : ∑ _r ∈ R, U < ∑ r ∈ R, (‖coeff C r‖^2 + localMass P B label r) :=
    sum_lt_sum_of_nonempty (card_pos.mp (rs.symm ▸ lp)) (fun _ g => (mem_filter.mp (sub g)).2)
  rw [sum_const,nsmul_eq_mul,rs,sum_add_distrib] at rise
  linarith only [rise,ub,localSum,each _ cx]

def middle (C P : Finset G) (B : Finset ι) (label : G → ι)
    (s t U : ℝ) : Finset G :=
  band C P (insert 0 (bigModes C P B label U)) B label s t

theorem middle_size {C P X : Finset G} (h : Thin X) (cx : C ⊆ X)
    (px : P ⊆ X) (sep : Disjoint C P)
    {B : Finset ι} {label : G → ι} (labels : ∀ x ∈ P, label x ∈ B)
    {s t U : ℝ} (sp : 0 ≤ s) (tp : 0 ≤ t)
    {L : ℕ} (lp : 0 < L) (room : 1024^L * X.card ≤ N)
    (ub : 8*N*((B.card:ℝ)+1) ≤ L*U) :
    4*((C.card:ℝ)^2 * (P.card:ℝ)^2 -
      8*N*(∑ i ∈ B, ((windows P label i).card:ℝ)^2) -
      N*(s*P.card+t*C.card)) ≤ (middle C P B label s t U).card * U^2 := by
  let R := insert (0:G) (bigModes C P B label U)
  have size : R.card ≤ L := (card_insert_le _ _).trans (bigModes_lt h cx px B label lp room ub)
  have small : 1024^R.card*C.card ≤ N :=
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) size) (card_le_card cx)).trans room
  apply le_trans (mul_le_mul_of_nonneg_left
    (zero_band h cx px sep labels R (mem_insert_self _ _) small sp tp) (by norm_num))
  rw [mul_sum,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun r hr => ?_
  have no : r ∉ bigModes C P B label U :=
    fun g => mem_compl.mp (mem_filter.mp hr).1 (mem_insert_of_mem g)
  have ub' : ‖coeff C r‖^2+localMass P B label r ≤ U :=
    le_of_not_gt (fun g => no (mem_filter.mpr ⟨mem_univ _,g⟩))
  have loc : 0 ≤ localMass P B label r := sum_nonneg fun _ _ => sq_nonneg _
  have cap := pow_le_pow_left₀ (add_nonneg (sq_nonneg _) loc) ub' 2
  nlinarith only [cap,sq_nonneg (‖coeff C r‖^2 - localMass P B label r),
    mul_nonneg (sq_nonneg ‖coeff C r‖) (sq_nonneg ‖coeff P r‖)]

#print axioms bigModes_lt
#print axioms middle_size

variable {κ : Type} [DecidableEq κ]

def signedMix (C P : Finset G) (A : Finset κ) (B : Finset ι)
    (a : G → κ) (b : G → ι) (r : G) : ℝ :=
  (‖coeff C r‖^2-localMass C A a r)*(localMass P B b r-‖coeff P r‖^2)

lemma mix_sum {C P X : Finset G} (h : Thin X) (cx : C ⊆ X)
    (px : P ⊆ X) (sep : Disjoint C P)
    {A : Finset κ} {B : Finset ι} {a : G → κ} {b : G → ι}
    (labels : ∀ x ∈ P, b x ∈ B) :
    ∑ r : G, signedMix C P A B a b r = 0 := by
  have each (i : κ) : ∑ r : G, dispersion (windows C a i) P B b r = 0 :=
    dispersion_sum h ((filter_subset _ _).trans cx) px
      (Disjoint.mono_left (filter_subset _ _) sep) labels
  have q := dispersion_sum h cx px sep labels
  have e (r : G) : signedMix C P A B a b r =
      dispersion C P B b r - ∑ i ∈ A, dispersion (windows C a i) P B b r := by
    simp only [signedMix, dispersion_eq, sub_mul, localMass, sum_mul]
  simp_rw [e]
  rw [sum_sub_distrib,q, sum_comm]
  simp only [each, sum_const_zero, sub_self]

lemma head_cross (C P R : Finset G) (B : Finset ι) (b : G → ι) :
    (∑ r ∈ R, ‖coeff C r‖^2*localMass P B b r) ≤
       (∑ r ∈ R, ‖coeff C r‖^2) * ∑ i ∈ B, ((windows P b i).card:ℝ)^2 := by
  rw [sum_mul]
  refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (coeff_bound _ r) 2)

/-- Both sets are partitioned. The complement of the exceptional set
must support a negative correlation between the two mixed terms. -/
theorem polarized {C P X : Finset G} (h : Thin X) (cx : C ⊆ X)
    (px : P ⊆ X) (sep : Disjoint C P)
    (A : Finset κ) {B : Finset ι} (a : G → κ) {b : G → ι}
    (labels : ∀ x ∈ P, b x ∈ B)
    (R : Finset G) (zero : 0 ∈ R) (small : 1024^R.card*X.card ≤ N) :
    (C.card:ℝ)^2 * (P.card:ℝ)^2 - 8*N*(
      (∑ i ∈ B, ((windows P b i).card:ℝ)^2) +
      (∑ i ∈ A, ((windows C a i).card:ℝ)^2)) ≤
        ∑ r ∈ Rᶜ, signedMix C P A B a b r := by
  have z := sum_add_sum_compl R (signedMix C P A B a b)
  rw [mix_sum h cx px sep labels] at z
  have u := dispersion_head C P R B b zero
  have v := head_cross P C R A a
  have cap (D : Finset G) (dx : D ⊆ X) : ∑ r ∈ R, ‖coeff D r‖^2 ≤ 8*(N:ℝ) :=
    cell_energy D R (thin_restrict dx h)
      ((Nat.mul_le_mul_left _ (card_le_card dx)).trans small)
  have s := mul_le_mul_of_nonneg_right (cap C cx)
    (show 0 ≤ ∑ i ∈ B, ((windows P b i).card:ℝ)^2 from sum_nonneg fun _ _ => sq_nonneg _)
  have t := mul_le_mul_of_nonneg_right (cap P px)
    (show 0 ≤ ∑ i ∈ A, ((windows C a i).card:ℝ)^2 from sum_nonneg fun _ _ => sq_nonneg _)
  have head : (∑ r ∈ R, signedMix C P A B a b r) ≤
      (∑ r ∈ R, dispersion C P B b r) + ∑ r ∈ R, ‖coeff P r‖^2*localMass C A a r := by
    rw [←sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    rw [signedMix, dispersion_eq]
    have lc : 0 ≤ localMass C A a r := sum_nonneg fun _ _ => sq_nonneg _
    have lp : 0 ≤ localMass P B b r := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [mul_nonneg lc lp]
  linarith only [head,s,t,u,v,z]

#print axioms polarized

end Echo357
