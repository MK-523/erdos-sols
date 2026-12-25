import SharpAvoidCount

/-!
# Finite products and one-value cylinder events

Conditioning on avoiding events on disjoint coordinates leaves a cylinder's
upper bound unchanged. This follows from the injection which replaces all
coordinates of a hit by arbitrary values in their respective free sets.
-/
noncomputable section
namespace E1189.SharpAvoid
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {I L : Type} [DecidableEq I] [Fintype I]
variable {W : I → Type} [∀ i, Fintype (W i)]

def cylinder (supp : L → Finset I) (mark : L → ∀ i, W i → Prop)
    (e : L) (x : ∀ i, W i) : Prop := ∀ i ∈ supp e, mark e i (x i)

def touches (supp : L → Finset I) (e f : L) : Prop :=
  ∃ i ∈ supp e, i ∈ supp f

def chance (W : I → Type) [∀ i, Fintype (W i)] (supp : L → Finset I) (e : L) : ℚ :=
  ∏ i ∈ supp e, (1 : ℚ) / Fintype.card (W i)

omit [Fintype I] [DecidableEq I] in
theorem chance_nn (supp : L → Finset I) (e : L) : 0 ≤ chance W supp e :=
  prod_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem replacementBound [∀ i, Nonempty (W i)] (labels : Finset L) (supp : L → Finset I)
    (mark : L → ∀ i, W i → Prop)
    (single : ∀ e ∈ labels, ∀ i ∈ supp e, ∀ a b : W i, mark e i a → mark e i b → a = b) :
    IndependentBound (cylinder supp mark) labels (touches supp) (chance W supp) := by
  intro e he A _ outside
  let bad := cylinder supp mark
  let X := hits bad A e
  let Y := safe bad A
  let U := (i : ↥(supp e)) → W i.val
  let renew (x : ↥X) (z : U) (i : I) : W i :=
    if h : i ∈ supp e then z ⟨i,h⟩ else x.val i
  have kept (x : ↥X) (z : U) : renew x z ∈ Y := by
    apply (safe_iff _ _ _).mpr
    intro f hf hit
    have ok := (hits_iff _ _ _ _).mp x.property
    apply (safe_iff _ _ _).mp ok.1 f hf
    intro i hi
    have notin : i ∉ supp e := fun h => outside f hf ⟨i,h,hi⟩
    have t := hit i hi
    simpa only [renew,dif_neg notin] using t
  let replace : ↥X × U → ↥Y := fun z => ⟨renew z.1 z.2, kept z.1 z.2⟩
  have inj : Function.Injective replace := by
    rintro ⟨x,z⟩ ⟨y,v⟩ eq
    have coord (i : I) : renew x z i = renew y v i :=
      congrFun (congrArg Subtype.val eq) i
    apply Prod.ext
    · apply Subtype.ext
      funext i
      by_cases hi : i ∈ supp e
      · exact single e he i hi _ _ (((hits_iff _ _ _ _).mp x.property).2 i hi)
          (((hits_iff _ _ _ _).mp y.property).2 i hi)
      · simpa only [renew,dif_neg hi] using coord i
    · funext i
      simpa only [renew,dif_pos i.property] using coord i.val
  have bound := Fintype.card_le_of_injective replace inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at bound
  have cnt : Fintype.card U = ∏ i ∈ supp e, Fintype.card (W i) := by
    unfold U
    rw [Fintype.card_pi,prod_subtype (supp e) (p:=fun i => i ∈ supp e) (fun _ => Iff.rfl)]
  rw [cnt] at bound
  have pp : 0 < ∏ i ∈ supp e, (Fintype.card (W i) : ℚ) :=
    prod_pos fun _ _ => Nat.cast_pos.mpr Fintype.card_pos
  change (X.card : ℚ) ≤ chance W supp e * Y.card
  rw [chance,prod_div_distrib,prod_const_one,div_mul_eq_mul_div,one_mul,le_div_iff₀ pp]
  exact_mod_cast bound

#print axioms replacementBound
end E1189.SharpAvoid
