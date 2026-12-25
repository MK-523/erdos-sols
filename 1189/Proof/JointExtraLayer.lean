import JointExtraLive
import JointEncoding

/-! # Residual widths in all nonempty gate vectors
The local bijections between selector residues and prime coordinates determine
both the eligible widths and the broad widths off the chosen coordinates. -/
noncomputable section
namespace E1189.Joint.Extra
open Finset Sharp
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

open SharpSlots
variable {m R x D : ℕ} {N : ℕ → ℕ} {P S : Fin m → Type}
  [∀ i, Fintype (P i)] [∀ i, Fintype (S i)]

abbrev Prime (m : ℕ) (N : ℕ → ℕ) := Σ i : Fin m, Fin (N i.val)

def slot (f : ∀ i, S i ≃ Fin (N i.val)) (s : Book.Choices N) (i : Fin m) : S i :=
  (f i).symm (s i.val)

variable (A : ∀ i, Block (S i) (Fin (N i.val)) (P i) R)
  (E : Point P → ∀ i q, Finset ((A i).W q))
  (a : Point P) (f : ∀ i, S i ≃ Fin (N i.val))

def allowed (v : Vectors a) (s : Book.Choices N) (q : Prime m N) :=
  (A q.1).values (slot f s q.1) (v.val q.1) q.2 (E v.val q.1 q.2)

def ceiling (j : ℕ) (p : Fin (N j)) : ℕ :=
  if h : j < m then Fintype.card ((A ⟨j,h⟩).W p) else 0

def free (v : Vectors a) (j : ℕ) (p : Fin (N j)) : ℕ :=
  if h : j < m then
    let i : Fin m := ⟨j,h⟩
    ((A i).values ((f i).symm p) (v.val i) p (E v.val i p)).card
  else 0

theorem free_at (v : Vectors a) (i : Fin m) (p : Fin (N i.val)) :
    free A E a f v i.val p =
      ((A i).values ((f i).symm p) (v.val i) p (E v.val i p)).card := by
  rw [free,dif_pos i.isLt]

theorem bound (v : Vectors a) (j : ℕ) (p : Fin (N j)) :
    free A E a f v j p ≤ ceiling A j p := by
  by_cases h : j < m
  · rw [free,dif_pos h,ceiling,dif_pos h]
    exact card_le_univ _
  rw [free,dif_neg h]
  exact Nat.zero_le _

def number {L : Type} (axis : L → Axis N) (dest : L → Point P) (live : Finset L)
    (v : Vectors a) (j : ℕ) (p : Fin (N j)) :=
  (bin axis (here (fun l => destination a (dest l)) live v) j p).card

variable (n : Vectors a → ∀ j, Fin (N j) → ℕ)
  (val : ℕ → ∀ q : Prime m N, (A q.1).W q.2)
  {J : Type} [Fintype J] [DecidableEq J]
  {Q : J → Type} [∀ j, Fintype (Q j)] {b : Book (Prime m N) Q}
  {lo : Prime m N → ℕ} (z : b.Frame N D)
  (full : z.G = range m)
  (std : ∀ s j (hj : j < m), z.sel s j = ⟨⟨j,hj⟩,s j⟩)
  (rigid : ∀ i s g q, ((A i).rows q).eligible ((A i).pattern (s,g)) ↔
    g = a i ∧ f i s = q)
  (pay : ∀ (v : Vectors a) i p, (E v.val i p).card ≤ n v i.val p)
  (wide : ∀ (v : Vectors a) i p, 3*(lo ⟨i,p⟩+(E v.val i p).card) ≤ 3*R+(A i).a p)
  (height : ∀ T ∈ z.sets, ∀ s : Book.Choices N, volume (fun j => ceiling A j (s j)) T ≤ x)

include pay in
theorem lost (v : Vectors a) (i : Fin m) (p : Fin (N i.val)) (miss : ((A i).rows p).lost) :
    R + 1 ≤ free A E a f v i.val p + n v i.val p := by
  rw [free_at]
  exact (((A i).rows p).loss_extra _ _ miss).trans (Nat.add_le_add_left (pay v i p) _)

include full std rigid pay wide height in
def layer (v : Vectors a) : Book.Frame.Layer z lo R x where
  active := active a v.val
  sub := by rw [full]; exact sub_active a v.val
  pivot := pivot a v
  mem := max'_mem _ _
  largest j hj := le_max' _ _ hj
  free := free A E a f v
  extra := n v
  residual := by
    intro j hj p
    let i : Fin m := ⟨j,mem_range.mp (sub_active a v.val hj)⟩
    change R ≤ free A E a f v i.val p + n v i.val p
    rw [free_at]
    have t := ((A i).rows p).accounting ((A i).pattern ((f i).symm p,v.val i)) (E v.val i p)
    exact le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (t.trans (Nat.add_le_add_left (pay v i p) _))
  width s q := (allowed A E a f v s q).card
  hit s l q := Book.encode (allowed A E a f v s q) (val l q)
  compat := by
    intro s j hj
    have h := mem_range.mp (sub_active a v.val hj)
    rw [std s j h,free,dif_pos h]
    rfl
  broad := by
    rintro s ⟨i,p⟩ outside
    have bad : ¬ ((A i).rows p).eligible ((A i).pattern (slot f s i,v.val i)) := by
      intro h
      obtain ⟨eq,q⟩ := (rigid _ _ _ _).mp h
      have e : s i.val = p := (Equiv.apply_symm_apply (f i) _).symm.trans q
      exact outside (mem_image.mpr ⟨i.val,(mem_active a v.val i).mpr eq,
        by rw [std s i.val i.isLt,e]⟩)
    have t := ((A i).rows p).inactive (E v.val i p) bad
    have w := wide v i p
    change lo ⟨i,p⟩ ≤ (((A i).rows p).free ((A i).pattern (slot f s i,v.val i))
      (E v.val i p)).card
    omega
  cap := by
    intro ht s
    refine le_trans ?_ (height _ ht s)
    exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j _ =>
      Nat.cast_le.mpr (bound A E a f v j _))

#check layer
#print axioms layer
#print axioms lost
end E1189.Joint.Extra
