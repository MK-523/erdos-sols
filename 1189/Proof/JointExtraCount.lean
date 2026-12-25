import JointExtraFunding

/-! # Largest possible extra-trigger multiplicity at a single large prime -/
noncomputable section
namespace E1189.Joint.Extra
open Finset Sharp
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false


variable {m R : ℕ} {N : ℕ → ℕ} {P : Fin m → Type}
  [∀ i, Fintype (P i)] (o : Point P) (F : Finset (Finset ℕ))

def serial (l : Stock N o F R) : Point P × Fin R :=
  (l.1.val,⟨l.2.2.val,l.2.2.isLt.trans_le (Nat.sub_le _ _)⟩)

theorem serial_inj (l t : Stock N o F R)
    (pos : position o F l = position o F t) (eq : serial o F l = serial o F t) : l = t := by
  rcases l with ⟨v,p,x⟩
  rcases t with ⟨u,q,y⟩
  have e : v = u := Subtype.ext (congrArg Prod.fst eq)
  subst u
  have e₁ : p = q := eq_of_heq (Sigma.mk.inj pos).2
  have e₂ : x = y := Fin.ext (congrArg (fun z => z.2.val) eq)
  rw [e₁,e₂]

theorem stock_count (s : Finset (Stock N o F R)) (j : ℕ) (p : Fin (N j)) :
    (bin (position o F) s j p).card ≤ Fintype.card (Point P) * R := by
  apply le_trans _ (show Fintype.card (Point P × Fin R) ≤ Fintype.card (Point P) * R by simp)
  apply card_le_card_of_injOn (serial o F) (t:=univ) ?_ ?_ |>.trans card_univ.le
  · intro l hl
    exact mem_univ _
  intro l hl t ht eq
  exact serial_inj o F l t ((mem_filter.mp hl).2.trans (mem_filter.mp ht).2.symm) eq

theorem count_values (s : Finset (Stock N o F R)) (j : ℕ) (p : Fin (N j))
    {Y : Type} (T : Finset Y) (hit : Stock N o F R → Y)
    (proof : ∀ y ∈ T, ∃ l ∈ s, position o F l = ⟨j,p⟩ ∧ hit l = y) :
    T.card ≤ Fintype.card (Point P) * R := by
  apply le_trans _ (stock_count o F s j p)
  apply le_trans _ (card_image_le (f:=hit))
  apply card_le_card
  intro y hy
  obtain ⟨l,hl,e,w⟩ := proof y hy
  exact mem_image.mpr ⟨l,mem_filter.mpr ⟨hl,e⟩,w⟩

theorem stock_total (N : ℕ → ℕ) (R : ℕ) :
    Fintype.card (Stock N o F R) ≤ Fintype.card (Point P) * R * ∑ j ∈ range m, N j := by
  unfold Stock
  rw [total,mul_assoc]
  calc
    _ ≤ ∑ _ : Vectors o, (R * ∑ j ∈ range m, N j) := by
      refine sum_le_sum fun v _ => ?_
      rw [mul_comm]
      exact Nat.mul_le_mul (Nat.sub_le _ _) (single_le_sum (f:=N) (fun _ _ => Nat.zero_le _)
        (sub_active o v.val (max'_mem _ _)))
    _ = Fintype.card (Vectors o) * (R * ∑ j ∈ range m, N j) := by
      rw [sum_const,card_univ,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Fintype.card_le_of_injective _ Subtype.val_injective)

open SharpSlots
variable {S : Fin m → Type} [∀ i, Fintype (S i)]
    (L : ∀ i, Block (S i) (Fin (N i.val)) (P i) R)
    (E : Point P → ∀ i q, Finset ((L i).W q))
    (lo : Prime m N → ℕ) (dest : Stock N o F R → Point P)
    (remain : Finset (Stock N o F R))

theorem wide_of_stock
    (room : ∀ i p, 3*(lo ⟨i,p⟩+Fintype.card (Point P)*R) ≤ 3*R+(L i).a p)
    (witness : ∀ g i p, ∃ hit : Stock N o F R → (L i).W p,
      ∀ y ∈ E g i p, ∃ l ∈ remain, dest l = g ∧ position o F l = ⟨i.val,p⟩ ∧ hit l = y) :
    ∀ g i p, 3*(lo ⟨i,p⟩+(E g i p).card) ≤ 3*R+(L i).a p := by
  intro g i p
  obtain ⟨hit,m⟩ := witness g i p
  refine le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _)) (room i p)
  apply count_values o F remain i.val p _ hit
  intro y hy
  obtain ⟨l,hl,_,h⟩ := m y hy
  exact ⟨l,hl,h⟩

#print axioms stock_count
#print axioms stock_total
#print axioms count_values
#print axioms wide_of_stock
end E1189.Joint.Extra
