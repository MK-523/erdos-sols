import JointExtraLayer

/-! # Accounting for relabeled extra triggers -/
noncomputable section
namespace E1189.Joint.Extra
open Finset Sharp
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable {m R M D : ℕ} {N : ℕ → ℕ} {P : Fin m → Type}
  [∀ i, Fintype (P i)] (a : Point P)
  {L : Type} (axis : L → Axis N) (dest : L → Point P) (live : Finset L)

/-- Eligibility for a charge only needs equality of the actual gate vectors. -/
theorem here_eq (v : Vectors a) :
    here (fun l => destination a (dest l)) live v = live.filter (fun l => dest l = v.val) := by
  ext l
  simp only [here,mem_filter,assigned]

theorem number_bound (v : Vectors a) (j : ℕ) (p : Fin (N j))
    {Y : Type} (T : Finset Y) (hit : L → Y)
    (proof : ∀ y ∈ T, ∃ l ∈ live, dest l = v.val ∧ axis l = ⟨j,p⟩ ∧ hit l = y) :
    T.card ≤ number a axis dest live v j p := by
  rw [number,here_eq]
  apply le_trans _ (card_image_le (f:=hit))
  apply card_le_card
  intro y hy
  obtain ⟨l,hl,hv,hp,e⟩ := proof y hy
  exact mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_filter.mpr ⟨hl,hv⟩,hp⟩,e⟩

/-- An original extra label names a gate vector, a prime in its last active
group, and a color in the blocked part of the residual alphabet. -/
abbrev Stock (N : ℕ → ℕ) (a₀ : Point P) (F : Finset (Finset ℕ)) (R : ℕ) :=
  Labels N (pivot a₀) (colors a₀ F) R

def position (a₀ : Point P) (F : Finset (Finset ℕ)) (l : Stock N a₀ F R) : Axis N :=
  coord (pivot a₀) (colors a₀ F) l

theorem colors_le (F : Finset (Finset ℕ)) (v : Vectors a) : colors a F v ≤ F.card :=
  (card_filter_le _ _).trans (card_filter_le _ _)

variable [Fintype L] {Q A I : Type} [Fintype Q] [DecidableEq Q]
    {W : Q → Type} [∀ q, Fintype (W q)] [DecidableEq I] [Fintype I]
    {w : ℕ → ℚ} {σ x : ℚ}
    (g : Vectors a → Gate Q A I W N w M R D σ x)

theorem funded_vectors (a₀ : Point P) (F : Finset (Finset ℕ)) (card : F.card ≤ R)
    (lab : L ≃ Stock N a₀ F R) (group : ∀ l, (axis l).1 = (position a₀ F (lab l)).1)
    (top : ∀ v, (g v).top = pivot a v)
    (supports : ∀ v, (g v).supports = F.filter (· ⊆ active a v.val)) : Funded g axis := by
  apply funded (pivot a₀) (colors a₀ F) (fun v => (colors_le a₀ F v).trans card)
    (relabel a a₀) lab group
  · intro v
    rw [top,relabel_pivot]
  intro v
  rw [top,supports,relabel_colors]
  rfl

theorem funded_stock (a₀ : Point P) (F : Finset (Finset ℕ)) (card : F.card ≤ R)
    (top : ∀ v, (g v).top = pivot a v)
    (supports : ∀ v, (g v).supports = F.filter (· ⊆ active a v.val)) :
    Funded g (position (N:=N) (R:=R) a₀ F) :=
  funded_vectors a _ g a₀ F card (Equiv.refl _) (fun _ => rfl) top supports

#print axioms number_bound
#print axioms funded_vectors
#print axioms funded_stock
end E1189.Joint.Extra
