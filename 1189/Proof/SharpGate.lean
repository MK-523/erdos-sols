import SharpBridge
noncomputable section
namespace E1189.Sharp
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {R D M i : ℕ} {F : Finset (Finset ℕ)} {T S : Finset ℕ} {d : ℕ → ℕ}
variable {σ b ε : ℚ}

variable {N : ℕ → ℕ} {w : ℕ → ℚ} {x : ℚ}
variable {Q L I V : Type} [Fintype Q] [DecidableEq Q] {W : Q → Type} [∀ q, Fintype (W q)]
  [DecidableEq I] [Fintype I] [Fintype V]

/-- One nonempty gate vector, after the common base residue is fixed.
For each choice of a prime in every group we test every good outcome on
the entire product of the free sets, including the ineligible primes. -/
structure Gate (Q L I : Type) [Fintype Q] [DecidableEq Q] [DecidableEq I] [Fintype I]
    (W : Q → Type) [∀ q, Fintype (W q)] (N : ℕ → ℕ) (w : ℕ → ℚ)
    (M R D : ℕ) (σ x : ℚ) where
  active : Finset ℕ
  top : ℕ
  selected : top ∈ active
  priority : ∀ j ∈ active, j ≠ top → price N w top ≤ price N w j * σ
  supports : Finset (Finset ℕ)
  count : supports.card ≤ M
  shape : ∀ S ∈ supports, S.Nonempty ∧ S.card ≤ D ∧ S ⊆ active
  free : (j : ℕ) → Fin (N j) → ℕ
  extra : (j : ℕ) → Fin (N j) → ℕ
  residual : ∀ j ∈ active, ∀ p, R ≤ free j p + extra j p
  examine : (∀ j, Fin (N j)) → Trial Q L W supports R x
  space : ∀ s, ∀ ω ∈ (examine s).good, Fibre I L active
    (fun j => free j (s j)) supports ((examine s).passed ω)

namespace Gate
variable (a : Gate Q L I W N w M R D σ x)

def CoversAll := ∀ s, ∀ ω (h : ω ∈ (a.examine s).good), (a.space s ω h).Blankets

def spent := ∑ j ∈ a.active, w j * ∑ p, (a.extra j p : ℚ)
def need := price N w a.top * (R - (C a.supports a.top : ℚ))

def Worst (s : ∀ j, Fin (N j)) := ∀ j, ∀ p, a.free j p ≤ a.free j (s j)

theorem worst_exists (np : ∀ j, 0 < N j) : ∃ s, a.Worst s := by
  have best (j : ℕ) : ∃ q, ∀ p, a.free j p ≤ a.free j q := by
    obtain ⟨q,_,hq⟩ := exists_max_image univ (a.free j)
      ⟨⟨0,np j⟩,mem_univ _⟩
    exact ⟨q,fun p => hq p (mem_univ _)⟩
  choose s hs using best
  exact ⟨s,hs⟩

def atWorst (s : ∀ j, Fin (N j)) (mx : a.Worst s) (h : a.CoversAll) :
    Pattern N w M R D σ (1/x^5) where
  active := a.active
  top := a.top
  selected := a.selected
  priority := a.priority
  supports := a.supports
  count := a.count
  shape := a.shape
  free := a.free
  extra := a.extra
  residual := a.residual
  depth j := a.free j (s j)
  upper j _ p := mx j p
  grid ht := (a.examine s).average (fun S hs => (a.shape S hs).2.2) ht
    ((a.examine s).from_fibres (a.space s) (h s))

variable (g : V → Gate Q L I W N w M R D σ x)

/-- The supply across vectors is fixed. Each contributing class must
be available, including when a singleton vector requires an empty grid. -/
theorem forced (cfg : Settings M R D σ b (1/x^5))
    (np : ∀ j, 0 < N j) (wp : ∀ j, 0 < w j) (all : ∀ v, (g v).CoversAll)
    (budget : ∑ v, (g v).spent ≤ ∑ v, (g v).need) :
    (∀ v, (g v).spent = (g v).need) ∧
    (∀ v, ∀ p : Fin (N (g v).top),
      (g v).free (g v).top p = C (g v).supports (g v).top ∧
      (g v).extra (g v).top p + C (g v).supports (g v).top = R) ∧
    (∀ v, ∀ j ∈ (g v).active, j ≠ (g v).top → ∀ p : Fin (N j),
      (g v).extra j p = 0 ∧ R ≤ (g v).free j p) := by
  choose s hs using fun v => (g v).worst_exists np
  exact Pattern.saturation (fun v => (g v).atWorst (s v) (hs v) (all v)) cfg np wp budget

/-- The sharp test at a gate whose active set itself is an allowed support.
This uses the charged upper bounds across *all* gate vectors, then tests
an arbitrary selection, which need not be a maximizing one. -/
theorem all_labels (cfg : Settings M R D σ b (1/x^5))
    (np : ∀ j, 0 < N j) (wp : ∀ j, 0 < w j) (all : ∀ v, (g v).CoversAll)
    (budget : ∑ v, (g v).spent ≤ ∑ v, (g v).need)
    (v : V) (test : (g v).active ∈ (g v).supports)
    (α : ℕ → ℚ) (non : ∀ j, 0 ≤ α j)
    (upper : ∑ j ∈ (g v).active, α j ≤ 1)
    (B : ℚ) (low : ∀ S ∈ (g v).supports, 1-B ≤ ∑ j ∈ S, α j)
    (big : B < α (g v).top)
    (s : ∀ j, Fin (N j)) (hx : 2 ≤ x)
    (size : volume (fun j => (g v).free j (s j)) (g v).active ≤ x) :
    ∀ l ∈ (((g v).examine s).tests (g v).active).labels,
      ¬((g v).examine s).Missing (g v).active l := by
  obtain ⟨_,pivot,other⟩ := forced g cfg np wp all budget
  have sub := fun S hs => ((g v).shape S hs).2.2
  have common (S : Finset ℕ) (hs : S ∈ (g v).supports) :=
    common_top α non (g v).selected (sub S hs) upper (low S hs) big
  exact ((g v).examine s).necessary_label cfg.hr test common sub
    (pivot v (s _)).1 (fun j hj ne => (other v j hj ne (s j)).2) hx size
    ((g v).space s) (all v s)

#print axioms forced
#print axioms all_labels
end Gate
end E1189.Sharp
