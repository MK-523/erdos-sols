import JointClassify
import JointExtraFunding
noncomputable section
namespace E1189.Joint
open Finset SharpMoment SharpMoment.Test SharpMarginal Sharp
open scoped Classical
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
variable {S Q : J → Type} [∀ j, Fintype (S j)] [∀ j, Fintype (Q j)]
variable {W : Sigma Q → Type} [∀ z, Fintype (W z)]
variable {x R D A U r : ℕ}


namespace Extra
open SharpSlots
variable {m : ℕ} {N : ℕ → ℕ} {P H : Fin m → Type}
  [∀ i, Fintype (P i)] [∀ i, Fintype (H i)]
variable (L : ∀ i, Block (H i) (Fin (N i.val)) (P i) R)
  (E : Point P → ∀ i q, Finset ((L i).W q))
  (B : Finset (Point P))
  (b : Book (Prime m N) Q) (a : ∀ j, System (S j) (Q j) (fun q => W ⟨j,q⟩))
  (f : ℕ → ∀ z, W z) (live : Finset ℕ)
  (val : ℕ → ∀ q : Prime m N, (L q.1).W q.2)

variable {b : Book (Prime m N) Q} {lo : Prime m N → ℕ}
  (z : b.Frame N D) (h : b.Parameters D A R x U r) (hr : Book.Room (Prime m N) D U z.G.card lo)
  (many : ∀ i, 2 ≤ Fintype.card (P i))
  (size : B.card ≤ ∏ i, (Fintype.card (P i) - 1))
  (wide : ∀ g i p, 3*(lo ⟨i,p⟩+(E g i p).card) ≤ 3*R+(L i).a p)
  (cov : Covered L E B b a f live val)

open Book Book.Frame
variable (full : z.G = range m)
  (std : ∀ s j (hj : j < m), z.sel s j = ⟨⟨j,hj⟩,s j⟩)
  (height : ∀ T ∈ z.sets, ∀ s : Book.Choices N, volume (fun j => ceiling L j (s j)) T ≤ x)
  (lim : Limits z x R)
  (o₀ : Point P)
  (dest : Stock N o₀ z.sets R → Point P)
  (remain : Finset (Stock N o₀ z.sets R))
  (witness : ∀ g i p, ∃ hit : Stock N o₀ z.sets R → (L i).W p,
    ∀ y ∈ E g i p, ∃ l ∈ remain, dest l = g ∧ position o₀ z.sets l = ⟨i.val,p⟩ ∧ hit l = y)

include h hr many size wide cov full std height lim witness in
theorem inversion :
    B.card = ∏ i, (Fintype.card (P i) - 1) ∧
    (∀ i, Fintype.card (H i) = N i.val) ∧
    (∀ i p, ¬ ((L i).rows p).lost) ∧ (∀ l, l ∈ remain) ∧
    (∀ l ∈ b.labels, l ∈ live ∧ ∀ j ∈ b.md l, Fintype.card (S j) = Fintype.card (Q j) ∧
      ∃ s : S j, (a j).eligible s (b.pick l j) ∧ ((a j).free s (b.pick l j)).card = 1) := by
  obtain ⟨o,d,rigid,eq,card⟩ := orientation L E B a f live val z h hr many size wide cov
  let axis := position (N:=N) (R:=R) o₀ z.sets
  let n := number o axis dest remain
  have pay : ∀ (v : Vectors o) i p, (E v.val i p).card ≤ n v i.val p := by
    intro v i p
    obtain ⟨hit,ok⟩ := witness v.val i p
    exact number_bound o axis dest remain v i.val p _ hit ok
  let vs := layer L E o d n val z full std rigid pay (fun v => wide v.val) height
  let gs := fun v => gate a f live h hr (vs v)
  have all : ∀ v, Full (vs v) a f live U := by
    intro v s y hy w
    have out : v.val ∉ B := fun t => (empty_iff o v.val).mpr ((eq _).mp t) v.property
    exact b.residual_finite a f live _ val (cov (slot d s) v.val out) hy w
  have allocation : Allocated gs axis (fun l => destination o (dest l)) remain :=
    fun _ _ _ _ => rfl
  have small : z.sets.card ≤ R := by
    have q := lim.r
    nlinarith
  have funded := funded_stock o gs o₀ z.sets small (fun _ => rfl) (fun _ => rfl)
  have fund : Book.Frame.budget a f live h hr vs :=
    Extra.budget (priority z.pos).1 funded allocation
  have rich : ∀ T ∈ z.sets, ∃ v, (vs v).active = T := by
    intro T ht
    obtain ⟨two,_,sub⟩ := z.size T ht
    rw [full] at sub
    exact realize o many sub (card_pos.mp (by omega))
  refine ⟨card,fun i => (Fintype.card_congr (d i)).trans (Fintype.card_fin _),?_,
    (Extra.forced (config lim) z.pos (priority z.pos).1
      (fun v => covers a f live h hr _ (all v)) funded allocation).1,
    all_labels a f live h hr vs lim all fund rich⟩
  intro i p miss
  obtain ⟨v,t⟩ := realize o many (T:={i.val}) (singleton_subset_iff.mpr
    (mem_range.mpr i.isLt)) (singleton_nonempty _)
  have ⟨a₁,a₂⟩ := Book.Frame.singleton a f live h hr vs lim all fund v i.val t p
  have u := lost L E o d n pay v i p miss
  change free L E o d v i.val p = 0 at a₁
  change n v i.val p = R at a₂
  omega

#print axioms inversion
end Extra
end E1189.Joint
