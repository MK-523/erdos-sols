import WidePools
import WideCompact
noncomputable section
namespace E1189.Wide
open Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 3500
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {u r w k : ℕ}

namespace Choice
variable (a : Choice u)

def E := univ.image a.f

theorem E_card : a.E.card ≤ 358 := card_image_le.trans (by rw [card_univ,aux_card])

theorem E_large : ∀ n ∈ a.E, 100000 ≤ n := by
  intro n hn
  obtain ⟨i,_,rfl⟩ := mem_image.mp hn
  exact a.large i

theorem E_small : ∀ n ∈ a.E, n ≤ u^60 := by
  intro n hn
  obtain ⟨i,_,rfl⟩ := mem_image.mp hn
  exact a.small i

def form (R : Big u → ℕ) (t : Big u → Unit → ℕ) : Data (Fin 17) (Big u) Unit where
  group := side
  g i := a.f (.inl i)
  s i j := a.f (.inr (.inl (i,j)))
  q _ := a.f (.inr (.inr ()))
  p i := i.val
  t := t
  r _ := 2
  h _ := u^801
  R := R
  axis := roundAxis _
  gatePos i := (a.prime (.inl i)).pos

variable (R : Big u → ℕ) (t : Big u → Unit → ℕ)

def tag : (a.form R t).Index → Aux ⊕ Big u
  | .inl i => .inl (.inl i)
  | .inr (.inl ij) => .inl (.inr (.inl ij))
  | .inr (.inr (.inl b)) => .inl (.inr (.inr b))
  | .inr (.inr (.inr p)) => .inr p

def merge : Aux ⊕ Big u → ℕ
  | .inl i => a.f i
  | .inr p => p.val

theorem tag_inj : Function.Injective (a.tag R t) := by
  rintro (i|j|b|p) (k|l|c|q) h <;> simp [tag] at * <;> assumption

theorem merged (j : (a.form R t).Index) :
    (a.form R t).width j = a.merge (a.tag R t j) := by
  rcases j with i|j|b|p <;> rfl

theorem width_prime (h : Huge u) (j : (a.form R t).Index) : Nat.Prime ((a.form R t).width j) := by
  rw [a.merged R t j]
  cases a.tag R t j with
  | inl i => exact a.prime i
  | inr p => exact (prime_range h p).1

theorem cop (h : Huge u) (i j : (a.form R t).Index) (ne : i ≠ j) :
    ((a.form R t).width i).Coprime ((a.form R t).width j) := by
  rw [Nat.coprime_primes (a.width_prime R t h i) (a.width_prime R t h j),
    a.merged R t i,a.merged R t j]
  have sep (x : Aux) (p : Big u) : a.f x < p.val :=
    ((a.small x).trans (Nat.pow_le_pow_right h.pos (show 60 ≤ 802 by decide))).trans_lt
      (prime_range h p).2.1
  intro same
  apply ne
  apply a.tag_inj R t
  revert same
  cases a.tag R t i <;> cases a.tag R t j
  · exact fun h' => congrArg _ (a.f.injective h')
  · exact fun h' => ((sep _ _).ne h').elim
  · exact fun h' => ((sep _ _).ne h'.symm).elim
  · exact fun h' => congrArg _ (Subtype.ext h')

theorem apart (h : Huge u) : ∀ n ∈ WideBase.ns a.E (u^800), ∀ j,
    n.Coprime ((a.form R t).width j) := by
  intro n hn j
  obtain ⟨pr,le,ne⟩ := WideBase.mem_ns.mp hn
  rw [Nat.coprime_primes pr (a.width_prime R t h j),a.merged R t j]
  cases a.tag R t j with
  | inl i => exact fun e => ne (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
  | inr p => exact ((le.trans (Nat.pow_le_pow_right h.pos (show 800 ≤ 802 by decide))).trans_lt
      (prime_range h p).2.1).ne

#print axioms cop
#print axioms apart
end Choice
end E1189.Wide
