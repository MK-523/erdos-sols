import Synthesis
/-!
A finite implication with the constants in the paper.  The input can be
stated without any covering predicate.  Existence of these numerical inputs
for all large k is a separate problem.
-/
noncomputable section
namespace E1189.Construct.Data
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq Q] [LinearOrder P] {d : Data I P Q}

open Chain

def harmonic (k : ℕ) : ℚ := ∑ i ∈ range k, 1 / ((i:ℚ)+1)
def cap67 (k : ℕ) := 67*k/10
def request53 (k : ℕ) := (53/100:ℚ)*harmonic k

structure Spare (d : Data I P Q) (ns : List ℕ) (e : ℕ → ℕ) (x k : ℕ)
    (must : ℕ → Finset ℕ) (T : Finset ℕ) : Prop where
  sub : T ⊆ rows d.outsideProduct
  large : ∀ r ∈ T, 10000 ≤ (labels d.outsideProduct r).card
  density : 48*k ≤ 100 * ∑ r ∈ T, (labels d.outsideProduct r).card
  abundant : ∀ r ∈ T, (labels d.outsideProduct r).card +
    slack (labels d.outsideProduct r).card ≤ (stockAt e ns x r).card
  reserve : ∀ r ∈ T, (must r).card ≤ slack (labels d.outsideProduct r).card

structure Target (k : ℕ) : Prop where
  witness : ∃ S : Finset ℕ, Irred S ∧ S.card = k ∧
    10*S.sup id ≤ 67*k ∧ request53 k ≤ reciprocal S
  minimum : 10 * leastModulus k ≤ 67*k
  maximum : request53 k ≤ maxReciprocal k
  number : 2^k ≤ (qualifying k (cap67 k) (request53 k)).card ^ 130

structure Arithmetic (d : Data I P Q) (ns : List ℕ) (e : ℕ → ℕ) (Y k : ℕ)
    (upper : P → Q → ℕ) (b : Q) (A : Finset P) (c : Params P) : Prop where
  base : Foundation ns e Y (cap67 k)
  bracket : d.Bracket upper b A (Digits.count e ns) k
  ord : ∀ q, ∃ p, 0 < d.t p q
  hi : (d.vary (bump upper b A)).Bounds c
  choices : ∀ u, d.t ≤ u → u ≤ bump upper b A →
    ∃ must T, (d.vary u).Material ns e (cap67 k) must ∧
      (d.vary u).Spare ns e (cap67 k) k must T ∧
      request53 k ≤ Digits.baseline e ns + requiredMass (d.vary u).outsideProduct must

theorem Arithmetic.target [Nontrivial I] {ns : List ℕ} {e : ℕ → ℕ} {Y k : ℕ}
    {upper : P → Q → ℕ} {b : Q} {A : Finset P} {c : Params P}
    (h : d.Arithmetic ns e Y k upper b A c) : Target k := by
  obtain ⟨u,lu,hu,hb,sz⟩ := tuned h.bracket h.ord h.hi
  obtain ⟨must,T,st,sp,ma⟩ := h.choices u lu hu
  have result := synthesis h.base hb st sz ma
  have much := st.rows_ok.exponential (k:=k) T sp.sub sp.large sp.density sp.abundant sp.reserve
  have low := result.minimum
  obtain ⟨S,hi,hk,hx,hm⟩ := result.witness
  unfold cap67 at low hx
  exact ⟨⟨S,hi,hk,by omega,hm⟩,by omega,result.reciprocalMaximum,
    much.trans (Nat.pow_le_pow_left result.count _)⟩

def HasParameters (k : ℕ) : Prop :=
  ∃ (g l m : ℕ) (d : Data (Fin (g+2)) (Fin l) (Fin m))
    (ns : List ℕ) (e : ℕ → ℕ) (Y : ℕ) (upper : Fin l → Fin m → ℕ)
    (b : Fin m) (A : Finset (Fin l)) (c : Params (Fin l)),
    d.Arithmetic ns e Y k upper b A c

theorem at_size {k : ℕ} (h : HasParameters k) : Target k := by
  obtain ⟨g,l,m,d,ns,e,Y,u,b,A,c,w⟩ := h
  exact w.target

theorem transfer_large (h : ∃ K, ∀ k ≥ K, HasParameters k) : ∃ K, ∀ k ≥ K, Target k := by
  obtain ⟨K,w⟩ := h
  exact ⟨K,fun k hk => at_size (w k hk)⟩

#print axioms Arithmetic.target
#print axioms transfer_large
end E1189.Construct.Data
