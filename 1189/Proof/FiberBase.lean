import ProductCover
import ConstructCount
import Allocate

/-! # Factorization of the outside moduli through the row types -/
noncomputable section
namespace E1189.Construct.Data
open Finset
open scoped Classical
open Chain
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq Q] [LinearOrder P] (d : Data I P Q)

/-- Rows before removing those of size zero. Triggers are grouped by axis. -/
abbrev Block := Unit ⊕ I ⊕ Q ⊕ P ⊕ (P × Option (Fin 20)) ⊕ (P × Q) ⊕ d.Pair

def gateBlock : d.Block := .inl ()
def selBlock (i : I) : d.Block := .inr (.inl i)
def medBlock (b : Q) : d.Block := .inr (.inr (.inl b))
def bigBlock (a : P) : d.Block := .inr (.inr (.inr (.inl a)))
def trigBlock (a : P) (j : Option (Fin 20)) : d.Block :=
  .inr (.inr (.inr (.inr (.inl (a,j)))))
def mixBlock (a : P) (b : Q) : d.Block :=
  .inr (.inr (.inr (.inr (.inr (.inl (a,b))))))
def crossBlock (u : d.Pair) : d.Block :=
  .inr (.inr (.inr (.inr (.inr (.inr u)))))

def blockOf : d.Label → d.Block
  | .inl _ => d.gateBlock
  | .inr (.inl ⟨i,_⟩) => d.selBlock i
  | .inr (.inr (.inl ⟨b,_⟩)) => d.medBlock b
  | .inr (.inr (.inr (.inl ⟨a,_⟩))) => d.bigBlock a
  | .inr (.inr (.inr (.inr (.inl ⟨a,u⟩)))) => d.trigBlock a (d.axis a u)
  | .inr (.inr (.inr (.inr (.inr (.inl ⟨a,b,_⟩))))) => d.mixBlock a b
  | .inr (.inr (.inr (.inr (.inr (.inr ⟨u,_⟩))))) => d.crossBlock u

def blockSupp : d.Block → Finset d.Index
  | .inl _ => univ.image d.gateIx
  | .inr (.inl i) => univ.image (d.selIx i)
  | .inr (.inr (.inl b)) => {d.medIx b}
  | .inr (.inr (.inr (.inl a))) => {d.bigIx a}
  | .inr (.inr (.inr (.inr (.inl (a,j))))) => {d.bigIx a,d.trigIx a j}
  | .inr (.inr (.inr (.inr (.inr (.inl (a,b)))))) => {d.bigIx a,d.medIx b}
  | .inr (.inr (.inr (.inr (.inr (.inr u))))) => {d.bigIx u.val.1,d.bigIx u.val.2}

def blockSize : d.Block → ℕ
  | .inl _ => d.F
  | .inr (.inl i) => d.H i - d.J i
  | .inr (.inr (.inl b)) => d.q b - d.r b
  | .inr (.inr (.inr (.inl a))) => d.singles a
  | .inr (.inr (.inr (.inr (.inl (a,j))))) => #{v | d.axis a v = j}
  | .inr (.inr (.inr (.inr (.inr (.inl (a,b)))))) => d.t a b * d.r b
  | .inr (.inr (.inr (.inr (.inr (.inr u))))) => d.R u.val.1 * d.R u.val.2

def blockProduct := Moduli d.width d.blockSupp

theorem supp_of (l : d.Label) : d.supp l = d.blockSupp (d.blockOf l) := by
  rcases l with z|⟨i,u⟩|⟨b,u⟩|⟨a,u⟩|⟨a,u⟩|⟨a,b,u⟩|⟨u,v⟩ <;> rfl

theorem outside_of (l : d.Label) : d.outsideProduct l = d.blockProduct (d.blockOf l) := by
  unfold outsideProduct blockProduct Moduli
  rw [d.supp_of]

theorem prod_injective (large : ∀ j, 1 < d.width j)
    (cop : ∀ i j, i ≠ j → (d.width i).Coprime (d.width j)) :
    Function.Injective (fun s : Finset d.Index => ∏ j ∈ s, d.width j) := by
  have sub {s t : Finset d.Index} (e : (∏ j ∈ s, d.width j) = ∏ j ∈ t, d.width j) :
      s ⊆ t := by
    intro i hi
    by_contra hn
    have hc : (d.width i).Coprime (∏ j ∈ t, d.width j) :=
      Nat.coprime_prod_right_iff.mpr fun j hj => cop i j (by rintro rfl; contradiction)
    have hd : d.width i ∣ ∏ j ∈ t, d.width j := by rw [← e]; exact dvd_prod_of_mem _ hi
    exact (large i).ne' (hc.eq_one_of_dvd hd)
  exact fun _ _ e => Subset.antisymm (sub e) (sub e.symm)

end E1189.Construct.Data
