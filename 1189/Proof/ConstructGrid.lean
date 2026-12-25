import Construct
/-!
# Coordinate support and CRT form of the explicit covering assignment

Each label in the product construction is exactly the restriction of
one target vector to the coordinates of its nonbase primes. In
particular every grid point agrees with some target on its support.
-/

noncomputable section
namespace E1189.Construct.Data
open Finset
open scoped Classical

variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq Q] [LinearOrder P]
  (d : Data I P Q)

abbrev Index (_d : Data I P Q) := I ⊕ (I × Fin 20) ⊕ Q ⊕ P

def gateIx (i : I) : d.Index := .inl i
def selIx (i : I) (j : Fin 20) : d.Index := .inr (.inl (i,j))
def medIx (b : Q) : d.Index := .inr (.inr (.inl b))
def bigIx (a : P) : d.Index := .inr (.inr (.inr a))
def trigIx (a : P) (s : Option (Fin 20)) : d.Index :=
  match s with
  | none => d.gateIx (d.group a)
  | some j => d.selIx (d.group a) j

def width : d.Index → ℕ
  | .inl i => d.g i
  | .inr (.inl (i,j)) => d.s i j
  | .inr (.inr (.inl b)) => d.q b
  | .inr (.inr (.inr a)) => d.p a

abbrev Grid := ∀ j : d.Index, Fin (d.width j)

def point (x : d.Grid) : d.Point where
  gate i := x (d.gateIx i)
  sel i j := x (d.selIx i j)
  med b := x (d.medIx b)
  big a := x (d.bigIx a)

def supp : d.Label → Finset d.Index
  | .inl _ => univ.image d.gateIx
  | .inr (.inl ⟨i,_⟩) => univ.image (d.selIx i)
  | .inr (.inr (.inl ⟨b,_⟩)) => {d.medIx b}
  | .inr (.inr (.inr (.inl ⟨a,_⟩))) => {d.bigIx a}
  | .inr (.inr (.inr (.inr (.inl ⟨a,u⟩)))) => {d.bigIx a,d.trigIx a (d.axis a u)}
  | .inr (.inr (.inr (.inr (.inr (.inl ⟨a,b,_,_⟩))))) => {d.bigIx a,d.medIx b}
  | .inr (.inr (.inr (.inr (.inr (.inr ⟨⟨(a,c),_⟩,_,_⟩))))) => {d.bigIx a,d.bigIx c}

namespace Fits
variable {d} (ok : d.Fits)

def pin (z : d.Grid) (j : d.Index) (u : Fin (d.width j)) : d.Grid :=
  Function.update z j u

omit [Fintype I] [Fintype P] [Fintype Q] in
@[simp] theorem pin_same (z : d.Grid) (j : d.Index) (u : Fin (d.width j)) :
    pin z j u j = u := by simp [pin]

omit [Fintype I] [Fintype P] [Fintype Q] in
@[simp] theorem pin_diff (z : d.Grid) {j k : d.Index} (u : Fin (d.width j)) (h : k ≠ j) :
    pin z j u k = z k := by simp [pin,h]

def trigVal (a : P) (s : Option (Fin 20)) : Fin (d.width (d.trigIx a s)) :=
  match s with
  | none => d.zero (d.group a)
  | some j => ok.design a j

omit [Fintype I] [DecidableEq Q] [LinearOrder P] in
theorem trigVal_iff (x : d.Grid) (a : P) (s : Option (Fin 20)) :
    ok.Triggered a s (d.point x) ↔ x (d.trigIx a s) = ok.trigVal a s := by
  cases s <;> rfl

omit [Fintype I] [Fintype P] [Fintype Q] [DecidableEq I] [DecidableEq Q] [LinearOrder P] in
theorem trig_ne (a : P) (s : Option (Fin 20)) : d.trigIx a s ≠ d.bigIx a := by
  cases s <;> simp [trigIx,bigIx,selIx,gateIx]

def gateTarget (z : d.Grid) (w : d.Gate) : d.Grid
  | .inl i => w i
  | .inr v => z (.inr v)

def selTarget (z : d.Grid) (i : I) (w : d.Sel i) : d.Grid
  | .inl a => z (.inl a)
  | .inr (.inl (a,j)) => Function.update (d.point z).sel i w a j
  | .inr (.inr v) => z (.inr (.inr v))

def target (z : d.Grid) : d.Label → d.Grid
  | .inl w => gateTarget z w.val
  | .inr (.inl ⟨i,u⟩) => selTarget z i ((ok.sel i).symm (.inl u))
  | .inr (.inr (.inl ⟨b,u⟩)) => pin z (d.medIx b) ((ok.med b).symm (.inl u))
  | .inr (.inr (.inr (.inl ⟨a,u⟩))) => pin z (d.bigIx a) ((ok.big a).symm (.inl u))
  | .inr (.inr (.inr (.inr (.inl ⟨a,u⟩)))) =>
    pin (pin z (d.trigIx a (d.axis a u)) (ok.trigVal a (d.axis a u)))
      (d.bigIx a) ((ok.big a).symm (.inr (.inl u)))
  | .inr (.inr (.inr (.inr (.inr (.inl ⟨a,b,u,v⟩))))) =>
    pin (pin z (d.medIx b) ((ok.med b).symm (.inr v)))
      (d.bigIx a) ((ok.big a).symm (.inr (.inr (.inl ⟨b,u⟩))))
  | .inr (.inr (.inr (.inr (.inr (.inr ⟨⟨(a,c),_⟩,u,v⟩))))) =>
    pin (pin z (d.bigIx c) ((ok.big c).symm (.inr (.inr (.inr v)))))
      (d.bigIx a) ((ok.big a).symm (.inr (.inr (.inr u))))

/-- The support specification is exact, including the selector rows. -/
theorem hit_iff (z x : d.Grid) (l : d.Label) :
    ok.Hit l (d.point x) ↔ ∀ j ∈ d.supp l, x j = ok.target z l j := by
  rcases l with w|⟨i,u⟩|⟨b,u⟩|⟨a,u⟩|⟨a,u⟩|⟨a,b,u,v⟩|⟨⟨⟨a,c⟩,hac,_⟩,u,v⟩
  · simp only [Hit,supp,target,forall_mem_image,mem_univ,forall_true_left]
    exact funext_iff
  · simp only [Hit,supp,target,forall_mem_image,mem_univ,forall_true_left]
    rw [← (ok.sel i).eq_symm_apply]
    have h : ∀ j, selTarget z i ((ok.sel i).symm (.inl u)) (d.selIx i j) =
        (ok.sel i).symm (.inl u) j := by
      intro j
      change Function.update (d.point z).sel i ((ok.sel i).symm (.inl u)) i j = _
      rw [Function.update_self]
    simp_rw [h]
    exact funext_iff
  · simp only [Hit,supp,target,mem_singleton,forall_eq]
    erw [pin_same]
    exact (ok.med b).eq_symm_apply.symm
  · simp only [Hit,supp,target,mem_singleton,forall_eq]
    erw [pin_same]
    exact (ok.big a).eq_symm_apply.symm
  · simp only [Hit,supp,target,forall_mem_insert,mem_singleton,forall_eq,trigVal_iff]
    erw [pin_same,pin_diff _ _ (trig_ne (d:=d) a (d.axis a u)),pin_same]
    exact and_congr (ok.big a).eq_symm_apply.symm Iff.rfl
  · have neq : d.medIx b ≠ d.bigIx a := by simp [medIx,bigIx]
    simp only [Hit,supp,target,forall_mem_insert,mem_singleton,forall_eq]
    erw [pin_same,pin_diff _ _ neq,pin_same]
    exact and_congr (ok.big a).eq_symm_apply.symm (ok.med b).eq_symm_apply.symm
  · have neq : d.bigIx c ≠ d.bigIx a := by simp [bigIx,ne_of_gt hac]
    simp only [Hit,supp,target,forall_mem_insert,mem_singleton,forall_eq]
    erw [pin_same,pin_diff _ _ neq,pin_same]
    exact and_congr (ok.big a).eq_symm_apply.symm (ok.big c).eq_symm_apply.symm

theorem cover_grid (z x : d.Grid) :
    ∃ l : d.Label, ∀ j ∈ d.supp l, x j = ok.target z l j := by
  obtain ⟨l,h⟩ := ok.covers (d.point x)
  exact ⟨l,(ok.hit_iff z x l).mp h⟩

include ok in
theorem targets (pos : ∀ j, 0 < d.width j) :
    ∃ f : d.Label → d.Grid, ∀ x : d.Grid, ∃ l : d.Label, ∀ j ∈ d.supp l, x j = f l j := by
  let z : d.Grid := fun j => ⟨0,pos j⟩
  exact ⟨ok.target z,ok.cover_grid z⟩

#print axioms hit_iff
#print axioms targets
end Fits
end E1189.Construct.Data

