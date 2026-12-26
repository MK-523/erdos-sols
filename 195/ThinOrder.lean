import Thin
import Shell
open Erdos195
namespace Erdos195.Thin
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def width (m : Nat) := 2*m+1
def price (m i : Nat) := 2*width m * (2*(i+1))

structure Layer (F H : Nat → Nat) (m i : Nat) where
  R : Nat
  tall : 8*m + 3*Shell.major H m + 1 ≤ R
  room : (width m * width m) * (2*(i+1)) ≤ F R
  block : Block F m R (price m i)

def Large (F : Nat → Nat) := ∀ B : Nat, ∃ x : Nat, B ≤ F x

theorem firstLayer {F : Nat → Nat} (mono : Mono F) (div : Divergence F)
    (large : Large F) (H : Nat → Nat) (m i : Nat) : Nonempty (Layer F H m i) := by
  obtain ⟨x,h⟩ := large (width m * width m * (2*(i+1)))
  let R := 8*m+3*Shell.major H m+1+x
  have pos : 0 < price m i := Nat.mul_pos (by unfold width; omega) (by omega)
  exact ⟨⟨R,by unfold R; omega,Nat.le_trans h (mono x R (by unfold R; omega)),
      Classical.choice (blocks mono div m R _ pos)⟩⟩

structure Chain (F H : Nat → Nat) where
  cap : Nat → Nat
  layer : ∀ i, Layer F H (cap i) i
  next : ∀ i, cap (i+1) = (layer i).block.bound

noncomputable def chain {F : Nat → Nat} (mono : Mono F) (div : Divergence F)
    (large : Large F) (H : Nat → Nat) : Chain F H :=
  let L := fun m i => Classical.choice (firstLayer mono div large H m i)
  let C := Nat.rec (motive:=fun _ => Nat) 1 (fun i m => (L m i).block.bound)
  ⟨C,fun i => L (C i) i,fun _ => rfl⟩

namespace Chain
variable {F H : Nat → Nat} (s : Chain F H)

def inside (i x : Nat) := (s.layer i).block.holds x
def radius (i : Nat) := (s.layer i).R

theorem span (i : Nat) :
    8*s.cap i + 3*Shell.major H (s.cap i)+1 ≤ s.radius i ∧ s.radius i ≤ s.cap (i+1) := by
  have a := s.layer i
  refine ⟨(s.layer i).tall,?_⟩
  rw [s.next i]
  exact (s.layer i).block.finite _ ((s.layer i).block.contains _ (Nat.le_refl _))

theorem capMono {i j : Nat} (h : i ≤ j) : s.cap i ≤ s.cap j := by
  induction j with
  | zero => have : i=0 := by omega
            subst i; omega
  | succ j ih =>
    by_cases e : i=j+1
    · subst i; omega
    · have := ih (by omega)
      have := s.span j
      omega

theorem radMono {i j : Nat} (h : i ≤ j) : s.radius i ≤ s.radius j := by
  by_cases e : i=j
  · subst i; omega
  have := s.capMono (i:=i+1) (j:=j) (by omega)
  have := s.span i
  have := s.span j
  omega

theorem high (i : Nat) : i < s.radius i := by
  induction i with
  | zero => have := s.span 0; omega
  | succ i ih => have := s.span i; have := s.span (i+1); omega

theorem inn {x i : Nat} (h : x ≤ s.radius i) : s.inside i x :=
  (s.layer i).block.contains _ h

theorem out {x i : Nat} (h : s.inside i x) : x ≤ s.cap (i+1) := by
  rw [s.next i]
  exact (s.layer i).block.finite _ h

theorem least (x : Nat) :
    ∃ i, s.inside i x ∧ ∀ j, s.inside j x → i ≤ j := by
  suffices h : ∀ k : Nat, s.inside k x → ∃ i, s.inside i x ∧ ∀ j, s.inside j x → i ≤ j from
    h x (s.inn (by have := s.high x; omega))
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro e
    by_cases h : ∃ j, j < k ∧ s.inside j x
    · obtain ⟨j,p,q⟩ := h
      exact ih j p q
    · exact ⟨k,e,fun j u => Nat.le_of_not_gt (fun v => h ⟨j,v,u⟩)⟩

noncomputable def idx (x : Int) := Classical.choose (s.least x.natAbs)

theorem mem (x : Int) : s.inside (s.idx x) x.natAbs :=
  (Classical.choose_spec (s.least x.natAbs)).1

theorem earlier {x : Int} {i : Nat} (h : s.inside i x.natAbs) : s.idx x ≤ i :=
  (Classical.choose_spec (s.least x.natAbs)).2 i h

theorem small {x : Int} {i : Nat} (h : s.idx x < i) : x.natAbs ≤ s.cap i :=
  Nat.le_trans (s.out (s.mem x)) (s.capMono h)

noncomputable def w (x : Int) := 2*s.cap (s.idx x+1) + s.idx x%2

theorem big (x : Int) : 2*x.natAbs ≤ s.w x := by
  have := s.out (s.mem x)
  unfold w
  omega

theorem ord {x y : Int} (h : BandKey.rank s.w x < BandKey.rank s.w y) :
    s.idx x ≤ s.idx y := by
  have p := BandKey.mono _ _ _ h
  unfold w at p
  apply Nat.le_of_not_gt
  intro e
  have := s.capMono (i:=s.idx y+1) (j:=s.idx x) e
  have := s.span (s.idx x)
  omega

theorem exit {a b c d : Int} (ac : a+c=2*b) (bd : b+d=2*c)
    (ab : BandKey.rank s.w a < BandKey.rank s.w b)
    (bc : BandKey.rank s.w b < BandKey.rank s.w c)
    (cd : BandKey.rank s.w c < BandKey.rank s.w d) :
    s.idx a < s.idx b ∧ s.idx b < s.idx d := by
  have u := s.ord ab
  have v := s.ord bc
  have z := s.ord cd
  have dd : s.idx d ≤ s.idx b+1 := by
    have ha := Nat.le_trans (s.out (s.mem a)) (s.capMono (Nat.succ_le_succ u))
    have hb := s.out (s.mem b)
    have a1 := s.span (s.idx b+1)
    apply s.earlier
    apply s.inn
    change a.natAbs ≤ s.cap (s.idx b+1) at ha
    omega
  have lt : s.idx b < s.idx d := by
    apply Nat.lt_of_not_ge
    intro le
    apply BandKey.triple _ _ _ _ bd bc cd <;> unfold w
    · rw [show s.idx b = s.idx c by omega]
    · rw [show s.idx c = s.idx d by omega]
  refine ⟨?_,lt⟩
  apply Nat.lt_of_not_ge
  intro e
  have f : s.idx a = s.idx b := by omega
  have g : s.idx c = s.idx d := by
    apply Classical.byContradiction
    intro ne
    apply BandKey.triple _ _ _ _ ac ab bc <;> unfold w
    · rw [f]
    · rw [show s.idx b=s.idx c by omega]
  apply BandKey.obstruct _ _ _ _ _ ac bd ab bc cd
  · unfold w; rw [f]
  · unfold w; rw [g]
  · right; unfold w; omega

theorem stepBound {a b c d : Int} (ac : a+c=2*b) (bd : b+d=2*c)
    (ab : BandKey.rank s.w a < BandKey.rank s.w b)
    (bc : BandKey.rank s.w b < BandKey.rank s.w c)
    (cd : BandKey.rank s.w c < BandKey.rank s.w d) :
    H a.natAbs + 2*a.natAbs < (b-a).natAbs := by
  have p := s.exit ac bd ab bc cd
  have m := s.small p.1
  have r := Shell.majorizes H m
  have t := s.span (s.idx b)
  have : s.radius (s.idx b) < d.natAbs :=
    Nat.lt_of_not_ge (fun e => by have h := s.earlier (x:=d) (s.inn e); omega)
  omega

end Chain
#print axioms Chain.stepBound
end Erdos195.Thin
