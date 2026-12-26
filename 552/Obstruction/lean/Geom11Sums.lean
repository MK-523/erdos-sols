import Geom11Peak
namespace Square.Geom
open Square.Fault Classical
variable {α β : Type} {q h b t F k c : Nat} {I : α → β → Prop}
  {B X A : List α} {D Y C : List β}

variable {L : Nat}

private theorem bulk (p : Plane q I) (s : Partition q b B X) (r : Partition q b D Y)
    (len : A.length=h) :
    h*b ≤ S (D++Y) (fun y => wt I A y * wt I B y) := by
  rw [← show S A (fun x => S (part (D++Y) (I x)) (wt I B)) =
      S (D++Y) (fun y => wt I A y * wt I B y) from partWeight (rev I) (wt I B) _ _]
  have low : S A (fun _ => b) ≤ S A (fun x => S (part (D++Y) (I x)) (wt I B)) := by
    refine S_le fun x _ => ?_
    have eq : S (part (D++Y) (I x)) (wt I B) = b+(if x ∈ B then q else 0) :=
      (project p.dual r.nd r.cover s.gone x).trans (by rw [s.lb])
    rw [eq]; omega
  rw [S_const,len] at low
  exact low

private theorem peaks_sum (p : Plane q I) (a : Scale q h b t F L)
    (np : A.Nodup) (len : A.length=h) (nk : C.Nodup) (lk : C.length≤2*h) :
    8*S C (wt I A) ≤ h*h := by
  have z := weight_bound (F:=2*h) (t:=64) (w:=fun _ => 1) p np nk (fun _ _ => by decide)
    (by rw [S_const,Nat.mul_one,len]; omega) lk
  simp only [S_const,Nat.mul_one] at z
  rw [Nat.mul_mul_mul_comm 2 h 2 h] at z
  change 64*S C (wt I A) ≤ _ at z
  have := a.square
  omega

theorem gain (p : Plane q I) (s : Partition q b B X) (r : Partition q b D Y)
    (u : Budget h F I B X D) (v : Budget h F (rev I) D Y B)
    (a : Scale q h b t F L) :
    h*b ≤ S D (wt I B) + L*(h*h) + L*(h*L) +
      (q+1)*S (peaks L (rev I) D Y B) (wt I ((peaks L I B X D).take h)) := by
  let P := (peaks L I B X D).take h
  let K := peaks L (rev I) D Y B
  have np : P.Nodup := (nPeak s).take
  have sub : P ⊆ peaks L I B X D := List.take_subset _ _
  have len : P.length=h := by
    simp [P,Nat.min_eq_left (peak_lower p s r u v a)]
  let f := fun y => if y ∈ K then 0 else wt I B y
  have bd : ∀ y, f y≤L := by
    intro y
    unfold f
    split
    · exact Nat.zero_le _
    · next z => exact Nat.le_of_not_gt fun hi => z ((peak_mem r).mpr hi)
  have low := bulk p s r len
  have charge : S (D++Y) (fun y => wt I P y * wt I B y) ≤
      S (D++Y) (fun y => wt I P y * f y + (q+1)*(if y ∈ K then wt I P y else 0)) := by
    refine S_le fun y _ => ?_
    by_cases e : y ∈ K
    · rw [if_pos e, Nat.mul_comm (q+1)]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (wt_le p s.gone y)) (Nat.le_add_left _ _)
    · simp [f,e]
  have nk : K.Nodup := nPeak r
  have inc : K ⊆ D++Y := fun {_} _ => r.cover _
  rw [S_add,S_mul,← restrict nk r.nd inc (wt I P),sAppend D Y (fun y => wt I P y * f y)] at charge
  have seen := weighted p np r.nd r.cover r.gone f (fun y _ => bd y)
  rw [len] at seen
  have sf : S D f ≤ S D (wt I B) := S_le fun y _ => by unfold f; split <;> omega
  have miss : S Y (fun y => wt I P y * f y) ≤ S Y (fun y => L*wt I P y) := by
    refine S_le fun y _ => ?_
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (bd y)
  rw [S_mul,swapWeight] at miss
  have e : S P (wt (rev I) Y) ≤ S P (fun _ => L) :=
    S_le fun x hx => (peak_count p s r u v a (sub hx)).1
  rw [S_const,len] at e
  have e' := Nat.mul_le_mul_left L e
  change h*b ≤ S D (wt I B) + L*(h*h) + L*(h*L) + (q+1)*S K (wt I P)
  omega


private theorem close {w z : Nat} (a : Scale q h b t F L)
    (low : h*b ≤ z + L*(h*h) + L*(h*L) + (q+1)*w)
    (top : z + t*(q+1) ≤ F + h*(q+b)) (cap : 8*w ≤ h*h) :
    (h*h)*(q+1) ≤ 16*F := by
  have sq := a.square
  have st := a.stack
  have high := a.large
  have gap := Nat.mul_le_mul_right (q+1) a.gap
  rw [Nat.mul_assoc 4] at gap
  have sc := Nat.mul_le_mul_right (q+1) sq
  have sp := Nat.mul_le_mul_left h (show q≤q+1 by omega)
  rw [Nat.mul_assoc 4096] at sc
  have peak := Nat.mul_le_mul_left (q+1) cap
  rw [Nat.mul_left_comm (q+1) 8,Nat.mul_comm (q+1) (h*h)] at peak
  have ll := Nat.mul_le_mul_left h (show L*L≤q by omega)
  have lf := Nat.mul_le_mul_left L st
  have lh := Nat.mul_le_mul_right (L*L) (show 1≤h by have := a.hmin; omega)
  rw [Nat.one_mul] at lh
  rw [Nat.mul_left_comm L h L] at low
  rw [Nat.mul_add h q b] at top
  omega

theorem obstruction (p : Plane q I) (s : Partition q b B X) (r : Partition q b D Y)
    (u : Budget h F I B X D) (v : Budget h F (rev I) D Y B)
    (a : Scale q h b t F L) :
    (h*h)*(q+1) ≤ 16*F := by
  have lk := peak_upper p.dual r s v u a
  have np : ((peaks L I B X D).take h).Nodup := (nPeak s).take
  have len : ((peaks L I B X D).take h).length=h := by
    simp [Nat.min_eq_left (peak_lower p s r u v a)]
  exact close a (gain p s r u v a) (total_weight p s r u a.shift)
    (peaks_sum p a np len (nPeak r) lk)

end Square.Geom
#print axioms Square.Geom.obstruction
