import ThinCandidates

namespace E552.Super
open E552.Thin
open E552.Defect E552.Reg E552.PosComb
variable {N k g a b m h w d c p : Nat} {G R H : Rows} {A B : List Nat}

def largeEnough (k c : Nat) := 64*(2*c+601)*(2*c+601) < k

theorem few (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length = k-a)
    (t : Simple (k^2) R) (sub : ∀ x, x<k^2 → R x ⊆ G x)
    (reg : ∀ x, x<k^2 → (R x).length = d)
    (ac : 4*a+2000 ≤ c) (ck : c ≤ k) (dg : d ≤ k-c+200)
    (large : largeEnough k c)
    (na : A.Nodup) (ba : Valid (k^2) A) (nb : B.Nodup) (bb : Valid (k^2) B)
    (sep : Separated R A B) (size : A.length+B.length+h=k^2)
    (ab : A.length ≤ B.length) (cheap : h ≤ (2*c+600)*k) :
    A.length ≤ 2 := by
  let p := k-a-d
  have pp : 0<p := by unfold p; omega
  obtain ⟨m,am,one,two⟩ := two_layers s u deg t sub reg (by unfold p; omega) pp
    na ba nb bb sep size
  have mk := small_image size ab (by omega : k ≤ k-a+(2*c+600)) (by omega)
    large cheap am two
  have ub : m < 2*c+600+1 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=k)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  apply Nat.le_of_not_gt
  intro bad
  have m3 : m+9 < 3*p := by unfold p; omega
  have sp : 3 ≤ p := by omega
  have low := Nat.mul_le_mul_left p sp
  rw [Nat.mul_comm p 3] at low
  have e := Nat.mul_le_mul_left (A.length-3) (show m ≤ p*p by omega)
  rw [Nat.sub_mul, Nat.sub_mul,Nat.mul_comm A.length m] at e
  have z := Nat.mul_lt_mul_of_pos_right m3 pp
  rw [Nat.add_mul, Nat.mul_assoc 3] at z
  rw [Nat.mul_add] at one
  have v := Nat.mul_le_mul_left 3 (show m ≤ 3*p by omega)
  rw [← Nat.mul_assoc] at v
  have e' := Nat.mul_le_mul_right (p*p) (show 3 ≤ A.length by omega)
  omega

def Candidate (N d : Nat) (R : Rows) (x y : Nat) : Prop :=
  x ≠ y ∧ ∃ B : List Nat, B.Nodup ∧ Valid N B ∧
    Separated R [x,y] B ∧ d*d ≤ B.length+d+1

theorem candidate_symm {x y : Nat} (f : Candidate N d R x y) :
    Candidate N d R y x := by
  obtain ⟨ne,B,nb,bb,sep,len⟩ := f
  exact ⟨Ne.symm ne,B,nb,bb,fun v hv => sep v
    (by simp at hv ⊢; exact Or.symm hv),len⟩

end E552.Super
