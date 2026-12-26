import ThinBound

namespace E552.Thin
open E552.Defect E552.Reg E552.PosComb
variable {N k g a b m h w d c p : Nat} {G R H : Rows} {A B : List Nat}

def largeEnough (k c : Nat) := 64*(2*c+301)*(2*c+301) < k

theorem few (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length = k-a)
    (t : Simple (k^2) R) (sub : ∀ x, x<k^2 → R x ⊆ G x)
    (reg : ∀ x, x<k^2 → (R x).length = d)
    (ac : 4*a+1000 ≤ c) (ck : c ≤ k) (dg : d ≤ k-c+100)
    (large : largeEnough k c)
    (na : A.Nodup) (ba : Valid (k^2) A) (nb : B.Nodup) (bb : Valid (k^2) B)
    (sep : Separated R A B) (size : A.length+B.length+h=k^2)
    (ab : A.length ≤ B.length) (cheap : h ≤ (2*c+300)*k) :
    A.length ≤ 2 := by
  let p := k-a-d
  have pp : 0<p := by unfold p; omega
  obtain ⟨m,am,one,two⟩ := two_layers s u deg t sub reg (by unfold p; omega) pp
    na ba nb bb sep size
  have mk := small_image size ab (by omega : k ≤ k-a+(2*c+300)) (by omega)
    large cheap am two
  have ub : m < 2*c+300+1 := by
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
    Separated R [x,y] B ∧ d*d ≤ B.length+d

theorem candidate_symm {x y : Nat} (f : Candidate N d R x y) :
    Candidate N d R y x := by
  obtain ⟨ne,B,nb,bb,sep,len⟩ := f
  exact ⟨Ne.symm ne,B,nb,bb,fun v hv => sep v
    (by simp at hv ⊢; exact Or.symm hv),len⟩

theorem intersect {x y z : Nat} {C : List Nat}
    (s : Simple N R) (u : UniqueCommon N R)
    (reg : ∀ w, w<N → (R w).length = g)
    (xb : x<N)
    (nb : B.Nodup) (bb : Valid N B) (sb : Separated R [x,y] B)
    (nc : C.Nodup) (bc : Valid N C) (sc : Separated R [x,z] C) :
    ∃ D : List Nat, D.Nodup ∧ Valid N D ∧ Separated R [x,y,z] D ∧
      B.length+C.length+g ≤ D.length+g*g := by
  let L := B.filter fun t => decide (t ∉ C)
  let D := B.filter fun t => decide (t ∈ C)
  have nl : L.Nodup := List.filter_sublist.nodup nb
  have nu : (L++C).Nodup := List.nodup_append.mpr ⟨nl,nc,by
    intro a ha b hb e
    exact (of_decide_eq_true (List.mem_filter.mp ha).2) (e.symm ▸ hb)⟩
  have bu : Valid N (L++C) := fun a ha => (List.mem_append.mp ha).elim
    (fun e => bb a (List.mem_filter.mp e).1) (bc a)
  have su : Separated R [x] (L++C) := by
    intro a ha b hb
    obtain rfl := List.mem_singleton.mp ha
    rcases List.mem_append.mp hb with h'|h'
    · exact sb a (by simp) b (List.mem_filter.mp h').1
    · exact sc a (by simp) b h'
  have le := side_bound s u reg (A:=[x]) (by simpa [Valid]) nu bu su (by simp)
  refine ⟨D,List.filter_sublist.nodup nb,fun v hv => bb v (List.mem_filter.mp hv).1,?_,?_⟩
  · intro a ha b hb
    have bv := (List.mem_filter.mp hb).1
    have cv : b ∈ C := of_decide_eq_true (List.mem_filter.mp hb).2
    simp at ha
    rcases ha with rfl|rfl|rfl
    · exact sb a (by simp) b bv
    · exact sb a (by simp) b bv
    · exact sc a (by simp) b cv
  · have e : D.length+L.length=B.length := by
      have sum : S B (fun t => (if t ∈ C then 1 else 0) +
          (if t ∉ C then 1 else 0)) = S B (fun _ => 1) := by
        refine S_eq fun t _ => ?_
        by_cases he : t ∈ C <;> simp [he]
      rw [S_add, S_mem, S_const, Nat.mul_one] at sum
      have e := S_filter B (fun t => decide (t ∉ C)) (fun _ => 1)
      simp only [S_const,Nat.mul_one,decide_eq_true_eq] at e
      rw [← e] at sum
      exact sum
    rw [List.length_append] at le
    omega
end E552.Thin
