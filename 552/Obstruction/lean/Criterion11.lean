import Band11

namespace E552.Counting
open E552.Reg E552.Unrestricted

def Sparse (k c q : Nat) : Prop :=
  ∃ L : List Rows, Cover.Types (k^2) (k-c) L ∧
    L.length^(2*q) < k^(((q-1)*c)*k^2)

theorem many {B b c k q t : Nat} (host : Frame.Host k b (2*(b-B)))
    (Bb : B<b) (qp : 2≤q) (cost : q*(b+9)≤c)
    (large : floorK b c t≤k) (big : (32*c*c*c)^((c-b-2)/2)≤k)
    (par : k^2*(k-c)%2=0) : ¬ Sparse k c q := by
  obtain ⟨G,s,u,deg,cl⟩ := host
  let m := (c-b-2)/2
  have wide := Nat.mul_le_mul_right (b+9) qp
  have mp : 3≤m := by unfold m; omega
  rintro ⟨L,cover,lt⟩
  have lb := types (m:=m) s u deg cl Bb (by unfold m; omega) large par mp big
    (L:=L) (fun H h => cover H ⟨h.1.1,h.1.2.1,h.1.2.2.1⟩)
  have a : (q-1)*c≤(m-3)*(2*q) := by
    have low := Nat.mul_le_mul_left q (show c≤2*(m-3)+(b+9) by unfold m; omega)
    have part : (q-1)*c+c=q*c := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1≤q)]
    rw [Nat.mul_add,show q*(2*(m-3))=(m-3)*(2*q) by ac_rfl] at low
    omega
  have bound := Nat.pow_le_pow_left lb (2*q)
  rw [←Nat.pow_mul,show (m-3)*k^2*(2*q)=(m-3)*(2*q)*k^2 by ac_rfl] at bound
  exact Nat.not_le_of_gt lt (Nat.le_trans
    (Nat.pow_le_pow_right (by unfold floorK at large; omega) (Nat.mul_le_mul_right _ a)) bound)

/-- For every fixed q≥2 this tests exponent (q−1)/(2q).
Repeated representatives and entries which do not describe graphs are allowed. -/
theorem criterion (q : Nat) (qp : 2≤q) :
    UnboundedSaving ↔ ∀ A : Nat, ∃ a : Nat, A≤a ∧
      ∀ D : Nat, ∃ k : Nat, D≤k ∧ Sparse k (2*a+1) q := by
  constructor
  · intro ub A
    refine ⟨A,Nat.le_refl _,?_⟩
    intro D
    obtain ⟨k,large,_,bad⟩ := odd_equivalence.mp ub A (D+1)
    refine ⟨k,by omega,[],?_,?_⟩
    · intro H v
      exact False.elim (bad ⟨H,v⟩)
    · rw [List.length_nil,Nat.zero_pow (show 0<2*q by omega)]
      exact Nat.pow_pos (by omega)
  · intro sparse
    apply Classical.byContradiction
    intro no
    obtain ⟨B,L,all⟩ := Frame.bounded_iff_uniform.mp no
    let b := 2*B+1
    obtain ⟨a,th,pick⟩ := sparse (q*(b+9))
    let c := 2*a+1
    obtain ⟨k,hi,small⟩ := pick (L+floorK b c 0+(32*c*c*c)^((c-b-2)/2))
    have bb : B<b := by unfold b; omega
    have h := all b k bb (by omega) (by unfold floorK at hi; omega) (odd_loss_parity k B)
    exact many (t:=0) (c:=c) h bb qp (by unfold c; omega) (by omega)
      (by omega) (odd_loss_parity _ a) small

end E552.Counting
#print axioms E552.Counting.many
#print axioms E552.Counting.criterion
