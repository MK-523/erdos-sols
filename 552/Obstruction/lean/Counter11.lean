import Layers11Ramsey
import Repair11
import Net11Equiv

namespace E552.Robust
open E552.Reg E552.Gap

/-- All the upper-degree comparisons use the same structured graph. -/
def Resistant (k c B : Nat) : Prop :=
  ∃ G, Simple (k^2) G ∧ UniqueCommon (k^2) G ∧
    (∀ i, i<k^2 → (G i).length=k-c) ∧ Frame.Classes (k^2) (k-c) (2*(c-B)) G ∧
    ∀ p, 4*B+2*p+3≤c → ∀ H, Simple (k^2) H → UniqueCommon (k^2) H →
      (∀ i, i<k^2 → k-p≤(H i).length) → c*k^2 ≤ 7*edits (k^2) G H

theorem resistant_of_host {k c B : Nat} (big : 418*c^2≤k)
    (h : Frame.Host k c (2*(c-B))) : Resistant k c B := by
  obtain ⟨G,s,u,deg,cl⟩ := h
  exact ⟨G,s,u,deg,cl,fun _ gap _ h uh low => linear s u deg cl big gap h uh low⟩

theorem towerResists {r k c B : Nat} (hB : 4≤B) (bc : B<c)
    (big : 418*c^2≤k) (par : k^2*(k-c)%2=0) (eq : k+(c-B)+1=2^(2^r)) :
    Resistant k c B := by
  obtain ⟨K,F,⟨e⟩⟩ := E552.Gap.tower r
  letI : CharTwoField K := F
  have sq := Nat.le_self_pow (show (2:Nat)≠0 by decide) c
  have h := (Square.Layers.twoFifths e (c:=1) (by decide) (by omega) (by omega)).1
  change RegularHost ((2^(2^r)-1)^2) (2^(2^r)-2*1) at h
  rw [←eq,Nat.add_sub_cancel,show k+(c-B)+1-2*1=k+(c-B)-1 by omega] at h
  exact resistant_of_host big (Frame.project (b:=1) (by omega) (by omega) big par h)

/-- A single progression works for an arbitrary finite range of losses,
at roots k depending on the loss. -/
theorem simultaneous (L W C : Nat) :
    ∃ r t : Nat, L<r ∧ 0<t ∧ ∀ n : Nat, let q := 2^(2^(r+t*n))
      ∀ c : Nat, 5<c → c≤C → let k := q-c+4
        L<k ∧ 418*c^2≤k ∧ (∀ x, k-W≤x → x≤k+c-5 → ¬IsPrimePower x) ∧
        Resistant k c 5 := by
  obtain ⟨r,t,hr,ht,window⟩ := exact_windows (L+418*C^2+C+W+1) (C+W)
  refine ⟨r,t,by omega,ht,?_⟩
  intro n q c hc top k
  have high : r+t*n<q := Nat.lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self
  have sq := Nat.pow_le_pow_left top 2
  have one := Nat.le_self_pow (show (2:Nat)≠0 by decide) c
  have big : 418*c^2≤k := by unfold k; omega
  have even : q%2=0 := by
    have pos := Nat.two_pow_pos (r+t*n)
    have eq : q=2^(2^(r+t*n)-1)*2 := by
      rw [←Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel pos]
    rw [eq]; omega
  have par : k^2*(k-c)%2=0 := by
    rw [Nat.mul_mod,show (k-c)%2=0 by unfold k; omega,Nat.mul_zero] <;> decide
  refine ⟨by unfold k; omega,big,?_,towerResists (r:=r+t*n) (by decide) hc big par
    (by change k+(c-5)+1=q; unfold k; omega)⟩
  intro x lo hi
  have rel : k+c=q+4 := by unfold k; omega
  have bad := (window n).2.1 (q-x) (by omega) (by omega)
  change ¬IsPrimePower (q-(q-x)) at bad
  rwa [show q-(q-x)=x by omega] at bad

theorem no_repair {k p : Nat} (hp : 5≤p) (h : Resistant k (6*p+3) 5) :
    ¬ Repair k (6*p+3) p := by
  obtain ⟨G,s,u,d,_,far⟩ := h
  intro repair
  obtain ⟨H,sh,uh,low,small⟩ := repair G s u d
  exact Nat.not_le_of_gt small (far p (by omega) H sh uh low)

/-- Even a prime-power-free interval through k+6p-2 cannot force repair. -/
theorem failures (p L W : Nat) (hp : 5≤p) :
    ∃ k : Nat, L<k ∧ 418*(6*p+3)^2≤k ∧
      (∀ x, k-W≤x → x≤k+6*p-2 → ¬IsPrimePower x) ∧
      ¬ Repair k (6*p+3) p := by
  obtain ⟨r,t,_,_,all⟩ := simultaneous L W (6*p+3)
  obtain ⟨large,big,gap,h⟩ := all 0 (6*p+3) (by omega) (Nat.le_refl _)
  exact ⟨_,large,big,fun x lo hi => gap x lo (by omega),no_repair hp h⟩

end E552.Robust
#print axioms E552.Robust.towerResists
#print axioms E552.Robust.simultaneous
#print axioms E552.Robust.failures
