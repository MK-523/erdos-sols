import Apart11

namespace E552.Ball
open E552.Counting E552.Reg E552.Robust

/-- A constant shortfall of 4a+13 in the class parameter, independent of c.
The same graphs are separated in edit distance and resist all repairs in range. -/
def Fixed (k c a t : Nat) :=
  let b := c-(4*a+8)
  ∃ (G : Rows) (F : Nat → Rows),
    Cover.Valid (k^2) (k-b) G ∧
    (∀ i, i<k^(a*k^2) → Within k c 5 b t G (F i) ∧
      Frame.Classes (k^2) (k-c) (2*(c-(4*a+13))) (F i) ∧
      ∀ p, 16*a+55+2*p≤c → Far k c p (F i)) ∧
    ∀ i j, i<j → j<k^(a*k^2) → ¬ Close (k^2) (a*k^2) (F j) (F i)

def fixedThreshold (c a t : Nat) :=
  floorK (c-(4*a+8)) c t + (32*c*c*c)^(2*a+3)*2^(c+2*a+1) + 418*c^2

theorem fixed {k c a t : Nat} (wide : 4*a+13<c) (large : fixedThreshold c a t ≤ k)
    (par : k^2*(k-c)%2=0)
    (host : Frame.Host k (c-(4*a+8)) (2*((c-(4*a+8))-5))) :
    Fixed k c a t := by
  let b := c-(4*a+8)
  unfold fixedThreshold at large
  obtain ⟨G,s,u,deg,cl⟩ := host
  have bb : 5<b := by unfold b; omega
  have bc : b<c := by unfold b; omega
  have enough (L : List Rows) (h : Net (k^2) (a*k^2) (Within k c 5 b t G) L) :
      k^(a*k^2) ≤ L.length := by
    have bd := bound (m:=2*a+3) (b:=b) s u deg cl bb
      (by unfold b; omega) (by unfold b; omega) par (by omega) (by omega) h
    rwa [show 2*a+3-a-3=a by omega] at bd
  obtain ⟨F,good,apart⟩ := pack enough
  refine ⟨G,F,⟨s,u,deg⟩,?_,apart⟩
  intro i hi
  have ok := good i hi
  have lines := trim ok.1 bb bc
  rw [show 5+(c-b)=4*a+13 by unfold b; omega] at lines
  refine ⟨ok,lines,?_⟩
  intro p gap T st ut low
  exact linear (B:=4*a+13) (c:=c) ok.1.1 ok.1.2.1 ok.1.2.2.1 lines
    (by omega) (by omega) st ut low

/-- For every c>4a+13 there are arbitrarily large roots with these
families, even without a prime power up to k+c-(4a+13). -/
theorem abundant (c a t W L : Nat) (wide : 4*a+13<c) :
    ∃ k, L<k ∧ 418*c^2≤k ∧
      (∀ x, k-W≤x → x≤k+c-(4*a+13) → ¬Gap.IsPrimePower x) ∧ Fixed k c a t := by
  let b := c-(4*a+8)
  obtain ⟨r,d,_,_,all⟩ := simultaneous (L+fixedThreshold c a t) W b
  obtain ⟨large,_,gap,G,s,u,deg,cl,_⟩ := all 0 b (by unfold b; omega) (Nat.le_refl _)
  let q := 2^(2^(r+d*0))
  let k := q-b+4
  change L+fixedThreshold c a t<k at large
  have kc : c<k := by unfold fixedThreshold floorK at large; omega
  have even : q%2=0 := by
    have pos := Nat.two_pow_pos (r+d*0)
    have eq : q=2^(2^(r+d*0)-1)*2 := by
      rw [←Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel pos]
    rw [eq]; omega
  have parity : (k-c)%2=0 := by unfold k b at *; omega
  have par : k^2*(k-c)%2=0 := by rw [Nat.mul_mod,parity,Nat.mul_zero] <;> decide
  refine ⟨k,by omega,by unfold fixedThreshold at large; omega,?_,
    fixed wide (by omega) par ⟨G,s,u,deg,cl⟩⟩
  intro x lo hi
  exact gap x lo (by change x≤k+b-5; unfold b; omega)

end E552.Ball
#print axioms E552.Ball.fixed
#print axioms E552.Ball.abundant
