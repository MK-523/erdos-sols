import Fixed11

namespace E552.Ball
open E552.Counting E552.Reg E552.Robust E552.Unrestricted

/-- Only the regular graphs with the indicated classes and the universal
one-sided deletion bound have to be covered. Centers may be arbitrary. -/
def Target (k c B a p : Nat) (H : Rows) :=
  Cover.Valid (k^2) (k-c) H ∧
  Frame.Classes (k^2) (k-c) (2*(c-(B+4*a+8))) H ∧ Far k c p H

def Short (k c B a p : Nat) : Prop :=
  ∃ L : List Rows, L.length < k^(a*k^2) ∧ Net (k^2) (a*k^2) (Target k c B a p) L

variable {k c B a p b : Nat}

/-- A structured host at loss b forces large covering number at loss c. -/
theorem obstruction (eq : b+4*a+8=c) (gap : 4*(B+4*a+8)+2*p+3≤c)
    (large : fixedThreshold c a 0≤k) (par : k^2*(k-c)%2=0)
    (host : Frame.Host k b (2*(b-B))) : ¬Short k c B a p := by
  obtain ⟨G,s,u,deg,cl⟩ := host
  have bb : B<b := by omega
  have bc : b<c := by omega
  have num : c-(4*a+8)=b := by omega
  unfold fixedThreshold at large
  rw [num] at large
  rintro ⟨L,lt,net⟩
  have full : Net (k^2) (a*k^2) (Within k c B b 0 G) L := by
    intro H h
    have lines := trim h.1 bb bc
    rw [show B+(c-b)=B+4*a+8 by omega] at lines
    refine net H ⟨⟨h.1.1,h.1.2.1,h.1.2.2.1⟩,lines,?_⟩
    intro T st ut low
    exact linear (B:=B+4*a+8) (c:=c) h.1.1 h.1.2.1 h.1.2.2.1 lines
      (by omega) gap st ut low
  have lb := bound (m:=2*a+3) s u deg cl bb (by omega) (by omega) par
    (by omega) (by omega) full
  rw [show 2*a+3-a-3=a by omega] at lb
  exact Nat.not_le_of_gt lt lb

private theorem odd_sub {j : Nat} (eq : b+4*a+8=2*j+1) (k : Nat) :
    k^2*(k-b)%2=0 := by
  rw [show b=2*(j-(2*a+4))+1 by omega]
  exact odd_loss_parity k _

/-- All choices a,p,c may depend on B but must precede the choice of k. -/
theorem compression :
    UnboundedSaving ↔ ∀ B : Nat, 5≤B → ∃ a p j : Nat, 0<a ∧
      4*(B+4*a+8)+2*p+3≤2*j+1 ∧
      ∀ D : Nat, ∃ k, D<k ∧ Short k (2*j+1) B a p := by
  constructor
  · intro ub B _
    let j := 2*(B+12)+2
    refine ⟨1,0,j,by decide,by unfold j; omega,?_⟩
    intro D
    obtain ⟨k,hi,_,bad⟩ := odd_equivalence.mp ub j (D+1)
    refine ⟨k,by omega,[],Nat.pow_pos (by omega),?_⟩
    intro H h
    exact False.elim (bad ⟨H,h.1⟩)
  · intro short
    apply Classical.byContradiction
    intro no
    obtain ⟨A,all⟩ := all_admissible.mp no
    let B := 2*A+6
    obtain ⟨L,src⟩ := all (2*(A+1)+1) (by omega)
    obtain ⟨a,p,j,_,gap,h⟩ := short B (by unfold B; omega)
    let c := 2*j+1
    let b := c-(4*a+8)
    have eq : b+4*a+8=c := by unfold b c; omega
    obtain ⟨k,big,small⟩ := h (L+418*b^2+fixedThreshold c a 0)
    have parent := src (k+(b-B)) (by omega) (odd_loss_parity _ _)
    have host : Frame.Host k b (2*(b-B)) :=
      Frame.project (b:=2*(A+1)+1) (by unfold b c; omega) (by unfold b c B at *; omega)
        (by omega) (odd_sub eq k) parent
    exact obstruction eq gap (by omega) (odd_loss_parity k j) host small

/-- For every allowed parameter choice the opposite of Short occurs
arbitrarily late, even after excluding prime powers up to k+c-(B+4a+8). -/
theorem obstruction_windows (B a p j W L : Nat) (bigB : 5≤B)
    (gap : 4*(B+4*a+8)+2*p+3≤2*j+1) :
    ∃ k, L<k ∧ 418*(2*j+1)^2≤k ∧
      (∀ x, k-W≤x → x≤k+(2*j+1)-(B+4*a+8) → ¬Gap.IsPrimePower x) ∧
      ¬ Short k (2*j+1) B a p := by
  let c := 2*j+1
  let b := c-(4*a+8)
  have eq : b+4*a+8=c := by unfold b c; omega
  have bb : B<b := by unfold b c; omega
  obtain ⟨r,d,hr,_,window⟩ := Gap.exact_windows
    (L+fixedThreshold c a 0+418*b^2+W+c+1) (W+c)
  let q := 2^(2^(r+d*0))
  let k := q-(b-B)-1
  have high : r+d*0<q := Nat.lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self
  have rel : k+(b-B)+1=q := by unfold k; omega
  have large : fixedThreshold c a 0 ≤ k := by omega
  have host : Resistant k b B :=
    towerResists (r:=r+d*0) (by omega) bb (by omega) (odd_sub eq k) rel
  obtain ⟨G,s,u,deg,cl,_⟩ := host
  refine ⟨k,by omega,by change 418*c^2≤k; unfold fixedThreshold at large; omega,?_,
    obstruction eq gap large (odd_loss_parity k j) ⟨G,s,u,deg,cl⟩⟩
  intro x lo hi
  change x≤k+c-(B+4*a+8) at hi
  have bad := (window 0).2.1 (q-x) (by omega) (by omega)
  change ¬Gap.IsPrimePower (q-(q-x)) at bad
  rwa [show q-(q-x)=x by omega] at bad

end E552.Ball
#print axioms E552.Ball.obstruction
#print axioms E552.Ball.compression
#print axioms E552.Ball.obstruction_windows
