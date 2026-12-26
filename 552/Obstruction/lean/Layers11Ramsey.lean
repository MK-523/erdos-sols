import Layers11Interval
namespace Square.Layers
open E552.Gap CharTwoField Quadratic Aff
open Square.Critical (plusOne translate inv_nz inv_again sizeSubtype)
open Square.General Square.Star
variable {K : Type} [CharTwoField K] {q c m h n : Nat} {M : Plan K q c m}

open E552 E552.Reg E552.Unrestricted
variable {d N : Nat}

theorem regular (e : Elements K q) (even : d%2=0) (minD : 4≤d) (maxD : d+2≤q)
    (lo : (q-1)*(d+1)≤N) (hi : N≤last q d) : RegularHost N d := by
  obtain ⟨_,h⟩ := interval e even minD maxD lo hi
  exact h.regular

private theorem avoid (h : RegularHost N d) (le : d≤N) :
    ¬ Forces N (N-d) := by
  obtain ⟨G,s,u,r⟩ := h
  have host : Host N d := ⟨G,s,u,fun i hi => Nat.le_of_eq (r i hi).symm⟩
  have iff' := host_iff (N-d) d
  rw [Nat.sub_add_cancel le] at iff'
  exact fun forced => forces_iff.mp forced (iff'.mp host)

/-- The regular hosts yield ordinary two-colour Ramsey witnesses. -/
theorem ramsey (e : Elements K q) (even : d%2=0) (minD : 4≤d) (maxD : d+2≤q)
    (lo : (q-1)*(d+1)≤N) (hi : N≤last q d) : ¬ Forces N (N-d) := by
  have le := Nat.mul_le_mul_right (d+1) (show 1≤q-1 by omega)
  rw [Nat.one_mul] at le
  exact avoid (regular e even minD maxD lo hi) (by omega)

theorem towerInterval (r : Nat) (even : d%2=0) (minD : 4≤d) (maxD : d+2≤2^(2^r))
    (lo : (2^(2^r)-1)*(d+1)≤N) (hi : N≤last (2^(2^r)) d) :
    RegularHost N d ∧ ¬ Forces N (N-d) := by
  obtain ⟨K,F,⟨e⟩⟩ := E552.Gap.tower r
  letI : CharTwoField K := F
  exact ⟨regular e even minD maxD lo hi,ramsey e even minD maxD lo hi⟩

/-- Root and star-square specializations. The numerical condition also
covers the small-degree branch when c can exceed one quarter of q. -/
theorem squares (e : Elements K q) (cp : 0<c) (room : 2*c+4≤q)
    (fit : q<2*(q-2*c) ∨ c^2+3*(q-2*c)≤q*(q-2*c)) :
    let k := q-c
    let d := q-2*c
    RegularHost (k^2) d ∧ RegularHost (k^2+d) d ∧
      ¬ Forces (k^2) (k^2-d) ∧ ¬ Forces (k^2+d) (k^2) := by
  intro k d
  have minD : 4≤d := by unfold d; omega
  have maxD : d+2≤q := by unfold d; omega
  have even : d%2=0 := by
    obtain ⟨v,hv⟩ := evenField e
    unfold d; omega
  have eq : k^2=q*d+c^2 := by
    unfold d k
    rw [←Critical.order (show 2*c≤q by omega),Nat.mul_comm]
  have low : (q-1)*(d+1)≤k^2 := by
    have t : 2*c-1+(c-1)^2=c^2 := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt cp)
      simp only [Nat.succ_sub_one,Nat.pow_two,Nat.succ_mul,Nat.mul_succ]
      omega
    have a : (q-1)*d+d=q*d := by
      rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1≤q by omega)]
    have dc : d+2*c=q := Nat.sub_add_cancel (by omega)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have high : k^2+d≤last q d := by
    unfold last
    split
    · have lt := Nat.pow_lt_pow_left (show k<q by unfold k; omega)
        (show (2:Nat)≠0 by decide)
      omega
    · have ok : c^2+3*d≤q*d := fit.resolve_left ‹¬q<2*d›
      have a : d*(q-1)+d=q*d := by
        rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1≤q by omega),Nat.mul_comm]
      rw [Nat.mul_assoc]; omega
  have u := regular e even minD maxD low (Nat.le_trans (Nat.le_add_right _ d) high)
  have v := regular e even minD maxD (Nat.le_trans low (Nat.le_add_right _ d)) high
  have z := avoid v (Nat.le_add_left _ _)
  rw [Nat.add_sub_cancel] at z
  have dk : d≤k := by unfold d k; omega
  exact ⟨u,v,avoid u (Nat.le_trans dk (Nat.le_self_pow (by decide) _)),z⟩

theorem twoFifths (e : Elements K q) (cp : 0<c) (room : 2*c+4≤q)
    (loss : 5*c≤2*q) :
    let k := q-c
    let d := q-2*c
    RegularHost (k^2) d ∧ RegularHost (k^2+d) d ∧
      ¬ Forces (k^2) (k^2-d) ∧ ¬ Forces (k^2+d) (k^2) := by
  apply squares e cp room
  right
  let d := q-2*c
  have ad : 2*c+d=q := by unfold d; omega
  have u := Nat.mul_le_mul_left c (show c≤2*d by omega)
  have v := Nat.mul_le_mul_right d (show 3≤d by omega)
  change c^2+3*d≤q*d
  rw [Nat.pow_two,←ad,Nat.add_mul]
  rw [Nat.mul_left_comm,←Nat.mul_assoc] at u
  exact Nat.add_le_add u v

end Square.Layers
#print axioms Square.Layers.regular
#print axioms Square.Layers.ramsey
#print axioms Square.Layers.towerInterval
#print axioms Square.Layers.squares
#print axioms Square.Layers.twoFifths
