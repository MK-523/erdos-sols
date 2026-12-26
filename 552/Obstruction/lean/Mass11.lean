import Far11

namespace E552.Robust
open E552.Defect E552.PosSpec E552.Network E552.Pres
variable {k c B p x r h d f z Y w : Nat} {G H : Rows}

/-- Instead of cutting at a single threshold, charge the full mass of
three-step walks to an arbitrary list of added neighbors. -/
private theorem arithmetic (gap : 4*B+2*p+3≤c) (big : 418*c^2≤k)
    (dk : d=k-c) (rk : r=c-p) (hk : h=2*(c-B))
    (regular : f+1+d*d=k^2+d)
    (cap : Y+h*d≤f) (inc : r*d≤z+r*h+w) (twice : 2*z+r≤2*Y+r*r) :
    c*k ≤ 2*w := by
  have cc := Nat.mul_le_mul_right c (show 1≤c by omega)
  rw [Nat.one_mul,←Nat.pow_two] at cc
  have eq : k^2=d*d+(c*d+c*d)+c*c := by
    rw [show k=d+c by omega,Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.add_mul,Nat.mul_comm d c]
    omega
  rw [eq] at regular
  have rr := Nat.mul_le_mul (show r≤c by omega) (show r≤c by omega)
  have rh := Nat.mul_le_mul (show r≤c by omega) (show h≤2*c by omega)
  rw [Nat.mul_left_comm c 2 c] at rh
  have lin := Nat.mul_le_mul_right d (show c+4*c+3≤2*r+2*h by omega)
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 4,Nat.mul_assoc 2,
    Nat.mul_assoc 2 h] at lin
  rw [Nat.pow_two] at big cc
  rw [show k=d+c by omega,Nat.mul_add c]
  omega

theorem mass (s : Simple (k^2) G) (ug : UniqueCommon (k^2) G)
    (deg : ∀ i, i<k^2 → (G i).length=k-c)
    (h' : Simple (k^2) H) (xb : x<k^2) (low : k-p ≤ (H x).length)
    (gap : 4*B+2*p+3≤c) (big : 418*c^2≤k)
    {L : List Nat} (nd : L.Nodup) (bd : Valid (k^2) L)
    (used : L.length+2*(c-B)*(k-c) ≤ (D (k^2) G x).length)
    (meet : ∀ i, i<k^2 → hits G (D (k^2) G x) i ≤ hits G L i + 2*(c-B)) :
    c*k ≤ 2*S (Minus H G x) (walks3 G x) := by
  let a := c-p
  let h := 2*(c-B)
  let d := k-c
  have cc := Nat.mul_le_mul_right c (show 1≤c by omega)
  rw [Nat.one_mul,←Nat.pow_two] at cc
  have dp : 0<d := by unfold d; omega
  have ht := regular_D s ug deg xb
  rw [← Int.natCast_mul] at ht
  have yd : (D (k^2) G x).length+1+d*d=k^2+d := by unfold d; omega
  have ch := changes s h' xb
  rw [deg _ xb] at ch
  unfold loss at ch
  let A := (Minus H G x).take a
  have al : A.length=a := by
    unfold A
    rw [List.length_take,Nat.min_eq_left (by unfold a; omega)]
  have add := diff h' s
  have na : A.Nodup := (List.take_sublist _ _).nodup (add.nodup x xb)
  have sub : A ⊆ Minus H G x := List.take_subset _ _
  have ba : Valid (k^2) A := fun i hi => add.bound _ xb i (sub hi)
  have bound := Network.union_bound s ug deg dp na ba nd bd
  have cnt : A.length*d ≤ S A (hits G L) + A.length*h + S A (walks3 G x) := by
    rw [← S_const,← S_const A h,← S_add,← S_add]
    refine S_le fun i hi => ?_
    have miss := missing_le s deg dp xb (ba i hi)
    have cap := meet i (ba i hi)
    unfold h d
    omega
  rw [al] at bound cnt
  refine Nat.le_trans (arithmetic gap big rfl rfl rfl yd used cnt bound) (Nat.mul_le_mul_left 2 ?_)
  rw [S_sub na (add.nodup x xb) sub]
  exact S_le fun _ _ => by split <;> omega

end E552.Robust
#print axioms E552.Robust.mass
