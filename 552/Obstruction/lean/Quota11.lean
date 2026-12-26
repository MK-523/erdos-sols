import Loss11
import Net11Cover

namespace E552.Reserve
open E552.Defect E552.Network E552.PosSpec
variable {k b B t c x r d a m Y D z h : Nat} {G : Rows}

/-- If h punctured lines through x use at least hd defect neighbors,
the at most h intersections with each graph row cost h per test. -/
private theorem combine (total : r+h=a) (cap : Y+h*d ≤ D)
    (inc : r*d ≤ z+r*(h+t))
    (twice : 2*z+r ≤ 2*Y+r*r) :
    2*(a*d)+a ≤ 2*D+a*a+2*(a*t) := by
  rw [← total]
  have hn : h≤h*h := by
    by_cases e : h=0
    · simp [e]
    · simpa using Nat.mul_le_mul_left h (show 1≤h by omega)
  rw [Nat.mul_add] at inc
  rw [Nat.add_mul r h d,Nat.add_mul r h (r+h),Nat.add_mul r h t,
    Nat.mul_add r r h,Nat.mul_add h r h,Nat.mul_comm h r]
  omega

theorem quota (sg : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ i, i<k^2 → (G i).length=k-b)
    (xb : x<k^2) (large : 3*b^2+4*b+(2*b+2)*t < k)
    (Bb : B≤b) {L : List Nat} (nd : L.Nodup) (bd : Valid (k^2) L)
    (used : L.length+2*(b-B)*(k-b) ≤ (PosSpec.D (k^2) G x).length)
    (meet : ∀ i, i<k^2 → hits G (PosSpec.D (k^2) G x) i ≤ hits G L i + 2*(b-B)) :
    (fewWalks (k^2) t G x).length ≤ 2*B+1 := by
  let d := k-b
  let r := 2*B+2
  let h := 2*(b-B)
  have dp : 0<d := by unfold d; omega
  have ht := regular_D sg u deg xb
  rw [← Int.natCast_mul] at ht
  have yd : (PosSpec.D (k^2) G x).length+1+d*d=k^2+d := by unfold d; omega
  apply Nat.le_of_not_gt
  intro no
  let A := (fewWalks (k^2) t G x).take r
  have al : A.length = r := by
    unfold A
    rw [List.length_take,Nat.min_eq_left (by unfold r; omega)]
  have na : A.Nodup := (List.take_sublist _ _).nodup (List.filter_sublist.nodup List.nodup_range)
  have each : A ⊆ fewWalks (k^2) t G x := List.take_subset _ _
  have ba : Valid (k^2) A := fun i hi => (mem_fewWalks.mp (each hi)).1
  have bound := Network.union_bound sg u deg dp na ba nd bd
  have cnt : A.length*d ≤ S A (hits G L) + A.length*(h+t) := by
    rw [← S_const, ← S_const A (h+t), ← S_add]
    refine S_le fun i hi => ?_
    have miss := missing_le sg deg dp xb (ba i hi)
    have cap := meet i (ba i hi)
    have step := (mem_fewWalks.mp (each hi)).2
    unfold h d
    omega
  rw [al] at bound cnt
  have final := combine (a:=2*b+2) (h:=h) (by unfold h r; omega) used cnt bound
  exact Nat.not_le_of_gt large (Network.cap_arith (d:=d) (t:=t) rfl (by omega) yd final)

#print axioms quota
end E552.Reserve
