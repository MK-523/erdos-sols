import Net11Decode

namespace E552.Network
open E552.Defect E552.PosSpec
variable {N x i d g p k c t : Nat} {H G : Rows} {A Y : List Nat}

/-- Number of length-three walks x--u--v--i in H. Repetition is allowed. -/
def walks3 (H : Rows) (x i : Nat) := S (H i) (hits H (H x))

def fewWalks (N t : Nat) (H : Rows) (x : Nat) :=
  (V N).filter fun i => decide (walks3 H x i ≤ t)

theorem mem_fewWalks : i ∈ fewWalks N t H x ↔ i<N ∧ walks3 H x i ≤ t := by
  simp [fewWalks,V]

theorem removed_no_walk (u : UniqueCommon N G)
    (sh : Simple N H) (sub : ∀ x, x<N → H x ⊆ G x) (xb : x<N)
    (ib : i<N) (ix : i ∈ Pres.Minus G H x) : walks3 H x i = 0 := by
  have cover : H i ⊆ D N H x := fun _ e => sub_D u sub xb (covered_row sh sub ib ix e)
  unfold walks3
  rw [S_eq (g:=fun _ => 0) (fun _ hv => zero_common.mpr (mem_D.mp (cover hv)).2.2),
    S_const,Nat.mul_zero]

theorem many_zero (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (sh : Simple N H)
    (sub : ∀ x, x<N → H x ⊆ G x) (reg : ∀ x, x<N → (H x).length=d)
    (loss : g=d+p) (xb : x<N) :
    p ≤ ((fewWalks N 0 H x).filter fun i => decide (i≠x)).length := by
  obtain ⟨sp,lp⟩ := Pres.minus s sh sub
  have len := lp x xb
  rw [deg x xb,reg x xb] at len
  rw [show p=(Pres.Minus G H x).length by omega]
  apply (sp.nodup x xb).length_le_of_subset
  intro i hi
  have ib := sp.bound x xb i hi
  exact List.mem_filter.mpr ⟨mem_fewWalks.mpr ⟨ib,Nat.le_of_eq (removed_no_walk u sh sub xb ib hi)⟩,
    decide_eq_true (fun e => sp.loopless x xb (e ▸ hi))⟩

private theorem missing_le (sh : Simple N H) (reg : ∀ x, x<N → (H x).length=d)
    (dp : 0<d) (xb : x<N) (ib : i<N) :
    d ≤ hits H (D N H x) i + walks3 H x i := by
  have sd := simple_D N H
  rw [hits_row sh ib (sd.nodup x xb) (sd.bound x xb),walks3,← S_add]
  conv => lhs; rw [← reg i ib,← Nat.mul_one (H i).length,← S_const]
  refine S_le fun v hv => ?_
  by_cases eq : x=v
  · subst v
    have hit : hits H (H x) x = d := by
      unfold hits
      rw [List.filter_eq_self.mpr (by simp),reg x xb]
    omega
  by_cases h : hits H (H x) v=0
  · rw [if_pos (mem_D.mpr ⟨sh.bound i ib _ hv,eq,zero_common.mp h⟩)]
    omega
  omega

private theorem second (sh : Simple N H) (u : UniqueCommon N H)
    (reg : ∀ x, x<N → (H x).length=d) (dp : 0<d)
    (nd : A.Nodup) (bd : Valid N A) :
    S (V N) (fun y => hits H A y * (hits H A y-1)) + A.length ≤ A.length*A.length := by
  have mu : S (V N) (hits H A) = A.length*d := by
    rw [hits_swap sh (validV _) bd, ← S_const]
    exact S_eq fun x hx => (hits_all sh (bd x hx)).trans (reg x (bd x hx))
  have z : S (V N) (fun y => hits H A y * (hits H A y-1)) + A.length*d =
      S (V N) (fun y => hits H A y * hits H A y) := by
    rw [← mu,← S_add]
    apply S_eq
    intro y _
    cases hits H A y <;> simp [Nat.mul_succ]
  have est : S (V N) (fun y => hits H A y * hits H A y) ≤ A.length*(A.length+(d-1)) := by
    rw [← weighted sh bd, ← S_const]
    refine S_le fun x hx => ?_
    have xb := bd x hx
    rw [hits_swap sh (sh.bound x xb) bd]
    have sub : [x] ⊆ A := by simp [hx]
    have h : S A (hits H (H x)) ≤ S A (fun y =>
        1 + if y ∈ [x] then d-1 else 0) := by
      refine S_le fun y hy => ?_
      by_cases e : x = y
      · subst y
        rw [if_pos (by simp)]
        have le : hits H (H x) x ≤ (H x).length := List.filter_sublist.length_le
        rw [reg x xb] at le
        omega
      · exact Nat.le_trans (common_le_one sh u xb (bd y hy) e) (Nat.le_add_right _ _)
    rw [S_add, S_const, Nat.mul_one, ← S_sub (by simp) nd sub (fun _ => d-1),
      S_const, List.length_cons, List.length_nil, Nat.one_mul] at h
    exact h
  have dz := Nat.mul_le_mul_left A.length dp
  rw [Nat.mul_one] at dz
  rw [Nat.mul_add, Nat.mul_sub, Nat.mul_one] at est
  omega

private theorem union_bound (sh : Simple N H) (u : UniqueCommon N H)
    (reg : ∀ x, x<N → (H x).length=d) (dp : 0<d)
    (nd : A.Nodup) (bd : Valid N A) (ny : Y.Nodup) (by' : Valid N Y) :
    2*S A (hits H Y)+A.length ≤ 2*Y.length+A.length*A.length := by
  rw [hits_swap sh bd by']
  let f := fun y => hits H A y * (hits H A y-1)
  have sub : Y ⊆ V N := fun _ h => List.mem_range.mpr (by' _ h)
  have tot : S Y f ≤ S (V N) f := by
    rw [S_sub ny List.nodup_range sub]
    exact S_le fun _ _ => by split <;> omega
  have est : 2*S Y (hits H A) ≤ 2*Y.length + S Y f := by
    rw [← S_mul,Nat.mul_comm 2 Y.length,← S_const,← S_add]
    refine S_le fun y _ => ?_
    unfold f
    by_cases h : hits H A y ≤ 1
    · omega
    have z := Nat.mul_le_mul_right (hits H A y-1) (show 2 ≤ hits H A y by omega)
    omega
  have b : S (V N) f + A.length ≤ A.length*A.length := second sh u reg dp nd bd
  omega

private theorem cap_arith {y : Nat} (dk : d=k-c) (hdk : c<k)
    (yd : y+1+d*d=k^2+d)
    (h : 2*((2*c+2)*d)+(2*c+2) ≤ 2*y + (2*c+2)*(2*c+2) + 2*((2*c+2)*t)) :
    k ≤ 3*c^2+4*c+(2*c+2)*t := by
  have eq : k^2 = d*d+(c*d+c*d)+c*c := by
    rw [show k=d+c by omega,Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.add_mul,Nat.mul_comm d c]
    omega
  rw [eq] at yd
  rw [Nat.add_mul (2*c) 2 d,Nat.mul_assoc 2 c d,
    Nat.add_mul (2*c) 2 (2*c+2),Nat.mul_add (2*c) (2*c) 2,
    Nat.mul_assoc 2 c (2*c), Nat.mul_left_comm c 2 c, Nat.mul_comm (2*c) 2] at h
  rw [Nat.pow_two]
  omega

/-- At most 2c+1 vertices, including the starting vertex if applicable,
have t or fewer three-edge walks from x. All other pairs admit many paths. -/
theorem few_walks_cap (sh : Simple (k^2) H) (u : UniqueCommon (k^2) H)
    (reg : ∀ x, x<k^2 → (H x).length=k-c)
    (xb : x<k^2) (large : 3*c^2+4*c+(2*c+2)*t < k) :
    (fewWalks (k^2) t H x).length ≤ 2*c+1 := by
  let d := k-c
  let r := 2*c+2
  let Y := D (k^2) H x
  have dp : 0<d := by unfold d; omega
  have ht := regular_D sh u reg xb
  rw [← Int.natCast_mul] at ht
  have yd : Y.length+1+d*d=k^2+d := by unfold Y d; omega
  apply Nat.le_of_not_gt
  intro no
  let B := (fewWalks (k^2) t H x).take r
  have bl : B.length = r := by
    unfold B
    rw [List.length_take,Nat.min_eq_left (by unfold r; omega)]
  have nd : B.Nodup := (List.take_sublist _ _).nodup (List.filter_sublist.nodup List.nodup_range)
  have each : B ⊆ fewWalks (k^2) t H x := List.take_subset _ _
  have bd : Valid (k^2) B := fun i hi => (mem_fewWalks.mp (each hi)).1
  have sd := simple_D (k^2) H
  have cap := union_bound sh u reg dp nd bd (sd.nodup x xb) (sd.bound x xb)
  have cnt : B.length*d ≤ S B (hits H Y) + B.length*t := by
    rw [← S_const, ← S_const B t, ← S_add]
    refine S_le fun i hi => ?_
    exact Nat.le_trans (missing_le sh reg dp xb (bd i hi))
      (Nat.add_le_add_left (mem_fewWalks.mp (each hi)).2 _)
  change 2*S B (hits H Y)+B.length ≤ 2*Y.length+B.length*B.length at cap
  rw [bl] at cap cnt
  exact Nat.not_le_of_gt large (cap_arith (d:=d) (t:=t) rfl (by omega) yd (by unfold r at *; omega))

theorem low_cap (sh : Simple (k^2) H) (u : UniqueCommon (k^2) H)
    (reg : ∀ x, x<k^2 → (H x).length=k-c)
    (xb : x<k^2) (large : 418*c^2 ≤ k) :
    (fewWalks (k^2) (100*c) H x).length ≤ 2*c+1 := by
  apply few_walks_cap sh u reg xb
  by_cases z : c=0
  · subst c
    cases k with
    | zero => simp at xb
    | succ n => simp
  have ge := Nat.mul_le_mul_left c (show 1≤c by omega)
  rw [Nat.mul_one] at ge
  rw [Nat.add_mul (2*c),Nat.mul_assoc 2 c (100*c),Nat.mul_left_comm c 100 c,Nat.pow_two]
  rw [Nat.pow_two] at large
  omega

#print axioms many_zero
#print axioms few_walks_cap
#print axioms low_cap
end E552.Network
