import Defect

namespace E552.Block
open E552.Defect

variable {N d g k a m : Nat} {G : Rows} {A Z U : List Nat}

private theorem cauchy (L : List Nat) (f : Nat → Nat) :
    S L f * S L f ≤ L.length * S L (fun x => f x * f x) := by
  have h : S L (fun x => S L (fun y => f x * f y + f x * f y)) ≤
      S L (fun x => S L (fun y => f x * f x + f y * f y)) :=
    S_le fun x _ => S_le fun y _ => (square (f x) (f y)).1
  have t : S L (fun x => f x * S L f) = S L f * S L f := by
    rw [← S_mul]
    exact S_eq fun _ _ => Nat.mul_comm _ _
  simp only [S_add, S_const, S_mul, t] at h
  omega

private theorem first (s : Simple N G) (deg : ∀ x, x < N → (G x).length = d)
    (ba : Valid N A) : S (V N) (hits G A) = A.length*d := by
  rw [hits_swap s (validV _) ba, ← S_const]
  exact S_eq fun x hx => (hits_all s (ba x hx)).trans (deg x (ba x hx))

private theorem second (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x < N → (G x).length = d) (nd : Z.Nodup) (bd : Valid N Z) :
    S (V N) (fun y => hits G Z y * hits G Z y) ≤ Z.length*(Z.length+(d-1)) := by
  rw [← weighted s bd, ← S_const]
  refine S_le fun x hx => ?_
  have xb := bd x hx
  rw [hits_swap s (s.bound x xb) bd]
  have sub : [x] ⊆ Z := by simp [hx]
  have h : S Z (hits G (G x)) ≤ S Z (fun y =>
      1 + if y ∈ [x] then d-1 else 0) := by
    refine S_le fun y hy => ?_
    by_cases e : x = y
    · subst y
      rw [if_pos (by simp)]
      have le : hits G (G x) x ≤ (G x).length := List.filter_sublist.length_le
      rw [deg x xb] at le
      omega
    · exact Nat.le_trans (common_le_one s u xb (bd y hy) e) (Nat.le_add_right _ _)
  rw [S_add, S_const, Nat.mul_one, ← S_sub (by simp) nd sub (fun _ => d-1),
    S_const, List.length_cons, List.length_nil, Nat.one_mul] at h
  exact h

private theorem complement (nd : U.Nodup) (bd : Valid N U) (f : Nat → Nat) :
    S U f + S ((V N).filter fun x => decide (x ∉ U)) f = S (V N) f := by
  have sub : U ⊆ V N := fun _ h => List.mem_range.mpr (bd _ h)
  rw [S_filter,S_sub nd List.nodup_range sub,← S_add]
  exact S_eq fun x _ => by by_cases e : x ∈ U <;> simp [e]

theorem spread (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (nu : U.Nodup) (bu : Valid N U) :
    U.length*(g*g) + U.length*U.length ≤ N*(U.length+g) + 2*S U (hits G U)*g := by
  let A := (V N).filter fun x => decide (x ∉ U)
  let h := U.length
  let f := hits G U
  let b := S U f
  let r := S A f
  have n : h + A.length = N := by
    have e := complement nu bu (fun _ => 1)
    simpa only [S_const,Nat.mul_one,List.length_range] using e
  have eq : b+r = h*g := (complement nu bu f).trans (first s deg bu)
  have mm : S A (fun x => f x*f x) ≤ h*(h+g) := by
    have e := complement nu bu (fun x => f x*f x)
    refine Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e)) ?_
    exact Nat.le_trans (second s u deg nu bu) (Nat.mul_le_mul_left _ (by unfold h; omega))
  have sq : r*r ≤ A.length*(h*(h+g)) := Nat.le_trans (cauchy A f)
    (Nat.mul_le_mul_left _ mm)
  have prod : h*g*(h*g) ≤ A.length*(h*(h+g)) + 2*b*(h*g) := by
    rw [← eq]
    have e : (b+r)*(b+r)+b*b = r*r+2*b*(b+r) := by grind only
    omega
  have red : h*(g*g) ≤ A.length*(h+g)+2*b*g := by
    by_cases zero : h = 0
    · rw [zero,Nat.zero_mul]; omega
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero zero)
    rw [Nat.mul_add h (A.length*(h+g))]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) <| Nat.le_trans prod
      (Nat.le_of_eq (by ac_rfl))
  change h*(g*g) + h*h ≤ N*(h+g)+2*b*g
  rw [← n,Nat.add_mul,Nat.mul_add h]
  omega

end E552.Block
