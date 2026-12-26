import Init
namespace E552.Reserve
variable {α : Type} [DecidableEq α]

structure Term (α : Type) where
  scope : List α
  scale : Nat
  low : Nat
  high : Nat

abbrev Partial (α : Type) := α → Option Bool

def factor (q l h : Nat) : Option Bool → Nat
  | none => (q-1)*l + h
  | some false => q*l
  | some true => q*h

def prod (q l h : Nat) (f : Partial α) : List α → Nat
  | [] => 1
  | x::xs => factor q l h (f x)*prod q l h f xs

def value (q : Nat) (f : Partial α) (t : Term α) :=
  t.scale*prod q t.low t.high f t.scope

def score (q : Nat) (f : Partial α) (ts : List (Term α)) :=
  (ts.map (value q f)).sum

def set (f : Partial α) (a : α) (v : Bool) : Partial α :=
  fun x => if x=a then some v else f x

variable {f : Partial α} {a : α} {q l h : Nat} {xs : List α} {ts : List (Term α)}

omit [DecidableEq α] in
private theorem unchanged {g : Partial α} (hh : ∀ x ∈ xs, f x = g x) :
    prod q l h f xs = prod q l h g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hh
    rw [prod,prod,hh.1,ih hh.2]

private theorem splitprod (hq : 0<q) (nd : xs.Nodup) (e : f a = none) :
    (q-1)*prod q l h (set f a false) xs + prod q l h (set f a true) xs =
    q*prod q l h f xs := by
  induction xs with
  | nil =>
    simp only [prod,Nat.mul_one]; omega
  | cons x xs ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    rw [prod,prod,prod]
    by_cases xa : x=a
    · subst x
      have same (b : Bool) : prod q l h (set f a b) xs = prod q l h f xs := by
        apply unchanged
        intro y hy
        simp [set,show y≠a from fun eq => fresh (eq ▸ hy)]
      rw [same,same,e,show set f a false a=some false by simp [set],
        show set f a true a=some true by simp [set],factor,factor,factor,
        Nat.add_mul,Nat.mul_add]
      congr 1 <;> ac_rfl
    · rw [show set f a false x=f x by simp [set,xa],show set f a true x=f x by simp [set,xa],
        Nat.mul_left_comm (q-1),← Nat.mul_add,ih nd',Nat.mul_left_comm]

private theorem splitScore (hq : 0<q) (good : ∀ t ∈ ts, t.scope.Nodup) (e : f a = none) :
    (q-1)*score q (set f a false) ts + score q (set f a true) ts = q*score q f ts := by
  induction ts with
  | nil => simp [score]
  | cons t ts ih =>
    obtain ⟨n,g⟩ := List.forall_mem_cons.mp good
    have h := ih g
    have v := congrArg (fun z => t.scale * z)
      (splitprod (l:=t.low) (h:=t.high) hq n e)
    rw [Nat.mul_add,Nat.mul_left_comm t.scale (q-1),Nat.mul_left_comm t.scale q] at v
    unfold score at h ⊢
    simp only [List.map_cons,List.sum_cons,Nat.mul_add,value] at h ⊢
    omega

theorem choose (hq : 0<q) (good : ∀ t ∈ ts, t.scope.Nodup) (f : Partial α) (U : List α) :
    ∃ g : Partial α, score q g ts ≤ score q f ts ∧
      ∀ x, (x ∈ U ∨ f x ≠ none) → g x ≠ none := by
  induction U generalizing f with
  | nil => exact ⟨f,Nat.le_refl _,by simp⟩
  | cons a U ih =>
    by_cases e : f a = none
    · have step : ∃ b, score q (set f a b) ts ≤ score q f ts := by
        have eq := splitScore hq good e
        by_cases low : score q (set f a false) ts ≤ score q f ts
        · exact ⟨false,low⟩
        refine ⟨true,?_⟩
        have z := Nat.mul_le_mul_left (q-1) (Nat.le_of_not_ge low)
        have u : (q-1)*score q f ts + score q f ts = q*score q f ts := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel hq]
        omega
      obtain ⟨b,h⟩ := step
      obtain ⟨g,le,done⟩ := ih (set f a b)
      refine ⟨g,Nat.le_trans le h,?_⟩
      intro x hx
      apply done
      by_cases xa : x=a
      · exact .inr (by simp [set,xa])
      · simpa [set,xa] using hx
    · obtain ⟨g,le,done⟩ := ih f
      refine ⟨g,le,?_⟩
      intro x hx
      apply done
      by_cases xa : x=a
      · exact .inr (xa.symm ▸ e)
      · simpa [xa] using hx

omit [DecidableEq α] in
theorem initprod (q l h : Nat) (xs : List α) :
    prod q l h (fun _ => none) xs = ((q-1)*l+h)^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [prod,ih,List.length_cons,Nat.pow_succ',factor]

def test (f : Partial α) := fun x => f x == some true

omit [DecidableEq α] in
theorem endprod (q l h : Nat) (ok : ∀ x ∈ xs, f x ≠ none) :
    prod q l h f xs =
      q^xs.length * (l^(xs.length-(xs.filter (test f)).length) * h^(xs.filter (test f)).length) := by
  induction xs with
  | nil => simp [prod]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    rw [prod,ih ok.2,List.length_cons,Nat.pow_succ]
    have small : (xs.filter (test f)).length ≤ xs.length := List.filter_sublist.length_le
    cases e : f x with
    | none => exact False.elim (ok.1 e)
    | some b =>
      cases b
      · rw [List.filter_cons_of_neg (show ¬test f x=true by simp [test,e]),factor,
          show xs.length+1-(xs.filter (test f)).length=xs.length-(xs.filter (test f)).length+1 by omega,
          Nat.pow_succ l]
        ac_rfl
      · rw [List.filter_cons_of_pos (show test f x=true by simp [test,e]),factor,
          List.length_cons,Nat.add_sub_add_right,Nat.pow_succ h]
        ac_rfl

end E552.Reserve
