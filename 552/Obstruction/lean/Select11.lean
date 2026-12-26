import Exp11
import Bias11
namespace E552.Reserve
variable {α : Type} {X : List α} {f : Partial α} {q s m r k : Nat}

def hi (q k : Nat) (X : List α) : Term α :=
  ⟨X,q^(k-X.length)*2^k,1,2⟩

def lo (q k r s : Nat) (X : List α) : Term α :=
  ⟨X,q^(k-X.length)*2^(k-X.length)*2^(2*r+2*s),2,1⟩

def cost (q k r : Nat) := q^k * 2^(k+2*r)

theorem startH (hq : 0<q) (even : q=2*m) (kr : k≤q*r) (cap : X.length≤k) :
    value q (fun _ => none) (hi q k X) ≤ cost q k r := by
  simp only [value,hi,initprod,Nat.mul_one,show q-1+2=q+1 by omega]
  have t := Nat.mul_le_mul_left (q^(k-X.length)*2^k) (upper_tail hq even (Nat.le_trans cap kr))
  refine Nat.le_trans t (Nat.le_of_eq ?_)
  unfold cost
  rw [Nat.pow_add 2 k]
  conv => rhs; lhs; rw [← Nat.sub_add_cancel cap,Nat.pow_add]
  ac_rfl

theorem startL (hq : 0<q) (size : 4*q*s≤X.length) (cap : X.length≤k) :
    value q (fun _ => none) (lo q k r s X) ≤ cost q k r := by
  simp only [value,lo,initprod,show (q-1)*2+1=2*q-1 by omega]
  rw [Nat.pow_add 2 (2*r)]
  have t := Nat.mul_le_mul_left (q^(k-X.length)*2^(k-X.length)*2^(2*r)) (lower_tail hq size)
  rw [Nat.mul_pow] at t
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans t (Nat.le_of_eq ?_))
  · ac_rfl
  · unfold cost
    rw [Nat.pow_add 2 k]
    have e : ∀ a : Nat, a^(k-X.length)*a^X.length=a^k := fun a => by
      rw [← Nat.pow_add,Nat.sub_add_cancel cap]
    conv => rhs; rw [← e q,← e 2]
    ac_rfl

theorem endH (ok : ∀ x ∈ X, f x ≠ none) (cap : X.length≤k)
    (large : 2*r+s ≤ (X.filter (test f)).length) :
    2^s*cost q k r ≤ value q f (hi q k X) := by
  simp only [value,hi,endprod _ _ _ ok,Nat.one_pow,Nat.one_mul]
  have t := Nat.mul_le_mul_left (q^(k-X.length)*2^k) (Nat.mul_le_mul_left (q^X.length)
    (Nat.pow_le_pow_right (by decide : 0<2) large))
  refine Nat.le_trans (Nat.le_of_eq ?_) t
  unfold cost
  rw [Nat.pow_add 2 k,Nat.pow_add 2 (2*r)]
  have e : q^k=q^(k-X.length)*q^X.length := by rw [← Nat.pow_add,Nat.sub_add_cancel cap]
  rw [e]; ac_rfl

theorem endL (ok : ∀ x ∈ X, f x ≠ none) (cap : X.length≤k)
    (small : (X.filter (test f)).length ≤ s) :
    2^s*cost q k r ≤ value q f (lo q k r s X) := by
  simp only [value,lo,endprod _ _ _ ok,Nat.one_pow,Nat.mul_one]
  have fit : (X.filter (test f)).length ≤ X.length := List.filter_sublist.length_le
  have t := Nat.mul_le_mul_left (q^k)
    (Nat.pow_le_pow_right (by decide : 0<2)
      (show s+(k+2*r)≤k-X.length+(2*r+2*s)+(X.length-(X.filter (test f)).length) by omega))
  rw [Nat.pow_add 2 s,Nat.pow_add 2 (k-X.length+(2*r+2*s)),Nat.pow_add 2 (k-X.length)] at t
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans t (Nat.le_of_eq ?_))
  · unfold cost; ac_rfl
  · have e : q^k=q^(k-X.length)*q^X.length := by rw [← Nat.pow_add,Nat.sub_add_cancel cap]
    rw [e]; ac_rfl

private theorem total_init {ts : List (Term α)}
    (bound : ∀ t ∈ ts, value q (fun _ => none) t ≤ cost q k r) :
    score q (fun _ => none) ts ≤ ts.length * cost q k r := by
  unfold score
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.forall_mem_cons] at bound
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih bound.2) bound.1

private theorem part {ts : List (Term α)} {t : Term α}
    (ht : t ∈ ts) : value q f t ≤ score q f ts := by
  unfold score
  induction ts with
  | nil => simp at ht
  | cons a ts ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp ht with h|h
    · subst a; omega
    · have := ih h; omega

/-- Select a sparse transversal of large tests, with small load on all rows.
The argument is deterministic and uses scaled integer weights. -/
theorem select [DecidableEq α] (A B : List (List α)) (hq : 0<q)
    (even : q=2*m) (kr : k≤q*r) (number : A.length+B.length < 2^s)
    (ha : ∀ X ∈ A, X.Nodup ∧ X.length ≤ k)
    (hb : ∀ X ∈ B, X.Nodup ∧ X.length ≤ k ∧ 4*q*s ≤ X.length) :
    ∃ p : α → Bool, (∀ X ∈ A, (X.filter p).length < 2*r+s) ∧
      ∀ X ∈ B, s < (X.filter p).length := by
  let ts := A.map (hi q k) ++ B.map (lo q k r s)
  have specs : ∀ t ∈ ts, t.scope.Nodup ∧ value q (fun _ => none) t ≤ cost q k r := by
    intro u hu
    rcases List.mem_append.mp hu with h|h
    · obtain ⟨Z,hz,rfl⟩ := List.mem_map.mp h
      exact ⟨(ha Z hz).1,startH hq even kr (ha Z hz).2⟩
    · obtain ⟨Z,hz,rfl⟩ := List.mem_map.mp h
      exact ⟨(hb Z hz).1,startL hq (hb Z hz).2.2 (hb Z hz).2.1⟩
  have ct : ts.length<2^s := by simpa [ts] using number
  have cp : 0<cost q k r := Nat.mul_pos (Nat.pow_pos hq) (Nat.pow_pos (by decide))
  have small := Nat.lt_of_le_of_lt (total_init (fun t ht => (specs t ht).2))
    (Nat.mul_lt_mul_of_pos_right ct cp)
  obtain ⟨g,hg,done⟩ := choose hq (ts:=ts) (fun t ht => (specs t ht).1)
    (fun _ => none) (ts.flatMap Term.scope)
  have ready : ∀ t ∈ ts, (∀ x ∈ t.scope, g x ≠ none) ∧ value q g t < 2^s*cost q k r := by
    intro t ht
    exact ⟨fun x hx => done x (.inl (List.mem_flatMap.mpr ⟨t,ht,hx⟩)),
      Nat.lt_of_le_of_lt (Nat.le_trans (part ht) hg) small⟩
  refine ⟨test g,?_,?_⟩
  · intro X hx
    have w := ready (hi q k X) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨X,hx,rfl⟩)))
    exact Nat.lt_of_not_ge fun e => Nat.not_le_of_gt w.2 (endH w.1 (ha X hx).2 e)
  · intro X hx
    have w := ready (lo q k r s X) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨X,hx,rfl⟩)))
    exact Nat.lt_of_not_ge fun e => Nat.not_le_of_gt w.2 (endL w.1 (hb X hx).2.1 e)

#print axioms select
end E552.Reserve
