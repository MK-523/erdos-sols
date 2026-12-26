import Band
import Join

namespace S475
open List
namespace Guard

def Safe (m s z : Int) (U : Word) :=
  ∀ t ∈ U.scanl (· + ·) z, -m ≤ t ∧ t ≤ m+s

def Apart (s : Int) (P W : Word) :=
  ∀ x ∈ P.scanl (· + ·) 0, ∀ y ∈ W.scanl (· + ·) 0, x + y ≠ s

def Forces (U : Word) (b a : Int) :=
  ∀ v, Pick v U → v.sum = 0 → b ∈ v → a ∈ v

variable {P X W U v p q L R : Word} {a b s m z : Int}

theorem prefixHt (p q : Word) (z : Int) :
    z + p.sum ∈ (p ++ q).scanl (· + ·) z := by
  induction p generalizing z with
  | nil =>
    simp only [nil_append, sum_nil, Int.add_zero]
    cases q <;> simp
  | cons x xs ih =>
    rw [cons_append, scanl_cons, sum_cons, ← Int.add_assoc]
    exact mem_cons_of_mem _ (ih _)

theorem suffix (e : W.reverse = p ++ q) :
    q.sum ∈ W.scanl (· + ·) 0 := by
  have h := prefixHt q.reverse p.reverse 0
  rw [← reverse_append, ← e, reverse_reverse, Int.zero_add,
    permSum (reverse_perm q)] at h
  exact h

theorem reflect (h : Safe m s 0 W) (total : z + W.sum = s) :
    Safe m s z W.reverse := by
  intro t ht
  obtain ⟨p,q,e,rfl⟩ := scanPrefix ht
  have v := h _ (suffix e)
  have g := permSum (reverse_perm W)
  rw [e,sum_append] at g
  omega


theorem before (e : P ++ (a :: X) = p ++ v)
    (nd : (P ++ (a :: X)).Nodup) (ha : a ∈ v) :
    p.sum ∈ P.scanl (· + ·) 0 := by
  rw [e] at nd
  have no : a ∉ p := fun h => (nodup_append.mp nd).2.2 a h a ha rfl
  suffices ∃ t, P = p ++ t by
    obtain ⟨t,rfl⟩ := this
    simpa only [Int.zero_add] using prefixHt p t 0
  rcases append_eq_append_iff.mp e with ⟨t,h,g⟩|⟨t,h,g⟩
  · cases t with
    | nil => simp_all
    | cons i t =>
      have ha' : a = i := (cons.inj g).1
      exact False.elim (no (by simp [h,ha']))
  · exact ⟨t,h⟩

theorem simple (nd : U.Nodup) (total : U.sum = s)
    (perm : ((P ++ (a :: X)) ++ (b :: W.reverse)).Perm U)
    (left : Free (P ++ (a :: X))) (right : Free (b :: W))
    (link : Forces U b a) (avoid : Apart s P W) :
    (((P ++ (a :: X)) ++ (b :: W.reverse)).scanl (· + ·) 0).Nodup := by
  apply scanSimple
  intro v hv sum
  rcases splitInside hv with h|h|⟨p,q,x,y,rfl,_,hy,e,f⟩
  · exact left v (pickInside h (.refl _)) sum
  · exact right v (pickInside h ((reverse_perm W).cons b)) sum
  cases y with
  | nil => contradiction
  | cons c t =>
    obtain ⟨rfl,rev⟩ := cons.inj f
    have ba := link _ (pickInside hv perm) sum (by simp)
    have full := perm.nodup_iff.mpr nd
    obtain ⟨nl,_,dis⟩ := nodup_append.mp full
    have ax : a ∈ x := by
      rcases mem_append.mp ba with h|h
      · exact h
      exact False.elim (dis a (by simp) a (by rw [f]; exact mem_append.mpr (.inl h)) rfl)
    have hp := before e nl ax
    have hq := suffix rev
    have eq := (permSum perm).trans total
    rw [e,f,sum_append,sum_append,sum_append] at eq
    rw [sum_append] at sum
    exact False.elim (avoid _ hp _ hq (by omega))

theorem moveFree (p : L.Perm R) (f : Free R) : Free L := by
  rintro v ⟨r,h⟩
  exact f v ⟨r,h.trans p⟩

theorem guarded (hs : 0 ≤ s) (nd : U.Nodup) (total : U.sum = s)
    (labels : ∀ x ∈ U, -m-s ≤ x ∧ x ≤ m)
    (split : ((P ++ (a :: X)) ++ (b :: W)).Perm U)
    (left : Free (P ++ (a :: X))) (right : Free (b :: W))
    (link : Forces U b a) (avoid : Apart s P W)
    (start : Safe m s 0 P) (finish : Safe m s 0 W)
    (after : -m ≤ P.sum + a ∧ P.sum + a ≤ m+s)
    (cut : -m ≤ P.sum + a + X.sum ∧ P.sum + a + X.sum ≤ m+s) :
    ∃ w : Word, w.Perm U ∧ w.sum = s ∧
      (w.scanl (· + ·) 0).Nodup ∧ Safe m s 0 w := by
  obtain ⟨v,p,safe⟩ := band m s (P.sum+a) X hs
    (fun x hx => labels x (split.mem_iff.mp (by simp [hx]))) after cut
  have pl := (p.cons a).append_left P
  have perm := (pl.append ((reverse_perm W).cons b)).trans split
  have eq := (permSum perm).trans total
  refine ⟨_,perm,eq,simple nd total perm (moveFree pl left) right link avoid,?_⟩
  rw [sum_append,sum_append,sum_cons,sum_cons,permSum (reverse_perm W),
      permSum p] at eq
  apply boundedJoin
  · apply boundedJoin start
    intro x hx
    rw [scanl_cons, Int.zero_add, mem_cons] at hx
    have h : P.sum ∈ P.scanl (· + ·) 0 := by simpa using prefixHt P [] 0
    have endP := start _ h
    exact hx.elim (fun e => by omega) (safe x)
  · intro x hx
    rw [scanl_cons,Int.zero_add,sum_append,sum_cons,permSum p,
        ← Int.add_assoc,mem_cons] at hx
    exact hx.elim (fun e => e.symm ▸ cut) (reflect finish (by omega) x)

#print axioms guarded

end Guard
end S475
