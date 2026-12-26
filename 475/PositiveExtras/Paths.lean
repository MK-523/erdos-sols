import Std
/-!
Bounded integer paths. Permutation keeps each step exactly once.
List.scanl includes both the initial and the final vertex.
-/
namespace IntegerPaths
open List

abbrev Steps := List Int
def V (x : Int) (l : Steps) := l.scanl (· + ·) x
def neg (l : Steps) : Steps := l.map (fun z => -z)
def Pos (l : Steps) := ∀ z ∈ l, 0 < z

structure Walk (l : Steps) (x y lo hi : Int) : Prop where
  last : x + l.sum = y
  simple : (V x l).Nodup
  bound : ∀ z ∈ V x l, lo ≤ z ∧ z ≤ hi

def Has (l : Steps) (x y lo hi : Int) :=
  ∃ w : Steps, w.Perm l ∧ Walk w x y lo hi

def Solved (m s : Int) (l : Steps) :=
  ∃ w : Steps, w.Perm l ∧ w.sum = s ∧
    (w.scanl (· + ·) 0).Nodup ∧
    ∀ z ∈ w.scanl (· + ·) 0, -m ≤ z ∧ z ≤ m+s

variable {u v w l P N A B : Steps} {a b c x y z i j k m s t : Int}

@[simp] theorem V_nil : V x [] = [x] := rfl
@[simp] theorem V_cons : V x (a::l) = x :: V (x+a) l := by simp [V, scanl_cons]
@[simp] theorem neg_cons : neg (a::l) = -a :: neg l := rfl
@[simp] theorem neg_nil : neg [] = [] := rfl
@[simp] theorem neg_app : neg (u++v) = neg u ++ neg v := by simp [neg]
@[simp] theorem neg_neg : neg (neg l) = l := by induction l <;> simp_all
@[simp] theorem neg_sum : (neg l).sum = -l.sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [neg_cons, sum_cons, ih]; omega

theorem sum_perm (e : u.Perm v) : u.sum = v.sum := by
  induction e with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap => simp only [sum_cons]; omega
  | trans _ _ ih jk => exact ih.trans jk

theorem pos_perm (e : u.Perm v) (h : Pos v) : Pos u :=
  fun r hr => h r (e.mem_iff.mp hr)

theorem Pos.rest (h : Pos (a::l)) : Pos l :=
  fun n hn => h n (mem_cons_of_mem a hn)

theorem Pos.hd (h : Pos (a::l)) : 0 < a := h a (by simp)

theorem Pos.nn (h : Pos l) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h₁ := ih h.rest
    have h₂ := h.hd
    rw [sum_cons]
    omega

theorem Pos.empty (h : Pos l) (hz : l.sum = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l =>
    have h₁ := h.rest.nn
    have h₂ := h.hd
    rw [sum_cons] at hz
    omega

theorem V_app : V x (u++v) = V x u ++ (V (x+u.sum) v).tail := by
  induction u generalizing x with
  | nil => cases v <;> simp
  | cons a u ih =>
    simp only [cons_append, V_cons, ih, sum_cons, Int.add_assoc]

theorem V_snoc : V x (l++[a]) = V x l ++ [x + l.sum + a] := by
  rw [V_app]; simp

theorem V_start : x ∈ V x l := by cases l <;> simp

theorem Walk.widen (h : Walk l x y i j) (h1 : a ≤ i) (h2 : j ≤ b) :
    Walk l x y a b :=
  ⟨h.last, h.simple, fun r hr => by have := h.bound r hr; omega⟩

theorem Walk.pre (h : Walk l (x+a) y i j) (hx : x ∉ V (x+a) l)
    (hx' : i ≤ x ∧ x ≤ j) : Walk (a::l) x y i j := by
  refine ⟨by rw [sum_cons, ← Int.add_assoc]; exact h.last, ?_, ?_⟩
  · rw [V_cons]; exact nodup_cons.mpr ⟨hx,h.simple⟩
  · intro r hr
    rw [V_cons, mem_cons] at hr
    rcases hr with rfl|hr
    · exact hx'
    · exact h.bound _ hr

theorem Walk.post (h : Walk l x y i j) (hz : y+a ∉ V x l)
    (hz' : i ≤ y+a ∧ y+a ≤ j) : Walk (l++[a]) x (y+a) i j := by
  refine ⟨by simp [← Int.add_assoc, h.last], ?_, ?_⟩
  · rw [V_snoc,h.last,nodup_append]
    refine ⟨h.simple, by simp, ?_⟩
    intro r hr q hq
    simp at hq
    exact fun e => hz (by rwa [← hq, ← e])
  · intro r hr
    rw [V_snoc,h.last,mem_append,mem_singleton] at hr
    rcases hr with hr|rfl
    · exact h.bound _ hr
    · exact hz'

theorem Has.perm (h : Has u x y i j) (e : u.Perm v) : Has v x y i j := by
  obtain ⟨l,hp,hw⟩ := h
  exact ⟨l,hp.trans e,hw⟩

theorem Has.widen (h : Has u x y i j) (ha : a ≤ i) (hb : j ≤ b) : Has u x y a b := by
  obtain ⟨l,hp,hw⟩ := h
  exact ⟨l,hp,hw.widen ha hb⟩

theorem Has.solved (h : Has l 0 s (-m) (m+s)) : Solved m s l := by
  obtain ⟨w,e,r⟩ := h
  exact ⟨w,e,by simpa using r.last,r.simple,r.bound⟩

theorem V_neg : V (-x) (neg l) = neg (V x l) := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    rw [neg_cons, V_cons, V_cons, neg_cons, show -x + -a = -(x+a) by omega, ih]

theorem nd_neg (h : l.Nodup) : (neg l).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [nodup_cons] at h
    rw [neg_cons,nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro hn
    obtain ⟨y,hy,he⟩ := mem_map.mp hn
    change -y = -x at he
    exact h.1 (by rwa [show x=y by omega])

theorem Walk.flip (h : Walk l x y i j) : Walk (neg l) (-x) (-y) (-j) (-i) := by
  have h0 := h.last
  refine ⟨by rw [neg_sum]; omega, ?_, ?_⟩
  · rw [V_neg]; exact nd_neg h.simple
  · rw [V_neg]
    intro z hz
    obtain ⟨v,hv,he⟩ := mem_map.mp hz
    change -v=z at he
    have := h.bound v hv
    omega

theorem Has.flip (h : Has u x y i j) : Has (neg u) (-x) (-y) (-j) (-i) := by
  obtain ⟨l,hp,hw⟩ := h
  exact ⟨neg l,hp.map _,hw.flip⟩

theorem start_fresh (h : (V x l).Nodup) : x ∉ (V x l).tail := by
  cases l with
  | nil => simp
  | cons a t => rw [V_cons] at h ⊢; exact (nodup_cons.mp h).1

theorem Has.join (hu : Has u x y i y) (hv : Has v y z y j) :
    Has (u++v) x z i j := by
  obtain ⟨r,pr,hr⟩ := hu
  obtain ⟨t,pt,ht⟩ := hv
  have e := hr.last
  have e' := ht.last
  have b₁ := hr.bound x V_start
  have b₂ := ht.bound y V_start
  refine ⟨r++t, pr.append pt, by rw [sum_append]; omega, ?_, ?_⟩
  · rw [V_app, e, nodup_append]
    refine ⟨hr.simple,ht.simple.sublist (tail_sublist _),?_⟩
    intro c hc d hd eq
    have := hr.bound c hc
    have hh := ht.bound d (mem_of_mem_tail hd)
    apply start_fresh ht.simple
    have hdy : d = y := by omega
    rwa [hdy] at hd
  · rw [V_app,e]
    intro k hk
    rcases mem_append.mp hk with h|h
    · have := hr.bound k h; omega
    · have := ht.bound k (mem_of_mem_tail h); omega

theorem Has.bridge (hu : Has u x a i b) (hv : Has v (a+c) z k j)
    (gap : b < k) : Has (u ++ c :: v) x z i j := by
  obtain ⟨r,pr,hr⟩ := hu
  obtain ⟨t,pt,ht⟩ := hv
  have e := hr.last
  have e' := ht.last
  have b₁ := hr.bound x V_start
  have b₂ := ht.bound _ V_start
  refine ⟨r++c::t,pr.append (pt.cons _),by rw [sum_append,sum_cons]; omega,?_,?_⟩
  · rw [V_app,e,V_cons,tail_cons,nodup_append]
    refine ⟨hr.simple,ht.simple,?_⟩
    intro c hc d hd
    have := hr.bound c hc
    have hh := ht.bound d hd
    omega
  · rw [V_app,e,V_cons,tail_cons]
    intro k hk
    rcases mem_append.mp hk with h|h
    · have := hr.bound k h; omega
    · have := ht.bound k h; omega

/-- Move one available positive jump, avoiding a meeting before the summit. -/
theorem next_up (p : Pos l) (d : l.Nodup) (lt : x<y)
    (top : x+l.sum=t) (le : y≤t) :
    ∃ a r, (a::r).Perm l ∧ (x+a = y → y=t) := by
  cases l with
  | nil => simp at top; omega
  | cons a l =>
    cases l with
    | nil => simp at top; exact ⟨a,[],Perm.refl _,by omega⟩
    | cons b l =>
      have h : a ≠ b := by
        intro he
        exact (nodup_cons.mp d).1 (by simp [he])
      by_cases hx : x+a=y
      · exact ⟨b,a::l,Perm.swap _ _ _,by omega⟩
      · exact ⟨a,b::l,Perm.refl _,by omega⟩

theorem peakAux (n : Nat) (cnt : P.length+N.length ≤ n)
    (pp : Pos P) (np : Pos N) (pd : P.Nodup) (nd : N.Nodup)
    (px : x+P.sum=t) (ny : y+N.sum=t) (sep : x=y → y=t) :
    Has (P++neg N) x y (min x y) t := by
  induction n generalizing P N x y with
  | zero =>
    have lp : P.length=0 := by omega
    have ln : N.length=0 := by omega
    obtain rfl := length_eq_zero_iff.mp lp
    obtain rfl := length_eq_zero_iff.mp ln
    simp at px ny
    subst x; subst y
    exact ⟨[],by simp,by simp,by simp,by simp⟩
  | succ n ih =>
    have hp := pp.nn
    have hn := np.nn
    by_cases he : x=y
    · have h := sep he
      obtain rfl := pp.empty (by omega)
      obtain rfl := np.empty (by omega)
      subst x; subst y
      exact ⟨[],by simp,by simp,by simp,by simp⟩
    by_cases lt : x<y
    · obtain ⟨a,r,ep,ok⟩ := next_up pp pd lt px (by omega)
      have pa := pos_perm ep pp
      have ha := pa.hd
      have nr := (nodup_cons.mp (ep.symm.nodup pd)).2
      have ll := ep.length_eq
      have hsum := sum_perm ep
      rw [length_cons] at ll
      rw [sum_cons] at hsum
      obtain ⟨w,pw,hw⟩ := ih (P:=r) (N:=N) (x:=x+a) (y:=y)
        (by omega) pa.rest np nr nd (by omega) ny ok
      refine ⟨a::w, (pw.cons a).trans (ep.append_right (neg N)), ?_⟩
      apply (hw.widen (a:=min x y) (b:=t) (by omega) (by omega)).pre
      · intro hx
        have := hw.bound x hx
        omega
      · omega
    · obtain ⟨a,r,ep,ok⟩ := next_up np nd (x:=y) (y:=x) (by omega) ny (by omega)
      have pa := pos_perm ep np
      have ha := pa.hd
      have nr := (nodup_cons.mp (ep.symm.nodup nd)).2
      have ll := ep.length_eq
      have hsum := sum_perm ep
      rw [length_cons] at ll
      rw [sum_cons] at hsum
      obtain ⟨w,pw,hw⟩ := ih (P:=P) (N:=r) (x:=x) (y:=y+a)
        (by omega) pp pa.rest pd nr px (by omega) (by intro e; rw [←e]; exact ok e.symm)
      refine ⟨w++[-a],?_,?_⟩
      · have e : (neg (a::r)).Perm (neg N) := ep.map _
        have f : (neg r ++ [-a]).Perm (neg N) := perm_append_comm.trans e
        exact (pw.append_right _).trans (by rw [append_assoc]; exact f.append_left _)
      · have hh := hw.widen (a:=min x y) (b:=t) (by omega) (by omega)
        have ex := hh.post (a:= -a) (by
          intro hx
          have := hw.bound _ hx
          omega) (by omega)
        rwa [show y+a + -a = y by omega] at ex

theorem peak (pp : Pos P) (np : Pos N) (pd : P.Nodup) (nd : N.Nodup)
    (px : x+P.sum=t) (ny : y+N.sum=t) (sep : x≠y) :
    Has (P++neg N) x y (min x y) t :=
  peakAux _ (Nat.le_refl _) pp np pd nd px ny (by intro e; contradiction)

theorem valley (pp : Pos P) (np : Pos N) (pd : P.Nodup) (nd : N.Nodup)
    (px : x-N.sum=t) (ny : y-P.sum=t) (sep : x≠y) :
    Has (P++neg N) x y t (max x y) := by
  have h := (peak (x:= -x) (y:= -y) (t:= -t) np pp nd pd
      (by omega) (by omega) (by omega)).flip
  rw [neg_app,neg_neg,Int.neg_neg,Int.neg_neg,Int.neg_neg,
    show -min (-x) (-y) = max x y by omega] at h
  exact h.perm perm_append_comm

/-- This proof also works when there are no negative steps. -/
theorem small_total (hm : 0 ≤ m) (hs : 0<s)
    (pp : Pos P) (np : Pos N) (pd : P.Nodup) (nd : N.Nodup)
    (total : P.sum=N.sum+s) (small : N.sum ≤ m) :
    Solved m s (P++neg N) := by
  exact ((peak (x:=0) (y:=s) (t:=P.sum) pp np pd nd (by omega)
    (by omega) (by omega)).widen (a:= -m) (b:=m+s) (by omega) (by omega)).solved

theorem inc (h : Pos l) : Walk l x (x+l.sum) x (x+l.sum) := by
  induction l generalizing x with
  | nil => simp; exact ⟨by simp,by simp,by simp⟩
  | cons a l ih =>
    have h₁ := h.hd
    have h₂ := h.rest.nn
    rw [sum_cons,← Int.add_assoc]
    have z := ih (x:=x+a) h.rest
    apply (z.widen (a:=x) (b:=x+a+l.sum) (by omega) (by omega)).pre
    · intro hx
      have := z.bound _ hx
      omega
    · omega

/-- A distinct positive list with at least three elements has a safe first jump. -/
theorem safe_three {f g : Int} (d : (a::b::c::l).Nodup) :
    ∃ p r, (p::r).Perm (a::b::c::l) ∧ x+p≠f ∧ x+p≠g := by
  simp only [nodup_cons,mem_cons] at d
  by_cases e : x+a≠f ∧ x+a≠g
  · exact ⟨a,b::c::l,Perm.refl _,e⟩
  by_cases q : x+b≠f ∧ x+b≠g
  · exact ⟨b,a::c::l,Perm.swap _ _ _,q⟩
  refine ⟨c,a::b::l,?_,by omega⟩
  exact (Perm.swap _ _ _).trans ((Perm.swap _ _ _).cons _)

def Free (l : Steps) (x f g : Int) := f ∉ V x l ∧ g ∉ V x l

theorem Free.cons {f g : Int} (h : Free l (x+a) f g) (e : x≠f) (q : x≠g) :
    Free (a::l) x f g := by
  simp only [Free,V_cons,mem_cons] at h ⊢
  exact ⟨fun hr => hr.elim (fun eq => e eq.symm) h.1,
         fun hr => hr.elim (fun eq => q eq.symm) h.2⟩

def Obstruction (l : Steps) (x f g : Int) :=
  ∃ a b, [a,b].Perm l ∧ x+a=f ∧ x+b=g

/-- Two forbidden vertices. No external theorems about permutations of jumps
are needed. When the recursive call gets stuck on its last pair, rotate the
three lengths and use that they are distinct. -/
theorem avoidAux {f g : Int} (n : Nat) (cnt : l.length ≤ n)
    (h : Pos l) (d : l.Nodup) (lt : f<g) (e : x≠f) (q : x≠g)
    (stop : g<x+l.sum) :
    (∃ w, w.Perm l ∧ Free w x f g) ∨ Obstruction l x f g := by
  induction n generalizing x l with
  | zero =>
    obtain rfl := length_eq_zero_iff.mp (show l.length=0 by omega)
    exact Or.inl ⟨[],Perm.refl _,by simp [Free]; omega⟩
  | succ n ih =>
    cases l with
    | nil => exact Or.inl ⟨[],Perm.refl _,by simp [Free]; omega⟩
    | cons a l =>
      cases l with
      | nil =>
        left
        refine ⟨[a],Perm.refl _,?_⟩
        simp at stop
        simp [Free]
        omega
      | cons b l =>
        cases l with
        | nil =>
          have hab : a≠b := by simpa using (nodup_cons.mp d).1
          simp only [sum_cons,sum_nil] at stop
          by_cases hg : x+a≠f ∧ x+a≠g
          · left
            refine ⟨[a,b],Perm.refl _,?_⟩
            simp [Free]; omega
          by_cases hh : x+b≠f ∧ x+b≠g
          · left
            refine ⟨[b,a],Perm.swap _ _ _,?_⟩
            simp [Free]; omega
          right
          by_cases ha : x+a=f
          · exact ⟨a,b,Perm.refl _,ha,by omega⟩
          · exact ⟨b,a,Perm.swap _ _ _,by omega,by omega⟩
        | cons c l =>
          obtain ⟨p,r,ep,hf,hg⟩ := safe_three (x:=x) (f:=f) (g:=g) d
          have hr := (pos_perm ep h).rest
          have hp := (pos_perm ep h).hd
          have dr := ep.symm.nodup d
          have nr := ep.length_eq
          rw [length_cons] at nr
          have sr := sum_perm ep
          rw [sum_cons] at sr
          left
          rcases ih (x:=x+p) (l:=r) (by omega) hr (nodup_cons.mp dr).2 hf hg
              (by omega) with ⟨w,ew,hw⟩|⟨u,v,eu,hu,hv⟩
          · exact ⟨p::w,(ew.cons _).trans ep,hw.cons e q⟩
          · have E := (eu.cons p).trans ep
            have D := E.symm.nodup d
            simp at D
            have eq := sum_perm E
            simp only [sum_cons,sum_nil] at eq
            refine ⟨[u,v,p],?_,?_⟩
            · exact (show [u,v,p].Perm [p,u,v] from
                perm_middle (l₁:=[u,v]) (l₂:=[]) (a:=p)).trans E
            · simp [Free]; omega

theorem avoid {f g : Int} (h : Pos l) (d : l.Nodup) (lt : f<g) (start : x<f)
    (stop : g<x+l.sum) :
    (∃ w, w.Perm l ∧ Free w x f g) ∨ Obstruction l x f g :=
  avoidAux _ (Nat.le_refl _) h d lt (by omega) (by omega) stop

/-- Either reach the open corridor, or cross both boundaries in one jump. -/
theorem split_at {f g : Int} (h : Free l x f g) (start : x<f)
    (stop : g<x+l.sum) (fg : f<g) :
    (∃ u v, l=u++v ∧ f<x+u.sum ∧ x+u.sum<g) ∨
    (∃ u c v, l=u++c::v ∧ x+u.sum<f ∧ g<x+u.sum+c) := by
  induction l generalizing x with
  | nil => simp at stop; omega
  | cons a l ih =>
    have hh : Free l (x+a) f g :=
      ⟨fun e => h.1 (by rw [V_cons]; exact mem_cons_of_mem _ e),
       fun e => h.2 (by rw [V_cons]; exact mem_cons_of_mem _ e)⟩
    have e1 : x+a ≠ f := by intro e; apply hh.1; rw [←e]; exact V_start
    have e2 : x+a ≠ g := by intro e; apply hh.2; rw [←e]; exact V_start
    rw [sum_cons] at stop
    by_cases left : x+a<f
    · rcases ih hh left (by omega) with ⟨u,v,e,hu,hv⟩|⟨u,c,v,e,hu,hv⟩
      · exact Or.inl ⟨a::u,v,by simp [e],by rw [sum_cons]; omega,by rw [sum_cons]; omega⟩
      · exact Or.inr ⟨a::u,c,v,by simp [e],by rw [sum_cons]; omega,by rw [sum_cons]; omega⟩
    by_cases mid : x+a<g
    · exact Or.inl ⟨[a],l,rfl,by simp; omega,by simp; omega⟩
    · exact Or.inr ⟨[],a,l,rfl,by simp; omega,by simp; omega⟩

theorem pos_left (h : Pos (u++v)) : Pos u :=
  fun a ha => h a (mem_append.mpr (Or.inl ha))
theorem pos_right (h : Pos (u++v)) : Pos v :=
  fun a ha => h a (mem_append.mpr (Or.inr ha))

theorem shuffle (u v a b : Steps) :
    ((u++a)++(v++b)).Perm ((u++v)++(a++b)) := by
  simp only [append_assoc]
  exact (perm_append_comm_assoc a v b).append_left _

theorem crossed (hs : 0<s) (ha : 0<A.sum) (hb : 0<B.sum)
    (ap : Pos A) (bp : Pos B) (ad : A.Nodup) (bd : B.Nodup)
    (pp : Pos P) (pd : P.Nodup) (total : P.sum=A.sum+B.sum+s)
    (free : Free P 0 A.sum (A.sum+s)) :
    Has (P++neg (A++B)) 0 s (-A.sum) (s+B.sum) := by
  rcases split_at free ha (by omega) (by omega) with
    ⟨u,v,rfl,h1,h2⟩|⟨u,c,v,rfl,h1,h2⟩
  · rw [sum_append] at total
    have hu := (nodup_append.mp pd).1
    have hv := (nodup_append.mp pd).2.1
    let t := u.sum-A.sum
    have ht : 0<t ∧ t<s := by dsimp [t]; omega
    have L := valley (x:=0) (y:=t) (t:= -A.sum) (pos_left pp) ap hu ad
      (by omega) (by dsimp [t]; omega) (by omega)
    have R := peak (x:=t) (y:=s) (t:=s+B.sum) (pos_right pp) bp hv bd
      (by dsimp [t]; omega) (by omega) (by omega)
    rw [show max 0 t=t by omega] at L
    rw [show min t s=t by omega] at R
    rw [neg_app]
    exact (L.join R).perm (shuffle _ _ _ _)
  · rw [sum_append,sum_cons] at total
    have hu := (nodup_append.mp pd).1
    have hv := (nodup_cons.mp (nodup_append.mp pd).2.1).2
    let t := u.sum-A.sum
    have ht : t<0 ∧ s<t+c := by dsimp [t]; omega
    have L := valley (x:=0) (y:=t) (t:= -A.sum) (pos_left pp) ap hu ad
      (by omega) (by dsimp [t]; omega) (by omega)
    have R := peak (x:=t+c) (y:=s) (t:=s+B.sum) (pos_right pp).rest bp hv bd
      (by dsimp [t]; omega) (by omega) (by omega)
    rw [show max 0 t=0 by omega] at L
    rw [show min (t+c) s=s by omega] at R
    rw [neg_app]
    exact (L.bridge R hs).perm (shuffle u (c::v) (neg A) (neg B))

theorem many (d : (A++B).Nodup) (eq : A.sum=B.sum) (pos : 0<A.sum) :
    3 ≤ (A++B).length := by
  rw [length_append]
  cases A with
  | nil => simp at pos
  | cons a l =>
    cases B with
    | nil => rw [sum_nil] at eq; omega
    | cons b r =>
      cases l with
      | cons => simp; omega
      | nil =>
        cases r with
        | cons => simp; omega
        | nil =>
          simp at eq
          simp [eq] at d

/-- In the obstructing case switch signs for the long middle segment. -/
theorem exceptional (hs : 0<s) (ha : s<a) (hm : a+s≤m)
    (np : Pos N) (nd : N.Nodup) (mass : N.sum=2*a) (card : 3≤N.length) :
    Has ([a,a+s]++neg N) 0 s (-m) (m+s) := by
  rcases avoid (x:= -(a+s)) (f:= -s) (g:=0) np nd (by omega) (by omega)
      (by omega) with ⟨w,pw,fw⟩|⟨u,v,e,_,_⟩
  · have sw := (sum_perm pw).trans mass
    have hi := inc (x:= -(a+s)) (pos_perm pw np)
    have H : Walk (neg w) (a+s) (s-a) (s-a) (a+s) := by
      have z := hi.flip
      rw [Int.neg_neg,show -(-(a+s)+w.sum) = s-a by omega] at z
      exact z
    have free : Free (neg w) (a+s) 0 s := by
      have he : V (a+s) (neg w) = neg (V (-(a+s)) w) := by
        simpa using (V_neg (x:= -(a+s)) (l:=w))
      unfold Free
      rw [he]
      constructor
      · intro hz
        obtain ⟨v,hv,h0⟩ := mem_map.mp hz
        change -v=0 at h0
        apply fw.2
        have : v=0 := by omega
        rwa [this] at hv
      · intro hz
        obtain ⟨v,hv,h0⟩ := mem_map.mp hz
        change -v=s at h0
        apply fw.1
        have : v= -s := by omega
        rwa [this] at hv
    have H' : Walk ((a+s)::neg w) 0 (s-a) (-m) (m+s) := by
      have h0 := H.widen (a:= -m) (b:=m+s) (by omega) (by omega)
      have h1 : Walk (neg w) (0+(a+s)) (s-a) (-m) (m+s) := by simpa using h0
      exact h1.pre (by simpa using free.1) (by omega)
    have H'' := H'.post (a:=a) (by
      rw [show s-a+a=s by omega,V_cons,mem_cons]
      simp only [Int.zero_add]
      exact fun he => he.elim (by omega) free.2) (by omega)
    rw [show s-a+a=s by omega] at H''
    refine ⟨_,?_,H''⟩
    have pe : (neg w).Perm (neg N) := pw.map _
    have p1 : (((a+s)::neg w)++[a]).Perm (a::(a+s)::neg w) :=
      perm_middle (l₁:=(a+s)::neg w) (l₂:=[]) (a:=a) |>.trans (by simp)
    exact p1.trans ((pe.cons _).cons _)
  · have := e.length_eq
    simp at this
    omega

/-- Main theorem: no restriction on cardinalities or numerical size.
A, B are a partition of the negative magnitudes. -/
theorem two_groups (hm : 0<m) (hs : 0<s) (pp : Pos P) (np : Pos (A++B))
    (pd : P.Nodup) (nd : (A++B).Nodup)
    (upper : ∀ z ∈ P, z ≤ m)
    (total : P.sum = (A++B).sum+s)
    (ha : A.sum ≤ m) (hb : B.sum ≤ m) :
    Solved m s (P++neg (A++B)) := by
  by_cases h : (A++B).sum≤m
  · exact small_total (by omega) hs pp np pd nd total h
  rw [sum_append] at total h
  have a0 : 0<A.sum := by omega
  have b0 : 0<B.sum := by omega
  rcases avoid (x:=0) (f:=A.sum) (g:=A.sum+s) pp pd (by omega) a0
      (by omega) with ⟨w,e,hw⟩|⟨u,v,e,hu,hv⟩
  · have sw := sum_perm e
    have path := crossed hs a0 b0 (pos_left np) (pos_right np)
      (nodup_append.mp nd).1 (nodup_append.mp nd).2.1
      (pos_perm e pp) (e.symm.nodup pd) (by omega) hw
    exact ((path.perm (e.append_right _)).widen
      (a:= -m) (b:=m+s) (by omega) (by omega)).solved
  · rw [Int.zero_add] at hu hv
    subst u; subst v
    have ep := sum_perm e
    simp only [sum_cons,sum_nil] at ep
    have eq : A.sum=B.sum := by omega
    have bound := upper _ (e.mem_iff.mp (show A.sum+s ∈ [A.sum,A.sum+s] by simp))
    have he := exceptional (a:=A.sum) hs (by omega) bound np nd
      (by rw [sum_append]; omega) (many nd eq a0)
    exact (he.perm (e.append_right _)).solved

/-- This version accepts any starting list, in any order. -/
theorem partitioned_input (hm : 0<m) (hs : 0<s)
    (hd : l.Nodup) (sum : l.sum=s)
    (pos : Pos P) (mag : Pos (A++B))
    (upper : ∀ z ∈ l, z ≤ m)
    (rep : l.Perm (P++neg (A++B))) (ha : A.sum ≤ m) (hb : B.sum ≤ m) :
    Solved m s l := by
  have nd := nodup_append.mp (rep.nodup hd)
  have ns : (A++B).Nodup := by simpa using nd_neg nd.2.1
  have eq := sum_perm rep
  rw [sum_append,neg_sum] at eq
  have ub : ∀ z ∈ P, z≤m :=
    fun z hz => upper z (rep.mem_iff.mpr (mem_append.mpr (Or.inl hz)))
  obtain ⟨w,e,h⟩ := two_groups hm hs pos mag nd.1 ns ub (by omega) ha hb
  exact ⟨w,e.trans rep.symm,h⟩

#print axioms partitioned_input
#print axioms two_groups
#print axioms avoid


end IntegerPaths
