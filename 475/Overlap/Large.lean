import Common
import Guard

namespace S475
namespace Common
open List Marks Guard

variable {m s a u : Int} {P W U V : Word}

def Hit (s : Int) (P : Word) (t : Int) : Prop :=
  ∃ x ∈ P.scanl (· + ·) 0, x+t = s

theorem rise (positive : ∀ x ∈ P, u < x) (hu : 0 ≤ u)
    {z t : Int} (ht : t ∈ P.scanl (· + ·) z) :
    (t = z ∨ z+u < t) ∧ t ≤ z+P.sum := by
  induction P generalizing z with
  | nil => simp at ht; simp [ht]
  | cons x P ih =>
    have px := positive x mem_cons_self
    have pos (y : Int) (hy : y ∈ P) := positive y (mem_cons_of_mem _ hy)
    have np := sumNN (W:=P) (fun y hy => by have := pos y hy; omega)
    rw [sum_cons]
    rw [scanl_cons,mem_cons] at ht
    rcases ht with e|e
    · omega
    have := ih pos e
    omega

theorem spaced (positive : ∀ x ∈ P, u < x) (hu : 0 ≤ u)
    {z x y : Int} (hx : x ∈ P.scanl (· + ·) z) (hy : y ∈ P.scanl (· + ·) z)
    (b : x ≤ y+u ∧ y ≤ x+u) : x = y := by
  induction P generalizing z with
  | nil => simp at hx hy; omega
  | cons a P ih =>
    have pa := positive a mem_cons_self
    have pos (y : Int) (hy : y ∈ P) := positive y (mem_cons_of_mem _ hy)
    rw [scanl_cons,mem_cons] at hx
    rcases hx with hx|hx
    · have := rise positive hu hy
      omega
    rw [scanl_cons,mem_cons] at hy
    rcases hy with hy|hy
    · have := rise pos hu hx
      omega
    exact ih pos hx hy

theorem hitSetup (hs : 0 ≤ s) (hu : 0 ≤ u) (hum : u ≤ m)
    (positive : ∀ x ∈ P, u < x) (no : ¬ Hit s P 0) :
    Setup m s u (Hit s P) := by
  refine ⟨hs,hu,hum,?_,?_,no⟩
  · rintro x y ⟨a,ha,e⟩ ⟨b,hb,f⟩ l r
    have := spaced positive hu ha hb (by omega)
    omega
  rintro x ⟨a,ha,e⟩
  have := rise positive hu ha
  omega

theorem hitExc (h : Setup m s u (Hit s P)) (labels : ∀ x ∈ W, x ≤ u)
    (nd : W.Nodup) (pos : 0 < W.sum)
    (no : s < W.sum ∨ ∀ x, Hit s P x → x ≤ -u ∨ 0 ≤ x) :
    Exc (Hit s P) W := by
  intro two
  match W with
  | [] | [_] | _::_::_::_ => simp at two
  | [x,y] =>
    have xy : x ≠ y := fun e => (nodup_cons.mp nd).1 (by simp [e])
    by_cases hx : Hit s P x
    · by_cases hy : Hit s P y
      · have bx := labels x (by simp)
        have by' := labels y (by simp)
        have sx := h.ceiling x hx
        have sy := h.ceiling y hy
        simp only [sum_cons,sum_nil,Int.add_zero] at pos no
        exfalso
        apply xy
        rcases no with n|n
        · exact h.gap x y hx hy (by omega) (by omega)
        have := n x hx
        have := n y hy
        exact h.gap x y hx hy (by omega) (by omega)
      exact ⟨y,by simp,hy⟩
    exact ⟨x,by simp,hx⟩

theorem omitLabel (ha : a ∈ U) (split : (P ++ W).Perm (U.erase a)) :
    (P ++ a :: W.reverse).Perm U :=
  perm_middle.trans (((((reverse_perm W).append_left P).trans split).cons a).trans
    (perm_cons_erase ha).symm)

theorem joinSimple (ha : a ∈ U) (split : (P ++ W).Perm (U.erase a))
    (nd : U.Nodup) (total : U.sum = s) (f : Free (U.erase a))
    (avoid : ∀ t ∈ W.scanl (· + ·) 0, ¬ Hit s P t) :
    ((P ++ a :: W.reverse).scanl (· + ·) 0).Nodup := by
  have perm := omitLabel ha split
  have nod := perm.nodup_iff.mpr nd
  have eqn := (permSum perm).trans total
  apply scanSimple
  intro v hv zero
  by_cases av : a ∈ v
  · obtain ⟨p,q,e⟩ := hv
    have hp := before (p:=p) (v:=v++q) (by rw [e,append_assoc]) nod (by simp [av])
    have rev : (P ++ a :: W.reverse).reverse = W ++ a :: P.reverse := by simp
    have nrev := (reverse_perm _).nodup_iff.mpr nod
    rw [rev] at nrev
    have hq := before (p:=q.reverse) (v:=v.reverse++p.reverse)
      (by rw [←rev,e]; simp) nrev (by simp [av])
    rw [sum_reverse] at hq
    rw [e,sum_append,sum_append] at eqn
    exact False.elim (avoid q.sum hq ⟨p.sum,hp,by omega⟩)
  have inside : Inside v (P ++ [a] ++ W.reverse) := by simpa using hv
  rcases localize (T:=[a]) (by simp) inside (by intro x hx gx; rw [mem_singleton] at gx; exact av (gx ▸ hx)) with side|side|empty
  · obtain ⟨r,q⟩ := pickInside side (Perm.refl _)
    exact f v ⟨r ++ W,by rw [←append_assoc]; exact (q.append_right _).trans split⟩ zero
  · obtain ⟨r,q⟩ := pickInside side (reverse_perm W)
    exact f v ⟨r ++ P,by
      rw [←append_assoc]
      exact (q.append_right _).trans (perm_append_comm.trans split)⟩ zero
  exact empty

theorem glue (ha : a ∈ U) (split : (P ++ W).Perm (U.erase a))
    (nd : U.Nodup) (total : U.sum = s) (f : Free (U.erase a))
    (hm : 0 ≤ m) (positive : ∀ x ∈ P, 0 < x) (cap : P.sum ≤ m+s)
    (path : Path m s (Hit s P) W) :
    ∃ w : Word, w.Perm U ∧ w.sum = s ∧
      (w.scanl (· + ·) 0).Nodup ∧ Safe m s 0 w := by
  obtain ⟨v,p,safe⟩ := path
  have split' := (p.append_left P).trans split
  have perm := omitLabel ha split'
  have eqn := (permSum perm).trans total
  refine ⟨_,perm,eqn,joinSimple ha split' nd total f (fun t ht => (safe t ht).2),?_⟩
  have bound : Safe m s 0 P := by
    intro z hz
    have := rise positive (Int.le_refl _) hz
    omega
  rw [sum_append,sum_cons,sum_reverse] at eqn
  apply boundedJoin bound
  intro z hz
  rw [scanl_cons,mem_cons] at hz
  rcases hz with h|h
  · have last : P.sum ∈ P.scanl (· + ·) 0 := by simpa using prefixHt P [] 0
    have := bound _ last
    omega
  exact reflect (W:=v) (fun t ht => (safe t ht).1) (by omega) z h

theorem peakAux (d : Int) (V : Word) :
    ∃ x ∈ d::V, ∀ t ∈ d::V, t ≤ x := by
  induction V generalizing d with
  | nil => exact ⟨d,by simp,by simp⟩
  | cons a V ih =>
    obtain ⟨x,hx,b⟩ := ih a
    by_cases e : d ≤ x
    · exact ⟨x,mem_cons_of_mem _ hx,fun t ht =>
        (mem_cons.mp ht).elim (fun td => td.symm ▸ e) (b t)⟩
    refine ⟨d,mem_cons_self,?_⟩
    intro t ht
    rcases mem_cons.mp ht with h|h
    · omega
    have := b t h
    omega

theorem peak (pos : 0 < V.sum) (nd : V.Nodup) :
    ∃ d ∈ V, 0 < d ∧ ∀ t ∈ V.erase d, t < d := by
  obtain ⟨z,hz,pz⟩ := posMember pos
  obtain ⟨d,hd,bound⟩ := peakAux z (V.erase z)
  have p := perm_cons_erase hz
  have bz := bound z mem_cons_self
  refine ⟨d,p.mem_iff.mpr hd,by omega,?_⟩
  intro t ht
  obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp ht
  have := bound t (p.mem_iff.mp mem)
  omega

/-- Descending positive prefix with its last entry distinguished. -/
theorem choose {r : Int} (nr : 0 < r) (room : r ≤ V.sum) (nd : V.Nodup) :
    ∃ (P : Word) (x : Int) (W : Word), (P ++ x::W).Perm V ∧
      P.sum < r ∧ r ≤ P.sum+x ∧ 0 < x ∧
      (∀ t ∈ P, x < t) ∧ (∀ t ∈ W, t < x) := by
  induction k : V.length using Nat.strongRecOn generalizing V r with
  | ind k ih =>
    obtain ⟨d,hd,pd,largest⟩ := peak (V:=V) (by omega) nd
    have p := (perm_cons_erase hd).symm
    by_cases e : r ≤ d
    · exact ⟨[],d,V.erase d,p,by simp [nr],by simpa using e,pd,by simp,largest⟩
    have eqn := removed hd
    have len := length_erase_of_mem hd
    obtain ⟨P,x,W,q,b,c,px,left,right⟩ := ih (V.erase d).length
      (by have := length_pos_of_mem hd; omega) (V:=V.erase d) (r:=r-d)
      (by omega) (by omega) (nd.erase d) rfl
    have xd := largest x (q.mem_iff.mp (by simp))
    refine ⟨d::P,x,W,(q.cons d).trans p,by rw [sum_cons]; omega,
      by rw [sum_cons]; omega,px,?_,right⟩
    intro t ht
    rcases mem_cons.mp ht with h|h
    · omega
    exact left t h

structure Pack (m s : Int) (V : Word) : Prop where
  lab : Lab m s m V
  nd : V.Nodup

theorem Pack.rest (h : Pack m s V) (q : (P ++ W).Perm V) : Pack m s W :=
  ⟨fun t ht => h.lab t (q.mem_iff.mp (by simp [ht])),
    (nodup_append.mp (q.nodup_iff.mpr h.nd)).2.1⟩

theorem Pack.drop (h : Pack m s V) (a : Int) : Pack m s (V.erase a) :=
  ⟨fun t ht => h.lab t (mem_of_mem_erase ht),h.nd.erase a⟩

theorem Pack.makePath (h : Pack m s W) (setup : Setup m s u (Hit s P))
    (upper : ∀ t ∈ W, t ≤ u) (room : 0 < W.sum ∧ W.sum ≤ m+s)
    (dest : ¬ Hit s P W.sum)
    (no : s < W.sum ∨ ∀ t, Hit s P t → t ≤ -u ∨ 0 ≤ t) :
    Path m s (Hit s P) W := by
  have lab : Lab m s u W := fun t ht =>
    ⟨⟨(h.lab t ht).1.1,upper t ht⟩,(h.lab t ht).2⟩
  have hu := setup.hu
  have hm := setup.hum
  exact setup.solve lab h.nd room.1 ⟨by omega,dest⟩
    (hitExc setup upper h.nd room.1 no)

def Ready (m s : Int) (V : Word) : Prop :=
  ∃ P W : Word, (P ++ W).Perm V ∧ (∀ t ∈ P, 0 < t) ∧ P.sum ≤ m+s ∧
    Path m s (Hit s P) W

theorem scanLast {x t : Int} (ht : t ∈ (P ++ [x]).scanl (· + ·) 0) :
    t ∈ P.scanl (· + ·) 0 ∨ t = P.sum+x := by
  have fold (l : Word) (i : Int) : l.foldl (· + ·) i = i + l.sum := by
    induction l generalizing i with
    | nil => simp
    | cons y l ih => rw [foldl_cons,ih,sum_cons,Int.add_assoc]
  rw [scanl_append,fold,mem_append] at ht
  simpa using ht

theorem ordinary {x : Int} (h : Pack m s V) (hs : 0 < s)
    (q : (P ++ x::W).Perm V) (pre : P.sum < s) (last : P.sum+x ≠ s)
    (cap : P.sum+x ≤ m+s) (tot : s < W.sum ∧ W.sum ≤ m+s)
    (px : 0 < x) (left : ∀ t ∈ P, x < t) (right : ∀ t ∈ W, t < x) :
    Ready m s V := by
  have split : (P ++ [x] ++ W).Perm V := by simpa using q
  have bx := h.lab x (q.mem_iff.mp (by simp))
  have low (t : Int) (ht : t ∈ P ++ [x]) : x-1 < t := by
    simp only [mem_append,mem_singleton] at ht
    rcases ht with ht|ht
    · have := left t ht
      omega
    omega
  have no : ¬ Hit s (P ++ [x]) 0 := by
    rintro ⟨t,ht,e⟩
    rcases scanLast ht with ht|ht
    · have := rise left (by omega) ht
      omega
    omega
  have setup := hitSetup (m:=m) (by omega) (by omega) (by omega) low no
  have dest : ¬ Hit s (P ++ [x]) W.sum := fun f => by
    have := setup.ceiling W.sum f
    omega
  refine ⟨P ++ [x],W,split,fun t ht => by have := low t ht; omega,
    by simpa using cap,?_⟩
  exact (h.rest split).makePath setup (fun t ht => by have := right t ht; omega)
    (by omega) dest (.inl tot.1)

theorem extra {x d : Int} (h : Pack m s V) (hs : 0 < s)
    (q : (P ++ x::W).Perm V) (hit : P.sum+x = s) (left : ∀ t ∈ P, x < t)
    (right : ∀ t ∈ W, t < x) (room : m < W.sum ∧ W.sum ≤ m+s)
    (tall : s < W.sum) (hd : d ∈ W) (pd : 0 < d)
    (smaller : ∀ t ∈ W.erase d, t < d) (last : (W.erase d).sum ≠ s) :
    Ready m s V := by
  have dx := right d hd
  have bx := h.lab x (q.mem_iff.mp (by simp))
  have e := removed hd
  have split : ((d::P) ++ [x] ++ W.erase d).Perm V := by
    rw [cons_append,cons_append]
    exact perm_middle.symm.trans (((perm_cons_erase hd).symm.append_left (P ++ [x])).trans
      (by simpa using q))
  have low (t : Int) (ht : t ∈ (d::P) ++ [x]) : d-1 < t := by
    simp only [mem_append,mem_cons,not_mem_nil,or_false] at ht
    rcases ht with (ht|ht)|ht
    · omega
    · have := left t ht
      omega
    omega
  have profile (t : Int) (ht : t ∈ ((d::P) ++ [x]).scanl (· + ·) 0) :
      t = 0 ∨ (d ≤ t ∧ t < s) ∨ t = s+d := by
    rcases scanLast ht with ht|ht
    · rw [scanl_cons,mem_cons] at ht
      rcases ht with ht|ht
      · omega
      have := rise left (by omega) ht
      omega
    rw [sum_cons] at ht
    omega
  have no : ¬ Hit s ((d::P) ++ [x]) 0 := by
    rintro ⟨t,ht,g⟩
    have := profile t ht
    omega
  have setup := hitSetup (m:=m) (by omega) (by omega) (by omega) low no
  have dest : ¬ Hit s ((d::P) ++ [x]) (W.erase d).sum := by
    rintro ⟨t,ht,g⟩
    have := profile t ht
    omega
  refine ⟨(d::P) ++ [x],W.erase d,split,fun t ht => by have := low t ht; omega,
    by simp; omega,?_⟩
  refine (h.rest split).makePath setup (fun t ht => by have := smaller t ht; omega)
    (by omega) dest (.inr ?_)
  rintro z ⟨t,ht,g⟩
  have := profile t ht
  omega

/-- When the extra step would give reflected endpoint s, exchange the
last selected positive for the next one. Reserve two final steps. -/
theorem exceptional {x d : Int} (h : Pack m s V) (hs : 0 < s)
    (q : (P ++ x::W).Perm V) (hit : P.sum+x = s) (left : ∀ t ∈ P, x < t)
    (right : ∀ t ∈ W, t < x) (hd : d ∈ W) (pd : 0 < d)
    (smaller : ∀ t ∈ W.erase d, t < d) (last : (W.erase d).sum = s) :
    Ready m s V := by
  have dx := right d hd
  have bx := h.lab x (q.mem_iff.mp (by simp))
  have pp := sumNN (W:=P) (fun t ht => by have := left t ht; omega)
  have wpack : Pack m s W := h.rest (P:=P ++ [x]) (by simpa using q)
  have vpack := wpack.drop d
  obtain ⟨e,he,pe,small⟩ := peak (V:=W.erase d) (by omega) vpack.nd
  have ed := smaller e he
  let R := (W.erase d).erase e
  have eqn : (W.erase d).sum = e + R.sum := removed he
  have split : ((d::P) ++ e::x::R).Perm V := by
    have sw : (d::e::x::R).Perm (x::W) := by
      have de : (d::e::R).Perm W :=
        ((perm_cons_erase he).symm.cons d).trans (perm_cons_erase hd).symm
      exact ((Perm.swap x e R).cons d).trans ((Perm.swap x d _).trans (de.cons x))
    rw [cons_append]
    exact perm_middle.symm.trans ((sw.append_left P).trans q)
  have low (t : Int) (ht : t ∈ d::P) : d-1 < t := by
    rcases mem_cons.mp ht with ht|ht
    · omega
    have := left t ht
    omega
  have marks (z : Int) (hz : Hit s (d::P) z) : 0 < z ∧ (z = s ∨ z < s-(d-1)) := by
    obtain ⟨t,ht,g⟩ := hz
    have b := rise low (by omega) ht
    rw [sum_cons] at b
    omega
  have no : ¬ Hit s (d::P) 0 := fun f => by have := marks _ f; omega
  have setup := hitSetup (m:=m) (by omega) (by omega) (by omega) low no
  have dest : ¬ Hit s (d::P) R.sum := fun f => by have := marks _ f; omega
  have path : Path m s (Hit s (d::P)) R := by
    have rpack : Pack m s R := vpack.drop e
    refine rpack.makePath setup
      (fun t ht => by have := small t ht; omega) (by omega) dest (.inr ?_)
    exact fun t ht => .inr (by have := marks t ht; omega)
  have step₁ : Good m s (Hit s (d::P)) (x+R.sum) :=
    ⟨by omega,fun f => by have := marks _ f; omega⟩
  have step₂ : Good m s (Hit s (d::P)) (e+(x::R).sum) := by
    rw [sum_cons]
    exact ⟨by omega,fun f => by have := marks _ f; omega⟩
  exact ⟨d::P,e::x::R,split,fun t ht => by have := low t ht; omega,
    by rw [sum_cons]; omega,(path.step step₁).step step₂⟩

theorem prepare (hm : 0 ≤ m) (h : Pack m s V) (hs : 0 < s) (b : Int)
    (big : m < b ∧ b ≤ m+s) (total : V.sum = b+s) : Ready m s V := by
  obtain ⟨P,x,W,q,pre,endP,px,left,right⟩ := choose (r:=b-m) (by omega)
    (V:=V) (by omega) h.nd
  have lab := h.lab x (q.mem_iff.mp (by simp))
  have calcSum := permSum q
  rw [sum_append,sum_cons] at calcSum
  by_cases hit : P.sum+x = s
  · have wpack : Pack m s W := h.rest (P:=P ++ [x]) (by simpa using q)
    obtain ⟨d,hd,pd,smaller⟩ := peak (V:=W) (by omega) wpack.nd
    by_cases last : (W.erase d).sum = s
    · exact exceptional h hs q hit left right hd pd smaller last
    exact extra h hs q hit left right (by omega) (by omega) hd pd smaller last
  exact ordinary h hs q (by omega) hit (by omega) (by omega) px left right

end Common
open List Marks

/-- The common-label theorem for a distinguished large negative label. -/
theorem commonLarge {m s a : Int} {U : Word} (hm : 0 ≤ m) (hs : 0 < s)
    (total : U.sum = s) (labels : ∀ x ∈ U, -m-s ≤ x ∧ x ≤ m)
    (nd : U.Nodup) (ha : a ∈ U) (large : a < -m)
    (f : Free (U.erase a)) :
    ∃ w : Word, w.Perm U ∧ w.sum = s ∧
      (w.scanl (· + ·) 0).Nodup ∧
      ∀ z ∈ w.scanl (· + ·) 0, -m ≤ z ∧ z ≤ m+s := by
  have eqn := removed ha
  have bound := labels a ha
  have h : Common.Pack m s (U.erase a) :=
    ⟨fun x hx => ⟨labels x (mem_of_mem_erase hx),freeNonzero f hx⟩, nd.erase a⟩
  obtain ⟨P,W,split,pos,cap,path⟩ := Common.prepare hm h hs (-a) (by omega) (by omega)
  exact Common.glue ha split nd total f hm pos cap path

/-- A single label meeting every nonempty zero-sum selection suffices,
regardless of its sign and magnitude. -/
theorem commonLabel {m s a : Int} {U : Word} (hm : 0 ≤ m) (hs : 0 < s)
    (total : U.sum = s) (labels : ∀ x ∈ U, -m-s ≤ x ∧ x ≤ m)
    (nd : U.Nodup) (ha : a ∈ U) (nz : a ≠ 0) (f : Free (U.erase a)) :
    ∃ w : Word, w.Perm U ∧ w.sum = s ∧
      (w.scanl (· + ·) 0).Nodup ∧
      ∀ z ∈ w.scanl (· + ·) 0, -m ≤ z ∧ z ≤ m+s := by
  by_cases large : a < -m
  · exact commonLarge hm hs total labels nd ha large f
  exact commonSmall hm hs total labels nd ha nz (by omega) f

#print axioms commonLarge
#print axioms commonLabel
end S475
