import Join

namespace S475
open List

namespace Marks

variable {m s u : Int} {F : Int → Prop} {V W : Word}

structure Setup (m s u : Int) (F : Int → Prop) : Prop where
  hs : 0 ≤ s
  hu : 0 ≤ u
  hum : u ≤ m
  gap : ∀ x y, F x → F y → x ≤ y + u → y ≤ x + u → x = y
  ceiling : ∀ x, F x → x ≤ s
  origin : ¬ F 0

def Good (m s : Int) (F : Int → Prop) (z : Int) : Prop :=
  (-m ≤ z ∧ z ≤ m+s) ∧ ¬ F z

def Path (m s : Int) (F : Int → Prop) (W : Word) : Prop :=
  ∃ w : Word, w.Perm W ∧ ∀ z ∈ w.scanl (· + ·) 0, Good m s F z

def Exc (F : Int → Prop) (W : Word) : Prop :=
  W.length = 2 → ∃ a ∈ W, ¬ F a

theorem Setup.zero (h : Setup m s u F) : Good m s F 0 :=
  ⟨by have := h.hs; have := h.hu; have := h.hum; omega, h.origin⟩

theorem Setup.near (h : Setup m s u F) {x y : Int}
    (f : F x) (b : x ≤ y+u ∧ y ≤ x+u) (e : x ≠ y) : ¬ F y :=
  fun g => e (h.gap x y f g b.1 b.2)

theorem Path.move (w : Path m s F W) (p : W.Perm V) : Path m s F V := by
  obtain ⟨l,r,g⟩ := w
  exact ⟨l, r.trans p, g⟩

theorem Path.step {x : Int} (w : Path m s F W) (g : Good m s F (x + W.sum)) :
    Path m s F (x :: W) := by
  have fold (l : Word) (i : Int) : l.foldl (· + ·) i = i + l.sum := by
    induction l generalizing i with
    | nil => simp
    | cons a l ih => rw [foldl_cons, ih, sum_cons, Int.add_assoc]
  obtain ⟨l,r,safe⟩ := w
  refine ⟨l ++ [x], perm_middle.trans (by simpa using r.cons x), ?_⟩
  intro z hz
  rw [scanl_append, fold, permSum r, mem_append] at hz
  rcases hz with hz|hz
  · exact safe z hz
  simp at hz
  rwa [hz,Int.add_comm]

theorem Setup.one (h : Setup m s u F) {x : Int} (g : Good m s F x) :
    Path m s F [x] := by
  refine ⟨[x],.refl _,?_⟩
  simpa using And.intro h.zero g

theorem Setup.three (h : Setup m s u F) {x y z : Int} (p : [x,y,z].Perm W)
    (gx : Good m s F x) (gy : Good m s F (x+y)) (gw : Good m s F W.sum) :
    Path m s F W := by
  have e := permSum p
  simp only [sum_cons, sum_nil, Int.add_zero] at e
  refine ⟨[x,y,z],p,?_⟩
  simpa [Int.add_assoc,e] using And.intro h.zero (And.intro gx (And.intro gy gw))

theorem Setup.four (h : Setup m s u F) {x y z t : Int} (p : [x,y,z,t].Perm W)
    (gx : Good m s F x) (gy : Good m s F (x+y)) (gz : Good m s F (x+y+z))
    (gw : Good m s F W.sum) : Path m s F W := by
  have e := permSum p
  simp only [sum_cons, sum_nil, Int.add_zero] at e
  refine ⟨[x,y,z,t],p,?_⟩
  simpa [Int.add_assoc,e] using
    And.intro h.zero (And.intro gx (And.intro gy (And.intro gz gw)))

theorem sumNP (nonpos : ∀ a ∈ W, a ≤ 0) : W.sum ≤ 0 := by
  induction W with
  | nil => simp
  | cons a W ih =>
    have := nonpos a mem_cons_self
    have := ih (fun x hx => nonpos x (mem_cons_of_mem _ hx))
    rw [sum_cons]
    omega

theorem sumNN (nonneg : ∀ a ∈ W, 0 ≤ a) : 0 ≤ W.sum := by
  induction W with
  | nil => simp
  | cons a W ih =>
    have := nonneg a mem_cons_self
    have := ih (fun x hx => nonneg x (mem_cons_of_mem _ hx))
    rw [sum_cons]
    omega

theorem posMember (p : 0 < W.sum) : ∃ a ∈ W, 0 < a := by
  apply Classical.byContradiction
  intro no
  have := sumNP (W:=W) (fun x hx => Int.not_lt.mp (fun h => no ⟨x,hx,h⟩))
  omega

theorem negMember (p : W.sum < 0) : ∃ a ∈ W, a < 0 := by
  apply Classical.byContradiction
  intro no
  have := sumNN (W:=W) (fun x hx => Int.not_lt.mp (fun h => no ⟨x,hx,h⟩))
  omega

theorem removed {x : Int} (hx : x ∈ W) : W.sum = x + (W.erase x).sum := by
  rw [permSum (perm_cons_erase hx), sum_cons]

theorem twoPos (hu : 0 ≤ u) (large : u < W.sum) (nd : W.Nodup)
    (upper : ∀ a ∈ W, a ≤ u) : ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ 0 < x ∧ 0 < y := by
  obtain ⟨x,hx,hp⟩ := posMember (W:=W) (by omega)
  have := removed hx
  have := upper x hx
  obtain ⟨y,hy,hq⟩ := posMember (W:=W.erase x) (by omega)
  obtain ⟨d,hy⟩ := nd.mem_erase_iff.mp hy
  exact ⟨x,hx,y,hy,Ne.symm d,hp,hq⟩

theorem twoNeg (hu : 0 ≤ u) (large : W.sum < -u) (nd : W.Nodup)
    (lower : ∀ a ∈ W, -u ≤ a) : ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ x < 0 ∧ y < 0 := by
  obtain ⟨x,hx,hp⟩ := negMember (W:=W) (by omega)
  have := removed hx
  have := lower x hx
  obtain ⟨y,hy,hq⟩ := negMember (W:=W.erase x) (by omega)
  obtain ⟨d,hy⟩ := nd.mem_erase_iff.mp hy
  exact ⟨x,hx,y,hy,Ne.symm d,hp,hq⟩

/-- Any three distinct labels of absolute value at most u include two within u. -/
theorem closeTwo (n : 3 ≤ W.length) (nd : W.Nodup)
    (small : ∀ a ∈ W, -u ≤ a ∧ a ≤ u) :
    ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ x ≤ y+u ∧ y ≤ x+u := by
  match W with
  | [] | [_] | [_,_] => simp at n
  | x::y::z::l =>
    have hx : x ∈ x::y::z::l := by simp
    have hy : y ∈ x::y::z::l := by simp
    have hz : z ∈ x::y::z::l := by simp
    have := small x hx
    have := small y hy
    have := small z hz
    simp only [nodup_cons,mem_cons,not_or] at nd
    by_cases e : x ≤ y+u ∧ y ≤ x+u
    · exact ⟨x,hx,y,hy,by omega⟩
    by_cases f : x ≤ z+u ∧ z ≤ x+u
    · exact ⟨x,hx,z,hz,by omega⟩
    exact ⟨y,hy,z,hz,by omega⟩

theorem Setup.removeSmall (h : Setup m s u F) (n : 3 ≤ W.length) (nd : W.Nodup)
    (small : ∀ a ∈ W, -u ≤ a ∧ a ≤ u) (dest : Good m s F W.sum) :
    ∃ x ∈ W, Good m s F (W.sum - x) := by
  have hu := h.hu
  have hm := h.hum
  have hs := h.hs
  have b := dest.1
  have choose (x : Int) (hx : x ∈ W) (y : Int) (hy : y ∈ W)
      (d : x ≠ y) (close : x ≤ y+u ∧ y ≤ x+u)
      (fits : (-m ≤ W.sum-x ∧ W.sum-x ≤ m+s) ∧ (-m ≤ W.sum-y ∧ W.sum-y ≤ m+s)) :
      ∃ a ∈ W, Good m s F (W.sum-a) := by
    by_cases f : F (W.sum-x)
    · exact ⟨y,hy,fits.2,h.near f (by omega) (by omega)⟩
    exact ⟨x,hx,fits.1,f⟩
  by_cases bad : ∃ a ∈ W, m+s < W.sum-a
  · obtain ⟨a,ha,ab⟩ := bad
    have := removed ha
    have := small a ha
    obtain ⟨x,hx,y,hy,d,px,py⟩ := twoPos hu (W:=W.erase a) (by omega)
      (nd.erase a) (fun t ht => (small t (mem_of_mem_erase ht)).2)
    have hx := mem_of_mem_erase hx
    have hy := mem_of_mem_erase hy
    have := small x hx
    have := small y hy
    exact choose x hx y hy d (by omega) (by omega)
  by_cases low : ∃ a ∈ W, W.sum-a < -m
  · obtain ⟨a,ha,ab⟩ := low
    have := removed ha
    have := small a ha
    obtain ⟨x,hx,y,hy,d,px,py⟩ := twoNeg hu (W:=W.erase a) (by omega)
      (nd.erase a) (fun t ht => (small t (mem_of_mem_erase ht)).1)
    have hx := mem_of_mem_erase hx
    have hy := mem_of_mem_erase hy
    have := small x hx
    have := small y hy
    exact choose x hx y hy d (by omega) (by omega)
  obtain ⟨x,hx,y,hy,d,close⟩ := closeTwo n nd small
  have fits (a : Int) (ha : a ∈ W) : -m ≤ W.sum-a ∧ W.sum-a ≤ m+s :=
    ⟨Int.not_lt.mp (fun z => low ⟨a,ha,z⟩),Int.not_lt.mp (fun z => bad ⟨a,ha,z⟩)⟩
  exact choose x hx y hy d close ⟨fits x hx,fits y hy⟩

/-- A blocked two-label child can be bypassed by starting with the deleted label. -/
theorem Setup.blocked (h : Setup m s u F) {x a b : Int} (p : [x,a,b].Perm W)
    (nd : W.Nodup) (small : ∀ t ∈ W, (-u ≤ t ∧ t ≤ u) ∧ t ≠ 0)
    (dest : Good m s F W.sum) (fa : F a) (fb : F b) : Path m s F W := by
  have hs := h.hs
  have hm := h.hum
  have hx := small x (p.mem_iff.mp (by simp))
  have ha := small a (p.mem_iff.mp (by simp))
  have hb := small b (p.mem_iff.mp (by simp))
  have d := p.nodup_iff.mpr nd
  simp only [nodup_cons,mem_cons,not_or] at d
  have far : ¬ (a ≤ b+u ∧ b ≤ a+u) := fun e =>
    d.2.1.1 (h.gap a b fa fb e.1 e.2)
  by_cases z : -u ≤ x+a ∧ x+a ≤ u
  · by_cases f : x ≤ b+u ∧ b ≤ x+u
    · exact h.three p ⟨by omega,h.near fb (by omega) (by omega)⟩
        ⟨by omega,h.near fa (by omega) (by omega)⟩ dest
    exact h.three p ⟨by omega,h.near fa (by omega) (by omega)⟩
      ⟨by omega,h.near fa (by omega) (by omega)⟩ dest
  exact h.three (((Perm.swap a b []).cons x).trans p)
    ⟨by omega,h.near fa (by omega) (by omega)⟩
    ⟨by omega,h.near fb (by omega) (by omega)⟩ dest

theorem Setup.smallPath (h : Setup m s u F)
    (small : ∀ t ∈ W, (-u ≤ t ∧ t ≤ u) ∧ t ≠ 0)
    (nd : W.Nodup) (dest : Good m s F W.sum) (exc : Exc F W) : Path m s F W := by
  have hs := h.hs
  have hm := h.hum
  induction k : W.length using Nat.strongRecOn generalizing W with
  | ind k ih =>
    by_cases n : 3 ≤ W.length
    · obtain ⟨x,hx,g⟩ := h.removeSmall n nd (fun t ht => (small t ht).1) dest
      have p := perm_cons_erase hx
      have e := removed hx
      by_cases ex : Exc F (W.erase x)
      · rw [show W.sum-x = (W.erase x).sum by omega] at g
        have r := ih (W.erase x).length (by rw [length_erase_of_mem hx]; omega)
          (W:=W.erase x) (fun t ht => small t (mem_of_mem_erase ht)) (nd.erase x) g ex rfl
        exact (r.step (x:=x) (by rwa [← e])).move p.symm
      have len : (W.erase x).length = 2 := Classical.byContradiction
        (fun bad => ex (fun len => False.elim (bad len)))
      have f (a : Int) (ha : a ∈ W.erase x) : F a :=
        Classical.byContradiction (fun notF => ex (fun _ => ⟨a,ha,notF⟩))
      generalize W.erase x = V at p len f
      match V with
      | [] | [_] | _::_::_::_ => simp at len
      | [a,b] => exact h.blocked p.symm nd small dest (f a (by simp)) (f b (by simp))
    by_cases two : W.length = 2
    · obtain ⟨x,hx,ok⟩ := exc two
      have b := small x hx
      have g : Good m s F x := ⟨by omega,ok⟩
      have p := perm_cons_erase hx
      have len : (W.erase x).length = 1 := by rw [length_erase_of_mem hx,two]
      generalize W.erase x = V at p len
      match V with
      | [] | _::_::_ => simp at len
      | [y] =>
        have e := permSum p
        simp only [sum_cons,sum_nil,Int.add_zero] at e
        refine ⟨[x,y],p.symm,?_⟩
        simpa [←e] using And.intro h.zero (And.intro g dest)
    match W with
    | [] => exact ⟨[],.nil,by simpa using h.zero⟩
    | [x] => apply h.one; simpa using dest
    | _::_::_ => simp only [length_cons] at n two; omega

def Lab (m s u : Int) (W : Word) : Prop :=
  ∀ x ∈ W, (-m-s ≤ x ∧ x ≤ u) ∧ x ≠ 0

def Rec (m s u : Int) (F : Int → Prop) (W : Word) : Prop :=
  ∀ {V : Word}, V.length < W.length → Lab m s u V → V.Nodup →
    0 < V.sum → Good m s F V.sum → Exc F V → Path m s F V

theorem Setup.pickThree (h : Setup m s u F) {a c e z t : Int}
    (ba : 0 < a ∧ a ≤ u) (bc : 0 < c ∧ c ≤ u) (be : 0 < e ∧ e ≤ u)
    (d : a ≠ c ∧ a ≠ e ∧ c ≠ e) :
    (¬ F (z-a) ∧ ¬ F (t-a)) ∨ (¬ F (z-c) ∧ ¬ F (t-c)) ∨
    (¬ F (z-e) ∧ ¬ F (t-e)) := by
  by_cases fa : F (z-a)
  · by_cases fc : F (t-c)
    · exact .inr (.inr ⟨h.near fa (by omega) (by omega),h.near fc (by omega) (by omega)⟩)
    exact .inr (.inl ⟨h.near fa (by omega) (by omega),fc⟩)
  by_cases ga : F (t-a)
  · by_cases fc : F (z-c)
    · exact .inr (.inr ⟨h.near fc (by omega) (by omega),h.near ga (by omega) (by omega)⟩)
    exact .inr (.inl ⟨fc,h.near ga (by omega) (by omega)⟩)
  exact .inl ⟨fa,ga⟩

theorem Setup.positivePair (h : Setup m s u F) {a c : Int}
    (ha : a ∈ V) (hc : c ∈ V) (ba : 0 < a ∧ a ≤ u) (bc : 0 < c ∧ c ≤ u)
    (d : a ≠ c) : Exc F V := by
  intro _
  by_cases f : F a
  · exact ⟨c,hc,h.near f (by omega) d⟩
  exact ⟨a,ha,f⟩

/-- With at least three positive labels we can bar two choices. If one
deletion makes the total nonpositive, also delete the large negative. -/
theorem Setup.many (h : Setup m s u F) {a c e B : Int} {N : Word}
    (p : (a::B::c::e::N).Perm W) (big : B < -u)
    (pa : 0 < a) (pc : 0 < c) (pe : 0 < e)
    (lab : Lab m s u W) (nd : W.Nodup) (pos : 0 < W.sum)
    (dest : Good m s F W.sum) (ih : Rec m s u F W) : Path m s F W := by
  have hs := h.hs
  have hm := h.hum
  have b := dest.1
  have use (x y w : Int) (q : (x::B::y::w::N).Perm W)
      (px : 0 < x) (py : 0 < y) (pw : 0 < w)
      (avoid : ¬ F (W.sum-x) ∧ ¬ F (W.sum-B-x)) : Path m s F W := by
    have bx := lab x (q.mem_iff.mp (by simp))
    have by' := lab y (q.mem_iff.mp (by simp))
    have bw := lab w (q.mem_iff.mp (by simp))
    have bB := lab B (q.mem_iff.mp (by simp))
    have d := q.nodup_iff.mpr nd
    have tail := (nodup_cons.mp d).2
    have rest := (nodup_cons.mp tail).2
    have yw : y ≠ w := fun e => (nodup_cons.mp rest).1 (by simp [e])
    have ex : Exc F (y::w::N) :=
      h.positivePair (a:=y) (c:=w) (by simp) (by simp) ⟨py,by'.1.2⟩ ⟨pw,bw.1.2⟩ yw
    have len := q.length_eq
    have sum := permSum q
    rw [sum_cons] at sum
    have g : Good m s F (B::y::w::N).sum := by
      rw [show (B::y::w::N).sum = W.sum-x by omega]
      exact ⟨by omega,avoid.1⟩
    have lab₁ : Lab m s u (B::y::w::N) :=
      fun t ht => lab t (q.mem_iff.mp (mem_cons_of_mem _ ht))
    have rec₁ : Path m s F (B::y::w::N) := by
      by_cases positive : 0 < (B::y::w::N).sum
      · exact ih (by rw [length_cons] at len; omega) lab₁ tail positive g
          (fun l => by simp at l)
      rw [sum_cons] at sum positive
      have g' : Good m s F (y::w::N).sum := by
        rw [show (y::w::N).sum = W.sum-B-x by omega]
        exact ⟨by omega,avoid.2⟩
      have rec₂ := ih (V:=y::w::N) (by simp only [length_cons] at len ⊢; omega)
        (fun t ht => lab₁ t (mem_cons_of_mem _ ht)) rest (by omega) g' ex
      exact rec₂.step g
    exact (rec₁.step (x:=x) (by rwa [sum])).move q
  have d := p.nodup_iff.mpr nd
  have dist : a ≠ c ∧ a ≠ e ∧ c ≠ e := by
    simp only [nodup_cons,mem_cons,not_or] at d
    exact ⟨d.1.2.1,d.1.2.2.1,d.2.2.1.1⟩
  have al := lab a (p.mem_iff.mp (by simp))
  have cl := lab c (p.mem_iff.mp (by simp))
  have el := lab e (p.mem_iff.mp (by simp))
  rcases h.pickThree (z:=W.sum) (t:=W.sum-B) ⟨pa,al.1.2⟩ ⟨pc,cl.1.2⟩ ⟨pe,el.1.2⟩ dist
    with g|g|g
  · exact use a c e p pa pc pe g
  · have swap : (c::B::a::e::N).Perm (a::B::c::e::N) :=
      (Perm.swap B c _).trans (((Perm.swap a c _).cons B).trans (Perm.swap a B _))
    exact use c a e (swap.trans p) pc pa pe g
  · have swap : (e::B::a::c::N).Perm (a::B::c::e::N) := by
      exact (Perm.swap B e _).trans (((Perm.swap a e _).cons B).trans
        ((Perm.swap a B _).trans (((Perm.swap c e _).cons B).cons a)))
    exact use e a c (swap.trans p) pe pa pc g

theorem Setup.onlyThree (h : Setup m s u F) {a c B : Int}
    (p : [a,c,B].Perm W) (big : B < -u)
    (pa : 0 < a) (pc : 0 < c) (lab : Lab m s u W) (nd : W.Nodup)
    (pos : 0 < W.sum) (dest : Good m s F W.sum) : Path m s F W := by
  have hs := h.hs
  have hm := h.hum
  have d := p.nodup_iff.mpr nd
  have ac : a ≠ c := fun e => (nodup_cons.mp d).1 (by simp [e])
  have ba := lab a (p.mem_iff.mp (by simp))
  have bc := lab c (p.mem_iff.mp (by simp))
  have sum := permSum p
  simp only [sum_cons,sum_nil,Int.add_zero] at sum
  by_cases fa : F a
  · have := h.ceiling a fa
    exact h.three ((Perm.swap a c _).trans p)
      ⟨by omega,h.near fa (by omega) ac⟩ ⟨by omega,h.near fa (by omega) (by omega)⟩ dest
  by_cases fc : F c
  · have := h.ceiling c fc
    exact h.three p ⟨by omega,fa⟩ ⟨by omega,h.near fc (by omega) (by omega)⟩ dest
  by_cases f : F (a+B)
  · exact h.three (((Perm.swap a B _).cons c).trans ((Perm.swap a c _).trans p))
      ⟨by omega,fc⟩ ⟨by omega,h.near f (by omega) (by omega)⟩ dest
  exact h.three (((Perm.swap c B _).cons a).trans p)
    ⟨by omega,fa⟩ ⟨by omega,f⟩ dest

/-- If the deletion of the small negative is blocked, start with a positive
and use the two negatives consecutively before the other positive. -/
theorem Setup.onlyFour (h : Setup m s u F) {a c B d : Int}
    (p : [a,c,B,d].Perm W) (big : B < -u) (neg : d < 0)
    (pa : 0 < a) (pc : 0 < c) (lab : Lab m s u W) (nd : W.Nodup)
    (pos : 0 < W.sum) (dest : Good m s F W.sum)
    (f : F (W.sum-d)) : Path m s F W := by
  have hs := h.hs
  have hm := h.hum
  have nod := p.nodup_iff.mpr nd
  have ac : a ≠ c := fun e => (nodup_cons.mp nod).1 (by simp [e])
  have solve (x y : Int) (q : [x,y,B,d].Perm W) (px : 0 < x) (py : 0 < y)
      (avoid : ¬ F (W.sum-y)) : Path m s F W := by
    have bx := lab x (q.mem_iff.mp (by simp))
    have by' := lab y (q.mem_iff.mp (by simp))
    have sum := permSum q
    simp only [sum_cons,sum_nil,Int.add_zero] at sum
    have safe : ¬ F (x+B+d) := by rwa [show x+B+d = W.sum-y by omega]
    have perm : [x,B,d,y].Perm W :=
      ((((Perm.swap y d []).cons B).trans (Perm.swap y B _)).cons x).trans q
    exact h.four perm
      ⟨by omega,h.near f (by omega) (by omega)⟩
      ⟨by omega,h.near f (by omega) (by omega)⟩ ⟨by omega,safe⟩ dest
  have ba := lab a (p.mem_iff.mp (by simp))
  have bc := lab c (p.mem_iff.mp (by simp))
  by_cases g : F (W.sum-c)
  · exact solve c a ((Perm.swap a c _).trans p) pc pa (h.near g (by omega) (by omega))
  exact solve a c p pa pc g

theorem Setup.onlyTwoPos (h : Setup m s u F) {a c B : Int} {N : Word}
    (p : (a::c::B::N).Perm W) (big : B < -u) (neg : ∀ x ∈ N, x < 0)
    (pa : 0 < a) (pc : 0 < c) (lab : Lab m s u W) (nd : W.Nodup)
    (pos : 0 < W.sum) (dest : Good m s F W.sum)
    (ih : Rec m s u F W) : Path m s F W := by
  have hs := h.hs
  have hm := h.hum
  have ba := lab a (p.mem_iff.mp (by simp))
  have bc := lab c (p.mem_iff.mp (by simp))
  have sum := permSum p
  rw [sum_cons,sum_cons,sum_cons] at sum
  have remove (d : Int) (hd : d ∈ N) (avoid : ¬ F (W.sum-d)) : Path m s F W := by
    have hdW : d ∈ W := p.mem_iff.mp (by simp [hd])
    have dn := neg d hd
    have rem := removed hd
    have bound := sumNP (W:=N.erase d)
      (fun y hy => Int.le_of_lt (neg y (mem_of_mem_erase hy)))
    have e := removed hdW
    have safe : Good m s F (W.erase d).sum := by
      rw [show (W.erase d).sum = W.sum-d by omega]
      exact ⟨by omega,avoid⟩
    have len := p.length_eq
    simp only [length_cons] at len
    have ex : Exc F (W.erase d) := by
      intro two
      rw [length_erase_of_mem hdW] at two
      have : N ≠ [] := ne_nil_of_mem hd
      have : N.length ≠ 0 := fun zero => this (length_eq_zero_iff.mp zero)
      omega
    have rec₁ := ih (V:=W.erase d) (by rw [length_erase_of_mem hdW]; omega)
      (fun x hx => lab x (mem_of_mem_erase hx)) (nd.erase d) (by omega) safe ex
    exact (rec₁.step (x:=d) (by rwa [← e])).move (perm_cons_erase hdW).symm
  match N with
  | [] => exact h.onlyThree p big pa pc lab nd pos dest
  | [d] =>
    by_cases f : F (W.sum-d)
    · exact h.onlyFour p big (neg d (by simp)) pa pc lab nd pos dest f
    exact remove d (by simp) f
  | d::e::V =>
    by_cases f : F (W.sum-d)
    · have dn := neg d (by simp)
      have en := neg e (by simp)
      have rest := sumNP (W:=V) (fun x hx => Int.le_of_lt (neg x (by simp [hx])))
      have nd' := p.nodup_iff.mpr nd
      simp only [nodup_cons,mem_cons,not_or] at nd'
      rw [sum_cons,sum_cons] at sum
      exact remove e (by simp) (h.near f (by omega) (by omega))
    exact remove d (by simp) f

theorem Setup.solve (h : Setup m s u F)
    (lab : Lab m s u W) (nd : W.Nodup) (pos : 0 < W.sum)
    (dest : Good m s F W.sum) (exc : Exc F W) : Path m s F W := by
  induction k : W.length using Nat.strongRecOn generalizing W with
  | ind k ih =>
    have rec₁ : Rec m s u F W := by
      intro V len l n p g e
      exact ih V.length (by omega) l n p g e rfl
    by_cases large : ∃ B ∈ W, B < -u
    · obtain ⟨B,hB,big⟩ := large
      have split := removed hB
      obtain ⟨a,ha,c,hc,ac,pa,pc⟩ := twoPos h.hu (W:=W.erase B) (by omega)
        (nd.erase B) (fun t ht => (lab t (mem_of_mem_erase ht)).1.2)
      have hc' := (mem_erase_of_ne (Ne.symm ac)).mpr hc
      let N := ((W.erase B).erase a).erase c
      have q : (B::a::c::N).Perm W :=
        ((perm_cons_erase hc').symm.cons a |>.trans (perm_cons_erase ha).symm
          |>.cons B).trans (perm_cons_erase hB).symm
      have p : (a::B::c::N).Perm W := (Perm.swap B a _).trans q
      by_cases third : ∃ e ∈ N, 0 < e
      · obtain ⟨e,he,pe⟩ := third
        have p' : (a::B::c::e::N.erase e).Perm W :=
          ((((perm_cons_erase he).symm.cons c).cons B).cons a).trans p
        exact h.many p' big pa pc pe lab nd pos dest rec₁
      have negative (e : Int) (he : e ∈ N) : e < 0 := by
        have ne := (lab e (p.mem_iff.mp (by simp [he]))).2
        have np : ¬ 0 < e := fun l => third ⟨e,he,l⟩
        omega
      exact h.onlyTwoPos (((Perm.swap B c _).cons a).trans p) big negative
        pa pc lab nd pos dest rec₁
    have small (x : Int) (hx : x ∈ W) : (-u ≤ x ∧ x ≤ u) ∧ x ≠ 0 := by
      have := lab x hx
      have : ¬ x < -u := fun l => large ⟨x,hx,l⟩
      omega
    exact h.smallPath small nd dest exc

end Marks

/-- Bounded ordering avoiding a sparse family of marked heights. The only
possible two-label obstruction occurs when both singleton heights are marked. -/
theorem sparseMarks {m s u : Int} {W : Word} {F : Int → Prop}
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hum : u ≤ m)
    (spacing : ∀ x y, F x → F y → x ≤ y + u → y ≤ x + u → x = y)
    (ceiling : ∀ x, F x → x ≤ s) (origin : ¬ F 0) (dest : ¬ F W.sum)
    (total : 0 < W.sum ∧ W.sum ≤ m+s)
    (labels : ∀ a ∈ W, -m-s ≤ a ∧ a ≤ u) (nd : W.Nodup) (free : Free W)
    (exception : W.length = 2 → ∃ a ∈ W, ¬ F a) :
    ∃ w : Word, w.Perm W ∧ ∀ z ∈ w.scanl (· + ·) 0, (-m ≤ z ∧ z ≤ m+s) ∧ ¬ F z := by
  have h : Marks.Setup m s u F := ⟨hs,hu,hum,spacing,ceiling,origin⟩
  have lab : Marks.Lab m s u W := by
    intro a ha
    refine ⟨labels a ha,?_⟩
    intro zero
    have pick : Pick [a] W := ⟨W.erase a, (perm_cons_erase ha).symm⟩
    have := free [a] pick (by simp [zero])
    contradiction
  exact h.solve lab nd total.1 ⟨by omega,dest⟩ exception

#print axioms S475.sparseMarks
end S475
