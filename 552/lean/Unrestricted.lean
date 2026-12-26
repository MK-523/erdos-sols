import Ramsey

/-!
A reduction of the unbounded-saving question to square star sizes.
Everything below uses arbitrary simple graphs. No field, regularity or
incidence representation is assumed.
-/

namespace E552.Unrestricted

/-- A four-cycle-free graph on N vertices of minimum degree at least d. -/
def Host (N d : Nat) : Prop :=
  ∃ G : Rows, Simple N G ∧ UniqueCommon N G ∧
    ∀ x, x < N → d ≤ (G x).length

theorem host_iff (n d : Nat) : Host (n+d) d ↔ ExistsAvoid (n+d) n := by
  constructor
  · rintro ⟨G,s,u,h⟩
    exact ⟨G,s,u,fun x hx => by have := h x hx; omega⟩
  · rintro ⟨G,g⟩
    exact ⟨G,g.toSimple,g.unique,fun x hx => by have := g.high x hx; omega⟩

private theorem survivors {N : Nat} (L : List Nat) (nd : L.Nodup)
    (bd : ∀ x ∈ L, x < N) :
    ∃ S : List Nat, S.length + L.length = N ∧ S.Nodup ∧
      ∀ x, x ∈ S ↔ x < N ∧ x ∉ L := by
  let S := (List.range N).filter fun x => decide (x ∉ L)
  have mem (x : Nat) : x ∈ S ↔ x < N ∧ x ∉ L := by simp [S]
  have ns : S.Nodup := List.filter_sublist.nodup List.nodup_range
  have all : (S ++ L).Nodup := by
    refine List.nodup_append.mpr ⟨ns,nd,?_⟩
    intro x hx y hy eq
    subst y
    exact ((mem x).mp hx).2 hy
  have pe : (S ++ L).Perm (List.range N) := by
    apply (List.perm_ext_iff_of_nodup all List.nodup_range).mpr
    intro x
    rw [List.mem_append,mem,List.mem_range]
    constructor
    · exact fun t => t.elim And.left (bd x)
    · intro h
      by_cases hx : x ∈ L
      · exact Or.inr hx
      · exact Or.inl ⟨h,hx⟩
  have len := pe.length_eq
  rw [List.length_append,List.length_range] at len
  exact ⟨S,len,ns,mem⟩

/-- Delete any specified number m of vertices between 1 and d+1.
A center and m-1 of its neighbors cost each survivor at most two edges. -/
theorem shrink {N d m : Nat} (host : Host N d) (hm : 0 < m)
    (hN : m ≤ N) (hd : m ≤ d+1) : Host (N-m) (d-2) := by
  obtain ⟨G,s,u,h⟩ := host
  have hn : 0 < N := by omega
  let L := 0 :: (G 0).take (m-1)
  have len : L.length = m := by
    have := h 0 hn
    simp only [L,List.length_cons,List.length_take]
    omega
  have nd : L.Nodup := List.nodup_cons.mpr
    ⟨fun hz => s.loopless 0 hn (List.mem_of_mem_take hz),
      (List.take_sublist _ _).nodup (s.nodup 0 hn)⟩
  have bd : ∀ x ∈ L, x < N := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | t
    · exact hn
    · exact s.bound 0 hn x (List.mem_of_mem_take t)
  obtain ⟨S,sz,ns,mem⟩ := survivors L nd bd
  have sl : N-m = S.length := by omega
  rw [sl]
  let f : Nat → Nat := fun i => S[i]?.getD 0
  have fe (i : Nat) (hi : i < S.length) : f i = S[i] := by
    simp [f,List.getElem?_eq_getElem hi]
  have fs (i : Nat) (hi : i < S.length) : f i ∈ S := by
    rw [fe i hi]
    exact List.getElem_mem hi
  have fb (i : Nat) (hi : i < S.length) : f i < N := ((mem _).mp (fs i hi)).1
  have fi {i j : Nat} (hi : i < S.length) (hj : j < S.length)
      (e : f i = f j) : i = j := by
    rw [fe i hi,fe j hj] at e
    have aux := ns.idxOf_getElem i hi
    rw [e,ns.idxOf_getElem j hj] at aux
    exact aux.symm
  let H : Rows := fun i => (List.range S.length).filter fun j => decide (f j ∈ G (f i))
  have hmemb (i j : Nat) : j ∈ H i ↔ j < S.length ∧ f j ∈ G (f i) := by simp [H]
  refine ⟨H,?_,?_,?_⟩
  · constructor
    · exact fun _ _ => List.filter_sublist.nodup List.nodup_range
    · exact fun i _ j hj => ((hmemb i j).mp hj).1
    · exact fun i hi a => s.loopless (f i) (fb i hi) ((hmemb i i).mp a).2
    · intro i hi j hj
      exact (hmemb j i).mpr ⟨hi,s.symm (f i) (fb i hi) (f j) ((hmemb i j).mp hj).2⟩
  · intro i hi j hj ne a ha ha' b hb hb'
    exact fi ((hmemb i a).mp ha).1 ((hmemb i b).mp hb).1
      (u (f i) (fb i hi) (f j) (fb j hj) (fun e => ne (fi hi hj e))
      (f a) ((hmemb i a).mp ha).2 ((hmemb j a).mp ha').2
      (f b) ((hmemb i b).mp hb).2 ((hmemb j b).mp hb').2)
  · intro i hi
    have ne : f i ≠ 0 := by
      intro eq
      exact ((mem _).mp (fs i hi)).2 (List.mem_cons.mpr (Or.inl eq))
    have one : ∃ a, ∀ x ∈ G (f i), x ∈ G 0 → x = a := by
      by_cases ex : ∃ y ∈ G (f i), y ∈ G 0
      · obtain ⟨y,h1,h2⟩ := ex
        exact ⟨y,fun x h3 h4 => u (f i) (fb i hi) 0 hn ne x h3 h4 y h1 h2⟩
      · exact ⟨0,fun x h1 h2 => False.elim (ex ⟨x,h1,h2⟩)⟩
    obtain ⟨a,ha⟩ := one
    have sub : G (f i) ⊆ 0 :: a :: (H i).map f := by
      intro x hx
      by_cases hxL : x ∈ L
      · rcases List.mem_cons.mp hxL with eq | t
        · exact List.mem_cons.mpr (Or.inl eq)
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl
            (ha x hx (List.mem_of_mem_take t)))))
      · have xs := (mem x).mpr ⟨s.bound (f i) (fb i hi) x hx,hxL⟩
        obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp xs
        have fj : f j = x := (fe j hj).trans eq
        have hji := (hmemb i j).mpr ⟨hj,by rw [fj]; exact hx⟩
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨j,hji,fj⟩))
    have le := (s.nodup (f i) (fb i hi)).length_le_of_subset sub
    rw [List.length_cons,List.length_cons,List.length_map] at le
    have := h (f i) (fb i hi)
    omega

theorem shrinkMany {N d m t : Nat} (host : Host N (d+2*t))
    (hN : m ≤ N) (hm : m ≤ t*d) : Host (N-m) d := by
  induction t generalizing N m with
  | zero =>
    rw [Nat.zero_mul] at hm
    have : m = 0 := by omega
    simpa [this] using host
  | succ t ih =>
    rw [Nat.succ_mul] at hm
    rw [Nat.mul_succ] at host
    let j := min m d
    have hj : j ≤ N := by dsimp [j]; omega
    have next : Host (N-j) (d+2*t) := by
      by_cases hz : j = 0
      · rw [hz,Nat.sub_zero]
        obtain ⟨G,s,u,h⟩ := host
        exact ⟨G,s,u,fun x hx => by have := h x hx; omega⟩
      · have sh := shrink (m:=j) host (by omega) hj (by dsimp [j]; omega)
        rwa [show d + (2*t+2) - 2 = d+2*t by omega] at sh
    have last := ih (N:=N-j) (m:=m-j) next (by omega) (by dsimp [j]; omega)
    rwa [show N-j-(m-j) = N-m by dsimp [j]; omega] at last

/-- A square witness at (r+1)^2 gives a witness at every n in the
preceding interval, losing at most five units of square-root saving. -/
theorem interpolate {n r a : Nat} (hr : 3*a+24 ≤ r)
    (lo : r^2 ≤ n) (hi : n < (r+1)^2)
    (bad : ¬ Forces ((r+1)^2+(r+1-a)) ((r+1)^2)) :
    ¬ Forces (n+(r-(a+5))) n := by
  have h : Host ((r+1)^2+(r+1-a)) (r+1-a) := by
    apply (host_iff _ _).mpr
    exact Classical.byContradiction fun e => bad (forces_iff.mpr e)
  let m := (r+1)^2-n+6
  let d := r-(a+5)
  have sq : (r+1)^2 = r^2+2*r+1 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  rw [show r+1-a = d+2*3 by dsimp [d]; omega] at h
  have h' := shrinkMany (m:=m) (t:=3) (d:=d) h
    (by dsimp [m,d]; omega) (by dsimp [m,d]; omega)
  rw [show (r+1)^2+(d+2*3)-m = n+d by dsimp [m,d]; omega] at h'
  exact fun force => forces_iff.mp force ((host_iff _ _).mp h')

/-- Unbounded saving, with floor sqrt(n) encoded by the unique interval
r^2 ≤ n < (r+1)^2. Rounding the square root changes a saving by less than one.
The threshold L allows arbitrarily large centers. -/
def UnboundedSaving : Prop :=
  ∀ a L : Nat, ∃ n r : Nat, L ≤ r ∧ a ≤ r ∧ r^2 ≤ n ∧ n < (r+1)^2 ∧
    Forces (n+(r-a)) n

def SquareSaving : Prop :=
  ∀ a L : Nat, ∃ k : Nat, L ≤ k ∧ a ≤ k ∧ Forces (k^2+(k-a)) (k^2)

theorem unrestricted_iff_squares : UnboundedSaving ↔ SquareSaving := by
  constructor
  · intro h a L
    obtain ⟨n,r,b,_,lo,hi,f⟩ := h (a+5) (L+3*a+24)
    exact ⟨r+1,by omega,by omega,Classical.byContradiction fun bad =>
      interpolate (a:=a) (by omega) lo hi bad f⟩
  · intro h a L
    obtain ⟨k,hk,ha,f⟩ := h a L
    refine ⟨k^2,k,hk,ha,Nat.le_refl _,?_,f⟩
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

#print axioms E552.Unrestricted.shrinkMany
#print axioms E552.Unrestricted.interpolate
#print axioms E552.Unrestricted.unrestricted_iff_squares

/-- An order-only formulation with no reference to graph colorings. -/
def UnboundedDefect : Prop :=
  ∀ a L : Nat, ∃ k : Nat, L ≤ k ∧ a ≤ k ∧ ¬ Host (k^2) (k-a)

private theorem square_step (k : Nat) : (k+1)^2 = k^2+2*k+1 := by
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

theorem squares_iff_defect : SquareSaving ↔ UnboundedDefect := by
  constructor
  · intro h a L
    obtain ⟨k,hk,_,f⟩ := h (a+3) (L+3*a+14)
    refine ⟨k+1,by omega,by omega,?_⟩
    intro g
    let d := k-(a+3)
    let m := (k+1)^2-(k^2+d)
    have sq := square_step k
    rw [show k+1-a = d+2*2 by dsimp [d]; omega] at g
    have g' := shrinkMany (d:=d) (t:=2) (m:=m) g
      (by dsimp [m,d]; omega) (by dsimp [m,d]; omega)
    rw [show (k+1)^2-m = k^2+d by dsimp [m,d]; omega] at g'
    exact forces_iff.mp f ((host_iff _ _).mp g')
  · intro h a L
    obtain ⟨k,hk,_,g⟩ := h (a+2) (L+a+4)
    refine ⟨k,by omega,by omega,forces_iff.mpr ?_⟩
    intro e
    have f := (host_iff _ _).mpr e
    have f' := shrink (m:=k-a) f (by omega) (by omega) (by omega)
    rw [show k^2+(k-a)-(k-a) = k^2 by omega,
        show k-a-2 = k-(a+2) by omega] at f'
    exact g f'

theorem unrestricted_iff_defect : UnboundedSaving ↔ UnboundedDefect :=
  unrestricted_iff_squares.trans squares_iff_defect

/-- The opposite outcome is equivalent to one constant working on all
sufficiently large square orders. -/
theorem bounded_iff_uniform :
    ¬ UnboundedSaving ↔ ∃ a L : Nat, ∀ k : Nat, L ≤ k → Host (k^2) (k-a) := by
  rw [unrestricted_iff_defect]
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    apply bad
    intro a L
    apply Classical.byContradiction
    intro none
    apply no
    refine ⟨a,L+a,?_⟩
    intro k hk
    exact Classical.byContradiction fun f => none ⟨k,by omega,by omega,f⟩
  · rintro ⟨a,L,h⟩ unbd
    obtain ⟨k,hk,_,g⟩ := unbd a L
    exact g (h k hk)

#print axioms E552.Unrestricted.unrestricted_iff_defect
#print axioms E552.Unrestricted.bounded_iff_uniform

end E552.Unrestricted
