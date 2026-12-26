import Unrestricted

/-!
Precise interpolation of witnesses, using only the matching on the neighbors
of a vertex in a four-cycle-free graph. Independent of field geometry.
-/

namespace E552.Unrestricted

/-- A matching has a union of components of every even size, and of
every size when the underlying list has odd length. -/
theorem matchingSelection (E : Nat → Nat → Prop) (L : List Nat)
    (nd : L.Nodup)
    (sym : ∀ x ∈ L, ∀ y ∈ L, E x y → E y x)
    (ir : ∀ x ∈ L, ¬ E x x)
    (uni : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, E x y → E x z → y = z)
    (m : Nat) (bd : m ≤ L.length) (par : m % 2 = 0 ∨ L.length % 2 = 1) :
    ∃ S : List Nat, S.Nodup ∧ S ⊆ L ∧ S.length = m ∧
      ∀ x ∈ S, ∀ y ∈ L, E x y → y ∈ S := by
  by_cases ex : ∃ x ∈ L, ∃ y ∈ L, E x y
  · obtain ⟨x,hx,y,hy,e⟩ := ex
    have xy : x ≠ y := by rintro rfl; exact ir x hx e
    let R := (L.erase x).erase y
    have hy' := (List.mem_erase_of_ne (Ne.symm xy)).mpr hy
    have nr : R.Nodup := (nd.erase x).erase y
    have sr : R ⊆ L := fun _ h => List.mem_of_mem_erase (List.mem_of_mem_erase h)
    have ox : x ∉ R := fun h => nd.not_mem_erase (List.mem_of_mem_erase h)
    have oy : y ∉ R := (nd.erase x).not_mem_erase
    have rem (z) (hz : z ∈ L) (zx : z ≠ x) (zy : z ≠ y) : z ∈ R :=
      (List.mem_erase_of_ne zy).mpr ((List.mem_erase_of_ne zx).mpr hz)
    have len : R.length + 2 = L.length := by
      have pos : 0 < (L.erase x).length := List.length_pos_of_mem hy'
      dsimp [R]
      rw [List.length_erase_of_mem hy', List.length_erase_of_mem hx]
      rw [List.length_erase_of_mem hx] at pos
      omega
    let k := if 2 ≤ m then m-2 else m
    have bk : k ≤ R.length := by dsimp [k]; split <;> omega
    have pk : k % 2 = 0 ∨ R.length % 2 = 1 := by dsimp [k]; split <;> omega
    obtain ⟨S,nS,sS,lS,cS⟩ := matchingSelection E R nr
      (fun a ha b hb => sym a (sr ha) b (sr hb))
      (fun a ha => ir a (sr ha))
      (fun a ha b hb c hc => uni a (sr ha) b (sr hb) c (sr hc)) k bk pk
    have sL : S ⊆ L := fun _ h => sr (sS h)
    have cl : ∀ a ∈ S, ∀ b ∈ L, E a b → b ∈ S := by
      intro a ha b hb e'
      have e'' := sym a (sL ha) b hb e'
      apply cS a ha b _ e'
      apply rem b hb
      · rintro rfl
        have eq := uni b hb a (sL ha) y hy e'' e
        exact oy (eq ▸ sS ha)
      · rintro rfl
        have eq := uni b hb a (sL ha) x hx e'' (sym x hx b hb e)
        exact ox (eq ▸ sS ha)
    by_cases big : 2 ≤ m
    · refine ⟨x::y::S,?_,?_,?_,?_⟩
      · have nx : x ∉ S := fun h => ox (sS h)
        have ny : y ∉ S := fun h => oy (sS h)
        simp [List.nodup_cons,xy,nx,ny,nS]
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | rfl | ha
        · exact hx
        · exact hy
        · exact sL ha
      · simp only [List.length_cons,lS,k,if_pos big]
        omega
      · intro a ha b hb e'
        simp only [List.mem_cons] at ha ⊢
        rcases ha with h | h | ha
        · subst a
          exact Or.inr (Or.inl (uni x hx b hb y hy e' e))
        · subst a
          exact Or.inl (uni y hy b hb x hx e' (sym x hx y hy e))
        · exact Or.inr (Or.inr (cl a ha b hb e'))
    · exact ⟨S,nS,sL,by simpa [k,big] using lS,cl⟩
  · refine ⟨L.take m,(List.take_sublist _ _).nodup nd,
      fun _ h => List.mem_of_mem_take h, by simp [Nat.min_eq_left bd],?_⟩
    exact fun a ha b hb e => False.elim (ex ⟨a,List.mem_of_mem_take ha,b,hb,e⟩)
termination_by L.length
decreasing_by
  change R.length < L.length
  omega

private theorem retainedVertices {N : Nat} (L : List Nat) (nd : L.Nodup)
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


theorem deleteClosed {N d : Nat} {G : Rows} (s : Simple N G) (u : UniqueCommon N G)
    (h : ∀ x, x < N → d ≤ (G x).length) (L : List Nat)
    (nd : L.Nodup) (bd : ∀ x ∈ L, x < N)
    (one : ∀ x, x < N → x ∉ L →
      ∀ y ∈ G x, y ∈ L → ∀ z ∈ G x, z ∈ L → y = z) :
    Host (N-L.length) (d-1) := by
  obtain ⟨S,sz,ns,mem⟩ := retainedVertices L nd bd
  have sl : N-L.length = S.length := by omega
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
    have small : ∃ a, ∀ x ∈ G (f i), x ∈ L → x = a := by
      by_cases ex : ∃ y ∈ G (f i), y ∈ L
      · obtain ⟨y,h1,h2⟩ := ex
        exact ⟨y,fun x h3 h4 => one (f i) (fb i hi) ((mem _).mp (fs i hi)).2 x h3 h4 y h1 h2⟩
      · exact ⟨0,fun x h1 h2 => False.elim (ex ⟨x,h1,h2⟩)⟩
    obtain ⟨a,ha⟩ := small
    have sub : G (f i) ⊆ a :: (H i).map f := by
      intro x hx
      by_cases hxL : x ∈ L
      · exact List.mem_cons.mpr (Or.inl (ha x hx hxL))
      · have xs := (mem x).mpr ⟨s.bound (f i) (fb i hi) x hx,hxL⟩
        obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp xs
        have fj : f j = x := (fe j hj).trans eq
        have hji := (hmemb i j).mpr ⟨hj,by rw [fj]; exact hx⟩
        exact List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨j,hji,fj⟩)
    have le := (s.nodup (f i) (fb i hi)).length_le_of_subset sub
    rw [List.length_cons,List.length_map] at le
    have := h (f i) (fb i hi)
    omega


theorem sharpStep {N d m : Nat} (host : Host N d) (hm : m ≤ N)
    (bd : m ≤ d+1) (par : m = 0 ∨ m%2 = 1 ∨ d%2 = 1) :
    Host (N-m) (d-1) := by
  obtain ⟨G,s,u,h⟩ := host
  by_cases zero : m = 0
  · rw [zero,Nat.sub_zero]
    exact ⟨G,s,u,fun x hx => by have := h x hx; omega⟩
  by_cases more : ∀ x, x < N → d+1 ≤ (G x).length
  · have sh := shrink (N:=N) (m:=m) (d:=d+1) ⟨G,s,u,more⟩ (by omega) hm (by omega)
    rwa [show d+1-2 = d-1 by omega] at sh
  have ex : ∃ c, c < N ∧ (G c).length = d := by
    apply Classical.byContradiction
    intro no
    apply more
    intro x hx
    have ne : (G x).length ≠ d := fun eq => no ⟨x,hx,eq⟩
    have := h x hx
    omega
  obtain ⟨c,hc,dc⟩ := ex
  have bx := s.bound c hc
  obtain ⟨S,nd,sub,len,cl⟩ :=
    matchingSelection (fun x y => y ∈ G x) (G c) (s.nodup c hc)
      (fun x hx y _ hy => s.symm x (bx _ hx) y hy)
      (fun x hx => s.loopless x (bx _ hx))
      (fun x hx y hy z hz ey ez =>
        u c hc x (bx _ hx) (fun eq => s.loopless c hc (eq.symm ▸ hx))
          y hy ey z hz ez)
      (m-1) (by omega) (by omega)
  have ndL : (c::S).Nodup :=
    List.nodup_cons.mpr ⟨fun e => s.loopless c hc (sub e),nd⟩
  have bL : ∀ x ∈ c::S, x < N := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | r
    · exact hc
    · exact bx x (sub r)
  rw [show m = (c::S).length by rw [List.length_cons]; omega]
  apply deleteClosed s u h _ ndL bL
  intro x hx stay y hy hyL z hz hzL
  have xs : x ∉ S := fun a => stay (List.mem_cons_of_mem _ a)
  have ne : c ≠ x := fun eq => stay (List.mem_cons.mpr (Or.inl eq.symm))
  have no (a) (ha : a ∈ G x) (hs : a ∈ S) (cx : c ∈ G x) : False :=
    xs (cl a hs x (s.symm x hx c cx) (s.symm x hx a ha))
  rcases List.mem_cons.mp hyL with ey | sy <;> rcases List.mem_cons.mp hzL with ez | sz
  · exact ey.trans ez.symm
  · subst y
    exact False.elim (no z hz sz hy)
  · subst z
    exact False.elim (no y hy sy hz)
  · exact u c hc x hx ne y (sub sy) hy z (sub sz) hz

theorem sharpTwo {N d m : Nat} (host : Host N d) (hd : 2 ≤ d)
    (hm : m ≤ N) (bd : m ≤ 2*d+1) : Host (N-m) (d-2) := by
  have choices : ∃ i, i ≤ m ∧ i ≤ d+1 ∧ m-i ≤ d ∧
      (i = 0 ∨ i%2 = 1 ∨ d%2 = 1) ∧ (m-i = 0 ∨ (m-i)%2 = 1 ∨ (d-1)%2 = 1) := by
    by_cases a : d%2 = 0
    · by_cases b : m ≤ d
      · exact ⟨0,by omega⟩
      · exact ⟨d+1,by omega⟩
    · by_cases b : m ≤ d+1
      · exact ⟨m,by omega⟩
      · exact ⟨m-d,by omega⟩
  obtain ⟨i,im,id,mi,p,q⟩ := choices
  have h1 := sharpStep (m:=i) host (by omega) id p
  have h2 := sharpStep (m:=m-i) h1 (by omega) (by omega) q
  rwa [show N-i-(m-i)=N-m by omega, show d-1-1=d-2 by omega] at h2

/-- Full deletion interval for t rounds.  Its upper end is
(d+1) + d + ... + (d+2-t). -/
theorem sharpMany {N d m t : Nat} (host : Host N d) (ht : 2 ≤ t) (hd : t ≤ d)
    (hm : m ≤ N) (bd : 2*m+t*(t-1) ≤ 2*t*(d+1)) :
    Host (N-m) (d-t) := by
  induction t generalizing N d m with
  | zero => omega
  | succ t ih =>
    by_cases b : t = 1
    · subst t
      exact sharpTwo host hd hm (by omega)
    by_cases lo : m ≤ 2*d+1
    · obtain ⟨G,s,u,h⟩ := sharpTwo host (by omega) hm lo
      exact ⟨G,s,u,fun x hx => by have := h x hx; omega⟩
    have parity : d+1 = 0 ∨ (d+1)%2 = 1 ∨ d%2 = 1 := by omega
    have h1 := sharpStep (m:=d+1) host (by omega) (by omega) parity
    have bd' : 2*(m-(d+1))+t*(t-1) ≤ 2*t*(d-1+1) := by
      rw [Nat.succ_sub_one,Nat.succ_mul t t, Nat.mul_succ 2 t,
          Nat.add_mul (2*t) 2 (d+1), Nat.mul_succ (2*t), Nat.mul_succ 2 d] at bd
      rw [show d-1+1=d by omega]
      have eq : t*t = t*(t-1)+t := by
        rw [← Nat.mul_succ,show (t-1).succ=t by omega]
      omega
    have h2 := ih h1 (by omega) (by omega) (by omega) bd'
    rwa [show N-(d+1)-(m-(d+1))=N-m by omega,show d-1-t=d-t.succ by omega] at h2

/-- A Ramsey transfer in the contrapositive direction.
It can be used with variable thresholds and variable deletion counts. -/
theorem forceTransfer {s n d t : Nat} (lo : s ≤ n)
    (ht : 2 ≤ t) (hd : t ≤ d)
    (cap : 2*(n-s)+t*(t-1) ≤ 2*t*d)
    (f : Forces (s+(d-t)) s) : Forces (n+d) n := by
  apply forces_iff.mpr
  intro bad
  have h := (host_iff _ _).mpr bad
  have q := sharpMany (m:=n-s+t) h ht hd (by omega) (by
    rw [Nat.mul_succ]
    omega)
  rw [show n+d-(n-s+t) = s+(d-t) by omega] at q
  exact forces_iff.mp f ((host_iff _ _).mp q)

private theorem sqSum (k j : Nat) : (k+j)^2 = k^2+2*j*k+j^2 := by
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  rw [Nat.mul_comm k j, Nat.two_mul]
  omega

/-- A square forcing statement with loss j+1 controls the entire
interval through the j-th subsequent square. -/
theorem squareSpan {k j n a : Nat} (hj : 1 ≤ j)
    (hk : j^2 + (2*j+1)*a ≤ k) (ha : a+j+1 ≤ k)
    (lo : k^2 ≤ n) (hi : n ≤ (k+j)^2)
    (f : Forces (k^2+(k-(a+j+1))) (k^2)) :
    Forces (n+(k+j-a)) n := by
  apply forceTransfer (s:=k^2) (t:=2*j+1) lo (by omega) (by omega) _
  · rwa [show k+j-a-(2*j+1)=k-(a+j+1) by omega]
  · rw [sqSum] at hi
    have e : (2*j+1)*(k+j-a) + (2*j+1)*a =
        2*j*k+k+(2*j+1)*j := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : a ≤ k+j),
        Nat.mul_add, Nat.add_mul (2*j) 1 k,Nat.one_mul]
    rw [Nat.succ_sub_one, Nat.mul_left_comm (2*j+1) 2 j, Nat.mul_assoc 2 (2*j+1)]
    omega

theorem uniformSpan {k j n b : Nat} (hj : 1 ≤ j)
    (hk : j^2 + (2*j+1)*(b+j) ≤ k) (ha : b+2*j+1 ≤ k)
    (lo : k^2 ≤ n) (hi : n ≤ (k+j)^2)
    (f : Forces (k^2+(k-(b+2*j+1))) (k^2)) :
    Forces (n+(k-b)) n := by
  rw [show b+2*j+1=b+j+j+1 by omega] at f
  have g := squareSpan hj hk (by omega) lo hi f
  rwa [show k+j-(b+j)=k-b by omega] at g

def BlockSaving : Prop :=
  ∀ b j L : Nat, 1 ≤ j → ∃ k : Nat, L ≤ k ∧ b ≤ k ∧
    ∀ n, k^2 ≤ n → n ≤ (k+j)^2 → Forces (n+(k-b)) n

theorem unrestricted_iff_blocks : UnboundedSaving ↔ BlockSaving := by
  rw [unrestricted_iff_squares]
  constructor
  · intro h b j L hj
    obtain ⟨k,hk,hb,f⟩ := h (b+2*j+1) (L+j^2+(2*j+1)*(b+j))
    exact ⟨k,by omega,by omega,fun _ lo hi => uniformSpan hj (by omega) hb lo hi f⟩
  · intro h b L
    obtain ⟨k,hk,hb,f⟩ := h b 1 L (by decide)
    exact ⟨k,hk,hb,f _ (Nat.le_refl _) (by rw [sqSum]; omega)⟩

#print axioms matchingSelection
#print axioms deleteClosed
#print axioms sharpStep
#print axioms sharpTwo
#print axioms sharpMany
#print axioms forceTransfer
#print axioms squareSpan
#print axioms uniformSpan
#print axioms unrestricted_iff_blocks
end E552.Unrestricted

