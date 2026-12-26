import NetworkUpper

namespace E552.Network
open E552.Defect

variable {N g d p x y z i : Nat} {G H : Rows} {C : List Nat}

/-- Targets reached from every row of C in the directed network. -/
def common_targets (N : Nat) (G H : Rows) (C : List Nat) :=
  (V N).filter fun v => C.all fun w => decide (v ∈ L N G H w)

theorem mem_common_targets :
    z ∈ common_targets N G H C ↔ z<N ∧ ∀ x ∈ C, z ∈ L N G H x := by
  simp [common_targets,V]

/-- A row without a deleted edge to i reaches at most p vertices of G(i).
Each of its p intermediate vertices shares at most one neighbor with i. -/
private theorem part_upper {W : List Nat} (s : Simple N G) (u : UniqueCommon N G)
    (ib : i<N) (yb : y<N) (miss : i ∉ Pres.Minus G H y)
    (nw : W.Nodup) (sw : W ⊆ L N G H y) :
    hits G W i ≤ (Pres.Minus G H y).length := by
  let Z := W.filter fun v => decide (v ∈ G i)
  have nz : Z.Nodup := List.filter_sublist.nodup nw
  have sz : Z ⊆ G i := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have bz : Valid N Z := fun _ h => s.bound i ib _ (sz h)
  have bp : Valid N (Pres.Minus G H y) :=
    fun j hj => s.bound y yb j (Pres.minus_mem.mp hj).1
  calc
    hits G W i = S Z (fun _ => 1) := by rw [S_const,Nat.mul_one]; rfl
    _ ≤ S Z (hits G (Pres.Minus G H y)) := by
      refine S_le fun v hv => ?_
      exact hit_pos.mpr (mem_L.mp (sw (List.mem_filter.mp hv).1)).2.2
    _ = S (Pres.Minus G H y) (hits G Z) := hits_swap s bz bp
    _ ≤ S (Pres.Minus G H y) (fun _ => 1) := by
      refine S_le fun j hj => ?_
      have sub : Z.filter (fun v => decide (v ∈ G j)) ⊆
          (G i).filter (fun v => decide (v ∈ G j)) := fun v hv =>
        List.mem_filter.mpr ⟨sz (List.mem_filter.mp hv).1,(List.mem_filter.mp hv).2⟩
      exact Nat.le_trans ((List.filter_sublist.nodup nz).length_le_of_subset sub)
        (common_le_one s u ib (bp j hj) (fun eq => miss (eq.symm ▸ hj)))
    _ = _ := by rw [S_const,Nat.mul_one]

/-- A nonempty collection with no common deleted neighbor has at most p²
common targets. No bound on the number of rows is needed for this direction. -/
theorem common_upper (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (sh : Simple N H)
    (sub : ∀ x, x<N → H x ⊆ G x) (reg : ∀ x, x<N → (H x).length=d)
    (loss : g=d+p) (bc : Valid N C) (pos : 0<C.length)
    (miss : ¬ ∃ i, ∀ x ∈ C, i ∈ Pres.Minus G H x) :
    (common_targets N G H C).length ≤ p*p := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil C (List.ne_nil_of_length_pos pos)
  let P := Pres.Minus G H
  let W := common_targets N G H C
  have nw : W.Nodup := List.filter_sublist.nodup List.nodup_range
  have bw : Valid N W := fun _ h => (mem_common_targets.mp h).1
  have each (y) (hy : y ∈ C) : W ⊆ L N G H y :=
    fun v hv => (mem_common_targets.mp hv).2 y hy
  obtain ⟨sp,lp⟩ := Pres.minus s sh sub
  have len (y) (hy : y ∈ C) : (P y).length=p := by
    have l := lp y (bc y hy)
    rw [reg _ (bc y hy),deg _ (bc y hy)] at l
    unfold P
    omega
  have upper (i) (hi : i ∈ P x) : hits G W i ≤ p := by
    have out : ∃ y ∈ C, i ∉ P y := by
      apply Classical.byContradiction
      exact fun no => miss ⟨i,fun y hy => Classical.byContradiction fun e => no ⟨y,hy,e⟩⟩
    obtain ⟨y,hy,m⟩ := out
    rw [← len y hy]
    exact part_upper s u (sp.bound x (bc x hx) i hi) (bc y hy) m nw (each y hy)
  calc
    W.length = S W (fun _ => 1) := by rw [S_const,Nat.mul_one]
    _ ≤ S W (hits G (P x)) :=
      S_le fun v hv => hit_pos.mpr (mem_L.mp (each x hx hv)).2.2
    _ = S (P x) (hits G W) := hits_swap s bw (sp.bound x (bc x hx))
    _ ≤ S (P x) (fun _ => p) := S_le upper
    _ = p*p := by rw [S_const,len x hx]

/-- All neighbors of a common deleted neighbor outside C are common targets. -/
theorem common_lower (s : Simple N G) (deg : ∀ x, x<N → (G x).length=g)
    (bc : Valid N C) (pos : 0<C.length)
    (shared : ∃ i, ∀ x ∈ C, i ∈ Pres.Minus G H x) :
    g ≤ C.length + (common_targets N G H C).length := by
  obtain ⟨i,hi⟩ := shared
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil C (List.ne_nil_of_length_pos pos)
  have ib := s.bound x (bc x hx) i (Pres.minus_mem.mp (hi x hx)).1
  have sub : G i ⊆ C ++ common_targets N G H C := by
    intro v hv
    by_cases vc : v ∈ C
    · exact List.mem_append.mpr (.inl vc)
    have vb := s.bound i ib v hv
    refine List.mem_append.mpr (.inr (mem_common_targets.mpr ⟨vb,?_⟩))
    intro y hy
    exact mem_L.mpr ⟨vb,fun e => vc (e ▸ hy),i,hi y hy,s.symm i ib v hv⟩
  have e := (s.nodup i ib).length_le_of_subset sub
  rwa [deg _ ib,List.length_append] at e

theorem large_common_iff (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (sh : Simple N H)
    (sub : ∀ x, x<N → H x ⊆ G x) (reg : ∀ x, x<N → (H x).length=d)
    (loss : g=d+p) (bc : Valid N C) (pos : 0<C.length) (large : p*p+C.length < g) :
    p*p < (common_targets N G H C).length ↔
      ∃ i, ∀ x ∈ C, i ∈ Pres.Minus G H x := by
  constructor
  · intro h
    exact Classical.byContradiction fun no => Nat.not_le_of_gt h
      (common_upper s u deg sh sub reg loss bc pos no)
  · intro h
    have := common_lower s deg bc pos h
    omega

def triple (N : Nat) (G H : Rows) (x y z : Nat) :=
  (common_targets N G H [x,y,z]).length

/-- Repetitions are harmless, so the same test also applies to pairs. -/
theorem large_triple_iff (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (sh : Simple N H)
    (sub : ∀ x, x<N → H x ⊆ G x) (reg : ∀ x, x<N → (H x).length=d)
    (loss : g=d+p) (xb : x<N) (yb : y<N) (zb : z<N) (large : p*p+4≤g) :
    p*p < triple N G H x y z ↔
      ∃ i, i ∈ Pres.Minus G H x ∧ i ∈ Pres.Minus G H y ∧ i ∈ Pres.Minus G H z := by
  have bc : Valid N [x,y,z] := by simp [Valid,xb,yb,zb]
  simpa [triple] using large_common_iff s u deg sh sub reg loss bc (by simp)
    (by simp; omega)

/-- The deleted row indexed by the common neighbor of a reciprocal pair,
described using the directed network alone. -/
def recovered (N p : Nat) (G H : Rows) (x y : Nat) :=
  (V N).filter fun z => decide (p*p < triple N G H x y z)

/-- An approximation to the corresponding row of the original graph. -/
def envelope (N : Nat) (G H : Rows) (x y : Nat) :=
  x::y::both N G H x y

/-- For a fixed pair, the triple test recovers its deleted row exactly
up to ordering. At most (p−1)² extra vertices enter the original-row
approximation. -/
theorem recover_pair (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (sh : Simple N H)
    (sub : ∀ x, x<N → H x ⊆ G x) (reg : ∀ x, x<N → (H x).length=d)
    (loss : g=d+p) (xb : x<N) (yb : y<N) (ne : x ≠ y) (large : p*p+4≤g)
    (ix : i ∈ Pres.Minus G H x) (iy : i ∈ Pres.Minus G H y) :
    (Pres.Minus G H i).Perm (recovered N p G H x y) ∧
    G i ⊆ envelope N G H x y ∧ (envelope N G H x y).length ≤ g + (p-1)^2 := by
  obtain ⟨sp,lp⟩ := Pres.minus s sh sub
  have ib := sp.bound x xb i ix
  have recp := (reciprocal_iff (H:=H) u xb yb).mpr ⟨ne,i,ix,iy⟩
  refine ⟨?_,?_,?_⟩
  · refine (List.perm_ext_iff_of_nodup (sp.nodup i ib)
      (List.filter_sublist.nodup List.nodup_range)).mpr ?_
    intro z
    rw [List.mem_filter,decide_eq_true_eq,List.mem_range]
    constructor
    · intro zi
      have zb := sp.bound i ib z zi
      exact ⟨zb,(large_triple_iff s u deg sh sub reg loss xb yb zb large).mpr
        ⟨i,ix,iy,sp.symm i ib z zi⟩⟩
    · rintro ⟨zb,h⟩
      obtain ⟨j,jx,jy,jz⟩ :=
        (large_triple_iff s u deg sh sub reg loss xb yb zb large).mp h
      have e := u x xb y yb ne j (Pres.minus_mem.mp jx).1 (Pres.minus_mem.mp jy).1
        i (Pres.minus_mem.mp ix).1 (Pres.minus_mem.mp iy).1
      exact sp.symm z zb i (e ▸ jz)
  · intro z hz
    have zb := s.bound i ib z hz
    have iz := s.symm i ib z hz
    by_cases xz : x=z
    · subst z; simp [envelope]
    by_cases yz : y=z
    · subst z; simp [envelope]
    have t : z ∈ both N G H x y := List.mem_filter.mpr
      ⟨mem_L.mpr ⟨zb,xz,i,ix,iz⟩,decide_eq_true (mem_L.mpr ⟨zb,yz,i,iy,iz⟩)⟩
    simp [envelope,t]
  · have b := upper_sharp s u deg sh sub reg loss xb yb ne
    rw [if_pos recp,if_pos recp,overlap] at b
    have pos := List.length_pos_of_mem ix
    have l := lp x xb
    rw [deg _ xb,reg _ xb] at l
    have sq : p*p = (p-1)^2 + p+p-1 := by
      have h := congrArg (fun t => t*t) (show p=(p-1)+1 by omega)
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at h
      rw [Nat.pow_two]
      omega
    rw [envelope,List.length_cons,List.length_cons]
    omega

/-- Every deleted row is recoverable from at least one reciprocal pair
when the deleted degree is at least two. -/
theorem recover_row (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (sh : Simple N H)
    (sub : ∀ x, x<N → H x ⊆ G x) (reg : ∀ x, x<N → (H x).length=d)
    (loss : g=d+p) (large : p*p+4≤g) (two : 2≤p) (ib : i<N) :
    ∃ x y, x<N ∧ y<N ∧ x ≠ y ∧ y ∈ L N G H x ∧ x ∈ L N G H y ∧
      (Pres.Minus G H i).Perm (recovered N p G H x y) ∧
      G i ⊆ envelope N G H x y ∧ (envelope N G H x y).length ≤ g+(p-1)^2 := by
  obtain ⟨sp,lp⟩ := Pres.minus s sh sub
  have l := lp i ib
  rw [reg i ib,deg i ib] at l
  have nd := sp.nodup i ib
  have pair : ∃ x ∈ Pres.Minus G H i, ∃ y ∈ Pres.Minus G H i, x ≠ y := by
    cases e : Pres.Minus G H i with
    | nil => simp [e] at l; omega
    | cons x r =>
      rw [e,List.nodup_cons] at nd
      rw [e,List.length_cons] at l
      obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil r (List.ne_nil_of_length_pos (by omega))
      exact ⟨x,by simp,y,List.mem_cons_of_mem _ hy,fun h => nd.1 (h.symm ▸ hy)⟩
  obtain ⟨x,hx,y,hy,ne⟩ := pair
  have xb := sp.bound i ib x hx
  have yb := sp.bound i ib y hy
  have ix := sp.symm i ib x hx
  have iy := sp.symm i ib y hy
  have r := (reciprocal_iff (H:=H) u xb yb).mpr ⟨ne,i,ix,iy⟩
  exact ⟨x,y,xb,yb,ne,r.1,r.2,recover_pair s u deg sh sub reg loss xb yb ne large ix iy⟩

end E552.Network
