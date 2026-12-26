import Iso11

namespace E552.Cover
open E552.Network
variable {N d n : Nat} {G H J : Rows} {L : List Rows}

def Valid (N d : Nat) (H : Rows) :=
  Simple N H ∧ UniqueCommon N H ∧ ∀ x, x<N → (H x).length=d

def Covers (N : Nat) (P : Rows → Prop) (L : List Rows) :=
  ∀ H, P H → ∃ R ∈ L, ∃ f, Iso N H R f

def Types (N d : Nat) (L : List Rows) :=
  ∀ H, Valid N d H → ∃ R ∈ L, ∃ f, Iso N H R f

def Sub (N : Nat) (H G : Rows) := ∀ x, x<N → H x ⊆ G x

def Same (N : Nat) (H J : Rows) := ∀ x, x<N → ∀ y, y ∈ H x ↔ y ∈ J x

/-- A list of representatives for all maps on n positions into [0,N). -/
def words (N : Nat) : Nat → List (Nat → Nat)
  | 0 => [fun _ => 0]
  | n+1 => (words N n).flatMap fun f =>
      (List.range N).map fun a i => if i=n then a else f i

theorem words_length (N n : Nat) : (words N n).length=N^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words,List.length_flatMap]
    simp only [List.length_map,List.length_range]
    change ((words N n).map (Function.const (Nat → Nat) N)).sum = _
    rw [List.map_const,List.sum_replicate_nat,ih,Nat.pow_succ]

theorem words_cover (f : Nat → Nat) (bound : ∀ i, i<n → f i<N) :
    ∃ g ∈ words N n, ∀ i, i<n → g i=f i := by
  induction n with
  | zero => exact ⟨fun _ => 0,by simp [words]⟩
  | succ n ih =>
    obtain ⟨g,hg,eq⟩ := ih (fun i hi => bound i (by omega))
    refine ⟨fun i => if i=n then f n else g i,List.mem_flatMap.mpr
      ⟨g,hg,List.mem_map.mpr ⟨f n,List.mem_range.mpr (bound n (by omega)),rfl⟩⟩,?_⟩
    intro i hi
    change (if i=n then f n else g i)=f i
    split
    · subst i; rfl
    · exact eq _ (by omega)

def pull (N : Nat) (R : Rows) (f : Nat → Nat) : Rows :=
  fun x => (List.range N).filter fun y => decide (f y ∈ R (f x))

theorem pull_same {f g : Nat → Nat} {R : Rows} (s : Simple N H) (iso : Iso N H R f)
    (eq : ∀ i, i<N → g i=f i) : Same N H (pull N R g) := by
  intro x hx y
  simp only [pull,List.mem_filter,List.mem_range,decide_eq_true_eq,eq x hx]
  constructor
  · intro h
    have hy := s.bound x hx y h
    rw [eq y hy]
    exact ⟨hy,(iso.2.2.2 x hx y hy).mp h⟩
  · rintro ⟨hy,h⟩
    rw [eq y hy] at h
    exact (iso.2.2.2 x hx y hy).mpr h

theorem transfer (valid : Valid N d H) (sub : Sub N H G)
    (eq : Same N H J) (nd : ∀ x, x<N → (J x).Nodup) :
    Valid N d J ∧ Sub N J G := by
  obtain ⟨s,u,reg⟩ := valid
  have bd (x) (hx : x<N) (y) (h : y ∈ J x) := s.bound x hx y ((eq x hx y).mpr h)
  refine ⟨⟨⟨nd,bd,fun x hx h => s.loopless x hx ((eq x hx x).mpr h),
    fun x hx y h => (eq y (bd x hx y h) x).mp (s.symm x hx y ((eq x hx y).mpr h))⟩,?_,?_⟩,
    fun x hx {_} h => sub x hx ((eq x hx _).mpr h)⟩
  · intro x hx y hy ne a ax ay b bx by'
    exact u x hx y hy ne a ((eq x hx _).mpr ax) ((eq y hy _).mpr ay)
      b ((eq x hx _).mpr bx) ((eq y hy _).mpr by')
  · intro x hx
    have p := (List.perm_ext_iff_of_nodup (s.nodup _ hx) (nd _ hx)).mpr (eq x hx)
    exact p.length_eq.symm.trans (reg x hx)

/-- Expand a cover by isomorphism classes into a list covering all labelled
regular subgraphs of G. Only the entries of the resulting list must be valid. -/
theorem expandIf {P : Rows → Prop} (G : Rows) (d : Nat) (cover : Covers N P L) :
    ∃ S : List Rows, S.length ≤ L.length * N^N ∧
      (∀ J ∈ S, Valid N d J ∧ Sub N J G) ∧
      ∀ H, Valid N d H → Sub N H G → P H → ∃ J ∈ S, Same N H J := by
  classical
  let all := L.flatMap fun R => (words N N).map (pull N R)
  have len : all.length=L.length * N^N := by
    unfold all
    rw [List.length_flatMap]
    simp only [List.length_map,words_length]
    change (L.map (Function.const Rows (N^N))).sum = _
    rw [List.map_const,List.sum_replicate_nat]
  let keep := fun J => decide (Valid N d J ∧ Sub N J G)
  refine ⟨all.filter keep,Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq len),
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2,?_⟩
  intro H valid sub property
  obtain ⟨R,hr,f,iso⟩ := cover H property
  obtain ⟨g,hg,eq⟩ := words_cover f iso.1
  have same := pull_same valid.1 iso eq
  exact ⟨pull N R g,List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨R,hr,List.mem_map.mpr ⟨g,hg,rfl⟩⟩,decide_eq_true (transfer valid sub same
      (fun _ _ => List.filter_sublist.nodup List.nodup_range))⟩,same⟩

theorem expand (G : Rows) (cover : Types N d L) :
    ∃ S : List Rows, S.length ≤ L.length * N^N ∧
      (∀ J ∈ S, Valid N d J ∧ Sub N J G) ∧
      ∀ H, Valid N d H → Sub N H G → ∃ J ∈ S, Same N H J := by
  obtain ⟨S,bound,all,hits⟩ := expandIf (P:=Valid N d) G d cover
  exact ⟨S,bound,all,fun H v sub => hits H v sub v⟩

end E552.Cover
#print axioms E552.Cover.expandIf
#print axioms E552.Cover.expand
