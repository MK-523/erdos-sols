import Critical11Setup
namespace Square.Critical
open E552.Gap CharTwoField Quadratic Aff
variable {K : Type} [CharTwoField K] {q c : Nat}


abbrev Axis (M : Plan K q c) := {a : K // a ∈ M.A}
abbrev Strip (M : Plan K q c) := {t : K // t ∈ M.F++M.U}

/-- Keep q−2c complete horizontal affine lines, then add c² ideal points. -/
inductive Vertex (M : Plan K q c) where
  | reg (a : Axis M) (t : K)
  | addPt (t : Strip M)

open Vertex Point Line
variable {M : Plan K q c}

def point : Vertex M → Point K
  | .reg a t => aff t a.val
  | .addPt z => ideal (some z.val)

def label : Vertex M → Line K
  | .reg a t => line (some t) a.val
  | .addPt z => line none z.val

theorem pointInj : Inj (point (M:=M)) := by
  intro v w h
  cases v <;> cases w <;> simp only [point] at h
  · obtain ⟨u,a⟩ := aff.inj h
    rw [u,Subtype.ext a]
  · cases h
  · cases h
  · rw [Subtype.ext (Option.some.inj (ideal.inj h))]

theorem labelInj : Inj (label (M:=M)) := by
  intro v w h
  cases v <;> cases w <;> simp only [label] at h
  · obtain ⟨u,a⟩ := line.inj h
    rw [Option.some.inj u,Subtype.ext a]
  · cases h
  · cases h
  · rw [Subtype.ext (line.inj h).2]

/-- An incidence at nonzero abscissa t gets exchanged for an edge to
the new point at infinity of slope t. On F its partner is the vertex
of abscissa zero. On U its partner has reciprocal abscissa. -/
def edge : Vertex M → Vertex M → Prop
  | .reg a t, .reg b u =>
    a.val+b.val=t*u ∧ (t=0 → u≠0 ∧ u ∉ M.F) ∧
    (u=0 → t≠0 ∧ t ∉ M.F) ∧ (t*u=1 → t ∉ M.U)
  | .addPt z, .reg _ t => z.val=t
  | .reg _ t, .addPt z => z.val=t
  | .addPt _, .addPt _ => False

theorem closed {u t : K} (h : u*t=1) (hu : u ∈ M.U) : t ∈ M.U := by
  have nz : u ≠ 0 := fun e => M.zero (List.mem_append.mpr (.inr (e ▸ hu)))
  have eq : t=u⁻¹ := cancel nz (h.trans (mul_inv u nz).symm)
  exact eq.symm ▸ M.invert u hu

theorem sym (v w : Vertex M) : edge v w → edge w v := by
  cases v with
  | addPt _ => cases w <;> exact id
  | reg a t =>
    cases w with
    | addPt _ => exact id
    | reg b u =>
      rintro ⟨eq,lt,rt,no⟩
      exact ⟨by rw [add_comm,eq,mul_comm],rt,lt,
        fun e h => no ((mul_comm _ _).trans e) (closed e h)⟩

theorem irrel (v : Vertex M) : ¬edge v v := by
  cases v with
  | addPt _ => exact id
  | reg a t =>
    rintro ⟨eq,no,_⟩
    have nz : t ≠ 0 := fun h => (no h).1 h
    rw [add_self] at eq
    exact nz (cancel nz (eq.symm.trans (mul_zero _).symm))

theorem flags (v w : Vertex M) : edge v w → incidence (point v) (label w) := by
  cases v with
  | addPt _ =>
    cases w with
    | addPt _ => exact False.elim
    | reg _ _ => exact fun h => congrArg some h
  | reg a t =>
    cases w with
    | addPt _ => exact fun h => Eq.symm h
    | reg b u =>
      rintro ⟨eq,_⟩
      change u*t+a.val=b.val
      rw [mul_comm,add_comm,←eq,undo]

theorem sizeSubtype {A : Type} (l : List A) (nd : l.Nodup) {n : Nat} (len : l.length=n) :
    Size (fun _ : {a : A // a ∈ l} => True) n := by
  have nl : (l.attach.map Subtype.val).Nodup := by simpa using nd
  exact ⟨l.attach,(List.pairwise_map.mp nl).imp fun h e => h (congrArg Subtype.val e),
    by simpa using len,fun _ => iff_true_intro (List.mem_attach _ _)⟩

theorem axisCount (M : Plan K q c) : Size (fun _ : Axis M => True) (q-2*c) :=
  sizeSubtype _ M.nA M.la

theorem stripCount (M : Plan K q c) : Size (fun _ : Strip M => True) (c^2) :=
  sizeSubtype _ M.nZ M.lz

end Square.Critical
