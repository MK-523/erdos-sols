import Critical11Realizes
import Geom11Graph
namespace Square.Critical
open E552.Gap CharTwoField Quadratic Aff
variable {K : Type} [CharTwoField K] {q c : Nat}

open Vertex
variable {M : Plan K q c}

open CharTwoField Quadratic Square.Geom Square.Fault Classical

def induced (v w : Vertex M) : Prop := incidence (point v) (label w)

theorem rawZero (e : Elements K q) (a : Axis M) :
    Size (induced (reg a 0)) q := by
  apply parametrized (fieldCount e) (reg a) (fun _ _ h => (reg.inj h).2)
  intro y
  cases y with
  | reg b t =>
    simp only [induced,point,label,incidence,intercept,mul_zero,zero_add]
    exact ⟨fun h => ⟨t,by rw [Subtype.ext h]⟩,
      fun ⟨_,h⟩ => congrArg Subtype.val (reg.inj h).1⟩
  | addPt z =>
    have nz : 0 ≠ z.val := fun h => M.zero (h.symm ▸ z.property)
    simp [induced,point,label,incidence,intercept,nz]

theorem rawExtra (a : Axis M) (t : K) (nz : t ≠ 0) :
    Size (induced (reg a t)) (q-2*c + if t ∈ M.F++M.U then 1 else 0) := by
  let f := fun b : Axis M => reg b (t⁻¹*(a.val+b.val))
  have inj : Inj f := fun _ _ h => (reg.inj h).1
  obtain ⟨L,nd,len,mem⟩ := (axisCount M).range inj
  have base (b : Axis M) (u : K) : reg b u ∈ L ↔ induced (reg a t) (reg b u) := by
    rw [mem]
    change (∃ x, f x=reg b u) ↔ u*t + a.val = b.val
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨rfl,rfl⟩ := reg.inj h
      rw [mul_comm _ t,←mul_assoc,mul_inv t nz,one_mul,add_comm,undo]
    · intro h
      refine ⟨b,congrArg (reg b) (cancel nz ?_)⟩
      rw [←mul_assoc,mul_inv _ nz,one_mul,←h,add_comm (u*t),undo,mul_comm]
  have fresh (z : Strip M) : addPt z ∉ L := by
    intro h
    obtain ⟨b,hb⟩ := (mem _).mp h
    cases hb
  by_cases here : t ∈ M.F++M.U
  · rw [if_pos here]
    refine ⟨addPt ⟨t,here⟩::L,List.nodup_cons.mpr ⟨fresh _,nd⟩,by simp [len],?_⟩
    intro v
    cases v with
    | reg b u => simpa using base b u
    | addPt z =>
      rw [List.mem_cons,or_iff_left (fresh _)]
      change _ ↔ t=z.val
      exact ⟨fun h => (congrArg Subtype.val (addPt.inj h)).symm,
        fun h => congrArg addPt (Subtype.ext h.symm)⟩
  · rw [if_neg here,Nat.add_zero]
    refine ⟨L,nd,len,?_⟩
    intro v
    cases v with
    | reg b u => exact base b u
    | addPt z =>
      change _ ↔ t=z.val
      exact iff_of_false (fresh z) (fun h => here (h.symm ▸ z.property))

def layer (M : Plan K q c) (p : K → Prop) : Vertex M → Prop
  | .reg _ t => p t
  | .addPt _ => False

theorem layerSize {p : K → Prop} {n : Nat} (M : Plan K q c) (s : Size p n) :
    Size (layer M p) ((q-2*c)*n) := by
  obtain ⟨A,na,la,ma⟩ := axisCount M
  obtain ⟨T,nt,lt,mt⟩ := s
  let row := fun a : Axis M => T.map (reg a)
  have mem (a : Axis M) (v : Vertex M) : v ∈ row a ↔ ∃ t, p t ∧ reg a t=v := by
    simp [row,mt]
  have nd : (A.flatMap row).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · exact fun a _ => List.pairwise_map.mpr (nt.imp fun ne h => ne (reg.inj h).2)
    · apply na.imp
      intro a b ne v hv w hw eq
      obtain ⟨t,_,rfl⟩ := (mem _ _).mp hv
      obtain ⟨u,_,rfl⟩ := (mem _ _).mp hw
      exact ne (reg.inj eq).1
  refine ⟨A.flatMap row,nd,?_,?_⟩
  · rw [List.length_flatMap]
    have eq : (fun a => (row a).length)=Function.const (Axis M) n := by
      funext a; simp [row,lt]
    rw [eq,List.map_const,List.sum_replicate_nat,la]
  · intro v
    cases v <;> simp [mem,ma,layer]

theorem rawSize (e : Elements K q) (cp : 0<c) (room : c^2+1≤q) (v : Vertex M) :
    Size (induced v) (q-2*c + ((if layer M (· = 0) v then 2*c else 0) +
      (if layer M (· ∈ M.F++M.U) v then 1 else 0))) := by
  have h := twoC M cp room
  cases v with
  | reg a t =>
    by_cases nz : t=0
    · subst t
      simpa [layer,M.zero,Nat.sub_add_cancel h] using rawZero e a
    · simpa [layer,nz] using rawExtra a t nz
  | addPt z =>
    have eq : induced (addPt z)=edge (addPt z) := by
      funext v
      cases v <;> simp [induced,point,label,incidence,edge]
    rw [eq]
    simpa [layer] using degreeIdeal z

end Square.Critical
