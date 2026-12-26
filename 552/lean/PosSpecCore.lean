import Defect

namespace E552.PosSpec
open E552.Defect

variable {n d : Nat} {G : Rows}

def Z (L : List Nat) (f : Nat → Int) : Int := (L.map f).sum
def A (G : Rows) (f : Nat → Int) (x : Nat) := Z (G x) f
def norm (n : Nat) (f : Nat → Int) := Z (V n) (fun x => f x * f x)

theorem zcons (x : Nat) (L : List Nat) (f : Nat → Int) :
    Z (x::L) f = f x + Z L f := by simp [Z]

theorem zconst (L : List Nat) (c : Int) :
    Z L (fun _ => c) = (L.length : Int)*c := by
  induction L with
  | nil => simp [Z]
  | cons x L ih =>
    rw [zcons,ih,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

theorem zadd (L : List Nat) (f h : Nat → Int) :
    Z L (fun x => f x + h x) = Z L f + Z L h := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [zcons,ih,zcons,zcons]; omega

theorem zmul (L : List Nat) (c : Int) (f : Nat → Int) :
    Z L (fun x => c * f x) = c * Z L f := by
  induction L with
  | nil => simp [Z]
  | cons x L ih => rw [zcons,ih,zcons,Int.mul_add]

theorem zmulR (L : List Nat) (c : Int) (f : Nat → Int) :
    Z L (fun x => f x * c) = Z L f * c := by
  induction L with
  | nil => simp [Z]
  | cons x L ih => rw [zcons,ih,zcons,Int.add_mul]

theorem zle {L : List Nat} {f h : Nat → Int} (p : ∀ x ∈ L, f x ≤ h x) :
    Z L f ≤ Z L h := by
  induction L with
  | nil => exact Int.le_refl _
  | cons a L ih =>
    rw [List.forall_mem_cons] at p
    rw [zcons,zcons]
    exact Int.add_le_add p.1 (ih p.2)

theorem zeq {L : List Nat} {f h : Nat → Int} (p : ∀ x ∈ L, f x = h x) :
    Z L f = Z L h :=
  Int.le_antisymm (zle fun x hx => Int.le_of_eq (p x hx))
    (zle fun x hx => Int.le_of_eq (p x hx).symm)

theorem zswap (L D : List Nat) (f : Nat → Nat → Int) :
    Z L (fun x => Z D (f x)) = Z D (fun y => Z L (fun x => f x y)) := by
  induction L with
  | nil => simp only [show ∀ g, Z [] g = 0 from fun _ => rfl, zconst, Int.mul_zero]
  | cons a L ih => simp only [zcons,ih,zadd]

theorem zcast (L : List Nat) (f : Nat → Nat) :
    Z L (fun x => (f x : Int)) = (S L f : Int) := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [zcons,ih,S_cons,Int.natCast_add]

theorem zsub {L D : List Nat} (nd : L.Nodup) (dd : D.Nodup)
    (sub : L ⊆ D) (f : Nat → Int) :
    Z L f = Z D (fun y => if y ∈ L then f y else 0) := by
  let g := fun y => (f y).toNat
  let h := fun y => (-f y).toNat
  have dec (y) : f y = (g y : Int) + (-1)*(h y : Int) := by
    unfold g h
    omega
  calc
    _ = Z L (fun y => (g y : Int) + (-1)*(h y : Int)) := zeq fun y _ => dec y
    _ = _ := by
      rw [zadd,zmul,zcast,zcast,S_sub nd dd sub,S_sub nd dd sub,← zcast,← zcast,
        ← zmul,← zadd]
      refine zeq fun y _ => ?_
      by_cases e : y ∈ L
      · simp only [if_pos e]
        exact (dec y).symm
      · simp [e]

theorem zrow (s : Simple n G) {x : Nat} (hx : x<n) (f : Nat → Int) :
    Z (G x) f = Z (V n) (fun y => if y ∈ G x then f y else 0) :=
  zsub (s.nodup _ hx) List.nodup_range (fun _ hy =>
    List.mem_range.mpr (s.bound _ hx _ hy)) f

theorem adjoint (s : Simple n G) (f h : Nat → Int) :
    Z (V n) (fun x => A G f x * h x) = Z (V n) (fun x => f x * A G h x) := by
  let L := V n
  let F := fun x y => if y ∈ G x then f y * h x else 0
  calc
    _ = Z L (fun x => Z L (F x)) := by
      refine zeq fun x hx => ?_
      unfold A
      rw [← zmulR,zrow s (List.mem_range.mp hx)]
    _ = Z L (fun y => Z L (fun x => F x y)) := zswap L L F
    _ = _ := by
      refine zeq fun y hy => ?_
      unfold A
      rw [← zmul,zrow s (List.mem_range.mp hy)]
      refine zeq fun x hx => ?_
      have e : y ∈ G x ↔ x ∈ G y :=
        ⟨s.symm x (List.mem_range.mp hx) y, s.symm y (List.mem_range.mp hy) x⟩
      simp only [F,e]

theorem mass (s : Simple n G) (deg : ∀ x, x<n → (G x).length = d)
    (f : Nat → Int) : Z (V n) (A G f) = (d : Int) * Z (V n) f := by
  have one := adjoint s f (fun _ => 1)
  simp only [Int.mul_one,A,zconst] at one
  rw [Int.mul_comm,← zmulR]
  apply Eq.trans one
  exact zeq fun x hx => by rw [deg x (List.mem_range.mp hx)]

theorem square_nonnegative (z : Int) : 0 ≤ z*z := by
  rw [← Int.natAbs_mul_self]
  omega

theorem twice (s : Simple n G) {x : Nat} (hx : x < n) (f : Nat → Int) :
    A G (A G f) x = Z (V n) (fun y => (hits G (G x) y : Int) * f y) := by
  let F := fun z y => if z ∈ G y then f y else 0
  calc
    _ = Z (G x) (fun z => Z (V n) (F z)) := by
      refine zeq fun z hz => ?_
      unfold A
      have zb := s.bound x hx z hz
      rw [zrow s zb]
      refine zeq fun y hy => ?_
      have e : y ∈ G z ↔ z ∈ G y :=
        ⟨s.symm z zb y, s.symm y (List.mem_range.mp hy) z⟩
      simp only [F,e]
    _ = Z (V n) (fun y => Z (G x) (fun z => F z y)) := zswap _ _ _
    _ = _ := by
      refine zeq fun y _ => ?_
      rw [hits_eq,← zcast,← zmulR]
      refine zeq fun z _ => ?_
      by_cases h : z ∈ G y <;> simp [F,h]

def D (n : Nat) (G : Rows) (x : Nat) : List Nat :=
  (V n).filter fun y => decide (x ≠ y ∧ hits G (G x) y = 0)

theorem mem_D {x y : Nat} : y ∈ D n G x ↔ y<n ∧ Gap G x y := by
  simp [D,V,Gap,zero_common]

theorem gram (s : Simple n G) (u : UniqueCommon n G)
    (deg : ∀ x, x<n → (G x).length = d) (f : Nat → Int) {x} (hx : x < n) :
    A G (A G f) x + A (D n G) f x = ((d : Int)-1)*f x + Z (V n) f := by
  have nd : (D n G x).Nodup := List.filter_sublist.nodup List.nodup_range
  have sub : D n G x ⊆ V n := List.filter_sublist.subset
  have sub1 : [x] ⊆ V n := by
    intro y hy
    exact List.mem_range.mpr ((List.mem_singleton.mp hy).symm ▸ hx)
  have e := zsub (by simp : [x].Nodup) List.nodup_range sub1 (fun _ => ((d : Int)-1)*f x)
  rw [zconst,List.length_singleton,Int.natCast_one,Int.one_mul] at e
  rw [twice s hx,e]
  change _ + Z (D n G x) f = _
  rw [zsub nd List.nodup_range sub,← zadd,← zadd]
  refine zeq fun y hy => ?_
  have hb := List.mem_range.mp hy
  by_cases eq : x = y
  · subst y
    have row : hits G (G x) x = d := by
      unfold hits
      rw [List.filter_eq_self.mpr (fun y h => decide_eq_true h),deg x hx]
    simp [mem_D,Gap,row,Int.sub_mul]
  · have bd := common_le_one s u hx hb eq
    by_cases hz : hits G (G x) y = 0
    · have mem := (mem_D (G:=G) (n:=n) (x:=x) (y:=y)).mpr ⟨hb,eq,zero_common.mp hz⟩
      simp [mem,hz,Ne.symm eq]
    · have out : y ∉ D n G x := fun h => hz (zero_common.mpr (mem_D.mp h).2.2)
      simp [out,show hits G (G x) y = 1 by omega,Ne.symm eq]

theorem energy (s : Simple n G) (u : UniqueCommon n G)
    (deg : ∀ x, x<n → (G x).length = d) (f : Nat → Int) :
    norm n (A G f) + Z (V n) (fun x => f x * A (D n G) f x) =
      ((d : Int)-1) * norm n f + Z (V n) f * Z (V n) f := by
  unfold norm
  rw [adjoint s f (A G f),← zadd,← zmul,← zmulR (V n) (Z (V n) f) f,← zadd]
  refine zeq fun x hx => ?_
  rw [← Int.mul_add,gram s u deg f (List.mem_range.mp hx),Int.mul_add,
    Int.mul_left_comm (f x) ((d : Int)-1)]

theorem regular_D (s : Simple n G) (u : UniqueCommon n G)
    (deg : ∀ x, x<n → (G x).length = d) {x} (hx : x<n) :
    ((D n G x).length : Int) = (n : Int) - d*d + (d-1) := by
  have e := gram s u deg (fun _ => 1) hx
  have one : A G (A G (fun _ => 1)) x = (d : Int)*d := by
    calc
      _ = Z (G x) (fun _ => (d : Int)) := by
        refine zeq fun z hz => ?_
        rw [A,zconst,deg z (s.bound _ hx z hz),Int.mul_one]
      _ = _ := by rw [zconst,deg _ hx]
  rw [one,A,zconst,zconst,List.length_range,Int.mul_one,Int.mul_one,Int.mul_one] at e
  omega

theorem simple_D (n : Nat) (G : Rows) : Simple n (D n G) where
  nodup := fun _ _ => List.filter_sublist.nodup List.nodup_range
  bound := fun _ _ _ h => (mem_D.mp h).1
  loopless := fun _ _ h => (mem_D.mp h).2.1 rfl
  symm := by
    intro x hx y hy
    obtain ⟨_,ne,none⟩ := mem_D.mp hy
    exact mem_D.mpr ⟨hx,Ne.symm ne,fun ⟨z,a,b⟩ => none ⟨z,b,a⟩⟩

def Signing (n : Nat) (f : Nat → Int) : Prop :=
  ∀ x, x<n → f x = 1 ∨ f x = -1

/-- The number of ordered monochromatic edges of the graph of pairs
    with disjoint neighborhoods. -/
def mono (n : Nat) (G : Rows) (f : Nat → Int) :=
  S (V n) (fun x => ((D n G x).filter (fun y => decide (f x = f y))).length)

variable {f : Nat → Int}

theorem unit_norm (h : Signing n f) : norm n f = (n : Int) := by
  calc
    _ = Z (V n) (fun _ => 1) := zeq fun x hx => by
      rcases h _ (List.mem_range.mp hx) with e|e <;> rw [e] <;> decide
    _ = _ := by rw [zconst,List.length_range,Int.mul_one]

theorem mono_sum (n : Nat) (G : Rows) (f : Nat → Int) :
    (mono n G f : Int) =
    Z (V n) (fun x => Z (D n G x) (fun y => if f x = f y then 1 else 0)) := by
  unfold mono
  rw [← zcast]
  refine zeq fun x _ => ?_
  have e := S_filter (D n G x) (fun y => decide (f x = f y)) (fun _ => 1)
  rw [S_const,Nat.mul_one] at e
  rw [e,← zcast]
  refine zeq fun y _ => ?_
  by_cases b : f x = f y <;> simp [b]

theorem sign_energy (s : Simple n G) (u : UniqueCommon n G)
    (deg : ∀ x, x<n → (G x).length = d) (h : Signing n f) :
    norm n (A G f) =
      ((n : Int)-d*d+2*(d-1))*n + Z (V n) f * Z (V n) f - 2*mono n G f := by
  let δ : Int := (n : Int) - d*d + (d-1)
  have eq : Z (V n) (fun x => f x * A (D n G) f x) + (n : Int)*δ =
      2*(mono n G f : Int) := by
    rw [show (n : Int)*δ = Z (V n) (fun _ => δ) by rw [zconst,List.length_range],
      mono_sum,← zmul,← zadd]
    refine zeq fun x hx => ?_
    have xb := List.mem_range.mp hx
    have len : δ = Z (D n G x) (fun _ => 1) := by
      rw [zconst,Int.mul_one,regular_D s u deg xb]
    rw [len,A,← zmul,← zadd,← zmul]
    refine zeq fun y hy => ?_
    rcases h x xb with ex|ex <;> rcases h y (mem_D.mp hy).1 with ey|ey <;>
      rw [ex,ey] <;> decide
  have e := energy s u deg f
  rw [unit_norm h] at e
  unfold δ at eq
  grind only

end E552.PosSpec
