import NetworkCharge
import NetworkBoth

namespace E552.Network
open E552.Defect E552.PosSpec

variable {N x y z g d p : Nat} {G H P : Rows}

/-- Counting the two-step walks including returns. If the two middle
    vertices differ, there is either one common target or one defect. -/
private theorem double_count (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (sp : Simple N P)
    (len : ∀ x, x<N → (P x).length=p) (sub : ∀ x, x<N → P x ⊆ G x)
    (xb : x<N) (yb : y<N) :
    S (V N) (fun z => hits G (P y) z * hits G (P x) z) +
      S (P x) (hits (D N G) (P y)) = p*p + (g-1)*hits P (P x) y := by
  rw [← weighted s (sp.bound x xb),hits_eq P,← S_mul]
  conv => rhs; lhs; rw [← len x xb,← S_const,len x xb]
  rw [← S_add,← S_add]
  refine S_eq fun i hi => ?_
  have ib := sp.bound x xb i hi
  rw [hits_swap s (s.bound i ib) (sp.bound y yb),hits_eq (D N G),← S_add]
  have inner : S (P y) (fun j => hits G (G i) j + (if j ∈ D N G i then 1 else 0)) =
      S (P y) (fun j => 1 + (if j ∈ [i] then g-1 else 0)) := by
    refine S_eq fun j hj => ?_
    by_cases e : i=j
    · subst j
      have diag : hits G (G i) i = g := by
        unfold hits
        rw [List.filter_eq_self.mpr (by simp),deg i ib]
      have gp : 0 < g := by
        rw [← deg x xb]
        exact List.length_pos_of_mem (sub x xb hi)
      rw [diag,if_neg ((simple_D N G).loopless i ib),if_pos (by simp)]
      omega
    · have jb := sp.bound y yb j hj
      have h := common_le_one s u ib jb e
      have iff' : j ∈ D N G i ↔ hits G (G i) j = 0 := by
        rw [mem_D,zero_common]
        exact ⟨fun a => a.2.2,fun a => ⟨jb,e,a⟩⟩
      rw [if_neg (show j ∉ [i] from fun r => e (List.mem_singleton.mp r).symm)]
      by_cases m : j ∈ D N G i
      · rw [if_pos m,iff'.mp m]
      · have := mt iff'.mpr m
        rw [if_neg m]
        omega
  rw [inner,S_add,S_const,Nat.mul_one,len y yb]
  by_cases iy : i ∈ P y
  · have inc : [i] ⊆ P y := by simp [iy]
    rw [if_pos iy,Nat.mul_one,← S_sub (by simp) (sp.nodup y yb) inc (fun _ => g-1)]
    simp [S_const]
  · have eq : S (P y) (fun j => if j ∈ [i] then g-1 else 0) = S (P y) (fun _ => 0) := by
      refine S_eq fun j hj => if_neg ?_
      exact fun r => iy ((List.mem_singleton.mp r) ▸ hj)
    rw [if_neg iy,Nat.mul_zero,eq,S_const,Nat.mul_zero]

private theorem walk_count (s : Simple N G) (u : UniqueCommon N G)
    (xb : x<N) (zb : z<N) (ne : x≠z) :
    hits G (Pres.Minus G H x) z = if z ∈ L N G H x then 1 else 0 := by
  let P := Pres.Minus G H
  have nd : (P x).Nodup := List.filter_sublist.nodup (s.nodup x xb)
  have sub : ((P x).filter fun i => decide (i ∈ G z)) ⊆
      ((G x).filter fun i => decide (i ∈ G z)) := by
    intro i hi
    exact List.mem_filter.mpr ⟨(Pres.minus_mem.mp (List.mem_filter.mp hi).1).1,
      (List.mem_filter.mp hi).2⟩
  have one : hits G (P x) z ≤ 1 :=
    Nat.le_trans ((List.filter_sublist.nodup nd).length_le_of_subset sub)
      (common_le_one s u xb zb ne)
  have iff' : z ∈ L N G H x ↔ 0 < hits G (P x) z := by
    simp [mem_L,zb,ne,hit_pos,P]
  change hits G (P x) z = _
  by_cases e : z ∈ L N G H x
  · have := iff'.mp e
    rw [if_pos e]
    omega
  · have := mt iff'.mpr e
    rw [if_neg e]
    omega

private theorem remove_returns (s : Simple N G) (u : UniqueCommon N G)
    (len : ∀ x, x<N → (Pres.Minus G H x).length=p)
    (xb : x<N) (yb : y<N) (ne : x≠y) :
    S (V N) (fun z => hits G (Pres.Minus G H y) z * hits G (Pres.Minus G H x) z) =
      overlap N G H x y + (if y ∈ L N G H x then p else 0) +
      (if x ∈ L N G H y then p else 0) := by
  let P := Pres.Minus G H
  let T := both N G H x y
  let a := if y ∈ L N G H x then p else 0
  let b := if x ∈ L N G H y then p else 0
  have nt : T.Nodup := List.filter_sublist.nodup (nodup_L _ _ _ _)
  have st : T ⊆ V N := fun _ hz => List.mem_range.mpr
    (mem_L.mp (List.mem_filter.mp hz).1).1
  have sx : [x] ⊆ V N := by simp [V,xb]
  have sy : [y] ⊆ V N := by simp [V,yb]
  have diag (i) (ib : i<N) : hits G (P i) i = p := by
    unfold hits
    rw [List.filter_eq_self.mpr (fun _ h => decide_eq_true (Pres.minus_mem.mp h).1),len i ib]
  have step : S (V N) (fun z => hits G (P y) z * hits G (P x) z) =
      S (V N) (fun z => (if z ∈ T then 1 else 0) +
      (if z ∈ [y] then a else 0) + (if z ∈ [x] then b else 0)) := by
    refine S_eq fun z hz => ?_
    have zb := List.mem_range.mp hz
    by_cases zx : z=x
    · subst z
      have no : x ∉ T := fun h => (mem_L.mp (List.mem_filter.mp h).1).2.1 rfl
      rw [if_neg no,if_neg (by simp [ne]),if_pos (by simp),diag x xb,walk_count s u yb xb (Ne.symm ne)]
      unfold b
      split <;> simp
    by_cases zy : z=y
    · subst z
      have no : y ∉ T := fun h =>
        (mem_L.mp (of_decide_eq_true (List.mem_filter.mp h).2)).2.1 rfl
      rw [if_neg no,if_pos (by simp),if_neg (by simp [zx]),diag y yb,walk_count s u xb yb ne]
      unfold a
      split <;> simp
    rw [if_neg (show z ∉ [x] by simp [zx]),if_neg (show z ∉ [y] by simp [zy]),
      walk_count s u yb zb (Ne.symm zy),walk_count s u xb zb (Ne.symm zx)]
    by_cases r : z ∈ L N G H x <;> by_cases t : z ∈ L N G H y <;> simp [T,both,r,t]
  rw [S_add,S_add,← S_sub nt List.nodup_range st (fun _ => 1),
    ← S_sub (by simp) List.nodup_range sy (fun _ => a),
    ← S_sub (by simp) List.nodup_range sx (fun _ => b),S_const,S_const,S_const,
    List.length_singleton,List.length_singleton,Nat.one_mul,Nat.mul_one,Nat.one_mul] at step
  exact step

/-- Exact off-diagonal Gram identity. In addition to the correction for
    reciprocal arcs, it records the return paths and all defect pairs
    between the two neighborhoods of deleted edges. -/
theorem exact_overlap (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (sh : Simple N H)
    (sub : ∀ x, x<N → H x ⊆ G x) (reg : ∀ x, x<N → (H x).length=d)
    (loss : g=d+p) (xb : x<N) (yb : y<N) (ne : x≠y) :
    overlap N G H x y + (if y ∈ L N G H x then p else 0) +
      (if x ∈ L N G H y then p else 0) +
      S (Pres.Minus G H x) (hits (D N G) (Pres.Minus G H y)) =
      p*p + (if y ∈ L N G H x ∧ x ∈ L N G H y then g-1 else 0) := by
  let P := Pres.Minus G H
  obtain ⟨sp,lp⟩ := Pres.minus s sh sub
  have len (v) (vb : v<N) : (P v).length=p := by
    have e := lp v vb
    rw [deg v vb,reg v vb] at e
    unfold P
    omega
  have subP (v) (_ : v<N) : P v ⊆ G v := fun _ h => (Pres.minus_mem.mp h).1
  have up : UniqueCommon N P := fun v vb w wb e i iv iw j jv jw =>
    u v vb w wb e i (subP v vb iv) (subP w wb iw) j (subP v vb jv) (subP w wb jw)
  rw [← remove_returns s u len xb yb ne,double_count s u deg sp len subP xb yb]
  have e : hits P (P x) y ≤ 1 := common_le_one sp up xb yb ne
  by_cases m : y ∈ L N G H x ∧ x ∈ L N G H y
  · have h : 0 < hits P (P x) y := hit_pos.mpr ((reciprocal_iff u xb yb).mp m).2
    rw [if_pos m,show hits P (P x) y=1 by omega,Nat.mul_one]
  · have h : hits P (P x) y=0 := Nat.eq_zero_of_not_pos
      (fun e => m ((reciprocal_iff u xb yb).mpr ⟨ne,hit_pos.mp e⟩))
    rw [if_neg m,h,Nat.mul_zero]

#print axioms exact_overlap
end E552.Network
