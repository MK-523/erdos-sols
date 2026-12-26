import NetworkBoth
import NetworkCharge

namespace E552.Network
open E552.Defect E552.PosSpec

variable {N g d p x y : Nat} {G H P : Rows}

/-- The double sum of all common targets counts returns as well.
Every pair of distinct middle vertices contributes at most one target,
and coinciding middle vertices contribute their entire row. -/
private theorem upper_total (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (sp : Simple N P)
    (len : ∀ x, x<N → (P x).length=p) (xb : x<N) (yb : y<N) :
    S (V N) (fun z => hits G (P y) z * hits G (P x) z) ≤
      p*p + (g-1)*hits P (P x) y := by
  rw [← weighted s (sp.bound x xb),hits_eq P,← S_mul]
  conv => rhs; lhs; rw [←len x xb,← S_const,len x xb]
  rw [← S_add]
  refine S_le fun i hi => ?_
  have ib := sp.bound x xb i hi
  rw [hits_swap s (s.bound i ib) (sp.bound y yb)]
  have b : S (P y) (hits G (G i)) ≤ S (P y) (fun j =>
      1 + if j ∈ [i] then g-1 else 0) := by
    refine S_le fun j hj => ?_
    by_cases ij : i=j
    · subst j
      rw [if_pos (by simp)]
      have h : hits G (G i) i ≤ (G i).length := List.filter_sublist.length_le
      rw [deg i ib] at h
      omega
    · exact Nat.le_trans (common_le_one s u ib (sp.bound y yb j hj) ij) (Nat.le_add_right _ _)
  rw [S_add,S_const,Nat.mul_one,len y yb] at b
  refine Nat.le_trans b (Nat.add_le_add_left ?_ p)
  by_cases iy : i ∈ P y
  · have sub : [i] ⊆ P y := by simp [iy]
    rw [if_pos iy, Nat.mul_one,← S_sub (by simp) (sp.nodup y yb) sub (fun _ => g-1)]
    simp [S_const]
  · rw [if_neg iy,Nat.mul_zero]
    have eq : S (P y) (fun j => if j ∈ [i] then g-1 else 0) = S (P y) (fun _ => 0) := by
      refine S_eq fun j hj => if_neg ?_
      intro e
      exact iy ((List.mem_singleton.mp e) ▸ hj)
    rw [eq,S_const,Nat.mul_zero]
    exact Nat.le_refl _

/-- On reciprocal pairs, both endpoints are targets of p walks each
in the unrestricted double sum, but neither belongs to the intersection. -/
theorem upper_sharp (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (sh : Simple N H)
    (sub : ∀ x, x<N → H x ⊆ G x) (reg : ∀ x, x<N → (H x).length=d)
    (loss : g=d+p) (xb : x<N) (yb : y<N) (ne : x≠y) :
    overlap N G H x y + (if y ∈ L N G H x ∧ x ∈ L N G H y then p+p else 0) ≤
      p*p + (if y ∈ L N G H x ∧ x ∈ L N G H y then g-1 else 0) := by
  let P := Pres.Minus G H
  obtain ⟨sp,lp⟩ := Pres.minus s sh sub
  have len (v) (hv : v<N) : (P v).length=p := by
    have eq := lp v hv
    rw [deg _ hv,reg _ hv] at eq
    unfold P
    omega
  have diag (v) (hv : v<N) : hits G (P v) v = p := by
    unfold hits
    rw [List.filter_eq_self.mpr (fun _ h => decide_eq_true (Pres.minus_mem.mp h).1),len v hv]
  have up : UniqueCommon N P := fun z zb w wb nw i iz iw j jz jw =>
    u z zb w wb nw i (Pres.minus_mem.mp iz).1 (Pres.minus_mem.mp iw).1
      j (Pres.minus_mem.mp jz).1 (Pres.minus_mem.mp jw).1
  let a := if y ∈ L N G H x ∧ x ∈ L N G H y then p else 0
  let T := both N G H x y
  have nt : T.Nodup := List.filter_sublist.nodup (nodup_L _ _ _ _)
  have st : T ⊆ V N := fun _ hz => List.mem_range.mpr
    (mem_L.mp (List.mem_filter.mp hz).1).1
  have sx : [x] ⊆ V N := by simp [V,xb]
  have sy : [y] ⊆ V N := by simp [V,yb]
  have b := upper_total s u deg sp len xb yb
  have step : S (V N) (fun z =>
      (if z ∈ T then 1 else 0) + (if z ∈ [x] then a else 0) + (if z ∈ [y] then a else 0)) ≤
      S (V N) (fun z => hits G (P y) z * hits G (P x) z) := by
    refine S_le fun z _ => ?_
    by_cases zx : z=x
    · subst z
      have no : x ∉ T := fun h => (mem_L.mp (List.mem_filter.mp h).1).2.1 rfl
      rw [if_neg no,if_pos (by simp),if_neg (by simp [ne]),diag x xb,Nat.zero_add,Nat.add_zero]
      unfold a
      split
      · next h =>
        have yes : 1 ≤ hits G (P y) x := hit_pos.mpr (mem_L.mp h.2).2.2
        simpa using Nat.mul_le_mul_right p yes
      · exact Nat.zero_le _
    by_cases zy : z=y
    · subst z
      have no : y ∉ T := fun h =>
        (mem_L.mp (of_decide_eq_true (List.mem_filter.mp h).2)).2.1 rfl
      rw [if_neg no,if_neg (by simp [zx]),if_pos (by simp),diag y yb,Nat.zero_add]
      unfold a
      split
      · next h =>
        have yes : 1 ≤ hits G (P x) y := hit_pos.mpr (mem_L.mp h.1).2.2
        simpa using Nat.mul_le_mul_left p yes
      · exact Nat.zero_le _
    rw [if_neg (show z ∉ [x] by simp [zx]),if_neg (show z ∉ [y] by simp [zy]),Nat.add_zero]
    by_cases h : z ∈ T
    · obtain ⟨xz,yz⟩ := List.mem_filter.mp h
      rw [if_pos h]
      exact Nat.mul_pos (hit_pos.mpr (mem_L.mp (of_decide_eq_true yz)).2.2)
        (hit_pos.mpr (mem_L.mp xz).2.2)
    · rw [if_neg h]
      exact Nat.zero_le _
  rw [S_add,S_add,← S_sub nt List.nodup_range st (fun _ => 1),
    ← S_sub (by simp) List.nodup_range sx (fun _ => a),
    ← S_sub (by simp) List.nodup_range sy (fun _ => a), S_const,S_const,S_const,
    List.length_singleton,List.length_singleton,Nat.one_mul,Nat.mul_one,Nat.add_assoc] at step
  have fin := Nat.le_trans step b
  change overlap N G H x y + (a+a) ≤ p*p+(g-1)*hits P (P x) y at fin
  unfold a at fin
  by_cases h : y ∈ L N G H x ∧ x ∈ L N G H y
  · rw [if_pos h,if_pos h]
    rw [if_pos h] at fin
    exact Nat.le_trans fin (Nat.add_le_add_left (by
      simpa using Nat.mul_le_mul_left (g-1) (common_le_one sp up xb yb ne)) _)
  · have eq : hits P (P x) y = 0 := Nat.eq_zero_of_not_pos fun e =>
      h ((reciprocal_iff u xb yb).mpr ⟨ne,hit_pos.mp e⟩)
    rw [if_neg h,if_neg h]
    rw [if_neg h,eq,Nat.mul_zero,Nat.add_zero 0] at fin
    exact fin

theorem upper (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (sh : Simple N H)
    (sub : ∀ x, x<N → H x ⊆ G x) (reg : ∀ x, x<N → (H x).length=d)
    (loss : g=d+p) (xb : x<N) (yb : y<N) (ne : x≠y) :
    overlap N G H x y ≤ p*p + (if y ∈ L N G H x ∧ x ∈ L N G H y then g-3 else 0) := by
  have bound := upper_sharp s u deg sh sub reg loss xb yb ne
  by_cases h : y ∈ L N G H x ∧ x ∈ L N G H y
  · rw [if_pos h,if_pos h] at bound
    rw [if_pos h]
    obtain ⟨_,_,i,ix,_⟩ := mem_L.mp h.1
    have lp := (Pres.minus s sh sub).2 x xb
    rw [reg x xb,deg x xb] at lp
    have pos : 0 < (Pres.Minus G H x).length := List.length_pos_of_mem ix
    omega
  · rw [if_neg h,if_neg h,Nat.add_zero] at bound
    rw [if_neg h]
    exact bound


/-- A reciprocal pair shares a deleted middle vertex. Every neighbor of that
vertex other than x and y is a common target, producing a large intersection. -/
theorem reciprocal_lower (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (xb : x<N) (yb : y<N)
    (h : y ∈ L N G H x ∧ x ∈ L N G H y) :
    g-2 ≤ overlap N G H x y := by
  obtain ⟨_,i,ix,iy⟩ := (reciprocal_iff u xb yb).mp h
  have ib := s.bound x xb i (Pres.minus_mem.mp ix).1
  have sub : G i ⊆ x::y::both N G H x y := by
    intro z hz
    have zb := s.bound i ib z hz
    have iz := s.symm i ib z hz
    by_cases xz : x=z
    · subst z; simp
    by_cases yz : y=z
    · subst z; simp
    have bothmem : z ∈ both N G H x y := List.mem_filter.mpr
      ⟨mem_L.mpr ⟨zb,xz,i,ix,iz⟩,decide_eq_true (mem_L.mpr ⟨zb,yz,i,iy,iz⟩)⟩
    simp [bothmem]
  have size := (s.nodup i ib).length_le_of_subset sub
  rw [deg i ib,List.length_cons,List.length_cons] at size
  unfold overlap
  omega

theorem large_iff_reciprocal (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (sh : Simple N H)
    (sub : ∀ x, x<N → H x ⊆ G x) (reg : ∀ x, x<N → (H x).length=d)
    (loss : g=d+p) (xb : x<N) (yb : y<N) (ne : x≠y) (large : p*p+2<g) :
    p*p < overlap N G H x y ↔ y ∈ L N G H x ∧ x ∈ L N G H y := by
  constructor
  · intro high
    apply Classical.byContradiction
    intro no
    have bound := upper s u deg sh sub reg loss xb yb ne
    rw [if_neg no] at bound
    omega
  · intro h
    have b := reciprocal_lower s u deg xb yb h
    omega

#print axioms reciprocal_lower
#print axioms large_iff_reciprocal
#print axioms upper_sharp
#print axioms upper
end E552.Network
