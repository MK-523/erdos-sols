import DiamBase

namespace E552.Diam
open E552.Defect E552.PosSpec

variable {N g d x y : Nat} {G H : Rows}

def NearTwo (N : Nat) (H : Rows) (x y : Nat) :=
  ∃ z, z<N ∧ (x=z ∨ Gap H x z) ∧ (y=z ∨ Gap H y z)

private theorem propagate {v z : Nat} (s : Simple N G) (u : UniqueCommon N G)
    (sub : ∀ x, x<N → H x ⊆ G x) (hx : x<N)
    (vdel : v ∈ Pres.Minus G H x) (vz : z ∈ G v) :
    x=z ∨ Gap H x z := by
  by_cases xz : x=z
  · exact Or.inl xz
  obtain ⟨vx,nv⟩ := Pres.minus_mem.mp vdel
  have vb := s.bound x hx v vx
  have zb := s.bound v vb z vz
  refine Or.inr ⟨xz,?_⟩
  rintro ⟨w,wx,wz⟩
  have e := u x hx z zb xz w (sub x hx wx) (sub z zb wz) v vx (s.symm v vb z vz)
  exact nv (e ▸ wx)

private theorem bad_cover {v w : Nat} (s : Simple N G) (u : UniqueCommon N G)
    (sub : ∀ x, x<N → H x ⊆ G x) (hx : x<N) (hy : y<N)
    (vdel : v ∈ Pres.Minus G H x) (wdel : w ∈ Pres.Minus G H y)
    (bad : ¬ NearTwo N H x y) : w ∈ D N G v := by
  have vx := (Pres.minus_mem.mp vdel).1
  have wy := (Pres.minus_mem.mp wdel).1
  have vb := s.bound x hx v vx
  have wb := s.bound y hy w wy
  have no : ¬ ∃ z, z ∈ G v ∧ z ∈ G w := by
    rintro ⟨z,vz,wz⟩
    exact bad ⟨z,s.bound v vb z vz,propagate s u sub hx vdel vz,
      propagate s u sub hy wdel wz⟩
  have vw : v≠w := fun e => no ⟨x,s.symm x hx v vx,e ▸ s.symm x hx v vx⟩
  exact mem_D.mpr ⟨wb,vw,no⟩

/-- At distance greater than two from a fixed vertex, there are at most
as many vertices as the defect degree before any edges were removed. -/
theorem far_bound {A : List Nat} (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ z,z<N → (G z).length=g)
    (t : Simple N H) (sub : ∀ z,z<N → H z ⊆ G z)
    (reg : ∀ z,z<N → (H z).length=d) (dg : d<g)
    (hx : x<N) (na : A.Nodup) (ba : Valid N A) (far : ∀ y ∈ A, ¬ NearTwo N H x y) :
    A.length ≤ (D N G x).length := by
  let P := Pres.Minus G H
  let p := g-d
  obtain ⟨r,add⟩ := Pres.minus s t sub
  have de (z) (hz : z<N) : (P z).length = p := by
    have eq : (P z).length + (H z).length = (G z).length := add z hz
    rw [reg z hz, deg z hz] at eq
    unfold p
    omega
  have pp : 0<p := by unfold p; omega
  have len : 0 < (P x).length := by rw [de _ hx]; exact pp
  obtain ⟨v,vd⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos len)
  have vb := r.bound x hx v vd
  have b := simple_D N G
  have eq : (D N G x).length = (D N G v).length := by
    have h := regular_D s u deg hx
    have h' := regular_D s u deg vb
    omega
  rw [eq]
  apply Nat.le_of_mul_le_mul_right _ pp
  calc
    _ = S A (hits P (D N G v)) := by
      rw [← S_const]
      refine S_eq fun y hy => ?_
      rw [hits_row r (ba y hy) (b.nodup v vb) (b.bound v vb),← de y (ba y hy)]
      conv => lhs; rw [← Nat.mul_one (P y).length, ← S_const]
      exact S_eq fun w hw => (if_pos (bad_cover s u sub hx (ba y hy) vd hw (far y hy))).symm
    _ = S (D N G v) (hits P A) := hits_swap r ba (b.bound v vb)
    _ ≤ _ := by
      rw [← S_const]
      refine S_le fun w hw => ?_
      have wb := b.bound v vb w hw
      rw [hits_row r wb na ba,← de w wb]
      conv => rhs; rw [← Nat.mul_one (P w).length, ← S_const]
      exact S_le fun _ _ => by split <;> omega

/-- For any x,y at least (g−d)(g+d−1) defect neighbors of x lie
within distance two of y in the thinned defect graph. -/
theorem first_hops (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ z,z<N → (G z).length=g)
    (t : Simple N H) (sub : ∀ z,z<N → H z ⊆ G z)
    (reg : ∀ z,z<N → (H z).length=d) (dg : d<g)
    (hx : x<N) (hy : y<N) :
    ∃ B : List Nat, B.Nodup ∧ Valid N B ∧
      (∀ v ∈ B, Gap H x v ∧ NearTwo N H y v) ∧
      (g-d)*(g+d-1) ≤ B.length := by
  classical
  let pred := fun v => decide (NearTwo N H y v)
  let A := (D N H x).filter fun v => !pred v
  let B := (D N H x).filter pred
  have b := simple_D N H
  have na : A.Nodup := List.filter_sublist.nodup (b.nodup x hx)
  have ba : Valid N A := fun v hv => b.bound x hx v (List.mem_filter.mp hv).1
  have far (v) (hv : v ∈ A) : ¬ NearTwo N H y v := by
    have e := (List.mem_filter.mp hv).2
    simpa [pred] using e
  have fa := far_bound s u deg t sub reg dg hy na ba far
  refine ⟨B,List.filter_sublist.nodup (b.nodup x hx),
    fun v hv => b.bound x hx v (List.mem_filter.mp hv).1,?_,?_⟩
  · intro v hv
    exact ⟨(mem_D.mp (List.mem_filter.mp hv).1).2,of_decide_eq_true (List.mem_filter.mp hv).2⟩
  · have tot : B.length + A.length = (D N H x).length :=
      by
        have split (L : List Nat) : (L.filter pred).length + (L.filter fun v => !pred v).length =
            L.length := by
          induction L with
          | nil => rfl
          | cons a L ih =>
            cases e : pred a <;> simp only [List.filter_cons,e,Bool.not_true,Bool.not_false,
              if_true,if_false,Bool.false_eq_true,List.length_cons] <;> omega
        exact split _
    have uh : UniqueCommon N H := by
      intro v vh w wh ne a av aw j jv jw
      exact u v vh w wh ne a (sub v vh av) (sub w wh aw) j (sub v vh jv) (sub w wh jw)
    have da := regular_D s u deg hy
    have db := regular_D t uh reg hx
    rw [← Int.natCast_mul] at da db
    have de : (g-d)*(g+d-1) + d*d + g = g*g + d := by
      rw [Nat.mul_sub,Nat.mul_one,Nat.sub_mul,Nat.mul_add,Nat.mul_add,
        Nat.mul_comm d g]
      have e := Nat.mul_le_mul (Nat.le_of_lt dg) (Nat.le_of_lt dg)
      have e' := Nat.mul_le_mul_right g (show 1 ≤ g by omega)
      rw [Nat.one_mul] at e'
      have e''' := Nat.mul_le_mul_left (g-d) (show 1 ≤ g+d by omega)
      rw [Nat.mul_one,Nat.sub_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm d g] at e'''
      omega
    omega

theorem diameter_three (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ z,z<N → (G z).length=g)
    (t : Simple N H) (sub : ∀ z,z<N → H z ⊆ G z)
    (reg : ∀ z,z<N → (H z).length=d) (dg : d<g) (hg : 2 ≤ g)
    (hx : x<N) (hy : y<N) :
    ∃ v, v<N ∧ Gap H x v ∧ NearTwo N H y v := by
  obtain ⟨B,_,bb,near,len⟩ := first_hops s u deg t sub reg dg hx hy
  have pos : 0 < B.length := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) len
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil B (List.ne_nil_of_length_pos pos)
  exact ⟨v,bb v hv,near v hv⟩

end E552.Diam
