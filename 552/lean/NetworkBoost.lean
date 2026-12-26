import NetworkFlow

namespace E552.Network
open E552.Defect E552.PosSpec E552.Block
variable {N x y z g : Nat} {G H : Rows} {X : List Nat}

/-- If two vertices lost the same neighbor i, all the vertices of G(i)
    except the two endpoints are common targets. The route count only
    uses first neighbors outside G(y), so these targets come in addition. -/
theorem routes_boost (s : Simple N G) (u : UniqueCommon N G)
    (sub : ∀ x, x<N → H x ⊆ G x)
    (xb : x<N) (yb : y<N) (ne : x ≠ y)
    (nx : X.Nodup) (inc : X ⊆ G x) (out : ∀ i ∈ X, i ∉ H x)
    (deg : ∀ v, v<N → (G v).length=g)
    (joint : ∃ i, i ∈ Pres.Minus G H x ∧ i ∈ Pres.Minus G H y) :
    let Y := Pres.Minus G H y
    X.length*Y.length+(g-2) ≤ X.length+Y.length+S Y (hits (D N G) X)+overlap N G H x y := by
  intro Y
  obtain ⟨i,ihx,ihy⟩ := joint
  have ix := (Pres.minus_mem.mp ihx).1
  have iy := (Pres.minus_mem.mp ihy).1
  have ib := s.bound x xb i ix
  have bx : Valid N X := fun a ha => s.bound x xb a (inc ha)
  have by' : Valid N Y := fun a ha => s.bound y yb a (Pres.minus_mem.mp ha).1
  let W := both N G H x y
  let A := X.filter fun v => decide (v ∉ G y)
  let B := W.filter fun z => decide (z ∈ G i)
  have bw : Valid N W := fun z hz => (mem_L.mp (List.mem_filter.mp hz).1).1
  have ba : Valid N A := fun z hz => bx z (List.mem_filter.mp hz).1
  have extra : g-2 ≤ B.length := by
    have cover : G i ⊆ x::y::B := by
      intro z hz
      have zb := s.bound i ib z hz
      have iz := s.symm i ib z hz
      by_cases xz : x=z
      · exact List.mem_cons.mpr (.inl xz.symm)
      by_cases yz : y=z
      · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl yz.symm)))
      have h : z ∈ W := List.mem_filter.mpr
        ⟨mem_L.mpr ⟨zb,xz,i,ihx,iz⟩,decide_eq_true (mem_L.mpr ⟨zb,yz,i,ihy,iz⟩)⟩
      exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_filter.mpr
        ⟨h,decide_eq_true hz⟩))))
    have count := (s.nodup i ib).length_le_of_subset cover
    rw [deg i ib,List.length_cons,List.length_cons] at count
    omega
  have trivial {D : List Nat} (subD : D ⊆ G x) (nd : D.Nodup) (z) (zb : z<N) (xz : x≠z) :
      hits G D z ≤ 1 := by
    have e : (D.filter fun v => decide (v ∈ G z)) ⊆
        ((G x).filter fun v => decide (v ∈ G z)) := by
      intro a ha
      exact List.mem_filter.mpr ⟨subD (List.mem_filter.mp ha).1,(List.mem_filter.mp ha).2⟩
    exact Nat.le_trans ((List.filter_sublist.nodup nd).length_le_of_subset e)
      (common_le_one s u xb zb xz)
  have one : S W (hits G A) + B.length ≤ overlap N G H x y := by
    change _ + (W.filter fun z => decide (z ∈ G i)).length ≤ W.length
    rw [← S_mem,← S_add]
    conv => rhs; rw [← Nat.mul_one W.length, ← S_const]
    refine S_le fun z hz => ?_
    have zb := bw z hz
    have xz := (mem_L.mp (List.mem_filter.mp hz).1).2.1
    by_cases zi : z ∈ G i
    · have zero : hits G A z = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro pos
        obtain ⟨v,va,vz⟩ := hit_pos.mp pos
        obtain ⟨vx,vy⟩ := List.mem_filter.mp va
        have e := u x xb z zb xz v (inc vx) vz i ix (s.symm i ib z zi)
        exact (of_decide_eq_true vy) (e.symm ▸ iy)
      rw [if_pos zi,zero]; decide
    · rw [if_neg zi,Nat.add_zero]
      exact trivial (fun _ h => inc (List.mem_filter.mp h).1)
        (List.filter_sublist.nodup nx) z zb xz
  have top : S X (fun _ => Y.length) ≤ S X (fun v =>
      1 + Y.length*(if v ∈ G y then 1 else 0) +
      hits (D N G) Y v + (if decide (v ∉ G y) then hits G W v else 0)) := by
    refine S_le fun v hv => ?_
    by_cases vy : v ∈ G y
    · rw [if_pos vy,Nat.mul_one]; omega
    · rw [if_neg vy,Nat.mul_zero,Nat.add_zero,if_pos (decide_eq_true vy)]
      exact charge s u sub xb yb ne (inc hv) vy (out v hv)
  have h := hits_swap s ba bw
  unfold A at h one
  rw [S_filter] at h
  rw [S_const,S_add,S_add,S_add,S_const,Nat.mul_one,S_mul,← hits_eq,
    hits_swap (simple_D N G) bx by',h] at top
  have r := Nat.mul_le_mul_left Y.length (trivial inc nx y yb ne)
  rw [Nat.mul_one] at r
  omega

theorem flow_boost {k a c t A x y : Nat} {G H : Rows} {X : List Nat}
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=k-a) (sh : Simple (k^2) H)
    (sub : ∀ x, x<k^2 → H x ⊆ G x)
    (reg : ∀ x, x<k^2 → (H x).length=k-c) (ck : c≤k)
    (xb : x<k^2) (yb : y<k^2) (ne : x≠y)
    (nx : X.Nodup) (inc : X ⊆ G x) (out : ∀ i ∈ X, i ∉ H x)
    (tx : X.length=t) (cx : cost (k^2) G c X ≤ A*(t*t))
    (joint : ∃ i, i ∈ Pres.Minus G H x ∧ i ∈ Pres.Minus G H y) :
    ∃ e : Nat, e*e ≤ (c-a)*(e+A*(t*t)) ∧
      t*(c-a)+(k-a-2) ≤ t+(c-a) + e + overlap (k^2) G H x y := by
  obtain ⟨sp,lp⟩ := Pres.minus s sh sub
  have len (z) (hz : z<k^2) : (Pres.Minus G H z).length = c-a := by
    have h := lp z hz
    rw [deg z hz,reg z hz] at h
    omega
  let E := S (Pres.Minus G H y) (hits (D (k^2) G) X)
  refine ⟨E,?_,?_⟩
  · have b : Valid (k^2) X := fun i hi => s.bound x xb i (inc hi)
    have h := capped_cauchy (G:=G) nx b (sp.nodup y yb) (sp.bound y yb)
      (show (Pres.Minus G H y).length ≤ c by rw [len y yb]; omega)
    dsimp only at h
    rw [len y yb] at h
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.add_le_add_left cx _))
  · have q := routes_boost s u sub xb yb ne nx inc out deg joint
    dsimp only at q
    rw [tx,len y yb] at q
    exact q

#print axioms routes_boost
#print axioms flow_boost
end E552.Network
