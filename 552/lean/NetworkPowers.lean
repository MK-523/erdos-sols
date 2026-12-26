import NetworkMix

namespace E552.Network
open E552.Defect

variable {N r k m c a x y : Nat} {G H : Rows}

/-- Number of alternating walks from x to y with t out-and-back steps.
At each step z → w ← y, there is one choice for each w in the intersection
of the two rows of L. The step therefore has multiplicity overlap z y.
Intermediate vertices and traversed incidences may repeat. -/
def walks (N : Nat) (G H : Rows) : Nat → Nat → Nat → Nat
  | 0, x, y => if x=y then 1 else 0
  | t+1, x, y => S (V N) fun z => walks N G H t x z * overlap N G H z y

private theorem swap_overlap (N : Nat) (G H : Rows) (x y : Nat) :
    overlap N G H x y = overlap N G H y x := by
  have nd (i j : Nat) : (both N G H i j).Nodup :=
    List.filter_sublist.nodup (nodup_L N G H i)
  unfold overlap
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (nd x y) (nd y x)).mpr
  intro z
  simp [both,and_comm]

/-- The row total counts all choices of one out-neighbor and one of
its incoming neighbors at each of the t steps. -/
theorem walk_total (mass : ∀ z, z<N → S (V N) (overlap N G H z) = r*r)
    (hx : x<N) (t : Nat) :
    S (V N) (walks N G H t x) = (r*r)^t := by
  induction t with
  | zero =>
    have sub : [x] ⊆ V N := by simp [V,hx]
    rw [Nat.pow_zero]
    calc
      _ = S (V N) (fun y => if y ∈ [x] then 1 else 0) := by
        refine S_eq fun y _ => ?_
        simp [walks,eq_comm]

      _ = _ := by rw [← S_sub (by simp) List.nodup_range sub (fun _ => 1),S_const];rfl
  | succ t ih =>
    calc
      _ = S (V N) (fun y => S (V N) (fun z => walks N G H t x z * overlap N G H z y)) := by
        exact S_eq fun y _ => by rw [walks]
      _ = S (V N) (fun z => S (V N) (fun y => walks N G H t x z * overlap N G H z y)) := S_swap _ _ _
      _ = S (V N) (fun z => (r*r)*walks N G H t x z) := by
        refine S_eq fun z hz => ?_
        rw [S_mul,mass z (validV N z hz),Nat.mul_comm]
      _ = _ := by rw [S_mul,ih,Nat.pow_succ,Nat.mul_comm]

private theorem product_floor {d U W : Nat} {f g : Nat → Nat}
    (np : 0<N) (massF : S (V N) f = U) (massG : S (V N) g = W)
    (lo : ∀ z, z<N → d*U ≤ (d+1)*(N*f z))
    (hi : ∀ z, z<N → m*W ≤ (m+1)*(N*g z)) :
    (d*m+d+m)*(U*W) ≤ (d*m+d+m+1)*(N*S (V N) (fun z => f z*g z)) := by
  have h : S (V N) (fun z =>
      (d*U*(m+1)*N)*g z+((d+1)*N*(m*W))*f z)
      ≤ S (V N) (fun z => d*U*(m*W)+((d+1)*(m+1)*N*N)*(f z*g z)) := by
    refine S_le fun z hz => ?_
    have a := (rectangle (lo z (validV _ _ hz)) (hi z (validV _ _ hz))).1
    rw [show d*U*((m+1)*(N*g z)) = d*U*(m+1)*N*g z by ac_rfl,
        show (d+1)*(N*f z)*(m*W) = (d+1)*N*(m*W)*f z by ac_rfl,
        show (d+1)*(N*f z)*((m+1)*(N*g z)) = ((d+1)*(m+1)*N*N)*(f z*g z) by ac_rfl] at a
    exact a
  rw [S_add,S_add,S_mul,S_mul,S_const,S_mul,massF,massG,List.length_range] at h
  apply Nat.le_of_mul_le_mul_left _ np
  have lhs : d*U*(m+1)*N*W+((d+1)*N*(m*W))*U = N*(d*U*(m*W)) + N*((d*m+d+m)*(U*W)) := by grind only
  have rhs (T : Nat) : ((d+1)*(m+1)*N*N)*T = N*((d*m+d+m+1)*(N*T)) := by grind only
  rw [lhs,rhs] at h
  exact Nat.le_of_add_le_add_left h

theorem walk_floor (mass : ∀ z, z<N → S (V N) (overlap N G H z) = r*r)
    (lower : ∀ z, z<N → ∀ y, y<N → m*(r*r) ≤ (m+1)*(N*overlap N G H z y))
    (hx : x<N) (t : Nat) (hy : y<N) :
    ((m+1)^t-1)*((r*r)^t) ≤ (m+1)^t*(N*walks N G H t x y) := by
  induction t generalizing y with
  | zero => simp
  | succ t ih =>
    let d := (m+1)^t-1
    have e : d+1=(m+1)^t := Nat.sub_add_cancel (Nat.pow_pos (Nat.succ_pos m))
    have e' : d*m+d+m+1=(m+1)^(t+1) := by
      rw [Nat.pow_succ,←e]
      grind only
    have col : S (V N) (fun z => overlap N G H z y) = r*r := by
      rw [←mass y hy]
      exact S_eq fun z _ => swap_overlap N G H z y
    have h := product_floor (d:=d) (m:=m) (show 0<N by omega)
      (walk_total mass hx t) col
      (fun z hz => by rw [e]; exact ih hz) (fun z hz => lower z hz y hy)
    rw [walks,Nat.pow_succ (r*r),← e',Nat.add_sub_cancel]
    exact h


private theorem step_dist {v w : Nat} (h : m*w ≤ (m+1)*v) :
    (m+1)*((v-w)+(w-v))+(m+1)*w ≤ (m+1)*v + 2*w := by
  by_cases e : w ≤ v
  · rw [Nat.sub_eq_zero_of_le e,Nat.add_zero (v-w),← Nat.mul_add,Nat.sub_add_cancel e]
    omega
  · have small := Nat.le_of_not_ge e
    rw [Nat.sub_eq_zero_of_le small,Nat.zero_add,Nat.mul_sub]
    rw [Nat.add_mul,Nat.one_mul] at h
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul]
    omega


private theorem one_lower
    (outgoing : ∀ x, x<k^2 → (L (k^2) G H x).length=r)
    (b : DirectedBound k c m G H) (rk : r ≤ k*c) (hx : x<k^2) (hy : y<k^2) :
    m*(r*r) ≤ (m+1)*(k^2*overlap (k^2) G H x y) := by
  let N := k^2
  let h := overlap N G H x
  change m*(r*r) ≤ (m+1)*(N*h y)
  by_cases eq : x=y
  · subst y
    have self : h x = r := by
      unfold h overlap both
      rw [List.filter_eq_self.mpr (by simp),outgoing x hx]
    have rn : r ≤ N := by
      rw [← outgoing x hx]
      exact Nat.le_trans List.filter_sublist.length_le (Nat.le_of_eq List.length_range)
    rw [self]
    exact Nat.mul_le_mul (Nat.le_succ m) (Nat.mul_le_mul_right _ rn)
  · have e := Nat.mul_le_mul rk rk
    rw [Nat.mul_mul_mul_comm] at e
    have w := b x hx y hy eq
    rw [Nat.pow_two c] at w
    exact Nat.le_trans (Nat.mul_le_mul_left m e) (by
      rw [Nat.mul_left_comm m, Nat.mul_left_comm (m+1) N]
      rw [← Nat.pow_two k]
      exact Nat.mul_le_mul_left N w)

/-- Choose uniformly among the r outgoing incidences, then uniformly among
the r incoming incidences at the target. Repeat t times. For w=(r²)^t, the
probability of ending at y is walks t x y / w. The first inequality gives
a pointwise lower bound of (1−(m+1)⁻ᵗ)/N on that probability. The final
inequality bounds total variation from uniform by (m+1)⁻ᵗ. -/
theorem mix_steps
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=k-a) (sh : Simple (k^2) H)
    (sub : ∀ x, x<k^2 → H x ⊆ G x)
    (reg : ∀ x, x<k^2 → (H x).length=k-c)
    (ac : a<c) (ck : c+2≤k) (b : DirectedBound k c m G H)
    (t : Nat) :
    let N := k^2
    let r := (c-a)*(k-a-1)
    let w := (r*r)^t
    0 < r ∧ ∀ x, x<N →
      S (V N) (walks N G H t x) = w ∧
      (∀ y, y<N → ((m+1)^t-1)*w ≤ (m+1)^t*(N*walks N G H t x y)) ∧
      (m+1)^t*S (V N) (fun y =>
        (N*walks N G H t x y-w)+(w-N*walks N G H t x y)) ≤ 2*N*w := by
  have eq : k-a=k-c+(c-a) := by omega
  have o := fun x hx => outdegree s u deg sh sub reg eq (x:=x) hx
  have i := fun x hx => indegree s u deg sh sub reg eq (x:=x) hx
  have rk : (c-a)*(k-a-1) ≤ k*c := by
    rw [Nat.mul_comm k c]
    exact Nat.mul_le_mul (by omega) (by omega)
  intro N r w
  refine ⟨Nat.mul_pos (by omega) (by omega),fun x hx => ?_⟩
  have base := fun z hz => mass_row o i (x:=z) hz
  have tot := walk_total base hx t
  have lo := fun y hy => walk_floor base (fun _ hz _ hy => one_lower o b rk hz hy)
    hx t (y:=y) hy
  refine ⟨tot,lo,?_⟩
  have e : ((m+1)^t-1)+1=(m+1)^t := Nat.sub_add_cancel (Nat.pow_pos (Nat.succ_pos m))
  have sum := S_le (C:=V N) (fun y hy =>
    step_dist (m:=(m+1)^t-1) (w:=w) (v:=N*walks N G H t x y) (by
      rw [e]; exact lo y (validV _ _ hy)))
  rw [e,S_add,S_add,S_mul,S_const,S_mul,S_mul,S_const,tot,List.length_range] at sum
  rw [Nat.mul_left_comm N ((m+1)^t),Nat.mul_left_comm N 2] at sum
  rw [Nat.mul_assoc 2]
  exact Nat.le_of_add_le_add_right (Nat.le_trans sum
    (Nat.le_of_eq (Nat.add_comm _ _)))

end E552.Network
