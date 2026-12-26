import BalancedCap
import BalancedExpand

namespace E552.Balanced
open E552.Defect

private theorem ticks (p : Nat → Prop) [∀ x, Decidable (p x)] (L : List Nat) :
    S L (fun x => if p x then 1 else 0) = (L.filter fun x => decide (p x)).length := by
  have e := S_filter L (fun x => decide (p x)) (fun _ => 1)
  simpa only [S_const,Nat.mul_one,decide_eq_true_eq] using e.symm

private def load (N : Nat) (F : Rows) (v : Nat) :=
  ((List.range N).filter (fun x => decide (v ∈ F x))).length

variable {N k g a m j : Nat} {G R F : Rows}

private theorem total {D : List Nat} (nd : D.Nodup)
    (len : ∀ x, x<N → (F x).length=j) :
    S D (load N F) ≤ N*j := by
  calc
    _ = S D (fun v => S (V N) (fun x => if v ∈ F x then 1 else 0)) :=
      S_eq fun v _ => (ticks (fun x => v ∈ F x) _).symm
    _ = S (V N) (fun x => S D (fun v => if v ∈ F x then 1 else 0)) :=
      S_swap _ _ (fun v x => if v ∈ F x then 1 else 0)
    _ ≤ S (V N) (fun _ => j) := by
      refine S_le fun x hx => ?_
      rw [S_mem,← len x (validV _ x hx)]
      exact (List.filter_sublist.nodup nd).length_le_of_subset
        (fun _ hv => of_decide_eq_true (List.mem_filter.mp hv).2)
    _ = _ := by rw [S_const,List.length_range]

private theorem dense_bound {d : Nat} (mp : 0<m) (dense : m*N ≤ (m+1)*d) :
    N*(j+1) ≤ d*(j+1+(j+m)/m) := by
  let r := j+1+(j+m)/m
  have room : (j+1)*(m+1) ≤ m*r := by
    have mod := Nat.mod_lt (j+m) mp
    have eq := Nat.mod_add_div (j+m) m
    unfold r
    rw [Nat.mul_add m, Nat.mul_add (j+1), Nat.mul_one, Nat.mul_comm (j+1) m]
    omega
  apply Nat.le_of_mul_le_mul_left _ mp
  calc
    _ = m*N*(j+1) := by ac_rfl
    _ ≤ (m+1)*d*(j+1) := Nat.mul_le_mul_right _ dense
    _ = d*((j+1)*(m+1)) := by ac_rfl
    _ ≤ d*(m*r) := Nat.mul_le_mul_left _ room
    _ = _ := by unfold r; ac_rfl

private theorem feasible {A D : List Nat} (mp : 0<m)
    (len : ∀ x, x<N → (F x).length=j)
    (cap : ∀ v, load N F v ≤ j+(j+m-1)/m)
    (na : A.Nodup) (ba : Valid N A) (nd : D.Nodup)
    (split : A.length ≤ D.length ∨ m*N ≤ (m+1)*D.length) :
    A.length ≤ S D (fun v => j+1+(j+m)/m-load N F v) := by
  have low (v) : load N F v < j+1+(j+m)/m := by
    have := Nat.div_le_div_right (c:=m) (show j+m-1 ≤ j+m by omega)
    have := cap v
    omega
  rcases split with fe|dense
  · apply Nat.le_trans fe
    conv => lhs; rw [← Nat.mul_one D.length, ← S_const]
    exact S_le fun v _ => by have := low v; omega
  · have eq : D.length*(j+1+(j+m)/m) =
        S D (fun v => j+1+(j+m)/m-load N F v) + S D (load N F) := by
      rw [← S_const, ← S_add]
      exact S_eq fun v _ => (Nat.sub_add_cancel (Nat.le_of_lt (low v))).symm
    have ub := na.length_le_of_subset (show A ⊆ V N from
      fun x h => List.mem_range.mpr (ba x h))
    rw [List.length_range] at ub
    have enough := dense_bound (j:=j) mp dense
    rw [Nat.mul_add,Nat.mul_one] at enough
    have := total nd len
    omega

private theorem extra (v : Nat) (F : Rows) (f : Nat → Nat) :
    ((List.range N).filter (fun x => decide (v ∈ f x::F x))).length ≤
      load N F v + ((List.range N).filter (fun x => decide (f x=v))).length := by
  unfold load
  rw [← ticks (fun x => v ∈ f x::F x), ← ticks (fun x => v ∈ F x),
    ← ticks (fun x => f x=v), ← S_add]
  refine S_le fun x _ => ?_
  simp only [List.mem_cons]
  split <;> split <;> split <;> grind

/-- Increase every left demand by one. The right loads stay bounded by
the current demand plus its ceiling after division by m. -/
theorem assign (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=g) (ga : g=k-a) (mp : 0<m)
    (large : 1000*m*(a+1) ≤ k) (sub : ∀ x, x<k^2 → R x ⊆ G x)
    (nd : ∀ x, x<k^2 → (R x).Nodup)
    (lo : ∀ x, x<k^2 → (8*m)*g ≤ (8*m)*(R x).length+g)
    (len : ∀ x, x<k^2 → (F x).length=j)
    (cap : ∀ v, ((List.range (k^2)).filter (fun x => decide (v ∈ F x))).length ≤
      j+(j+m-1)/m) :
    ∃ f : Nat → Nat, (∀ x, x<k^2 → f x ∈ R x) ∧
      ∀ v, ((List.range (k^2)).filter (fun x => decide (v ∈ f x::F x))).length ≤
        j+1+(j+m)/m := by
  let c := fun v => j+1+(j+m)/m-load (k^2) F v
  have vr : ∀ x, x<k^2 → Valid (k^2) (R x) :=
    fun x hx y h => s.bound x hx y (sub x hx h)
  obtain ⟨f,pick,space⟩ := capacities c vr (fun _ na ba _ nD bD cov =>
    feasible mp len cap na ba nD (expand s u deg ga mp large sub nd lo na ba nD bD cov))
  refine ⟨f,pick,fun v => ?_⟩
  have st := Nat.add_le_add_left (space v) (load (k^2) F v)
  have t := Nat.div_le_div_right (c:=m) (show j+m-1 ≤ j+m by omega)
  have b : load (k^2) F v ≤ j+(j+m-1)/m := cap v
  unfold c at st
  exact Nat.le_trans (extra v F f) (by omega)

theorem load_exact (m l : Nat) (mp : 0<m) : m*l+(m*l+m-1)/m=m*l+l := by
  rw [Nat.add_sub_assoc (by omega : 1 ≤ m), Nat.mul_add_div mp]
  rw [Nat.div_eq_of_lt (by omega : m-1<m),Nat.add_zero]

end E552.Balanced
