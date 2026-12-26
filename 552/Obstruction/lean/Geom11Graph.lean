import Geom11Square
import Base
namespace Square.Geom
open Square.Fault Classical
variable {α β : Type} {q h b t F k c : Nat} {I : α → β → Prop}
  {B X A : List α} {D Y C : List β}

open E552

noncomputable def diff (a b : Prop) : Nat := by
  classical
  exact if a ↔ b then 0 else 1

theorem per (z : α) (Y : List β) (I J : α → β → Prop) :
    wt (rev I) Y z ≤ wt (rev J) Y z + S Y (fun y => diff (I z y) (J z y)) := by
  rw [wt_eq,wt_eq,← S_add]
  refine S_le fun y _ => ?_
  by_cases a : I z y <;> by_cases b : J z y <;> simp [a,b,diff,rev]

noncomputable def distance (X : List α) (Y : List β) (I J : α → β → Prop) :=
  S X (fun x => S Y (fun y => diff (I x y) (J x y)))

theorem distance_dual (I J : α → β → Prop) (X : List α) (Y : List β) :
    distance Y X (rev I) (rev J) = distance X Y I J :=
  S_swap Y X (fun y x => diff (I x y) (J x y))

theorem dev_le {d : Nat} (I J : α → β → Prop) (X : List α) (Y : List β)
    (regular : ∀ z ∈ X, wt (rev J) Y z = d) :
    deviation d I X Y ≤ distance X Y I J := by
  refine S_le fun z hz => ?_
  have left := per z Y I J
  have right := per z Y J I
  have e : S Y (fun y => diff (J z y) (I z y)) = S Y (fun y => diff (I z y) (J z y)) := by
    refine S_eq fun y _ => ?_
    by_cases a : I z y <;> by_cases b : J z y <;> simp [a,b,diff]
  rw [e] at right
  have := regular z hz
  omega

theorem mapped {γ δ : Type} (I : α → β → Prop) (X : List γ) (Y : List δ)
    (P : γ → α) (Q : δ → β) (d : Nat) :
    deviation d I (X.map P) (Y.map Q) = deviation d (fun x y => I (P x) (Q y)) X Y := by
  have e (x) : wt (rev I) (Y.map Q) (P x) =
      wt (rev (fun v y => I (P v) (Q y))) Y x := by
    rw [wt_eq,wt_eq]; simp [S,List.map_map,rev,Function.comp_def]
  unfold deviation
  rw [S,List.map_map]
  simp only [Function.comp_def,e,S]

theorem map_no {A : Nat → α} {N : Nat}
    (inj : ∀ x, x<N → ∀ y, y<N → A x = A y → x = y) :
    ((List.range N).map A).Nodup :=
  List.pairwise_map.mpr (List.nodup_range.imp_of_mem fun hx hy ne e =>
    ne (inj _ (List.mem_range.mp hx) _ (List.mem_range.mp hy) e))

theorem regular_dist {d N : Nat} {G : Rows} (s : Simple N G)
    (deg : ∀ x, x<N → (G x).length=d)
    (R : Nat → Nat → Prop) (eq : ∀ x, x<N → ∀ y, y<N → (R x y ↔ y ∈ G x))
    (x) (hx : x ∈ List.range N) :
    wt (rev R) (List.range N) x = d := by
  have xb := List.mem_range.mp hx
  have h : (part (List.range N) (R x)).Perm (G x) := by
    refine (List.perm_ext_iff_of_nodup (ndPart List.nodup_range _) (s.nodup _ xb)).mpr ?_
    intro y
    rw [memPart,List.mem_range]
    exact ⟨fun u => (eq _ xb _ u.1).mp u.2,fun z =>
      ⟨s.bound x xb y z,(eq _ xb _ (s.bound x xb y z)).mpr z⟩⟩
  exact h.length_eq.trans (deg x xb)

/-- Ordered mismatches include missing incidences as well as extra ones,
    including possible diagonal incidences. No common-neighbor hypothesis
    or polarity is needed. -/
theorem graph_bound {G : Rows} (p : Plane (k+c) I)
    (pa : Size (fun _ : α => True) ((k+c)*(k+c)+(k+c)+1))
    (pb : Size (fun _ : β => True) ((k+c)*(k+c)+(k+c)+1))
    (P : Nat → α) (Q : Nat → β)
    (ip : ∀ x, x<k^2 → ∀ y, y<k^2 → P x = P y → x = y)
    (iq : ∀ x, x<k^2 → ∀ y, y<k^2 → Q x = Q y → x = y)
    (s : Simple (k^2) G) (deg : ∀ x, x<k^2 → (G x).length=k-c)
    (small : 2048≤c) (kl : c≤k) (large : 512*(2*c+1)^6 ≤ k+c) :
    (2*c+1)^2*(k+c+1) ≤ 16*distance (List.range (k^2)) (List.range (k^2))
      (fun x y => I (P x) (Q y)) (fun x y => y ∈ G x) := by
  let J := fun x y => I (P x) (Q y)
  let R := fun x y => y ∈ G x
  let Z := List.range (k^2)
  have a := dev_le J R Z Z (regular_dist s deg R (fun _ _ _ _ => Iff.rfl))
  have b := dev_le (rev J) (rev R) Z Z (regular_dist s deg (rev R)
    (fun x xb y yb => ⟨s.symm y yb x,s.symm x xb y⟩))
  rw [distance_dual] at b
  apply square_bound p pa pb (map_no ip) (map_no iq) (by simp) (by simp) small kl large
  · rw [mapped]; exact a
  · rw [mapped]; exact b

end Square.Geom
#print axioms Square.Geom.graph_bound
