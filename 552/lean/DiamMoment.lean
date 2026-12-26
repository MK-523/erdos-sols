import DiamBase

namespace E552.Diam
open E552.Defect E552.PosSpec

variable {N g k x y a p : Nat} {G : Rows}

private theorem mixed (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ v, v<N → (G v).length=g) (pos : 0<g) (hx : x<N) (hy : y<N) :
    hits G (D N G x) y + S (G y) (hits G (G x)) =
    g + (if x ∈ G y then g-1 else 0) := by
  have b := simple_D N G
  have d : S (G y) (fun z => if z ∈ [x] then g-1 else 0) =
      (if x ∈ G y then g-1 else 0) := by
    have sub : [x] ⊆ V N := by simp [V,hx]
    rw [row_sum s hy]
    have e := S_sub (by simp : [x].Nodup) List.nodup_range sub
      (fun v => if v ∈ G y then g-1 else 0)
    rw [S_cons] at e
    have e' : S [] (fun v => if v ∈ G y then g-1 else 0) = 0 := rfl
    rw [e',Nat.add_zero] at e
    rw [e]
    refine S_eq fun _ _ => ?_
    split <;> split <;> rfl
  rw [hits_row s hy (b.nodup x hx) (b.bound x hx),← S_add,← d,
    ← Nat.mul_one g,← deg y hy,← S_const,← S_add]
  refine S_eq fun z hz => ?_
  simp only [S_const, Nat.mul_one,deg y hy]
  have zb := s.bound y hy z hz
  by_cases e : x = z
  · subst z
    have gg : hits G (G x) x = g := by
      unfold hits
      rw [List.filter_eq_self.mpr (by simp),deg x hx]
    rw [if_neg (b.loopless x hx),if_pos (List.mem_singleton.mpr rfl),gg]
    omega
  rw [if_neg (show z ∉ [x] from fun w => e (List.mem_singleton.mp w).symm)]
  have le := common_le_one s u hx zb e
  by_cases h : hits G (G x) z = 0
  · rw [if_pos (mem_D.mpr ⟨zb,e,zero_common.mp h⟩)]
    omega
  · rw [if_neg (show z ∉ D N G x from fun he => h (zero_common.mpr (mem_D.mp he).2.2))]
    omega

theorem commute (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ v, v<N → (G v).length=g) (pos : 0<g) (hx : x<N) (hy : y<N) :
    hits (D N G) (G x) y = hits G (D N G x) y := by
  have b := simple_D N G
  have v := mixed s u deg pos hx hy
  have w := mixed s u deg pos hy hx
  have eq : hits (D N G) (G x) y = hits G (D N G y) x := by
    rw [hits_eq,hits_row s hx (b.nodup y hy) (b.bound y hy)]
  rw [hits_swap s (s.bound y hy) (s.bound x hx)] at v
  rw [eq]
  have iff' : x ∈ G y ↔ y ∈ G x := ⟨s.symm y hy x,s.symm x hx y⟩
  simp only [iff'] at v
  omega

private theorem second {Z : List Nat}  (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x < N → (G x).length = g) (nd : Z.Nodup) (bd : Valid N Z) :
    S (V N) (fun y => hits G Z y * hits G Z y) ≤ Z.length*(Z.length+(g-1)) := by
  rw [← weighted s bd, ← S_const]
  refine S_le fun x hx => ?_
  have xb := bd x hx
  rw [hits_swap s (s.bound x xb) bd]
  have sub : [x] ⊆ Z := by simp [hx]
  have h : S Z (hits G (G x)) ≤ S Z (fun y =>
      1 + if y ∈ [x] then g-1 else 0) := by
    refine S_le fun y hy => ?_
    by_cases e : x = y
    · subst y
      rw [if_pos (by simp)]
      have le : hits G (G x) x ≤ (G x).length := List.filter_sublist.length_le
      rw [deg x xb] at le
      omega
    · exact Nat.le_trans (common_le_one s u xb (bd y hy) e) (Nat.le_add_right _ _)
  rw [S_add, S_const, Nat.mul_one, ← S_sub (by simp) nd sub (fun _ => g-1),
    S_const, List.length_cons, List.length_nil, Nat.one_mul] at h
  exact h


theorem overlap_total (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ v, v<N → (G v).length=g) (pos : 0<g) (hx : x<N) :
    S (G x) (fun i => S (G x) (overlap N G i)) ≤
      (D N G x).length*((D N G x).length+(g-1)) := by
  have b := simple_D N G
  refine Nat.le_trans (Nat.le_of_eq ?_) (second s u deg (b.nodup x hx) (b.bound x hx))
  calc
    _ = S (G x) (fun i => S (D N G i) (hits (D N G) (G x))) := by
      refine S_eq fun i hi => ?_
      exact hits_swap b (s.bound x hx) (b.bound i (s.bound x hx i hi))
    _ = S (V N) (fun z => hits (D N G) (G x) z * hits (D N G) (G x) z) :=
      weighted b (s.bound x hx) _
    _ = _ := by
      refine S_eq fun z hz => ?_
      rw [commute s u deg pos hx (validV N z hz)]

theorem defect_cap (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ v,v<k^2 → (G v).length=g) (ga : g=k-a)
    (large : 1000*(a+1) ≤ k) (hx : x<k^2) :
    (D (k^2) G x).length + (g-1) ≤ 4*(a+1)*g := by
  have d := regular_D s u deg hx
  rw [← Int.natCast_mul] at d
  have w := Thin.small_loss (show a≤k by omega) ga
  have mul := Nat.mul_le_mul (show 2*a+1+1 ≤ 2*(a+1) by omega) (show k ≤ 2*g by omega)
  rw [Nat.add_mul, Nat.one_mul,show 2*(a+1)*(2*g) = 4*(a+1)*g by
    change _ = (2*2)*(a+1)*g; ac_rfl] at mul
  omega

theorem small_sum (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ v,v<k^2 → (G v).length=g) (ga : g=k-a)
    (large : 1000*(a+1) ≤ k) (hx : x<k^2) :
    S (G x) (fun i => S (G x) (overlap (k^2) G i)) ≤
      16*((a+1)^2)*(g*g) := by
  have h := defect_cap s u deg ga large hx
  refine Nat.le_trans (overlap_total s u deg (by omega) hx) ?_
  have e : (D (k^2) G x).length ≤ 4*(a+1)*g := by omega
  rw [show 16*((a+1)^2)*(g*g) = (4*(a+1)*g)*(4*(a+1)*g) by
    rw [Nat.pow_two]; change (4*4)*_*(g*g)=_; ac_rfl]
  exact Nat.mul_le_mul e h

end E552.Diam
