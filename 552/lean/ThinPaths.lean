import ThinPathsBase

namespace E552.Thin
open E552.Defect

variable {N g x y z k c : Nat} {G : Rows}

private theorem mid_mem (pos : 0 < hits G (G x) z) :
    mid G x z ∈ G x ∧ mid G x z ∈ G z := by
  let M := (G x).filter (fun v => decide (v ∈ G z))
  have w : mid G x z ∈ M := by
    change M.headD 0 ∈ M
    change 0 < M.length at pos
    cases e : M with
    | nil => rw [e] at pos; exact False.elim (Nat.ne_of_gt pos rfl)
    | cons v T => simp
  exact ⟨(List.mem_filter.mp w).1, of_decide_eq_true (List.mem_filter.mp w).2⟩

private theorem mid_bound (s : Simple N G) (hx : x<N) (z : Nat) : mid G x z < N := by
  let M := (G x).filter (fun v => decide (v ∈ G z))
  by_cases w : 0 < hits G (G x) z
  · exact s.bound x hx _ (mid_mem w).1
  · change M.headD 0 < N
    change ¬ 0 < M.length at w
    rw [List.length_eq_zero_iff.mp (show M.length = 0 by omega)]
    change 0 < N
    omega

private theorem local_paths (s : Simple N G) (u : UniqueCommon N G)
    (reg : ∀ v, v<N → (G v).length = g)
    (hx : x<N) (hy : y<N) (ne : x ≠ y) (hz : z<N) :
    hits G (G x) z + hits G (G y) z ≤
      1 + (if z ∈ paths N G x y then 1 else 0) +
      (if z ∈ [x] then g else 0) + (if z ∈ [y] then g else 0) +
      (if z ∈ G x then 1 else 0) + (if z ∈ G y then 1 else 0) +
      (if z ∈ G (mid G x y) then 1 else 0) := by
  by_cases xz : x = z
  · subst z
    have lo := common_le_one s u hy hx (Ne.symm ne)
    have hi : hits G (G x) x ≤ g := by
      rw [← reg x hx]
      exact List.filter_sublist.length_le
    rw [if_pos (List.mem_singleton.mpr rfl)]
    omega
  have xu := common_le_one s u hx hz xz
  by_cases yz : y = z
  · subst z
    have hi : hits G (G y) y ≤ g := by
      rw [← reg y hy]
      exact List.filter_sublist.length_le
    rw [if_pos (List.mem_singleton.mpr rfl)]
    omega
  have yu := common_le_one s u hy hz yz
  by_cases q : hits G (G x) z + hits G (G y) z ≤ 1
  · omega
  obtain ⟨ux,uz⟩ := mid_mem (show 0 < hits G (G x) z by omega)
  obtain ⟨py,pz⟩ := mid_mem (show 0 < hits G (G y) z by omega)
  by_cases uy : mid G x z = y
  · rw [if_pos (s.symm z hz y (uy ▸ uz))]
    omega
  by_cases px : mid G y z = x
  · rw [if_pos (s.symm z hz x (px ▸ pz))]
    omega
  by_cases up : mid G x z = mid G y z
  · have uy' : mid G x z ∈ G y := up.symm ▸ py
    have pos : 0 < hits G (G x) y := by
      exact Nat.pos_of_ne_zero fun zero => zero_common.mp zero ⟨_,ux,uy'⟩
    obtain ⟨vx,vy⟩ := mid_mem pos
    have e := u x hx y hy ne _ ux uy' _ vx vy
    rw [if_pos (s.symm z hz (mid G x y) (e ▸ uz))]
    omega
  rw [if_pos (paths_iff.mpr ⟨hz,xz,yz,uy,px,up,ux,uz,py,pz⟩)]
  omega

private theorem path_ticks {A : List Nat} (nd : A.Nodup) (ba : Valid N A) (c : Nat) :
    S (V N) (fun z => if z ∈ A then c else 0) = A.length*c := by
  rw [← S_sub nd List.nodup_range (show A ⊆ V N from
    fun x hx => List.mem_range.mpr (ba x hx)) (fun _ => c), S_const]

private theorem path_count (s : Simple N G) (u : UniqueCommon N G)
    (reg : ∀ v, v<N → (G v).length = g)
    (hx : x<N) (hy : y<N) (ne : x ≠ y) :
    2*(g*g) ≤ N+(paths N G x y).length+5*g := by
  have sum := S_le (C:=V N) (fun z hz => local_paths s u reg hx hy ne (validV N z hz))
  have first (a : Nat) (ha : a<N) : S (V N) (hits G (G a)) = g*g := by
    rw [hits_swap s (validV _) (s.bound a ha),← reg a ha, ← S_const]
    refine S_eq fun b hb => ?_
    rw [hits_all s (s.bound a ha b hb),reg a ha,reg b (s.bound a ha b hb)]
  have tick (a : Nat) (ha : a<N) : S (V N) (fun z => if z ∈ [a] then g else 0) = g := by
    rw [path_ticks (by simp) (show Valid N [a] by simp [Valid,ha])]
    simp
  have row (a : Nat) (ha : a<N) : S (V N) (fun z => if z ∈ G a then 1 else 0) = g := by
    rw [path_ticks (s.nodup a ha) (s.bound a ha), reg a ha, Nat.mul_one]
  have bp : Valid N (paths N G x y) := fun _ h => (paths_spec h).1
  simp only [S_add, S_const, V, List.length_range, Nat.mul_one] at sum
  rw [first x hx,first y hy,tick x hx,tick y hy,row x hx,row y hy,
    row _ (mid_bound s hx y),path_ticks (paths_nodup _ _ _ _) bp, Nat.mul_one] at sum
  omega

theorem paths_many (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (reg : ∀ v, v<k^2 → (G v).length = k-c) (big : 1000*(c+1) ≤ k)
    (hx : x<k^2) (hy : y<k^2) (ne : x ≠ y) :
    k^2 ≤ 2*(paths (k^2) G x y).length := by
  have p := path_count s u reg hx hy ne
  have h := Nat.mul_le_mul (show 9*k ≤ 10*(k-c) by omega)
    (show 9*k ≤ 10*(k-c) by omega)
  have b := Nat.mul_le_mul_right k (show 1000 ≤ k by omega)
  rw [Nat.pow_two] at p ⊢
  rw [show 9*k*(9*k)=81*(k*k) by change _ = (9*9)*(k*k); ac_rfl,
    show 10*(k-c)*(10*(k-c))=100*((k-c)*(k-c)) by
      change _ = (10*10)*((k-c)*(k-c)); ac_rfl] at h
  omega

end E552.Thin
