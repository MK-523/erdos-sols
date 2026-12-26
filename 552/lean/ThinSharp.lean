import PosCombLink

namespace E552.Thin
open E552.Defect E552.PosComb

variable {N d : Nat} {H : Rows}

/-- Removing all defect neighbors of a single vertex separates it from
the d(d−1) distinct vertices reached by a non-returning two-step walk. -/
theorem realized (s : Simple N H) (u : UniqueCommon N H)
    (reg : ∀ v, v<N → (H v).length=d) (hd : 2 ≤ d) {x : Nat} (hx : x<N) :
    ∃ B : List Nat, B.Nodup ∧ Valid N B ∧ Separated H [x] B ∧
      B.length+d = d*d ∧ 0<B.length := by
  let B := (V N).filter (fun y => decide (x ≠ y ∧ 0 < hits H (H x) y))
  have mem (y : Nat) : y ∈ B ↔ y<N ∧ x ≠ y ∧ 0 < hits H (H x) y := by
    simp only [B,V,List.mem_filter,List.mem_range,decide_eq_true_eq]
  have nb : B.Nodup := List.filter_sublist.nodup List.nodup_range
  have bb : Valid N B := fun y hy => ((mem y).mp hy).1
  have sep : Separated H [x] B := by
    intro a ha y hy
    obtain rfl := List.mem_singleton.mp ha
    obtain ⟨_,ne,pos⟩ := (mem y).mp hy
    exact ⟨ne,fun w => (Nat.ne_of_gt pos) (zero_common.mpr w.2)⟩
  have total : S (V N) (hits H (H x)) = d*d := by
    rw [hits_swap s (validV _) (s.bound x hx),← reg x hx,← S_const]
    refine S_eq fun v hv => ?_
    rw [hits_all s (s.bound x hx v hv),reg v (s.bound x hx v hv),reg x hx]
  have sum : S (V N) (hits H (H x)) =
      S (V N) (fun y => (if y ∈ B then 1 else 0) + (if y ∈ [x] then d else 0)) := by
    refine S_eq fun y hy => ?_
    have yb := validV N y hy
    by_cases ne : x = y
    · subst y
      have nxb : x ∉ B := fun w => ((mem x).mp w).2.1 rfl
      rw [if_neg nxb,if_pos (List.mem_singleton.mpr rfl),Nat.zero_add]
      unfold hits
      rw [List.filter_eq_self.mpr (by simp),reg x hx]
    have upper := common_le_one s u hx yb ne
    rw [if_neg (show y ∉ [x] from fun w => ne (List.mem_singleton.mp w).symm)]
    by_cases pos : 0 < hits H (H x) y
    · rw [if_pos ((mem y).mpr ⟨yb,ne,pos⟩)]
      omega
    · rw [if_neg (show y ∉ B from fun w => pos ((mem y).mp w).2.2)]
      omega
  have sub : B ⊆ V N := fun v hv => List.mem_range.mpr (bb v hv)
  have sub' : [x] ⊆ V N := by simp [V,hx]
  rw [total,S_add,← S_sub nb List.nodup_range sub (fun _ => 1),
    ← S_sub (by simp) List.nodup_range sub' (fun _ => d),
    S_const,S_const,Nat.mul_one,List.length_cons,List.length_nil,Nat.one_mul] at sum
  refine ⟨B,nb,bb,sep,sum.symm,?_⟩
  have large := Nat.mul_le_mul_right d hd
  omega

theorem sharp_cut (s : Simple N H) (u : UniqueCommon N H)
    (reg : ∀ v, v<N → (H v).length=d) (hd : 2 ≤ d) {x : Nat} (hx : x<N) :
    ∃ (B : List Nat) (h : Nat), B.Nodup ∧ Valid N B ∧ Separated H [x] B ∧
      0<B.length ∧ 1+B.length+h=N ∧ N+d=h+d*d+1 := by
  obtain ⟨B,nb,bb,sep,size,pos⟩ := realized s u reg hd hx
  have nd : (x::B).Nodup := List.nodup_cons.mpr
    ⟨fun w => (sep x (by simp) x w).1 rfl,nb⟩
  have sub : x::B ⊆ V N := by
    intro y hy
    apply List.mem_range.mpr
    rcases List.mem_cons.mp hy with rfl|w
    · exact hx
    · exact bb y w
  have len := nd.length_le_of_subset sub
  rw [List.length_cons,V,List.length_range] at len
  exact ⟨B,N-(1+B.length),nb,bb,sep,pos,by omega,by omega⟩

end E552.Thin
