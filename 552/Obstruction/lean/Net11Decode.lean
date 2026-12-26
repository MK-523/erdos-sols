import Synthesis

namespace E552.Network
open E552.Defect E552.PosSpec
variable {N g d p x i : Nat} {G H T : Rows}

/-- Recover labels of the deleted edges directly from H and the target sets. -/
def decoded (N p : Nat) (H T : Rows) (x : Nat) :=
  (V N).filter fun i => decide (p < hits H (T x) i)

theorem mem_decoded :
    i ∈ decoded N p H T x ↔ i<N ∧ p < hits H (T x) i := by
  simp [decoded, V]

theorem covered_row (sh : Simple N H) (sub : ∀ x, x<N → H x ⊆ G x)
    (ib : i<N) (ix : i ∈ Pres.Minus G H x) : H i ⊆ L N G H x := by
  intro v hv
  have vb := sh.bound i ib v hv
  have iv := sh.symm i ib v hv
  exact mem_L.mpr ⟨vb,fun e => (Pres.minus_mem.mp ix).2 (e.symm ▸ iv),i,ix,sub v vb iv⟩

theorem exact_score (sh : Simple N H) (sub : ∀ x, x<N → H x ⊆ G x)
    (reg : ∀ x, x<N → (H x).length=d)
    (ib : i<N) (ix : i ∈ Pres.Minus G H x) : hits H (L N G H x) i = d := by
  rw [hits_row sh ib (nodup_L _ _ _ _) bound_L]
  have eq := covered_row sh sub ib ix
  rw [S_eq (g:=fun _ => 1) (fun v hv => if_pos (eq hv)),S_const,Nat.mul_one,reg _ ib]

/-- A row which is not deleted has at most p common entries with the targets. -/
theorem small_score (s : Simple N G) (u : UniqueCommon N G)
    (sh : Simple N H) (sub : ∀ x, x<N → H x ⊆ G x)
    (xb : x<N) (ib : i<N) (miss : i ∉ Pres.Minus G H x) :
    hits H (L N G H x) i ≤ (Pres.Minus G H x).length := by
  let W := (L N G H x).filter fun v => decide (v ∈ H i)
  have n : W.Nodup := List.filter_sublist.nodup (nodup_L _ _ _ _)
  have sw : W ⊆ H i := fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2
  have bw : Valid N W := fun v hv => sh.bound i ib v (sw hv)
  have bp : Valid N (Pres.Minus G H x) := fun j hj => s.bound x xb j (Pres.minus_mem.mp hj).1
  calc
    hits H (L N G H x) i = S W (fun _ => 1) := by rw [S_const,Nat.mul_one]; rfl
    _ ≤ S W (hits G (Pres.Minus G H x)) := by
      refine S_le fun v hv => ?_
      exact hit_pos.mpr (mem_L.mp (List.mem_filter.mp hv).1).2.2
    _ = S (Pres.Minus G H x) (hits G W) := hits_swap s bw bp
    _ ≤ S (Pres.Minus G H x) (fun _ => 1) := by
      refine S_le fun j hj => ?_
      have z : W.filter (fun v => decide (v ∈ G j)) ⊆
          (G i).filter (fun v => decide (v ∈ G j)) := fun v hv =>
        List.mem_filter.mpr ⟨sub i ib (sw (List.mem_filter.mp hv).1),(List.mem_filter.mp hv).2⟩
      exact Nat.le_trans ((List.filter_sublist.nodup n).length_le_of_subset z)
        (common_le_one s u ib (bp j hj) (fun eq => miss (eq.symm ▸ hj)))
    _ = _ := by rw [S_const,Nat.mul_one]

theorem decoded_correct (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (sh : Simple N H)
    (sub : ∀ x, x<N → H x ⊆ G x) (reg : ∀ x, x<N → (H x).length=d)
    (loss : g=d+p) (large : p<d) (xb : x<N) :
    (Pres.Minus G H x).Perm (decoded N p H (L N G H) x) := by
  obtain ⟨sp,lp⟩ := Pres.minus s sh sub
  apply (List.perm_ext_iff_of_nodup (sp.nodup x xb) (List.filter_sublist.nodup List.nodup_range)).mpr
  intro j
  rw [List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · intro e
    have jb := sp.bound x xb j e
    exact ⟨jb,by rw [exact_score sh sub reg jb e]; exact large⟩
  · rintro ⟨jb,high⟩
    apply Classical.byContradiction
    intro miss
    have lo := small_score s u sh sub xb jb miss
    have eq := lp x xb
    rw [deg x xb,reg x xb] at eq
    omega

theorem recover_input (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (sh : Simple N H)
    (sub : ∀ x, x<N → H x ⊆ G x) (reg : ∀ x, x<N → (H x).length=d)
    (loss : g=d+p) (large : p<d) (xb : x<N) :
    (G x).Perm (H x ++ decoded N p H (L N G H) x) := by
  have dec := decoded_correct s u deg sh sub reg loss large xb
  have nd : (H x ++ Pres.Minus G H x).Nodup := by
    exact List.nodup_append.mpr ⟨sh.nodup x xb,(Pres.minus s sh sub).1.nodup x xb,
      fun v hv w hw e => (Pres.minus_mem.mp hw).2 (e ▸ hv)⟩
  refine List.Perm.trans ?_ (List.Perm.append_left _ dec)
  apply (List.perm_ext_iff_of_nodup (s.nodup x xb) nd).mpr
  intro j
  rw [List.mem_append,Pres.minus_mem]
  by_cases e : j ∈ H x <;> simp [e]
  exact sub x xb e

#print axioms decoded_correct
#print axioms recover_input
end E552.Network
