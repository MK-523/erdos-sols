import Gap
namespace IntegerPaths
open List
variable {T E W : Steps} {m M : Int}

theorem above_order (h : Pos E) (nd : E.Nodup) (hm : 0 < M) (he : M < E.sum) :
    ∃ X, X.Perm E ∧ M ∉ V 0 X := by
  have a := avoidAux (f := -1) (g := M) (x := 0) _ (Nat.le_refl _) h nd
    (by omega) (by omega) (by omega) (by omega)
  rcases a with ⟨X,hx,hf⟩|⟨a,b,hp,ha,_⟩
  · exact ⟨X,hx,hf.2⟩
  · have hh := (pos_perm hp h).hd
    omega

theorem reverse_arm (h : Arm W (M-1)) (s : Int) :
    Walk (neg W.reverse) (s+W.sum) s s (s+M-1) := by
  have g := Walk.move h s
  simp only [Int.add_zero] at g
  refine ⟨by rw [neg_sum,sum_reverse]; omega,?_,?_⟩
  · rw [Vback]
    exact (reverse_perm _).symm.nodup g.simple
  · intro x hx
    rw [Vback,mem_reverse] at hx
    have := g.bound x hx
    omega

theorem outside (hm : 0 < M) (hp : M ≤ m) (h : Pos E) (he : M < E.sum)
    (miss : M ∉ V 0 E) (hw : Arm W (M-1)) :
    Solved m E.sum ((-M :: (E++W)) ++ M :: neg W.reverse) := by
  have h1 := Walk.move (Arm.prefix hw h) (-M)
  rw [Int.add_zero] at h1
  have h2 : 0 ∉ V (-M) (E++W) := by
    intro ht
    rw [show -M = -M+(0:Int) by omega, Vtranslate] at ht
    obtain ⟨x,hx,hxe⟩ := mem_map.mp ht
    rw [V_app,mem_append] at hx
    rcases hx with hx|hx
    · exact miss (by rwa [show M = x by omega])
    · have h3 := Walk.move hw E.sum
      rw [Int.add_zero] at h3
      rw [Int.zero_add] at hx
      have := h3.bound x (mem_of_mem_tail hx)
      omega
  have h3 : Walk (-M :: (E++W)) 0 (-M+(E++W).sum) (-m) (E.sum-1) := by
    apply Walk.pre
    · rw [Int.zero_add]
      exact h1.widen (by omega) (by omega)
    · rwa [Int.zero_add]
    · omega
  have h4 : Walk (neg W.reverse) (-M+(E++W).sum+M) E.sum E.sum (m+E.sum) := by
    rw [sum_append, show -M+(E.sum+W.sum)+M = E.sum+W.sum by omega]
    exact (reverse_arm hw _).widen (by omega) (by omega)
  exact (Has.bridge ⟨_,Perm.refl _,h3⟩ ⟨_,Perm.refl _,h4⟩ (by omega)).solved


/-- Any number of positive extras of total above the largest pair.
The smaller paired magnitudes are supplied in decreasing order. -/
theorem extras_above_pairs (hm : 0 < M) (hp : M ≤ m) (h : Pos E)
    (nd : E.Nodup) (he : M < E.sum) (ht : Dec (M-1) T) :
    Solved m E.sum (-M :: M :: (E ++ (T ++ neg T))) := by
  obtain ⟨X,pr,miss⟩ := above_order h nd hm he
  have heq := sum_perm pr
  have hsol := outside hm hp (pos_perm pr h) (by omega) miss (zigarm ht)
  rw [heq] at hsol
  apply hsol.transfer
  rw [cons_append]
  apply Perm.cons
  apply (perm_middle (l₁ := X++zig T) (l₂ := neg (zig T).reverse) (a := M)).trans
  apply Perm.cons
  rw [append_assoc]
  have pn : (neg (zig T).reverse).Perm (neg (zig T)) :=
    (reverse_perm _).map (fun z : Int => -z)
  exact pr.append ((Perm.append_left _ pn).trans (ziglabels T))

#print axioms extras_above_pairs
end IntegerPaths

