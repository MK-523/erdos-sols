import BatchMarkov

namespace E552.Balanced
open E552.Batch E552.Defect E552.Diam E552.PosSpec
variable {q N k a g t x i j : Nat} {G : Rows} {L F : List Nat}

def light (N : Nat) (G : Rows) (q a x i : Nat) :=
  rowCost N G x i ≤ 1024*q*(a+1)^2*(G x).length

instance (N : Nat) (G : Rows) (q a x i : Nat) : Decidable (light N G q a x i) := by
  unfold light; infer_instance

def permits (N : Nat) (G : Rows) (q a x : Nat) (F : List Nat) : List Nat :=
  (G x).filter fun i => decide (i ∉ F ∧ light N G q a x i ∧
    stepCost N G F i ≤ 65536*q*q*(a+1)^2*(max F.length 1))

theorem permits_iff : i ∈ permits N G q a x F ↔ i ∈ G x ∧ i ∉ F ∧ light N G q a x i ∧
    stepCost N G F i ≤ 65536*q*q*(a+1)^2*(max F.length 1) := by
  simp [permits]

private theorem markov (L : List Nat) (f : Nat → Nat) (m : Nat) (hm : 0<m)
    (b : (64*q)*S L f ≤ m*L.length) :
    (64*q)*S L (fun x => if m < f x then 1 else 0) ≤ L.length := by
  have cut : S L (fun x => m * (if m < f x then 1 else 0)) ≤ S L f := by
    refine S_le fun x _ => ?_
    split <;> simp <;> omega
  rw [S_mul] at cut
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [Nat.mul_left_comm m (64*q)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ cut) b

private theorem eligible {f h : Nat → Nat} {m b : Nat}
    (nd : L.Nodup) (small : 100*q*F.length ≤ L.length)
    (hm : 0<m) (hb : 0<b)
    (low : (64*q)*S L f ≤ m*L.length) (high : (64*q)*S L h ≤ b*L.length) :
    (8*q)*L.length ≤ (8*q)*(L.filter fun x => decide (x ∉ F ∧ f x ≤ m ∧ h x ≤ b)).length + L.length := by
  have first := markov L f m hm low
  have second := markov L h b hb high
  have old : S L (fun x => if x ∈ F then 1 else 0) ≤ F.length := by
    rw [S_mem]
    exact (List.filter_sublist.nodup nd).length_le_of_subset
      (fun _ hv => of_decide_eq_true (List.mem_filter.mp hv).2)
  have bound : S L (fun _ => 1) ≤ S L (fun x =>
      (if x ∈ F then 1 else 0) + (if m < f x then 1 else 0) +
      (if b < h x then 1 else 0) +
      (if x ∉ F ∧ f x ≤ m ∧ h x ≤ b then 1 else 0)) := by
    refine S_le fun x _ => ?_
    by_cases ox : x ∈ F
    · rw [if_pos ox]; omega
    by_cases fx : m < f x
    · rw [if_pos fx]; omega
    by_cases hx : b < h x
    · rw [if_pos hx]; omega
    rw [if_pos (show x ∉ F ∧ f x ≤ m ∧ h x ≤ b from ⟨ox,by omega,by omega⟩)]
    omega
  have filt := S_filter L (fun x => decide (x ∉ F ∧ f x ≤ m ∧ h x ≤ b)) (fun _ => 1)
  simp only [S_const,Nat.mul_one,decide_eq_true_eq] at filt
  rw [S_const,Nat.mul_one,S_add,S_add,S_add,← filt] at bound
  have step := Nat.mul_le_mul_left q bound
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at step
  have prev := Nat.mul_le_mul_left q old
  rw [Nat.mul_assoc] at first second small
  rw [Nat.mul_assoc,Nat.mul_assoc]
  omega

/-- All but a small fraction of the row remains eligible when a small previous sample
has bounded total overlap with the whole row. -/
theorem many_eligible (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ v,v<k^2 → (G v).length=g) (ga : g=k-a)
    (pq : 0<q) (large : 1000*(a+1) ≤ k) (hx : x<k^2)
    (room : 100*q*F.length ≤ g) (lit : ∀ i ∈ F, light (k^2) G q a x i) :
    (8*q)*(G x).length ≤ (8*q)*(permits (k^2) G q a x F).length + (G x).length := by
  have al : 0<(a+1)^2 := Nat.pow_pos (by omega)
  have gl : 0<(G x).length := by rw [deg _ hx]; omega
  have m := Nat.mul_pos (Nat.mul_pos (by omega : 0 < 1024*q) al) gl
  have b := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (show 0<65536*q by omega) pq) al) (show 0 < max F.length 1 by omega)
  have r : 100*q*F.length ≤ (G x).length := by rw [deg _ hx]; exact room
  refine eligible (f:=rowCost (k^2) G x) (h:=stepCost (k^2) G F) (s.nodup x hx) r m b ?_ ?_
  · have e := small_sum s u deg ga large hx
    rw [deg x hx]
    exact Nat.le_trans (Nat.mul_le_mul_left (64*q) e) (Nat.le_of_eq (by
      change _=(64*16)*q*((a+1)^2)*g*g
      ac_rfl))
  · have sum : S F (rowCost (k^2) G x) ≤ F.length*(1024*q*(a+1)^2*(G x).length) := by
      rw [← S_const]
      exact S_le lit
    unfold stepCost
    rw [S_swap]
    have e := Nat.le_trans sum (Nat.mul_le_mul_right _ (show F.length ≤ max F.length 1 by omega))
    exact Nat.le_trans (Nat.mul_le_mul_left (64*q) e) (Nat.le_of_eq (by
      change _=(64*1024)*q*q*((a+1)^2)*(max F.length 1)*(G x).length
      ac_rfl))

end E552.Balanced
