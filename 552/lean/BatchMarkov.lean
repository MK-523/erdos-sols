import BatchBase
import DiamMoment

namespace E552.Batch
open E552.Defect E552.Diam E552.PosSpec
variable {N k a g t x i j : Nat} {G : Rows} {L F : List Nat}

def rowCost (N : Nat) (G : Rows) (x i : Nat) :=
  S (G x) (overlap N G i)

def stepCost (N : Nat) (G : Rows) (F : List Nat) (j : Nat) :=
  S F (fun i => overlap N G i j)

def light (N : Nat) (G : Rows) (a x i : Nat) :=
  rowCost N G x i ≤ 128*(a+1)^2*(G x).length

instance (N : Nat) (G : Rows) (a x i : Nat) : Decidable (light N G a x i) := by
  unfold light; infer_instance

def permits (N : Nat) (G : Rows) (a x : Nat) (F : List Nat) : List Nat :=
  (G x).filter fun i => decide (i ∉ F ∧ light N G a x i ∧
    stepCost N G F i ≤ 1024*(a+1)^2*(max F.length 1))

theorem permits_iff : i ∈ permits N G a x F ↔ i ∈ G x ∧ i ∉ F ∧ light N G a x i ∧
    stepCost N G F i ≤ 1024*(a+1)^2*(max F.length 1) := by
  simp [permits]

private theorem markov (L : List Nat) (f : Nat → Nat) (m : Nat) (hm : 0<m)
    (b : 8*S L f ≤ m*L.length) :
    8*S L (fun x => if m < f x then 1 else 0) ≤ L.length := by
  have cut : S L (fun x => m * (if m < f x then 1 else 0)) ≤ S L f := by
    refine S_le fun x _ => ?_
    split <;> simp <;> omega
  rw [S_mul] at cut
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [Nat.mul_left_comm m 8]
  omega

private theorem eligible {f h : Nat → Nat} {m b : Nat}
    (nd : L.Nodup) (small : 4*F.length ≤ L.length)
    (hm : 0<m) (hb : 0<b)
    (low : 8*S L f ≤ m*L.length) (high : 8*S L h ≤ b*L.length) :
    L.length ≤ 2*(L.filter fun x => decide (x ∉ F ∧ f x ≤ m ∧ h x ≤ b)).length := by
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
  rw [S_const,Nat.mul_one,S_add,S_add,S_add] at bound
  omega

/-- At least half the row remains eligible when a small previous sample
has bounded total overlap with the whole row. -/
theorem many_eligible (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ v,v<k^2 → (G v).length=g) (ga : g=k-a)
    (large : 1000*(a+1) ≤ k) (hx : x<k^2)
    (room : 4*F.length ≤ g) (lit : ∀ i ∈ F, light (k^2) G a x i) :
    (G x).length ≤ 2*(permits (k^2) G a x F).length := by
  have al : 0<(a+1)^2 := Nat.pow_pos (by omega)
  have gl : 0<(G x).length := by rw [deg _ hx]; omega
  have m := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 128) al) gl
  have b := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 1024) al) (show 0 < max F.length 1 by omega)
  have r : 4*F.length ≤ (G x).length := by rw [deg _ hx]; exact room
  refine eligible (f:=rowCost (k^2) G x) (h:=stepCost (k^2) G F) (s.nodup x hx) r m b ?_ ?_
  · have e := small_sum s u deg ga large hx
    rw [deg x hx]
    exact Nat.le_trans (Nat.mul_le_mul_left 8 e) (Nat.le_of_eq (by
      change 8*_=(8*16)*_*_*_
      ac_rfl))
  · have sum : S F (rowCost (k^2) G x) ≤ F.length*(128*(a+1)^2*(G x).length) := by
      rw [← S_const]
      exact S_le lit
    unfold stepCost
    rw [S_swap]
    have e := Nat.le_trans sum (Nat.mul_le_mul_right _ (show F.length ≤ max F.length 1 by omega))
    exact Nat.le_trans (Nat.mul_le_mul_left 8 e) (Nat.le_of_eq (by
      change 8*_=(8*128)*_*_*_
      ac_rfl))

end E552.Batch
