import PresCollide
import RegMix
import PresGrow

namespace E552.Pres
open E552.Defect E552.Reg
variable {G R : Rows} {req : Nat → Nat} {x v n d k C q M : Nat}


theorem Sub.unique (r : Sub n G R req) (u : UniqueCommon n G) : UniqueCommon n R := by
  intro i hi j hj ne a p q' b m l
  exact u i hi j hj ne a (r.2.1 i hi p) (r.2.1 j hj q') b (r.2.1 i hi m) (r.2.1 j hj l)

theorem expand6 {A : List Nat} (s : Simple (k^2) R) (u : UniqueCommon (k^2) R)
    (lo : ∀ x, x < k^2 → d ≤ (R x).length)
    (nd : A.Nodup) (bd : Valid (k^2) A) (hk : 0 < k)
    (hd : 100*k ≤ 101*d) (sz : k ≤ 6*A.length) :
    ∃ B : List Nat, B.Nodup ∧ Valid (k^2) B ∧ k^2 ≤ 8*B.length ∧
      ∀ b ∈ B, ∃ a ∈ A, b ∈ R a := by
  let B := (V (k^2)).filter (fun y => decide (0 < hits R A y))
  have mem (y) : y ∈ B ↔ y < k^2 ∧ ∃ x ∈ A, x ∈ R y := by
    simp only [B,V,List.mem_filter,List.mem_range,decide_eq_true_eq,hit_pos]
  have nb : B.Nodup := List.filter_sublist.nodup List.nodup_range
  have bb : Valid (k^2) B := fun y hy => ((mem y).mp hy).1
  let t := min k d
  have low : ∀ x, x < k^2 → t ≤ (R x).length :=
    fun x hx => Nat.le_trans (Nat.min_le_right k d) (lo x hx)
  have cover := neighborhood_bound s u low nd bd nb bb
    (fun x hx y e => (mem y).mpr ⟨s.bound x (bd x hx) _ e,x,hx,s.symm x (bd x hx) y e⟩)
  refine ⟨B,nb,bb,?_,?_⟩
  · have ap : 0 < A.length := by omega
    have ht : 100*k ≤ 101*t := by unfold t; omega
    have le : A.length+t ≤ 7*A.length := by unfold t; omega
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 100*100) ap)
    calc
      _ = A.length*((100*k)*(100*k)) := by rw [Nat.pow_two]; ac_rfl
      _ ≤ A.length*((101*t)*(101*t)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ht ht)
      _ = (101*101)*(A.length*(t*t)) := by ac_rfl
      _ ≤ (101*101)*(B.length*(A.length+t)) := Nat.mul_le_mul_left _ cover
      _ ≤ (101*101)*(B.length*(7*A.length)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)
      _ = (101*101*7)*(A.length*B.length) := by ac_rfl
      _ ≤ (100*100*8)*(A.length*B.length) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ac_rfl
  · intro y hy
    obtain ⟨yb,x,hx,e⟩ := (mem _).mp hy
    exact ⟨x,hx,s.symm _ yb _ e⟩

theorem reach6 {B F : List Nat} {T : Nat}
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) R) (r : Stable (k^2) G R req 5)
    (mn : ∀ x, x < k^2 → d ≤ req x)
    (lo : ∀ x, x < k^2 → req x+1 ≤ (G x).length) (hi : ∀ x, x < k^2 → (G x).length ≤ req x+C)
    (hx : x<k^2) (t : Spare req R x)
    (nd : B.Nodup) (bd : Valid (k^2) B) (xf : x ∈ F)
    (arms : ∀ b ∈ B, b ≠ x ∧ ∃ a ∈ R x, Free G R a b)
    (hk : 0<k) (hd : 100*k≤101*d) (sz : k≤6*B.length)
    (num : ∀ a b : Nat, k^2 ≤ 8*a → a ≤ C*(b+F.length)+F.length → k^2 ≤ T*b) :
    ∃ Y : List Nat, Y.Nodup ∧ Valid (k^2) Y ∧ k^2 ≤ T*Y.length ∧
      ∀ y ∈ Y, y ∉ F ∧ ∃ b ∈ B, ∃ c ∈ R b, c ∉ F ∧ Free G R c y := by
  obtain ⟨A,na,ba,la,ma⟩ := expand6 r.1.1 u
    (fun x hx => Nat.le_trans (mn x hx) (r.1.2.2 x hx)) nd bd hk hd sz
  let D := A.filter fun x => decide (x ∉ F)
  have md (c) : c ∈ D ↔ c ∈ A ∧ c ∉ F := by simp [D]
  have sub : A ⊆ D ++ F := by
    intro c hc
    by_cases f : c ∈ F
    · exact List.mem_append.mpr (.inr f)
    · exact List.mem_append.mpr (.inl ((md c).mpr ⟨hc,f⟩))
  have tightD (c) (m : c ∈ D) : (R c).length = req c := by
    obtain ⟨ca,cf⟩ := (md c).mp m
    obtain ⟨b,bb,bc⟩ := ma _ ca
    obtain ⟨bx,a,ea,ab⟩ := arms _ bb
    have hc := ba _ ca
    apply Classical.byContradiction
    intro no
    have u' := r.1.2.2 c hc
    have swap' : Two req R x c := ⟨t,by unfold Spare; omega,fun h => False.elim (cf (h ▸ xf))⟩
    obtain ⟨S,r',t',e',_⟩ := shift s r hx hc swap' ea ab
    have ec := e' b c bc ⟨Or.inl bx, Or.inr (fun h => cf (h.symm ▸ xf))⟩
    exact (Nat.ne_of_gt t'.2.1) (tight r' (bd _ bb) t'.1 ec)
  obtain ⟨Y,ny,by',ly,my⟩ := grow s r.1 lo hi (A:=D) (List.filter_sublist.nodup na)
    (fun c hc => ba c ((md c).mp hc).1) tightD F
  have al := na.length_le_of_subset sub
  rw [List.length_append] at al
  refine ⟨Y,ny,by',num A.length Y.length la (by omega),?_⟩
  intro y hy
  obtain ⟨yf,c,cd,cy⟩ := my _ hy
  obtain ⟨ca,cf⟩ := (md c).mp cd
  obtain ⟨b,bb,bc⟩ := ma _ ca
  exact ⟨yf,b,bb,c,bc,cf,cy⟩

end E552.Pres
