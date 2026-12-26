import Spec11Variance
namespace E552.Cut11
open E552.Defect E552.PosSpec
set_option maxHeartbeats 1400000
variable {n d : Nat} {G : Rows} {f : Nat → Int} {r : Int}

theorem cost (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (h : Signing n f) :
    Z (V n) (fun x => f x*defect n G f x) + r*n = 2*(mono n G f : Int) := by
  have a : form n G r f = 2*(mono n G f : Int) := by
    rw [← cnt_sum,← zmul]
    refine zeq fun x hx => ?_
    rw [sign_plus s u deg sz h (List.mem_range.mp hx)]
    unfold charge
    rcases h _ (List.mem_range.mp hx) with b|b <;> rw [b] <;> grind only
  rw [form_eq,unit_norm h] at a
  exact a

private theorem delta {x : Nat} (hx : x<n) (f : Nat → Int) (b : Int) :
    Z (V n) (fun y => (if y=x then b else 0)*f y) = b*f x := by
  have sub : [x] ⊆ V n := by simp [hx,V]
  have eq := zsub (by simp : [x].Nodup) List.nodup_range sub (fun y => b*f y)
  rw [zcons,show Z [] (fun y => b*f y)=0 by rfl,Int.add_zero] at eq
  rw [eq]
  refine zeq fun y _ => ?_
  by_cases a : y=x <;> simp [a]

theorem better (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (h : Signing n f)
    {x : Nat} (hx : x<n) (large : r < 2*count n G f x) :
    ∃ g : Nat → Int, Signing n g ∧ mono n G g < mono n G f := by
  let t := fun y => if y=x then -2*f x else 0
  let g := fun y => f y+t y
  have hg : Signing n g := by
    intro y hy
    unfold g t
    by_cases e : y=x
    · subst y
      rw [if_pos rfl]
      rcases h x hx with a|a <;> rw [a] <;> decide
    rw [if_neg e,Int.add_zero]
    exact h y hy
  have tr : defect n G t x=0 := by
    have emp : Z (D n G x) (fun _ => 0)=0 := by rw [zconst,Int.mul_zero]
    rw [← emp]
    refine zeq fun y hy => ?_
    exact if_neg (Ne.symm (mem_D.mp hy).2.1)
  have b : Z (V n) (fun y => g y * defect n G g y) =
      Z (V n) (fun y => f y * defect n G f y) +
      Z (V n) (fun y => t y * defect n G f y) +
      Z (V n) (fun y => t y * defect n G f y) +
      Z (V n) (fun y => t y * defect n G t y) := by
    have e : Z (V n) (fun y => t y * defect n G f y) =
        Z (V n) (fun y => f y * defect n G t y) := by
      rw [← adjoint (simple_D n G) f t]
      exact zeq fun y _ => Int.mul_comm _ _
    conv => rhs; lhs; rhs; rw [e]
    rw [← zadd,← zadd,← zadd]
    refine zeq fun y _ => ?_
    unfold g defect A
    rw [zadd]
    grind only
  have a := cost s u deg sz h
  have c := cost s u deg sz hg
  have d1 : Z (V n) (fun y => t y*defect n G f y) = -2*f x*defect n G f x :=
    delta hx _ _
  have d2 : Z (V n) (fun y => t y*defect n G t y) = -2*f x*defect n G t x :=
    delta hx _ _
  rw [b,d1,d2,tr,Int.mul_zero] at c
  have plusval := sign_plus s u deg sz h hx
  unfold plus charge at plusval
  refine ⟨g,hg,?_⟩
  rcases h x hx with v|v <;> rw [v] at c plusval <;> omega

theorem locally_optimal (s : Simple n G) (u : UniqueCommon n G) (deg : eqdeg n d G)
    (sz : size n d r) (h : Signing n f) :
    ∃ g : Nat → Int, Signing n g ∧ mono n G g ≤ mono n G f ∧
      ∀ x, x<n → 2*count n G g x ≤ r := by
  suffices aux : ∀ q : Nat, ∀ w, Signing n w → mono n G w = q →
      ∃ g : Nat → Int, Signing n g ∧ mono n G g ≤ q ∧
        ∀ x, x<n → 2*count n G g x ≤ r from aux _ f h rfl
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro w hw eq
    by_cases done : ∀ x, x<n → 2*count n G w x ≤ r
    · exact ⟨w,hw,Nat.le_of_eq eq,done⟩
    simp only [Classical.not_forall,Int.not_le] at done
    obtain ⟨x,hx,b⟩ := done
    obtain ⟨v,hv,lt⟩ := better s u deg sz hw hx b
    rw [eq] at lt
    obtain ⟨g,hg,le,ok⟩ := ih _ lt _ hv rfl
    exact ⟨g,hg,Nat.le_trans le (Nat.le_of_lt lt),ok⟩

end E552.Cut11
