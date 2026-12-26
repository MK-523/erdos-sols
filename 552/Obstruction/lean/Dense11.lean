import BlockMoment
import RegBase
import Pins

namespace E552.Counting
open E552.Defect

private theorem arithmetic {N k c g a E B : Nat}
    (eq : N=k^2) (hc : 1≤c) (big : 100*c*c*c≤k) (ng : g≤k) (kg : k≤g+c)
    (an : a≤N) (na : N≤a*c) (be : B≤E+a*c)
    (spread : a*(g*g)+a*a ≤ N*(a+g)+2*B*g) :
    N*k ≤ (16*c*c)*E := by
  have kp : 0<k := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (by decide) hc) hc) hc) big
  have sq : N ≤ g*g+2*c*k := by
    rw [eq,Nat.pow_two]
    calc
      k*k ≤ (g+c)*k := Nat.mul_le_mul_right k kg
      _ = k*g+c*k := by rw [Nat.add_mul,Nat.mul_comm g k]
      _ ≤ (g+c)*g+c*k := Nat.add_le_add_right (Nat.mul_le_mul_right _ kg) _
      _ = g*g+c*g+c*k := by rw [Nat.add_mul]
      _ ≤ _ := by
        have h := Nat.mul_le_mul_left c ng
        rw [Nat.mul_assoc 2 c k]
        omega
  have loss : a*a ≤ 5*c*(N*k)+2*E*k := by
    have e := Nat.mul_le_mul_left a sq
    have f := Nat.mul_le_mul (Nat.mul_le_mul_left 2 be) ng
    have v := Nat.mul_le_mul_left N ng
    have t := Nat.mul_le_mul_right (c*k) an
    have w := Nat.mul_le_mul_right (N*k) hc
    rw [Nat.one_mul] at w
    rw [Nat.mul_add N a,Nat.mul_comm N a] at spread
    rw [Nat.mul_add,show a*(2*c*k)=2*(a*(c*k)) by ac_rfl] at e
    rw [Nat.mul_add 2,Nat.add_mul,show 2*(a*c)*k=2*(a*(c*k)) by ac_rfl] at f
    rw [Nat.mul_left_comm N c k] at t
    rw [Nat.mul_assoc 5]
    omega
  have q : N*N ≤ 5*c*c*c*(N*k)+2*c*c*E*k := by
    calc
      _ ≤ a*c*(a*c) := Nat.mul_le_mul na na
      _ = c*c*(a*a) := by ac_rfl
      _ ≤ c*c*(5*c*(N*k)+2*E*k) := Nat.mul_le_mul_left _ loss
      _ = _ := by rw [Nat.mul_add (c*c)]; congr 1 <;> ac_rfl
  have aux := Nat.mul_le_mul_right (N*k) big
  rw [show k*(N*k)=N*N by rw [Nat.mul_left_comm,← Nat.pow_two,← eq],
      show 100*c*c*c*(N*k) = 20*(5*c*c*c*(N*k)) by
        rw [show (100:Nat)=20*5 by decide]; ac_rfl] at aux
  apply Nat.le_of_mul_le_mul_right _ kp
  rw [show N*k*k=N*N by rw [Nat.mul_assoc,← Nat.pow_two,← eq],
      show (16*c*c)*E*k = 8*(2*c*c*E*k) by
        rw [show (16:Nat)=8*2 by decide]; ac_rfl]
  omega

private theorem local_bound {G R : Rows} {N c x : Nat} {A : List Nat}
    (s : Simple N G) (t : Simple N R)
    (sub : R x ⊆ G x) (nd : A.Nodup) (xb : x<N) (gap : (G x).length ≤ (R x).length+c) :
    hits G A x ≤ hits R A x+c := by
  have e : S (G x) (fun y => if y ∈ R x then 1 else 0) = (R x).length := by
    rw [← S_sub (t.nodup x xb) (s.nodup x xb) sub (fun _ => 1),S_const,Nat.mul_one]
  let L := (G x).filter fun y => decide (y ∉ R x)
  have le : L.length ≤ c := by
    have b : S (G x) (fun y => (if y ∈ R x then 1 else 0) +
        (if decide (y ∉ R x) then 1 else 0)) = S (G x) (fun _ => 1) := by
      exact S_eq fun y _ => by by_cases h : y ∈ R x <;> simp [h]
    rw [S_add,e,← S_filter,S_const,S_const,Nat.mul_one,Nat.mul_one] at b
    unfold L
    omega
  have inc : A.filter (fun y => decide (y ∈ G x)) ⊆
      (A.filter (fun y => decide (y ∈ R x))) ++ L := by
    intro y hy
    obtain ⟨ya,m⟩ := List.mem_filter.mp hy
    by_cases h : y ∈ R x
    · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨ya,decide_eq_true h⟩))
    exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨of_decide_eq_true m,decide_eq_true h⟩))
  have b := (List.filter_sublist.nodup nd).length_le_of_subset inc
  rw [List.length_append] at b
  exact Nat.le_trans b (Nat.add_le_add_left le _)

theorem rich {N k c g d i : Nat} {G R : Rows} (eq : N = k^2) (hc : 1 ≤ c)
    (big : 100*c*c*c ≤ k) (hd : k = d+c) (ng : g ≤ k)
    (s : Simple N G) (u : UniqueCommon N G) (deg : ∀ x, x<N → (G x).length=g)
    (r : Reg.Sub N G R (d+1)) (vol : Reg.Vol N R + 2*i = N*g)
    (cap : 2*i + N*(d+2) ≤ N*g) :
    ∃ A : List Nat, A.Nodup ∧ Defect.Valid N A ∧
      (∀ x ∈ A, d+1 < (R x).length) ∧
      N*k ≤ (16*c*c)*Defect.S A (Defect.hits R A) := by
  let A := (V N).filter fun x => decide (d+1 < (R x).length)
  have nd : A.Nodup := List.filter_sublist.nodup List.nodup_range
  have bd : Valid N A := fun _ h => List.mem_range.mp (List.mem_filter.mp h).1
  have sub : A ⊆ V N := List.filter_sublist.subset
  have en (x) (xb : x<N) : (R x).length ≤ g := by
    rw [← deg x xb]
    exact (r.1.nodup x xb).length_le_of_subset (r.2.1 x xb)
  have an := nd.length_le_of_subset sub
  rw [List.length_range] at an
  have na : N≤A.length*c := by
    have b : Reg.Vol N R ≤ S (V N) (fun x => (d+1)+(if x ∈ A then c else 0)) := by
      apply S_le
      intro x hx
      have e := en x (List.mem_range.mp hx)
      by_cases h : d+1 < (R x).length
      · rw [if_pos (show x∈A from List.mem_filter.mpr ⟨hx,decide_eq_true h⟩)]
        omega
      omega
    rw [S_add,← S_sub nd List.nodup_range sub (fun _ => c),S_const,S_const,List.length_range,
      Nat.mul_add,Nat.mul_one] at b
    rw [Nat.mul_add] at cap
    omega
  have kg : k≤g+c := by
    have kp : 0<k := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (by decide) hc) hc) hc) big
    have np : 0<N := by rw [eq]; exact Nat.pow_pos kp
    have h := Nat.le_trans (r.2.2 0 np) (en 0 np)
    omega
  refine ⟨A,nd,bd,fun _ h => of_decide_eq_true (List.mem_filter.mp h).2,
    arithmetic eq hc big ng kg an na ?_ (Block.spread s u deg nd bd)⟩
  rw [← S_const A c,← S_add]
  refine S_le fun x hx => local_bound s r.1 (r.2.1 x (bd x hx)) nd (bd x hx) ?_
  rw [deg x (bd x hx)]
  have := r.2.2 x (bd x hx)
  omega

#print axioms rich

theorem richPins {N k c g d i : Nat} {G R : Rows} {K : Rows} {z : Nat}
    (eq : N = k^2) (hc : 1 ≤ c) (big : 100*c*c*c ≤ k) (hd : k = d+c) (ng : g ≤ k)
    (s : Simple N G) (u : UniqueCommon N G) (deg : ∀ x, x<N → (G x).length=g)
    (r : Reg.Sub N G R (d+1)) (vol : Reg.Vol N R + 2*i = N*g)
    (cap : 2*i + N*(d+2) ≤ N*g)
    (pins : Reg.Sub N R K 0) (budget : ∀ x, x<N → (K x).length ≤ z)
    (small : 32*c*c*z ≤ k) :
    ∃ A : List Nat, A.Nodup ∧ Defect.Valid N A ∧
      (∀ x ∈ A, d+1 < (R x).length) ∧
      N*k ≤ (32*c*c)*Defect.S A (Defect.hits (Pres.Minus R K) A) := by
  obtain ⟨A,nd,bd,free,dense⟩ := rich eq hc big hd ng s u deg r vol cap
  refine ⟨A,nd,bd,free,?_⟩
  obtain ⟨sp,lp⟩ := Pres.minus r.1 pins.1 pins.2.1
  have len := nd.length_le_of_subset (show A ⊆ V N from fun x h => List.mem_range.mpr (bd x h))
  rw [List.length_range] at len
  have cut : S A (hits R A) ≤ S A (hits (Pres.Minus R K) A) + A.length*z := by
    rw [← S_const A z,← S_add]
    refine S_le fun x hx => local_bound r.1 sp (fun _ h => (Pres.minus_mem.mp h).1)
      nd (bd x hx) ?_
    rw [← lp x (bd x hx)]
    exact Nat.add_le_add_left (budget x (bd x hx)) _
  have gain := Nat.mul_le_mul_left (32*c*c) cut
  rw [Nat.mul_add (32*c*c),show 32*c*c*(A.length*z)=A.length*(32*c*c*z) by ac_rfl,
    show 32*c*c*S A (hits R A)=2*(16*c*c*S A (hits R A)) by
      rw [show (32:Nat)=2*16 by decide]; ac_rfl] at gain
  have maxLoss := Nat.mul_le_mul len small
  omega

#print axioms richPins
end E552.Counting

