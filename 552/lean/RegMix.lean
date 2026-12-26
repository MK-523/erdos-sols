import Defect

namespace E552.Reg
open E552.Defect

variable {N k d c M : Nat} {R : Rows} {A B : List Nat}

/-- Cauchy–Schwarz by summing twice the pairwise products. -/
private theorem cauchy (L : List Nat) (f : Nat → Nat) :
    S L f * S L f ≤ L.length * S L (fun x => f x * f x) := by
  have h : S L (fun x => S L (fun y => f x * f y + f x * f y)) ≤
      S L (fun x => S L (fun y => f x * f x + f y * f y)) :=
    S_le fun x _ => S_le fun y _ => (square (f x) (f y)).1
  have t : S L (fun x => f x * S L f) = S L f * S L f := by
    rw [← S_mul]
    exact S_eq fun _ _ => Nat.mul_comm _ _
  simp only [S_add, S_const, S_mul, t] at h
  omega

private theorem smallMoment (s : Simple N R) (u : UniqueCommon N R)
    (nd : A.Nodup) (bd : Valid N A) :
    S (V N) (fun y => hits R A y * hits R A y) ≤
      A.length * A.length + S (V N) (hits R A) := by
  rw [← weighted s bd, hits_swap s (validV _) bd, ← S_const, ← S_add]
  refine S_le fun x hx => ?_
  have xb := bd x hx
  rw [hits_swap s (s.bound x xb) bd]
  have sub : [x] ⊆ A := by simp [hx]
  have h : S A (hits R (R x)) ≤ S A (fun y =>
      1 + if y ∈ [x] then hits R (V N) x else 0) := by
    refine S_le fun y hy => ?_
    by_cases e : x = y
    · subst y
      rw [if_pos (by simp), hits_all s xb]
      have le : hits R (R x) x ≤ (R x).length := List.filter_sublist.length_le
      omega
    · exact Nat.le_trans (common_le_one s u xb (bd y hy) e) (Nat.le_add_right _ _)
  rw [S_add, S_const, Nat.mul_one, ← S_sub (by simp) nd sub (fun _ => hits R (V N) x),
    S_const, List.length_cons, List.length_nil, Nat.one_mul] at h
  exact h

private theorem eliminate {a m t : Nat} (lo : a*d ≤ t)
    (hi : t*t ≤ m*(a*a+t)) : a*(d*d) ≤ m*(a+d) := by
  by_cases z : t = 0
  · rw [← Nat.mul_assoc, show a*d = 0 by omega, Nat.zero_mul]
    exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero z)
  calc
    _ = d * ((a*d)*t) := by ac_rfl
    _ ≤ d * (t*t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ lo)
    _ ≤ d * (m*(a*a+t)) := Nat.mul_le_mul_left _ hi
    _ = m * (a*(a*d) + d*t) := by rw [Nat.mul_left_comm d m, Nat.mul_add d]; ac_rfl
    _ ≤ m * (a*t + d*t) := Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ lo) _)
    _ = m*(a+d)*t := by rw [← Nat.add_mul, Nat.mul_assoc]

/-- The neighborhood of a set of size a has size at least a d²/(a+d).
This holds without regularity and for any number of vertices. -/
theorem neighborhood_bound (s : Simple N R) (u : UniqueCommon N R)
    (deg : ∀ x, x < N → d ≤ (R x).length)
    (nd : A.Nodup) (bd : Valid N A) {L : List Nat}
    (nl : L.Nodup) (bl : Valid N L)
    (cover : ∀ x ∈ A, ∀ y ∈ R x, y ∈ L) :
    A.length * (d*d) ≤ L.length * (A.length+d) := by
  let h := hits R A
  have sub : L ⊆ V N := fun y hy => List.mem_range.mpr (bl y hy)
  have zero (y : Nat) (hy : y < N) (out : y ∉ L) : h y = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨x,hx,edge⟩ := hit_pos.mp pos
    exact out (cover x hx y (s.symm y hy x edge))
  have one : S L h = S (V N) h := by
    rw [S_sub nl List.nodup_range sub]
    refine S_eq fun y hy => ?_
    split
    · rfl
    · exact (zero y (List.mem_range.mp hy) ‹_›).symm
  have two : S L (fun y => h y * h y) = S (V N) (fun y => h y * h y) := by
    rw [S_sub nl List.nodup_range sub]
    refine S_eq fun y hy => ?_
    split
    · rfl
    · rw [zero y (List.mem_range.mp hy) ‹_›]
  apply eliminate (t := S (V N) h)
  · unfold h
    rw [hits_swap s (validV _) bd, ← S_const]
    refine S_le fun x hx => ?_
    rw [hits_all s (bd x hx)]
    exact deg _ (bd x hx)
  · have hq := cauchy L h
    rw [one,two] at hq
    exact Nat.le_trans hq (Nat.mul_le_mul_left _ (smallMoment s u nd bd))


private theorem neighborhood (s : Simple N R) (u : UniqueCommon N R)
    (lo : ∀ x, x < N → d ≤ (R x).length)
    (nd : A.Nodup) (bd : Valid N A) :
    ∃ L : List Nat, L.Nodup ∧ Valid N L ∧
      A.length * (d*d) ≤ L.length * (A.length+d) ∧
      ∀ y ∈ L, ∃ x ∈ A, y ∈ R x := by
  let L := (V N).filter (fun y => decide (0 < hits R A y))
  have mem (y) : y ∈ L ↔ y < N ∧ ∃ x ∈ A, x ∈ R y := by
    simp only [L,V,List.mem_filter,List.mem_range,decide_eq_true_eq,hit_pos]
  have nl : L.Nodup := List.filter_sublist.nodup List.nodup_range
  have bl : Valid N L := fun y hy => ((mem y).mp hy).1
  refine ⟨L,nl,bl,neighborhood_bound s u lo nd bd nl bl ?_,?_⟩
  · intro x hx y edge
    exact (mem y).mpr ⟨s.bound x (bd x hx) _ edge,x,hx,s.symm x (bd x hx) y edge⟩
  · intro y hy
    obtain ⟨yb,x,hx,edge⟩ := (mem y).mp hy
    exact ⟨x,hx,s.symm y yb x edge⟩

/-- A set of at least k/M vertices has at least k²/(8M) neighbors
when every degree is at least k/2. -/
theorem expand (s : Simple (k^2) R) (u : UniqueCommon (k^2) R)
    (lo : ∀ x, x < k^2 → d ≤ (R x).length)
    (nd : A.Nodup) (bd : Valid (k^2) A) (hk : 0 < k) (hm : 0 < M)
    (hd : k ≤ 2*d) (sz : k ≤ M*A.length) :
    ∃ B : List Nat, B.Nodup ∧ Valid (k^2) B ∧ k^2 ≤ 8*M*B.length ∧
      ∀ b ∈ B, ∃ a ∈ A, b ∈ R a := by
  let t := min k d
  have low : ∀ x, x < k^2 → t ≤ (R x).length :=
    fun x hx => Nat.le_trans (Nat.min_le_right k d) (lo x hx)
  obtain ⟨L,nL,bL,cover,mem⟩ := neighborhood s u low nd bd
  refine ⟨L,nL,bL,?_,mem⟩
  have ap : 0 < A.length := by
    by_cases z : A.length = 0
    · rw [z,Nat.mul_zero] at sz
      omega
    · omega
  have ta : A.length + t ≤ M*A.length + M*A.length := by
    have := Nat.mul_le_mul_right A.length (by omega : 1 ≤ M)
    rw [Nat.one_mul] at this
    have := Nat.min_le_left k d
    omega
  have ht : k ≤ 2*t := by dsimp [t]; omega
  apply Nat.le_of_mul_le_mul_left _ ap
  calc
    _ ≤ A.length * ((2*t)*(2*t)) := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ht ht)
    _ = 4 * (A.length*(t*t)) := by rw [show 4 = 2*2 by decide]; ac_rfl
    _ ≤ 4 * (L.length*(A.length+t)) := Nat.mul_le_mul_left _ cover
    _ ≤ 4 * (L.length*(M*A.length + M*A.length)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ta)
    _ = A.length * (8*M*L.length) := by
      rw [← Nat.two_mul, show 8 = 4*2 by decide]
      ac_rfl

private theorem loss {t : Nat} (ht : t ≤ k) (hc : k ≤ t+c) :
    k*k ≤ t*t + (2*c)*k := by
  calc
    _ ≤ (t+c)*k := Nat.mul_le_mul_right _ hc
    _ = t*k + c*k := Nat.add_mul _ _ _
    _ ≤ t*(t+c) + c*k := Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _
    _ = t*t + c*t + c*k := by rw [Nat.mul_add, Nat.mul_comm t c]
    _ ≤ t*t + c*k + c*k :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _) _
    _ = t*t + (2*c)*k := by rw [Nat.two_mul, Nat.add_mul, Nat.add_assoc]

/-- Two sets of density at least 1/M must be joined by an edge as soon
as k exceeds M(2c+M), where c bounds the shortfall in the minimum degree. -/
theorem mix (s : Simple (k^2) R) (u : UniqueCommon (k^2) R)
    (lo : ∀ x, x < k^2 → d ≤ (R x).length)
    (na : A.Nodup) (ba : Valid (k^2) A) (nb : B.Nodup) (bb : Valid (k^2) B)
    (hk : M*(2*c+M) < k) (hm : 0 < M) (hd : k ≤ d+c)
    (sa : k^2 ≤ M*A.length) (sb : k^2 ≤ M*B.length) :
    ∃ a ∈ A, ∃ b ∈ B, b ∈ R a := by
  let t := k-c
  have tk : t ≤ k := Nat.sub_le _ _
  have low : ∀ x, x < k^2 → t ≤ (R x).length :=
    fun x hx => Nat.le_trans (by dsimp [t]; omega) (lo x hx)
  obtain ⟨L,nL,bL,cover,mem⟩ := neighborhood s u low na ba
  apply Classical.byContradiction
  intro no
  have nd : (L ++ B).Nodup := by
    refine List.nodup_append.mpr ⟨nL,nb,?_⟩
    rintro y hy _ hb rfl
    obtain ⟨x,hx,yx⟩ := mem y hy
    exact no ⟨x,hx,y,hb,yx⟩
  have sub : L ++ B ⊆ V (k^2) := by
    intro x hx
    exact List.mem_range.mpr ((List.mem_append.mp hx).elim (bL x) (bb x))
  have le := nd.length_le_of_subset sub
  rw [List.length_append,List.length_range] at le
  have kp : 0 < k := Nat.lt_trans (Nat.mul_pos hm (by omega : 0 < 2*c+M)) hk
  have sq := Nat.mul_pos kp kp
  rw [Nat.pow_two] at sa sb le
  have ap : 0 < A.length := by
    by_cases z : A.length = 0
    · rw [z,Nat.mul_zero] at sa
      omega
    · omega
  have bound : k*k ≤ L.length + (2*c+M)*k := by
    apply Nat.le_of_mul_le_mul_right _ ap
    calc
      _ ≤ (t*t + (2*c)*k) * A.length :=
        Nat.mul_le_mul_right _ (loss tk (by dsimp [t]; omega))
      _ = A.length*(t*t) + (2*c)*k*A.length := by rw [Nat.add_mul, Nat.mul_comm (t*t)]
      _ ≤ L.length*(A.length+t) + (2*c)*k*A.length := Nat.add_le_add_right cover _
      _ = L.length*A.length + L.length*t + (2*c)*k*A.length := by rw [Nat.mul_add]
      _ ≤ L.length*A.length + (M*A.length)*k + (2*c)*k*A.length :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul (by omega) tk) _) _
      _ = (L.length + (2*c+M)*k) * A.length := by
        simp only [Nat.add_mul]
        ac_rfl
  have small := Nat.mul_le_mul_left M (by omega : B.length ≤ (2*c+M)*k)
  have large := Nat.mul_lt_mul_of_pos_right hk kp
  rw [Nat.mul_assoc M] at large
  omega

end E552.Reg
