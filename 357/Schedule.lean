import Forcing
import Gap
import Mass

noncomputable section
namespace Echo357
open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 4400000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

/-! The scales in this proof are for existence only. No reduction of
the tower at a concrete input is needed. -/

def colours (D r : ℕ) := 1024^(2*D*r^4)
def divisor (D r : ℕ) := 16 * (colours D r)^2

def schedule (D : ℕ) : ℕ → ℕ
  | 0 => 2
  | j+1 => 32 * D * (divisor D (schedule D j))^2 + schedule D j

lemma increasing (D : ℕ) : Monotone (schedule D) :=
  monotone_nat_of_le_succ fun n => by rw [schedule]; exact Nat.le_add_left _ _

lemma two_le (D j : ℕ) : 2 ≤ schedule D j :=
  increasing D (Nat.zero_le j)

lemma mono_colours (D : ℕ) : Monotone (colours D) := by
  intro i j le
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))

lemma mono_divisor (D : ℕ) : Monotone (divisor D) := by
  intro i j le
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mono_colours D le) _)

def limitSize (D : ℕ) := divisor D (schedule D (64*D))

lemma col_pos (D r : ℕ) : 0 < colours D r := by unfold colours; positivity
lemma div_pos (D r : ℕ) : 0 < divisor D r := by
  have := col_pos D r
  unfold divisor
  positivity

def level (C : Finset G) (r : ℕ) := (C.card:ℝ)/r

lemma high_count {C : Finset G} (hC : Thin C) (cp : 0 < C.card)
    {D r : ℕ} (upper : N ≤ D*C.card^2) (rp : 0 < r) :
    (high C (level C r)).card ≤ 2*D*r^4 := by
  have u : (N:ℝ) ≤ (D:ℝ)*C.card^2 := by exact_mod_cast upper
  have q : 0 < (C.card:ℝ) := by positivity
  have p : 0 < (r:ℝ) := by positivity
  have h := high_size hC (s:=level C r) (by unfold level; positivity)
  unfold level at h ⊢
  rw [div_pow,← mul_div_assoc] at h
  have a := (div_le_iff₀ (pow_pos p 4)).mp h
  have b := mul_le_mul_of_nonneg_right u
    (show 0 ≤ (C.card:ℝ)*(C.card+(C.card:ℝ))*(r:ℝ)^4 by positivity)
  have s : ((high C ((C.card:ℝ)/r)).card:ℝ) ≤ 2*D*(r:ℝ)^4 := by
    apply le_of_mul_le_mul_right _ (pow_pos q 4)
    linarith only [a,b]
  exact_mod_cast s


lemma locate {C : Finset G} (hC : Thin C) (cp : 0 < C.card)
    {D : ℕ} (lower : C.card^2 ≤ N) (upper : N ≤ D*C.card^2)
    (large : limitSize D ≤ C.card) :
    ∃ j < 64*D, mass C (level C (schedule D (j+1))) - mass C (level C (schedule D j)) <
      (C.card:ℝ)^2 / 4 := by
  let J := 64*D
  let r := schedule D J
  have rp : 0 < r := lt_of_lt_of_le (by decide) (two_le _ _)
  have sc := high_count hC cp upper rp
  have se : 1024^(high C (level C r)).card ≤ colours D r :=
    Nat.pow_le_pow_right (by decide) sc
  have col : colours D r ≤ C.card := by
    refine le_trans ?_ large
    change colours D r ≤ 16 * (colours D r)^2
    have := col_pos D r
    nlinarith
  have size : 1024^(high C (level C r)).card * C.card ≤ N := by
    rw [sq] at lower
    exact (Nat.mul_le_mul_right C.card (se.trans col)).trans lower
  have hm : mass C (level C r) ≤ 8*(N:ℝ) := cell_energy C _ hC size
  apply small_step (fun j => mass C (level C (schedule D j)))
  have z : 0 ≤ mass C (level C (schedule D 0)) :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  have ue : (N:ℝ) ≤ (D:ℝ)*C.card^2 := by exact_mod_cast upper
  have pp : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  change mass C (level C r) - _ < _
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith

omit [NeZero N] in
lemma cuts {D j k : ℕ} (hj : j < 64*D) (big : limitSize D ≤ k)
    (cp : 0 < k) (upper : N ≤ D*k^2) :
    ∃ b : ℕ, 0 < b ∧ b ≤ k ∧ k ≤ limitSize D * b ∧
      (colours D (schedule D j))^2 * (8*b) ≤ k ∧
      16*((k:ℝ)/schedule D (j+1))*N < (k:ℝ)*(b:ℝ)^2 := by
  let r := schedule D j
  let w := divisor D r
  let d := 8*(colours D r)^2
  let b := k/d
  have dp : 0 < d := by have := col_pos D r; unfold d; positivity
  have we : w = 2*d := by unfold w divisor d; ring
  have wl : w ≤ limitSize D := mono_divisor D (increasing D hj.le)
  have wk := wl.trans big
  have bp : 0 < b := (Nat.div_pos (by omega) dp)
  have bk : b ≤ k := Nat.div_le_self _ _
  have kb : k ≤ w * b := by
    have h := (Nat.div_lt_iff_lt_mul dp).mp (show k/d < b+1 by exact Nat.lt_succ_self _)
    have l := Nat.mul_le_mul_right d bp
    rw [Nat.add_mul] at h
    rw [we,mul_assoc,mul_comm d b]
    omega
  refine ⟨b,bp,bk,kb.trans (Nat.mul_le_mul_right _ wl),?_,?_⟩
  · rw [← mul_assoc,mul_comm _ 8]
    exact Nat.mul_div_le _ _
  have st : 16*N < schedule D (j+1) * b^2 := by
    have rp : 0 < r := lt_of_lt_of_le (by decide) (two_le _ _)
    have wb : k^2 ≤ w^2*b^2 := by rw [← mul_pow]; exact Nat.pow_le_pow_left kb _
    have z := Nat.mul_le_mul_left D wb
    change 16*N < (32*D*w^2 + r)*b^2
    rw [add_mul]
    have := Nat.mul_pos rp (pow_pos bp 2)
    nlinarith only [z,upper,this]
  have step : (16:ℝ)*N < (schedule D (j+1):ℝ) * (b:ℝ)^2 := by exact_mod_cast st
  have po : 0 < (schedule D (j+1):ℝ) := by exact_mod_cast (show 0 < schedule D (j+1) from
    lt_of_lt_of_le (by decide) (two_le _ _))
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ po]
  linarith only [mul_lt_mul_of_pos_left step (show (0:ℝ)<k by positivity)]


/-- Choose three ordered subfamilies of the matching with phase
agreement on the large spectrum. -/
theorem prepare {D : ℕ} {C : Finset G} (hC : Thin C) (cp : 0 < C.card)
    (lower : C.card^2 ≤ N) (upper : N ≤ D*C.card^2)
    (large : limitSize D ≤ C.card)
    (P : Finset (ℕ × ℕ)) (X : ℕ → G)
    (first : Set.InjOn Prod.fst (↑P : Set (ℕ × ℕ)))
    (second : Set.InjOn Prod.snd (↑P : Set (ℕ × ℕ)))
    (sz : C.card ≤ P.card) :
    ∃ (A B T : Finset (ℕ × ℕ)) (x y : ℝ),
      A ⊆ P ∧ B ⊆ P ∧ T ⊆ P ∧ A.card = T.card ∧ B.card = T.card ∧
      0 < T.card ∧ T.card ≤ C.card ∧ C.card ≤ limitSize D * T.card ∧
      (∀ a ∈ A, ∀ d ∈ B, ∀ t ∈ T, a.1+T.card ≤ t.1 ∧ t.2+T.card ≤ d.2) ∧
      x < C.card ∧ y ≤ x ∧ 0 ≤ y ∧
      mass C y - mass C x ≤ (C.card:ℝ)^2 / 4 ∧
      16*y*N < (C.card:ℝ)*T.card^2 ∧
      (∀ a ∈ A, ∀ t ∈ T, ∀ r ∈ high C x,
        ‖ZMod.stdAddChar (r*X a.1)-ZMod.stdAddChar (r*X t.1)‖ ≤ 1/4) ∧
      (∀ b ∈ B, ∀ t ∈ T, ∀ r ∈ high C x,
        ‖ZMod.stdAddChar (r*X b.2)-ZMod.stdAddChar (r*X t.2)‖ ≤ 1/4) := by
  obtain ⟨j,hj,gap⟩ := locate hC cp lower upper large
  obtain ⟨b,bp,bk,kb,bb,small⟩ := cuts hj large cp upper
  let x := level C (schedule D j)
  let y := level C (schedule D (j+1))
  let R := high C x
  obtain ⟨Q,qp,pq,fq⟩ := phase_cell R P (fun p => X p.1)
  obtain ⟨U,uq,qu,fu⟩ := phase_cell R Q (fun p => X p.2)
  have up := uq.trans qp
  have c : 1024^R.card ≤ colours D (schedule D j) :=
    Nat.pow_le_pow_right (by decide) (high_count hC cp upper (lt_of_lt_of_le
      (by decide) (two_le _ _)))
  have step : 8*b ≤ U.card := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (col_pos D (schedule D j)) 2)
    apply bb.trans
    apply sz.trans
    apply pq.trans
    rw [sq,mul_assoc]
    exact Nat.mul_le_mul c (qu.trans (Nat.mul_le_mul_right _ c))
  obtain ⟨A,B,T,ha,hb,ht,ca,cb,ct,ord⟩ := inner_cell U b
    (fun _ hi _ hk e => first (up hi) (up hk) e)
    (fun _ hi _ hk e => second (up hi) (up hk) e) step
  refine ⟨A,B,T,x,y,ha.trans up,hb.trans up,ht.trans up,ca.trans ct.symm,
    cb.trans ct.symm,?_,?_,?_,?_,?_,?_,?_,gap.le,?_,?_,?_⟩
  · rwa [ct]
  · rwa [ct]
  · rwa [ct]
  · rw [ct]; exact ord
  · have p : (1:ℝ) < schedule D j := by exact_mod_cast two_le D j
    exact div_lt_self (by positivity) p
  · exact div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast (show 0 < schedule D j from lt_of_lt_of_le (by decide) (two_le _ _)))
      (by exact_mod_cast increasing D (Nat.le_succ j))
  · unfold y level; positivity
  · rwa [ct]
  · exact fun a h t g => fq a (uq (ha h)) t (uq (ht g))
  · exact fun b h t g => fu b (hb h) t (ht g)

#print axioms Echo357.prepare

end Echo357

