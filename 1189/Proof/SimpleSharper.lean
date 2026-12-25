import SimplePools

/-!
The factorial sieve can be run with an arbitrarily large parameter.
Keeping the prime bands separate gives a sharper numerical constant.
-/
namespace E1189.Simple
open Finset Construct Construct.Data Chain FactorialSieve
open scoped Classical
set_option maxHeartbeats 2400000
variable {u r w k s : ℕ}

theorem exact_band_mass (h : Huge u) {s : ℕ} (hs : 648000000 ≤ s) (su : s^(2*s) ≤ u) (lo : 1 ≤ r) (hi : r ≤ 81) :
    999999 * u^(r+1) ≤ 1000000 * (r+1) * ∑ p ∈ band u r, (u^(r+1))/p := by
  let n := (u^r)^2
  have root : n.sqrt = u^r := Nat.sqrt_eq' _
  have hb := h.big
  have yl : u^(r+1) ≤ n := by
    unfold n
    rw [← pow_mul]
    exact Nat.pow_le_pow_right h.pos (by omega)
  have pp := prefixBound (n:=n) (i:=1) (b:=u) (r:=r) (s:=s)
    (by omega) lo (by decide) lo (by omega) su rfl (by omega) yl
  have incl : (n.factorial.primeFactors.filter (fun p => n.sqrt < p ∧ p ≤ u^(r+1))) ⊆
      band u r := by
    intro p hp
    obtain ⟨hm,hp,hp'⟩ := mem_filter.mp hp
    rw [root] at hp
    exact mem_band.mpr ⟨Nat.prime_of_mem_primeFactors hm,hp,hp'⟩
  have z : (∑ p ∈ n.factorial.primeFactors with n.sqrt < p ∧ p ≤ u^(r+1),
      depth u r p * (u^(r+1)/p)) ≤ (r+1) * ∑ p ∈ band u r, (u^(r+1)/p) := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset incl)
    apply sum_le_sum
    intro p hp
    obtain ⟨pr,_,lim⟩ := mem_band.mp (incl hp)
    apply Nat.mul_le_mul_right
    exact (depth_le_iff r _ (by omega) pr.one_lt).mpr lim
  rw [Nat.mul_one] at pp
  have err := Nat.mul_le_mul_right (u^(r+1)) (show 1000000*(8*r) ≤ s by omega)
  have pay := pp.trans (Nat.add_le_add_left (Nat.mul_le_mul_left s z) _)
  have cost := Nat.mul_le_mul_left 1000000 pay
  rw [Nat.mul_add, ← Nat.mul_assoc 1000000 (8*r), Nat.mul_left_comm 1000000 s,
      Nat.mul_left_comm 1000000 s] at cost
  apply Nat.le_of_mul_le_mul_left _ (show 0 < s by omega)
  rw [Nat.mul_assoc 1000000, Nat.mul_left_comm s 999999, Nat.mul_left_comm s 1000000]
  rw [Nat.mul_left_comm s 1000000, Nat.mul_left_comm s 1000000] at cost
  omega

theorem exact_slots (h : Huge u) (hs : 648000000 ≤ s) (su : s^(2*s) ≤ u)
    (lo : 1 ≤ r) (hi : r ≤ 81) :
    999999 * u^100 ≤ 1000000 * (r+1) * ∑ p ∈ band u r, u^100/p := by
  let v := u^(100-(r+1))
  have eq : v * u^(r+1) = u^100 := by
    unfold v
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have m := Nat.mul_le_mul_left v (exact_band_mass h hs su lo hi)
  rw [Nat.mul_left_comm v, eq, Nat.mul_left_comm v, mul_sum _ _ v] at m
  apply m.trans
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro p hp
  apply (Nat.le_div_iff_mul_le (mem_band.mp hp).1.pos).mpr
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left v (Nat.div_mul_le_self _ _)).trans eq.le

theorem exact_cap (h : Huge u) (hs : 648000000 ≤ s) (su : s^(2*s) ≤ u)
    (lo : 1 ≤ r) (hi : r ≤ 81) :
    999998 * u^100 ≤ 2000000 * (r+1) * ∑ p ∈ band u r, cap u p := by
  have cond : 999999 * (∑ p ∈ band u r, u^100/p) ≤ 2000000 * ∑ p ∈ band u r, cap u p := by
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨pr,_,hu⟩ := mem_band.mp hp
    have ub := hu.trans (Nat.pow_le_pow_right h.pos (show r+1 ≤ 82 by omega))
    have enough : 10^12 ≤ u^100/p := (Nat.le_div_iff_mul_le pr.pos).mpr
      ((Nat.mul_le_mul_left _ ub).trans (Bigger h (by decide)))
    unfold cap
    omega
  have pay := Nat.mul_le_mul_left 999999 (exact_slots h hs su lo hi)
  rw [Nat.mul_left_comm 999999 (1000000*(r+1))] at pay
  have cost := pay.trans (Nat.mul_le_mul_left _ cond)
  rw [Nat.mul_assoc 1000000, Nat.mul_left_comm (r+1) 2000000] at cost
  rw [Nat.mul_assoc 2000000]
  omega

theorem sharper_high (h : Huge u) (hs : 648000000 ≤ s) (su : s^(2*s) ≤ u)
     (d : Data (Fin 2) (Big u) Unit)
    (sg : d.group = side) (eq : ∀ p, d.R p = cap u p.val) :
    4 * u^200 ≤ 104961 * d.crossCount := by
  let f : (↥(band u 79) × ↥(band u 81)) → d.Pair := fun x =>
    ⟨(left x.1,right x.2),by
      change x.1.val < x.2.val ∧ d.group (left x.1) ≠ d.group (right x.2)
      rw [sg,left0,right1 h]
      exact ⟨((mem_band.mp x.1.property).2.2.trans
        (Nat.pow_le_pow_right h.pos (show 80 ≤ 81 by decide))).trans_lt
          (mem_band.mp x.2.property).2.1,by decide⟩⟩
  have inj : Function.Injective f := by
    intro x y eq'
    exact Prod.ext (Subtype.ext (congrArg (fun z : d.Pair => z.val.1.val) eq'))
      (Subtype.ext (congrArg (fun z : d.Pair => z.val.2.val) eq'))
  let g : d.Pair → ℕ := fun z => d.R z.val.1 * d.R z.val.2
  have ub : (∑ x, g (f x)) ≤ d.crossCount := by
    rw [← sum_image inj.injOn]
    exact sum_le_sum_of_subset (subset_univ _)
  have w (r : ℕ) (lo : 79 ≤ r) (hi : r ≤ 81) :
      999998 * u^100 ≤ 2000000 * (r+1) * ∑ p : band u r, cap u p.val := by
    have hh := exact_cap h hs su (by omega : 1 ≤ r) hi
    rw [sum_subtype (band u r) (p:=fun x => x ∈ band u r) (fun x => Iff.rfl)] at hh
    exact hh
  have wm := Nat.mul_le_mul (w 79 (by decide) (by decide)) (w 81 (by decide) (by decide))
  rw [Nat.mul_mul_mul_comm, ← pow_add, show 100+100 = 200 by decide,
    Nat.mul_mul_mul_comm (2000000 * (79+1))] at wm
  have ratio : 4 * u^200 ≤ 104961 *
      ((∑ p : band u 79, cap u p.val) * (∑ p : band u 81, cap u p.val)) := by
    omega
  apply ratio.trans
  apply Nat.mul_le_mul_left 104961
  apply le_trans _ ub
  rw [Fintype.sum_prod_type,sum_mul]
  apply sum_le_sum
  intro p _
  rw [mul_sum]
  apply sum_le_sum
  intro q _
  unfold g
  rw [eq,eq]
  exact le_rfl

#print axioms sharper_high
end E1189.Simple

