import SharpSmoothProfile
import SharpTailSquares
namespace E1189.SharpPool
open Finset SharpTail
open scoped Classical
set_option maxHeartbeats 1800000
variable {x y n p q : ℕ} {P : Finset ℕ}

def InBand (x : ℕ) (P : Finset ℕ) :=
  ∀ p ∈ P, p.Prime ∧ x < p^4 ∧ p^3 ≤ x

theorem count_bound (h : InBand x P) (hn : n ∈ Icc 1 x) :
    (P.filter (· ∣ n)).card ≤ 3 := by
  let A := P.filter (· ∣ n)
  have ⟨pos,up⟩ := mem_Icc.mp hn
  have s : A ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨m,d⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(h p m).1,d,by omega⟩
  have div := dvd_trans (prod_dvd_prod_of_subset A n.primeFactors id s)
    (Nat.prod_primeFactors_dvd n)
  by_contra! over
  change 3 < A.card at over
  have four : 4 ≤ A.card := over
  have non : A.Nonempty := card_pos.mp (by omega)
  let b := A.min' non
  have bm : b ∈ A := min'_mem _ _
  have hb := h b (mem_filter.mp bm).1
  have est : b^A.card ≤ ∏ a ∈ A, id a := by
    rw [← prod_const]
    exact prod_le_prod' (fun a ha => min'_le A a ha)
  exact hb.2.1.not_ge ((Nat.pow_le_pow_right hb.1.pos four).trans
    (est.trans ((Nat.le_of_dvd pos div).trans up)))

theorem smooth_pair (h : InBand x P) (hn : n ∈ Icc 1 x)
    (hp : p ∈ P) (hq : q ∈ P) (d : p*q ∣ n) :
    ∀ r : ℕ, r.Prime → r ∣ n → r*r ≤ x := by
  obtain ⟨pos,up⟩ := mem_Icc.mp hn
  intro r pr dr
  obtain ⟨c,eq⟩ := d
  rw [eq] at dr
  rcases (pr.dvd_mul.mp dr) with a|a
  · rcases pr.dvd_mul.mp a with m|m
    · have eqr := ((Nat.dvd_prime (h p hp).1).mp m).resolve_left pr.ne_one
      rw [eqr,←pow_two]
      exact (Nat.pow_le_pow_right (h p hp).1.pos (by decide : 2 ≤ 3)).trans (h p hp).2.2
    have eqr := ((Nat.dvd_prime (h q hq).1).mp m).resolve_left pr.ne_one
    rw [eqr,←pow_two]
    exact (Nat.pow_le_pow_right (h q hq).1.pos (by decide : 2 ≤ 3)).trans (h q hq).2.2
  have big : x < p*q*(p*q) := by
    rcases le_total p q with le|le
    · apply (h p hp).2.1.trans_le
      rw [show p^4=p*p*(p*p) by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left p le) (Nat.mul_le_mul_left p le)
    apply (h q hq).2.1.trans_le
    rw [show q^4=q*q*(q*q) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right q le) (Nat.mul_le_mul_right q le)
  have pc : 0 < c := Nat.pos_of_mul_pos_left (eq ▸ pos : 0 < p*q*c)
  have le : r ≤ c := Nat.le_of_dvd pc a
  have lt : c < p*q := Nat.lt_of_mul_lt_mul_left (eq.symm.le.trans_lt (up.trans_lt big))
  exact (Nat.mul_le_mul (le.trans lt.le) le).trans (eq.symm.le.trans up)

def hits (P : Finset ℕ) (n : ℕ) : ℚ := ∑ p ∈ P, ∑ q ∈ P, indicator (p*q) n

theorem hit_point (h : InBand x P) (hn : n ∈ Icc 1 x) :
    hits P n ≤ if (∀ p : ℕ, p.Prime → p ∣ n → p*p ≤ x) then (9:ℚ) else 0 := by
  split
  · let A := P.filter (· ∣ n)
    have eq : (∑ p ∈ P, ∑ q ∈ P, (if p ∣ n ∧ q ∣ n then (1:ℚ) else 0)) =
        (A.card:ℚ) * A.card := by
      trans ∑ _ ∈ A, ∑ _ ∈ A, (1:ℚ)
      · unfold A
        rw [sum_filter]
        refine sum_congr rfl fun p _ => ?_
        by_cases dv : p ∣ n
        · simp only [dv,true_and,if_true,sum_filter]
        simp [dv]
      simp
    apply le_trans _ (show (A.card:ℚ) * A.card ≤ 9 from by
      have b : (A.card:ℚ) ≤ 3 := by exact_mod_cast count_bound h hn
      exact (mul_self_le_mul_self (Nat.cast_nonneg _) b).trans (by norm_num))
    rw [←eq]
    refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
    unfold indicator
    split
    · next d => rw [if_pos ⟨dvd_of_mul_right_dvd d,dvd_of_mul_left_dvd d⟩]
    split <;> norm_num
  · next bad =>
      refine le_of_eq (sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_)
      exact if_neg (fun d => bad (smooth_pair h hn hp hq d))

theorem interval_count (le : y ≤ x) (r : ℕ) :
    (∑ n ∈ Ioc y x, indicator r n) = ((x/r : ℕ):ℚ) - ((y/r : ℕ):ℚ) := by
  have eq : Ioc y x = Icc 1 x \ Icc 1 y := by
    ext n
    simp only [mem_Ioc,mem_sdiff,mem_Icc]
    omega
  rw [eq, sum_sdiff_eq_sub (Icc_subset_Icc le_rfl le),multiples,multiples]

theorem hits_sum_aux : (∑ n ∈ Ioc y x, hits P n) =
    ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Ioc y x, indicator (p*q) n := by
  unfold hits
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem total_lower (h : InBand x P) (le : y ≤ x) :
    ((x:ℚ) - y) * (mu P)^2 ≤ (∑ n ∈ Ioc y x, hits P n) + (P.card:ℚ)*P.card := by
  have eq : (P.card:ℚ)*P.card = ∑ _ ∈ P, ∑ _ ∈ P, (1:ℚ) := by simp
  rw [eq,pow_two,mu,sum_mul,mul_sum,hits_sum_aux,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have pos := Nat.mul_pos (h p hp).1.pos (h q hq).1.pos
  rw [interval_count le,div_mul_div_comm,one_mul,← Nat.cast_mul,← mul_div_assoc,mul_one,sub_div]
  linarith only [floor_lower x pos,floor_upper y pos]


theorem total_upper (h : InBand x P) (le : y ≤ x) :
    (∑ n ∈ Ioc y x, hits P n) ≤ 9 * ((profile x : ℚ) - profile y) := by
  let S := fun u : ℕ => ((Icc 1 u).filter fun n => ∀ p : ℕ, p.Prime → p ∣ n → p*p ≤ u)
  let B := ((Ioc y x).filter fun n => ∀ p : ℕ, p.Prime → p ∣ n → p*p ≤ x)
  have su : S y ∪ B ⊆ S x := by
    intro n hn
    rcases mem_union.mp hn with a|a
    · obtain ⟨m,hp⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨Icc_subset_Icc le_rfl le m,fun p pr dv => (hp p pr dv).trans le⟩
    obtain ⟨m,hp⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Ioc.mp m).1; omega,(mem_Ioc.mp m).2⟩,hp⟩
  have dis : Disjoint (S y) B := disjoint_left.mpr fun n m a =>
    (mem_Ioc.mp (mem_filter.mp a).1).1.not_ge (mem_Icc.mp (mem_filter.mp m).1).2
  have cnt := card_le_card su
  rw [card_union_of_disjoint dis] at cnt
  have u : (B.card:ℚ) ≤ ((profile x : ℚ) - profile y) := by
    rw [le_sub_iff_add_le',profile_eq,profile_eq]
    exact_mod_cast cnt
  apply le_trans (sum_le_sum (s:=Ioc y x) (fun n hn =>
    hit_point h (mem_Icc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega,(mem_Ioc.mp hn).2⟩)))
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left u (by norm_num)

theorem short_window (h : InBand x P) (mass : 1/20 ≤ mu P) (le : y ≤ x) :
    x-y ≤ 3600*(profile x - profile y) + 400*(P.card*P.card) := by
  have lo := total_lower h le
  have hi := total_upper h le
  have l : (y:ℚ) ≤ x := by exact_mod_cast le
  have ge := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) mass 2) (sub_nonneg.mpr l)
  have out : (x:ℚ) + 3600*profile y ≤ y + 3600*profile x + 400*((P.card:ℚ)*P.card) := by
    linarith only [lo,hi,ge]
  have key : x + 3600 * profile y ≤ y + 3600 * profile x + 400 * (P.card * P.card) := by
    exact_mod_cast out
  omega

#print axioms short_window
end E1189.SharpPool
