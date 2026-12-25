import Scale

/-! Quantitative concentration of the number of divisors of the lcm.
The loss accumulated by the last rows of the fractional envelope controls
the square of the deficit in the logarithm of the divisor count. -/

noncomputable section
namespace E1189.Short
open Finset Real Layers Envelope
set_option maxHeartbeats 1800000

theorem bank_lower_area {n : ℕ} (hn : 10 ≤ n) :
    0 < bank n ∧
    ∑ r ∈ range n, value (n+1) (r+1) ≤ log (bank n) +
      (n:ℝ) * (12 * log ((n:ℝ)+2) + 4) := by
  obtain ⟨ps,p,⟨h,hpos,harea⟩,hp,hc,hstop⟩ :=
    pack_exists (show 2 ≤ n+1 by omega) (show n-2 ≤ n+1 by omega)
  have b := product_bank h.1 (h.three hp hn (Nat.le_succ n) hstop)
    (show cost ps+2 ≤ n by omega)
  refine ⟨hpos.trans_le b,?_⟩
  have u := log_le_log (show (0:ℝ) < (product ps:ℝ) by positivity)
    (show (product ps:ℝ) ≤ (bank n:ℝ) by exact_mod_cast b)
  have hc' : cost ps ≤ n := by omega
  have last := final_area h hp (show n ≤ n+1 by omega) hc' hstop
  have z := log_nonneg (show 1 ≤ (↑(n+1 : ℕ):ℝ)+1 by simp; positivity)
  have v := mul_le_mul_of_nonneg_right (show (cost ps:ℝ) ≤ n by exact_mod_cast hc')
    (show 0 ≤ 3 * log ((↑(n+1 : ℕ):ℝ)+1) + 1 by positivity)
  rw [show (n:ℝ)+2 = ↑(n+1:ℕ)+1 by push_cast; ring]
  linarith only [harea,last,u,v]

theorem value_scaled (N : ℕ) {r n : ℕ} (h : r ≤ n) (hn : 0 < n) :
    (r:ℝ) * value N n ≤ (n:ℝ) * value N r := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  rw [mul_comm (n:ℝ),← div_le_iff₀ np]
  have : Nonempty {a : ℝ // 0 ≤ a} := ⟨⟨0, le_rfl⟩⟩
  apply le_ciInf
  rintro ⟨a,ha⟩
  change _ ≤ price N r a
  rw [div_le_iff₀ np]
  apply le_trans (mul_le_mul_of_nonneg_left (value_le_price N n ha) (Nat.cast_nonneg r))
  have t : 0 ≤ ∑ p ∈ Envelope.primes N, surplus N p a :=
    sum_nonneg fun _ _ => surplus_nn ..
  have u := mul_le_mul_of_nonneg_right (show (r:ℝ) ≤ n by exact_mod_cast h) t
  unfold price
  linarith only [u]

theorem value_cap (N n : ℕ) : value N n ≤ n * log 2 := by
  have p : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  apply le_trans (value_le_price N n p)
  have off (q) (hq : q ∈ Envelope.primes N) : surplus N q (log 2) = 0 := by
    have hq' := (prime_mem.mp hq).1.two_le
    have g : 1 ≤ (↑(q-1):ℝ) := by exact_mod_cast (show 1 ≤ q-1 by omega)
    apply sum_eq_zero
    intro j _
    apply max_eq_right
    apply sub_nonpos.mpr
    calc
      profit j ≤ profit 0 := profit_mono (Nat.zero_le _)
      _ = log 2 := by norm_num [profit]
      _ ≤ log 2 * ↑(q-1) := le_mul_of_one_le_right p g
  rw [price,sum_eq_zero off,add_zero,mul_comm]

def endpoint (n : ℕ) := value (n+1) n
def logCut (n : ℕ) := log ((cutoff bank n:ℝ)+1)

theorem logCut_nonneg (n : ℕ) : 0 ≤ logCut n := log_nonneg (by simp)

theorem logCut_upper {n : ℕ} (hn : 5 ≤ n) :
    logCut n ≤ endpoint n + Envelope.error (n+1) 2 := by
  have some_large : ∃ j : Fin n, cutoff bank n < budgetMax n (j.val+1) := by
    by_contra! none
    have up := packed_upper (F := familyAt n (maxValue n))
      (n := n) (L := Nat.log 2 n) (fun _ hs => by
        obtain ⟨irr,eq,_⟩ := familyAt_spec.mp hs
        rw [← eq]
        exact packed irr _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _))
    have eq : upper_capped n (Nat.log 2 n) (cutoff bank n) =
        (n+2)^(3*n+3*n*(Nat.log 2 n)) * ∏ j : Fin n, budgetMax n (j.val+1) := by
      unfold upper_capped
      congr 1
      exact prod_congr rfl (fun j _ => min_eq_left (none j))
    have ub : numberOfSets n ≤ upper_capped n (Nat.log 2 n) (cutoff bank n) := by
      rw [eq]
      exact up
    have h := (Nat.mul_le_mul_right (2^n) ub).trans
      ((cutoff_spec bank (by omega)).trans (bank_lower n))
    have gt : 1 < 2^n := one_lt_pow₀ (by decide) (by omega)
    exact (lt_mul_of_one_lt_right (total_pos hn) gt).not_ge h
  obtain ⟨j,hj⟩ := some_large
  unfold logCut endpoint
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  calc
    (cutoff bank n:ℝ)+1 ≤ (budgetMax n (j.val+1):ℝ) := by exact_mod_cast hj
    _ ≤ _ := (budgetMax_bound n (j.val+1)).trans <|
      Real.exp_monotone (add_le_add (value_mono _ j.isLt) le_rfl)

def loss (n i : ℕ) :=
  value (n+1) (i+1) - min (value (n+1) (i+1)) (logCut n)

theorem loss_nonneg (n i : ℕ) : 0 ≤ loss n i := sub_nonneg.mpr (min_le_left _ _)

private theorem next_bound (n : ℕ) :
    ((upper_capped n (Nat.log 2 n) (cutoff bank n+1) * 2^n : ℕ) : ℝ) ≤
      exp ((3*(n:ℝ)+3*n*(Nat.log 2 n)) * log ((n:ℝ)+2) +
        (∑ i ∈ range n, (value (n+1) (i+1) - loss n i + Envelope.error (n+1) 2)) +
        n * log 2) := by
  let D := cutoff bank n + 1
  have step (j : Fin n) :
      ((min (budgetMax n (j.val+1)) D : ℕ) : ℝ) ≤
      exp (value (n+1) (j.val+1) - loss n j.val + Envelope.error (n+1) 2) := by
    let a := value (n+1) (j.val+1)
    let b := Envelope.error (n+1) 2
    rw [Nat.cast_min, loss, sub_sub_cancel]
    have hb : logCut n ≤ logCut n + b := le_add_of_nonneg_right (error_ge_zero ..)
    have x : (D:ℝ) = exp (logCut n) := by
      unfold logCut D
      rw [Real.exp_log (by positivity),Nat.cast_add,Nat.cast_one]
    rw [x]
    have h : min a (logCut n) + b = min (a+b) (logCut n+b) := by
      rcases le_total a (logCut n) with h|h
      · rw [min_eq_left h,min_eq_left (add_le_add h (le_refl b))]
      · rw [min_eq_right h,min_eq_right (add_le_add h (le_refl b))]
    rw [h,Real.exp_monotone.map_min]
    exact min_le_min (budgetMax_bound _ _) (Real.exp_monotone hb)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.exp_add,Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ) < 2)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Real.exp_add,show 3*(n:ℝ)+3*n*(Nat.log 2 n) = ↑(3*n+3*n*(Nat.log 2 n):ℕ) by
    push_cast; rfl,Real.exp_nat_mul,Real.exp_log (by positivity),Real.exp_sum,prod_range]
  unfold upper_capped
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_prod]
  rw [Nat.cast_add,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact prod_le_prod (fun _ _ => by positivity) (fun i _ => step i)

theorem loss_upper {n : ℕ} (hn : 10 ≤ n) (hlt : logCut n < endpoint n) :
    ∑ i ∈ range n, loss n i ≤ 54*(n:ℝ)*(log n)^2 := by
  have hsmall : cutoff bank n + 1 ≤ 2^(n+1) := by
    by_contra! h
    have h' : (2:ℝ)^n ≤ (cutoff bank n:ℝ)+1 := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) n.le_succ).trans h.le
    have hlog := log_le_log (by positivity) h'
    rw [Real.log_pow] at hlog
    exact hlt.not_ge ((value_cap _ _).trans hlog)
  have h : bank n < upper_capped n (Nat.log 2 n) (cutoff bank n+1) * 2^n :=
    lt_of_not_ge (fun he => (Nat.lt_succ_self _).not_ge (le_cutoff hsmall he))
  obtain ⟨p,a⟩ := bank_lower_area hn
  have b := (Real.log_le_iff_le_exp (show 0 < (bank n:ℝ) by positivity)).mpr
    ((Nat.cast_le.mpr h.le).trans (next_bound n))
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at b
  obtain ⟨l,u,m⟩ := Scale.logs hn
  have np := Nat.cast_nonneg (α:=ℝ) n
  have x : 3*(n:ℝ)+3*n*(Nat.log 2 n) ≤ 9*n*log n := by
    nlinarith only [mul_le_mul_of_nonneg_left l np,mul_le_mul_of_nonneg_left m np]
  have s : 0 ≤ log n := by linarith
  have z := mul_le_mul x u (Real.log_nonneg (by linarith)) (by positivity)
  have v : Envelope.error (n+1) 2 + (12 * log ((n:ℝ)+2) + 4) + log 2 ≤ 36*(log n)^2 := by
    have t := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    unfold Envelope.error
    norm_num [add_assoc]
    nlinarith
  linarith only [a,b,z,mul_le_mul_of_nonneg_left v np]

theorem loss_lower {n : ℕ} (hn : 0 < n) (hlt : logCut n < endpoint n) :
    (n:ℝ) * (endpoint n - logCut n)^2 ≤
      4 * endpoint n * ∑ i ∈ range n, loss n i := by
  let f := endpoint n
  let q := logCut n
  let x := (n:ℝ) * (f-q) / (2*f)
  let t := ⌊x⌋₊ + 1
  have q0 : 0 ≤ q := logCut_nonneg n
  have f0 : 0 < f := q0.trans_lt hlt
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have gap : 0 < f-q := sub_pos.mpr hlt
  have xp : 0 ≤ x := by unfold x; positivity
  have xl : x < (n:ℝ) := (div_lt_iff₀ (by positivity : 0 < 2*f)).mpr
    (mul_lt_mul_of_pos_left (by linarith) np)
  have ht : t ≤ n := (Nat.floor_lt xp).mpr xl
  have tx : x < (t:ℝ) := by
    unfold t
    rw [Nat.cast_succ]
    exact Nat.lt_floor_add_one _
  have lo (j) (hj : j ∈ range t) : (f-q) / 2 ≤ loss n (n-t+j) := by
    let r := n-t+j+1
    have hr : r ≤ n := by unfold r; have := mem_range.mp hj; omega
    have xlo : (n:ℝ) - r ≤ x := by
      have hf := Nat.floor_le xp
      have et : (t:ℝ) = ↑⌊x⌋₊ + 1 := Nat.cast_succ _
      unfold r
      rw [Nat.cast_succ,Nat.cast_add,Nat.cast_sub ht]
      linarith only [hf,et,Nat.cast_nonneg (α:=ℝ) j]
    have mul : ((n:ℝ) - r) * (2*f) ≤ (n:ℝ) * (f-q) := (le_div_iff₀ (by positivity)).mp xlo
    have scale : (r:ℝ) * f ≤ (n:ℝ) * value (n+1) r := value_scaled _ hr hn
    have bound : (f-q) / 2 ≤ value (n+1) r - q := by
      apply le_of_mul_le_mul_left _ np
      linarith only [mul,scale]
    exact bound.trans (sub_le_sub_left (min_le_right _ _) _)
  have top : (t:ℝ) * ((f-q)/2) ≤ ∑ i ∈ range n, loss n i := by
    have eq : ∑ i ∈ range n, loss n i =
        (∑ i ∈ range (n-t), loss n i) + ∑ j ∈ range t, loss n (n-t+j) := by
      rw [← sum_range_add,Nat.sub_add_cancel ht]
    have short := sum_le_sum lo
    rw [sum_const,card_range,nsmul_eq_mul] at short
    rw [eq]
    exact short.trans (le_add_of_nonneg_left (sum_nonneg fun i _ => loss_nonneg ..))
  have tm : (n:ℝ) * (f-q) ≤ (t:ℝ) * (2*f) :=
    ((div_lt_iff₀ (by positivity)).mp tx).le
  change (n:ℝ) * (f-q)^2 ≤ 4*f * _
  linarith only [mul_le_mul_of_nonneg_right tm gap.le,mul_le_mul_of_nonneg_left top f0.le]

theorem cutoff_gap {n : ℕ} (hn : 10 ≤ n) (hle : logCut n ≤ endpoint n) :
    (endpoint n - logCut n)^2 ≤ 216 * endpoint n * (log n)^2 := by
  have fp : 0 ≤ endpoint n := value_nonneg .. 
  rcases hle.eq_or_lt with he|hlt
  · rw [he,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_left _ np
  have h := loss_lower (show 0 < n by omega) hlt
  linarith only [h,mul_le_mul_of_nonneg_left (loss_upper hn hlt) fp]

#print axioms bank_lower_area
#print axioms logCut_upper
#print axioms cutoff_gap

end E1189.Short
