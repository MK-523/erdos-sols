import PackedStripe
namespace E1189.Packed
set_option maxHeartbeats 1500000
variable {N b w j : ℕ}

def lowMask (N b : ℕ) := (2^(N*b)-1) ^^^ stripe (N*b) b 1 (b-1)
def anyBit (N b w : ℕ) := w ||| ((w &&& lowMask N b) + lowMask N b)

private theorem visible (hb : 0 < b) (hj : j < N) {i : ℕ} (hi : i < b) :
    (lowMask N b).testBit (j*b+i) = decide (i < b-1) := by
  have span : j*b+i < N*b := by
    have p := Nat.mul_le_mul_right b hj
    rw [Nat.succ_mul] at p
    omega
  have h := stripe_spec (N:=N*b) (r:=b-1) (s:=1) (by decide) hb (by omega) span
  rw [Nat.div_one,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hi] at h
  rw [lowMask,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true span]
  by_cases e : i = b-1
  · rw [h.mpr e,decide_eq_false (by omega : ¬ i < b-1)]
    rfl
  rw [(Bool.not_eq_true _).mp (h.not.mpr e),decide_eq_true (by omega : i < b-1)]
  rfl

private def panel (w j b : ℕ) := w / 2^(j*b) % 2^b

private theorem atBit (w j b i : ℕ) :
    (panel w j b).testBit i = (decide (i < b) && w.testBit (j*b+i)) := by
  rw [panel,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,add_comm i]

private theorem mask_val (hb : 0 < b) (hj : j < N) :
    panel (lowMask N b) j b = 2^(b-1)-1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [atBit,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < b
  · rw [visible hb hj hi,decide_eq_true hi,Bool.true_and]
  rw [decide_eq_false hi,decide_eq_false (by omega : ¬ i < b-1),Bool.false_and]

private theorem mask_le (w : ℕ) (hb : 0 < b) (hj : j < N) :
    panel (w &&& lowMask N b) j b ≤ 2^(b-1)-1 := by
  rw [← mask_val hb hj]
  apply Nat.le_of_testBit
  intro i
  simp only [atBit,Nat.testBit_and,Bool.and_eq_true]
  exact fun h => ⟨h.1,h.2.2⟩

private theorem tiny {x i : ℕ} (h : x < 2^(i+1)) : x.testBit i = true ↔ 2^i ≤ x := by
  by_cases hi : x < 2^i
  · simp [Nat.testBit_lt_two_pow hi,hi.not_ge]
  rw [pow_succ] at h
  have t : x / 2^i = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [Nat.testBit_eq_decide_div_mod_eq,t]
  exact iff_of_true rfl (by omega)

private theorem carry {x y : ℕ} (hb : 0 < b) (hj : j < N)
    (hx : ∀ i, x.testBit i = true → (lowMask N b).testBit i = true)
    (hy : ∀ i, y.testBit i = true → (lowMask N b).testBit i = true) :
    x % 2^(j*b) + y % 2^(j*b) < 2^(j*b) := by
  cases j with
  | zero => simp [Nat.mod_one]
  | succ j =>
    let i := j*b+(b-1)
    have eq : (j+1)*b = i+1 := by rw [Nat.succ_mul]; unfold i; omega
    rw [eq]
    have small (z : ℕ) (hz : ∀ t, z.testBit t = true → (lowMask N b).testBit t = true) :
        z % 2^(i+1) < 2^i := by
      by_contra! l
      have m := (tiny (Nat.mod_lt z (by exact Nat.pow_pos (by decide : 0<2) : 0 < 2^(i+1)))).mpr l
      rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega : i<i+1),Bool.true_and] at m
      have n := hz i m
      dsimp only [i] at n
      rw [visible hb (show j < N by omega) (show b-1 < b by omega)] at n
      simp at n
    exact lt_of_lt_of_eq (Nat.add_lt_add (small x hx) (small y hy)) (by rw [pow_succ,mul_two])

private theorem within (w : ℕ) (hb : 0 < b) (hj : j < N) :
    ((w &&& lowMask N b) + lowMask N b).testBit (j*b+(b-1)) = true ↔
      0 < panel (w &&& lowMask N b) j b := by
  let x := w &&& lowMask N b
  let y := lowMask N b
  have add : (x + y) / 2^(j*b) = x / 2^(j*b) + y / 2^(j*b) :=
    Nat.add_div_eq_of_add_mod_lt (carry hb hj
      (fun i h => by rw [Nat.testBit_and,Bool.and_eq_true] at h;exact h.2) (fun _ h => h))
  have hpow : 2^b = 2^(b-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel hb]
  have pos : 0 < 2^(b-1) := Nat.pow_pos (by decide)
  have sum : panel x j b + panel y j b < 2^b := by
    have m : panel x j b ≤ 2^(b-1)-1 := mask_le w hb hj
    rw [show panel y j b = _ from mask_val hb hj,hpow]
    omega
  have e : panel (x+y) j b = panel x j b + panel y j b := by
    rw [panel,add,Nat.add_mod]
    exact Nat.mod_eq_of_lt sum
  have m := atBit (x+y) j b (b-1)
  rw [decide_eq_true (by omega : b-1 < b),Bool.true_and,e] at m
  change (x+y).testBit (j*b+(b-1)) = true ↔ 0 < panel x j b
  rw [←m,tiny (i:=b-1) (by rw [Nat.sub_add_cancel hb];exact sum),
    show panel y j b = _ from mask_val hb hj]
  omega

theorem anyBit_spec (hb : 0 < b) (hj : j < N) :
    (anyBit N b w).testBit (j*b+(b-1)) = true ↔ ∃ i < b, w.testBit (j*b+i) = true := by
  rw [anyBit,Nat.testBit_or,Bool.or_eq_true,within w hb hj]
  constructor
  · rintro (h|h)
    · exact ⟨b-1,by omega,h⟩
    by_contra no
    apply h.ne'
    apply Nat.eq_of_testBit_eq
    intro i
    rw [atBit,Nat.testBit_and,Nat.zero_testBit]
    by_cases hi : i < b
    · have m : w.testBit (j*b+i) = false := (Bool.not_eq_true _).mp (fun m => no ⟨i,hi,m⟩)
      rw [m]
      simp
    rw [decide_eq_false hi,Bool.false_and]
  rintro ⟨i,hi,e⟩
  by_cases top : i = b-1
  · exact .inl (top ▸ e)
  right
  apply Nat.pos_of_ne_zero
  intro z
  have k := atBit (w &&& lowMask N b) j b i
  rw [z,Nat.zero_testBit,decide_eq_true hi,Nat.testBit_and,e,visible hb hj hi,
    decide_eq_true (by omega : i<b-1)] at k
  contradiction

#print axioms anyBit_spec
end E1189.Packed
