import Exact

/-! Bounded vectors as digits, with a uniform window for testing coverage. -/
namespace E1189.Packed
set_option maxHeartbeats 800000

def digit (B n i : ℕ) := n / B^i % B

theorem pack_digits {k B : ℕ} (hB : 0 < B) (v : Fin k → ℕ) (h : ∀ i, v i < B) :
    ∃ n < B^k, ∀ i : Fin k, digit B n i.val = v i := by
  induction k with
  | zero => exact ⟨0,by simp,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨n,hn,e⟩ := ih (fun i => v i.succ) (fun i => h i.succ)
    refine ⟨v 0 + B*n,?_,?_⟩
    · have q := Nat.mul_le_mul_left B hn
      rw [Nat.mul_succ] at q
      rw [pow_succ']
      have := h 0
      omega
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change digit B _ 0 = v 0
      rw [digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0)]
    change digit B _ (j.val+1) = v _
    rw [digit,pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hB,
      Nat.div_eq_of_lt (h 0),zero_add]
    exact e j

theorem period_bound {B : ℕ} (ds : List ℕ) (v : ∀ d ∈ ds, 1 < d)
    (h : ∀ d ∈ ds, d < B) : period ds ≤ B^ds.length := by
  induction ds with
  | nil => simp [period]
  | cons d ds ih =>
    have u := v d (by simp)
    have ub := h d (by simp)
    have w : ∀ a ∈ ds, 1 < a := fun a ha => v a (List.mem_cons_of_mem _ ha)
    rw [period,List.length_cons,pow_succ']
    exact le_trans (Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < d) (period_pos ds w))
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)))
      (Nat.mul_le_mul ub.le (ih w (fun a ha => h a (List.mem_cons_of_mem _ ha))))

theorem covers_window {S : Finset ℕ} {B k : ℕ} (hp : 0 < B) (v : Valid S)
    (h : ∀ d ∈ S, d < B) (len : S.card ≤ k) (a : ℕ → ℕ)
    (cover : ∀ x < B^k, ∃ d ∈ S, ∃ q : ℕ, d*q + a d = x) : Covers S := by
  refine ⟨fun d => a d, fun x => ?_⟩
  have good : ∀ d ∈ S.toList, 1 < d := fun d hd => v d (Finset.mem_toList.mp hd)
  have pp := period_pos S.toList good
  have bound := (period_bound S.toList good (fun d hd => h d (Finset.mem_toList.mp hd))).trans
    (Nat.pow_le_pow_right hp (by simpa using len : S.toList.length ≤ k))
  have pos : (0 : ℤ) < period S.toList := by omega
  have hm := Int.emod_nonneg x pos.ne'
  have hl := Int.emod_lt_of_pos x pos
  obtain ⟨d,hd,q,e⟩ := cover (x % (period S.toList : ℤ)).toNat (by omega)
  refine ⟨d,hd,?_⟩
  have dv : (d : ℤ) ∣ ↑(period S.toList) :=
    Int.natCast_dvd_natCast.mpr (dvd_period (Finset.mem_toList.mpr hd))
  unfold Int.ModEq
  rw [←Int.emod_emod_of_dvd x dv,←Int.toNat_of_nonneg hm,←e,Nat.cast_add,Nat.cast_mul,
    add_comm,Int.add_mul_emod_self_left]

#print axioms pack_digits
#print axioms covers_window
end E1189.Packed
