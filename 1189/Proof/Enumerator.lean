import Arithmetic
import Mathlib.Data.Nat.Log

/-!
# An enumerator for joint statistics, evaluated without a cutoff search

The arithmetic input uses one common period. For each vector, the
recursion processes a decreasing list of integers, recording elementary
symmetric sums and a weight on the first selected index. The computed
function does not call the covering predicate or generate candidates.
-/

namespace E1189.Contraction
open Finset

/-- The extra factor w is used only at the largest index. -/
def ranked (w : ℕ → ℕ) : List ℕ → ℕ → Row → ℤ
  | [], k, _ => if k = 0 then w 0 else 0
  | _ :: _, 0, _ => w 0
  | d :: ds, k+1, f => ranked w ds (k+1) f + (w d : ℤ) * f d * elem ds k f

theorem ranked_eq (w : ℕ → ℕ) (ds : List ℕ) (hn : ds.Nodup)
    (ord : ds.Pairwise (· > ·)) (k : ℕ) (f : Row) :
    ranked w ds k f = ∑ S ∈ ds.toFinset.powersetCard k, (w (S.sup id) : ℤ) * mon S f := by
  induction ds generalizing k with
  | nil =>
    cases k with
    | zero => simp [ranked, mon]
    | succ k => simp [ranked, (powersetCard_eq_empty (s := (∅:Finset ℕ)) (n := k+1)).mpr (by simp)]
  | cons d ds ih =>
    obtain ⟨h,hn⟩ := List.nodup_cons.mp hn
    have hd : d ∉ ds.toFinset := by simpa
    obtain ⟨top,order⟩ := List.pairwise_cons.mp ord
    cases k with
    | zero => simp [ranked, mon]
    | succ k =>
      have notmem : ∀ S ∈ ds.toFinset.powersetCard k, d ∉ S :=
        fun S hS h' => hd ((mem_powersetCard.mp hS).1 h')
      have dis : Disjoint (ds.toFinset.powersetCard (k+1))
          ((ds.toFinset.powersetCard k).image (insert d)) := by
        rw [disjoint_left]
        rintro S hS hT
        obtain ⟨T,_,rfl⟩ := mem_image.mp hT
        exact hd ((mem_powersetCard.mp hS).1 (mem_insert_self _ _))
      have inj : Set.InjOn (insert d) (↑(ds.toFinset.powersetCard k) : Set (Finset ℕ)) := by
        intro V hV W hW he
        simpa [notmem V hV, notmem W hW] using congrArg (fun T : Finset ℕ => T.erase d) he
      rw [ranked, ih hn order, elem_eq ds hn, List.toFinset_cons, powersetCard_succ_insert hd, sum_union dis,
          sum_image inj, mul_sum]
      congr 1
      apply sum_congr rfl
      intro S hS
      have hd' : S.sup id ≤ d := Finset.sup_le fun a ha =>
        Nat.le_of_lt (top a (List.mem_toFinset.mp ((mem_powersetCard.mp hS).1 ha)))
      rw [sup_insert, id_eq, sup_eq_left.mpr hd', mon, mon, prod_insert (notmem S hS), mul_assoc]


def evaluate (U : Finset ℕ) (k : ℕ) (w v : ℕ → ℕ) : ℤ :=
  minimalForm U (fun f => ranked w (elems U).reverse k (fun d => (v d : ℤ)*f d))

def wt (w v : ℕ → ℕ) (S : Finset ℕ) : ℕ := w (S.sup id) * ∏ d ∈ S, v d

theorem eval_expand (U : Finset ℕ) (k : ℕ) (w v : ℕ → ℕ) :
    evaluate U k w v = ∑ S ∈ U.powersetCard k, (wt w v S : ℤ) * coeff (minimalForm U) S := by
  have ord : (elems U).reverse.Pairwise (· > ·) := by
    rw [List.pairwise_reverse, elems]
    exact List.pairwise_lt_range.filter _
  have hu : (elems U).reverse.toFinset = U := by ext; simp
  have e : (fun f => ranked w (elems U).reverse k (fun d => (v d : ℤ)*f d)) =
      ∑ S ∈ U.powersetCard k, fun f => (wt w v S : ℤ) * mon S f := by
    funext f
    rw [ranked_eq _ _ (List.nodup_reverse.mpr (elems_nodup U)) ord,hu, sum_apply]
    refine sum_congr rfl fun S hS => ?_
    rw [mon, prod_mul_distrib, wt, Nat.cast_mul, Nat.cast_prod, mon, mul_assoc]
  rw [evaluate,e,map_sum]
  exact sum_congr rfl fun S _ => pull (minimalForm U) _ (mon S)

def weighted (k : ℕ) (w v : ℕ → ℕ) : ℕ :=
  let U := pool (maxValue k)
  (evaluate U k w v).toNat / (scale (bound U)).toNat

theorem weighted_eq (k : ℕ) (w v : ℕ → ℕ) :
    weighted k w v = ∑ S ∈ familyAt k (maxValue k), wt w v S := by
  let x := maxValue k
  let U := pool x
  let a := scale (bound U)
  let value := ∑ S ∈ familyAt k x, wt w v S
  have f : familyAt k x = (U.powersetCard k).filter (fun S => check S = true) := by
    ext S
    rw [familyAt_spec, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨hi,hk,he⟩
      exact ⟨⟨(pool_spec hi).mpr he, hk⟩,(check_spec hi.1).mpr hi⟩
    · rintro ⟨⟨hs,hk⟩,hc⟩
      have hi := (check_spec (S := S) (fun i h => pool_valid x i (hs h))).mp hc
      exact ⟨hi,hk,(pool_spec hi).mp hs⟩
  have eq : evaluate U k w v = (value : ℤ) * a := by
    unfold value
    rw [eval_expand, f, Nat.cast_sum, sum_mul, sum_filter]
    apply sum_congr rfl
    intro S hS
    rw [minimal_coeff (pool_valid x) (mem_powersetCard.mp hS).1]
    split
    · rfl
    · rw [mul_zero]
  have ha : 0 < a := scale_pos _
  change (evaluate U k w v).toNat / a.toNat = value
  rw [eq, Int.toNat_mul (Int.natCast_nonneg _) ha.le,Int.toNat_natCast,
    Nat.mul_div_cancel _ (by omega : 0 < a.toNat)]

def radix (k : ℕ) : ℕ := 2^(pool (maxValue k)).card + 2
def encoded (k : ℕ) : ℕ :=
  weighted k (fun d => (radix k)^(maxValue k - d)) (fun _ => 1)
def directMinimum (k : ℕ) := maxValue k - Nat.log (radix k) (encoded k)
def directCount (k : ℕ) := encoded k % (radix k - 1)

theorem encoded_eq (k : ℕ) :
    encoded k = ∑ S ∈ familyAt k (maxValue k), (radix k)^(maxValue k - S.sup id) := by
  simp [encoded, weighted_eq, wt]

theorem radix_large (k : ℕ) : (familyAt k (maxValue k)).card < radix k - 1 := by
  have h : familyAt k (maxValue k) ⊆ (pool (maxValue k)).powerset := by
    intro S hS
    obtain ⟨hi,_,hv⟩ := familyAt_spec.mp hS
    exact mem_powerset.mpr ((pool_spec hi).mpr hv)
  have le := card_le_card h
  rw [card_powerset] at le
  unfold radix
  omega

theorem radix_pos (k : ℕ) : 1 < radix k := by exact Nat.succ_lt_succ (Nat.succ_pos _)

theorem log_encoded (k : ℕ) (hk : 5 ≤ k) :
    Nat.log (radix k) (encoded k) = maxValue k - leastModulus k := by
  have b := radix_pos k
  let y := maxValue k - leastModulus k
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [encoded_eq]
    obtain ⟨S,hS,hc,hs⟩ := (exact_minimum k hk).1
    have hv := universal_bound k S hS hc
    have h := familyAt_spec.mpr ⟨hS,hc,hv⟩
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) h)
    rw [hs]
  · rw [encoded_eq]
    have d : (familyAt k (maxValue k)).card < radix k := by
      have t := radix_large k
      omega
    calc
      _ ≤ (familyAt k (maxValue k)).card • ((radix k)^y) := by
        apply sum_le_card_nsmul
        intro S hS
        obtain ⟨hi,hc,_⟩ := familyAt_spec.mp hS
        have m : leastModulus k ≤ S.sup id := (exact_minimum k hk).2 ⟨S,hi,hc,rfl⟩
        exact Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left m _)
      _ < (radix k)^(y+1) := by
        rw [smul_eq_mul,pow_succ']
        exact Nat.mul_lt_mul_of_pos_right d (Nat.pow_pos (by omega))

theorem direct_minimum (k : ℕ) (hk : 5 ≤ k) :
    IsLeast (Largest k) (directMinimum k) := by
  have h := exact_minimum k hk
  have hle : leastModulus k ≤ maxValue k := h.2 (exact_maximum k hk).1
  rw [directMinimum,log_encoded k hk,Nat.sub_sub_self hle]
  exact h

theorem residue (k : ℕ) (F : Finset (Finset ℕ)) :
    (∑ S ∈ F, (radix k)^(maxValue k - S.sup id)) ≡ F.card [MOD radix k - 1] := by
  have hb : 1 ≡ radix k [MOD radix k - 1] :=
    (Nat.modEq_iff_dvd' (radix_pos k).le).mpr (dvd_refl _)
  induction F using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert S F hS ih =>
    rw [sum_insert hS,card_insert_of_notMem hS,Nat.add_comm F.card]
    have hpow := (hb.symm.pow (maxValue k - S.sup id))
    rw [one_pow] at hpow
    exact hpow.add ih

theorem direct_count (k : ℕ) :
    directCount k = {S : Finset ℕ | Irred S ∧ S.card = k}.ncard := by
  rw [directCount,encoded_eq, ← exact_count]
  have h := residue k (familyAt k (maxValue k))
  rw [Nat.ModEq, Nat.mod_eq_of_lt (radix_large k)] at h
  exact h

theorem both (k : ℕ) (hk : 5 ≤ k) :
    IsLeast (Largest k) (maxValue k - Nat.log (radix k) (encoded k)) ∧
    IsGreatest (Largest k) (maxValue k) ∧
    encoded k % (radix k - 1) = {S : Finset ℕ | Irred S ∧ S.card = k}.ncard :=
  ⟨direct_minimum k hk, exact_maximum k hk, direct_count k⟩

#check both
#print axioms weighted_eq
#print axioms direct_minimum
#print axioms direct_count
#print axioms both
end E1189.Contraction
