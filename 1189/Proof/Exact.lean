import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Image
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A terminating solver for the least possible largest modulus in Erdős 1189.
    The specification quantifies over all integers and all assignments on
    every proper subset. Only finite arithmetic is used by the solver. -/
namespace E1189
open Finset

def Valid (S : Finset ℕ) := ∀ d ∈ S, 1 < d

def Covers (S : Finset ℕ) : Prop :=
  ∃ a : ℕ → ℤ, ∀ x : ℤ, ∃ d ∈ S, x ≡ a d [ZMOD (d : ℤ)]

def Irred (S : Finset ℕ) : Prop :=
  Valid S ∧ Covers S ∧ ∀ T : Finset ℕ, T ⊂ S → ¬ Covers T

def Largest (k : ℕ) : Set ℕ :=
  {v | ∃ S : Finset ℕ, Irred S ∧ S.card = k ∧ S.sup id = v}

theorem mono {S T : Finset ℕ} (h : S ⊆ T) : Covers S → Covers T := by
  rintro ⟨a, ha⟩
  refine ⟨a, fun x => ?_⟩
  obtain ⟨d, hd, hdx⟩ := ha x
  exact ⟨d, h hd, hdx⟩

theorem deletion (S : Finset ℕ) :
    (∀ T : Finset ℕ, T ⊂ S → ¬ Covers T) ↔ ∀ d ∈ S, ¬ Covers (S.erase d) := by
  constructor
  · exact fun h d hd => h _ (erase_ssubset hd)
  · intro h T ht hc
    obtain ⟨d, hd, hdt⟩ := exists_of_ssubset ht
    exact h d hd (mono (subset_erase.mpr ⟨ht.1,hdt⟩) hc)

/-- A period of the congruences, computed without taking their product. -/
def period : List ℕ → ℕ
  | [] => 1
  | d :: ds => Nat.lcm d (period ds)

theorem period_pos (ds : List ℕ) (hv : ∀ d ∈ ds, 1 < d) : 0 < period ds := by
  induction ds with
  | nil => exact Nat.zero_lt_one
  | cons d ds ih =>
    exact Nat.lcm_pos (Nat.lt_trans Nat.zero_lt_one (hv d (by simp)))
      (ih (fun n hn => hv n (List.mem_cons_of_mem _ hn)))

theorem dvd_period {ds : List ℕ} {d : ℕ} (hd : d ∈ ds) : d ∣ period ds := by
  induction ds with
  | nil => simp at hd
  | cons n ns ih =>
    rw [period]
    rcases List.mem_cons.mp hd with eq | hm
    · subst d; exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih hm) (Nat.dvd_lcm_right _ _)

/-- Recursively delete one residue class at a time from a list of holes. -/
def fill : List ℕ → List ℕ → Bool
  | [], xs => xs.isEmpty
  | d :: ds, xs =>
    (List.range d).any fun r => fill ds (xs.filter fun x => x % d != r)

theorem fill_spec (ds xs : List ℕ) (hn : ds.Nodup) (hv : ∀ d ∈ ds, 1 < d) :
    fill ds xs = true ↔
      ∃ a : ℕ → ℤ, ∀ x ∈ xs, ∃ d ∈ ds, (x : ℤ) ≡ a d [ZMOD (d : ℤ)] := by
  induction ds generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [fill]
    | cons x xs => simp [fill]; exact ⟨x,fun h => (h rfl).elim⟩
  | cons d ds ih =>
    obtain ⟨hnot, hn'⟩ := List.nodup_cons.mp hn
    have hv' : ∀ e ∈ ds, 1 < e := fun e he => hv e (List.mem_cons_of_mem _ he)
    have hd := hv d (by simp)
    rw [fill, List.any_eq_true]
    constructor
    · rintro ⟨r,hr,hfill⟩
      have hrd : r < d := List.mem_range.mp hr
      obtain ⟨a,ha⟩ := (ih _ hn' hv').mp hfill
      refine ⟨fun e => if e = d then ↑r else a e, fun x hx => ?_⟩
      by_cases heq : x % d = r
      · refine ⟨d, by simp, ?_⟩
        simp only [if_true, Int.ModEq, ← Int.natCast_emod, heq, Nat.mod_eq_of_lt hrd]
      · obtain ⟨e,he,hit⟩ := ha x (List.mem_filter.mpr ⟨hx,bne_iff_ne.mpr heq⟩)
        have ne : e ≠ d := fun h => hnot (h ▸ he)
        exact ⟨e, List.mem_cons_of_mem _ he, by simpa [ne] using hit⟩
    · rintro ⟨a,ha⟩
      have hp : (0 : ℤ) < d := by omega
      have hm := Int.emod_nonneg (a d) hp.ne'
      have hl := Int.emod_lt_of_pos (a d) hp
      refine ⟨(a d % (d : ℤ)).toNat, List.mem_range.mpr (by omega), (ih _ hn' hv').mpr ?_⟩
      refine ⟨a, fun x hx => ?_⟩
      obtain ⟨hmem,hne⟩ := List.mem_filter.mp hx
      obtain ⟨e,he,hit⟩ := ha x hmem
      rcases List.mem_cons.mp he with he | he
      · subst e
        change (x : ℤ) % d = a d % d at hit
        rw [← Int.natCast_emod] at hit
        exact False.elim (bne_iff_ne.mp hne (by omega))
      · exact ⟨e,he,hit⟩


def maxHits (xs : List ℕ) (d : ℕ) : ℕ :=
  (range d).sup fun r => (xs.filter fun x => x % d == r).length

def budget (xs : List ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => maxHits xs d + budget xs ds

theorem budget_mono {xs ys : List ℕ} (h : xs.Sublist ys) (ds : List ℕ) :
    budget xs ds ≤ budget ys ds := by
  induction ds with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    apply Nat.add_le_add _ ih
    unfold maxHits
    exact Finset.sup_le_iff.mpr fun r hr =>
      (h.filter (fun x => x%d == r)).length_le.trans
        (Finset.le_sup (f := fun s => (ys.filter fun x => x%d == s).length) hr)

theorem split_length (xs : List ℕ) (d r : ℕ) :
    (xs.filter fun x => x%d == r).length +
    (xs.filter fun x => x%d != r).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases eq : a%d = r
    · simp only [List.filter_cons, beq_iff_eq, eq, if_true, List.length_cons,
        bne_iff_ne,ne_eq,not_true_eq_false,if_false]
      omega
    · simp only [List.filter_cons, beq_iff_eq, eq, if_false, List.length_cons,
        bne_iff_ne,ne_eq,not_false_eq_true,if_true]
      omega

theorem fill_budget (ds xs : List ℕ) (h : fill ds xs = true) :
    xs.length ≤ budget xs ds := by
  induction ds generalizing xs with
  | nil => rw [fill,List.isEmpty_iff] at h; simp [h,budget]
  | cons d ds ih =>
    rw [fill, List.any_eq_true] at h
    obtain ⟨r,hr,hfill⟩ := h
    rw [budget, ← split_length xs d r]
    exact Nat.add_le_add (Finset.le_sup
      (f := fun s => (xs.filter fun x => x%d == s).length)
      (mem_range.mpr (List.mem_range.mp hr)))
      ((ih _ hfill).trans (budget_mono List.filter_sublist ds))

/-- Stop when even the sum of the best individual gains is insufficient. -/
def fastFill : List ℕ → List ℕ → Bool
  | [], xs => xs.isEmpty
  | d :: ds, xs =>
    if xs.length > budget xs (d::ds) then false else
    (List.range d).any fun r => fastFill ds (xs.filter fun x => x % d != r)

theorem fast_eq (ds xs : List ℕ) : fastFill ds xs = fill ds xs := by
  induction ds generalizing xs with
  | nil => rfl
  | cons d ds ih =>
    rw [fastFill]
    split
    case isTrue h =>
      symm
      apply Bool.eq_false_iff.mpr
      exact fun hfill => (Nat.not_le_of_lt h) (fill_budget _ _ hfill)
    case isFalse h =>
      simp only [ih,fill]

/-- Extract a canonically ordered, kernel-computable list. -/
def elems (S : Finset ℕ) := (List.range (S.sup id+1)).filter (fun d => decide (d ∈ S))

@[simp] theorem mem_elems {d : ℕ} {S : Finset ℕ} : d ∈ elems S ↔ d ∈ S := by
  simp only [elems,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le (le_sup (f := id) h),h⟩⟩

theorem elems_nodup (S : Finset ℕ) : (elems S).Nodup :=
  List.nodup_range.filter _

def coverTest (S : Finset ℕ) : Bool :=
  let ds := elems S
  fastFill ds (List.range (period ds))

theorem coverTest_spec {S : Finset ℕ} (hv : Valid S) :
    coverTest S = true ↔ Covers S := by
  let ds := elems S
  have mem : ∀ d, d ∈ ds ↔ d ∈ S := fun _ => mem_elems
  have good : ∀ d ∈ ds, 1 < d := fun d hd => hv d ((mem d).mp hd)
  change fastFill ds (List.range (period ds)) = true ↔ _
  rw [fast_eq]
  rw [fill_spec ds _ (elems_nodup S) good]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a, fun x => ?_⟩
    have hp : (0 : ℤ) < period ds := by have := period_pos ds good; omega
    have hm := Int.emod_nonneg x hp.ne'
    have hl := Int.emod_lt_of_pos x hp
    obtain ⟨d,hd,hit⟩ := ha (x % (period ds : ℤ)).toNat (List.mem_range.mpr (by omega))
    refine ⟨d,(mem d).mp hd,?_⟩
    have hdiv : (d : ℤ) ∣ ↑(period ds) := Int.natCast_dvd_natCast.mpr (dvd_period hd)
    unfold Int.ModEq at *
    rwa [Int.toNat_of_nonneg hm, Int.emod_emod_of_dvd x hdiv] at hit
  · rintro ⟨a,ha⟩
    refine ⟨a, fun x _ => ?_⟩
    obtain ⟨d,hd,hit⟩ := ha x
    exact ⟨d,(mem d).mpr hd,hit⟩

def check (S : Finset ℕ) : Bool :=
  coverTest S && (elems S).all fun d => !coverTest (S.erase d)

theorem check_spec {S : Finset ℕ} (hv : Valid S) :
    check S = true ↔ Irred S := by
  rw [check, Bool.and_eq_true, coverTest_spec hv, List.all_eq_true,
    Irred, deletion, and_iff_right hv]
  apply and_congr_right
  intro _
  have aux (d : ℕ) : Valid (S.erase d) := fun n hn => hv n (mem_of_mem_erase hn)
  simp only [mem_elems, Bool.not_eq_true', ← Bool.not_eq_true, coverTest_spec (aux _)]


/-- The binary lift adds one modulus and doubles the old largest modulus. -/
def lift2 (S : Finset ℕ) := insert 2 (S.image (fun d => 2*d))

theorem lift_valid {S : Finset ℕ} (hv : Valid S) : Valid (lift2 S) := by
  intro n hn
  rcases mem_insert.mp hn with h | h
  · omega
  · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    have := hv d hd
    omega

theorem lift_count {S : Finset ℕ} (hv : Valid S) :
    (lift2 S).card = S.card + 1 := by
  have nin : 2 ∉ S.image (fun d => 2*d) := by
    intro h
    obtain ⟨d,hd,e⟩ := mem_image.mp h
    have := hv d hd
    omega
  rw [lift2, card_insert_of_notMem nin,card_image_of_injective]
  exact fun a b hab => by omega

theorem lift_covers {S : Finset ℕ} (hv : Valid S) (hc : Covers S) :
    Covers (lift2 S) := by
  obtain ⟨a,ha⟩ := hc
  refine ⟨fun n => if n = 2 then 1 else 2 * a (n/2), fun x => ?_⟩
  by_cases h : x % 2 = 1
  · refine ⟨2,mem_insert_self _ _,?_⟩
    simpa [Int.ModEq] using h
  · obtain ⟨d,hd,hit⟩ := ha (x/2)
    have ne : 2*d ≠ 2 := by have := hv d hd; omega
    have ex : x = 2*(x/2) := by omega
    refine ⟨2*d, mem_insert_of_mem (mem_image_of_mem _ hd), ?_⟩
    simp only [if_neg ne, Nat.mul_div_cancel_left d (by decide : 0 < 2),
      Nat.cast_mul, Nat.cast_ofNat]
    exact ex.symm ▸ (show 2 * (x/2) ≡ 2 * a d [ZMOD 2 * (d : ℤ)] from
      Int.ModEq.mul_left' hit)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem seed : Irred {2,3,4,6,12} := by
  have hv : Valid {2,3,4,6,12} := by simp [Valid]
  apply (check_spec hv).mp
  decide +kernel


/-- On a fixed parity an arbitrary cover by doubled moduli projects to a cover
    by those original moduli whose assigned classes have that parity. -/
theorem lift_irred {S : Finset ℕ} (hs : Irred S) : Irred (lift2 S) := by
  refine ⟨lift_valid hs.1, lift_covers hs.1 hs.2.1, ?_⟩
  rintro T ht ⟨a,ha⟩
  have proj (r : ℤ) (hr : 2 ∉ T ∨ ¬ r ≡ a 2 [ZMOD 2]) :
      ∀ d ∈ S, 2*d ∈ T ∧ r ≡ a (2*d) [ZMOD 2] := by
    let U := S.filter fun d => 2*d ∈ T ∧ r ≡ a (2*d) [ZMOD 2]
    have hc : Covers U := by
      refine ⟨fun d => (a (2*d) - r)/2, fun x => ?_⟩
      obtain ⟨n,hn,hit⟩ := ha (r+2*x)
      have he : r + 2*x ≡ r [ZMOD 2] := by unfold Int.ModEq; omega
      rcases mem_insert.mp (ht.1 hn) with e | h
      · subst n
        norm_num only [Nat.cast_ofNat] at hit
        exact (hr.elim (fun h => h hn) (fun h => h (he.symm.trans hit))).elim
      · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
        norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hit
        have he' : r ≡ a (2*d) [ZMOD 2] :=
          he.symm.trans (Int.ModEq.of_dvd (dvd_mul_right _ _) hit)
        refine ⟨d,mem_filter.mpr ⟨hd, hn, he'⟩, ?_⟩
        have hev : a (2*d) - r = 2 * ((a (2*d) - r)/2) := by
          unfold Int.ModEq at he'; omega
        apply Int.ModEq.mul_left_cancel' (by decide : (2:ℤ) ≠ 0)
        rw [← hev]
        simpa only [add_sub_cancel_left] using hit.sub (Int.ModEq.refl r)
    have hu : S ⊆ U := by
      by_contra h
      exact hs.2.2 U (ssubset_def.mpr ⟨filter_subset _ _,h⟩) hc
    exact fun d hd => (mem_filter.mp (hu hd)).2
  have need : 2 ∈ T := by
    by_contra h
    obtain ⟨_,ha'⟩ := hs.2.1
    obtain ⟨d,hd,_⟩ := ha' 0
    have h0 := (proj 0 (Or.inl h) d hd).2
    have h1 := (proj 1 (Or.inl h) d hd).2
    unfold Int.ModEq at h0 h1
    omega
  apply ht.2
  intro n hn
  rcases mem_insert.mp hn with e | h
  · exact e.symm ▸ need
  · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    exact (proj (a 2 + 1) (Or.inr (by unfold Int.ModEq; omega)) d hd).1


/-- A witness of size k bounded by a finite number obtained by iteration. -/
def cap (k : ℕ) := 12 * 2^(k-5)

theorem witness (k : ℕ) (hk : 5 ≤ k) :
    ∃ S, Irred S ∧ S.card = k ∧ S.sup id ≤ cap k := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨_,seed, by decide +kernel,by unfold cap; decide +kernel⟩
  | succ k hk ih =>
    obtain ⟨S,hS,hcard,hmax⟩ := ih
    have eq : cap (k+1) = cap k * 2 := by
      unfold cap
      rw [show k+1-5=k-5+1 by omega,pow_succ,mul_assoc]
    have hpos : 0 < cap k := Nat.mul_pos (by decide) (pow_pos (by decide) _)
    refine ⟨lift2 S,lift_irred hS,by rw [lift_count hS.1,hcard],?_⟩
    rw [eq,Finset.sup_le_iff]
    intro n hn
    change n ≤ _
    rcases mem_insert.mp hn with h | h
    · omega
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      have le : d ≤ cap k := Finset.sup_le_iff.mp hmax d hd
      omega

/-- Exclude all multiples of q if the complementary period hits more distinct
    residues mod q than there are available multiples. -/
def outside (U : Finset ℕ) (q : ℕ) := U.filter (fun n => ¬q ∣ n)
def inside (U : Finset ℕ) (q : ℕ) := U.filter (fun n => q ∣ n)

def separate (q L n : ℕ) :=
  ∀ i ∈ range (n+1), ∀ j ∈ range (n+1), i*L % q = j*L % q → i = j

instance (q L n : ℕ) : Decidable (separate q L n) := by
  unfold separate
  infer_instance

def peel (U : Finset ℕ) (q : ℕ) : Finset ℕ :=
  if separate q (period (elems (outside U q))) (inside U q).card then outside U q else U

theorem peel_sub (U : Finset ℕ) (q : ℕ) : peel U q ⊆ U := by
  unfold peel
  split
  · exact filter_subset _ _
  · exact Subset.rfl

theorem peel_safe {S U : Finset ℕ} (hs : Irred S) (hu : S ⊆ U) (q : ℕ) :
    S ⊆ peel U q := by
  unfold peel
  split
  case isFalse => exact hu
  case isTrue hsep =>
    by_contra h
    let V := S.filter fun n => ¬q ∣ n
    have hproper : V ⊂ S := by
      refine ssubset_def.mpr ⟨filter_subset _ _,?_⟩
      intro hsub
      exact h (fun d hd => mem_filter.mpr ⟨hu hd, (mem_filter.mp (hsub hd)).2⟩)
    obtain ⟨a,ha⟩ := hs.2.1
    have miss : ∃ x : ℤ, ∀ d ∈ V, ¬ x ≡ a d [ZMOD (d : ℤ)] := by
      by_contra hn
      apply hs.2.2 V hproper
      refine ⟨a,fun x => ?_⟩
      by_contra hnone
      exact hn ⟨x,fun d hd hc => hnone ⟨d,hd,hc⟩⟩
    obtain ⟨x,hx⟩ := miss
    let L := period (elems (outside U q))
    let R := inside U q
    let z := fun i : ℕ => x + ↑(i*L)
    have hit (i : ℕ) : ∃ d ∈ R, z i ≡ a d [ZMOD (d : ℤ)] := by
      obtain ⟨d,hd,hm⟩ := ha (z i)
      by_cases hq : q ∣ d
      · exact ⟨d,mem_filter.mpr ⟨hu hd,hq⟩,hm⟩
      · have hl : d ∣ L :=
          dvd_period (mem_elems.mpr (mem_filter.mpr ⟨hu hd,hq⟩))
        have hz : x ≡ z i [ZMOD (d : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          dsimp only [z]
          rw [add_sub_cancel_left,Int.natCast_dvd_natCast]
          exact dvd_mul_of_dvd_right hl _
        exact (hx d (mem_filter.mpr ⟨hd,hq⟩) (hz.trans hm)).elim
    choose g hg gh using hit
    have maps : Set.MapsTo g (↑(range (R.card+1))) (↑R) := fun i _ => hg i
    obtain ⟨i,hi,j,hj,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (by rw [card_range]; omega : R.card < (range (R.card+1)).card) maps
    have hi' := gh i
    rw [he] at hi'
    have hd := Int.natCast_dvd_natCast.mpr (mem_filter.mp (hg j)).2
    have eq := (hi'.trans (gh j).symm).of_dvd hd
    have drop := eq.sub (Int.ModEq.refl x)
    apply hne
    apply hsep i hi j hj
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod,Int.natCast_emod]
    simpa only [z, L, Int.ModEq,add_sub_cancel_left] using drop

def prune (U : Finset ℕ) : List ℕ → Finset ℕ
  | [] => U
  | d :: ds => prune (peel U d) ds

theorem prune_safe {S : Finset ℕ} (hs : Irred S) (U : Finset ℕ) (ds : List ℕ) :
    S ⊆ U → S ⊆ prune U ds := by
  induction ds generalizing U with
  | nil => exact id
  | cons d ds ih => exact fun h => ih _ (peel_safe hs h d)

theorem prune_sub (U : Finset ℕ) (ds : List ℕ) : prune U ds ⊆ U := by
  induction ds generalizing U with
  | nil => exact Subset.rfl
  | cons d ds ih => exact Subset.trans (ih _ ) (peel_sub U d)

def pool (x : ℕ) :=
  let U := (range (x+1)).filter (fun n => 1 < n)
  prune U (elems U).reverse

theorem pool_spec {x : ℕ} {S : Finset ℕ} (hs : Irred S) :
    S ⊆ pool x ↔ S.sup id ≤ x := by
  unfold pool
  dsimp only
  constructor
  · intro h
    apply Finset.sup_le_iff.mpr
    intro d hd
    have hm := mem_filter.mp (prune_sub _ _ (h hd))
    exact Nat.le_of_lt_succ (mem_range.mp hm.1)
  · intro h
    apply prune_safe hs
    intro d hd
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Finset.sup_le_iff.mp h d hd)),hs.1 d hd⟩

theorem pool_valid (x : ℕ) : Valid (pool x) := by
  intro d hd
  unfold pool at hd
  dsimp only at hd
  exact (mem_filter.mp (prune_sub _ _ hd)).2

/-- When the candidate itself loses an element in the sieve, it cannot be
    irreducible. This precheck may use any set of trial factors. -/
def testAt (ds : List ℕ) (S : Finset ℕ) : Bool :=
  decide (S ⊆ prune S ds) && check S

theorem testAt_spec {S : Finset ℕ} (ds : List ℕ) (h : Valid S) :
    testAt ds S = true ↔ Irred S := by
  rw [testAt,Bool.and_eq_true,decide_eq_true_eq,check_spec h]
  exact ⟨And.right,fun hi => ⟨prune_safe hi _ _ Subset.rfl,hi⟩⟩

/-- Decide existence at cutoff x. The auxiliary sieve and all one-class
    deletions are evaluated from scratch, so residues can change freely. -/
def feasible (k x : ℕ) : Bool :=
  if (pool x).card < k then false else
    decide (∃ S ∈ (pool x).powersetCard k, testAt (elems (pool x)) S = true)

theorem feasible_spec {k x : ℕ} :
    feasible k x = true ↔ ∃ v ∈ Largest k, v ≤ x := by
  unfold feasible
  split
  case isTrue h =>
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨v,⟨S,hs,hk,rfl⟩,hmax⟩
    exact (not_le_of_gt h) (hk ▸ card_le_card ((pool_spec hs).mpr hmax))
  case isFalse h =>
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨S,hm,hc⟩
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hm
      have hv : Valid S := fun d hd => pool_valid x d (hsub hd)
      have hi := (testAt_spec _ hv).mp hc
      exact ⟨_,⟨S,hi,hcard,rfl⟩,(pool_spec hi).mp hsub⟩
    · rintro ⟨v,⟨S,hi,hcard,rfl⟩,hmax⟩
      exact ⟨S,mem_powersetCard.mpr ⟨(pool_spec hi).mpr hmax,hcard⟩,
        (testAt_spec _ hi.1).mpr hi⟩

/-- Scan upward starting at n, and stop no later than n+fuel. -/
def first (k n : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel+1 => if feasible k n then n else first k (n+1) fuel

def leastModulus (k : ℕ) := first k (k+1) (cap k - (k+1))

theorem first_spec (k n fuel : ℕ) (lo : ∀ v ∈ Largest k, n ≤ v)
    (hi : ∃ v ∈ Largest k, v ≤ n+fuel) :
    IsLeast (Largest k) (first k n fuel) := by
  induction fuel generalizing n with
  | zero =>
    obtain ⟨v,hv,hle⟩ := hi
    have eq : n = v := le_antisymm (lo v hv) hle
    exact ⟨by rw [first,eq]; exact hv,fun a h => lo a h⟩
  | succ m ih =>
    rw [first]
    split
    case isTrue h =>
      obtain ⟨v,hv,hle⟩ := feasible_spec.mp h
      exact ⟨by rwa [le_antisymm (lo v hv) hle],fun a ha => lo a ha⟩
    case isFalse h =>
      apply ih
      · intro v hv
        exact Nat.lt_of_not_le (fun hle => h (feasible_spec.mpr ⟨v,hv,hle⟩))
      · obtain ⟨v,hv,hle⟩ := hi
        exact ⟨v,hv,by omega⟩

theorem size_lower {k v : ℕ} (h : v ∈ Largest k) : k+1 ≤ v := by
  obtain ⟨S,hs,hk,rfl⟩ := h
  have lo : 0 ∉ S := by intro f; have := hs.1 _ f; omega
  have hi : 1 ∉ insert 0 S := by
    intro f
    rcases mem_insert.mp f with h0|h1
    · omega
    · exact lt_irrefl _ (hs.1 _ h1)
  have pos : 1 ≤ S.sup id := by
    obtain ⟨a,ha⟩ := hs.2.1
    obtain ⟨d,hd,_⟩ := ha 0
    have : d ≤ S.sup id := Finset.le_sup (f := id) hd
    have := hs.1 d hd
    omega
  have hsub : insert 1 (insert 0 S) ⊆ range (S.sup id + 1) := by
    intro d hd
    apply mem_range.mpr
    simp only [mem_insert] at hd
    rcases hd with e|e|hd
    · omega
    · omega
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hd)
  have hc := card_le_card hsub
  rw [card_range,card_insert_of_notMem hi,card_insert_of_notMem lo,hk] at hc
  omega

/-- The computed number is attained and is no larger than the largest
    member of *any* irreducible set of k moduli. -/
theorem exact_minimum (k : ℕ) (hk : 5 ≤ k) :
    IsLeast (Largest k) (leastModulus k) := by
  obtain ⟨S,hs,hc,hb⟩ := witness k hk
  apply first_spec
  · exact fun v hv => size_lower hv
  · exact ⟨S.sup id,⟨S,hs,hc,rfl⟩,by omega⟩

theorem certificate {k x : ℕ} (hx : 0 < x)
    (yes : feasible k x = true) (no : feasible k (x-1) = false) :
    IsLeast (Largest k) x := by
  have lo : ∀ v ∈ Largest k, x ≤ v := by
    intro v hv
    by_contra h
    have hy : feasible k (x-1) = true := feasible_spec.mpr ⟨v,hv,by omega⟩
    simp [hy] at no
  obtain ⟨v,hv,hle⟩ := feasible_spec.mp yes
  exact ⟨by rwa [le_antisymm (lo v hv) hle], fun _ hv => lo _ hv⟩

theorem cutoff_lb {k x : ℕ} (h : (pool x).card < k) :
    ∀ v ∈ Largest k, x < v := by
  intro v hv
  by_contra hn
  have hy : feasible k x = true := feasible_spec.mpr ⟨v,hv,by omega⟩
  simp only [feasible,if_pos h] at hy
  contradiction

theorem min_from_card {k x : ℕ} (h : (pool x).card < k) (hk : 5 ≤ k)
    (e : cap k = x+1) : leastModulus k = x+1 := by
  obtain ⟨S,hs,hc,hb⟩ := witness k hk
  have hi := exact_minimum k hk
  have hm := hi.2 (show S.sup id ∈ Largest k from ⟨S,hs,hc,rfl⟩)
  have hl := cutoff_lb h (leastModulus k) hi.1
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem m5 : leastModulus 5 = 12 := by
  apply min_from_card (x:=11)
  · decide +kernel
  · decide
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem m6 : leastModulus 6 = 24 := by
  apply min_from_card (x:=23)
  · decide +kernel
  · decide
  · decide +kernel
#print axioms exact_minimum
#print axioms m5
#print axioms m6
end E1189
