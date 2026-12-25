import Frontier
import Exact
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Image

/-!
# Congruences as finite products of digits

The general hit-set algorithm of Frontier.lean is specialized here to
integer congruences. No bound on the moduli and no precomputed list of
their factorizations are needed. Prime-power digits are produced by
factorizing any positive common period. Each join uses coprimality.
-/

namespace HitFrontier
open Finset
variable {k : ℕ}

/-- Having coordinates for a period n means that rows are all attained
and that label i tests congruence modulo gcd(d i,n). -/
def Represents (d : Fin k → ℕ) (n : ℕ) (ds : List (Digit k)) : Prop :=
  ∃ f : ℤ → Row ds, Function.Surjective f ∧
    (∀ x y, x ≡ y [ZMOD (n : ℤ)] → f x = f y) ∧
    ∀ x y i, Hit ds (f x) (f y) i ↔ y ≡ x [ZMOD ((d i).gcd n : ℤ)]

/-- A coordinate row for two successive blocks. -/
def joinRows : (xs ys : List (Digit k)) → Row xs → Row ys → Row (xs ++ ys)
  | [], _, _, y => y
  | _d :: xs, ys, x, y => (x.1, joinRows xs ys x.2 y)

theorem join_surjective (xs ys : List (Digit k)) (z : Row (xs ++ ys)) :
    ∃ x y, joinRows xs ys x y = z := by
  induction xs with
  | nil => exact ⟨(), z, rfl⟩
  | cons d xs ih =>
    obtain ⟨x,y,h⟩ := ih z.2
    exact ⟨(z.1,x),y,congrArg (Prod.mk z.1) h⟩

theorem join_hit (xs ys : List (Digit k)) (x x' : Row xs) (y y' : Row ys)
    (i : Fin k) :
    Hit (xs ++ ys) (joinRows xs ys x y) (joinRows xs ys x' y') i ↔
    Hit xs x x' i ∧ Hit ys y y' i := by
  induction xs with
  | nil => simp [joinRows, Hit]
  | cons d xs ih =>
    change ((d.active i = true → x.1 = x'.1) ∧ Hit (xs ++ ys) (joinRows xs ys x.2 y) (joinRows xs ys x'.2 y') i) ↔ (((_ → _) ∧ Hit xs x.2 x'.2 i) ∧ _)
    rw [ih, and_assoc]

/-- A simple two-modulus CRT, expressed entirely on integers. -/
theorem stitch {m n : ℕ} (h : m.Coprime n) (a b : ℤ) :
    ∃ x : ℤ, x ≡ a [ZMOD (m : ℤ)] ∧ x ≡ b [ZMOD (n : ℤ)] := by
  obtain ⟨t, ht⟩ := Int.mod_coprime h
  refine ⟨a + (m : ℤ) * (t * (b-a)), ?_, ?_⟩
  · simp only [Int.ModEq, Int.add_mul_emod_self_left]
  · have h' := (ht.mul_right (b-a)).add_left a
    simpa only [mul_assoc, one_mul, add_sub_cancel] using h'

theorem represents_join {d : Fin k → ℕ} {m n : ℕ} {xs ys : List (Digit k)}
    (h : m.Coprime n) (hx : Represents d m xs) (hy : Represents d n ys) :
    Represents d (m*n) (xs ++ ys) := by
  obtain ⟨f,hf,hfm,hfi⟩ := hx
  obtain ⟨g,hg,hgn,hgi⟩ := hy
  refine ⟨fun z => joinRows xs ys (f z) (g z), ?_, ?_, ?_⟩
  · intro z
    obtain ⟨x,y,rfl⟩ := join_surjective xs ys z
    obtain ⟨a,rfl⟩ := hf x
    obtain ⟨b,rfl⟩ := hg y
    obtain ⟨u,ha,hb⟩ := stitch h a b
    exact ⟨u, congrArg₂ (joinRows xs ys) (hfm u a ha) (hgn u b hb)⟩
  · intro a b hab
    have hcast : (m : ℤ).natAbs.Coprime (n : ℤ).natAbs := by simpa
    rw [Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul hcast] at hab
    exact congrArg₂ (joinRows xs ys) (hfm a b hab.1) (hgn a b hab.2)
  · intro a b i
    have h' := Nat.Coprime.of_dvd (Nat.gcd_dvd_right (d i) m)
      (Nat.gcd_dvd_right (d i) n) h
    have hcast : ((d i).gcd m : ℤ).natAbs.Coprime ((d i).gcd n : ℤ).natAbs := by simpa
    rw [join_hit, hfi, hgi, h.gcd_mul, Nat.cast_mul,
        Int.modEq_and_modEq_iff_modEq_mul hcast]

def lowDigit {p : ℕ} (hp : 0 < p) (x : ℤ) : Fin p :=
  have h : 0 < (p : ℤ) := by exact_mod_cast hp
  ⟨(x % (p : ℤ)).toNat, (Int.toNat_lt (Int.emod_nonneg x h.ne')).mpr
    (Int.emod_lt_of_pos x h)⟩

theorem lowDigit_eq {p : ℕ} (hp : 0 < p) (x y : ℤ) :
    lowDigit hp x = lowDigit hp y ↔ x ≡ y [ZMOD (p : ℤ)] := by
  have h : 0 < (p : ℤ) := by exact_mod_cast hp
  have hx := Int.emod_nonneg x h.ne'
  have hy := Int.emod_nonneg y h.ne'
  rw [Fin.ext_iff]
  change (x % (p : ℤ)).toNat = (y % (p : ℤ)).toNat ↔ x % (p : ℤ) = y % (p : ℤ)
  omega

theorem split_mod {p : ℕ} (hp : 0 < p) (x y : ℤ) (m : ℕ) :
    x ≡ y [ZMOD ((p*m : ℕ) : ℤ)] ↔ lowDigit hp x = lowDigit hp y ∧
      x / (p : ℤ) ≡ y / (p : ℤ) [ZMOD (m : ℤ)] := by
  have h : 0 < (p : ℤ) := by exact_mod_cast hp
  rw [lowDigit_eq, Nat.cast_mul]
  constructor
  · intro hxy
    have he := Int.ModEq.of_dvd (dvd_mul_right (p : ℤ) (m : ℤ)) hxy
    refine ⟨he, Int.ModEq.mul_left_cancel' h.ne' ?_⟩
    apply Int.ModEq.add_left_cancel' (x % (p : ℤ))
    rw [Int.emod_add_mul_ediv x, show x % (p : ℤ) = y % (p : ℤ) from he,
      Int.emod_add_mul_ediv]
    exact hxy
  · rintro ⟨he,ht⟩
    have ht' := Int.ModEq.add_left (x % (p : ℤ))
      (Int.ModEq.mul_left' (c := (p : ℤ)) ht)
    rw [Int.emod_add_mul_ediv x, show x % (p : ℤ) = y % (p : ℤ) from he,
      Int.emod_add_mul_ediv] at ht'
    exact ht'

def quotient (d : Fin k → ℕ) (p : ℕ) : Fin k → ℕ :=
  fun i => if p ∣ d i then d i / p else 1

def block (d : Fin k → ℕ) {p : ℕ} (hp : p.Prime) : ℕ → List (Digit k)
  | 0 => []
  | e+1 => ⟨p,hp.pos,fun i => decide (p ∣ d i)⟩ :: block (quotient d p) hp e

theorem represents_block {p : ℕ} (hp : p.Prime) (e : ℕ) (d : Fin k → ℕ) :
    Represents d (p^e) (block d hp e) := by
  induction e generalizing d with
  | zero =>
    rw [block, pow_zero]
    refine ⟨fun _ => (), fun z => ⟨0, rfl⟩, fun _ _ _ => rfl, ?_⟩
    intro x y i
    simp [Hit,Int.ModEq]
  | succ e ih =>
    rw [block, pow_succ']
    obtain ⟨f,hf,hfm,hfi⟩ := ih (quotient d p)
    refine ⟨fun x => (lowDigit hp.pos x, f (x / (p : ℤ))), ?_, ?_, ?_⟩
    · rintro ⟨j,y⟩
      obtain ⟨x,rfl⟩ := hf y
      have hj : (j.val : ℤ) < (p : ℤ) := by exact_mod_cast j.isLt
      have hz : (0 : ℤ) ≤ j.val := by simp
      have hpos : 0 < (p : ℤ) := by exact_mod_cast hp.pos
      refine ⟨(j.val : ℤ) + (p : ℤ) * x, ?_⟩
      have hlow : lowDigit hp.pos ((j.val : ℤ) + (p : ℤ) * x) = j := by
        apply Fin.ext
        simp [lowDigit, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hz hj]
      exact congrArg₂ Prod.mk hlow (congrArg f (by
        rw [Int.add_mul_ediv_left _ _ hpos.ne', Int.ediv_eq_zero_of_lt hz hj, zero_add]))
    · intro x y hxy
      obtain ⟨hl,ht⟩ := (split_mod hp.pos x y (p^e)).mp hxy
      exact congrArg₂ Prod.mk hl (hfm _ _ ht)
    · intro x y i
      simp only [Hit, decide_eq_true_eq, hfi]
      by_cases hdiv : p ∣ d i
      · have hg : (d i).gcd (p * p ^ e) = p * Nat.gcd (d i / p) (p ^ e) := by
          rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hdiv]
        rw [hg, split_mod hp.pos]
        simp only [hdiv, true_implies, quotient, if_pos, eq_comm]
      · have hg := (hp.coprime_iff_not_dvd.mpr hdiv).pow_left (e+1)
        rw [pow_succ'] at hg
        rw [hg.symm.gcd_eq_one]
        simp [hdiv, quotient, Int.ModEq]
end HitFrontier

namespace HitFrontier
open Finset
variable {k : ℕ}

/-- Factor a period into coprime blocks. The proof in the subtype is
erased in the executable. -/
def compile (d : Fin k → ℕ) :
    (n : ℕ) → {ds : List (Digit k) // n ≠ 0 → Represents d n ds} :=
  Nat.recOnPrimeCoprime (motive := fun n =>
    {ds : List (Digit k) // n ≠ 0 → Represents d n ds})
    ⟨[], fun h => (h rfl).elim⟩
    (fun _ e hp => ⟨block d hp e, fun _ => represents_block hp e d⟩)
    (fun _ _ hm hn hc xs ys => ⟨xs.val ++ ys.val, fun _ =>
        represents_join hc (xs.property (by omega)) (ys.property (by omega))⟩)

abbrev Family (d : Fin k → ℕ) : Finset ℕ := univ.image d

/-- The bridge also applies to any other coordinate representation of
the same congruences, for example one with the blocks reordered. -/
structure Encoding (d : Fin k → ℕ) (ds : List (Digit k)) where
  project : ℤ → Row ds
  onto : Function.Surjective project
  hit : ∀ x y i, Hit ds (project x) (project y) i ↔ y ≡ x [ZMOD (d i : ℤ)]

theorem compile_spec {d : Fin k → ℕ} {n : ℕ} (hn : n ≠ 0)
    (hdiv : ∀ i, d i ∣ n) : Nonempty (Encoding d (compile d n).val) := by
  obtain ⟨f,hf,_,hhit⟩ := (compile d n).property hn
  refine ⟨⟨f,hf,fun x y i => ?_⟩⟩
  rw [hhit, Nat.gcd_eq_left (hdiv i)]

variable {d : Fin k → ℕ} {ds : List (Digit k)}

/-- Transfer an arbitrary choice of residues on a subfamily to box labels. -/
theorem to_boxes (e : Encoding d ds) {T : Finset ℕ} (ht : T ⊆ Family d)
    (hc : E1189.Covers T) :
    ∃ a : Assignment ds, Covers ds a (fun i => d i ∈ T) := by
  obtain ⟨a, ha⟩ := hc
  refine ⟨fun i => e.project (a (d i)), ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := e.onto x
  obtain ⟨m, hm, hy⟩ := ha y
  obtain ⟨i, _, rfl⟩ := mem_image.mp (ht hm)
  exact ⟨i, hm, (e.hit _ _ i).mpr hy⟩

/-- A box assignment can be lifted independently for the distinct moduli. -/
theorem from_boxes (e : Encoding d ds) (hinj : Function.Injective d)
    {T : Finset ℕ} {S : Mask k} (hsub : ∀ i, S i → d i ∈ T)
    {a : Assignment ds} (hc : Covers ds a S) : E1189.Covers T := by
  choose lift hlift using fun i => e.onto (a i)
  refine ⟨Function.extend d lift (fun _ => 0), ?_⟩
  intro x
  obtain ⟨i, hi, hhit⟩ := hc (e.project x)
  refine ⟨d i,hsub i hi,?_⟩
  rw [hinj.extend_apply, ← e.hit, hlift]
  exact hhit

theorem encoded_cover (e : Encoding d ds) (hinj : Function.Injective d) :
    Coverable ds ↔ E1189.Covers (Family d) := by
  constructor
  · rintro ⟨a, ha⟩
    exact from_boxes e hinj (fun i _ => mem_image_of_mem d (mem_univ i)) ha
  · intro hc
    obtain ⟨a, ha⟩ := to_boxes e (T:=Family d) (by exact fun _ h => h) hc
    refine ⟨a, fun x => ?_⟩
    obtain ⟨i, _, h⟩ := ha x
    exact ⟨i, trivial, h⟩

theorem encoded_irred (e : Encoding d ds) (hinj : Function.Injective d)
    (hv : E1189.Valid (Family d)) : Irreducible ds ↔ E1189.Irred (Family d) := by
  constructor
  · rintro ⟨hc, hm⟩
    refine ⟨hv, (encoded_cover e hinj).mp hc, ?_⟩
    intro T ht hcov
    obtain ⟨a, ha⟩ := to_boxes e ht.1 hcov
    apply ht.2
    intro m h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact hm _ a ha i
  · rintro ⟨_, hc, hm⟩
    refine ⟨(encoded_cover e hinj).mpr hc, ?_⟩
    intro S a ha i
    by_contra hi
    have hmem : d i ∈ Family d := mem_image_of_mem d (mem_univ i)
    apply hm _ (erase_ssubset hmem)
    apply from_boxes e hinj _ ha
    intro j hj
    refine mem_erase.mpr ⟨?_, mem_image_of_mem d (mem_univ j)⟩
    exact fun h => hi ((hinj h) ▸ hj)

/-- A period can be any positive common multiple, including the least one. -/
theorem check_compile {n : ℕ} (hn : n ≠ 0) (hdiv : ∀ i, d i ∣ n)
    (hinj : Function.Injective d) (hv : E1189.Valid (Family d)) :
    check (compile d n).val = true ↔ E1189.Irred (Family d) := by
  obtain ⟨e⟩ := compile_spec hn hdiv
  exact (check_iff _).trans (encoded_irred e hinj hv)

theorem cover_compile {n : ℕ} (hn : n ≠ 0) (hdiv : ∀ i, d i ∣ n)
    (hinj : Function.Injective d) :
    canCover (compile d n).val = true ↔ E1189.Covers (Family d) := by
  obtain ⟨e⟩ := compile_spec hn hdiv
  exact (canCover_iff _).trans (encoded_cover e hinj)

end HitFrontier
#print axioms HitFrontier.check_compile
#print axioms HitFrontier.cover_compile

namespace HitFrontier
open Finset

theorem family_elems (S : Finset ℕ) :
    Family (E1189.elems S).get = S := by
  ext m
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact E1189.mem_elems.mp ((E1189.elems S).get_mem i)
  · intro h
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (E1189.mem_elems.mpr h)
    exact mem_image.mpr ⟨i,mem_univ i,hi⟩

/-- Compute irreducibility by a single hit-set frontier on prime digits. -/
def test (S : Finset ℕ) : Bool :=
  let ms := E1189.elems S
  check (compile ms.get (E1189.period ms)).val

theorem test_spec {S : Finset ℕ} (hv : E1189.Valid S) :
    test S = true ↔ E1189.Irred S := by
  have hp := E1189.period_pos (E1189.elems S)
    (fun d hd => hv d (E1189.mem_elems.mp hd))
  have hd : ∀ i, (E1189.elems S).get i ∣ E1189.period (E1189.elems S) :=
    fun i => E1189.dvd_period ((E1189.elems S).get_mem i)
  have hi := List.nodup_iff_injective_get.mp (E1189.elems_nodup S)
  have h := check_compile hp.ne' hd hi (by rw [family_elems]; exact hv)
  rw [family_elems] at h
  exact h

/-- Reuse the arithmetically filtered pool and cutoff from Exact.lean.
No list of rows in a whole period is constructed by this algorithm. -/
def testAt (trial : List ℕ) (S : Finset ℕ) : Bool :=
  decide (S ⊆ E1189.prune S trial) && test S

theorem testAt_spec {S : Finset ℕ} (trial : List ℕ) (h : E1189.Valid S) :
    testAt trial S = true ↔ E1189.Irred S := by
  rw [testAt, Bool.and_eq_true, decide_eq_true_eq, test_spec h]
  exact ⟨And.right, fun hi => ⟨E1189.prune_safe hi _ _ Subset.rfl, hi⟩⟩

def feasible (k x : ℕ) : Bool :=
  if (E1189.pool x).card < k then false else
    decide (∃ S ∈ (E1189.pool x).powersetCard k, testAt (E1189.elems (E1189.pool x)) S = true)

theorem feasible_eq (k x : ℕ) : feasible k x = E1189.feasible k x := by
  rw [Bool.eq_iff_iff, E1189.feasible_spec, feasible]
  split
  · rename_i h
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨v,⟨S,hs,hk,rfl⟩,hmax⟩
    exact (not_le_of_gt h) (hk ▸ card_le_card ((E1189.pool_spec hs).mpr hmax))
  · rw [decide_eq_true_eq]
    constructor
    · rintro ⟨S,hS,h⟩
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hS
      have hv : E1189.Valid S := fun d hd => E1189.pool_valid x d (hsub hd)
      have hi := (testAt_spec _ hv).mp h
      exact ⟨_,⟨S,hi,hcard,rfl⟩,(E1189.pool_spec hi).mp hsub⟩
    · rintro ⟨v,⟨S,hi,hcard,rfl⟩,hmax⟩
      exact ⟨S,mem_powersetCard.mpr ⟨(E1189.pool_spec hi).mpr hmax,hcard⟩,
        (testAt_spec _ hi.1).mpr hi⟩

def first (k n : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel+1 => if feasible k n then n else first k (n+1) fuel

theorem first_eq (k n fuel : ℕ) : first k n fuel = E1189.first k n fuel := by
  induction fuel generalizing n with
  | zero => rfl
  | succ f ih => rw [first, E1189.first, feasible_eq, ih]

def leastModulus (k : ℕ) : ℕ := first k (k+1) (E1189.cap k - (k+1))

theorem leastModulus_eq (k : ℕ) :
    leastModulus k = E1189.leastModulus k := first_eq _ _ _

/-- The value produced using only the hit-set test is attained and
minimal among all irreducible sets of the specified size. -/
theorem exact_minimum (k : ℕ) (hk : 5 ≤ k) :
    IsLeast (E1189.Largest k) (leastModulus k) := by
  rw [leastModulus_eq]
  exact E1189.exact_minimum k hk

end HitFrontier

#print axioms HitFrontier.test_spec
#print axioms HitFrontier.exact_minimum
