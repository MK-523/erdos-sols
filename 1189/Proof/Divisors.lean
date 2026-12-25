import Maximum
import Mathlib.Data.Nat.Prime.Infinite

/-! # Sun's infinite family of divisor examples

For each prime p > 2 let N = p·2^(p−1). All its divisors greater
than one form an irreducible covering set. The digit bound at N forces
any irreducible subcover containing N to have at least 2p−1 labels. -/
namespace E1189
open Finset

def sunDivisors (p : ℕ) := (range (p-1)).image (fun j => 2^(j+1)) ∪
  (range p).image (fun i => p*2^i)

theorem sunDivisors_spec {p : ℕ} (hp : p.Prime) (d : ℕ) :
    d ∈ sunDivisors p ↔ 1 < d ∧ d ∣ p*2^(p-1) := by
  rw [sunDivisors,mem_union,mem_image,mem_image]
  simp only [mem_range]
  constructor
  · rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
    · exact ⟨by have := Nat.lt_two_pow_self (n:=j+1); omega,
        dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hj) p⟩
    · have le : p ≤ p*2^j := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      exact ⟨hp.one_lt.trans_le le,mul_dvd_mul_left p (Nat.pow_dvd_pow _ (by omega))⟩
  · rintro ⟨h1,hd⟩
    by_cases h : p ∣ d
    · obtain ⟨n,rfl⟩ := h
      obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
      have := hp.pos
      exact Or.inr ⟨j,by omega,rfl⟩
    · have hd' := (hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd
      obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd'
      cases j with
      | zero => simp at h1
      | succ j => exact Or.inl ⟨j,by omega,rfl⟩

theorem sunDivisors_size (p : ℕ) : (sunDivisors p).card ≤ p-1+p :=
  (card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans (card_range _).le) (card_image_le.trans (card_range _).le))

theorem binary_or_zero (n : ℕ) (x : ℤ) :
    (2:ℤ)^n ∣ x ∨ ∃ j < n, x ≡ (2:ℤ)^j [ZMOD (2:ℤ)^(j+1)] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨z,rfl⟩|⟨j,hj,hx⟩
    · rcases (show z%2=0 ∨ z%2=1 by omega) with he|he
      · exact Or.inl (by rw [pow_succ]; exact mul_dvd_mul_left _ (by omega : 2 ∣ z))
      · refine Or.inr ⟨n,by omega,?_⟩
        have h : z ≡ 1 [ZMOD 2] := by simpa [Int.ModEq] using he
        rw [pow_succ]
        simpa only [mul_one] using (Int.ModEq.mul_left' (c:=(2:ℤ)^n) h)
    · exact Or.inr ⟨j,by omega,hx⟩

theorem sunDivisors_cover {p : ℕ} (hp : p.Prime) (ho : 2 < p) :
    Covers (sunDivisors p) := by
  let pureClass := fun j : ℕ => 2^(j+1)
  let mix := fun j : ℕ => p*2^j
  have inj1 : Function.Injective pureClass := fun _ _ h =>
    Nat.succ.inj ((Nat.pow_right_injective (by decide : 2 ≤ 2)) h)
  have inj2 : Function.Injective mix := fun _ _ h =>
    Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.mul_left_cancel hp.pos h)
  let pureA := Function.extend pureClass (fun j => (2:ℤ)^j) (fun _ => 0)
  let mixA := Function.extend mix (fun j => (2:ℤ)^(p-1)*j) (fun _ => 0)
  refine ⟨fun d => if p ∣ d then mixA d else pureA d,fun x => ?_⟩
  rcases binary_or_zero (p-1) x with ⟨z,rfl⟩|⟨j,hj,hx⟩
  · let i := (z % (p:ℤ)).toNat
    have pp := hp.pos
    have pos : (0:ℤ) < p := by omega
    have he : (i:ℤ) = z % (p:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')
    have hi : i < p := by have := Int.emod_lt_of_pos z pos; omega
    have hm : z ≡ (i:ℤ) [ZMOD (p:ℤ)] := by simp [Int.ModEq,he]
    refine ⟨mix i,mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩),?_⟩
    simp only [if_pos (show p ∣ mix i from dvd_mul_right _ _)]
    unfold mixA
    rw [inj2.extend_apply]
    apply Int.ModEq.of_dvd _ (Int.ModEq.mul_left' (c:=(2:ℤ)^(p-1)) hm)
    have hdiv : mix i ∣ p*2^(p-1) := mul_dvd_mul_left _ (Nat.pow_dvd_pow 2 (by omega))
    rw [mul_comm ((2:ℤ)^(p-1))]
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using Int.natCast_dvd_natCast.mpr hdiv
  · have hn : ¬p ∣ pureClass j := by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
      omega
    refine ⟨pureClass j,mem_union_left _ (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩),?_⟩
    simp only [if_neg hn]
    unfold pureA
    rw [inj1.extend_apply]
    simpa only [pureClass,Nat.cast_pow,Nat.cast_ofNat] using hx

theorem minimal_subcover {S : Finset ℕ} (hv : Valid S) (hc : Covers S) :
    ∃ T ⊆ S, Irred T := by
  classical
  let U := S.powerset.filter Covers
  have hs : S ∈ U := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hc⟩
  obtain ⟨T,ht,hmin⟩ := exists_min_image U card ⟨S,hs⟩
  obtain ⟨hts,htc⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp hts
  refine ⟨T,sub,fun d hd => hv d (sub hd),htc,?_⟩
  intro V hv hc
  exact (not_le_of_gt (card_lt_card hv))
    (hmin V (mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans hv.1 sub),hc⟩))

theorem forces_full {p : ℕ} (hp : p.Prime) (ho : 2 < p)
    {T : Finset ℕ} (hs : T ⊆ sunDivisors p) (hi : Irred T) : p*2^(p-1) ∈ T := by
  have mix : ∃ d ∈ T, p ∣ d := by
    by_contra h
    have maxT := max_member hi
    obtain ⟨gt,dv⟩ := (sunDivisors_spec hp _).mp (hs maxT)
    have nd : ¬p ∣ T.sup id := fun hd => h ⟨_,maxT,hd⟩
    have only := (hp.coprime_iff_not_dvd.mpr nd).symm.dvd_of_dvd_mul_left dv
    obtain ⟨j,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp only
    cases j with
    | zero => simp [he] at gt
    | succ j =>
      have le := power_cutoff hi le_rfl maxT Nat.prime_two j (dvd_of_eq he.symm)
      rw [he] at le
      exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2)
        (by omega : j+1<j+2))) le
  obtain ⟨m,hm,hd⟩ := mix
  have h := power_occurrences hi hm hp 0 (by simpa using hd)
  rw [show p^(0+1) = p by simp] at h
  let B := (range p).image (fun j => p*2^j)
  have hsub : inside T p ⊆ B := by
    intro d hmem
    obtain ⟨ht,hp'⟩ := mem_filter.mp hmem
    rcases mem_union.mp (hs ht) with hdiv|hdiv
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hdiv
      have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow hp')
      omega
    · exact hdiv
  have eq : inside T p = B := eq_of_subset_of_card_le hsub
    (card_image_le.trans ((card_range _).le.trans h))
  have htop : p*2^(p-1) ∈ B := mem_image.mpr ⟨p-1,mem_range.mpr (by omega),rfl⟩
  rw [←eq] at htop
  exact (mem_filter.mp htop).1

end E1189

namespace HitFrontier
open Finset
variable {k : ℕ}

theorem cost_append (xs ys : List (Digit k)) (i : Fin k) :
    cost (xs ++ ys) i = cost xs i + cost ys i := by
  induction xs with
  | nil => simp [cost]
  | cons d xs ih => simp only [List.cons_append,cost,ih,add_assoc]

theorem cost_full_block (d : Fin k → ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ)
    (i : Fin k) (hd : p^e ∣ d i) :
    cost (block d hp e) i = e*(p-1) := by
  induction e generalizing d with
  | zero => simp [cost,block]
  | succ e ih =>
    rw [pow_succ'] at hd
    have h := dvd_trans (dvd_mul_right p (p^e)) hd
    have dv : p^e ∣ quotient d p i := by
      simp only [quotient,h,if_true]
      apply Nat.dvd_of_mul_dvd_mul_left hp.pos
      rw [Nat.mul_div_cancel' h]
      exact hd
    rw [block,cost,ih _ dv,Nat.succ_mul]
    simp [h,add_comm]

theorem top_cost {T : Finset ℕ} (hi : E1189.Irred T)
    {p : ℕ} (hp : p.Prime) (ho : 2 < p)
    (hdiv : ∀ m ∈ T, m ∣ p*2^(p-1)) (ht : p*2^(p-1) ∈ T) :
    p-1+p ≤ T.card := by
  let d := (E1189.elems T).get
  let A := block d hp 1
  let B := block d Nat.prime_two (p-1)
  have cop : p.Coprime (2^(p-1)) := (hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt ho) (Nat.le_of_dvd (by decide : 0 < 2) h))).pow_right _
  have hA : Represents d p A := by simpa only [pow_one] using represents_block hp 1 d
  have hB : Represents d (2^(p-1)) B := represents_block Nat.prime_two (p-1) d
  obtain ⟨f,hf,_,he⟩ := represents_join cop hA hB
  let enc : Encoding d (A ++ B) :=
    ⟨f,hf,fun x y i => by
      rw [he,Nat.gcd_eq_left (hdiv _ (E1189.mem_elems.mp ((E1189.elems T).get_mem i)))]⟩
  have hinj : Function.Injective d := List.nodup_iff_injective_get.mp (E1189.elems_nodup T)
  have hir := encoded_irred enc hinj (by unfold d; rw [family_elems]; exact hi.1)
  have ihr : Irreducible (A ++ B) := hir.mpr (by unfold d; rw [family_elems]; exact hi)
  obtain ⟨i,hi'⟩ := List.mem_iff_get.mp (E1189.mem_elems.mpr ht)
  have heq : d i = p*2^(p-1) := hi'
  obtain ⟨⟨a,ha⟩,hpriv⟩ := (irreducible_iff_private _).mp ihr
  obtain ⟨x,_,hx⟩ := hpriv a ha i
  have h := slice_bound (A ++ B) a univ i x (fun y => by
    obtain ⟨j,_,hj⟩ := ha y
    exact ⟨j,mem_univ j,hj⟩) (fun j _ => hx j)
  have hc := congrArg card (family_elems T)
  rw [Family,card_image_of_injective _ hinj,card_fin] at hc
  have h1 : p^1 ∣ d i := by rw [heq,pow_one]; exact dvd_mul_right _ _
  have h2 : 2^(p-1) ∣ d i := by rw [heq]; exact dvd_mul_left _ _
  unfold A B at h
  rw [cost_append,cost_full_block d hp 1 i h1,
    cost_full_block d Nat.prime_two (p-1) i h2,card_fin,hc] at h
  omega

end HitFrontier

namespace E1189
open Finset

theorem sun_family {p : ℕ} (hp : p.Prime) (ho : 2 < p) :
    Irred (sunDivisors p) := by
  have hv : Valid (sunDivisors p) := fun d hd => ((sunDivisors_spec hp d).mp hd).1
  refine ⟨hv,sunDivisors_cover hp ho,?_⟩
  intro S hS hc
  obtain ⟨T,hT,hi⟩ := minimal_subcover (fun d hd => hv d (hS.1 hd)) hc
  have sub : T ⊆ sunDivisors p := Subset.trans hT hS.1
  have hlow := HitFrontier.top_cost hi hp ho
    (fun m hm => ((sunDivisors_spec hp m).mp (sub hm)).2) (forces_full hp ho sub hi)
  exact (not_le_of_gt (card_lt_card hS)) ((sunDivisors_size p).trans (hlow.trans (card_le_card hT)))

def goodDivisors : Set ℕ :=
  {n | ∃ S : Finset ℕ, Irred S ∧ ∀ d : ℕ, d ∈ S ↔ 1 < d ∧ d ∣ n}

theorem infinitely_many_divisors : goodDivisors.Infinite := by
  intro hf
  obtain ⟨n,hn⟩ := hf.bddAbove
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (n+3)
  have hm : p*2^(p-1) ∈ goodDivisors :=
    ⟨_,sun_family hprime (by omega),sunDivisors_spec hprime⟩
  have le := hn hm
  have gt : p ≤ p*2^(p-1) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  omega

#print axioms sun_family
#print axioms infinitely_many_divisors
end E1189

