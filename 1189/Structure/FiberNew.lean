import Bridge
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.PrimeFin

/-!
# Reversible contraction of one saturated coordinate

The indices and moduli are kept separate, since a contracted modulus may
coincide with another. The equivalence below holds simultaneously for every
subfamily, with residues independently chosen in every coverability test.
-/

namespace E1189.Peel
open Finset
set_option maxHeartbeats 1400000

def Can (d : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∃ a : ℕ → ℤ, ∀ x : ℤ, ∃ i ∈ S, x ≡ a i [ZMOD (d i : ℤ)]

def Minimal (d : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  Can d S ∧ ∀ T : Finset ℕ, T ⊂ S → ¬ Can d T

theorem ordinary {S : Finset ℕ} (v : Valid S) : Minimal id S ↔ Irred S :=
  ⟨fun h => ⟨v,h.1,h.2⟩,fun h => ⟨h.2.1,h.2.2⟩⟩

variable {d : ℕ → ℕ} {O A T : Finset ℕ} {p L t : ℕ}

/-- Base labels O are invariant under translation by L. Each label in A
hits at most one point in any p-orbit. The quotient modulus is invariant.
These are finite arithmetic conditions. Primality is unnecessary. -/
structure Frame (d : ℕ → ℕ) (O A : Finset ℕ) (p L t : ℕ) : Prop where
  root : t ∈ A
  disj : Disjoint O A
  size : A.card = p
  base : ∀ i ∈ O, d i ∣ L
  radix : ∀ i ∈ A, p ∣ d i
  short : ∀ i ∈ A, d i / p ∣ L
  sep : ∀ i ∈ A, ∀ j k : Fin p,
    (L * j.val) % d i = (L * k.val) % d i → j = k

def reduced (d : ℕ → ℕ) (A : Finset ℕ) (p t : ℕ) (i : ℕ) : ℕ :=
  if i = t then A.lcm (fun j => d j / p) else d i

def contract (O A : Finset ℕ) (t : ℕ) (T : Finset ℕ) : Finset ℕ :=
  (T ∩ O) ∪ (if A ⊆ T then {t} else ∅)

theorem mem_contract {i : ℕ} :
    i ∈ contract O A t T ↔ i ∈ T ∧ i ∈ O ∨ A ⊆ T ∧ i = t := by
  by_cases h : A ⊆ T <;> simp [contract,h,or_comm]

variable (f : Frame d O A p L t)
include f

theorem Frame.pos : 0 < p := f.size ▸ card_pos.mpr ⟨t,f.root⟩

theorem Frame.base_ne {i : ℕ} (hi : i ∈ O) : i ≠ t := by
  rintro rfl
  exact disjoint_left.mp f.disj hi f.root

/-- Every orbit escaping the outside classes uses every index in A.
Even the residue modulo each quotient is forced on an escaping orbit. -/
theorem Frame.full_orbit (hs : T ⊆ O ∪ A) {a : ℕ → ℤ}
    (ha : ∀ x : ℤ, ∃ i ∈ T, x ≡ a i [ZMOD (d i : ℤ)])
    {x : ℤ} (h : ¬ ∃ i ∈ T ∩ O, x ≡ a i [ZMOD (d i : ℤ)]) :
    ∀ i ∈ A, i ∈ T ∧ x ≡ a i [ZMOD ((d i / p : ℕ) : ℤ)] := by
  have shift (j : Fin p) {m : ℕ} (hm : m ∣ L) :
      x + (L:ℤ) * j.val ≡ x [ZMOD (m:ℤ)] := by
    apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hm)
    simp only [Int.ModEq, Int.add_mul_emod_self_left]
  have find (j : Fin p) : ∃ i : A, i.val ∈ T ∧
      x + (L:ℤ) * j.val ≡ a i.val [ZMOD (d i.val : ℤ)] := by
    obtain ⟨i,hi,hit⟩ := ha (x + (L:ℤ)*j.val)
    rcases mem_union.mp (hs hi) with ho|ha'
    · exact (h ⟨i,mem_inter.mpr ⟨hi,ho⟩,(shift j (f.base i ho)).symm.trans hit⟩).elim
    · exact ⟨⟨i,ha'⟩,hi,hit⟩
  choose g hg using find
  have inj : Function.Injective g := by
    intro j k e
    have hk := (hg k).2
    rw [← e] at hk
    have e' := (Int.ModEq.refl x).add_left_cancel ((hg j).2.trans hk.symm)
    apply f.sep _ (g j).property
    apply (Nat.cast_inj (R:=ℤ)).mp
    simp only [Int.natCast_emod, Nat.cast_mul]
    exact e'
  have surj : Function.Surjective g :=
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,by simp [f.size]⟩).2
  intro i hi
  obtain ⟨j,hj⟩ := surj ⟨i,hi⟩
  have pair := hg j
  rw [hj] at pair
  refine ⟨pair.1,(shift j (f.short i hi)).symm.trans ?_⟩
  exact pair.2.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd (f.radix i hi)))

theorem Frame.forward (hs : T ⊆ O ∪ A) (h : Can d T) :
    Can (reduced d A p t) (contract O A t T) := by
  obtain ⟨a,ha⟩ := h
  let escaped (x : ℤ) := ¬ ∃ i ∈ T ∩ O, x ≡ a i [ZMOD (d i : ℤ)]
  have pick : ∃ y : ℤ, ∀ x : ℤ, escaped x → escaped y := by
    by_cases e : ∃ y, escaped y
    · obtain ⟨y,hy⟩ := e
      exact ⟨y,fun _ _ => hy⟩
    · exact ⟨0,fun x hx => (e ⟨x,hx⟩).elim⟩
  obtain ⟨y,hy⟩ := pick
  refine ⟨fun i => if i = t then y else a i, fun x => ?_⟩
  by_cases he : ∃ i ∈ T ∩ O, x ≡ a i [ZMOD (d i : ℤ)]
  · obtain ⟨i,hi,hit⟩ := he
    refine ⟨i,mem_union_left _ hi,?_⟩
    simpa only [reduced,if_neg (f.base_ne (mem_inter.mp hi).2)] using hit
  · have X := f.full_orbit hs ha he
    have Y := f.full_orbit hs ha (hy x he)
    refine ⟨t,mem_contract.mpr (Or.inr ⟨fun i hi => (X i hi).1,rfl⟩),?_⟩
    simp only [reduced,if_true,Int.modEq_iff_dvd,Int.natCast_dvd,Finset.lcm_dvd_iff]
    intro i hi
    exact Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp ((X i hi).2.trans (Y i hi).2.symm))

theorem Frame.reverse (h : Can (reduced d A p t) (contract O A t T)) :
    Can d T := by
  obtain ⟨a,ha⟩ := h
  let e := A.equivFinOfCardEq f.size
  let R := A.lcm (fun j => d j / p)
  let b (i : ℕ) := if hi : i ∈ A then a t + (R:ℤ) * (e ⟨i,hi⟩).val else a i
  refine ⟨b,fun x => ?_⟩
  obtain ⟨i,hi,hit⟩ := ha x
  rcases mem_contract.mp hi with ⟨hT,hO⟩|⟨hA,rfl⟩
  · have hn := disjoint_left.mp f.disj hO
    refine ⟨i,hT,?_⟩
    simpa only [reduced,if_neg (f.base_ne hO),b,dif_neg hn] using hit
  · simp only [reduced,if_true] at hit
    obtain ⟨n,hn⟩ := Int.modEq_iff_dvd.mp hit.symm
    have hn' : x = a i + (R:ℤ) * n := by unfold R; omega
    have pp : 0 < (p:ℤ) := by exact_mod_cast f.pos
    have lo := Int.emod_nonneg n pp.ne'
    have up := Int.emod_lt_of_pos n pp
    let j : Fin p := ⟨(n % (p:ℤ)).toNat, by omega⟩
    obtain ⟨u,hu⟩ := e.surjective j
    refine ⟨u.val,hA u.property,?_⟩
    have step : (d u.val:ℤ) ∣ (R:ℤ)*p := by
      rw [← Nat.cast_mul, Int.natCast_dvd_natCast, mul_comm]
      have dv : d u.val / p ∣ R := dvd_lcm (f:=fun j => d j / p) u.property
      simpa only [Nat.mul_div_cancel' (f.radix _ u.property)] using Nat.mul_dvd_mul_left p dv
    have jj : n ≡ (j.val:ℤ) [ZMOD (p:ℤ)] := by
      simp only [j,Int.toNat_of_nonneg lo]
      exact (Int.mod_modEq n p).symm
    simp only [b,dif_pos u.property,hu]
    rw [hn']
    exact ((Int.ModEq.mul_left' (c:=(R:ℤ)) jj).of_dvd step).add_left _

theorem Frame.test (hs : T ⊆ O ∪ A) :
    Can d T ↔ Can (reduced d A p t) (contract O A t T) :=
  ⟨f.forward hs,f.reverse⟩

omit f in
theorem whole : contract O A t (O ∪ A) = insert t O := by
  ext i
  simp only [mem_contract,mem_insert,mem_union]
  have h : A ⊆ O ∪ A := subset_union_right
  tauto

theorem Frame.cover :
    Can d (O ∪ A) ↔ Can (reduced d A p t) (insert t O) := by
  rw [f.test Subset.rfl,whole]

/-- If the selected label subsets are compared by inclusion, contraction
reflects equality to the top element. -/
theorem Frame.strict (hs : T ⊂ O ∪ A) : contract O A t T ⊂ insert t O := by
  constructor
  · intro i hi
    rcases mem_contract.mp hi with ⟨_,o⟩|⟨_,rfl⟩
    · exact mem_insert_of_mem o
    · exact mem_insert_self _ _
  · intro bad
    have haveA : A ⊆ T := by
      rcases mem_contract.mp (bad (mem_insert_self t O)) with ⟨_,h⟩|⟨h,_⟩
      · exact (f.base_ne h rfl).elim
      · exact h
    apply hs.2
    intro i hi
    rcases mem_union.mp hi with o|a
    · rcases mem_contract.mp (bad (mem_insert_of_mem o)) with ⟨h,_⟩|⟨_,h⟩
      · exact h
      · exact (f.base_ne o h).elim
    · exact haveA a

/-- Every contracted subfamily comes from an original subfamily. -/
theorem Frame.preimage (hs : T ⊆ insert t O) :
    ∃ U ⊆ O ∪ A, contract O A t U = T := by
  let U := (T ∩ O) ∪ if t ∈ T then A else ∅
  have mem {i : ℕ} : i ∈ U ↔ (i ∈ T ∧ i ∈ O) ∨ t ∈ T ∧ i ∈ A := by
    by_cases h : t ∈ T <;> simp [U,h,or_comm]
  have full : A ⊆ U ↔ t ∈ T := by
    constructor
    · intro h
      rcases mem.mp (h f.root) with ⟨h,_⟩|⟨h,_⟩ <;> exact h
    · exact fun h _ hi => mem.mpr (Or.inr ⟨h,hi⟩)
  refine ⟨U,?_,?_⟩
  · intro i hi
    rw [mem] at hi
    rw [mem_union]
    tauto
  · ext i
    rw [mem_contract,full,mem]
    constructor
    · rintro (⟨⟨h,_⟩|⟨_,a⟩,o⟩|⟨h,rfl⟩)
      · exact h
      · exact (disjoint_left.mp f.disj o a).elim
      · exact h
    · intro h
      rcases mem_insert.mp (hs h) with e|o
      · exact Or.inr ⟨e ▸ h,e⟩
      · exact Or.inl ⟨Or.inl ⟨h,o⟩,o⟩

theorem Frame.reversible :
    Minimal d (O ∪ A) ↔ Minimal (reduced d A p t) (insert t O) := by
  constructor
  · rintro ⟨hc,m⟩
    refine ⟨f.cover.mp hc,fun T ht hcan => ?_⟩
    obtain ⟨U,hu,e⟩ := f.preimage ht.1
    have strict : U ⊂ O ∪ A := by
      refine ⟨hu,fun h => ?_⟩
      rw [Subset.antisymm hu h,whole] at e
      exact ht.2 e.subset
    rw [← e] at hcan
    exact m _ strict (f.reverse hcan)
  · rintro ⟨hc,m⟩
    exact ⟨f.cover.mpr hc, fun T ht hcan => m _ (f.strict ht) (f.forward ht.1 hcan)⟩

theorem original (eqd : d = id) (v : Valid (O ∪ A)) :
    Irred (O ∪ A) ↔ Minimal (reduced d A p t) (insert t O) := by
  subst d
  exact (ordinary v).symm.trans f.reversible

#print axioms Frame.reversible
#print axioms original

omit f

/-! ## Recognizing contractions with a single lcm -/

theorem top_digit {m : ℕ} (pp : p.Prime) (dv : m ∣ p * L) (notBase : ¬m ∣ L) :
    p ∣ m ∧ m / p ∣ L ∧
    ∀ j k : Fin p, (L*j.val) % m = (L*k.val) % m → j = k := by
  have hp : p ∣ m := by
    by_contra h
    exact notBase ((pp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left dv)
  obtain ⟨r,hr⟩ := hp
  have rd : r ∣ L := Nat.dvd_of_mul_dvd_mul_left pp.pos (hr ▸ dv)
  have rp : 0 < r := by
    by_contra! h
    have hz : r = 0 := by omega
    have := (show 0 ∣ L from hz ▸ rd)
    exact notBase (by simpa [hr,hz])
  refine ⟨⟨r,hr⟩,by simpa [hr, Nat.mul_div_cancel_left _ pp.pos],?_⟩
  obtain ⟨u,hu⟩ := rd
  have co : p.Coprime u := by
    apply pp.coprime_iff_not_dvd.mpr
    intro h
    apply notBase
    rw [hr,hu,mul_comm p r]
    exact Nat.mul_dvd_mul_left _ h
  intro j k same
  change L*j.val ≡ L*k.val [MOD m] at same
  rw [hu,mul_assoc,mul_assoc,hr,mul_comm p r] at same
  exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime co
    (Nat.ModEq.mul_left_cancel' rp.ne' same)).eq_of_lt_of_lt j.isLt k.isLt)

structure System where
  live : Finset ℕ
  moduli : ℕ → ℕ

namespace System
variable (s : System)

def period := s.live.lcm s.moduli

def outside (p : ℕ) := s.live.filter fun i => s.moduli i ∣ s.period / p

def active (p : ℕ) := s.live.filter fun i => ¬ s.moduli i ∣ s.period / p

def ready := s.period.primeFactors.filter fun p => (s.active p).card = p

def fuse (p : ℕ) : System :=
  let t := (s.active p).sup id
  ⟨insert t (s.outside p), reduced s.moduli (s.active p) p t⟩

def minimal := Minimal s.moduli s.live

theorem parts (p : ℕ) : s.live = s.outside p ∪ s.active p := by
  ext i
  simp only [outside,active,mem_union,mem_filter]
  tauto

theorem apart (p : ℕ) : Disjoint (s.outside p) (s.active p) := by
  exact disjoint_left.mpr fun _ h g => (mem_filter.mp g).2 (mem_filter.mp h).2

theorem face (hp : p ∈ s.period.primeFactors) {i : ℕ} (hi : i ∈ s.active p) :
    p ∣ s.moduli i ∧ s.moduli i / p ∣ s.period / p ∧
    ∀ j k : Fin p,
      ((s.period/p)*j.val) % s.moduli i = ((s.period/p)*k.val) % s.moduli i → j = k := by
  obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp hp
  exact top_digit pp (by rw [Nat.mul_div_cancel' dv]; exact dvd_lcm (mem_filter.mp hi).1)
    (mem_filter.mp hi).2

theorem frame (hp : p ∈ s.ready) :
    Frame s.moduli (s.outside p) (s.active p) p (s.period/p) ((s.active p).sup id) := by
  obtain ⟨pp,hc⟩ := mem_filter.mp hp
  have ne : (s.active p).Nonempty := card_pos.mp (hc.symm ▸ (Nat.prime_of_mem_primeFactors pp).pos)
  obtain ⟨i,hi,e⟩ := exists_mem_eq_sup _ ne id
  exact ⟨e.symm ▸ hi,s.apart _,hc,fun _ h => (mem_filter.mp h).2,
    fun _ h => (s.face pp h).1,fun _ h => (s.face pp h).2.1,fun _ h => (s.face pp h).2.2⟩

theorem fuse_iff (hp : p ∈ s.ready) : s.minimal ↔ (s.fuse p).minimal := by
  have h := (s.frame hp).reversible
  rw [← s.parts] at h
  exact h

theorem shorter (hp : p ∈ s.ready) : (s.fuse p).live.card < s.live.card := by
  have h1 : s.live.card = (s.outside p).card + (s.active p).card := by
    calc
      _ = (s.outside p ∪ s.active p).card := congrArg Finset.card (s.parts p)
      _ = _ := card_union_of_disjoint (s.apart _)
  have h2 : (s.fuse p).live.card ≤ (s.outside p).card + 1 := card_insert_le _ _
  obtain ⟨pp,hc⟩ := mem_filter.mp hp
  have := (Nat.prime_of_mem_primeFactors pp).two_le
  omega

/-- The lcm also shrinks by exactly this radix. -/
theorem period_fuse (hp : p ∈ s.ready) : (s.fuse p).period = s.period / p := by
  let F := s.frame hp
  let a := s.active p
  let t := a.sup id
  let Q := a.lcm fun i => s.moduli i / p
  have equal₁ : (s.fuse p).moduli t = Q := by
    simp [fuse,reduced,t,Q,a]
  have equal₂ (i : ℕ) (hi : i ∈ s.outside p) : (s.fuse p).moduli i = s.moduli i := by
    simp only [fuse,reduced,if_neg (F.base_ne hi)]
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    rcases mem_insert.mp hi with rfl | h
    · rw [equal₁]
      exact Finset.lcm_dvd F.short
    · rw [equal₂ _ h]
      exact F.base _ h
  · have dv : s.period ∣ p * (s.fuse p).period := by
      apply Finset.lcm_dvd
      intro i hi
      rw [s.parts p] at hi
      rcases mem_union.mp hi with h | h
      · have hi' : i ∈ (s.fuse p).live := mem_insert_of_mem h
        rw [← equal₂ _ h]
        exact dvd_mul_of_dvd_right (dvd_lcm hi') _
      · have ht : t ∈ (s.fuse p).live := mem_insert_self _ _
        have hQ : Q ∣ (s.fuse p).period := equal₁ ▸ dvd_lcm (f:=(s.fuse p).moduli) ht
        have qi : s.moduli i / p ∣ Q := dvd_lcm (f:=fun j => s.moduli j/p) h
        simpa only [Nat.mul_div_cancel' (F.radix _ h)] using Nat.mul_dvd_mul_left p (qi.trans hQ)
    have pp := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
    apply Nat.dvd_of_mul_dvd_mul_left pp
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1)]
    exact dv
end System

namespace System
variable (s : System)

/-- Every prime factor of the period must meet at least one label in its
last layer. -/
theorem has_active (hp : p ∈ s.period.primeFactors) : (s.active p).Nonempty := by
  obtain ⟨pp,dv,hN⟩ := Nat.mem_primeFactors.mp hp
  by_contra h
  have sub : s.period ∣ s.period / p := by
    apply Finset.lcm_dvd
    intro i hi
    by_contra h'
    exact h ⟨i,mem_filter.mpr ⟨hi,h'⟩⟩
  have lt := Nat.div_lt_self (Nat.pos_of_ne_zero hN) pp.one_lt
  have pos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) dv) pp.pos
  exact lt.not_ge (Nat.le_of_dvd pos sub)

/-- The top layer of any prime in a minimal system has at least p active
labels, including repetitions of the same modulus. -/
theorem lower (hm : s.minimal) (hp : p ∈ s.period.primeFactors) :
    p ≤ (s.active p).card := by
  obtain ⟨a,ha⟩ := hm.1
  obtain ⟨i,hi⟩ := s.has_active hp
  have miss : ∃ x : ℤ, ¬ ∃ j ∈ s.outside p, x ≡ a j [ZMOD (s.moduli j:ℤ)] := by
    by_contra! hn
    have sub : s.outside p ⊂ s.live := by
      refine ⟨filter_subset _ _,fun h => ?_⟩
      exact disjoint_left.mp (s.apart p) (h (mem_filter.mp hi).1) hi
    exact hm.2 _ sub ⟨a,hn⟩
  obtain ⟨x,hx⟩ := miss
  let L := s.period / p
  have find (j : Fin p) :
      ∃ u : s.active p, x + (L:ℤ)*j.val ≡ a u.val [ZMOD (s.moduli u.val:ℤ)] := by
    obtain ⟨u,hu,hit⟩ := ha (x+(L:ℤ)*j.val)
    by_cases h : s.moduli u ∣ L
    · have add : x + (L:ℤ)*j.val ≡ x [ZMOD (s.moduli u:ℤ)] := by
        apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr h)
        simp only [Int.ModEq,Int.add_mul_emod_self_left]
      exact (hx ⟨u,mem_filter.mpr ⟨hu,h⟩,add.symm.trans hit⟩).elim
    · exact ⟨⟨u,mem_filter.mpr ⟨hu,h⟩⟩,hit⟩
  choose g hg using find
  have inj : Function.Injective g := by
    intro j k eq
    have hk := hg k
    rw [← eq] at hk
    have e := (Int.ModEq.refl x).add_left_cancel ((hg j).trans hk.symm)
    apply (s.face hp (g j).property).2.2
    apply (Nat.cast_inj (R:=ℤ)).mp
    simp only [Int.natCast_emod, Nat.cast_mul]
    exact e
  simpa using Fintype.card_le_of_injective g inj

/-- Select the largest available tight prime and contract it. Any available
tight prime would give the same answer to the minimality question. -/
def reduce : ℕ → System → System
  | 0, u => u
  | n+1, u =>
      if h : u.ready.Nonempty then reduce n (u.fuse (u.ready.max' h)) else u

def core := reduce s.live.card s

theorem invariant (n : ℕ) : s.minimal ↔ (reduce n s).minimal := by
  induction n generalizing s with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [reduce]
    split
    · rename_i h
      exact (s.fuse_iff (max'_mem _ h)).trans (ih _)
    · exact Iff.rfl

theorem normalizes (n : ℕ) (h : s.live.card ≤ n) : (reduce n s).ready = ∅ := by
  induction n generalizing s with
  | zero =>
    rw [reduce]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have := s.shorter hp
    omega
  | succ n ih =>
    rw [reduce]
    split
    · rename_i h'
      have := s.shorter (max'_mem _ h')
      apply ih
      omega
    · rename_i h'
      exact not_nonempty_iff_eq_empty.mp h'

def surplus : Prop :=
  ∀ q ∈ s.period.primeFactors, q < (s.active q).card

theorem core_spec :
    s.minimal ↔ s.core.surplus ∧ s.core.minimal := by
  rw [s.invariant s.live.card]
  refine ⟨fun hm => ⟨?_,hm⟩,fun h => h.2⟩
  intro q hq
  refine lt_of_le_of_ne (s.core.lower hm hq) ?_
  intro eq
  have e : q ∈ s.core.ready := mem_filter.mpr ⟨hq,eq.symm⟩
  unfold core at e
  rw [s.normalizes s.live.card le_rfl] at e
  exact notMem_empty _ e

/-- The fully collapsed case is settled by the surviving label count. -/
theorem trivial_period (hn : s.period = 1) : s.minimal ↔ s.live.card = 1 := by
  have single (i : ℕ) (hi : i ∈ s.live) : Can s.moduli {i} := by
    have one : s.moduli i = 1 := Nat.dvd_one.mp (hn ▸ (show s.moduli i ∣ s.period from dvd_lcm hi))
    exact ⟨fun _ => 0, fun x => ⟨i,mem_singleton_self _,by simp [one, Int.ModEq]⟩⟩
  constructor
  · rintro ⟨⟨a,ha⟩,h⟩
    obtain ⟨i,hi,_⟩ := ha 0
    have sub : {i} ⊆ s.live := singleton_subset_iff.mpr hi
    have rev : s.live ⊆ {i} := by
      by_contra bad
      exact h _ ⟨sub,bad⟩ (single _ hi)
    rw [Subset.antisymm rev sub,card_singleton]
  · intro e
    obtain ⟨i,hi⟩ := card_eq_one.mp e
    refine ⟨?_,fun T hT hc => ?_⟩
    · have m := single i (by rw [hi]; simp)
      rw [hi]
      exact m
    · obtain ⟨a,ha⟩ := hc
      obtain ⟨j,hj,_⟩ := ha 0
      have := card_lt_card hT
      have := card_pos.mpr (show T.Nonempty from ⟨j,hj⟩)
      omega
end System

def start (S : Finset ℕ) : System := ⟨S,id⟩

theorem characterize {S : Finset ℕ} (v : Valid S) :
    Irred S ↔ (start S).core.surplus ∧ (start S).core.minimal :=
  (ordinary v).symm.trans ((start S).core_spec)

theorem collapsed {S : Finset ℕ} (v : Valid S) (h : (start S).core.period = 1) :
    Irred S ↔ (start S).core.live.card = 1 :=
  (ordinary v).symm.trans (((start S).invariant _).trans ((start S).core.trivial_period h))

#print axioms System.period_fuse
#print axioms characterize
#print axioms collapsed

/-! ## Exact core evaluator and minimum

The terminal state can have repeated moduli. Use the checked digit frontier
on its *labels*. A trivial terminal period needs only a cardinality test.
-/

namespace System
open HitFrontier
variable {k : ℕ} {d' : ℕ → ℕ} {ds : List (Digit k)} {tag : Fin k → ℕ}

theorem transfer (e : Encoding (d' ∘ tag) ds) (inj : Function.Injective tag) :
    Irreducible ds ↔ Minimal d' (Family tag) := by
  constructor
  · rintro ⟨⟨a,ha⟩,hm⟩
    constructor
    · choose lift hl using fun i => e.onto (a i)
      refine ⟨Function.extend tag lift (fun _ => 0),fun x => ?_⟩
      obtain ⟨i,_,hh⟩ := ha (e.project x)
      refine ⟨tag i,mem_image_of_mem _ (mem_univ i),?_⟩
      rw [inj.extend_apply]
      have eq := (e.hit _ _ i).mp (show Hit ds (e.project (lift i)) (e.project x) i by
        rw [hl]; exact hh)
      exact eq
    · rintro U hu ⟨b,hb⟩
      let c i := e.project (b (tag i))
      have hcover : HitFrontier.Covers ds c (fun i => tag i ∈ U) := by
        intro y
        obtain ⟨x,rfl⟩ := e.onto y
        obtain ⟨j,hj,hx⟩ := hb x
        obtain ⟨i,_,rfl⟩ := mem_image.mp (hu.1 hj)
        exact ⟨i,hj,(e.hit _ _ i).mpr hx⟩
      apply hu.2
      intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact hm _ c hcover i
  · rintro ⟨⟨a,ha⟩,hm⟩
    constructor
    · refine ⟨fun i => e.project (a (tag i)),fun y => ?_⟩
      obtain ⟨x,rfl⟩ := e.onto y
      obtain ⟨j,hj,hx⟩ := ha x
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact ⟨i,trivial,(e.hit _ _ i).mpr hx⟩
    · intro U b hb i
      by_contra bad
      have mem : tag i ∈ Family tag := mem_image_of_mem _ (mem_univ i)
      apply hm _ (erase_ssubset mem)
      choose lift hl using fun j => e.onto (b j)
      refine ⟨Function.extend tag lift (fun _ => 0),fun x => ?_⟩
      obtain ⟨j,hj,hh⟩ := hb (e.project x)
      have ne : tag j ≠ tag i := fun eq => bad (inj eq ▸ hj)
      refine ⟨tag j,mem_erase.mpr ⟨ne,mem_image_of_mem _ (mem_univ j)⟩,?_⟩
      rw [inj.extend_apply]
      exact (e.hit _ _ j).mp (by rw [hl];exact hh)

variable (s : System)

theorem core_pos (h : s.period ≠ 0) : s.core.period ≠ 0 := by
  suffices ∀ n : ℕ, ∀ u : System, u.period ≠ 0 → (reduce n u).period ≠ 0 from
    this _ _ h
  intro n
  induction n with
  | zero => exact fun _ e => e
  | succ n ih =>
    intro u hu
    rw [reduce]
    split
    · rename_i ne
      have hp := max'_mem u.ready ne
      obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
      apply ih
      rw [u.period_fuse hp]
      exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hu) dv) pp.pos).ne'
    · exact hu

def digits : Bool :=
  let ids := (elems s.live).get
  HitFrontier.check (HitFrontier.compile (s.moduli ∘ ids) s.period).val

theorem digits_spec (hn : s.period ≠ 0) : s.digits = true ↔ s.minimal := by
  let tag := (elems s.live).get
  have inj := List.nodup_iff_injective_get.mp (elems_nodup s.live)
  have hd : ∀ i, (s.moduli ∘ tag) i ∣ s.period :=
    fun i => dvd_lcm (f:=s.moduli) (mem_elems.mp ((elems s.live).get_mem i))
  obtain ⟨e⟩ := HitFrontier.compile_spec hn hd
  have eq := (HitFrontier.check_iff _).trans (transfer e inj)
  dsimp [tag] at eq
  rw [family_elems] at eq
  exact eq

def evaluate : Bool :=
  let c := s.core
  if c.period = 1 then decide (c.live.card = 1)
  else decide (∀ p ∈ c.period.primeFactors, p < (c.active p).card) && c.digits

theorem evaluate_spec (hn : s.period ≠ 0) : s.evaluate = true ↔ s.minimal := by
  simp only [evaluate]
  split
  · rename_i h
    rw [decide_eq_true_eq]
    exact (s.core.trivial_period h).symm.trans (s.invariant _).symm
  · rw [Bool.and_eq_true, decide_eq_true_eq, s.core.digits_spec (s.core_pos hn)]
    exact s.core_spec.symm
end System

def test (S : Finset ℕ) : Bool := (start S).evaluate

theorem test_spec {S : Finset ℕ} (h : Valid S) : test S = true ↔ Irred S := by
  have hn : (start S).period ≠ 0 := Finset.lcm_ne_zero_iff.mpr
    (fun i hi => show i ≠ 0 from (lt_trans Nat.zero_lt_one (h i hi)).ne')
  exact ((start S).evaluate_spec hn).trans (ordinary h)

def possible (k x : ℕ) : Bool :=
  if (pool x).card < k then false else
    decide (∃ S ∈ (pool x).powersetCard k, test S = true)

theorem possible_eq (k x : ℕ) : possible k x = E1189.feasible k x := by
  rw [Bool.eq_iff_iff,E1189.feasible_spec,possible]
  split
  · rename_i h
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨v,⟨S,hs,hk,rfl⟩,hmax⟩
    exact h.not_ge (hk ▸ card_le_card ((pool_spec hs).mpr hmax))
  · rw [decide_eq_true_eq]
    constructor
    · rintro ⟨S,hS,h⟩
      obtain ⟨sub,c⟩ := mem_powersetCard.mp hS
      have ir := (test_spec (S:=S) (fun i hi => pool_valid x i (sub hi))).mp h
      exact ⟨_,⟨S,ir,c,rfl⟩,(pool_spec ir).mp sub⟩
    · rintro ⟨v,⟨S,hs,hk,rfl⟩,hmax⟩
      exact ⟨S,mem_powersetCard.mpr ⟨(pool_spec hs).mpr hmax,hk⟩,(test_spec hs.1).mpr hs⟩

def scan (k n : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel+1 => if possible k n then n else scan k (n+1) fuel

theorem scan_eq (k n fuel : ℕ) : scan k n fuel = E1189.first k n fuel := by
  induction fuel generalizing n with
  | zero => rfl
  | succ f ih => rw [scan,E1189.first,possible_eq,ih]

def answer (k : ℕ) := scan k (k+1) (cap k - (k+1))

theorem answer_spec (k : ℕ) (hk : 5 ≤ k) : IsLeast (Largest k) (answer k) := by
  unfold answer
  rw [scan_eq]
  exact exact_minimum k hk

#print axioms test_spec
#print axioms answer_spec

end E1189.Peel
