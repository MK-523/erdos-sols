import BaseChain
import Maximum
/-! # Attaching an indispensable family to a base over ℤ

The auxiliary moduli q may repeat. The final moduli d*q may not.
The top-power requirement is expressed by a common-divisibility test.
-/
namespace E1189.Chain
open Finset
open scoped Classical

theorem crt {D W : ℕ} (h : D.Coprime W) (x y : ℤ) :
    ∃ z : ℤ, z ≡ x [ZMOD (D:ℤ)] ∧ z ≡ y [ZMOD (W:ℤ)] := by
  obtain ⟨u,hu⟩ := Int.mod_coprime h
  refine ⟨x+D*u*(y-x),Int.add_modEq_left_iff.mpr (by rw [mul_assoc]; exact dvd_mul_right _ _),?_⟩
  simpa using (hu.mul_right (y-x)).add_left x

theorem combine {D W : ℕ} {x y : ℤ} (co : D.Coprime W) :
    x ≡ y [ZMOD ((D*W:ℕ):ℤ)] ↔ x ≡ y [ZMOD (D:ℤ)] ∧ x ≡ y [ZMOD (W:ℤ)] := by
  rw [Nat.cast_mul]
  exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using co)).symm

variable {D W : ℕ} {B : Finset ℕ} {L : Type} [Fintype L] {d q : L → ℕ}

def Essential (q : L → ℕ) : Prop :=
  ∀ a : L → ℤ, ∀ use : L → Prop,
    (∀ x : ℤ, ∃ i, use i ∧ x ≡ a i [ZMOD (q i:ℤ)]) → ∀ i, use i

def Realized (q : L → ℕ) : Prop :=
  ∃ a : L → ℤ, ∀ x : ℤ, ∃ i, x ≡ a i [ZMOD (q i:ℤ)]

def join (B : Finset ℕ) (d q : L → ℕ) : Finset ℕ :=
  B ∪ univ.image (fun i => d i * q i)

structure Plan (D W : ℕ) (d q : L → ℕ) : Prop where
  cop : D.Coprime W
  base : ∀ i, d i ∣ D
  outside : ∀ i, q i ∣ W
  large : ∀ i, 1 < q i
  inj : Function.Injective (fun i => d i * q i)
  top : ∀ z : ℤ, (∀ i, (d i:ℤ) ∣ z) → (D:ℤ) ∣ z

namespace Plan
variable (pl : Plan D W d q) (b : Base D B)
include pl

omit [Fintype L] in
theorem cop_i (i : L) : (d i).Coprime (q i) :=
  Nat.Coprime.of_dvd (pl.base i) (pl.outside i) pl.cop

include b

omit [Fintype L] in
theorem separate (i : L) : d i * q i ∉ B := by
  intro h
  have hd := dvd_trans (dvd_mul_left (q i) (d i)) (b.divides _ h)
  exact (Nat.ne_of_gt (pl.large i)) ((pl.cop.symm.coprime_dvd_left (pl.outside i)).eq_one_of_dvd hd)

theorem size : (join B d q).card = B.card + Fintype.card L := by
  have dis : Disjoint B (univ.image fun i => d i * q i) := by
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv'
    exact pl.separate b i hv
  rw [join,card_union_of_disjoint dis,card_image_of_injective _ pl.inj,card_univ]

theorem valid : Valid (join B d q) := by
  intro m hm
  rcases mem_union.mp hm with hb | ho
  · exact b.valid m hb
  · obtain ⟨i,_,rfl⟩ := mem_image.mp ho
    exact (pl.large i).trans_le (Nat.le_mul_of_pos_left _ (Nat.pos_of_dvd_of_pos (pl.base i) b.pos))

theorem forward (real : Realized q) : Covers (join B d q) := by
  obtain ⟨a,ha⟩ := b.forward
  obtain ⟨v,hv⟩ := real
  choose c hc using fun i => crt (pl.cop_i i) 0 (v i)
  let f := Function.extend (fun i => d i * q i) c (fun _ => (0:ℤ))
  refine ⟨fun m => if m ∈ B then a m else f m,fun x => ?_⟩
  by_cases h : x ≡ 0 [ZMOD (D:ℤ)]
  · obtain ⟨i,hi⟩ := hv x
    refine ⟨_,mem_union_right B (mem_image.mpr ⟨i,mem_univ _,rfl⟩),?_⟩
    simp only [if_neg (pl.separate b i), f, pl.inj.extend_apply]
    exact (combine (pl.cop_i i)).mpr
      ⟨(down (pl.base i) h).trans (hc i).1.symm,hi.trans (hc i).2.symm⟩
  · obtain ⟨m,hm,hx⟩ := ha x h
    exact ⟨_,mem_union_left _ hm,by simpa [hm] using hx⟩

theorem forced (ess : Essential q) {T : Finset ℕ} (sub : T ⊆ join B d q)
    {a : ℕ → ℤ} (ha : ∀ x : ℤ, ∃ m ∈ T, x ≡ a m [ZMOD (m:ℤ)])
    {y : ℤ} (hy : Miss (T ∩ B) a y) :
    ∀ i, d i * q i ∈ T ∧ y ≡ a (d i*q i) [ZMOD (d i:ℤ)] := by
  apply ess (fun i => a (d i * q i))
  intro x
  obtain ⟨z,hz,hx⟩ := crt pl.cop y x
  obtain ⟨m,hm,hit⟩ := ha z
  rcases mem_union.mp (sub hm) with hb | ho
  · exact (hy m (mem_inter.mpr ⟨hm,hb⟩) ((down (b.divides _ hb) hz).symm.trans hit)).elim
  · obtain ⟨i,_,rfl⟩ := mem_image.mp ho
    obtain ⟨h1,h2⟩ := (combine (pl.cop_i i)).mp hit
    exact ⟨i,⟨hm,(down (pl.base i) hz).symm.trans h1⟩,(down (pl.outside i) hx).symm.trans h2⟩

theorem irreducible (real : Realized q) (ess : Essential q) : Irred (join B d q) := by
  refine ⟨pl.valid b,pl.forward b real,?_⟩
  rintro T ht ⟨a,ha⟩
  have key := fun {y : ℤ} (hy : Miss (T ∩ B) a y) => pl.forced b ess ht.1 ha hy
  have hb : T ∩ B = B := by
    apply b.rigid _ inter_subset_right a
    intro y z hy hz
    apply Int.modEq_iff_dvd.mpr
    apply pl.top
    intro i
    exact Int.modEq_iff_dvd.mp ((key hy i).2.trans (key hz i).2.symm)
  obtain ⟨y,hy⟩ := b.survivor (T ∩ B) inter_subset_right a
  apply ht.2
  apply union_subset
  · simpa only [hb] using (inter_subset_left : T ∩ B ⊆ T)
  · intro m hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    exact (key hy i).1

theorem min_le {k x : ℕ} (real : Realized q) (ess : Essential q)
    (sz : B.card + Fintype.card L = k)
    (hb : ∀ m ∈ B, m ≤ x) (ho : ∀ i, d i * q i ≤ x) :
    leastModulus k ≤ x := by
  have hir := pl.irreducible b real ess
  have hc := (pl.size b).trans sz
  have hm : (join B d q).sup id ∈ Largest k := ⟨_,hir,hc,rfl⟩
  have hk : 5 ≤ k := (nonempty_iff k).mp ⟨_,hm⟩
  apply ((exact_minimum k hk).2 hm).trans
  apply Finset.sup_le_iff.mpr
  intro v hv
  rcases mem_union.mp hv with h | h
  · exact hb v h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ho i

end Plan
#print axioms Plan.irreducible
#print axioms Plan.min_le
end E1189.Chain

