import Distribution
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Union

/-! # A chain of base digits over the integers
Each added block separates the lifts of every previous residue.
We track arbitrary deletions and all possible new assignments.
-/
namespace E1189.Chain
open Finset
open scoped Classical

def Miss (T : Finset ℕ) (a : ℕ → ℤ) (x : ℤ) :=
  ∀ d ∈ T, ¬ x ≡ a d [ZMOD (d : ℤ)]

structure Base (D : ℕ) (B : Finset ℕ) : Prop where
  pos : 0 < D
  valid : Valid B
  divides : ∀ d ∈ B, d ∣ D
  forward : ∃ a : ℕ → ℤ, ∀ x : ℤ, ¬ x ≡ 0 [ZMOD (D:ℤ)] →
    ∃ d ∈ B, x ≡ a d [ZMOD (d:ℤ)]
  survivor : ∀ T ⊆ B, ∀ a, ∃ x, Miss T a x
  rigid : ∀ T ⊆ B, ∀ a, (∀ x y, Miss T a x → Miss T a y → x ≡ y [ZMOD (D:ℤ)]) → T = B

theorem start : Base 1 ∅ where
  pos := by decide
  valid := by simp [Valid]
  divides := by simp
  forward := by exact ⟨fun _ => 0, by simp [Int.ModEq]⟩
  survivor := by
    intro T hT a
    simp only [subset_empty] at hT
    exact ⟨0,by simp [hT,Miss]⟩
  rigid := fun _ h _ _ => subset_empty.mp h

variable {D n : ℕ} {B C T : Finset ℕ}

theorem down {d e : ℕ} {x y : ℤ} (hd : d ∣ e)
    (h : x ≡ y [ZMOD (e:ℤ)]) : x ≡ y [ZMOD (d:ℤ)] :=
  Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hd) h

def Separates (D n d : ℕ) :=
  ∀ i < n, ∀ j < n, D*i ≡ D*j [MOD d] → i = j

theorem separate_factor {t u d : ℕ} (ht : 0 < t) (hD : D = t*u)
    (hc : n.Coprime u) (hd : t*n ∣ d) : Separates D n d := by
  intro i hi j hj h
  have hw := Nat.ModEq.of_dvd hd h
  rw [hD,mul_assoc,mul_assoc] at hw
  exact (Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.mul_left_cancel' ht.ne' hw)).eq_of_lt_of_lt hi hj

theorem sep_translate {d : ℕ} {x : ℤ} {i j : ℕ}
    (sep : Separates D n d) (hi : i < n) (hj : j < n)
    (h : x + D*(i:ℤ) ≡ x + D*(j:ℤ) [ZMOD (d:ℤ)]) : i = j := by
  have hh := Int.ModEq.add_left_cancel (Int.ModEq.refl x) h
  apply sep i hi j hj
  rw [← Int.natCast_modEq_iff,Nat.cast_mul,Nat.cast_mul]
  exact hh

theorem split_tag (hD : 0 < D) : Separates D n (D*n) := by
  intro i hi j hj h
  exact (Nat.ModEq.mul_left_cancel' hD.ne' h).eq_of_lt_of_lt hi hj

theorem translate (x : ℤ) (D i : ℕ) : x + D*(i:ℤ) ≡ x [ZMOD (D:ℤ)] :=
  Int.add_modEq_left_iff.mpr (dvd_mul_right _ _)

structure Step (D n : ℕ) (C : Finset ℕ) : Prop where
  radix : 1 < n
  size : C.card+1 = n
  divides : ∀ d ∈ C, d ∣ D*n
  sep : ∀ d ∈ C, Separates D n d

namespace Step
variable (s : Step D n C)
include s

theorem fresh {d : ℕ} (hd : d ∈ C) : ¬d ∣ D := by
  intro h
  have := s.radix
  have h0 := s.sep d hd 0 (by omega) 1 this
  have he : D*0 ≡ D*1 [MOD d] := by
    simp [Nat.ModEq, Nat.mod_eq_zero_of_dvd h]
  exact zero_ne_one (h0 he)

theorem forward : ∃ a : ℕ → ℤ, ∀ x : ℤ, x ≡ 0 [ZMOD (D:ℤ)] →
    ¬x ≡ 0 [ZMOD ((D*n:ℕ):ℤ)] → ∃ d ∈ C, x ≡ a d [ZMOD (d:ℤ)] := by
  let a : ℕ → ℤ := fun d => if hd : d ∈ C then (D:ℤ) * ((C.equivFin ⟨d,hd⟩).val + 1 : ℕ) else 0
  refine ⟨a,fun x hx hne => ?_⟩
  obtain ⟨k,hk⟩ := Int.modEq_zero_iff_dvd.mp hx
  have hn : 0 < (n:ℤ) := by have := s.radix; omega
  let i := (k % (n:ℤ)).toNat
  have hi : (i:ℤ) = k % (n:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')
  have small : i < n := by have := Int.emod_lt_of_pos k hn; omega
  have hm : x ≡ (D:ℤ)*i [ZMOD ((D*n:ℕ):ℤ)] := by
    rw [hk,Nat.cast_mul]
    apply Int.ModEq.mul_left'
    simp [Int.ModEq, hi]
  have ip : 0 < i := by
    by_contra! hz
    apply hne
    simpa [show i = 0 by omega] using hm
  let j : Fin C.card := ⟨i-1, by have := s.size; omega⟩
  let d := C.equivFin.symm j
  refine ⟨d.val,d.property,?_⟩
  have he : C.equivFin d = j := C.equivFin.apply_symm_apply _
  have hv : j.val + 1 = i := Nat.sub_add_cancel ip
  unfold a
  rw [dif_pos d.property, show (C.equivFin ⟨d.val,d.property⟩).val + 1 = i from
    (congrArg (fun v => v.val + 1) he).trans hv]
  exact down (s.divides _ d.property) hm

/-- At least n minus the number of available labels survive at a prefix. -/
theorem count (hT : T ⊆ C) (a : ℕ → ℤ) (x : ℤ) :
    n ≤ T.card + ((range n).filter fun (i : ℕ) => Miss T a (x + D*(i:ℤ))).card := by
  let H := fun d : ℕ => (range n).filter fun (i : ℕ) => x + D*(i:ℤ) ≡ a d [ZMOD (d:ℤ)]
  have small (d) (hd : d ∈ T) : (H d).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hj,hf⟩ := mem_filter.mp hj
    exact sep_translate (s.sep d (hT hd)) (mem_range.mp hi) (mem_range.mp hj) (he.trans hf.symm)
  have few : (T.biUnion H).card ≤ T.card :=
    card_biUnion_le.trans ((sum_le_sum small).trans (by simp))
  let U := (range n).filter fun (i : ℕ) => Miss T a (x + D*(i:ℤ))
  have incl : range n ⊆ T.biUnion H ∪ U := by
    intro i hi
    apply mem_union.mpr
    by_cases h : Miss T a (x + D*(i:ℤ))
    · exact Or.inr (mem_filter.mpr ⟨hi,h⟩)
    · unfold Miss at h
      push Not at h
      obtain ⟨d,hd,he⟩ := h
      exact Or.inl (mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨hi,he⟩⟩)
  conv_lhs => rw [← card_range n]
  exact (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add_right few _))

omit s in
theorem join_miss (b : Base D B) (hT : T ⊆ B ∪ C)
    {a : ℕ → ℤ} {x : ℤ} (hx : Miss (T ∩ B) a x)
    {i : ℕ} (hy : Miss (T ∩ C) a (x+D*(i:ℤ))) : Miss T a (x+D*(i:ℤ)) := by
  intro d hd ha
  rcases mem_union.mp (hT hd) with hb | hc
  · exact hx d (mem_inter.mpr ⟨hd,hb⟩) ((down (b.divides d hb) (translate x D i)).symm.trans ha)
  · exact hy d (mem_inter.mpr ⟨hd,hc⟩) ha

theorem lift_one (b : Base D B) (hT : T ⊆ B ∪ C)
    {a : ℕ → ℤ} {x : ℤ} (hx : Miss (T ∩ B) a x) :
    ∃ y, Miss T a y ∧ y ≡ x [ZMOD (D:ℤ)] := by
  have hc : T ∩ C ⊆ C := inter_subset_right
  have h := s.count hc a x
  have hu := card_le_card hc
  have hs := s.size
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < ((range n).filter
    fun (i : ℕ) => Miss (T ∩ C) a (x + D*(i:ℤ))).card by omega)
  exact ⟨_,join_miss b hT hx (mem_filter.mp hi).2,translate x D i⟩

theorem disjoint (b : Base D B) : Disjoint B C :=
  Finset.disjoint_left.mpr fun _ hb hc => s.fresh hc (b.divides _ hb)

theorem extend (b : Base D B) : Base (D*n) (B ∪ C) where
  pos := Nat.mul_pos b.pos (by have := s.radix; omega)
  valid := by
    intro d hd
    rcases mem_union.mp hd with hb | hc
    · exact b.valid _ hb
    · have hp := Nat.pos_of_dvd_of_pos (s.divides d hc) (Nat.mul_pos b.pos (by have := s.radix; omega))
      have ne : d ≠ 1 := by intro h; exact s.fresh hc (h.symm ▸ one_dvd D)
      omega
  divides := by
    intro d hd
    rcases mem_union.mp hd with hb | hc
    · exact dvd_mul_of_dvd_left (b.divides d hb) _
    · exact s.divides d hc
  forward := by
    obtain ⟨a,ha⟩ := b.forward
    obtain ⟨c,hc⟩ := s.forward
    refine ⟨fun d => if d ∈ B then a d else c d,fun x hx => ?_⟩
    by_cases h : x ≡ 0 [ZMOD (D:ℤ)]
    · obtain ⟨d,hd,hit⟩ := hc x h hx
      have hn : d ∉ B := fun hb => s.fresh hd (b.divides d hb)
      exact ⟨d,mem_union_right _ hd,by simpa [hn] using hit⟩
    · obtain ⟨d,hd,hit⟩ := ha x h
      exact ⟨d,mem_union_left _ hd,by simpa [hd] using hit⟩
  survivor := by
    intro T hT a
    obtain ⟨x,hx⟩ := b.survivor (T ∩ B) inter_subset_right a
    obtain ⟨y,hy,_⟩ := s.lift_one b hT hx
    exact ⟨y,hy⟩
  rigid := by
    intro T hT a uniq
    have hb : T ∩ B = B := by
      apply b.rigid _ inter_subset_right a
      intro x y hx hy
      obtain ⟨u,hu,ux⟩ := s.lift_one b hT hx
      obtain ⟨v,hv,vy⟩ := s.lift_one b hT hy
      exact ux.symm.trans ((down (dvd_mul_right D n) (uniq u v hu hv)).trans vy)
    have hc : T ∩ C ⊆ C := inter_subset_right
    obtain ⟨x,hx⟩ := b.survivor (T ∩ B) inter_subset_right a
    have h := s.count hc a x
    have few : ((range n).filter fun (i : ℕ) => Miss (T ∩ C) a (x + D*(i:ℤ))).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨hi,h1⟩ := mem_filter.mp hi
      obtain ⟨hj,h2⟩ := mem_filter.mp hj
      exact sep_translate (split_tag b.pos) (mem_range.mp hi) (mem_range.mp hj)
        (uniq _ _ (join_miss b hT hx h1) (join_miss b hT hx h2))
    have hs := s.size
    have he : T ∩ C = C := eq_of_subset_of_card_le hc (by omega)
    apply Subset.antisymm hT
    exact union_subset (by simpa only [hb] using (inter_subset_left : T ∩ B ⊆ T))
      (by simpa only [he] using (inter_subset_left : T ∩ C ⊆ T))
end Step

#print axioms Step.extend
end E1189.Chain
