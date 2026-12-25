import Minimum1189

/-! Lower bounds by disjoint divisor layers. The input consists of arbitrary prime
radices, with repetitions allowed. Each choice gives a different set of moduli. -/
namespace E1189.Layers
open Finset Chain
set_option maxHeartbeats 1600000

def layer (D p : ℕ) := (D*p).divisors \ D.divisors

theorem layer_iff {D p d : ℕ} (hD : 0 < D) (hp : p.Prime) :
    d ∈ layer D p ↔ d ∣ D*p ∧ ¬ d ∣ D := by
  simp [layer, Nat.mem_divisors, hD.ne', hp.ne_zero]

theorem separates {D p d : ℕ} (hD : 0 < D) (hp : p.Prime)
    (h : d ∈ layer D p) : Separates D p d := by
  obtain ⟨div,nd⟩ := (layer_iff hD hp).mp h
  have aux (i j : ℕ) (lt : i < j) (hj : j < p) (e : D*i ≡ D*j [MOD d]) : False := by
    have u := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left D lt.le)).mp e
    rw [← Nat.mul_sub] at u
    have cop : p.Coprime (j-i) := hp.coprime_iff_not_dvd.mpr fun dv =>
      (show j-i < p by omega).not_ge (Nat.le_of_dvd (by omega) dv)
    have g := Nat.dvd_gcd div u
    rw [Nat.gcd_mul_left, cop.gcd_eq_one, Nat.mul_one] at g
    exact nd g
  intro i hi j hj h
  rcases lt_trichotomy i j with l|e|g
  · exact (aux _ _ l hj h).elim
  · exact e
  · exact (aux _ _ g hi h.symm).elim

theorem close {D : ℕ} {B : Finset ℕ} (b : Base D B) (big : 1 < D)
    (free : D ∉ B) : Irred (insert D B) := by
  refine ⟨?_,?_,?_⟩
  · intro d hd
    rcases mem_insert.mp hd with rfl|hb
    · exact big
    · exact b.valid d hb
  · obtain ⟨a,ha⟩ := b.forward
    refine ⟨fun d => if d = D then 0 else a d, fun x => ?_⟩
    by_cases e : x ≡ 0 [ZMOD (D : ℤ)]
    · exact ⟨D,mem_insert_self _ _,by simpa using e⟩
    obtain ⟨d,hd,hit⟩ := ha x e
    have ne : d ≠ D := by rintro rfl; exact free hd
    exact ⟨d,mem_insert_of_mem hd, by simpa [ne] using hit⟩
  · rintro T hT ⟨a,ha⟩
    have need (x : ℤ) (hx : Miss (T ∩ B) a x) : D ∈ T ∧ x ≡ a D [ZMOD (D:ℤ)] := by
      obtain ⟨d,hd,hit⟩ := ha x
      rcases mem_insert.mp (hT.1 hd) with rfl | hb
      · exact ⟨hd,hit⟩
      · exact (hx d (mem_inter.mpr ⟨hd,hb⟩) hit).elim
    have all := b.rigid (T ∩ B) inter_subset_right a
      (fun x y hx hy => (need x hx).2.trans (need y hy).2.symm)
    obtain ⟨x,hx⟩ := b.survivor (T ∩ B) inter_subset_right a
    exact hT.2 (insert_subset (need x hx).1 (by rw [← all]; exact inter_subset_left))

def Stock (D k a : ℕ) : Prop :=
  ∃ F : Finset (Finset ℕ), F.card = a ∧ ∀ B ∈ F, Base D B ∧ B.card = k

theorem initial : Stock 1 0 1 :=
  ⟨{∅}, by simp, by simpa using Chain.start⟩

theorem join_blocks {D k a p : ℕ} (s : Stock D k a) (hD : 0 < D) (hp : p.Prime)
    (U : Finset ℕ) (hu : U ⊆ layer D p) :
    ∃ G : Finset (Finset ℕ), G.card = a * Nat.choose U.card (p-1) ∧
      ∀ S ∈ G, Base (D*p) S ∧ S.card = k + (p-1) ∧
        (D*p ∉ U → D*p ∉ S) := by
  obtain ⟨F,hF,hb⟩ := s
  let P := F ×ˢ U.powersetCard (p-1)
  let J : Finset ℕ × Finset ℕ → Finset ℕ := fun z => z.1 ∪ z.2
  have dec (z) (hz : z ∈ P) :
      (J z ∩ D.divisors, J z \ D.divisors) = z := by
    obtain ⟨hb1,hc⟩ := mem_product.mp hz
    have h1 : z.1 ⊆ D.divisors :=
      fun d hd => Nat.mem_divisors.mpr ⟨(hb _ hb1).1.divides _ hd,hD.ne'⟩
    have h2 := (mem_powersetCard.mp hc).1.trans hu
    have out (d) (hd : d ∈ z.2) := (mem_sdiff.mp (h2 hd)).2
    apply Prod.ext
    · change J z ∩ D.divisors = z.1
      ext d
      simp only [J, mem_inter, mem_union]
      exact ⟨fun h => h.1.resolve_right (fun hx => out d hx h.2),fun h => ⟨Or.inl h,h1 h⟩⟩
    · change J z \ D.divisors = z.2
      ext d
      simp only [J, mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_left (fun hx => h.2 (h1 hx)),fun h => ⟨Or.inr h,out d h⟩⟩
  refine ⟨P.image J,?_,?_⟩
  · have inj : Set.InjOn J (↑P) := by
      intro x hx y hy e
      exact (dec x hx).symm.trans (by rw [e]; exact dec y hy)
    rw [card_image_of_injOn inj]
    simp [P,hF,card_powersetCard]
  · intro S hS
    obtain ⟨⟨B,C⟩,hz,rfl⟩ := mem_image.mp hS
    obtain ⟨hB,hC⟩ := mem_product.mp hz
    obtain ⟨b,sz⟩ := hb _ hB
    obtain ⟨sub,cs⟩ := mem_powersetCard.mp hC
    change B.card = k at sz
    change C ⊆ U at sub
    change C.card = p-1 at cs
    have st : Step D p C :=
      ⟨hp.one_lt,by have := hp.one_lt; omega,
       fun _ hd => ((layer_iff hD hp).mp (hu (sub hd))).1,
       fun _ hd => separates hD hp (hu (sub hd))⟩
    change Base (D*p) (B ∪ C) ∧ (B ∪ C).card = _ ∧ _
    refine ⟨st.extend b,by rw [card_union_of_disjoint (st.disjoint b),sz,cs],?_⟩
    intro ne hm
    rcases mem_union.mp hm with h|h
    · exact (lt_mul_of_one_lt_right hD hp.one_lt).not_ge
        (Nat.le_of_dvd hD (b.divides _ h))
    · exact ne (sub h)

theorem extend {D k a p : ℕ} (s : Stock D k a) (hD : 0 < D) (hp : p.Prime) :
    Stock (D*p) (k+(p-1)) (a * Nat.choose (layer D p).card (p-1)) := by
  obtain ⟨F,hF,g⟩ := join_blocks s hD hp (layer D p) (Subset.refl _)
  exact ⟨F,hF,fun B h => ⟨(g B h).1,(g B h).2.1⟩⟩

theorem finish {D k a p : ℕ} (s : Stock D k a) (hD : 0 < D) (hp : p.Prime) :
    a * Nat.choose ((layer D p).card - 1) (p-1) ≤ numberOfSets (k+(p-1)+1) := by
  let U := (layer D p).erase (D*p)
  have big := lt_mul_of_one_lt_right hD hp.one_lt
  have mem : D*p ∈ layer D p := (layer_iff hD hp).mpr
    ⟨dvd_refl _,fun h => big.not_ge (Nat.le_of_dvd hD h)⟩
  obtain ⟨F,hF,h⟩ := join_blocks s hD hp U (erase_subset _ _)
  rw [show U.card = (layer D p).card - 1 from card_erase_of_mem mem] at hF
  let J := fun S : Finset ℕ => insert (D*p) S
  have miss S (hs : S ∈ F) : D*p ∉ S := (h S hs).2.2 (notMem_erase _ _)
  have inj : Set.InjOn J (↑F) := by
    intro S hs T ht eq
    have he := congrArg (fun V : Finset ℕ => V.erase (D*p)) eq
    simpa [J,miss S hs,miss T ht] using he
  rw [← hF, ← card_image_of_injOn inj]
  apply card_le_card
  intro S hs
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hs
  have irr := close (h _ hB).1 (by omega) (miss B hB)
  have card : (J B).card = k+(p-1)+1 := by
    unfold J
    rw [card_insert_of_notMem (miss B hB),(h _ hB).2.1]
  exact familyAt_spec.mpr ⟨irr,card,universal_bound _ _ irr card⟩

def cost : List ℕ → ℕ
  | [] => 0
  | p::ps => cost ps + (p-1)

/-- The newest layer is at the head of the list. -/
def product : List ℕ → ℕ
  | [] => 1
  | p::ps => product ps * Nat.choose (layer ps.prod p).card (p-1)

theorem stocks (ps : List ℕ) (h : ∀ p ∈ ps, Nat.Prime p) :
    Stock ps.prod (cost ps) (product ps) ∧ 0 < ps.prod := by
  induction ps with
  | nil => exact ⟨initial, Nat.zero_lt_one⟩
  | cons p ps ih =>
    obtain ⟨s,b⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp := h p (List.mem_cons_self ..)
    rw [List.prod_cons, Nat.mul_comm]
    exact ⟨extend s b hp, Nat.mul_pos b hp.pos⟩

theorem layer_lower (ps : List ℕ) (h : ∀ p ∈ ps, Nat.Prime p) (q : ℕ) (hq : q.Prime) :
    product ps * Nat.choose ((layer ps.prod q).card - 1) (q-1) ≤
      numberOfSets (cost ps + (q-1) + 1) :=
  finish (stocks ps h).1 (stocks ps h).2 hq

#print axioms layer_lower
end E1189.Layers
