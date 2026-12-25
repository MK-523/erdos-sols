import Shape
namespace E1189
open Finset Zones
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

/-! A 15-modulus witness is forced by the two-dimensional residue
grid. Splitting its modulus 24 gives the 16-modulus witness. -/

theorem cover15 : Covers U := by
  apply explicit_cover 360 (by decide) (fun d => match d with
    | 6 => 1
    | 8 => 2
    | 9 => 2
    | 10 => 1
    | 15 => 2
    | 18 => 5
    | 20 => 6
    | 24 => 22
    | 30 => 23
    | 36 => 14
    | 40 => 38
    | 45 => 44
    | _ => 0) (by decide)
  decide +kernel

theorem irred15 : Irred U := by
  refine ⟨?_,cover15,?_⟩
  · intro d hd
    simp only [U,B,T,F,mem_union,mem_insert,mem_singleton] at hd
    omega
  intro N hn hc
  obtain ⟨a,h₁,h₂⟩ := normalized hc
  obtain ⟨hle,hF,hT,h45⟩ := shape hn.1 h₁ h₂
  have hB := (missed_small hle).2.1
  apply hn.2
  intro d hd
  rcases mem_union.mp hd with h|h
  · rcases mem_union.mp h with h'|h'
    · rcases mem_union.mp h' with h''|h''
      · exact hB (mem_insert_of_mem h'')
      · exact hT h''
    · exact hF h'
  · simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact hB (mem_insert_self _ _)
    · exact h45

theorem witness15 : 45 ∈ Largest 15 := ⟨U, irred15, by decide, by decide⟩
theorem upper15 : leastModulus 15 ≤ 45 := (exact_minimum 15 (by decide)).2 witness15
#print axioms upper15

theorem compressAt24 {A N D : Finset ℕ} {L q : ℕ}
    (hA : ∀ d ∈ A, d ∣ L) (hcD : D.card = q)
    (hsep : ∀ d ∈ D, ∀ i ∈ range q, ∀ j ∈ range q,
       (i * L) % d = (j * L) % d → i = j)
    (hcommon : ∀ x y : ℤ, (∀ d ∈ D, ∃ i j : ℕ,
       x + ↑(i * L) ≡ y + ↑(j * L) [ZMOD (d : ℤ)]) → x ≡ y [ZMOD 24])
    (hsub : N ⊆ A ∪ D) (hc : Covers N) (hn : ¬ Covers (N ∩ A)) :
    D ⊆ N ∧ ∃ a : ℕ → ℤ, ∀ x : ℤ, ¬ x ≡ 0 [ZMOD 24] →
       ∃ d ∈ N ∩ A, x ≡ a d [ZMOD (d : ℤ)] := by
  obtain ⟨a,ha⟩ := hc
  let Miss := fun x : ℤ => ∀ d ∈ N ∩ A, ¬ x ≡ a d [ZMOD (d : ℤ)]
  obtain ⟨y,hy⟩ : ∃ y, Miss y := by
    by_contra hh
    apply hn
    refine ⟨a, fun x => ?_⟩
    by_contra hf
    exact hh ⟨x,fun d hd h => hf ⟨d,hd,h⟩⟩
  have proj (x : ℤ) (hx : Miss x) (d : ℕ) (hd : d ∈ D) :
      d ∈ N ∧ ∃ i : ℕ, x + ↑(i * L) ≡ a d [ZMOD (d : ℤ)] := by
    have hit (i : ℕ) : ∃ n ∈ D, n ∈ N ∧
        x + ↑(i * L) ≡ a n [ZMOD (n : ℤ)] := by
      obtain ⟨n,hnN,ht⟩ := ha (x + ↑(i * L))
      rcases mem_union.mp (hsub hnN) with h | h
      · have hz : x ≡ x + ↑(i * L) [ZMOD (n : ℤ)] := by
          rw [Int.modEq_iff_dvd,add_sub_cancel_left,Int.natCast_dvd_natCast]
          exact dvd_mul_of_dvd_right (hA n h) _
        exact (hx n (mem_inter.mpr ⟨hnN,h⟩) (hz.trans ht)).elim
      · exact ⟨n,h,hnN,ht⟩
    choose g hg hb using hit
    by_contra hbad
    have hne (i : ℕ) : g i ≠ d := by
      intro he
      exact hbad (he ▸ (show g i ∈ N ∧ ∃ t : ℕ,
           x + ↑(t * L) ≡ a (g i) [ZMOD (g i : ℤ)] from
        ⟨(hb i).1,i,(hb i).2⟩))
    have maps : Set.MapsTo g (↑(range q)) (↑(D.erase d)) :=
      fun i _ => mem_erase.mpr ⟨hne i,hg i⟩
    have hlt : (D.erase d).card < (range q).card := by
      rw [card_range, ← hcD]
      exact card_lt_card (erase_ssubset hd)
    obtain ⟨i, hi, j, hj, hij, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt maps
    have ht := (hb j).2
    rw [← heq] at ht
    have drop := ((hb i).2.trans ht.symm).sub (Int.ModEq.refl x)
    apply hij
    apply hsep (g i) (hg i) i hi j hj
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod,Int.natCast_emod]
    simpa only [Int.ModEq,add_sub_cancel_left] using drop
  refine ⟨fun d hd => (proj y hy d hd).1, fun d => a d - y, ?_⟩
  intro x hne
  by_contra hf
  have hx : Miss (x+y) := by
    intro d hd he
    apply hf
    exact ⟨d,hd,by simpa only [add_sub_cancel_right] using he.sub (Int.ModEq.refl y)⟩
  have he : x + y ≡ y [ZMOD 24] := by
    apply hcommon
    intro d hd
    obtain ⟨i,hi⟩ := (proj (x+y) hx d hd).2
    obtain ⟨j,hj⟩ := (proj y hy d hd).2
    exact ⟨i,j,hi.trans hj.symm⟩
  apply hne
  simpa only [add_sub_cancel_right,sub_self] using he.sub (Int.ModEq.refl y)


theorem replaceAt24 {A D : Finset ℕ}
    (hD : Valid D) (ha : 24 ∉ A) (hparent : Irred (insert 24 A))
    (compress : ∀ {N : Finset ℕ}, N ⊆ A ∪ D → Covers N → ¬ Covers (N ∩ A) →
       D ⊆ N ∧ ∃ a : ℕ → ℤ, ∀ x : ℤ, ¬ x ≡ 0 [ZMOD 24] →
        ∃ d ∈ N ∩ A, x ≡ a d [ZMOD (d : ℤ)])
    (hcov : Covers (A ∪ D)) : Irred (A ∪ D) := by
  refine ⟨?_,hcov,?_⟩
  · intro d hd
    rcases mem_union.mp hd with h | h
    · exact hparent.1 d (mem_insert_of_mem h)
    · exact hD d h
  · intro N hn hc
    have hna : 24 ∉ N ∩ A := fun h => ha (mem_inter.mp h).2
    have hproper : N ∩ A ⊂ insert 24 A := by
      exact ssubset_def.mpr ⟨fun _ h => mem_insert_of_mem (mem_inter.mp h).2,
        fun h => hna (h (mem_insert_self _ _))⟩
    obtain ⟨hd,a,ha'⟩ := compress hn.1 hc (hparent.2.2 _ hproper)
    have hnew : Covers (insert 24 (N ∩ A)) := by
      refine ⟨fun d => if d = 24 then 0 else a d, fun x => ?_⟩
      by_cases hz : x ≡ 0 [ZMOD 24]
      · exact ⟨24,mem_insert_self _ _,by simpa using hz⟩
      · obtain ⟨m,hm,hx⟩ := ha' x hz
        have hne : m ≠ 24 := fun e => hna (e ▸ hm)
        exact ⟨m,mem_insert_of_mem hm,by simpa only [if_neg hne] using hx⟩
    have hrev : insert 24 A ⊆ insert 24 (N ∩ A) := by
      by_contra hf
      exact hparent.2.2 _ (ssubset_def.mpr ⟨insert_subset_insert 24 inter_subset_right,hf⟩) hnew
    apply hn.2
    intro m hm
    rcases mem_union.mp hm with h | h
    · have he : m ≠ 24 := fun e => ha (e ▸ h)
      exact (mem_inter.mp ((mem_insert.mp (hrev (mem_insert_of_mem h))).resolve_left he)).1
    · exact hd h


def W16 : Finset ℕ := U.erase 24 ∪ {16,48}

theorem cover16 : Covers W16 := by
  apply explicit_cover 720 (by decide) (fun d => match d with
    | 6 => 1
    | 8 => 2
    | 9 => 2
    | 10 => 1
    | 15 => 2
    | 16 => 6
    | 18 => 5
    | 20 => 6
    | 30 => 23
    | 36 => 14
    | 40 => 38
    | 45 => 44
    | 48 => 46
    | _ => 0) (by decide)
  decide +kernel

theorem irred16 : Irred W16 := by
  have he : insert 24 (U.erase 24) = U := insert_erase (by decide)
  have hp : Irred (insert 24 (U.erase 24)) := he.symm ▸ irred15
  apply replaceAt24 (by simp [Valid]) (notMem_erase _ _) hp _ cover16
  intro N hsub hc hn
  apply compressAt24 (L:=360) (q:=2) (by decide) (by decide) _ _ hsub hc hn
  · decide +kernel
  · intro x y h
    obtain ⟨i,j,h48⟩ := h 48 (by decide)
    simp only [Int.ModEq,Nat.cast_mul,Nat.cast_ofNat] at h48 ⊢
    omega

theorem witness16 : 48 ∈ Largest 16 := ⟨W16, irred16, by decide, by decide⟩
theorem upper16 : leastModulus 16 ≤ 48 := (exact_minimum 16 (by decide)).2 witness16
#print axioms upper16
end E1189
