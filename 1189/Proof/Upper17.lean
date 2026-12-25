import Small17
namespace E1189
open Finset Seven Zones
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000

theorem compressAt120 {A N D : Finset ℕ} {L q : ℕ}
    (hA : ∀ d ∈ A, d ∣ L) (hcD : D.card = q)
    (hsep : ∀ d ∈ D, ∀ i ∈ range q, ∀ j ∈ range q,
       (i * L) % d = (j * L) % d → i = j)
    (hcommon : ∀ x y : ℤ, (∀ d ∈ D, ∃ i j : ℕ,
       x + ↑(i * L) ≡ y + ↑(j * L) [ZMOD (d : ℤ)]) → x ≡ y [ZMOD 120])
    (hsub : N ⊆ A ∪ D) (hc : Covers N) (hn : ¬ Covers (N ∩ A)) :
    D ⊆ N ∧ ∃ a : ℕ → ℤ, ∀ x : ℤ, ¬ x ≡ 0 [ZMOD 120] →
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
  have he : x + y ≡ y [ZMOD 120] := by
    apply hcommon
    intro d hd
    obtain ⟨i,hi⟩ := (proj (x+y) hx d hd).2
    obtain ⟨j,hj⟩ := (proj y hy d hd).2
    exact ⟨i,j,hi.trans hj.symm⟩
  apply hne
  simpa only [add_sub_cancel_right,sub_self] using he.sub (Int.ModEq.refl y)


theorem replaceAt120 {A D : Finset ℕ}
    (hD : Valid D) (ha : 120 ∉ A) (hparent : Irred (insert 120 A))
    (compress : ∀ {N : Finset ℕ}, N ⊆ A ∪ D → Covers N → ¬ Covers (N ∩ A) →
       D ⊆ N ∧ ∃ a : ℕ → ℤ, ∀ x : ℤ, ¬ x ≡ 0 [ZMOD 120] →
        ∃ d ∈ N ∩ A, x ≡ a d [ZMOD (d : ℤ)])
    (hcov : Covers (A ∪ D)) : Irred (A ∪ D) := by
  refine ⟨?_,hcov,?_⟩
  · intro d hd
    rcases mem_union.mp hd with h | h
    · exact hparent.1 d (mem_insert_of_mem h)
    · exact hD d h
  · intro N hn hc
    have hna : 120 ∉ N ∩ A := fun h => ha (mem_inter.mp h).2
    have hproper : N ∩ A ⊂ insert 120 A := by
      exact ssubset_def.mpr ⟨fun _ h => mem_insert_of_mem (mem_inter.mp h).2,
        fun h => hna (h (mem_insert_self _ _))⟩
    obtain ⟨hd,a,ha'⟩ := compress hn.1 hc (hparent.2.2 _ hproper)
    have hnew : Covers (insert 120 (N ∩ A)) := by
      refine ⟨fun d => if d = 120 then 0 else a d, fun x => ?_⟩
      by_cases hz : x ≡ 0 [ZMOD 120]
      · exact ⟨120,mem_insert_self _ _,by simpa using hz⟩
      · obtain ⟨m,hm,hx⟩ := ha' x hz
        have hne : m ≠ 120 := fun e => hna (e ▸ hm)
        exact ⟨m,mem_insert_of_mem hm,by simpa only [if_neg hne] using hx⟩
    have hrev : insert 120 A ⊆ insert 120 (N ∩ A) := by
      by_contra hf
      exact hparent.2.2 _ (ssubset_def.mpr ⟨insert_subset_insert 120 inter_subset_right,hf⟩) hnew
    apply hn.2
    intro m hm
    rcases mem_union.mp hm with h | h
    · have he : m ≠ 120 := fun e => ha (e ▸ h)
      exact (mem_inter.mp ((mem_insert.mp (hrev (mem_insert_of_mem h))).resolve_left he)).1
    · exact hd h



/-- The seven multiples of seven give one missing residue modulo 120. -/
theorem compressSeven {A N : Finset ℕ} (hA : ∀ d ∈ A, d ∣ 240)
    (hsub : N ⊆ A ∪ Z) (hc : Covers N) (hn : ¬ Covers (N ∩ A)) :
    Z ⊆ N ∧ ∃ a : ℕ → ℤ, ∀ x : ℤ, ¬ x ≡ 0 [ZMOD 120] →
      ∃ d ∈ N ∩ A, x ≡ a d [ZMOD (d : ℤ)] := by
  apply compressAt120 (q:=7) hA (by decide) _ _ hsub hc hn
  · unfold Z; decide +kernel
  · intro x y h
    obtain ⟨i,j,h56⟩ := h 56 (by decide)
    obtain ⟨m,n,h35⟩ := h 35 (by decide)
    obtain ⟨t,u,h21⟩ := h 21 (by decide)
    simp only [Int.ModEq,Nat.cast_mul,Nat.cast_ofNat] at h56 h35 h21 ⊢
    omega

theorem parent17 : Irred (insert 120 V) := by
  refine ⟨by simp [Valid,V,Seven.A,F],?_,fun N hn hc => hn.2 (need17 hn.1 hc)⟩
  apply explicit_cover 120 (by decide) (fun d => match d with
    | 4 => 1
    | 10 => 1
    | 15 => 2
    | 20 => 3
    | 24 => 7
    | 30 => 7
    | 40 => 19
    | 120 => 119
    | _ => 0) (by decide)
  decide +kernel

theorem irred17 : Irred (V ∪ Z) := by
  apply replaceAt120 (by simp [Valid,Z]) (by decide) parent17 (compressSeven (by decide))
  apply explicit_cover 840 (by decide) (fun d => match d with
    | 4 => 1
    | 10 => 1
    | 14 => 1
    | 15 => 2
    | 20 => 3
    | 21 => 2
    | 24 => 7
    | 28 => 3
    | 30 => 7
    | 35 => 4
    | 40 => 19
    | 42 => 5
    | 56 => 55
    | _ => 0) (by decide)
  decide +kernel


theorem witness17 : 56 ∈ Largest 17 := ⟨V ∪ Z, irred17, by decide, by decide⟩
theorem upper17 : leastModulus 17 ≤ 56 := (exact_minimum 17 (by decide)).2 witness17
#print axioms upper17

end E1189
