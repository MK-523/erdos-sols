import Exact

/-!
# Explicit upper bounds for sizes seven through ten

A projection argument replaces a full block of moduli by a single
congruence modulo twelve. It controls all possible reassigned residues.
-/

namespace E1189
open Finset

/-- A block D of q moduli is forced if q translates along the period L
are pairwise distinct modulo each member. The last hypothesis says that
two holes hit in this way must agree modulo 12. -/
theorem compressBlock {A N D : Finset ℕ} {L q : ℕ}
    (hA : ∀ d ∈ A, d ∣ L) (hcD : D.card = q)
    (hsep : ∀ d ∈ D, ∀ i ∈ range q, ∀ j ∈ range q,
       (i * L) % d = (j * L) % d → i = j)
    (hcommon : ∀ x y : ℤ, (∀ d ∈ D, ∃ i j : ℕ,
       x + ↑(i * L) ≡ y + ↑(j * L) [ZMOD (d : ℤ)]) → x ≡ y [ZMOD 12])
    (hsub : N ⊆ A ∪ D) (hc : Covers N) (hn : ¬ Covers (N ∩ A)) :
    D ⊆ N ∧ ∃ a : ℕ → ℤ, ∀ x : ℤ, ¬ x ≡ 0 [ZMOD 12] →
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
  have he : x + y ≡ y [ZMOD 12] := by
    apply hcommon
    intro d hd
    obtain ⟨i,hi⟩ := (proj (x+y) hx d hd).2
    obtain ⟨j,hj⟩ := (proj y hy d hd).2
    exact ⟨i,j,hi.trans hj.symm⟩
  apply hne
  simpa only [add_sub_cancel_right,sub_self] using he.sub (Int.ModEq.refl y)

theorem compressFive {A N : Finset ℕ} (hA : ∀ d ∈ A, d ∣ 72)
    (hsub : N ⊆ A ∪ {5,10,15,20,30}) (hc : Covers N) (hn : ¬ Covers (N ∩ A)) :
    ({5,10,15,20,30} : Finset ℕ) ⊆ N ∧ ∃ a : ℕ → ℤ, ∀ x : ℤ,
      ¬ x ≡ 0 [ZMOD 12] → ∃ d ∈ N ∩ A, x ≡ a d [ZMOD (d : ℤ)] := by
  apply compressBlock (q:=5) hA (by decide) _ _ hsub hc hn
  · decide +kernel
  · intro x y h
    obtain ⟨i,j,h20⟩ := h 20 (by decide)
    obtain ⟨k,l,h15⟩ := h 15 (by decide)
    simp only [Int.ModEq,Nat.cast_mul,Nat.cast_ofNat] at h20 h15 ⊢
    omega

theorem compressThree {A N : Finset ℕ} (hA : ∀ d ∈ A, d ∣ 24)
    (hsub : N ⊆ A ∪ {9,18,36}) (hc : Covers N) (hn : ¬ Covers (N ∩ A)) :
    ({9,18,36} : Finset ℕ) ⊆ N ∧ ∃ a : ℕ → ℤ, ∀ x : ℤ,
      ¬ x ≡ 0 [ZMOD 12] → ∃ d ∈ N ∩ A, x ≡ a d [ZMOD (d : ℤ)] := by
  apply compressBlock (q:=3) hA (by decide) _ _ hsub hc hn
  · decide +kernel
  · intro x y h
    obtain ⟨i,j,h36⟩ := h 36 (by decide)
    simp only [Int.ModEq,Nat.cast_mul,Nat.cast_ofNat] at h36 ⊢
    omega

set_option maxRecDepth 90000 in
set_option maxHeartbeats 15000000 in
theorem second_seed : Irred {2,3,4,8,12,24} := by
  have hv : Valid {2,3,4,8,12,24} := by simp [Valid]
  apply (check_spec hv).mp
  rfl

/-- Verify one specified assignment on any common period. -/
theorem explicit_cover {S : Finset ℕ} (L : ℕ) (hL : 0 < L) (a : ℕ → ℕ)
    (hdiv : ∀ d ∈ S, d ∣ L)
    (cert : ∀ x ∈ range L, ∃ d ∈ S, x % d = a d % d) : Covers S := by
  refine ⟨fun d => ↑(a d), fun x => ?_⟩
  have hp : (0 : ℤ) < L := by omega
  have hz := Int.emod_nonneg x hp.ne'
  have hi : (x % (L : ℤ)).toNat ∈ range L :=
    mem_range.mpr ((Int.toNat_lt hz).mpr (Int.emod_lt_of_pos x hp))
  obtain ⟨d,hd,h⟩ := cert _ hi
  have hl := Int.natCast_dvd_natCast.mpr (hdiv d hd)
  have he := Int.ofNat_inj.mpr h
  rw [Int.natCast_emod,Int.natCast_emod,Int.toNat_of_nonneg hz,Int.emod_emod_of_dvd x hl] at he
  exact ⟨d,hd,he⟩

theorem replaceTwelve {A D : Finset ℕ}
    (hD : Valid D) (ha : 12 ∉ A) (hparent : Irred (insert 12 A))
    (compress : ∀ {N : Finset ℕ}, N ⊆ A ∪ D → Covers N → ¬ Covers (N ∩ A) →
       D ⊆ N ∧ ∃ a : ℕ → ℤ, ∀ x : ℤ, ¬ x ≡ 0 [ZMOD 12] →
        ∃ d ∈ N ∩ A, x ≡ a d [ZMOD (d : ℤ)])
    (hcov : Covers (A ∪ D)) : Irred (A ∪ D) := by
  refine ⟨?_,hcov,?_⟩
  · intro d hd
    rcases mem_union.mp hd with h | h
    · exact hparent.1 d (mem_insert_of_mem h)
    · exact hD d h
  · intro N hn hc
    have hna : 12 ∉ N ∩ A := fun h => ha (mem_inter.mp h).2
    have hproper : N ∩ A ⊂ insert 12 A := by
      exact ssubset_def.mpr ⟨fun _ h => mem_insert_of_mem (mem_inter.mp h).2,
        fun h => hna (h (mem_insert_self _ _))⟩
    obtain ⟨hd,a,ha'⟩ := compress hn.1 hc (hparent.2.2 _ hproper)
    have hnew : Covers (insert 12 (N ∩ A)) := by
      refine ⟨fun d => if d = 12 then 0 else a d, fun x => ?_⟩
      by_cases hz : x ≡ 0 [ZMOD 12]
      · exact ⟨12,mem_insert_self _ _,by simpa using hz⟩
      · obtain ⟨m,hm,hx⟩ := ha' x hz
        have hne : m ≠ 12 := fun e => hna (e ▸ hm)
        exact ⟨m,mem_insert_of_mem hm,by simpa only [if_neg hne] using hx⟩
    have hrev : insert 12 A ⊆ insert 12 (N ∩ A) := by
      by_contra hf
      exact hparent.2.2 _ (ssubset_def.mpr ⟨insert_subset_insert 12 inter_subset_right,hf⟩) hnew
    apply hn.2
    intro m hm
    rcases mem_union.mp hm with h | h
    · have he : m ≠ 12 := fun e => ha (e ▸ h)
      exact (mem_inter.mp ((mem_insert.mp (hrev (mem_insert_of_mem h))).resolve_left he)).1
    · exact hd h

theorem parentFive : Irred (insert 12 ({2,3,4,6} : Finset ℕ)) := by
  have he : insert 12 ({2,3,4,6} : Finset ℕ) = {2,3,4,6,12} := by decide
  rw [he]
  exact seed

theorem parentSix : Irred (insert 12 ({2,3,4,8,24} : Finset ℕ)) := by
  have he : insert 12 ({2,3,4,8,24} : Finset ℕ) = {2,3,4,8,12,24} := by decide
  rw [he]
  exact second_seed


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem witness7 : 36 ∈ Largest 7 := by
  refine ⟨{2,3,4,6} ∪ {9,18,36},?_,by decide,by decide⟩
  apply replaceTwelve (by simp [Valid]) (by decide) parentFive (compressThree (by decide))
  apply explicit_cover 36 (by decide) (fun d => match d with
    | 4 => 1
    | 6 => 1
    | 9 => 2
    | 18 => 5
    | 36 => 35
    | _ => 0) (by decide)
  decide +kernel

theorem upper7 : leastModulus 7 ≤ 36 := (exact_minimum 7 (by decide)).2 witness7
#print axioms upper7

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem witness8 : 36 ∈ Largest 8 := by
  refine ⟨{2,3,4,8,24} ∪ {9,18,36},?_,by decide,by decide⟩
  apply replaceTwelve (by simp [Valid]) (by decide) parentSix (compressThree (by decide))
  apply explicit_cover 72 (by decide) (fun d => match d with
    | 4 => 1
    | 8 => 3
    | 9 => 1
    | 18 => 7
    | 24 => 23
    | 36 => 31
    | _ => 0) (by decide)
  decide +kernel

theorem upper8 : leastModulus 8 ≤ 36 := (exact_minimum 8 (by decide)).2 witness8
#print axioms upper8

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem witness9 : 30 ∈ Largest 9 := by
  refine ⟨{2,3,4,6} ∪ {5,10,15,20,30},?_,by decide,by decide⟩
  apply replaceTwelve (by simp [Valid]) (by decide) parentFive (compressFive (by decide))
  apply explicit_cover 60 (by decide) (fun d => match d with
    | 4 => 1
    | 6 => 1
    | 10 => 1
    | 15 => 2
    | 20 => 3
    | 30 => 29
    | _ => 0) (by decide)
  decide +kernel

theorem upper9 : leastModulus 9 ≤ 30 := (exact_minimum 9 (by decide)).2 witness9
#print axioms upper9

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem witness10 : 30 ∈ Largest 10 := by
  refine ⟨{2,3,4,8,24} ∪ {5,10,15,20,30},?_,by decide,by decide⟩
  apply replaceTwelve (by simp [Valid]) (by decide) parentSix (compressFive (by decide))
  apply explicit_cover 120 (by decide) (fun d => match d with
    | 4 => 1
    | 8 => 3
    | 10 => 1
    | 15 => 2
    | 20 => 3
    | 24 => 7
    | 30 => 29
    | _ => 0) (by decide)
  decide +kernel

theorem upper10 : leastModulus 10 ≤ 30 := (exact_minimum 10 (by decide)).2 witness10
#print axioms upper10
end E1189
