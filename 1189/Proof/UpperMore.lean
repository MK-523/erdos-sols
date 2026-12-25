import Upper

namespace E1189
open Finset

def holes (t : ℕ) := (List.range 24).filter (fun x => x % 12 != 0 && x % 12 != t)

def noSmall (A : Finset ℕ) (t : ℕ) : Bool :=
  !fastFill (elems A) (holes t)

def smallCert (A : Finset ℕ) : Bool :=
  noSmall A 0 && (elems A).all (fun d => (List.range 12).all (noSmall (A.erase d)))


/-- An assignment that misses only the two designated residue classes
would fill all the indicated rows in one period of length 24. -/
theorem rejectSmall {A : Finset ℕ} (hv : Valid A) (t : ℤ)
    (hn : noSmall A (t % 12).toNat = true)
    (a : ℕ → ℤ)
    (hh : ∀ x : ℤ, ¬ x ≡ 0 [ZMOD 12] → ¬ x ≡ t [ZMOD 12] →
      ∃ d ∈ A, x ≡ a d [ZMOD (d : ℤ)]) : False := by
  have hf : fill (elems A) (holes (t % 12).toNat) = true := by
    apply (fill_spec _ _ (elems_nodup A) (fun d hd => hv d (mem_elems.mp hd))).mpr
    refine ⟨a,fun x hx => ?_⟩
    have hx' := (List.mem_filter.mp hx).2
    simp only [Bool.and_eq_true,bne_iff_ne] at hx'
    obtain ⟨d,hd,h⟩ := hh x (by unfold Int.ModEq; omega)
      (by unfold Int.ModEq; omega)
    exact ⟨d,mem_elems.mpr hd,h⟩
  simp only [noSmall,fast_eq,hf] at hn
  contradiction

theorem requireOutside {A T : Finset ℕ} (hv : Valid A) (hc : smallCert A = true)
    (hT : T ⊆ A) (a : ℕ → ℤ) :
    ∃ x : ℤ, ¬ x ≡ 0 [ZMOD 12] ∧ ∀ d ∈ T, ¬ x ≡ a d [ZMOD (d : ℤ)] := by
  by_contra h
  have h0 := (Bool.and_eq_true_iff.mp hc).1
  apply rejectSmall hv 0 (by simpa using h0) a
  intro x hx _
  by_contra bad
  exact h ⟨x,hx,fun d hd he => bad ⟨d,hT hd,he⟩⟩

theorem requireAll {A T : Finset ℕ} (hv : Valid A) (hc : smallCert A = true)
    (a : ℕ → ℤ) (y : ℤ) (hT : T ⊆ A)
    (hr : ∀ x : ℤ, ¬ x ≡ 0 [ZMOD 12] → ¬ x ≡ y [ZMOD 12] →
      ∃ d ∈ T, x ≡ a d [ZMOD (d : ℤ)]) : A ⊆ T := by
  intro d hd
  by_contra hbad
  have all := (Bool.and_eq_true_iff.mp hc).2
  have h1 := List.all_eq_true.mp all d (mem_elems.mpr hd)
  have h2 := List.all_eq_true.mp h1 (y%12).toNat (List.mem_range.mpr (by omega))
  apply rejectSmall (A:=A.erase d) (fun e he => hv e (mem_erase.mp he).2) y h2 a
  intro x hx hxy
  obtain ⟨e,he,hit⟩ := hr x hx hxy
  have hne : e ≠ d := fun eq => hbad (eq ▸ he)
  exact ⟨e, mem_erase.mpr ⟨hne,hT he⟩,hit⟩

/-- After the 5-block has been compressed, the multiples of 12 may be
left uncovered. Three translates spaced by 24 stay outside that exception.
They force all of 9,18,36 and a second possible missing class modulo 12. -/
theorem compressThreeMore {A N : Finset ℕ} (hA : ∀ d ∈ A, d ∣ 24)
    (hsub : N ⊆ A ∪ {9,18,36}) (a : ℕ → ℤ)
    (ha : ∀ x : ℤ, ¬ x ≡ 0 [ZMOD 12] → ∃ d ∈ N, x ≡ a d [ZMOD (d : ℤ)])
    (hn : ∃ x : ℤ, ¬ x ≡ 0 [ZMOD 12] ∧
      ∀ d ∈ N ∩ A, ¬ x ≡ a d [ZMOD (d : ℤ)]) :
    ({9,18,36} : Finset ℕ) ⊆ N ∧ ∃ y : ℤ, ∀ x : ℤ,
      ¬ x ≡ 0 [ZMOD 12] → ¬ x ≡ y [ZMOD 12] →
      ∃ d ∈ N ∩ A, x ≡ a d [ZMOD (d : ℤ)] := by
  let D : Finset ℕ := {9,18,36}
  let Miss := fun x : ℤ => ∀ d ∈ N ∩ A, ¬ x ≡ a d [ZMOD (d : ℤ)]
  obtain ⟨y,hy0,hy⟩ := hn
  have hsep : ∀ d ∈ D, ∀ i ∈ range 3, ∀ j ∈ range 3,
       (i * 24) % d = (j * 24) % d → i = j := by unfold D; decide +kernel
  have proj (x : ℤ) (hx0 : ¬ x ≡ 0 [ZMOD 12]) (hx : Miss x)
      (d : ℕ) (hd : d ∈ D) :
      d ∈ N ∧ ∃ i : ℕ, x + ↑(i * 24) ≡ a d [ZMOD (d : ℤ)] := by
    have hit (i : ℕ) : ∃ n ∈ D, n ∈ N ∧
        x + ↑(i * 24) ≡ a n [ZMOD (n : ℤ)] := by
      have hx' : ¬ x + ↑(i * 24) ≡ 0 [ZMOD 12] := by
        simp only [Int.ModEq,Nat.cast_mul,Nat.cast_ofNat] at hx0 ⊢
        omega
      obtain ⟨n,hnN,ht⟩ := ha (x + ↑(i * 24)) hx'
      rcases mem_union.mp (hsub hnN) with h | h
      · have hz : x ≡ x + ↑(i * 24) [ZMOD (n : ℤ)] := by
          rw [Int.modEq_iff_dvd,add_sub_cancel_left,Int.natCast_dvd_natCast]
          exact dvd_mul_of_dvd_right (hA n h) _
        exact (hx n (mem_inter.mpr ⟨hnN,h⟩) (hz.trans ht)).elim
      · exact ⟨n,h,hnN,ht⟩
    choose g hg hb using hit
    by_contra hbad
    have hne (i : ℕ) : g i ≠ d := by
      intro he
      exact hbad (he ▸ (show g i ∈ N ∧ ∃ t : ℕ,
           x + ↑(t * 24) ≡ a (g i) [ZMOD (g i : ℤ)] from
        ⟨(hb i).1,i,(hb i).2⟩))
    have maps : Set.MapsTo g (↑(range 3)) (↑(D.erase d)) :=
      fun i _ => mem_erase.mpr ⟨hne i,hg i⟩
    have hlt : (D.erase d).card < (range 3).card := by
      have hcard : D.card = 3 := by unfold D; decide
      rw [card_range, ← hcard]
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
  refine ⟨fun d hd => (proj y hy0 hy d hd).1,y,?_⟩
  intro x hx0 hne
  by_contra hf
  have hx : Miss x := fun d hd hh => hf ⟨d,hd,hh⟩
  obtain ⟨i,hi⟩ := (proj x hx0 hx 36 (by unfold D; decide)).2
  obtain ⟨j,hj⟩ := (proj y hy0 hy 36 (by unfold D; decide)).2
  have h36 := hi.trans hj.symm
  apply hne
  simp only [Int.ModEq,Nat.cast_mul,Nat.cast_ofNat] at h36 ⊢
  omega

theorem replaceBoth {A : Finset ℕ} (hv : Valid A) (hA : ∀ d ∈ A, d ∣ 24)
    (hc : smallCert A = true)
    (hcover : Covers (A ∪ {9,18,36} ∪ {5,10,15,20,30})) :
    Irred (A ∪ {9,18,36} ∪ {5,10,15,20,30}) := by
  let V := A ∪ ({9,18,36} : Finset ℕ)
  have hV : ∀ d ∈ V, d ∣ 72 := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact dvd_trans (hA d h) (by decide : 24 ∣ 72)
    · simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl <;> decide
  refine ⟨?_,hcover,?_⟩
  · intro d hd
    simp only [mem_union, mem_insert,mem_singleton] at hd
    rcases hd with (h|h)|h
    · exact hv d h
    · omega
    · omega
  intro N hn hN
  have hsub : N ∩ V ⊆ A ∪ {9,18,36} := inter_subset_right
  have hsub' : (N ∩ V) ∩ A ⊆ A := inter_subset_right
  have hbad : ¬ Covers (N ∩ V) := by
    intro h
    have hnone : ¬ Covers ((N ∩ V) ∩ A) := by
      rintro ⟨a,ha⟩
      obtain ⟨x,_,hx⟩ := requireOutside hv hc hsub' a
      obtain ⟨d,hd,hit⟩ := ha x
      exact hx d hd hit
    obtain ⟨_,a,ha⟩ := compressThree hA hsub h hnone
    obtain ⟨x,hx0,hx⟩ := requireOutside hv hc hsub' a
    obtain ⟨d,hd,hit⟩ := ha x hx0
    exact hx d hd hit
  obtain ⟨h5,a,ha⟩ := compressFive hV hn.1 hN hbad
  obtain ⟨h3,y,hy⟩ := compressThreeMore hA hsub a ha (requireOutside hv hc hsub' a)
  have hm := requireAll hv hc a y hsub' hy
  apply hn.2
  intro d hd
  rcases mem_union.mp hd with h | h
  · rcases mem_union.mp h with hh | hh
    · exact (mem_inter.mp (mem_inter.mp (hm hh)).1).1
    · exact (mem_inter.mp (h3 hh)).1
  · exact h5 h

/- These small certificates are evaluated by the kernel. -/
set_option maxHeartbeats 25000000
set_option maxRecDepth 30000
theorem c11 : smallCert {2,3,4} = true := by decide +kernel
theorem c12 : smallCert {2,4,8,24} = true := by decide +kernel
theorem c13 : smallCert {2,3,8,12,24} = true := by decide +kernel
theorem c14 : smallCert {3,4,6,8,12,24} = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem witness11 : 36 ∈ Largest 11 := by
  refine ⟨{2,3,4} ∪ {9,18,36} ∪ {5,10,15,20,30},?_,by decide,by decide⟩
  apply replaceBoth (by simp [Valid]) (by decide) c11
  apply explicit_cover 180 (by decide) (fun d => match d with
    | 4 => 1
    | 9 => 1
    | 10 => 1
    | 15 => 2
    | 18 => 7
    | 20 => 3
    | 30 => 29
    | 36 => 31
    | _ => 0) (by decide)
  decide +kernel

theorem upper11 : leastModulus 11 ≤ 36 := (exact_minimum 11 (by decide)).2 witness11
#print axioms upper11

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem witness12 : 36 ∈ Largest 12 := by
  refine ⟨{2,4,8,24} ∪ {9,18,36} ∪ {5,10,15,20,30},?_,by decide,by decide⟩
  apply replaceBoth (by simp [Valid]) (by decide) c12
  apply explicit_cover 360 (by decide) (fun d => match d with
    | 4 => 1
    | 8 => 3
    | 10 => 1
    | 15 => 2
    | 18 => 3
    | 20 => 3
    | 24 => 7
    | 30 => 29
    | 36 => 15
    | _ => 0) (by decide)
  decide +kernel

theorem upper12 : leastModulus 12 ≤ 36 := (exact_minimum 12 (by decide)).2 witness12
#print axioms upper12

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem witness13 : 36 ∈ Largest 13 := by
  refine ⟨{2,3,8,12,24} ∪ {9,18,36} ∪ {5,10,15,20,30},?_,by decide,by decide⟩
  apply replaceBoth (by simp [Valid]) (by decide) c13
  apply explicit_cover 360 (by decide) (fun d => match d with
    | 8 => 1
    | 9 => 1
    | 10 => 1
    | 12 => 11
    | 15 => 4
    | 18 => 7
    | 20 => 13
    | 24 => 5
    | 30 => 7
    | 36 => 31
    | _ => 0) (by decide)
  decide +kernel

theorem upper13 : leastModulus 13 ≤ 36 := (exact_minimum 13 (by decide)).2 witness13
#print axioms upper13

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem witness14 : 36 ∈ Largest 14 := by
  refine ⟨{3,4,6,8,12,24} ∪ {9,18,36} ∪ {5,10,15,20,30},?_,by decide,by decide⟩
  apply replaceBoth (by simp [Valid]) (by decide) c14
  apply explicit_cover 360 (by decide) (fun d => match d with
    | 6 => 1
    | 8 => 2
    | 9 => 2
    | 10 => 1
    | 12 => 5
    | 15 => 2
    | 18 => 8
    | 20 => 3
    | 24 => 22
    | 30 => 29
    | 36 => 14
    | _ => 0) (by decide)
  decide +kernel

theorem upper14 : leastModulus 14 ≤ 36 := (exact_minimum 14 (by decide)).2 witness14
#print axioms upper14
end E1189
