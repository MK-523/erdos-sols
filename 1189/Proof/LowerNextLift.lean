import Density

/-! # Avoiding digit slots above a fixed residue

At a prime p and digit a there are p−1 slots. Their target residues can be
arbitrary. For each slot we avoid a full residue modulo p^(a+1), while
fixing the initial residue modulo L.  No selected prime power divides L.
-/
noncomputable section
namespace E1189.Expanded
open Finset
open scoped Classical
set_option maxHeartbeats 1500000


abbrev Digit := ℕ × ℕ
abbrev Slot := Digit × ℕ

def radius (t : Digit) := t.1^(t.2+1)

def standard (s : Slot) : Prop := s.1.1.Prime ∧ s.2 < s.1.1-1

theorem different {p b L : ℕ} (hp : Nat.Prime p) (nondvd : ¬p^b ∣ L)
    {i j : ℕ} (lt : i < j) (small : j < p) {x : ℤ} :
    ¬(x + ↑(i*L) ≡ x + ↑(j*L) [ZMOD ((p^b:ℕ):ℤ)]) := by
  intro e
  have ee := e.sub (Int.ModEq.refl x)
  simp only [add_sub_cancel_left] at ee
  rw [Int.modEq_iff_dvd, ← Int.ofNat_sub (Nat.mul_le_mul_right L lt.le),
    Int.natCast_dvd_natCast,← Nat.sub_mul] at ee
  have nd : ¬p ∣ j-i := by
    intro dv
    have := Nat.le_of_dvd (show 0 < j-i by omega) dv
    omega
  exact nondvd (((hp.coprime_iff_not_dvd.mpr nd).pow_left b).dvd_of_dvd_mul_left ee)

theorem lift_step (s : Slot) (U : Finset Slot) (h : ∀ t ∈ U, standard t)
    (hs : s ∈ U) {L : ℕ} (nd : ¬radius s.1 ∣ L) (x : ℤ) (a : Slot → ℤ) :
    ∃ z : ℤ, x ≡ z [ZMOD (L:ℤ)] ∧
      ∀ t ∈ U, t.1 = s.1 → ¬z ≡ a t [ZMOD ((radius t.1):ℤ)] := by
  let z (i : ℕ) := x + ↑(i*L)
  have step (i : ℕ) : x ≡ z i [ZMOD (L:ℤ)] := by
    unfold z
    rw [Int.modEq_iff_dvd,add_sub_cancel_left,Int.natCast_dvd_natCast]
    exact dvd_mul_left L i
  by_contra! all
  have bad (i : ℕ) : ∃ n < s.1.1-1, z i ≡ a (s.1,n) [ZMOD (radius s.1 : ℤ)] := by
    obtain ⟨⟨p,n⟩,a1,a2,a3⟩ := all (z i) (step i)
    change p = s.1 at a2
    subst p
    exact ⟨n,(h _ a1).2,a3⟩
  choose g hg hits using bad
  have many : (range s.1.1).card ≤ (range (s.1.1-1)).card := by
    apply card_le_card_of_injOn g (fun i _ => mem_range.mpr (hg i))
    intro i hi j hj eq
    have c : z i ≡ z j [ZMOD (radius s.1 : ℤ)] := by
      have v := hits i
      rw [eq] at v
      exact v.trans (hits j).symm
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact (different (h s hs).1 nd lt (mem_range.mp hj) c).elim
    · rfl
    · exact (different (h s hs).1 nd gt (mem_range.mp hi) c.symm).elim
  rw [card_range,card_range] at many
  have := (h s hs).1.two_le
  omega

theorem divide_radius {s t : Slot} (hs : standard s) (ht : standard t)
    (max : t.1.2 ≤ s.1.2) (ne : t.1 ≠ s.1) : ¬radius s.1 ∣ radius t.1 := by
  intro dv
  have sq := dvd_trans (dvd_pow_self s.1.1 (Nat.succ_ne_zero s.1.2)) dv
  have same := (Nat.prime_dvd_prime_iff_eq hs.1 ht.1).mp (hs.1.dvd_of_dvd_pow sq)
  have pos := Nat.pow_pos ht.1.pos (n:=t.1.2+1)
  unfold radius at dv
  rw [same] at dv
  have ord := (Nat.pow_le_pow_iff_right ht.1.one_lt).mp (Nat.le_of_dvd pos dv)
  exact ne (Prod.ext same.symm (by omega))

theorem avoid (U : Finset Slot) (h : ∀ s ∈ U, standard s)
    {L : ℕ} (nd : ∀ s ∈ U, ¬radius s.1 ∣ L) (x : ℤ) (a : Slot → ℤ) :
    ∃ z : ℤ, x ≡ z [ZMOD (L:ℤ)] ∧
      ∀ s ∈ U, ¬z ≡ a s [ZMOD (radius s.1 : ℤ)] := by
  induction U using Finset.strongInductionOn
  · rename_i U ih
    rcases U.eq_empty_or_nonempty with rfl|hne
    · exact ⟨x, Int.ModEq.refl _, by simp⟩
    obtain ⟨s,hs,hm⟩ := exists_max_image U (fun t => t.1.2) hne
    let W := U.filter fun t => t.1 ≠ s.1
    have sub : W ⊂ U := by
      refine ssubset_def.mpr ⟨filter_subset _ _,fun rev => ?_⟩
      exact (mem_filter.mp (rev hs)).2 rfl
    obtain ⟨y,xy,ok⟩ := ih W sub (fun t ht => h t (sub.1 ht)) (fun t ht => nd t (sub.1 ht))
    let B := L :: elems (W.image fun t => radius t.1)
    have no : ¬radius s.1 ∣ period B := by
      apply power_period (h s hs).1
      intro d hd
      rcases List.mem_cons.mp hd with rfl|ht
      · exact nd s hs
      obtain ⟨t,wt,rfl⟩ := mem_image.mp (mem_elems.mp ht)
      exact divide_radius (h s hs) (h t (sub.1 wt)) (hm t (sub.1 wt)) (mem_filter.mp wt).2
    obtain ⟨z,yz,new⟩ := lift_step s U h hs no y a
    refine ⟨z,xy.trans (yz.of_dvd (Int.natCast_dvd_natCast.mpr
      (dvd_period (List.mem_cons.mpr (Or.inl rfl))))),?_⟩
    intro t ht
    by_cases eq : t.1 = s.1
    · exact new t ht eq
    have wt : t ∈ W := mem_filter.mpr ⟨ht,eq⟩
    have d : radius t.1 ∣ period B :=
      dvd_period (List.mem_cons.mpr (Or.inr (mem_elems.mpr (mem_image.mpr ⟨t,wt,rfl⟩))))
    exact fun bad => ok t wt ((yz.of_dvd (Int.natCast_dvd_natCast.mpr d)).trans bad)

#print axioms avoid

end E1189.Expanded
