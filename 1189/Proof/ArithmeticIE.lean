import ArithmeticIECount

/-! # Relating the arithmetic assignment count to integer coverage -/
namespace E1189.ArithmeticIE
open Finset
open scoped Classical
set_option maxHeartbeats 1900000
variable {L : ℕ} {A : Finset ℕ}

theorem no_miss {a : ↥A → ℕ} :
    missed L a = ∅ ↔ ∀ x ∈ range L, ∃ d : A, x % d.val = a d := by
  constructor
  · intro e x hx
    by_contra h
    have hit : x ∈ missed L a := mem_filter.mpr ⟨hx,fun d he => h ⟨d,he⟩⟩
    simp [e] at hit
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hr,hm⟩ := mem_filter.mp hx
    obtain ⟨d,hd⟩ := h x hr
    exact hm d hd

theorem success_iff (hL : 0 < L) (hA : Valid A) (hd : ∀ d ∈ A, d ∣ L) :
    (successful L A).Nonempty ↔ Covers A := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨hchoice,hmiss⟩ := mem_filter.mp ha
    have inRange := Fintype.mem_piFinset.mp hchoice
    refine ⟨fun d => if h : d ∈ A then (a ⟨d,h⟩ : ℤ) else 0,fun x => ?_⟩
    have pos : (0:ℤ) < L := by omega
    have hn := Int.emod_nonneg x pos.ne'
    have hl := Int.emod_lt_of_pos x pos
    obtain ⟨d,he⟩ := no_miss.mp hmiss (x % (L:ℤ)).toNat (mem_range.mpr (by omega))
    refine ⟨d.val,d.property,?_⟩
    have div : (d.val : ℤ) ∣ (L:ℤ) := Int.natCast_dvd_natCast.mpr (hd d.val d.property)
    have lt : a d < d.val := mem_range.mp (inRange d)
    have cast := congrArg (fun n : ℕ => (n : ℤ)) he
    rw [Int.natCast_emod,Int.toNat_of_nonneg hn,Int.emod_emod_of_dvd x div] at cast
    simp only [dif_pos d.property]
    change x % (d.val:ℤ) = (a d:ℤ) % (d.val:ℤ)
    rwa [← Int.natCast_emod,Nat.mod_eq_of_lt lt]
  · rintro ⟨a,ha⟩
    let b (d : A) := (a d.val % (d.val:ℤ)).toNat
    have pos (d : A) : (0:ℤ) < d.val := by have := hA _ d.property;omega
    refine ⟨b,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,no_miss.mpr ?_⟩⟩
    · intro d
      apply mem_range.mpr
      have := Int.emod_lt_of_pos (a d.val) (pos d)
      have := pos d
      unfold b;omega
    · intro x _
      obtain ⟨d,hd',hit⟩ := ha x
      refine ⟨⟨d,hd'⟩,?_⟩
      change (x:ℤ) % (d:ℤ) = a d % (d:ℤ) at hit
      rw [← Int.natCast_emod] at hit
      change x % d = (a d % (d:ℤ)).toNat
      omega

theorem T_pos (hL : 0 < L) (hA : Valid A) (hd : ∀ d ∈ A, d ∣ L) :
    0 < T L A ↔ Covers A := by
  rw [T_card hA,Nat.cast_pos,card_pos,success_iff hL hA hd]

theorem T_zero (hL : 0 < L) (hA : Valid A) (hd : ∀ d ∈ A, d ∣ L) :
    T L A = 0 ↔ ¬ Covers A := by
  rw [← T_pos hL hA hd]
  have := T_nonneg (L:=L) hA
  omega

#print axioms T_pos
#print axioms T_zero
end E1189.ArithmeticIE
