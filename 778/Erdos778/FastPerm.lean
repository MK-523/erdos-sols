import Erdos778.Bits

/-! # Relabeling the edges of the ten-vertex board

The input stores the image of vertex i in bits 4i through 4i+3.
Only the low 45 bits of a board mask are read. -/
namespace Erdos778.Bits
open Finset

@[inline] def vertexImage (p i : ℕ) : ℕ := ((p.toUInt64 >>> (4*i.toUInt64)) &&& 15).toNat

/-- The word operation reads exactly the indicated four bits, even for
an unbounded input mask. -/
theorem vertexImage_eq (p : ℕ) (i : Fin 10) :
    vertexImage p i = (p >>> (4*i.val)) &&& 15 := by
  have mul : ∀ j : Fin 10, (4*j.val.toUInt64).toNat = 4*j.val := by decide +kernel
  rw [vertexImage, UInt64.toNat_and, UInt64.toNat_shiftRight, mul,
    Nat.mod_eq_of_lt (show 4*i.val < 64 by omega), Nat.toUInt64_eq, UInt64.toNat_ofNat']
  change (((p % 2^64) >>> (4*i.val)) &&& (2^4-1)) = _
  apply Nat.eq_of_testBit_eq
  intro j
  change (((p % 2^64) >>> (4*i.val)) &&& (2^4-1) : ℕ).testBit j =
    ((p >>> (4*i.val)) &&& (2^4-1)).testBit j
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < 4
  · rw [decide_eq_true (show 4*i.val+j < 64 by omega), Bool.true_and]
  · simp [hj]

/-- Collect the images of the set bits below n, adding them to acc. -/
@[specialize] private def scatter (f : Nat → Nat) (m : UInt64) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | i+1, acc =>
    scatter f m i (if (1 &&& (m >>> i.toUInt64)).toNat != 0
      then acc ||| (1 <<< (f i).toUInt64) else acc)

private theorem test_flag (m i : ℕ) (hi : i < 64) :
    (((1 : UInt64) &&& (m.toUInt64 >>> i.toUInt64)).toNat != 0) = m.testBit i := by
  have h : i < 2^64 := by omega
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.toUInt64_eq,
    Nat.toUInt64_eq, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hi]
  change Nat.testBit (m % 2^64) i = _
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]

private theorem set_flag (i : ℕ) (hi : i < 64) :
    ((1 : UInt64) <<< i.toUInt64).toNat = 1 <<< i := by
  have h : i < 2^64 := by omega
  rw [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hi]
  change (1 <<< i : ℕ) % 2^64 = _
  rw [Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hi)]

private theorem scatter_spec (f : ℕ → ℕ) (m n : ℕ) (acc : UInt64) (j : ℕ)
    (hn : n ≤ 64) (hf : ∀ i < n, f i < 64) :
    (scatter f m.toUInt64 n acc).toNat.testBit j = true ↔
      acc.toNat.testBit j = true ∨ ∃ i < n, m.testBit i = true ∧ f i = j := by
  induction n generalizing acc with
  | zero => simp [scatter]
  | succ n ih =>
    have hf' : ∀ i < n, f i < 64 := fun i h => hf i (by omega)
    rw [scatter, test_flag m n (by omega), ih _ (by omega) hf']
    have split : (∃ i < n+1, m.testBit i = true ∧ f i = j) ↔
        (m.testBit n = true ∧ f n = j) ∨ ∃ i < n, m.testBit i = true ∧ f i = j := by
      constructor
      · rintro ⟨i,hi,h⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact Or.inr ⟨i,hlt,h⟩
        · exact Or.inl h
      · rintro (h | ⟨i,hi,h⟩)
        · exact ⟨n,by omega,h⟩
        · exact ⟨i,by omega,h⟩
    rw [split]
    have hbit : (1 <<< (f n) : ℕ).testBit j = true ↔ f n = j := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
    cases h : m.testBit n <;>
      simp only [Bool.false_eq_true, if_false, if_true, UInt64.toNat_or,
        set_flag (f n) (hf n (by omega)), Nat.testBit_or,
        Bool.or_eq_true, hbit, false_and, true_and, false_or, or_assoc]

/-- All ten image labels, with nothing outside 0 through 9. -/
def validPerm (p : ℕ) : Bool :=
  (scatter (vertexImage p) 1023 10 0).toNat == 1023

private theorem vertex_perm (p : ℕ) (hp : validPerm p = true) :
    ∃ π : Equiv.Perm (Fin 10), ∀ i : Fin 10, vertexImage p i = (π i).val := by
  have h : (scatter (vertexImage p) 1023 10 0).toNat = 1023 := by
    simpa only [validPerm, beq_iff_eq] using hp
  have ones (i : ℕ) : Nat.testBit 1023 i = true ↔ i < 10 := by
    change (2^10 - 1 : ℕ).testBit i = true ↔ _
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  have cover (j : ℕ) : j < 10 ↔ ∃ i < 10, vertexImage p i = j := by
    have hf (i : ℕ) (_ : i < 10) : vertexImage p i < 64 := by
      rw [vertexImage, UInt64.toNat_and]
      exact lt_of_le_of_lt Nat.and_le_right (by decide)
    have t := scatter_spec (vertexImage p) 1023 10 0 j (by decide) hf
    change (scatter (vertexImage p) 1023 10 0).toNat.testBit j = true ↔
      Nat.testBit 0 j = true ∨ _ at t
    rw [h] at t
    simp only [ones, Nat.zero_testBit, Bool.false_eq_true, false_or] at t
    exact t.trans ⟨fun ⟨i,hi,_,e⟩ => ⟨i,hi,e⟩,fun ⟨i,hi,e⟩ => ⟨i,hi,hi,e⟩⟩
  let f : Fin 10 → Fin 10 := fun i => ⟨vertexImage p i, (cover _).mpr ⟨i,i.isLt,rfl⟩⟩
  have hf : Function.Surjective f := by
    intro j
    obtain ⟨i,hi,he⟩ := (cover _).mp j.isLt
    exact ⟨⟨i,hi⟩, Fin.ext he⟩
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hf,hf⟩,fun _ => rfl⟩

@[inline] private def blockStart (j : ℕ) : ℕ := ((j.toUInt64 * (j.toUInt64-1)) >>> 1).toNat

@[inline] private def high (i : ℕ) : Fin 10 :=
  if i < 10 then
    if i < 3 then (if i = 0 then 1 else 2)
    else (if i < 6 then 3 else 4)
  else if i < 21 then (if i < 15 then 5 else 6)
  else if i < 28 then 7 else (if i < 36 then 8 else 9)

@[inline] private def low (i : ℕ) : Fin 10 :=
  ⟨(i - blockStart (high i).val) % 10, Nat.mod_lt _ (by decide)⟩

@[inline] private def address (x y : ℕ) : ℕ :=
  if x < y then blockStart y + x else blockStart x + y

set_option maxHeartbeats 1000000 in
private theorem unpack :
    ∀ i : Fin 45, low i ≠ high i ∧ cell i = s(low i, high i) := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem pack :
    ∀ x y : Fin 10, x ≠ y →
      address x y < 45 ∧ cell (address x y) = s(x,y) := by
  decide +kernel

@[inline] private def edgeImage (p i : ℕ) : ℕ :=
  address (vertexImage p (low i)) (vertexImage p (high i))

def relabel (p r : ℕ) : ℕ := (scatter (edgeImage p) r.toUInt64 45 0).toNat

theorem relabel_spec (p : ℕ) (hp : validPerm p = true) :
    ∃ π : Equiv.Perm (Fin 10), ∀ r, decode (relabel p r) = permute π (decode r) := by
  obtain ⟨π,hπ⟩ := vertex_perm p hp
  have he (i : ℕ) (hi : i < 45) :
      edgeImage p i < 45 ∧ cell (edgeImage p i) = Sym2.map (⇑π) (cell i) := by
    obtain ⟨hne,hcell⟩ := unpack ⟨i,hi⟩
    change cell i = s(low i,high i) at hcell
    rw [edgeImage, hπ, hπ, hcell, Sym2.map_mk]
    exact pack _ _ (π.injective.ne hne)
  refine ⟨π,fun r => ?_⟩
  rw [decode_eq_image, decode_eq_image]
  unfold permute
  rw [image_image]
  ext x
  have spec (j : ℕ) : (relabel p r).testBit j = true ↔
      Nat.testBit 0 j = true ∨ ∃ i < 45, r.testBit i = true ∧ edgeImage p i = j :=
    scatter_spec _ _ _ 0 j (by decide) (fun i hi => lt_trans (he i hi).1 (by decide))
  simp only [mem_image, mem_indices, spec, Nat.zero_testBit,
    Bool.false_eq_true, false_or, Function.comp_apply]
  constructor
  · rintro ⟨j,⟨_,i,hi,hs,rfl⟩,h⟩
    exact ⟨i,⟨hi,hs⟩,(he i hi).2.symm.trans h⟩
  · rintro ⟨i,⟨hi,hs⟩,h⟩
    exact ⟨_,⟨(he i hi).1,i,hi,hs,rfl⟩,(he i hi).2.trans h⟩

end Erdos778.Bits

