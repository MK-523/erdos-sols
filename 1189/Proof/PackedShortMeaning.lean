import PackedMeaning
import PackedShort

/-! # Meaning of bounded tuples and one deleted digit
The same arithmetic predicate governs all assignments, with or without a deleted label.
A fresh assignment is permitted for each deletion. -/
namespace E1189.Packed.Short
open Finset
set_option maxHeartbeats 1400000

def Wins (B : ℕ) {k : ℕ} (d : Fin k → ℕ) (skip : ℕ) :=
  ∃ a < B^k, ∀ x < 2^k, ∃ q < 2^k, ∃ i : Fin k, i.val ≠ skip ∧ d i*q + digit B a i.val = x

def Good (B k z D : ℕ) :=
  let d := fun i : Fin k => digit B D i.val
  (∀ i, 1 < d i ∧ d i + z < B) ∧ Function.Injective d ∧ Wins B d k ∧
    ∀ i : Fin k, ¬ Wins B d i.val

variable {B k z : ℕ}

theorem wins_iff (hb : 0 < B) (d : Fin k → ℕ) (v : ∀ i, 1 < d i ∧ d i < B)
    (inj : Function.Injective d) (skip : ℕ) :
    Wins B d skip ↔ Covers ((live k skip).image d) := by
  constructor
  · rintro ⟨a,_,cert⟩
    have valid : Valid ((live k skip).image d) := by
      intro u hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact (v i).1
    have sz : ((live k skip).image d).card ≤ k :=
      card_image_le.trans ((card_le_univ _).trans (Fintype.card_fin k).le)
    refine covers_short valid sz le_rfl
      (Function.extend d (fun i => digit B a i.val) (fun _ => 0)) ?_
    intro x hx
    obtain ⟨q,_,i,u,e⟩ := cert x hx
    exact ⟨d i,mem_image_of_mem d (mem_filter.mpr ⟨mem_univ _,u⟩),q,
      by rw [inj.extend_apply]; exact e⟩
  rintro ⟨f,hf⟩
  let w (i : Fin k) := (f (d i) % (d i : ℤ)).toNat
  have bound (i : Fin k) : w i < B := by
    have ⟨one,hi⟩ := v i
    have h := Int.emod_lt_of_pos (f (d i)) (show (0:ℤ) < d i by omega)
    unfold w
    omega
  obtain ⟨a,ha,eq⟩ := pack_digits hb w bound
  refine ⟨a,ha,fun x hx => ?_⟩
  obtain ⟨u,hu,hit⟩ := hf (x:ℤ)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  refine ⟨x / d i,(Nat.div_le_self x _).trans_lt hx,i,(mem_filter.mp hi).2,?_⟩
  have e : x % d i = w i := by
    unfold Int.ModEq at hit
    rw [←Int.natCast_emod] at hit
    unfold w
    rw [←hit,Int.toNat_natCast]
  rw [eq i,←e,Nat.div_add_mod]


theorem good_iff (hb : 0 < B) (D : ℕ) : Good B k z D ↔ Packed.Good B k z D := by
  unfold Good Packed.Good
  let d := fun i : Fin k => digit B D i.val
  apply and_congr_right
  intro hd
  apply and_congr_right
  intro inj
  have v (i : Fin k) : 1 < d i ∧ d i < B :=
    ⟨(hd i).1,lt_of_le_of_lt (Nat.le_add_right _ _) (hd i).2⟩
  have eq (j : ℕ) : Wins B d j ↔ Packed.Wins B d j :=
    (wins_iff hb d v inj j).trans (Packed.wins_iff hb d v inj j).symm
  exact and_congr (eq k) (forall_congr' (fun i => not_congr (eq i.val)))

theorem meaning (hb : 0 < B) (hk : 5 ≤ k) (hz : z < B) :
    (∃ D < B^k, Good B k z D) ↔ leastModulus k + z < B := by
  simp only [good_iff hb]
  exact Packed.meaning hb hk hz

#print axioms good_iff
#print axioms meaning
end E1189.Packed.Short
