import PackedTuple

/-! # Meaning of bounded tuples and one deleted digit
The same arithmetic predicate governs all assignments, with or without a deleted label.
A fresh assignment is permitted for each deletion. -/
namespace E1189.Packed
open Finset
set_option maxHeartbeats 1400000

def Wins (B : ℕ) {k : ℕ} (d : Fin k → ℕ) (skip : ℕ) :=
  ∃ a < B^k, ∀ x < B^k, ∃ q < B^k, ∃ i : Fin k, i.val ≠ skip ∧ d i*q + digit B a i.val = x

def Good (B k z D : ℕ) :=
  let d := fun i : Fin k => digit B D i.val
  (∀ i, 1 < d i ∧ d i + z < B) ∧ Function.Injective d ∧ Wins B d k ∧
    ∀ i : Fin k, ¬ Wins B d i.val

variable {B k z : ℕ}

def live (k skip : ℕ) := (univ : Finset (Fin k)).filter fun i => i.val ≠ skip

theorem all_live : live k k = univ := by
  ext i
  simp [live,i.isLt.ne]

theorem live_at (i : Fin k) : live k i.val = univ.erase i := by
  ext j
  simp [live,Fin.ext_iff]

theorem wins_iff (hb : 0 < B) (d : Fin k → ℕ) (v : ∀ i, 1 < d i ∧ d i < B)
    (inj : Function.Injective d) (skip : ℕ) :
    Wins B d skip ↔ Covers ((live k skip).image d) := by
  constructor
  · rintro ⟨a,_,cert⟩
    have valid : Valid ((live k skip).image d) := by
      intro u hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact (v i).1
    have small : ∀ u ∈ (live k skip).image d, u < B := by
      intro u hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact (v i).2
    have sz : ((live k skip).image d).card ≤ k :=
      card_image_le.trans ((card_le_univ _).trans (Fintype.card_fin k).le)
    refine covers_window hb valid small sz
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

theorem irreducible_iff (hb : 0 < B) (d : Fin k → ℕ) (v : ∀ i, 1 < d i ∧ d i < B)
    (inj : Function.Injective d) :
    Irred (univ.image d) ↔ Wins B d k ∧ ∀ i : Fin k, ¬ Wins B d i.val := by
  have valid : Valid (univ.image d) := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact (v i).1
  rw [Irred,deletion,wins_iff hb d v inj k,all_live,and_iff_right valid]
  apply and_congr_right
  intro _
  constructor
  · intro h i
    rw [wins_iff hb d v inj,live_at,image_erase inj]
    exact h _ (mem_image_of_mem d (mem_univ i))
  intro h u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  rw [←image_erase inj,←live_at,←wins_iff hb d v inj]
  exact h i

theorem meaning (hb : 0 < B) (hk : 5 ≤ k) (hz : z < B) :
    (∃ D < B^k, Good B k z D) ↔ leastModulus k + z < B := by
  have min := exact_minimum k hk
  constructor
  · rintro ⟨D,_,bound,inj,ok,loss⟩
    let d (i : Fin k) := digit B D i.val
    have v (i : Fin k) : 1 < d i ∧ d i < B :=
      ⟨(bound i).1,lt_of_le_of_lt (Nat.le_add_right _ _) (bound i).2⟩
    have irr := (irreducible_iff hb d v inj).mpr ⟨ok,loss⟩
    have card : (univ.image d).card = k := by
      rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    have le := min.2 (show (univ.image d).sup id ∈ Largest k from ⟨_,irr,card,rfl⟩)
    have upper : (univ.image d).sup id < B-z := by
      apply (Finset.sup_lt_iff (Nat.sub_pos_of_lt hz)).mpr
      intro u hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      have h : d i + z < B := (bound i).2
      exact (Nat.lt_sub_iff_add_lt).mpr h
    omega
  intro h
  obtain ⟨S,hs,card,top⟩ := min.1
  let d : Fin k → ℕ := S.orderEmbOfFin card
  have inj : Function.Injective d := (S.orderEmbOfFin card).injective
  have mem (i : Fin k) : d i ∈ S := orderEmbOfFin_mem S card i
  have im : univ.image d = S := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact mem i
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,card]
  have bound (i : Fin k) : 1 < d i ∧ d i + z < B := by
    have le : d i ≤ S.sup id := le_sup (f:=id) (mem i)
    exact ⟨hs.1 _ (mem i),by omega⟩
  have v (i : Fin k) : 1 < d i ∧ d i < B :=
    ⟨(bound i).1,lt_of_le_of_lt (Nat.le_add_right _ _) (bound i).2⟩
  obtain ⟨D,hD,eq⟩ := pack_digits hb d (fun i => (v i).2)
  refine ⟨D,hD,?_⟩
  have vec : (fun i : Fin k => digit B D i.val) = d := funext eq
  unfold Good
  rw [vec]
  exact ⟨bound,inj,(irreducible_iff hb d v inj).mp (im.symm ▸ hs)⟩

#print axioms wins_iff
#print axioms meaning
end E1189.Packed
