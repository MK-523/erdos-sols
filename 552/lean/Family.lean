import Color
import Incidence
import Endpoint

namespace E552.Gap
open Incidence

variable {K : Type}

def grid (A B : List K) : List (K × K) :=
  A.flatMap (fun x => B.map fun y => (x,y))

theorem in_grid (p : K × K) (A B : List K) : p ∈ grid A B ↔ p.1 ∈ A ∧ p.2 ∈ B := by
  cases p
  simp [grid]

theorem grid_length (A B : List K) : (grid A B).length = A.length * B.length := by
  induction A with
  | nil => simp [grid]
  | cons x A ih =>
    change ((B.map fun y => (x,y)) ++ grid A B).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem grid_nodup (A B : List K) (an : A.Nodup) (bn : B.Nodup) :
    (grid A B).Nodup := by
  induction A with
  | nil => simp [grid]
  | cons x A ih =>
    change ((B.map fun y => (x,y)) ++ grid A B).Nodup
    obtain ⟨h,n⟩ := List.nodup_cons.mp an
    refine List.nodup_append.mpr ⟨?_,ih n,?_⟩
    · exact List.pairwise_map.mpr (List.Pairwise.imp
        (fun {a b} ne eq => ne (congrArg Prod.snd eq)) bn)
    · intro p hp q hq eq
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hp
      subst q
      exact h ((in_grid _ _ _).mp hq).1

variable [CharTwoField K]

/-- A field with its distinct elements enumerated. -/
structure Elements (K : Type) (q : Nat) where
  elems : List K
  count : elems.length = q
  nd : elems.Nodup
  all : ∀ t : K, t ∈ elems

theorem field_lower {q k c d : Nat} (F : Elements K q)
    (order : q*d + c^2 = k^2+d) (big : d+1 ≤ q ∧ (c = 0 ∨ d+2 ≤ q)) (cap : c^2 ≤ q) :
    ¬ Forces (k^2+d) (k^2) := by
  classical
  let A := F.elems
  have len : A.length = q := F.count
  have nd : A.Nodup := F.nd
  let B := if c = 0 then (A.erase 0) else (A.erase 0).erase 1
  have bn : B.Nodup := by
    dsimp [B]
    split
    · exact nd.erase 0
    · exact (nd.erase 0).erase 1
  have no1 : c ≠ 0 → (1 : K) ∉ B := by
    intro hc
    dsimp [B]
    rw [if_neg hc]
    exact (nd.erase 0).not_mem_erase
  have no0 : (0 : K) ∉ B := by
    dsimp [B]
    split
    · exact nd.not_mem_erase
    · exact fun h => nd.not_mem_erase (List.mem_of_mem_erase h)
  have blen : d ≤ B.length := by
    have hx : (1 : K) ∈ A.erase 0 :=
      (List.mem_erase_of_ne CharTwoField.zero_ne_one.symm).mpr (F.all 1)
    have h0 := List.length_erase_of_mem (show (0 : K) ∈ A from F.all 0)
    have h1 := List.length_erase_of_mem hx
    dsimp [B]
    split <;> omega
  let D := B.take d
  let S := A.take (c^2)
  have ds : D.Nodup := bn.take
  have ss : S.Nodup := nd.take
  have dl : D.length = d := by
    rw [show D = B.take d by rfl, List.length_take]
    omega
  have sl : S.length = c^2 := by
    rw [show S = A.take (c^2) by rfl, List.length_take]
    omega
  let L := grid A D ++ grid S [1]
  have nl : L.Nodup := by
    refine List.nodup_append.mpr
      ⟨grid_nodup _ _ nd ds,grid_nodup _ _ ss (by simp),?_⟩
    intro p hp r hr e
    subst r
    have a := ((in_grid _ _ _).mp hp).2
    have b := List.mem_singleton.mp ((in_grid _ _ _).mp hr).2
    rw [b] at a
    have ps := ((in_grid _ _ _).mp hr).1
    have pos := List.length_pos_of_mem ps
    have hc : c ≠ 0 := by
      intro eq
      rw [sl,eq] at pos
      exact (by decide : ¬ 0 < (0:Nat)^2) pos
    exact no1 hc (List.mem_of_mem_take a)
  have ll : L.length = k^2+d := by
    dsimp [L]
    rw [List.length_append,grid_length,grid_length,len,dl,sl]
    simpa using order
  refine realize L (0,0) R (k^2) d ll nl
    (fun x _ => irrefl x) (fun _ _ _ _ => symm)
    (fun _ _ _ _ ne _ _ _ _ => common_unique ne) ?_
  intro p hp
  have hy : p.2 ≠ 0 := by
    rcases List.mem_append.mp hp with h | h
    · have b := List.mem_of_mem_take ((in_grid _ _ _).mp h).2
      intro eq
      rw [eq] at b
      exact no0 b
    · rw [List.mem_singleton.mp ((in_grid _ _ _).mp h).2]
      exact CharTwoField.zero_ne_one.symm
  refine ⟨D.map (fun t => (rowX p.1 p.2 t,t)),?_,by rw [List.length_map,dl],?_⟩
  · exact List.pairwise_map.mpr (List.Pairwise.imp
      (fun {a b} ne eq => ne (congrArg Prod.snd eq)) ds)
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact ⟨List.mem_append.mpr (Or.inl ((in_grid _ _ _).mpr ⟨F.all _,hv⟩)),
      row_hit _ _ _ hy⟩
end E552.Gap
