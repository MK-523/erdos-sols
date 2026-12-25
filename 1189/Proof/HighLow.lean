import Exact

/-! Lower bounds for sizes 15 and above using small proper subcovers. -/
namespace E1189.HighLow
open Finset

set_option maxHeartbeats 30000000
set_option maxRecDepth 60000

abbrev Assignment := List (ℕ × ℕ)
def mods (a : Assignment) := (a.map Prod.fst).toFinset

def good (L : ℕ) (a : Assignment) : Bool :=
  decide (0 < L) && a.all (fun t => decide (t.1 ∣ L)) &&
  (a.map Prod.fst).Nodup &&
  (List.range L).all (fun i => a.any fun t => i % t.1 == t.2 % t.1)

/-- A successful table check gives an actual system of congruences,
including for negative integers. -/
theorem cert {a : Assignment} {L : ℕ} (h : good L a = true) : Covers (mods a) := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨⟨hp, dv⟩, nd⟩, hits⟩ := h
  have unique : ∀ t ∈ a, ∀ u ∈ a, t.1 = u.1 → t.2 = u.2 := by
    intro t ht u hu eq
    have inj := List.inj_on_of_nodup_map nd
    exact congrArg Prod.snd (inj ht hu eq)
  have existsHit : ∀ d ∈ mods a, ∃ r, (d,r) ∈ a := by
    intro d hd
    obtain ⟨⟨u,v⟩, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨v, hu⟩
  choose! f hf using existsHit
  refine ⟨fun d => (f d : ℤ), fun x => ?_⟩
  have hL : 0 < (L : ℤ) := by omega
  have nonneg := Int.emod_nonneg x hL.ne'
  have small := Int.emod_lt_of_pos x hL
  obtain ⟨⟨d,r⟩, hd, e⟩ := hits (x % (L:ℤ)).toNat (by omega)
  have member : d ∈ mods a := List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hd,rfl⟩)
  have eq : f d = r := unique _ (hf d member) _ hd rfl
  have divides : (d : ℤ) ∣ L := Int.natCast_dvd_natCast.mpr (dv _ hd)
  refine ⟨d,member,?_⟩
  change x ≡ (f d : ℤ) [ZMOD (d : ℤ)]
  rw [eq]
  change (x % (L:ℤ)).toNat % d = r % d at e
  have e' := congrArg (fun n : ℕ => (n:ℤ)) e
  rw [Int.natCast_emod, Int.natCast_emod, Int.toNat_of_nonneg nonneg,
    Int.emod_emod_of_dvd x divides] at e'
  exact e'

def a1 : Assignment := [(2, 0), (3, 0), (4, 1), (6, 1), (12, 11)]
theorem c1 : Covers (mods a1) := cert (L := 12) (by decide +kernel)

def a2 : Assignment := [(2, 0), (4, 1), (8, 3), (9, 0), (16, 7), (18, 3), (24, 7), (36, 15), (48, 47)]
theorem c2 : Covers (mods a2) := cert (L := 144) (by decide +kernel)

def a3 : Assignment := [(2, 0), (4, 1), (5, 0), (8, 3), (10, 1), (15, 2), (20, 3), (24, 7), (30, 27), (40, 39)]
theorem c3 : Covers (mods a3) := cert (L := 120) (by decide +kernel)

def a4 : Assignment := [(2, 0), (3, 0), (6, 1), (8, 1), (12, 11), (24, 5)]
theorem c4 : Covers (mods a4) := cert (L := 24) (by decide +kernel)

def a5 : Assignment := [(3, 0), (4, 0), (6, 1), (8, 2), (9, 2), (12, 5), (16, 6), (18, 5), (24, 22), (36, 35), (48, 14)]
theorem c5 : Covers (mods a5) := cert (L := 144) (by decide +kernel)

def a6 : Assignment := [(2, 0), (3, 0), (5, 0), (6, 1), (9, 2), (10, 1), (15, 2), (18, 5), (30, 23), (45, 44)]
theorem c6 : Covers (mods a6) := cert (L := 90) (by decide +kernel)

def a7 : Assignment := [(2, 0), (4, 1), (5, 0), (9, 0), (10, 1), (12, 7), (15, 2), (18, 3), (20, 3), (30, 29), (36, 15)]
theorem c7 : Covers (mods a7) := cert (L := 180) (by decide +kernel)

def a8 : Assignment := [(3, 0), (4, 0), (5, 0), (6, 1), (8, 2), (10, 1), (12, 5), (15, 2), (16, 6), (20, 3), (24, 22), (30, 29), (48, 14)]
theorem c8 : Covers (mods a8) := cert (L := 240) (by decide +kernel)

def a9 : Assignment := [(3, 0), (4, 0), (5, 0), (6, 1), (8, 2), (9, 2), (10, 2), (12, 5), (15, 8), (18, 5), (20, 6), (30, 28), (36, 35), (40, 14)]
theorem c9 : Covers (mods a9) := cert (L := 360) (by decide +kernel)

def a10 : Assignment := [(2, 0), (5, 0), (8, 1), (9, 0), (10, 1), (12, 7), (15, 2), (16, 5), (18, 3), (20, 3), (24, 13), (30, 29), (36, 15), (40, 13), (48, 45)]
theorem c10 : Covers (mods a10) := cert (L := 720) (by decide +kernel)

def a11 : Assignment := [(3, 0), (4, 0), (5, 0), (6, 1), (9, 2), (10, 1), (12, 10), (15, 2), (18, 8), (20, 3), (24, 5), (30, 29), (36, 14), (40, 33)]
theorem c11 : Covers (mods a11) := cert (L := 360) (by decide +kernel)

def a12 : Assignment := [(3, 0), (4, 0), (5, 0), (6, 1), (8, 2), (9, 2), (10, 1), (15, 2), (16, 6), (18, 5), (24, 22), (30, 23), (45, 44), (48, 14)]
theorem c12 : Covers (mods a12) := cert (L := 720) (by decide +kernel)

def a13 : Assignment := [(3, 0), (4, 0), (5, 0), (6, 1), (8, 2), (9, 2), (10, 1), (12, 5), (15, 2), (18, 8), (20, 3), (24, 22), (30, 29), (36, 14)]
theorem c13 : Covers (mods a13) := cert (L := 360) (by decide +kernel)

def known : List (Finset ℕ) := [mods a1,mods a2,mods a3,mods a4,mods a5,mods a6,mods a7,mods a8,mods a9,mods a10,mods a11,mods a12,mods a13]
theorem known_covers : ∀ T ∈ known, Covers T := by
  simp only [known, List.mem_cons, List.not_mem_nil, or_false]
  intro T ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13

def blocked (S : Finset ℕ) : Bool := known.any (fun T => decide (T ⊂ S))

theorem blocked_out {S : Finset ℕ} (hr : Irred S) (hb : blocked S = true) : False := by
  obtain ⟨T, ht, sub⟩ := List.any_eq_true.mp hb
  exact hr.2.2 T (of_decide_eq_true sub) (known_covers T ht)

def u44 : Finset ℕ := {2,3,4,5,6,8,9,10,12,15,18,20,24,30,36,40}
def u47 : Finset ℕ := insert 45 u44
def u55 : Finset ℕ := insert 16 (insert 48 u47)

theorem p44 : pool 44 ⊆ u44 := by decide +kernel
theorem p47 : pool 47 ⊆ u47 := by decide +kernel
theorem p55 : pool 55 ⊆ u55 := by decide +kernel
theorem b44 : ∀ d ∈ u44, blocked (u44.erase d) = true := by decide +kernel
theorem b47 : ∀ d ∈ u47, blocked (u47.erase d) = true := by decide +kernel

theorem one_missing {S U : Finset ℕ} (h : S ⊆ U) (len : U.card = S.card + 1) :
    ∃ d ∈ U, S = U.erase d := by
  have sub : S ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨h, by intro eq; rw [eq] at len; omega⟩
  obtain ⟨d, hd, hn⟩ := exists_of_ssubset sub
  exact ⟨d,hd, eq_of_subset_of_card_le (subset_erase.mpr ⟨h,hn⟩)
    (by rw [card_erase_of_mem hd]; omega)⟩

theorem lower15 {v : ℕ} (h : v ∈ Largest 15) : 45 ≤ v := by
  obtain ⟨S, hs, hc, rfl⟩ := h
  by_contra small
  have sub := Subset.trans ((pool_spec hs).mpr (show S.sup id ≤ 44 by omega)) p44
  obtain ⟨d, hd, eq⟩ := one_missing sub (by rw [hc]; decide +kernel)
  exact blocked_out hs (by rw [eq]; exact b44 d hd)

theorem lower16 {v : ℕ} (h : v ∈ Largest 16) : 48 ≤ v := by
  obtain ⟨S, hs, hc, rfl⟩ := h
  by_contra small
  have sub := Subset.trans ((pool_spec hs).mpr (show S.sup id ≤ 47 by omega)) p47
  obtain ⟨d, hd, eq⟩ := one_missing sub (by rw [hc]; decide +kernel)
  exact blocked_out hs (by rw [eq]; exact b47 d hd)

#print axioms lower15
#print axioms lower16

theorem b55 : blocked u55 = true := by decide +kernel
theorem b55a : ∀ d ∈ u55, blocked (u55.erase d) = true := by decide +kernel
theorem b55b : ∀ d ∈ u55, ∀ e ∈ u55, d < e →
    (d = 2 ∧ e ∈ ({3,4,6} : Finset ℕ)) ∨ blocked ((u55.erase d).erase e) = true :=
  by decide +kernel

theorem exceptional {S : Finset ℕ} (hs : Irred S) (upper : S.sup id ≤ 55)
    (size : 17 ≤ S.card) : ∃ d ∈ ({3,4,6} : Finset ℕ), S = (u55.erase 2).erase d := by
  have sub := Subset.trans ((pool_spec hs).mpr upper) p55
  have len : u55.card = 19 := by decide +kernel
  have few := card_le_card sub
  by_cases full : S.card = 19
  · have eq := eq_of_subset_of_card_le sub (by omega)
    exact (blocked_out hs (by rw [eq]; exact b55)).elim
  by_cases one : S.card = 18
  · obtain ⟨d, hd, eq⟩ := one_missing sub (by omega)
    exact (blocked_out hs (by rw [eq]; exact b55a d hd)).elim
  have proper : S ⊂ u55 := Finset.ssubset_iff_subset_ne.mpr ⟨sub, by
    intro eq; rw [eq] at size one full; omega⟩
  obtain ⟨d, hd, no⟩ := exists_of_ssubset proper
  have len' := card_erase_of_mem hd
  obtain ⟨e,he,eq⟩ := one_missing (subset_erase.mpr ⟨sub,no⟩) (by omega)
  obtain ⟨ne, mem⟩ := mem_erase.mp he
  rcases lt_or_gt_of_ne ne with ed | de
  · rw [erase_right_comm] at eq
    rcases b55b e mem d hd ed with ⟨rfl, good⟩ | bad
    · exact ⟨d,good,eq⟩
    · exact (blocked_out hs (eq.symm ▸ bad)).elim
  · rcases b55b d hd e mem de with ⟨rfl, good⟩ | bad
    · exact ⟨e,good,eq⟩
    · exact (blocked_out hs (eq.symm ▸ bad)).elim

#print axioms exceptional
end E1189.HighLow
