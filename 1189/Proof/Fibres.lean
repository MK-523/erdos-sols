import Upper17

/-! # A common obstruction for the size 19–23 witnesses

Work over residues modulo 24. Four independent digits can be chosen
successively. A block of q classes must either control a complete
q-fibre or leave some choice available. Only the six multiples of
five have a spare class. Their contribution is at most three rows,
dropping to two if a class is omitted. -/
namespace E1189.FiveWays
open Finset Zones Seven
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

def E : Finset ℕ := {16,48}
def P : Finset ℕ := {2,3,4,6,8}
def bigSet := P ∪ {12,24} ∪ T ∪ E ∪ Z ∪ F

def mark (d q : ℕ) := if d = 35 then 1 else d/q

def live (D N : Finset ℕ) (a : ℕ → ℤ) (q x : ℕ) :=
  D.filter fun d => d ∈ N ∧ (x:ℤ) ≡ a d [ZMOD ((mark d q:ℕ):ℤ)]

def Rows (D N : Finset ℕ) (a : ℕ → ℤ) (q : ℕ) :=
  (range 24).filter fun x => q ≤ (live D N a q x).card

def Free (N : Finset ℕ) (a : ℕ → ℤ) (y : ℤ) :=
  ∀ d ∈ N, ¬ y ≡ a d [ZMOD (d:ℤ)]

theorem avoid {D N U : Finset ℕ} {a : ℕ → ℤ} {q L x : ℕ}
    (sep : ∀ d ∈ D, ∀ i ∈ range q, ∀ j ∈ range q, (i*L)%d = (j*L)%d → i=j)
    (div : ∀ d ∈ D, mark d q ∣ 24 ∧ mark d q ∣ d)
    (per : ∀ d ∈ U, d ∣ L) (l : 24 ∣ L)
    (hx : x ∈ range 24) (h : x ∉ Rows D N a q)
    (prev : ∃ y : ℤ, (x:ℤ) ≡ y [ZMOD 24] ∧ Free (N ∩ U) a y) :
    ∃ y : ℤ, (x:ℤ) ≡ y [ZMOD 24] ∧ Free (N ∩ (U ∪ D)) a y := by
  obtain ⟨y,hxy,hy⟩ := prev
  by_contra bad
  apply h
  refine mem_filter.mpr ⟨hx,?_⟩
  apply gridCount (L:=L) a y (fun d hd => sep d (mem_filter.mp hd).1)
  intro i
  have hi : (x:ℤ) ≡ y + ↑(i*L) [ZMOD 24] := hxy.trans (keep y l i)
  by_contra hn
  apply bad
  refine ⟨_,hi,fun d hd hit => ?_⟩
  obtain ⟨hdn,hd⟩ := mem_inter.mp hd
  rcases mem_union.mp hd with hu|hd
  · exact hy d (mem_inter.mpr ⟨hdn,hu⟩) ((keep y (per d hu) i).trans hit)
  · obtain ⟨da,db⟩ := div d hd
    apply hn
    refine ⟨d,mem_filter.mpr ⟨hd,hdn,?_⟩,hit⟩
    exact (hi.of_dvd (Int.natCast_dvd_natCast.mpr da)).trans
      (hit.of_dvd (Int.natCast_dvd_natCast.mpr db))

def Holes (N : Finset ℕ) (a : ℕ → ℤ) :=
  (range 24).filter fun x => ∀ d ∈ P, x%d ≠ valAt N a d

def oneClass (d : ℕ) (N : Finset ℕ) (a : ℕ → ℤ) :=
  (range 24).filter fun x => x%d = valAt N a d

theorem covered {N : Finset ℕ} (hN : N ⊆ bigSet) (a : ℕ → ℤ)
    (ha : ∀ z : ℤ, ∃ d ∈ N, z ≡ a d [ZMOD (d:ℤ)]) :
    Holes N a ⊆ oneClass 12 N a ∪ oneClass 24 N a ∪ Rows T N a 3 ∪
      Rows E N a 2 ∪ Rows F N a 5 ∪ Rows Z N a 7 := by
  intro x hx
  obtain ⟨hr,hb⟩ := mem_filter.mp hx
  by_contra hh
  simp only [mem_union,not_or] at hh
  obtain ⟨⟨⟨⟨⟨h12,h24⟩,ht⟩,he⟩,hf⟩,hz⟩ := hh
  have start : ∃ y : ℤ, (x:ℤ) ≡ y [ZMOD 24] ∧ Free (N ∩ (P ∪ {12,24})) a y := by
    refine ⟨x,Int.ModEq.refl _,fun d hd hit => ?_⟩
    obtain ⟨hn,hd⟩ := mem_inter.mp hd
    have heq : x%d = valAt N a d := by
      rw [valAt,if_pos hn]
      exact res_of_hit hit
    rcases mem_union.mp hd with h|h
    · exact hb d h heq
    · simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact h12 (mem_filter.mpr ⟨hr,heq⟩)
      · exact h24 (mem_filter.mpr ⟨hr,heq⟩)
  have a₁ := avoid (L:=1680) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) hr ht start
  have a₂ := avoid (L:=2520) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) hr he a₁
  have a₃ := avoid (L:=1008) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) hr hf a₂
  obtain ⟨y,_,hy⟩ := avoid (L:=720) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) hr hz a₃
  obtain ⟨d,hd,h⟩ := ha y
  have sub := hN hd
  unfold bigSet at sub
  rw [union_right_comm] at sub
  exact hy d (mem_inter.mpr ⟨hd,sub⟩) h

variable {N : Finset ℕ} {a : ℕ → ℤ}

theorem forced {q x : ℕ} {D : Finset ℕ} (hc : D.card = q) (hx : x ∈ Rows D N a q) :
    ∀ d ∈ D, d ∈ N ∧ x % mark d q = res a d (mark d q) := by
  have h : live D N a q x = D :=
    eq_of_subset_of_card_le (filter_subset _ _) (hc ▸ (mem_filter.mp hx).2)
  intro d hd
  have hh : d ∈ live D N a q x := h.symm ▸ hd
  exact ⟨(mem_filter.mp hh).2.1,res_of_hit (mem_filter.mp hh).2.2⟩

theorem rowBound {D : Finset ℕ} {q c : ℕ} (hc : D.card = q)
    (h : (Rows D N a q).card ≤ c) :
    (Rows D N a q).card ≤ if D ⊆ N then c else 0 := by
  split
  · assumption
  · rename_i hn
    by_contra hf
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.lt_of_not_ge hf)
    exact hn (fun d hd => (forced hc hx d hd).1)

theorem tBound (N : Finset ℕ) (a : ℕ → ℤ) :
    (Rows T N a 3).card ≤ if T ⊆ N then 2 else 0 := by
  apply rowBound (by decide)
  let r := res a 36 12
  have sub : Rows T N a 3 ⊆ {r,r+12} := by
    intro x hx
    have hl := mem_range.mp (mem_filter.mp hx).1
    have he : x%12 = r := (forced (by decide) hx 36 (by decide)).2
    simp only [mem_insert,mem_singleton]
    omega
  exact (card_le_card sub).trans (by
    have := card_insert_le r ({r+12} : Finset ℕ)
    rw [card_singleton] at this
    omega)

theorem oneBound {S : Finset ℕ} (h : ∀ x ∈ S, ∀ y ∈ S, x = y) : S.card ≤ 1 := by
  by_cases hp : S.Nonempty
  · obtain ⟨x,hx⟩ := hp
    have sub : S ⊆ {x} := fun y hy => mem_singleton.mpr (h y hy x hx)
    exact (card_le_card sub).trans (card_singleton _).le
  · simp [not_nonempty_iff_eq_empty.mp hp]

theorem eBound (N : Finset ℕ) (a : ℕ → ℤ) :
    (Rows E N a 2).card ≤ if E ⊆ N then 1 else 0 := by
  apply rowBound (by decide)
  have key (x : ℕ) (hx : x ∈ Rows E N a 2) : x = res a 48 24 := by
    have hl := mem_range.mp (mem_filter.mp hx).1
    have he : x%24 = res a 48 24 := (forced (by decide) hx 48 (by decide)).2
    omega
  exact oneBound (fun x hx y hy => (key x hx).trans (key y hy).symm)

theorem zBound (N : Finset ℕ) (a : ℕ → ℤ) :
    (Rows Z N a 7).card ≤ if Z ⊆ N then 1 else 0 := by
  apply rowBound (by decide)
  apply oneBound
  intro x hx y hy
  have xl := mem_range.mp (mem_filter.mp hx).1
  have yl := mem_range.mp (mem_filter.mp hy).1
  have h₁ : x%8 = y%8 := (forced (by decide) hx 56 (by decide)).2.trans
    (forced (by decide) hy 56 (by decide)).2.symm
  have h₂ : x%3 = y%3 := (forced (by decide) hx 21 (by decide)).2.trans
    (forced (by decide) hy 21 (by decide)).2.symm
  omega

theorem smallScore : ∀ e ∈ insert 0 F, ∀ u ∈ range 2, ∀ v ∈ range 4, ∀ w ∈ range 6,
    ((range 24).filter (fun x => 5 ≤ score e u v w x)).card ≤ if e = 0 then 3 else 2 := by
  decide +kernel

theorem fBound (h : Normal a) (zero : 0 ∉ N) :
    (Rows F N a 5).card ≤ if F ⊆ N then 3 else 2 := by
  have bound (e : ℕ) (he : e ∈ insert 0 F) (hn : e ∉ N) :
      (Rows F N a 5).card ≤ if e = 0 then 3 else 2 := by
    apply Nat.le_trans _ (smallScore e he _ (res_lt a 10 2 (by decide))
      _ (res_lt a 20 4 (by decide)) _ (res_lt a 30 6 (by decide)))
    apply card_le_card
    intro x hx
    have ha : live F N a 5 x ⊆ Active F N a 5 x := by
      intro d hd
      obtain ⟨hf,hdn,hit⟩ := mem_filter.mp hd
      have ne : d ≠ 35 := fun e => (by decide : 35 ∉ F) (e ▸ hf)
      rw [mark,if_neg ne] at hit
      exact mem_filter.mpr ⟨hf,hdn,hit⟩
    obtain ⟨hr,hl⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hr,hl.trans ((card_le_card ha).trans (scoreBound N a h.1 h.2 e hn x))⟩
  split
  · exact bound 0 (mem_insert_self _ _) zero
  · rename_i hh
    obtain ⟨d,hd,hnd⟩ := not_subset.mp hh
    have hn : d ≠ 0 := fun z => (by decide : 0 ∉ F) (z ▸ hd)
    simpa [hn] using bound d (mem_insert_of_mem hd) hnd

def capacity (N : Finset ℕ) :=
  (if 12 ∈ N then 2 else 0) + (if 24 ∈ N then 1 else 0) +
  (if T ⊆ N then 2 else 0) + (if E ⊆ N then 1 else 0) +
  (if F ⊆ N then 3 else 2) + (if Z ⊆ N then 1 else 0)

theorem simple (N : Finset ℕ) (a : ℕ → ℤ) (d c : ℕ)
    (h : ∀ r ∈ range (d+1), ((range 24).filter fun x => x%d = r).card ≤
      if r < d then c else 0) :
    (oneClass d N a).card ≤ if d ∈ N then c else 0 := by
  have hd : 0 < d := by
    by_contra hn
    have : d = 0 := by omega
    subst d
    have h0 := h 0 (by decide)
    simp at h0
  have hm := h _ (val_lt N a d (by omega))
  unfold oneClass
  refine hm.trans ?_
  split
  · rename_i hx
    split
    · exact le_rfl
    · rename_i he
      simp [valAt,he] at hx
  · exact Nat.zero_le _

theorem necessary (hN : N ⊆ bigSet) (hc : Covers N) :
    ∃ a, (Holes N a).card ≤ capacity N := by
  obtain ⟨a,hn,ha⟩ := normalized hc
  refine ⟨a,?_⟩
  have h₁ := simple N a 12 2 (by decide +kernel)
  have h₂ := simple N a 24 1 (by decide +kernel)
  have base := (card_union_le _ _).trans (Nat.add_le_add h₁ h₂)
  have b1 := (card_union_le _ _).trans (Nat.add_le_add base (tBound N a))
  have b2 := (card_union_le _ _).trans (Nat.add_le_add b1 (eBound N a))
  have b3 := (card_union_le _ _).trans (Nat.add_le_add b2
    (fBound (N:=N) hn (fun h => (by decide : 0 ∉ bigSet) (hN h))))
  have b4 := (card_union_le _ _).trans (Nat.add_le_add b3 (zBound N a))
  exact (card_le_card (covered hN a ha)).trans b4

def choices (N : Finset ℕ) (d : ℕ) : Finset ℕ :=
  if d ∈ N then range d else {d}

def unmet (i j r s t : ℕ) : Finset ℕ := (range 24).filter fun x =>
  x%2 ≠ i ∧ x%3 ≠ j ∧ x%4 ≠ r ∧ x%6 ≠ s ∧ x%8 ≠ t

def reject (N : Finset ℕ) : Prop :=
  ∀ i ∈ choices N 2, ∀ j ∈ choices N 3, ∀ r ∈ choices N 4,
  ∀ s ∈ choices N 6, ∀ t ∈ choices N 8, capacity N < (unmet i j r s t).card

instance (N : Finset ℕ) : Decidable (reject N) := by
  unfold reject
  infer_instance

theorem rejected (hs : N ⊆ bigSet) (h : reject N) : ¬ Covers N := by
  intro hc
  obtain ⟨a,ha⟩ := necessary hs hc
  have key (d : ℕ) (hd : 0 < d) : valAt N a d ∈ choices N d := by
    unfold valAt choices
    split
    · exact res_lt a d d hd
    · exact mem_singleton_self _
  have hl := h _ (key 2 (by decide)) _ (key 3 (by decide)) _ (key 4 (by decide))
    _ (key 6 (by decide)) _ (key 8 (by decide))
  apply (not_lt_of_ge ha)
  simpa [Holes,P,unmet] using hl

theorem verified (hs : N ⊆ bigSet) (hv : Valid N) (hc : Covers N)
    (hr : ∀ d ∈ N, reject (N.erase d)) : Irred N :=
  ⟨hv,hc,(deletion N).mpr (fun d hd => rejected (Subset.trans (erase_subset d N) hs) (hr d hd))⟩

end E1189.FiveWays
