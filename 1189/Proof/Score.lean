import Grid
namespace E1189.Zones
open Finset

def res (a : ℕ → ℤ) (d m : ℕ) := (a d % (m:ℤ)).toNat

theorem res_lt (a : ℕ → ℤ) (d m : ℕ) (hm : 0 < m) : res a d m ∈ range m := by
  have h : 0 < (m:ℤ) := by omega
  exact mem_range.mpr ((Int.toNat_lt (Int.emod_nonneg _ h.ne')).mpr (Int.emod_lt_of_pos _ h))

theorem res_of_hit {a : ℕ → ℤ} {x d m : ℕ}
    (h : (x:ℤ) ≡ a d [ZMOD (m:ℤ)]) : x%m = res a d m := by
  change (x:ℤ) % (m:ℤ) = a d % (m:ℤ) at h
  rw [← Int.natCast_emod] at h
  unfold res
  omega

theorem cardStep {P : ℕ → Prop} [DecidablePred P] (d : ℕ) (s : Finset ℕ)
    {Q : Prop} [Decidable Q] (h : P d → Q) :
    ((insert d s).filter P).card ≤ (s.filter P).card + if Q then 1 else 0 := by
  rw [filter_insert]
  split
  · rename_i h'
    rw [if_pos (h h')]
    exact card_insert_le _ _
  · omega

theorem scoreBound (N : Finset ℕ) (a : ℕ → ℤ)
    (h15 : res a 15 3 = 0) (h40 : res a 40 8 = 0)
    (e : ℕ) (he : e ∉ N) (x : ℕ) :
    (Active F N a 5 x).card ≤ score e (res a 10 2) (res a 20 4) (res a 30 6) x := by
  let P := fun d : ℕ => d ∈ N ∧ (x:ℤ) ≡ a d [ZMOD ((d/5:ℕ):ℤ)]
  have ok (d : ℕ) (h : P d) : e ≠ d ∧ x%(d/5) = res a d (d/5) :=
    ⟨fun eq => he (eq.symm ▸ h.1),res_of_hit h.2⟩
  have h₁ := cardStep (P:=P) 5 {10,15,20,30,40} (Q:=e ≠ 5) (fun h => (ok _ h).1)
  have h₂ := cardStep (P:=P) 10 {15,20,30,40}
    (Q:=e ≠ 10 ∧ x%2 = res a 10 2) (fun h => ok _ h)
  have h₃ := cardStep (P:=P) 15 {20,30,40}
    (Q:=e ≠ 15 ∧ x%3 = 0) (fun h =>
      ⟨(ok _ h).1, (show x%3 = res a 15 3 from (ok _ h).2).trans h15⟩)
  have h₄ := cardStep (P:=P) 20 {30,40}
    (Q:=e ≠ 20 ∧ x%4 = res a 20 4) (fun h => ok _ h)
  have h₅ := cardStep (P:=P) 30 {40}
    (Q:=e ≠ 30 ∧ x%6 = res a 30 6) (fun h => ok _ h)
  have h₆ := cardStep (P:=P) 40 ∅
    (Q:=e ≠ 40 ∧ x%8 = 0) (fun h =>
      ⟨(ok _ h).1, (show x%8 = res a 40 8 from (ok _ h).2).trans h40⟩)
  have hz : ((∅ : Finset ℕ).filter P).card = 0 := by simp
  change (F.filter P).card ≤ _
  unfold F score
  simp only [insert_empty_eq] at h₆
  omega

def valAt (N : Finset ℕ) (a : ℕ → ℤ) (d : ℕ) :=
  if d ∈ N then res a d d else d

theorem val_lt (N : Finset ℕ) (a : ℕ → ℤ) (d : ℕ) (hd : 0 < d) :
    valAt N a d ∈ range (d+1) := by
  have h := mem_range.mp (res_lt a d d hd)
  unfold valAt
  split <;> exact mem_range.mpr (by omega)

def baseGap (N : Finset ℕ) (a : ℕ → ℤ) :=
  gap (valAt N a 3) (valAt N a 4) (valAt N a 6) (valAt N a 8)

def missed (N : Finset ℕ) (a : ℕ → ℤ) :=
  (baseGap N a).erase (valAt N a 24)

theorem missed_nohit {N : Finset ℕ} {a : ℕ → ℤ} {x : ℕ} (hx : x ∈ missed N a) :
    ∀ d ∈ N, d ∈ insert 24 B → ¬ (x:ℤ) ≡ a d [ZMOD (d:ℤ)] := by
  obtain ⟨h0,h⟩ := mem_erase.mp hx
  obtain ⟨hx24,h3,h4,h6,h8⟩ := mem_filter.mp h
  have he : x%24 = x := Nat.mod_eq_of_lt (mem_range.mp hx24)
  intro d hd hb hit
  have hy : x % d = valAt N a d := by rw [valAt, if_pos hd]; exact res_of_hit hit
  simp only [B,mem_insert,mem_singleton] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl <;> first | contradiction | exact h0 (he.symm.trans hy)

theorem missed_small {N : Finset ℕ} {a : ℕ → ℤ}
    (h : (missed N a).card ≤ 5) :
    (missed N a).card = 5 ∧ insert 24 B ⊆ N ∧ narrow (missed N a) = true := by
  have hm : (baseGap N a).card ≤ 6 := by
    let g := baseGap N a
    have h1 : g ⊆ insert (valAt N a 24) (missed N a) := by
      intro i hi
      by_cases hh : i = valAt N a 24
      · exact mem_insert.mpr (.inl hh)
      · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨hh,hi⟩))
    exact (card_le_card h1).trans ((card_insert_le _ _).trans (by omega))
  obtain ⟨hc,h3,h4,h6,h8,hn⟩ := certB _ (val_lt N a 3 (by decide))
    _ (val_lt N a 4 (by decide)) _ (val_lt N a 6 (by decide)) _ (val_lt N a 8 (by decide)) hm
  change (baseGap N a).card = 6 at hc
  have hmem : valAt N a 24 ∈ baseGap N a := by
    by_contra hh
    rw [missed,erase_eq_of_notMem hh] at h
    omega
  have hne : valAt N a 24 < 24 := mem_range.mp (mem_filter.mp hmem).1
  refine ⟨by rw [missed,card_erase_of_mem hmem,hc], ?_, ?_⟩
  · have hv (d : ℕ) (h : valAt N a d < d) : d ∈ N := by
      by_contra hbad
      simp [valAt,hbad] at h
    intro d hd
    simp only [B,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl
    · exact hv _ hne
    · exact hv _ h3
    · exact hv _ h4
    · exact hv _ h6
    · exact hv _ h8
  · change narrow (baseGap N a) = true at hn
    rw [narrow,decide_eq_true_eq] at hn ⊢
    apply le_trans _ hn
    apply card_le_card
    intro r hr
    obtain ⟨hrr,hr'⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨hrr,hr'.trans (card_le_card ?_)⟩
    intro x hx
    obtain ⟨hx',he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_erase.mp hx').2,he⟩
end E1189.Zones
