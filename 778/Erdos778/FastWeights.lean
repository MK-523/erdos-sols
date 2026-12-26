import Erdos778.Bits
import Erdos778.Fork

/-! # Computing clique potentials on ten vertices

The mask list is shared across all calls. A live target visits exactly its
remaining set bits, in decreasing order. The descent computes the exponent
and the return updates the affected entries of the gain array. -/
namespace Erdos778.Bits
open Finset

/-- Remove the highest set bit. -/
@[inline] private def peel (m : ℕ) : ℕ := m % (1 <<< m.log2)

private theorem peel_lt {m : ℕ} (hm : m ≠ 0) : peel m < m := by
  have h : 2 ^ m.log2 ≤ m := le_of_not_gt (fun h =>
    (Nat.lt_irrefl _) ((Nat.log2_lt hm).mpr h))
  rw [peel, Nat.shiftLeft_eq, Nat.one_mul]
  exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) h

private theorem bit_peel {m : ℕ} (hm : m ≠ 0) (i : ℕ) :
    (peel m).testBit i = true ↔ i ≠ m.log2 ∧ m.testBit i = true := by
  rw [peel, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun h => ⟨ne_of_lt h.1, h.2⟩, ?_⟩
  rintro ⟨hne,ht⟩
  have hge : 2 ^ i ≤ m := le_of_not_gt (fun h =>
    Bool.false_ne_true ((Nat.testBit_lt_two_pow h).symm.trans ht))
  have hle : ¬ m.log2 < i := fun h => Nat.not_lt_of_ge hge ((Nat.log2_lt hm).mp h)
  exact ⟨by omega,ht⟩

private theorem bits_peel {m : ℕ} (hm : m ≠ 0) :
    indices (peel m) = (indices m).erase m.log2 := by
  ext i
  simp only [mem_indices, mem_erase, bit_peel hm]
  exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

private def sweep (m k : ℕ) (g : Array ℕ) : ℕ × Array ℕ :=
  if _h : m = 0 then (1 <<< k, g)
  else
    let p := sweep (peel m) (k-1) g
    (p.1,p.2.modify m.log2 (· + p.1))
termination_by m
decreasing_by exact peel_lt _h

private theorem sweep_spec {m : ℕ} (hm : m < 2^45) (k : ℕ) (g : Array ℕ) (hg : g.size = 45) :
    (sweep m k g).1 = 2 ^ (k - (indices m).card) ∧
    (sweep m k g).2.size = 45 ∧
    ∀ i : ℕ, i < 45 → (sweep m k g).2[i]? =
      some (g[i]?.getD 0 + if m.testBit i then (sweep m k g).1 else 0) := by
  induction m using Nat.strongRecOn generalizing k with
  | ind m ih =>
    rw [sweep]
    by_cases hz : m = 0
    · subst m
      simp only [dite_true]
      refine ⟨by simp [indices,Nat.shiftLeft_eq], hg, ?_⟩
      intro i hi
      have hij : i < g.size := hg.symm ▸ hi
      simp [Array.getElem?_eq_getElem hij]
    rw [dif_neg hz]
    obtain ⟨h1,h2,h3⟩ := ih (peel m) (peel_lt hz) ((peel_lt hz).trans hm) (k-1)
    have hj : m.log2 ∈ indices m :=
      mem_indices.mpr ⟨(Nat.log2_lt hz).mpr hm,Nat.testBit_log2 hz⟩
    refine ⟨?_,?_,?_⟩
    · rw [bits_peel hz, card_erase_of_mem hj] at h1
      have hc := card_pos.mpr (show (indices m).Nonempty from ⟨_,hj⟩)
      exact h1.trans (congrArg (fun z : ℕ => 2 ^ z) (by omega))
    · exact Array.size_modify.trans h2
    · intro i hi
      simp only [Array.getElem?_modify,h3 i hi,bit_peel hz]
      by_cases he : m.log2 = i
      · subst i
        simp [Nat.testBit_log2 hz]
      · simp [he,Ne.symm he]


/-- All static target masks are computed once. -/
def fiveMasks : List ℕ := (cliqueTargets 10 5).map mask

@[inline] private def freeMask (r b : ℕ) := full ^^^ (r ||| b)

@[inline] private def addTarget (b f : ℕ) (p : ℕ × Array ℕ) (t : ℕ) : ℕ × Array ℕ :=
  if t &&& b = 0 then
    let q := sweep (t &&& f) 10 p.2
    (p.1 + q.1, q.2)
  else p

/-- Total scaled red potential and an exposure at every free index. -/
def stats (r b : ℕ) : ℕ × Array ℕ :=
  fiveMasks.foldl (addTarget b (freeMask r b)) (0, Array.replicate 45 0)

/-- Maximum of the gain array. -/
def maxGain (g : Array ℕ) : ℕ := g.foldl max 0

private theorem free_bit {r b i : ℕ} (hi : i < 45) :
    (freeMask r b).testBit i = true ↔ cell i ∈ remaining (decode r) (decode b) := by
  rw [freeMask,Nat.testBit_xor,bit_full hi,Nat.testBit_or]
  rw [remaining,mem_sdiff,mem_union,mem_decode hi,mem_decode hi]
  rw [and_iff_right (cell_mem hi)]
  cases r.testBit i <;> cases b.testBit i <;> simp

private theorem live_iff {r b : ℕ} (hd : Disjoint (decode r) (decode b))
    {T : Finset (Edge 10)} (hT : T ⊆ boardEdges 10) :
    mask T &&& b = 0 ↔ T ⊆ decode r ∪ remaining (decode r) (decode b) := by
  constructor
  · intro h e he
    obtain ⟨i,hi,rfl⟩ := exists_cell (hT he)
    by_cases hr : cell i ∈ decode r
    · exact mem_union.mpr (Or.inl hr)
    have hb : cell i ∉ decode b := by
      intro hb
      have bit : (mask T &&& b).testBit i = true := by
        rw [Nat.testBit_and,(testBit_mask T hi).mpr he,(mem_decode hi).mp hb]
        rfl
      simp [h] at bit
    exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨cell_mem hi,fun hm =>
      (mem_union.mp hm).elim hr hb⟩))
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.zero_testBit]
    apply Bool.eq_false_iff.mpr
    intro hm
    rw [Bool.and_eq_true] at hm
    obtain ⟨ht,hb⟩ := hm
    obtain ⟨hi,he⟩ := (bit_mask_iff T i).mp ht
    have hb' := (mem_decode hi).mpr hb
    rcases mem_union.mp (h he) with hr | hf
    · exact disjoint_left.mp hd hr hb'
    · exact (mem_sdiff.mp hf).2 (mem_union.mpr (Or.inr hb'))

private theorem live_card (r b : ℕ) (T : Finset (Edge 10)) :
    (indices (mask T &&& freeMask r b)).card =
    (T ∩ remaining (decode r) (decode b)).card := by
  let a := indices (mask T &&& freeMask r b)
  have inj : Set.InjOn cell ↑a := by
    intro i hi j hj he
    exact cell_inj (mem_indices.mp hi).1 (mem_indices.mp hj).1 he
  have eq : a.image cell = T ∩ remaining (decode r) (decode b) := by
    ext e
    rw [mem_image,mem_inter]
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨hi,hu⟩ := mem_indices.mp hi
      rw [Nat.testBit_and,Bool.and_eq_true,testBit_mask _ hi,free_bit hi] at hu
      exact hu
    · rintro ⟨ht,hf⟩
      obtain ⟨i,hi,rfl⟩ := exists_cell (mem_sdiff.mp hf).1
      refine ⟨i,mem_indices.mpr ⟨hi,?_⟩,rfl⟩
      rw [Nat.testBit_and,Bool.and_eq_true,testBit_mask _ hi,free_bit hi]
      exact ⟨ht,hf⟩
  rw [← eq,card_image_of_injOn inj]

variable {r b : ℕ}
private abbrev available (r b : ℕ) := remaining (decode r) (decode b)

private theorem addTarget_spec (hd : Disjoint (decode r) (decode b))
    (T : Finset (Edge 10)) (hT : T ⊆ boardEdges 10)
    (p : ℕ × Array ℕ) (hp : p.2.size = 45) :
    let q := addTarget b (freeMask r b) p (mask T)
    q.1 = p.1 + targetWeight 10 (decode r) (available r b) T ∧ q.2.size = 45 ∧
    ∀ i : ℕ, i < 45 → cell i ∈ available r b →
    q.2[i]?.getD 0 = p.2[i]?.getD 0 +
      if cell i ∈ T then targetWeight 10 (decode r) (available r b) T else 0 := by
  by_cases h : mask T &&& b = 0
  · have sz : mask T &&& freeMask r b < 2^45 := Nat.and_le_left.trans_lt (mask_lt T)
    obtain ⟨hw,hs,hg⟩ := sweep_spec sz 10 p.2 hp
    have wt : (sweep (mask T &&& freeMask r b) 10 p.2).1 =
        targetWeight 10 (decode r) (available r b) T := by
      rw [hw,live_card,targetWeight,if_pos ((live_iff hd hT).mp h)]
    simp only [addTarget, if_pos h]
    refine ⟨congrArg (p.1 + ·) wt,hs,?_⟩
    intro i hi hf
    have hv := hg i hi
    rw [Nat.testBit_and,(free_bit hi).mpr hf,Bool.and_true,wt] at hv
    simp only [hv, Option.getD_some, testBit_mask T hi]
  · have wt : targetWeight 10 (decode r) (available r b) T = 0 :=
      if_neg (fun ht => h ((live_iff hd hT).mpr ht))
    simp only [addTarget,if_neg h,wt,Nat.add_zero,ite_self]
    exact ⟨True.intro,hp,fun _ _ _ => True.intro⟩

private theorem exp_cons (R S T : Finset (Edge 10)) (L : List (Finset (Edge 10)))
    (e : Edge 10) :
    exposure 10 R S (T :: L) e =
      (if e ∈ T then targetWeight 10 R S T else 0) + exposure 10 R S L e := by
  simp only [exposure,List.map_cons,List.sum_cons]
  rfl

private theorem fold_spec (hd : Disjoint (decode r) (decode b))
    (L : List (Finset (Edge 10))) (hL : ∀ T ∈ L, T ⊆ boardEdges 10)
    (p : ℕ × Array ℕ) (hp : p.2.size = 45) :
    let q := (L.map mask).foldl (addTarget b (freeMask r b)) p
    q.1 = p.1 + potential 10 (decode r) (available r b) L ∧ q.2.size = 45 ∧
    ∀ i : ℕ, i < 45 → cell i ∈ available r b →
      q.2[i]?.getD 0 = p.2[i]?.getD 0 + exposure 10 (decode r) (available r b) L (cell i) := by
  induction L generalizing p with
  | nil => simp [potential,exposure,hp]
  | cons T L ih =>
    obtain ⟨ht,hs,hg⟩ := addTarget_spec hd T (hL T (List.mem_cons_self ..)) p hp
    obtain ⟨ht',hs',hg'⟩ := ih (fun U hu => hL U (List.mem_cons_of_mem _ hu)) _ hs
    simp only [List.map_cons,List.foldl_cons]
    refine ⟨?_,hs',?_⟩
    · rw [ht',ht,Nat.add_assoc]
      simp only [potential,List.map_cons,List.sum_cons]
    · intro i hi hf
      rw [hg' i hi hf,hg i hi hf,exp_cons,Nat.add_assoc]

private theorem five_sub : ∀ T ∈ cliqueTargets 10 5, T ⊆ boardEdges 10 := by
  intro T hT e he
  obtain ⟨U,_,rfl⟩ := List.mem_map.mp hT
  obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp he
  rw [boardEdges,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,SimpleGraph.top_adj]
  exact (mem_offDiag.mp huv).2.2

private theorem stats_spec (hd : Disjoint (decode r) (decode b)) :
    (stats r b).1 = potential 10 (decode r) (available r b) (cliqueTargets 10 5) ∧
    (stats r b).2.size = 45 ∧
    ∀ i : ℕ, i < 45 → cell i ∈ available r b →
      (stats r b).2[i]?.getD 0 =
      exposure 10 (decode r) (available r b) (cliqueTargets 10 5) (cell i) := by
  obtain ⟨hw,hs,hg⟩ :=
    fold_spec hd (cliqueTargets 10 5) five_sub (0, Array.replicate 45 0) (by simp)
  refine ⟨?_,hs,?_⟩
  · exact hw.trans (Nat.zero_add _)
  · intro i hi hf
    exact (hg i hi hf).trans (by
      simp only [Array.getElem?_replicate, if_pos hi, Option.getD_some, Nat.zero_add])

theorem stats_potential (hd : Disjoint (decode r) (decode b)) :
    (stats r b).1 = potential 10 (decode r) (remaining (decode r) (decode b))
      (cliqueTargets 10 5) :=
  (stats_spec hd).1

theorem stats_size (hd : Disjoint (decode r) (decode b)) : (stats r b).2.size = 45 :=
  (stats_spec hd).2.1

theorem stats_exposure (hd : Disjoint (decode r) (decode b)) {i : ℕ} (hi : i < 45)
    (hf : cell i ∈ remaining (decode r) (decode b)) :
    (stats r b).2[i]?.getD 0 = exposure 10 (decode r) (remaining (decode r) (decode b))
      (cliqueTargets 10 5) (cell i) :=
  (stats_spec hd).2.2 i hi hf

private theorem fold_max_ge (l : List ℕ) (v x : ℕ) (hx : x ≤ v ∨ x ∈ l) :
    x ≤ l.foldl max v := by
  induction l generalizing v with
  | nil => simpa using hx
  | cons a l ih =>
    rw [List.foldl_cons]
    apply ih
    rcases hx with h | h
    · exact Or.inl (h.trans (le_max_left _ _))
    · rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inl (le_max_right _ _)
      · exact Or.inr h'

private theorem get_le_maxGain (g : Array ℕ) {i : ℕ} (hi : i < g.size) :
    g[i]?.getD 0 ≤ maxGain g := by
  rw [Array.getElem?_eq_getElem hi,maxGain,← Array.foldl_toList]
  exact fold_max_ge g.toList 0 g[i] (Or.inr (Array.mem_def.mp (Array.getElem_mem hi)))

theorem maxExposure_le_gain (hd : Disjoint (decode r) (decode b)) :
    maxExposure 10 (decode r) (remaining (decode r) (decode b)) (cliqueTargets 10 5) ≤
      maxGain (stats r b).2 := by
  apply Finset.sup_le_iff.mpr
  intro e he
  obtain ⟨i,hi,rfl⟩ := exists_cell (mem_sdiff.mp he).1
  rw [← stats_exposure hd hi he]
  exact get_le_maxGain _ (by rw [stats_size hd]; exact hi)

end Erdos778.Bits
