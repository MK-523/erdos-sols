import PackedFamily
import FirstGap

/-! Remove multiplicity locally. For a sampled code, the only codes compared
with it are made from the at most n moduli it supplies. -/
noncomputable section
namespace E1189.Sampling
open Finset PackedFamily

abbrev M (n : ℕ) := (raw n).card
abbrev Index (n : ℕ) := Fin (M n) ≃ ↥(raw n)

variable {n : ℕ}

def read (b : Index n) (i : ℕ) : Finset ℕ :=
  if hi : i < M n then decode (b ⟨i,hi⟩).val else ∅

def localCodes (n : ℕ) (S : Finset ℕ) :=
  ((schedules n) ×ˢ (Fintype.piFinset (fun _ : Fin n => S))).filter fun c =>
    (∀ i, c.2 i ∈ choices n c.1 i) ∧ decode c = S

theorem local_iff {S : Finset ℕ} {c : List Short.Ax × (Fin n → ℕ)} :
    c ∈ localCodes n S ↔ c ∈ raw n ∧ decode c = S := by
  simp only [localCodes,mem_filter,mem_product,mem_raw,Fintype.mem_piFinset]
  constructor
  · exact fun h => ⟨⟨h.1.1,h.2.1⟩,h.2.2⟩
  rintro ⟨⟨hx,hy⟩,rfl⟩
  exact ⟨⟨hx,fun i => mem_image_of_mem _ (mem_univ i)⟩,hy,rfl⟩

def ranks (b : Index n) (S : Finset ℕ) : Finset ℕ :=
  (localCodes n S).attach.image fun c =>
    (b.symm ⟨c.val,(local_iff.mp c.property).1⟩).val

theorem ranks_iff {b : Index n} {S : Finset ℕ} {i : ℕ} :
    i ∈ ranks b S ↔ i < M n ∧ read b i = S := by
  constructor
  · rintro h
    obtain ⟨c,_,rfl⟩ := mem_image.mp h
    refine ⟨(b.symm _).isLt,?_⟩
    simp only [read,dif_pos (b.symm _).isLt,Fin.eta,Equiv.apply_symm_apply]
    exact (local_iff.mp c.property).2
  rintro ⟨hi,rfl⟩
  let y := b ⟨i,hi⟩
  have hy : y.val ∈ localCodes n (read b i) :=
    local_iff.mpr ⟨y.property,by simp only [read,dif_pos hi,y]⟩
  refine mem_image.mpr ⟨⟨y.val,hy⟩,mem_attach _ _,?_⟩
  change (b.symm (b ⟨i,hi⟩)).val = i
  rw [Equiv.symm_apply_apply]

def accepts (b : Index n) (i : ℕ) : Prop :=
  let S := read b i
  S.card = n ∧ (∀ j ∈ ranks b S, i ≤ j) ∧ FirstGap.test S = true

instance (b : Index n) : DecidablePred (accepts b) := fun i => by
  unfold accepts
  infer_instance

def targets (b : Index n) := (range (M n)).filter (accepts b)

theorem targets_sub (b : Index n) : targets b ⊆ range (M n) := filter_subset _ _

theorem read_valid (b : Index n) {i : ℕ} (hi : i < M n) : Valid (read b i) := by
  rw [read,dif_pos hi]
  exact PackedFamily.valid (b ⟨i,hi⟩).property

theorem targets_card (b : Index n) : (targets b).card = Results.I n := by
  have e : {S : Finset ℕ | Irred S ∧ S.card = n} =
      ↑((targets b).image (read b)) := by
    ext S
    rw [Set.mem_ofPred_eq,mem_coe,mem_image]
    constructor
    · rintro ⟨h,hc⟩
      obtain ⟨c,hm,rfl⟩ := PackedFamily.mem h hc
      let i := b.symm ⟨c,hm⟩
      have hi : i.val ∈ ranks b (decode c) := by
        apply ranks_iff.mpr
        refine ⟨i.isLt,?_⟩
        rw [read,dif_pos i.isLt]
        simp only [Fin.eta,i,Equiv.apply_symm_apply]
      have hr : (ranks b (decode c)).Nonempty := ⟨_,hi⟩
      have hh := ranks_iff.mp (min'_mem _ hr)
      refine ⟨_,mem_filter.mpr ⟨mem_range.mpr hh.1,?_⟩,hh.2⟩
      simp only [accepts,hh.2]
      exact ⟨hc,fun j hj => min'_le _ _ hj,(FirstGap.test_spec h.1).mpr h⟩
    rintro ⟨i,hi,rfl⟩
    obtain ⟨hi,hc,_,hf⟩ := mem_filter.mp hi
    exact ⟨(FirstGap.test_spec (read_valid b (mem_range.mp hi))).mp hf,hc⟩
  rw [Results.I,e,Set.ncard_coe_finset,card_image_of_injOn]
  intro i hi j hj h
  obtain ⟨mi,_,li,_⟩ := mem_filter.mp hi
  obtain ⟨mj,_,lj,_⟩ := mem_filter.mp hj
  exact le_antisymm (li j (ranks_iff.mpr ⟨mem_range.mp mj,h.symm⟩))
                    (lj i (ranks_iff.mpr ⟨mem_range.mp mi,h⟩))

theorem targets_pos (b : Index n) (hn : 10 ≤ n) : 0 < (targets b).card := by
  rw [targets_card,Results.original]
  exact Short.total_pos (by omega)

theorem raw_pos (b : Index n) (hn : 10 ≤ n) : 0 < M n :=
  (targets_pos b hn).trans_le ((card_le_card (targets_sub b)).trans_eq (card_range _))

#print axioms targets_card
end E1189.Sampling

