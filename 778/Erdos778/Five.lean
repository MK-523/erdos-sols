import Erdos778.Replay

/-! # A five-set with at most one red edge

Delete vertices of red degree at least two. The assumed edge bound
persists, so the remaining matching has at least five vertices. Keeping
one endpoint of each edge and all isolated vertices gives an independent
set of size at least four. An extra vertex spoils at most one pair. -/

namespace Erdos778.Rooted
open Finset

variable {n : ℕ} {red : Finset (Edge n)} {Y Z I : Finset (Fin n)}
variable {x y z : Fin n}

private abbrev count (red : Finset (Edge n)) (Y : Finset (Fin n)) :=
  (red ∩ cliqueEdges Y).card

private def Thin (red : Finset (Edge n)) (Y : Finset (Fin n)) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ Y, x ≠ y → x ≠ z →
    s(x,y) ∈ red → s(x,z) ∈ red → y = z

private def Free (red : Finset (Edge n)) (I : Finset (Fin n)) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, x ≠ y → s(x,y) ∉ red

private theorem sub_edges (red : Finset (Edge n)) (h : Z ⊆ Y) :
    red ∩ cliqueEdges Z ⊆ red ∩ cliqueEdges Y := by
  intro e he
  obtain ⟨hr,hz⟩ := mem_inter.mp he
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hz
  obtain ⟨hi,hj,hn⟩ := mem_offDiag.mp hij
  exact mem_inter.mpr ⟨hr,mem_image.mpr ⟨(i,j),mem_offDiag.mpr ⟨h hi,h hj,hn⟩,rfl⟩⟩

private theorem edge_mem (hx : x ∈ Y) (hy : y ∈ Y) (hn : x ≠ y) (he : s(x,y) ∈ red) :
    s(x,y) ∈ red ∩ cliqueEdges Y :=
  mem_inter.mpr ⟨he,mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hn⟩,rfl⟩⟩

private theorem gone (red : Finset (Edge n)) (hn : x ∉ Z) (y : Fin n) :
    s(x,y) ∉ red ∩ cliqueEdges Z := by
  intro h
  obtain ⟨⟨i,j⟩,hp,he⟩ := mem_image.mp (mem_inter.mp h).2
  obtain ⟨hi,hj,_⟩ := mem_offDiag.mp hp
  change s(i,j) = s(x,y) at he
  rcases Sym2.eq_iff.mp he with ⟨rfl,_⟩ | ⟨_,rfl⟩
  · exact hn hi
  · exact hn hj

private theorem drop_two (hx : x ∈ Y) (hy : y ∈ Y) (hz : z ∈ Y)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (he : s(x,y) ∈ red) (hf : s(x,z) ∈ red) :
    count red (Y.erase x) + 2 ≤ count red Y := by
  have hne : s(x,y) ≠ s(x,z) := by rw [Ne,Sym2.eq_iff]; grind
  have sub := insert_subset (edge_mem hx hy hxy he)
    (insert_subset (edge_mem hx hz hxz hf) (sub_edges red (erase_subset x Y)))
  have h := card_le_card sub
  have hn : s(x,y) ∉ insert s(x,z) (red ∩ cliqueEdges (Y.erase x)) := by
    rw [mem_insert,not_or]
    exact ⟨hne,gone red (notMem_erase x Y) y⟩
  rw [card_insert_of_notMem hn,
      card_insert_of_notMem (gone red (notMem_erase x Y) z)] at h
  exact h

private theorem reduce (red : Finset (Edge n)) (Y : Finset (Fin n)) :
    count red Y + 10 ≤ 2 * Y.card →
    ∃ Z ⊆ Y, Thin red Z ∧ count red Z + 10 ≤ 2 * Z.card := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    intro h
    by_cases thin : Thin red Y
    · exact ⟨Y,Subset.rfl,thin,h⟩
    unfold Thin at thin
    push Not at thin
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,he,hf,hyz⟩ := thin
    have hd := drop_two hx hy hz hxy hxz hyz he hf
    have h' : count red (Y.erase x) + 10 ≤ 2 * (Y.erase x).card := by
      rw [card_erase_of_mem hx]
      omega
    obtain ⟨Z,sub,m,g⟩ := ih (Y.erase x) (erase_ssubset hx) h'
    exact ⟨Z,Subset.trans sub (erase_subset x Y),m,g⟩

private theorem add_free (hi : Free red I) (hn : ∀ i ∈ I, s(x,i) ∉ red) :
    Free red (insert x I) := by
  intro u hu v hv huv
  rcases mem_insert.mp hu with rfl | h1 <;> rcases mem_insert.mp hv with rfl | h2
  · exact False.elim (huv rfl)
  · exact hn v h2
  · rw [Sym2.eq_swap]
    exact hn u h1
  · exact hi u h1 v h2 huv

/-- In a matching, keeping all isolated vertices and one endpoint of
each edge gives three times the number kept plus the edge count at least
twice the number of vertices. -/
private theorem keep (red : Finset (Edge n)) (Y : Finset (Fin n)) :
    Thin red Y → ∃ I ⊆ Y, Free red I ∧ 2 * Y.card ≤ 3 * I.card + count red Y := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    intro thin
    rcases eq_empty_or_nonempty Y with rfl | ⟨x,hx⟩
    · exact ⟨∅,Subset.rfl,by simp [Free],by simp⟩
    have step (Z : Finset (Fin n)) (sub : Z ⊆ Y.erase x)
        (none : ∀ y ∈ Z, s(x,y) ∉ red)
        (cost : 2 * Y.card + count red Z ≤ 2 * Z.card + count red Y + 3) :
        ∃ I ⊆ Y, Free red I ∧ 2 * Y.card ≤ 3 * I.card + count red Y := by
      have zy := Subset.trans sub (erase_subset x Y)
      have zthin : Thin red Z := fun i hi j hj k hk => thin i (zy hi) j (zy hj) k (zy hk)
      have zs : Z ⊂ Y := ⟨zy,fun h => notMem_erase x Y (sub (h hx))⟩
      obtain ⟨I,hi,hfree,hb⟩ := ih Z zs zthin
      have hnot : x ∉ I := fun h => notMem_erase x Y (sub (hi h))
      refine ⟨insert x I,insert_subset hx (Subset.trans hi zy),
        add_free hfree (fun i h => none i (hi h)),?_⟩
      rw [card_insert_of_notMem hnot]
      omega
    by_cases has : ∃ y ∈ Y.erase x, s(x,y) ∈ red
    · obtain ⟨y,hy,he⟩ := has
      obtain ⟨hyx,hy'⟩ := mem_erase.mp hy
      let Z := (Y.erase x).erase y
      have sub : Z ⊆ Y.erase x := erase_subset _ _
      apply step Z sub
      · intro z hz hf
        obtain ⟨hzx,hz'⟩ := mem_erase.mp (sub hz)
        exact (mem_erase.mp hz).1 (thin x hx z hz' y hy' hzx.symm hyx.symm hf he)
      · have sub' := insert_subset (edge_mem hx hy' hyx.symm he)
          (sub_edges red (Subset.trans sub (erase_subset x Y)))
        have hnot : x ∉ Z := fun h => notMem_erase x Y (sub h)
        have drop : count red Z + 1 ≤ count red Y := by
          have g := card_le_card sub'
          rw [card_insert_of_notMem (gone red hnot y)] at g
          exact g
        have pos := card_pos.mpr (show (Y.erase x).Nonempty from ⟨y,hy⟩)
        rw [card_erase_of_mem hx] at pos
        unfold Z
        rw [card_erase_of_mem hy,card_erase_of_mem hx]
        unfold Z at drop
        omega
    · apply step (Y.erase x) Subset.rfl
      · exact fun y hy he => has ⟨y,hy,he⟩
      · have le : count red (Y.erase x) ≤ count red Y :=
          card_le_card (sub_edges red (erase_subset x Y))
        rw [card_erase_of_mem hx]
        omega

/-- Inside Y one can name five distinct vertices with no red edge
except possibly the last pair. Red edges outside Y do not matter. -/
theorem five (Y : Finset (Fin n)) (red : Finset (Edge n))
    (h : (red ∩ cliqueEdges Y).card + 10 ≤ 2 * Y.card) :
    ∃ a b c d e : Fin n, [a,b,c,d,e].Nodup ∧ ({a,b,c,d,e} : Finset (Fin n)) ⊆ Y ∧
      ∀ i ∈ ({a,b,c,d,e} : Finset (Fin n)), ∀ j ∈ ({a,b,c,d,e} : Finset (Fin n)),
        i ≠ j → s(i,j) ∈ red → s(i,j) = s(d,e) := by
  obtain ⟨Z,hz,thin,small⟩ := reduce red Y h
  obtain ⟨I,hi,hfree,large⟩ := keep red Z thin
  obtain ⟨S,hs,cs⟩ := exists_subset_card_eq (show 4 ≤ I.card by omega)
  have sz := Subset.trans hs hi
  have pos : 0 < (Z \ S).card := by rw [card_sdiff_of_subset sz]; omega
  obtain ⟨e,he⟩ := card_pos.mp pos
  obtain ⟨heZ,heS⟩ := mem_sdiff.mp he
  have choose : ∃ d ∈ S, ∀ i ∈ S, s(e,i) ∈ red → i = d := by
    by_cases yes : ∃ d ∈ S, s(e,d) ∈ red
    · obtain ⟨d,hd,hed⟩ := yes
      refine ⟨d,hd,fun i h' hi' => ?_⟩
      exact thin e heZ i (sz h') d (sz hd) (fun eq => heS (eq.symm ▸ h'))
        (fun eq => heS (eq.symm ▸ hd)) hi' hed
    · obtain ⟨d,hd⟩ := card_pos.mp (show 0 < S.card by omega)
      exact ⟨d,hd,fun i h' hi' => False.elim (yes ⟨i,h',hi'⟩)⟩
  obtain ⟨d,hd,unique⟩ := choose
  have three : (S.erase d).card = 3 := by rw [card_erase_of_mem hd,cs]
  obtain ⟨a,b,c,hab,hac,hbc,rest⟩ := card_eq_three.mp three
  have hd' := notMem_erase d S
  rw [rest] at hd'
  have eqS : S = {a,b,c,d} := by
    calc
      S = insert d (S.erase d) := (insert_erase hd).symm
      _ = _ := by rw [rest]; ext i; simp only [mem_insert,mem_singleton]; grind
  have all (i : Fin n) : i ∈ ({a,b,c,d,e} : Finset (Fin n)) ↔ i ∈ S ∨ i = e := by
    rw [eqS]
    simp only [mem_insert,mem_singleton]
    grind
  refine ⟨a,b,c,d,e,?_,?_,?_⟩
  · rw [eqS] at heS
    simp only [mem_insert,mem_singleton,not_or] at hd' heS
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  · intro i h'
    rcases (all i).mp h' with hi' | rfl
    · exact hz (sz hi')
    · exact hz heZ
  intro i hi' j hj' hne hr
  rcases (all i).mp hi' with h1 | rfl <;> rcases (all j).mp hj' with h2 | rfl
  · exact False.elim (hfree i (hs h1) j (hs h2) hne hr)
  · have hw := unique i h1 (by rw [Sym2.eq_swap]; exact hr)
    rw [hw]
  · rw [unique j h2 hr,Sym2.eq_swap]
  · exact False.elim (hne rfl)

end Erdos778.Rooted
