import Erdos778.Certificate

/-! # A common unique winning move is necessary for a strict first-player win

We inspect both players' choices on the same balanced position. If each
has a winning move and the two choices differ, they can be played in
one round. For either color, the other choice is a legal reply, so the
same two guarantees persist at the new position. -/

namespace Erdos778.Collision
open Finset

variable {n : ℕ} {a b a₀ b₀ r s : Finset (Edge n)} {x y : Edge n}

/-- The first argument is the color seeking a strict win. -/
def Strict (a b : Finset (Edge n)) (turn : Bool) : Prop :=
  Force (remaining a b).card turn (remaining a b)
    (fun u v => score (b ∪ v) < score (a ∪ u))

/-- Either color would win if given the next move. -/
def Both (a b : Finset (Edge n)) : Prop :=
  Strict a b true ∧ Strict b a true

/-- A legal first choice with a strict win against every reply. -/
def WinningMove (a b : Finset (Edge n)) (e : Edge n) : Prop :=
  e ∈ remaining a b ∧ Strict (insert e a) b false

/-- Each round uses two moves evaluated before either is played. -/
inductive History (a₀ b₀ : Finset (Edge n)) :
    Finset (Edge n) → Finset (Edge n) → Prop
  | start : History a₀ b₀ a₀ b₀
  | round {a b : Finset (Edge n)} {x y : Edge n} :
      History a₀ b₀ a b → WinningMove a b x → WinningMove b a y → x ≠ y →
      History a₀ b₀ (insert x a) (insert y b)

/-- The two sets of winning moves coincide and consist of the single edge e. -/
def Unique (a b : Finset (Edge n)) (e : Edge n) : Prop :=
  (∀ f, WinningMove a b f ↔ f = e) ∧ (∀ f, WinningMove b a f ↔ f = e)

private theorem swap_free (a b : Finset (Edge n)) :
    remaining b a = remaining a b := by
  unfold remaining
  rw [union_comm b a]

theorem WinningMove.reply (h : WinningMove a b x)
    (hy : y ∈ remaining b a) (hne : x ≠ y) :
    Strict (insert x a) (insert y b) true := by
  rw [swap_free a b] at hy
  have hy' : y ∈ remaining (insert x a) b := by
    rw [after_red]
    exact mem_erase.mpr ⟨hne.symm,hy⟩
  have sz : (remaining (insert x a) b).card =
      ((remaining (insert x a) b).erase y).card + 1 := by
    rw [card_erase_of_mem hy']
    have := card_pos.mpr (show (remaining (insert x a) b).Nonempty from ⟨y,hy'⟩)
    omega
  have g := h.2
  unfold Strict at g ⊢
  rw [sz,Force] at g
  rw [after_blue]
  have eq : takeR (fun u v => score (b ∪ v) < score (insert x a ∪ u)) y =
      (fun u v => score (insert y b ∪ v) < score (insert x a ∪ u)) := by
    funext u v
    simp only [takeR,insert_union,union_insert]
  rw [←eq]
  exact g y hy'

theorem both_after (hx : WinningMove a b x) (hy : WinningMove b a y) (hne : x ≠ y) :
    Both (insert x a) (insert y b) :=
  ⟨hx.reply hy.1 hne, hy.reply hx.1 hne.symm⟩

theorem History.both (h : History a₀ b₀ a b) (initial : Both a₀ b₀) : Both a b := by
  cases h with
  | start => exact initial
  | round _ hx hy hne => exact both_after hx hy hne

theorem History.append (h : History a₀ b₀ a b) (g : History a b r s) :
    History a₀ b₀ r s := by
  induction g with
  | start => exact h
  | round _ hx hy hne ih => exact ih.round hx hy hne

theorem History.balanced (h : History ∅ ∅ a b) :
    a ∪ b ⊆ boardEdges n ∧ Disjoint a b ∧ a.card = b.card := by
  induction h with
  | start => simp
  | @round a b x y _ hx hy hne ih =>
    have xf := hx.1
    have yf := hy.1
    simp only [remaining,mem_sdiff,mem_union,not_or] at xf yf
    refine ⟨?_,?_,?_⟩
    · intro e he
      simp only [mem_union,mem_insert] at he
      rcases he with (rfl | ha) | (rfl | hb)
      · exact xf.1
      · exact ih.1 (mem_union.mpr (Or.inl ha))
      · exact yf.1
      · exact ih.1 (mem_union.mpr (Or.inr hb))
    · rw [disjoint_insert_left,disjoint_insert_right]
      exact ⟨fun hm => (mem_insert.mp hm).elim hne xf.2.2,yf.2.2,ih.2.1⟩
    · rw [card_insert_of_notMem xf.2.1,card_insert_of_notMem yf.2.1,ih.2.2]

private theorem alive (h : Both a b) : remaining a b ≠ ∅ := by
  intro done
  have done' : remaining b a = ∅ := (swap_free a b).trans done
  obtain ⟨ha,hb⟩ := h
  simp only [Strict,done,done',card_empty,Force,union_empty] at ha hb
  exact (lt_asymm ha hb)

private theorem move_exists (h : Strict a b true) (hfree : remaining a b ≠ ∅) :
    ∃ e, WinningMove a b e := by
  unfold Strict at h
  generalize hs : (remaining a b).card = k at h
  cases k with
  | zero => exact False.elim (hfree (card_eq_zero.mp hs))
  | succ k =>
    rw [Force] at h
    obtain ⟨e,he,g⟩ := h
    refine ⟨e,he,?_⟩
    unfold Strict
    rw [after_red,card_erase_of_mem he,hs,Nat.add_sub_cancel]
    have eq : takeL (fun u v => score (b ∪ v) < score (a ∪ u)) e =
        (fun u v => score (b ∪ v) < score (insert e a ∪ u)) := by
      funext u v
      simp only [takeL,insert_union,union_insert]
    rw [←eq]
    exact g

/-- Every position with the two guarantees admits a sequence of legal
rounds to a position with a common unique winning move. -/
theorem extend (h : Both a b) :
    ∃ r s e, History a b r s ∧ Both r s ∧ Unique r s e := by
  generalize hs : (remaining a b).card = k
  induction k using Nat.strongRecOn generalizing a b with
  | ind k ih =>
    by_cases choices : ∃ x y, WinningMove a b x ∧ WinningMove b a y ∧ x ≠ y
    · obtain ⟨x,y,hx,hy,hne⟩ := choices
      have smaller : (remaining (insert x a) (insert y b)).card < k := by
        rw [after_blue,after_red,←hs]
        exact lt_of_le_of_lt (card_erase_le ..) (card_erase_lt_of_mem hx.1)
      obtain ⟨r,s,e,path,hboth,hu⟩ := ih _ smaller (both_after hx hy hne) rfl
      have first : History a b (insert x a) (insert y b) :=
        History.start.round hx hy hne
      exact ⟨r,s,e,first.append path,hboth,hu⟩
    · have same (x y : Edge n) (hx : WinningMove a b x) (hy : WinningMove b a y) :
          x = y := by
        by_contra hne
        exact choices ⟨x,y,hx,hy,hne⟩
      obtain ⟨x,hx⟩ := move_exists h.1 (alive h)
      obtain ⟨y,hy⟩ := move_exists h.2 (by rw [swap_free a b]; exact alive h)
      obtain rfl := same x y hx hy
      exact ⟨a,b,x,History.start,h,
        fun f => ⟨fun hf => same f x hf hy,fun eq => eq.symm ▸ hx⟩,
        fun f => ⟨fun hf => (same x f hx hf).symm,fun eq => eq.symm ▸ hy⟩⟩

theorem both_empty (h : AliceWinsClique n) : Both (n := n) ∅ ∅ := by
  rw [AliceWinsClique,unbiased_iff] at h
  have start : Strict (n := n) ∅ ∅ true := by
    simpa only [Strict,remaining,empty_union,sdiff_empty,score] using h
  exact ⟨start,start⟩

/-- A strict first-player win forces a balanced reachable collision.
Every prefix of the witnessing history preserves the two guarantees
by `History.both`. -/
theorem necessary (h : AliceWinsClique n) :
    ∃ a b e, History ∅ ∅ a b ∧ a ∪ b ⊆ boardEdges n ∧ Disjoint a b ∧
      a.card = b.card ∧ Both a b ∧ e ∈ remaining a b ∧ Unique a b e := by
  obtain ⟨a,b,e,path,hboth,hu⟩ := extend (both_empty h)
  obtain ⟨legal,apart,balanced⟩ := path.balanced
  exact ⟨a,b,e,path,legal,apart,balanced,hboth,((hu.1 e).mpr rfl).1,hu⟩

end Erdos778.Collision

