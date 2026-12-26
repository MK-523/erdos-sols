import Base

namespace E552

/-- An ordinary four-cycle. The other two pairs may have either color. -/
def RedFour (N : Nat) (red : Nat → Nat → Prop) : Prop :=
  ∃ x a y b : Nat, x < N ∧ a < N ∧ y < N ∧ b < N ∧
    [x, a, y, b].Nodup ∧ red x a ∧ red a y ∧ red y b ∧ red b x

/-- The center has n distinct blue neighbors, with no restriction on leaf pairs. -/
def BlueStar (N n : Nat) (red : Nat → Nat → Prop) : Prop :=
  ∃ x : Nat, x < N ∧ ∃ leaves : List Nat,
    leaves.length = n ∧ leaves.Nodup ∧
    ∀ y ∈ leaves, y < N ∧ y ≠ x ∧ ¬ red x y

/-- Every coloring of the complete graph on 0, ..., N - 1 contains a target.
The relation only specifies red. Each distinct pair outside it is blue. -/
def Forces (N n : Nat) : Prop :=
  ∀ red : Nat → Nat → Prop,
    (∀ x, x < N → ¬ red x x) →
    (∀ x, x < N → ∀ y, y < N → red x y → red y x) →
    RedFour N red ∨ BlueStar N n red

/-- N is the least order that forces the red four-cycle or the blue star. -/
def RamseyEq (n N : Nat) : Prop :=
  Forces N n ∧ ∀ M, M < N → ¬ Forces M n

private theorem noFour {N n : Nat} {G : Rows} (h : Avoid N n G) :
    ¬ RedFour N (fun x y => y ∈ G x) := by
  rintro ⟨x, a, y, b, hx, ha, hy, hb, hdist, hxa, hay, hyb, hbx⟩
  have hxy : x ≠ y := by
    intro he
    subst y
    simp [List.nodup_cons] at hdist
  have hab : a ≠ b := by
    intro he
    subst b
    simp [List.nodup_cons] at hdist
  exact hab (h.unique x hx y hy hxy a hxa (h.symm a ha y hay)
    b (h.symm b hb x hbx) hyb)

private theorem noStar {N n : Nat} {G : Rows} (h : Avoid N n G) :
    ¬ BlueStar N n (fun x y => y ∈ G x) := by
  rintro ⟨x, hx, leaves, hn, hd, hm⟩
  have distinct : ((x :: G x) ++ leaves).Nodup := by
    refine List.nodup_append.mpr
      ⟨List.nodup_cons.mpr ⟨h.loopless x hx, h.nodup x hx⟩, hd, ?_⟩
    intro a ha b hb he
    subst a
    rcases List.mem_cons.mp ha with he' | hg
    · exact (hm b hb).2.1 he'
    · exact (hm b hb).2.2 hg
  have inside : (x :: G x) ++ leaves ⊆ List.range N := by
    intro a ha
    apply List.mem_range.mpr
    rcases List.mem_append.mp ha with hred | hblue
    · rcases List.mem_cons.mp hred with he | hg
      · exact he ▸ hx
      · exact h.bound x hx a hg
    · exact (hm a hblue).1
  have count := distinct.length_le_of_subset inside
  rw [List.length_append, List.length_cons, hn, List.length_range] at count
  have high := h.high x hx
  omega

private theorem avoidOfNeither {N n : Nat} {red : Nat → Nat → Prop}
    (irr : ∀ x, x < N → ¬ red x x)
    (sym : ∀ x, x < N → ∀ y, y < N → red x y → red y x)
    (bad : ¬ (RedFour N red ∨ BlueStar N n red)) :
    ExistsAvoid N n := by
  classical
  let G : Rows := fun x => (List.range N).filter fun y => decide (red x y)
  have mem (x y : Nat) : y ∈ G x ↔ y < N ∧ red x y := by simp [G]
  have simple : Simple N G := by
    constructor
    · intro x _
      exact List.filter_sublist.nodup List.nodup_range
    · intro x _ y hy
      exact ((mem x y).mp hy).1
    · intro x hx he
      exact irr x hx ((mem x x).mp he).2
    · intro x hx y hy
      obtain ⟨hb, he⟩ := (mem x y).mp hy
      exact (mem y x).mpr ⟨hx, sym x hx y hb he⟩
  refine ⟨G, simple, ?_, ?_⟩
  · intro x hx y hy hxy a hxa hya b hxb hyb
    apply Decidable.byContradiction
    intro hab
    obtain ⟨ha, rxa⟩ := (mem x a).mp hxa
    obtain ⟨hb, ryb⟩ := (mem y b).mp hyb
    have ray := sym y hy a ha ((mem y a).mp hya).2
    have rbx := sym x hx b hb ((mem x b).mp hxb).2
    have xa : x ≠ a := fun he => irr x hx (he ▸ rxa)
    have xb : x ≠ b := fun he => irr x hx (he ▸ rbx)
    have ay : a ≠ y := fun he => irr y hy (he ▸ ray)
    have yb : y ≠ b := fun he => irr y hy (he ▸ ryb)
    apply bad
    left
    refine ⟨x, a, y, b, hx, ha, hy, hb, ?_, rxa, ray, ryb, rbx⟩
    simp [List.nodup_cons, xa, xb, ay, yb, hxy, hab]
  · intro x hx
    let blue := (List.range N).filter fun y => decide (y ≠ x ∧ ¬ red x y)
    have bm (y : Nat) : y ∈ blue ↔ y < N ∧ y ≠ x ∧ ¬ red x y := by simp [blue]
    have few : blue.length < n := by
      apply Decidable.byContradiction
      intro hmany
      have enough : n ≤ blue.length := by omega
      apply bad
      right
      refine ⟨x, hx, blue.take n, ?_, ?_, ?_⟩
      · exact (List.length_take).trans (Nat.min_eq_left enough)
      · exact (List.take_sublist n blue).nodup
          (List.filter_sublist.nodup List.nodup_range)
      · intro y hy
        exact (bm y).mp (List.mem_of_mem_take hy)
    have cover : List.range N ⊆ (x :: G x) ++ blue := by
      intro y hy
      have hb := List.mem_range.mp hy
      apply List.mem_append.mpr
      by_cases he : y = x
      · exact Or.inl (List.mem_cons.mpr (Or.inl he))
      by_cases hr : red x y
      · exact Or.inl (List.mem_cons_of_mem x ((mem x y).mpr ⟨hb, hr⟩))
      · exact Or.inr ((bm y).mpr ⟨hb, he, hr⟩)
    have count := List.nodup_range.length_le_of_subset cover
    rw [List.length_append, List.length_cons, List.length_range] at count
    omega

theorem forces_iff {N n : Nat} : Forces N n ↔ ¬ ExistsAvoid N n := by
  constructor
  · rintro force ⟨G, h⟩
    exact (force (fun x y => y ∈ G x) h.loopless
      (fun x hx y _ hy => h.symm x hx y hy)).elim (noFour h) (noStar h)
  · intro no red irr sym
    exact Classical.byContradiction fun bad => no (avoidOfNeither irr sym bad)

private theorem forcesUp {M N n : Nat} (le : M ≤ N) (force : Forces M n) :
    Forces N n := by
  intro red irr sym
  have up : ∀ {x : Nat}, x < M → x < N := fun h => Nat.lt_of_lt_of_le h le
  rcases force red (fun x hx => irr x (up hx))
      (fun x hx y hy => sym x (up hx) y (up hy)) with cycle | star
  · obtain ⟨x, a, y, b, hx, ha, hy, hb, rest⟩ := cycle
    exact Or.inl ⟨x, a, y, b, up hx, up ha, up hy, up hb, rest⟩
  · obtain ⟨x, hx, leaves, hn, hd, hm⟩ := star
    exact Or.inr ⟨x, up hx, leaves, hn, hd,
      fun y hy => ⟨up (hm y hy).1, (hm y hy).2⟩⟩

theorem sandwich {n N : Nat} (lo : ExistsAvoid (N - 1) n)
    (hi : ¬ ExistsAvoid N n) : RamseyEq n N := by
  refine ⟨forces_iff.mpr hi, ?_⟩
  intro M hm h
  have le : M ≤ N - 1 := by omega
  exact forces_iff.mp (forcesUp le h) lo

end E552
