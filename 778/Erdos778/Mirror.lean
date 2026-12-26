import Mathlib.Data.Finset.Card

/-!
# A limitation of vertex-involution replies

The vertices are numbered from zero. There are m pairs (i, m+i) and k
singletons. The permutation exchanges the two vertices of each pair.
The theorem below constructs a red clique of size m+1 and a proper
m-coloring of blue while splitting every two-edge orbit between the players.
The edge {0,m} is red, and all other one-edge orbits have arbitrary colors.
This is a static obstruction to a restricted reply rule.
-/
namespace Erdos778.Mirror
open Finset

/-- Exchange the two halves of the paired vertices. -/
def flip (m x : ℕ) : ℕ :=
  if x < m then m+x else if x < 2*m then x-m else x

/-- A vertex color intended for the blue graph. -/
def paint (m x : ℕ) : ℕ :=
  if x < m then x else if x < 2*m then 0 else x-2*m+1

theorem flip_twice (m x : ℕ) : flip m (flip m x) = x := by
  unfold flip
  split <;> split <;> (try split) <;> (try split) <;> omega

theorem flip_lt {m k x : ℕ} (hx : x < 2*m+k) : flip m x < 2*m+k := by
  unfold flip
  split <;> (try split) <;> omega

theorem paint_lt {m k x : ℕ} (hk : k < m) (hx : x < 2*m+k) : paint m x < m := by
  unfold paint
  split <;> (try split) <;> omega

/-- The unordered edge is unchanged by the vertex permutation. -/
def Fixed (m x y : ℕ) : Prop :=
  (flip m x = x ∧ flip m y = y) ∨ (flip m x = y ∧ flip m y = x)

private theorem profile (m x : ℕ) :
    (x < m ∧ flip m x = m+x ∧ paint m x = x ∧ paint m (flip m x) = 0) ∨
    (m ≤ x ∧ x < 2*m ∧ flip m x = x-m ∧ paint m x = 0 ∧ paint m (flip m x) = x-m) ∨
    (2*m ≤ x ∧ flip m x = x ∧ paint m x = x-2*m+1 ∧ paint m (flip m x) = x-2*m+1) := by
  by_cases h : x < m
  · left
    simp [flip, paint, h, show ¬m+x < m by omega, show m+x < 2*m by omega]
  by_cases g : x < 2*m
  · right
    left
    simp [flip, paint, h, g, show m ≤ x by omega, show x-m < m by omega]
  right
  right
  simp [flip, paint, h, g, show 2*m ≤ x by omega]

/-- Both edges in a two-element orbit cannot require red simultaneously. -/
theorem collision_fixed {m x y : ℕ} (h : paint m x = paint m y)
    (h' : paint m (flip m x) = paint m (flip m y)) (hne : x ≠ y) : Fixed m x y := by
  unfold Fixed
  rcases profile m x with hx | hx | hx <;>
    rcases profile m y with hy | hy | hy <;> omega

/-- Break ties within one orbit by the lexicographic order of the endpoints. -/
def earlier (x y u v : ℕ) : Prop :=
  min x y < min u v ∨ (min x y = min u v ∧ max x y < max u v)

private theorem earlier_flip {m x y : ℕ} (hf : ¬Fixed m x y) :
    earlier (flip m x) (flip m y) x y ↔ ¬ earlier x y (flip m x) (flip m y) := by
  unfold earlier
  unfold Fixed at hf
  omega

/-- A collision under paint forces red. If neither edge of the orbit
has such a collision, use F on fixed edges and the earlier edge otherwise. -/
def Red (m : ℕ) (F : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  x ≠ y ∧ (paint m x = paint m y ∨
    (paint m (flip m x) ≠ paint m (flip m y) ∧
     ((Fixed m x y ∧ F (min x y) (max x y)) ∨
      (¬Fixed m x y ∧ earlier x y (flip m x) (flip m y)))))

variable {m k x y : ℕ} (F : ℕ → ℕ → Prop)

theorem red_symm : Red m F x y ↔ Red m F y x := by
  unfold Red earlier Fixed
  rw [Nat.min_comm y x, Nat.max_comm y x,
      Nat.min_comm (flip m y) (flip m x), Nat.max_comm (flip m y) (flip m x)]
  grind

theorem red_split (hne : x ≠ y) (hf : ¬Fixed m x y) :
    Red m F (flip m x) (flip m y) ↔ ¬ Red m F x y := by
  have hneq : flip m x ≠ flip m y := by
    intro h
    apply hne
    simpa only [flip_twice] using congrArg (flip m) h
  have hf' : ¬Fixed m (flip m x) (flip m y) := by
    unfold Fixed at *
    simp only [flip_twice]
    grind
  have forb := fun h h' => hf (collision_fixed h h' hne)
  simp only [Red, hf, hf', flip_twice, earlier_flip hf]
  grind

/-- The selections from the two-element orbits are independent of all
choices made on the fixed edges. -/
theorem red_independent (G : ℕ → ℕ → Prop) (hf : ¬Fixed m x y) :
    Red m F x y ↔ Red m G x y := by
  simp [Red, hf]

theorem red_opening (hm : 0 < m) : Red m F 0 m := by
  refine ⟨by omega, Or.inl ?_⟩
  simp [paint, hm, show m < 2*m by omega]

theorem red_other_fixed (hne : x ≠ y) (hf : Fixed m x y)
    (h0 : ¬ ((x = 0 ∧ y = m) ∨ (y = 0 ∧ x = m))) :
    Red m F x y ↔ F (min x y) (max x y) := by
  have hc : paint m x ≠ paint m y := by
    unfold Fixed at hf
    rcases profile m x with hx | hx | hx <;>
      rcases profile m y with hy | hy | hy <;> omega
  have hf' : paint m (flip m x) ≠ paint m (flip m y) := by
    rcases hf with ⟨h,g⟩ | ⟨h,g⟩
    · rwa [h,g]
    · rw [h,g]
      exact Ne.symm hc
  simp [Red, hne, hc, hf', hf]

def block (m : ℕ) : Finset ℕ := insert 0 ((range m).image (fun i => m+i))

theorem block_card (hm : 0 < m) : (block m).card = m+1 := by
  have hz : 0 ∉ (range m).image (fun i => m+i) := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_image.mp h
    omega
  have hinj : Function.Injective (fun i : ℕ => m+i) := fun _ _ h => Nat.add_left_cancel h
  rw [block, card_insert_of_notMem hz, card_image_of_injective _ hinj, card_range]

theorem block_mem (hm : 0 < m) (hx : x ∈ block m) : x < 2*m+k ∧ paint m x = 0 := by
  rcases mem_insert.mp hx with rfl | hi
  · simp [paint, hm]
    <;> omega
  obtain ⟨i, hiRange, rfl⟩ := mem_image.mp hi
  have him := mem_range.mp hiRange
  constructor
  · omega
  · simp [paint, show ¬m+i < m by omega, show m+i < 2*m by omega]

theorem block_red (hm : 0 < m) (hx : x ∈ block m) (hy : y ∈ block m) (hne : x ≠ y) :
    Red m F x y := by
  exact ⟨hne, Or.inl ((block_mem (k:=0) hm hx).2.trans (block_mem (k:=0) hm hy).2.symm)⟩

theorem blue_bound (hk : k < m) (s : Finset ℕ) (hs : ∀ x ∈ s, x < 2*m+k)
    (hb : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ Red m F x y) : s.card ≤ m := by
  rw [← card_range m]
  refine card_le_card_of_injOn (paint m) ?_ ?_
  · intro z hz
    exact mem_range.mpr (paint_lt hk (hs z hz))
  · intro a ha b hb' heq
    by_contra hn
    exact hb a ha b hb' hn ⟨hn, Or.inl heq⟩

/-- Every completion on the remaining fixed edges gives a strict red win. -/
theorem static_obstruction (hk : k < m) :
    (∀ x ∈ block m, x < 2*m+k) ∧
    (∀ x ∈ block m, ∀ y ∈ block m, x ≠ y → Red m F x y) ∧
    (∀ s : Finset ℕ, (∀ x ∈ s, x < 2*m+k) →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ Red m F x y) → s.card < (block m).card) := by
  have hm : 0 < m := by omega
  refine ⟨fun _ hx => (block_mem hm hx).1, fun _ hx _ hy h => block_red F hm hx hy h, ?_⟩
  intro s hs hb
  rw [block_card hm]
  exact Nat.lt_succ_of_le (blue_bound F hk s hs hb)

end Erdos778.Mirror
