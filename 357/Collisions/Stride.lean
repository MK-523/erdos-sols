import CollisionCount
import Reserve

namespace Credit357
open Finset

/-- Take marks at equally spaced indices, grouping the original terms in
successive blocks of length `h`. -/
def stride (S : ℕ → ℕ) (h : ℕ) := fun i => S (h*i)

variable {S : ℕ → ℕ} {m n h : ℕ}

private lemma stride_cap (g : Increasing S m n) {i k : ℕ} (top : i+k ≤ m) :
    S (i+k) ≤ S i + k*n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prior := ih (by omega)
    have next := g.cap (i+k) (by omega)
    rw [← Nat.add_assoc, Nat.succ_mul]
    omega

theorem stride_increasing (g : Increasing S m n) (hp : 0 < h) :
    Increasing (stride S h) (m/h) (h*n) := by
  have endpt (i : ℕ) (hi : i < m/h) : h*i+h ≤ m := by
    rw [← Nat.mul_succ]
    exact (Nat.mul_le_mul_left h hi).trans (Nat.mul_div_le m h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [stride, g.zero]
  · intro i hi
    simp only [stride, Nat.mul_succ]
    exact strict g (by omega) (endpt i hi)
  · intro i hi
    simp only [stride, Nat.mul_succ]
    exact stride_cap g (endpt i hi)
  · intro i j ij hj
    simp only [stride, Nat.mul_succ]
    exact later_block g (Nat.mul_lt_mul_of_pos_left ij hp) hp (endpt j hj)

/-- Restricting the marks to any strictly increasing index map cannot add
ordered collisions. No monotonicity of the marks themselves is needed. -/
theorem subsequence_bound {f : ℕ → ℕ} {k : ℕ} (inc : StrictMono f) (top : f k ≤ m) :
    (collisions (S ∘ f) k).card ≤ (collisions S m).card := by
  have lift (i : ℕ) (hi : i < k+1) : f i < m+1 :=
    Nat.lt_succ_of_le ((inc.monotone (Nat.le_of_lt_succ hi)).trans top)
  apply card_le_card_of_injOn
    (fun x : Pair => (f x.1, f x.2.1, f x.2.2.1, f x.2.2.2))
  · rintro ⟨i,j,u,v⟩ hx
    change (i,j,u,v) ∈ collisions (S ∘ f) k at hx
    change (f i,f j,f u,f v) ∈ collisions S m
    simp only [collisions, mem_filter, mem_product, mem_range, Ne, Prod.mk.injEq,
      inc.injective.eq_iff, Function.comp_apply] at hx ⊢
    obtain ⟨⟨hi,hj,hu,hv⟩,ij,uv,ne,eq⟩ := hx
    exact ⟨⟨lift i hi,lift j hj,lift u hu,lift v hv⟩,inc ij,inc uv,ne,eq⟩
  · rintro ⟨i,j,u,v⟩ _ ⟨i',j',u',v'⟩ _ eq
    simpa only [Prod.mk.injEq, inc.injective.eq_iff] using eq

theorem stride_bound_of_pos (hp : 0 < h) :
    (collisions (stride S h) (m/h)).card ≤ (collisions S m).card :=
  subsequence_bound (f := fun i => h*i) (fun _ _ ij => Nat.mul_lt_mul_of_pos_left ij hp)
    (Nat.mul_div_le m h)

theorem stride_bound (_g : Increasing S m n) (hp : 0 < h) :
    (collisions (stride S h) (m/h)).card ≤ (collisions S m).card :=
  stride_bound_of_pos hp

#print axioms stride_increasing
#print axioms subsequence_bound
#print axioms stride_bound_of_pos
#print axioms stride_bound
end Credit357
