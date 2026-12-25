import PackedLaneMulAux
/-! Arithmetic extraction of a product matrix's diagonal. -/
namespace E1189.Packed.Convolution
open Finset
set_option maxHeartbeats 1500000

variable {N Q s w : ℕ} {x y f g : ℕ → ℕ}

def G (N Q s : ℕ) := ((Q^s)^N - 1) / (Q^s - 1)

def mask (N Q s : ℕ) := (Q-1) * G N Q s

def table (N Q : ℕ) (s : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range N, f i * Q^(s*i)

theorem G_eq (hQ : 1 < Q) (hs : 0 < s) (N : ℕ) :
    G N Q s = table N Q s (fun _ => 1) := by
  have ll : 1 < Q^s := by simpa using Nat.pow_lt_pow_right hQ hs
  rw [G,geo_sum ll]
  simp only [table,pow_mul,one_mul]

theorem mask_eq (hQ : 1 < Q) (hs : 0 < s) (N : ℕ) :
    mask N Q s = table N Q s (fun _ => Q-1) := by
  rw [mask,G_eq hQ hs]
  simp only [table,mul_sum,one_mul]

theorem select (hw : 0 < w) (hs : 0 < s) (X : ℕ) (N : ℕ) :
    (X &&& mask N (2^w) s) =
      table N (2^w) s (fun i => digit (2^w) X (s*i)) := by
  have hQ := Nat.one_lt_two_pow hw.ne'
  have p : 0 < 2^w := by omega
  have u : Set.InjOn (fun i => s*i) ↑(range N) := fun _ _ _ _ h => Nat.mul_left_cancel hs h
  apply lane_ext hw
  intro j
  rw [lane_and,mask_eq hQ hs,table,table,
    sparse_digit hQ u (fun i _ => show 2^w-1 < 2^w by omega),
    sparse_digit (a:=fun i => digit (2^w) X (s*i)) hQ u (fun i _ => Nat.mod_lt _ p)]
  by_cases e : ∃ i ∈ range N, s*i = j
  · obtain ⟨i,hi,rfl⟩ := e
    rw [coeff_hit u hi,coeff_hit u hi,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ p)
  push Not at e
  rw [coeff_miss e,coeff_miss e,Nat.and_zero]

theorem matrix (hQ : 1 < Q)
    (u : Set.InjOn (fun a : ℕ × ℕ => f a.1 + g a.2) ↑(range N ×ˢ range N))
    (fit : ∀ i < N, ∀ j < N, x i * y j < Q) {i j : ℕ} (hi : i < N) (hj : j < N) :
    digit Q ((∑ t ∈ range N, x t * Q^(f t)) * (∑ t ∈ range N, y t * Q^(g t)))
      (f i+g j) = x i * y j := by
  have eq : (∑ t ∈ range N, x t * Q^(f t)) * (∑ t ∈ range N, y t * Q^(g t)) =
      ∑ t ∈ range N ×ˢ range N, x t.1 * y t.2 * Q^(f t.1 + g t.2) := by
    rw [sum_product,sum_mul]
    apply sum_congr rfl
    intro r _
    rw [mul_sum]
    apply sum_congr rfl
    intro c _
    rw [pow_add]
    ring
  rw [eq]
  refine sparse_hit (a := fun a => x a.1*y a.2) hQ u ?_ (x := (i,j))
    (mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩)
  intro t ht
  obtain ⟨i',j'⟩ := mem_product.mp ht
  exact fit _ (mem_range.mp i') _ (mem_range.mp j')

theorem unique {i j r c : ℕ} (h : i < s) (k : r < s) (e : i + s*j = r+s*c) :
    i = r ∧ j = c := by
  have t := congrArg (· % s) e
  change (i+s*j)%s = (r+s*c)%s at t
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt k] at t
  exact ⟨t,Nat.mul_left_cancel (by omega : 0 < s) (by omega)⟩

theorem diagonal (hw : 0 < w) (hs : 0 < s) (hn : N ≤ s)
    (fit : ∀ i < N, ∀ j < N, x i * y j < 2^w) :
    ((table N (2^w) 1 x * table N (2^w) s y) &&& mask N (2^w) (s+1))
      = table N (2^w) (s+1) (fun i => x i * y i) := by
  rw [select hw (show 0 < s+1 by omega)]
  unfold table
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  have u : Set.InjOn (fun a : ℕ × ℕ => 1 * a.1 + s * a.2) ↑(range N ×ˢ range N) := by
    intro a ha b hb e
    simp only [one_mul] at e
    have h1 := (mem_range.mp (mem_product.mp ha).1).trans_le hn
    have h2 := (mem_range.mp (mem_product.mp hb).1).trans_le hn
    exact Prod.ext (unique h1 h2 e).1 (unique h1 h2 e).2
  dsimp only
  rw [show (s+1)*i = 1*i + s*i by ring,
    matrix (f := fun i => 1*i) (g := fun j => s*j) (Nat.one_lt_two_pow hw.ne') u fit h h]

#print axioms diagonal
end E1189.Packed.Convolution
