import PackedLaneMulGrid

/-! Fixed arithmetic formula for the componentwise product of integer lanes.
The first two products form matrices in a positional expansion. Masks keep their
diagonals. The final product places the latter diagonal at consecutive indices. -/
namespace E1189.Packed
open Finset Convolution
set_option maxHeartbeats 1500000
variable {N Q w X Y : ℕ}

namespace Convolution

theorem spread (hw : 0 < w) (hn : 0 < N) (hy : Y < (2^w)^N) :
    ((Y * G N (2^w) N) &&& mask N (2^w) (N+1)) =
      table N (2^w) (N+1) (digit (2^w) Y) := by
  have hQ := Nat.one_lt_two_pow hw.ne'
  have fit (i : ℕ) (_ : i < N) (_j : ℕ) (_ : _j < N) :
      digit (2^w) Y i * 1 < 2^w := by
    rw [mul_one]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have h := diagonal (x:=digit (2^w) Y) (y:=fun _ => 1) hw hn le_rfl fit
  have eq : table N (2^w) 1 (digit (2^w) Y) = Y := by
    simpa only [table,one_mul] using sum_digit hQ hy
  simpa only [eq,←G_eq hQ hn,mul_one] using h

theorem shifted_digit {i c : ℕ} (hi : i < N) :
    digit Q (X/Q^c % Q^N) i = digit Q X (c+i) := by
  have e : Q^N = Q^(N-i) * Q^i := by rw [←pow_add,Nat.sub_add_cancel hi.le]
  have dv : Q ∣ Q^(N-i) := dvd_pow_self _ (by omega)
  rw [digit,digit,e,Nat.mod_mul_left_div_self,Nat.mod_mod_of_dvd _ dv,
    Nat.div_div_eq_div_mul,pow_add]

theorem read (hQ : 1 < Q) {x : ℕ → ℕ} (fit : ∀ i < N, x i < Q)
    (i : ℕ) (hi : i < N) :
    digit Q (table N Q (N+2) x * G N Q (N+1) / Q^((N+1)*(N-1)) % Q^N) i = x i := by
  have step (a b : ℕ) :
      (N+2)*a + (N+1)*b = a + (N+1)*(a+b) := by ring
  have u : Set.InjOn (fun a : ℕ × ℕ => (N+2)*a.1 + (N+1)*a.2) ↑(range N ×ˢ range N) := by
    intro a ha b hb e
    change (N+2)*a.1 + (N+1)*a.2 = (N+2)*b.1 + (N+1)*b.2 at e
    rw [step,step] at e
    have h1 := mem_range.mp (mem_product.mp ha).1
    have h2 := mem_range.mp (mem_product.mp hb).1
    have ⟨p,q⟩ := unique (show a.1 < N+1 by omega) (show b.1 < N+1 by omega) e
    exact Prod.ext p (by omega)
  have eq : (N+1)*(N-1) + i = (N+2)*i + (N+1)*(N-1-i) := by
    rw [step,Nat.add_sub_of_le (by omega : i ≤ N-1),Nat.add_comm i]
  have e : ∀ i < N, ∀ j < N, x i * 1 < Q := by
    simpa only [mul_one] using fun i h (_ : ℕ) (_ : _ < N) => fit i h
  rw [shifted_digit hi,G_eq hQ (show 0 < N+1 by omega),table,table,eq,
    matrix (f:=fun i => (N+2)*i) (g:=fun j => (N+1)*j) (y:=fun _ => 1) hQ u e hi
      (by omega : N-1-i < N),mul_one]

end Convolution

def pmul (N w X Y : ℕ) : ℕ :=
  let Q := 2^w
  let A := (Y * G N Q N) &&& mask N Q (N+1)
  let D := (X * A) &&& mask N Q (N+2)
  D * G N Q (N+1) / Q^((N+1)*(N-1)) % Q^N

theorem pmul_lt (N w X Y : ℕ) : pmul N w X Y < (2^w)^N :=
  Nat.mod_lt _ (Nat.pow_pos (Nat.two_pow_pos _))

theorem pmul_spec (hw : 0 < w) (hx : X < (2^w)^N) (hy : Y < (2^w)^N)
    (h : ∀ i < N, ∀ j < N, digit (2^w) X i * digit (2^w) Y j < 2^w)
    (i : ℕ) (hi : i < N) :
    digit (2^w) (pmul N w X Y) i = digit (2^w) X i * digit (2^w) Y i := by
  have hQ := Nat.one_lt_two_pow hw.ne'
  have diag := diagonal hw (show 0 < N+1 by omega) (show N ≤ N+1 by omega) h
  have eq : table N (2^w) 1 (digit (2^w) X) = X := by
    simpa only [table,one_mul] using sum_digit hQ hx
  rw [eq] at diag
  unfold pmul
  dsimp only
  rw [spread hw (by omega : 0 < N) hy,diag]
  exact Convolution.read hQ (fun t ht => h t ht t ht) i hi

def pmul' (N w X Y : ℕ) : ℕ := pmul N w (X % (2^w)^N) (Y % (2^w)^N)

theorem pmul'_lt (N w X Y : ℕ) : pmul' N w X Y < (2^w)^N :=
  pmul_lt N w _ _

theorem pmul_spec' (hw : 0 < w)
    (h : ∀ i < N, ∀ j < N, digit (2^w) X i * digit (2^w) Y j < 2^w)
    (i : ℕ) (hi : i < N) :
    digit (2^w) (pmul' N w X Y) i = digit (2^w) X i * digit (2^w) Y i := by
  have pos : 0 < (2^w)^N := Nat.pow_pos (Nat.two_pow_pos _)
  have eq (A j : ℕ) (hj : j < N) : digit (2^w) (A % (2^w)^N) j = digit (2^w) A j := by
    simpa only [pow_zero,Nat.div_one,zero_add] using
      shifted_digit (Q:=2^w) (X:=A) (c:=0) hj
  rw [pmul',pmul_spec hw (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) _ i hi,eq X i hi,eq Y i hi]
  intro a ha b hb
  rw [eq X a ha,eq Y b hb]
  exact h a ha b hb

#print axioms pmul_spec'
#print axioms pmul_lt
#print axioms pmul_spec
end E1189.Packed
