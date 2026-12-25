import Erdos1189

/-!
# Integer contractions for minimal covering supports

A signed sum of weighted vectors is represented by its additive action
on a test function. Multiplication pairs each weight-vector with every
weight-vector of the other input, multiplying entries coordinatewise.
The degree-k test is computed by the elementary symmetric recurrence.
None of the functions that form the circuit runs the subset test.
-/

namespace E1189.Contraction
open Finset
abbrev Row := ℕ → ℤ
abbrev Form := (Row → ℤ) →+ ℤ

def mon (S : Finset ℕ) : Row → ℤ := fun f => ∏ d ∈ S, f d
def coeff (Q : Form) (S : Finset ℕ) : ℤ := Q (mon S)

def scalar (n : ℤ) : Form where
  toFun F := n * F (fun _ => 1)
  map_zero' := by simp
  map_add' := by intros; simp [mul_add]

def pair (P Q : Form) : Form where
  toFun F := P (fun f => Q (fun g => F (fun d => f d * g d)))
  map_zero' := by
    change P (fun _ => Q 0) = 0
    rw [map_zero]
    exact map_zero P
  map_add' := by
    intro F G
    change P (fun f => Q ((fun g => F (fun d => f d * g d)) +
      (fun g => G (fun d => f d * g d)))) = _ + _
    simp_rw [map_add]
    exact map_add P _ _

def changeAt (Q : Form) (d : ℕ) (b : ℤ) : Form where
  toFun F := Q (fun f => F (fun i => if i = d then b else f i))
  map_zero' := map_zero Q
  map_add' F G := map_add Q (fun f => F (fun i => if i = d then b else f i))
    (fun f => G (fun i => if i = d then b else f i))

@[simp] theorem coeff_scalar (n : ℤ) (S : Finset ℕ) : coeff (scalar n) S = n := by
  simp [coeff, scalar, mon]

@[simp] theorem coeff_sub (P Q : Form) (S : Finset ℕ) :
    coeff (P - Q) S = coeff P S - coeff Q S := by rfl

theorem pull (P : Form) (n : ℤ) (F : Row → ℤ) :
    P (fun f => n * F f) = n * P F := by
  rw [← show n • F = fun f => n * F f from by ext f; rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_id]]
  rw [map_zsmul, zsmul_eq_mul, Int.cast_id]

@[simp] theorem coeff_pair (P Q : Form) (S : Finset ℕ) :
    coeff (pair P Q) S = coeff P S * coeff Q S := by
  change P (fun f => Q (fun g => ∏ d ∈ S, f d * g d)) = P (mon S) * Q (mon S)
  simp_rw [prod_mul_distrib]
  change P (fun f => Q (fun g => mon S f * mon S g)) = _
  simp_rw [pull Q]
  rw [mul_comm (P (mon S)), ← pull P]
  congr 1
  funext f
  exact mul_comm _ _

theorem coeff_change (P : Form) (S : Finset ℕ) (d : ℕ) (b : ℤ) :
    coeff (changeAt P d b) S =
    if d ∈ S then b * coeff P (S.erase d) else coeff P S := by
  change P (fun f => ∏ i ∈ S, if i = d then b else f i) = _
  split
  next h =>
    rw [coeff, ← pull]
    congr 1
    funext f
    rw [← mul_prod_erase _ _ h, if_pos rfl, mon]
    congr 1
    exact prod_congr rfl (fun i hi => if_neg (mem_erase.mp hi).1)
  next h =>
    unfold coeff mon
    congr 1
    funext f
    exact prod_congr rfl fun i hi => if_neg (by rintro rfl; contradiction)

def gate (Q : Form) : ℕ → Form
  | 0 => scalar 1
  | n+1 => pair (scalar (n+1) - Q) (gate Q n)

theorem coeff_gate (Q : Form) (S : Finset ℕ) (n : ℕ) :
    coeff (gate Q n) S = ∏ i ∈ range n, ((i:ℤ) + 1 - coeff Q S) := by
  induction n with
  | zero => simp [gate]
  | succ n ih => rw [gate, coeff_pair, coeff_sub, coeff_scalar, ih, prod_range_succ, mul_comm]

def scale (n : ℕ) : ℤ := ∏ i ∈ range n, ((i:ℤ)+1)

theorem scale_pos (n : ℕ) : 0 < scale n := by
  induction n with
  | zero => simp [scale]
  | succ n ih =>
    rw [scale, prod_range_succ]
    exact mul_pos ih (by omega)

theorem gate_eval (Q : Form) (S : Finset ℕ) (n : ℕ)
    (lo : 0 ≤ coeff Q S) (hi : coeff Q S ≤ n) :
    coeff (gate Q n) S = if coeff Q S = 0 then scale n else 0 := by
  rw [coeff_gate]
  split
  next h => simp [h, scale]
  next h => exact prod_eq_zero (i := (coeff Q S).toNat - 1) (mem_range.mpr (by omega)) (by omega)

def elem : List ℕ → ℕ → Row → ℤ
  | [], k, _ => if k = 0 then 1 else 0
  | _ :: _, 0, _ => 1
  | d :: ds, k+1, f => elem ds (k+1) f + f d * elem ds k f

theorem elem_eq (ds : List ℕ) (hn : ds.Nodup) (k : ℕ) (f : Row) :
    elem ds k f = ∑ S ∈ ds.toFinset.powersetCard k, mon S f := by
  induction ds generalizing k with
  | nil =>
    cases k with
    | zero => simp [elem, mon]
    | succ k => simp [elem, (powersetCard_eq_empty (s := (∅:Finset ℕ)) (n := k+1)).mpr (by simp)]
  | cons d ds ih =>
    obtain ⟨h,hn⟩ := List.nodup_cons.mp hn
    have hd : d ∉ ds.toFinset := by simpa
    cases k with
    | zero => simp [elem, mon]
    | succ k =>
      have notmem : ∀ S ∈ ds.toFinset.powersetCard k, d ∉ S :=
        fun S hS h' => hd ((mem_powersetCard.mp hS).1 h')
      have dis : Disjoint (ds.toFinset.powersetCard (k+1))
          ((ds.toFinset.powersetCard k).image (insert d)) := by
        rw [disjoint_left]
        rintro S hS hT
        obtain ⟨T,_,rfl⟩ := mem_image.mp hT
        exact hd ((mem_powersetCard.mp hS).1 (mem_insert_self _ _))
      have inj : Set.InjOn (insert d) (↑(ds.toFinset.powersetCard k) : Set (Finset ℕ)) := by
        intro V hV W hW he
        simpa [notmem V hV, notmem W hW] using congrArg (fun T : Finset ℕ => T.erase d) he
      rw [elem, ih hn, ih hn, List.toFinset_cons, powersetCard_succ_insert hd, sum_union dis,
          sum_image inj, mul_sum]
      congr 1
      exact sum_congr rfl fun S hS => (prod_insert (f:=f) (notmem S hS)).symm

def degree (Q : Form) (U : Finset ℕ) (k : ℕ) := Q (elem (elems U) k)

theorem degree_eq (Q : Form) (U : Finset ℕ) (k : ℕ) :
    degree Q U k = ∑ S ∈ U.powersetCard k, coeff Q S := by
  have e : (elems U).toFinset = U := by ext; simp
  have t : elem (elems U) k = ∑ S ∈ U.powersetCard k, mon S := by
    funext f
    rw [elem_eq _ (elems_nodup U), e, sum_apply]
  rw [degree, t, map_sum]
  rfl

end E1189.Contraction
