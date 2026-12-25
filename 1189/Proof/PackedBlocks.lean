import PackedAny
import PackedLogic
namespace E1189.Packed
open Finset
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {N b s i j w k t x y r : ℕ}

def edge (s j : ℕ) := j*s + (s-1)
theorem inner_lt (hj : j < N) (hi : i < b) : j*b+i < N*b := by
  have l := Nat.mul_le_mul_right b hj
  rw [Nat.succ_mul] at l
  omega
theorem edge_lt (hs : 0 < s) (hj : j < N) : edge s j < N*s :=
  inner_lt hj (by omega)
theorem edge_div (j : ℕ) (hs : 0 < s) : edge s j / s = j := by
  rw [edge,Nat.add_comm,Nat.add_mul_div_right _ _ hs,Nat.div_eq_of_lt (by omega),zero_add]
theorem edge_rem (j : ℕ) (hs : 0 < s) : edge s j % s = s-1 := by
  rw [edge,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega)]

def marker (N s : ℕ) := stripe (N*s) s 1 (s-1)

theorem marker_spec (hs : 0 < s) (ht : t < N*s) :
    (marker N s).testBit t = true ↔ t % s = s-1 := by
  simpa only [marker,Nat.div_one] using
    (stripe_spec (s:=1) (r:=s-1) Nat.one_pos hs (by omega) ht)

def collapse (N b s w : ℕ) :=
  anyBit N (b*s) (marker (N*b) s &&& w)

theorem collapse_spec (hs : 0 < s) (hb : 0 < b) (hj : j < N) :
    (collapse N b s w).testBit (edge (b*s) j) = true ↔
      ∃ i < b, w.testBit (edge s (j*b+i)) = true := by
  rw [collapse,edge,anyBit_spec (Nat.mul_pos hb hs) hj]
  constructor
  · rintro ⟨u,hu,hw⟩
    have lt := inner_lt hj hu
    rw [←Nat.mul_assoc N] at lt
    rw [band_spec,marker_spec hs lt,←Nat.mul_assoc,Nat.mul_add_mod_self_right] at hw
    refine ⟨u/s,(Nat.div_lt_iff_lt_mul hs).mpr hu,?_⟩
    have eq : edge s (j*b+u/s) = j*b*s+u := by
      rw [edge,Nat.add_mul,Nat.add_assoc,←hw.1,Nat.mul_comm (u/s),Nat.div_add_mod]
    rw [eq]
    exact hw.2
  rintro ⟨i,hi,hw⟩
  refine ⟨edge s i,edge_lt hs hi,?_⟩
  have eq : j*(b*s)+edge s i = edge s (j*b+i) := by
    rw [edge,edge,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]
  rw [eq,band_spec,marker_spec hs (edge_lt hs (inner_lt hj hi))]
  exact ⟨edge_rem _ hs,hw⟩

def every (N b s w : ℕ) :=
  rev (N*(b*s)) (collapse N b s (rev (N*b*s) w))

theorem every_spec (hs : 0 < s) (hb : 0 < b) (hj : j < N) :
    (every N b s w).testBit (edge (b*s) j) = true ↔
      ∀ i < b, w.testBit (edge s (j*b+i)) = true := by
  rw [every,rev_spec (edge_lt (Nat.mul_pos hb hs) hj),collapse_spec hs hb hj]
  simp only [not_exists,not_and]
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [rev_spec (edge_lt hs (inner_lt hj hi)),not_not]

#print axioms collapse_spec
#print axioms every_spec
end E1189.Packed
