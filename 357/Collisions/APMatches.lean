import Progression
import APLabels
import CellCount

/-! Equal sums of two centered runs in one residue class. A clean
cell excludes insertions between consecutive progression terms. -/
namespace Credit357
open Finset
set_option maxHeartbeats 3400000
variable {S : ℕ → ℕ} {m n d r a b Q k t : ℕ}

def shiftBy (r Q : ℕ) := 2*r*Q
def arm (d Q k : ℕ) := oddLen d Q*k + d*Q

lemma arm_len (d Q k : ℕ) : 2*arm d Q k+1 = oddLen d Q*(2*k+1) := by
  unfold arm
  rw [Nat.mul_add (oddLen d Q) (2*k),Nat.mul_one,Nat.mul_left_comm (oddLen d Q) 2 k]
  have u : oddLen d Q = 2*(d*Q)+1 := by unfold oddLen; rw [Nat.mul_assoc 2 d Q]
  omega

lemma arm_room (d Q k : ℕ) : arm d Q k ≤ oddLen d Q*(k+1) := by
  unfold arm
  rw [Nat.mul_succ]
  have : d*Q ≤ oddLen d Q := by unfold oddLen; rw [Nat.mul_assoc 2 d Q]; omega
  omega

lemma center_formula (d Q r t : ℕ) :
    d*(oddLen d Q*t+shiftBy r Q)+r = oddLen d Q*(d*t+r) := by
  have e : d*shiftBy r Q+r = oddLen d Q*r := by
    unfold shiftBy oddLen
    rw [Nat.add_mul, Nat.one_mul]
    congr 1
    ac_rfl
  rw [Nat.mul_add d, Nat.add_assoc, e, Nat.mul_add (oddLen d Q),
    Nat.mul_left_comm d (oddLen d Q) t]

lemma enlarged_window (g : Increasing S m n) (dp : 0 < d) {x h c : ℕ}
    (fit : h ≤ c) (size : c ≤ x)
    (full : ∀ y ∈ Icc (x-c) (x+c), cleanCell S m d r y) :
    ∃ i, i+(2*h+1) ≤ m ∧ S (i+(2*h+1))-S i = (2*h+1)*(d*x+r) ∧
      S (i+h+1)-S (i+h) = d*x+r := by
  apply centered_cell g dp (fit.trans size)
  intro y hy
  have := mem_Icc.mp hy
  exact full y (mem_Icc.mpr (by omega))

def recoverLocation (S : ℕ → ℕ) (d r Q k : ℕ) (x : Pair) : ℕ :=
  let j := x.1 + arm d (Q+1) k
  ((S (j+1)-S j)/oddLen d Q - r)/d

noncomputable def tests (S : ℕ → ℕ) (m d r a b Q k : ℕ) :=
  cellSet (cleanCell S m d r) a b (oddLen d Q) (oddLen d (Q+1))
    (shiftBy r Q) (shiftBy r (Q+1)) k

theorem ap_matches (g : Increasing S m n) (dp : 0 < d) (qp : 1 ≤ Q) :
    (tests S m d r a b Q k).card ≤ (cellMultiplier S m d Q k).card := by
  classical
  have sub : tests S m d r a b Q k ⊆
      (cellMultiplier S m d Q k).image (recoverLocation S d r Q k) := by
    intro t ht
    obtain ⟨_,long,lo,hi⟩ := mem_cellSet.mp ht
    have room := Nat.mul_le_mul (odd_upper d qp) (le_refl (k+1))
    rw [Nat.mul_comm 3 (oddLen d Q), Nat.mul_assoc] at room
    have range₁ := room.trans (Nat.mul_le_mul_left (oddLen d Q) long)
    have range₂ := range₁.trans (Nat.mul_le_mul_right t (odd_order dp Q).le)
    have fit := (arm_room d Q k).trans (Nat.mul_le_mul_right (k+1) (odd_order dp Q).le)
    obtain ⟨i,im,low,center⟩ := enlarged_window g dp (arm_room d (Q+1) k)
      (range₁.trans (Nat.le_add_right _ _)) lo
    obtain ⟨j,jm,high,_⟩ := enlarged_window g dp fit (range₂.trans (Nat.le_add_right _ _)) hi
    rw [arm_len] at im low jm high
    rw [center_formula] at low high center
    have eq : S (i+oddLen d (Q+1)*(2*k+1))-S i =
        S (j+oddLen d Q*(2*k+1))-S j := by
      rw [low,high]
      ac_rfl
    refine mem_image.mpr ⟨_,cell_member (Q:=Q) g dp rfl rfl im jm eq,?_⟩
    change ((S (i+arm d (Q+1) k+1)-S (i+arm d (Q+1) k))/oddLen d Q-r)/d = t
    rw [center,Nat.mul_div_cancel_left _ (odd_pos _ _),Nat.add_sub_cancel,
        Nat.mul_div_cancel_left _ dp]
  exact (card_le_card sub).trans card_image_le

#print axioms ap_matches
end Credit357
