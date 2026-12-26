import ThinBound

namespace E552.Thin
open E552.Defect E552.Reg E552.PosComb
variable {k g d h w p j a m : Nat} {G H : Rows} {A B : List Nat}

private theorem increasing (pos : 0<p) (ja : j ≤ a)
    (bd : a*(p*p) ≤ m*(a+p)) :
    j*(p*p) ≤ m*(j+p) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a+p by omega)
  calc
    _ = (j*a+j*p)*(p*p) := by rw [← Nat.mul_add]; ac_rfl
    _ ≤ (a*j+a*p)*(p*p) := Nat.mul_le_mul_right _ (by
      rw [Nat.mul_comm j a]; exact Nat.add_le_add_left (Nat.mul_le_mul_right p ja) _)
    _ = (a*(p*p))*(j+p) := by rw [← Nat.mul_add]; ac_rfl
    _ ≤ (m*(a+p))*(j+p) := Nat.mul_le_mul_right _ bd
    _ = _ := by ac_rfl

/-- Expansion profile for all cuts up to a prescribed linear size.
The loss p is the number of deleted edges per vertex. -/
theorem profile (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=g)
    (t : Simple (k^2) H) (sub : ∀ x, x<k^2 → H x ⊆ G x)
    (reg : ∀ x, x<k^2 → (H x).length=d)
    (dp : g = d+p) (pos : 0 < p)
    (low : k ≤ g+w) (high : g ≤ k) (large : 64*(w+1)*(w+1) < k)
    (na : A.Nodup) (ba : Valid (k^2) A) (nb : B.Nodup) (bb : Valid (k^2) B)
    (sep : Separated H A B) (size : A.length+B.length+h=k^2)
    (ab : A.length ≤ B.length) (ja : j ≤ A.length) (cheap : h ≤ w*k) :
    j*(p*p)*k < (h+k)*(j+p) := by
  obtain ⟨m,am,one,two⟩ := two_layers s u deg t sub reg dp pos na ba nb bb sep size
  have mk := small_image size ab low high large cheap am two
  calc
    _ ≤ m*(j+p)*k := Nat.mul_le_mul_right k (increasing pos ja one)
    _ = m*k*(j+p) := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_right mk (by omega)

/-- A smaller side of size at least j forces h > wk whenever
w < j p²/(j+p), for sufficiently large square order k². -/
theorem profile_threshold (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=g)
    (t : Simple (k^2) H) (sub : ∀ x, x<k^2 → H x ⊆ G x)
    (reg : ∀ x, x<k^2 → (H x).length=d)
    (dp : g = d+p) (pos : 0 < p)
    (low : k ≤ g+w) (high : g ≤ k) (large : 64*(w+1)*(w+1) < k)
    (na : A.Nodup) (ba : Valid (k^2) A) (nb : B.Nodup) (bb : Valid (k^2) B)
    (sep : Separated H A B) (size : A.length+B.length+h=k^2)
    (ab : A.length ≤ B.length) (ja : j ≤ A.length) (cap : w*(j+p) < j*(p*p)) :
    w*k < h := by
  apply Nat.lt_of_not_ge
  intro cheap
  obtain ⟨m,am,one,two⟩ := two_layers s u deg t sub reg dp pos na ba nb bb sep size
  have mk := small_image size ab low high large cheap am two
  have mw : m ≤ w := by
    have e : m < w+1 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=k)
      rw [Nat.add_mul,Nat.one_mul]
      omega
    omega
  exact Nat.not_lt_of_ge (Nat.le_trans (increasing pos ja one)
    (Nat.mul_le_mul_right (j+p) mw)) cap

end E552.Thin
