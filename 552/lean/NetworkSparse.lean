import PresSplit
import BlockCauchy
import BlockThreshold

namespace E552.Network
open E552.PosSpec E552.Defect E552.Block
variable {k a c m s t l : Nat} {X Y P : List Nat} {G : Rows}

/-- Uniformly against every small set, including sets chosen after H. -/
def Sparse (k c m : Nat) (G H : Rows) : Prop :=
  ∀ x, x<k^2 → ∀ Y : List Nat, Y.Nodup → Valid (k^2) Y → Y.length ≤ c →
    100*(m+1)*S (Pres.Minus G H x) (hits (D (k^2) G) Y) ≤ 3*c^2

private theorem rest (big : start a m ≤ c) (sm : s=rate m)
    (q : l=(c-a-201)/(s+1)) (sl : t=s*l) : s*(c-t) ≤ 2*c := by
  have tc := limits big sm q sl
  unfold start at big
  dsimp only at big
  rw [← sm] at big
  have z : s*(c-t) ≤ s*(l+(2*a+209+2*s)) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add s l] at z
  omega

private theorem extend (X P : List Nat) (nx : X.Nodup) (np : P.Nodup)
    (sub : X ⊆ P) (cap : P.length ≤ c) (f : Nat → Nat) (bd : ∀ i, f i ≤ c) :
    S P f ≤ S X f + (c-X.length)*c := by
  have b : S P (fun i => f i + (if i ∈ X then c else 0)) ≤
      S P (fun i => (if i ∈ X then f i else 0) + c) := by
    refine S_le fun i _ => ?_
    split <;> have := bd i <;> omega
  rw [S_add,S_add,← S_sub nx np sub (fun _ => c),← S_sub nx np sub f,
    S_const,S_const] at b
  have h := Nat.mul_le_mul_right c cap
  rw [Nat.sub_mul]
  omega

theorem sparse_bound (big : start a m ≤ c) (sm : s=rate m)
    (q : l=(c-a-201)/(s+1)) (sl : t=s*l)
    (nx : X.Nodup) (bx : Valid (k^2) X) (tx : X.length=t)
    (np : P.Nodup) (sub : X ⊆ P) (cap : P.length ≤ c)
    (cx : cost (k^2) G c X ≤ budget a s*(t*t))
    (ny : Y.Nodup) (by' : Valid (k^2) Y) (cy : Y.length ≤ c) :
    s*S P (hits (D (k^2) G) Y) ≤ 3*c^2 := by
  have z := capped_cauchy (G:=G) nx bx ny by' cy
  dsimp only at z
  rw [hits_swap (simple_D (k^2) G) by' bx] at z
  have tc := limits big sm q sl
  have small := Nat.mul_le_mul_right c (rest big sm q sl)
  rw [Nat.mul_assoc s, Nat.mul_assoc 2] at small
  unfold start at big
  dsimp only at big
  rw [← sm] at big
  have hh := Nat.mul_le_mul_left s (show 2 ≤ 2*a+209+2*s by omega)
  rw [Nat.mul_two] at hh
  have b := selection_error cy tc.2.1 (by omega) (show s*s*(2*budget a s) ≤ c by omega)
    (Nat.le_trans z (Nat.mul_le_mul_left _ (Nat.add_le_add_left cx _)))
  have d := Nat.mul_le_mul_left s (extend X P nx np sub cap (hits (D (k^2) G) Y)
    (fun _ => Nat.le_trans List.filter_sublist.length_le cy))
  rw [tx,Nat.mul_add] at d
  rw [Nat.pow_two c]
  omega

#print axioms sparse_bound
end E552.Network
