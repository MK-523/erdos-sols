import ThinPair
namespace E552.Thin
open E552.Defect E552.Reg E552.PosComb
variable {N k a h d c x : Nat} {G R H : Rows} {A B : List Nat}

theorem max_connected (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ v, v<k^2 → (G v).length = k-a)
    (t : Simple (k^2) H) (sub : ∀ v, v<k^2 → H v ⊆ G v)
    (reg : ∀ v, v<k^2 → (H v).length = d)
    (sr : ∀ v, v<k^2 → H v ⊆ R v)
    (ac : 4*a+1000 ≤ c) (ck : c ≤ k) (dk : d = k-c)
    (large : largeEnough k c) (split : SplitAll (k^2) d R H) :
    MaxConnected (k^2) d H := by
  have uh : UniqueCommon (k^2) H := by
    intro v hv w hw ne i iv iw j jv jw
    exact u v hv w hw ne i (sub v hv iv) (sub w hw iw) j (sub v hv jv) (sub w hw jw)
  have main (A B : List Nat) (h : Nat) (na : A.Nodup) (ba : Valid (k^2) A)
      (nb : B.Nodup) (bb : Valid (k^2) B) (sep : Separated H A B)
      (size : A.length+B.length+h=k^2) (pa : 0<A.length) (ab : A.length ≤ B.length) :
      k^2+d ≤ h + d*d + 1 := by
    apply Nat.le_of_not_lt
    intro bad
    have cheap : h ≤ (2*c+300)*k := by
      have bound := small_loss ck dk
      have := Nat.mul_le_mul_right k (show 2*c+1 ≤ 2*c+300 by omega)
      omega
    have few' := few s u deg t sub reg ac ck (by omega) large na ba nb bb sep size ab cheap
    have r := side_bound t uh reg ba nb bb sep pa
    have two : A.length=2 := by omega
    have pair : ∃ x y, A = [x,y] := by
      cases A with
      | nil => simp at two
      | cons x L =>
        rw [List.length_cons] at two
        obtain ⟨y,e⟩ := List.length_eq_one_iff.mp (show L.length = 1 by omega)
        exact ⟨x,y,by rw [e]⟩
    obtain ⟨x,y,rfl⟩ := pair
    have lt := top_pair t uh reg sr split (x:=x) (y:=y) (by simpa using na)
      (ba x (by simp)) (ba y (by simp)) nb bb sep
    omega
  intro A B h na ba nb bb sep size pa pb
  rcases Nat.le_total A.length B.length with ab|ab
  · exact main A B h na ba nb bb sep size pa ab
  · exact main B A h nb bb na ba sep.symm (by omega) pb ab

end E552.Thin
