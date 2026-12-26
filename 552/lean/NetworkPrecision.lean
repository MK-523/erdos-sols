import NetworkBands
import NetworkExact

namespace E552.Network
open E552.Defect E552.PosSpec E552.Block
variable {k m c a : Nat} {G H : Rows}

def accuracy (m : Nat) := 25*m+24

private theorem deficit {p v E : Nat} (ac : start a m ≤ c)
    (pp : p=c-a) (e : 100*(m+1)*E ≤ 3*c^2)
    (raw : p*p ≤ v+E+(p+p)) :
    accuracy m * c^2 ≤ (accuracy m+1)*v := by
  have ac' := ample ac
  have e₁ := Nat.mul_le_mul_right c (show c≤p+a by omega)
  have e₂ := Nat.mul_le_mul_left p (show c≤p+a by omega)
  have e₃ := Nat.mul_le_mul_right a (show p≤c by omega)
  rw [Nat.add_mul] at e₁
  rw [Nat.mul_add] at e₂
  rw [Nat.mul_comm c a] at e₃
  have loss : c^2 ≤ v + E + (2*a+2)*c := by
    rw [Nat.pow_two,Nat.add_mul (2*a),Nat.mul_assoc 2 a]
    omega
  have scale : 100*(m+1)*(2*a+2) ≤ c := by
    unfold start at ac
    dsimp only at ac
    have t := Nat.mul_le_mul_left (rate m) (show 2*a+2 ≤ 2*a+209+2*rate m by omega)
    unfold rate at *
    omega
  have err := Nat.mul_le_mul_right c scale
  rw [Nat.mul_assoc, ← Nat.pow_two] at err
  have cmp := Nat.mul_le_mul_left (100*(m+1)) loss
  rw [Nat.mul_add (100*(m+1)), Nat.mul_add (100*(m+1))] at cmp
  have mid : 100*(m+1)*c^2 ≤ 100*(m+1)*v+4*c^2 := by omega
  unfold accuracy
  simp only [Nat.mul_add 100 m 1, Nat.mul_one,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at mid ⊢
  omega

/-- Against all pairs at once, at most 1/(25*(m+1)) of c² is lost
    after accounting for the g-2 targets on reciprocal arcs. -/
theorem precise (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=k-a)
    (sh : Simple (k^2) H) (sub : ∀ x, x<k^2 → H x ⊆ G x)
    (reg : ∀ x, x<k^2 → (H x).length=k-c)
    (ac : start a m ≤ c) (ck : c+2≤k)
    (bs : Bands k c m a (L (k^2) G H)) (sp : Sparse k c m G H) :
    Bands k c (accuracy m) a (L (k^2) G H) ∧ DirectedBound k c (accuracy m) G H := by
  have ac' := ample ac
  have eq : k-a = k-c+(c-a) := by omega
  obtain ⟨simpP,lP⟩ := Pres.minus s sh sub
  suffices pt : Bands k c (accuracy m) a (L (k^2) G H) by
    refine ⟨pt,?_⟩
    intro x xb y yb ne
    obtain ⟨v,h,lo,_⟩ := pt x xb y yb ne
    exact Nat.le_trans lo (Nat.mul_le_mul_left _ (show v ≤ hits (L (k^2) G H)
      (L (k^2) G H x) y by omega))
  intro x xb y yb ne
  obtain ⟨v,h,_,hi⟩ := bs x xb y yb ne
  refine ⟨v,h,?_,hi⟩
  have len := lP y yb
  rw [deg y yb,reg y yb] at len
  have b := sp x xb _ (simpP.nodup y yb) (simpP.bound y yb) (by omega)
  refine deficit ac (p:=c-a) rfl b ?_
  have id := exact_overlap s u deg sh sub reg eq xb yb ne
  change overlap (k^2) G H x y = v + _ at h
  rw [h] at id
  by_cases hx : y ∈ L (k^2) G H x <;> by_cases hy : x ∈ L (k^2) G H y <;>
    simp only [hx,hy,and_self,and_false,false_and,if_true,if_false] at id <;> omega

#print axioms precise
end E552.Network
