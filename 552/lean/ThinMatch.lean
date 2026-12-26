import ThinCandidates
import ThinPathsBase

namespace E552.Thin
open E552.Defect E552.Reg E552.PosComb
variable {N k a h d c x y z : Nat} {G R H : Rows} {A B : List Nat}

theorem small_loss (ck : c ≤ k) (dk : d = k-c) :
    k^2+d ≤ d*d+(2*c+1)*k := by
  have e : k ≤ d+c := by omega
  have le : d ≤ k := by omega
  have sq : k*k ≤ d*d+(c+c)*k := by
    calc
      _ ≤ (d+c)*k := Nat.mul_le_mul_right _ e
      _ = k*d+c*k := by rw [Nat.add_mul,Nat.mul_comm d k]
      _ ≤ (d+c)*d+c*k := Nat.add_le_add_right (Nat.mul_le_mul_right _ e) _
      _ ≤ _ := by
        rw [Nat.add_mul, Nat.add_mul c c]
        have := Nat.mul_le_mul_left c le
        omega
  rw [Nat.pow_two,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  rw [Nat.add_mul] at sq
  omega

private theorem disjoint_size (na : A.Nodup) (ba : Valid N A)
    (nb : B.Nodup) (bb : Valid N B) (sep : Separated R A B) :
    A.length+B.length ≤ N := by
  have nd : (A++B).Nodup :=
    List.nodup_append.mpr ⟨na,nb,fun x hx y hy => (sep x hx y hy).1⟩
  have sb : (A++B) ⊆ V N := fun t ht => List.mem_range.mpr
    ((List.mem_append.mp ht).elim (ba t) (bb t))
  simpa [V] using nd.length_le_of_subset sb

set_option maxRecDepth 4096 in
theorem unique_candidate (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ v, v<k^2 → (G v).length = k-a)
    (t : Simple (k^2) R) (sub : ∀ v, v<k^2 → R v ⊆ G v)
    (reg : ∀ v, v<k^2 → (R v).length = d+100)
    (ac : 4*a+1000 ≤ c) (ck : c ≤ k) (dk : d = k-c)
    (large : largeEnough k c)
    (xb : x < k^2) (yb : y < k^2) (zb : z < k^2)
    (f : Candidate (k^2) d R x y) (q : Candidate (k^2) d R x z) : y = z := by
  obtain ⟨xy,B,nb,bb,sb,lb⟩ := f
  obtain ⟨xz,C,nc,bc,sc,lc⟩ := q
  have ur : UniqueCommon (k^2) R := by
    intro v hv w hw ne i iv iw j jv jw
    exact u v hv w hw ne i (sub v hv iv) (sub w hw iw) j (sub v hv jv) (sub w hw jw)
  obtain ⟨D,nd,bd,sep,le⟩ := intersect t ur reg xb nb bb sb nc bc sc
  apply Classical.byContradiction
  intro yz
  have na : [x,y,z].Nodup := by simp [xy,xz,yz]
  have ba : Valid (k^2) [x,y,z] := by simp [Valid,xb,yb,zb]
  have sz := disjoint_size na ba nd bd sep
  have h1 := small_loss ck dk
  have h2 : (d+100)*(d+100) ≤ d*d + 210*k := by
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm d 100]
    omega
  have near : k^2 ≤ D.length + (2*c+300)*k := by
    rw [Nat.add_mul,Nat.mul_assoc]
    rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at h1
    omega
  have far : [x,y,z].length ≤ D.length := by
    have kl : 2*c+300+3 ≤ k := by
      unfold largeEnough at large
      rw [Nat.mul_add] at large
      omega
    have big := Nat.mul_le_mul_right k kl
    rw [Nat.add_mul] at big
    rw [Nat.pow_two] at near
    simp
    omega
  let h := k^2-([x,y,z].length+D.length)
  have few' := few s u deg t sub reg ac ck (by omega) large na ba nd bd sep
    (show [x,y,z].length+D.length+h=k^2 by unfold h; omega) far (by unfold h; omega)
  simp at few'

end E552.Thin
