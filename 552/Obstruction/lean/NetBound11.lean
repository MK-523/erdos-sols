import Band11
import BallLabel11
import BallOne11
import BallArith11

namespace E552.Ball
open E552.Counting

variable {k N c d r m b B t a : Nat} {G : Rows} {L : List Rows}

theorem around (kp : 0<k) (hd : k=d+c) (s : Simple N G)
    (deg : ∀ x, x<N → (G x).length ≤ k) (all : ∀ R ∈ L, Simple N R) :
    ∃ M : List Rows, M.length ≤ L.length*(2^(N*c+r) * ((2*k)^r*2^N)) ∧
      (∀ J ∈ M, Cover.Valid N d J ∧ Cover.Sub N J G) ∧
      ∀ R ∈ L, ∀ H, Cover.Valid N d H → Cover.Sub N H G → Reg.diff N R H ≤ 2*r →
        Reg.diff N H R ≤ 2*r → ∃ J ∈ M, Cover.Same N H J := by
  induction L with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons R L ih =>
    obtain ⟨A,la,va,ca⟩ := one (r:=r) kp hd s deg (all R (by simp))
    obtain ⟨M,lm,vm,cm⟩ := ih (fun v hv => all v (List.mem_cons_of_mem _ hv))
    refine ⟨A++M,?_,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]
      omega
    · intro J hj
      exact (List.mem_append.mp hj).elim (va J) (vm J)
    · intro T hT H v sub l u
      rcases List.mem_cons.mp hT with eq|hin
      · subst T
        obtain ⟨J,hj,e⟩ := ca H v sub l u
        exact ⟨J,List.mem_append.mpr (.inl hj),e⟩
      · obtain ⟨J,hj,e⟩ := cm T hin H v sub l u
        exact ⟨J,List.mem_append.mpr (.inr hj),e⟩

/-- Any covering list, even with arbitrary centers and independent
relabelings, must be exponentially large. -/
theorem boundMany {v : Nat} (sg : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=k-b)
    (cl : Frame.Classes (k^2) (k-b) (2*(b-B)) G)
    (Bb : B<b) (room : 2*m+b+2≤c) (large : floorK b c t ≤ k) (par : k^2*(k-c)%2=0)
    (mp : a+2+v≤m) (big : (32*c*c*c)^m*2^(c+2*a+1)≤k^v)
    (cover : Net (k^2) (a*k^2) (Within k c B b t G) L) :
    k^((m-a-2-v)*k^2) ≤ L.length := by
  have kp : 0<k := by unfold floorK at large; omega
  obtain ⟨S,len,ok,full⟩ := label cover
  have up (x) (hx : x<k^2) := Nat.le_trans (Nat.le_of_eq (deg x hx)) (Nat.sub_le k b)
  obtain ⟨M,lm,vm,cm⟩ := around (r:=a*k^2) kp
    (show k=k-c+c by unfold floorK at large; omega) sg up ok
  apply absorbMany rfl kp big mp
  refine Nat.le_trans (band sg u deg cl Bb room large par vm ?_)
    (Nat.mul_le_mul_left _ (Nat.le_trans lm (Nat.mul_le_mul_right _ len)))
  intro H h
  obtain ⟨R,hr,j,f⟩ := full H h h.1.1
  exact cm R hr H ⟨h.1.1,h.1.2.1,h.1.2.2.1⟩ h.2 j f

theorem bound (sg : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=k-b)
    (cl : Frame.Classes (k^2) (k-b) (2*(b-B)) G)
    (Bb : B<b) (room : 2*m+b+2≤c) (large : floorK b c t ≤ k) (par : k^2*(k-c)%2=0)
    (mp : a+3≤m) (big : (32*c*c*c)^m*2^(c+2*a+1)≤k)
    (cover : Net (k^2) (a*k^2) (Within k c B b t G) L) :
    k^((m-a-3)*k^2) ≤ L.length := by
  exact boundMany (v:=1) sg u deg cl Bb room large par mp (by simpa using big) cover

end E552.Ball
#print axioms E552.Ball.bound
