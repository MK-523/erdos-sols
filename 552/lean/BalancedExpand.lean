import BatchHall

namespace E552.Balanced
open E552.Defect

variable {N k g a w m : Nat} {A D Z : List Nat} {G R : Rows}

private theorem cauchy (L : List Nat) (f : Nat → Nat) :
    S L f * S L f ≤ L.length * S L (fun x => f x * f x) := by
  have h : S L (fun x => S L (fun y => f x * f y + f x * f y)) ≤
      S L (fun x => S L (fun y => f x * f x + f y * f y)) :=
    S_le fun x _ => S_le fun y _ => (square (f x) (f y)).1
  have t : S L (fun x => f x * S L f) = S L f * S L f := by
    rw [← S_mul]
    exact S_eq fun _ _ => Nat.mul_comm _ _
  simp only [S_add, S_const, S_mul, t] at h
  omega

private theorem second (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x < N → (G x).length = g) (nd : Z.Nodup) (bd : Valid N Z) :
    S (V N) (fun y => hits G Z y * hits G Z y) ≤ Z.length*(Z.length+(g-1)) := by
  rw [← weighted s bd, ← S_const]
  refine S_le fun x hx => ?_
  have xb := bd x hx
  rw [hits_swap s (s.bound x xb) bd]
  have sub : [x] ⊆ Z := by simp [hx]
  have h : S Z (hits G (G x)) ≤ S Z (fun y =>
      1 + if y ∈ [x] then g-1 else 0) := by
    refine S_le fun y hy => ?_
    by_cases e : x = y
    · subst y
      rw [if_pos (by simp)]
      have le : hits G (G x) x ≤ (G x).length := List.filter_sublist.length_le
      rw [deg x xb] at le
      omega
    · exact Nat.le_trans (common_le_one s u xb (bd y hy) e) (Nat.le_add_right _ _)
  rw [S_add, S_const, Nat.mul_one, ← S_sub (by simp) nd sub (fun _ => g-1),
    S_const, List.length_cons, List.length_nil, Nat.one_mul] at h
  exact h

private theorem local_second (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g)
    (na : A.Nodup) (ba : Valid N A) (nd : D.Nodup) (bd : Valid N D) :
    S D (hits G A) * S D (hits G A) ≤ D.length*(A.length*(A.length+g)) := by
  refine Nat.le_trans (cauchy D (hits G A)) (Nat.mul_le_mul_left _ ?_)
  have sub : D ⊆ V N := fun _ h => List.mem_range.mpr (bd _ h)
  rw [S_sub nd List.nodup_range sub]
  refine Nat.le_trans ?_ (Nat.le_trans (second s u deg na ba)
    (Nat.mul_le_mul_left A.length (Nat.add_le_add_left (Nat.sub_le g 1) _)))
  exact S_le fun _ _ => by split <;> omega

private theorem number {b d t : Nat} (wp : 0<w) (small : d<b)
    (mass : b*((w-1)*g) ≤ w*t) (moment : t*t ≤ d*(b*(b+g))) :
    w*(g*g) ≤ w*(d+g)+2*(g*g) := by
  have bp : 0 < b := by omega
  have sq : ((w-1)*g)*((w-1)*g) ≤ w*(w*(d+g)) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos bp bp)
    calc
      _ = b*((w-1)*g)*(b*((w-1)*g)) := by ac_rfl
      _ ≤ w*t*(w*t) := Nat.mul_le_mul mass mass
      _ = w*(w*(t*t)) := by ac_rfl
      _ ≤ w*(w*(d*(b*(b+g)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ moment)
      _ ≤ w*(w*((d+g)*(b*b))) := by
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
        rw [Nat.add_mul,Nat.mul_add b,Nat.mul_add d]
        exact Nat.add_le_add_left (by
          have le := Nat.mul_le_mul_right (b*g) (Nat.le_of_lt small)
          exact Nat.le_trans le (Nat.le_of_eq (by ac_rfl))) _
      _ = _ := by ac_rfl
  have almost : w*w ≤ (w-1)*(w-1)+2*w := by
    have he := congrArg (fun t => t*t) (show w=(w-1)+1 by omega)
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at he
    omega
  apply Nat.le_of_mul_le_mul_left _ wp
  calc
    _ = w*w*(g*g) := by ac_rfl
    _ ≤ ((w-1)*(w-1)+2*w)*(g*g) := Nat.mul_le_mul_right _ almost
    _ = (w-1)*g*((w-1)*g)+w*(2*(g*g)) := by rw [Nat.add_mul]; ac_rfl
    _ ≤ w*(w*(d+g))+w*(2*(g*g)) := Nat.add_le_add_right sq _
    _ = _ := (Nat.mul_add _ _ _).symm

private theorem sizes {d : Nat} (ga : g=k-a) (mp : 0<m)
    (large : 1000*m*(a+1) ≤ k)
    (le : 8*m*(g*g) ≤ 8*m*(d+g)+2*(g*g)) :
    m*(k^2) ≤ (m+1)*d := by
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at large
  have small := Nat.mul_le_mul (show 2*(8*m)*a ≤ k by
    rw [← Nat.mul_assoc,show 2*8=16 by decide,Nat.mul_assoc]; omega) (Nat.le_refl k)
  have ap : a ≤ m*a := by
    have h := Nat.mul_le_mul_right a mp
    rwa [Nat.one_mul] at h
  have gk : g ≤ k := by omega
  have diff : k*k ≤ g*g+2*(a*k) := by
    calc
      _ = g*k+a*k := by rw [← Nat.add_mul, show g+a=k by omega]
      _ ≤ g*(g+a)+a*k := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
      _ ≤ _ := by
        rw [Nat.mul_add,Nat.mul_comm g a]
        have := Nat.mul_le_mul_left a gk
        omega
  have step : 8*m*(k*k) ≤ 8*m*d+8*m*g+3*(k*k) := by
    rw [show 2*(8*m)*a*k=8*m*(2*(a*k)) by ac_rfl] at small
    have h := Nat.mul_le_mul_left (8*m) diff
    rw [Nat.mul_add] at h le
    have := Nat.mul_le_mul gk gk
    omega
  have few : (m+1)*(8*m*g) ≤ m*(k*k) := by
    rw [show (m+1)*(8*m*g)=m*((8*(m+1))*g) by ac_rfl]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) gk)
  have plus : (m+1)*(3*(k*k)) ≤ 7*m*(k*k) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have bound : 8*m*(m*(k*k)) ≤ 8*m*((m+1)*d) := by
    have h := Nat.mul_le_mul_left (m+1) step
    rw [Nat.mul_add, Nat.mul_add (m+1) (8*m*d),
      Nat.mul_left_comm (m+1) (8*m) d,
      Nat.mul_left_comm (m+1) (8*m) (k*k),
      Nat.add_mul m 1, Nat.one_mul, Nat.mul_add (8*m) (m*(k*k)),
      Nat.mul_assoc 8 m (k*k)] at h
    rw [Nat.mul_assoc 7] at plus
    omega
  rw [Nat.pow_two]
  exact Nat.le_of_mul_le_mul_left bound (Nat.mul_pos (by decide) mp)


/-- A subset of left vertices either reaches as many right vertices or
reaches a fraction at least m/(m+1) of the full right class. -/
theorem expand (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=g) (ga : g=k-a) (mp : 0<m)
    (large : 1000*m*(a+1) ≤ k) (sub : ∀ x, x<k^2 → R x ⊆ G x)
    (nd : ∀ x, x<k^2 → (R x).Nodup)
    (lo : ∀ x, x<k^2 → (8*m)*g ≤ (8*m)*(R x).length+g)
    (na : A.Nodup) (ba : Valid (k^2) A) (nd' : D.Nodup) (bd : Valid (k^2) D)
    (cov : ∀ x ∈ A, R x ⊆ D) :
    A.length ≤ D.length ∨ m*(k^2) ≤ (m+1)*D.length := by
  by_cases small : D.length < A.length
  · have wp : 0<8*m := by omega
    refine Or.inr (sizes ga mp large (number wp small ?_ (local_second s u deg na ba nd' bd)))
    rw [hits_swap s bd ba,← S_mul,← S_const]
    refine S_le fun x hx => ?_
    have xb := ba x hx
    have l : (R x).length ≤ hits G D x := by
      refine (nd x xb).length_le_of_subset ?_
      intro y hy
      exact List.mem_filter.mpr ⟨cov x hx hy,decide_eq_true (sub x xb hy)⟩
    have := lo x xb
    have := Nat.mul_le_mul_left (8*m) l
    rw [Nat.sub_mul,Nat.one_mul]
    omega
  · exact Or.inl (by omega)

end E552.Balanced
