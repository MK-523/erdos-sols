import BatchHall

namespace E552.FastBlock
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

private theorem numerical {b d e : Nat} (gk : g ≤ k) (kg : k ≤ 2*g)
    (mk : 100*m ≤ k) (small : 100*m*b ≤ k^2) (mass : b*g ≤ 2*e)
    (upper : e*e ≤ d*(b*(b+g))) : b*m ≤ d := by
  apply Nat.le_of_not_gt
  intro bad
  have bp : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.zero_mul] at bad
    omega
  have low : g*g < 4*(m*(b+g)) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=b*b)
    calc
      _ = b*g*(b*g) := by ac_rfl
      _ ≤ (2*e)*(2*e) := Nat.mul_le_mul mass mass
      _ = 4*(e*e) := by change _ = (2*2)*(e*e); ac_rfl
      _ ≤ 4*(d*(b*(b+g))) := Nat.mul_le_mul_left _ upper
      _ < 4*(b*m*(b*(b+g))) := Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_right bad (Nat.mul_pos bp (by omega))) (by decide)
      _ = _ := by ac_rfl
  have mp : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.mul_zero] at bad
    omega
  have few : 100*(m*b) ≤ k*k := by
    rw [Nat.pow_two] at small
    rw [Nat.mul_assoc] at small
    exact small
  have alt := Nat.mul_le_mul mk gk
  rw [Nat.mul_assoc] at alt
  have top := Nat.mul_le_mul kg kg
  rw [Nat.mul_mul_mul_comm 2 g] at top
  rw [Nat.mul_add] at low
  omega

/-- A small left set reaches at least m times its size even if it can use
only half of each of its rows. -/
theorem repair_expansion (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=g) (gk : g≤k) (kg : k≤2*g) (mk : 100*m≤k)
    (sub : ∀ x, x<k^2 → R x ⊆ G x)
    (nd : ∀ x, x<k^2 → (R x).Nodup)
    (lo : ∀ x, x<k^2 → g ≤ 2*(R x).length)
    (na : A.Nodup) (ba : Valid (k^2) A) (nd' : D.Nodup) (bd : Valid (k^2) D)
    (small : 100*m*A.length ≤ k^2) (cov : ∀ x ∈ A, R x ⊆ D) :
    A.length*m ≤ D.length := by
  refine numerical gk kg mk small ?_ (local_second s u deg na ba nd' bd)
  rw [hits_swap s bd ba,← S_mul,← S_const]
  refine S_le fun x hx => ?_
  have xb := ba x hx
  have l : (R x).length ≤ hits G D x := by
    refine (nd x xb).length_le_of_subset ?_
    intro y hy
    exact List.mem_filter.mpr ⟨cov x hx hy,decide_eq_true (sub x xb hy)⟩
  exact Nat.le_trans (lo _ xb) (Nat.mul_le_mul_left 2 l)

end E552.FastBlock
