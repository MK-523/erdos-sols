import CreditSplit
import Reserve
import Runs
import Bands

/-! A collision bound for arbitrary increasing lists of density above 178/315.
The additional collisions use a run of six terms and a run of five terms. -/

namespace Credit357
open Finset
set_option maxHeartbeats 6400000
set_option maxRecDepth 4200

variable {S : ℕ → ℕ} {m n t u l : ℕ}

lemma split_rules (g : Increasing S m n) (b : l ≤ m) :
    Extra S n l (values S m) (reserve S n) := by
  refine ⟨reserve_mono g b,?_,fun _ w a => second_two_thirds g b w a,?_⟩
  · intro p w
    rcases pick_eligible g b w with large|single
    · exact Or.inl large
    · right
      exact mem_image.mpr ⟨p,mem_range.mpr (by omega),by rw [single]⟩
  · intro p i w h ip eq
    exact reserve_adjacent g b w h ip eq

lemma allocated (g : Increasing S m n) {r : ℕ} (hr : 2*n ≤ r*(r+1)) :
    2*m + 2*(holes S m n).card ≤
      2*r + 2*((n+1)/2) + (shortPairs S m n).card + 10 := by
  have w := split_total g hr (fun _ b => split_rules g b) (le_refl m)
  have e := reserve_bound S n m
  have x := total_used S m n (values S m)
  unfold holes
  omega

/-- Recover the candidate parameter from the last term alone. -/
def decode (S : ℕ → ℕ) (x : Pair) :=
  let k := x.2.2.2
  (S k - S (k-1)) / 6

lemma penultimate (g : Increasing S m n) (b : l ≤ m)
    (hi : S l - S (l-1) = 6*t+5)
    (prev : 6*t+4 ∈ values S m) (lt : n/10+1 ≤ t) :
    n < S l - S (l-2) := by
  obtain ⟨i,im,e⟩ := mem_image.mp prev
  have il := mem_range.mp im
  change S (i+1)-S i = 6*t+4 at e
  have lp : 0 < l := by
    by_contra! no
    rw [show l=0 by omega] at hi
    simp at hi
  have a : i < l-1 := by
    rcases lt_trichotomy i (l-1) with a|a|a
    · exact a
    · rw [a,Nat.sub_add_cancel lp] at e
      omega
    · have w := g.inc (l-1) i a il
      rw [Nat.sub_add_cancel lp] at w
      omega
  have x : 6*t+4 ≤ S (l-1) - S (l-2) := by
    by_cases c : i = l-2
    · rw [c,show l-2+1=l-1 by omega] at e
      exact le_of_eq e.symm
    · have w := g.inc i (l-2) (by omega) (by omega)
      rw [show l-2+1=l-1 by omega] at w
      omega
  omega

lemma realizes (g : Increasing S m n) (large : 300 ≤ n)
    (hu : u ∈ wins S m n) (ht : t ∈ wins S m n) (ut : u < t) :
    t ∈ ((pairs S m \ shortPairs S m n).image (decode S)) := by
  obtain ⟨⟨u1,u2⟩,_,up⟩ := mem_wins.mp hu
  obtain ⟨⟨t1,t2⟩,low,high⟩ := mem_wins.mp ht
  have gap : ∃ z ∈ values S m, 5*t+5 < z ∧ z < 6*t+1 :=
    ⟨6*u+5,up _ (mem_Icc.mpr (by omega)),by omega,by omega⟩
  obtain ⟨l,b,hi,i,j,p,ij,jp,pl,eq⟩ := runs g (t:=t) (by omega) low high gap
  have pr := penultimate g b hi (high _ (mem_Icc.mpr (by omega))) t1
  have le1 := rise g (i:=p) (j:=l-2) (by omega) (by omega)
  have le2 := rise g (i:=j) (j:=l-2) (by omega) (by omega)
  refine mem_image.mpr ⟨(i,j,p,l),mem_sdiff.mpr ⟨?_,?_⟩,?_⟩
  · exact mem_pairs.mpr ⟨ij,by omega,by omega,b,eq⟩
  · rw [mem_short]
    omega
  · change (S l - S (l-1)) / 6 = t
    omega

lemma extra_count (g : Increasing S m n) (large : 300 ≤ n) :
    (wins S m n).card + (shortPairs S m n).card ≤ (pairs S m).card + 1 := by
  have sub : shortPairs S m n ⊆ pairs S m := filter_subset _ _
  have le := card_le_card sub
  by_cases h : (wins S m n).Nonempty
  · let W := wins S m n
    let t₀ := W.min' h
    have hm : t₀ ∈ W := min'_mem W h
    have cover : W.erase t₀ ⊆ ((pairs S m \ shortPairs S m n).image (decode S)) := by
      intro t mem
      obtain ⟨ne,ht⟩ := mem_erase.mp mem
      have l : t₀ ≤ t := min'_le W t ht
      exact realizes g large hm ht (by omega)
    have x := (card_le_card cover).trans card_image_le
    rw [card_erase_of_mem hm,card_sdiff_of_subset sub] at x
    change W.card + _ ≤ _
    omega
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    omega

theorem six_five (g : Increasing S m n) (large : 300 ≤ n)
    {r : ℕ} (hr : 2*n ≤ r*(r+1)) :
    180*m ≤ 89*n + 180*r + 45*(collisions S m).card + 1250 := by
  have h := allocated g hr
  have x := extra_count g large
  have c := band_count_tight (S:=S) (m:=m) large
  rw [count_eq g,ordered]
  omega

theorem six_five_half (g : Increasing S m n) (large : 300 ≤ n)
    {r : ℕ} (hr : 2*n ≤ r*(r+1))
    (density : 178*n + 360*r + 2545 < 315*m) :
    m+1 < 2*(collisions S m).card := by
  have := six_five g large hr
  omega

theorem six_five_dense (g : Increasing S m n) {k : ℕ} (hk : 0 < k)
    (large : (1440*k)*(720*k) ≤ n) (den : k*(178*n)+n ≤ k*(315*m)) :
    m+1 < 2*(collisions S m).card := by
  let r := n/(720*k) + 1
  have pos : 0 < 720*k := by omega
  have low : 1440*k < r := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le pos).mpr large)
  have top : n < r*(720*k) :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have bottom : (r-1)*(720*k) ≤ n := Nat.div_mul_le_self n (720*k)
  have size : 2*n ≤ r*(r+1) := by
    have hi := Nat.mul_le_mul_left r (show 720*k+720*k ≤ r+1 by omega)
    rw [Nat.mul_add] at hi
    omega
  have small : k*(360*r+2545) < n := by
    have h := Nat.mul_lt_mul_of_pos_left (show 360*r+2545 < (r-1)*720 by omega) hk
    rw [Nat.mul_comm k ((r-1)*720), Nat.mul_assoc] at h
    exact lt_of_lt_of_le h bottom
  have hd : 178*n + 360*r + 2545 < 315*m := by
    have cmp : 360*r+2545 + 178*n < 315*m := by
      apply Nat.lt_of_mul_lt_mul_left (a:=k)
      rw [Nat.mul_add k (360*r+2545),Nat.add_comm]
      exact lt_of_lt_of_le (Nat.add_lt_add_left small _) den
    omega
  have big : 300 ≤ n := by
    have cmp : 1440 * 720 ≤ (1440*k)*(720*k) := Nat.mul_le_mul (by omega) (by omega)
    omega
  exact six_five_half g big size hd

theorem six_five_terms (a : ℕ → ℕ)
    (limits : ∀ i < m, 1 ≤ a i ∧ a i ≤ n)
    (sorted : ∀ i j, i < j → j < m → a i < a j)
    {k : ℕ} (hk : 0 < k) (large : (1440*k)*(720*k) ≤ n)
    (den : k*(178*n)+n ≤ k*(315*m)) :
    m+1 < 2*(collisions (marks a) m).card := by
  have g : Increasing (marks a) m n := by
    refine ⟨rfl,?_,?_,?_⟩
    · intro i hi
      have := (limits i hi).1
      simp only [marks]
      omega
    · intro i hi
      have := (limits i hi).2
      simp only [marks]
      omega
    · intro i j ij jm
      simp only [marks]
      have := sorted i j ij jm
      omega
  exact six_five_dense g hk large den

#print axioms six_five
#print axioms six_five_terms
#print axioms six_five_half
end Credit357
