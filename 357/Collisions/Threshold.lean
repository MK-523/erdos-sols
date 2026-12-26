import SixFive
import RepairedCount
import RepairedRuns

/-! Count both companion pairs from each intact or repaired candidate,
except possibly the very first. No regularity hypothesis on the terms. -/
namespace Credit357
open Finset
set_option maxHeartbeats 4900000
set_option maxRecDepth 4200

variable {S : ℕ → ℕ} {m n l u c : ℕ}

lemma code_penultimate (g : Increasing S m n) (b : l ≤ m)
    (hi : S l - S (l-1) = c)
    (prev : c-1 ∈ values S m) (lt : n/2 < c-4) :
    n < S l - S (l-2) := by
  obtain ⟨i,im,e⟩ := mem_image.mp prev
  have il := mem_range.mp im
  change S (i+1)-S i = c-1 at e
  have lp : 0 < l := by
    by_contra! no
    rw [show l=0 by omega] at hi
    simp at hi
    omega
  have a : i < l-1 := by
    rcases lt_trichotomy i (l-1) with a|a|a
    · exact a
    · rw [a,Nat.sub_add_cancel lp] at e
      omega
    · have w := g.inc (l-1) i a il
      rw [Nat.sub_add_cancel lp] at w
      omega
  have x : c-1 ≤ S (l-1) - S (l-2) := by
    by_cases c : i = l-2
    · rw [c,show l-2+1=l-1 by omega] at e
      exact le_of_eq e.symm
    · have w := g.inc i (l-2) (by omega) (by omega)
      rw [show l-2+1=l-1 by omega] at w
      omega
  omega

lemma code_run (g : Increasing S m n) (large : 300 ≤ n)
    (hu : u ∈ goodCodes S m n) (hc : c ∈ goodCodes S m n) (lt : u < c) :
    ∃ l ≤ m, S l - S (l-1) = c ∧
      ∃ i j p, i < j ∧ j < p ∧ p+2 ≤ l ∧ S j-S i = S l-S p := by
  classical
  obtain ⟨_,ru,cu⟩ := mem_filter.mp hu
  obtain ⟨_,rc,cc⟩ := mem_filter.mp hc
  have sep := ready_separate large ru rc lt
  have up := ready_high large ru
  have ux := cu u (mem_Icc.mpr (by omega))
  obtain ⟨t,ht,path,high⟩ := rc
  obtain ⟨lo,hi⟩ := mem_Icc.mp ht
  unfold Clear at cc
  rcases path with ⟨_,h⟩ | ⟨e,low⟩ | ⟨e,hole,low⟩
  · rcases h with h | h | h <;> omega
  · subst c
    rw [show 6*t+5-4=6*t+1 by omega] at cc
    exact runs g (t:=t) (by omega) low cc ⟨u,ux,by omega,by omega⟩
  · subst c
    rw [show 6*t+2-4=6*t-2 by omega] at cc
    exact repaired_runs g (t:=t) (by omega) low hole cc ⟨u,ux,by omega,by omega⟩

def decodeTwo (S : ℕ → ℕ) (x : Pair) : ℕ × ℕ :=
  let k := x.2.2.2
  (S k - S (k-1), if x.2.1 < x.2.2.1 then 0 else 1)

lemma realizes_two (g : Increasing S m n) (large : 300 ≤ n)
    (hu : u ∈ goodCodes S m n) (hc : c ∈ goodCodes S m n) (lt : u < c)
    {z : ℕ} (hz : z < 2) :
    (c,z) ∈ ((pairs S m \ shortPairs S m n).image (decodeTwo S)) := by
  classical
  obtain ⟨l,b,hi,i,j,p,ij,jp,pl,eq⟩ := code_run g large hu hc lt
  obtain ⟨_,rc,cc⟩ := mem_filter.mp hc
  have high := (ready_high large rc).2.2
  have pr := code_penultimate g b hi (cc (c-1) (mem_Icc.mpr (by omega))) high
  have le1 := rise g (i:=p) (j:=l-2) (by omega) (by omega)
  have le2 := rise g (i:=j) (j:=l-2) (by omega) (by omega)
  have h1 := strict g ij (by omega)
  have h2 := strict g jp (by omega)
  have h3 := strict g (show p < l by omega) b
  rcases show z = 0 ∨ z = 1 by omega with rfl|rfl
  · refine mem_image.mpr ⟨(i,j,p,l),mem_sdiff.mpr ⟨?_,?_⟩,?_⟩
    · exact mem_pairs.mpr ⟨ij,by omega,by omega,b,eq⟩
    · rw [mem_short]
      omega
    · simp [decodeTwo,jp,hi]
  · refine mem_image.mpr ⟨(i,p,j,l),mem_sdiff.mpr ⟨?_,?_⟩,?_⟩
    · exact mem_pairs.mpr ⟨by omega,by omega,by omega,b,by omega⟩
    · rw [mem_short]
      omega
    · simp [decodeTwo,not_lt.mpr jp.le,hi]

lemma extra_two (g : Increasing S m n) (large : 300 ≤ n) :
    2*(goodCodes S m n).card + (shortPairs S m n).card ≤ (pairs S m).card + 2 := by
  classical
  have sub : shortPairs S m n ⊆ pairs S m := filter_subset _ _
  have le := card_le_card sub
  by_cases h : (goodCodes S m n).Nonempty
  · let W := goodCodes S m n
    let u := W.min' h
    have hm : u ∈ W := min'_mem W h
    have cover : (W.erase u ×ˢ range 2) ⊆ ((pairs S m \ shortPairs S m n).image (decodeTwo S)) := by
      rintro ⟨c,z⟩ mem
      obtain ⟨ec,hz⟩ := mem_product.mp mem
      obtain ⟨ne,hc⟩ := mem_erase.mp ec
      have l : u ≤ c := min'_le W c hc
      exact realizes_two g large hm hc (by omega) (mem_range.mp hz)
    have x := (card_le_card cover).trans card_image_le
    rw [card_product,card_range,card_erase_of_mem hm,card_sdiff_of_subset sub] at x
    change 2*W.card + _ ≤ _
    omega
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    omega

theorem threshold (g : Increasing S m n) (large : 300 ≤ n)
    {r : ℕ} (hr : 2*n ≤ r*(r+1)) :
    180*m ≤ 88*n + 180*r + 45*(collisions S m).card + 1710 := by
  have h := allocated g hr
  have x := extra_two g large
  have c := repaired_count S m large
  rw [count_eq g,ordered]
  omega

theorem threshold_half (g : Increasing S m n) (large : 300 ≤ n)
    {r : ℕ} (hr : 2*n ≤ r*(r+1))
    (density : 176*n + 360*r + 3465 < 315*m) :
    m+1 < 2*(collisions S m).card := by
  have := threshold g large hr
  omega

theorem threshold_dense (g : Increasing S m n) {k : ℕ} (hk : 0 < k)
    (large : (1440*k)*(720*k) ≤ n) (den : k*(176*n)+n ≤ k*(315*m)) :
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
  have small : k*(360*r+3465) < n := by
    have h := Nat.mul_lt_mul_of_pos_left (show 360*r+3465 < (r-1)*720 by omega) hk
    rw [Nat.mul_comm k ((r-1)*720), Nat.mul_assoc] at h
    exact lt_of_lt_of_le h bottom
  have hd : 176*n + 360*r + 3465 < 315*m := by
    have cmp : 360*r+3465 + 176*n < 315*m := by
      apply Nat.lt_of_mul_lt_mul_left (a:=k)
      rw [Nat.mul_add k (360*r+3465),Nat.add_comm]
      exact lt_of_lt_of_le (Nat.add_lt_add_left small _) den
    omega
  have big : 300 ≤ n := by
    have cmp : 1440 * 720 ≤ (1440*k)*(720*k) := Nat.mul_le_mul (by omega) (by omega)
    omega
  exact threshold_half g big size hd

theorem threshold_terms (a : ℕ → ℕ)
    (limits : ∀ i < m, 1 ≤ a i ∧ a i ≤ n)
    (sorted : ∀ i j, i < j → j < m → a i < a j)
    {k : ℕ} (hk : 0 < k) (large : (1440*k)*(720*k) ≤ n)
    (den : k*(176*n)+n ≤ k*(315*m)) :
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
  exact threshold_dense g hk large den

#print axioms threshold
#print axioms threshold_terms
#print axioms threshold_half
end Credit357
