import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-! Linear collision supersaturation for strictly increasing integer lists.
S i denotes the sum of the first i terms. No distinctness of block sums is assumed. -/
namespace Credit357
open Finset
set_option maxHeartbeats 2600000

structure Increasing (S : ℕ → ℕ) (m n : ℕ) : Prop where
  zero : S 0 = 0
  pos : ∀ i < m, S i < S (i+1)
  cap : ∀ i < m, S (i+1) ≤ S i + n
  inc : ∀ i j, i < j → j < m → S (i+1) - S i < S (j+1) - S j

variable {S : ℕ → ℕ} {n m i j k l p : ℕ}

lemma rise (g : Increasing S m n) (a : i ≤ j) (b : j ≤ m) : S i ≤ S j := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    by_cases h : i ≤ j
    · exact (ih h (by omega)).trans (g.pos j (by omega)).le
    · rw [show i = j+1 by omega]

lemma strict (g : Increasing S m n) (a : i < j) (b : j ≤ m) : S i < S j :=
  (g.pos i (by omega)).trans_le (rise g a b)

lemma termLower (g : Increasing S m n) (a : i < m) : S i + (i+1) ≤ S (i+1) := by
  induction i with
  | zero => exact g.pos 0 a
  | succ i ih =>
    have := ih (by omega)
    have := g.inc i (i+1) (by omega) a
    omega

lemma initial (g : Increasing S m n) (b : l ≤ m) : l*(l+1) ≤ 2*S l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := ih (by omega)
    have f := termLower g (i:=l) b
    rw [Nat.mul_succ (l+1) (l+1),Nat.succ_mul l (l+1)]
    omega

structure Pick (S : ℕ → ℕ) (n l p : ℕ) : Prop where
  left : 0 < p
  right : p < l
  inside : S l ≤ S p + n
  outside : S (p-1) + n < S l

lemma select (g : Increasing S m n) (b : l ≤ m) (h : n < S l) :
    ∃ p, Pick S n l p := by
  have lp : 0 < l := by
    by_contra! hh
    rw [show l = 0 by omega,g.zero] at h
    omega
  have ex : ∃ p, S l ≤ S p + n := ⟨l,by omega⟩
  let p := Nat.find ex
  have hin : S l ≤ S p + n := Nat.find_spec ex
  have hp : 0 < p := by
    by_contra! hh
    rw [show p = 0 by omega,g.zero] at hin
    omega
  have hd : S l ≤ S (l-1) + n := by
    have hd := g.cap (l-1) (by omega)
    rwa [Nat.sub_add_cancel lp] at hd
  have hu : p ≤ l-1 := Nat.find_min' ex hd
  have hno : ¬ S l ≤ S (p-1) + n := Nat.find_min ex (show p-1 < p by omega)
  exact ⟨p,hp,by omega,hin,by omega⟩

lemma high (g : Increasing S m n) (b : l ≤ m) (w : Pick S n l p) :
    n/2 < S l - S p ∧ S l - S p ≤ n := by
  obtain ⟨a,c,d,e⟩ := w
  have t := g.inc (p-1) p (by omega) (by omega)
  rw [Nat.sub_add_cancel a] at t
  have u := rise g (i:=p+1) (j:=l) c b
  omega

lemma second (g : Increasing S m n) (b : l ≤ m) (w : Pick S n l p)
    (big : p+3 ≤ l) : n/2 < S l - S (p+1) ∧ S l - S (p+1) ≤ n := by
  obtain ⟨a,c,d,e⟩ := w
  have t := g.inc (p-1) (p+1) (by omega) (by omega)
  rw [Nat.sub_add_cancel a] at t
  have u := g.inc p (p+2) (by omega) (by omega)
  have v := rise g big b
  have z := g.pos p (by omega)
  have y := g.pos (p+1) (by omega)
  have x := g.pos (p+2) (by omega)
  rw [show p+1+1=p+2 by omega] at t y
  rw [show p+2+1=p+3 by omega] at u x
  omega

/-- The sum of the last b+1 terms ending at j exceeds n. -/
def over (S : ℕ → ℕ) (n b j : ℕ) : ℕ :=
  if b < j ∧ S (j-b-1) + n < S j then 1 else 0

lemma persist (g : Increasing S m n) (b : ℕ) (h : l < m) :
    over S n b l ≤ over S n b (l+1) := by
  unfold over
  by_cases e : b < l ∧ S (l-b-1) + n < S l
  · have t := g.inc (l-b-1) l (by omega) h
    rw [show l-b-1+1 = l+1-b-1 by omega] at t
    have y := g.pos l h
    rw [if_pos e,if_pos (by omega)]
  · rw [if_neg e]
    exact Nat.zero_le _

def debt (S : ℕ → ℕ) (n l : ℕ) :=
  over S n 1 l + over S n 2 l + over S n 2 (l-1)

lemma debt_bound (S : ℕ → ℕ) (n l : ℕ) : debt S n l ≤ 3 := by
  unfold debt over
  split <;> split <;> split <;> omega

lemma prior (g : Increasing S m n) (z : ℕ) (b : l ≤ m) :
    over S n z (l-1) ≤ over S n z l := by
  by_cases lp : 0 < l
  · have h := persist g z (l:=l-1) (by omega)
    rwa [Nat.sub_add_cancel lp] at h
  · rw [show l=0 by omega]

lemma debt_mono (g : Increasing S m n) (b : l ≤ m) :
    debt S n (l-1) ≤ debt S n l := by
  have a := prior g 1 b
  have c := prior g 2 b
  have d := prior g 2 (l:=l-1) (by omega)
  unfold debt
  omega

lemma adjacent (g : Increasing S m n) (b : l ≤ m) (w : Pick S n l p)
    (small : l ≤ p+2) (ip : i < p) (same : S p - S i = S l - S p) :
    debt S n (l-1) < debt S n l := by
  obtain ⟨a,c,d,e⟩ := w
  have h := prior g 1 b
  have v := prior g 2 b
  have u := prior g 2 (l:=l-1) (by omega)
  have iz := strict g ip (by omega)
  have jz := strict g c b
  have tt := g.inc (p-1) p (by omega) (by omega)
  rw [Nat.sub_add_cancel a] at tt
  have pp := rise g (i:=p+1) (j:=l) c b
  have im : i < p-1 := by
    by_contra! no
    rw [show i = p-1 by omega] at same
    omega
  unfold debt
  by_cases one : l = p+1
  · have r := rise g (i:=i) (j:=p-1-1) (by omega) (by omega)
    have old : over S n 1 (l-1) = 0 := by
      rw [show l-1=p by omega]
      unfold over
      rw [if_neg (by omega)]
    have new1 : over S n 1 l = 1 := by
      unfold over
      rw [show l-1-1=p-1 by omega,if_pos (by omega)]
    omega
  · have two : l = p+2 := by omega
    have t := g.inc (p-2) (p+1) (by omega) (by omega)
    rw [show p-2+1=p-1 by omega,show p+1+1=l by omega] at t
    have ii : i < p-2 := by
      by_contra! no
      rw [show i=p-2 by omega] at same
      omega
    have r := rise g (i:=i) (j:=p-2-1) (by omega) (by omega)
    have old : over S n 2 (l-1-1) = 0 := by
      rw [show l-1-1=p by omega]
      unfold over
      rw [if_neg (by omega)]
    have new2 : over S n 2 l = 1 := by
      unfold over
      rw [show l-2-1=p-1 by omega,if_pos (by omega)]
    omega

/-- (i,j,p,l) denotes the blocks (i,j] and (p,l], with j < l. -/
abbrev Pair := ℕ × ℕ × ℕ × ℕ

def pairs (S : ℕ → ℕ) (m : ℕ) : Finset Pair :=
  let R := range (m+1)
  (R ×ˢ R ×ˢ R ×ˢ R).filter fun ⟨i,j,p,l⟩ =>
    i < j ∧ p < l ∧ j < l ∧ S j - S i = S l - S p

lemma mem_pairs : (i,j,p,l) ∈ pairs S m ↔
    i < j ∧ p < l ∧ j < l ∧ l ≤ m ∧ S j - S i = S l - S p := by
  simp only [pairs,mem_filter,mem_product,mem_range]
  omega

lemma pair_mono : pairs S (l-1) ⊆ pairs S l := by
  rintro ⟨i,j,p,k⟩ h
  rw [mem_pairs] at h ⊢
  omega

/-- Each unordered collision can be ordered two ways. -/
def ordered (S : ℕ → ℕ) (m : ℕ) := 2 * (pairs S m).card

noncomputable def seen (S : ℕ → ℕ) (m n : ℕ) : Finset ℕ := by
  classical
  exact (Icc (n/2+1) n).filter fun v => ∃ i j : ℕ, i < j ∧ j ≤ m ∧ S j - S i = v

lemma mem_seen {v : ℕ} : v ∈ seen S l n ↔
    (n/2 < v ∧ v ≤ n) ∧ ∃ i j : ℕ, i < j ∧ j ≤ l ∧ S j - S i = v := by
  classical
  rw [seen,mem_filter,mem_Icc]
  rfl

lemma seen_mono : seen S (l-1) n ⊆ seen S l n := by
  intro v h
  rw [mem_seen] at h ⊢
  obtain ⟨hi,i,j,a,b,c⟩ := h
  exact ⟨hi,i,j,a,by omega,c⟩

lemma plus_one {α : Type} {A B : Finset α} {x : α} (s : A ⊆ B)
    (yes : x ∈ B) (no : x ∉ A) : A.card + 1 ≤ B.card :=
  card_lt_card ⟨s, fun r => no (r yes)⟩

lemma plus_two {α : Type} [DecidableEq α] {A B : Finset α} {x y : α} (s : A ⊆ B)
    (hx : x ∈ B) (nx : x ∉ A) (hy : y ∈ B) (ny : y ∉ A) (ne : x ≠ y) :
    A.card + 2 ≤ B.card := by
  have h : insert x A ⊆ B := insert_subset hx s
  have w := plus_one h hy (by simp [ne.symm,ny])
  rw [card_insert_of_notMem nx] at w
  omega

lemma at_end (lp : 0 < l) : (i,j,p,l) ∉ pairs S (l-1) := by
  rw [mem_pairs]
  omega

/-- For each new endpoint, a previously unseen sum or two new
unordered collisions suffice. Each small adjacent exception costs one. -/
lemma gain (g : Increasing S m n) (b : l ≤ m) (h : n < S l) :
    2*(seen S (l-1) n).card + (pairs S (l-1)).card + debt S n (l-1) + 2 ≤
      2*(seen S l n).card + (pairs S l).card + debt S n l := by
  obtain ⟨p,w⟩ := select g b h
  have pl := w.right
  have lp : 0 < l := by omega
  have ca := card_le_card (pair_mono (S:=S) (l:=l))
  have cb := card_le_card (seen_mono (S:=S) (l:=l) (n:=n))
  have cc := debt_mono g b
  by_cases old : S l - S p ∈ seen S (l-1) n
  · obtain ⟨_,i,j,ij,jb,eq⟩ := mem_seen.mp old
    have jl : j < l := by omega
    have yes : (i,j,p,l) ∈ pairs S l := mem_pairs.mpr ⟨ij,pl,jl,le_rfl,eq⟩
    have one := plus_one pair_mono yes (at_end lp)
    by_cases adj : j = p
    · subst j
      by_cases sm : l ≤ p+2
      · have two := adjacent g b w sm ij eq
        omega
      · have big : p+3 ≤ l := by omega
        by_cases extra : S l - S (p+1) ∈ seen S (l-1) n
        · obtain ⟨_,u,v,uv,vb,eq2⟩ := mem_seen.mp extra
          have yes2 : (u,v,p+1,l) ∈ pairs S l :=
            mem_pairs.mpr ⟨uv,by omega,by omega,le_rfl,eq2⟩
          have two := plus_two pair_mono yes (at_end lp) yes2 (at_end lp)
            (by simp)
          omega
        · have take : S l - S (p+1) ∈ seen S l n :=
            mem_seen.mpr ⟨second g b w big,p+1,l,by omega,le_rfl,rfl⟩
          have two := plus_one seen_mono take extra
          omega
    · have sj := strict g jl b
      have si := strict g ij (by omega)
      have sp := strict g pl b
      have ip : i < p := by
        by_contra! no
        have := rise g no (by omega)
        omega
      have yes2 : (i,p,j,l) ∈ pairs S l :=
        mem_pairs.mpr ⟨ip,jl,pl,le_rfl,by omega⟩
      have two := plus_two pair_mono yes (at_end lp) yes2 (at_end lp)
        (by simp [adj])
      omega
  · have take : S l - S p ∈ seen S l n :=
      mem_seen.mpr ⟨high g b w,p,l,pl,le_rfl,rfl⟩
    have two := plus_one seen_mono take old
    omega

lemma accumulate (g : Increasing S m n) {r : ℕ} (hr : 2*n ≤ r*(r+1)) (b : l ≤ m) :
    2*l ≤ 2*r + 2*(seen S l n).card + (pairs S l).card + debt S n l := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases e : l+1 ≤ r
    · omega
    · have h : n < S (l+1) := by
        have c := initial g b
        have d : r+1 ≤ l+1 := by omega
        have w : (r+1)*(r+1+1) ≤ (l+1)*(l+1+1) := Nat.mul_le_mul d (Nat.succ_le_succ d)
        rw [Nat.mul_succ r r] at hr
        have w' : r*r+ r < (r+1)*(r+1+1) := by
          rw [Nat.succ_mul, Nat.mul_succ, Nat.mul_succ]
          omega
        omega
      have u := gain g b h
      rw [Nat.add_sub_cancel] at u
      have z := ih (by omega)
      omega

/-- Uniform count with a free parameter for the initial endpoints. -/
theorem bound (g : Increasing S m n) {r : ℕ} (hr : 2*n ≤ r*(r+1)) :
    4*m ≤ 4*r + 4*((n+1)/2) + ordered S m + 6 := by
  have w := accumulate g hr (le_refl m)
  have e := debt_bound S n m
  have t : seen S m n ⊆ Icc (n/2+1) n := by
    intro x hx
    exact mem_Icc.mpr (mem_seen.mp hx).1
  have q := card_le_card t
  rw [Nat.card_Icc] at q
  unfold ordered
  omega

theorem half (g : Increasing S m n) {r : ℕ} (hr : 2*n ≤ r*(r+1))
    (size : 8*r + 8*((n+1)/2) + 13 < 7*m) :
    m+1 < 2 * ordered S m := by
  have := bound g hr
  omega

#print axioms bound
#print axioms half
end Credit357
