import Funding
open Finset Count357
open scoped Classical
noncomputable section
namespace Joint357
set_option maxHeartbeats 1500000
variable {n k : ℕ} {S : ℕ → ℤ}

def Mark (n k : ℕ) (S : ℕ → ℤ) (x : ℤ) : Prop :=
  (∃ i < k, x = step S i) ∨
  ∃ i, i+1 < k ∧ (n:ℤ) < 3*step S i ∧ 2*step S (i+1) ≤ n ∧ x = S (i+2)-S i

def PairZ (n k : ℕ) (S : ℕ → ℤ) (x : ℤ) : Prop :=
  ∃ i, i+1 < k ∧ (n:ℤ) < 4*step S i ∧ 3*step S (i+1) ≤ n ∧ x = S (i+2)-S i

def Triple (k : ℕ) (S : ℕ → ℤ) (x : ℤ) : Prop :=
  ∃ i, i+3 ≤ k ∧ x = S (i+3)-S i

def tick (n : ℕ) (x : ℤ) : ℤ :=
  if 3*x ≤ 2*n then 3*x else if 3*n < 4*x then 2*x else 0

def front (n : ℕ) (x : ℤ) : Prop := 0 < tick n x ∧ 5*tick n x ≤ 9*n

def raw (n k : ℕ) (S : ℕ → ℤ) (x : ℤ) : ℕ :=
  if Mark n k S x then 0
  else if 5*x ≤ 3*n ∧ ¬PairZ n k S x then 12
  else if 128*x ≤ 81*n ∧ ¬PairZ n k S x then 8
  else 6

def fee (n k : ℕ) (S : ℕ → ℤ) (x : ℤ) : ℕ :=
  if 3*n < 4*x ∧ 32*x ≤ 27*n ∧ ¬Triple k S x ∧ ¬Mark n k S x then 4
  else raw n k S x

def weight (n k : ℕ) (S : ℕ → ℤ) (x : ℤ) : ℕ := 12-fee n k S x

lemma marked {x : ℤ} (h : Mark n k S x) : weight n k S x = 12 := by
  simp [weight,fee,raw,h]

theorem realCredit (g : Good n k S) : Credit n k S (weight n k S) := by
  constructor
  · intro j hj _
    exact (marked (n:=n) (k:=k) (S:=S) (x:=step S j) (Or.inl ⟨j,hj,rfl⟩)).ge
  · intro i hi lo up
    rw [marked (Or.inr ⟨i,hi,lo,up,rfl⟩ : Mark n k S (S (i+2)-S i))]
  · intro i hi lo up
    have h : PairZ n k S (S (i+2)-S i) := ⟨i,hi,lo,up,rfl⟩
    simp only [weight,fee,raw,h,not_true_eq_false,and_false,if_false]
    split_ifs <;> decide
  · intro x hx _
    unfold weight fee raw
    split_ifs <;> omega
  · intro x hx _
    unfold weight fee raw
    split_ifs <;> omega
  · intro i hi lo up
    have nt : ¬Triple k S (S (i+4)-S i) := by
      rintro ⟨b,hb,e⟩
      have := g.2.2.2 i (i+4) b (b+3) (by omega) hi (by omega) hb e
      omega
    by_cases h : Mark n k S (S (i+4)-S i)
    · rw [marked h]; decide
    · simp [weight,fee,lo,up,nt,h]

lemma capacity (g : Good n k S) :
    12*k + (∑ x ∈ upper n, fee n k S x) ≤ 6*n + 12*(early n k S).card + 30 := by
  have h := funding g (realCredit g)
  have c : (upper n).card ≤ n-n/2 := by
    unfold upper
    exact card_image_le.trans (by simp)
  have eq : (∑ x ∈ upper n, weight n k S x) + (∑ x ∈ upper n, fee n k S x)
      = (upper n).card * 12 := by
    rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro x _
    unfold weight fee raw
    split_ifs <;> decide
  omega

def Hole (n k : ℕ) (S : ℕ → ℤ) (x : ℤ) : Prop :=
  16*x ≤ 9*n ∧ ¬Mark n k S x
def heads (n k : ℕ) (S : ℕ → ℤ) : Finset ℤ :=
  (upper n).filter (fun x => Hole n k S x ∧ PairZ n k S x)
def tails (n k : ℕ) (S : ℕ → ℤ) : Finset ℤ :=
  (upper n).filter (fun x => 3*n < 4*x ∧ 32*x ≤ 27*n ∧ Triple k S x ∧ ¬Mark n k S x)


lemma upperMem {x : ℤ} : x ∈ upper n ↔ (n:ℤ) < 2*x ∧ x ≤ n := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have := mem_Ioc.mp hi
    omega
  · intro h
    exact mem_image.mpr ⟨x.toNat,mem_Ioc.mpr (by omega),by omega⟩

lemma noMark3 (g : Good n k S) {x : ℤ} (h : Triple k S x) : ¬Mark n k S x := by
  obtain ⟨i,hi,rfl⟩ := h
  rintro (⟨j,hj,e⟩|⟨j,hj,_,_,e⟩)
  · have := g.2.2.2 i (i+3) j (j+1) (by omega) hi (by omega) hj e
    omega
  · have := g.2.2.2 i (i+3) j (j+2) (by omega) hi (by omega) hj e
    omega

theorem alternate (g : Good n k S) : (heads n k S).card ≤ (tails n k S).card + 1 := by
  let I := (range k).filter (fun i => i+1 < k ∧ (n:ℤ) < 4*step S i ∧
    3*step S (i+1) ≤ n ∧ 16*(S (i+2)-S i) ≤ 9*n)
  let D := (range k).filter (starts S n 4)
  have hs : (heads n k S).card ≤ I.card := by
    apply le_trans _ (card_image_le (f:=fun i => S (i+2)-S i) (s:=I))
    apply card_le_card
    intro x hx
    obtain ⟨_,⟨l,_⟩,i,hi,a,b,rfl⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hi,a,b,l⟩,rfl⟩
  have ht : (I \ D).card ≤ (tails n k S).card := by
    apply card_le_card_of_injOn (fun i => S (i+2)-S (i-1))
    · intro i hi
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
      obtain ⟨m,e,a,_,b⟩ := mem_filter.mp h1
      have bad : ¬starts S n 4 i := fun h => h2 (mem_filter.mpr ⟨m,h⟩)
      simp only [starts,Nat.cast_ofNat,a,true_and,not_or,not_le] at bad
      have l := g.2.2.1 (i-1) i (by omega) (mem_range.mp m)
      have r := g.2.2.1 i (i+1) (by omega) e
      have t : Triple k S (S (i+2)-S (i-1)) :=
        ⟨i-1,by omega,by rw [show i-1+3=i+2 by omega]⟩
      apply mem_filter.mpr
      refine ⟨upperMem.mpr ?_,?_,?_,t,noMark3 g t⟩
      all_goals
        simp only [step,Nat.sub_add_cancel (show 1 ≤ i by omega),Nat.add_assoc,Nat.reduceAdd] at *
        omega
    · intro i hi j hj e
      have a := (mem_filter.mp (mem_sdiff.mp hi).1).2.1
      have b := (mem_filter.mp (mem_sdiff.mp hj).1).2.1
      have := g.2.2.2 (i-1) (i+2) (j-1) (j+2) (by omega) a (by omega) b e
      omega
  have hd : D.card ≤ 1 := firstOnly g 4
  have hc : I.card ≤ (I \ D).card + D.card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro i h
    by_cases d : i ∈ D
    · exact mem_union_right _ d
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,d⟩)
  omega

#print axioms capacity
#print axioms alternate

def first (n k : ℕ) (S : ℕ → ℤ) (x : ℤ) :=
  if front n x then raw n k S x else 0
def lateF (n k : ℕ) (S : ℕ → ℤ) (x : ℤ) :=
  if 27*n < 16*tick n x then first n k S x else 0
def rear (n k : ℕ) (S : ℕ → ℤ) (x : ℤ) :=
  if front n x then 0 else raw n k S x
def holes (n k : ℕ) (S : ℕ → ℤ) := (upper n).filter (Hole n k S)

lemma balanceAt {x : ℤ} (hx : x ∈ upper n) :
    2*first n k S x + lateF n k S x + (if Hole n k S x then 12 else 0) +
      (if 3*n < 4*x ∧ 32*x ≤ 27*n ∧ Triple k S x ∧ ¬Mark n k S x then 6 else 0) +
      3*rear n k S x ≤
    3*fee n k S x + (if Hole n k S x ∧ PairZ n k S x then 6 else 0) := by
  have hu := upperMem.mp hx
  by_cases m : Mark n k S x
  · simp [first,lateF,rear,fee,raw,Hole,m]
  by_cases h : 16*x ≤ 9*n
  · have t : tick n x = 3*x := by rw [tick, if_pos (by omega)]
    have f : front n x := by unfold front; rw [t]; omega
    have u : ¬3*(n:ℤ) < 4*x := by omega
    have d : ¬27*(n:ℤ) < 16*tick n x := by omega
    have r : 5*x ≤ 3*n := by omega
    by_cases p : PairZ n k S x <;>
      simp [lateF,first,rear,fee,raw,Hole,h,m,f,u,d,r,p]
  by_cases a : 3*n < 4*x ∧ 32*x ≤ 27*n
  · have t : tick n x = 2*x := by rw [tick,if_neg (by omega), if_pos a.1]
    have f : front n x := by unfold front; rw [t]; omega
    have d : ¬27*(n:ℤ) < 16*tick n x := by omega
    have r : ¬5*x ≤ 3*n := by omega
    have s : ¬128*x ≤ 81*n := by omega
    by_cases p : Triple k S x <;>
      simp [lateF,first,rear,fee,raw,Hole,h,m,f,d,r,s,a.1,a.2,p]
  have stop : ∀ p : Prop, ¬(3*n < 4*x ∧ 32*x ≤ 27*n ∧ p) :=
    fun _ b => a ⟨b.1,b.2.1⟩
  simp only [lateF,first,rear,fee,Hole,h,false_and,stop,if_false]
  split_ifs <;> omega

theorem balance (g : Good n k S) :
    2*(∑ x ∈ upper n, first n k S x) + (∑ x ∈ upper n, lateF n k S x) +
    12*(holes n k S).card + 3*(∑ x ∈ upper n, rear n k S x) ≤
      3*(∑ x ∈ upper n, fee n k S x) + 6 := by
  have b :
      2*(∑ x ∈ upper n, first n k S x) + (∑ x ∈ upper n, lateF n k S x) +
      12*(holes n k S).card + 6*(tails n k S).card + 3*(∑ x ∈ upper n, rear n k S x) ≤
      3*(∑ x ∈ upper n, fee n k S x) + 6*(heads n k S).card := by
    have count (p : ℤ → Prop) [DecidablePred p] (d : ℕ) :
        d*((upper n).filter p).card = ∑ x ∈ upper n, if p x then d else 0 := by
      rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_comm]
    unfold holes heads tails
    rw [count _ 12, count _ 6, count _ 6]
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_le_sum (fun _ h => balanceAt h)
  have := alternate g
  omega

#print axioms balance
end Joint357
