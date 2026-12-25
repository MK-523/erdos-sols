import WideBaseSupply

/-!
# Supply for all base digits
In addition to 1 through n−1, each candidate row can take the even
integers strictly between n and 2n. Every prime factor is then below
n. Removing all multiples of excluded primes still leaves n−1 choices.
-/
namespace E1189.Construct.Data.WideBase
open Finset Chain Chain.Digits
set_option exponentiation.threshold 3500
set_option maxHeartbeats 1200000
variable {E : Finset ℕ} {u Y n z v : ℕ}

def pool (n : ℕ) := Ico 1 n ∪ (Ico (n/2+1) n).image (2 * ·)

theorem card_pool (n : ℕ) : (pool n).card = n-1 + (n - (n/2+1)) := by
  have dis : Disjoint (Ico 1 n) ((Ico (n/2+1) n).image (2 * ·)) := by
    apply disjoint_left.mpr
    intro v hv he
    obtain ⟨k,hk,rfl⟩ := mem_image.mp he
    have := mem_Ico.mp hk
    have := mem_Ico.mp hv
    omega
  have inj : Function.Injective (fun k : ℕ => 2*k) := fun _ _ e => by dsimp only at e; omega
  rw [pool,card_union_of_disjoint dis,card_image_of_injective _ inj,Nat.card_Ico,Nat.card_Ico]

theorem pool_properties (hv : v ∈ pool n) :
    0 < v ∧ v ≤ 2*n ∧ ∀ p, p.Prime → p ∣ v → p < n := by
  rcases mem_union.mp hv with lo | ev
  · obtain ⟨pos,small⟩ := mem_Ico.mp lo
    exact ⟨pos,by omega,fun p _ h => lt_of_le_of_lt (Nat.le_of_dvd pos h) small⟩
  · obtain ⟨k,hk,rfl⟩ := mem_image.mp ev
    obtain ⟨lo,hi⟩ := mem_Ico.mp hk
    refine ⟨by omega,by omega,?_⟩
    intro p prime pd
    rcases prime.dvd_mul.mp pd with left | right
    · have := Nat.le_of_dvd (by decide : 0 < 2) left
      omega
    · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < k) right) hi

theorem enough (card : E.card ≤ 358) (big : ∀ p ∈ E, 100000 ≤ p) (hn : n ≤ Y) :
    n-1 ≤ (candidates (expo Y) (ns E Y) n).card := by
  have sub : pool n ⊆ candidates (expo Y) (ns E Y) n ∪ blocked E (2*n) := by
    intro v hv
    obtain ⟨pos,sz,small⟩ := pool_properties hv
    apply mem_union.mpr
    by_cases h : ∀ p ∈ E, ¬ p ∣ v
    · exact Or.inl (mem_available.mpr ⟨pos,sz,dvd_previous hn pos sz h small⟩)
    · push Not at h
      obtain ⟨p,ep,pv⟩ := h
      exact Or.inr (mem_biUnion.mpr ⟨p,ep,multiple_mem pos sz pv⟩)
  have bound := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (blocked_le card big (2*n)) _))
  rw [card_pool] at bound
  omega

theorem digits_le (n j : ℕ) (hn : 1 < n) : j*(n-1)+1 ≤ n^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have pos : 1 ≤ n^j := Nat.pow_pos (by omega)
    have right := Nat.mul_le_mul_right (n-1) pos
    rw [one_mul] at right
    rw [Nat.succ_mul,pow_succ]
    calc
      _ ≤ n^j + n^j * (n-1) := by omega
      _ = n^j * n := by
        calc
          _ = n^j*1 + n^j*(n-1) := by rw [mul_one]
          _ = n^j*n := by rw [← Nat.mul_add,show 1+(n-1) = n by omega]
      
theorem count_aux {ps : List ℕ} (good : ∀ p ∈ ps, p.Prime ∧ p ≤ Y) :
    Digits.count (expo Y) ps ≤ ps.length * (2*Y) := by
  induction ps with
  | nil => simp [Digits.count]
  | cons n ps ih =>
    have tail := ih (fun p hp => good p (List.mem_cons_of_mem _ hp))
    obtain ⟨pr,sz⟩ := good n List.mem_cons_self
    have np := pr.one_lt
    have pow : n^(expo Y n) ≤ 2*Y := Nat.pow_log_le_self _ (by omega)
    have weight : expo Y n * (n-1) ≤ 2*Y := by
      have := digits_le n (expo Y n) np
      omega
    rw [Digits.count,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add tail weight

theorem count_small (E : Finset ℕ) (Y : ℕ) :
    Digits.count (expo Y) (ns E Y) ≤ 2*Y^2 := by
  have ok : ∀ p ∈ ns E Y, p.Prime ∧ p ≤ Y := by
    intro p hp
    exact ⟨(mem_ns.mp hp).1,(mem_ns.mp hp).2.1⟩
  refine (count_aux ok).trans ((Nat.mul_le_mul_right _ (length_le E Y)).trans ?_)
  exact le_of_eq (by ring)

theorem growth {a b : ℕ} (hu : 10^12 ≤ u) (ha : a ≤ u) (hb : 1601 ≤ b) :
    a*(u^800)^2 ≤ u^b := by
  have pos : 0 < u := lt_of_lt_of_le (by decide) hu
  rw [← pow_mul]
  exact (Nat.mul_le_mul_right _ ha).trans
    ((pow_succ' u (800*2)).symm.le.trans (Nat.pow_le_pow_right pos hb))

theorem count_le (hu : 10^12 ≤ u) (E : Finset ℕ) :
    Digits.count (expo (u^800)) (ns E (u^800)) ≤ u^1601 :=
  (count_small _ _).trans (growth hu (le_trans (by decide) hu) (by decide))

theorem height (hu : 10^12 ≤ u) : 2 * (2 * u^800)^2 ≤ u^2400 := by
  rw [mul_pow,← mul_assoc]
  exact growth hu (le_trans (by decide) hu) (by decide)

theorem foundation (hu : 10^12 ≤ u) (card : E.card ≤ 358)
    (big : ∀ p ∈ E, 100000 ≤ p) :
    Foundation (ns E (u^800)) (expo (u^800)) (2 * u^800) (u^2400) where
  order := order _ _
  primes _ hn := (mem_ns.mp hn).1
  expo := by
    intro n hn
    obtain ⟨pr,sz,_⟩ := mem_ns.mp hn
    exact Nat.log_pos pr.one_lt (sz.trans (Nat.le_mul_of_pos_left _ (by decide)))
  bound := by
    intro n hn
    obtain ⟨pr,sz,_⟩ := mem_ns.mp hn
    exact Nat.pow_log_le_self _ (Nat.ne_of_gt
      (Nat.mul_pos (by decide) (lt_of_lt_of_le pr.pos sz)))
  height := height hu
  enough _ hn := enough card big (mem_ns.mp hn).2.1

#print axioms enough
#print axioms count_le
#print axioms foundation
end E1189.Construct.Data.WideBase
