import RisingBand
import WindowCode

namespace Credit357
open Finset
set_option maxHeartbeats 3200000
variable {S : ℕ → ℕ} {m n t u z c d : ℕ}

def Charge (S : ℕ → ℕ) (m n t z : ℕ) : Prop :=
  (Route S m t z ∧ 9*z ≤ 5*n) ∨
  (∃ c, Route S m t c ∧ Ready S m n c ∧ c-4 ≤ z ∧ z ≤ c)

lemma charge_exists (S : ℕ → ℕ) (m : ℕ) (large : 300 ≤ n) (ht : t ∈ candidates n) :
    ∃ z ∈ holes S m n ∪ goodCodes S m n, Charge S m n t z := by
  obtain ⟨c,hc⟩ := route_exists S m large ht
  by_cases low : 9*c ≤ 5*n
  · exact ⟨c,mem_union_left _ (route_small large ht hc low),Or.inl ⟨hc,low⟩⟩
  have a : Ready S m n c := ⟨t,ht,hc,by omega⟩
  have hh := ready_high large a
  by_cases full : Clear S m c
  · have member : c ∈ goodCodes S m n := by
      classical
      exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),a,full⟩
    exact ⟨c,mem_union_right _ member,Or.inr ⟨c,hc,a,by omega,le_rfl⟩⟩
  · unfold Clear at full
    obtain ⟨x,h⟩ := not_forall.mp full
    obtain ⟨hx,hn⟩ := Classical.not_imp.mp h
    have xt := mem_Icc.mp hx
    have member : x ∈ holes S m n := mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),hn⟩
    exact ⟨x,mem_union_left _ member,Or.inr ⟨c,hc,a,xt⟩⟩

lemma charge_unique (large : 300 ≤ n) (ht : t ∈ candidates n) (hu : u ∈ candidates n)
    (a : Charge S m n t z) (b : Charge S m n u z) : t = u := by
  rcases a with ⟨a,at'⟩|⟨c,a,r,lo,hi⟩ <;> rcases b with ⟨b,bt⟩|⟨d,b,s,lo',hi'⟩
  · exact route_inj large ht hu a b
  · have := ready_high large s
    omega
  · have := ready_high large r
    omega
  · rcases lt_trichotomy c d with h|h|h
    · have := ready_separate large r s h
      omega
    · subst d
      exact route_inj large ht hu a b
    · have := ready_separate large s r h
      omega

theorem repaired_count (S : ℕ → ℕ) (m : ℕ) (large : 300 ≤ n) :
    n ≤ 90*((holes S m n).card + (goodCodes S m n).card) + 270 := by
  classical
  let f := fun t => if h : t ∈ candidates n then
    Classical.choose (charge_exists S m large h) else 0
  have spec (t) (h : t ∈ candidates n) :
      f t ∈ holes S m n ∪ goodCodes S m n ∧ Charge S m n t (f t) := by
    simp only [f,dif_pos h]
    exact Classical.choose_spec (charge_exists S m large h)
  have sub : (candidates n).card ≤ (holes S m n ∪ goodCodes S m n).card := by
    apply card_le_card_of_injOn f (fun t h => (spec t h).1)
    intro t ht u hu eq
    have g := (spec t ht).2
    rw [eq] at g
    exact charge_unique large ht hu g (spec u hu).2
  have c := sub.trans (card_union_le _ _)
  rw [candidates,Nat.card_Icc] at c
  omega

#print axioms repaired_count
end Credit357
