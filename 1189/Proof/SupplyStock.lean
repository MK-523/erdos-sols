import SupplyMass
import AllocateTop

/-!
# Deriving the outside multiplier stock from explicit cutoffs

For row r take the positive divisors through cap r. Require all those
through cut r and, for one designated row, all top base prime powers.
This links the divisor sieve to the choice of distinct multipliers.
-/

namespace E1189.Chain.Digits
open Finset
variable {L : Type} [Fintype L]
variable (e : ℕ → ℕ) (ns : List ℕ)

def tops := ns.toFinset.image fun n => n ^ e n
def poolAt (cap : ℕ → ℕ) (r : ℕ) := available e ns (cap r)
def mandatory (cut : ℕ → ℕ) (pin r : ℕ) :=
  available e ns (cut r) ∪ (if r = pin then tops e ns else ∅)

def massEstimate (q : L → ℕ) (cut : ℕ → ℕ) : ℚ :=
  ∑ r ∈ rows q, transfer (fun j => (j:ℚ) * density e ns j) (cut r) / (r:ℚ)

variable {e ns} {W x pin Y : ℕ} {q : L → ℕ} {cap cut : ℕ → ℕ}

theorem available_card (e : ℕ → ℕ) (ns : List ℕ) (z : ℕ) :
    (available e ns z).card ≤ z := by
  apply (card_le_card (filter_subset _ _)).trans
  rw [card_erase_of_mem (mem_range.mpr (by omega : 0 < z+1)),card_range,Nat.add_sub_cancel]

theorem mandatory_card (e : ℕ → ℕ) (ns : List ℕ) (cut : ℕ → ℕ) (pin r : ℕ) :
    (mandatory e ns cut pin r).card ≤ cut r + if r = pin then ns.length else 0 := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (available_card e ns _)
  by_cases h : r = pin
  · rw [if_pos h,if_pos h]
    exact card_image_le.trans (List.toFinset_card_le ns)
  · simp [h]

theorem mandatory_mass (e : ℕ → ℕ) (ns : List ℕ) (q : L → ℕ) (cut : ℕ → ℕ) (pin : ℕ) :
    massEstimate e ns q cut ≤ requiredMass q (mandatory e ns cut pin) := by
  unfold massEstimate requiredMass
  apply sum_le_sum
  intro r _
  have h := mass_of_row (z:=cut r) (row:=mandatory e ns cut pin r) e ns
    (subset_union_left)
  refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg r)).trans ?_
  rw [reciprocal,div_eq_mul_inv,sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro m _
  rw [Nat.cast_mul,div_mul_eq_div_div,div_eq_mul_inv (1 / (m:ℚ))]

theorem powers_present (present : pin ∈ rows q) (e : ℕ → ℕ) (ns : List ℕ) (cut : ℕ → ℕ) :
    ∀ n ∈ ns, ∃ r ∈ rows q, n ^ e n ∈ mandatory e ns cut pin r := by
  intro n hn
  refine ⟨pin,present,mem_union_right _ ?_⟩
  rw [if_pos rfl]
  exact mem_image.mpr ⟨n,List.mem_toFinset.mpr hn,rfl⟩

structure Quantities (e : ℕ → ℕ) (ns : List ℕ) (q : L → ℕ)
    (W x pin : ℕ) (cap cut : ℕ → ℕ) : Prop where
  cop : (D e ns).Coprime W
  outside : ∀ l, q l ∣ W
  large : ∀ l, 1 < q l
  present : pin ∈ rows q
  radix : ∀ n ∈ ns, 0 < n
  fit : ∀ n ∈ ns, n ^ e n ≤ cap pin
  limits : ∀ r ∈ rows q, cut r ≤ cap r
  small : ∀ r ∈ rows q, cap r * r ≤ x
  slots : ∀ r ∈ rows q, cut r + (if r = pin then ns.length else 0) ≤ (labels q r).card
  enough : ∀ r ∈ rows q, (labels q r).card ≤ (available e ns (cap r)).card

/-- A useful sufficient condition for the final numerical comparison. -/
theorem capacity {r : ℕ} (n : ℕ)
    (h : (n:ℚ) ≤ (r:ℚ) * density e ns r) :
    n ≤ (available e ns r).card :=
  Nat.cast_le (α:=ℚ) |>.mp (h.trans (supply_bound _ _ _))

theorem Quantities.stock (c : Quantities e ns q W x pin cap cut) :
    Stock (D e ns) W q (poolAt e ns cap) (mandatory e ns cut pin) where
  cop := c.cop
  outside := c.outside
  large := c.large
  divides _ _ _ h := (mem_available.mp h).2.2
  allowed r hr := by
    intro m hm
    apply mem_available.mpr
    rcases mem_union.mp hm with h | h
    · obtain ⟨pos,le,dv⟩ := mem_available.mp h
      exact ⟨pos,le.trans (c.limits r hr),dv⟩
    · split at h
      · next eq =>
        subst r
        obtain ⟨n,hn,rfl⟩ := mem_image.mp h
        have nn := List.mem_toFinset.mp hn
        exact ⟨Nat.pow_pos (c.radix _ nn),c.fit _ nn,top_dvd _ nn⟩
      · exact (notMem_empty _ h).elim
  lower r hr := (mandatory_card _ _ _ _ _).trans (c.slots r hr)
  upper := c.enough

theorem Quantities.height (c : Quantities e ns q W x pin cap cut) :
    ∀ r ∈ rows q, ∀ m ∈ poolAt e ns cap r, m * r ≤ x :=
  fun r hr _ hm => (Nat.mul_le_mul_right _ (mem_available.mp hm).2.1).trans (c.small r hr)

/-- Numerical data and the outside product cover give an irreducible
set, its exact cardinality, and simultaneous bounds. -/
theorem Quantities.conclude (c : Quantities e ns q W x pin cap cut)
    (ord : ns.Pairwise (· > ·)) (prime : ∀ n ∈ ns, Nat.Prime n)
    (exps : ∀ n ∈ ns, 0 < e n)
    (bound : ∀ n ∈ ns, n ^ e n ≤ Y) (baseSmall : 2*Y^2 ≤ x)
    (baseSupply : ∀ n ∈ ns, n - 1 ≤ (candidates e ns n).card)
    (real : Realized q) (ess : Essential q) :
    ∃ S, Irred S ∧ S.card = count e ns + Fintype.card L ∧ S.sup id ≤ x ∧
      baseline e ns + massEstimate e ns q cut ≤ reciprocal S := by
  obtain ⟨mult,ready,_,_,small,mass⟩ := build ord prime exps bound baseSupply
  obtain ⟨S,irred,card,height,weight⟩ :=
    c.stock.digits ready (powers_present c.present _ _ _) real ess
      (fun n hn => (small n hn).trans baseSmall) c.height
  rw [← ready.reciprocal_eq] at weight
  exact ⟨S,irred,card,height,(add_le_add mass (mandatory_mass _ _ _ _ _)).trans weight⟩

#print axioms mandatory_mass
#print axioms Quantities.stock
#print axioms Quantities.conclude
end E1189.Chain.Digits

