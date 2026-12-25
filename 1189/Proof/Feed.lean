import Synthesis
import SupplyStock

/-!
# Numerical hypotheses for the outside multiplier allocation

The row at pin reserves one slot per top base prime power. Each row
reserves all divisors through its chosen cutoff, which can be zero.
Only scalar prefix counts are needed to check the remaining capacity.
-/
noncomputable section
namespace E1189.Construct.Data
open Finset Chain Chain.Digits
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq Q] [LinearOrder P] {d : Data I P Q}
variable {ns : List ℕ} {e : ℕ → ℕ} {Y x k pin : ℕ} {cut : ℕ → ℕ}
  {c : Params P} {T : Finset ℕ} {y : ℚ}

structure Feed (d : Data I P Q) (ns : List ℕ) (e : ℕ → ℕ) (x pin : ℕ)
    (cut : ℕ → ℕ) : Prop where
  large : ∀ j, 1 < d.width j
  cop : ∀ i j, i ≠ j → (d.width i).Coprime (d.width j)
  apart : ∀ n ∈ ns, ∀ j, n.Coprime (d.width j)
  present : pin ∈ rows d.outsideProduct
  fit : ∀ n ∈ ns, n ^ e n ≤ x / pin
  slots : ∀ r ∈ rows d.outsideProduct,
    cut r + (if r = pin then ns.length else 0) ≤ (labels d.outsideProduct r).card
  capacity : ∀ r ∈ rows d.outsideProduct,
    (labels d.outsideProduct r).card ≤ (available e ns (x / r)).card

theorem Feed.limits (s : d.Feed ns e x pin cut) (r : ℕ) (hr : r ∈ rows d.outsideProduct) :
    cut r ≤ x / r :=
  le_trans (Nat.le_add_right _ _)
    ((s.slots r hr).trans ((s.capacity r hr).trans (available_card e ns (x/r))))

theorem Feed.material (s : d.Feed ns e x pin cut) (base : Foundation ns e Y x) :
    d.Material ns e x (mandatory e ns cut pin) where
  large := s.large
  cop := s.cop
  apart := s.apart
  powers := powers_present s.present e ns cut
  incl := by
    intro r hr m hm
    apply mem_available.mpr
    rcases mem_union.mp hm with h | h
    · obtain ⟨pos,le,dv⟩ := mem_available.mp h
      exact ⟨pos,le.trans (s.limits r hr),dv⟩
    · split at h
      · next eq =>
        subst r
        obtain ⟨n,hn,rfl⟩ := mem_image.mp h
        have nn := List.mem_toFinset.mp hn
        exact ⟨Nat.pow_pos (base.primes _ nn).pos,s.fit _ nn,top_dvd _ nn⟩
      · exact (notMem_empty _ h).elim
  lower r hr := (mandatory_card _ _ _ _ _).trans (s.slots r hr)
  upper := s.capacity

variable [Nontrivial I]

/-- The lower bound on reciprocal mass is evaluated from the sieve
at each cutoff. The conclusion retains the exact product of binomials. -/
theorem Feed.synthesis (s : d.Feed ns e x pin cut) (base : Foundation ns e Y x)
    (bound : d.Bounds c) (size : Digits.count e ns + d.count = k)
    (mass : y ≤ baseline e ns + massEstimate e ns d.outsideProduct cut) :
    Conclusion k x y
      (multiplicity d.outsideProduct (stockAt e ns x) (mandatory e ns cut pin)) :=
  Data.synthesis base bound (s.material base) size
    (mass.trans (add_le_add le_rfl (mandatory_mass _ _ _ _ _)))

/-- On rows with spare capacity, the same family of witnesses has
an exponential lower bound on its cardinality. -/
theorem Feed.exponential (s : d.Feed ns e x pin cut) (base : Foundation ns e Y x)
    (bound : d.Bounds c) (size : Digits.count e ns + d.count = k)
    (mass : y ≤ baseline e ns + massEstimate e ns d.outsideProduct cut)
    (sub : T ⊆ rows d.outsideProduct)
    (large : ∀ r ∈ T, 10000 ≤ (labels d.outsideProduct r).card)
    (density : 48*k ≤ 100 * ∑ r ∈ T, (labels d.outsideProduct r).card)
    (abundant : ∀ r ∈ T, (labels d.outsideProduct r).card +
      slack (labels d.outsideProduct r).card ≤ (available e ns (x/r)).card)
    (reserve : ∀ r ∈ T, cut r + (if r = pin then ns.length else 0) ≤
      slack (labels d.outsideProduct r).card) :
    2 ^ k ≤ (qualifying k x y).card ^ 130 := by
  have st := (s.material base).rows_ok
  have result := s.synthesis base bound size mass
  exact (st.exponential T sub large density abundant
    (fun r hr => (mandatory_card _ _ _ _ _).trans (reserve r hr))).trans
      (Nat.pow_le_pow_left result.count _)

#print axioms Feed.material
#print axioms Feed.synthesis
#print axioms Feed.exponential
end E1189.Construct.Data
