import SharpAttach
import SharpFill
import Synthesis

/-! # Precise finite construction still needed for the asymptotic

The input supplies prime-coordinate data with numerical stock bounds,
together with a way to test every nontrivial deletion. It does not assume
an integer covering set. The conclusions quantify over every integer and
every reassignment, via the CRT and the base digit arguments. -/
noncomputable section
namespace E1189.Sharp
open Finset Chain Construct.Data SharpFill Filter Topology
open scoped Classical
set_option maxHeartbeats 2600000
variable {x k : ℕ}

structure Rows (x k : ℕ) where
  J : Type
  A : Type
  [fj : Fintype J]
  [fa : Fintype A]
  lengths : J → ℕ
  axes : A → Finset J
  used : ∀ l, (axes l).Nonempty
  large : ∀ j, 1 < lengths j
  localTests : CoordinateData lengths axes
  ns : List ℕ
  e : ℕ → ℕ
  bound : ℕ
  base : Foundation ns e bound x
  apart : ∀ n ∈ ns, ∀ j, n.Coprime (lengths j)
  must : ℕ → Finset ℕ
  pins : ∀ n ∈ ns, ∃ r ∈ rows (Moduli lengths axes), n ^ e n ∈ must r
  supply : ∀ r ∈ rows (Moduli lengths axes), must r ⊆ stockAt e ns x r
  slots : ∀ r ∈ rows (Moduli lengths axes),
    (must r).card ≤ (labels (Moduli lengths axes) r).card
  capacity : ∀ r ∈ rows (Moduli lengths axes),
    (labels (Moduli lengths axes) r).card ≤ (stockAt e ns x r).card
  size : Digits.count e ns + Fintype.card A = k

theorem Rows.sound (s : Rows x k) : Hit x k := by
  let _ := s.fj
  let _ := s.fa
  let q := Moduli s.lengths s.axes
  have st : Stock (Digits.D s.e s.ns) (ambient s.lengths) q (stockAt s.e s.ns x) s.must :=
    { cop := (Digits.cop_D (fun n hn => (Nat.coprime_prod_right_iff.mpr
        fun j _ => s.apart n hn j).symm)).symm
      outside := outer_dvd s.lengths s.axes
      large := fun l => outer_large s.lengths s.axes l (s.used l) s.large
      divides := fun _ _ _ hm => (Digits.mem_available.mp hm).2.2
      allowed := s.supply
      lower := s.slots
      upper := s.capacity }
  obtain ⟨mult,ready,b,bc,bh,_⟩ := Digits.build s.base.order s.base.primes s.base.expo
    s.base.bound s.base.enough
  obtain ⟨real,ess⟩ := s.localTests.force
  have top := top_of_powers ready.cop s.pins
  obtain ⟨S,irr,hc,height,_⟩ := st.realize top b real ess
    (fun m hm => (bh m hm).trans s.base.height)
    (fun r _ => within s.e s.ns x r)
  rw [bc,s.size] at hc
  exact ⟨S,irr,hc,fun d hd => Finset.sup_le_iff.mp height d hd⟩

/-- A constructive target involving only the local prime-coordinate data,
capacity and explicit endpoints. -/
def DenseRows : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < (1-Real.log 2)/2 →
    ∀ᶠ x : ℕ in atTop,
      ∃ (ι : Type) (A : Finset ι) (b d : ℕ) (lo hi copies : ι → ℕ),
      (∀ i ∈ A,1 ≤ copies i) ∧
      (∀ i ∈ A,lo i ≤ hi i) ∧
      (∑ i ∈ A,hi i) ≤ d ∧
      (∀ i ∈ A, lo i < hi i → copies i - 1 ≤
        (∑ j ∈ A with copies j = 2,(hi j - lo j)) + 1) ∧
      (actual A b d copies lo : ℝ) ≤ ε*x ∧
      (1-Real.log 2-ε)*x ≤ (actual A b d copies hi : ℝ) ∧
      ∀ n : ι → ℕ, (∀ i ∈ A,lo i ≤ n i ∧ n i ≤ hi i) →
        Nonempty (Rows x (actual A b d copies n))

theorem DenseRows.families (h : DenseRows) : GridFamilies (1-Real.log 2) := by
  intro ε ep small
  apply (h ε ep small).mono
  rintro x ⟨ι,A,b,d,lo,hi,copies,pos,ok,room,cap,low,high,realize⟩
  refine ⟨ι,A,b,d,lo,hi,copies,pos,ok,room,cap,low,high,?_⟩
  intro n hn
  obtain ⟨a⟩ := realize n hn
  exact a.sound

theorem sharp_of_dense_rows (h : DenseRows) :
    Tendsto (fun k : ℕ => (leastModulus k : ℝ) / k) atTop (𝓝 (1/(1-Real.log 2))) :=
  h.families.sharp

#print axioms Rows.sound
#print axioms sharp_of_dense_rows
end E1189.Sharp
