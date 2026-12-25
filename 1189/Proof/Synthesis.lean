import ProductCover
import TuneBounds
import SupplyMass
import MultiplicityPower
import Erdos1189

/-! # From arithmetic data to actual irreducible sets
No hypotheses about coverage, assignments, survival or irreducibility enter
the certificate. All congruences are over ℤ.
-/
noncomputable section
namespace E1189.Construct.Data
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq Q] [LinearOrder P] {d : Data I P Q}

open Chain

structure Foundation (ns : List ℕ) (e : ℕ → ℕ) (Y x : ℕ) : Prop where
  order : ns.Pairwise (· > ·)
  primes : ∀ n ∈ ns, Nat.Prime n
  expo : ∀ n ∈ ns, 0 < e n
  bound : ∀ n ∈ ns, n ^ e n ≤ Y
  height : 2*Y^2 ≤ x
  enough : ∀ n ∈ ns, n-1 ≤ (Digits.candidates e ns n).card

def stockAt (e : ℕ → ℕ) (ns : List ℕ) (x r : ℕ) :=
  Digits.available e ns (x/r)

structure Material (d : Data I P Q) (ns : List ℕ) (e : ℕ → ℕ) (x : ℕ)
    (must : ℕ → Finset ℕ) : Prop where
  large : ∀ j, 1 < d.width j
  cop : ∀ i j, i ≠ j → (d.width i).Coprime (d.width j)
  apart : ∀ n ∈ ns, ∀ j, n.Coprime (d.width j)
  powers : ∀ n ∈ ns, ∃ r ∈ rows d.outsideProduct, n ^ e n ∈ must r
  incl : ∀ r ∈ rows d.outsideProduct, must r ⊆ stockAt e ns x r
  lower : ∀ r ∈ rows d.outsideProduct, (must r).card ≤ (labels d.outsideProduct r).card
  upper : ∀ r ∈ rows d.outsideProduct, (labels d.outsideProduct r).card ≤ (stockAt e ns x r).card

variable {ns : List ℕ} {e : ℕ → ℕ} {Y x k : ℕ} {must : ℕ → Finset ℕ}
  {c : Params P} {T : Finset ℕ} {y : ℚ} [Nontrivial I]

theorem Material.rows_ok (s : d.Material ns e x must) :
    Stock (Digits.D e ns) (ambient d.width) d.outsideProduct (stockAt e ns x) must where
  cop := (Digits.cop_D (fun n hn => (Nat.coprime_prod_right_iff.mpr
    fun j _ => s.apart n hn j).symm)).symm
  outside l := outer_dvd d.width d.supp l
  large l := outer_large d.width d.supp l (d.support_used l) s.large
  divides _ _ _ hm := (Digits.mem_available.mp hm).2.2
  allowed := s.incl
  lower := s.lower
  upper := s.upper

theorem within (e : ℕ → ℕ) (ns : List ℕ) (x r m : ℕ)
    (hm : m ∈ stockAt e ns x r) : m * r ≤ x :=
  (Nat.mul_le_mul_right _ (Digits.mem_available.mp hm).2.1).trans (Nat.div_mul_le_self _ _)

def qualifying (k x : ℕ) (y : ℚ) :=
  (familyAt k x).filter fun S => y ≤ reciprocal S

structure Conclusion (k x : ℕ) (y : ℚ) (N : ℕ) : Prop where
  witness : ∃ S : Finset ℕ, Irred S ∧ S.card = k ∧ S.sup id ≤ x ∧ y ≤ reciprocal S
  minimum : leastModulus k ≤ x
  reciprocalMaximum : y ≤ maxReciprocal k
  count : N ≤ (qualifying k x y).card

theorem finish {N : ℕ}
    (yes : ∃ S : Finset ℕ, Irred S ∧ S.card = k ∧ S.sup id ≤ x ∧ y ≤ reciprocal S)
    (num : N ≤ (qualifying k x y).card) :
    Conclusion k x y N := by
  refine ⟨yes,?_,?_,num⟩
  · obtain ⟨S,hi,hk,hx,_⟩ := yes
    have mem : S.sup id ∈ Largest k := ⟨S,hi,hk,rfl⟩
    exact ((exact_minimum k ((nonempty_iff k).mp ⟨_,mem⟩)).2 mem).trans hx
  · obtain ⟨S,hi,hk,_,hy⟩ := yes
    have mem : S.sup id ∈ Largest k := ⟨S,hi,hk,rfl⟩
    exact hy.trans ((exact_mass k ((nonempty_iff k).mp ⟨_,mem⟩)).2 ⟨S,hi,hk,rfl⟩)

theorem synthesis (base : Foundation ns e Y x) (bound : d.Bounds c)
    (stock : d.Material ns e x must)
    (size : Digits.count e ns + d.count = k)
    (mass : y ≤ Digits.baseline e ns + requiredMass d.outsideProduct must) :
    Conclusion k x y (multiplicity d.outsideProduct (stockAt e ns x) must) := by
  obtain ⟨mult,ready,b,bc,bh,bm⟩ := Digits.build base.order base.primes base.expo base.bound base.enough
  obtain ⟨r,t⟩ := cover_and_force bound stock.large stock.cop
  have height := fun m hm => (bh m hm).trans base.height
  have other := fun m (_ : m ∈ rows d.outsideProduct) => within e ns x m
  have sz : (Digits.moduli e mult ns).card + Fintype.card d.Label = k := by
    rw [bc, d.label_count bound.fit bound.concentration.rpos,size]
  have lb : y ≤ reciprocal (Digits.moduli e mult ns) + requiredMass d.outsideProduct must :=
    mass.trans (add_le_add_left bm _)
  have top := top_of_powers ready.cop stock.powers
  have st := stock.rows_ok
  obtain ⟨S,hi,hc,hx,hm⟩ := st.realize top b r t height other
  refine finish ⟨S,hi,hc.trans sz,hx,lb.trans hm⟩ ?_
  have many := st.count top b r t height other
  rw [sz] at many
  apply many.trans
  apply card_le_card
  intro U h
  obtain ⟨mem,hr⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem,lb.trans hr⟩

#print axioms synthesis
end E1189.Construct.Data
