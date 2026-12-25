import TenForce
import TenMany
import TenStock
noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 5000
set_option linter.unusedSectionVars false
variable {u s k x : ℕ}
variable {a : Choice u} {R : Big u → ℕ} {t : Big u → Q u → ℕ} {p₀ : Big u}

theorem gate_product {P B : Type} [Fintype P] [LinearOrder P] [Fintype B] [DecidableEq B] (d : Data (Fin 17) P B) :
    d.blockProduct d.gateBlock = ∏ i, d.g i := by
  have inj : Function.Injective d.gateIx := fun _ _ eq => Sum.inl.inj eq
  unfold blockProduct Moduli gateBlock
  rw [blockSupp]
  rw [Finset.prod_image inj.injOn]
  rfl

theorem gate_size (d : System u) :
    d.F ≤ ∏ i, d.g i := by
  rw [← d.gates_card]
  have hm : Fintype.card d.GRow ≤ Fintype.card d.Gate :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  apply hm.trans
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact le_rfl

theorem sel_product {P B : Type} [Fintype P] [LinearOrder P] [Fintype B] [DecidableEq B] (d : Data (Fin 17) P B) (i : Fin 17) :
    d.blockProduct (d.selBlock i) = d.H i := by
  have inj : Function.Injective (d.selIx i) := by
    intro a b
    simp [selIx]
  unfold blockProduct Moduli selBlock
  rw [blockSupp]
  rw [Finset.prod_image inj.injOn]
  rfl

theorem med_product (d : System u) (b : Q u) :
    d.blockProduct (d.medBlock b) = d.q b := by
  unfold blockProduct Moduli medBlock
  rw [blockSupp,prod_singleton]
  rfl

theorem big_product (d : System u) (p : Big u) :
    d.blockProduct (d.bigBlock p) = d.p p := by
  unfold blockProduct Moduli bigBlock
  rw [blockSupp,prod_singleton]
  rfl

theorem trig_product (d : System u) (p : Big u) (j : Option (Fin 20)) :
    d.blockProduct (d.trigBlock p j) = d.p p * d.width (d.trigIx p j) := by
  have ne : d.bigIx p ≠ d.trigIx p j := (Fits.trig_ne (d:=d) p j).symm
  unfold blockProduct Moduli trigBlock
  rw [blockSupp,prod_insert (by simpa using ne),prod_singleton]
  rfl



theorem room (h : Huge u) (a : Choice u) (R : Big u → ℕ) (t : Big u → Q u → ℕ)
    (i : Fin 17) : u^600 ≤ (form a R t).H i - (form a R t).J i := by
  let d := form a R t
  have j : d.J i ≤ Fintype.card (Big u) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have lo : u^1194 ≤ d.H i := (a.prod i).1
  have := size h
  have s := Bigger h (show 1193 < 1194 by decide)
  have l := Nat.pow_le_pow_right h.pos (show 600 ≤ 1193 by decide)
  change u^600 ≤ d.H i - d.J i
  omega

theorem largeWidth (h : Huge u) (a : Choice u) (R : Big u → ℕ) (t : Big u → Q u → ℕ) :
    ∀ i, 1 < (form a R t).width i := fun i => (widthPrime h a R t i).one_lt

theorem selectorRows (h : Huge u) (a : Choice u) (R : Big u → ℕ) (t : Big u → Q u → ℕ) :
    let d := form a R t
    d.H 0 ∈ rows d.outsideProduct ∧ u^600 ≤ (labels d.outsideProduct (d.H 0)).card := by
  let d := form a R t
  have b := largeWidth h a R t
  have c := cop h a R t
  have bound : u^600 ≤ (labels d.outsideProduct (d.H 0)).card := by
    rw [← sel_product d 0,d.fiber_count b c]
    exact room h a R t 0
  have pos := (Nat.pow_pos h.pos).trans_le bound
  obtain ⟨l,hl⟩ := card_pos.mp pos
  exact ⟨mem_image.mpr ⟨l,mem_univ _,(mem_filter.mp hl).2⟩,bound⟩

theorem maxSmall (h : Huge u) (hx : 101*u^2400 ≤ 400*x) {z r i j : ℕ}
    (a₁ : z ≤ u^i) (a₂ : r ≤ u^j) (sum : i+j < 2400) : z*r ≤ x := by
  apply (Nat.mul_le_mul a₁ a₂).trans
  rw [← pow_add]
  have := Bigger h sum
  omega

theorem enoughStock (h : Huge u) (a : Choice u) (rhi : ∀ p,R p ≤ topR p)
    (atp : allowed p₀ t) (hx : 101*u^2400 ≤ 400*x) :
    let d := form a R t
    ∀ r ∈ rows d.outsideProduct, (labels d.outsideProduct r).card ≤
      (stockAt (WideBase.expo (u^600)) (WideBase.ns a.E (u^600)) x r).card := by
  let d := form a R t
  have large := largeWidth h a R t
  have cp := cop h a R t
  intro m r hr
  have pos : 0 < r := by
    obtain ⟨l,_,rfl⟩ := mem_image.mp hr
    exact Nat.zero_lt_of_lt (outer_large d.width d.supp l (d.support_used l) large)
  obtain ⟨v,_,rfl⟩ := (d.row_iff large cp r).mp hr
  change (labels d.outsideProduct (d.blockProduct v)).card ≤ _
  rw [d.fiber_count large cp]
  have small (lim : d.blockProduct v ≤ u^1195) (c : d.blockSize v ≤ u^1195) :
      d.blockSize v ≤ (stockAt (WideBase.expo (u^600)) (WideBase.ns a.E (u^600)) x
        (d.blockProduct v)).card :=
    (c.trans (shortStock h a.E_small)).trans (WideRows.stock_le pos
      (maxSmall h hx le_rfl lim (by decide : 1202+1195 < 2400)))
  have tall (lim : d.blockProduct v ≤ u^1253) (c : d.blockSize v ≤ u^1001) :
      d.blockSize v ≤ (stockAt (WideBase.expo (u^600)) (WideBase.ns a.E (u^600)) x
        (d.blockProduct v)).card :=
    (c.trans (tallStock h a.E_small)).trans (WideRows.stock_le pos
      (maxSmall h hx le_rfl lim (by decide : 1145+1253 < 2400)))
  rcases v with _|i|q|p|⟨p,j⟩|⟨p,q⟩|w
  · have hg : (∏ i, d.g i) ≤ u^1195 := by
      apply (prod_le_prod' (s:=univ) (fun i _ => a.small (.inl i))).trans
      rw [prod_const,card_univ,Fintype.card_fin,← pow_mul]
      exact Nat.pow_le_pow_right h.pos (by decide)
    exact small ((gate_product d).trans_le hg) ((gate_size d).trans hg)
  · have hh : d.H i ≤ u^1195 := (a.prod i).2
    exact small ((sel_product d i).trans_le hh) ((Nat.sub_le _ _).trans hh)
  · have hm := (depth_bounds h a q).2.2.2.trans (Nat.pow_le_pow_right h.pos (show 800 ≤ 1195 by decide))
    exact small ((med_product d q).trans_le hm) ((Nat.sub_le _ _).trans hm)
  · have hp : d.p p ≤ u^1195 := (prime_range h p).2.2.trans
      (Nat.pow_le_pow_right h.pos (show 1193 ≤ 1195 by decide))
    apply small ((big_product d p).trans_le hp)
    change d.singles p ≤ _
    unfold singles;omega
  · have tj : d.width (d.trigIx p j) ≤ u^60 := by
      cases j with
      | none => exact a.small (.inl (d.group p))
      | some j => exact a.small (.inr (.inl (d.group p,j)))
    apply tall ((trig_product d p j).trans_le
      ((Nat.mul_le_mul (prime_range h p).2.2 tj).trans (by rw [← pow_add])))
    change (univ.filter fun v => d.axis p v = j).card ≤ _
    exact (card_le_univ _).trans ((Fintype.card_fin _).trans_le (heightHi h p))
  · cases q with
    | none =>
      apply tall ((many_mix_product d p none).trans_le
        ((Nat.mul_le_mul (prime_range h p).2.2 (a.small (.inr (.inr ())))).trans (by rw [← pow_add])))
      change t p none * depthQ (u:=u) none ≤ _
      rw [mul_comm]
      exact (peak h atp a p none).trans (Nat.pow_le_pow_right h.pos (by decide))
    | some q =>
      have e := (twin_stock h a rhi atp hx (.inr (p,q))).2
      exact (Nat.le_add_right _ _).trans e
  · exact (Nat.le_add_right _ _).trans (twin_stock h a rhi atp hx (.inl w)).2

#print axioms enoughStock
end E1189.Ten
