import HyperTable
namespace E1189.Strict
open Hyper Finset

private theorem table_add {N r p : ℕ} (hp : p.Prime) (mem : (N,r) ∈ Hyper.table r) :
    (N*p,r+(p-1)) ∈ Hyper.table (r+(p-1)) := by
  have ge := hp.two_le
  have eq : r+(p-1) = r+(p-2)+1 := by omega
  rw [eq,Hyper.table]
  refine mem_biUnion.mpr ⟨(N,r),table_mono (by omega : r ≤ r+(p-2)) mem,?_⟩
  simp only [show r+(p-2)+1-r+1 = p by omega,if_pos hp]
  exact mem_insert_self _ _

private theorem in_table (J : Finset Short.Ax) (hp : ∀ t ∈ J, t.1.Prime) :
    ((∏ t ∈ J, t.1),∑ t ∈ J, (t.1-1)) ∈ Hyper.table (∑ t ∈ J, (t.1-1)) := by
  induction J using Finset.induction_on with
  | empty => simp [Hyper.table]
  | @insert t J ht ih =>
    rw [sum_insert ht,prod_insert ht,add_comm,mul_comm]
    exact table_add (hp _ (mem_insert_self _ _)) (ih (fun i hi => hp _ (mem_insert_of_mem hi)))

private theorem lcm_axis {S : Edge} {p a : ℕ} (hp : p.Prime)
    (dv : p^(a+1) ∣ S.lcm id) : ∃ d ∈ S, p^(a+1) ∣ d := by
  induction S using Finset.induction_on with
  | empty =>
    rw [lcm_empty] at dv
    have le : p ≤ p^(a+1) := Nat.le_self_pow (by omega) _
    have := Nat.le_of_dvd Nat.one_pos dv
    have := hp.two_le
    omega
  | @insert d S hd ih =>
    rw [lcm_insert] at dv
    rcases power_lcm hp (a+1) d (S.lcm id) dv with h|h
    · exact ⟨d,mem_insert_self _ _,h⟩
    obtain ⟨e,he,dve⟩ := ih h
    exact ⟨e,mem_insert_of_mem he,dve⟩

private def axisRow (N p : ℕ) : Finset Short.Ax :=
  (range (N.factorization p)).image fun a => (p,a)

private def axes (N : ℕ) := N.primeFactors.biUnion (axisRow N)

private theorem axes_product {N : ℕ} (hn : N ≠ 0) :
    (∏ t ∈ axes N, t.1) = N := by
  have dis : (↑N.primeFactors : Set ℕ).PairwiseDisjoint (axisRow N) := by
    intro p _ q _ ne
    apply disjoint_left.mpr
    intro t ht ht'
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    obtain ⟨b,_,eq⟩ := mem_image.mp ht'
    exact ne (congrArg Prod.fst eq).symm
  rw [axes,prod_biUnion dis]
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hn).symm
  apply prod_congr rfl
  intro p _
  rw [axisRow,prod_image (by intro a _ b _ h; exact congrArg Prod.snd h)]
  simp

theorem strict_period {n : ℕ} {S : Edge} (irr : Irred S) (card : S.card = n) :
    S.lcm id ∈ periods (n-1) := by
  let N := S.lcm id
  have hn : N ≠ 0 := lcm_ne_zero_iff.mpr
    fun _ hd => (lt_trans Nat.zero_lt_one (irr.1 _ hd)).ne'
  have h : ∀ t ∈ axes N, Short.Present S t := by
    intro t ht
    obtain ⟨p,hp,ht⟩ := mem_biUnion.mp ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    have prime := (Nat.mem_primeFactors.mp hp).1
    exact ⟨prime,lcm_axis (a:=a) prime
      ((prime.pow_dvd_iff_le_factorization hn).mpr (mem_range.mp ha))⟩
  have bound : (∑ t ∈ axes N, (t.1-1)) ≤ n-1 := by
    rcases (axes N).eq_empty_or_nonempty with a|a
    · rw [a,sum_empty]; omega
    have b := (Expanded.touches irr (axes N) a h).trans (card_le_card (filter_subset _ _))
    exact Nat.le_sub_of_add_le (b.trans_eq card)
  exact mem_image.mpr ⟨_,table_mono bound (in_table (axes N) (fun t ht => (h t ht).1)),
    axes_product hn⟩


theorem charge_le {S : Edge} (irr : Irred S) :
    charge (S.lcm id) ≤ S.card-1 :=
  (periods_spec.mp (strict_period irr rfl)).2

#print axioms charge_le
end E1189.Strict
