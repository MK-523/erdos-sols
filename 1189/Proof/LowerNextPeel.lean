import LowerNextLift

/-! # The last missing multiple in the prime power sieve

For any admissible prime power q = p^(a+1) the necessary condition
is (p+1)q ≤ x.  At the previous cutoff pq the putative p-th
multiple is pq itself, eliminated by an earlier sieve step.
-/
noncomputable section
namespace E1189.SharpPool
open Finset
open scoped Classical
set_option maxHeartbeats 1500000

variable {x d p q : ℕ}


def source (x : ℕ) := (range (x+1)).filter fun n => 1 < n

theorem mem_source : d ∈ source x ↔ 1 < d ∧ d ≤ x := by
  simp [source,and_comm,Nat.lt_succ_iff]

theorem prune_append (A B : List ℕ) (U : Finset ℕ) :
    prune U (A ++ B) = prune (prune U A) B := by
  induction A generalizing U with
  | nil => rfl
  | cons d A ih => exact ih (peel U d)

theorem peel_power (hp : Nat.Prime p) (e : ℕ) {V : Finset ℕ}
    (size : (inside V (p^(e+1))).card < p) (hd : d ∈ peel V (p^(e+1))) :
    ¬p^(e+1) ∣ d := by
  let a := p^(e+1)
  let L := period (elems (outside V a))
  have nd : ¬a ∣ L := power_period hp e _ (fun _ ht => (mem_filter.mp (mem_elems.mp ht)).2)
  have test : separate a L (inside V a).card := by
    intro i hi j hj eq
    have li : i < p := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) size
    have lj : j < p := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) size
    have m : (0:ℤ) + ↑(i*L) ≡ 0 + ↑(j*L) [ZMOD (a:ℤ)] := by
      simpa only [zero_add,Int.ModEq, Int.natCast_emod] using congrArg (fun i : ℕ => (i:ℤ)) eq
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact (Expanded.different hp nd lt lj m).elim
    · rfl
    · exact (Expanded.different hp nd gt li m.symm).elim
  rw [peel, if_pos test] at hd
  exact (mem_filter.mp hd).2

theorem below {W : Finset ℕ} (vw : Valid W) (hp : p.Prime) (hq : 0 < q)
    (small : ∀ t ∈ inside W q, t < q*p) :
    (inside W q).card < p := by
  let T := inside W q
  have v : Valid T := fun _ ht => vw _ (mem_filter.mp ht).1
  have up : T.sup id ≤ q*p-1 :=
    Finset.sup_le_iff.mpr fun d hd => Nat.le_sub_one_of_lt (small d hd)
  have eq : inside T q = T := by
    ext d
    exact ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,(mem_filter.mp h).2⟩⟩
  have s := multiple_count (q:=q) v up
  rw [eq] at s
  apply lt_of_le_of_lt s
  apply (Nat.div_lt_iff_lt_mul hq).mpr
  rw [Nat.mul_comm p q]
  exact Nat.sub_lt (Nat.mul_pos hq hp.pos) (by decide)

theorem necessary (hd : d ∈ pool x) (hp : p.Prime) (e : ℕ) (dv : p^(e+1) ∣ d) :
    p^(e+1)*(p+1) ≤ x := by
  let q := p^(e+1)
  let U := source x
  let ds := (elems U).reverse
  change d ∈ prune U ds at hd
  have v : Valid U := fun _ ht => (mem_source.mp ht).1
  have upper : U.sup id ≤ x := Finset.sup_le_iff.mpr fun _ ht => (mem_source.mp ht).2
  have lo : 1 < q := lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by omega) _)
  obtain ⟨dlo,dhi⟩ := mem_source.mp (prune_sub U ds hd)
  have qhi : q ≤ x := (Nat.le_of_dvd (by omega) dv).trans dhi
  have trial : q ∈ ds := List.mem_reverse.mpr (mem_elems.mpr (mem_source.mpr ⟨lo,qhi⟩))
  have ord : ds.Pairwise (· > ·) :=
    List.pairwise_reverse.mpr (List.pairwise_lt_range.filter _)
  obtain ⟨A,B,h⟩ := List.append_of_mem trial
  rw [h,prune_append,prune] at hd
  rw [h] at ord
  have keep := prune_sub _ _ hd
  by_contra! bad
  apply peel_power hp e _ keep dv
  have pp := hp.two_le
  have qp : q < q*p := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt (show 0 < q by omega)
  apply below (fun t ht => v t (prune_sub U A ht)) hp (q:=q) (by omega)
  intro t ht
  obtain ⟨keepA,div⟩ := mem_filter.mp ht
  obtain ⟨tl,th⟩ := mem_source.mp (prune_sub U A keepA)
  by_contra! mul
  have eq : t = q*p := by
    obtain ⟨m,rfl⟩ := div
    have hi : m < p+1 := Nat.lt_of_mul_lt_mul_left (th.trans_lt bad)
    have le : p ≤ m := Nat.le_of_mul_le_mul_left mul (show 0 < q by omega)
    rw [show m = p by omega]
  subst t
  have earlier : q*p ∈ ds := List.mem_reverse.mpr (mem_elems.mpr
    (mem_source.mpr ⟨tl,th⟩))
  rw [h] at earlier
  have prev : p^((e+1)+1) ∈ A := by
    rw [pow_succ]
    rcases List.mem_append.mp earlier with insideA | next
    · exact insideA
    rcases List.mem_cons.mp next with same | tail
    · exact (qp.ne' same).elim
    have hlt : q*p < q := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ tail
    omega
  have next : x < p^((e+1)+2) := by
    rw [pow_succ, pow_succ, Nat.mul_assoc]
    apply lt_of_lt_of_le bad
    exact Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left p pp; omega)
  exact prune_power hp (e+1) next prev v upper keepA (by rw [pow_succ])

#print axioms necessary
end E1189.SharpPool
