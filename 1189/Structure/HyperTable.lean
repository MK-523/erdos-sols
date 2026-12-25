import HyperLimit

/-! # The exact period table and a single-pass minimum formula

No height test is used by the minimum in this file. Its input consists of
prime factorizations with total weight at most n, and the corresponding
divisor antichains. -/
namespace E1189.Hyper
open Finset

def charge (N : ℕ) := (N.primeFactorsList.map (fun p => p-1)).sum

private theorem charge_prime {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime) :
    charge (N*p) = charge N + (p-1) := by
  have h := ((Nat.perm_primeFactorsList_mul hN hp.ne_zero).map (fun p => p-1)).sum_eq
  simpa [charge,Nat.primeFactorsList_prime hp] using h

private theorem table_valid {N c n : ℕ} (h : (N,c) ∈ table n) :
    N ≠ 0 ∧ charge N = c ∧ c ≤ n := by
  induction n generalizing N c with
  | zero =>
    have eq := mem_singleton.mp (show (N,c) ∈ ({(1,0)} : Finset (ℕ × ℕ)) from h)
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    simp [charge]
  | succ n ih =>
    rw [table] at h
    obtain ⟨⟨M,r⟩,mem,step⟩ := mem_biUnion.mp h
    obtain ⟨hm,eq,le⟩ := ih mem
    have old (e : (M,r) = (N,c)) : N ≠ 0 ∧ charge N = c ∧ c ≤ n+1 := by
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨hm,eq,le.trans (Nat.le_succ _)⟩
    simp only at step
    split at step
    · rename_i hp
      rcases mem_insert.mp step with e|e
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact ⟨mul_ne_zero hm hp.ne_zero,by rw [charge_prime hm hp]; omega,le_rfl⟩
      · exact old (mem_singleton.mp e).symm
    · exact old (mem_singleton.mp step).symm

private theorem row_list {ps : List ℕ} (hp : ∀ p ∈ ps, Nat.Prime p) :
    (ps.prod,(ps.map fun p => p-1).sum) ∈ table ((ps.map fun p => p-1).sum) := by
  induction ps with
  | nil => simp [table]
  | cons p ps ih =>
    have prime := hp p (List.mem_cons_self ..)
    have ge := prime.two_le
    let r := (ps.map fun p => p-1).sum
    have eq : p-1+r = r+(p-2)+1 := by omega
    rw [List.prod_cons,mul_comm,List.map_cons,List.sum_cons]
    change (ps.prod*p,p-1+r) ∈ table (p-1+r)
    rw [eq,table]
    have old := ih (fun _ h => hp _ (List.mem_cons_of_mem _ h))
    refine mem_biUnion.mpr ⟨(ps.prod,r),table_mono (by omega : r ≤ r+(p-2)) old,?_⟩
    simp only [show r+(p-2)+1-r+1 = p by omega,if_pos prime]
    exact mem_insert_self _ _

theorem periods_spec {N n : ℕ} :
    N ∈ periods n ↔ N ≠ 0 ∧ charge N ≤ n := by
  constructor
  · intro h
    obtain ⟨⟨M,r⟩,mem,rfl⟩ := mem_image.mp h
    obtain ⟨hm,eq,le⟩ := table_valid mem
    exact ⟨hm,eq.trans_le le⟩
  · rintro ⟨hn,le⟩
    have mem := row_list (ps:=N.primeFactorsList) (fun _ h => Nat.prime_of_mem_primeFactorsList h)
    exact mem_image.mpr ⟨_,table_mono le mem,Nat.prod_primeFactorsList hn⟩

theorem retained_spec {n D N : ℕ} :
    N ∈ retained n D ↔ N ≠ 0 ∧ charge N ≤ n ∧ max n D < N.divisors.card := by
  rw [retained,mem_filter,periods_spec,tau_eq]
  tauto

theorem factors_bound {n N : ℕ} (mem : N ∈ periods n) : (factors N).length ≤ n := by
  rw [factors,List.length_reverse]
  refine le_trans ?_ (periods_spec.mp mem).2
  unfold charge
  have aux (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) :
      ps.length ≤ (ps.map fun p => p-1).sum := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have := (hp _ (List.mem_cons_self ..)).two_le
      have := ih (fun _ h => hp _ (List.mem_cons_of_mem _ h))
      rw [List.length_cons,List.map_cons,List.sum_cons]
      omega
  exact aux _ (fun _ h => Nat.prime_of_mem_primeFactorsList h)

def heights (n : ℕ) : Edge :=
  (retained n 0).biUnion fun N => (fiber n N).image (fun S => S.sup id)

theorem heights_spec {n x : ℕ} : x ∈ heights n ↔ x ∈ Largest n := by
  constructor
  · intro hx
    obtain ⟨N,hn,hx⟩ := mem_biUnion.mp hx
    obtain ⟨S,hs,eq⟩ := mem_image.mp hx
    obtain ⟨irr,card,_⟩ := (fiber_spec (retained_spec.mp hn).1 n).mp hs
    exact ⟨S,irr,card,eq⟩
  · rintro ⟨S,irr,card,eq⟩
    have hn : S.lcm id ≠ 0 := lcm_ne_zero_iff.mpr
      fun _ hd => (lt_trans Nat.zero_lt_one (irr.1 _ hd)).ne'
    have gt : n < (S.lcm id).divisors.card := by
      rw [←card]
      apply card_lt_card
      refine ssubset_def.mpr ⟨fun d hd => Nat.mem_divisors.mpr ⟨dvd_lcm (f:=id) hd,hn⟩,?_⟩
      intro sub
      exact lt_irrefl 1 (irr.1 1 (sub (Nat.mem_divisors.mpr ⟨one_dvd _,hn⟩)))
    have inP := period_covered irr card
    have inside : S.lcm id ∈ retained n 0 :=
      retained_spec.mpr ⟨hn,(periods_spec.mp inP).2,by simpa using gt⟩
    exact mem_biUnion.mpr ⟨S.lcm id,inside,mem_image.mpr
      ⟨S,(fiber_spec hn n).mpr ⟨irr,card,rfl⟩,eq⟩⟩

/-- Minimum over the generated set of attainable heights. -/
def divisorMinimum (n : ℕ) :=
  if h : (heights n).Nonempty then (heights n).min' h else 0

theorem divisorMinimum_spec (n x : ℕ) :
    IsLeast (Largest n) x ↔ 5 ≤ n ∧ x = divisorMinimum n := by
  have least (hn : 5 ≤ n) : IsLeast (Largest n) (divisorMinimum n) := by
    have h : (heights n).Nonempty :=
      ⟨_,heights_spec.mpr (exact_minimum n hn).1⟩
    rw [divisorMinimum,dif_pos h]
    exact ⟨heights_spec.mp (min'_mem _ _),fun _ hx => min'_le _ _ (heights_spec.mpr hx)⟩
  constructor
  · intro h
    have hn := ((minimum_spec n x).mp h).1
    exact ⟨hn,h.unique (least hn)⟩
  · rintro ⟨hn,rfl⟩
    exact least hn

#print axioms periods_spec
#print axioms retained_spec
#print axioms factors_bound
#print axioms heights_spec
#print axioms divisorMinimum_spec
end E1189.Hyper
