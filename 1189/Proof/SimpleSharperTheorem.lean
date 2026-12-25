import SimpleSharperScale
import LinearTheorem

/-! # The improved unconditional bound for the maximum modulus -/
noncomputable section
namespace E1189.Simple
open Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {u r w k s : ℕ}

theorem sharper_exists : ∃ s w : ℕ, 648000000 ≤ s ∧ Huge w ∧ s^(2*s) ≤ w := by
  obtain ⟨z,hz⟩ := huge_exists
  suffices h : ∀ s : ℕ, 648000000 ≤ s → ∃ w : ℕ, 648000000 ≤ s ∧ Huge w ∧ s^(2*s) ≤ w from
    ⟨_,h 648000000 le_rfl⟩
  intro s hs
  exact ⟨max z (s^(2*s)),hs,⟨hz.big.trans (le_max_left _ _),
    hz.enough.trans (le_max_left _ _)⟩,le_max_right _ _⟩

theorem sharper_instance_at (h : Huge u) (hs : 648000000 ≤ s) (su : s^(2*s) ≤ u)
    (a : Choice u) (hk : u^180 ≤ k) (le : 104961*k ≤ 4*u^200) :
    ∃ (d : Data (Fin 2) (Big u) Unit) (c : Params (Big u)),
    d.SimpleRows u ∧
    (∀ n ∈ SimpleBase.ns a.E (u^46), ∀ j, n.Coprime (d.width j)) ∧
    d.Bounds c ∧ baseCount a + d.count = k := by
  obtain ⟨p0,g0⟩ := onto h 0
  obtain ⟨p1,g1⟩ := onto h 1
  let init := initial p0 p1
  let d := a.form (fun _ => 1) init
  let C : Big u → ℕ := fun p => cap u p.val
  have good (p : Big u) : 1 ≤ C p ∧ C p ≤ u^21 ∧ 2*C p*p.val ≤ u^100 :=
    cap_good h (prime_range h p).2.1 (prime_range h p).2.2
  have start_t (p : Big u) : init p () ≤ 1 := by unfold init initial; split <;> decide
  have lowK : baseCount a + d.count ≤ k := by
    apply le_trans _ hk
    exact low (d:=d) h (size h) (fun i => a.small (.inl i)) (fun i => (a.prod i).2)
      (fun p => (prime_range h p).2.2) (a.small (.inr (.inr ()))) rfl
      (fun _ => rfl) start_t (SimpleBase.count_le h.big a.E)
  have highK : k ≤ baseCount a + (d.adjust C).count := by
    have he := le.trans (sharper_high h hs su (d.adjust C) rfl (fun _ => rfl))
    unfold Construct.Data.count
    omega
  have hb := h.big
  obtain ⟨R,t,pos,up,tl,tu,exactK⟩ := d.simpleTune (cap:=C) (by omega) rfl
    start_t (incs h p0 p1) (size h) (fun p => (good p).1) (fun p => (good p).2.1)
    lowK highK
  let m := a.form R t
  have tlim (p : Big u) : m.t p () ≤ u^50 :=
    (tu p).trans ((Nat.mul_le_mul_right _ (start_t p)).trans (by rw [one_mul]))
  have rlim (p : Big u) : m.R p ≤ u^21 := (up p).trans (good p).2.1
  have fit_m : m.Fits := fit h (fun p => rfl) tlim rfl (a.prime (.inr (.inr ()))).two_le
    (fun i => (a.prod i).1) (fun p => (prime_range h p).2.1) rlim
  have scaled (p : Big u) : 2 * m.R p * m.p p ≤ u^100 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (up p))).trans (good p).2.2
  have rows_m : m.SimpleRows u := ⟨h.big,fun j => (a.width_prime R t h j).one_lt,
    a.cop R t h,fit_m,fun i => a.small (.inl i),fun i j => a.small (.inr (.inl (i,j))),
    a.small (.inr (.inr ())),fun i => (a.prod i).1,fun i => (a.prod i).2,
    fun p => (prime_range h p).2.2,rlim,rfl,tlim,size h,scaled⟩
  have con : m.MediumBounds (fun _ => 2*u^50) (u^5) (u^5) :=
    concentrate h (fun _ => rfl) tlim rfl rows_m.med
  have ord (b : Unit) : ∃ p, 0 < m.t p b := by
    cases b
    obtain ⟨T,ht,s⟩ := incs h p0 p1
    obtain ⟨p,hp⟩ := card_pos.mp ((Nat.pow_pos h.pos).trans_le s)
    exact ⟨p,lt_of_lt_of_le (show 0 < initial p0 p1 p () by rw [ht p hp]; decide) (tl p)⟩
  have test (p : Big u) : ∃ q, m.group p ≠ m.group q ∧ ∀ b, m.t q b = 0 := by
    have z (q : Big u) (hq : q = p0 ∨ q = p1) : t q () = 0 := by
      have he : d.t q () = 0 := if_pos hq
      have ht := tu q
      rw [he,zero_mul] at ht
      exact Nat.eq_zero_of_le_zero ht
    by_cases hp : side p = 0
    · exact ⟨p1,show side p ≠ side p1 by rw [hp,g1]; decide,fun _ => z _ (Or.inr rfl)⟩
    · exact ⟨p0,show side p ≠ side p0 by rw [g0]; exact hp,fun _ => z _ (Or.inl rfl)⟩
  have bd := fromScale (d:=m) (separated h)
    (fun p q ne => (Nat.coprime_primes (prime_range h p).1 (prime_range h q).1).mpr
      fun eq => ne (Subtype.ext eq))
    (fun p => (Nat.pow_le_pow_right h.pos (by decide : 78 ≤ 79)).trans
      (prime_range h p).2.1.le)
    (fun p => by
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_right _ (show m.R p ≤ 2*m.R p by omega)).trans (scaled p))
    (fun p => show u^78 ≤ 4*u^78 by omega) rfl fit_m
    (fun i => (a.prime (.inl i)).one_lt) (onto h) con ord pos test
  exact ⟨m,_,rows_m,a.apart R t h,bd,exactK⟩

theorem sharper_upper_and_count (hz : Huge w) (hs : 648000000 ≤ s) (hw : s^(2*s) ≤ w)
    (hk : start w ≤ k) :
    leastModulus k ≤ 26241*k ∧
    2^k ≤ (familyAt k (26241*k)).card ^ 130 := by
  obtain ⟨v,h,hv,⟨a⟩,k0,k1,k2⟩ := sharper_scales hz hw hk
  obtain ⟨d,c,rows,ap,bd,sz⟩ := sharper_instance_at h hs hv a k0 k1
  obtain ⟨m,n⟩ := result h a.E_large a.E_small a.E_card rows ap bd k0 sz
  exact ⟨m.trans k2,n.trans (Nat.pow_le_pow_left (card_le_card (mono_family k2)) 130)⟩

theorem sharper_linear : ∃ K, ∀ k ≥ K,
    13*(k+4) ≤ 4*leastModulus k ∧ leastModulus k ≤ 26241*k ∧
    2^k ≤ (familyAt k (26241*k)).card ^ 130 := by
  obtain ⟨s,z,hs,hz,hw⟩ := sharper_exists
  exact ⟨max (FactorialSieve.threshold 360 100000) (start z),
    fun k hk => ⟨FactorialSieve.thirteen_fourths ((le_max_left _ _).trans hk),
      sharper_upper_and_count hz hs hw ((le_max_right _ _).trans hk)⟩⟩

theorem sharper_direct : ∃ K, ∀ k ≥ K,
    ∃ S : Finset ℕ, S.card = k ∧ (∀ d ∈ S, 1 < d ∧ d ≤ 26241*k) ∧
      (∃ a : ℕ → ℤ, ∀ x : ℤ, ∃ d ∈ S, x ≡ a d [ZMOD (d : ℤ)]) ∧
      (∀ T : Finset ℕ, T ⊂ S → ∀ b : ℕ → ℤ,
        ∃ x : ℤ, ∀ d ∈ T, ¬ x ≡ b d [ZMOD (d : ℤ)]) := by
  obtain ⟨K,h⟩ := sharper_linear
  refine ⟨max 5 K,fun k hk => ?_⟩
  have bound := (h k ((le_max_right _ _).trans hk)).2.1
  obtain ⟨S,hi,sz,eq⟩ := (exact_minimum k ((le_max_left _ _).trans hk)).1
  refine ⟨S,sz,fun d hd => ⟨hi.1 d hd,?_⟩, hi.2.1,?_⟩
  · rw [← eq] at bound
    exact (le_sup (f:=id) hd).trans bound
  · intro T sub b
    by_contra! no
    exact hi.2.2 T sub ⟨b,no⟩

#print axioms sharper_upper_and_count
#print axioms sharper_linear
#print axioms sharper_direct
end E1189.Simple

