import WideInstance
import WideCross
import WideConcentration
noncomputable section
namespace E1189.Wide
open Finset Construct Construct.Data Chain
open scoped Classical
set_option exponentiation.threshold 3500
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {u r w k s : ℕ}


theorem separated (h : Huge u) : Separation (u^1200) (u^801) := by
  refine ⟨(le_trans (by decide : 2000 ≤ 10^12) h.big).trans
    (Nat.le_self_pow (by decide) _),?_⟩
  rw [← pow_mul,← pow_mul]
  have := Bigger h (show 2400 < 2403 by decide)
  change 16000000 * u^2400 ≤ u^2403
  omega

def baseCount (a : Choice u) := Digits.count (WideBase.expo (u^800)) (WideBase.ns a.E (u^800))

theorem sharper_exists : ∃ s w : ℕ, 10000000000 ≤ s ∧ Huge w ∧ s^(2*s) ≤ w := by
  have common : ∃ z, Huge z := ⟨max (10^12) (40000^(2*40000)),le_max_left _ _,le_max_right _ _⟩
  obtain ⟨z,hz⟩ := common
  suffices h : ∀ s : ℕ, 10000000000 ≤ s → ∃ w : ℕ, 10000000000 ≤ s ∧ Huge w ∧ s^(2*s) ≤ w from
    ⟨_,h 10000000000 le_rfl⟩
  intro s hs
  exact ⟨max z (s^(2*s)),hs,⟨hz.big.trans (le_max_left _ _),
    hz.enough.trans (le_max_left _ _)⟩,le_max_right _ _⟩

theorem sharper_instance_at (h : Huge u) (hs : 10000000000 ≤ s) (su : s^(2*s) ≤ u)
    (a : Choice u) (hk : u^2390 ≤ k) (le : 55*k ≤ u^2400) :
    ∃ (d : Data (Fin 17) (Big u) Unit) (c : Params (Big u)),
    (∀ p, d.p p = p.val) ∧ d.WideRows u ∧
    (∀ n ∈ WideBase.ns a.E (u^800), ∀ j, n.Coprime (d.width j)) ∧
    d.Bounds c ∧ baseCount a + d.count = k := by
  obtain ⟨p0,g0⟩ := onto h 0
  obtain ⟨p1,g1⟩ := onto h 1
  let init := initial p0 p1
  let d := a.form (fun _ => 1) init
  let C : Big u → ℕ := fun p => cap u p.val
  have good (p : Big u) : 1 ≤ C p ∧ C p ≤ u^398 ∧ 2*C p*p.val ≤ u^1200 :=
    cap_good h (prime_range h p).2.1 (prime_range h p).2.2
  have start_t (p : Big u) : init p () ≤ 1 := by unfold init initial; split <;> decide
  have lowK : baseCount a + d.count ≤ k := by
    apply le_trans _ hk
    exact low (d:=d) h (size h) (fun i => a.small (.inl i)) (fun i => (a.prod i).2)
      (fun p => (prime_range h p).2.2) (a.small (.inr (.inr ()))) rfl
      (fun _ => rfl) start_t (WideBase.count_le h.big a.E)
  have highK : k ≤ baseCount a + (d.adjust C).count := by
    have he := le.trans (cross_budget h hs su (d.adjust C) rfl (fun _ => rfl))
    unfold Construct.Data.count
    omega
  have hb := h.big
  obtain ⟨R,t,pos,up,tl,tu,exactK⟩ := d.wideTune (cap:=C) (by omega) rfl
    start_t (incs h p0 p1) (size h) (fun p => (good p).1) (fun p => (good p).2.1)
    lowK highK
  let m := a.form R t
  have tlim (p : Big u) : m.t p () ≤ u^796 :=
    (tu p).trans ((Nat.mul_le_mul_right _ (start_t p)).trans (by rw [one_mul]))
  have rlim (p : Big u) : m.R p ≤ u^398 := (up p).trans (good p).2.1
  have fit_m : m.Fits := fit h (fun p => rfl) tlim rfl (a.prime (.inr (.inr ()))).two_le
    (fun i => (a.prod i).1) (fun p => (prime_range h p).2.1) rlim
  have scaled (p : Big u) : 2 * m.R p * m.p p ≤ u^1200 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (up p))).trans (good p).2.2
  have rows_m : m.WideRows u := ⟨h.big,fun j => (a.width_prime R t h j).one_lt,
    a.cop R t h,fit_m,fun i => a.small (.inl i),fun i j => a.small (.inr (.inl (i,j))),
    a.small (.inr (.inr ())),fun i => (a.prod i).1,fun i => (a.prod i).2,
    fun p => (prime_range h p).2.2,rlim,rfl,tlim,(fun _ => le_rfl),size h,scaled⟩
  have con : m.MediumBounds (fun _ => 2*u^796) (u^2) (u^60) :=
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
    (fun p => (Nat.pow_le_pow_right h.pos (by decide : 801 ≤ 802)).trans
      (prime_range h p).2.1.le)
    (fun p => by
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_right _ (show m.R p ≤ 2*m.R p by omega)).trans (scaled p))
    (fun p => show u^801 ≤ 4*u^801 by omega) rfl fit_m
    (fun i => (a.prime (.inl i)).one_lt) (onto h) con ord pos test
  exact ⟨m,_,fun _ => rfl,rows_m,a.apart R t h,bd,exactK⟩


#print axioms sharper_instance_at
end E1189.Wide
