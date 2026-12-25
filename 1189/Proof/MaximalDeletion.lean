import ArithmeticFormula

/-! # Testing only divisibility-maximal deletions

An assignment covering after the deletion of d also works after the
deletion of a multiple e of d, with the former residue of e assigned to d.
The arithmetic test uses the original set's period throughout.
-/
namespace E1189.ArithmeticIE
open Finset
set_option maxHeartbeats 1300000
variable {A : Finset ℕ} {d e : ℕ}

def maximalMembers (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun d => ∀ e ∈ A, d ∣ e → e = d)

def accepted (A : Finset ℕ) : Prop :=
  0 < T (period (elems A)) A ∧
  ∀ e ∈ maximalMembers A, T (period (elems A)) (A.erase e) = 0

instance decAccepted (A : Finset ℕ) : Decidable (accepted A) := by
  unfold accepted
  infer_instance

theorem transfer_erase (hd : d ∈ A) (dv : d ∣ e) (h : Covers (A.erase d)) :
    Covers (A.erase e) := by
  by_cases eq : d = e
  · exact eq ▸ h
  obtain ⟨a,ha⟩ := h
  refine ⟨fun n => if n = d then a e else a n,fun x => ?_⟩
  obtain ⟨n,hn,hit⟩ := ha x
  obtain ⟨ne,mem⟩ := mem_erase.mp hn
  by_cases he : n = e
  · subst n
    refine ⟨d,mem_erase.mpr ⟨eq,hd⟩,?_⟩
    simp only [if_true]
    exact Int.ModEq.of_dvd (by exact_mod_cast dv) hit
  · exact ⟨n,mem_erase.mpr ⟨he,mem⟩,by simpa only [if_neg ne] using hit⟩

theorem maximal_multiple (v : Valid A) (hd : d ∈ A) :
    ∃ e ∈ maximalMembers A, d ∣ e := by
  let B := A.filter (d ∣ ·)
  have b : B.Nonempty := ⟨d,mem_filter.mpr ⟨hd,dvd_refl d⟩⟩
  obtain ⟨e,he,upper⟩ := exists_max_image B id b
  obtain ⟨mem,dv⟩ := mem_filter.mp he
  refine ⟨e,mem_filter.mpr ⟨mem,?_⟩,dv⟩
  intro f hf ef
  exact le_antisymm (upper f (mem_filter.mpr ⟨hf,dvd_trans dv ef⟩))
    (Nat.le_of_dvd (lt_trans Nat.zero_lt_one (v f hf)) ef)

theorem maximal_deletion (v : Valid A) :
    (∀ d ∈ A, ¬ Covers (A.erase d)) ↔
    (∀ e ∈ maximalMembers A, ¬ Covers (A.erase e)) := by
  constructor
  · exact fun h e he => h e (mem_filter.mp he).1
  · intro h d hd cover
    obtain ⟨e,he,dv⟩ := maximal_multiple v hd
    exact h e he (transfer_erase hd dv cover)

theorem accepted_iff (v : Valid A) : accepted A ↔ Irred A := by
  have pos : 0 < period (elems A) := period_pos (elems A) (fun d hd => v d (mem_elems.mp hd))
  have dv : ∀ d ∈ A, d ∣ period (elems A) := fun _ hd => dvd_period (mem_elems.mpr hd)
  have val (e : ℕ) : Valid (A.erase e) := fun d hd => v d (mem_of_mem_erase hd)
  have sub (e : ℕ) : ∀ d ∈ A.erase e, d ∣ period (elems A) :=
    fun d hd => dv d (mem_of_mem_erase hd)
  rw [accepted,T_pos pos v dv,Irred,deletion,maximal_deletion v]
  simp_rw [fun e => T_zero pos (val e) (sub e)]
  exact ⟨fun h => ⟨v,h⟩,fun h => h.2⟩

#print axioms transfer_erase
#print axioms accepted_iff
end E1189.ArithmeticIE
