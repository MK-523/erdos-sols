import JointExtraSupply

/-! # From the list of individual extra triggers to the global gate budget
An inactive gate has destination none. Charges outside the active groups are
discarded. Every surviving label is charged at most once. -/
noncomputable section
namespace E1189.Joint.Extra
open Finset Sharp
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable {G H L Q A I : Type} [Fintype G] [Fintype H] [Fintype L] [Fintype Q]
    [DecidableEq Q] {W : Q → Type} [∀ q, Fintype (W q)] [DecidableEq I] [Fintype I]
    {N : ℕ → ℕ} {w : ℕ → ℚ} {M R D : ℕ} {σ b x : ℚ}
variable {g : G → Gate Q A I W N w M R D σ x} {a : L → Axis N}
    {send : L → Option G} {live : Finset L}

def here (send : L → Option G) (live : Finset L) (v : G) :=
  live.filter fun l => send l = some v

def charged (g : G → Gate Q A I W N w M R D σ x) (a : L → Axis N)
    (send : L → Option G) (live : Finset L) (v : G) :=
  (here send live v).filter fun l => (a l).1 ∈ (g v).active

def paid (g : G → Gate Q A I W N w M R D σ x) (a : L → Axis N)
    (send : L → Option G) (live : Finset L) :=
  live.filter fun l => ∃ v, l ∈ charged g a send live v

def Allocated (g : G → Gate Q A I W N w M R D σ x)
    (a : L → Axis N) (send : L → Option G) (live : Finset L) : Prop :=
  ∀ v, ∀ j ∈ (g v).active, ∀ p : Fin (N j),
    (g v).extra j p = (bin a (here send live v) j p).card

theorem spent (h : Allocated g a send live) (v : G) :
    (g v).spent = ∑ l ∈ charged g a send live v, w (a l).1 := by
  rw [charged,←sum_bins,Gate.spent]
  exact sum_congr rfl fun j hj => congrArg (w j * ·) (sum_congr rfl fun p _ =>
    congrArg Nat.cast (h v j hj p))

theorem collected (h : Allocated g a send live) :
    (∑ v, (g v).spent) = ∑ l ∈ paid g a send live, w (a l).1 := by
  simp_rw [spent h]
  exact inject_charge _ send live (charged g a send live)
    (fun _ _ hl => (mem_filter.mp (mem_filter.mp hl).1).2)
    (fun _ _ hl => (mem_filter.mp (mem_filter.mp hl).1).1)

/-- The initial supply equals the reassigned gate requirements. -/
def Funded (g : G → Gate Q A I W N w M R D σ x) (a : L → Axis N) : Prop :=
  (∑ l, w (a l).1) = ∑ v, (g v).need

theorem funded (top c : H → ℕ) (count : ∀ v, c v ≤ R)
    (e : G ≃ H) (lab : L ≃ Labels N top c R)
    (group : ∀ l, (a l).1 = (coord top c (lab l)).1)
    (pivot : ∀ v, (g v).top = top (e v))
    (size : ∀ v, C (g v).supports (g v).top = c (e v)) : Funded g a := by
  unfold Funded
  rw [stock_of_equiv top c count a lab group,←e.sum_comp (target N w top c R)]
  refine sum_congr rfl fun v _ => ?_
  rw [Gate.need,size v,pivot v,target]

theorem budget (wp : ∀ j, 0 < w j) (fund : Funded g a) (h : Allocated g a send live) :
    (∑ v, (g v).spent) ≤ ∑ v, (g v).need := by
  unfold Funded at fund
  rw [collected h,←fund]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (wp _).le)

theorem forced (cfg : Settings M R D σ b (1/x^5)) (np : ∀ j, 0 < N j)
    (wp : ∀ j, 0 < w j) (all : ∀ v, (g v).CoversAll)
    (fund : Funded g a) (h : Allocated g a send live) :
    (∀ l, l ∈ live) ∧ (∀ l, ∃ v, send l = some v ∧ (a l).1 = (g v).top) ∧
      (∀ v, (g v).spent = (g v).need) := by
  obtain ⟨eq,_,other⟩ := Gate.forced g cfg np wp all (budget wp fund h)
  have full : ∀ l, l ∈ paid g a send live := by
    apply every (p:=fun l => w (a l).1) (fun _ => wp _)
    rw [←collected h]
    exact (show (∑ l, w (a l).1) = ∑ v, (g v).need from fund).trans_le
      (sum_congr rfl (fun v _ => (eq v).symm)).le
  refine ⟨fun l => (mem_filter.mp (full l)).1,?_,eq⟩
  intro l
  obtain ⟨v,hv⟩ := (mem_filter.mp (full l)).2
  obtain ⟨here',active⟩ := mem_filter.mp hv
  refine ⟨v,(mem_filter.mp here').2,?_⟩
  by_contra ne
  have z := (other v _ active ne (a l).2).1
  rw [h v _ active] at z
  have mem : l ∈ bin a (here send live v) (a l).1 (a l).2 := mem_filter.mpr ⟨here',rfl⟩
  exact (card_pos.mpr ⟨l,mem⟩).ne' z

#print axioms collected
#print axioms funded
#print axioms budget
#print axioms forced
end E1189.Joint.Extra
