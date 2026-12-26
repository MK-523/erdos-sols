import Forced
import Application

open Finset Count357
noncomputable section
namespace Echo357
set_option maxHeartbeats 4200000
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

omit [NeZero N] in
lemma even_groups (P : Finset G) (q d : ℕ) (qp : 0 < q) (count : P.card = q*d) :
    ∃ b : G → Fin q, ∀ i, (windows P b i).card ≤ d := by
  let f : ↥P ≃ (Fin q × Fin d) := Fintype.equivOfCardEq (by simp [count])
  let b (x : G) := if h : x ∈ P then (f ⟨x,h⟩).1 else ⟨0,qp⟩
  refine ⟨b,fun i => ?_⟩
  let W := windows P b i
  let g (x : ↥W) : ↥P := ⟨x.val,(mem_filter.mp x.property).1⟩
  let r (x : ↥W) : Fin d := (f (g x)).2
  have h (x : ↥W) : (f (g x)).1 = i := by
    have hb : b x.val = i := (mem_filter.mp x.property).2
    rw [show b x.val = _ from dif_pos (g x).property] at hb
    exact hb
  have inj : Function.Injective r := by
    intro x y he
    have eq := f.injective (show f (g x) = f (g y) from Prod.ext ((h x).trans (h y).symm) he)
    exact Subtype.ext (congrArg (fun u : ↥P => u.val) eq)
  simpa [W] using Fintype.card_le_of_injective r inj

/-- Direct consequence for prefix sums. P and C are consecutive disjoint
windows each containing q*d marks. The exceptional set contains zero. -/
theorem list_shifts {n m q d M J : ℕ} {e : ℝ} {S : ℕ → ℤ}
    (good : Good n m S) (hn : 0 < n) (qp : 0 < q) (dp : 0 < d)
    (many : q*d+q*d ≤ m) (scale : N = 4*n^2+1)
    (ep : 0 < e) (es : e ≤ 1) (ord : 640 ≤ (M:ℝ)*e)
    (rank : 1966080 ≤ (J:ℝ)*e^4) (size : 1024^J ≤ n)
    (large : (M:ℝ)*(6400/e^2)^(2*M) ≤ n)
    (low : e*n/16 < ((q*d:ℕ):ℝ))
    (small : 32*(N:ℝ)*q*d^2 ≤ ((q*d:ℕ):ℝ)^4)
    (error : 4*((q:ℝ)+1)*(e*N*n^2) ≤ ((q*d:ℕ):ℝ)^4) :
    let F := fun j => (S j).toNat
    let P := marks N F (range (q*d))
    let C := marks N F (Ico (q*d) (q*d+q*d))
    (high C (e*n/16)).card ≤ J ∧
    ∃ (b : G → Fin q) (E : Finset G),
      e^2*E.card ≤ ((q:ℝ)+1)*costExp n M ∧ 0 ∈ E ∧ offHits C P b 0 = 0 ∧
      ∀ t ∉ E, (∀ r ∈ high C (e*n/16), 0 ≤ (ZMod.stdAddChar (r*t)).re) →
        ((q*d:ℕ):ℝ)^4/2 ≤ (N:ℝ)*offHits C P b t := by
  intro F P C
  have lm := mn_bound good
  have g := to_marks good
  have lg : 4*n^2 < N := by omega
  have nn : 1 ≤ n^2 := Nat.one_le_pow 2 n hn
  have cp : C.card = q*d := by
    unfold C F
    rw [marks_card g lg (by intro i h; have := mem_Ico.mp h; omega),Nat.card_Ico]
    omega
  have pp : P.card = q*d := by
    unfold P F
    rw [marks_card g lg (by intro i h; have := mem_range.mp h; omega),card_range]
  let X := marks N F (range (m+1))
  have thin : Thin X := marks_thin g lg (fun i h => Nat.le_of_lt_succ (mem_range.mp h))
  have cx : C ⊆ X := image_mono (mark N F) (by intro i h; have := mem_Ico.mp h; exact mem_range.mpr (by omega))
  have px : P ⊆ X := image_mono (mark N F) (by intro i h; have := mem_range.mp h; exact mem_range.mpr (by omega))
  have sep : Disjoint C P := by
    apply disjoint_left.mpr
    intro x h1 h2
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h1
    obtain ⟨j,hj,h⟩ := mem_image.mp h2
    have a := mem_Ico.mp hi
    have z := mem_range.mp hj
    have eq := mark_inj g lg (i:=j) (j:=i) (by omega) (by omega) h
    omega
  obtain ⟨b,hb⟩ := even_groups P q d qp pp
  let B := (univ : Finset (Fin q))
  have cb : B.card = q := by simp [B]
  have total : (∑ i ∈ B, ((windows P b i).card:ℝ)^2) ≤ (q:ℝ)*d^2 := by
    have h : (∑ i ∈ B, ((windows P b i).card:ℝ)^2) ≤ ∑ _ ∈ B, (d:ℝ)^2 := by
      refine sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) ?_ 2
      exact_mod_cast hb i
    rwa [sum_const,nsmul_eq_mul,cb] at h
  have val : ((q*d:ℕ):ℝ)^4/2 + ((B.card:ℝ)+1)*(e*N*n^2) +
      8*N*(∑ i ∈ B, ((windows P b i).card:ℝ)^2) ≤ (C.card:ℝ)^2*(P.card:ℝ)^2 := by
    rw [cb,cp,pp]
    linarith only [small,error,mul_le_mul_of_nonneg_left total (Nat.cast_nonneg N)]
  obtain ⟨a,E,c,z,v,f⟩ := forced_exception thin cx px sep hn ep es (by omega) (by omega)
    (by omega) (by omega) ord rank size large B b (fun _ _ => mem_univ _)
    (by rw [cp]; exact low) (by positivity : 0 < ((q*d:ℕ):ℝ)^4/2) val
  rw [cb] at c
  exact ⟨a,b,E,c,z,v,f⟩

#print axioms list_shifts
end Echo357
