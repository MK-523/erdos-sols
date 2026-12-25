import FiberBase
/-! # Exact labels in a row before evaluating its product -/
noncomputable section
namespace E1189.Construct.Data
open Finset
open scoped Classical
open Chain
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq Q] [LinearOrder P] (d : Data I P Q)

set_option linter.unusedSimpArgs false
def blockLabels (b : d.Block) := univ.filter fun l => d.blockOf l = b

private theorem gate_size :
    (d.blockLabels (d.gateBlock)).card = d.blockSize (d.gateBlock) := by
  let U : Finset (d.GRow) := univ
  have e : U.card = (d.blockLabels (d.gateBlock)).card := by
    refine card_bij (fun w _ => d.gates w) ?_ ?_ ?_
    · intro w hw
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rfl
    · intro w _ y _ eq
      simpa [gates] using eq
    · intro l hl
      have eq := (mem_filter.mp hl).2
      rcases l with z|⟨x,u⟩|⟨y,u⟩|⟨a,u⟩|⟨a,u⟩|⟨a,y,u⟩|⟨t,u⟩ <;>
        simp [blockOf,gateBlock,selBlock,medBlock,bigBlock,trigBlock,mixBlock,crossBlock] at eq
      exact ⟨z,mem_univ _,rfl⟩
  rw [← e]
  exact card_univ.trans d.gates_card

private theorem sel_block_size (i : I) :
    (d.blockLabels (d.selBlock i)).card = d.blockSize (d.selBlock i) := by
  let U : Finset (Fin (d.H i - d.J i)) := univ
  have e : U.card = (d.blockLabels (d.selBlock i)).card := by
    refine card_bij (fun w _ => d.selectors ⟨i,w⟩) ?_ ?_ ?_
    · intro w hw
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rfl
    · intro w _ y _ eq
      simpa [selectors] using eq
    · intro l hl
      have eq := (mem_filter.mp hl).2
      rcases l with z|⟨x,u⟩|⟨y,u⟩|⟨a,u⟩|⟨a,u⟩|⟨a,y,u⟩|⟨t,u⟩ <;>
        simp [blockOf,gateBlock,selBlock,medBlock,bigBlock,trigBlock,mixBlock,crossBlock] at eq
      subst x
      exact ⟨u,mem_univ _,rfl⟩
  rw [← e]
  simp [U,selBlock,blockSize]

private theorem med_block_size (q : Q) :
    (d.blockLabels (d.medBlock q)).card = d.blockSize (d.medBlock q) := by
  let U : Finset (Fin (d.q q - d.r q)) := univ
  have e : U.card = (d.blockLabels (d.medBlock q)).card := by
    refine card_bij (fun w _ => d.medium ⟨q,w⟩) ?_ ?_ ?_
    · intro w hw
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rfl
    · intro w _ y _ eq
      simpa [medium] using eq
    · intro l hl
      have eq := (mem_filter.mp hl).2
      rcases l with z|⟨x,u⟩|⟨y,u⟩|⟨a,u⟩|⟨a,u⟩|⟨a,y,u⟩|⟨t,u⟩ <;>
        simp [blockOf,gateBlock,selBlock,medBlock,bigBlock,trigBlock,mixBlock,crossBlock] at eq
      subst y
      exact ⟨u,mem_univ _,rfl⟩
  rw [← e]
  simp [U,medBlock,blockSize]

private theorem big_block_size (p : P) :
    (d.blockLabels (d.bigBlock p)).card = d.blockSize (d.bigBlock p) := by
  let U : Finset (Fin (d.singles p)) := univ
  have e : U.card = (d.blockLabels (d.bigBlock p)).card := by
    refine card_bij (fun w _ => d.single ⟨p,w⟩) ?_ ?_ ?_
    · intro w hw
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rfl
    · intro w _ y _ eq
      simpa [single] using eq
    · intro l hl
      have eq := (mem_filter.mp hl).2
      rcases l with z|⟨x,u⟩|⟨y,u⟩|⟨a,u⟩|⟨a,u⟩|⟨a,y,u⟩|⟨t,u⟩ <;>
        simp [blockOf,gateBlock,selBlock,medBlock,bigBlock,trigBlock,mixBlock,crossBlock] at eq
      subst a
      exact ⟨u,mem_univ _,rfl⟩
  rw [← e]
  simp [U,bigBlock,blockSize]

private theorem trig_size (p : P) (j : Option (Fin 20)) :
    (d.blockLabels (d.trigBlock p j)).card = d.blockSize (d.trigBlock p j) := by
  let U : Finset (Fin (d.h p)) := univ.filter fun w => d.axis p w = j
  have e : U.card = (d.blockLabels (d.trigBlock p j)).card := by
    refine card_bij (fun w _ => d.trigger ⟨p,w⟩) ?_ ?_ ?_
    · intro w hw
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      exact congrArg (d.trigBlock p) (mem_filter.mp hw).2
    · intro w _ y _ eq
      simpa [trigger] using eq
    · intro l hl
      have eq := (mem_filter.mp hl).2
      rcases l with z|⟨x,u⟩|⟨y,u⟩|⟨a,u⟩|⟨a,u⟩|⟨a,y,u⟩|⟨t,u⟩ <;>
        simp [blockOf,gateBlock,selBlock,medBlock,bigBlock,trigBlock,mixBlock,crossBlock] at eq
      obtain ⟨rfl,eq⟩ := eq
      exact ⟨u,mem_filter.mpr ⟨mem_univ _,eq⟩,rfl⟩
  rw [← e]
  rfl

private theorem mix_size (p : P) (q : Q) :
    (d.blockLabels (d.mixBlock p q)).card = d.blockSize (d.mixBlock p q) := by
  let U : Finset (Fin (d.t p q) × Fin (d.r q)) := univ
  have e : U.card = (d.blockLabels (d.mixBlock p q)).card := by
    refine card_bij (fun w _ => d.mixed ⟨p,q,w⟩) ?_ ?_ ?_
    · intro w hw
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rfl
    · intro w _ y _ eq
      simpa [mixed] using eq
    · intro l hl
      have eq := (mem_filter.mp hl).2
      rcases l with z|⟨x,u⟩|⟨y,u⟩|⟨a,u⟩|⟨a,u⟩|⟨a,y,u⟩|⟨t,u⟩ <;>
        simp [blockOf,gateBlock,selBlock,medBlock,bigBlock,trigBlock,mixBlock,crossBlock] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨u,mem_univ _,rfl⟩
  rw [← e]
  simp [U,mixBlock,blockSize]

private theorem cross_size (v : d.Pair) :
    (d.blockLabels (d.crossBlock v)).card = d.blockSize (d.crossBlock v) := by
  let U : Finset (Fin (d.R v.val.1) × Fin (d.R v.val.2)) := univ
  have e : U.card = (d.blockLabels (d.crossBlock v)).card := by
    refine card_bij (fun w _ => d.cross ⟨v,w⟩) ?_ ?_ ?_
    · intro w hw
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rfl
    · intro w _ y _ eq
      simpa [cross] using eq
    · intro l hl
      have eq := (mem_filter.mp hl).2
      rcases l with z|⟨x,u⟩|⟨y,u⟩|⟨a,u⟩|⟨a,u⟩|⟨a,y,u⟩|⟨t,u⟩ <;>
        simp [blockOf,gateBlock,selBlock,medBlock,bigBlock,trigBlock,mixBlock,crossBlock] at eq
      subst t
      exact ⟨u,mem_univ _,rfl⟩
  rw [← e]
  simp [U,crossBlock,blockSize]

theorem block_size (b : d.Block) : (d.blockLabels b).card = d.blockSize b := by
  rcases b with ⟨⟩|i|q|p|⟨p,j⟩|⟨p,q⟩|v
  · exact d.gate_size
  · exact d.sel_block_size i
  · exact d.med_block_size q
  · exact d.big_block_size p
  · exact d.trig_size p j
  · exact d.mix_size p q
  · exact d.cross_size v

#print axioms block_size
end E1189.Construct.Data
