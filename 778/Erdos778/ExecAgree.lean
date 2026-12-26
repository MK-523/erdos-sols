import Batteries.Tactic.OpenPrivate
import Erdos778.FastExec
import Erdos778.Ten

/-! Agreement of the standalone verifier with the proved verifier. The two
tables come from the proved specification. The proof works for every byte
array and both input masks, without inspecting a concrete certificate. -/
namespace Erdos778

open private Exec.scatter Exec.edgeImage Exec.peel Exec.sweep Exec.freeMask Exec.addTarget
  from Erdos778.FastExec
open private Bits.scatter Bits.edgeImage from Erdos778.FastPerm
open private Bits.peel Bits.peel_lt Bits.sweep Bits.freeMask Bits.addTarget
  from Erdos778.FastWeights

private theorem free_eq : Exec.free = Bits.free := rfl
private theorem claim_eq : Exec.claim = Bits.claim := rfl

private theorem hasFour_eq : Exec.hasFour Bits.fours = Bits.hasFour := by
  funext b j
  unfold Exec.hasFour Bits.hasFour
  cases Bits.fours[j]? <;> rfl

private theorem scatter_eq : Exec.scatter = Bits.scatter := by
  funext f m n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext acc
    simp only [Exec.scatter, Bits.scatter, ih]

private theorem vertexImage_eq : Exec.vertexImage = Bits.vertexImage := rfl
private theorem edgeImage_eq : Exec.edgeImage = Bits.edgeImage := rfl

private theorem validPerm_eq : Exec.validPerm = Bits.validPerm := by
  funext p
  unfold Exec.validPerm Bits.validPerm
  rw [scatter_eq, vertexImage_eq]

private theorem relabel_eq : Exec.relabel = Bits.relabel := by
  funext p r
  unfold Exec.relabel Bits.relabel
  rw [scatter_eq, edgeImage_eq]

private theorem peel_eq : Exec.peel = Bits.peel := rfl
private theorem freeMask_eq : Exec.freeMask = Bits.freeMask := rfl

private theorem sweep_eq (m k : ℕ) (g : Array ℕ) :
    Exec.sweep m k g = Bits.sweep m k g := by
  induction m using Nat.strongRecOn generalizing k with
  | ind m ih =>
    rw [Exec.sweep, Bits.sweep]
    split
    · rfl
    · rename_i hm
      simp only [peel_eq, ih _ (Bits.peel_lt hm)]

private theorem addTarget_eq : Exec.addTarget = Bits.addTarget := by
  funext b f p t
  unfold Exec.addTarget Bits.addTarget
  simp only [sweep_eq]

private theorem stats_eq : Exec.stats Bits.fiveMasks = Bits.stats := by
  funext r b
  unfold Exec.stats Bits.stats
  rw [addTarget_eq, freeMask_eq]

private theorem maxGain_eq : Exec.maxGain = Bits.maxGain := rfl
private theorem positions_eq : Exec.positions = Bits.positions := rfl
private theorem alive_eq : Exec.alive = Bits.alive := rfl
private theorem best_eq : Exec.best = Bits.best := rfl
private theorem digit_eq : Exec.digit = Bits.digit := rfl

private theorem read_eq : Exec.read = Bits.read := by
  funext a i k
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [Exec.read, Bits.read, digit_eq, ih]

private theorem count_eq : Exec.count = Bits.count := rfl
private theorem start_eq : Exec.start = Bits.start := rfl
private theorem reds_eq : Exec.reds = Bits.reds := rfl
private theorem blues_eq : Exec.blues = Bits.blues := rfl
private theorem jump_eq : Exec.jump = Bits.jump := rfl
private theorem atRow_eq : Exec.atRow = Bits.atRow := rfl

private theorem guard5_eq : Exec.guard5 Bits.fiveMasks = Bits.guard5 := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    funext r b
    simp only [Exec.guard5, Bits.guard5, stats_eq, maxGain_eq, alive_eq,
      positions_eq, free_eq, claim_eq, best_eq, ih]

private theorem finish_eq : Exec.finish Bits.fours Bits.fiveMasks = Bits.finish := by
  funext r b j
  unfold Exec.finish Bits.finish
  rw [hasFour_eq, guard5_eq]

private theorem follow_eq : Exec.follow Bits.fours Bits.fiveMasks = Bits.follow := by
  funext a j p r b
  unfold Exec.follow Bits.follow
  simp only [validPerm_eq, relabel_eq, atRow_eq, finish_eq]

private theorem answer_eq : Exec.answer Bits.fours Bits.fiveMasks = Bits.answer := by
  funext a pos aux r b
  unfold Exec.answer Bits.answer
  simp only [digit_eq, free_eq, read_eq, claim_eq, finish_eq, follow_eq]

private theorem verifyRow_eq : Exec.verifyRow Bits.fours Bits.fiveMasks = Bits.verifyRow := by
  funext a k
  unfold Exec.verifyRow Bits.verifyRow
  simp only [reds_eq, blues_eq, start_eq, jump_eq, alive_eq, positions_eq, free_eq,
    answer_eq, claim_eq]
  first | rfl | congr 2 <;> first | rfl | apply Subsingleton.elim

theorem fast_iff (a : ByteArray) (r b : ℕ) :
    Exec.verifyOpening Bits.fours Bits.fiveMasks a r b = Bits.verifyOpening a r b := by
  unfold Exec.verifyOpening Bits.verifyOpening
  simp only [digit_eq, free_eq, validPerm_eq, read_eq, atRow_eq, relabel_eq, claim_eq,
    count_eq, verifyRow_eq]

end Erdos778
