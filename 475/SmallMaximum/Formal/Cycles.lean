import Separate

namespace S475
open List

/-- A nonempty zero-sum selection with no proper nonempty zero-sum part. -/
def Minimal (v : Word) : Prop :=
  v ≠ [] ∧ v.sum = 0 ∧ ∀ a b : Word, (a ++ b).Perm v → a.sum = 0 → a = [] ∨ b = []

def CycleData (ps : Pieces) : Prop :=
  ∀ p ∈ ps, ∃ x : Int, 0 < x ∧ p.1 = [x] ∧ p.2.sum = -x

def Covers (ps : Pieces) (T : Word) : Prop :=
  ∀ v, Pick v (labels ps ++ T) → Minimal v →
    ∃ p ∈ ps, v.Perm (p.1 ++ p.2)

theorem piecesZero {ps : Pieces} (h : CycleData ps) : (labels ps).sum = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h' := ih (fun d hd => h d (mem_cons_of_mem p hd))
    obtain ⟨x,_,l,r⟩ := h p (by simp)
    change ((p.1 ++ p.2) ++ labels ps).sum = 0
    simp [l,r,h']; omega

theorem partMem {ps : Pieces} {p : Word × Word} (hp : p ∈ ps) {x : Int}
    (hx : x ∈ p.1 ++ p.2) : x ∈ labels ps := by
  unfold labels
  exact mem_flatten.mpr ⟨_,mem_map.mpr ⟨p,hp,rfl⟩,hx⟩

private theorem splitPick {a b v U : Word} (hv : Pick v U) (e : (a ++ b).Perm v) :
    Pick a U ∧ Pick b U := by
  obtain ⟨t,p⟩ := hv
  constructor
  · exact ⟨b ++ t,by rw [← append_assoc]; exact (e.append_right t).trans p⟩
  · exact ⟨a ++ t,by rw [← append_assoc]; exact
      ((perm_append_comm.trans e).append_right t).trans p⟩

/-- Split a zero selection until the pieces are minimal. Only membership
information and one crossing witness are needed in the conclusion. -/
theorem decompose {ps : Pieces} {T : Word} (data : CycleData ps) (cover : Covers ps T)
    (v : Word) (hv : Pick v (labels ps ++ T)) (sum : v.sum = 0) :
    (∀ x ∈ v, x ∈ labels ps) ∧
    (v ≠ [] → ∃ p ∈ ps, (∃ x ∈ p.1, x ∈ v) ∧ (∃ y ∈ p.2, y ∈ v)) := by
  by_cases empty : v = []
  · simp [empty]
  by_cases split : ∃ a b : Word, (a ++ b).Perm v ∧ a.sum = 0 ∧ a ≠ [] ∧ b ≠ []
  · obtain ⟨a,b,e,za,na,nb⟩ := split
    have len := e.length_eq
    rw [length_append] at len
    have la := length_pos_iff.mpr na
    have lb := length_pos_iff.mpr nb
    have zb : b.sum = 0 := by
      have t := permSum e
      rw [sum_append] at t
      omega
    obtain ⟨pa,pb⟩ := splitPick hv e
    obtain ⟨left,cross⟩ := decompose data cover a pa za
    have right := (decompose data cover b pb zb).1
    constructor
    · intro x hx
      exact (mem_append.mp (e.mem_iff.mpr hx)).elim (left x) (right x)
    · intro _
      obtain ⟨p,hp,⟨x,hx,xa⟩,⟨y,hy,ya⟩⟩ := cross na
      exact ⟨p,hp,⟨x,hx,e.mem_iff.mp (mem_append.mpr (.inl xa))⟩,
        ⟨y,hy,e.mem_iff.mp (mem_append.mpr (.inl ya))⟩⟩
  · have minimal : Minimal v := by
      refine ⟨empty,sum,?_⟩
      intro a b e za
      by_cases n : a = []
      · exact .inl n
      exact .inr (Classical.byContradiction (fun nb => split ⟨a,b,e,za,n,nb⟩))
    obtain ⟨p,hp,ep⟩ := cover v hv minimal
    obtain ⟨x,pos,one,rest⟩ := data p hp
    have ne : p.2 ≠ [] := by
      intro h
      rw [h,sum_nil] at rest
      omega
    have hx : x ∈ p.1 := by simp [one]
    have hy := getLast_mem ne
    exact ⟨fun _ h => partMem hp (ep.mem_iff.mp h),fun _ =>
      ⟨p,hp,⟨x,hx,ep.mem_iff.mpr (mem_append.mpr (.inl hx))⟩,
        ⟨_,hy,ep.mem_iff.mpr (mem_append.mpr (.inr hy))⟩⟩⟩
termination_by v.length
decreasing_by
  all_goals
    have full := e.length_eq
    rw [length_append] at full
    omega

/-- The input is given by a list of disjoint cycles and the remaining labels.
Each listed cycle is split at one positive label. Every minimal nonempty
zero-sum selection must be represented, up to permutation. -/
theorem disjointCycles (U : Word) (ps : Pieces) (T : Word) (m s : Int)
    (hm : 0 < m) (hs : 0 < s) (sum : U.sum = s) (nd : U.Nodup)
    (bounds : ∀ x ∈ U, -m-s ≤ x ∧ x ≤ m)
    (packing : (labels ps ++ T).Perm U)
    (data : CycleData ps) (cover : Covers ps T) : Solves m s U := by
  have hsum := permSum packing
  rw [sum_append, piecesZero data] at hsum
  have ht : T.sum = s := by omega
  have hne : T ≠ [] := by
    intro h
    rw [h,sum_nil] at ht
    omega
  have dn := nodup_append.mp (packing.nodup_iff.mpr nd)
  have off : Inactive (labels ps ++ T) T := by
    intro v hv z x hx xt
    exact dn.2.2 x ((decompose data cover v hv z).1 x hx) x xt rfl
  have mix : Crosses ps T := fun v hv z => (decompose data cover v hv z).2
  have step : ∀ x ∈ labels ps ++ T, -m-s ≤ x ∧ x ≤ m :=
    fun x hx => bounds x (packing.mem_iff.mp hx)
  have small : ∀ p ∈ ps, ((p.1.sum-p.2.sum).natAbs : Int) +
      (T.sum.natAbs : Int) ≤ 2*m+s := by
    intro p hp
    obtain ⟨x,pos,one,rest⟩ := data p hp
    have bx := step x (mem_append.mpr (.inl (partMem hp (by simp [one]))))
    rw [one, rest, sum_cons, sum_nil]
    omega
  obtain ⟨w,pr,a,b,c⟩ := separator ps T m s (by omega) (by omega)
    (by rw [piecesZero data]; omega) step hne off dn.1 mix (by omega) small
  exact ⟨w,pr.trans packing,a,b,c⟩

#print axioms disjointCycles

end S475
