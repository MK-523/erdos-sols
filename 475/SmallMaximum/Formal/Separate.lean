import Band
import Balance
import Join

namespace S475
open List

def Solves (m s : Int) (U : Word) : Prop :=
  ∃ w : Word, w.Perm U ∧ w.sum = s ∧
    (w.scanl (· + ·) 0).Nodup ∧
    ∀ z ∈ w.scanl (· + ·) 0, -m ≤ z ∧ z ≤ m+s

theorem separate (ps : Pieces) (T : Word) (m s : Int)
    (hm : 0 ≤ m) (hs : 0 ≤ s)
    (total : (labels ps).sum + T.sum = s)
    (bounds : ∀ x ∈ labels ps ++ T, -m-s ≤ x ∧ x ≤ m)
    (mid : T ≠ []) (inactive : Inactive (labels ps ++ T) T)
    (free : ∀ L R, Oriented ps L R → Free L ∧ Free R)
    (room : (T.sum.natAbs : Int) ≤ 2*m+s)
    (small : ∀ p ∈ ps, ((p.1.sum - p.2.sum).natAbs : Int) +
      (T.sum.natAbs : Int) ≤ 2*m+s) :
    Solves m s (labels ps ++ T) := by
  obtain ⟨L,R,o,g,h,hL,hT⟩ := orient_with_middle ps T m s total room small
  obtain ⟨fl,fr⟩ := free L R o
  have all : ∀ x ∈ L ++ T ++ R, -m-s ≤ x ∧ x ≤ m :=
    fun x hx => bounds x (g.mem_iff.mp hx)
  obtain ⟨a,pa,la⟩ := band m s 0 L hs
    (fun x hx => all x (by simp [hx])) (by omega) (by omega)
  obtain ⟨b,pb,lb⟩ := band m s L.sum T hs
    (fun x hx => all x (by simp [hx])) hL hT
  obtain ⟨c,pc,lc⟩ := band m s (L.sum+T.sum) R hs
    (fun x hx => all x (by simp [hx])) hT (by omega)
  have perm := ((pa.append pb).append pc).trans g
  refine ⟨a ++ b ++ c,perm,?_,joinedSimple perm pa pb pc fl fr mid inactive,?_⟩
  · rw [permSum perm,sum_append,total]
  apply boundedJoin
  · apply boundedJoin la
    rw [permSum pa,Int.zero_add]
    exact lb
  · rw [sum_append,permSum pa,permSum pb,Int.zero_add]
    exact lc

/-- A nonempty zero-sum selection contains two labels in opposite
sides of a common piece. It need not contain the whole piece. -/
def Crosses (ps : Pieces) (T : Word) : Prop :=
  ∀ v, Pick v (labels ps ++ T) → v.sum = 0 → v ≠ [] →
    ∃ p ∈ ps, (∃ x ∈ p.1, x ∈ v) ∧ (∃ y ∈ p.2, y ∈ v)

theorem Oriented.cross {ps : Pieces} {L R A B : Word} (o : Oriented ps L R)
    (h : (A,B) ∈ ps) {x y : Int} (hx : x ∈ A) (hy : y ∈ B) :
    (x ∈ L ∧ y ∈ R) ∨ (y ∈ L ∧ x ∈ R) := by
  induction o with
  | nil => simp at h
  | keep D E _ ih =>
    rcases mem_cons.mp h with h | h
    · cases h; simp [hx,hy]
    rcases ih h with ⟨l,r⟩|⟨l,r⟩ <;> simp [l,r]
  | flip D E _ ih =>
    rcases mem_cons.mp h with h | h
    · cases h; simp [hx,hy]
    rcases ih h with ⟨l,r⟩|⟨l,r⟩ <;> simp [l,r]

theorem member {v U : Word} (h : Pick v U) {x : Int} (hx : x ∈ v) : x ∈ U := by
  obtain ⟨rest,p⟩ := h
  exact p.mem_iff.mp (mem_append.mpr (.inl hx))

theorem crossedFree (ps : Pieces) (T : Word) (nd : (labels ps).Nodup)
    (mix : Crosses ps T) (L R : Word) (o : Oriented ps L R) :
    Free L ∧ Free R := by
  have nodup : (L ++ R).Nodup := (o.perm.nodup_iff).mpr nd
  have dis := (nodup_append.mp nodup).2.2
  have both : ∀ v, Pick v (L ++ R) → v.sum = 0 → v ≠ [] →
      (∃ x ∈ L, x ∈ v) ∧ (∃ y ∈ R, y ∈ v) := by
    intro v hv z nv
    obtain ⟨rest,pr⟩ := hv
    have sub : Pick v (labels ps ++ T) := by
      refine ⟨rest ++ T,?_⟩
      rw [← append_assoc]
      exact (pr.trans o.perm).append_right T
    obtain ⟨⟨A,B⟩,hp,⟨x,hx,xv⟩,⟨y,hy,yv⟩⟩ := mix v sub z nv
    rcases o.cross hp hx hy with ⟨l,r⟩|⟨l,r⟩
    · exact ⟨⟨x,l,xv⟩,⟨y,r,yv⟩⟩
    · exact ⟨⟨y,l,yv⟩,⟨x,r,xv⟩⟩
  constructor
  · intro v hv hz
    apply Classical.byContradiction
    intro hn
    obtain ⟨d,p⟩ := hv
    have sub : Pick v (L ++ R) :=
      ⟨d ++ R,by rw [← append_assoc]; exact p.append_right R⟩
    obtain ⟨y,r,m⟩ := (both v sub hz hn).2
    exact dis y (member ⟨d,p⟩ m) y r rfl
  · intro v hv hz
    apply Classical.byContradiction
    intro hn
    obtain ⟨d,p⟩ := hv
    have sub : Pick v (L ++ R) :=
      ⟨d ++ L,by rw [← append_assoc]; exact (p.append_right L).trans perm_append_comm⟩
    obtain ⟨x,l,m⟩ := (both v sub hz hn).1
    exact dis x l x (member ⟨d,p⟩ m) rfl

theorem separator (ps : Pieces) (T : Word) (m s : Int)
    (hm : 0 ≤ m) (hs : 0 ≤ s)
    (total : (labels ps).sum + T.sum = s)
    (bounds : ∀ x ∈ labels ps ++ T, -m-s ≤ x ∧ x ≤ m)
    (mid : T ≠ []) (inactive : Inactive (labels ps ++ T) T)
    (nd : (labels ps).Nodup) (mix : Crosses ps T)
    (room : (T.sum.natAbs : Int) ≤ 2*m+s)
    (small : ∀ p ∈ ps, ((p.1.sum - p.2.sum).natAbs : Int) +
      (T.sum.natAbs : Int) ≤ 2*m+s) :
    Solves m s (labels ps ++ T) :=
  separate ps T m s hm hs total bounds mid inactive (crossedFree ps T nd mix) room small

#print axioms band
#print axioms joinedSimple
#print axioms separator

end S475
