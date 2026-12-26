import Erdos778.Replay

/-! # A triangle on five vertices with one edge missing

Blue claims two consecutive edges of a path through the three universal
vertices. Red must take the closing edge. Only one of the other two
vertices can have lost a spoke, so Blue can use the other to create two
simultaneous threats. The free board may contain arbitrary additional edges.
-/
namespace Erdos778.Rooted
set_option maxHeartbeats 800000
open Finset

section Play
variable {E : Type} [DecidableEq E] {P : Finset E → Prop} {S : Finset E}

private abbrev Win (S : Finset E) (P : Finset E → Prop) :=
  Force S.card true S (fun B _ => P B)

private theorem secured {k : ℕ} {t : Bool} (sz : S.card = k) (h : ∀ B, P B) :
    Force k t S (fun B _ => P B) := by
  induction k generalizing S t P with
  | zero => exact h ∅
  | succ k ih =>
    have size (x : E) (hx : x ∈ S) : (S.erase x).card = k := by
      rw [card_erase_of_mem hx,sz,Nat.add_sub_cancel]
    cases t with
    | false =>
      rw [Force]
      intro x hx
      exact ih (t := true) (size x hx) h
    | true =>
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
      rw [Force]
      exact ⟨x,hx,ih (t := false) (P := fun B => P (insert x B))
        (size x hx) (fun B => h (insert x B))⟩

private theorem finish {x : E} (hx : x ∈ S) (h : ∀ B, P (insert x B)) :
    Win S P := by
  have hs : S.card = (S.erase x).card + 1 := by
    rw [card_erase_of_mem hx]
    have := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
    omega
  unfold Win
  rw [hs,Force]
  exact ⟨x,hx,secured (t := false) (P := fun B => P (insert x B)) rfl h⟩

/-- The spare cell guarantees a reply. We even allow the opponent to pass. -/
private theorem play {x : E} (hx : x ∈ S) (spare : (S.erase x).Nonempty)
    (h : ∀ r, Win ((S.erase x).erase r) (fun B => P (insert x B))) :
    Win S P := by
  have hs : S.card = (S.erase x).card - 1 + 1 + 1 := by
    have := card_pos.mpr spare
    rw [card_erase_of_mem hx] at this ⊢
    omega
  unfold Win
  rw [hs,Force]
  refine ⟨x,hx,?_⟩
  rw [Force]
  intro r hr
  have hw := h r
  unfold Win at hw
  rw [card_erase_of_mem hr] at hw
  exact hw

private theorem fork {x y z : E}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hyx : y ≠ x) (hzx : z ≠ x) (hzy : z ≠ y)
    (left : ∀ B, P (insert x (insert y B)))
    (right : ∀ B, P (insert x (insert z B))) : Win S P := by
  refine play hx ⟨y,mem_erase.mpr ⟨hyx,hy⟩⟩ ?_
  intro r
  by_cases hr : y = r
  · subst r
    exact finish (mem_erase.mpr ⟨hzy,mem_erase.mpr ⟨hzx,hz⟩⟩) right
  · exact finish (mem_erase.mpr ⟨hr,mem_erase.mpr ⟨hyx,hy⟩⟩) left

end Play

variable {n : ℕ} {V : Finset (Fin n)} {B S : Finset (Edge n)}
  {x y z d e w : Fin n}

private def HasTriangle (V : Finset (Fin n)) (B : Finset (Edge n)) :=
  ∃ U : Finset (Fin n), U ⊆ V ∧ U.card = 3 ∧ cliqueEdges U ⊆ B

private theorem close (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : s(x,y) ∈ B) (b : s(y,z) ∈ B) (c : s(x,z) ∈ B) :
    HasTriangle V B := by
  refine ⟨{x,y,z},?_,?_,?_⟩
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    grind
  · simp [xy,xz,yz]
  · have a' : s(y,x) ∈ B := by rw [Sym2.eq_swap]; exact a
    have b' : s(z,y) ∈ B := by rw [Sym2.eq_swap]; exact b
    have c' : s(z,x) ∈ B := by rw [Sym2.eq_swap]; exact c
    intro t ht
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp ht
    obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp hij
    change s(i,j) ∈ B
    change i ∈ ({x,y,z} : Finset (Fin n)) at hi
    change j ∈ ({x,y,z} : Finset (Fin n)) at hj
    simp only [mem_insert,mem_singleton] at hi hj
    grind

private def Spokes (S : Finset (Edge n)) (x y z w : Fin n) :=
  s(x,w) ∈ S ∧ s(y,w) ∈ S ∧ s(z,w) ∈ S

private theorem doubleThreat (hn : [x,y,z,w].Nodup)
    (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) (hw : w ∈ V)
    (h : Spokes S x y z w) :
    Win S (fun B => HasTriangle V (insert s(x,y) (insert s(y,z) B))) := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at hn
  refine fork h.2.1 h.1 h.2.2 ?_ ?_ ?_ ?_ ?_
  · rw [Ne,Sym2.eq_iff]
    grind
  · rw [Ne,Sym2.eq_iff]
    grind
  · rw [Ne,Sym2.eq_iff]
    grind
  · intro B
    exact close hx hy hw (by grind) (by grind) (by grind) (by simp) (by simp) (by simp)
  · intro B
    exact close hy hz hw (by grind) (by grind) (by grind) (by simp) (by simp) (by simp)

/-- The first reply has been named r. Orient the first blue edge xy so
that yz is available. The second reply may be anywhere on the board. -/
private theorem path (hn : [x,y,z,d,e].Nodup)
    (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) (hd : d ∈ V) (he : e ∈ V)
    (hyz : s(y,z) ∈ S) (hxz : s(x,z) ∈ S)
    (sd : Spokes S x y z d) (se : Spokes S x y z e)
    (r : Edge n) (hr : s(y,z) ≠ r) :
    Win ((S.erase s(x,y)).erase r) (fun B => HasTriangle V (insert s(x,y) B)) := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at hn
  have first : s(y,z) ∈ (S.erase s(x,y)).erase r := by
    refine mem_erase.mpr ⟨hr,mem_erase.mpr ⟨?_,hyz⟩⟩
    rw [Ne,Sym2.eq_iff]
    grind
  refine play first ?_ ?_
  · by_cases h : s(y,d) = r
    · subst r
      refine ⟨s(y,e),?_⟩
      simp only [mem_erase,Ne,Sym2.eq_iff]
      have := se.2.1
      grind
    · refine ⟨s(y,d),?_⟩
      simp only [mem_erase,Ne,Sym2.eq_iff]
      have := sd.2.1
      grind
  · intro q
    let T := (((S.erase s(x,y)).erase r).erase s(y,z)).erase q
    by_cases h : s(x,z) ∈ T
    · refine finish h ?_
      intro B
      exact close hx hy hz (by grind) (by grind) (by grind) (by simp) (by simp) (by simp)
    have free : Spokes T x y z d ∨ Spokes T x y z e := by
      have blocked : s(x,z) = r ∨ s(x,z) = q := by
        have hxy : s(x,z) ≠ s(x,y) := by rw [Ne,Sym2.eq_iff]; grind
        have hyz' : s(x,z) ≠ s(y,z) := by rw [Ne,Sym2.eq_iff]; grind
        simp only [T,mem_erase] at h
        grind
      -- One reply was spent on xz. Only the other can hit a spoke.
      have survives (f : Edge n) :
          Spokes (S.erase f) x y z d ∨ Spokes (S.erase f) x y z e := by
        refine Sym2.inductionOn f (fun i j => ?_)
        simp only [Spokes,mem_erase,Ne,Sym2.eq_iff] at sd se ⊢
        grind (splits := 24)
      rcases blocked with br | bq
      · subst r
        have keep := survives q
        simp only [T,Spokes,mem_erase,Ne,Sym2.eq_iff] at keep ⊢
        grind (splits := 24)
      · subst q
        have keep := survives r
        simp only [T,Spokes,mem_erase,Ne,Sym2.eq_iff] at keep ⊢
        grind (splits := 24)
    rcases free with free | free
    · exact doubleThreat (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or]; grind)
        hx hy hz hd free
    · exact doubleThreat (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or]; grind)
        hx hy hz he free

/-- Blue can force a triangle on any five vertices whose edges are free
apart from the possible exception de. -/
theorem triangle {n : ℕ} {a b c d e : Fin n} (hn : [a,b,c,d,e].Nodup)
    {S : Finset (Edge n)}
    (h : ∀ i ∈ ({a,b,c,d,e} : Finset (Fin n)), ∀ j ∈ ({a,b,c,d,e} : Finset (Fin n)),
      i ≠ j → s(i,j) ≠ s(d,e) → s(i,j) ∈ S) :
    Force S.card true S (fun B _ => ∃ U : Finset (Fin n),
      U ⊆ {a,b,c,d,e} ∧ U.card = 3 ∧ cliqueEdges U ⊆ B) := by
  let V : Finset (Fin n) := {a,b,c,d,e}
  change Win S (HasTriangle V)
  have ha : a ∈ V := by simp [V]
  have hb : b ∈ V := by simp [V]
  have hc : c ∈ V := by simp [V]
  have hd : d ∈ V := by simp [V]
  have he : e ∈ V := by simp [V]
  have nodup := hn
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at hn
  have ab := h a ha b hb (by grind) (by rw [Ne,Sym2.eq_iff]; grind)
  have ac := h a ha c hc (by grind) (by rw [Ne,Sym2.eq_iff]; grind)
  have bc := h b hb c hc (by grind) (by rw [Ne,Sym2.eq_iff]; grind)
  have sd : Spokes S a b c d := by
    exact ⟨h a ha d hd (by grind) (by rw [Ne,Sym2.eq_iff]; grind),
      h b hb d hd (by grind) (by rw [Ne,Sym2.eq_iff]; grind),
      h c hc d hd (by grind) (by rw [Ne,Sym2.eq_iff]; grind)⟩
  have se : Spokes S a b c e := by
    exact ⟨h a ha e he (by grind) (by rw [Ne,Sym2.eq_iff]; grind),
      h b hb e he (by grind) (by rw [Ne,Sym2.eq_iff]; grind),
      h c hc e he (by grind) (by rw [Ne,Sym2.eq_iff]; grind)⟩
  refine play ab ⟨s(a,c),mem_erase.mpr ⟨?_,ac⟩⟩ ?_
  · rw [Ne,Sym2.eq_iff]
    grind
  intro r
  by_cases hr : s(b,c) = r
  · subst r
    rw [show s(a,b) = s(b,a) by rw [Sym2.eq_swap]]
    exact path (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or]; grind)
      hb ha hc hd he ac bc ⟨sd.2.1,sd.1,sd.2.2⟩ ⟨se.2.1,se.1,se.2.2⟩ s(b,c)
      (by rw [Ne,Sym2.eq_iff]; grind)
  · exact path nodup ha hb hc hd he bc ac sd se r hr

end Erdos778.Rooted
