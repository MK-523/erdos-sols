import SuperMatch

namespace E552.Super
open E552.Thin
open E552.Defect E552.Reg E552.PosComb
variable {N k a h d c x y z : Nat} {G R H : Rows} {A B : List Nat}

def UniquePartner (N d : Nat) (R : Rows) := ∀ {x y z : Nat},
  x<N → y<N → z<N → Candidate N d R x y → Candidate N d R x z → y=z

theorem enumerate (uniq : UniquePartner N d R) :
    ∃ L Y, L.Nodup ∧ PairList N L id Y ∧
      ∀ i j, i<N → j<N → Candidate N d R i j → i ∈ L ∧ Y i = j := by
  classical
  let f := fun i j => j<N ∧ Candidate N d R i j
  let L := (V N).filter fun i => decide (∃ j, f i j)
  let Y := fun i => Classical.epsilon (f i)
  have mem (i) : i ∈ L ↔ i<N ∧ ∃ j, f i j := by simp [L,V]
  have bx (i) (hi : i ∈ L) := ((mem i).mp hi).1
  have good (i) (hi : i ∈ L) : f i (Y i) := Classical.epsilon_spec ((mem i).mp hi).2
  have nd : L.Nodup := List.filter_sublist.nodup List.nodup_range
  have yn : (L.map Y).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp nd)
    intro i j hi hj ne e
    have e' : Y i = Y j := e
    have c := candidate_symm (good j hj).2
    rw [← e'] at c
    exact ne (uniq (good i hi).1 (bx i hi) (bx j hj) (candidate_symm (good i hi).2) c)
  refine ⟨L,Y,nd,⟨by simpa using nd,yn,bx,fun i hi => (good i hi).1,
    fun i hi => (good i hi).2.1⟩,?_⟩
  intro i j ib jb cand
  have il := (mem i).mpr ⟨ib,j,jb,cand⟩
  exact ⟨il,uniq ib (good i il).1 jb (good i il).2 cand⟩

def SplitAll (N d : Nat) (R H : Rows) : Prop :=
  ∀ x y, x<N → y<N → Candidate N d R x y →
    ∃ z w, z ≠ w ∧ (z<N ∧ z ≠ y ∧ Gap H x z ∧ ¬ Gap H y z) ∧
      (w<N ∧ w ≠ y ∧ Gap H x w ∧ ¬ Gap H y w)

def SuperConnected (N d : Nat) (H : Rows) : Prop :=
  ∀ (A B : List Nat) (h : Nat), A.Nodup → Valid N A → B.Nodup → Valid N B →
    Separated H A B → A.length+B.length+h=N → 2 ≤ A.length → 2 ≤ B.length →
    N+d ≤ h + d*d

theorem top_pair (t : Simple N H) (u : UniqueCommon N H)
    (reg : ∀ v, v<N → (H v).length = d)
    (sub : ∀ v, v<N → H v ⊆ R v)
    (split : SplitAll N d R H)
    (xy : x ≠ y) (xb : x<N) (yb : y<N)
    (nb : B.Nodup) (bb : Valid N B)
    (sep : Separated H [x,y] B) : B.length+d+1 < d*d := by
  apply Nat.lt_of_not_ge
  intro big
  have cand : Candidate N d R x y := by
    refine ⟨xy,B,nb,bb,?_,big⟩
    intro v hv w hw
    have vb : v<N := by simp at hv; omega
    obtain ⟨ne,yes⟩ := sep v hv w hw
    refine ⟨ne, fun e => yes ⟨ne,?_⟩⟩
    rintro ⟨z,zv,zw⟩
    exact e.2 ⟨z,sub v vb zv,sub w (bb w hw) zw⟩
  obtain ⟨z,w,zw,⟨zb,zy,zx,ngz⟩,⟨wb,wy,wx,ngw⟩⟩ := split x y xb yb cand
  have nz : z ∉ B := fun hz => (sep x (by simp) z hz).2 zx
  have nw : w ∉ B := fun hw => (sep x (by simp) w hw).2 wx
  have nd : (z::w::B).Nodup := by simp [nb,nz,nw,zw]
  have bd : Valid N (z::w::B) := by
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl|rfl|h'
    · exact zb
    · exact wb
    · exact bb a h'
  have single : Separated H [y] (z::w::B) := by
    intro v hv a ha
    have vy := List.mem_singleton.mp hv
    subst v
    simp only [List.mem_cons] at ha
    rcases ha with rfl|rfl|h'
    · exact ⟨Ne.symm zy,ngz⟩
    · exact ⟨Ne.symm wy,ngw⟩
    · exact sep y (by simp) a h'
  have le := side_bound t u reg (A:=[y]) (by simpa [Valid]) nd bd single (by simp)
  rw [List.length_cons,List.length_cons] at le
  omega
end E552.Super
