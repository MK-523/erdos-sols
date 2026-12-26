import Cover11
import Pins

namespace E552.Ball
open E552.Cover E552.Defect E552.Reg

def Close (N r : Nat) (H F : Rows) :=
  ∃ R, Simple N R ∧ (∃ f, Network.Iso N R F f) ∧
    Reg.diff N R H ≤ 2*r ∧ Reg.diff N H R ≤ 2*r

def Net (N r : Nat) (P : Rows → Prop) (L : List Rows) :=
  ∀ H, P H → ∃ F ∈ L, Close N r H F

variable {N r : Nat} {P : Rows → Prop} {L : List Rows} {R J : Rows}

theorem sameDiff (s : Simple N R) (t : Simple N J) (same : Same N R J) (H : Rows) :
    Reg.diff N J H=Reg.diff N R H ∧ Reg.diff N H J=Reg.diff N H R := by
  constructor
  · refine S_eq fun x hx => ?_
    have xb := List.mem_range.mp hx
    have perm := (List.perm_ext_iff_of_nodup (s.nodup _ xb) (t.nodup _ xb)).mpr (same x xb)
    exact (perm.filter (fun y => decide (y ∉ H x))).length_eq.symm
  · refine S_eq fun x hx => ?_
    have xb := List.mem_range.mp hx
    simp only [same x xb]

private theorem pullSimple {f g : Nat → Nat} {F : Rows}
    (s : Simple N R) (iso : Network.Iso N R F f) (eq : ∀ i, i<N → g i=f i) :
    Simple N (pull N F g) := by
  have same := pull_same s iso eq
  have bd (x) (hx : x<N) (y) (h : y ∈ pull N F g x) :=
    s.bound x hx y ((same x hx y).mpr h)
  exact ⟨fun _ _ => List.filter_sublist.nodup List.nodup_range,bd,
    fun x hx h => s.loopless x hx ((same x hx x).mpr h),
    fun x hx y h => (same y (bd x hx y h) x).mp (s.symm x hx y ((same x hx y).mpr h))⟩

/-- Expand the centers to a labelled net. The cost is at most N^N
labelings per center, with both ordered differences preserved. -/
theorem label (cover : Net N r P L) :
    ∃ M : List Rows, M.length ≤ L.length*N^N ∧ (∀ R ∈ M, Simple N R) ∧
      ∀ H, P H → Simple N H → ∃ R ∈ M,
        Reg.diff N R H ≤ 2*r ∧ Reg.diff N H R ≤ 2*r := by
  classical
  let all := L.flatMap fun F => (words N N).map (pull N F)
  have len : all.length=L.length * N^N := by
    unfold all
    rw [List.length_flatMap]
    simp only [List.length_map,words_length]
    change (L.map (Function.const Rows (N^N))).sum = _
    rw [List.map_const,List.sum_replicate_nat]
  let keep := fun J => decide (Simple N J)
  refine ⟨all.filter keep,Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq len),
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2,?_⟩
  intro H property _
  obtain ⟨F,hF,R,s,⟨f,iso⟩,lo,hi⟩ := cover H property
  obtain ⟨g,hg,eq⟩ := words_cover f iso.1
  have t := pullSimple s iso eq
  obtain ⟨a,b⟩ := sameDiff s t (pull_same s iso eq) H
  exact ⟨pull N F g,List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨F,hF,List.mem_map.mpr ⟨g,hg,rfl⟩⟩,decide_eq_true t⟩,by rwa [a],by rwa [b]⟩

end E552.Ball
#print axioms E552.Ball.label
