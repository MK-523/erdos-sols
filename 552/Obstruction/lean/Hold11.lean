import Protect11
namespace E552.Reserve
open E552.Defect E552.Network E552.Reg E552.Thin
variable {N x y k b c p s q r m t : Nat} {G H : Rows}

theorem adjacent (sh : Simple N H) (xb : x<N) (xy : y ∈ H x) :
    (H x).length ≤ walks3 H x y := by
  have yb := sh.bound x xb y xy
  have sub : [x] ⊆ H y := by simpa using sh.symm x xb y xy
  have e : S [x] (hits H (H x)) ≤ walks3 H x y := by
    rw [S_sub (by simp) (sh.nodup y yb) sub]
    exact S_le fun _ _ => by split <;> omega
  have z : hits H (H x) x = (H x).length := by
    unfold hits
    rw [List.filter_eq_self.mpr (fun _ h => decide_eq_true h)]
  simpa [S,z] using e

/-- Protect the middle edges of many three-step paths simultaneously.
A short-walk endpoint was either lost in thinning, or already scarce. -/
theorem preserve (sg : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=k-b) (bc : b<c)
    (par : k^2*(k-c)%2=0) (hq : 0<q) (even : q=2*m) (kr : k≤q*r)
    (many : k^2+k^2+k^2*k^2<2^s)
    (order : strong_threshold (c+2*(2*r+s)) < k) (wide : t+2*c≤s) (kt : c+t+1≤k) :
    ∃ H, Simple (k^2) H ∧ UniqueCommon (k^2) H ∧ (∀ v, v<k^2 → H v ⊆ G v) ∧
      (∀ v, v<k^2 → (H v).length=k-c) ∧
      ∀ x, x<k^2 → fewWalks (k^2) t H x ⊆
        Pres.Minus G H x ++ fewWalks (k^2) (4*q*s) G x := by
  obtain ⟨f,bound,mark⟩ := reserve sg deg (Nat.sub_le k b) hq even kr many
  let K := cage G f
  let J : Rows := fun _ => []
  have sk := cage_simple sg f
  have sj : Simple (k^2) J := by constructor <;> simp [J]
  have pins : Pres.Pins (k^2) G K J :=
    ⟨sk,sj,fun _ _ => List.filter_sublist.subset,fun _ _ => List.nil_subset _,by simp [J]⟩
  have big := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) order
  have vol : S (V (k^2)) (fun _ => k-c) % 2 = 0 := by
    rw [S_const,List.length_range]
    exact par
  have goal : Pres.Realizes (k^2) G K J (fun _ => k-c) := by
    apply Pres.extend sg u pins _ _ _ _ vol (by omega) order
    · intro i hi; have := bound i hi; unfold K; omega
    · intro i hi; have := bound i hi; unfold K; omega
    · intro i hi; rw [deg i hi]; simp only [J,List.length_nil]; omega
    · intro i hi; rw [deg i hi]; omega
  obtain ⟨H,sh,sub,reg,stay,_⟩ := goal
  change ∀ x, x<k^2 → (H x).length=k-c at reg
  have uh : UniqueCommon (k^2) H := fun v hv w hw ne i iv iw j jv jw =>
    u v hv w hw ne i (sub v hv iv) (sub w hw iw) j (sub v hv jv) (sub w hw jw)
  refine ⟨H,sh,uh,sub,reg,?_⟩
  intro x xb y hy
  obtain ⟨yb,small⟩ := mem_fewWalks.mp hy
  apply List.mem_append.mpr
  by_cases xy : y ∈ G x
  · refine .inl (Pres.minus_mem.mpr ⟨xy,fun h => ?_⟩)
    have lo := adjacent sh xb h
    rw [reg x xb] at lo
    omega
  refine .inr (mem_fewWalks.mpr ⟨yb,Nat.le_of_not_gt fun h => ?_⟩)
  have a := mark x xb y yb (by rw [ends_size sg u xb yb xy]; omega)
  let Z := (ends G x y).filter fun z => f (mid G x z,z)
  have size : s < Z.length := a
  have keep (z) (hz : z ∈ Z) : mid G x z ∈ H z := by
    obtain ⟨mem,hf⟩ := List.mem_filter.mp hz
    obtain ⟨zy,_,mz⟩ := arc_info mem
    exact stay z (sg.bound y yb z zy) (mem_cage.mpr ⟨mz,.inr hf⟩)
  have nd : Z.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup (sg.nodup y yb))
  have lim := internal_bound sg u xb yb xy nd List.filter_sublist.subset sh keep
  have len (z) (hz : z<k^2) : (Pres.Minus G H z).length = c-b := by
    have v := (Pres.minus sg sh sub).2 z hz
    rw [reg z hz,deg z hz] at v
    omega
  rw [len x xb,len y yb] at lim
  omega

#print axioms preserve
end E552.Reserve
