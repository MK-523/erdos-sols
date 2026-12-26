import BallSub11
import BallEdge11
import Cover11

namespace E552.Ball
open E552.Defect
variable {k N c d r : Nat} {G H R : Rows}

private def key (x y : Nat) := if x<y then (x,y) else (y,x)

private theorem pair (s : Simple N G) {x y : Nat} (xb : x<N) (yb : y<N) :
    key x y ∈ edges N G ↔ y ∈ G x := by
  unfold key
  split
  next h => simp only [mem,xb,h,and_true,true_and]
  next h =>
    rw [mem]
    constructor
    · exact fun t => s.symm y yb _ t.2.1
    · intro t
      have ne : y≠x := fun e => s.loopless x xb (e ▸ t)
      exact ⟨yb,s.symm x xb y t,by omega⟩

private def remove (G : Rows) (A B : List (Nat × Nat)) : Rows :=
  fun x => (G x).filter fun y => decide (key x y ∉ A ∧ key x y ∉ B)

private theorem volumeBound (deg : ∀ x, x<N → (G x).length ≤ k) :
    Reg.Vol N G ≤ N*k := by
  have h : Reg.Vol N G ≤ S (V N) (fun _ => k) := S_le fun x hx => deg x (List.mem_range.mp hx)
  rwa [S_const,List.length_range] at h

private theorem fixedBound (hd : k=d+c) (s : Simple N G)
    (deg : ∀ x, x<N → (G x).length ≤ k) (sr : Simple N R)
    (valid : Cover.Valid N d H) (sub : Cover.Sub N H G) (near : Reg.diff N H R ≤ 2*r) :
    ((edges N G).filter fun e => decide (e ∉ edges N R)).length ≤ N*c+r := by
  have eq : Reg.diff N G H + N*d = Reg.Vol N G := by
    have e := (Pres.minus s valid.1 sub).2
    have h : Reg.diff N G H + S (V N) (fun _ => d) = Reg.Vol N G := by
      unfold Reg.diff
      rw [← S_add]
      refine S_eq fun x hx => ?_
      have xb := List.mem_range.mp hx
      rw [← valid.2.2 x xb]
      exact e x xb
    rwa [S_const,List.length_range] at h
  have tot := volumeBound deg
  rw [hd,Nat.mul_add] at tot
  have tri := Reg.diff_triangle s valid.1 sr
  have db := dist s sr
  omega

private theorem encode (s : Simple N G) (sr : Simple N R)
    (valid : Cover.Valid N d H) (sub : Cover.Sub N H G)
    (near : Reg.diff N R H ≤ 2*r) :
    let A := (edges N G).filter fun e => decide (e ∉ edges N R)
    ∃ U ∈ subsets A, ∃ W ∈ (subsets (edges N G)).filter (fun w => decide (w.length≤r)),
      Cover.Same N H (remove G U W) := by
  intro A
  let B := A.filter fun e => decide (e ∉ edges N H)
  let C := (edges N G).filter fun e => decide (e ∈ edges N R ∧ e ∉ edges N H)
  have nA : A.Nodup := List.filter_sublist.nodup (nd s)
  have nC : C.Nodup := List.filter_sublist.nodup (nd s)
  have cd : C ⊆ (edges N R).filter fun e => decide (e ∉ edges N H) := by
    intro e h
    obtain ⟨er,eh⟩ := of_decide_eq_true (List.mem_filter.mp h).2
    exact List.mem_filter.mpr ⟨er,decide_eq_true eh⟩
  have le := nC.length_le_of_subset cd
  have db := dist sr valid.1
  obtain ⟨U,hu,ub,bu,_⟩ := member (U:=B) nA List.filter_sublist.subset
  obtain ⟨W,hw,wc,cw,sz⟩ := member (U:=C) (nd s) List.filter_sublist.subset
  refine ⟨U,hu,W,List.mem_filter.mpr ⟨hw,decide_eq_true (by omega)⟩,?_⟩
  intro x xb y
  rw [remove,List.mem_filter,decide_eq_true_eq]
  constructor
  · intro t
    have e := (pair valid.1 xb (valid.1.bound x xb y t)).mpr t
    exact ⟨sub x xb t,fun a => (of_decide_eq_true (List.mem_filter.mp (ub a)).2) e,
      fun a => (of_decide_eq_true (List.mem_filter.mp (wc a)).2).2 e⟩
  · rintro ⟨t,nu,nw⟩
    have yb := s.bound x xb y t
    apply (pair valid.1 xb yb).mp
    apply Classical.byContradiction
    intro miss
    have e := (pair s xb yb).mpr t
    by_cases hr : key x y ∈ edges N R
    · exact nw (cw (List.mem_filter.mpr ⟨e,decide_eq_true ⟨hr,miss⟩⟩))
    exact nu (bu (List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨e,decide_eq_true hr⟩,decide_eq_true miss⟩))


theorem one {k N c d r : Nat} {G R : Rows} (kp : 0<k) (hd : k=d+c)
    (s : Simple N G) (deg : ∀ x, x<N → (G x).length ≤ k) (sr : Simple N R) :
    ∃ M : List Rows, M.length ≤ 2^(N*c+r) * ((2*k)^r*2^N) ∧
      (∀ J ∈ M, Cover.Valid N d J ∧ Cover.Sub N J G) ∧
      ∀ H, Cover.Valid N d H → Cover.Sub N H G → Reg.diff N R H ≤ 2*r →
        Reg.diff N H R ≤ 2*r → ∃ J ∈ M, Cover.Same N H J := by
  classical
  by_cases ex : ∃ H, Cover.Valid N d H ∧ Cover.Sub N H G ∧ Reg.diff N H R ≤ 2*r
  · obtain ⟨H,v,sub,nr⟩ := ex
    let A := (edges N G).filter fun e => decide (e ∉ edges N R)
    let B := (subsets (edges N G)).filter fun w => decide (w.length≤r)
    let all := (subsets A).flatMap fun U => B.map (remove G U)
    have eq : all.length=(subsets A).length * B.length := by
      have len (L : List (List (Nat × Nat))) :
          (L.flatMap fun U => B.map (remove G U)).length = L.length * B.length := by
        induction L with
        | nil => simp
        | cons U L ih =>
          rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
            Nat.succ_mul,Nat.add_comm]
      exact len (subsets A)
    have la : A.length≤N*c+r := fixedBound hd s deg sr v sub nr
    have le : (edges N G).length≤k*N := by
      rw [Nat.mul_comm k N]
      have dbl := twice s
      have h := volumeBound deg
      omega
    have bound : all.length ≤ 2^(N*c+r) * ((2*k)^r*2^N) := by
      rw [eq,size]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) la) (ballSize kp le)
    let keep := fun J => decide (Cover.Valid N d J ∧ Cover.Sub N J G)
    refine ⟨all.filter keep,Nat.le_trans (List.length_filter_le _ _) bound,
      fun _ h => of_decide_eq_true (List.mem_filter.mp h).2,?_⟩
    intro T vt st close _
    obtain ⟨U,hu,W,hw,same⟩ := encode s sr vt st close
    have incl : remove G U W ∈ all := List.mem_flatMap.mpr ⟨U,hu,
      List.mem_map.mpr ⟨W,hw,rfl⟩⟩
    have ok := Cover.transfer vt st same
      (fun x hx => List.filter_sublist.nodup (s.nodup x hx))
    exact ⟨remove G U W,List.mem_filter.mpr ⟨incl,decide_eq_true ok⟩,same⟩
  · exact ⟨[],Nat.zero_le _,by simp,fun H v sub _ near => (ex ⟨H,v,sub,near⟩).elim⟩

#print axioms one
end E552.Ball
