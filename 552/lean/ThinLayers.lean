import PresSplit
import PosCombLink

namespace E552.Thin
open E552.Defect E552.Reg E552.PosComb

variable {N g d p h : Nat} {G H : Rows} {A B : List Nat}

theorem two_layers
    (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x < N → (G x).length = g)
    (t : Simple N H) (sub : ∀ x, x < N → H x ⊆ G x)
    (reg : ∀ x, x < N → (H x).length = d)
    (dp : g = d+p) (pp : 0 < p)
    (na : A.Nodup) (ba : Valid N A) (nb : B.Nodup) (bb : Valid N B)
    (sep : Separated H A B) (size : A.length+B.length+h=N) :
    ∃ m, A.length ≤ m ∧ A.length*(p*p) ≤ m*(A.length+p) ∧
      m*(g*g) ≤ (A.length+h)*(m+g) := by
  let P := Pres.Minus G H
  obtain ⟨r,add⟩ := Pres.minus s t sub
  have de (x) (hx : x<N) : (P x).length = p := by
    have eq : (P x).length + (H x).length = (G x).length := add x hx
    rw [reg x hx, deg x hx] at eq
    omega
  have up : UniqueCommon N P := by
    intro x hx y hy ne z zx zy w wx wy
    exact u x hx y hy ne z (Pres.minus_mem.mp zx).1 (Pres.minus_mem.mp zy).1 w
      (Pres.minus_mem.mp wx).1 (Pres.minus_mem.mp wy).1
  let U := (V N).filter fun v => decide (0 < hits P A v)
  have mem (v) : v ∈ U ↔ v<N ∧ ∃ x ∈ A, x ∈ P v := by
    simp only [U,V,List.mem_filter,List.mem_range,decide_eq_true_eq,hit_pos]
  have nu : U.Nodup := List.filter_sublist.nodup List.nodup_range
  have bu : Valid N U := fun v hv => ((mem v).mp hv).1
  have cover (x) (hx : x ∈ A) (v) (hv : v ∈ P x) : v ∈ U :=
    (mem v).mpr ⟨r.bound x (ba x hx) v hv, x,hx,r.symm x (ba x hx) v hv⟩
  refine ⟨U.length,?_,neighborhood_bound r up
    (fun x hx => Nat.le_of_eq (de x hx).symm) na ba nu bu cover,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ pp
    calc
      _ = S A (hits P U) := by
        rw [← S_const]
        refine S_eq fun x hx => ?_
        rw [hits_row r (ba x hx) nu bu, ← de x (ba x hx)]
        conv => lhs; rw [← Nat.mul_one (P x).length, ← S_const]
        exact S_eq fun y hy => (if_pos (cover x hx y hy)).symm
      _ = S U (hits P A) := hits_swap r ba bu
      _ ≤ U.length*p := by
        rw [← S_const]
        refine S_le fun v hv => ?_
        rw [hits_row r (bu v hv) na ba, ← de v (bu v hv)]
        conv => rhs; rw [← Nat.mul_one (P v).length, ← S_const]
        exact S_le fun _ _ => by split <;> omega
  · let W := (V N).filter fun y => decide (y ∉ B)
    have nw : W.Nodup := List.filter_sublist.nodup List.nodup_range
    have bw : Valid N W := fun y hy => List.mem_range.mp (List.mem_filter.mp hy).1
    have sum : W.length+B.length = N := by
      have perm : (W ++ B).Perm (V N) := by
        have nd : (W ++ B).Nodup := List.nodup_append.mpr ⟨nw,nb,by
          intro x hx y hy xy
          exact (of_decide_eq_true (List.mem_filter.mp hx).2) (xy.symm ▸ hy)⟩
        apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
        intro y
        simp only [W,V,List.mem_append,List.mem_filter,decide_eq_true_eq,List.mem_range]
        exact ⟨fun w => w.elim And.left (bb y),fun hy =>
          if h' : y ∈ B then Or.inr h' else Or.inl ⟨hy,h'⟩⟩
      simpa only [List.length_append,V,List.length_range] using perm.length_eq
    rw [show A.length+h=W.length by omega]
    refine neighborhood_bound s u (fun x hx => Nat.le_of_eq (deg x hx).symm) nu bu nw bw ?_
    intro v hv y hy
    obtain ⟨vb,x,hx,px⟩ := (mem v).mp hv
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (s.bound v vb y hy),decide_eq_true ?_⟩
    intro yb
    obtain ⟨ne,ok⟩ := sep x hx y yb
    have path : ∃ z, z ∈ H x ∧ z ∈ H y := Classical.byContradiction fun w => ok ⟨ne,w⟩
    obtain ⟨z,zx,zy⟩ := path
    have w := u x (ba x hx) y (bb y yb) ne v (Pres.minus_mem.mp (r.symm v vb x px)).1
      (s.symm v vb y hy) z (sub x (ba x hx) zx) (sub y (bb y yb) zy)
    exact (Pres.minus_mem.mp (r.symm v vb x px)).2 (w.symm ▸ zx)

end E552.Thin
