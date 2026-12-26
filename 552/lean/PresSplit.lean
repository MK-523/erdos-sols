import Prescribe

namespace E552.Pres
open E552.Defect

/-- Delete the edges of H, preserving the order of each adjacency list. -/
def Minus (G H : Rows) (x : Nat) :=
  (G x).filter fun y => decide (y ∉ H x)

theorem minus_mem {G H : Rows} {x y : Nat} :
    y ∈ Minus G H x ↔ y ∈ G x ∧ y ∉ H x := by
  simp [Minus]

theorem plus {n : Nat} {R H : Rows} (r : Simple n R) (h : Simple n H)
    (dis : ∀ x, x<n → ∀ y ∈ R x, y ∉ H x) :
    Simple n (fun x => R x ++ H x) where
  nodup := by
    intro x hx
    exact List.nodup_append.mpr ⟨r.nodup x hx,h.nodup x hx,
      fun y hy _ hz e => dis x hx y hy (e.symm ▸ hz)⟩
  bound := fun x hx y hy =>
    (List.mem_append.mp hy).elim (r.bound x hx y) (h.bound x hx y)
  loopless := fun x hx hy =>
    (List.mem_append.mp hy).elim (r.loopless x hx) (h.loopless x hx)
  symm := fun x hx y hy =>
    List.mem_append.mpr ((List.mem_append.mp hy).imp (r.symm x hx y) (h.symm x hx y))

theorem minus {n : Nat} {G H : Rows} (s : Simple n G) (h : Simple n H)
    (sub : ∀ x, x<n → H x ⊆ G x) :
    Simple n (Minus G H) ∧ ∀ x, x<n → (Minus G H x).length + (H x).length = (G x).length := by
  have simple : Simple n (Minus G H) := by
    constructor
    · exact fun x hx => List.filter_sublist.nodup (s.nodup x hx)
    · exact fun x hx y hy => s.bound x hx y (minus_mem.mp hy).1
    · exact fun x hx e => s.loopless x hx (minus_mem.mp e).1
    · intro x hx y hy
      obtain ⟨edge,out⟩ := minus_mem.mp hy
      exact minus_mem.mpr ⟨s.symm x hx y edge,
        fun e => out (h.symm y (s.bound x hx y edge) x e)⟩
  refine ⟨simple,?_⟩
  intro x hx
  have all := plus simple h (fun _ _ _ hy => (minus_mem.mp hy).2)
  have perm : (Minus G H x ++ H x).Perm (G x) := by
    apply (List.perm_ext_iff_of_nodup (all.nodup x hx) (s.nodup x hx)).mpr
    intro y
    rw [List.mem_append,minus_mem]
    constructor
    · exact fun a => a.elim And.left (fun e => sub x hx e)
    · intro e
      by_cases m : y ∈ H x
      · exact .inr m
      · exact .inl ⟨e,m⟩
  exact List.length_append.symm.trans perm.length_eq

theorem evenVol {n : Nat} {G : Rows} (s : Simple n G) : E552.Reg.Vol n G % 2 = 0 := by
  have eq : E552.Reg.Vol n G = S (V n) (hits G (V n)) :=
    S_eq fun x hx => (hits_all s (List.mem_range.mp hx)).symm
  rw [eq]
  exact evenOverlap s _ (validV n)

#print axioms E552.Pres.minus
#print axioms E552.Pres.plus
#print axioms E552.Pres.evenVol
end E552.Pres
