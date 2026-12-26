import Paths
namespace IntegerPaths
open List
variable {u v : Steps} {x y z a b p q m s : Int}

theorem Vtranslate (l : Steps) (x z : Int) :
    V (z+x) l = (V x l).map (fun t => z + t) := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    simp only [V_cons,map_cons]
    rw [Int.add_assoc,ih]

theorem Walk.move (h : Walk u x y a b) (z : Int) :
    Walk u (z+x) (z+y) (z+a) (z+b) := by
  refine ⟨by have := h.last; omega, ?_, ?_⟩
  · rw [Vtranslate]
    unfold Nodup
    rw [pairwise_map]
    apply Pairwise.imp _ h.simple
    intro c d ne eq
    omega
  · rw [Vtranslate]
    intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_map.mp ht
    have := h.bound w hw
    omega

theorem Vback (l : Steps) (x : Int) :
    V (x+l.sum) (neg l.reverse) = (V x l).reverse := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    rw [reverse_cons,neg_app,neg_cons,neg_nil,V_snoc,V_cons,reverse_cons]
    rw [sum_cons,← Int.add_assoc,ih,neg_sum,sum_reverse]
    congr 2
    omega

def Arm (l : Steps) (a : Int) := Walk l 0 l.sum 0 a

theorem extendArm (h : Arm u a) (hx : a < x) :
    Arm (x :: neg u) x := by
  have ha := h.bound _ V_start
  have g := (Walk.flip h).move x
  simp only [Int.neg_zero,Int.add_zero] at g
  unfold Arm
  rw [sum_cons,neg_sum]
  apply Walk.pre
  · simpa using g.widen (a:=0) (b:=x) (by omega) (by omega)
  · simp only [Int.zero_add]
    intro hz
    have := g.bound 0 hz
    omega
  · omega

theorem bridgeArms (h : Arm u a) (g : Arm v b)
    (hq : a < q) (hm : q ≤ m) (hb : b ≤ m)
    (hs : 0 < s) (total : -q + u.sum + p - v.sum = s) :
    Solved m s ((-q :: u) ++ p :: neg v.reverse) := by
  have h1 := (Walk.move h (-q))
  simp only [Int.add_zero] at h1
  have h2 : Walk (-q :: u) 0 (-q+u.sum) (-m) 0 := by
    apply Walk.pre
    · simpa using (h1.widen (a := -m) (b := 0) (by omega) (by omega))
    · simp only [Int.zero_add]
      intro hz
      have := h1.bound 0 hz
      omega
    · have := h.bound _ V_start
      omega
  have h3 : Walk (neg v.reverse) (-q + u.sum + p) s s (m+s) := by
    rw [show -q + u.sum + p = s+v.sum by omega]
    have hh := Walk.move g s
    rw [Int.add_zero] at hh
    refine ⟨by rw [neg_sum,sum_reverse];omega, ?_, ?_⟩
    · rw [Vback]
      exact (reverse_perm _).symm.nodup hh.simple
    · rw [Vback]
      intro t ht
      have := hh.bound t (mem_reverse.mp ht)
      omega
  exact Has.solved (Has.bridge ⟨_,Perm.refl _,h2⟩ ⟨_,Perm.refl _,h3⟩ hs)

#print axioms bridgeArms
#print axioms extendArm
end IntegerPaths

