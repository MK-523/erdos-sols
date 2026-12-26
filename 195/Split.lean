import Record

namespace Erdos195.Split
open Erdos195.Record
set_option maxHeartbeats 3000000

def OddFour (t : Int → Nat) :=
  ∃ x y : Int, (y-x)%2=1 ∧ t x < t y ∧ t y < t (2*y-x) ∧ t (2*y-x) < t (3*y-2*x)

/-- No assumptions inside either parity in either block. -/
theorem obstruction {t : Int → Nat} {M L n : Nat} {r i : Int}
    (inj : Function.Injective t) (size : 2 ≤ M)
    (old : ∀ u v : Int, u.natAbs ≤ 1 → M ≤ v.natAbs → t u < t v)
    (core : ∀ x : Int, x.natAbs ≤ M+1 → t x ≤ L)
    (bound : ∀ x, t x ≤ L → x.natAbs ≤ n)
    (hr : 0 ≤ r) (kr : r ≤ 1) (hi : 0 ≤ i) (ki : i ≤ 1)
    (cur : ∀ x y : Int, M ≤ x.natAbs → M ≤ y.natAbs → t x ≤ L → t y ≤ L →
      x%2=r → y%2 ≠ r → t x < t y)
    (later : ∀ x y : Int, L < t x → L < t y → x.natAbs ≤ 5*n → y.natAbs ≤ 5*n →
      x%2=i → y%2 ≠ i → t x < t y) : OddFour t := by
  let z : Int := M + ((1-i-M)%2)
  have hz : M ≤ z ∧ z.natAbs ≤ M+1 ∧ z%2 ≠ i := by unfold z; omega
  obtain ⟨b,eb,tb,recb⟩ := maxRankSet t inj (fun x => x%2 ≠ i) L
    ⟨z,hz.2.2,core _ hz.2.1⟩
  have mb := recb z hz.2.2 (core _ hz.2.1)
  have out : ∀ d : Int, d%2 ≠ i → b.natAbs < d.natAbs → L < t d :=
    fun d e m => Nat.lt_of_not_ge fun h => by have := recb d e h; omega
  have finish : ∀ x y : Int, x%2=i → y%2≠i → t x < t y → t y ≤ L →
      L < t (2*y-x) → b.natAbs < (3*y-2*x).natAbs → OddFour t := by
    intro x y hx hy xy ty hc hd
    have a := bound x (by omega)
    have bnd := bound y ty
    exact ⟨x,y,by omega,xy,by omega,
      later _ _ hc (out _ (by omega) hd) (by omega) (by omega) (by omega) (by omega)⟩
  let a := if b ≥ 0 then -i else i
  have ha : a%2=i ∧ a.natAbs ≤ 1 ∧ 2*b.natAbs ≤ (2*b-a).natAbs ∧
      b.natAbs < (3*b-2*a).natAbs := by unfold a; split <;> omega
  have ab := old a b ha.2.1 (by omega)
  by_cases c : L < t (2*b-a)
  · exact finish a b ha.1 eb ab tb c ha.2.2.2
  have tc : t (2*b-a) ≤ L := by omega
  by_cases e : b%2 = r
  · exact ⟨a,b,by omega,ab,cur b (2*b-a) (by omega) (by omega) tb tc e (by omega),
      Nat.lt_of_le_of_lt tc (out _ (by omega) ha.2.2.2)⟩
  obtain ⟨w,ew,tw,mx⟩ := maxRankSet t inj (fun x => x%2 = i) L
    ⟨2*b-a,by omega,tc⟩
  have big := mx (2*b-a) (by omega) tc
  let y := if 0 ≤ w then -z else z
  have hy : M ≤ y.natAbs ∧ y.natAbs ≤ M+1 ∧ y%2 ≠ i ∧
      w.natAbs < (2*y-w).natAbs ∧ b.natAbs < (3*y-2*w).natAbs := by
    unfold y; split <;> omega
  have ty := core y hy.2.1
  have wy := cur w y (by omega) hy.1 tw ty (by omega) (by omega)
  refine finish w y ew hy.2.2.1 wy ty ?_ hy.2.2.2.2
  exact Nat.lt_of_not_ge fun h => by have := mx (2*y-w) (by omega) h; omega

#print axioms obstruction
end Erdos195.Split
