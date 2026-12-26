import Record
import FarPairs

/-! Two successive blocks. Only one split in the earlier block and two
in the later one. The priorities need not persist or alternate. -/
namespace Erdos195.Cross
open Erdos195.Record
set_option maxHeartbeats 3000000

def Split (t : Int → Nat) (M L : Nat) (r : Int) :=
  0 ≤ r ∧ r ≤ 1 ∧
    ∀ x y : Int, M ≤ x.natAbs → M ≤ y.natAbs → t x ≤ L → t y ≤ L →
      x%2=r → y%2 ≠ r → t x < t y

def Next (t : Int → Nat) (L n : Nat) (i : Int) :=
  0 ≤ i ∧ i < 4 ∧ ∀ x y : Int, L < t x → L < t y →
    x.natAbs ≤ 5*n → y.natAbs ≤ 5*n →
    ((x%2=i%2 ∧ y%2≠i%2) ∨ (x%4=i ∧ y%4=(i+2)%4)) → t x < t y

/-- Both signs can be mixed. The first block's support can have arbitrary
holes outside the core. The later order needs only the stated comparisons. -/
theorem obstruction {t : Int → Nat} {M L n : Nat} {r i : Int}
    (inj : Function.Injective t) (size : 9 ≤ M)
    (old : ∀ u v : Int, u.natAbs ≤ 8 → M ≤ v.natAbs → t u < t v)
    (core : ∀ x : Int, x.natAbs ≤ M+1 → t x ≤ L)
    (bound : ∀ x, t x ≤ L → x.natAbs ≤ n)
    (cur : Split t M L r) (later : Next t L n i) : FarPairs.Four t := by
  apply Classical.byContradiction
  intro no
  obtain ⟨hr,kr,cmp⟩ := cur
  obtain ⟨hi,ki,tailcmp⟩ := later
  let b₀ : Int := M + ((1-i-M)%2)
  have m₀ : M ≤ b₀.natAbs ∧ b₀.natAbs ≤ M+1 ∧ b₀%2 ≠ i%2 := by
    unfold b₀; omega
  obtain ⟨b,eb,tb,recb⟩ := maxRankSet t inj (fun x => x%2 ≠ i%2) L
    ⟨b₀,m₀.2.2,core _ m₀.2.1⟩
  have mb := recb _ m₀.2.2 (core _ m₀.2.1)
  have bit : 0 ≤ i ∧ i < 4 ∧ i%2 ≠ b%2 := by omega
  have close : ∀ x y, Wants b i x y → t x < t y → t y ≤ L →
      L < t (3*y-2*x) → t (2*y-x) ≤ L := by
    intro x y s h k q
    have px := bound x (by omega)
    have py := bound y k
    apply Nat.le_of_not_gt
    intro l
    have ord := tailcmp (2*y-x) (3*y-2*x) l q (by omega) (by omega)
      (by unfold Wants at s; omega)
    exact no ⟨x,y,h,by omega,ord⟩
  have outside : ∀ z : Int, z%2=b%2 → b.natAbs < z.natAbs → L < t z := by
    intro z e m
    exact Nat.lt_of_not_ge fun h => by have := recb z (by omega) h; omega
  let a := if 0 ≤ b then i-8 else if i=0 then 8 else i+4
  have ha : a%4=i ∧ a.natAbs ≤ 8 ∧
      2*b.natAbs+5 ≤ (2*b-a).natAbs ∧ b.natAbs < (3*b-2*a).natAbs := by
    unfold a
    split
    · omega
    · split <;> omega
  have seen := close a b (.inl ⟨by omega,rfl⟩) (old _ _ ha.2.1 (by omega)) (by omega)
    (outside _ (by omega) ha.2.2.2)
  obtain ⟨v,hv,tv,mx⟩ := maxRankSet t inj (fun z => z%4=(i+2)%4) L
    ⟨2*b-a,by omega,seen⟩
  have big := mx (2*b-a) (by omega) seen
  have out : ∀ z : Int, z%4=(i+2)%4 → v.natAbs < z.natAbs → L < t z := by
    intro z e m
    exact Nat.lt_of_not_ge fun h => by have := mx z e h; omega
  have wi := close i v (.inr ⟨by omega,hv⟩) (old _ _ (by omega) (by omega)) tv
    (out _ (by omega) (by omega))
  have cb : t (2*b-a) < t b := by
    have ne : t (2*b-a) ≠ t b := fun e => by have := inj e; omega
    apply Nat.lt_of_not_ge
    intro ge
    exact no ⟨a,b,old _ _ ha.2.1 (by omega),by omega,
      by have := outside (3*b-2*a) (by omega) ha.2.2.2; omega⟩
  have bp : b%2 ≠ r := by
    intro e
    have := cmp b (2*b-a) (by omega) (by omega) tb seen e (by omega)
    omega
  have wb := cmp (2*v-i) b (by omega) (by omega) wi tb (by omega) bp
  have last := close (2*v-i) b (.inl ⟨by omega,rfl⟩) wb tb
    (outside _ (by omega) (by omega))
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (show v.natAbs < (2*b-(2*v-i)).natAbs by omega)
    (mx _ (by omega) last))

#print axioms obstruction
end Erdos195.Cross
