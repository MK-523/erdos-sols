import Std

/-! Obstruction to appending a common binary order at every finite prefix.
Only the root and one child of the proposed order are inspected. -/
namespace Erdos195.Record
set_option maxHeartbeats 3000000

def Peak (t : Int → Nat) (b : Int) :=
  ∀ y, y%2=b%2 → t y ≤ t b → y.natAbs ≤ b.natAbs

def Early (t : Int → Nat) (b : Int) :=
  ∀ u v : Int, u.natAbs ≤ 8 → b.natAbs ≤ v.natAbs → t u < t v

def Wants (b i x y : Int) :=
  (x%2 ≠ b%2 ∧ y%2 = b%2) ∨
  (x%4 = i ∧ y%4 = (i+2)%4)

def Leak (t : Int → Nat) (b i : Int) :=
  ∃ x y, Wants b i x y ∧ t x < t y ∧ t y ≤ t b ∧
    t b < t (2*y-x) ∧ t b < t (3*y-2*x)

theorem maxRankSet (t : Int → Nat) (inj : Function.Injective t)
    (P : Int → Prop) (n : Nat) (nz : ∃ v, P v ∧ t v ≤ n) :
    ∃ v, P v ∧ t v ≤ n ∧ ∀ w, P w → t w ≤ n → w.natAbs ≤ v.natAbs := by
  induction n with
  | zero =>
    obtain ⟨v,p,h⟩ := nz
    refine ⟨v,p,h,?_⟩
    intro w _ a
    have : w = v := inj (by omega)
    omega
  | succ n ih =>
    by_cases ex : ∃ v, P v ∧ t v ≤ n
    · obtain ⟨v,p,h,m⟩ := ih ex
      by_cases big : ∃ w, P w ∧ t w = n+1 ∧ v.natAbs < w.natAbs
      · obtain ⟨w,pw,a,k⟩ := big
        refine ⟨w,pw,by omega,?_⟩
        intro z pz b
        by_cases c : t z ≤ n
        · have := m z pz c
          omega
        · have : z=w := inj (by omega)
          omega
      · refine ⟨v,p,by omega,?_⟩
        intro w pw a
        by_cases c : t w ≤ n
        · exact m w pw c
        · exact Nat.le_of_not_gt (fun h => big ⟨w,pw,by omega,h⟩)
    · obtain ⟨v,p,h⟩ := nz
      refine ⟨v,p,h,?_⟩
      intro w pw a
      have x : ¬ t v ≤ n := fun e => ex ⟨v,p,e⟩
      have y : ¬ t w ≤ n := fun e => ex ⟨w,pw,e⟩
      have : w=v := inj (by omega)
      omega

theorem escape {t : Int → Nat} {b i : Int} (inj : Function.Injective t)
    (recb : Peak t b) (old : Early t b) (size : 9 ≤ b.natAbs)
    (bit : 0 ≤ i ∧ i < 4 ∧ i%2 ≠ b%2) : Leak t b i := by
  apply Classical.byContradiction
  intro no
  have close : ∀ x y, Wants b i x y → t x < t y → t y ≤ t b →
      t b < t (3*y-2*x) → t (2*y-x) ≤ t b := by
    intro x y s h k q
    exact Nat.le_of_not_gt (fun l => no ⟨x,y,s,h,k,l,q⟩)
  have outside : ∀ z : Int, z%2=b%2 → b.natAbs < z.natAbs → t b < t z := by
    intro z e m
    exact Nat.lt_of_not_ge fun h => by have := recb z e h; omega
  let a := if 0 ≤ b then i-8 else if i=0 then 8 else i+4
  have ha : a%4=i ∧ a.natAbs ≤ 8 ∧
      2*b.natAbs+5 ≤ (2*b-a).natAbs ∧ b.natAbs < (3*b-2*a).natAbs := by
    unfold a
    split
    · omega
    · split <;> omega
  have seen := close a b (.inl ⟨by omega,rfl⟩) (old _ _ ha.2.1 (by omega)) (by omega)
    (outside _ (by omega) ha.2.2.2)
  obtain ⟨v,hv,tv,mx⟩ := maxRankSet t inj (fun z => z%4=(i+2)%4) (t b)
    ⟨2*b-a,by omega,seen⟩
  have big := mx (2*b-a) (by omega) seen
  have out : ∀ z : Int, z%4=(i+2)%4 → v.natAbs < z.natAbs → t b < t z := by
    intro z e m
    exact Nat.lt_of_not_ge fun h => by have := mx z e h; omega
  have wi := close i v (.inr ⟨by omega,hv⟩) (old _ _ (by omega) (by omega)) tv
    (out _ (by omega) (by omega))
  have wb : t (2*v-i) < t b := by
    have ne : t (2*v-i) ≠ t b := fun e => by have := inj e; omega
    omega
  have last := close (2*v-i) b (.inl ⟨by omega,rfl⟩) wb (by omega)
    (outside _ (by omega) (by omega))
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (show v.natAbs < (2*b-(2*v-i)).natAbs by omega)
    (mx _ (by omega) last))

theorem frequent (t : Int → Nat) (inj : Function.Injective t)
    (r : Int) (bit : 0 ≤ r ∧ r ≤ 1) (M : Nat) :
    ∃ b : Int, M ≤ b.natAbs ∧ b%2=r ∧ Peak t b ∧
      ∀ i : Int, 0 ≤ i → i < 4 → i%2 ≠ r → Leak t b i := by
  have bounded : ∀ k : Nat, ∃ L : Nat, ∀ u : Int, u.natAbs ≤ k → t u ≤ L := by
    intro k
    induction k with
    | zero =>
      refine ⟨t 0,?_⟩
      intro u h
      have : u=0 := by omega
      subst u
      omega
    | succ k ih =>
      obtain ⟨L,h⟩ := ih
      refine ⟨L + t (k+1:Int) + t (-(k+1:Int)),?_⟩
      intro u hu
      by_cases m : u.natAbs ≤ k
      · have := h u m
        omega
      · rcases show u=(k+1:Int) ∨ u= -(k+1:Int) by omega with eq|eq <;> rw [eq] <;> omega
  obtain ⟨L,hL⟩ := bounded 8
  obtain ⟨x,_,_,hx⟩ := maxRankSet t inj (fun _ => True) L ⟨0,trivial,hL 0 (by decide)⟩
  let y : Int := 2*(M+x.natAbs+10:Int)+r
  obtain ⟨b,e,k,h⟩ := maxRankSet t inj (fun z => z%2=r) (t y) ⟨y,by unfold y; omega,by omega⟩
  have m := h y (by unfold y; omega) (Nat.le_refl _)
  have u : M ≤ b.natAbs ∧ 9 ≤ b.natAbs ∧ x.natAbs < b.natAbs := by
    unfold y at m
    omega
  have recb : Peak t b := by
    intro z p q
    exact h z (by omega) (by omega)
  have old : Early t b := by
    intro z w hz hw
    have := hL z hz
    by_cases wL : t w ≤ L
    · have := hx w trivial wL
      omega
    · omega
  exact ⟨b,u.1,e,recb,fun i _ _ _ => escape inj recb old u.2.1 (by omega)⟩

#print axioms escape
#print axioms frequent
end Erdos195.Record
