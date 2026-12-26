import ThinOrder

namespace Erdos195.Orbit
set_option maxHeartbeats 3000000

def Run (t : Int → Nat) (a h : Int) :=
  t a < t (a+h) ∧ t (a+h) < t (a+2*h) ∧ t (a+2*h) < t (a+3*h)

structure Rule (t : Int → Nat) (idx : Int → Nat) (R : Nat → Nat) : Prop where
  high : ∀ i, i < R (i+1)
  upper : ∀ x : Int, x.natAbs ≤ R (idx x + 1)
  lower : ∀ (x : Int) i, x.natAbs ≤ 8*R i → idx x ≤ i
  earlier : ∀ x y, idx x < idx y → t x < t y
  prefer : ∀ x y i, idx x = i → idx y = i → x%2 = (i:Int)%2 → y%2 ≠ x%2 → t x < t y
  growth : ∀ i j, i ≤ j → R i ≤ R j

theorem firstExit {t idx R} (r : Rule t idx R) (a u : Int) (hu : u%2=1)
    (i : Nat) (hb : idx (a+u) ≤ i) :
    ∃ j : Nat, let h := u*3^j
      h%2=1 ∧ idx (a+h) ≤ i ∧ i < idx (a+3*h) := by
  let C := R (i+1)
  suffices s : ∀ (x : Int) (n : Nat), x%2=1 → idx (a+x) ≤ i →
      C+a.natAbs ≤ x.natAbs+n →
      ∃ j : Nat, let h := x*3^j
        h%2=1 ∧ idx (a+h) ≤ i ∧ i < idx (a+3*h) from
    s u (C+a.natAbs) hu hb (by omega)
  intro x n
  induction n generalizing x with
  | zero =>
    intro p e h
    refine ⟨0,?_⟩
    simp only [Int.pow_zero, Int.mul_one]
    refine ⟨p,e,?_⟩
    apply Nat.lt_of_not_ge
    intro f
    have cap : (a+3*x).natAbs ≤ C :=
      Nat.le_trans (r.upper _) (r.growth _ _ (by omega))
    omega
  | succ n ih =>
    intro p e h
    by_cases y : i < idx (a+3*x)
    · exact ⟨0,by simpa using And.intro p (And.intro e y)⟩
    obtain ⟨j,q⟩ := ih (3*x) (by omega) (by omega) (by omega)
    refine ⟨j+1,?_⟩
    rw [Int.pow_succ,show x*(3^j*3)=3*x*3^j by ac_rfl]
    exact q

theorem forced {t idx R} (r : Rule t idx R) (a u : Int) (hu : u%2=1) (B : Nat) :
    ∃ j : Nat, B < (u*3^j).natAbs ∧ Run t a (u*3^j) := by
  let i := 2*(idx a + idx (a+u) + B + a.natAbs + 2) + 1 - a.natAbs%2
  have p : idx a < i ∧ idx (a+u) ≤ i ∧ B + a.natAbs + 1 ≤ i ∧
      a%2 ≠ (i:Int)%2 := by unfold i; omega
  have big : B + a.natAbs < R i := by
    have q := r.high (i-1)
    rw [show i-1+1=i by omega] at q
    omega
  obtain ⟨j,z⟩ := firstExit r a u hu i p.2.1
  let h := u*3^j
  have y : h%2=1 ∧ idx (a+h) ≤ i ∧ i < idx (a+3*h) := z
  have high : 8*R i < (a+3*h).natAbs := by
    exact Nat.lt_of_not_ge (fun e => by have := r.lower _ i e; omega)
  have b : idx (a+h) = i := by
    by_cases e : idx (a+h) < i
    · have n : (a+h).natAbs ≤ R i := Nat.le_trans (r.upper _) (r.growth _ _ e)
      omega
    · omega
  have x := r.upper (a+h)
  rw [b] at x
  have t1 := r.growth i (i+1) (by omega)
  have k : idx (a+3*h) = i+1 := by
    have := r.lower (a+3*h) (i+1) (by omega)
    omega
  have l : idx (a+2*h) = i ∨ idx (a+2*h) = i+1 := by
    have := r.lower (a+2*h) (i+1) (by omega)
    by_cases e : idx (a+2*h) < i
    · have n : (a+2*h).natAbs ≤ R i := Nat.le_trans (r.upper _) (r.growth _ _ e)
      omega
    · omega
  refine ⟨j,show B < h.natAbs by omega,?_⟩
  change Run t a h
  refine ⟨r.earlier _ _ (by omega),?_⟩
  rcases l with e|e
  · exact ⟨r.prefer _ _ _ b e (by omega) (by omega), r.earlier _ _ (by omega)⟩
  · exact ⟨r.earlier _ _ (by omega),r.prefer _ _ _ e k (by omega) (by omega)⟩

theorem applies {F H : Nat → Nat} (s : Thin.Chain F H) :
    Rule (BandKey.rank s.w) s.idx s.cap := by
  constructor
  · intro i
    have := s.high i
    have := s.span i
    omega
  · intro x
    exact s.out (s.mem x)
  · intro x i p
    have := s.span i
    exact s.earlier (s.inn (by omega))
  · intro x y e
    apply Nat.lt_of_not_ge
    intro p
    have ne : BandKey.rank s.w x ≠ BandKey.rank s.w y :=
      fun eq => by have := BandKey.inj _ s.big eq; subst y; omega
    have := s.ord (x:=y) (y:=x) (by omega)
    omega
  · intro x y i hx hy a b
    have p := s.span i
    unfold BandKey.rank Thin.Chain.w
    rw [hx,hy]
    apply Nat.add_lt_add_left
    let W := 2*s.cap (i+1)+i%2
    have mod : W%2=i%2 := by unfold W; omega
    change BandKey.key (W%2) W x < BandKey.key (W%2) W y
    rw [mod]
    have pos : 0 < W := by unfold W; omega
    generalize eq : W=n
    rw [eq] at pos
    cases n with
    | zero => omega
    | succ n =>
      rw [BandKey.key,BandKey.key]
      have := BandKey.below (i%2) n (x/2)
      split <;> split <;> omega
  · exact fun _ _ e => s.capMono e

theorem survivors {F H : Nat → Nat} (s : Thin.Chain F H) (a u : Int) (hu : u%2=1)
    (B : Nat) : ∃ j : Nat, B < (u*3^j).natAbs ∧ Run (BandKey.rank s.w) a (u*3^j) :=
  forced (applies s) a u hu B

#print axioms forced
#print axioms survivors
end Erdos195.Orbit
