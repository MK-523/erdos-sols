import Bands
import BandKey
import Merge
import SignSplit

/-!
A one-sided permutation with both a lower and an upper bound
on the magnitude of every term relative to the step.
The second version also eliminates every odd step.
-/
namespace Erdos195.BandOrder
open Erdos195.ScaleOrder (mag mag_nonneg)
open Erdos195.Bands

theorem thin_break (w : Int → Nat) (a b c d : Int)
    (ne : a ≠ b) (ac : a+c=2*b) (bd : b+d=2*c)
    (ab : BandKey.rank w a < BandKey.rank w b)
    (bc : BandKey.rank w b < BandKey.rank w c)
    (cd : BandKey.rank w c < BandKey.rank w d)
    (f : Nat → Nat) (par : ∀ x, f x%2=x%2)
    (ha : w a=f (width a)) (hb : w b=f (width b))
    (hc : w c=f (width c)) (hd : w d=f (width d)) :
    Top a b c d < 13*mag (b-a) := by
  apply Int.lt_of_not_ge
  intro hi
  obtain ⟨u,v,e,h1,h2,h3,h4⟩ := thin ne ac bd hi
  have x := BandKey.mono w _ _ ab
  have y := BandKey.mono w _ _ bc
  have z := BandKey.mono w _ _ cd
  have E : f u%2 ≠ f v%2 := by rw [par,par]; exact e
  have A : w a=f u ∨ w a=f v := by rw [ha]; rcases h1 with r|r <;> rw [r] <;> simp
  have B : w b=f u ∨ w b=f v := by rw [hb]; rcases h2 with r|r <;> rw [r] <;> simp
  have C : w c=f u ∨ w c=f v := by rw [hc]; rcases h3 with r|r <;> rw [r] <;> simp
  have D : w d=f u ∨ w d=f v := by rw [hd]; rcases h4 with r|r <;> rw [r] <;> simp
  by_cases T : w a=w c
  · exact BandKey.triple w a b c ac ab bc (by omega) (by omega)
  by_cases U : w b=w d
  · exact BandKey.triple w b c d bd bc cd (by omega) (by omega)
  exact BandKey.obstruct w a b c d ac bd ab bc cd (by omega) (by omega) (by omega)

def Ratio (k a b c d : Int) : Prop :=
  Top a b c d < 13*mag (b-a) ∧ mag (b-a) < 5*mag a ∧
  mag (b-a) ≤ k*mag b ∧ mag (b-a) ≤ k*mag c ∧ mag (b-a) ≤ k*mag d

theorem simple (a b c d : Int) (ne : a ≠ b) (ac : a+c=2*b) (bd : b+d=2*c)
    (ab : BandKey.rank width a < BandKey.rank width b)
    (bc : BandKey.rank width b < BandKey.rank width c)
    (cd : BandKey.rank width c < BandKey.rank width d) : Ratio 13 a b c d := by
  have x := BandKey.mono width _ _ ab
  have y := BandKey.mono width _ _ bc
  have z := BandKey.mono width _ _ cd
  exact ⟨thin_break width a b c d ne ac bd ab bc cd id (fun _ => rfl) rfl rfl rfl rfl,
    starts ne ac bd y z,pair x,by rw [show b-a=c-b by omega]; exact pair y,
    by rw [show b-a=d-c by omega]; exact pair z⟩

set_option maxHeartbeats 2500000
noncomputable def boost (x : Int) : Nat := by
  classical
  exact if early x then width x else 37*width x

theorem limits (x : Int) : 6*mag x ≤ (width x : Int) ∧ (width x : Int) ≤ 72*mag x := by
  have := bounds _ (mag_nonneg x)
  have := mag_nonneg x
  unfold width
  omega

theorem enough (x : Int) : 2*x.natAbs ≤ boost x := by
  have := big x
  unfold boost
  split <;> omega

theorem priority : Priority (BandKey.rank boost) := by
  intro x y e
  obtain ⟨n,h,l⟩ := e
  apply BandKey.bands
  unfold boost
  rw [if_neg n,if_pos h]
  have := limits x
  have := limits y
  have ne : x ≠ 0 := by intro q; subst x; exact n (by unfold early; omega)
  unfold radius at l
  unfold mag at *
  omega

theorem wide {x y : Int} (l : boost x ≤ boost y) : mag (y-x) ≤ 445*mag y := by
  have := limits x
  have := limits y
  have m : mag (y-x) ≤ mag x + mag y := by unfold mag; omega
  unfold boost at l
  split at l <;> split at l <;> omega

theorem boost_start {a b c d : Int} (ne : a ≠ b) (ac : a+c = 2*b)
    (bd : b+d = 2*c) (even : (b-a)%2=0)
    (y : boost b ≤ boost c) (z : boost c ≤ boost d) : mag (b-a) < 5*mag a := by
  apply Int.lt_of_not_ge
  intro bad
  have p : (early b ↔ early c) ∧ (early c ↔ early d) := by
    unfold early mag at *
    omega
  unfold boost at y z
  apply Int.not_lt_of_ge bad
  by_cases e : early c
  · rw [if_pos (p.1.mpr e),if_pos e] at y
    rw [if_pos e,if_pos (p.2.mp e)] at z
    exact starts ne ac bd y z
  · rw [if_neg (mt p.1.mp e),if_neg e] at y
    rw [if_neg e,if_neg (mt p.2.mpr e)] at z
    exact starts ne ac bd (by omega) (by omega)

theorem even_gaps (a b c d : Int) (ne : a ≠ b) (ac : a+c=2*b) (bd : b+d=2*c)
    (ab : BandKey.rank boost a < BandKey.rank boost b)
    (bc : BandKey.rank boost b < BandKey.rank boost c)
    (cd : BandKey.rank boost c < BandKey.rank boost d) :
    (b-a)%2=0 ∧ Ratio 445 a b c d := by
  have e : (b-a)%2=0 := by
    by_cases e : (b-a)%2=1
    · exact (odd_avoidance _ priority a b c d ac bd e ab bc cd).elim
    omega
  have x := BandKey.mono boost _ _ ab
  have y := BandKey.mono boost _ _ bc
  have z := BandKey.mono boost _ _ cd
  refine ⟨e,?_,boost_start ne ac bd e y z,wide x,by rw [show b-a=c-b by omega]; exact wide y,
    by rw [show b-a=d-c by omega]; exact wide z⟩
  by_cases lo : Top a b c d < 13*mag (b-a)
  · exact lo
  have H : (early a ↔ early b) ∧ (early a ↔ early c) ∧ (early a ↔ early d) := by
    have s : (a<0 ↔ b<0) ∧ (a<0 ↔ c<0) ∧ (a<0 ↔ d<0) := by
      unfold Top mag at lo; omega
    unfold early
    omega
  by_cases g : early a
  · exact thin_break boost a b c d ne ac bd ab bc cd id (fun _ => rfl)
      (by unfold boost; rw [if_pos g]; rfl)
      (by unfold boost; rw [if_pos (H.1.mp g)]; rfl)
      (by unfold boost; rw [if_pos (H.2.1.mp g)]; rfl)
      (by unfold boost; rw [if_pos (H.2.2.mp g)]; rfl)
  · exact thin_break boost a b c d ne ac bd ab bc cd (fun x => 37*x) (by intro j; omega)
      (by unfold boost; rw [if_neg g])
      (by unfold boost; rw [if_neg (mt H.1.mpr g)])
      (by unfold boost; rw [if_neg (mt H.2.1.mpr g)])
      (by unfold boost; rw [if_neg (mt H.2.2.mpr g)])

def Realizes (P : Int → Int → Int → Int → Prop) : Prop :=
  ∃ f : Nat → Int, Function.Injective f ∧ (∀ x, ∃ i, f i = x) ∧
    ∀ i j k l, i < j → j < k → k < l → Merge.AP (f i) (f j) (f k) (f l) →
      P (f i) (f j) (f k) (f l)

theorem basic : Realizes (Ratio 13) := by
  obtain ⟨f,inj,onto,g⟩ := Merge.enumerate _ (BandKey.inj width big)
  exact ⟨f,inj,onto,fun i j k l u v w h =>
    simple _ _ _ _ h.1 h.2.1 h.2.2 (g _ _ u) (g _ _ v) (g _ _ w)⟩

theorem combined : Realizes (fun a b c d => (b-a)%2=0 ∧ Ratio 445 a b c d) := by
  obtain ⟨f,inj,onto,g⟩ := Merge.enumerate _ (BandKey.inj boost enough)
  exact ⟨f,inj,onto,fun i j k l u v w h =>
    even_gaps _ _ _ _ h.1 h.2.1 h.2.2 (g _ _ u) (g _ _ v) (g _ _ w)⟩


/-- The construction still has examples in both directions at every scale. -/
theorem survivors {s : Int} (h : ScaleOrder.Scale s) (a : Int) (sign : a=s ∨ a= -s) :
    ∀ w, (w=width ∨ w=boost) →
      BandKey.rank w a < BandKey.rank w (3*a) ∧
      BandKey.rank w (3*a) < BandKey.rank w (5*a) ∧
      BandKey.rank w (5*a) < BandKey.rank w (7*a) := by
  have := h.pos
  have z : mag a=s ∧ mag (3*a)=3*s ∧ mag (5*a)=5*s ∧ mag (7*a)=7*s := by
    unfold mag; omega
  have m : width a < width (3*a) ∧ width (3*a) < width (5*a) ∧
      width (5*a) < width (7*a) := by
    unfold width
    rw [z.1,z.2.1,z.2.2.1,z.2.2.2,here h (Int.le_refl s) (by omega),
        here h.next (Int.le_refl (3*s)) (by omega),
        here h.next (show 3*s ≤ 5*s by omega) (by omega),
        here h.next (show 3*s ≤ 7*s by omega) (by omega)]
    unfold label
    omega
  intro w r
  have p : w a < w (3*a) ∧ w (3*a) < w (5*a) ∧ w (5*a) < w (7*a) := by
    rcases r with rfl|rfl
    · exact m
    have q : (early a ↔ early (3*a)) ∧ (early a ↔ early (5*a)) ∧ (early a ↔ early (7*a)) := by
      unfold early; omega
    unfold boost
    by_cases g : early a
    · rw [if_pos g, if_pos (q.1.mp g), if_pos (q.2.1.mp g), if_pos (q.2.2.mp g)]
      exact m
    · rw [if_neg g, if_neg (mt q.1.mpr g), if_neg (mt q.2.1.mpr g), if_neg (mt q.2.2.mpr g)]
      omega
  exact ⟨BandKey.bands _ _ _ p.1,BandKey.bands _ _ _ p.2.1,BandKey.bands _ _ _ p.2.2⟩

#print axioms survivors
#print axioms basic
#print axioms combined
end Erdos195.BandOrder
