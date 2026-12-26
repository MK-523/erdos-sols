import BandKey
import Merge

/-! All prescribed bounds on the step as a function of the first term
can be defeated simultaneously, with no ordered progression of length five. -/
namespace Erdos195.Shell
set_option maxHeartbeats 2000000

def major (H : Nat → Nat) : Nat → Nat
  | 0 => H 0
  | n+1 => max (H (n+1)) (major H n)

theorem majorizes (H : Nat → Nat) {i n : Nat} (h : i ≤ n) : H i ≤ major H n := by
  induction n with
  | zero => have : i=0 := by omega
            simp [this,major]
  | succ n ih =>
    rw [major]
    by_cases e : i=n+1
    · subst i; omega
    · have := ih (by omega)
      omega

def edge (H : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 7 * edge H k + 3 * major H (edge H k) + 1

theorem step (H : Nat → Nat) (k : Nat) : edge H k < edge H (k+1) := by
  rw [edge]
  omega

theorem grows (H : Nat → Nat) {i j : Nat} (h : i ≤ j) : edge H i ≤ edge H j := by
  induction j with
  | zero => have : i=0 := by omega
            rw [this]; exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e]; exact Nat.le_refl _
    · have := ih (by omega)
      have := step H j
      omega

def level (H : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 =>
    let k := level H m
    if m+1 < edge H (k+1) then k else k+1

theorem bounds (H : Nat → Nat) (m : Nat) :
    edge H (level H m) ≤ m ∧ m < edge H (level H m + 1) := by
  induction m with
  | zero => exact ⟨Nat.le_refl _,step H 0⟩
  | succ m ih =>
    have := step H (level H m+1)
    simp only [level]
    split <;> omega

def weight (H : Nat → Nat) (k : Nat) := 2*edge H (k+1) + k%2
def w (H : Nat → Nat) (x : Int) := weight H (level H x.natAbs)

theorem enough (H : Nat → Nat) (x : Int) : 2*x.natAbs ≤ w H x := by
  have := bounds H x.natAbs
  unfold w weight
  omega

theorem ordered {H : Nat → Nat} {x y : Int}
    (h : BandKey.rank (w H) x < BandKey.rank (w H) y) :
    level H x.natAbs ≤ level H y.natAbs := by
  have m := BandKey.mono _ _ _ h
  unfold w weight at m
  apply Nat.le_of_not_gt
  intro rev
  have := step H (level H y.natAbs+1)
  have := grows H (i:=level H y.natAbs+1+1) (j:=level H x.natAbs+1) (by omega)
  omega

theorem straddle {H : Nat → Nat} {a b c d : Int}
    (ac : a+c=2*b) (bd : b+d=2*c)
    (ab : BandKey.rank (w H) a < BandKey.rank (w H) b)
    (bc : BandKey.rank (w H) b < BandKey.rank (w H) c)
    (cd : BandKey.rank (w H) c < BandKey.rank (w H) d) :
    level H a.natAbs + 2 ≤ level H d.natAbs := by
  have x := ordered ab
  have y := ordered bc
  have z := ordered cd
  apply Nat.le_of_not_gt
  intro small
  have f : level H a.natAbs = level H b.natAbs := by
    apply Classical.byContradiction
    intro ne
    apply BandKey.triple _ _ _ _ bd bc cd <;> unfold w
    · rw [show level H b.natAbs = level H c.natAbs by omega]
    · rw [show level H c.natAbs = level H d.natAbs by omega]
  have g : level H c.natAbs = level H d.natAbs := by
    apply Classical.byContradiction
    intro ne
    apply BandKey.triple _ _ _ _ ac ab bc <;> unfold w
    · rw [f]
    · rw [show level H b.natAbs = level H c.natAbs by omega]
  apply BandKey.obstruct _ _ _ _ _ ac bd ab bc cd
  · unfold w; rw [f]
  · unfold w; rw [g]
  · by_cases e : level H b.natAbs=level H c.natAbs
    · left; unfold w; rw [e]
    · right; unfold w weight; omega

theorem large {H : Nat → Nat} {a b c d : Int}
    (ac : a+c=2*b) (bd : b+d=2*c)
    (ab : BandKey.rank (w H) a < BandKey.rank (w H) b)
    (bc : BandKey.rank (w H) b < BandKey.rank (w H) c)
    (cd : BandKey.rank (w H) c < BandKey.rank (w H) d) :
    H a.natAbs + 2*a.natAbs < (b-a).natAbs := by
  have u := grows H (straddle ac bd ab bc cd)
  have v := bounds H d.natAbs
  have j := bounds H a.natAbs
  have r := majorizes H (Nat.le_of_lt j.2)
  rw [show level H a.natAbs + 2 = (level H a.natAbs + 1) + 1 by omega, edge] at u
  omega

def FiveFree (f : Nat → Int) : Prop :=
  ∀ i j k l m, i < j → j < k → k < l → l < m →
    Merge.AP (f i) (f j) (f k) (f l) →
    ¬Merge.AP (f j) (f k) (f l) (f m)

theorem arbitrary (H : Nat → Nat) :
    ∃ f : Nat → Int, Function.Injective f ∧ (∀ x, ∃ i, f i = x) ∧ FiveFree f ∧
      ∀ i j k l, i < j → j < k → k < l → Merge.AP (f i) (f j) (f k) (f l) →
        H (f i).natAbs + 2*(f i).natAbs < (f j-f i).natAbs := by
  obtain ⟨f,inj,onto,g⟩ := Merge.enumerate _ (BandKey.inj (w H) (enough H))
  refine ⟨f,inj,onto,?_,fun i j k l u v w h =>
    large h.2.1 h.2.2 (g _ _ u) (g _ _ v) (g _ _ w)⟩
  intro i j k l m u v w y h e
  have p := large h.2.1 h.2.2 (g _ _ u) (g _ _ v) (g _ _ w)
  have q := large e.2.1 e.2.2 (g _ _ v) (g _ _ w) (g _ _ y)
  have r := h.2.1
  omega

#print axioms arbitrary

theorem locate (H : Nat → Nat) {m k : Nat} (lo : edge H k ≤ m)
    (hi : m < edge H (k+1)) : level H m = k := by
  have p := bounds H m
  by_cases e : k < level H m
  · have := grows H (i:=k+1) (j:=level H m) (by omega)
    omega
  by_cases f : level H m < k
  · have := grows H (i:=level H m+1) (j:=k) (by omega)
    omega
  omega

theorem forcedOrder {H : Nat → Nat} {x y : Int}
    (h : level H x.natAbs < level H y.natAbs) :
    BandKey.rank (w H) x < BandKey.rank (w H) y := by
  apply BandKey.bands
  have := step H (level H x.natAbs+1)
  have := grows H (i:=level H x.natAbs+1+1) (j:=level H y.natAbs+1) (by omega)
  unfold w weight
  omega

theorem adjacent (H : Nat → Nat) (x y : Int) (k : Nat)
    (lx : level H x.natAbs = k) (ly : level H y.natAbs = k)
    (px : x%2 = (k:Int)%2) (py : y%2 ≠ x%2) :
    BandKey.rank (w H) x < BandKey.rank (w H) y := by
  have p := step H k
  unfold BandKey.rank w
  rw [lx,ly]
  apply Nat.add_lt_add_left
  have mod : (weight H k % 2 : Nat) = k%2 := by unfold weight; omega
  rw [mod]
  have pos : 0 < weight H k := by unfold weight; omega
  generalize weight H k = n at *
  cases n with
  | zero => omega
  | succ n =>
    rw [BandKey.key,BandKey.key]
    have := BandKey.below (k%2) n (x/2)
    split <;> split <;> omega

def Visit (H : Nat → Nat) (a h : Int) : Prop :=
  let t := BandKey.rank (w H)
  t a < t (a+h) ∧ t (a+h) < t (a+2*h) ∧ t (a+2*h) < t (a+3*h)

theorem sample (H : Nat → Nat) (k : Nat) (a h : Int)
    (ua : a.natAbs < edge H k) (size : 60*(a.natAbs+2) ≤ edge H (k+1))
    (scale : 3*edge H (k+1) ≤ 8*h.natAbs ∧ 8*h.natAbs ≤ 3*edge H (k+1)+16)
    (parity : a%2 ≠ (k:Int)%2) (odd : h%2=1) : Visit H a h := by
  have grow : 7*edge H k < edge H (k+1) := by rw [edge]; omega
  have lb := locate H (m:=(a+h).natAbs) (k:=k) (by omega) (by omega)
  have lc := locate H (m:=(a+2*h).natAbs) (k:=k) (by omega) (by omega)
  have la : level H a.natAbs < k := by
    apply Nat.lt_of_not_ge
    intro e
    have := grows H e
    have := bounds H a.natAbs
    omega
  have ld : k < level H (a+3*h).natAbs := by
    apply Nat.lt_of_not_ge
    intro e
    have := grows H (i:=level H (a+3*h).natAbs+1) (j:=k+1) (by omega)
    have := bounds H (a+3*h).natAbs
    omega
  exact ⟨forcedOrder (by omega),adjacent H _ _ k lb lc (by omega) (by omega),
    forcedOrder (by omega)⟩

theorem survivors (H : Nat → Nat) (a : Int) (M : Nat) :
    ∃ h : Int, (M:Int) < h ∧ Visit H a h ∧ Visit H a (-h) := by
  have ge : ∀ k : Nat, k ≤ edge H k := by
    intro k
    induction k with
    | zero => omega
    | succ k ih => have := step H k; omega
  let k := 60*(a.natAbs+M+2)+1-a.natAbs%2
  have p := ge k
  have q := step H k
  have odd : a%2 ≠ (k:Int)%2 := by unfold k; omega
  have big : a.natAbs < edge H k ∧ 60*(a.natAbs+2) ≤ edge H (k+1) ∧
      60*(M+2) ≤ edge H (k+1) := by unfold k at *; omega
  let h := 2*((3*(edge H (k+1):Int)+7)/16)+1
  refine ⟨h,by unfold h; omega,?_,?_⟩
  · exact sample H k a h big.1 big.2.1 (by unfold h; omega) odd (by unfold h; omega)
  · exact sample H k a (-h) big.1 big.2.1 (by unfold h; omega) odd (by unfold h; omega)

#print axioms survivors

def Diverges (g : Nat → Nat) : Prop :=
  ∀ k, ∃ L, ∀ N, L ≤ N → k ≤ g N

def InBox (f : Nat → Int) (N : Nat) (a b : Int) : Prop :=
  ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ f i = a ∧ f j = b ∧
    Merge.AP a b (f k) (f l) ∧ a.natAbs ≤ N ∧ b.natAbs ≤ N ∧
      (f k).natAbs ≤ N ∧ (f l).natAbs ≤ N

theorem smallStarts (H g : Nat → Nat) (grow : Diverges g) :
    ∃ f : Nat → Int, Function.Injective f ∧ (∀ x, ∃ i, f i = x) ∧ FiveFree f ∧
      ∀ N a b, InBox f N a b → a.natAbs < g N ∧ H a.natAbs + 2*a.natAbs < (b-a).natAbs := by
  let L := fun k => Classical.choose (grow (k+1))
  obtain ⟨f,inj,onto,five,h⟩ := arbitrary (fun k => H k + L k)
  refine ⟨f,inj,onto,five,?_⟩
  rintro N a b ⟨i,j,k,l,u,v,w,rfl,rfl,p,A,B,C,D⟩
  have r := h i j k l u v w p
  have bnd : L (f i).natAbs ≤ N := by omega
  exact ⟨Classical.choose_spec (grow ((f i).natAbs+1)) N bnd, by omega⟩

#print axioms smallStarts
end Erdos195.Shell
#check List.Nodup.subperm
#check List.Subperm.length_le
#check List.Nodup.map_on
#check List.length_product
#check List.mem_product
#check List.Nodup.map
#check List.Nodup.subperm_of_subset
#check List.subperm_of_subset

