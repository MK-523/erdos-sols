import Std

/-!
Three successive blocks in a single residue class. In normalized coordinates
z on the affine progression z ↦ x₀ + q z (q of either sign), use the first
point on the initial side of the cut as z = 0. The first block covers
[0,n), the next covers [-n-5,-1], and the third covers [n,2n+5].
The main result arbitrary_first uses only the order of the windows, distinct
ranks in the first window and one parity split in each later window.
-/
namespace Erdos195.ThreeBlocks

def Witness (t : Int → Nat) : Prop :=
  ∃ a b c d : Int, a ≠ b ∧ a+c = 2*b ∧ b+d = 2*c ∧
    t a < t b ∧ t b < t c ∧ t c < t d

def Before (t : Int → Nat) (p q : Int → Prop) : Prop :=
  ∀ x y, p x → q y → t x < t y

/-- The parity bit used at the selected node of a block. -/
def Prefers (t : Int → Nat) (p : Int → Prop) (bit : Int) : Prop :=
  0 ≤ bit ∧ bit ≤ 1 ∧
    ∀ x y, p x → p y → x % 2 = bit → y % 2 ≠ bit → t x < t y

def A (n x : Int) : Prop := 0 ≤ x ∧ x < n
def B (n x : Int) : Prop := -n-5 ≤ x ∧ x < 0
def C (n x : Int) : Prop := n ≤ x ∧ x ≤ 2*n+5

theorem matched {t : Int → Nat} {p q : Int → Prop} {bit : Int}
    (h : Before t p q) (u : Prefers t p bit) (v : Prefers t q bit)
    (b s : Int) (odd : s % 2 = 1) (diff : b % 2 ≠ bit)
    (pa : p (b-s)) (pb : p b) (qc : q (b+s)) (qd : q (b+2*s)) :
    Witness t := by
  obtain ⟨h0,h1,up⟩ := u
  have e : (b-s)%2=bit ∧ (b+s)%2=bit ∧ (b+2*s)%2 ≠ bit := by omega
  exact ⟨b-s,b,b+s,b+2*s,by omega,by omega,by omega,
    up _ _ pa pb e.1 diff,h _ _ pb qc,v.2.2 _ _ qc qd e.2.1 e.2.2⟩

theorem firstSecond {t : Int → Nat} {n bit : Int} (hn : n ≥ 5)
    (h : Before t (A n) (B n)) (u : Prefers t (A n) bit)
    (v : Prefers t (B n) bit) : Witness t := by
  have he := u.1
  have hf := u.2.1
  apply matched h u v (1-bit) (-3) <;> (try simp only [A,B]) <;> omega

theorem firstThird {t : Int → Nat} {n bit : Int} (hn : n ≥ 5)
    (h : Before t (A n) (C n)) (u : Prefers t (A n) bit)
    (v : Prefers t (C n) bit) : Witness t := by
  by_cases e : (n-1)%2=bit
  · apply matched h u v (n-2) 3 <;> (try simp only [A,C]) <;> omega
  · apply matched h u v (n-1) 3 <;> (try simp only [A,C]) <;> omega

theorem secondThird {t : Int → Nat} {n bit : Int} (hn : n ≥ 5)
    (h : Before t (B n) (C n)) (u : Prefers t (B n) bit)
    (v : Prefers t (C n) bit) : Witness t := by
  have he := u.1
  have hf := u.2.1
  apply matched h u v (-1-bit) (n+3-n%2) <;> (try simp only [B,C]) <;> omega

theorem three_blocks (t : Int → Nat) (n : Int) (hn : n ≥ 5)
    (ab : Before t (A n) (B n)) (bc : Before t (B n) (C n))
    (pa : ∃ i, Prefers t (A n) i) (pb : ∃ j, Prefers t (B n) j)
    (pc : ∃ k, Prefers t (C n) k) : Witness t := by
  obtain ⟨i,ia⟩ := pa
  obtain ⟨j,jb⟩ := pb
  obtain ⟨k,kc⟩ := pc
  by_cases e : i = j
  · exact firstSecond hn ab ia (e.symm ▸ jb)
  by_cases f : j = k
  · exact secondThird hn bc jb (f.symm ▸ kc)
  have g : i = k := by
    have := ia.1
    have := ia.2.1
    have := jb.1
    have := jb.2.1
    have := kc.1
    have := kc.2.1
    omega
  have ac : Before t (A n) (C n) := by
    intro x y ha hc
    have m : B n (-1) := by unfold B; omega
    exact Nat.lt_trans (ab _ _ ha m) (bc _ _ m hc)
  exact firstThird hn ac ia (g.symm ▸ kc)

/-- Choose an odd step just large enough to span half the first window.
    With opposite preferences in the later windows, both orientations
    of the same pair in the first window have ordered continuations. -/
theorem opposite {t : Int → Nat} {n i j : Int} (hn : n ≥ 5)
    (ab : Before t (A n) (B n)) (ac : Before t (A n) (C n))
    (inj : ∀ x y, A n x → A n y → t x = t y → x = y)
    (pb : Prefers t (B n) i) (pc : Prefers t (C n) j) (ne : i ≠ j) :
    Witness t := by
  have i0 := pb.1
  have i1 := pb.2.1
  have j0 := pc.1
  have j1 := pc.2.1
  let s := 2*((n+1)/4)+1
  have bounds : n ≤ 2*s ∧ 2*s ≤ n+3 := by unfold s; omega
  have hs : s % 2 = 1 := by unfold s; omega
  have h0 : A n j := by unfold A; omega
  have h1 : A n (j+s) := by unfold A; omega
  rcases Nat.lt_trichotomy (t (j+s)) (t j) with h | h | h
  · have hb : B n (j-s) := by unfold B; omega
    have hd : B n (j-2*s) := by unfold B; omega
    exact ⟨j+s,j,j-s,j-2*s,by omega,by omega,by omega,h,ab _ _ h0 hb,
      pb.2.2 _ _ hb hd (by omega) (by omega)⟩
  · have := inj _ _ h1 h0 h
    omega
  · have hc : C n (j+2*s) := by unfold C; omega
    have hd : C n (j+3*s) := by unfold C; omega
    exact ⟨j,j+s,j+2*s,j+3*s,by omega,by omega,by omega,h,ac _ _ h1 hc,
      pc.2.2 _ _ hc hd (by omega) (by omega)⟩

/-- The first block may be ordered arbitrarily. -/
theorem arbitrary_first (t : Int → Nat) (n : Int) (hn : n ≥ 5)
    (ab : Before t (A n) (B n)) (bc : Before t (B n) (C n))
    (inj : ∀ x y, A n x → A n y → t x = t y → x = y)
    (pb : ∃ i, Prefers t (B n) i)
    (pc : ∃ j, Prefers t (C n) j) : Witness t := by
  obtain ⟨i,ib⟩ := pb
  obtain ⟨j,jc⟩ := pc
  by_cases e : i = j
  · exact secondThird hn bc ib (e.symm ▸ jc)
  have ac : Before t (A n) (C n) := by
    intro x y ha hc
    have m : B n (-1) := by unfold B; omega
    exact Nat.lt_trans (ab _ _ ha m) (bc _ _ m hc)
  exact opposite hn ab ac inj ib jc e

theorem affine (t : Int → Nat) (x q : Int) (hq : q ≠ 0)
    (h : Witness (fun z => t (x+q*z))) : Witness t := by
  obtain ⟨a,b,c,d,ne,ac,bd,ab,bc,cd⟩ := h
  have eq (a b c : Int) (habc : a+c = 2*b) :
      x+q*a+(x+q*c)=2*(x+q*b) := by
    have e : q*a+q*c=2*(q*b) := by
      rw [← Int.mul_add,habc,Int.mul_left_comm q 2 b]
    omega
  refine ⟨x+q*a,x+q*b,x+q*c,x+q*d,?_,eq _ _ _ ac,eq _ _ _ bd,ab,bc,cd⟩
  intro e
  exact ne (Int.eq_of_mul_eq_mul_left hq (by omega))

#print axioms three_blocks
#print axioms arbitrary_first
#print axioms affine
/-!
It is enough to forbid a few ordered triples in each of the *later*
windows. Write u x = t (-1-x), v x = t (6+x). Use [0,19] on the left and [0,20] on the right.
The two windows have independent orders, with no parity assumption.
-/

def Distinct (t : Int → Nat) : Prop := ∀ x y, t x = t y → x = y

def SmallTripleFree (m : Int) (t : Int → Nat) : Prop :=
  ∀ x d : Int, 0 ≤ x → x+2*d ≤ m → (d=1 ∨ d=2 ∨ d=3 ∨ d=6 ∨ d=9) →
    ¬ (t x < t (x+d) ∧ t (x+d) < t (x+2*d)) ∧
    ¬ (t x > t (x+d) ∧ t (x+d) > t (x+2*d))

theorem different {t : Int → Nat} (inj : Distinct t) (x y : Int)
    (h : x ≠ y) : t x ≠ t y := fun e => h (inj _ _ e)

def Bent (a b c : Nat) : Prop :=
  (a < b ↔ c < b) ∧ (b < a ↔ b < c)

theorem bent_of_free {m : Int} {t : Int → Nat} (inj : Distinct t) (free : SmallTripleFree m t)
    (x d : Int) (h : 0 ≤ x) (he : x+2*d ≤ m) (hd : d=1 ∨ d=2 ∨ d=3 ∨ d=6 ∨ d=9) :
    Bent (t x) (t (x+d)) (t (x+2*d)) := by
  have d0 := different inj x (x+d) (by omega)
  have d1 := different inj (x+d) (x+2*d) (by omega)
  have := free x d h he hd
  unfold Bent
  omega

theorem seven (a b c d e g : Nat) (ab : a ≠ b) (ad : a ≠ d)
    (h0 : Bent a b c) (h1 : Bent b c d) (h2 : Bent c d e)
    (h3 : Bent a d g) (h4 : Bent a c e) (h5 : Bent c e g) :
    a < b ↔ a < d := by
  constructor
  · intro ha
    rcases Nat.lt_or_gt_of_ne ad with h|h
    · exact h
    have cd := h1.2.mp (h0.1.mp ha)
    have ed := h2.1.mp cd
    have dg := h3.2.mp h
    have ce := h4.2.mp (Nat.lt_trans cd h)
    have ge := h5.1.mp ce
    exact False.elim (Nat.lt_asymm ge (Nat.lt_trans ed dg))
  · intro ha
    rcases Nat.lt_or_gt_of_ne ab with h|h
    · exact h
    have dc := h1.1.mp (h0.2.mp h)
    have de := h2.2.mp dc
    have gd := h3.1.mp ha
    have ec := h4.1.mp (Nat.lt_trans ha dc)
    have eg := h5.2.mp ec
    exact False.elim (Nat.lt_asymm eg (Nat.lt_trans gd de))

/-- In seven equally spaced positions the comparisons of positions 0
    with positions 1 and 3 agree. We use only steps s, 2s, 3s. -/
theorem times_three {m : Int} {t : Int → Nat} (inj : Distinct t) (free : SmallTripleFree m t)
    (x s : Int) (h : 0 ≤ x) (he : x+6*s ≤ m) (hs : s=1 ∨ s=3) :
    t x < t (x+s) ↔ t x < t (x+3*s) := by
  have h0 := bent_of_free inj free x s h (by omega) (by omega)
  have h1 := bent_of_free inj free (x+s) s (by omega) (by omega) (by omega)
  have h2 := bent_of_free inj free (x+2*s) s (by omega) (by omega) (by omega)
  have h3 := bent_of_free inj free x (3*s) h (by omega) (by omega)
  have h4 := bent_of_free inj free x (2*s) h (by omega) (by omega)
  have h5 := bent_of_free inj free (x+2*s) (2*s) (by omega) (by omega) (by omega)
  have d0 := different inj x (x+s) (by omega)
  have d4 := different inj x (x+3*s) (by omega)
  rw [show x+s+s=x+2*s by omega, show x+s+2*s=x+3*s by omega] at h1
  rw [show x+2*s+s=x+3*s by omega, show x+2*s+2*s=x+4*s by omega] at h2
  rw [show 2*(3*s)=6*s by omega] at h3
  rw [show 2*(2*s)=4*s by omega] at h4
  rw [show x+2*s+2*s=x+4*s by omega, show x+2*s+2*(2*s)=x+6*s by omega] at h5
  exact seven _ _ _ _ _ _ d0 d4 h0 h1 h2 h3 h4 h5

/-- The only comparisons required from the two later windows. -/
def Short (m : Int) (t : Int → Nat) (i : Int) : Prop :=
  0 ≤ i ∧ i ≤ 1 ∧ ∀ x : Int, 0 ≤ x → x ≤ 2 →
    (t x < t (x+3) ↔ x%2=i) ∧ (x+18 ≤ m → (t x < t (x+9) ↔ x%2=i))

theorem short_of_free {m : Int} {t : Int → Nat} (inj : Distinct t)
    (free : SmallTripleFree m t) (hm : 19 ≤ m) : ∃ i, Short m t i := by
  let i : Int := if t 0 < t 1 then 0 else 1
  have h : t 0 < t 1 ↔ i=0 := by unfold i; split <;> omega
  have mi : 0 ≤ i ∧ i ≤ 1 := by unfold i; split <;> omega
  have h0 : ¬ (t 0 < t 1 ∧ t 1 < t 2) ∧ ¬ (t 0 > t 1 ∧ t 1 > t 2) :=
    free 0 1 (by omega) (by omega) (by omega)
  have h1 : ¬ (t 1 < t 2 ∧ t 2 < t 3) ∧ ¬ (t 1 > t 2 ∧ t 2 > t 3) :=
    free 1 1 (by omega) (by omega) (by omega)
  have d0 := different inj 0 1 (by omega)
  have d1 := different inj 1 2 (by omega)
  have d2 := different inj 2 3 (by omega)
  refine ⟨i,mi.1,mi.2,?_⟩
  intro x hx hx'
  have e : t x < t (x+1) ↔ x%2=i := by
    have : x=0 ∨ x=1 ∨ x=2 := by omega
    rcases this with rfl | rfl | rfl <;> simp only [Int.reduceAdd] <;> omega
  have a : t x < t (x+1) ↔ t x < t (x+3) :=
    times_three inj free x 1 hx (by omega) (by omega)
  refine ⟨a.symm.trans e,?_⟩
  intro hm'
  have b : t x < t (x+3) ↔ t x < t (x+9) :=
    times_three inj free x 3 hx (by omega) (by omega)
  exact b.symm.trans (a.symm.trans e)

def LeftWindow (x : Int) : Prop := -20 ≤ x ∧ x ≤ -1
def RightWindow (x : Int) : Prop := 6 ≤ x ∧ x ≤ 26

theorem nonbinary (t : Int → Nat) (inj : Distinct t)
    (ab : Before t (A 5) LeftWindow)
    (bc : Before t LeftWindow RightWindow)
    (bl : SmallTripleFree 19 (fun z => t (-1-z)))
    (cr : SmallTripleFree 20 (fun z => t (6+z))) : Witness t := by
  have il : Distinct (fun z => t (-1-z)) := by
    intro x y h
    have := inj _ _ h
    omega
  have ir : Distinct (fun z => t (6+z)) := by
    intro x y h
    have := inj _ _ h
    omega
  obtain ⟨i,i0,i1,u⟩ := short_of_free il bl (by omega)
  obtain ⟨j,j0,j1,v⟩ := short_of_free ir cr (by omega)
  by_cases e : i = j
  · have a : A 5 j := by unfold A; omega
    have b : A 5 (j+3) := by unfold A; omega
    have m : LeftWindow (-1-(2-j)) := by unfold LeftWindow; omega
    have n : RightWindow (6+j) := by unfold RightWindow; omega
    rcases Nat.lt_or_gt_of_ne (different inj j (j+3) (by omega)) with h | h
    · have hz := (v j j0 (by omega)).1.mpr (by omega)
      exact ⟨j,j+3,6+j,6+(j+3),by omega,by omega,by omega,h,
        Nat.lt_trans (ab _ _ b m) (bc _ _ m n), hz⟩
    · have hz := (u (2-j) (by omega) (by omega)).1.mpr (by omega)
      exact ⟨j+3,j,-1-(2-j),-1-(2-j+3),by omega,by omega,by omega,h,
        ab _ _ a m, hz⟩
  · have m : LeftWindow (-1-j) := by unfold LeftWindow; omega
    have n : RightWindow (6+(2-j)) := by unfold RightWindow; omega
    have hz := ((v (2-j) (by omega) (by omega)).2 (by omega)).mpr (by omega)
    have hz' : t (-1-(j+9)) < t (-1-j) := by
      rcases Nat.lt_or_gt_of_ne (different inj (-1-j) (-1-(j+9)) (by omega)) with h|h
      · exact False.elim (e (by have := ((u j j0 (by omega)).2 (by omega)).mp h; omega))
      · exact h
    exact ⟨-1-(j+9),-1-j,6+(2-j),6+(2-j+9),
      by omega,by omega,by omega,hz',bc _ _ m n,hz⟩

/-- For a first window with n points, thinning by k leaves the required
    five points and puts 6k beyond the initial window. -/
theorem choose_stride (n : Int) (hn : n ≥ 9) :
    ∃ k : Int, 0 < k ∧ 4*k < n ∧ n ≤ 6*k ∧ 20*k ≤ 5*(n-1) ∧ 26*k+1 ≤ 25*(n-1) := by
  refine ⟨(n+5)/6,?_⟩
  omega

#print axioms nonbinary
#print axioms choose_stride
end Erdos195.ThreeBlocks
