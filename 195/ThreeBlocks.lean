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
end Erdos195.ThreeBlocks
