import Pins

namespace E552.Reserve
open E552.Reg

/-- A convenient explicit scale. Both c and t may grow on the
    square-root scale with this b-dependent constant. -/
def pace (b : Nat) := 128000*(b+1)

private theorem window (A k : Nat) (ha : 0<A) :
    ∃ n : Nat, (A*n)^2 ≤ k ∧ k < (A*(n+1))^2 := by
  induction k with
  | zero =>
    refine ⟨0,by simp,?_⟩
    simpa using (Nat.pow_pos ha : 0<A^2)
  | succ k ih =>
    obtain ⟨n,lo,hi⟩ := ih
    by_cases h : k+1 < (A*(n+1))^2
    · exact ⟨n,by omega,h⟩
    · have e := Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left
        (show n+1<n+1+1 by omega) ha) (show (2:Nat)≠0 by decide)
      exact ⟨n+1,by omega,by omega⟩

private theorem window_le {A k n u : Nat} (_ha : 0<A)
    (hi : k < (A*(n+1))^2) (hu : (A*u)^2 ≤ k) : u≤n := by
  have b := (Nat.pow_lt_pow_iff_left (show (2:Nat)≠0 by decide)).mp
    (Nat.lt_of_le_of_lt hu hi)
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left b)

private theorem exp_room {A n k : Nat} (ha : A≤n) (hn : 0<n) (hk : 0<k)
    (hi : k < (A*(n+1))^2) : k^2+k^2+k^2*k^2 < 2^(20*n) := by
  have e : n+1 ≤ 2^n := Nat.lt_pow_self (by decide)
  have u : k ≤ 2^(n+n+(n+n)) := by
    rw [Nat.pow_add, Nat.pow_add]
    exact Nat.le_trans (Nat.le_of_lt hi) (by
      rw [Nat.pow_two]
      have b := Nat.mul_le_mul (Nat.le_trans ha (by omega : n≤2^n)) e
      exact Nat.mul_le_mul b b)
  have top : k^2*k^2 ≤ 2^(16*n) := by
    rw [show 16*n=(n+n+(n+n))*4 by omega,Nat.pow_mul,← Nat.pow_add]
    exact Nat.pow_le_pow_left u 4
  have a : k^2 ≤ k^2*k^2 := by
    have z := Nat.mul_le_mul_left (k^2) (show 1≤k^2 from Nat.pow_pos hk)
    rw [Nat.mul_one] at z
    exact z
  have b := Nat.pow_le_pow_right (n:=2) (by decide) (show 2+16*n≤20*n by omega)
  rw [Nat.pow_add] at b
  have c : 0<2^(16*n) := Nat.pow_pos (by decide)
  omega

private theorem st_room {c r s k : Nat} (hr : 0<r) (c0 : c≤r) (s0 : s≤r)
    (lo : (100*r)^2≤k) : strong_threshold (c+2*(2*r+s))<k := by
  let B := c+2*(2*r+s)
  have b : B≤7*r := by unfold B; omega
  have g := Nat.mul_lt_mul_of_pos_left (show 8*r < 100*r by omega)
    (show 0<100*r by omega)
  have i := Nat.mul_le_mul_left (100*r) (show 8≤8*r by omega)
  have y : (8*B+1)*(10*B+1) ≤ 80*r*(80*r) :=
    Nat.mul_le_mul (by omega) (by omega)
  have w := Nat.mul_self_lt_mul_self (show 80*r < 100*r by omega)
  rw [Nat.pow_two] at lo
  rw [Nat.mul_comm (100*r) 8] at i
  unfold strong_threshold
  apply Nat.max_lt.mpr
  change 101*B<k ∧ (8*B+1)*(10*B+1)<k
  omega

private theorem spacing {b n k q r s : Nat} (lo : (100*r)^2 ≤ k)
    (hn : 1≤n) (rq : q*r ≤ k+2*r) (sr : s=20*n) (rs : r=64*(b+1)*s) :
    3*b^2+4*b+(2*b+2)*(4*q*s) < k := by
  have cost : 8*((2*b+2)*(4*q*s)) = q*r := by
    rw [rs]
    grind only
  have b1 : b+1≤r := by
    have h := Nat.mul_le_mul_left (64*(b+1)) (show 1≤s by omega)
    rw [Nat.mul_one] at h
    omega
  have p := Nat.pow_le_pow_left (show b≤r by omega) 2
  have a := Nat.le_self_pow (show (2:Nat)≠0 by decide) r
  rw [Nat.mul_pow] at lo
  omega

theorem parameters_growing (b c t k : Nat)
    (big : (pace b * pace b)^2 ≤ k)
    (hc : (pace b*c)^2 ≤ k) (ht : (pace b*t)^2 ≤ k) :
    ∃ q m r s : Nat, 0<q ∧ q=2*m ∧ k≤q*r ∧ k^2+k^2+k^2*k^2 < 2^s ∧
      3*b^2+4*b+(2*b+2)*(4*q*s) < k ∧ strong_threshold (c+2*(2*r+s)) < k ∧
      t+2*c ≤ s ∧ c+t+1 ≤ k := by
  have hp : 0<pace b := by unfold pace; omega
  obtain ⟨n,lo,hi⟩ := window (pace b) k hp
  have base := window_le hp hi big
  have cn := window_le hp hi hc
  have tn := window_le hp hi ht
  let s := 20*n
  let r := 64*(b+1)*s
  have sr : s≤r := by
    have x := Nat.mul_le_mul_right s (show 1≤64*(b+1) by omega)
    rw [Nat.one_mul] at x
    exact x
  have sn : s=20*n := rfl
  have rp : 0<r := by omega
  have eq : pace b*n=100*r := by
    unfold r s pace
    grind only
  rw [eq] at lo
  have high := Nat.le_self_pow (show (2:Nat)≠0 by decide) (100*r)
  let m := k/(2*r)+1
  let q := 2*m
  have mul : q*r = k/(2*r)*(2*r) + 2*r := by unfold q m; grind only
  have quot := Nat.div_mul_le_self k (2*r)
  have rem := Nat.lt_div_mul_add (a:=k) (b:=2*r) (by omega)
  have cost : q*r ≤ k+2*r := by omega
  exact ⟨q,m,r,s,Nat.mul_pos (by decide : 0<2) (Nat.succ_pos _),rfl,
    by rw [mul]; exact Nat.le_of_lt rem,
    exp_room base (by omega) (by omega) hi,
    spacing lo (n:=n) (by omega) cost rfl rfl,
    st_room rp (by omega) sr lo,by omega,by omega⟩

theorem parameters (b c t : Nat) :
    ∃ L, ∀ k : Nat, L ≤ k → ∃ q m r s : Nat, 0<q ∧ q=2*m ∧ k≤q*r ∧
      k^2+k^2+k^2*k^2 < 2^s ∧ 3*b^2+4*b+(2*b+2)*(4*q*s) < k ∧
      strong_threshold (c+2*(2*r+s)) < k ∧ t+2*c ≤ s ∧ c+t+1 ≤ k := by
  refine ⟨(pace b * pace b)^2 + (pace b*c)^2 + (pace b*t)^2, ?_⟩
  intro k hk
  exact parameters_growing b c t k (by omega) (by omega) (by omega)

#print axioms parameters_growing
#print axioms parameters
end E552.Reserve
