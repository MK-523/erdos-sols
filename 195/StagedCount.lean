import Staged

/-!
An explicit bound on the number of signed gaps from each fixed start
for the order in Staged. The proof uses any list without repetitions.
-/
namespace Erdos195.Staged
set_option maxHeartbeats 2000000
open Erdos195.ScaleOrder (mag mag_nonneg)

def Occurs (a h : Int) : Prop :=
  rank a < rank (a+h) ∧ rank (a+h) < rank (a+2*h) ∧ rank (a+2*h) < rank (a+3*h)

def Close (a i : Int) (r : Nat) (h : Int) : Prop :=
  16^r * size (a+i*h) ≤ 16 * size a

def Near (a : Int) (r : Nat) (h : Int) : Prop :=
  Close a 1 r h ∨ Close a 2 r h ∨ Close a 3 r h

def Bound (P : Int → Prop) (c M : Nat) : Prop :=
  ∀ l : List Int, l.Pairwise (· < ·) → (∀ h ∈ l, P h) → c * l.length ≤ M

theorem filter_lengths (l : List Int) (p : Int → Bool) :
    (l.filter p).length + (l.filter fun h => !p h).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases e : p a <;> simp [e] <;> omega

theorem Bound.combine {P Q R : Int → Prop} {c M N : Nat}
    (p : Bound P c M) (q : Bound Q c N) (u : ∀ h, R h → P h ∨ Q h) :
    Bound R c (M+N) := by
  classical
  intro l hl hr
  let f := fun h : Int => decide (P h)
  have a := p _ (hl.filter f) (by
    intro h ht
    have := (List.mem_filter.mp ht).2
    exact of_decide_eq_true this)
  have b := q _ (hl.filter fun h => !f h) (by
    intro h ht
    have ⟨hh,t⟩ := List.mem_filter.mp ht
    exact (u h (hr h hh)).resolve_left (by intro z; simp [f,z] at t))
  rw [← filter_lengths l f,Nat.mul_add]
  omega

theorem Bound.relax {P : Int → Prop} {c M K : Nat} (p : Bound P c M) (h : M ≤ K) :
    Bound P c K := fun l hl hr => Nat.le_trans (p l hl hr) h

theorem packing (f : Int → Int) (P : Int → Prop) (q : Int)
    (sep : ∀ x y, P x → P y → x < y → f x + q ≤ f y)
    (l : List Int) (hl : l.Pairwise (· < ·)) (hp : ∀ x ∈ l, P x)
    (a b : Int) (ab : a ≤ b+q) (hs : ∀ x ∈ l, a ≤ f x ∧ f x ≤ b) :
    q * (l.length : Int) ≤ b+q-a := by
  induction l generalizing a with
  | nil => simp only [List.length_nil,Int.natCast_zero,Int.mul_zero]; omega
  | cons x xs ih =>
    obtain ⟨less,sorted⟩ := List.pairwise_cons.mp hl
    have fx := hs x (by simp)
    have key := ih sorted (fun y hy => hp y (by simp [hy])) (f x+q) (by omega) (by
      intro y hy
      have h : y ∈ x::xs := by simp [hy]
      exact ⟨sep x y (hp x (by simp)) (hp y h) (less y hy),(hs y h).2⟩)
    rw [List.length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
    omega

theorem spread (x : Int) (r : Nat) (A : Nat) (h : 16^r * size x ≤ A) :
    -(A:Int) ≤ (16:Int)^r*x ∧ (16:Int)^r*x ≤ A := by
  have eq : ((size x:Nat):Int) = mag x := Int.toNat_of_nonneg (mag_nonneg x)
  have w := Int.ofNat_le.mpr h
  rw [Int.natCast_mul,Int.natCast_pow,eq] at w
  have p : 0 ≤ (16:Int)^r := Int.le_of_lt (Int.pow_pos (by decide))
  change (16:Int)^r * mag x ≤ A at w
  have a := Int.mul_le_mul_of_nonneg_left (show x ≤ mag x by unfold mag; omega) p
  have b := Int.mul_le_mul_of_nonneg_left (show -x ≤ mag x by unfold mag; omega) p
  rw [Int.mul_neg] at b
  omega

theorem local_count (a i : Int) (hi : 0<i) (r q : Nat)
    (_hq : 0 < q) (small : 16^r*q ≤ 16*size a) :
    Bound (fun h => Close a i r h ∧ (q:Int) ∣ h) (16^r*q) (48*size a) := by
  let f := fun h : Int => (16:Int)^r * (a+i*h)
  let P := fun h : Int => Close a i r h ∧ (q:Int) ∣ h
  have sep : ∀ x y : Int, P x → P y → x < y → f x + ((16^r*q:Nat):Int) ≤ f y := by
    intro x y px py hxy
    have e : f y-f x = (16:Int)^r * (i*(y-x)) := by
      unfold f
      rw [← Int.mul_sub,Int.mul_sub i]; congr 1; omega
    have d : ((16^r*q:Nat):Int) ∣ f y-f x := by
      rw [e,Int.natCast_mul,Int.natCast_pow]
      obtain ⟨k,hk⟩ := Int.dvd_sub py.2 px.2
      exact ⟨i*k,by rw [hk,Int.mul_left_comm i,Int.mul_assoc]; rfl⟩
    have pos : 0 < f y-f x := by
      rw [e]; exact Int.mul_pos (Int.pow_pos (by decide)) (Int.mul_pos hi (by omega))
    have := Int.le_of_dvd pos d
    omega
  intro l hl hp
  have h := packing f P _ sep l hl hp (-((16*size a : Nat):Int)) (16*size a : Nat)
    (by omega) (fun x hx => spread _ r _ (hp x hx).1)
  rw [← Int.natCast_mul] at h
  omega

theorem union_count (a : Int) (r q : Nat) (hq : 0 < q) (small : 16^r*q ≤ 16*size a) :
    Bound (fun h => Near a r h ∧ (q:Int) ∣ h) (16^r*q) (144*size a) := by
  have x := local_count a 1 (by decide) r q hq small
  have y := local_count a 2 (by decide) r q hq small
  have z := local_count a 3 (by decide) r q hq small
  have yz : Bound (fun h => (Close a 2 r h ∨ Close a 3 r h) ∧ (q:Int) ∣ h)
      (16^r*q) (48*size a + 48*size a) := by
    apply y.combine z
    rintro h ⟨a|b,d⟩
    · exact .inl ⟨a,d⟩
    · exact .inr ⟨b,d⟩
  rw [show 144*size a=48*size a+(48*size a+48*size a) by omega]
  apply x.combine yz
  rintro h ⟨a|b,d⟩
  · exact .inl ⟨a,d⟩
  · exact .inr ⟨b,d⟩

theorem choose_power (n m : Nat) (hm : 0 < m) :
    ∃ k : Nat, (k=0 ∨ 4^k*m ≤ n) ∧ n < 4*(4^k*m) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : n < 4*m
    · exact ⟨0,.inl rfl,by simpa using l⟩
    obtain ⟨k,lo,hi⟩ := ih (n/4) (by omega)
    have t : 4^k*m ≤ n/4 := by
      rcases lo with rfl|lo
      · simp; omega
      exact lo
    exact ⟨k+1,.inr (by rw [Nat.pow_succ,Nat.mul_comm (4^k),Nat.mul_assoc]; omega),
      by rw [Nat.pow_succ,Nat.mul_comm (4^k),Nat.mul_assoc]; omega⟩

theorem select (n r : Nat) :
    ∃ k : Nat, (k=0 ∨ threshold k (4*(r+2)+1) ≤ n) ∧ 4^k ≤ n+1 ∧
      n+r+1 ≤ 10693*((r+1)*(r+1))*4^k := by
  let w := (r+1)*(r+1)
  have hw : r+1 ≤ w := by
    have := Nat.mul_le_mul_left (r+1) (show 1 ≤ r+1 by omega)
    unfold w; omega
  obtain ⟨k,lo,hi⟩ := choose_power n (2673*w) (by omega)
  have pos : 1 ≤ 4^k := Nat.pow_pos (by decide)
  have lower : 4^k ≤ 4^k*(2673*w) := by
    have := Nat.mul_le_mul_left (4^k) (show 1 ≤ 2673*w by omega)
    omega
  refine ⟨k,?_,?_,?_⟩
  · rcases lo with h|h
    · exact .inl h
    right
    let s := 4*(r+2)+1
    have b : s*s ≤ 81*w := by
      have := Nat.mul_self_le_mul_self (show s ≤ 9*(r+1) by unfold s; omega)
      rw [Nat.mul_mul_mul_comm 9] at this
      exact this
    have := Nat.mul_le_mul_left (4^k) b
    rw [Nat.mul_left_comm _ 81] at this
    rw [Nat.mul_left_comm _ 2673] at h
    change threshold k s ≤ n
    unfold threshold; omega
  · rcases lo with rfl|h
    · simp
    omega
  have := Nat.mul_le_mul_left w pos
  rw [Nat.mul_left_comm _ 2673,Nat.mul_comm (4^k)] at hi
  change n+r+1 ≤ 10693*w*4^k
  rw [Nat.mul_assoc]
  omega

theorem coverage (a h : Int) (occ : Occurs a h) :
    Near a 0 h ∧ size (a+h)<2^(12*(depth a+2)) ∧
      size (a+2*h)<2^(12*(depth a+2)) ∧ size (a+3*h)<2^(12*(depth a+2)) := by
  obtain ⟨ab,bc,cd⟩ := occ
  have gap := start a (a+h) (a+2*h) (a+3*h)
    (fun e => Nat.ne_of_lt ab (congrArg rank e)) (by omega) (by omega) bc cd
  have sa : 0 < size a := by unfold size mag at *; omega
  have h0 : size (a+h) ≤ 16*size a ∧ size (a+2*h) ≤ 16*size a ∧
      size (a+3*h) ≤ 16*size a := by unfold size mag at *; omega
  have upper := (level_bounds a sa).2
  have g : 16*size a < 2^(12*(depth a+2)) := by
    rw [show 12*(depth a+2)=12*(depth a+1)+12 by omega,Nat.pow_add]
    omega
  exact ⟨Or.inl (by unfold Close; simp; omega),by omega⟩

theorem layer_div {a h : Int} {n r k : Nat} (sa : 0 < size a) (s : n+r = depth a)
    (good : k=0 ∨ threshold k (4*(r+2)+1) ≤ n)
    (occ : Occurs a h) (far : ¬Near a (r+1) h) : ((4^k:Nat):Int) ∣ h := by
  rcases good with e|good
  · simp [e]
  have lo (i : Int) (u : ¬Close a i (r+1) h) : 2^(12*n) ≤ size (a+i*h) := by
    unfold Close at u
    rw [Nat.pow_succ,Nat.mul_comm (16^r),Nat.mul_assoc] at u
    have ge := (level_bounds a sa).1
    rw [←s,Nat.mul_add,Nat.pow_add] at ge
    have cmp : 16^r ≤ 2^(12*r) := by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    have t := Nat.mul_le_mul_left (2^(12*n)) cmp
    apply Nat.le_of_not_gt
    intro bad
    have := Nat.mul_le_mul_left (16^r) (Nat.le_of_lt bad)
    rw [Nat.mul_comm (16^r) (2^(12*n))] at this
    omega
  have lb := lo 1 (fun p => far (.inl p))
  rw [Int.one_mul] at lb
  have lc := lo 2 (fun p => far (.inr (.inl p)))
  have ld := lo 3 (fun p => far (.inr (.inr p)))
  obtain ⟨_,u,v,w⟩ := coverage a h occ
  rw [show depth a+2=n+(r+2) by omega] at u v w
  have d := annulus (a+h) (a+2*h) (a+3*h) (by omega) occ.2.1 occ.2.2
    k n (r+2) good lb lc ld u v w
  rw [show a+2*h-(a+h)=h by omega] at d
  rw [Int.natCast_pow]
  exact d

theorem modulus_small {a : Int} {n r k : Nat} (sa : 0 < size a) (s : n+r=depth a)
    (low : 4^k ≤ n+1) : 16^r*4^k ≤ 16*size a := by
  have er : 16^r ≤ 2^(12*r) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have en : 4^k ≤ 2^(12*n) := by
    have := Nat.lt_two_pow_self (n:=n)
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show n ≤ 12*n by omega)
    omega
  have := Nat.mul_le_mul er en
  rw [←Nat.pow_add,show 12*r+12*n=12*depth a by omega] at this
  have := (level_bounds a sa).1
  omega

def allowance (a : Int) (r : Nat) : Nat := ((r+1)*(r+1))*size a

theorem allowance_next (a : Int) (r : Nat) : allowance a (r+1) ≤ 4*allowance a r := by
  have g := Nat.mul_self_le_mul_self (show r+1+1 ≤ 2*(r+1) by omega)
  rw [Nat.mul_mul_mul_comm 2] at g
  unfold allowance
  rw [← Nat.mul_assoc 4]
  exact Nat.mul_le_mul_right _ g

theorem scaled_count {a : Int} {n r k : Nat} {P : Int → Prop}
    (sa : 0<size a) (s : n+r=depth a) (low : 4^k ≤ n+1)
    (high : n+r+1 ≤ 10693*((r+1)*(r+1))*4^k)
    (p : ∀ h, P h → Near a r h ∧ ((4^k:Nat):Int) ∣ h) :
    Bound P ((depth a+1)*16^r) (1539792*allowance a r) := by
  have h := union_count a r (4^k) (Nat.pow_pos (by decide)) (modulus_small sa s low)
  intro l hl hp
  have len := h l hl (fun x hx => p x (hp x hx))
  let W := 10693*((r+1)*(r+1))
  have step : (depth a+1)*16^r*l.length ≤ (W*4^k)*16^r*l.length := by
    rw [← s]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ high)
  have b := Nat.mul_le_mul_left W len
  apply Nat.le_trans step
  calc
    W*4^k*16^r*l.length = W*(16^r*4^k*l.length) := by ac_rfl
    _ ≤ W*(144*size a) := b
    _ = 1539792*allowance a r := by
      unfold W allowance
      rw [show (1539792:Nat)=10693*144 by decide]
      ac_rfl

theorem total (a : Int) (sa : 0<size a) (n r : Nat) (s : n+r=depth a) :
    Bound (fun h => Occurs a h ∧ Near a r h) ((depth a+1)*16^r)
      (2097152*allowance a r) := by
  induction n generalizing r with
  | zero =>
    have t := Nat.mul_le_mul_left (r+1) (show 1 ≤ r+1 by omega)
    have high : 0+r+1 ≤ 10693*((r+1)*(r+1))*4^0 := by omega
    apply Bound.relax (M:=1539792*allowance a r) _ (by omega)
    exact scaled_count sa s (by decide) high (fun h hh => ⟨hh.2,by simp⟩)
  | succ n ih =>
    obtain ⟨k,good,low,high⟩ := select (n+1) r
    let outer := fun h => Occurs a h ∧ Near a r h ∧ ¬Near a (r+1) h
    have a1 : Bound outer ((depth a+1)*16^r) (1539792*allowance a r) :=
      scaled_count sa s low high
        (fun _ p => ⟨p.2.1,layer_div sa s good p.1 p.2.2⟩)
    have a2 : Bound (fun h => Occurs a h ∧ Near a (r+1) h)
        ((depth a+1)*16^r) (524288*allowance a r) := by
      intro l hl hp
      have b := ih (r+1) (by omega) l hl hp
      rw [show (depth a+1)*16^(r+1)*l.length=16*((depth a+1)*16^r*l.length) by
        rw [Nat.pow_succ]; ac_rfl] at b
      have := allowance_next a r
      omega
    apply Bound.relax (M:=1539792*allowance a r + 524288*allowance a r) _ (by omega)
    apply a1.combine a2
    intro h p
    by_cases e : Near a (r+1) h
    · exact .inr ⟨p.1,e⟩
    exact .inl ⟨p.1,p.2,e⟩

/-- A bound on every duplicate-free list of signed gaps at one fixed start.
Here depth a is floor(log base 4096 of |a|), interpreted as zero at zero. -/
theorem count_at_start (a : Int) (l : List Int) (unique : l.Nodup)
    (occ : ∀ h ∈ l, Occurs a h) :
    (depth a+1)*l.length ≤ 2097152*size a := by
  by_cases e : l = []
  · rw [e]; simp
  have sa : 0 < size a := by
    obtain ⟨h,m,eq⟩ := List.exists_cons_of_ne_nil e
    obtain ⟨ab,bc,cd⟩ := occ h (by rw [eq]; simp)
    have := start a (a+h) (a+2*h) (a+3*h)
      (fun e => Nat.ne_of_lt ab (congrArg rank e)) (by omega) (by omega) bc cd
    unfold size mag at *; omega
  let cmp := fun x y : Int => decide (x ≤ y)
  have perm := List.mergeSort_perm l cmp
  have nd : (l.mergeSort cmp).Pairwise (· ≠ ·) := perm.nodup_iff.mpr unique
  have weak := List.pairwise_mergeSort (le:=cmp)
    (by intro x y z; unfold cmp; simp; omega)
    (by intro x y; unfold cmp; simp; omega) l
  have strong : (l.mergeSort cmp).Pairwise (· < ·) := by
    apply (weak.and nd).imp
    intro x y v
    have := of_decide_eq_true v.1
    omega
  have bound := total a sa (depth a) 0 (by omega)
    (l.mergeSort cmp) strong (by
      intro h hh
      have o := occ h (perm.mem_iff.mp hh)
      exact ⟨o,(coverage a h o).1⟩)
  rw [perm.length_eq] at bound
  simpa [allowance] using bound

#print axioms count_at_start
end Erdos195.Staged
