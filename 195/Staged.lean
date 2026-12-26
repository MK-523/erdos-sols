import ScaleOrder

/-! A priority based on unequal binary splitting, attached
to successive binary digits of an integer. -/
namespace Erdos195.Staged
set_option maxHeartbeats 2000000

def shrink (n : Nat) := (n-n.sqrt)/2

theorem sqrt_iff (r m : Nat) : r ≤ m.sqrt ↔ r*r ≤ m := by
  constructor
  · intro h
    exact Nat.le_trans (Nat.mul_self_le_mul_self h) (Nat.sqrt_le m)
  intro h
  by_cases e : m.sqrt < r
  · have := Nat.mul_self_le_mul_self (show m.sqrt+1 ≤ r by omega)
    have : m < (m.sqrt+1)*(m.sqrt+1) := Nat.lt_succ_sqrt m
    omega
  omega

theorem sqrt_mono {m n : Nat} (h : m ≤ n) : m.sqrt ≤ n.sqrt :=
  (sqrt_iff _ _).2 (Nat.le_trans (Nat.sqrt_le m) h)

theorem shrink_le (m : Nat) : shrink m ≤ m/2 := by unfold shrink; omega

theorem shrink_drift {m n : Nat} (h : m ≤ n) :
    shrink m ≤ shrink n ∧ shrink n ≤ shrink m+(n-m) := by
  have le := sqrt_mono h
  have diff : n.sqrt ≤ m.sqrt + (n-m) := by
    induction n with
    | zero => rw [show m=0 by omega]; omega
    | succ n ih =>
      by_cases e : m = n+1
      · rw [e]; omega
      have := ih (by omega)
      have small : (n+1).sqrt < n.sqrt+2 := by
        have u : n < (n.sqrt+1)*(n.sqrt+1) := Nat.lt_succ_sqrt n
        have v := Nat.sqrt_le (n+1)
        apply Nat.lt_of_not_ge
        intro bad
        have g := Nat.mul_self_le_mul_self bad
        rw [show n.sqrt+2=(n.sqrt+1)+1 by omega,Nat.add_mul,Nat.mul_add] at g
        omega
      omega
  unfold shrink; omega

theorem shrink_gap {m r : Nat} (h : (r+1)*(r+1) ≤ m) :
    2*shrink m+r < m := by
  have := (sqrt_iff _ _).2 h
  have := Nat.mul_le_mul_right (r+1) (show 1 ≤ r+1 by omega)
  unfold shrink; omega

def bonus (m : Nat) (x : Int) : Nat :=
  if m = 0 then 0 else
    (if x%2=1 then m-shrink m else 0) + bonus (shrink m) (x/2)
termination_by m
decreasing_by have := shrink_le m; omega

theorem zero (x : Int) : bonus 0 x = 0 := by rw [bonus]; simp

theorem expand (m : Nat) (x : Int) :
    bonus m x = (if x%2=1 then m-shrink m else 0) + bonus (shrink m) (x/2) := by
  by_cases a : m=0
  · subst m
    have : shrink 0 = 0 := by decide
    simp [zero,this]
  rw [bonus, if_neg a]

theorem cap (m : Nat) (x : Int) : bonus m x ≤ m := by
  induction m using Nat.strongRecOn generalizing x with
  | ind m ih =>
    by_cases a : m=0
    · subst m; simp [zero]
    have := shrink_le m
    have := ih (shrink m) (by omega) (x/2)
    rw [expand m x]; split <;> omega

theorem drift (m n : Nat) (x : Int) (le : m ≤ n) :
    bonus m x ≤ bonus n x ∧ bonus n x ≤ bonus m x + (n-m) := by
  induction n using Nat.strongRecOn generalizing m x with
  | ind n ih =>
    by_cases a : n=0
    · rw [show m=n by omega]; omega
    have := shrink_le n
    have := shrink_drift le
    have := ih (shrink n) (by omega) (shrink m) (x/2) (by omega)
    rw [expand m x,expand n x]
    split <;> omega

theorem drop (m : Nat) (x y : Int) (hx : x%2=0) (hy : y%2=1) :
    bonus m x + (m-2*(shrink m)) ≤ bonus m y := by
  have := shrink_le m
  have := cap (shrink m) (x/2)
  rw [expand m x,expand m y,hx,hy]
  simp only [if_true,if_neg (show (0:Int)≠1 by decide)]; omega

theorem no_fall (m : Nat) (b c d : Int) (ap : b+d=2*c)
    (bc : bonus m c ≤ bonus m b) (cd : bonus m d ≤ bonus m c) :
    bonus m b = bonus m c ∧ bonus m c = bonus m d := by
  induction m using Nat.strongRecOn generalizing b c d with
  | ind m ih =>
    by_cases a : m=0
    · subst m; simp [zero]
    have := shrink_le m
    have := shrink_gap (m:=m) (r:=0) (by omega)
    by_cases e : b%2=c%2
    · rw [expand m b,expand m c] at bc
      rw [expand m c,expand m d] at cd
      rw [expand m b,expand m c,expand m d]
      have f : d%2=c%2 := by omega
      simp only [e,f] at bc cd ⊢
      have := shrink_le m
      have := ih (shrink m) (by omega) (b/2) (c/2) (d/2) (by omega) (by omega) (by omega)
      omega
    by_cases p : c%2=1
    · have := drop m b c (by omega) p; omega
    have := drop m c d (by omega) (by omega)
    omega

theorem peeled (m r : Nat) (b c d : Int) (ap : b+d=2*c)
    (size : (r+1)*(r+1) ≤ m)
    (bc : bonus m c ≤ bonus m b + r) (cd : bonus m d ≤ bonus m c + r) :
    b%2=c%2 ∧ b/2+d/2=2*(c/2) ∧
    bonus (shrink m) (c/2) ≤ bonus (shrink m) (b/2) + r ∧
    bonus (shrink m) (d/2) ≤ bonus (shrink m) (c/2) + r := by
  have := shrink_gap size
  have e : b%2=c%2 := by
    apply Classical.byContradiction
    intro u
    by_cases p : c%2=1
    · have := drop m b c (by omega) p; omega
    have := drop m c d (by omega) (by omega)
    omega
  have f : d%2=c%2 := by omega
  rw [expand m b,expand m c] at bc
  rw [expand m c,expand m d] at cd
  simp only [e,f] at bc cd
  omega

def threshold (k s : Nat) : Nat := 33*(4^k*(s*s)) - 32*(2^k*(s*s))

theorem lower (k s : Nat) : s*s ≤ threshold k s := by
  have r : 2^k ≤ 4^k := Nat.pow_le_pow_left (by decide) _
  have := Nat.mul_le_mul_right (s*s) r
  have := Nat.mul_le_mul_right (s*s) (show 1 ≤ 2^k from Nat.pow_pos (by decide))
  unfold threshold; omega

theorem threshold_step (k s : Nat) :
    threshold k s ≤ shrink (shrink (threshold (k+1) s)) := by
  let a := threshold k s
  let b := threshold (k+1) s
  let L := 2^k*(s*s)
  have eq : b = 4*a+64*L := by
    have := lower k s
    unfold a b L threshold at *
    rw [Nat.pow_succ,Nat.pow_succ 2,Nat.mul_comm (4^k) 4,
      Nat.mul_comm (2^k) 2,Nat.mul_assoc 4,Nat.mul_assoc 2]
    have := Nat.mul_le_mul_right (s*s) (show 2^k ≤ 4^k from Nat.pow_le_pow_left (by decide) _)
    omega
  have bs : b.sqrt ≤ 12*L := by
    apply Nat.le_of_not_gt
    intro bad
    have lt := Nat.mul_self_lt_mul_self bad
    have e : 12*L*(12*L) = 144*(4^k*((s*s)*(s*s))) := by
      unfold L
      rw [Nat.mul_mul_mul_comm 12, Nat.mul_mul_mul_comm (2^k), ← Nat.mul_pow]
    rw [e] at lt
    have u : s*s ≤ s*s*(s*s) := by
      by_cases z : s*s=0
      · rw [z]; omega
      have := Nat.mul_le_mul_left (s*s) (show 1 ≤ s*s by omega)
      omega
    have g := Nat.mul_le_mul_left (4^k) u
    have v := Nat.sqrt_le b
    have bound : b ≤ 132*(4^k*(s*s)) := by
      unfold b threshold
      rw [Nat.pow_succ,Nat.mul_comm (4^k) 4,Nat.mul_assoc 4]
      omega
    omega
  have := sqrt_mono (show shrink b ≤ b by have := shrink_le b; omega)
  change a ≤ shrink (shrink b)
  unfold shrink at *
  omega

theorem divisible (k m r : Nat) (b c d : Int) (ap : b+d=2*c)
    (size : threshold k (r+1) ≤ m)
    (bc : bonus m c ≤ bonus m b + r) (cd : bonus m d ≤ bonus m c + r) :
    (4:Int)^k ∣ c-b := by
  induction k generalizing m b c d with
  | zero => simp
  | succ k ih =>
    have t := (shrink_drift size).1
    have u := (shrink_drift t).1
    have l := Nat.le_trans (threshold_step k (r+1)) u
    have := lower k (r+1)
    have := shrink_le (shrink m)
    have := shrink_le m
    obtain ⟨e,ap',a,b'⟩ := peeled m r b c d ap (by omega) bc cd
    obtain ⟨g,ap'',a',b''⟩ := peeled (shrink m) r _ _ _ ap' (by omega) a b'
    obtain ⟨v,hv⟩ := ih _ _ _ _ ap'' l a' b''
    exact ⟨v,by rw [Int.pow_succ,Int.mul_comm _ 4,Int.mul_assoc]; omega⟩

open Erdos195.ScaleOrder (mag mag_nonneg choices cost cost_bounds)
def size (x : Int) : Nat := (mag x).toNat
noncomputable def mass (x : Int) := (cost (mag x)).toNat
def depth (x : Int) : Nat := (size x).log2 / 12
def denom (x : Int) : Nat := 2^(6*bonus (depth x) x)
noncomputable def price (x : Int) : Nat := 256 * mass x / denom x
def tag (x : Int) : Nat := (if x < 0 then -2*x-1 else 2*x).toNat
noncomputable def rank (x : Int) : Nat := 2^(price x) + tag x

theorem mass_bounds (x : Int) : 3*size x ≤ mass x ∧ mass x ≤ 25*size x := by
  unfold size mass
  have := mag_nonneg x
  have := cost_bounds _ this
  omega

theorem denom_pos (x : Int) : 0 < denom x := Nat.pow_pos (by decide)

theorem level_bounds (x : Int) (hx : 0 < size x) :
    2^(12*depth x) ≤ size x ∧ size x < 2^(12*(depth x+1)) := by
  unfold depth
  exact ⟨(Nat.le_log2 (by omega)).1 (by omega),(Nat.log2_lt (by omega)).1 (by omega)⟩

theorem denom_bound (x : Int) (hx : 0 < size x) :
    denom x * 2^(6*depth x) ≤ size x := by
  apply Nat.le_trans _ (level_bounds x hx).1
  unfold denom
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := cap (depth x) x; omega)

theorem denom_small (x : Int) (hx : 0 < size x) : denom x ≤ size x := by
  have h := denom_bound x hx
  have p := Nat.pow_pos (a:=2) (n:=6*depth x) (by decide)
  have k := Nat.mul_le_mul_left (denom x) (show 1 ≤ 2^(6*depth x) from p)
  omega

theorem tag_bound (x : Int) : tag x < 2^(price x) := by
  by_cases hx : size x=0
  · have p : 0 < 2^(price x) := Nat.pow_pos (by decide)
    unfold tag
    unfold size mag at hx
    omega
  have ge : 256*2^(6*depth x) ≤ price x := by
    unfold price
    apply (Nat.le_div_iff_mul_le (denom_pos x)).2
    rw [Nat.mul_assoc,Nat.mul_comm (2^_)]
    exact Nat.mul_le_mul_left 256 (Nat.le_trans (denom_bound x (by omega))
      (by have := mass_bounds x; omega))
  have upper := (level_bounds x (by omega)).2
  have grow : 12*(depth x+1)+1 ≤ price x := by
    have := Nat.lt_two_pow_self (n:=6*depth x)
    omega
  have scale := Nat.pow_le_pow_right (n:=2) (by decide) grow
  rw [Nat.pow_succ] at scale
  have tag_le : tag x ≤ 2*size x := by unfold tag size mag; omega
  omega

theorem ranked {x y : Int} (h : price x < price y) : rank x < rank y := by
  have := Nat.pow_le_pow_right (n:=2) (by decide) (show price x+1 ≤ price y by omega)
  rw [Nat.pow_succ] at this
  have := tag_bound x
  unfold rank
  omega

theorem rank_inj : Function.Injective rank := by
  intro x y h
  have e : price x = price y := by
    by_cases l : price x < price y
    · have := ranked l; omega
    by_cases r : price y < price x
    · have := ranked r; omega
    omega
  unfold rank at h
  rw [e] at h
  unfold tag at h
  omega

theorem price_le {x y : Int} (h : rank x < rank y) : price x ≤ price y :=
  Nat.le_of_not_gt fun bad => Nat.lt_asymm h (ranked bad)

/-- Clearing the denominator, including the maximum rounding error. -/
theorem compare_mass {x y : Int} {k : Nat} (h : rank x < rank y)
    (pos : 0 < k) (hk : k * denom x ≤ denom y) :
    k * (256 * mass x) < 256 * mass y + k * denom x := by
  have e := price_le h
  have a : 256*mass x < (price y + 1) * denom x :=
    (Nat.div_lt_iff_lt_mul (denom_pos x)).1 (by change price x < price y + 1; omega)
  have b : price y * denom y ≤ 256*mass y :=
    (Nat.le_div_iff_mul_le (denom_pos y)).1 (Nat.le_refl _)
  have c := Nat.mul_le_mul_left (price y) hk
  have v := Nat.mul_lt_mul_of_pos_left a pos
  rw [Nat.mul_left_comm k (price y+1), Nat.add_mul, Nat.one_mul] at v
  omega

theorem near {x y : Int} {n r : Nat} (h : rank x < rank y)
    (hx : 0 < size x) (dx : depth x ≤ n+r) (dy : n ≤ depth y)
    (bound : size y ≤ 7*(2^(6*r)*size x)) :
    bonus n y ≤ bonus n x + 2*r := by
  apply Nat.le_of_not_gt
  intro bad
  have kx : bonus (depth x) x ≤ bonus n x + r := by
    by_cases e : depth x ≤ n
    · have := drift _ _ x e; omega
    have := drift n (depth x) x (by omega)
    omega
  have ky := (drift _ _ y dy).1
  let q := 2^(6*r)
  have pos : 0 < q := Nat.pow_pos (by decide)
  have hd : 64*q*denom x ≤ denom y := by
    unfold denom q
    rw [show (64:Nat)=2^6 by decide, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have g := compare_mass h (by omega) hd
  rw [Nat.mul_assoc, Nat.mul_left_comm q 256, Nat.mul_assoc 64] at g
  have ub := Nat.mul_le_mul_left q (denom_small x hx)
  have lb := Nat.mul_le_mul_left q (mass_bounds x).1
  rw [Nat.mul_left_comm q 3] at lb
  have ym := mass_bounds y
  change size y ≤ 7*(q*size x) at bound
  omega

theorem depth_mono {x y : Int} (h : 0 < size x) (l : size x ≤ size y) :
    depth x ≤ depth y := by
  have s := Nat.log2_self_le (show size x≠0 by omega)
  have := (Nat.le_log2 (by omega : size y≠0)).2 (Nat.le_trans s l)
  unfold depth; omega

theorem cost_gap {x y : Int} (h : rank x < rank y) (hx : 0 < size x)
    (bonus_le : bonus (depth x) x ≤ bonus (depth y) y) :
    256*mass x < 256*mass y + size x := by
  have d : 1*denom x ≤ denom y := by
    rw [Nat.one_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have := compare_mass h (by decide) d
  have := denom_small x hx
  omega

theorem phase_gap (b c d : Int) (hb : 0 < b)
    (hc : 7*b ≤ 4*c) (gc : 4*c ≤ 9*b) (hd : d=2*c-b) :
    256*cost c + b ≤ 256*cost b ∨ 256*cost d + c ≤ 256*cost c := by
  obtain ⟨s,h,a,r⟩ := ScaleOrder.cover b.toNat b hb (by omega)
  have t := ScaleOrder.phase s b c d _ _ _ a r hc gc hd
    (ScaleOrder.window h a (by omega))
    (ScaleOrder.window h (by omega) (by omega))
    (ScaleOrder.window h (by omega) (by omega))
  unfold cost
  rcases t with u|u
  · left
    rcases choices c with y|y|y|y <;> rcases choices b with x|x|x|x <;>
      rw [y,x] at u ⊢ <;> omega
  · right
    rcases choices d with z|z|z|z <;> rcases choices c with y|y|y|y <;>
      rw [z,y] at u ⊢ <;> omega

theorem start (a b c d : Int) (hb : a ≠ b) (ac : a+c=2*b) (bd : b+d=2*c)
    (bc : rank b < rank c) (cd : rank c < rank d) :
    mag (b-a) < 5*mag a := by
  apply Int.lt_of_not_ge
  intro u
  have abc : 0 < mag b ∧ 7*mag b ≤ 4*mag c ∧ 4*mag c ≤ 9*mag b ∧
      mag d=2*mag c-mag b := by unfold mag at *; omega
  have sb : 0<size b := by unfold size; omega
  have sc : 0<size c := by unfold size; omega
  have db := depth_mono (y:=c) sb (by unfold size; omega)
  have dc := depth_mono (y:=d) sc (by unfold size; omega)
  have byc := near (n:=depth c) (r:=0) bc sb (by omega) (by omega)
    (by unfold size; omega)
  have cyd := near (n:=depth c) (r:=0) cd sc (by omega) dc (by unfold size; omega)
  have l := no_fall (depth c) b c d bd (by omega) (by omega)
  have mb := (drift _ _ b db).1
  have md := (drift _ _ d dc).1
  have e := cost_gap bc sb (by omega)
  have f := cost_gap cd sc (by omega)
  have := phase_gap _ _ _ abc.1 abc.2.1 abc.2.2.1 abc.2.2.2
  have := cost_bounds _ (mag_nonneg b)
  have := cost_bounds _ (mag_nonneg c)
  have := cost_bounds _ (mag_nonneg d)
  unfold mass size at e f
  omega

/-- In a radial annulus the gap must be divisible by a large power of two. -/
theorem annulus (b c d : Int) (bd : b+d=2*c) (bc : rank b < rank c) (cd : rank c < rank d)
    (k n r : Nat) (large : threshold k (4*r+1) ≤ n)
    (lb : 2^(12*n) ≤ size b) (lc : 2^(12*n) ≤ size c) (ld : 2^(12*n) ≤ size d)
    (ub : size b < 2^(12*(n+r))) (uc : size c < 2^(12*(n+r)))
    (ud : size d < 2^(12*(n+r))) : (4:Int)^k ∣ c-b := by
  have p : 0 < 2^(12*n) := Nat.pow_pos (by decide)
  have dm (x : Int) (l : 2^(12*n) ≤ size x) (u : size x < 2^(12*(n+r))) :
      n ≤ depth x ∧ depth x ≤ n+2*r := by
    have := (Nat.le_log2 (by omega : size x≠0)).2 l
    have := (Nat.log2_lt (by omega : size x≠0)).2 u
    unfold depth; omega
  have nm (x y : Int) (l : 2^(12*n) ≤ size x) (u : size y < 2^(12*(n+r))) :
      size y ≤ 7*(2^(6*(2*r))*size x) := by
    have e := Nat.mul_le_mul_left (2^(6*(2*r))) l
    rw [← Nat.pow_add,show 6*(2*r)+12*n=12*(n+r) by omega] at e
    omega
  have x := near bc (by omega) (dm b lb ub).2 (dm c lc uc).1 (nm b c lb uc)
  have y := near cd (by omega) (dm c lc uc).2 (dm d ld ud).1 (nm c d lc ud)
  exact divisible k n (4*r) b c d bd large (by omega) (by omega)

/-- Outside three short intervals for the gap, a fixed starting term
can only admit gaps in one sparse sublattice. -/
theorem sparse (a b c d : Int) (hb : a ≠ b) (ac : a+c=2*b) (bd : b+d=2*c)
    (bc : rank b < rank c) (cd : rank c < rank d)
    (k : Nat) (large : k + threshold k (4*k+9) ≤ depth a) :
    mag (b-a) < 5*mag a ∧
      ((4:Int)^k ∣ b-a ∨ 2^(12*k)*size b ≤ size a ∨ 2^(12*k)*size c ≤ size a ∨
      2^(12*k)*size d ≤ size a) := by
  have gap := start a b c d hb ac bd bc cd
  refine ⟨gap,?_⟩
  have sa : 0<size a := by unfold size mag at *; omega
  have u : size b ≤ 16*size a ∧ size c ≤ 16*size a ∧ size d ≤ 16*size a := by
    unfold size mag at *; omega
  let n := depth a - k
  have e : n+k=depth a := by unfold n; omega
  obtain ⟨l,h⟩ := level_bounds a sa
  have high : 16*size a < 2^(12*(n+(k+2))) := by
    rw [show 12*(n+(k+2))=12*(depth a+1)+12 by omega,Nat.pow_add]
    omega
  have small (x : Int) (lo : size x < 2^(12*n)) : 2^(12*k)*size x ≤ size a := by
    have := Nat.mul_le_mul_left (2^(12*k)) (Nat.le_of_lt lo)
    rw [← Nat.pow_add,show 12*k+12*n=12*depth a by omega] at this
    omega
  by_cases b0 : size b < 2^(12*n)
  · exact .inr (.inl (small b b0))
  by_cases c0 : size c < 2^(12*n)
  · exact .inr (.inr (.inl (small c c0)))
  by_cases d0 : size d < 2^(12*n)
  · exact .inr (.inr (.inr (small d d0)))
  left
  rw [show b-a=c-b by omega]
  exact annulus b c d bd bc cd k n (k+2)
    (by rw [show 4*(k+2)+1=4*k+9 by omega]; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

#print axioms rank_inj
#print axioms start
#print axioms annulus
#print axioms sparse
end Erdos195.Staged
