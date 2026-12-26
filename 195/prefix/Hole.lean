import Prefix

/-!
Dilation and arbitrary large prefixes. The only computation imported
from Prefix is the kernel theorem 'impossible'.
-/
namespace Erdos195.Prefix

def WeakFree (p : Nat → Nat) : Prop := ∀ a b : Int, a ≠ b →
    p (2*a+1).natAbs ≤ p (2*b+1).natAbs →
    p (2*b+1).natAbs ≤ p (2*(2*b-a)+1).natAbs →
    p (2*(2*b-a)+1).natAbs ≤ p (2*(3*b-2*a)+1).natAbs → False

private theorem odd_embed (k : Nat) (h : k%2=1) (z : Int) :
    (2*((k : Int)*z+(k : Int)/2)+1).natAbs = k*(2*ix z+1) := by
  have e : 2*((k : Int)*z+(k : Int)/2)+1 = (k : Int)*(2*z+1) := by
    rw [Int.mul_add (k : Int),Int.mul_left_comm (k : Int) 2 z,Int.mul_one]
    omega
  rw [e,Int.natAbs_mul,Int.natAbs_natCast]
  congr 1
  unfold ix
  omega

theorem inversion (p : Nat → Nat) (inj : Function.Injective p) (free : WeakFree p)
    (k : Nat) (odd : k%2=1) :
    ∃ i j : Nat, i < 69 ∧ 69 ≤ j ∧ j ≤ 342 ∧ p (k*(2*j+1)) < p (k*(2*i+1)) := by
  let t (i : Nat) := p (k*(2*i+1))
  have it : Function.Injective t := by
    intro i j eq
    have := Nat.eq_of_mul_eq_mul_left (show 0 < k by omega) (inj eq)
    omega
  apply Classical.byContradiction
  intro no
  apply impossible
  refine ⟨t,it,?_,?_⟩
  · intro i j hi hj lj
    have ne : t i ≠ t j := fun e => by have := it e; omega
    have nlt : ¬ t j < t i := fun q => no ⟨i,j,hi,hj,lj,q⟩
    omega
  · intro a b ab u v w
    let f (z : Int) := (k : Int)*z+(k : Int)/2
    have ne : f a ≠ f b := by
      intro e
      unfold f at e
      exact ab (Int.eq_of_mul_eq_mul_left (show (k : Int) ≠ 0 by omega) (by omega))
    have c : 2*f b-f a = f (2*b-a) := by
      unfold f
      rw [Int.mul_sub,Int.mul_left_comm (k : Int) 2 b]
      omega
    have d : 3*f b-2*f a = f (3*b-2*a) := by
      unfold f
      rw [Int.mul_sub,Int.mul_left_comm (k : Int) 3 b,Int.mul_left_comm (k : Int) 2 a]
      omega
    have ex := free (f a) (f b) ne
    rw [c,d] at ex
    unfold f at ex
    simp only [odd_embed k odd] at ex
    exact ex u v w

theorem hole (p : Nat → Nat) (inj : Function.Injective p) (free : WeakFree p)
    (n : Nat) (big : n ≥ 9600) :
    ∃ i j : Nat, i < n ∧ n ≤ j ∧ j < 6*n ∧ p (2*j+1) < p (2*i+1) := by
  let k := 2*(n/138)+1
  obtain ⟨i,j,h,g,l,w⟩ := inversion p inj free k (by unfold k; omega)
  have a := Nat.mul_le_mul_left k (show 2*i+1 ≤ 137 by omega)
  have b := Nat.mul_le_mul_left k (show 139 ≤ 2*j+1 by omega)
  have c := Nat.mul_le_mul_left k (show 2*j+1 ≤ 685 by omega)
  have hk : k = 2*(n/138)+1 := rfl
  have u : k*(2*i+1) = 2*(k*i + n/138)+1 := by rw [Nat.mul_add,Nat.mul_left_comm k 2]; omega
  have v : k*(2*j+1) = 2*(k*j + n/138)+1 := by rw [Nat.mul_add,Nat.mul_left_comm k 2]; omega
  rw [u,v] at w
  exact ⟨k*i + n/138,k*j + n/138,by omega,by omega,by omega,w⟩


/-- Narrowing the stride range makes both endpoints determine the stride. -/
def stride (n : Nat) (i : Fin (n/60000)) : Nat := 2*(n/138 + i.val)+1

private theorem recover {k l x y : Nat} (e : k*(2*x+1) = l*(2*y+1))
    (s : 683*l < 685*k) (a : x ≤ 342) (b : y < x) : False := by
  have first := Nat.mul_le_mul_left k (show 2*y+1+2 ≤ 2*x+1 by omega)
  have third := Nat.mul_le_mul_left k (show 2*y+1 ≤ 683 by omega)
  have strict := Nat.mul_lt_mul_of_pos_right s (show 0 < 2*y+1 by omega)
  rw [Nat.mul_add k (2*y+1)] at first
  rw [Nat.mul_assoc,Nat.mul_assoc] at strict
  omega

private theorem identify {n : Nat} (i j : Fin (n/60000))
    {x y : Nat} (a : x ≤ 342) (b : y ≤ 342)
    (e : stride n i*(2*x+1) = stride n j*(2*y+1)) : i = j := by
  have := i.isLt
  have := j.isLt
  have s : 683 * stride n j < 685 * stride n i := by unfold stride; omega
  have r : 683 * stride n i < 685 * stride n j := by unfold stride; omega
  have eq : x = y := by
    have one : ¬y<x := fun q => recover e s a q
    have two : ¬x<y := fun q => recover e.symm r b q
    omega
  subst y
  have := Nat.eq_of_mul_eq_mul_right (show 0 < 2*x+1 by omega) e
  unfold stride at this
  exact Fin.ext (by omega)

theorem many (p : Nat → Nat) (inj : Function.Injective p) (free : WeakFree p)
    (n : Nat) :
    ∃ a b : Fin (n/60000) → Nat, Function.Injective a ∧ Function.Injective b ∧
      ∀ i, a i < n ∧ n ≤ b i ∧ b i < 6*n ∧ p (2*b i + 1) < p (2*a i+1) := by
  let G := Fin (n/60000)
  have pick (i : G) := inversion p inj free (stride n i) (by unfold stride; omega)
  let x (i : G) := Classical.choose (pick i)
  let y (i : G) := Classical.choose (Classical.choose_spec (pick i))
  have good (i : G) : x i < 69 ∧ 69 ≤ y i ∧ y i ≤ 342 ∧
      p (stride n i*(2*y i+1)) < p (stride n i*(2*x i+1)) :=
    Classical.choose_spec (Classical.choose_spec (pick i))
  let u (i : G) (z : Nat) := stride n i * z + n/138 + i.val
  have eq (i : G) (z : Nat) : stride n i*(2*z+1) = 2*u i z+1 := by
    rw [Nat.mul_add,Nat.mul_left_comm (stride n i) 2]
    unfold u stride
    omega
  have one (v : G → Nat) (l : ∀ i, v i ≤ 342) :
      Function.Injective (fun i => u i (v i)) := by
    intro i j h
    change u i (v i) = u j (v j) at h
    apply identify i j (l i) (l j)
    rw [eq,eq,h]
  refine ⟨fun i => u i (x i),fun i => u i (y i),
    one x (fun i => by have := (good i).1; omega),one y (fun i => (good i).2.2.1),?_⟩
  intro i
  obtain ⟨hx,hy,ly,d⟩ := good i
  have A := Nat.mul_le_mul_left (stride n i) (show 2*x i+1 ≤ 137 by omega)
  have B := Nat.mul_le_mul_left (stride n i) (show 139 ≤ 2*y i+1 by omega)
  have C := Nat.mul_le_mul_left (stride n i) (show 2*y i+1 ≤ 685 by omega)
  rw [eq] at A B C
  rw [eq,eq] at d
  have s : stride n i = 2*(n/138+i.val)+1 := rfl
  have := i.isLt
  change u i (x i) < n ∧ n ≤ u i (y i) ∧ u i (y i) < 6*n ∧ _
  exact ⟨by omega,by omega,by omega,d⟩

#print axioms many
#print axioms inversion
#print axioms hole
end Erdos195.Prefix
