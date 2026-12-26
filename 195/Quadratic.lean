import ThinCount
import Record

/-! Stability for the two parity comparisons. -/
namespace Erdos195.Quadratic
open Thin Record
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def Covers {α : Type} (P : α → Prop) (n : Nat) :=
  ∃ f : Nat → α, ∀ x, P x → ∃ j, j < n ∧ f j = x

theorem count {A B : Nat} (R : Nat → Nat → Prop)
    (ex : ∀ a, a < A → ∃ b, b < B ∧ R a b)
    (un : ∀ a c b, a < A → c < A → R a b → R c b → a=c) :
    A ≤ B := by
  simpa using packing (List.range A) List.nodup_range B R
    (fun x h => ex x (List.mem_range.mp h))
    (fun x y z h k => un x y z (List.mem_range.mp h) (List.mem_range.mp k))

def Distinct (f : Nat → Int) (n : Nat) :=
  ∀ u v, u < n → v < n → f u=f v → u=v

theorem top {t : Int → Nat} (inj : Function.Injective t) (L : Nat)
    (P : Int → Prop) (m : Nat) (g : Nat → Int) (dg : Distinct g m)
    (pg : ∀ j, j < m → P (g j) ∧ t (g j) ≤ L) :
    ∃ f : Nat → Int, Distinct f m ∧ (∀ j, j < m → P (f j) ∧ t (f j) ≤ L) ∧
    ∀ j, j < m → ∀ y : Int, P y → t y ≤ L → (f j).natAbs < y.natAbs →
       ∃ k, k < m ∧ f k = y := by
  induction m with
  | zero => exact ⟨g,dg,pg,fun j h => by omega⟩
  | succ m ih =>
    obtain ⟨f,d,p,h⟩ := ih (fun u v a b => dg u v (by omega) (by omega))
      (fun j a => pg j (by omega))
    let Q := fun y => P y ∧ ¬ ∃ j, j < m ∧ f j=y
    have nz : ∃ y, Q y ∧ t y ≤ L := by
      apply Classical.byContradiction
      intro bad
      have z : m+1 ≤ m := by
        apply count (fun a b => f b = g a)
        · intro a ha
          exact Classical.byContradiction fun no => bad ⟨g a,⟨(pg a ha).1,no⟩,(pg a ha).2⟩
        · exact fun a c b ha hc e k => dg a c ha hc (e.symm.trans k)
      omega
    obtain ⟨w,⟨qw,fresh⟩,tw,mx⟩ := maxRankSet t inj Q L nz
    let l := fun j => if j=m then w else f j
    have old : ∀ j, j < m → l j = f j := by intro j hj; simp [l,show j≠m by omega]
    have eq : l m = w := by simp [l]
    refine ⟨l,?_,?_,?_⟩
    · intro u v a b e
      by_cases s : u=m
      · subst u
        by_cases r : v=m
        · omega
        rw [eq,old v (by omega)] at e
        exact False.elim (fresh ⟨v,by omega,e.symm⟩)
      by_cases r : v=m
      · subst v
        rw [old u (by omega),eq] at e
        exact False.elim (fresh ⟨u,by omega,e⟩)
      rw [old u (by omega),old v (by omega)] at e
      exact d u v (by omega) (by omega) e
    · intro j a
      by_cases s : j=m
      · subst j; rw [eq]; exact ⟨qw,tw⟩
      rw [old j (by omega)]
      exact p j (by omega)
    · intro j a y py ty hi
      have z : ∃ k, k < m ∧ f k=y := by
        by_cases s : j=m
        · subst j
          rw [eq] at hi
          exact Classical.byContradiction fun no => Nat.not_lt_of_le (mx y ⟨py,no⟩ ty) hi
        rw [old j (by omega)] at hi
        exact h j (by omega) y py ty hi
      obtain ⟨k,b,c⟩ := z
      exact ⟨k,by omega,(old k b).trans c⟩

/-- A grid of m rows, each with 3m columns. Each row can lose at most m
columns to each of two injective exception maps. -/
theorem grid {m B : Nat} (pos : 0 < m)
    (R : Nat → Nat → Nat → Prop)
    (ex : ∀ j u, j < m → u < 3*m → ∃ z, z < 2*(m*m)+B ∧ R j u z)
    (un : ∀ j u k v z, j < m → u < 3*m → k < m → v < 3*m →
      R j u z → R k v z → j=k ∧ u=v) : m*m ≤ B := by
  have e : ∀ a, a < 3*m*m → a%m < m ∧ a/m < 3*m := by
    intro a h
    exact ⟨Nat.mod_lt a pos,(Nat.div_lt_iff_lt_mul pos).mpr h⟩
  have q : 3*m*m ≤ 2*(m*m)+B := by
    apply count (fun a z => R (a%m) (a/m) z)
    · intro a h
      exact ex _ _ (e a h).1 (e a h).2
    · intro a c b h k r s
      obtain ⟨p,v⟩ := un _ _ _ _ _ (e a h).1 (e a h).2 (e c k).1 (e c k).2 r s
      have := Nat.mod_add_div a m
      rw [p,v,Nat.mod_add_div] at this
      exact this.symm
  rw [Nat.mul_assoc] at q
  omega

def Edge (t : Int → Nat) (M L n : Nat) (r i : Int) (p : Int × Int) :=
  let x := p.1
  let y := p.2
  t y < t x ∧
   ((t x ≤ L ∧ t y ≤ L ∧ M ≤ x.natAbs ∧ M ≤ y.natAbs ∧ x%2=r ∧ y%2≠r) ∨
    (L < t x ∧ L < t y ∧ x.natAbs ≤ 5*n ∧ y.natAbs ≤ 5*n ∧ x%2=i ∧ y%2≠i))

def Hit (t : Int → Nat) (n : Nat) (p : Int × Int) :=
  let a := p.1
  let b := p.2
  (b-a)%2=1 ∧ a.natAbs ≤ n ∧ b.natAbs ≤ n ∧
    t a < t b ∧ t b < t (2*b-a) ∧ t (2*b-a) < t (3*b-2*a)

def decode (t : Int → Nat) (L : Nat) (r i : Int) (p : Int × Int) :=
  if t p.1 ≤ L then
    if r=i then p else (2*p.1-p.2,p.1)
  else (3*p.1-2*p.2,2*p.1-p.2)

def Eligible (M : Nat) (r i x : Int) :=
  M ≤ x.natAbs ∧ (r=i ∨ x%2≠i)

def Candidate (M : Nat) (i x : Int) (u : Nat) (a b : Int) :=
  a%2=i ∧ b%2≠i ∧
    ((x=b ∧ a.natAbs=2*u+i.toNat ∧ a.natAbs<M) ∨
     (x=a ∧ b.natAbs=M+((1-i-M)%2).toNat+2*u ∧ M ≤ a.natAbs))

theorem make {M m : Nat} {r i x : Int} (size : 6*m ≤ M)
    (hi : 0 ≤ i) (ki : i ≤ 1) (e : Eligible M r i x)
    {u : Nat} (hu : u < 3*m) :
    ∃ a b, Candidate M i x u a b ∧
      (a=x ∨ a.natAbs < 6*m) ∧ (b=x ∨ (M ≤ b.natAbs ∧ b.natAbs ≤ M+6*m)) ∧
      x.natAbs < (2*b-a).natAbs ∧ x.natAbs < (3*b-2*a).natAbs := by
  unfold Eligible at e
  by_cases p : x%2=i
  · let y : Int := M + (1-i-M)%2 + 2*u
    refine ⟨x,if x≥0 then -y else y,?_⟩
    unfold Candidate y
    split <;> omega
  · let y : Int := 2*u+i
    refine ⟨if x≥0 then -y else y,x,?_⟩
    unfold Candidate y
    split <;> omega

theorem matchPair {M u v : Nat} {i x y a b : Int}
    (p : Candidate M i x u a b) (q : Candidate M i y v a b) :
    x=y ∧ u=v := by unfold Candidate at *; omega

theorem matchChild {M u v : Nat} {i x a b c d : Int}
    (p : Candidate M i x u a b) (q : Candidate M i x v c d)
    (h : 2*b-a=2*d-c ∨ 3*b-2*a=3*d-2*c) : u=v := by
  unfold Candidate at *
  omega

end Erdos195.Quadratic
