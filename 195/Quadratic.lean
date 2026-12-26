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

theorem classify {t : Int → Nat} {M m L n : Nat} {r i x : Int}
    (inj : Function.Injective t) (old : ∀ a b : Int, a.natAbs < 6*m → M ≤ b.natAbs → t a < t b)
    (hr : 0 ≤ r) (kr : r ≤ 1)
    (core : ∀ a : Int, a.natAbs ≤ M+6*m → t a ≤ L)
    (bound : ∀ a, t a ≤ L → a.natAbs ≤ n)
    (e : Eligible M r i x) (tx : t x ≤ L)
    {a b : Int} {u : Nat} (cand : Candidate M i x u a b)
    (aa : a=x ∨ a.natAbs < 6*m)
    (bb : b=x ∨ (M ≤ b.natAbs ∧ b.natAbs ≤ M+6*m))
    (hc : x.natAbs < (2*b-a).natAbs) (hd : x.natAbs < (3*b-2*a).natAbs) :
    (Eligible M r i (2*b-a) ∧ t (2*b-a) ≤ L) ∨
    (Eligible M r i (3*b-2*a) ∧ t (3*b-2*a) ≤ L) ∨
    Hit t n (a,b) ∨ ∃ p, Edge t M L n r i p ∧ decode t L r i p = (a,b) := by
  unfold Eligible at e
  unfold Candidate at cand
  have ta : t a ≤ L := by rcases aa with h|h; rw [h]; exact tx; exact core _ (by omega)
  have tb : t b ≤ L := by rcases bb with h|h; rw [h]; exact tx; exact core _ h.2
  have mb : M ≤ b.natAbs := by omega
  have na := bound _ ta
  have nb := bound _ tb
  by_cases d : t (3*b-2*a) ≤ L
  · exact .inr (.inl ⟨by unfold Eligible; omega,d⟩)
  by_cases ab : t a < t b
  · by_cases c : t (2*b-a) ≤ L
    · by_cases same : r=i
      · exact .inl ⟨by unfold Eligible; omega,c⟩
      right; right
      by_cases bc : t b < t (2*b-a)
      · exact .inl ⟨by omega,na,nb,ab,bc,Nat.lt_of_le_of_lt c (Nat.lt_of_not_ge d)⟩
      have ne : t b ≠ t (2*b-a) := fun h => by have := inj h; omega
      refine .inr ⟨(b,2*b-a),⟨by change t (2*b-a)<t b; omega,
        .inl ⟨tb,c,mb,by omega,by omega,by omega⟩⟩,?_⟩
      simp [decode,tb,same] <;> omega
    · right; right
      by_cases cd : t (2*b-a) < t (3*b-2*a)
      · exact .inl ⟨by omega,na,nb,ab,Nat.lt_of_le_of_lt tb (Nat.lt_of_not_ge c),cd⟩
      have ne : t (2*b-a) ≠ t (3*b-2*a) := fun h => by have := inj h; omega
      refine .inr ⟨(2*b-a,3*b-2*a),⟨by change t (3*b-2*a)<t (2*b-a); omega,
        .inr ⟨Nat.lt_of_not_ge c,Nat.lt_of_not_ge d,by omega,by omega,by omega,by omega⟩⟩,?_⟩
      simp [decode,c] <;> omega
  · have ne : t a ≠ t b := fun h => by have := inj h; omega
    have small : ¬a.natAbs < 6*m := fun h => ab (old a b h mb)
    have same : r=i := by omega
    right; right; right
    exact ⟨(a,b),⟨by change t b<t a; omega,.inl ⟨ta,tb,by omega,mb,by omega,by omega⟩⟩,
      by simp [decode,ta,same]⟩

def Ticket (m : Nat) (f : Nat → Int) (out : Nat → Int × Int)
    (j : Nat) (a b : Int) (z : Nat) :=
    (∃ k, k<m ∧ f k=2*b-a ∧ z=k+m*j) ∨
    (∃ k, k<m ∧ f k=3*b-2*a ∧ z=m*m+(k+m*j)) ∨
    (∃ k, out k=(a,b) ∧ z=2*(m*m)+k)

theorem square {m j k : Nat} (a : j<m) (b : k<m) : k+m*j < m*m := by
  have := Nat.mul_le_mul_left m (show j+1 ≤ m by omega)
  rw [Nat.mul_succ] at this
  omega

theorem single {m M : Nat} {i : Int} {f : Nat → Int} {out : Nat → Int × Int}
    (dist : Distinct f m)
    {j u k v z : Nat} (hj : j<m) (hk : k<m)
    {a b c d : Int} (p : Candidate M i (f j) u a b) (q : Candidate M i (f k) v c d)
    (s : Ticket m f out j a b z) (w : Ticket m f out k c d z) :
    j=k ∧ u=v := by
  rcases s with ⟨l,hl,el,zl⟩|⟨l,hl,el,zl⟩|⟨l,el,zl⟩
  · have sl := square hj hl
    rcases w with ⟨h,hh,eh,zh⟩|⟨h,hh,eh,zh⟩|⟨h,eh,zh⟩
    · obtain ⟨rfl,rfl⟩ := uniquePair hl hh (zl.symm.trans zh)
      exact ⟨rfl,matchChild p q (.inl (el.symm.trans eh))⟩
    · omega
    · omega
  · have sl := square hj hl
    rcases w with ⟨h,hh,eh,zh⟩|⟨h,hh,eh,zh⟩|⟨h,eh,zh⟩
    · have := square hk hh; omega
    · obtain ⟨rfl,rfl⟩ := uniquePair hl hh (show l+m*j=h+m*k by omega)
      exact ⟨rfl,matchChild p q (.inr (el.symm.trans eh))⟩
    · omega
  · rcases w with ⟨h,hh,eh,zh⟩|⟨h,hh,eh,zh⟩|⟨h,eh,zh⟩
    · have := square hk hh; omega
    · have := square hk hh; omega
    · have eq : l=h := by omega
      subst h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (el.symm.trans eh)
      have key := matchPair p q
      exact ⟨dist _ _ hj hk key.1,key.2⟩

/-- Any lists covering all ordered odd-step progressions with first two
values in the box and all comparisons violating the proposed parities have
combined size at least m squared. The lists may contain duplicates. -/
theorem quadratic {t : Int → Nat} {M m L n E H : Nat} {r i : Int}
    (inj : Function.Injective t) (pos : 0<m) (size : 6*m ≤ M)
    (old : ∀ a b : Int, a.natAbs < 6*m → M ≤ b.natAbs → t a < t b)
    (core : ∀ a : Int, a.natAbs ≤ M+6*m → t a ≤ L)
    (bound : ∀ a, t a ≤ L → a.natAbs ≤ n)
    (hr : 0 ≤ r) (kr : r ≤ 1) (hi : 0 ≤ i) (ki : i ≤ 1)
    (edges : Covers (Edge t M L n r i) E) (hits : Covers (Hit t n) H) :
    m*m ≤ E+H := by
  obtain ⟨inv,ei⟩ := edges
  obtain ⟨ap,ha⟩ := hits
  let out := fun k : Nat => if k<E then decode t L r i (inv k) else ap (k-E)
  let g := fun j : Nat => (M:Int) + (1-i-M)%2 + 2*j
  have dg : Distinct g m := by intro u v hu hv e; unfold g at e; omega
  have pg : ∀ j, j<m → Eligible M r i (g j) ∧ t (g j) ≤ L := by
    intro j h
    refine ⟨?_,core _ ?_⟩ <;> simp only [Eligible,g] <;> omega
  obtain ⟨f,df,pf,high⟩ := top inj L _ m g dg pg
  apply grid pos (fun j u z => ∃ a b, Candidate M i (f j) u a b ∧ Ticket m f out j a b z)
  · intro j u hj hu
    obtain ⟨e,tx⟩ := pf j hj
    obtain ⟨a,b,p,aa,bb,c,d⟩ := make size hi ki e hu
    rcases classify inj old hr kr core bound e tx p aa bb c d with
      ⟨q,h⟩|⟨q,h⟩|hit|⟨w,invw,eq⟩
    · obtain ⟨k,hk,eq⟩ := high j hj _ q h c
      have := square hj hk
      exact ⟨k+m*j,by omega,a,b,p,.inl ⟨k,hk,eq,rfl⟩⟩
    · obtain ⟨k,hk,eq⟩ := high j hj _ q h d
      have := square hj hk
      exact ⟨m*m+(k+m*j),by omega,a,b,p,.inr (.inl ⟨k,hk,eq,rfl⟩)⟩
    · obtain ⟨k,hk,eq⟩ := ha _ hit
      refine ⟨2*(m*m)+(E+k),by omega,a,b,p,.inr (.inr ⟨E+k,?_,rfl⟩)⟩
      simp [out,eq,show ¬ E+k<E by omega]
    · obtain ⟨k,hk,fk⟩ := ei _ invw
      refine ⟨2*(m*m)+k,by omega,a,b,p,.inr (.inr ⟨k,?_,rfl⟩)⟩
      simp [out,hk,fk,eq]
  · rintro j u k v z hj _ hk _ ⟨a,b,p,s⟩ ⟨c,d,q,w⟩
    exact single df hj hk p q s w

/-- At arbitrarily remote cutoffs the conclusion applies simultaneously to
all four choices, even without hypotheses on the form of the enumeration. -/
theorem remote {t : Int → Nat} (inj : Function.Injective t)
    (m N : Nat) (pos : 0<m) :
    ∃ M L n : Nat, N < M ∧ (∀ x : Int, x.natAbs ≤ M+6*m → t x ≤ L) ∧
      (∀ x, t x ≤ L → x.natAbs ≤ n) ∧
      ∀ r i : Int, 0 ≤ r → r ≤ 1 → 0 ≤ i → i ≤ 1 →
        ∀ E H, Covers (Edge t M L n r i) E → Covers (Hit t n) H → m*m ≤ E+H := by
  have bounded : ∀ k : Nat, ∃ L : Nat, ∀ u : Int, u.natAbs ≤ k → t u ≤ L := by
    intro k
    induction k with
    | zero =>
      refine ⟨t 0,?_⟩
      intro u h
      have : u=0 := by omega
      subst u
      omega
    | succ k ih =>
      obtain ⟨L,h⟩ := ih
      refine ⟨L + t (k+1:Int) + t (-(k+1:Int)),?_⟩
      intro u hu
      by_cases m : u.natAbs ≤ k
      · have := h u m
        omega
      · rcases show u=(k+1:Int) ∨ u= -(k+1:Int) by omega with eq|eq <;> rw [eq] <;> omega
  obtain ⟨K,p⟩ := bounded (6*m)
  obtain ⟨v,_,_,mx⟩ := maxRankSet t inj (fun _ => True) K ⟨0,trivial,p 0 (by omega)⟩
  let M := N+v.natAbs+6*m+1
  have old : ∀ a b : Int, a.natAbs < 6*m → M ≤ b.natAbs → t a < t b := by
    intro a b ha hb
    have := p a (by omega)
    by_cases h : t b ≤ K
    · have := mx b trivial h; unfold M at hb; omega
    · omega
  obtain ⟨L,core⟩ := bounded (M+6*m)
  obtain ⟨w,_,_,cap⟩ := maxRankSet t inj (fun _ => True) L ⟨0,trivial,core 0 (by omega)⟩
  have bound := fun x => cap x trivial
  refine ⟨M,L,w.natAbs,by unfold M; omega,core,bound,?_⟩
  intro r i hr kr hi ki E H
  exact quadratic inj pos (by unfold M; omega) old core bound hr kr hi ki

#print axioms quadratic
#print axioms remote
end Erdos195.Quadratic
