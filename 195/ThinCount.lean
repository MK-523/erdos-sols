import ThinOrder

namespace Erdos195.Thin
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def shift (m : Nat) (x : Int) := (x+(m:Int)).toNat
def side (x : Int) : Nat := if x < 0 then 0 else 1

theorem side_one (x : Int) : side x ≤ 1 := by unfold side; split <;> omega

theorem uniquePair {m u v x y : Nat} (hu : u < m) (hv : v < m)
    (eq : u + m*x = v + m*y) : u=v ∧ x=y := by
  have p : x=y := by
    by_cases e : x<y
    · have := Nat.mul_le_mul_left m (show x+1 ≤ y by omega)
      rw [Nat.mul_add,Nat.mul_one] at this
      omega
    by_cases f : y<x
    · have := Nat.mul_le_mul_left m (show y+1 ≤ x by omega)
      rw [Nat.mul_add,Nat.mul_one] at this
      omega
    omega
  subst y
  omega

namespace Chain
variable {F H : Nat → Nat} (s : Chain F H)

def Col (i : Nat) (b : Int) (v : Nat) :=
  let m := s.cap i
  (b.natAbs ≤ m ∧ v=shift m b) ∨
    ∃ z, 0 < z ∧ (s.layer i).block.code b.natAbs z ∧ v=width m + 2*(z-1) + side b

def Label (i : Nat) (a b : Int) (z : Nat) :=
  a.natAbs ≤ s.cap i ∧
    ∃ v, s.Col i b v ∧ z = shift (s.cap i) a + width (s.cap i) * v

theorem colInj {i v : Nat} {b c : Int}
    (h : s.Col i b v) (k : s.Col i c v) : b=c := by
  simp only [Col,shift,width] at h k
  rcases h with ⟨a,u⟩|⟨z,p,j,w⟩ <;> rcases k with ⟨d,t⟩|⟨r,q,l,g⟩
  · omega
  · omega
  · omega
  · have := side_one b
    have := side_one c
    have eq : r=z := by omega
    subst r
    have := (s.layer i).block.unique _ _ _ j l
    unfold side at w g
    split at w <;> split at g <;> omega

theorem labelInj {i z : Nat} {a b c d : Int}
    (h : s.Label i a b z) (u : s.Label i c d z) : a=c ∧ b=d := by
  obtain ⟨p,x,v,e⟩ := h
  obtain ⟨q,y,w,f⟩ := u
  have eq := uniquePair (m:=width (s.cap i)) (by unfold shift width; omega)
    (by unfold shift width; omega) (e.symm.trans f)
  have a1 := eq.1
  have a2 := eq.2
  subst y
  unfold shift at a1
  exact ⟨by omega,s.colInj v w⟩

def size (i N : Nat) :=
  let m := s.cap i
  width m * (width m + 2*(F N / price m i))

theorem affordable (mono : Mono F) {i N : Nat} (p : s.radius i ≤ N) :
    s.size i N * (i+1) ≤ F N := by
  let m := s.cap i
  let v := F N / price m i
  have a : width m * width m * (2*(i+1)) ≤ F N :=
    Nat.le_trans (s.layer i).room (mono _ _ p)
  have b : v * (2 * width m * (2*(i+1))) ≤ F N :=
    Nat.div_mul_le_self _ _
  have e : width m * (2*v) * (2*(i+1)) = v * (2 * width m * (2*(i+1))) := by
    ac_rfl
  rw [←e] at b
  rw [show 2*(i+1) = (i+1)+(i+1) by omega, Nat.mul_add] at a b
  change width m * (width m + 2*v) * (i+1) ≤ F N
  rw [Nat.mul_add (width m) (width m),Nat.add_mul]
  omega

theorem labelExists (mono : Mono F) {i N : Nat} {a b c d : Int}
    (cut : N < s.radius (i+1)) (box : d.natAbs ≤ N)
    (ac : a+c=2*b) (bd : b+d=2*c)
    (ab : BandKey.rank s.w a < BandKey.rank s.w b)
    (bc : BandKey.rank s.w b < BandKey.rank s.w c)
    (cd : BandKey.rank s.w c < BandKey.rank s.w d) :
    ∃ z, z < s.size i N ∧ s.Label i a b z := by
  let m := s.cap i
  obtain ⟨p,q⟩ := s.exit ac bd ab bc cd
  have kd := s.earlier (x:=d) (i:=i+1) (s.inn (by omega))
  have ha : a.natAbs ≤ m := s.small (by omega)
  have aux : ∃ v, v < width m + 2*(F N / price m i) ∧ s.Col i b v := by
    by_cases h : s.idx b < i
    · have hb : b.natAbs ≤ m := s.small h
      exact ⟨shift m b,by unfold shift width; omega,Or.inl ⟨hb,rfl⟩⟩
    have e : s.idx b=i := by omega
    have kb := s.mem b
    rw [e] at kb
    have no : ¬s.inside i d.natAbs := fun u => by have := s.earlier (x:=d) u; omega
    obtain ⟨z,l,r,cod⟩ := (s.layer i).block.charge _ _ kb no
      (by unfold m at ha; omega) (by unfold m at ha; omega)
    have v : z ≤ F N / price m i :=
      Nat.le_trans r (Nat.div_le_div_right (mono _ _ box))
    exact ⟨width m + 2*(z-1)+side b,by have := side_one b; omega,Or.inr ⟨z,l,cod,rfl⟩⟩
  obtain ⟨v,lt,hv⟩ := aux
  refine ⟨shift m a + width m * v,?_,ha,v,hv,rfl⟩
  have bound := Nat.mul_le_mul_left (width m) (show v+1 ≤ _ from lt)
  rw [Nat.mul_add (width m) v,Nat.mul_one] at bound
  have xs : shift m a < width m := by unfold shift width; omega
  change shift m a + width m * v < width m * (width m + 2*(F N / price m i))
  omega

theorem bracket {K N : Nat} (h : s.radius K ≤ N) :
    ∃ i, K ≤ i ∧ s.radius i ≤ N ∧ N < s.radius (i+1) := by
  suffices q : ∀ d i : Nat, i + d = N → K ≤ i → s.radius i ≤ N →
      ∃ j, K ≤ j ∧ s.radius j ≤ N ∧ N < s.radius (j+1) from
    q (N-K) K (by have := s.high K; omega) (Nat.le_refl _) h
  intro d
  induction d with
  | zero =>
    intro i e k r
    exact ⟨i,k,r,by have := s.high (i+1); omega⟩
  | succ d ih =>
    intro i e k r
    by_cases p : N < s.radius (i+1)
    · exact ⟨i,k,r,p⟩
    · exact ih (i+1) (by omega) (by omega) (by omega)

end Chain

theorem packing {α : Type} (l : List α) (nd : l.Nodup) (B : Nat) (P : α → Nat → Prop)
    (label : ∀ x ∈ l, ∃ z, z < B ∧ P x z)
    (unique : ∀ x y z, x ∈ l → y ∈ l → P x z → P y z → x=y) :
    l.length ≤ B := by
  induction l generalizing B P with
  | nil => simp
  | cons a l ih =>
    obtain ⟨m,p,r⟩ := label a (by simp)
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
    let Q := fun x z => ∃ y, P x y ∧ y ≠ m ∧ (if y < m then y else y-1) = z
    have sub : ∀ x ∈ l, ∃ z, z < B-1 ∧ Q x z := by
      intro x u
      obtain ⟨y,h,k⟩ := label x (List.mem_cons_of_mem _ u)
      have ne : y ≠ m := by
        intro e
        subst y
        have eq := unique a x m (by simp) (List.mem_cons_of_mem _ u) r k
        exact fresh (eq.symm ▸ u)
      exact ⟨if y<m then y else y-1,by split <;> omega,y,k,ne,rfl⟩
    have key : ∀ x y z, x ∈ l → y ∈ l → Q x z → Q y z → x=y := by
      rintro x y z u v ⟨b,c,d,e⟩ ⟨f,g,h,i⟩
      have q : b=f := by split at e <;> split at i <;> omega
      subst f
      exact unique x y b (List.mem_cons_of_mem _ u) (List.mem_cons_of_mem _ v) c g
    have := ih distinct (B-1) Q sub key
    rw [List.length_cons]
    omega

def Counts (f : Nat → Int) (F : Nat → Nat) : Prop :=
  ∀ K : Nat, ∃ L : Nat, ∀ N : Nat, L ≤ N →
    ∀ l : List (Int × Int), l.Nodup →
    (∀ x ∈ l, Shell.InBox f N x.1 x.2) → l.length*K ≤ F N

theorem sublinear {F : Nat → Nat} (mono : Mono F) (div : Divergence F)
    (large : Large F) (H : Nat → Nat) :
    ∃ f : Nat → Int, Function.Injective f ∧ (∀ x, ∃ i, f i=x) ∧
      Shell.FiveFree f ∧ Counts f F ∧
      ∀ i j k l, i < j → j < k → k < l → Merge.AP (f i) (f j) (f k) (f l) →
        H (f i).natAbs + 2*(f i).natAbs < (f j-f i).natAbs := by
  let s := chain mono div large H
  obtain ⟨f,inj,onto,g⟩ := Merge.enumerate _ (BandKey.inj s.w s.big)
  refine ⟨f,inj,onto,?_,?_,fun i j k l u v w h =>
    s.stepBound h.2.1 h.2.2 (g _ _ u) (g _ _ v) (g _ _ w)⟩
  · intro i j k l m u v w y h e
    have p := s.stepBound h.2.1 h.2.2 (g _ _ u) (g _ _ v) (g _ _ w)
    have q := s.stepBound e.2.1 e.2.2 (g _ _ v) (g _ _ w) (g _ _ y)
    have r := h.2.1
    omega
  · intro K
    refine ⟨s.radius K,?_⟩
    intro N hn l nd h
    obtain ⟨i,ki,r,b⟩ := s.bracket hn
    have cap : l.length ≤ s.size i N := by
      apply packing l nd _ (fun x z => s.Label i x.1 x.2 z)
      · intro x hx
        obtain ⟨a,j,k,m,u,v,w,ha,hj,p,_,_,_,d⟩ := h x hx
        rw [←ha,←hj] at p ⊢
        exact s.labelExists mono b d p.2.1 p.2.2 (g _ _ u) (g _ _ v) (g _ _ w)
      · intro x y z _ _ j k
        have e := s.labelInj j k
        exact Prod.ext e.1 e.2
    exact Nat.le_trans (Nat.mul_le_mul cap (show K ≤ i+1 by omega)) (s.affordable mono r)

#print axioms sublinear
end Erdos195.Thin
