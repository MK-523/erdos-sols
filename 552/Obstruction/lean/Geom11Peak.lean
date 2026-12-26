import Geom11Project
import Geom11Scale
namespace Square.Geom
open Square.Fault Classical
variable {α β : Type} {q h b t F k c : Nat} {I : α → β → Prop}
  {B X A : List α} {D Y C : List β}

variable {L : Nat}

noncomputable def peaks (L : Nat) (I : α → β → Prop) (B X : List α) (D : List β) :=
  part (B++X) (fun x => L < wt (rev I) D x)

theorem peak_mem (s : Partition q b B X) {x : α} :
    x ∈ peaks L I B X D ↔ L < wt (rev I) D x := by
  simp only [peaks,memPart,s.cover,true_and]

theorem nPeak (s : Partition q b B X) : (peaks L I B X D).Nodup := ndPart s.nd _

theorem peak_count (p : Plane q I) (s : Partition q b B X) (r : Partition q b D Y)
    (u : Budget h F I B X D) (v : Budget h F (rev I) D Y B)
    (a : Scale q h b t F L) {x : α} (hx : x ∈ peaks L I B X D) :
    wt (rev I) Y x ≤ L ∧ q+1-L≤wt (rev I) D x := by
  have eq := wt_all p.dual r.nd r.cover x
  rw [wt_add] at eq
  change wt (rev I) D x + wt (rev I) Y x = q+1 at eq
  have high := (peak_mem s).mp hx
  have few := a.split (Nat.add_comm _ _ |>.trans eq)
    (exposure p s r u v a.shift x) high
  exact ⟨few,by omega⟩

theorem peak_upper (p : Plane q I) (s : Partition q b B X) (r : Partition q b D Y)
    (u : Budget h F I B X D) (v : Budget h F (rev I) D Y B)
    (a : Scale q h b t F L) : (peaks L I B X D).length ≤ 2*h := by
  apply Nat.le_of_not_gt
  intro more
  let P := (peaks L I B X D).take (2*h)
  have np : P.Nodup := (nPeak s).take
  have sub : P ⊆ peaks L I B X D := List.take_subset _ _
  have ln : P.length = 2*h := by simp [P,Nat.min_eq_left (Nat.le_of_lt more)]
  have bnd := weighted p np r.nd r.cover r.gone (M:=1) (fun _ => 1) (fun _ _ => Nat.le_refl _)
  simp only [Nat.mul_one,S_const,Nat.one_mul,r.lb,ln,swapWeight I P D] at bnd
  have hle : S P (fun _ => q+1-L) ≤ S P (wt (rev I) D) :=
    S_le fun _ hx => (peak_count p s r u v a (sub hx)).2
  rw [S_const,ln] at hle
  exact a.upper (Nat.le_trans hle bnd)

private theorem gap (p : Plane q I) (s : Partition q b B X) (r : Partition q b D Y)
    (a : Scale q h b t F L) {f : α → Nat}
    (fc : ∀ z ∈ X, wt (rev I) D z ≤ h+f z)
    {y : β} (dy : y ∈ D) (light : wt I B y ≤ L)
    (miss : ∀ x, I x y → wt (rev I) D x ≤ L) :
    q ≤ 2*S (part (B++X) (fun z => I z y)) f := by
  let T := part (B++X) (fun z => I z y)
  have ty : T.length=q+1 := wt_all p s.nd s.cover y
  have charge : S T (wt (rev I) D) ≤
      S T (fun z => h + f z + (if z ∈ B then L else 0)) := by
    refine S_le fun z hz => ?_
    by_cases zb : z ∈ B
    · have le := miss z (memPart.mp hz).2
      rw [if_pos zb]; omega
    have le := fc z ((List.mem_append.mp (s.cover z)).resolve_left zb)
    omega
  have cnt : S T (fun z => if z ∈ B then L else 0) = wt I B y * L := by
    have nt : T.Nodup := ndPart s.nd _
    have eq : (part T (fun z => z ∈ B)).Perm (part B (fun z => I z y)) :=
      (List.perm_ext_iff_of_nodup (ndPart nt _) (ndPart s.gone _)).mpr
        (fun z => by simp only [T,memPart,s.cover,true_and,and_comm])
    rw [← S_part T (fun z => z ∈ B) (fun _ => L),S_const,eq.length_eq]
    rfl
  have pr : S T (wt (rev I) D) = b+q := by
    simpa only [r.lb,if_pos dy] using project p s.nd s.cover r.gone y
  rw [pr,S_add,S_add,S_const,ty,cnt,Nat.mul_comm (q+1) h] at charge
  have lh := Nat.mul_le_mul_right L light
  have := a.shift
  have := a.tmax
  have := a.stack
  have := a.large
  have le := Nat.mul_le_mul_left L (show 1≤L by have := a.hmin; have := a.square; omega)
  rw [Nat.mul_one] at le
  unfold T at *
  omega


theorem peak_lower (p : Plane q I) (s : Partition q b B X) (r : Partition q b D Y)
    (u : Budget h F I B X D) (v : Budget h F (rev I) D Y B)
    (a : Scale q h b t F L) : h ≤ (peaks L I B X D).length := by
  let H := peaks L I B X D
  let K := peaks L (rev I) D Y B
  let U := part D (fun y => wt I B y ≤ L ∧ ∀ x, I x y → wt (rev I) D x ≤ L)
  have nU : U.Nodup := ndPart r.gone _
  have upper : K.length ≤ 2*h := peak_upper p.dual r s v u a
  have cap : U.length*q ≤ 2*(L*F) := by
    obtain ⟨f,_,sf,fc⟩ := u
    have bound : S U (fun _ => q) ≤
        S U (fun y => 2*S (part (B++X) (fun z => I z y)) f) := by
      refine S_le fun y hy => ?_
      obtain ⟨dy,l,m⟩ := memPart.mp hy
      exact gap p s r a (fun z hz => (fc z hz).1) dy l m
    rw [S_const,S_mul,partWeight] at bound
    have lt : S (B++X) (fun x => wt (rev I) U x * f x) ≤ S (B++X) (fun x => L*f x) := by
      refine S_le fun x _ => Nat.mul_le_mul_right _ ?_
      by_cases w : wt (rev I) D x ≤ L
      · refine Nat.le_trans ?_ w
        apply (ndPart nU (I x)).length_le_of_subset
        intro y hy
        exact memPart.mpr ⟨(memPart.mp (memPart.mp hy).1).1,(memPart.mp hy).2⟩
      · have e : part U (I x) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro y hy
          exact w ((memPart.mp (memPart.mp hy).1).2.2 x (memPart.mp hy).2)
        change (part U (I x)).length ≤ L
        rw [e]; exact Nat.zero_le _
    rw [S_mul] at lt
    exact Nat.le_trans bound (Nat.mul_le_mul_left 2
      (Nat.le_trans lt (Nat.mul_le_mul_left L sf)))
  have cover : S D (fun _ => 1) ≤
      S D (fun y => wt I H y + (if y ∈ K then 1 else 0) + (if y ∈ U then 1 else 0)) := by
    refine S_le fun y hy => ?_
    by_cases heavy : L < wt I B y
    · have yes : y ∈ K := (peak_mem r).mpr heavy
      rw [if_pos yes]; omega
    by_cases missed : ∀ x, I x y → wt (rev I) D x ≤ L
    · have yes : y ∈ U := memPart.mpr ⟨hy,Nat.le_of_not_gt heavy,missed⟩
      rw [if_pos yes]; omega
    obtain ⟨x,xy,high⟩ := Classical.not_forall.mp missed |>.imp fun _ e => Classical.not_imp.mp e
    have mem : x ∈ part H (fun x => I x y) :=
      memPart.mpr ⟨(peak_mem s).mpr (Nat.lt_of_not_ge high),xy⟩
    have pos : 0<wt I H y := List.length_pos_of_mem mem
    omega
  have kcnt : S D (fun y => if y ∈ K then 1 else 0) ≤ K.length := by
    rw [← S_part D (fun y => y ∈ K) (fun _ => 1),S_const,Nat.mul_one]
    exact (ndPart r.gone _).length_le_of_subset (fun {_} hy => (memPart.mp hy).2)
  rw [S_const,Nat.mul_one,r.lb,S_add,S_add,swapWeight,← restrict nU r.gone
    (fun {_} h => (memPart.mp h).1) (fun _ => 1),S_const,Nat.mul_one] at cover
  have cnt : S H (wt (rev I) D) ≤ S H (fun _ => q+1) :=
    S_le fun x _ => wt_le p.dual r.gone x
  rw [S_const] at cnt
  apply Nat.le_of_not_gt
  intro short
  have h' := Nat.mul_le_mul_right (q+1) (show H.length ≤ h-1 by unfold H; omega)
  exact a.lower upper cap (by omega)

end Square.Geom
