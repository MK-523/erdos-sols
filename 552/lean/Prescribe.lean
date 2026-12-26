import PresWide
import RegSharpArith
import RegConclusion
namespace E552.Pres
open E552.Defect E552.Reg
variable {G R : Rows} {req : Nat → Nat} {x v n d k C q M : Nat}


set_option maxHeartbeats 1000000 in
theorem stable_no_two {k d C : Nat} {G : Rows}
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (mn : ∀ x, x < k^2 → d ≤ req x)
    (lo : ∀ x, x < k^2 → req x+1 ≤ (G x).length)
    (hi : ∀ x, x < k^2 → (G x).length ≤ req x+C)
    (hc : 0<C) (hd : k ≤ d+C) (large : strong_threshold C < k)
    {R : Rows} (r : Stable (k^2) G R req 5) {x v : Nat} (hx : x<k^2) (hv : v<k^2) :
    ¬ Two req R x v := by
  classical
  intro t
  obtain ⟨q,T,hk,ht,dd,sz,qsize,km,num⟩ := strong_estimates hc hd large
  have ur := r.1.unique u
  have small : [x,v].length + (q+[x,v].length) ≤ d := by
    simp only [List.length_cons,List.length_nil]; omega
  obtain ⟨B,nb,bb,lb,mb⟩ := launch s u r.1 lo hx (fun _ => tight r hx t.1) [x,v] (Nat.le_trans small (mn x hx))
  have pick (b : Nat) : ∃ a : Nat, b ∈ B → a ∈ R x ∧ a ∉ [x,v] ∧ Free G R a b := by
    by_cases m : b ∈ B
    · obtain ⟨a,p⟩ := (mb _ m).2
      exact ⟨a,fun _ => p⟩
    · exact ⟨0,fun h => False.elim (m h)⟩
  let f := fun b => Classical.choose (pick b)
  have chosen (b : Nat) (m : b ∈ B) : f b ∈ R x ∧ f b ∉ [x,v] ∧ Free G R (f b) b :=
    Classical.choose_spec (pick b) m
  let D := x::v::(B ++ B.map f)
  have sizeD : D.length + (q+D.length) ≤ d := by
    rw [show D.length=2*q+2 by simp [D,lb]; omega]
    exact qsize
  obtain ⟨H,nh,bh,lh,mh⟩ := launch s u r.1 lo hv (fun _ => tight r hv t.2.1) D (Nat.le_trans sizeD (mn v hv))
  let F := x::v::(B ++ H)
  have lf : F.length=2*q+2 := by simp [F,lb,lh]; omega
  have xf : x ∈ F := by simp [F]
  have vf : v ∈ F := by simp [F]
  have num' : ∀ a b : Nat, k^2 ≤ 8*a → a ≤ C*(b+F.length)+F.length → k^2 ≤ T*b := by
    rw [lf]; exact num
  have armB : ∀ b ∈ B, b ≠ x ∧ ∃ a ∈ R x, Free G R a b := by
    intro b m
    exact ⟨fun e => (mb _ m).1 (by simp [e]),f b,(chosen _ m).1,(chosen _ m).2.2⟩
  have armH : ∀ h ∈ H, h ≠ v ∧ ∃ g ∈ R v, Free G R g h := by
    intro h m
    obtain ⟨hn,g,eg,_,gh⟩ := mh _ m
    exact ⟨fun e => hn (by simp [D,e]),g,eg,gh⟩
  obtain ⟨Y,ny,by',sy,my⟩ := reach6 s ur r mn lo hi hx t.1 nb bb xf armB hk dd
    (by rw [lb]; exact sz) num'
  obtain ⟨Z,nz,bz,sz',mz⟩ := reach6 s ur r mn lo hi hv t.2.1 nh bh vf armH hk dd
    (by rw [lh]; exact sz) num'
  obtain ⟨y,yy,z,zz,yz⟩ := mix r.1.1 ur (fun x hx => Nat.le_trans (mn x hx) (r.1.2.2 x hx)) ny by' nz bz km ht hd sy sz'
  obtain ⟨yf,b,bin,c,ec,cf,cy⟩ := my _ yy
  obtain ⟨zf,h,hin,i,ei,if',iz⟩ := mz _ zz
  obtain ⟨ea,an,ab⟩ := chosen _ bin
  obtain ⟨hn,g,eg,gn,gh⟩ := mh _ hin
  have bn := (mb _ bin).1
  have bf : b ∈ F := by simp [F,bin]
  have hf : h ∈ F := by simp [F,hin]
  have ne {w t : Nat} (out : w ∉ F) (ins : t ∈ F) : w ≠ t := fun e => out (e.symm ▸ ins)
  exact collide s r hx hv t ea ab ec cy eg gh ei iz yz
    (fun e => gn (e ▸ show f b ∈ D by simp [D]; exact .inr (.inr (.inr ⟨b,bin,rfl⟩))))
    (fun e => an (by simp [e]))
    (fun e => gn (e ▸ show b ∈ D by simp [D,bin]))
    (fun e => hn (e ▸ show b ∈ D by simp [D,bin]))
    (fun e => bn (by simp [e])) (fun e => bn (by simp [e]))
    (fun e => hn (by simp [D,e])) (fun e => hn (by simp [D,e]))
    (ne cf xf) (ne cf bf) (ne cf hf)
    (ne yf xf) (ne yf vf) (ne yf bf) (ne yf hf)
    (ne if' xf) (ne if' vf) (ne if' bf) (ne if' hf)
    (ne zf xf) (ne zf vf) (ne zf bf) (ne zf hf)

/-- Local descent whenever some degree strictly exceeds its prescribed target.
The exchange deletes at most five edges, adds at most four and strictly reduces size. -/
theorem improve {k d C : Nat} {G R : Rows}
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (mn : ∀ x, x < k^2 → d ≤ req x)
    (lo : ∀ x, x < k^2 → req x+1 ≤ (G x).length)
    (hi : ∀ x, x < k^2 → (G x).length ≤ req x+C)
    (par : S (V (k^2)) req %2 = 0) (hc : 0<C) (hd : k ≤ d+C) (large : strong_threshold C < k)
    (r : Sub (k^2) G R req) (bad : ¬ ∀ x, x<k^2 → (R x).length=req x) :
    ∃ T, Sub (k^2) G T req ∧ diff (k^2) R T ≤ 10 ∧ diff (k^2) T R ≤ 8 ∧
      Vol (k^2) T + 2 = Vol (k^2) R := by
  apply Classical.byContradiction
  intro no
  have st : Stable (k^2) G R req 5 := by
    refine ⟨r,?_⟩
    intro T ht dt eq
    have bal := diff_balance r.1 ht.1
    exact no ⟨T,ht,dt,by omega,eq⟩
  obtain ⟨x,v,hx,hv,t⟩ := nonreg st par bad
  exact stable_no_two s u mn lo hi hc hd large st hx hv t

inductive Descent (n : Nat) (req : Nat → Nat) (G : Rows) : Rows → Nat → Prop
  | done (R : Rows) (r : Sub n G R req) (eq : ∀ x, x<n → (R x).length=req x) :
      Descent n req G R 0
  | step (R T : Rows) (t : Nat) (r : Sub n G R req) (rem : diff n R T ≤ 10)
      (add : diff n T R ≤ 8) (vol : Vol n T + 2 = Vol n R)
      (rest : Descent n req G T t) : Descent n req G R (t+1)

theorem descent {k d C : Nat} {G R : Rows}
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (mn : ∀ x, x < k^2 → d ≤ req x)
    (lo : ∀ x, x < k^2 → req x+1 ≤ (G x).length)
    (hi : ∀ x, x < k^2 → (G x).length ≤ req x+C)
    (par : S (V (k^2)) req %2 = 0) (hc : 0<C) (hd : k ≤ d+C) (large : strong_threshold C < k)
    (r : Sub (k^2) G R req) :
    ∃ t, Descent (k^2) req G R t ∧ S (V (k^2)) req + 2*t = Vol (k^2) R := by
  suffices ∀ m : Nat, ∀ S, Sub (k^2) G S req → Vol (k^2) S = m →
      ∃ t, Descent (k^2) req G S t ∧ Defect.S (V (k^2)) req + 2*t = m from this _ _ r rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro S hs vol
    by_cases eq : ∀ x, x<k^2 → (S x).length=req x
    · refine ⟨0,.done _ hs eq,?_⟩
      have e : Vol (k^2) S = Defect.S (V (k^2)) req :=
        S_eq fun x hx => eq _ (List.mem_range.mp hx)
      omega
    obtain ⟨T,ht,de,ad,lt⟩ := improve s u mn lo hi par hc hd large hs eq
    obtain ⟨t,desc,w⟩ := ih (Vol (k^2) T) (by omega) T ht rfl
    exact ⟨t+1,.step _ _ t hs de ad lt desc,by omega⟩

theorem Descent.finish {t : Nat} (h : Descent n req G R t) :
    ∃ T, Sub n G T req ∧ ∀ x, x<n → (T x).length=req x := by
  induction h with
  | done S r eq => exact ⟨S,r,eq⟩
  | step _ _ _ _ _ _ _ _ ih => exact ih

/-- Prescribe every vertex degree independently, subject to the common
lower bound, at least one spare incident edge, and even sum. -/
theorem prescribe {k C : Nat} {G : Rows}
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (mn : ∀ x, x < k^2 → k ≤ req x + C)
    (lo : ∀ x, x < k^2 → req x+1 ≤ (G x).length)
    (hi : ∀ x, x < k^2 → (G x).length ≤ req x+C)
    (par : S (V (k^2)) req % 2 = 0) (hc : 0<C) (large : strong_threshold C < k) :
    ∃ R, Sub (k^2) G R req ∧ ∀ x, x<k^2 → (R x).length=req x := by
  have own : Sub (k^2) G G req := ⟨s,fun _ _ _ h => h,fun i hi' => Nat.le_of_lt (lo i hi')⟩
  obtain ⟨_,p,_⟩ := descent (d:=k-C) s u (fun x hx => Nat.sub_le_iff_le_add.mpr (mn x hx))
    lo hi par hc (by omega) large own
  exact p.finish

#print axioms stable_no_two
#print axioms improve
#print axioms descent
#print axioms prescribe
end E552.Pres

namespace E552.Reg
open E552.Defect
theorem regularize {k d C : Nat} {G : Rows}
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (lo : ∀ x, x < k^2 → d+1 ≤ (G x).length)
    (hi : ∀ x, x < k^2 → (G x).length ≤ d+C)
    (par : k^2*d%2 = 0) (hc : 0<C) (hd : k ≤ d+C) (large : strong_threshold C < k) :
    ∃ R, Sub (k^2) G R d ∧ ∀ x, x<k^2 → (R x).length=d := by
  have par' : S (V (k^2)) (fun _ => d) % 2 = 0 := by
    rw [S_const,show (V (k^2)).length = k^2 from List.length_range]; exact par
  exact Pres.prescribe (req:=fun _ => d) s u (fun _ _ => hd) lo hi par' hc large

open E552.Unrestricted
theorem even_equivalence : UnboundedSaving ↔ EvenDefect :=
  unrestricted_iff_even strong_threshold (@regularize)

theorem odd_equivalence : UnboundedSaving ↔ OddLoss :=
  unrestricted_iff_odd strong_threshold (@regularize)

theorem all_admissible :
    ¬ UnboundedSaving ↔ ∃ a : Nat, ∀ b : Nat, a < b → ∃ L : Nat, ∀ k : Nat, L ≤ k →
      k^2*(k-b)%2 = 0 → RegularHost (k^2) (k-b) :=
  bounded_iff_regular strong_threshold (@regularize)

#print axioms regularize
#print axioms even_equivalence
#print axioms odd_equivalence
#print axioms all_admissible
end E552.Reg
