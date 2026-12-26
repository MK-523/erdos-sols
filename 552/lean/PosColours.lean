import ThinPathsCount
import PosSelect
import PosChoice
import ThinPaths

namespace E552.Thin.Colours
open E552.Defect

abbrev Option := Nat × Nat × Nat × Nat
abbrev C := V 64

def paint (l : List Nat) : List Option :=
  l.flatMap fun z => C.flatMap fun a => C.flatMap fun b => C.map fun c => (z,a,b,c)

theorem mem {q : Option} {l : List Nat} :
    q ∈ paint l ↔ q.1 ∈ l ∧ q.2.1 < 64 ∧ q.2.2.1 < 64 ∧ q.2.2.2 < 64 := by
  rcases q with ⟨z,a,b,c⟩
  simp [paint,C,V]
  constructor
  · rintro ⟨_,h,_,ha,_,hb,_,hc,rfl,rfl,rfl,rfl⟩
    exact ⟨h,ha,hb,hc⟩
  · rintro ⟨h,ha,hb,hc⟩
    exact ⟨z,h,a,ha,b,hb,c,hc,rfl,rfl,rfl,rfl⟩

private theorem flat (l : List Nat) (f : Nat → List Option) (p : Option → Bool) :
    ((l.flatMap f).filter p).length = S l (fun x => ((f x).filter p).length) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,ih,S_cons]

private theorem mapped (l : List Nat) (f : Nat → Option) (p : Option → Bool) :
    ((l.map f).filter p).length = S l (fun x => if p (f x) then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : p (f a) <;> simp [e,S_cons,ih,Nat.add_comm]

private def W (f : Nat → Nat → Nat → Nat) :=
  S C fun a => S C fun b => S C fun c => f a b c

private theorem count (l : List Nat) (p : Option → Bool) :
    ((paint l).filter p).length =
    S l (fun z => W fun a b c => if p (z,a,b,c) then 1 else 0) := by
  simp only [paint,flat,mapped,W]

private theorem len : C.length = 64 := List.length_range

theorem amount (l : List Nat) : (paint l).length = l.length*262144 := by
  have h := count l (fun _ => true)
  rw [List.filter_eq_self.mpr (by simp)] at h
  simpa only [W,S_const,len,if_true] using h

private theorem tick {a : Nat} (ha : a < 64) :
    S C (fun b => if b=a then 1 else 0) = 1 := by
  have sub : [a] ⊆ C := fun x hx => List.mem_range.mpr ((List.mem_singleton.mp hx).symm ▸ ha)
  simpa [S_const] using (S_sub (by simp : [a].Nodup) List.nodup_range sub (fun _ => 1)).symm

private theorem Wone {u : Nat} (hu : u < 64) (p : Prop) [Decidable p] :
    W (fun a _ _ => if p ∧ a=u then 1 else 0) = 4096*(if p then 1 else 0) := by
  by_cases e : p
  · simp only [W,e,true_and,if_true,S_const,len,S_mul,tick hu]
  · simp [W,e,S_const]

private theorem Wtwo {u : Nat} (hu : u < 64) (p : Prop) [Decidable p] :
    W (fun _ b _ => if p ∧ b=u then 1 else 0) = 4096*(if p then 1 else 0) := by
  by_cases e : p
  · simp only [W,e,true_and,if_true,S_const,len,S_mul,tick hu]
  · simp [W,e,S_const]

private theorem Wthree {u : Nat} (hu : u < 64) (p : Prop) [Decidable p] :
    W (fun _ _ c => if p ∧ c=u then 1 else 0) = 4096*(if p then 1 else 0) := by
  by_cases e : p
  · simp only [W,e,true_and,if_true,S_const,len,tick hu]
  · simp [W,e,S_const]

private theorem Wconst (n : Nat) : W (fun _ _ _ => n) = 262144*n := by
  simp only [W,S_const,len,← Nat.mul_assoc]

private theorem Wadd (f g : Nat → Nat → Nat → Nat) :
    W (fun a b c => f a b c + g a b c) = W f + W g := by
  simp only [W,S_add]

/-- A collision either reuses a copy of the same vertex in the same role,
or asks to keep and delete the same link. -/
def bad (G : Rows) (X Y : Nat → Nat) (i : Nat) (q : Option) (j : Nat) (r : Option) :=
  (mid G (X j) r.1 = mid G (X i) q.1 ∧ r.2.1=q.2.1) ∨
  (mid G (Y j) r.1 = mid G (Y i) q.1 ∧ r.2.2.1=q.2.2.1) ∨
  (r.1=q.1 ∧ r.2.2.2=q.2.2.2) ∨
  sameLink (X i) (mid G (X i) q.1) (Y j) (mid G (Y j) r.1) ∨
  sameLink (X i) (mid G (X i) q.1) r.1 (mid G (Y j) r.1) ∨
  sameLink (Y i) (mid G (Y i) q.1) (X j) (mid G (X j) r.1) ∨
  sameLink q.1 (mid G (Y i) q.1) (X j) (mid G (X j) r.1)

instance (G : Rows) (X Y : Nat → Nat) (i : Nat) (q : Option) (j : Nat) (r : Option) :
    Decidable (bad G X Y i q j r) := by unfold bad; infer_instance

theorem sym (G : Rows) (X Y : Nat → Nat) (i : Nat) (q : Option) (j : Nat) (r : Option) :
    bad G X Y i q j r → bad G X Y j r i q := by
  unfold bad sameLink
  grind

private theorem Wle {f g : Nat → Nat → Nat → Nat} (le : ∀ a b c, f a b c ≤ g a b c) :
    W f ≤ W g := S_le fun a _ => S_le fun b _ => S_le fun c _ => le a b c

private theorem disj (A B : Prop) [Decidable A] [Decidable B] :
    (if A ∨ B then 1 else 0 : Nat) ≤ (if A then 1 else 0) + (if B then 1 else 0) := by
  by_cases a : A <;> by_cases b : B <;> simp [a,b]

private theorem d7 (A B C D E F H : Prop)
    [Decidable A] [Decidable B] [Decidable C] [Decidable D] [Decidable E]
    [Decidable F] [Decidable H] :
    (if A ∨ B ∨ C ∨ D ∨ E ∨ F ∨ H then 1 else 0 : Nat) ≤
      (if A then 1 else 0) + ((if B then 1 else 0) +
      ((if C then 1 else 0) + ((if D then 1 else 0) +
      ((if E then 1 else 0) + ((if F then 1 else 0) + (if H then 1 else 0)))))) := by
  iterate 5
    apply Nat.le_trans (disj _ _)
    apply Nat.add_le_add_left
  exact disj _ _

variable {G : Rows} {X Y : Nat → Nat} {N i : Nat} {q : Option} {L : List Nat}

private def price (G : Rows) (X Y : Nat → Nat) (i : Nat) (q : Option) (j z : Nat) :=
  4096*(if mid G (X j) z = mid G (X i) q.1 then 1 else 0) +
  (4096*(if mid G (Y j) z = mid G (Y i) q.1 then 1 else 0) +
  (4096*(if z=q.1 then 1 else 0) +
  (262144*(if sameLink (X i) (mid G (X i) q.1) (Y j) (mid G (Y j) z) then 1 else 0) +
  (262144*(if sameLink (X i) (mid G (X i) q.1) z (mid G (Y j) z) then 1 else 0) +
  (262144*(if sameLink (Y i) (mid G (Y i) q.1) (X j) (mid G (X j) z) then 1 else 0) +
   262144*(if sameLink q.1 (mid G (Y i) q.1) (X j) (mid G (X j) z) then 1 else 0))))))

private theorem local_bound (a : q.2.1 < 64) (b : q.2.2.1 < 64) (c : q.2.2.2 < 64)
    (j z : Nat) : W (fun e f g => if bad G X Y i q j (z,e,f,g) then 1 else 0) ≤
      price G X Y i q j z := by
  unfold price
  rw [← Wone a, ← Wtwo b, ← Wthree c, ← Wconst, ← Wconst, ← Wconst, ← Wconst]
  simp only [← Wadd]
  exact Wle fun _ _ _ => d7 _ _ _ _ _ _ _

def opts (N : Nat) (G : Rows) (X Y : Nat → Nat) (i : Nat) :=
  paint (paths N G (X i) (Y i))

private theorem aggregate (m : q ∈ opts N G X Y i) (L : List Nat) :
    (L.map (fun j => ((opts N G X Y j).filter (fun r => decide (bad G X Y i q j r))).length)).sum ≤
      path_sum N G L X Y (price G X Y i q) := by
  obtain ⟨_,a,b,c⟩ := mem.mp m
  refine S_le fun j _ => ?_
  unfold opts
  rw [count]
  simp only [decide_eq_true_eq]
  exact S_le fun z _ => local_bound a b c j z

theorem conflict_count_tight {k c : Nat}
    (s : Simple (k^2) G) (reg : ∀ v, v<k^2 → (G v).length=k-c)
    (pairs : PairList (k^2) L X Y) (hk : 100000 ≤ k)
    (m : q ∈ opts (k^2) G X Y i) :
    2*(L.map (fun j => ((opts (k^2) G X Y j).filter
      (fun r => decide (bad G X Y i q j r))).length)).sum ≤ 30000*(k^2) := by
  have bd := aggregate m L
  have x1 := paths_u s reg pairs (mid G (X i) q.1)
  have x2 := paths_p s reg pairs (mid G (Y i) q.1)
  have x3 := paths_z s reg pairs q.1
  have x4 := paths_yp s reg pairs (X i) (mid G (X i) q.1)
  have x5 := paths_zp s reg pairs (X i) (mid G (X i) q.1)
  have x6 := paths_xu s reg pairs (Y i) (mid G (Y i) q.1)
  have x7 := paths_xu s reg pairs q.1 (mid G (Y i) q.1)
  unfold path_sum at bd x1 x2 x3 x4 x5 x6 x7
  unfold price at bd
  simp only [S_add,S_mul] at bd
  dsimp only at x1 x2 x3 x4 x5 x6 x7
  have h1 : (k-c)*(k-c) ≤ k^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have h2 : 100000*k ≤ k^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right k hk
  omega

theorem conflict_count {k c : Nat}
    (s : Simple (k^2) G) (reg : ∀ v, v<k^2 → (G v).length=k-c)
    (pairs : PairList (k^2) L X Y) (hk : 100000 ≤ k)
    (m : q ∈ opts (k^2) G X Y i) :
    2*(L.map (fun j => ((opts (k^2) G X Y j).filter
      (fun r => decide (bad G X Y i q j r))).length)).sum ≤ 65536*(k^2) := by
  have bound := conflict_count_tight s reg pairs hk m
  omega

end E552.Thin.Colours
