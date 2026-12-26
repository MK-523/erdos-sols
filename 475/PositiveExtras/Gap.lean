import Arms
namespace IntegerPaths
open List
variable {u v w T X Y : Steps} {x y z a b p q m s : Int}

theorem Arm.nonneg (h : Arm u a) : 0 ≤ a :=
  (h.bound 0 V_start).2

theorem Arm.raise (h : Arm u a) (hle : a ≤ b) : Arm u b :=
  h.widen (Int.le_refl _) hle

theorem Arm.prefix (h : Arm u a) (pos : Pos X) : Arm (X++u) (X.sum+a) := by
  induction X with
  | nil => simpa using h
  | cons x X ih =>
    have g := ih pos.rest
    have hx := pos.hd
    have hb := g.nonneg
    have ht := Walk.move g x
    rw [Int.add_zero] at ht
    rw [cons_append, sum_cons]
    unfold Arm
    rw [sum_cons]
    apply Walk.pre
    · rw [Int.zero_add]
      exact ht.widen (by omega) (by omega)
    · rw [Int.zero_add]
      intro hz
      have := ht.bound 0 hz
      omega
    · omega

def zig : Steps → Steps
  | [] => []
  | p::t => p :: neg (zig t)

-- T is decreasing with positive terms at most a
def Dec : Int → Steps → Prop
  | a, [] => 0 ≤ a
  | a, x::xs => x ≤ a ∧ Dec (x-1) xs

theorem zigarm (h : Dec a T) : Arm (zig T) a := by
  induction T generalizing a with
  | nil =>
    simp [Dec] at h
    simp [zig, Arm]
    exact ⟨by simp, by simp, by simpa using h⟩
  | cons t ts ih =>
    simp only [Dec] at h
    exact (extendArm (ih h.2) (by omega)).raise h.1

theorem ziglabels (t : Steps) : (zig t ++ neg (zig t)).Perm (t ++ neg t) := by
  induction t with
  | nil => exact Perm.refl _
  | cons z t ih =>
    rw [zig, neg_cons, neg_neg, neg_cons, cons_append, cons_append]
    exact Perm.cons z (perm_middle.trans
      ((Perm.cons (-z) (perm_append_comm.trans ih)).trans perm_middle.symm))

theorem corelabels (X Y T : Steps) :
    ((X ++ zig T) ++ neg (Y ++ zig T)).Perm ((X ++ neg Y) ++ (T ++ neg T)) := by
  simp only [neg_app, append_assoc]
  exact Perm.append_left X ((perm_append_comm_assoc _ _ _).trans
    (Perm.append_left _ (ziglabels T)))

def layer (l : Steps) (p q : Int) : Steps := p :: -q :: l

theorem layerperm (u v : Steps) (p q : Int) :
    ((p :: neg v) ++ neg (q :: neg u)).Perm (layer (u ++ neg v) p q) := by
  rw [neg_cons,neg_neg,cons_append]
  exact Perm.cons p (perm_middle.trans (Perm.cons (-q) perm_append_comm))

theorem Solved.transfer (h : Solved m s u) (e : u.Perm v) : Solved m s v := by
  obtain ⟨l,h1,h2,h3,h4⟩ := h
  exact ⟨l,h1.trans e,h2,h3,h4⟩

def labels (w : Steps) : List (Int × Int) → Steps
  | [] => w
  | (p,q)::rest => labels (layer w p q) rest

def Cross (m : Int) : Int → Int → List (Int × Int) → Prop
  | _, _, [] => False
  | a, b, (p,q)::rest => b < p ∧ a < q ∧ p ≤ m ∧ q ≤ m ∧
      (rest = [] ∨ Cross m p q rest)

theorem allLayers (R : List (Int × Int)) (hu : Arm u a) (hv : Arm v b)
    (e : (u ++ neg v).Perm w) (cross : Cross m a b R)
    (hs : 0 < s) (total : (labels w R).sum = s) : Solved m s (labels w R) := by
  induction R generalizing u v w a b with
  | nil => simp [Cross] at cross
  | cons pair rest ih =>
    rcases pair with ⟨p,q⟩
    simp only [Cross] at cross
    rw [labels] at total ⊢
    obtain ⟨hp,hq,hpm,hqm,hrest⟩ := cross
    rcases hrest with hr|hr
    · subst rest
      rw [labels] at total ⊢
      have aux := sum_perm e
      simp only [sum_append,neg_sum] at aux
      simp only [layer,sum_cons] at total
      have base := bridgeArms hu hv hq hqm (by omega) hs (p:=p) (by omega)
      apply base.transfer
      rw [cons_append]
      have rv : (neg v.reverse).Perm (neg v) := Perm.map _ (reverse_perm v)
      exact (Perm.cons (-q) (perm_middle.trans
        (Perm.cons p ((Perm.append_left u rv).trans e)))).trans (Perm.swap p (-q) _)
    · have e2 := (layerperm u v p q).trans (e.cons (-q) |>.cons p)
      exact ih (extendArm hv hp) (extendArm hu hq) e2 hr total

theorem gap (R : List (Int × Int)) (px : Pos X) (py : Pos Y) (lo : Dec a T)
    (higher : Cross m (X.sum+a) (Y.sum+a) R) (hs : 0<s)
    (total : (labels ((X ++ neg Y) ++ (T ++ neg T)) R).sum = s) :
    Solved m s (labels ((X ++ neg Y) ++ (T ++ neg T)) R) :=
  allLayers R ((zigarm lo).prefix px) ((zigarm lo).prefix py) (corelabels X Y T) higher hs total

#print axioms gap

-- A rising list with a strict first gap above the indicated threshold.
def Rising (m : Int) : Int → Steps → Prop
  | _, [] => True
  | a, t::ts => a < t ∧ t ≤ m ∧ Rising m t ts

def pairsOf (ts : Steps) : List (Int × Int) := ts.map (fun t => (t,t))

theorem crossPairs {ts : Steps} (ne : ts ≠ []) (h : Rising m a ts)
    (hle : b ≤ a) : Cross m a b (pairsOf ts) := by
  induction ts generalizing a b with
  | nil => contradiction
  | cons t ts ih =>
    rw [Rising] at h
    have hr : pairsOf (t::ts) = (t,t)::pairsOf ts := rfl
    rw [hr,Cross]
    refine ⟨by omega, h.1, h.2.1, h.2.1, ?_⟩
    by_cases hs : ts = []
    · left
      subst ts
      rfl
    · right
      exact ih hs h.2.2 (Int.le_refl _)

theorem pairSum (ts w : Steps) : (labels w (pairsOf ts)).sum = w.sum := by
  induction ts generalizing w with
  | nil => rfl
  | cons t ts ih =>
    have hr : pairsOf (t::ts) = (t,t)::pairsOf ts := rfl
    rw [hr,labels,ih]
    simp only [layer,sum_cons]
    omega

theorem anyGap {ts : Steps} (posX : Pos X) (posY : Pos Y) (lo : Dec a T)
    (ne : ts ≠ []) (high : Rising m (X.sum+a) ts)
    (spos : 0<s) (total : X.sum-Y.sum=s) :
    Solved m s (labels ((X ++ neg Y) ++ (T ++ neg T)) (pairsOf ts)) := by
  apply gap _ posX posY lo (crossPairs ne high (by omega)) spos
  rw [pairSum]
  simp only [sum_append,neg_sum]
  omega

#print axioms anyGap

end IntegerPaths

