import Base

/-! Prime trace congruence by counting rotations of walks, with no
assumption on symmetry, eigenvalues or diagonalizability. -/
namespace E552.PowerTrace
abbrev Matrix := Nat → Nat → Nat
abbrev W := List Nat

def total (u : W) (f : Nat → Nat) := (u.map f).sum

theorem total_congr {u : W} {f g : Nat → Nat} (e : ∀ x ∈ u, f x = g x) :
    total u f = total u g := by
  unfold total
  rw [List.map_congr_left e]

theorem total_add (u : W) (f g : Nat → Nat) :
    total u (fun x => f x + g x) = total u f + total u g := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem total_mul (u : W) (a : Nat) (f : Nat → Nat) :
    total u (fun x => a * f x) = a * total u f := by
  induction u with
  | nil => simp [total]
  | cons x u ih =>
    unfold total at ih ⊢
    simp only [List.map_cons,List.sum_cons,Nat.mul_add,ih]

@[simp] theorem total_zero (u : W) : total u (fun _ => 0) = 0 := by
  induction u with
  | nil => rfl
  | cons x u ih => simpa [total] using ih

theorem exchange (u v : W) (f : Nat → Nat → Nat) :
    total u (fun x => total v (f x)) = total v (fun y => total u (fun x => f x y)) := by
  induction u with
  | nil =>
    change 0 = total v (fun _ => 0)
    simp
  | cons a u ih =>
    change total v (f a) + total u (fun x => total v (f x)) =
      total v (fun y => f a y + total u (fun x => f x y))
    rw [total_add, ih]

def ws (u : W) : Nat → (W → Nat) → Nat
  | 0, f => f []
  | k+1, f => total u fun a => ws u k fun l => f (a :: l)

theorem ws_congr {u : W} {k : Nat} {f g : W → Nat} (h : ∀ l, l.length = k → f l = g l) :
    ws u k f = ws u k g := by
  induction k generalizing f g with
  | zero => exact h [] rfl
  | succ k ih =>
    rw [ws, ws]
    exact total_congr fun a _ => ih fun l hl => h _ (by simp [hl])

theorem ws_add (u : W) (k : Nat) (f g : W → Nat) :
    ws u k (fun l => f l + g l) = ws u k f + ws u k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [ws, ih, total_add]

theorem ws_mul (u : W) (k a : Nat) (f : W → Nat) :
    ws u k (fun l => a * f l) = a * ws u k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [ws, ih, total_mul]

theorem ws_zero (u : W) (k : Nat) : ws u k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ws, ih]

theorem ws_rotate (u : W) (k : Nat) (f : W → Nat) :
    total u (fun x => ws u k (fun l => f (l ++ [x]))) = ws u (k+1) f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    change total u (fun x => total u (fun a => ws u k (fun l => f (a :: (l ++ [x]))))) =
      total u (fun a => ws u (k+1) (fun l => f (a :: l)))
    rw [exchange]
    apply total_congr
    intro a _
    exact ih (fun l => f (a::l))

def rot : W → W
  | [] => []
  | x::xs => xs ++ [x]

def around (f : W → Nat) : Nat → W → Nat
  | 0, _ => 0
  | k+1, w => f w + around f k (rot w)

theorem around_total (u : W) (n k : Nat) (f : W → Nat) :
    ws u (n+1) (around f k) = k * ws u (n+1) f := by
  induction k with
  | zero => exact (ws_zero u _).trans (Nat.zero_mul _).symm
  | succ k ih =>
    change ws u (n+1) (fun l => f l + around f k (rot l)) = _
    rw [ws_add, Nat.succ_mul, Nat.add_comm]
    congr 1
    exact (ws_rotate u n (around f k)).trans ih

def startAt (a : Nat) (f : W → Nat) : W → Nat
  | [] => 0
  | x::xs => if x = a then f (x::xs) else 0

theorem around_hits (a : Nat) (f : W → Nat) (inv : ∀ w, f (rot w) = f w) (l r : W) :
    around (startAt a f) l.length (l ++ r) = l.count a * f (l ++ r) := by
  induction l generalizing r with
  | nil => simp [around]
  | cons x l ih =>
    have e := inv (x::(l++r))
    simp only [rot, List.append_assoc] at e
    simp only [List.length_cons,List.cons_append,around,startAt,rot,List.append_assoc,ih,e]
    by_cases h : x = a
    · subst x
      simp [List.count_cons_self, Nat.succ_mul,Nat.add_comm]
    · simp [h,List.count_cons_of_ne]

def path (A : Matrix) (x : Nat) : W → Nat → Nat
  | [], y => A x y
  | z :: l, y => A x z * path A z l y

def loopWeight (A : Matrix) : W → Nat
  | [] => 0
  | x::l => path A x l x

theorem path_last (A : Matrix) (x y z : Nat) (l : W) :
    path A x (l ++ [z]) y = path A x l z * A z y := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append,path,ih,Nat.mul_assoc]

theorem loop_rot (A : Matrix) (w : W) : loopWeight A (rot w) = loopWeight A w := by
  match w with
  | [] => rfl
  | [_] => rfl
  | x::y::l =>
    simp only [rot,List.cons_append,loopWeight,path_last,path]
    exact Nat.mul_comm _ _

theorem total_mod {u : W} {f g : Nat → Nat} (h : ∀ x, f x % 61 = g x % 61) :
    total u f % 61 = total u g % 61 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change (f a + total u f) % 61 = (g a + total u g) % 61
    rw [Nat.add_mod, Nat.add_mod (g a), h, ih]

theorem ws_mod {u : W} {k : Nat} {f g : W → Nat} (h : ∀ w, w.length = k → f w % 61 = g w % 61) :
    ws u k f % 61 = ws u k g % 61 := by
  induction k generalizing f g with
  | zero => exact h [] rfl
  | succ k ih =>
    rw [ws,ws]
    exact total_mod fun a => ih fun l hl => h _ (by simp [hl])

def noHit (a : Nat) (f : W → Nat) (w : W) := if w.count a = 0 then f w else 0
def allHit (a : Nat) (n : Nat) (f : W → Nat) (w : W) := if w.count a = n then f w else 0

theorem no_sum {a : Nat} {u : W} (h : a ∉ u) (k : Nat) (f : W → Nat) :
    ws (a::u) k (noHit a f) = ws u k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [ws,ws]
    change ws (a::u) k (fun l => noHit a f (a::l)) +
        total u (fun x => ws (a::u) k (fun l => noHit a f (x::l))) = _
    have hz : (fun l => noHit a f (a::l)) = fun _ => 0 := by funext l; simp [noHit]
    rw [hz,ws_zero,Nat.zero_add]
    apply total_congr
    intro x hx
    have ne : x ≠ a := by intro e; exact h (e ▸ hx)
    simp only [noHit,List.count_cons_of_ne ne]
    exact ih (fun l => f (x::l))

theorem all_sum {a : Nat} {u : W} (h : a ∉ u) (k : Nat) (f : W → Nat) :
    ws (a::u) k (allHit a k f) = f (List.replicate k a) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [ws]
    change ws (a::u) k (fun l => allHit a (k+1) f (a::l)) +
        total u (fun x => ws (a::u) k (fun l => allHit a (k+1) f (x::l))) = _
    have hz : total u (fun x => ws (a::u) k (fun l => allHit a (k+1) f (x::l))) = 0 := by
      rw [← total_zero u]
      apply total_congr
      intro x hx
      have ne : x ≠ a := by intro e; exact h (e ▸ hx)
      rw [← ws_zero (a::u) k]
      apply ws_congr
      intro l hl
      have lc : l.count a ≤ l.length := List.count_le_length
      have bad : l.count a ≠ k+1 := by omega
      simp [allHit,List.count_cons_of_ne ne,bad]
    rw [hz, Nat.add_zero,List.replicate_succ]
    simp only [allHit,List.count_cons_self,Nat.add_right_cancel_iff]
    exact ih (fun l => f (a::l))

theorem fermat61 (n : Nat) : n^61 % 61 = n % 61 := by
  have h : (List.range 61).all (fun i => (i^61 % 61 == i)) = true := by decide +kernel
  rw [Nat.pow_mod]
  exact eq_of_beq (List.all_eq_true.mp h _ (List.mem_range.mpr (Nat.mod_lt n (by decide))))

def normal (a : Nat) (f : W → Nat) (w : W) := (w.count a)^59 * f w

theorem around_mod (a : Nat) (f : W → Nat) (inv : ∀ l, f (rot l) = f l)
    (w : W) (hw : w.length = 61) :
    f w % 61 = (noHit a f w + allHit a 61 f w +
      around (startAt a (normal a f)) 61 w) % 61 := by
  have ni : ∀ l, normal a f (rot l) = normal a f l := by
    intro l
    unfold normal
    rw [inv]
    cases l with
    | nil => rfl
    | cons x xs => simp [rot, List.count_append,List.count_cons]
  have ar := around_hits a _ ni w []
  rw [List.append_nil,hw] at ar
  rw [ar]
  unfold normal allHit noHit
  rw [← Nat.mul_assoc, Nat.mul_comm (w.count a) _, ← Nat.pow_succ]
  have le : w.count a ≤ w.length := List.count_le_length
  by_cases h0 : w.count a = 0
  · simp [h0]
  by_cases h1 : w.count a = 61
  · rw [if_neg h0, if_pos h1, h1, Nat.zero_add, Nat.add_mod, Nat.mul_mod (61^60)]
    simp
  rw [if_neg h0, if_neg h1, Nat.zero_add,Nat.mul_mod]
  have fact : (List.range 61).all (fun i => (i == 0 || i^60 % 61 == 1)) = true := by decide +kernel
  have e := List.all_eq_true.mp fact (w.count a) (List.mem_range.mpr (by omega))
  have u : w.count a ^ 60 % 61 = 1 := by simpa [h0] using e
  rw [u, Nat.one_mul,Nat.mod_mod]


theorem split_mod {a : Nat} {u : W} (h : a ∉ u) (f : W → Nat)
    (inv : ∀ l, f (rot l) = f l) :
    ws (a::u) 61 f % 61 =
      (ws u 61 f + f (List.replicate 61 a)) % 61 := by
  let z := startAt a (normal a f)
  have e := ws_mod (u := a::u) (k := 61) (f := f)
    (g := fun l => noHit a f l + allHit a 61 f l + around z 61 l) (around_mod a f inv)
  rw [ws_add,ws_add, no_sum h, all_sum h, around_total (a::u) 60 61 z] at e
  exact e.trans (by omega)

theorem constant_walk (A : Matrix) (a n : Nat) :
    path A a (List.replicate n a) a = (A a a)^(n+1) := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [List.replicate_succ, path, ih, Nat.pow_succ _ (n+1),Nat.mul_comm]

/-- Powers start at one since all traces here count nonempty walks. -/
def power (u : W) (A : Matrix) : Nat → Matrix
  | 0 => fun x y => if x = y then 1 else 0
  | 1 => A
  | k+2 => fun x y => total u fun t => A x t * power u A (k+1) t y

def tr (u : W) (A : Matrix) := total u (fun i => A i i)
def traces (u : W) (A : Matrix) (k : Nat) := tr u (power u A k)

theorem entry (u : W) (A : Matrix) (k x y : Nat) :
    power u A (k+1) x y = ws u k (fun l => path A x l y) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [power,ws]
    apply total_congr
    intro a _
    rw [ih]
    exact (ws_mul u k (A x a) (fun l => path A a l y)).symm

theorem trace_words (u : W) (A : Matrix) (k : Nat) :
    traces u A (k+1) = ws u (k+1) (loopWeight A) := by
  unfold traces tr
  rw [ws]
  exact total_congr fun i _ => entry u A k i i

theorem frobenius61 (A : Matrix) {u : W} (h : u.Nodup) :
    traces u A 61 % 61 = traces u A 1 % 61 := by
  rw [trace_words u A 60]
  change ws u 61 (loopWeight A) % 61 = tr u A % 61
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨hn,hu⟩ := List.nodup_cons.mp h
    rw [split_mod hn (loopWeight A) (loop_rot A)]
    change (ws u 61 (loopWeight A) + path A a (List.replicate 60 a) a) % 61 =
      (A a a + tr u A) % 61
    rw [constant_walk,Nat.add_mod,Nat.add_mod (A a a),ih hu, fermat61, Nat.add_comm]

end E552.PowerTrace
#print axioms E552.PowerTrace.frobenius61

