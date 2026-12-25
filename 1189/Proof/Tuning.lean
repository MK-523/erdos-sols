import Std

/-!
# Exact tuning of a family of cardinalities

In the construction an ordinary increase has integer cost r_q − 1.
Each exceptional pair can contribute either zero or one additional
unit. The greedy proof works all the way to the total cost including
those exceptional steps. Costs and lists may be zero or empty.
-/

namespace E1189.Tuning

/-- The sum of the costs selected by a binary list. All theorems
below ensure that the two lists have the same length. -/
def paid : List Nat → List Bool → Nat
  | d :: ds, bit :: bs => (if bit then d else 0) + paid ds bs
  | _, _ => 0

/-- Take the longest affordable initial segment, then stop. -/
def takeSteps : List Nat → Nat → List Bool
  | [], _ => []
  | d :: ds, n =>
    if d ≤ n then true :: takeSteps ds (n-d)
    else List.replicate (ds.length+1) false

@[simp] theorem steps_length (ds : List Nat) (n : Nat) :
    (takeSteps ds n).length = ds.length := by
  induction ds generalizing n with
  | nil => rfl
  | cons d ds ih =>
    rw [takeSteps]
    split <;> simp [ih]

theorem pay_none (ds : List Nat) :
    paid ds (List.replicate ds.length false) = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [List.replicate_succ, paid, ih]

/-- With u unit choices, steps of cost through u+1 suffice. -/
theorem remainder (ds : List Nat) (n u : Nat)
    (cost : ∀ d ∈ ds, d ≤ u + 1) (room : n ≤ ds.sum + u) :
    paid ds (takeSteps ds n) ≤ n ∧ n ≤ paid ds (takeSteps ds n) + u := by
  induction ds generalizing n with
  | nil => simpa [paid] using room
  | cons d ds ih =>
    rw [List.sum_cons] at room
    rw [takeSteps]
    split
    next h =>
      have recstep := ih (n-d) (fun q hq => cost q (List.mem_cons_of_mem _ hq)) (by omega)
      simp only [paid, if_true]
      omega
    next h =>
      have hd := cost d (List.mem_cons_self)
      rw [show ds.length+1 = (d::ds).length by rfl, pay_none]
      omega

/-- A target up to the number of unit choices is realized by a mask. -/
theorem unit_steps {n u : Nat} (room : n ≤ u) :
    ∃ bs : List Bool, bs.length = u ∧ paid (List.replicate u 1) bs = n := by
  let ds := List.replicate u 1
  have small : ∀ d ∈ ds, d ≤ 0+1 := by
    intro d hd
    have h := List.mem_replicate.mp hd
    omega
  have total : ds.sum = u := by simp [ds]
  have h := remainder ds n 0 small (by omega)
  exact ⟨takeSteps ds n, by rw [steps_length]; simp [ds], by change paid ds _ = n; omega⟩

/-- Every integer in the full closed interval has a binary realization.
In particular n may be the total ordinary cost. -/
theorem interpolate (ds : List Nat) {B u n : Nat} (cost : ∀ d ∈ ds, d ≤ B)
    (capacity : B ≤ u) (room : n ≤ ds.sum + u) :
    ∃ bits extra : List Bool, bits.length = ds.length ∧ extra.length = u ∧
      paid ds bits + paid (List.replicate u 1) extra = n := by
  have h := remainder ds n u (fun d hd => Nat.le_trans (cost d hd) (by omega)) room
  obtain ⟨bs,hlen,hpay⟩ := unit_steps (n := n - paid ds (takeSteps ds n)) (u := u) (by omega)
  exact ⟨takeSteps ds n, bs, steps_length ds n, hlen, by omega⟩

#print axioms interpolate

/-- A single bounded variable translates a whole interval by multiples
of d. There are no gaps when the interval is wide enough. -/
theorem translate {d lo hi left right n : Nat}
    (legal : lo ≤ hi) (wide : left + d ≤ right + 1)
    (low : d * lo + left ≤ n) (high : n ≤ d * hi + right) :
    ∃ t : Nat, lo ≤ t ∧ t ≤ hi ∧ d * t + left ≤ n ∧ n ≤ d * t + right := by
  by_cases h : d * hi + left ≤ n
  · exact ⟨hi,legal,Nat.le_refl _,h,high⟩
  have hd : 0 < d := by
    by_cases he : d = 0
    · simp [he] at h low
      omega
    · omega
  let t := (n-left)/d
  have hl : lo ≤ t := (Nat.le_div_iff_mul_le hd).mpr
    (by rw [Nat.mul_comm]; omega)
  have ha : d * t ≤ n-left := Nat.mul_div_le _ _
  have hh : t ≤ hi := by
    by_cases bad : hi ≤ t
    · have hm := Nat.mul_le_mul_left d bad
      omega
    · omega
  have hb : n-left < d*(t+1) := Nat.lt_mul_div_succ _ hd
  rw [Nat.mul_succ] at hb
  exact ⟨t,hl,hh,by omega,by omega⟩

/-- An ordinary pair is described by r_q and the two endpoints for t. -/
structure Block where
  r : Nat
  lo : Nat
  hi : Nat
  legal : lo ≤ hi

def lower : List Block → Nat
  | [] => 0
  | h :: rest => (h.r-1) * h.lo + lower rest

def upper : List Block → Nat
  | [] => 0
  | h :: rest => (h.r-1) * h.hi + upper rest

def legalValues : List Block → List Nat → Prop
  | [], [] => True
  | h :: rest, t :: ts => h.lo ≤ t ∧ t ≤ h.hi ∧ legalValues rest ts
  | _, _ => False

def weight : List Block → List Nat → Nat
  | h :: rest, t :: ts => (h.r-1) * t + weight rest ts
  | _, _ => 0

theorem lower_le_upper (rows : List Block) : lower rows ≤ upper rows := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons h rest ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h.legal) ih

/-- A choice of the ordinary variables and a binary mask for the
exceptional variables realizes every target in the full interval. -/
theorem intervals (rows : List Block) {n u : Nat}
    (small : ∀ h ∈ rows, h.r-1 ≤ u+1)
    (low : lower rows ≤ n) (high : n ≤ upper rows + u) :
    ∃ ts : List Nat, ∃ bs : List Bool, legalValues rows ts ∧ bs.length = u ∧
      weight rows ts + paid (List.replicate u 1) bs = n := by
  induction rows generalizing n with
  | nil =>
    rw [upper, Nat.zero_add] at high
    obtain ⟨bs,len,eq⟩ := unit_steps high
    exact ⟨[],bs,True.intro,len,by change 0 + paid _ _ = _; rw [Nat.zero_add,eq]⟩
  | cons h rest ih =>
    rw [lower] at low
    rw [upper, Nat.add_assoc] at high
    have sm := small h List.mem_cons_self
    have le := lower_le_upper rest
    obtain ⟨t,a,b,c,d⟩ := translate h.legal (by omega) low high
    obtain ⟨ts,bs,ok,len,eq⟩ := ih (n := n-(h.r-1)*t)
      (fun g hg => small g (List.mem_cons_of_mem _ hg)) (by omega) (by omega)
    exact ⟨t::ts,bs,⟨a,b,ok⟩,len,by rw [weight]; omega⟩

/-- Equation (6). The offset is independent of all t-values. There are
u exceptional pairs of cost one whose values are one plus a Boolean.
Only the lower and upper ordinary choices with all exceptional values
equal to one are needed to bracket k. -/
theorem exact_cardinality (rows : List Block) {k B u offset : Nat}
    (cost : ∀ h ∈ rows, h.r-1 ≤ B) (capacity : B ≤ u)
    (low : offset + u + lower rows ≤ k)
    (high : k ≤ offset + u + upper rows) :
    ∃ ts : List Nat, ∃ bs : List Bool, legalValues rows ts ∧ bs.length = u ∧
      offset + u + weight rows ts + paid (List.replicate u 1) bs = k := by
  obtain ⟨ts,bs,ok,len,eq⟩ := intervals rows (u := u) (n := k-(offset+u))
    (fun h hh => Nat.le_trans (cost h hh) (by omega)) (by omega) (by omega)
  exact ⟨ts,bs,ok,len,by omega⟩


/-- Convert the exceptional mask to the actual values t_{p,q₀}. -/
def special (bs : List Bool) : List Nat :=
  bs.map (fun b => if b then 2 else 1)

theorem special_values (bs : List Bool) : ∀ t ∈ special bs, t = 1 ∨ t = 2 := by
  intro t ht
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ht
  cases b <;> decide

theorem special_sum (bs : List Bool) :
    (special bs).sum = bs.length + paid (List.replicate bs.length 1) bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [special, List.map_cons, List.sum_cons, ← special, ih, List.length_cons,
      List.replicate_succ, paid]
    cases b <;> simp <;> omega

/-- The direct form of (6), with the actual row parameters. -/
theorem realize (rows : List Block) {k B u offset : Nat}
    (cost : ∀ h ∈ rows, h.r-1 ≤ B) (capacity : B ≤ u)
    (low : offset + u + lower rows ≤ k)
    (high : k ≤ offset + u + upper rows) :
    ∃ ts visits : List Nat, legalValues rows ts ∧ ts.length = rows.length ∧
      visits.length = u ∧ (∀ t ∈ visits, t = 1 ∨ t = 2) ∧
      offset + weight rows ts + visits.sum = k := by
  obtain ⟨ts,bs,ok,len,eq⟩ := exact_cardinality rows cost capacity low high
  have sizes (xs : List Block) (values : List Nat)
      (h : legalValues xs values) : values.length = xs.length := by
    induction xs generalizing values with
    | nil =>
      cases values with
      | nil => rfl
      | cons => exact False.elim h
    | cons g gs ih =>
      cases values with
      | nil => exact False.elim h
      | cons y ys =>
        change g.lo ≤ y ∧ y ≤ g.hi ∧ legalValues gs ys at h
        simp only [List.length_cons, ih ys h.2.2]
  refine ⟨ts,special bs,ok,sizes _ _ ok,by simp [special,len],special_values bs,?_⟩
  rw [special_sum, len]
  omega

#print axioms realize
#print axioms intervals
#print axioms exact_cardinality
end E1189.Tuning
