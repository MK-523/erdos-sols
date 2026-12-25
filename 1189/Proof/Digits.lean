import BaseChain

/-!
# Constructing the entire base over integer residue classes

The list is in descending order, so recursive calls treat smaller
bases first. The radix n contributes e n digits. Digit j, indexed
from 0, uses the moduli n^(j+1) * u for u in mult n j. All multipliers
must divide the period coming from earlier bases. No separation, CRT
witnesses, disjointness, or indivisibility conditions are assumed.
-/

namespace E1189.Chain.Digits
open Finset

variable (e : ℕ → ℕ) (mult : ℕ → ℕ → Finset ℕ)

/-- The period after all digits in the list have been used. -/
def D : List ℕ → ℕ
  | [] => 1
  | n :: ns => D ns * n ^ e n

/-- The labels for digit j of base n. -/
def block (n j : ℕ) : Finset ℕ :=
  (mult n j).image fun u => n ^ (j+1) * u

/-- Append the first j digits of n to a previous set T. -/
def add (n : ℕ) (T : Finset ℕ) : ℕ → Finset ℕ
  | 0 => T
  | j+1 => add n T j ∪ block mult n j

def moduli : List ℕ → Finset ℕ
  | [] => ∅
  | n :: ns => add mult n (moduli ns) (e n)

def count : List ℕ → ℕ
  | [] => 0
  | n :: ns => count ns + e n * (n-1)

def weight (n j : ℕ) : ℚ :=
  reciprocal (mult n j) / (n:ℚ)^(j+1)

def mass : List ℕ → ℚ
  | [] => 0
  | n :: ns => mass ns + ∑ j ∈ range (e n), weight mult n j

def first : List ℕ → ℚ
  | [] => 0
  | n :: ns => first ns + reciprocal (mult n 0) / (n:ℚ)

/-- Divisibility by the earlier period for each digit, in recursive
order. The pairwise condition below is stated on the radices themselves. -/
def supply : List ℕ → Prop
  | [] => True
  | n :: ns => (∀ j < e n, ∀ u ∈ mult n j, u ∣ D e ns) ∧ supply ns

structure Ready (ns : List ℕ) : Prop where
  radix : ∀ n ∈ ns, 1 < n
  pos : ∀ n ∈ ns, 0 < e n
  cop : ns.Pairwise Nat.Coprime
  size : ∀ n ∈ ns, ∀ j < e n, (mult n j).card = n-1
  divides : supply e mult ns

variable {e mult} {n j N : ℕ} {T : Finset ℕ} {ns : List ℕ}

theorem inject (hn : 1 < n) (j : ℕ) :
    Function.Injective (fun u : ℕ => n ^ (j+1) * u) :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < n)) h

theorem block_step (hn : 1 < n) (co : n.Coprime N)
    (size : (mult n j).card = n-1)
    (divide : ∀ u ∈ mult n j, u ∣ N) :
    Step (N*n^j) n (block mult n j) where
  radix := hn
  size := by
    rw [block,card_image_of_injective _ (inject hn j),size]
    omega
  divides := by
    intro d hd
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    rw [Nat.mul_assoc, ← Nat.pow_succ, Nat.mul_comm N]
    exact Nat.mul_dvd_mul_left _ (divide u hu)
  sep := by
    intro d hd
    obtain ⟨u,_,rfl⟩ := mem_image.mp hd
    apply separate_factor (Nat.pow_pos (n:=j) (by omega : 0 < n))
      (Nat.mul_comm N (n^j)) co
    rw [← Nat.pow_succ]
    exact dvd_mul_right _ _

theorem block_mass (hn : 1 < n) : reciprocal (block mult n j) = weight mult n j := by
  rw [block,reciprocal,sum_image (inject hn j).injOn,weight,reciprocal,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro u _
  rw [Nat.cast_mul,Nat.cast_pow,mul_comm ((n:ℚ)^(j+1)),div_mul_eq_div_div,
    div_eq_mul_inv (1 / (u:ℚ))]

theorem add_stats (b : Base N T) (hn : 1 < n) (co : n.Coprime N)
    (size : ∀ i < j, (mult n i).card = n-1)
    (divide : ∀ i < j, ∀ u ∈ mult n i, u ∣ N) :
    Base (N*n^j) (add mult n T j) ∧
    (add mult n T j).card = T.card + j*(n-1) ∧
    reciprocal (add mult n T j) = reciprocal T + ∑ i ∈ range j, weight mult n i := by
  induction j with
  | zero => simp [add,b]
  | succ j ih =>
    obtain ⟨bj,cj,mj⟩ := ih (fun i hi => size i (by omega)) (fun i hi => divide i (by omega))
    have step := block_step hn co (size j (by omega)) (divide j (by omega))
    have dis := step.disjoint bj
    rw [add]
    refine ⟨?_,?_,?_⟩
    · rw [Nat.pow_succ,← Nat.mul_assoc]
      exact step.extend bj
    · rw [card_union_of_disjoint dis,cj,block,card_image_of_injective _ (inject hn j),
        size j (by omega),Nat.succ_mul,Nat.add_assoc]
    · rw [sum_range_succ,← add_assoc, ← mj, ← block_mass hn]
      exact sum_union dis

theorem cop_D (h : ∀ q ∈ ns, n.Coprime q) : n.Coprime (D e ns) := by
  induction ns with
  | nil => simp [D]
  | cons q ns ih =>
    exact (ih (fun p hp => h p (List.mem_cons_of_mem _ hp))).mul_right
      ((h q (List.mem_cons_self)).pow_right _)

theorem Ready.tail {ns : List ℕ} (r : Ready e mult (n :: ns)) :
    Ready e mult ns where
  radix := fun p hp => r.radix p (List.mem_cons_of_mem _ hp)
  pos := fun p hp => r.pos p (List.mem_cons_of_mem _ hp)
  cop := (List.pairwise_cons.mp r.cop).2
  size := fun p hp => r.size p (List.mem_cons_of_mem _ hp)
  divides := r.divides.2

/-- Exact period, size and reciprocal sum for the constructed base. -/
theorem Ready.stats (r : Ready e mult ns) :
    Base (D e ns) (moduli e mult ns) ∧
    (moduli e mult ns).card = count e ns ∧
    reciprocal (moduli e mult ns) = mass e mult ns := by
  induction ns with
  | nil => exact ⟨start,rfl,by simp [moduli,reciprocal,mass]⟩
  | cons n ns ih =>
    obtain ⟨b,c,m⟩ := ih r.tail
    have res := add_stats b (r.radix n List.mem_cons_self)
      (cop_D (List.pairwise_cons.mp r.cop).1)
      (r.size n List.mem_cons_self) r.divides.1
    rw [c,m] at res
    exact res

theorem Ready.base (r : Ready e mult ns) : Base (D e ns) (moduli e mult ns) :=
  r.stats.1

theorem Ready.card (r : Ready e mult ns) : (moduli e mult ns).card = count e ns :=
  r.stats.2.1

theorem Ready.reciprocal_eq (r : Ready e mult ns) :
    reciprocal (moduli e mult ns) = mass e mult ns := r.stats.2.2

theorem mem_add {x : ℕ} (hx : x ∈ add mult n T j) :
    x ∈ T ∨ ∃ i < j, ∃ u ∈ mult n i, x = n^(i+1) * u := by
  induction j with
  | zero => exact Or.inl hx
  | succ j ih =>
    rcases mem_union.mp hx with h | h
    · rcases ih h with hin | ⟨i,hi,u,hu,e⟩
      · exact Or.inl hin
      · exact Or.inr ⟨i,by omega,u,hu,e⟩
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact Or.inr ⟨j,by omega,u,hu,rfl⟩

theorem decompose {x : ℕ} (hx : x ∈ moduli e mult ns) :
    ∃ n ∈ ns, ∃ j < e n, ∃ u ∈ mult n j, x = n^(j+1) * u := by
  induction ns with
  | nil => simp [moduli] at hx
  | cons n ns ih =>
    rcases mem_add hx with h | h
    · obtain ⟨p,hp,h⟩ := ih h
      exact ⟨p,List.mem_cons_of_mem _ hp,h⟩
    · exact ⟨n,List.mem_cons_self,h⟩

theorem Ready.height (r : Ready e mult ns) {X : ℕ}
    (bound : ∀ n ∈ ns, ∀ j < e n, ∀ u ∈ mult n j, n^(e n) * u ≤ X) :
    ∀ x ∈ moduli e mult ns, x ≤ X := by
  intro x hx
  obtain ⟨n,hn,i,hi,u,hu,rfl⟩ := decompose hx
  have pos : 0 < n := (Nat.zero_lt_one.trans (r.radix n hn))
  exact (Nat.mul_le_mul_right u (Nat.pow_le_pow_right pos hi)).trans (bound n hn i hi u hu)

theorem Ready.height_of_size (r : Ready e mult ns) {Y : ℕ}
    (bounded : ∀ n ∈ ns, n^(e n) ≤ Y)
    (small : ∀ n ∈ ns, ∀ j < e n, ∀ u ∈ mult n j, u ≤ 2*n) :
    ∀ x ∈ moduli e mult ns, x ≤ 2*Y^2 := by
  apply r.height
  intro n hn j hj u hu
  have high : n ≤ Y := (Nat.le_self_pow (by have := r.pos n hn; omega) n).trans (bounded n hn)
  refine (Nat.mul_le_mul (bounded n hn)
    ((small n hn j hj u hu).trans (Nat.mul_le_mul_left 2 high))).trans ?_
  rw [Nat.pow_two]
  exact le_of_eq (by ac_rfl)

theorem nonnegative (T : Finset ℕ) : 0 ≤ reciprocal T :=
  sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem Ready.mass_lower (r : Ready e mult ns) :
    first mult ns ≤ reciprocal (moduli e mult ns) := by
  rw [r.reciprocal_eq]
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [first,mass]
    apply add_le_add (ih r.tail)
    have hn : 0 ∈ range (e n) := mem_range.mpr (r.pos n List.mem_cons_self)
    have h := single_le_sum (f:=weight mult n)
      (fun j _ => div_nonneg (nonnegative (mult n j)) (pow_nonneg (Nat.cast_nonneg _) _)) hn
    simpa [weight] using h

/-- An arithmetic top-power test, valid even for negative integers. -/
theorem Ready.divides_int (r : Ready e mult ns) {z : ℤ}
    (h : ∀ n ∈ ns, ((n^(e n) : ℕ) : ℤ) ∣ z) :
    ((D e ns:ℕ):ℤ) ∣ z := by
  induction ns with
  | nil => simp [D]
  | cons n ns ih =>
    have a := ih r.tail (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have b := h n List.mem_cons_self
    have cop := (cop_D (e:=e) (List.pairwise_cons.mp r.cop).1).symm.pow_right (e n)
    exact Int.natCast_dvd.mpr (cop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp a)
      (Int.natCast_dvd.mp b))

theorem Ready.top (r : Ready e mult ns) {L : Type} {multiplier : L → ℕ}
    (occurs : ∀ n ∈ ns, ∃ i, n^(e n) ∣ multiplier i) :
    ∀ z : ℤ, (∀ i, (multiplier i : ℤ) ∣ z) → ((D e ns:ℕ):ℤ) ∣ z := by
  intro z hz
  apply r.divides_int
  intro n hn
  obtain ⟨i,hi⟩ := occurs n hn
  exact dvd_trans (Int.natCast_dvd_natCast.mpr hi) (hz i)

theorem top_dvd (e : ℕ → ℕ) {n : ℕ} (hn : n ∈ ns) : n ^ e n ∣ D e ns := by
  induction ns with
  | nil => simp at hn
  | cons q ns ih =>
    rcases List.mem_cons.mp hn with rfl | hm
    · exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (ih hm) _

theorem Ready.coprime (_r : Ready e mult ns) {W : ℕ}
    (h : ∀ n ∈ ns, n.Coprime W) : (D e ns).Coprime W :=
  (cop_D (fun n hn => (h n hn).symm)).symm

/-- It suffices to check divisibility by the product of all *smaller*
prime powers in the full list. -/
theorem ordered_supply (ord : ns.Pairwise (· > ·))
    (h : ∀ n ∈ ns, ∀ j < e n, ∀ u ∈ mult n j, u ∣ D e (ns.filter (· < n))) :
    supply e mult ns := by
  induction ns with
  | nil => trivial
  | cons n ns ih =>
    obtain ⟨lt,ord⟩ := List.pairwise_cons.mp ord
    constructor
    · have he : (n :: ns).filter (· < n) = ns := by
        simpa using (List.filter_eq_self.mpr (show ∀ p ∈ ns, decide (p < n) = true
          from fun p hp => decide_eq_true (lt p hp)))
      exact he ▸ h n List.mem_cons_self
    · apply ih ord
      intro p hp
      have ne : ¬ n < p := Nat.not_lt.mpr (lt p hp).le
      simpa [ne] using h p (List.mem_cons_of_mem _ hp)

theorem ready_of_primes (ord : ns.Pairwise (· > ·))
    (prime : ∀ n ∈ ns, Nat.Prime n)
    (exps : ∀ n ∈ ns, 0 < e n)
    (size : ∀ n ∈ ns, ∀ j < e n, (mult n j).card = n-1)
    (h : ∀ n ∈ ns, ∀ j < e n, ∀ u ∈ mult n j, u ∣ D e (ns.filter (· < n))) :
    Ready e mult ns where
  radix n hn := (prime n hn).one_lt
  pos := exps
  cop := ord.imp_of_mem fun {a b} ha hb ht =>
    (Nat.coprime_primes (prime a ha) (prime b hb)).mpr (Ne.symm (Nat.ne_of_lt ht))
  size := size
  divides := ordered_supply ord h

#print axioms Ready.base
#print axioms Ready.stats
#print axioms Ready.height_of_size
#print axioms Ready.mass_lower
#print axioms Ready.top
#print axioms ready_of_primes

end E1189.Chain.Digits

