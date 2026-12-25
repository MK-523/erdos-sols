import WideAssembly
noncomputable section
namespace E1189.Ten
open Wide Finset Construct Construct.Data Chain
open scoped Classical
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 5000
set_option linter.unusedSectionVars false
variable {u s k x : ℕ}

def medium (u : ℕ) := (range (u^800+1)).filter fun q => q.Prime ∧ u^600 < q
abbrev Mid (u : ℕ) := ↥(medium u)
abbrev Q (u : ℕ) := Option (Mid u)
abbrev System (u : ℕ) := Data (Fin 17) (Big u) (Q u)

theorem q_range (q : Mid u) : q.val.Prime ∧ u^600 < q.val ∧ q.val ≤ u^800 := by
  obtain ⟨m,p,h⟩ := mem_filter.mp q.property
  exact ⟨p,h,Nat.le_of_lt_succ (mem_range.mp m)⟩

def scaled (u e p : ℕ) := if u^e < p then Wide.cap u p else 4*Wide.cap u p/5

def depthQ : Q u → ℕ
  | none => 2
  | some q => 1 + scaled u 700 q.val

def topR (p : Big u) := scaled u 900 p.val
def topT (p : Big u) : Q u → ℕ
  | none => 0
  | some _ => if u^1002 < p.val then scaled u 1100 p.val else 0

def height (p : Big u) := if u^1002 < p.val then u^1001 else u^801
def initialT (p : Big u) : Q u → ℕ
  | none => 0
  | some _ => if u^1002 < p.val then 1 else 0
def primeQ (a : Choice u) : Q u → ℕ
  | none => a.f (.inr (.inr ()))
  | some b => b.val

def form (a : Choice u) (R : Big u → ℕ) (t : Big u → Q u → ℕ) : System u where
  group := side
  g i := a.f (.inl i)
  s i j := a.f (.inr (.inl (i,j)))
  q := primeQ a
  p i := i.val
  t := t
  r := depthQ
  h := height
  R := R
  axis := roundAxis _
  gatePos i := (a.prime (.inl i)).pos

end E1189.Ten
