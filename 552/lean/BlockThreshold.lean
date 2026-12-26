import Init

namespace E552.Block
def rate (m : Nat) := 100*(m+1)
def budget (a s : Nat) := 65536*(1000*s)*(1000*s)*(a+1)^2+3*s
def start (a m : Nat) :=
  let s := rate m
  4*a+2000 + s*(2*a+209+2*s) + (s*s)*(2*budget a s)

variable {a c m e f p h t s A l : Nat}

theorem selection_error (pc : p ≤ c) (tc : t ≤ c)
    (high : 2*s ≤ c) (big : s*s*(2*A) ≤ c)
    (bound : e*e ≤ p*(e + A*(t*t))) :
    s*e ≤ c*c := by
  by_cases small : e ≤ 2*c
  · exact Nat.le_trans (Nat.mul_le_mul_left _ small)
      (by rw [Nat.mul_left_comm]; rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ high)
  have es : e*e ≤ 2*A*(c*c)*c := by
    have d := Nat.le_trans bound (Nat.mul_le_mul pc (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul tc tc)) e))
    have r := Nat.mul_le_mul_right e (show 2*c ≤ e by omega)
    rw [Nat.mul_assoc] at r
    rw [Nat.mul_add,Nat.mul_comm c (A*(c*c))] at d
    rw [Nat.mul_assoc 2,Nat.mul_assoc 2]
    omega
  have w : (s*e)*(s*e) ≤ (c*c)*(c*c) := by
    rw [Nat.mul_mul_mul_comm (s) e]
    calc
      _ ≤ s*s*(2*A*(c*c)*c) := Nat.mul_le_mul_left _ es
      _ = s*s*(2*A)*((c*c)*c) := by ac_rfl
      _ ≤ c*((c*c)*c) := Nat.mul_le_mul_right _ big
      _ = _ := by ac_rfl
  exact Nat.le_of_not_gt fun h => Nat.not_lt_of_ge w (Nat.mul_self_lt_mul_self h)

theorem ample (big : start a m ≤ c) : 4*a+2000 ≤ c := by
  unfold start at big
  dsimp only at big
  omega

theorem limits (big : start a m ≤ c) (sm : s=rate m)
    (q : l = (c-a-201)/(s+1)) (sl : t=s*l) :
    a+(s+1)*l+1 ≤ c-200 ∧ t ≤ c ∧ c ≤ t+l+a+201+s ∧ c ≤ 3*t := by
  have ac := ample big
  unfold start at big
  dsimp only at big
  rw [← sm] at big
  have sg : 100 ≤ s := by unfold rate at sm; omega
  have low := Nat.mul_le_mul_right (2*a+209+2*s) sg
  have z := Nat.mod_add_div (c-a-201) (s+1)
  have z' := Nat.mod_lt (c-a-201) (show 0<s+1 by omega)
  have lt := Nat.mul_le_mul_right l sg
  rw [← q, Nat.add_mul, Nat.one_mul,← sl] at z
  rw [Nat.add_mul,Nat.one_mul, ← sl]
  omega

theorem near_one (big : start a m ≤ c) (sm : s=rate m)
    (eq : p=c-a) (q : l=(c-a-201)/(s+1)) (sl : t=s*l)
    (bound : e*e ≤ p*(e+budget a s*(t*t)))
    (routes : t*p ≤ t+p+e+h) :
    m*(c^2) ≤ (m+1)*h := by
  have near := limits big sm q sl
  unfold start at big
  dsimp only at big
  rw [← sm] at big
  have pc : p ≤ c := by omega
  have tc : t ≤ c := by omega
  have high : 2*s ≤ c := by
    have z := Nat.mul_le_mul_left s (show 2 ≤ 2*a+209+2*s by omega)
    rw [Nat.mul_two] at z
    omega
  have es : s*s*(2*budget a s) ≤ c := by omega
  have err := selection_error pc tc high es bound
  let R := 2*a+209+2*s
  have base : c*c ≤ h + (e+R*c+l*c) := by
    have e₁ := Nat.mul_le_mul_right p near.2.2.1
    simp only [Nat.add_mul] at e₁
    have e₂ := Nat.mul_le_mul_left c (show c ≤ p+a by omega)
    rw [Nat.mul_add, Nat.mul_comm c a] at e₂
    have e₃ := Nat.mul_le_mul_left a pc
    have e₄ := Nat.mul_le_mul_left s pc
    have e₅ := Nat.mul_le_mul_left l pc
    unfold R
    rw [Nat.add_mul _ (2*s),Nat.add_mul (2*a), Nat.mul_assoc 2 a, Nat.mul_assoc 2 s]
    omega
  have small : (m+1)*(e+R*c+l*c) ≤ c*c := by
    have d : s*R ≤ c := by unfold R; omega
    have v := Nat.mul_le_mul_right c d
    rw [Nat.mul_assoc] at v
    have w := Nat.mul_le_mul_right c tc
    rw [sl,Nat.mul_assoc] at w
    have z := Nat.mul_le_mul_right (e+R*c+l*c)
      (show 3*(m+1) ≤ s by unfold rate at sm; omega)
    rw [Nat.mul_assoc 3, Nat.mul_add s, Nat.mul_add s] at z
    omega
  have z := Nat.mul_le_mul_left (m+1) base
  rw [Nat.mul_add (m+1) h,Nat.add_mul m 1 (c*c),Nat.one_mul] at z
  rw [Nat.pow_two]
  omega
end E552.Block

