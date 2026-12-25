import PackedIndex
namespace E1189.Packed.Fixed

def address (B k z D h a x q i : ℕ) :=
  (((((z*B^k+D)*(k+1)+h)*B^k+a)*2^k+x)*2^k+q)*k+i

def total (B k : ℕ) := B*B^k*(k+1)*B^k*2^k*2^k*k

def width (p k : ℕ) := 2*(p*(k+1)+k)+2

def Legal (B z D h i : ℕ) :=
  let d := digit B D i
  1 < d ∧ d + z < B ∧ (i=h ∨ d ≠ digit B D h)

def Matches (B D h a x q i : ℕ) :=
  i ≠ h ∧ digit B D i * q + digit B a i = x

theorem address_lt {B k z D h a x q i : ℕ}
    (hz : z < B) (hD : D < B^k) (hh : h < k+1)
    (ha : a < B^k) (hx : x < 2^k) (hq : q < 2^k) (hi : i < k) :
    address B k z D h a x q i < total B k :=
  inner_lt (inner_lt (inner_lt (inner_lt (inner_lt (inner_lt hz hD) hh) ha) hx) hq) hi

end E1189.Packed.Fixed
