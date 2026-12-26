import Geom11Near
namespace Square.Geom
variable {s k c b F W : Nat}

private theorem fewLarge (hc : 2048≤c) (hk : 10000*(c*(c*c))≤k) :
    10000000*c ≤ k ∧ 10000*(c*c) ≤ k ∧ 10000000000 ≤ k := by
  have a := Nat.mul_le_mul_right c hc
  have d := Nat.mul_le_mul_right (c*c) hc
  omega

private theorem beyond (hc : 2048≤c) (hk : 10000*(c*(c*c))≤k)
    (hs : c<s) (sm : 10000*s≤k) :
    1024*(s*(s*s)) < ((s-c)*(s-c))*k := by
  have pos : 0<k := by omega
  by_cases h : s≤2*c
  · have f := Nat.mul_le_mul h (Nat.mul_le_mul h h)
    rw [Nat.mul_mul_mul_comm 2 c 2 c,Nat.mul_mul_mul_comm 2 c (2*2) (c*c)] at f
    have z := Nat.mul_le_mul_right k (show 1≤(s-c)*(s-c) from Nat.mul_pos (by omega) (by omega))
    rw [Nat.one_mul] at z
    omega
  · have e := Nat.mul_le_mul (show s≤2*(s-c) by omega) (show s≤2*(s-c) by omega)
    rw [Nat.mul_mul_mul_comm] at e
    have l := Nat.mul_le_mul_left s e
    rw [Nat.mul_left_comm s (2*2),Nat.mul_comm s ((s-c)*(s-c))] at l
    have z := Nat.mul_lt_mul_of_pos_left (show 4096*s<k by omega)
      (show 0<(s-c)*(s-c) from Nat.mul_pos (by omega) (by omega))
    rw [Nat.mul_left_comm _ 4096] at z
    omega

theorem high_offset (hc : 2048≤c) (hk : 10000*(c*(c*c))≤k)
    (hs : c<s) (sm : 10000*s≤k)
    (cnt : b=(2*s+1)*k+s*s+s+1)
    (upper : W*W≤4*(b*(b*b)))
    (line : b*(k+s+1) ≤ (s+c+1)*k^2 + F + W)
    (small : 4*F≤k^2) : False := by
  have kp : 0<k := by omega
  have cap : b≤4*s*k := by
    have a := Nat.mul_le_mul_left s (show 2*s≤k by omega)
    rw [Nat.mul_left_comm] at a
    have d := Nat.mul_le_mul_right k (show 2≤s by omega)
    have e := Nat.mul_le_mul_left s (show 4≤k by omega)
    rw [Nat.mul_comm s 4] at e
    rw [cnt,Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2,Nat.mul_assoc 4]
    omega
  have b' := Nat.mul_le_mul (show (2*s+1)*k≤b by omega) (show k≤k+s+1 by omega)
  rw [Nat.mul_assoc (2*s+1),← Nat.pow_two,Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2] at b'
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at line
  have m := Nat.mul_le_mul_right (k^2) (show 1≤s-c by omega)
  rw [Nat.one_mul,Nat.sub_mul] at m
  have lo : (s-c)*(k*k)≤2*W := by rw [← Nat.pow_two,Nat.sub_mul]; omega
  have zz := Nat.mul_le_mul lo lo
  rw [Nat.mul_mul_mul_comm (s-c),Nat.mul_mul_mul_comm 2 W] at zz
  have dd := Nat.mul_le_mul cap (Nat.mul_le_mul cap cap)
  rw [show 4*s*k*(4*s*k*(4*s*k)) = 64*((s*(s*s))*(k*(k*k))) by
    rw [show 64=4*4*4 by decide]; ac_rfl] at dd
  have w := Nat.mul_lt_mul_of_pos_right (beyond hc hk hs sm)
    (Nat.mul_pos kp (Nat.mul_pos kp kp))
  rw [Nat.mul_assoc 1024,show (s-c)*(s-c)*k*(k*(k*k)) =
    (s-c)*(s-c)*(k*k*(k*k)) by ac_rfl] at w
  omega

theorem low_offset (hc : 2048≤c) (hk : 10000*(c*(c*c))≤k)
    (hs : s<c) (cnt : b=(2*s+1)*k+s*s+s+1)
    (line : (s+c+1)*k^2 ≤ b*(k+s+1) + F)
    (small : 4*F≤k^2) : False := by
  obtain ⟨kc,kc2,_⟩ := fewLarge hc hk
  have pos : 0<k*k := Nat.mul_pos (by omega) (by omega)
  have cc := Nat.mul_le_mul_right c hc
  have ss := Nat.mul_le_mul (Nat.le_of_lt hs) (Nat.le_of_lt hs)
  have nn := Nat.mul_le_mul_right k (show 2*s+1≤2*c by omega)
  have ls := Nat.mul_le_mul_right k (show 1≤c by omega)
  rw [Nat.one_mul] at ls
  have bc : b≤3*c*k := by
    rw [Nat.mul_assoc 3]
    rw [Nat.mul_assoc 2] at nn
    omega
  have z := Nat.mul_le_mul bc (show s+1≤c by omega)
  rw [show 3*c*k*c=3*((c*c)*k) by ac_rfl] at z
  have q := Nat.mul_le_mul_right k (show b≤(2*s+1)*k+2*(c*c) by omega)
  rw [Nat.add_mul,Nat.mul_assoc (2*s+1),Nat.mul_assoc 2 (c*c)] at q
  have x := Nat.mul_le_mul_right k kc2
  rw [Nat.mul_assoc] at x
  have h := Nat.mul_le_mul_right (k*k) (show 2*s+1+1≤s+c+1 by omega)
  rw [Nat.add_mul (2*s+1),Nat.one_mul] at h
  rw [Nat.pow_two,Nat.add_assoc k s 1,Nat.mul_add b k] at line
  rw [Nat.pow_two] at small
  omega

theorem offset (hc : 2048≤c) (hk : 10000*(c*(c*c))≤k) (sm : 10000*s≤k)
    (cnt : b=(2*s+1)*k+s*s+s+1)
    (upper : W*W≤4*(b*(b*b)))
    (line : b*(k+s+1) ≤ (s+c+1)*k^2 + F + W ∧ (s+c+1)*k^2 ≤ b*(k+s+1) + F)
    (small : 4*F≤k^2) : s=c := by
  have ne : ¬ c<s := fun h => high_offset hc hk h sm cnt upper line.1 small
  have en : ¬ s<c := fun h => low_offset hc hk h cnt line.2 small
  omega

end Square.Geom
