import Std
namespace GirthBounds

theorem at_most_three {i j v d : Nat} (before : i ≤ v + 2)
    (lastTurn : v + d < i) (lastSteps : j ≤ v + d + 2)
    (aged : 1 ≤ d) :
    j ≤ v + 3 ∧ (j = v + 3 → j = i + 1) := by omega

theorem room {n i j k a b l : Nat} (hn : 3*k + 6 ≤ n)
    (ord : i ≤ j) (diff : j ≤ i + 2) (hi : i < k)
    (ca : a ≤ k - i) (cb : b ≤ k-i-1) (ca' : a ≤ j + 1)
    (age : l ≤ 3) (ha : l = 3 → j=i+1) :
    a+b+1 ≤ (n - i - j + l + 1)/2 - l := by omega

theorem sparse {n i j k a b l : Nat} (hn : 2*k + 5 ≤ n)
    (diff : j ≤ i + 2) (hi : i < k)
    (ca : a ≤ (k - i + 1)/2) (cb : b ≤ (k-i)/2)
    (age : l ≤ 3) (ha : l = 3 → j=i+1) :
    a+b+1 ≤ (n - i - j + l + 1)/2 - l := by omega

theorem profile {n i j a b l : Nat} (h : i+j+l+2*(a+b)+1 ≤ n) :
    a+b+1 ≤ (n-i-j+l+1)/2-l := by omega

theorem direction {p q a : Nat} (all : q ≤ a) (cap : a < (p+q+1)/2) :
    q+1 ≤ p := by omega

theorem room_mass {r q d b : Nat} (pos : 0 < q)
    (mass : r * (d+b+1) ≤ d + q*b) : r < q := by
  by_cases bad : r < q
  · exact bad
  have u := Nat.mul_le_mul_right (d+b+1) (show q ≤ r by omega)
  have v := Nat.mul_le_mul_right d (show 1 ≤ q by omega)
  rw [Nat.one_mul] at v
  rw [Nat.mul_add, Nat.mul_add] at u
  omega

theorem restore {p q r : Nat} (m : q ≤ p) (small : r < q) :
    (p+q)/2 ≤ (p-r)+(q-1) := by omega

theorem middle {n k i j : Nat} (hn : 2*k < n)
    (hi : i < j) (hj : j ≤ n) (h : n-k ≤ j-i) :
    i ≤ k ∧ n - j ≤ k := by omega

#print axioms at_most_three
#print axioms room
#print axioms sparse
#print axioms profile
#print axioms direction
#print axioms room_mass
#print axioms restore
#print axioms middle
end GirthBounds
