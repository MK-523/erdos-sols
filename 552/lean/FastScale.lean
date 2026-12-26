import Init
namespace E552.FastBlock

private theorem eliminate {h k g a B : Nat} (ga : g=k-a) (ak : a≤k) (hn : h≤k^2)
    (sq : h*(g*g)+h*h ≤ k^2*(h+g)+2*B*g) :
    h*h ≤ (1+2*a)*k*k^2 + 2*B*k := by
  have gk : g ≤ k := by omega
  have e : k^2 ≤ g*g+2*a*k := by
    rw [show k=g+a by omega]
    have r : (g+a)^2+a*a = g*g+2*a*(g+a) := by grind only
    omega
  have diff : k^2*h ≤ h*(g*g)+2*a*k*k^2 := by
    calc
      _ ≤ (g*g+2*a*k)*h := Nat.mul_le_mul_right h e
      _ ≤ _ := by
        rw [Nat.add_mul,Nat.mul_comm (g*g)]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _
  have dir := Nat.mul_le_mul_left (2*B) gk
  have self := Nat.mul_le_mul_left (k^2) gk
  rw [Nat.mul_add] at sq
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_comm k (k^2)]
  omega

private theorem cancel {h k Q j c : Nat} (jQ : Q=80*j)
    (bound : Q*c*k*j ≤ 2*k^2)
    (est : Q*(h*h) ≤ Q*c*k*k^2 + 4*h*k^2) : j*h ≤ k^2 := by
  apply Nat.le_of_not_lt
  intro bad
  have hp : 0 < h := by
    by_cases e : h=0
    · rw [e,Nat.mul_zero] at bad; omega
    · omega
  have u : Q*c*k*k^2 ≤ 2*h*k^2 := by
    calc
      _ ≤ Q*c*k*(j*h) := Nat.mul_le_mul_left _ (Nat.le_of_lt bad)
      _ = Q*c*k*j*h := by ac_rfl
      _ ≤ 2*k^2*h := Nat.mul_le_mul_right _ bound
      _ = 2*h*k^2 := by ac_rfl
  have v := Nat.mul_lt_mul_of_pos_right bad hp
  rw [jQ,show 80*j*(h*h)=80*(j*h*h) by ac_rfl,
    show 4*h*k^2=4*(k^2*h) by ac_rfl] at est
  rw [jQ,show 2*h*k^2=2*(k^2*h) by ac_rfl] at u
  omega

theorem scale {h k a g m B : Nat} (ga : g=k-a) (mp : 0<m)
    (large : 1000000*(a+m+1)*m^2 ≤ k) (hn : h≤k^2)
    (sq : h*(g*g)+h*h ≤ k^2*(h+g)+2*B*g)
    (cut : 8*(1000*m)*B ≤ h*(8*(1000*m)*m+g+g)) :
    100*m*h ≤ k^2 := by
  let Q := 8*(1000*m)
  let j := 100*m
  have one : 1 ≤ m^2 := Nat.pow_pos mp
  have ak : a ≤ k := by
    have e := Nat.mul_le_mul_left (1000000*(a+m+1)) one
    rw [Nat.mul_one] at e
    omega
  have main := eliminate ga ak hn sq
  have jQ : Q=80*j := by unfold Q j; grind only
  have bound : Q*(1+2*a+2*m)*k*j ≤ 2*k^2 := by
    calc
      _ = 800000*(1+2*a+2*m)*m^2*k := by unfold Q j; grind only
      _ ≤ 2*(1000000*(a+m+1))*m^2*k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = 2*(1000000*(a+m+1)*m^2)*k := by ac_rfl
      _ ≤ 2*k*k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ large)
      _ = 2*k^2 := by rw [Nat.pow_two,Nat.mul_assoc]
  apply cancel jQ bound
  have b : Q*(2*B*k) ≤ 2*k*(k^2*(Q*m)+h*k+h*k) := by
    have gk : g ≤ k := by omega
    have hg := Nat.mul_le_mul_left h gk
    have qh := Nat.mul_le_mul_right (Q*m) hn
    rw [show Q*(2*B*k)=2*k*(Q*B) by ac_rfl]
    apply Nat.mul_le_mul_left
    change Q*B ≤ h*(Q*m+g+g) at cut
    rw [Nat.mul_add,Nat.mul_add] at cut
    omega
  calc
    _ ≤ Q*((1+2*a)*k*k^2 + 2*B*k) := Nat.mul_le_mul_left _ main
    _ ≤ Q*((1+2*a)*k*k^2)+2*k*(k^2*(Q*m)+h*k+h*k) := by
      rw [Nat.mul_add Q]; exact Nat.add_le_add_left b _
    _ = _ := by grind only

end E552.FastBlock
