import BalancedHall
import BalancedExtend

namespace E552.Balanced
open E552.Batch
open E552.Defect E552.Diam

variable {k a m l t g : Nat} {G : Rows}

private theorem samples
    (rule : ∀ {j : Nat} {R F : Rows}, (∀ x, x<k^2 → R x ⊆ G x) → (∀ x, x<k^2 → (R x).Nodup) →
      (∀ x, x<k^2 → 8*m*g ≤ 8*m*(R x).length+g) →
      (∀ x, x<k^2 → (F x).length=j) →
      (∀ v, ((List.range (k^2)).filter (fun x => decide (v ∈ F x))).length ≤ j+(j+m-1)/m) →
      ∃ f : Nat → Nat, (∀ x, x<k^2 → f x ∈ R x) ∧
        ∀ v, ((List.range (k^2)).filter (fun x => decide (v ∈ f x::F x))).length ≤ j+1+(j+m)/m)
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ v,v<k^2 → (G v).length=g) (ga : g=k-a)
    (mp : 0<m) (large : 1000*m*(a+1) ≤ k) (room : 100*m*t ≤ g) :
    ∃ F : Rows, (∀ x, x<k^2 → F x ⊆ G x) ∧ (∀ x, x<k^2 → (F x).Nodup) ∧
      (∀ x, x<k^2 → (F x).length = t) ∧
      (∀ v, ((List.range (k^2)).filter (fun x => decide (v ∈ F x))).length ≤ t+(t+m-1)/m) ∧
      (∀ x, x<k^2 → cost (k^2) G (F x) ≤ 65536*m*m*(a+1)^2*(t*t)) ∧
      (∀ x, x<k^2 → ∀ i ∈ F x, light (k^2) G m a x i) := by
  induction t with
  | zero =>
    refine ⟨fun _ => [],?_⟩
    have empty : ((List.range (k^2)).filter (fun _ => false)) = [] :=
      List.filter_eq_nil_iff.mpr (by simp)
    simp [cost,S,empty]
  | succ t ih =>
    obtain ⟨F,sub,nd,len,cap,prev,lit⟩ := ih
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ t)) room)
    let R := fun x => permits (k^2) G m a x (F x)
    have rs (x) (_ : x<k^2) : R x ⊆ G x := List.filter_sublist.subset
    have rn (x) (hx : x<k^2) : (R x).Nodup := List.filter_sublist.nodup (s.nodup x hx)
    have rl (x) (hx : x<k^2) : 8*m*g ≤ 8*m*(R x).length+g :=
      by
        have threshold : 1000*(a+1) ≤ k := Nat.le_trans
          (Nat.mul_le_mul_right _ (show 1000 ≤ 1000*m by omega)) large
        have lt : 100*m*t ≤ g := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ t)) room
        have h := many_eligible s u deg ga mp threshold hx (by rw [len x hx]; exact lt) (lit x hx)
        rw [deg x hx] at h
        exact h
    obtain ⟨f,hit,load⟩ := rule rs rn rl len cap
    have eq : t.succ + m - 1 = t + m := by omega
    rw [eq]
    refine ⟨fun x => f x::F x,?_,?_,?_,load,?_,?_⟩
    · intro x hx i hi
      rcases List.mem_cons.mp hi with eq|mem
      · exact eq.symm ▸ rs x hx (hit x hx)
      · exact sub x hx mem
    · intro x hx
      exact List.nodup_cons.mpr ⟨(permits_iff.mp (hit x hx)).2.1,nd x hx⟩
    · intro x hx
      rw [List.length_cons,len x hx]
    · intro x hx
      have e := add_permitted s hx (sub x hx) (a:=a)
        (by rw [len x hx]; exact prev x hx) (hit x hx)
      rw [List.length_cons,len x hx] at e
      exact e
    · intro x hx i hi
      rcases List.mem_cons.mp hi with eq|mem
      · exact eq.symm ▸ (permits_iff.mp (hit x hx)).2.2.1
      · exact lit x hx i mem

/-- Directed selections of exactly m·l entries in each original row, with
load at most (m+1)·l per received vertex and uniformly bounded mean
off-diagonal defect overlap. -/
theorem select_many
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ v,v<k^2 → (G v).length=g) (ga : g=k-a)
    (mp : 0<m) (large : 1000*m*(a+1) ≤ k) (room : 100*m*(m*l) ≤ g) :
    ∃ F : Rows, (∀ x, x<k^2 → F x ⊆ G x) ∧ (∀ x, x<k^2 → (F x).Nodup) ∧
      (∀ x, x<k^2 → (F x).length = m*l) ∧
      (∀ v, ((List.range (k^2)).filter (fun x => decide (v ∈ F x))).length ≤ (m+1)*l) ∧
      ∀ x, x<k^2 → cost (k^2) G (F x) ≤ 65536*m*m*(a+1)^2*(m*l*(m*l)) := by
  obtain ⟨F,sub,nd,len,cap,e,_⟩ := samples
    (fun h n r f w => assign s u deg ga mp large h n r f w) s u deg ga mp large room
  refine ⟨F,sub,nd,len,?_,e⟩
  intro v
  rw [Nat.add_mul,Nat.one_mul,← load_exact m l mp]
  exact cap v

end E552.Balanced
