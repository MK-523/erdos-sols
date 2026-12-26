import FastAssemble
import FastPartial

namespace E552.FastBlock

/-- Every row receives m distinct eligible choices. Their symmetric union
uses at most m+1 entries of each row of the original graph. -/
theorem one_block {k g a m : Nat} {G R : Rows}
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=g) (ga : g=k-a) (mp : 0<m)
    (large : 1000000*(a+m+1)*m^2 ≤ k)
    (sub : ∀ x, x<k^2 → R x ⊆ G x) (nd : ∀ x, x<k^2 → (R x).Nodup)
    (lo : ∀ x, x<k^2 → 8*(1000*m)*g ≤ 8*(1000*m)*(R x).length + g) :
    ∃ F P : Rows, (∀ x, x<k^2 → F x ⊆ R x) ∧
      (∀ x, x<k^2 → (F x).Nodup) ∧ (∀ x, x<k^2 → (F x).length=m) ∧
      Simple (k^2) P ∧ (∀ x, x<k^2 → F x ⊆ P x) ∧ (∀ x, x<k^2 → P x ⊆ G x) ∧
      (∀ x, x<k^2 → (P x).length ≤ m+1) := by
  obtain ⟨M,sm,inside,mu,small⟩ := partial_factor s u deg ga mp large sub nd lo
  exact complete_partial s u deg ga mp large sub nd lo sm inside mu small

end E552.FastBlock
