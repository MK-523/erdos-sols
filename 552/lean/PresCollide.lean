import PresEdit
namespace E552.Pres
open E552.Defect E552.Reg
variable {G R : Rows} {x v n : Nat} {f : Nat → Nat}


theorem swapTwo (t : Two f R x v) : Two f R v x :=
  ⟨t.2.1,t.1,fun h => h.symm ▸ t.2.2 h.symm⟩

/-- Two exchanges on each side create adjacent vertices above their targets.
The alternating trail may repeat vertices. -/
theorem collide {a b c y g h i z : Nat}
    (s : Simple n G) (r : Stable n G R f 5) (hx : x<n) (hv : v<n) (t : Two f R x v)
    (ea : a ∈ R x) (ab : Free G R a b) (ec : c ∈ R b) (cy : Free G R c y)
    (eg : g ∈ R v) (gh : Free G R g h) (ei : i ∈ R h) (iz : Free G R i z)
    (yz : z ∈ R y)
    (dag : a ≠ g) (ax : a ≠ v) (bg : b ≠ g) (bh : b ≠ h)
    (bx : b ≠ x) (bv : b ≠ v) (hx' : h ≠ x) (hv' : h ≠ v)
    (cx : c ≠ x) (cb : c ≠ b) (ch : c ≠ h)
    (yx : y ≠ x) (yv : y ≠ v) (yb : y ≠ b) (yh : y ≠ h)
    (ix : i ≠ x) (iv : i ≠ v) (ib : i ≠ b) (ih : i ≠ h)
    (zx : z ≠ x) (zv : z ≠ v) (zb : z ≠ b) (zh : z ≠ h) : False := by
  have hb := s.bound _ (r.1.1.bound x hx a ea) b ab.1
  have hh := s.bound _ (r.1.1.bound v hv g eg) h gh.1
  have hy := s.bound _ (r.1.1.bound b hb c ec) y cy.1
  have nyz : y ≠ z := by rintro rfl; exact r.1.1.loopless y hy yz
  have dlast : Dist i z c y := by
    refine ⟨Or.inr nyz.symm,Or.inr ?_⟩
    intro e
    exact cy.2 (e ▸ r.1.1.symm y hy z yz)
  obtain ⟨R₁,r₁,t₁,e₁,f₁⟩ := shift s r hx hv t ea ab
  obtain ⟨R₂,r₂,t₂,e₂,f₂⟩ := shift s r₁ hb hv t₁
    (e₁ b c ec ⟨Or.inl bx,Or.inr cx⟩) (f₁ c y cy ⟨Or.inr yb,Or.inl cb⟩)
  obtain ⟨R₃,r₃,t₃,e₃,f₃⟩ := shift s r₂ hv hy (swapTwo t₂)
    (e₂ v g (e₁ v g eg ⟨Or.inr dag.symm,Or.inl ax.symm⟩) ⟨Or.inl bv.symm,Or.inr bg.symm⟩)
    (f₂ g h (f₁ g h gh ⟨Or.inr bh.symm,Or.inl bg.symm⟩) ⟨Or.inr yh.symm,Or.inr ch.symm⟩)
  obtain ⟨R₄,r₄,t₄,e₄,_⟩ := shift s r₃ hh hy t₃
    (e₃ h i (e₂ h i (e₁ h i ei ⟨Or.inl hx',Or.inr ix⟩)
      ⟨Or.inl bh.symm,Or.inr ib⟩) ⟨Or.inl hv',Or.inr iv⟩)
    (f₃ i z (f₂ i z (f₁ i z iz ⟨Or.inr zb,Or.inl ib⟩) dlast) ⟨Or.inr zh,Or.inl ih⟩)
  have eyz := e₄ y z (e₃ y z (e₂ y z (e₁ y z yz ⟨Or.inl yx,Or.inr zx⟩)
    ⟨Or.inl yb,Or.inr zb⟩) ⟨Or.inl yv,Or.inr zv⟩) ⟨Or.inl yh,Or.inr zh⟩
  have e := tight r₄ hy t₄.2.1 eyz
  exact (Nat.ne_of_gt t₄.1) e

#print axioms E552.Pres.collide
end E552.Pres
