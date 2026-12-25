import DenseConcreteBook
import BaseDenseScale
noncomputable section
namespace E1189.Dense.Concrete
open Finset SharpTail Joint Chain Construct.Data Construct.Data.WideBase
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {t x b : ℕ} {s : Scale t} {m : Partition s b x}
variable {E P₀ : Finset ℕ} {n : Row m → ℕ}
namespace Data
variable (a : Data m E P₀ n)

def serial (l : ℕ) : ℕ := Function.extend code (fun l : Label m n => l.1.2.val.2) (fun _ => 0) l

theorem serial_eq (l : Label m n) : serial (m:=m) (n:=n) (code l) = l.1.2.val.2 := code_inj.extend_apply _ _ _

def fibre (l : ℕ) := a.book.labels.filter fun t =>
  a.book.lg t = a.book.lg l ∧ a.book.medium t = a.book.medium l

theorem project {H K : Type} [DecidableEq K] {V : K → Type} (B : Book H V)
    (l : ℕ) : (B.medium l).image Sigma.fst = B.md l := by
  rw [Book.medium,image_image]
  exact image_id

theorem same {v w : Label m n} (e : code v ∈ a.fibre (code w)) :
    v.1.1 = w.1.1 ∧ v.1.2.val.1 = w.1.2.val.1 := by
  obtain ⟨_,p,q⟩ := mem_filter.mp e
  rw [a.lg,a.lg] at p
  have pr : v.1.1 = w.1.1 := Subtype.ext ((lift_image v.1.1.property).symm.trans
    ((congrArg (Finset.image (Concrete.p s b)) p).trans (lift_image w.1.1.property)))
  have proj (l : Label m n) :
      (a.book.medium (code l)).image (fun j => j.1.val) = l.1.2.val.1 := by
    change (a.book.medium (code l)).image (Subtype.val ∘ Sigma.fst) = _
    rw [←image_image,project,a.md]
    exact used_image (sub l.1.2)
  exact ⟨pr,by rw [←proj v,←proj w,q]⟩

theorem cell_same {v w : Cell m n} (h : v.1 = w.1) (g : v.2.val.1 = w.2.val.1)
    (e : v.2.val.2 = w.2.val.2) : v = w := by
  rcases v with ⟨P,t⟩
  rcases w with ⟨P',u⟩
  change P = P' at h
  subst P'
  exact congrArg (Sigma.mk P) (Subtype.ext (Sigma.ext g (heq_of_eq e)))

theorem serial_bound {A : ℕ} (w : Label m n) (layout : a.book.Layout s.D A (b^s.τ) x) :
    (a.fibre (code w)).card ≤ quota m n w.1.1.val w.1.2.val.1 := by
  apply le_trans _ (card_range _).le
  apply card_le_card_of_injOn (serial (m:=m) (n:=n))
  · intro l hl
    obtain ⟨v,rfl⟩ := a.labels.mp (mem_filter.mp hl).1
    obtain ⟨p,q⟩ := a.same hl
    rw [serial_eq,←q,←p]
    exact (mem_sigma.mp v.1.2.property).2
  intro l hl k hk e
  obtain ⟨v,rfl⟩ := a.labels.mp (mem_filter.mp hl).1
  obtain ⟨u,rfl⟩ := a.labels.mp (mem_filter.mp hk).1
  obtain ⟨_,pp,pq⟩ := mem_filter.mp hl
  obtain ⟨_,up,uq⟩ := mem_filter.mp hk
  refine layout.unique _ (a.named v) _ (a.named u) (pp.trans up.symm) ?_
    (a.book.unpack (pq.trans uq.symm))
  obtain ⟨vp,vq⟩ := a.same hl
  obtain ⟨tp,tq⟩ := a.same hk
  rw [serial_eq,serial_eq] at e
  have eq : v.1 = u.1 := cell_same (vp.trans tp.symm) (vq.trans tq.symm) e
  rw [a.pos,a.pos,eq]

#print axioms serial_bound
end Data
end E1189.Dense.Concrete
