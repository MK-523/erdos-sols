import Hold11
import Scale11

namespace E552.Reserve
open E552.Defect E552.Reg E552.Unrestricted E552.Network

variable {k c b t : Nat} {G H : Rows}

/-- A fixed-width interval for the whole distribution near zero,
including thresholds that grow as a positive multiple of √k. -/
def Window (k c b t : Nat) (H : Rows) : Prop :=
  ∀ x, x<k^2 →
    c-b ≤ ((fewWalks (k^2) 0 H x).filter fun y => decide (y≠x)).length ∧
    (fewWalks (k^2) t H x).length ≤ c+b+1

def Host (k c b t : Nat) : Prop :=
  ∃ H, Simple (k^2) H ∧ UniqueCommon (k^2) H ∧
    (∀ x, x<k^2 → (H x).length=k-c) ∧ Window k c b t H

theorem tight (sg : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=k-b) (bc : b<c)
    (par : k^2*(k-c)%2=0) (big : (pace b * pace b)^2 ≤ k)
    (hc : (pace b*c)^2 ≤ k) (ht : (pace b*t)^2 ≤ k) :
    ∃ H, Simple (k^2) H ∧ UniqueCommon (k^2) H ∧ (∀ v, v<k^2 → H v ⊆ G v) ∧
      (∀ v, v<k^2 → (H v).length=k-c) ∧ Window k c b t H ∧
      ∀ x, x<k^2 → ((fewWalks (k^2) t H x).filter fun i =>
        decide (i ∉ Pres.Minus G H x)).length ≤ 2*b+1 := by
  obtain ⟨q,m,r,s,hq,even,kr,many,order,sz,width,kt⟩ :=
    parameters_growing b c t k big hc ht
  obtain ⟨F,sf,uf,sub,reg,held⟩ := preserve sg u deg bc par hq even kr many sz width kt
  have eq : k-b=k-c+(c-b) := by omega
  have cut (x) (hx : x<k^2) := few_walks_cap sg u deg hx order
  have len (x) (hx : x<k^2) : (Pres.Minus G F x).length=c-b := by
    have h := (Pres.minus sg sf sub).2 x hx
    rw [deg _ hx,reg _ hx] at h
    omega
  refine ⟨F,sf,uf,sub,reg,?_,?_⟩
  · intro x hx
    refine ⟨many_zero sg u deg sf sub reg eq hx,?_⟩
    have n : (fewWalks (k^2) t F x).Nodup := List.filter_sublist.nodup List.nodup_range
    have lim := n.length_le_of_subset (held x hx)
    rw [List.length_append,len _ hx] at lim
    have := cut x hx
    omega
  · intro x hx
    refine Nat.le_trans (List.Nodup.length_le_of_subset
      (List.filter_sublist.nodup (List.filter_sublist.nodup List.nodup_range)) ?_) (cut x hx)
    intro i hi
    obtain ⟨e,miss⟩ := List.mem_filter.mp hi
    exact (List.mem_append.mp (held x hx e)).resolve_left (of_decide_eq_true miss)

theorem bounded_iff_uniform :
    ¬UnboundedSaving ↔ ∃ b L : Nat, ∀ c t k : Nat, b<c → L≤k →
      (pace b*c)^2 ≤ k → (pace b*t)^2 ≤ k → k^2*(k-c)%2=0 → Host k c b t := by
  constructor
  · intro h
    obtain ⟨a,all⟩ := all_admissible.mp h
    obtain ⟨L,hs⟩ := all (2*a+1) (by omega)
    let b := 2*a+1
    refine ⟨b,L+(pace b * pace b)^2,?_⟩
    intro c t k bc hi hc ht par
    obtain ⟨G,s,u,deg⟩ := hs k (by omega) (odd_loss_parity k a)
    obtain ⟨F,sf,uf,_,reg,w,_⟩ := tight (b:=b) s u deg bc par (by omega) hc ht
    exact ⟨F,sf,uf,reg,w⟩
  · rintro ⟨b,L,h⟩
    apply all_admissible.mpr
    refine ⟨b,fun c bc => ⟨L+(pace b*c)^2,?_⟩⟩
    intro k hk par
    obtain ⟨H,s,u,deg,_⟩ := h c 0 k bc (by omega) (by omega) (by simp) par
    exact ⟨H,s,u,deg⟩

#print axioms tight
#print axioms bounded_iff_uniform
end E552.Reserve
