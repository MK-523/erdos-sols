import Network

namespace E552.Network
open E552.Defect E552.PosSpec

variable {N g d p x z : Nat} {G H : Rows}

/-- Opposite arcs have the same middle vertex by uniqueness. Consequently
    the reciprocal relation consists exactly of non-returning two-step paths
    in the deleted subgraph. -/
theorem reciprocal_iff (u : UniqueCommon N G) (xb : x<N) (zb : z<N) :
    z ∈ L N G H x ∧ x ∈ L N G H z ↔
      x ≠ z ∧ ∃ i, i ∈ Pres.Minus G H x ∧ i ∈ Pres.Minus G H z := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨_,ne,i,ix,iz⟩ := mem_L.mp a
    obtain ⟨_,_,j,jz,jx⟩ := mem_L.mp b
    have e := u x xb z zb ne i (Pres.minus_mem.mp ix).1 iz j jx (Pres.minus_mem.mp jz).1
    exact ⟨ne,i,ix,e.symm ▸ jz⟩
  · rintro ⟨ne,i,ix,iz⟩
    exact ⟨mem_L.mpr ⟨zb,ne,i,ix,(Pres.minus_mem.mp iz).1⟩,
      mem_L.mpr ⟨xb,Ne.symm ne,i,iz,(Pres.minus_mem.mp ix).1⟩⟩

theorem reciprocal_degree (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (sh : Simple N H)
    (sub : ∀ x, x<N → H x ⊆ G x) (reg : ∀ x, x<N → (H x).length=d)
    (loss : g=d+p) (xb : x<N) :
    ((L N G H x).filter fun z => decide (x ∈ L N G H z)).length = p*(p-1) := by
  let P := Pres.Minus G H
  let E : Rows := fun _ => []
  have se : Simple N E := by constructor <;> simp [E]
  obtain ⟨sp,lp⟩ := Pres.minus s sh sub
  have dp (y) (yb : y<N) : (P y).length = p := by
    have eq := lp y yb
    rw [deg y yb,reg y yb] at eq
    unfold P
    omega
  have up : UniqueCommon N P := fun y yb z zb ne i iy iz j jy jz =>
    u y yb z zb ne i (Pres.minus_mem.mp iy).1 (Pres.minus_mem.mp iz).1
      j (Pres.minus_mem.mp jy).1 (Pres.minus_mem.mp jz).1
  have perm : ((L N G H x).filter fun z => decide (x ∈ L N G H z)).Perm
      (L N P E x) := by
    apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup (nodup_L N G H x))
      (nodup_L N P E x)).mpr
    intro z
    rw [List.mem_filter,decide_eq_true_eq]
    by_cases zb : z<N
    · rw [reciprocal_iff u xb zb,mem_L]
      simp [zb,Pres.minus_mem,E,P]
    · exact iff_of_false (fun e => zb (mem_L.mp e.1).1) (fun e => zb (mem_L.mp e).1)
  rw [perm.length_eq]
  exact outdegree sp up dp se (fun _ _ => List.nil_subset _)
    (d:=0) (fun _ _ => rfl) (Nat.zero_add p).symm xb

theorem outgoing_only (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (sh : Simple N H)
    (sub : ∀ x, x<N → H x ⊆ G x) (reg : ∀ x, x<N → (H x).length=d)
    (loss : g=d+p) (xb : x<N) :
    ((L N G H x).filter fun z => decide (x ∉ L N G H z)).length = p*d := by
  let A := L N G H x
  have eq : S A (fun z => if decide (x ∉ L N G H z) then 1 else 0) +
      S A (fun z => if decide (x ∈ L N G H z) then 1 else 0) = A.length := by
    rw [← S_add]
    conv => rhs; rw [← Nat.mul_one A.length,← S_const]
    exact S_eq fun z _ => by by_cases h : x ∈ L N G H z <;> simp [h]
  unfold A at eq
  rw [← S_filter,← S_filter,S_const,S_const,Nat.mul_one,Nat.mul_one,
    reciprocal_degree s u deg sh sub reg loss xb,outdegree s u deg sh sub reg loss xb] at eq
  by_cases h : p=0
  · rw [h,Nat.zero_mul,Nat.zero_mul] at eq
    rw [h,Nat.zero_mul]
    omega
  · rw [show g-1=d+(p-1) by omega,Nat.mul_add] at eq
    omega

#print axioms reciprocal_iff
#print axioms reciprocal_degree
#print axioms outgoing_only
end E552.Network
