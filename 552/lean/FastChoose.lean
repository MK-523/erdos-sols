import FastChoice
import BlockExtend

namespace E552.FastBlock
open E552.Block E552.Defect E552.Diam E552.Balanced

variable {N a c k m l g : Nat} {G P Q : Rows}

/-- Union of the current forbidden edges and a new block. -/
theorem merge (s : Simple N P) (t : Simple N Q) :
    ∃ R, Simple N R ∧ (∀ x y, y ∈ R x ↔ y ∈ P x ∨ y ∈ Q x) ∧
      ∀ x, (R x).length ≤ (P x).length+(Q x).length := by
  let M := Pres.Minus Q P
  have h : Simple N M := by
    constructor
    · intro x hx; exact List.filter_sublist.nodup (t.nodup x hx)
    · exact fun x hx y h => t.bound x hx y (Pres.minus_mem.mp h).1
    · exact fun x hx h => t.loopless x hx (Pres.minus_mem.mp h).1
    · intro x hx y h
      obtain ⟨eq,ne⟩ := Pres.minus_mem.mp h
      exact Pres.minus_mem.mpr ⟨t.symm x hx y eq,
        fun e => ne (s.symm y (t.bound x hx y eq) x e)⟩
  have r := Pres.plus h s (fun x _ y hv => (Pres.minus_mem.mp hv).2)
  refine ⟨fun x => M x ++ P x,r,?_,?_⟩
  · intro x y
    rw [List.mem_append,Pres.minus_mem]
    by_cases e : y ∈ P x <;> simp [e]
  · intro x
    rw [List.length_append,Nat.add_comm]
    exact Nat.add_le_add_left (show (M x).length ≤ (Q x).length from
      List.filter_sublist.length_le) _


private theorem iterate {q : Nat}
    (rule : ∀ {R : Rows}, (∀ x, x<k^2 → R x ⊆ G x) →
      (∀ x, x<k^2 → (R x).Nodup) →
      (∀ x, x<k^2 → 8*q*g ≤ 8*q*(R x).length+g) →
      ∃ F P : Rows, (∀ x, x<k^2 → F x ⊆ R x) ∧
        (∀ x, x<k^2 → (F x).Nodup) ∧ (∀ x, x<k^2 → (F x).length=m) ∧
        Simple (k^2) P ∧ (∀ x, x<k^2 → F x ⊆ P x) ∧ (∀ x, x<k^2 → P x ⊆ G x) ∧
        (∀ x, x<k^2 → (P x).length ≤ m+1))
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=g) (ga : g=k-a)
    (qp : 0<q) (large : 1000*(a+1) ≤ k) (room : 100*q*(m*l) ≤ g) (c : Nat) :
    ∃ F P : Rows, (∀ x, x<k^2 → F x ⊆ G x) ∧
      (∀ x, x<k^2 → (F x).Nodup) ∧ (∀ x, x<k^2 → (F x).length=m*l) ∧
      Simple (k^2) P ∧ (∀ x, x<k^2 → F x ⊆ P x) ∧ (∀ x, x<k^2 → P x ⊆ G x) ∧
      (∀ x, x<k^2 → (P x).length ≤ (m+1)*l) ∧
      (∀ x, x<k^2 → cost (k^2) G c (F x) ≤
        65536*q*q*(a+1)^2*(m*l*(m*l))+m*c*(m*l)) ∧
      (∀ x, x<k^2 → ∀ i ∈ F x, light (k^2) G q a x i) := by
  induction l with
  | zero =>
    have sd : Simple (k^2) (fun _ => []) := by constructor <;> simp
    refine ⟨fun _ => [],fun _ => [],?_⟩
    simp [cost,S,sd]
  | succ l ih =>
    have prev := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left m (Nat.le_succ l))) room
    obtain ⟨F,P,sub,nd,len,sp,fp,pg,cap,old,lit⟩ := ih prev
    let R := fun x => permits (k^2) G q a x (F x)
    have rs (x) (_ : x<k^2) : R x ⊆ G x := List.filter_sublist.subset
    have rn (x) (hx : x<k^2) : (R x).Nodup := List.filter_sublist.nodup (s.nodup x hx)
    have rl (x) (hx : x<k^2) : 8*q*g ≤ 8*q*(R x).length+g := by
      have e := many_eligible s u deg ga qp large hx (by rw [len x hx]; exact prev) (lit x hx)
      rw [deg x hx] at e
      exact e
    obtain ⟨E,Q,er,ne,el,sq,eq,qg,cap'⟩ := rule rs rn rl
    obtain ⟨J,sj,mem,vol⟩ := merge sp sq
    refine ⟨fun x => F x ++ E x,J,?_,?_,?_,sj,?_,?_,?_,?_,?_⟩
    · intro x hx v hv
      exact (List.mem_append.mp hv).elim (fun h => sub x hx h) (fun h => rs x hx (er x hx h))
    · intro x hx
      refine List.nodup_append.mpr ⟨nd x hx,ne x hx,?_⟩
      intro v hv w hw e
      exact (permits_iff.mp (er x hx hw)).2.1 (e ▸ hv)
    · intro x hx
      rw [List.length_append,len x hx,el x hx,Nat.mul_succ]
    · intro x hx v hv
      exact (mem x v).mpr (Or.imp (fun h => fp x hx h) (fun h => eq x hx h)
        (List.mem_append.mp hv))
    · intro x hx v hv
      exact ((mem x v).mp hv).elim (fun h => pg x hx h) (fun h => qg x hx h)
    · intro x hx
      rw [Nat.mul_succ]
      exact Nat.le_trans (vol x) (Nat.add_le_add (cap x hx) (cap' x hx))
    · intro x hx
      have e := extend s hx (sub x hx) (er x hx) (c:=c)
        (by rw [len x hx]; exact old x hx) (el x hx)
      rw [List.length_append,len x hx,el x hx,← Nat.mul_succ] at e
      exact e
    · intro x hx v hv
      exact (List.mem_append.mp hv).elim (lit x hx v)
        (fun h => (permits_iff.mp (er x hx h)).2.2.1)


private theorem combine {z c m n t : Nat} (cc : c ≤ 3*n)
    (h : t ≤ z*(n*n)+m*c*n) : t ≤ (z+3*m)*(n*n) := by
  have e := Nat.mul_le_mul_right n (Nat.mul_le_mul_left m cc)
  rw [show m*(3*n)*n = 3*m*(n*n) by ac_rfl] at e
  rw [Nat.add_mul]
  exact Nat.le_trans h (Nat.add_le_add_left e _)

private theorem enough (mp : 0<m) (large : 1000000*(a+m+1)*m^2 ≤ k) :
    1000*(a+1) ≤ k := by
  have p : 1 ≤ m^2 := Nat.pow_pos mp
  have e := Nat.mul_le_mul_left (1000000*(a+m+1)) p
  rw [Nat.mul_one] at e
  omega


/-- Select m·l entries per row, all covered by one undirected subgraph
of maximum degree (m+1)·l. Each block evaluates new overlaps against
all previous blocks, and charges at most c for each internal pair. -/
theorem select_many
    (s : Simple (k^2) G) (u : UniqueCommon (k^2) G)
    (deg : ∀ x, x<k^2 → (G x).length=g) (ga : g=k-a)
    (mp : 0<m) (large : 1000000*(a+m+1)*m^2 ≤ k)
    (room : 100*(1000*m)*(m*l) ≤ g) (cc : c ≤ 3*(m*l)) :
    ∃ F P : Rows, (∀ x, x<k^2 → F x ⊆ G x) ∧
      (∀ x, x<k^2 → (F x).Nodup) ∧ (∀ x, x<k^2 → (F x).length=m*l) ∧
      Simple (k^2) P ∧ (∀ x, x<k^2 → F x ⊆ P x) ∧ (∀ x, x<k^2 → P x ⊆ G x) ∧
      (∀ x, x<k^2 → (P x).length ≤ (m+1)*l) ∧
      (∀ x, x<k^2 → cost (k^2) G c (F x) ≤
        (65536*(1000*m)*(1000*m)*(a+1)^2+3*m)*(m*l*(m*l))) := by
  have pos : 0 < 1000*m := by omega
  obtain ⟨F,P,sg,nd,len,sp,fp,pg,cap,bd,_⟩ := iterate
    (fun sub nd lo => one_block s u deg ga mp large sub nd lo)
    s u deg ga pos (enough mp large) room c
  exact ⟨F,P,sg,nd,len,sp,fp,pg,cap,fun x hx => combine cc (bd x hx)⟩

end E552.FastBlock
