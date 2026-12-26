import Net11Puncture

namespace E552.Frame
open E552.Defect E552.Reg E552.Unrestricted

/-- A partial resolution in the defect graph. Each of r classes contains d
lines of at least d+1 vertices. Lines of one class are disjoint. Distinct
lines of different classes have at most one common vertex. -/
def Classes (N d r : Nat) (H : Rows) : Prop :=
  ∃ (C : List Nat) (F W : Rows), C.Nodup ∧ C.length=r ∧
    (C.flatMap F).Nodup ∧ (∀ a ∈ C, (F a).length=d) ∧
    (∀ i ∈ C.flatMap F, (W i).Nodup ∧ Valid N (W i) ∧ d+1≤(W i).length ∧
      ∀ x ∈ W i, ∀ y ∈ W i, x≠y → Gap H x y) ∧
    (∀ a ∈ C, ∀ i ∈ F a, ∀ j ∈ F a, i≠j → ∀ x ∈ W i, x ∉ W j) ∧
    (∀ i ∈ C.flatMap F, ∀ j ∈ C.flatMap F, i≠j →
      ∀ x ∈ W i, x ∈ W j → ∀ y ∈ W i, y ∈ W j → x=y)

def Host (k c r : Nat) :=
  ∃ H : Rows, Simple (k^2) H ∧ UniqueCommon (k^2) H ∧
    (∀ x, x<k^2 → (H x).length=k-c) ∧ Classes (k^2) (k-c) r H

variable {k g d c b j N r e M : Nat} {G : Rows}

theorem forget (h : Host k c r) : RegularHost (k^2) (k-c) := by
  obtain ⟨H,s,u,eq,_⟩ := h
  exact ⟨H,s,u,eq⟩

/-- Delete 1 extra partial class and r full ones, then take a regular factor.
The transverse line families persist when more edges are deleted. -/
theorem transfer (s : Simple N G) (u : UniqueCommon N G)
    (deg : ∀ x, x<N → (G x).length=g) (nz : 0<N)
    (dk : d=k-c) (room : d+r+3≤g) (ed : e≤d)
    (size : k^2+(r+2+e+r*d)=N)
    (hi : g≤d+M) (hm : 0<M) (km : k≤d+M) (large : strong_threshold M<k)
    (par : k^2*d%2=0) : Host k c r := by
  obtain ⟨C,Z,K,F,nc,lc,nf,fl,cz,zk,nk,bk,sz,fk,out⟩ :=
    puncture s u deg nz (r:=r) (by omega) (d:=d) (by omega) ed
  obtain ⟨f,W,loc,rows,adj,uw,sh,uh⟩ :=
    project_rows s u deg nk bk (n:=k^2) (by omega)
  have row (i) (ib : i<N) (iz : i ∉ Z) : d+1 ≤ (W i).length := by
    have q := (rows i ib).2.2.2
    have h := out i ib iz
    omega
  have lo (x) (xb : x<k^2) : d+1 ≤ (W (f x)).length :=
    row _ (loc x xb).1 (fun h => (loc x xb).2 (zk h))
  have top (x) (xb : x<k^2) : (W (f x)).length ≤ d+M :=
    Nat.le_trans (rows _ (loc x xb).1).2.2.1 hi
  obtain ⟨H,⟨t,sub,_⟩,reg⟩ := regularize sh uh lo top par hm km large
  have uu : UniqueCommon (k^2) H := by
    intro x xb y yb ne a ax ay v vx vy
    exact uh x xb y yb ne a (sub x xb ax) (sub y yb ay) v (sub x xb vx) (sub y yb vy)
  unfold Host
  rw [← dk]
  refine ⟨H,t,uu,reg,C,F,W,nc,lc,nf,fun a ha => (fl a ha).1,?_,?_,?_⟩
  · intro i fi
    obtain ⟨ik,iz⟩ := fk i fi
    have ib := bk i ik
    have wi := rows i ib
    refine ⟨wi.1,wi.2.1,row i ib iz,?_⟩
    intro x xi y yi ne
    have xb := wi.2.1 x xi
    have yb := wi.2.1 y yi
    refine ⟨ne,?_⟩
    rintro ⟨z,zx,zy⟩
    have zb := t.bound x xb z zx
    have fz := loc z zb
    have e := uw i ib (f z) fz.1 (fun eq => fz.2 (eq ▸ ik))
      x xi (sub z zb (t.symm x xb z zx)) y yi (sub z zb (t.symm y yb z zy))
    exact ne e
  · intro a ha i ia v va ne x xi xv
    have ak := zk (cz ha)
    have ab := bk _ ak
    have ib := s.bound a ab i ((fl a ha).2 ia)
    have vb := s.bound a ab v ((fl a ha).2 va)
    have xb := (rows i ib).2.1 x xi
    have eq := u i ib v vb ne a (s.symm a ab i ((fl a ha).2 ia))
      (s.symm a ab v ((fl a ha).2 va)) (f x) (adj i ib x xi) (adj v vb x xv)
    exact (loc x xb).2 (eq ▸ ak)
  · intro i fi v fv ne
    exact uw i (bk i (fk i fi).1) v (bk v (fk v fv).1) ne

private theorem thresholds (jc : j≤c) (cp : 0<c) (big : 418*c^2≤k) :
    c<k ∧ j^2+(2*j+1)*c≤k ∧ strong_threshold (j+c)<k := by
  have sq := Nat.mul_le_mul_left c (show 1≤c by omega)
  rw [Nat.mul_one] at sq
  have js := Nat.mul_le_mul jc jc
  have lim := Nat.mul_le_mul_right c (show 2*j+1≤3*c by omega)
  rw [Nat.mul_assoc 3 c c] at lim
  have res := Nat.mul_le_mul (show 8*(j+c)+1≤17*c by omega) (show 10*(j+c)+1≤21*c by omega)
  rw [Nat.mul_mul_mul_comm 17 c 21 c] at res
  rw [Nat.pow_two] at big
  rw [Nat.pow_two]
  unfold strong_threshold
  omega

/-- Taking a larger square as input buys 2j classes for a cost of j+3
in the degree loss, with all constants explicit. -/
theorem project (jp : 1≤j) (low : j+b+3≤c)
    (big : 418*c^2≤k) (par : k^2*(k-c)%2=0)
    (h : RegularHost ((k+j)^2) (k+j-b)) : Host k c (2*j) := by
  obtain ⟨G,s,u,deg⟩ := h
  let e := j^2+2*j*c-2*j-2
  obtain ⟨ck,lim,lt⟩ := thresholds (j:=j) (by omega) (by omega) big
  have e₁ := Nat.mul_le_mul_left (2*j) (show 2≤c by omega)
  have pos := Nat.pow_pos (by omega : 0<k+j) (n:=2)
  refine transfer s u deg pos (M:=j+c) (d:=k-c) rfl (by omega) (e:=e)
    (by unfold e; rw [Nat.add_mul,Nat.one_mul] at lim; omega) ?_
    (by omega) (by omega) (by omega) lt par
  have eq : 2*j*(k-c)+2*j*c=2*j*k := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  have sum : (k+j)^2 = k^2 + 2*j*k + j^2 := by
    rw [Nat.pow_two (k+j),Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm k j,
      Nat.pow_two k,Nat.pow_two j,Nat.mul_assoc 2 j k]
    omega
  unfold e
  omega

#print axioms transfer
#print axioms project
end E552.Frame
