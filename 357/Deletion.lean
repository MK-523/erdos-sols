import Schedule
import Bridge
noncomputable section
namespace Echo357
open Finset
set_option maxHeartbeats 4600000
abbrev Edges := Finset (ℕ × ℕ)
def Matching (P : Edges) := Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) ∧
    Set.InjOn Prod.snd (P : Set (ℕ × ℕ))
variable {N m L D : ℕ} {S : ℕ → ℕ}

theorem matched_hit [NeZero N] (g : GoodMarks S m L) (large : 4*L < N)
    (C : Finset ℕ) (last : ∀ i ∈ C, i ≤ m)
    (cp : 0 < C.card) (lower : C.card^2 ≤ N) (upper : N ≤ D*C.card^2)
    (big : limitSize D ≤ C.card)
    (P : Edges) (pm : Matching P)
    (order : ∀ p ∈ P, p.1 < p.2 ∧ p.2 ≤ m)
    (sep : ∀ p ∈ P, ∀ j ∈ C, p.2 < j)
    (sz : C.card ≤ P.card) :
    ∃ p ∈ P, C.card^4 < 8*N*(limitSize D)^2*(witnesses S m p.1 p.2).card := by
  have cc := marks_card g large last
  obtain ⟨A,B,T,x,y,ap,bp,tp,ca,cb,tpos,tc,ct,ord,hx,hy,yp,gap,small,pa,pb⟩ :=
    prepare (D:=D) (marks_thin g large last) (by rwa [cc]) (by rwa [cc]) (by rwa [cc])
      (by rwa [cc]) P (mark N S) pm.1 pm.2 (by rwa [cc])
  rw [cc] at tc ct hx gap small
  let I := A.image Prod.fst
  let K := B.image Prod.snd
  have ia : I.card = T.card :=
    (card_image_iff.mpr (fun _ u _ v e => pm.1 (ap u) (ap v) e)).trans ca
  have kb : K.card = T.card :=
    (card_image_iff.mpr (fun _ u _ v e => pm.2 (bp u) (bp v) e)).trans cb
  have left (p) (hp : p ∈ T) (i) (hi : i ∈ I) : i < p.1 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb⟩ := card_pos.mp (cb.symm ▸ tpos : 0 < B.card)
    have := (ord a ha b hb p hp).1
    omega
  have right (p) (hp : p ∈ T) (i) (hi : i ∈ K) : p.2 < i := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    obtain ⟨a,ha⟩ := card_pos.mp (ca.symm ▸ tpos : 0 < A.card)
    have := (ord a ha b hb p hp).2
    omega
  have sep' (i) (hi : i ∈ K) (j) (hj : j ∈ C) : i < j := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    exact sep b (bp hb) j hj
  obtain ⟨p,hp,hit⟩ := force_witnesses g large (A:=I) (B:=K) (C:=C) (P:=T)
    (fun p h => order p (tp h)) left right sep' last ia kb tpos tc hx hy yp gap small (by
      intro p hp
      constructor
      · intro i hi
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
        exact pa a ha p hp
      · intro i hi
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
        exact pb b hb p hp)
  refine ⟨p,tp hp,?_⟩
  have lp : 0 < limitSize D := div_pos _ _
  calc
    C.card^4 = C.card^2*C.card^2 := by ring
    _ ≤ C.card^2*(limitSize D*T.card)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ct _)
    _ = (limitSize D)^2*(C.card^2*T.card^2) := by ring
    _ < _ := by
      convert Nat.mul_lt_mul_of_pos_left hit (pow_pos lp 2) using 1
      ring

lemma grow {P : Edges} {p : ℕ × ℕ} {f : ℕ × ℕ → ℕ}
    (h : Set.InjOn f (↑P : Set (ℕ × ℕ))) (fresh : f p ∉ P.image f) :
    Set.InjOn f (↑(insert p P) : Set (ℕ × ℕ)) := by
  intro a ha b hb e
  change a ∈ insert p P at ha
  change b ∈ insert p P at hb
  rcases mem_insert.mp ha with h1|ha' <;> rcases mem_insert.mp hb with h2|hb'
  · exact h1.trans h2.symm
  · subst a; exact False.elim (fresh (mem_image.mpr ⟨_,hb',e.symm⟩))
  · subst b; exact False.elim (fresh (mem_image.mpr ⟨_,ha',e⟩))
  · exact h ha' hb' e

lemma cover {E : Edges} {k : ℕ}
    (bad : ∀ P : Edges, P ⊆ E → Matching P → P.card < k) :
    ∃ R : Finset ℕ, R.card < 2*k ∧ ∀ p ∈ E, p.1 ∈ R ∨ p.2 ∈ R := by
  classical
  let F := E.powerset.filter Matching
  have emp : (∅ : Edges) ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Matching]⟩
  obtain ⟨P,hp,maxp⟩ := exists_max_image F Finset.card ⟨_,emp⟩
  obtain ⟨hs,hm⟩ := mem_filter.mp hp
  have sub := mem_powerset.mp hs
  refine ⟨P.image Prod.fst ∪ P.image Prod.snd,?_,?_⟩
  · exact lt_of_le_of_lt (card_union_le _ _)
      (lt_of_le_of_lt (Nat.add_le_add card_image_le card_image_le)
        (by have := bad P sub hm; omega))
  intro p hpe
  by_contra! none
  have f : p.1 ∉ P.image Prod.fst := fun h => none.1 (mem_union_left _ h)
  have s : p.2 ∉ P.image Prod.snd := fun h => none.2 (mem_union_right _ h)
  have np : p ∉ P := fun h => f (mem_image_of_mem _ h)
  have inc : Matching (insert p P) := ⟨grow hm.1 f,grow hm.2 s⟩
  have better := maxp (insert p P)
    (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hpe sub),inc⟩)
  rw [card_insert_of_notMem np] at better
  omega

theorem finite_delete [NeZero N] (g : GoodMarks S m L) (large : 4*L < N)
    {k : ℕ} (cp : 0 < k) (lower : k^2 ≤ N) (upper : N ≤ D*k^2)
    (big : limitSize D ≤ k) :
    ∃ R : Finset ℕ, R.card ≤ 3*k ∧
      ∀ s t, s < t → t ≤ m → s ∉ R → t ∉ R →
        k^4 < 8*N*(limitSize D)^2*(witnesses S m s t).card := by
  by_cases c : m+1 < k
  · refine ⟨range (m+1),by rw [card_range]; omega,?_⟩
    intro s t _ tm _ nt
    exact False.elim (nt (mem_range.mpr (by omega)))
  let C := Ico (m+1-k) (m+1)
  have cc : C.card = k := by simp only [C,Nat.card_Ico]; omega
  let E : Edges := ((range (m+1)) ×ˢ (range (m+1))).filter fun p =>
    p.1 < p.2 ∧ p.2 < m+1-k ∧
      8*N*(limitSize D)^2*(witnesses S m p.1 p.2).card ≤ k^4
  have bad : ∀ P : Edges, P ⊆ E → Matching P → P.card < k := by
    intro P sub pm
    by_contra! sz
    obtain ⟨p,hp,hit⟩ := matched_hit g large C
      (fun i h => Nat.le_of_lt_succ (mem_Ico.mp h).2)
      (by rwa [cc]) (by rwa [cc]) (D:=D) (by rwa [cc]) (by rwa [cc]) P pm
      (fun p h => ⟨(mem_filter.mp (sub h)).2.1, Nat.le_of_lt_succ
        (mem_range.mp (mem_product.mp (mem_filter.mp (sub h)).1).2)⟩)
      (fun p h j hj => lt_of_lt_of_le (mem_filter.mp (sub h)).2.2.1 (mem_Ico.mp hj).1)
      (by rwa [cc])
    rw [cc] at hit
    exact (not_lt_of_ge (mem_filter.mp (sub hp)).2.2.2) hit
  obtain ⟨R,rk,key⟩ := cover bad
  refine ⟨R ∪ C,(card_union_le _ _).trans (by omega),?_⟩
  intro s t st tm ns nt
  by_contra! low
  have endpt : t < m+1-k := by
    by_contra! h
    exact nt (mem_union_right _ (mem_Ico.mpr ⟨h,by omega⟩))
  rcases key (s,t) (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr (by dsimp; omega)⟩,st,endpt,low⟩) with h|h
  · exact ns (mem_union_left _ h)
  · exact nt (mem_union_left _ h)

def factor (d : ℕ) := 40 * (6*d)^4 * (limitSize (5*(6*d)^2))^2
def threshold (d : ℕ) := (6*d)*(limitSize (5*(6*d)^2)+1)

/-- A single exceptional set for every nonempty deleted interval. -/
theorem simultaneous {d n : ℕ} (hd : 0 < d) (hn : threshold d ≤ n)
    (g : GoodMarks S m (n^2)) :
    ∃ R : Finset ℕ, d*R.card ≤ n ∧
      ∀ s t, s < t → t ≤ m → s ∉ R → t ∉ R →
        n^2 < factor d * (witnesses S m s t).card := by
  let a := 6*d
  let D := 5*a^2
  let k := n/a+1
  let N := 4*n^2+1
  have ap : 0 < a := by unfold a; omega
  change a*(limitSize D+1) ≤ n at hn
  have an : a ≤ n := (Nat.le_mul_of_pos_right _ (by omega : 0 < limitSize D + 1)).trans hn
  have np : 0 < n := ap.trans_le an
  have kp : 0 < k := Nat.succ_pos _
  have big : limitSize D ≤ k :=
    (Nat.le_succ _).trans ((Nat.le_div_iff_mul_le ap).mpr
      (by rw [Nat.mul_comm]; exact hn) |>.trans (Nat.le_succ _))
  have up : k ≤ 2*n := by have := Nat.div_le_self n a; unfold k; omega
  have low : n ≤ a*k := (Nat.lt_mul_div_succ n ap).le
  have lower : k^2 ≤ N := (Nat.pow_le_pow_left up 2).trans (by unfold N; nlinarith)
  have Nle : N ≤ 5*n^2 := by unfold N; nlinarith [pow_pos np 2]
  have upper : N ≤ D*k^2 := Nle.trans (by
    unfold D
    rw [Nat.mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 2))
  let _ : NeZero N := ⟨by unfold N; omega⟩
  obtain ⟨R,rk,key⟩ := finite_delete g (N:=N) (by unfold N; omega) kp lower upper big
  refine ⟨R,?_,?_⟩
  · have q : n/a*a ≤ n := Nat.div_mul_le_self _ _
    have l : a*k ≤ 2*n := by unfold k; rw [mul_add,mul_one,Nat.mul_comm a]; omega
    have := Nat.mul_le_mul_left d rk
    unfold a at l
    rw [← Nat.mul_assoc,Nat.mul_comm d 3,Nat.mul_assoc] at this
    rw [Nat.mul_assoc] at l
    omega
  intro s t st tm ns nt
  let w := (witnesses S m s t).card
  have h := key s t st tm ns nt
  apply Nat.lt_of_mul_lt_mul_left (a:=n^2)
  calc
    n^2 * n^2 = n^4 := by ring
    _ ≤ (a*k)^4 := Nat.pow_le_pow_left low 4
    _ = a^4*k^4 := mul_pow _ _ _
    _ < a^4*(8*N*(limitSize D)^2*w) := Nat.mul_lt_mul_of_pos_left h (pow_pos ap _)
    _ ≤ a^4*(8*(5*n^2)*(limitSize D)^2*w) := by gcongr
    _ = n^2 * (factor d * w) := by
      change _ = n^2 * (40*a^4*(limitSize D)^2*w)
      ring
#print axioms simultaneous
end Echo357

