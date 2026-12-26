import CollisionCount

/-! Separating the suffix argument from additional pairs whose two
representatives and companions are both longer in sum than n. -/
namespace Credit357
open Finset
set_option maxHeartbeats 3100000
variable {S : ℕ → ℕ} {n m l i j p : ℕ}

def shortPairs (S : ℕ → ℕ) (l n : ℕ) :=
  (pairs S l).filter fun ⟨_,j,p,k⟩ => S k - S p ≤ n ∨ S k - S j ≤ n

lemma mem_short : (i,j,p,l) ∈ shortPairs S m n ↔
    (i,j,p,l) ∈ pairs S m ∧ (S l - S p ≤ n ∨ S l - S j ≤ n) := by
  simp only [shortPairs,mem_filter]

lemma short_mono : shortPairs S (l-1) n ⊆ shortPairs S l n := by
  rintro ⟨i,j,p,k⟩ h
  rw [mem_short] at h ⊢
  exact ⟨pair_mono h.1,h.2⟩

lemma latest (lp : 0 < l) : (i,j,p,l) ∉ shortPairs S (l-1) n := by
  rw [mem_short]
  exact fun h => at_end lp h.1

noncomputable def used (S : ℕ → ℕ) (l n : ℕ) (V : Finset ℕ) :=
  (seen S l n).filter (fun x => 2*n < 3*x ∨ x ∈ V)

variable {V : Finset ℕ}

lemma used_mono : used S (l-1) n V ⊆ used S l n V := by
  intro x h
  obtain ⟨a,b⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨seen_mono a,b⟩

lemma total_used (S : ℕ → ℕ) (m n : ℕ) (V : Finset ℕ) :
    (used S m n V).card + (Icc (n/2+1) (2*n/3) \ V).card ≤ (n+1)/2 := by
  let A := used S m n V
  let B := Icc (n/2+1) (2*n/3) \ V
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro x ha hb
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hb
    have hh := mem_Icc.mp hx
    have a : 2*n < 3*x ∨ x ∈ V := (mem_filter.mp ha).2
    rcases a with too|present
    · omega
    · exact hn present
  have subset : A ∪ B ⊆ Icc (n/2+1) n := by
    intro x hx
    rw [mem_Icc]
    rcases mem_union.mp hx with ha|hb
    · exact (mem_seen.mp (mem_filter.mp ha).1).1
    · have := mem_Icc.mp (mem_sdiff.mp hb).1
      omega
  have le := card_le_card subset
  rw [card_union_of_disjoint dis,Nat.card_Icc] at le
  change A.card + B.card ≤ _
  omega

/-- Local inputs used to count just the current endpoint. -/
structure Extra (S : ℕ → ℕ) (n l : ℕ) (V : Finset ℕ) (D : ℕ → ℕ) : Prop where
  mono : D (l-1) ≤ D l
  use1 : ∀ p, Pick S n l p → 2*n < 3*(S l-S p) ∨ S l-S p ∈ V
  use2 : ∀ p, Pick S n l p → p+5 ≤ l → 2*n < 3*(S l-S (p+1))
  adj : ∀ p i, Pick S n l p → l ≤ p+4 → i < p → S p - S i = S l - S p → D (l-1) < D l
variable {D : ℕ → ℕ}

lemma split_gain (g : Increasing S m n) (b : l ≤ m) (h : n < S l) (u : Extra S n l V D) :
    2*(used S (l-1) n V).card + (shortPairs S (l-1) n).card + D (l-1) + 2 ≤
      2*(used S l n V).card + (shortPairs S l n).card + D l := by
  obtain ⟨p,w⟩ := select g b h
  have pl := w.right
  have lp : 0 < l := by omega
  have ca := card_le_card (short_mono (n:=n) (S:=S) (l:=l))
  have cb := card_le_card (used_mono (V:=V) (S:=S) (l:=l) (n:=n))
  have cc := u.mono
  by_cases old : S l - S p ∈ used S (l-1) n V
  · obtain ⟨_,i,j,ij,jb,eq⟩ := mem_seen.mp (mem_filter.mp old).1
    have jl : j < l := by omega
    have yes : (i,j,p,l) ∈ shortPairs S l n := mem_short.mpr
      ⟨mem_pairs.mpr ⟨ij,pl,jl,le_rfl,eq⟩,Or.inl (high g b w).2⟩
    have one := plus_one short_mono yes (latest lp)
    by_cases adj : j = p
    · subst j
      by_cases sm : l ≤ p+4
      · have two := u.adj p i w sm ij eq
        omega
      · have big : p+5 ≤ l := by omega
        by_cases extra : S l - S (p+1) ∈ used S (l-1) n V
        · obtain ⟨_,u,v,uv,vb,eq2⟩ := mem_seen.mp (mem_filter.mp extra).1
          have yes2 : (u,v,p+1,l) ∈ shortPairs S l n :=
            mem_short.mpr ⟨mem_pairs.mpr ⟨uv,by omega,by omega,le_rfl,eq2⟩,
              Or.inl (second g b w (by omega)).2⟩
          have two := plus_two short_mono yes (latest lp) yes2 (latest lp)
            (by simp)
          omega
        · have take : S l - S (p+1) ∈ used S l n V :=
            mem_filter.mpr ⟨mem_seen.mpr ⟨second g b w (by omega),p+1,l,by omega,le_rfl,rfl⟩,
              Or.inl (u.use2 p w big)⟩
          have two := plus_one used_mono take extra
          omega
    · have sj := strict g jl b
      have si := strict g ij (by omega)
      have sp := strict g pl b
      have ip : i < p := by
        by_contra! no
        have := rise g no (by omega)
        omega
      have yes2 : (i,p,j,l) ∈ shortPairs S l n :=
        mem_short.mpr ⟨mem_pairs.mpr ⟨ip,jl,pl,le_rfl,by omega⟩,Or.inr (high g b w).2⟩
      have two := plus_two short_mono yes (latest lp) yes2 (latest lp)
        (by simp [adj])
      omega
  · have take : S l - S p ∈ used S l n V :=
      mem_filter.mpr ⟨mem_seen.mpr ⟨high g b w,p,l,pl,le_rfl,rfl⟩,u.use1 p w⟩
    have two := plus_one used_mono take old
    omega

lemma split_total (g : Increasing S m n) {r : ℕ} (hr : 2*n ≤ r*(r+1))
    (rules : ∀ y ≤ m, Extra S n y V D) (b : l ≤ m) :
    2*l ≤ 2*r + 2*(used S l n V).card + (shortPairs S l n).card + D l := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases e : l+1 ≤ r
    · omega
    · have h : n < S (l+1) := by
        have c := initial g b
        have d : r+1 ≤ l+1 := by omega
        have w : (r+1)*(r+1+1) ≤ (l+1)*(l+1+1) := Nat.mul_le_mul d (Nat.succ_le_succ d)
        rw [Nat.mul_succ r r] at hr
        have w' : r*r+ r < (r+1)*(r+1+1) := by
          rw [Nat.succ_mul, Nat.mul_succ, Nat.mul_succ]
          omega
        omega
      have u := split_gain g b h (rules _ b)
      rw [Nat.add_sub_cancel] at u
      have z := ih (by omega)
      omega


#print axioms split_total
end Credit357
