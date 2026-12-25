import Bridge

/-! # An upper bound for every irreducible system

A private point of one box and its one-coordinate neighbours force
distinct labels. This bounds each individual modulus without assuming
a bound on the whole least common multiple. -/

namespace HitFrontier
open Finset
variable {k : ℕ}

def weight : List (Digit k) → Fin k → ℕ
  | [], _ => 1
  | d :: ds, i => (if d.active i then d.radix else 1) * weight ds i

def cost : List (Digit k) → Fin k → ℕ
  | [], _ => 0
  | d :: ds, i => (if d.active i then d.radix - 1 else 0) + cost ds i

theorem slice_bound (ds : List (Digit k)) (a : Assignment ds) (s : Finset (Fin k))
    (i : Fin k) (x : Row ds)
    (hc : ∀ y : Row ds, ∃ j ∈ s, Hit ds (a j) y j)
    (hp : ∀ j ∈ s, Hit ds (a j) x j → j = i) :
    cost ds i + 1 ≤ s.card := by
  induction ds generalizing s with
  | nil =>
    obtain ⟨j,hj,_⟩ := hc x
    exact card_pos.mpr ⟨j,hj⟩
  | cons d ds ih =>
    let t := s.filter fun j => d.active j = true → (a j).1 = x.1
    let b : Assignment ds := fun j => (a j).2
    have sub : t ⊆ s := filter_subset _ _
    have cov (y : Row ds) : ∃ j ∈ t, Hit ds (b j) y j := by
      obtain ⟨j,hj,h⟩ := hc (x.1,y)
      exact ⟨j,mem_filter.mpr ⟨hj,h.1⟩,h.2⟩
    have priv : ∀ j ∈ t, Hit ds (b j) x.2 j → j = i := by
      intro j hj h
      exact hp j (sub hj) ⟨(mem_filter.mp hj).2,h⟩
    have h := ih b t x.2 cov priv
    rw [cost]
    split
    case isFalse => exact (by simpa using h.trans (card_le_card sub))
    case isTrue ha =>
      choose g hg hg' using fun r : Fin d.radix => hc (r,x.2)
      have active (r : Fin d.radix) : d.active (g r) = true := by
        by_contra hf
        have eq := hp (g r) (hg r) ⟨fun h => (hf h).elim,(hg' r).2⟩
        exact hf (eq.symm ▸ ha)
      have fixed (r : Fin d.radix) : (a (g r)).1 = r := (hg' r).1 (active r)
      have inj : Function.Injective g := by
        intro r q he
        exact (fixed r).symm.trans (he.symm ▸ fixed q)
      have maps : Set.MapsTo g (↑(univ.erase x.1)) (↑(s \ t)) := by
        intro r hr
        refine mem_sdiff.mpr ⟨hg r, fun hh => (mem_erase.mp hr).1 ?_⟩
        exact (fixed r).symm.trans ((mem_filter.mp hh).2 (active r))
      have c := card_le_card_of_injOn g maps inj.injOn
      rw [card_erase_of_mem (mem_univ _),card_fin] at c
      have := card_sdiff_add_card_eq_card sub
      omega

theorem weight_append (xs ys : List (Digit k)) (i : Fin k) :
    weight (xs ++ ys) i = weight xs i * weight ys i := by
  induction xs with
  | nil => simp [weight]
  | cons d xs ih => simp only [List.cons_append, weight, ih, mul_assoc]

theorem weight_block (d : Fin k → ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) (i : Fin k) :
    weight (block d hp e) i = (d i).gcd (p^e) := by
  induction e generalizing d with
  | zero => simp [block,weight]
  | succ e ih =>
    rw [block,weight,ih,pow_succ']
    simp only [decide_eq_true_eq,quotient]
    by_cases hv : p ∣ d i
    · rw [if_pos hv, if_pos hv, ← Nat.gcd_mul_left,Nat.mul_div_cancel' hv]
    · have hg := (hp.coprime_iff_not_dvd.mpr hv).pow_left (e+1)
      rw [pow_succ'] at hg
      simp [hv, hg.symm.gcd_eq_one]

theorem weighted_encoding (d : Fin k → ℕ) {n : ℕ} (hn : n ≠ 0) (hd : ∀ i, d i ∣ n) :
    ∃ ds, Nonempty (Encoding d ds) ∧ ∀ i, weight ds i = d i := by
  have main : ∀ m : ℕ, m ≠ 0 → ∃ ds, Represents d m ds ∧
      ∀ i, weight ds i = (d i).gcd m := by
    apply Nat.recOnPrimeCoprime (motive := fun m => m ≠ 0 →
      ∃ ds, Represents d m ds ∧ ∀ i, weight ds i = (d i).gcd m)
    · exact fun h => (h rfl).elim
    · exact fun _ e hp _ => ⟨_,represents_block hp e d,weight_block d hp e⟩
    · intro m n hm hn hc h1 h2 _
      obtain ⟨xs,hx,wx⟩ := h1 (by omega)
      obtain ⟨ys,hy,wy⟩ := h2 (by omega)
      exact ⟨_,represents_join hc hx hy,fun i => by
        rw [weight_append,wx,wy,hc.gcd_mul]⟩
  obtain ⟨ds,⟨f,hf,_,h⟩,hw⟩ := main n hn
  refine ⟨ds,⟨⟨f,hf,fun x y i => ?_⟩⟩,fun i => ?_⟩
  · rw [h,Nat.gcd_eq_left (hd i)]
  · rw [hw,Nat.gcd_eq_left (hd i)]

theorem large_radix (r : ℕ) (hr : 3 ≤ r) : 4*r ≤ 3*2^(r-1) := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [show r+1-1=r-1+1 by omega,pow_succ]
    omega

theorem weight_bound (ds : List (Digit k)) (i : Fin k) :
    weight ds i = 2^cost ds i ∨ 4 * weight ds i ≤ 3 * 2^cost ds i := by
  induction ds with
  | nil => exact Or.inl (by simp [weight,cost])
  | cons d ds ih =>
    rw [weight,cost]
    by_cases h : d.active i = true
    · rw [if_pos h,if_pos h,pow_add]
      have hp := d.positive
      by_cases hr : 3 ≤ d.radix
      · right
        have hl : weight ds i ≤ 2^cost ds i := by rcases ih with h|h <;> omega
        rw [← mul_assoc,← mul_assoc]
        exact Nat.mul_le_mul (large_radix _ hr) hl
      · have eq : d.radix = 2^(d.radix-1) := by
          rcases (show d.radix=1 ∨ d.radix=2 by omega) with e|e <;> rw [e] <;> decide
        rw [←eq]
        rcases ih with e|e
        · exact Or.inl (by rw [e])
        · right
          rw [mul_left_comm 4, mul_left_comm 3]
          exact Nat.mul_le_mul_left _ e
    · simpa [h] using ih

theorem bound_family {ds : List (Digit k)} (hi : Irreducible ds) (i : Fin k) :
    weight ds i = 2^(k-1) ∨ 4 * weight ds i ≤ 3 * 2^(k-1) := by
  obtain ⟨⟨a,ha⟩,hp⟩ := (irreducible_iff_private _).mp hi
  obtain ⟨x,_,hx⟩ := hp a ha i
  have h := slice_bound ds a univ i x (fun y => by
    obtain ⟨j,_,hj⟩ := ha y
    exact ⟨j,mem_univ j,hj⟩) (fun j _ => hx j)
  rw [card_fin] at h
  have hle : cost ds i ≤ k-1 := by omega
  rcases weight_bound ds i with e|e
  · rw [e]
    rcases Nat.eq_or_lt_of_le hle with eq|hlt
    · exact Or.inl (by rw [eq])
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) hlt
      change 2^(cost ds i+1) ≤ 2^(k-1) at this
      rw [pow_succ] at this
      exact Or.inr (by omega)
  · exact Or.inr (e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hle)))

end HitFrontier

namespace E1189
open Finset

theorem member_bound {S : Finset ℕ} (hs : Irred S) {m : ℕ} (hm : m ∈ S) :
    m = 2^(S.card-1) ∨ 4 * m ≤ 3 * 2^(S.card-1) := by
  have hp := period_pos (elems S) (fun d hd => hs.1 d (mem_elems.mp hd))
  have hd : ∀ i, (elems S).get i ∣ period (elems S) :=
    fun i => dvd_period ((elems S).get_mem i)
  have hinj := List.nodup_iff_injective_get.mp (elems_nodup S)
  obtain ⟨ds,⟨e⟩,hw⟩ := HitFrontier.weighted_encoding _ hp.ne' hd
  have hi := HitFrontier.encoded_irred e hinj (by rw [HitFrontier.family_elems]; exact hs.1)
  rw [HitFrontier.family_elems] at hi
  have hc : (elems S).length = S.card := by
    have hh := congrArg card (HitFrontier.family_elems S)
    rw [HitFrontier.Family,card_image_of_injective _ hinj,card_fin] at hh
    exact hh
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (mem_elems.mpr hm)
  have h := HitFrontier.bound_family (hi.mpr hs) i
  rw [hw] at h
  rw [← hc]
  exact h

#print axioms member_bound
end E1189

