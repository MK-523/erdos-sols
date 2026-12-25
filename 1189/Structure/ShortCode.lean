import ShortPacked
import Envelope

/-! Counting packed families by storing the schedule once, and for each modulus the
numbers of prime-power divisors in the largest affordable prefix, plus short exceptions. -/

noncomputable section
namespace E1189.Short
open Finset Expanded
open scoped Classical

private def primes (n : ℕ) := (range (n+2)).filter Nat.Prime

private def box (n : ℕ) : Finset Ax := primes n ×ˢ range (n+2)

private def profile (U : Finset Ax) (p : ℕ) := (U.filter fun t => t.1 = p).card

private def cost (U : Finset Ax) : ℕ := ∑ t ∈ U, (t.1-2)

private def legal (n r : ℕ) :=
  (box n).powerset.filter fun U => U.card ≤ n ∧ cost U ≤ r

def budgetMax (n r : ℕ) :=
  (legal n r).sup fun U => ∏ p ∈ primes n, (profile U p + 1)

private def words (B : Finset Ax) : ℕ → Finset (List Ax)
  | 0 => {[]}
  | m+1 => insert [] (B.biUnion fun t => (words B m).image (List.cons t))

private theorem mem_words {xs : List Ax} {B : Finset Ax} {m : ℕ} :
    xs ∈ words B m ↔ xs.length ≤ m ∧ ∀ t ∈ xs, t ∈ B := by
  induction m generalizing xs with
  | zero => cases xs <;> simp [words]
  | succ m ih =>
    cases xs with
    | nil => simp [words]
    | cons t xs =>
      simp [words, ih]
      tauto

private theorem card_words (n m : ℕ) :
    (words (box n) m).card ≤ (n+2)^(3*m) := by
  have hb : (box n).card ≤ (n+2)^2 := by
    rw [box, card_product, card_range, sq]
    exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans_eq (card_range _))
  induction m with
  | zero => simp [words]
  | succ m ih =>
    rw [words]
    apply (card_insert_le _ _).trans
    let W := words (box n) m
    have hh : 1 ≤ (n+2)^(3*m) := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ (∑ _t ∈ box n, W.card) + 1 := Nat.add_le_add_right
        (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)) _
      _ = (box n).card * W.card + 1 := by simp
      _ ≤ (n+2)^2 * (n+2)^(3*m) + (n+2)^(3*m) := Nat.add_le_add (Nat.mul_le_mul hb ih) hh
      _ = ((n+2)^2 + 1) * (n+2)^(3*m) := by ring
      _ ≤ (n+2)^3 * (n+2)^(3*m) := Nat.mul_le_mul_right _ (by
        rw [pow_succ _ 2]
        have hp : 1 ≤ (n+2)^2 := Nat.one_le_pow _ _ (by omega)
        have h2 := Nat.mul_le_mul_left ((n+2)^2) (show 2 ≤ n+2 by omega)
        omega)
      _ = (n+2)^(3*(m+1)) := by ring

private def best (xs : List Ax) (j : ℕ) :=
  (xs.take (Nat.findGreatest (fun r => cost (xs.take r).toFinset ≤ j) xs.length)).toFinset

private theorem best_legal {n j : ℕ} {xs : List Ax} (hx : xs ∈ words (box n) n) :
    best xs j ∈ legal n j := by
  obtain ⟨hlen, hall⟩ := mem_words.mp hx
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_, ?_⟩
  · exact fun t ht => hall _ (List.mem_of_mem_take (List.mem_toFinset.mp ht))
  · exact (List.toFinset_card_le _).trans ((List.length_take_le' _ _).trans hlen)
  · exact Nat.findGreatest_spec (P := fun r => cost (xs.take r).toFinset ≤ j)
      (Nat.zero_le xs.length) (by simp [cost])

private theorem subset_best {xs : List Ax} {r j : ℕ} (hr : cost (xs.take r).toFinset ≤ j) :
    (xs.take r).toFinset ⊆ best xs j := by
  let k := min r xs.length
  have htake : xs.take k = xs.take r := by
    rcases le_total r xs.length with h|h
    · simp [k, min_eq_left h]
    · simp [k, min_eq_right h, List.take_of_length_le h]
  have hk : k ≤ Nat.findGreatest (fun i => cost (xs.take i).toFinset ≤ j) xs.length :=
    Nat.le_findGreatest (min_le_right r _) (by rwa [htake])
  rw [← htake]
  intro t ht
  apply List.mem_toFinset.mpr
  apply List.mem_of_mem_take (i := k)
  rw [List.take_take, min_eq_left hk]
  exact List.mem_toFinset.mp ht

private def row (V : Finset ℕ) (n L : ℕ) (U : Finset Ax) :=
  V.filter fun d => 0 < d ∧ (∀ t : Ax, t.1.Prime → radius t ∣ d → t ∈ box n) ∧
    (footprint (box n \ U) d).card ≤ L

private def key (n : ℕ) (U : Finset Ax) (d : ℕ) :
    ((primes n) → ℕ) × Finset Ax :=
  (fun p => profile (footprint U d) p.val, footprint (box n \ U) d)

private theorem dvd_of_key_eq {n d e : ℕ} {U : Finset Ax}
    (hd : 0 < d) (he : 0 < e) (hc : ∀ t : Ax, t.1.Prime → radius t ∣ d → t ∈ box n)
    (h : key n U d = key n U e) : d ∣ e := by
  apply (Nat.factorization_le_iff_dvd hd.ne' he.ne').mp
  intro p
  by_cases hp : Nat.Prime p
  · by_contra! hn
    let t : Ax := (p,e.factorization p)
    have htd : radius t ∣ d := (hp.pow_dvd_iff_le_factorization hd.ne').mpr hn
    have hte : ¬radius t ∣ e := by
      rw [radius,hp.pow_dvd_iff_le_factorization he.ne']
      simp [t]
    have ht := hc t hp htd
    have hpr : p ∈ primes n := (mem_product.mp ht).1
    by_cases hu : t ∈ U
    · let D := fun m => (footprint U m).filter fun a => a.1 = p
      have hk : (D d).card = (D e).card := congrFun (congrArg Prod.fst h) ⟨p,hpr⟩
      have sub : D e ⊆ D d := by
        intro a ha
        obtain ⟨ha, eq⟩ := mem_filter.mp ha
        obtain ⟨ha, dv⟩ := mem_filter.mp ha
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨ha, ?_⟩, eq⟩
        rw [radius,eq,hp.pow_dvd_iff_le_factorization he.ne'] at dv
        rw [radius,eq,hp.pow_dvd_iff_le_factorization hd.ne']
        exact dv.trans hn.le
      have ht' : t ∈ D d := mem_filter.mpr ⟨mem_filter.mpr ⟨hu,htd⟩,rfl⟩
      rw [← eq_of_subset_of_card_le sub hk.le] at ht'
      exact hte (mem_filter.mp (mem_filter.mp ht').1).2
    · have ht' : t ∈ (key n U d).2 := mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht,hu⟩,htd⟩
      rw [h] at ht'
      exact hte (mem_filter.mp ht').2
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

private theorem card_row (V : Finset ℕ) {n r L : ℕ} {U : Finset Ax} (hu : U ∈ legal n r) :
    (row V n L U).card ≤ (n+2)^(3*L) * budgetMax n r := by
  let counts := Fintype.piFinset (fun p : primes n => range (profile U p.val + 1))
  let short := (words (box n) L).image List.toFinset
  have mc : Set.MapsTo (key n U) (row V n L U) ↑(counts ×ˢ short : Finset _) := by
    intro d hd
    obtain ⟨_,_,_,he⟩ := mem_filter.mp hd
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
    · intro p
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply card_le_card
      intro t ht
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ht).1).1, (mem_filter.mp ht).2⟩
    · let A := footprint (box n \ U) d
      refine mem_image.mpr ⟨A.toList, mem_words.mpr ⟨?_,?_⟩, toList_toFinset A⟩
      · rw [length_toList]; exact he
      · intro t ht
        exact (mem_sdiff.mp (mem_filter.mp (mem_toList.mp ht)).1).1
  have inj : Set.InjOn (key n U) (row V n L U) := by
    intro d hd e he h
    obtain ⟨_,hd,hcd,_⟩ := mem_filter.mp hd
    obtain ⟨_,he,hce,_⟩ := mem_filter.mp he
    exact Nat.dvd_antisymm (dvd_of_key_eq hd he hcd h) (dvd_of_key_eq he hd hce h.symm)
  apply (card_le_card_of_injOn _ mc inj).trans
  rw [card_product,mul_comm]
  apply Nat.mul_le_mul (card_image_le.trans (card_words n L))
  unfold counts
  rw [Fintype.card_piFinset]
  simp only [card_range]
  rw [prod_coe_sort (primes n) (fun p => profile U p + 1)]
  exact le_sup (f := fun U => ∏ p ∈ primes n, (profile U p + 1)) hu

private def runsUnder (xs : List Ax) (d : ℕ) : Prop :=
  ∀ t : Ax, t.1.Prime → radius t ∣ d → t ∈ xs

private theorem runsUnder.dvd {xs : List Ax} {d N : ℕ} (h : runsUnder xs d)
    (hd : 0 < d) (hne : N ≠ 0) (hn : ∀ t ∈ xs, radius t ∣ N) : d ∣ N := by
  apply (Nat.factorization_le_iff_dvd hd.ne' hne).mp
  intro p
  by_cases hp : Nat.Prime p
  · by_contra! hn'
    let t : Ax := (p,N.factorization p)
    have htd : radius t ∣ d := (hp.pow_dvd_iff_le_factorization hd.ne').mpr hn'
    have ht := hn _ (h t hp htd)
    rw [radius,hp.pow_dvd_iff_le_factorization hne] at ht
    simp [t] at ht
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

private def bounded (D : ℕ) (xs : List Ax) : Prop :=
  ∃ N : ℕ, N ≠ 0 ∧ N.divisors.card ≤ D ∧ ∀ t ∈ xs, radius t ∣ N

/-- An unused coordinate can be deleted from the schedule. In particular we
may assume that the entire schedule lies in the divisor box of a witness N. -/
private theorem normalize {n L D : ℕ} {S : Finset ℕ}
    (h : Packed n L S) (hD : ∃ N : ℕ, N ≠ 0 ∧ S ⊆ N.divisors ∧ N.divisors.card ≤ D) :
    ∃ ys ∈ words (box n) n, bounded D ys ∧ ∃ s : Fin n → ℕ, univ.image s = S ∧
      ∀ j : Fin n, 0 < s j ∧ runsUnder ys (s j) ∧
        (footprint (box n \ best ys (j.val+1)) (s j)).card ≤ L := by
  obtain ⟨N,hN,sub,b⟩ := hD
  obtain ⟨xs,hl,hw,s,hs,hr⟩ := h
  let P := fun t : Ax => decide (radius t ∣ N)
  let ys := xs.filter P
  have all (t) (ht : t ∈ ys) : t ∈ box n := by
    obtain ⟨hp,hp',ha⟩ := hw t (List.mem_filter.mp ht).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hp'),hp⟩,
      mem_range.mpr (Nat.lt_succ_of_le ha)⟩
  refine ⟨ys,mem_words.mpr ⟨(List.length_filter_le _ _).trans hl,all⟩,
    ⟨N,hN,b,fun t ht => of_decide_eq_true (List.mem_filter.mp ht).2⟩,s,hs,?_⟩
  intro j
  obtain ⟨pos,cover,r,hr',hL⟩ := hr j
  have dj : s j ∣ N := Nat.dvd_of_mem_divisors (sub (hs ▸ mem_image_of_mem _ (mem_univ j)))
  refine ⟨pos,fun t hp ht => List.mem_filter.mpr ⟨cover t hp ht,decide_eq_true (ht.trans dj)⟩,
      (card_le_card ?_).trans hL⟩
  let z := (xs.take r).filter P
  have costz : cost z.toFinset ≤ j.val+1 := by
    apply le_trans _ hr'
    apply sum_le_sum_of_subset
    exact fun _ ht => List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp ht)).1
  have takez : ys.take z.length = z := by
    obtain ⟨zs,hzs⟩ := (List.take_prefix r xs).filter P
    change z ++ zs = ys at hzs
    rw [← hzs,List.take_left]
  have sb : z.toFinset ⊆ best ys (j.val+1) := by
    have a := subset_best (xs := ys) (r := z.length) (j := j.val+1) (by rwa [takez])
    rwa [takez] at a
  intro t ht
  obtain ⟨ht,dv⟩ := mem_filter.mp ht
  obtain ⟨hb,he⟩ := mem_sdiff.mp ht
  have hp : t.1.Prime := (mem_filter.mp (mem_product.mp hb).1).2
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨List.mem_toFinset.mpr (cover t hp dv),?_⟩,dv⟩
  exact fun ht => he (sb (List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_toFinset.mp ht, decide_eq_true (dv.trans dj)⟩)))

/-- Store the ordered list of coordinates once. At each rank, store the
short exceptions and at most one height per prime in the affordable prefix.
A global divisor cap D also bounds each row separately. -/
theorem packed_upper_capped {n L D : ℕ} {F : Finset (Finset ℕ)}
    (h : ∀ S ∈ F, Packed n L S)
    (hD : ∀ S ∈ F, ∃ N : ℕ, N ≠ 0 ∧ S ⊆ N.divisors ∧ N.divisors.card ≤ D) :
    F.card ≤ (n+2)^(3*n+3*n*L) * ∏ j : Fin n, min (budgetMax n (j.val+1)) D := by
  let V (xs : List Ax) := (F.biUnion id).filter (runsUnder xs)
  let A := (words (box n) n).filter (bounded D)
  let codes (xs : List Ax) := (Fintype.piFinset fun j : Fin n =>
    row (V xs) n L (best xs (j.val+1))).image fun s => univ.image s
  have sub : F ⊆ A.biUnion codes := by
    intro S hs
    obtain ⟨xs,hx,b,s,hs',hr⟩ := normalize (h S hs) (hD S hs)
    refine mem_biUnion.mpr ⟨xs,mem_filter.mpr ⟨hx,b⟩,mem_image.mpr ⟨s,?_,hs'⟩⟩
    apply Fintype.mem_piFinset.mpr
    intro j
    obtain ⟨pos,cover,short⟩ := hr j
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨S,hs,?_⟩,cover⟩,pos,
      fun t hp ht => (mem_words.mp hx).2 t (cover t hp ht), short⟩
    change s j ∈ S
    rw [← hs']
    exact mem_image_of_mem _ (mem_univ j)
  apply ((card_le_card sub).trans card_biUnion_le).trans
  let T := ∏ j : Fin n, (n+2)^(3*L) * min (budgetMax n (j.val+1)) D
  have step (xs) (hx : xs ∈ A) : (codes xs).card ≤ T := by
    obtain ⟨hx,N,hN,cN,dv⟩ := mem_filter.mp hx
    refine card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    apply prod_le_prod'
    intro j _
    have mono : Monotone (fun m : ℕ => (n+2)^(3*L) * m) := fun _ _ => Nat.mul_le_mul_left _
    rw [mono.map_min]
    apply le_min (card_row _ (best_legal hx))
    have one : 1 ≤ (n+2)^(3*L) := Nat.one_le_pow _ _ (by omega)
    apply le_trans _ (Nat.le_mul_of_pos_left D one)
    apply le_trans _ cN
    apply card_le_card
    intro d hd
    obtain ⟨hd,hpos,_⟩ := mem_filter.mp hd
    exact Nat.mem_divisors.mpr ⟨runsUnder.dvd (mem_filter.mp hd).2 hpos hN dv,hN⟩
  apply (sum_le_sum step).trans
  rw [sum_const, smul_eq_mul]
  apply (Nat.mul_le_mul_right T ((card_filter_le _ _).trans (card_words n n))).trans
  unfold T
  rw [prod_mul_distrib, prod_const,card_univ,Fintype.card_fin,←mul_assoc,←pow_mul,←pow_add]
  exact le_of_eq (by ring)

theorem packed_upper {n L : ℕ} {F : Finset (Finset ℕ)} (h : ∀ S ∈ F, Packed n L S) :
    F.card ≤ (n+2)^(3*n+3*n*L) * ∏ j : Fin n, budgetMax n (j.val+1) := by
  let D := F.sup (fun S => (S.prod id).divisors.card)
  have cap (S) (hs : S ∈ F) : ∃ N : ℕ, N ≠ 0 ∧ S ⊆ N.divisors ∧ N.divisors.card ≤ D := by
    have pos : S.prod id ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      obtain ⟨_,_,_,s,eq,h'⟩ := h S hs
      intro d hd
      rw [← eq] at hd
      obtain ⟨j,_,rfl⟩ := mem_image.mp hd
      exact (h' j).1.ne'
    exact ⟨S.prod id,pos,fun d hd => Nat.mem_divisors.mpr ⟨dvd_prod_of_mem id hd,pos⟩,
      le_sup (f := fun S => (S.prod id).divisors.card) hs⟩
  exact (packed_upper_capped h cap).trans <| Nat.mul_le_mul_left _ <|
    prod_le_prod' fun _ _ => min_le_left _ _

#print axioms packed_upper_capped
theorem budgetMax_bound (n r : ℕ) :
    (budgetMax n r : ℝ) ≤ Real.exp (Envelope.value (n+1) r + Envelope.error (n+1) 2) := by
  have nz : (legal n r).Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [cost]⟩⟩
  obtain ⟨U,hU,eq⟩ := exists_mem_eq_sup _ nz (fun U => ∏ p ∈ primes n, (profile U p + 1))
  unfold budgetMax
  rw [eq]
  obtain ⟨hb,hc,hr⟩ := mem_filter.mp hU
  have hm (t) (ht : t ∈ U) : t.1 ∈ primes n := (mem_product.mp (mem_powerset.mp hb ht)).1
  apply Envelope.prefix_bound (n+1) 2 r (primes n) (profile U) (by decide)
  · intro p hp
    obtain ⟨hle,hp⟩ := mem_filter.mp hp
    exact ⟨hp,Nat.le_of_lt_succ (mem_range.mp hle)⟩
  · exact fun p _ => (card_filter_le _ _).trans (hc.trans (Nat.le_succ _))
  · apply le_trans _ hr
    unfold cost
    rw [← sum_fiberwise_of_maps_to (g := fun t : Ax => t.1) hm (fun t => t.1 - 2)]
    apply le_of_eq
    apply sum_congr rfl
    intro p _
    unfold profile
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]

#print axioms packed_upper
#print axioms budgetMax_bound

end E1189.Short
