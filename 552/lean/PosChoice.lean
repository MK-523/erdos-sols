import Init

/-!
Independent transversals for finite lists of options. The argument counts legal
partial choices and compares them with counts after omitting a single index.
Options may be repeated, with repetitions counted in both size bounds.
-/
namespace E552.PosChoice

private def sum {α : Type} (l : List α) (f : α → Nat) := (l.map f).sum

section Sum
variable {α β : Type}

private theorem cons (a : α) (l : List α) (f : α → Nat) :
    sum (a::l) f = f a + sum l f := by simp [sum]

private theorem constant (l : List α) (k : Nat) :
    sum l (fun _ => k) = l.length*k := by
  induction l with
  | nil => simp [sum]
  | cons x l ih => rw [cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem add (l : List α) (f g : α → Nat) :
    sum l (fun x => f x + g x) = sum l f + sum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [cons,cons,cons,ih]; omega

private theorem mul (l : List α) (k : Nat) (f : α → Nat) :
    sum l (fun x => k * f x) = k * sum l f := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => rw [cons,cons,ih,Nat.mul_add]

private theorem countTrue (l : List α) (p : α → Bool) (k : Nat) :
    sum l (fun x => if p x then k else 0) = (l.filter p).length*k := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => cases e : p a <;> simp [cons, ih, e, Nat.succ_mul, Nat.add_comm]

private theorem le {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    sum l f ≤ sum l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    rw [cons, cons]
    exact Nat.add_le_add h.1 (ih h.2)

private theorem eq {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x = g x) :
    sum l f = sum l g :=
  Nat.le_antisymm (le fun x hx => Nat.le_of_eq (h x hx))
    (le fun x hx => Nat.le_of_eq (h x hx).symm)

private theorem pos {l : List α} {f : α → Nat} (p : 0 < sum l f) :
    ∃ x ∈ l, 0 < f x := by
  induction l with
  | nil => simp [sum] at p
  | cons a l ih =>
    rw [cons] at p
    by_cases h : 0 < f a
    · exact ⟨a,by simp,h⟩
    obtain ⟨x,hx,px⟩ := ih (by omega)
    exact ⟨x, List.mem_cons_of_mem _ hx, px⟩

private theorem swap (l : List α) (k : List β) (f : α → β → Nat) :
    sum l (fun a => sum k (f a)) = sum k (fun b => sum l (fun a => f a b)) := by
  induction l with
  | nil => simp only [show ∀ f : α → Nat, sum [] f = 0 from fun _ => rfl,
      constant,Nat.mul_zero]
  | cons a l ih => simp only [cons,ih,add]

private theorem sub [DecidableEq α] {l k : List α}
    (nd : l.Nodup) (ss : l ⊆ k) (f : α → Nat) : sum l f ≤ sum k f := by
  induction l generalizing k with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have mem : a ∈ k := ss (by simp)
    have perm := ((List.perm_cons_erase mem).map f).sum_nat
    change sum k f = sum (a::k.erase a) f at perm
    rw [perm,cons,cons]
    rw [List.nodup_cons] at nd
    refine Nat.add_le_add_left (ih nd.2 ?_) _
    intro x hx
    exact (List.mem_erase_of_ne (fun (e : x = a) => nd.1 (e ▸ hx))).mpr (ss (by simp [hx]))

end Sum

variable {ι α : Type} (opt : ι → List α)
    (bad : ι → α → ι → α → Prop) [∀ i a j b, Decidable (bad i a j b)]

private abbrev Block (ι α : Type) := ι → α → Bool

private def banned (i : ι) (a : α) : Block ι α := fun j b => decide (bad i a j b)

private def join (p r : Block ι α) : Block ι α := fun i a => p i a || r i a

private def total : List ι → Block ι α → Nat
  | [], _ => 1
  | i::L, p => sum (opt i) fun a =>
      if p i a then 0 else total L (join p (banned bad i a))

private theorem split (i : ι) (L : List ι) (p : Block ι α) :
    total opt bad (i::L) p = sum (opt i) (fun a =>
      if p i a then 0 else total opt bad L (join p (banned bad i a))) := by
  rw [total]

private theorem mono (L : List ι) (p q : Block ι α)
    (inc : ∀ i a, p i a → q i a) : total opt bad L q ≤ total opt bad L p := by
  induction L generalizing p q with
  | nil => exact Nat.le_refl _
  | cons i L ih =>
    rw [split,split]
    refine le fun a _ => ?_
    by_cases h : q i a
    · rw [if_pos h]; exact Nat.zero_le _
    rw [if_neg h, if_neg (fun v => h (inc i a v))]
    refine ih _ _ fun j b h => ?_
    simp only [join,Bool.or_eq_true] at h ⊢
    exact h.imp_left (inc j b)

private theorem two (i j : ι) (L : List ι) (p : Block ι α) :
    total opt bad (i::j::L) p =
    sum (opt i) fun a => sum (opt j) fun b =>
      if p i a || p j b || banned bad i a j b then 0
      else total opt bad L (join (join p (banned bad i a)) (banned bad j b)) := by
  rw [split]
  refine eq fun a _ => ?_
  by_cases h : p i a
  · simp [h,constant]
  · rw [if_neg h, split]
    exact eq fun b _ => by simp [join,h]

private theorem perm (sym : ∀ i a j b, bad i a j b → bad j b i a)
    {K L : List ι} (e : K.Perm L) (p : Block ι α) :
    total opt bad K p = total opt bad L p := by
  induction e generalizing p with
  | nil => rfl
  | cons i e ih => rw [split,split]; exact eq fun a _ => by rw [ih]
  | swap i j L =>
    rw [two,two,swap]
    refine eq fun a _ => eq fun b _ => ?_
    have bs : banned bad j b i a = banned bad i a j b := by
      simp only [banned, show bad j b i a ↔ bad i a j b from
        ⟨sym _ _ _ _,sym _ _ _ _⟩]
    have js : join (join p (banned bad j b)) (banned bad i a) =
        join (join p (banned bad i a)) (banned bad j b) := by
      funext u v
      simp only [join]
      ac_rfl
    rw [bs,js,Bool.or_comm (p j b)]
  | trans _ _ ih ih' => exact Eq.trans (ih p) (ih' p)


variable [DecidableEq ι]

private def cost (r : Block ι α) (j : ι) := ((opt j).filter (r j)).length

/-- Total loss caused by blocking additional choices is at most the sum
of single-option losses, each paid at the corresponding smaller count. -/
private theorem union (L : List ι) (nd : L.Nodup) (p r : Block ι α) :
    total opt bad L p ≤ total opt bad L (join p r) +
      sum L (fun j => cost opt r j * total opt bad (L.erase j) p) := by
  induction L generalizing p with
  | nil => exact Nat.le_refl _
  | cons i L ih =>
    rw [List.nodup_cons] at nd
    let rest := fun (a : α) (K : List ι) =>
      if p i a then 0 else total opt bad K (join p (banned bad i a))
    have bd (a : α) :
        rest a L ≤
          (if join p r i a then 0
           else total opt bad L (join (join p r) (banned bad i a))) +
          ((if r i a then total opt bad L p else 0) +
           sum L (fun j => cost opt r j * rest a (L.erase j))) := by
      by_cases hp : p i a
      · unfold rest
        rw [if_pos hp]
        exact Nat.zero_le _
      by_cases hr : r i a
      · unfold rest
        rw [if_neg hp,if_pos hr]
        have h : total opt bad L (join p (banned bad i a)) ≤ total opt bad L p :=
          mono opt bad L p _ fun j b hb => by simp [join,hb]
        omega
      have shuffle : join (join p r) (banned bad i a) = join (join p (banned bad i a)) r := by
        funext j b
        unfold join
        ac_rfl
      have no : ¬ join p r i a := by simp [join,hp,hr]
      simp only [rest,if_neg hp,if_neg hr,if_neg no,Nat.zero_add,shuffle]
      exact ih nd.2 _
    have e := le (l:=opt i) (fun a _ => bd a)
    rw [add,add,countTrue,swap] at e
    rw [cons,List.erase_cons_head]
    have t :
        sum L (fun j => sum (opt i) (fun a => cost opt r j * rest a (L.erase j))) =
        sum L (fun j => cost opt r j * total opt bad ((i::L).erase j) p) := by
      refine eq fun j hj => ?_
      have ne : i ≠ j := fun e => nd.1 (e.symm ▸ hj)
      rw [mul,List.erase_cons_tail (by simpa using ne),split]
    rw [t] at e
    exact e

private def blank (ι α : Type) : Block ι α := fun _ _ => false

private theorem growth {L : List ι} {q : Nat}
    (sym : ∀ i a j b, bad i a j b → bad j b i a)
    (pq : 0 < q) (lo : ∀ i ∈ L, 2*q ≤ (opt i).length)
    (hi : ∀ i ∈ L, ∀ a ∈ opt i, 2*sum L (cost opt (banned bad i a)) ≤ q)
    (n : Nat) {K : List ι} (nd : K.Nodup) (ss : K ⊆ L) (len : K.length ≤ n)
    {i : ι} (hi' : i ∈ L) :
    q * total opt bad K (blank ι α) ≤ total opt bad (i::K) (blank ι α) := by
  let t := fun K => total opt bad K (blank ι α)
  suffices ∀ n : Nat, ∀ K : List ι, K.Nodup → K ⊆ L → K.length ≤ n →
      ∀ i ∈ L, q*t K ≤ t (i::K) from this n K nd ss len i hi'
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro J nj sj lj j hj
    have step (k : ι) (hk : k ∈ J) : q*t (J.erase k) ≤ t J := by
      have small : (J.erase k).length < m := by
        rw [List.length_erase_of_mem hk]
        have := List.length_pos_of_mem hk
        omega
      have g := ih _ small (J.erase k) (nj.erase k) (List.erase_subset.trans sj)
        (Nat.le_refl _) k (sj hk)
      exact Nat.le_trans g (Nat.le_of_eq (perm opt bad sym (List.perm_cons_erase hk) _).symm)
    let p := blank ι α
    have one (a : α) (ha : a ∈ opt j) :
        t J ≤ 2 * total opt bad J (join p (banned bad j a)) := by
      let r := banned bad j a
      let c := cost opt r
      let loss := sum J (fun k => c k * t (J.erase k))
      have small : 2 * sum J c ≤ q :=
        Nat.le_trans (Nat.mul_le_mul_left 2 (sub nj sj c)) (hi j hj a ha)
      have fees : 2*loss ≤ t J := by
        apply Nat.le_of_mul_le_mul_left _ pq
        calc
          _ = 2*(q*loss) := by ac_rfl
          _ ≤ 2*sum J (fun k => t J*c k) := by
            refine Nat.mul_le_mul_left _ ?_
            unfold loss
            rw [← mul]
            refine le fun k hk => ?_
            rw [Nat.mul_left_comm, Nat.mul_comm (t J)]
            exact Nat.mul_le_mul_left _ (step _ hk)
          _ = (2*sum J c)*t J := by rw [mul]; ac_rfl
          _ ≤ q*t J := Nat.mul_le_mul_right _ small
      have e : t J ≤ total opt bad J (join p (banned bad j a)) + loss :=
        union opt bad J nj p r
      omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
    calc
      _ = (2*q)*t J := by rw [Nat.mul_assoc]
      _ ≤ (opt j).length*t J := Nat.mul_le_mul_right _ (lo j hj)
      _ = sum (opt j) (fun _ => t J) := (constant _ _).symm
      _ ≤ sum (opt j) (fun a => 2 * total opt bad J (join p (banned bad j a))) := le one
      _ = 2*t (j::J) := by
        unfold t
        rw [mul,split]
        simp only [blank,p,Bool.false_eq_true,if_false]

private theorem extract [Inhabited α] (sym : ∀ i a j b, bad i a j b → bad j b i a)
    {L : List ι} (nd : L.Nodup) (p : Block ι α) (hp : 0 < total opt bad L p) :
    ∃ f : ι → α, (∀ i ∈ L, f i ∈ opt i ∧ ¬ p i (f i)) ∧
      ∀ i ∈ L, ∀ j ∈ L, i ≠ j → ¬ bad i (f i) j (f j) := by
  induction L generalizing p with
  | nil => exact ⟨fun _ => default,by simp⟩
  | cons i L ih =>
    rw [List.nodup_cons] at nd
    rw [split] at hp
    obtain ⟨a,ha,ht⟩ := pos hp
    have good : ¬ p i a := by
      intro e
      rw [if_pos e] at ht
      omega
    rw [if_neg good] at ht
    obtain ⟨f,hf,safe⟩ := ih nd.2 _ ht
    let g := fun j => if j=i then a else f j
    have gi : g i = a := by simp [g]
    have gL (j) (hj : j ∈ L) : g j = f j :=
      if_neg (fun (e : j=i) => nd.1 (e ▸ hj))
    have ok (j) (hj : j ∈ L) : ¬ p j (f j) ∧ ¬ bad i a j (f j) := by
      simpa only [join,banned,Bool.or_eq_true,decide_eq_true_eq,not_or] using (hf j hj).2
    refine ⟨g,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with e|h
      · subst j; rw [gi]; exact ⟨ha,good⟩
      · rw [gL _ h]; exact ⟨(hf j h).1,(ok j h).1⟩
    · intro j hj k hk ne
      rcases List.mem_cons.mp hj with e|h <;> rcases List.mem_cons.mp hk with e'|h'
      · exact False.elim (ne (e.trans e'.symm))
      · subst j; rw [gi,gL _ h']; exact (ok _ h').2
      · subst k; rw [gi,gL _ h]; exact fun v => (ok _ h).2 (sym _ _ _ _ v)
      · rw [gL _ h,gL _ h']; exact safe _ h _ h' ne

/-- Simultaneous choices with pairwise incompatibilities. Every list must
have at least 2q options and each option may conflict with at most q/2
options in all lists combined. -/
theorem transversal {ι α : Type} [Inhabited α] [DecidableEq ι] {L : List ι}
    {opt : ι → List α} {bad : ι → α → ι → α → Prop}
    [∀ i a j b, Decidable (bad i a j b)] {q : Nat}
    (nd : L.Nodup) (sym : ∀ i a j b, bad i a j b → bad j b i a)
    (pq : 0 < q) (lo : ∀ i ∈ L, 2*q ≤ (opt i).length)
    (hi : ∀ i ∈ L, ∀ a ∈ opt i,
      2*(L.map (fun j => ((opt j).filter (fun b => decide (bad i a j b))).length)).sum ≤ q) :
    ∃ f : ι → α, (∀ i ∈ L, f i ∈ opt i) ∧
      ∀ i ∈ L, ∀ j ∈ L, i ≠ j → ¬ bad i (f i) j (f j) := by
  have p {K : List ι} (nk : K.Nodup) (ss : K ⊆ L) :
      0 < total opt bad K (blank ι α) := by
    induction K with
    | nil => exact Nat.zero_lt_one
    | cons i K ih =>
      have nt := (List.nodup_cons.mp nk).2
      have st : K ⊆ L := fun _ m => ss (List.mem_cons_of_mem _ m)
      exact Nat.lt_of_lt_of_le (Nat.mul_pos pq (ih nt st))
        (growth opt bad sym pq lo hi K.length nt st (Nat.le_refl _) (ss (by simp)))
  obtain ⟨f,hf,safe⟩ := extract opt bad sym nd _ (p nd (fun _ h => h))
  exact ⟨f,fun i m => (hf i m).1,safe⟩

end E552.PosChoice
