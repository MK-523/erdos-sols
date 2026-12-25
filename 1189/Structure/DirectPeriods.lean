import SparseCount

/-! Generate a short exception list directly, without first producing every
period of charge at most n. Integer square roots determine the list length. -/
namespace E1189.Direct
open Finset Real Filter Topology Envelope
set_option maxHeartbeats 2000000

def threshold (n : ℕ) : ℕ := 3000000^8 * n^7 * (Nat.log 2 n+1)^32

def root (n : ℕ) := (threshold n).sqrt.sqrt.sqrt.sqrt

def budget (n : ℕ) := 2 * (root n+1)

lemma root_iff (n k : ℕ) : k ≤ root n ↔ k ^ 16 ≤ threshold n := by
  have e (m j : ℕ) : m ≤ j.sqrt ↔ m^2 ≤ j := by
    rw [← not_lt, Nat.sqrt_lt, not_lt, sq]
  unfold root
  rw [e,e,e,e,← pow_mul,← pow_mul,← pow_mul]

lemma capacity {n N : ℕ} (h : Candidate n N) :
    (changes n N).card ≤ budget n := by
  apply changes_card
  have t : (digitDistance (n+1) n N.factorization)^8 ≤ threshold n :=
    of_decide_eq_true h.2.2
  have f : threshold n < (root n+1)^16 := by
    rw [← not_le,← root_iff]
    omega
  by_contra! g
  have l := Nat.pow_le_pow_left g.le 8
  rw [← pow_mul] at l
  exact (t.trans_lt f).not_ge l

def words (B : Finset (ℕ × ℕ)) : ℕ → Finset (List (ℕ × ℕ))
  | 0 => {[]}
  | m+1 => insert [] (B.biUnion fun t => (words B m).image (List.cons t))

theorem mem_words {xs : List (ℕ × ℕ)} {B : Finset (ℕ × ℕ)} {m : ℕ} :
    xs ∈ words B m ↔ xs.length ≤ m ∧ ∀ t ∈ xs, t ∈ B := by
  induction m generalizing xs with
  | zero => cases xs <;> simp [words]
  | succ m ih =>
    cases xs with
    | nil => simp [words]
    | cons t xs =>
      simp [words, ih]
      tauto

theorem words_card (B : Finset (ℕ × ℕ)) (m : ℕ) :
    (words B m).card ≤ (B.card+1)^m := by
  induction m with
  | zero => simp [words]
  | succ m ih =>
    rw [words]
    apply (card_insert_le _ _).trans
    calc
      _ ≤ (∑ _t ∈ B, (words B m).card) + 1 := Nat.add_le_add_right
        (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)) _
      _ = B.card * (words B m).card + 1 := by simp
      _ ≤ B.card * (B.card+1)^m + (B.card+1)^m :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.one_le_pow _ _ (by omega))
      _ = _ := by rw [pow_succ', add_mul,one_mul]


def symbols (n : ℕ) := range (n+2) ×ˢ range (n+2)
def codes (n : ℕ) := words (symbols n) (budget n)

theorem size (n : ℕ) : (codes n).card ≤ ((n+2)^2+1)^budget n := by
  simpa [codes,symbols,card_product,sq] using words_card (symbols n) (budget n)

def readEntry (n p : ℕ) (w : List (ℕ × ℕ)) :=
  let hits := w.toFinset.filter fun x => x.1 = p
  if hits = ∅ then ((range (n+1)).filter fun j => selected (n+1) n p j).card
  else hits.sup Prod.snd

def decode (n : ℕ) (w : List (ℕ × ℕ)) :=
  ∏ p ∈ primes (n+1), p ^ readEntry n p w

open scoped Classical
noncomputable def encode (n N : ℕ) :=
  ((changes n N).image fun p => (p,N.factorization p)).toList

theorem encodes {n N : ℕ} (h : Candidate n N) : encode n N ∈ codes n := by
  apply mem_words.mpr
  refine ⟨?_,?_⟩
  · rw [encode,length_toList]
    exact card_image_le.trans (capacity h)
  intro t ht
  obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_toList.mp ht)
  have l := (prime_mem.mp (mem_filter.mp hp).1).2
  have k : N.factorization p ≤ n+1 :=
    by by_cases z : N.factorization p = 0; omega; exact (h.2.1 _ z).2
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le l),mem_range.mpr (Nat.lt_succ_of_le k)⟩

lemma read_recovers {n N : ℕ} (h : Candidate n N) {p : ℕ} (hp : p ∈ primes (n+1)) :
    readEntry n p (encode n N) = N.factorization p := by
  have mem (q : ℕ × ℕ) :
      q ∈ ((encode n N).toFinset.filter fun x => x.1 = p) ↔
      p ∈ changes n N ∧ q = (p,N.factorization p) := by
    simp only [encode,toList_toFinset,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,e⟩
      change a = p at e
      subst a
      exact ⟨ha,rfl⟩
    rintro ⟨hm,rfl⟩
    exact ⟨⟨p,hm,rfl⟩,rfl⟩
  unfold readEntry
  by_cases e : p ∈ changes n N
  · have z : ((encode n N).toFinset.filter fun x => x.1 = p) = {(p,N.factorization p)} := by
      ext q
      rw [mem,mem_singleton,and_iff_right e]
    simp [z]
  have z : ((encode n N).toFinset.filter fun x => x.1 = p) = ∅ := by
    ext q
    simp only [mem,e,false_and,notMem_empty]
  have eq : ((range (n+1)).filter fun j => selected (n+1) n p j) =
      range (N.factorization p) := by
    ext j
    rw [mem_filter,mem_range,mem_range]
    have l : N.factorization p ≤ n+1 := by
      by_cases f : N.factorization p = 0
      · omega
      exact (h.2.1 p f).2
    have ok (hj : j < n+1) : j < N.factorization p ↔ selected (n+1) n p j = true := by
      by_contra m
      exact e (mem_filter.mpr ⟨hp,j,mem_range.mpr hj,m⟩)
    exact ⟨fun ⟨a,b⟩ => (ok a).mpr b,fun a => ⟨a.trans_le l,(ok (a.trans_le l)).mp a⟩⟩
  simp [z,eq]

theorem restores {n N : ℕ} (h : Candidate n N) : decode n (encode n N) = N := by
  unfold decode
  refine Eq.trans (prod_congr rfl (g:=fun p => p^N.factorization p)
    (fun p hp => congrArg (p ^ ·) (read_recovers h hp))) ?_
  refine Eq.trans ?_ (Nat.prod_factorization_pow_eq_self h.1)
  unfold Finsupp.prod
  symm
  apply prod_subset
  · exact fun p hp => (h.2.1 p (Finsupp.mem_support_iff.mp hp)).1
  intro p _ hp
  simp [Finsupp.notMem_support_iff.mp hp]

def generated (n : ℕ) :=
  ((codes n).image (decode n)).filter fun N =>
    N ≠ 0 ∧ Hyper.charge N ≤ n ∧ max n (Window.simpleCut n) < Hyper.tau N ∧ retain n N

theorem generated_eq (n : ℕ) : generated n = Window.candidates n := by
  ext N
  rw [generated,Window.candidates,mem_filter,mem_filter,Hyper.retained_spec,Hyper.tau_eq]
  constructor
  · exact fun ⟨_,a,b,c,d⟩ => ⟨⟨a,b,c⟩,d⟩
  rintro ⟨⟨a,b,c⟩,d⟩
  have h := Window.candidate (n:=n) (N:=N)
    (mem_filter.mpr ⟨Hyper.retained_spec.mpr ⟨a,b,c⟩,d⟩)
  exact ⟨mem_image.mpr ⟨encode n N,encodes h,restores h⟩,a,b,c,d⟩

def total (n : ℕ) := ∑ N ∈ generated n, (Hyper.fiber n N).card

theorem total_eq (n : ℕ) : total n = Window.sparse n := by
  rw [total,generated_eq,Window.sparse]

theorem relative :
    Tendsto (fun n => (numberOfSets n:ℝ) / total n) atTop (𝓝 1) := by
  simp_rw [total_eq]
  exact Window.sparse_equivalent

#print axioms generated_eq
#print axioms relative
end E1189.Direct
