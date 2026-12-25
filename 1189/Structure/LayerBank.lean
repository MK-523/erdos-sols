import LayerSupply
import GreedyValue
namespace E1189.Layers
open Finset

def words (B : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m+1 => insert [] (B.biUnion fun t => (words B m).image (List.cons t))

theorem mem_words {xs : List ℕ} {B : Finset ℕ} {m : ℕ} :
    xs ∈ words B m ↔ xs.length ≤ m ∧ ∀ t ∈ xs, t ∈ B := by
  induction m generalizing xs with
  | zero => cases xs <;> simp [words]
  | succ m ih =>
    cases xs with
    | nil => simp [words]
    | cons t xs =>
      simp [words, ih]
      tauto

theorem length_cost {ps : List ℕ} (h : ∀ q ∈ ps, Nat.Prime q) : ps.length ≤ cost ps := by
  induction ps with
  | nil => simp [cost]
  | cons p ps ih =>
    have s := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have l := (h p (List.mem_cons_self ..)).two_le
    rw [List.length_cons,cost]
    omega

def options (n : ℕ) :=
  (words (Envelope.primes (n+1)) n).filter fun ps => 3 ∈ ps ∧ cost ps+2 ≤ n

def bank (n : ℕ) := (options n).sup product

theorem bank_lower (n : ℕ) : bank n ≤ numberOfSets n := by
  apply Finset.sup_le
  intro ps hm
  obtain ⟨hm,h3,hn⟩ := mem_filter.mp hm
  exact padded (fun q hq => (Envelope.prime_mem.mp ((mem_words.mp hm).2 _ hq)).1) h3 hn

theorem product_bank {n : ℕ} {ps : List ℕ} (h : ∀ q ∈ ps, q ∈ Envelope.primes (n+1))
    (h3 : 3 ∈ ps) (hn : cost ps + 2 ≤ n) : product ps ≤ bank n := by
  have len := length_cost (ps:=ps) (fun q hq => (Envelope.prime_mem.mp (h _ hq)).1)
  have mem : ps ∈ options n := mem_filter.mpr ⟨mem_words.mpr ⟨by omega,h⟩,h3,hn⟩
  exact le_sup (f:=product) mem

#print axioms bank_lower
#print axioms product_bank
end E1189.Layers
