import Canonical
import IndexBook
import PowerGrid
import Padding

/-!
A single affine progression. Its definition uses local ranks, a finite
first-gap search and the explicit sum of block sizes. The sets of all
successful indices and all exceptional seeds appear only in the proofs.
-/

noncomputable section
namespace E1189.Sampling
open Finset PairSampling
set_option maxHeartbeats 1000000

def modulus (n : ℕ) := grid (PackedFamily.volume n) (trials n)

theorem volume_eq (n : ℕ) : PackedFamily.volume n = M n :=
  (PackedFamily.raw_card n).symm

theorem modulus_eq (n : ℕ) : modulus n = grid (M n) (trials n) := by
  rw [modulus,volume_eq]

instance (n : ℕ) : NeZero (modulus n) := ⟨(grid_pos _ _).ne'⟩

def unpack (p r : ℕ) : ZMod p × ZMod p := ((r % p : ℕ), (r / p : ℕ))

def pack {p : ℕ} (s : ZMod p × ZMod p) : ℕ := s.1.val + p * s.2.val

theorem pack_unpack {p r : ℕ} [NeZero p] (hr : r < p^2) :
    pack (unpack p r) = r := by
  have hp := NeZero.pos p
  have h : r / p < p := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [← sq])
  simp only [pack,unpack,ZMod.val_natCast_of_lt (Nat.mod_lt r hp),
    ZMod.val_natCast_of_lt h,Nat.mod_add_div]

def probe (n : ℕ) (z : ZMod (modulus n)) : Prop :=
  let m := PackedFamily.volume n
  z.val / m < modulus n / m ∧ accepts (PackedFamily.book n) (z.val % m)

instance (n : ℕ) : DecidablePred (probe n) := fun z => by unfold probe; infer_instance

def countHits (n r : ℕ) : ℕ :=
  let s := unpack (modulus n) r
  ((range (trials n)).filter fun i : ℕ => probe n (s.1 + (i:ZMod (modulus n))*s.2)).card

def sample (n r : ℕ) : ℝ :=
  (countHits n r : ℝ) * modulus n /
    ((trials n:ℝ) * ((modulus n / PackedFamily.volume n : ℕ) : ℝ))

theorem trial_bound (n : ℕ) : trials n ≤ modulus n := grid_ge _ _
theorem raw_bound (n : ℕ) : M n ≤ modulus n := by rw [modulus_eq]; exact grid_le _ _

theorem probe_iff {n : ℕ} (hn : 10 ≤ n) (z : ZMod (modulus n)) :
    probe n z ↔ z ∈ pad (modulus n) (M n) (targets (PackedFamily.book n)) := by
  have hd := raw_pos (PackedFamily.book n) hn
  simp only [probe,volume_eq,pad,mem_filter,mem_univ,true_and,targets,
    mem_range,Nat.mod_lt z.val hd]

theorem countHits_eq {n : ℕ} (hn : 10 ≤ n) (r : ℕ) :
    countHits n r = hits (times (modulus n) (trials n))
      (pad (modulus n) (M n) (targets (PackedFamily.book n))) (unpack (modulus n) r) := by
  simp only [countHits,hits,times,filter_image,probe_iff hn]
  symm
  apply card_image_of_injOn
  intro i hi j hj eq
  have h := (mem_range.mp (mem_filter.mp hi).1).trans_le (trial_bound n)
  have k := (mem_range.mp (mem_filter.mp hj).1).trans_le (trial_bound n)
  simpa only [ZMod.val_natCast_of_lt h,ZMod.val_natCast_of_lt k] using congrArg ZMod.val eq

theorem sample_eq {n : ℕ} (hn : 10 ≤ n) (r : ℕ) :
    sample n r = estimate (M n) (trials n) (targets (PackedFamily.book n)) (unpack (modulus n) r) := by
  rw [sample,countHits_eq hn,volume_eq,estimate]

def exceptional (n : ℕ) : Finset ℕ :=
  (errors (modulus n) (M n) (trials n) n (targets (PackedFamily.book n))).image pack

lemma indices (n : ℕ) :
    ∀ i ∈ times (modulus n) (trials n), ∀ j ∈ times (modulus n) (trials n),
      i ≠ j → IsUnit (i - j) := by
  rw [modulus_eq]
  intro i hi j hj ne
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  exact grid_unit (mem_range.mp ha) (mem_range.mp hb) (fun e => ne (by rw [e]))

theorem seed_bound {n : ℕ} (hn : 10 ≤ n) :
    ((exceptional n).card : ℝ) * 2^n ≤ ((modulus n ^ 2 : ℕ) : ℝ) := by
  have h := targets_pos (PackedFamily.book n) hn
  rw [Nat.cast_pow]
  unfold exceptional
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) (by positivity))
  apply errors_bound (raw_pos (PackedFamily.book n) hn) (raw_bound n) (trials_pos (by omega))
    (trial_bound n) (targets_sub _) h (indices n)
  rw [targets_card]
  have u := mul_le_mul_of_nonneg_right (PackedFamily.bound hn)
    (show (0:ℝ) ≤ ((2:ℝ)^n)^3 by positivity)
  unfold M
  linarith only [u,mul_le_mul_of_nonneg_right (trials_large hn)
    (Nat.cast_nonneg (α:=ℝ) (Results.I n))]

theorem sample_error {n r : ℕ} (hn : 10 ≤ n) (hr : r < modulus n ^ 2)
    (hg : r ∉ exceptional n) :
    |sample n r / (Results.I n : ℝ) - 1| ≤ 1 / (2:ℝ)^n := by
  rw [sample_eq hn,← targets_card (PackedFamily.book n)]
  apply accurate (raw_pos (PackedFamily.book n) hn) (raw_bound n) (trials_pos (by omega))
    (trial_bound n) (targets_sub _) (targets_pos _ hn)
  exact fun he => hg (mem_image.mpr ⟨_,he,pack_unpack hr⟩)

#print axioms sample_error
#print axioms seed_bound
end E1189.Sampling

