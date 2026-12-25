import FixedTests
import FixedExtract
import FixedIndex
import PackedLaneField

/-! A single arithmetic expression tests every candidate congruence witness. -/
namespace E1189.Packed.Fixed
set_option maxHeartbeats 2200000

private theorem chosenDigit {N p k w s j : ℕ}
    (hk : 0 < k) (hw : 2*(p*k)+1 ≤ w) (hs : 0 < s)
    (fit : (2^p)^k ≤ 2^w) (hj : j < N) :
    digit (2^w) (extract N w p k (ladder N w s ((2^p)^k))
      (ladderPow N w 1 k (2^p))) j = digit (2^p) (j/s%(2^p)^k) (j/1%k) := by
  have pos : 0 < w := by omega
  have bp := Nat.two_pow_pos p
  have lp : 0 < (2^p)^k := Nat.pow_pos bp
  have hd (i : ℕ) (hi : i < N) : digit (2^w) (ladder N w s ((2^p)^k)) i < (2^p)^k := by
    rw [ladder_spec hs lp pos fit hi]
    exact Nat.mod_lt _ lp
  have hp (i : ℕ) (hi : i < N) : digit (2^w) (ladderPow N w 1 k (2^p)) i ≤ (2^p)^(k-1) := by
    rw [ladderPow_spec Nat.one_pos hk pos bp fit hi]
    exact Nat.pow_le_pow_right bp (Nat.sub_le _ _)
  rw [extract_spec hk hw hd hp hj (Nat.mod_lt (j/1) hk)
    (ladderPow_spec Nat.one_pos hk pos bp fit hj),ladder_spec hs lp pos fit hj]

def hit (p k : ℕ) : ℕ :=
  let B := 2^p
  let N := total B k
  let w := width p k
  let I := ladder N w 1 k
  let Q := ladder N w k (2^k)
  let X := ladder N w (k*2^k) (2^k)
  let A := ladder N w (k*2^k*2^k) (B^k)
  let H := ladder N w (k*2^k*2^k*B^k) (k+1)
  let D := ladder N w (k*2^k*2^k*B^k*(k+1)) (B^k)
  let P := ladderPow N w 1 k B
  let Di := extract N w p k D P
  let Ai := extract N w p k A P
  let M := pmul' N w Di Q
  matchesMask N w I H M Ai X

theorem hit_spec {p k z D h a x q i : ℕ}
    (hk : 5 ≤ k) (hz : z < 2^p) (hD : D < (2^p)^k) (hh : h < k+1)
    (ha : a < (2^p)^k) (hx : x < 2^k) (hq : q < 2^k) (hi : i < k) :
    (hit p k).testBit (edge (width p k) (address (2^p) k z D h a x q i)) = true ↔
      Matches (2^p) D h a x q i := by
  have kp : 0 < k := by omega
  have bp := Nat.two_pow_pos p
  have rp := Nat.two_pow_pos k
  have lp : 0 < (2^p)^k := Nat.pow_pos bp
  have xs := Nat.mul_pos kp rp
  have as' := Nat.mul_pos xs rp
  have hs := Nat.mul_pos as' lp
  have ds := Nat.mul_pos hs (Nat.succ_pos k)
  obtain ⟨hw,_,_,tw,fk,fs,fr,_,fl,_,fu⟩ := fits (p:=p) hk
  have lt := address_lt hz hD hh ha hx hq hi
  obtain ⟨ei,eq,ex,ea,eh,ed,_⟩ := fields hz hD hh ha hx hq hi
  let N := total (2^p) k
  let w := width p k
  let P := ladderPow N w 1 k (2^p)
  let Di := extract N w p k (ladder N w (k*2^k*2^k*(2^p)^k*(k+1)) ((2^p)^k)) P
  let Ai := extract N w p k (ladder N w (k*2^k*2^k) ((2^p)^k)) P
  let Q := ladder N w k (2^k)
  have df (j : ℕ) (hj : j < N) : digit (2^w) Di j < 2^p := by
    unfold Di P w
    rw [chosenDigit kp tw ds fl hj]
    exact Nat.mod_lt _ bp
  have af (j : ℕ) (hj : j < N) : digit (2^w) Ai j < 2^p := by
    unfold Ai P w
    rw [chosenDigit kp tw as' fl hj]
    exact Nat.mod_lt _ bp
  have qf (j : ℕ) (hj : j < N) : digit (2^w) Q j < 2^k := by
    unfold Q w
    rw [ladder_spec kp rp hw fr hj]
    exact Nat.mod_lt _ rp
  have prod (j : ℕ) (hj : j < N) (l : ℕ) (hl : l < N) :
      digit (2^w) Di j * digit (2^w) Q l ≤ (2^p)*2^k :=
    Nat.mul_le_mul (df j hj).le (qf l hl).le
  have fit (j : ℕ) (hj : j < N) (l : ℕ) (hl : l < N) :
      digit (2^w) Di j * digit (2^w) Q l < 2^w :=
    ((prod j hj l hl).trans_lt (Nat.lt_add_of_pos_right bp)).trans_le fu
  have sm (j : ℕ) (hj : j < N) :
      digit (2^w) (pmul' N w Di Q) j + digit (2^w) Ai j < 2^w := by
    rw [pmul_spec' hw fit j hj]
    exact (Nat.add_lt_add_of_le_of_lt (prod j hj j hj) (af j hj)).trans_le fu
  dsimp only [hit]
  rw [matchesMask_spec hw lt sm,pmul_spec' hw fit _ lt]
  dsimp only [Di,Ai,P,Q,w,N]
  rw [ladder_spec Nat.one_pos kp hw fk lt,ladder_spec hs (Nat.succ_pos k) hw fs lt,
    chosenDigit kp tw ds fl lt,ladder_spec kp rp hw fr lt,
    chosenDigit kp tw as' fl lt,ladder_spec xs rp hw fr lt,ei,eh,ed,eq,ea,ex]
  rfl

#print axioms hit_spec
end E1189.Packed.Fixed
