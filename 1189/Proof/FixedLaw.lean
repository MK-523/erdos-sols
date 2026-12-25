import FixedTests
import FixedIndex
import FixedExtract
import PackedLaneField

/-! Range and injectivity constraints for the proposed list of moduli. -/
namespace E1189.Packed.Fixed
set_option maxHeartbeats 2400000

def law (p k : ℕ) : ℕ :=
  let B := 2^p
  let L := B^k
  let N := total B k
  let w := width p k
  let s := k*2^k*2^k*L
  let I := ladder N w 1 k
  let H := ladder N w s (k+1)
  let M := ladder N w (s*(k+1)) L
  let Z := ladder N w (s*(k+1)*L) B
  let Pi' := ladderPow N w 1 k B
  let Ph := ladderPow N w s (k+1) B
  let Di := extract N w p k M Pi'
  let Dh := extract N w p (k+1) M Ph
  legality N w p I H Di Dh Z

theorem law_spec {p k z D h a x q i : ℕ}
    (hk : 5 ≤ k) (hz : z < 2^p) (hD : D < (2^p)^k) (hh : h < k+1)
    (ha : a < (2^p)^k) (hx : x < 2^k) (hq : q < 2^k) (hi : i < k) :
    (law p k).testBit (edge (width p k) (address (2^p) k z D h a x q i)) = true ↔
      Legal (2^p) z D h i := by
  let B := 2^p
  let L := B^k
  let N := total B k
  let w := width p k
  let s := k*2^k*2^k*L
  let I := ladder N w 1 k
  let H := ladder N w s (k+1)
  let M := ladder N w (s*(k+1)) L
  let Z := ladder N w (s*(k+1)*L) B
  let Pi' := ladderPow N w 1 k B
  let Ph := ladderPow N w s (k+1) B
  let Di := extract N w p k M Pi'
  let Dh := extract N w p (k+1) M Ph
  let t := address B k z D h a x q i
  have ht : t < N := address_lt hz hD hh ha hx hq hi
  obtain ⟨fi,_,_,_,fh,fD,fz⟩ := fields hz hD hh ha hx hq hi
  obtain ⟨wp,wp',wh,wi,fk,fk',_,fB,fL,fL',_⟩ := fits (p:=p) hk
  have kp : 0 < k := by omega
  have bp := Nat.two_pow_pos p
  have lp : 0 < L := Nat.pow_pos bp
  have rp := Nat.two_pow_pos k
  have sp : 0 < s := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos kp rp) rp) lp
  have dp := Nat.mul_pos sp (Nat.succ_pos k)
  have zp := Nat.mul_pos dp lp
  have md (j : ℕ) (hj : j < N) : digit (2^w) M j < L := by
    rw [show digit (2^w) M j = _ from ladder_spec dp lp wp fL hj]
    exact Nat.mod_lt _ lp
  have mz (j : ℕ) (hj : j < N) : digit (2^w) Z j < B := by
    rw [show digit (2^w) Z j = _ from ladder_spec zp bp wp fB hj]
    exact Nat.mod_lt _ bp
  have pd (j : ℕ) (hj : j < N) : digit (2^w) Pi' j ≤ B^(k-1) := by
    rw [show digit (2^w) Pi' j = _ from ladderPow_spec Nat.one_pos kp wp bp fL hj]
    exact Nat.pow_le_pow_right bp (Nat.sub_le _ _)
  have ph (j : ℕ) (hj : j < N) : digit (2^w) Ph j ≤ B^(k+1-1) := by
    rw [show digit (2^w) Ph j = _ from ladderPow_spec sp (Nat.succ_pos k) wp bp fL' hj]
    exact Nat.pow_le_pow_right bp (Nat.sub_le _ _)
  have md' (j : ℕ) (hj : j < N) : digit (2^w) M j < B^(k+1) :=
    (md j hj).trans_le (Nat.pow_le_pow_right bp (Nat.le_succ k))
  have bound (j : ℕ) (hj : j < N) : digit (2^w) Di j < B := by
    have e := ladderPow_spec Nat.one_pos kp wp bp fL hj
    rw [show digit (2^w) Di j = _ from
      extract_spec kp wi md pd hj (Nat.mod_lt (j/1) kp) e]
    exact Nat.mod_lt _ bp
  have MI : digit (2^w) Pi' t = B^(k-1-i) := by
    rw [show digit (2^w) Pi' t = _ from ladderPow_spec Nat.one_pos kp wp bp fL ht]
    exact congrArg (fun j => B^(k-1-j)) fi
  have MH : digit (2^w) Ph t = B^(k+1-1-h) := by
    rw [show digit (2^w) Ph t = _ from ladderPow_spec sp (Nat.succ_pos k) wp bp fL' ht]
    exact congrArg (fun j => B^(k+1-1-j)) fh
  have DI : digit (2^w) Di t = digit B (digit (2^w) M t) i :=
    extract_spec kp wi md pd ht hi MI
  have DH : digit (2^w) Dh t = digit B (digit (2^w) M t) h :=
    extract_spec (Nat.succ_pos k) wh md' ph ht hh MH
  have m : digit (2^w) M t = D := (ladder_spec dp lp wp fL ht).trans fD
  have v : digit (2^w) Z t = z := (ladder_spec zp bp wp fB ht).trans fz
  have r : digit (2^w) I t = i := (ladder_spec Nat.one_pos kp wp fk ht).trans fi
  have u : digit (2^w) H t = h := (ladder_spec sp (Nat.succ_pos k) wp fk' ht).trans fh
  change (legality N w p I H Di Dh Z).testBit (edge w t) = true ↔ _
  rw [legality_spec wp' ht bound mz,DI,DH,m,v,r,u]
  rfl

#print axioms law_spec
end E1189.Packed.Fixed
