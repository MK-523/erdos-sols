import Erdos778.Guard
import Erdos778.FastPerm

/-! # A compact certificate for the four openings of K10

The data are untrusted. Links specify a legal blue reply, a vertex
permutation and a destination. Each destination is another Alice-turn
position or a blue four-clique with a verified defense. -/
namespace Erdos778.Bits
open Finset

@[inline] def digit (a : ByteArray) (i : ℕ) : ℕ := (a[i]?.getD 0).toNat - 48

def read (a : ByteArray) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => digit a i ||| (read a (i+1) k <<< 6)

def count (a : ByteArray) := read a 8 5
def start (k : ℕ) := 13+156*k
def reds (a : ByteArray) (k : ℕ) := read a (start k) 8
def blues (a : ByteArray) (k : ℕ) := read a (start k+8) 8
def jump (a : ByteArray) (k : ℕ) := 13+156*count a + read a (start k+16) 5

def atRow (a : ByteArray) (k r b : ℕ) : Bool :=
  decide (k < count a) && decide (reds a k = r) && decide (blues a k = b)

def finish (r b j : ℕ) : Bool := hasFour b j && guard5 23 r b

def follow (a : ByteArray) (j p r b : ℕ) : Bool :=
  validPerm p &&
    let rr := relabel p r
    let bb := relabel p b
    if j < 2^29 then atRow a j rr bb
    else finish rr bb (j - 2^29)

def answer (a : ByteArray) (pos aux r b : ℕ) : Bool :=
  let x := digit a pos
  free r b x &&
    let h := read a (pos+1) 2
    let c := claim b x
    if h < 210 then finish r c h
    else
      let off := aux+12*(h-210)
      follow a (read a off 5) (read a (off+5) 7) r c

def verifyRow (a : ByteArray) (k : ℕ) : Bool :=
  let r := reds a k
  let b := blues a k
  let base := start k+21
  let aux := jump a k
  decide (r &&& b = 0) && alive r b &&
    positions.all (fun i => !free r b i || answer a (base+3*i) aux (claim r i) b)

def verifyOpening (a : ByteArray) (r b : ℕ) : Bool :=
  let x := digit a 0
  free r b x && validPerm (read a 1 7) &&
    atRow a 0 (relabel (read a 1 7) r) (relabel (read a 1 7) (claim b x)) &&
    (List.range (count a)).all (verifyRow a)

def size (r b : ℕ) := (remaining (decode r) (decode b)).card

theorem size_perm (p r b : ℕ) (hp : validPerm p = true) :
    size (relabel p r) (relabel p b) = size r b := by
  obtain ⟨π,hπ⟩ := relabel_spec p hp
  rw [size,hπ,hπ,remaining_perm,permute,card_image_of_injective _ (Sym2.map.injective π.injective)]
  rfl

theorem perm_legal {p r b : ℕ} (hp : validPerm p = true)
    (hd : Disjoint (decode r) (decode b)) :
    Disjoint (decode (relabel p r)) (decode (relabel p b)) := by
  obtain ⟨π,hπ⟩ := relabel_spec p hp
  rw [hπ,hπ,permute,permute]
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,h⟩ := mem_image.mp hw
  have := Sym2.map.injective π.injective h
  subst y
  exact disjoint_left.mp hd hx hy

theorem done_proof {r b j : ℕ} (hd : Disjoint (decode r) (decode b))
    (h : finish r b j = true) : Defend (decode r) (decode b) false := by
  rw [finish,Bool.and_eq_true] at h
  obtain ⟨g,q⟩ := h
  exact guard5_sound hd (hasFour_sound g) q

def Below (a : ByteArray) (m : ℕ) : Prop :=
  ∀ j r b, atRow a j r b = true → size r b < m → Defend (decode r) (decode b) false

theorem follow_proof {a : ByteArray} {j p r b m : ℕ} (ih : Below a m)
    (hd : Disjoint (decode r) (decode b)) (sm : size r b < m)
    (h : follow a j p r b = true) : Defend (decode r) (decode b) false := by
  unfold follow at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hp,hh⟩ := h
  obtain ⟨π,hπ⟩ := relabel_spec p hp
  apply defend_perm π
  rw [←hπ,←hπ]
  dsimp only at hh
  split at hh
  · exact ih _ _ _ hh (by rwa [size_perm _ _ _ hp])
  · exact done_proof (perm_legal hp hd) hh

theorem answer_proof {a : ByteArray} {pos aux r b m : ℕ} (ih : Below a m)
    (hd : Disjoint (decode r) (decode b)) (sm : size r b < m)
    (h : answer a pos aux r b = true) : Defend (decode r) (decode b) true := by
  unfold answer at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hx,hh⟩ := h
  apply blue_one hx
  have g := blue_apart hd hx
  split at hh
  · exact done_proof g hh
  · refine follow_proof ih g ?_ hh
    unfold size at sm ⊢
    rw [decode_claim _ (free_iff.mp hx).1,after_blue,card_erase_of_mem (free_iff.mp hx).2]
    omega

theorem rows_proof {a : ByteArray} (h : ∀ j < count a, verifyRow a j = true)
    (j r b : ℕ) (hj : atRow a j r b = true) : Defend (decode r) (decode b) false := by
  generalize hm : size r b = m
  induction m using Nat.strongRecOn generalizing j r b with
  | ind m ih =>
    have low : Below a m := fun j r b g hlt => ih _ hlt j r b g rfl
    simp only [atRow,Bool.and_eq_true,decide_eq_true_eq] at hj
    obtain ⟨⟨lt,rfl⟩,rfl⟩ := hj
    have v := h j lt
    simp only [verifyRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true] at v
    obtain ⟨⟨dis,live⟩,ok⟩ := v
    apply red_all (alive_sound live)
    intro i hi
    obtain ⟨hlt,mem⟩ := free_iff.mp hi
    rcases ok i (List.mem_range.mpr hlt) with no | yes
    · simp [hi] at no
    apply answer_proof low (red_apart (apart_of_test dis) hi) _ yes
    unfold size at hm ⊢
    rw [decode_claim _ hlt,after_red,card_erase_of_mem mem]
    have := card_pos.mpr (show (remaining (decode (reds a j)) (decode (blues a j))).Nonempty
      from ⟨cell i,mem⟩)
    omega

theorem opening_sound {a : ByteArray} {r b : ℕ} (h : verifyOpening a r b = true) :
    Defend (decode r) (decode b) true := by
  simp only [verifyOpening,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨hx,hp⟩,hr⟩,ok⟩ := h
  apply blue_one hx
  obtain ⟨π,hπ⟩ := relabel_spec _ hp
  apply defend_perm π
  rw [←hπ,←hπ]
  exact rows_proof ok _ _ _ hr

end Erdos778.Bits

