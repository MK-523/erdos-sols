import Net11Gap

namespace E552.Network
open E552.Defect
variable {N x i : Nat} {G H : Rows} {f : Nat → Nat}

/-- A bijection on the represented vertices preserving and reflecting
    adjacency. No restriction outside the vertex range. -/
def Iso (N : Nat) (G H : Rows) (f : Nat → Nat) : Prop :=
  (∀ x, x<N → f x<N) ∧
  (∀ x, x<N → ∀ y, y<N → f x=f y → x=y) ∧
  (∀ y, y<N → ∃ x, x<N ∧ f x=y) ∧
  (∀ x, x<N → ∀ y, y<N → (y ∈ G x ↔ f y ∈ H (f x)))

private theorem map_rows (sg : Simple N G) (sh : Simple N H) (iso : Iso N G H f)
    (xb : x<N) : ((G x).map f).Perm (H (f x)) := by
  obtain ⟨bd,inj,sur,adj⟩ := iso
  have nd : ((G x).map f).Nodup :=
    List.pairwise_map.mpr ((sg.nodup x xb).imp_of_mem fun {a b} ha hb ne ef =>
      ne (inj a (sg.bound x xb a ha) b (sg.bound x xb b hb) ef))
  refine (List.perm_ext_iff_of_nodup nd (sh.nodup _ (bd x xb))).mpr ?_
  intro y
  rw [List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (adj x xb a (sg.bound x xb a ha)).mp ha
  · intro hy
    obtain ⟨a,ab,rfl⟩ := sur y (sh.bound _ (bd x xb) _ hy)
    exact ⟨a,(adj x xb a ab).mpr hy,rfl⟩

private theorem map_sum (sg : Simple N G) (sh : Simple N H) (iso : Iso N G H f)
    (xb : x<N) (g : Nat → Nat) : S (G x) (fun a => g (f a)) = S (H (f x)) g := by
  have h := ((map_rows sg sh iso xb).map g).sum_nat
  simpa only [S,List.map_map,Function.comp_def] using h

theorem iso_hits (sg : Simple N G) (sh : Simple N H) (iso : Iso N G H f)
    (xb : x<N) (ib : i<N) : hits G (G x) i = hits H (H (f x)) (f i) := by
  rw [hits_eq,hits_eq,← map_sum sg sh iso xb]
  refine S_eq fun a ha => ?_
  simp only [iso.2.2.2 i ib a (sg.bound x xb a ha)]

theorem iso_walks3 (sg : Simple N G) (sh : Simple N H) (iso : Iso N G H f)
    (xb : x<N) (ib : i<N) : walks3 G x i = walks3 H (f x) (f i) := by
  rw [walks3,walks3,← map_sum sg sh iso ib]
  exact S_eq fun a ha => iso_hits sg sh iso xb (sg.bound i ib a ha)

theorem iso_few (sg : Simple N G) (sh : Simple N H) (iso : Iso N G H f)
    (xb : x<N) (t : Nat) :
    ((fewWalks N t G x).map f).Perm (fewWalks N t H (f x)) := by
  have n : (fewWalks N t G x).Nodup := List.filter_sublist.nodup List.nodup_range
  have nd : ((fewWalks N t G x).map f).Nodup :=
    List.pairwise_map.mpr (n.imp_of_mem fun {a b} ha hb ne ef =>
      ne (iso.2.1 a (mem_fewWalks.mp ha).1 b (mem_fewWalks.mp hb).1 ef))
  have m : (fewWalks N t H (f x)).Nodup := List.filter_sublist.nodup List.nodup_range
  refine (List.perm_ext_iff_of_nodup nd m).mpr ?_
  intro y
  rw [List.mem_map,mem_fewWalks]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨ab,low⟩ := mem_fewWalks.mp ha
    rw [← iso_walks3 sg sh iso xb ab]
    exact ⟨iso.1 a ab,low⟩
  · rintro ⟨yb,low⟩
    obtain ⟨a,ab,rfl⟩ := iso.2.2.1 y yb
    rw [← iso_walks3 sg sh iso xb ab] at low
    exact ⟨a,mem_fewWalks.mpr ⟨ab,low⟩,rfl⟩

theorem iso_score (sg : Simple N G) (sh : Simple N H) (iso : Iso N G H f)
    {x : Nat} (xb : x<N) :
    (fewWalks N 0 G x).length = (fewWalks N 0 H (f x)).length := by
  simpa only [List.length_map] using (iso_few sg sh iso xb 0).length_eq

end E552.Network
#print axioms E552.Network.iso_walks3
#print axioms E552.Network.iso_few
#print axioms E552.Network.iso_score
