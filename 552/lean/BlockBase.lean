import DiamBase

namespace E552.Block
open E552.Defect E552.Diam

/-- Capped defect overlap for ordered pairs of distinct entries. -/
def cost (N : Nat) (G : Rows) (c : Nat) (L : List Nat) :=
  S L (fun i => S L (fun j => if i=j then 0 else min c (overlap N G i j)))

end E552.Block
