import DiamBase

namespace E552.Batch
open E552.Defect E552.Diam

/-- Total defect overlap across ordered, distinct pairs in a sample. -/
def cost (N : Nat) (G : Rows) (X : List Nat) :=
  S X (fun i => S X (fun j => if i=j then 0 else overlap N G i j))

end E552.Batch
