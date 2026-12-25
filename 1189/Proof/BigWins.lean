import HighLow

/-! Covering witnesses of sizes 24 and 25. The seven 7-multiples
together cover the progressions 29 modulo 120 and 23 modulo 120,
respectively. All 5040 residues are checked by the kernel. -/
namespace E1189
open HighLow

set_option maxRecDepth 80000
set_option maxHeartbeats 60000000

def bigWitness24 : Assignment := [
  (3,0), (4,0), (5,0), (7,1), (8,1), (9,1), (10,1), (12,2),
  (14,9), (15,7), (16,2), (18,13), (20,3), (21,17), (24,22), (28,25),
  (30,17), (35,19), (40,13), (42,41), (45,34), (48,10), (56,21), (60,59)]

theorem bigwin24 : Covers {3,4,5,7,8,9,10,12,14,15,16,18,20,21,24,28,30,35,40,42,45,48,56,60} := by
  exact mono (by decide +kernel : mods bigWitness24 ⊆ _) (cert (L := 5040) (by decide +kernel))

def bigWitness25 : Assignment := [
  (4,0), (5,0), (6,3), (7,2), (8,2), (9,1), (10,1), (12,2),
  (14,3), (15,2), (16,6), (18,13), (20,13), (21,11), (24,6), (28,19),
  (30,29), (35,13), (36,7), (40,3), (42,35), (45,7), (48,46), (56,15),
  (60,49)]

theorem bigwin25 : Covers {4,5,6,7,8,9,10,12,14,15,16,18,20,21,24,28,30,35,36,40,42,45,48,56,60} := by
  exact mono (by decide +kernel : mods bigWitness25 ⊆ _) (cert (L := 5040) (by decide +kernel))

#print axioms bigwin24
#print axioms bigwin25
end E1189
