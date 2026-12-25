import Upper
import HighLow

/-! Five explicit coverings. Each list records (modulus, residue).
The kernel verifies divisibility, uniqueness and every residue in the period. -/
namespace E1189.FiveWays
open E1189.HighLow

set_option maxRecDepth 80000
set_option maxHeartbeats 60000000

def witness19 : Assignment := [
  (2,1), (3,1), (5,0), (7,0), (10,6), (12,2), (14,8), (15,12),
  (16,4), (20,18), (21,9), (24,8), (28,24), (30,24), (35,18), (40,8),
  (42,12), (48,44), (56,20)]

theorem win19 : Covers {2,3,5,7,10,12,14,15,16,20,21,24,28,30,35,40,42,48,56} := by
  exact mono (by decide +kernel : mods witness19 ⊆ _) (cert (L := 1680) (by decide +kernel))

def witness20 : Assignment := [
  (3,1), (4,1), (5,0), (6,2), (7,0), (10,6), (12,3), (14,8),
  (15,12), (16,7), (20,18), (21,9), (24,11), (28,24), (30,24), (35,18),
  (40,8), (42,12), (48,47), (56,20)]

theorem win20 : Covers {3,4,5,6,7,10,12,14,15,16,20,21,24,28,30,35,40,42,48,56} := by
  exact mono (by decide +kernel : mods witness20 ⊆ _) (cert (L := 1680) (by decide +kernel))

def witness21 : Assignment := [
  (2,1), (3,1), (5,0), (7,0), (9,2), (10,6), (14,8), (15,12),
  (16,4), (18,14), (20,18), (21,9), (24,8), (28,24), (30,24), (35,18),
  (36,26), (40,8), (42,12), (48,44), (56,20)]

theorem win21 : Covers {2,3,5,7,9,10,14,15,16,18,20,21,24,28,30,35,36,40,42,48,56} := by
  exact mono (by decide +kernel : mods witness21 ⊆ _) (cert (L := 5040) (by decide +kernel))

def witness22 : Assignment := [
  (3,1), (4,1), (5,0), (6,2), (7,0), (9,3), (10,6), (14,8),
  (15,12), (16,7), (18,15), (20,18), (21,9), (24,11), (28,24), (30,24),
  (35,18), (36,27), (40,8), (42,12), (48,47), (56,20)]

theorem win22 : Covers {3,4,5,6,7,9,10,14,15,16,18,20,21,24,28,30,35,36,40,42,48,56} := by
  exact mono (by decide +kernel : mods witness22 ⊆ _) (cert (L := 5040) (by decide +kernel))

def witness23 : Assignment := [
  (3,1), (4,1), (5,0), (7,0), (8,3), (9,8), (10,6), (12,2),
  (14,8), (15,12), (16,7), (18,2), (20,18), (21,9), (24,15), (28,24),
  (30,24), (35,18), (36,32), (40,8), (42,12), (48,47), (56,20)]

theorem win23 : Covers {3,4,5,7,8,9,10,12,14,15,16,18,20,21,24,28,30,35,36,40,42,48,56} := by
  exact mono (by decide +kernel : mods witness23 ⊆ _) (cert (L := 5040) (by decide +kernel))

#print axioms win19
#print axioms win20
#print axioms win21
#print axioms win22
#print axioms win23
end E1189.FiveWays
