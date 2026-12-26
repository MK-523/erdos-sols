import CollisionCount

/-! Arithmetic certificate for Section 6 of Weighted.md. F x counts terms
at most x*n/243000. d is twice the short-class budget, C i counts the
separated pairs from band i, r bounds the initial loss, and T counts
ordered collisions. The combinatorial inequalities are hypotheses here. -/
namespace Credit357
set_option maxHeartbeats 6400000
set_option maxRecDepth 5000

theorem weighted_certificate {m n d r T : ℤ} (F C : ℕ → ℤ)
    (full : F 243000 = m)
    (base : 3 * (14*F 81000 + 12*(F 121500 - F 81000) +
      2*(F 162000 - F 121500) + 12*(F 243000 - F 162000)) ≤
      13*n + 3*(6*d + 14*r + 18284))
    (missing : 243000*(F 122500 - F 122472) ≤ 28*n + 243000)
    (pos : ∀ i, 0 ≤ C i)
    (budget : 2*d + 4*(C 1 + C 2 + C 3 + C 4 + C 5 + C 6 + C 7 + C 8 + C 9 + C 10 + C 11 + C 12 + C 13) ≤ T)
    (h1 : 243000 * (2*(F 97200 - F 81000) + (F 145800 - F 121500)) ≤
      48600*n + 243000*(C 1 + 79))
    (h2 : 243000 * (2*(F 129600 - F 126000) + (F 194400 - F 189000)) ≤
      10800*n + 243000*(C 2 + 79))
    (h3 : 243000 * (2*(F 162000 - F 129600) + (F 243000 - F 194400)) ≤
      97200*n + 243000*(C 3 + 79))
    (h4 : 243000 * (1*(F 141750 - F 97200) + (F 189000 - F 129600)) ≤
      89100*n + 243000*(C 4 + 79))
    (h5 : 243000 * (1*(F 145800 - F 141750) + (F 194400 - F 189000)) ≤
      8100*n + 243000*(C 5 + 79))
    (h6 : 243000 * (1*(F 129600 - F 121500) + (F 155520 - F 145800)) ≤
      16200*n + 243000*(C 6 + 79))
    (h7 : 243000 * (1*(F 135000 - F 129600) + (F 162000 - F 155520)) ≤
      10800*n + 243000*(C 7 + 79))
    (h8 : 243000 * (1*(F 126000 - F 122500) + (F 144000 - F 140000)) ≤
      7000*n + 243000*(C 8 + 79))
    (h9 : 243000 * (1*(F 127575 - F 126000) + (F 145800 - F 144000)) ≤
      3150*n + 243000*(C 9 + 79))
    (h10 : 243000 * (1*(F 140000 - F 136080) + (F 160000 - F 155520)) ≤
      7840*n + 243000*(C 10 + 79))
    (h11 : 243000 * (1*(F 122472 - F 121500) + (F 136080 - F 135000)) ≤
      1944*n + 243000*(C 11 + 79))
    (h12 : 243000 * (1*(F 129600 - F 127575) + (F 144000 - F 141750)) ≤
      4050*n + 243000*(C 12 + 79))
    (h13 : 243000 * (1*(F 145800 - F 144000) + (F 162000 - F 160000)) ≤
      3600*n + 243000*(C 13 + 79)) :
    3375*(14*m) ≤ 23488*n + 3375*(3*T + 14*r + 20657) := by
  have p1 := pos 1
  have p2 := pos 2
  have p3 := pos 3
  have p4 := pos 4
  have p5 := pos 5
  have p6 := pos 6
  have p7 := pos 7
  have p8 := pos 8
  have p9 := pos 9
  have p10 := pos 10
  have p11 := pos 11
  have p12 := pos 12
  have p13 := pos 13
  have cost : 1*C 1 + 1*C 2 + 2*C 3 + 2*C 4 + 1*C 5 + 6*C 6 + 3*C 7 + 3*C 8 + 1*C 9 + 3*C 10 + 3*C 11 + 1*C 12 + 3*C 13 + 6*d ≤ 3*T := by
    omega
  have s1 := Int.add_le_add h1 h2
  have s2 := Int.add_le_add (Int.add_le_add s1 h3) h3
  have s3 := Int.add_le_add (Int.add_le_add s2 h4) h4
  have s4 := Int.add_le_add s3 h5
  have s5 := Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add
    (Int.add_le_add s4 h6) h6) h6) h6) h6) h6
  have s6 := Int.add_le_add (Int.add_le_add (Int.add_le_add s5 h7) h7) h7
  have s7 := Int.add_le_add (Int.add_le_add (Int.add_le_add s6 h8) h8) h8
  have s8 := Int.add_le_add s7 h9
  have s9 := Int.add_le_add (Int.add_le_add (Int.add_le_add s8 h10) h10) h10
  have s10 := Int.add_le_add (Int.add_le_add (Int.add_le_add s9 h11) h11) h11
  have s11 := Int.add_le_add s10 h12
  have total := Int.add_le_add (Int.add_le_add (Int.add_le_add s11 h13) h13) h13
  clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  omega

theorem weighted_half {m n r T : ℤ}
    (bound : 3375*(14*m) ≤ 23488*n + 3375*(3*T + 14*r + 20657))
    (large : 46976*n + 3375*(28*r + 41317) < 84375*m) :
    m+1 < 2*T := by omega

#print axioms weighted_certificate
#print axioms weighted_half
end Credit357
