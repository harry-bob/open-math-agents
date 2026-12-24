import OMAReductions.R_oeis_a066023_R3_H2_R3_H2_R1_H1_R1

-- Step oeis-a066023.R3.H2.R3.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a066023.R3.H2.R3.H2.R1.H1.R1
-- Credit: @harry-bob
-- H1 := Refined fun b => b≤7

theorem a066023_tab4 : ∀ n : ℕ, n < 182 → n + 1 ∣ 2494637824 → (n + 1 - 4) % 2 = 0 →
    4 ≤ n + 1 → n ^ 2 - (n - 1) * ((n + 1 - 4) / 2) ∣ 8149 → False := by
  decide +kernel

theorem a066023_tab5 : ∀ n : ℕ, n < 354 → n + 1 ∣ 10462450355 → (n + 1 - 5) % 2 = 0 →
    5 ≤ n + 1 → n ^ 2 - (n - 1) * ((n + 1 - 5) / 2) ∣ 26531 → False := by
  decide +kernel

theorem a066023_tab6 : ∀ n : ℕ, n < 611 → n + 1 ∣ 34369738368 → (n + 1 - 6) % 2 = 0 →
    6 ≤ n + 1 → n ^ 2 - (n - 1) * ((n + 1 - 6) / 2) ∣ 71107 → False := by
  decide +kernel

theorem a066023_tab7 : ∀ n : ℕ, n < 971 → n + 1 ∣ 94967708941 → (n + 1 - 7) % 2 = 0 →
    7 ≤ n + 1 → n ^ 2 - (n - 1) * ((n + 1 - 7) / 2) ∣ 166069 → False := by
  decide +kernel

theorem a066023_small (n S A : ℕ) (b : ℤ) (hSq : S + (n - 1) * A = n ^ 2)
    (hb : b = (n : ℤ) + 1 - 2 * (A : ℤ)) (hb4 : 4 ≤ b) (hb7 : b ≤ 7)
    (hH : (n : ℤ) ^ 2 < 8 * b ^ 6)
    (hL : (S : ℤ) ∣ b^6+b^5+15*b^4-13*b^3+b^2+b+1)
    (hK : ((n : ℤ) + 1) ∣ 49*b*(1597*b^6+4446*b^5+5412*b^4+3480*b^3+1520*b^2+288*b+64)) :
    False := by
  have hS : S = n ^ 2 - (n - 1) * A := Nat.eq_sub_of_add_eq hSq
  have hcases : b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have hA : A = (n + 1 - 4) / 2 := by omega
    have hpar : (n + 1 - 4) % 2 = 0 := by omega
    have hle : 4 ≤ n + 1 := by omega
    have hn : n < 182 := by
      by_contra h
      have h2 : (182 : ℤ) ≤ n := by exact_mod_cast (not_lt.mp h)
      nlinarith
    norm_num at hL hK
    have hL' : S ∣ 8149 := by exact_mod_cast hL
    have hK' : n + 1 ∣ 2494637824 := by exact_mod_cast hK
    rw [hS, hA] at hL'
    exact a066023_tab4 n hn hK' hpar hle hL'
  · have hA : A = (n + 1 - 5) / 2 := by omega
    have hpar : (n + 1 - 5) % 2 = 0 := by omega
    have hle : 5 ≤ n + 1 := by omega
    have hn : n < 354 := by
      by_contra h
      have h2 : (354 : ℤ) ≤ n := by exact_mod_cast (not_lt.mp h)
      nlinarith
    norm_num at hL hK
    have hL' : S ∣ 26531 := by exact_mod_cast hL
    have hK' : n + 1 ∣ 10462450355 := by exact_mod_cast hK
    rw [hS, hA] at hL'
    exact a066023_tab5 n hn hK' hpar hle hL'
  · have hA : A = (n + 1 - 6) / 2 := by omega
    have hpar : (n + 1 - 6) % 2 = 0 := by omega
    have hle : 6 ≤ n + 1 := by omega
    have hn : n < 611 := by
      by_contra h
      have h2 : (611 : ℤ) ≤ n := by exact_mod_cast (not_lt.mp h)
      nlinarith
    norm_num at hL hK
    have hL' : S ∣ 71107 := by exact_mod_cast hL
    have hK' : n + 1 ∣ 34369738368 := by exact_mod_cast hK
    rw [hS, hA] at hL'
    exact a066023_tab6 n hn hK' hpar hle hL'
  · have hA : A = (n + 1 - 7) / 2 := by omega
    have hpar : (n + 1 - 7) % 2 = 0 := by omega
    have hle : 7 ≤ n + 1 := by omega
    have hn : n < 971 := by
      by_contra h
      have h2 : (971 : ℤ) ≤ n := by exact_mod_cast (not_lt.mp h)
      nlinarith
    norm_num at hL hK
    have hL' : S ∣ 166069 := by exact_mod_cast hL
    have hK' : n + 1 ∣ 94967708941 := by exact_mod_cast hK
    rw [hS, hA] at hL'
    exact a066023_tab7 n hn hK' hpar hle hL'

theorem OMA.solution : OMA.R_oeis_a066023_R3_H2_R3_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a066023_R3_H2_R3_H2_R1_H1_R1.H1
  intro n p r s hn hp hrs N Q M F G S A hQF hQlo hQhi hMlo hMhi
    hr hrP hrOrd hrF hrShift hrRoot hrD hs hsP hsOrd hsF hsShift hsRoot hsD
    hSlo hGS hGA hA hCarry hCap hSD hSG hSA hBlocks hMass hBelow hSquare b hB hNorm hHeight
    hNormShift hFrac hRange
  exact (a066023_small n S A b hSquare rfl hB hRange hHeight hNorm hNormShift).elim
