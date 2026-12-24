import OMAReductions.R_oeis_a083863_R1_H1_R1_H1_R1

-- Step oeis-a083863.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a083863.R1.H1.R1.H1.R1
-- Credit: @harry-bob
-- H1 := ∀ K t : ℕ, t % 3 = 2 →   ∃ k : ℕ, ∃ m : ℤ, OMA.S_oeis_a083863.b (4 + 3 ^ K * t) k = (m : ℚ)

open OMA.S_oeis_a083863

theorem a083863_shift (n n' : ℕ) (h : b n 1 = b n' 0) : ∀ j : ℕ, b n (j + 1) = b n' j := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih =>
    show b n (j + 1) * (Int.floor (b n (j + 1)) : ℚ) = b n' j * (Int.floor (b n' j) : ℚ)
    rw [ih]

theorem a083863_step (K t : ℕ) :
    b (4 + 3 ^ (K + 1) * t) 1 = b (4 + 3 ^ K * (7 * t + 3 ^ (K + 1) * t ^ 2)) 0 := by
  have hfl : Int.floor (b (4 + 3 ^ (K + 1) * t) 0) = 1 + 3 ^ K * (t : ℤ) := by
    rw [Int.floor_eq_iff]
    show ((1 + 3 ^ K * (t : ℤ) : ℤ) : ℚ) ≤ ((4 + 3 ^ (K + 1) * t : ℕ) : ℚ) / 3 ∧
      ((4 + 3 ^ (K + 1) * t : ℕ) : ℚ) / 3 < ((1 + 3 ^ K * (t : ℤ) : ℤ) : ℚ) + 1
    push_cast
    rw [pow_succ]
    have h3 : (0 : ℚ) ≤ 3 ^ K * t := by positivity
    constructor
    · rw [le_div_iff₀ (by norm_num)]
      nlinarith
    · rw [div_lt_iff₀ (by norm_num)]
      nlinarith
  show b (4 + 3 ^ (K + 1) * t) 0 * (Int.floor (b (4 + 3 ^ (K + 1) * t) 0) : ℚ) =
    ((4 + 3 ^ K * (7 * t + 3 ^ (K + 1) * t ^ 2) : ℕ) : ℚ) / 3
  rw [hfl]
  show ((4 + 3 ^ (K + 1) * t : ℕ) : ℚ) / 3 * (((1 + 3 ^ K * (t : ℤ) : ℤ)) : ℚ) =
    ((4 + 3 ^ K * (7 * t + 3 ^ (K + 1) * t ^ 2) : ℕ) : ℚ) / 3
  push_cast
  ring

theorem a083863_mod (K t : ℕ) (ht : t % 3 = 2) : (7 * t + 3 ^ (K + 1) * t ^ 2) % 3 = 2 := by
  have e : 7 * t + 3 ^ (K + 1) * t ^ 2 = 7 * t + 3 * (3 ^ K * t ^ 2) := by ring
  rw [e]
  generalize 3 ^ K * t ^ 2 = Y
  omega

theorem OMA.solution : OMA.R_oeis_a083863_R1_H1_R1_H1_R1.H1 := by
  intro K
  induction K with
  | zero =>
    intro t ht
    obtain ⟨q, hq⟩ : ∃ q : ℕ, 4 + 3 ^ 0 * t = 3 * q := ⟨(4 + t) / 3, by rw [pow_zero, one_mul]; omega⟩
    refine ⟨0, (q : ℤ), ?_⟩
    show ((4 + 3 ^ 0 * t : ℕ) : ℚ) / 3 = ((q : ℤ) : ℚ)
    rw [hq]
    push_cast
    ring
  | succ K ih =>
    intro t ht
    obtain ⟨k, m, hk⟩ := ih (7 * t + 3 ^ (K + 1) * t ^ 2) (a083863_mod K t ht)
    refine ⟨k + 1, m, ?_⟩
    rw [a083863_shift _ _ (a083863_step K t) k]
    exact hk
