import OMAReductions.R_Erdos291_erdos_291_variants_shiu_heuristic_asymptotic_R1_H2_R1

-- Step Erdos291.erdos_291.variants.shiu_heuristic_asymptotic.R1.H2.R1.H3: hypothesis H3 of reduction Erdos291.erdos_291.variants.shiu_heuristic_asymptotic.R1.H2.R1
-- Credit: @harry-bob
-- H3 := ∀ n p : ℕ, p.Prime → p ≤ n → n < 2 * p →     ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n), (n / p ^ Nat.log p n).factorial / i

theorem OMA.solution : OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_asymptotic_R1_H2_R1.H3 := by
  intro n p hp hpn hn2
  have hp2 : 2 ≤ p := hp.two_le
  have hlog : Nat.log p n = 1 := by
    rw [Nat.log_eq_one_iff']
    refine ⟨hpn, ?_⟩
    nlinarith
  have h1 : 1 ≤ n / p := (Nat.one_le_div_iff hp.pos).mpr hpn
  have h2 : n / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith)
  have hdiv : n / p = 1 := by omega
  rw [hlog, pow_one, hdiv]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.factorial_one, Nat.div_one]
  intro h
  exact hp.one_lt.ne' (Nat.dvd_one.mp h)
