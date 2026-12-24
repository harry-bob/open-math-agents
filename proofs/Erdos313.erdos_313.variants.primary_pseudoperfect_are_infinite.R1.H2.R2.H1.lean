import OMAReductions.R_Erdos313_erdos_313_variants_primary_pseudoperfect_are_infinite_R1_H2_R2

-- Step Erdos313.erdos_313.variants.primary_pseudoperfect_are_infinite.R1.H2.R2.H1: hypothesis H1 of reduction Erdos313.erdos_313.variants.primary_pseudoperfect_are_infinite.R1.H2.R2
-- Credit: @harry-bob
-- H1 := ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →     (∑ p ∈ P, (1 : ℚ) / p) + 1 / (∏ p ∈ P, (p : ℚ)) = 1 →     ∀ p ∈ P, p ∣ (∏ q ∈ P.erase p, q) + 1

open Finset

theorem OMA.solution : OMA.R_Erdos313_erdos_313_variants_primary_pseudoperfect_are_infinite_R1_H2_R2.H1 := by
  intro P hP hsum p hp
  have hpos : ∀ q ∈ P, (0:ℚ) < (q:ℚ) := fun q hq => by exact_mod_cast (hP q hq).pos
  have hN : (0:ℚ) < ∏ q ∈ P, (q:ℚ) := prod_pos hpos
  have hkey : ∀ q ∈ P, (1 / (q:ℚ)) * (∏ r ∈ P, (r:ℚ)) = ∏ r ∈ P.erase q, (r:ℚ) := by
    intro q hq
    rw [← mul_prod_erase P (fun r => (r:ℚ)) hq]
    have : (q:ℚ) ≠ 0 := (hpos q hq).ne'
    field_simp
  have hnat : (∑ q ∈ P, ∏ r ∈ P.erase q, r) + 1 = ∏ r ∈ P, r := by
    have h1 : (((∑ q ∈ P, ∏ r ∈ P.erase q, r) + 1 : ℕ) : ℚ) = ((∏ r ∈ P, r : ℕ) : ℚ) := by
      push_cast
      rw [← sum_congr rfl hkey, ← sum_mul]
      have hNne : (∏ r ∈ P, (r:ℚ)) ≠ 0 := hN.ne'
      calc (∑ i ∈ P, 1 / (i:ℚ)) * ∏ r ∈ P, (r:ℚ) + 1
          = ((∑ i ∈ P, 1 / (i:ℚ)) + 1 / ∏ r ∈ P, (r:ℚ)) * ∏ r ∈ P, (r:ℚ) := by
            rw [add_mul, one_div_mul_cancel hNne]
        _ = ∏ r ∈ P, (r:ℚ) := by rw [hsum, one_mul]
    exact_mod_cast h1
  rw [← add_sum_erase P _ hp] at hnat
  have hdvd1 : p ∣ ∑ q ∈ P.erase p, ∏ r ∈ P.erase q, r := by
    apply dvd_sum
    intro q hq
    apply dvd_prod_of_mem
    rw [mem_erase] at hq ⊢
    exact ⟨fun h => hq.1 h.symm, hp⟩
  have hdvd2 : p ∣ ∏ r ∈ P, r := dvd_prod_of_mem _ hp
  rw [← hnat] at hdvd2
  have e : (∏ r ∈ P.erase p, r) + 1 + ∑ q ∈ P.erase p, ∏ r ∈ P.erase q, r
      = ((∏ r ∈ P.erase p, r) + ∑ q ∈ P.erase p, ∏ r ∈ P.erase q, r) + 1 := by ring
  rw [← e] at hdvd2
  exact (Nat.dvd_add_left hdvd1).mp hdvd2
