import OMAReductions.R_Erdos28_erdos_28_R2_H1_R2

-- Step Erdos28.erdos_28.R2.H1.R2.H1: hypothesis H1 of reduction Erdos28.erdos_28.R2.H1.R2
-- Credit: @harry-bob
-- H1 := ∀ (S : Finset ℕ) (N : ℕ), S ⊆ Finset.Iic N →     2 * (∑ n ∈ range (N + 1), if Odd n then sumRep (S : Set ℕ) n else 0) ≤ S.card ^ 2

-- The merged reduction module already proves this exact proposition as `odd_mass`
-- (evaluate the square of the generating polynomial of S at 1 and at -1).

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R2_H1_R2.H1 :=
  OMA.R_Erdos28_erdos_28_R2_H1_R2.odd_mass
