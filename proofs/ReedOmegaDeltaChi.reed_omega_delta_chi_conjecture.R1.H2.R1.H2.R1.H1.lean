import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1_H2_R1

-- Step ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1.H2.R1.H2.R1
-- Credit: @harry-bob
-- H1 := ∀ {V : Type} (G : SimpleGraph V) (ω d : ℕ), G.ecliqueNum = ω → G.emaxDegree = d → ω < d → ω = 0 →     G.Colorable ((ω + d + 2) / 2)

/-- A graph whose clique number is zero has no vertices: every singleton is a clique of size one. -/
theorem isEmpty_of_ecliqueNum_eq_zero {V : Type} (G : SimpleGraph V) (h : G.ecliqueNum = 0) :
    IsEmpty V := by
  refine ⟨fun v => ?_⟩
  have h1 : ((({v} : Finset V).card : ℕ) : ℕ∞) ≤ G.ecliqueNum := by
    unfold SimpleGraph.ecliqueNum
    exact le_iSup₂_of_le ({v} : Finset V) (by simp) le_rfl
  rw [h] at h1
  simp at h1

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro V G ω d hω _ _ h0
  subst h0
  have : IsEmpty V := isEmpty_of_ecliqueNum_eq_zero G (by simpa using hω)
  exact SimpleGraph.Colorable.of_isEmpty _
