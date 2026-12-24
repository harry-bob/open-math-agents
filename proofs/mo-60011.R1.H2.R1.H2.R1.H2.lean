import OMAReductions.R_mo_60011_R1_H2_R1_H2_R1

-- Step mo-60011.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction mo-60011.R1.H2.R1.H2.R1
-- Credit: @harry-bob
-- H2 := ∀ (Q : Type) [Group Q] [DecidableEq Q] (A : Set Q) (K : Finset Q) (d : ℝ), 1 < d →     (∀ F : Finset Q, ↑F ⊆ A → d * F.card ≤ (((F * K).filter (· ∈ A)).card : ℝ)) →     ∃ L : Finset Q, ∀ F : Finset Q, ↑F ⊆ A → 3 * F.card ≤ ((F * L).filter (· ∈ A)).card

open scoped Pointwise Classical

namespace OMA.P_mo_60011_R1_H2_R1_H2_R1_H2

theorem amplify {Q : Type} [Group Q] [DecidableEq Q] (A : Set Q) [DecidablePred (· ∈ A)]
    (K : Finset Q) (d : ℝ) (hd : 1 < d)
    (h : ∀ F : Finset Q, ↑F ⊆ A → d * F.card ≤ (((F * K).filter (· ∈ A)).card : ℝ)) :
    ∀ n : ℕ, ∀ F : Finset Q, ↑F ⊆ A →
      d ^ n * F.card ≤ (((F * K ^ n).filter (· ∈ A)).card : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro F hF
    rw [pow_zero, one_mul, pow_zero, mul_one, Finset.filter_true_of_mem (fun x hx => hF hx)]
  | succ n ih =>
    intro F hF
    have hGA : ↑((F * K ^ n).filter (· ∈ A)) ⊆ A := by
      intro x hx
      exact (Finset.mem_filter.mp hx).2
    have h1 := h _ hGA
    have h2 := ih F hF
    have hsub : (((F * K ^ n).filter (· ∈ A)) * K).filter (· ∈ A) ⊆
        (F * K ^ (n + 1)).filter (· ∈ A) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨?_, hx.2⟩
      rw [pow_succ, ← mul_assoc]
      exact Finset.mul_subset_mul (Finset.filter_subset _ _) (subset_refl _) hx.1
    have h3 : ((((((F * K ^ n).filter (· ∈ A)) * K).filter (· ∈ A)).card : ℕ) : ℝ) ≤
        (((F * K ^ (n + 1)).filter (· ∈ A)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    calc d ^ (n + 1) * F.card = d * (d ^ n * F.card) := by ring
      _ ≤ d * (((F * K ^ n).filter (· ∈ A)).card : ℝ) := by
        apply mul_le_mul_of_nonneg_left h2 (by linarith)
      _ ≤ _ := h1
      _ ≤ _ := h3

end OMA.P_mo_60011_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_60011_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_mo_60011_R1_H2_R1_H2_R1.H2
  intro Q _ _ A K d hd h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (3 : ℝ) hd
  refine ⟨K ^ n, fun F hF => ?_⟩
  have key := OMA.P_mo_60011_R1_H2_R1_H2_R1_H2.amplify A K d hd h n F hF
  have h3 : (3 : ℝ) * F.card ≤ d ^ n * F.card :=
    mul_le_mul_of_nonneg_right hn.le (Nat.cast_nonneg _)
  exact_mod_cast h3.trans key
