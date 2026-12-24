import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R1_H1_R2

-- Step Erdos30.erdos_30.variants.O_one.R1.H1.R2.H2: hypothesis H2 of reduction Erdos30.erdos_30.variants.O_one.R1.H1.R2
-- Credit: @harry-bob
-- H2 := ∀ (A : Finset ℕ) (P : Finset ℕ → Prop) (k : ℕ),     (∀ E : Finset ℕ, P E → 1 ≤ E.card ∧ E.card ≤ 4) →     (∀ M : Finset (Finset ℕ), (∀ E ∈ M, E ⊆ A ∧ P E) →       (M : Set (Finset ℕ)).PairwiseDisjoint id → M.card ≤ k) →     ∃ T : Finset ℕ, T.card ≤ 4 * k ∧ ∀ E : Finset ℕ, E ⊆ A → P E → ¬ Disjoint E T

theorem OMA.solution : OMA.R_Erdos30_erdos_30_variants_O_one_R1_H1_R2.H2 := by
  intro A P k hP hM
  classical
  let S : Finset (Finset (Finset ℕ)) :=
    (A.powerset.filter P).powerset.filter (fun M => (M : Set (Finset ℕ)).PairwiseDisjoint id)
  have hS : (∅ : Finset (Finset ℕ)) ∈ S := by
    simp [S]
  obtain ⟨M, hMS, hmax⟩ := S.exists_max_image Finset.card ⟨∅, hS⟩
  simp only [S, Finset.mem_filter, Finset.mem_powerset] at hMS
  obtain ⟨hMsub, hMdisj⟩ := hMS
  have hMgood : ∀ E ∈ M, E ⊆ A ∧ P E := by
    intro E hE
    have := hMsub hE
    simp only [Finset.mem_filter, Finset.mem_powerset] at this
    exact this
  have hMk : M.card ≤ k := hM M hMgood hMdisj
  refine ⟨M.biUnion id, ?_, ?_⟩
  · calc (M.biUnion id).card ≤ ∑ E ∈ M, (id E).card := Finset.card_biUnion_le
      _ ≤ ∑ E ∈ M, 4 := Finset.sum_le_sum (fun E hE => (hP E (hMgood E hE).2).2)
      _ = 4 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 4 * k := Nat.mul_le_mul_left 4 hMk
  · intro E hEA hPE hdisj
    have hEne : E.Nonempty := Finset.card_pos.mp (hP E hPE).1
    have hEM : E ∉ M := by
      intro hEM
      obtain ⟨x, hx⟩ := hEne
      have : x ∈ M.biUnion id := Finset.mem_biUnion.mpr ⟨E, hEM, hx⟩
      exact Finset.disjoint_left.mp hdisj hx this
    have hins : insert E M ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro F hF
        rw [Finset.mem_insert] at hF
        rcases hF with rfl | hF
        · simp [hEA, hPE]
        · exact hMsub hF
      · rw [Finset.coe_insert]
        refine hMdisj.insert ?_
        intro F hF _
        exact Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem id hF) hdisj
    have h1 := hmax _ hins
    have h2 : (insert E M).card = M.card + 1 := Finset.card_insert_of_notMem hEM
    omega
