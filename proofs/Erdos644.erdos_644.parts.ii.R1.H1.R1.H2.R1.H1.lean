import OMAReductions.R_Erdos644_erdos_644_parts_ii_R1_H1_R1_H2_R1

-- Step Erdos644.erdos_644.parts.ii.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos644.erdos_644.parts.ii.R1.H1.R1.H2.R1
-- Credit: @harry-bob
-- H1 := ∀ (V : Type) (F : Set (Finset V)) (t : ℕ),   ¬ F.HasFiniteTransversal t →   ∃ E : Finset (Finset V), (↑E : Set _) ⊆ F ∧     ¬ (E : Set (Finset V)).HasFiniteTransversal t ∧     ∀ D : Finset (Finset V), D ⊂ E → (D : Set (Finset V)).HasFiniteTransversal t

theorem transversal_compact (t : ℕ) : ∀ {V : Type} (F : Set (Finset V)),
    ¬ F.HasFiniteTransversal t →
    ∃ E : Finset (Finset V), (↑E : Set (Finset V)) ⊆ F ∧
      ¬ (E : Set (Finset V)).HasFiniteTransversal t := by
  classical
  induction t with
  | zero =>
    intro V F hF
    have hne : ∃ e0, e0 ∈ F := by
      by_contra hcon
      push Not at hcon
      exact hF ⟨∅, by simp, fun e he => absurd he (hcon e)⟩
    obtain ⟨e0, he0⟩ := hne
    refine ⟨{e0}, by simpa using he0, ?_⟩
    rintro ⟨S, hS, hhit⟩
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    obtain ⟨v, hv, -⟩ := hhit e0 (by simp)
    simp [hS0] at hv
  | succ t ih =>
    intro V F hF
    have hne : ∃ e0, e0 ∈ F := by
      by_contra hcon
      push Not at hcon
      exact hF ⟨∅, by simp, fun e he => absurd he (hcon e)⟩
    obtain ⟨e0, he0⟩ := hne
    have hsub : ∀ v ∈ e0, ∃ E : Finset (Finset V),
        (↑E : Set (Finset V)) ⊆ {e | e ∈ F ∧ v ∉ e} ∧
        ¬ (E : Set (Finset V)).HasFiniteTransversal t := by
      intro v hv
      apply ih
      rintro ⟨S, hS, hhit⟩
      apply hF
      refine ⟨insert v S, (Finset.card_insert_le v S).trans (by omega), ?_⟩
      intro e he
      by_cases hve : v ∈ e
      · exact ⟨v, Finset.mem_insert_self v S, hve⟩
      · obtain ⟨w, hw, hwe⟩ := hhit e ⟨he, hve⟩
        exact ⟨w, Finset.mem_insert_of_mem hw, hwe⟩
    choose! Ev hEsub hEno using hsub
    refine ⟨insert e0 (e0.biUnion Ev), ?_, ?_⟩
    · intro e he
      rw [Finset.coe_insert, Set.mem_insert_iff] at he
      rcases he with rfl | he
      · exact he0
      · rw [Finset.mem_coe, Finset.mem_biUnion] at he
        obtain ⟨v, hv, hev⟩ := he
        exact (hEsub v hv hev).1
    · rintro ⟨S, hS, hhit⟩
      obtain ⟨v, hvS, hve0⟩ := hhit e0 (by simp)
      apply hEno v hve0
      refine ⟨S.erase v, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hvS]
        omega
      · intro e he
        have heE : e ∈ (↑(insert e0 (e0.biUnion Ev)) : Set (Finset V)) := by
          rw [Finset.coe_insert, Set.mem_insert_iff]
          right
          rw [Finset.mem_coe, Finset.mem_biUnion]
          exact ⟨v, hve0, he⟩
        obtain ⟨w, hwS, hwe⟩ := hhit e heE
        have hvne : v ∉ e := (hEsub v hve0 he).2
        refine ⟨w, Finset.mem_erase.mpr ⟨?_, hwS⟩, hwe⟩
        rintro rfl
        exact hvne hwe

theorem OMA.solution : OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R1_H2_R1.H1 := by
  intro V F t hF
  classical
  obtain ⟨E0, hE0sub, hE0no⟩ := transversal_compact t F hF
  have ex : ∃ n, ∃ E : Finset (Finset V), (↑E : Set (Finset V)) ⊆ F ∧
      ¬ (E : Set (Finset V)).HasFiniteTransversal t ∧ E.card = n :=
    ⟨_, E0, hE0sub, hE0no, rfl⟩
  obtain ⟨E, hEsub, hEno, hEcard⟩ := Nat.find_spec ex
  refine ⟨E, hEsub, hEno, ?_⟩
  intro D hD
  by_contra hDno
  have hlt : D.card < E.card := Finset.card_lt_card hD
  exact Nat.find_min ex (show D.card < Nat.find ex by omega)
    ⟨D, (Finset.coe_subset.mpr hD.subset).trans hEsub, hDno, rfl⟩
