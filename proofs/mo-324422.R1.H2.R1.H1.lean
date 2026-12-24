import OMAReductions.R_mo_324422_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Hall
import Mathlib.Combinatorics.Enumerative.DoubleCounting

-- Step mo-324422.R1.H2.R1.H1: hypothesis H1 of reduction mo-324422.R1.H2.R1
-- Credit: @harry-bob
-- H1 := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),     G.IsRegularOfDegree Δ → Δ + 1 < Fintype.card V → G.Colorable 2 →     ∃ c : Sym2 V → Fin (Δ + 2), (∀ e f, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →         (∃ v, v ∈ e ∧ v ∈ f) → c e ≠ c f) ∧ ∀ e ∈ G.edgeSet, (c e).val < Δ

open SimpleGraph Finset

/-- A regular graph of positive degree satisfies Hall's condition for every vertex set. -/
lemma hall_of_regular {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hd : 0 < d) (hG : G.IsRegularOfDegree d) (S : Set V) :
    S.ncard ≤ (⋃ x ∈ S, G.neighborSet x).ncard := by
  classical
  have hU : (⋃ x ∈ S, G.neighborSet x) =
      ((S.toFinset.biUnion (fun x => G.neighborFinset x) : Finset V) : Set V) := by
    ext y
    simp
  rw [hU, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card']
  have key := Finset.card_mul_le_card_mul (r := G.Adj) (s := S.toFinset)
    (t := S.toFinset.biUnion (fun x => G.neighborFinset x)) (m := d) (n := d) ?_ ?_
  · exact Nat.le_of_mul_le_mul_right key hd
  · intro a ha
    have h1 : bipartiteAbove G.Adj (S.toFinset.biUnion (fun x => G.neighborFinset x)) a =
        G.neighborFinset a := by
      ext y
      simp only [bipartiteAbove, mem_filter, mem_biUnion, mem_neighborFinset]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨⟨a, ha, h⟩, h⟩
    rw [h1, card_neighborFinset_eq_degree, hG a]
  · intro b _
    calc #(bipartiteBelow G.Adj S.toFinset b) ≤ #(G.neighborFinset b) := by
          apply card_le_card
          intro x hx
          simp only [bipartiteBelow, mem_filter] at hx
          rw [mem_neighborFinset]
          exact hx.2.symm
      _ = d := by rw [card_neighborFinset_eq_degree, hG b]

/-- Koenig: a d-regular bipartite graph has a proper edge colouring with d colours. -/
lemma koenig_regular {V : Type} [Fintype V] (s t : Set V) :
    ∀ (d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj], G.IsRegularOfDegree d →
      G.IsBipartiteWith s t →
      ∃ c : Sym2 V → ℕ, (∀ e f, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
        (∃ v, v ∈ e ∧ v ∈ f) → c e ≠ c f) ∧ ∀ e ∈ G.edgeSet, c e < d := by
  intro d
  induction d with
  | zero =>
    intro G _ hG _
    have hno : ∀ e ∈ G.edgeSet, False := by
      intro e he
      induction e using Sym2.ind with
      | h a b =>
        rw [mem_edgeSet] at he
        have h1 : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).2 he
        have h2 := Finset.card_pos.2 ⟨b, h1⟩
        rw [card_neighborFinset_eq_degree, hG a] at h2
        exact absurd h2 (lt_irrefl 0)
    exact ⟨fun _ => 0, fun e _ he _ _ _ => (hno e he).elim, fun e he => (hno e he).elim⟩
  | succ d ih =>
    intro G _ hG hbip
    classical
    obtain ⟨M, hM⟩ := exists_isPerfectMatching_of_forall_ncard_le hbip
      (hall_of_regular G (d+1) (Nat.succ_pos d) hG)
    have huniq : ∀ v, ∃! w, M.Adj v w := fun v => hM.1 (hM.2 v)
    obtain ⟨G', hG'⟩ : ∃ G' : SimpleGraph V, G' = G.deleteEdges M.edgeSet := ⟨_, rfl⟩
    have hadj' : ∀ u v, G'.Adj u v ↔ G.Adj u v ∧ ¬ M.Adj u v := by
      intro u v
      rw [hG', deleteEdges_adj, Subgraph.mem_edgeSet]
    have hedge' : ∀ e, e ∈ G'.edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ M.edgeSet := by
      intro e
      rw [hG', edgeSet_deleteEdges]
      rfl
    have hreg : G'.IsRegularOfDegree d := by
      intro v
      obtain ⟨w, hw, hwu⟩ := huniq v
      have hset : G'.neighborFinset v = (G.neighborFinset v).erase w := by
        ext u
        rw [mem_neighborFinset, hadj', mem_erase, mem_neighborFinset]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun h => h2 (h ▸ hw), h1⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h2, fun h => h1 (hwu u h)⟩
      rw [← card_neighborFinset_eq_degree, hset,
        card_erase_of_mem ((G.mem_neighborFinset _ _).2 (M.adj_sub hw)),
        card_neighborFinset_eq_degree, hG v]
      rfl
    have hbip' : G'.IsBipartiteWith s t :=
      ⟨hbip.disjoint, fun v w h => hbip.mem_of_adj ((hadj' v w).1 h).1⟩
    obtain ⟨c', hc'1, hc'2⟩ := ih G' hreg hbip'
    refine ⟨fun e => if e ∈ M.edgeSet then d else c' e, ?_, ?_⟩
    · intro e f he hf hne hv
      obtain ⟨v, hve, hvf⟩ := hv
      by_cases hme : e ∈ M.edgeSet <;> by_cases hmf : f ∈ M.edgeSet
      · exfalso
        apply hne
        obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 hve
        obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hvf
        rw [Subgraph.mem_edgeSet] at hme hmf
        rw [(huniq v).unique hme hmf]
      · simp only [hme, hmf, if_true, if_false]
        have := hc'2 f ((hedge' f).2 ⟨hf, hmf⟩)
        omega
      · simp only [hme, hmf, if_true, if_false]
        have := hc'2 e ((hedge' e).2 ⟨he, hme⟩)
        omega
      · simp only [hme, hmf, if_false]
        exact hc'1 e f ((hedge' e).2 ⟨he, hme⟩) ((hedge' f).2 ⟨hf, hmf⟩) hne ⟨v, hve, hvf⟩
    · intro e he
      by_cases hme : e ∈ M.edgeSet
      · simp only [hme, if_true]
        omega
      · simp only [hme, if_false]
        have := hc'2 e ((hedge' e).2 ⟨he, hme⟩)
        omega

theorem OMA.solution : OMA.R_mo_324422_R1_H2_R1.H1 := by
  intro V _ G _ Δ hG _ hcol
  obtain ⟨s, t, hst⟩ := SimpleGraph.IsBipartite.exists_isBipartiteWith hcol
  obtain ⟨c, hc1, hc2⟩ := koenig_regular s t Δ G hG hst
  refine ⟨fun e => ⟨min (c e) Δ, by omega⟩, ?_, ?_⟩
  · intro e f he hf hne hv heq
    apply hc1 e f he hf hne hv
    have h1 := hc2 e he
    have h2 := hc2 f hf
    have h3 := congrArg Fin.val heq
    simp only at h3
    rw [min_eq_left h1.le, min_eq_left h2.le] at h3
    exact h3
  · intro e he
    have := hc2 e he
    simp only
    omega
