import OMAReductions.R_Erdos714_erdos_714_R1_H2_R1_H2_R1

-- Step Erdos714.erdos_714.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos714.erdos_714.R1.H2.R1.H2.R1
-- Credit: @harry-bob
-- H1 := ∀ (r m n : ℕ), 4 ≤ r → 2 * m ≤ n →     ∀ B : Fin m → Finset (Fin m), (∀ I J : Finset (Fin m), I.card = r → J.card = r →         ∃ i ∈ I, ∃ j ∈ J, j ∉ B i) →       (∑ i, (B i).card) ≤ extremalNumber n (completeBipartiteGraph (Fin r) (Fin r))

open SimpleGraph Finset

namespace OMA.Erdos714H1Aux

def ix {m n : ℕ} (h : 2 * m ≤ n) (i : Fin m) : Fin n := ⟨i.val, by have := i.isLt; omega⟩

def pt {m n : ℕ} (h : 2 * m ≤ n) (j : Fin m) : Fin n := ⟨m + j.val, by have := j.isLt; omega⟩

theorem ix_inj {m n : ℕ} (h : 2 * m ≤ n) {i i' : Fin m} (e : ix h i = ix h i') : i = i' := by
  have := congrArg Fin.val e
  simp only [ix] at this
  exact Fin.ext this

theorem pt_inj {m n : ℕ} (h : 2 * m ≤ n) {j j' : Fin m} (e : pt h j = pt h j') : j = j' := by
  have := congrArg Fin.val e
  simp only [pt] at this
  apply Fin.ext
  omega

theorem ix_ne_pt {m n : ℕ} (h : 2 * m ≤ n) (i j : Fin m) : ix h i ≠ pt h j := by
  intro e
  have := congrArg Fin.val e
  simp only [ix, pt] at this
  have := i.isLt
  omega

def rel {m n : ℕ} (h : 2 * m ≤ n) (B : Fin m → Finset (Fin m)) (u v : Fin n) : Prop :=
  ∃ i j : Fin m, u = ix h i ∧ v = pt h j ∧ j ∈ B i

theorem adj_ix_pt {m n : ℕ} (h : 2 * m ≤ n) (B : Fin m → Finset (Fin m)) (i j : Fin m) :
    (SimpleGraph.fromRel (rel h B)).Adj (ix h i) (pt h j) ↔ j ∈ B i := by
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨i', j', e1, e2, hj⟩ | ⟨i', j', e1, e2, hj⟩⟩
    · rw [ix_inj h e1, pt_inj h e2]
      exact hj
    · exact absurd e1.symm (ix_ne_pt h i' j)
  · intro hj
    exact ⟨ix_ne_pt h i j, Or.inl ⟨i, j, rfl, rfl, hj⟩⟩

theorem adj_cases {m n : ℕ} (h : 2 * m ≤ n) (B : Fin m → Finset (Fin m)) {u v : Fin n}
    (huv : (SimpleGraph.fromRel (rel h B)).Adj u v) :
    (∃ i j, u = ix h i ∧ v = pt h j ∧ j ∈ B i) ∨ (∃ i j, v = ix h i ∧ u = pt h j ∧ j ∈ B i) := by
  rw [SimpleGraph.fromRel_adj] at huv
  exact huv.2

theorem orient {m n : ℕ} (h : 2 * m ≤ n) (B : Fin m → Finset (Fin m)) (L R : Finset (Fin n))
    (hc : (SimpleGraph.fromRel (rel h B)).IsCompleteBetween (L : Set (Fin n)) (R : Set (Fin n)))
    {l0 r0 : Fin n} (hl0 : l0 ∈ L) (hr0 : r0 ∈ R) (i0 : Fin m) (e0 : l0 = ix h i0) :
    (∀ u ∈ L, ∃ i, u = ix h i) ∧ (∀ v ∈ R, ∃ j, v = pt h j) := by
  have hR : ∀ v ∈ R, ∃ j, v = pt h j := by
    intro v hv
    rcases adj_cases h B (hc hl0 hv) with ⟨i, j, e1, e2, -⟩ | ⟨i, j, e1, e2, -⟩
    · exact ⟨j, e2⟩
    · exact absurd (e0.symm.trans e2) (ix_ne_pt h i0 j)
  refine ⟨fun u hu => ?_, hR⟩
  obtain ⟨j0, ej0⟩ := hR r0 hr0
  rcases adj_cases h B (hc hu hr0) with ⟨i, j, e1, e2, -⟩ | ⟨i, j, e1, e2, -⟩
  · exact ⟨i, e1⟩
  · exact absurd (e1.symm.trans ej0) (ix_ne_pt h i j0)

theorem core {r m n : ℕ} (h : 2 * m ≤ n) (B : Fin m → Finset (Fin m))
    (hB : ∀ I J : Finset (Fin m), I.card = r → J.card = r → ∃ i ∈ I, ∃ j ∈ J, j ∉ B i)
    (L R : Finset (Fin n)) (hL : L.card = r) (hR : R.card = r)
    (hc : (SimpleGraph.fromRel (rel h B)).IsCompleteBetween (L : Set (Fin n)) (R : Set (Fin n)))
    (hLi : ∀ u ∈ L, ∃ i, u = ix h i) (hRp : ∀ v ∈ R, ∃ j, v = pt h j) : False := by
  classical
  let I : Finset (Fin m) := univ.filter (fun i => ix h i ∈ L)
  let J : Finset (Fin m) := univ.filter (fun j => pt h j ∈ R)
  have hI : I.card = r := by
    rw [← hL]
    apply Finset.card_bij (fun i _ => ix h i)
    · intro i hi
      simpa [I] using hi
    · intro a _ b _ e
      exact ix_inj h e
    · intro u hu
      obtain ⟨i, rfl⟩ := hLi u hu
      exact ⟨i, by simpa [I] using hu, rfl⟩
  have hJ : J.card = r := by
    rw [← hR]
    apply Finset.card_bij (fun j _ => pt h j)
    · intro j hj
      simpa [J] using hj
    · intro a _ b _ e
      exact pt_inj h e
    · intro v hv
      obtain ⟨j, rfl⟩ := hRp v hv
      exact ⟨j, by simpa [J] using hv, rfl⟩
  obtain ⟨i, hi, j, hj, hnot⟩ := hB I J hI hJ
  have hiL : ix h i ∈ L := by simpa [I] using hi
  have hjR : pt h j ∈ R := by simpa [J] using hj
  exact hnot ((adj_ix_pt h B i j).1 (hc hiL hjR))

theorem free {r m n : ℕ} (hr : 4 ≤ r) (h : 2 * m ≤ n) (B : Fin m → Finset (Fin m))
    (hB : ∀ I J : Finset (Fin m), I.card = r → J.card = r → ∃ i ∈ I, ∃ j ∈ J, j ∉ B i) :
    (completeBipartiteGraph (Fin r) (Fin r)).Free (SimpleGraph.fromRel (rel h B)) := by
  classical
  intro hcont
  rw [completeBipartiteGraph_isContained_iff] at hcont
  obtain ⟨L, R, hL, hR, hc⟩ := hcont
  rw [Fintype.card_fin] at hL hR
  have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨l0, hl0⟩ := hLne
  obtain ⟨r0, hr0⟩ := hRne
  rcases adj_cases h B (hc hl0 hr0) with ⟨i0, j0, e1, e2, -⟩ | ⟨i0, j0, e1, e2, -⟩
  · obtain ⟨h1, h2⟩ := orient h B L R hc hl0 hr0 i0 e1
    exact core h B hB L R hL hR hc h1 h2
  · have hc' : (SimpleGraph.fromRel (rel h B)).IsCompleteBetween (R : Set (Fin n))
        (L : Set (Fin n)) := fun a ha b hb => (hc hb ha).symm
    obtain ⟨h1, h2⟩ := orient h B R L hc' hr0 hl0 i0 e1
    exact core h B hB R L hR hL hc' h1 h2

theorem count {m n : ℕ} (h : 2 * m ≤ n) (B : Fin m → Finset (Fin m))
    [DecidableRel (SimpleGraph.fromRel (rel h B)).Adj] :
    (SimpleGraph.fromRel (rel h B)).edgeFinset.card = ∑ i, (B i).card := by
  classical
  rw [← Finset.card_sigma]
  symm
  apply Finset.card_bij (fun (p : Σ _ : Fin m, Fin m) _ => s(ix h p.1, pt h p.2))
  · rintro ⟨i, j⟩ hp
    rw [Finset.mem_sigma] at hp
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact (adj_ix_pt h B i j).2 hp.2
  · rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ e
    rw [Sym2.eq_iff] at e
    rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have h1 := ix_inj h e1
      have h2 := pt_inj h e2
      subst h1
      subst h2
      rfl
    · exact absurd e1 (ix_ne_pt h a1 b2)
  · intro e he
    induction e using Sym2.ind with
    | h u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases adj_cases h B he with ⟨i, j, e1, e2, hj⟩ | ⟨i, j, e1, e2, hj⟩
      · exact ⟨⟨i, j⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, hj⟩, by rw [e1, e2]⟩
      · exact ⟨⟨i, j⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, hj⟩, by rw [e1, e2, Sym2.eq_swap]⟩

end OMA.Erdos714H1Aux

theorem OMA.solution : OMA.R_Erdos714_erdos_714_R1_H2_R1_H2_R1.H1 := by
  intro r m n hr h B hB
  classical
  have hle := SimpleGraph.card_edgeFinset_le_extremalNumber (OMA.Erdos714H1Aux.free hr h B hB)
  rw [Fintype.card_fin, OMA.Erdos714H1Aux.count h B] at hle
  exact hle
