import OMAReductions.R_Erdos425_erdos_425_parts_i_R1_H1_R2

-- Step Erdos425.erdos_425.parts.i.R1.H1.R2.H2: hypothesis H2 of reduction Erdos425.erdos_425.parts.i.R1.H1.R2
-- Credit: @harry-bob
-- H2 := ∀ T V : ℕ, 0 < T → T ≤ V → ∀ A : Finset ℕ,   A ⊆ Icc 1 (T^4) → PairProductDistinct A →   (∀ a ∈ A, ∃ v : ℕ, V < v ∧ v ≤ 2*V ∧ v^2 ∣ a) → A.card ≤ 3*T^2

-- For each element choose a square divisor v^2 in the band and its cofactor m.
-- The bipartite incidence between v-values and cofactors is rectangle free by product
-- distinctness, so ordered pairs with equal cofactor inject into pairs of v-values;
-- Cauchy-Schwarz over the cofactor fibres then gives |A|^2 <= T^4 + T^2 |A|.

open Erdos425 Finset

theorem band_pair_eq {A : Finset ℕ} (hA : PairProductDistinct A) {x y z w : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hw : w ∈ A) (hxy : x ≠ y) (hzw : z ≠ w)
    (h : x * y = z * w) : (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hzw with h2 | h2
  · exact Or.inl (hA hx hy hz hw h1 h2 h)
  · exact Or.inr (hA hx hy hw hz h1 h2 (by rw [h, Nat.mul_comm]))
  · have := hA hy hx hz hw h1 h2 (by rw [Nat.mul_comm, h])
    exact Or.inr ⟨this.2, this.1⟩
  · have := hA hy hx hw hz h1 h2 (by rw [Nat.mul_comm, h, Nat.mul_comm])
    exact Or.inl ⟨this.2, this.1⟩

theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_i_R1_H1_R2.H2 := by
  intro T V hT hTV A hAsub hA hv
  classical
  choose! v hvV hv2V hvd using hv
  set m : ℕ → ℕ := fun a => a / v a ^ 2 with hm
  have hdecomp : ∀ a ∈ A, v a ^ 2 * m a = a := fun a ha => Nat.mul_div_cancel' (hvd a ha)
  have hbounds : ∀ a ∈ A, 1 ≤ a ∧ a ≤ T ^ 4 := fun a ha => mem_Icc.mp (hAsub ha)
  have hmpos : ∀ a ∈ A, 1 ≤ m a := by
    intro a ha
    rcases Nat.eq_zero_or_pos (m a) with h | h
    · have := hdecomp a ha
      rw [h, Nat.mul_zero] at this
      have := (hbounds a ha).1
      omega
    · exact h
  have hmV : ∀ a ∈ A, m a * V ^ 2 ≤ T ^ 4 := by
    intro a ha
    have h1 : V ^ 2 ≤ v a ^ 2 := Nat.pow_le_pow_left (hvV a ha).le 2
    calc m a * V ^ 2 ≤ m a * v a ^ 2 := Nat.mul_le_mul_left _ h1
      _ = a := by rw [Nat.mul_comm]; exact hdecomp a ha
      _ ≤ T ^ 4 := (hbounds a ha).2
  have hVpos : 0 < V ^ 2 := by
    have : 0 < V := by omega
    positivity
  set Y := T ^ 4 / V ^ 2 with hY
  have hmY : ∀ a ∈ A, m a ≤ Y := fun a ha => (Nat.le_div_iff_mul_le hVpos).mpr (hmV a ha)
  have hYV : Y * V ^ 2 ≤ T ^ 4 := Nat.div_mul_le_self _ _
  have hYT : Y ≤ T ^ 2 := by
    have h1 : T ^ 2 ≤ V ^ 2 := Nat.pow_le_pow_left hTV 2
    have h2 : Y * T ^ 2 ≤ T ^ 4 := le_trans (Nat.mul_le_mul_left _ h1) hYV
    have h3 : T ^ 4 = T ^ 2 * T ^ 2 := by ring
    rw [h3] at h2
    exact Nat.le_of_mul_le_mul_right h2 (by positivity)
  have hinj : ∀ a ∈ A, ∀ b ∈ A, v a = v b → m a = m b → a = b := by
    intro a ha b hb h1 h2
    rw [← hdecomp a ha, ← hdecomp b hb, h1, h2]
  -- ordered pairs of distinct elements with the same cofactor
  set P := (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ m p.1 = m p.2) with hP
  set I := Finset.Ioc V (2 * V) with hI
  have hIcard : I.card = V := by
    rw [hI, Nat.card_Ioc]
    omega
  have hPcard : P.card ≤ V ^ 2 := by
    have h1 : P.card ≤ (I ×ˢ I).card := by
      apply Finset.card_le_card_of_injOn (fun p => (v p.1, v p.2))
      · intro p hp
        have hp' := (mem_filter.mp hp).1
        rw [mem_product] at hp'
        simp only [mem_coe, mem_product, hI, mem_Ioc]
        exact ⟨⟨hvV _ hp'.1, hv2V _ hp'.1⟩, ⟨hvV _ hp'.2, hv2V _ hp'.2⟩⟩
      · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq hpq
        simp only [mem_coe, hP, mem_filter, mem_product] at hp hq
        simp only [Prod.mk.injEq] at hpq ⊢
        obtain ⟨⟨ha, hb⟩, hab, hmab⟩ := hp
        obtain ⟨⟨ha', hb'⟩, hab', hmab'⟩ := hq
        obtain ⟨hva, hvb⟩ := hpq
        by_cases hmm : m a = m a'
        · have e1 : a = a' := hinj a ha a' ha' hva hmm
          have e2 : b = b' := hinj b hb b' hb' hvb (by rw [← hmab, ← hmab', hmm])
          exact ⟨e1, e2⟩
        · exfalso
          have hne1 : a ≠ b' := by
            intro e
            apply hab
            apply hinj a ha b hb _ hmab
            rw [e, ← hvb]
          have hne2 : b ≠ a' := by
            intro e
            apply hab
            apply hinj a ha b hb _ hmab
            rw [hva, e]
          have key : a * b' = b * a' := by
            have h1 := hdecomp a ha
            have h2 := hdecomp b hb
            have h3 := hdecomp a' ha'
            have h4 := hdecomp b' hb'
            rw [← h1, ← h2, ← h3, ← h4, hva, hvb, hmab, hmab']
            ring
          rcases band_pair_eq hA ha hb' hb ha' hne1 hne2 key with h | h
          · exact hab h.1
          · exact hmm (by rw [h.1])
    rw [card_product, hIcard] at h1
    rw [sq]
    exact h1
  -- all ordered pairs with the same cofactor
  set Q := (A ×ˢ A).filter (fun p => m p.1 = m p.2) with hQ
  have hQcard : Q.card ≤ V ^ 2 + A.card := by
    have hsub : Q ⊆ P ∪ A.image (fun a => (a, a)) := by
      rintro ⟨a, b⟩ hp
      simp only [hQ, mem_filter, mem_product] at hp
      rw [mem_union]
      by_cases e : a = b
      · right
        rw [mem_image]
        exact ⟨a, hp.1.1, by rw [e]⟩
      · left
        simp only [hP, mem_filter, mem_product]
        exact ⟨hp.1, e, hp.2⟩
    calc Q.card ≤ (P ∪ A.image (fun a => (a, a))).card := card_le_card hsub
      _ ≤ P.card + (A.image (fun a => (a, a))).card := card_union_le _ _
      _ ≤ V ^ 2 + A.card := Nat.add_le_add hPcard card_image_le
  -- Cauchy-Schwarz over the fibres of the cofactor
  have hfib : A.card = ∑ k ∈ Icc 1 Y, (A.filter (fun a => m a = k)).card :=
    Finset.card_eq_sum_card_fiberwise (fun a ha => mem_Icc.mpr ⟨hmpos a ha, hmY a ha⟩)
  have hQfib : Q.card = ∑ k ∈ Icc 1 Y, (A.filter (fun a => m a = k)).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p => m p.1) (t := Icc 1 Y)]
    · apply Finset.sum_congr rfl
      intro k _
      rw [sq, ← card_product]
      congr 1
      ext ⟨a, b⟩
      simp only [hQ, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hk⟩
        exact ⟨⟨ha, hk⟩, ⟨hb, by rw [← hab, hk]⟩⟩
      · rintro ⟨⟨ha, hka⟩, ⟨hb, hkb⟩⟩
        exact ⟨⟨⟨ha, hb⟩, by rw [hka, hkb]⟩, hka⟩
    · intro p hp
      have hp' := (mem_filter.mp hp).1
      rw [mem_product] at hp'
      exact mem_Icc.mpr ⟨hmpos _ hp'.1, hmY _ hp'.1⟩
  have hCS := sq_sum_le_card_mul_sum_sq (s := Icc 1 Y)
    (f := fun k => (A.filter (fun a => m a = k)).card)
  rw [← hfib, ← hQfib, Nat.card_Icc, Nat.add_sub_cancel] at hCS
  -- combine
  have h1 : A.card ^ 2 ≤ Y * (V ^ 2 + A.card) := le_trans hCS (Nat.mul_le_mul_left _ hQcard)
  have h2 : Y * (V ^ 2 + A.card) ≤ T ^ 4 + T ^ 2 * A.card := by
    rw [Nat.mul_add]
    exact Nat.add_le_add hYV (Nat.mul_le_mul_right _ hYT)
  have h3 : A.card ^ 2 ≤ (T ^ 2) ^ 2 + T ^ 2 * A.card := by
    have : T ^ 4 = (T ^ 2) ^ 2 := by ring
    rw [← this]
    exact le_trans h1 h2
  have hT2 : 0 < T ^ 2 := by positivity
  generalize T ^ 2 = t at h3 hT2 ⊢
  nlinarith
