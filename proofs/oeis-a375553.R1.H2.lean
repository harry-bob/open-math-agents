import OMAReductions.R_oeis_a375553_R1

-- Step oeis-a375553.R1.H2: hypothesis H2 of reduction oeis-a375553.R1
-- Credit: @harry-bob
-- H2 := ∀ q : ℕ, 0 < q → ∃ M a : ℕ, 0 < M ∧ a.Coprime M ∧ (concat (a + q) q).Coprime M ∧     ∀ p : ℕ, M ≤ p → p ≡ a [MOD M] →       ∀ q' : ℕ, 0 < q' → q' < q → ¬ (concat (p + q') q').Prime

open OMA.S_oeis_a375553

theorem OMA_a375553_step_residue (n q P : ℕ) (hP : P.Prime) (hn : 0 < n) (hnq : n < q)
    (hP10 : 10 < P)
    (hP1 : n * (10 ^ (Nat.digits 10 n).length + 1) < P)
    (hP2 : q * 10 ^ (Nat.digits 10 n).length * 10 ^ (Nat.digits 10 q).length
        + q * 10 ^ (Nat.digits 10 n).length
        + (n * 10 ^ (Nat.digits 10 n).length * 10 ^ (Nat.digits 10 q).length
        + n * 10 ^ (Nat.digits 10 q).length) < P) :
    ∃ t : ℕ, P ∣ concat (t + n) n ∧ ¬ P ∣ t ∧ ¬ P ∣ concat (t + q) q := by
  have := Fact.mk hP
  have hun : n < 10 ^ (Nat.digits 10 n).length := Nat.lt_base_pow_length_digits (by norm_num)
  have hvpos : 0 < 10 ^ (Nat.digits 10 q).length := by positivity
  unfold concat
  set u : ℕ := 10 ^ (Nat.digits 10 n).length with hu
  set v : ℕ := 10 ^ (Nat.digits 10 q).length with hv
  have hu0 : ((u : ℕ) : ZMod P) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have h10 := hP.dvd_of_dvd_pow h
    have := Nat.le_of_dvd (by norm_num) h10
    omega
  refine ⟨(-(n : ZMod P) * (1 + (u : ZMod P)⁻¹)).val, ?_, ?_, ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    field_simp
    ring
  · intro h
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val] at h
    have h2 : ((n * (u + 1) : ℕ) : ZMod P) = 0 := by
      push_cast
      have e : (n : ZMod P) * ((u : ZMod P) + 1)
          = -(-(n : ZMod P) * (1 + (u : ZMod P)⁻¹)) * u := by
        field_simp
      rw [e, h]
      ring
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by positivity) h2
    omega
  · intro h
    rw [← ZMod.natCast_eq_zero_iff] at h
    push_cast at h
    rw [ZMod.natCast_zmod_val] at h
    have h2 : ((q * u * v + q * u : ℕ) : ZMod P) = ((n * u * v + n * v : ℕ) : ZMod P) := by
      push_cast
      have e : ((q : ZMod P) * u * v + q * u) - (n * u * v + n * v)
          = ((-(n : ZMod P) * (1 + (u : ZMod P)⁻¹) + q) * v + q) * u := by
        field_simp
        ring
      rw [← sub_eq_zero, e, h, zero_mul]
    rw [ZMod.natCast_eq_natCast_iff'] at h2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    have h3 : (n + 1) * u * v ≤ q * u * v := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      omega
    have h4 : n * v < u * v := Nat.mul_lt_mul_of_pos_right hun hvpos
    nlinarith

theorem OMA_a375553_inv (q : ℕ) : ∀ n : ℕ, n ≤ q → ∃ M a : ℕ, 0 < M ∧ a.Coprime M ∧
    (concat (a + q) q).Coprime M ∧
    ∀ p : ℕ, M ≤ p → p ≡ a [MOD M] →
      ∀ q' : ℕ, 0 < q' → q' < n → ¬ (concat (p + q') q').Prime := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨1, 0, Nat.one_pos, Nat.coprime_one_right _, Nat.coprime_one_right _, ?_⟩
    intro p _ _ q' h1 h2
    omega
  | succ n ih =>
    intro hn
    obtain ⟨M, a, hM, ha, haq, hall⟩ := ih (by omega)
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨M, a, hM, ha, haq, ?_⟩
      intro p _ _ q' h1 h2
      omega
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hnq : n < q := by omega
    obtain ⟨P, hPge, hP⟩ := Nat.exists_infinite_primes
      (M + 11 + n * (10 ^ (Nat.digits 10 n).length + 1)
        + (q * 10 ^ (Nat.digits 10 n).length * 10 ^ (Nat.digits 10 q).length
        + q * 10 ^ (Nat.digits 10 n).length
        + (n * 10 ^ (Nat.digits 10 n).length * 10 ^ (Nat.digits 10 q).length
        + n * 10 ^ (Nat.digits 10 q).length)) + 1)
    obtain ⟨t, ht1, ht2, ht3⟩ :=
      OMA_a375553_step_residue n q P hP hnpos hnq (by omega) (by omega) (by omega)
    have hcop : Nat.Coprime M P := by
      rw [Nat.coprime_comm, hP.coprime_iff_not_dvd]
      intro h
      have := Nat.le_of_dvd hM h
      omega
    obtain ⟨a', ha'1, ha'2⟩ := Nat.chineseRemainder hcop a t
    have hdiv : ∀ x y : ℕ, x ≡ y [MOD P] → P ∣ y → P ∣ x := fun x y hxy hy =>
      Nat.modEq_zero_iff_dvd.mp (hxy.trans (Nat.modEq_zero_iff_dvd.mpr hy))
    have hcat : ∀ (m x y r : ℕ), x ≡ y [MOD m] → concat (x + r) r ≡ concat (y + r) r [MOD m] := by
      intro m x y r hxy
      unfold concat
      exact ((hxy.add_right r).mul_right _).add_right r
    refine ⟨M * P, a', Nat.mul_pos hM hP.pos, ?_, ?_, ?_⟩
    · apply Nat.Coprime.mul_right
      · unfold Nat.Coprime
        rw [ha'1.gcd_eq]
        exact ha
      · rw [Nat.coprime_comm, hP.coprime_iff_not_dvd]
        intro h
        exact ht2 (hdiv t a' ha'2.symm h)
    · apply Nat.Coprime.mul_right
      · unfold Nat.Coprime
        rw [(hcat M a' a q ha'1).gcd_eq]
        exact haq
      · rw [Nat.coprime_comm, hP.coprime_iff_not_dvd]
        intro h
        exact ht3 (hdiv _ _ (hcat P a' t q ha'2).symm h)
    · intro p hp hpa q' hq'0 hq'n
      have hpM : p ≡ a [MOD M] := (Nat.ModEq.of_mul_right P hpa).trans ha'1
      have hpP : p ≡ t [MOD P] := (Nat.ModEq.of_mul_left M hpa).trans ha'2
      have hMle : M ≤ M * P := Nat.le_mul_of_pos_right M hP.pos
      have hPle : P ≤ M * P := Nat.le_mul_of_pos_left P hM
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq'n with hlt | heq
      · exact hall p (le_trans hMle hp) hpM q' hq'0 hlt
      · subst heq
        have hd : P ∣ concat (p + q') q' := hdiv _ _ (hcat P p t q' hpP) ht1
        apply Nat.not_prime_of_dvd_of_lt hd hP.two_le
        unfold concat
        have : p + q' ≤ (p + q') * 10 ^ (Nat.digits 10 q').length :=
          Nat.le_mul_of_pos_right _ (by positivity)
        omega

theorem OMA.solution : OMA.R_oeis_a375553_R1.H2 := by
  intro q hq
  exact OMA_a375553_inv q q le_rfl
