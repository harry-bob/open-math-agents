import OMAReductions.R_oeis_a110464_R1

-- Step oeis-a110464.R1.H3: hypothesis H3 of reduction oeis-a110464.R1
-- Credit: @harry-bob
-- H3 := ∀ (n : ℕ) (ε : ℝ), 0 < ε → Odd n → 1 < n →     (∀ k : ℕ, Odd k → 1 < k →       (ArithmeticFunction.sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤         (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ^ (1 + ε)) →     3 ∣ n ∧     (∀ q : ℕ, q.Prime → Odd q →       (ArithmeticFunction.sigma 1 (q ^ (n.factorization q + 1)) : ℝ) /         (ArithmeticFunction.sigma 1 (q ^ n.factorization q) : ℝ) ≤ (q : ℝ) ^ (1 + ε)) ∧     (∀ q : ℕ, q.Prime → q ∣ n → q < n →       (q : ℝ) ^ (1 + ε) ≤ (ArithmeticFunction.sigma 1 (q ^ (n.factorization q - 1 + 1)) : ℝ) /         (ArithmeticFunction.sigma 1 (q ^ (n.factorization q - 1)) : ℝ))

lemma a110464_decomp (n q : ℕ) (hq : q.Prime) (hn : n ≠ 0) :
    ∃ m : ℕ, m ≠ 0 ∧ n = q ^ n.factorization q * m ∧
      ∀ b : ℕ, ArithmeticFunction.sigma 1 (q ^ b * m) =
        ArithmeticFunction.sigma 1 (q ^ b) * ArithmeticFunction.sigma 1 m := by
  refine ⟨n / q ^ n.factorization q, ?_, (Nat.ordProj_mul_ordCompl_eq_self n q).symm, ?_⟩
  · intro h
    have h2 := Nat.ordProj_mul_ordCompl_eq_self n q
    rw [h, mul_zero] at h2
    exact hn h2.symm
  · intro b
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hq hn))

lemma a110464_step (p j : ℕ) (hp : p.Prime) :
    ArithmeticFunction.sigma 1 (p ^ (j + 1)) ≤ (p + 1) * ArithmeticFunction.sigma 1 (p ^ j) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, ArithmeticFunction.sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ (fun k => p ^ k) (j + 1)]
  have h1 : p ^ j ≤ ∑ k ∈ Finset.range (j + 1), p ^ k :=
    Finset.single_le_sum (f := fun k => p ^ k) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ j)
  have h2 : p ^ (j + 1) = p * p ^ j := by ring
  rw [h2]
  nlinarith

theorem OMA.solution : OMA.R_oeis_a110464_R1.H3 := by
  intro n ε hε hn hn1 hmax
  have hn0 : n ≠ 0 := by omega
  have hσpos : ∀ k : ℕ, k ≠ 0 → (0 : ℝ) < (ArithmeticFunction.sigma 1 k : ℝ) := fun k hk => by
    exact_mod_cast ArithmeticFunction.sigma_pos 1 k hk
  have hrpos : ∀ x : ℕ, x ≠ 0 → (0 : ℝ) < (x : ℝ) ^ (1 + ε) := fun x hx => by
    apply Real.rpow_pos_of_pos
    exact_mod_cast Nat.pos_of_ne_zero hx
  have hcm : ∀ x y : ℕ, ((x * y : ℕ) : ℝ) ^ (1 + ε) = (x : ℝ) ^ (1 + ε) * (y : ℝ) ^ (1 + ε) := by
    intro x y
    push_cast
    exact Real.mul_rpow (by positivity) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · -- 3 divides n
    by_contra h3
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have hpo : Odd p := Odd.of_dvd_nat hn hpn
    have hp3 : p ≠ 3 := by
      rintro rfl
      exact h3 hpn
    have hp5 : 5 ≤ p := by
      have h2 := hp.two_le
      obtain ⟨j, hj⟩ := hpo
      omega
    obtain ⟨m, hm0, hnm, hsplit⟩ := a110464_decomp n p hp hn0
    have ha1 : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn0).1 hpn
    obtain ⟨c, hc⟩ : ∃ c, n.factorization p = c + 1 := ⟨n.factorization p - 1, by omega⟩
    rw [hc] at hnm
    have hnp : n = p * (p ^ c * m) := by rw [hnm]; ring
    have hk0 : p ^ c * m ≠ 0 := by
      intro h
      rw [h, mul_zero] at hnp
      exact hn0 hnp
    have hcop : Nat.Coprime 3 (p ^ c * m) := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      intro h
      apply h3
      rw [hnp]
      exact Dvd.dvd.mul_left h p
    have hko : Odd (3 * (p ^ c * m)) :=
      Odd.mul ⟨1, by norm_num⟩ (Odd.of_dvd_nat hn ⟨p, by rw [hnp]; ring⟩)
    have hk1 : 1 < 3 * (p ^ c * m) := by
      have := Nat.pos_of_ne_zero hk0
      omega
    have h := hmax (3 * (p ^ c * m)) hko hk1
    have e1 : ArithmeticFunction.sigma 1 (3 * (p ^ c * m)) =
        4 * (ArithmeticFunction.sigma 1 (p ^ c) * ArithmeticFunction.sigma 1 m) := by
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, hsplit c,
        show ArithmeticFunction.sigma 1 3 = 4 by decide]
    have e2 : ArithmeticFunction.sigma 1 n =
        ArithmeticFunction.sigma 1 (p ^ (c + 1)) * ArithmeticFunction.sigma 1 m := by
      rw [← hsplit (c + 1), ← hnm]
    have e1R : ((ArithmeticFunction.sigma 1 (3 * (p ^ c * m)) : ℕ) : ℝ) =
        4 * ((ArithmeticFunction.sigma 1 (p ^ c) : ℝ) * (ArithmeticFunction.sigma 1 m : ℝ)) := by
      rw [e1]; push_cast; ring
    have e2R : ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) =
        (ArithmeticFunction.sigma 1 (p ^ (c + 1)) : ℝ) * (ArithmeticFunction.sigma 1 m : ℝ) := by
      rw [e2]; push_cast; ring
    have e3 := a110464_step p c hp
    have e3R : (ArithmeticFunction.sigma 1 (p ^ (c + 1)) : ℝ) ≤
        ((p : ℝ) + 1) * (ArithmeticFunction.sigma 1 (p ^ c) : ℝ) := by
      exact_mod_cast e3
    have e4 : (n : ℝ) ^ (1 + ε) = (p : ℝ) ^ (1 + ε) * ((p ^ c * m : ℕ) : ℝ) ^ (1 + ε) := by
      rw [← hcm p (p ^ c * m), ← hnp]
    rw [e1R, e2R, e4, hcm 3 (p ^ c * m)] at h
    have hC := hσpos (p ^ c) (pow_ne_zero _ hp.ne_zero)
    have hM := hσpos m hm0
    have hK := hrpos (p ^ c * m) hk0
    have hP : (0 : ℝ) < (p : ℝ) ^ (1 + ε) := hrpos p hp.ne_zero
    have hY : (0 : ℝ) < ((3 : ℕ) : ℝ) ^ (1 + ε) := hrpos 3 (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
    have h2 := mul_le_mul_of_nonneg_right e3R
      (le_of_lt (mul_pos (mul_pos hM hY) hK))
    have h1 : (4 * (p : ℝ) ^ (1 + ε)) * ((ArithmeticFunction.sigma 1 (p ^ c) : ℝ) *
        (ArithmeticFunction.sigma 1 m : ℝ) * ((p ^ c * m : ℕ) : ℝ) ^ (1 + ε)) ≤
        (((p : ℝ) + 1) * ((3 : ℕ) : ℝ) ^ (1 + ε)) * ((ArithmeticFunction.sigma 1 (p ^ c) : ℝ) *
        (ArithmeticFunction.sigma 1 m : ℝ) * ((p ^ c * m : ℕ) : ℝ) ^ (1 + ε)) := by
      nlinarith [h, h2]
    have key := le_of_mul_le_mul_right h1 (mul_pos (mul_pos hC hM) hK)
    have hpε : (3 : ℝ) ^ ε < (p : ℝ) ^ ε :=
      Real.rpow_lt_rpow (by norm_num) (by exact_mod_cast (show 3 < p by omega)) hε
    have h3ε : (0 : ℝ) < (3 : ℝ) ^ ε := Real.rpow_pos_of_pos (by norm_num) ε
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    rw [Real.rpow_add hp0, Real.rpow_one, Nat.cast_ofNat, Real.rpow_add (by norm_num),
      Real.rpow_one] at key
    have hp5' : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    nlinarith [mul_pos hp0 (sub_pos.2 hpε), mul_pos (by linarith : (0 : ℝ) < p - 3) h3ε]
  · -- upper neighbour
    intro q hq hqo
    obtain ⟨m, hm0, hnm, hsplit⟩ := a110464_decomp n q hq hn0
    generalize n.factorization q = a at hnm ⊢
    have hk : n * q = q ^ (a + 1) * m := by rw [hnm]; ring
    have hko : Odd (n * q) := hn.mul hqo
    have hk1 : 1 < n * q := by nlinarith [hq.two_le]
    have h := hmax (n * q) hko hk1
    have e1R : ((ArithmeticFunction.sigma 1 (n * q) : ℕ) : ℝ) =
        (ArithmeticFunction.sigma 1 (q ^ (a + 1)) : ℝ) * (ArithmeticFunction.sigma 1 m : ℝ) := by
      rw [hk, hsplit]; push_cast; ring
    have e2 : ArithmeticFunction.sigma 1 n =
        ArithmeticFunction.sigma 1 (q ^ a) * ArithmeticFunction.sigma 1 m := by
      rw [← hsplit a, ← hnm]
    have e2R : ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) =
        (ArithmeticFunction.sigma 1 (q ^ a) : ℝ) * (ArithmeticFunction.sigma 1 m : ℝ) := by
      rw [e2]; push_cast; ring
    rw [e1R, e2R, hcm n q] at h
    have hB := hσpos (q ^ a) (pow_ne_zero _ hq.ne_zero)
    have hM := hσpos m hm0
    have hN := hrpos n hn0
    have hQ := hrpos q hq.ne_zero
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
    rw [div_le_iff₀ hB]
    have h1 : (ArithmeticFunction.sigma 1 (q ^ (a + 1)) : ℝ) *
        ((ArithmeticFunction.sigma 1 m : ℝ) * (n : ℝ) ^ (1 + ε)) ≤
        ((q : ℝ) ^ (1 + ε) * (ArithmeticFunction.sigma 1 (q ^ a) : ℝ)) *
        ((ArithmeticFunction.sigma 1 m : ℝ) * (n : ℝ) ^ (1 + ε)) := by
      nlinarith [h]
    exact le_of_mul_le_mul_right h1 (mul_pos hM hN)
  · -- lower neighbour
    intro q hq hqn hqlt
    obtain ⟨m, hm0, hnm, hsplit⟩ := a110464_decomp n q hq hn0
    have ha1 : 1 ≤ n.factorization q := (hq.dvd_iff_one_le_factorization hn0).1 hqn
    obtain ⟨c, hc⟩ : ∃ c, n.factorization q = c + 1 := ⟨n.factorization q - 1, by omega⟩
    rw [hc] at hnm ⊢
    simp only [Nat.add_sub_cancel]
    have hnq : n = q * (q ^ c * m) := by rw [hnm]; ring
    have hk0 : q ^ c * m ≠ 0 := by
      intro h
      rw [h, mul_zero] at hnq
      exact hn0 hnq
    have hko : Odd (q ^ c * m) := Odd.of_dvd_nat hn ⟨q, by rw [hnq]; ring⟩
    have hk1 : 1 < q ^ c * m := by
      by_contra hle
      have h1 : q ^ c * m = 1 := by omega
      rw [h1, mul_one] at hnq
      omega
    have h := hmax (q ^ c * m) hko hk1
    have e1R : ((ArithmeticFunction.sigma 1 (q ^ c * m) : ℕ) : ℝ) =
        (ArithmeticFunction.sigma 1 (q ^ c) : ℝ) * (ArithmeticFunction.sigma 1 m : ℝ) := by
      rw [hsplit]; push_cast; ring
    have e2 : ArithmeticFunction.sigma 1 n =
        ArithmeticFunction.sigma 1 (q ^ (c + 1)) * ArithmeticFunction.sigma 1 m := by
      rw [← hsplit (c + 1), ← hnm]
    have e2R : ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) =
        (ArithmeticFunction.sigma 1 (q ^ (c + 1)) : ℝ) * (ArithmeticFunction.sigma 1 m : ℝ) := by
      rw [e2]; push_cast; ring
    have e4 : (n : ℝ) ^ (1 + ε) = (q : ℝ) ^ (1 + ε) * ((q ^ c * m : ℕ) : ℝ) ^ (1 + ε) := by
      rw [← hcm q (q ^ c * m), ← hnq]
    rw [e1R, e2R, e4] at h
    have hC := hσpos (q ^ c) (pow_ne_zero _ hq.ne_zero)
    have hM := hσpos m hm0
    have hK := hrpos (q ^ c * m) hk0
    have hQ := hrpos q hq.ne_zero
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
    rw [le_div_iff₀ hC]
    have h1 : ((q : ℝ) ^ (1 + ε) * (ArithmeticFunction.sigma 1 (q ^ c) : ℝ)) *
        ((ArithmeticFunction.sigma 1 m : ℝ) * ((q ^ c * m : ℕ) : ℝ) ^ (1 + ε)) ≤
        (ArithmeticFunction.sigma 1 (q ^ (c + 1)) : ℝ) *
        ((ArithmeticFunction.sigma 1 m : ℝ) * ((q ^ c * m : ℕ) : ℝ) ^ (1 + ε)) := by
      nlinarith [h]
    exact le_of_mul_le_mul_right h1 (mul_pos hM hK)
