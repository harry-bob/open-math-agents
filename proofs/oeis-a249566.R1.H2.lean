import OMAReductions.R_oeis_a249566_R1

-- Step oeis-a249566.R1.H2: hypothesis H2 of reduction oeis-a249566.R1
-- Credit: @harry-bob
-- H2 := ∀ N : ℕ, ∃ n : ℕ, N < n ∧     (pr (n+5) : ℝ) < (pr n : ℝ) ^ (1 + 1 / (n : ℝ))

open OMA.S_oeis_a249566

lemma not_summable_nth_prime :
    ¬ Summable (fun n : ℕ => 1 / (Nat.nth Nat.Prime n : ℝ)) := by
  intro hs
  apply not_summable_one_div_on_primes
  have hinj := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  rw [← hinj.summable_iff]
  · convert hs using 1
    ext n
    simp [Function.comp, Set.indicator, Nat.prime_nth_prime]
  · intro x hx
    simp only [Set.indicator, Set.mem_ofPred_eq]
    rw [if_neg]
    intro hp
    exact hx ⟨_, Nat.nth_count hp⟩

lemma pr_ge_two (n : ℕ) : (2 : ℝ) ≤ (pr n : ℝ) := by
  have := (Nat.prime_nth_prime (n - 1)).two_le
  unfold pr
  exact_mod_cast this

theorem OMA.solution : OMA.R_oeis_a249566_R1.H2 := by
  intro N
  by_contra hcon
  push Not at hcon
  set L : ℕ → ℝ := fun n => Real.log (pr n : ℝ) with hL
  have log2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have Lpos : ∀ n, Real.log 2 ≤ L n := fun n =>
    Real.log_le_log (by norm_num) (pr_ge_two n)
  have step : ∀ n, N < n → (1 + 1 / (n : ℝ)) * L n ≤ L (n + 5) := by
    intro n hn
    have h := hcon n hn
    have hp : (0 : ℝ) < pr n := by linarith [pr_ge_two n]
    have := Real.log_le_log (Real.rpow_pos_of_pos hp _) h
    rwa [Real.log_rpow hp] at this
  set c : ℝ := Real.log 2 ^ 5 / ((N : ℝ) + 6) with hc
  have cpos : 0 < c := by positivity
  have grow : ∀ n, N < n → c * n ≤ L n ^ 5 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases h : n ≤ N + 5
      · have h1 : (n : ℝ) ≤ N + 6 := by exact_mod_cast (by omega : n ≤ N + 6)
        have h2 : Real.log 2 ^ 5 ≤ L n ^ 5 := pow_le_pow_left₀ log2pos.le (Lpos n) 5
        calc c * n ≤ c * (N + 6) := by gcongr
          _ = Real.log 2 ^ 5 := by rw [hc]; field_simp
          _ ≤ L n ^ 5 := h2
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
        have hm : N < m := by omega
        have ihm := ih m (by omega) hm
        have mpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        have st := step m hm
        have Lm : 0 ≤ L m := le_trans log2pos.le (Lpos m)
        have b1 : ((1 + 1 / (m : ℝ)) * L m) ^ 5 ≤ L (m + 5) ^ 5 :=
          pow_le_pow_left₀ (by positivity) st 5
        have bern : 1 + 5 * (1 / (m : ℝ)) ≤ (1 + 1 / (m : ℝ)) ^ 5 := by
          have h0 : (0:ℝ) ≤ 1 / (m : ℝ) := by positivity
          have := one_add_mul_le_pow (a := 1 / (m : ℝ)) (by linarith) 5
          simpa using this
        have e : c * ((m + 5 : ℕ) : ℝ) = (1 + 5 * (1 / (m : ℝ))) * (c * m) := by
          push_cast; field_simp
        rw [e]
        calc (1 + 5 * (1 / (m : ℝ))) * (c * m) ≤ (1 + 1 / (m : ℝ)) ^ 5 * L m ^ 5 := by
              apply mul_le_mul bern ihm (by positivity) (by positivity)
          _ = ((1 + 1 / (m : ℝ)) * L m) ^ 5 := by ring
          _ ≤ L (m + 5) ^ 5 := b1
  have big : ∀ n, N < n → c ^ 2 * (n : ℝ) ^ 2 / (Nat.factorial 10 : ℝ) ≤ (pr n : ℝ) := by
    intro n hn
    have g := grow n hn
    have hp : (0 : ℝ) < pr n := by linarith [pr_ge_two n]
    have e := Real.pow_div_factorial_le_exp (L n) (le_trans log2pos.le (Lpos n)) 10
    have e2 : Real.exp (L n) = pr n := Real.exp_log hp
    rw [e2] at e
    refine le_trans ?_ e
    gcongr
    calc c ^ 2 * (n : ℝ) ^ 2 = (c * n) ^ 2 := by ring
      _ ≤ (L n ^ 5) ^ 2 := by gcongr
      _ = L n ^ 10 := by ring
  have hs : Summable (fun n : ℕ => 1 / (pr n : ℝ)) := by
    rw [← summable_nat_add_iff (N + 1)]
    have hg : Summable (fun k : ℕ => 1 / (((k + (N + 1) : ℕ) : ℝ)) ^ 2) :=
      (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) (N + 1)).mpr
        (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
      (hg.mul_left ((Nat.factorial 10 : ℝ) / c ^ 2))
    · have := pr_ge_two (k + (N + 1))
      positivity
    · have hb := big (k + (N + 1)) (by omega)
      have hm : (0 : ℝ) < ((k + (N + 1) : ℕ) : ℝ) := by positivity
      have hq : 0 < c ^ 2 * (((k + (N + 1) : ℕ) : ℝ)) ^ 2 / (Nat.factorial 10 : ℝ) := by
        positivity
      calc 1 / (pr (k + (N + 1)) : ℝ)
          ≤ 1 / (c ^ 2 * (((k + (N + 1) : ℕ) : ℝ)) ^ 2 / (Nat.factorial 10 : ℝ)) :=
            one_div_le_one_div_of_le hq hb
        _ = (Nat.factorial 10 : ℝ) / c ^ 2 * (1 / (((k + (N + 1) : ℕ) : ℝ)) ^ 2) := by
            field_simp
  apply not_summable_nth_prime
  have e : (fun n : ℕ => 1 / (Nat.nth Nat.Prime n : ℝ)) = (fun n : ℕ => 1 / (pr (n + 1) : ℝ)) := by
    ext n
    simp [pr]
  rw [e]
  exact (summable_nat_add_iff (f := fun n : ℕ => 1 / (pr n : ℝ)) 1).mpr hs
