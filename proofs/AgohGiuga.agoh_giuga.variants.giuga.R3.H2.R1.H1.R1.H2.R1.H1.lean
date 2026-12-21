import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1_H1_R1_H2_R1

-- Step AgohGiuga.agoh_giuga.variants.giuga.R3.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction AgohGiuga.agoh_giuga.variants.giuga.R3.H2.R1.H1.R1.H2.R1
-- Credit: @harry-bob

open scoped BigOperators

/-- For odd `m`, every `m / r` with `r` a prime factor is odd, so the sum of the `m / r` has the
parity of the number of prime factors. -/
lemma oma_card_even_of_sum_even (m : ℕ) (hodd : Odd m)
    (hD : (∑ r ∈ m.primeFactors, m / r) % 2 = 0) : m.primeFactors.card % 2 = 0 := by
  have h : ∀ r ∈ m.primeFactors, m / r % 2 = 1 := by
    intro r hr
    have hm : m = r * (m / r) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hr)).symm
    rcases Nat.even_or_odd (m / r) with he | ho
    · exfalso
      have hev : Even m := by rw [hm]; exact he.mul_left r
      exact (Nat.not_even_iff_odd.mpr hodd) hev
    · exact Nat.odd_iff.mp ho
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl h] at hD
  simpa [Finset.sum_const, smul_eq_mul] using hD

/-- If `3 ∣ m`, every other prime factor is `2 mod 3` and their number is even, then
`∑ m / r = m / 3 = 2 ^ (k - 1) = 2 (mod 3)`. -/
lemma oma_sum_div_mod_three (m : ℕ) (hm : m ≠ 0) (hsq : Squarefree m) (h3 : 3 ∣ m)
    (hr : ∀ r ∈ m.primeFactors, r = 3 ∨ r % 3 = 2) (hk : m.primeFactors.card % 2 = 0) :
    (∑ r ∈ m.primeFactors, m / r) % 3 = 2 := by
  have h3mem : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hm⟩
  rw [← Finset.add_sum_erase _ _ h3mem]
  have hzero : ∀ r ∈ m.primeFactors.erase 3, m / r % 3 = 0 := by
    intro r hr'
    obtain ⟨hne, hrmem⟩ := Finset.mem_erase.mp hr'
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrmem
    have hdvd : 3 ∣ r * (m / r) := by
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hrmem)]; exact h3
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hdvd with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hrp).mp h).symm hne
    · exact Nat.mod_eq_zero_of_dvd h
  have hsum0 : (∑ r ∈ m.primeFactors.erase 3, m / r) % 3 = 0 := by
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl hzero]; simp
  have hprod : 3 * ∏ r ∈ m.primeFactors.erase 3, r = m :=
    (Finset.mul_prod_erase m.primeFactors (fun r : ℕ => r) h3mem).trans
      (Nat.prod_primeFactors_of_squarefree hsq)
  have hdiv : m / 3 = ∏ r ∈ m.primeFactors.erase 3, r := by omega
  have hpmod : (∏ r ∈ m.primeFactors.erase 3, r) % 3 = 2 ^ (m.primeFactors.card - 1) % 3 := by
    have h2 : ∀ r ∈ m.primeFactors.erase 3, r % 3 = 2 := by
      intro r hr'
      obtain ⟨hne, hrmem⟩ := Finset.mem_erase.mp hr'
      rcases hr r hrmem with h | h
      · exact absurd h hne
      · exact h
    rw [Finset.prod_nat_mod, Finset.prod_congr rfl h2, Finset.prod_const,
      Finset.card_erase_of_mem h3mem]
  have hcard : 1 ≤ m.primeFactors.card := Finset.card_pos.mpr ⟨3, h3mem⟩
  obtain ⟨j, hj⟩ : ∃ j, m.primeFactors.card - 1 = 2 * j + 1 :=
    ⟨(m.primeFactors.card - 2) / 2, by omega⟩
  have h2pow : 2 ^ (m.primeFactors.card - 1) % 3 = 2 := by
    rw [hj, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  rw [Nat.add_mod, hdiv, hsum0, hpmod, h2pow]

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro h j hh1 hodd hsq hj L A M R S T D p q hLh _ _ hconj _ _ _ _ _ _ _ _ h3 _ _ hr3
  obtain ⟨hp, hq, hpq, hrp, hAp, _, hkey, hpd, hqd, _⟩ := hconj
  have hL_def : L = ∑ r ∈ h.primeFactors, h / r := rfl
  have hA_def : A = h - L % h := rfl
  clear_value q p D T S R M A L
  rw [Nat.mod_eq_of_lt hLh] at hA_def
  -- p and q are odd primes above 3
  have h3mem : 3 ∈ h.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, by omega⟩
  have hp3lt : 3 < p := hrp 3 h3mem
  have hq3lt : 3 < q := lt_trans hp3lt hpq
  have hpo : Odd p := hp.odd_of_ne_two (by omega)
  have hqo : Odd q := hq.odd_of_ne_two (by omega)
  -- A is odd, so L = h - A is even and the number of prime factors is even
  have hAodd : Odd A := by
    have hev : Even (A * p * q + 1) := by rw [hkey]; exact (hpo.add_odd hqo).mul_left h
    have hodd' : Odd (A * p * q) := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
    exact (Nat.odd_mul.mp (Nat.odd_mul.mp hodd').1).1
  have hh2 : h % 2 = 1 := Nat.odd_iff.mp hodd
  have hA2 : A % 2 = 1 := Nat.odd_iff.mp hAodd
  have hL2 : L % 2 = 0 := by omega
  have hk : h.primeFactors.card % 2 = 0 := oma_card_even_of_sum_even h hodd (hL_def ▸ hL2)
  have hL3 : L % 3 = 2 := hL_def ▸ oma_sum_div_mod_three h (by omega) hsq h3 hr3 hk
  have hh3 : h % 3 = 0 := by omega
  have hA3 : A % 3 = 1 := by omega
  -- the key identity mod 3
  have hpq3 : p * q % 3 = 2 := by
    have e1 : (A * p * q + 1) % 3 = 0 := by rw [hkey, Nat.mul_mod, hh3, zero_mul, Nat.zero_mod]
    have e2 : A * p * q % 3 = p * q % 3 := by rw [mul_assoc, Nat.mul_mod, hA3, one_mul, Nat.mod_mod]
    omega
  have hp0 : p % 3 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hq0 : q % 3 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hmul := Nat.mul_mod p q 3
  rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with hp1 | hp2
  · have h3d : 3 ∣ A * q - h := dvd_trans (by omega : 3 ∣ p - 1) hpd
    have hAq : h < A * q := lt_of_lt_of_le hAp (Nat.mul_le_mul_left A hpq.le)
    have hAq3 : A * q % 3 = q % 3 := by rw [Nat.mul_mod, hA3, one_mul, Nat.mod_mod]
    omega
  · rcases (by omega : q % 3 = 1 ∨ q % 3 = 2) with hq1 | hq2
    · have h3d : 3 ∣ A * p - h := dvd_trans (by omega : 3 ∣ q - 1) hqd
      have hAp3 : A * p % 3 = p % 3 := by rw [Nat.mul_mod, hA3, one_mul, Nat.mod_mod]
      omega
    · rw [hp2, hq2] at hmul
      omega
