import OMAReductions.R_oeis_a075791_R1_H2_R1

-- Step oeis-a075791.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a075791.R1.H2.R1
-- Credit: @harry-bob
-- H1 := ∀ d : ℤ, 4 ≤ d → (d%5=1 ∨ d%5=4) →   ∀ c : ℤ, d ∣ c^2-10 → ∃ a b : ℤ, a^2-10*b^2 = -d ∧ d ∣ a-c*b

theorem a075791_thue_aux (n : ℕ) (hn : 1 ≤ n) (c : ℤ) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ (n:ℤ) ∣ x - c*y ∧ x^2 ≤ 3*n ∧ 3*y^2 ≤ n := by
  obtain ⟨A, hA1, hA2⟩ : ∃ A : ℕ, A^2 ≤ 3*n ∧ 3*n < (A+1)^2 :=
    ⟨Nat.sqrt (3*n), Nat.sqrt_le' (3*n), Nat.lt_succ_sqrt' (3*n)⟩
  obtain ⟨B, hB1, hB2⟩ : ∃ B : ℕ, B^2 ≤ n/3 ∧ n/3 < (B+1)^2 :=
    ⟨Nat.sqrt (n/3), Nat.sqrt_le' (n/3), Nat.lt_succ_sqrt' (n/3)⟩
  have hB3 : 3*B^2 ≤ n := by omega
  have hB4 : n < 3*(B+1)^2 := by omega
  have hcard : n < (A+1)*(B+1) := by
    by_contra h
    have h1 : ((A+1)*(B+1))^2 ≤ n^2 := Nat.pow_le_pow_left (not_lt.mp h) 2
    have h2 : 3*n*n < (A+1)^2 * (3*(B+1)^2) := Nat.mul_lt_mul'' hA2 hB4
    nlinarith
  have hn0 : (0:ℤ) < n := by exact_mod_cast (by omega : 0 < n)
  have hst : (Finset.Ico (0:ℤ) n).card < ((Finset.range (A+1)) ×ˢ (Finset.range (B+1))).card := by
    simp only [Int.card_Ico, sub_zero, Int.toNat_natCast, Finset.card_product, Finset.card_range]
    exact hcard
  have hf : Set.MapsTo (fun p : ℕ × ℕ => ((p.1:ℤ) - c * (p.2:ℤ)) % (n:ℤ))
      ↑((Finset.range (A+1)) ×ˢ (Finset.range (B+1))) ↑(Finset.Ico (0:ℤ) n) := by
    intro p _
    simp only [Finset.coe_Ico, Set.mem_Ico]
    exact ⟨Int.emod_nonneg _ hn0.ne', Int.emod_lt_of_pos _ hn0⟩
  obtain ⟨p, hp, q, hq, hpq, hfpq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hst hf
  simp only [Finset.mem_product, Finset.mem_range] at hp hq
  have hA3 : ((A:ℤ))^2 ≤ 3*n := by exact_mod_cast hA1
  have hB5 : 3*((B:ℤ))^2 ≤ n := by exact_mod_cast hB3
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only at hp hq hfpq
  refine ⟨(p1:ℤ) - q1, (p2:ℤ) - q2, ?_, ?_, ?_, ?_⟩
  · by_contra h
    apply hpq
    have h1 : (p1:ℤ) - q1 = 0 := by by_contra h1; exact h (Or.inl h1)
    have h2 : (p2:ℤ) - q2 = 0 := by by_contra h2; exact h (Or.inr h2)
    have e1 : p1 = q1 := by omega
    have e2 : p2 = q2 := by omega
    rw [e1, e2]
  · have h := Int.ModEq.dvd (show Int.ModEq n ((q1:ℤ) - c * (q2:ℤ)) ((p1:ℤ) - c * (p2:ℤ)) from hfpq.symm)
    have e : ((p1:ℤ) - q1) - c*((p2:ℤ) - q2) = ((p1:ℤ) - c * (p2:ℤ)) - ((q1:ℤ) - c * (q2:ℤ)) := by ring
    rw [e]; exact h
  · have h1 : -(A:ℤ) ≤ (p1:ℤ) - q1 := by omega
    have h2 : (p1:ℤ) - q1 ≤ (A:ℤ) := by omega
    nlinarith
  · have h1 : -(B:ℤ) ≤ (p2:ℤ) - q2 := by omega
    have h2 : (p2:ℤ) - q2 ≤ (B:ℤ) := by omega
    nlinarith

theorem a075791_short_aux (n : ℕ) (hn : 4 ≤ n) (h5 : (n:ℤ)%5=1 ∨ (n:ℤ)%5=4) (c : ℤ)
    (hc : (n:ℤ) ∣ c^2-10) : ∃ a b : ℤ, a^2-10*b^2 = -(n:ℤ) ∧ (n:ℤ) ∣ a-c*b := by
  obtain ⟨x, y, hxy, hdiv, hxb, hyb⟩ := a075791_thue_aux n (by omega) c
  have hn0 : (0:ℤ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdiv2 : (n:ℤ) ∣ x^2 - 10*y^2 := by
    have e : x^2 - 10*y^2 = (x - c*y)*(x + c*y) + (c^2-10)*y^2 := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left hdiv _) (dvd_mul_of_dvd_left hc _)
  obtain ⟨k, hk⟩ := hdiv2
  have hk1 : k ≤ 3 := by
    by_contra h
    have h' : (4:ℤ) ≤ k := by omega
    have : (n:ℤ)*4 ≤ n*k := mul_le_mul_of_nonneg_left h' hn0.le
    linarith [sq_nonneg y]
  have hk2 : -3 ≤ k := by
    by_contra h
    have h' : k ≤ (-4:ℤ) := by omega
    have : (n:ℤ)*k ≤ n*(-4) := mul_le_mul_of_nonneg_left h' hn0.le
    linarith [sq_nonneg x]
  have hsq : x^2 % 5 = 0 ∨ x^2 % 5 = 1 ∨ x^2 % 5 = 4 := by
    have e : x^2 % 5 = ((x % 5)^2) % 5 := by rw [pow_two, pow_two, Int.mul_emod]
    rcases (by omega : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4) with h|h|h|h|h <;>
      rw [e, h] <;> norm_num
  interval_cases k
  · omega
  · omega
  · exact ⟨x, y, by linarith, hdiv⟩
  · exfalso
    have : Zsqrtd.Nonsquare 10 := ⟨fun m hm => by
      have : m ≤ 3 := by nlinarith
      interval_cases m <;> omega⟩
    have h0 : x * x = ((10:ℕ):ℤ) * y * y := by push_cast; linarith
    have := Zsqrtd.divides_sq_eq_zero_z h0
    omega
  · refine ⟨3*x + 10*y, x + 3*y, by linear_combination (-1:ℤ) * hk, ?_⟩
    have e : (3*x+10*y) - c*(x+3*y) = (3 - c)*(x - c*y) - (c^2-10)*y := by ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right hdiv _) (dvd_mul_of_dvd_left hc _)
  · omega
  · omega

theorem OMA.solution : OMA.R_oeis_a075791_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a075791_R1_H2_R1.H1
  intro d hd h5 c hc
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0:ℤ) ≤ d)
  exact a075791_short_aux n (by omega) h5 c hc
