import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R2_H1_R1_H2_R1

-- Step LebesgueNagell.lebesgue_nagell.R2.H1.R1.H2.R1.H2: hypothesis H2 of reduction LebesgueNagell.lebesgue_nagell.R2.H1.R1.H2.R1
-- Credit: @harry-bob
-- H2 := ∀ d : ℤ, 1 < d → ¬ (2:ℤ) ∣ d → ¬ (3:ℤ) ∣ d →     ∀ u : Pell.Solution₁ d, 1 < u.x → 0 < u.y →       ∀ q : ℕ, q.Prime → 5 ≤ q →         ∃ r : ℤ, Prime r ∧ r ∣ (u^q).x - 1 ∧ ¬ r ∣ d

namespace OMA.LNH2Aux
open Pell

lemma rec2 {d : ℤ} (u : Solution₁ d) (n : ℕ) :
    (u ^ (n + 2)).x = 2 * u.x * (u ^ (n + 1)).x - (u ^ n).x := by
  have h1 : u ^ (n + 2) = u ^ (n + 1) * u := pow_succ u (n + 1)
  have h2 : u ^ n = u ^ (n + 1) * u⁻¹ := by rw [pow_succ, mul_inv_cancel_right]
  rw [h1, h2, Solution₁.x_mul, Solution₁.x_mul, Solution₁.x_inv, Solution₁.y_inv]
  ring

lemma prod_rule {d : ℤ} (u : Solution₁ d) (a b c e : ℕ) (hc : c = a + b) (he : e = a + 2 * b) :
    2 * (u ^ c).x * (u ^ b).x = (u ^ e).x + (u ^ a).x := by
  subst hc he
  have h1 : u ^ (a + 2 * b) = u ^ (a + b) * u ^ b := by
    rw [← pow_add, show a + b + b = a + 2 * b by ring]
  have h2 : u ^ a = u ^ (a + b) * (u ^ b)⁻¹ := by
    rw [pow_add, mul_inv_cancel_right]
  rw [h1, h2, Solution₁.x_mul, Solution₁.x_mul, Solution₁.x_inv, Solution₁.y_inv]
  ring

lemma key_sq {d : ℤ} (u : Solution₁ d) (m : ℕ) :
    ((u ^ (m + 1)).x - (u ^ m).x) ^ 2 = (u.x - 1) * ((u ^ (2 * m + 1)).x - 1) := by
  have e1 := prod_rule u 0 (m + 1) (m + 1) (2 * m + 2) (by ring) (by ring)
  have e2 := prod_rule u 0 m m (2 * m) (by ring) (by ring)
  have e3 := prod_rule u 1 m (m + 1) (2 * m + 1) (by ring) (by ring)
  have e4 := rec2 u (2 * m)
  simp only [pow_zero, Solution₁.x_one, pow_one] at e1 e2 e3
  have h : 2 * (((u ^ (m + 1)).x - (u ^ m).x) ^ 2) = 2 * ((u.x - 1) * ((u ^ (2 * m + 1)).x - 1)) := by
    linear_combination e1 + e2 - 2 * e3 + e4
  exact mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0) h

lemma telescope {d : ℤ} (u : Solution₁ d) (m : ℕ) :
    (u.x - 1) * (1 + 2 * ∑ j ∈ Finset.range m, (u ^ (j + 1)).x) = (u ^ (m + 1)).x - (u ^ m).x := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show n + 1 + 1 = n + 2 by ring, rec2 u n]
    linear_combination ih

lemma main_id {d : ℤ} (u : Solution₁ d) (hx : 1 < u.x) (m : ℕ) :
    (u ^ (2 * m + 1)).x - 1 = (u.x - 1) * (1 + 2 * ∑ j ∈ Finset.range m, (u ^ (j + 1)).x) ^ 2 := by
  have h1 := telescope u m
  have h2 := key_sq u m
  have hne : u.x - 1 ≠ 0 := by intro h; linarith
  apply mul_left_cancel₀ hne
  linear_combination (-1 : ℤ) * h2 - (((u ^ (m + 1)).x - (u ^ m).x) + (u.x - 1) * (1 + 2 * ∑ j ∈ Finset.range m, (u ^ (j + 1)).x)) * h1

lemma mod_plus {d : ℤ} (u : Solution₁ d) (n : ℕ) :
    (u.x + 1) ∣ (u ^ n).x - (-1) ^ n ∧ (u.x + 1) ∣ (u ^ (n + 1)).x - (-1) ^ (n + 1) := by
  induction n with
  | zero => exact ⟨by simp, ⟨1, by simp⟩⟩
  | succ n ih =>
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := ih
    refine ⟨⟨B, hB⟩, ⟨2 * u.x * B - A - 2 * (-1) ^ n, ?_⟩⟩
    rw [show n + 1 + 1 = n + 2 by ring, rec2 u n]
    linear_combination 2 * u.x * hB - hA

lemma W_plus {d : ℤ} (u : Solution₁ d) (m : ℕ) :
    (u.x + 1) ∣ (1 + 2 * ∑ j ∈ Finset.range m, (u ^ (j + 1)).x) - (-1) ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ := (mod_plus u (n + 1)).1
    refine ⟨A + 2 * B, ?_⟩
    rw [Finset.sum_range_succ]
    linear_combination hA + 2 * hB

lemma mod_minus2 {d : ℤ} (u : Solution₁ d) (n : ℕ) :
    (∃ c : ℤ, (u ^ n).x = 1 + (n:ℤ) ^ 2 * (u.x - 1) + (u.x - 1) ^ 2 * c) ∧
    (∃ c : ℤ, (u ^ (n + 1)).x = 1 + ((n:ℤ) + 1) ^ 2 * (u.x - 1) + (u.x - 1) ^ 2 * c) := by
  induction n with
  | zero => exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  | succ n ih =>
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := ih
    refine ⟨⟨B, by push_cast; exact hB⟩, ⟨2 * B + 2 * ((n:ℤ) + 1) ^ 2 + 2 * (u.x - 1) * B - A, ?_⟩⟩
    rw [show n + 1 + 1 = n + 2 by ring, rec2 u n]
    push_cast
    linear_combination 2 * u.x * hB - hA

lemma W_minus2 {d : ℤ} (u : Solution₁ d) (m : ℕ) :
    ∃ c : ℤ, 3 * (1 + 2 * ∑ j ∈ Finset.range m, (u ^ (j + 1)).x) =
      3 * (2 * (m:ℤ) + 1) + (u.x - 1) * ((m:ℤ) * ((m:ℤ) + 1) * (2 * (m:ℤ) + 1)) +
        3 * (u.x - 1) ^ 2 * c := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨D, hD⟩ := (mod_minus2 u n).2
    refine ⟨C + 2 * D, ?_⟩
    rw [Finset.sum_range_succ]
    push_cast
    linear_combination hC + 6 * hD

lemma W_minus {d : ℤ} (u : Solution₁ d) (m : ℕ) :
    (u.x - 1) ∣ (1 + 2 * ∑ j ∈ Finset.range m, (u ^ (j + 1)).x) - (2 * (m:ℤ) + 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨D, hD⟩ := (mod_minus2 u n).2
    refine ⟨A + 2 * ((n:ℤ) + 1) ^ 2 + 2 * (u.x - 1) * D, ?_⟩
    rw [Finset.sum_range_succ]
    push_cast
    linear_combination hA + 2 * hD

lemma W_ge {d : ℤ} (u : Solution₁ d) (hx : 1 < u.x) (m : ℕ) (hm : 1 ≤ m) :
    2 * (m:ℤ) + 3 ≤ 1 + 2 * ∑ j ∈ Finset.range m, (u ^ (j + 1)).x := by
  induction m, hm using Nat.le_induction with
  | base => simp; linarith
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    have := Solution₁.x_pow_pos (by linarith : 0 < u.x) (n + 1)
    push_cast
    linarith

lemma d_split {d : ℤ} (u : Solution₁ d) {r : ℤ} (hr : Prime r) (hrd : r ∣ d) :
    r ∣ u.x - 1 ∨ r ∣ u.x + 1 := by
  apply hr.dvd_or_dvd
  have : (u.x - 1) * (u.x + 1) = d * u.y ^ 2 := by linear_combination u.prop
  rw [this]
  exact Dvd.dvd.mul_right hrd _

lemma dvd_one_of_dvd_neg_one_pow {a : ℤ} (m : ℕ) (h : a ∣ (-1) ^ m) : a ∣ 1 := by
  rcases neg_one_pow_eq_or ℤ m with e | e <;> rw [e] at h
  · exact h
  · exact dvd_neg.mp h

end OMA.LNH2Aux


open OMA.LNH2Aux in
theorem OMA.solution : OMA.R_LebesgueNagell_lebesgue_nagell_R2_H1_R1_H2_R1.H2 := by
  intro d hd h2 h3 u hux huy q hq hq5
  have hodd : Odd q := hq.odd_of_ne_two (by omega)
  obtain ⟨m, rfl⟩ := hodd
  have hm2 : 2 ≤ m := by omega
  have hQ : Prime (2 * (m:ℤ) + 1) := by
    have := Nat.prime_iff_prime_int.mp hq
    push_cast at this
    exact this
  have hmain := main_id u hux m
  have hWge := W_ge u hux m (by omega)
  have hplus := W_plus u m
  have hminus := W_minus u m
  obtain ⟨C, hC⟩ := W_minus2 u m
  generalize hW : (1 + 2 * ∑ j ∈ Finset.range m, (u ^ (j + 1)).x) = W at *
  have hWdvd : W ∣ (u ^ (2 * m + 1)).x - 1 := ⟨(u.x - 1) * W, by rw [hmain]; ring⟩
  -- a prime of W dividing d must be q
  have keyclaim : ∀ r : ℕ, r.Prime → (r:ℤ) ∣ W → (r:ℤ) ∣ d → r = 2 * m + 1 := by
    intro r hr hrW hrd
    have hr' : Prime (r:ℤ) := Nat.prime_iff_prime_int.mp hr
    rcases d_split u hr' hrd with h | h
    · have h1 := dvd_sub hrW (h.trans hminus)
      rw [sub_sub_cancel] at h1
      have h1' : r ∣ 2 * m + 1 := by exact_mod_cast h1
      exact (Nat.prime_dvd_prime_iff_eq hr hq).mp h1'
    · have h1 := dvd_sub hrW (h.trans hplus)
      rw [sub_sub_cancel] at h1
      have h2' := Int.eq_one_of_dvd_one (by positivity) (dvd_one_of_dvd_neg_one_pow m h1)
      have : r = 1 := by exact_mod_cast h2'
      exact absurd this hr.one_lt.ne'
  have pick : ∀ V : ℤ, 1 < V → V ∣ W → (¬ (2 * (m:ℤ) + 1) ∣ V ∨ ¬ (2 * (m:ℤ) + 1) ∣ d) →
      ∃ r : ℤ, Prime r ∧ r ∣ (u ^ (2 * m + 1)).x - 1 ∧ ¬ r ∣ d := by
    intro V hV1 hVW hcase
    have hne : V.natAbs ≠ 1 := by
      intro h
      have : ((V.natAbs : ℕ) : ℤ) = V := Int.natAbs_of_nonneg (by omega)
      rw [h] at this
      omega
    have hp := Nat.minFac_prime hne
    have h1 : (V.natAbs.minFac : ℤ) ∣ V := Int.natCast_dvd.mpr (Nat.minFac_dvd _)
    refine ⟨(V.natAbs.minFac : ℤ), Nat.prime_iff_prime_int.mp hp, h1.trans (hVW.trans hWdvd), ?_⟩
    intro hrd
    have e := keyclaim _ hp (h1.trans hVW) hrd
    rw [e] at h1 hrd
    push_cast at h1 hrd
    rcases hcase with h | h
    · exact h h1
    · exact h hrd
  by_cases hqd : (2 * (m:ℤ) + 1) ∣ d
  · by_cases hqW : (2 * (m:ℤ) + 1) ∣ W
    · rcases d_split u hQ hqd with hqx | hqx
      · obtain ⟨s, hs⟩ := hqx
        obtain ⟨V, hV⟩ := hqW
        have e : (2 * (m:ℤ) + 1) * (3 * (V - 1)) =
            (2 * (m:ℤ) + 1) * ((2 * (m:ℤ) + 1) * (s * ((m:ℤ) * ((m:ℤ) + 1)) + 3 * s ^ 2 * C)) := by
          rw [hs, hV] at hC
          linear_combination hC
        have key3 : (2 * (m:ℤ) + 1) ∣ 3 * (V - 1) := ⟨_, mul_left_cancel₀ (by positivity) e⟩
        have hV1 : (2 * (m:ℤ) + 1) ∣ V - 1 := by
          rcases hQ.dvd_or_dvd key3 with h | h
          · have := Int.le_of_dvd (by norm_num) h
            omega
          · exact h
        have hVgt : 1 < V := by
          by_contra hcon0
          have hcon : V ≤ 1 := not_lt.mp hcon0
          have : (2 * (m:ℤ) + 1) * V ≤ (2 * (m:ℤ) + 1) * 1 :=
            mul_le_mul_of_nonneg_left hcon (by positivity)
          rw [hV] at hWge
          linarith
        have hnQV : ¬ (2 * (m:ℤ) + 1) ∣ V := by
          intro h
          have h1 := dvd_sub h hV1
          rw [sub_sub_cancel] at h1
          have := Int.le_of_dvd (by norm_num) h1
          omega
        exact pick V hVgt ⟨2 * (m:ℤ) + 1, by rw [hV]; ring⟩ (Or.inl hnQV)
      · exfalso
        have h1 := dvd_sub hqW (hqx.trans hplus)
        rw [sub_sub_cancel] at h1
        have := Int.eq_one_of_dvd_one (by positivity) (dvd_one_of_dvd_neg_one_pow m h1)
        omega
    · exact pick W (by omega) dvd_rfl (Or.inl hqW)
  · exact pick W (by omega) dvd_rfl (Or.inr hqd)
