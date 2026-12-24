import OMAReductions.R_Erdos312_erdos_312_R1_H1_R2

-- Step Erdos312.erdos_312.R1.H1.R2.H1: hypothesis H1 of reduction Erdos312.erdos_312.R1.H1.R2
-- Credit: @harry-bob
-- H1 := ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 1 ≤ t → ∀ A : Multiset ℕ,     (∀ p ∈ A, Nat.Prime p ∧ (p : ℝ) < Real.exp t ∧ A.count p < p ∧       ((p : ℝ) ≤ t ∨ (A.count p : ℝ) ≤ Real.log p)) →     (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ D * t

open Finset

namespace E312H1

theorem block (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (k : ℕ) :
    ∑ p ∈ T.filter (fun p => Nat.log 2 p = k), Real.log p / p ≤ 2 * Real.log 4 := by
  set F := T.filter (fun p => Nat.log 2 p = k) with hF
  have hlow : ∀ p ∈ F, (2:ℝ) ^ k ≤ p := by
    intro p hp
    rw [hF, mem_filter] at hp
    have := Nat.pow_log_le_self 2 (hT p hp.1).ne_zero
    rw [hp.2] at this
    exact_mod_cast this
  have hhigh : ∀ p ∈ F, p ≤ 2 ^ (k + 1) := by
    intro p hp
    rw [hF, mem_filter] at hp
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
    rw [hp.2] at this
    exact this.le
  have h1 : ∑ p ∈ F, Real.log p / p ≤ ∑ p ∈ F, Real.log p / 2 ^ k := by
    apply sum_le_sum
    intro p hp
    have hp' := hT p (mem_filter.mp hp).1
    exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) (by positivity) (hlow p hp)
  have h2 : ∑ p ∈ F, Real.log p ≤ Chebyshev.theta (2 ^ (k + 1)) := by
    rw [Chebyshev.theta]
    have hc : ((2:ℝ) ^ (k + 1)) = ((2 ^ (k + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [hc, Nat.floor_natCast]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have hp' := hT p (mem_filter.mp hp).1
      simp only [mem_filter, mem_Ioc]
      exact ⟨⟨hp'.pos, hhigh p hp⟩, hp'⟩
    · intro p _ _
      exact Real.log_natCast_nonneg p
  have h3 := Chebyshev.theta_le_log4_mul_x (x := (2:ℝ) ^ (k + 1)) (by positivity)
  calc ∑ p ∈ F, Real.log p / p ≤ ∑ p ∈ F, Real.log p / 2 ^ k := h1
    _ = (∑ p ∈ F, Real.log p) / 2 ^ k := by rw [sum_div]
    _ ≤ (Real.log 4 * 2 ^ (k + 1)) / 2 ^ k := by gcongr; linarith
    _ = 2 * Real.log 4 := by rw [pow_succ]; field_simp

theorem logsum (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (K : ℕ)
    (hK : ∀ p ∈ T, Nat.log 2 p ≤ K) :
    ∑ p ∈ T, Real.log p / p ≤ (K + 1) * (2 * Real.log 4) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => Nat.log 2 p) (t := range (K + 1))
    (fun p hp => mem_range.mpr (Nat.lt_succ_of_le (hK p hp)))]
  calc ∑ k ∈ range (K + 1), ∑ p ∈ T with Nat.log 2 p = k, Real.log p / p
      ≤ ∑ k ∈ range (K + 1), 2 * Real.log 4 := sum_le_sum (fun k _ => block T hT k)
    _ = (K + 1) * (2 * Real.log 4) := by simp

theorem main312 : ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 1 ≤ t → ∀ A : Multiset ℕ,
    (∀ p ∈ A, Nat.Prime p ∧ (p : ℝ) < Real.exp t ∧ A.count p < p ∧
      ((p : ℝ) ≤ t ∨ (A.count p : ℝ) ≤ Real.log p)) →
    (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ D * t := by
  refine ⟨8, by norm_num, ?_⟩
  intro t ht A hA
  set T := A.toFinset with hTdef
  have hTp : ∀ p ∈ T, p.Prime := fun p hp => (hA p (Multiset.mem_toFinset.mp hp)).1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K := ⌊t / Real.log 2⌋₊ with hKdef
  have hK : ∀ p ∈ T, Nat.log 2 p ≤ K := by
    intro p hp
    have hpA := hA p (Multiset.mem_toFinset.mp hp)
    apply Nat.le_floor
    rw [le_div_iff₀ hlog2]
    have h1 : (2:ℝ) ^ (Nat.log 2 p) ≤ p := by
      exact_mod_cast Nat.pow_log_le_self 2 hpA.1.ne_zero
    have h2 : Real.log ((2:ℝ) ^ (Nat.log 2 p)) ≤ Real.log p := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 : Real.log p < t := by
      rw [← Real.log_exp t]
      exact Real.log_lt_log (by exact_mod_cast hpA.1.pos) hpA.2.1
    linarith
  have hKle : (K : ℝ) ≤ t / Real.log 2 := Nat.floor_le (div_nonneg (by linarith) hlog2.le)
  have hsum : (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum = ∑ p ∈ T, (A.count p : ℝ) * (p : ℝ)⁻¹ := by
    rw [Finset.sum_multiset_map_count]
    simp [nsmul_eq_mul, hTdef]
  have hpt : ∀ p ∈ T, (A.count p : ℝ) * (p : ℝ)⁻¹ ≤
      (if (p : ℝ) ≤ t then 1 else 0) + Real.log p / p := by
    intro p hp
    obtain ⟨hpr, _, hcnt, hor⟩ := hA p (Multiset.mem_toFinset.mp hp)
    have hp0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
    have hlogp : 0 ≤ Real.log p / p := div_nonneg (Real.log_natCast_nonneg p) hp0.le
    split_ifs with hle
    · have : (A.count p : ℝ) * (p : ℝ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hp0]
        exact_mod_cast hcnt.le
      linarith
    · have hc : (A.count p : ℝ) ≤ Real.log p := hor.resolve_left hle
      rw [zero_add, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr hp0.le)
  have hsmall : ∑ p ∈ T, (if (p : ℝ) ≤ t then (1:ℝ) else 0) ≤ t := by
    rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
    have hsub : T.filter (fun p : ℕ => (p : ℝ) ≤ t) ⊆ Finset.Icc 1 ⌊t⌋₊ := by
      intro p hp
      rw [mem_filter] at hp
      rw [mem_Icc]
      exact ⟨(hTp p hp.1).one_lt.le, Nat.le_floor hp.2⟩
    have := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    calc ((T.filter (fun p : ℕ => (p : ℝ) ≤ t)).card : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast this
      _ ≤ t := Nat.floor_le (by linarith)
  have hbig := logsum T hTp K hK
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2 : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
  rw [hsum]
  calc ∑ p ∈ T, (A.count p : ℝ) * (p : ℝ)⁻¹
      ≤ ∑ p ∈ T, ((if (p : ℝ) ≤ t then 1 else 0) + Real.log p / p) := sum_le_sum hpt
    _ = ∑ p ∈ T, (if (p : ℝ) ≤ t then (1:ℝ) else 0) + ∑ p ∈ T, Real.log p / p :=
        sum_add_distrib
    _ ≤ t + (K + 1) * (2 * Real.log 4) := add_le_add hsmall hbig
    _ ≤ 8 * t := by
        rw [hlog4]
        have hA1 : (K:ℝ) + 1 ≤ t / Real.log 2 + 1 := by linarith
        have hA2 : ((K:ℝ) + 1) * (2 * (2 * Real.log 2)) ≤ (t / Real.log 2 + 1) * (4 * Real.log 2) := by
          nlinarith
        have hA3 : (t / Real.log 2 + 1) * (4 * Real.log 2) = 4 * t + 4 * Real.log 2 := by
          field_simp
        nlinarith

end E312H1

theorem OMA.solution : OMA.R_Erdos312_erdos_312_R1_H1_R2.H1 := by
  exact E312H1.main312
