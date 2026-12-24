import OMAReductions.R_oeis_a239963_R2

-- Step oeis-a239963.R2.H1: hypothesis H1 of reduction oeis-a239963.R2
-- Credit: @harry-bob
-- H1 := ∀ p r : ℕ, p.Prime → r.Prime → p = 2*r+1 → 7 < p → p % 8 = 7 →     p % 5 ≠ 2 → p % 5 ≠ 3 → p % 7 ≠ 1 → p % 7 ≠ 2 → p % 7 ≠ 4 →     ∃ k : ℕ, 0 < k ∧ k * (k + 1) / 2 < p ∧       ¬ IsSquare ((k * (k + 1) / 2 : ℕ) : ZMod p) ∧ ((k * (k + 1) / 2 : ℕ) : ZMod p) ≠ -1

namespace OMA.A239963H1Aux

lemma sq_of_mul_sq {F : Type*} [Field F] {a b : F} (hab : IsSquare (a * b)) (ha : IsSquare a)
    (ha0 : a ≠ 0) : IsSquare b := by
  obtain ⟨c, hc⟩ := hab
  obtain ⟨d, hd⟩ := ha
  have hd0 : d ≠ 0 := by
    rintro rfl
    apply ha0
    rw [hd, mul_zero]
  refine ⟨c / d, ?_⟩
  rw [div_mul_div_comm, ← hc, ← hd]
  field_simp

lemma cast_ne_zero {p j : ℕ} (hj : 1 ≤ j) (hjp : j < p) : ((j : ℕ) : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd (by omega) h) (by omega)

end OMA.A239963H1Aux

open OMA.A239963H1Aux in
theorem OMA.solution : OMA.R_oeis_a239963_R2.H1 := by
  intro p r hp hr hpr h7 h8 _ _ _ _ _
  have := Fact.mk hp
  have h2 : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inr h8)
  have hm1 : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hp1 : 1 ≤ p - 1 ∧ ¬ IsSquare (((p - 1 : ℕ)) : ZMod p) := by
    refine ⟨by omega, ?_⟩
    have : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [this]
    exact hm1
  have hex : ∃ j : ℕ, 1 ≤ j ∧ ¬ IsSquare ((j : ℕ) : ZMod p) := ⟨p - 1, hp1⟩
  classical
  obtain ⟨hn1, hnsq⟩ : 1 ≤ Nat.find hex ∧ ¬ IsSquare ((Nat.find hex : ℕ) : ZMod p) :=
    Nat.find_spec hex
  have hnle : Nat.find hex ≤ p - 1 := Nat.find_min' hex hp1
  have hmin : ∀ j, 1 ≤ j → j < Nat.find hex → IsSquare ((j : ℕ) : ZMod p) := by
    intro j hj1 hjn
    by_contra hc
    exact Nat.find_min hex hjn ⟨hj1, hc⟩
  generalize Nat.find hex = n at hn1 hnsq hnle hmin
  have hn2 : 2 ≤ n := by
    by_contra hc
    have : n = 1 := by omega
    apply hnsq
    rw [this, Nat.cast_one]
    exact IsSquare.one
  -- the classical bound n (n - 1) ≤ p
  have hbound : n * (n - 1) ≤ p := by
    have hnd : ¬ n ∣ p := by
      intro hd
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
    have hdm := Nat.div_add_mod p n
    have hml := Nat.mod_lt p (by omega : n > 0)
    have hmp : 0 < p % n := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
    have hqle : p / n ≤ p / 2 := Nat.div_le_div_left hn2 (by norm_num)
    have hmd := Nat.mul_div_le p n
    generalize p / n = q at *
    generalize p % n = s at *
    have key : n * (q + 1) = p + (n - s) := by
      rw [mul_add, mul_one]
      omega
    have hcast : (n : ZMod p) * ((q + 1 : ℕ) : ZMod p) = ((n - s : ℕ) : ZMod p) := by
      rw [← Nat.cast_mul, key, Nat.cast_add, ZMod.natCast_self, zero_add]
    have hrsq := hmin (n - s) (by omega) (by omega)
    rw [← hcast] at hrsq
    by_contra hcon
    have hlt : n * q < n * (n - 1) := by omega
    have hq := Nat.lt_of_mul_lt_mul_left hlt
    have hmsq := hmin (q + 1) (by omega) (by omega)
    have hm0 : ((q + 1 : ℕ) : ZMod p) ≠ 0 := cast_ne_zero (by omega) (by omega)
    apply hnsq
    exact sq_of_mul_sq (by rw [mul_comm]; exact hrsq) hmsq hm0
  have hk : n - 1 + 1 = n := by omega
  have e1 : (n - 1) * (n - 1 + 1) = n * (n - 1) := by rw [hk, mul_comm]
  have hev : 2 * ((n - 1) * (n - 1 + 1) / 2) = (n - 1) * (n - 1 + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (n - 1))
  refine ⟨n - 1, by omega, ?_, ?_, ?_⟩
  · rw [e1]
    omega
  · intro hT
    have h2T := h2.mul hT
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, hev, hk, Nat.cast_mul] at h2T
    have hn1sq := hmin (n - 1) (by omega) (by omega)
    have hn10 : ((n - 1 : ℕ) : ZMod p) ≠ 0 := cast_ne_zero (by omega) (by omega)
    exact hnsq (sq_of_mul_sq h2T hn1sq hn10)
  · intro hT
    have h0 : (((n - 1) * (n - 1 + 1) / 2 + 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, hT, Nat.cast_one, neg_add_cancel]
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by omega) h0
    rw [e1] at this hev
    omega
