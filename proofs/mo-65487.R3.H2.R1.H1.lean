import OMAReductions.R_mo_65487_R3_H2_R1

-- Step mo-65487.R3.H2.R1.H1: hypothesis H1 of reduction mo-65487.R3.H2.R1
-- Credit: @harry-bob
-- H1 := ∀ z : ℕ, z % 3 = 0 → 0 < z → ArithmeticFunction.sigma 1 (2 * z - 1) = 3 * z →     (¬ ∃ p k : ℕ, p.Prime ∧ 2 * z - 1 = p ^ k) → Even z

theorem oddDiv_cast_one (m d : ℕ) (hm : m % 2 = 1) (hd : d ∣ m) : ((d : ℕ) : ZMod 2) = 1 := by
  have ho : Odd d := Odd.of_dvd_nat (Nat.odd_iff.mpr hm) hd
  have h2 : d % 2 = 1 := Nat.odd_iff.mp ho
  rw [← ZMod.natCast_mod, h2]
  rfl

theorem sigma_even_of_not_square (m : ℕ) (hm : m % 2 = 1) (hns : ∀ a : ℕ, a * a ≠ m) :
    Even (ArithmeticFunction.sigma 1 m) := by
  have hm0 : m ≠ 0 := by omega
  have key : ((ArithmeticFunction.sigma 1 m : ℕ) : ZMod 2) = 0 := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
    refine Finset.sum_involution (fun d _ => m / d) ?_ ?_ ?_ ?_
    · intro d hd
      have hd' : d ∣ m := (Nat.mem_divisors.mp hd).1
      rw [oddDiv_cast_one m d hm hd', oddDiv_cast_one m (m / d) hm (Nat.div_dvd_of_dvd hd')]
      rfl
    · intro d hd _ heq
      have hd' : d ∣ m := (Nat.mem_divisors.mp hd).1
      apply hns d
      have h1 : m / d * d = m := Nat.div_mul_cancel hd'
      rw [heq] at h1
      exact h1
    · intro d hd
      have hd' : d ∣ m := (Nat.mem_divisors.mp hd).1
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd', hm0⟩
    · intro d hd
      have hd' : d ∣ m := (Nat.mem_divisors.mp hd).1
      exact Nat.div_div_self hd' hm0
  exact ZMod.natCast_eq_zero_iff_even.mp key

theorem OMA.solution : OMA.R_mo_65487_R3_H2_R1.H1 := by
  intro z hz3 hz0 hsig _
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have hm2 : (2 * z - 1) % 2 = 1 := by omega
  have hns : ∀ a : ℕ, a * a ≠ 2 * z - 1 := by
    intro a ha
    have h1 : (a * a) % 3 = 2 := by omega
    have : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases this with h | h | h <;> simp [Nat.mul_mod, h] at h1
  have hev := sigma_even_of_not_square (2 * z - 1) hm2 hns
  rw [hsig] at hev
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨j, hj⟩ := hev
  omega
