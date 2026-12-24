import OMAReductions.R_oeis_a333820_R1_H2_R2

-- Step oeis-a333820.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a333820.R1.H2.R2
-- Credit: @harry-bob
-- H1 := ∀ n : ℕ, 0 < a n → 0 < a (2*n)

-- The argument restates the lemmas bound_arg, count_iff, double_phi and lift_count
-- of the merged reduction oeis-a333820.R1.H2.R2.

namespace OMA.A333820Lift

open OMA.S_oeis_a333820

/-- Every prime factor of x is at most b+1, since p-1 divides phi(x). -/
theorem bound_arg' {x b : ℕ} (hx : 0 < x) (hb : x.totient ≤ b) :
    x ≤ b * ∏ i ∈ Finset.Icc 1 (b+1), i := by
  have hsub : x.primeFactors ⊆ Finset.Icc 1 (b+1) := by
    intro p hp
    obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hle := Nat.le_of_dvd (Nat.totient_pos.mpr hx) (Nat.totient_dvd_of_dvd hd)
    rw [Nat.totient_prime h] at hle
    exact Finset.mem_Icc.mpr ⟨h.pos, by omega⟩
  have hpos : 0 < ∏ p ∈ x.primeFactors, (p - 1) := by
    apply Finset.prod_pos
    intro p hp
    have := (Nat.mem_primeFactors.mp hp).1.two_le
    omega
  refine (Nat.le_mul_of_pos_right x hpos).trans ?_
  rw [← Nat.totient_mul_prod_primeFactors]
  exact Nat.mul_le_mul hb (Finset.prod_le_prod_of_subset_of_one_le hsub
    (fun _ _ => Nat.zero_le _) (fun _ hi _ => (Finset.mem_Icc.mp hi).1))

theorem count_iff' (n : ℕ) : 0 < a n ↔
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ q.totient + r.totient = 2 * n := by
  let B := (2*n) * ∏ i ∈ Finset.Icc 1 (2*n+1), i
  have hf : {x : ℕ × ℕ | 0 < x.1 ∧ x.1 ≤ x.2 ∧
      x.1.totient + x.2.totient = 2 * n}.Finite := by
    apply ((Set.finite_Iic B).prod (Set.finite_Iic B)).subset
    rintro ⟨q,r⟩ ⟨hq, hqr, he⟩
    change q.totient + r.totient = 2 * n at he
    exact ⟨bound_arg' hq (by dsimp; omega), bound_arg' (hq.trans_le hqr) (by dsimp; omega)⟩
  unfold a
  rw [Set.ncard_pos hf]
  constructor
  · rintro ⟨⟨q,r⟩, hq, hqr, he⟩
    exact ⟨q, r, hq, hq.trans_le hqr, he⟩
  · rintro ⟨q, r, hq, hr, he⟩
    rcases le_total q r with h|h
    · exact ⟨(q,r), hq, h, he⟩
    · exact ⟨(r,q), hr, h, (Nat.add_comm _ _).trans he⟩

theorem double_phi' (q : ℕ) (hq : 0 < q) : ∃ r : ℕ, 0 < r ∧ r.totient = 2 * q.totient := by
  rcases Nat.even_or_odd q with h|h
  · exact ⟨2*q, by omega, Nat.totient_two_mul_of_even h⟩
  · refine ⟨2*(2*q), by omega, ?_⟩
    rw [Nat.totient_two_mul_of_even (show Even (2*q) from ⟨q, by omega⟩),
      Nat.totient_two_mul_of_odd h]

end OMA.A333820Lift

theorem OMA.solution : OMA.R_oeis_a333820_R1_H2_R2.H1 := by
  intro n h
  obtain ⟨q, r, hq, hr, he⟩ := (OMA.A333820Lift.count_iff' n).mp h
  obtain ⟨s, hs, h1⟩ := OMA.A333820Lift.double_phi' q hq
  obtain ⟨t, ht, h2⟩ := OMA.A333820Lift.double_phi' r hr
  exact (OMA.A333820Lift.count_iff' _).mpr ⟨s, t, hs, ht, by omega⟩
