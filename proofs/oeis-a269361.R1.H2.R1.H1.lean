import OMAReductions.R_oeis_a269361_R1_H2_R1
-- Step oeis-a269361.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a269361.R1.H2.R1
-- Credit: @harry-bob
-- H1 := let m := fun x : ℕ => sInf {y : ℕ | 0 < y ∧ IsFibbinary (x*y)}   ∀ k : ℕ, 2 ≤ k →     let B := 4^k     m (3*B+1) = (4*B-1)/3 ∧ IsFibbinary ((4*B-1)/3) ∧ m (6*B+1) = 3*B+1

open OMA.S_oeis_a269361

namespace FibH1

theorem fib_mod4 {z : ℕ} (h : IsFibbinary z) : z % 4 ≠ 3 := by
  intro h3
  apply h 0
  have e0 : z.testBit 0 = (z % 2 ^ 2).testBit 0 := by
    rw [Nat.testBit_mod_two_pow]; simp
  have e1 : z.testBit (0 + 1) = (z % 2 ^ 2).testBit 1 := by
    rw [Nat.testBit_mod_two_pow]; simp
  rw [e0, e1, show (2:ℕ) ^ 2 = 4 by norm_num, h3]
  decide

theorem fib_div {z : ℕ} (h : IsFibbinary z) (j : ℕ) : IsFibbinary (z / 2 ^ j) := by
  intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, show i + 1 + j = (i + j) + 1 by omega]
  exact h (i + j)

theorem fib_mod {z : ℕ} (h : IsFibbinary z) (j : ℕ) : IsFibbinary (z % 2 ^ j) := by
  intro i hi
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at hi
  simp only [Bool.and_eq_true] at hi
  exact h i ⟨hi.1.2, hi.2.2⟩

theorem fib_of_lt_two {x : ℕ} (hx : x < 2) : IsFibbinary x := by
  intro i hi
  have : x.testBit (i + 1) = false := Nat.testBit_eq_false_of_lt (by
    calc x < 2 := hx
      _ = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [this] at hi
  exact Bool.false_ne_true hi.2

theorem fib_glue {a b : ℕ} (j : ℕ) (ha : IsFibbinary a) (hb : IsFibbinary b) (hlt : b < 2 ^ j) :
    IsFibbinary (2 ^ (j + 1) * a + b) := by
  have hlt' : b < 2 ^ (j + 1) :=
    lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
  intro i hi
  rw [Nat.testBit_two_pow_mul_add a hlt', Nat.testBit_two_pow_mul_add a hlt'] at hi
  by_cases h1 : i + 1 < j + 1
  · rw [if_pos (by omega), if_pos h1] at hi
    exact hb i hi
  · by_cases h2 : i < j + 1
    · rw [if_pos h2, if_neg h1] at hi
      have : i = j := by omega
      subst this
      rw [Nat.testBit_eq_false_of_lt hlt] at hi
      exact Bool.false_ne_true hi.1
    · rw [if_neg h2, if_neg h1] at hi
      apply ha (i - (j + 1))
      rw [show i + 1 - (j + 1) = (i - (j + 1)) + 1 by omega] at hi
      exact hi

theorem fib_split {P h r : ℕ} (j : ℕ) (hP : P = 2 ^ j) (hr : r < P)
    (hz : IsFibbinary (P * h + r)) : IsFibbinary h ∧ IsFibbinary r := by
  have hpos : 0 < P := by rw [hP]; positivity
  have hd : (P * h + r) / P = h := by
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hr, add_zero]
  have hm : (P * h + r) % P = r := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  constructor
  · have := fib_div hz j
    rwa [← hP, hd] at this
  · have := fib_mod hz j
    rwa [← hP, hm] at this

theorem not_fib_three_mul_pow {i o : ℕ} (ho : o % 4 = 1) : ¬ IsFibbinary (3 * (2 ^ i * o)) := by
  intro h
  have h2 := fib_div h i
  rw [show 3 * (2 ^ i * o) = 2 ^ i * (3 * o) by ring,
    Nat.mul_div_cancel_left _ (by positivity)] at h2
  exact fib_mod4 h2 (by omega)

theorem odd_part_of_fib {w : ℕ} (hw : 0 < w) (h : IsFibbinary w) :
    ∃ i o, w = 2 ^ i * o ∧ o % 4 = 1 := by
  obtain ⟨i, o, hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hw.ne'
  refine ⟨i, o, rfl, ?_⟩
  have h2 := fib_div h i
  rw [Nat.mul_div_cancel_left _ (by positivity)] at h2
  have := fib_mod4 h2
  rcases hodd with ⟨c, rfl⟩
  omega

theorem not_fib_three_mul {w : ℕ} (hw : 0 < w) (h : IsFibbinary w) : ¬ IsFibbinary (3 * w) := by
  obtain ⟨i, o, rfl, ho⟩ := odd_part_of_fib hw h
  exact not_fib_three_mul_pow ho

theorem four_pow_eq (K : ℕ) : (4 : ℕ) ^ K = 2 ^ (2 * K) := by
  rw [pow_mul]; norm_num

theorem not_fib_three_mul_shift {K t : ℕ} (ht : IsFibbinary t) (hlt : t < 4 ^ K) :
    ¬ IsFibbinary (3 * (2 * 4 ^ K + t)) := by
  have h4 := four_pow_eq K
  have hfib : IsFibbinary (2 * 4 ^ K + t) := by
    have : 2 * 4 ^ K + t = 2 ^ (2 * K + 1) * 1 + t := by rw [h4, pow_succ]; ring
    rw [this]
    exact fib_glue (2 * K) (fib_of_lt_two (by norm_num)) ht (h4 ▸ hlt)
  exact not_fib_three_mul (by positivity) hfib

theorem not_fib_G : ∀ k r : ℕ, r < 4 ^ k → IsFibbinary r →
    ¬ IsFibbinary (6 * 4 ^ k + 3 * r + 1) := by
  intro k
  induction k with
  | zero =>
    intro r hr _ h
    have : r = 0 := by simpa using hr
    subst this
    exact fib_mod4 h (by norm_num)
  | succ k ih =>
    intro r hr hrf h
    have hr4 := fib_mod4 hrf
    have hB : (4:ℕ) ^ (k + 1) = 4 * 4 ^ k := by ring
    rw [hB] at hr h
    have hdiv := fib_div h 2
    have hrdiv : IsFibbinary (r / 4) := by
      have := fib_div hrf 2; simpa using this
    have hmod : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have e : (6 * (4 * 4 ^ k) + 3 * r + 1) / 2 ^ 2 = 3 * (2 * 4 ^ k + r / 4) := by
        rw [show (2:ℕ) ^ 2 = 4 by norm_num]; omega
      rw [e] at hdiv
      exact not_fib_three_mul_shift hrdiv (by omega) hdiv
    · have e : (6 * (4 * 4 ^ k) + 3 * r + 1) / 2 ^ 2 = 6 * 4 ^ k + 3 * (r / 4) + 1 := by
        rw [show (2:ℕ) ^ 2 = 4 by norm_num]; omega
      rw [e] at hdiv
      exact ih (r / 4) (by omega) hrdiv hdiv
    · exact fib_mod4 h (by omega)

theorem fib_ones : ∀ k : ℕ, IsFibbinary ((4 * 4 ^ k - 1) / 3)
  | 0 => fib_of_lt_two (by norm_num)
  | k + 1 => by
    have h3 : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    have e : (4 * 4 ^ (k + 1) - 1) / 3 = 2 ^ (1 + 1) * ((4 * 4 ^ k - 1) / 3) + 1 := by
      rw [pow_succ, show (2:ℕ) ^ (1 + 1) = 4 by norm_num]; omega
    rw [e]
    exact fib_glue 1 (fib_ones k) (fib_of_lt_two (by norm_num)) (by norm_num)

theorem sInf_eq_of {x Y : ℕ} (hY : 0 < Y ∧ IsFibbinary (x * Y))
    (hmin : ∀ y, 0 < y → y < Y → ¬ IsFibbinary (x * y)) :
    sInf {y : ℕ | 0 < y ∧ IsFibbinary (x * y)} = Y := by
  apply le_antisymm (Nat.sInf_le hY)
  apply le_csInf ⟨Y, hY⟩
  intro y hy
  by_contra hlt
  exact hmin y hy.1 (by omega) hy.2

theorem min1 (k : ℕ) : ∀ y, 0 < y → y < (4 * 4 ^ k - 1) / 3 →
    ¬ IsFibbinary ((3 * 4 ^ k + 1) * y) := by
  intro y hy0 hy h
  have h4 := four_pow_eq k
  have hBpos : 0 < 4 ^ k := by positivity
  have h3 : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  by_cases hyB : y < 4 ^ k
  · have e : (3 * 4 ^ k + 1) * y = 4 ^ k * (3 * y) + y := by ring
    rw [e] at h
    obtain ⟨f1, f2⟩ := fib_split (2 * k) h4 hyB h
    exact not_fib_three_mul hy0 f2 f1
  · obtain ⟨c, hc⟩ : ∃ c, 4 ^ k = 3 * c + 1 := ⟨4 ^ k / 3, by omega⟩
    have hy' : y ≤ 4 * c := by omega
    have e : (3 * 4 ^ k + 1) * y / 2 ^ (4 * k) = 3 := by
      have h44 : (2:ℕ) ^ (4 * k) = 4 ^ k * 4 ^ k := by
        rw [h4, ← pow_add]; ring_nf
      rw [h44]
      apply Nat.div_eq_of_lt_le
      · have hyB' : 4 ^ k ≤ y := Nat.le_of_not_lt hyB
        nlinarith
      · rw [hc]
        nlinarith [Nat.mul_le_mul_left (9 * c + 4) hy']
    have := fib_div h (4 * k)
    rw [e] at this
    exact fib_mod4 this (by norm_num)

theorem mem1 (K : ℕ) : IsFibbinary ((3 * 4 ^ (K + 1) + 1) * ((4 * 4 ^ (K + 1) - 1) / 3)) := by
  have h3 : 4 ^ K % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  obtain ⟨d, hd⟩ : ∃ d, 4 ^ K = 3 * d + 1 := ⟨4 ^ K / 3, by omega⟩
  have hB : (4:ℕ) ^ (K + 1) = 4 * 4 ^ K := by ring
  have e1 : (4 * 4 ^ (K + 1) - 1) / 3 = 16 * d + 5 := by rw [hB]; omega
  have e2 : (4 * 4 ^ K - 1) / 3 = 4 * d + 1 := by omega
  have h4 := four_pow_eq K
  have e3 : (2:ℕ) ^ (4 * (K + 1) + 1 + 1) = 64 * 4 ^ K * 4 ^ K := by
    rw [h4]; ring
  have e : (3 * 4 ^ (K + 1) + 1) * ((4 * 4 ^ (K + 1) - 1) / 3)
      = 2 ^ (4 * (K + 1) + 1 + 1) * 1 + (4 * 4 ^ K - 1) / 3 := by
    rw [e1, e2, e3, hB, hd]; ring
  rw [e]
  apply fib_glue _ (fib_of_lt_two (by norm_num)) (fib_ones K)
  have : (4 * 4 ^ K - 1) / 3 < 2 ^ (2 * K + 2) := by
    rw [show (2:ℕ) ^ (2 * K + 2) = 4 * 2 ^ (2 * K) by ring, ← h4]; omega
  exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem fib_nine : IsFibbinary 9 := by
  have := fib_glue 2 (a := 1) (b := 1) (fib_of_lt_two (by norm_num)) (fib_of_lt_two (by norm_num))
    (by norm_num)
  simpa using this

theorem mem2 (K : ℕ) (hK : 1 ≤ K) :
    IsFibbinary ((6 * 4 ^ (K + 1) + 1) * (3 * 4 ^ (K + 1) + 1)) := by
  have h4 := four_pow_eq K
  have hX : 4 ≤ 4 ^ K := by
    calc (4:ℕ) = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have e : (6 * 4 ^ (K + 1) + 1) * (3 * 4 ^ (K + 1) + 1)
      = 2 ^ (4 * K + 4 + 1) * 9 + (2 ^ (2 * K + 1 + 1) * 9 + 1) := by
    have a1 : (2:ℕ) ^ (4 * K + 4 + 1) = 32 * 4 ^ K * 4 ^ K := by rw [h4]; ring
    have a2 : (2:ℕ) ^ (2 * K + 1 + 1) = 4 * 4 ^ K := by rw [h4]; ring
    rw [a1, a2]; ring
  rw [e]
  have hb : IsFibbinary (2 ^ (2 * K + 1 + 1) * 9 + 1) :=
    fib_glue _ fib_nine (fib_of_lt_two (by norm_num)) (Nat.one_lt_two_pow (by omega))
  apply fib_glue _ fib_nine hb
  have a3 : (2:ℕ) ^ (4 * K + 4) = 16 * 4 ^ K * 4 ^ K := by rw [h4]; ring
  have a2 : (2:ℕ) ^ (2 * K + 1 + 1) = 4 * 4 ^ K := by rw [h4]; ring
  rw [a3, a2]
  nlinarith

theorem min2 (K : ℕ) (_hK : 1 ≤ K) : ∀ y, 0 < y → y < 3 * 4 ^ (K + 1) + 1 →
    ¬ IsFibbinary ((6 * 4 ^ (K + 1) + 1) * y) := by
  intro y hy0 hy h
  have h4 := four_pow_eq (K + 1)
  have hB : (4:ℕ) ^ (K + 1) = 4 * 4 ^ K := by ring
  have hXpos : 0 < 4 ^ K := by positivity
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ^ (K + 1) ∧ y = 4 ^ (K + 1) * q + r :=
    ⟨y / 4 ^ (K + 1), y % 4 ^ (K + 1), Nat.mod_lt _ (by positivity),
      (Nat.div_add_mod y (4 ^ (K + 1))).symm⟩
  have hq : q ≤ 3 := by
    by_contra hq
    have hq' : 4 ≤ q := by omega
    have : 4 ^ (K + 1) * 4 ≤ 4 ^ (K + 1) * q := Nat.mul_le_mul_left _ hq'
    omega
  have e : (6 * 4 ^ (K + 1) + 1) * (4 ^ (K + 1) * q + r)
      = 4 ^ (K + 1) * (6 * (4 ^ (K + 1) * q + r) + q) + r := by ring
  rw [e] at h
  obtain ⟨fh, fr⟩ := fib_split (2 * (K + 1)) h4 hr h
  interval_cases q
  · -- q = 0
    simp only [mul_zero, zero_add, add_zero] at fh fr hy0
    have := fib_div fh 1
    rw [show 6 * r = 2 ^ 1 * (3 * r) by ring, Nat.mul_div_cancel_left _ (by norm_num)] at this
    exact not_fib_three_mul hy0 fr this
  · -- q = 1
    have hodd := fib_mod4 fh
    rw [hB] at hodd hr
    have hreven : r % 2 = 0 := by omega
    have hrlt : r < 2 * 4 ^ K := by
      by_contra hge
      obtain ⟨t, rfl⟩ : ∃ t, r = 2 * 4 ^ K + t := ⟨r - 2 * 4 ^ K, by omega⟩
      have hP : (2:ℕ) ^ (2 * K + 1) = 2 * 4 ^ K := by rw [pow_succ, four_pow_eq]; ring
      have e2 : 4 ^ (K + 1) * (6 * (4 ^ (K + 1) * 1 + (2 * 4 ^ K + t)) + 1) + (2 * 4 ^ K + t)
          = 2 ^ (2 * K + 1) * (2 * (6 * (4 ^ (K + 1) * 1 + (2 * 4 ^ K + t)) + 1) + 1) + t := by
        rw [hP, hB]; ring
      have := fib_div h (2 * K + 1)
      rw [e2, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (by rw [hP]; omega),
        add_zero] at this
      exact fib_mod4 this (by omega)
    have hs : IsFibbinary (r / 2) := by
      have := fib_div fr 1; simpa using this
    have e3 : (6 * (4 ^ (K + 1) * 1 + r) + 1) / 2 ^ 2 = 3 * (2 * 4 ^ K + r / 2) := by
      rw [hB, show (2:ℕ) ^ 2 = 4 by norm_num]; omega
    have := fib_div fh 2
    rw [e3] at this
    exact not_fib_three_mul_shift hs (by omega) this
  · -- q = 2
    have := fib_div fh 1
    rw [show 6 * (4 ^ (K + 1) * 2 + r) + 2 = 2 ^ 1 * (6 * 4 ^ (K + 1) + 3 * r + 1) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)] at this
    exact not_fib_G (K + 1) r hr fr this
  · -- q = 3
    have hr0 : r = 0 := by omega
    subst hr0
    exact fib_mod4 fh (by rw [hB]; omega)

theorem assembled : ∀ k : ℕ, 2 ≤ k →
    sInf {y : ℕ | 0 < y ∧ IsFibbinary ((3 * 4 ^ k + 1) * y)} = (4 * 4 ^ k - 1) / 3 ∧
    IsFibbinary ((4 * 4 ^ k - 1) / 3) ∧
    sInf {y : ℕ | 0 < y ∧ IsFibbinary ((6 * 4 ^ k + 1) * y)} = 3 * 4 ^ k + 1 := by
  intro k hk
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  refine ⟨?_, FibH1.fib_ones (K + 1), ?_⟩
  · apply FibH1.sInf_eq_of
    · refine ⟨?_, FibH1.mem1 K⟩
      have : 1 ≤ 4 ^ (K + 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    · exact FibH1.min1 (K + 1)
  · apply FibH1.sInf_eq_of
    · exact ⟨by positivity, FibH1.mem2 K (by omega)⟩
    · exact FibH1.min2 K (by omega)

end FibH1

theorem OMA.solution : OMA.R_oeis_a269361_R1_H2_R1.H1 := by
  intro k hk B
  exact FibH1.assembled k hk
