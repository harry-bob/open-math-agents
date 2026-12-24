import OMAReductions.R_Erdos854_erdos_854_parts_ii_R2_H2_R1

-- Step Erdos854.erdos_854.parts.ii.R2.H2.R1.H2: hypothesis H2 of reduction Erdos854.erdos_854.parts.ii.R2.H2.R1
-- Credit: @harry-bob
-- H2 := ∀ k d : ℕ, 2 < d → ∀ g : ℕ → ℕ,     (∀ p ∈ (kthPrimorial k).primeFactors, g p ≠ 0 ∧ g p ≠ d % p ∧ g p < p) →     (∀ x, 0 < x → x < d → ∃ p ∈ (kthPrimorial k).primeFactors, g p = x % p) →     d ∈ gapSet (kthPrimorial k)

open Erdos854

theorem consec_mem_zip {a b : ℕ} : ∀ L : List ℕ, L.Pairwise (· < ·) → a ∈ L → b ∈ L → a < b →
    (∀ c ∈ L, a < c → b ≤ c) → b - a ∈ List.zipWith (fun a b => b - a) L L.tail
  | [], _, ha, _, _, _ => by simp at ha
  | x :: xs, hL, ha, hb, hab, hnext => by
    rw [List.pairwise_cons] at hL
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := by
        rcases List.mem_cons.mp hb with rfl | h
        · exact absurd hab (lt_irrefl _)
        · exact h
      cases xs with
      | nil => simp at hb'
      | cons y ys =>
        have hy : a < y := hL.1 y List.mem_cons_self
        have hby : b ≤ y := hnext y (List.mem_cons_of_mem _ List.mem_cons_self) hy
        have hyb : y ≤ b := by
          rcases List.mem_cons.mp hb' with rfl | h
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hL.2).1 b h).le
        have hbe : b = y := le_antisymm hby hyb
        subst hbe
        simp
    · have hb' : b ∈ xs := by
        rcases List.mem_cons.mp hb with rfl | h
        · exact absurd (hL.1 a ha') (by omega)
        · exact h
      have ih := consec_mem_zip xs hL.2 ha' hb' hab (fun c hc => hnext c (List.mem_cons_of_mem _ hc))
      cases xs with
      | nil => simp at ha'
      | cons y ys =>
        simp only [List.tail_cons, List.zipWith_cons_cons]
        exact List.mem_cons_of_mem _ ih

theorem residue_dvd_iff {p n x r : ℕ} (hpos : 0 < p) (hrp : r < p)
    (hn : n % p = p - r) : p ∣ n + x ↔ x % p = r := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hn]
  have hxp : x % p < p := Nat.mod_lt _ hpos
  constructor
  · intro h
    rcases lt_or_ge (p - r + x % p) p with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at h
      omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at h
      omega
  · intro h
    rw [h, Nat.sub_add_cancel hrp.le, Nat.mod_self]

theorem OMA.solution : OMA.R_Erdos854_erdos_854_parts_ii_R2_H2_R1.H2 := by
  intro k d hd g hg hcov
  set P := kthPrimorial k with hP
  have hP0 : P ≠ 0 := by
    obtain ⟨p, hp, -⟩ := hcov 1 (by norm_num) (by omega)
    exact (Nat.mem_primeFactors.mp hp).2.2
  have hs : ∀ p ∈ P.primeFactors, (fun p : ℕ => p) p ≠ 0 :=
    fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have pp : (↑P.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime (fun p : ℕ => p)) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq
  obtain ⟨n0, hn0⟩ := Nat.chineseRemainderOfFinset (fun p => p - g p) (fun p : ℕ => p)
    P.primeFactors hs pp
  have hnP : n0 % P < P := Nat.mod_lt _ (Nat.pos_of_ne_zero hP0)
  have hres : ∀ p ∈ P.primeFactors, n0 % P % p = p - g p := by
    intro p hp
    have hpP : p ∣ P := Nat.dvd_of_mem_primeFactors hp
    have h1 : n0 % p = (p - g p) % p := hn0 p hp
    rw [Nat.mod_mod_of_dvd _ hpP, h1]
    obtain ⟨g0, -, glt⟩ := hg p hp
    exact Nat.mod_eq_of_lt (by omega)
  have hdvd : ∀ p ∈ P.primeFactors, ∀ x, p ∣ n0 % P + x ↔ x % p = g p := by
    intro p hp x
    obtain ⟨-, -, glt⟩ := hg p hp
    exact residue_dvd_iff (Nat.prime_of_mem_primeFactors hp).pos glt (hres p hp)
  set n := n0 % P with hn
  have hmemP : ∀ q, q.Prime → q ∣ P → q ∈ P.primeFactors :=
    fun q hq hqP => Nat.mem_primeFactors.mpr ⟨hq, hqP, hP0⟩
  have hcop0 : P.Coprime n := by
    apply Nat.coprime_of_dvd
    intro q hq hqP hqn
    have hm := hmemP q hq hqP
    have := (hdvd q hm 0).mp (by simpa using hqn)
    rw [Nat.zero_mod] at this
    exact (hg q hm).1 this.symm
  have hcopd : P.Coprime (n + d) := by
    apply Nat.coprime_of_dvd
    intro q hq hqP hqn
    have hm := hmemP q hq hqP
    have := (hdvd q hm d).mp hqn
    exact (hg q hm).2.1 this.symm
  have hnot : ∀ x, 0 < x → x < d → ¬ P.Coprime (n + x) := by
    intro x hx hxd
    obtain ⟨p, hp, hpx⟩ := hcov x hx hxd
    exact Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors hp).one_lt
      (Nat.dvd_of_mem_primeFactors hp) ((hdvd p hp x).mpr hpx.symm)
  have hcopP1 : P.Coprime (P + 1) := by simp
  have hcopPm1 : P.Coprime (P - 1) := by
    obtain ⟨Q, hQ⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
    rw [hQ, Nat.add_sub_cancel]
    simp
  have hnd : n + d < P := by
    rcases lt_or_ge (n + d) P with hlt | hcon
    · exact hlt
    exfalso
    rcases lt_or_ge (n + 1) P with h1 | h1
    · apply hnot (P - 1 - n) (by omega) (by omega)
      have : n + (P - 1 - n) = P - 1 := by omega
      rw [this]
      exact hcopPm1
    · apply hnot 2 (by norm_num) hd
      have : n + 2 = P + 1 := by omega
      rw [this]
      exact hcopP1
  have hlist : ∀ c, c ∈ Erdos235.coprimeList P ↔ c < P ∧ P.Coprime c := by
    intro c
    unfold Erdos235.coprimeList
    rw [Finset.mem_sort, Finset.mem_filter, Finset.mem_range]
  have hpw : (Erdos235.coprimeList P).Pairwise (· < ·) := by
    unfold Erdos235.coprimeList
    exact ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  have key := consec_mem_zip (Erdos235.coprimeList P) hpw ((hlist n).mpr ⟨hnP, hcop0⟩)
    ((hlist (n + d)).mpr ⟨hnd, hcopd⟩) (by omega) (by
      intro c hc hnc
      rcases lt_or_ge c (n + d) with hlt | hge
      swap
      · exact hge
      exfalso
      apply hnot (c - n) (by omega) (by omega)
      have : n + (c - n) = c := by omega
      rw [this]
      exact ((hlist c).mp hc).2)
  rw [Nat.add_sub_cancel_left] at key
  unfold gapSet
  rw [List.mem_toFinset]
  exact key
