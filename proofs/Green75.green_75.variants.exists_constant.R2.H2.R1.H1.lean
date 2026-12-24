import OMAReductions.R_Green75_green_75_variants_exists_constant_R2_H2_R1
import Mathlib

-- Step Green75.green_75.variants.exists_constant.R2.H2.R1.H1: hypothesis H1 of reduction Green75.green_75.variants.exists_constant.R2.H2.R1
-- Credit: @harry-bob
-- H1 := ∀ (C k : ℕ) (X : Finset (ℝ × ℝ)) (a b : ℝ × ℝ), a ≠ b →     k ≤ ((X.filter fun x => cross a b x = 0).filter fun p => ∃ q ∈ X,       cross a b q ≠ 0 ∧ C + 2 ≤ (X.filter fun x => cross p q x = 0).card).card →     2 * (X.filter fun x => cross a b x = 0).card + k * (2 * C + 3) ≤       2 * X.card + k * k

/-! Packing bound on a transversal: rich lines through distinct base points meet off the base line in at most one point. -/

open Green75

namespace G75PackH1

theorem sq_pos_of_ne' {u v : ℝ × ℝ} (h : u ≠ v) : 0 < (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 := by
  by_contra hc0
  have hc := not_lt.mp hc0
  have h1 : (u.1 - v.1) ^ 2 = 0 := by nlinarith [sq_nonneg (u.1 - v.1), sq_nonneg (u.2 - v.2)]
  have h2 : (u.2 - v.2) ^ 2 = 0 := by nlinarith [sq_nonneg (u.1 - v.1), sq_nonneg (u.2 - v.2)]
  have e1 : u.1 - v.1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h1
  have e2 : u.2 - v.2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h2
  exact h (Prod.ext (sub_eq_zero.mp e1) (sub_eq_zero.mp e2))

theorem on_base {a b p q x : ℝ × ℝ} (hp : cross a b p = 0) (hq : cross a b q ≠ 0)
    (hx1 : cross p q x = 0) (hx2 : cross a b x = 0) : x = p := by
  unfold cross at hp hq hx1 hx2
  have h1 : ((b.1 - a.1) * (q.2 - a.2) - (b.2 - a.2) * (q.1 - a.1)) * (x.1 - p.1) = 0 := by
    linear_combination (q.1 - p.1) * (hx2 - hp) - (b.1 - a.1) * hx1 + (x.1 - p.1) * hp
  have h2 : ((b.1 - a.1) * (q.2 - a.2) - (b.2 - a.2) * (q.1 - a.1)) * (x.2 - p.2) = 0 := by
    linear_combination (q.2 - p.2) * (hx2 - hp) - (b.2 - a.2) * hx1 + (x.2 - p.2) * hp
  have e1 := (mul_eq_zero.mp h1).resolve_left hq
  have e2 := (mul_eq_zero.mp h2).resolve_left hq
  exact Prod.ext (sub_eq_zero.mp e1) (sub_eq_zero.mp e2)

theorem two_lines {p q p' q' x y : ℝ × ℝ} (hd : q ≠ p) (hd' : q' ≠ p') (hxy : x ≠ y)
    (hx : cross p q x = 0) (hy : cross p q y = 0) (hx' : cross p' q' x = 0)
    (hy' : cross p' q' y = 0) : cross p q p' = 0 := by
  have hdd := sq_pos_of_ne' hd
  have hee := sq_pos_of_ne' hd'
  have hvv := sq_pos_of_ne' hxy
  unfold cross at hx hy hx' hy' ⊢
  have h1 : (q.1 - p.1) * (x.2 - y.2) - (q.2 - p.2) * (x.1 - y.1) = 0 := by
    linear_combination hx - hy
  have h2 : (q'.1 - p'.1) * (x.2 - y.2) - (q'.2 - p'.2) * (x.1 - y.1) = 0 := by
    linear_combination hx' - hy'
  have hs : (x.1 - y.1) * (x.2 - p.2) - (x.2 - y.2) * (x.1 - p.1) = 0 := by
    have : ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) *
        ((x.1 - y.1) * (x.2 - p.2) - (x.2 - y.2) * (x.1 - p.1)) = 0 := by
      linear_combination ((x.1 - y.1) * (q.1 - p.1) + (x.2 - y.2) * (q.2 - p.2)) * hx -
        ((q.1 - p.1) * (x.1 - p.1) + (q.2 - p.2) * (x.2 - p.2)) * h1
    exact (mul_eq_zero.mp this).resolve_left hdd.ne'
  have hs' : (x.1 - y.1) * (x.2 - p'.2) - (x.2 - y.2) * (x.1 - p'.1) = 0 := by
    have : ((q'.1 - p'.1) ^ 2 + (q'.2 - p'.2) ^ 2) *
        ((x.1 - y.1) * (x.2 - p'.2) - (x.2 - y.2) * (x.1 - p'.1)) = 0 := by
      linear_combination ((x.1 - y.1) * (q'.1 - p'.1) + (x.2 - y.2) * (q'.2 - p'.2)) * hx' -
        ((q'.1 - p'.1) * (x.1 - p'.1) + (q'.2 - p'.2) * (x.2 - p'.2)) * h2
    exact (mul_eq_zero.mp this).resolve_left hee.ne'
  have : ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) *
      ((q.1 - p.1) * (p'.2 - p.2) - (q.2 - p.2) * (p'.1 - p.1)) = 0 := by
    linear_combination ((q.1 - p.1) * (x.1 - y.1) + (q.2 - p.2) * (x.2 - y.2)) * (hs - hs') +
      ((x.1 - y.1) * (p'.1 - p.1) + (x.2 - y.2) * (p'.2 - p.2)) * h1
  exact (mul_eq_zero.mp this).resolve_left hvv.ne'

theorem union_lower {ι α : Type*} [DecidableEq ι] [DecidableEq α] (M : ι → Finset α) (c : ℕ) :
    ∀ I : Finset ι, (∀ i ∈ I, c ≤ (M i).card) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → (M i ∩ M j).card ≤ 1) →
    (2 * c + 1) * I.card ≤ 2 * (I.biUnion M).card + I.card * I.card := by
  intro I
  induction I using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert i J hiJ ih =>
    intro hc hint
    have hcJ : ∀ j ∈ J, c ≤ (M j).card := fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have hintJ : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → (M a ∩ M b).card ≤ 1 := fun a ha b hb hab =>
      hint a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab
    have IH := ih hcJ hintJ
    have hci : c ≤ (M i).card := hc i (Finset.mem_insert_self i J)
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hiJ]
    have hU := Finset.card_union_add_card_inter (M i) (J.biUnion M)
    have hI : (M i ∩ J.biUnion M).card ≤ J.card := by
      rw [Finset.inter_biUnion]
      calc (J.biUnion fun j => M i ∩ M j).card ≤ ∑ j ∈ J, (M i ∩ M j).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ J, 1 := Finset.sum_le_sum (fun j hj => hint i (Finset.mem_insert_self i J) j
            (Finset.mem_insert_of_mem hj) (fun h => hiJ (h ▸ hj)))
        _ = J.card := by simp
    nlinarith

end G75PackH1

theorem OMA.solution : OMA.R_Green75_green_75_variants_exists_constant_R2_H2_R1.H1 := by
  intro C k X a b hab hk
  obtain ⟨P', hP'sub, hP'card⟩ := Finset.exists_subset_card_eq hk
  have hQ : ∀ p ∈ ((X.filter fun x => cross a b x = 0).filter fun p => ∃ q ∈ X,
      cross a b q ≠ 0 ∧ C + 2 ≤ (X.filter fun x => cross p q x = 0).card),
      ∃ q ∈ X, cross a b q ≠ 0 ∧ C + 2 ≤ (X.filter fun x => cross p q x = 0).card :=
    fun p hp => (Finset.mem_filter.mp hp).2
  choose! Q hQX hQoff hQrich using hQ
  have hPL : ∀ p ∈ P', p ∈ X.filter fun x => cross a b x = 0 :=
    fun p hp => (Finset.mem_filter.mp (hP'sub hp)).1
  have hPbase : ∀ p ∈ P', cross a b p = 0 := fun p hp => (Finset.mem_filter.mp (hPL p hp)).2
  have hQne : ∀ p ∈ P', Q p ≠ p := by
    intro p hp h
    apply hQoff p (hP'sub hp)
    rw [h]
    exact hPbase p hp
  let M : ℝ × ℝ → Finset (ℝ × ℝ) := fun p =>
    (X.filter fun x => cross p (Q p) x = 0) \ (X.filter fun x => cross a b x = 0)
  have hMcard : ∀ p ∈ P', C + 1 ≤ (M p).card := by
    intro p hp
    have hsub : (X.filter fun x => cross p (Q p) x = 0) ∩ (X.filter fun x => cross a b x = 0) ⊆
        {p} := by
      intro x hx
      rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hx
      rw [Finset.mem_singleton]
      exact G75PackH1.on_base (hPbase p hp) (hQoff p (hP'sub hp)) hx.1.2 hx.2.2
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_sdiff_add_card_inter (X.filter fun x => cross p (Q p) x = 0)
      (X.filter fun x => cross a b x = 0)
    have h3 := hQrich p (hP'sub hp)
    simp only [Finset.card_singleton] at h1
    show C + 1 ≤ ((X.filter fun x => cross p (Q p) x = 0) \ (X.filter fun x => cross a b x = 0)).card
    omega
  have hMint : ∀ p ∈ P', ∀ p' ∈ P', p ≠ p' → (M p ∩ M p').card ≤ 1 := by
    intro p hp p' hp' hne
    by_contra hcon0
    have hcon := not_le.mp hcon0
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcon
    simp only [M, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter] at hx hy
    have hc := G75PackH1.two_lines (hQne p hp) (hQne p' hp') hxy hx.1.1.2 hy.1.1.2 hx.2.1.2 hy.2.1.2
    exact hne (G75PackH1.on_base (hPbase p hp) (hQoff p (hP'sub hp)) hc (hPbase p' hp')).symm
  have hUsub : P'.biUnion M ⊆ X \ (X.filter fun x => cross a b x = 0) := by
    intro x hx
    obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp hx
    simp only [M, Finset.mem_sdiff, Finset.mem_filter] at hxp
    exact Finset.mem_sdiff.mpr ⟨hxp.1.1, by simpa using hxp.2⟩
  have key := G75PackH1.union_lower M (C + 1) P' hMcard hMint
  have hU := Finset.card_le_card hUsub
  have hXL := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => cross a b x = 0) X)
  rw [hP'card] at key
  nlinarith
