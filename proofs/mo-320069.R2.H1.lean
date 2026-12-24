import OMAReductions.R_mo_320069_R2

-- Step mo-320069.R2.H1: hypothesis H1 of reduction mo-320069.R2
-- Credit: @harry-bob
-- H1 := ∀ (d : ℕ) (V : Finset (E d)) (u : E d), u ∈ V →     (∀ w ∈ V, ‖w‖ = ‖u‖) → ∀ N : Set (E d), N ⊆ {w | w ∈ V ∧ w ≠ u} →       ((∀ w, IsEdge V u w → w ∈ N) ↔        ∀ w ∈ V, w ≠ u → inversion u 1 w ∈ convexHull ℝ (inversion u 1 '' N))

open OMA.S_mo_320069 RealInnerProductSpace EuclideanGeometry

namespace OMA.InvFigure

variable {d : ℕ}

theorem inv_sub (u x : E d) :
    inversion u 1 x - u = (1 / ‖x - u‖) ^ 2 • (x - u) := by
  simp [EuclideanGeometry.inversion, dist_eq_norm, vsub_eq_sub, vadd_eq_add]

theorem inner_inv (c u x : E d) :
    ⟪c, inversion u 1 x - u⟫ = (1 / ‖x - u‖) ^ 2 * ⟪c, x - u⟫ := by
  rw [inv_sub, real_inner_smul_right]

theorem coef_pos {u x : E d} (h : x ≠ u) : 0 < (1 / ‖x - u‖) ^ 2 := by
  have : 0 < ‖x - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  positivity

theorem sphere_inner {u x : E d} (r : ‖x‖ = ‖u‖) (h : x ≠ u) :
    ⟪u, inversion u 1 x - u⟫ = -1 / 2 := by
  rw [inner_inv]
  have hn : 0 < ‖x - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have h2 : ‖x - u‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, u⟫ + ‖u‖ ^ 2 := norm_sub_sq_real x u
  have h3 : ⟪u, x - u⟫ = ⟪x, u⟫ - ‖u‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
  rw [h3]
  rw [r] at h2
  field_simp
  nlinarith


theorem half_convex (c u : E d) : Convex ℝ {y : E d | ⟪c, y⟫ < ⟪c, u⟫} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rcases ha.eq_or_lt with h0 | h0
  · subst h0
    simp only [zero_add] at hab
    subst hab
    linarith
  · have h1 : a * ⟪c, x⟫ < a * ⟪c, u⟫ := mul_lt_mul_of_pos_left hx h0
    have h2 : b * ⟪c, y⟫ ≤ b * ⟪c, u⟫ := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : a * ⟪c, u⟫ + b * ⟪c, u⟫ = ⟪c, u⟫ := by rw [← add_mul, hab, one_mul]
    linarith

theorem dir_left (V : Finset (E d)) (u : E d) (N : Set (E d))
    (hN : N ⊆ {w | w ∈ V ∧ w ≠ u})
    (h : ∀ w ∈ V, w ≠ u → inversion u 1 w ∈ convexHull ℝ (inversion u 1 '' N)) :
    ∀ w, IsEdge V u w → w ∈ N := by
  intro w hw
  by_contra hwN
  obtain ⟨_, hwV, hne, c, heq, hmax⟩ := hw
  have hsub : inversion u 1 '' N ⊆ {y : E d | ⟪c, y⟫ < ⟪c, u⟫} := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxV, hxu⟩ := hN hx
    have hxw : x ≠ w := fun e => hwN (e ▸ hx)
    have hlt := hmax x hxV hxu hxw
    have key := inner_inv c u x
    have pos := coef_pos hxu
    simp only [Set.mem_ofPred_eq]
    rw [inner_sub_right, inner_sub_right] at key
    nlinarith
  have hw' := convexHull_min hsub (half_convex c u) (h w hwV hne.symm)
  simp only [Set.mem_ofPred_eq] at hw'
  have key := inner_inv c u w
  rw [inner_sub_right, inner_sub_right, ← heq, sub_self, mul_zero] at key
  linarith


theorem ext_edge (V : Finset (E d)) (u : E d) (hu : u ∈ V) (hr : ∀ w ∈ V, ‖w‖ = ‖u‖)
    (v : E d) (hvV : v ∈ V) (hvu : v ≠ u)
    (he : inversion u 1 v ∈
      (convexHull ℝ (inversion u 1 '' {x | x ∈ V ∧ x ≠ u})).extremePoints ℝ) :
    IsEdge V u v := by
  have hPfin : (inversion u 1 '' {x | x ∈ V ∧ x ≠ u}).Finite :=
    (V.finite_toSet.subset (fun x hx => hx.1)).image _
  have hnot : inversion u 1 v ∉
      convexHull ℝ ((inversion u 1 '' {x | x ∈ V ∧ x ≠ u}) \ {inversion u 1 v}) := by
    have := (Convex.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff
      (convex_convexHull ℝ _)).mp he
    intro hc
    exact this.2 (convexHull_mono (Set.sdiff_subset_sdiff_left (subset_convexHull ℝ _)) hc)
  have hclosed : IsClosed
      (convexHull ℝ ((inversion u 1 '' {x | x ∈ V ∧ x ≠ u}) \ {inversion u 1 v})) :=
    (hPfin.subset Set.sdiff_subset).isClosed_convexHull ℝ
  obtain ⟨φ, s, hφe, hφb⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed hnot
  have hcφ : ∀ y : E d, ⟪(InnerProductSpace.toDual ℝ (E d)).symm φ, y⟫ = φ y :=
    fun y => InnerProductSpace.toDual_symm_apply
  obtain ⟨c, hc⟩ : ∃ c : E d, ∀ y, ⟪c, y⟫ = φ y := ⟨_, hcφ⟩
  have key : ∀ x ∈ V, x ≠ u →
      ⟪(2 * (⟪c, u⟫ - ⟪c, inversion u 1 v⟫)) • u - c, inversion u 1 x - u⟫ =
        ⟪c, inversion u 1 v⟫ - ⟪c, inversion u 1 x⟫ := by
    intro x hxV hxu
    have hs := sphere_inner (hr x hxV) hxu
    rw [inner_sub_left, real_inner_smul_left, hs, inner_sub_right]
    ring
  refine ⟨hu, hvV, hvu.symm, (2 * (⟪c, u⟫ - ⟪c, inversion u 1 v⟫)) • u - c, ?_, ?_⟩
  · have k1 := key v hvV hvu
    rw [sub_self, inner_inv] at k1
    have pos := coef_pos hvu
    have h0 : ⟪(2 * (⟪c, u⟫ - ⟪c, inversion u 1 v⟫)) • u - c, v - u⟫ = 0 := by
      rcases mul_eq_zero.mp k1 with h0 | h0
      · exact absurd h0 pos.ne'
      · exact h0
    rw [inner_sub_right] at h0
    linarith
  · intro x hxV hxu hxv
    have k1 := key x hxV hxu
    rw [inner_inv] at k1
    have pos := coef_pos hxu
    have hfx : inversion u 1 x ∈
        convexHull ℝ ((inversion u 1 '' {x | x ∈ V ∧ x ≠ u}) \ {inversion u 1 v}) := by
      apply subset_convexHull
      refine ⟨⟨x, ⟨hxV, hxu⟩, rfl⟩, ?_⟩
      intro heq
      exact hxv (inversion_injective u one_ne_zero heq)
    have h1 : ⟪c, inversion u 1 v⟫ < s := by rw [hc]; exact hφe
    have h2 : s < ⟪c, inversion u 1 x⟫ := by rw [hc]; exact hφb _ hfx
    rw [inner_sub_right] at k1
    by_contra hge
    have := mul_nonneg pos.le (sub_nonneg.mpr (not_lt.mp hge))
    linarith

theorem dir_right (V : Finset (E d)) (u : E d) (hu : u ∈ V) (hr : ∀ w ∈ V, ‖w‖ = ‖u‖)
    (N : Set (E d)) (hN : N ⊆ {w | w ∈ V ∧ w ≠ u})
    (h : ∀ w, IsEdge V u w → w ∈ N) :
    ∀ w ∈ V, w ≠ u → inversion u 1 w ∈ convexHull ℝ (inversion u 1 '' N) := by
  have hPfin : (inversion u 1 '' {x | x ∈ V ∧ x ≠ u}).Finite :=
    (V.finite_toSet.subset (fun x hx => hx.1)).image _
  have hNfin : (inversion u 1 '' N).Finite :=
    (V.finite_toSet.subset (fun x hx => (hN hx).1)).image _
  have hext : (convexHull ℝ (inversion u 1 '' {x | x ∈ V ∧ x ≠ u})).extremePoints ℝ ⊆
      inversion u 1 '' N := by
    intro e he
    have heP : e ∈ inversion u 1 '' {x | x ∈ V ∧ x ≠ u} := extremePoints_convexHull_subset he
    obtain ⟨v, ⟨hvV, hvu⟩, rfl⟩ := heP
    exact ⟨v, h v (ext_edge V u hu hr v hvV hvu he), rfl⟩
  intro w hwV hwu
  have hwP : inversion u 1 w ∈ convexHull ℝ (inversion u 1 '' {x | x ∈ V ∧ x ≠ u}) :=
    subset_convexHull ℝ _ ⟨w, ⟨hwV, hwu⟩, rfl⟩
  have hKM := closure_convexHull_extremePoints (hPfin.isCompact_convexHull ℝ)
    (convex_convexHull ℝ (inversion u 1 '' {x | x ∈ V ∧ x ≠ u}))
  rw [← hKM] at hwP
  have := closure_mono (convexHull_mono hext) hwP
  rwa [(hNfin.isClosed_convexHull ℝ).closure_eq] at this

end OMA.InvFigure

theorem OMA.solution : OMA.R_mo_320069_R2.H1 := by
  unfold OMA.R_mo_320069_R2.H1
  intro d V u hu hr N hN
  exact ⟨fun h => OMA.InvFigure.dir_right V u hu hr N hN h,
    fun h => OMA.InvFigure.dir_left V u N hN h⟩
