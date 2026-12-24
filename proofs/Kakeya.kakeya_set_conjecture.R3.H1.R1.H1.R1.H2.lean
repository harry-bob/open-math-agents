import OMAReductions.R_Kakeya_kakeya_set_conjecture_R3_H1_R1_H1_R1

-- Step Kakeya.kakeya_set_conjecture.R3.H1.R1.H1.R1.H2: hypothesis H2 of reduction Kakeya.kakeya_set_conjecture.R3.H1.R1.H1.R1
-- Credit: @harry-bob
-- H2 := ∀ n : ℕ, n ≤ 10000 → 2 ≤ n → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →     ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, MemLp f n →     let T := fun (ω x : EuclideanSpace ℝ (Fin n)) =>       ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ     let A := fun ω x => (∫⁻ y in T ω x, ‖f y‖ₑ) / volume (T ω x)     (∀ ω, LowerSemicontinuous (A ω)) ∧ (∀ x, Measurable (fun ω => A ω x))

-- The tube lemmas below follow the ones in the merged reduction Kakeya.kakeya_set_conjecture.R4.

open MeasureTheory Filter Topology
open scoped ENNReal

namespace OMA.KakeyaTubeAux

theorem mem_tube_iff' {n : ℕ} {δ : ℝ} {ω x y : EuclideanSpace ℝ (Fin n)} :
    y ∈ (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ) ↔
      ∃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), dist y (x + t • ω) < δ := by
  simp [Metric.mem_ball]

theorem isOpen_tube' {n : ℕ} (δ : ℝ) (ω x : EuclideanSpace ℝ (Fin n)) :
    IsOpen (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball

theorem measurableSet_tube' {n : ℕ} (δ : ℝ) (ω x : EuclideanSpace ℝ (Fin n)) :
    MeasurableSet (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ) :=
  (isOpen_tube' δ ω x).measurableSet

theorem center_ball_subset_tube' {n : ℕ} (δ : ℝ) (ω x : EuclideanSpace ℝ (Fin n)) :
    Metric.ball x δ ⊆ (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ) := by
  intro y hy
  apply mem_tube_iff'.mpr
  exact ⟨0, by norm_num, by simpa using hy⟩

theorem volume_tube_pos' {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (ω x : EuclideanSpace ℝ (Fin n)) :
    0 < volume (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ) :=
  (Metric.measure_ball_pos volume x hδ).trans_le (measure_mono (center_ball_subset_tube' δ ω x))

theorem preimage_add_tube' {n : ℕ} (δ : ℝ) (v x : EuclideanSpace ℝ (Fin n)) :
    (fun y ↦ x + y) ⁻¹' (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • v) δ) =
      (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (0 + t • v) δ) := by
  ext y
  simp only [Set.mem_preimage, zero_add, dist_add_left, Set.mem_iUnion,
    Metric.mem_ball, exists_prop]

theorem volume_tube_eq' {n : ℕ} (δ : ℝ) (v x : EuclideanSpace ℝ (Fin n)) :
    volume (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • v) δ) =
      volume (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (0 + t • v) δ) := by
  have h := measure_preimage_add (volume : Measure (EuclideanSpace ℝ (Fin n))) x
    (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • v) δ)
  rw [preimage_add_tube'] at h
  exact h.symm

theorem lsc_lintegral_family
    {P α : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    [MeasurableSpace α] {μ : Measure α} (F : P → α → ℝ≥0∞)
    (hm : ∀ p, AEMeasurable (F p) μ) (hl : ∀ a, LowerSemicontinuous (fun p ↦ F p a)) :
    LowerSemicontinuous (fun p ↦ ∫⁻ a, F p a ∂μ) := by
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro p
  calc
    (∫⁻ a, F p a ∂μ) ≤ ∫⁻ a, liminf (fun p ↦ F p a) (𝓝 p) ∂μ :=
      lintegral_mono fun a ↦ (hl a).le_liminf p
    _ ≤ liminf (fun p ↦ ∫⁻ a, F p a ∂μ) (𝓝 p) := lintegral_liminf_le' hm

theorem isOpen_param' {n : ℕ} (δ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    IsOpen {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      y ∈ (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (z.2 + t • z.1) δ)} := by
  have heq : {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      y ∈ (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (z.2 + t • z.1) δ)} =
      ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | dist y (z.2 + t • z.1) < δ} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Metric.mem_ball]
  rw [heq]
  apply isOpen_iUnion
  intro t
  apply isOpen_iUnion
  intro _
  exact isOpen_lt (by fun_prop) continuous_const

theorem lsc_tubeMass' {n : ℕ} (δ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : AEStronglyMeasurable f (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    LowerSemicontinuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (∫⁻ y in (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (z.2 + t • z.1) δ), ‖f y‖ₑ)) := by
  let F : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun z y ↦ (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (z.2 + t • z.1) δ).indicator
      (fun y ↦ ‖f y‖ₑ) y
  have hm (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
      AEMeasurable (F z) (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    hf.enorm.indicator (measurableSet_tube' _ _ _)
  have hl (y : EuclideanSpace ℝ (Fin n)) : LowerSemicontinuous (fun z ↦ F z y) := by
    change LowerSemicontinuous
      ({z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        y ∈ (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (z.2 + t • z.1) δ)}.indicator
          (fun _ ↦ ‖f y‖ₑ))
    exact (isOpen_param' δ y).lowerSemicontinuous_indicator bot_le
  have h := lsc_lintegral_family F hm hl
  convert h using 1
  funext z
  exact (lintegral_indicator (measurableSet_tube' _ _ _) _).symm

theorem lsc_volume_tube' {n : ℕ} (δ : ℝ) :
    LowerSemicontinuous (fun v : EuclideanSpace ℝ (Fin n) ↦
      volume (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (0 + t • v) δ)) := by
  have h := (lsc_tubeMass' δ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℂ))
    aestronglyMeasurable_const).comp
      (show Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ (v, (0 : EuclideanSpace ℝ (Fin n)))) by
        fun_prop)
  simpa [Function.comp_def] using h

end OMA.KakeyaTubeAux

open OMA.KakeyaTubeAux in
theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R3_H1_R1_H1_R1.H2 := by
  intro n _ _ δ hδ _ f hf T A
  have hfm : AEStronglyMeasurable f (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    hf.aestronglyMeasurable
  have hN := lsc_tubeMass' δ f hfm
  refine ⟨fun ω => ?_, fun x => ?_⟩
  · have key : A ω = fun x =>
        (∫⁻ y in (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ), ‖f y‖ₑ) /
          volume (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (0 + t • ω) δ) := by
      funext x
      show (∫⁻ y in (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ), ‖f y‖ₑ) /
          volume (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ) = _
      rw [volume_tube_eq' δ ω x]
    rw [key]
    have hc : volume (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (0 + t • ω) δ) ≠ 0 :=
      (volume_tube_pos' hδ ω 0).ne'
    have hx0 := hN.comp (show Continuous (fun x : EuclideanSpace ℝ (Fin n) => (ω, x)) by fun_prop)
    have hx : LowerSemicontinuous (fun x : EuclideanSpace ℝ (Fin n) =>
        (∫⁻ y in (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ), ‖f y‖ₑ)) := hx0
    exact Continuous.comp_lowerSemicontinuous (ENNReal.continuous_div_const _ hc) hx
      (fun a b hab => ENNReal.div_le_div_right hab _)
  · have key : (fun ω => A ω x) = fun ω =>
        (∫⁻ y in (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ), ‖f y‖ₑ) /
          volume (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (0 + t • ω) δ) := by
      funext ω
      show (∫⁻ y in (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ), ‖f y‖ₑ) /
          volume (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ) = _
      rw [volume_tube_eq' δ ω x]
    rw [key]
    have hw0 := hN.comp (show Continuous (fun ω : EuclideanSpace ℝ (Fin n) => (ω, x)) by fun_prop)
    have hw : LowerSemicontinuous (fun ω : EuclideanSpace ℝ (Fin n) =>
        (∫⁻ y in (⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ), ‖f y‖ₑ)) := hw0
    exact hw.measurable.div (lsc_volume_tube' δ).measurable
