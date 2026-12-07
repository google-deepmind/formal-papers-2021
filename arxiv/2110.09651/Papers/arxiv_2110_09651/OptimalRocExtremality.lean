module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Liu, "Estimating the Arc Length of the
   Optimal ROC Curve and Lower Bounding the Maximal AUC", arXiv:2110.09651v3,
   https://arxiv.org/abs/2110.09651. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.NeymanPearson
public import Papers.arxiv_2110_09651.RocDivergence

import TauCeti.Probability.Cdf.Density

/-!
# Optimal ROC Curve Concavity, Neyman–Pearson Domination, and Archimedes Extremality

Formalization of Appendix B (Proposition 2) of Song Liu, *Estimating the Arc Length of the Optimal
ROC Curve and Lower Bounding the Maximal AUC* (`arXiv:2110.09651v3`,
`neurips_2022.tex`):

## Main declarations

* `rocCurveExt`, `continuousOn_rocCurveExt_Icc`,
  `concaveOn_rocCurve_of_ratio_eq_inv`,
  `concaveOn_rocCurveExt_of_ratio_eq_inv`,
  `concaveOn_rocCurve_optimal`,
  `concaveOn_rocCurve_optimal_Ioi`: extended ROC curve on `[0, 1]` and concavity
  of the optimal ROC curve `ROC*`.
* `rocCurve_le_optimal`, `rocCurve_le_optimal_Ioi`,
  `rocCurveExt_le_optimal`, `rocCurveExt_le_optimal_Ioi`:
  pointwise Neyman–Pearson ROC domination by `ROC*`.
* `integrableOn_deriv_of_concaveOn_Ioo`,
  `integral_arcLength_concave_le`,
  `integral_arcLength_concave_le_of_monotoneOn`,
  `rocArcLength_le_optimal_of_concave`,
  `rocArcLength_le_optimal_of_concave_Ioi`: Archimedes's arc-length inequality
  for enclosed concave curves on `[0, 1]` and Proposition 2 arc-length extremality of `ROC*`.
* `gaussian_one_neg_one_optimal_score`,
  `gaussian_prod_suboptimal_domination_and_arcLength`: 1D and 2D Gaussian
  concavity, Eq. (4)/Eq. (6), Neyman–Pearson domination, and arc-length witnesses.

## Source correspondence

Anchored to `neurips_2022.tex` (`arXiv:2110.09651v3`):
* Appendix B (`\label{prop.convex.longest}`, `\label{proof.convex.longest}`):
  `rocCurveExt`, `continuousOn_rocCurveExt_Icc`,
  `concaveOn_rocCurve_of_ratio_eq_inv`,
  `concaveOn_rocCurveExt_of_ratio_eq_inv`,
  `concaveOn_rocCurve_optimal`,
  `concaveOn_rocCurve_optimal_Ioi`,
  `rocCurve_le_optimal`, `rocCurve_le_optimal_Ioi`,
  `rocCurveExt_le_optimal`, `rocCurveExt_le_optimal_Ioi`,
  `integrableOn_deriv_of_concaveOn_Ioo`,
  `integral_arcLength_concave_le`,
  `integral_arcLength_concave_le_of_monotoneOn`,
  `rocArcLength_le_optimal_of_concave`,
  `rocArcLength_le_optimal_of_concave_Ioi`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_09651

/-! ### Extended ROC curve on `[0, 1]` and concavity of `ROC*` (Proposition 2) -/

section Concavity

/-- Extended ROC curve on `ℝ`: `0` for `s ≤ 0`, `1` for `1 ≤ s`, and `rocCurve μPos μNeg s`
on `(0, 1)`. -/
noncomputable def rocCurveExt (μPos μNeg : Measure ℝ) (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 1 else rocCurve μPos μNeg s

/-- Function-level unfolding of `rocCurveExt`. -/
theorem rocCurveExt_def (μPos μNeg : Measure ℝ) :
    rocCurveExt μPos μNeg =
      fun s ↦ if s ≤ 0 then 0 else if 1 ≤ s then 1 else rocCurve μPos μNeg s := by rfl

/-- Pointwise evaluation of `rocCurveExt`. -/
@[grind =]
theorem rocCurveExt_apply (μPos μNeg : Measure ℝ) (s : ℝ) :
    rocCurveExt μPos μNeg s =
      if s ≤ 0 then 0 else if 1 ≤ s then 1 else rocCurve μPos μNeg s := by rfl

/-- Evaluation of `rocCurveExt` at `0`. -/
@[simp, grind =]
theorem rocCurveExt_zero (μPos μNeg : Measure ℝ) : rocCurveExt μPos μNeg 0 = 0 := by
  rw [rocCurveExt_apply, ite_eq_left le_rfl]

/-- Evaluation of `rocCurveExt` at `1`. -/
@[simp, grind =]
theorem rocCurveExt_one (μPos μNeg : Measure ℝ) : rocCurveExt μPos μNeg 1 = 1 := by
  rw [rocCurveExt_apply, ite_eq_right (not_le_of_gt zero_lt_one), ite_eq_left le_rfl]

/-- Evaluation of `rocCurveExt` for `s ≤ 0`. -/
theorem rocCurveExt_of_nonpos (μPos μNeg : Measure ℝ) {s : ℝ} (hs : s ≤ 0) :
    rocCurveExt μPos μNeg s = 0 := by rw [rocCurveExt_apply, ite_eq_left hs]

/-- Evaluation of `rocCurveExt` for `1 ≤ s`. -/
theorem rocCurveExt_of_one_le (μPos μNeg : Measure ℝ) {s : ℝ} (hs : 1 ≤ s) :
    rocCurveExt μPos μNeg s = 1 := by
  rw [rocCurveExt_apply, ite_eq_right (not_le_of_gt (zero_lt_one.trans_le hs)), ite_eq_left hs]

/-- On `(0, 1)`, `rocCurveExt` coincides with `rocCurve`. -/
theorem rocCurveExt_eq_rocCurve (μPos μNeg : Measure ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    rocCurveExt μPos μNeg s = rocCurve μPos μNeg s := by
  rw [rocCurveExt_apply, ite_eq_right (not_le_of_gt hs.1), ite_eq_right (not_le_of_gt hs.2)]

/-- `rocCurveExt` takes values in `[0, 1]`. -/
theorem rocCurveExt_mem_Icc (μPos μNeg : Measure ℝ) (s : ℝ) :
    rocCurveExt μPos μNeg s ∈ Set.Icc (0 : ℝ) 1 := by
  rw [rocCurveExt_apply]; split_ifs
  exacts [⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, rocCurve_mem_Icc μPos μNeg s]

/-- `rocCurveExt μPos μNeg` is monotone nondecreasing on all of `ℝ`. -/
theorem monotone_rocCurveExt (μPos μNeg : Measure ℝ) : Monotone (rocCurveExt μPos μNeg) := by
  intro s₁ s₂ hle
  rcases le_or_gt s₁ 0 with hs₁ | hs₁
  · rw [rocCurveExt_of_nonpos _ _ hs₁]; exact (rocCurveExt_mem_Icc μPos μNeg s₂).1
  rcases le_or_gt 1 s₂ with hs₂ | hs₂
  · rw [rocCurveExt_of_one_le _ _ hs₂]; exact (rocCurveExt_mem_Icc μPos μNeg s₁).2
  rw [rocCurveExt_eq_rocCurve _ _ ⟨hs₁, hle.trans_lt hs₂⟩,
    rocCurveExt_eq_rocCurve _ _ ⟨hs₁.trans_le hle, hs₂⟩]
  exact monotoneOn_rocCurve_Ioo μPos μNeg ⟨hs₁, hle.trans_lt hs₂⟩
    ⟨hs₁.trans_le hle, hs₂⟩ hle

/-- `rocCurveExt μPos μNeg` is monotone nondecreasing on `[0, 1]`. -/
theorem monotoneOn_rocCurveExt_Icc (μPos μNeg : Measure ℝ) :
    MonotoneOn (rocCurveExt μPos μNeg) (Set.Icc (0 : ℝ) 1) :=
  (monotone_rocCurveExt μPos μNeg).monotoneOn _

/-- Continuity of `rocCurveExt μPos μNeg` on `[0, 1]` from interior continuity on `(0, 1)` and
strict `(0, 1)` bounds on `cdf μNeg`. -/
theorem continuousOn_rocCurveExt_Icc_of_continuousOn_Ioo {μPos μNeg : Measure ℝ}
    (hpos : ∀ x, 0 < cdf μNeg x) (hlt : ∀ x, cdf μNeg x < 1)
    (hcont : ContinuousOn (rocCurve μPos μNeg) (Set.Ioo (0 : ℝ) 1)) :
    ContinuousOn (rocCurveExt μPos μNeg) (Set.Icc (0 : ℝ) 1) := by
  have hIoo : ContinuousOn (rocCurveExt μPos μNeg) (Set.Ioo (0 : ℝ) 1) :=
    hcont.congr fun s hs ↦ rocCurveExt_eq_rocCurve μPos μNeg hs
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · change Tendsto (rocCurveExt μPos μNeg) (𝓝[Set.Icc 0 1] 0) (𝓝 (rocCurveExt μPos μNeg 0))
    rw [rocCurveExt_zero]
    have hgt : Tendsto (rocCurveExt μPos μNeg) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_rocCurve_nhdsGT_zero hlt).congr' (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
        exact (rocCurveExt_eq_rocCurve μPos μNeg hy).symm)
    have hge : Tendsto (rocCurveExt μPos μNeg) (𝓝[≥] 0) (𝓝 0) := by
      rw [← Set.insert_Ioi, nhdsWithin_insert]
      exact tendsto_sup.mpr
        ⟨(tendsto_pure_nhds (rocCurveExt μPos μNeg) 0).trans (by simp [rocCurveExt_zero]), hgt⟩
    exact hge.mono_left (nhdsWithin_mono 0 Icc_subset_Ici_self)
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · change Tendsto (rocCurveExt μPos μNeg) (𝓝[Set.Icc 0 1] 1) (𝓝 (rocCurveExt μPos μNeg 1))
    rw [rocCurveExt_one]
    have hlt_lim : Tendsto (rocCurveExt μPos μNeg) (𝓝[<] 1) (𝓝 1) :=
      (tendsto_rocCurve_nhdsLT_one hpos).congr' (by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
        exact (rocCurveExt_eq_rocCurve μPos μNeg hy).symm)
    have hle_lim : Tendsto (rocCurveExt μPos μNeg) (𝓝[≤] 1) (𝓝 1) := by
      rw [← Set.insert_Iio, nhdsWithin_insert]
      exact tendsto_sup.mpr
        ⟨(tendsto_pure_nhds (rocCurveExt μPos μNeg) 1).trans (by simp [rocCurveExt_one]), hlt_lim⟩
    exact hle_lim.mono_left (nhdsWithin_mono 1 Icc_subset_Iic_self)
  exact (hIoo.continuousAt (Ioo_mem_nhds hs0 hs1)).continuousWithinAt

/-- Continuity of `rocCurveExt μPos μNeg` on `[0, 1]` when `survivalFun μNeg` is strictly
decreasing and `survivalFun μPos` is continuous. -/
theorem continuousOn_rocCurveExt_Icc {μPos μNeg : Measure ℝ}
    (hanti : StrictAnti (survivalFun μNeg)) (hcont : Continuous (survivalFun μPos)) :
    ContinuousOn (rocCurveExt μPos μNeg) (Set.Icc (0 : ℝ) 1) := by
  have hpos : ∀ x, 0 < cdf μNeg x := fun x ↦ by
    have h := survivalFun_lt_one_of_strictAnti hanti x; rw [survivalFun_def] at h; linarith
  have hlt : ∀ x, cdf μNeg x < 1 := fun x ↦ by
    have h := survivalFun_pos_of_strictAnti hanti x; rw [survivalFun_def] at h; linarith
  exact continuousOn_rocCurveExt_Icc_of_continuousOn_Ioo hpos hlt
    ((hcont.comp_continuousOn (continuousOn_genInvSurvival_survivalFun hanti)).congr
      fun s _ ↦ rocCurve_apply μPos μNeg s)

/-- Continuity of `rocCurveExt μPos μNeg` on `[0, 1]` for densities `fPos, fNeg` (`fNeg > 0`). -/
theorem continuousOn_rocCurveExt_Icc_of_withDensity {μPos μNeg : Measure ℝ}
    [IsProbabilityMeasure μPos] [IsProbabilityMeasure μNeg] {fPos fNeg : ℝ → ℝ}
    (hμPos : μPos = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos τ))
    (hμNeg : μNeg = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg τ))
    (hfNeg_m : AEMeasurable fNeg) (hfNeg_pos : ∀ τ, 0 < fNeg τ) :
    ContinuousOn (rocCurveExt μPos μNeg) (Set.Icc (0 : ℝ) 1) :=
  continuousOn_rocCurveExt_Icc
    (strictAnti_survivalFun_of_eq_withDensity hμNeg hfNeg_m hfNeg_pos)
    (continuous_survivalFun_of_eq_withDensity hμPos)

private lemma rocCurveExt_eventuallyEq_rocCurve {μPos μNeg : Measure ℝ}
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    rocCurveExt μPos μNeg =ᶠ[𝓝 s] rocCurve μPos μNeg := by
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
  exact rocCurveExt_eq_rocCurve μPos μNeg hy

/-- On `(0, 1)`, `rocCurveExt` is differentiable with the same derivative as `rocCurve`. -/
theorem differentiableOn_rocCurveExt_Ioo {μPos μNeg : Measure ℝ} [IsProbabilityMeasure μPos]
    [IsProbabilityMeasure μNeg] {fPos fNeg : ℝ → ℝ}
    (hμPos : μPos = volume.withDensity fun t ↦ ENNReal.ofReal (fPos t))
    (hμNeg : μNeg = volume.withDensity fun t ↦ ENNReal.ofReal (fNeg t))
    (hfPos_c : Continuous fPos) (hfNeg_c : Continuous fNeg)
    (hfPos_nn : ∀ t, 0 ≤ fPos t) (hfNeg_pos : ∀ t, 0 < fNeg t) :
    DifferentiableOn ℝ (rocCurveExt μPos μNeg) (Set.Ioo (0 : ℝ) 1) := fun s hs ↦
  (((differentiableOn_rocCurve_Ioo hμPos hμNeg hfPos_c hfNeg_c hfPos_nn hfNeg_pos s hs)
    |>.differentiableAt (Ioo_mem_nhds hs.1 hs.2)).congr_of_eventuallyEq
      (rocCurveExt_eventuallyEq_rocCurve hs)).differentiableWithinAt

/-- Arc-length integral of `rocCurveExt` on `0..1` equals `rocArcLength fPos fNeg`. -/
theorem integral_rocCurveExt_arcLength_eq_rocArcLength {μPos μNeg : Measure ℝ}
    [IsProbabilityMeasure μPos] [IsProbabilityMeasure μNeg] {fPos fNeg : ℝ → ℝ}
    (hμPos : μPos = volume.withDensity fun t ↦ ENNReal.ofReal (fPos t))
    (hμNeg : μNeg = volume.withDensity fun t ↦ ENNReal.ofReal (fNeg t))
    (hfPos_c : Continuous fPos) (hfNeg_c : Continuous fNeg)
    (hfPos_nn : ∀ τ, 0 ≤ fPos τ) (hfNeg_pos : ∀ τ, 0 < fNeg τ) :
    ∫ s in (0 : ℝ)..1, √(1 + deriv (rocCurveExt μPos μNeg) s ^ 2) = rocArcLength fPos fNeg := by
  have h1 := (integral_rocCurve_arcLength_eq_rocArcLength hμPos hμNeg hfPos_c hfNeg_c
    hfPos_nn hfNeg_pos).2
  rw [← h1, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
    rw [(rocCurveExt_eventuallyEq_rocCurve hs).deriv_eq]

/-- A function differentiable on `(0, 1)` with antitone derivative on `(0, 1)` is concave on
`(0, 1)`. -/
private lemma concaveOn_Ioo_of_antitoneOn_deriv {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ioo (0 : ℝ) 1))
    (h_anti : AntitoneOn (deriv f) (Set.Ioo (0 : ℝ) 1)) :
    ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) f :=
  AntitoneOn.concaveOn_of_deriv (convex_Ioo 0 1) hf.continuousOn
    (by rw [interior_Ioo]; exact hf) (by rw [interior_Ioo]; exact h_anti)

/-- A function continuous on `[0, 1]`, differentiable on `(0, 1)`, and having antitone derivative
on `(0, 1)` is concave on `[0, 1]`. -/
private lemma concaveOn_Icc_of_antitoneOn_deriv {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hf : DifferentiableOn ℝ f (Set.Ioo (0 : ℝ) 1))
    (h_anti : AntitoneOn (deriv f) (Set.Ioo (0 : ℝ) 1)) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f :=
  AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) hf_cont
    (by rw [interior_Icc]; exact hf) (by rw [interior_Icc]; exact h_anti)

private lemma antitoneOn_deriv_rocCurve_of_ratio_eq_inv {μPos μNeg : Measure ℝ}
    [IsProbabilityMeasure μPos] [IsProbabilityMeasure μNeg] {fPos fNeg invγ : ℝ → ℝ}
    (hμPos : μPos = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos τ))
    (hμNeg : μNeg = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg τ))
    (hfPos_c : Continuous fPos) (hfNeg_c : Continuous fNeg)
    (hfPos_nn : ∀ τ, 0 ≤ fPos τ) (hfNeg_pos : ∀ τ, 0 < fNeg τ)
    (hratio : ∀ τ ∈ genInvSurvival (survivalFun μNeg) '' Set.Ioo (0 : ℝ) 1,
      fPos τ / fNeg τ = invγ τ)
    (hinv_mono : MonotoneOn invγ (genInvSurvival (survivalFun μNeg) '' Set.Ioo (0 : ℝ) 1)) :
    AntitoneOn (deriv (rocCurve μPos μNeg)) (Set.Ioo (0 : ℝ) 1) := by
  have _ := strictAnti_survivalFun_of_eq_withDensity hμNeg hfNeg_c.aemeasurable hfNeg_pos
  have hQ_anti := strictAntiOn_genInvSurvival (continuous_survivalFun_of_eq_withDensity hμNeg)
    (isCdf_one_sub_survivalFun μNeg)
  intro s₁ hs₁ s₂ hs₂ hle
  rw [deriv_rocCurve hμPos hμNeg hfPos_c.aemeasurable hfNeg_c.aemeasurable
      (ae_of_all _ hfPos_nn) hfNeg_pos hs₁ hfPos_c.continuousAt hfNeg_c.continuousAt,
    deriv_rocCurve hμPos hμNeg hfPos_c.aemeasurable hfNeg_c.aemeasurable
      (ae_of_all _ hfPos_nn) hfNeg_pos hs₂ hfPos_c.continuousAt hfNeg_c.continuousAt,
    hratio _ ⟨s₁, hs₁, rfl⟩, hratio _ ⟨s₂, hs₂, rfl⟩]
  exact hinv_mono ⟨s₂, hs₂, rfl⟩ ⟨s₁, hs₁, rfl⟩ (hQ_anti.antitoneOn hs₁ hs₂ hle)

/-- **Proposition 2, concavity of `ROC*` on `(0, 1)` (`\label{prop.convex.longest}`)**: if
`μPos, μNeg` have continuous densities `fPos ≥ 0`, `fNeg > 0` with `fPos / fNeg = invγ` monotone
along `genInvSurvival (survivalFun μNeg) '' Ioo 0 1`, `rocCurve μPos μNeg` is concave on
`(0, 1)`. -/
theorem concaveOn_rocCurve_of_ratio_eq_inv {μPos μNeg : Measure ℝ}
    [IsProbabilityMeasure μPos] [IsProbabilityMeasure μNeg] {fPos fNeg invγ : ℝ → ℝ}
    (hμPos : μPos = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos τ))
    (hμNeg : μNeg = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg τ))
    (hfPos_c : Continuous fPos) (hfNeg_c : Continuous fNeg)
    (hfPos_nn : ∀ τ, 0 ≤ fPos τ) (hfNeg_pos : ∀ τ, 0 < fNeg τ)
    (hratio : ∀ τ ∈ genInvSurvival (survivalFun μNeg) '' Set.Ioo (0 : ℝ) 1,
      fPos τ / fNeg τ = invγ τ)
    (hinv_mono : MonotoneOn invγ (genInvSurvival (survivalFun μNeg) '' Set.Ioo (0 : ℝ) 1)) :
    ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (rocCurve μPos μNeg) :=
  concaveOn_Ioo_of_antitoneOn_deriv
    (differentiableOn_rocCurve_Ioo hμPos hμNeg hfPos_c hfNeg_c hfPos_nn hfNeg_pos)
    (antitoneOn_deriv_rocCurve_of_ratio_eq_inv hμPos hμNeg hfPos_c hfNeg_c hfPos_nn hfNeg_pos
      hratio hinv_mono)

/-- **Proposition 2, concavity of `rocCurveExt` on `[0, 1]`**: under the hypotheses of
`concaveOn_rocCurve_of_ratio_eq_inv`, `rocCurveExt μPos μNeg` is concave on `[0, 1]`. -/
theorem concaveOn_rocCurveExt_of_ratio_eq_inv {μPos μNeg : Measure ℝ}
    [IsProbabilityMeasure μPos] [IsProbabilityMeasure μNeg] {fPos fNeg invγ : ℝ → ℝ}
    (hμPos : μPos = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos τ))
    (hμNeg : μNeg = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg τ))
    (hfPos_c : Continuous fPos) (hfNeg_c : Continuous fNeg)
    (hfPos_nn : ∀ τ, 0 ≤ fPos τ) (hfNeg_pos : ∀ τ, 0 < fNeg τ)
    (hratio : ∀ τ ∈ genInvSurvival (survivalFun μNeg) '' Set.Ioo (0 : ℝ) 1,
      fPos τ / fNeg τ = invγ τ)
    (hinv_mono : MonotoneOn invγ (genInvSurvival (survivalFun μNeg) '' Set.Ioo (0 : ℝ) 1)) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (rocCurveExt μPos μNeg) := by
  have hanti := antitoneOn_deriv_rocCurve_of_ratio_eq_inv hμPos hμNeg hfPos_c hfNeg_c
    hfPos_nn hfNeg_pos hratio hinv_mono
  have hanti_ext : AntitoneOn (deriv (rocCurveExt μPos μNeg)) (Set.Ioo (0 : ℝ) 1) :=
    fun s₁ hs₁ s₂ hs₂ hle ↦ by
      rw [(rocCurveExt_eventuallyEq_rocCurve hs₁).deriv_eq,
        (rocCurveExt_eventuallyEq_rocCurve hs₂).deriv_eq]
      exact hanti hs₁ hs₂ hle
  exact concaveOn_Icc_of_antitoneOn_deriv
    (continuousOn_rocCurveExt_Icc_of_withDensity hμPos hμNeg hfNeg_c.aemeasurable hfNeg_pos)
    (differentiableOn_rocCurveExt_Ioo hμPos hμNeg hfPos_c hfNeg_c hfPos_nn hfNeg_pos) hanti_ext

private lemma monotone_of_continuous_monotoneOn_ae {g : ℝ → ℝ} (hg : Continuous g)
    {T : Set ℝ} (hT : volume Tᶜ = 0) (hmono : MonotoneOn g T) : Monotone g := by
  intro τ₁ τ₂ hle; by_contra! hgt
  have hlt : τ₁ < τ₂ := lt_of_le_of_ne hle fun heq ↦ by subst heq; exact lt_irrefl _ hgt
  set m : ℝ := (g τ₁ + g τ₂) / 2
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := τ₁))
    (g τ₁ - m) (by dsimp [m]; linarith)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := τ₂))
    (m - g τ₂) (by dsimp [m]; linarith)
  set δ : ℝ := min (min δ₁ δ₂) ((τ₂ - τ₁) / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) (half_pos (sub_pos.mpr hlt))
  have hne_set : ∀ τ : ℝ, (Set.Ioo (τ - δ) (τ + δ) ∩ T).Nonempty := fun τ ↦ by
    have hpos_int : 0 < volume (Set.Ioo (τ - δ) (τ + δ)) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
    have hsplit : volume (Set.Ioo (τ - δ) (τ + δ)) ≤
        volume (Set.Ioo (τ - δ) (τ + δ) ∩ T) + volume Tᶜ :=
      (measure_mono fun z hz ↦ by
        by_cases hzT : z ∈ T <;> [exact Or.inl ⟨hz, hzT⟩; exact Or.inr hzT]).trans
        (measure_union_le _ _)
    rw [hT, add_zero] at hsplit
    exact nonempty_of_measure_ne_zero (hpos_int.trans_le hsplit).ne'
  obtain ⟨u, hu_int, huT⟩ := hne_set τ₁
  obtain ⟨v, hv_int, hvT⟩ := hne_set τ₂
  have huv_lt : u ≤ v := by linarith [hu_int.2, hv_int.1, (min_le_right (min δ₁ δ₂) _ : δ ≤ _)]
  have hgu : m < g u := by
    have h1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hd : dist u τ₁ < δ₁ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu_int.1, hu_int.2]
    have h := hδ₁ hd; rw [Real.dist_eq, abs_lt] at h; linarith
  have hgv : g v < m := by
    have h2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hd : dist v τ₂ < δ₂ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv_int.1, hv_int.2]
    have h := hδ₂ hd; rw [Real.dist_eq, abs_lt] at h; linarith
  exact (hgu.trans ((hmono huT hvT huv_lt).trans_lt hgv)).false

private lemma concaveOn_rocCurve_optimal_core {𝒳 : Type*} [MeasurableSpace 𝒳]
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {p : 𝒳 → ℝ} {γ : ℝ → ℝ} {S : Set ℝ} (hS_m : MeasurableSet S)
    (hγ_mono : StrictMonoOn γ S) (hγ_meas : Measurable γ)
    {tStar : 𝒳 → ℝ} (htStar_m : Measurable tStar)
    (hS_ae : ∀ᵐ x ∂PNeg, p x ∈ S) (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ (p x))
    {fPos fNeg : ℝ → ℝ}
    (hfPos_eq : PPos.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos τ))
    (hfNeg_eq : PNeg.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg τ))
    (hfPos_c : Continuous fPos) (hfNeg_c : Continuous fNeg)
    (hfPos_nn : ∀ τ, 0 ≤ fPos τ) (hfNeg_pos : ∀ τ, 0 < fNeg τ)
    (hf_ratio_ae : (fun x ↦ fPos (tStar x) / fNeg (tStar x)) =ᵐ[PNeg] p) :
    ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (rocCurve (PPos.map tStar) (PNeg.map tStar)) ∧
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (rocCurveExt (PPos.map tStar) (PNeg.map tStar)) := by
  have _ : IsProbabilityMeasure (PPos.map tStar) :=
    (Measure.isProbabilityMeasure_map_iff htStar_m.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (PNeg.map tStar) :=
    (Measure.isProbabilityMeasure_map_iff htStar_m.aemeasurable).mpr inferInstance
  let r : ℝ → ℝ := fun τ ↦ fPos τ / fNeg τ
  let T : Set ℝ := {τ : ℝ | r τ ∈ S ∧ γ (r τ) = τ}
  have hr_cont : Continuous r := hfPos_c.div hfNeg_c fun τ ↦ (hfNeg_pos τ).ne'
  have hT_m : MeasurableSet T :=
    (hS_m.preimage hr_cont.measurable).inter
      (measurableSet_eq_fun (hγ_meas.comp hr_cont.measurable) measurable_id)
  have hPNeg_map_T : (PNeg.map tStar) Tᶜ = 0 := by
    rw [Measure.map_apply htStar_m hT_m.compl]
    refine measure_mono_null (s := tStar ⁻¹' Tᶜ) le_rfl (measure_eq_zero_iff_ae_notMem.mpr ?_)
    filter_upwards [hS_ae, htStar_ae, hf_ratio_ae] with x hxS htx hrx
    rw [Set.mem_preimage, Set.mem_compl_iff, not_not]
    exact ⟨by dsimp [r]; rwa [hrx], by dsimp [r]; rw [hrx, htx]⟩
  have hvol_ac : volume ≪ PNeg.map tStar := by
    rw [hfNeg_eq]
    exact withDensity_absolutelyContinuous' hfNeg_c.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun τ ↦ (ENNReal.ofReal_pos.mpr (hfNeg_pos τ)).ne')
  have hmono_T : MonotoneOn r T := fun τ₁ h₁ τ₂ h₂ hle ↦ by
    by_contra! hgt
    have hlt := hγ_mono h₂.1 h₁.1 hgt
    rw [h₁.2, h₂.2] at hlt; exact hlt.not_ge hle
  have hmono := monotone_of_continuous_monotoneOn_ae hr_cont (hvol_ac hPNeg_map_T) hmono_T
  exact ⟨concaveOn_rocCurve_of_ratio_eq_inv hfPos_eq hfNeg_eq hfPos_c hfNeg_c hfPos_nn hfNeg_pos
      (fun _ _ ↦ rfl) (hmono.monotoneOn _),
    concaveOn_rocCurveExt_of_ratio_eq_inv hfPos_eq hfNeg_eq hfPos_c hfNeg_c hfPos_nn hfNeg_pos
      (fun _ _ ↦ rfl) (hmono.monotoneOn _)⟩

/-- **Proposition 2, concavity of `ROC*` on `(0, 1)` and `[0, 1]` (`\label{prop.convex.longest}`)**:
for `ν`-densities `pPos, pNeg` (`PPos ≪ PNeg`), optimal score `tStar =ᵐ[PNeg] γ ∘ (pPos / pNeg)`
(`γ` measurable and strictly increasing on `[0, ∞)`), and continuous pushforward densities
`fPos ≥ 0`, `fNeg > 0`, both `rocCurve` on `(0, 1)` and `rocCurveExt` on `[0, 1]` are concave. -/
theorem concaveOn_rocCurve_optimal {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    [SigmaFinite ν] {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {pPos pNeg : 𝒳 → ℝ} (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg) (hPQ : PPos ≪ PNeg)
    {γ : ℝ → ℝ} (hγ_mono : StrictMonoOn γ (Set.Ici 0)) (hγ_meas : Measurable γ)
    {tStar : 𝒳 → ℝ} (htStar_m : Measurable tStar)
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ (pPos x / pNeg x)) {fPos fNeg : ℝ → ℝ}
    (hfPos_eq : PPos.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos τ))
    (hfNeg_eq : PNeg.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg τ))
    (hfPos_c : Continuous fPos) (hfNeg_c : Continuous fNeg)
    (hfPos_nn : ∀ τ, 0 ≤ fPos τ) (hfNeg_pos : ∀ τ, 0 < fNeg τ) :
    ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (rocCurve (PPos.map tStar) (PNeg.map tStar)) ∧
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (rocCurveExt (PPos.map tStar) (PNeg.map tStar)) := by
  have hPNeg_ac : PNeg ≪ ν := hPNeg ▸ withDensity_absolutelyContinuous ν _
  have hS_ae : ∀ᵐ x ∂PNeg, pPos x / pNeg x ∈ Set.Ici (0 : ℝ) := by
    filter_upwards [hPNeg_ac.ae_le hpPos_nn, hPNeg_ac.ae_le hpNeg_nn] with x h1 h2
    exact div_nonneg h1 h2
  have hf_ratio := ae_div_eq_ratio_of_withDensity_map hPPos hPNeg hpPos_m hpNeg_m hpPos_nn
    hpNeg_nn hPQ hγ_mono hγ_meas htStar_m htStar_ae hfPos_eq hfNeg_eq hfPos_c.aemeasurable
    hfNeg_c.aemeasurable (ae_of_all _ hfPos_nn) (ae_of_all _ fun τ ↦ (hfNeg_pos τ).le)
  exact concaveOn_rocCurve_optimal_core measurableSet_Ici hγ_mono hγ_meas htStar_m hS_ae htStar_ae
    hfPos_eq hfNeg_eq hfPos_c hfNeg_c hfPos_nn hfNeg_pos hf_ratio

/-- **Proposition 2, `(0, ∞)` concavity of `ROC*`**: variant of `concaveOn_rocCurve_optimal` for
`StrictMonoOn γ (Ioi 0)` and `ν`-a.e. positive `pPos, pNeg`. -/
theorem concaveOn_rocCurve_optimal_Ioi {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    [SigmaFinite ν] {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {pPos pNeg : 𝒳 → ℝ} (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_pos : ∀ᵐ x ∂ν, 0 < pPos x) (hpNeg_pos : ∀ᵐ x ∂ν, 0 < pNeg x) (hPQ : PPos ≪ PNeg)
    {γ : ℝ → ℝ} (hγ_mono : StrictMonoOn γ (Set.Ioi 0)) (hγ_meas : Measurable γ)
    {tStar : 𝒳 → ℝ} (htStar_m : Measurable tStar)
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ (pPos x / pNeg x)) {fPos fNeg : ℝ → ℝ}
    (hfPos_eq : PPos.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos τ))
    (hfNeg_eq : PNeg.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg τ))
    (hfPos_c : Continuous fPos) (hfNeg_c : Continuous fNeg)
    (hfPos_nn : ∀ τ, 0 ≤ fPos τ) (hfNeg_pos : ∀ τ, 0 < fNeg τ) :
    ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (rocCurve (PPos.map tStar) (PNeg.map tStar)) ∧
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (rocCurveExt (PPos.map tStar) (PNeg.map tStar)) := by
  have hPNeg_ac : PNeg ≪ ν := hPNeg ▸ withDensity_absolutelyContinuous ν _
  have hS_ae : ∀ᵐ x ∂PNeg, pPos x / pNeg x ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [hPNeg_ac.ae_le hpPos_pos, hPNeg_ac.ae_le hpNeg_pos] with x h1 h2
    exact div_pos h1 h2
  have hf_ratio := ae_div_eq_ratio_of_withDensity_map_Ioi hPPos hPNeg hpPos_m hpNeg_m hpPos_pos
    hpNeg_pos hPQ hγ_mono hγ_meas htStar_m htStar_ae hfPos_eq hfNeg_eq hfPos_c.aemeasurable
    hfNeg_c.aemeasurable (ae_of_all _ hfPos_nn) (ae_of_all _ fun τ ↦ (hfNeg_pos τ).le)
  exact concaveOn_rocCurve_optimal_core measurableSet_Ioi hγ_mono hγ_meas htStar_m hS_ae htStar_ae
    hfPos_eq hfNeg_eq hfPos_c hfNeg_c hfPos_nn hfNeg_pos hf_ratio

end Concavity

/-! ### Neyman–Pearson ROC domination (Proposition 2, Part 2) -/

section Domination

private lemma testPower_threshold_eq_survivalFun {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) [IsProbabilityMeasure P] {t : 𝒳 → ℝ} (ht : Measurable t) (τ : ℝ) :
    testPower ((t ⁻¹' Set.Ioi τ).indicator (1 : 𝒳 → ℝ)) P = survivalFun (P.map t) τ := by
  have _ : IsProbabilityMeasure (P.map t) :=
    (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  rw [testPower_indicator_one (measurableSet_Ioi.preimage ht), ← map_measureReal_apply ht
    measurableSet_Ioi, survivalFun_eq_measureReal_Ioi]

private lemma rocCurve_le_optimal_core {𝒳 : Type*} [MeasurableSpace 𝒳]
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    (hPQ : PPos ≪ PNeg) {γ : ℝ → ℝ} {S : Set ℝ} (hS_nn : ∀ r ∈ S, 0 ≤ r)
    (hγ_mono : StrictMonoOn γ S) (hrn_mem : ∀ᵐ x ∂PNeg, (PPos.rnDeriv PNeg x).toReal ∈ S)
    {tStar : 𝒳 → ℝ} (htStar_m : Measurable tStar)
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ ((PPos.rnDeriv PNeg x).toReal))
    (htStar_cont : Continuous (survivalFun (PNeg.map tStar)))
    {t : 𝒳 → ℝ} (ht_m : Measurable t) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    rocCurve (PPos.map t) (PNeg.map t) s ≤ rocCurve (PPos.map tStar) (PNeg.map tStar) s := by
  have _ : IsProbabilityMeasure (PNeg.map tStar) :=
    (Measure.isProbabilityMeasure_map_iff htStar_m.aemeasurable).mpr inferInstance
  let τ := genInvSurvival (survivalFun (PNeg.map t)) s
  let τStar := genInvSurvival (survivalFun (PNeg.map tStar)) s
  let φ : 𝒳 → ℝ := (t ⁻¹' Set.Ioi τ).indicator 1
  let φStar : 𝒳 → ℝ := (tStar ⁻¹' Set.Ioi τStar).indicator 1
  have hφ : IsRandomizedTest φ := isRandomizedTest_indicator_one (measurableSet_Ioi.preimage ht_m)
  have hφ_neg : testPower φ PNeg ≤ s := by
    rw [testPower_threshold_eq_survivalFun PNeg ht_m τ]
    exact apply_genInvSurvival_le (isCdf_one_sub_survivalFun (PNeg.map t)) hs.1
  have hφStar_neg : testPower φStar PNeg = s := by
    rw [testPower_threshold_eq_survivalFun PNeg htStar_m τStar]
    exact survivalFun_genInvSurvival htStar_cont hs.1 hs.2
  have hφ_pos : testPower φ PPos = rocCurve (PPos.map t) (PNeg.map t) s := by
    rw [testPower_threshold_eq_survivalFun PPos ht_m τ, rocCurve_apply]
  have hφStar_pos : testPower φStar PPos = rocCurve (PPos.map tStar) (PNeg.map tStar) s := by
    rw [testPower_threshold_eq_survivalFun PPos htStar_m τStar, rocCurve_apply]
  let S_set : Set ℝ := {r : ℝ | r ∈ S ∧ τStar < γ r}
  have hS_ne : S_set.Nonempty := by
    by_contra h_empty; rw [not_nonempty_iff_eq_empty] at h_empty
    have hφStar_ae0 : φStar =ᵐ[PNeg] 0 := by
      filter_upwards [hrn_mem, htStar_ae] with x hxS htx
      have hnot : ¬ (τStar < γ ((PPos.rnDeriv PNeg x).toReal)) := fun hlt ↦ by
        have hmem : (PPos.rnDeriv PNeg x).toReal ∈ S_set := ⟨hxS, hlt⟩; rwa [h_empty] at hmem
      have hnmem : x ∉ tStar ⁻¹' Set.Ioi τStar := by
        rw [Set.mem_preimage, Set.mem_Ioi, htx]; exact hnot
      simp [φStar, Set.indicator_of_notMem hnmem]
    have hzero : testPower φStar PNeg = 0 := by
      rw [testPower_def, integral_congr_ae hφStar_ae0]; simp
    linarith [hs.1, hφStar_neg]
  let k := sInf S_set
  have hk_nn : 0 ≤ k := Real.sInf_nonneg fun r hr ↦ hS_nn r hr.1
  have hS_bdd : BddBelow S_set := ⟨0, fun r hr ↦ hS_nn r hr.1⟩
  classical
  let γ₀ : ℝ := if τStar < γ k then 1 else 0
  have hγ₀_mem : γ₀ ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [γ₀]; split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩; exact ⟨le_rfl, zero_le_one⟩]
  have hPNeg_ac : PNeg ≪ PNeg + PPos := Measure.AbsolutelyContinuous.rfl.add_right PPos
  have hPPos_ac : PPos ≪ PNeg + PPos :=
    add_comm PNeg PPos ▸ Measure.AbsolutelyContinuous.rfl.add_right PNeg
  have hpos_p0 : ∀ᵐ x ∂PNeg, 0 < (PNeg.rnDeriv (PNeg + PPos) x).toReal := by
    filter_upwards [Measure.rnDeriv_pos hPNeg_ac,
      hPNeg_ac.ae_le (PNeg.rnDeriv_lt_top (PNeg + PPos))] with x hx0 hxt
    exact ENNReal.toReal_pos hx0.ne' hxt.ne
  have hrn_ratio : (fun x ↦ (PPos.rnDeriv PNeg x).toReal) =ᵐ[PNeg]
      fun x ↦ (PPos.rnDeriv (PNeg + PPos) x).toReal /
        (PNeg.rnDeriv (PNeg + PPos) x).toReal := by
    filter_upwards [Measure.rnDeriv_eq_div hPPos_ac hPNeg_ac] with x hx; rw [hx, ENNReal.toReal_div]
  have hφStar_eq_np_neg : φStar =ᵐ[PNeg] npTest PNeg PPos k γ₀ := by
    filter_upwards [hrn_mem, htStar_ae, hpos_p0, hrn_ratio] with x hxS htx hp0 hr_eq
    set p₀ := (PNeg.rnDeriv (PNeg + PPos) x).toReal
    set p₁ := (PPos.rnDeriv (PNeg + PPos) x).toReal
    set r := p₁ / p₀
    have hr_div : r ∈ S := by rwa [← hr_eq]
    have htx' : tStar x = γ r := by rw [htx, hr_eq]
    rw [npTest_apply]
    rcases lt_trichotomy k r with hkr | hkr | hrk
    · have hlt_mul : k * p₀ < p₁ := (lt_div_iff₀ hp0).mp hkr
      obtain ⟨u, hu_mem, hur⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hkr
      have htau_lt : τStar < tStar x := htx' ▸ hu_mem.2.trans (hγ_mono hu_mem.1 hr_div hur)
      rw [ite_eq_left hlt_mul]
      exact (Set.indicator_of_mem
        (show x ∈ tStar ⁻¹' Set.Ioi τStar from htau_lt) 1).trans rfl
    · have heq_mul : k * p₀ = p₁ := by
        dsimp [r] at hkr; exact ((div_eq_iff hp0.ne').mp hkr.symm).symm
      rw [ite_eq_right heq_mul.not_lt, ite_eq_left heq_mul]; dsimp [φStar, γ₀]
      simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_Ioi, Pi.one_apply, htx', ← hkr]
    · have hlt_mul : p₁ < k * p₀ := (div_lt_iff₀ hp0).mp hrk
      have hnmem : r ∉ S_set := fun hm ↦ hrk.not_ge (csInf_le hS_bdd hm)
      have hnot_lt : ¬ (τStar < tStar x) := by rw [htx']; exact fun hlt ↦ hnmem ⟨hr_div, hlt⟩
      rw [ite_eq_right hlt_mul.not_gt, ite_eq_right hlt_mul.ne']; simp [φStar, hnot_lt]
  have hφStar_eq_np_pos : φStar =ᵐ[PPos] npTest PNeg PPos k γ₀ := hPQ.ae_eq hφStar_eq_np_neg
  have hex := npTest_excess_power_le PNeg PPos k hγ₀_mem hφ
  have hnp_neg : testPower (npTest PNeg PPos k γ₀) PNeg = testPower φStar PNeg := by
    rw [testPower_def, testPower_def]; exact integral_congr_ae hφStar_eq_np_neg.symm
  have hnp_pos : testPower (npTest PNeg PPos k γ₀) PPos = testPower φStar PPos := by
    rw [testPower_def, testPower_def]; exact integral_congr_ae hφStar_eq_np_pos.symm
  rw [hnp_neg, hnp_pos, hφStar_neg, hφ_pos, hφStar_pos] at hex
  linarith [mul_nonneg hk_nn (sub_nonneg.mpr hφ_neg)]

/-- **Neyman–Pearson ROC domination (`\label{prop.convex.longest}`, Appendix B)**: for
`PPos ≪ PNeg`, any measurable `t` is dominated on `(0, 1)` by
`tStar =ᵐ[PNeg] γ ∘ (PPos.rnDeriv PNeg).toReal` (`γ` `StrictMonoOn` on `[0, ∞)` and continuous
`survivalFun (PNeg.map tStar)`). -/
theorem rocCurve_le_optimal {𝒳 : Type*} [MeasurableSpace 𝒳] {PPos PNeg : Measure 𝒳}
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] (hPQ : PPos ≪ PNeg)
    {γ : ℝ → ℝ} (hγ_mono : StrictMonoOn γ (Set.Ici 0)) {tStar : 𝒳 → ℝ} (htStar_m : Measurable tStar)
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ ((PPos.rnDeriv PNeg x).toReal))
    (htStar_cont : Continuous (survivalFun (PNeg.map tStar))) {t : 𝒳 → ℝ} (ht_m : Measurable t) :
    ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      rocCurve (PPos.map t) (PNeg.map t) s ≤ rocCurve (PPos.map tStar) (PNeg.map tStar) s :=
  fun _ hs ↦ rocCurve_le_optimal_core hPQ (fun _ hr ↦ hr) hγ_mono
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) htStar_m htStar_ae htStar_cont ht_m hs

/-- **Neyman–Pearson ROC domination, `(0, ∞)` variant**: for `StrictMonoOn γ (Ioi 0)` when
`0 < PPos.rnDeriv PNeg x` `PNeg`-a.e. -/
theorem rocCurve_le_optimal_Ioi {𝒳 : Type*} [MeasurableSpace 𝒳] {PPos PNeg : Measure 𝒳}
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] (hPQ : PPos ≪ PNeg)
    {γ : ℝ → ℝ} (hγ_mono : StrictMonoOn γ (Set.Ioi 0))
    (hpos : ∀ᵐ x ∂PNeg, 0 < PPos.rnDeriv PNeg x) {tStar : 𝒳 → ℝ} (htStar_m : Measurable tStar)
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ ((PPos.rnDeriv PNeg x).toReal))
    (htStar_cont : Continuous (survivalFun (PNeg.map tStar))) {t : 𝒳 → ℝ} (ht_m : Measurable t) :
    ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      rocCurve (PPos.map t) (PNeg.map t) s ≤ rocCurve (PPos.map tStar) (PNeg.map tStar) s := by
  have hrn_pos : ∀ᵐ x ∂PNeg, (PPos.rnDeriv PNeg x).toReal ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [hpos, PPos.rnDeriv_ne_top PNeg] with x hx0 hxt
    exact ENNReal.toReal_pos hx0.ne' hxt
  exact fun _ hs ↦ rocCurve_le_optimal_core hPQ (fun _ hr ↦ le_of_lt hr) hγ_mono hrn_pos htStar_m
    htStar_ae htStar_cont ht_m hs

private lemma rocCurveExt_le_of_rocCurve_le {μPos₁ μNeg₁ μPos₂ μNeg₂ : Measure ℝ}
    (hdom : ∀ s ∈ Set.Ioo (0 : ℝ) 1, rocCurve μPos₁ μNeg₁ s ≤ rocCurve μPos₂ μNeg₂ s) (s : ℝ) :
    rocCurveExt μPos₁ μNeg₁ s ≤ rocCurveExt μPos₂ μNeg₂ s := by
  rcases le_or_gt s 0 with hs0 | hs0
  · rw [rocCurveExt_of_nonpos _ _ hs0, rocCurveExt_of_nonpos _ _ hs0]
  rcases le_or_gt 1 s with hs1 | hs1
  · rw [rocCurveExt_of_one_le _ _ hs1, rocCurveExt_of_one_le _ _ hs1]
  rw [rocCurveExt_eq_rocCurve _ _ ⟨hs0, hs1⟩, rocCurveExt_eq_rocCurve _ _ ⟨hs0, hs1⟩]
  exact hdom s ⟨hs0, hs1⟩

/-- Global domination on `ℝ` for extended ROC curves `rocCurveExt` under
`StrictMonoOn γ (Ici 0)`. -/
theorem rocCurveExt_le_optimal {𝒳 : Type*} [MeasurableSpace 𝒳] {PPos PNeg : Measure 𝒳}
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] (hPQ : PPos ≪ PNeg)
    {γ : ℝ → ℝ} (hγ_mono : StrictMonoOn γ (Set.Ici 0)) {tStar : 𝒳 → ℝ} (htStar_m : Measurable tStar)
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ ((PPos.rnDeriv PNeg x).toReal))
    (htStar_cont : Continuous (survivalFun (PNeg.map tStar)))
    {t : 𝒳 → ℝ} (ht_m : Measurable t) (s : ℝ) :
    rocCurveExt (PPos.map t) (PNeg.map t) s ≤ rocCurveExt (PPos.map tStar) (PNeg.map tStar) s :=
  rocCurveExt_le_of_rocCurve_le
    (rocCurve_le_optimal hPQ hγ_mono htStar_m htStar_ae htStar_cont ht_m) s

/-- Global domination on `ℝ` for extended ROC curves `rocCurveExt` under
`StrictMonoOn γ (Ioi 0)`. -/
theorem rocCurveExt_le_optimal_Ioi {𝒳 : Type*} [MeasurableSpace 𝒳] {PPos PNeg : Measure 𝒳}
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] (hPQ : PPos ≪ PNeg)
    {γ : ℝ → ℝ} (hγ_mono : StrictMonoOn γ (Set.Ioi 0))
    (hpos : ∀ᵐ x ∂PNeg, 0 < PPos.rnDeriv PNeg x) {tStar : 𝒳 → ℝ} (htStar_m : Measurable tStar)
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ ((PPos.rnDeriv PNeg x).toReal))
    (htStar_cont : Continuous (survivalFun (PNeg.map tStar)))
    {t : 𝒳 → ℝ} (ht_m : Measurable t) (s : ℝ) :
    rocCurveExt (PPos.map t) (PNeg.map t) s ≤ rocCurveExt (PPos.map tStar) (PNeg.map tStar) s :=
  rocCurveExt_le_of_rocCurve_le
    (rocCurve_le_optimal_Ioi hPQ hγ_mono hpos htStar_m htStar_ae htStar_cont ht_m) s

end Domination

/-! ### Archimedes's arc-length inequality and Proposition 2 extremality -/

section Archimedes

private noncomputable def arcIntegrand (p : ℝ) : ℝ := √(1 + p ^ 2)

private noncomputable def arcSlopeAngleSin (p : ℝ) : ℝ := p / √(1 + p ^ 2)

private lemma arcIntegrand_convex_ineq (p₁ p₂ : ℝ) :
    arcIntegrand p₁ + arcSlopeAngleSin p₁ * (p₂ - p₁) ≤ arcIntegrand p₂ := by
  have hpos₁ : 0 < √(1 + p₁ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hpos₂ : 0 < √(1 + p₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hmul : 1 + p₁ * p₂ ≤ √(1 + p₁ ^ 2) * √(1 + p₂ ^ 2) := by
    rcases le_or_gt (1 + p₁ * p₂) 0 with h | h
    · exact h.trans (mul_pos hpos₁ hpos₂).le
    · refine le_of_sq_le_sq ?_ (mul_pos hpos₁ hpos₂).le
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (p₁ - p₂)]
  refine (mul_le_mul_iff_of_pos_right hpos₁).mp ?_
  calc (arcIntegrand p₁ + arcSlopeAngleSin p₁ * (p₂ - p₁)) * √(1 + p₁ ^ 2)
      = 1 + p₁ * p₂ := by
        dsimp [arcIntegrand, arcSlopeAngleSin]
        field_simp [hpos₁.ne']; rw [Real.sq_sqrt (by positivity)]; ring
    _ ≤ √(1 + p₁ ^ 2) * √(1 + p₂ ^ 2) := hmul
    _ = arcIntegrand p₂ * √(1 + p₁ ^ 2) := by dsimp [arcIntegrand]; ring

private lemma abs_arcSlopeAngleSin_le_one (p : ℝ) : |arcSlopeAngleSin p| ≤ 1 := by
  have hpos : 0 < √(1 + p ^ 2) := Real.sqrt_pos.mpr (by positivity)
  dsimp [arcSlopeAngleSin]; rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [sq_abs, Real.sq_sqrt (by positivity)]; linarith

private lemma monotone_arcSlopeAngleSin : Monotone arcSlopeAngleSin := by
  intro p₁ p₂ hp
  have hpos₁ : 0 < √(1 + p₁ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hpos₂ : 0 < √(1 + p₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  dsimp [arcSlopeAngleSin]; rw [div_le_div_iff₀ hpos₁ hpos₂]
  rcases le_total p₁ 0 with hp₁ | hp₁ <;> rcases le_total 0 p₂ with hp₂ | hp₂
  · exact (mul_nonpos_of_nonpos_of_nonneg hp₁ hpos₂.le).trans (mul_nonneg hp₂ hpos₁.le)
  · have hmul : (-p₂) * √(1 + p₁ ^ 2) ≤ (-p₁) * √(1 + p₂ ^ 2) := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (neg_nonneg.mpr hp₁) hpos₂.le)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg p₁, sq_nonneg p₂,
        mul_nonneg (sub_nonneg.mpr hp) (by linarith : 0 ≤ -p₁ - p₂)]
    linarith
  · refine le_of_sq_le_sq ?_ (mul_nonneg hp₂ hpos₁.le)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (add_nonneg hp₁ hp₂)]
  · have hlt : p₁ = 0 ∧ p₂ = 0 := ⟨le_antisymm (hp.trans hp₂) hp₁, le_antisymm hp₂ (hp₁.trans hp)⟩
    rw [hlt.1, hlt.2]

private noncomputable def stepGridSum (M : ℕ) (v : ℝ) : ℝ :=
  -1 + (2 / (M : ℝ)) * ∑ k : Fin M, if (-1 + 2 * ((k : ℝ) + 1) / M) ≤ v then (1 : ℝ) else 0

private noncomputable def stepIndicatorSum (M : ℕ) (c : Fin M → ℝ) (s : ℝ) : ℝ :=
  -1 + (2 / (M : ℝ)) * ∑ k : Fin M, (Set.Ioc (0 : ℝ) (c k)).indicator (fun _ ↦ (1 : ℝ)) s

private lemma abs_stepGridSum_sub_le {M : ℕ} (hM : 0 < M) {v : ℝ}
    (hv : v ∈ Set.Icc (-1 : ℝ) 1) : |stepGridSum M v - v| ≤ 2 / (M : ℝ) := by
  let t : ℝ := (v + 1) / 2
  have ht0 : 0 ≤ t := by dsimp [t]; linarith [hv.1]
  have ht1 : t ≤ 1 := by dsimp [t]; linarith [hv.2]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let P : ℕ → Prop := fun k ↦ (k : ℝ) + 1 ≤ t * M
  have hP_anti : ∀ {i j : ℕ}, i ≤ j → P j → P i := fun {i j} hij hj ↦ by
    dsimp [P] at hj ⊢; have : (i : ℝ) ≤ j := Nat.cast_le.mpr hij; linarith
  classical
  let S : Finset ℕ := (Finset.range M).filter P
  have hcard_eq : (Finset.univ.filter fun k : Fin M ↦ (-1 + 2 * ((k : ℝ) + 1) / M) ≤ v).card =
      S.card := by
    refine Finset.card_bij (fun k _ ↦ (k : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.2, ?_⟩
      dsimp [P, t]; field_simp [hM_pos.ne'] at hk ⊢; linarith
    · intro k hk; obtain ⟨hk_lt, hkP⟩ := Finset.mem_filter.mp hk
      refine ⟨⟨k, Finset.mem_range.mp hk_lt⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp [P, t] at hkP ⊢; field_simp [hM_pos.ne'] at hkP ⊢; linarith
  let n := S.card
  have hn_le_M : n ≤ M := (Finset.card_filter_le _ _).trans_eq (Finset.card_range M)
  have hn_le : (n : ℝ) ≤ t * M := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · rw [hn0, Nat.cast_zero]; exact mul_nonneg ht0 hM_pos.le
    · have hPn1 : P (n - 1) := by
        by_contra hnot
        have hsub : S ⊆ Finset.range (n - 1) := fun k hk ↦ by
          rw [Finset.mem_range]; by_contra! hge
          exact hnot (hP_anti hge (Finset.mem_filter.mp hk).2)
        have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_range (n - 1)); omega
      dsimp [P] at hPn1; rwa [Nat.cast_pred hn_pos, sub_add_cancel] at hPn1
  have hlt_n1 : t * M < (n : ℝ) + 1 := by
    rcases eq_or_lt_of_le hn_le_M with hnM | hnM
    · have htm : t * M ≤ M := mul_le_of_le_one_left hM_pos.le ht1; rw [hnM]; linarith
    · by_contra! hge
      have hsub : Finset.range (n + 1) ⊆ S := fun k hk ↦ by
        have hk_lt := Finset.mem_range.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP_anti (by omega) hge⟩
      have hle := (Finset.card_le_card hsub).trans' (Finset.card_range (n + 1)).symm.le
      change n + 1 ≤ n at hle; omega
  have hsum_eq : (∑ k : Fin M, if (-1 + 2 * ((k : ℝ) + 1) / M) ≤ v then (1 : ℝ) else 0) = n := by
    rw [Finset.sum_boole, hcard_eq]
  have hdiff : stepGridSum M v - v = 2 * ((n : ℝ) / M - t) := by
    dsimp [stepGridSum]; rw [hsum_eq]
    have hv_eq : v = -1 + 2 * t := by dsimp [t]; ring
    rw [hv_eq]; field_simp [hM_pos.ne']; ring
  have habs : |(n : ℝ) / M - t| ≤ 1 / (M : ℝ) := by
    rw [abs_le]; constructor
    · rw [le_sub_iff_add_le]; refine (le_div_iff₀ hM_pos).mpr ?_
      have h3 : (-(1 / (M : ℝ)) + t) * M = t * M - 1 := by field_simp [hM_pos.ne']; ring
      linarith
    · rw [sub_le_iff_le_add]; refine (div_le_iff₀ hM_pos).mpr ?_
      have h3 : (t + 1 / (M : ℝ)) * M = t * M + 1 := by field_simp [hM_pos.ne']
      linarith
  calc |stepGridSum M v - v| = 2 * |(n : ℝ) / M - t| := by
        rw [hdiff, abs_mul, abs_of_pos zero_lt_two]
    _ ≤ 2 * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left habs zero_le_two
    _ = 2 / (M : ℝ) := by ring

private lemma antitoneOn_deriv_of_concaveOn_Ioo {φ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ φ (Set.Ioo (0 : ℝ) 1))
    (hconc : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) φ) :
    AntitoneOn (deriv φ) (Set.Ioo (0 : ℝ) 1) := by
  have hmono := hconc.neg.monotoneOn_deriv fun x hx ↦
    (hdiff.differentiableAt (Ioo_mem_nhds hx.1 hx.2)).neg
  intro x hx y hy hxy; have h := hmono hx hy hxy
  simp only [Pi.neg_def, deriv.fun_neg'] at h; linarith

private lemma integrableOn_arcIntegrand_of_integrableOn_deriv {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1)) :
    IntegrableOn (fun s ↦ √(1 + f s ^ 2)) (Set.Ioo (0 : ℝ) 1) := by
  refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).add hf.abs).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add (hf.aestronglyMeasurable.pow 2))) (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; change √(1 + f s ^ 2) ≤ 1 + |f s|
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Real.sq_sqrt (by positivity), add_sq, one_pow, sq_abs]; linarith [abs_nonneg (f s)]

/-- If `φ` is continuous on `[0, 1]`, differentiable on `(0, 1)`, and concave on `(0, 1)`, then
`deriv φ` is integrable on `(0, 1)`. -/
theorem integrableOn_deriv_of_concaveOn_Ioo {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Icc (0 : ℝ) 1))
    (hdiff : DifferentiableOn ℝ φ (Set.Ioo (0 : ℝ) 1))
    (hconc : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) φ) :
    IntegrableOn (deriv φ) (Set.Ioo (0 : ℝ) 1) := by
  have hanti := antitoneOn_deriv_of_concaveOn_Ioo hdiff hconc
  let c : ℝ := deriv φ (1 / 2)
  have hu_int : IntegrableOn (fun s ↦ deriv φ s - c) (Set.Ioc (0 : ℝ) (1 / 2)) := by
    refine intervalIntegral.integrableOn_deriv_of_nonneg (g := fun s ↦ φ s - c * s)
      (hcont.mono (Icc_subset_Icc le_rfl (by norm_num)) |>.sub (by fun_prop))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hds := (hdiff.differentiableAt (Ioo_mem_nhds hs.1 (hs.2.trans (by norm_num)))).hasDerivAt
      exact hds.fun_sub (by simpa using (hasDerivAt_id s).const_mul c)
    · exact sub_nonneg.mpr (hanti ⟨hs.1, hs.2.trans (by norm_num)⟩ ⟨by norm_num, by norm_num⟩
        hs.2.le)
  have hv_int : IntegrableOn (fun s ↦ c - deriv φ s) (Set.Ioc (1 / 2 : ℝ) 1) := by
    refine intervalIntegral.integrableOn_deriv_of_nonneg (g := fun s ↦ c * s - φ s)
      ((by fun_prop : ContinuousOn (fun s ↦ c * s) _).sub
        (hcont.mono (Icc_subset_Icc (by norm_num) le_rfl)))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hds := (hdiff.differentiableAt (Ioo_mem_nhds
          ((by norm_num : (0 : ℝ) < 1 / 2).trans hs.1) hs.2)).hasDerivAt
      have hc : HasDerivAt (fun y : ℝ ↦ c * y) c s := by
        simpa using (hasDerivAt_id s).const_mul c
      exact hc.fun_sub hds
    · exact sub_nonneg.mpr (hanti ⟨by norm_num, by norm_num⟩
        ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hs.1, hs.2⟩ hs.1.le)
  have h1 : IntegrableOn (deriv φ) (Set.Ioc (0 : ℝ) (1 / 2)) :=
    (show (fun s ↦ (deriv φ s - c) + c) = deriv φ from funext fun s ↦ by ring) ▸
      hu_int.add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have h2 : IntegrableOn (deriv φ) (Set.Ioc (1 / 2 : ℝ) 1) :=
    (show (fun s ↦ c - (c - deriv φ s)) = deriv φ from funext fun s ↦ by ring) ▸
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).sub hv_int
  have hunion : Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (1 / 2) ∪ Set.Ioc (1 / 2 : ℝ) 1 := by
    ext s; simp only [Set.mem_Ioc, Set.mem_union]; constructor
    · intro hs; rcases le_or_gt s (1 / 2) with h | h
      · exact Or.inl ⟨hs.1, h⟩
      · exact Or.inr ⟨h, hs.2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  exact (h1.union h2).mono_set (hunion ▸ Set.Ioo_subset_Ioc_self)

private lemma exists_stepApprox_ae_eq_on_Ioo {g : ℝ → ℝ}
    (hg_anti : AntitoneOn g (Set.Ioo (0 : ℝ) 1)) (M : ℕ) :
    ∃ c : Fin M → ℝ, (∀ k : Fin M, c k ∈ Set.Icc (0 : ℝ) 1) ∧
      (fun s ↦ stepIndicatorSum M c s) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun s ↦ stepGridSum M (g s) := by
  classical
  let y : Fin M → ℝ := fun k ↦ -1 + 2 * ((k : ℝ) + 1) / M
  let A : Fin M → Set ℝ := fun k ↦ {s ∈ Set.Ioo (0 : ℝ) 1 | y k ≤ g s}
  let c : Fin M → ℝ := fun k ↦ if (A k).Nonempty then sSup (A k) else 0
  refine ⟨c, fun k ↦ by
    dsimp [c]; split_ifs with hne
    · exact ⟨Real.sSup_nonneg fun s hs ↦ hs.1.1.le, csSup_le hne fun s hs ↦ hs.1.2.le⟩
    · exact ⟨le_rfl, zero_le_one⟩, ?_⟩
  have hterm : ∀ k : Fin M,
      (fun s ↦ (Set.Ioc (0 : ℝ) (c k)).indicator (fun _ ↦ (1 : ℝ)) s) =ᵐ[volume.restrict
        (Set.Ioo (0 : ℝ) 1)] fun s ↦ if y k ≤ g s then 1 else 0 := fun k ↦ by
    have hnull : volume.restrict (Set.Ioo (0 : ℝ) 1) {c k} = 0 :=
      (Measure.restrict_apply_le _ _).trans_eq (by simp) |>.antisymm bot_le
    have hae_ne : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), s ∈ Set.Ioo (0 : ℝ) 1 ∧ s ≠ c k :=
      (ae_restrict_mem measurableSet_Ioo).and (ae_iff.mpr (by simp [hnull]))
    filter_upwards [hae_ne] with s ⟨hs_Ioo, hs_ne⟩
    dsimp only [c] at hs_ne ⊢
    by_cases hne : (A k).Nonempty
    · rw [ite_eq_left hne] at hs_ne ⊢
      rcases lt_or_gt_of_ne hs_ne with hlt | hgt
      · obtain ⟨s', hs'_A, hss'⟩ := exists_lt_of_lt_csSup hne hlt
        dsimp only [A, Set.mem_ofPred_eq] at hs'_A
        have hys : y k ≤ g s := hs'_A.2.trans (hg_anti hs_Ioo hs'_A.1 hss'.le)
        rw [Set.indicator_of_mem (show s ∈ Set.Ioc 0 (sSup (A k)) from ⟨hs_Ioo.1, hlt.le⟩),
          ite_eq_left hys]
      · have hnot : ¬ (y k ≤ g s) := fun hys ↦
          hgt.not_ge (le_csSup ⟨1, fun _ hs ↦ hs.1.2.le⟩ ⟨hs_Ioo, hys⟩)
        rw [Set.indicator_of_notMem (show s ∉ Set.Ioc 0 (sSup (A k)) from fun h ↦ hgt.not_ge h.2),
          ite_eq_right hnot]
    · have hnot : ¬ (y k ≤ g s) := fun hys ↦ hne ⟨s, hs_Ioo, hys⟩
      rw [ite_eq_right hne, Set.Ioc_eq_empty_of_le le_rfl, Set.indicator_empty, ite_eq_right hnot]
  filter_upwards [ae_all_iff.mpr hterm] with s hs
  dsimp [stepIndicatorSum, stepGridSum]; congr 2; exact Finset.sum_congr rfl fun k _ ↦ hs k

private lemma integral_stepIndicatorSum_mul_nonneg {ψ ψ' : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1))
    (hψ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' s) s)
    (hψ'_int : IntegrableOn ψ' (Set.Ioo (0 : ℝ) 1))
    (hψ0 : ψ 0 = 0) (hψ1 : ψ 1 = 0) (hψ_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ s)
    {M : ℕ} {c : Fin M → ℝ} (hc_mem : ∀ k : Fin M, c k ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ∫ s in (0 : ℝ)..1, stepIndicatorSum M c s * ψ' s := by
  have hψ'_ii : IntervalIntegrable ψ' volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hψ'_int
  have hconst_int : ∫ s in (0 : ℝ)..1, (-1 : ℝ) * ψ' s = 0 := by
    simp_rw [neg_one_mul]
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hψ_cont hψ_deriv hψ'_ii,
      hψ1, hψ0]
    norm_num
  have hind_int : ∀ k : Fin M,
      ∫ s in (0 : ℝ)..1, (Set.Ioc (0 : ℝ) (c k)).indicator (fun _ ↦ (1 : ℝ)) s * ψ' s =
        ψ (c k) := fun k ↦ by
    have hc0 := (hc_mem k).1; have hc1 := (hc_mem k).2
    have heq_ind : (fun s ↦ (Set.Ioc (0 : ℝ) (c k)).indicator (fun _ ↦ (1 : ℝ)) s * ψ' s) =
        (Set.Ioc (0 : ℝ) (c k)).indicator ψ' := funext fun s ↦ by
      by_cases hs : s ∈ Set.Ioc (0 : ℝ) (c k) <;> simp [hs]
    have hsub : Set.uIcc 0 (c k) ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le hc0, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc le_rfl hc1
    rw [heq_ind, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc le_rfl hc1),
      ← intervalIntegral.integral_of_le hc0,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc0
        (hψ_cont.mono (Set.Icc_subset_Icc le_rfl hc1))
        (fun s hs ↦ hψ_deriv s ⟨hs.1, hs.2.trans_le hc1⟩) (hψ'_ii.mono_set hsub), hψ0, sub_zero]
  have hterm_ii : ∀ k ∈ (Finset.univ : Finset (Fin M)),
      IntervalIntegrable
        (fun s ↦ (Set.Ioc (0 : ℝ) (c k)).indicator (fun _ ↦ (1 : ℝ)) s * ψ' s)
        volume 0 1 := fun k _ ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine hψ'_int.abs.mono'
      (((measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable).mul
        hψ'_int.aestronglyMeasurable) (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) (c k) <;> simp [hs, abs_nonneg]
  have hexpand : (fun s ↦ stepIndicatorSum M c s * ψ' s) =
      fun s ↦ (-1 : ℝ) * ψ' s + (2 / (M : ℝ)) *
        ∑ k : Fin M, (Set.Ioc (0 : ℝ) (c k)).indicator (fun _ ↦ (1 : ℝ)) s * ψ' s :=
    funext fun s ↦ by dsimp [stepIndicatorSum]; rw [add_mul, mul_assoc, Finset.sum_mul]
  have hsum_int : ∫ s in (0 : ℝ)..1,
      (∑ k : Fin M, (Set.Ioc (0 : ℝ) (c k)).indicator (fun _ ↦ (1 : ℝ)) s * ψ' s) =
      ∑ k : Fin M, ψ (c k) := by
    have hfn := intervalIntegral.integral_finsetSum hterm_ii; simp_rw [hind_int] at hfn; exact hfn
  have hsum_ii : IntervalIntegrable (fun s ↦ (2 / (M : ℝ)) *
      ∑ k : Fin M, (Set.Ioc (0 : ℝ) (c k)).indicator (fun _ ↦ (1 : ℝ)) s * ψ' s) volume 0 1 := by
    have hs := IntervalIntegrable.sum (s := Finset.univ) hterm_ii
    have heq : (∑ k : Fin M, fun s ↦ (Set.Ioc (0 : ℝ) (c k)).indicator (fun _ ↦ (1 : ℝ)) s *
        ψ' s) = fun s ↦ ∑ k : Fin M, (Set.Ioc (0 : ℝ) (c k)).indicator (fun _ ↦ (1 : ℝ)) s *
        ψ' s := funext fun s ↦ by simp
    rw [heq] at hs; exact hs.const_mul (2 / (M : ℝ))
  rw [hexpand, intervalIntegral.integral_add (hψ'_ii.const_mul (-1)) hsum_ii,
    hconst_int, zero_add, intervalIntegral.integral_const_mul, hsum_int]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hψ_nn (c k) (hc_mem k))

private lemma abs_stepIndicatorSum_le_one {M : ℕ} (hM : 0 < M) (c : Fin M → ℝ) (s : ℝ) :
    |stepIndicatorSum M c s| ≤ 1 := by
  dsimp [stepIndicatorSum]
  have hsum_nn : 0 ≤ ∑ k : Fin M, (Set.Ioc (0 : ℝ) (c k)).indicator (fun _ ↦ (1 : ℝ)) s :=
    Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s
  have hsum_le : (∑ k : Fin M, (Set.Ioc (0 : ℝ) (c k)).indicator (fun _ ↦ (1 : ℝ)) s) ≤ M :=
    (Finset.sum_le_sum fun k _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) s).trans_eq
      (by simp)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [abs_le]; constructor
  · have : 0 ≤ (2 / (M : ℝ)) * ∑ k : Fin M,
        (Set.Ioc (0 : ℝ) (c k)).indicator (fun _ ↦ (1 : ℝ)) s := by positivity
    linarith
  · have : (2 / (M : ℝ)) * ∑ k : Fin M,
        (Set.Ioc (0 : ℝ) (c k)).indicator (fun _ ↦ (1 : ℝ)) s ≤ 2 :=
      (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by field_simp [hM_pos.ne'])
    linarith

/-- **Archimedes's arc-length inequality for enclosed concave curves on `[0, 1]`**: if `φ₁, φ₂`
are continuous on `[0, 1]`, differentiable on `(0, 1)`, `φ₁` is concave on `(0, 1)`,
`s ↦ √(1 + deriv φ₂ s ^ 2)` is integrable on `(0, 1)`, `φ₁ 0 = φ₂ 0`, `φ₁ 1 = φ₂ 1`, and
`φ₁ ≤ φ₂` on `[0, 1]`, then
`∫ s in (0 : ℝ)..1, √(1 + deriv φ₁ s ^ 2) ≤ ∫ s in (0 : ℝ)..1, √(1 + deriv φ₂ s ^ 2)`. -/
theorem integral_arcLength_concave_le {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁_cont : ContinuousOn φ₁ (Set.Icc (0 : ℝ) 1))
    (hφ₂_cont : ContinuousOn φ₂ (Set.Icc (0 : ℝ) 1))
    (hφ₁_diff : DifferentiableOn ℝ φ₁ (Set.Ioo (0 : ℝ) 1))
    (hφ₂_diff : DifferentiableOn ℝ φ₂ (Set.Ioo (0 : ℝ) 1))
    (hφ₁_conc : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) φ₁)
    (hφ₂_int : IntegrableOn (fun s ↦ √(1 + deriv φ₂ s ^ 2)) (Set.Ioo (0 : ℝ) 1))
    (h0 : φ₁ 0 = φ₂ 0) (h1 : φ₁ 1 = φ₂ 1) (hle : ∀ s ∈ Set.Icc (0 : ℝ) 1, φ₁ s ≤ φ₂ s) :
    ∫ s in (0 : ℝ)..1, √(1 + deriv φ₁ s ^ 2) ≤ ∫ s in (0 : ℝ)..1, √(1 + deriv φ₂ s ^ 2) := by
  have hφ₁_d_int := integrableOn_deriv_of_concaveOn_Ioo hφ₁_cont hφ₁_diff hφ₁_conc
  have hφ₂_d_int : IntegrableOn (deriv φ₂) (Set.Ioo (0 : ℝ) 1) := by
    refine hφ₂_int.mono' (aestronglyMeasurable_deriv φ₂ _) (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_eq_abs]; refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [sq_abs, Real.sq_sqrt (by positivity)]; linarith
  have hφ₁_arc_int := integrableOn_arcIntegrand_of_integrableOn_deriv hφ₁_d_int
  have hanti₁ := antitoneOn_deriv_of_concaveOn_Ioo hφ₁_diff hφ₁_conc
  let g : ℝ → ℝ := fun s ↦ arcSlopeAngleSin (deriv φ₁ s)
  let ψ : ℝ → ℝ := fun s ↦ φ₂ s - φ₁ s
  let ψ' : ℝ → ℝ := fun s ↦ deriv φ₂ s - deriv φ₁ s
  have hg_anti : AntitoneOn g (Set.Ioo (0 : ℝ) 1) :=
    fun s₁ hs₁ s₂ hs₂ hle_s ↦ monotone_arcSlopeAngleSin (hanti₁ hs₁ hs₂ hle_s)
  have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := hφ₂_cont.sub hφ₁_cont
  have hψ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' s) s := fun s hs ↦
    (hφ₂_diff.differentiableAt (Ioo_mem_nhds hs.1 hs.2)).hasDerivAt.sub
      (hφ₁_diff.differentiableAt (Ioo_mem_nhds hs.1 hs.2)).hasDerivAt
  have hψ'_int : IntegrableOn ψ' (Set.Ioo (0 : ℝ) 1) := hφ₂_d_int.sub hφ₁_d_int
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (continuous_id.div ((continuous_const.add (continuous_id.pow 2)).sqrt)
      fun p ↦ (Real.sqrt_pos.mpr
        (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg p))).ne').comp_aestronglyMeasurable
      hφ₁_d_int.aestronglyMeasurable
  have hgψ'_int : IntegrableOn (fun s ↦ g s * ψ' s) (Set.Ioo (0 : ℝ) 1) :=
    hψ'_int.abs.mono' (hg_meas.mul hψ'_int.aestronglyMeasurable) (ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _)
        (abs_arcSlopeAngleSin_le_one _))
  have hgψ'_ii : IntervalIntegrable (fun s ↦ g s * ψ' s) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hgψ'_int
  have hstep_lb : ∀ M : ℕ, 0 < M →
      -(2 / (M : ℝ)) * (∫ s in (0 : ℝ)..1, |ψ' s|) ≤ ∫ s in (0 : ℝ)..1, g s * ψ' s := by
    intro M hM
    obtain ⟨c, hc_mem, hh_eq_step⟩ := exists_stepApprox_ae_eq_on_Ioo hg_anti M
    have hM_meas : Measurable (stepIndicatorSum M c) := measurable_const.add (measurable_const.mul
      (Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc))
    have hhψ'_int : IntegrableOn (fun s ↦ stepIndicatorSum M c s * ψ' s) (Set.Ioo (0 : ℝ) 1) :=
      hψ'_int.abs.mono' (hM_meas.aestronglyMeasurable.mul hψ'_int.aestronglyMeasurable)
        (ae_of_all _ fun s ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_stepIndicatorSum_le_one hM c s))
    have hstep_nonneg : 0 ≤ ∫ s in (0 : ℝ)..1, stepIndicatorSum M c s * ψ' s :=
      integral_stepIndicatorSum_mul_nonneg hψ_cont hψ_deriv hψ'_int (by dsimp [ψ]; linarith)
        (by dsimp [ψ]; linarith) (fun s hs ↦ sub_nonneg.mpr (hle s hs)) hc_mem
    have hae_le : (fun s ↦ |(g s - stepIndicatorSum M c s) * ψ' s|)
        ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun s ↦ (2 / (M : ℝ)) * |ψ' s| := by
      filter_upwards [hh_eq_step] with s hs
      rw [abs_mul, hs]
      exact mul_le_mul_of_nonneg_right (by
        rw [abs_sub_comm]
        exact abs_stepGridSum_sub_le hM (abs_le.mp (abs_arcSlopeAngleSin_le_one (deriv φ₁ s))))
        (abs_nonneg _)
    have hmono_Ioo : ∫ x in Set.Ioo (0 : ℝ) 1, |(g x - stepIndicatorSum M c x) * ψ' x| ≤
        ∫ x in Set.Ioo (0 : ℝ) 1, (2 / (M : ℝ)) * |ψ' x| :=
      setIntegral_mono_ae_restrict ((hgψ'_int.sub hhψ'_int).congr_fun
        (fun s _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioo |>.abs)
        (hψ'_int.abs.const_mul _) hae_le
    have hdiff_bd : |∫ s in (0 : ℝ)..1, (g s - stepIndicatorSum M c s) * ψ' s| ≤
        (2 / (M : ℝ)) * ∫ s in (0 : ℝ)..1, |ψ' s| := by
      refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
      rw [intervalIntegral.integral_of_le zero_le_one,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine hmono_Ioo.trans_eq ?_
      rw [integral_const_mul, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one]
    have hhψ'_ii : IntervalIntegrable (fun s ↦ stepIndicatorSum M c s * ψ' s) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hhψ'_int
    have hsplit : ∫ s in (0 : ℝ)..1, (g s - stepIndicatorSum M c s) * ψ' s =
        (∫ s in (0 : ℝ)..1, g s * ψ' s) - (∫ s in (0 : ℝ)..1, stepIndicatorSum M c s * ψ' s) := by
      simp_rw [sub_mul]; exact intervalIntegral.integral_sub hgψ'_ii hhψ'_ii
    rw [hsplit, abs_le] at hdiff_bd; linarith
  have hlim : Tendsto (fun M : ℕ ↦ (2 / ((M + 1 : ℕ) : ℝ)) * ∫ s in (0 : ℝ)..1, |ψ' s|)
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun M : ℕ ↦ (2 : ℝ) / ((M + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using (h2.mul_const (∫ s in (0 : ℝ)..1, |ψ' s|))
  have hnonneg_gap : 0 ≤ ∫ s in (0 : ℝ)..1, g s * ψ' s := by
    refine ge_of_tendsto (by simpa using tendsto_const_nhds.add hlim)
      (Eventually.of_forall fun M ↦ ?_)
    have h := hstep_lb (M + 1) (Nat.succ_pos M)
    push_cast at h
    linarith
  have hφ₁_arc_ii : IntervalIntegrable (fun s ↦ arcIntegrand (deriv φ₁ s)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hφ₁_arc_int
  have hφ₂_arc_ii : IntervalIntegrable (fun s ↦ arcIntegrand (deriv φ₂ s)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hφ₂_int
  have hmono_int := intervalIntegral.integral_mono zero_le_one
    (hφ₁_arc_ii.add hgψ'_ii) hφ₂_arc_ii
    fun s ↦ arcIntegrand_convex_ineq (deriv φ₁ s) (deriv φ₂ s)
  rw [intervalIntegral.integral_add hφ₁_arc_ii hgψ'_ii] at hmono_int
  change ∫ s in (0 : ℝ)..1, arcIntegrand (deriv φ₁ s) ≤
    ∫ s in (0 : ℝ)..1, arcIntegrand (deriv φ₂ s)
  linarith

/-- Archimedes's arc-length inequality when `φ₂` is monotone on `[0, 1]`. -/
theorem integral_arcLength_concave_le_of_monotoneOn {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁_cont : ContinuousOn φ₁ (Set.Icc (0 : ℝ) 1))
    (hφ₂_cont : ContinuousOn φ₂ (Set.Icc (0 : ℝ) 1))
    (hφ₁_diff : DifferentiableOn ℝ φ₁ (Set.Ioo (0 : ℝ) 1))
    (hφ₂_diff : DifferentiableOn ℝ φ₂ (Set.Ioo (0 : ℝ) 1))
    (hφ₁_conc : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) φ₁)
    (hφ₂_mono : MonotoneOn φ₂ (Set.Icc (0 : ℝ) 1))
    (h0 : φ₁ 0 = φ₂ 0) (h1 : φ₁ 1 = φ₂ 1) (hle : ∀ s ∈ Set.Icc (0 : ℝ) 1, φ₁ s ≤ φ₂ s) :
    ∫ s in (0 : ℝ)..1, √(1 + deriv φ₁ s ^ 2) ≤ ∫ s in (0 : ℝ)..1, √(1 + deriv φ₂ s ^ 2) := by
  have hderiv_nn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ deriv φ₂ s := fun s hs ↦ by
    have hds := (hφ₂_diff.differentiableAt (Ioo_mem_nhds hs.1 hs.2)).hasDerivAt
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hds).mono_left
      (nhdsWithin_mono s ((Set.subset_compl_singleton_iff (s := Set.Ioi s)).mpr (lt_irrefl s)))) ?_
    filter_upwards [Ioo_mem_nhdsGT hs.2] with y ⟨hsy, hy1⟩
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hφ₂_mono ⟨hs.1.le, hs.2.le⟩ ⟨(hs.1.trans hsy).le, hy1.le⟩
      hsy.le)) (sub_pos.mpr hsy).le
  have hφ₂_d_int : IntegrableOn (deriv φ₂) (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_deriv_of_nonneg hφ₂_cont
      (fun s hs ↦ (hφ₂_diff.differentiableAt (Ioo_mem_nhds hs.1 hs.2)).hasDerivAt)
      hderiv_nn).mono_set Set.Ioo_subset_Ioc_self
  exact integral_arcLength_concave_le hφ₁_cont hφ₂_cont hφ₁_diff hφ₂_diff hφ₁_conc
    (integrableOn_arcIntegrand_of_integrableOn_deriv hφ₂_d_int) h0 h1 hle

private lemma rocArcLength_le_optimal_of_concave_core {𝒳 : Type*} [MeasurableSpace 𝒳]
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {tStar t : 𝒳 → ℝ} (htStar_m : Measurable tStar) (ht_m : Measurable t)
    {fPos_t fNeg_t fPos_s fNeg_s : ℝ → ℝ}
    (hfPos_t_eq : PPos.map t = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos_t τ))
    (hfNeg_t_eq : PNeg.map t = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg_t τ))
    (hfPos_t_c : Continuous fPos_t) (hfNeg_t_c : Continuous fNeg_t)
    (hfPos_t_nn : ∀ τ, 0 ≤ fPos_t τ) (hfNeg_t_pos : ∀ τ, 0 < fNeg_t τ)
    (hfPos_s_eq : PPos.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos_s τ))
    (hfNeg_s_eq : PNeg.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg_s τ))
    (hfPos_s_c : Continuous fPos_s) (hfNeg_s_c : Continuous fNeg_s)
    (hfPos_s_nn : ∀ τ, 0 ≤ fPos_s τ) (hfNeg_s_pos : ∀ τ, 0 < fNeg_s τ)
    (ht_conc : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (rocCurve (PPos.map t) (PNeg.map t)))
    (hdom : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      rocCurve (PPos.map t) (PNeg.map t) s ≤ rocCurve (PPos.map tStar) (PNeg.map tStar) s) :
    rocArcLength fPos_t fNeg_t ≤ rocArcLength fPos_s fNeg_s := by
  have _ : IsProbabilityMeasure (PPos.map t) :=
    (Measure.isProbabilityMeasure_map_iff ht_m.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (PNeg.map t) :=
    (Measure.isProbabilityMeasure_map_iff ht_m.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (PPos.map tStar) :=
    (Measure.isProbabilityMeasure_map_iff htStar_m.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (PNeg.map tStar) :=
    (Measure.isProbabilityMeasure_map_iff htStar_m.aemeasurable).mpr inferInstance
  have hconc_ext : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (rocCurveExt (PPos.map t) (PNeg.map t)) :=
    ⟨convex_Ioo 0 1, fun x hx y hy a b ha hb hab ↦ by
      rw [rocCurveExt_eq_rocCurve _ _ hx, rocCurveExt_eq_rocCurve _ _ hy,
        rocCurveExt_eq_rocCurve _ _ ((convex_Ioo 0 1) hx hy ha hb hab)]
      exact ht_conc.2 hx hy ha hb hab⟩
  have harc_le := integral_arcLength_concave_le_of_monotoneOn
    (continuousOn_rocCurveExt_Icc_of_withDensity hfPos_t_eq hfNeg_t_eq hfNeg_t_c.aemeasurable
      hfNeg_t_pos)
    (continuousOn_rocCurveExt_Icc_of_withDensity hfPos_s_eq hfNeg_s_eq hfNeg_s_c.aemeasurable
      hfNeg_s_pos)
    (differentiableOn_rocCurveExt_Ioo hfPos_t_eq hfNeg_t_eq hfPos_t_c hfNeg_t_c hfPos_t_nn
      hfNeg_t_pos)
    (differentiableOn_rocCurveExt_Ioo hfPos_s_eq hfNeg_s_eq hfPos_s_c hfNeg_s_c hfPos_s_nn
      hfNeg_s_pos)
    hconc_ext (monotoneOn_rocCurveExt_Icc _ _) (by simp) (by simp)
    fun s _ ↦ rocCurveExt_le_of_rocCurve_le hdom s
  rw [integral_rocCurveExt_arcLength_eq_rocArcLength hfPos_t_eq hfNeg_t_eq hfPos_t_c hfNeg_t_c
      hfPos_t_nn hfNeg_t_pos,
    integral_rocCurveExt_arcLength_eq_rocArcLength hfPos_s_eq hfNeg_s_eq hfPos_s_c hfNeg_s_c
      hfPos_s_nn hfNeg_s_pos] at harc_le
  exact harc_le

/-- **Proposition 2 (`\label{prop.convex.longest}`, Appendix B)**: combining Neyman–Pearson ROC
domination with Archimedes's inequality, any score `t` with continuous pushforward densities
`fPos_t ≥ 0, fNeg_t > 0` and concave ROC curve on `(0, 1)` has arc length at most that of the
optimal score `tStar`. -/
theorem rocArcLength_le_optimal_of_concave {𝒳 : Type*} [MeasurableSpace 𝒳]
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    (hPQ : PPos ≪ PNeg) {γ : ℝ → ℝ} (hγ_mono : StrictMonoOn γ (Set.Ici 0))
    {tStar : 𝒳 → ℝ} (htStar_m : Measurable tStar)
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ ((PPos.rnDeriv PNeg x).toReal))
    {t : 𝒳 → ℝ} (ht_m : Measurable t) {fPos_t fNeg_t fPos_s fNeg_s : ℝ → ℝ}
    (hfPos_t_eq : PPos.map t = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos_t τ))
    (hfNeg_t_eq : PNeg.map t = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg_t τ))
    (hfPos_t_c : Continuous fPos_t) (hfNeg_t_c : Continuous fNeg_t)
    (hfPos_t_nn : ∀ τ, 0 ≤ fPos_t τ) (hfNeg_t_pos : ∀ τ, 0 < fNeg_t τ)
    (hfPos_s_eq : PPos.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos_s τ))
    (hfNeg_s_eq : PNeg.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg_s τ))
    (hfPos_s_c : Continuous fPos_s) (hfNeg_s_c : Continuous fNeg_s)
    (hfPos_s_nn : ∀ τ, 0 ≤ fPos_s τ) (hfNeg_s_pos : ∀ τ, 0 < fNeg_s τ)
    (ht_conc : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (rocCurve (PPos.map t) (PNeg.map t))) :
    rocArcLength fPos_t fNeg_t ≤ rocArcLength fPos_s fNeg_s := by
  have _ : IsProbabilityMeasure (PNeg.map tStar) :=
    (Measure.isProbabilityMeasure_map_iff htStar_m.aemeasurable).mpr inferInstance
  exact rocArcLength_le_optimal_of_concave_core htStar_m ht_m hfPos_t_eq hfNeg_t_eq hfPos_t_c
    hfNeg_t_c hfPos_t_nn hfNeg_t_pos hfPos_s_eq hfNeg_s_eq hfPos_s_c hfNeg_s_c hfPos_s_nn
    hfNeg_s_pos ht_conc (rocCurve_le_optimal hPQ hγ_mono htStar_m htStar_ae
      (continuous_survivalFun_of_eq_withDensity hfNeg_s_eq) ht_m)

/-- **Proposition 2, `(0, ∞)` variant**: same extremality inequality for `StrictMonoOn γ (Ioi 0)`
when `0 < PPos.rnDeriv PNeg x` `PNeg`-a.e. -/
theorem rocArcLength_le_optimal_of_concave_Ioi {𝒳 : Type*} [MeasurableSpace 𝒳]
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    (hPQ : PPos ≪ PNeg) {γ : ℝ → ℝ} (hγ_mono : StrictMonoOn γ (Set.Ioi 0))
    (hpos : ∀ᵐ x ∂PNeg, 0 < PPos.rnDeriv PNeg x) {tStar : 𝒳 → ℝ} (htStar_m : Measurable tStar)
    (htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ ((PPos.rnDeriv PNeg x).toReal))
    {t : 𝒳 → ℝ} (ht_m : Measurable t) {fPos_t fNeg_t fPos_s fNeg_s : ℝ → ℝ}
    (hfPos_t_eq : PPos.map t = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos_t τ))
    (hfNeg_t_eq : PNeg.map t = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg_t τ))
    (hfPos_t_c : Continuous fPos_t) (hfNeg_t_c : Continuous fNeg_t)
    (hfPos_t_nn : ∀ τ, 0 ≤ fPos_t τ) (hfNeg_t_pos : ∀ τ, 0 < fNeg_t τ)
    (hfPos_s_eq : PPos.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fPos_s τ))
    (hfNeg_s_eq : PNeg.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (fNeg_s τ))
    (hfPos_s_c : Continuous fPos_s) (hfNeg_s_c : Continuous fNeg_s)
    (hfPos_s_nn : ∀ τ, 0 ≤ fPos_s τ) (hfNeg_s_pos : ∀ τ, 0 < fNeg_s τ)
    (ht_conc : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (rocCurve (PPos.map t) (PNeg.map t))) :
    rocArcLength fPos_t fNeg_t ≤ rocArcLength fPos_s fNeg_s := by
  have _ : IsProbabilityMeasure (PNeg.map tStar) :=
    (Measure.isProbabilityMeasure_map_iff htStar_m.aemeasurable).mpr inferInstance
  exact rocArcLength_le_optimal_of_concave_core htStar_m ht_m hfPos_t_eq hfNeg_t_eq hfPos_t_c
    hfNeg_t_c hfPos_t_nn hfNeg_t_pos hfPos_s_eq hfNeg_s_eq hfPos_s_c hfNeg_s_c hfPos_s_nn
    hfNeg_s_pos ht_conc (rocCurve_le_optimal_Ioi hPQ hγ_mono hpos htStar_m htStar_ae
      (continuous_survivalFun_of_eq_withDensity hfNeg_s_eq) ht_m)

end Archimedes

/-! ### Concrete Gaussian extremality witnesses -/

section Witnesses

private lemma gaussianPDFReal_div_eq_exp (x : ℝ) :
    gaussianPDFReal 1 1 x / gaussianPDFReal (-1) 1 x = Real.exp (2 * x) := by
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  have hpre : (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hpre, ← Real.exp_sub]
  congr 1; norm_num; ring

private lemma cdf_gaussianReal_zero_one_zero : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
  have hneg : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have heq_mass : (gaussianReal 0 1).real (Set.Iic 0) = (gaussianReal 0 1).real (Set.Ici 0) := by
    conv_lhs => rw [← hneg, map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1; ext x; simp
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h1 : (gaussianReal 0 1).real (Set.Ioi 0) = 1 - cdf (gaussianReal 0 1) 0 :=
    Measure.measureReal_Ioi_eq_one_sub_cdf (gaussianReal 0 1) 0
  have h2 : (gaussianReal 0 1).real (Set.Ioi 0) = (gaussianReal 0 1).real (Set.Ici 0) :=
    measureReal_congr Ioi_ae_eq_Ici
  rw [← heq_mass, ← cdf_eq_real] at h2
  linarith

/-- **1D Gaussian witness (`N(1, 1)` vs `N(-1, 1)`)**: `tStar x = x = (1 / 2) * log (p₊ x / p₋ x)`
attains equality in Eq. (4) (`fDiv rocDivGenerator`), has concave `rocCurve` on `(0, 1)` and
`rocCurveExt` on `[0, 1]`, satisfies Eq. (6) with slope `exp (-2)` at `s₀ = 1 / 2`, and
dominates the reversed score `x ↦ -x` on `(0, 1)`. -/
theorem gaussian_one_neg_one_optimal_score :
    let PPos := gaussianReal 1 1
    let PNeg := gaussianReal (-1) 1
    let tStar : ℝ → ℝ := id
    (∀ x, (1 / 2 : ℝ) * Real.log (gaussianPDFReal 1 1 x / gaussianPDFReal (-1) 1 x) = tStar x) ∧
      InformationTheory.fDiv rocDivGenerator (PPos.map tStar) (PNeg.map tStar) =
        InformationTheory.fDiv rocDivGenerator PPos PNeg ∧
      (ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (rocCurve (PPos.map tStar) (PNeg.map tStar)) ∧
        ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (rocCurveExt (PPos.map tStar) (PNeg.map tStar))) ∧
      deriv (rocCurve (PPos.map tStar) (PNeg.map tStar)) (1 / 2) = Real.exp (-2) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1,
        rocCurve (PPos.map fun x ↦ -x) (PNeg.map fun x ↦ -x) s ≤
          rocCurve (PPos.map tStar) (PNeg.map tStar) s) := by
  let PPos := gaussianReal 1 1; let PNeg := gaussianReal (-1) 1
  let pPos := gaussianPDFReal 1 1; let pNeg := gaussianPDFReal (-1) 1
  let γ : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * Real.log r
  let tStar : ℝ → ℝ := id
  have hγ_eq : ∀ x, γ (pPos x / pNeg x) = tStar x := fun x ↦ by
    dsimp [γ, pPos, pNeg, tStar]; rw [gaussianPDFReal_div_eq_exp, Real.log_exp]; ring
  have hγ_mono : StrictMonoOn γ (Set.Ioi 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦
    mul_lt_mul_of_pos_left (Real.log_lt_log hr₁ hlt) (by norm_num)
  have hγ_meas : Measurable γ := measurable_const.mul Real.measurable_log
  have hPPos_eq : PPos = volume.withDensity fun x ↦ ENNReal.ofReal (pPos x) := by
    dsimp [PPos, pPos]; rw [gaussianReal_of_var_ne_zero 1 one_ne_zero, gaussianPDF_def]
  have hPNeg_eq : PNeg = volume.withDensity fun x ↦ ENNReal.ofReal (pNeg x) := by
    dsimp [PNeg, pNeg]; rw [gaussianReal_of_var_ne_zero (-1) one_ne_zero, gaussianPDF_def]
  have hpPos_c : Continuous pPos := by dsimp [pPos]; rw [gaussianPDFReal_def]; fun_prop
  have hpNeg_c : Continuous pNeg := by dsimp [pNeg]; rw [gaussianPDFReal_def]; fun_prop
  have hpPos_pos : ∀ x, 0 < pPos x := fun x ↦ gaussianPDFReal_pos 1 1 x one_ne_zero
  have hpNeg_pos : ∀ x, 0 < pNeg x := fun x ↦ gaussianPDFReal_pos (-1) 1 x one_ne_zero
  have hPQ : PPos ≪ PNeg :=
    (gaussianReal_absolutelyContinuous 1 one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' (-1) one_ne_zero)
  have hdata := toReal_rnDeriv_eq_div_withDensity hPPos_eq hPNeg_eq hpPos_c.aemeasurable
    hpNeg_c.aemeasurable (ae_of_all _ fun x ↦ (hpPos_pos x).le)
    (ae_of_all _ fun x ↦ (hpNeg_pos x).le)
  have hrn_pos : ∀ᵐ x ∂PNeg, 0 < PPos.rnDeriv PNeg x := by
    filter_upwards [hdata] with x hx
    exact (ENNReal.toReal_pos_iff.mp (by rw [hx]; exact div_pos (hpPos_pos x) (hpNeg_pos x))).1
  have htStar_ae : tStar =ᵐ[PNeg] fun x ↦ γ (pPos x / pNeg x) := ae_of_all _ fun x ↦ (hγ_eq x).symm
  have htStar_rn : tStar =ᵐ[PNeg] fun x ↦ γ ((PPos.rnDeriv PNeg x).toReal) := by
    filter_upwards [htStar_ae, hdata] with x h1 h2; rw [h1, h2]
  have hmap_pos : PPos.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (pPos τ) := by
    rw [Measure.map_id, hPPos_eq]
  have hmap_neg : PNeg.map tStar = volume.withDensity fun τ ↦ ENNReal.ofReal (pNeg τ) := by
    rw [Measure.map_id, hPNeg_eq]
  have hsurv_half : survivalFun (PNeg.map tStar) (-1) = 1 / 2 := by
    rw [Measure.map_id, survivalFun_def]
    have hmap_add : PNeg.map (· + 1) = gaussianReal 0 1 := by
      simpa [PNeg] using gaussianReal_map_add_const (μ := -1) (v := 1) 1
    have hcdf_neg1 : cdf PNeg (-1) = 1 / 2 := by
      rw [cdf_eq_real, ← cdf_gaussianReal_zero_one_zero, cdf_eq_real, ← hmap_add,
        map_measureReal_apply (by fun_prop) measurableSet_Iic]
      congr 1; ext x; simp only [Set.mem_preimage, Set.mem_Iic]
      constructor <;> intro h <;> linarith
    rw [hcdf_neg1]; norm_num
  have hinv_half : genInvSurvival (survivalFun (PNeg.map tStar)) (1 / 2) = tStar (-1) := by
    have hanti := strictAnti_survivalFun_of_eq_withDensity hmap_neg hpNeg_c.aemeasurable hpNeg_pos
    rw [← hsurv_half, genInvSurvival_survivalFun_apply hanti (-1)]; rfl
  have hfDiv_eq := fDiv_rocDivGenerator_map_eq_of_strictMonoOn_Ioi hPQ hγ_mono
    hγ_meas hrn_pos measurable_id htStar_rn
  have hconc := concaveOn_rocCurve_optimal_Ioi hPPos_eq hPNeg_eq hpPos_c.aemeasurable
    hpNeg_c.aemeasurable (ae_of_all _ hpPos_pos) (ae_of_all _ hpNeg_pos) hPQ hγ_mono hγ_meas
    measurable_id htStar_ae hmap_pos hmap_neg hpPos_c hpNeg_c (fun x ↦ (hpPos_pos x).le) hpNeg_pos
  have hslope := deriv_rocCurve_optimal_eq_ratio measurable_id hmap_pos hmap_neg
    hpPos_c.aemeasurable hpNeg_c.aemeasurable (ae_of_all _ fun x ↦ (hpPos_pos x).le) hpNeg_pos
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) hinv_half hpPos_c.continuousAt hpNeg_c.continuousAt
    (rfl : pPos (tStar (-1)) / pNeg (tStar (-1)) = pPos (-1) / pNeg (-1))
  have hslope_exp : deriv (rocCurve (PPos.map tStar) (PNeg.map tStar)) (1 / 2) = Real.exp (-2) := by
    rw [hslope, gaussianPDFReal_div_eq_exp]; norm_num
  have hdom := rocCurve_le_optimal_Ioi hPQ hγ_mono hrn_pos measurable_id htStar_rn
    (continuous_survivalFun_of_eq_withDensity hmap_neg) measurable_neg
  exact ⟨hγ_eq, hfDiv_eq, hconc, hslope_exp, hdom⟩

/-- **2D Gaussian projection witness**: on `PPos = N(1, 1) × N(0, 1)` vs
`PNeg = N(-1, 1) × N(0, 1)`, the non-injective optimal score `tStar (x, y) = x` dominates
`t_sub (x, y) = (x + y) / √2` pointwise on `(0, 1)` and maximizes concave ROC arc length
(Proposition 2). -/
theorem gaussian_prod_suboptimal_domination_and_arcLength :
    let PPos := (gaussianReal 1 1).prod (gaussianReal 0 1)
    let PNeg := (gaussianReal (-1) 1).prod (gaussianReal 0 1)
    let tStar : ℝ × ℝ → ℝ := Prod.fst
    let t_sub : ℝ × ℝ → ℝ := fun p ↦ (p.1 + p.2) / √2
    (∀ s ∈ Set.Ioo (0 : ℝ) 1,
      rocCurve (PPos.map t_sub) (PNeg.map t_sub) s ≤
        rocCurve (PPos.map tStar) (PNeg.map tStar) s) ∧
      rocArcLength (gaussianPDFReal (1 / √2) 1) (gaussianPDFReal (-1 / √2) 1) ≤
        rocArcLength (gaussianPDFReal 1 1) (gaussianPDFReal (-1) 1) := by
  let PPos := (gaussianReal 1 1).prod (gaussianReal 0 1)
  let PNeg := (gaussianReal (-1) 1).prod (gaussianReal 0 1)
  let tStar : ℝ × ℝ → ℝ := Prod.fst
  let t_sub : ℝ × ℝ → ℝ := fun p ↦ (p.1 + p.2) / √2
  let ν : Measure (ℝ × ℝ) := volume.prod volume
  let pPos : ℝ × ℝ → ℝ := fun p ↦ gaussianPDFReal 1 1 p.1 * gaussianPDFReal 0 1 p.2
  let pNeg : ℝ × ℝ → ℝ := fun p ↦ gaussianPDFReal (-1) 1 p.1 * gaussianPDFReal 0 1 p.2
  have hPPos_eq : PPos = ν.withDensity fun p ↦ ENNReal.ofReal (pPos p) := by
    dsimp [PPos, ν, pPos]
    rw [gaussianReal_of_var_ne_zero 1 one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      prod_withDensity (measurable_gaussianPDF 1 1) (measurable_gaussianPDF 0 1)]
    congr 1; ext p; simp [gaussianPDF_def, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ p.1)]
  have hPNeg_eq : PNeg = ν.withDensity fun p ↦ ENNReal.ofReal (pNeg p) := by
    dsimp [PNeg, ν, pNeg]
    rw [gaussianReal_of_var_ne_zero (-1) one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      prod_withDensity (measurable_gaussianPDF (-1) 1) (measurable_gaussianPDF 0 1)]
    congr 1; ext p; simp [gaussianPDF_def, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ p.1)]
  have hpPos_m : AEMeasurable pPos ν :=
    ((measurable_gaussianPDFReal 1 1).comp measurable_fst).mul
      ((measurable_gaussianPDFReal 0 1).comp measurable_snd) |>.aemeasurable
  have hpNeg_m : AEMeasurable pNeg ν :=
    ((measurable_gaussianPDFReal (-1) 1).comp measurable_fst).mul
      ((measurable_gaussianPDFReal 0 1).comp measurable_snd) |>.aemeasurable
  have hpPos_pos : ∀ p, 0 < pPos p := fun p ↦
    mul_pos (gaussianPDFReal_pos 1 1 p.1 one_ne_zero) (gaussianPDFReal_pos 0 1 p.2 one_ne_zero)
  have hpNeg_pos : ∀ p, 0 < pNeg p := fun p ↦
    mul_pos (gaussianPDFReal_pos (-1) 1 p.1 one_ne_zero) (gaussianPDFReal_pos 0 1 p.2 one_ne_zero)
  have hν_ac_neg : ν ≪ PNeg := by
    rw [hPNeg_eq]
    exact withDensity_absolutelyContinuous' hpNeg_m.ennreal_ofReal
      (ae_of_all _ fun p ↦ (ENNReal.ofReal_pos.mpr (hpNeg_pos p)).ne')
  have hPQ : PPos ≪ PNeg := (hPPos_eq ▸ withDensity_absolutelyContinuous ν _).trans hν_ac_neg
  have hdata := toReal_rnDeriv_eq_div_withDensity hPPos_eq hPNeg_eq hpPos_m hpNeg_m
    (ae_of_all _ fun p ↦ (hpPos_pos p).le) (ae_of_all _ fun p ↦ (hpNeg_pos p).le)
  have hrn_pos : ∀ᵐ p ∂PNeg, 0 < PPos.rnDeriv PNeg p := by
    filter_upwards [hdata] with p hp
    exact (ENNReal.toReal_pos_iff.mp (by rw [hp]; exact div_pos (hpPos_pos p) (hpNeg_pos p))).1
  let γ : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * Real.log r
  have hγ_mono : StrictMonoOn γ (Set.Ioi 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦
    mul_lt_mul_of_pos_left (Real.log_lt_log hr₁ hlt) (by norm_num)
  have htStar_rn : tStar =ᵐ[PNeg] fun p ↦ γ ((PPos.rnDeriv PNeg p).toReal) := by
    filter_upwards [hdata] with p hp
    have hdiv : pPos p / pNeg p = gaussianPDFReal 1 1 p.1 / gaussianPDFReal (-1) 1 p.1 := by
      dsimp [pPos, pNeg]
      exact mul_div_mul_right _ _ (gaussianPDFReal_pos 0 1 p.2 one_ne_zero).ne'
    rw [hp, hdiv]; dsimp [γ, tStar]; rw [gaussianPDFReal_div_eq_exp, Real.log_exp]; ring
  have hmap_pos_s : PPos.map tStar = volume.withDensity fun τ ↦
      ENNReal.ofReal (gaussianPDFReal 1 1 τ) := by
    dsimp [PPos, tStar]; change ((gaussianReal 1 1).prod (gaussianReal 0 1)).fst = _
    rw [Measure.fst_prod, gaussianReal_of_var_ne_zero 1 one_ne_zero]; rfl
  have hmap_neg_s : PNeg.map tStar = volume.withDensity fun τ ↦
      ENNReal.ofReal (gaussianPDFReal (-1) 1 τ) := by
    dsimp [PNeg, tStar]; change ((gaussianReal (-1) 1).prod (gaussianReal 0 1)).fst = _
    rw [Measure.fst_prod, gaussianReal_of_var_ne_zero (-1) one_ne_zero]; rfl
  have hv_div : ((1 : ℝ≥0) + 1) / .mk ((√2) ^ 2) (sq_nonneg _) = 1 := by
    ext; norm_num [Real.sq_sqrt zero_le_two]
  have hmap_sub (m : ℝ) : ((gaussianReal m 1).prod (gaussianReal 0 1)).map t_sub =
      gaussianReal (m / √2) 1 := by
    have hcomp : t_sub = (· / √2) ∘ fun p : ℝ × ℝ ↦ p.1 + p.2 := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
    change ((gaussianReal m 1) ∗ (gaussianReal 0 1)).map (· / √2) = _
    rw [gaussianReal_conv_gaussianReal, add_zero, gaussianReal_map_div_const, hv_div]
  have hmap_pos_t : PPos.map t_sub = volume.withDensity fun τ ↦
      ENNReal.ofReal (gaussianPDFReal (1 / √2) 1 τ) := by
    dsimp [PPos]; rw [hmap_sub 1, gaussianReal_of_var_ne_zero _ one_ne_zero]; rfl
  have hmap_neg_t : PNeg.map t_sub = volume.withDensity fun τ ↦
      ENNReal.ofReal (gaussianPDFReal (-1 / √2) 1 τ) := by
    dsimp [PNeg]; rw [hmap_sub (-1), gaussianReal_of_var_ne_zero _ one_ne_zero]; rfl
  have hconc_sub :
      ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (rocCurve (PPos.map t_sub) (PNeg.map t_sub)) := by
    have _ : IsProbabilityMeasure (PPos.map t_sub) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable t_sub).aemeasurable).mpr
        inferInstance
    have _ : IsProbabilityMeasure (PNeg.map t_sub) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable t_sub).aemeasurable).mpr
        inferInstance
    let invγ : ℝ → ℝ := fun τ ↦ Real.exp (√2 * τ)
    have hratio : ∀ τ ∈ genInvSurvival (survivalFun (PNeg.map t_sub)) '' Set.Ioo (0 : ℝ) 1,
        gaussianPDFReal (1 / √2) 1 τ / gaussianPDFReal (-1 / √2) 1 τ = invγ τ := fun τ _ ↦ by
      rw [gaussianPDFReal_def, gaussianPDFReal_def]
      have hpre : (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≠ 0 := by positivity
      rw [mul_div_mul_left _ _ hpre, ← Real.exp_sub]
      congr 1; dsimp [invγ]
      have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      field_simp; ring_nf; rw [show (√2 : ℝ) ^ 3 = √2 ^ 2 * √2 by ring, h2]; ring
    exact concaveOn_rocCurve_of_ratio_eq_inv hmap_pos_t hmap_neg_t
      (by rw [gaussianPDFReal_def]; fun_prop) (by rw [gaussianPDFReal_def]; fun_prop)
      (gaussianPDFReal_nonneg _ _) (fun τ ↦ gaussianPDFReal_pos _ 1 τ one_ne_zero)
      hratio fun τ₁ _ τ₂ _ hle ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle
        (Real.sqrt_nonneg 2))
  have hdom := rocCurve_le_optimal_Ioi hPQ hγ_mono hrn_pos measurable_fst htStar_rn
    (continuous_survivalFun_of_eq_withDensity hmap_neg_s) (by fun_prop : Measurable t_sub)
  have harc := rocArcLength_le_optimal_of_concave_Ioi hPQ hγ_mono hrn_pos measurable_fst htStar_rn
    (by fun_prop : Measurable t_sub) hmap_pos_t hmap_neg_t (by rw [gaussianPDFReal_def]; fun_prop)
    (by rw [gaussianPDFReal_def]; fun_prop) (gaussianPDFReal_nonneg _ _)
    (fun τ ↦ gaussianPDFReal_pos _ 1 τ one_ne_zero) hmap_pos_s hmap_neg_s
    (by rw [gaussianPDFReal_def]; fun_prop) (by rw [gaussianPDFReal_def]; fun_prop)
    (gaussianPDFReal_nonneg _ _) (fun τ ↦ gaussianPDFReal_pos _ 1 τ one_ne_zero) hconc_sub
  exact ⟨hdom, harc⟩

end Witnesses

end Papers.arxiv_2110_09651
