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

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.Probability.Cdf.SurvivalInverse
public import PaperLib.Statistics.Classification.RocAuc
public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# ROC Curve Arc Length, Geometric Bounds, and ROC Divergence Foundations

Formalization of Sections 2.2, 2.3, and Appendix A (plus shared ROC divergence definitions from
Section 3) of Song Liu, *Estimating the Arc Length of the Optimal ROC Curve and Lower Bounding the
Maximal AUC* (`arXiv:2110.09651v3`, `neurips_2022.tex`):

* **Score survival (`ProbabilityTheory.survivalFun`)**: $\tilde{F}(\tau) = 1 - F(\tau)$,
  derivative $-f(\tau)$, inverse bridge to `genInvSurvival` / `Measure.quantile`, and inverse
  derivative on $(0, 1)$.
* **ROC curve (`rocCurve`)**: $\tilde{F}_+(\tilde{F}_-^{-1}(s))$, endpoint values
  and limits at $0^+, 1^-$, monotonicity, derivative
  $f_+(\tilde{F}_-^{-1}(s))/f_-(\tilde{F}_-^{-1}(s))$ on $(0, 1)$, and bridge to
  `ProbabilityTheory.distributionalAuc`.
* **ROC arc length (`rocArcLength`, `dataRocArcLength`)**:
  Eq. (1) equating $\int_0^1 \sqrt{1 + \mathrm{ROC}'(s)^2}\,\mathrm{d}s$ with
  $\int_{-\infty}^\infty \sqrt{f_+(\tau)^2 + f_-(\tau)^2}\,\mathrm{d}\tau$ for continuous densities
  with $f_- > 0$, plus Proposition 1 bounds $[\sqrt{2}, 2]$ on $\mathbb{R}$ and
  $(\mathcal{X}, \nu)$.
* **ROC divergence (`rocDivGenerator`)**: strict convexity, $g(1) = 0$,
  subgradient bound at $1$, `InformationTheory.fDiv rocDivGenerator` bridge, symmetry, and
  $[0, 2 - \sqrt{2}]$ bounds.
* **Concrete witnesses**: uniform laws on $(0, 1]$ ($\sqrt{2}$), disjoint uniform laws on
  $(0, 1]$ vs $(1, 2]$ ($2$), and Gaussian laws `gaussianReal 1 1` vs `gaussianReal (-1) 1` and
  `gaussianReal 0 1`.

## Main declarations

* `hasDerivAt_survivalFun_of_eq_withDensity`,
  `hasDerivAt_genInvSurvival_survivalFun`: derivative and inverse survival derivative for
  `ProbabilityTheory.survivalFun`.
* `rocCurve`, `hasDerivAt_rocCurve`,
  `deriv_rocCurve`, `integral_rocCurve_eq_distributionalAuc`:
  probabilistic ROC curve, derivative formula, and AUC bridge.
* `rocArcLength`, `dataRocArcLength`,
  `integral_rocCurve_arcLength_eq_rocArcLength`,
  `rocArcLength_mem_Icc`, `dataRocArcLength_mem_Icc`:
  ROC arc length formula and $[\sqrt{2}, 2]$ bounds.
* `rocDivGenerator`, `convexOn_Ioi_rocDivGenerator`,
  `fDiv_rocDivGenerator_of_withDensity`,
  `fDiv_rocDivGenerator_eq_rocArcLength`: ROC divergence generator and
  $f$-divergence bridge.

## Source correspondence

Anchored to `neurips_2022.tex` (`arXiv:2110.09651v3`):
* Section 2.2: `rocCurve`, `rocCurve_eq_one_sub_cdf_quantile`,
  `monotoneOn_rocCurve_Ioo`, `tendsto_rocCurve_nhdsGT_zero`, `tendsto_rocCurve_nhdsLT_one`.
* Section 2.3 (`\label{eq.length00}`): `rocArcLength`,
  `integral_sqrt_deriv_survivalFun_sq_eq_rocArcLength`,
  `integral_rocCurve_arcLength_eq_rocArcLength`.
* Section 2.3 & Appendix A (`\label{prop.roc}`, `\label{sec.poof.prop.roc}`):
  `sqrt_two_le_rocArcLength`, `rocArcLength_le_two`, `rocArcLength_mem_Icc`,
  `dataRocArcLength_mem_Icc`.
* Section 3 (`\label{sec.fdiv}`): `rocDivGenerator`,
  `convexOn_Ioi_rocDivGenerator`,
  `convexOn_univ_rocDivGenerator`,
  `subgrad_mul_sub_one_le_rocDivGenerator`,
  `fDiv_rocDivGenerator_of_withDensity`, `dataRocArcLength`,
  `dataRocArcLength_comm`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_09651

/-! ### Survival function inverse and density derivative lemmas -/

section SurvivalInverseAndDensity

/-- Complement of `survivalFun μ` satisfies `ProbabilityTheory.IsCdf`. -/
theorem isCdf_one_sub_survivalFun (μ : Measure ℝ) : IsCdf (fun τ ↦ 1 - survivalFun μ τ) := by
  have heq : (fun τ ↦ 1 - survivalFun μ τ) = cdf μ :=
    funext fun τ ↦ by rw [survivalFun_def]; ring
  rw [heq]; exact isCdf_cdf μ

/-- For a probability measure `μ` presented by a real density, `survivalFun μ` is continuous. -/
theorem continuous_survivalFun_of_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) :
    Continuous (survivalFun μ) := by
  have hns : NullSingletonClass μ := by rw [hμ]; infer_instance
  exact continuous_survivalFun_of_noAtoms μ

/-- A real probability measure with an everywhere positive density has strictly decreasing
survival function. -/
theorem strictAnti_survivalFun_of_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hfm : AEMeasurable f)
    (hpos : ∀ t, 0 < f t) : StrictAnti (survivalFun μ) := fun _ _ hxy ↦ by
  rw [survivalFun_def, survivalFun_def]
  exact sub_lt_sub_left (TauCeti.Probability.strictMono_cdf_of_eq_withDensity hμ hfm hpos hxy) 1

/-- Every strictly decreasing survival function is strictly positive everywhere on `ℝ`. -/
theorem survivalFun_pos_of_strictAnti {μ : Measure ℝ} (hanti : StrictAnti (survivalFun μ))
    (τ : ℝ) : 0 < survivalFun μ τ :=
  (survivalFun_nonneg μ (τ + 1)).trans_lt (hanti (lt_add_one τ))

/-- Every strictly decreasing survival function is strictly less than `1` everywhere on `ℝ`. -/
theorem survivalFun_lt_one_of_strictAnti {μ : Measure ℝ} (hanti : StrictAnti (survivalFun μ))
    (τ : ℝ) : survivalFun μ τ < 1 :=
  (hanti (sub_one_lt τ)).trans_le (survivalFun_le_one μ (τ - 1))

/-- Every strictly decreasing survival function maps `ℝ` into `(0, 1)`. -/
theorem survivalFun_mem_Ioo_of_strictAnti {μ : Measure ℝ} (hanti : StrictAnti (survivalFun μ))
    (τ : ℝ) : survivalFun μ τ ∈ Set.Ioo 0 1 :=
  ⟨survivalFun_pos_of_strictAnti hanti τ, survivalFun_lt_one_of_strictAnti hanti τ⟩

/-- If `μ` has nonnegative density `f` continuous at `t`, `survivalFun μ` has derivative
`-f t` at `t`. -/
theorem hasDerivAt_survivalFun_of_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {t : ℝ} (hft : ContinuousAt f t) :
    HasDerivAt (survivalFun μ) (-f t) t := by
  have heq : (fun s ↦ 1 - cdf μ s) = survivalFun μ := funext fun s ↦ (survivalFun_def μ s).symm
  rw [← heq]
  exact (TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ hfm hnn hft).const_sub 1

/-- Bridge between `ProbabilityTheory.genInvSurvival (survivalFun μ)` and `μ.quantile`. -/
@[simp, grind =]
theorem genInvSurvival_survivalFun (μ : Measure ℝ) (s : ℝ) :
    genInvSurvival (survivalFun μ) s = μ.quantile (1 - s) := by
  have hdef : survivalFun μ = fun t ↦ 1 - cdf μ t := funext fun t ↦ survivalFun_def μ t
  rw [hdef, genInvSurvival_one_sub_cdf]

/-- Right-inverse identity `survivalFun μ (genInvSurvival (survivalFun μ) s) = s` on
`(0, 1)` when `survivalFun μ` is continuous. -/
theorem survivalFun_genInvSurvival {μ : Measure ℝ} (hcont : Continuous (survivalFun μ))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    survivalFun μ (genInvSurvival (survivalFun μ) s) = s :=
  apply_genInvSurvival hcont (isCdf_one_sub_survivalFun μ) hs0 hs1

private lemma strictMono_cdf_of_strictAnti_survivalFun {μ : Measure ℝ}
    (hanti : StrictAnti (survivalFun μ)) : StrictMono (cdf μ) := fun x y hxy ↦ by
  have hlt := hanti hxy; rw [survivalFun_def, survivalFun_def] at hlt; linarith

/-- Left-inverse identity `genInvSurvival (survivalFun μ) (survivalFun μ τ) = τ` when
`survivalFun μ` is strictly decreasing. -/
theorem genInvSurvival_survivalFun_apply {μ : Measure ℝ}
    (hanti : StrictAnti (survivalFun μ)) (τ : ℝ) :
    genInvSurvival (survivalFun μ) (survivalFun μ τ) = τ := by
  rw [genInvSurvival_survivalFun, survivalFun_def, sub_sub_cancel]
  have hmem := survivalFun_mem_Ioo_of_strictAnti hanti τ
  rw [survivalFun_def] at hmem
  exact Measure.quantile_cdf μ ((strictMono_cdf_of_strictAnti_survivalFun hanti).strictMonoOn _)
    ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- Continuity of `genInvSurvival (survivalFun μ)` on `(0, 1)` when `survivalFun μ` is
strictly decreasing. -/
theorem continuousOn_genInvSurvival_survivalFun {μ : Measure ℝ}
    (hanti : StrictAnti (survivalFun μ)) :
    ContinuousOn (genInvSurvival (survivalFun μ)) (Set.Ioo 0 1) := by
  have hq := Measure.continuousOn_quantile μ
    ((strictMono_cdf_of_strictAnti_survivalFun hanti).strictMonoOn _)
  have hcomp : ContinuousOn (fun s : ℝ ↦ μ.quantile (1 - s)) (Set.Ioo 0 1) :=
    hq.comp (continuous_const.sub continuous_id).continuousOn fun s hs ↦
      ⟨sub_pos.mpr hs.2, sub_lt_self 1 hs.1⟩
  exact hcomp.congr fun s _ ↦ by rw [genInvSurvival_survivalFun]

/-- Derivative of `genInvSurvival (survivalFun μ)` at `s ∈ (0, 1)` under a positive density `f`
continuous at `genInvSurvival (survivalFun μ) s`. -/
theorem hasDerivAt_genInvSurvival_survivalFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hfm : AEMeasurable f)
    (hpos : ∀ t, 0 < f t) {s : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (hft : ContinuousAt f (genInvSurvival (survivalFun μ) s)) :
    HasDerivAt (genInvSurvival (survivalFun μ))
      (-(f (genInvSurvival (survivalFun μ) s))⁻¹) s := by
  have hanti := strictAnti_survivalFun_of_eq_withDensity hμ hfm hpos
  have hcont_at : ContinuousAt (genInvSurvival (survivalFun μ)) s :=
    (continuousOn_genInvSurvival_survivalFun hanti).continuousAt (Ioo_mem_nhds hs.1 hs.2)
  have hderiv_S := hasDerivAt_survivalFun_of_eq_withDensity hμ hfm
    (ae_of_all _ fun t ↦ (hpos t).le) hft
  have hfg : ∀ᶠ y in 𝓝 s, survivalFun μ (genInvSurvival (survivalFun μ) y) = y := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
    exact survivalFun_genInvSurvival (continuous_survivalFun_of_eq_withDensity hμ) hy.1 hy.2
  simpa only [inv_neg] using
    hderiv_S.of_local_left_inverse hcont_at (neg_ne_zero.mpr (hpos _).ne') hfg

end SurvivalInverseAndDensity

/-! ### Probabilistic ROC curve and derivative formula -/

section RocCurve

/-- ROC curve of positive score distribution `μPos` versus negative score distribution `μNeg`:
`survivalFun μPos (genInvSurvival (survivalFun μNeg) s)`. -/
noncomputable def rocCurve (μPos μNeg : Measure ℝ) (s : ℝ) : ℝ :=
  survivalFun μPos (genInvSurvival (survivalFun μNeg) s)

/-- Function-level unfolding of `rocCurve`. -/
theorem rocCurve_def (μPos μNeg : Measure ℝ) :
    rocCurve μPos μNeg = fun s ↦ survivalFun μPos (genInvSurvival (survivalFun μNeg) s) := by
  rfl

/-- Pointwise evaluation of `rocCurve`. -/
@[grind =]
theorem rocCurve_apply (μPos μNeg : Measure ℝ) (s : ℝ) :
    rocCurve μPos μNeg s = survivalFun μPos (genInvSurvival (survivalFun μNeg) s) := by rfl

/-- Equivalence of `rocCurve` with `1 - cdf μPos (μNeg.quantile (1 - s))`. -/
theorem rocCurve_eq_one_sub_cdf_quantile (μPos μNeg : Measure ℝ) (s : ℝ) :
    rocCurve μPos μNeg s = 1 - cdf μPos (μNeg.quantile (1 - s)) := by
  rw [rocCurve_apply, survivalFun_def, genInvSurvival_survivalFun]

/-- `rocCurve` is nonnegative everywhere. -/
theorem rocCurve_nonneg (μPos μNeg : Measure ℝ) (s : ℝ) : 0 ≤ rocCurve μPos μNeg s :=
  survivalFun_nonneg μPos _

/-- `rocCurve` is bounded above by `1` everywhere. -/
theorem rocCurve_le_one (μPos μNeg : Measure ℝ) (s : ℝ) : rocCurve μPos μNeg s ≤ 1 :=
  survivalFun_le_one μPos _

/-- `rocCurve` takes values in `[0, 1]`. -/
theorem rocCurve_mem_Icc (μPos μNeg : Measure ℝ) (s : ℝ) : rocCurve μPos μNeg s ∈ Set.Icc 0 1 :=
  ⟨rocCurve_nonneg μPos μNeg s, rocCurve_le_one μPos μNeg s⟩

/-- For a law `μ` with continuous survival function, `rocCurve μ μ` equals `s` on `(0, 1)`. -/
theorem rocCurve_self {μ : Measure ℝ} (hcont : Continuous (survivalFun μ)) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) : rocCurve μ μ s = s := by
  rw [rocCurve_apply, survivalFun_genInvSurvival hcont hs0 hs1]

/-- Evaluation of `rocCurve` at `s = 1`, where `genInvSurvival` takes its boundary value `0`. -/
theorem rocCurve_one (μPos μNeg : Measure ℝ) : rocCurve μPos μNeg 1 = survivalFun μPos 0 := by
  rw [rocCurve_apply, genInvSurvival_survivalFun, sub_self, Measure.quantile_of_nonpos _ le_rfl]

/-- Evaluation of `rocCurve` at `s = 0` in terms of `μNeg.quantile 1`. -/
theorem rocCurve_zero_eq_survivalFun_quantile_one (μPos μNeg : Measure ℝ) :
    rocCurve μPos μNeg 0 = survivalFun μPos (μNeg.quantile 1) := by
  rw [rocCurve_apply, genInvSurvival_survivalFun, sub_zero]

/-- When `cdf μNeg x < 1` everywhere, `rocCurve μPos μNeg 0 = survivalFun μPos 0`. -/
theorem rocCurve_zero_of_cdf_lt_one {μPos μNeg : Measure ℝ} (hlt : ∀ x, cdf μNeg x < 1) :
    rocCurve μPos μNeg 0 = survivalFun μPos 0 := by
  rw [rocCurve_zero_eq_survivalFun_quantile_one]
  have hset : {x : ℝ | 1 ≤ cdf μNeg x} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ (hlt x).not_ge hx
  rw [Measure.quantile_def, hset, Real.sInf_empty]

/-- Right-hand limit `lim_{s → 0⁺} rocCurve μPos μNeg s = 0` when `cdf μNeg x < 1` everywhere. -/
theorem tendsto_rocCurve_nhdsGT_zero {μPos μNeg : Measure ℝ} (hlt : ∀ x, cdf μNeg x < 1) :
    Tendsto (rocCurve μPos μNeg) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun s : ℝ ↦ 1 - s) := by fun_prop
  have h1s : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[>] 0) (𝓝[<] 1) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs ↦ sub_lt_self 1 hs⟩
  have hq : Tendsto (fun s : ℝ ↦ μNeg.quantile (1 - s)) (𝓝[>] 0) atTop :=
    EReal.tendsto_coe_nhds_top_iff.mp
      ((Measure.tendsto_quantile_nhdsLT_one_of_cdf_lt_one μNeg hlt).comp h1s)
  exact ((tendsto_survivalFun_atTop μPos).comp hq).congr fun s ↦ by
    change survivalFun μPos (μNeg.quantile (1 - s)) = rocCurve μPos μNeg s
    rw [rocCurve_apply, genInvSurvival_survivalFun]

/-- Left-hand limit `lim_{s → 1⁻} rocCurve μPos μNeg s = 1` when `0 < cdf μNeg x` everywhere. -/
theorem tendsto_rocCurve_nhdsLT_one {μPos μNeg : Measure ℝ} (hpos : ∀ x, 0 < cdf μNeg x) :
    Tendsto (rocCurve μPos μNeg) (𝓝[<] 1) (𝓝 1) := by
  have hc : Continuous (fun s : ℝ ↦ 1 - s) := by fun_prop
  have h1s : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs ↦ sub_pos.mpr hs⟩
  have hq : Tendsto (fun s : ℝ ↦ μNeg.quantile (1 - s)) (𝓝[<] 1) atBot :=
    EReal.tendsto_coe_nhds_bot_iff.mp
      ((Measure.tendsto_quantile_nhdsGT_zero_of_cdf_pos μNeg hpos).comp h1s)
  exact ((tendsto_survivalFun_atBot μPos).comp hq).congr fun s ↦ by
    change survivalFun μPos (μNeg.quantile (1 - s)) = rocCurve μPos μNeg s
    rw [rocCurve_apply, genInvSurvival_survivalFun]

/-- `rocCurve μPos μNeg` is unconditionally monotone non-decreasing on `(0, 1)`. -/
theorem monotoneOn_rocCurve_Ioo (μPos μNeg : Measure ℝ) :
    MonotoneOn (rocCurve μPos μNeg) (Set.Ioo 0 1) := by
  intro s₁ hs₁ s₂ hs₂ hle; rw [rocCurve_apply, rocCurve_apply]
  exact antitone_survivalFun μPos
    (antitoneOn_genInvSurvival (isCdf_one_sub_survivalFun μNeg) hs₁ hs₂ hle)

/-- `rocCurve μPos μNeg` is monotone on `[0, 1]` when its endpoint values are `0` and `1`. -/
theorem monotoneOn_rocCurve_Icc_of_endpoints {μPos μNeg : Measure ℝ}
    (h0 : rocCurve μPos μNeg 0 = 0) (h1 : rocCurve μPos μNeg 1 = 1) :
    MonotoneOn (rocCurve μPos μNeg) (Set.Icc 0 1) := by
  intro s₁ hs₁ s₂ hs₂ hle
  rcases eq_or_lt_of_le hs₁.1 with rfl | hs₁_pos
  · rw [h0]; exact rocCurve_nonneg μPos μNeg s₂
  rcases eq_or_lt_of_le hs₂.2 with rfl | hs₂_lt
  · rw [h1]; exact rocCurve_le_one μPos μNeg s₁
  exact monotoneOn_rocCurve_Ioo μPos μNeg ⟨hs₁_pos, hle.trans_lt hs₂_lt⟩
    ⟨hs₁_pos.trans_le hle, hs₂_lt⟩ hle

/-- If `survivalFun μNeg` is continuous and `survivalFun μPos` is strictly decreasing, then
`rocCurve μPos μNeg` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_rocCurve_Ioo {μPos μNeg : Measure ℝ} (hcont : Continuous (survivalFun μNeg))
    (hanti : StrictAnti (survivalFun μPos)) :
    StrictMonoOn (rocCurve μPos μNeg) (Set.Ioo 0 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt; rw [rocCurve_apply, rocCurve_apply]
  exact hanti (strictAntiOn_genInvSurvival hcont (isCdf_one_sub_survivalFun μNeg) hs₁ hs₂ hlt)

/-- **Derivative of the ROC curve**: under densities `fPos, fNeg` (`0 ≤ fPos`, `0 < fNeg`)
continuous at `τ = genInvSurvival (survivalFun μNeg) s` (`s ∈ (0, 1)`), `rocCurve μPos μNeg`
has derivative `fPos τ / fNeg τ` at `s`. -/
theorem hasDerivAt_rocCurve {μPos μNeg : Measure ℝ} [IsProbabilityMeasure μPos]
    [IsProbabilityMeasure μNeg] {fPos fNeg : ℝ → ℝ}
    (hμPos : μPos = volume.withDensity fun t ↦ ENNReal.ofReal (fPos t))
    (hμNeg : μNeg = volume.withDensity fun t ↦ ENNReal.ofReal (fNeg t))
    (hfPos_m : AEMeasurable fPos) (hfNeg_m : AEMeasurable fNeg)
    (hfPos_nn : 0 ≤ᵐ[volume] fPos) (hfNeg_pos : ∀ t, 0 < fNeg t) {s : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (hfPos_c : ContinuousAt fPos (genInvSurvival (survivalFun μNeg) s))
    (hfNeg_c : ContinuousAt fNeg (genInvSurvival (survivalFun μNeg) s)) :
    HasDerivAt (rocCurve μPos μNeg)
      (fPos (genInvSurvival (survivalFun μNeg) s) /
        fNeg (genInvSurvival (survivalFun μNeg) s)) s := by
  have hS := hasDerivAt_survivalFun_of_eq_withDensity hμPos hfPos_m hfPos_nn hfPos_c
  have hQ := hasDerivAt_genInvSurvival_survivalFun hμNeg hfNeg_m hfNeg_pos hs hfNeg_c
  have hcomp : HasDerivAt (fun x ↦ survivalFun μPos (genInvSurvival (survivalFun μNeg) x))
      ((-fPos (genInvSurvival (survivalFun μNeg) s)) *
        (-(fNeg (genInvSurvival (survivalFun μNeg) s))⁻¹)) s := hS.comp s hQ
  rw [(rocCurve_def μPos μNeg).symm] at hcomp
  simpa only [neg_mul_neg, div_eq_mul_inv] using hcomp

/-- When `μPos, μNeg` have continuous densities `fPos, fNeg` (`0 ≤ fPos`, `0 < fNeg`),
`rocCurve μPos μNeg` is differentiable on `(0, 1)`. -/
theorem differentiableOn_rocCurve_Ioo {μPos μNeg : Measure ℝ} [IsProbabilityMeasure μPos]
    [IsProbabilityMeasure μNeg] {fPos fNeg : ℝ → ℝ}
    (hμPos : μPos = volume.withDensity fun t ↦ ENNReal.ofReal (fPos t))
    (hμNeg : μNeg = volume.withDensity fun t ↦ ENNReal.ofReal (fNeg t))
    (hfPos_c : Continuous fPos) (hfNeg_c : Continuous fNeg)
    (hfPos_nn : ∀ t, 0 ≤ fPos t) (hfNeg_pos : ∀ t, 0 < fNeg t) :
    DifferentiableOn ℝ (rocCurve μPos μNeg) (Set.Ioo 0 1) := fun _ hs ↦
  (hasDerivAt_rocCurve hμPos hμNeg hfPos_c.aemeasurable hfNeg_c.aemeasurable
    (ae_of_all _ hfPos_nn) hfNeg_pos hs hfPos_c.continuousAt
    hfNeg_c.continuousAt).differentiableAt.differentiableWithinAt

/-- Closed-form derivative `deriv (rocCurve μPos μNeg) s = fPos τ / fNeg τ` on `(0, 1)`. -/
theorem deriv_rocCurve {μPos μNeg : Measure ℝ} [IsProbabilityMeasure μPos]
    [IsProbabilityMeasure μNeg] {fPos fNeg : ℝ → ℝ}
    (hμPos : μPos = volume.withDensity fun t ↦ ENNReal.ofReal (fPos t))
    (hμNeg : μNeg = volume.withDensity fun t ↦ ENNReal.ofReal (fNeg t))
    (hfPos_m : AEMeasurable fPos) (hfNeg_m : AEMeasurable fNeg)
    (hfPos_nn : 0 ≤ᵐ[volume] fPos) (hfNeg_pos : ∀ t, 0 < fNeg t) {s : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (hfPos_c : ContinuousAt fPos (genInvSurvival (survivalFun μNeg) s))
    (hfNeg_c : ContinuousAt fNeg (genInvSurvival (survivalFun μNeg) s)) :
    deriv (rocCurve μPos μNeg) s =
      fPos (genInvSurvival (survivalFun μNeg) s) /
        fNeg (genInvSurvival (survivalFun μNeg) s) :=
  (hasDerivAt_rocCurve hμPos hμNeg hfPos_m hfNeg_m hfPos_nn hfNeg_pos hs hfPos_c hfNeg_c).deriv

/-- Derivative of `rocCurve μPos μNeg` at `survivalFun μNeg τ` equals `fPos τ / fNeg τ`. -/
theorem deriv_rocCurve_survivalFun {μPos μNeg : Measure ℝ} [IsProbabilityMeasure μPos]
    [IsProbabilityMeasure μNeg] {fPos fNeg : ℝ → ℝ}
    (hμPos : μPos = volume.withDensity fun t ↦ ENNReal.ofReal (fPos t))
    (hμNeg : μNeg = volume.withDensity fun t ↦ ENNReal.ofReal (fNeg t))
    (hfPos_m : AEMeasurable fPos) (hfNeg_m : AEMeasurable fNeg)
    (hfPos_nn : 0 ≤ᵐ[volume] fPos) (hfNeg_pos : ∀ t, 0 < fNeg t) {τ : ℝ}
    (hfPos_c : ContinuousAt fPos τ) (hfNeg_c : ContinuousAt fNeg τ) :
    deriv (rocCurve μPos μNeg) (survivalFun μNeg τ) = fPos τ / fNeg τ := by
  have hanti := strictAnti_survivalFun_of_eq_withDensity hμNeg hfNeg_m hfNeg_pos
  have hinv := genInvSurvival_survivalFun_apply hanti τ
  rw [deriv_rocCurve hμPos hμNeg hfPos_m hfNeg_m hfPos_nn hfNeg_pos
    (survivalFun_mem_Ioo_of_strictAnti hanti τ) (by rwa [hinv]) (by rwa [hinv]), hinv]

/-- **Area under the ROC curve equals distributional AUC** whenever ties have measure zero under
`μPos.prod μNeg`. -/
theorem integral_rocCurve_eq_distributionalAuc_of_diag_null (μPos μNeg : Measure ℝ)
    [IsProbabilityMeasure μPos] [IsProbabilityMeasure μNeg]
    (hdiag : (μPos.prod μNeg) {p : ℝ × ℝ | p.2 = p.1} = 0) :
    ∫ s in (0 : ℝ)..1, rocCurve μPos μNeg s = distributionalAuc μPos μNeg := by
  have hsub : ∫ s in (0 : ℝ)..1, rocCurve μPos μNeg s =
      ∫ u in (0 : ℝ)..1, survivalFun μPos (μNeg.quantile u) := by
    simpa only [sub_self, sub_zero, rocCurve_def, genInvSurvival_survivalFun] using
      intervalIntegral.integral_comp_sub_left
        (f := fun u ↦ survivalFun μPos (μNeg.quantile u)) (a := (0 : ℝ)) (b := 1) 1
  rw [hsub, intervalIntegral.integral_of_le zero_le_one,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hmap : ∫ u in Set.Ioo (0 : ℝ) 1, survivalFun μPos (μNeg.quantile u) =
      ∫ y, survivalFun μPos y ∂μNeg := by
    calc ∫ u in Set.Ioo (0 : ℝ) 1, survivalFun μPos (μNeg.quantile u)
        = ∫ y, survivalFun μPos y
            ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).map μNeg.quantile) := by
          rw [integral_map (Measure.measurable_quantile μNeg).aemeasurable
            (measurable_survivalFun μPos).aestronglyMeasurable]
      _ = ∫ y, survivalFun μPos y ∂μNeg := by rw [Measure.map_quantile_volume_Ioo μNeg]
  have hlt_meas : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hprod : ∫ y, survivalFun μPos y ∂μNeg =
      (μPos.prod μNeg).real {p : ℝ × ℝ | p.2 < p.1} := by
    calc ∫ y, survivalFun μPos y ∂μNeg
        = ∫ y, (∫ x, {q : ℝ × ℝ | q.2 < q.1}.indicator (fun _ ↦ (1 : ℝ)) (x, y) ∂μPos) ∂μNeg := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only; rw [survivalFun_eq_measureReal_Ioi]
          have hset : (fun x ↦ {q : ℝ × ℝ | q.2 < q.1}.indicator (fun _ ↦ (1 : ℝ)) (x, y)) =
              (Set.Ioi y).indicator (fun _ ↦ (1 : ℝ)) := by
            ext x; simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioi]
          rw [hset, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ p : ℝ × ℝ, {q : ℝ × ℝ | q.2 < q.1}.indicator (fun _ ↦ (1 : ℝ)) p ∂(μPos.prod μNeg) :=
          (integral_prod_symm _ ((integrable_const (1 : ℝ)).indicator hlt_meas)).symm
      _ = (μPos.prod μNeg).real {p : ℝ × ℝ | p.2 < p.1} := by
          rw [integral_indicator hlt_meas, setIntegral_const, smul_eq_mul, mul_one]
  rw [hmap, hprod, distributionalAuc_eq_measureReal_lt_add_half_eq]
  have hdiag_real : (μPos.prod μNeg).real {p : ℝ × ℝ | p.2 = p.1} = 0 := by
    simp [measureReal_def, hdiag]
  rw [hdiag_real, mul_zero, add_zero]

/-- For probability measures `μPos, μNeg` on `ℝ` where `μNeg` has no atoms,
`∫ s in 0..1, rocCurve μPos μNeg s = distributionalAuc μPos μNeg`. -/
theorem integral_rocCurve_eq_distributionalAuc (μPos μNeg : Measure ℝ)
    [IsProbabilityMeasure μPos] [IsProbabilityMeasure μNeg] [NullSingletonClass μNeg] :
    ∫ s in (0 : ℝ)..1, rocCurve μPos μNeg s = distributionalAuc μPos μNeg := by
  refine integral_rocCurve_eq_distributionalAuc_of_diag_null μPos μNeg ?_
  have heq : MeasurableSet {p : ℝ × ℝ | p.2 = p.1} :=
    (isClosed_eq continuous_snd continuous_fst).measurableSet
  refine (Measure.measure_prod_null heq).mpr (ae_of_all _ fun x ↦ ?_)
  have hsec : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = p.1} = {x} := by ext y; simp [eq_comm]
  dsimp only; rw [hsec, measure_singleton]; rfl

end RocCurve

/-! ### ROC arc length, Eq. (1), and Proposition 1 -/

section ArcLength

/-- Data-space ROC arc length integral `∫ x, √(pPos x ^ 2 + pNeg x ^ 2) ∂ν`. -/
noncomputable def dataRocArcLength {𝒳 : Type*} [MeasurableSpace 𝒳] (ν : Measure 𝒳)
    (pPos pNeg : 𝒳 → ℝ) : ℝ := ∫ x, √(pPos x ^ 2 + pNeg x ^ 2) ∂ν

/-- Function-level unfolding of `dataRocArcLength`. -/
theorem dataRocArcLength_def {𝒳 : Type*} [MeasurableSpace 𝒳] (ν : Measure 𝒳) :
    dataRocArcLength ν = fun pPos pNeg ↦ ∫ x, √(pPos x ^ 2 + pNeg x ^ 2) ∂ν := by rfl

/-- Pointwise evaluation of `dataRocArcLength`. -/
@[grind =]
theorem dataRocArcLength_apply {𝒳 : Type*} [MeasurableSpace 𝒳] (ν : Measure 𝒳)
    (pPos pNeg : 𝒳 → ℝ) :
    dataRocArcLength ν pPos pNeg = ∫ x, √(pPos x ^ 2 + pNeg x ^ 2) ∂ν := by rfl

/-- `dataRocArcLength` is nonnegative. -/
theorem dataRocArcLength_nonneg {𝒳 : Type*} [MeasurableSpace 𝒳] (ν : Measure 𝒳)
    (pPos pNeg : 𝒳 → ℝ) : 0 ≤ dataRocArcLength ν pPos pNeg := by
  rw [dataRocArcLength_apply]; exact integral_nonneg fun _ ↦ Real.sqrt_nonneg _

/-- `dataRocArcLength` is symmetric in `pPos` and `pNeg`. -/
theorem dataRocArcLength_comm {𝒳 : Type*} [MeasurableSpace 𝒳] (ν : Measure 𝒳)
    (pPos pNeg : 𝒳 → ℝ) : dataRocArcLength ν pPos pNeg = dataRocArcLength ν pNeg pPos := by
  rw [dataRocArcLength_apply, dataRocArcLength_apply]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [add_comm])

private lemma abs_add_abs_div_sqrt_two_le_sqrt_sq_add_sq (a b : ℝ) :
    (|a| + |b|) / √2 ≤ √(a ^ 2 + b ^ 2) := by
  refine (div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mpr ?_
  have h1 : (|a| + |b|) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have h2 : (|a| + |b|) ^ 2 ≤ (√(a ^ 2 + b ^ 2) * √2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt zero_le_two]; linarith
  exact le_of_sq_le_sq h2 (by positivity)

private lemma sqrt_sq_add_sq_le_abs_add_abs (a b : ℝ) : √(a ^ 2 + b ^ 2) ≤ |a| + |b| :=
  Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b]⟩

/-- If `pPos` and `pNeg` are `ν`-integrable, then `x ↦ √(pPos x ^ 2 + pNeg x ^ 2)` is
`ν`-integrable. -/
theorem integrable_sqrt_sq_add_sq {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    {pPos pNeg : 𝒳 → ℝ} (hpPos : Integrable pPos ν) (hpNeg : Integrable pNeg ν) :
    Integrable (fun x ↦ √(pPos x ^ 2 + pNeg x ^ 2)) ν := by
  refine (hpPos.norm.add hpNeg.norm).mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact Real.continuous_sqrt.comp_aestronglyMeasurable
      ((hpPos.aestronglyMeasurable.pow 2).add (hpNeg.aestronglyMeasurable.pow 2))
  · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_sq_add_sq_le_abs_add_abs (pPos x) (pNeg x)

/-- Generalized lower bound of Proposition 1 on `(𝒳, ν)`. -/
theorem sqrt_two_le_dataRocArcLength {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    {pPos pNeg : 𝒳 → ℝ} (hpPos : Integrable pPos ν) (hpNeg : Integrable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg)
    (hpPos_int : ∫ x, pPos x ∂ν = 1) (hpNeg_int : ∫ x, pNeg x ∂ν = 1) :
    √2 ≤ dataRocArcLength ν pPos pNeg := by
  have hae : (fun x ↦ (pPos x + pNeg x) / √2) ≤ᵐ[ν] fun x ↦ √(pPos x ^ 2 + pNeg x ^ 2) := by
    filter_upwards [hpPos_nn, hpNeg_nn] with x hxPos hxNeg
    simpa only [abs_of_nonneg hxPos, abs_of_nonneg hxNeg] using
      abs_add_abs_div_sqrt_two_le_sqrt_sq_add_sq (pPos x) (pNeg x)
  have hsum_int : Integrable (fun x ↦ pPos x + pNeg x) ν := hpPos.add hpNeg
  have hmono := integral_mono_ae (hsum_int.div_const √2)
    (integrable_sqrt_sq_add_sq hpPos hpNeg) hae
  rw [integral_div, integral_add hpPos hpNeg, hpPos_int, hpNeg_int] at hmono
  have htwo : ((1 : ℝ) + 1) / √2 = √2 := by
    rw [one_add_one_eq_two, div_eq_iff (Real.sqrt_ne_zero'.mpr zero_lt_two),
      Real.mul_self_sqrt zero_le_two]
  rw [dataRocArcLength_apply]; rwa [htwo] at hmono

/-- Generalized upper bound of Proposition 1 on `(𝒳, ν)`. -/
theorem dataRocArcLength_le_two {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    {pPos pNeg : 𝒳 → ℝ} (hpPos : Integrable pPos ν) (hpNeg : Integrable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg)
    (hpPos_int : ∫ x, pPos x ∂ν = 1) (hpNeg_int : ∫ x, pNeg x ∂ν = 1) :
    dataRocArcLength ν pPos pNeg ≤ 2 := by
  have hsum_int : Integrable (fun x ↦ pPos x + pNeg x) ν := hpPos.add hpNeg
  have hae : (fun x ↦ √(pPos x ^ 2 + pNeg x ^ 2)) ≤ᵐ[ν] fun x ↦ pPos x + pNeg x := by
    filter_upwards [hpPos_nn, hpNeg_nn] with x hxPos hxNeg
    simpa only [abs_of_nonneg hxPos, abs_of_nonneg hxNeg] using
      sqrt_sq_add_sq_le_abs_add_abs (pPos x) (pNeg x)
  have hmono := integral_mono_ae (integrable_sqrt_sq_add_sq hpPos hpNeg) hsum_int hae
  rw [integral_add hpPos hpNeg, hpPos_int, hpNeg_int, one_add_one_eq_two] at hmono
  rwa [dataRocArcLength_apply]

/-- Generalized Proposition 1 on `(𝒳, ν)`: `dataRocArcLength ν pPos pNeg ∈ [√2, 2]` whenever
`pPos, pNeg` are `ν`-probability densities. -/
theorem dataRocArcLength_mem_Icc {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    {pPos pNeg : 𝒳 → ℝ} (hpPos : Integrable pPos ν) (hpNeg : Integrable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg)
    (hpPos_int : ∫ x, pPos x ∂ν = 1) (hpNeg_int : ∫ x, pNeg x ∂ν = 1) :
    √2 ≤ dataRocArcLength ν pPos pNeg ∧ dataRocArcLength ν pPos pNeg ≤ 2 :=
  ⟨sqrt_two_le_dataRocArcLength hpPos hpNeg hpPos_nn hpNeg_nn hpPos_int hpNeg_int,
    dataRocArcLength_le_two hpPos hpNeg hpPos_nn hpNeg_nn hpPos_int hpNeg_int⟩

/-- When `pPos =ᵐ[ν] pNeg` with `0 ≤ᵐ[ν] pPos` and `∫ x, pPos x ∂ν = 1`,
`dataRocArcLength ν pPos pNeg = √2`. -/
theorem dataRocArcLength_eq_sqrt_two_of_ae_eq {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    {pPos pNeg : 𝒳 → ℝ} (h_eq : pPos =ᵐ[ν] pNeg) (hpPos_nn : 0 ≤ᵐ[ν] pPos)
    (hpPos_int : ∫ x, pPos x ∂ν = 1) : dataRocArcLength ν pPos pNeg = √2 := by
  rw [dataRocArcLength_apply]
  have hae : (fun x ↦ √(pPos x ^ 2 + pNeg x ^ 2)) =ᵐ[ν] fun x ↦ √2 * pPos x := by
    filter_upwards [h_eq, hpPos_nn] with x hx hnn
    rw [← hx, ← two_mul, Real.sqrt_mul zero_le_two, Real.sqrt_sq hnn]
  rw [integral_congr_ae hae, integral_const_mul, hpPos_int, mul_one]

/-- When `pPos` and `pNeg` are disjoint a.e. (`pPos x * pNeg x = 0` a.e.) with `0 ≤ᵐ[ν] pPos, pNeg`
and each integrating to `1`, `dataRocArcLength ν pPos pNeg = 2`. -/
theorem dataRocArcLength_eq_two_of_ae_mul_eq_zero {𝒳 : Type*} [MeasurableSpace 𝒳]
    {ν : Measure 𝒳} {pPos pNeg : 𝒳 → ℝ} (hpPos : Integrable pPos ν) (hpNeg : Integrable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg)
    (hpPos_int : ∫ x, pPos x ∂ν = 1) (hpNeg_int : ∫ x, pNeg x ∂ν = 1)
    (hdisj : ∀ᵐ x ∂ν, pPos x * pNeg x = 0) : dataRocArcLength ν pPos pNeg = 2 := by
  rw [dataRocArcLength_apply]
  have hae : (fun x ↦ √(pPos x ^ 2 + pNeg x ^ 2)) =ᵐ[ν] fun x ↦ pPos x + pNeg x := by
    filter_upwards [hpPos_nn, hpNeg_nn, hdisj] with x hxPos hxNeg hx0
    rw [show pPos x ^ 2 + pNeg x ^ 2 = (pPos x + pNeg x) ^ 2 by nlinarith,
      Real.sqrt_sq (add_nonneg hxPos hxNeg)]
  rw [integral_congr_ae hae, integral_add hpPos hpNeg, hpPos_int, hpNeg_int, one_add_one_eq_two]

/-- Arc length of the score ROC curve in terms of score densities `fPos, fNeg : ℝ → ℝ`:
`∫ τ : ℝ, √(fPos τ ^ 2 + fNeg τ ^ 2)`. -/
noncomputable def rocArcLength (fPos fNeg : ℝ → ℝ) : ℝ := ∫ τ : ℝ, √(fPos τ ^ 2 + fNeg τ ^ 2)

/-- Function-level unfolding of `rocArcLength`. -/
theorem rocArcLength_def (fPos fNeg : ℝ → ℝ) :
    rocArcLength fPos fNeg = ∫ τ : ℝ, √(fPos τ ^ 2 + fNeg τ ^ 2) := by rfl

/-- Pointwise evaluation of `rocArcLength`. -/
@[grind =]
theorem rocArcLength_apply (fPos fNeg : ℝ → ℝ) :
    rocArcLength fPos fNeg = ∫ τ : ℝ, √(fPos τ ^ 2 + fNeg τ ^ 2) := by rfl

/-- `rocArcLength` coincides with `dataRocArcLength volume`. -/
theorem rocArcLength_eq_dataRocArcLength (fPos fNeg : ℝ → ℝ) :
    rocArcLength fPos fNeg = dataRocArcLength volume fPos fNeg := by
  rw [rocArcLength_def, dataRocArcLength_def]

/-- `rocArcLength` is nonnegative. -/
theorem rocArcLength_nonneg (fPos fNeg : ℝ → ℝ) : 0 ≤ rocArcLength fPos fNeg := by
  rw [rocArcLength_eq_dataRocArcLength]; exact dataRocArcLength_nonneg volume fPos fNeg

/-- `rocArcLength` is symmetric in `fPos` and `fNeg`. -/
theorem rocArcLength_comm (fPos fNeg : ℝ → ℝ) :
    rocArcLength fPos fNeg = rocArcLength fNeg fPos := by
  rw [rocArcLength_eq_dataRocArcLength, rocArcLength_eq_dataRocArcLength]
  exact dataRocArcLength_comm volume fPos fNeg

/-- **Eq. (1), parametric form (`\label{eq.length00}`)**: for probability measures `μPos, μNeg`
with continuous nonnegative densities `fPos, fNeg`,
`∫ τ : ℝ, √(deriv (survivalFun μPos) τ ^ 2 + deriv (survivalFun μNeg) τ ^ 2) =
  rocArcLength fPos fNeg`. -/
theorem integral_sqrt_deriv_survivalFun_sq_eq_rocArcLength {μPos μNeg : Measure ℝ}
    [IsProbabilityMeasure μPos] [IsProbabilityMeasure μNeg] {fPos fNeg : ℝ → ℝ}
    (hμPos : μPos = volume.withDensity fun t ↦ ENNReal.ofReal (fPos t))
    (hμNeg : μNeg = volume.withDensity fun t ↦ ENNReal.ofReal (fNeg t))
    (hfPos_c : Continuous fPos) (hfNeg_c : Continuous fNeg)
    (hfPos_nn : ∀ t, 0 ≤ fPos t) (hfNeg_nn : ∀ t, 0 ≤ fNeg t) :
    ∫ τ : ℝ, √(deriv (survivalFun μPos) τ ^ 2 + deriv (survivalFun μNeg) τ ^ 2) =
      rocArcLength fPos fNeg := by
  rw [rocArcLength_apply]
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  have hdPos := (hasDerivAt_survivalFun_of_eq_withDensity hμPos hfPos_c.aemeasurable
    (ae_of_all _ hfPos_nn) (hfPos_c.continuousAt (x := τ))).deriv
  have hdNeg := (hasDerivAt_survivalFun_of_eq_withDensity hμNeg hfNeg_c.aemeasurable
    (ae_of_all _ hfNeg_nn) (hfNeg_c.continuousAt (x := τ))).deriv
  dsimp only; rw [hdPos, hdNeg, neg_sq, neg_sq]

/-- **Eq. (1), graph line-integral form (`\label{eq.length00}`)**: when `μPos, μNeg` are probability
measures with continuous densities `fPos, fNeg` (`0 ≤ fPos`, `0 < fNeg`), `rocCurve μPos μNeg` is
differentiable on `(0, 1)` and `∫ s in 0..1, √(1 + deriv (rocCurve μPos μNeg) s ^ 2) =
rocArcLength fPos fNeg`. -/
theorem integral_rocCurve_arcLength_eq_rocArcLength {μPos μNeg : Measure ℝ}
    [IsProbabilityMeasure μPos] [IsProbabilityMeasure μNeg] {fPos fNeg : ℝ → ℝ}
    (hμPos : μPos = volume.withDensity fun t ↦ ENNReal.ofReal (fPos t))
    (hμNeg : μNeg = volume.withDensity fun t ↦ ENNReal.ofReal (fNeg t))
    (hfPos_c : Continuous fPos) (hfNeg_c : Continuous fNeg)
    (hfPos_nn : ∀ τ, 0 ≤ fPos τ) (hfNeg_pos : ∀ τ, 0 < fNeg τ) :
    DifferentiableOn ℝ (rocCurve μPos μNeg) (Set.Ioo 0 1) ∧
      ∫ s in (0 : ℝ)..1, √(1 + deriv (rocCurve μPos μNeg) s ^ 2) = rocArcLength fPos fNeg := by
  refine ⟨differentiableOn_rocCurve_Ioo hμPos hμNeg hfPos_c hfNeg_c hfPos_nn hfNeg_pos, ?_⟩
  let S : ℝ → ℝ := survivalFun μNeg
  let Q : ℝ → ℝ := genInvSurvival S
  let g : ℝ → ℝ := fun s ↦ √(1 + deriv (rocCurve μPos μNeg) s ^ 2)
  let φ : ℝ → ℝ := fun τ ↦ √(fPos τ ^ 2 + fNeg τ ^ 2)
  have hS_cont := continuous_survivalFun_of_eq_withDensity hμNeg
  have hS_anti := strictAnti_survivalFun_of_eq_withDensity hμNeg hfNeg_c.aemeasurable hfNeg_pos
  have hφ_int := integrable_sqrt_sq_add_sq
    (TauCeti.Probability.integrable_of_eq_withDensity hμPos hfPos_c.aemeasurable
      (ae_of_all _ hfPos_nn))
    (TauCeti.Probability.integrable_of_eq_withDensity hμNeg hfNeg_c.aemeasurable
      (ae_of_all _ fun t ↦ (hfNeg_pos t).le))
  have hg_eq : ∀ s ∈ Set.Ioo (0 : ℝ) 1, g s = φ (Q s) / fNeg (Q s) := fun s hs ↦ by
    have hd := deriv_rocCurve hμPos hμNeg hfPos_c.aemeasurable hfNeg_c.aemeasurable
      (ae_of_all _ hfPos_nn) hfNeg_pos hs hfPos_c.continuousAt hfNeg_c.continuousAt
    have hf_pos : 0 < fNeg (Q s) := hfNeg_pos (Q s)
    dsimp [g, φ]
    rw [hd, div_pow, one_add_div (pow_ne_zero 2 hf_pos.ne'), add_comm,
      Real.sqrt_div (by positivity), Real.sqrt_sq hf_pos.le]
  have hQ_cont := continuousOn_genInvSurvival_survivalFun hS_anti
  have hg_cont : ContinuousOn g (Set.Ioo 0 1) :=
    (((hfPos_c.pow 2 |>.add (hfNeg_c.pow 2)).sqrt.comp_continuousOn hQ_cont).div
      (hfNeg_c.comp_continuousOn hQ_cont) fun s _ ↦ (hfNeg_pos (Q s)).ne').congr hg_eq
  have hsub_interval : ∀ (a b : ℝ), a ≤ b → ∫ s in S b..S a, g s = ∫ τ in a..b, φ τ :=
    fun a b hab ↦ by
      have hderiv_S : ∀ τ ∈ Set.Ioo (min a b) (max a b), HasDerivAt S (-fNeg τ) τ := fun τ _ ↦
        hasDerivAt_survivalFun_of_eq_withDensity hμNeg hfNeg_c.aemeasurable
          (ae_of_all _ fun t ↦ (hfNeg_pos t).le) hfNeg_c.continuousAt
      have hcv := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (a := a) (b := b)
        (f := S) (f' := fun τ ↦ -fNeg τ) (g := g) hS_cont.continuousOn hderiv_S
        fun τ _ ↦ neg_nonpos.mpr (hfNeg_pos τ).le
      have hlhs : ∫ τ in a..b, (g ∘ S) τ * (-fNeg τ) = -(∫ τ in a..b, φ τ) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        rw [Function.comp_apply, hg_eq (S τ) (survivalFun_mem_Ioo_of_strictAnti hS_anti τ)]
        dsimp only [Q, S]
        rw [genInvSurvival_survivalFun_apply hS_anti τ, mul_neg,
          div_mul_cancel₀ _ (hfNeg_pos τ).ne']
      rw [hlhs, intervalIntegral.integral_symm (S b) (S a)] at hcv; linarith
  let α : ℕ → ℝ := fun n ↦ S (n : ℝ)
  let β : ℕ → ℝ := fun n ↦ S (-(n : ℝ))
  have hα_lim : Tendsto α atTop (𝓝 0) :=
    (tendsto_survivalFun_atTop μNeg).comp tendsto_natCast_atTop_atTop
  have hβ_lim : Tendsto β atTop (𝓝 1) :=
    (tendsto_survivalFun_atBot μNeg).comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hαβ_le : ∀ n : ℕ, α n ≤ β n := fun n ↦
    hS_anti.antitone (by linarith : -(n : ℝ) ≤ (n : ℝ))
  have hα_pos : ∀ n : ℕ, 0 < α n := fun n ↦ survivalFun_pos_of_strictAnti hS_anti (n : ℝ)
  have hβ_lt : ∀ n : ℕ, β n < 1 := fun n ↦ survivalFun_lt_one_of_strictAnti hS_anti (-(n : ℝ))
  have hg_Ioc : IntegrableOn g (Set.Ioc 0 1) :=
    integrableOn_Ioc_of_intervalIntegral_norm_bounded
      (fun n ↦ (hg_cont.mono (Set.Icc_subset_Ioo (hα_pos n) (hβ_lt n))).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self) hα_lim hβ_lim (Eventually.of_forall fun n ↦ by
      have heq_norm : ∫ s in Set.Ioc (α n) (β n), ‖g s‖ = ∫ s in Set.Ioc (α n) (β n), g s :=
        integral_congr_ae (ae_of_all _ fun s ↦ Real.norm_of_nonneg (Real.sqrt_nonneg _))
      rw [heq_norm, ← intervalIntegral.integral_of_le (hαβ_le n),
        hsub_interval (-(n : ℝ)) (n : ℝ) (by linarith),
        intervalIntegral.integral_of_le (by linarith : -(n : ℝ) ≤ (n : ℝ))]
      exact setIntegral_le_integral hφ_int (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _))
  have hg_lim : Tendsto (fun n : ℕ ↦ ∫ s in Set.Ioc (α n) (β n), g s) atTop
      (𝓝 (∫ s in Set.Ioc 0 1, g s)) := by
    refine ((aecover_Ioc_of_Ioc hα_lim hβ_lim).integral_tendsto_of_countably_generated
      hg_Ioc).congr fun n ↦ ?_
    rw [Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc (hα_pos n).le (hβ_lt n).le)]
  have hφ_lim : Tendsto (fun n : ℕ ↦ ∫ τ in (-(n : ℝ))..(n : ℝ), φ τ) atTop (𝓝 (∫ τ : ℝ, φ τ)) :=
    intervalIntegral_tendsto_integral hφ_int
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have h_eq_lim : (fun n : ℕ ↦ ∫ s in Set.Ioc (α n) (β n), g s) =
      fun n : ℕ ↦ ∫ τ in (-(n : ℝ))..(n : ℝ), φ τ := funext fun n ↦ by
    rw [← intervalIntegral.integral_of_le (hαβ_le n)]
    exact hsub_interval (-(n : ℝ)) (n : ℝ) (by linarith)
  rw [intervalIntegral.integral_of_le zero_le_one, rocArcLength_apply]
  exact tendsto_nhds_unique hg_lim (h_eq_lim ▸ hφ_lim)

/-- **Proposition 1, lower bound (`\label{prop.roc}`)**: `√2 ≤ rocArcLength fPos fNeg`. -/
theorem sqrt_two_le_rocArcLength {fPos fNeg : ℝ → ℝ} (hfPos : Integrable fPos)
    (hfNeg : Integrable fNeg) (hfPos_nn : ∀ τ, 0 ≤ fPos τ) (hfNeg_nn : ∀ τ, 0 ≤ fNeg τ)
    (hfPos_int : ∫ τ, fPos τ = 1) (hfNeg_int : ∫ τ, fNeg τ = 1) :
    √2 ≤ rocArcLength fPos fNeg := by
  rw [rocArcLength_eq_dataRocArcLength]
  exact sqrt_two_le_dataRocArcLength hfPos hfNeg (ae_of_all _ hfPos_nn) (ae_of_all _ hfNeg_nn)
    hfPos_int hfNeg_int

/-- **Proposition 1, upper bound (`\label{prop.roc}`)**: `rocArcLength fPos fNeg ≤ 2`. -/
theorem rocArcLength_le_two {fPos fNeg : ℝ → ℝ} (hfPos : Integrable fPos)
    (hfNeg : Integrable fNeg) (hfPos_nn : ∀ τ, 0 ≤ fPos τ) (hfNeg_nn : ∀ τ, 0 ≤ fNeg τ)
    (hfPos_int : ∫ τ, fPos τ = 1) (hfNeg_int : ∫ τ, fNeg τ = 1) :
    rocArcLength fPos fNeg ≤ 2 := by
  rw [rocArcLength_eq_dataRocArcLength]
  exact dataRocArcLength_le_two hfPos hfNeg (ae_of_all _ hfPos_nn) (ae_of_all _ hfNeg_nn)
    hfPos_int hfNeg_int

/-- **Proposition 1 (`\label{prop.roc}`)**: `√2 ≤ rocArcLength fPos fNeg ∧
rocArcLength fPos fNeg ≤ 2`. -/
theorem rocArcLength_mem_Icc {fPos fNeg : ℝ → ℝ} (hfPos : Integrable fPos)
    (hfNeg : Integrable fNeg) (hfPos_nn : ∀ τ, 0 ≤ fPos τ) (hfNeg_nn : ∀ τ, 0 ≤ fNeg τ)
    (hfPos_int : ∫ τ, fPos τ = 1) (hfNeg_int : ∫ τ, fNeg τ = 1) :
    √2 ≤ rocArcLength fPos fNeg ∧ rocArcLength fPos fNeg ≤ 2 :=
  ⟨sqrt_two_le_rocArcLength hfPos hfNeg hfPos_nn hfNeg_nn hfPos_int hfNeg_int,
    rocArcLength_le_two hfPos hfNeg hfPos_nn hfNeg_nn hfPos_int hfNeg_int⟩

end ArcLength

/-! ### ROC divergence generator and $f$-divergence bridge -/

/-- Generator function `s ↦ √(s ^ 2 + 1) - √2` defining the ROC $f$-divergence. -/
noncomputable def rocDivGenerator (s : ℝ) : ℝ := √(s ^ 2 + 1) - √2

/-- Function-level unfolding of `rocDivGenerator`. -/
theorem rocDivGenerator_def : rocDivGenerator = fun s ↦ √(s ^ 2 + 1) - √2 := by rfl

/-- Pointwise evaluation of `rocDivGenerator`. -/
@[grind =]
theorem rocDivGenerator_apply (s : ℝ) : rocDivGenerator s = √(s ^ 2 + 1) - √2 := by rfl

/-- Normalization `rocDivGenerator 1 = 0`. -/
@[simp, grind =]
theorem rocDivGenerator_one : rocDivGenerator 1 = 0 := by rw [rocDivGenerator_apply]; norm_num

/-- Evaluation at `0`: `rocDivGenerator 0 = 1 - √2`. -/
@[simp]
theorem rocDivGenerator_zero : rocDivGenerator 0 = 1 - √2 := by rw [rocDivGenerator_apply]; norm_num

/-- `rocDivGenerator` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_rocDivGenerator : Continuous rocDivGenerator := by
  rw [rocDivGenerator_def]; fun_prop

/-- `rocDivGenerator` is strictly convex on `ℝ`. -/
theorem strictConvexOn_univ_rocDivGenerator : StrictConvexOn ℝ Set.univ rocDivGenerator := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [rocDivGenerator_apply, smul_eq_mul]
  have hcs : x * y + 1 < √(x ^ 2 + 1) * √(y ^ 2 + 1) := by
    rw [← Real.sqrt_mul (by positivity)]
    rcases le_or_gt (x * y + 1) 0 with hle | hpos
    · exact hle.trans_lt (Real.sqrt_pos.mpr (by positivity))
    · rw [← Real.sqrt_sq hpos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _)
        (by nlinarith [sq_pos_iff.mpr (sub_ne_zero.mpr hxy)])
  have hlhs_sq : (a * x + b * y) ^ 2 + 1 < (a * √(x ^ 2 + 1) + b * √(y ^ 2 + 1)) ^ 2 := by
    have h1 : (a * √(x ^ 2 + 1) + b * √(y ^ 2 + 1)) ^ 2 = a ^ 2 * (x ^ 2 + 1) +
        2 * a * b * (√(x ^ 2 + 1) * √(y ^ 2 + 1)) + b ^ 2 * (y ^ 2 + 1) := by
      rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    have h2 : (a * x + b * y) ^ 2 + 1 =
        a ^ 2 * (x ^ 2 + 1) + 2 * a * b * (x * y + 1) + b ^ 2 * (y ^ 2 + 1) := by
      calc (a * x + b * y) ^ 2 + 1 = (a * x + b * y) ^ 2 + (a + b) ^ 2 := by rw [hab, one_pow]
        _ = a ^ 2 * (x ^ 2 + 1) + 2 * a * b * (x * y + 1) + b ^ 2 * (y ^ 2 + 1) := by ring
    linarith [mul_pos (mul_pos (mul_pos two_pos ha) hb) (sub_pos.mpr hcs)]
  have hlhs : √((a * x + b * y) ^ 2 + 1) < a * √(x ^ 2 + 1) + b * √(y ^ 2 + 1) := by
    rw [← Real.sqrt_sq (show 0 ≤ a * √(x ^ 2 + 1) + b * √(y ^ 2 + 1) by positivity)]
    exact Real.sqrt_lt_sqrt (by positivity) hlhs_sq
  have hconst : a * √2 + b * √2 = √2 := by linear_combination √2 * hab
  linarith

/-- `rocDivGenerator` is convex on `ℝ`. -/
theorem convexOn_univ_rocDivGenerator : ConvexOn ℝ Set.univ rocDivGenerator :=
  strictConvexOn_univ_rocDivGenerator.convexOn

/-- `rocDivGenerator` is convex on `(0, ∞)`. -/
theorem convexOn_Ioi_rocDivGenerator : ConvexOn ℝ (Set.Ioi 0) rocDivGenerator :=
  convexOn_univ_rocDivGenerator.subset (Set.subset_univ _) (convex_Ioi 0)

/-- Derivative of `rocDivGenerator` at `s : ℝ`: `s / √(s ^ 2 + 1)`. -/
theorem hasDerivAt_rocDivGenerator (s : ℝ) : HasDerivAt rocDivGenerator (s / √(s ^ 2 + 1)) s := by
  rw [rocDivGenerator_def]
  have hinner : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).add_const 1
  have hsqrt : HasDerivAt (fun t : ℝ ↦ √(t ^ 2 + 1)) ((2 * s) / (2 * √(s ^ 2 + 1))) s := by
    simpa only [div_eq_mul_inv, mul_comm (2 * s)] using
      hinner.sqrt (show s ^ 2 + 1 ≠ 0 by positivity)
  rw [mul_div_mul_left _ _ two_ne_zero] at hsqrt; exact hsqrt.sub_const √2

/-- Global subgradient inequality at `1`: `(1 / √2) * (s - 1) ≤ rocDivGenerator s` for all `s`. -/
theorem subgrad_mul_sub_one_le_rocDivGenerator (s : ℝ) :
    (1 / √2) * (s - 1) ≤ rocDivGenerator s := by
  rw [rocDivGenerator_apply]
  have hsqrt2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hcomb : (1 / √2) * (s - 1) + √2 = (s + 1) / √2 := by
    field_simp; rw [Real.sq_sqrt zero_le_two]; ring
  suffices h : (s + 1) / √2 ≤ √(s ^ 2 + 1) by linarith
  rcases le_or_gt (s + 1) 0 with hle | hpos
  · exact (div_nonpos_of_nonpos_of_nonneg hle hsqrt2.le).trans (Real.sqrt_nonneg _)
  · refine (div_le_iff₀ hsqrt2).mpr (le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt zero_le_two]
    nlinarith [sq_nonneg (s - 1)]

/-- Canonical subgradient of `rocDivGenerator` at `1` equals `1 / √2`. -/
theorem fDivSubgrad_rocDivGenerator : fDivSubgrad rocDivGenerator = 1 / √2 := by
  rw [fDivSubgrad_def]
  have hbdd : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (rocDivGenerator 1 - rocDivGenerator t) / (1 - t) ≤ 1 / √2 := fun t ht ↦ by
    rw [rocDivGenerator_one, zero_sub]
    exact (div_le_iff₀ (sub_pos.mpr ht.2)).mpr
      (by linarith [subgrad_mul_sub_one_le_rocDivGenerator t])
  have hne : ((fun t ↦ (rocDivGenerator 1 - rocDivGenerator t) / (1 - t)) ''
      Set.Ioo (0 : ℝ) 1).Nonempty := ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  refine le_antisymm (csSup_le hne fun _ ⟨t, ht, h⟩ ↦ h ▸ hbdd t ht) ?_
  have hd : Tendsto (fun t ↦ (rocDivGenerator t - rocDivGenerator 1) / (t - 1))
      (𝓝[≠] 1) (𝓝 (1 / √2)) := by
    simpa only [one_pow, one_add_one_eq_two, one_div] using
      (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_rocDivGenerator 1)).congr
        (fun t ↦ slope_def_field _ _ _)
  have heq : (fun t ↦ (rocDivGenerator 1 - rocDivGenerator t) / (1 - t)) =
      fun t ↦ (rocDivGenerator t - rocDivGenerator 1) / (t - 1) := by
    ext t; rw [show rocDivGenerator 1 - rocDivGenerator t = -(rocDivGenerator t - rocDivGenerator 1)
      by ring, show 1 - t = -(t - 1) by ring, neg_div_neg_eq]
  have hlim : Tendsto (fun t ↦ (rocDivGenerator 1 - rocDivGenerator t) / (1 - t))
      (𝓝[<] 1) (𝓝 (1 / √2)) := heq ▸ hd.mono_left (nhdsWithin_mono 1 fun _ hx ↦ hx.ne)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  exact le_csSup ⟨1 / √2, fun _ ⟨u, hu, h⟩ ↦ h ▸ hbdd u hu⟩ ⟨t, ht, rfl⟩

/-- Explicit representation of `fDiv rocDivGenerator PPos PNeg` when `PPos ≪ PNeg` are
probability measures. -/
theorem fDiv_rocDivGenerator_eq_of_ac {𝒳 : Type*} [MeasurableSpace 𝒳]
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    (hPQ : PPos ≪ PNeg) :
    fDiv rocDivGenerator PPos PNeg =
      ENNReal.ofReal ((∫ x, √((PPos.rnDeriv PNeg x).toReal ^ 2 + 1) ∂PNeg) - √2) := by
  have ha : ∀ t > 0, (1 / √2) * (t - 1) ≤ rocDivGenerator t := fun t _ ↦
    subgrad_mul_sub_one_le_rocDivGenerator t
  rw [fDiv_eq_lintegral_of_subgrad convexOn_Ioi_rocDivGenerator rocDivGenerator_one ha hPQ]
  let g_sh : ℝ → ℝ := fun t ↦ √(t ^ 2 + 1) - (t + 1) / √2
  have hg_sh_eq : ∀ t : ℝ, rocDivGenerator t - (1 / √2) * (t - 1) = g_sh t := fun t ↦ by
    dsimp [g_sh]; rw [rocDivGenerator_apply]
    have hsqrt2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
    field_simp; ring_nf; rw [Real.sq_sqrt zero_le_two]; ring
  have hg_sh_nn : ∀ t : ℝ, 0 ≤ g_sh t := fun t ↦ by
    rw [← hg_sh_eq]; exact sub_nonneg.mpr (subgrad_mul_sub_one_le_rocDivGenerator t)
  have hg_anti : AntitoneOn g_sh (Set.Ioo 0 1) := fun s hs t ht hst ↦ by
    have hu : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u * √2 ≤ √(u ^ 2 + 1) := fun u hu ↦ by
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]
      nlinarith [hu.1, hu.2]
    have hsum : (t - s) * (t + s) ≤ ((t - s) / √2) * (√(t ^ 2 + 1) + √(s ^ 2 + 1)) := by
      have h1 : √2 * (t + s) ≤ √(t ^ 2 + 1) + √(s ^ 2 + 1) := by linarith [hu t ht, hu s hs]
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (sub_nonneg.mpr hst) (Real.sqrt_nonneg 2))
      rwa [show (t - s) / √2 * (√2 * (t + s)) = (t - s) * (t + s) by field_simp] at h2
    have hdiff : √(t ^ 2 + 1) - √(s ^ 2 + 1) ≤ (t - s) / √2 := by
      have hpos_sum : 0 < √(t ^ 2 + 1) + √(s ^ 2 + 1) := by positivity
      refine (mul_le_mul_iff_of_pos_right hpos_sum).mp ?_
      have hid : (√(t ^ 2 + 1) - √(s ^ 2 + 1)) * (√(t ^ 2 + 1) + √(s ^ 2 + 1)) =
          (t - s) * (t + s) := by
        nlinarith [Real.sq_sqrt (show 0 ≤ t ^ 2 + 1 by positivity),
          Real.sq_sqrt (show 0 ≤ s ^ 2 + 1 by positivity)]
      rw [hid]; exact hsum
    dsimp [g_sh]; linarith [show (t + 1) / √2 - (s + 1) / √2 = (t - s) / √2 by ring]
  have h0_eq : fDivShifted rocDivGenerator (1 / √2) 0 = ENNReal.ofReal (g_sh 0) := by
    have hev : fDivShifted rocDivGenerator (1 / √2) =ᶠ[𝓝[>] 0]
        fun t ↦ ENNReal.ofReal (g_sh t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [fDivShifted_of_pos _ _ ht, hg_sh_eq]
    have hanti : AntitoneOn (fDivShifted rocDivGenerator (1 / √2)) (Set.Ioo 0 1) :=
      fun s hs t ht hst ↦ by
        rw [fDivShifted_of_pos _ _ hs.1, fDivShifted_of_pos _ _ ht.1, hg_sh_eq, hg_sh_eq]
        exact ENNReal.ofReal_le_ofReal (hg_anti hs ht hst)
    have htend := hanti.tendsto_nhdsWithin_Ioo_right ⟨1 / 2, by norm_num, by norm_num⟩
      ⟨⊤, fun _ _ ↦ le_top⟩
    rw [sSup_image', iSup_congr fun s ↦ fDivShifted_of_pos _ _ s.2.1,
      ← fDivShifted_of_nonpos _ _ le_rfl] at htend
    exact tendsto_nhds_unique (htend.congr' hev)
      ((ENNReal.continuous_ofReal.comp (by dsimp [g_sh]; fun_prop : Continuous g_sh)).continuousAt
        (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds)
  have hpt : ∀ x, fDivShifted rocDivGenerator (1 / √2) (PPos.rnDeriv PNeg x).toReal =
      ENNReal.ofReal (g_sh (PPos.rnDeriv PNeg x).toReal) := fun x ↦ by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := PPos.rnDeriv PNeg x)) with hx0 | hx_pos
    · rw [← hx0, h0_eq]
    · rw [fDivShifted_of_pos _ _ hx_pos, hg_sh_eq]
  simp_rw [hpt]
  have hrn_int := Measure.integrable_toReal_rnDeriv (μ := PPos) (ν := PNeg)
  have hsum_int : Integrable (fun x ↦ (PPos.rnDeriv PNeg x).toReal + 1) PNeg :=
    hrn_int.add (integrable_const 1)
  have hrn_sqrt_int : Integrable (fun x ↦ √((PPos.rnDeriv PNeg x).toReal ^ 2 + 1)) PNeg := by
    refine hsum_int.mono' (Real.continuous_sqrt.comp_aestronglyMeasurable
      ((hrn_int.aestronglyMeasurable.pow 2).add aestronglyMeasurable_const))
      (ae_of_all _ fun x ↦ ?_)
    have hnn := ENNReal.toReal_nonneg (a := PPos.rnDeriv PNeg x)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg hnn zero_le_one, by nlinarith⟩
  have hlin_int : Integrable (fun x ↦ ((PPos.rnDeriv PNeg x).toReal + 1) / √2) PNeg :=
    hsum_int.div_const √2
  have hg_int : Integrable (fun x ↦ g_sh (PPos.rnDeriv PNeg x).toReal) PNeg :=
    hrn_sqrt_int.sub hlin_int
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun _ ↦ hg_sh_nn _)]
  congr 1
  have hrn_val : ∫ x, (PPos.rnDeriv PNeg x).toReal ∂PNeg = 1 := by
    rw [Measure.integral_toReal_rnDeriv hPQ, probReal_univ]
  have hlin_val : ∫ x, ((PPos.rnDeriv PNeg x).toReal + 1) / √2 ∂PNeg = √2 := by
    rw [integral_div, integral_add hrn_int (integrable_const 1), hrn_val, integral_const,
      probReal_univ, smul_eq_mul, mul_one, one_add_one_eq_two,
      div_eq_iff (Real.sqrt_ne_zero'.mpr zero_lt_two), Real.mul_self_sqrt zero_le_two]
  change ∫ x, (√((PPos.rnDeriv PNeg x).toReal ^ 2 + 1) -
    ((PPos.rnDeriv PNeg x).toReal + 1) / √2) ∂PNeg = _
  rw [integral_sub hrn_sqrt_int hlin_int, hlin_val]

/-- Bridge equating `fDiv rocDivGenerator PPos PNeg` with
`ENNReal.ofReal (dataRocArcLength ν pPos pNeg - √2)` for `ν`-densities satisfying `PPos ≪ PNeg`. -/
theorem fDiv_rocDivGenerator_of_withDensity {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    [SigmaFinite ν] {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {pPos pNeg : 𝒳 → ℝ}
    (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg) (hPQ : PPos ≪ PNeg) :
    fDiv rocDivGenerator PPos PNeg =
      ENNReal.ofReal (dataRocArcLength ν pPos pNeg - √2) := by
  rw [fDiv_rocDivGenerator_eq_of_ac hPQ]
  congr 2
  have hPPos_ac : PPos ≪ ν := hPPos ▸ withDensity_absolutelyContinuous ν _
  have hPNeg_ac : PNeg ≪ ν := hPNeg ▸ withDensity_absolutelyContinuous ν _
  have hrnPos : PPos.rnDeriv ν =ᵐ[ν] fun x ↦ ENNReal.ofReal (pPos x) := by
    rw [hPPos]; exact Measure.rnDeriv_withDensity₀ ν hpPos_m.ennreal_ofReal
  have hrnNeg : PNeg.rnDeriv ν =ᵐ[ν] fun x ↦ ENNReal.ofReal (pNeg x) := by
    rw [hPNeg]; exact Measure.rnDeriv_withDensity₀ ν hpNeg_m.ennreal_ofReal
  have htoReal : (fun x ↦ (PPos.rnDeriv PNeg x).toReal) =ᵐ[PNeg] fun x ↦ pPos x / pNeg x := by
    filter_upwards [Measure.rnDeriv_eq_div (ξ := ν) hPPos_ac hPNeg_ac,
      hPNeg_ac.ae_le hrnPos, hPNeg_ac.ae_le hrnNeg, hPNeg_ac.ae_le hpPos_nn,
      hPNeg_ac.ae_le hpNeg_nn] with x hx h1 h2 hnn1 hnn2
    dsimp only [Pi.zero_apply] at hnn1 hnn2
    rw [hx, h1, h2, ENNReal.toReal_div, ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2]
  have hint_PNeg : ∫ x, √((PPos.rnDeriv PNeg x).toReal ^ 2 + 1) ∂PNeg =
      ∫ x, √((pPos x / pNeg x) ^ 2 + 1) ∂PNeg :=
    integral_congr_ae (htoReal.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  rw [hint_PNeg, hPNeg, TauCeti.Probability.integral_withDensity_ofReal hpNeg_m hpNeg_nn,
    dataRocArcLength_apply]
  refine integral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_mul_rnDeriv hPQ, hrnPos, hrnNeg, hpPos_nn, hpNeg_nn]
    with x hch h1 h2 hnn1 hnn2
  dsimp only [Pi.zero_apply] at hnn1 hnn2
  rcases eq_or_lt_of_le hnn2 with hx0 | hx_pos
  · have hpPos_zero : pPos x = 0 := by
      have hmul : PPos.rnDeriv ν x = 0 := by
        simpa [Pi.mul_apply, h2, ← hx0, ENNReal.ofReal_zero] using hch.symm
      rw [h1, ENNReal.ofReal_eq_zero] at hmul; exact le_antisymm hmul hnn1
    rw [← hx0, hpPos_zero]; norm_num
  · rw [smul_eq_mul]
    have hsq : (pNeg x * √((pPos x / pNeg x) ^ 2 + 1)) ^ 2 = pPos x ^ 2 + pNeg x ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hx_pos.ne']
    rw [← Real.sqrt_sq (mul_nonneg hnn2 (Real.sqrt_nonneg _)), hsq]

/-- Bridge equating `fDiv rocDivGenerator PPos PNeg` with
`ENNReal.ofReal (dataRocArcLength ν pPos pNeg - √2)` when `pNeg > 0` everywhere. -/
theorem fDiv_rocDivGenerator_of_withDensity_pos {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    [SigmaFinite ν] {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {pPos pNeg : 𝒳 → ℝ}
    (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_pos : ∀ x, 0 < pNeg x) :
    fDiv rocDivGenerator PPos PNeg =
      ENNReal.ofReal (dataRocArcLength ν pPos pNeg - √2) := by
  have hν_ac : ν ≪ PNeg := by
    rw [hPNeg]
    exact withDensity_absolutelyContinuous' hpNeg_m.ennreal_ofReal
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hpNeg_pos x)).ne')
  exact fDiv_rocDivGenerator_of_withDensity hPPos hPNeg hpPos_m hpNeg_m hpPos_nn
    (ae_of_all _ fun x ↦ (hpNeg_pos x).le)
    ((hPPos ▸ withDensity_absolutelyContinuous ν _).trans hν_ac)

/-- **Eq. (2) (`\label{eq.roc.length.0}`)**: for real probability measures `μPos, μNeg` with
densities `fPos, fNeg` (`0 ≤ fPos`, `0 < fNeg`),
`fDiv rocDivGenerator μPos μNeg = ENNReal.ofReal (rocArcLength fPos fNeg - √2)`. -/
theorem fDiv_rocDivGenerator_eq_rocArcLength {μPos μNeg : Measure ℝ} [IsProbabilityMeasure μPos]
    [IsProbabilityMeasure μNeg] {fPos fNeg : ℝ → ℝ}
    (hμPos : μPos = volume.withDensity fun t ↦ ENNReal.ofReal (fPos t))
    (hμNeg : μNeg = volume.withDensity fun t ↦ ENNReal.ofReal (fNeg t))
    (hfPos_m : AEMeasurable fPos) (hfNeg_m : AEMeasurable fNeg)
    (hfPos_nn : ∀ t, 0 ≤ fPos t) (hfNeg_pos : ∀ t, 0 < fNeg t) :
    fDiv rocDivGenerator μPos μNeg =
      ENNReal.ofReal (rocArcLength fPos fNeg - √2) := by
  rw [rocArcLength_eq_dataRocArcLength]
  exact fDiv_rocDivGenerator_of_withDensity_pos hμPos hμNeg hfPos_m hfNeg_m
    (ae_of_all _ hfPos_nn) hfNeg_pos

/-- Symmetry of the ROC divergence `fDiv rocDivGenerator PPos PNeg = fDiv rocDivGenerator PNeg PPos`
when both `ν`-densities `pPos, pNeg` are strictly positive everywhere. -/
theorem fDiv_rocDivGenerator_comm_of_withDensity_pos {𝒳 : Type*} [MeasurableSpace 𝒳]
    {ν : Measure 𝒳} [SigmaFinite ν] {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos]
    [IsProbabilityMeasure PNeg] {pPos pNeg : 𝒳 → ℝ}
    (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_pos : ∀ x, 0 < pPos x) (hpNeg_pos : ∀ x, 0 < pNeg x) :
    fDiv rocDivGenerator PPos PNeg = fDiv rocDivGenerator PNeg PPos := by
  rw [fDiv_rocDivGenerator_of_withDensity_pos hPPos hPNeg hpPos_m hpNeg_m
      (ae_of_all _ fun x ↦ (hpPos_pos x).le) hpNeg_pos,
    fDiv_rocDivGenerator_of_withDensity_pos hPNeg hPPos hpNeg_m hpPos_m
      (ae_of_all _ fun x ↦ (hpNeg_pos x).le) hpPos_pos,
    dataRocArcLength_comm]

/-- Boundedness of the ROC divergence `(fDiv rocDivGenerator PPos PNeg).toReal ∈ [0, 2 - √2]` for
`ν`-probability densities with `PPos ≪ PNeg`. -/
theorem fDiv_rocDivGenerator_toReal_mem_Icc {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    [SigmaFinite ν] {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {pPos pNeg : 𝒳 → ℝ}
    (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg) (hPQ : PPos ≪ PNeg) :
    0 ≤ (fDiv rocDivGenerator PPos PNeg).toReal ∧
      (fDiv rocDivGenerator PPos PNeg).toReal ≤ 2 - √2 := by
  have hpPos_int := TauCeti.Probability.integrable_of_eq_withDensity hPPos hpPos_m hpPos_nn
  have hpNeg_int := TauCeti.Probability.integrable_of_eq_withDensity hPNeg hpNeg_m hpNeg_nn
  have hpPos_one : ∫ x, pPos x ∂ν = 1 := by
    have h := TauCeti.Probability.integral_withDensity_ofReal hpPos_m hpPos_nn (fun _ ↦ (1 : ℝ))
    rw [← hPPos] at h; simpa using h.symm
  have hpNeg_one : ∫ x, pNeg x ∂ν = 1 := by
    have h := TauCeti.Probability.integral_withDensity_ofReal hpNeg_m hpNeg_nn (fun _ ↦ (1 : ℝ))
    rw [← hPNeg] at h; simpa using h.symm
  obtain ⟨hlo, hhi⟩ := dataRocArcLength_mem_Icc hpPos_int hpNeg_int hpPos_nn
    hpNeg_nn hpPos_one hpNeg_one
  rw [fDiv_rocDivGenerator_of_withDensity hPPos hPNeg hpPos_m hpNeg_m hpPos_nn hpNeg_nn hPQ,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hlo)]
  exact ⟨sub_nonneg.mpr hlo, sub_le_sub_right hhi √2⟩

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Unit-interval uniform density `1_{Ioc 0 1}` on `ℝ`. -/
noncomputable def uniformUnitDensity (x : ℝ) : ℝ := Set.indicator (Set.Ioc 0 1) (fun _ ↦ 1) x

/-- Shifted unit-interval uniform density `1_{Ioc 1 2}` on `ℝ`. -/
noncomputable def uniformShiftedDensity (x : ℝ) : ℝ := Set.indicator (Set.Ioc 1 2) (fun _ ↦ 1) x

private lemma uniformDensity_props {a b : ℝ} (hab : a ≤ b) (hvol : b - a = 1) :
    Integrable (Set.indicator (Set.Ioc a b) (fun _ ↦ (1 : ℝ))) ∧
      (∀ x, 0 ≤ Set.indicator (Set.Ioc a b) (fun _ ↦ (1 : ℝ)) x) ∧
      ∫ x, Set.indicator (Set.Ioc a b) (fun _ ↦ (1 : ℝ)) x = 1 := by
  refine ⟨(integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
    measurableSet_Ioc, fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x, ?_⟩
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioc_of_le hab, hvol]

/-- **Minimal arc length witness (`√2`)**: identical uniform densities on `(0, 1]` have ROC arc
length `√2`. -/
theorem rocArcLength_uniform_self : rocArcLength uniformUnitDensity uniformUnitDensity = √2 := by
  obtain ⟨_, hnn, hint⟩ := uniformDensity_props zero_le_one (by norm_num)
  rw [rocArcLength_eq_dataRocArcLength]
  exact dataRocArcLength_eq_sqrt_two_of_ae_eq EventuallyEq.rfl (ae_of_all _ hnn) hint

/-- **Maximal arc length witness (`2`)**: disjoint uniform densities on `(0, 1]` and `(1, 2]` have
ROC arc length `2`. -/
theorem rocArcLength_uniform_disjoint :
    rocArcLength uniformUnitDensity uniformShiftedDensity = 2 := by
  obtain ⟨hi1, hnn1, hint1⟩ := uniformDensity_props zero_le_one (by norm_num)
  obtain ⟨hi2, hnn2, hint2⟩ := uniformDensity_props (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
  rw [rocArcLength_eq_dataRocArcLength]
  refine dataRocArcLength_eq_two_of_ae_mul_eq_zero hi1 hi2 (ae_of_all _ hnn1) (ae_of_all _ hnn2)
    hint1 hint2 (ae_of_all _ fun x ↦ ?_)
  by_cases h1 : x ∈ Set.Ioc (0 : ℝ) 1
  · have h2 : x ∉ Set.Ioc (1 : ℝ) 2 := fun h ↦ not_lt_of_ge h1.2 h.1
    simp [uniformUnitDensity, uniformShiftedDensity, h1, h2]
  · simp [uniformUnitDensity, h1]

/-- Explicit diagonal ROC curve on `[0, 1]` and AUC `1 / 2` for `volume.restrict (Set.Ioc 0 1)`. -/
theorem rocCurve_uniform_self :
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
    IsProbabilityMeasure μ ∧ (∀ s ∈ Set.Icc (0 : ℝ) 1, rocCurve μ μ s = s) ∧
      distributionalAuc μ μ = 1 / 2 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hcdf_le0 : ∀ x ≤ 0, cdf μ x = 0 := fun x hx ↦ by
    rw [cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic]
    have hempty : Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 = ∅ :=
      Set.eq_empty_of_forall_notMem fun y hy ↦ not_lt_of_ge (hy.1.trans hx) hy.2.1
    rw [hempty, measure_empty, ENNReal.toReal_zero]
  have hcdf_mid : ∀ x ∈ Set.Icc (0 : ℝ) 1, cdf μ x = x := fun x hx ↦ by
    rw [cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic,
      show Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 x by
        ext y; exact ⟨fun hy ↦ ⟨hy.2.1, hy.1⟩, fun hy ↦ ⟨hy.2, hy.1, hy.2.trans hx.2⟩⟩,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hx.1]
  have hcdf_ge1 : ∀ x ≥ 1, cdf μ x = 1 := fun x hx ↦ by
    rw [cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic,
      show Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 1 by
        ext y; exact ⟨fun hy ↦ hy.2, fun hy ↦ ⟨hy.2.trans hx, hy⟩⟩,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  have hns : NullSingletonClass μ := ⟨fun x ↦ by
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton x)⟩
  refine ⟨hprob, fun s hs ↦ ?_, distributionalAuc_self μ⟩
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [rocCurve_zero_eq_survivalFun_quantile_one]
    have hq1 : μ.quantile 1 = 1 := by
      have hset : {x : ℝ | 1 ≤ cdf μ x} = Set.Ici 1 := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
        refine ⟨fun hx ↦ ?_, fun hx ↦ (hcdf_ge1 x hx).ge⟩
        by_contra! hlt
        rcases le_or_gt x 0 with hx0 | hx0
        · rw [hcdf_le0 x hx0] at hx; norm_num at hx
        · rw [hcdf_mid x ⟨hx0.le, hlt.le⟩] at hx; linarith
      rw [Measure.quantile_def, hset, csInf_Ici]
    rw [hq1, survivalFun_def, hcdf_ge1 1 le_rfl, sub_self]
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · rw [rocCurve_one, survivalFun_def, hcdf_le0 0 le_rfl, sub_zero]
  exact rocCurve_self (continuous_survivalFun_of_noAtoms μ) hs0 hs1

/-- Smooth strictly positive Gaussian witness (`gaussianReal 1 1` vs `gaussianReal (-1) 1`)
satisfying Eq. (1), Proposition 1 bounds, and the $f$-divergence arc length bridge. -/
theorem gaussian_one_neg_one_rocCurve_arcLength :
    let μPos := gaussianReal 1 1
    let μNeg := gaussianReal (-1) 1
    let fPos := gaussianPDFReal 1 1
    let fNeg := gaussianPDFReal (-1) 1
    DifferentiableOn ℝ (rocCurve μPos μNeg) (Set.Ioo 0 1) ∧
      ∫ s in (0 : ℝ)..1, √(1 + deriv (rocCurve μPos μNeg) s ^ 2) = rocArcLength fPos fNeg ∧
      (√2 ≤ rocArcLength fPos fNeg ∧ rocArcLength fPos fNeg ≤ 2) ∧
      InformationTheory.fDiv rocDivGenerator μPos μNeg =
        ENNReal.ofReal (rocArcLength fPos fNeg - √2) := by
  let μPos := gaussianReal 1 1; let μNeg := gaussianReal (-1) 1
  let fPos := gaussianPDFReal 1 1; let fNeg := gaussianPDFReal (-1) 1
  have hμPos : μPos = volume.withDensity fun t ↦ ENNReal.ofReal (fPos t) := by
    dsimp [μPos, fPos]; rw [gaussianReal_of_var_ne_zero 1 one_ne_zero, gaussianPDF_def]
  have hμNeg : μNeg = volume.withDensity fun t ↦ ENNReal.ofReal (fNeg t) := by
    dsimp [μNeg, fNeg]; rw [gaussianReal_of_var_ne_zero (-1) one_ne_zero, gaussianPDF_def]
  have hfPos_c : Continuous fPos := by dsimp [fPos]; rw [gaussianPDFReal_def]; fun_prop
  have hfNeg_c : Continuous fNeg := by dsimp [fNeg]; rw [gaussianPDFReal_def]; fun_prop
  have hfPos_nn := gaussianPDFReal_nonneg 1 1
  have hfNeg_pos : ∀ t, 0 < fNeg t := fun t ↦ gaussianPDFReal_pos (-1) 1 t one_ne_zero
  obtain ⟨hdiff, harc⟩ := integral_rocCurve_arcLength_eq_rocArcLength hμPos hμNeg hfPos_c hfNeg_c
    hfPos_nn hfNeg_pos
  have hbd := rocArcLength_mem_Icc (integrable_gaussianPDFReal 1 1)
    (integrable_gaussianPDFReal (-1) 1) hfPos_nn (fun t ↦ (hfNeg_pos t).le)
    (integral_gaussianPDFReal_eq_one 1 one_ne_zero)
    (integral_gaussianPDFReal_eq_one (-1) one_ne_zero)
  have hfdiv := fDiv_rocDivGenerator_eq_rocArcLength hμPos hμNeg
    hfPos_c.aemeasurable hfNeg_c.aemeasurable hfPos_nn hfNeg_pos
  exact ⟨hdiff, harc, hbd, hfdiv⟩

/-- Identical standard Gaussian laws have ROC arc length `√2` and zero ROC divergence. -/
theorem gaussian_zero_one_self_rocArcLength :
    rocArcLength (gaussianPDFReal 0 1) (gaussianPDFReal 0 1) = √2 ∧
      InformationTheory.fDiv rocDivGenerator
        (gaussianReal 0 1) (gaussianReal 0 1) = 0 := by
  rw [rocArcLength_eq_dataRocArcLength]
  exact ⟨dataRocArcLength_eq_sqrt_two_of_ae_eq EventuallyEq.rfl
      (ae_of_all _ (gaussianPDFReal_nonneg 0 1)) (integral_gaussianPDFReal_eq_one 0 one_ne_zero),
    InformationTheory.fDiv_self rocDivGenerator_one (gaussianReal 0 1)⟩

end Witnesses

end Papers.arxiv_2110_09651
