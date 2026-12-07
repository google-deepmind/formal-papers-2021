module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John J. F. Fournier, "Fourier majorants
   that match norms", arXiv:2105.11642, https://arxiv.org/abs/2105.11642. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.HausdorffYoungLp
public import TauCeti.Analysis.Distribution.Support
public import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2105_11642.DualConjugation
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Euclidean Fourier Majorants, Dual Test Cones $R(c)$, and Variational Tools

This module formalizes the foundational definitions and variational ingredients from Appendix A
of John J. F. Fournier, *Fourier majorants that match norms*
(`arXiv:2105.11642`):

1. **Nonnegative tempered distributions** (`IsNonnegTemperedDist`): tempered distributions
   $T \in \mathcal{S}'(E, \mathbb{C})$ mapping nonnegative Schwartz test functions to
   nonnegative real numbers.
2. **Euclidean Fourier majorants and partial majorants** (`IsEuclideanMajorant`,
   `IsPartialMajorant`): for $1 \le p \le 2$ and $f, F \in L^p(E)$, $F$ is a majorant of $f$ if
   $\widehat{F} \ge |\widehat{f}|$ almost everywhere; for $c \in L^{p'}(E)$, $F \in L^p(E)$ is a
   partial majorant of $\check{c}$ if $\widehat{F} \ge |c|$ almost everywhere on $\{c \ne 0\}$.
3. **Dual test set $R(c)$ and infimum $K_p(c)$** (`EuclideanDualSet`, `euclideanDualInf`):
   for $1 < p < 2$ and $c \in L^{p'}(E)$, $R(c)$ consists of $w \in L^{p'}(E)$ whose inverse
   Fourier transform representation $w = \mathcal{F}^{-1} d$ comes from a nonnegative, bounded,
   measurable function $d$ with bounded support vanishing off $\{c \ne 0\}$ and satisfying
   $\int_E |c(\xi)|\,d(\xi)\,d\xi = 1$, and $K_p(c) = \inf\{\|w\|_{L^{p'}} : w \in R(c)\}$.
4. **Existence, uniqueness, support inclusion, and directional derivative**
   (`existsUnique_norm_minimizer_closure_euclideanDualSet`,
   `dsupport_fourier_subset_of_mem_closure_euclideanDualSet`, `hasDerivAt_lpNorm_rpow`).

## Main declarations

* `Papers.arxiv_2105_11642.IsNonnegTemperedDist`: nonnegative tempered distribution predicate.
* `Papers.arxiv_2105_11642.IsEuclideanMajorant`, `Papers.arxiv_2105_11642.IsPartialMajorant`:
  almost-everywhere Fourier majorant and partial majorant predicates on $L^p(E)$.
* `Papers.arxiv_2105_11642.IsNonnegBoundedCompactFun`,
  `Papers.arxiv_2105_11642.EuclideanDualSet`, `Papers.arxiv_2105_11642.euclideanDualInf`:
  the dual test set $R(c)$ and infimum $K_p(c)$.
* `Papers.arxiv_2105_11642.lpDualConjugate`, `Papers.arxiv_2105_11642.lpDualConjugateLp`:
  duality map $h \mapsto h |h|^{q-2}$ from $L^q(E)$ to $L^{q/(q-1)}(E)$.
* `Papers.arxiv_2105_11642.parseval_fourierTransformLp`,
  `Papers.arxiv_2105_11642.existsUnique_norm_minimizer_closure_euclideanDualSet`,
  `Papers.arxiv_2105_11642.dsupport_fourier_subset_of_mem_closure_euclideanDualSet`,
  `Papers.arxiv_2105_11642.hasDerivAt_lpNorm_rpow`.

## Source correspondence

* `main.tex:1673-1683, 1823-1824, 1906-1910` (Appendix A, Eq. (A.1)).

## Formalization Notes

* `EuclideanDualSet` includes `∀ᵐ ξ, (c : E → ℂ) ξ = 0 → d ξ = 0` (omitted in `main.tex:1673-1683`
  but required for Eq. (A.2) and support inclusion;
  see `exists_counterexample_euclideanDualSetLiteral`).
-/

public section

noncomputable section

open Distribution Filter MeasureTheory Metric Set Topology SchwartzMap
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace RealInnerProductSpace
  FourierTransform Distributions

namespace Papers.arxiv_2105_11642

section EuclideanDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A tempered distribution `T : 𝓢'(E, ℂ)` is **nonnegative** if `T φ` is real and nonnegative
for every Schwartz test function `φ : 𝓢(E, ℂ)` taking nonnegative real values everywhere
(Appendix A). -/
@[expose] def IsNonnegTemperedDist (T : 𝓢'(E, ℂ)) : Prop :=
  ∀ φ : 𝓢(E, ℂ), (∀ x : E, (φ x).im = 0 ∧ 0 ≤ (φ x).re) →
    (T φ).im = 0 ∧ 0 ≤ (T φ).re

/-- For `1 ≤ p ≤ 2` and `f, F ∈ L^p(E)`, `F` is a **Fourier majorant** of `f` if
`𝓕_p F ≥ |𝓕_p f|` almost everywhere (Appendix A). -/
@[expose] def IsEuclideanMajorant {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (f F : Lp ℂ p (volume : Measure E)) : Prop :=
  ∀ᵐ ξ : E, ((fourierTransformLp E p hp₂ F : E → ℂ) ξ).im = 0 ∧
    ‖(fourierTransformLp E p hp₂ f : E → ℂ) ξ‖ ≤ ((fourierTransformLp E p hp₂ F : E → ℂ) ξ).re

/-- For `1 ≤ p ≤ 2` and `c ∈ L^{p'}(E)`, `F ∈ L^p(E)` is a **partial majorant** of `č` if
`𝓕_p F ≥ |c|` almost everywhere on `{ξ | c ξ ≠ 0}` (Appendix A). -/
@[expose] def IsPartialMajorant {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    (c : Lp ℂ p.conjExponent (volume : Measure E))
    (F : Lp ℂ p (volume : Measure E)) : Prop :=
  ∀ᵐ ξ : E, (c : E → ℂ) ξ ≠ 0 →
    ((fourierTransformLp E p hp₂ F : E → ℂ) ξ).im = 0 ∧
      ‖(c : E → ℂ) ξ‖ ≤ ((fourierTransformLp E p hp₂ F : E → ℂ) ξ).re

lemma IsEuclideanMajorant.isPartialMajorant {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    {f F : Lp ℂ p (volume : Measure E)} (hF : IsEuclideanMajorant hp₂ f F) :
    IsPartialMajorant hp₂ (fourierTransformLp E p hp₂ f) F := by
  filter_upwards [hF] with ξ hξ _
  exact hξ

/-- A real-valued function `d : E → ℝ` is nonnegative, measurable, bounded, and has bounded
support. -/
@[expose] def IsNonnegBoundedCompactFun (d : E → ℝ) : Prop :=
  Measurable d ∧ (∀ ξ : E, 0 ≤ d ξ) ∧ (∃ M : ℝ, ∀ ξ : E, d ξ ≤ M) ∧
    Bornology.IsBounded (Function.support d)

/-- The **dual test set** `R(c) ⊆ L^{p'}(E)` for `c ∈ L^{p'}(E)` (`1 < p < 2`): functions `w`
whose Fourier transform is a nonnegative, bounded, measurable function `d` with bounded support
vanishing off `{c ≠ 0}` and satisfying `∫ |c| d = 1` (Eq. (A.1), `main.tex:1680`). -/
@[expose] def EuclideanDualSet (p : ℝ≥0∞) (c : Lp ℂ p.conjExponent (volume : Measure E)) :
    Set (Lp ℂ p.conjExponent (volume : Measure E)) :=
  {w : Lp ℂ p.conjExponent (volume : Measure E) |
    ∃ d : E → ℝ, IsNonnegBoundedCompactFun d ∧
      (∀ᵐ ξ : E, (c : E → ℂ) ξ = 0 → d ξ = 0) ∧
      (∫ ξ : E, ‖(c : E → ℂ) ξ‖ * d ξ = 1) ∧
      (w : E → ℂ) =ᵐ[volume] 𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ))}

/-- The dual infimum `K_p(c) := inf { ‖w‖_{L^{p'}} : w ∈ R(c) }` (Appendix A). -/
@[expose] def euclideanDualInf (p : ℝ≥0∞) (c : Lp ℂ p.conjExponent (volume : Measure E)) : ℝ :=
  sInf ((fun w : Lp ℂ p.conjExponent (volume : Measure E) ↦ ‖w‖) '' EuclideanDualSet p c)

/-- Pointwise duality conjugate map `z ↦ z |z|^{q - 2}` (`0` at `z = 0`). -/
def lpDualConjugate (q : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else ((‖z‖ ^ (q - 2) : ℝ) : ℂ) * z

theorem lpDualConjugate_def (q : ℝ) (z : ℂ) :
    lpDualConjugate q z = if z = 0 then 0 else ((‖z‖ ^ (q - 2) : ℝ) : ℂ) * z := by rfl

end EuclideanDefinitions

section IntegrabilityAndParseval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma IsNonnegBoundedCompactFun.integrable {d : E → ℝ} (hd : IsNonnegBoundedCompactFun d) :
    Integrable d (volume : Measure E) := by
  rcases hd with ⟨hmeas, hnn, ⟨M, hle⟩, hsupp⟩
  obtain ⟨R, hR⟩ := hsupp.subset_closedBall (0 : E)
  have hfin : volume (Metric.closedBall (0 : E) R) < ∞ :=
    (ProperSpace.isCompact_closedBall (0 : E) R).measure_lt_top
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hdom : ∀ ξ : E, ‖d ξ‖ₑ ≤
      (Metric.closedBall (0 : E) R).indicator (fun _ ↦ ENNReal.ofReal (max M 0)) ξ := by
    intro ξ
    by_cases hξ : ξ ∈ Function.support d
    · have hmem : ξ ∈ Metric.closedBall (0 : E) R := hR hξ
      rw [Set.indicator_of_mem hmem, Real.eNorm_eq_ofReal (hnn ξ)]
      exact ENNReal.ofReal_le_ofReal ((hle ξ).trans (le_max_left _ _))
    · rw [Function.notMem_support.mp hξ, eNorm_zero]
      exact zero_le
  calc ∫⁻ ξ : E, ‖d ξ‖ₑ
      ≤ ∫⁻ ξ : E, (Metric.closedBall (0 : E) R).indicator
          (fun _ ↦ ENNReal.ofReal (max M 0)) ξ := lintegral_mono hdom
    _ = ENNReal.ofReal (max M 0) * volume (Metric.closedBall (0 : E) R) := by
          rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

lemma IsNonnegBoundedCompactFun.integrable_ofReal {d : E → ℝ} (hd : IsNonnegBoundedCompactFun d) :
    Integrable (fun ξ : E ↦ (d ξ : ℂ)) (volume : Measure E) :=
  Complex.ofRealCLM.integrable_comp hd.integrable

lemma IsNonnegBoundedCompactFun.memLp_ofReal {d : E → ℝ} (hd : IsNonnegBoundedCompactFun d)
    {q : ℝ≥0∞} [hq : Fact (1 ≤ q)] :
    MemLp (fun ξ : E ↦ (d ξ : ℂ)) q (volume : Measure E) := by
  have hd_int := hd.integrable
  rcases hd with ⟨hmeas, hnn, ⟨M, hle⟩, _⟩
  have hmeas_c : AEStronglyMeasurable (fun ξ : E ↦ (d ξ : ℂ)) (volume : Measure E) :=
    (Complex.continuous_ofReal.measurable.comp hmeas).aestronglyMeasurable
  by_cases hq_top : q = ∞
  · subst hq_top
    refine memLp_top_of_bound hmeas_c (max M 0) (Eventually.of_forall fun ξ ↦ ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (hnn ξ)]
    exact (hle ξ).trans (le_max_left _ _)
  · have hq_zero : q ≠ 0 := (zero_lt_one.trans_le hq.out).ne'
    have hq_ge1 : 1 ≤ q.toReal := ENNReal.toReal_mono hq_top hq.out
    have hq_pos : 0 < q.toReal := zero_lt_one.trans_le hq_ge1
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq_zero hq_top hmeas_c]
    set C : ℝ := max M 0
    have hC_nn : 0 ≤ C := le_max_right _ _
    have hdom : ∀ ξ : E, ‖(d ξ : ℂ)‖ₑ ^ q.toReal ≤
        ENNReal.ofReal (C ^ (q.toReal - 1)) * ‖d ξ‖ₑ := by
      intro ξ
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hnn ξ),
        Real.eNorm_eq_ofReal (hnn ξ), ENNReal.ofReal_rpow_of_nonneg (hnn ξ) hq_pos.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hC_nn _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd_le : d ξ ≤ C := (hle ξ).trans (le_max_left _ _)
      by_cases hd0 : d ξ = 0
      · simp [hd0, Real.zero_rpow hq_pos.ne']
      · have hd_pos : 0 < d ξ := lt_of_le_of_ne (hnn ξ) (Ne.symm hd0)
        calc (d ξ) ^ q.toReal = (d ξ) ^ (q.toReal - 1) * d ξ := by
              rw [← Real.rpow_add_one hd_pos.ne', sub_add_cancel]
          _ ≤ C ^ (q.toReal - 1) * d ξ :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (hnn ξ) hd_le (by linarith)) (hnn ξ)
    calc ∫⁻ ξ : E, ‖(d ξ : ℂ)‖ₑ ^ q.toReal
        ≤ ∫⁻ ξ : E, ENNReal.ofReal (C ^ (q.toReal - 1)) * ‖d ξ‖ₑ := lintegral_mono hdom
      _ = ENNReal.ofReal (C ^ (q.toReal - 1)) * ∫⁻ ξ : E, ‖d ξ‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd_int.2

lemma IsNonnegBoundedCompactFun.memLp_fourierInv {d : E → ℝ} (hd : IsNonnegBoundedCompactFun d)
    {q : ℝ≥0∞} (hq2 : 2 ≤ q) :
    MemLp (𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ))) q (volume : Measure E) := by
  have h1 : Integrable (fun ξ : E ↦ (d ξ : ℂ)) volume := hd.integrable_ofReal
  have h2 : MemLp (fun ξ : E ↦ (d ξ : ℂ)) 2 volume := hd.memLp_ofReal (q := 2)
  have hcont : Continuous (𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ))) := h1.continuous_fourierInv
  have hmeas : AEStronglyMeasurable (𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ))) volume :=
    hcont.aestronglyMeasurable
  have hbound : ∀ x : E, ‖𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) x‖ ≤ ∫ ξ : E, ‖(d ξ : ℂ)‖ := by
    intro x
    rw [Real.fourierInv_eq]
    calc ‖∫ ξ : E, (Real.fourierChar ⟪ξ, x⟫ : ℂ) * (d ξ : ℂ)‖
        ≤ ∫ ξ : E, ‖(Real.fourierChar ⟪ξ, x⟫ : ℂ) * (d ξ : ℂ)‖ := norm_integral_le_integral_norm _
      _ = ∫ ξ : E, ‖(d ξ : ℂ)‖ := by
          refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
          dsimp only
          rw [Real.fourierChar_apply, norm_mul, Complex.norm_exp]
          simp
  have hL2 : MemLp (𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ))) 2 volume := by
    have hfour2 : MemLp (𝓕 (fun ξ : E ↦ (d ξ : ℂ))) 2 volume := h1.memLp_fourier_two h2
    have hneg_eq : 𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) =
        fun x : E ↦ 𝓕 (fun ξ : E ↦ (d ξ : ℂ)) (-x) := by
      ext x
      rw [Real.fourierInv_eq, Real.fourier_eq]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      simp [inner_neg_right]
    rw [hneg_eq]
    exact hfour2.comp_measurePreserving (Measure.measurePreserving_neg volume)
  by_cases hq_top : q = ∞
  · subst hq_top
    exact memLp_top_of_bound hmeas (∫ ξ : E, ‖(d ξ : ℂ)‖) (Eventually.of_forall hbound)
  · have hq_zero : q ≠ 0 := (zero_lt_two.trans_le hq2).ne'
    have hq_ge2 : 2 ≤ q.toReal := ENNReal.toReal_mono hq_top hq2
    have hq_pos : 0 < q.toReal := zero_lt_two.trans_le hq_ge2
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq_zero hq_top hmeas]
    set C : ℝ := ∫ ξ : E, ‖(d ξ : ℂ)‖
    have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ norm_nonneg _
    have hdom : ∀ x : E, ‖𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) x‖ₑ ^ q.toReal ≤
        ENNReal.ofReal (C ^ (q.toReal - 2)) * ‖𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) x‖ₑ ^ (2 : ℝ) := by
      intro x
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hC_nn _)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hx0 : 𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) x = 0
      · simp [hx0, Real.zero_rpow hq_pos.ne']
      · have hpos : 0 < ‖𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) x‖ := norm_pos_iff.mpr hx0
        calc ‖𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) x‖ ^ q.toReal
            = ‖𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) x‖ ^ (q.toReal - 2) *
                ‖𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) x‖ ^ (2 : ℝ) := by
              rw [← Real.rpow_add hpos, sub_add_cancel]
          _ ≤ C ^ (q.toReal - 2) * ‖𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) x‖ ^ (2 : ℝ) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (norm_nonneg _) (hbound x) (by linarith))
                (Real.rpow_nonneg (norm_nonneg _) _)
    have hint2 : (∫⁻ x : E, ‖𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) x‖ₑ ^ (2 : ℝ)) < ∞ :=
      (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
        two_ne_zero ENNReal.ofNat_ne_top hL2.aestronglyMeasurable).mp hL2.eLpNorm_lt_top
    calc ∫⁻ x : E, ‖𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) x‖ₑ ^ q.toReal
        ≤ ∫⁻ x : E, ENNReal.ofReal (C ^ (q.toReal - 2)) *
            ‖𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) x‖ₑ ^ (2 : ℝ) := lintegral_mono hdom
      _ = ENNReal.ofReal (C ^ (q.toReal - 2)) *
            ∫⁻ x : E, ‖𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) x‖ₑ ^ (2 : ℝ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint2

lemma norm_integral_mul_le_norm_mul_norm {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (hp_ne_top : p ≠ ∞) (hq_ne_top : q ≠ ∞)
    {f g : E → ℂ} (hf : MemLp f p (volume : Measure E)) (hg : MemLp g q (volume : Measure E)) :
    ‖∫ x : E, f x * g x‖ ≤ (eLpNorm f p volume).toReal * (eLpNorm g q volume).toReal := by
  have hp_zero : p ≠ 0 := hpq.ne_zero
  have hq_zero : q ≠ 0 := hpq.symm.ne_zero
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_zero hp_ne_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq_zero hq_ne_top
  have hconj_real : Real.HolderConjugate p.toReal q.toReal :=
    { inv_add_inv_eq_inv := by
        have h1 := congrArg ENNReal.toReal hpq.inv_add_inv_eq_inv
        rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp_zero) (ENNReal.inv_ne_top.mpr hq_zero),
          ENNReal.toReal_inv, ENNReal.toReal_inv] at h1
        simpa using h1
      left_pos := hp_pos
      right_pos := hq_pos }
  have hf_norm : (∫ x : E, ‖f x‖ ^ p.toReal) ^ (1 / p.toReal) = (eLpNorm f p volume).toReal := by
    have h1 := congrArg ENNReal.toReal (hf.eLpNorm_eq_integral_rpow_norm hp_zero hp_ne_top)
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
      ← one_div] at h1
    exact h1.symm
  have hg_norm : (∫ x : E, ‖g x‖ ^ q.toReal) ^ (1 / q.toReal) = (eLpNorm g q volume).toReal := by
    have h1 := congrArg ENNReal.toReal (hg.eLpNorm_eq_integral_rpow_norm hq_zero hq_ne_top)
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
      ← one_div] at h1
    exact h1.symm
  have hf' : MemLp f (ENNReal.ofReal p.toReal) volume := by rwa [ENNReal.ofReal_toReal hp_ne_top]
  have hg' : MemLp g (ENNReal.ofReal q.toReal) volume := by rwa [ENNReal.ofReal_toReal hq_ne_top]
  calc ‖∫ x : E, f x * g x‖ ≤ ∫ x : E, ‖f x * g x‖ := norm_integral_le_integral_norm _
    _ = ∫ x : E, ‖f x‖ * ‖g x‖ := by simp_rw [norm_mul]
    _ ≤ (∫ x : E, ‖f x‖ ^ p.toReal) ^ (1 / p.toReal) *
          (∫ x : E, ‖g x‖ ^ q.toReal) ^ (1 / q.toReal) :=
        integral_mul_norm_le_Lp_mul_Lq hconj_real hf' hg'
    _ = (eLpNorm f p volume).toReal * (eLpNorm g q volume).toReal := by rw [hf_norm, hg_norm]

/-- **Parseval identity for `fourierTransformLp` against `d ∈ R(c)`**
(Eq. (A.2), `main.tex:1822`): for `1 < p < 2`, `F ∈ L^p(E)`, and `d` with
`IsNonnegBoundedCompactFun d` and `w =ᵐ 𝓕⁻ d`,
`∫ ξ, (𝓕_p F)(ξ) * d(ξ) = ∫ x, F(x) * conj(w(x))`. -/
theorem parseval_fourierTransformLp {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp1 : 1 < p) (hp₂ : p ≤ 2)
    {d : E → ℝ} (hd : IsNonnegBoundedCompactFun d)
    {w : Lp ℂ p.conjExponent (volume : Measure E)}
    (hw : (w : E → ℂ) =ᵐ[volume] 𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)))
    (F : Lp ℂ p (volume : Measure E)) :
    ∫ ξ : E, (fourierTransformLp E p hp₂ F : E → ℂ) ξ * (d ξ : ℂ) =
      ∫ x : E, (F : E → ℂ) x * starRingEnd ℂ ((w : E → ℂ) x) := by
  have hp_ne_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hconj : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp.out
  have hq_ne_top : p.conjExponent ≠ ∞ := by
    have hsub_ne : p - 1 ≠ 0 := (tsub_pos_iff_lt.mpr hp1).ne'
    change 1 + (p - 1)⁻¹ ≠ ∞
    rw [ne_eq, ENNReal.add_eq_top]
    push Not
    exact ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr hsub_ne⟩
  have hd_memLp : MemLp (fun ξ : E ↦ (d ξ : ℂ)) p volume := hd.memLp_ofReal
  have hd_int : Integrable (fun ξ : E ↦ (d ξ : ℂ)) volume := hd.integrable_ofReal
  have hschwartz : ∀ φ : 𝓢(E, ℂ),
      ∫ ξ : E, (fourierTransformLp E p hp₂ (φ.toLp p volume) : E → ℂ) ξ * (d ξ : ℂ) =
        ∫ x : E, ((φ.toLp p volume : Lp ℂ p volume) : E → ℂ) x *
          starRingEnd ℂ ((w : E → ℂ) x) := by
    intro φ
    have hfl : (fourierTransformLp E p hp₂ (φ.toLp p volume) : E → ℂ) =ᵐ[volume] 𝓕 (φ : E → ℂ) := by
      rw [fourierTransformLp_toLp_schwartz]
      filter_upwards [(𝓕 φ).coeFn_toLp p.conjExponent volume] with ξ hξ
      rw [hξ, SchwartzMap.fourier_coe]
    have hlhs : ∫ ξ : E, (fourierTransformLp E p hp₂ (φ.toLp p volume) : E → ℂ) ξ * (d ξ : ℂ) =
        ∫ ξ : E, 𝓕 (φ : E → ℂ) ξ * (d ξ : ℂ) :=
      integral_congr_ae (hfl.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
    have hrhs : ∫ x : E, ((φ.toLp p volume : Lp ℂ p volume) : E → ℂ) x *
          starRingEnd ℂ ((w : E → ℂ) x) =
        ∫ x : E, φ x * starRingEnd ℂ (𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) x) := by
      refine integral_congr_ae ?_
      filter_upwards [φ.coeFn_toLp p volume, hw] with x hx hwx
      rw [hx, hwx]
    rw [hlhs, hrhs]
    have hconj_fourierInv : ∀ x : E,
        starRingEnd ℂ (𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) x) = 𝓕 (fun ξ : E ↦ (d ξ : ℂ)) x := by
      intro x
      rw [Real.fourierInv_eq, Real.fourier_eq]
      change starRingEnd ℂ (∫ ξ : E, (Real.fourierChar ⟪ξ, x⟫ : ℂ) * (d ξ : ℂ)) =
        ∫ ξ : E, (Real.fourierChar (-⟪ξ, x⟫) : ℂ) * (d ξ : ℂ)
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [map_mul, Complex.conj_ofReal, Real.fourierChar_apply, Real.fourierChar_apply,
        ← Complex.exp_conj]
      congr 2
      simp [Complex.conj_ofReal, real_inner_comm, map_ofNat]
    simp_rw [hconj_fourierInv]
    have hL : Continuous fun p : E × E ↦ (innerₗ E) p.1 p.2 := by
      simp only [innerₗ_apply_apply]; fun_prop
    have hfub := VectorFourier.integral_fourierIntegral_smul_eq_flip
      Real.continuous_fourierChar hL (φ.integrable (μ := volume)) hd_int
    rw [flip_innerₗ] at hfub
    simp_rw [Real.fourier_eq, smul_eq_mul, mul_comm _ (d _ : ℂ)] at hfub ⊢
    exact hfub
  let L₁ : Lp ℂ p volume →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ ∫ ξ : E, (fourierTransformLp E p hp₂ u : E → ℂ) ξ * (d ξ : ℂ)
        map_add' := fun u v ↦ by
          rw [map_add]
          have hu := (Lp.memLp (fourierTransformLp E p hp₂ u)).integrable_mul hd_memLp
          have hv := (Lp.memLp (fourierTransformLp E p hp₂ v)).integrable_mul hd_memLp
          change Integrable
            (fun ξ : E ↦ (fourierTransformLp E p hp₂ u : E → ℂ) ξ * (d ξ : ℂ)) volume at hu
          change Integrable
            (fun ξ : E ↦ (fourierTransformLp E p hp₂ v : E → ℂ) ξ * (d ξ : ℂ)) volume at hv
          have hadd : ∀ᵐ ξ : E,
              (fourierTransformLp E p hp₂ u + fourierTransformLp E p hp₂ v :
                Lp ℂ p.conjExponent volume) ξ * (d ξ : ℂ) =
              (fourierTransformLp E p hp₂ u : E → ℂ) ξ * (d ξ : ℂ) +
                (fourierTransformLp E p hp₂ v : E → ℂ) ξ * (d ξ : ℂ) := by
            filter_upwards [Lp.coeFn_add (fourierTransformLp E p hp₂ u)
              (fourierTransformLp E p hp₂ v)] with ξ hξ
            rw [hξ, Pi.add_apply, add_mul]
          rw [integral_congr_ae hadd, integral_add hu hv]
        map_smul' := fun c u ↦ by
          rw [map_smul, RingHom.id_apply]
          have hsm : ∀ᵐ ξ : E,
              (c • fourierTransformLp E p hp₂ u : Lp ℂ p.conjExponent volume) ξ * (d ξ : ℂ) =
                c • ((fourierTransformLp E p hp₂ u : E → ℂ) ξ * (d ξ : ℂ)) := by
            filter_upwards [Lp.coeFn_smul c (fourierTransformLp E p hp₂ u)] with ξ hξ
            rw [hξ, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
          rw [integral_congr_ae hsm, integral_smul] }
      ‖hd_memLp.toLp (fun ξ ↦ (d ξ : ℂ))‖
      fun u ↦ by
        calc ‖∫ ξ : E, (fourierTransformLp E p hp₂ u : E → ℂ) ξ * (d ξ : ℂ)‖
            ≤ (eLpNorm (fourierTransformLp E p hp₂ u : E → ℂ) p.conjExponent volume).toReal *
                (eLpNorm (fun ξ ↦ (d ξ : ℂ)) p volume).toReal :=
              norm_integral_mul_le_norm_mul_norm hconj.symm hq_ne_top hp_ne_top
                (Lp.memLp (fourierTransformLp E p hp₂ u)) hd_memLp
          _ = ‖fourierTransformLp E p hp₂ u‖ * ‖hd_memLp.toLp (fun ξ ↦ (d ξ : ℂ))‖ := by
              rw [← Lp.norm_def, Lp.norm_toLp _ hd_memLp]
          _ ≤ (1 * ‖u‖) * ‖hd_memLp.toLp (fun ξ ↦ (d ξ : ℂ))‖ :=
              mul_le_mul_of_nonneg_right
                ((ContinuousLinearMap.le_opNorm _ u).trans
                  (mul_le_mul_of_nonneg_right (norm_fourierTransformLp_le hp₂) (norm_nonneg u)))
                (norm_nonneg _)
          _ = ‖hd_memLp.toLp (fun ξ ↦ (d ξ : ℂ))‖ * ‖u‖ := by ring
  have hw_conj_mem :
      MemLp (fun x : E ↦ starRingEnd ℂ ((w : E → ℂ) x)) p.conjExponent volume := by
    have hm : AEStronglyMeasurable (fun x : E ↦ starRingEnd ℂ ((w : E → ℂ) x)) volume :=
      Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.memLp w).aestronglyMeasurable
    rw [MemLp, eLpNorm_congr_norm_ae hm (Lp.memLp w).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ RCLike.norm_conj _)]
    exact (Lp.memLp w).eLpNorm_lt_top
  let L₂ : Lp ℂ p volume →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ ∫ x : E, (u : E → ℂ) x * starRingEnd ℂ ((w : E → ℂ) x)
        map_add' := fun u v ↦ by
          have hu := (Lp.memLp u).integrable_mul hw_conj_mem
          have hv := (Lp.memLp v).integrable_mul hw_conj_mem
          change Integrable
            (fun x : E ↦ (u : E → ℂ) x * starRingEnd ℂ ((w : E → ℂ) x)) volume at hu
          change Integrable
            (fun x : E ↦ (v : E → ℂ) x * starRingEnd ℂ ((w : E → ℂ) x)) volume at hv
          have hadd : ∀ᵐ x : E,
              (u + v : Lp ℂ p volume) x * starRingEnd ℂ ((w : E → ℂ) x) =
                (u : E → ℂ) x * starRingEnd ℂ ((w : E → ℂ) x) +
                  (v : E → ℂ) x * starRingEnd ℂ ((w : E → ℂ) x) := by
            filter_upwards [Lp.coeFn_add u v] with x hx
            rw [hx, Pi.add_apply, add_mul]
          rw [integral_congr_ae hadd, integral_add hu hv]
        map_smul' := fun c u ↦ by
          rw [RingHom.id_apply]
          have hsm : ∀ᵐ x : E,
              (c • u : Lp ℂ p volume) x * starRingEnd ℂ ((w : E → ℂ) x) =
                c • ((u : E → ℂ) x * starRingEnd ℂ ((w : E → ℂ) x)) := by
            filter_upwards [Lp.coeFn_smul c u] with x hx
            rw [hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
          rw [integral_congr_ae hsm, integral_smul] }
      ‖w‖
      fun u ↦ by
        calc ‖∫ x : E, (u : E → ℂ) x * starRingEnd ℂ ((w : E → ℂ) x)‖
            ≤ (eLpNorm (u : E → ℂ) p volume).toReal *
                (eLpNorm (fun x : E ↦ starRingEnd ℂ ((w : E → ℂ) x))
                  p.conjExponent volume).toReal :=
              norm_integral_mul_le_norm_mul_norm hconj hp_ne_top hq_ne_top
                (Lp.memLp u) hw_conj_mem
          _ = ‖u‖ * ‖w‖ := by
              rw [← Lp.norm_def,
                eLpNorm_congr_norm_ae hw_conj_mem.aestronglyMeasurable
                  (Lp.memLp w).aestronglyMeasurable
                  (Eventually.of_forall fun _ ↦ RCLike.norm_conj _),
                ← Lp.norm_def]
          _ = ‖w‖ * ‖u‖ := mul_comm _ _
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := E) ℂ p volume).toLinearMap :=
    SchwartzMap.denseRange_toLpCLM hp_ne_top
  exact congrFun (hdense.equalizer L₁.continuous L₂.continuous (funext hschwartz)) F

/-- **Inequality Eq. (A.2) (`main.tex:1822`)**: if `F ∈ L^p(E)` is a partial majorant of `č` and
`w ∈ R(c)`, then `1 ≤ ‖F‖_{L^p} · ‖w‖_{L^{p'}}`. -/
theorem one_le_norm_mul_of_isPartialMajorant {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp₂ : p ≤ 2) {c : Lp ℂ p.conjExponent (volume : Measure E)}
    {F : Lp ℂ p (volume : Measure E)} (hF : IsPartialMajorant hp₂ c F)
    {w : Lp ℂ p.conjExponent (volume : Measure E)} (hw : w ∈ EuclideanDualSet p c) :
    1 ≤ ‖F‖ * ‖w‖ := by
  obtain ⟨d, hd, hd_supp, hint_eq, hw_ae⟩ := hw
  have hconj : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp.out
  have hp_ne_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hq_ne_top : p.conjExponent ≠ ∞ := by
    have hsub_ne : p - 1 ≠ 0 := (tsub_pos_iff_lt.mpr hp1).ne'
    change 1 + (p - 1)⁻¹ ≠ ∞
    rw [ne_eq, ENNReal.add_eq_top]
    push Not
    exact ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr hsub_ne⟩
  have hparseval := parseval_fourierTransformLp hp1 hp₂ hd hw_ae F
  have hre_le : 1 ≤ (∫ ξ : E, (fourierTransformLp E p hp₂ F : E → ℂ) ξ * (d ξ : ℂ)).re := by
    rw [← hint_eq]
    have hd_memLp : MemLp (fun ξ : E ↦ (d ξ : ℂ)) p volume := hd.memLp_ofReal
    have hint_c := (Lp.memLp (fourierTransformLp E p hp₂ F)).integrable_mul hd_memLp
    have hint1 : Integrable (fun ξ : E ↦ ‖(c : E → ℂ) ξ‖ * d ξ) volume := by
      have h := (Lp.memLp c).integrable_mul hd_memLp
      refine h.norm.congr (Eventually.of_forall fun ξ ↦ ?_)
      simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd.2.1 _)]
    have hint2 : Integrable
        (fun ξ : E ↦ ((fourierTransformLp E p hp₂ F : E → ℂ) ξ * (d ξ : ℂ)).re) volume :=
      Complex.reCLM.integrable_comp hint_c
    have hre_comm : (∫ ξ : E, (fourierTransformLp E p hp₂ F : E → ℂ) ξ * (d ξ : ℂ)).re =
        ∫ ξ : E, ((fourierTransformLp E p hp₂ F : E → ℂ) ξ * (d ξ : ℂ)).re :=
      (Complex.reCLM.integral_comp_comm hint_c).symm
    rw [hre_comm]
    refine integral_mono_ae hint1 hint2 ?_
    filter_upwards [hF, hd_supp] with ξ hξ hξd
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    by_cases hc0 : (c : E → ℂ) ξ = 0
    · simp [hc0, hξd hc0]
    · exact mul_le_mul_of_nonneg_right (hξ hc0).2 (hd.2.1 ξ)
  have hw_conj_mem :
      MemLp (fun x : E ↦ starRingEnd ℂ ((w : E → ℂ) x)) p.conjExponent volume := by
    have hm : AEStronglyMeasurable (fun x : E ↦ starRingEnd ℂ ((w : E → ℂ) x)) volume :=
      Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.memLp w).aestronglyMeasurable
    rw [MemLp, eLpNorm_congr_norm_ae hm (Lp.memLp w).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ RCLike.norm_conj _)]
    exact (Lp.memLp w).eLpNorm_lt_top
  calc 1 ≤ (∫ ξ : E, (fourierTransformLp E p hp₂ F : E → ℂ) ξ * (d ξ : ℂ)).re := hre_le
    _ = (∫ x : E, (F : E → ℂ) x * starRingEnd ℂ ((w : E → ℂ) x)).re := by rw [hparseval]
    _ ≤ ‖∫ x : E, (F : E → ℂ) x * starRingEnd ℂ ((w : E → ℂ) x)‖ := Complex.re_le_norm _
    _ ≤ (eLpNorm (F : E → ℂ) p volume).toReal *
          (eLpNorm (fun x : E ↦ starRingEnd ℂ ((w : E → ℂ) x)) p.conjExponent volume).toReal :=
        norm_integral_mul_le_norm_mul_norm hconj hp_ne_top hq_ne_top (Lp.memLp F) hw_conj_mem
    _ = ‖F‖ * ‖w‖ := by
        rw [← Lp.norm_def,
          eLpNorm_congr_norm_ae hw_conj_mem.aestronglyMeasurable
            (Lp.memLp w).aestronglyMeasurable (Eventually.of_forall fun _ ↦ RCLike.norm_conj _),
          ← Lp.norm_def]

end IntegrabilityAndParseval

section DualSetAndLemmaA2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma two_le_conjExponent_of_le_two {p : ℝ≥0∞} (hp1 : 1 < p) (hp₂ : p ≤ 2) :
    2 ≤ p.conjExponent := by
  have hp_ne_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hsub_ne : p - 1 ≠ 0 := (tsub_pos_iff_lt.mpr hp1).ne'
  have hq_ne_top : p.conjExponent ≠ ∞ := by
    change 1 + (p - 1)⁻¹ ≠ ∞
    rw [ne_eq, ENNReal.add_eq_top]
    push Not
    exact ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr hsub_ne⟩
  rw [← ENNReal.ofReal_toReal hq_ne_top, ← ENNReal.ofReal_ofNat]
  refine ENNReal.ofReal_le_ofReal ?_
  have hq_real : p.conjExponent.toReal = 1 + (p.toReal - 1)⁻¹ := by
    change (1 + (p - 1)⁻¹).toReal = 1 + (p.toReal - 1)⁻¹
    rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.inv_ne_top.mpr hsub_ne),
      ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hp1.le hp_ne_top,
      ENNReal.toReal_one]
  have hp1_r : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_ne_top).mpr hp1
  have hp2_r : p.toReal ≤ 2 := ENNReal.toReal_mono ENNReal.ofNat_ne_top hp₂
  rw [hq_real]
  have hinv : 1 ≤ (p.toReal - 1)⁻¹ :=
    (one_le_inv₀ (by linarith)).mpr (by linarith)
  linarith

lemma two_lt_conjExponent_of_lt_two {p : ℝ≥0∞} (hp1 : 1 < p) (hp₂ : p < 2) :
    2 < p.conjExponent := by
  have hp_ne_top : p ≠ ∞ := (hp₂.trans ENNReal.ofNat_lt_top).ne
  have hsub_ne : p - 1 ≠ 0 := (tsub_pos_iff_lt.mpr hp1).ne'
  have hq_ne_top : p.conjExponent ≠ ∞ := by
    change 1 + (p - 1)⁻¹ ≠ ∞
    rw [ne_eq, ENNReal.add_eq_top]
    push Not
    exact ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr hsub_ne⟩
  rw [← ENNReal.ofReal_toReal hq_ne_top, ← ENNReal.ofReal_ofNat]
  refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_two).mpr ?_
  have hq_real : p.conjExponent.toReal = 1 + (p.toReal - 1)⁻¹ := by
    change (1 + (p - 1)⁻¹).toReal = 1 + (p.toReal - 1)⁻¹
    rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.inv_ne_top.mpr hsub_ne),
      ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hp1.le hp_ne_top,
      ENNReal.toReal_one]
  have hp1_r : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_ne_top).mpr hp1
  have hp2_r : p.toReal < 2 := by
    rw [← ENNReal.toReal_ofNat]
    exact (ENNReal.toReal_lt_toReal hp_ne_top ENNReal.ofNat_ne_top).mpr hp₂
  rw [hq_real]
  have hinv : 1 < (p.toReal - 1)⁻¹ :=
    (one_lt_inv₀ (by linarith)).mpr (by linarith)
  linarith

lemma conjExponent_ne_top_of_one_lt {p : ℝ≥0∞} (hp1 : 1 < p) : p.conjExponent ≠ ∞ := by
  have hsub_ne : p - 1 ≠ 0 := (tsub_pos_iff_lt.mpr hp1).ne'
  change 1 + (p - 1)⁻¹ ≠ ∞
  rw [ne_eq, ENNReal.add_eq_top]
  push Not
  exact ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr hsub_ne⟩

/-- When `1 < p ≤ 2` and `c ∈ L^{p'}(E)` is nonzero (`‖c‖ ≠ 0`), `EuclideanDualSet p c` (`R(c)`)
is nonempty. -/
theorem euclideanDualSet_nonempty {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp1 : 1 < p) (hp₂ : p ≤ 2)
    {c : Lp ℂ p.conjExponent (volume : Measure E)} (hc : ‖c‖ ≠ 0) :
    (EuclideanDualSet p c).Nonempty := by
  have h2le : 2 ≤ p.conjExponent := two_le_conjExponent_of_le_two hp1 hp₂
  have hconj : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp.out
  have hne_ae : ¬((c : E → ℂ) =ᵐ[volume] 0) := by
    intro hae
    apply hc
    rw [Lp.norm_def, eLpNorm_congr_ae hae, eLpNorm_zero, ENNReal.toReal_zero]
  have hex : ∃ (N k : ℕ),
      0 < volume (Metric.closedBall (0 : E) (N + 1 : ℝ) ∩
        {ξ : E | 1 / (k + 1 : ℝ) ≤ ‖(c : E → ℂ) ξ‖}) := by
    by_contra! hall
    have hsub : {ξ : E | (c : E → ℂ) ξ ≠ 0} ⊆
        ⋃ (N : ℕ) (k : ℕ),
          Metric.closedBall (0 : E) (N + 1 : ℝ) ∩
            {ξ : E | 1 / (k + 1 : ℝ) ≤ ‖(c : E → ℂ) ξ‖} := by
      intro ξ hξ
      obtain ⟨N, hN⟩ := exists_nat_ge ‖ξ‖
      obtain ⟨k, hk⟩ := exists_nat_gt (‖(c : E → ℂ) ξ‖⁻¹)
      have hc_pos : 0 < ‖(c : E → ℂ) ξ‖ := norm_pos_iff.mpr hξ
      refine Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩⟩
      · rw [Metric.mem_closedBall, dist_zero_right]; linarith
      · simp only [Set.mem_ofPred_eq, one_div]
        rw [inv_le_comm₀ (Nat.cast_add_one_pos k) hc_pos]
        linarith
    have hnull : volume {ξ : E | (c : E → ℂ) ξ ≠ 0} = 0 :=
      measure_mono_null hsub (measure_iUnion_null fun N ↦ measure_iUnion_null fun k ↦
        le_antisymm (hall N k) (by positivity))
    exact hne_ae (ae_iff.mpr hnull)
  obtain ⟨N, k, hvol_pos⟩ := hex
  obtain ⟨c₀, hc₀_meas, hc₀_ae⟩ := (Lp.memLp c).aestronglyMeasurable
  let A : Set E := Metric.closedBall (0 : E) (N + 1 : ℝ) ∩ {ξ : E | 1 / (k + 1 : ℝ) ≤ ‖c₀ ξ‖}
  have hA_meas : MeasurableSet A :=
    measurableSet_closedBall.inter (measurableSet_le measurable_const hc₀_meas.norm.measurable)
  have hA_fin : volume A < ∞ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_left)
      (ProperSpace.isCompact_closedBall (0 : E) (N + 1 : ℝ)).measure_lt_top
  have hA_pos : 0 < volume A := by
    have hae_set : A =ᵐ[volume]
        Metric.closedBall (0 : E) (N + 1 : ℝ) ∩
          {ξ : E | 1 / (k + 1 : ℝ) ≤ ‖(c : E → ℂ) ξ‖} := by
      filter_upwards [hc₀_ae] with ξ hξ
      simp [A, hξ]
    rwa [measure_congr hae_set]
  let d₀ : E → ℝ := A.indicator (1 : E → ℝ)
  have hd₀ : IsNonnegBoundedCompactFun d₀ := by
    refine ⟨measurable_const.indicator hA_meas,
      fun ξ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ξ,
      ⟨1, fun ξ ↦ by by_cases hξ : ξ ∈ A <;> simp [d₀, hξ]⟩, ?_⟩
    refine (Metric.isBounded_closedBall (x := (0 : E)) (r := (N + 1 : ℝ))).subset ?_
    intro ξ hξ
    by_contra hnot
    exact hξ (Set.indicator_of_notMem (fun hA : ξ ∈ A ↦ hnot hA.1) _)
  let I : ℝ := ∫ ξ : E, ‖(c : E → ℂ) ξ‖ * d₀ ξ
  have hI_pos : 0 < I := by
    have hint1 : Integrable (fun ξ : E ↦ (1 / (k + 1 : ℝ)) * d₀ ξ) volume :=
      hd₀.integrable.const_mul _
    have hint2 : Integrable (fun ξ : E ↦ ‖(c : E → ℂ) ξ‖ * d₀ ξ) volume := by
      have h := (Lp.memLp c).integrable_mul (hd₀.memLp_ofReal (q := p))
      refine h.norm.congr (Eventually.of_forall fun ξ ↦ ?_)
      simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd₀.2.1 _)]
    have hle_int : ∫ ξ : E, (1 / (k + 1 : ℝ)) * d₀ ξ ≤ I := by
      refine integral_mono_ae hint1 hint2 ?_
      filter_upwards [hc₀_ae] with ξ hξ
      by_cases hξA : ξ ∈ A
      · have hlb : 1 / (k + 1 : ℝ) ≤ ‖(c : E → ℂ) ξ‖ := by rw [hξ]; exact hξA.2
        simp only [d₀, Set.indicator_of_mem hξA, Pi.one_apply, mul_one]
        exact hlb
      · simp [d₀, Set.indicator_of_notMem hξA]
    have h1_pos : 0 < ∫ ξ : E, (1 / (k + 1 : ℝ)) * d₀ ξ := by
      rw [integral_const_mul]
      have hd₀_int : ∫ ξ : E, d₀ ξ = volume.real A := by
        change ∫ ξ : E, A.indicator (fun _ : E ↦ (1 : ℝ)) ξ = volume.real A
        rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_one]
      rw [hd₀_int]
      exact mul_pos (by positivity) (ENNReal.toReal_pos hA_pos.ne' hA_fin.ne)
    linarith
  let d : E → ℝ := fun ξ ↦ I⁻¹ * d₀ ξ
  have hd : IsNonnegBoundedCompactFun d := by
    obtain ⟨M₀, hM₀⟩ := hd₀.2.2.1
    refine ⟨hd₀.1.const_mul _, fun ξ ↦ mul_nonneg (inv_nonneg.mpr hI_pos.le) (hd₀.2.1 ξ),
      ⟨I⁻¹ * M₀, fun ξ ↦ mul_le_mul_of_nonneg_left (hM₀ ξ) (inv_nonneg.mpr hI_pos.le)⟩, ?_⟩
    exact hd₀.2.2.2.subset fun ξ hξ h0 ↦ hξ (by simp [d, h0])
  have hd_supp : ∀ᵐ ξ : E, (c : E → ℂ) ξ = 0 → d ξ = 0 := by
    filter_upwards [hc₀_ae] with ξ hξ hc0
    by_cases hξA : ξ ∈ A
    · have hlb : 1 / (k + 1 : ℝ) ≤ ‖c₀ ξ‖ := hξA.2
      rw [← hξ, hc0, norm_zero] at hlb
      linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity]
    · simp [d, d₀, Set.indicator_of_notMem hξA]
  have hd_int1 : ∫ ξ : E, ‖(c : E → ℂ) ξ‖ * d ξ = 1 := by
    have heq : (fun ξ : E ↦ ‖(c : E → ℂ) ξ‖ * d ξ) =
        fun ξ : E ↦ I⁻¹ * (‖(c : E → ℂ) ξ‖ * d₀ ξ) := by
      ext ξ; dsimp [d]; ring
    rw [heq, integral_const_mul, inv_mul_cancel₀ hI_pos.ne']
  let w : Lp ℂ p.conjExponent volume :=
    (hd.memLp_fourierInv h2le).toLp (𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)))
  exact ⟨w, d, hd, hd_supp, hd_int1, MemLp.coeFn_toLp _⟩

/-- `EuclideanDualSet p c` (`R(c)`) is convex. -/
theorem convex_euclideanDualSet (p : ℝ≥0∞) (c : Lp ℂ p.conjExponent (volume : Measure E)) :
    Convex ℝ (EuclideanDualSet p c) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  obtain ⟨d₁, hd₁, hsupp₁, hint₁, hw₁_ae⟩ := hw₁
  obtain ⟨d₂, hd₂, hsupp₂, hint₂, hw₂_ae⟩ := hw₂
  let d : E → ℝ := fun ξ ↦ a * d₁ ξ + b * d₂ ξ
  have hd : IsNonnegBoundedCompactFun d := by
    obtain ⟨M₁, hM₁⟩ := hd₁.2.2.1
    obtain ⟨M₂, hM₂⟩ := hd₂.2.2.1
    refine ⟨(hd₁.1.const_mul a).add (hd₂.1.const_mul b),
      fun ξ ↦ add_nonneg (mul_nonneg ha (hd₁.2.1 ξ)) (mul_nonneg hb (hd₂.2.1 ξ)),
      ⟨a * M₁ + b * M₂, fun ξ ↦ add_le_add (mul_le_mul_of_nonneg_left (hM₁ ξ) ha)
        (mul_le_mul_of_nonneg_left (hM₂ ξ) hb)⟩, ?_⟩
    refine (hd₁.2.2.2.union hd₂.2.2.2).subset fun ξ hξ ↦ ?_
    by_contra hnot
    rw [Set.mem_union, not_or, Function.notMem_support, Function.notMem_support] at hnot
    exact hξ (by simp [d, hnot.1, hnot.2])
  have hd_supp : ∀ᵐ ξ : E, (c : E → ℂ) ξ = 0 → d ξ = 0 := by
    filter_upwards [hsupp₁, hsupp₂] with ξ h1 h2 hc0
    simp [d, h1 hc0, h2 hc0]
  have hd_int : ∫ ξ : E, ‖(c : E → ℂ) ξ‖ * d ξ = 1 := by
    have hint_c1 : Integrable (fun ξ : E ↦ ‖(c : E → ℂ) ξ‖ * d₁ ξ) volume := by
      have h := (Lp.memLp c).integrable_mul (hd₁.memLp_ofReal (q := (p.conjExponent).conjExponent))
      refine h.norm.congr (Eventually.of_forall fun ξ ↦ ?_)
      simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd₁.2.1 _)]
    have hint_c2 : Integrable (fun ξ : E ↦ ‖(c : E → ℂ) ξ‖ * d₂ ξ) volume := by
      have h := (Lp.memLp c).integrable_mul (hd₂.memLp_ofReal (q := (p.conjExponent).conjExponent))
      refine h.norm.congr (Eventually.of_forall fun ξ ↦ ?_)
      simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd₂.2.1 _)]
    have heq : (fun ξ : E ↦ ‖(c : E → ℂ) ξ‖ * d ξ) =
        fun ξ : E ↦ a * (‖(c : E → ℂ) ξ‖ * d₁ ξ) + b * (‖(c : E → ℂ) ξ‖ * d₂ ξ) := by
      ext ξ; dsimp [d]; ring
    rw [heq, integral_add (hint_c1.const_mul a) (hint_c2.const_mul b),
      integral_const_mul, integral_const_mul, hint₁, hint₂]
    linarith
  have hw_ae : ((a • w₁ + b • w₂ : Lp ℂ p.conjExponent volume) : E → ℂ) =ᵐ[volume]
      𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) := by
    have hfour_lin : 𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) =
        fun x : E ↦ (a : ℂ) * 𝓕⁻ (fun ξ : E ↦ (d₁ ξ : ℂ)) x +
          (b : ℂ) * 𝓕⁻ (fun ξ : E ↦ (d₂ ξ : ℂ)) x := by
      ext x
      rw [Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq]
      have hchar_cont : Continuous (fun ξ : E ↦ (Real.fourierChar ⟪ξ, x⟫ : ℂ)) :=
        continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_inner.comp (continuous_id.prodMk continuous_const)))
      have h1 : Integrable
          (fun ξ : E ↦ (a : ℂ) * ((Real.fourierChar ⟪ξ, x⟫ : ℂ) * (d₁ ξ : ℂ))) volume := by
        refine Integrable.mono' (hd₁.integrable_ofReal.norm.const_mul ‖(a : ℂ)‖) ?_ ?_
        · exact (hchar_cont.aestronglyMeasurable.mul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable
              hd₁.1.aestronglyMeasurable)).const_mul _
        · refine Eventually.of_forall fun ξ ↦ ?_
          rw [norm_mul, norm_mul, mem_sphere_zero_iff_norm.mp (Real.fourierChar _).2, one_mul]
      have h2 : Integrable
          (fun ξ : E ↦ (b : ℂ) * ((Real.fourierChar ⟪ξ, x⟫ : ℂ) * (d₂ ξ : ℂ))) volume := by
        refine Integrable.mono' (hd₂.integrable_ofReal.norm.const_mul ‖(b : ℂ)‖) ?_ ?_
        · exact (hchar_cont.aestronglyMeasurable.mul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable
              hd₂.1.aestronglyMeasurable)).const_mul _
        · refine Eventually.of_forall fun ξ ↦ ?_
          rw [norm_mul, norm_mul, mem_sphere_zero_iff_norm.mp (Real.fourierChar _).2, one_mul]
      change (∫ ξ : E, (Real.fourierChar ⟪ξ, x⟫ : ℂ) * (d ξ : ℂ)) =
        (a : ℂ) * (∫ ξ : E, (Real.fourierChar ⟪ξ, x⟫ : ℂ) * (d₁ ξ : ℂ)) +
          (b : ℂ) * (∫ ξ : E, (Real.fourierChar ⟪ξ, x⟫ : ℂ) * (d₂ ξ : ℂ))
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp [d]
      simp only [Complex.ofReal_add, Complex.ofReal_mul]
      ring
    rw [hfour_lin]
    filter_upwards [Lp.coeFn_add (a • w₁) (b • w₂), Lp.coeFn_smul a w₁, Lp.coeFn_smul b w₂,
      hw₁_ae, hw₂_ae] with x hadd hsm1 hsm2 hw1 hw2
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul] at hadd hsm1 hsm2 ⊢
    rw [hadd, hsm1, hsm2, hw1, hw2]
  exact ⟨d, hd, hd_supp, hd_int, hw_ae⟩

/-- Existence and uniqueness of the element `h ∈ closure (EuclideanDualSet p c)` of minimal
`L^{p'}` norm `‖h‖ = euclideanDualInf p c` via uniform convexity of `L^{p'}(E)` (`1 < p < 2`). -/
theorem existsUnique_norm_minimizer_closure_euclideanDualSet {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp₂ : p < 2) {c : Lp ℂ p.conjExponent (volume : Measure E)} (hc : ‖c‖ ≠ 0) :
    ∃! h : Lp ℂ p.conjExponent (volume : Measure E),
      h ∈ closure (EuclideanDualSet p c) ∧
      (∀ w ∈ closure (EuclideanDualSet p c), ‖h‖ ≤ ‖w‖) ∧
      ‖h‖ = euclideanDualInf p c := by
  have h2lt : 2 < p.conjExponent := two_lt_conjExponent_of_lt_two hp1 hp₂
  have h1lt : 1 < p.conjExponent := ENNReal.one_lt_two.trans h2lt
  have hq_top : p.conjExponent ≠ ∞ := conjExponent_ne_top_of_one_lt hp1
  let : UniformConvexSpace (Lp ℂ p.conjExponent (volume : Measure E)) :=
    Lp.uniformConvexSpace h1lt hq_top
  have hne : (EuclideanDualSet p c).Nonempty := euclideanDualSet_nonempty hp1 hp₂.le hc
  let S_vals : Set ℝ := (fun w : Lp ℂ p.conjExponent volume ↦ ‖w‖) '' EuclideanDualSet p c
  have hS_ne : S_vals.Nonempty := hne.image _
  have hS_bdd : BddBelow S_vals := ⟨0, by
    intro y hy
    rcases hy with ⟨w, _, rfl⟩
    exact norm_nonneg w⟩
  set K : ℝ := euclideanDualInf p c
  have hK_nonneg : 0 ≤ K := le_csInf hS_ne fun _ ⟨w, _, hw⟩ ↦ hw ▸ norm_nonneg w
  have hconv_cl : Convex ℝ (closure (EuclideanDualSet p c)) := (convex_euclideanDualSet p c).closure
  have hK_le_cl : ∀ w ∈ closure (EuclideanDualSet p c), K ≤ ‖w‖ := by
    intro w hw
    rw [mem_closure_iff_seq_limit] at hw
    obtain ⟨u, hu_mem, hu_tend⟩ := hw
    have hnorm_tend : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 ‖w‖) :=
      continuous_norm.continuousAt.tendsto.comp hu_tend
    refine ge_of_tendsto' (f := fun n ↦ ‖u n‖) (a := ‖w‖) hnorm_tend fun n ↦ ?_
    exact csInf_le hS_bdd ⟨u n, hu_mem n, rfl⟩
  -- Minimizing sequence in `EuclideanDualSet p c` is Cauchy by uniform convexity
  choose u hu_mem hu_lt using fun n : ℕ ↦
    exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right K (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)))
  choose w hw_mem hw_norm using fun n : ℕ ↦ hu_mem n
  have hu_tend_K : Tendsto (fun n : ℕ ↦ ‖w n‖) atTop (𝓝 K) := by
    rw [← add_zero K]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x := K)).add (tendsto_one_div_add_atTop_nhds_zero_nat))
      (fun n ↦ ?_)
      (fun n ↦ ?_)
    · rw [add_zero]
      exact csInf_le hS_bdd ⟨w n, hw_mem n, rfl⟩
    · have hwn : ‖w n‖ = u n := hw_norm n
      exact (hwn ▸ hu_lt n).le
  have h_cauchy : CauchySeq w := by
    by_cases hK0 : K = 0
    · rw [Metric.cauchySeq_iff]
      intro ε hε
      have h0 : Tendsto (fun n : ℕ ↦ ‖w n‖) atTop (𝓝 0) := hK0 ▸ hu_tend_K
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 (ε / 2) (half_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hm' := hN m hm
      have hn' := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm' hn'
      calc dist (w m) (w n) ≤ ‖w m‖ + ‖w n‖ := dist_le_norm_add_norm _ _
        _ < ε / 2 + ε / 2 := add_lt_add hm' hn'
        _ = ε := add_halves ε
    · have hK_pos : 0 < K := lt_of_le_of_ne hK_nonneg (Ne.symm hK0)
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, huc⟩ := UniformConvexSpace.uniform_convex
        (E := Lp ℂ p.conjExponent (volume : Measure E)) (div_pos hε (by linarith : 0 < 4 * K))
      set η : ℝ := min (K / 2) (min (ε / 8) ((δ / 4) * K))
      have hη_pos : 0 < η := lt_min (half_pos hK_pos)
        (lt_min (by positivity) (mul_pos (by positivity) hK_pos))
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_tend_K η hη_pos
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hm_lt : ‖w m‖ < K + η := by
        have h1 := hN m hm
        rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).2]
      have hn_lt : ‖w n‖ < K + η := by
        have h1 := hN n hn
        rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).2]
      have hm_ge : K ≤ ‖w m‖ := csInf_le hS_bdd ⟨w m, hw_mem m, rfl⟩
      have hn_ge : K ≤ ‖w n‖ := csInf_le hS_bdd ⟨w n, hw_mem n, rfl⟩
      have hm_pos : 0 < ‖w m‖ := lt_of_lt_of_le hK_pos hm_ge
      have hn_pos : 0 < ‖w n‖ := lt_of_lt_of_le hK_pos hn_ge
      have hmid_mem : ((1 / 2 : ℝ) • w m + (1 / 2 : ℝ) • w n) ∈ EuclideanDualSet p c :=
        (convex_euclideanDualSet p c) (hw_mem m) (hw_mem n)
          (by norm_num) (by norm_num) (by norm_num)
      have hmid_ge : K ≤ ‖(1 / 2 : ℝ) • w m + (1 / 2 : ℝ) • w n‖ :=
        csInf_le hS_bdd ⟨_, hmid_mem, rfl⟩
      by_contra! hdist_ge
      let xm : Lp ℂ p.conjExponent volume := ‖w m‖⁻¹ • w m
      let xn : Lp ℂ p.conjExponent volume := ‖w n‖⁻¹ • w n
      have hxm_norm : ‖xm‖ = 1 := by
        dsimp [xm]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), inv_mul_cancel₀ hm_pos.ne']
      have hxn_norm : ‖xn‖ = 1 := by
        dsimp [xn]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_cancel₀ hn_pos.ne']
      have hη_le1 : η ≤ K / 2 := min_le_left _ _
      have hη_le2 : η ≤ ε / 8 := (min_le_right _ _).trans (min_le_left _ _)
      have hη_le3 : η ≤ (δ / 4) * K := (min_le_right _ _).trans (min_le_right _ _)
      have hdiff_m : ‖xm - K⁻¹ • w m‖ < η / K := by
        have heq : xm - K⁻¹ • w m = (‖w m‖⁻¹ - K⁻¹) • w m := by dsimp [xm]; module
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonpos
          (sub_nonpos.mpr ((inv_le_inv₀ hm_pos hK_pos).mpr hm_ge)), neg_sub]
        have hcalc : (K⁻¹ - ‖w m‖⁻¹) * ‖w m‖ = (‖w m‖ - K) / K := by
          field_simp [hm_pos.ne', hK_pos.ne']
        rw [hcalc]
        exact div_lt_div_of_pos_right (by linarith) hK_pos
      have hdiff_n : ‖K⁻¹ • w n - xn‖ < η / K := by
        have heq : K⁻¹ • w n - xn = (K⁻¹ - ‖w n‖⁻¹) • w n := by dsimp [xn]; module
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg
          (sub_nonneg.mpr ((inv_le_inv₀ hn_pos hK_pos).mpr hn_ge))]
        have hcalc : (K⁻¹ - ‖w n‖⁻¹) * ‖w n‖ = (‖w n‖ - K) / K := by
          field_simp [hn_pos.ne', hK_pos.ne']
        rw [hcalc]
        exact div_lt_div_of_pos_right (by linarith) hK_pos
      have hmid_diff : ‖K⁻¹ • (w m - w n)‖ ≤ ‖xm - xn‖ + 2 * (η / K) := by
        have hsplit : K⁻¹ • (w m - w n) =
            (K⁻¹ • w m - xm) + ((xm - xn) + (xn - K⁻¹ • w n)) := by module
        have hrev1 : ‖K⁻¹ • w m - xm‖ = ‖xm - K⁻¹ • w m‖ := norm_sub_rev _ _
        have hrev2 : ‖xn - K⁻¹ • w n‖ = ‖K⁻¹ • w n - xn‖ := norm_sub_rev _ _
        calc ‖K⁻¹ • (w m - w n)‖
            ≤ ‖K⁻¹ • w m - xm‖ + ‖(xm - xn) + (xn - K⁻¹ • w n)‖ := by
              rw [hsplit]; exact norm_add_le _ _
          _ ≤ ‖xm - K⁻¹ • w m‖ + (‖xm - xn‖ + ‖K⁻¹ • w n - xn‖) := by
              rw [hrev1, ← hrev2]
              exact add_le_add_right (norm_add_le _ _) _
          _ ≤ η / K + (‖xm - xn‖ + η / K) :=
              add_le_add hdiff_m.le (add_le_add_right hdiff_n.le _)
          _ = ‖xm - xn‖ + 2 * (η / K) := by ring
      have hK_dist : ε / K ≤ ‖K⁻¹ • (w m - w n)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hK_pos.le),
          ← dist_eq_norm, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hdist_ge (inv_nonneg.mpr hK_pos.le)
      have hdiff_gt : ε / (4 * K) ≤ ‖xm - xn‖ := by
        have h2η : 2 * (η / K) ≤ ε / (4 * K) := by
          calc 2 * (η / K) ≤ 2 * ((ε / 8) / K) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hη_le2 hK_pos.le) (by norm_num)
            _ = ε / (4 * K) := by ring
        have hquarter : (4 * K)⁻¹ * ε + (4 * K)⁻¹ * ε < K⁻¹ * ε := by
          rw [mul_inv]
          nlinarith [inv_pos.mpr hK_pos, hε]
        simp only [div_eq_inv_mul] at hmid_diff hK_dist h2η ⊢
        linarith
      have hsum_le := huc hxm_norm hxn_norm hdiff_gt
      have hmid_scale : ‖(1 / 2 : ℝ) • w m + (1 / 2 : ℝ) • w n‖ ≤
          (1 / 2 : ℝ) * (K + η) * ‖xm + xn‖ + (1 / 2 : ℝ) * η := by
        have hsplit2 : (1 / 2 : ℝ) • w m + (1 / 2 : ℝ) • w n =
            ((1 / 2 : ℝ) * ‖w m‖) • (xm + xn) +
              ((1 / 2 : ℝ) * (‖w n‖ - ‖w m‖)) • xn := by
          have hwm_eq : ‖w m‖ • xm = w m := smul_inv_smul₀ hm_pos.ne' _
          have hwn_eq : ‖w n‖ • xn = w n := smul_inv_smul₀ hn_pos.ne' _
          calc (1 / 2 : ℝ) • w m + (1 / 2 : ℝ) • w n
              = (1 / 2 : ℝ) • (‖w m‖ • xm) + (1 / 2 : ℝ) • (‖w n‖ • xn) := by
                rw [hwm_eq, hwn_eq]
            _ = ((1 / 2 : ℝ) * ‖w m‖) • (xm + xn) +
                  ((1 / 2 : ℝ) * (‖w n‖ - ‖w m‖)) • xn := by module
        calc ‖(1 / 2 : ℝ) • w m + (1 / 2 : ℝ) • w n‖
            ≤ ‖((1 / 2 : ℝ) * ‖w m‖) • (xm + xn)‖ +
                ‖((1 / 2 : ℝ) * (‖w n‖ - ‖w m‖)) • xn‖ := by
              rw [hsplit2]; exact norm_add_le _ _
          _ = (1 / 2 : ℝ) * ‖w m‖ * ‖xm + xn‖ +
                (1 / 2 : ℝ) * |‖w n‖ - ‖w m‖| * ‖xn‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
                Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          _ ≤ (1 / 2 : ℝ) * (K + η) * ‖xm + xn‖ + (1 / 2 : ℝ) * η * 1 := by
              rw [hxn_norm]
              refine add_le_add
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hm_lt.le (by norm_num)) (norm_nonneg _))
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num))
                  zero_le_one)
          _ = (1 / 2 : ℝ) * (K + η) * ‖xm + xn‖ + (1 / 2 : ℝ) * η := by ring
      have hbad : (1 / 2 : ℝ) * (K + η) * (2 - δ) + (1 / 2 : ℝ) * η < K := by
        have hδ_lt2 : δ ≤ 2 := by
          have := hsum_le
          linarith [norm_nonneg (xm + xn)]
        nlinarith
      have hmul_le : (1 / 2 : ℝ) * (K + η) * ‖xm + xn‖ ≤ (1 / 2 : ℝ) * (K + η) * (2 - δ) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      linarith
  obtain ⟨h, hh_tend⟩ := cauchySeq_tendsto_of_complete h_cauchy
  have hh_cl : h ∈ closure (EuclideanDualSet p c) :=
    mem_closure_of_tendsto hh_tend (Eventually.of_forall hw_mem)
  have hh_norm : ‖h‖ = K :=
    tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp hh_tend) hu_tend_K
  refine ⟨h, ⟨hh_cl, fun w hw ↦ hh_norm.symm ▸ hK_le_cl w hw, hh_norm⟩, ?_⟩
  rintro h' ⟨hh'_cl, _, hh'_norm⟩
  by_contra! hne_h
  have hmid_cl : ((1 / 2 : ℝ) • h + (1 / 2 : ℝ) • h') ∈ closure (EuclideanDualSet p c) :=
    hconv_cl hh_cl hh'_cl (by norm_num) (by norm_num) (by norm_num)
  have hmid_ge : K ≤ ‖(1 / 2 : ℝ) • h + (1 / 2 : ℝ) • h'‖ := hK_le_cl _ hmid_cl
  have hK_pos : 0 < K := by
    by_contra! hle0
    have hK0 : K = 0 := le_antisymm hle0 hK_nonneg
    have hh0 : h = 0 := norm_eq_zero.mp (hh_norm.trans hK0)
    have hh'0 : h' = 0 := norm_eq_zero.mp (hh'_norm.trans hK0)
    exact hne_h (hh'0.trans hh0.symm)
  have hdiff_pos : 0 < ‖K⁻¹ • h - K⁻¹ • h'‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hK_pos.le)]
    exact mul_pos (inv_pos.mpr hK_pos) (norm_sub_pos_iff.mpr (Ne.symm hne_h))
  obtain ⟨δ, hδ_pos, huc⟩ := UniformConvexSpace.uniform_convex
    (E := Lp ℂ p.conjExponent (volume : Measure E)) hdiff_pos
  have hsum_le := huc
    (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hK_pos.le), hh_norm,
        inv_mul_cancel₀ hK_pos.ne'])
    (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hK_pos.le), hh'_norm,
        inv_mul_cancel₀ hK_pos.ne'])
    le_rfl
  have hmid_eq : (1 / 2 : ℝ) • (K⁻¹ • h + K⁻¹ • h') =
      K⁻¹ • ((1 / 2 : ℝ) • h + (1 / 2 : ℝ) • h') := by module
  have hmid_lt : ‖(1 / 2 : ℝ) • (K⁻¹ • h + K⁻¹ • h')‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  rw [hmid_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hK_pos.le),
    inv_mul_lt_iff₀ hK_pos, mul_one] at hmid_lt
  linarith

/-- For every `h ∈ closure (EuclideanDualSet p c)`, the distributional support of `𝓕 h` is
included in the distributional support of `c` (Appendix A, Lemma A.2, `main.tex:1761`). -/
theorem dsupport_fourier_subset_of_mem_closure_euclideanDualSet {p : ℝ≥0∞} [_hp : Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp₂ : p ≤ 2) {c : Lp ℂ p.conjExponent (volume : Measure E)}
    {h : Lp ℂ p.conjExponent (volume : Measure E)}
    (hh : h ∈ closure (EuclideanDualSet p c)) :
    Distribution.dsupport (𝓕 (Lp.toTemperedDistribution h) : 𝓢'(E, ℂ)) ⊆
      Distribution.dsupport (Lp.toTemperedDistribution c : 𝓢'(E, ℂ)) := by
  have h2le : 2 ≤ p.conjExponent := two_le_conjExponent_of_le_two hp1 hp₂
  have h1le_q : (1 : ℝ≥0∞) ≤ p.conjExponent := one_le_two.trans h2le
  have : Fact (1 ≤ p.conjExponent) := ⟨h1le_q⟩
  have hp_ne_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hq_top : p.conjExponent ≠ ∞ := conjExponent_ne_top_of_one_lt hp1
  have hconj : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp1.le
  refine compl_subset_compl.1 fun x hx ↦ ?_
  rw [mem_compl_iff, notMem_dsupport_iff] at hx ⊢
  obtain ⟨U, hcU, hU_open, hxU⟩ := hx
  refine ⟨U, ?_, hU_open, hxU⟩
  intro φ hφ_supp
  -- First show `c =ᵐ 0` on `U`
  have hc_ae_U : ∀ᵐ ξ : E, ξ ∈ U → (c : E → ℂ) ξ = 0 := by
    refine hU_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp c).locallyIntegrable h1le_q).locallyIntegrableOn (s := U))
      fun g hg_diff hg_supp hg_U ↦ ?_
    let ψ₀ : 𝓓^{⊤}((⊤ : TopologicalSpace.Opens E), ℂ) :=
      { toFun := fun ξ ↦ (g ξ : ℂ)
        contDiff' := Complex.ofRealCLM.contDiff.comp hg_diff
        hasCompactSupport' := hg_supp.comp_left Complex.ofReal_zero
        tsupport_subset' := Set.subset_univ _ }
    let ψ : 𝓢(E, ℂ) := ψ₀.hasCompactSupport.toSchwartzMap ψ₀.contDiff
    have hψ_supp : tsupport ψ ⊆ U := by
      have hts : tsupport (ψ : E → ℂ) = tsupport (ψ₀ : E → ℂ) := rfl
      rw [hts]
      exact (tsupport_comp_subset (g := Complex.ofRealCLM) Complex.ofReal_zero g).trans hg_U
    have h0 := hcU ψ hψ_supp
    rw [Lp.toTemperedDistribution_apply] at h0
    have hψ_eq : ∀ ξ : E, ψ ξ = (g ξ : ℂ) := fun _ ↦ rfl
    simp_rw [hψ_eq, smul_eq_mul] at h0
    exact h0
  -- Next show `(𝓕 (Lp.toTemperedDistribution w)) φ = 0` for every `w ∈ EuclideanDualSet p c`
  have hw_vanish : ∀ w ∈ EuclideanDualSet p c,
      (𝓕 (Lp.toTemperedDistribution w) : 𝓢'(E, ℂ)) φ = 0 := by
    intro w hw
    obtain ⟨d, hd, hd_supp, _, hw_ae⟩ := hw
    have hpair : ∀ ψ : 𝓢(E, ℂ),
        (𝓕 (Lp.toTemperedDistribution w) : 𝓢'(E, ℂ)) ψ = ∫ ξ : E, ψ ξ * (d ξ : ℂ) := by
      intro ψ
      rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
      have hw_int : ∫ x : E, (𝓕 ψ) x • (w : E → ℂ) x =
          ∫ x : E, (𝓕 ψ) x • 𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) x :=
        integral_congr_ae (hw_ae.mono fun y hy ↦ by dsimp only; rw [hy])
      rw [hw_int, SchwartzMap.fourier_coe]
      have hneg_fourier : ∀ y : E,
          𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) y = 𝓕 (fun ξ : E ↦ (d ξ : ℂ)) (-y) := by
        intro y
        rw [Real.fourierInv_eq, Real.fourier_eq]
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        simp [inner_neg_right]
      simp_rw [smul_eq_mul, hneg_fourier]
      have hchg := integral_neg_eq_self (μ := volume)
        (fun y : E ↦ (𝓕 (ψ : E → ℂ)) (-y) * 𝓕 (fun ξ : E ↦ (d ξ : ℂ)) y)
      simp_rw [neg_neg] at hchg
      rw [hchg]
      have hL : Continuous fun p : E × E ↦ (innerₗ E) p.1 p.2 := by
        simp only [innerₗ_apply_apply]; fun_prop
      have hfub := VectorFourier.integral_fourierIntegral_smul_eq_flip
        Real.continuous_fourierChar hL
        ((Measure.measurePreserving_neg (volume : Measure E)).integrable_comp_of_integrable
          ((𝓕 ψ).integrable (μ := volume)))
        hd.integrable_ofReal
      rw [flip_innerₗ] at hfub
      have hfour_inv : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E)
          (⇑(𝓕 ψ : 𝓢(E, ℂ)) ∘ Neg.neg) = (ψ : E → ℂ) := by
        ext ξ
        have h1 : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E)
            (⇑(𝓕 ψ : 𝓢(E, ℂ)) ∘ Neg.neg) ξ = (𝓕⁻ (𝓕 (ψ : E → ℂ))) ξ := by
          rw [Real.fourierInv_eq, SchwartzMap.fourier_coe]
          change ∫ y : E, Real.fourierChar (-⟪y, ξ⟫) • 𝓕 (ψ : E → ℂ) (-y) =
            ∫ y : E, Real.fourierChar ⟪y, ξ⟫ • 𝓕 (ψ : E → ℂ) y
          have hchg2 := integral_neg_eq_self (μ := volume)
            (fun y : E ↦ Real.fourierChar ⟪y, ξ⟫ • 𝓕 (ψ : E → ℂ) y)
          rw [← hchg2]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          simp [inner_neg_left]
        rw [h1, ψ.continuous.fourierInv_fourier_eq
          (ψ.integrable (μ := volume)) ((𝓕 ψ).integrable (μ := volume))]
      rw [hfour_inv] at hfub
      simp_rw [Function.comp_apply, SchwartzMap.fourier_coe,
        smul_eq_mul, mul_comm _ (d _ : ℂ), mul_comm (d _ : ℂ) (ψ _)] at hfub
      exact hfub.symm
    rw [hpair φ]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hc_ae_U, hd_supp] with ξ hξU hξd
    by_cases hξ_in : ξ ∈ U
    · simp [hξd (hξU hξ_in)]
    · have hφ0 : φ ξ = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hξ_in (hφ_supp hmem)
      simp [hφ0]
  rw [mem_closure_iff_seq_limit] at hh
  obtain ⟨u, hu_mem, hu_tend⟩ := hh
  have htend_eval : Tendsto
      (fun n : ℕ ↦ (𝓕 (Lp.toTemperedDistribution (u n)) : 𝓢'(E, ℂ)) φ)
      atTop (𝓝 ((𝓕 (Lp.toTemperedDistribution h) : 𝓢'(E, ℂ)) φ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set C : ℝ := ‖(𝓕 φ).toLp p volume‖
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_tend (ε / (C + 1)) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, TemperedDistribution.fourier_apply, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply,
      ← integral_sub
        (((𝓕 φ).memLp p volume).integrable_mul (Lp.memLp (u n)))
        (((𝓕 φ).memLp p volume).integrable_mul (Lp.memLp h))]
    have hsub_ae : ∀ᵐ y : E,
        (𝓕 φ) y • (u n : E → ℂ) y - (𝓕 φ) y • (h : E → ℂ) y =
          (𝓕 φ) y * ((u n - h : Lp ℂ p.conjExponent volume) : E → ℂ) y := by
      filter_upwards [Lp.coeFn_sub (u n) h] with y hy
      rw [hy, Pi.sub_apply, smul_eq_mul, smul_eq_mul, mul_sub]
    rw [integral_congr_ae hsub_ae]
    have hle := norm_integral_mul_le_norm_mul_norm hconj hp_ne_top hq_top
      ((𝓕 φ).memLp p volume) (Lp.memLp (u n - h))
    rw [← Lp.norm_toLp ((𝓕 φ : 𝓢(E, ℂ)) : E → ℂ) ((𝓕 φ).memLp p volume), ← Lp.norm_def] at hle
    have hdist_lt : ‖u n - h‖ < ε / (C + 1) := by
      simpa [dist_eq_norm] using hN n hn
    calc ‖∫ y : E, (𝓕 φ) y * ((u n - h : Lp ℂ p.conjExponent volume) : E → ℂ) y‖
        ≤ C * ‖u n - h‖ := hle
      _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hdist_lt.le (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one C) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hzero_seq : ∀ n : ℕ, (𝓕 (Lp.toTemperedDistribution (u n)) : 𝓢'(E, ℂ)) φ = 0 :=
    fun n ↦ hw_vanish (u n) (hu_mem n)
  simp_rw [hzero_seq] at htend_eval
  exact (tendsto_const_nhds_iff.mp htend_eval).symm

lemma conjExponent_toReal_sub_one_mul {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    (p.conjExponent.toReal - 1) * p.toReal = p.conjExponent.toReal := by
  have hsub_ne : p - 1 ≠ 0 := (tsub_pos_iff_lt.mpr hp1).ne'
  have hp1_r : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1
  have hq_real : p.conjExponent.toReal = 1 + (p.toReal - 1)⁻¹ := by
    change (1 + (p - 1)⁻¹).toReal = 1 + (p.toReal - 1)⁻¹
    rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.inv_ne_top.mpr hsub_ne),
      ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hp1.le hp_top,
      ENNReal.toReal_one]
  rw [hq_real]
  have hp_sub_ne : p.toReal - 1 ≠ 0 := by linarith
  field_simp [hp_sub_ne]
  ring

lemma memLp_lpDualConjugate {p : ℝ≥0∞} (hp1 : 1 < p) (hp₂ : p ≤ 2)
    (h : Lp ℂ p.conjExponent (volume : Measure E)) :
    MemLp (fun x : E ↦ lpDualConjugate p.conjExponent.toReal ((h : E → ℂ) x)) p volume := by
  have h2le : 2 ≤ p.conjExponent := two_le_conjExponent_of_le_two hp1 hp₂
  have hq_top : p.conjExponent ≠ ∞ := conjExponent_ne_top_of_one_lt hp1
  have hp_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hp_zero : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq_ge2 : 2 ≤ p.conjExponent.toReal := ENNReal.toReal_mono hq_top h2le
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_zero hp_top
  have hrel : (p.conjExponent.toReal - 1) * p.toReal = p.conjExponent.toReal :=
    conjExponent_toReal_sub_one_mul hp1 hp_top
  have hmeas : AEStronglyMeasurable
      (fun x : E ↦ lpDualConjugate p.conjExponent.toReal ((h : E → ℂ) x)) volume := by
    have hm1 : Measurable (fun z : ℂ ↦ lpDualConjugate p.conjExponent.toReal z) := by
      unfold lpDualConjugate
      refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
      exact (Complex.measurable_ofReal.comp
        (measurable_norm.pow_const _)).mul measurable_id
    exact (Measurable.comp_aemeasurable hm1 (Lp.memLp h).aemeasurable).aestronglyMeasurable
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_zero hp_top hmeas]
  have hdom : ∀ x : E, ‖lpDualConjugate p.conjExponent.toReal ((h : E → ℂ) x)‖ₑ ^ p.toReal =
      ‖(h : E → ℂ) x‖ₑ ^ p.conjExponent.toReal := by
    intro x
    unfold lpDualConjugate
    split_ifs with hx0
    · simp [hx0, ENNReal.zero_rpow_of_pos hp_pos,
        ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < p.conjExponent.toReal)]
    · have hpos : 0 < ‖(h : E → ℂ) x‖ := norm_pos_iff.mpr hx0
      have hnorm_eq : ‖((‖(h : E → ℂ) x‖ ^ (p.conjExponent.toReal - 2) : ℝ) : ℂ) *
          (h : E → ℂ) x‖ = ‖(h : E → ℂ) x‖ ^ (p.conjExponent.toReal - 1) := by
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_add_one hpos.ne']
        congr 1; ring
      rw [← ofReal_norm, ← ofReal_norm, hnorm_eq,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hp_pos.le,
        ← Real.rpow_mul (norm_nonneg _), hrel,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
  simp_rw [hdom]
  have hq_zero : p.conjExponent ≠ 0 := (zero_lt_two.trans_le h2le).ne'
  exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    hq_zero hq_top (Lp.memLp h).aestronglyMeasurable).mp (Lp.memLp h).eLpNorm_lt_top

/-- For `1 < p ≤ 2` (`2 ≤ q := p.conjExponent < ∞`), the duality conjugate map
`h ↦ h |h|^{q - 2}` maps `L^q(E)` into `L^p(E)` with `‖k‖_p = ‖h‖_q^{q - 1}`. -/
def lpDualConjugateLp {p : ℝ≥0∞} [_hp : Fact (1 ≤ p)] (hp1 : 1 < p) (hp₂ : p ≤ 2)
    (h : Lp ℂ p.conjExponent (volume : Measure E)) : Lp ℂ p (volume : Measure E) :=
  (memLp_lpDualConjugate hp1 hp₂ h).toLp _

theorem coeFn_lpDualConjugateLp {p : ℝ≥0∞} [_hp : Fact (1 ≤ p)] (hp1 : 1 < p) (hp₂ : p ≤ 2)
    (h : Lp ℂ p.conjExponent (volume : Measure E)) :
    (lpDualConjugateLp hp1 hp₂ h : E → ℂ) =ᵐ[volume]
      fun x : E ↦ lpDualConjugate p.conjExponent.toReal ((h : E → ℂ) x) :=
  (memLp_lpDualConjugate hp1 hp₂ h).coeFn_toLp

theorem norm_lpDualConjugateLp {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp1 : 1 < p) (hp₂ : p ≤ 2)
    (h : Lp ℂ p.conjExponent (volume : Measure E)) :
    ‖lpDualConjugateLp hp1 hp₂ h‖ = ‖h‖ ^ (p.conjExponent.toReal - 1) := by
  have h2le : 2 ≤ p.conjExponent := two_le_conjExponent_of_le_two hp1 hp₂
  have hq_top : p.conjExponent ≠ ∞ := conjExponent_ne_top_of_one_lt hp1
  have hq_zero : p.conjExponent ≠ 0 := (zero_lt_two.trans_le h2le).ne'
  have hp_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hp_zero : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq_ge2 : 2 ≤ p.conjExponent.toReal := ENNReal.toReal_mono hq_top h2le
  have hq_pos : 0 < p.conjExponent.toReal := zero_lt_two.trans_le hq_ge2
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_zero hp_top
  have hrel : (p.conjExponent.toReal - 1) * p.toReal = p.conjExponent.toReal :=
    conjExponent_toReal_sub_one_mul hp1 hp_top
  have hdom : ∀ x : E, ‖lpDualConjugate p.conjExponent.toReal ((h : E → ℂ) x)‖ ^ p.toReal =
      ‖(h : E → ℂ) x‖ ^ p.conjExponent.toReal := by
    intro x
    unfold lpDualConjugate
    split_ifs with hx0
    · simp [hx0, Real.zero_rpow hp_pos.ne', Real.zero_rpow hq_pos.ne']
    · have hpos : 0 < ‖(h : E → ℂ) x‖ := norm_pos_iff.mpr hx0
      have hnorm_eq : ‖((‖(h : E → ℂ) x‖ ^ (p.conjExponent.toReal - 2) : ℝ) : ℂ) *
          (h : E → ℂ) x‖ = ‖(h : E → ℂ) x‖ ^ (p.conjExponent.toReal - 1) := by
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_add_one hpos.ne']
        congr 1; ring
      rw [hnorm_eq, ← Real.rpow_mul (norm_nonneg _), hrel]
  have hlhs := congrArg ENNReal.toReal
    ((Lp.memLp (lpDualConjugateLp hp1 hp₂ h)).eLpNorm_eq_integral_rpow_norm hp_zero hp_top)
  have hrhs := congrArg ENNReal.toReal
    ((Lp.memLp h).eLpNorm_eq_integral_rpow_norm hq_zero hq_top)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    ← Lp.norm_def] at hlhs hrhs
  have hae_eq : ∫ x : E, ‖(lpDualConjugateLp hp1 hp₂ h : E → ℂ) x‖ ^ p.toReal =
      ∫ x : E, ‖(h : E → ℂ) x‖ ^ p.conjExponent.toReal := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lpDualConjugateLp hp1 hp₂ h] with x hx
    rw [hx, hdom x]
  rw [hlhs, hae_eq, hrhs, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
  congr 1
  field_simp [hp_pos.ne', hq_pos.ne']
  linarith [hrel]

/-- Gateaux derivative of `t ↦ ‖h + t • w‖_{L^q} ^ q` at `t = 0` for `2 < q < ∞`:
`d/dt|_{t=0} ‖h + t • w‖_q^q = q · Re ∫ conj(h |h|^{q-2}) · w`. -/
theorem hasDerivAt_lpNorm_rpow {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp1 : 1 < p) (hp₂ : p < 2)
    (h w : Lp ℂ p.conjExponent (volume : Measure E)) :
    HasDerivAt (fun t : ℝ ↦ ‖h + t • w‖ ^ p.conjExponent.toReal)
      (p.conjExponent.toReal *
        (∫ x : E, starRingEnd ℂ ((lpDualConjugateLp hp1 hp₂.le h : E → ℂ) x) *
          (w : E → ℂ) x).re) 0 := by
  have h2lt : 2 < p.conjExponent := two_lt_conjExponent_of_lt_two hp1 hp₂
  have hq_top : p.conjExponent ≠ ∞ := conjExponent_ne_top_of_one_lt hp1
  have hq_zero : p.conjExponent ≠ 0 := (zero_lt_two.trans h2lt).ne'
  set q : ℝ := p.conjExponent.toReal
  have hq_gt2 : 2 < q := by
    rw [← ENNReal.toReal_ofNat]
    exact (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hq_top).mpr h2lt
  have hq_pos : 0 < q := zero_lt_two.trans hq_gt2
  have hconj : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp.out
  -- Rewrite `‖h + t • w‖ ^ q` as `∫ x, ‖h x + t • w x‖ ^ q`
  have hnorm_eq : ∀ t : ℝ,
      ‖h + t • w‖ ^ q = ∫ x : E, ‖(h : E → ℂ) x + (t : ℂ) * (w : E → ℂ) x‖ ^ q := by
    intro t
    have hae : ((h + t • w : Lp ℂ p.conjExponent volume) : E → ℂ) =ᵐ[volume]
        fun x : E ↦ (h : E → ℂ) x + (t : ℂ) * (w : E → ℂ) x := by
      filter_upwards [Lp.coeFn_add h (t • w), Lp.coeFn_smul t w] with x hadd hsm
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul] at hadd hsm ⊢
      rw [hadd, hsm]
    have hmem_t : MemLp (fun x : E ↦ (h : E → ℂ) x + (t : ℂ) * (w : E → ℂ) x)
        p.conjExponent volume :=
      (Lp.memLp h).add ((Lp.memLp w).const_mul (t : ℂ))
    have hlp := hmem_t.eLpNorm_eq_integral_rpow_norm hq_zero hq_top
    have hlp_r := congrArg ENNReal.toReal hlp
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
      ← eLpNorm_congr_ae hae, ← Lp.norm_def] at hlp_r
    rw [hlp_r, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
      inv_mul_cancel₀ hq_pos.ne', Real.rpow_one]
  -- Pointwise derivative of `t ↦ ‖z + t * u‖ ^ q` at any `t₀ : ℝ`
  have hpt_deriv : ∀ (z u : ℂ) (t₀ : ℝ),
      HasDerivAt (fun t : ℝ ↦ ‖z + (t : ℂ) * u‖ ^ q)
        (q * (starRingEnd ℂ (lpDualConjugate q (z + (t₀ : ℂ) * u)) * u).re) t₀ := by
    intro z u t₀
    set w₀ : ℂ := z + (t₀ : ℂ) * u
    have hshift : (fun t : ℝ ↦ ‖z + (t : ℂ) * u‖ ^ q) =
        fun t : ℝ ↦ ‖w₀ + ((t - t₀ : ℝ) : ℂ) * u‖ ^ q := by
      ext t; dsimp [w₀]; congr 2; push_cast; ring
    rw [hshift]
    by_cases hw₀ : w₀ = 0
    · simp only [hw₀, zero_add, lpDualConjugate, ↓reduceIte, map_zero, zero_mul,
        Complex.zero_re, mul_zero]
      by_cases hu0 : u = 0
      · simp [hu0, Real.zero_rpow hq_pos.ne', hasDerivAt_const]
      · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hslope : ∀ t : ℝ, t ≠ 0 →
            t⁻¹ • (‖((t + t₀ - t₀ : ℝ) : ℂ) * u‖ ^ q - ‖((t₀ - t₀ : ℝ) : ℂ) * u‖ ^ q) =
              (t⁻¹ * |t| ^ q) * ‖u‖ ^ q := by
          intro t _
          simp only [add_sub_cancel_right, sub_self, Complex.ofReal_zero, zero_mul, norm_zero,
            Real.zero_rpow hq_pos.ne', sub_zero, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
          ring
        have htend0 : Tendsto (fun t : ℝ ↦ (t⁻¹ * |t| ^ q) * ‖u‖ ^ q) (𝓝[≠] 0) (𝓝 0) := by
          have h1 : Tendsto (fun t : ℝ ↦ t * |t| ^ (q - 2)) (𝓝 0) (𝓝 0) := by
            have hcont : Continuous (fun t : ℝ ↦ t * |t| ^ (q - 2)) :=
              continuous_id.mul (continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith)))
            simpa [Real.zero_rpow (by linarith : q - 2 ≠ 0)] using
              hcont.continuousAt (x := 0) |>.tendsto
          have h2 : Tendsto (fun t : ℝ ↦ (t * |t| ^ (q - 2)) * ‖u‖ ^ q) (𝓝[≠] 0) (𝓝 0) := by
            simpa using (h1.mono_left nhdsWithin_le_nhds).mul_const (‖u‖ ^ q)
          refine h2.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
          have habs_pos : 0 < |t| := abs_pos.mpr ht
          have hsq : |t| ^ (2 : ℝ) = t * t := by
            rw [Real.rpow_two, sq_abs, sq]
          have hpow : |t| ^ q = (t * t) * |t| ^ (q - 2) := by
            calc |t| ^ q = |t| ^ (2 + (q - 2)) := by congr 1; ring
              _ = |t| ^ (2 : ℝ) * |t| ^ (q - 2) := Real.rpow_add habs_pos _ _
              _ = (t * t) * |t| ^ (q - 2) := by rw [hsq]
          rw [hpow]
          field_simp [ht]
        refine htend0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        simpa [add_comm t₀ t] using (hslope t ht).symm
    · -- `w₀ ≠ 0`: `‖w₀ + (t - t₀) u‖^2 > 0` near `t₀`, apply chain rule with `rpow (q / 2)`
      have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
      let g : ℝ → ℝ := fun t ↦ ‖w₀ + ((t - t₀ : ℝ) : ℂ) * u‖ ^ 2
      have hg_eq : ∀ t : ℝ, g t =
          (w₀.re + (t - t₀) * u.re) ^ 2 + (w₀.im + (t - t₀) * u.im) ^ 2 := by
        intro t
        dsimp [g]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero, sq]
      have hg_deriv : HasDerivAt g (2 * (starRingEnd ℂ w₀ * u).re) t₀ := by
        have hre_d : HasDerivAt (fun t : ℝ ↦ w₀.re + (t - t₀) * u.re) u.re t₀ := by
          have h1 := (hasDerivAt_const t₀ w₀.re).add
            (((hasDerivAt_id t₀).sub_const t₀).mul_const u.re)
          simp only [zero_add, one_mul] at h1
          exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)
        have him_d : HasDerivAt (fun t : ℝ ↦ w₀.im + (t - t₀) * u.im) u.im t₀ := by
          have h1 := (hasDerivAt_const t₀ w₀.im).add
            (((hasDerivAt_id t₀).sub_const t₀).mul_const u.im)
          simp only [zero_add, one_mul] at h1
          exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)
        have hsum := (hre_d.pow 2).add (him_d.pow 2)
        norm_num at hsum
        have heq_d : 2 * w₀.re * u.re + 2 * w₀.im * u.im =
            2 * (starRingEnd ℂ w₀ * u).re := by
          simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
          ring
        rw [heq_d] at hsum
        refine hsum.congr_of_eventuallyEq (Eventually.of_forall hg_eq)
      have hg0_pos : 0 < g t₀ := by
        dsimp [g]; simp [sq_pos_of_pos hw₀_pos]
      have hrpow := HasDerivAt.rpow_const hg_deriv (Or.inl hg0_pos.ne') (p := q / 2)
      have hfun_eq : ∀ t : ℝ, (g t) ^ (q / 2) = ‖w₀ + ((t - t₀ : ℝ) : ℂ) * u‖ ^ q := by
        intro t
        dsimp [g]
        rw [← Real.rpow_natCast (‖w₀ + ((t - t₀ : ℝ) : ℂ) * u‖) 2,
          ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
      have hval_eq : 2 * (starRingEnd ℂ w₀ * u).re * (q / 2) * g t₀ ^ (q / 2 - 1) =
          q * (starRingEnd ℂ (lpDualConjugate q w₀) * u).re := by
        dsimp [g, lpDualConjugate]
        simp only [hw₀, ↓reduceIte, sub_self, Complex.ofReal_zero, zero_mul, add_zero]
        rw [← Real.rpow_natCast (‖w₀‖) 2, ← Real.rpow_mul (norm_nonneg w₀), Nat.cast_ofNat]
        have hexp : (2 : ℝ) * (q / 2 - 1) = q - 2 := by ring
        rw [hexp, map_mul, Complex.conj_ofReal, mul_assoc (↑(‖w₀‖ ^ (q - 2)) : ℂ),
          Complex.re_ofReal_mul]
        ring
      rw [hval_eq] at hrpow
      exact hrpow.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (hfun_eq t).symm)
  -- Dominated differentiation under the integral sign on `Metric.ball 0 1`
  have hdom_bound : ∀ (x : E) (t : ℝ), t ∈ Metric.ball (0 : ℝ) 1 →
      ‖q * (starRingEnd ℂ (lpDualConjugate q
        ((h : E → ℂ) x + (t : ℂ) * (w : E → ℂ) x)) * (w : E → ℂ) x).re‖ ≤
      q * (‖(h : E → ℂ) x‖ + ‖(w : E → ℂ) x‖) ^ (q - 1) * ‖(w : E → ℂ) x‖ := by
    intro x t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    set z_t : ℂ := (h : E → ℂ) x + (t : ℂ) * (w : E → ℂ) x
    have hz_le : ‖z_t‖ ≤ ‖(h : E → ℂ) x‖ + ‖(w : E → ℂ) x‖ := by
      calc ‖z_t‖ ≤ ‖(h : E → ℂ) x‖ + ‖(t : ℂ) * (w : E → ℂ) x‖ := norm_add_le _ _
        _ = ‖(h : E → ℂ) x‖ + |t| * ‖(w : E → ℂ) x‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖(h : E → ℂ) x‖ + 1 * ‖(w : E → ℂ) x‖ :=
            add_le_add_right (mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)) ‖(h : E → ℂ) x‖
        _ = ‖(h : E → ℂ) x‖ + ‖(w : E → ℂ) x‖ := by ring
    have hconj_norm : ‖lpDualConjugate q z_t‖ = ‖z_t‖ ^ (q - 1) := by
      unfold lpDualConjugate
      split_ifs with hz0
      · simp [hz0, Real.zero_rpow (by linarith : q - 1 ≠ 0)]
      · have hpos : 0 < ‖z_t‖ := norm_pos_iff.mpr hz0
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_add_one hpos.ne']
        congr 1; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hq_pos]
    calc q * |(starRingEnd ℂ (lpDualConjugate q z_t) * (w : E → ℂ) x).re|
        ≤ q * ‖starRingEnd ℂ (lpDualConjugate q z_t) * (w : E → ℂ) x‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hq_pos.le
      _ = q * (‖z_t‖ ^ (q - 1) * ‖(w : E → ℂ) x‖) := by
          rw [norm_mul, RCLike.norm_conj, hconj_norm]
      _ ≤ q * ((‖(h : E → ℂ) x‖ + ‖(w : E → ℂ) x‖) ^ (q - 1) * ‖(w : E → ℂ) x‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (norm_nonneg _) hz_le (by linarith)) (norm_nonneg _))
            hq_pos.le
      _ = q * (‖(h : E → ℂ) x‖ + ‖(w : E → ℂ) x‖) ^ (q - 1) * ‖(w : E → ℂ) x‖ := by ring
  have hbound_int : Integrable
      (fun x : E ↦ q * (‖(h : E → ℂ) x‖ + ‖(w : E → ℂ) x‖) ^ (q - 1) * ‖(w : E → ℂ) x‖)
      volume := by
    have hp_top : p ≠ ∞ := (hp₂.trans ENNReal.ofNat_lt_top).ne
    have hp_zero : p ≠ 0 := (zero_lt_one.trans hp1).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_zero hp_top
    have hrel : (q - 1) * p.toReal = q := conjExponent_toReal_sub_one_mul hp1 hp_top
    have hsum_mem : MemLp (fun x : E ↦ ‖(h : E → ℂ) x‖ + ‖(w : E → ℂ) x‖)
        p.conjExponent volume :=
      (Lp.memLp h).norm.add (Lp.memLp w).norm
    have hpow_mem : MemLp (fun x : E ↦ (‖(h : E → ℂ) x‖ + ‖(w : E → ℂ) x‖) ^ (q - 1))
        p volume := by
      have hmeas : AEStronglyMeasurable
          (fun x : E ↦ (‖(h : E → ℂ) x‖ + ‖(w : E → ℂ) x‖) ^ (q - 1)) volume :=
        (Real.continuous_rpow_const (by linarith : 0 ≤ q - 1)).comp_aestronglyMeasurable
          hsum_mem.aestronglyMeasurable
      rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_zero hp_top hmeas]
      have hdom : ∀ x : E, ‖(‖(h : E → ℂ) x‖ + ‖(w : E → ℂ) x‖) ^ (q - 1)‖ₑ ^ p.toReal =
          ‖‖(h : E → ℂ) x‖ + ‖(w : E → ℂ) x‖‖ₑ ^ q := by
        intro x
        have hnn : 0 ≤ ‖(h : E → ℂ) x‖ + ‖(w : E → ℂ) x‖ := by positivity
        rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hnn _),
          Real.eNorm_eq_ofReal hnn,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hnn _) hp_pos.le,
          ← Real.rpow_mul hnn, hrel,
          ← ENNReal.ofReal_rpow_of_nonneg hnn hq_pos.le]
      simp_rw [hdom]
      exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
        hq_zero hq_top hsum_mem.aestronglyMeasurable).mp hsum_mem.eLpNorm_lt_top
    have hmul := hpow_mem.integrable_mul (Lp.memLp w).norm
    simpa [mul_assoc] using hmul.const_mul q
  have hderiv0_meas : AEStronglyMeasurable
      (fun x : E ↦ q * (starRingEnd ℂ (lpDualConjugate q
        ((h : E → ℂ) x + (0 : ℂ) * (w : E → ℂ) x)) * (w : E → ℂ) x).re) volume := by
    have hm1 : Measurable (fun z : ℂ ↦ lpDualConjugate q z) := by
      unfold lpDualConjugate
      refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
      exact (Complex.measurable_ofReal.comp
        (measurable_norm.pow_const _)).mul measurable_id
    have h1 : AEStronglyMeasurable
        (fun x : E ↦ lpDualConjugate q ((h : E → ℂ) x + (0 : ℂ) * (w : E → ℂ) x)) volume :=
      (Measurable.comp_aemeasurable hm1
        ((Lp.memLp h).aemeasurable.add
          ((Lp.memLp w).aemeasurable.const_mul (0 : ℂ)))).aestronglyMeasurable
    exact (Complex.continuous_re.comp_aestronglyMeasurable
      ((Complex.continuous_conj.comp_aestronglyMeasurable h1).mul
        (Lp.memLp w).aestronglyMeasurable)).const_mul q
  have hint_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Eventually.of_forall fun t ↦
      (((Lp.memLp h).add ((Lp.memLp w).const_mul (t : ℂ))).integrable_norm_rpow
        hq_zero hq_top).aestronglyMeasurable)
    (((Lp.memLp h).add ((Lp.memLp w).const_mul (0 : ℂ))).integrable_norm_rpow hq_zero hq_top)
    hderiv0_meas
    (Eventually.of_forall fun x t ht ↦ hdom_bound x t ht)
    hbound_int
    (Eventually.of_forall fun x t _ ↦ hpt_deriv ((h : E → ℂ) x) ((w : E → ℂ) x) t)
  have hmain := hint_deriv.2
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hmain
  have hcoeff_eq : (∫ x : E, q * (starRingEnd ℂ (lpDualConjugate q ((h : E → ℂ) x)) *
      (w : E → ℂ) x).re) =
      q * (∫ x : E, starRingEnd ℂ ((lpDualConjugateLp hp1 hp₂.le h : E → ℂ) x) *
        (w : E → ℂ) x).re := by
    rw [integral_const_mul]
    congr 1
    have hconj_mem : MemLp (fun x : E ↦ starRingEnd ℂ ((lpDualConjugateLp hp1 hp₂.le h : E → ℂ) x))
        p volume := by
      have hm : AEStronglyMeasurable
          (fun x : E ↦ starRingEnd ℂ ((lpDualConjugateLp hp1 hp₂.le h : E → ℂ) x)) volume :=
        Complex.conjCLE.continuous.comp_aestronglyMeasurable
          (Lp.memLp (lpDualConjugateLp hp1 hp₂.le h)).aestronglyMeasurable
      rw [MemLp, eLpNorm_congr_norm_ae hm
        (Lp.memLp (lpDualConjugateLp hp1 hp₂.le h)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ RCLike.norm_conj _)]
      exact (Lp.memLp (lpDualConjugateLp hp1 hp₂.le h)).eLpNorm_lt_top
    have hre_comm := Complex.reCLM.integral_comp_comm (hconj_mem.integrable_mul (Lp.memLp w))
    dsimp only [Pi.mul_apply] at hre_comm
    change _ = Complex.reCLM (∫ x : E,
      starRingEnd ℂ ((lpDualConjugateLp hp1 hp₂.le h : E → ℂ) x) * (w : E → ℂ) x)
    rw [← hre_comm]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lpDualConjugateLp hp1 hp₂.le h] with x hx
    rw [hx]; rfl
  rw [hcoeff_eq] at hmain
  exact hmain.congr_of_eventuallyEq (Eventually.of_forall hnorm_eq)
end DualSetAndLemmaA2
end Papers.arxiv_2105_11642
