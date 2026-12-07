module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masanari Kimura, Hideitsu Hino,
   "$\alpha$-Geodesical Skew Divergence", arXiv:2103.17060 (v4),
   https://arxiv.org/abs/2103.17060, DOI: https://doi.org/10.3390/e23050528. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_17060.ExponentialMixture
public import PaperLib.InformationTheory.Divergence.AlphaDivergence.Basic

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Third-Derivative KL Geometry, Discrete $\alpha$-Divergences, and Categorical Models

Formalization of the remaining Section 2.1 results (`preprint.tex` lines 391–472: Proposition 2.7,
$\alpha$-divergence limits, bridges to `InformationTheory.deltaDiv` and `deltaDivDensity`, dual
potential gradient, and $\alpha$-geodesic normalization), together with concrete non-vacuous
categorical exponential and mixture models and the Section 4 normalization counterexample
(`preprint.tex` line 820).

## Main declarations

- `Papers.arxiv_2103_17060.ParametricDensityFamily.neg_coordPartial_klIntegral_eq_eChristoffel`
  and `neg_coordPartial_outer_klIntegral_eq_eChristoffel`: Proposition 2.7 (`preprint.tex`
  lines 401–429), relating mixed third derivatives of KL divergence to $\Gamma^{(1)}_{ij,k}$.
- `Papers.arxiv_2103_17060.alphaDivergenceVec_eq_deltaDivDensity`,
  `Papers.arxiv_2103_17060.alphaDivergenceVec_eq_deltaDiv`,
  `Papers.arxiv_2103_17060.tendsto_alphaDivergenceVec_one`,
  `Papers.arxiv_2103_17060.tendsto_alphaDivergenceVec_neg_one`: bridges to `PaperLib`
  Amari $\delta$-divergences (`deltaDivDensity` and `deltaDiv` for $\delta = (1-\alpha)/2$) and
  $\alpha \to \pm 1$ KL limits.
- `Papers.arxiv_2103_17060.alphaDualPotential`,
  `Papers.arxiv_2103_17060.coordPartial_alphaDualPotential`,
  `Papers.arxiv_2103_17060.alphaGeodesicVec_pos`,
  `Papers.arxiv_2103_17060.sum_alphaGeodesicVec_eq_one`: dual potential gradient
  $\partial_i \psi_\alpha(\theta) = \eta_i$ and positivity/normalization of $\alpha$-geodesics.
- `Papers.arxiv_2103_17060.categoricalExpFamily`,
  `Papers.arxiv_2103_17060.categoricalExpFamily_posDef`,
  `Papers.arxiv_2103_17060.categoricalExpFamily_not_isCoordAlphaFlat_zero`,
  `Papers.arxiv_2103_17060.not_categoricalExpFamily_density_geodesic_eq_fInterp`,
  `Papers.arxiv_2103_17060.categoricalMixFamily`,
  `Papers.arxiv_2103_17060.categoricalMixFamily_posDef`,
  `Papers.arxiv_2103_17060.categoricalMixFamily_not_isCoordAlphaFlat_zero`: concrete categorical
  models on `Fin (n + 1)` with strict Fisher positive definiteness and non-flatness witnesses.

## Source correspondence

- `preprint.tex` lines 391–429: discrete $\alpha$-divergence and Proposition 2.7.
- `preprint.tex` lines 433–472 (`Definitions 2.8–2.9`): $\alpha$-geodesic and dual
  potential gradient.
- `preprint.tex` lines 817–820: Section 4 normalization-factor omission witness.

## Formalization Notes

In `preprint.tex` line 396, $D_\alpha[\bm{p} \Vert \bm{q}]$ places $(1-\alpha)/2$ on $p_i$ and
$(1+\alpha)/2$ on $q_i$, so $\lim_{\alpha \to 1} D_\alpha[\bm{p} \Vert \bm{q}] =
D_{\mathrm{KL}}[\bm{q} \Vert \bm{p}]$ and $\lim_{\alpha \to -1} D_\alpha[\bm{p} \Vert \bm{q}] =
D_{\mathrm{KL}}[\bm{p} \Vert \bm{q}]$. In `preprint.tex` line 453, `alphaGeodesicVec` repairs the
self-referential normalization constant $c(t)$. In `preprint.tex` line 820, omitting $c(\lambda)$
fails on `categoricalExpFamily 1` (`not_categoricalExpFamily_density_geodesic_eq_fInterp`).
-/

public section

open MeasureTheory InformationTheory PaperLib.InformationTheory Real Set Filter
open scoped ENNReal NNReal Topology Matrix InnerProductSpace

namespace Papers.arxiv_2103_17060

section KLThirdDerivativeAndLimits

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}

private abbrev projR (n : ℕ) (r : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r

private theorem ParametricDensityFamily.cp_two_w_log (S : ParametricDensityFamily μ n)
    {U : Set (Fin n → ℝ)} (hUo : IsOpen U) (hUs : U ⊆ S.domain) {B : X → ℝ} (hB : Integrable B μ)
    (hdom : ∀ ζ ∈ U, ∀ ξ' ∈ U, ∀ x, ∀ i j k : Fin n, (S.density ζ x +
      |coordPartial k (fun τ ↦ S.density τ x) ζ|) * (1 + |Real.log (S.density ζ x /
      S.density ξ' x)| + |coordPartial j (fun τ ↦ Real.log (S.density τ x)) ξ'| +
      |coordPartial i (coordPartial j (fun τ ↦ Real.log (S.density τ x))) ξ'|) ≤ B x)
    {ζ₀ ξ₀' : Fin n → ℝ} (hζ₀ : ζ₀ ∈ U) (hξ₀' : ξ₀' ∈ U) (w : X → ℝ)
    (hw_m : AEStronglyMeasurable w μ) (i j k : Fin n)
    (hw_b : ∀ x, |w x| ≤ S.density ζ₀ x + |coordPartial k (fun τ ↦ S.density τ x) ζ₀|) :
    coordPartial i (fun ξ ↦ coordPartial j (fun ξ' ↦
        ∫ x, w x * Real.log (S.density ζ₀ x / S.density ξ' x) ∂μ) ξ) ξ₀' =
      -∫ x, w x * coordPartial i (coordPartial j (S.logLikelihood x)) ξ₀' ∂μ := by
  have hb_mul {ξ : Fin n → ℝ} (hξ : ξ ∈ U) (f : X → ℝ) {a b : Fin n}
      (hf : ∀ y, |f y| ≤ 1 + |Real.log (S.density ζ₀ y / S.density ξ y)| +
        |coordPartial b (fun τ ↦ Real.log (S.density τ y)) ξ| +
        |coordPartial a (coordPartial b (fun τ ↦ Real.log (S.density τ y))) ξ|) (y : X) :
      |w y * f y| ≤ B y := by
    rw [abs_mul]
    exact (mul_le_mul (hw_b y) (hf y) (abs_nonneg _)
      (add_nonneg ((S.density ζ₀).nonneg y) (abs_nonneg _))).trans (hdom ζ₀ hζ₀ ξ hξ y a b k)
  have h1 (ξ : Fin n → ℝ) (hξ : ξ ∈ U) : coordPartial j (fun ξ' ↦
      ∫ x, w x * Real.log (S.density ζ₀ x / S.density ξ' x) ∂μ) ξ =
      -∫ x, w x * coordPartial j (S.logLikelihood x) ξ ∂μ := by
    let G (ξ' : Fin n → ℝ) (x : X) := w x * (Real.log (S.density ζ₀ x) - S.logLikelihood x ξ')
    have hGeq (ξ' : Fin n → ℝ) (x : X) :
        w x * Real.log (S.density ζ₀ x / S.density ξ' x) = G ξ' x := by
      dsimp [G]; rw [S.logLikelihood_def, Real.log_div ((S.density ζ₀).ne_zero x)
        ((S.density ξ').ne_zero x)]
    have hGm (ξ' : Fin n → ℝ) : AEStronglyMeasurable (G ξ') μ :=
      (hw_m.mul (Real.measurable_log.comp_aemeasurable ((S.density ζ₀).integrable.aemeasurable.div
        (S.density ξ').integrable.aemeasurable)).aestronglyMeasurable).congr (.of_forall (hGeq ξ'))
    have hc := coordPartial_integral (F := G)
      (F' := fun ξ' m x ↦ -(w x * coordPartial m (S.logLikelihood x) ξ'))
      hUo hξ (fun ξ' _ ↦ hGm ξ') hB (fun x ↦ by
        rw [← hGeq]
        exact hb_mul hξ (fun y ↦ Real.log (S.density ζ₀ y / S.density ξ y)) (a := k) (b := k)
          (fun y ↦ by linarith [abs_nonneg (coordPartial k (fun τ ↦ Real.log (S.density τ y)) ξ),
            abs_nonneg (coordPartial k (coordPartial k (fun τ ↦ Real.log (S.density τ y))) ξ)]) x)
      (fun x ξ' hξ' ↦ (differentiableAt_const _).mul ((differentiableAt_const _).sub
        ((S.contDiffAt_logLikelihood (hUs hξ') x).differentiableAt (by norm_num))))
      (fun x ξ' hξ' m ↦ by
        have hdl := (S.contDiffAt_logLikelihood (hUs hξ') x).differentiableAt (by norm_num)
        have hm := coordPartial_const_mul m (w x)
          ((differentiableAt_const (Real.log (S.density ζ₀ x))).sub hdl)
        change coordPartial m (fun ζ ↦ w x * (Real.log (S.density ζ₀ x) - S.logLikelihood x ζ))
          ξ' = _
        change coordPartial m (fun ζ ↦ w x * (Real.log (S.density ζ₀ x) - S.logLikelihood x ζ))
          ξ' = w x * coordPartial m (fun ζ ↦ Real.log (S.density ζ₀ x) - S.logLikelihood x ζ) ξ'
          at hm
        rw [hm, coordPartial_sub m (differentiableAt_const _) hdl, coordPartial_const, zero_sub,
          mul_neg])
      (fun x ξ' hξ' m ↦ by
        rw [abs_neg]
        exact hb_mul hξ' (fun y ↦ coordPartial m (S.logLikelihood y) ξ') (a := i) (b := m)
          (fun y ↦ by
            rw [S.logLikelihood_eq]
            linarith [abs_nonneg (Real.log (S.density ζ₀ y / S.density ξ' y)),
              abs_nonneg (coordPartial i (coordPartial m (fun τ ↦
                Real.log (S.density τ y))) ξ')]) x) j
    simp_rw [hGeq]
    rw [hc, integral_neg]
  rw [coordPartial_congrOn hUo hξ₀' i h1, coordPartial_neg]
  rw [coordPartial_integral (F := fun ξ x ↦ w x * coordPartial j (S.logLikelihood x) ξ)
    (F' := fun ξ m x ↦ w x * coordPartial m (coordPartial j (S.logLikelihood x)) ξ) hUo hξ₀'
    (fun _ hξ ↦ hw_m.mul (S.aestronglyMeasurable_coordPartial_logLikelihood (hUs hξ) j)) hB
    (fun x ↦ hb_mul hξ₀' (fun y ↦ coordPartial j (S.logLikelihood y) ξ₀') (a := i) (b := j)
      (fun y ↦ by
        rw [S.logLikelihood_eq]
        linarith [abs_nonneg (Real.log (S.density ζ₀ y / S.density ξ₀' y)),
          abs_nonneg (coordPartial i (coordPartial j (fun τ ↦
            Real.log (S.density τ y))) ξ₀')]) x)
    (fun x ξ hξ ↦ (differentiableAt_const _).mul
      (S.differentiableAt_coordPartial_logLikelihood (hUs hξ) x j))
    (fun x ξ hξ m ↦ coordPartial_const_mul m (w x)
      (S.differentiableAt_coordPartial_logLikelihood (hUs hξ) x j))
    (fun x ξ hξ m ↦ hb_mul hξ (fun y ↦ coordPartial m (coordPartial j (S.logLikelihood y)) ξ)
      (a := m) (b := j) (fun y ↦ by
        rw [S.logLikelihood_eq]
        linarith [abs_nonneg (Real.log (S.density ζ₀ y / S.density ξ y)),
          abs_nonneg (coordPartial j (fun τ ↦ Real.log (S.density τ y)) ξ)]) x) i]

/-- Proposition 2.7 (`preprint.tex` L401–429), inner-first order:
$-\partial_i \partial_j (\partial_k D_{\mathrm{KL}}[p_\zeta \Vert p_{\xi'}]|_{\zeta = \xi_0})
|_{\xi' = \xi_0} = \Gamma^{(1)}_{ij,k}(\xi_0)$. -/
theorem ParametricDensityFamily.neg_coordPartial_klIntegral_eq_eChristoffel
    (S : ParametricDensityFamily μ n) {ξ₀ : Fin n → ℝ} (hξ₀ : ξ₀ ∈ S.domain) (i j k : Fin n) :
    -coordPartial i (fun ξ ↦ coordPartial j (fun ξ' ↦
        coordPartial k (fun ζ ↦ klIntegral μ (S.density ζ) (S.density ξ')) ξ₀) ξ) ξ₀ =
      S.eChristoffel ξ₀ i j k := by
  rcases S.local_dom ξ₀ hξ₀ with ⟨U, hUo, hξ₀U, hUs, B, hB, hdom⟩
  let hdom₂ := fun ζ hζ ξ' hξ' x a b c ↦ (hdom ζ hζ ξ' hξ' x a b c).2
  let w (x : X) := coordPartial k (fun τ ↦ S.density τ x) ξ₀
  have hw_m : AEStronglyMeasurable w μ := aestronglyMeasurable_coordPartial
    (.of_forall fun τ ↦ (S.density τ).integrable.aestronglyMeasurable)
    (fun x ↦ S.differentiableAt_density hξ₀ x) k
  have hleft (ξ' : Fin n → ℝ) (hξ' : ξ' ∈ U) :
      coordPartial k (fun ζ ↦ klIntegral μ (S.density ζ) (S.density ξ')) ξ₀ =
        ∫ x, w x * Real.log (S.density ξ₀ x / S.density ξ' x) ∂μ := by
    let F (ζ : Fin n → ℝ) (x : X) := S.density ζ x * Real.log (S.density ζ x / S.density ξ' x)
    have hFm (ζ : Fin n → ℝ) : AEStronglyMeasurable (F ζ) μ :=
      (S.density ζ).integrable.aestronglyMeasurable.mul (Real.measurable_log.comp_aemeasurable
        ((S.density ζ).integrable.aemeasurable.div
          (S.density ξ').integrable.aemeasurable)).aestronglyMeasurable
    have hbd_f (ζ : Fin n → ℝ) (hζ : ζ ∈ U) (w' : X → ℝ) (m : Fin n)
        (hw' : ∀ y, |w' y| ≤ S.density ζ y + |coordPartial m (fun τ ↦ S.density τ y) ζ|)
        (f : X → ℝ) (hf : ∀ y, |f y| ≤ 1 + |Real.log (S.density ζ y / S.density ξ' y)|) (y : X) :
        |w' y * f y| ≤ B y := by
      rw [abs_mul]
      have hf' : |f y| ≤ 1 + |Real.log (S.density ζ y / S.density ξ' y)| +
          |coordPartial k (fun τ ↦ Real.log (S.density τ y)) ξ'| +
          |coordPartial k (coordPartial k (fun τ ↦ Real.log (S.density τ y))) ξ'| := by
        linarith [hf y, abs_nonneg (coordPartial k (fun τ ↦ Real.log (S.density τ y)) ξ'),
          abs_nonneg (coordPartial k (coordPartial k (fun τ ↦ Real.log (S.density τ y))) ξ')]
      exact (mul_le_mul (hw' y) hf' (abs_nonneg _)
        (add_nonneg ((S.density ζ).nonneg y) (abs_nonneg _))).trans (hdom₂ ζ hζ ξ' hξ' y k k m)
    have hc := coordPartial_integral (F := F) (F' := fun ζ m x ↦
        coordPartial m (fun τ ↦ S.density τ x) ζ * Real.log (S.density ζ x / S.density ξ' x) +
          coordPartial m (fun τ ↦ S.density τ x) ζ)
      hUo hξ₀U (fun ζ _ ↦ hFm ζ) hB
      (fun x ↦ hbd_f ξ₀ hξ₀U (S.density ξ₀) k (fun y ↦ by
        rw [abs_of_nonneg ((S.density ξ₀).nonneg y)]; exact le_add_of_nonneg_right (abs_nonneg _))
        (fun y ↦ Real.log (S.density ξ₀ y / S.density ξ' y))
        (fun y ↦ le_add_of_nonneg_left zero_le_one) x)
      (fun x ζ hζ ↦ ((S.differentiableAt_density (hUs hζ) x).mul
        (((S.contDiffAt_logLikelihood (hUs hζ) x).differentiableAt (by norm_num)).sub
          (differentiableAt_const (S.logLikelihood x ξ')))).congr_of_eventuallyEq
        (.of_forall fun τ ↦ by
          change F τ x = S.density τ x * (S.logLikelihood x τ - S.logLikelihood x ξ')
          dsimp only [F]; rw [S.logLikelihood_def, S.logLikelihood_def,
            Real.log_div ((S.density τ).ne_zero x) ((S.density ξ').ne_zero x)]))
      (fun x ζ hζ m ↦ by
        have hdp := S.differentiableAt_density (hUs hζ) x
        have hdl := (S.contDiffAt_logLikelihood (hUs hζ) x).differentiableAt
          (by norm_num : (3 : WithTop ℕ∞) ≠ 0)
        have heq : (fun τ ↦ F τ x) =ᶠ[𝓝 ζ] fun τ ↦
            S.density τ x * (S.logLikelihood x τ - S.logLikelihood x ξ') :=
          .of_forall fun τ ↦ by dsimp only [F]; rw [S.logLikelihood_def, S.logLikelihood_def,
            Real.log_div ((S.density τ).ne_zero x) ((S.density ξ').ne_zero x)]
        rw [coordPartial_congr m heq,
          coordPartial_mul (f := fun τ ↦ S.density τ x)
            (g := fun τ ↦ S.logLikelihood x τ - S.logLikelihood x ξ') m hdp
            (hdl.sub (differentiableAt_const (S.logLikelihood x ξ'))),
          coordPartial_sub m hdl (differentiableAt_const _), coordPartial_const, sub_zero,
          ← S.coordPartial_density_eq_mul_logLikelihood (hUs hζ) x m, S.logLikelihood_def,
          S.logLikelihood_def, Real.log_div ((S.density ζ).ne_zero x) ((S.density ξ').ne_zero x)])
      (fun x ζ hζ m ↦ by
        rw [show coordPartial m (fun τ ↦ S.density τ x) ζ * Real.log (S.density ζ x /
          S.density ξ' x) + coordPartial m (fun τ ↦ S.density τ x) ζ = coordPartial m (fun τ ↦
          S.density τ x) ζ * (1 + Real.log (S.density ζ x / S.density ξ' x)) by ring]
        exact hbd_f ζ hζ (fun y ↦ coordPartial m (fun τ ↦ S.density τ y) ζ) m
          (fun y ↦ le_add_of_nonneg_left ((S.density ζ).nonneg y))
          (fun y ↦ 1 + Real.log (S.density ζ y / S.density ξ' y))
          (fun y ↦ (abs_add_le (1 : ℝ) _).trans (by rw [abs_one])) x) k
    rw [show (fun ζ ↦ klIntegral μ (S.density ζ) (S.density ξ')) =
        fun ζ ↦ ∫ x, F ζ x ∂μ from funext fun ζ ↦ by simp only [klIntegral_def, F], hc]
    have hint : Integrable (fun x ↦ w x * Real.log (S.density ξ₀ x / S.density ξ' x)) μ :=
      Integrable.mono' hB (hw_m.mul (Real.measurable_log.comp_aemeasurable
        ((S.density ξ₀).integrable.aemeasurable.div (S.density ξ').integrable.aemeasurable
        )).aestronglyMeasurable) (.of_forall fun x ↦ by
          simpa only [Real.norm_eq_abs] using hbd_f ξ₀ hξ₀U w k (fun y ↦
            le_add_of_nonneg_left ((S.density ξ₀).nonneg y)) (fun y ↦ Real.log (S.density ξ₀ y /
            S.density ξ' y)) (fun y ↦ le_add_of_nonneg_left zero_le_one) x)
    rw [integral_add hint (Integrable.mono' hB hw_m (.of_forall fun x ↦
        S.coordPartial_density_le_dom (hdom₂ ξ₀ hξ₀U ξ' hξ' x k k k))),
      S.integral_coordPartial_density_eq_zero hξ₀ k, add_zero]
  rw [coordPartial_congrOn hUo hξ₀U i fun ξ hξ ↦ coordPartial_congrOn hUo hξ j hleft,
    S.cp_two_w_log hUo hUs hB hdom₂ hξ₀U hξ₀U w hw_m i j k
      (fun x ↦ le_add_of_nonneg_left ((S.density ξ₀).nonneg x)), neg_neg,
    ParametricDensityFamily.eChristoffel_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [w]; rw [S.coordPartial_density_eq_mul_logLikelihood hξ₀ x k]; ring

/-- Proposition 2.7 (`preprint.tex` L419–428), outer-differentiation order:
$-\partial_k^\zeta (\partial_i^\xi \partial_j^{\xi'} D_{\mathrm{KL}}[p_\zeta \Vert p_{\xi'}]
|_{\xi = \xi_0})|_{\zeta = \xi_0} = \Gamma^{(1)}_{ij,k}(\xi_0)$. -/
theorem ParametricDensityFamily.neg_coordPartial_outer_klIntegral_eq_eChristoffel
    (S : ParametricDensityFamily μ n) {ξ₀ : Fin n → ℝ} (hξ₀ : ξ₀ ∈ S.domain) (i j k : Fin n) :
    -coordPartial k (fun ζ ↦ coordPartial i (fun ξ ↦
        coordPartial j (fun ξ' ↦ klIntegral μ (S.density ζ) (S.density ξ')) ξ) ξ₀) ξ₀ =
      S.eChristoffel ξ₀ i j k := by
  rcases S.local_dom ξ₀ hξ₀ with ⟨U, hUo, hξ₀U, hUs, B, hB, hdom⟩
  let hdom₂ := fun ζ hζ ξ' hξ' x a b c ↦ (hdom ζ hζ ξ' hξ' x a b c).2
  have hinner (ζ : Fin n → ℝ) (hζ : ζ ∈ U) : coordPartial i (fun ξ ↦
      coordPartial j (fun ξ' ↦ klIntegral μ (S.density ζ) (S.density ξ')) ξ) ξ₀ =
      -∫ x, S.density ζ x * coordPartial i (coordPartial j (S.logLikelihood x)) ξ₀ ∂μ := by
    simpa only [klIntegral_def] using S.cp_two_w_log hUo hUs hB hdom₂ hζ hξ₀U (S.density ζ)
      (S.density ζ).integrable.aestronglyMeasurable i j k (fun x ↦ by
        rw [abs_of_nonneg ((S.density ζ).nonneg x)]; exact le_add_of_nonneg_right (abs_nonneg _))
  rw [coordPartial_congrOn hUo hξ₀U k hinner, coordPartial_neg, neg_neg]
  have hbd (ζ : Fin n → ℝ) (hζ : ζ ∈ U) (w' : X → ℝ) (m : Fin n)
      (hw' : ∀ y, |w' y| ≤ S.density ζ y + |coordPartial m (fun τ ↦ S.density τ y) ζ|) (x : X) :
      |w' x * coordPartial i (coordPartial j (S.logLikelihood x)) ξ₀| ≤ B x := by
    rw [abs_mul]
    have hl2 : |coordPartial i (coordPartial j (S.logLikelihood x)) ξ₀| ≤
        1 + |Real.log (S.density ζ x / S.density ξ₀ x)| +
          |coordPartial j (fun τ ↦ Real.log (S.density τ x)) ξ₀| +
          |coordPartial i (coordPartial j (fun τ ↦ Real.log (S.density τ x))) ξ₀| := by
      rw [S.logLikelihood_eq]
      linarith [abs_nonneg (Real.log (S.density ζ x / S.density ξ₀ x)),
        abs_nonneg (coordPartial j (fun τ ↦ Real.log (S.density τ x)) ξ₀)]
    exact (mul_le_mul (hw' x) hl2 (abs_nonneg _)
      (add_nonneg ((S.density ζ).nonneg x) (abs_nonneg _))).trans (hdom₂ ζ hζ ξ₀ hξ₀U x i j m)
  rw [coordPartial_integral
    (F := fun ζ x ↦ S.density ζ x * coordPartial i (coordPartial j (S.logLikelihood x)) ξ₀)
    (F' := fun ζ m x ↦ coordPartial m (fun τ ↦ S.density τ x) ζ *
      coordPartial i (coordPartial j (S.logLikelihood x)) ξ₀) hUo hξ₀U
    (fun ζ _ ↦ (S.density ζ).integrable.aestronglyMeasurable.mul
      (S.aestronglyMeasurable_coordPartial_two_logLikelihood hξ₀ i j)) hB
    (fun x ↦ hbd ξ₀ hξ₀U (S.density ξ₀) k (fun y ↦ by
      rw [abs_of_nonneg ((S.density ξ₀).nonneg y)]; exact le_add_of_nonneg_right (abs_nonneg _)) x)
    (fun x ζ hζ ↦ (S.differentiableAt_density (hUs hζ) x).mul (differentiableAt_const _))
    (fun x ζ hζ m ↦ by
      rw [coordPartial_mul (g := fun _ ↦ coordPartial i (coordPartial j (S.logLikelihood x)) ξ₀)
        m (S.differentiableAt_density (hUs hζ) x) (differentiableAt_const _), coordPartial_const,
        mul_zero, add_zero])
    (fun x ζ hζ m ↦ hbd ζ hζ (fun y ↦ coordPartial m (fun τ ↦ S.density τ y) ζ) m
      (fun y ↦ le_add_of_nonneg_left ((S.density ζ).nonneg y)) x) k,
    ParametricDensityFamily.eChristoffel_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [S.coordPartial_density_eq_mul_logLikelihood hξ₀ x k]; ring

private theorem tendsto_alphaDivergenceVec_aux {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) {a : ℝ} (ha : a ≠ 0) (ha2 : 1 - a ^ 2 = 0)
    (h0 : 1 - ∑ i : ι, p i ^ ((1 - a) / 2) * q i ^ ((1 + a) / 2) = 0) :
    Tendsto (fun α ↦ alphaDivergenceVec α p q) (𝓝[≠] a)
      (𝓝 ((∑ i : ι, p i ^ ((1 - a) / 2) * q i ^ ((1 + a) / 2) * Real.log (q i / p i)) / a)) := by
  let num (α : ℝ) := 4 * (1 - ∑ i : ι, p i ^ ((1 - α) / 2) * q i ^ ((1 + α) / 2))
  let num' (α : ℝ) :=
    -2 * ∑ i : ι, p i ^ ((1 - α) / 2) * q i ^ ((1 + α) / 2) * Real.log (q i / p i)
  have hnd (α : ℝ) : HasDerivAt num (num' α) α := by
    have ht : ∀ i ∈ (Finset.univ : Finset ι),
        HasDerivAt (fun t : ℝ ↦ p i ^ ((1 - t) / 2) * q i ^ ((1 + t) / 2))
          (2⁻¹ * (p i ^ ((1 - α) / 2) * q i ^ ((1 + α) / 2) * Real.log (q i / p i))) α :=
      fun i _ ↦ (((((hasDerivAt_const α (1 : ℝ)).sub (hasDerivAt_id α)).div_const 2).const_rpow
        (hp i)).mul ((((hasDerivAt_const α (1 : ℝ)).add (hasDerivAt_id α)).div_const 2).const_rpow
        (hq i))).congr_deriv (by
          change Real.log (p i) * ((0 - 1) / 2) * p i ^ ((1 - α) / 2) * q i ^ ((1 + α) / 2) +
              p i ^ ((1 - α) / 2) * (Real.log (q i) * ((0 + 1) / 2) * q i ^ ((1 + α) / 2)) = _
          rw [Real.log_div (hq i).ne' (hp i).ne']; ring)
    refine (((hasDerivAt_const α (1 : ℝ)).sub (HasDerivAt.fun_sum ht)).const_mul 4).congr_deriv ?_
    dsimp only [num']; simp only [zero_sub, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have htc (i : ι) : Continuous (fun α : ℝ ↦ p i ^ ((1 - α) / 2) * q i ^ ((1 + α) / 2)) :=
    (continuous_const.rpow ((continuous_const.sub continuous_id).div_const 2)
      (fun _ ↦ Or.inl (hp i).ne')).mul (continuous_const.rpow
      ((continuous_const.add continuous_id).div_const 2) (fun _ ↦ Or.inl (hq i).ne'))
  have hnc : Continuous num :=
    continuous_const.mul (continuous_const.sub (continuous_finsetSum _ fun i _ ↦ htc i))
  have hn'c : Continuous num' :=
    continuous_const.mul (continuous_finsetSum _ fun i _ ↦ (htc i).mul continuous_const)
  have hdt : Tendsto (fun α ↦ num' α / (-2 * α)) (𝓝[≠] a)
      (𝓝 ((∑ i : ι, p i ^ ((1 - a) / 2) * q i ^ ((1 + a) / 2) * Real.log (q i / p i)) / a)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    rw [show (∑ i : ι, p i ^ ((1 - a) / 2) * q i ^ ((1 + a) / 2) * Real.log (q i / p i)) / a =
        num' a / (-2 * a) from by dsimp [num']; field_simp [ha]]
    exact (hn'c.continuousAt.div (continuous_const.mul continuous_id).continuousAt
      (by simp [ha])).tendsto
  have hc : Continuous (fun α : ℝ ↦ 1 - α ^ 2) := continuous_const.sub (continuous_id.pow 2)
  have hL := _root_.HasDerivAt.lhopital_zero_nhdsNE (.of_forall hnd)
    (.of_forall fun α ↦ ((hasDerivAt_const α (1 : ℝ)).sub ((hasDerivAt_id α).pow 2)).congr_deriv
      (by simp))
    (eventually_nhdsWithin_of_eventually_nhds <|
      ((continuous_const.mul continuous_id).continuousAt (x := a)).eventually_ne (by simp [ha]))
    (tendsto_nhdsWithin_of_tendsto_nhds <| by
      have ht := (hnc.continuousAt (x := a)).tendsto
      rwa [show num a = 0 by dsimp [num]; rw [h0, mul_zero]] at ht)
    (tendsto_nhdsWithin_of_tendsto_nhds <| by
      have ht := (hc.continuousAt (x := a)).tendsto
      rwa [show (1 : ℝ) - a ^ 2 = 0 from ha2] at ht) hdt
  refine hL.congr fun α ↦ ?_; rw [alphaDivergenceVec_def]; dsimp [num]; ring

/-- Discrete $\alpha$-divergence limit as $\alpha \to 1$ (`preprint.tex` L396, 400). -/
theorem tendsto_alphaDivergenceVec_one {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hq_sum : ∑ i, q i = 1) :
    Tendsto (fun α ↦ alphaDivergenceVec α p q) (𝓝[≠] (1 : ℝ))
      (𝓝 (∑ i : ι, q i * Real.log (q i / p i))) := by
  simpa using tendsto_alphaDivergenceVec_aux hp hq one_ne_zero (by norm_num) (by simp [hq_sum])

/-- Discrete $\alpha$-divergence limit as $\alpha \to -1$ (`preprint.tex` L396, 400). -/
theorem tendsto_alphaDivergenceVec_neg_one {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hp_sum : ∑ i, p i = 1) :
    Tendsto (fun α ↦ alphaDivergenceVec α p q) (𝓝[≠] (-1 : ℝ))
      (𝓝 (∑ i : ι, p i * Real.log (p i / q i))) := by
  have h0 : 1 - ∑ i : ι, p i ^ ((1 - (-1 : ℝ)) / 2) * q i ^ ((1 + (-1 : ℝ)) / 2) = 0 := by
    rw [show (1 - (-1 : ℝ)) / 2 = 1 by norm_num, show (1 + (-1 : ℝ)) / 2 = 0 by norm_num]
    simp [hp_sum]
  convert tendsto_alphaDivergenceVec_aux hp hq (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num) h0
    using 2
  rw [show (1 - (-1 : ℝ)) / 2 = 1 by norm_num, show (1 + (-1 : ℝ)) / 2 = 0 by norm_num]
  simp_rw [Real.rpow_one, Real.rpow_zero, mul_one, div_neg, div_one, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_neg, ← Real.log_inv, inv_div]

/-- Canonical bridge identifying discrete $\alpha$-divergence with Amari's density
$\delta$-information separation `InformationTheory.deltaDivDensity` (`PaperLib`) at
$\delta = (1 - \alpha) / 2$. -/
theorem alphaDivergenceVec_eq_deltaDivDensity {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (α : ℝ) {p q : ι → ℝ} (hp_sum : ∑ i, p i = 1)
    (hq_sum : ∑ i, q i = 1) :
    alphaDivergenceVec α p q =
      PaperLib.InformationTheory.deltaDivDensity ((1 - α) / 2) p q (Measure.count : Measure ι) := by
  rw [alphaDivergenceVec_def, deltaDivDensity_def, integral_count]
  have hsum : ∑ i : ι, (((1 - α) / 2) * p i + (1 - (1 - α) / 2) * q i -
      p i ^ ((1 - α) / 2) * q i ^ (1 - (1 - α) / 2)) =
      1 - ∑ i : ι, p i ^ ((1 - α) / 2) * q i ^ ((1 + α) / 2) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, hq_sum,
      show 1 - (1 - α) / 2 = (1 + α) / 2 by ring]
    ring
  rw [hsum, show (((1 - α) / 2) * (1 - (1 - α) / 2))⁻¹ = 4 / (1 - α ^ 2) by
    rw [show ((1 - α) / 2) * (1 - (1 - α) / 2) = (1 - α ^ 2) / 4 by ring, inv_div]]

/-- Canonical measure-theoretic bridge identifying discrete $\alpha$-divergence for
$\alpha \in (-1, 1)$ with `InformationTheory.deltaDiv ((1 - α)/2) p.toMeasure q.toMeasure`
(`PaperLib`). -/
theorem alphaDivergenceVec_eq_deltaDiv {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1)
    (p q : PosProbDensity (Measure.count : Measure ι)) :
    alphaDivergenceVec α p q =
      PaperLib.InformationTheory.deltaDiv ((1 - α) / 2) p.toMeasure q.toMeasure := by
  have hδ : (1 - α) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hp_sum : ∑ i : ι, p i = 1 := by simpa [integral_count] using p.integral_eq_one
  have hq_sum : ∑ i : ι, q i = 1 := by simpa [integral_count] using q.integral_eq_one
  have hrn (r : PosProbDensity (Measure.count : Measure ι)) :
      (fun x ↦ (r.toMeasure.rnDeriv Measure.count x).toReal) =ᵐ[Measure.count] r := by
    filter_upwards [Measure.rnDeriv_withDensity₀ (Measure.count : Measure ι)
      r.integrable.aemeasurable.ennreal_ofReal] with x hx
    rw [PosProbDensity.toMeasure_def, hx, ENNReal.toReal_ofReal (r.nonneg x)]
  rw [alphaDivergenceVec_eq_deltaDivDensity α hp_sum hq_sum, ← p.toNonneg_toMeasure,
    ← q.toNonneg_toMeasure, deltaDiv_eq_deltaDivDensity hδ
    p.toNonneg.toMeasure_absolutelyContinuous q.toNonneg.toMeasure_absolutelyContinuous,
    deltaDivDensity_def, deltaDivDensity_def]
  congr 1
  refine integral_congr_ae ((hrn p).mp ((hrn q).mono fun x hxq hxp ↦ ?_))
  dsimp only
  have hxp' : (p.toMeasure.rnDeriv Measure.count x).toReal = p x := hxp
  have hxq' : (q.toMeasure.rnDeriv Measure.count x).toReal = q x := hxq
  rw [PosProbDensity.toNonneg_toMeasure, PosProbDensity.toNonneg_toMeasure, hxp', hxq']

/-- Dual potential $\psi_\alpha(\theta) = \frac{1-\alpha}{2} \sum_{i=1}^n f_\alpha^{-1}(\theta^i)$
(`preprint.tex` L465). -/
@[nolint defsWithUnderscore]
noncomputable def alphaDualPotential {n : ℕ} (α : ℝ) (θ : Fin n → ℝ) : ℝ :=
  ((1 - α) / 2) * ∑ i : Fin n, fMeanGenInv α (θ i)

theorem alphaDualPotential_def {n : ℕ} (α : ℝ) (θ : Fin n → ℝ) :
    alphaDualPotential α θ = ((1 - α) / 2) * ∑ i : Fin n, fMeanGenInv α (θ i) := by
  rw [alphaDualPotential]

/-- Gradient identity $\partial_i \psi_\alpha(\theta) = \eta_i$ (`preprint.tex` L465–471). -/
theorem coordPartial_alphaDualPotential {n : ℕ} {α : ℝ} (hα : α ≠ 1) {θ : Fin n → ℝ}
    (hθ : ∀ r, 0 < θ r) (i : Fin n) :
    coordPartial i (alphaDualPotential α) θ = dualEtaFromTheta α θ i := by
  have hne : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  have hterm : ∀ r ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun τ : Fin n → ℝ ↦ fMeanGenInv α (τ r))
        ((2 / (1 - α) * (θ r) ^ ((1 + α) / (1 - α))) • projR n r) θ := fun r _ ↦ by
    have hr := (Real.hasDerivAt_rpow_const (p := 2 / (1 - α))
      (Or.inl (hθ r).ne')).comp_hasFDerivAt θ (projR n r).hasFDerivAt
    rw [show 2 / (1 - α) - 1 = (1 + α) / (1 - α) by field_simp [hne]; ring] at hr
    exact hr.congr_of_eventuallyEq (.of_forall fun τ ↦ fMeanGenInv_of_ne_one hα (τ r))
  have hL := (HasFDerivAt.fun_sum hterm).const_mul ((1 - α) / 2)
  rw [coordPartial_def, show alphaDualPotential α =
    fun τ ↦ ((1 - α) / 2) * ∑ r : Fin n, fMeanGenInv α (τ r) from
      funext fun τ ↦ alphaDualPotential_def α τ, hL.fderiv]
  simp [Pi.single_apply, dualEtaFromTheta_apply]
  field_simp [hne]

private theorem fInterp_pos_of_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (α : ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < fInterp t α a b := by
  rw [fInterp_def]; by_cases hα : α = 1
  · rw [hα, fMeanGenInv_one]; exact Real.exp_pos _
  · have hA : 0 < fMeanGen α a := by rw [fMeanGen_of_ne_one hα]; exact Real.rpow_pos_of_pos ha _
    have hB : 0 < fMeanGen α b := by rw [fMeanGen_of_ne_one hα]; exact Real.rpow_pos_of_pos hb _
    have hc : 0 < (1 - t) * fMeanGen α a + t * fMeanGen α b :=
      (eq_or_lt_of_le ht.1).elim (fun h0 ↦ by simpa [← h0] using hA) fun ht0 ↦
        add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hA.le) (mul_pos ht0 hB)
    rw [fMeanGenInv_of_ne_one hα]; exact Real.rpow_pos_of_pos hc _

/-- Positivity of the normalized discrete $\alpha$-geodesic (`preprint.tex` L447–454). -/
theorem alphaGeodesicVec_pos {ι : Type*} [Fintype ι] {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (α : ℝ) {p q : ι → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) (i : ι) :
    0 < alphaGeodesicVec t α p q i := by
  rw [alphaGeodesicVec_def]
  exact div_pos (fInterp_pos_of_pos ht α (hp i) (hq i))
    (Finset.sum_pos (fun j _ ↦ fInterp_pos_of_pos ht α (hp j) (hq j)) ⟨i, Finset.mem_univ i⟩)

/-- Unit normalization $\sum_i r_i(t) = 1$ (`preprint.tex` L453). -/
theorem sum_alphaGeodesicVec_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (α : ℝ) {p q : ι → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) :
    ∑ i : ι, alphaGeodesicVec t α p q i = 1 := by
  simp_rw [alphaGeodesicVec_def, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun j _ ↦ fInterp_pos_of_pos ht α (hp j) (hq j))
    Finset.univ_nonempty).ne'

end KLThirdDerivativeAndLimits

section CategoricalInstantiations

private theorem cat_stat_sum {n : ℕ} (θ : Fin n → ℝ) (x : Fin (n + 1)) :
    (∑ r : Fin n, θ r * if x = r.succ then 1 else 0) = Fin.cases 0 θ x :=
  Fin.cases (Finset.sum_eq_zero fun r _ ↦ by
    rw [ite_eq_right_iff.mpr (Fin.succ_ne_zero r).symm.elim, mul_zero])
    (fun s ↦ by simp [Fin.succ_inj]) x

/-- Categorical exponential family on `Fin (n + 1)` under counting measure, with natural
parameter $\theta \in \mathbb{R}^n$ and
$\psi(\theta) = \log(1 + \sum_{r=0}^{n-1} e^{\theta_r})$. -/
@[nolint defsWithUnderscore]
noncomputable def categoricalExpFamily (n : ℕ) :
    ExponentialDensityFamily (Measure.count : Measure (Fin (n + 1))) n where
  domain := Set.univ; isOpen_domain := isOpen_univ; nonempty_domain := Set.univ_nonempty
  sufficientStat x r := if x = r.succ then 1 else 0; carrierLog _ := 0
  logPartition θ := Real.log (1 + ∑ r : Fin n, Real.exp (θ r))
  aestronglyMeasurable_stat _ := Measurable.of_discrete.aestronglyMeasurable
  aestronglyMeasurable_carrier := aestronglyMeasurable_const
  contDiffOn_logPartition := ((contDiff_const.add (ContDiff.sum fun r _ ↦
    (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) r).exp)).log fun θ ↦ (add_pos_of_pos_of_nonneg
      zero_lt_one (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)).ne').contDiffOn
  integral_exp_eq_one θ _ := by
    let Z := 1 + ∑ r : Fin n, Real.exp (θ r)
    have hZ : 0 < Z := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    rw [integral_count, Fin.sum_univ_succ]
    simp only [cat_stat_sum, Fin.cases_zero, Fin.cases_succ, add_zero, Real.exp_sub,
      Real.exp_zero, ← Finset.sum_div, ← add_div]
    rw [Real.exp_log hZ]
    exact div_self hZ.ne'
  local_exp_dom θ₀ _ := by
    refine ⟨Set.univ, Filter.univ_mem, Set.Subset.rfl, fun _ ↦ (8 : ℝ), integrable_const _,
      fun θ _ x ↦ ?_⟩
    let Z := 1 + ∑ r : Fin n, Real.exp (θ r)
    have hZ : 0 < Z := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    have hle : Real.exp ((∑ a : Fin n, θ a * if x = a.succ then 1 else 0) + 0 - Real.log Z) ≤
        1 := by
      rw [cat_stat_sum, add_zero, Real.exp_sub, Real.exp_log hZ, div_le_one hZ]
      refine Fin.cases (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
        (Real.exp_pos _).le) |>.trans_eq' (by simp)) (fun s ↦ by
        simpa using (Finset.single_le_sum (fun r _ ↦ (Real.exp_pos (θ r)).le)
          (Finset.mem_univ s)).trans (le_add_of_nonneg_left zero_le_one)) x
    have hb (u : Fin n) : 1 + |(if x = u.succ then (1 : ℝ) else 0)| ≤ 2 := by
      split_ifs <;> norm_num
    refine ⟨hle.trans (by norm_num), fun r s t ↦ (mul_le_mul (mul_le_mul (mul_le_mul hle (hb r)
      (by positivity) zero_le_one) (hb s) (by positivity) (by positivity)) (hb t)
      (by positivity) (by positivity)).trans (by norm_num)⟩

private theorem coordPartial_categoricalExp_logPartition (n : ℕ) (θ : Fin n → ℝ) (i : Fin n) :
    coordPartial i (categoricalExpFamily n).logPartition θ =
      Real.exp (θ i) / (1 + ∑ r : Fin n, Real.exp (θ r)) := by
  let Z : (Fin n → ℝ) → ℝ := fun τ ↦ 1 + ∑ r : Fin n, Real.exp (τ r)
  have hZ : Z θ ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)).ne'
  have hd : ∀ r ∈ (Finset.univ : Finset (Fin n)),
      DifferentiableAt ℝ (fun τ : Fin n → ℝ ↦ Real.exp (τ r)) θ := fun r _ ↦
    ((contDiffAt_apply ℝ (fun _ : Fin n ↦ ℝ) (n := 1) r θ).differentiableAt one_ne_zero).exp
  have hlog := coordPartial_log i ((differentiableAt_const (1 : ℝ)).add (.fun_sum hd)) hZ
  have hadd := coordPartial_add i (differentiableAt_const (1 : ℝ)) (.fun_sum hd)
  rw [coordPartial_const, zero_add] at hadd
  change coordPartial i (fun τ ↦ Real.log (Z τ)) θ = Real.exp (θ i) / Z θ
  change coordPartial i (fun τ ↦ Real.log (Z τ)) θ = coordPartial i Z θ / Z θ at hlog
  change coordPartial i Z θ = coordPartial i (fun τ ↦ ∑ r : Fin n, Real.exp (τ r)) θ at hadd
  rw [hlog, hadd, coordPartial_sum Finset.univ i _ hd]
  have ht (r : Fin n) : coordPartial i (fun τ : Fin n → ℝ ↦ Real.exp (τ r)) θ =
      if r = i then Real.exp (θ r) else 0 := by
    have hL := (projR n r).hasFDerivAt (x := θ)
    have he := coordPartial_exp i hL.differentiableAt
    change coordPartial i (fun τ ↦ Real.exp (τ r)) θ = Real.exp (θ r) *
      coordPartial i (projR n r) θ at he
    rw [he, coordPartial_def, hL.fderiv]
    simp [Pi.single_apply, eq_comm]
  simp [ht]

/-- Score coordinate partial $\partial_r \ell_x(\theta)$ of `categoricalExpFamily n`. -/
theorem categoricalExpFamily_coordPartial_logLikelihood (n : ℕ) (θ : Fin n → ℝ)
    (x : Fin (n + 1)) (r : Fin n) :
    coordPartial r ((categoricalExpFamily n).toParametric.logLikelihood x) θ =
      (if x = r.succ then 1 else 0) - Real.exp (θ r) / (1 + ∑ a : Fin n, Real.exp (θ a)) := by
  have h0 : (categoricalExpFamily n).toParametric.logLikelihood x =
      fun τ ↦ (∑ a : Fin n, τ a * (categoricalExpFamily n).sufficientStat x a) +
        (categoricalExpFamily n).carrierLog x - (categoricalExpFamily n).logPartition τ :=
    funext fun τ ↦ by
      rw [ParametricDensityFamily.logLikelihood_def,
        (categoricalExpFamily n).toParametric_density (Set.mem_univ τ) x,
        ExponentialDensityFamily.densityFun_def, Real.log_exp]
  rw [h0, (categoricalExpFamily n).coordPartial_exponent (Set.mem_univ θ) x r,
    coordPartial_categoricalExp_logPartition]
  rfl

@[simp]
theorem categoricalExpFamily_domain (n : ℕ) : (categoricalExpFamily n).domain = Set.univ := by
  rw [categoricalExpFamily]

theorem categoricalExpFamily_densityFun (n : ℕ) (θ : Fin n → ℝ) (x : Fin (n + 1)) :
    (categoricalExpFamily n).densityFun θ x =
      Real.exp ((Fin.cases 0 θ x) - Real.log (1 + ∑ r : Fin n, Real.exp (θ r))) := by
  rw [ExponentialDensityFamily.densityFun_def]
  dsimp only [categoricalExpFamily]
  rw [cat_stat_sum, add_zero]

private theorem score_eq_zero_of_scoreOp_eq_zero {m n : ℕ}
    (S : ParametricDensityFamily (Measure.count : Measure (Fin m)) n) {ξ : Fin n → ℝ}
    (hξ : ξ ∈ S.domain) {v : Fin n → ℝ} (hv : S.scoreOp ξ hξ v = 0) (x : Fin m) :
    ∑ r : Fin n, v r * coordPartial r (S.logLikelihood x) ξ = 0 := by
  have hquad : S.fisherMetricBilin ξ v v = 0 := by
    have hb := S.fisherBilin_scoreOp_eq hξ v v
    rw [InformationTheory.fisherBilin_apply, hv, inner_zero_left] at hb
    exact hb.symm
  have hsum : S.fisherMetricBilin ξ v v = ∑ y : Fin m, S.density ξ y *
      (∑ r : Fin n, v r * coordPartial r (S.logLikelihood y) ξ) ^ 2 := by
    rw [ParametricDensityFamily.fisherMetricBilin_def]
    simp_rw [ParametricDensityFamily.fisherMetricComp_def, ← integral_mul_const]
    have h1 (r : Fin n) : ∑ s : Fin n, ∫ y, S.density ξ y * coordPartial r (S.logLikelihood y) ξ *
        coordPartial s (S.logLikelihood y) ξ * v r * v s ∂(Measure.count : Measure (Fin m)) =
        ∫ y, ∑ s : Fin n, S.density ξ y * coordPartial r (S.logLikelihood y) ξ *
          coordPartial s (S.logLikelihood y) ξ * v r * v s
          ∂(Measure.count : Measure (Fin m)) :=
      (integral_finsetSum Finset.univ fun s _ ↦ Integrable.of_finite).symm
    simp_rw [h1]
    rw [← integral_finsetSum Finset.univ fun r _ ↦ Integrable.of_finite, integral_count]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hsum] at hquad
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
    mul_nonneg ((S.density ξ).nonneg y) (sq_nonneg _)).mp hquad x (Finset.mem_univ x)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left ((S.density ξ).ne_zero x))

/-- Fisher matrix of `categoricalExpFamily n` is strictly positive definite at every parameter
$\theta \in \mathbb{R}^n$. -/
theorem categoricalExpFamily_posDef (n : ℕ) (θ : Fin n → ℝ) :
    (Matrix.of ((categoricalExpFamily n).toParametric.fisherMetricComp θ)).PosDef := by
  have hθd : θ ∈ (categoricalExpFamily n).toParametric.domain := by
    simp [categoricalExpFamily]
  rw [(categoricalExpFamily n).toParametric.posDef_fisherMetricMatrix_iff_injective hθd,
    injective_iff_map_eq_zero]
  intro v hv
  have hz := score_eq_zero_of_scoreOp_eq_zero (categoricalExpFamily n).toParametric hθd hv
  have h0 := hz 0
  simp_rw [categoricalExpFamily_coordPartial_logLikelihood] at h0
  have hne0 : ∀ r : Fin n, ((0 : Fin (n + 1)) = r.succ) ↔ False :=
    fun r ↦ ⟨fun h ↦ Fin.succ_ne_zero r h.symm, False.elim⟩
  simp only [hne0, ite_false, zero_sub, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h0
  ext s
  have hs := hz s.succ
  simp_rw [categoricalExpFamily_coordPartial_logLikelihood, Fin.succ_inj, eq_comm (a := s),
    mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, h0, sub_zero] at hs
  exact hs

/-- Special case at $\theta = 0$: Fisher matrix of `categoricalExpFamily n` is strictly positive
definite. -/
theorem categoricalExpFamily_posDef_zero (n : ℕ) :
    (Matrix.of ((categoricalExpFamily n).toParametric.fisherMetricComp 0)).PosDef :=
  categoricalExpFamily_posDef n 0

/-- Non-flatness witness on `Fin 3` ($n = 2$): `categoricalExpFamily 2` is NOT
$\nabla^{(0)}$-flat at $\theta = 0$ ($\Gamma^{(0)}_{00,0}(0) = 1/27 \neq 0$). -/
theorem categoricalExpFamily_not_isCoordAlphaFlat_zero :
    ¬ (categoricalExpFamily 2).toParametric.IsCoordAlphaFlat 0 := by
  intro hflat
  have h0d : (0 : Fin 2 → ℝ) ∈ (categoricalExpFamily 2).toParametric.domain := by
    simp [categoricalExpFamily]
  have h0 := ((categoricalExpFamily 2).toParametric.isCoordAlphaFlat_iff 0).mp hflat 0 h0d 0 0 0
  rw [ParametricDensityFamily.alphaChristoffel_zero _ h0d,
    ParametricDensityFamily.leviCivitaChristoffel_eq_midpoint _ h0d,
    show (categoricalExpFamily 2).toParametric.eChristoffel 0 0 0 0 = 0 from
      by simpa [ParametricDensityFamily.alphaChristoffel_one] using
        ((categoricalExpFamily 2).toParametric.isCoordAlphaFlat_iff 1).mp
          (categoricalExpFamily 2).isCoordAlphaFlat_one 0 h0d 0 0 0,
    add_zero, (categoricalExpFamily 2).mChristoffel_eq_score_triple (Set.mem_univ 0),
    integral_count, Fin.sum_univ_three] at h0
  have hp (x : Fin 3) : (categoricalExpFamily 2).toParametric.density 0 x = 1 / 3 := by
    rw [(categoricalExpFamily 2).toParametric_density (Set.mem_univ 0) x,
      ExponentialDensityFamily.densityFun_def]
    simp only [categoricalExpFamily, Fin.sum_univ_two, Pi.zero_apply, zero_mul, add_zero,
      zero_sub, Real.exp_zero, Real.exp_neg]
    norm_num [Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  simp only [hp, categoricalExpFamily_coordPartial_logLikelihood, Pi.zero_apply, Real.exp_zero,
    Fin.sum_univ_two] at h0
  norm_num at h0

/-- Counterexample to `preprint.tex` line 820 without the normalization factor
$c(\lambda) = e^{-\psi_{\mathrm{ex}}(\lambda)}$: on `categoricalExpFamily 1`, at $\theta_p = 0$,
$\theta_q = 2$, and $\lambda = 1/2$, the geodesic density differs strictly from the unnormalized
$f$-interpolation at $x = 0$. -/
theorem not_categoricalExpFamily_density_geodesic_eq_fInterp :
    let E := categoricalExpFamily 1
    let θ_p : Fin 1 → ℝ := 0
    let θ_q : Fin 1 → ℝ := fun _ ↦ 2
    let lam : ℝ := 2⁻¹
    E.toParametric.density ((1 - lam) • θ_p + lam • θ_q) 0 ≠
      fInterp lam 1 (E.toParametric.density θ_p 0) (E.toParametric.density θ_q 0) := by
  dsimp only
  rw [(categoricalExpFamily 1).toParametric_density (Set.mem_univ _) 0,
    (categoricalExpFamily 1).toParametric_density (Set.mem_univ _) 0,
    (categoricalExpFamily 1).toParametric_density (Set.mem_univ _) 0,
    ExponentialDensityFamily.densityFun_def, ExponentialDensityFamily.densityFun_def,
    ExponentialDensityFamily.densityFun_def, fInterp_one]
  simp only [categoricalExpFamily, cat_stat_sum, Fin.cases_zero, Fin.sum_univ_one, Fin.isValue,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, zero_add, add_zero,
    zero_sub]
  rw [Real.log_exp, Real.log_exp, Real.exp_neg, Real.exp_log (by positivity)]
  rw [show (1 - (2⁻¹ : ℝ)) * -Real.log (1 + Real.exp 0) +
      2⁻¹ * -Real.log (1 + Real.exp 2) =
      -(Real.log (1 + Real.exp 0) * (2⁻¹ : ℝ) + Real.log (1 + Real.exp 2) * (2⁻¹ : ℝ)) by ring,
    Real.exp_neg, Real.exp_add, ← Real.rpow_def_of_pos (by positivity),
    ← Real.rpow_def_of_pos (by positivity)]
  intro h
  have h1 : 1 + Real.exp (2⁻¹ * 2) =
      (1 + Real.exp 0) ^ (2⁻¹ : ℝ) * (1 + Real.exp 2) ^ (2⁻¹ : ℝ) := inv_injective h
  have hsq := congrArg (· ^ 2) h1
  rw [mul_pow, ← Real.rpow_natCast ((1 + Real.exp 0) ^ _),
    ← Real.rpow_natCast ((1 + Real.exp 2) ^ _),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at hsq
  norm_num [Real.exp_zero] at hsq
  have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he2] at hsq
  have hne : (Real.exp 1 - 1) ^ 2 = 0 := by linarith
  have he1 : Real.exp 1 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hne)
  linarith [Real.add_one_lt_exp (one_ne_zero)]

/-- Concrete mixture family on `Fin (n + 1)` under counting measure with diagonally dominant
component densities $p_k(x) = 1/2$ at $x = k$ and $1/(2n)$ elsewhere (for $n \ge 1$). -/
@[nolint defsWithUnderscore]
noncomputable def categoricalMixFamily (n : ℕ) :
    MixtureDensityFamily (Measure.count : Measure (Fin (n + 1))) n where
  components k := finPosDensity
    (fun x ↦ if n = 0 then 1 else if x = k then (1 : ℝ) / 2 else 1 / (2 * n))
    (fun x ↦ by split_ifs <;> positivity) (by
      rcases eq_or_ne n 0 with rfl | hn; · simp
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        Finset.sum_congr (g := fun _ : Fin (n + 1) ↦ 1 / (2 * (n : ℝ))) rfl fun x hx ↦ by
          simp [hn, Finset.ne_of_mem_erase hx]]
      simp [hn]; field_simp [hn0]; ring)

private theorem categoricalMix_log1 (x : Fin 3) (r : Fin 2) :
    coordPartial r ((categoricalMixFamily 2).toParametric.logLikelihood x)
      (fun _ : Fin 2 ↦ (1 : ℝ) / 4) =
      ((categoricalMixFamily 2).components r.succ x - (categoricalMixFamily 2).components 0 x) /
        (categoricalMixFamily 2).densityFun (fun _ ↦ 1 / 4) x := by
  have hη₀ : (fun _ : Fin 2 ↦ (1 : ℝ) / 4) ∈ openSimplex 2 :=
    (mem_openSimplex_iff 2 _).mpr ⟨fun _ ↦ by norm_num, by simp; norm_num⟩
  have hη : (fun _ : Fin 2 ↦ (1 : ℝ) / 4) ∈ (categoricalMixFamily 2).toParametric.domain := by
    rw [MixtureDensityFamily.toParametric_domain]; exact hη₀
  rw [ParametricDensityFamily.coordPartial_logLikelihood _ hη x r,
    coordPartial_congrOn (isOpen_openSimplex 2) hη₀ r fun τ hτ ↦
      (categoricalMixFamily 2).toParametric_density hτ x,
    (categoricalMixFamily 2).coordPartial_densityFun _ x r,
    (categoricalMixFamily 2).toParametric_density hη₀ x]

/-- Fisher matrix of `categoricalMixFamily 2` at $(1/4, 1/4) \in \Delta_2$ is strictly
positive definite. -/
theorem categoricalMixFamily_posDef :
    (Matrix.of ((categoricalMixFamily 2).toParametric.fisherMetricComp
      (fun _ : Fin 2 ↦ (1 : ℝ) / 4))).PosDef := by
  have hη : (fun _ : Fin 2 ↦ (1 : ℝ) / 4) ∈ (categoricalMixFamily 2).toParametric.domain := by
    rw [MixtureDensityFamily.toParametric_domain]
    exact (mem_openSimplex_iff 2 _).mpr ⟨fun _ ↦ by norm_num, by simp; norm_num⟩
  rw [(categoricalMixFamily 2).toParametric.posDef_fisherMetricMatrix_iff_injective hη,
    injective_iff_map_eq_zero]
  intro v hv
  have hz := score_eq_zero_of_scoreOp_eq_zero (categoricalMixFamily 2).toParametric hη hv
  have h1 := hz 1; have h2 := hz 2
  simp_rw [Fin.sum_univ_two, categoricalMix_log1, categoricalMixFamily,
    MixtureDensityFamily.densityFun_def, Fin.sum_univ_two, finPosDensity_apply] at h1 h2
  norm_num [Fin.ext_iff] at h1 h2
  ext r; fin_cases r <;> [exact h1; exact h2]

/-- Non-flatness witness on `Fin 3` ($n = 2$): `categoricalMixFamily 2` is NOT
$\nabla^{(0)}$-flat at $(1/4, 1/4) \in \Delta_2$. -/
theorem categoricalMixFamily_not_isCoordAlphaFlat_zero :
    ¬ (categoricalMixFamily 2).toParametric.IsCoordAlphaFlat 0 := by
  intro hflat
  have hη₀ : (fun _ : Fin 2 ↦ (1 : ℝ) / 4) ∈ openSimplex 2 :=
    (mem_openSimplex_iff 2 _).mpr ⟨fun _ ↦ by norm_num, by simp; norm_num⟩
  have hη : (fun _ : Fin 2 ↦ (1 : ℝ) / 4) ∈ (categoricalMixFamily 2).toParametric.domain := by
    rw [MixtureDensityFamily.toParametric_domain]; exact hη₀
  have h0 := ((categoricalMixFamily 2).toParametric.isCoordAlphaFlat_iff 0).mp hflat _ hη 0 0 0
  rw [ParametricDensityFamily.alphaChristoffel_zero _ hη,
    ParametricDensityFamily.leviCivitaChristoffel_eq_midpoint _ hη,
    show (categoricalMixFamily 2).toParametric.mChristoffel _ 0 0 0 = 0 from
      by simpa [ParametricDensityFamily.alphaChristoffel_neg_one] using
        ((categoricalMixFamily 2).toParametric.isCoordAlphaFlat_iff (-1)).mp
          (categoricalMixFamily 2).isCoordAlphaFlat_neg_one _ hη 0 0 0,
    zero_add, ParametricDensityFamily.eChristoffel_def] at h0
  have hp2 (x : Fin 3) : coordPartial 0 (coordPartial 0
      (fun ζ ↦ (categoricalMixFamily 2).toParametric.density ζ x))
      (fun _ : Fin 2 ↦ (1 : ℝ) / 4) = 0 := by
    rw [coordPartial_congrOn (isOpen_openSimplex 2) hη₀ 0 fun τ hτ ↦ by
      rw [coordPartial_congrOn (isOpen_openSimplex 2) hτ 0 fun t ht ↦
        (categoricalMixFamily 2).toParametric_density ht x,
        (categoricalMixFamily 2).coordPartial_densityFun τ x 0], coordPartial_const]
  have h2l (x : Fin 3) : coordPartial 0 (coordPartial 0
      ((categoricalMixFamily 2).toParametric.logLikelihood x))
      (fun _ : Fin 2 ↦ (1 : ℝ) / 4) =
      -(coordPartial 0 ((categoricalMixFamily 2).toParametric.logLikelihood x)
        (fun _ : Fin 2 ↦ (1 : ℝ) / 4)) ^ 2 := by
    have hrel := (categoricalMixFamily 2).toParametric.coordPartial_two_logLikelihood_add_mul hη x
      0 0
    rw [hp2 x, zero_div] at hrel
    linarith [sq (coordPartial 0 ((categoricalMixFamily 2).toParametric.logLikelihood x)
      (fun _ : Fin 2 ↦ (1 : ℝ) / 4))]
  simp_rw [h2l, (categoricalMixFamily 2).toParametric_density hη₀, categoricalMix_log1] at h0
  rw [integral_count, Fin.sum_univ_three] at h0
  simp only [categoricalMixFamily, MixtureDensityFamily.densityFun_def, Fin.sum_univ_two,
    finPosDensity_apply] at h0
  norm_num [Fin.ext_iff] at h0

end CategoricalInstantiations

end Papers.arxiv_2103_17060
