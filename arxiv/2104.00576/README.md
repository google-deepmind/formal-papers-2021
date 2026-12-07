# Characteristics of Conformal Ricci Soliton on Warped Product Spaces (`arXiv:2104.00576v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Dipen Ganguly, Nirabhra Basu, and Arindam Bhattacharyya**,
*Characteristics of conformal Ricci soliton on warped product spaces*, `arXiv:2104.00576v1` (2021).

All definitions, lemmas, propositions, theorems, corollaries, amended statements, counterexamples,
and witnesses in this directory are formalized in `namespace Papers.arxiv_2104_00576` on smooth
Riemannian and Lorentzian manifold carriers from `Mathlib`, `TauCeti`, and `PaperLib`, and are
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external
megatheorems or conditional hypotheses.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Dipen
Ganguly, Nirabhra Basu, and Arindam Bhattacharyya, *Characteristics of conformal Ricci soliton on
warped product spaces* (`arXiv:2104.00576v1`, `main.tex`), together
with the amended statements and compiling counterexamples in `namespace Papers.arxiv_2104_00576`.

### 1. Logarithmic Hessian Remainder in Base Reductions (Eq. 2.7, Theorem 2.1, Theorem 2.2(1), Theorem 3.1)

- **Source locations**: `main.tex`, lines 138–160 (Eq. 2.6–2.7 and Theorem 2.1, base conclusion),
  lines 180–210 (Eq. 2.10 and Theorem 2.2(1)), and lines 246–267 (Theorem 3.1 and Eq. 3.3).
- **Observation**: Because $\nabla^B \ln f = f^{-1} \nabla^B f$, differentiating along $U$ adds the
  product-rule term $-f^{-2} U(f)\,\nabla^B f$, i.e.
  $$\mathrm{Hess}^B(\ln f)(U, V) = \frac{1}{f}\,\mathrm{Hess}^B f(U, V) - \frac{1}{f^2}\,df(U)\,df(V)$$
  (`hessian_log`). Consequently,
  $$(\mathcal{L}^B_{\xi_B - n\nabla^B \ln f} g_B)(U, V)
    = (\mathcal{L}^B_{\xi_B} g_B)(U, V) - \frac{2n}{f}\,\mathrm{Hess}^B f(U, V)
      + \frac{2n}{f^2}\,df(U)\,df(V)$$
  (`lieDerivMetric_sub_n_mgradient_log`), so the base equations carry an additional remainder term
  $\frac{2n}{f^2}\,df \otimes df$ whenever $df \neq 0$.
- **Amended statements and counterexamples**:
  - Amended theorems: `theorem_2_1_base_repaired`, `theorem_2_2_base_repaired` (`Basic.lean`), and
    `theorem_3_1_repaired` (`SpecialFields.lean`), together with constant-warping specializations
    `theorem_2_1_base_of_const`, `theorem_2_2_base_of_const`, and `theorem_3_1_of_const`.
  - Counterexamples on 3-dimensional hyperbolic space $\mathbb{R} \times_{\exp} \mathbb{R}^2$
    (`TauCeti.Manifold.horosphericalWarpedMetric 2`, $\xi = 0$, $\varphi = 0$, $\lambda = 0$,
    $p = 10/3$, $\mu = -4$): `theorem_2_1_counterexample`, `theorem_2_2_base_counterexample`
    (`Basic.lean`), and `theorem_3_1_counterexample` (`SpecialFields.lean`).

### 2. Warping-Derivative Hypothesis in Horizontal Killing Criterion (Proposition 3.1(1))

- **Source location**: `main.tex`, lines 228–242 (Proposition 3.1(1)).
- **Observation**: For a horizontal lift $\xi = (\xi_B, 0)$ whose base component $\xi_B$ is Killing
  on $(B, g_B)$, Eq. (2.2) gives $\mathcal{L}_\xi g = 2 f\,\xi_B(f)\,g_F$, which vanishes precisely
  when $\xi_B(f) = 0$ (as stated in the closely related Theorem 3.2 at line 272).
- **Amended statement and counterexample**:
  - Amended theorem: `prop_3_1_base_repaired` (`SpecialFields.lean`).
  - Counterexample on $\mathbb{R} \times_{\exp(\exp(-t))} \mathbb{R}^2$ with Killing field
    $\xi_B = \partial_t$ on $(\mathbb{R}, dt^2)$ and $\xi = (\partial_t, 0)$:
    `prop_3_1_base_counterexample` (`SpecialFields.lean`).

### 3. Factor Normalization and Manifold Dimension in Concircular / Concurrent Solitons (Theorem 4.1, Corollary 4.1(2), Theorem 4.2(1))

- **Source locations**: `main.tex`, lines 378–408 (Theorem 4.1), lines 410–419 (Corollary 4.1(2)),
  and lines 421–425, 465 (Theorem 4.2(1)).
- **Observations**:
  1. In Theorem 4.1(1), substituting $\mathcal{L}_\xi g = 2\alpha g$ into
     $\mathcal{L}_\xi g + 2\,\mathrm{Ric} = \mu g$ divides $\mu$ by $2$, giving
     $\mathrm{Ric} = (\frac{\mu}{2} - \alpha) g$ rather than $(\mu - 2\alpha) g$.
  2. In Theorem 4.1(2), tracing $\mathrm{Ric} = (\frac{\mu}{2} - \alpha) g$ under $r(g) = -1$ with
     $\mu = 2\lambda - (p + \frac{2}{n})$ cancels $-\frac{1}{n}$ on both sides, giving
     $\lambda = \frac{p}{2} + \alpha$ rather than the sign of $p + 2\alpha + \frac{1}{n}$.
  3. In Corollary 4.1, Part (1) holds verbatim (`corollary_4_1_einstein`) because concurrency
     ($\nabla_X \xi = X$) forces $\mathrm{Ric}(\xi, \cdot) = 0$ and $\mu = 2$ in positive dimension
     (`IsConcurrentField.factor_eq_two_of_conformalRicciSoliton`), so $\frac{\mu}{2} - 1 = \mu - 2 = 0$.
     In Part (2), substituting $\mu = 2$ into $2\lambda - (p + \frac{2}{n}) = 2$ gives
     $\lambda = \frac{p}{2} + 1 + \frac{1}{n}$ (same sign as $p + 2 + \frac{2}{n}$ rather than
     $p + 2 + \frac{1}{n}$).
  4. In Theorem 4.2(1), evaluating Eq. (1.1) on $M = B \times_f F$ with $\dim B = m$ and
     $\dim F = n$ uses the manifold dimension $\dim M = m + n$, giving
     $\lambda = \frac{p}{2} + 1 + \frac{1}{m + n}$ rather than $\frac{p}{2} + \frac{1}{n} + 1$.
- **Amended statements and counterexamples** (`Concurrent.lean`):
  - Amended theorems: `theorem_4_1_einstein_repaired`, `theorem_4_1_type_repaired`,
    `theorem_4_1_type_signs_repaired`, `corollary_4_1_type_repaired`,
    `corollary_4_1_type_signs_repaired`, `theorem_4_2_factor_eq_two`, `theorem_4_2_type_repaired`,
    and `theorem_4_2_type_signs_repaired`.
  - Counterexamples: `theorem_4_1_einstein_counterexample` ($\mathbb{R} \times_{\exp} \mathbb{R}^2$
    with $\alpha(t, y) = e^t$), `theorem_4_1_type_counterexample`
    ($\mathbb{R} \times_{\exp(t/\sqrt{6})} \mathbb{R}^2$ with $r(g) = -1$),
    `corollary_4_1_type_counterexample` ($\mathbb{R}^3$ with radial $\xi(x) = x$), and
    `theorem_4_2_type_counterexample` ($\mathbb{R} \times_1 \mathbb{R}^2$).

### 4. Lorentzian Gradient Sign and Spacetime Dimension on GRW Spacetimes (Eq. 5.4–5.9, Theorem 5.1(1))

- **Source locations**: `main.tex`, lines 503–571 (Theorem 5.1(1) and Eq. 5.2, 5.4–5.9).
- **Observations**:
  1. For $\varphi(t, y) = \int_c^t f(z)\,dz$ on $(I \times_f F, -dt^2 \oplus f^2 g_F)$, since
     $g(\partial_t, \partial_t) = -1$ and $d\varphi = f(t)\,dt$, the Lorentzian gradient is
     $\mathrm{grad}_g \varphi = -f(t)\,\partial_t$ (`lorentzGrad_grwPotential`) rather than
     $+f(t)\,\partial_t$. Consequently $H^\varphi = -\dot{f}\,g$ (`lorentzHessian_grwPotential`) and
     $\mathcal{L}_{\mathrm{grad}_g \varphi} g = -2\dot{f}\,g$
     (`lieDerivMetric_lorentzGrad_grwPotential`), giving
     $\mathrm{Ric} = (\frac{\mu}{2} + \dot{f})\,g$ (`eq_5_9_repaired_withFactor`).
  2. In addition, Eq. (5.2) and (5.9) write $\frac{2}{n}$ / $\frac{1}{n}$ with fiber dimension
     $n = \dim F$ rather than total spacetime dimension $1 + n = \dim M$.
  3. Under either dimension parameter $d \in \{n, 1 + n\}$, Ricci flatness is equivalent to
     $\lambda = -\dot{f} + \frac{p}{2} + \frac{1}{d}$ (`theorem_5_1_part1_withFactor_repaired`,
     `theorem_5_1_part1_repaired`). In fiber dimension $n = 1$, the unnegated relation
     $\lambda = \dot{f} + \frac{p}{2} + \frac{1}{d}$ admits non-Ricci-flat solutions, whereas for
     $n \ge 2$ globally the GRW Ricci equations force $\dot{f} = 0$ so $(M, g)$ is indeed Ricci
     flat (`theorem_5_1_part1_of_two_le_finrank`). Theorem 5.1(2) holds verbatim in all dimensions
     (`theorem_5_1_part2`).
- **Amended statements and counterexamples** (`Spacetime.lean`):
  - Amended theorems: `eq_5_9_repaired_withFactor`, `eq_5_9_repaired`,
    `theorem_5_1_part1_withFactor_repaired`, `theorem_5_1_part1_repaired`, and
    `theorem_5_1_part1_of_two_le_finrank`.
  - Counterexamples: `eq_5_9_counterexample` on 4-dimensional de Sitter space
    $\mathbb{R} \times_{\exp} \mathbb{R}^3$, and `theorem_5_1_part1_counterexample` on
    $(0, 1) \times_{(1 - t)^{-1}} \mathbb{R}$ (covering both $d = 2 = \dim M$ and
    $d = 1 = \dim F$).

## Source & Attribution

- **Title**: *Characteristics of conformal Ricci soliton on warped product spaces*
- **Author(s)**: Dipen Ganguly, Nirabhra Basu, Arindam Bhattacharyya
- **Copyright**: Copyright © 2021 Dipen Ganguly, Nirabhra Basu, Arindam Bhattacharyya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.00576 (`arXiv:2104.00576v1`); arXiv math.DG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2104_00576.lean`: Top-level umbrella re-exporting all modules of the paper.
- `Papers/arxiv_2104_00576/Basic.lean` (Sections 1–2):
  - Conformal Ricci soliton and conformal gradient Ricci soliton predicates
    (`IsConformalRicciSolitonWithFactor`, `IsConformalRicciSoliton`,
    `IsConformalGradientRicciSolitonWithFactor`, `IsConformalGradientRicciSoliton`) and bridges to
    `TauCeti.Manifold.IsConformalRicciSoliton` and `TauCeti.Manifold.IsRicciSoliton`.
  - Bishop–O'Neill warped-product connection and Ricci curvature formulas (Lemma 1.1:
    `warped_leviCivitaConnection_horizontal_vertical`,
    `warped_leviCivitaConnection_vertical_horizontal`, `warped_ricciTensor_horizontal_vertical`,
    `warped_ricciTensor_horizontal`, `warped_ricciTensor_vertical`), warped Lie-derivative
    splitting (`warped_lieDerivMetric_prodVectorField`), and full Ricci decomposition
    (`warped_ricciTensor_eq_tilde`).
  - Base and fiber conformal (gradient) Ricci soliton reductions (Theorems 2.1 and 2.2),
    logarithmic Hessian chain rule (`hessian_log`), repaired base reductions
    (`theorem_2_1_base_repaired`, `theorem_2_2_base_repaired`), constant-warping specializations
    (`theorem_2_1_base_of_const`, `theorem_2_2_base_of_const`), fiber reductions
    (`theorem_2_1_fiber`, `theorem_2_2_fiber`), and hyperbolic counterexamples
    (`theorem_2_1_counterexample`, `theorem_2_2_base_counterexample`).
- `Papers/arxiv_2104_00576/SpecialFields.lean` (Section 3):
  - Metric Lie-derivative characterizations of Killing and conformal vector fields (Definition 3.1:
    `isKillingField_iff_lieDerivMetric`, `isConformalKillingFieldWith_half_iff`,
    `isConformalKillingFieldWith_iff_two_mul`).
  - Horizontal and vertical Killing Einstein criteria (Proposition 3.1: `prop_3_1_base_repaired`,
    `prop_3_1_base_counterexample`, `prop_3_1_fiber`; Theorem 3.2: `theorem_3_2`) and base
    gradient reduction under a base Killing field (Theorem 3.1: `theorem_3_1_repaired`,
    `theorem_3_1_of_const`, `theorem_3_1_counterexample`).
  - Conformal soliton field characterizations and converse warped-product soliton construction
    (Proposition 3.2: `prop_3_2`, `prop_3_2_einstein`; Theorem 3.3: `theorem_3_3`; Theorem 3.4:
    `theorem_3_4`, witnessed on `(0, ∞) ×_t ℝ` with non-constant warping by `theorem_3_4_witness`).
- `Papers/arxiv_2104_00576/Concurrent.lean` (Section 4):
  - Concurrent vector fields (`IsConcurrentField`, Definition 4.1), density of the nonvanishing
    locus (`IsConcurrentField.dense_ne_zero`), half-squared-norm potential
    (`IsConcurrentField.eq_mgradient_half_norm_sq`), and soliton factor rigidity `μ = 2`,
    `Ric = 0` in positive dimension (`IsConcurrentField.factor_eq_two_of_conformalRicciSoliton`).
  - Concircular and concurrent conformal Ricci solitons (Theorem 4.1:
    `theorem_4_1_einstein_repaired`, `theorem_4_1_type_repaired`,
    `theorem_4_1_type_signs_repaired`, `theorem_4_1_einstein_counterexample`,
    `theorem_4_1_type_counterexample`; Corollary 4.1: `corollary_4_1_einstein`,
    `corollary_4_1_type_repaired`, `corollary_4_1_type_signs_repaired`,
    `corollary_4_1_type_counterexample`).
  - Warped products with concurrent soliton vector fields (Theorem 4.2: `theorem_4_2_factor_eq_two`,
    `theorem_4_2_type_repaired`, `theorem_4_2_type_signs_repaired`,
    `theorem_4_2_type_counterexample`, `theorem_4_2_ricci_flat`, `theorem_4_2_gradient`,
    `theorem_4_2_witness`).
- `Papers/arxiv_2104_00576/SpacetimeCurvature.lean` (Section 5 foundations):
  - Pseudo-Riemannian Ricci tensor (`nondegenerateRicci`), Ricci-flat and Einstein predicates
    (`IsPseudoRicciFlat`, `IsPseudoEinsteinWith`, `IsPseudoEinstein`), Lorentzian Hessian
    (`lorentzHessian`, `lorentzHessian_symm`), and pseudo-Riemannian conformal (gradient) Ricci
    soliton structures.
  - Complete Levi-Civita connection, curvature, and Ricci tensor decomposition of generalized
    Robertson–Walker spacetimes (`ricciTensor_grwWarpedMetric_unitTime`,
    `ricciTensor_grwWarpedMetric_horizontal`, `ricciTensor_grwWarpedMetric_horizontal_vertical`,
    `ricciTensor_grwWarpedMetric_vertical`, `ricciTensor_grwWarpedMetric_eq`).
- `Papers/arxiv_2104_00576/Spacetime.lean` (Section 5 main results):
  - Generalized Robertson–Walker integral potential `φ(t, y) = ∫_{c}^{t} f(z) dz` (`grwPotential`),
    smoothness (`contMDiff_grwPotential`), and Lorentzian gradient, Hessian, and Lie-derivative
    identities (`lorentzGrad_grwPotential`, `lorentzHessian_grwPotential`,
    `lieDerivMetric_lorentzGrad_grwPotential`).
  - Repaired GRW Ricci soliton identity and Ricci-flatness characterizations (Theorem 5.1(1):
    `eq_5_9_repaired_withFactor`, `eq_5_9_repaired`, `theorem_5_1_part1_withFactor_repaired`,
    `theorem_5_1_part1_repaired`, `theorem_5_1_part1_of_two_le_finrank`), affine-warping Einstein
    theorem (Theorem 5.1(2): `theorem_5_1_part2_withFactor`, `theorem_5_1_part2`), and explicit
    4D de Sitter, 2D GRW, and 2D Milne counterexamples/witnesses (`eq_5_9_counterexample`,
    `theorem_5_1_part1_counterexample`, `theorem_5_1_part2_witness`).

Statement discrepancies encountered during formalization and their amended formulations are
documented in `## Formalization Notes`.
