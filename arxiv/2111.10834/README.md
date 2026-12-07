# The Shape of a Gaussian Mixture is Characterized by the Probability Density of the Distance between two Samples

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four minor statement discrepancies found in the compiled LaTeX source (`main.tex` of `arXiv:2111.10834`, Mireille Boutin, Kindyl King, and Uli Walther, 2021), together with their formal resolutions and compiling counterexamples in Lean 4.

### 1. Positive-Definiteness and Normalizing Constant in Theorem 4.3

* **Source location**: Theorem 4.3 (`main.tex`, lines 330–332).
* **Note**: The theorem states "Let $V = \mathbb{R}^d$ be equipped with a non-degenerate symmetric bilinear form $\langle -, - \rangle$" and writes the mixture density as
  $$\rho(x) = \sum_{i=1}^k \frac{\pi_i}{\sqrt{(2\pi)^d}}\, e^{-\frac{1}{2} \langle x - \mu_i, x - \mu_i \rangle}.$$
  If $\langle -, - \rangle$ is non-degenerate but indefinite (for instance $d = 1$ and $\langle x, y \rangle = -xy$), the integrand $\exp(-\frac{1}{2} \langle x - \mu_i, x - \mu_i \rangle) = \exp(\frac{1}{2}(x - \mu_i)^2)$ grows super-exponentially and is not Lebesgue integrable, so $\rho$ does not define a probability density. Moreover, when $\langle -, - \rangle$ is symmetric positive-definite with Gram matrix $M_B$ in the standard orthonormal basis, the Gaussian normalization constant is $\sqrt{\det M_B} / (2\pi)^{d/2}$ rather than $1 / (2\pi)^{d/2}$.
* **Lean formalization & counterexample**:
  * `thm_bilinear_gaussian_mixture` (`Papers/arxiv_2111_10834/BilinearIdentifiability.lean`) assumes that $B$ is symmetric and positive-definite (`B.IsSymm` and `∀ x ≠ 0, 0 < B x x`) and uses the exact normalizing constant $\sqrt{\det M_B} / (2\pi)^{d/2}$ (`bilinearGaussianPDFReal`).
  * `exists_bilinear_nonposdef_nonintegrable` (`Papers/arxiv_2111_10834/BilinearIdentifiability.lean`) exhibits a non-degenerate symmetric bilinear form on $\mathbb{R}^1$ (`B x y = -x * y`) whose unnormalized Gaussian density is not integrable on $\mathbb{R}^1$.

### 2. Affine vs. Linear Symmetry Group in Theorem 4.3

* **Source location**: Theorem 4.3 (`main.tex`, line 338).
* **Note**: Theorem 4.3 concludes that $\rho(x)$ is uniquely reconstructible from $r(\Delta)$ "up to a transformation $g \in O(V)$, the symmetry group of the bilinear form $\langle -, - \rangle$." Because $\Delta = \langle x_1 - x_2, x_1 - x_2 \rangle$ is translation-invariant, shifting all means $\mu_i \mapsto \mu_i + v$ by any vector $v \in V$ leaves $r(\Delta)$ unchanged; however, for $v \neq 0$, a shifted mixture cannot in general be related to the original mixture by a purely linear map $g \in O(V)$ (which fixes $0$).
* **Lean formalization & counterexample**:
  * `thm_bilinear_gaussian_mixture` (`Papers/arxiv_2111_10834/BilinearIdentifiability.lean`) states uniqueness up to an affine $B$-isometry $x \mapsto v + g(x)$ with $v \in V$ and $g \in O(V)$.
  * `exists_bilinear_translation_needed` (`Papers/arxiv_2111_10834/BilinearIdentifiability.lean`) exhibits two $1$-component standard normal distributions on $\mathbb{R}^1$ ($\mu_1 = 0$ and $\bar{\mu}_1 = 1$) that have identical squared-distance distributions, yet no linear $B$-isometry $g$ satisfies $\rho(x) = \bar{\rho}(g(x))$ for all $x$.

### 3. Non-Identifiability for $k = 3$ Unequal Weights on an Equilateral Triangle

* **Source location**: Remarks following Theorem 4.1 (`main.tex`, line 212) and Theorem 4.3 (`main.tex`, line 344).
* **Note**: Both remarks state that the unequal-weight identifiability result "also holds, without any assumption on the positions of the means of the Gaussian, for the trivial case of $k=1$, as well as for $k=2$ and $k=3$." While every $3$-point configuration in $\mathbb{R}^d$ is reconstructible up to rigid motion from its multiset of pairwise distances (used in Remark 3.2 for *equal* weights), the unequal-weight proof requires pairwise distinct nonzero distances so that the three off-diagonal squared distances do not coalesce into a single repeated value in Prony's system (Lemma 4.2). When the three means form an equilateral triangle of side length $1$, the squared-distance distribution depends only on $\sum_{i=1}^3 \pi_i^2$, which does not uniquely determine the unordered weight triple $\{\pi_1, \pi_2, \pi_3\}$.
* **Lean formalization & counterexample**:
  * `exists_three_component_nonidentifiable_equilateral` (`Papers/arxiv_2111_10834/BilinearIdentifiability.lean`) constructs two $3$-component isotropic Gaussian mixtures in $\mathbb{R}^2$ sharing the equilateral-triangle means $(0,0)$, $(1,0)$, $(1/2, \sqrt{3}/2)$ with distinct positive weight triples $(17/30, 10/30, 3/30)$ and $(15/30, 13/30, 2/30)$ (both satisfying $\sum \pi_i^2 = 398/900$), proves that their squared-distance distributions coincide identically, and proves via characteristic functions that no rigid motion $g \in E(2)$ maps one mixture density to the other.

### 4. Dimension Exponent in the Intermediate MGF $M_{ij}(t)$

* **Source location**: Proofs of Theorem 3.1 (`main.tex`, lines 148–153) and Theorem 4.1 (`main.tex`, lines 197–200).
* **Note**: In $\mathbb{R}^d$, the moment generating function of $\|x_1 - x_2\|^2$ for $x_1 \sim \mathcal{N}(\mu_i, I_d)$ and $x_2 \sim \mathcal{N}(\mu_j, I_d)$ is
  $$M_{ij}(t) = (1 - 4t)^{-d/2} \exp\!\left(\frac{t \|\mu_i - \mu_j\|^2}{1 - 4t}\right) = \sum_{n=0}^\infty \frac{\|\mu_i - \mu_j\|^{2n}}{n!}\, \frac{t^n}{(1 - 4t)^{n + d/2}} \qquad \left(t < \tfrac{1}{4}\right).$$
  The displayed formulas in lines 148–153 and 197–200 write $(1 - 4t)^{-1/2}$ and $(1 - 4t)^{n + 1/2}$ (the $d = 1$ specialization) in place of $(1 - 4t)^{-d/2}$ and $(1 - 4t)^{n + d/2}$. The extraction of the coefficients $m_n$ and $m_{\pi, n}$ is unaffected once the factor $(1 - 4t)^{-d/2}$ is factored out.
* **Lean formalization**: `mgf_squaredDistance_multivariateGaussian` and `mgf_squaredDistanceLaw_gaussianMixture` (`Papers/arxiv_2111_10834/DistanceMGF.lean`) establish the exact formula with exponent $-(d : \mathbb{R}) / 2$ for every dimension $d \in \mathbb{N}$.

## Source & Attribution

- **Title**: *The shape of a Gaussian mixture is characterized by the probability density of the distance between two samples*
- **Author(s)**: Mireille Boutin, Kindyl King, Uli Walther
- **Copyright**: Copyright © 2021 Mireille Boutin, Kindyl King, Uli Walther (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.10834 (`arXiv:2111.10834v1`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of `arXiv:2111.10834` (`main.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2111_10834` and re-exported by `Papers/arxiv_2111_10834.lean`.

The formalization establishes that a finite mixture of isotropic (or symmetric positive-definite bilinear) Gaussians in $\mathbb{R}^d$ with generic means is uniquely determined up to a rigid motion (or affine $B$-isometry) by the probability law—and equivalently the probability density function—of the squared distance $\Delta = \|x_1 - x_2\|^2$ between two independent samples $x_1, x_2$.

## Module Structure & Source Correspondence

| Source Item (`main.tex`) | Lean Module | Primary Declaration(s) |
|:--- |:--- |:--- |
| Section 2: Squared-distance distribution $r(\Delta)$ (`main.tex:107-117`) | `Papers/arxiv_2111_10834/DistanceMGF.lean` | `squaredDistanceLaw`, `IsSquaredDistancePDF`, `squaredDistanceLaw_eq_of_isSquaredDistancePDF_ae_eq`, `exists_isSquaredDistancePDF_of_pos_dim` |
| Section 3: MGF expansion of $\Delta$ (`main.tex:136-160`) | `Papers/arxiv_2111_10834/DistanceMGF.lean` | `mgf_squaredDistance_multivariateGaussian`, `mgf_squaredDistanceLaw_gaussianMixture`, `sum_mul_norm_sq_pow_eq_of_squaredDistanceLaw_eq` |
| Theorem 3.1 (`thm-eq-weight`, `main.tex:124-134`) | `Papers/arxiv_2111_10834/EuclideanIdentifiability.lean` | `thm_equal_weight_gaussian_mixture` |
| Remark 3.2 ($k \le 3$ equal weights, `main.tex:164-167`) | `Papers/arxiv_2111_10834/EuclideanIdentifiability.lean` | `isDistanceReconstructible_of_le_three`, `thm_equal_weight_gaussian_mixture_of_le_three` |
| Theorem 4.1 (`main.tex:173-183`) | `Papers/arxiv_2111_10834/EuclideanIdentifiability.lean` | `thm_weighted_gaussian_mixture`, `thm_weighted_gaussian_mixture_params` |
| Lemma 4.2 (`lem:weightedpowersums`, `main.tex:215-223`) | `Papers/arxiv_2111_10834/WeightedPowerSums.lean` | `multiset_pairs_eq_of_weightedPowerSum_eq`, `existsUnique_perm_of_weightedPowerSum_eq` |
| Theorem 4.3 (`main.tex:329-339`) | `Papers/arxiv_2111_10834/BilinearIdentifiability.lean` | `thm_bilinear_gaussian_mixture`, `exists_nonvacuous_mixture_identifiability_witness` |
