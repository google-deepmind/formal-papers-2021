# `Papers.arxiv_2103_03204`: Empirical Spectral Distribution for Sample Covariance and Sparse Block Random Matrix Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of `arXiv:2103.03204v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Formalization Notes

This document records mathematical discrepancies identified in `arXiv:2103.03204v1` (`main.tex`, *"On the empirical spectral distribution for certain models related to sample covariance matrices with different correlations"* by Alicja Dembczak-Kołodziejczyk and Anna Lytova) together with their verified Lean 4 counterexamples in `Papers/arxiv-2103.03204/ErrataWitnesses.lean` and sharp amended formulations in the corresponding theorem modules.

### 1. Finite-Measure Mass Factor in Eq. (2.1) (`main.tex`, line 447)

* **Source claim**: In the proof of Lemma 2.1 (`main.tex`, line 447), the bound
  $$\left|1 + \xi \int_{\mathbb{R}} \frac{dN(\lambda)}{\lambda - z}\right|^{-1} \le \max\!\left\{2,\, \frac{4|\xi|}{|\mathrm{Im}\, z|}\right\}$$
  is stated for a non-negative finite Borel measure $N$ on $\mathbb{R}$ without scaling by the total mass $N(\mathbb{R})$ (which equals $1$ only when $N$ is a probability measure).
* **Counterexample**: Taking $N = 10\,\delta_1$ ($N(\mathbb{R}) = 10$), $\xi = -1/9$, and $z = i/3$ ($\mathrm{Im}\, z = 1/3 \ne 0$) yields
  $$1 + \xi \int_{\mathbb{R}} \frac{dN(\lambda)}{\lambda - z} = 1 - \frac{10}{9(1 - i/3)} = -\frac{i}{3},$$
  whose reciprocal has modulus $|3i| = 3 > 2 = \max\{2, 4|\xi|/|\mathrm{Im}\, z|\}$.
* **Lean witness**: `Papers.arxiv_2103_03204.not_norm_inv_one_add_mul_resolventTransform_le_max_of_isFiniteMeasure` (`Papers/arxiv-2103.03204/ErrataWitnesses.lean`).
* **Formalization**: Scale the denominator bound by the total mass $N(\mathbb{R})$ (proved in `Papers/arxiv-2103.03204/PasturStieltjesCore.lean`).

### 2. Subcritical Origin Atom in Eq. (1.12) and Theorem 1.4 (`main.tex`, lines 324–333 and 370–374)

* **Source claim**: In Example 1 (Eq. (1.12), `main.tex`, lines 324–333) and Theorem 1.4 (`main.tex`, lines 370–374), the limiting empirical spectral distribution of the sparse block Laplacian $\mathcal{L}_{rd}$ as $d_r \to \infty$ and $r p_r / d_r \to c \ge 0$ is written purely via the continuous density
  $$f(\lambda) = \frac{\sqrt{((c_+ - \lambda)(\lambda - c_-))_+}}{4\pi\lambda}, \qquad c_\pm = (\sqrt{2} \pm \sqrt{c})^2,$$
  without a point mass at $\lambda = 0$ when $0 \le c < 2$.
* **Counterexample**: Integrating the bulk density alone over $\mathbb{R}$ gives total mass $\min(1, c/2) < 1$ whenever $0 \le c < 2$. At $c = 1$ ($b = 2, c_1 = 1$), the purely continuous density measure has total mass $1/2 \ne 1$, whereas every empirical spectral measure of an $rd \times rd$ real symmetric matrix is a probability measure of total mass $1$, and the unique probability solution to $2 z f(z)^2 + (z + 2 - c) f(z) + 1 = 0$ carries an atom $(1 - c/2)_+\,\delta_0$ at the origin.
* **Lean witness**: `Papers.arxiv_2103_03204.blockLaplacian_subcritical_zero_atom_counterexample` (`Papers/arxiv-2103.03204/ErrataWitnesses.lean`).
* **Formalization**: Identify the limit law with `scaledMarchenkoPasturMeasure 2 c`, which includes the origin atom $(1 - c/2)_+\,\delta_0$ alongside the continuous bulk density (`Papers/arxiv-2103.03204/StieltjesEquation.lean` and `Papers/arxiv-2103.03204/BlockLaplacianMean.lean`).

### 3. Distributional vs. `SignedMeasure ℝ` Convergence in Example 3 (`main.tex`, line 351)

* **Source claim**: Example 3 (`main.tex`, line 351) considers symmetric Rademacher weights $\xi_n \in \{\pm \sqrt{n/m}\}$ with equal probability $1/2$ in the dilute regime $m/n \to \infty$ and writes that the tilted signed weight measures $\widetilde{\sigma}_n$ converge to $\delta'$, placing the example under Assumption 2 (weak convergence in finite signed measures on $\mathbb{R}$).
* **Counterexample**: The generalized derivative $\delta'$ is a distribution of order $1$ rather than a finite signed Borel measure on $\mathbb{R}$. Setting $m_n = (n+1)^3$ and $\xi_n = \pm(n+1)^{-1} = \pm\sqrt{(n+1)/m_n}$ with probability $1/2$, all Assumption 2 moment bounds ($p \in \{1,2,3\}$) and weak second-moment convergence to $\delta_0$ hold, yet testing $\widetilde{\sigma}_n$ against the bounded continuous function $\varphi(x) = \operatorname{sgn}(x)\min(1, \sqrt{|x|})$ gives $\int \varphi(x)\, d\widetilde{\sigma}_n(x) = \sqrt{n+1} \to \infty$, so $(\widetilde{\sigma}_n)$ admits no weak limit in `SignedMeasure ℝ`.
* **Lean witness**: `Papers.arxiv_2103_03204.dilute_rademacher_not_exists_signedWeightLimit` (`Papers/arxiv-2103.03204/ErrataWitnesses.lean`).
* **Formalization**: Formulate the dilute Rademacher case of Example 3 via its tilted moment limits $\frac{m_n}{n+1}\mathbb{E}[\xi_n^j] \to \mathbf{1}_{j=2}$ (`tendsto_rademacher_weighted_moment` in `Papers/arxiv-2103.03204/SpecialLawsAndRemarks.lean`) and `HasSecondMomentWeightLimit` (`Papers/arxiv-2103.03204/Defs.lean`).

### 4. Joint Pair Independence in Theorem 4.1 Clause (iii) (`main.tex`, lines 770–775)

* **Source claim**: In Theorem 4.1 (`main.tex`, lines 770–775), condition (iii) is stated as mutual independence of $(x_\alpha)_{\alpha=1}^m$ and mutual independence of $(y_\alpha)_{\alpha=1}^m$, without explicitly requiring mutual independence of the combined pairs $((x_\alpha, y_\alpha))_{\alpha=1}^m$.
* **Counterexample**: At growing dimensions $N_k = 4(k+1)$ and $m_k = 2(k+1)$ with $p_k = 1$ ($c_1 = 1/2$), let $(u_\alpha)_{\alpha=1}^{m_k}$ be mutually independent centered normalized isotropic Rademacher vectors in $\mathbb{R}^{N_k}$, and set $x_\alpha = u_\alpha$ and $y_\alpha = u_{\tau(\alpha)}$ for the fixed-point-free pair-swap involution $\tau$. Then $(x_\alpha)_\alpha$ is mutually independent, $(y_\alpha)_\alpha$ is mutually independent, $\|x_\alpha\|_2^2 = \|y_\alpha\|_2^2 = 1$, $\operatorname{Var}(x_\alpha^T D y_\beta) \le 2/N_k \to 0$ for $\|D\|_{op} = 1$, $Q^{x\alpha} = Q^{y\alpha} = N_k^{-1} I_{N_k}$, and $Q^{xy\alpha} = 0$, yet every realization of $\mathcal{A}_{N_k}$ factors through $\operatorname{span}(u_1,\dots,u_{m_k})$ of rank $\le m_k = N_k/2$ and hence assigns spectral mass $\ge 1/2$ to $\{0\}$, preventing convergence to `effectiveMediumMeasure 1` (which assigns mass $0$ to $\{0\}$).
* **Lean witness**: `Papers.arxiv_2103_03204.exists_pair_swap_symmetricRankTwo_counterexample` (`Papers/arxiv-2103.03204/ErrataWitnesses.lean`).
* **Formalization**: Assume mutual independence of the pair family `fun α ↦ (x n α ω, y n α ω)` in Theorem 4.1 (`Papers/arxiv-2103.03204/SymmetricRankTwoTheorem.lean`, `SymmetricRankTwoMean.lean`, and `SymmetricRankTwoLimit.lean`).

### 5. Sign Typo in Quadratic Equation of Example 3 (`main.tex`, line 346)

* **Source claim**: In Example 3 (`main.tex`, line 346), expanding $(1 + \xi f(z))^{-1}$ when $c_j = 0$ for $j \ge 3$ is written as $c_2 f^2 + (c_1 - z) f + 1 = 0$.
* **Counterexample**: At $c_1 = 0$, $c_2 = 1$, and $z = i$, the literal equation $f^2 - i f + 1 = 0$ has no solution $f = \operatorname{resolventTransform} N\, i$ for any finite Borel measure $N$ on $\mathbb{R}$, whereas the semicircle Stieltjes transform solves $c_2 f^2 + (z - c_1) f + 1 = 0$ (reducing to $f^2 + z f + 1 = 0$ when $c_1 = 0, c_2 = 1$).
* **Lean witness**: `Papers.arxiv_2103_03204.not_exists_resolventTransform_semicircle_flipped_sign` (`Papers/arxiv-2103.03204/StieltjesEquation.lean`).
* **Formalization**: Correct the linear term sign to $c_2 f^2 + (z - c_1) f + 1 = 0$ (`existsUnique_semicircleReal_quadratic`).

### 6. Missing $\xi$ Factor and Uniform Bound in Remark 1.1 (`main.tex`, line 274)

* **Source claim**: Remark 1.1 (`main.tex`, line 274) states that if $m/n \to c > 0$, then $\widetilde{\sigma}_n = c \sigma_n + o(1)$ as $n \to \infty$, omitting the factor $\xi$ from the tilted measure $\widetilde{\sigma}_n(\Delta) = \frac{m}{n}\int_\Delta \xi\, d\sigma_n(\xi)$ and without stating a uniform bound $|\xi_0| \le B$ ensuring integrability of $x \mapsto \varphi(x) x$ against the weak limit $\sigma$.
* **Formalization**: Restore the factor $c\xi\, d\sigma(\xi)$ (matching Remark 1.3 at line 313) under uniform boundedness $|\xi_0| \le B$ a.e. (`rem_tiltedWeightSignedMeasure_tendsto_of_ratio_tendsto` in `Papers/arxiv-2103.03204/SpecialLawsAndRemarks.lean`).

## Source & Attribution

- **Title**: *On the empirical spectral distribution for certain models related to sample covariance matrices with different correlations*
- **Author(s)**: Alicja Dembczak-Kołodziejczyk, Anna Lytova
- **Copyright**: Copyright © 2021 Alicja Dembczak-Kołodziejczyk, Anna Lytova (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2103.03204> (`arXiv:2103.03204v1`; submitted 4 March 2021, `math.PR`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2103.03204.lean` and `Papers/arxiv-2103.03204/`) and the [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2103.03204v1`. No endorsement by or affiliation with the original authors or arXiv is implied.

## Main Results Formalized

Every numbered definition, lemma, proposition, theorem, corollary, example, and remark in `arXiv:2103.03204v1` (`main.tex`) is formalized inside `namespace Papers.arxiv_2103_03204`:

* **Weighted Sample Covariance Matrices (`Theorem 1.2`, `Eq. (1.7)`, `Eq. (1.11)`, `Section 2`)**:
  `Papers.arxiv_2103_03204.tendstoWeaklyInProb_weightedRankOneSum` proves weak convergence in probability of the empirical spectral distributions of $\mathcal{L}_n = \sum_{\alpha=1}^{m_n} \xi_{n,\alpha} y_{n,\alpha} y_{n,\alpha}^T$ to the Pastur–Stieltjes probability distribution `weightedSampleStieltjesMeasure (ws Set.univ) (ws.totalVariation.withDensity (ENNReal.ofReal |·|))` (covering both $m/n \to c > 0$ and dilute regimes $m/n \to \infty$ with $\frac{m}{n}\mathbb{E}\xi_n = O(1)$) whenever the tilted signed measures $\widetilde{\sigma}_n(\Delta) = \frac{m_n}{n+1}\int_\Delta \xi\, d\sigma_n(\xi)$ converge weakly in `SignedMeasure ℝ` to $\widetilde{\sigma}$ (`HasSignedWeightLimit`) with uniform moments for $p \in \{1,2,3\}$, and the vectors $(y_{n,\alpha})$ satisfy quadratic-form concentration (`HasQuadraticFormConcentration`) and average-isotropic second moments.
* **Sparse Block Laplacian Matrices (`Theorem 1.4`, `Eq. (1.1)`, `Eq. (1.3)`, `Section 3`)**:
  `Papers.arxiv_2103_03204.tendstoWeaklyInProb_blockLaplacianMatrix` proves weak convergence in probability of the empirical spectral distributions of the sparse block Laplacian $\mathcal{L}_{rd}$ to `scaledMarchenkoPasturMeasure 2 c` (solving $2 z f^2 + (z + 2 - c) f + 1 = 0$, including the subcritical origin atom $(1 - c/2)_+\,\delta_0$ for $0 \le c < 2$; see `## Formalization Notes`) in the unified regime $r \to \infty$, $d_r \to \infty$, and $r p_r / d_r \to c \ge 0$.
* **Symmetric Rank-Two Models (`Theorem 4.1`, `Eq. (1.7)`, `Eq. (4.1)`, `Section 4`)**:
  `Papers.arxiv_2103_03204.tendstoWeaklyInProb_symmetricRankTwoSum` proves weak convergence in probability of the empirical spectral distributions of $\mathcal{A}_n = \sum_{\alpha=1}^{m_n} \xi_{n,\alpha}(x_{n,\alpha} y_{n,\alpha}^T + y_{n,\alpha} x_{n,\alpha}^T)$ (for i.i.d. $0/1$ Bernoulli weights $\xi_{n,\alpha}$ with $\frac{m_n}{n+1} p_n \to c_1 \ge 0$ and independent vector pairs $((x_{n,\alpha}, y_{n,\alpha}))_\alpha$ satisfying quadratic-form concentration, isotropic second moments, and vanishing Hilbert–Schmidt cross-covariance) to `effectiveMediumMeasure (2 * c₁)`, whose Stieltjes transform solves $z f^3 + (1 - 2c_1) f^2 - z f - 1 = 0$.
* **Sparse Block Adjacency Matrices (`Theorem 1.5`, `Eq. (1.1)`, `Eq. (1.3)`, `Section 4`)**:
  `Papers.arxiv_2103_03204.tendstoWeaklyInProb_blockAdjacencyMatrix` proves weak convergence in probability of the empirical spectral distributions of the sparse block adjacency matrix $\mathcal{A}_{rd}$ to `effectiveMediumMeasure c` (whose Stieltjes transform uniquely solves $z f^3 + (1 - c) f^2 - z f - 1 = 0$) in the unified regime $r \to \infty$, $d_r \to \infty$, and $r p_r / d_r \to c \ge 0$.
* **Pastur–Stieltjes Equation, Variance Lemmas, Examples & Remarks (`Lemma 2.1`, `Lemma 2.2`, `Lemma 3.1`, `Lemma 4.3`, Examples 1–3, `Remark 1.1`, `Remark 1.3`, `Remark 1.6`, `Remark 4.2`)**:
  `existsUnique_stieltjes_signedWeight` proves uniqueness and existence of the Stieltjes transform solving $z f(z) = -1 + f(z) \int_{\mathbb{R}} (1 + \xi f(z))^{-1}\, d\widetilde{\sigma}(\xi)$ for $\mathrm{Im}\, z \neq 0$; `SampleCovarianceLimit.lean`, `BlockLaplacianLimit.lean`, and `BlockAdjacencyVariance.lean` prove the $O(n^{-1})$ / $o(1)$ self-averaging variance bounds; `SpecialLawsAndRemarks.lean` formalizes `Remark 1.1` ($m/n \to c$), `Remark 1.3`, Examples 1–3 (deterministic, $0/1$ Bernoulli, and Rademacher weights), `Remark 1.6`, and `Remark 4.2`; `ErrataWitnesses.lean` and `## Formalization Notes` document the source discrepancies in `arXiv:2103.03204v1`.

## Module Map

* `Papers/arxiv-2103.03204.lean`: root umbrella importing all modules below.
* `Papers/arxiv-2103.03204/MatrixModels.lean`: real-to-complex vector helpers, weighted rank-one Sherman–Morrison identities, and symmetric rank-two Woodbury identities (`Eq. (1.7)`, `Eq. (2.7)`, `Eq. (4.2)`).
* `Papers/arxiv-2103.03204/Defs.lean`: second/cross-moment matrices, quadratic-form concentration (`HasQuadraticFormConcentration`), tilted weight signed measures, weak signed-measure convergence, and isotropic Rademacher vectors.
* `Papers/arxiv-2103.03204/PasturStieltjesCore.lean`: complex integration against `SignedMeasure ℝ`, high-strip contraction bounds, and uniqueness for the Pastur–Stieltjes equation (`Lemma 2.1`).
* `Papers/arxiv-2103.03204/StieltjesEquation.lean`: Montel/Vitali extension (`Lemma 2.1`), `weightedSampleStieltjesMeasure`, `scaledMarchenkoPasturMeasure`, and `effectiveMediumMeasure`.
* `Papers/arxiv-2103.03204/ResolventConcentration.lean`: martingale/leave-one-out variance bounds (`Lemma 2.2`) and conditional quadratic-form concentration.
* `Papers/arxiv-2103.03204/SpectralConvergence.lean`: weak convergence in probability (`TendstoWeaklyInProb`) via Vitali's theorem and Stieltjes continuity.
* `Papers/arxiv-2103.03204/StieltjesAsymptotics.lean`: conditional Fubini and weak signed-measure convergence asymptotics.
* `Papers/arxiv-2103.03204/SampleCovarianceLimit.lean`: self-averaging variance bounds (`Lemma 2.2`), tilted-weight total-variation bounds, and Fubini conditional expectation bridge.
* `Papers/arxiv-2103.03204/SampleCovarianceMean.lean`, `SampleCovarianceTheorem.lean`, & `SampleCovarianceRenorm.lean`: self-consistent Pastur–Stieltjes contraction, proof of `Lemma 2.3` and `Theorem 1.2` (`tendstoWeaklyInProb_weightedRankOneSum`), and positive-trace renormalization `Remark 1.3` (`tendstoWeaklyInProb_weightedRankOneSum_renorm`).
* `Papers/arxiv-2103.03204/SparseBlockModels.lean`: sparse block adjacency/Laplacian models, block-difference covariance decomposition, and Frobenius bounds (`Eq. (1.1)`, `Eq. (1.2)`, `Eq. (1.6)`).
* `Papers/arxiv-2103.03204/BlockLaplacianLimit.lean`: block-difference resolvent variance bound (`Lemma 3.1`).
* `Papers/arxiv-2103.03204/BlockLaplacianHelpers.lean`, `BlockLaplacianContraction.lean`, & `BlockLaplacianMean.lean`: leave-one-out resolvent identities, disjoint-pair cancellation, contraction bounds, and proof of `Theorem 1.4` (`tendstoWeaklyInProb_blockLaplacianMatrix`).
* `Papers/arxiv-2103.03204/SymmetricRankTwoLimit.lean`, `SymmetricRankTwoMean.lean`, & `SymmetricRankTwoTheorem.lean`: self-averaging variance, leave-one-out concentration, and proof of `Theorem 4.1` (`tendstoWeaklyInProb_symmetricRankTwoSum`).
* `Papers/arxiv-2103.03204/BlockAdjacencyWoodbury.lean`, `BlockAdjacencyVariance.lean` (`Lemma 4.3`), & `BlockAdjacencyLimit.lean`: proof of `Theorem 1.5` (`tendstoWeaklyInProb_blockAdjacencyMatrix`).
* `Papers/arxiv-2103.03204/SpecialLawsAndRemarks.lean`: formalization of `Remark 1.1` ($m/n \to c$), `Remark 1.3`, Examples 1–3, `Remark 1.6`, and `Remark 4.2`.
* `Papers/arxiv-2103.03204/ErrataWitnesses.lean` & `## Formalization Notes`: counterexamples and mathematical notes for the four source discrepancies in `arXiv:2103.03204v1`.

## Scope

* All theorem proofs in this formalization are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
* Concrete Rademacher isotropic vector witnesses (`Defs.lean`, `ErrataWitnesses.lean`, and `SpecialLawsAndRemarks.lean`) verify that the concentration, isotropy, and weight-limit assumptions of the models are non-vacuously satisfied on explicit random matrix ensembles.
* See `## Formalization Notes` for the four statement discrepancies identified in `arXiv:2103.03204v1` and their sharp amended formulations.
