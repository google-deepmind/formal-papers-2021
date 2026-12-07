# Robust Eigenvectors of Symmetric Tensors (`arXiv:2111.06880v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Robust Eigenvectors of Symmetric Tensors* by Tommi Muller, Elina Robeva, and Konstantin Usevich (`arXiv:2111.06880v3`).

## Source & Attribution

- **Title**: *Robust Eigenvectors of Symmetric Tensors*
- **Author(s)**: Tommi Muller, Elina Robeva, Konstantin Usevich
- **Copyright**: Copyright © 2025 Tommi Muller, Elina Robeva, Konstantin Usevich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.06880 (`arXiv:2111.06880v3`); DOI: https://doi.org/10.1137/21M1462052; *SIAM Journal on Matrix Analysis and Applications*, 43(4):1784–1805, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2111.06880v3`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized version**: `arXiv:2111.06880v3` (`main_revision1.tex`).
- **Axioms**: Every proved theorem, proposition, lemma, example, and counterexample in this formalization relies solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external `megatheorem`s.
- **Open conjectures and open problem**:
  - Conjecture 4.8, Conjecture 4.9, and Conjecture 5.2 are open research conjectures proposed by the authors and are formalized as `Prop` definitions (`RegularSimplexRobustConjecture`, `RegularSimplexRealEigenvectorConjecture`, and `ETFPerturbationStabilityConjecture`), together with proved planar even-order special cases (`isRobustEigenvector_regularSimplexTensor_two_even_ite_iff`, `mem_signedSimplexSet_or_frontier_of_two_even`) and an unconditional zero-perturbation baseline (`exists_close_isRobustEigenvector_zero_perturbation`). No proved theorem in the formalization assumes any unproved conjecture.
  - Problem 5.1 (`main_revision1.tex:837–839`) is an open-ended qualitative research question in Section 5 rather than an assertional theorem statement.
- **Namespace**: All declarations in `Papers/arxiv_2111_06880/` reside in `namespace Papers.arxiv_2111_06880`. General paper-independent fixed-point and real matrix spectral-splitting prerequisites reside in `PaperLib/Analysis/Matrix/RealSpectralSplitting.lean` and `PaperLib/Dynamics/FixedPoints/OstrowskiLinearRate.lean`.
- **Statement refinements**: Minor hypothesis and sign refinements uncovered during formalization are documented with concrete counterexamples in `## Formalization Notes`.

## Formalization Notes

The notes below record minor statement refinements and proof-step notes identified while formalizing Tommi Muller, Elina Robeva, and Konstantin Usevich, *Robust Eigenvectors of Symmetric Tensors*, `arXiv:2111.06880v3` (`main_revision1.tex`). Each item pairs a compiling counterexample on canonical carriers in `namespace Papers.arxiv_2111_06880` with the corresponding amended statement proved under standard Lean axioms.

---

### 1. Lemma 3.3 (`main_revision1.tex:271, 289–290`, `arXiv:2111.06880v3`) — Absolute Value $|\mu|$ in the Jacobian Denominator

- **Compiled statement**: For a symmetric tensor $\mathcal{T}_d$ of order $d \ge 2$ and a unit eigenvector $\mathbf{v} \in \mathbb{R}^n$ with nonzero eigenvalue $\mu \in \mathbb{R}$, Lemma 3.3 writes the Jacobian of $\phi(\mathbf{x}) = \frac{\mathcal{T}_d \cdot \mathbf{x}^{d-1}}{\|\mathcal{T}_d \cdot \mathbf{x}^{d-1}\|}$ (Eq. (3.2)) at $\mathbf{v}$ as $\mathbf{J}(\mathbf{v}) = \frac{d - 1}{\mu}(\mathcal{T} \cdot \mathbf{v}^{d - 2} - \mu \mathbf{v}\mathbf{v}^\top)$, simplifying $(\|\mu \mathbf{v}\|)^3 = |\mu|^3$ as $\mu^3$ at `main_revision1.tex:289–290`.
- **Note**: Because $\|\mathcal{T} \cdot \mathbf{v}^{d-1}\| = \|\mu \mathbf{v}\| = |\mu|$, the scalar prefactor is $\frac{d - 1}{|\mu|}$ rather than $\frac{d - 1}{\mu}$, which differs by a minus sign when $\mu < 0$ (while $\mathbf{v}$ is mapped to $-\mathbf{v}$ rather than fixed by $\phi$ when $\mu < 0$). Taking spectral radii or operator norms in Eq. (3.6) (`main_revision1.tex:330`) introduces $|\frac{d - 1}{\mu}|$, so downstream norm bounds are unaffected.
- **Lean counterexample & amended statements** (`MainTheorem.lean`):
  - Counterexample for $\mu = -1/2 < 0$ on $\mathbb{R}^2$: `Papers.arxiv_2111_06880.errata_lemma3_3_neg_eigenvalue`.
  - Repaired general and $\mu > 0$ formulas: `Papers.arxiv_2111_06880.jacobianMatrix_tensorPowerMap_of_isSymmetric` and `Papers.arxiv_2111_06880.jacobianMatrix_tensorPowerMap_of_pos_of_isSymmetric`.

---

### 2. Theorem 3.1 (`main_revision1.tex:243–249, 296`, `arXiv:2111.06880v3`) — Sign of $\lambda_j$ and Non-Collinearity of Generators

- **Compiled statement**: Theorem 3.1 states that if $\mathcal{T}_d = \sum_{i = 1}^r \lambda_i \mathbf{v}_i^{\otimes d}$ (Eq. (3.1), not necessarily minimal) with $\|\mathbf{v}_i\| = 1$ and $\mathbf{v}_j$ is an eigenvector of $\mathcal{T}_d$ with a nonzero eigenvalue, then for sufficiently large $d$, $\mathbf{v}_j$ is a robust eigenvector of $\mathcal{T}_d$. At the start of the proof (`main_revision1.tex:296`), the text assumes without loss of generality that all $\lambda_i \ne 0$ and that $\mathbf{v}_1, \dots, \mathbf{v}_r$ are pairwise non-collinear.
- **Note**:
  1. For $\lambda_j < 0$ and large $d$, the eigenvalue $\mu_{j,d} \to \lambda_j < 0$ is negative, so $\phi(\mathbf{v}_j) = -\mathbf{v}_j$; thus $\mathbf{v}_j$ is attracting up to sign (`IsRobustEigenvectorUpToSign`, matching the projective convention noted at `main_revision1.tex:218–220`), whereas strict fixed-point convergence $\mathbf{x}_k \to \mathbf{v}_j$ (`IsRobustEigenvector`) requires $\lambda_j > 0$.
  2. If collinear generators in a non-minimal decomposition are not merged beforehand, two opposite-weight copies $\mathbf{v}_1^{\otimes d} - \mathbf{v}_1^{\otimes d}$ can cancel the dominant $\mathbf{v}_1$ term altogether while non-orthogonal terms keep $\mathbf{v}_1$ a positive-eigenvalue eigenvector that fails to be robust for every $d \ge 3$.
- **Lean counterexamples & amended statements** (`MainTheorem.lean`):
  - Counterexamples on $\mathbb{R}^2$: `Papers.arxiv_2111_06880.errata_thm3_1_neg_coeff_not_robust` and `Papers.arxiv_2111_06880.errata_thm3_1_collinear_cancellation_not_robust`.
  - Amended theorems: `Papers.arxiv_2111_06880.exists_order_isRobustEigenvector_of_pos_of_not_collinear` (strict convergence for $\lambda_j > 0$) and `Papers.arxiv_2111_06880.exists_order_isRobustEigenvectorUpToSign_of_ne_zero_of_not_collinear` (up-to-sign convergence for $\lambda_j \ne 0$).

---

### 3. Theorem 4.2 & Eq. (4.4) (`main_revision1.tex:371–384, 401–402`, `arXiv:2111.06880v3`) — Indefinite Weight Matrix $\mathbf{\Lambda}$, Sign Factors $\sigma_{i,j}$, Sign of $\lambda_j$, and Coherence $\alpha < 1$

- **Compiled statement**: For an equiangular set $\mathbf{V} \in \mathbb{R}^{n \times r}$ with coherence $\alpha$, odd $d \ge 3$, and $(\lambda_1, \dots, \lambda_r)^\top \in \ker(\mathbf{V})$, Eq. (4.4) (`main_revision1.tex:379–382`) writes the sufficient condition for robustness of all $\mathbf{v}_1, \dots, \mathbf{v}_r$ as $\frac{\|\mathbf{V}\mathbf{\Lambda}\mathbf{V}^\top\|_2 \alpha^{d - 2} (d - 1)}{(\min_{i \in [r]} |\lambda_i|)(1 - \alpha^{d - 1})} < 1$ with $\mathbf{\Lambda} = \mathrm{diag}(\lambda_1, \dots, \lambda_r)$, asserting that this holds for sufficiently large $d$.
- **Note**:
  1. At `main_revision1.tex:401–402`, applying Eq. (3.6) for odd $d$ gives $\alpha_{i,j}^{d - 2} = (\sigma_{i,j} \alpha)^{d - 2} = \sigma_{i,j} \alpha^{d - 2}$ (retaining the pairwise sign $\sigma_{i,j} \in \{+1, -1\}$), and when $\mathbf{\Lambda}$ is indefinite (mixed signs among $\lambda_i$ or $\lambda_i \sigma_{i,j}$), cancellation in $\mathbf{V}\mathbf{\Lambda}\mathbf{V}^\top$ can make $\|\mathbf{V}\mathbf{\Lambda}\mathbf{V}^\top\|_2$ strictly smaller than $\|\sum_{i \ne j} \lambda_i \sigma_{i,j} \mathbf{v}_i\mathbf{v}_i^\top\|_2$. On the icosahedral ETF in $\mathbb{R}^3$ ($\alpha = 1/\sqrt{5}$) at $d = 5$ with kernel weights $\lambda = (-(7 + 10\varphi), 10\varphi - 7, 10, 10, 7\varphi, 7\varphi)^\top$ ($\varphi = (1+\sqrt{5})/2$, all $\lambda_i \ne 0$, $\lambda_2 > 0$), Eq. (4.4) evaluates to $\approx 0.8898 < 1$, yet $\mathbf{v}_2$ is not robust (not even up to sign). Replacing $\|\mathbf{V}\mathbf{\Lambda}\mathbf{V}^\top\|_2$ by $(\max_{i \in [r]} |\lambda_i|)\|\mathbf{V}\mathbf{V}^\top\|_2$ restores a valid scale-invariant bound for all nonzero $\lambda \in \ker(\mathbf{V})$ and all odd $d \ge 3$ (and agrees with Eq. (4.4) when all $\lambda_i$ are equal, as in Theorem 4.6).
  2. Asymptotic decay of the bound requires $\alpha < 1$ and $\lambda_i \ne 0$ for all $i$. Furthermore, as in Theorem 3.1, $\lambda_j < 0$ yields $\mu_j = \lambda_j(1 - \alpha^{d - 1}) < 0$, giving attraction up to sign (`IsRobustEigenvectorUpToSign`), while strict convergence to $\mathbf{v}_j$ holds when $\lambda_j > 0$.
- **Lean counterexamples & amended statements** (`EquiangularTensors.lean`, `OtherEquiangular.lean`):
  - Counterexample to Eq. (4.4) on the icosahedral ETF in $\mathbb{R}^3$ at $d = 5$: `Papers.arxiv_2111_06880.errata_thm4_2_indefinite_bound_not_robust` (`OtherEquiangular.lean`).
  - Negative-weight counterexample on the Mercedes-Benz ETF in $\mathbb{R}^2$ at $d = 5$: `Papers.arxiv_2111_06880.errata_thm4_2_neg_kernel_not_strict_robust` (`EquiangularTensors.lean`).
  - Amended theorems (`EquiangularTensors.lean`): `Papers.arxiv_2111_06880.isRobustEigenvector_of_odd_of_mulVec_eq_zero_of_bound`, `Papers.arxiv_2111_06880.isRobustEigenvectorUpToSign_of_odd_of_mulVec_eq_zero_of_bound`, and `Papers.arxiv_2111_06880.exists_odd_order_isRobustEigenvector_of_mulVec_eq_zero`.

---

### 4. Theorem 4.4 & Eq. (4.8) (`main_revision1.tex:432–442, 476`, `arXiv:2111.06880v3`) — Square Orthonormal ETFs ($\alpha = 0$) and Dimension $n \ge 2$

- **Compiled statement**: For an ETF $\mathbf{V} \in \mathbb{R}^{n \times r}$ ($r \ge n$) and $\mathcal{T} = \sum_{i = 1}^r \mathbf{v}_i^{\otimes d}$ (Eq. (4.7)) with even $d \ge 2$, the proof at `main_revision1.tex:476` divides by $\alpha$ to write $\sum_{i \ne j} \sigma_{i, j} \mathbf{v}_i = \frac{1}{\alpha}(\frac{r}{n} - 1)\mathbf{v}_j$, and `main_revision1.tex:441` states that Eq. (4.8) holds for sufficiently large even $d$.
- **Note**:
  1. When $r = n \ge 2$ (an orthonormal basis ETF), $\alpha = 0$, so dividing by $\alpha$ is undefined and $\sum_{i \ne j} \sigma_{i, j} \mathbf{v}_i$ is orthogonal rather than collinear to $\mathbf{v}_j$; keeping $\alpha$ multiplied on the left, $\alpha \sum_{i \ne j} \sigma_{i, j} \mathbf{v}_i = (\frac{r}{n} - 1)\mathbf{v}_j$, holds unconditionally for all $r \ge n$ and still yields the exact eigenvalue $\mu_j = 1 + \alpha^{d - 2}(\frac{r}{n} - 1)$ and Eq. (4.8).
  2. When $n = 1$ and $r \ge 2$, the Welch coherence (Eq. (4.6)) is $\alpha = \sqrt{\frac{r - 1}{1 \cdot (r - 1)}} = 1$, so the ratio in Eq. (4.8) equals $\frac{r (d - 1)}{r} = d - 1 \ge 1$ for every $d \ge 2$; asymptotic decay of Eq. (4.8) below $1$ requires $n \ge 2$ (which ensures $\alpha < 1$).
- **Lean counterexamples & amended statements** (`EquiangularTensors.lean`):
  - Counterexamples: `Papers.arxiv_2111_06880.errata_thm4_3_square_etf_not_collinear` ($n = r = 2$) and `Papers.arxiv_2111_06880.errata_thm4_3_dim1_bound_ge_one` ($n = 1, r = 2$).
  - Amended identities and theorems: `Papers.arxiv_2111_06880.coherence_smul_sum_equiangularSign_frameCol`, `Papers.arxiv_2111_06880.sum_equiangularSign_frameCol_of_lt`, `Papers.arxiv_2111_06880.isRobustEigenvector_etfAllOnesTensor_of_bound`, and `Papers.arxiv_2111_06880.exists_even_order_isRobustEigenvector_etfAllOnesTensor`.

---

### 5. Example 4.5 (*Orthogonally Decomposable Tensors*, `main_revision1.tex:497–499`, `arXiv:2111.06880v3`) — Order Threshold $d \ge 3$

- **Compiled statement**: Example 4.5 states that for an orthogonally decomposable tensor $\mathcal{T} = \sum_{i = 1}^n \lambda_i \mathbf{v}_i^{\otimes d}$ (Eq. (2.3), orthonormal $\mathbf{v}_i$, $\alpha = 0$), the spectral radius bound in Eq. (3.6) (`main_revision1.tex:329–334, 498`) is trivially equal to $0$ and therefore less than $1$, concluding that all $\mathbf{v}_1, \dots, \mathbf{v}_n$ are robust eigenvectors for all $d \ge 2$.
- **Note**: At $d = 2$ (symmetric matrices), $\alpha^{d - 2} = 0^0 = 1$ rather than $0$ — equivalently, the off-diagonal terms in $\mathcal{T} \cdot \mathbf{v}_j^{d - 2} = \sum_{i = 1}^n \lambda_i \langle \mathbf{v}_i, \mathbf{v}_j \rangle^{0} \mathbf{v}_i\mathbf{v}_i^\top = \sum_{i = 1}^n \lambda_i \mathbf{v}_i\mathbf{v}_i^\top$ do not vanish at $d = 2$, and standard matrix power iteration repels every non-dominant eigenvector when $|\lambda_k| > |\lambda_j|$. Robustness of all orthonormal components holds for $d \ge 3$ (strictly when $\lambda_j > 0$, and up to sign when $\lambda_j \ne 0$).
- **Lean counterexample & amended statements** (`EquiangularTensors.lean`):
  - Counterexample at $d = 2$ on $\mathbb{R}^2$ ($\lambda = (1, 2)$): `Papers.arxiv_2111_06880.errata_example4_4_odeco_d2_not_robust`.
  - Amended theorems for $d \ge 3$: `Papers.arxiv_2111_06880.IsOdecoDecomp.isRobustEigenvector_of_pos` and `Papers.arxiv_2111_06880.IsOdecoDecomp.isRobustEigenvectorUpToSign_of_ne_zero`.

---

### 6. Proof of Theorem 4.6 (`main_revision1.tex:592–596`, `arXiv:2111.06880v3`) — Sign of $\frac{\partial \gamma}{\partial d}$ at $(n, d) = (2, 3)$

- **Compiled proof step**: To propagate positivity of $\gamma(n, d) = n^{d - 1} + n - d - d n$ from $(2, 5)$, $(3, 4)$, and $(4, 3)$ across all $n \ge 2$, $d \ge 3$, $n + d \ge 7$, `main_revision1.tex:592–596` states that $\frac{\partial \gamma}{\partial d}(n, d) = \ln(n) n^{d - 1} - (n + 1) > 0$ for all $n \ge 2$ and $d \ge 3$.
- **Note**: At $(n, d) = (2, 3)$, $\frac{\partial \gamma}{\partial d}(2, 3) = 4 \ln 2 - 3 \approx -0.2274 < 0$. However, $\frac{\partial \gamma}{\partial d}(n, d) > 0$ holds for all real $n \ge 2$, $d \ge 3$ with $n + d \ge 6$ (which covers the entire propagation domain $n + d \ge 7$), and the discrete difference $\gamma(n, d + 1) - \gamma(n, d) = (n - 1) n^{d - 1} - (n + 1) \ge 4 - 3 = 1 > 0$ is strictly positive for all integers $n \ge 2$ and $d \ge 3$. Consequently, Theorem 4.6 itself holds unconditionally as stated.
- **Lean witness & amended statements** (`SimplexRobustness.lean`):
  - Sign check at $(2, 3)$: `Papers.arxiv_2111_06880.errata_thm4_5_proof_partial_d_two_three_neg` (`deriv_simplexGammaReal_two_three_neg`).
  - Repaired derivative positivity ($n + d \ge 6$), discrete monotonicity, and Theorem 4.6: `Papers.arxiv_2111_06880.partial_right_simplexGammaReal_pos`, `Papers.arxiv_2111_06880.simplexGamma_lt_succ_right`, `Papers.arxiv_2111_06880.simplexGamma_pos`, and `Papers.arxiv_2111_06880.isRobustEigenvector_regularSimplexTensor`.

---

### 7. Theorem 4.7 & Conjecture 4.9 (`main_revision1.tex:610, 758–760`, `arXiv:2111.06880v3`) — Unit Normalization and Circle of Real Eigenvectors at $(n, d) = (2, 4)$

- **Compiled statements**:
  1. Theorem 4.7 (`main_revision1.tex:610`) states for a regular $2$-simplex tensor at $d = 4$ that "any initializing vector $\mathbf{x}_0$ is a fixed point of the tensor power method."
  2. Conjecture 4.9 (`main_revision1.tex:758–760`) conjectures that all eigenvectors of a regular simplex tensor are complex except for the frame vectors and, when $d \ge 6$ is even, the boundary vectors of the regions of convergence.
- **Note**:
  1. Because $\mathcal{T} \cdot \mathbf{x}^3 = \frac{9}{8}\|\mathbf{x}\|^2 \mathbf{x}$ for $n = 2, d = 4$, the normalized tensor power map satisfies $\phi(\mathbf{x}_0) = \|\mathbf{x}_0\|^{-1}\mathbf{x}_0$ for $\mathbf{x}_0 \ne 0$ (and $\phi(0) = 0$): every unit vector $\|\mathbf{x}_0\| = 1$ is fixed on step $0$, while a nonzero vector with $\|\mathbf{x}_0\| \ne 1$ normalizes to the unit circle on step $1$ and remains fixed for all iterates $k \ge 1$.
  2. By the same identity, every unit vector on $S^1 \subset \mathbb{R}^2$ (such as $(1, 0)^\top$ for the Mercedes-Benz frame, cf. Table 2 at `main_revision1.tex:677–680`) is a real eigenvector with eigenvalue $9/8$ at $(n, d) = (2, 4)$, so Conjecture 4.9 requires excluding $(n, d) = (2, 4)$.
- **Lean counterexamples & amended statements** (`SimplexFrame.lean`, `SimplexRobustness.lean`, `TwoSimplex.lean`):
  - Counterexamples at $(n, d) = (2, 4)$: `Papers.arxiv_2111_06880.errata_thm4_6_d4_nonunit_not_fixed` and `Papers.arxiv_2111_06880.errata_conj4_8_two_four_not_mem_signedSimplexSet`.
  - Amended statements: `Papers.arxiv_2111_06880.tensorPowerMap_regularSimplexTensor_four_fixed_of_norm_eq_one`, `Papers.arxiv_2111_06880.iterate_tensorPowerMap_regularSimplexTensor_four`, and `Papers.arxiv_2111_06880.RegularSimplexRealEigenvectorConjecture`.

## Section-to-Module Mapping

| Source Section (`arXiv:2111.06880v3`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 (Definition 2.1, Eq. (2.1)): symmetric decompositions, contractions, eigenpairs | `Papers/arxiv_2111_06880/Defs.lean` | `symmRankOne`, `symmDecompTensor`, `IsSymmetricDecomp`, `symmRank`, polarization (`exists_isSymmetricDecomp_of_isSymmetric`), `modeFreeVecContract`, `euclidVecContract`, `IsEigenpair`, `IsEuclidEigenpair`, Z-eigenpair equivalence (`isEuclidEigenpair_iff_isZEigenpair_of_norm_eq_one`) |
| Section 2 (Eqs. (2.2)–(2.3)): best rank-one approximation, tensor power method, `odeco` tensors | `Papers/arxiv_2111_06880/TensorPowerMethod.lean` | `frobeniusNorm`, critical-point characterization (`rankOneApprox_criticalPoint_iff_isEuclidEigenpair`), `tensorPowerMap`, `IsRobustEigenvector`, `IsRobustEigenvectorUpToSign`, `IsOdecoDecomp`, `IsOdecoTensor`, `IsOdecoTensor.symmRank_le` |
| Section 3 (Theorem 3.1, Lemmas 3.2–3.3, Eqs. (3.1)–(3.6)) | `Papers/arxiv_2111_06880/MainTheorem.lean` | Fixed-point attraction and exact Ostrowski R-linear rate (`attractingFixedPt_and_linear_rate_of_realSpectralRadius_lt_one`, `ostrowski_rate_of_pos_realSpectralRadius_lt_one`), Jacobian formula and symmetry (`jacobianMatrix_tensorPowerMap_of_isSymmetric`, `isSymm_jacobianMatrix_tensorPowerMap_of_isSymmetric`), asymptotic robustness (`exists_order_isRobustEigenvector_of_pos_of_not_collinear`, `exists_order_isRobustEigenvectorUpToSign_of_ne_zero_of_not_collinear`) |
| Sections 4.1–4.2, Example 4.5 & Section 5: Definitions 4.1 & 4.3, Welch bound (Eq. (4.6)), Theorems 4.2 & 4.4, `odeco` robustness, Conjecture 5.2 | `Papers/arxiv_2111_06880/EquiangularTensors.lean` | `IsUnitEquiangularSet`, `IsUnitETF`, `welch_bound`, `maxCoherence_eq_welch_iff_isUnitETF`, Theorem 4.2 (`isRobustEigenvector_of_odd_of_mulVec_eq_zero_of_bound`), Theorem 4.4 (`isRobustEigenvector_etfAllOnesTensor_of_bound`, `exists_even_order_isRobustEigenvector_etfAllOnesTensor`), Example 4.5 (`IsOdecoDecomp.isRobustEigenvector_of_pos`), Conjecture 5.2 (`ETFPerturbationStabilityConjecture`) |
| Sections 4.3–4.4 (Eqs. (4.9)–(4.11)): regular $n$-simplex frames, canonical construction, Mercedes-Benz frame, $d = 4$ case of Theorem 4.7 | `Papers/arxiv_2111_06880/SimplexFrame.lean` | `IsUnitRegularSimplexFrame`, rank & all-ones kernel (`IsUnitRegularSimplexFrame.rank_eq`, `IsUnitRegularSimplexFrame.mulVec_eq_zero_iff_const`), `canonicalRegularSimplexMatrix`, `mercedesBenzMatrix`, `regularSimplexTensor`, $d = 4$ circle fixedness (`tensorPowerMap_regularSimplexTensor_four_fixed_of_norm_eq_one`, `iterate_tensorPowerMap_regularSimplexTensor_four`) |
| Section 4.3: Theorem 4.6 & Table 1 sharpness | `Papers/arxiv_2111_06880/SimplexRobustness.lean` | `simplexGamma`, `simplexGamma_pos`, Theorem 4.6 (`isRobustEigenvector_regularSimplexTensor`), Table 1 low-order non-robustness and sharp threshold $d \ge 5$ at $n = 2$ (`isRobustEigenvector_regularSimplexTensor_two_frameCol_iff`, `isRobustEigenvector_mercedesBenzMatrix_iff`) |
| Section 4.4 & Appendix A (Eqs. (A.1)–(A.2)): Theorem 4.7, complex determinant system, Conjectures 4.8 & 4.9 | `Papers/arxiv_2111_06880/TwoSimplex.lean` | Planar sector convergence (`tendsto_iterate_tensorPowerMap_regularSimplexTensor_two`), robust/boundary/real eigenvector classifications (`isRobustEigenvector_regularSimplexTensor_two_iff`, `mem_frontier_convergenceRegion_iff_mem_simplexSectorBoundary`, `isEuclidEigenvector_regularSimplexTensor_two_iff`), complex determinant system (`isEigenvector_mercedesBenzComplexTensor_iff_det`), `RegularSimplexRobustConjecture`, `RegularSimplexRealEigenvectorConjecture` |
| Section 4.5 (Eqs. (4.12)–(4.14)): cube, icosahedral, and $16$-line ETFs; Examples 4.10 & 4.11; Theorem 4.2 Eq. (4.4) counterexample | `Papers/arxiv_2111_06880/OtherEquiangular.lean` | `cubeDiagonalsMatrix`, `icosahedralMatrix`, `sixteenLinesMatrix`, Example 4.10 (`isRobustEigenvector_icosahedralMatrix_of_even`, `not_isEuclidEigenvector_icosahedralMatrix_of_odd`, `isRobustEigenvector_icosahedralMatrix_zero`), Example 4.11 (`nonETFEquiangularMatrix`, `not_isETF_nonETFEquiangularMatrix`, `not_isEuclidEigenvector_etfAllOnesTensor_nonETFEquiangularMatrix`, `isEuclidEigenpair_nonETFEquiangularMatrix_of_odd`, `not_isEuclidEigenvector_nonETFEquiangularMatrix_of_even`), `errata_thm4_2_indefinite_bound_not_robust` |
