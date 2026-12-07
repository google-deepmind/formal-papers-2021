# Towards Efficient Compressive Data Collection in the Internet of Things (`arXiv:2106.00509v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Peng Sun, Liantao Wu, and Zhi Wang, *Towards
Efficient Compressive Data Collection in the Internet of Things* (`arXiv:2106.00509v1`).

## Formalization Notes

The notes below record four mathematical statement discrepancies encountered while formalizing
Peng Sun, Liantao Wu, and Zhi Wang, *Towards Efficient Compressive Data Collection in the Internet
of Things* (`arXiv:2106.00509v1`, `globecom21.tex`), together with
the corresponding Lean 4 counterexamples (on canonical Gaussian probability spaces satisfying all
standing hypotheses) and the amended theorems proved under standard Lean axioms.

---

### 1. Lemma 3 (``, Section 3.2, lines 454–459): Upper Range Bound $\delta_d \le 1$

#### Compiled source statement
In `globecom21.tex` (lines 454–459), Lemma 3 states that if $\{x_i\}_{i=1}^n$ has $kn$ ($0 < k < 1$)
nonzero entries distributed i.i.d. as $\mathcal{N}(0, 1/(kn))$, then
$$\Pr\!\left(\left|\sum_{i=1}^n x_i^2 - 1\right| \ge \delta_d\right)
  \le 2\exp\!\left(-\frac{nk \delta_d^2}{16}\right),$$
without repeating the upper bound $\delta_d \le 1$ from Lemma 2 (``).

#### Mathematical note & counterexample
Because a chi-squared sum of squares of Gaussian random variables has sub-exponential ($\exp(-c \delta_d)$)
rather than sub-Gaussian ($\exp(-c \delta_d^2)$) right tails as $\delta_d \to \infty$, the quadratic
exponent $-nk \delta_d^2 / 16$ holds on the bounded regime $0 \le \delta_d \le 1$ (which includes
every $\delta_d = \frac{2}{3}\delta_K < 1$ used in the downstream RIP proof), whereas for
sufficiently large $\delta_d > 1$ the Gaussian tail exceeds $2\exp(-nk \delta_d^2 / 16)$.

- **Counterexample (`Papers.arxiv_2106_00509.lemma3_unbounded_delta_counterexample` in
  `ConcentrationCounterexamples.lean`)**: At $n = 2$, $k = 1/2 \in (0, 1)$ ($kn = 1$ active entry
  of variance $1/(kn) = 1$), and $\delta_d = 32 > 1$,
  $$\Pr\!\left(\left|\sum_{i=1}^2 x_i^2 - 1\right| \ge 32\right)
    \ge \mathcal{N}(0, 1)([6, 7])
    > \frac{1}{3} e^{-49/2}
    > 2 e^{-64}
    = 2\exp\!\left(-\frac{2 \cdot (1/2) \cdot 32^2}{16}\right).$$
- **Amended theorems (`GramConcentration.lean`)**:
  `Papers.arxiv_2106_00509.measureReal_abs_sum_sq_sub_one_ge_le` and
  `Papers.arxiv_2106_00509.measureReal_sparseGaussian_gram_diag_sub_one_ge_le` prove the exact
  printed bound under $0 \le \delta_d \le 1$.

---

### 2. Lemma 4 (``, Section 3.2, lines 464–478): Sparsity Factor $k$ in the Exponent

#### Compiled source statement
In `globecom21.tex` (lines 464–470), Lemma 4 states that for two independent sequences
$\{x_i\}_{i=1}^n$ and $\{y_i\}_{i=1}^n$, each having $kn$ nonzero entries distributed i.i.d. as
$\mathcal{N}(0, 1/(kn))$, and $0 \le t \le 1$,
$$\Pr\!\left(\left|\sum_{i=1}^n x_i y_i\right| \ge t\right)
  \le 2\exp\!\left(-\frac{n t^2}{4 + 2t}\right).$$
In the compiled proof (lines 472–478), Eq. (14) (``, citing Haupt, Bajwa, Raz,
and Nowak, *IEEE Trans. Inf. Theory* 56(11), 2010) gives
$$2\exp\!\left(-\frac{t^2}{4\sigma^2(n_{\mathrm{eff}} \sigma^2 + t/2)}\right)$$
for $n_{\mathrm{eff}}$ terms of variance $\sigma^2$, and line 477 substitutes $n_{\mathrm{eff}} = kn$
together with $\sigma^2 = 1/n$ instead of the hypothesis variance $\sigma^2 = 1/(kn)$. Substituting
$\sigma^2 = 1/(kn)$ (and using $|S_x \cap S_y| \le kn$) yields the rate $-\frac{nk t^2}{4 + 2t}$
with an additional factor of $k$ in the numerator.

#### Counterexamples & amended theorems
- **Deterministic supports (`Papers.arxiv_2106_00509.lemma4_missing_sparsity_factor_counterexample`
  in `ConcentrationCounterexamples.lean`)**: At $n = 60$, $k = 1/60 \in (0, 1)$ ($kn = 1$, variance
  $1/(kn) = 1$), $S_x = S_y = \{0\}$, and $t = 1 \in [0, 1]$,
  $$\Pr\!\left(\left|\sum_{i=1}^{60} x_i y_i\right| \ge 1\right)
    > \frac{1}{9} e^{-4}
    > 2 e^{-10}
    = 2\exp\!\left(-\frac{60 \cdot 1^2}{4 + 2 \cdot 1}\right).$$
- **Independent uniform random supports
  (`Papers.arxiv_2106_00509.lemma4_uniform_random_supports_counterexample` in
  `ConcentrationCounterexamples.lean`)**: Even when the singleton support indices
  $(i_x, i_y) \in \mathrm{Fin}\,180 \times \mathrm{Fin}\,180$ ($k = 1/180$, $kn = 1$) are drawn
  independently and uniformly at random, at $t = 1 \in [0, 1]$,
  $$\Pr_{(i_x, i_y), G}\!\left(\left|\sum_{i=1}^{180} x_i y_i\right| \ge 1\right)
    > \frac{1}{32400} \cdot \frac{1}{9} e^{-4}
    > 2 e^{-30}
    = 2\exp\!\left(-\frac{180 \cdot 1^2}{4 + 2 \cdot 1}\right).$$
- **Amended theorems (`GramConcentration.lean`)**:
  `Papers.arxiv_2106_00509.measureReal_abs_sum_mul_gaussianReal_ge_le` proves Eq. (14) verbatim
  for dense i.i.d. Gaussian vectors, and
  `Papers.arxiv_2106_00509.measureReal_abs_sum_mul_sparseGaussian_ge_le` together with
  `Papers.arxiv_2106_00509.measureReal_sparseGaussian_gram_offDiag_ge_le` prove the amended bound
  $2\exp\!\left(-\frac{m_0 t^2}{4 + 2t}\right)$ ($m_0 = kn$) for all $t \ge 0$.

---

### 3. Theorem 5 (``, Section 3.2, lines 480–483): Column Normalization & Sparsity-Dependent Constants

#### Compiled source statement
In `globecom21.tex` (lines 480–483), Theorem 5 assumes that $\mathbf{\Phi} \in \mathbb{R}^{m \times n}$
($n > 2$) is a sparse matrix whose nonzero entries are i.i.d. $\mathcal{N}(0, 1/m)$, and concludes
that for any $\delta_K \in (0, 1)$ there exist constants $c_1, c_2$ depending only on $\delta_K$ and
$K$ such that whenever $m > c_2 \ln n$, $\mathbf{\Phi}$ satisfies $\mathrm{RIP}(K, \delta_K)$ with
probability exceeding $1 - \exp(-c_1 m)$.

#### Mathematical note & counterexamples
1. **Column-norm variance scaling**: When each column of $\mathbf{\Phi}$ has $m_0 = km$ nonzero
   entries ($0 < k < 1$) of variance $v = 1/m$, the expected squared column norm is
   $\mathbb{E}[\|\mathbf{\Phi}_{:, j}\|_2^2] = m_0 / m = k$ rather than $1$. Thus unscaled
   $\mathrm{RIP}(K, \delta_K)$ around $1$ requires active-entry variance $v = 1/m_0 = 1/(km)$
   (matching Lemmas 3 and 4), whereas under literal variance $v = 1/m$ the matrix satisfies
   $k$-scaled RIP (`Matrix.IsScaledRestrictedIsometry k K δK`) and $k^{-1/2}\mathbf{\Phi}$ satisfies
   unscaled $\mathrm{RIP}(K, \delta_K)$.
2. **Dependence of $c_1, c_2$ on the column sparsity fraction $k = m_0 / m$**: Even under unit
   expected squared column norm ($v = 1/m_0$), the exponential concentration rate in Lemmas 3 and 4
   scales with $m_0 = km$ rather than $m$. Consequently $c_1$ and $c_2$ depend on $(k, K, \delta_K)$
   and cannot be chosen independent of $k$ as $k = m_0 / m \to 0$ (for instance at $m_0 = 1$ with
   growing $m$).

- **Counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2106_00509.theorem5_unscaled_variance_counterexample`: At $n = 3 > 2$, $K = 1$,
    $\delta_K = 1/2$, and fixed sparsity $k = 1/4$ with literal variance $v = 1/m$, for every
    $c_1, c_2 > 0$ there exist $m = 4m_0 > c_2 \ln n$ and $m_0$-regular supports $S$ such that
    $\Pr(\mathrm{IsRestrictedIsometry}(\mathbf{\Phi}_{S, G}, 1, 1/2)) < 1 - \exp(-c_1 m)$.
  - `Papers.arxiv_2106_00509.theorem5_sparsity_independent_constants_counterexample`: Even under
    unit-column-norm variance $v = 1/m_0$, at $n = 3 > 2$, $K = 1$, $\delta_K = 1/2$, and $m_0 = 1$,
    for every $c_1, c_2 > 0$ there exists $m > c_2 \ln n$ such that
    $\Pr(\mathrm{IsRestrictedIsometry}(\mathbf{\Phi}_{S, G}, 1, 1/2)) < 1 - \exp(-c_1 m)$.
- **Amended theorems (`ProbabilisticRIP.lean`)**:
  `Papers.arxiv_2106_00509.prob_sparseGaussianMatrix_isRestrictedIsometry` and
  `Papers.arxiv_2106_00509.exists_constants_prob_sparseGaussianMatrix_isRestrictedIsometry` prove
  unscaled RIP under $v = 1/m_0$ with explicit constants $c_1 = \frac{k \delta_K^2}{84 K^2}$ and
  $c_2 = \frac{252 K^2}{k \delta_K^2}$, while
  `Papers.arxiv_2106_00509.prob_sparseGaussianMatrix_isScaledRestrictedIsometry_of_var_inv_rows`
  proves $k$-scaled RIP and $k^{-1/2}$-rescaled RIP under literal variance $v = 1/m$.

---

### 4. Corollary 6 (``, Section 3.2, lines 492–494): Submatrix Normalization & Received-Sparsity Constants

#### Compiled source statement
In `globecom21.tex` (lines 492–494), Corollary 6 assumes that $\mathbf{\Phi} \in \mathbb{R}^{m \times n}$
($n > 2$) is a sparse matrix whose nonzero entries are i.i.d. $\mathcal{N}(0, 1/n)$, and states that
for $m'$-row submatrices ($\mu = m'/m$) there exist constants $c_3, c_4$ depending only on
$(\delta_K, K, \mu)$ such that whenever $m > c_4 \ln n$, the row submatrix satisfies
$\mathrm{RIP}(K, \delta_K)$ with probability exceeding $1 - \exp(-c_3 m)$.

#### Mathematical note & counterexamples
If the $m'$-row submatrix $\mathbf{\Phi}_r \mathbf{\Phi}_{S, G}$ retains $m'_0 = k' m'$ active
entries per column ($k' \in (0, 1]$) with entry variance $v = 1/n$, each received column has
expected squared norm $m'_0 / n$, which equals $1$ only when $m'_0 = n$. In general, unscaled RIP
holds under active-entry variance $v = 1/m'_0$ (or after rescaling by $\sqrt{n / m'_0}$ under
$v = 1/n$), and the constants $c_3 = \mu \frac{k' \delta_K^2}{84 K^2}$ and
$c_4 = \frac{252 K^2}{\mu k' \delta_K^2}$ depend on the received column sparsity fraction
$k' = m'_0 / m'$ as well as $(\delta_K, K, \mu)$.

- **Counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2106_00509.corollary6_unscaled_variance_counterexample`: Under literal entry
    variance $v = 1/n$ at $n = 4 > 2$, $K = 1$, $\delta_K = 1/2$, $\mu = 1/2$, and $k' = 1/2$, for
    every $c_3, c_4 > 0$ there exist $m = 4m'_0 > c_4 \ln n$, $m' = 2m'_0$, an injective selection
    map $J$, and supports $S$ with received column cardinality $m'_0$ such that
    $\Pr(\mathrm{IsRestrictedIsometry}(\mathbf{\Phi}_r \mathbf{\Phi}_{S, G}, 1, 1/2)) <
    1 - \exp(-c_3 m)$.
  - `Papers.arxiv_2106_00509.corollary6_sparsity_independent_constants_counterexample`: Even under
    variance $v = 1/m'_0$, at $n = 4 > 2$, $K = 1$, $\delta_K = 1/2$, $\mu = 1/2$, and $m'_0 = 1$,
    for every $c_3, c_4 > 0$ there exist $m = 2m' > c_4 \ln n$, $J$, and $S$ such that
    $\Pr(\mathrm{IsRestrictedIsometry}(\mathbf{\Phi}_r \mathbf{\Phi}_{S, G}, 1, 1/2)) <
    1 - \exp(-c_3 m)$.
- **Amended theorems (`SubmatrixRIP.lean`)**:
  `Papers.arxiv_2106_00509.prob_lossySelectionMatrix_mul_sparseGaussianMatrix_isRestrictedIsometry`
  and `Papers.arxiv_2106_00509.exists_constants_prob_lossySelectionMatrix_mul_sparseGaussianMatrix`
  prove unscaled RIP under $v = 1/m'_0$, while
  `Papers.arxiv_2106_00509.prob_lossySelectionMatrix_mul_sparseGaussianMatrix_of_var_inv` proves
  $(m'_0 / s)$-scaled and $\sqrt{s / m'_0}$-rescaled RIP under any variance $v = 1/s$ (recovering
  unscaled RIP directly when $m'_0 = s$).

## Source & Attribution

- **Title**: *Towards Efficient Compressive Data Collection in the Internet of Things*
- **Author(s)**: Peng Sun, Liantao Wu, Zhi Wang
- **Copyright**: Copyright © 2021 Peng Sun, Liantao Wu, Zhi Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.00509 (`arXiv:2106.00509v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every definition, lemma, theorem, corollary, and counterexample in `Papers.arxiv_2106_00509` is verified in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional conjecture hypotheses.
- **Formalized scope (`globecom21.tex`, `arXiv:2106.00509v1`)**:
  - **Section 2 (``, System Model and Problem Formulation)**: compressive source coding (``), lossy channel forward model (``), binary lossy selection matrix (``) and its $4 \times 7$ reception example (``), $\ell_0$ and $\ell_1$ sparse recovery problems (``, ``), and relative Euclidean signal recovery error.
  - **Section 3.1 (``, Sparse Gaussian Matrix Construction)**: unstructured sparse placement (`sparsePlacementMatrix`) and structured Toeplitz-like cyclic diagonal placement (`toeplitzSparsePlacement`, `toeplitzSparseMatrix`), together with their equivalence to column-masked sparse Gaussian matrices (`sparseGaussianMatrix`).
  - **Section 3.2 (``, RIP Proof for Sparse Gaussian Matrix)**: standard RIP and $\mathbf{\Psi}$-RIP under orthogonal transforms $\mathbf{\Psi} \in O(N)$, the principal Gram submatrix eigenvalue criterion for RIP, Lemma 1 (``, Gershgorin circle theorem over $\mathbb{R}$ and $\mathbb{C}$), Lemma 2 (``, deterministic Gram RIP criterion), Lemma 3 (``, diagonal chi-squared concentration), Eq. (14) (``) and Lemma 4 (``, off-diagonal Gaussian product sub-Gamma concentration), Theorem 5 (``, high-probability RIP for sparse Gaussian matrices), Corollary 6 (``, high-probability RIP for lossy row submatrices), end-to-end basis pursuit recovery in the IoT cascade, and a joint non-vacuity witness using the $4 \times 4$ Walsh–Hadamard orthogonal transform.
  - **Statement adjustments (`## Formalization Notes`)**: Four statement adjustments in Lemma 3 ($\delta_d \le 1$), Lemma 4 (sparsity factor $k$ in the exponential rate), Theorem 5 (variance normalization and dependence of $c_1, c_2$ on column sparsity $k$), and Corollary 6 (variance normalization and dependence of $c_3, c_4$ on received column sparsity $k'$) are documented in `## Formalization Notes` with self-contained counterexamples to the unadjusted bounds.
  - **Empirical section boundary**: Section 4 (``, Performance Evaluation) consists of numerical recovery plots on SensorScope temperature traces and STM32W108 hardware timing/memory measurements and contains no additional theorem statements.

## Module Map

All declarations live in `namespace Papers.arxiv_2106_00509` and are re-exported by `Papers/arxiv_2106_00509.lean`:

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2106_00509/SystemModel.lean` | Lossy selection matrices, $4 \times 7$ reception witness, compressive IoT forward model, $\ell_0$/$\ell_1$ recovery problems, relative recovery error, $\mathbf{\Psi}$-RIP, and exact $\ell_0$/$\ell_1$ recovery bridges. |
| `Papers/arxiv_2106_00509/DeterministicRIP.lean` | Real and complex Gershgorin eigenvalue localization (Lemma 1), principal Gram submatrix eigenvalue bounds, deterministic Gram RIP criterion (Lemma 2), Candès $\ell_1$ error bridge, and $2 \times 2$ witness. |
| `Papers/arxiv_2106_00509/SparseGaussianMatrix.lean` | Unstructured (`sparsePlacementMatrix`) and Toeplitz-like (`toeplitzSparseMatrix`) constructions, column-masked `sparseGaussianMatrix` Gram formulas, row-selection identity, and `gaussianMatrixMeasure`. |
| `Papers/arxiv_2106_00509/GramConcentration.lean` | Diagonal chi-squared tail bound (Lemma 3) and off-diagonal Gaussian product sub-Gamma MGF and tail bounds (Eq. 14 and Lemma 4). |
| `Papers/arxiv_2106_00509/ProbabilisticRIP.lean` | Borel measurability of RIP events, Fubini product slice transfer, high-probability RIP for sparse Gaussian matrices (Theorem 5, both $v = 1/m_0$ and scaled/rescaled $v = 1/m$ forms), and Section 3.1 placement specializations. |
| `Papers/arxiv_2106_00509/SubmatrixRIP.lean` | Lossy row-submatrix RIP (Corollary 6), end-to-end IoT $\mathbf{\Psi}$-RIP exact basis pursuit recovery, $4 \times 4$ Walsh–Hadamard transform, and `intended_domain_joint_witness`. |
| `Papers/arxiv_2106_00509/ConcentrationCounterexamples.lean` | Gaussian interval lower bound and measure-theoretic counterexamples for the unadjusted statements of Lemma 3 and Lemma 4. |
| `Papers/arxiv_2106_00509/Errata.lean` | Measure-theoretic counterexamples for unscaled variance and sparsity-independent constants in Theorem 5 and Corollary 6. |
