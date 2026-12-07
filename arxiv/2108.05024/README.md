# Learning Strange Attractors with Reservoir Systems (`arXiv:2108.05024`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Learning strange attractors with reservoir systems* by Lyudmila Grigoryeva, Allen Hart, and Juan-Pablo Ortega (`arXiv:2108.05024v1`, DOI `10.1088/1361-6544/ace492`, *Nonlinearity*, 2023). All declarations live in `namespace Papers.arxiv_2108_05024` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Learning strange attractors with reservoir systems*
- **Author(s)**: Lyudmila Grigoryeva, Allen Hart, Juan-Pablo Ortega
- **Copyright**: Copyright © 2023 Lyudmila Grigoryeva, Allen Hart, Juan-Pablo Ortega (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.05024 (`arXiv:2108.05024v1`); DOI: https://doi.org/10.1088/1361-6544/ace492; *Nonlinearity* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and their [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes every numbered theorem, proposition, corollary, and lemma proved in Sections 2, 3, 4, and 6 (Appendix) of `RC21.tex` (Theorems 2.1, 3.1, 4.1, and 4.5; Corollary 2.2; Propositions 2.3 and 4.4; Lemmas 3.2, 3.3, 4.2, 4.3, 6.1, 6.2, and 6.3), together with the readout learnability remark in Section 1 and a joint non-vacuity witness on the circle `AddCircle (1 : ℝ)`.
- **Historical background and numerical experiments**: Takens' delay-embedding theorem is stated in Section 1 as Theorem 1.1 (`RC21.tex:106-120`) as cited background motivation (Huke 2006) rather than proved in this paper; in `Papers/arxiv_2108_05024/PeriodicImmersion.lean`, `takens_lowerShift_satisfies_immersion_hypotheses` verifies nilpotency (`A^N = 0`), `ρ(A) = 0`, Krylov linear independence, and the sharp necessary-and-sufficient criterion `q * n < (2 * q + 1) + n` for periodic-orbit resolvent independence (see [Formalization Notes](#formalization-notes)). Section 5 consists of empirical numerical experiments (Rössler, Van der Pol, and Lorenz plots) with no formal mathematical statements to prove.
- **Source discrepancies noted and repaired**: Proposition 2.3(ii) (`RC21.tex:241-245`) holds for `r = 1` (`NonCompactC1GS.lean`) but fails as stated for `r ≥ 2` because the stated inequality omits the `i`-th power of `‖Tφ⁻¹‖_∞` arising from Faà di Bruno's chain rule. A counterexample on `AddCircle (200 : ℝ)` (`prop_2_3_ii_counterexample`) and the sharp repair (`‖A^{k_r}‖ ‖Tφ^{-k_r}‖_∞^r < 1`, `linearGS_contMDiff_of_spectralRadius_lt_one_repaired`) are proved, alongside clarifications of the Section 3 Takens lower-shift remark (`RC21.tex:326-330`) and Proposition 4.4(ii) (`RC21.tex:806-807`); see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `LinearReservoirDefs.lean` | §1–§2 (`RC21.tex:96-232`) | `delayMap`, `IsDriveResponseSol`, `HasEchoStateProperty`, `HasBoundedEchoStateProperty`, `IsGSRecursion`, `IsGeneralizedSynchronizationOn`, `IsGeneralizedSynchronization`, `not_isGeneralizedSynchronization_fst_zero`, `matrixCLM`, `linearStateMap`, `linearGS` |
| `SpectralRadius.lean` | §2–§4, §6 | `summable_norm_matrixCLM_pow`, `isUnit_one_sub_complex`, `spectralRadius_smul_pow_lt_one_of_min` |
| `RiemannianNorms.lean` | §2 (`RC21.tex:157-176, 189-256`) | `riemannianTangentNorm`, `pointwiseDerivNorm`, `supDerivNorm`, `pointwiseTangentMapNorm` |
| `RiemannianC1Space.lean` | §2 (`RC21.tex:157-176, 189-210`) | `supTangentMapNorm`, `supNorm`, `riemannianC1Norm`, equivalence with `ContMDiffMap.finiteAtlasSeminorm`, Banach completeness |
| `DifferentiableGS.lean` | §2 (`RC21.tex:189-240`) | **Theorem 2.1** (`differentiable_generalized_synchronization` with `IsGeneralizedSynchronizationOn` & `IsGSRecursion`), **Corollary 2.2** (`linearGS_exists_unique_of_opNorm_lt`), **Proposition 2.3(i)** (`linearGS_continuous_of_spectralRadius_lt_one` with `IsGeneralizedSynchronization`) |
| `NonCompactC1GS.lean` | §2 (`RC21.tex:241-245`) | **Proposition 2.3(ii), `r = 1`** on non-compact `M` (`linearGS_contMDiff_one_of_spectralRadius_lt_one`) |
| `HigherOrderGSBounds.lean` | §2 (`RC21.tex:241-256`) | Higher-order chart derivative bounds via Faà di Bruno under `‖A^{k_r}‖ ‖Tφ^{-k_r}‖_∞^r < 1` |
| `HigherOrderGS.lean` | §2 (`RC21.tex:241-256`) | **Repaired Proposition 2.3(ii)** (`linearGS_contMDiff_of_spectralRadius_lt_one_repaired`, `chartIteratedFDeriv_linearGSOperator_eq_tsum`), **Proposition 2.3(iii)** (`continuous_linearGSOperator`, `isOpen_setOf_isImmersion_linearGS`, `isOpen_setOf_isSmoothEmbedding_linearGS`) |
| `ErrataCounterexample.lean` | §2 (`RC21.tex:241-245`) | `flatAddCircleMetric`, `not_contMDiff_two_counterexample`, `prop_2_3_ii_counterexample` |
| `PeriodicImmersion.lean` | §3, §6.1 (`RC21.tex:326-443, 1027-1040`) | **Lemma 6.1** (`det_sub_smul_ne_zero_of_det_eq_zero_of_det_ne_zero`, `linearIndependent_add_smul_of_linearIndependent`), **Lemma 3.2** (`periodicPoint_spectralRadius_and_hasSum`), isomorphism invariance (`immersion_hypotheses_isomorphism_invariant`), Takens lower-shift verification (`takens_lowerShift_satisfies_immersion_hypotheses`), **Lemma 3.3** (`injective_mfderiv_linearGS_of_periodic`) |
| `AutoContraction.lean` | §3 (`RC21.tex:306-319, 444-575`) | Automatic `C^1` contraction and chart-derivative tail bound from continuity of `Θ` (`exists_chart_deriv_tail_bound_of_continuous_linearGS`) |
| `PeriodicImmersionDensity.lean` | §3 (`RC21.tex:388-443`) | Theorem 3.1 Step 1 (`exists_periodic_immersion_perturbation`) |
| `ImmersiveGSStep2.lean` | §3 (`RC21.tex:444-575`) | Single-ball submersion and Sard rank-increment perturbation for non-periodic points |
| `ImmersiveGS.lean` | §3 (`RC21.tex:306-319, 444-575`) | Step 2 (`exists_local_immersion_perturbation_nonperiodic`), **Theorem 3.1** (`isOpen_and_dense_setOf_isImmersion_linearGS`, `isOpen_and_dense_setOf_isImmersion_of_lamMax_nMin`) |
| `EmbeddingsSubmersion.lean` | §4.1 (`RC21.tex:685-770`) | Pair-separation submersion helpers (`continuous_ray_weakWhitney`, `exists_chart_bump_inside_open`, `exists_perturbation_separating_compact_offDiag`) |
| `Embeddings.lean` | §4.1 (`RC21.tex:582-770`) | **Lemma 4.2** (`injOn_linearGS_periodicPoints_iff`), **Lemma 4.3** (`exists_ball_injOn_of_isImmersion`), Step 1 and Step 2 of embedding density (`isOpen_and_dense_setOf_isSmoothEmbedding_of_dense_isImmersion`) |
| `RandomMatrices.lean` | §1, §4.2, §6.2 (`RC21.tex:149, 785-847, 1043-1109`) | **Lemma 6.2** (`ae_mvPolynomial_eval_complex_ne_zero`, `ae_mvPolynomial_eval_real_ne_zero`), **Lemma 6.3** (`ae_linearIndependent_poly_eval_mulVec`), **Proposition 4.4** (`ae_linearIndependent_krylov`, `ae_isUnit_and_linearIndependent_resolvent`, `not_isUnit_one_sub_smul_of_notMem_spectrum`), `ae_exists_pos_rescaling_krylov_and_periodic_resolvent`, `exists_readout_conjugacy_of_isSmoothEmbedding` |
| `LinearReservoirEmbeddings.lean` | §4.1–§4.2 (`RC21.tex:582-585, 848-853`) | **Theorem 4.1** (`theorem_immersions_are_embeddings`, `theorem_immersions_are_embeddings_of_lamMax_nMin`), **Theorem 4.5** (`theorem_linear_reservoir_embeddings`, `theorem_linear_reservoir_embeddings_readout`), joint non-vacuity witness (`exists_joint_nonvacuity_witness_linear_reservoir_embeddings`) |

## Supporting `PaperLib` Leaves

- `PaperLib.Geometry.Manifold.ImmersionOpenness`: openness of immersions and smooth embeddings on compact boundaryless manifolds in the weak Whitney `C^n` topology, plus uniform local injectivity stability.
- `PaperLib.Probability.RandomMatrix.PolynomialZeroSet`: almost-sure nonvanishing of nonzero multivariate polynomials evaluated on independent atomless (`NullSingletonClass`) real random variables.

## Formalization Notes

Source: Lyudmila Grigoryeva, Allen Hart, and Juan-Pablo Ortega, *Learning strange attractors with reservoir systems*, `arXiv:2108.05024v1` (DOI `10.1088/1361-6544/ace492`, *Nonlinearity*, 2023), `RC21.tex`.

### 1. Proposition 2.3(ii) (`RC21.tex:241-245`)

#### Discrepancy

In Section 2 (`RC21.tex:241-245`), Proposition 2.3(ii) states that if $\phi \in \mathrm{Diff}^r(M)$, $\rho(A) < 1$, and there exist $k_1, \dots, k_r \in \mathbb{N}$ such that
$$\|A^{k_i}\| \|T^i \phi^{-k_i}\|_\infty < 1 \quad \text{and} \quad \|T^i \phi^{-1}\|_\infty < \infty \qquad (i = 1, \dots, r),$$
then for every $\omega \in C^r(M, \mathbb{R})$ with $\|D^i \omega\|_\infty < \infty$ ($1 \le i \le r$), the linear generalized synchronization $f_{(\phi, \omega, F)}(m) = \sum_{j=0}^\infty A^j \mathbf{C} \omega(\phi^{-j}(m))$ belongs to $C^r(M, \mathbb{R}^N)$.

While this holds for $r = 1$ (proved on non-compact manifolds in `Papers.arxiv_2108_05024.linearGS_contMDiff_one_of_spectralRadius_lt_one`), the stated condition is insufficient for $r \ge 2$. By Faà di Bruno's chain rule, the $i$-th derivative of $\omega \circ \phi^{-j}$ contains the leading composition term $(D^i \omega \circ \phi^{-j}) \cdot (D \phi^{-j})^{\otimes i}$, whose norm grows like $\|T \phi^{-1}\|_\infty^{i j}$ rather than $\|T^i \phi^{-j}\|_\infty$. Consequently, $\|A\| \|T \phi^{-1}\|_\infty < 1$ and $\|A\| \|T^2 \phi^{-1}\|_\infty < 1$ do not prevent $\|A\| \|T \phi^{-1}\|_\infty^2 > 1$, under which the second-derivative series diverges.

#### Counterexample (Standard Lean Axioms)

In `Papers/arxiv_2108_05024/ErrataCounterexample.lean`, `Papers.arxiv_2108_05024.prop_2_3_ii_counterexample` constructs an explicit counterexample for $r = 2$ on the compact connected 1-manifold $M = \mathbb{R} / 200\mathbb{Z}$ (`AddCircle (200 : ℝ)`) with its flat Riemannian metric (`flatAddCircleMetric 200`):

- $N = 1$, $A = [1/3]$, $\mathbf{C} = [1]$ (so $\rho(A) = \|A\| = 1/3 < 1$);
- $\phi^{-1}$ lifted to $\mathbb{R}$ by $\psi(t) = t + \frac{60}{\pi}\bigl(2 \sin(\frac{\pi t}{100}) + \frac{1}{4}\sin(\frac{\pi t}{50})\bigr)$, which satisfies $\psi'(t) = \frac{1}{10} + \frac{12}{5}\cos^4(\frac{\pi t}{200}) \in [\frac{1}{10}, \frac{5}{2}]$ and $|\psi''(t)| \le \frac{6\pi}{125}$, giving
  $$\|A\| \|T \phi^{-1}\|_\infty \le \frac{1}{3} \cdot \frac{5}{2} = \frac{5}{6} < 1, \qquad \|A\| \|T^2 \phi^{-1}\|_\infty \le \frac{1}{3} \cdot \frac{6\pi}{125} = \frac{2\pi}{125} < 1,$$
  with $k_1 = k_2 = 1$;
- a $C^\infty$ observation $\omega_0(t) = 1 - \cos(\frac{\pi t}{100})$ with bounded derivatives of all orders.

Because $\psi'(0) = 5/2$ yields $\|A\| (\psi'(0))^2 = \frac{1}{3} \cdot \frac{25}{4} = \frac{25}{12} > 1$ (and locally $\psi'(t) \ge 2$ gives geometric growth factor $\frac{1}{3} \cdot 2^2 = \frac{4}{3} > 1$), the generalized synchronization $f_{(\phi, \omega_0, F)}$ is continuous (and $C^1$) but fails to be $C^2$ at $0$ (`not_contMDiff_two_counterexample`).

#### Sharp Repair and Downstream Results

Replacing the $r$-th order hypothesis with
$$\rho(A) < 1 \quad \text{and} \quad \|A^{k_r}\| \|T \phi^{-k_r}\|_\infty^r < 1 \quad \text{for some } k_r \ge 1$$
controls all Faà di Bruno partitions of order $\le r$ simultaneously on compact boundaryless manifolds. The repaired statement and termwise derivative identity are formalized in `Papers/arxiv_2108_05024/HigherOrderGS.lean` (`Papers.arxiv_2108_05024.linearGS_contMDiff_of_spectralRadius_lt_one_repaired` and `chartIteratedFDeriv_linearGSOperator_eq_tsum`), together with Proposition 2.3(iii) (`continuous_linearGSOperator`, `isOpen_setOf_isImmersion_linearGS`, `isOpen_setOf_isSmoothEmbedding_linearGS`). All downstream results in Sections 3 and 4 (Theorems 3.1, 4.1, and 4.5) hold in full under this repair (and Theorems 3.1 and 4.1 are proved directly from continuity of $\Theta_{(\phi, F)}$ in `C^2` without needing extra contraction hypotheses).

### 2. Takens lower-shift periodic-orbit resolvent condition (`RC21.tex:326-330`)

In Section 3 (`RC21.tex:326-330`), the remark comparing Theorem 3.1 (`RC21.tex:306-319`) to Takens' theorem states that the $(2q + 1)$-dimensional lower-shift matrix $A$ with $\mathbf{C} = (1, 0, \dots, 0)^\top$ (and more generally any reachable nilpotent linear system) trivially satisfies all hypotheses of Theorem 3.1. While $A^{2q+1} = 0$, $\rho(A) = 0$, and Krylov reachability hold unconditionally, the $q$ periodic-orbit resolvent vectors
$$\{(I - \lambda_j A^n)^{-1}(I - A)^{-1}(I - A^n)\mathbf{C}\}_{j=1}^q = \{(I - \lambda_j A^n)^{-1}\sum_{k=0}^{n-1} A^k \mathbf{C}\}_{j=1}^q$$
are linearly independent for distinct nonzero $\lambda_1, \dots, \lambda_q \in \mathbb{C}$ if and only if $qn < (2q + 1) + n$. Whenever $q \ge 2$ and $qn \ge (2q + 1) + n$ (for instance $q = 2$, $n = 5$), the non-zero powers of $A$ vanish above degree $2q$, collapsing the span below dimension $q$. In `Papers/arxiv_2108_05024/PeriodicImmersion.lean`, `Papers.arxiv_2108_05024.takens_lowerShift_satisfies_immersion_hypotheses` proves the exact equivalence `LinearIndependent ℂ (...) ↔ q * n < (2 * q + 1) + n` (holding for all $q \ge 1$ when $1 \le n \le 2$, and failing for $q \ge 2$ once $qn \ge 2q + 1 + n$).

### 3. Resolvent invertibility vs. spectrum in Proposition 4.4(ii) (`RC21.tex:790, 806-807, 832-842`)

In Section 4 (`RC21.tex:790, 806-807`), Proposition 4.4(ii) states that for distinct $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ ($m \le N$), almost surely $1, \lambda_1, \dots, \lambda_m \notin \sigma(A)$ and the vectors $(I - \lambda_j A)^{-1}(I - A)^{-1}(I - A^N)\mathbf{C}$ are linearly independent, and the proof (`RC21.tex:806-807`) infers invertibility of $I - \lambda_j A$ from $\lambda_j \notin \sigma(A)$. In fact, $\lambda_j \notin \sigma(A)$ means $\det(\lambda_j I - A) \ne 0$, whereas invertibility of $I - \lambda_j A$ requires $\det(I - \lambda_j A) \ne 0$ (i.e. $\lambda_j^{-1} \notin \sigma(A)$ when $\lambda_j \ne 0$); `Papers.arxiv_2108_05024.not_isUnit_one_sub_smul_of_notMem_spectrum` (`Papers/arxiv_2108_05024/RandomMatrices.lean`) records the explicit standard-Lean-axioms counterexample $N = 1$, $A = [1/2]$, $\lambda = 2$, where $1, 2 \notin \sigma(A)$ yet $I - 2A = 0$ is singular. Under the standing independent atomless entry assumptions of Proposition 4.4(ii), both $1, \lambda_1, \dots, \lambda_m \notin \sigma(A)$ and `IsUnit (1 - lam j • Aℂ)` hold almost surely (`Papers.arxiv_2108_05024.ae_isUnit_and_linearIndependent_resolvent`), so Proposition 4.4(ii) and Theorem 4.5 hold unconditionally in full.
