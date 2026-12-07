# Discrete Lohe Aggregation Flows (`arXiv:2110.12366v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Hyungjun Choi, Seung-Yeal Ha, and Hansol Park,
*Emergent behaviors of discrete Lohe aggregation flows* (`arXiv:2110.12366v3`, `math-ph`).
All sound compiled results are formalized under standard Lean axioms; three localized statement
discrepancies—the sign convention of the `4 × 4` Pauli reduction matrix (`main.tex:319–325`) and
the literal `d ≥ 2` left-quotient limit statements in Theorems 6.4(ii) (`main.tex:1343–1344`) and
6.9(ii) (`main.tex:1644–1645`)—are formally disproved by standard-Lean-axioms counterexamples
alongside proved sharp repairs (with zero omitted downstream theorems).

## Source & Attribution

- **Title**: *Emergent behaviors of discrete Lohe aggregation flows*
- **Author(s)**: Hyungjun Choi, Seung-Yeal Ha, Hansol Park
- **Copyright**: Copyright © 2021 Hyungjun Choi, Seung-Yeal Ha, Hansol Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.12366 (`arXiv:2110.12366v3`); arXiv math-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

All sound compiled mathematical definitions, propositions, lemmas, theorems, and formal remarks of
`arXiv:2110.12366v3` (`main.tex`, lines 1–1791) are formalized in
`namespace Papers.arxiv_2110_12366` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s, zero external axioms, and zero conditional placeholders.

The formalization reuses canonical shared matrix norms (`TauCeti.Analysis.Matrix.{Frobenius,L2OpNorm}`),
semialgebraic geometry (`TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic`), and variational
Kurdyka–Łojasiewicz machinery (`PaperLib.Optimization.VariationalAnalysis.{NormalCone,SemialgebraicKL}`).
No downstream results are omitted; three localized statement discrepancies in the source preprint
(Sections 2.2, 6.1.2, and 6.2) are accompanied by standard-Lean-axioms counterexample theorems and
their sharp repaired theorems (see `## Formalization Notes` below):

- **Section 2.2 `d = 2` Pauli reduction matrix** (`main.tex:319–325`): literal matrix disproved in
  `Papers.arxiv_2110_12366.pauliSkewOmegaLiteral_not_reduction`; sharp equivalence proved via
  `Papers.arxiv_2110_12366.pauliSkewOmega` in `isContinuousLoheMatrixSol_pauliUnitary`,
  `isContinuousPauliLoheSol_of_pauliUnitary`, `isContinuousLoheMatrixSol_pauliUnitary_iff`,
  `isContinuousLoheRightInvSol_pauliUnitary`, and `isContinuousPauliLoheSol_zero_iff`.
- **Theorem 6.4(ii) left-quotient limit** (`main.tex:1343–1344`): disproved for `d ≥ 2` in
  `Papers.arxiv_2110_12366.dlmBFlow_literal_leftQuotient_false`; sharp right-quotient limit
  `U_i(n)ᴴ \tilde{U}_i(n) → L∞` proved in `Papers.arxiv_2110_12366.dlmBFlow_exists_conjTranspose_mul_limit`
  and `d = 1` left-quotient proved in `Papers.arxiv_2110_12366.dlmBFlow_exists_mul_conjTranspose_limit_one`.
- **Theorem 6.9(ii) left-quotient limit** (`main.tex:1644–1645`): disproved for `d ≥ 2` in every
  small-`β` regime in `Papers.arxiv_2110_12366.dlmCFlow_literal_leftQuotient_false`; sharp
  right-quotient limit proved in `Papers.arxiv_2110_12366.dlmCFlow_exists_conjTranspose_mul_limit`
  and `d = 1` left-quotient proved in `Papers.arxiv_2110_12366.dlmCFlow_exists_mul_conjTranspose_limit_one`.

---

## Formalization Notes

### 1. Sign Convention in the `d = 2` Pauli Reduction Matrix (`main.tex:319–325`)

- **Location**: Section 2.2, `main.tex`, lines 296–329 (`arXiv:2110.12366v3`).
- **Discrepancy**: With the Pauli matrices `\sigma_1, \sigma_2, \sigma_3` defined at
  `main.tex:296–308` (`\sigma_1 = \mathrm{diag}(1,-1)`, `\sigma_2 = \bigl(\begin{smallmatrix}0 & -\mathrm{i}\\ \mathrm{i} & 0\end{smallmatrix}\bigr)`, `\sigma_3 = \bigl(\begin{smallmatrix}0 & 1\\ 1 & 0\end{smallmatrix}\bigr)`), the unitary ansatz
  `U_i = e^{-\mathrm{i}\theta_i}(\mathrm{i}\sum_{k=1}^3 x_i^k \sigma_k + x_i^4 I_2)` and
  Hamiltonian `H_i = \sum_{k=1}^3 \omega_i^k \sigma_k + \nu_i I_2` yield the reduced equations
  `(2.8)` (`main.tex:312–317`) and `\theta_i = 0, \nu_i = 0` reduction (`main.tex:326–329`)
  with the `4 × 4` skew-symmetric matrix `Papers.arxiv_2110_12366.pauliSkewOmega`, whose
  upper-left `3 × 3` block has the opposite sign from the literal matrix
  `Papers.arxiv_2110_12366.pauliSkewOmegaLiteral` printed at `main.tex:319–325`. (Note also
  the minor cross-reference typo citing equation `(2.1)` instead of `(2.7)` at `main.tex:326`.)
- **Disproof (`standard Lean axioms`)**:
  `Papers.arxiv_2110_12366.pauliSkewOmegaLiteral_not_reduction` (`PauliReduction.lean`)
  constructs an explicit `N = 1`, `\kappa = 0`, `\nu = 0`, `\omega = (0, 0, 1)` unit curve
  `\mathbf{x}_0(t) = (\cos t, -\sin t, 0, 0)` whose unitary lift solves the continuous Lohe
  matrix ODE `(2.1)` (`IsContinuousLoheMatrixSol`), yet `\dot{\mathbf{x}}_0(0) = (0, -1, 0, 0)` is
  the negative of `pauliSkewOmegaLiteral \omega \cdot \mathbf{x}_0(0) = (0, 1, 0, 0)`, so
  `pauliSkewOmegaLiteral` does not satisfy the reduced sphere ODE.
- **Sharp repair**: Using `Papers.arxiv_2110_12366.pauliSkewOmega`, both directions `(2.8)` and
  the `\theta_i = 0, \nu_i = 0` reduction hold identically
  (`Papers.arxiv_2110_12366.isContinuousLoheMatrixSol_pauliUnitary`,
  `Papers.arxiv_2110_12366.isContinuousPauliLoheSol_of_pauliUnitary`,
  `Papers.arxiv_2110_12366.isContinuousLoheMatrixSol_pauliUnitary_iff`,
  `Papers.arxiv_2110_12366.isContinuousLoheRightInvSol_pauliUnitary`, and
  `Papers.arxiv_2110_12366.isContinuousPauliLoheSol_zero_iff`). No downstream theorems depend on
  this literal matrix.

### 2. Theorem 6.4(ii): Left-Quotient vs. Right-Quotient Convergence (`main.tex:1343–1344`)

- **Location**: Section 6.1.2, Theorem 6.4(ii), `main.tex`,
  lines 1335–1374 (`arXiv:2110.12366v3`).
- **Discrepancy**: Theorem 6.4(ii) asserts that under `0 < \beta = \kappa h < \beta_1`,
  `0 < \alpha < M(\beta)`, and `\mathcal{U}(n), \tilde{\mathcal{U}}(n) \in \overline{\mathcal{B}(\alpha)}`
  for all `n \ge 0`, there exists a unitary matrix `L^\infty \in \mathbf{U}(d)` independent of `i`
  such that `\lim_{n\to\infty} U_i(n)\tilde{U}_i^\dag(n) = L^\infty`. For `d \ge 2`, this literal
  left-quotient statement does not hold: Discrete Lohe Matrix Model B (`(D-12-0)`) is invariant under
  right translation `U_i \mapsto U_i L`, whereas the left factor `\exp(-\mathrm{i}H_i h)` does
  not cancel inside `U_i(n)\tilde{U}_i^\dag(n)`. In the printed proof (`main.tex:1362`), the
  claimed equality `\lVert U_i(n+1)\tilde{U}_i^\dag(n+1) - U_i(n)\tilde{U}_i^\dag(n)\rVert_{\mathrm{F}} = \lVert U_i(n+1)U_i^\dag(n) - \tilde{U}_i(n+1)\tilde{U}_i^\dag(n)\rVert_{\mathrm{F}}`
  does not hold in general when `U_i(n)` and `\tilde{U}_i(n)` differ by a non-central right
  factor.
- **Disproof (`standard Lean axioms`)**:
  `Papers.arxiv_2110_12366.dlmBFlow_literal_leftQuotient_false` (`HeterogeneousModelB.lean`)
  exhibits an explicit `d = 2, N = 2` heterogeneous ensemble (`H = (\mathrm{diag}(\omega,-\omega), \mathrm{diag}(-\omega,\omega))` with `\omega = 1/128`, `\kappa = 1`, `h = 1/16`, `\alpha = 1/16`, `U_0^0 = U_1^0 = I_2`, and `\tilde{U}_i^0` right-multiplied by the swap matrix) satisfying every standing and local hypothesis of Theorems 6.4 and 6.6 (`\sum H_k = 0`, `D(H) > 0`, Theorem 6.6's coupling bound, and `\mathcal{U}(n), \tilde{\mathcal{U}}(n) \in \overline{\mathcal{B}(\alpha)}` for all `n`), yet `\lVert U_0(n)\tilde{U}_0(n)^\dag - U_1(n)\tilde{U}_1(n)^\dag\rVert_{\mathrm{F}} \ge 2\omega h > 0` for all `n \ge 1`, so no common limit `L^\infty` exists.
- **Sharp repair and downstream completeness**: Replacing the left quotient by the right quotient
  `U_i(n)^\dag \tilde{U}_i(n)` (where `\exp(-\mathrm{i}H_i h)` cancels identically on the left in
  `U_i(n+1)^\dag \tilde{U}_i(n+1) - U_i(n)^\dag \tilde{U}_i(n)`), convergence to a common unitary
  limit `L^\infty \in \mathbf{U}(d)` independent of `i` holds in every dimension `d`
  (`Papers.arxiv_2110_12366.dlmBFlow_exists_conjTranspose_mul_limit`). In the commutative scalar
  case `d = 1`, the literal left quotient also converges
  (`Papers.arxiv_2110_12366.dlmBFlow_exists_mul_conjTranspose_limit_one`). Downstream Theorem
  6.6(i)–(ii) (`HeterogeneousModelBLocking.lean`) relies only on Theorem 6.4(i)
  (`d(\mathcal{U}(n), \tilde{\mathcal{U}}(n))` contraction) and is formalized in full
  without conditional hypotheses.

### 3. Theorem 6.9(ii): Left-Quotient vs. Right-Quotient Convergence (`main.tex:1644–1645`)

- **Location**: Section 6.2, Theorem 6.9(ii), `main.tex`,
  lines 1634–1656 (`arXiv:2110.12366v3`).
- **Discrepancy**: Theorem 6.9(ii) states the same left-quotient limit `\lim_{n\to\infty}
  U_i(n)\tilde{U}_i^\dag(n) = L^\infty \in \mathbf{U}(d)` independent of `i` for Discrete Lohe
  Matrix Model C (`(D-16)`). For `d \ge 2`, this does not hold for the same non-commutativity reason
  as in Theorem 6.4(ii), even in every small-`\beta` regime of Proposition 6.8.
- **Disproof (`standard Lean axioms`)**:
  `Papers.arxiv_2110_12366.dlmCFlow_literal_leftQuotient_false` (`HeterogeneousModelCLocking.lean`)
  proves that for every `C > 0`, `\varepsilon > 0`, and `\beta^\ast > 0`, there exists a `d = 2, N = 2`
  heterogeneous Model C system satisfying all standing and local hypotheses of Theorem 6.9 and
  Proposition 6.8 (`0 < \kappa h < \min(\beta^\ast, \beta_1)`, `0 < D(H)/\kappa \le C(\kappa h)^{1+\varepsilon}`,
  `\sum H_k = 0`, `0 < \alpha < M(\kappa h) - 2 D(H)/\kappa`, `\mathcal{V}^0, \tilde{\mathcal{V}}^0 \in \mathcal{B}((\kappa h)^{\varepsilon/2})`,
  and `\mathcal{U}(n), \tilde{\mathcal{U}}(n) \in \overline{\mathcal{B}(\alpha)}` for all `n`), yet
  no matrix `L^\infty` is the common limit of `U_i(n)\tilde{U}_i^\dag(n)`.
- **Sharp repair and downstream completeness**: The right quotient `U_i(n)^\dag \tilde{U}_i(n)`
  converges to a common unitary limit `L^\infty \in \mathbf{U}(d)` independent of `i`
  (`Papers.arxiv_2110_12366.dlmCFlow_exists_conjTranspose_mul_limit`), and in `d = 1` the literal
  left quotient also holds (`Papers.arxiv_2110_12366.dlmCFlow_exists_mul_conjTranspose_limit_one`).
  Downstream Theorem 6.9(iii) (`dlmCFlow_asymptotic_state_locking`) and the
  unconditional Proposition 6.8 + Theorem 6.9 corollary
  (`exists_betaStar_dlmCFlow_state_locking`) rely only on Theorem 6.9(i) and are
  proved in full.

### 4. Additional Derivation and Typographical Notes

- **Inequality `(D-17-5)` (`main.tex:1622–1630`)**: Multiplying `(D-17-4)` by `\beta` gives the
  heterogeneous perturbation term `+ 4 \beta h \mathcal{D}(\mathcal{H})`, whereas `main.tex:1626`
  drops the factor `\beta` (writing `4 h \mathcal{D}(\mathcal{H})`) and `main.tex:1629` writes
  `\frac{3}{2} \cdot \frac{\mathcal{D}(\mathcal{H})}{\kappa}` in place of
  `\frac{4}{6} h \mathcal{D}(\mathcal{H}) = \frac{2}{3} h \mathcal{D}(\mathcal{H})`. The sharp
  estimate is formalized in `Papers.arxiv_2110_12366.relPosDist_strangMid_dlmCStep_sq_le_sharp`
  and `Papers.arxiv_2110_12366.relPosDist_strangMid_dlmCStep_sq_le_sharp_factor`; moreover, for
  `0 < \kappa`, `0 \le h`, and `\beta = \kappa h \le 1/2` (where `4\beta^2 \le 9\beta`), the
  printed `3/2` coefficient in `main.tex:1629` is also valid and proved in
  `Papers.arxiv_2110_12366.relPosDist_strangMid_dlmCStep_sq_le_printed`.
- **Lemma 5.2 (`main.tex:829–835`)**: In `arXiv:2110.12366v3`, the statement of
  Lemma 5.2 omits the hypothesis `k \ge 2` while retaining the immediately following `k = 1`
  Remark 5.3 (`|\mathrm{tr}(A)| \le \sqrt{d} \lVert A \rVert_{\mathrm{F}}`, `main.tex:858–861`) and the
  two-matrix proof (`k \ge 2`). In `MatrixNorms.lean`, `frobNorm_finProd_le` is proved for all
  `k \ge 1`, `norm_trace_finProd_le` for all `k \ge 2`, `norm_trace_le_sqrt_mul_frobNorm` for
  `k = 1`, and `norm_trace_one_not_le_frobNorm` witnesses that `I_2` violates `|\mathrm{tr}(A)| \le \lVert A \rVert_{\mathrm{F}}` at `k = 1, d = 2`.
- **Removable-singularity value `M(0)` (`main.tex:1334`)**: Line 1334 writes `M(0) = 2` after
  defining `M(\beta) = \frac{1}{6}(6 - 2e^{2\beta} - \frac{e^{4\beta}-1}{2\beta})`, whereas
  `\lim_{\beta \to 0} M(\beta) = \frac{1}{6}(6 - 2 - 2) = \frac{1}{3}` (`2` is the value of
  `\Lambda(0)` on `main.tex:1129–1132`). Formalized via `Papers.arxiv_2110_12366.mFn_zero`
  (`mFn 0 = 1 / 3`) and `Papers.arxiv_2110_12366.continuous_mFn`.
- **Minor cross-reference and proof typos**: `main.tex:914` labels item `(ii)` of Lemma 5.5
  as `(iii)`; `main.tex:1358, 1370` refer to `(i)` of Theorem 6.4
  as `(a)`; `main.tex:606` writes `\rho^\infty, A_i^\infty, B_{ij}^\infty \in (0, 1)` where `(0, 1]`
  holds since the limits equal `1`; and `main.tex:491` writes `\mathbb{S}^d` in prose for
  `\mathbb{S}^{d-1}`. None of these affect the theorem statements.

---

## Module Architecture

| Module | Summary |
| :--- | :--- |
| `Papers/arxiv_2110_12366.lean` | Root umbrella re-exporting all 20 paper modules |
| `Defs.lean` | Matrix Frobenius/`L²` norms, ensemble diameters/balls, relative-position metric, continuous Lohe matrix ODEs, Definition 2.2 |
| `DiscreteModels.lean` | Continuous/discrete Lohe sphere models, discrete Lohe matrix models A/B/C and homogeneous DLM, `lambdaFn`/`mFn` |
| `MatrixNorms.lean` | Lemmas 5.1–5.2, Remark 5.3, Lemmas 5.4–5.5, coupling difference bounds, Lemma 6.1 (`‖e^{iA} - e^{iB}‖_F ≤ ‖A - B‖_F`), Cauchy product series `(D-8)`/`(D-13)` |
| `Thresholds.lean` | Power series, strict monotonicity, roots `betaZero` (`β₀`) and `betaOne` (`β₁`), depressed cubic roots `α₁, α₂, α₃` |
| `DiscreteSphere.lean` | Sec 3: Euler-projection sphere invariance, `S¹` arctangent Kuramoto reduction `(C-5)`, Lemma 3.1, Theorem 3.2 + witness |
| `ContinuousFlowProperties.lean` | Proposition 2.1 (`(i)`–`(iii)`), unitary group invariance, right-translation, free-flow splitting, sphere rotating frame |
| `GradientFlow.lean` | Propositions 2.5(i) and 2.8(i): Riemannian gradient-flow form and energy dissipation on `U(d)^N` and `(S^{d-1})^N` |
| `PauliReduction.lean` | Sec 2.2: `d = 2` Pauli reduction `(2.8)`, `pauliSkewOmega` equivalence, literal-matrix counterexample |
| `HomogeneousMatrix.lean` | Sec 4.2 `d = 1` Kuramoto reduction `(D-2-3)`–`(D-2-4)`, Lemmas 5.6–5.7, Theorem 5.8 + Models A/B/C zero-`H` aggregation |
| `OrbitalStability.lean` | Sec 6.1.2 & 6.2: Cauchy-product relative-position series `(D-12-1-3)`, lower bound `(D-13-1)`, Lemma 6.3, contraction `(D-14-1)` |
| `HeterogeneousModelC.lean` | Sec 6.2: Strang-splitting auxiliary state `(D-16-0)`–`(D-16-2)`, diameter bounds `(D-16-3)`–`(D-16-8)`, Proposition 6.8 |
| `SemialgebraicSphereFlow.lean` | Proposition 2.8(ii): abstract semialgebraic KL flow theorem and convergence of `e^{-tΩ} x_i(t)` on `(S^{d-1})^N` |
| `SemialgebraicMatrixFlow.lean` | Proposition 2.5(ii): convergence of `e^{iHt} U_i(t)` on `U(d)^N` for arbitrary initial data |
| `ContinuousSphere.lean` | Proposition 2.6 (`(i)`–`(ii)`), Remark 2.7(1)–(2), and concrete `d = 2, N = 2` analytic non-vacuity witness |
| `ContinuousLohe.lean` | Proposition 2.3 (`(i)`–`(ii)`), `sInf` first-exit barrier, finite-time entry, and stationary `d = 2, N = 2` witness |
| `DiscretizationContext.lean` | Sec 2.1 `(2.6)` continuous `d = 1` Kuramoto reduction; Sec 4.1 geodesics, Euler, Lie–Trotter product formula & `O(h²)`, Strang `O(\|h\|³)` |
| `DiscreteTruncation.lean` | Uniform `O(h²)` local truncation error, Frobenius Lipschitz bound, finite-time `O(h)` Grönwall estimate for Model B |
| `HeterogeneousModelCLocking.lean` | Sec 6.2: `(D-17-1)`–`(D-17-5)` (sharp & printed), Theorem 6.9 (`(i)`, repaired `(ii)`, `(iii)`), Proposition 6.8 locking corollary, `d = 2` witness & left-quotient disproof |
| `HeterogeneousModelB.lean` | Sec 6.1.1–6.1.2: Proposition 6.2 (`(i)`–`(iii)`), Theorem 6.4 (`(i)`, repaired `(ii)`), Remark 6.5 (`β = 0.1`), left-quotient disproof |
| `HeterogeneousModelBLocking.lean` | Sec 6.1.3: Theorem 6.6 (`(i)` exponential state-locking, `(ii)` uniform-in-time `O(h)` convergence `(D-15)`), `d = 2` witness |

---

## Source Correspondence

*(Note: In `arXiv:2110.12366v3`, theorem-like environments share a single counter within each
section. The rendered `v3` theorem numbers are used below.)*

| Source Item (`main.tex`) | Primary Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 2.2 | `IsLockedState`, `ExhibitsAsymptoticStateLocking`, `ExhibitsDiscreteStateLocking` | `Defs.lean` |
| Proposition 2.1 | `IsContinuousLoheRightInvSol.mul_conjTranspose_eq`, `IsContinuousLoheMatrixSol.mem_unitaryGroup`, `.mul_unitary`, `isContinuousLoheMatrixSol_exp_I_smul_mul` | `ContinuousFlowProperties.lean` |
| Proposition 2.3 | `prop22_homog_diam_tendsto_zero`, `prop22_heterog_state_locking`, `exists_continuousLohe_prop22_witness` | `ContinuousLohe.lean` |
| Proposition 2.5 | `matrixRhs_eq_neg_unitaryTangentProj_grad`, `matrixGradientFlow_dissipation`, `tendsto_exp_I_smul_continuousLoheMatrixSol` | `GradientFlow.lean`, `SemialgebraicMatrixFlow.lean` |
| Continuous `d = 1` reduction `(2.6)` | `IsContinuousKuramotoSol.toLoheMatrixSol`, `isContinuousKuramotoSol_of_unitPhaseMatrix` | `DiscretizationContext.lean` |
| `d = 2` Pauli reduction `(2.8)` | `isContinuousLoheMatrixSol_pauliUnitary`, `isContinuousPauliLoheSol_of_pauliUnitary`, `isContinuousLoheMatrixSol_pauliUnitary_iff`, `isContinuousPauliLoheSol_zero_iff`, `pauliSkewOmegaLiteral_not_reduction` | `PauliReduction.lean` |
| Proposition 2.6 & Remark 2.7 | `tendsto_sphereOrderParam_one_of_pos_minMeanInner`, `tendsto_sphereDiam_zero_of_pos_minMeanInner`, `tendsto_sphereMinInner_one_of_pos`, `sphereMinInner_le_sphereMinMeanInner` | `ContinuousSphere.lean` |
| Proposition 2.8 | `sphereRhs_eq_neg_sphereTangentProj_grad`, `sphereGradientFlow_dissipation`, `tendsto_exp_neg_smul_continuousLoheSphereSol` | `GradientFlow.lean`, `SemialgebraicSphereFlow.lean` |
| Sec 3 sphere invariance & `(C-5)` | `norm_discreteSphereStep_eq_one`, `discreteSphereStep_circlePoint` | `DiscreteSphere.lean` |
| Lemma 3.1 & Theorem 3.2 | `homogDiscreteSphereFlow_inner_mono`, `_mean_inner_mono`, `_orderParam_mono`, `tendsto_sphereDiam_homogDiscreteSphereFlow` | `DiscreteSphere.lean` |
| Sec 4.1 geodesics & splitting errors | `forwardEulerStep_eq_euclidExp`, `constMatrixODE_eq_exp`, `frobNorm_exp_add_sub_lieTrotter_le`, `frobNorm_exp_add_sub_strang_le`, `tendsto_lieTrotter_pow_exp` | `DiscretizationContext.lean` |
| Sec 4.2 Models A/B/C & `d = 1` `(D-2-4)` | `dlmAStep`, `dlmBStep`, `dlmCStep`, `dlmAFlow_unitPhaseMatrix` | `DiscreteModels.lean`, `HomogeneousMatrix.lean` |
| Lemmas 5.1–5.2, Remark 5.3, Lemmas 5.4–5.5 | `frobNorm_mul_unitary`, `frobNorm_finProd_le`, `norm_trace_finProd_le`, `norm_trace_le_sqrt_mul_frobNorm`, `norm_trace_one_not_le_frobNorm`, `frobNorm_finProd_sub_le`, `frobNorm_skewCoupling_*` | `MatrixNorms.lean` |
| Lemmas 5.6–5.7 | `homogTermA_one_ge_opNorm`, `homogTermA_one_ge_ensembleDiam`, `abs_homogTermA_le` | `HomogeneousMatrix.lean` |
| Theorem 5.8 & Remark 5.9 | `homogDlmFlow_complete_aggregation`, `dlmAFlow_zero_complete_aggregation`, `dlmBFlow_zero_complete_aggregation`, `dlmCFlow_zero_complete_aggregation` | `HomogeneousMatrix.lean` |
| Lemma 6.1 | `frobNorm_exp_neg_I_smul_sub_le` | `MatrixNorms.lean` |
| Proposition 6.2 | `dlmBFlow_mem_ensembleBall_alpha2`, `dlmBFlow_eventually_mem_ensembleBall`, `dlmBFlow_mem_closedEnsembleBall_alpha1` | `HeterogeneousModelB.lean` |
| Lemma 6.3 & `(D-14-1)` | `abs_couplingTermT_le`, `relPosDist_dlmBStep_sq_le` | `OrbitalStability.lean` |
| Theorem 6.4 & `β = 0.1` Remark 6.5 | `dlmBFlow_relPosDist_le`, `dlmBFlow_exists_conjTranspose_mul_limit`, `dlmBFlow_literal_leftQuotient_false`, `remark_beta_one_tenth_threshold` | `HeterogeneousModelB.lean` |
| Theorem 6.6 (`(D-15)`) | `dlmBFlow_asymptotic_state_locking`, `dlmBFlow_uniform_in_time_convergence`, `exists_dlmBFlow_thm62_witness` | `HeterogeneousModelBLocking.lean` |
| Proposition 6.8 | `exists_betaStar_dlmCFlow_strangMid_invariant_ball` | `HeterogeneousModelC.lean` |
| `(D-17-5)` & Theorem 6.9 | `relPosDist_strangMid_dlmCStep_sq_le_sharp_factor`, `relPosDist_strangMid_dlmCStep_sq_le_printed`, `dlmCFlow_relPosDist_le`, `dlmCFlow_exists_conjTranspose_mul_limit`, `dlmCFlow_asymptotic_state_locking`, `dlmCFlow_literal_leftQuotient_false` | `HeterogeneousModelCLocking.lean` |

---

## Verification

Run scoped build, linter, module-system, and axiom checks from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2110_12366
lake exe axioms --module Papers.arxiv_2110_12366
```
