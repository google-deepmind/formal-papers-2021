# Achieving Small Test Error in Mildly Overparameterized Neural Networks (`arXiv:2104.11895v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Shiyu Liang, Ruoyu Sun, and R. Srikant, *Achieving Small Test Error in Mildly Overparameterized Neural Networks* (`arXiv:2104.11895v1`).

## Formalization Notes

The notes below record the statement discrepancies observed between the compiled LaTeX source (`text.tex`, `arXiv:2104.11895v1`: Shiyu Liang, Ruoyu Sun, and R. Srikant, *Achieving Small Test Error in Mildly Overparameterized Neural Networks*) and the verified statements formalized in Lean 4. Every discrepancy below is witnessed by one or more concrete counterexamples proved under standard Lean axioms in [`ErrataCounterexamples.lean`](Papers/arxiv_2104_11895/ErrataCounterexamples.lean) on canonical Euclidean and measure carriers, together with an amended theorem proved in full.

---

### 1. Generalization Bounds `thm::other-gen` and `thm::single-gen` (`text.tex:538-547, 578-589, 1038, 1040`)

1. **Omitted i.i.d. sampling assumption (`text.tex:578-589`)**: The statement of Theorem `thm::other-gen` assumes only Assumption `assumption::loss-1` and the deterministic dataset condition `assumption::dataset-1` (which `text.tex:500-509` explicitly contrasts with `assumption::data-distribution` by noting that `assumption::dataset-1` does not require independent samples from $P_{X \times Y}$). Without i.i.d. sampling from $P$, a deterministic dataset can satisfy all hypotheses of `thm::other-gen` with a balanced stationary point of zero gradient and dual correlation $C = 1$, while achieving test error `1` under a valid `DataDistributionAssumptions` distribution $P$.
   - **Counterexample**: `Papers.arxiv_2104_11895.counterexample_other_gen_missing_iid`
2. **Entropy threshold `(C + 2E) / (γ n) ≤ exp(-1)` (`text.tex:1038`)**: In the proof of `thm::other-gen`, the step at `text.tex:1038` assumes `(C + 2E) / (γ n) ≤ exp(-1)` so that $-x \ln x$ is monotone increasing. For general `(C, E, γ, n)` satisfying `assumption::dataset-1` and `dualCorr ≤ C` (e.g., `C = 1, E = 0, γ = 1, n = 2`), both the empirical derivative average and `(C + 2E)/(γ n)` equal `1 / 2 > exp(-1)`.
   - **Counterexample**: `Papers.arxiv_2104_11895.counterexample_other_gen_threshold_l1038`
3. **Logarithm monotonicity when `C + 2E < γ` (`text.tex:1040`)**: The inequality `((C + 2E)/(γ n)) ln(γ n / (C + 2E)) ≤ ((C + 2E) ln n) / (γ n)` asserted at `text.tex:1040` reverses whenever `C + 2E < γ` (e.g., `C = 1/2, E = 0, γ = 1, n = 4`, where `(1/8) ln 8 > (1/8) ln 4`). The proof at `text.tex:1040` also prints `2e` in place of `2E`, and `text.tex:587` omits the `1 / a` factor from `text.tex:1045` (`deriv ℓ z ≤ exp(a z)`).
   - **Counterexample**: `Papers.arxiv_2104_11895.counterexample_other_gen_log_monotonicity_l1040`

**Resolution (`Generalization.lean`)**:
- Using unconditional concavity of $z \mapsto -z \ln z$ (`sum_mul_log_inv_le`) avoids both `text.tex:1038` and `text.tex:1040` via $\sum_i p_i \ln(1/p_i) \le B \ln n + e^{-1}$ for $B = (C + 2E)/\gamma$.
- `other_gen_fixed` proves the fixed-norm PAC bound under i.i.d. sampling from $P$, and `other_gen_uniform` eliminates any fixed radius parameter `R_a = ‖a*‖₂` via dyadic peeling over radii $2^k$ (similarly `single_gen_repaired` and `single_gen_of_dataDistribution` for `thm::single-gen`).

---

### 2. Step Size in `lemma::gradient-descent` and `algo::main` (`text.tex:617, 735, 1562-1573, 1604, 1625, 2125-2127`)

- The statement of Lemma `lemma::gradient-descent` (`text.tex:1562-1573`) and Line 9 of Algorithm `algo::main` (`text.tex:617`) choose step size
  $$\eta_k = \frac{1}{72 \max(L_n(\bm{\Theta}(k, 0)), 2n)}.$$
- However, the energy bound `text.tex:1619` only gives $\frac{\sqrt{n}\|\bm{a}\|_2^2}{2} \le L_n$, so $n^2 \|\bm{a}\|_2^4 \le 4 n L_n^2$ rather than $4 L_n^2$ (`text.tex:1625`, missing a factor of $n$ inside the radical and hence $\sqrt{n}$ on $L_n$). In addition, the sign-preservation bound `text.tex:1604` bounds $2\eta\lambda_j$ by $2\eta n$, which fails unless $\lambda_0 \le 2n$ (whereas `algo::main` only assumes $\lambda_0 \ge \sqrt{n}$).
- **Counterexamples**:
  - `Papers.arxiv_2104_11895.counterexample_gd_n1_all_parts`: at `n = 1, m = 1, λ₀ = 1000, a₀ = ![1/100]`, `η_paper = 1/144` simultaneously violates all three conclusions (1)–(3) of `lemma::gradient-descent` (sign flips, step exceeds `|a₀|/2`, objective increases, and minimum squared gradient norm exceeds `144 L₀ max(L₀, 2n)`).
  - `Papers.arxiv_2104_11895.counterexample_gd_separable_missing_sqrt_n`: even on a 100% separable dataset (`E = 0, γ = 1`) with `λ₀ = √n ≤ 2n` (`n = 160000, m = 160001`), parts (2) and (3) fail under `η_paper` because of the missing `√n` factor on `L_n`.

**Resolution (`GradientDescent.lean`, `Algorithm.lean`, `AlgorithmConvergence.lean`)**:
- `gradient_descent_repaired` proves parts (1)–(3) with $\eta = \frac{1}{72 \max(\sqrt{n}\, L_n(\bm{a}_0; \bm{u}, \bm{\lambda}), 2n, \lambda_0)}$.
- `algo_gd_steps_bound`, `thm_algo_repaired`, and `cor_1_repaired` propagate this exact `max(√n K, λ₀)` dependence (`O(n^{3/2} K^5 / λ₀²)` total gradient-descent steps whenever `λ₀ ≤ √n K`, including all `λ₀ ≤ K` and `λ₀ = √n ln n` since `K ≥ 2n`, or `O(K^4 n / λ₀)` when `λ₀ ≥ √n K`).

---

### 3. Nonnegative Exhaustive Search Grid `𝒜_s` (`text.tex:726, 1657`)

- Appendix G (`text.tex:1657`) and Section 4 (`text.tex:726`) define the exhaustive-search candidate set
  $$\mathcal{A}_s = \left\{\bm{u} \in \mathbb{B}^d : \bm{u}(k) = 0 \text{ for } k \notin I_s \text{ and } \bm{u}(k) \in \bigcup_{h=0}^{\lceil \lambda_0 \rceil} \left\{\frac{h \lambda_0}{n}\right\} \text{ for } k \in I_s\right\},$$
  whose coordinates are all nonnegative. When maximizing inputs lie in negative orthants (for instance, `x_i = -e₀, y_i = 1`), every `u ∈ 𝒜_s` achieves `dualCorr = 0` while `dualCorr (-e₀) = 9/2 > λ₀ = 3`. For general `(r, λ₀)`, achieving Euclidean approximation error `λ₀ / n` over an `r`-coordinate support also requires coordinate step size at most `λ₀ / (n √r)` spanning `[-1, 1]`.
- **Counterexample**: `Papers.arxiv_2104_11895.counterexample_paper_grid_nonneg`

**Resolution (`Perturbation.lean`, `AlgorithmConvergence.lean`)**:
- `approxUnitBallGrid` replaces `𝒜_s` by the symmetric signed grid with coordinates `g / K` for `g ∈ [-K, K]` and `K = max 1 ⌈n √r / λ₀⌉` on the active support of `φ_s`, intersected with `‖u‖ ≤ 1`.
- `card_approxUnitBallGrid_le` bounds cardinality by `(2K + 1)^r` (`O((nr)^{r/2} / λ₀^r)`), and `approxDualMaximizer_spec` proves unit-norm output and additive error at most `λ₀` in `cor_1_repaired`.

---

### 4. Spherical Band Concentration `claim::concen-3` (`text.tex:2198-2203, 2359-2361`)

- Assumption `assumption::data-distribution` (`text.tex:488`) and Assumption `assump::telgarsky` (`text.tex:757`) only require `‖X‖₂ ≤ 1`. However, if `x_i = 0`, then `|⟪ω_j, x_i⟫| = 0 < r` for every `ω_j ∈ S^{d-1}`, so `(2r/M) ∑_j 1_{|⟪ω_j, x_i⟫| < r} = 4r` deterministically, making the event in `claim::concen-3` empty (`P = 0`) whenever `4 r (r d + t) < 1` (e.g., `r = 1/4, t = 1/8, d = 2, M = 16`).
- Additionally, the proof step `text.tex:2360-2361` treats `|⟪ω_N, x_i⟫|` and `‖ω_N‖₂` as independent when conditioning on `‖ω_N‖₂² = t²`.
- **Counterexample**: `Papers.arxiv_2104_11895.counterexample_claim_concen_3_zero_input`

**Resolution (`SphereBand.lean`)**:
- `sphere_abs_inner_lt_prob_le` proves `P(|⟪ω, x⟫| < r) ≤ r d` rigorously assuming `‖x‖₂ = 1` (and `d ≥ 1`) via exact Gaussian orthogonal decomposition `g = z₀ x + g_⊥` into independent scalar normal `z₀` and orthogonal Gaussian `g_⊥`.
- `claim_concen_3_repaired` proves the uniform `β ∈ [0, 1]^n` concentration inequality with `2n exp(-4 M t²)` under `∀ i, ‖x i‖ = 1`.

---

### 5. Telgarsky Margin Concentration `claim::concen-2`, `lemma::algo-performance`, and Corollary `cor::2` (`text.tex:777-797, 2191-2196, 2253`)

1. **`claim::concen-2` fails for general `β ∈ [0, 1]^n` when `ε > 0` (`text.tex:2191-2196`)**: Placing weight `β_{i₀} = 1` on a single outlier `(e₀, -1)` (and `0` elsewhere) makes the LHS of `claim::concen-2` nonpositive while `r (γ - 4 ε₀) ∑ β_i > 0` whenever `ε₀ < γ / 4`. Under `outlierDataDist` (`(15/16) δ_{(e₀, 1)} + (1/16) δ_{(e₀, -1)}`, which satisfies `TelgarskyAssumptions` with `ε = 1/16, γ = 1/2`), if both `(e₀, 1)` and `(e₀, -1)` occur in the sample, no choice of `vbar` avoids failure for some `β ∈ [0, 1]^n`. The proof also requires `γ ≤ 1` when replacing good-point indicators by `γ / 2` and requires two-sided Hoeffding `M ≥ 4 ln(4n/δ) / γ²` (`2 exp(-M γ² / 4)`) rather than `ln(4n/δ) / γ²`.
   - **Counterexamples**: `Papers.arxiv_2104_11895.outlierDataDist`, `Papers.arxiv_2104_11895.telgarskyAssumptions_outlierDataDist`, `Papers.arxiv_2104_11895.counterexample_claim_concen_2_outlier_beta`
2. **Cancellation in `lemma::algo-performance` and `cor::2` (`text.tex:777-784, 787-797, 2253`)**: Deducing a uniform multiplicative bound via `∑ β_i` (`text.tex:2253`) fails when an outlier pair `(e₀, 1)` and `(e₀, -1)` occurs with `β_i = 1` on both points: `∑ β_i = 2`, yet `∑ y_i β_i (w^⊤ x_i)_+ = 0` identically for every `w ∈ ℝ²`. Under `cancelDataDist` (`(15/16) δ_{(e₁, 1)} + (1/32) δ_{(e₀, 1)} + (1/32) δ_{(e₀, -1)}`, satisfying `TelgarskyAssumptions`), this occurs with positive probability as `n` grows. Additionally, the `M` lower bound in `lemma::algo-performance` (`text.tex:778`) needs the Hoeffding constants `4` and `16` (`4 ln(12n/δ)/γ²` and `16 ln(6n/δ)/(r² γ²)`), and the inner product inside `max_{‖u‖≤1}` at `text.tex:780` is `(|⟪u, x_i⟫|)` or `(⟪u, x_i⟫)_+` rather than unrectified `⟪u, x_i⟫`.
   - **Counterexamples**: `Papers.arxiv_2104_11895.cancelDataDist`, `Papers.arxiv_2104_11895.telgarskyAssumptions_cancelDataDist`, `Papers.arxiv_2104_11895.counterexample_algo_performance_cancellation`

**Resolution (`RandomFeatures.lean`, `FastOptimization.lean`, `FastAlgorithm.lean`)**:
- `claim_concen_2_repaired` proves the uniform `β = 1_n` bound `r (γ / 2 - 3 ε₀) n` (plus arbitrary `β` supported on good points).
- `algo_opt_performance_repaired` proves the uniform-weight (`β = 1_n`) `lemma::algo-performance` lower bound under `‖X‖₂ = 1` a.s.
- For general `β ∈ [0, 1]^n` needed inside `cor::2` (`β_i = ℓ'(-y_i f(x_i; θ*))`), `algo_opt_performance_zero_eps` (`ε = 0`) and `algo_opt_performance_slack` (`ε ≥ 0`) prove the uniform additive-slack bound
  $$\frac{r \gamma}{17} \sum_{i=1}^n \beta_i \le \frac{24}{17} r E_{\mathrm{tel}} + \max_{j \in [2M]} \left|\sum_{i=1}^n y_i \beta_i ((\bm{v}^*_j)^\top x_i)_+\right|, \qquad E_{\mathrm{tel}} = \min\!\left(n,\, n\varepsilon + \sqrt{\frac{n \ln(12/\delta)}{2}}\right),$$
  from which `cor_2_zero_eps` (`ε = 0`, `O(log n / (r γ √n) + √(log(1/δ) / n))`), `cor_2_repaired`, and `cor_2_log_repaired` (`O(ε / γ + log n / (r γ √n) + √(log(1/δ) / n) / γ)`) derive the repaired generalization error bounds and polynomial runtime under `TelgarskyAssumptions`, `‖X‖₂ = 1` a.s., `r < γ / (16 d)`, and `λ₀ = √n ln n` (requiring only `n ≥ 3`).

---

### 6. Perturbation Unit Vector at `S = 0` and Outer Loop Indexing (`text.tex:603, 607, 657, 1366-1367, 2024`)

1. **Zero sign in `lemma::perturbation` (`text.tex:1366-1367`)**: Defining `ũ_{j₀} = sgn(S) v` with `sgn(0) = 0` sets `ũ_{j₀} = 0` whenever the dual correlation sum `S` vanishes, violating the unit-norm invariant `‖ũ_{j₀}‖ = 1` required across outer iterations.
   - **Counterexample**: `Papers.arxiv_2104_11895.counterexample_perturbation_zero_sgn`
   - **Resolution (`Perturbation.lean`)**: `perturbationSign S := if 0 ≤ S then 1 else -1` preserves `‖ũ_{j₀}‖ = 1` for all `S` and agrees with `sgn S` whenever `S ≠ 0` (including inside `algo::perturb`, where `|S| > 5 λ₀ > 0`).
2. **Outer budget `K` allowing `K + 1` regularizer decrements (`text.tex:603, 607, 614, 2024`)**: Setting `K = max{⌈L_n(θ(0); λ(0)), 2n⌉}` and looping `while k ≤ L_n(θ(0); λ(0))` permits `k₀ = K` whenever `L_init = 2n = K` is an integer, executing `K + 1` regularizer decrements of `λ₀ / (2K)` and dropping `λ` to `λ₀/2 - λ₀/(2K) < λ₀/2`.
   - **Counterexample**: `Papers.arxiv_2104_11895.counterexample_algo_coeff_k_plus_one_updates`
   - **Resolution (`Algorithm.lean`)**: `algoOuterBudget` defines `K = max (⌊L_init⌋₊ + 1) (2 * n)`, guaranteeing `L_init < K`, `k₀ < K`, and `λ(k) ∈ [λ₀/2, λ₀]^m` for all `0 ≤ k ≤ k₀` (`claim_algo_1`). In addition, `algo::perturb` (`text.tex:657`) preserves the post-GD weights `a_mid r` and `u_r(k)` for `r ≠ j₀` rather than pre-GD `a_r(k)` for `r ≠ s`.

## Source & Attribution

- **Title**: *Achieving Small Test Error in Mildly Overparameterized Neural Networks*
- **Author(s)**: Shiyu Liang, Ruoyu Sun, R. Srikant
- **Copyright**: Copyright © 2021 Shiyu Liang, Ruoyu Sun, R. Srikant (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.11895 (`arXiv:2104.11895v1`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Verification status**: All 14 modules in [`Papers/arxiv_2104_11895/`](Papers/arxiv_2104_11895/) compile with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems and zero open-conjecture axioms.
- **Canonical carriers**: Inputs and weights live on `EuclideanSpace ℝ (Fin d)` and `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` equipped with `TauCeti.Probability.uniformSphereMeasure`, variational coercivity uses `VariationalAnalysis.IsCoercive`, and Rademacher symmetrization/generalization uses `PaperLib.Probability.EmpiricalProcess.{Basic,Symmetrization,Generalization}`.
- **Amended statements and counterexamples**: Six statement discrepancies in `arXiv:2104.11895v1` (missing i.i.d. sampling and reversed/threshold entropy inequalities in `thm::other-gen`; missing `√n · L_n` and `λ₀` in `lemma::gradient-descent`; nonnegative exhaustive-search grid `𝒜_s`; `‖x_i‖₂ = 1` requirement in `claim::concen-3`; outlier/cancellation counterexamples and Hoeffding exponents in `claim::concen-2`, `lemma::algo-performance`, and `cor::2`; and `S = 0` sign and `K + 1` outer loop index bounds in `lemma::perturbation` and `algo::main`) are proved not holding as written by concrete counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2104_11895/ErrataCounterexamples.lean) and proved in amended form across the main modules. See `## Formalization Notes` for exact citations and resolutions.
- **Tacit conventions made explicit**: In [`Defs.lean`](Papers/arxiv_2104_11895/Defs.lean), `LossAssumptions` faithfully encodes twice differentiability (`Differentiable ℝ ℓ` and `Differentiable ℝ (deriv ℓ)`) and explicitly records the standing properties `0 ≤ ℓ z` and `0 < deriv ℓ 0` used throughout the paper's proofs (`text.tex:528, 570, 1009, 1078, 1254, 1619, 1990`), `DatasetAssumptions` / `DataDistributionAssumptions` / `TelgarskyAssumptions` record `γ ∈ (0, 1]`, and theorems explicitly carry `0 < n`, `NeZero d`, or `0 < δ ≤ 1` where divisions or logarithms appear.
- **Compiled TeX scope**: Correspondence follows `text.tex` up to `\end{document}` (`text.tex:2384`), ignoring commented figure stubs (`text.tex:151-166`) and `\iffalse ... \fi` draft blocks (`text.tex:801-938, 1665-1927, 1935-1976, 2041-2055, 2137-2152`). The paper contains zero compiled figures.

## Module Map

| Module | Summary |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2104_11895/Defs.lean) | ReLU, Hadamard masks (`fnnMasks`, `cnnMasks`), `NetParams`, `reluNet`, regularized empirical loss, `teacherClass`, assumptions, and non-vacuity witnesses (`scaledLogisticLoss`, `datasetAssumptions_nontrivial_witness`) |
| [`Memorization.lean`](Papers/arxiv_2104_11895/Memorization.lean) | Dual-correlation loss-derivative bound and Theorem `thm::other-memo` |
| [`Landscape.lean`](Papers/arxiv_2104_11895/Landscape.lean) | Lemma `lemma::single-1` parts (1)–(4), Haar-null exception set `𝒞`, coercivity and Theorem `thm::single` |
| [`Generalization.lean`](Papers/arxiv_2104_11895/Generalization.lean) | Unconditional entropy bound, Rademacher contraction on `ℱ_c`, dyadic peeling, repaired `thm::other-gen` and `thm::single-gen` |
| [`GradientDescent.lean`](Papers/arxiv_2104_11895/GradientDescent.lean) | Exact differentiability of `balancedEmpiricalLoss`, Appendix C locally Lipschitz gradient, and repaired `lemma::gradient-descent` |
| [`AlgoCoeff.lean`](Papers/arxiv_2104_11895/AlgoCoeff.lean) | Orthogonal-complement subspace construction solving Appendix E `problem::1`–`problem::3` and `algo::coeff` |
| [`Perturbation.lean`](Papers/arxiv_2104_11895/Perturbation.lean) | `dualCorr`, `perturbationSign`, Appendix D `lemma::perturbation`, and repaired signed exhaustive-search grid `approxUnitBallGrid` / `approxDualMaximizer` |
| [`Algorithm.lean`](Papers/arxiv_2104_11895/Algorithm.lean) | Outer budget `algoOuterBudget`, `algo::main` / `algo::perturb` trajectory, `claim::algo::1`, `claim::algo::2`, and inner GD step-count bounds |
| [`AlgorithmConvergence.lean`](Papers/arxiv_2104_11895/AlgorithmConvergence.lean) | Sample- and distribution-level repaired `thm::algo` and `cor::1` |
| [`RandomFeatures.lean`](Papers/arxiv_2104_11895/RandomFeatures.lean) | Antisymmetric random-feature initialization `claim::concen::1` and repaired `claim::concen-2` |
| [`SphereBand.lean`](Papers/arxiv_2104_11895/SphereBand.lean) | Exact Gaussian orthogonal decomposition bound `P(\|⟪ω, x⟫\| < r) ≤ r d` and repaired `claim::concen-3` |
| [`FastOptimization.lean`](Papers/arxiv_2104_11895/FastOptimization.lean) | Deterministic ReLU perturbation lower bound, normalized `fastOptDirection`, and repaired uniform-weight `lemma::algo-performance` |
| [`FastAlgorithm.lean`](Papers/arxiv_2104_11895/FastAlgorithm.lean) | Unit-normalized `fastOptSolver` (`algo::opt`), additive-slack / zero-noise `lemma::algo-performance`, and repaired `cor::2` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2104_11895/ErrataCounterexamples.lean) | Formal counterexamples on canonical carriers for all six discrepancy groups in `## Formalization Notes` |

## Source Correspondence

| Compiled Source Item (`text.tex:line`) | Lean Declaration(s) (`Papers.arxiv_2104_11895.*`) | Status |
|:--- |:--- |:--- |
| Section 2 network, masks, loss, errors (`L433-462, 518-520`) | `maskProd`, `IsPeriodicMaskSeries`, `fnnMasks`, `cnnMasks`, `NetParams`, `reluNet`, `empiricalLoss`, `balancedEmpiricalLoss`, `trainingError`, `testError` | Faithful |
| `assumption::loss-1` (`L469-471`) | `LossAssumptions`, `scaledLogisticLoss`, `lossAssumptions_scaledLogisticLoss` | Faithful |
| Eq. `H def` (`L475-477`) | `teacherClass`, `abs_le_one_of_mem_teacherClass` | Faithful |
| `assumption::dataset-1` (`L480-483`) | `DatasetAssumptions`, `datasetAssumptions_nontrivial_witness` | Faithful |
| `assumption::data-distribution` (`L487-491`) | `DataDistributionAssumptions` | Faithful |
| `thm::single` (`L524-530, 1249-1283`) | `empiricalLoss_isCoercive`, `localMin_dual_bound`, `localMin_memorization` | Generalizes (`λ₀ > 0`) |
| `thm::single-gen` (`L538-547, 1288-1305`) | `single_gen_repaired`, `single_gen_of_dataDistribution` | Repaired (see `## Formalization Notes` §1) |
| `thm::other-memo` (`L567-571, 955-1011`) | `lossDerivSum_le_of_dual_bound`, `memorization_of_dual_bound` | Generalizes |
| `thm::other-gen` (`L578-589, 1014-1084`) | `other_gen_fixed`, `other_gen_uniform`, `counterexample_other_gen_*` | Repaired (see `## Formalization Notes` §1) |
| `algo::main` (`L598-627`) | `algoOuterBudget`, `gdStepSize`, `innerGDStopTime`, `algoStateSeq`, `algoOutput`, `counterexample_algo_coeff_k_plus_one_updates` | Repaired (see `## Formalization Notes` §2, §6) |
| `algo::coeff` & `problem::1`–`problem::3` (`L629-639, 1428-1548`) | `solve_subspace_problem`, `solve_block_problem`, `exists_algoCoeffUpdate`, `algoCoeffUpdate`, `algoCoeffUpdate_spec` | Faithful |
| `algo::perturb` (`L642-661`) | `perturbationSign`, `perturbNeuronA`, `perturbNeuronU`, `algoStateSeq` | Repaired (see `## Formalization Notes` §6) |
| `thm::algo` & `claim::algo::1`–`2` (`L713-718, 1979-2114`) | `claim_algo_1`, `claim_algo_2_base`, `claim_algo_2`, `claim_algo_2_mul`, `thm_algo_sample`, `thm_algo_repaired`, `thm_algo_log_repaired` | Repaired (see `## Formalization Notes` §2, §6) |
| Exhaustive grid `𝒜_s` & `cor::1` (`L723-736, 1654-1662, 2118-2133`) | `approxUnitBallGrid`, `card_approxUnitBallGrid_le`, `approxDualMaximizer_spec`, `algo_gd_steps_bound`, `cor_1_repaired`, `counterexample_paper_grid_nonneg` | Repaired (see `## Formalization Notes` §2, §3) |
| `assump::telgarsky` (`L756-760`) | `TelgarskyAssumptions` | Faithful |
| `algo::opt` (`L763-775`) | `fastOptDirection`, `fastOptUnitDir`, `fastOptSolver`, `norm_fastOptSolver_eq_one` | Faithful |
| `lemma::algo-performance` (`L777-784, 2153-2254`) | `algo_opt_performance_repaired`, `algo_opt_performance_zero_eps`, `algo_opt_performance_slack`, `counterexample_algo_performance_cancellation` | Repaired (see `## Formalization Notes` §4, §5) |
| `cor::2` (`L787-797`) | `fastOptOutput`, `fastOptPolyTermination`, `cor_2_zero_eps`, `cor_2_repaired`, `cor_2_log_repaired` | Repaired (see `## Formalization Notes` §5) |
| `lemma::single-1` (1)–(4) (`L1099-1244`) | `localMin_balanced`, `localMin_subgradient_inclusion`, `localMin_all_active_mem_lipschitz_union`, `exists_null_set_localMin_inactive`, `exists_null_set_localMin_block_inactive` | Faithful |
| App. C local Lipschitz gradient (`L1319-1351`) | `balancedGrad_locally_lipschitz`, `balancedEmpiricalLoss_sub_le_of_local` | Faithful |
| App. D `lemma::perturbation` (`L1362-1424`) | `perturbation_loss_decrease`, `counterexample_perturbation_zero_sgn` | Repaired (see `## Formalization Notes` §6) |
| App. F `lemma::gradient-descent` (1)–(3) (`L1562-1651`) | `gradient_descent_repaired`, `counterexample_gd_n1_all_parts`, `counterexample_gd_separable_missing_sqrt_n` | Repaired (see `## Formalization Notes` §2) |
| App. I `claim::concen::1` (`L2183-2189, 2257-2278`) | `claim_concen_1` | Faithful |
| App. I `claim::concen-2` (`L2191-2196, 2284-2333`) | `claim_concen_2_repaired`, `counterexample_claim_concen_2_outlier_beta` | Repaired (see `## Formalization Notes` §5) |
| App. I `claim::concen-3` (`L2198-2203, 2335-2375`) | `sphere_abs_inner_lt_prob_le`, `claim_concen_3_repaired`, `counterexample_claim_concen_3_zero_input` | Repaired (see `## Formalization Notes` §4) |
