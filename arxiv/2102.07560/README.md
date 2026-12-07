# Bounds for the Extremal Eigenvalues of Gain Laplacian Matrices (`arXiv:2102.07560`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. Rajesh Kannan, Navish Kumar, and Shivaramakrishna Pragada,
*Bounds for the extremal eigenvalues of gain Laplacian matrices*,
*Linear Algebra and its Applications* 624 (2021), 153–176 (`arXiv:2102.07560`, matching
`arXiv:2102.07560v3`; compiled source `Extremal-eig-lap-03-05.tex`).

## Formalization Notes

### Statement and Proof Discrepancies (`arXiv:2102.07560v3`)

Source: M. Rajesh Kannan, Navish Kumar, and Shivaramakrishna Pragada,
*Bounds for the extremal eigenvalues of gain Laplacian matrices*,
`arXiv:2102.07560v3` (`Extremal-eig-lap-03-05.tex`).

Entries 1–9 below document compiled mathematical statements or proof formulas in
`Extremal-eig-lap-03-05.tex` that are accompanied by compiling finite connected-graph
counterexamples in `Papers/arxiv_2102_07560/Errata.lean` or
`Papers/arxiv_2102_07560/ErrataBipartite.lean`, together with the sharp repaired theorems proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Entries 10–11 record two
connectedness/invertibility hypotheses made explicit in the formalization of Corollary 5.3 and
Lemma 5.4.

---

### 1. Theorem 2.2 (`Extremal-eig-lap-03-05.tex` line 155) — Equality Converse

- **Source statement**: After the four degree / average-$2$-degree upper bounds (i)–(iv) on
  $\lambda_n(\Phi)$, line 155 states *"Furthermore, equality holds if and only if
  $\Phi \sim (G, -)$."* (citing N. Reff, *Linear Algebra Appl.* 436 (2012), Corollary 4.5).
- **Discrepancy**: In Reff (2012), switching equivalence $\Phi \sim (G, -)$ characterizes equality
  in $\lambda_n(\Phi) \leq \lambda_n(-)$ (Lemma 5.4 of the paper) for connected graphs, whereas the
  classical signless Laplacian bounds $\lambda_n(-) \leq 2\Delta$, etc., are strict on connected
  non-regular / non-semiregular graphs. Thus $\Phi \sim (G, -)$ is necessary for equality on
  connected graphs, but not sufficient.
- **Counterexample (`Errata.lean`)**: `negOne_path4_maxLapEigenvalue_lt_bounds` on the connected
  $4$-vertex path $(P_4, -)$ (`path4Graph_connected`) shows $\Phi \sim (P_4, -)$ while
  $\lambda_4(P_4, -) < 7/2$, strictly below $2\Delta = 4$,
  $\max_{u \sim v}(d_u + m_u) = 7/2$, $\max_{u \sim v}(d_u + d_v) = 4$, and the weighted bound
  $7/2$.
- **Repaired theorems (`PrelimGraph.lean`)**: Forward necessity on connected graphs is proved in
  `isSwitchingEquiv_negOne_of_eq_two_mul_maxDegree`,
  `isSwitchingEquiv_negOne_of_eq_sup'_degree_add_avgTwoDegree`,
  `isSwitchingEquiv_negOne_of_eq_sup'_degree_add_degree`, and
  `isSwitchingEquiv_negOne_of_eq_sup'_weighted_avgTwoDegree`; the exact biconditional
  $\lambda_n(\Phi) = \lambda_n(-) \iff \Phi \sim (G, -)$ on connected graphs is
  `maxLapEigenvalue_eq_maxLapEigenvalue_negOne_iff` (`LargestEigenvalue.lean`).

### 2. Theorem 2.5 (`Extremal-eig-lap-03-05.tex` lines 179–185) — Open vs. Closed Gershgorin Disks

- **Source statement**: Defines each Gershgorin disk with a strict inequality
  $D_i = \{z \in \mathbb{C} : |z - a_{ii}| < \sum_{j \neq i} |a_{ij}|\}$ and asserts that every
  eigenvalue lies in $\bigcup_i D_i$.
- **Discrepancy**: Eigenvalues can lie on the boundary $|z - a_{ii}| = \sum_{j \neq i} |a_{ij}|$
  of every Gershgorin disk, so closed disks ($\leq$) are required.
- **Counterexample (`Errata.lean`)**: `completeGraph_fin_two_one_eigenvalue_not_strict_gershgorin`
  on the connected graph $(K_2, 1)$ exhibits the nonzero eigenvector $(1, 1)$ of $L(K_2, 1)$ for
  $\lambda = 0$, where $|0 - L_{ii}| = 1 = \sum_{j \neq i} |L_{ij}|$ for every $i \in \{0, 1\}$.
- **Repaired theorems (`PrelimMatrix.lean`)**: `eigenvalue_mem_closedGershgorin` and
  `mem_closedGershgorin_of_mem_spectrum`.

### 3. Lemma 4.1 (lines 261–308) and Theorem 4.5 (Eq. (4.3), lines 357–363) — Cancellation of Imaginary Parts Across Color Classes

- **Source statement**: Lemma 4.1 bounds $\lambda_1(\Phi)$ for all $\gamma \in \mathbb{R}$ and
  $\theta \in [0, 2\pi]$ with numerator term $2\gamma(a_\theta(\Phi) - 1)$, and Theorem 4.5
  minimizes that expression over $(\gamma, \theta)$ to obtain an upper bound involving both
  $a(\Phi) - 1$ and $b(\Phi) - 1$.
- **Discrepancy**: In the proof of Lemma 4.1 (Eqs. (4.1)–(4.2), lines 269–299), the
  single-color-class test-vector inequality for $\mathbf{x}_k$ is summed over $k = 1, \dots, \chi$.
  Because every undirected edge $\{u, v\}$ connects two distinct color classes, it appears twice in
  $\sum_{k=1}^\chi \sum_{v_i \sim v_j,\, v_i \in V_k,\, v_j \notin V_k}$ — once oriented as
  $(u, v)$ and once as $(v, u)$. Since $a_{vu} = \overline{a_{uv}}$, we have
  $\operatorname{Re}(a_{uv} e^{i\theta}) + \operatorname{Re}(a_{vu} e^{i\theta}) = 2\operatorname{Re}(a_{uv})\cos\theta$,
  so the imaginary parts cancel identically and the summed inequality yields numerator term
  $2\gamma(a(\Phi) - 1)\cos\theta$ rather than $2\gamma(a_\theta(\Phi) - 1)$. When
  $b(\Phi) \neq 1$, both the stated formula of Lemma 4.1 and Theorem 4.5 (Eq. (4.3)) can fall
  strictly below $\lambda_1(\Phi)$.
- **Counterexamples (`Errata.lean`)**: Switching $(K_3, -)$ by $\zeta = (1, i, -1)$
  (`k3SwitchedImagGain`) gives a connected gain graph with $\lambda_1(\Phi) = 1$, $a(\Phi) = 2/3$,
  $b(\Phi) = 5/3$, and $a_{\pi/2}(\Phi) = 1/3$:
  - `k3SwitchedImagGain_not_le_lemma41_aTheta`: at $\gamma = 1$ and $\theta = \pi/2 \in [0, 2\pi]$,
    Lemma 4.1's right-hand side evaluates to $8/9 < 1 = \lambda_1(\Phi)$.
  - `k3SwitchedImagGain_not_le_chromaticReImBound`: Theorem 4.5's bound evaluates to
    $(11 - \sqrt{41})/6 < 5/6 < 1 = \lambda_1(\Phi)$.
- **Repaired theorems (`LeastEigenvalueChromatic.lean`)**: `minLapEigenvalue_le_chromatic_cos`
  proves the general bound with $(a(\Phi) - 1)\cos\theta$ for arbitrary complex unit gains;
  `minLapEigenvalue_le_chromatic_aTheta_of_im_eq_zero`,
  `minLapEigenvalue_le_chromatic_re_im_of_bGain_eq_one`, and
  `minLapEigenvalue_le_chromatic_re_im_of_im_eq_zero` establish the stated formulas under real
  gains (or $b(\Phi) = 1$).

### 4. Lemma 4.6 (lines 411–439) and Theorem 4.7 (Eq. (4.4), lines 445–461) — Bipartition Edge Orientation in $a_\theta(\Phi)$

- **Source statement**: Lemma 4.6 and Theorem 4.7 state bipartite upper bounds on $\lambda_1(\Phi)$
  in terms of $a_\theta(\Phi)$ from Definition 4.1 (line 227), which sums
  $1 - \operatorname{Re}(a_{ij} e^{i\theta})$ over vertex pairs with $i < j$.
- **Discrepancy**: In the proof of Lemma 4.6 (lines 422–427), the test vector assigns $\gamma$ on
  $V_1$ and $e^{i\theta}$ on $V_2$, producing the sum oriented from $V_1$ to $V_2$ (`aThetaBip`)
  rather than along $i < j$ (`aTheta`). When gains have nonzero imaginary part and vertex indices
  interleave $V_1$ and $V_2$, `aTheta` and `aThetaBip` need not coincide.
- **Counterexample (`ErrataBipartite.lean`)**: `cycle4Gain_not_le_bipartite_aTheta` on the
  connected unbalanced $4$-cycle `cycle4Graph` (`Fin 4`, $V_1 = \{0, 2\}$, $V_2 = \{1, 3\}$) with
  `cycle4Gain` ($-i$ for $u < v$ and $+i$ for $v < u$) has $a_{-\pi/2}(\Phi) = 2$, so Lemma 4.6 at
  $\gamma = -1$ and Theorem 4.7 both evaluate to $0 < \lambda_1(\Phi)$.
- **Repaired theorems (`LeastEigenvalueBipartite.lean`)**: `minLapEigenvalue_le_bipartite_rayleigh`
  and `minLapEigenvalue_le_bipartite_opt` hold unconditionally with `aThetaBip`, and
  `minLapEigenvalue_le_bipartite_rayleigh_of_lt`, `minLapEigenvalue_le_bipartite_opt_of_lt`,
  `aThetaBip_eq_aGain_of_zero`, and `aThetaBip_eq_aTheta_of_im_eq_zero` recover `aTheta` whenever
  $V_1$ precedes $V_2$ in the vertex order, at $\theta = 0$, or when all gains are real.

### 5. Theorem 4.7 (Eq. (4.4), lines 448, 458, 481) — Infimum Over $\gamma$ When $a_\theta(\Phi) = 1$

- **Source statement**: Asserts that in Lemma 4.6, the optimal bound for $\lambda_1(\Phi)$ when
  $a_\theta(\Phi) = 1$ is $m / |V_2|$ (obtained at the critical point $\gamma = 0$).
- **Discrepancy**: When $a_\theta(\Phi) = 1$, Lemma 4.6's bound equals
  $(m / |V_1|)(\gamma^2 + 1) / (\gamma^2 + |V_2| / |V_1|)$. While $\gamma = 0$ gives the valid
  upper bound $m / |V_2|$ (`minLapEigenvalue_le_bipartite_source_piecewise`), when $|V_2| < |V_1|$
  the critical point $\gamma = 0$ is the global *maximum* over $\gamma \in \mathbb{R}$, whereas the
  infimum is $m / |V_1| = m / \max(|V_1|, |V_2|)$, approached as $|\gamma| \to \infty$ (and matched
  continuously by the $a_\theta \neq 1$ formula as $a_\theta \to 1$).
- **Counterexample (`ErrataBipartite.lean`)**: `path3BipGraph_one_rayleigh_lt_source_a_one` on the
  connected bipartite path $(P_3, 1)$ with $|V_1| = 2$, $|V_2| = 1$, and $\theta = \pi/2$ has
  $a_{\pi/2} = 1$, where Lemma 4.6 at $\gamma = 2$ gives $10/9 < 2 = m / |V_2|$.
- **Repaired theorems (`LeastEigenvalueBipartite.lean`)**: `bipartiteOptBound_a_one`,
  `tendsto_bipartiteRayleighBound_one_atTop`, `bipartiteOptBound_le_bipartiteRayleigh`, and
  `minLapEigenvalue_le_bipartite_opt` (giving $m / \max(|V_1|, |V_2|)$ at $a = 1$), alongside
  `minLapEigenvalue_le_bipartite_source_piecewise` for the valid piecewise $m / |V_2|$ bound.

### 6. Theorem 4.7 Proof (lines 488–497) — Sign of the Minimizing Root $\gamma$ When $a_\theta(\Phi) \neq 1$

- **Source statement**: In the proof of Theorem 4.7 (line 493), the minimizing choice of $\gamma$
  for $a_\theta(\Phi) \neq 1$ is written with $+ \sqrt{n^2 - 4 a_\theta(2 - a_\theta)|V_1||V_2|}$
  in the numerator.
- **Discrepancy**: Because $\gamma$ is divided by $2(a_\theta(\Phi) - 1)|V_1|$, substituting the
  $+ \sqrt{\cdots}$ root into $1 + (a_\theta - 1)/\gamma$ yields the *maximum*
  $(m/2)(n + \sqrt{\cdots}) / (|V_1||V_2|)$ over $\gamma \in \mathbb{R}$, whereas the stated minimum
  $(m/2)(n - \sqrt{\cdots}) / (|V_1||V_2|)$ of Theorem 4.7 (Eq. (4.4), line 459) is attained at the
  $- \sqrt{\cdots}$ root.
- **Counterexample (`ErrataBipartite.lean`)**: `completeGraph_fin_two_one_plus_root_gt_opt` on the
  connected bipartite graph $(K_2, 1)$ ($V_1 = \{0\}, V_2 = \{1\}, \theta = 0, a_0 = 0 \neq 1$)
  shows that $\gamma_+ = -1$ evaluates to $2$, strictly exceeding the minimum `bipartiteOptBound`
  value $0$ (attained at $\gamma_- = 1$).
- **Repaired theorem (`LeastEigenvalueBipartite.lean`)**: `bipartiteRayleighBound_attained_ne_one`
  proves exact attainment of `bipartiteOptBound` at
  $(|V_2| - |V_1| - \sqrt{n^2 - 4 a (2 - a)|V_1||V_2|}) / (2(a - 1)|V_1|)$.

### 7. Theorem 4.9(iv) (Eq. (4.10), lines 577 and 634) — Sign Inside Radical

- **Source statement**: Bound (iv) for a triangle $\{v_s, v_t, v_r\}$ (Eq. (4.10)) writes the square
  under the square root as $(2 d_s - d_t - d_r - 2\cos\theta_{str})^2 + 32$.
- **Discrepancy**: In Case 4 of the proof (line 629),
  $\alpha = d_t + d_r - 2 d_s - 2\cos\theta_{str}$; rewriting $\alpha^2 = (-\alpha)^2$ reverses the
  sign of $2\cos\theta_{str}$ as well, giving $(2 d_s - d_t - d_r + 2\cos\theta_{str})^2 + 32$.
- **Counterexample (`Errata.lean`)**: `diamondGain_not_le_source_triangle_bc` on the connected
  $4$-vertex signed diamond graph (`diamondGraph`, `diamondGain`) proves $\lambda_1(\Phi) \geq 2 - \sqrt{2}$,
  while on triangle $(2, 0, 1)$ ($d_2 = 2, d_0 = d_1 = 3, \cos\theta_{201} = 1$) the printed
  formula evaluates to $2 - \sqrt{3} < 2 - \sqrt{2} \leq \lambda_1(\Phi)$.
- **Repaired theorem (`LeastEigenvalueDegree.lean`)**: `minLapEigenvalue_le_inf'_triangle_bc`.

### 8. Remark 5.1(4) (Eq. (5.5), lines 785–788) — Positivity / Absolute Value of Diagonal Similarity Weights

- **Source statement**: Specializes Theorem 5.5 ($\max_i \{d_i + \sum_{j \sim i} |c_j| / |c_i|\}$)
  to $c_i = d_i + l_i^{k-1} - l_i^{k-2}$ and concludes $\lambda_n(\Phi) \leq \max_i (d_i + l_i^k)$
  for general $k$.
- **Discrepancy**: Dropping absolute values in $|c_j| / |c_i|$ requires all $c_i$ to be nonzero of
  the same sign. While $c_i > 0$ holds automatically at $k = 2$ on connected graphs with at least
  one edge ($c_i = d_i + l_i^1 - l_i^0 = d_i + m_i > 0$), for $k \geq 3$ the weights $c_i$ can
  vanish or become negative.
- **Counterexample (`Errata.lean`)**: `star4Graph_negOne_maxLapEigenvalue_gt_genTwoDegL_three` on
  the connected star $(K_{1,3}, -)$ (`star4Graph_connected`) shows that at $k = 3$, the leaf
  weights equal $-1$ and $\max_i (d_i + l_i^3) = 12/5 < 4 \leq \lambda_4(K_{1,3}, -)$.
- **Repaired theorems (`LargestEigenvalue.lean`)**: `maxLapEigenvalue_le_sup'_degree_add_genTwoDegL_two`
  (unconditional at $k = 2$), `maxLapEigenvalue_le_sup'_degree_add_genTwoDegL_of_pos` (when
  $d_v + l_v^{k-1} - l_v^{k-2} > 0$), and `maxLapEigenvalue_le_sup'_degree_add_abs_genTwoDegL`
  (retaining $|c_j| / |c_i|$ whenever $c_v \neq 0$).

### 9. Theorem 5.6 (Eqs. (5.6)–(5.7), line 839) — Trace-Variance Equality Multiplicity

- **Source statement**: States that equality holds in the trace-variance lower bound (Eq. (5.6)) if
  and only if $\lambda_i(\Phi) = \lambda_n(\Phi)$ for all $i = 1, 2, \dots, n - 1$ (i.e. all $n$
  eigenvalues are equal).
- **Discrepancy**: In the proof (Eq. (5.7), line 815), letting $x_i = \lambda_n^k - \lambda_i^k \geq 0$
  (with $x_1 \geq x_2 \geq \dots \geq x_n = 0$), equality in
  $(\sum_{i=1}^n x_i)^2 \geq \sum_{i=1}^n x_i^2$ holds if and only if at most one $x_i$ is nonzero,
  which is equivalent to $\lambda_2(\Phi) = \dots = \lambda_n(\Phi)$ for **any**
  $\lambda_1(\Phi) \in [0, \lambda_n(\Phi)]$ (not only $\lambda_1(\Phi) = \lambda_n(\Phi)$). In
  particular, on $(K_n, 1)$ with $n \geq 2$, $\lambda_1 = 0$ and $\lambda_2 = \dots = \lambda_n = n$,
  so equality holds for every $k \geq 1$ even though $\lambda_1 \neq \lambda_n$.
- **Counterexample (`Errata.lean`)**: `completeGraph_fin_three_traceVariance_eq_yet_min_ne_max` on
  the connected complete graph $(K_3, 1)$ proves that the trace-variance bound equals
  $\lambda_3 = 3$ for every $k \geq 1$, whereas $\lambda_1 = 0 \neq 3 = \lambda_3$.
- **Repaired theorem (`LargestEigenvalue.lean`)**: `traceVarianceBound_lapMatrix_eq_maxLapEigenvalue_iff`
  (and `completeGraph_one_traceVarianceBound_eq_maxLapEigenvalue` for all $n \geq 2$).

### 10. Corollary 5.3 (`Extremal-eig-lap-03-05.tex` line 730) — Connectedness / Invertibility Hypothesis

- **Source statement**: States $\lambda_1(\Phi) = \lim_{k \to \infty}(\max_i (L^{-k}(\Phi))_{ii})^{-1/k}$
  for an unbalanced gain graph $\Phi$, relying on the invertibility of $L(\Phi)$.
- **Formalization note**: If $\Phi$ is disconnected and unbalanced but contains a balanced
  connected component (for example, an unbalanced $K_3$ disjoint union an isolated vertex $K_1$),
  then $\lambda_1(\Phi) = 0$ and $L(\Phi)$ is singular. In `LargestEigenvalue.lean`,
  `tendsto_neg_rpow_sup'_re_inv_pow_lapMatrix_diag_of_pos` proves the limit under the sharp
  hypothesis $0 < \lambda_1(\Phi)$, and `tendsto_neg_rpow_sup'_re_inv_pow_lapMatrix_diag` deduces
  it for every connected unbalanced gain graph via `posDef_lapMatrix_of_connected_not_isBalanced`.

### 11. Lemma 5.4 (`Extremal-eig-lap-03-05.tex` line 738) — Connectedness in Equality Characterization

- **Source statement**: States $\lambda_n(\Phi) \leq \lambda_n(-)$ with equality if and only if
  $\Phi \sim (G, -)$ (citing N. Reff, *Linear Algebra Appl.* 436 (2012), Theorem 4.4), without
  explicitly stating connectedness of $G$.
- **Formalization note**: While $\lambda_n(\Phi) \leq \lambda_n(-)$ holds unconditionally
  (`maxLapEigenvalue_le_maxLapEigenvalue_negOne`), the equality biconditional requires $G$ to be
  connected (on a disconnected graph such as $(K_3, -) \sqcup (K_3, 1)$, $\lambda_6(\Phi) = 4 = \lambda_6(-)$
  even though $\Phi \not\sim (K_3 \sqcup K_3, -)$). In `LargestEigenvalue.lean`,
  `maxLapEigenvalue_eq_maxLapEigenvalue_negOne_iff` makes the `G.Connected` hypothesis explicit.

## Source & Attribution

- **Title**: *Bounds for the extremal eigenvalues of gain Laplacian matrices*
- **Author(s)**: M. Rajesh Kannan, Navish Kumar, Shivaramakrishna Pragada
- **Copyright**: Copyright © 2021 M. Rajesh Kannan, Navish Kumar, Shivaramakrishna Pragada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.07560 (`arXiv:2102.07560`, `arXiv:2102.07560v3`); DOI: https://doi.org/10.1016/j.laa.2021.05.009; *Linear Algebra and its Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Namespace**: All paper-specific definitions, instances, lemmas, and theorems reside inside
  `namespace Papers.arxiv_2102_07560` and are re-exported by `Papers/arxiv_2102_07560.lean`.
- **Coverage**: Every mathematical definition, lemma, proposition, theorem, corollary, remark, and
  deterministic benchmark example in Sections 2–6 of `Extremal-eig-lap-03-05.tex` is formalized on
  canonical `SimpleGraph`, `SimpleGraph.UnitGain`, and `Matrix` carriers under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Eleven statement or proof notes in the compiled
  source are documented in `## Formalization Notes` — nine accompanied by compiling connected-graph
  counterexamples and sharp repaired theorems, plus two connectedness/invertibility hypotheses made
  explicit for Corollary 5.3 and Lemma 5.4. In Section 6, the deterministic Bowlin $K_{5,15}$
  signed graph and its exact Table 1 bound evaluations are proved in `BowlinExample.lean`;
  Figures 1–2 are empirical Python plots on randomly sampled Erdős–Rényi gain graphs rather than
  mathematical theorems.

## Supporting `PaperLib` Modules

- `PaperLib/Analysis/Matrix/HermitianExtremal.lean`: Courant–Fischer subspace/tuple helpers,
  diagonal bounds, invertible diagonal similarity Gershgorin upper bounds, positive semidefinite
  and positive definite matrix power diagonal limits, and trace-variance lower bounds with
  asymptotic convergence and exact equality characterization.
- `PaperLib/Combinatorics/SpectralGraph/UnitGainLaplacian.lean`: Extending
  `PaperLib/Combinatorics/SimpleGraph/UnitGain.lean` (`SimpleGraph.UnitGain`) with subgraph
  restrictions, edge deletions, and vertex-induced unit gain subgraphs together with the unweighted
  gain Laplacian matrix, unitary switching conjugation, Rayleigh quadratic form, extremal
  eigenvalues, connected balance criterion, and Reff's signless Laplacian spectral dominance and
  connected equality theorems.

## Paper Module Map (`Papers/arxiv_2102_07560/`)

| Module | Source section & items | Key declarations (`namespace Papers.arxiv_2102_07560`) |
| :--- | :--- | :--- |
| `PrelimMatrix.lean` | Section 2: Theorem 2.3 (Courant–Fischer), Corollary 2.4, Theorem 2.5 (Gershgorin) | `rayleighQuotientFun`, `orthoRayleighSet`, `eigenvaluesInc_eq_sSup_sInf_rayleighQuotientFun`, `eigenvaluesInc_eq_sInf_sSup_rayleighQuotientFun`, `sup'_re_diag_le_maxEigenvalue`, `eigenvalue_mem_closedGershgorin` |
| `PrelimGraph.lean` | Section 2: Eq. (2.1), Lemma 2.1, Remark 2.1, Theorem 2.2 | `re_walkGain_reverse`, `adjMatrix_switch`, `isSwitchingEquiv_iff_adjMatrix_conj`, `edgeDiffNormSq`, `re_dotProduct_star_lapMatrix_mulVec_lt`, `avgTwoDegree`, `maxLapEigenvalue_le_two_mul_maxDegree`, `maxLapEigenvalue_le_sup'_degree_add_avgTwoDegree`, `maxLapEigenvalue_le_sup'_degree_add_degree`, `maxLapEigenvalue_le_sup'_weighted_avgTwoDegree`, `isSwitchingEquiv_negOne_of_eq_*` |
| `Frustration.lean` | Section 3: frustration invariants $\nu(\Phi), \varepsilon(\Phi)$ and Theorem 3.1 | `frustrationNumber`, `frustrationIndex`, `frustrationNumber_le_card_sub_two`, `frustrationNumber_le_frustrationIndex`, `minLapEigenvalue_le_frustrationNumber`, `minLapEigenvalue_le_frustrationIndex` |
| `LeastEigenvalueChromatic.lean` | Section 4: Definition 4.1, $K_3$ switching example, Lemma 4.1, Corollary 4.2, Theorem 4.3, Corollary 4.4, Theorem 4.5, Remark 4.1 | `aTheta`, `aGain`, `bGain`, `completeGraph_fin_three_switching_aGain`, `minLapEigenvalue_le_chromatic_cos`, `minLapEigenvalue_le_chromatic_aTheta_of_im_eq_zero`, `minLapEigenvalue_le_chromatic_real`, `chromaticOptBound`, `minLapEigenvalue_le_chromatic_opt`, `minLapEigenvalue_negOne_le_chromatic`, `chromaticReImBound`, `minLapEigenvalue_le_chromatic_re_im_of_bGain_eq_one` |
| `LeastEigenvalueBipartite.lean` | Section 4: Lemma 4.6 and Theorem 4.7 | `aThetaBip`, `bipartiteRayleighBound`, `minLapEigenvalue_le_bipartite_rayleigh`, `bipartiteOptBound`, `minLapEigenvalue_le_bipartite_opt`, `minLapEigenvalue_le_bipartite_source_piecewise`, `tendsto_bipartiteRayleighBound_one_atTop`, `bipartiteRayleighBound_attained_ne_one` |
| `LeastEigenvalueDegree.lean` | Section 4: Theorem 4.8, Remark 4.2, Theorem 4.9, Remark 4.3 | `minLapEigenvalue_le_inf'_adjPairs_degree_add_sub_two`, `minLapEigenvalue_le_inf'_adjPairs_degree_sqrt`, `minLapEigenvalue_le_minDegree_sqrt_lt_minDegree`, `minLapEigenvalue_le_inf'_triangle_avg`, `minLapEigenvalue_le_inf'_triangle_ab`, `minLapEigenvalue_le_inf'_triangle_ac`, `minLapEigenvalue_le_inf'_triangle_bc`, `minLapEigenvalue_le_inf'_wedge_*` |
| `LargestEigenvalue.lean` | Section 5: Lemma 5.1, Theorem 5.2, Corollary 5.3, Lemma 5.4, Theorem 5.5, Remark 5.1, Theorem 5.6 | `rpow_sup'_re_pow_lapMatrix_diag_le_maxLapEigenvalue`, `tendsto_rpow_sup'_re_pow_lapMatrix_diag`, `tendsto_neg_rpow_sup'_re_inv_pow_lapMatrix_diag`, `maxLapEigenvalue_le_maxLapEigenvalue_negOne`, `maxLapEigenvalue_le_sup'_degree_add_similarity`, `genTwoDegM`, `genTwoDegN`, `genTwoDegL`, `maxLapEigenvalue_le_sup'_degree_add_genTwoDeg*`, `traceVarianceBound_lapMatrix_le_maxLapEigenvalue`, `tendsto_traceVarianceBound_lapMatrix`, `traceVarianceBound_lapMatrix_eq_maxLapEigenvalue_iff` |
| `BowlinExample.lean` | Section 6: deterministic Bowlin $K_{5,15}$ signed graph (Eq. (6.1)) and Table 1 | `bowlinSignMatrix`, `bowlinGain`, `bowlinGain_aThetaBip_zero`, `bowlinGain_aThetaBip_neg_pi_div_two`, `bowlinGain_chromatic_lin_bound`, `bowlinGain_bipartiteOptBound_zero`, `bowlinGain_bipartiteOptBound_neg_pi_div_two`, `bowlinGain_minLapEigenvalue_le` |
| `Errata.lean`, `ErrataBipartite.lean` | Connected-graph counterexamples for `## Formalization Notes` | `negOne_path4_maxLapEigenvalue_lt_bounds`, `completeGraph_fin_two_one_eigenvalue_not_strict_gershgorin`, `k3SwitchedImagGain_not_le_lemma41_aTheta`, `k3SwitchedImagGain_not_le_chromaticReImBound`, `diamondGain_not_le_source_triangle_bc`, `star4Graph_negOne_maxLapEigenvalue_gt_genTwoDegL_three`, `completeGraph_fin_three_traceVariance_eq_yet_min_ne_max`, `cycle4Gain_not_le_bipartite_aTheta`, `path3BipGraph_one_rayleigh_lt_source_a_one`, `completeGraph_fin_two_one_plus_root_gt_opt` |
