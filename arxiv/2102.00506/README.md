# Kraus Operators and Symmetric Groups (`arXiv:2102.00506`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Sections 1–4 of *Kraus operators and symmetric groups*.

## Formalization Notes

All references below cite the compiled text of `Time_orbit_def.tex` (`arXiv:2102.00506`, DOI `10.1142/S0219887821501425`, publication date `2021-01-31`; no explicit `vN` revision suffix is recorded in the staged source files), strictly before `\end{document}` and excluding commented-out lines. Each discrepancy is paired with a Lean counterexample satisfying the paper's standing assumptions and the corresponding repaired Lean statement.

---

### 1. Order of Factors in Kraus Trace-Preservation Condition (Section 1, eq. ``, lines 236–239)

- **Compiled source**: To ensure $\mathrm{Tr}[\rho(t_1)] = 1$ under $\mathcal{E}_K(\rho) = \sum_\alpha K_\alpha \rho K_\alpha^\dagger$, eq. `` writes
  $$\sum_{\alpha \in \mathcal{A}} K_\alpha(t_1, t_0) K_\alpha(t_1, t_0)^\dagger = \mathbf{1}.$$
- **Note**: For a Kraus channel $\mathcal{E}_K(\rho) = \sum_\alpha K_\alpha \rho K_\alpha^\dagger$, trace preservation $\mathrm{Tr}(\mathcal{E}_K(\rho)) = \mathrm{Tr}(\rho)$ holds generally when $\sum_\alpha K_\alpha^\dagger K_\alpha = \mathbf{1}$, whereas $\sum_\alpha K_\alpha K_\alpha^\dagger = \mathbf{1}$ expresses unitality ($\mathcal{E}_K(\mathbf{1}) = \mathbf{1}$). (For normal/unitary scalar multiples $c_\sigma R_\sigma$ used in Sections 2–4, both orders coincide.)
- **Lean counterexample**: `Papers.arxiv_2102_00506.exists_kraus_sum_mul_conjTranspose_eq_one_trace_ne_one` (`Papers/arxiv_2102_00506/StatesAndChannels.lean`) exhibits $2 \times 2$ complex Kraus matrices $K_0 = E_{0,0}$, $K_1 = E_{1,0}$ and the pure diagonal density matrix $\rho = \mathrm{diag}(1, 0)$ such that $\sum_\alpha K_\alpha K_\alpha^\dagger = I_2$ while $\mathrm{Tr}(\mathcal{E}_K(\rho)) = 2 \ne 1$.
- **Amended statements**: `Papers.arxiv_2102_00506.trace_krausChannel_eq_trace` and `Papers.arxiv_2102_00506.isDensityMatrix_krausChannel` (requiring $\sum_a K_a^\dagger K_a = \mathbf{1}$), alongside `Papers.arxiv_2102_00506.krausChannel_one_eq_one` (for $\sum_a K_a K_a^\dagger = \mathbf{1}$).

---

### 2. Permutation Index in Diagonal Conjugation Formula (Section 2, lines 270–271)

- **Compiled source**: Under $(R_\sigma)_{ij} = \delta_{i, \sigma(j)}$ (eq. ``), lines 270–271 write
  $$R_\sigma\,\mathrm{diag}(\lambda_1, \dots, \lambda_n)\,R_\sigma^{-1} = \mathrm{diag}(\lambda_{\sigma(1)}, \dots, \lambda_{\sigma(n)}).$$
- **Note**: Since $R_\sigma \mathbf{e}_j = \mathbf{e}_{\sigma(j)}$ and $R_\sigma^{-1} = R_\sigma^\dagger = R_{\sigma^{-1}}$, the $(i, i)$ entry of $R_\sigma \mathrm{diag}(\lambda) R_\sigma^{-1}$ is $\lambda_{\sigma^{-1}(i)}$ rather than $\lambda_{\sigma(i)}$. Whenever $\sigma^2 \ne \mathrm{id}$ and $\lambda$ separates an orbit of length at least $3$, $\mathrm{diag}(\lambda \circ \sigma^{-1}) \ne \mathrm{diag}(\lambda \circ \sigma)$.
- **Lean counterexample**: `Papers.arxiv_2102_00506.exists_perm_conj_diagonal_ne_comp` (`Papers/arxiv_2102_00506/DefiningRep.lean`) constructs a $3$-cycle $\sigma = (0\;1\;2) \in \Sigma_3$ and the diagonal density matrix $\mathrm{diag}(1/6, 1/3, 1/2)$ with $R_\sigma \mathrm{diag}(\lambda) R_\sigma^{-1} \ne \mathrm{diag}(\lambda \circ \sigma)$.
- **Amended statements**: `Papers.arxiv_2102_00506.permMatrixHom_conj_diagonal` ($R_\sigma \mathrm{diag}(\lambda) R_\sigma^\dagger = \mathrm{diag}(\lambda \circ \sigma^{-1})$) and `Papers.arxiv_2102_00506.simplexPoint_perm_equivariance` (`Papers/arxiv_2102_00506/SimplexGeometry.lean`).

---

### 3. Double-Counting of Identity in Subgroup Kraus Operator (Section 2, lines 299–310)

- **Compiled source**: For a subgroup $S \le \Sigma_n$, lines 299–310 define
  $$K_S = g(t)\,\mathrm{Id}_n + f(t)\sum_{\sigma \in S} R_\sigma, \qquad F^S_{(t,0)}(\rho(0)) = g^2(t)\rho(0) + f^2(t)\sum_{\sigma \in S} R_\sigma \rho(0) R_\sigma^{-1},$$
  with $g(t) = \sqrt{\frac{1}{|S|}(1 + (|S| - 1)e^{-t})}$ and $f(t) = \sqrt{\frac{1}{|S|}(1 - e^{-t})}$, and state that $K_S$ satisfies eq. ``.
- **Note**: Because $1 \in S$, summing over all $\sigma \in S$ counts the identity term twice, yielding $g(t)^2 + |S| f(t)^2 = 1 + (1 - e^{-t})/|S| > 1$ and $\mathrm{Tr}(F^S_{(t,0)}(\rho(0))) = 1 + (1 - e^{-t})/|S| \ne 1$ for every $t > 0$ and density matrix $\rho(0)$. Section 3 (line 352) writes the intended index range $\sum_{i = 1}^{|\sigma| - 1} R_\sigma^i$, omitting the identity $i = 0$ (i.e., summing over $S \setminus \{1\}$).
- **Lean counterexamples**: `Papers.arxiv_2102_00506.exists_literal_subgroupKraus_sum_ne_one` (for all $m \ge 1$ and $t > 0$) and `Papers.arxiv_2102_00506.exists_literal_subgroupEvolution_trace_ne_one` (`Papers/arxiv_2102_00506/SubgroupKraus.lean`, for $S = \Sigma_2$, $t = 1$, and $\rho = \mathrm{diag}(1, 0)$).
- **Amended definitions and statements**: `Papers.arxiv_2102_00506.subgroupKrausCoeff` (assigning $g_{|S|}(t)$ at $\sigma = 1$ and $f_{|S|}(t)$ on $S \setminus \{1\}$), `Papers.arxiv_2102_00506.sum_subgroupKrausCoeff_mul_star`, `Papers.arxiv_2102_00506.subgroupEvolution_eq_g_add_f_sum`, `Papers.arxiv_2102_00506.subgroupEvolution_eq_exp_add_average`, and `Papers.arxiv_2102_00506.isDensityMatrix_subgroupEvolution`.

---

### 4. Intermediate Cardinality Equivalence in Proof of Proposition 1 (Section 2, lines 317–327)

- **Compiled source**: Proposition 1 (``) asserts that $K_S \cong K_T$ if and only if $S$ and $T$ induce the same orbit partition of $\{1, \dots, n\}$. The first sentence of its proof writes: "Notice that $K_S$ and $K_T$ are equivalent if and only if $|S| = |T|$ and $\sum_{\sigma \in T} R_\sigma \rho(0) R_\sigma^{-1} = \sum_{\sigma' \in S} R_{\sigma'} \rho(0) R_{\sigma'}^{-1}$. Therefore, there is a bijective map $T \to S$..."
- **Note**: The statement of Proposition 1 itself is true, whereas the intermediate equivalence $|S| = |T|$ in the proof fails when subgroups of different orders share the same orbits (since $F^S_{(t,0)}(\rho) = e^{-t}\rho + (1 - e^{-t}) B_S(\rho)$ depends only on the normalized orbit averages $\frac{1}{|S \cdot i|}\sum_{j \in S \cdot i} \lambda_j$, not on $|S|$).
- **Lean counterexample**: `Papers.arxiv_2102_00506.exists_subgroupKrausEquiv_card_ne` (`Papers/arxiv_2102_00506/SubgroupKraus.lean`) shows that for $n = 3$, $S = \langle (0\;1\;2) \rangle$ ($|S| = 3$) and $T = \Sigma_3$ ($|T| = 6$) satisfy `SubgroupKrausEquiv S T` ($K_S \cong K_T$) even though $|S| \ne |T|$.
- **Amended proof and statements**: `Papers.arxiv_2102_00506.subgroupAverage_diagonal`, `Papers.arxiv_2102_00506.subgroupKrausEquiv_iff_same_orbits`, and `Papers.arxiv_2102_00506.subgroupKrausEquiv_iff_range_orbit_eq` establish Proposition 1 without assuming $|S| = |T|$.

---

### 5. Missing Conjugation of $\rho(0)$ in Remark 2 (Section 2, ``, lines 332–338)

- **Compiled source**: For conjugate subgroups $S$ and $T$ ($S = \tau T \tau^{-1}$), Remark 2 writes
  $$\sum_{\sigma \in T} R_\sigma \rho(0) R_\sigma^{-1} = \sum_{\sigma' = \tau \sigma \tau^{-1} \in S} R_{\sigma'} \rho(0) R_{\sigma'}^{-1},$$
  where $R_{\sigma'} = R_\tau R_\sigma R_\tau^{-1}$.
- **Note**: Substituting $R_{\sigma'} = R_\tau R_\sigma R_\tau^{-1}$ gives $R_{\sigma'} \rho(0) R_{\sigma'}^{-1} = R_\tau (R_\sigma (R_\tau^{-1} \rho(0) R_\tau) R_\sigma^{-1}) R_\tau^{-1}$, which in general differs from $R_\sigma \rho(0) R_\sigma^{-1}$ unless $\rho(0)$ is conjugated by $R_\tau$ inside the average/evolution formula.
- **Lean counterexample**: `Papers.arxiv_2102_00506.exists_conj_subgroup_sum_ne` (`Papers/arxiv_2102_00506/SubgroupKraus.lean`) constructs $T = \langle (0\;1) \rangle \le \Sigma_3$, $\tau = (1\;2)$, and the diagonal density matrix $\rho = \mathrm{diag}(1, 0, 0)$, proving $B_T(\rho) \ne B_{\tau T \tau^{-1}}(\rho)$ and $F^T_{(1,0)}(\rho) \ne F^{\tau T \tau^{-1}}_{(1,0)}(\rho)$.
- **Amended statements**: `Papers.arxiv_2102_00506.subgroupAverage_conj_subgroup` and `Papers.arxiv_2102_00506.subgroupEvolution_conj_subgroup`, proving $B_S(\rho) = R_\tau B_T(R_\tau^\dagger \rho R_\tau) R_\tau^\dagger$ and $F^S_{(t,0)}(\rho) = R_\tau F^T_{(t,0)}(R_\tau^\dagger \rho R_\tau) R_\tau^\dagger$.

---

### 6. Degenerate-Spectrum Stabilizer and Subpartition Characterization (Section 3, line 434)

- **Compiled source**: For a partition $\lambda = (\lambda_1, \dots, \lambda_r)$ of $n$, let $M_\lambda$ denote the stratum of matrices having $r$ distinct eigenvalues with multiplicities $\lambda_1, \dots, \lambda_r$. Line 434 states that "the trivial action is carried by the stabilizer of $M_\lambda$ in $\Sigma_n$. This subgroup can be characterized as that containing $\sigma$ such that $\mu_\sigma = (\mu_1, \dots, \mu_k)$ is a subpartition of $\lambda$, that is there exist indices $1 \le j_1 \le j_2 \le \dots \le j_r \le k$ such that $\lambda_i = \mu_{j_i} + \mu_{j_i + 1} + \dots + \mu_{j_{i+1} - 1} + \mu_{j_{i+1}}$, for $i = 1, \dots, r$."
- **Discrepancies**:
  1. *Setwise vs. pointwise stabilizer of $M_\lambda$*: Every $\sigma \in \Sigma_n$ preserves eigenvalue multiplicities, so $M_\lambda$ is setwise stabilized by all of $\Sigma_n$; conversely, whenever $r \ge 2$, the only $\sigma \in \Sigma_n$ fixing every diagonal matrix (or every diagonal density matrix) in $M_\lambda$ is $\sigma = 1$. The nontrivial stabilizer of interest is the pointwise stabilizer $\mathrm{Stab}_{\Sigma_n}(\rho(0))$ of a fixed $\rho(0) = \mathrm{diag}(v)$.
  2. *Necessity vs. sufficiency and subgroup failure*: For a fixed $\rho(0) = \mathrm{diag}(v)$, $\sigma \in \mathrm{Stab}_{\Sigma_n}(\rho(0))$ implies that $\mu_\sigma$ refines $\lambda$ ($\mu_\sigma \preceq \lambda$), but partition refinement alone is neither sufficient for stabilizing $\rho(0)$ nor closed under multiplication in $\Sigma_n$ (so $\{\sigma \in \Sigma_n \mid \mu_\sigma \preceq \lambda\}$ is not a subgroup).
  3. *Non-contiguous grouping*: Even after sorting both partitions in nonincreasing order, a stabilizing permutation $\sigma \in \mathrm{Stab}_{\Sigma_n}(\rho(0))$ need not realize $\lambda_i$ as a sum of contiguous parts $\mu_{j_i} + \dots + \mu_{j_{i+1}}$ of $\mu_\sigma$.
- **Lean witnesses and counterexamples** (`Papers/arxiv_2102_00506/CyclicOrbits.lean`):
  1. `Papers.arxiv_2102_00506.eigenMultiplicityPartition_perm_conj` (every $\sigma \in \Sigma_n$ preserves the eigenvalue-multiplicity partition) and `Papers.arxiv_2102_00506.eq_one_of_forall_mem_isoSpectrum_conj` / `Papers.arxiv_2102_00506.eq_one_of_forall_density_isoSpectrum_conj` (only $\sigma = 1$ fixes all diagonal matrices, or all diagonal density matrices, in $M_\lambda$ when $r \ge 2$).
  2. `Papers.arxiv_2102_00506.exists_partitionRefines_not_mem_diagStabilizer` ($n = 3$, density matrix $\mathrm{diag}(1/2, 1/2, 0)$ with $\lambda = (2, 1)$, $\sigma = (1\;2)$ has $\mu_\sigma \preceq \lambda$ yet $\sigma \notin \mathrm{diagStabilizer}\,v$) and `Papers.arxiv_2102_00506.not_subgroup_partitionRefines` ($\sigma_1 = (0\;1)$ and $\sigma_2 = (1\;2)$ have cycle partitions refining $(2, 1)$, while $\sigma_1 \sigma_2$ has cycle partition $(3)$, which does not refine $(2, 1)$).
  3. `Papers.arxiv_2102_00506.exists_diagStabilizer_not_contiguous_subpartition` ($n = 6$, density matrix $\mathrm{diag}(1/3, 1/3, 1/3, 0, 0, 0)$ with sorted $\lambda = [3, 3]$, $\sigma = (0\;1)(3\;4) \in \mathrm{diagStabilizer}\,v$ has sorted $\mu_\sigma = [2, 2, 1, 1]$, which cannot be split into two contiguous sublists summing to $3$).
- **Amended statements**: `Papers.arxiv_2102_00506.diagStabilizer`, `Papers.arxiv_2102_00506.subgroupEvolution_eq_self_of_le_diagStabilizer`, `Papers.arxiv_2102_00506.exists_ne_one_mem_diagStabilizer_of_not_injective`, and `Papers.arxiv_2102_00506.partitionRefines_of_mem_diagStabilizer` (multiset refinement `Papers.arxiv_2102_00506.PartitionRefines` as a necessary condition for membership in `diagStabilizer v`).

---

### 7. Qutrit Triangle Vertex Coordinates (Section 4, line 456)

- **Compiled source**: Line 456 sets $X_1 = (\lambda_1 - \lambda_2)/2$ and $X_2 = (\lambda_1 + \lambda_2)/2 - 1/3$, and writes that this represents the simplex $\Delta^2$ in the $X_1\text{–}X_2$ plane as the equilateral triangle with vertices
  $$P_1 = (1, \sqrt{3}), \qquad P_2 = (-1, \sqrt{3}), \qquad P_3 = (0, -2/\sqrt{3}).$$
- **Note**:
  1. The listed vertices $P_1, P_2, P_3$ do not form an equilateral triangle: $\mathrm{dist}(P_1, P_2) = 2$, whereas $\mathrm{dist}(P_1, P_3) = \sqrt{1 + (\sqrt{3} + 2/\sqrt{3})^2} = \sqrt{28/3} \ne 2$. Replacing the $y$-coordinate $\sqrt{3}$ in $P_1, P_2$ with $1/\sqrt{3}$ yields an equilateral triangle of side length $2$ centered at $(0, 0)$.
  2. Moreover, the stated formulas $(X_1, X_2)$ map $(1, 0, 0)$ to $(1/2, 1/6)$ rather than $(1, \sqrt{3})$ or $(1, 1/\sqrt{3})$.
- **Lean counterexample**: `Papers.arxiv_2102_00506.exists_qutrit_vertex_and_equilateral_mismatch` (`Papers/arxiv_2102_00506/SimplexGeometry.lean`) proves both `qutritCoord ![1, 0, 0] ≠ P_lit 0` and `dist (P_lit 0) (P_lit 1) ≠ dist (P_lit 0) (P_lit 2)`.
- **Amended construction and statements**: `Papers.arxiv_2102_00506.qutritEquilateralVertices` ($P_0 = (1, 1/\sqrt{3})$, $P_1 = (-1, 1/\sqrt{3})$, $P_2 = (0, -2/\sqrt{3})$) and `Papers.arxiv_2102_00506.qutritEquilateralVertices_equilateral`, proving pairwise distances equal $2$, centroid $0$, and affine independence in $\mathbb{R}^2$, followed by `Papers.arxiv_2102_00506.qutrit_swap12_evolution`, `Papers.arxiv_2102_00506.qutrit_swap02_evolution`, `Papers.arxiv_2102_00506.qutrit_swap01_evolution`, and `Papers.arxiv_2102_00506.qutrit_threeCycle_evolution`.

## Source & Attribution

- **Title**: *Kraus operators and symmetric groups*
- **Authors**: Alessia Cattabriga, Elisa Ercolessi, Riccardo Gozzi, and Erika Meucci
- **Copyright**: Copyright © 2021 the author(s), retained under the Creative Commons Attribution 4.0 International License (no separate copyright notice appears in `Time_orbit_def.tex`).
- **Source**: [https://arxiv.org/abs/2102.00506](https://arxiv.org/abs/2102.00506) (`arXiv:2102.00506v1`, publication date 2021-01-31; DOI: `10.1142/S0219887821501425`; compiled TeX source `Time_orbit_def.tex`, with no explicit `vN` revision suffix recorded in the staged source files).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is and strictly without warranties, as set forth in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2102_00506.lean`, `Papers/arxiv_2102_00506/*.lean`) and companion documentation (`Papers/arxiv_2102_00506/README.md`) are an AI-generated Lean 4 formalization adapted from the source preprint. Mathematical statements and proofs were translated into Lean 4, with statement discrepancies and repaired formulations documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes the finite-dimensional quantum state, GKLS generator, Kraus channel, symmetric-group representation, subgroup Kraus dynamics, cyclic orbit, degenerate stabilizer, affine simplex geometry, and qubit/qutrit results in Sections 1–4 of `Time_orbit_def.tex` (strictly before `\end{document}` and excluding commented-out text). Background narrative remarks in Section 1 mentioning differential-geometric / manifold structures from cited literature (Kähler and symplectic geometry of co-adjoint $U(N)$ orbits and continuous-time vector-field decompositions $\Gamma = X + Y + Z$ of the GKLS flow) are descriptive context in the preprint and are not formalized as smooth manifold or ODE theory; the finite-dimensional linear algebra, convex extreme-point theory, complete positivity, semigroup law, orbit combinatorics, and affine simplex results are formalized directly.

## Section-to-Module Mapping

| Source Section | Lean Module | Main Contents & Key Declarations |
|:--- |:--- |:--- |
| Section 1 | `Papers.arxiv_2102_00506.StatesAndChannels` | Pure/mixed states (`IsPureDensityMatrix`, `rankOneDensity`, `not_isPureDensityMatrix_openSegment`, `isPureDensityMatrix_iff_mem_extremePoints`), bipartite partial-trace purity iff separability (`isPureDensityMatrix_partialTraceRight_rankOne_iff`), closed unitary dynamics and spectral diagonalization (`unitaryEvolution`, `exp_neg_I_smul_mem_unitaryGroup`, `exists_unitary_conj_diagonal_of_isDensityMatrix`), GKLS generators (`gklsGenerator`, `trace_gklsGenerator`, `gklsGenerator_unitary_conj`), and Kraus channels (`krausChannel`, `krausCStarMap`, `posSemidef_krausChannel_kronecker`, `trace_krausChannel_eq_trace`, `isDensityMatrix_krausChannel`). |
| Section 2 (Rep.) | `Papers.arxiv_2102_00506.DefiningRep` | Permutation matrices $R_\sigma$ and unitarity (`permMatrixHom_apply_complex`, `permMatrixHom_mem_unitaryGroup`, `permMatrixHom_conj_diagonal`), defining representation and splitting $\mathbb{C}^n = W \oplus W^\perp$ with irreducible standard component (`definingRep`, `constSubrep`, `orthConstSubrep`, `isIrreducible_orthConstSubrep`), group-algebra action $\mathbb{C}[\Sigma_n] \to M_n(\mathbb{C})$ (`definingRepAlgebraHom`), and conjugacy classes vs. partitions (`exists_partition_eq`, `conjClassesPartitionEquiv`). |
| Section 2 (Subgroups) | `Papers.arxiv_2102_00506.SubgroupKraus` | Group-algebra Kraus normalization (`sum_perm_kraus_mul_conjTranspose`, `isDensityMatrix_perm_krausChannel`), subgroup Kraus coefficients and evolution (`krausG`, `krausF`, `subgroupKrausCoeff`, `subgroupAverage`, `subgroupEvolution`, `subgroupEvolution_eq_exp_add_average`, `subgroupEvolution_semigroup`), Proposition 1 (`subgroupKrausEquiv_iff_same_orbits`, `subgroupKrausEquiv_iff_range_orbit_eq`), cyclic reduction (`exists_cyclic_subgroupKrausEquiv`), and Remark 2 (`card_conj_subgroup_eq`, `subgroupAverage_conj_subgroup`, `subgroupEvolution_conj_subgroup`). |
| Section 3 | `Papers.arxiv_2102_00506.CyclicOrbits` | Cyclic order $|\sigma| = \mathrm{lcm}(\mu_\sigma)$ (`orderOf_eq_lcm_partition`), cycle-block averages and analytic orbit formula (`cyclicCycleAverage`, `subgroupAverage_zpowers_diagonal`, `cyclicEvolution_diagonal_eq`, `cyclicEvolution_diagonal_eq_convexComb`), complete positivity and semigroup theorem (`cyclicEvolution_isCP_and_semigroup`), limit $\lim_{t \to +\infty}\rho_\sigma(t) = B$ (`tendsto_cyclicEvolution_atTop`), orbit linear system (`sum_orbit_diagonal_sub_cyclicEvolution_eq_zero`), generic limit subspace (`cyclicLimitSubspace`, `card_distinct_diag_limit_le_cycleCount`), and degenerate spectrum stabilizers (`diagStabilizer`, `eigenMultiplicityPartition`, `partitionRefines_of_mem_diagStabilizer`). |
| Section 4 | `Papers.arxiv_2102_00506.SimplexGeometry` | Simplex map $\Phi_P$ and $\Sigma_n$-equivariance (`simplexPoint`, `simplexPoint_cyclicEvolution_mem_convexHull`, `simplexPoint_perm_equivariance`), cycle direction subspaces $L(c)$ and barycenters $\mathrm{Bar}(c)$ (`cycleDirectionSubspace`, `finrank_cycleDirectionSubspace`, `cycleBarycenter`, `cycleBarycenter_perm_fixed`), direct-sum independence (`cyclicOrbits`, `orbitDirectionSubspace`, `iSupIndep_cycleDirectionSubspace`, `finrank_orbitDirectionSubspace`), affine orbit containment (`simplexPoint_cyclicEvolution_mem_orbitAffineSubspace`), unique intersection limit theorem (`simplexPoint_cycleLimit_unique_inter`, `simplexPoint_cyclicEvolution_complex_unique_inter`), and qubit/qutrit examples (`qubit_swap_evolution`, `qutritEquilateralVertices_equilateral`, `qutrit_swap12_evolution`, `qutrit_swap02_evolution`, `qutrit_swap01_evolution`, `qutrit_threeCycle_evolution`). |
