# Clusters in Markov Chains via Singular Vectors of Laplacian Matrices (`arXiv:2108.12658v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, clustering algorithms, perturbation theorems,
and analytical examples in Sam Cole and Steve Kirkland, *"Clusters in Markov chains via singular
vectors of Laplacian matrices"*, `arXiv:2108.12658v1` (*Linear Algebra and its Applications*, 2023,
DOI: `10.1016/j.laa.2022.11.015`).

## Formalization Notes

Source paper: Sam Cole and Steve Kirkland, *"Clusters in Markov chains via singular vectors of
Laplacian matrices"*, `arXiv:2108.12658v1` (*Linear Algebra and its Applications*, 2023,
DOI: `10.1016/j.laa.2022.11.015`).

All counterexamples and amended statements below are formalized and verified in
`namespace Papers.arxiv_2108_12658` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

---

### 1. Section 2.3, Lemma 2.12 — Order $n \ge 2$ Boundary Condition

- **Compiled statement (`arXiv:2108.12658v1`)**: Given stochastic matrices $T_1, T_2$ of order $n$
  with $E = T_1 - T_2$, one can write $E = \epsilon \tilde{E}$ with $\|\tilde{E}\|_\infty = 2$,
  $0 \le \epsilon := \|E\|_\infty / 2 \le 1$, and $\tilde{E} = \tilde{T}_1 - \tilde{T}_2$ for
  stochastic matrices $\tilde{T}_1, \tilde{T}_2$.
- **Note**: For $n = 1$, the only $1 \times 1$ stochastic matrix is $[1]$, so every difference
  $\tilde{T}_1 - \tilde{T}_2$ of $1 \times 1$ stochastic matrices is $0$ and cannot satisfy
  $\|\tilde{E}\|_\infty = 2$. Under the order guard $n \ge 2$ (`[Nontrivial ι]`), the blowup
  representation holds unconditionally (including when $T_1 = T_2$).
- **Counterexample & resolution**: `not_lemma_blowup_fin_one` in
  `Papers/arxiv_2108_12658/SpectralBounds.lean` verifies the $n = 1$ obstruction on `Fin 1`, and
  `stochastic_sub_blowup` proves Lemma 2.12 under `[Nontrivial ι]`.

---

### 2. Section 2.3, Lemma 2.13 — Equality Case and Sharp Constant

- **Compiled statement (`arXiv:2108.12658v1`)**: Given stochastic matrices $T_1, T_2$ of order $n$
  with $E = T_1 - T_2$ and $\|E\|_\infty = 2\epsilon$, $\sigma_1(E) \le 2\epsilon\sqrt{n}$, with
  equality if and only if $E = \epsilon \mathbf{1}(e_{j_1}^\top - e_{j_2}^\top)$ for some distinct
  $j_1, j_2 \in \{1, \dots, n\}$.
- **Note**: For any distinct indices $j_1 \ne j_2$ and $\epsilon > 0$, the rank-one matrix
  $E = \epsilon \mathbf{1}(e_{j_1}^\top - e_{j_2}^\top)$ satisfies
  $\|e_{j_1} - e_{j_2}\|_2 = \sqrt{2}$ and $\|\mathbf{1}\|_2 = \sqrt{n}$, so
  $\sigma_1(E) = \epsilon\sqrt{2n} < 2\epsilon\sqrt{n}$ rather than $2\epsilon\sqrt{n}$. More
  generally, every row $r$ of $E = T_1 - T_2$ has zero sum and $\ell^1$ norm at most $2\epsilon$,
  giving $\sum_k E_{rk}^2 \le 2\epsilon^2$ and hence
  $\sigma_1(E) \le \|E\|_F \le \epsilon\sqrt{2n}$.
- **Counterexample & resolution**: `singularValue_zero_smul_ones_sub_basis` and
  `not_lemma_2normdiff_equality_iff_fin_two` in `Papers/arxiv_2108_12658/SpectralBounds.lean`
  prove $\sigma_1(\epsilon \mathbf{1}(e_{j_1}^\top - e_{j_2}^\top)) = \epsilon\sqrt{2n}$ and
  disprove the $2\epsilon\sqrt{n}$ equality characterization on `Fin 2`. Both the paper's bound
  $\sigma_1(E) \le 2\epsilon\sqrt{n}$ (`stochastic_sub_singularValue_zero_le`) and the sharp bound
  $\sigma_1(E) \le \epsilon\sqrt{2n}$ (`stochastic_sub_singularValue_zero_le_sharp`) — along with
  the corresponding $\epsilon\sqrt{2n}$ refinement of Theorem 2.14
  (`nearlyDecoupled_laplacian_singularValues_le_sharp`) — are proved in
  `Papers/arxiv_2108_12658/SpectralBounds.lean`.

---

### 3. Section 2.4, Proof of Theorem 2.18 and Remark 2.22 — Second-Block Sign of $v_2$

- **Compiled text (`arXiv:2108.12658v1`)**: With $u^\top = [u_1^\top \mid -u_2^\top \mid 0^\top]$
  ($u_1, u_2 > 0$) and $(I - T) = U\Sigma V^\top$ so that $u^\top(I - T) = \sigma v^\top$ with
  $v^\top = [v_1^\top \mid v_2^\top \mid v_3^\top]$, the proof of Theorem 2.18 writes
  $\frac{u_2^\top T_{22}\mathbf{1}}{u_2^\top\mathbf{1}} \ge 1 - \sigma\frac{v_2^\top\mathbf{1}}{u_2^\top\mathbf{1}}$,
  and Remark 2.22 writes $u_2^\top T_{22} \ge u_2^\top - \sigma v_2^\top$ and
  concludes $\rho_2 \ge 1 - \sigma v_2^\top x_2$ for the normalized Perron vector $x_2$ of $T_{22}$
  ($u_2^\top x_2 = 1$).
- **Note**: Expanding the second block of $u^\top(I - T) = \sigma v^\top$ yields
  $-u_1^\top T_{12} - u_2^\top(I - T_{22}) = \sigma v_2^\top$, i.e.,
  $u_2^\top(I - T_{22}) = -\sigma v_2^\top - u_1^\top T_{12} \le -\sigma v_2^\top$, with $-v_2$
  in place of $+v_2$. In the proof of Theorem 2.18 this sign disappears at the next step because
  Cauchy–Schwarz bounds $(-v_2)^\top\mathbf{1} \le \sqrt{m - \ell}$, leaving Theorem 2.18
  unaffected (`small_sing_implies_coupling_diag`). In Remark 2.22, however, multiplying
  $u_2^\top T_{22} \ge u_2^\top + \sigma v_2^\top$ on the right by $x_2 \ge 0$ gives
  $\rho_2 \ge 1 + \sigma v_2^\top x_2$ rather than $\rho_2 \ge 1 - \sigma v_2^\top x_2$.
- **Counterexample & resolution**: `not_secondBlock_perron_bound_unnegated_fin_two` in
  `Papers/arxiv_2108_12658/ClusteringGuarantees.lean` exhibits the symmetric $2 \times 2$
  irreducible stochastic matrix $T = \begin{bmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{bmatrix}$ with
  $\sigma = 1/2$, $u = v = [1/\sqrt{2}, -1/\sqrt{2}]^\top$, $T_{22} = [3/4]$, $\rho_2 = 3/4$, and
  $x_2 = [\sqrt{2}]$, for which $1 - \sigma v_2^\top x_2 = 3/2 > 3/4 = \rho_2$. Both the general
  first-block bound (`perron_radius_lower_bound`,
  `perronRoot_submatrix_lower_bound_of_isIrreducible`) and the sign-corrected second-block bound
  $\rho_2 \ge 1 + \sigma v_2^\top x_2$ (`perronRoot_secondBlock_lower_bound_of_isIrreducible`) are
  proved in `Papers/arxiv_2108_12658/ClusteringGuarantees.lean`.

---

### 4. Section 2.4, Example 2.21 and Appendix A — Subsystem Sign and Positive Scalar Prefactor

- **Compiled text (`arXiv:2108.12658v1`)**: Appendix A derives the $2 \times 2$ linear system for
  the left singular vector $[1, -a, -b\mathbf{1}^\top]^\top$ of $I - T$ at $\sigma_{n-1}^2$ with
  right-hand side $\epsilon [-\delta, y - x]^\top$, and Example 2.21 and Appendix A display the
  left singular vector as $[1, -A_0, -B_0\mathbf{1}^\top]^\top$ where
  $A_0 = \delta(nx(x+y) - \sigma_{n-1}^2)$ and
  $B_0 = \delta^2\frac{x+(n-1)y}{n-2} + (y-x)\bigl(\sigma_{n-1}^2 - \delta^2\frac{n-1}{n-2}\bigr)$.
- **Note**: Rearranging rows 2 and 3 of $(M - \sigma_{n-1}^2 I)[1, -a, -b]^\top = 0$ gives
  right-hand side $\epsilon [\delta, x - y]^\top = -\epsilon [-\delta, y - x]^\top$
  (`smallDiagSubSystem_mulVec_of_quotient_eigenvector`), and at $s = \sigma_{n-1}^2$ the
  determinant $\det(\mathrm{Sub})$ of the $2 \times 2$ coefficient matrix is negative. The two
  negations cancel in the positive-ray direction $[A_0, B_0]^\top$, while solving for $[a, b]^\top$
  retains the positive scalar prefactor $\mathrm{pref} = \epsilon / (-\det(\mathrm{Sub}))$ on
  coordinates $2, \dots, n$: the exact eigenvector is
  $[1, -\mathrm{pref}\cdot A_0, -\mathrm{pref}\cdot B_0\mathbf{1}^\top]^\top$
  (`smallDiagLeftSingVec_eigenvector`). Because $\mathrm{pref} > 0$ cancels identically in the
  $(2, 2)$ entry of the coupling matrix (`smallDiag_couplingEntry_snd_eq_mu`), the closed-form
  expression for $\mu$ and the main conclusion $\mu < 1 - \sqrt{n}\sigma_{n-1}$ of Example 2.21
  hold unchanged.
- **Counterexample & resolution**: `not_smallDiagUnscaled_leftSingVec_fin_five` in
  `Papers/arxiv_2108_12658/SmallDiagExample.lean` proves on $n = 5$ ($x = 1/5$, $y = 3/10$,
  $\epsilon = 1/100$, $\delta = 1/10000$) that the unscaled vector $[1, -A_0, -B_0\mathbf{1}^\top]^\top$
  is not an eigenvector of $(I - T)(I - T)^\top$ at $\sigma_{n-1}^2$ and that the sign-flipped
  system of Appendix A has strictly negative solution coordinates. `smallDiag_counterexample_fin_five`
  establishes all conclusions of Example 2.21 on $n = 5$.

---

### 5. Section 2.5, Proof of Theorem 2.25 — Blockwise vs. Global Dangling Node Fix

- **Compiled proof step (`arXiv:2108.12658v1`)**: For $B = \mathrm{dnf}(T_{11}) \oplus \dots \oplus \mathrm{dnf}(T_{mm})$,
  the proof of Theorem 2.25 cites Proposition 2.28 to assert
  $\|(T_{11} \oplus \dots \oplus T_{mm}) - B\|_F \le \|T - (T_{11} \oplus \dots \oplus T_{mm})\|_F$.
- **Note**: Proposition 2.28 establishes closest-stochastic-matrix optimality for the global
  $n \times n$ dangling node fix $\mathrm{dnf}(T_{11} \oplus \dots \oplus T_{mm})$ (which
  distributes missing row mass uniformly across all $n$ columns), whereas $B$ applies
  $\mathrm{dnf}$ separately within each $n_k \times n_k$ diagonal block (concentrating missing row
  mass onto $n_k < n$ columns, which increases the squared Frobenius distance by $n / n_k$).
- **Counterexample & resolution**: `dnfBlock_frobenius_gt_offDiag_witness_fin_three` in
  `Papers/arxiv_2108_12658/CouplingPerturbation.lean` gives an explicit $3 \times 3$ row-stochastic
  matrix partitioned into $\{0\} \sqcup \{1, 2\}$ satisfying all hypotheses of Theorem 2.25 for
  which $\|T - (T_{11} \oplus T_{22})\|_F^2 = 1/8 < 1/4 = \|(T_{11} \oplus T_{22}) - B\|_F^2$.
  Bounding each block directly via $\sum_{i \in S_k} (1 - s_i)^2 \le (\delta n_k)^2$ proves both
  Eq. (3) (`frobenius_sub_dnfBlockDirectSum_le_two_mul_min`) and Theorem 2.25
  (`directsum_stochastic_decomp_of_coupling_diag`) without additional hypotheses.

## Source & Attribution

- **Title**: *Clusters in Markov chains via singular vectors of Laplacian matrices*
- **Author(s)**: Sam Cole, Steve Kirkland
- **Copyright**: Copyright © 2023 Sam Cole, Steve Kirkland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.12658 (`arXiv:2108.12658v1`); DOI: https://doi.org/10.1016/j.laa.2022.11.015; *Linear Algebra and its Applications* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Every mathematical definition, lemma, proposition, theorem, corollary,
  remark calculation, and analytical example in Sections 1.2, 2.1–2.6, 3.2, 3.5, Appendix A, and
  Appendix B of `arXiv:2108.12658v1` is formalized inside `namespace Papers.arxiv_2108_12658`.
  Empirical runtime curves, randomized stochastic-block-model Monte Carlo tables, and dataset
  clustering figures in Section 3 are numerical experiments outside the formal theorem scope; the
  mathematical constructions introduced in Section 3 (the bipartite random-walk transition matrix
  `bipartiteWalkMatrix` in Section 3.2 and the optimal-assignment misclassification metric
  `clusterError` in Section 3.5) are formalized in `Papers/arxiv_2108_12658/Defs.lean`.
- **Statement & proof notes**: Minor boundary-condition, sign, constant, and proof-step
  discrepancies in `arXiv:2108.12658v1` (the $n \ge 2$ guard in Lemma 2.12, the sharp constant
  $\epsilon\sqrt{2n}$ vs. $2\epsilon\sqrt{n}$ in Lemma 2.13, the $-v_2$ sign in Remark 2.22, the
  positive scalar prefactor in the left singular vector of Example 2.21 and Appendix A, and the
  blockwise vs. global dangling-node-fix step in the proof of Theorem 2.25) are documented with
  compiling counterexamples and repaired theorems in `## Formalization Notes`.

## Module Map

All paper declarations live in `namespace Papers.arxiv_2108_12658`:

| Module | Paper sections | Main formalized content |
|:--- |:--- |:--- |
| `Papers/arxiv_2108_12658/Defs.lean` | §1.2, §2.1, §2.2, §3.2, §3.5, App. B | Markov Laplacian `laplacian`; dangling node fix `dnf` (Definition 1.3); `IsCompletelyDecoupled` (Definition 2.1), `IsIrreduciblyCompletelyDecoupled`, `IsNearlyDecoupled` (Definition 2.2); `3 × 3` inessential-state counterexample `inessentialExampleMatrix` (Remark 2.3); coupling matrix `couplingMatrix` (Definition 2.4) and `1 - ε` diagonal bound (Remark 2.5); recursive LSV + LIWV specifications `IsLSVLIWVRefine` and `IsLSVLIWVRun` (Algorithm 1, Definition 2.7, Appendix B), invariants, and `isLSVLIWVRun_witness_fin_two`; `8 × 8` Courtois benchmark matrix `courtoisMatrix` (Example 2.10); `bipartiteWalkMatrix` and `clusterError`. |
| `Papers/arxiv_2108_12658/SpectralBounds.lean` | §2.3 | Row-stochastic operator norm bound $\sigma_1(T) \le \sqrt{n}$ and equality characterization (Lemma 2.11); stochastic-difference blowup (Lemma 2.12); stochastic-difference operator norm bounds $2\epsilon\sqrt{n}$ and sharp $\epsilon\sqrt{2n}$ (Lemma 2.13); small Laplacian singular values on nearly decoupled chains (Theorem 2.14); Frobenius distance lower bound $\sigma_{n-1}(I - T) \le \|T - S\|_F$ (Theorem 2.16) and $2k \times 2k$ equality family (Example 2.17). |
| `Papers/arxiv_2108_12658/ClusteringGuarantees.lean` | §2.2, §2.4 | Zero-tolerance left singular vectors and blockwise stationary-distribution proportionality on completely decoupled chains (Remark 2.9); two-block scaled-$\ell^1$ minimization on the nonnegative unit sphere (Lemma 2.19); `(n - m + 2) × (n - m + 2)` coupling matrix block structure (Remark 2.20); large coupling diagonal entry $\ge 1 - \sigma\sqrt{m} \ge 1 - \sigma\sqrt{n}$ (Theorem 2.18); principal-submatrix Perron-root lower bounds (Remark 2.22). |
| `Papers/arxiv_2108_12658/SmallDiagExample.lean` | §2.4 (Example 2.21), App. A | Parametric matrix `smallDiagMatrix`, stochasticity and irreducibility; exact entries of $(I - T)(I - T)^\top$, equitable $3 \times 3$ quotient `smallDiagQuotientMatrix`, and characteristic polynomial factorizations; exact left singular vector, $2 \times 2$ subsystem analysis, prefactor cancellation in $\mu$, and concrete $n = 5$ counterexample `smallDiag_counterexample_fin_five`. |
| `Papers/arxiv_2108_12658/CouplingPerturbation.lean` | §2.5 | Block-diagonal projection `diagBlockMatrix` and substochastic perturbation bounds (Lemma 2.23); blockwise dangling-node-fix direct sum `dnfBlockDirectSum` and stochastic perturbation bounds (Theorem 2.25, Eq. (3)); `IsNearlyDecoupled` consequences, absence of zero rows in $T_{kk}$ for $\delta < 1/n_k$, and $2\delta n^{3/2}$ Laplacian singular-value bound (Remark 2.27). |
| `Papers/arxiv_2108_12658/DanglingNodeFix.lean` | §2.6 | Closest-stochastic-matrix optimality of `dnf` in $\|\cdot\|_\infty$, $\|\cdot\|_2$, and $\|\cdot\|_F$ (Proposition 2.28); principal-submatrix perturbation non-blowup (Lemma 2.29); direct-sum perturbation corollary (Theorem 2.30); iterated nested submatrix identity (Remark 2.31, `dnf_submatrix_dnf_submatrix`). |

## Reusable `PaperLib` Prerequisites

Two general matrix-analysis leaf modules in `PaperLib/Analysis/Matrix/` support the perturbation
and singular-value arguments under standard Lean axioms:

- `PaperLib/Analysis/Matrix/SubmatrixNorms.lean`: submatrix monotonicity for row/column $\ell^1$,
  Frobenius, and Euclidean $\ell^2$ operator norms, together with right-multiplication norm bounds
  for `Matrix.completeConsensus` and `Matrix.consensusProjMatrix`.
- `PaperLib/Analysis/Matrix/SubspaceSingularValue.lean`: Courant–Fischer subspace singular-value
  upper bounds (`LinearMap.singularValues_le_sqrt_card_mul_of_orthonormal`,
  `Matrix.singularValues_toEuclideanLin_sub_le_sqrt_card_mul_of_orthonormal`) and
  orthogonal-to-kernel coercivity
  (`Matrix.singularValues_toEuclideanLin_sub_two_mul_norm_le_of_mulVec_eq_zero`).
