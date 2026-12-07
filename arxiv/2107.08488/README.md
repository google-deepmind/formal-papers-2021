# A Note on the Article *"On Exploiting Spectral Properties for Solving MDP with Large State Space"* (`arXiv:2107.08488v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of D. Maran, *"A note on the article 'On Exploiting Spectral Properties for Solving MDP with Large State Space'"*, `arXiv:2107.08488v1`. Every sound definition, lemma, theorem, and proof estimate from the compiled preprint (`Sections 1–3`) is proved under **standard Lean axioms** on canonical `Mathlib` and `PaperLib` carriers, while three not valid as stated compiled claims (`Proposition 2.2`, `Proposition 3.1`, and the concluding asymptotic convergence rate claim) are formally refuted under standard Lean axioms without conditional wrappers, accompanied by repaired sufficient hypotheses and exact MDP policy-value recovery.

## Formalization Notes

The notes below record three compiled claims in D. Maran, *"A note on the article 'On Exploiting
Spectral Properties for Solving MDP with Large State Space'"*, `arXiv:2107.08488v1`
(`main.tex`), that fail as stated, together with standard-Lean-axioms (`propext`, `Classical.choice`,
`Quot.sound`) refutations (with zero conditional `(hFalse : ...) → ...` wrappers) and explicit
counterexamples on genuine `Matrix`, `Matrix.rowStochastic`, `Matrix.IsOrthonormalCols`,
`Matrix.orthogonalGroup`, and `ProbabilityTheory.MarkovDecisionProcess` carriers in
[Errata.lean](Papers/arxiv_2107_08488/Errata.lean), standing-hypothesis non-vacuity proofs, and sharp
repaired theorems in [SpectralRadius.lean](Papers/arxiv_2107_08488/SpectralRadius.lean) and
[SpectralValueIteration.lean](Papers/arxiv_2107_08488/SpectralValueIteration.lean).

---

### 1. Rectangular Orthonormal Compression vs. Orthogonal Similarity (Section 2, Proposition 2.2)

- **Source location**: `main.tex:143–146` (`arXiv:2107.08488v1`, Section 2,
  Proposition 2.2):
  > Given a matrix $A \in \mathbb{R}^{n \times n}$ and an orthogonal matrix $U \in \mathbb{R}^{n \times k}$, we have
  > $$\rho(A) = \rho(U^T A U).$$
- **Note**:
  When $k = n$ and $U \in O(n)$ is square orthogonal ($U^T U = I_n$ and $U U^T = I_n$), orthogonal
  similarity preserves the spectrum and hence $\rho(U^T A U) = \rho(A)$. However, in the setting of
  the paper ($U_K \in \mathbb{R}^{n \times K}$ with orthonormal columns $U_K^T U_K = I_K$ and
  $K < n$), $U^T A U$ is a principal compression of $A$ to a $K$-dimensional subspace rather than a
  similarity transform, and $\rho(U^T A U) = \rho(A)$ fails in **both** directions for every pair
  $1 \le k < n$:
  1. **Strict decrease ($\rho(U^T P U) < \rho(P)$)**: Take $n = 2$, $K = 1$, the row-stochastic
     matrix
     $$P = \begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix}, \qquad U = \begin{pmatrix} 0 \\ 1 \end{pmatrix}.$$
     Here $P \in \mathrm{rowStochastic}(\mathbb{R}, \mathrm{Fin}\,2)$ with $\|P\|_\infty = 1$ and
     $\rho(P) = 1$, and $U^T U = (1) = I_1$, while $U^T P U = (0)$, so $\rho(U^T P U) = 0 < 1 = \rho(P)$.
     More generally, for every $1 \le k < n$, taking $P_{ij} = \mathbf{1}_{j=0}$ and $U$ supported on
     coordinates $1, \dots, k$ gives row-stochastic $P$ with $\|P\|_\infty = 1$, $U^T U = I_k$, and
     $\rho(U^T P U) = 0 < 1 = \rho(P)$.
  2. **Strict increase ($\rho(A) < \rho(U^T A U)$)**: Take $n = 2$, $K = 1$, the nilpotent matrix
     $$A = \begin{pmatrix} 0 & 4 \\ 0 & 0 \end{pmatrix}, \qquad U = \begin{pmatrix} 3/5 \\ 4/5 \end{pmatrix}.$$
     Here $A^2 = 0$, so $\rho(A) = 0$, and $U^T U = ((3/5)^2 + (4/5)^2) = I_1$, while
     $U^T A U = (48/25)$, so $\rho(U^T A U) = 48/25 > 0 = \rho(A)$. Likewise, for every $1 \le k < n$,
     embedding the $2 \times 2$ row-stochastic matrix $P_{ij} = \mathbf{1}_{j=1}$ with first column
     of $U$ equal to $(3/5, 4/5, 0, \dots, 0)^T$ yields row-stochastic $P$ with $\|P\|_\infty = 1$,
     $U^T U = I_k$, and $\rho(U^T P U) \ge 28/25 > 1 = \rho(P)$.
- **Formal refutations and adjusted formulations**:
  - Formal refutations and counterexamples in [Errata.lean](Papers/arxiv_2107_08488/Errata.lean):
    `Papers.arxiv_2107_08488.not_prop_base`,
    `Papers.arxiv_2107_08488.not_prop_base_rowStochastic`,
    `Papers.arxiv_2107_08488.exists_perronRoot_compression_lt`,
    `Papers.arxiv_2107_08488.exists_perronRoot_compression_gt`,
    `Papers.arxiv_2107_08488.counterexampleBaseDecrease_spec`, and
    `Papers.arxiv_2107_08488.counterexampleBaseIncrease_spec`.
  - Downstream results not formalized (depend on Proposition 2.2): the general unrestricted
    statement of Proposition 3.1 (`main.tex:171–173`) and the general unrestricted concluding
    asymptotic convergence rate equality (`main.tex:204`), both formally refuted below.
  - Amended theorems in [SpectralRadius.lean](Papers/arxiv_2107_08488/SpectralRadius.lean):
    - Square orthogonal congruence: `Papers.arxiv_2107_08488.perronRoot_orthogonal_equiv_conj` and
      `Papers.arxiv_2107_08488.perronRoot_orthogonalGroup_conj` ($\rho(U^T A U) = \rho(A)$ when both
      $U^T U = I_\kappa$ and $U U^T = I_\iota$).
    - Invariant subspace compression: `Papers.arxiv_2107_08488.perronRoot_compression_le_of_invariant`
      ($\rho(U^T A U) \le \rho(A)$ when $U^T U = I_\kappa$ and $A U = U (U^T A U)$) and
      `Papers.arxiv_2107_08488.perronRoot_compression_eq_of_invariant_dominant` ($\rho(U^T A U) = \rho(A)$
      when $\mathrm{range}(U_{\mathbb{C}})$ is $A$-invariant and contains a dominant eigenvector of $A$).
    - General Euclidean and symmetric compression bounds:
      `Papers.arxiv_2107_08488.perronRoot_compression_le_l2OpNorm` ($\rho(U^T A U) \le \|A\|_2$) and
      `Papers.arxiv_2107_08488.perronRoot_compression_le_of_isSymm` ($\rho(U^T A U) \le \rho(A)$ when
      $A = A^T$).

---

### 2. Convergence of Algorithm (2) for Non-Square Projections or Negative $\alpha$ (Section 3, Proposition 3.1)

- **Source location**: `main.tex:171–173` (`arXiv:2107.08488v1`, Section 3,
  Proposition 3.1, proof at `main.tex:174–196`; see also Section 1, `main.tex:130`):
  > The iterative method in algorithm (2) transform domain converges for every $\alpha < 1$
- **Note**:
  Two distinct hypotheses are required for the argument in lines 174–196 to succeed:
  1. **Non-negativity (or $|\alpha| < 1$) on $\alpha$**: Line 172 writes $\alpha < 1$ without a lower
     bound $\alpha \ge 0$ (even though the Abstract, line 121, and Section 1, line 130, specify
     $\alpha \in [0, 1)$, and lines 184–194 take $\sqrt{\alpha}$). For $\alpha = -2 < 1$ on $n = K = 1$
     with $P = (1)$, $U = (1) \in O(1)$, and $c = (1)$, Algorithm (2) produces divergent partial sums
     $\tilde{V}^{(k)} = \sum_{i=0}^{k-1} (-2)^i$.
  2. **Spectral contraction of the compressed matrix $U_K^T P_\mu U_K$ when $K < n$**: Because line 177
     invokes Proposition 2.2 to deduce $\rho(U_K^T P_\mu U_K) = \rho(P_\mu) \le \|P_\mu\|_\infty = 1$,
     that inequality fails for non-symmetric row-stochastic matrices $P_\mu$ with $K < n$, even on
     genuine `ProbabilityTheory.MarkovDecisionProcess` instances with discount factor
     $\alpha \in [0.95, 1)$. Specifically, take $n = 2$, $K = 1$,
     $$P_\mu = \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}, \qquad U_1 = \begin{pmatrix} 3/5 \\ 4/5 \end{pmatrix}, \qquad c = \begin{pmatrix} 1 \\ 1 \end{pmatrix}.$$
     Here $P_\mu$ is row-stochastic with $\|P_\mu\|_\infty = 1$ and $U_1^T U_1 = I_1$, yet
     $$U_1^T P_\mu U_1 = \left(\frac{28}{25}\right), \qquad \rho(U_1^T P_\mu U_1) = \frac{28}{25} > 1.$$
     For every discount factor $\alpha \in (25/28, 1)$—including $\alpha = 19/20 = 0.95 \in [0.95, 1)$
     from Section 1—we have $\frac{28}{25}\alpha > 1$ (specifically $\frac{133}{125} > 1$ at
     $\alpha = 0.95$), and Algorithm (2) diverges:
     $$\tilde{V}_\mu^{(k)} = \left(\frac{7}{5} \sum_{i=0}^{k-1} \left(\frac{28}{25}\alpha\right)^i\right) \to +\infty.$$
- **Formal refutations, non-vacuity, and adjusted formulations**:
  - Formal refutations in [Errata.lean](Papers/arxiv_2107_08488/Errata.lean):
    `Papers.arxiv_2107_08488.not_prop_3_1_mdp` (full `ProbabilityTheory.MarkovDecisionProcess`
    quantified statement across universe levels with `1 ≤ K < |S|`, `‖P_μ‖_∞ = 1`, `α ∈ [0.95, 1)`,
    and `U.IsOrthonormalCols`),
    `Papers.arxiv_2107_08488.not_prop_3_1_on_Ico`,
    `Papers.arxiv_2107_08488.not_prop_3_1_of_lt_one`,
    `Papers.arxiv_2107_08488.counterexampleMdp_spec`, and
    `Papers.arxiv_2107_08488.counterexampleProp3_not_tendsto`.
  - Downstream results not formalized (depend on Proposition 3.1): none beyond the unrestricted
    concluding asymptotic convergence rate claim (`main.tex:204`), which is directly refuted below.
  - Standing-hypothesis non-vacuity:
    `Papers.arxiv_2107_08488.prop_3_1_hypotheses_nonvacuous` (jointly inhabited on the `3`-state
    non-symmetric `witnessMdp` with `K = 2`) and
    `Papers.arxiv_2107_08488.prop_3_1_counterexample_hypotheses_nonvacuous` (on the `2`-state
    `counterexampleMdp`).
  - Amended theorems in [SpectralValueIteration.lean](Papers/arxiv_2107_08488/SpectralValueIteration.lean):
    - General spectral-radius criterion: `Papers.arxiv_2107_08488.spectralValueIter_tendsto_of_perronRoot_lt_one`
      and Maran's absolute series convergence theorems
      `Papers.arxiv_2107_08488.spectralValueIter_abs_summable_of_perronRoot_le_one` and
      `Papers.arxiv_2107_08488.spectralValueIter_norm_sum_le_of_perronRoot_le_one`.
    - Sufficient conditions for all $\alpha \in [0, 1)$ (and $|\alpha| < 1$):
      1. $P_\mu$-invariance of $\mathrm{range}(U_K)$ (`P * U = U * (Uᵀ * P * U)`):
         `Papers.arxiv_2107_08488.spectralValueIter_tendsto_of_invariant`,
         `Papers.arxiv_2107_08488.spectralValueIter_tendsto_mdp_of_invariant_eq`, and
         `Papers.arxiv_2107_08488.lift_spectralValueIter_tendsto_mdpPolicyValue`;
      2. Euclidean contractivity $\|P_\mu\|_2 \le 1$ (including doubly stochastic and symmetric
         row-stochastic $P_\mu$):
         `Papers.arxiv_2107_08488.spectralValueIter_tendsto_of_l2OpNorm_le_one`,
         `Papers.arxiv_2107_08488.spectralValueIter_tendsto_of_doublyStochastic`,
         `Papers.arxiv_2107_08488.spectralValueIter_tendsto_of_rowStochastic_isSymm`, and
         `Papers.arxiv_2107_08488.spectralValueIter_tendsto_mdp_of_isSymm`;
      3. Full orthogonal transform domain $U_n \in O(n)$:
         `Papers.arxiv_2107_08488.spectralValueIter_tendsto_of_orthogonalGroup`.

---

### 3. Asymptotic Convergence Rate Equality for Algorithm (2) (Section 3, Line 204)

- **Source location**: `main.tex:204` (`arXiv:2107.08488v1`, Section 3,
  concluding discussion following Theorem 3.2):
  > Thus, since, as stated before, $\rho(U_K^T P_\mu U_K) = \rho(P_\mu)$, there is no difference
  > between the asymptotic speed of convergence with respect to $k$ between the regular value
  > iteration method and the one of algorithm (2).
- **Note**:
  Because $\rho(U_K^T P_\mu U_K)$ need not equal $\rho(P_\mu)$ when $K < n$, the Gelfand asymptotic
  contraction rates $\lim_{k \to \infty} \|(\alpha U_K^T P_\mu U_K)^k\|_2^{1/k} = |\alpha|\rho(U_K^T P_\mu U_K)$
  and $\lim_{k \to \infty} \|(\alpha P_\mu)^k\|_2^{1/k} = |\alpha|\rho(P_\mu)$ need not agree. On
  `counterexampleMdp` (`n = 2`, `K = 1`, $\alpha = 19/20$), the compressed asymptotic rate is
  $133/125 > 1$, whereas the full value-iteration rate is $19/20 < 1$.
- **Formal refutations and adjusted formulations**:
  - Formal refutations in [Errata.lean](Papers/arxiv_2107_08488/Errata.lean):
    `Papers.arxiv_2107_08488.not_asymptotic_rate_eq` and
    `Papers.arxiv_2107_08488.counterexampleMdp_asymptotic_rate_ne`.
  - Downstream results not formalized (depend on `main.tex:204`): none (end of Section 3).
  - Repaired special-case equalities in [SpectralValueIteration.lean](Papers/arxiv_2107_08488/SpectralValueIteration.lean):
    `Papers.arxiv_2107_08488.asymptotic_rate_eq_of_orthogonalGroup` ($U \in O(n)$) and
    `Papers.arxiv_2107_08488.asymptotic_rate_eq_of_invariant_stationary` ($P_\mu$-invariant
    $\mathrm{range}(U_K)$ containing the all-ones stationary vector $\mathbf{1}$), both instantiated
    on the non-degenerate `3 × 3` non-symmetric `witnessMdp` (`Papers.arxiv_2107_08488.witnessMdp_spec`).

## Source & Attribution

- **Title**: A note on the article *"On Exploiting Spectral Properties for Solving MDP with Large State Space"*
- **Author**: D. Maran
- **Copyright**: Copyright © 2021 D. Maran (retained by the original author under CC BY 4.0)
- **Source**: [arXiv:2107.08488](https://arxiv.org/abs/2107.08488) (`arXiv:2107.08488v1`, submitted 2021-07-18; latest arXiv version `v1`; no DOI assigned)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: In accordance with Section 5 of the CC BY 4.0 license ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the source preprint and this adapted formalization are provided as-is without warranties of any kind.
- **Modifications and Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2107_08488.lean` and `Papers/arxiv_2107_08488/`, including this `README.md`) is an AI-generated adaptation of D. Maran's preprint `arXiv:2107.08488v1`. All sound definitions, theorems, and proofs were translated into Lean 4 on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, and three unguarded claims in the preprint are formally refuted under standard Lean axioms alongside explicit counterexamples and repaired sufficient hypotheses.
- **Non-Endorsement**: No endorsement by, or affiliation with, the original author (D. Maran) is implied.

---

## Scope

- **Canonical carriers reused**: `Matrix.perronRoot`, `Matrix.perronRoot_eq_one_of_mem_rowStochastic`, `Matrix.isUnit_one_sub_of_perronRoot_lt_one`, `Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one`, `Matrix.l2OpNorm`, `Matrix.linftyOpNorm`, `Matrix.IsOrthonormalCols`, `Matrix.IsSchurStable`, `Matrix.rowStochastic`, `doublyStochastic`, `Matrix.orthogonalGroup`, `ProbabilityTheory.MarkovDecisionProcess`, and `ProbabilityTheory.IsMDPTransitionKernel` (`mdpPolicyTransitionMatrix`, `mdpPolicyCost`, `mdpPolicyValue`).
- **Compiled TeX coverage (`arXiv:2107.08488v1`, Sections 1–3)**:
  - **Definition 2.1** (`main.tex:136–140`, Spectral radius $\rho(A)$): represented via `Matrix.perronRoot A` and characterized as the maximum modulus of eigenvalues in `spectrum ℂ (A.map Complex.ofReal)` (`norm_le_perronRoot_of_mem_spectrum`, `exists_mem_spectrum_norm_eq_perronRoot`, `exists_eigenvector_norm_eq_perronRoot`).
  - **Proposition 2.2** (`main.tex:143–146`, $\rho(A) = \rho(U^T A U)$): refuted in general rectangular scope (`not_prop_base`, `not_prop_base_rowStochastic`, `exists_perronRoot_compression_lt`, `exists_perronRoot_compression_gt`), and proved in all valid special regimes: square orthogonal congruence (`perronRoot_orthogonal_equiv_conj`, `perronRoot_orthogonalGroup_conj`), $A$-invariant subspace compression (`perronRoot_compression_le_of_invariant`, `perronRoot_compression_eq_of_invariant_dominant`), Euclidean norm bound (`perronRoot_compression_le_l2OpNorm`), and symmetric compression (`perronRoot_compression_le_of_isSymm`).
  - **Proposition 2.3** (`main.tex:150–153`, $\rho(A) < 1 \iff \lim_k A^k = 0$): proved in full in both Schur-stability (`perronRoot_lt_one_iff_isSchurStable`) and matrix-power limit (`perronRoot_lt_one_iff_tendsto_pow_zero`) forms, together with resolvent series convergence (`tendsto_sum_pow_of_perronRoot_lt_one`).
  - **Algorithm (2) and Proposition 3.1** (`main.tex:160–196`): Algorithm (2) bridged to `ProbabilityTheory.MarkovDecisionProcess` and `ProbabilityTheory.IsMDPTransitionKernel` via `spectralValueIter`, `spectralValueIter_eq_sum`, `stateMatrix_mem_rowStochastic`, `linftyOpNorm_stateMatrix`, and `spectralValueIter_mdpPolicy_eq`; Maran's absolute series convergence (`spectralValueIter_abs_summable_of_perronRoot_le_one`) and uniform geometric bound $\frac{M}{1 - \sqrt{\alpha}} \|c\|_2$ (`spectralValueIter_norm_sum_le_of_perronRoot_le_one`) proved in full; repaired convergence and exact lifted `mdpPolicyValue` recovery proved for $P_\mu$-invariant subspaces, $\|P_\mu\|_2 \le 1$ (doubly stochastic and symmetric row-stochastic $P_\mu$), and square orthogonal $U_n \in O(n)$; unrestricted Proposition 3.1 refuted on genuine MDPs and matrices (`not_prop_3_1_mdp`, `not_prop_3_1_on_Ico`, `not_prop_3_1_of_lt_one`).
  - **Theorem 3.2 (Gelfand's Formula) and Asymptotic Rate** (`main.tex:200–204`): Gelfand's formula proved in full for both `Matrix.l2OpNorm` and `Matrix.linftyOpNorm` (`tendsto_l2OpNorm_pow_one_div`, `tendsto_linftyOpNorm_pow_one_div`, `gelfand_formula`); unrestricted rate equality refuted (`not_asymptotic_rate_eq`, `counterexampleMdp_asymptotic_rate_ne`) while valid special cases (`asymptotic_rate_eq_of_orthogonalGroup`, `asymptotic_rate_eq_of_invariant_stationary`) and a non-degenerate `3`-state non-symmetric MDP witness (`witnessMdp`, `witnessMdp_spec`) are proved.

---

## Module Architecture

| Module | Contents | Source Reference |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2107_08488/Defs.lean) | `Matrix.l2OpNorm`/`Matrix.linftyOpNorm` norm bridges, `Matrix.IsOrthonormalCols` isometry/contraction lemmas, complex eigenvalue & norm characterizations of `Matrix.perronRoot`, `MarkovDecisionProcess`/`IsMDPTransitionKernel` bridges, and `spectralValueIter` recurrence + closed-form sum | Section 2 (Def. 2.1), Section 3 (Alg. (2)) |
| [SpectralRadius.lean](Papers/arxiv_2107_08488/SpectralRadius.lean) | Gelfand's formula (`Matrix.l2OpNorm` and `Matrix.linftyOpNorm`), square orthogonal congruence, invariant-subspace & symmetric compression bounds, and Schur stability $\rho(A) < 1 \iff A^k \to 0$ | Section 2 (Props. 2.2, 2.3), Section 3 (Thm. 3.2) |
| [SpectralValueIteration.lean](Papers/arxiv_2107_08488/SpectralValueIteration.lean) | Maran's absolute series summability & uniform bound, fixed-point convergence, repaired Prop. 3.1 convergence regimes, lifted `mdpPolicyValue` recovery, special-case asymptotic rate equalities, and `3 × 3` non-symmetric `witnessMdp` | Section 3 (Prop. 3.1 & rate analysis) |
| [Errata.lean](Papers/arxiv_2107_08488/Errata.lean) | Standard-Lean-axioms refutations (`not_prop_base`, `not_prop_base_rowStochastic`, `exists_perronRoot_compression_lt`, `exists_perronRoot_compression_gt`, `not_prop_3_1_mdp`, `not_prop_3_1_on_Ico`, `not_prop_3_1_of_lt_one`, `not_asymptotic_rate_eq`) and standing-hypothesis non-vacuity (`prop_3_1_hypotheses_nonvacuous`, `prop_3_1_counterexample_hypotheses_nonvacuous`) | Section 2 (Prop. 2.2), Section 3 (Prop. 3.1, line 204) |
| [../arxiv_2107_08488.lean](Papers/arxiv_2107_08488/) | Umbrella module re-exporting the formalization | `arXiv:2107.08488v1` |
