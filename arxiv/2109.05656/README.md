# Restricted Hidden Cardinality Constraints in Causal Models (`arXiv:2109.05656`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Restricted Hidden Cardinality Constraints in Causal Models* (`arXiv:2109.05656`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

Source: *Restricted Hidden Cardinality Constraints in Causal Models*, by Beata Zjawin, Elie Wolfe, and Robert W. Spekkens (`arXiv:2109.05656`, `example_long.tex`).

- In Proposition 1 (lines 134–140 of `example_long.tex`), the paper relies on its standing convention (lines 128 and 181 of `example_long.tex`) that $r = |Z|$ denotes the *minimum* cardinality of a separating variable $Z$. The formalization states both the minimal-cardinality characterizations (`IsJointProbMatrix.nonnegRank_eq_iff_isLeast_hasCondIndepDecomp`, `IsJointProbMatrix.exists_nonnegFactorization_and_nonnegRank_eq_iff_isLeast`) and the unminimized threshold equivalence (`IsJointProbMatrix.nonnegRank_le_iff_hasCondIndepDecomp`), together with the explicit $2 \times 2$ product example `exists_hasCondIndepDecomp_and_nonnegRank_ne` illustrating that unminimized decompositions can exceed `nonnegRank`.
- In Definition 3 (lines 363–374 of `example_long.tex`), the text writes $\mathrm{dim}(\rho_A) \times \mathrm{dim}(\rho_B)$ for the dimensions of $P_{AB}$ (using the local Hilbert-space dimension symbols from the preceding sentence rather than the outcome-alphabet sizes $|A| \times |B|$). The Lean definitions `HasPsdFactorization` and `psdRank` index matrices over arbitrary finite outcome types `m, n` independently of the inner PSD matrix size `r` and local Hilbert space dimensions `dA, dB`, matching the subsequent $3 \times 3$ Table 1 realization in local dimension $d = 2$.
- Positive marginal conditioning assumptions (`0 < probZ p z`, `0 < probZU p z u`, `0 < marginalProbZ p z`) required for conditional probabilities and expectations to be well-defined are stated explicitly on the corresponding Lean theorems.

## Source & Attribution

- **Title**: *Restricted Hidden Cardinality Constraints in Causal Models*
- **Author(s)**: Beata Zjawin, Elie Wolfe, Robert W. Spekkens
- **Copyright**: Copyright © 2021 Beata Zjawin, Elie Wolfe, Robert W. Spekkens (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.05656 (`arXiv:2109.05656v2`, arXiv math.ST, 2021; revision of EPTCS 343, 2021, pp. 119–131, DOI: `10.4204/EPTCS.343.6`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2109_05656` and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Fully formalized classical theory (Sections 2–5)**:
  - Explicit fork/chain/collider path blocking (`IsPathBlockedBy`, `IsDSeparatedViaBlocking`), its equivalence with `Digraph.DSeparated`, and the directed global Markov bridge for finite Bayesian networks.
  - Entrywise nonnegative matrix factorizations (`HasNonnegRankOneSum`, `HasNonnegMatrixFactorization`), nonnegative rank (`nonnegRank`), finite conditional independence decompositions (`HasCondIndepDecompOn`, `HasCondIndepDecomp`), and Proposition 1.
  - Corollary 1 (Eq. (4)) on arbitrary finite discrete Bayesian networks and arbitrary vertex sets (`nonnegRank_marginalMatrixSet_le_card_of_dSeparated`, `nonnegRank_marginalMatrixTwo_le_card_of_dSeparated`, `nonnegRank_marginalMatrixTwo_le_mul_card_of_dSeparated_pair`), specialized to the common-cause, causal-mediary, and combined DAGs of Fig. 1(a)–(c).
  - Direct-influence witnessing in latent and partially observed common-cause models (Fig. 2(a)–(d)) and full certification of the $3 \times 3$ off-diagonal uniform distribution in Table 1 (`tableOneDist`, `nonnegRank = 3`, impossible in Fig. 2(a) with $|U| = 2$, realized in Fig. 2(b)).
  - Distribution generation protocols: causal-graphical characterizations of randomized correlation complexity (`RCorr`) and one-way randomized communication complexity (`RComm`), proving $R_{\mathrm{corr}}[P] = R_{\mathrm{comm}}[P] = \log_2 \mathrm{rank}_+[P]$, plus the seed–communication cardinality trade-off in Fig. 1(c).
  - Section 5 binary $\{-1, 1\}$ spin formalism (`SpinVal`), Eq. (5) expectation conversion formula, conditional determinism and quantifier-eliminated expectation constraints under $\langle XY \mid Z = z \rangle = 1$, and an explicit $2 \times 2$ witness (`fig2dPerfectCorrWitness`) realized on Fig. 2(d) whose conditional distributions have nonnegative rank at most $2$ for every $z$ yet admit no Fig. 2(c) hidden-confounder realization.
- **Section 6 (Quantum causality & PSD rank)**:
  - Complex and real positive semidefinite rank (`psdRank`, `realPsdRank`), the inequality chain $\mathrm{rank}_{\mathrm{PSD}}[M] \le \mathrm{rank}_{\mathrm{PSD}}^{\mathbb{R}}[M] \le \mathrm{rank}_+[M]$, the shared-entanglement local-POVM correlation model of Fig. 3(a) on finite tensor-product Hilbert spaces $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$ (`Matrix.IsDensityMatrix`, `IsPOVM`, `bornJointMatrix`), the lower bound $\mathrm{rank}_{\mathrm{PSD}}[P] \le \min(d_A, d_B)$, and an explicit $2$-qubit maximally entangled trine-POVM realization of `tableOneDist` (`psdRank = 2 < 3 = nonnegRank`).
  - **Scope note**: All formal definitions, theorems, equations, and separating examples in Sections 2–6 are formalized. Section 6's qualitative motivational prose concerning the Allen–Barrett–Horsman–Lee–Spekkens (2017) direct-sum-of-tensor-products decomposition and the classical-communication circuit Fig. 3(b) (whose graphic file `FigQ.pdf` is not present in the arXiv source archive) contains no formal theorems and is outside the formalization.

## Module Architecture & Section Mapping

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Sec. 2–3 (Definition 2, Eqs. (2)–(3), Proposition 1) | `Papers.arxiv_2109_05656.NonnegPsdRank` | `IsNonnegMatrix`, `HasNonnegRankOneSum`, `HasNonnegMatrixFactorization`, `nonnegRank`, `IsJointProbMatrix`, `HasCondIndepDecompOn`, `IsJointProbMatrix.nonnegRank_le_iff_hasCondIndepDecomp`, `IsJointProbMatrix.nonnegRank_eq_iff_isLeast_hasCondIndepDecomp`, `IsJointProbMatrix.exists_nonnegFactorization_and_nonnegRank_eq_iff_isLeast` |
| Sec. 4 (Table 1), Sec. 6 (Definition 3, Eq. (8)) | `Papers.arxiv_2109_05656.NonnegPsdRank` | `HasPsdFactorization`, `psdRank`, `HasRealPsdFactorization`, `realPsdRank`, `IsNonnegMatrix.psdRank_le_nonnegRank`, `tableOneDist`, `nonnegRank_tableOneDist`, `psdRank_tableOneDist`, `psdRank_tableOneDist_lt_nonnegRank` |
| Sec. 2–3 (Definition 1, Corollary 1, Eq. (4), Fig. 1) | `Papers.arxiv_2109_05656.CausalSeparation` | `IsPathBlockedBy`, `IsDSeparatedViaBlocking`, `isAcyclic_forall_blocked_iff_dSeparated`, `marginalMatrixSet`, `marginalMatrixTwo`, `nonnegRank_marginalMatrixSet_le_card_of_dSeparated`, `nonnegRank_marginalMatrixTwo_le_card_of_dSeparated`, `fig1aDigraph`, `fig1bDigraph`, `fig1cDigraph` |
| Sec. 5 (Eq. (5)) | `Papers.arxiv_2109_05656.SpinExpectation` | `SpinVal`, `spinMonomialExpec`, `prob_eq_spinMonomialExpec_sum`, `prob_eq_spinMonomialExpec_sum_powersetCard`, `prob_eq_spinMonomialExpec_sum_orderEmb` |
| Sec. 5 (Fig. 2(c)–(d), marginals) | `Papers.arxiv_2109_05656.ConfoundedModel` | `ConfoundedFourVar`, `fig2cDigraph`, `fig2dDigraph`, `probZ`, `probZU`, `probXYZ`, `condProbXYGivenZ`, `condExpecXYGivenZ`, `condExpecXGivenZ`, `condExpecYGivenZ`, `exists_cpt_decomposition_of_hasBayesianFactorization_fig2c` |
| Sec. 5 (Eqs. (6)–(7), quantifier-eliminated constraints) | `Papers.arxiv_2109_05656.BinaryConstraints` | `fig2c_condExpecXGivenZU_eq_of_perfectCorr`, `fig2c_deterministic_of_perfectCorr`, `fig2c_condExpecXGivenZ_constraints`, `fig2c_condExpecYGivenZ_constraints`, `fig2dPerfectCorrWitness`, `not_hasBayesianFactorization_fig2cDigraph_witness`, `not_exists_fig2c_extension_fig2dPerfectCorrWitness` |
| Sec. 4 (Fig. 2(a)–(d), `RCorr`/`RComm`, Fig. 1(c)), Sec. 5 bridge, Sec. 6 (Fig. 3(a), Table 1) | `Papers.arxiv_2109_05656.CausalRankBounds` | `fig2aDigraph`, `fig2bDigraph`, `not_exists_fig2a_tableOneDist`, `exists_fig2b_tableOneDist`, `condMarginalMatrixXYGivenZ`, `forall_nonnegRank_condMarginalMatrixXYGivenZ_le_card_U`, `fig2dPerfectCorrWitness_satisfies_rankBound_and_not_fig2c`, `randomizedCorrelationComplexity`, `randomizedCommunicationComplexity`, `IsJointProbMatrix.randomizedCorrelationComplexity_eq_randomizedCommunicationComplexity`, `Matrix.IsDensityMatrix`, `IsPOVM`, `bornJointMatrix`, `psdRank_bornJointMatrix_le_min`, `exists_qubit_bornJointMatrix_eq_tableOneDist`, `quantum_classical_separation_tableOneDist` |
| Umbrella re-export | `Papers.arxiv_2109_05656` | Re-exports all six paper modules |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2109_05656
lake exe axioms --module Papers.arxiv_2109_05656
```
