# `arxiv-2107.04100`: SoS Certification for Symmetric Quadratic Functions and Constrained Boolean Hypercube Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every section and appendix of `arXiv:2107.04100` (`arxiv.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms or unproved hypotheses. All paper declarations reside in `namespace Papers.arxiv_2107_04100`.

## Source & Attribution

- **Title**: *SoS Certification for Symmetric Quadratic Functions and Its Connection to Constrained Boolean Hypercube Optimization*
- **Author(s)**: Adam Kurpisz, Aaron Potechin, Elias Wirth
- **Copyright**: Copyright © 2021 Adam Kurpisz, Aaron Potechin, Elias Wirth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.04100 (`arXiv:2107.04100v1`); DOI: https://doi.org/10.1287/moor.2024.0422; *Mathematics of Operations Research*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture

### Shared `PaperLib` Prerequisites

- `PaperLib.Analysis.OrthogonalPolynomials.ChebyshevExterior`: exterior Rivlin representation and growth bounds, smallest root `chebyshevSmallestRoot`, exterior monotonicity and strict convexity, and Markov-slope quotient bounds for Chebyshev polynomials $T_d$.
- `PaperLib.Optimization.SumOfSquares.MarkovLukacs`: univariate bounded-degree sums of squares (`IsUniBoundedSOS`) and the Markov–Lukács representation theorem on compact intervals `[a, b]` (`intervalSOSCone`).
- `PaperLib.Optimization.SumOfSquares.BooleanHypercube`: Hamming-weight polynomial `hammingWeightPoly`, hypercube ideal and constrained SOS cones (`IsHypercubeIdealSOS`, `IsConstrainedHypercubeSOS`), Reynolds permutation symmetrization (`symmetrizePoly`), falling-factorial certificates, and Boolean complement involution (`complementSubst`).
- `PaperLib.Optimization.SumOfSquares.HypercubeExactness`: multilinear Lagrange interpolation and degree-$|\sigma|$ completeness of constrained Boolean hypercube SOS hierarchies.

### Paper Modules (`Papers/arxiv_2107_04100/`)

| Module | Scope (`arxiv.tex`) | Key Declarations (`Papers.arxiv_2107_04100`) |
| :--- | :--- | :--- |
| `Preliminaries.lean` | Sections 1–2, 3.0 | `hypercubeFeasibleSet`, `cpopOptVal`, `cpopOptVal_eq_sSup_nonnegCone`, `sosOptVal`, `IsExactSoS`, `sosRank`, `IsHypercubeSymmetric`, `chebyshev_sq_bounds_neg_one_sub_div`, `sqfPoly`, `isHypercubeIdealSOS_roots_in_interval_of_sqfPoly`, `mkConstraints`, `scConstraints` |
| `SQFPolyS1.lean` | Section 3.1.1 | `sqfFactorA`, `sqfFactorB`, `sqfPolyG`, `sqfQuotientR1`, `sqfPolyS1`, `sqfFactorA_shift_div_le`, `sqfFactorB_shift_div_le`, `isHypercubeIdealSOS_aeval_sqfPolyS1` |
| `SQFPolyS2.lean` | Section 3.1.2 | `sqfChebyshevH`, `sqfAmplifierP`, `sqfPolyS2`, `exists_isUniBoundedSOS_sqfPolyS2`, `erratum_sqfChebyshevH_k_eq_one`, `erratum_sqfPolyS2_impossible_at_k_eq_one` |
| `SQFCertificate.lean` | Section 3 | `sqf_product_s1_s2_certificate`, `exists_univariate_sqf_lower_approx`, `sqf_isHypercubeIdealSOS_bigO`, `sqf_closer_roots_isHypercubeIdealSOS_bigO`, `sqf_sosRank_empty_le_bigO` |
| `ChebyshevRootBump.lean` | Sections 4–5 shared | `scaledSmallestRoot`, `chebyshevBumpPoly`, `chebyshevBumpQuotient`, `chebyshevBumpPoly_le_min`, `chebyshevBumpPoly_eval_zero_ge`, `eight_le_one_add_sqrt_pow_of_three_mul_sqrt_le`, `eight_le_one_add_sqrt_pow_floor`, `erratum_chebyshevBumpPoly_m_eq_zero` |
| `MinKnapsack.lean` | Section 4 | `mk_exists_symmetric_multiplier`, `mkResidualPoly`, `mk_chebyshevBump_conditions`, `mk_even_roots_factorization`, `mk_residual_simple_root_factorization`, `mk_sosRank_le_bigO`, `mk_sosRank_fin_two_eq`, `erratum_mk_sosRank_not_omega` |
| `SetCoverSQF.lean` | Section 5 | `sc_exists_symmetric_multiplier`, `scSQFBumpS`, `scSQFResidualS0`, `scSQFResidualS0_pos_and_factorization`, `isHypercubeIdealSOS_scSQFResidualS0`, `sc_sosRank_le_bigO`, `erratum_sc_unrepaired_corollary_params` |
| `SetCoverMultipliers.lean` | Appendix A (§A.0–A.1) | `scPolyH1`, `scPolyH2`, `isConstrainedHypercubeSOS_scPolyH1`, `isConstrainedHypercubeSOS_scPolyH2`, `scAppendixP1`, `scAppendixP2`, `isUniBoundedSOS_scAppendixP1`, `isUniBoundedSOS_scAppendixP2` |
| `SetCoverDirect.lean` | Appendix A (§A.1–A.2) | `exists_scAppendixP1_properties`, `exists_scAppendixP2_properties`, `scAppendixResidualF`, `scAppendixResidualF_nonneg`, `exists_scAppendixResidualF_nonneg`, `sc_sosRank_le_bigO_direct` |

## Formalization Notes

Four minor statement discrepancies in `arxiv.tex` (`arXiv:2107.04100`) were identified and resolved with compiling standard-Lean-axioms counterexamples under all standing hypotheses together with sharp repaired statements and all downstream proofs:

1. **`\Omega(\sqrt{n}\log(P))` written for `O(\sqrt{n}\log(P))` in `` (`arxiv.tex:272–274`, `arXiv:2107.04100`)**:
   The surrounding prose (lines 271, 715, and 818) explicitly describes an $O(\sqrt{n}\log(P))$ upper bound on the Min Knapsack SoS rank, whereas line 273 prints `\Omega(\sqrt{n}\log(P))`. For every fixed dimension $n = |\sigma| \ge 1$ and every $P \ge 2$, degree-$n$ completeness of the Boolean hypercube SOS hierarchy gives $\mathrm{sosRank}(\mathrm{MK}_{n,P}) \le n$, which cannot grow as $c\sqrt{n}\log P$ as $P \to +\infty$.
   - **Counterexample**: `Papers.arxiv_2107_04100.erratum_mk_sosRank_not_omega` (`MinKnapsack.lean`).
   - **Sharp repair**: `Papers.arxiv_2107_04100.mk_sosRank_le_bigO` and `Papers.arxiv_2107_04100.mk_sosRank_le_explicit` (`MinKnapsack.lean`), proving the intended $O(\sqrt{|\sigma|}\log P)$ upper bound for all nonempty finite $\sigma$ and all $P \ge 2$.

2. **Boundary case $k = 1$ (and $k = 0$) in `` (`arxiv.tex:619–627`) and `` (`arxiv.tex:630–637`, `arXiv:2107.04100`)**:
   - `` quantifies over $k \in [n]$ and asks for $s_2(x) \ge 1$ on $[k-1, k]$ and $s_2(x) \le n^{-40k}$ on $[2k-1, n]$. At $k = 1$ (for any $n \ge 2$), the intervals intersect at $x = 1$, requiring $1 \le s_2(1) \le n^{-40} < 1$.
   - `` quantifies over $k \in \{0, \dots, \lceil n/2 \rceil\}$ and asserts $H_k(k) \ge 1.5$ (while line 662 of its proof uses $k \ge 2$, and $k = 0$ divides by zero in $\sqrt{n/k}$). At $n = 4$ and $k = 1$, $H_1(1) = T_2(-1)^2 = 1 < 3/2$.
   - **Counterexamples**: `Papers.arxiv_2107_04100.erratum_sqfPolyS2_impossible_at_k_eq_one` and `Papers.arxiv_2107_04100.erratum_sqfChebyshevH_k_eq_one` (`SQFPolyS2.lean`).
   - **Sharp repairs**: `Papers.arxiv_2107_04100.three_halves_le_eval_sqfChebyshevH` and `Papers.arxiv_2107_04100.exists_isUniBoundedSOS_sqfPolyS2` (`SQFPolyS2.lean`) under the sharp guard $2 \le k$. The main Section 3 theorem (`Papers.arxiv_2107_04100.exists_univariate_sqf_lower_approx` and `Papers.arxiv_2107_04100.sqf_isHypercubeIdealSOS_bigO` in `SQFCertificate.lean`) holds unconditionally for all $1 \le k \le |\sigma|$ because at $k = 1$, $q_1(x) = x(x - 1)$ is already a degree-$1$ Boolean hypercube ideal SOS.

3. **Missing $m \ge 1$ guard in `` Part 1 (`arxiv.tex:750–769`, `arXiv:2107.04100`)**:
   With an even natural number $m = 0$, $\tilde{s}_{\alpha,d,0}(x) = \alpha$ is constant, so at $x = 1 \in [1, n]$ one has $\tilde{s}_{\alpha,d,0}(1) = \alpha > 0 = \min\{\frac{\alpha d^2}{n}(1 - 1), \alpha\}$.
   - **Counterexample**: `Papers.arxiv_2107_04100.erratum_chebyshevBumpPoly_m_eq_zero` (`ChebyshevRootBump.lean`).
   - **Sharp repair**: `Papers.arxiv_2107_04100.chebyshevBumpPoly_le_min` and `Papers.arxiv_2107_04100.chebyshevBumpPoly_le_min_and_eval_zero_ge` (`ChebyshevRootBump.lean`) add the sharp guard `1 ≤ m` (while `Papers.arxiv_2107_04100.chebyshevBumpPoly_eval_zero_ge` holds for all `Even m` including `m = 0`).

4. **Stale parameters $\alpha = 1/n, m = 2\lceil\log_2(n)\rceil$ in the Section 5 Residual Corollary (`arxiv.tex:948–951`, `arXiv:2107.04100`)**:
   The immediately preceding Lemma (lines 926–935) and the Corollary's own proof (lines 955–962) use $\alpha = \frac{1}{18n}$ and $m = 2\lceil\log_2(\sqrt{18n})\rceil$. With $\alpha = 1/n$ printed on line 949, at $n = 4$ ($d = 6$, $m = 4$) the polynomial $\tilde{s}_0(x) = (x - 2) - \tilde{s}(x)(3x - 4)$ attains negative values in $(2, 4]$.
   - **Counterexample**: `Papers.arxiv_2107_04100.erratum_sc_unrepaired_corollary_params` (`SetCoverSQF.lean`).
   - **Sharp repair**: `Papers.arxiv_2107_04100.scSQFResidualS0_pos_and_factorization` (`SetCoverSQF.lean`) uses the preceding Lemma's parameters $\alpha = \frac{1}{18n}$, $d = \lfloor 3\sqrt{n} \rfloor$, $m = 2\lceil\log_2(\sqrt{18n})\rceil$ for all $n \ge 3$ (while $n = 2$ has exact Set Cover rank $0$ by `Papers.arxiv_2107_04100.sosRank_scConstraints_fin_two`, yielding `Papers.arxiv_2107_04100.sc_sosRank_le_bigO` for all $|\sigma| \ge 2$).

### Additional Proof & Notation Notes

- `arxiv.tex:584`: writes $e^{m(m+3)/(k-m+1)}$ for $e^{m(m+3)/(k-m-1)}$ inside the proof of ``; the stated conclusion of `` holds verbatim (`Papers.arxiv_2107_04100.sqfFactorA_shift_div_le`).
- `arxiv.tex:918`: writes $\frac{x - 2}{3(n - 1)x - n}$ with a stray `3` in prose when dividing `\eqref{ineq:SCCertificate}` by $(n - 1)x - n$; formalized with the exact denominator $(n - 1)k - n$ in `Papers.arxiv_2107_04100.sc_necessary_values_of_symmetric_multiplier`.
- Non-integer Chebyshev degrees ($\sqrt{n/k}$ in Section 3.1.2, $3\sqrt{n}$ in Sections 4–5, $2\sqrt{n}\log n$ in Appendix A) and division-by-$n$ / $\log n$ degeneracies at $n = 0, 1$ are formalized using integer floors/ceilings and explicit dimension guards (`1 ≤ n` / `2 ≤ Fintype.card σ`).
