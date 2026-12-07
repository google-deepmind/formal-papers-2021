# Tight Quasi-Symmetric Designs (`arXiv:2101.01946v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter J. Cameron, *Tight quasi-symmetric designs* (`arXiv:2101.01946v1`).

## Formalization Notes

Source: Peter J. Cameron, *Tight quasi-symmetric designs* (`arXiv:2101.01946v1`, `main.tex`).

All three items below are minor boundary-condition or sign discrepancies in the compiled preprint. Each has a formal counterexample proved under standard Lean axioms in `Papers/arxiv_2101_01946/ExamplesAndErrata.lean` and a sharp amended statement proved in the main development.

### 1. Proposition 2 (`main.tex:55–58`): missing block-size condition $k \ge 4$ for the forward equality implication

- **Printed statement**: "A quasi-symmetric design on $v$ points has at most $\binom{v}{2}$ blocks, with equality if and only if it is a $4$-design." (Earlier at `main.tex:31–32`, a $t$-design is defined to have a *non-zero* constant number of blocks containing each $t$-subset.)
- **Note**: For $k \in \{2, 3\}$, a complete family of all $k$-subsets can be a quasi-symmetric $2$-design with exactly $\binom{v}{2}$ blocks, yet no block can contain a $4$-subset (so the constant count of blocks containing a given $4$-subset is $0$, not a non-zero constant):
  - At $v = 6, k = 2$, the family of all $2$-subsets of `Fin 6` is a quasi-symmetric $2$-$(6, 2, 1)$ design (intersection sizes $\{0, 1\}$, degree $2$) with $\binom{6}{2} = 15$ blocks, but is not a $4$-design. Formalized in `Papers.arxiv_2101_01946.counterexample_prop2_literal_fin6_k2`.
  - At $v = 5, k = 3$, the family of all $3$-subsets of `Fin 5` is a quasi-symmetric $2$-$(5, 3, 3)$ design (intersection sizes $\{1, 2\}$, degree $2$) with $\binom{5}{2} = 10$ blocks, but is not a $4$-design. Formalized in `Papers.arxiv_2101_01946.counterexample_prop2_literal_fin5_k3`.
- **Formalization**:
  - Unconditionally (for all $k$), $|\mathcal{B}| = \binom{v}{2}$ implies that every $4$-subset of $V$ lies in the same number of blocks (`Papers.arxiv_2101_01946.proposition_two_const_four_subsets`).
  - Under the sharp condition `4 ≤ k`, this constant is strictly positive, yielding the full equivalence `#B = v.choose 2 ↔ ∃ l₄, B.IsTDesign 4 v k l₄` (`Papers.arxiv_2101_01946.proposition_two`).

### 2. Theorem 1 (`main.tex:39–44`, quoting Delsarte 1973, Theorem 5.21): missing boundary conditions $k + e \le v$ and $2s \le k$

- **Printed statement**: If $\mathcal{B}$ is a set of $k$-subsets of a $v$-element set of degree $s$ and strength $t$ with $e = \lfloor t/2 \rfloor$, then $\binom{v}{e} \le |\mathcal{B}| \le \binom{v}{s}$, and equality holds in one bound if and only if it holds in the other.
- **Note**: In the Johnson scheme $J(v, k)$, Delsarte's original hypotheses require $k + e \le v$ (equivalently $e \le \min(k, v - k)$) for the lower bound and $2s \le k$ for the upper-to-lower equality implication:
  - Without $k + e \le v$: on `Fin 5` with $k = 4$, the family of all $4$-subsets has strength $t = 4$ ($e = 2$), degree $s = 1$, and $|\mathcal{B}| = 5 < 10 = \binom{5}{2}$. Formalized in `Papers.arxiv_2101_01946.counterexample_thm1_lower_bound_fin5_k4`.
  - Without $2s \le k$ (even when $k + e \le v$ holds): on `Fin 6` with $k = 2$, the family of all $2$-subsets has strength $t = 2$ ($e = 1$, so $k + e = 3 \le 6$), degree $s = 2$, and $|\mathcal{B}| = 15 = \binom{6}{2} = \binom{v}{s}$, yet $|\mathcal{B}| \ne 6 = \binom{6}{1} = \binom{v}{e}$. Formalized in `Papers.arxiv_2101_01946.counterexample_thm1_equality_fin6_k2`.
- **Formalization**: The full inequalities and tightness equivalence hold under `k + t / 2 ≤ v` and `2 * designDegree B ≤ k` (`Papers.arxiv_2101_01946.theorem_one`). The upper bound `#B ≤ v.choose (designDegree B)` holds unconditionally (`Papers.arxiv_2101_01946.delsarte_upper_bound`), and the lower bound and lower-to-upper tightness hold under `k + t / 2 ≤ v` alone (`Papers.arxiv_2101_01946.delsarte_lower_bound`, `Papers.arxiv_2101_01946.delsarte_tight_lower_imp_upper`).

### 3. Proof of (a) (`main.tex:99`): sign typo in the `V₁` block-graph eigenvalue

- **Printed formula**: In `main.tex:99`, the eigenvalue of the block graph $\Gamma$ on the $(v - 1)$-dimensional eigenspace $V_1$ is printed as $(r - \lambda - k - x)/(y - x)$.
- **Note**: From $N^\top N = (k - x)I + (y - x)A + xJ$ and $N^\top N w = (r - \lambda)w$ on $V_1$ (where $J w = 0$), solving for $A w$ gives
  $$(y - x) A w = (r - \lambda - (k - x)) w = (r - \lambda - k + x) w,$$
  so the eigenvalue is $(r - \lambda - k + x)/(y - x)$ (with $+x$, not $-x$).
  On the quasi-symmetric $2$-$(5, 3, 3)$ design of all $3$-subsets of `Fin 5` ($r = 6, \lambda = 3, k = 3, x = 1, y = 2$), the nonzero vector $w = g_0 - g_1 \in V_1$ satisfies $A w = (+1) w$, whereas $(r - \lambda - k - x)/(y - x) = -1$. Formalized in `Papers.arxiv_2101_01946.counterexample_blockGraph_eigenvalue_typo_fin5_k3`.
- **Formalization**: The corrected eigenvalue formula `((r - l - k + x) / (y - x))` is proved in `Papers.arxiv_2101_01946.blockGraph_adjMatrix_on_blockV1` and used in the proof of Goethals–Seidel strong regularity (`Papers.arxiv_2101_01946.blockGraph_isStronglyRegular`) and Part (a) of Proposition 2 (`Papers.arxiv_2101_01946.quasiSymmetric_card_le_choose_two`). Note that this corrected `V₁` eigenvalue is non-negative (`≥ 0`), not necessarily strictly positive: it vanishes, for example, on the affine plane `AG(2, 3)` (`v = 9, k = 3, l = 1, r = 4, x = 0, y = 1`, giving `(4 - 1 - 3 + 0) / (1 - 0) = 0`). The invertibility of `Mᵀ M` in Proof of (a) is unaffected because its eigenvalue on `V₁` simplifies to `((k - x) * (k - y) + (y + x - 1) * (r - l)) / 2`, which is strictly positive directly from `k - x > 0`, `k - y > 0`, `y ≥ 1`, and `r - l > 0` (`Papers.arxiv_2101_01946.pairBlockIncidence_mulVec_injective`).

## Source & Attribution

- **Title**: *Tight quasi-symmetric designs*
- **Author(s)**: Peter J. Cameron
- **Copyright**: Copyright © 2021 Peter J. Cameron (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.01946v1 (`arXiv:2101.01946v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, theorem, and proof argument in `main.tex` is formalized in `namespace Papers.arxiv_2101_01946` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or external conjecture assumptions.
- All results are stated on canonical `Mathlib` and `PaperLib` carriers: `Finset.IsTDesign` / `Finset.IsBIBD` (`PaperLib.Combinatorics.BlockDesign.TDesign`), `SimpleGraph.johnsonGraph V 2` (`PaperLib.Combinatorics.SimpleGraph.Kneser`), and `SimpleGraph.IsStronglyRegular` (`PaperLib.Combinatorics.DistanceRegular.EdgeRegular`).
- Three minor boundary/sign discrepancies in the compiled preprint (`main.tex:39-44`, `main.tex:55-58`, and `main.tex:99`) are documented with public counterexamples and sharp amended statements in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2101_01946.lean`: top-level umbrella importing all modules below.
- `Papers/arxiv_2101_01946/Defs.lean`: pairwise intersection sizes `intersectionSizes`, design degree `designDegree`, design strength `HasStrength`, quasi-symmetric designs `IsQuasiSymmetricDesign`, block graph `blockGraph`, triangular graph `triangularGraph` (`SimpleGraph.johnsonGraph V 2`), incidence matrices `pairBlockIncidence` (`M`), `pointBlockIncidence` (`N`), `pointPairIncidence` (`K`), `subsetBlockIncidence` (`W_{e,B}`), point indicator vectors `pairPointIndicator` (`f_x`) and `blockPointIndicator` (`g_x`), and basic BIBD / parameter identities.
- `Papers/arxiv_2101_01946/DelsarteBounds.lean`: self-contained proof of Theorem 1 (Delsarte 1973, Theorem 5.21): Ray-Chaudhuri–Wilson lower bound `delsarte_lower_bound`, polynomial upper bound `delsarte_upper_bound`, tightness equivalences `delsarte_tight_lower_imp_upper` and `delsarte_tight_upper_imp_isTDesign`, and the combined statement `theorem_one` under the sharp boundary conditions `k + t / 2 ≤ v` and `2 * s ≤ k`.
- `Papers/arxiv_2101_01946/BlockGraph.lean`: spectral decomposition `blockSpace_decomp` into `blockV0`, `blockV1`, `blockV2`; block-graph regularity `blockGraph_isRegularOfDegree`; eigenvalues on `blockV1` (`blockGraph_adjMatrix_on_blockV1`, correcting the sign typo in `main.tex:99`) and `blockV2` (`blockGraph_adjMatrix_on_blockV2`); Goethals–Seidel strong regularity `blockGraph_isStronglyRegular`; the matrix identity `pairBlockIncidence_transpose_mul` for `Mᵀ M`; injectivity of `M` (`pairBlockIncidence_mulVec_injective`); and Proof of Part (a) of Proposition 2 (`quasiSymmetric_card_le_choose_two`).
- `Papers/arxiv_2101_01946/TriangularEigenspaces.lean`: triangular-graph eigenspaces `pairV0`, `pairV1`, `pairV2` and decomposition `pairSpace_decomp`; incidence identities for `K` (`pointPairIncidence_mul_transpose`, `pointPairIncidence_transpose_mul`); Proof of Part (b) of Proposition 2 expressing `M Mᵀ` as a linear combination of `I`, `A_{T(v)}`, and `J` (`pairBlockIncidence_mul_transpose_eq_linear_comb`); unconditional constancy of `4`-subset counts (`proposition_two_const_four_subsets`); forward direction under `4 ≤ k` (`proposition_two_isFourDesign`); reverse direction (`card_ge_choose_two_of_isFourDesign`, `proposition_two_of_isFourDesign`); and combined **Proposition 2** (`proposition_two`).
- `Papers/arxiv_2101_01946/ExamplesAndErrata.lean`: joint non-vacuity witnesses (`tight_example_fin6_k4` for the complete `4`-subset design on `Fin 6`, and `non_tight_quasiSymmetric_ag23` for the affine plane `AG(2, 3)` on `ZMod 3 × ZMod 3`) together with public counterexamples establishing the sharpness of the boundary hypotheses and eigenvalue sign correction in `## Formalization Notes`.

## Statement Correspondence

| Paper reference (`main.tex`) | Lean declaration (`Papers.arxiv_2101_01946.*`) | Notes |
| --- | --- | --- |
| Degree, strength, $t$-design (`28–34`) | `intersectionSizes`, `designDegree`, `HasStrength` | Built on `Finset.IsTDesign` |
| Theorem 1 / Delsarte (`39–44`) | `theorem_one`, `delsarte_lower_bound`, `delsarte_upper_bound`, `delsarte_tight_lower_imp_upper`, `delsarte_tight_upper_imp_isTDesign` | Sharp hypotheses `k + t / 2 ≤ v`, `2 * s ≤ k` (`## Formalization Notes` Item 2) |
| Quasi-symmetric design (`52`) | `IsQuasiSymmetricDesign` | `B.IsBIBD v k l ∧ designDegree B = 2` |
| Proposition 2 (`55–58`) | `proposition_two`, `quasiSymmetric_card_le_choose_two`, `proposition_two_const_four_subsets`, `proposition_two_isFourDesign`, `proposition_two_of_isFourDesign` | Sharp hypothesis `4 ≤ k` for non-zero $4$-design constant (`## Formalization Notes` Item 1) |
| Block graph & Goethals–Seidel (`69–72`) | `blockGraph`, `blockGraph_isStronglyRegular` | Proved directly via spectral quadratic identity |
| Triangular graph & $M$ (`74–80`) | `triangularGraph`, `pairBlockIncidence` | Canonical `SimpleGraph.johnsonGraph V 2` |
| Proof of (a): eigenvalues & $M^\top M$ (`96–114`) | `blockGraph_adjMatrix_on_blockV1`, `blockGraph_adjMatrix_on_blockV2`, `pairBlockIncidence_transpose_mul`, `pairBlockIncidence_mulVec_injective`, `quasiSymmetric_card_le_choose_two` | Corrects sign typo in `main.tex:99` (`## Formalization Notes` Item 3) |
| Proof of (b): eigenspaces & $MM^\top$ (`116–140`) | `pairSpace_decomp`, `pairBlockIncidence_mul_transpose_eq_linear_comb`, `proposition_two_const_four_subsets` | Follows Cameron's duality argument on $V_i$ and $U_i$ |
