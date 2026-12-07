# Choquet–Sugeno-Like Operator Based on Relation and Conditional Aggregation Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michał Boczek, Ondrej Hutník, and Marek Kaluszka,
*Choquet-Sugeno-like operator based on relation and conditional aggregation operators*
(`arXiv:2102.00064v1`).

## Source & Attribution

- **Title**: *Choquet-Sugeno-like operator based on relation and conditional aggregation operators*
- **Author(s)**: Michał Boczek, Ondrej Hutník, Marek Kaluszka
- **Copyright**: Copyright © 2021 Michał Boczek, Ondrej Hutník, Marek Kaluszka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.00064 (`arXiv:2102.00064v1`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every definition, construction, proposition, theorem, corollary, remark, and worked example in
`main.tex` (`arXiv:2102.00064v1`) is formalized in
`namespace Papers.arxiv_2102_00064` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or conditional conjecture
hypotheses. Where a printed statement requires an additional boundary, diagonal, cardinality, or
monotonicity condition (see `## Formalization Notes` below), both a finite-space counterexample to
the unmodified statement and the sharp repaired theorem are proved.

## Upstream Shared Structures

Connections to upstream shared mathematical structures include:

- unit-interval fuzzy conjunctions (`IsConjunctor`), semicopulas (`IsSemiCopula`), and t-norms (`TNorm.godel`, `TNorm.product`) from `PaperLib.Logic.ManyValued.UnitCopula`;
- the Lovász extension (`lovaszExtension`) from `PaperLib.Optimization.Combinatorial.LovaszExtension`;
- classical Wiener $p$-variation (`ePVariationOn`, `pVariationSeminorm`) from `PaperLib.Analysis.BoundedVariation.PVariation.Basic`;
- bivariate copulas (`ProbabilityTheory.Copula` and `ProbabilityTheory.Copula.cdf`) from `PaperLib.Statistics.Dependence.Copula.Basic`.

## Module Map

All modules are exported through `Papers/arxiv_2102_00064.lean`:

| Module | Sections Covered | Summary |
| :--- | :--- | :--- |
| `Papers/arxiv_2102_00064/Basic.lean` | Sections 2–3 | Measurable sets $\Sigma_0$, monotone measures $\mathbf{M}$, capacities $\mathbf{M}^1$, symmetric measures, signed set functions $\widehat{\mathbf{M}}$, functions $\mathbf{F}$ and $\mathbf{F}^1$, conditional aggregation operators and FCAs ($\mathscr{A}^{\inf}$, $\mathscr{A}^{\sup}$), decomposition systems ($\mathcal{H}_{\text{one}}$, $\mathcal{H}_{\text{part}}$, $\mathcal{H}_{\text{chain}}$, $\mathcal{H}_{\text{sing}}$), relations, and `choquetSugenoOp` with its four-sum split. |
| `Papers/arxiv_2102_00064/Chains.lean` | Sections 3–4 | Finite-space supremum bounds, canonical decreasing chain enumeration (`chainSeq`), chain relations $\mathcal{R}^+$ (`relPlus`) and $\mathcal{R}^-$ (`relMinus`), sorting bijections (`sortingEquiv`), suffix/prefix sets $B_{(i)}$ and $C_{(i)}$, pigeonhole order-statistic bound, Möbius transform and inversion, and dissimilarity functions (`IsDissimilarity`). |
| `Papers/arxiv_2102_00064/SpecialCases.lean` | Sections 2–3 (Ex. 3.1(c), 3.4–3.6) | Symmetric-capacity ratio characterization, `decompChain` on `Fin 2`, measure-domain congruence, upper Sugeno-like operators (`IsConjunctor`/`IsSemiCopula` bridges, Sugeno and Shilkret integrals, repaired $t$-level-set formula + counterexample, sorted maximum), generalized Lebesgue, lower Darboux–Stieltjes, and min-max integrals, and $\mathrm{F}$-decomposition and Pan integrals + `Fin 3` separation example. |
| `Papers/arxiv_2102_00064/DiscreteChoquet.lean` | Intro & Section 3 (Ex. 3.7–3.9) | Equivalence of the four discrete Choquet representations `(1)`–`(4)` and bridge to `lovaszExtension`, generalized Lovász and Owen extensions, subset-complement Choquet representation (`complRel`), and generalized $p$-variation with bridges to `ePVariationOn` and `pVariationSeminorm`. |
| `Papers/arxiv_2102_00064/DifferenceOps.lean` | Section 4 ($\mathfrak{C}_\circ^{\mu, \widehat{\mu}}$) | Difference-based operator $\mathfrak{C}_\circ^{\mu, \widehat{\mu}}$ (`fCCirc`), permutation invariance and off-diagonal counterexample, coincidence theorems with `csChainPlusOp` (including $|X| \ge 3$ unit-capacity characterization and $|X| = 2$ counterexample), and $t$-level-set representations with two-point example. |
| `Papers/arxiv_2102_00064/ReverseDifferenceOps.lean` | Section 4 ($\mathfrak{R}\mathfrak{C}_\circ^{\mu, \widehat{\mu}}$) | Reverse difference-based operator $\mathfrak{R}\mathfrak{C}_\circ^{\mu, \widehat{\mu}}$ (`fRCCirc`), conjugate-measure duality (`dualMonotoneMeasure`), duality-induced chain-operator coincidence characterization, off-diagonal counterexample, and Cauchy-additivity characterizations of diagonal permutation invariance (`fCCircPerm_diag_eq_iff_of_zero_right`, `fRCCircPerm_diag_eq_iff_of_zero_right`). |
| `Papers/arxiv_2102_00064/Dissimilarity.lean` | Section 4 ($\mathfrak{C}_\mu^{\circ, \delta}$, Part 1) | Restricted dissimilarities, $\mathfrak{C}_\mu^{\circ, \delta}$ (`fCDissim`, $d$-Choquet and $\circ$-based discrete Choquet-like integrals), permutation-invariance criteria (including necessity of $0 \circ b = 0$ in `zero_left_of_fCDissimPerm_eq`), `csChainDissimOp`, and two-point coincidence characterizations. |
| `Papers/arxiv_2102_00064/DissimilarityCoincidence.lean` | Section 4 ($\mathfrak{C}_\mu^{\circ, \delta}$, Part 2) | $|X| \ge 3$ coincidence theorems with `csChainDissimOp` (including `Fin 3` counterexample under $0 \circ 0 = 0$ alone), unit-interval corollaries for $d$-Choquet and $\circ$-based Choquet-like integrals, and $t$-level-set representations with two-point example. |
| `Papers/arxiv_2102_00064/PairwiseAndIE.lean` | Section 4 ($\mathfrak{C}_\mu^{(\mathrm{F}_1, \mathrm{F}_2)}$, $\mathfrak{IE}_\mu^{\circ, \mathsf{I}}$) | Pairwise operator $\mathfrak{C}_\mu^{(\mathrm{F}_1, \mathrm{F}_2)}$ (`fCPair`), pairwise $2$-increasing pairs, `ProbabilityTheory.Copula` ($\mathrm{CC}$-integral) and $C_{\mathrm{F}_1 \mathrm{F}_2}$ reductions, coincidence with `csChainPairOp`, $t$-level-set representations, extended interaction operators (`ExtInteractionOp`), $\ell^p$ and Łukasiewicz counterexamples, embedding into conjunctive FCAs, and coincidence of `ieOp` with `choquetSugenoOp`. |
| `Papers/arxiv_2102_00064/Properties.lean` | Section 5 (Part 1) | Canonical kernels `kernelL1`–`kernelL7`, zero-preservation, monotonicity, positive homogeneity, and repaired subadditivity and convexity theorems with `Fin 3` counterexamples and kernel verifications. |
| `Papers/arxiv_2102_00064/Idempotency.lean` | Section 5 (Part 2) | Repaired idempotency characterization and `Fin 2` counterexample, all six kernel specializations (`kernelL1`–`kernelL7`, including `decompSingleton` specialization for $\mathrm{L}_3$, repaired $\mathrm{L}_7$ chain formula, and `Fin 2` counterexample), and a joint non-vacuity witness on `Fin 3` with a non-additive capacity. |

## Formalization Notes

The following eight items document places where a compiled statement in
`main.tex` (`arXiv:2102.00064v1`) requires an additional boundary,
diagonal, cardinality, monotonicity, or index-filter condition under the paper's standing and local
assumptions. In each case, a finite-space counterexample to the unmodified statement and the sharp
repaired theorem are both proved under standard Lean axioms in `namespace Papers.arxiv_2102_00064`:

1. **Example 3.4, Equation `(8)` (`main.tex:334–338`) —
   Boundary condition $\mathrm{F}(t, 0) = 0$ for the $t$-level-set representation.**
   For a general nondecreasing $\mathrm{F} : [0, \infty)^2 \to [0, \infty)$ (unlike semicopulas in
   `[4]`, which satisfy $\mathrm{F}(t, 0) = 0$), thresholds $t > \sup_{x \in X} f(x)$ yield
   $\{f \ge t\} = \emptyset$ and contribute $\mathrm{F}(t, 0)$ to $\sup_{t \ge 0} \mathrm{F}(t,
   \mu(\{f \ge t\}))$. In `Papers/arxiv_2102_00064/SpecialCases.lean`, `ex33_levelSet_ne`
   constructs a `Fin 2` counterexample ($\mathrm{F}(x, z) = \min(x, 1)$, uniform capacity $\mu$,
   $f = 0$) where `upperSugenoOp F μ f = 0` while the $t$-level-set supremum equals $1$;
   `upperSugenoOp_eq_sSup_levelSet` proves equality whenever $\mathrm{F}(t, 0) = 0$ for all
   $t > 0$ (satisfied unconditionally by fuzzy conjunctions and semicopulas in
   `upperSugenoOp_extendUnitOp_eq_sSup_levelSet_of_isConjunctor` and
   `upperSugenoOp_extendUnitOp_eq_sSup_levelSet_of_isSemiCopula`).

2. **Section 4 (`main.tex:482` and `main.tex:656`) — Permutation invariance of
   $\mathfrak{C}_\circ^{\mu, \widehat{\mu}}$ and $\mathfrak{R}\mathfrak{C}_\circ^{\mu, \widehat{\mu}}$
   under $a \circ b = g(a) b$ requires $\widehat{\mu} = \mu$ (and necessity requires $a \circ 0 = 0$).**
   When $\widehat{\mu} \neq \mu$, cross terms $\mu(B_{(i+1)}) - \widehat{\mu}(B_{(i+1)})$ fail to
   telescope across tied values of $f$ even for standard multiplication $a \circ b = a b$ with
   $\mu(X) = \widehat{\mu}(X)$. In `Papers/arxiv_2102_00064/DifferenceOps.lean` and
   `Papers/arxiv_2102_00064/ReverseDifferenceOps.lean`, `ex_line482_fCCircPerm_ne` and
   `ex_line656_fRCCircPerm_ne` exhibit `Fin 2` counterexamples with $\widehat{\mu} \le \mu$ and
   $\mu(X) = \widehat{\mu}(X) = 1$ where the two sorting permutations give values $2$ and $1$;
   `fCCircPerm_diag_eq_of_mul_right` and `fRCCircPerm_diag_eq_of_mul_right` prove sufficiency for
   $\widehat{\mu} = \mu$, and `fCCircPerm_diag_eq_iff_of_zero_right` and
   `fRCCircPerm_diag_eq_iff_of_zero_right` prove the full equivalence on $|X| \ge 2$ when
   $a \circ 0 = 0$ (without $a \circ 0 = 0$, constant operations $a \circ b = c$ are also
   permutation-invariant).

3. **Section 4 (`main.tex:604`) — Unit-capacity coincidence characterization requires $|X| \ge 3$.**
   Under Section 4's standing assumption $|X| \ge 2$ (`main.tex:461`), when $|X| = 2$ every
   capacity satisfies $\mu(X) = 1$, so the two increments $1 - \mu(\{2\})$ and $\mu(\{2\})$ always
   sum to $1$ and do not constrain pairs $(y, z)$ with $y + z < 1$. In
   `Papers/arxiv_2102_00064/DifferenceOps.lean`, `ex_line604_fin_two_not_subadditive` constructs a
   nondecreasing $\circ : [0, 1]^2 \to [0, 1]$ ($a \circ z = \mathbf{1}_{z \ge 1/3}$) achieving
   coincidence on `Fin 2` for all $f \in \mathbf{F}^1$ and all symmetric capacities
   $\widehat{\mu} \le \mu$ while failing subadditivity at $y = z = 1/5$;
   `csChainPlusOp_eq_fCCirc_unitCapacity_iff` proves the sharp equivalence for $|X| \ge 3$.

4. **Section 4, Theorem 4.9 (`main.tex:747–750`), Remark 4.10
   (`main.tex:820–822`), and Corollary `(b)` (`main.tex:828–829`) — Sufficiency requires
   $0 \circ y = 0$ for $y \ge 0$.**
   While necessity (`⇒`) uses only $0 \circ 0 = 0$ (`dissim_subadd_of_csChainDissimOp_eq_fCDissim`),
   sufficiency (`⇐`) evaluates chains with repeated conditional infima
   $\mathsf{A}^{\inf}(f \mid D_i) = \mathsf{A}^{\inf}(f \mid D_{i-1})$ and $\mu(D_i) > 0$,
   contributing $0 \circ \mu(D_i)$. In `Papers/arxiv_2102_00064/DissimilarityCoincidence.lean`,
   `counterexample_tw413_zero_zero` builds a `Fin 3` counterexample satisfying all monotonicity,
   subadditivity, and $0 \circ 0 = 0$ hypotheses on both $[0, \infty)^2$ and $[0, 1]^2$ where
   `fCDissim op (|· - ·|) μ f = 5 / 4` whereas `3 / 2 ≤ csChainDissimOp op (|· - ·|) μ f`;
   `csChainDissimOp_eq_fCDissim_iff` and `csChainDissimOp_abs_eq_fCDissimAbs_iff` prove the sharp
   equivalences under $0 \circ y = 0$ for all relevant $y \ge 0$ (respectively $y \in [0, 1]$).

5. **Section 5, Proposition 5.7 (`main.tex:1134–1138`) — Composition with subadditive
   FCAs requires monotonicity of $\mathrm{L}$ in $(x, y)$ or additivity of $\mathscr{A},
   \widehat{\mathscr{A}}$.**
   Passing from $\mathsf{A}(f + g \mid C) \le \mathsf{A}(f \mid C) + \mathsf{A}(g \mid C)$ through
   $\mathrm{L}$ requires monotonicity of $\mathrm{L}$ in $(x, y)$ (which fails for
   $\mathrm{L}_1(x, y, z, w) = |x - y|$) or additivity of the FCAs. In
   `Papers/arxiv_2102_00064/Properties.lean`, `ex_prop57_not_subadditive` constructs a `Fin 3`
   counterexample with $\mathscr{A} = \widehat{\mathscr{A}} = \mathscr{A}^{\sup}$ and `kernelL1 1`
   where $\mathrm{CS}^{\mathrm{L}_1}(f) = \mathrm{CS}^{\mathrm{L}_1}(g) = 0$ yet
   $\mathrm{CS}^{\mathrm{L}_1}(f + g) = 1$; `choquetSugenoOp_add_le` (monotone $\mathrm{L}$) and
   `choquetSugenoOp_add_le_of_additive` (additive FCAs) prove the repaired statements.

6. **Section 5, Proposition 5.9 (`main.tex:1152–1155`) — Composition with
   convex FCAs requires monotonicity of $\mathrm{L}$ in $(x, y)$ or affinity of $\mathscr{A},
   \widehat{\mathscr{A}}$.**
   By the same mechanism as item 5, in `Papers/arxiv_2102_00064/Properties.lean`,
   `ex_prop59_not_convex` proves for every $p \ge 1$ a `Fin 3` counterexample with
   $\mathscr{A} = \widehat{\mathscr{A}} = \mathscr{A}^{\sup}$ and `kernelL1 p` where
   $\mathrm{CS}^{\mathrm{L}_1}(f) = \mathrm{CS}^{\mathrm{L}_1}(g) = 0$ while
   $\mathrm{CS}^{\mathrm{L}_1}(\tfrac{1}{2} f + \tfrac{1}{2} g) = (1/2)^p > 0$;
   `choquetSugenoOp_convexComb_le` (monotone $\mathrm{L}$) and
   `choquetSugenoOp_convexComb_le_of_affine` (affine FCAs) prove the repaired statements.

7. **Section 5, Proposition 5.11, Equation `(42)` (`main.tex:1174–1184`) — First-sum
   index filter requires $C \neq \emptyset \wedge D \neq \emptyset$.**
   Equation `(42)` filters the first sum by $D \neq \emptyset$ alone (omitting $C \neq \emptyset$,
   unlike Equation `(41)` at `main.tex:1074`), double-counting pairs $(\emptyset, D)$ with
   $D \neq \emptyset$. In `Papers/arxiv_2102_00064/Idempotency.lean`, `ex_prop511_printed_eq35_ne`
   provides a `Fin 2` counterexample where $\mathrm{CS}^{\mathrm{L}}(b \mathbf{1}_X) = b$ for all
   $b \ge 0$ while the printed formula evaluates to $2 \neq 1$ at $b = 1$;
   `choquetSugenoOp_const_eq_iff` proves the sharp equivalence with $C \neq \emptyset \wedge
   D \neq \emptyset$.

8. **Section 5, sixth idempotency specialization (`main.tex:1215–1219`) — Initial $(D_1, \emptyset)$
   term for $\mathrm{L}_7$ along $\mathcal{R}^-$.**
   In $\mathcal{R}^- = \{(D_1, D_0), (D_2, D_1), \dots, (D_l, D_{l-1})\}$ with $D_0 = \emptyset$,
   $\widehat{\mathsf{A}}(b \mathbf{1}_X \mid D_0) = 0$, so the $i = 1$ summand is
   $\mathrm{F}_1(b, \mu(D_1)) - \mathrm{F}_2(0, \mu(D_1))$ rather than
   $\mathrm{F}_1(b, \mu(D_1)) - \mathrm{F}_2(b, \mu(D_1))$. In
   `Papers/arxiv_2102_00064/Idempotency.lean`, `ex_bullet6_printed_L7_ne` shows on `Fin 2` with
   $\mathrm{F}_1(x, z) = \mathrm{F}_2(x, z) = x z$ and uniform capacity $\mu$ that the operator is
   idempotent whereas the printed sum vanishes identically ($0 \neq 1$ at $b = 1$);
   `choquetSugenoOp_kernelL7_relMinus_idempotent_iff` proves the exact equivalence separating the
   initial $(D_1, \emptyset)$ term.
