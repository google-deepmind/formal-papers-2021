# Projections onto Hyperbolas or Bilinear Constraint Sets in Hilbert Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Projections onto hyperbolas or bilinear constraint sets in Hilbert spaces* (`arXiv:2112.02181`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Infinite-Dimensionality Hypothesis in Proposition 2.1 (`BLW.tex`, lines 854–861)

- **Source statement (`arXiv:2112.02181`, `BLW.tex:854-861`)**: Proposition 2.1 states without a dimension hypothesis on the real Hilbert space $X$ that the bilinear constraint set $C_\gamma = \{(x, y) \in X \times X \mid \langle x, y \rangle = \gamma\}$ is not closed in the weak topology on $X \times X$ and satisfies $\overline{C_\gamma}^{\mathrm{weak}} = X \times X$.
- **Note**: In a finite-dimensional real Hilbert space $X$, the weak topology on $X \times X$ coincides with the norm topology. Since $C_\gamma$ is norm-closed, it is also weakly closed when $\dim X < \infty$, and its weak closure equals $C_\gamma$ rather than $X \times X$. The proof in `BLW.tex:867` explicitly invokes the assumption that $X$ is infinite-dimensional to extract an orthonormal sequence $(e_n)_{n \in \mathbb{N}}$ in $\operatorname{span}\{x, y\}^\perp$, whereas the corresponding hypothesis in the proposition statement (`BLW.tex:855`) was omitted in the compiled text.
- **Counterexample (`ErrataCounterexample.lean`)**: On the one-dimensional real Hilbert space $X = \mathbb{R}$ with $\gamma = 1 \neq 0$, the set $C_1 = \{(x, y) \in \mathbb{R} \times \mathbb{R} \mid xy = 1\}$ is closed in `WeakSpace ℝ (ℝ × ℝ)` (`isClosed_weakSpace_bilinearSet_real_one`), and $(0, 0)$ does not lie in its weak closure (`zero_notMem_closure_weakSpace_bilinearSet_real_one`, `closure_weakSpace_bilinearSet_real_one_ne_univ`).
- **Amended formalization (`GeneralProperties.lean`)**: Adding the standing hypothesis from the proof (`hinf : ¬ FiniteDimensional ℝ X`), both conclusions hold for every $\gamma \in \mathbb{R}$ (`closure_weakSpace_bilinearSet_eq_univ` and `not_isClosed_weakSpace_bilinearSet`).

### 2. Nontriviality Hypothesis in Proposition 3.3 (`BLW.tex`, Section 3.1)

- **Source statement (`arXiv:2112.02181`, Proposition 3.3)**: For $\gamma > 0$ and every $(\tilde{u}_0, \tilde{v}_0) \in X \times X$, the hyperbola projection problem has a solution, i.e., $P_{\tilde{C}_\gamma}(\tilde{u}_0, \tilde{v}_0) \neq \varnothing$.
- **Note**: In the trivial (zero-dimensional) Hilbert space $X = \{0\}$, every $(u, v) \in X \times X$ satisfies $\|u\|^2 - \|v\|^2 = 0 \neq 2\gamma$ when $\gamma > 0$, so $\tilde{C}_\gamma = \varnothing$ and hence $P_{\tilde{C}_\gamma}(0, 0) = \varnothing$.
- **Formalization (`Hyperbola.lean`)**: `nonempty_projSet_hyperbolaSet` includes the explicit `[Nontrivial X]` typeclass hypothesis to exclude the degenerate zero space $X = \{0\}$.

## Source & Attribution

- **Title**: *Projections onto hyperbolas or bilinear constraint sets in Hilbert spaces*
- **Author(s)**: Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
- **Copyright**: Copyright © 2021 Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.02181 (`arXiv:2112.02181v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

For a real Hilbert space $X$ and a nonzero scalar $\gamma \neq 0$, the paper analyzes the set-valued metric projection $P_{C_\gamma} : X \times X \rightrightarrows X \times X$ onto the bilinear constraint set
$$C_\gamma := \{(x, y) \in X \times X \mid \langle x, y \rangle = \gamma\}$$
with respect to the Euclidean product norm $\|(x, y)\|_2 = \sqrt{\|x\|^2 + \|y\|^2}$, via $\pi/4$-rotation to the hyperbola
$$\tilde{C}_\gamma := \{(u, v) \in X \times X \mid \|u\|^2 - \|v\|^2 = 2\gamma\}.$$

All formalizable definitions, propositions, lemmas, and theorems in `BLW.tex` (`arXiv:2112.02181`) are formalized under standard Lean axioms, anchored to `VariationalAnalysis.nearestPts` on `WithLp 2 (X × X)`, `VariationalAnalysis.IsProxRegularAt`, `TauCeti.charIndicator`, and `WeakSpace ℝ (X × X)`. Two minor implicit space assumptions (infinite-dimensionality in Proposition 2.1 and nontriviality in Proposition 3.3) are documented in `## Formalization Notes`, with a compiling counterexample for Proposition 2.1 in `ErrataCounterexample.lean`.

## Section-to-Module Map

| Source Section (`BLW.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 & §3.1 (Eq. (2), Def. 3.1, Prop. 3.2) | [`Defs.lean`](Papers/arxiv_2112_02181/Defs.lean) | `bilinearSet`, `hyperbolaSet`, `quadObj`, `projSet`, `rotOp`, `projSet_hyperbolaSet_eq_smul`, `projSet_bilinearSet_eq_rotOp`, `secularFun`, `secularRoot`, `existsUnique_secularFun_eq_zero` |
| §2 (Props. 2.1–2.2) | [`GeneralProperties.lean`](Papers/arxiv_2112_02181/GeneralProperties.lean) | `isClosed_bilinearSet`, `closure_weakSpace_bilinearSet_eq_univ`, `not_isClosed_weakSpace_bilinearSet`, `isProxRegularAt_bilinearSet`, `exists_nhds_projSet_singleton_monotone_lipschitz` |
| §3 (Prop. 3.3, Lemma 3.4, Prop. 3.5, Thms. 3.7–3.9) | [`Hyperbola.lean`](Papers/arxiv_2112_02181/Hyperbola.lean) | `nonempty_projSet_hyperbolaSet`, `exists_kkt_of_mem_projSet_hyperbolaSet_one`, `abs_lt_one_of_kkt_of_mem_projSet_hyperbolaSet_one`, `kkt_formulas_of_mem_projSet_hyperbolaSet_one`, `projSet_hyperbolaSet_one_of_ne_zero`, `projSet_hyperbolaSet_one_zero_left`, `projSet_hyperbolaSet_one_zero_right_of_ge`, `projSet_hyperbolaSet_one_zero_right_of_lt`, `projSet_hyperbolaSet_pos_of_ne_zero`, `projSet_hyperbolaSet_pos_zero_left`, `projSet_hyperbolaSet_pos_zero_right_of_ge`, `projSet_hyperbolaSet_pos_zero_right_of_lt` |
| §4 & §5 (Thms. 4.1, 5.1, 5.2) | [`BilinearProj.lean`](Papers/arxiv_2112_02181/BilinearProj.lean) | `projSet_bilinearSet_pos_of_ne_pm`, `projSet_bilinearSet_pos_neg_self`, `projSet_bilinearSet_pos_self_of_ge`, `projSet_bilinearSet_pos_self_of_lt`, `projSet_hyperbolaSet_neg_of_ne_zero`, `projSet_hyperbolaSet_neg_zero_right`, `projSet_hyperbolaSet_neg_zero_left_of_ge`, `projSet_hyperbolaSet_neg_zero_left_of_lt`, `projSet_bilinearSet_neg_of_ne_pm`, `projSet_bilinearSet_neg_self`, `projSet_bilinearSet_neg_neg_self_of_ge`, `projSet_bilinearSet_neg_neg_self_of_lt` |
| §2 counterexample & non-vacuity checks | [`ErrataCounterexample.lean`](Papers/arxiv_2112_02181/ErrataCounterexample.lean) | `isClosed_weakSpace_bilinearSet_real_one`, `zero_notMem_closure_weakSpace_bilinearSet_real_one`, `closure_weakSpace_bilinearSet_real_one_ne_univ`, `intendedDomain_nonempty_bilinearSet_euclidean`, `intendedDomain_infiniteDim_weakClosure_lp2` |
