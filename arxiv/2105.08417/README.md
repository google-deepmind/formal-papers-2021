# Approximate Solutions of Convex Semi-Infinite Optimization Problems in Finitely Many Iterations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of adaptive discretization algorithms for convex semi-infinite optimization problems and their application to shape-constrained regression, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Approximate solutions of convex semi-infinite optimization problems in finitely many iterations*
- **Authors**: Jochen Schmid and Miltiadis Poursanidis (Fraunhofer Institute for Industrial Mathematics ITWM)
- **Copyright**: Copyright © 2021 Jochen Schmid and Miltiadis Poursanidis (retained by the authors under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2105.08417](https://arxiv.org/abs/2105.08417) (`arXiv:2105.08417v2`, source date 2021-05-18; arXiv `math.OC` (2021); compiled LaTeX source at `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adaptation are provided on an "as-is" basis without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2105_08417/*.lean` and `README.md`) is an AI-generated adaptation that translates and formalizes the mathematical definitions, algorithms, theorems, proofs, examples, and counterexamples of the source preprint into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled-source coverage**: Covers all active compiled definitions, conditions, algorithms, propositions, lemmas, theorems, corollaries, and examples in **Sections 1–6** of `main.tex` (`arXiv:2105.08417v2`, also cited as `arXiv:2105.08417`; sections beyond Section 6 in the source `.tex` are `%`-commented out and excluded from compilation).
- **Main theoretical results**: All main definitions, conditions, propositions, lemmas, theorems, and corollaries of Sections 1–5 hold unconditionally under the paper's stated assumptions. In Section 6, Proposition 6.1 carries the implicit domain-regularity condition `m = 0 ∨ UniqueDiffOn ℝ U` needed to define $C^m(U, \mathbb{R})$ derivatives and norms when $m \ge 1$ (together with nonemptiness of $U$, $V$, and $I$ from Conditions 2.1–2.2), and two illustrative examples (Example 6.2 on well-definedness of coefficient regularization over arbitrary compact $U$, and Example 6.3 on compactness and infinite dimensionality of the $C^{m+1}$ ball in $C^m(U, \mathbb{R})$) require domain/dimension/closure refinements as stated; compiling Lean 4 counterexamples on genuine carriers and sharp repaired formulations are documented under `## Formalization Notes` below.

## Formalization Notes

Compiled source checked: `main.tex` (Sections 1–6, `arXiv:2105.08417v2` / `arXiv:2105.08417`, source date 2021-05-18).

### 1. Non-compactness and dimension hypothesis in Example 6.3 (`main.tex:1356-1366`, `arXiv:2105.08417v2`)

- **Source statement**: For a compact convex set $U \subset \mathbb{R}^d$ with nonempty interior and $R \in (0, \infty)$, the set
  $$V := \{v \in C^{m+1}(U, \mathbb{R}) : \|v\|_{C^{m+1}} \le R\}$$
  is claimed to be a compact subset of $C^m(U, \mathbb{R})$ by the Arzelà–Ascoli theorem, with $\dim \operatorname{span} V = \infty$.
- **Formalization divergence**:
  1. Under the $C^m(U, \mathbb{R})$ norm, $V$ is precompact (bounded and equicontinuous up to order $m$), not closed and therefore not compact, for every $d \ge 1$, $m \ge 0$, and $R > 0$. Smooth approximations of $C^{m,1}$ functions whose $(m+1)$-st derivative has a jump discontinuity belong to $V$ (after rescaling into the ball of radius $R$) and converge in $C^m(U, \mathbb{R})$ to a $C^{m,1} \setminus C^{m+1}$ limit outside $V$.
  2. In $\mathbb{R}^0$, the singleton $U = \{0\}$ is compact and convex with nonempty interior, yet $\mathbb{N}_0^0 = \{0\}$ is finite so $C^m(U, \mathbb{R})$ is $1$-dimensional rather than infinite-dimensional; thus $\dim \operatorname{span} V = \infty$ implicitly requires $d \ge 1$.
- **Lean counterexample**: `Papers.arxiv_2105_08417.not_isClosed_and_not_isCompact_cSucc_ball` (`Papers/arxiv_2105_08417/ShapeRegression.lean`, backed by `ContDiffCompactMap.not_isClosed_cSucc_ball` and `ContDiffCompactMap.not_isCompact_cSucc_ball` in `PaperLib.Analysis.ContDiffSpace.Counterexample`). For every $m : \mathbb{N}$ and $R \ge 3$ on the compact convex interval $U = \{x \in \mathbb{R}^1 : x_0 \in [-1, 1]\}$ (which has nonempty interior), the $m$-fold iterated antiderivative of $u \mapsto \sqrt{u_0^2 + (n+1)^{-1}}$ lies in the $C^{m+1}$ closed ball of radius $R$ and converges in $C^m(U, \mathbb{R})$ to the $m$-fold iterated antiderivative of $u \mapsto |u_0|$, which is not $C^{m+1}$ at $0$.
- **Repaired formalization**: Replacing the $C^{m+1}$ ball by the closed $C^{m,1}$ Lipschitz ball
  $$V_{\mathrm{lip}} := \{v \in C^m(U, \mathbb{R}) : \|v\|_{C^m} \le R \text{ and } D_U^m v \text{ is } R\text{-Lipschitz on } U\}$$
  (`Papers.arxiv_2105_08417.nonparamBall m U R`, backed by `ContDiffCompactMap.lipschitzBall`) yields a closed, convex, compact (`Papers.arxiv_2105_08417.isCompact_nonparamBall`), and infinite-dimensional for `1 ≤ d` (`Papers.arxiv_2105_08417.not_finite_span_nonparamBall`) ansatz space that satisfies `Papers.arxiv_2105_08417.IsSipStrictlyConvex` with $L^2$ regularization (`Papers.arxiv_2105_08417.isSipStrictlyConvex_nonparam`) and admits finite-iteration sequential and simultaneous approximate solutions (`Papers.arxiv_2105_08417.nonparam_algorithms_approxSol`, `Papers.arxiv_2105_08417.nonparam_symmUnitInterval_joint_witness`).

### 2. Well-definedness of polynomial coefficient regularization without interior hypotheses (Example 6.2, `main.tex:1341-1352`, `arXiv:2105.08417v2`)

- **Source statement**: For any compact subset $U \subset \mathbb{R}^d$ and any compact convex $W \subset \mathbb{R}^{\overline{n}}$, setting $V := \{v_w : w \in W\} \subseteq C^m(U, \mathbb{R})$ where $v_w(u) := \sum_{|\alpha| \le n} w_\alpha u^\alpha$, the source defines the strictly convex regularization $\sigma : V \to [0, \infty)$ by $\sigma(v_w) := \varsigma |w|^2$ ($\varsigma > 0$).
- **Formalization divergence**: Under compactness of $U$ alone, the map $w \mapsto v_w|_U$ need not be injective: on degenerate compact domains such as finite sets or singletons, distinct coefficient vectors $w_1 \ne w_2$ with $|w_1|^2 \ne |w_2|^2$ restrict to the exact same function on $U$, so $\sigma(v_w) := \varsigma |w|^2$ is not well-defined as a function on $V \subseteq C^m(U, \mathbb{R})$.
- **Lean counterexample**: `Papers.arxiv_2105_08417.not_injective_polyDegLe_singleton` (`Papers/arxiv_2105_08417/ShapeRegression.lean`) instantiates $d = 1$, $n = 1$, $m = 0$, and the compact singleton $U = \{0\} \subset \mathbb{R}^1$ with $w_1 = 0$ and $w_2(u) = u_0$, proving $w_1 \ne w_2$, `polyDegLeCLM 1 0 U w₁ = polyDegLeCLM 1 0 U w₂`, and $\sum_\alpha w_1(\alpha)^2 \ne \sum_\alpha w_2(\alpha)^2$.
- **Repaired formalization**: Two complementary resolutions are formalized:
  1. Adding the domain non-degeneracy hypothesis `(interior U).Nonempty` yields linear independence of multivariate monomials on $U$ (`ContDiffCompactMap.linearIndependent_monomial`), hence injectivity of `Papers.arxiv_2105_08417.polyDegLeCLM` (`Papers.arxiv_2105_08417.injective_polyDegLeCLM`), so `Papers.arxiv_2105_08417.polyReg` is well-defined, continuous (`Papers.arxiv_2105_08417.continuousOn_polyReg_image`), and strictly convex (`Papers.arxiv_2105_08417.strictConvexOn_polyReg`) on $V$, giving `Papers.arxiv_2105_08417.isSipStrictlyConvex_polyParam` and `Papers.arxiv_2105_08417.polyParam_algorithms_approxSol`.
  2. Optimizing directly over the coefficient space $W \subseteq \mathbb{R}^{\overline{n}}$ (`Papers.arxiv_2105_08417.isSipStrictlyConvex_polyCoeff`) preserves all continuity, strict convexity, and finite-termination properties for arbitrary nonempty compact $U \subset \mathbb{R}^d$ without any interior assumption (carrying `[Fact (m = 0 ∨ UniqueDiffOn ℝ U)]` for the $C^m$ derivative constraints).

### 3. Implicit domain regularity and nonemptiness in Proposition 6.1 (`main.tex:1312-1323`, `arXiv:2105.08417v2`)

- In `ContDiffCompactMap m U ℝ`, the $C^m(U, \mathbb{R})$ norm and continuous/linear partial derivatives `multiIndexDerivWithin` require `m = 0` or `UniqueDiffOn ℝ U` (`[Fact (m = 0 ∨ UniqueDiffOn ℝ U)]`) so that iterated derivatives within $U$ up to order $m$ are uniquely determined; this holds automatically for $m = 0$ (`ContDiffCompactMap.instFactZeroOrUniqueDiffOnZero`) and for convex $U$ with nonempty interior (`ContDiffCompactMap.instFactZeroOrUniqueDiffOnOfConvex`).
- `Papers.arxiv_2105_08417.isSipContinuousOn_scrp_of_locallyLipschitz`, `Papers.arxiv_2105_08417.isSipStrictlyConvex_scrp`, and `Papers.arxiv_2105_08417.isSipStrictlyConvex_scrp_of_locallyLipschitz` (and downstream Section 6 theorems) also take `(hU_ne : U.Nonempty)`, `(hV_ne : V.Nonempty)`, and `(hI_ne : Nonempty I)` as required by Conditions 2.1–2.2 (`Papers.arxiv_2105_08417.IsSipContinuousOn`, `Papers.arxiv_2105_08417.IsSipStrictlyConvex`).

### 4. Minor typographical and proof-presentation notes (`arXiv:2105.08417v2`)

- In Section 1 (`main.tex:242`), the display for $F_{-\varepsilon}(Y^*)$ prints $y \in Y$ as a minor typographical slip for $y \in Y^*$ (matching `main.tex:238`); the formalization uses $y \in Y^*$.
- In Proposition 6.1 (`main.tex:1314`), $\psi_i : \mathbb{R} \times \mathbb{R}^{\overline{m}} \to \mathbb{R}$ is a minor typographical slip for $\mathbb{R}^d \times \mathbb{R}^{\overline{m}} \to \mathbb{R}$ matching $u \in U \subset \mathbb{R}^d$.
- In the proof of Theorem 5.2 (`main.tex:1135, 1141, 1218`), lines 1135 and 1141 repeat $f(\hat{x}^k) > f(\check{x}^k) + \delta/2$ where Algorithm 5.1 specifies $\le$, and Step 2 (line 1218) invokes Corollary 3.5 directly on $(\check{x}^{k_l})$ even though Algorithm 5.1 does not check the non-termination sign condition for $\check{x}^{k_l}$. Theorem 5.2 itself holds unconditionally: the formalization establishes convergence of $(\check{x}^{k_l})$ via `Papers.arxiv_2105_08417.tendsto_unique_min_of_coreAlgo_zero_aux`, which omits the unused sign test.

## Module Structure

| Paper section | Lean module | Main results |
| :--- | :--- | :--- |
| Sections 1–2 | [`Preliminaries.lean`](Papers/arxiv_2105_08417/Preliminaries.lean) | `IsSipApproxSol`, `IsAuxApproxMax`, `IsSipContinuous`, `IsSipContinuousOn`, `IsSipStrictlyConvex`, Propositions 2.3–2.4, Corollary 2.5, Example 2.6 |
| Section 3 | [`CoreAlgorithm.lean`](Papers/arxiv_2105_08417/CoreAlgorithm.lean) | `coreRetainSet`, `IsCoreAlgoStep`, `IsCoreAlgoNontermSeq`, `IsCoreAlgoTrace`, `IsCoreParamValid`, Lemma 3.3, Lemma 3.4, Corollaries 3.5–3.6, `isCoreAlgoTrace_term_approxSol` |
| Section 4 | [`SequentialAlgorithm.lean`](Papers/arxiv_2105_08417/SequentialAlgorithm.lean) | `IsFeasFiniteTrace`, Lemma 4.3, `IsSeqAlgoTrace`, Theorem 4.4 (incl. explicit Lipschitz stopping index and trace existence), Corollary 4.5 |
| Section 5 | [`SimultaneousAlgorithm.lean`](Papers/arxiv_2105_08417/SimultaneousAlgorithm.lean) | `IsSimultAlgoTrace`, Theorem 5.2 (`simultAlgo_terminates_approxSol`), constructive trace existence and concrete witness |
| Section 6 | [`ShapeRegression.lean`](Papers/arxiv_2105_08417/ShapeRegression.lean) | `scrpObj`, `scrpConstraint`, Proposition 6.1, `polyDegLeCLM`, `polyReg`, Example 6.2 + singleton witness, `nonparamBall`, `l2Reg`, Example 6.3 + $C^{m+1}$ counterexample |
| Sections 4–6 integration | [`Applications.lean`](Papers/arxiv_2105_08417/Applications.lean) | End-to-end sequential & simultaneous termination on general, polynomial, and $C^{m,1}$ regression, plus joint infinite-dimensional witness |

Supporting general-purpose infrastructure in the repository:
- `PaperLib.Optimization.SemiInfinite` (`Basic.lean`, `Restricted.lean`, `ConvergenceRate.lean`, `LocalReduction.lean`): feasible sets, Slater strict feasibility, attainment on arbitrary topological vector spaces, modulus-of-continuity rate, and Lipschitz/quasiconvex witnesses.
- `PaperLib.Analysis.ContDiffSpace` (`Basic.lean`, `Completeness.lean`, `ArzelaAscoli.lean`, `Counterexample.lean`): Banach spaces `ContDiffCompactMap m U F`, multi-index partial derivatives with $\binom{m+d}{d}$ cardinality, completeness, Arzelà–Ascoli compactness for $C^{m,1}$ balls, non-compactness of $C^{m+1}$ balls in $C^m$, and infinite dimensionality.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system \
  Papers.arxiv_2105_08417.Preliminaries \
  Papers.arxiv_2105_08417.CoreAlgorithm \
  Papers.arxiv_2105_08417.SequentialAlgorithm \
  Papers.arxiv_2105_08417.SimultaneousAlgorithm \
  Papers.arxiv_2105_08417.ShapeRegression \
  Papers.arxiv_2105_08417.Applications
```
