# Formalization of `arXiv:2104.03070v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Nilay Değirmen, *Some Fixed-Circle Results in $C^*$-Algebra Valued Metric Spaces*, `arXiv:2104.03070v1` (`math.FA`, 2021-04-07).

## Source & Attribution

- **Title**: *Some Fixed-Circle Results in C-Algebra Valued Metric Spaces*
- **Author(s)**: Nilay Değirmen
- **Copyright**: Copyright © 2021 Nilay Değirmen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.03070 (`arXiv:2104.03070v1`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, theorems, proposition, remarks, and illustrative examples in the paper are formalized inside `namespace Papers.arxiv_2104_03070` on canonical shared carriers (`Mathlib` `CStarAlgebra`, `StarOrderedRing`, `Matrix`, `MeasureTheory.Lp`, `TauCeti` `MeasureTheory.Lp.multiplicationOperator`, and `PaperLib.Topology.MetricSpace.CStarMetricExt`). Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

Several statements in the source manuscript omit technical hypotheses or definitions (norm convergence of bounded antitone sequences in $\mathcal{A}_+$ and an explicit definition of $\mathcal{A}_+$-valued lower semicontinuity in Theorem 3, completeness of $(X, \mathcal{A}, d)$ in Theorem 4 and Example 9, ambient $\mathbb{R}^2$ vs $[-1, 1]^2$ domain boundaries in Examples 7 and 12, and nonemptiness/maximality of the fixed circle in Theorems 9–11). Each such discrepancy is documented with a compiling counterexample and a sharp repaired theorem in [Formalization Notes](#formalization-notes).

## Shared Carrier & Module Map

- Shared library carrier: [`PaperLib/Topology/MetricSpace/CStarMetricExt.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/MetricSpace/CStarMetricExt.lean) (`CStarMetric.CStarValuedMetricSpace`, `CStarMetric.CStarValuedMetricSpace.inducedMetricSpace`, `CStarMetric.CStarValuedMetricSpace.circle`, `CStarMetric.IsFixedCircle`, `CStarMetric.discreteMetric`).
- Module directory: [`Papers/arxiv_2104_03070/`](Papers/arxiv_2104_03070/) (`Papers.arxiv_2104_03070`).
- [`CStarOrderContractions.lean`](Papers/arxiv_2104_03070/CStarOrderContractions.lean): Definition 1, properties (i)–(vii), Definition 2, and fixed-point Theorems 1–4 (Banach, Chatterjea, Caristi, Ćirić).
- [`FixedCircleExistence.lean`](Papers/arxiv_2104_03070/FixedCircleExistence.lean): Definitions 3–4, radial energy `(2.1)`, fixed-circle existence Theorems 5–8, and geometric Remarks 1–4.
- [`FixedCircleUniqueness.lean`](Papers/arxiv_2104_03070/FixedCircleUniqueness.lean): Proposition 1, fixed-circle uniqueness Theorems 9–11, Remark 5 cross-combinations, and sharp counterexamples for nonemptiness and maximality.
- [`MatrixProductExamples.lean`](Papers/arxiv_2104_03070/MatrixProductExamples.lean): $M_2(\mathbb{C})$ and $\mathbb{C} \times \mathbb{C}$ metric constructions, circle computations, and existence/sharpness examples (Examples 2–4, 6–9, 11–18).
- [`FunctionSpaceExamples.lean`](Papers/arxiv_2104_03070/FunctionSpaceExamples.lean): multiplication-operator $C^*$-algebra valued metric on $(L^\infty([0, 1]; \mathbb{R}), \mathcal{B}(L^2([0, 1]; \mathbb{C})), d)$ and explicit circle/fixed-circle constructions (Examples 1, 5, 10).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2104_03070/ErrataCounterexamples.lean): compiling counterexamples on genuine $C^*$-algebra valued metric spaces backing every item in [Formalization Notes](#formalization-notes).
- [Formalization Notes](#formalization-notes): statement discrepancies and formalization notes for `arXiv:2104.03070v1`.

## Formalization Notes

Notes on statement discrepancies identified while formalizing Nilay Değirmen, *Some Fixed-Circle Results in $C^*$-Algebra Valued Metric Spaces* (`arXiv:2104.03070v1`, `main.tex`). All counterexamples below compile in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`ErrataCounterexamples.lean`](Papers/arxiv_2104_03070/ErrataCounterexamples.lean) and [`FixedCircleUniqueness.lean`](Papers/arxiv_2104_03070/FixedCircleUniqueness.lean).

### 1. Caristi's Theorem in General $C^*$-Algebra Valued Metric Spaces (Theorem 3, `main.tex:432–440`)

- **Compiled statement**: Assumes a complete $C^*$-algebra valued metric space $(X, \mathbb{A}, d)$ and a map $\varphi \colon X \to \mathbb{A}_+$ described as lower semicontinuous such that $d(x, Tx) \preceq \varphi(x) - \varphi(Tx)$ for all $x \in X$, concluding $T$ has a fixed point.
- **Discrepancy**: In an infinite-dimensional unital $C^*$-algebra $\mathbb{A}$ — including infinite-dimensional monotone-complete $C^*$-algebras and von Neumann algebras such as $\ell^\infty(\mathbb{N}, \mathbb{C})$ — norm-bounded decreasing sequences in $\mathbb{A}_+$ need not converge in the operator-norm topology (monotone completeness yields order infima, and von Neumann algebras yield strong-operator limits, rather than norm limits; e.g., $u_n = \mathbf{1}_{[n, \infty)} \in \ell^\infty(\mathbb{N}, \mathbb{C})_+$ satisfies $\|u_n - u_m\|_\infty = 1$ for $n \ne m$). Consequently, even when $\varphi$ is continuous for the induced metric topology and the norm topology on $\mathbb{A}$ and satisfies $\varphi(x) \succeq 0$, the Caristi descent inequality does not force $T$ to have a fixed point (indeed, the discrete construction below also refutes the unguarded claim over $\ell^\infty(\mathbb{N}, \mathbb{C})$).
- **Counterexample**: `Papers.arxiv_2104_03070.caristi_general_cstar_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2104_03070/ErrataCounterexamples.lean) takes $X = \mathbb{N}$ with the complete $C(\mathbb{N} \cup \{\infty\}, \mathbb{C})$-valued metric $d(m, n) = \mathbf{1}_{[\min(m, n), \max(m, n))}$, continuous potential $\varphi(n) = \mathbf{1}_{[n, \infty]} \succeq 0$, and $T(n) = n + 1$, which satisfies $d(n, Tn) \preceq \varphi(n) - \varphi(Tn)$ for all $n \in \mathbb{N}$ yet has no fixed point.
- **Repaired formalization**: `caristi_fixedPoint_of_monotone_tendsto` in [`CStarOrderContractions.lean`](Papers/arxiv_2104_03070/CStarOrderContractions.lean) adds norm convergence of bounded antitone sequences in $\mathbb{A}_+$ (satisfied by $\mathbb{C}$ and finite-dimensional $C^*$-algebras such as $M_n(\mathbb{C})$) and formalizes $\mathbb{A}_+$-valued lower semicontinuity of $\varphi$ as sequential order-lower-semicontinuity (whenever $u_n \to x$ and $\varphi(u_n) \to l$ in norm, $\varphi(x) \preceq l$, which is equivalent to classical lower semicontinuity when $\mathbb{A} = \mathbb{C}$), proving existence of a fixed point via Zorn's lemma.

### 2. Completeness Hypothesis in Ćirić's Quasi-Contraction Theorem (Theorem 4, `main.tex:447–458`)

- **Compiled statement**: States that if $(X, \mathbb{A}, d)$ is a $C^*$-algebra valued metric space and $T \colon X \to X$ satisfies $d(Tx, Ty) \preceq A^* u(x, y) A$ with $\|A\| < 1$, then $T$ has a unique fixed point in $X$ (omitting completeness of $(X, \mathbb{A}, d)$).
- **Discrepancy**: Without completeness of $X$, a Banach/Ćirić contraction need not have a fixed point.
- **Counterexample**: `Papers.arxiv_2104_03070.ciric_without_completeness_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2104_03070/ErrataCounterexamples.lean) takes $X = (0, 1) \subseteq \mathbb{R}$, $\mathbb{A} = \mathbb{C}$, $d(x, y) = |x - y|$, $T(x) = x/2$, and $A = 3/4$, satisfying $\|A\| < 1$ and $d(Tx, Ty) \preceq A^* d(x, y) A$ for all $x, y \in X$ with no fixed point in $X$.
- **Repaired formalization**: `ciric_quasiContraction_unique_fixedPoint` in [`CStarOrderContractions.lean`](Papers/arxiv_2104_03070/CStarOrderContractions.lean) assumes `[CompleteSpace X]` (with respect to the induced real metric $D(x, y) = \|d(x, y)\|$) and proves existence and uniqueness of the fixed point.

### 3. Domain Boundary on $[-1, 1]^2$ (Examples 7 and 12, `main.tex:776–793`, `1132–1159`)

- **Compiled statement**: Uses the space $X = [-1, 1] \times [-1, 1]$ from Example 3 (`main.tex:305–344`) with center $x_0 = (-1/2, 0)$ and radius $r = (1, 1)$, listing four circle points including $(-3/2, \pm 1)$ (Example 7) and mapping points to $(-3/2, \pm 2)$, $(1/2, \pm 2)$, and $(1, 5)$ via a self-mapping $T \colon X \to X$ (Example 12).
- **Discrepancy**: Points with first coordinate $-3/2$ or second coordinate $\pm 2, 5$ do not belong to $[-1, 1]^2$. On $[-1, 1]^2$, the circle $C_{(-1/2, 0), (1, 1)}^{C^*}$ has only two elements $\{(1/2, -1), (1/2, 1)\}$, and $T$ fails to be a self-mapping of $[-1, 1]^2$; all four points and the self-mapping property hold in the ambient space $\mathbb{R}^2$.
- **Counterexample & Repair**: `square_domain_circle_and_map_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2104_03070/ErrataCounterexamples.lean) (and `example7_not_mem_box`, `example12_codomain_not_in_box` in [`MatrixProductExamples.lean`](Papers/arxiv_2104_03070/MatrixProductExamples.lean)) verify these membership failures, while `example7_circle_box`, `example7_circle_real2`, `example12Map`, and `example14_*` formalize both the exact $[-1, 1]^2$ circle and the full $\mathbb{R}^2$ statements.

### 4. Non-Completeness of $(\mathbb{R}, M_2(\mathbb{R}), d)$ with Exponential Distance (Example 9, `main.tex:866–877`)

- **Compiled statement**: Claims that $(\mathbb{R}, M_2(\mathbb{R}), d)$ with $d(x, y) = \mathrm{diag}(|e^x - e^y|, \alpha |e^x - e^y|)$ is a *complete* $C^*$-algebra valued metric space.
- **Discrepancy**: The sequence $x_n = -n$ satisfies $d(x_n, x_m) = \mathrm{diag}(|e^{-n} - e^{-m}|, \alpha |e^{-n} - e^{-m}|) \to 0$ as $n, m \to \infty$, so $(x_n)$ is Cauchy, whereas $e^{x_n} \to 0 \notin e^{\mathbb{R}} = (0, \infty)$; hence $(x_n)$ has no limit in $\mathbb{R}$.
- **Counterexample**: `Papers.arxiv_2104_03070.exp_metric_not_complete` in [`ErrataCounterexamples.lean`](Papers/arxiv_2104_03070/ErrataCounterexamples.lean) proves `¬ @CompleteSpace ℝ (expDiagComplexMetric α hα).inducedMetricSpace.toUniformSpace` for every $\alpha \ge 0$. (Examples 9, 13, and 16 only require the $C^*$-algebra valued metric axioms of `expDiagMetric`, not completeness.)

### 5. Nonemptiness and Maximality in Uniqueness Theorems 9–11 (Section 2.2, `main.tex:1588–1701`)

- **Compiled statement**: Claims that if $T$ satisfies `(2.2)`–`(2.3)` (or `(2.4)`–`(2.5)`, or `(2.6)`–`(2.7)`) on any circle $C_{x_0, r}^{C^*}$ together with one of the off-circle contraction inequalities `(2.9)`–`(2.11)` for $x \in C_{x_0, r}^{C^*}$ and $y \in X \setminus C_{x_0, r}^{C^*}$, then $C_{x_0, r}^{C^*}$ is the unique fixed circle of $T$.
- **Discrepancy**: Two edge cases allow distinct fixed circles unless ruled out:
  1. If $C_{x_0, r}^{C^*} = \varnothing$, all hypotheses indexed over $x \in C_{x_0, r}^{C^*}$ hold vacuously, while any fixed point $a \in X$ yields a nonempty fixed circle $C_{a, 0}^{C^*} = \{a\} \neq \varnothing$.
  2. Every singleton $\{a\} \subseteq C_{x_0, r}^{C^*}$ is itself a zero-radius fixed circle $C_{a, 0}^{C^*} = \{a\}$ of $T$, and the proof of Theorems 9–11 actually shows that every fixed circle $C_{x_1, \delta}^{C^*}$ of $T$ is contained in $C_{x_0, r}^{C^*}$ (hence equals $C_{x_0, r}^{C^*}$ under maximality or $C_{x_0, r}^{C^*} \subseteq C_{x_1, \delta}^{C^*}$).
- **Counterexamples & Repair**:
  - `counterexample_nonempty_required_for_uniqueness` in [`FixedCircleUniqueness.lean`](Papers/arxiv_2104_03070/FixedCircleUniqueness.lean) witnesses an empty circle satisfying `(2.2)`, `(2.3)`, and `(2.9)` alongside the nonempty fixed circle $C_{0, 0}^{C^*} = \{0\}$.
  - `counterexample_maximality_required_for_eq_uniqueness` (in [`FixedCircleUniqueness.lean`](Papers/arxiv_2104_03070/FixedCircleUniqueness.lean)) and `matrix_alpha3_proper_subcircle_counterexample` (in [`ErrataCounterexamples.lean`](Papers/arxiv_2104_03070/ErrataCounterexamples.lean)) exhibit nonempty circles with $|C_{x_0, r}^{C^*}| = 2$ satisfying `(2.2)`, `(2.3)`, and `(2.9)` that contain proper fixed sub-circles $C_{1, 0}^{C^*} = \{1\} \neq C_{x_0, r}^{C^*}$.
  - Each theorem in [`FixedCircleUniqueness.lean`](Papers/arxiv_2104_03070/FixedCircleUniqueness.lean) (Theorems 9–11 and Remark 5) provides both the unconditional inclusion `C_{x₁, δ}^{C^*} ⊆ C_{x₀, r}^{C^*}` (requiring `(d.circle x₀ r).Nonempty`) and the set-equality uniqueness `C_{x₁, δ}^{C^*} = C_{x₀, r}^{C^*}` under `C_{x₀, r}^{C^*} ⊆ C_{x₁, \delta}^{C^*}`.

### 6. Minor Typographical Conventions Adopted Quietly

- `main.tex:115, 231–392, 684–1481`: Uses $\mathbb{R}$-valued matrices $M_2(\mathbb{R})$ and $\mathbb{R}^2$ as $C^*$-algebras with entrywise ordering, and Example 2 (`main.tex:262–271`) specifies the entrywise max-norm $\max\{|a|, |b|, |c|, |d|\}$ on $M_2(\mathbb{R})$ (which is not submultiplicative on non-diagonal matrices and would allow $I_2 \preceq A^T I_2 A$ for $A = \frac{3}{4}\begin{bmatrix} 1 & 1 \\ 1 & 1 \end{bmatrix}$ with $\|A\|_\infty = \frac{3}{4} < 1$ in Example 17, `main.tex:1416–1428`). Over the canonical complex $C^*$-algebras $M_2(\mathbb{C})$ (with the $\ell^2$-operator norm and Loewner order) and $\mathbb{C} \times \mathbb{C}$, the norm and order coincide with the source conventions on diagonal and product elements while preserving Example 17 (`example17_not_contractive_identity_bound`).
- `main.tex:410`: Writes `"Theorem 12"` where `"Theorem 10"` is intended (`Papers.arxiv_2104_03070.unique_fixedCircle_subset_of_chatterjea` uses $\mathbb{A}_+'$).
- `main.tex:480–681`: Uses $\infty$ as an extended real value for $h$ and $g$ on the Lebesgue-null set $\mathbb{Q} \cap [0, 1]$ inside $L^\infty([0, 1])$ (which represents $1 \in L^\infty([0, 1]; \mathbb{R})$ almost everywhere), and prints $\cup$ rather than $\cap$ between the four piecewise conditions in the displayed characterization of $C_{f, \pi_h}^{C^*}$ (`example5_mem_circle_iff` formalizes the simultaneous conjunction).
- `main.tex:1691–1696`: Contains minor typographical slips in the displayed $\max$ formula of Theorem 11 (`d(a, Tb)` listed twice instead of `d(a, Ta)` and an extra `‖A‖²` factor at the penultimate step) which do not affect the validity of the proof.
