# Formalization of *Dobrushin and Steif metrics are equal* (`arxiv-2104.08365`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of J. Armstrong-Goodall and R. S. MacKay, *Dobrushin and
Steif metrics are equal* (`main.tex`).

## Formalization Notes

Source file: `main.tex` (J. Armstrong-Goodall and R. S. MacKay,
*Dobrushin and Steif metrics are equal*, `arXiv:2104.08365`).

Two mathematical oversights in the literal statements of `main.tex` require sharp regularity /
boundedness hypotheses under standard Lean axioms on Polish Borel spaces; both are documented below
with compiling counterexamples (under standard Lean axioms) in
`Papers/arxiv_2104_08365/Counterexamples.lean`. A third item (Section 3, lines 99--103) is an
inline proof-step quantifier error whose target identity (Eq. (4)) remains unconditionally
true under the paper's stated hypotheses and is proved without any added assumption.

---

### Note 1: Product-Topology Continuity in the Dobrushin Smooth Class $\mathcal{F}$

1. **Exact source location**:
   - `main.tex`, Section 2, line 57 ("Let the *Dobrushin smooth
     functions* $\mathcal{F}$ be the set of $f : X \to \mathbb{R}$ with $\|f\| < \infty$"),
   - `main.tex`, Section 2, line 62 and line 76 ($D(\mu,\nu) =
     \sup_{f \in \mathcal{F} \setminus \mathcal{C}} \frac{\mu(f) - \nu(f)}{\|f\|}$ and Theorem
     $D = \bar{d}$),
   - `main.tex`, Section 3, lines 86--88 ("Conversely, $\|f\| \le 1$
     implies $f \in \bigcup_{e \in E} F_e$ because choose an enumeration of $S$ and change
     sequentially the components of $x$ to those of $y$ to obtain $f(x) - f(y) \le \sum_{s \in S}
     \Delta_s(f) d_s(x, y)$").

2. **Mathematical counterexample**:
   In MacKay's original paper `[M1, 2011]` defining $D$, test functions in $\mathcal{F}$ were
   continuous in the product topology on $X = \prod_{s \in S} X_s$ so that finite-coordinate
   telescoping passes to the infinite-coordinate limit $x^{(N)} \to y$. On a countably infinite
   product of compact Polish spaces of diameter $1$, specifically $X = \prod_{n \in \mathbb{N}}
   [0, 1]$, consider the Borel tail event
   $$A = \bigcap_{N \in \mathbb{N}} \bigcup_{n \ge N} \{x \in [0, 1]^{\mathbb{N}} \mid x_n = 1\}$$
   and its Borel-measurable bounded indicator $f = \mathbf{1}_A : X \to [0, 1]$. Modifying any
   single coordinate leaves membership in $A$ unchanged, so $\Delta_n(f) = 0$ for every
   $n \in \mathbb{N}$ and $\|f\| = 0 \le 1$, while $f(\mathbf{0}) = 0 \ne 1 = f(\mathbf{1})$, so
   $f \notin \mathcal{C}$ and $f$ is discontinuous in the product topology. Every function in
   $\bigcup_{e \in E} F_e$ is continuous (`Papers.arxiv_2104_08365.continuous_of_mem_weightedLipschitzSet`),
   hence $f \notin \bigcup_{e \in E} F_e$, giving a counterexample to the converse inclusion on lines 87--88 even
   for bounded Borel-measurable functions.

   Moreover, to see that the failure is not merely a division-by-zero artifact at $\|f\| = 0$,
   perturbing by the $0$-th coordinate gives for every $M \in \mathbb{R}$ the bounded
   Borel-measurable function
   $$g_M(x) = (1 - x_0) + M (1 - \mathbf{1}_A(x)),$$
   which satisfies $\Delta_0(g_M) = 1$, $\Delta_n(g_M) = 0$ for all $n \ge 1$, and strictly
   positive finite Dobrushin semi-norm $\|g_M\| = 1$. For the Dirac Borel probabilities
   $\mu = \delta_{\mathbf{0}}$ and $\nu = \delta_{\mathbf{1}}$, the Steif distance is
   $\bar{d}(\mu, \nu) = 1$, whereas $(\mu(g_M) - \nu(g_M)) / \|g_M\| = 1 + M \to +\infty$ as
   $M \to +\infty$. Thus the unguarded Dobrushin quotient set is unbounded above: its extended-real
   supremum is $+\infty \ne 1 = \bar{d}(\mu, \nu)$ (and its totalized real `sSup` collapses to
   $0 \ne 1$).

3. **Compiling Lean 4 disproofs** (`Papers/arxiv_2104_08365/Counterexamples.lean`):
   - `Papers.arxiv_2104_08365.dobrushinSeminorm_tailIndicator` (`dobrushinSeminorm tailIndicator = 0`),
   - `Papers.arxiv_2104_08365.tailIndicator_notMem_biUnion_weightedLipschitzSet` and
     `Papers.arxiv_2104_08365.not_measurable_unitBall_subset_biUnion_weightedLipschitzSet`,
   - `Papers.arxiv_2104_08365.dobrushinSeminorm_tailPerturbed` (`dobrushinSeminorm (tailPerturbed M) = 1`),
   - `Papers.arxiv_2104_08365.integral_sub_div_dobrushinSeminorm_tailPerturbed` (`= 1 + M`),
   - `Papers.arxiv_2104_08365.steifDist_diracAllZeroIcc_diracAllOneIcc` (`= 1`),
   - `Papers.arxiv_2104_08365.not_bddAbove_unguardedDobrushinQuotients`,
   - `Papers.arxiv_2104_08365.sSup_unguardedDobrushinQuotients_ne_steifDist` (in `ℝ`),
   - `Papers.arxiv_2104_08365.iSup_ereal_unguardedDobrushinQuotients_ne_steifDist` (in `EReal`),
   - `Papers.arxiv_2104_08365.exists_counterexample_unguarded_dobrushinDist_eq_steifDist` (packaged on a
     countable product of compact Polish Borel spaces with `⨆ s, Metric.ediam univ < ⊤`).

4. **Sharp amended definition and theorems**:
   - `Papers.arxiv_2104_08365.dobrushinSmooth` (`Papers/arxiv_2104_08365/Defs.lean`) restores product
     continuity (`{f | Continuous f ∧ dobrushinSeminorm f < ⊤}`), matching `[M1]` and matching
     $\bigcup_{e \in E} F_e$ exactly since every $f \in F_e$ is automatically continuous when
     $\sup_s \mathrm{diam}(X_s) < \infty$ (`Papers.arxiv_2104_08365.continuous_of_mem_weightedLipschitzSet`).
   - Repaired unit-ball identity: `Papers.arxiv_2104_08365.dobrushinSmooth_unitBall_eq_biUnion` and
     `Papers.arxiv_2104_08365.dobrushinDist_eq_sSup_weightedLipschitzSet`
     (`Papers/arxiv_2104_08365/Defs.lean`).
   - Repaired main theorem $D = \bar{d}$: `Papers.arxiv_2104_08365.dobrushinDist_eq_steifDist` and
     `Papers.arxiv_2104_08365.dobrushinDist_eq_steifDist_fun` (`Papers/arxiv_2104_08365/Equality.lean`),
     together with metric completeness of `DobrushinSpace S X` and the canonical isometric
     equivalence `Papers.arxiv_2104_08365.dobrushinSpaceIsometryEquivSteifSpace`
     (`Papers/arxiv_2104_08365/DobrushinMetric.lean`).

---

### Note 2: Boundedness Above and Target-Section Upper Semicontinuity in Appendix Proposition 2

1. **Exact source location**:
   - `main.tex`, Appendix, Proposition 2, line 162 ("Given
     $\mu, \nu \in \mathcal{P}$ and semi-metric $c$ on $X$, the supremum of $\mu(f) + \nu(g)$ over
     pairs of functions $f, g : X \to \mathbb{R}$ subject to $f(x) + g(y) \le c(x, y)$ for all
     $x, y \in X$ is equal to the supremum over cases with $g = -f$").

2. **Mathematical counterexamples**:
   In general measure theory on Polish Borel spaces, replacing $(f, g)$ with a single integrable
   potential $(\tilde{f}, -\tilde{f})$ via $c$-transforms requires (a) upper boundedness of $c$ to
   guarantee integrability of $1$-Lipschitz potentials against arbitrary $\mu, \nu \in \mathcal{P}$,
   and (b) a regularity condition such as upper semicontinuity of each target section
   $y \mapsto c(x, y)$ so the infimum $(-f)^c(y) = \inf_{x \in X} (c(x, y) - f(x))$ is Borel
   measurable (both hold automatically for $c_e = \sum_{s \in S} e_s d_s$ in Section 3):

   - **(a) Failure without `BddAbove (Set.range c)` (even for continuous $c$ on Polish $\mathbb{N}$)**:
     Let $X = \mathbb{N}$ with discrete metric, $c(x, y) = y - x$, $\mu = \delta_0$, and heavy-tailed
     probability measure $\nu(\{n\}) = \frac{1}{(n + 1)(n + 2)}$. Any single potential $h: \mathbb{N}
     \to \mathbb{R}$ satisfying $h(x) - h(y) \le y - x$ obeys both $h(0) - h(n) \le c(0, n) = n$ and
     $h(n) - h(0) \le c(n, 0) = -n$, forcing $h(n) = h(0) - n$ for every $n \in \mathbb{N}$, which is
     not $\nu$-integrable since $\sum_n \frac{n}{(n+1)(n+2)} = +\infty$. Hence the single-potential
     feasible set is empty (supremum $-\infty$ in $\overline{\mathbb{R}}$), whereas the Borel
     measurable pairs $f(x) = -x$ (which is $\delta_0$-integrable since $\delta_0$ is supported at
     $0$) and $g_N(y) = \min(y, N)$ (bounded in $[0, N]$) satisfy $f(x) + g_N(y) \le y - x$ for all
     $x, y \in \mathbb{N}$ and achieve $\mu(f) + \nu(g_N) \to +\infty$ as $N \to \infty$ (supremum
     $+\infty$ in $\overline{\mathbb{R}}$).

   - **(b) Failure without upper semicontinuity / measurability (even for bounded $c$ on compact
     Polish $[-1, 1]$)**:
     Let $V \subseteq [0, 1)$ be a Vitali set (`Descriptive.vitaliSetIco`), define $u: [-1, 1] \to
     \{0, 1, 2\}$ by $u(-1) = 0$, $u(x) = 1$ for $x \in V$, and $u(x) = 2$ otherwise, and set
     $c(x, y) = u(y) - u(x) \in [-2, 2]$. Let $\mu = \delta_{-1}$ and $\nu$ be normalized Lebesgue
     measure on $[0, 1] \subseteq [-1, 1]$. For any single potential $h$ with $h(x) - h(y) \le
     u(y) - u(x)$, $h(x) + u(x)$ is constant ($= C$), so $h = C - u$ is non-measurable on $[0, 1)$
     and never $\nu$-integrable; thus the single-potential feasible set is empty (real `sSup = 0`,
     extended-real supremum $-\infty$). Meanwhile the bounded Borel-measurable pair $f(-1) = 0$,
     $f(x) = -2$ for $x \ne -1$, and $g(-1) = 0$, $g(y) = 1$ for $y \ne -1$ satisfies
     $f(x) + g(y) \le u(y) - u(x)$ for all $x, y \in [-1, 1]$ and achieves $\mu(f) + \nu(g) = 1 > 0$.

3. **Compiling Lean 4 disproofs** (`Papers/arxiv_2104_08365/Counterexamples.lean`):
   - Unbounded continuous case on Polish `ℕ`:
     `Papers.arxiv_2104_08365.dualSingleValues_natShiftCost_eq_empty`,
     `Papers.arxiv_2104_08365.iSup_ereal_dualPairValues_natShiftCost_eq_top`,
     `Papers.arxiv_2104_08365.iSup_ereal_dualPairValues_natShiftCost_ne_dualSingleValues`,
     `Papers.arxiv_2104_08365.iSup_ereal_dualMeasurablePairValues_natShiftCost_ne_dualMeasurableSingleValues`,
     `Papers.arxiv_2104_08365.exists_counterexample_dualReduction_without_bddAbove`.
   - Bounded Vitali case on compact Polish `Set.Icc (-1 : ℝ) 1`:
     `Papers.arxiv_2104_08365.one_mem_dualMeasurablePairValues_vitaliSemiMetric`,
     `Papers.arxiv_2104_08365.dualSingleValues_vitaliSemiMetric_eq_empty`,
     `Papers.arxiv_2104_08365.sSup_dualPairValues_vitaliSemiMetric_ne_dualSingleValues`,
     `Papers.arxiv_2104_08365.sSup_dualMeasurablePairValues_vitaliSemiMetric_ne_dualMeasurableSingleValues`,
     `Papers.arxiv_2104_08365.iSup_ereal_dualPairValues_vitaliSemiMetric_ne_dualSingleValues`,
     `Papers.arxiv_2104_08365.not_forall_upperSemicontinuous_vitaliSemiMetric`,
     `Papers.arxiv_2104_08365.exists_counterexample_dualReduction_without_upperSemicontinuous`.

4. **Sharp amended theorems** (`Papers/arxiv_2104_08365/SemiMetric.lean`):
   - Pointwise regularization without topological or boundedness assumptions:
     `Papers.arxiv_2104_08365.exists_forall_sub_le_of_forall_add_le` (for any nonempty $X$, semi-metric
     $c$, and pair $f(x) + g(y) \le c(x, y)$, constructs $\tilde{f} : X \to \mathbb{R}$ with
     $\tilde{f}(x) - \tilde{f}(y) \le c(x, y)$, $f \le \tilde{f}$, and $g \le -\tilde{f}$).
   - Integral supremum equality on Borel probability spaces under `BddAbove (Set.range c)` and
     `∀ x, UpperSemicontinuous fun y ↦ c (x, y)` (with specialization to `Continuous c`):
     `Papers.arxiv_2104_08365.sSup_dualPairValues_eq_sSup_dualSingleValues`,
     `Papers.arxiv_2104_08365.sSup_dualPairValues_eq_sSup_dualMeasurableSingleValues`,
     `Papers.arxiv_2104_08365.sSup_dualMeasurablePairValues_eq_sSup_dualMeasurableSingleValues`,
     `Papers.arxiv_2104_08365.sSup_dualPairValues_eq_sSup_dualSingleValues_of_continuous`.

---

### Proof-Only Note (No Statement Change Needed): Minimax Step in Section 3

On `main.tex`, lines 99--103, the inline $\varepsilon$-argument for
$$\bar{d}(\mu, \nu) \le \sup_{e \in E} \inf_{m \in M} \sum_{s \in S} e_s m(d_s)$$
chooses a coupling $m'_{e, \varepsilon} \in M$ depending on $e \in E$ and then writes
$\sup_{e \in E} \sum_{s \in S} e_s m'_{e, \varepsilon}(d_s) \ge \inf_{m \in M} \sup_{e \in E}
\sum_{s \in S} e_s m(d_s)$, which invalidly treats $m'_{e, \varepsilon}$ as independent of $e$.
However, the target identity (Eq. (4), lines 105--110) is **mathematically true as stated**
under the paper's exact Section 2 hypotheses: $E \subseteq \mathbb{R}^S$ is convex, $M$ is
convex and compact in the narrow topology by Prokhorov's theorem on the Polish product $X \times X$,
and $(e, m) \mapsto \int c_e \, \mathrm{d}m$ is bilinear, continuous in $m$ for each $e \in E$, and
continuous in $e$ on $E$. `Papers/arxiv_2104_08365/Equality.lean` proves
`Papers.arxiv_2104_08365.steifDist_eq_sSup_sInf_tsum` and
`Papers.arxiv_2104_08365.steifDist_eq_sSup_sInf_weightedCoordCost` via `Sion.minimax'` with zero extra
hypotheses.

## Source & Attribution

- **Title**: *Dobrushin and Steif metrics are equal*
- **Author(s)**: J. Armstrong-Goodall, R. S. MacKay
- **Copyright**: Copyright © 2021 J. Armstrong-Goodall, R. S. MacKay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.08365 (`arXiv:2104.08365v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

Let $S$ be a countable index type and $(X_s, d_s)_{s \in S}$ a family of Polish Borel metric spaces
with uniformly bounded extended diameter $\sup_{s \in S} \mathrm{ediam}(X_s) < \infty$. On the set
of Borel probability measures (`MeasureTheory.ProbabilityMeasure (∀ s, X s)`) over the countable
product $X = \prod_{s \in S} X_s$ equipped with the product topology and product Borel
$\sigma$-algebra, the paper proves that:

1. The **Dobrushin distance** (`Papers.arxiv_2104_08365.dobrushinDist`)
   $$D(\mu, \nu) = \sup_{f \in \mathcal{F} \setminus \mathcal{C}} \frac{\int f\,\mathrm{d}\mu - \int f\,\mathrm{d}\nu}{\|f\|}$$
   and the **Steif distance** (`Papers.arxiv_2104_08365.steifDist`)
   $$\bar{d}(\mu, \nu) = \inf_{m \in \Pi(\mu, \nu)} \sup_{s \in S} \int d_s(x_s, y_s)\,\mathrm{d}m(x, y)$$
   are equal (`Papers.arxiv_2104_08365.dobrushinDist_eq_steifDist`,
   `Papers.arxiv_2104_08365.dobrushinDist_eq_steifDist_fun`).
2. Both $D$ and $\bar{d}$ define complete metrics on Borel probability measures over $X$, bundled
   as `Papers.arxiv_2104_08365.DobrushinSpace S X` and `Papers.arxiv_2104_08365.SteifSpace S X`
   with `MetricSpace` and `CompleteSpace` instances and canonical isometric equivalence
   `Papers.arxiv_2104_08365.dobrushinSpaceIsometryEquivSteifSpace : DobrushinSpace S X ≃ᵢ SteifSpace S X`.
3. For any directed semi-metric $c : X \times X \to \mathbb{R}$
   (`Papers.arxiv_2104_08365.IsSemiMetricCost`, requiring $c(x, z) \le c(x, y) + c(y, z)$ and
   $c(x, x) = 0$ without symmetry or non-negativity), $c$-convexity, $1$-Lipschitzness,
   fixed-point equality $\psi^c = \psi$, and double-transform idempotence $\psi^{cc} = \psi$ are
   equivalent (`Papers.arxiv_2104_08365.isCostConvex_tfae`,
   `Papers.arxiv_2104_08365.isCostConvex_iff_forall_double_costTransform_eq`), and the
   two-potential Kantorovich dual supremum $\sup_{f(x) + g(y) \le c(x, y)} (\mu(f) + \nu(g))$
   reduces to the single-potential case $g = -f$ when $c$ is bounded above and target-section
   upper semicontinuous (`Papers.arxiv_2104_08365.sSup_dualPairValues_eq_sSup_dualSingleValues`).

## Module Layout

* `Papers/arxiv_2104_08365.lean`: top-level module exporting all declarations in
  `Papers.arxiv_2104_08365`.
* `Papers/arxiv_2104_08365/Defs.lean`: Section 2 definitions (`coordDist`, `partialLipschitz`,
  `dobrushinSeminorm`, `dobrushinSmooth`, `constFunctions`, `dobrushinDist`, `steifDist`) and
  Section 3 Step 1 simplex/unit-ball reductions (`dobrushinSimplex`, `weightedCoordCost`,
  `weightedLipschitzSet`, `dobrushinSmooth_unitBall_eq_biUnion`, `dobrushinDist_eq_sSup_unitBall`,
  `dobrushinDist_eq_sSup_weightedLipschitzSet`).
* `Papers/arxiv_2104_08365/Equality.lean`: Section 3 Step 2 simplex representation and Sion
  minimax interchange (`steifDist_eq_sSup_sInf_weightedCoordCost`, `steifDist_eq_sSup_sInf_tsum`),
  Section 3 Step 3 Kantorovich--Rubinstein duality (`sSup_weightedLipschitzSet_eq_sInf_weightedCoordCost`),
  Main Theorem (`dobrushinDist_eq_steifDist`), and an infinite-product non-Dirac intended-domain
  witness (`exists_probabilityMeasure_nat_unitInterval_dobrushinDist_eq_one_half` on $[0, 1]^{\mathbb{N}}$
  with common positive distance $1/2$).
* `Papers/arxiv_2104_08365/SteifMetric.lean`: coupling attainment, metric axioms, gluing/chain
  Cauchy completeness for $\bar{d}$, and bundled `SteifSpace S X`.
* `Papers/arxiv_2104_08365/DobrushinMetric.lean`: metric axioms, Cauchy completeness for $D$,
  bundled `DobrushinSpace S X`, and `dobrushinSpaceIsometryEquivSteifSpace`.
* `Papers/arxiv_2104_08365/SemiMetric.lean`: Appendix Proposition 1 (`isCostConvex_tfae`),
  Villani Proposition 5.8 remark (`costTransformEReal_idem`,
  `isCostConvex_iff_forall_double_costTransform_eq`), pointwise regularization
  (`exists_forall_sub_le_of_forall_add_le`), and sharp Appendix Proposition 2
  (`sSup_dualPairValues_eq_sSup_dualSingleValues`).
* `Papers/arxiv_2104_08365/Counterexamples.lean`: compiling standard Lean axioms Polish-space
  counterexamples for both oversights documented in `## Formalization Notes`.
