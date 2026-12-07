# Exponentially Sized Pointsets with Angles Less Than 61 Degrees (`arXiv:2110.02415v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Miroslav Marinov, *"Exponentially sized pointsets with angles less than
61 degrees"*, `arXiv:2110.02415v2` (`math.CO`, submitted 2021-10-05).

> **Important Refutation Notice (`arXiv:2110.02415v2`)**: The paper's headline small-$c$ linear
> exponential growth claim $f_{\pi/3+c}(d) = (1 + \Theta(c))^d$ (`main.tex:180, 194`),
> **Theorem 1.1** (`main.tex:195–202`), and **Proposition 3.3**
> (`main.tex:294–298`) are **mathematically false** as $c \to 0^+$,
> even when restricted to bounded $\delta \in (0, 0.0094)$. In fact, an Alon–Welch tensor-rank upper
> bound (`SmallCUpperBound.lean`) proves $f_{\pi/3+c}(d) \le g_{\pi/3+c}(d) \le
> (1 + O(c^2 \log(1/c)))^d$ as $c \to 0^+$, strictly below $(1 + \kappa c)^d$ for every $\kappa > 0$.
> All sound definitions, upstream results, Section 2, Section 4 (**Theorem 1.2**), the valid linear
> regime ($c \in [0.056, 1)$), the universal quadratic lower bound ($(1 + 0.1618 c^2)^d$ for all
> $c \in (0, 1)$), formal disproofs, and standing-hypothesis non-vacuity are proved under standard
> Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See
> [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Exponentially sized pointsets with angles less than 61 degrees*
- **Author(s)**: Miroslav Marinov
- **Copyright**: Copyright © 2021 Miroslav Marinov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.02415 (`arXiv:2110.02415`, version `arXiv:2110.02415v2`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All notes below refer to the compiled source `main.tex` of
Miroslav Marinov, *"Exponentially sized pointsets with angles less than 61 degrees"*,
`arXiv:2110.02415v2` (submitted 2021-10-05). Each item below is accompanied by a compiling
counterexample on canonical carriers under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) together with the corresponding repaired theorem or sharp valid regime, with no
conditional wrapper lemmas proved for broken literal statements.

1. **Inline asymptotic observation before Lemma 3.2 (`main.tex:279`, `arXiv:2110.02415v2`)**
   - *Source text*: For $f, g : \mathbb{N} \to \mathbb{R}$, writing $f \gtrapprox g$ when for all
     $\delta > 0$ and sufficiently large $d$ one has $f(d) - g(d) > -d\delta$ (and $f \approx g$
     when $f \gtrapprox g$ and $g \gtrapprox f$), line 279 states: *"if $f \sim g$, that is,
     $f(d)/g(d) \to 1$ as $d \to \infty$, and also if $d/f(d) \to 0$, then $d/g(d) \to 0$ and
     $f \approx g$."*
   - *Discrepancy*: Under $d/f(d) \to 0$ (superlinear growth), asymptotic equivalence $f(d)/g(d)
     \to 1$ allows $|f(d) - g(d)|$ to grow faster than $d$. For $f(d) = d^3$ and
     $g(d) = d^3 + d^2$, both $f(d)/g(d) \to 1$ and $d/f(d) \to 0$ hold, yet
     $f(d) - g(d) = -d^2$, so $f \not\approx g$
     (`Papers.arxiv_2110_02415.not_linearApprox_of_isEquivalent_and_id_div_tendsto_zero`).
   - *Repaired forms*: (a) If $f \sim g$ and $f(d)/d \to 0$ (sublinear growth, as used for
     $\log n \approx 0$ on line 291), then $g(d)/d \to 0$ and $f \approx g$
     (`Papers.arxiv_2110_02415.linearApprox_of_isEquivalent_and_div_id_tendsto_zero`); and (b) if
     $f \sim g$ with $f(d) > 0$ eventually, then $\log f \approx \log g$
     (`Papers.arxiv_2110_02415.linearApprox_log_of_isEquivalent`, which justifies taking logarithms
     of Stirling's asymptotic in Lemma 3.2, line 289).

2. **Small-$c$ Taylor order and unbounded-$\delta$ parity in Proposition 3.3
   (`main.tex:294–313`, `arXiv:2110.02415v2`)**
   - *Source statement*: For any $\delta > 0$, sufficiently large $d$, and any $c \in (0, 1)$,
     there exists a positive integer $k$ such that
     $A(d, k, c) := \binom{d}{k} / \sum_{j = \lceil ck \rceil}^k \binom{k}{j}\binom{d-k}{k-j}
     \ge \bigl(1 + (\log 5 - \frac{8}{5} - \delta)c\bigr)^d$.
   - *Discrepancy*:
     (a) On line 311, evaluating $H(a, c)$ at $a = c/5$ cancels the $c \log c$ terms and gives the
     Maclaurin expansion $H(c/5, c) = \bigl(\frac{\log 5}{5} - \frac{4}{25}\bigr)c^2 +
     \frac{16}{125}c^3 + O(c^4)$ rather than $(\log 5 - \frac{8}{5})c + O(c^2)$ (note that
     $\left.\frac{\partial H}{\partial a}(a, c)\right|_{a = c/5} = (\log 5 - \frac{8}{5})c +
     O(c^2)$). Consequently, for small $c > 0$ (specifically $0 < c < c^*$ with
     $c^* \approx 0.05575$), $H(c/5, c) < \log\bigl(1 + (\log 5 - \frac{8}{5})c\bigr)$; at
     $c = 1/100$ and $\delta = 1/1000$, for all sufficiently large $d$ and every integer $k \ge 1$,
     $A(d, k, 1/100) < \bigl(1 + (\log 5 - \frac{8}{5} - 1/1000)/100\bigr)^d$
     (`Papers.arxiv_2110_02415.not_eventually_exists_hypergraphBound_ge_small_c`).
     (b) When $\delta > 0$ is sufficiently large that $1 + (\log 5 - \frac{8}{5} - \delta)c < -2$
     (for example $c = 1/2, \delta = 10$), every positive even dimension $d = 2m$ has
     $\bigl(1 + (\log 5 - \frac{8}{5} - 10)/2\bigr)^{2m} > 3^{2m} > 2^{2m} \ge \binom{2m}{k} \ge
     A(2m, k, 1/2)$
     (`Papers.arxiv_2110_02415.not_eventually_exists_hypergraphBound_ge_unbounded_delta`).
     Downstream claims dependent on Proposition 3.3 for unrestricted $c \in (0, 1)$ and
     unbounded $\delta > 0$, as well as the small-$c$ case of Theorem 1.1 derived from it, are
     excluded without conditional wrappers.
   - *Repaired forms*:
     (a) Whenever $c \in (0, 1)$ satisfies $\log\bigl(1 + (\log 5 - \frac{8}{5})c\bigr) \le
     H(c/5, c)$ — proved explicitly for all $c \in [0.056, 1)$ in
     `Papers.arxiv_2110_02415.log_one_add_linear_le_entropyRate_of_ge` — and
     $-(1 + (\log 5 - \frac{8}{5})c) < 1 + (\log 5 - \frac{8}{5} - \delta)c$, Proposition 3.3 holds
     verbatim (`Papers.arxiv_2110_02415.eventually_exists_hypergraphBound_ge_linear`).
     (b) Across all $c \in (0, 1)$, the choice $k = \lfloor (c/5)d \rfloor$ satisfies
     $H(c/5, c) \ge \bigl(\frac{\log 5}{5} - \frac{4}{25}\bigr)c^2 + \frac{16}{125}c^3$ and yields
     $A(d, k, c) \ge \bigl(1 + (\frac{\log 5}{5} - \frac{4}{25} - \delta)c^2\bigr)^d$ whenever
     $-(1 + (\frac{\log 5}{5} - \frac{4}{25})c^2) <
     1 + (\frac{\log 5}{5} - \frac{4}{25} - \delta)c^2$
     (`Papers.arxiv_2110_02415.eventually_exists_hypergraphBound_ge_quadratic`), proved in
     `HypergraphConstruction.lean`.

3. **Cosine comparison in Proposition 3.4 (`main.tex:315–335`, `arXiv:2110.02415v2`)**
   - *Source text*: Mapping each edge $F_i \in E(G)$ of a $k$-uniform hypergraph $G$ on $[d]$ with
     pairwise intersections $< ck$ to its characteristic vector $v_i \in \{0, 1\}^d$, lines
     332–334 derive $\cos \angle v_i v_j v_k > \frac{1}{2} - c$ and conclude $\angle v_i v_j v_k <
     \frac{\pi}{3} + c$ from $\cos(\frac{\pi}{3} + c) - \frac{1}{2} + c > 0$.
   - *Discrepancy*: Because $\cos$ is strictly decreasing on $[0, \pi]$, deducing
     $\theta < \frac{\pi}{3} + c$ from $\cos\theta > L$ requires $\cos(\frac{\pi}{3} + c) \le L$
     (the opposite inequality direction). Using the sharp Law-of-Cosines lower bound
     $\cos \angle v_i v_j v_k > \frac{1 - 2c}{2(1 - c)}$, the characteristic-vector image has all
     angles $< \frac{\pi}{3} + c$ when $\cos(\frac{\pi}{3} + c) \le \frac{1 - 2c}{2(1 - c)}$ (in
     particular for all $c \in (0, 0.47]$) and also when $c \in (\frac{\pi}{6}, 1)$ (since all
     angles in $\{0, 1\}^d$ are at most $\frac{\pi}{2} < \frac{\pi}{3} + c$), whereas at
     $c = 1/2 \in (0.4738\ldots, \frac{\pi}{6}]$ an explicit $45$-uniform hypergraph on `Fin 91`
     with $3$ edges and pairwise intersections $\le 22 < \frac{45}{2}$ produces characteristic
     vectors with $\cos \angle v_1 v_2 v_3 = \frac{1}{46} < \cos(\frac{\pi}{3} + \frac{1}{2})$, so
     $\angle v_1 v_2 v_3 > \frac{\pi}{3} + \frac{1}{2}$
     (`Papers.arxiv_2110_02415.not_isMaxAngleLt_hypercubePointSet_half`).
   - *Repaired form*: `Papers.arxiv_2110_02415.isMaxAngleLt_hypercubePointSet` and
     `Papers.arxiv_2110_02415.exists_isMaxAngleLt_of_uniformHypergraph` establish Proposition 3.4
     whenever $\cos(\frac{\pi}{3} + c) \le \frac{1 - 2c}{2(1 - c)} \vee \frac{\pi}{6} < c$
     (explicitly covering $(0, 0.47] \cup (\frac{\pi}{6}, 1)$).

4. **Irreparable small-$c$ falsehood and unbounded-$\delta$ failure in Theorem 1.1 and the
   Abstract/Section 1 linear asymptotic (`main.tex:180, 194, 195–202, 337`, `arXiv:2110.02415v2`)**
   - *Source statements*: The Abstract (`main.tex:180`) and Section 1 (`main.tex:194`) claim
     $f_{\pi/3 + c}(d) = (1 + \Theta(c))^d$ (and analogously for $g_{\pi/3 + c}(d)$) for
     sufficiently small $c > 0$. More precisely, **Theorem 1.1** (`main.tex:195–202`) asserts that
     for any $c \in (0, 1)$, $\delta > 0$, and sufficiently large $d$,
     $f_{\pi/3 + c}(d) > \bigl(1 + (0.0094 - \delta)c\bigr)^d$ (under the standing hypotheses
     $d \ge 2$, $\alpha = \pi/3 + c \in (0, \pi)$, $c \in (0, 1)$, $\delta > 0$).
   - *Discrepancies*:
     (a) **Small-$c$ tensor-rank refutation (Theorem 1.1 and $f_{\pi/3+c}(d) = (1+\Theta(c))^d$
     are irreparably false as $c \to 0^+$, even for bounded $\delta \in (0, 0.0094)$)**: In
     `SmallCUpperBound.lean`, normalizing a $(\pi/3 + c)$-angle-bounded set ($c \in (0, 1/100)$) to
     unit diameter, enclosing via Jung's theorem (`exists_closedBall_jung`), partitioning into
     radial shells of width $c$, and applying the Alon–Welch symmetric-power tensor-lift bound
     (`card_le_two_mul_choose_of_abs_inner_le`) proves $f_{\pi/3+c}(d) \le g_{\pi/3+c}(d) \le
     2 \lceil 1 / (2 c) \rceil (3 / (8 \varepsilon^2))^{\lceil 10 \varepsilon^2 d \rceil}$ where
     $\varepsilon = 10 c / (1 - 10 c)$ (`eventually_maxAngleCard_le_small_c`,
     `eventually_strictMaxAngleCard_le_small_c`). Since the exponent grows as $O(c^2 \log(1/c)) d
     = o(c) d$, for every $\kappa > 0$ and $\varepsilon_0 > 0$ there exists $c \in (0, \varepsilon_0)$
     with $g_{\pi/3+c}(d) < (1 + \kappa c)^d$ for all sufficiently large $d$
     (`Papers.arxiv_2110_02415.exists_small_c_maxAngleCard_lt_one_add_mul`), refuting both
     `Papers.arxiv_2110_02415.not_eventually_linear_growth_small_c` and
     `Papers.arxiv_2110_02415.not_eventually_strict_linear_growth_small_c`, refuting Theorem 1.1
     on every small-$c$ neighborhood $(0, \varepsilon_0)$ even with $\delta \in (0, 0.0094)$
     (`Papers.arxiv_2110_02415.not_eventually_strictMaxAngleCard_gt_small_c_and_small_delta`),
     and refuting Theorem 1.1 under all standing hypotheses
     (`Papers.arxiv_2110_02415.not_theorem_exp_bounds_strict`,
     `Papers.arxiv_2110_02415.not_theorem_exp_bounds_weak`) at the explicit witness
     $c = 1 / (10 (10^{12} + 1)) \in (0, 0.02)$, $\delta = 10^{-4} \in (0, 0.0094)$
     (`Papers.arxiv_2110_02415.eventually_maxAngleCard_lt_linear_at_witness`). Joint satisfaction
     of all standing and local hypotheses is witnessed by
     `Papers.arxiv_2110_02415.standing_hypotheses_nonvacuous` ($d = 2 \ge 2$,
     $c \in (0, 0.02) \subseteq (0, 1)$, $\delta \in (0, 0.0094)$ with
     $1 < 1 + (0.0094 - \delta)c$, $\alpha = \pi/3 + c \in (0, \pi)$, a non-degenerate $3$-point
     equilateral simplex in $\mathbb{R}^2$ satisfying `IsMaxAngleLt α`, uniform finiteness via
     `exists_card_bound_of_lt_pi`, and the eventual failure of Theorem 1.1).
     (b) **Unbounded-$\delta$ parity refutation**: For $c = 1/2 \in (0, 1)$ and $\delta = 10 > 0$,
     since $\frac{\pi}{3} + \frac{1}{2} < \frac{\pi}{2}$, the Danzer–Grünbaum acute-set bound
     implies $f_{\pi/3 + 1/2}(2m) \le 2^{2m} < (-3.9953)^{2m} =
     \bigl(1 + (0.0094 - 10) \cdot \frac{1}{2}\bigr)^{2m}$ for every positive even dimension
     $d = 2m$ (`Papers.arxiv_2110_02415.not_eventually_strictMaxAngleCard_gt_unbounded_delta`).
     Downstream claims dependent on Theorem 1.1 for unrestricted $c \in (0, 1)$ and $\delta > 0$,
     on any small-$c$ linear lower-bound corollary on $(0, \varepsilon_0)$, or on the small-$c$
     linear asymptotic $f_{\pi/3+c}(d) = (1 + \Theta(c))^d$ (`main.tex:180, 194`) are excluded
     without conditional wrappers.
   - *Formalized valid regimes*: `LowerBound.lean` combines Propositions 3.1, 3.3, and 3.4 with
     angle monotonicity across $(0.47, \frac{\pi}{6}]$ from $c_0 = 0.47$ to prove: (a) the linear
     lower bound $f_{\pi/3+c}(d) > (1 + 0.0094c)^d \ge \bigl(1 + (0.0094 - \delta)c\bigr)^d$ across
     the unbroken restricted interval $c \in [0.056, 1)$ when
     $-(1 + 0.0094c) \le 1 + (0.0094 - \delta)c$
     (`Papers.arxiv_2110_02415.eventually_strictMaxAngleCard_gt_linear_of_Ico`), and (b) the
     universal quadratic lower bound
     $f_{\pi/3+c}(d) > \bigl(1 + (\frac{\log 5}{5} - \frac{4}{25} - \delta)c^2\bigr)^d$ (and
     $f_{\pi/3+c}(d) > (1 + 0.1618c^2)^d$) across **all** $c \in (0, 1)$, matching the quadratic
     $c^2$ order of the Alon–Welch upper bound up to $\log(1/c)$ as $c \to 0^+$ (and covering
     $c = \pi / 180$ for $61^\circ$).

5. **Simultaneous-endpoint equality case in Lemma 4.4 (`main.tex:364–369`, `arXiv:2110.02415v2`)**
   - *Source statement*: For an isosceles triangle $ABC$ ($|AC| = |BC|$) with points $M \in AC$
     and $N \in BC$ satisfying $|MN| > |AC|$, Lemma 4.4 concludes $|AB| > |MN|$.
   - *Discrepancy*: If both $M = A$ and $N = B$ are allowed on the closed segments $AC$ and $BC$
     (which never occurs in the paper's radial projection application on line 383 because each
     $P_i$ lies strictly inside the ball of radius $1/\sqrt{2}$), one obtains $|MN| = |AB|$ rather
     than strict inequality $|AB| > |MN|$. At $C = (0, 0)$, $A = (4, 3)$, $B = (-4, 3)$, $M = A$,
     and $N = B$ in $\mathbb{R}^2$, the triangle $ABC$ is non-collinear and isosceles with
     $|AC| = |BC| = 5 < 8 = |MN| = |AB|$
     (`Papers.arxiv_2110_02415.not_dist_lt_dist_of_isosceles_segment_at_endpoints`).
   - *Repaired forms*: `UpperBound.lean` establishes the unconditional closed-segment weak
     inequality $|MN| \le |AB|$ (`Papers.arxiv_2110_02415.dist_le_dist_of_isosceles_segment`),
     the strict inequality $|MN| < |AB|$ whenever $M \ne A \vee N \ne B$
     (`Papers.arxiv_2110_02415.dist_lt_dist_of_isosceles_segment_of_ne`), and the strict
     open-segment inequality (`Papers.arxiv_2110_02415.dist_lt_dist_of_isosceles_openSegment`)
     used in the proof of Theorem 1.2.

## Mathematical Scope

All results in this directory and its supporting `PaperLib` modules are verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including complete proofs under standard
Lean axioms of both cited classical theorems in Section 4: Rankin's spherical cap packing theorem
(`PaperLib.Geometry.Sphere.RankinPacking`, Rankin 1955, Theorem 2) and Jung's enclosing-ball
theorem (`PaperLib.Geometry.Convex.Jung`, Jung 1901).

- **Section 2 ($\alpha = \pi / 3$)**: Formalizes the extremal functions $f_\alpha(d)$ and
  $g_\alpha(d)$ on `EuclideanSpace ℝ (Fin d)` (proving finiteness of all bounded-angle pointsets
  for $\alpha < \pi$), the values $f_\alpha(d) = 2$ ($\alpha \le \pi/3$) and $g_\alpha(d) = 2$
  ($\alpha < \pi/3$), and **Proposition 2.1** ($g_{\pi/3}(d) = d + 1$ for all $d \ge 1$).
- **Section 3 (Uniform hypergraph construction & hypercube embedding)**: Formalizes the greedy
  $k$-uniform hypergraph bound on `TauCeti.UniformHypergraph k (Fin d)` (**Proposition 3.1**),
  Stirling's binomial entropy asymptotic (**Lemma 3.2**), monotonicity of the binary-entropy rate
  $H(a, b)$ on $b \in [c, 1]$ for $0 < a \le c < 1$, the repaired linear ($c \in [0.056, 1)$) and
  quadratic ($c \in (0, 1)$) versions of **Proposition 3.3**, and the hypercube
  characteristic-vector embedding (**Proposition 3.4**) across $(0, 0.47] \cup (\frac{\pi}{6}, 1)$
  (together with its $c = 1/2$ counterexample on `Fin 91`), synthesized in `LowerBound.lean` via
  angle monotonicity into the valid linear lower bound on $c \in [0.056, 1)$ and the universal
  quadratic lower bound $f_{\pi/3+c}(d) > (1 + 0.1618c^2)^d$ across **all** $c \in (0, 1)$.
- **Section 4 (Spherical cap packing & exponential upper bound)**: Formalizes **Theorem 4.1**
  (Rankin 1955), **Corollary 4.2**, **Theorem 4.3** (Jung 1901), **Lemma 4.4** (including the
  weak closed-segment inequality, the strict interior/non-coincident form used in the upper-bound
  proof, and a compiling counterexample when $M = A$ and $N = B$), and **Theorem 1.2**
  ($f_{\pi/3+c}(d) \le g_{\pi/3+c}(d) < (1 + 3.75c)^d$ for $c \in (0, 0.02)$ and sufficiently
  large $d$, including $c = \pi / 180$ corresponding to $61^\circ$).

## Module Map

- `Papers/arxiv_2110_02415.lean` — Top-level module re-exporting all formalization components.
- `Papers/arxiv_2110_02415/Defs.lean` — Bounded-angle predicates `IsMaxAngleLe` / `IsMaxAngleLt`,
  finiteness for $\alpha < \pi$, extremal cardinalities `maxAngleCard` ($g_\alpha(d)$) and
  `strictMaxAngleCard` ($f_\alpha(d)$), Section 2 results including Proposition 2.1
  ($g_{\pi/3}(d) = d + 1$), and shared Section 3 definitions (`hypergraphBound`, `LinearGeApprox`,
  `LinearApprox`, `entropyRate`).
- `Papers/arxiv_2110_02415/HypergraphConstruction.lean` — Proposition 3.1, asymptotic properties
  of $\gtrapprox$ and $\approx$, Lemma 3.2 (Stirling binomial entropy approximation), and the valid
  restricted linear ($c \in [0.056, 1)$) and quadratic ($c \in (0, 1)$) forms of Proposition 3.3
  plus counterexamples.
- `Papers/arxiv_2110_02415/HypercubeEmbedding.lean` — Characteristic-vector hypercube embedding,
  Proposition 3.4 (sharp domain and $c = 1/2$ counterexample), and Danzer–Grünbaum parity
  counterexample for unbounded $\delta$ in Theorem 1.1.
- `Papers/arxiv_2110_02415/LowerBound.lean` — Synthesis of Propositions 3.1, 3.3, and 3.4 with
  angle monotonicity into the valid linear ($[0.056, 1)$) and universal quadratic ($(0, 1)$)
  exponential lower bounds (for both $f_{\pi/3+c}(d)$ and $g_{\pi/3+c}(d)$) together with
  two-sided asymptotic bounds and concrete parameter witnesses.
- `Papers/arxiv_2110_02415/UpperBound.lean` — Hyperspherical caps, Theorem 4.1 (Rankin),
  Corollary 4.2, Theorem 4.3 (Jung), Lemma 4.4, and Theorem 1.2 ($f_{\pi/3+c}(d) < (1 + 3.75c)^d$
  for $c \in (0, 0.02)$).
- `Papers/arxiv_2110_02415/SmallCUpperBound.lean` — Alon–Welch tensor-rank small-$c$ upper bound
  for $g_{\pi/3+c}(d)$, formal refutations of the abstract/introduction linear asymptotic
  ($f_{\pi/3+c}(d) = (1 + \Theta(c))^d$) and Theorem 1.1 in the small-$c$, bounded-$\delta$
  regime, and standing-hypothesis non-vacuity (`standing_hypotheses_nonvacuous`).
