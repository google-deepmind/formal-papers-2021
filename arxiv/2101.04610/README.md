# Locating Highly Connected Clusters in Large Networks with HyperLogLog Counters

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lotte Weedage, Nelly Litvak, and Clara Stegehuis, *"Locating highly connected clusters in large networks with HyperLogLog counters"*, `arXiv:2101.04610v1`.

## Formalization Notes

Source: Lotte Weedage, Nelly Litvak, Clara Stegehuis, *"Locating highly connected clusters in large networks with HyperLogLog counters"*, `arXiv:2101.04610v1` (`article.tex`).

### 1. Affine-Shift Omission in the Conductance Confidence Interval (Theorem 3, Theorem 5, and Appendix B.1, line 834)

- **Location in `arXiv:2101.04610v1`**:
  - Theorem 3 (`article.tex:447–454`) and its proof in Appendix B.1 (`article.tex:831–841`, specifically line 834).
  - Theorem 5 (`article.tex:467–473`), which inherits the identical interval from Theorem 3 (`article.tex:475`).
- **Original claim**:
  Let $E = |\mathcal{E}_r(v)|$, $E^- = |\mathcal{E}_r^-(v)|$, $\phi = \phi_{\mathrm{simp}}(\mathcal{B}_r(v)) = 2(E / E^-) - 1$, and $\hat{\phi} = 2(\hat{E} / \hat{E}^-) - 1$. Defining $L = \frac{1 - \epsilon}{1 + \gamma}$ and $U = \frac{1 + \epsilon}{1 - \gamma}$, the proof in Appendix B.1 correctly deduces on the intersection event $A \cap B = \{\hat{E}/E \in (1 - \epsilon, 1 + \epsilon)\} \cap \{\hat{E}^-/E^- \in (1 - \gamma, 1 + \gamma)\}$ (with $0 \le \gamma < 1$) that
  $$\frac{\hat{E}/\hat{E}^-}{E/E^-} \in (L, U),$$
  and then asserts at line 834:
  $$2\frac{\hat{E}}{\hat{E}^-} - 1 \in \left(L \cdot \left(2\frac{E}{E^-} - 1\right),\ U \cdot \left(2\frac{E}{E^-} - 1\right)\right) = (L\phi,\ U\phi).$$
- **Why this is false**:
  Writing $R = E / E^-$ and $\hat{R} = \hat{E} / \hat{E}^-$, the condition $\hat{R} \in (LR, UR)$ transforms under the strictly increasing affine map $x \mapsto 2x - 1$ to
  $$2\hat{R} - 1 \in (2LR - 1,\ 2UR - 1) = \big(L(2R - 1) - (1 - L),\ U(2R - 1) + (U - 1)\big) = \big(L(\phi + 1) - 1,\ U(\phi + 1) - 1\big).$$
  Whenever $\epsilon > 0$ or $\gamma > 0$, we have $L < 1 < U$, so $L(\phi + 1) - 1 = L\phi - (1 - L) < L\phi$ and $U(\phi + 1) - 1 = U\phi + (U - 1) > U\phi$. Thus the lower endpoint $L\phi$ is too large and can exclude $\hat{\phi}$ even when both relative-error events $A$ and $B$ hold. (In contrast, for transitivity $\hat{t} = 3\hat{\Delta}/\hat{w}$ in Theorems 8 and 9, multiplication by $3$ is linear rather than affine, so $(Lt, Ut)$ is exact.)
- **Concrete counterexample**:
  Let $G = P_3$ be the 3-vertex path graph on $\{0, 1, 2\}$ with edges $\{0, 1\}$ and $\{1, 2\}$, centered at $v = 0$ with radius $r = 1$. Then $\mathcal{B}_1(0) = \{0, 1\}$, $E = |\mathcal{E}_1(0)| = 2$, $E^- = |\mathcal{E}_1^-(0)| = 3$, and $\phi = 2(2/3) - 1 = 1/3$. Take $\epsilon = \gamma = 1/10$ (so $L = 9/11$ and $U = 11/9$) and realized estimates $\hat{E} = 37/20$ and $\hat{E}^- = 3$. Then:
  - $\hat{E}/E = 37/40 = 0.925 \in (0.9, 1.1) = (1 - \epsilon, 1 + \epsilon)$,
  - $\hat{E}^-/E^- = 1 \in (0.9, 1.1) = (1 - \gamma, 1 + \gamma)$,
  - $\hat{\phi} = 2(37/60) - 1 = 7/30 \approx 0.2333 < 3/11 \approx 0.2727 = L\phi$, so $\hat{\phi} \notin (L\phi, U\phi) = (3/11, 11/27)$,
  - whereas $\hat{\phi} = 7/30 \in (1/11, 17/27) = (L(\phi + 1) - 1, U(\phi + 1) - 1)$.

  Formalized in [`Papers.arxiv_2101_04610.erratum_line834_conductance_interval_counterexample`](Papers/arxiv_2101_04610/ConcentrationBounds.lean).
- **Amended statements**:
  Replacing $(L\phi, U\phi)$ with $(L(\phi + 1) - 1, U(\phi + 1) - 1)$ restores validity of both Theorem 3 and Theorem 5; formalized in [`Papers.arxiv_2101_04610.chebyshev_bound_conductance_estimator`](Papers/arxiv_2101_04610/ConcentrationBounds.lean) and [`Papers.arxiv_2101_04610.vp_bound_conductance_estimator`](Papers/arxiv_2101_04610/ConcentrationBounds.lean).

### 2. Explicit Domain Hypotheses and Minor Notational Clarifications (Definitions 2–3, Theorems 3, 5, 7–9, and Appendix B.1)

- **Domain restrictions for ratio bounds (Theorems 3, 5, 8, and 9)**:
  In Theorems 3, 5, 8, and 9, deriving the ratio interval $\hat{A}/\hat{B} \in \big(\frac{1-\epsilon}{1+\gamma}\frac{A}{B}, \frac{1+\epsilon}{1-\gamma}\frac{A}{B}\big)$ from the relative-error events $\hat{A}/A \in (1-\epsilon, 1+\epsilon)$ and $\hat{B}/B \in (1-\gamma, 1+\gamma)$ requires $\gamma < 1$ (so that $1 - \gamma > 0$ and $\hat{B} > 0$), $\epsilon \le 1$ (so that $1 - \epsilon \ge 0$ preserves inequality direction when dividing by $\hat{B}$), and positive true counts ($|\mathcal{E}_r(v)|, |\mathcal{E}_r^-(v)| > 0$ in Theorems 3 and 5; $|\Delta_r(v)|, |w_r(v)| > 0$ in Theorems 8 and 9). The formalization includes these hypotheses explicitly.
- **Missing-hat variance typos (Theorems 5, 7, and 9) and Appendix B.1 variance bound**:
  The Vysochanskij–Petunin threshold conditions in Theorem 5 (`article.tex:472`), Theorem 7 (`article.tex:495`), and Theorem 9 (`article.tex:535`) write $\mathrm{Var}(|\mathcal{E}_r(v)|)$, $\mathrm{Var}(|\mathcal{E}_r^-(v)|)$, $\mathrm{Var}(\Delta_r(v))$, and $\mathrm{Var}(w_r(v))$ without hats on the random estimators. Similarly, in Appendix B.1 (`article.tex:794`), the variance bound for the directed edgeball estimator writes $\mathrm{Var}[\widehat{|\mathcal{E}_r^-(v)|}] \le \eta^2 \cdot |\mathcal{E}_r(v)|^2$ instead of $\eta^2 \cdot |\mathcal{E}_r^-(v)|^2$ (the intended $|\mathcal{E}_r^-(v)|^2$ is used immediately afterward in the Chebyshev step at `article.tex:806`). The formalization uses the variances of the random estimators and the intended $|\mathcal{E}_r^-(v)|^2$ factor.
- **Radius indexing and isolated-vertex guard (Definitions 2–3)**:
  Definition 2 (`article.tex:154–159`) and Definition 3 (`article.tex:167–172`) state the inductive ball recurrences "for $r > 1$" rather than $r \ge 1$, and write $\mathcal{B}_r(v) = \bigcup_{w:\{v,w\}\in E} \mathcal{B}_{r-1}(v) \cup \mathcal{B}_{r-1}(w)$, which collapses to $\emptyset$ if $v$ is isolated. In [`Algorithms.lean`](Papers/arxiv_2101_04610/Algorithms.lean), `nodeBallFinset_succ_eq_union` and `edgeBallFinset_succ` prove the unconditional recurrence $\mathcal{B}_{r+1}(v) = \mathcal{B}_r(v) \cup \bigcup_{w \in N(v)} \mathcal{B}_r(w)$ for all $r \ge 0$, while `nodeBallFinset_succ_of_nonempty_neighbors` proves the exact symmetric-union form of Definition 2 under the guard `(G.neighborFinset v).Nonempty`.

## Source & Attribution

- **Title**: *Locating highly connected clusters in large networks with HyperLogLog counters*
- **Author(s)**: Lotte Weedage, Nelly Litvak, Clara Stegehuis
- **Copyright**: Copyright © 2021 Lotte Weedage, Nelly Litvak, Clara Stegehuis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.04610 (`arXiv:2101.04610v1`); DOI: https://doi.org/10.1093/comnet/cnab023; arXiv cs.SI (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2101_04610.lean`](Papers/arxiv_2101_04610/): Top-level public export module re-exporting all formalization submodules.
- [`Papers/arxiv_2101_04610/Algorithms.lean`](Papers/arxiv_2101_04610/Algorithms.lean):
  - HyperLogLog counter state `HLLRegisters`, register updates `hllAdd` and `hllUnion`, normalizing constant `hllAlpha`, cardinality estimator `hllSize`, idempotence/commutativity lemmas, and the ideal-multiset predicate `IsIdealMultiset` (Section 2.1, Definition 1; Appendix A, Algorithm A.1).
  - Ball vertex sets `nodeBallFinset`, inductive neighborhood-union recurrence, and exactness of `HyperBall` register unions `hyperBallIter` (Section 2.2, Definition 2; Appendix A, Algorithm A.2).
  - Undirected edgeballs `edgeBallFinset` and recurrence (Section 2.3, Definition 3, Algorithm 1), directed out-/in-edgeballs `outEdgeBallFinset` and `inEdgeBallFinset` with endpoint-symmetry bijection (Section 3.1, Definitions 5–6, Algorithm 2), and triangle, wedge, and graphlet ball sets `triangleBallFinset`, `wedgeBallFinset`, and `graphletBallFinset` (Sections 3.2–3.3, Algorithms 3–4).
- [`Papers/arxiv_2101_04610/GraphMeasures.lean`](Papers/arxiv_2101_04610/GraphMeasures.lean):
  - Edge boundary `edgeBoundaryFinset`, vertex volume `vertexVolume`, conductance `conductance`, simplified conductance `simplifiedConductance`, and their equality when $\mathrm{vol}(S) \le |E|$ (Section 3.1, Definition 4).
  - Exact ball-subgraph identities $|\mathcal{E}_r^-(v)| = \mathrm{vol}(\mathcal{B}_r(v))$ and $|\delta(\mathcal{B}_r(v))| = 2|\mathcal{E}_r(v)| - |\mathcal{E}_r^-(v)|$, yielding $\phi_{\mathrm{simp}}(\mathcal{B}_r(v)) = 2|\mathcal{E}_r(v)| / |\mathcal{E}_r^-(v)| - 1$ (Section 3.1, Theorem 2).
  - Global and ball transitivity `transitivity` and `ballTransitivity` (Section 4.3, Definition 7) and the ratio estimators `conductanceEstimator` and `transitivityEstimator`.
- [`Papers/arxiv_2101_04610/ConcentrationBounds.lean`](Papers/arxiv_2101_04610/ConcentrationBounds.lean):
  - Vysochanskij–Petunin's inequality `vysochanskij_petunin_inequality` and `vysochanskij_petunin_inequality_of_div_gt` (Section 4.1, Theorem 4).
  - Chebyshev and Vysochanskij–Petunin concentration bounds for single HyperLogLog cardinality estimators and ball triangle counts `chebyshev_bound_single_estimator`, `chebyshev_bound_triangle_estimator`, `vp_bound_single_estimator`, and `vp_bound_triangle_estimator` (Section 4.2, Theorems 6–7; Appendix B.2).
  - Relative-error concentration bounds and ratio propagation for ball transitivity `chebyshev_bound_transitivity_estimator` and `vp_bound_transitivity_estimator` (Section 4.3, Theorems 8–9).
  - Repaired Chebyshev and Vysochanskij–Petunin concentration bounds for ball conductance `chebyshev_bound_conductance_estimator` and `vp_bound_conductance_estimator` (Section 4.1, Theorems 3 and 5; Appendix B.1), together with a concrete graph counterexample `erratum_line834_conductance_interval_counterexample` to the unshifted interval in Appendix B.1.
- [`PaperLib/Probability/Moments/VysochanskijPetunin.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Moments/VysochanskijPetunin.lean):
  - Reusable formalization of Khintchine unimodality (`MeasureTheory.IsUnimodalAbout`, `ProbabilityTheory.IsKhintchineUnimodal`), density-to-measure bridge (`ProbabilityTheory.isKhintchineUnimodal_of_isUnimodal_density`), and the Vysochanskij–Petunin inequality (`ProbabilityTheory.vysochanskij_petunin`) proved under standard Lean axioms.

## Scope

- All definitions, constructions, and theorems in this formalization (Definitions 1–7, Algorithms 1–4 and A.1–A.2, and Theorems 2–9) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- Theorems 3 and 5–9 take the asymptotic HyperLogLog expectation and variance bounds of Theorem 1 (quoted from P. Flajolet, É. Fusy, O. Gandouet, and F. Meunier, *"HyperLogLog: the analysis of a near-optimal cardinality estimation algorithm"*, *Discrete Math. Theor. Comput. Sci. Proc. AH*, 2007, pp. 127–146) as explicit hypotheses on the HyperLogLog estimators; deriving Theorem 1 unconditionally from the hash probability space requires analytic Poissonization/de-Poissonization and Mellin-transform asymptotics.
- Sections 5 and 6 report empirical experiments on synthetic LFR benchmarks and real-world networks (`com-DBLP`, `com-Amazon`) rather than formal mathematical theorems.
- See `## Formalization Notes` for the formalization notes on Appendix B.1 (Theorem 3 and Theorem 5), domain hypotheses, and minor source typos.
