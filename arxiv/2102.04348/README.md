# `arxiv-2102.04348`: Semi-Streaming Algorithms for Submodular Matroid Intersection

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standard Lean axioms, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of:

> Paritosh Garg, Linus Jordan, and Ola Svensson,
> *Semi-Streaming Algorithms for Submodular Matroid Intersection*,
> Mathematical Programming (2022), `arXiv:2102.04348v1`.

Umbrella module: [`Papers/arxiv_2102_04348.lean`](Papers/arxiv_2102_04348/) (`'Papers.arxiv_2102_04348'`).

## Source & Attribution

- **Title**: *Semi-Streaming Algorithms for Submodular Matroid Intersection*
- **Author(s)**: Paritosh Garg, Linus Jordan, Ola Svensson
- **Copyright**: Copyright © 2021 Paritosh Garg, Linus Jordan, Ola Svensson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.04348 (`arXiv:2102.04348v1`; published in *Mathematical Programming*, 2022, DOI: https://doi.org/10.1007/s10107-022-01858-9)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture: `PaperLib` Infrastructure & `Papers/arxiv_2102_04348/`

### Reusable `PaperLib` Modules

* [`PaperLib/Combinatorics/Matroid/Kernel.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Matroid/Kernel.lean):
  Ordered matroid dominance (`Matroid.domSet`), Knaster–Tarski fixed-point proof of Fleiner's
  two-matroid kernel theorem (`Matroid.exists_isMatroidKernelOn_finite`,
  `Matroid.exists_isMatroidKernelOn_finset`, `Matroid.exists_isMatroidKernel`), greedy weighted
  optimality of dominating independent sets (`Matroid.Indep.sum_le_sum_of_subset_domSet`), positive
  and negative `Fin 3` witnesses, and 3-matroid kernel nonexistence.
* [`PaperLib/Optimization/Combinatorial/SubmodularSampling.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Combinatorial/SubmodularSampling.lean):
  Lovász–Jensen convexity and Buchbinder–Feldman–Naor–Schwartz (`\ref{buchbinder14}`) marginal-bounded
  random-subset and union-shift inequalities (`TauCeti.IsSubmodular.one_sub_mul_le_pmf_expect_union`,
  etc.) together with correlated `Fin 2` tightness and sharpness witnesses.
* Additional existing `PaperLib` modules reused directly:
  `PaperLib.Combinatorics.Matroid.Rank`, `PaperLib.Combinatorics.Matroid.BasisExchange`,
  `PaperLib.Combinatorics.Domination.Basic`,
  `PaperLib.Probability.ProbabilityMassFunction.ProductDistribution`.

### `Papers/arxiv_2102_04348/` Modules & Source Mapping

All declarations in `Papers/arxiv_2102_04348/` live inside `namespace Papers.arxiv_2102_04348`.

| Module | Informal Source Correspondence (`arXiv:2102.04348`) | Main Formalized Declarations (`Papers.arxiv_2102_04348.*`) |
| :--- | :--- | :--- |
| `ThresholdBasis.lean` | `arxiv.tex`: `w_i^*(e)`, `\eqref{eq:adapt1}`, `T_i` | `thresholdWeight`, `realThreshold`, `IsThresholdBasis`, `updateThresholdBasis` |
| `Stream.lean` | `arxiv.tex`: Alg. `\ref{mlr2}`, `\ref{ssmlr}`, `\ref{ssmlrk}`, Lem. `\ref{goodsubset}` | `runLocalRatio`, `runLocalRatioTwo`, `LocalRatioInvariant`, `goodsubset_subset`, `goodsubset_eq`, `goodsubset_global_opt`, `erratum1_loop_counterexample` |
| `BipartiteMatching.lean` | `arxiv.tex`: Alg. `\ref{lr}`, `\eqref{eq:adapt1}`, Fig. `\ref{fig:simpleLR}` (`LRExampleFigure.tex`) | `bipartiteIncMatroid`, `runMatchingLR`, `runLocalRatioTwo_bipartite_eq_runMatchingLR`, `fig_simpleLR_example` |
| `LocalRatio.lean` | `arxiv.tex`: Sec. `\ref{sec:counterexample}`, `\ref{gee}`, `\ref{lemma:atleastgain}`, `\ref{nfty}`, Thm. `\ref{k2}` | `counterexample_no_constant_approx`, `gee`, `nfty`, `atleastgain`, `k2`, `k2_alpha`, `exists_k2_nontrivial_witness` |
| `ReplacementStacks.lean` | `arxiv.tex`: Replacement stacks (`697–712`) & rank-zero stream guards | `runLocalRatio_eq_empty_of_rk_eq_zero`, `runStacks`, `ReplaceStackInvariant`, `runStacks_geom_growth_strict`, `exists_replaceStackInvariant_nontrivial` |
| `SemiStreaming.lean` | `arxiv.tex`: Lem. `\ref{streaming}`, Thm. `\ref{mainresult}`, `2α` tightness (`736–738`) | `semiStreaming_deletion_bound`, `semiStreaming_mem_card_le`, `streaming`, `mainresult`, `mainresult_eps`, `streaming_rank`, `mainresult_rank`, `bipartite_two_alpha_tightness`, `exists_mainresult_nontrivial_witness` |
| `MoreThanTwo.lean` | `arxiv.tex`: Sec. `\ref{morethantwo}`, Prop. `\ref{3bad}`, Remark (`896–898`), Conj. `\ref{conj}` | `badM`, `runLocalRatio_badM_spec`, `proposition_3bad`, `proposition_3bad_arrival_order`, `proposition_3bad_remark`, `KMatroidLocalRatioConjecture`, `FullKMatroidLocalRatioConjecture`, `kMatroidLocalRatioConjecture_one`, `kMatroidLocalRatioConjecture_two`, `k_matroid_tightness_remark` |
| `SubmodularAlg.lean` | `submodular_extension.tex`: Alg. `\ref{submodular_alg}`, `\ref{submodular_lem1}`, `3`, `4`, `5` | `submodularCoinPMF`, `submodularState`, `submodular_lem1`, `submodular_lem3`, `submodular_lem4`, `submodular_lem5`, submodular boundary counterexamples |
| `SubmodularStreaming.lean` | `submodular_extension.tex`: `\ref{submodular_lem2}`, Thm. `\ref{submodular_th1}`, Remark (`184–186`) | `submodular_lem2`, `submodular_th1_nonmonotone*`, `submodular_th1_monotone*`, `submodular_th1_no_deletion`, `exists_submodular_th1_nontrivial_witness` |

## Formalization Notes

During formalization of `arXiv:2102.04348v1`, four minor
repairable discrepancies in intermediate statements were identified, verified via explicit Lean
counterexamples under standard Lean axioms, and paired with sharp repaired statements while
preserving all main approximation theorems:

1. **Loops in threshold weights $w_i^*(e)$** (`arxiv.tex:386, 513–514, 755, 969`,
   `arXiv:2102.04348v1`): The algorithms define
   $w_i^*(e) = \max\bigl(\{0\} \cup \{\theta \in \mathbb{R} : e \in \mathrm{span}_{M_i}(\{f \in S \mid w_i(f) \ge \theta\})\}\bigr)$.
   Whenever $e \in \mathrm{span}_{M_i}(\emptyset)$ is a loop of $M_i$, $\{f \in S \mid w_i(f) \ge \theta\}$
   spans $e$ for every $\theta \in \mathbb{R}$ (even when $S = \emptyset$), so the threshold set
   equals $\mathbb{R}$ and has no real maximum; clamping it to $0$ causes a loop with $w(e) > 0$
   to be accepted with $g(e) = w(e) > 0$ and breaks Lemma `\ref{goodsubset}` ($w_i(T_i) = g(S)$)
   because no $M_i$-independent subset $T' \subseteq \{e\}$ can contain $e$ ($w_i(T') = 0 < w(e)$).
   On $M_1 = \mathrm{loopyOn}(\mathrm{Fin}\ 2)$, $M_2 = \mathrm{freeOn}(\mathrm{Fin}\ 2)$,
   $w \equiv 1$, and stream $[0]$, every $M_1$-independent $T' \subseteq \{0\}$ satisfies
   $w(T') = 0 < 1 = w(\{0\})$ (`Papers.arxiv_2102_04348.erratum1_loop_counterexample` in
   `Stream.lean`). The formalization takes `thresholdWeight` in `WithTop ℝ` (`⊤` iff
   `e ∈ M.closure ∅`) and rejects loops in `LocalRatioAccepts`, under which Lemma `\ref{goodsubset}`
   and all downstream theorems hold unconditionally for arbitrary matroids with loops (whenever
   stream elements lie in `(M i).E`).
2. **Deletion-loss factor and guarded space bound in Lemma `\ref{streaming}` / Theorem `\ref{mainresult}`**
   (`arxiv.tex:686–720`, `arXiv:2102.04348v1`):
   - `arxiv.tex:703` writes $w_i(f) < \frac{1}{\varepsilon} g(f)$ and concludes
     $g(S') - g(S) < \varepsilon g(S)$, whereas acceptance with $\alpha = 1 + \varepsilon$ yields
     $w_1^*(f) + w_2^*(f) < \frac{1}{\varepsilon} g(f)$ and thus
     $w_i(f) = w_i^*(f) + g(f) < (1 + \frac{1}{\varepsilon}) g(f)$. On $M_1 = M_2 = U_{1, 3}$,
     $\alpha = 8/5$ ($\varepsilon = 3/5$), $y_0 = 25/9$, $w = (1, 3.21, 7.8)$, and stream
     $[0, 1, 2]$, all three elements are accepted, only $\{2\}$ survives in $S$, and both
     $\frac{1}{\varepsilon} g(1) < w_1(1)$ and $\varepsilon g(S) = 2.028 < 2.21 = g(S' \setminus S)$
     hold strictly (`Papers.arxiv_2102_04348.erratum2_wMat_bound_counterexample` in
     `SemiStreaming.lean`).
   - `arxiv.tex:687, 706` writes $|S| \le r_1 + r_2 + \min(r_1, r_2)\log_\alpha(y/\varepsilon)$,
     which fails when $y < \varepsilon$ (for instance $U_{1, 3}$, $\alpha = 3$, $\varepsilon = 2$,
     $y_0 = 1/4$, stream $[0]$ gives $2 - \log_3 8 < 1 = |S|$), when $\min(r_1, r_2) = 0$
     (where $y_0 = 0$ hits $\log 0$), and omits the $+1$ from $\alpha^{m - 1} < y_0 / (\alpha - 1)$
     across $m$ unprotected elements on a stack
     (`Papers.arxiv_2102_04348.erratum2_memory_bound_counterexample` in `SemiStreaming.lean`).
   - The sharp repaired formalization proves
     $g(S' \setminus S) \le \min(r_1, r_2)\frac{\alpha}{(\alpha - 1)y_0} g(S)$
     (`Papers.arxiv_2102_04348.semiStreaming_deletion_bound`), yielding
     $g(S') \le (1 + \frac{\alpha}{\alpha - 1}\delta^2) g(S) \le (1 + \alpha\delta) g(S)$ and
     $g(S') \le (1 + \varepsilon(1 + \varepsilon)) g(S)$
     (`Papers.arxiv_2102_04348.semiStreaming_two_deletion_bound_eps`), together with the guarded
     prefix space bound
     $r_1 + r_2 + (\text{if } \min(r_1, r_2) = 0 \text{ then } 0 \text{ else } \min(r_1, r_2)\max(0, 1 + \log_\alpha(y_0 / \varepsilon)))$
     at every stream prefix `L' <+: L` (`Papers.arxiv_2102_04348.streaming`, `mainresult`,
     `mainresult_eps`, `streaming_rank`, `mainresult_rank`), preserving the
     $2(1 + \varepsilon)(1 + \varepsilon(1 + \varepsilon)) = 2(1 + 2\varepsilon + o(\varepsilon))$ and
     $(2 + \varepsilon')$-approximation guarantees for every $\varepsilon, \varepsilon' > 0$.
3. **Missing $-f(\emptyset)$ term in Lemma `\ref{submodular_lem3}`**
   (`submodular_extension.tex:103–109`, `arXiv:2102.04348v1`): The source states
   $g(S_f') \ge (1 - 1/\alpha) f(S_f')$ for nonnegative submodular $f$ without assuming
   $f(\emptyset) = 0$, whereas telescoping marginal gains $w(e) = f(S \cup \{e\}) - f(S)$ yields
   $w(S_f') \ge f(S_f') - f(\emptyset)$. For the positive monotone submodular function
   $f(S) = 3$ if $0 \in S$ else $2$ on `Fin 3` with $M_1 = M_2 = U_{1, 3}$, $\alpha = 2$,
   $q = 1$, and stream $[0]$, we have $S_f' = \{0\}$ and $g(S_f') = 1 < 3/2 = (1 - 1/2) f(\{0\})$
   (`Papers.arxiv_2102_04348.erratum3_submodular_lem3_counterexample` in `SubmodularAlg.lean`).
   `Papers.arxiv_2102_04348.submodular_lem3` proves the sharp bound
   $(1 - 1/\alpha)(f(S_f') - f(\emptyset)) \le g(S_f')$. Theorem `\ref{submodular_th1}` remains
   unconditionally valid for all nonnegative submodular $f$ (without requiring $f(\emptyset) = 0$,
   and in the monotone case whenever $0 \le f(\emptyset)$) because
   `Papers.arxiv_2102_04348.submodular_lem5` supplies $f(\emptyset) + g(S_f) \le f(T)$, whose
   $f(\emptyset)$ term compensates for $(1 - 1/\alpha) f(\emptyset)$ whenever
   $(2\alpha + \frac{\alpha}{\alpha - 1}) C_{\mathrm{del}} \ge 1$.
4. **Deletion-loss factor and guarded space bound in Lemma `\ref{submodular_lem4}`**
   (`submodular_extension.tex:114–119`, `arXiv:2102.04348v1`): Lemma `\ref{submodular_lem4}`
   invokes Lemma `\ref{streaming}` with $\delta \in (0, \alpha - 1]$ and
   $y = \min(r_1, r_2)/\delta^2$, inheriting both Note 2 discrepancies
   (`Papers.arxiv_2102_04348.erratum4_submodular_lem4_deletion_counterexample` and
   `Papers.arxiv_2102_04348.erratum4_submodular_lem4_memory_counterexample` in
   `SubmodularAlg.lean`). `Papers.arxiv_2102_04348.submodular_lem4` proves both
   $g(S_f') \le (1 + \frac{\alpha}{\alpha - 1}\delta^2) g(S_f)$ and
   $g(S_f') \le (1 + \alpha\delta) g(S_f)$ together with the guarded prefix memory bound at every
   prefix `0 ≤ m ≤ L.length`, and `SubmodularStreaming.lean` propagates both bounds to
   Theorem `\ref{submodular_th1}`, still yielding $(4 + 2\sqrt{3} + \varepsilon')$ (non-monotone) and
   deterministic $(3 + 2\sqrt{2} + \varepsilon')$ (monotone) approximations for every $\varepsilon' > 0$.

## Build & Verification

Run separately from repository root:

```bash
lake build --no-ansi -q PaperLib.Combinatorics.Matroid.Kernel PaperLib.Optimization.Combinatorial.SubmodularSampling 'Papers.arxiv_2102_04348'
lake exe runLinter --no-build PaperLib.Combinatorics.Matroid.Kernel PaperLib.Optimization.Combinatorial.SubmodularSampling 'Papers.arxiv_2102_04348'
lake env .lake/build/bin/module-system PaperLib.Combinatorics.Matroid.Kernel PaperLib.Optimization.Combinatorial.SubmodularSampling 'Papers.arxiv_2102_04348'
```
