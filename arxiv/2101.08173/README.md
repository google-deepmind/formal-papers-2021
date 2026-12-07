# Quasirandom Graphs and the Pantograph Equation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the preprint:

> Asaf Shapira and Mykhaylo Tyomkyn, *Quasirandom Graphs and the Pantograph Equation*, `arXiv:2101.08173v2` (2021-01-20).

Every definition, example, proposition, lemma, and theorem of the compiled LaTeX source (`main.tex`, `arXiv:2101.08173v2`) is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported megatheorems, and zero open-conjecture hypotheses.

## Source & Attribution

- **Title**: *Quasirandom Graphs and the Pantograph Equation*
- **Creators / Authors**: Asaf Shapira (School of Mathematics, Tel Aviv University, Israel) and Mykhaylo Tyomkyn (Department of Applied Mathematics, Charles University, Czech Republic)
- **Source**: `arXiv:2101.08173v2` (2021-01-20), https://arxiv.org/abs/2101.08173
- **Copyright**: Copyright © 2021 Asaf Shapira and Mykhaylo Tyomkyn, retained under the source license.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the licensed material is provided "as-is" and "as-available", without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2101_08173.lean` and `Papers/arxiv_2101_08173/*.lean`, together with `README.md`, constitute an AI-generated formalization adapted from the `arXiv:2101.08173v2` preprint, translating its definitions, examples, lemmas, and proofs into Lean 4 on `SimpleGraph`, `Polynomial`, `Measure`, and `Graphon` carriers.
- **Non-Endorsement Notice**: No endorsement by, sponsorship by, or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Overview

A sequence of finite simple graphs $G_k$ with $|V(G_k)| \to \infty$ is **$p$-quasirandom** ($0 < p < 1$) if it satisfies any—and hence all—of the three Chung–Graham–Wilson conditions (`Theorem 1`, ``): `(P1)` $(1 + o(1)) p n^2$ labeled edges and $(1 + o(1)) p^4 n^4$ labeled $4$-cycles $C_4$; `(P2)` $(1 + o(1)) p^{|E(H)|} n^{|V(H)|}$ labeled copies of every fixed finite graph $H$; and `(P3)` $(1 + o(1)) p |S|^2$ labeled edges induced on every vertex subset $S \subseteq V(G_k)$ of size $|S| \ge c n$. A family $\mathcal{F}$ of finite graphs is **forcing** if matching the asymptotic labeled copy counts $(1 + o(1)) p^{|E(F)|} n^{|V(F)|}$ for every $F \in \mathcal{F}$ implies $p$-quasirandomness for all $0 < p < 1$.

Answering a question of P. Horn, Shapira and Tyomkyn prove that neither any finite clique family $\mathcal{K}_k = \{K_2, \dots, K_k\}$ ($k \ge 2$) nor the infinite family $\mathcal{K} = \{K_2, K_3, \dots\}$ of all finite cliques is forcing—and that $\mathcal{K}$ fails to be forcing at *every* density $0 < p < 1$:

1. **The pantograph equation and Mahler's deformed exponential** (`PaperLib/Analysis/ODE/Pantograph/{DeformedExp,PantographIVP,BinomialDeformedPoly,Hadamard}.lean`, `FiniteCliques.lean`, `InfiniteGraphon.lean`): Mahler's deformed exponential $f_p(z) = \sum_{j=0}^{\infty} \frac{p^{\binom{j}{2}}}{j!} z^j$ (`Pantograph.deformedExp`, `Pantograph.realDeformedExp`) is the unique globally differentiable solution to the pantograph initial-value problem $y'(x) = y(p x)$, $y(0) = 1$ for $|p| \le 1$ (`pantograph_ode_unique_solution`), defines an entire function of growth order $0$ for $|p| < 1$ (`Pantograph.growthOrder_deformedExp_eq_zero`, `Pantograph.tendsto_levin_coeff_order_deformedExp`), and factors globally for $0 < p < 1$ as $f_p(z) = \prod_{i=0}^{\infty} (1 + c_i z)$ over strictly decreasing positive reciprocal roots $1 > c_0 > c_1 > \cdots > 0$ satisfying $\sigma_k(c) = p^{\binom{k}{2}} / k!$ and $c_0 \ge 1 - p$ (`Pantograph.tprod_one_add_deformedExpReciprocals_eq_deformedExp`, `Pantograph.tsum_prod_deformedExpReciprocals_card`, `Pantograph.one_sub_le_deformedExpReciprocals_zero`, proved under standard Lean axioms via $1/p$-separated real-rootedness of the binomial deformed polynomials $F_{N, p}(x) = \sum_{j=0}^N \binom{N}{j} p^{\binom{j}{2}} x^j$).
2. **Chung–Graham–Wilson equivalence and forcing families** (`Quasirandom.lean`, `Forcing.lean`): formalizes `HasAsymptoticLabelledCopyCount`, `QuasirandomP1`, `QuasirandomP2`, `QuasirandomP3`, their full equivalence `chung_graham_wilson_tfae` for $0 < p < 1$, `IsPQuasirandomSeq`, `IsQuasirandomSeq`, the linear-sized independent-set obstruction `not_isPQuasirandomSeq_of_frequently_indepSet`, `IsForcingAt`, `IsForcing`, and the forcing property of $\{K_2, C_4\}$ (`isForcing_edgeAndFourCycleFamily`).
3. **Examples 1–4, binomial random graphs, Paley graphs, and non-forcing families** (`Examples.lean`, `PaleyAndNonForcing.lean`): formalizes exact and asymptotic star counts in $K_{n/2, n/2}$ (``), cycle counts in cliques and cliques plus isolated vertices (``), high-probability subgraph counts and properties `(P1)` and `(P3)` in $G(n, p)$ (``, `binomialRandom_labelledCopyCount_whp`, `binomialRandom_quasirandomP1_whp`, `binomialRandom_quasirandomP3_whp`), $(1/2)$-quasirandomness of prime Paley graphs (``, `isPQuasirandomSeq_paleyGraph_zmod`, `isPQuasirandomSeq_paleySeqGraph`), and non-forcing of the infinite families of all cycles, all stars, and all trees (`not_isForcingAt_allCyclesFamily`, `not_isForcing_allStarsFamily`, `not_isForcing_allTreesFamily`).
4. **Finite clique families via Kurtz's real-root criterion** (`FiniteCliques.lean`, `PaperLib/Analysis/Polynomial/KurtzRealRoots.lean`, `PaperLib/Analysis/ODE/Pantograph/TruncatedDeformedExp.lean`): proves Kurtz's $4$-log-concavity criterion (`kurtz_real_distinct_roots`) and sharpness of the constant $4$ (`kurtz_constant_four_best_possible`), factors the degree-$k$ Taylor truncation $f_{p, k}(x) = \prod_{i=0}^{k-1} (1 + c_i x)$ for $0 < p \le 1/4$ with $c_0 \ge 1 - p \ge 3/4$, constructs the deterministic complete $k$-partite graphs $G_{k, p}(n)$ (`pantographFiniteGraph`), proves Theorem 2 (`exists_seq_clique_counts_and_indepSet_half`, `not_isForcingAt_cliqueFamilyUpTo`, `not_isForcing_cliqueFamilyUpTo`), and proves that $f_{p, k}$ acquires non-real complex roots whenever $k \ge 2$ and $p > 1/2$ (`exists_imaginary_root_truncDeformedExp_of_half_lt`).
5. **Infinite clique family for all $0 < p < 1$ via infinite-partite graphons** (`InfiniteGraphon.lean`, `InfiniteCliques.lean`): partitions $[0, 1]$ into intervals of lengths $c_0, c_1, \dots$ (`pantographInfinitePartOf`) to construct the `[0, 1]`-vertex graph `pantographInfiniteGraph` and graphon `pantographGraphon` having uniform $k$-clique probability $p^{\binom{k}{2}}$ for every $k \ge 2$ and an edgeless interval of length $1 - p$ (``), samples random $n$-vertex induced subgraphs (`pantographSampledGraph`) to extract deterministic witnesses $G_{k, p, \varepsilon}(n)$ (`exists_deterministic_graph_clique_bounds_and_indepSet`), and diagonalizes at $\varepsilon_k = 1/k$ to prove Theorem 3 (`not_isForcingAt_allCliquesFamily`, `not_isForcing_allCliquesFamily`).

## Section-to-Module Mapping

| Paper section (`arXiv:2101.08173v2`) | Source items | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 1 | Autonomous & pantograph IVPs, Mahler's deformed exponential `` | `Papers/arxiv_2101_08173/FiniteCliques.lean`, `PaperLib/Analysis/ODE/Pantograph/{DeformedExp,PantographIVP}.lean` | `Papers.arxiv_2101_08173.autonomous_ode_unique_solution`, `Papers.arxiv_2101_08173.pantograph_ode_unique_solution`, `Papers.arxiv_2101_08173.realDeformedExp_one_eq_exp` |
| Section 2 | Asymptotic copy counts, properties `(P1)`–`(P3)`, Theorem 1 (``), forcing families, $\{K_2, C_4\}$ | `Papers/arxiv_2101_08173/Quasirandom.lean`, `Papers/arxiv_2101_08173/Forcing.lean` | `Papers.arxiv_2101_08173.HasAsymptoticLabelledCopyCount`, `Papers.arxiv_2101_08173.chung_graham_wilson_tfae`, `Papers.arxiv_2101_08173.IsPQuasirandomSeq`, `Papers.arxiv_2101_08173.IsForcing`, `Papers.arxiv_2101_08173.isForcing_edgeAndFourCycleFamily` |
| Section 2 | Examples 1–3 (``, ``, ``), $G(n, p)$ `(P1)` & `(P3)` | `Papers/arxiv_2101_08173/Examples.lean` | `Papers.arxiv_2101_08173.labelledCopyCount_completeBipartiteGraph_star`, `Papers.arxiv_2101_08173.cliqueOnPrefix`, `Papers.arxiv_2101_08173.binomialRandom_labelledCopyCount_whp`, `Papers.arxiv_2101_08173.binomialRandom_quasirandomP1_whp`, `Papers.arxiv_2101_08173.binomialRandom_quasirandomP3_whp` |
| Section 2 | Example 4 (``), Paley graphs, cycles/stars/trees non-forcing | `Papers/arxiv_2101_08173/PaleyAndNonForcing.lean` | `Papers.arxiv_2101_08173.isPQuasirandomSeq_paleyGraph_zmod`, `Papers.arxiv_2101_08173.isPQuasirandomSeq_paleySeqGraph`, `Papers.arxiv_2101_08173.not_isForcingAt_allCyclesFamily`, `Papers.arxiv_2101_08173.not_isForcing_allTreesFamily`, `Papers.arxiv_2101_08173.not_isForcing_allStarsFamily` |
| Section 2 & Section 3.1 | Proposition 3 (``), Footnote 4, Theorem 2 (``), $p > 1/2$ non-real roots | `Papers/arxiv_2101_08173/FiniteCliques.lean`, `PaperLib/Analysis/Polynomial/KurtzRealRoots.lean`, `PaperLib/Analysis/ODE/Pantograph/TruncatedDeformedExp.lean` | `Papers.arxiv_2101_08173.kurtz_real_distinct_roots`, `Papers.arxiv_2101_08173.kurtz_constant_four_best_possible`, `Papers.arxiv_2101_08173.pantographFiniteGraph`, `Papers.arxiv_2101_08173.exists_seq_clique_counts_and_indepSet_half`, `Papers.arxiv_2101_08173.not_isForcing_cliqueFamilyUpTo`, `Papers.arxiv_2101_08173.exists_imaginary_root_truncDeformedExp_of_half_lt` |
| Section 2 & Section 3.2 | Lemma 4 (``), Hadamard product ``, $G_{k, p, \varepsilon}(n)$, Theorem 3 (``) | `Papers/arxiv_2101_08173/InfiniteGraphon.lean`, `Papers/arxiv_2101_08173/InfiniteCliques.lean`, `PaperLib/Analysis/ODE/Pantograph/{BinomialDeformedPoly,Hadamard}.lean` | `Papers.arxiv_2101_08173.pantographInfiniteGraph`, `Papers.arxiv_2101_08173.pantographInfiniteGraph_clique_prob`, `Papers.arxiv_2101_08173.pantographInfiniteGraph_indep_interval`, `Papers.arxiv_2101_08173.exists_deterministic_graph_clique_bounds_and_indepSet`, `Papers.arxiv_2101_08173.not_isForcingAt_allCliquesFamily`, `Papers.arxiv_2101_08173.not_isForcing_allCliquesFamily` |

## Verification

From the repository root, build and verify the modules and their foundational axioms with:

```bash
lake build --no-ansi -q PaperLib.Analysis.Polynomial.KurtzRealRoots \
  PaperLib.Analysis.ODE.Pantograph.DeformedExp \
  PaperLib.Analysis.ODE.Pantograph.PantographIVP \
  PaperLib.Analysis.ODE.Pantograph.TruncatedDeformedExp \
  PaperLib.Analysis.ODE.Pantograph.BinomialDeformedPoly \
  PaperLib.Analysis.ODE.Pantograph.Hadamard \
  'Papers.arxiv_2101_08173'
lake exe runLinter --no-build PaperLib.Analysis.Polynomial.KurtzRealRoots \
  PaperLib.Analysis.ODE.Pantograph.DeformedExp \
  PaperLib.Analysis.ODE.Pantograph.PantographIVP \
  PaperLib.Analysis.ODE.Pantograph.TruncatedDeformedExp \
  PaperLib.Analysis.ODE.Pantograph.BinomialDeformedPoly \
  PaperLib.Analysis.ODE.Pantograph.Hadamard \
  'Papers.arxiv_2101_08173'
lake exe axioms --module 'Papers.arxiv_2101_08173'
```
