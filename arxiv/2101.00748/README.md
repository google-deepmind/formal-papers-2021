# Cycles of Arbitrary Length in Distance Graphs on $\mathbb{F}_q^d$ (`arXiv:2101.00748v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alex Iosevich, Gail Jardine, and Brian McDonald, *Cycles of arbitrary length in distance graphs on $\mathbb{F}_q^d$* (`arXiv:2101.00748v1`, `main.tex`).

All definitions, lemmas, propositions, theorems, and corollaries compiled in `main.tex` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2101_00748`, with zero `sorry`s, no extra axioms or megatheorems, and no `[DecidableEq F]` assumptions on public APIs. Statement completions (odd characteristic `ringChar F ≠ 2` for algebraic distance graphs, the `0 < δ < 1 / (2 ⌊n / 2⌋ ^ 2)` range in  and , the main-term factor in , and fixed edge value `= t` in $C_n^{\mathrm{dist}}$) are documented with formal counterexamples in [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2101_00748/Errata.lean), and joint non-vacuity is verified by `Papers.arxiv_2101_00748.joint_nonvacuity_witness`.

## Source & Attribution

- **Title**: *Cycles of arbitrary length in distance graphs on $\mathbb{F}_q^d$*
- **Author(s)**: Alex Iosevich, Gail Jardine, Brian McDonald
- **Copyright**: Copyright © 2021 Alex Iosevich, Gail Jardine, Brian McDonald (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.00748 (`arXiv:2101.00748`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and their [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`../arxiv-2101.00748.lean`](Papers/arxiv_2101_00748/): Root umbrella re-exporting all 12 submodules.
- [`Defs.lean`](Papers/arxiv_2101_00748/Defs.lean): Quadratic norm/distance (`sqNorm`, `sqDist`), discrete spheres (`sphereSet`, `sphereIndicator`), simple graphs (`distGraph`, `prodSimpleGraph`, `phiSimpleGraph`), $\{0, 1\}$ kernels, counting-measure $\ell^1/\ell^2$ norms, edge operators, smoothing (`IsSmoothingOfOrder`), path/pinned-path/cycle/non-degenerate-cycle enumerators, `SimpleGraph.Walk` equivalences, and asymptotic exponents/constants.
- [`SphereFourier.lean`](Papers/arxiv_2101_00748/SphereFourier.lean): Finite-field DFT (`ffDFT`, `ffDFT2`), Fourier inversion and Plancherel identities, sphere cardinality bounds, Kloosterman/Salié sphere Fourier decay, Iosevich–Rudnev functional/edge bounds (, ), and distance smoothing (, ).
- [`DotProductPaths.lean`](Papers/arxiv_2101_00748/DotProductPaths.lean): Dot-product bilinear functional, Hart–Iosevich edge estimate (, ), dot-product smoothing, Blakley–Roy lower bound, odd/even recursive decompositions, and dot-product path asymptotic.
- [`FunctionalCycleBounds.lean`](Papers/arxiv_2101_00748/FunctionalCycleBounds.lean): Double-kernel functionals (`distDoubleSum`, `prodDoubleSum`), cycle-to-double-sum identities, Fourier remainder bounds, and functional bounds (, , ).
- [`DistPathsAndPinned.lean`](Papers/arxiv_2101_00748/DistPathsAndPinned.lean): Distance-path asymptotic (`[BCCHIP]` / ), pinned-path $\ell^2$ and marginal calculations, and path-product estimates.
- [`CycleAsymptotics.lean`](Papers/arxiv_2101_00748/CycleAsymptotics.lean): Unified distance and dot-product cycle asymptotics (, , , ) plus near-threshold slack bounds for subset pruning.
- [`TreePruning.lean`](Papers/arxiv_2101_00748/TreePruning.lean): Degree-pruned subsets (`prunedDistSet`, `prunedProdSet`), Chebyshev first- and second-moment pruning bounds, tree-homomorphism and embedding counts, spanning-supergraph counts ($2^{\binom{r+1}{2} - r}$), and Cayley's formula ($(r+1)^{r-1}$).
- [`TreeLemma.lean`](Papers/arxiv_2101_00748/TreeLemma.lean): Leaf-deletion tree-homomorphism induction and the repaired tree-homomorphism lemma with its $n_T^* \le 2|E|^{r+1}/q^r$ corollary.
- [`TreeCounting.lean`](Papers/arxiv_2101_00748/TreeCounting.lean): $\lambda = 3$ tree-homomorphism bounds and the unconditional tree-embedding asymptotic.
- [`DegenCycles.lean`](Papers/arxiv_2101_00748/DegenCycles.lean): Degenerate cycle bounds on $\lambda = 3$ degree-pruned subsets via spanning trees ($3 \le d$) and planar common-neighbor closed walks ($d = 2$, $n \ge 5$).
- [`NonDegenerateCycles.lean`](Papers/arxiv_2101_00748/NonDegenerateCycles.lean): Non-degenerate cycle asymptotics, existence of non-degenerate `SimpleGraph.Walk.IsCycle` cycles for $3 \le d$, and `joint_nonvacuity_witness`.
- [`Errata.lean`](Papers/arxiv_2101_00748/Errata.lean): Verified counterexamples for characteristic $2$, omitted $\delta$ bounds, the unscaled RHS of , and unconstrained equal-distance $4$-tuples.

## Source Correspondence

| Source label / item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2101_00748` | Module |
| :--- | :--- | :--- |
| ,  (`126-131`) | `abs_sum_distKernel_sub_le`, `distPathCount_one_eq_sum_distKernel`, `abs_distPathCount_one_sub_le` | `SphereFourier.lean` |
| ,  (`132-137`) | `abs_sum_prodKernel_sub_le`, `abs_prodPathCount_one_sub_le` | `DotProductPaths.lean` |
| $C_n^{\mathrm{dist}}$, $C_n^{\mathrm{prod}}$ (`138-145`) | `IsDistCycleTuple`, `IsProdCycleTuple`, `distCycleCount`, `prodCycleCount`, `distCycleCount_eq_natCard_closedWalks` | `Defs.lean` |
|  (`147-174, 683-725`) | `abs_{dist,prod}CycleCount_{four,five}_sub_le`, `abs_{dist,prod}CycleCount_sub_le_of_six_le`, `{dist,prod}CycleCount_le_two_mul_of_main_hyp` | `CycleAsymptotics.lean` |
|  (`176-194, 752-794`) | `abs_distCycleCount_sub_le_of_five_le`, `abs_prodCycleCount_sub_le_of_five_le` | `CycleAsymptotics.lean` |
| $\mathcal{N}_n^{\mathrm{dist}}$, $\mathcal{N}_n^{\mathrm{prod}}$ (`196-198`) | `nondegDistCycleCount`, `nondegProdCycleCount`, `nondeg{Dist,Prod}CycleCount_eq_natCard_isCycle` | `Defs.lean` |
|  (`199-223, 901-935`) | `abs_nondegDistCycleCount_sub_le`, `abs_nondegProdCycleCount_sub_le`, `exists_nondeg{Dist,Prod}Cycle_of_threshold` | `NonDegenerateCycles.lean` |
|  (`232-242, 843-845`) | `dist_tree_counting`, `prod_tree_counting` | `TreeCounting.lean` |
| ,  (`246-274`) | `IsSmoothingOfOrder`, `abs_l2Inner_zeroMeanEdgeOp_{sqDist,dotProduct}_le`, `isSmoothingOfOrder_{sqDist,dotProduct}` | `Defs.lean`, `SphereFourier.lean`, `DotProductPaths.lean` |
| $\mathcal{P}_k$,  (`283-292, 394-419`) | `distPathCount`, `prodPathCount`, `abs_prodPathCount_sub_le`, `abs_distPathCount_sub_le` | `Defs.lean`, `DotProductPaths.lean`, `DistPathsAndPinned.lean` |
|  (`295-305`) | `abs_sum_prodKernel_sub_le` | `DotProductPaths.lean` |
| §2 recursive & upper bounds (`307-392`) | `abs_prodPathCount_{odd,even}_sub_le`, `prodPathCount_le_card_mul_pow`, `sum_path_prod_ge_pow_div` | `DotProductPaths.lean` |
|  (`429-442, 499-513`) | `abs_distDoubleSum_sub_le`, `abs_distDoubleSum_sub_le_two`, `abs_distDoubleSum_sub_le_gamma` | `FunctionalCycleBounds.lean` |
|  (`446-452, 565-621`) | `abs_prodDoubleSum_sub_le_zpow`, `abs_prodDoubleSum_sub_le` | `FunctionalCycleBounds.lean` |
| $S_t$, , decay & square cor. (`454-493`) | `sphereSet`, `sphere_bounds_nonzero`, `ncard_sphereSet_two_eq`, `norm_ffDFT_sphereIndicator_le`, `ncard_sphereSet_le`, `abs_sq_ncard_sphereSet_{two_,}sub_le` | `Defs.lean`, `SphereFourier.lean` |
|  (`519-563`) | `doubleDistRem{A,B,C}_norm_le` | `FunctionalCycleBounds.lean` |
| $P_k^*$, $\mathcal{T}_t^*$,  (`623-651`) | `{dist,prod}PinnedPathCount`, `{dist,prod}DoubleSum`, `abs_{dist,prod}DoubleSum_sub_le_concise{_two}` | `Defs.lean`, `FunctionalCycleBounds.lean` |
| ,  (`653-681`) | `{dist,prod}_pinned_calculation`, `abs_mul_{dist,prod}PathCount_div_sq_sub_le` | `DistPathsAndPinned.lean` |
|  (`727-751`) | `psiExp`, `evenCycleConst`, `distCycleCount_two_mul_le_evenCycleConst`, `prodCycleCount_two_mul_le_evenCycleConst` | `Defs.lean`, `CycleAsymptotics.lean` |
|  (`801-816`) | `abs_distCycleCount_sub_le_cor`, `abs_prodCycleCount_sub_le_cor`, `abs_{dist,prod}CycleCount_sub_le_near` | `CycleAsymptotics.lean` |
| $E^*$, Chebyshev pruning, $n_T^*$, $G_T$, Cayley (`818-835, 910-914`) | `pruned{Dist,Prod}Set`, `card_sdiff_pruned{Dist,Prod}Set_le`, `{dist,prod}TreeMapCount`, `spanningSupergraphCount_eq`, `ncard_labeledTree_eq` | `TreePruning.lean` |
| , §4 $n_T^*$ corollary (`836-900`) | `abs_{dist,prod}TreeMapCount_pruned_sub_le`, `{dist,prod}TreeMapCount_pruned_le_two_mul`, `{dist,prod}TreeMapCount_pruned3_le_two_mul` | `TreeLemma.lean`, `TreeCounting.lean` |

## Reused Mathematical Infrastructure

- **Combinatorics & graph theory**: `Mathlib.Combinatorics.SimpleGraph.{Paths,Acyclic,Maps,Finite}` and `PaperLib.Combinatorics.LabeledTree.Cayley` (labeled tree enumeration).
- **Finite fields, characters, quadratic forms & exponential sums**: `Mathlib.NumberTheory.{LegendreSymbol.AddCharacter,PrimesCongruentOne}`, `TauCeti.InformationTheory.Coding.CharacterSum`, `TauCeti.NumberTheory.GaussSum.Basic`, `TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.{Basic,Quadric}`, `PaperLib.FieldTheory.Finite.QuadraticInvolution`, and `PaperLib.NumberTheory.Kloosterman.{DiscriminantSum,WeilBound.SharpBound}`.

## Formalization Notes

See [`Errata.lean`](Papers/arxiv_2101_00748/Errata.lean) and the summary below for full details and formal counterexamples under standard Lean axioms covering:
1. the implicit odd-characteristic hypothesis `ringChar F ≠ 2` for algebraic distance graphs,
2. the parameter constraint `0 < δ < 1 / (2 ⌊n / 2⌋ ^ 2)` in  and ,
3. the missing scaling factor $|E|^{r + 1} / q^r$ in the display of  (`main.tex:840` vs. `main.tex:890`), and
4. the omitted `= t` equality in the displayed formula for $C_n^{\mathrm{dist}}$ (`main.tex:141`).

This note documents the implicit assumptions and displayed-formula completions encountered when formalizing Alex Iosevich, Gail Jardine, and Brian McDonald, *Cycles of arbitrary length in distance graphs on $\mathbb{F}_q^d$* (`arXiv:2101.00748v1`, `main.tex`). All counterexample theorems below are formally verified in `Papers/arxiv_2101_00748/Errata.lean` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Summary of Statement Discrepancies

1. **Implicit odd-characteristic hypothesis (`ringChar F ≠ 2`) for algebraic distance graphs (`main.tex:120-122, 127-130, 147-242, 462-493`)**
   - **Source text**: Throughout `main.tex`, $\mathbb{F}_q$ is introduced simply as "the finite field with $q$ elements", without explicitly assuming $\mathrm{char}(\mathbb{F}_q) \ne 2$ (odd $q$).
   - **Discrepancy**: In characteristic $2$, the Frobenius map is linear, so $\|x\| = \sum_{i=1}^d x_i^2 = (\sum_{i=1}^d x_i)^2$ (`Papers.arxiv_2101_00748.sqNorm_eq_sum_sq_of_char_two`). Every discrete sphere $S_t$ ($d \ge 1$) is therefore an affine hyperplane of exact cardinality $q^{d-1}$ (`Papers.arxiv_2101_00748.ncard_sphereSet_of_char_two`), which contradicts several distance-graph statements in `main.tex`:
     - In  (`main.tex:469-472`), $|S_t| = q$ for $d = 2$, never $q \pm 1$ (`Papers.arxiv_2101_00748.counterexample_sphere_bounds_two_char_two`).
     - In the sphere Fourier decay lemma (`main.tex:474-479`), for $d = 2$, $t = 1$, $m = (1, 1)$, and $q \ge 8$, $|\hat{S}_t(m)| = q^{-1} > 2 q^{-3/2}$ (`Papers.arxiv_2101_00748.norm_sphere_fourier_one_char_two_gt`, `Papers.arxiv_2101_00748.counterexample_sphere_fourier_char_two`).
     - For every $d \ge 1$ and $t \ne 0$, there exists an additive hyperplane $E \subset \mathbb{F}_q^d$ of cardinality $q^d / 2$ containing no pairs of algebraic squared distance $t$, so all distance paths ($k \ge 1$) and distance cycles ($n \ge 1$) vanish (`Papers.arxiv_2101_00748.exists_half_card_distGraph_empty_of_char_two`). In particular, for $d = 3$, $n = 4$, and $q \ge 1024$, the size hypothesis of  holds while the $4$-cycle bound fails (`Papers.arxiv_2101_00748.counterexample_char_two_main_four_cycles`).
   - **Formalization resolution**: All algebraic-distance results relying on nondegenerate quadratic forms explicitly carry `(hchar : ringChar F ≠ 2)`. Dot-product results hold over finite fields of arbitrary characteristic (including characteristic $2$).

2. **Parameter constraint `0 < δ < 1 / (2 ⌊n / 2⌋ ^ 2)` in  (`main.tex:801-816`) and  (`main.tex:199-223`)**
   - **Source text**: Theorem  (`main.tex:192`) specifies $0 < \delta < \frac{1}{2 \lfloor n / 2 \rfloor^2}$, whereas the statements of Theorem  (`main.tex:199-223`) and Corollary  (`main.tex:801-816`) omit explicitly repeating this range on $\delta$.
   - **Discrepancy**:
     - Without the upper bound on $\delta$, for every finite field $F$ with `ringChar F ≠ 2` and $|F| \ge 145$, taking $d = 5$, $n = 4$, $t = 1$, $\delta = 5 / 2$, and $E = F^5$ satisfies $|F|^{\mathrm{sizeThresholdExp}(5, 4, 5/2)} \le |E|$, while $|C_4^{\mathrm{dist}} - |E|^4/|F|^4| \ge 4|F|^{14} > 48(|E|^4/|F|^4)|F|^{-5/2}$ (`Papers.arxiv_2101_00748.counterexample_mainthmcor_large_delta`).
     - Without $0 < \delta$, at $d = 5$, $n = 4$, $t = 1$, and $\delta = -3$, bipartite subsets $E \subset F^5$ of size $\sim 2|F|^2 \ge |F|^2$ yield $\sim |F|^8$ non-degenerate $4$-cycles, strictly exceeding the error bound in  both for dot-product graphs over every finite field with $|F| \ge 800$ (`Papers.arxiv_2101_00748.counterexample_nondegenerate_neg_delta_prod`) and for distance graphs over $\mathbb{F}_p$ for every prime $p \ge 800$ with $p \equiv 1 \pmod 4$ (`Papers.arxiv_2101_00748.exists_prime_ge_and_mod_four_eq_one`, `Papers.arxiv_2101_00748.counterexample_nondegenerate_neg_delta_dist`).
   - **Formalization resolution**: Both `abs_distCycleCount_sub_le_cor` / `abs_prodCycleCount_sub_le_cor` and `abs_nondegDistCycleCount_sub_le` / `abs_nondegProdCycleCount_sub_le` carry explicit hypotheses `(hδ0 : 0 < δ)` and `(hδ1 : δ < 1 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2))` from .

3. **Missing main-term scaling factor $|E|^{r + 1} / q^r$ in the displayed statement of  (`main.tex:836-842` vs. `main.tex:889-891`)**
   - **Source text**: Line `main.tex:840` prints $|n_T^* - |E|^{r+1}/q^r| \le 4 r (\lambda^{-1} + \lambda^{(r-1)/2} q^{(d+1)/2}/|E|)$, omitting the multiplicative factor $|E|^{r+1}/q^r$. Line `main.tex:890` at the end of the proof derives the scaled inequality $4 r \frac{|E|^{r+1}}{q^r}(\lambda^{-1} + \lambda^{(r-1)/2}\frac{q^{(d+1)/2}}{|E|})$, and line `main.tex:844` invokes this scaled form to deduce .
   - **Discrepancy**: Without the factor $|E|^{r+1}/q^r$, the inequality fails already for $d = 3$, $t = -1$, $r = 1$, $\lambda = q$, and $E = \mathbb{F}_q^3$ over every odd finite field with $q \ge 5$ (`Papers.arxiv_2101_00748.counterexample_tree_lemma_unscaled_rhs`).
   - **Formalization resolution**: `abs_distTreeMapCount_pruned_sub_le` and `abs_prodTreeMapCount_pruned_sub_le` formalize the scaled inequality proved at `main.tex:890`.

4. **Omitted `= t` constraint in the displayed definition of $C_n^{\mathrm{dist}}$ (`main.tex:138-145`)**
   - **Source text**: Line `main.tex:141` writes $C_n^{\mathrm{dist}} = |\{(x_1, \dots, x_n) \in E^n : \|x_1 - x_2\| = \|x_2 - x_3\| = \cdots = \|x_n - x_1\|\}|$, omitting `= t` at the end of the equality chain (intended by `main.tex:120-124, 146`).
   - **Discrepancy**: Without fixing the common distance equal to `t`, for $d = 3$, $n = 4$, and $E = \mathbb{F}_q^3$, there are at least $q^4(q - 1)^5$ equal-distance $4$-tuples across nonzero radii, strictly violating  for every odd finite field with $q \ge 1600$ (`Papers.arxiv_2101_00748.counterexample_unconstrained_equal_dist_four_cycles`).
   - **Formalization resolution**: `IsDistCycleTuple E t n` and `IsProdCycleTuple E t n` enforce that every consecutive pair attains the fixed value `t`.

### Minor Typographical Notes (No Discrepancy in Formalized Statements)

- **Exponent in  for $d = 2$ (`main.tex:649`)**: Printed as $4 q^{d-1}$, which equals $4 q$ at $d = 2$ (matching `main.tex:439`).
- **Exponent in  for $n \ge 6$ (`main.tex:164`)**: Prints $q^{d+1}/|E|^2$ in the $n \ge 6$ error bound while keeping $q^{d+2}/|E|^2$ in the unified sufficient condition (`main.tex:159`) and in the $n = 4$ estimate (`main.tex:169`); both match the inductive calculations at `main.tex:695-724` and are formalized directly.
- **Pruning parameter and index notation in Section 4 (`main.tex:902, 914, 927`)**: Line `main.tex:902` writes $\lambda = q^{-2\varepsilon / (k - 1)}$ in place of $\lambda = q^{2\varepsilon / (r + 1)}$ (`main.tex:844`), and lines `main.tex:914, 927` occasionally print $k$ in place of $n$. Using fixed constant pruning $\lambda = 3$ for trees on $r + 1 \le n - 1$ vertices yields the clean non-degenerate cycle bound of  in `DegenCycles.lean` and `NonDegenerateCycles.lean`.
