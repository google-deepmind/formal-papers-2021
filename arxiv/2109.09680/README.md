# A Quantization of the Loday-Ronco Hopf Algebra (`arXiv:2109.09680v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of João N. Esteves, *A Quantization of the Loday-Ronco Hopf Algebra*
(`arXiv:2109.09680v2`), from `Loday-Ronco-quantum-revised-arxiv.tex`.

## Source & Attribution

- **Title**: *A Quantization of the Loday-Ronco Hopf Algebra*
- **Author(s)**: João N. Esteves
- **Copyright**: Copyright © 2021 João N. Esteves (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.09680 (`arXiv:2109.09680v2`); DOI: https://doi.org/10.1007/s10468-024-10253-1; Esteves, J.N. A Quantization of the Loday-Ronco Hopf Algebra. Algebr Represent Theor (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All mathematical definitions, constructions, examples, lemmas, propositions, theorems, corollaries,
and figures in the compiled source `Loday-Ronco-quantum-revised-arxiv.tex`
(including `Tree-degeneracy.eps` and TikZ diagrams) are formalized on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiom pillars.
Three mathematical statement discrepancies encountered during formalization are proved false in
their literal form and replaced by sharp repaired statements; see
`## Formalization Notes` below for full details and counterexample witnesses.

## Module Architecture

### Reusable `PaperLib` prerequisites

1. [`PaperLib/Combinatorics/PlanarBinaryTree/Simplicial.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/PlanarBinaryTree/Simplicial.lean)
   — Frabetti's almost-simplicial face and degeneracy operators on `BinaryTree Unit`, extra
   degeneracy $h(t) = | \vee t$, boundary differential $\partial$, augmented contracting homotopy
   $\partial h + h \partial + \eta \varepsilon = \mathrm{id}$, positive-degree acyclicity
   ($n \ge 1$), and $H_0(\mathcal{T}; R) \simeq_R R$.
2. [`PaperLib/Combinatorics/PlanarBinaryTree/ShuffleDecomposition.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/PlanarBinaryTree/ShuffleDecomposition.lean)
   — $(p, q)$-shuffles (`Equiv.Perm.IsShufflePerm`, `shufflesFinset`), block concatenation
   `concatPerm`, and unique shuffle-split decomposition $\sigma = (\sigma_1 \times \sigma_2) w^{-1}$.
3. [`PaperLib/Combinatorics/PlanarBinaryTree/MalvenutoReutenauer.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/PlanarBinaryTree/MalvenutoReutenauer.lean)
   — The Malvenuto–Reutenauer Hopf algebra $k[S^\infty]$ (`Equiv.Perm.MalvenutoReutenauer R`) over
   a commutative ring.
4. [`PaperLib/Combinatorics/PlanarBinaryTree/TreeFiber.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/PlanarBinaryTree/TreeFiber.lean)
   — The canonical bijection `permToTree` from symmetric groups to planar binary trees, Loday–Ronco
   tree fibers `BinaryTree.treeFiber`, and interval-permutation decompositions.
5. [`PaperLib/Combinatorics/PlanarBinaryTree/LodayRonco.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/PlanarBinaryTree/LodayRonco.lean)
   — The Loday–Ronco Hopf algebra $k[Y^\infty]$ (`BinaryTree.LodayRonco R`), grafting product and
   coproduct recursions, and the corolla power formula $\mathbf{(1)}^n = \sum_{t \in Y^n} t$.
6. [`PaperLib/Combinatorics/PlanarBinaryTree/LodayRoncoEmbedding.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/PlanarBinaryTree/LodayRoncoEmbedding.lean)
   — The injective Hopf algebra embedding `BinaryTree.LodayRonco.toMalvenutoReutenauer` from
   $k[Y^\infty]$ into $k[S^\infty]$.

### Paper formalization (`Papers.arxiv_2109_09680`)

Root export: [`Papers/arxiv-2109.09680.lean`](Papers/arxiv_2109_09680/)

1. [`Papers/arxiv-2109.09680/AiryCurve.lean`](Papers/arxiv_2109_09680/AiryCurve.lean) — **Section 3, Example 1**:
   Airy Fourier phase and improper Fourier integral representation (`tendsto_symm_intervalIntegral_airyFourierPhase`,
   `airyFourierLimit_ode_and_schrodinger`), real and complex Airy ODEs (`airyAi_real_ode`,
   `airyAi_complex_ode`), algebraic curve $y^2 - x = 0$ and Schrödinger quantization
   (`airySchrodingerOp_airyAi`), rational parametrization $(z^2, z)$, unique branch point $z = 0$,
   Galois sheet involution $\overline{q} = -q$, Bergman and recursion kernels, residue evaluations
   `airyW03_eq` and `airyW11_eq` (+ `airyW11_eq_sixteenth_sum_residues_poles`), and the Airy
   recursion kernel normalization note.
2. [`Papers/arxiv-2109.09680/LoopGraphDefs.lean`](Papers/arxiv_2109_09680/LoopGraphDefs.lean) — **Combinatorics of loop graphs**:
   `LoopGraph := BinaryTree Bool`, plain/bridge grafting (`graftPlain`, `graftBridge`),
   in-order loop word `inOrderLoops`, `loopGenus`, `totalOrder`, `IsRegularGraph`, genus bound
   $g \le \lfloor (n+1)/2 \rfloor$, graded finite sets $(Y^n)^g$ and regular subsets with order-3
   counts ($5 + 15 + 5 = 25$), named TikZ loop graphs, and leaf-pair contractions
   ${}_i\leftrightarrow_{i+1}$ (`contractLeaves`, `loopsBefore`).
3. [`Papers/arxiv-2109.09680/QuantumHopf.lean`](Papers/arxiv_2109_09680/QuantumHopf.lean) — **Section 4**:
   `QuantumLodayRonco R` ($k[Y^\infty]_h$), recursive product $\ast_h$ (Definition 4),
   associativity (`instSemiring`, `eq_associative_bridge_plain_plain`, Theorem 2), Examples 3–5,
   recursive coproduct $\Delta_h$ (Definition 5), Examples 6–7, coassociativity and bialgebra
   compatibility (`instCoalgebra`, `instBialgebra`, Theorem 3), connected grading by total order
   $\|t^g\| = n + g$, Hopf algebra instance (`instHopfAlgebra`), and antipodes $S(\tree) = -\tree$
   and $S(\oneloop) = -\oneloop$.
4. [`Papers/arxiv-2109.09680/ClassicalLodayRoncoBridge.lean`](Papers/arxiv_2109_09680/ClassicalLodayRoncoBridge.lean) —
   **Sections 2 & 3.1**: `(1,2)`-shuffles, $\mathbf{(1)}^3$ in $k[S^\infty]$ and $k[Y^\infty]$
   (Figure `fig:1star1star1`), Loday–Ronco recursive identities, injective Hopf embedding
   `lodayRoncoToQuantumHom` into the genus-0 sector of `QuantumLodayRonco R`, leaf-labeled trees
   (Definition 1, Example 2), Proposition 1 (`sumLeafLabeledTrees_succ_graftLin`), and Theorem 1
   (`sumLeafLabeledTrees_eq_factorial_mul_corolla_pow`).
5. [`Papers/arxiv-2109.09680/RegularQuantumAlgebra.lean`](Papers/arxiv_2109_09680/RegularQuantumAlgebra.lean) —
   **Section 4.1 (part 1)**: irregular two-sided ideal `irregularIdeal`, regular quotient
   $\mathcal{A}_{\mathrm{Reg}}^h$ (`RegularQuantumAlgebra R`), Lemma 1 (`isNilpotent_oneLoopReg`),
   obstruction to descending $\Delta_h$ (`irregularIdeal_not_coideal`,
   `not_exists_comul_algHom_on_regular`), word-to-sum formula (`wordProduct_eq_sum`), and the
   commutative genus-0 Hopf subalgebra $\mathcal{H}^0_{\mathrm{TopRec}} \cong R[X]$
   (`polynomialEquivGenusZeroHopfSubalgebra`, `polynomialEquivGenusZeroTopRecSubalgebra`).
6. [`Papers/arxiv-2109.09680/TopologicalRecursionSubalgebra.lean`](Papers/arxiv_2109_09680/TopologicalRecursionSubalgebra.lean)
   — **Section 4.1 (part 2)**: topological recursion subalgebra
   $\mathcal{A}^h_{\mathrm{TopRec}} \subset \mathcal{A}_{\mathrm{Reg}}^h$ (`topRecSubalgebra`),
   basis of regular word products (`topRecBasis`), presentation
   $R\langle \tree, \oneloop \rangle / (\oneloop^2) \simeq \mathcal{A}^h_{\mathrm{TopRec}}$
   (`topRecPresentationEquiv`), Figure `fig:freeword1` and order-3 sums ($25 = 5 + 15 + 5$),
   exponential generating function $F(a_1, a_2) = \exp(a_1 \tree + a_2 \oneloop)$
   (`expTopRecSeries`), and $\hbar$-expansion $\psi(W^n)$ (`psiCorrelation`).
7. [`Papers/arxiv-2109.09680/GenusExpansion.lean`](Papers/arxiv_2109_09680/GenusExpansion.lean) — **Sections 3.2 & 4**:
   free-leaf Euler count (`freeLeafCount_of_isRegularGraph`, `euler_freeLeafCount_of_isRegularGraph`),
   contraction chain $W^0_5 \to W^1_3 \to W^2_1$ (Definition 2, `orderThreeContractionChain`),
   Definition 3 (`psiAllLoopGraphs`, `psiRegularLoopGraphs`), correlation modules `ClassicalCorr`
   ($\mathbf{Corr}$) and `QuantumCorr` ($\mathbf{Corr}_{\mathbf{h}}$), full correlation series
   $W^{(n)}$ (`corrFullSeries_even`, `corrFullSeries_odd`), multiplicative representation
   `psiCorrToRegular_corrFullSeries_mul`, quantum tree sums $t_h$ (`quantumTreeSum`), correlation
   grading and regular-sum notes, and joint complex witness `genusExpansion_nonvacuous_complex`.
8. [`Papers/arxiv-2109.09680/Cohomology.lean`](Papers/arxiv_2109_09680/Cohomology.lean) — **Section 5**:
   signed leaf contractions (`signedContract`), cochain differential $d_h$ (`quantumDiff`),
   Lemma 2 (`quantumDiff_comp_self`), graded Leibniz rule
   (`quantumDiff_mul_of_mem_totalOrderSubmodule`), explicit order-1/2 evaluations, descent to
   $\mathcal{A}_{\mathrm{Reg}}^h$ (`regularDiff`) and $\mathcal{A}^h_{\mathrm{TopRec}}$
   (`topRecDiff`), Theorem 4 (`topRecCohomologyTwoOneEquiv`), Corollary 1
   (`finrank_topRecCohomology_two_one`), Frabetti simplicial-homotopy bridge, degree-0 tree
   complex homotopy note, and joint complex witness `cohomology_nonvacuous_complex`.

## Formalization Notes

Three discrepancies between literal compiled statements in `Loday-Ronco-quantum-revised-arxiv.tex` (`arXiv:2109.09680v2`) and the underlying mathematical structures are proved false under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and sharply repaired in `namespace Papers.arxiv_2109_09680`:

### 1. Airy recursion kernel normalization factor (`Loday-Ronco-quantum-revised-arxiv.tex:296-304`)

* **Compiled source statement** (Section 3, Example 1, `Loday-Ronco-quantum-revised-arxiv.tex:296-304`): the
  display for the Airy recursion kernel is written
  $K_p(q, \overline{q}) = \frac{1}{\omega(q)} \int_q^{\overline{q}} B(\cdot, p)$ where
  $\omega(q) = (y(q) - y(\overline{q}))\,dx(q)$, and the following equation states explicitly
  $K_p(q, \overline{q}) = \frac{1}{4q(q^2 - p^2)}\,dp \otimes \frac{1}{dq}$ under the
  parametrization $x(z) = z^2$, $y(z) = z$, $\overline{q} = -q$, $B(p, q) = (p - q)^{-2}\,dp \otimes dq$.
* **Discrepancy**: Because $\omega(q) = (q - (-q))(2q\,dq) = 4q^2\,dq$ and
  $\int_q^{-q} (z - p)^{-2}\,dz = \frac{2q}{q^2 - p^2}$ away from $z = p$, the unhalved ratio
  $\frac{1}{\omega(q)} \int_q^{\overline{q}} B(\cdot, p)$ evaluates to $\frac{1}{2q(q^2 - p^2)}$,
  omitting the standard Eynard–Orantin normalization factor $\frac{1}{2}$. At $p = 2, q = 1$, the
  unhalved formula gives $-1/6$ rather than $-1/12 = K_2(1, -1)$.
* **Formal disproofs**:
  * `Papers.arxiv_2109_09680.airyRecKernel_unhalved_ne_at_two_one` (`AiryCurve.lean`)
  * `Papers.arxiv_2109_09680.airyRecKernel_unhalved_intervalIntegral_ne_at_two_one` (`AiryCurve.lean`)
* **Sharp repair**: Restoring the $\frac{1}{2}$ factor gives
  `Papers.arxiv_2109_09680.airyRecKernel_eq_half_inv_airyOmega_mul_primitiveDiff`, proving
  $\frac{1}{2\,\omega(q)} \int_q^{\overline{q}} B(\cdot, p) = \frac{1}{4q(q^2 - p^2)}$ for all
  $q \ne 0$ with $q^2 \ne p^2$, consistent with the subsequent residue evaluations
  `Papers.arxiv_2109_09680.airyW03_eq` and `Papers.arxiv_2109_09680.airyW11_eq`.

### 2. Classical correlation product, Euler-characteristic ranges, and regular-graph sums (`Loday-Ronco-quantum-revised-arxiv.tex:373-378, 384, 410, 455, 782-796, 807`)

* **2a. Product formula on $\mathbf{Corr}$ (`Loday-Ronco-quantum-revised-arxiv.tex:384`)**:
  * *Compiled source statement*: Section 4 (`Loday-Ronco-quantum-revised-arxiv.tex:384`) writes the algebra
    product on the graded genus-0 module $\mathbf{Corr} = \bigoplus_{n=0}^\infty \mathbf{Corr}^{(n)}$
    as $W^0_k \ast W^0_l = W^0_{k+l}$, where $W^0_k$ has Euler characteristic $\chi = 2 - k$ and
    corresponds to the order-$(k - 2)$ tree sum $\mathbf{(1)}^{k-2}$.
  * *Discrepancy*: Order additivity $(k - 2) + (l - 2) = (k + l - 2) - 2$ implies that the
    product has index $k + l - 2$ rather than $k + l$. For $k = l = 3$, $W^0_3 \ast W^0_3$ lies in
    grade $2$ ($W^0_4$) rather than grade $4$ ($W^0_6$), and similarly for $k = 2, l = 3$.
  * *Formal disproof*: `Papers.arxiv_2109_09680.corrZero_mul_three_three_ne_six` (`GenusExpansion.lean`),
    disproving both $W^0_3 \ast W^0_3 = W^0_6$ and $W^0_2 \ast W^0_3 = W^0_5$ in `ClassicalCorr`,
    as well as $\psi_0(W^0_3) \ast \psi_0(W^0_3) = \psi_0(W^0_6)$ in `BinaryTree.LodayRonco`.
  * *Sharp repair*: `Papers.arxiv_2109_09680.ClassicalCorr.corrZero_mul` and
    `Papers.arxiv_2109_09680.psiCorrZero_mul` establish the grade-preserving law
    $W^0_k \ast W^0_l = W^0_{k+l-2}$ for all $k, l \ge 2$.
* **2b. Irregular loop graphs and the Euler relation $2g + k - 2 = n$ (`Loday-Ronco-quantum-revised-arxiv.tex:410, 455`)**:
  * *Compiled source statement*: Section 4 (`Loday-Ronco-quantum-revised-arxiv.tex:410, 455`) writes the full
    quantum module $k[Y^\infty]_h$ as
    $k\bigl[\bigoplus_{n=0}^\infty \bigoplus_{g, 2g+k-2=n} (Y^n)^g\bigr]$ with puncture count $k \ge 1$.
  * *Discrepancy*: In $k[Y^\infty]_h$, a graph of order $n$ and genus $g$ admits a puncture count
    $k \ge 1$ satisfying $2g + k - 2 = n$ if and only if $2g \le n + 1$. Irregular loop graphs can
    exceed this bound: for instance `oneTwoLoopOneIrreg` ($n = 2, g = 2$, occurring in
    $\oneloop \ast_h \oneloop$) gives $2 - 2(2) - 1 = -3 \ne -2$ and admits no $k \ge 1$ with
    $2g + k - 2 = n$, and the all-bridge graph of order $3$ and genus $3$ (occurring in
    $\oneloop^3$) admits no $k \in \mathbb{N}$ satisfying $2g + k - 2 = n$.
  * *Formal disproofs*:
    * `Papers.arxiv_2109_09680.exists_punctures_euler_iff` (`GenusExpansion.lean`)
    * `Papers.arxiv_2109_09680.irregular_oneTwoLoopOneIrreg_fails_euler` (`GenusExpansion.lean`)
    * `Papers.arxiv_2109_09680.irregular_threeLoops_fails_euler` (`GenusExpansion.lean`)
  * *Sharp repair*: On regular loop graphs (`IsRegularGraph x`), the genus bound
    $g \le \lfloor (n + 1) / 2 \rfloor$ holds (`Papers.arxiv_2109_09680.loopGenus_le_of_isRegularGraph`),
    and taking $k = \mathrm{freeLeafCount}(x) + 1 \ge 1$ yields the exact surface Euler identity
    $2g + k - 2 = n$ (`Papers.arxiv_2109_09680.freeLeafCount_of_isRegularGraph`,
    `Papers.arxiv_2109_09680.euler_freeLeafCount_of_isRegularGraph`).
* **2c. All loop graphs in $(Y^n)^g$ vs. regular loop graphs in $\mathcal{A}^h_{\mathrm{TopRec}}$ (`Loday-Ronco-quantum-revised-arxiv.tex:373-378` vs. `782-796`)**:
  * *Compiled source statement*: Definition 3 (`Loday-Ronco-quantum-revised-arxiv.tex:373-378`) defines
    $\psi(W^g_k) = \sum_{t^g \in (Y^n)^g} t^g$ over all loop graphs in $(Y^n)^g$ for $n = -\chi$,
    while Section 4.1 (`Loday-Ronco-quantum-revised-arxiv.tex:782-796`) identifies $\psi(W^2_1)$ with the
    regular-quotient word $\oneloop \ast_h \tree \ast_h \oneloop$, summing the $5$ regular graphs of
    order $3$ and genus $2$.
  * *Discrepancy*: At $(n, g) = (3, 2)$, $(Y^3)^2$ contains $15$ loop graphs ($10$ irregular graphs
    such as `threeTwoOneTwoLoopIrreg` and $5$ regular graphs), so the unprojected sum over $(Y^3)^2$
    differs strictly from the regular-graph sum representing $W^2_1$.
  * *Formal disproof*: `Papers.arxiv_2109_09680.allLoopGraphs_three_two_ne_regular` (`GenusExpansion.lean`).
  * *Sharp repair*: Defining $\psi : \mathbf{Corr}_{\mathbf{h}} \to \mathcal{A}_{\mathrm{Reg}}^h$
    on regular loop graphs (`Papers.arxiv_2109_09680.psiRegularLoopGraphs`,
    `Papers.arxiv_2109_09680.psiCorrToRegular`) yields exact agreement with the regular
    correlation expansion in $\mathcal{A}^h_{\mathrm{TopRec}}$
    (`Papers.arxiv_2109_09680.psiCorrToRegular_corrFullSeries`,
    `Papers.arxiv_2109_09680.toRegular_sum_quantumTreeSum`).
* **2d. Euler characteristic with $k + 1$ external legs (`Loday-Ronco-quantum-revised-arxiv.tex:807` vs. `782`)**:
  * *Compiled source statement*: For a correlation function with $k + 1$ variables or punctures
    represented by $p$ factors of $\tree$ and $q$ factors of $\oneloop$, Section 4.1
    (`Loday-Ronco-quantum-revised-arxiv.tex:807`) writes $\chi = 2 - 2q - k$ and $-\chi = p + q$, whereas line 782
    uses $\chi = 1 - 2g - k$ and $-\chi = k + 2g - 1$ for $k + 1$ external legs.
  * *Discrepancy*: For $k + 1$ total punctures ($k$ non-root leaves plus the root), the surface
    Euler characteristic is $\chi = 2 - 2q - (k + 1) = 1 - 2q - k$. When $p = 1$, $q = 0$, and
    $k = 2$ ($k + 1 = 3$ punctures), $2 - 2q - k = 0 \ne -1 = -(p + q)$, whereas
    $1 - 2q - k = -1 = -(p + q)$.
  * *Formal disproof and verification*: `Papers.arxiv_2109_09680.euler_k_plus_one_punctures_ne_neg_add` (`GenusExpansion.lean`).

### 3. Simplicial contracting homotopy on planar binary trees (`Loday-Ronco-quantum-revised-arxiv.tex:842-851`)

* **Compiled source statement** (Section 5, `Loday-Ronco-quantum-revised-arxiv.tex:842-851` and the
  extra-degeneracy figure): for Frabetti's chain complex on planar binary trees
  $\bigoplus_{n=0}^\infty k[Y^n]$ with boundary $d = \sum_{i=0}^n (-1)^i d_i$ and extra
  degeneracy $h : Y^n \to Y^{n+1}$ ($h(t) = | \vee t$), the contracting homotopy is stated as
  $dh + hd = \mathrm{Id}$ across all degrees, concluding trivial homology everywhere.
* **Discrepancy**: On degree-$0$ chains supported at the root tree $|$ (`.nil`), both $d(|) = 0$
  and $dh(|) = d(\tree) = d_0(\tree) - d_1(\tree) = | - | = 0$, so $(dh + hd)([|]) = 0 \ne [|]$
  over every nontrivial commutative ring $R$, and $H_0(\mathcal{T}; R) \simeq_R R \ne 0$.
* **Formal disproofs**:
  * `BinaryTree.simplicialHomotopy_single_nil_ne` (`PaperLib/Combinatorics/PlanarBinaryTree/Simplicial.lean`)
  * `Papers.arxiv_2109_09680.simplicialHomotopy_single_nil_ne` (`Cohomology.lean`)
  * `Papers.arxiv_2109_09680.treeChainToQuantum_simplicialHomotopy_single_nil_ne` (`Cohomology.lean`)
* **Sharp repair**: Restoring the augmentation projector $\eta \circ \varepsilon$ gives the exact
  augmented contracting homotopy $\partial h + h \partial + \eta \varepsilon = \mathrm{id}$ in
  all degrees
  (`Papers.arxiv_2109_09680.simplicialBoundary_comp_extraDegenLin_add_unit_aug`), proving
  acyclicity $B_n(\mathcal{T}; R) = Z_n(\mathcal{T}; R)$ in every positive degree $n \ge 1$
  (`Papers.arxiv_2109_09680.treeBoundarySubmodule_eq_treeCycleSubmodule`) and
  $H_0(\mathcal{T}; R) \simeq_R R$ (`Papers.arxiv_2109_09680.treeHomologyZeroEquiv`).
