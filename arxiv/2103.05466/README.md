# Formalization of `arXiv:2103.05466v1`: Mixed Multifractal Analysis for Quasi Ahlfors Vector-Valued Measures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A mixed multifractal analysis for quasi Ahlfors vector-valued measures*
- **Author(s)**: Adel Farhat, Anouar Ben Mabrouk
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2103.05466 (`arXiv:2103.05466v1`, submitted 2021-03-07); arXiv math.DS (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This Lean 4 formalization covers the mathematical content of Adel Farhat and Anouar Ben Mabrouk,
*"A mixed multifractal analysis for quasi Ahlfors vector-valued measures"* (`arXiv:2103.05466v1`,
compiled source `main.tex`), proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

All declarations are isolated inside `namespace Papers.arxiv_2103_05466` and built on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`, `MeasureTheory.Measure`,
`EReal`, `ℝ≥0∞`, `Besicovitch`, `Vitali`, `MeasureTheory.IsUnifLocAhlforsRegularOn`,
`MeasureTheory.projectionGrassmannian`, and `MeasureTheory.grassmannianMeasure`).

Ten compiled statements in `arXiv:2103.05466v1` admit counterexamples in their literal formulation
(Lemma 3.1, Theorem 3.2 item c, Theorem 3.3 item 1, Proposition 3.2 and its local doubling
exhaustion, Theorems 3.4–3.5 item 3, Proposition 3.3, Proposition 4.1 items 6 and 8, Theorem 4.1,
Theorem 5.1, and Theorem 5.2). For each of these, this package formalizes both an explicit
counterexample theorem on genuine Borel probability measures in `EuclideanSpace ℝ (Fin d)` under
standard Lean axioms (detailed in `## Formalization Notes`) and a repaired theorem under sharp
hypotheses where applicable. The multi-coordinate ($k \ge 2$) and proper-subset
($E \subsetneq S_\xi$) upper-tail lower bounds in Theorems 3.4–3.5 item 3 and the unsatisfiable
$q \le 0$ / unconditioned Grassmannian projection cases in Theorem 5.2 are refuted in full
generality and omitted in their literal form.

---

## Module Architecture

- [`Papers/arxiv_2103_05466.lean`](Papers/arxiv_2103_05466/): Root export module re-exporting all
  twelve development modules.
- [`Measures.lean`](Papers/arxiv_2103_05466/Measures.lean): Quasi-Ahlfors and Ahlfors measures (`IsQuasiAhlforsMeasure`,
  `IsAhlforsMeasure`), bridge to `MeasureTheory.IsUnifLocAhlforsRegularOn`, vector/joint/common
  supports (`vectorSupport`, `jointSupport`, `commonSupport`), $\mu$-$\varepsilon$-coverings and
  centered packings, countable Besicovitch packing extraction, mixed generalized Hausdorff and
  packing outer/Borel measures (`mixedHausdorffMeasure`, `mixedPackingMeasure`), and Besicovitch
  comparison bounds (Section 3.1).
- [`Dimensions.lean`](Papers/arxiv_2103_05466/Dimensions.lean): Probability support bounds, scale-decay cutoff dichotomies,
  uniqueness in `EReal` of `mixedHausdorffDim` ($b_\xi$), `mixedPackingDim` ($B_\xi$), and
  `mixedPackingPreDim` ($\Lambda_\xi$), reductions to gauge dimensions `nuHausdorffDim` /
  `nuPackingDim`, convexity, coordinatewise antitonicity, basis-vector evaluations, and
  constant-support formulas (Section 3.2).
- [`ConvexityAndBounds.lean`](Papers/arxiv_2103_05466/ConvexityAndBounds.lean): Doubling regularity (`IsDoublingOn`,
  `IsUnifDoublingOn`, `doublingIndex`, `IsDoublingMeasure`, `IsQuasiAhlforsDoubling`), Vitali
  mixed Hausdorff–packing pseudo-convexity, and sign-regime dimension inequalities on arbitrary
  subsets of $\mathrm{supp}(\nu)$ as well as $k = 1$, $q_0 \ge 1$ lower bounds
  (`one_sub_mul_nuPackingDim_le_mixed{Hausdorff,Packing}Dim_fin1`,
  `one_sub_mul_dim_le_mixed{Hausdorff,Packing}Dim_fin1`) and the $k = 2$ counterexample
  `counterexample_signRegime_ge_one_fin2` (Section 3.3).
- [`DensityBounds.lean`](Papers/arxiv_2103_05466/DensityBounds.lean): Lebesgue density lower bounds
  (`dim_div_one_sub_le_mixedHausdorffDim`, `one_sub_div_le_mixedHausdorffDim`, single-measure
  counterparts for $k = 1$, and Radon–Nikodym `*_of_ac` wrappers) and $L^p$ density upper bounds
  (`mixedPackingDim_le_max_of_memLp`, `mixedPackingDim_le_max_of_memLp_rnDeriv`) (Section 3.3).
- [`Spectrum.lean`](Papers/arxiv_2103_05466/Spectrum.lean): Pointwise upper and lower relative local dimensions
  (`relUpperDim`, `relLowerDim`), threshold characterizations (`relUpperDim_le_ofReal_iff`,
  `ofReal_le_relLowerDim_iff`), singularity level sets (`upperLevelLe`, `upperLevelGe`,
  `lowerLevelLe`, `lowerLevelGe`, `relLevelSet`, `exactLevelSet`, `exactLevelSet_eq_relLevelSet`,
  `mem_exactLevelSet_iff_tendsto`), and Borel measurability (`measurableSet_upperLevelLe`,
  `measurableSet_lowerLevelGe`, `measurableSet_relLevelSet`, `measurableSet_exactLevelSet`)
  (Section 4).
- [`SpectrumBounds.lean`](Papers/arxiv_2103_05466/SpectrumBounds.lean): Level-set gauge measure-comparison inequalities
  (`mixedHausdorffMeasure_nu_le_of_upperLevelLe`,
  `mixedHausdorffMeasure_le_nu_of_subset_lowerLevelGe`,
  `mixedPackingMeasure_le_nu_of_subset_lowerLevelGe`, and mixed-sign $K(\gamma)$ bounds),
  dimension spectrum inequalities on singularity level sets (`nuHausdorffDim_upperLevelLe_le`,
  `nuPackingDim_lowerLevelGe_le`, `nuHausdorffDim_relLevelSet_le`,
  `le_nuHausdorffDim_of_subset_lowerLevelGe`), Legendre conjugate `legendreConj` ($B_\xi^*$), slope
  bounds (`aLowerBound`, `aUpperBound`, `ALowerBound`, `AUpperBound`), Legendre spectrum upper
  bounds (`nuHausdorffDim_relLevelSet_le_legendreConj`, `nuPackingDim_relLevelSet_le_legendreConj`,
  `nuHausdorffDim_relLevelSet_le_legendreConj_jointSupport`,
  `nuPackingDim_relLevelSet_le_legendreConj_jointSupport`), emptiness outside closed slope bounds
  (`relLevelSet_eq_empty_of_outside_aBounds`, `relLevelSet_eq_empty_of_outside_ABounds`), and
  benchmark witnesses on $\lambda^1|_{\overline{B}(0, 1/2)}$
  (`nuHausdorffDim_relLevelSet_const_volume_restrict_single`, `aBounds_const_volume_restrict`)
  (Section 4).
- [`Formalism.lean`](Papers/arxiv_2103_05466/Formalism.lean): Gradient coordinate nonnegativity
  (`nonneg_neg_gradient_mixedPackingDim`), Legendre evaluation at $-\nabla B_\xi(q)$
  (`legendreConj_neg_gradient_eq`), exact-level measure bounds, verbatim Lemma 5.2 on
  $(S_\mu \cap S_\nu) \setminus E_\xi(-\nabla B_\xi(q))$, the mixed multifractal formalism
  (`mixedMultifractalFormalism`, `mixedMultifractalFormalism_of_subset_support`,
  `mixedMultifractalFormalism_of_eq_support`), and the concrete benchmark witness
  `formalism_witness_volume_restrict` on $\lambda^1|_{\overline{B}(0, 1/2)}$ (Section 5.1).
- [`Projections.lean`](Papers/arxiv_2103_05466/Projections.lean): Orthogonal pushforward measures (`projMeasure`),
  1-Lipschitz ball-pullback domination, reverse bi-Lipschitz ball bounds, preservation of
  `IsQuasiAhlforsMeasure`, `IsAhlforsMeasure`, `IsDoublingMeasure`, `support`, `commonSupport`, and
  `jointSupport`, bi-Lipschitz measure equivalence (`mixedMeasures_proj_equiv`), and invariance of
  `mixedHausdorffDim`, `mixedPackingDim`, `nuHausdorffDim`, and `nuPackingDim` (Section 5.2).
- [`ProjectionFormalism.lean`](Papers/arxiv_2103_05466/ProjectionFormalism.lean): Pointwise invariance of `relUpperDim`,
  `relLowerDim`, and `exactLevelSet`, the universal sign-regime obstruction
  `one_le_mixedPackingDim_of_nonpos`, the repaired bi-Lipschitz projected multifractal formalism
  `mixedMultifractalFormalism_proj_of_bilipschitz`, the planar witness
  `proj_formalism_witness_planar`, and `grassmannianMeasure`-almost-everywhere projection bounds
  (`ae_proj_apply_ne_zero_of_ne_zero`, `ae_injOn_of_countable_grassmannianMeasure`) (Section 5.2).
- [`ErrataDimensions.lean`](Papers/arxiv_2103_05466/ErrataDimensions.lean): Explicit counterexamples on genuine Borel
  probability measures in $\mathbb{R}^1$ for Lemma 3.1 (`superpolyDecayMeasure`,
  `erratum_lemma3_1_atomless_counterexample`), Theorem 3.3 item 1
  (`erratum_theorem3_3_item1_counterexample`), Theorems 3.4–3.5 item 3
  (`erratum_theorem3_4_3_5_item3_counterexample`), and Proposition 3.3 split supports
  (`erratum_prop3_3_counterexample`).
- [`ErrataConvexityAndFormalism.lean`](Papers/arxiv_2103_05466/ErrataConvexityAndFormalism.lean): Explicit counterexamples
  on genuine Borel probability measures in $\mathbb{R}^1$ for Theorem 3.2 item c and Proposition 3.2
  (`erratum_theorem3_2c_prop3_2_split_support_counterexample` on split supports $[-1/2, 1/2]$ vs.
  $[2, 3]$, plus `erratum_prop3_2_union_em_counterexample` on `superpolyDecayMeasure` failing
  doubling exhaustion without $\mu \in P_D$), and Theorem 5.1 with $S_\mu \not\subseteq S_\nu$
  (`erratum_theorem5_1_counterexample`).
- [`ErrataSpectrumAndProjections.lean`](Papers/arxiv_2103_05466/ErrataSpectrumAndProjections.lean): Explicit
  counterexamples and vacuity proofs in $\mathbb{R}^1$ and $\mathbb{R}^2$ for Proposition 4.1
  items 6 & 8 (`erratum_prop4_1_items6_8_counterexample`), Theorem 4.1 slope boundary
  (`erratum_theorem4_1_counterexample`), and Theorem 5.2 vacuity
  (`erratum_theorem5_2_vacuous_hypotheses`) and orthogonal collapse under `planarVerticalProj`
  (`erratum_theorem5_2_projection_counterexample`).

---

## Formalization Notes

This section records mathematical statement discrepancies identified while formalizing
`arXiv:2103.05466v1` (`main.tex`). Every item below is accompanied by
an explicit counterexample formalized in Lean 4 on genuine Borel probability measures in
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and a repaired formulation capturing the paper's intended conclusion where valid.

### 1. Negative-Exponent Finiteness of Mixed Hausdorff Measure (Lemma 3.1)

- **Source location**: `main.tex:219-263` (`arXiv:2103.05466v1`,
  Lemma 3.1).
- **Statement discrepancy**: Lemma 3.1 asserts that for every vector of Borel probability measures
  $\mu = (\mu_1, \dots, \mu_k)$ on $\mathbb{R}^d$, every quasi-Ahlfors probability gauge $\nu$,
  every $q \in \mathbb{R}^k$, and every set $E \subseteq \mathbb{R}^d$, there exists
  $t \in \mathbb{R}$ such that $\mathcal{H}_\xi^{q, t}(E) < +\infty$. When $q_j < 0$ for some
  $j$, the proof assumes $\mu_j(B(x, r))^{q_j}$ remains controlled by a polynomial power of $r$,
  which fails whenever $\mu_j(B(x, r))$ decays super-polynomially (or vanishes) on $E$.
- **Counterexample (`ErrataDimensions.lean`)**:
  `Papers.arxiv_2103_05466.superpolyDecayMeasure` constructs a continuous, atomless Borel
  probability measure $\mu_0$ on $\mathbb{R}^1$ with
  $\mathrm{supp}(\mu_0) = \mathrm{supp}(\nu_0) = [-1/2, 1/2]$ (where
  $\nu_0 = \lambda^1|_{[-1/2, 1/2]}$) whose density weight $\exp(-1/\|x\|)$ ($0$ at $0$) decays
  faster than any power near $0$. Theorem
  `Papers.arxiv_2103_05466.erratum_lemma3_1_atomless_counterexample` proves that at $q = -e_0$
  and $E = [-1/2, 1/2]$, $\mathcal{H}_\xi^{q, t}(E) = \top$ for every $t \in \mathbb{R}$.
- **Repaired formulation (`Dimensions.lean`)**:
  `Papers.arxiv_2103_05466.nonempty_mixedHausdorffMeasure_lt_top_of_nonneg` proves finiteness at
  $t = 1$ for $q \ge 0$, while
  `Papers.arxiv_2103_05466.nonempty_mixedHausdorffMeasure_lt_top_of_local_lower_bound` (and its
  specialization `Papers.arxiv_2103_05466.nonempty_mixedHausdorffMeasure_lt_top_of_isAhlforsMeasure`
  for Ahlfors measures on `commonSupport μ ν`) restores finiteness under a local polynomial lower
  bound $\mu_j(B(x, r)) \ge c_j r^{\beta_j}$ along $E$, with all downstream sections formalized
  under the repaired hypotheses.

### 2. Off-Common-Support Convexity of Mixed Packing Dimensions (Theorem 3.2 item c)

- **Source location**: `main.tex:370` (proof lines `378-432`,
  `arXiv:2103.05466v1`, Theorem 3.2 item **c**).
- **Statement discrepancy**: Item **c** states without support restrictions for
  $\mu \in \mathcal{P}(\mathbb{R}^d)^k$ and $\nu \in \mathcal{QAHP}(\mathbb{R}^d)$ that
  $q \mapsto B_\xi(S_{(\mu,\nu)}, q)$ and $q \mapsto \Lambda_\xi(S_{(\mu,\nu)}, q)$ are convex on
  $\mathbb{R}^k$. In the proof (`main.tex:384-386`), Hölder's inequality for
  $\mu_j(B_i)^{q_j}$ requires either matching ball positivity on $S_{(\mu,\nu)}$ (i.e.,
  $E \subseteq \mathrm{commonSupport}(\mu, \nu)$ when negative exponents occur, since
  $0^r = +\infty$ for $r < 0$) or nonnegative exponents $p, q \ge 0$ on $S_\nu$. On
  $S_{(\mu,\nu)} \not\subseteq \mathrm{commonSupport}(\mu, \nu)$ (specifically when
  $S_\mu \not\subseteq S_\nu$), finite-valued convexity fails under standard $[0, +\infty]$
  (`ℝ≥0∞`) measure-theoretic weight conventions ($0^t = +\infty$ for $t < 0$, $0^0 = 1$,
  $0^t = 0$ for $t > 0$, and $+\infty \cdot 0 = 0$; whereas under $S_\mu \subseteq S_\nu$,
  negative coordinates $q_j < 0$ outside $\mathrm{supp}(\mu_j)$ drive $B_\xi$ to $+\infty$).
- **Counterexample (`ErrataConvexityAndFormalism.lean`)**:
  `Papers.arxiv_2103_05466.erratum_theorem3_2c_prop3_2_split_support_counterexample` sets
  $d = 1, k = 2$, $\nu_0 = \lambda^1|_{[-1/2, 1/2]}$, $\mu_0 = \nu_0$, and
  $\mu_1 = \frac{1}{2}\nu_0 + \frac{1}{2}\lambda^1|_{[2, 3]}$, with $p = (2, 0)$, $q = (-1, 3)$,
  and $a = 1/3$ ($ap + (1 - a)q = (0, 2)$). All measures are Ahlfors $1$-regular probability
  measures, yet $B_\xi(S_\xi, p) = \Lambda_\xi(S_\xi, p) = -1$ and
  $B_\xi(S_\xi, q) = \Lambda_\xi(S_\xi, q) = B_\xi(S_\xi, (0, 2)) = \Lambda_\xi(S_\xi, (0, 2)) = 0$
  (on $[2, 3]$, $\mu_0(B) = \nu_0(B) = 0$ gives $0^{-1}\cdot \mu_1(B)^3\cdot 0^t = +\infty\cdot 0 = 0$
  for $t > 0$ and $+\infty$ for $t \le 0$), violating finite convexity ($0 > -1/3$).
- **Repaired formulation (`Dimensions.lean` & `ConvexityAndBounds.lean`)**:
  `Papers.arxiv_2103_05466.mixedPackingPreDim_convex_le`,
  `Papers.arxiv_2103_05466.mixedPackingDim_convex_le`,
  `Papers.arxiv_2103_05466.convexOn_mixedPackingPreDim_toReal`, and
  `Papers.arxiv_2103_05466.convexOn_mixedPackingDim_toReal` establish convexity on
  $E \subseteq \mathrm{commonSupport}(\mu, \nu)$, while
  `Papers.arxiv_2103_05466.mixedPackingDim_convex_le_of_nonneg` proves convexity on
  $E \subseteq \mathrm{supp}(\nu)$ whenever $p, q \ge 0$, with all downstream sections formalized
  under the repaired hypotheses.

### 3. Nonnegativity of Mixed Dimensions for $q_j < 1$ When $k \ge 2$ (Theorem 3.3 item 1)

- **Source location**: `main.tex:468-473` (`arXiv:2103.05466v1`,
  Theorem 3.3 item 1).
- **Statement discrepancy**: Item 1 states that $b_\xi(q) \ge 0$ and $B_\xi(q) \ge 0$ whenever
  $q_j < 1$ for all $j = 1, \dots, k$. While valid for $k = 1$ (and for $q \le 0$ for any $k$),
  for $k \ge 2$ the sum $\sum_{j=1}^k q_j$ can exceed $1$ even when every coordinate satisfies
  $q_j < 1$.
- **Counterexample (`ErrataDimensions.lean`)**: Theorem
  `Papers.arxiv_2103_05466.erratum_theorem3_3_item1_counterexample` takes $k = 2$, $d = 1$,
  $\mu_1 = \mu_2 = \nu_0 = \lambda^1|_{[-1/2, 1/2]}$, and $q = (4/5, 4/5)$ (so $q_j < 1$ for
  $j \in \{1, 2\}$), and proves $b_\xi(q) = B_\xi(q) = \Lambda_\xi(q) = 1 - (4/5 + 4/5) = -3/5 < 0$.
- **Repaired formulation (`Dimensions.lean`)**:
  `Papers.arxiv_2103_05466.zero_le_mixedHausdorffDim_of_le_single` proves nonnegativity for
  $q \le a e_i$ ($a \le 1$), and `Papers.arxiv_2103_05466.zero_le_mixedHausdorffDim_of_nonpos`
  proves nonnegativity for $q \le 0$ for arbitrary $k$ (while items 2–3 of Theorem 3.3 hold
  verbatim on `jointSupport μ ν` via `Papers.arxiv_2103_05466.mixedHausdorffDim_basisVec`,
  `Papers.arxiv_2103_05466.mixedPackingDim_basisVec`, and
  `Papers.arxiv_2103_05466.mixedPackingPreDim_le_zero_of_one_le`).

### 4. Mixed Hausdorff–Packing Pseudo-Convexity (Proposition 3.2)

- **Source location**: `main.tex:548-635` (`arXiv:2103.05466v1`,
  Proposition 3.2; see also Theorem 3.4 item 2 at `main.tex:642-645`).
- **Statement discrepancies**:
  1. Proposition 3.2 states
     $b_\xi(E, ap + (1 - a)q) \le a B_\xi(E, p) + (1 - a) b_\xi(E, q)$ for arbitrary
     $E \subset \mathbb{R}^d$, $\mu \in \mathcal{P}(\mathbb{R}^d)^k$, and
     $\nu \in \mathcal{QAHP}_D(\mathbb{R}^d)$. On
     $E = S_\xi \not\subseteq \mathrm{commonSupport}(\mu, \nu)$, mixed-sign vectors can violate the
     inequality even when every measure is Ahlfors $1$-regular (under the same $[0, +\infty]$ /
     `ℝ≥0∞` weight conventions noted in §2 above).
  2. In the proof (`main.tex:560-562`), the decomposition $E = \bigcup_{m \ge 1} E_m$ also relies
     on local ball-doubling of each $\mu_j$ (having defined $P_D(\mathbb{R}^d)$ at
     `main.tex:537-546`); without local doubling on coordinates with $(ap + (1 - a)q)_j > 0$,
     points inside $\mathrm{commonSupport}(\mu, \nu)$ can lie outside every $E_m$. (This doubling
     requirement similarly affects Theorem 3.4 item 2 when $q \in [0, 1]^k$, whereas Theorem 3.4
     item 1 and Theorem 3.5 items 1–2 hold on arbitrary nonempty $E \subseteq \mathrm{supp}(\nu)$
     with zero doubling assumptions on $\mu$.)
- **Counterexamples (`ErrataConvexityAndFormalism.lean`)**:
  - `Papers.arxiv_2103_05466.erratum_theorem3_2c_prop3_2_split_support_counterexample` gives Ahlfors
    $1$-regular (hence doubling) probability measures on $[-1/2, 1/2]$ and $[-1/2, 1/2] \cup [2, 3]$
    satisfying $a B_\xi(S_\xi, p) + (1 - a) b_\xi(S_\xi, q) = -1/3 < 0 = b_\xi(S_\xi, ap + (1 - a)q)$
    for $p = (2, 0)$, $q = (-1, 3)$, and $a = 1/3$.
  - `Papers.arxiv_2103_05466.erratum_prop3_2_union_em_counterexample` proves that
    `superpolyDecayMeasure` and $\nu_0 = \lambda^1|_{[-1/2, 1/2]}$ satisfy
    $0 \in \mathrm{commonSupport}(\mu, \nu_0)$, yet
    `¬ Papers.arxiv_2103_05466.IsDoublingOn superpolyDecayMeasure {0}` and
    $0 \notin \bigcup_{m \ge 1} E_m$.
- **Repaired formulations (`ConvexityAndBounds.lean`)**:
  `Papers.arxiv_2103_05466.mixedHausdorffDim_convex_le` (plus `_ereal`, `_add`, `_toReal`)
  proves pseudo-convexity on $E \subseteq \mathrm{commonSupport}(\mu, \nu)$ assuming
  `Papers.arxiv_2103_05466.IsDoublingOn (μ j) E` only for indices with $0 < (ap + (1 - a)q)_j$;
  `Papers.arxiv_2103_05466.mixedHausdorffDim_convex_le_of_nonneg` proves it on
  $E \subseteq \mathrm{supp}(\nu)$ for $p, q \ge 0$, with all downstream sections formalized under
  the repaired hypotheses. Theorem 3.4 item 1
  (`Papers.arxiv_2103_05466.mul_nuHausdorffDim_le_mixedHausdorffDim_of_nonpos`), Theorem 3.4
  item 2 (`Papers.arxiv_2103_05466.mixedHausdorffDim_le_mul_nuHausdorffDim_of_mem_Icc`, with
  `Papers.arxiv_2103_05466.IsDoublingOn (μ j) E`), and Theorem 3.5 items 1–2
  (`Papers.arxiv_2103_05466.mul_nuPackingDim_le_mixedPackingDim_of_nonpos`,
  `Papers.arxiv_2103_05466.mixedPackingDim_le_mul_nuPackingDim_of_mem_Icc`) hold on arbitrary
  subsets $E \subseteq \mathrm{supp}(\nu)$.

### 5. Upper-Tail Sign-Regime Lower Bounds for $q_j \ge 1$ (Theorems 3.4 and 3.5 item 3)

- **Source location**: `main.tex:636-684` (`arXiv:2103.05466v1`,
  Theorems 3.4 and 3.5 item 3).
- **Statement discrepancy**: Item 3 of Theorems 3.4 and 3.5 asserts that for $q_j \ge 1$
  ($j = 1, \dots, k$) and $\beta = \max_{1 \le j \le k} (1 - 1/q_j)$,
  $$b_\xi^q(E) \ge \frac{\beta}{\beta - 1}\,\dim_\nu(E) \ge \frac{\beta}{\beta - 1}\,d
    \quad \text{and} \quad
    B_\xi^q(E) \ge \frac{\beta}{\beta - 1}\,\mathrm{Dim}_\nu(E) \ge \frac{\beta}{\beta - 1}\,d.$$
  For $k = 2$, $\mu_1 = \mu_2 = \nu_0$, and $q = (2, 2)$, $\beta = 1/2$ so
  $\frac{\beta}{\beta - 1}\,\dim_\nu(S_\xi) = -1$, whereas
  $b_\xi(S_\xi, q) = B_\xi(S_\xi, q) = 1 - 4 = -3 < -1$. Even for $k = 1$ (where
  $\frac{\beta}{\beta - 1} = 1 - q_0$), the lower bound requires $E = S_\xi$ (for
  $E \subsetneq S_\xi$, $b_\xi(E, q)$ depends on $\mathrm{Dim}_\nu(S_\xi)$ rather than
  $\dim_\nu(E)$).
- **Counterexamples (`ConvexityAndBounds.lean` & `ErrataDimensions.lean`)**:
  - `Papers.arxiv_2103_05466.counterexample_signRegime_ge_one_fin2` and
    `Papers.arxiv_2103_05466.erratum_theorem3_4_3_5_item3_counterexample` prove that for
    $k = 2$, $\mu_1 = \mu_2 = \nu_0$, and $q = (2, 2)$, $\beta = 1/2$ and
    $b_\xi(S_\xi, q) = B_\xi(S_\xi, q) = -3 < -1$.
  - `Papers.arxiv_2103_05466.erratum_theorem3_4_3_5_item3_proper_subset_fin1_counterexample`
    proves that for $k = 1$, $\mu_1 = \nu_0$, $q_0 = 2$, and $E = \{0\} \subsetneq S_\xi$,
    $\dim_{\nu_0}(E) = \mathrm{Dim}_{\nu_0}(E) = 0$ while $b_\xi(E, q) = B_\xi(E, q) = -2 < 0$.
- **Repaired formulation (`ConvexityAndBounds.lean`)**:
  `Papers.arxiv_2103_05466.one_sub_mul_nuPackingDim_le_mixedHausdorffDim_fin1` (assuming
  local doubling `Papers.arxiv_2103_05466.IsDoublingOn` on `commonSupport μ₁ ν`) and
  `Papers.arxiv_2103_05466.one_sub_mul_nuPackingDim_le_mixedPackingDim_fin1` (requiring zero
  doubling assumptions), together with ambient-dimension chains
  `Papers.arxiv_2103_05466.one_sub_mul_dim_le_mixedHausdorffDim_fin1` and
  `Papers.arxiv_2103_05466.one_sub_mul_dim_le_mixedPackingDim_fin1`, prove the sharp $k = 1$
  lower bounds $(1 - q_0)\,d \le (1 - q_0)\,\mathrm{Dim}_\nu(S_\xi) \le b_\xi(S_\xi, q)$ and
  $(1 - q_0)\,d \le (1 - q_0)\,\mathrm{Dim}_\nu(S_\xi) \le B_\xi(S_\xi, q)$ for $q_0 \ge 1$ (with
  $q_0 = 1$ also covered by `mixedHausdorffDim_basisVec` and `mixedPackingDim_basisVec`).
  Downstream results not formalized (depend on Theorems 3.4 and 3.5 item 3): multi-coordinate
  ($k \ge 2$) upper-tail lower bounds with $\beta = \max_j (1 - 1/q_j)$ and proper-subset
  ($E \subsetneq S_\xi$) lower bounds in terms of $\dim_\nu(E)$ / $\mathrm{Dim}_\nu(E)$.

### 6. Lebesgue Density Lower Bound on Split Supports (Proposition 3.3)

- **Source location**: `main.tex:686-728` (`arXiv:2103.05466v1`,
  Proposition 3.3).
- **Statement discrepancy**: Proposition 3.3 states that if
  $\nu \in \mathcal{AHP}_D(\mathbb{R}^d)$ has Ahlfors regularity index $\alpha > 0$,
  $S_\mu \subseteq S_\nu$ are compact, each $\mu_j$ is absolutely continuous with respect to
  Lebesgue measure on $S_{\mu_j}$, $E \subseteq S_\mu$ is Borel with $\mu_j(E) > 0$ for all $j$,
  and $q \in \mathbb{R}^k$ satisfies $|q| = \sum_{j=1}^k q_j \in [0, 1]$, then
  $\alpha\,b_\xi(E, q) \ge 1 - |q|$. In its proof (`main.tex:702`), positive-density subsets
  $B_j \subseteq E$ for each $j$ are combined via $B = \bigcup_j B_j$ as though every density
  $g_j$ were bounded below on all of $B$. When $S_{\mu_1}$ and $S_{\mu_2}$ meet only on a
  Lebesgue-null set, every point $x \in E$ has $g_1(x) = 0$ or $g_2(x) = 0$, collapsing the mixed
  weights.
- **Counterexample (`ErrataDimensions.lean`)**:
  `Papers.arxiv_2103_05466.erratum_prop3_3_counterexample` takes $k = 2$, $d = 1$,
  $q = (1/4, 1/4)$, $\mu_1 = \lambda^1|_{[-1, 0]}$, $\mu_2 = \lambda^1|_{[0, 1]}$,
  $\nu = \frac{1}{2}\lambda^1|_{[-1, 1]}$ ($\alpha = 1$), and $E = [-1, 1]$, satisfying all
  hypotheses with $|q| = 1/2$, while $b_\xi(E, (1/4, 1/4)) = -1/2 \le 0 < 1 - 1/2$.
- **Repaired formulation (`DensityBounds.lean`)**:
  `Papers.arxiv_2103_05466.dim_div_one_sub_le_mixedHausdorffDim` (with
  `Papers.arxiv_2103_05466.one_sub_div_le_mixedHausdorffDim`, and
  `Papers.arxiv_2103_05466.dim_div_one_sub_le_mixedHausdorffDim_fin1` /
  `Papers.arxiv_2103_05466.one_sub_div_le_mixedHausdorffDim_fin1` for $k = 1$, plus `_of_ac`
  and `_of_pos_rnDeriv` Radon–Nikodym wrappers) proves $\frac{d(1 - |q|)}{\alpha} \le b_\xi(E, q)$
  (and hence $\frac{1 - |q|}{\alpha} \le b_\xi(E, q)$ for $d \ge 1$) for arbitrary
  $q \in \mathbb{R}^k$ with $|q| \le 1$ (no coordinatewise nonnegativity or `commonSupport`
  restriction needed) whenever $E \subseteq S_\mu \subseteq S_\nu$ contains a Borel subset $B$ of
  positive Lebesgue measure on which all densities $g_j$ are uniformly positive (automatically true
  for $k = 1$ whenever $\mu_1(E) > 0$).

### 7. Right-Hand Side Level Sets in Measure-Comparison Inequalities (Proposition 4.1 items 6 & 8)

- **Source location**: `main.tex:836-847` (`arXiv:2103.05466v1`,
  Proposition 4.1 items 6 and 8).
- **Statement discrepancy**: Items 6 and 8 state that for $q \in \mathbb{R}_+^k$,
  $\gamma \in \mathbb{R}_+^k$, $0 < \delta \le \langle\gamma, q\rangle + t$, and
  $A \subseteq \underline{K}_\gamma$,
  $$\mathcal{H}_\xi^{q, t}(A) \le \mathcal{H}_\nu^{\langle\gamma, q\rangle + t - k\delta}(\overline{\mathcal{K}}^\gamma)
    \quad \text{and} \quad
    \mathcal{P}_\xi^{q, t}(A) \le \mathcal{P}_\nu^{\langle\gamma, q\rangle + t - k\delta}(\overline{\mathcal{K}}^\gamma),$$
  evaluating the right-hand side on the upper level set $\overline{\mathcal{K}}^\gamma$ instead of
  $A$ (or $\underline{K}_\gamma$). When $A \subseteq \underline{K}_\gamma$ is disjoint from
  $\overline{\mathcal{K}}^\gamma$, the right-hand side vanishes while the left-hand side can be
  $+\infty$.
- **Counterexample (`ErrataSpectrumAndProjections.lean`)**:
  `Papers.arxiv_2103_05466.erratum_prop4_1_items6_8_counterexample` takes $k = 1$, $d = 1$,
  $\mu_1 = \nu_0$, $\gamma = q = e_0 / 2$, $t = 0$, $\delta = 1/10$, and
  $A = \mathrm{supp}(\nu_0) = [-1/2, 1/2]$, proving $A \subseteq \underline{K}_\gamma$ and
  $\overline{\mathcal{K}}^\gamma = \emptyset$, so
  $\mathcal{H}_\xi^{q, t}(A) = \mathcal{P}_\xi^{q, t}(A) = \top$ while the right-hand gauge
  measures of $\overline{\mathcal{K}}^\gamma$ equal $0$.
- **Repaired formulation (`SpectrumBounds.lean`)**:
  `Papers.arxiv_2103_05466.mixedHausdorffMeasure_le_nu_of_subset_lowerLevelGe` and
  `Papers.arxiv_2103_05466.mixedPackingMeasure_le_nu_of_subset_lowerLevelGe` prove the
  inequality with $A$ (and
  `Papers.arxiv_2103_05466.mixedHausdorffMeasure_le_nu_lowerLevelGe_of_subset` /
  `Papers.arxiv_2103_05466.mixedPackingMeasure_le_nu_lowerLevelGe_of_subset` with
  $\underline{K}_\gamma$) on the right-hand side without requiring
  $\delta \le \langle\gamma, q\rangle + t$. Note also that `upperLevelLe`, `lowerLevelGe`,
  `relLevelSet`, and `exactLevelSet` (`Spectrum.lean`) restrict ambient points to
  `commonSupport μ ν`—the exact locus where all $\mu_j(B(x, r)) > 0$ and $\nu(B(x, r)) > 0$ so
  $\log \mu_j(B(x, r)) / \log \nu(B(x, r))$ is non-degenerate without `log 0` totalizations
  (coinciding with $S_\xi$ when $S_\mu = S_\nu$, and with `erratum_prop4_1_items6_8_counterexample`
  satisfying $\mu_1 = \nu_0$ so `commonSupport μ ν₀ = jointSupport μ ν₀`).

### 8. Slope-Interval Boundary Behavior in Spectrum Upper Bounds (Theorem 4.1)

- **Source location**: `main.tex:1023-1042` (`arXiv:2103.05466v1`,
  Theorem 4.1).
- **Statement discrepancy**: Theorem 4.1 states that for
  $\gamma \notin (\underline{a}_\xi, \overline{a}_\xi)^k$, $\dim_\nu(K(\gamma)) \le 0$ and
  $\mathrm{Dim}_\nu(K(\gamma)) \le 0$. When $\underline{a}_\xi = \overline{a}_\xi$ (so the open
  interval $(\underline{a}_\xi, \overline{a}_\xi)$ is empty), the boundary point
  $\gamma = \underline{a}_\xi$ lies outside the open interval yet can carry the full dimension of
  the support.
- **Counterexample (`ErrataSpectrumAndProjections.lean`)**:
  `Papers.arxiv_2103_05466.erratum_theorem4_1_counterexample` takes $k = 1$, $d = 1$,
  $\mu_1 = \nu_0$, and $\gamma = e_0$, showing
  $\underline{a}_\xi = \overline{a}_\xi = \underline{A}_\xi = \overline{A}_\xi = 1$ (so
  $\gamma \notin (1, 1) = \emptyset$), whereas
  $\dim_\nu(K(e_0)) = \mathrm{Dim}_\nu(K(e_0)) = 1 > 0$.
- **Repaired formulation (`SpectrumBounds.lean`)**:
  `Papers.arxiv_2103_05466.nuHausdorffDim_relLevelSet_le_legendreConj` and
  `Papers.arxiv_2103_05466.nuPackingDim_relLevelSet_le_legendreConj` (plus
  `Papers.arxiv_2103_05466.nuHausdorffDim_relLevelSet_le_legendreConj_jointSupport` and
  `Papers.arxiv_2103_05466.nuPackingDim_relLevelSet_le_legendreConj_jointSupport`) establish the
  general Legendre upper bounds $\dim_\nu(K(\gamma)) \le b_\xi^*(\gamma)$ and
  $\mathrm{Dim}_\nu(K(\gamma)) \le B_\xi^*(\gamma)$ for all $\gamma \in \mathbb{R}_+^k$, while
  `Papers.arxiv_2103_05466.relLevelSet_eq_empty_of_outside_aBounds` and
  `Papers.arxiv_2103_05466.relLevelSet_eq_empty_of_outside_ABounds` prove $K(\gamma) = \emptyset$
  strictly outside the closed slope intervals ($(\forall i, \gamma_i < \underline{a}_\xi)$ or
  $(\forall i, \overline{a}_\xi < \gamma_i)$, and analogously for
  $\underline{A}_\xi, \overline{A}_\xi$).

### 9. Off-Gauge Support Components in Mixed Multifractal Formalism (Theorem 5.1)

- **Source location**: `main.tex:1079-1085` (`arXiv:2103.05466v1`,
  Theorem 5.1, using Lemma 5.2 at `main.tex:1093-1097`).
- **Statement discrepancy**: Lemma 5.2 establishes vanishing of $\mathcal{H}_\xi^{q, B_\xi(q)}$
  outside $E_\xi(-\nabla B_\xi(q))$ on $S_\mu \cap S_\nu$ (and indeed on $S_\nu$). When
  $S_\mu \subseteq S_\nu$ holds, $S_\xi = S_\nu$ and Theorem 5.1 follows without requiring equal
  component supports (whereas `Papers.arxiv_2103_05466.legendreConj_neg_gradient_eq_jointSupport`
  requires $S_\xi \subseteq \mathrm{commonSupport}(\mu, \nu)$, e.g. equal component supports,
  because for disjoint off-gauge supports such as $k = 2, q = (2, -1/2)$, $B_\xi(S_\xi, \cdot)$
  can vanish locally near $q$ while taking negative values elsewhere). However, Theorem 5.1 states
  no inclusion hypothesis $S_\mu \subseteq S_\nu$, permitting $\mathrm{supp}(\mu_j)$ to carry
  positive $\mathcal{H}_\xi^{q, B_\xi(q)}$-mass strictly outside $S_\nu$ while
  $E_\xi(-\nabla B_\xi(q)) \subseteq \mathrm{commonSupport}(\mu, \nu) \subseteq S_\nu$ is empty.
- **Counterexample (`ErrataConvexityAndFormalism.lean`)**:
  `Papers.arxiv_2103_05466.erratum_theorem5_1_counterexample` takes $d = 1, k = 1$,
  $\nu_0 = \lambda^1|_{[-1/2, 1/2]}$, $\mu_0 = \lambda^1|_{[2, 3]}$, and $q = (1/2)$. Both
  measures are Ahlfors $1$-regular (and compactly supported doubling) Borel probability measures,
  $B_\xi(S_\xi, p) = 0$ for all $p > 0$ (using the $[0, +\infty]$ / `ℝ≥0∞` $0^t$ convention
  from §2 on the off-gauge component $[2, 3]$ where $\nu_0(B) = 0$, so $B_\xi$ is finite and
  differentiable at $q$ with $-\nabla B_\xi(q) = 0$),
  $\mathcal{H}_\xi^{q, B_\xi(q)}(S_\xi) = \top > 0$, and $B_\xi^*(0) = 0$, whereas
  $E_\xi(0) = \emptyset$ and $\dim_{\nu_0}(E_\xi(0)) = \mathrm{Dim}_{\nu_0}(E_\xi(0)) = \bot \ne 0$.
- **Repaired formulations (`Formalism.lean`)**:
  `Papers.arxiv_2103_05466.mixedHausdorffMeasure_inter_support_sdiff_exactLevelSet_eq_zero` proves
  Lemma 5.2 verbatim on $(S_\mu \cap S_\nu) \setminus E_\xi(-\nabla B_\xi(q))$ (and
  `Papers.arxiv_2103_05466.mixedHausdorffMeasure_support_sdiff_exactLevelSet_eq_zero` on
  $S_\nu \setminus E_\xi(-\nabla B_\xi(q))$), while
  `Papers.arxiv_2103_05466.mixedMultifractalFormalism_of_subset_support` (alongside
  `Papers.arxiv_2103_05466.mixedMultifractalFormalism` and
  `Papers.arxiv_2103_05466.mixedMultifractalFormalism_of_eq_support`) establishes Theorem 5.1
  under $S_\mu \subseteq S_\nu$ and $0 < \mathcal{H}_\xi^{q, B_\xi(q)}(S_\xi)$.

### 10. Sign-Regime Inconsistency and Arbitrary Projections in Projected Formalism (Theorem 5.2)

- **Source location**: `main.tex:1119-1155` (`arXiv:2103.05466v1`,
  Theorem 5.2).
- **Statement discrepancies**:
  1. **Unsatisfiable sign hypothesis**: Theorem 5.2 assumes simultaneously that
     $q \in \mathbb{R}_-^k$ ($q_j \le 0$), $S_\mu = S_\nu$, and $(H_2) : B_\xi(q) < 1$. However,
     for every quasi-Ahlfors probability gauge $\nu$ and every $q \le 0$, coordinate antitonicity
     gives $1 = B_\xi(0, \mathrm{supp}(\nu)) \le B_\xi(0, S_\xi) \le B_\xi(q, S_\xi)$, so
     $B_\xi(q) < 1$ never holds when $q \le 0$.
  2. **Projection collapse and level-set ambient measure**: Theorem 5.2 quantifies over arbitrary
     $m$-dimensional subspaces $V \in G_{d, m}$ without a non-degeneracy / bi-Lipschitz condition on
     $S_\xi$, and states two of the equalities relative to $\nu$ rather than the projected gauge
     $\nu_P = P_\# \nu$. A projection whose kernel contains $\mathrm{supp}(\nu)$ collapses $\nu_P$
     to $\delta_0$, which is not quasi-Ahlfors and empties $E_{\xi_P}(-\nabla B_\xi(q))$.
- **Counterexamples (`ProjectionFormalism.lean` & `ErrataSpectrumAndProjections.lean`)**:
  - `Papers.arxiv_2103_05466.one_le_mixedPackingDim_of_nonpos`,
    `Papers.arxiv_2103_05466.not_mixedPackingDim_lt_one_of_nonpos`, and
    `Papers.arxiv_2103_05466.erratum_theorem5_2_vacuous_hypotheses` prove $1 \le B_\xi(q)$ and
    $\neg(B_\xi(q) < 1)$ for all $q \le 0$.
  - `Papers.arxiv_2103_05466.erratum_theorem5_2_projection_counterexample` constructs an Ahlfors
    $1$-regular probability measure $\nu$ supported on
    $[-1/2, 1/2] \times \{0\} \subset \mathbb{R}^2$ satisfying $(H_1)$, $(H_2)$, and $(H_3)$ at
    $q = (1/2)$, and proves that vertical orthogonal projection `planarVerticalProj` maps $\nu$ to
    $\delta_0$ (failing quasi-Ahlfors regularity) with $E_{\xi_P}(-\nabla B_\xi(q)) = \emptyset$ and
    $\dim_{\nu_P}(\mathrm{supp}(\nu_P)) = \top \ne 1$.
- **Repaired formulation (`ProjectionFormalism.lean`)**:
  `Papers.arxiv_2103_05466.mixedMultifractalFormalism_proj_of_bilipschitz` proves that whenever
  $P \in G_{d, m}$ is bi-Lipschitz on $S_\xi$, $\nu$ is doubling (`IsDoublingMeasure ν`) and
  quasi-Ahlfors, $S_\mu \subseteq S_\nu$, $B_\xi$ is finite on a neighborhood of $q$, and
  $(H_1), (H_3)$ hold at $q$,
  $$\dim_{\nu_P}(E_{\xi_P}(-\nabla B_\xi(q))) = \mathrm{Dim}_{\nu_P}(E_{\xi_P}(-\nabla B_\xi(q)))
    = \dim_\nu(E_\xi(-\nabla B_\xi(q))) = \mathrm{Dim}_\nu(E_\xi(-\nabla B_\xi(q)))
    = B_\xi^*(-\nabla B_\xi(q)).$$
  Under the additional hypotheses `∀ j, IsDoublingMeasure (μ j)` and
  `∀ j, (μ j).support = ν.support` needed to transport $B_\xi$ across $\mathbb{R}^k$ via
  `Papers.arxiv_2103_05466.legendreConj_proj_eq`,
  `Papers.arxiv_2103_05466.mixedMultifractalFormalism_proj_eq_legendre_proj` further identifies
  $\dim_{\nu_P}(E_{\xi_P}(\alpha)) = \mathrm{Dim}_{\nu_P}(E_{\xi_P}(\alpha)) = B_{\xi_P}^*(\alpha)$.
  These are complemented by `Papers.arxiv_2103_05466.proj_formalism_witness_planar` and the
  Grassmannian almost-everywhere projection theorems
  `Papers.arxiv_2103_05466.ae_projMeasure_ball_le_of_grassmannianMeasure`,
  `Papers.arxiv_2103_05466.ae_proj_apply_ne_zero_of_ne_zero`, and
  `Papers.arxiv_2103_05466.ae_injOn_of_countable_grassmannianMeasure`. Theorem 5.2 is the final
  theorem of Section 5.2 (zero downstream theorems depend on Theorem 5.2); the simultaneous
  $q \le 0$ and $B_\xi(q) < 1$ hypothesis regime, arbitrary non-bi-Lipschitz orthogonal projections
  $V \in G_{d, m}$, and evaluating the projected level set $E_{\xi_V}$ under the unprojected
  measure $\nu$ in the first two equalities are omitted in their literal form (as summarized in the
  overview above and Fidelity Table below).

---

## Source-to-Lean Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Definition 1.1 (`main.tex:78-87`) | `IsQuasiAhlforsMeasure`, `IsAhlforsMeasure`, `IsAhlforsMeasure.toIsUnifLocAhlforsRegularOn` (`Measures.lean`) | Borel probability measure $\nu$ on $\mathbb{R}^d$; Lean requires `IsProbabilityMeasure ν` and existential constants $\alpha > 0, M > 0, \delta > 0$. | $\limsup_{\lvert U\rvert \to 0} \nu(U)/\lvert U\rvert^\alpha < \infty$ expressed via uniform ball/set diameter bound $\nu(U) \le M\,\mathrm{diam}(U)^\alpha$ for $\mathrm{diam}(U) < \delta$, plus Ahlfors lower ball bound on $\mathrm{supp}(\nu)$. | `MeasureTheory.Measure`, `Metric.ediam`, `MeasureTheory.IsUnifLocAhlforsRegularOn` | Jointly inhabited on `volume.restrict (closedBall 0 (1/2))` (`isAhlforsMeasure_volume_restrict_closedBall`); `not_isQuasiAhlforsMeasure_dirac_zero` rules out Dirac atoms. | `FAITHFUL` |
| Definitions (`main.tex:132-143`) & Besicovitch Theorem (`main.tex:144-151`) | `vectorSupport`, `jointSupport`, `commonSupport`, `IsMuCovering`, `IsCenteredCovering`, `IsCenteredPacking`, `exists_besicovitch_centeredPackings_covering` (`Measures.lean`) | Vector of Borel probability measures $\mu = (\mu_1, \dots, \mu_k)$ on $\mathbb{R}^d$ and $\varepsilon > 0$. | Defines component/joint/common supports, $\mu$-$\varepsilon$-coverings, centered $\varepsilon$-coverings/packings, and extracts $\mathcal{N}_B = \mathrm{Besicovitch.multiplicity}$ disjoint centered packing subfamilies covering $E$. | `Besicovitch.multiplicity`, `Besicovitch.exist_disjoint_covering_families`, `Measure.support` | Exact Euclidean Besicovitch multiplicity constant on `EuclideanSpace ℝ (Fin d)`; zero dummy hypotheses. | `FAITHFUL` |
| Definition 3.3 (`main.tex:171-180`) | `mixedBallWeight`, `mixedHausdorffPreAux`, `mixedHausdorffPre`, `mixedHausdorffMeasure`, `mixedPackingPreAux`, `mixedPackingPre`, `mixedPackingMeasure`, `isMetric_mixedHausdorffOuterMeasure`, `isMetric_mixedPackingOuterMeasure` (`Measures.lean`) | Vector of Borel probability measures $\mu$, gauge $\nu$, $q \in \mathbb{R}^k$, $t \in \mathbb{R}$, and $E \subseteq \mathbb{R}^d$. | Defines $\mathcal{H}_\xi^{q,t}(E)$, pre-measure $\overline{\mathcal{P}}_\xi^{q,t}(E)$, packing measure $\mathcal{P}_\xi^{q,t}(E)$, and Carathéodory metric outer measures on $\mathbb{R}^d$. | `ENNReal.rpow`, `OuterMeasure.ofFunction`, `OuterMeasure.IsMetric` | Guards $0^0 = 1$ and negative exponents on zero ball masses consistently across all pre-measures; Borel measurability proved via `IsMetric`. | `FAITHFUL` |
| Inequality (2) (`main.tex:181-185`) | `mixedHausdorffMeasure_le_multiplicity_mul_mixedPackingPre`, `mixedHausdorffMeasure_le_multiplicity_mul_mixedPackingMeasure` (`Measures.lean`) | $\mu \in \mathcal{P}(\mathbb{R}^d)^k$, $\nu \in \mathcal{QAHP}(\mathbb{R}^d)$, $q \in \mathbb{R}^k$, $t \in \mathbb{R}$, $E \subseteq \mathbb{R}^d$. | $\mathcal{H}_\xi^{q,t}(E) \le \mathcal{N}_B\,\overline{\mathcal{P}}_\xi^{q,t}(E)$ and $\mathcal{H}_\xi^{q,t}(E) \le \mathcal{N}_B\,\mathcal{P}_\xi^{q,t}(E)$. | `mixedHausdorffMeasure`, `mixedPackingPre`, `mixedPackingMeasure`, `Besicovitch.multiplicity` | Uses exact Besicovitch multiplicity constant $\mathcal{N}_B$ without extra support restrictions. | `FAITHFUL` |
| Lemma 3.1 (`main.tex:219-263`) | `nonempty_mixedHausdorffMeasure_lt_top_of_nonneg`, `nonempty_mixedHausdorffMeasure_lt_top_of_local_lower_bound`, `erratum_lemma3_1_atomless_counterexample` (`Dimensions.lean`, `ErrataDimensions.lean`) | Source assumes arbitrary $q \in \mathbb{R}^k$; repaired theorem assumes $q \ge 0$ or local polynomial lower bounds $\mu_j(B(x, r)) \ge c_j r^{\beta_j}$ on $E$. | Proves $\exists t \in \mathbb{R},\ \mathcal{H}_\xi^{q,t}(E) < \top$; counterexample constructs atomless `superpolyDecayMeasure` with $\mathcal{H}_\xi^{-e_0, t}([-1/2, 1/2]) = \top$ for all $t$. | `mixedHausdorffMeasure`, `IsQuasiAhlforsMeasure`, `superpolyDecayMeasure` | Counterexample satisfies all standing source hypotheses (`IsProbabilityMeasure`, atomless, full support); repaired bound is sharp. | Disproved & repaired (see Formalization Notes) |
| Proposition 3.1, Equations (3)–(4) & Definition 3.4 (`main.tex:265-271, 273-341`) | `mixedHausdorffDim`, `mixedPackingDim`, `mixedPackingPreDim`, `nuHausdorffDim`, `nuPackingDim`, `eq_mixedHausdorffDim_of_cutoff`, `eq_mixedPackingDim_of_cutoff`, `mixedHausdorffDim_le_mixedPackingDim`, `mixedPackingDim_zero_support` (`Dimensions.lean`) | $\mu \in \mathcal{P}(\mathbb{R}^d)^k$, $\nu \in \mathcal{QAHP}(\mathbb{R}^d)$, $q \in \mathbb{R}^k$, $E \subseteq \mathbb{R}^d$. | Establishes $\infty$/$0$ cutoff thresholds in `EReal` for $b_\xi(E, q) \le B_\xi(E, q) \le \Lambda_\xi(E, q)$, reduction to $\dim_\nu, \mathrm{Dim}_\nu$ at $q = 0$, and $b_\xi(S_\nu, 0) = B_\xi(S_\nu, 0) = 1$. | `EReal`, `sInf`, `mixedHausdorffMeasure`, `mixedPackingMeasure` | Cutoff uniqueness holds for all $E \subseteq \mathbb{R}^d$ including $E = \emptyset$ ($\bot$) and $b_\xi = \top$. | `FAITHFUL` |
| Theorem 3.2 items a, b, d (`main.tex:366-369, 371-377, 433-467`) | `mixedHausdorffDim_mono_set`, `mixedPackingDim_mono_set`, `mixedHausdorffDim_iUnion`, `mixedPackingDim_iUnion`, `mixedHausdorffDim_anti_q`, `mixedPackingDim_anti_q` (`Dimensions.lean`) | $\mu \in \mathcal{P}(\mathbb{R}^d)^k$, $\nu \in \mathcal{QAHP}(\mathbb{R}^d)$, arbitrary sets $E \subseteq F$ / countable $(E_n)$, $q, p \in \mathbb{R}^k$. | Monotonicity in $E$, countable stability under $\bigcup_n E_n$, and coordinatewise antitonicity in $q$ for arbitrary $E \subseteq \mathbb{R}^d$. | `mixedHausdorffDim`, `mixedPackingDim`, `mixedPackingPreDim` | Generalizes source item d from $E = S_{(\mu,\nu)}$ to arbitrary $E \subseteq \mathbb{R}^d$. | `GENERALIZES` |
| Theorem 3.2 item c (`main.tex:370, 378-432`) | `mixedPackingPreDim_convex_le`, `mixedPackingDim_convex_le`, `convexOn_mixedPackingDim_toReal`, `mixedPackingDim_convex_le_of_nonneg`, `erratum_theorem3_2c_prop3_2_split_support_counterexample` (`Dimensions.lean`, `ConvexityAndBounds.lean`, `ErrataConvexityAndFormalism.lean`) | Source assumes arbitrary $\mu, \nu$ on $S_\xi$; repaired theorems assume $E \subseteq \mathrm{commonSupport}(\mu, \nu)$ or $p, q \ge 0$ on $E \subseteq \mathrm{supp}(\nu)$. | Proves convexity of $B_\xi(E, \cdot)$ and $\Lambda_\xi(E, \cdot)$ on $\mathrm{commonSupport}(\mu, \nu)$ (and for $p, q \ge 0$ on $\mathrm{supp}(\nu)$), and disproves convexity on $S_\xi$ when supports differ. | `mixedPackingDim`, `mixedPackingPreDim`, `ConvexOn`, `commonSupport` | Genuine Ahlfors $1$-regular split-support counterexample gives $0 > -1/3$ at $\frac{1}{3}(2,0) + \frac{2}{3}(-1,3) = (0,2)$. | Disproved & repaired (see Formalization Notes) |
| Theorem 3.3 (`main.tex:468-529`) | `zero_le_mixedHausdorffDim_of_le_single`, `zero_le_mixedHausdorffDim_of_nonpos`, `mixedHausdorffDim_basisVec`, `mixedPackingDim_basisVec`, `mixedPackingPreDim_le_zero_of_one_le`, `erratum_theorem3_3_item1_counterexample` (`Dimensions.lean`, `ErrataDimensions.lean`) | Source item 1 assumes $q_j < 1$ for $j = 1, \dots, k$; Lean proves $b_\xi \ge 0$ for $q \le a e_i$ ($a \le 1$) and $q \le 0$, and $b_\xi = B_\xi = \Lambda_\xi = 0$ at $q = e_i$ on $S_\xi$. | Item 1 fails for $k = 2, q = (4/5, 4/5)$ where $b_\xi(q) = -3/5 < 0$; items 2–3 hold verbatim on `jointSupport μ ν`. | `mixedHausdorffDim`, `mixedPackingDim`, `EuclideanSpace.single` | Counterexample in `ErrataDimensions.lean` uses $\mu_1 = \mu_2 = \nu_0$; items 2–3 match source hypotheses and conclusions. | Disproved & repaired (see Formalization Notes) |
| Definition (`main.tex:530-547`) & Proposition 3.2 (`main.tex:548-635`) | `IsDoublingMeasure`, `IsQuasiAhlforsDoubling`, `doublingIndex`, `mixedHausdorffDim_convex_le`, `mixedHausdorffDim_convex_le_of_nonneg`, `erratum_theorem3_2c_prop3_2_split_support_counterexample`, `erratum_prop3_2_union_em_counterexample` (`ConvexityAndBounds.lean`, `ErrataConvexityAndFormalism.lean`) | Repaired theorems require $E \subseteq \mathrm{commonSupport}(\mu, \nu)$ (or $p, q \ge 0$ on $\mathrm{supp}(\nu)$) and `IsDoublingOn (μ j) E` for $(ap + (1 - a)q)_j > 0$. | Proves $b_\xi(E, ap + (1 - a)q) \le a B_\xi(E, p) + (1 - a) b_\xi(E, q)$ and disproves both off-`commonSupport` pseudo-convexity and $E = \bigcup_m E_m$ without $\mu \in P_D$. | `IsDoublingMeasure`, `IsDoublingOn`, `Vitali.exists_disjoint_subfamily_covering_enlargement_ball` | Both split-support counterexample and non-doubling `superpolyDecayMeasure` obstruction formalized. | Disproved & repaired (see Formalization Notes) |
| Theorems 3.4 & 3.5 (`main.tex:636-684`) | `mul_nuHausdorffDim_le_mixedHausdorffDim_of_nonpos`, `mixedHausdorffDim_le_mul_nuHausdorffDim_of_mem_Icc`, `mul_nuPackingDim_le_mixedPackingDim_of_nonpos`, `mixedPackingDim_le_mul_nuPackingDim_of_mem_Icc`, `one_sub_mul_nuPackingDim_le_mixedHausdorffDim_fin1`, `one_sub_mul_nuPackingDim_le_mixedPackingDim_fin1`, `one_sub_mul_dim_le_mixedHausdorffDim_fin1`, `one_sub_mul_dim_le_mixedPackingDim_fin1`, `counterexample_signRegime_ge_one_fin2`, `erratum_theorem3_4_3_5_item3_counterexample`, `erratum_theorem3_4_3_5_item3_proper_subset_fin1_counterexample` (`ConvexityAndBounds.lean`, `ErrataDimensions.lean`) | Items 1–2 proved on arbitrary subsets $E \subseteq \mathrm{supp}(\nu)$ (including $E \subseteq S_\mu \cap S_\nu$; doubling on $\mu$ needed only in Thm. 3.4 item 2); item 3 repaired for $k = 1$, $q_0 \ge 1$ on $S_\xi$ (with `IsDoublingOn` on `commonSupport` in `mixedHausdorffDim_fin1` and zero doubling in `mixedPackingDim_fin1`; omitted for $k \ge 2$ and $E \subsetneq S_\xi$). | Items 1–2 hold for all $k$ without `commonSupport` restriction; item 3 fails for $k = 2$ ($q = (2, 2)$ gives $-3 < -1$) and for proper subsets $E \subsetneq S_\xi$ ($-2 < 0$), and holds on $S_\xi$ for $k = 1$ with $(1 - q_0)\,d \le (1 - q_0)\,\mathrm{Dim}_\nu(S_\xi)$ on LHS. | `mixedHausdorffDim`, `mixedPackingDim`, `nuHausdorffDim`, `nuPackingDim` | Both the $k = 2$ and proper-subset $k = 1$ disproofs plus sharp $k = 1$ lower bounds on `jointSupport μ₁ ν` are proved under standard Lean axioms. | Disproved & repaired in scope (see Formalization Notes) |
| Propositions 3.3 & 3.4 (`main.tex:686-801`, Remark 3.1) | `dim_div_one_sub_le_mixedHausdorffDim`, `one_sub_div_le_mixedHausdorffDim`, `dim_div_one_sub_le_mixedHausdorffDim_fin1`, `one_sub_div_le_mixedHausdorffDim_fin1`, `*_of_ac`, `mixedPackingPreDim_le_dim_mul_max_of_integrable_rpow`, `mixedPackingDim_le_max_of_memLp`, `mixedPackingDim_le_max_of_memLp_rnDeriv`, `erratum_prop3_3_counterexample` (`DensityBounds.lean`, `ErrataDimensions.lean`) | Prop. 3.3 assumes $\mu_j \ll \lambda^d$ (repaired via common positive-density set $B \subseteq E$ for $k \ge 2$, arbitrary $q$ with $\lvert q\rvert \le 1$, and $E \subseteq S_\mu \subseteq S_\nu$); Prop. 3.4 assumes densities $g_j \in L^p(\mathbb{R}^d)$ ($p > 1$) and $q_j \ge 1$. | Proves Prop. 3.3 lower bound (both $d$-scaled and source-normalized, via explicit density or `rnDeriv`, and disproof on split supports $[-1, 0]$ and $[0, 1]$) and Prop. 3.4 $L^p$ upper bound. | `MeasureTheory.volume`, `MeasureTheory.withDensity`, `MeasureTheory.Measure.rnDeriv`, `Besicovitch`, `MemLp`, `Integrable` | Drops `commonSupport` and coordinatewise $q \ge 0$ in Prop. 3.3 via Besicovitch differentiation; Prop. 3.4 drops compactness. | Disproved & repaired (see Formalization Notes) |
| Definitions & Proposition 4.1 (`main.tex:802-990`) | `relUpperDim`, `relLowerDim`, `upperLevelLe`, `lowerLevelGe`, `relLevelSet`, `exactLevelSet`, `mem_exactLevelSet_iff_tendsto`, `measurableSet_exactLevelSet`, `mixedHausdorffMeasure_nu_le_of_upperLevelLe`, `mixedHausdorffMeasure_le_nu_of_subset_lowerLevelGe`, `mixedPackingMeasure_le_nu_of_subset_lowerLevelGe`, `erratum_prop4_1_items6_8_counterexample` (`Spectrum.lean`, `SpectrumBounds.lean`, `ErrataSpectrumAndProjections.lean`) | Metric/Euclidean space, $\mu \in \mathcal{P}(\mathbb{R}^d)^k$, $\nu \in \mathcal{QAHP}(\mathbb{R}^d)$, $\gamma, q \in \mathbb{R}_+^k$, $\delta > 0$; level sets restrict to `commonSupport μ ν` (avoiding `log 0` totalizations). | Borel measurability of all level sets, limit characterization of $E_\xi(\gamma)$, and items 1–10 of Prop. 4.1; items 6 & 8 repaired with $A$ on RHS and disproved for $\overline{\mathcal{K}}^\gamma$ on RHS. | `relUpperDim`, `relLowerDim`, `Filter.limsup`, `Filter.liminf`, `Filter.Tendsto`, `MeasurableSet`, `commonSupport` | Disproof shows $\mathcal{H}_\xi^{q,t}(A) = \top$ while $\overline{\mathcal{K}}^\gamma = \emptyset$ has measure $0$. | Disproved & repaired (see Formalization Notes) |
| Corollary 4.1 (`main.tex:991-1014`) & Theorem 4.1 (`main.tex:1023-1062`) | `aLowerBound`, `aUpperBound`, `ALowerBound`, `AUpperBound`, `legendreConj`, `nuHausdorffDim_upperLevelLe_le`, `nuPackingDim_lowerLevelGe_le`, `le_nuHausdorffDim_of_subset_lowerLevelGe`, `nuHausdorffDim_relLevelSet_le_legendreConj`, `nuPackingDim_relLevelSet_le_legendreConj`, `nuHausdorffDim_relLevelSet_le_legendreConj_jointSupport`, `nuPackingDim_relLevelSet_le_legendreConj_jointSupport`, `relLevelSet_eq_empty_of_outside_aBounds`, `relLevelSet_eq_empty_of_outside_ABounds`, `erratum_theorem4_1_counterexample` (`SpectrumBounds.lean`, `ErrataSpectrumAndProjections.lean`) | $\mu \in \mathcal{P}(\mathbb{R}^d)^k$, $\nu \in \mathcal{QAHP}(\mathbb{R}^d)$, $\gamma \in \mathbb{R}_+^k$. | Proves $\dim_\nu(K(\gamma)) \le b_\xi^*(\gamma)$ and $\mathrm{Dim}_\nu(K(\gamma)) \le B_\xi^*(\gamma)$ for all $\gamma \in \mathbb{R}_+^k$, emptiness outside closed slope bounds, and disproves $\dim_\nu(K(\gamma)) \le 0$ at degenerate slope boundary $\gamma = e_0 \notin (1, 1)$. | `legendreConj`, `aLowerBound`, `aUpperBound`, `relLevelSet` | Counterexample on $\mu_1 = \nu_0$ has $\underline{a}_\xi = \overline{a}_\xi = 1$ and $\dim_\nu(K(e_0)) = 1 > 0$. | Disproved & repaired (see Formalization Notes) |
| Lemma 5.1 (`main.tex:1087-1092`) & Lemma 5.2 (`main.tex:1093-1097`) | `nonneg_neg_gradient_mixedPackingDim`, `mixedHausdorffMeasure_exactLevelSet_le_nu`, `mixedHausdorffMeasure_inter_support_sdiff_exactLevelSet_eq_zero`, `mixedHausdorffMeasure_support_sdiff_exactLevelSet_eq_zero` (`Formalism.lean`) | $\mu \in \mathcal{P}(\mathbb{R}^d)^k$, $\nu \in \mathcal{QAHP}(\mathbb{R}^d)$, $B_\xi$ finite near $q$ and differentiable at $q$. | Proves $-\nabla B_\xi(q) \ge 0$, Lemma 5.1 gauge comparison on $E_\xi(\alpha)$, and verbatim Lemma 5.2 on $(S_\mu \cap S_\nu) \setminus E_\xi(-\nabla B_\xi(q))$ (and $S_\nu \setminus E_\xi(-\nabla B_\xi(q))$) with zero extra support assumptions. | `HasGradientAt`, `gradient`, `exactLevelSet`, `vectorSupport`, `mixedHausdorffMeasure` | Finiteness near $q$ kills $\mathcal{H}_\xi^{q, B_\xi(q)}$-mass of $S_\nu \setminus \mathrm{commonSupport}(\mu, \nu)$. | `FAITHFUL` |
| Theorem 5.1 (`main.tex:1079-1085, 1099-1111`) | `legendreConj_neg_gradient_eq`, `mixedMultifractalFormalism_of_subset_support`, `mixedMultifractalFormalism`, `mixedMultifractalFormalism_of_eq_support`, `formalism_witness_volume_restrict`, `erratum_theorem5_1_counterexample` (`Formalism.lean`, `ErrataConvexityAndFormalism.lean`) | Source omits $S_\mu \subseteq S_\nu$; repaired theorem proves the formalism under $S_\mu \subseteq S_\nu$ and $(H_1) : 0 < \mathcal{H}_\xi^{q, B_\xi(q)}(S_\xi)$, with $(H_3)$ differentiability/finiteness near $q$. | Proves $\mathrm{Dim}_\nu(E_\xi(-\nabla B_\xi(q))) = \dim_\nu(E_\xi(-\nabla B_\xi(q))) = B_\xi^*(-\nabla B_\xi(q))$ under $S_\mu \subseteq S_\nu$, inhabits on `formalism_witness_volume_restrict`, and disproves the off-gauge case ($S_\mu \cap S_\nu = \emptyset$ giving $\bot \ne 0$). | `HasGradientAt`, `gradient`, `legendreConj`, `exactLevelSet`, `vectorSupport` | Disjoint-support counterexample proves $\mathcal{H}_\xi^{1/2, 0}(S_\xi) = \top$ and $B_\xi^*(0) = 0$ while $E_\xi(0) = \emptyset$. | Disproved & repaired (see Formalization Notes) |
| Theorem 5.2 & Section 5.2 (`main.tex:1112-1155`) | `projMeasure`, `mixedMeasures_proj_equiv`, `mixedHausdorffDim_proj_eq`, `mixedPackingDim_proj_eq`, `relUpperDim_proj_eq`, `relLowerDim_proj_eq`, `exactLevelSet_proj_eq`, `one_le_mixedPackingDim_of_nonpos`, `not_mixedPackingDim_lt_one_of_nonpos`, `mixedMultifractalFormalism_proj_of_bilipschitz`, `legendreConj_proj_eq`, `mixedMultifractalFormalism_proj_eq_legendre_proj`, `proj_formalism_witness_planar`, `ae_projMeasure_ball_le_of_grassmannianMeasure`, `ae_proj_apply_ne_zero_of_ne_zero`, `ae_injOn_of_countable_grassmannianMeasure`, `erratum_theorem5_2_vacuous_hypotheses`, `erratum_theorem5_2_projection_counterexample` (`Projections.lean`, `ProjectionFormalism.lean`, `ErrataSpectrumAndProjections.lean`) | Source assumes $q \le 0$, $S_\mu = S_\nu$, $B_\xi(q) < 1$, and arbitrary $V \in G_{d, m}$; Lean proves $q \le 0 \implies 1 \le B_\xi(q)$ (`not_mixedPackingDim_lt_one_of_nonpos`), disproves arbitrary projections via `planarVerticalProj`, and in `mixedMultifractalFormalism_proj_of_bilipschitz` assumes $P \in G_{d, m}$ bi-Lipschitz on $S_\xi$, `IsDoublingMeasure ν`, $S_\mu \subseteq S_\nu$, $B_\xi$ finite near $q$, and $(H_1), (H_3)$ (with `∀ j, IsDoublingMeasure (μ j)` and `∀ j, (μ j).support = ν.support` added in `mixedMultifractalFormalism_proj_eq_legendre_proj` for $B_{\xi_P}^*$; literal $q \le 0$ and non-bi-Lipschitz regimes refuted above). | Proves invariance of mixed measures, dimensions, local dimensions, and $E_{\xi_P}$, the projected formalism $\dim_{\nu_P}(E_{\xi_P}(\alpha)) = \mathrm{Dim}_{\nu_P}(E_{\xi_P}(\alpha)) = B_\xi^*(\alpha)$ (and $= B_{\xi_P}^*(\alpha)$), planar witness, and Grassmannian a.e. non-collapse/injectivity. | `MeasureTheory.projectionGrassmannian`, `MeasureTheory.grassmannianMeasure`, `planarHorizontalProj`, `planarVerticalProj`, `projMeasure` | Both the $q \le 0$ obstruction and `planarVerticalProj` collapse to $\delta_0$ are formalized; repaired theorem inhabited by `proj_formalism_witness_planar`. | Disproved & repaired in scope (see Formalization Notes) |

---

## Verification

Run the scoped build, linter (including axiom audit), and module-system checks from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2103_05466
```
