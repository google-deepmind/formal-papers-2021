# Free and Projective Generalized Multinormed Spaces (`arXiv:2109.01786v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below cite the compiled TeX source `main.tex` of
A. Ya. Helemskii and T. Oikhberg, *Free and projective generalized multinormed spaces*,
`arXiv:2109.01786v1` (*J. Math. Anal. Appl.* 519 (2023), 126660). Each item documents a minor
boundary condition, typographical omission, or intermediate proof step together with the sharp
repaired statement proved in the main formalization (and, where applicable, a compiling
counterexample on genuine carriers in `Papers/arxiv_2109_01786/ErrataCounterexamples.lean`).

---

### 1. Proposition 2.8 (`main.tex` lines 676–712): Nonemptiness of the Base Set $M$

- **Compiled source (`arXiv:2109.01786v1`, `main.tex` lines 676–681 & 689–691)**:
  Proposition 2.8 states: *"Suppose that, for some set $M$, there exists a $\odot$-free
  $\mathbf{L}$-space with the base $M$. Then all subspaces $L^\nu$ are finite-dimensional."*
  In the proof (lines 689–691), the authors evaluate $f = \mathbf{I}_{\mathbf{F}}^{-1}(\mathbf{1}_{\mathbf{F}})$
  at an element $t \in M$ and inspect the $\nu$-coordinate of $f(t)$, implicitly assuming
  $M \neq \emptyset$.
- **Boundary behavior when $M = \emptyset$**:
  When $M = \emptyset$, for every $\mathbf{L}$-space $E$ the set $\mathbf{Set}(\emptyset, \odot E)$
  is a singleton, and the trivial $\mathbf{L}$-space $\mathbf{F} = \{0\}$ satisfies
  $\mathcal{CC}(\{0\}, E) = \{0\}$ naturally in $E$. Thus $\{0\}$ is a $\odot$-free
  $\mathbf{L}$-space over $M = \emptyset$ for *any* family $(L^\nu)_{\nu \in \Lambda}$, even when
  some $L^\nu$ is infinite-dimensional. Note that Theorem 2.15 (`main.tex` lines 947–951)
  quantifies universally over *every* set $M$ (including nonempty sets such as a singleton) and is
  therefore unaffected.
- **Lean counterexample & amended theorem**:
  - Counterexample on $\mathbf{L} = \ell_2(\mathbb{N})$ with $L^0 = \mathbf{L}$, $M = \emptyset$,
    and $\mathbf{F} = \{0\}$:
    `Papers.arxiv_2109_01786.not_finiteDimensional_of_odotFree_empty` and
    `Papers.arxiv_2109_01786.erratum_must_be_fin_dim_empty_counterexample`
    (`Papers/arxiv_2109_01786/ErrataCounterexamples.lean`).
  - Amended statement with `[Nonempty M]`:
    `Papers.arxiv_2109_01786.finiteDimensional_of_odotFree`
    (`Papers/arxiv_2109_01786/FreeDuality.lean`), and the unmodified equivalence
    `Papers.arxiv_2109_01786.exists_odotFree_iff_finiteDimensional`
    (`Papers/arxiv_2109_01786/FreeCriterion.lean`).

---

### 2. Proposition 3.4 (`main.tex` lines 1134–1140): Asymptotic $\odot^0$-Projectivity in the Converse Direction

- **Compiled source (`arXiv:2109.01786v1`, `main.tex` lines 1134–1140)**:
  Proposition 3.4 states: *"In the above notation, any $\odot$-projective ($\odot^0$-projective)
  $\mathbf{L}$-space is metrically projective (respectively, extremely projective). If $\mathbf{L}$
  is properly presented relative to the family $L^\nu : \nu \in \Lambda$, then the converse
  implications also hold."*
- **Asymptotic projectivity in the $\odot^0$ converse**:
  Because extreme projectivity lifts $\mathbf{L}$-bounded operators with $\|\varphi\|_{\mathbf{L}b} < 1$
  (Definition 1.4 / Proposition 1.5(ii)) rather than arbitrary $\mathbf{L}$-contractive operators
  with $\|\varphi\|_{\mathbf{L}b} = 1$, an extremely projective $\mathbf{L}$-space over a properly
  presented $\mathbf{L}$ is *asymptotically* $\odot^0$-projective, and need not be
  $\odot^0$-projective in the strict sense (for instance, over $\mathbf{L} = \mathbb{R}$ with
  $L^0 = \mathbb{R}$, the minimal space $\mathrm{MIN}(\mathbb{R})$ is extremely projective but
  fails to lift $\mathrm{id}$ across a $\odot^0$-admissible map that is not strictly coisometric).
  Note that Theorem 3.5(ii) immediately below in `main.tex` already writes
  *"asymptotically $\odot^0$-projective"*.
- **Lean formalization**:
  - Forward implication from $\odot^0$-projectivity:
    `Papers.arxiv_2109_01786.LFunctor.IsProjective.isExtremelyProjective_of_odotOpen`
    (`Papers/arxiv_2109_01786/Projectivity.lean`).
  - Sharp equivalence for asymptotic $\odot^0$-projectivity under proper presentation:
    `Papers.arxiv_2109_01786.odotOpen_isAsymptoticallyProjective_iff_isExtremelyProjective`
    (`Papers/arxiv_2109_01786/Projectivity.lean`).

---

### 3. Lemma 3.9 (`main.tex` lines 1244–1247): Infinite-Dimensionality of $L_p^0(X)$ in the Converse Direction

- **Compiled source (`arXiv:2109.01786v1`, `main.tex` lines 1244–1247)**:
  Lemma 3.9 states: *"An $L_p^0(X)$-space is well-composed if and only if it is an $\ell_1$ sum
  $\bigoplus_{\mu \in \mathcal{M}} \mathrm{MIN}(\ell_q^{n_\mu})$, for some family
  $(n_\mu)_{\mu \in \mathcal{M}}$; here, $1/p + 1/q = 1$."*
- **Discrepancy on purely finite-dimensional measure spaces**:
  The forward implication ($\Rightarrow$) holds for every $\sigma$-finite measure space $(X, \mu)$:
  every finite-dimensional contractively complemented subspace $Z \subseteq L_p^0(X)$ is
  isometrically isomorphic to $\ell_p^n$ ($n = \dim Z$), so $Z^* \simeq \ell_q^n$. However, the
  converse ($\Leftarrow$) requires that $L_p^0(X)$ contain contractively complemented subspaces of
  arbitrarily large finite dimension — i.e., $\dim L_p^0(X) = \infty$. When
  $\dim L_p^0(X) = m < \infty$ (for example, $X = \{\star\}$ with counting measure, $m = 1$, and
  $p = q = 2$), every subspace $Z \subseteq L_2^0(X)$ satisfies $\dim Z^* \le 1$, so every
  well-composed $L_2^0(X)$-space has an induced Banach norm isometric to an $\ell_1$-sum of
  at-most-$1$-dimensional spaces (whose finite-dimensional subspaces have polyhedral unit balls over
  $\mathbb{R}$), whereas $\mathrm{MIN}(\ell_2^2)$ ($n_0 = 2 > 1$) has a strictly convex Euclidean
  disk unit ball and cannot be well-composed. Note that Theorem 3.10 (`main.tex` lines 1251–1266)
  is stated directly in terms of well-composed $L_p^0(X)$-spaces and therefore holds for all
  $\sigma$-finite measure spaces.
- **Lean counterexample & amended theorems**:
  - Counterexample on $X = \mathrm{Unit}$ with counting measure, $p = q = 2$, and
    $E = \mathrm{MIN}(\ell_2^2)$:
    `Papers.arxiv_2109_01786.erratum_well_composed_finite_measure_space_counterexample` and
    `Papers.arxiv_2109_01786.erratum_well_composed_converse_false`
    (`Papers/arxiv_2109_01786/ErrataCounterexamples.lean`).
  - Unconditional forward direction:
    `Papers.arxiv_2109_01786.IsWellComposed.isLp0MinPiLpSum`
    (`Papers/arxiv_2109_01786/LpProjectivity.lean`).
  - Sharp equivalence under `¬ FiniteDimensional 𝕜 (LpSimple 𝕜 p μ)`:
    `Papers.arxiv_2109_01786.lp0_isWellComposed_iff_isLp0MinPiLpSum`
    (`Papers/arxiv_2109_01786/LpProjectivity.lean`).

---

### 4. Remark 3.11 (`main.tex` lines 1296–1305): Antipodal Preimage in the Unit-Sphere Fiber Step

- **Compiled source (`arXiv:2109.01786v1`, `main.tex` lines 1296–1300)**:
  For $I = [0, 2\pi)$, $G = \ell_1(I)$ with canonical basis $(g_t)_{t \in I}$, $E = \ell_2^2$, and
  $\tau \colon G \to E$, $\tau(g_t) = \cos t\,e_1 + \sin t\,e_2$, lines 1296–1300 state:
  *"if $\|y\| = 1$, and $\tau y = \cos t\,e_1 + \sin t\,e_2$ (for some $t \in I$), then $y = g_t$.
  Indeed, write $y = \sum_{s \in I} \alpha_s g_s$, where $\sum_s |\alpha_s| = 1$ ... Then
  $1 = \sum_s \alpha_s \cos(t - s)$. The only way for this equality to hold is to have
  $\alpha_t = 1$, $\alpha_s = 0$ for $s \neq t$."*
- **Antipodal sign case & preservation of the conclusion**:
  Because the coefficients $\alpha_s \in \mathbb{R}$ may be negative, the antipodal angle
  $t' \equiv t + \pi \pmod{2\pi}$ satisfies $\cos(t - t') = -1$, so $\alpha_{t'} = -1$ gives
  $(-1)\cos(t - t') = +1$. For example, at $t = 0$, $y = -g_\pi \in \ell_1([0, 2\pi))$ has
  $\|y\|_1 = 1$ and $\tau(-g_\pi) = -(\cos \pi\,e_1 + \sin \pi\,e_2) = e_1 = \cos 0\,e_1 + \sin 0\,e_2$,
  while $-g_\pi \neq g_0$. However, $1 = \sum_{s \in I} \alpha_s \cos(t - s) \le \sum_{s \in I} |\alpha_s|\,|\cos(t - s)| \le \sum_{s \in I} |\alpha_s| = 1$
  still forces $|\cos(t - s)| = 1$ whenever $\alpha_s \neq 0$, so $\mathrm{supp}(y)$ is nonempty
  and contained in the two-point set $\{t, t'\}$. Since any finite sum $\sum_{k=1}^N \xi_k(s) y_k$
  has support contained in the countable union $\bigcup_{k=1}^N \mathrm{supp}(y_k)$, the set of
  $s \in (0, 1)$ for which $\{2\pi s, 2\pi s \pm \pi\}$ meets $\bigcup_{k=1}^N \mathrm{supp}(y_k)$
  is still countable (hence of Lebesgue measure $0$), so the conclusion of Remark 3.11 — that $\tau$
  is $L_1^0(0, 1)$-strictly coisometric but not $L_1(0, 1)$-strictly coisometric — holds without
  change.
- **Lean counterexample & repaired proof**:
  - Counterexample $y = -g_\pi$ at $t = 0$:
    `Papers.arxiv_2109_01786.erratum_coisometries_antipodal_counterexample` and
    `Papers.arxiv_2109_01786.erratum_coisometries_unique_fiber_false`
    (`Papers/arxiv_2109_01786/ErrataCounterexamples.lean`).
  - Repaired two-point support lemma and full proof of Remark 3.11:
    `Papers.arxiv_2109_01786.coisomCLM_support_subset_pair`,
    `Papers.arxiv_2109_01786.coisomCLM_isLp0StrictlyCoisometric`,
    `Papers.arxiv_2109_01786.coisomCLM_not_isLpStrictlyCoisometric`, and
    `Papers.arxiv_2109_01786.exists_lp0StrictlyCoisometric_not_lpStrictlyCoisometric`
    (`Papers/arxiv_2109_01786/CoisometryExample.lean`).

## Source & Attribution

- **Title**: *Free and projective generalized multinormed spaces*
- **Author(s)**: A.Ya. Helemskii, T. Oikhberg
- **Copyright**: Copyright © 2023 A.Ya. Helemskii, T. Oikhberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.01786v1 (`arXiv:2109.01786v1`); DOI: https://doi.org/10.1016/j.jmaa.2022.126660; *Journal of Mathematical Analysis and Applications* 519 (2023), 126660
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete Lean 4 formalization of `arXiv:2109.01786v1` (*Journal of
Mathematical Analysis and Applications* 519 (2023), 126660), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero open-conjecture hypotheses. Every
definition, proposition, lemma, theorem, remark, and counterexample in the compiled TeX source
(`main.tex`) is formalized inside `namespace Papers.arxiv_2109_01786` and exported via
`Papers/arxiv_2109_01786.lean`.

General `L`-space constructions and theorems hold over `[RCLike 𝕜]`, while Remark 3.11 and
Proposition 3.12 (the closing `L_1(0, 1)` counterexamples in `CoisometryExample.lean` and
`PolyhedralNoLift.lean`, matching `main.tex` lines 1290–1329) are formalized over `ℝ`. Four minor
boundary/intermediate statement refinements (nonemptiness of the base set $M$ in Proposition 2.8,
asymptotic $\odot^0$-projectivity in the converse of Proposition 3.4, infinite-dimensionality of
$L_p^0(X)$ for the converse direction of Lemma 3.9, and two-point antipodal support in the
intermediate step of Remark 3.11) are documented in `## Formalization Notes` (with compiling
counterexamples on genuine carriers in `ErrataCounterexamples.lean`).

## Section-to-Module Mapping

| Source Section & Labels (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 `d:L norm`, `r:normed`, subspaces, `d:L space`, `d:projectivity`, `p:characterization of projectivity`, `d:retraction`, `p:retract of projective`, Rmk 1.8 | `Papers/arxiv_2109_01786/Defs.lean` | `LSpace`, `LSpace.norm`, `LSpace.subspace`, `IsLBounded`, `lbNorm`, `IsLContractive`, `IsLIsometric`, `IsLStrictlyCoisometric`, `IsLCoisometric`, `IsMetricallyProjective`, `IsExtremelyProjective`, `isMetricallyProjective_iff`, `isExtremelyProjective_iff`, `IsRetract`, `IsNearRetract`, `IsLDirectSummand`, `IsAlmostLDirectSummand`, `IsRetract.isMetricallyProjective`, `IsNearRetract.isExtremelyProjective`, `IsAlmostLDirectSummand.isExtremelyProjective` |
| §1 `L_p^0(X)` simple functions, finite partitions, contractive projections `Q^ν` (Ex. 2.3), proper presentation | `Papers/arxiv_2109_01786/LpPartitions.lean` | `LpSimpleSubmodule`, `LpSimple`, `denseRange_lpSimple_subtype`, `FiniteMeasPartition`, `partitionSubmodule`, `partitionSimpleSubmodule`, `partitionSimpleSubmodule_linearIsometryEquiv`, `Qν`, `QνSimple`, `lpSimple_isProperlyPresented`, `exists_partition_contractive_proj_of_finiteDimensional` |
| §1 Equivalence of `L_p(X)`-spaces and `L_p^0(X)`-spaces (L348–376) | `Papers/arxiv_2109_01786/LpEquivalence.lean` | `extendLpOp`, `lpToLp0LSpace`, `lp0ToLpLSpace`, `lpLSpaceEquiv`, `isLBounded_lpToLp0_iff`, `lbNorm_lpToLp0`, `isLContractive_lpToLp0_iff`, `isLIsometric_lpToLp0_iff`, `lp0ToLp_minLSpace`, `lp0ToLp_l1DirectSumLSpace` |
| §2 Minimal `L`-spaces `MIN(X)`, algebraic `⊕_1`-sums (`eq:oplus operators`, `eq:oplus norms`), Bochner `L_1(μ; G)` | `Papers/arxiv_2109_01786/L1SumAndMin.lean` | `minLSpace`, `l1DirectSumLSpace`, `single_isLIsometric`, `comp_coprodLM`, `lbNorm_coprodLM_eq_ciSup`, `coprodLContractionEquiv`, `bochnerL1LSpace` |
| §2 `d:admissible`, `e:LNor1`, `e:contractively complemented subspaces`, `p:coisometric admissible`, `p:odot criterion` | `Papers/arxiv_2109_01786/Functors.lean` | `LFunctor`, `LFunctor.IsAdmissible`, `circleFunctor`, `circleFunctor_isAdmissible_iff`, `ComplementedFamily`, `ComplementedFamily.condExp`, `odotNuFunctor`, `odotFunctor`, `odotOpenFunctor`, `IsLStrictlyCoisometric.odot_isAdmissible`, `IsLCoisometric.odotOpen_isAdmissible`, `ComplementedFamily.IsProperlyPresented`, `odot_contractive_iff`, `odot_isAdmissible_iff`, `odotOpen_isAdmissible_iff` |
| §2 `d:free space`, uniqueness, `p:quotient onto base`, `p:must be fin dim`, `p:norm est`, `p:isometric isomorphism`, `p:singleton base` | `Papers/arxiv_2109_01786/FreeDuality.lean` | `FreeLSpace`, `IsFreeLSpace`, `IsFreeLSpace.unique_lIsometricEquiv`, `FreeLSpace.quotient_onto_base`, `finiteDimensional_of_odotFree`, `wNu`, `iNu`, `iNu_isLBounded`, `lbNorm_iNu_eq`, `iNuEquiv`, `odotNuFreeEquiv`, `odotNu_isFreeLSpace` |
| §2 `p:adding free`, `r:general free`, `r:a kind of freeness`, `t:criterion for freeness`, Rmk 2.16, `p:norm of I_Ef`, `r: form of pi` | `Papers/arxiv_2109_01786/FreeCriterion.lean` | `odotStarLSpace`, `odotStar_isFreeLSpace`, `odotFreeLSpace`, `odotFree_isFreeLSpace`, `CatFreeObject`, `isCatFreeObject_of_coproduct_family`, `isCatFreeObject_of_coproduct_base`, `odotNuLBoundedEquiv`, `not_exists_coprod_in_lNor`, `exists_odotFree_iff_finiteDimensional`, `exists_circleFree_iff_finiteDimensional`, `FreeLSpace.lbNorm_equiv_eq`, `odotPi`, `odotPi_isAdmissible` |
| Finite `ℓ_p` duality & finite-dimensional Tzafriri–Ando theorem (cited at L523, L1242–1247) | `Papers/arxiv_2109_01786/FiniteLpProjections.lean` | `piLpStrongDualEquiv`, `nonempty_linearIsometryEquiv_piLp_of_finrank_eq_one`, `piLp_subspace_equiv_piLp_of_contractive_proj`, `piLp_range_equiv_piLp_of_contractive_idem` |
| §3 `d:generalized projectivity`, `p:retract is projective`, `p:free spaces are projective`, `p:odot projectivity`, `t:F(M)`, `p:conclusion about properly presented`, `t:describe_projectivity` | `Papers/arxiv_2109_01786/Projectivity.lean` | `LFunctor.IsProjective`, `LFunctor.IsAsymptoticallyProjective`, `IsRetract.isProjective`, `IsNearRetract.isAsymptoticallyProjective`, `IsFreeLSpace.isProjective`, `odot_isProjective_iff_isMetricallyProjective`, `odotOpen_isAsymptoticallyProjective_iff_isExtremelyProjective`, `odotFreeLSpace_isMetricallyProjective`, `odotFreeLSpace_isExtremelyProjective`, `wellComposedLSpace`, `IsWellComposed`, `IsRetract.isMetricallyProjective_of_isWellComposed`, `IsNearRetract.isExtremelyProjective_of_isWellComposed`, `IsMetricallyProjective.exists_isWellComposed_isRetract`, `IsExtremelyProjective.exists_isWellComposed_isNearRetract`, `exists_isWellComposed_isLStrictlyCoisometric` |
| §3 `l:LpX vs Lp0X projectvity`, `l:well composed`, `t:projective LpX`, `p:not a strict coisometry` (on `IsWellComposed`) | `Papers/arxiv_2109_01786/LpProjectivity.lean` | `IsLStrictlyCoisometric.lpToLp0`, `isLCoisometric_lpToLp0_iff`, `isRetract_lpToLp0_iff`, `isNearRetract_lpToLp0_iff`, `IsWellComposed.isLp0MinPiLpSum`, `lp0_isWellComposed_iff_isLp0MinPiLpSum`, `lpSimple_isMetricallyProjective_iff`, `lpSimple_isExtremelyProjective_iff`, `lp_isExtremelyProjective_iff`, `lp_isMetricallyProjective_of_retract_wellComposed`, `lpSimple_exists_strictlyCoisometric_of_wellComposed`, `lp_exists_coisometric_of_wellComposed`, `exists_l1Space_not_strictCoisometric_image_of_isWellComposed` |
| §3 `r:coisometries` (`L_1^0(0,1)`-strict coisometry not `L_1(0,1)`-strictly coisometric, over `ℝ`) | `Papers/arxiv_2109_01786/CoisometryExample.lean` | `coisomCLM`, `coisomCLM_isLp0StrictlyCoisometric`, `coisomCLM_support_subset_pair`, `coisomCLM_not_isLpStrictlyCoisometric`, `exists_lp0StrictlyCoisometric_not_lpStrictlyCoisometric` |
| §3 `p:not a strict coisometry` (`MIN(C(𝕋, ℝ))` Gaussian & polyhedral obstruction, over `ℝ`) | `Papers/arxiv_2109_01786/PolyhedralNoLift.lean` | `circleCoordIsometry`, `gaussianPairIsometry`, `gaussianCircleTensor_tensorNorm`, `isPolytope_closedBall_subspace_piLp_one_top`, `not_exists_strictCoisometry_l1DirectSum_min_piLp_top`, `exists_l1Space_not_strictCoisometric_of_wellComposed` |
| Statement & proof discrepancy counterexamples | `Papers/arxiv_2109_01786/ErrataCounterexamples.lean` | `erratum_must_be_fin_dim_empty_counterexample`, `erratum_well_composed_finite_measure_space_counterexample`, `erratum_coisometries_antipodal_counterexample` |
