# On $\alpha$-Firmly Nonexpansive Operators in $r$-Uniformly Convex Spaces (`arXiv:2104.05304v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Arian Bërdëllima and Gabriele Steidl
- **Title**: *On $\alpha$-Firmly Nonexpansive Operators in $r$-Uniformly Convex Spaces*
- **Preprint / Publication**: `arXiv:2104.05304v3` (https://arxiv.org/abs/2104.05304), *Results in Mathematics* 76(4), 2021, DOI: https://doi.org/10.1007/s00025-021-01481-8
- **Root module**: `Papers/arxiv_2104_05304.lean` (`namespace Papers.arxiv_2104_05304`)

## Scope

All definitions, lemmas, propositions, theorems, corollaries, counterexamples, and illustrative
constructions from Sections 2–6 and Appendix A of `arXiv:2104.05304v3` are formalized inside
`namespace Papers.arxiv_2104_05304`:

- **Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - **Section 2 (`AlphaFirmlyNonexpansive.lean`)**: equivalence between $r$-uniform convexity and
    power-type modulus of convexity, Proposition 2.1, Clarkson and Ball–Carlen–Lieb inequalities on
    $L^p$ and $\ell^p$, Proposition 2.2 on metric projections onto nonempty closed convex subsets of
    $r$-uniformly convex Banach spaces, and Remark 2.3 on Hilbert-space metric projections.
  - **Section 3 & Appendix A (`AlphaFirmlyNonexpansive.lean`, `AlphaAveragedOperators.lean`)**:
    Remark 3.1, Proposition 3.2, Proposition 3.3 i)–ii), Remark 3.4, Proposition 3.5 with the full
    Appendix A proofs, Proposition 3.6, and the separation counterexamples on $\ell^p_n$ (`PiLp`,
    Example 3.7) and $\ell^p(\mathbb{N})$ (`lp`, Example 3.8).
  - **Section 4 (`QuasiAlphaFirmly.lean`)**: Lemma 4.1, Proposition 4.2, and Proposition 4.3,
    together with counterexamples on $\mathbb{R}$ and amended statements documented in
    `## Formalization Notes`.
  - **Section 5 (`FixedPointConvergence.lean`)**: Lemma 5.1, Lemma 5.3, Theorem 5.4, Corollary 5.5,
    uniform Gâteaux sphere characterization of Fréchet-differentiable norms, Theorem 5.6, Theorem
    5.7, Corollary 5.8, and infinite-dimensional $\ell^p(\mathbb{N})$ instantiations.
  - **Subsections 6.1 & 6.2 (`SemigroupDeepLearning.lean`)**: $\frac{1}{2}$-averaged and
    $\alpha$-firmly nonexpansive layered neural networks on $\ell^p$ with stable activations,
    Proposition 6.1, resolvent fixed-point equivalence and weak iteration convergence, and
    Crandall–Liggett nonlinear semigroup generation (including uniform convergence on bounded
    intervals $[0, M]$).
  - **Subsection 6.3 (`ContractiveProjectionsLp.lean`)**: Theorems 6.2, 6.3, and 6.4 on contractive
    projections with contractive complement in $L^p$ ($1 < p < \infty$, $\sigma$-finite $\mu$) via
    the unconditional proof of `MeasureTheory.Lp.byrne_sullivan_norm_two_smul_sub_id` (C. Byrne, Jr.
    and F. E. Sullivan, *"Contractive projections with contractive complement in $L_p$ spaces"*,
    *Journal of Multivariate Analysis* **2**(1), 1972, 1–13, Theorem 2.1), the Hilbert-space case
    $p = 2$ on `MeasureTheory.Lp ℝ 2 μ`, and the concrete $\ell^p(\mathbb{N})$ coordinate-swap
    feasibility construction.
- **External published theorems**: None.
- **Open conjectures / preprint hypotheses**: None.

## Module Map

- `Papers/arxiv_2104_05304/Defs.lean` — $\alpha$-firmly nonexpansive, Bruck firmly nonexpansive,
  $\alpha$-averaged, quasi $\alpha$-firmly nonexpansive, and asymptotically regular operators, plus
  finite convex combinations and ordered compositions (`operatorConvComb`, `operatorFinComp`).
- `Papers/arxiv_2104_05304/AlphaFirmlyNonexpansive.lean` — Section 2 ($r$-uniformly convex spaces
  and metric projections) and Subsections 3.1–3.2 (Bruck relations and $\alpha$-firmly nonexpansive
  calculus).
- `Papers/arxiv_2104_05304/AlphaAveragedOperators.lean` — Subsection 3.3, Appendix A, and
  Examples 3.7–3.8 ($\alpha$-averaged operators, Hilbert characterization, and separation on
  `PiLp` and `lp`).
- `Papers/arxiv_2104_05304/QuasiAlphaFirmly.lean` — Section 4 (fixed-point sets and calculus of
  quasi $\alpha$-firmly nonexpansive operators, plus counterexamples and repairs).
- `Papers/arxiv_2104_05304/FixedPointConvergence.lean` — Section 5 (asymptotic regularity, Opial
  and metric-projection convergence, Browder demiclosedness, and Fréchet-smooth weak iteration).
- `Papers/arxiv_2104_05304/SemigroupDeepLearning.lean` — Subsections 6.1 and 6.2 (layered neural
  networks on $\ell^p$, nonexpansive resolvents, and Crandall–Liggett semigroups).
- `Papers/arxiv_2104_05304/ContractiveProjectionsLp.lean` — Subsection 6.3 (Byrne–Sullivan
  characterization, alternating and averaged contractive projections in $L^p$, and the
  $\ell^p(\mathbb{N})$ coordinate-swap example).
- `## Formalization Notes` — Minor mathematical discrepancies in `arXiv:2104.05304v3`
  with counterexamples and amended statements.

Supporting reusable `PaperLib` modules:
- `PaperLib/Analysis/NormedSpace/PowerUniformConvexity.lean`
- `PaperLib/Analysis/NormedSpace/LpPowerConvexity.lean`
- `PaperLib/Analysis/FixedPoint/BrowderDemiclosed.lean`
- `PaperLib/Analysis/NormedSpace/ContractiveProjection.lean`
- `PaperLib/MeasureTheory/Function/LpSmooth.lean`
- `PaperLib/MeasureTheory/Function/LpSupportMaximal.lean`
- `PaperLib/MeasureTheory/Function/AndoProjection.lean`
- `PaperLib/MeasureTheory/Function/ByrneSullivanProjection.lean`

## Formalization Notes

The notes below record minor mathematical discrepancies and hypothesis clarifications in the
compiled source of Arian Bërdëllima and Gabriele Steidl, *"On $\alpha$-Firmly Nonexpansive
Operators in $r$-Uniformly Convex Spaces"*, `arXiv:2104.05304v3` (*Results in Mathematics* 76(4),
2021, DOI `10.1007/s00025-021-01481-8`; `fne_Berdellima--Steidl.tex`), together with the
counterexamples and amended statements formalized in `namespace Papers.arxiv_2104_05304`.

---

### 1. Proposition 3.3 (`fne_Berdellima--Steidl.tex`, line 409)

- **Source statement**: After establishing in i) and ii) that convex combinations
  $\sum_{i=1}^n w_i T_i$ and compositions $T_n \cdots T_2 T_1$ of $\alpha_i$-firmly nonexpansive
  operators are $\alpha$-firmly nonexpansive, the final sentence of Proposition 3.3 states:
  *"The same relations are fulfilled for quasi $\alpha$-firmly nonexpansive operators
  $T_1, T_2, \ldots, T_n : X \to X$."*
- **Observation**: By the definition in Section 4 (`fne_Berdellima--Steidl.tex`, lines 595–600), a
  quasi $\alpha$-firmly nonexpansive operator must have a nonempty fixed-point set. Without assuming
  $\bigcap_{i=1}^n \mathrm{Fix}\,T_i \neq \emptyset$ (which the authors subsequently add in
  Proposition 4.3, line 698), both the convex combination and the composition of two quasi
  $\frac{1}{2}$-firmly nonexpansive operators on $X = \mathbb{R}$ ($r = 2$, $c_2 = 2$) can be
  fixed-point-free:
  - **Convex combination**: $T_1(x) = 0$ ($\mathrm{Fix}\,T_1 = \{0\}$) and
    $T_2(x) = \frac{3}{4}$ for $x = \frac{1}{2}$, $T_2(x) = 1$ for $x \neq \frac{1}{2}$
    ($\mathrm{Fix}\,T_2 = \{1\}$) are quasi $\frac{1}{2}$-firmly nonexpansive on $\mathbb{R}$, yet
    $\frac{1}{2} T_1 + \frac{1}{2} T_2$ has empty fixed-point set
    (`Papers.arxiv_2104_05304.not_isQuasiAlphaFirmlyNonexpansive_operatorConvComb_counterexample`
    in `QuasiAlphaFirmly.lean`).
  - **Composition**: $T_1(x) = \frac{1}{2}$ for $x = \frac{3}{4}$, $T_1(x) = 0$ for
    $x \neq \frac{3}{4}$ ($\mathrm{Fix}\,T_1 = \{0\}$) and $T_2(0) = \frac{3}{4}$,
    $T_2(\frac{1}{2}) = \frac{7}{8}$, $T_2(x) = 1$ for $x \notin \{0, \frac{1}{2}\}$
    ($\mathrm{Fix}\,T_2 = \{1\}$) are quasi $\frac{1}{2}$-firmly nonexpansive on $\mathbb{R}$, yet
    $T_2 \circ T_1$ has empty fixed-point set
    (`Papers.arxiv_2104_05304.not_isQuasiAlphaFirmlyNonexpansive_operatorFinComp_counterexample`
    in `QuasiAlphaFirmly.lean`).
- **Formalization**: Under the common-fixed-point condition
  $\bigcap_{i=1}^n \mathrm{Fix}\,T_i \neq \emptyset$ of Proposition 4.3, both calculus rules hold
  with the exact constants of Proposition 3.3
  (`Papers.arxiv_2104_05304.isQuasiAlphaFirmlyNonexpansive_operatorConvComb` and
  `Papers.arxiv_2104_05304.isQuasiAlphaFirmlyNonexpansive_operatorFinComp` in
  `QuasiAlphaFirmly.lean`).

---

### 2. Proposition 4.2 (`fne_Berdellima--Steidl.tex`, lines 637–644 and 686–688)

- **Source statement**: For quasi $\alpha_i$-firmly nonexpansive operators $T_1, \ldots, T_n : X \to X$
  and weights $w_i \in [0, 1]$ with $\sum_{i=1}^n w_i = 1$ and
  $\bigcap_{i=1}^n \mathrm{Fix}\,T_i \neq \emptyset$, Proposition 4.2 asserts for
  $S := \sum_{i=1}^n w_i T_i$ that $\mathrm{Fix}\,S = \bigcap_{i=1}^n \mathrm{Fix}\,T_i$ (deducing
  $T_i x = x$ for every $i$ from
  $\frac{c_r}{2} \sum_{i=1}^n w_i \frac{1 - \alpha_i}{\alpha_i} \|x - T_i x\|^r \le 0$ on
  lines 686–687).
- **Observation**: When a weight $w_i$ equals $0$, the $i$-th summand vanishes identically and does
  not constrain $T_i x$. On $X = \mathbb{R}$ ($r = 2$, $c_2 = 2$) with $n = 2$, $T_1 = \mathrm{id}$,
  $T_2 = 0$, $w_1 = 1$, and $w_2 = 0$, we have $\mathrm{Fix}\,T_1 \cap \mathrm{Fix}\,T_2 = \{0\} \neq \emptyset$,
  whereas $S = \mathrm{id}$ has $\mathrm{Fix}\,S = \mathbb{R} \neq \{0\}$
  (`Papers.arxiv_2104_05304.fixedPoints_operatorConvComb_ne_iInter_counterexample` in
  `QuasiAlphaFirmly.lean`). (Notice that in Theorem 6.4 on line 1210, the authors restrict to
  strictly positive weights $w_i \in (0, 1)$.)
- **Formalized repairs**:
  1. For general weights $w_i \in [0, 1]$ with $\sum_{i=1}^n w_i = 1$,
     $\mathrm{Fix}\,S = \bigcap_{i : w_i > 0} \mathrm{Fix}\,T_i$
     (`Papers.arxiv_2104_05304.fixedPoints_operatorConvComb_eq_biInter_pos` in
     `QuasiAlphaFirmly.lean`).
  2. When $w_i > 0$ for all $i \in \{1, \ldots, n\}$,
     $\mathrm{Fix}\,S = \bigcap_{i=1}^n \mathrm{Fix}\,T_i$
     (`Papers.arxiv_2104_05304.fixedPoints_operatorConvComb_eq_iInter` in
     `QuasiAlphaFirmly.lean`).

---

### 3. Example 3.8 (`fne_Berdellima--Steidl.tex`, lines 581–586)

- **Source statement**: For $X = \ell_p(\mathbb{N})$ ($p > 2$) and the first-coordinate projection
  $T(x_1, x_2, \ldots) = (x_1, 0, 0, \ldots)$, assuming $T = (1 - \alpha_r) I + \alpha_r R$ with
  $\alpha_r = c_r / (c_r + 2)$, lines 581–586 state the strict inequality
  $\|x - y\|^r < \|R x - R y\|^r$ *"for all $x, y \neq 0$"*.
- **Observation**: Whenever $(I - T) x = (I - T) y$ — for example at the distinct nonzero vectors
  $x = (2, 0, 0, \ldots)$ and $y = (1, 0, 0, \ldots)$ in $\mathrm{Fix}\,T = \mathrm{Fix}\,R$ — the
  residual term $\|(I - T) x - (I - T) y\|^r$ vanishes and $\|R x - R y\|^r = \|x - y\|^r$
  (`Papers.arxiv_2104_05304.norm_companion_of_lpFirstCoordProj_eq_on_firstCoord` in
  `AlphaAveragedOperators.lean`).
- **Formalization**: The strict inequality $\|x - y\| < \|R x - R y\|$ holds for every pair
  $x, y \in \ell_p(\mathbb{N})$ satisfying $(I - T) x \neq (I - T) y$
  (`Papers.arxiv_2104_05304.norm_lt_norm_companion_of_lpFirstCoordProj`), in particular for
  $x = e_1 = (0, 1, 0, \ldots)$ and $y = 0$, so the conclusion of Example 3.8 that $R$ is not
  nonexpansive and $T$ is not $\alpha_r$-averaged holds unconditionally
  (`Papers.arxiv_2104_05304.not_lipschitzWith_one_companion_of_lpFirstCoordProj` and
  `Papers.arxiv_2104_05304.not_isAlphaAveraged_lpFirstCoordProj` in
  `AlphaAveragedOperators.lean`).

---

### 4. Lemma 5.3 (Nonemptiness of the Reference Set $S$)

- **Source statement**: Lemma 5.3 states that if $(X, \|\cdot\|)$ is a uniformly convex Banach
  space with Opial's property and $(x_n)_{n \in \mathbb{N}} \subseteq X$ is a Fejér monotone
  sequence with respect to a set $S \subseteq X$ whose weak cluster points all belong to $S$, then
  $x_n \rightharpoonup x$ for some $x \in S$.
- **Observation**: Boundedness of $(x_n)_{n \in \mathbb{N}}$ from Fejér monotonicity requires
  $S \neq \emptyset$. When $S = \emptyset$, the unbounded sequence $u_n = n$ on $X = \mathbb{R}$ is
  vacuously Fejér monotone with respect to $S$ and has no weak cluster points (so every weak cluster
  point vacuously belongs to $S$), yet does not converge weakly to any element of $S$.
- **Formalization**: `Papers.arxiv_2104_05304.existsUnique_mem_and_tendsto_toWeakSpace_of_fejer_opial`
  in `FixedPointConvergence.lean` makes the standing hypothesis `hS : S.Nonempty` explicit (which is
  automatically satisfied in Theorem 5.4 via $\mathrm{Fix}\,T \neq \emptyset$).

---

### 5. Subsection 6.2 (Resolvent Iteration and Crandall–Liggett Approximations)

- **Source statement**: Following Proposition 6.1, the prose discussion in Subsection 6.2 remarks
  that (i) when $X$ is an $r$-uniformly convex space satisfying Opial's property (*"else a separable
  space"*), the resolvent iterates $x_{n+1} := R_\lambda x_n$ converge weakly to an element in
  $\mathrm{Fix}\,R_\lambda = \mathrm{Fix}\,F$ by Corollary 5.5 (respectively Corollary 5.8), and
  (ii) the $n$-fold resolvent composition $T_{n,t} = R_{t/n}^n$ is $\alpha$-firmly nonexpansive with
  constant $\alpha_n = n^{p-1} / (n^{p-1} + 1)$.
- **Observation**: Three minor clarifications make the formal statements exact:
  1. Weak convergence of the resolvent iterates requires $\mathrm{Fix}\,F \neq \emptyset$ (so that
     $\mathrm{Fix}\,R_\lambda = \mathrm{Fix}\,F \neq \emptyset$ and $R_\lambda$ is quasi
     $\alpha$-firmly nonexpansive).
  2. In the second branch invoking Corollary 5.8, the required geometric hypothesis on $X$ is a
     Fréchet-differentiable norm rather than separability (as stated in Corollary 5.8 itself;
     *"separable space"* is a brief prose slip).
  3. Applying Proposition 3.3 ii) in an $r$-uniformly convex space with $\alpha_{\max} = \frac{1}{2}$
     gives exponent $r - 1$, namely $\alpha_n = n^{r-1} / (n^{r-1} + 1)$.
- **Formalization**:
  `Papers.arxiv_2104_05304.existsUnique_fixedPoint_weak_and_metricProj_tendsto_nonexpansiveResolvent`,
  `Papers.arxiv_2104_05304.existsUnique_fixedPoint_tendsto_toWeakSpace_nonexpansiveResolvent`, and
  `Papers.arxiv_2104_05304.isAlphaFirmlyNonexpansive_resolventEulerApprox` in
  `SemigroupDeepLearning.lean` incorporate `hFix : (Function.fixedPoints F).Nonempty`,
  `[HasFrechetDiffNorm X]`, and the exponent `r - 1`.

## Source & Attribution

- **Title**: *On $\alpha$-Firmly Nonexpansive Operators in $r$-Uniformly Convex Spaces*
- **Author(s)**: Arian Bërdëllima, Gabriele Steidl
- **Copyright**: Copyright © 2021 Arian Bërdëllima, Gabriele Steidl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.05304 (`arXiv:2104.05304v3`); DOI: https://doi.org/10.1007/s00025-021-01481-8; *Results in Mathematics*, 76(4), 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
