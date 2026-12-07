# Lean 4 Formalization of `arXiv:2103.14993`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of every compiled definition, example, remark, proposition,
theorem, and corollary (`def2.3` through `thm4.9`) from *(p, q)-Frame measures on LCA groups:
Perturbations and construction* (`main.tex`, `arXiv:2103.14993`).

All declarations live strictly in `namespace Papers.arxiv_2103_14993`, build on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers, and are proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`; zero custom axioms).

## Source & Attribution

- **Title**: *(p, q)-Frame measures on LCA groups: Perturbations and construction*
- **Author(s)**: Abdolreza Tahmasebi Birgani, Mohammad Sadegh Asgari
- **Copyright**: Copyright © 2021 Abdolreza Tahmasebi Birgani, Mohammad Sadegh Asgari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.14993 (`arXiv:2103.14993v1`); DOI: https://doi.org/10.1016/j.jmaa.2021.125183; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Axioms**: Every theorem in `Papers.arxiv_2103_14993` depends solely on standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- **Discrepancies repaired with full downstream coverage**: Eight source-statement discrepancies
  (`rem2.10`, `rem2.12`, `def3.07`(i), `thm3.15`(i), `pro4.1`, `pro4.001`, `thm4.6`, `thm4.7`) are
  refuted in their literal printed form by public counterexamples and proved in sharp repaired form
  under standard Lean axioms; all downstream Section 3 and Section 4 results are proved on those
  repairs (see [Formalization Notes](#formalization-notes)). In particular, `thm4_6_repaired` holds
  at full `[SigmaFinite ν] [SigmaFinite ρ]` generality on arbitrary infinite-dimensional $L^2(\mu)$
  spaces via `synthesisOpL2` and dense $L^1(\rho) \cap L^2(\rho)$, while
  `thm4_6_repaired_of_isFiniteMeasure` gives the finite-measure specialization.
- **Generalizations & tacit hypotheses**: `isFrameMeasureWith_restrict_haar_withDensity_of_aemeasurable`
  generalizes `exam2.9` from $\varphi \in L^1(\widehat{G})$ (which forces compact $\widehat{G}$ when
  $0 < A \le \varphi$ a.e.) to bounded positive a.e.-measurable densities on arbitrary dual groups
  such as $\mathbb{R}^d$ and $\mathbb{T}^d$; `thm3_17` generalizes Theorem 3.17 by requiring
  atomlessness only of `lam` (not `μ`); `thm4_7_repaired` and `cor4_8` work for arbitrary Borel
  `lam` under explicit `MemLp` integrability of `fourierTransform lam`; and `cor4_8` /
  `cor4_8_of_isFiniteMeasure` strictly generalize Corollary 4.8 by deriving `0 ≤ max C (max D M)`
  automatically instead of assuming `0 ≤ C, D, M`. Standard tacit hypotheses in abstract harmonic
  analysis (`μ ≠ 0`, `ρ ≠ 0`, Borel regularity, $\sigma$-finiteness / Polish metrizability of `G`
  and `Ĝ`, and finiteness of dual measures where needed for pointwise Bochner integrals) are made
  explicit in the Lean signatures.
- **Joint non-vacuity**: `standing_hypotheses_nonvacuous` exhibits concrete non-singleton finite
  measures on `G = ℝ` jointly satisfying all hypotheses of `thm4_6_repaired_of_isFiniteMeasure`,
  `thm4_7_repaired_of_isFiniteMeasure`, `cor4_8_of_isFiniteMeasure`, and `thm4_9`, while
  `thm4_6_infinite_dim_nonvacuous` exhibits an infinite-dimensional $L^2(\mu)$ witness on
  `G = AddCircle 1` with non-finite $\sigma$-finite dual measures $\nu, \rho$ satisfying
  `thm4_6_repaired`.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2103_14993.lean](Papers/arxiv_2103_14993/) | Umbrella module re-exporting all 10 submodules |
| [Papers/arxiv_2103_14993/Defs.lean](Papers/arxiv_2103_14993/Defs.lean) | Dual topology/regularity bridges, Fourier/inverse Fourier/Stieltjes transforms (`def2.3`), `(p, q)`-Bessel/frame/Plancherel measures (`def2.5`), `q`-frames (`def2.11`) |
| [Papers/arxiv_2103_14993/SupportAndLp.lean](Papers/arxiv_2103_14993/SupportAndLp.lean) | `L^p`/`lintegral` bridges, `IsBorelSupport` & `IsPackingPair` (`def3.07`), `support_conv_eq_closure`, `translateMeasure` (`def3.011`) |
| [Papers/arxiv_2103_14993/BasicExamples.lean](Papers/arxiv_2103_14993/BasicExamples.lean) | `rem2.4`, `exam2.8`, `exam2.81` (Plancherel + Riesz–Thorin), `exam2.9`, `rem2.10` (counterexample + repair + existence), `rem2.12` (forward, counterexample, weighted converse) |
| [Papers/arxiv_2103_14993/Transformations.lean](Papers/arxiv_2103_14993/Transformations.lean) | `pro3.1`, `pro3.2`, `thm3.3`, `thm3.4`, `cor3.5`, `thm3.6`, `thm3.7`, `thm3.8`, `cor3.9`, `thm3.10`, `pro3.12` |
| [Papers/arxiv_2103_14993/Uniformity.lean](Papers/arxiv_2103_14993/Uniformity.lean) | `σ`-compact metrizable Polish bridge, `thm3.11`, `lem3.13`, `thm3.14` |
| [Papers/arxiv_2103_14993/PackingPairs.lean](Papers/arxiv_2103_14993/PackingPairs.lean) | `def3.07`(i) counterexample, `thm3.15` (typo counterexample, repaired disjointness, (ii)–(iv)), `thm3.17` |
| [Papers/arxiv_2103_14993/PerturbationOperators.lean](Papers/arxiv_2103_14993/PerturbationOperators.lean) | `pro4.1` (counterexample + homotopy repair), `analysisOp`, `synthesisOp`, `pro4.001` (counterexample + repair), `cor4.0001`, `cor4.4`, `cor4.5` |
| [Papers/arxiv_2103_14993/PerturbationTheorems.lean](Papers/arxiv_2103_14993/PerturbationTheorems.lean) | `thm4.6` (non-`σ`-finite counterexample on `ZMod 2`, general `σ`-finite stability theorem `thm4_6_repaired`, and finite-measure specialization) |
| [Papers/arxiv_2103_14993/PerturbationStability.lean](Papers/arxiv_2103_14993/PerturbationStability.lean) | `thm4.7` (counterexample to `√A` on `ZMod 4` + repaired `A^(1/q)` theorem), `cor4.8` |
| [Papers/arxiv_2103_14993/PerturbationCharacterization.lean](Papers/arxiv_2103_14993/PerturbationCharacterization.lean) | `thm4.9` (full `ENNReal` and `.toReal` `iff` forms), `standing_hypotheses_nonvacuous`, and `thm4_6_infinite_dim_nonvacuous` |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| `def2.3` (`main.tex:175-186`) | `fourierTransform`, `fourierStieltjes`, `inverseFourierTransform` | Formalized |
| `rem2.4` (`main.tex:187-190`) | `norm_fourierStieltjes_le`, `fourierStieltjes_group_uniformContinuous`, `uniformContinuous_fourierStieltjes` | Formalized |
| `def2.5` (`main.tex:192-199`) | `IsPQBesselMeasureWith`, `IsPQBesselMeasure`, `IsPQFrameMeasureWith`, `IsPQFrameMeasure`, `IsFrameMeasureWith`, `IsFrameMeasure`, `IsPQPlancherelMeasure` | Formalized |
| `exam2.8` (`main.tex:200-205`) | `isPQFrameMeasureWith_dirac`, `isPQFrameMeasureWith_conv_dirac` | Formalized |
| `exam2.81` (`main.tex:208-212`) | `isPQBesselMeasureOnL1InterLpWith_plancherelMeasure` | Formalized |
| `exam2.9` (`main.tex:213-226`) | `isFrameMeasureWith_restrict_haar_withDensity`, `isFrameMeasureWith_restrict_haar_withDensity_of_aemeasurable` | Formalized + generalized |
| `rem2.10` (`main.tex:227-233`) | `rem2_10_counterexample`, `rem2_10_repair_zero`, `rem2_10_repair`, `exists_pqBesselMeasure` | Counterexample + repaired |
| `def2.11` (`main.tex:234-241`) | `IsQFrameForLpWith`, `IsWeightedQFrameForLpWith`, `IsPQFrameSpectralWith`, `IsPQFrameSpectral` | Formalized |
| `rem2.12` (`main.tex:242-254`) | `rem2_12_forward`, `rem2_12_counterexample`, `rem2_12_converse_repaired` | Forward + counterexample + repaired |
| `pro3.1` (`main.tex:264-281`) | `exists_bound_of_isCompact_of_isPQBesselMeasureWith`, `isFiniteMeasureOnCompacts_of_isPQBesselMeasureWith`, `sigmaFinite_of_isPQBesselMeasureWith_of_connectedSpace` | Formalized |
| `pro3.2` (`main.tex:284-294`) | `isPQBesselMeasureWith_of_isFiniteMeasure`, `isPQBesselMeasure_of_isFiniteMeasure` | Formalized |
| `thm3.3` (`main.tex:298-312`) | `isPQFrameMeasureWith_dirac_conv_iff`, `isPQFrameMeasure_dirac_conv_iff` | Formalized |
| `thm3.4` (`main.tex:315-329`) | `isPQFrameMeasureWith_dirac_mconv_iff`, `isPQFrameMeasure_dirac_mconv_iff` | Formalized |
| `cor3.5` (`main.tex:332-335`) | `isPQFrameMeasureWith_dirac_conv_mconv_iff`, `isPQFrameMeasure_dirac_conv_mconv_iff` | Formalized |
| `thm3.6` (`main.tex:336-351`) | `isPQFrameMeasureWith_mconv`, `isPQFrameMeasure_mconv` | Formalized |
| `def3.07` (`main.tex:352-359`) | `IsBorelSupport`, `IsPackingPair`, `support_conv_eq_closure`, `def3_07_i_counterexample` | Side identity counterexample + repaired |
| `thm3.7` (`main.tex:362-378`) | `isPQFrameMeasureWith_withDensity_left`, `isPQFrameMeasureWith_of_withDensity_left`, `isPQFrameMeasure_withDensity_left_iff` | Formalized |
| `thm3.8` (`main.tex:380-384`) | `isPQFrameMeasureWith_withDensity_right`, `isPQFrameMeasureWith_of_withDensity_right`, `isPQFrameMeasure_withDensity_right_iff` | Formalized |
| `cor3.9` (`main.tex:385-390`) | `isPQFrameMeasureWith_withDensity`, `isPQFrameMeasure_withDensity_iff` | Formalized |
| `thm3.10` (`main.tex:394-417`) | `isPQFrameMeasureWith_of_add_of_measure_support_eq_zero` | Formalized |
| `def3.011` (`main.tex:423-429`) | `translateMeasure`, `translateMeasure_apply`, `integral_translateMeasure` | Formalized |
| `thm3.11` (`main.tex:430-459`) | `thm3_11`, `thm3_11_essSup_ne_top`, `thm3_11_toReal` | Formalized |
| `pro3.12` (`main.tex:462-465`) | `isPQFrameMeasureWith_restrict`, `isPQFrameMeasureWith_restrict_of_pos` | Formalized |
| `lem3.13` (`main.tex:468-477`) | `lem3_13` | Formalized |
| `thm3.14` (`main.tex:483-508`) | `thm3_14`, `thm3_14_essSup_ne_top`, `thm3_14_essInf_ne_zero`, `thm3_14_toReal` | Formalized |
| `thm3.15` (`main.tex:513-523`) | `thm3_15_i_counterexample`, `thm3_15_i_repaired`, `thm3_15_ii`, `thm3_15_iii`, `thm3_15_iv` | Part (i) counterexample + repaired; (ii)–(iv) formalized |
| `thm3.17` (`main.tex:528-549`) | `thm3_17` | Formalized |
| `pro4.1` (`main.tex:556-561`) | `pro4_1_counterexample`, `pro4_1_repaired`, `pro4_1_repaired_linearMap` | Counterexample + repaired |
| `pro4.001` (`main.tex:564-569`) | `pro4_001_counterexample`, `pro4_001_repaired`, `pro4_001_repaired_of_isFiniteMeasure` | Counterexample + repaired |
| `cor4.0001` (`main.tex:581-585`) | `cor4_0001` | Formalized |
| `def4.2` (`main.tex:586-590`) | `analysisOp`, `analysisOp_coeFn`, `norm_analysisOp_le`, `analysisOpL2` | Formalized |
| `def4.3` (`main.tex:591-595`) | `synthesisOp`, `norm_synthesisOp_le`, `synthesisOpL2` | Formalized |
| `cor4.4` (`main.tex:597-598`) | `cor4_4`, `cor4_4_general` | Formalized |
| `cor4.5` (`main.tex:599-602`) | `cor4_5` | Formalized |
| `thm4.6` (`main.tex:605-642`) | `thm4_6_counterexample`, `thm4_6_repaired`, `thm4_6_repaired_of_isFiniteMeasure` | Counterexample + repaired |
| `thm4.7` (`main.tex:644-673`) | `thm4_7_counterexample`, `thm4_7_repaired`, `thm4_7_repaired_of_isFiniteMeasure` | Counterexample + repaired |
| `cor4.8` (`main.tex:675-687`) | `cor4_8`, `cor4_8_of_isFiniteMeasure` | Formalized (generalized) |
| `thm4.9` (`main.tex:688-707`) | `thm4_9`, `thm4_9_with_memLp`, `thm4_9_of_isFiniteMeasure`, `standing_hypotheses_nonvacuous`, `thm4_6_infinite_dim_nonvacuous` | Formalized + non-vacuity witnesses |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2103_14993
```

## Formalization Notes

All items below concern compiled mathematical statements in
`main.tex` (`arXiv:2103.14993`; Abdolreza Tahmasebi Birgani and
Mohammad Sadegh Asgari, *(p, q)-Frame measures on LCA groups: Perturbations and construction*,
*J. Math. Anal. Appl.*, 2021, DOI `10.1016/j.jmaa.2021.125183`). Each discrepancy is verified in
Lean 4 under standard Lean axioms via an explicit counterexample `theorem` and a repaired
`theorem` in `namespace Papers.arxiv_2103_14993`, and all downstream results in Sections 3 and 4
are formalized in full on the repaired statements.

---

### 1. Bessel Weight Scaling Bound in Remark 2.10 (`rem2.10`, `main.tex:227-233`)

- **Compiled statement (`main.tex:229`)**: Assumes $\sum_{\omega \in \Omega} c_\omega \le B / \mu(G)$ and concludes that $\nu = \sum_{\omega \in \Omega} c_\omega \delta_\omega$ is a $(p, q)$-Bessel measure for $\mu$ with bound $B$ for any $1 < p, q < \infty$. In `main.tex:233`, the Hölder step drops the exponent $q / p'$ on $\mu(G)$.
- **Discrepancy**: For $p = 2$ ($p' = 2$), $q = 4$, $B = 1$, and $\mu(G) = 4$, one has $q / p' = 2$, so $\mu(G)^{q / p'} = 16 \ne 4 = \mu(G)$.
- **Counterexample (`Papers.arxiv_2103_14993.rem2_10_counterexample`)**: On the compact group `G = Unit` with $p = 2$, $q = 4$, $B = 1$, $\mu = 4 \cdot \delta_{()}$, $\Omega = \{1\}$, and $c_1 = 1 / 4$, we have $\sum c_\omega = 1/4 = B / \mu(G)$, yet the constant function $f \equiv 1$ gives $\|\widehat{f\,d\mu}\|_{L^4(\nu)}^4 = 64 > 16 = B \|f\|_{L^2(\mu)}^4$.
- **Repair (`rem2_10_repair_zero`, `rem2_10_repair`, `exists_pqBesselMeasure`)**: When $\mu = 0$, every dual measure $\nu$ is $(p, q)$-Bessel (`rem2_10_repair_zero`). When $\mu \ne 0$, replacing the bound by $\sum_{\omega \in \Omega} c_\omega \le B / \mu(G)^{q / p'}$ (where $p'$ is the Hölder conjugate of $p$) yields the sharp $(p, q)$-Bessel estimate (`rem2_10_repair`), and establishes universal existence (`exists_pqBesselMeasure`).

---

### 2. Converse for Purely Atomic Frame Measures in Remark 2.12 (`rem2.12`, `main.tex:242-254`)

- **Compiled statement (`main.tex:247-254`)**: Claims that if a purely atomic measure $\nu = \sum_{\omega \in \Omega} c_\omega \delta_\omega$ ($c_\omega > 0$) is a $(p, q)$-frame measure for $\mu$, then $\Lambda = \{ c_\omega^{1/q} \omega : \omega \in \Omega \}$ is a $q$-frame for $L^p(\mu)$, using the character rescaling identity $\widehat{f\,d\mu}(c_\omega^{1/q}\omega)$ in place of $c_\omega |\widehat{f\,d\mu}(\omega)|^q$.
- **Discrepancy**: Scalar multiplication $c_\omega^{1/q} \omega$ is undefined on a general LCA group $\widehat{G}$ (whose operation is group composition rather than a real vector-space scaling), and even on $G = \mathbb{R}$ (where $\widehat{\mathbb{R}} \cong \mathbb{R}$) scaling the frequency $\omega$ does not match scaling the measure weight $c_\omega$: distinct frequencies can collapse onto the same point.
- **Counterexample (`Papers.arxiv_2103_14993.rem2_12_counterexample`)**: On $G = \mathbb{R}$ with $p = q = 2$, $\mu = \delta_0 + \delta_{2\pi}$, and $\nu = \delta_{e_1} + 4\delta_{e_{1/2}}$, $\nu$ is a $(2, 2)$-frame measure for $\mu$ (with bounds $A = 2, B = 8$), whereas the rescaled frequency set $\Lambda = \{1^{1/2}\cdot 1, 4^{1/2}\cdot \tfrac{1}{2}\} = \{e_1\}$ collapses to a singleton and fails to be a $2$-frame for $L^2(\mu)$ (tested on $f(0) = 1, f(2\pi) = -1$).
- **Repair (`rem2_12_converse_repaired`)**: A purely atomic $(p, q)$-frame measure $\nu = \sum_{\omega \in \Omega} c_\omega \delta_\omega$ corresponds equivalently to $(\Omega, c)$ forming a weighted $q$-frame for $L^p(\mu)$ (`IsWeightedQFrameForLpWith`), while the forward implication from unweighted $q$-frames (`IsQFrameForLpWith`) holds verbatim (`rem2_12_forward`).

---

### 3. Closure in the Support Convolution Identity (`def3.07`(i), `main.tex:355`)

- **Compiled statement (`main.tex:355`)**: States alongside Definition 3.07(i) that if $\rho = \mu \ast \lambda$, then $K_\rho = K_\mu + K_\lambda$.
- **Discrepancy**: While equality holds when at least one factor has compact support, for general non-compactly supported finite Borel measures the Minkowski sum $K_\mu + K_\lambda$ need not be closed, so only $K_{\mu \ast \lambda} = \overline{K_\mu + K_\lambda}$ holds in general.
- **Counterexample (`Papers.arxiv_2103_14993.def3_07_i_counterexample`)**: On $G = \mathbb{R}$, taking $\mu = \sum_{n \ge 0} 2^{-(n+1)} \delta_{n+1}$ and $\lambda = \sum_{k \ge 0} 2^{-(k+1)} \delta_{-(k+1) + (k+2)^{-1}}$, both $\mu$ and $\lambda$ are Borel probability measures with closed supports $\mathbb{N}+1$ and $\{-(k+1)+(k+2)^{-1}\}$, and $(n+1) + (-(n+1)+(n+2)^{-1}) = (n+2)^{-1} \to 0$, so $0 \in K_{\mu \ast \lambda}$ while $0 \notin K_\mu + K_\lambda$.
- **Repair (`support_conv_eq_closure`)**: Proves $(\mu \ast \lambda).\mathrm{support} = \overline{\mu.\mathrm{support} + \lambda.\mathrm{support}}$ for finite Borel measures on a second-countable topological abelian group.

---

### 4. Typographical Index in Packing-Pair Disjointness (`thm3.15`(i), `main.tex:515-516`)

- **Compiled statement (`main.tex:515-516`)**: Quotes Proposition/Theorem 3.15(i) (citing Fu–Lai [12]) as: for $x, y \in K_\lambda$ with $x \ne y$, $(K_\mu + x) \cap (K_\lambda + y) = \emptyset$.
- **Discrepancy**: Writing $K_\lambda + y$ in the second factor instead of $K_\mu + y$ is a typographical swap of $\lambda$ for $\mu$: even when $K_\mu$ and $K_\lambda$ form a packing pair, $K_\mu + x$ and $K_\lambda + y$ generally intersect whenever $x \in K_\lambda$, $y \in K_\lambda$, and $x - y \in K_\lambda - K_\mu$.
- **Counterexample (`Papers.arxiv_2103_14993.thm3_15_i_counterexample`)**: On $G = \mathbb{R} \times \mathbb{R}$ with $\mu = \delta_0 \times \mathrm{Leb}|_{[0,1]}$ and $\lambda = \mathrm{Leb}|_{[0,1]} \times \delta_0$, $(\mu, \lambda)$ is an atomless packing pair of probability measures with $K_\mu = \{0\} \times [0,1]$ and $K_\lambda = [0,1] \times \{0\}$; taking $x = (1/2, 0) \in K_\lambda$ and $y = (0, 0) \in K_\lambda$ gives $x \ne y$ and $(1/2, 0) \in (K_\mu + x) \cap (K_\lambda + y)$.
- **Repair (`thm3_15_i_repaired`)**: Proves the intended disjointness $(K_\mu + x) \cap (K_\mu + y) = \emptyset$ for distinct $x, y \in K_\lambda$, and uses it to complete parts (ii)–(iv) (`thm3_15_ii`, `thm3_15_iii`, `thm3_15_iv`) and Theorem 3.17 (`thm3_17`).

---

### 5. Codomain Space in the Operator Perturbation Lemma (`pro4.1`, `main.tex:556-560`)

- **Compiled statement (`main.tex:556-560`)**: States Proposition 4.1 (citing Casazza–Christensen [01]) for Banach spaces $X, Y$ and a linear operator $U : X \to Y$ satisfying $\|x - U x\| \le C \|x\| + D \|U x\|$ with $C, D \in [0, 1)$, concluding $U$ is invertible.
- **Discrepancy**: The difference $x - U x$ is only well-typed when $X = Y$ (or $X$ is identified with a subspace of $Y$, in which case $U$ need not be surjective onto $Y$).
- **Counterexample (`Papers.arxiv_2103_14993.pro4_1_counterexample`)**: Taking the isometric embedding $\iota : \mathbb{R} \to \mathbb{R} \times \mathbb{R}$, $x \mapsto (x, 0)$, and $U = \iota$, we have $\|\iota x - U x\| = 0 \le 0\|x\| + 0\|U x\|$, yet $U$ is neither surjective nor invertible.
- **Repair (`pro4_1_repaired`, `pro4_1_repaired_linearMap`)**: Restricting to $U : X \toL[𝕜] X$ on a single Banach space $X$ over $\mathbb{R}$ or $\mathbb{C}$ (for $0 \le C, D < 1$), proves via uniform lower-bound homotopy continuation that $U$ is boundedly invertible (`IsUnit U`) and satisfies all four printed norm bounds on $U$ and $U^{-1}$ (note also the proof of `thm4.6` only invokes `pro4.1` on $L^2(\mu) \to L^2(\mu)$).

---

### 6. Domain of the Integral Expression for the Synthesis Operator (`pro4.001`, `def4.3`, `cor4.4`, `main.tex:564-598`)

- **Compiled statement (`main.tex:564-598`)**: Claims in `pro4.001` that if $\nu$ is a $(p, q)$-Bessel measure for a finite Borel measure $\mu$, then for every $\varphi \in L^{q'}(\nu)$, the pointwise integral $\widecheck{\varphi\,d\nu}(x) = \int_{\widehat{G}} \varphi(\gamma)\langle x, \gamma \rangle \, d\nu(\gamma)$ is well-defined and agrees with $U_{\mu, \nu}^*(\varphi) \in L^{p'}(\mu)$, and defines the synthesis operator $T_{\mu,\nu}$ (`def4.3`) by that integral formula, concluding $U_{\mu,\nu}^* = T_{\mu,\nu}$ (`cor4.4`).
- **Discrepancy**: In general $\nu$ may be infinite (even $\sigma$-finite countable), in which case $\varphi \in L^{q'}(\nu)$ need not belong to $L^1(\nu)$ ($q' > 1$), so the pointwise Bochner integral defining $\widecheck{\varphi\,d\nu}(x)$ can diverge everywhere on $G$ (evaluating to $0$ under totalized Bochner integration) while the continuous adjoint $U_{\mu,\nu}^*(\varphi) \in L^{p'}(\mu)$ is nonzero.
- **Counterexample (`Papers.arxiv_2103_14993.pro4_001_counterexample`)**: On $G = \mathbb{R}/\mathbb{Z}$ (`AddCircle 1`) with Haar measure $\mu$ and dual counting measure $\nu = \sum_{n \in \mathbb{Z}} \delta_{e_n}$ ($p = q = 2$, $A = B = 1$ by Parseval), $\varphi(e_n) = (|n| + 1)^{-1}$ lies in $\ell^2(\mathbb{Z}) \setminus \ell^1(\mathbb{Z})$; hence $\gamma \mapsto \varphi(\gamma)\langle x, \gamma \rangle$ is non-integrable at every $x \in \mathbb{R}/\mathbb{Z}$ while the adjoint synthesis operator sends $\varphi$ to a nonzero element of $L^2(\mu)$.
- **Repair (`synthesisOp`, `cor4_4`, `cor4_4_general`, `pro4_001_repaired`, `pro4_001_repaired_of_isFiniteMeasure`)**: `synthesisOp` (`def4.3`) is defined via `Lp.dualEquiv` as the continuous adjoint transpose of `analysisOp` on all of $L^{q'}(\nu)$ for any $\sigma$-finite $(p, q)$-Bessel measure $\nu$ (giving `cor4_4_general` and `cor4_4` directly by duality), while `pro4_001_repaired` proves via Fubini's theorem that `synthesisOp φ =ᵐ[μ] inverseFourierTransform ν φ` for every $\varphi \in L^1(\nu) \cap L^{q'}(\nu)$, and on all of $L^{q'}(\nu)$ whenever $\nu$ is finite (`pro4_001_repaired_of_isFiniteMeasure`, since $L^{q'}(\nu) \subseteq L^1(\nu)$ on finite measure spaces).

---

### 7. Omitted $\sigma$-Finiteness, Non-Triviality, and $L^1 \cap L^2$ / `synthesisOpL2` Domain in Theorem 4.6 (`thm4.6`, `main.tex:605-642`)

- **Compiled statement (`main.tex:605-613`)**: Leaves $\sigma$-finiteness of $\nu$ and $\rho$, $\mu \ne 0$, and the domain restriction on $\widecheck{S(\varphi)\, d\nu}$ and $\widecheck{\varphi\, d\rho}$ unstated in Theorem 4.6.
- **Discrepancy**:
  1. Without $\mu \ne 0$, $L^2(\nu)$ can be trivial so $\|S^{-1}\|^{-1} = 0$ makes the smallness condition ill-posed.
  2. Without $\sigma$-finiteness of $\rho$, an infinite point-mass atom is invisible to $L^2(\rho)$ while destroying the frame bound for $\widehat{1\, d\mu}$ (even when every $\varphi \in L^2(\rho)$ is integrable).
  3. For non-finite $\sigma$-finite dual measures $\nu$ and $\rho$ (the generic infinite-dimensional $L^2(\mu)$ setting), `pro4_001_counterexample` shows that $\widecheck{\psi\, d\nu}$ need not be pointwise integrable on $L^2(\nu) \setminus L^1(\nu)$, so the $\nu$-side of `(4.1)` must use the adjoint synthesis operator `synthesisOpL2` on $L^2(\nu)$ and the $\rho$-side must be tested on the dense subspace $L^1(\rho) \cap L^2(\rho)$.
  4. Note also that strengthening `[SigmaFinite ν]` to `[IsFiniteMeasure ν]` alongside `[IsFiniteMeasure μ]` and `IsFrameMeasureWith A B μ ν` forces $\dim_{\mathbb{C}} L^2(\mu) \le \mu(G)\nu(\widehat{G})/A < \infty$ by Bessel's inequality, restricting any `[IsFiniteMeasure ν]` corollary strictly to finite-dimensional $L^2(\mu)$ spaces.
- **Counterexample (`Papers.arxiv_2103_14993.thm4_6_counterexample`)**: On $G = \mathbb{Z}/2\mathbb{Z}$ with $\mu = \delta_0$, $\nu = \delta_1$, and $\rho = \infty \cdot \delta_1 + \delta_{\chi_1}$, $\mu$ and $\nu$ are finite, $\nu$ is a $(1,1)$-frame measure for $\mu$, $\rho$ is not $\sigma$-finite (`¬ SigmaFinite ρ`, `¬ IsFiniteMeasureOnCompacts ρ`, `¬ IsFiniteMeasure ρ`), every $\varphi \in L^2(\rho)$ vanishes at $1$ and lies in $L^1(\rho) \cap L^2(\rho)$, and the isometric isomorphism $S : L^2(\rho) \simeq L^2(\nu)$ mapping $\varphi \mapsto \varphi(\chi_1) 1_{\{1\}}$ satisfies `(4.1)` with $C = D = M = 0$ for both `inverseFourierTransform ν` and `synthesisOpL2`, yet $\widehat{1\,d\mu} \notin L^2(\rho)$ so $\rho$ is not a frame measure for $\mu$.
- **Repair (`thm4_6_repaired`, `thm4_6_repaired_of_isFiniteMeasure`, `thm4_6_infinite_dim_nonvacuous`)**: `thm4_6_repaired` proves Theorem 4.6 at full `[SigmaFinite ν] [SigmaFinite ρ]` generality (with `μ ≠ 0`) for arbitrary infinite-dimensional $L^2(\mu)$ spaces by pairing `synthesisOpL2` on $L^2(\nu)$ with the unique bounded linear extension (`ContinuousLinearMap.extend`) of $\varphi \mapsto \widecheck{\varphi\, d\rho}$ from the dense subspace $L^1(\rho) \cap L^2(\rho)$ to $L^2(\rho)$ (its adjoint is identified with $\widehat{f\, d\mu}$ via Fubini on $\sigma$-finite spanning sets). `thm4_6_repaired_of_isFiniteMeasure` gives the finite-measure specialization (`[IsFiniteMeasure ν] [IsFiniteMeasure ρ]`) where `dim_ℂ L^2(μ) < ∞`, and `thm4_6_infinite_dim_nonvacuous` witnesses `thm4_6_repaired` on `AddCircle 1` with infinite-dimensional $L^2(\mu)$ and non-finite $\sigma$-finite $\nu, \rho$.

---

### 8. Exponent Typo (`√A` vs `A^{1/q}`) in Theorem 4.7 (`thm4.7`, `main.tex:644-652`)

- **Compiled statement (`main.tex:647`)**: States the smallness hypothesis of Theorem 4.7 as $\max\bigl\{C + \frac{M}{\sqrt{A} \|S^{-1}\|^{-1}}, D\bigr\} < 1$, whereas the formula for the perturbed lower frame bound (`main.tex:651`) and the proof (`main.tex:668-671`) use $A^{1/q}$ in place of $\sqrt{A} = A^{1/2}$ (and omit `μ ≠ 0` and integrability / finiteness ensuring $\widehat{f\,d\lambda} \in L^q(\nu)$).
- **Discrepancy**: When $A > 1$ and $q > 2$, we have $\sqrt{A} > A^{1/q}$, so the printed $\sqrt{A}$ smallness hypothesis can hold while the $A^{1/q}$ term in the lower bound exceeds $1$ (rendering the inner factor negative) and $\nu$ fails to be a $(p, q)$-frame measure for $\lambda$.
- **Counterexample (`Papers.arxiv_2103_14993.thm4_7_counterexample`)**: On $G = \mathbb{Z}/4\mathbb{Z}$ with $p = 2, q = 3$, $\mu = \delta_0 + \delta_1$, $\lambda = 64^{-1}(\delta_0 + \delta_2)$, and $\nu = 32(\delta_1 + \delta_{\chi_2})$, $\nu$ is a $(2, 3)$-frame measure for $\mu$ with bounds $A = 64, B = 128$, and an isometric isomorphism $S : L^2(\lambda) \simeq L^2(\mu)$ satisfies $(4.2)$ with $C = D = 0, M = 6$. The printed condition $6 / (\sqrt{64} \cdot 1) = 3/4 < 1$ holds, whereas $A^{1/3} = 4$ gives $1 - 6/4 = -1/2 < 0$ (lower bound formula $-8 < 0$) and $\nu$ fails to be a $(2, 3)$-frame measure for $\lambda$ (the function $f(0) = 1, f(2) = -1$ has nonzero norm in $L^2(\lambda)$ and vanishing Fourier transform on $\lambda$).
- **Repair (`thm4_7_repaired`, `thm4_7_repaired_of_isFiniteMeasure`)**: Replaces $\sqrt{A}$ with $A^{1/q}$ in the smallness condition, assumes `μ ≠ 0` (together with `MemLp (fourierTransform lam (⇑f))` or `[IsFiniteMeasure ν]` on a $\sigma$-compact metrizable LCA group), and proves the exact $(p, q)$-frame bounds of Theorem 4.7, yielding Corollary 4.8 (`cor4_8`, `cor4_8_of_isFiniteMeasure`) and Theorem 4.9 (`thm4_9`, `thm4_9_with_memLp`, `thm4_9_of_isFiniteMeasure`) downstream.

---

### Routine Tacit Standing Assumptions and Domain Notes

Where the informal paper relies on standard standing conventions in abstract harmonic analysis (listed in the introduction, `main.tex:135-161`, or used implicitly in Section 3–4 proofs), the Lean signatures make them explicit as typeclasses or hypotheses without elevating them to errors:
- `μ ≠ 0` and Borel regularity (`μ.Regular`) in Proposition 3.1 (`pro3.1`, `exists_bound_of_isCompact_of_isPQBesselMeasureWith`, `sigmaFinite_of_isPQBesselMeasureWith`) and Proposition 3.2 (`pro3.2`, `isPQBesselMeasureWith_of_isFiniteMeasure`), since `μ = 0` or a non-regular measure on a non-compact dual fails the neighborhood-covering step.
- `ρ ≠ 0` in Theorem 2.6 (`thm3.6`, `isPQFrameMeasureWith_mconv`, `isPQFrameMeasure_mconv`), since convolving with the zero measure `ρ = 0` yields `ν ∗ₘ ρ = 0` and scaled frame bounds `A * ρ(Ĝ) = B * ρ(Ĝ) = 0`, which cannot be a `(p, q)`-frame measure when `μ ≠ 0`.
- In Example 2.9 (`exam2.9`, `main.tex:213-226`), the paper's verbatim assumption $\varphi \in L^1(\widehat{G})$ together with $0 < A \le \varphi \le B$ a.e. mathematically forces $\lambda_{\widehat{G}}(\widehat{G}) < \infty$ (i.e., compact $\widehat{G}$ / discrete $G$, non-vacuous on discrete countable LCA groups such as $\mathbb{Z}^d$ and $\mathbb{Z}_n$). `isFrameMeasureWith_restrict_haar_withDensity` formalizes the paper's verbatim $L^1(\widehat{G})$ statement, while `isFrameMeasureWith_restrict_haar_withDensity_of_aemeasurable` weakens $\varphi \in L^1(\widehat{G})$ to `AEMeasurable φ` so the construction applies on non-compact dual groups such as $\mathbb{R}^d$ and $\mathbb{T}^d$.
- In Example 2.81 (`exam2.81`, `main.tex:208-212`), `isPQBesselMeasureOnL1InterLpWith_plancherelMeasure` restricts Hausdorff–Young to $L^1(G) \cap L^p(G)$ so the Bochner integral defining $\widehat{f\, d\lambda_G}$ is well-defined for infinite Haar measure $\lambda_G$.
- Connectedness of $\widehat{G}$ or `SecondCountableTopology`/`SigmaCompactSpace` metrizable LCA assumptions where $\sigma$-finiteness is deduced or Radon–Nikodym/Plancherel/Haar/Lusin–Souslin machinery is invoked (`pro3.1`, `thm3.11`, `lem3.13`, `thm3.14`, `thm3.15`, `thm3.17`, `pro4.001`, `cor4.5`, `thm4.6`, `thm4.7`, `cor4.8`, `thm4.9`).
- Measurability and Borel-space instances on $G$ and $\widehat{G} = \mathrm{PontryaginDual}(\mathrm{Multiplicative}\,G)$, and `1 < p, q` encoded via `[Fact (1 ≤ ENNReal.ofReal p)]` for `Lp` spaces.
