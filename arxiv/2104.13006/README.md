# On the Exponent of Convergence of Engel Series (`arXiv:2104.13006v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lei Shang and Min Wu, *On the exponent of convergence of Engel series*
(`arXiv:2104.13006v1`).

## Formalization Notes

Reference: Lei Shang and Min Wu, *On the exponent of convergence of Engel series*,
`main.tex` (`arXiv:2104.13006v1`).

### 1. Lower-Bound Hypothesis on $\varphi(n)$ in Section 2, Lemma 2.5

- **Source location**: `main.tex`, Section 2, Lemma 2.5 (lines 231–240), citing Fang and Wu
  (*Nonlinearity* 31 (2018), Theorem 4.4 & Lemma 4.5).
- **Note**: Lemma 2.5 states that for any function $\varphi: \mathbb{N} \to
  \mathbb{R}^{+}$ and integer $N \ge 1$,
  $$\dim_{\mathrm{H}}\{x \in (0, 1) : d_n(x) \ge \varphi(n),\, \forall n \ge N\} = \frac{1}{B},$$
  where $\log B := \limsup_{n \to \infty} \frac{\log \log \varphi(n)}{n}$, without requiring
  $\varphi(n)$ to be bounded away from $1$ from below (an assumption present in Fang and Wu's
  Theorem 4.4 and satisfied in Section 4, Theorem 4.4 where
  $\varphi(n) = e^{(1 - \varepsilon)\phi(n)} \to \infty$).
  - When $0 < \varphi(n) \le 1$, $\log \varphi(n) \le 0$ so $\log \log \varphi(n)$ is not defined
    as a real logarithm.
  - Even when $\varphi(n) > 1$ for all $n$ so $\log \varphi(n) > 0$ everywhere, $\varphi(n)$ can
    approach $1$ rapidly enough that $B < 1$, yielding $1 / B > 1$, which cannot be the Hausdorff
    dimension of a subset of $(0, 1)$. Because every irrational $x \in (0, 1)$ satisfies
    $d_n(x) \ge 2$ for all $n \ge 1$, any function with $\varphi(n) \le 2$ for all $n \ge N$ gives
    $\{x \in (0, 1) : d_n(x) \ge \varphi(n),\, \forall n \ge N\} = (0, 1) \setminus \mathbb{Q}$,
    which has Hausdorff dimension $1 = (\max(1, B))^{-1} \ne 1 / B$.
- **Lean counterexample (`Papers/arxiv_2104_13006/FastGrowthDimension.lean`)**:
  - `Papers.arxiv_2104_13006.engelFastGrowthCounterexample`: $\varphi(n) = \exp(\exp(-n))$, which
    satisfies $1 < \varphi(n)$ and $0 < \log \varphi(n) = e^{-n}$ for every $n \in \mathbb{N}$
    (`Papers.arxiv_2104_13006.one_lt_engelFastGrowthCounterexample`), has iterated-logarithm base
    $B = e^{-1} < 1$ (`Papers.arxiv_2104_13006.engelFastGrowthBase_engelFastGrowthCounterexample`),
    and satisfies
    $\dim_{\mathrm{H}}\{x \in (0, 1) : d_n(x) \ge \varphi(n),\, \forall n \ge 1\} = 1 \ne e = B^{-1}$
    (`Papers.arxiv_2104_13006.dimH_engelFastGrowthSet_engelFastGrowthCounterexample`,
    `Papers.arxiv_2104_13006.dimH_engelFastGrowthSet_engelFastGrowthCounterexample_ne`).
- **Amended statements (`Papers/arxiv_2104_13006/FastGrowthDimension.lean`)**:
  - `Papers.arxiv_2104_13006.dimH_engelFastGrowthSet_of_one_lt`: For any
    $\varphi : \mathbb{N} \to \mathbb{R}$ with $1 < \varphi(n)$ for all $n \ge 1$ and $N \ge 1$,
    $\dim_{\mathrm{H}}\{x \in (0, 1): \forall n \ge N,\, d_n(x) \ge \varphi(n)\} =
    (\max(1, B))^{-1}$.
  - `Papers.arxiv_2104_13006.dimH_engelFastGrowthSet_of_eventually_ge` and
    `Papers.arxiv_2104_13006.dimH_engelFastGrowthSet_of_tendsto_atTop`: Whenever $\varphi(n) \ge c$
    eventually for some constant $c > 1$ (in particular, whenever $\varphi(n) \to \infty$ as
    $n \to \infty$), $B \ge 1$ and the dimension equals $B^{-1}$.

## Source & Attribution

- **Title**: On the exponent of convergence of Engel series
- **Authors**: Lei Shang, Min Wu
- **Copyright**: Copyright © 2021 Lei Shang and Min Wu
- **Source**: <https://arxiv.org/abs/2104.13006> (`arXiv:2104.13006v1`, submitted 27 April 2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/>
- **License Legal Code & Disclaimer of Warranties**:
  <https://creativecommons.org/licenses/by/4.0/legalcode> (provided without warranties; see
  Section 5 of the CC BY 4.0 legal code)
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2104_13006.lean` and
  `Papers/arxiv_2104_13006/*.lean`) and companion markdown files (`README.md`) are
  an AI-generated Lean 4 formalization adapted from the source preprint. Mathematical definitions,
  statements, and proofs were translated and formalized in Lean 4; no endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and remarks
in Sections 1–4 of `main.tex` (`arXiv:2104.13006v1`) in Lean 4 with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
axioms.

Main formalized results include:
1. **Engel series expansions, cylinders, and the strong law of large numbers (Sections 1–2)**:
   Convergence of the Engel series expansion on $(0, 1)$, characterization of irrational numbers via
   infinite non-decreasing digit sequences, the benchmark expansion
   $e - 2 = \langle 2, 3, 4, \dots \rangle$, admissible sequence and cylinder endpoint/diameter
   formulas, Erdős–Rényi–Szüsz's strong law $\lim_{n \to \infty} (\log d_n(x))/n = 1$ almost
   everywhere, and Hausdorff dimension formulas for fast-growth and window digit sets.
2. **Topological and Baire category properties (Section 3)**:
   Intermediate value property, uncountability, density in $(0, 1)$, full box-counting dimension,
   and everywhere discontinuity of $\lambda(x)$; $G_\delta$ structure of superlevel sets
   $\{x \in (0, 1) : \lambda(x) \ge \alpha\}$ ($0 < \alpha < \infty$); first Baire category of
   $\{x \in (0, 1) : \lambda(x) \le \alpha\}$ and $\{x \in (0, 1) : \lambda(x) = \alpha\}$ for
   finite $\alpha$; residuality and full packing dimension of $\{x \in (0, 1) : \lambda(x) = \infty\}$
   and $\{x \in (0, 1) : \lambda(x) \ge \alpha\}$.
3. **Multifractal analysis (Section 4)**:
   Hausdorff dimension formulas for $\{x \in (0, 1) : \lambda(x) = \alpha\}$ and
   $\{x \in (0, 1) : \lambda(x) \ge \alpha\}$ ($\max(0, 1 - \alpha)$ for $\alpha \le 1$, $0$ for
   $\alpha > 1$), for lower and exact polynomial growth sets $\{x \in (0, 1) : D(x) = \alpha\}$ and
   $\{x \in (0, 1) : D(x) \le \alpha\}$ ($0$ for $\alpha < 1$, $(\alpha - 1)/\alpha$ for
   $1 \le \alpha \le \infty$), and for general growth level sets
   $\Lambda_\phi = \{x \in (0, 1) : \liminf_{n \to \infty} (\log d_n(x))/\phi(n) = 1\}$ across
   sub-logarithmic, logarithmic, and super-logarithmic regimes, together with the exact-limit
   formula $(1 + \xi)^{-1}$ and strict separation $A < 1 + \xi$.

One minor lower-bound omission in the statement of Section 2, Lemma 2.5 is documented with an
explicit Lean counterexample and sharp amended theorems in `## Formalization Notes`.

## Module Structure & Source Correspondence

Top-level umbrella module: [`Papers/arxiv_2104_13006.lean`](Papers/arxiv_2104_13006/).

| Module | Source correspondence (`main.tex`, `arXiv:2104.13006v1`) | Key Lean declarations (`Papers.arxiv_2104_13006.*`) |
|:--- |:--- |:--- |
| [`SequenceExponent.lean`](Papers/arxiv_2104_13006/SequenceExponent.lean) | Sec. 1, Eq. (1) (lines 80–90); Sec. 3 (lines 341–348); Sec. 4, Eq. (9) (lines 601–605) | `seqConvExp`, `seqConvExp_eq_limsup_log_div_log`, `seqConvExp_eq_limsup_ennreal_log_div`, `engelBoundedTuples`, `card_engelBoundedTuples` |
| [`Cylinders.lean`](Papers/arxiv_2104_13006/Cylinders.lean) | Sec. 1, Eq. (2) & `[ERS58, p. 7]` (lines 105–118); Sec. 2, Defs. 2.1, 2.3 & Props. 2.2, 2.4 (lines 168–224) | `engelMap`, `engelDigit`, `engelEvalInf`, `hasSum_engelSeriesTerm`, `irrational_iff_not_hasFiniteEngelExpansion`, `isEngelAdmissibleFin_iff`, `isEngelAdmissibleInf_iff`, `engelCylinder_eq_Ico`, `diam_engelCylinder`, `exp_one_sub_two_eq_engelEvalInf` |
| [`Exponent.lean`](Papers/arxiv_2104_13006/Exponent.lean) | Sec. 1, Eq. (4) (lines 129–133, 150); Sec. 4 (lines 546–548, 573–582, 815–837) | `engelConvExp`, `engelConvExp_of_not_irrational`, `engelConvExp_eq_limsup_of_irrational`, `engelLowerGrowth`, `engelConvExp_eq_inv_engelLowerGrowth_of_irrational`, `engelPhiLevelSet`, `engelPhiExpBase`, `engelConvExp_exp_one_sub_two` |
| [`StrongLaw.lean`](Papers/arxiv_2104_13006/StrongLaw.lean) | Sec. 1, Eq. (3) (`[ERS58, Theorem 3]`, lines 118–122) | `volume_not_tendsto_log_engelDigit_div`, `ae_tendsto_log_engelDigit_div`, `volume_tendsto_log_engelDigit_div` |
| [`FastGrowthDimension.lean`](Papers/arxiv_2104_13006/FastGrowthDimension.lean) | Sec. 2, Lemma 2.5 (lines 231–240) | `engelFastGrowthSet`, `engelFastGrowthBase`, `dimH_engelFastGrowthSet_of_one_lt`, `dimH_engelFastGrowthSet_of_eventually_ge`, `dimH_engelFastGrowthSet_of_tendsto_atTop`, `engelFastGrowthCounterexample`, `dimH_engelFastGrowthSet_engelFastGrowthCounterexample_ne` |
| [`WindowDimension.lean`](Papers/arxiv_2104_13006/WindowDimension.lean) | Sec. 2, Lemma 2.6 (lines 255–268) | `engelWindowSet`, `engelWindowEta`, `dimH_engelWindowSet` |
| [`Topological.lean`](Papers/arxiv_2104_13006/Topological.lean) | Sec. 3, Lemma 3.1, Thm. 3.2, Cors. 3.3–3.4, Thm. 3.5, Rem. 3.6, Cor. 3.7, Lemma 3.8 (lines 288–497) | `exists_irrational_engelConvExp_eq`, `uncountable_and_dense_engelLevelSet`, `boxDim_engelLevelSet`, `not_continuousAt_engelConvExp_subtype`, `isGδ_engelSuperlevelSet`, `isMeagre_engelSublevelSet_and_residual_top`, `isMeagre_engelLevelSet`, `residual_engelSuperlevelSet`, `packingDim_engelSuperlevelSet` |
| [`PolynomialGrowth.lean`](Papers/arxiv_2104_13006/PolynomialGrowth.lean) | Sec. 4, Lemma 4.3 (Eqs. (7)–(8), lines 588–682) & Thm. 4.2 upper bound (lines 700–768); Secs. 1, 3, 4 measure remarks | `dimH_engelLowerGrowth_le_of_lt_one`, `dimH_engelLowerGrowth_Icc_le`, `dimH_engelLowerGrowth_le_upper`, `ae_engelConvExp_eq_zero`, `volume_engelLevelSet_zero`, `volume_engelLevelSet_of_pos`, `dimH_engelSublevelSet` |
| [`PhiRegularization.lean`](Papers/arxiv_2104_13006/PhiRegularization.lean) | Sec. 4, Thm. 4.4 lower bound (lines 886–973) & Remark 4.5 (lines 840–850) | `inv_engelPhiExpBase_le_dimH_engelPhiLevelSet`, `engelExactPhiSet`, `engelPhiXi`, `dimH_engelExactPhiSet`, `exists_engelPhiExpBase_lt_one_add_engelPhiXi` |
| [`MultifractalSpectrum.lean`](Papers/arxiv_2104_13006/MultifractalSpectrum.lean) | Sec. 4, Thms. 4.1, 4.2, 4.4, Eq. (6), and sub-/logarithmic $\Lambda_\phi$ (lines 525–583, 814–878) | `dimH_engelExactGrowthSet`, `dimH_engelLowerGrowth_eq_and_le`, `dimH_engelLevelSet_and_superlevelSet`, `dimH_engelPhiLevelSet_of_tendsto_div_log_zero`, `dimH_engelPhiLevelSet_of_tendsto_div_log_pos`, `dimH_engelPhiLevelSet` |
