# Lower Bound Estimates of the Order of Meromorphic Solutions to Non-Homogeneous Linear Differential-Difference Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Rachid Bellaama and Benharrat Belaïdi, *Lower Bound Estimates of the Order of Meromorphic Solutions to Non-Homogeneous Linear Differential-Difference Equations* (`arXiv:2106.00101v1`, `main.tex`).

## Formalization Notes

All references below are to the compiled text of `main.tex` (`arXiv:2106.00101v1`).

### 1. Lemma 2.6: Denominator in the Lower-Type Maximum-Modulus Radial Limit (`main.tex`, line 378)

- **Printed statement**: Lemma `2.6` (`main.tex`, lines 371–383, citing Wu and Zheng [23]) states that for an entire function $f$ with $0 < \mu(f) < \infty$ and $\varepsilon > 0$, there exists a subset $E_5 \subset (1, +\infty)$ of infinite logarithmic measure such that for all $r \in E_5$, $M(r, f) < \exp((\underline{\tau}_M(f) + \varepsilon) r^{\mu(f)})$ and
  $$\underline{\tau}_M(f) = \lim_{\substack{r \to +\infty \\ r \in E_5}} \frac{\log M(r, f)}{\log r}.$$
- **Note**: Because $0 < \mu(f) < \infty$, $\log M(r, f)$ grows on the order of $r^{\mu(f)}$ rather than $\log r$ whenever $\underline{\tau}_M(f) > 0$, so $\log M(r, f) / \log r \to +\infty$ along any unbounded sequence $r \to +\infty$. The denominator in the limit should be $r^{\mu(f)}$.
- **Formalized counterexample**: `Papers.arxiv_2106_00101.not_lemma_2_6_unrepaired` (`Papers/arxiv_2106_00101/PrelimLemmas.lean`) instantiates $f(z) = e^z$ (`Complex.exp`), proving that $f$ is entire with $0 < \mu(f) = 1 < \infty$ and $\underline{\tau}_M(f) = 1 < \infty$, yet no subset $E_5 \subseteq (1, +\infty)$ of infinite logarithmic measure satisfies $\lim_{r \to +\infty,\, r \in E_5} \log M(r, f) / \log r = 1$.
- **Amended formalization**: `Papers.arxiv_2106_00101.lemma_2_6_repaired` and `Papers.arxiv_2106_00101.lemma_2_6_repaired_toReal` (`Papers/arxiv_2106_00101/PrelimLemmas.lean`) establish the radial limit with denominator $r^{\mu(f)}$ alongside the exponential bound $M(r, f) < \exp((\underline{\tau}_M(f) + \varepsilon) r^{\mu(f)})$.

### 2. Theorem D: `max`-Type vs. Summed-Type Condition for Meromorphic Coefficients (`main.tex`, lines 213–233)

- **Printed statement**: Theorem `D` (`main.tex`, lines 213–233, citing Chen and Zheng [6]) states that for meromorphic coefficients $A_{ij}$ satisfying $\delta(\infty, A_{l0}) = \delta > 0$, $\max\{\mu(A_{ab}), \rho(A_{ij}) : (i,j) \neq (a,b),(l,0)\} \le \mu(A_{l0}) < \infty$ with $\mu(A_{l0}) > 0$, and $\delta \underline{\tau}(A_{l0}) > \underline{\tau}(A_{ab})$ when $\mu(A_{l0}) = \mu(A_{ab})$, condition `(4)` requires
  $$\delta \underline{\tau}(A_{l0}) > \max\{\tau(A_{ij}) : \rho(A_{ij}) = \mu(A_{l0}),\, (i,j) \neq (a,b),(l,0)\}$$
  when $\mu(A_{l0}) = \max\{\rho(A_{ij}) : (i,j) \neq (a,b),(l,0)\}$, and concludes $\rho(f) \ge \mu(A_{l0}) + 1$ for every nonzero meromorphic solution $f$ of Eq. `(1.2)`.
- **Note**: Unlike maximum-modulus type on entire functions (Theorems `A`, `C`, and `1.1`), Nevanlinna proximity of a sum of meromorphic functions satisfies $m(r, \sum g_\nu) \le \sum m(r, g_\nu) + O(1)$ rather than a maximum bound. Consequently, bounding each individual $\tau(A_{ij})$ below $\delta \underline{\tau}(A_{l0})$—or failing to combine $\underline{\tau}(A_{ab})$ with $\sum \tau(A_{ij})$ when $\mu(A_{l0}) = \mu(A_{ab}) = \max \rho(A_{ij})$—allows the combined types to match or exceed $\delta \underline{\tau}(A_{l0})$, permitting solutions of lower order.
- **Formalized counterexample**: `Papers.arxiv_2106_00101.not_theorem_D_unrepaired` (`Papers/arxiv_2106_00101/MeromorphicDiffDiff.lean`) constructs a homogeneous system ($n = 3$, $m = 0$) with nonzero distinct shifts $c = (1, 2, 3, 4)$, indices $(a, b) = (1, 0) \neq (0, 0) = (l, 0)$, nonzero entire coefficients
  $$A_{00}(z) = -(e^z + e^{-z} + 1), \quad A_{10}(z) = 1, \quad A_{20}(z) = e^z, \quad A_{30}(z) = e^{-z},$$
  and entire solution $f(z) = e^{2\pi i z}$. Here $\delta(\infty, A_{00}) = 1 > 0$, $\mu(A_{00}) = 1$, $\underline{\tau}(A_{00}) = 2/\pi$, $\mu(A_{10}) = 0$, $\rho(A_{20}) = \rho(A_{30}) = 1$, and $\tau(A_{20}) = \tau(A_{30}) = 1/\pi < 2/\pi = \delta(\infty, A_{00}) \underline{\tau}(A_{00})$, while $\rho(f) = 1 < 2 = \mu(A_{00}) + 1$.
- **Amended formalization**: `Papers.arxiv_2106_00101.theorem_D_repaired` (`Papers/arxiv_2106_00101/MeromorphicDiffDiff.lean`) replaces the `max` in condition `(4)` with the sum $\sum_{\rho(A_{ij}) = \mu(A_{l0}),\, (i,j) \neq (a,b),(l,0)} \tau(A_{ij}) < \delta(\infty, A_{l0}) \underline{\tau}(A_{l0})$ and adds the joint hypothesis $\sum_{\rho(A_{ij}) = \mu(A_{l0}),\, (i,j) \neq (a,b),(l,0)} \tau(A_{ij}) + \underline{\tau}(A_{ab}) < \delta(\infty, A_{l0}) \underline{\tau}(A_{l0})$ when $\mu(A_{l0}) = \mu(A_{ab}) = \max \rho(A_{ij})$ (mirroring Theorem `1.2` conditions `(3)` and `(4)`).

### 3. Example 4.3, Case 2: Solution Identity in Eq. `(4.3)` (`main.tex`, lines 1495–1529)

- **Printed statement**: Case `2` of Example `4.3` (`main.tex`, lines 1495–1529) considers Eq. `(4.3)` with
  $$A_{10}(z) = e^{-\pi^3 z^3 + 3\pi^3 z^2 - 3\pi^3 z + \pi^3} + \left(3\pi^3(2z - 1) - 3z^2\pi^3 - \pi\tan(\pi z) + \frac{\pi}{\tan(\pi z)}\right) e^{-z^3},$$
  $$A_{20}(z) = 3\pi^3 z^2 + \pi\tan(\pi z) + \frac{\pi}{\tan(\pi z)}, \quad A_{01}(z) = -e^{3\pi^3 z^2 + 3\pi^3 z + \pi^3}, \quad A_{11}(z) = e^{-z^3}, \quad F(z) = \tan(\pi z),$$
  and asserts that $f(z) = e^{\pi^3 z^3}$ is a solution satisfying the Case-(ii) conditions of Theorem `1.2`.
- **Note**: Substituting $f(z) = e^{\pi^3 z^3}$ into the left-hand side of Eq. `(4.3)` cancels the polynomial terms in $A_{01}(z) f'(z) + A_{20}(z) f(z+1)$ and $A_{11}(z) f'(z-1) + A_{10}(z) f(z-1)$, leaving
  $$1 + \pi\left(\tan(\pi z) + \frac{1}{\tan(\pi z)}\right) e^{\pi^3(z+1)^3} + \pi\left(\frac{1}{\tan(\pi z)} - \tan(\pi z)\right) e^{-z^3 + \pi^3(z-1)^3}.$$
  In particular, the first summand $e^{-\pi^3(z-1)^3}$ of $A_{10}$ multiplies $f(z-1)$ to $1$ rather than $F(z) = \tan(\pi z)$ (while printed $A_{10}$ already has $\lambda(1/A_{10}) = 1$ via its second summand), and the residual
  $$\pi\left(\tan(\pi z) + \frac{1}{\tan(\pi z)}\right) e^{\pi^3(z+1)^3} + \pi\left(\frac{1}{\tan(\pi z)} - \tan(\pi z)\right) e^{-z^3 + \pi^3(z-1)^3}$$
  does not vanish identically. At $z = 1/4$ (where $\tan(\pi/4) = 1$), the second residual term vanishes and the left-hand side evaluates to $1 + 2\pi e^{125\pi^3/64} \neq 1 = F(1/4)$.
- **Formalized counterexample**: `Papers.arxiv_2106_00101.not_example_4_3_case_2_unrepaired` (`Papers/arxiv_2106_00101/NonhomogMeroExamples.lean`) proves `¬ IsMeroDiffDiffSolution 2 1 example43Case2UnrepairedCoeff example43Shifts example43RHS12 example43Case2Sol` via continuity of the residual around $z = 1/4$.
- **Amended formalization**: `Papers.arxiv_2106_00101.example_4_3_case_2_repaired` (`Papers/arxiv_2106_00101/NonhomogMeroExamples.lean`) replaces the coefficients (`example43Case2RepairedCoeff`) by
  $$A_{10}(z) = \tan(\pi z) e^{-\pi^3(z-1)^3} - 3\pi^3(z-1)^2 e^{-z^3}, \quad A_{20}(z) = 3\pi^3 z^2 e^{-3\pi^3 z^2 - 3\pi^3 z - \pi^3}, \quad A_{01}(z) = -1,$$
  preserving $f(z) = e^{\pi^3 z^3}$, $F(z) = \tan(\pi z)$, $A_{11}(z) = e^{-z^3}$, and all Case-(ii) conditions ($\mu(A_{10}) = \mu(A_{11}) = 3$, $\lambda(1/A_{10}) = 1 < 3$, $\rho(A_{20}) = 2$, $\rho(F) = 1$, and $\underline{\tau}(A_{11}) = 1/\pi < \pi^2 - 1/\pi \le \underline{\tau}(A_{10})$).

## Source & Attribution

- **Title**: *Lower Bound Estimates of the Order of Meromorphic Solutions to Non-Homogeneous Linear Differential-Difference Equations*
- **Author(s)**: Rachid Bellaama, Benharrat Belaïdi
- **Copyright**: Copyright © 2021 Rachid Bellaama, Benharrat Belaïdi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.00101 (`arXiv:2106.00101v1`); arXiv math.CV (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All 10 preliminary lemmas (`2.1`–`2.10`), all 6 theorems (`A`, `B`, `C`, `D`, `1.1`, `1.2`), and all 4 worked examples (`4.1`–`4.4`, 14 cases in total) from `main.tex` (`arXiv:2106.00101v1`) are formalized in `namespace Papers.arxiv_2106_00101` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

Three compiled statements in `arXiv:2106.00101v1` require correction or repair under the paper's assumptions; each is accompanied in Lean by a compiling counterexample disproving the printed statement and a proved repair (see `## Formalization Notes` for details):

- **Lemma 2.6** (`PrelimLemmas.lean`): the printed radial-limit denominator `\log r` is replaced by `r^{\mu(f)}` (`lemma_2_6_repaired`, `lemma_2_6_repaired_toReal`), with `Complex.exp` disproving the printed denominator (`not_lemma_2_6_unrepaired`).
- **Theorem D** (`MeromorphicDiffDiff.lean`): the printed `max`-type condition `(4)` is replaced by the summed-type condition matching Theorems `B` and `1.2`, plus the joint `(\underline{\tau}(A_{ab}) + \sum \tau(A_{ij}))` condition when `\mu(A_{l0}) = \mu(A_{ab}) = \max \rho(A_{ij})` (`theorem_D_repaired`), with an explicit non-zero entire system and periodic exponential solution disproving the printed `max`-type condition (`not_theorem_D_unrepaired`).
- **Example 4.3, Case 2** (`NonhomogMeroExamples.lean`): the printed coefficients fail Eq. `(4.3)` for `f(z) = \exp(\pi^3 z^3)` and `F(z) = \tan(\pi z)` (`not_example_4_3_case_2_unrepaired`); a repaired coefficient matrix `example43Case2RepairedCoeff` preserves `f`, `F`, `A_{11}`, and all Case-(ii) growth invariants (`example_4_3_case_2_repaired`).

## Module Map

### Paper Modules (`Papers/arxiv_2106_00101/`)

| Module | Contents | Source (`main.tex`) |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2106_00101/Defs.lean) | `linDiffDiffEval`, `IsMeroDiffDiffSolution`, `linDiffEval`, `IsMeroDiffSolution`, Eq. `(1.1)`–`(1.3)`, identity `(3.1)` | Eqs. `(1.1)`–`(1.3)`, `(3.1)`–`(3.2)` |
| [PrelimLemmas.lean](Papers/arxiv_2106_00101/PrelimLemmas.lean) | `lemma_2_1`–`lemma_2_10`, `lemma_2_6_repaired`, `not_lemma_2_6_unrepaired` | Lemmas `2.1`–`2.10` |
| [EntireDiffDiff.lean](Papers/arxiv_2106_00101/EntireDiffDiff.lean) | `theorem_1_1_nonhomogeneous`, `theorem_1_1_homogeneous`, `theorem_1_1`, `theorem_C` | Theorem `C`, Theorem `1.1`, Section `3` |
| [MeromorphicDiffDiff.lean](Papers/arxiv_2106_00101/MeromorphicDiffDiff.lean) | `theorem_1_2_general`, `theorem_1_2`, `theorem_1_2_nonhomogeneous`, `theorem_1_2_homogeneous`, `theorem_D_repaired`, `not_theorem_D_unrepaired` | Theorem `D`, Theorem `1.2`, Section `3` |
| [DifferenceEquations.lean](Papers/arxiv_2106_00101/DifferenceEquations.lean) | `theorem_A_nonhomogeneous`, `theorem_A_homogeneous`, `theorem_A`, `theorem_B_general`, `theorem_B_nonhomogeneous`, `theorem_B_homogeneous`, `theorem_B` | Theorems `A` and `B` |
| [EntireExamples.lean](Papers/arxiv_2106_00101/EntireExamples.lean) | `example_4_1_case_1`–`example_4_1_case_4`, `example_4_2_case_1`–`example_4_2_case_3` | Examples `4.1` and `4.2` |
| [NonhomogMeroExamples.lean](Papers/arxiv_2106_00101/NonhomogMeroExamples.lean) | `example_4_3_case_1`, `not_example_4_3_case_2_unrepaired`, `example_4_3_case_2_repaired`, `example_4_3_case_3`, `example_4_3_case_4` | Example `4.3` |
| [HomogMeroExamples.lean](Papers/arxiv_2106_00101/HomogMeroExamples.lean) | `example_4_4_case_1`–`example_4_4_case_3` | Example `4.4` |

### Reusable Nevanlinna Growth Infrastructure (`PaperLib/Analysis/Nevanlinna/`)

- [`PaperLib/Analysis/Nevanlinna/Defs.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Nevanlinna/Defs.lean): `Complex.maxMod`, `maxModOrder`, `maxModLowerOrder`, `maxModType`, `maxModLowerType`, `ValueDistribution.lowerOrder`, `nevanlinnaType`, `lowerType`, `nevanlinnaDeficiency`, `poleConvergenceExponent`, `zeroConvergenceExponent`, stability laws, logarithmic-measure lemmas, and exponential characteristic benchmarks.
- [`PaperLib/Analysis/Nevanlinna/LowerOrderSet.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Nevanlinna/LowerOrderSet.lean): harmonic-block infinite-logarithmic-measure radial sets for entire maximum modulus and meromorphic characteristic lower order and lower type, plus exponential sharpness (`\log r` vs `r^{\mu(f)}`).
- [`PaperLib/Analysis/Nevanlinna/DyadicMarkov.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Nevanlinna/DyadicMarkov.lean): truncated Cauchy radial sums, dyadic Markov exclusion, and codiscrete null avoidance.
- [`PaperLib/Analysis/Nevanlinna/PointwiseModulus.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Nevanlinna/PointwiseModulus.lean): Poisson–Jensen pointwise modulus sandwich outside a set of finite linear and finite logarithmic measure.
- [`PaperLib/Analysis/Nevanlinna/GundersenBound.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Nevanlinna/GundersenBound.lean): Gundersen higher logarithmic derivative bound outside a radial set of finite logarithmic measure.
- [`PaperLib/Analysis/Nevanlinna/ChiangFengBound.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Nevanlinna/ChiangFengBound.lean): Chiang–Feng pointwise shift-quotient sandwich outside a radial set of finite logarithmic measure.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2106_00101
lake exe axioms --module Papers.arxiv_2106_00101
```
