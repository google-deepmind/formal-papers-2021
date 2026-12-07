# Cameron--Storvick Theorem Associated with Gaussian Paths on Function Space

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jae Gil Choi, *Cameron--Storvick theorem associated with Gaussian paths
on function space* (`arXiv:2104.06542v2`, `main.tex`).

## Source & Attribution

- **Title**: *Cameron-Storvick theorem associated with Gaussian paths on function space*
- **Author(s)**: Jae Gil Choi
- **Copyright**: Copyright © 2021 Jae Gil Choi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.06542 (`arXiv:2104.06542v2`, 2021-04-13); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate constructions, theorems, corollaries, remarks, and monomial
evaluations of `arXiv:2104.06542v2` (`main.tex`, Sections 1–5,
lines 1–1353) are formalized and proved in Lean 4 **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s or custom axioms.

Two statements in the preprint require an additional sharp hypothesis that was omitted in the
original wording (for Theorem 3.3, integrability of the translated or exponentially weighted
integrand; for the `(1) & (2) ⇒ (3)` direction of Theorem 4.3 and Corollaries 4.4 and 4.6,
$(\theta \odot k_2, a)_{C'_{a,b}} \ne 0$). Both discrepancies are repaired in the formalized
theorems and accompanied by compiling counterexamples in [Formalization Notes](#formalization-notes).

## Module Architecture

Umbrella entry point: `Papers.arxiv_2104_06542` (namespace `Papers.arxiv_2104_06542`).

| Module | Paper Coverage | Main Contents |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2104_06542/Defs.lean) | Section 1 (Eq. (1.1)) | Standing `GBMPParams`, continuous path space `C_{a,b}[0, T]`, probability measure `gbmpMeasure` & completion `gbmpCompleteMeasure`, measures `bMeasure`, `varAMeasure`, `abMeasure`, and `L2ab`. |
| [CameronMartin.lean](Papers/arxiv_2104_06542/CameronMartin.lean) | Section 1 (Eq. (1.2)) | Cameron--Martin space `C'_{a,b}[0, T]`, derivative operator `derivOp`, integral inverse `integralOp`, drift `driftElem`, variance `varElem`, and inner product `cameronMartinInner`. |
| [CameronMartinAlgebra.lean](Papers/arxiv_2104_06542/CameronMartinAlgebra.lean) | Sections 1–2, Remark 2.1(i) | Bounded-variation piecewise-continuous space `C^*_{a,b}[0, T]` (`CommRing`, `Algebra ℝ`), Hadamard product `hadamardProd` (`⊙`), and commutative monoid `SuppStar` with identity `b`. |
| [TimeChangeHaar.lean](Papers/arxiv_2104_06542/TimeChangeHaar.lean) | Sections 1–2 (`Φ_t`) | Time-change bijection `b : [0, T] → [0, b(T)]`, Hilbert isometry `toTimeLp` into `L²(0, b(T))`, and step elements `stepCM`. |
| [HaarBasis.lean](Papers/arxiv_2104_06542/HaarBasis.lean) | Section 1, item (iii) | Explicit dyadic Haar complete orthonormal basis `haarBasis` of `C'_{a,b}[0, T]` with BV derivatives `De_n`. |
| [RiemannStieltjes.lean](Papers/arxiv_2104_06542/RiemannStieltjes.lean) | Section 2 (line 428) | Dyadic Riemann--Stieltjes integral `rsIntegral0`, Abel summation Cauchy bounds, and pathwise continuity for all BV kernels and continuous paths. |
| [PWZIntegral.lean](Papers/arxiv_2104_06542/PWZIntegral.lean) | Section 1, item (iii) | Paley--Wiener--Zygmund stochastic integral `(w, x)^~`, a.e. existence via `L²` martingale convergence, Gaussian law `\mathcal{N}((w, a), ‖w‖²)`, linearity, and step evaluation. |
| [GaussianPaths.lean](Papers/arxiv_2104_06542/GaussianPaths.lean) | Section 2 (Eq. (2.1), Remark 2.1(ii)) | Gaussian path process `\mathcal{Z}_k(x, t)` (`gaussianPath`), mean `\gamma_k`, covariance `\beta_k(\min(s,t))`, `IsGaussianProcess` law, and `\mathcal{Z}_b(x, ·) = x`. |
| [CameronMartinTranslation.lean](Papers/arxiv_2104_06542/CameronMartinTranslation.lean) | Supporting Section 3 | Full `L²` Cameron--Martin Radon--Nikodym translation theorem (`map_add_toPath_gbmpMeasure`) and orthogonal disintegration `(orthoProj h, orthoCoord h)`. |
| [PWZComposition.lean](Papers/arxiv_2104_06542/PWZComposition.lean) | Section 2 (Eq. (2.2)) | Unconditional PWZ composition law `(w, \mathcal{Z}_k(x, ·))^~ = (w ⊙ k, x)^~` via finite-horizon Haar/Doob maximal bounds, Jordan decomposition, and Borel--Cantelli. |
| [PartsFormula.lean](Papers/arxiv_2104_06542/PartsFormula.lean) | Section 3 (Def. 3.1, Rem. 3.2, Thms. 3.3–3.4) | First variation `firstVariation`, `pathExpectation`, translation theorem `translation_Z` (plus `translation_Z_erratum_counterexample` on `wienerUnitParams`), and integration by parts `byparts_step1`. |
| [CameronStorvick.lean](Papers/arxiv_2104_06542/CameronStorvick.lean) | Section 4 (Def. 4.1, Lem. 4.2, Thm. 4.3, Cors. 4.4 & 4.6, Rem. 4.5, Section 4 closing paragraph) | Scale-invariant measurability, analytic path/Feynman integrals, `byparts_step2`, Cameron--Storvick theorems (`cameronStorvick_of_*`), Corollaries 4.4 and 4.6, classical Wiener specialization (`main.tex` lines 974–979), and `cameronStorvick_erratum_counterexample`. |
| [Monomials.lean](Papers/arxiv_2104_06542/Monomials.lean) | Section 5 (Exs. 5.1–5.2, Rem. 5.3) | `pwzMonomial`, `example01_*`, `example02_recurrence`, explicit Remark 5.3 formulas (`remark53_m3`, `remark53_m4`, `remark53_m5`), `nonemptyQuadraticGBMP`, and `wienerUnitParams` specializations. |

## Key Formalized Results & Non-Degenerate Witnesses

- **PWZ Composition (`PWZComposition.lean`)**: `GBMPParams.ae_hasPWZIntegral_gaussianPath` and
  `GBMPParams.pwzIntegral_gaussianPath_ae` establish Eq. (2.2) unconditionally for
  every `w ∈ C'_{a,b}[0, T]` and `k ∈ C^*_{a,b}[0, T]`.
- **Translation & Parts Formula (`PartsFormula.lean`)**: `GBMPParams.translation_Z_lintegral`,
  `GBMPParams.translation_Z_integrable_iff`, `GBMPParams.translation_Z` (Theorem 3.3), and
  `GBMPParams.byparts_step1` (Theorem 3.4, proved via orthogonal disintegration and an explicit
  1D Gaussian first-moment bound).
- **Cameron--Storvick Theorem (`CameronStorvick.lean`)**: `GBMPParams.byparts_step2` (Lemma 4.2),
  `GBMPParams.cameronStorvick_of_two_three`, `GBMPParams.cameronStorvick_of_one_three`, and
  `GBMPParams.cameronStorvick_of_one_two` (Theorem 4.3), along with rearranged Corollary 4.4,
  `b`-identity Corollary 4.6, and the classical Wiener specialization (`main.tex` lines 974–979).
- **PWZ Monomials & Concrete Witnesses (`Monomials.lean`)**: `GBMPParams.example01_linear_feynman`,
  `GBMPParams.example01_quadratic_feynman`, `GBMPParams.example02_recurrence`, and closed-form
  Remark 5.3 formulas (`remark53_m3`, `remark53_m4`, `remark53_m5`). Non-vacuity and joint
  satisfiability of all standing and repaired hypotheses (including `(θ ⊙ k_2, a) = 5 / 3 ≠ 0`)
  are verified on the concrete non-centered space `nonemptyQuadraticGBMP` (`T = 1`, `a(t) = t^2`,
  `b(t) = t + t^2`, `Dk_2(t) = 1 + t`), alongside classical Wiener specializations on `wienerUnitParams`.

## Formalization Notes

This document records two mathematical statement discrepancies identified while formalizing
Jae Gil Choi, *Cameron--Storvick theorem associated with Gaussian paths on function space*
(`arXiv:2104.06542v2`, `main.tex`) in Lean 4 under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Each entry cites the exact compiled
source location, summarizes the missing hypothesis under the paper's standing assumptions,
describes the formalized repair, and points to a compiling counterexample verified in Lean 4.

---

### 1. Theorem 3.3 (Eq. (3.2), `main.tex` lines 583–600)

### Statement discrepancy
Theorem 3.3 assumes only that $F(\mathcal{Z}_{k_1}(x, \cdot))$ is $\mu$-integrable over
$C_{a,b}[0, T]$, and asserts for every $\theta \in C'_{a,b}[0, T]$ and
$k_2 \in \mathrm{Supp}_{C^*_{a,b}}[0, T]$ that

$$
E_x\big[F(\mathcal{Z}_{k_1}(x,\cdot) + \mathcal{Z}_{k_2}(\theta \odot k_1,\cdot))\big]
= \exp\Big[-\frac{1}{2}\|\theta \odot k_2\|_{C'_{a,b}}^2 - (\theta \odot k_2, a)_{C'_{a,b}}\Big]
E_x\big[F(\mathcal{Z}_{k_1}(x,\cdot)) \exp\big[(\theta, \mathcal{Z}_{k_2}(x,\cdot))^{\sim}\big]\big].
$$

Without either assuming that the translated functional
$x \mapsto F(\mathcal{Z}_{k_1}(x,\cdot) + \mathcal{Z}_{k_2}(\theta \odot k_1,\cdot))$ (or
equivalently the exponentially weighted product on the right-hand side) is $\mu$-integrable, or
restricting to nonnegative measurable functionals taking values in $[0, +\infty]$, the
$\mu$-integrability of $F(\mathcal{Z}_{k_1}(x, \cdot))$ alone does not guarantee that either
side is Lebesgue integrable (or even well defined as an extended-real integral when $F$ takes
both signs).

### Counterexample (verified in Lean 4)
See `Papers.arxiv_2104_06542.translation_Z_erratum_counterexample` in
[PartsFormula.lean](Papers/arxiv_2104_06542/PartsFormula.lean) on classical Wiener space `wienerUnitParams`
($T = 1$, $a \equiv 0$, $b(t) = t$) with $k_1 = k_2 = b$ (`SuppStar.varSupp`) and
$\theta = 3b$ (`(3 : ℝ) • CameronMartinSpace.varElem`):

- **Nonnegative functional**: $F_0(x) := \exp\big(x(1)^2/2 - 2\sqrt{x(1)^2 + 1}\big) > 0$.
  Under $x(1) \sim \mathcal{N}(0, 1)$, the integrand $\varphi(u) F_0(u) \propto e^{-2\sqrt{u^2+1}}$
  is integrable, so $F_0(\mathcal{Z}_{k_1}(x, \cdot))$ is $\mu$-integrable. After shift by
  $\theta(1) = 3$, $\exp(3 u) F_0(u) \varphi(u) \propto \exp(3u - 2\sqrt{u^2+1}) \to +\infty$
  as $u \to +\infty$, so neither $F_0(\mathcal{Z}_{k_1}(x,\cdot) + \mathcal{Z}_{k_2}(\theta \odot k_1,\cdot))$
  nor $\exp((\theta, \mathcal{Z}_{k_2}(x,\cdot))^{\sim}) F_0(\mathcal{Z}_{k_1}(x,\cdot))$ is
  $\mu$-integrable.
- **Signed functional**: $F_1(x) := \cos(x(1)) F_0(x)$. Again $F_1(\mathcal{Z}_{k_1}(x,\cdot))$
  is $\mu$-integrable (bounded in absolute value by $F_0$), whereas after translation both the
  positive part and negative part of the integrand have `lintegral = ⊤` ($+\infty$), so the
  translated integral is undefined ($\infty - \infty$) even in $[-\infty, +\infty]$.

### Formalization resolution
- `GBMPParams.translation_Z_lintegral` ([PartsFormula.lean](Papers/arxiv_2104_06542/PartsFormula.lean)) establishes the
  unconditional $[0, \infty]$-valued (`ℝ≥0∞`) Lebesgue identity.
- `GBMPParams.translation_Z_integrable_iff` proves that $\mu$-integrability of the translated
  left-hand side is equivalent to $\mu$-integrability of the exponentially weighted right-hand side.
- `GBMPParams.translation_Z` and `GBMPParams.translation_Z_of_integrable_mul` prove opposite-side
  integrability and the Bochner integral identity under the sharp integrability condition.
- Note on Theorem 3.4 (`byparts_step1`), Lemma 4.2 (`byparts_step2`), and Theorem 4.3
  (`cameronStorvick_*`): `main.tex` line 662 appeals via Theorem 3.3 to Folland Theorem 2.27
  (which would normally need a local uniform integrable domination bound in $\alpha$), and the
  preprint implicitly assumes a.e. existence of the first variation. In the formalization,
  `GBMPParams.byparts_step1`, `GBMPParams.byparts_step2`, and `GBMPParams.cameronStorvick_*`
  include an explicit everywhere-differentiability hypothesis `hdiff` along the shift direction
  (`∀ x : PathSpace P, DifferentiableAt ℝ (fun α : ℝ ↦ F (Z_{k₁}(x) + α Z_{k₂}(θ ⊙ k₁))) 0`),
  allowing the Fundamental Theorem of Calculus to be applied on every 1D fiber in the orthogonal
  disintegration without a Folland Theorem 2.27 domination hypothesis.

---

### 2. Theorem 4.3 (`main.tex` lines 836–853), Corollary 4.4 (Eq. (4.5), `main.tex` lines 903–922), and Corollary 4.6 (`main.tex` lines 950–971)

### Statement discrepancy
Theorem 4.3 (together with Corollary 4.4 and Corollary 4.6) asserts under the hypotheses of
Lemma 4.2 that if *any two* of the three generalized analytic Feynman integrals in

$$
E_x^{\mathrm{anf}_q}\big[\delta F(\mathcal{Z}_{k_1}(x,\cdot) \mid \mathcal{Z}_{k_2}(\theta \odot k_1,\cdot))\big]
= -iq\, E_x^{\mathrm{anf}_q}\big[(\theta, \mathcal{Z}_{k_2}(x,\cdot))^{\sim} F(\mathcal{Z}_{k_1}(x,\cdot))\big]
- (-iq)^{1/2} (\theta \odot k_2, a)_{C'_{a,b}}\, E_x^{\mathrm{anf}_q}\big[F(\mathcal{Z}_{k_1}(x,\cdot))\big]
$$

exist, then the third exists and equality holds. When $(\theta \odot k_2, a)_{C'_{a,b}} = 0$
(in particular whenever $a \equiv 0$, including classical Wiener space $C_0[0, T]$ discussed in
the unnumbered closing paragraph of Section 4, `main.tex` lines 974–979),
the coefficient $(-iq)^{1/2}(\theta \odot k_2, a)_{C'_{a,b}}$ of
$E_x^{\mathrm{anf}_q}[F(\mathcal{Z}_{k_1}(x,\cdot))]$ vanishes identically. Consequently, the
existence of the first two Feynman integrals cannot imply the existence of the third.

### Counterexample (verified in Lean 4)
See `Papers.arxiv_2104_06542.cameronStorvick_erratum_counterexample` in
[CameronStorvick.lean](Papers/arxiv_2104_06542/CameronStorvick.lean) on classical Wiener space `wienerUnitParams`
($T = 1$, $a \equiv 0$, $b(t) = t$) with $k_1 = k_2 = b$ (`SuppStar.varSupp`), $\theta = b$
(`CameronMartinSpace.varElem`), $q = 1/2$, and

$$
F(x) := \exp\Big(-i\big(x(1/2) - x(1)/2\big)^2\Big).
$$

- All standing hypotheses of Lemma 4.2 hold (`|F(x)| = 1` for every path $x$, and since
  $\theta(t) = t$ satisfies $\theta(1/2) - \theta(1)/2 = 0$, $F(x + \alpha\theta) = F(x)$ for all
  $\alpha \in \mathbb{R}$, so $\delta F(x \mid \theta) \equiv 0$).
- Integral `(1)` exists and equals $0$.
- Because $U(x) := x(1/2) - x(1)/2 \sim \mathcal{N}(0, 1/4)$ and $V(x) := x(1) \sim \mathcal{N}(0, 1)$
  are jointly Gaussian with zero covariance (`\mathrm{Cov}(U, V) = 0`), they are independent, so
  $E_x[x(1) F(\rho x)] = 0$ for every $\rho > 0$; hence integral `(2)` also exists and equals $0$.
- For $\lambda > 0$, direct Gaussian integration yields
  $E_x[F(\lambda^{-1/2} x)] = (1 + i / (2\lambda))^{-1/2}$, whose unique analytic continuation to
  $\mathbb{C}_+$ satisfies $|J_F^*(\lambda)| = |1 + i/(2\lambda)|^{-1/2} \to +\infty$ as
  $\lambda \to -i/2$ in $\mathbb{C}_+$. Thus integral `(3)`, $E_x^{\mathrm{anf}_{1/2}}[F(x)]$, fails
  to exist.

### Formalization resolution
- Directions `(2) & (3) ⇒ (1)` (`cameronStorvick_of_two_three`, `cameronStorvick_corr_of_two_three`,
  `cameronStorvick_varSupp_of_two_three`) and `(1) & (3) ⇒ (2)` (`cameronStorvick_of_one_three`,
  `cameronStorvick_corr_of_one_three`, `cameronStorvick_varSupp_of_one_three`) hold unconditionally
  under Lemma 4.2's assumptions and $q \ne 0$.
- Direction `(1) & (2) ⇒ (3)` (`cameronStorvick_of_one_two`, `cameronStorvick_corr_of_one_two`,
  `cameronStorvick_varSupp_of_one_two`) holds under the sharp additional hypothesis
  $(\theta \odot k_2, a)_{C'_{a,b}} \ne 0$ (which is satisfied on non-centered spaces such as
  `nonemptyQuadraticGBMP` in [Monomials.lean](Papers/arxiv_2104_06542/Monomials.lean)), while the unnumbered closing
  paragraph of Section 4 (`main.tex` lines 974–979; `cameronStorvick_wienerUnit`) proves the
  exact `(1) ⇔ (2)` equivalence when $a \equiv 0$.
