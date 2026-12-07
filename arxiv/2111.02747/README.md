# A Converse to the Neo-Classical Inequality with an Application to the Mittag-Leffler Function

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stefan Gerhold and Thomas Simon, *"A converse to the neo-classical inequality with an application to the Mittag-Leffler function"* (`arXiv:2111.02747v2`, *Monatshefte für Mathematik* 201 (2023), 795–807).

## Formalization Notes

**Paper**: Stefan Gerhold and Thomas Simon, *"A converse to the neo-classical inequality with an application to the Mittag-Leffler function"*, `arXiv:2111.02747v2` (*Monatshefte für Mathematik* 201 (2023), 795–807, DOI `10.1007/s00605-022-01817-8`).

None.

## Source & Attribution

- **Title**: *A converse to the neo-classical inequality with an application to the Mittag-Leffler function*
- **Author(s)**: Stefan Gerhold, Thomas Simon
- **Copyright**: Copyright © 2023 Stefan Gerhold, Thomas Simon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.02747 (`arXiv:2111.02747v2`); DOI: https://doi.org/10.1007/s00605-022-01817-8; *Monatshefte für Mathematik* 201 (2023), 795–807
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem, proposition, and lemma in `arXiv:2111.02747v2` — including the cited generalized binomial theorem and neo-classical inequality of Hara and Hino (*Bull. Lond. Math. Soc.* 42 (2010), 467–477) — is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems:

- **Mittag-Leffler sub- and super-multiplicativity (Theorem 1.1)**: strict ($x, y > 0$) and non-strict ($x, y \ge 0$) submultiplicativity $E_\alpha((x + y)^\alpha) \le E_\alpha(x^\alpha) E_\alpha(y^\alpha)$ for $0 < \alpha < 1$ and supermultiplicativity $E_\alpha(x^\alpha) E_\alpha(y^\alpha) \le E_\alpha((x + y)^\alpha)$ for $\alpha > 1$, the complementary lower bound $\alpha E_\alpha(x^\alpha) E_\alpha(y^\alpha) \le E_\alpha((x + y)^\alpha)$ for $0 < \alpha < 1$, and the equality characterization $E_\alpha((x + y)^\alpha) = E_\alpha(x^\alpha) E_\alpha(y^\alpha) \iff \alpha = 1 \lor x = 0 \lor y = 0$.
- **Log-concavity and log-convexity (Section 2)**: log-concavity of $x \mapsto E_\alpha(x^\alpha)$ on $(0, \infty)$ for $0 < \alpha < 1$ and log-convexity for $1 < \alpha \le 2$ via Simon's completely monotone spectral remainders $\varphi_\alpha, \psi_\alpha$ (Theorem 2.2), sign-change failure of log-convexity at $\alpha = 4$, global log-convexity of $x \mapsto E_\alpha(x)$ on $\mathbb{R}$ for $0 < \alpha < 1$ via inverse stable subordinator moments, and log-concavity of $x \mapsto E_\alpha(x)$ on $(0, \infty)$ for $\alpha > 1$ via the Biernacki–Krzyż power-series ratio theorem (Proposition 2.3).
- **Hara–Hino generalized binomial theorem and neo-classical inequalities (Section 3, Theorems 1.2 & 3.1)**: Cauchy unit-circle Beta integral representation of $\binom{\alpha k}{\alpha j}$ (`Real.gammaChoose`) and half-strip contour integration proving $\alpha \sum_{j=0}^k \binom{\alpha k}{\alpha j} \lambda^{\alpha j} = \sum_{\omega \in K_\alpha} (1 + \lambda \omega)^{\alpha k} - \frac{\alpha \lambda^\alpha \sin(\alpha\pi)}{\pi} \int_0^1 F(t, \lambda, k)\,dt$ for all $\alpha > 0$, $\lambda \in (0, 1]$, and $k \in \mathbb{N}_0$, together with Theorem 1.2 and the $(1, 2]$ partial converse.
- **Open conjecture for $\alpha > 2$ (Conjecture 3.2)**: formulated as the canonical `Prop` definition `Real.GerholdSimonConjecture` in `PaperLib/Analysis/SpecialFunctions/FractionalBinomial.lean`, accompanied by unconditional proofs of the $k = 1$ case (`Real.gerholdSimonConjectureAt_one`) and sharpness of the constant $2^{\alpha - 1} = \sup_{\lambda \in (0, 1]} (1 + \lambda)^\alpha / (1 + \lambda^\alpha)$ (`Real.sSup_one_add_rpow_div_one_add_rpow`).
- **Converse neo-classical inequality (Sections 4–6, Theorem 1.3)**: strict ($x, y > 0$) and non-strict ($x, y \ge 0$) converse neo-classical inequalities across all four parameter regimes: $0 < \alpha < 1$ (Section 4), $\alpha \in \mathbb{N}_{\ge 2}$ and non-integer $\alpha > 1$ with $\lfloor \alpha \rfloor$ odd (Section 5), and non-integer $\alpha > 2$ with $\lfloor \alpha \rfloor$ even via Dirichlet cosine sums, exact half-line Mellin integrals, small-$\lambda$ $\mathrm{o}(\lambda)$ asymptotics, and strict monotonicity on $(0, 1/2)$ (Section 6, Lemmas 6.1–6.5).

## Module Structure

All paper-specific declarations reside inside `namespace Papers.arxiv_2111_02747`:

| Module | Contents |
|:--- |:--- |
| `PaperLib/Analysis/SpecialFunctions/FractionalBinomial.lean` | Gamma-quotient factorization for `Real.gammaChoose`, `Real.GerholdSimonConjecture`, unconditional $k = 1$ bound, and sharpness of $2^{\alpha - 1}$ |
| `Papers/arxiv_2111_02747/SimonSpectral.lean` | Section 2a: Lemma 2.1, Simon's spectral remainders $\varphi_\alpha, \psi_\alpha$, complete monotonicity, Theorem 2.2, and $\alpha = 2$ boundary case |
| `Papers/arxiv_2111_02747/LogConvexity.lean` | Section 2b: parity doubling, $\alpha = 4$ counterexample, Biernacki–Krzyż lemma, and Proposition 2.3 (log-convexity on $\mathbb{R}$ for $0 < \alpha < 1$ and log-concavity on $(0, \infty)$ for $\alpha > 1$) |
| `Papers/arxiv_2111_02747/FractionalBinomialDefs.lean` | Section 3a: complex root-of-unity set $K_\alpha$ (`rootsOfUnitySet`) and Hara–Hino remainder kernel $F(t, \lambda, k)$ (`haraHinoKernel`) |
| `Papers/arxiv_2111_02747/UnitCircleBeta.lean` | Section 3b: global complex differentiability of $\Gamma(s)^{-1}$ and Cauchy unit-circle Euler Beta integral for `Real.gammaChoose` |
| `Papers/arxiv_2111_02747/HaraHinoContour.lean` | Section 3c: integer multisection case and right half-strip contour deformation |
| `Papers/arxiv_2111_02747/HaraHinoBinomial.lean` | Section 3d: left half-strip pole-residue contour deformation, $\lambda \uparrow 1$ continuation, Theorem 3.1, and $k = 0$ integral identity |
| `Papers/arxiv_2111_02747/OddAndSublinearConverse.lean` | Sections 3–5: homogeneous scaling reductions, Section 4 sublinear bound, and Section 5 integer and odd-floor bounds |
| `Papers/arxiv_2111_02747/EvenFloorIntegrals.lean` | Section 6a: even-floor regime characterization and exact half-line Mellin integrals (Lemma 6.2) |
| `Papers/arxiv_2111_02747/EvenFloorBounds.lean` | Section 6b: small-$\lambda$ two-term $\mathrm{o}(\lambda)$ integral asymptotics (Lemma 6.3) and Dirichlet cosine-sum / trigonometric inequalities |
| `Papers/arxiv_2111_02747/EvenFloorConverse.lean` | Section 6c: $[1/2, 1]$ root-of-unity bound (Lemma 6.1), strict decrease on $(0, 1/2)$ (Lemma 6.4), small-$\lambda$ negativity (Lemma 6.5), and final even-floor bound |
| `Papers/arxiv_2111_02747/MittagLefflerSeries.lean` | Section 1a: Cauchy series product identity (1.4) and termwise power-series comparison bridges |
| `Papers/arxiv_2111_02747/MittagLefflerInequality.lean` | Section 1b: assembly of Theorem 1.2, $(1, 2]$ partial converse, Theorem 1.3, Theorem 1.1, complementary lower bound, and equality characterization |
| `Papers/arxiv_2111_02747.lean` | Umbrella module re-exporting all modules of the formalization |

## Source-to-Lean Correspondence

| Paper Statement (`mittag-leffler06.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Theorem 1.1, Equations (1.2) and (1.3) | `mittagLefflerOne_add_rpow_le_mul`, `mittagLefflerOne_add_rpow_lt_mul`, `mul_le_mittagLefflerOne_add_rpow`, `mul_lt_mittagLefflerOne_add_rpow`, `mittagLefflerOne_add_rpow_eq_mul_iff` |
| Complementary lower bound, Equation (1.4) | `mul_mittagLefflerOne_le_add_rpow`, `mul_mittagLefflerOne_lt_add_rpow`, `tsum_gammaChoose_div_gamma_eq_mittagLefflerOne_mul` |
| Theorem 1.2, Equation (1.5) | `neoclassical_inequality`, `neoclassical_inequality_strict`, `neoclassical_inequality_inhomog` |
| Theorem 1.3, Equations (1.6) and (1.7) | `converse_neoclassical_of_lt_one`, `converse_neoclassical_strict_of_lt_one`, `converse_neoclassical_of_one_lt`, `converse_neoclassical_strict_of_one_lt` |
| Lemma 2.1 (superadditivity of convex $f$ with $f(0)=0$) | `convexOn_Ici_zero_superadditive`, `concaveOn_Ici_zero_subadditive` |
| Theorem 2.2 & $\alpha = 2, 4$ remarks | `concaveOn_log_mittagLefflerOne_rpow`, `convexOn_log_mittagLefflerOne_rpow`, `convexOn_log_mittagLefflerOne_two_rpow_two`, `not_convexOn_log_mittagLefflerOne_four_pow_four` |
| Proposition 2.3 (log-convexity / log-concavity of $E_\alpha(x)$) | `convexOn_log_mittagLefflerOne`, `concaveOn_log_mittagLefflerOne_Ioi`, `concaveOn_Ici_log_mittagLefflerOne` |
| Theorem 3.1, Equation (3.5) & $(1, 2]$ converse | `haraHino_generalized_binomial_complex`, `haraHino_generalized_binomial`, `haraHino_partial_converse` |
| Conjecture 3.2 ($\alpha > 2$ lower bound & $k=1$ sharpness) | `Real.GerholdSimonConjecture`, `Real.gerholdSimonConjectureAt_one`, `Real.sSup_one_add_rpow_div_one_add_rpow` |
| Lemma 6.1 | `sum_rootsOfUnitySet_le_of_half_le` |
| Lemma 6.2, Equations (6.7) and (6.8) | `integral_rpow_div_evenFloorDenom`, `integral_rpow_sub_one_div_evenFloorDenom` |
| Lemma 6.3 | `isLittleO_integral_evenFloorScaled` |
| Lemma 6.4 | `strictAntiOn_evenFloorLhs`, `antitoneOn_evenFloorLhs` |
| Lemma 6.5 | `eventually_evenFloorLhs_lt_zero`, `evenFloorLhs_lt_zero` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2111_02747
```
