# Inverse Problem For Dirichlet Boundary Value Problems (`arXiv:2110.02546`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Inverse Problem For Dirichlet Boundary Value Problems*
- **Author(s)**: Alp Arslan Kıraç, Fatma Ylmaz
- **Copyright**: Copyright © 2021 Alp Arslan Kıraç, Fatma Ylmaz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.02546 (`arXiv:2110.02546v1`); arXiv math.SP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` ([Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(In the LaTeX source `makale.tex`, the second author's surname is spelled `Fatma Yılmaz`.)*

## Overview and Formalization Scope

This directory contains a complete Lean 4 formalization of `arXiv:2110.02546`
(`makale.tex`) in `namespace Papers.arxiv_2110_02546`, verified under
**standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`) with zero external
megatheorems and zero conjecture axioms.

The formalization proves the main Dirichlet inverse spectral uniqueness theorem (`Theorem \ref{maintheorem}`,
`makale.tex:139-143`): if $q \in W^{2,1}(0, 1)$ satisfies the periodic endpoint jet conditions
$q(0) = q(1)$ and $q'(0) = q'(1)$ (`HasPeriodicJetW21 q`), and the unperturbed Dirichlet spectrum
$\{((n + 1)\pi)^2 : n \in \mathbb{N}\}$ is contained in the Dirichlet spectrum of $-y'' + q y$ on $(0, 1)$,
then $q = 0$ almost everywhere on $(0, 1)$ (equivalently `toIntervalL2W21 q = 0` and
`∀ x ∈ Set.Icc 0 1, funW21 q x = 0`).

Section 1 of the paper (`makale.tex:86-136`) surveys classical Ambarzumyan-type theorems from the
literature strictly as historical motivation. Every definition, lemma, asymptotic estimate, and
proof of the paper's main argument (Sections 1–3: `Lemma \ref{L1}`, `Lemma \ref{L2}`, `Lemma \ref{L3}`,
and `Theorem \ref{maintheorem}`) is formalized in full on canonical `TauCeti.Wkp` / `SturmLiouville`
carriers, incorporating the partial-sum denominator and normalization repair in `Lemma \ref{L1}`
documented in [Formalization Notes](#formalization-notes).

## Key Formalized Results

* **Main Inverse Spectral Theorem (`Theorem \ref{maintheorem}`, `makale.tex:139-143`, `MainTheorem.lean`)**:
  * `Papers.arxiv_2110_02546.maintheorem`: variational `L²(0, 1)` spectrum statement.
  * `Papers.arxiv_2110_02546.maintheorem_ode` and
    `Papers.arxiv_2110_02546.maintheorem_ode_value`: Carathéodory ODE spectrum statements, bridged
    via `dirichletOdeSpectrum_funW21_eq_dirichletSpectrumL2` and
    `dirichletOdeSpectrum_value_eq_dirichletSpectrumL2`.
  * `Papers.arxiv_2110_02546.eigval_eq_pi_sq_eventually_and_c0_zero`: Step 1 (`makale.tex:539-541`),
    establishing `c₀ = cosCoeff (funW21 q) 0 = 0` and `λ_n = ((n + 1) π)²` for all large `n`.
* **Non-Vacuity and Non-Trivial Witness (`MainTheorem.lean`)**:
  * `Papers.arxiv_2110_02546.maintheorem_nonvacuous`: exhibits `q = 0 ∈ W^{2,1}(0, 1)` satisfying
    all hypotheses of `maintheorem`.
  * `Papers.arxiv_2110_02546.maintheorem_nontrivial_witness`: exhibits `q(x) = cos(2 π x) ∈ W^{2,1}(0, 1)`
    satisfying `HasPeriodicJetW21 q` and `cosCoeff (funW21 q) 0 = 0` with `funW21 q 0 = 1 ≠ 0`
    (whose Dirichlet spectrum strictly omits `{((n + 1) π)²}`).
* **Repaired Yilmaz–Veliev Asymptotic Series (`Lemma \ref{L1}`, `makale.tex:212-234`, `SeriesExpansion.lean`)**:
  * `Papers.arxiv_2110_02546.lemma1_yilmaz_veliev_repaired`: repaired third-order expansion `(\ref{m6})`
    with partial-sum denominators and normalized remainder `R₃ / ∫₀¹ u(x) sin(m π x) dx`.
  * `Papers.arxiv_2110_02546.r3_asymptotic_bound` (``) and
    `Papers.arxiv_2110_02546.eigval_first_order_asymptotic` (``).
  * `Papers.arxiv_2110_02546.lemma1_literal_e7_counterexample`: formal counterexample showing
    that the literal printed `(\ref{e7})` denominator (`makale.tex:226`) fails for
    `q(x) = 1 + cos(2 π x)`.
* **Off-Diagonal Asymptotics (`Lemma \ref{L2}`, `makale.tex:278-287`, `OffDiagonalEstimates.lean`)**:
  * `Papers.arxiv_2110_02546.lemma2_b1_asymptotic`, `Papers.arxiv_2110_02546.lemma2_b2_asymptotic`,
    and `Papers.arxiv_2110_02546.lemma2_estimates`: strict generalizations proving `b₁(λ_m) = o(m⁻²)`
    and `b₂(λ_m) = o(m⁻²)` for all `q ∈ W^{1,1}(0, 1)` with `c₀ = 0` (without requiring `q(0) = q(1)`).
* **Diagonal Asymptotics (`Lemma \ref{L3}`, `makale.tex:373-381`, `MainEstimates.lean`)**:
  * `Papers.arxiv_2110_02546.lemma3_a1_asymptotic`, `Papers.arxiv_2110_02546.lemma3_a2_asymptotic`,
    and `Papers.arxiv_2110_02546.lemma3_estimates`: strict generalizations proving
    `a₁(λ_m) = ((2m)² π²)⁻¹ ∫₀¹ q² + o(m⁻²)` and `a₂(λ_m) = o(m⁻²)` under `c₀ = 0` (without
    requiring `q^{(k)}(0) = q^{(k)}(1)`).

## Module Map

| File | Contents |
| --- | --- |
| [Papers/arxiv_2110_02546.lean](Papers/arxiv_2110_02546/) | Public umbrella exporting all formalization modules |
| [Defs.lean](Papers/arxiv_2110_02546/Defs.lean) | Canonical `W11Unit`/`W21Unit` carriers, `HasPeriodicJetW21`, Dirichlet eigenpairs & spectra, `cosCoeff`, `evenPart`/`oddPart`, perturbation series |
| [FourierCosine.lean](Papers/arxiv_2110_02546/FourierCosine.lean) | Riemann–Lebesgue limits, `O(m⁻²)` / `o(m⁻²)` decay of `cosCoeff` in `W^{2,1}`, Parseval identity, and sine convolution |
| [SpectralAsymptotics.lean](Papers/arxiv_2110_02546/SpectralAsymptotics.lean) | Prüfer/variation-of-constants eigenpair bounds (``, ``, ``, ``, ``), variational–ODE bridge, zero-potential eigenvalues |
| [SeriesExpansion.lean](Papers/arxiv_2110_02546/SeriesExpansion.lean) | `Lemma \ref{L1}` (`lemma1_yilmaz_veliev_repaired`), `` & `` asymptotics, and literal `(\ref{e7})` counterexample (`lemma1_literal_e7_counterexample`) |
| [DenominatorBounds.lean](Papers/arxiv_2110_02546/DenominatorBounds.lean) | Even/odd Fourier exponential identities on `[-1, 1]` and uniform eigenvalue denominator perturbation bounds (``, ``) |
| [OffDiagonalEstimates.lean](Papers/arxiv_2110_02546/OffDiagonalEstimates.lean) | `Lemma \ref{L2}` estimates for `b₁(λ_m)` and `b₂(λ_m)` |
| [MainEstimates.lean](Papers/arxiv_2110_02546/MainEstimates.lean) | `Lemma \ref{L3}` estimates for `a₁(λ_m)` and `a₂(λ_m)` |
| [MainTheorem.lean](Papers/arxiv_2110_02546/MainTheorem.lean) | `Theorem \ref{maintheorem}`, ODE/variational spectrum equivalence, and non-vacuity / non-trivial witness theorems |
| [Formalization Notes](#formalization-notes) | Documentation of `Lemma \ref{L1}` printed formula discrepancies (`makale.tex:216, 226, 229, 232`) and strict generalizations in `Lemma \ref{L2}` and `Lemma \ref{L3}` |

## Formalization Notes

This section documents mathematical discrepancies and scope generalizations identified during the
formal verification of Alp Arslan Kıraç and Fatma Yılmaz, *Inverse Problem For Dirichlet Boundary
Value Problems*, `arXiv:2110.02546` (`makale.tex`).

### Product-Denominator Indexing and Remainder Normalization in `Lemma \ref{L1}` (`makale.tex:212-234`)

#### Printed statements (`makale.tex:216, 226, 229, 232`)

In `Lemma \ref{L1}` (`makale.tex:212-234`), citing Yilmaz and Veliev (2005), the paper states the
asymptotic eigenvalue formula (``, `makale.tex:216`):

$$\lambda_m = (m\pi)^2 + c_0 - c_{2m} + a_1(\lambda_m) - b_1(\lambda_m) + a_2(\lambda_m) - b_2(\lambda_m) + R_3,$$

with printed expressions (``, `makale.tex:226`; ``, `makale.tex:229`; and
``, `makale.tex:232`):

$$a_2(\lambda_m) = \sum_{\substack{m_1, m_2 = -\infty \\ m_1,\, m_1 + m_2 \neq 0, -2m}}^{\infty}
\frac{c_{m_1} c_{m_2} c_{m_1 + m_2}}{\prod_{t=1,2}[\lambda_m - (\pi(m + m_t))^2]},$$

$$b_2(\lambda_m) = \sum_{\substack{m_1, m_2 = -\infty \\ m_1,\, m_1 + m_2 \neq 0, -2m}}^{\infty}
\frac{c_{m_1} c_{m_2} c_{2m + m_1 + m_2}}{\prod_{t=1,2}[\lambda_m - (\pi(m + m_t))^2]},$$

$$R_3 = \sum_{m_1, m_2, m_3 = -\infty}^{\infty}
\frac{c_{m_1} c_{m_2} c_{m_3} (q(x)\Psi_m(x), \sin(m + m_1 + m_2 + m_3)\pi x)}{\prod_{t=1,2,3}[\lambda_m - (\pi(m + m_t))^2]}.$$

#### Discrepancies under the literal notation

1. **Denominator factors in `(\ref{e7})` and `(\ref{e9})` (`makale.tex:226, 229`)**:
   Iterating the convolution relation `(\ref{m16})` (`makale.tex:209`) produces denominators
   involving partial sums of the summation indices:
   $$\bigl(\lambda_m - ((m + m_1)\pi)^2\bigr)\bigl(\lambda_m - ((m + m_1 + m_2)\pi)^2\bigr).$$
   Under the literal product $\prod_{t=1,2}[\lambda_m - (\pi(m + m_t))^2]$, the second factor is
   instead $\lambda_m - ((m + m_2)\pi)^2$ (and in particular vanishes or blows up at $m_2 = 0$ when
   $\lambda_m$ is near $(m\pi)^2$, such as for $q(x) = 1 + \cos(2\pi x)$ where $\lambda_m = (m\pi)^2 + 1 + o(1)$).
   Indeed, in the paper's own proofs of `Lemma \ref{L2}` and `Lemma \ref{L3}`
   (`makale.tex:362, 481, 485`), the authors immediately replace the denominator by
   $-m_1(2m + m_1)(-m_1 - m_2)(2m + m_1 + m_2)\pi^4$, which corresponds to the partial-sum
   product $(\lambda_m - ((m + m_1)\pi)^2)(\lambda_m - ((m + m_1 + m_2)\pi)^2)$.

2. **Index exclusions and denominators in `(\ref{m9})` and normalization in `(\ref{m6})` (`makale.tex:216, 232`)**:
   In `(\ref{m9})`, the sum omits the partial-sum exclusions $m_1,\, m_1 + m_2,\, m_1 + m_2 + m_3 \neq 0, -2m$
   (compare the preceding prose at `makale.tex:211`, which mentions excluding $m_1, m_2, m_3 = 0, -2m$),
   uses the product over $m + m_t$ instead of the partial sums
   $(\lambda_m - ((m + m_1)\pi)^2)(\lambda_m - ((m + m_1 + m_2)\pi)^2)(\lambda_m - ((m + m_1 + m_2 + m_3)\pi)^2)$,
   and omits the factor $1/(\Psi_m, \sin m\pi x)$ dividing $R_3$ in `(\ref{m6})` when passing from
   `(\ref{m16})` (which preserves the inner product $(\Psi_m, \sin m\pi x) = \frac{1}{\sqrt{2}} + O(m^{-2})$
   on both sides).

#### Formal counterexample and sharp repair

* **Counterexample (`Papers.arxiv_2110_02546.lemma1_literal_e7_counterexample`,
  `Papers/arxiv_2110_02546/SeriesExpansion.lean`)**:
  Under standard Lean axioms only, for the periodic potential $q(x) = 1 + \cos(2\pi x) \in W^{2,1}(0, 1)$
  (`HasPeriodicJetW21 q`), the literal printed sum `a2LiteralSum` (`makale.tex:226`) satisfies
  $$m^2 \bigl(a_2^{\mathrm{literal}}(\lambda_m) - a_2(\lambda_m)\bigr) \xrightarrow{m \to \infty}
  \frac{4\pi^2 - 2}{32\pi^4} > 0,$$
  so `a2LiteralSum` disagrees with the true partial-sum term `a2Sum` for all sufficiently large $m$
  and the literal `(\ref{e7})` expansion fails for all large normalized Dirichlet eigenpairs.

* **Repaired expansion and downstream proofs (`Papers.arxiv_2110_02546.lemma1_yilmaz_veliev_repaired`,
  `Papers/arxiv_2110_02546/SeriesExpansion.lean`)**:
  Replacing the denominators in `a2Sum`, `b2Sum`, and `r3Sum` by the partial-sum products
  $(\lambda_m - ((m + m_1)\pi)^2)(\lambda_m - ((m + m_1 + m_2)\pi)^2)$ (and three factors for `r3Sum`),
  enforcing the partial-sum index exclusions $m_1,\, m_1 + m_2,\, m_1 + m_2 + m_3 \neq 0, -2m$,
  and dividing `r3Sum` by $\int_0^1 u(x)\sin(m\pi x)\,dx$ yields the exact convergent identity `(\ref{m6})`
  for every $q \in L^1(0, 1)$. All downstream estimates (`Lemma \ref{L2}`, `Lemma \ref{L3}`) and the
  main inverse spectral theorem (`Theorem \ref{maintheorem}`) are formally proved from this repaired
  expansion.

### Strict Generalizations in `Lemma \ref{L2}` and `Lemma \ref{L3}` (`makale.tex:278-287, 373-381`)

* **`Lemma \ref{L2}` (`makale.tex:278-287`)**: The source statement lists $q \in W^{1,1}(0, 1)$,
  $q(0) = q(1)$, and $c_0 = 0$. Because the reflected even/odd cosine identities and integration-by-parts
  estimates in the proof rely only on $q \in W^{1,1}(0, 1)$ and $c_0 = 0$, the formalized estimates
  `lemma2_b1_asymptotic`, `lemma2_b2_asymptotic`, and `lemma2_estimates` (`OffDiagonalEstimates.lean`)
  are proved as strict generalizations without the unneeded boundary assumption $q(0) = q(1)$.
* **`Lemma \ref{L3}` (`makale.tex:373-381`)**: Similarly, the source statement assumes
  $q \in W^{2,1}(0, 1)$, $q^{(k)}(0) = q^{(k)}(1)$ ($k = 0, 1$), and $c_0 = 0$. The formalized estimates
  `lemma3_a1_asymptotic`, `lemma3_a2_asymptotic`, and `lemma3_estimates` (`MainEstimates.lean`) omit
  the unneeded endpoint-periodicity conditions $q^{(k)}(0) = q^{(k)}(1)$ (with `lemma3_a2_asymptotic`
  already established for $q \in W^{1,1}(0, 1)$ with $c_0 = 0$), while `Theorem \ref{maintheorem}`
  (`MainTheorem.lean`) retains the full standing `HasPeriodicJetW21 q` hypothesis where $c_{2m} = o(m^{-2})$
  is required.
