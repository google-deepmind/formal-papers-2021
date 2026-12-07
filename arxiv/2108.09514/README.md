# Poincaré Inequalities and Neumann Problems for the Variable Exponent Setting

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms `propext`, `Classical.choice`, and
`Quot.sound`) of the preprint by David Cruz-Uribe, OFS, Michael Penrod, and Scott Rodney,
*"Poincaré inequalities and Neumann problems for the variable exponent setting"* (`arXiv:2108.09514v1`).

## Formalization Notes

All statements below refer strictly to the compiled source `main.tex`
(`arXiv:2108.09514v1`) of David Cruz-Uribe, OFS, Michael Penrod, and Scott Rodney,
*"Poincaré inequalities and Neumann problems for the variable exponent setting"*.

### 1. Constant in the Unweighted Poincaré Average Bound (Appendix A)

- **Compiled location**: `main.tex`, Appendix A, lines 1795–1800 (Proposition 1.9, lines 511–513).
- **Note**: In proving
  $\|f - f_{E, v}\|_{L^p(v; E)} \le (1 + K_3) \|f - f_E\|_{L^p(v; E)}$,
  Appendix A writes $K_3 = |E| / v(E)$ (obtained by substituting $w = 1$ into the first
  estimate $K_1 \|f - f_{E, w}\|_{L^p(v; E)}$ with $K_1 = |E|^{1/p'} / v(E)$, without
  accounting for the $L^p(v; E)$ norm of the constant $|f_{E, v} - f_E|$ which brings in a
  factor of $\|v\|_{L^p(E)} = (\int_E v^p \, dx)^{1/p}$, and replacing $|E|^{1/p'}$ by $|E|$).
- **Counterexample**: `Papers.arxiv_2108_09514.appendixA_false_constant_counterexample` (in
  [ConstantExponent.lean](Papers/arxiv_2108_09514/ConstantExponent.lean))
  exhibits $E = (0, 1) \subseteq \mathbb{R}$, exponent $p = 2$, smooth positive weight
  $v(x) = 10^8 (1 + x)$, and smooth test function $f(x) = x^2 - \frac{46}{45} x + \frac{8}{45}$,
  showing all standing smoothness, domain, positivity, and integrability hypotheses hold
  (`appendixA_counterexample_admissible`) while
  $\|f - f_{E, v}\|_{L^2(v; E)} > (1 + |E|/v(E)) \|f - f_E\|_{L^2(v; E)}$.
- **Formalization**: Applying Hölder's inequality to $|f_{E, v} - f_E| \le \frac{|E|^{1/p'}}{v(E)}
  \|f - f_E\|_{L^p(v; E)}$ and estimating
  $\|f_{E, v} - f_E\|_{L^p(v; E)} = |f_{E, v} - f_E| (\int_E v^p \, dx)^{1/p}$ yields the sharp
  bound with constant
  $$K_3' = \frac{|E|^{1 - 1/p}}{v(E)} \left(\int_E v(x)^p \, dx\right)^{1/p}$$
  (`Papers.arxiv_2108_09514.norm_sub_weightedAvg_le_unweighted_sharp` and
  `Papers.arxiv_2108_09514.constantExponent_poincare_equivalences`). Notice that whenever $\|v\|_{L^p(E)} \le |E|^{1/p}$,
  in particular if $v(x) \le 1$, then $K_3' \le |E|/v(E)$.

### 2. Essential Upper Bound Hypothesis in Modular–Norm Power Comparison (Section 2, Proposition 2.7)

- **Compiled location**: `main.tex`, Section 2, Proposition 2.7, lines 632–640 (citing Cruz-Uribe
  and Fiorenza, *Variable Lebesgue Spaces*, Corollary 2.23).
- **Note**: Proposition 2.7 states that whenever $|E_\infty| = 0$:
  - if $\|f\|_{L^{p(\cdot)}(E)} \ge 1$, then
    $\|f\|_{L^{p(\cdot)}(E)}^{p_-} \le \rho_{p(\cdot), E}(f) \le \|f\|_{L^{p(\cdot)}(E)}^{p_+}$, and
  - if $0 \le \|f\|_{L^{p(\cdot)}(E)} < 1$, then
    $\|f\|_{L^{p(\cdot)}(E)}^{p_+} \le \rho_{p(\cdot), E}(f) \le \|f\|_{L^{p(\cdot)}(E)}^{p_-}$.
  Under the sole hypothesis $|E_\infty| = 0$ (without assuming $p_+ < \infty$), the lower bound
  $\|f\|_{L^{p(\cdot)}(E)}^{p_-} \le \rho_{p(\cdot), E}(f)$ for $\|f\|_{L^{p(\cdot)}(E)} = 1$
  can fail strictly, because $\rho_{p(\cdot), E}(f) = 1$ requires $p_+(E \setminus E_\infty) < \infty$
  (Proposition 2.8).
- **Counterexample**: `Papers.arxiv_2108_09514.mod_norm_ineq_false_of_measure_domInfSet_eq_zero`
  (in [VariablePrelim.lean](Papers/arxiv_2108_09514/VariablePrelim.lean))
  exhibits $E = (0, 1) \subseteq \mathbb{R}$, exponent $p(x) = 1/x$, and smooth test function
  $g(x) = 1 - x$, showing $|E_\infty| = 0$, $p_- = 1$, $\|g\|_{L^{p(\cdot)}(E)} = 1$, and
  $\rho_{p(\cdot), E}(g) \le 3/4 < 1 = \|g\|_{L^{p(\cdot)}(E)}^{p_-}$.
- **Formalization**: Assuming $p_+ < \infty$ (`domEssSup p E < ⊤`), all four modular–norm power
  inequalities hold in full (`Papers.arxiv_2108_09514.varLp_modular_norm_ineq`), and the
  normalized modular identity $\rho_{p(\cdot), E}(f / \|f\|_{L^{p(\cdot)}(E)}) = 1$ holds for
  every nontrivial $f \in L^{p(\cdot)}(E)$ (Proposition 2.8). This added
  hypothesis does not affect any downstream application in Sections 3–4, where $1 < p_- \le p_+ < \infty$
  is always in force.

## Source & Attribution

- **Title**: *Poincaré Inequalities and Neumann Problems for the Variable Exponent Setting*
- **Author(s)**: David Cruz-Uribe, Michael Penrod, Scott Rodney
- **Copyright**: Copyright © 2021 David Cruz-Uribe, Michael Penrod, Scott Rodney (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.09514 (`arXiv:2108.09514`, version `arXiv:2108.09514v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Covers the Section 2 background results (including the Banach, separability, and reflexivity
characterizations of variable Lebesgue spaces, measurable orthogonal matrix diagonalization, and
weighted/matrix-weighted function spaces), the degenerate variable-exponent Sobolev space
constructions $H_Q^{1, p(\cdot)}(v; E)$ and $\tilde{H}_Q^{1, p(\cdot)}(v; E)$, Minty's theorem for
reflexive separable Banach spaces, both directions of the main equivalence
(Theorem 1.8), the constant-exponent average equivalences
(Proposition 1.9 / Appendix A), and two compiled counterexamples with adjusted
formulations in `## Formalization Notes`, formalized in Lean 4 under standard Lean axioms.

## Module Structure

- [`ConstantExponent.lean`](Papers/arxiv_2108_09514/ConstantExponent.lean): constant-exponent weighted $L^p(v; E)$
  seminorms, weighted averages $f_{E, v}$ and $f_{E, w}$, average equivalence bounds (Proposition 1.9
  and Appendix A), the smooth counterexample refuting $K_3 = |E|/v(E)$, and the sharp constant
  $K_3' = |E|^{1 - 1/p} (\int_E v^p)^{1/p} / v(E)$.
- [`VariablePrelim.lean`](Papers/arxiv_2108_09514/VariablePrelim.lean): variable-exponent characterizations
  (Theorem 2.4, Proposition 2.8), counterexample under $|E_\infty| = 0$ and sharp $p_+ < \infty$
  repair for Proposition 2.7, variable-exponent Hölder and conjugate-power norm bounds
  (Theorems 2.6, 2.9), $\ell^1$–$\ell^2$–$\ell^\infty$ equivalences (Equation (2.2)), and measurable
  orthogonal diagonalization (Lemma 2.13).
- [`WeightedVarLp.lean`](Papers/arxiv_2108_09514/WeightedVarLp.lean): weighted variable Lebesgue spaces
  $L^{p(\cdot)}(v; E)$, isometric embedding into $L^{p(\cdot)}(E)$, completeness, separability,
  reflexivity (Theorem 2.5), and continuous weighted averages $f_{E, v}$.
- [`MatrixWeightedVarLp.lean`](Papers/arxiv_2108_09514/MatrixWeightedVarLp.lean): matrix-weighted variable Lebesgue spaces
  $\mathcal{L}_Q^{p(\cdot)}(E)$, eigenframe norm equivalence (Equation (2.4)), and Banach,
  separability, and reflexivity properties (Theorem 2.12).
- [`DegenerateSobolev.lean`](Papers/arxiv_2108_09514/DegenerateSobolev.lean): degenerate Sobolev spaces
  $H_Q^{1, p(\cdot)}(v; E)$ and mean-zero subspace $\tilde{H}_Q^{1, p(\cdot)}(v; E)$
  (Definition 2.15, Theorems 2.17, 2.19), density of
  $C^1(\overline{E}) \cap \tilde{H}_Q^{1, p(\cdot)}(v; E)$ (Lemma 2.20), Poincaré
  inequality on $\tilde{H}_Q^{1, p(\cdot)}(v; E)$ (Theorem 2.21), and Definitions
  1.2, 1.4, and 2.22.
- [`NeumannToPoincare.lean`](Papers/arxiv_2108_09514/NeumannToPoincare.lean): Section 3 proof of `neumann_implies_poincare`,
  including density extension of weak solutions and Lemma 3.1.
- [`PLaplacianContinuity.lean`](Papers/arxiv_2108_09514/PLaplacianContinuity.lean): local Lipschitz ($p \ge 2$) and
  Hölder ($1 < p \le 2$) continuity inequalities for the vector $p$-Laplacian nonlinearity.
- [`NeumannOperators.lean`](Papers/arxiv_2108_09514/NeumannOperators.lean): Section 4 operators $\Gamma_f$ (Definition 4.2)
  and $\mathcal{T}$ (Definition 4.4), weak-solution characterization, boundedness, monotonicity,
  and hemicontinuity (Lemmas 4.5–4.8).
- [`PoincareToNeumann.lean`](Papers/arxiv_2108_09514/PoincareToNeumann.lean): Section 4 proof of `poincare_implies_neumann`
  via almost coercivity (Lemma 4.9), Browder–Minty surjectivity (Theorem 4.1),
  and the regularity estimate (Lemma 4.11).
- [`MainTheorem.lean`](Papers/arxiv_2108_09514/MainTheorem.lean): main equivalence `poincare_iff_neumann`
  (Theorem 1.8) and two non-degenerate variable-exponent intended-domain witnesses
  (`variableExponent_neumann_witness_unitInterval`, `degenerateMatrix_hypotheses_witness_unitSquare`).
