# A Generalized Multivariable Newton Method (`arXiv:2103.14774v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in *"A Generalized Multivariable Newton Method"* by
Regina S. Burachik, Bethany I. Caldwell, and C. Yalçın Kaya (`arXiv:2103.14774v1`).

## Formalization Notes

The notes below record four minor statement and proof details encountered when formalizing
Regina S. Burachik, Bethany I. Caldwell, and C. Yalçın Kaya, *"A Generalized Multivariable Newton
Method"*, `arXiv:2103.14774v1` (`gnewton.tex`). Each item below
applies under the paper's standing assumptions and is accompanied by a verified two-dimensional
counterexample on `EuclideanSpace ℝ (Fin 2)` in `Papers/arxiv_2103_14774/Counterexamples.lean`.

---

### 1. Domain of $F := f \circ s^{-1}$ in Lemma 3.2 (`gnewton.tex` line 432)

- **Source statement**: Lemma 3.2 (Section 3, line 432) states that Assumptions
  $(H_0)$–$(H_3)$ imply Conditions (i)–(ii) of Theorem 3.1 for
  $F := f \circ s^{-1}$, $\tilde{x} := s(x^*)$, and $D := D_1 = B(x^*, r)$.
- **Observation**: Theorem 3.1 requires $D$ to be an open convex neighborhood of
  $\tilde{x} = s(x^*)$ on which $F$ is $C^1$. Under $(H_0)$–$(H_3)$, the point $s(x^*)$ need not lie
  in $D_1$, and the image $D_2 = s(D_1)$ need not be convex. As carried out in the proof of
  Lemma 3.2 on line 453, $D_2 = s(D_1)$ is open and contains $s(x^*)$, so one chooses an open ball
  $B(s(x^*), \delta) \subseteq D_2$ as the open convex domain on which Theorem 3.1 applies.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2103_14774.counterexample_lem32_domain_and_convexity`
    (`Counterexamples.lean`), using $f = \mathrm{id}$ and the polynomial diffeomorphism
    $s(x_0, x_1) = (x_0 + 1, x_1 + 4 x_0^2)$ on $D_1 = B(0, 2/5)$, satisfies $(H_0)$–$(H_3)$ while
    no open ball around $s(0) = (1, 0)$ is contained in $D_1$ and $s(D_1)$ is not convex.
  - Formalized statements: `Papers.arxiv_2103_14774.quadConv_transformed_of_bounds` and
    `Papers.arxiv_2103_14774.exists_quadConv_transformed` (`Convergence.lean`) apply Theorem 3.1
    on an open ball $B(s(x^*), \delta) \subseteq s(D_1)$.

---

### 2. Local Initialization Neighborhood in Theorem 3.2 (`gnewton.tex` lines 493–495)

- **Source statement**: Theorem 3.2 (Section 3, lines 493–495) states:
  *"With the notation of Definition 2.6, assume that $(H_0)$–$(H_3)$ hold. The
  sequence $(x^k)$ given by the rule (10) is well defined and converges quadratically to $x^*$."*
  Definition 2.6 specifies $x^k \in D_1 = B(x^*, r)$, whereas Theorem 3.1 and Lemma 3.2 restrict
  initial iterates to a smaller ball $B(s(x^*), \varepsilon)$.
- **Observation**: Assumptions $(H_0)$–$(H_3)$ on $D_1 = B(x^*, r)$ ensure local quadratic
  convergence for initial points $x^0$ in a sufficiently small ball $B(x^*, \delta) \subseteq D_1$
  mapped by $s$ into the convergence ball $B(s(x^*), \varepsilon)$ of Lemma 3.2, rather than for
  arbitrary $x^0 \in D_1$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2103_14774.counterexample_thm32_needs_local_init`
    (`Counterexamples.lean`), with $f(x_0, x_1) = (x_0 - 5 x_0^3, x_1)$ and $s = \mathrm{id}$ on
    $D_1 = B(0, 1/4)$, satisfies $(H_0)$–$(H_3)$, while $x^0 = (1/5, 0) \in D_1$ generates a
    period-2 cycle $(-1)^k (1/5, 0) \in D_1$ that does not converge to $0$.
  - Formalized statements: `Papers.arxiv_2103_14774.gen_convergence_of_bounds` and
    `Papers.arxiv_2103_14774.exists_ball_quadConv_genNewtonSeq` (`Convergence.lean`) quantify over
    an open initialization ball $B(x^*, \delta) \subseteq D_1$.

---

### 3. Squared Bi-Lipschitz Factor $L_1^2$ in the Proof of Theorem 3.2 (`gnewton.tex` line 525)

- **Source statement**: In the final display of the proof of Theorem 3.2 (Section 3, line 525),
  combining $\|x^{k+1} - x^*\| \le L_0 \eta \|s(x^k) - s(x^*)\|^2$ (line 521) with the lower
  bi-Lipschitz bound $L_1 \|s(x^k) - s(x^*)\| \le \|x^k - x^*\|$ of Remark 2.5
  is written with an un-squared denominator as
  $\|x^{k+1} - x^*\| \le \frac{L_0 \eta}{L_1} \|x^k - x^*\|^2$.
- **Observation**: Squaring $\|s(x^k) - s(x^*)\| \le L_1^{-1} \|x^k - x^*\|$ yields the factor
  $\frac{L_0 \eta}{L_1^2}$. When $L_1 < 1$, the un-squared constant $\frac{L_0 \eta}{L_1}$ can be
  strictly smaller than the actual quadratic error ratio arbitrarily close to $x^*$. This does not
  affect the qualitative conclusion of Theorem 3.2 that $(x^k)$ converges quadratically to $x^*$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2103_14774.counterexample_thm32_missing_sq_L1`
    (`Counterexamples.lean`), with $f(x_0, x_1) = (x_0 - x_0^2, x_1)$ and $s(x) = 4x$ on
    $D_1 = B(0, 1/8)$ ($L_0 = L_1 = 1/4$), satisfies $(H_0)$–$(H_3)$ and shows that every ball
    $B(0, \delta)$ contains $x^0 \neq 0$ with
    $\|x^1 - 0\| > \frac{L_0 \eta}{L_1} \|x^0 - 0\|^2$.
  - Formalized statement: `Papers.arxiv_2103_14774.gen_convergence_of_bounds`
    (`Convergence.lean`) establishes the quantitative estimate with constant `(L₀ * η) / L₁ ^ 2`.

---

### 4. Existence of the Asymptotic Error Constant $\lambda$ in Proposition 4.1 (`gnewton.tex` lines 541–551)

- **Source statement**: Proposition 4.1 (Section 4,
  lines 541–549) assumes $g \in C^2$, $g(x^*) = x^*$, and $J_g(x^*) = 0$, and states that the
  asymptotic error constant $\lambda$ of Definition 2.5 satisfies
  $\lambda = \frac{1}{2} \lim_{k \to \infty} \frac{\|T_g(\xi_1^k, \dots, \xi_n^k)_{(x^k - x^*, \dots, x^k - x^*)}\|}{\|x^k - x^*\|^2}$;
  line 551 remarks that $J_g(x^*) = 0$ implies quadratic convergence in the sense of Definition 2.5.
- **Observation**: For $g \in C^2$ with $g(x^*) = x^*$ and $J_g(x^*) = 0$, Taylor's theorem gives
  the unconditional identity $x^{k+1} - x^* = \frac{1}{2} T_g(\xi_1^k, \dots, \xi_n^k)_{(x^k - x^*, \dots, x^k - x^*)}$
  and a local $O$-quadratic bound $\|x^{k+1} - x^*\| \le C \|x^k - x^*\|^2$. However, in dimension
  $n \ge 2$ the ratio $\|x^{k+1} - x^*\| / \|x^k - x^*\|^2$ can oscillate along trajectories
  approaching $x^*$ along different directions, so existence of the limit
  $\lambda = \lim_{k \to \infty} \|x^{k+1} - x^*\| / \|x^k - x^*\|^2$ (with $x^k \neq x^*$) is an
  additional hypothesis on the sequence $(x^k)$, matching the phrasing of Theorem 4.1
  (line 692: *"Consider the asymptotic error constant $\lambda \ge 0$
  for the multivariate iterative method $x^{k+1} = g(x^k)$"*).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2103_14774.counterexample_prop41_oscillating_ratio`
    (`Counterexamples.lean`), with $g(x_0, x_1) = (x_1^2, 2 x_0^2)$ at $x^* = 0$, satisfies
    $g \in C^2$, $g(0) = 0$, and $J_g(0) = 0$, while in every ball $B(0, \delta)$ there is an
    initial point $x^0$ whose nonzero iterates converge to $0$ with
    $\|x^{k+1}\| / \|x^k\|^2$ alternating between $2$ and $1$.
  - Formalized statements: `Papers.arxiv_2103_14774.exists_ball_quadBound_fixedPointSeq` and
    `Papers.arxiv_2103_14774.exists_seq_hessianQuadVec_fixedPointSeq` (`ErrorBounds.lean`) prove
    the unconditional $O$-quadratic bound and segment Taylor identity, while
    `Papers.arxiv_2103_14774.exists_seq_tendsto_half_hessianQuadVec_div_norm_sq` and
    `Papers.arxiv_2103_14774.half_norm_muDiag_le_and_le_half_hessianDiagNorm` take
    `HasQuadraticErrorConstant` explicitly.

## Source & Attribution

- **Title**: *A Generalized Multivariable Newton Method*
- **Author(s)**: Regina S. Burachik, Bethany I. Caldwell, C. Yalçın Kaya
- **Copyright**: Copyright © 2021 Regina S. Burachik, Bethany I. Caldwell, C. Yalçın Kaya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.14774 (`arXiv:2103.14774v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

To solve a nonlinear system $f(x) = 0$ on $\mathbb{R}^n$, the paper introduces a family of
generalized multivariable Newton iterations parameterized by a local $C^1$-homeomorphism $s$:
$$x^{k+1} = s^{-1}\bigl(s(x^k) - J_s(x^k) [J_f(x^k)]^{-1} f(x^k)\bigr).$$
Under the change of variables $y^k = s(x^k)$, this iteration is conjugate to the classical
multivariable Newton method applied to the composite map $F := f \circ s^{-1}$.

- **Formalized mathematical scope**: Every mathematical definition, fact, remark, lemma,
  proposition, and theorem in Sections 1–4 of `arXiv:2103.14774v1` (`gnewton.tex`, lines 112–732) is
  formalized inside `namespace Papers.arxiv_2103_14774` on `EuclideanSpace ℝ (Fin n)` and
  `Matrix (Fin n) (Fin n) ℝ` (with the Euclidean $\ell_2$-operator norm) under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or `megatheorem`
  assumptions. In addition, `Counterexamples.lean` and `ErrorBounds.lean` formalize a concrete
  nonlinear exponential-transformation instance from Section 5.2
  (`exists_nonlinear_exp_genNewtonAssumptions`) and a non-degenerate two-dimensional witness with
  strict lower and upper asymptotic-error-constant bounds (`exists_strict_lambdaBounds_fin2`).
- **Empirical sections not containing formal theorems**: Section 5 (lines
  736–1439) and Section 6 (lines 1440–1460) consist of MATLAB Release 2019b numerical experiments
  (variable-precision estimates of $\lambda$, $10^6$-point randomized initial-guess tables, CPU
  timings, and iteration-count basin plots) and concluding discussion, with no numbered mathematical
  definitions, lemmas, propositions, or theorems.
- **Clarifications and counterexamples**: Four minor statement/proof clarifications in Section 3 and
  Section 4 (domain choice in Lemma 3.2, local initialization radius and squared bi-Lipschitz
  factor $L_1^2$ in Theorem 3.2, and explicit existence of the limit $\lambda$ in Proposition 4.1)
  are documented with two-dimensional counterexamples in `## Formalization Notes`.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2103_14774/Defs.lean` | Section 2 calculus, Euclidean gradients, Jacobian and coordinate Hessian matrices, operator-norm bounds (Lemma 2.1), local $C^1$-homeomorphisms, local inverses, and composite Jacobian formulas (Definitions 2.1–2.2, Remarks 2.1–2.2). |
| `Papers/arxiv_2103_14774/Assumptions.lean` | Section 2 coordinate Hessian tuples (Definition 2.3), symmetric matrix eigenvalues and spectral radius (Definition 2.4, Remark 2.3), Fact 2.1, convergence order (Definition 2.5), standing assumptions $(H_0)$–$(H_3)$, Remarks 2.4–2.5, and generalized Newton iterates (Definition 2.6). |
| `Papers/arxiv_2103_14774/Convergence.lean` | Section 3 composite-Newton conjugacy (Lemma 3.1), classical multivariable Newton quadratic convergence (Theorem 3.1), transformed Newton convergence (Lemma 3.2), and local quadratic convergence of the generalized Newton method (Theorem 3.2). |
| `Papers/arxiv_2103_14774/ErrorBounds.lean` | Section 4 coordinatewise Taylor representation (Proposition 4.1), spectral vectors $\mu$ and $\rho$ and their continuity (Definition 4.1, Remarks 4.1–4.2), Rayleigh-quotient inequalities (Proposition 4.2), spectral bounds on $\lambda$ (Theorem 4.1), vanishing Jacobian of the generalized Newton step at $x^*$, and strict 2D witness. |
| `Papers/arxiv_2103_14774/Counterexamples.lean` | Nonlinear exponential-transformation verification (`exists_nonlinear_exp_genNewtonAssumptions`) and two-dimensional counterexamples accompanying `## Formalization Notes`. |

## Source-to-Lean Correspondence

| Paper item (`gnewton.tex`) | Key Lean declarations (`Papers.arxiv_2103_14774`) |
|:--- |:--- |
| Definition 2.1 | `coordFun`, `coordGrad`, `jacobianMatrix`, `coordHessian`, `coordHessian_isSymm`, `continuousAt_coordHessian` |
| Lemma 2.1 | `quadFormVec`, `opNormVec`, `norm_quadFormVec_le` |
| Definition 2.2 | `IsC0On`, `IsC1On`, `IsHomeomorphOn`, `IsC1HomeomorphOn`, `localInv`, `IsLipschitzOn` |
| Remark 2.1 | `IsC1HomeomorphOn.isUnit_jacobianMatrix`, `IsC1HomeomorphOn.isOpen_image`, `IsC1HomeomorphOn.isC1On_localInv`, `IsC1HomeomorphOn.jacobianMatrix_inv` |
| Remark 2.2 | `isC1On_comp_localInv`, `jacobianMatrix_comp_localInv`, `isUnit_jacobianMatrix_comp_localInv`, `jacobianMatrix_comp_localInv_inv` |
| Definition 2.3 | `hessianTuple`, `hessianDiag`, `hessianQuadVec`, `hessianQuadVec_const`, `hessianTupleNorm`, `hessianDiagNorm`, `norm_hessianQuadVec_const_le` |
| Definition 2.4 & Remark 2.3 | `symmEigenvalues`, `symmMinEigenvalue`, `symmMaxEigenvalue`, `symmSpectralRadius`, `norm_eq_symmSpectralRadius`, `hessianTupleNorm_eq_sqrt_sum_symmSpectralRadius_sq` |
| Fact 2.1 | `sq_bounds_of_nonneg`, `sq_bounds_of_nonpos`, `sq_bounds_of_neg_pos` |
| Definition 2.5 | `ConvergesWithOrder`, `ConvergesQuadraticallyWith`, `HasQuadraticErrorConstant` |
| Assumptions $(H_0)$–$(H_3)$, Remarks 2.4 & 2.5 | `AssumptionH0`, `AssumptionH1`, `AssumptionH2`, `AssumptionH3`, `GenNewtonAssumptions`, `exists_jacobian_norm_bounds`, `exists_localInv_bilipschitz_ball` |
| Definition 2.6 | `fixedPointSeq`, `genNewtonStep`, `genNewtonSeq` |
| Lemma 3.1 | `newtonStep`, `newtonSeq`, `s_genNewtonStep_eq_newtonStep`, `s_genNewtonSeq_eq_newtonSeq` |
| Theorem 3.1 | `exists_ball_quadConv_newtonSeq` |
| Lemma 3.2 | `transformedEta`, `quadConv_transformed_of_bounds`, `exists_quadConv_transformed` |
| Theorem 3.2 | `gen_convergence_of_bounds`, `exists_ball_quadConv_genNewtonSeq` |
| Proposition 4.1 | `exists_segment_hessianQuadVec_eq`, `exists_ball_quadBound_fixedPointSeq`, `exists_seq_hessianQuadVec_fixedPointSeq`, `exists_seq_tendsto_half_hessianQuadVec_div_norm_sq` |
| Definition 4.1 & Remarks 4.1–4.2 | `symmMu`, `symmMu_eq_ite_min_abs`, `muTuple`, `muDiag`, `rhoTuple`, `rhoDiag`, `hessianTupleNorm_eq_norm_rhoTuple`, `continuousAt_rhoTuple`, `continuousAt_muTuple` |
| Proposition 4.2 | `symmMu_sq_le_rayleigh_sq_and_le_symmSpectralRadius_sq`, `muTuple_sq_le_hessian_rayleigh_sq_and_le_rhoTuple_sq`, `norm_muTuple_le_div_norm_sq_and_le_hessianTupleNorm` |
| Theorem 4.1 | `half_norm_muDiag_le_and_le_half_hessianDiagNorm`, `half_norm_muDiag_le_and_le_half_norm_rhoDiag`, `jacobianMatrix_genNewtonStep_eq_zero`, `genNewtonSeq_lambda_bounds` |
