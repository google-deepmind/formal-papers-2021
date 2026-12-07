# A Dynamical Approach to Quasi-Analytic Type Problems (`arXiv:2103.16343v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ali Taghavi, *"A Dynamical approach to Quasi-Analytic type Problems"* (`arXiv:2103.16343v2`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Ali Taghavi, *"A Dynamical approach to Quasi-Analytic type Problems"*, `arXiv:2103.16343v2` (*Mathematics and computational science*, Volume 2, Issue 2, Spring 2021, Pages 39–43; `main.tex`).

### 1. Misprinted Right-Hand Side `c|x|` for `c|f(x)|` in the Radial Example and `G.S.` Operator Section (`main.tex`, lines 47, 123, 126, 141, 148)

- **Locations**:
  - `main.tex`, line 47 (Example).
  - `main.tex`, lines 123, 126, 141, 148 (Section "Discussions and further Reseaches", including the definition of a `G.S.` operator and the claims that $D(f) = x f'(x)$ and $D(f) = \sum_{i=1}^n P_i \partial_i f$ are `G.S.` operators at $0$).
- **Printed statements**:
  > Line 47: Let $f : \mathbb{R}^n \to \mathbb{R}$ be a smooth function which is flat at $0$. Assume that $\left|\sum_{i=1}^n x_i \frac{\partial f}{\partial x_i}\right| \le c|x|$. Then $f(x) = 0, \forall x \in \mathbb{R}^n$.
  >
  > Line 126: We say that $D$ is a $G.S.$ operator at point $p$ if for every flat function locally defined around $p$ which satisfies $|D(f)(x)| \le c|x|$ then $f$ must vanish identically in a neighborhood around $p$.
- **Note**: In each of these inequalities, the right-hand side is printed as $c|x|$ instead of $c|f(x)|$ (compare Theorem 1 on line 37, Theorem 2 on line 44, and Remark 1 on line 83, all of which write $c|f(x)|$, as well as Remark 2 on line 141 noting that the inequality is stronger than sup-norm boundedness of $D$). With the literal right-hand side $c|x|$, both the radial Example (line 47) and the `G.S.` operator claim for $D(f)(x) = \sum_{i=1}^n x_i \partial_i f(x)$ (line 126, including $n = 1$) fail: any smooth flat radial function whose radial derivative is $O(\|x\|)$ satisfies the literal inequality without vanishing on any neighborhood of $0$.
- **Formalized counterexample**: `Papers.arxiv_2103_16343.counterexample_printed_example_bound` (`Papers/arxiv_2103_16343/MultiDim.lean`) constructs, for every $n \ge 1$, the smooth function
  $$f(x) = \mathrm{expNegInvGlue}(\|x\|^2) = \begin{cases} 0 & \text{if } x = 0, \\ \exp(-\|x\|^{-2}) & \text{if } x \neq 0 \end{cases}$$
  on `EuclideanSpace ℝ (Fin n)`, proves that $f \in C^\infty(\mathbb{R}^n)$ is flat at $0$ (`ContDiff.IsFlatAt f 0`), proves that
  $$\left|\sum_{i=1}^n x_i \frac{\partial f}{\partial x_i}(x)\right| = \begin{cases} 0 & \text{if } x = 0, \\ 2 \|x\|^{-2} \exp(-\|x\|^{-2}) \le 4 \|x\| & \text{if } x \neq 0 \end{cases}$$
  for all $x \in \mathbb{R}^n$, proves that $f$ does not vanish on any neighborhood of $0$ (`¬ (f =ᶠ[𝓝 0] 0)`), and exhibits $f(e_0) = e^{-1} \neq 0$.
- **Amended theorems**:
  - `Papers.arxiv_2103_16343.example_radial_vanishing` (`Papers/arxiv_2103_16343/MultiDim.lean`) proves the radial Example under $\left|\sum_{i=1}^n x_i \frac{\partial f}{\partial x_i}(x)\right| \le c |f(x)|$.
  - `Papers.arxiv_2103_16343.IsGSOperatorAt` (`Defs.lean`, defined on arbitrary manifolds modeled via `ModelWithCorners ℝ E H` and `ChartedSpace H M`, with model-space specialization `isGSOperatorAt_modelSpace_iff`), `isGSOperatorAt_oneDim_radial` (`OneDim.lean`), `isGSOperatorAt_of_isHyperbolicSink`, and `isGSOperatorAt_of_isHyperbolicSource` (`MultiDim.lean`) formalize the `G.S.` operator definition and theorems under $|D(f)(x)| \le c |f(x)|$.

### 2. Minor Proof-Exposition Typos (`main.tex`, lines 98 and 113–119)

The statements of Theorem 1 (lines 35–37) and Theorem 2 (lines 43–44) are mathematically valid as printed, while their informal proofs contain minor typographical slips corrected in the Lean proofs:

- **Proof of Theorem 1, line 98**: For $u(t) = f(x e^t)$ on $[0, \ln(\delta/x)]$, the upper endpoint $t = \ln(\delta/x)$ is once printed as $t = \delta/x$, and the constant $f(\delta)/\delta^C$ in $f(x) \ge (f(\delta)/\delta^C) x^C$ is printed as $(f(\delta)/\delta)^C$. `Papers.arxiv_2103_16343.stoica_vanishing_of_flat` (`Papers/arxiv_2103_16343/OneDim.lean`) uses the exact endpoint `Real.log (δ / x)` and constant `f δ / δ ^ k`.
- **Proof of Theorem 2, lines 113–119**: Line 113 prints $|\phi_t(x)| \le \theta e^{\lambda t} |x|$ (missing the minus sign from Theorem 3, line 72, which is restored in line 114 as $e^{-\lambda t}$); when substituting the local sink estimate $\|\phi_t(q)\| \le \theta e^{-\lambda t} \|q\|$ into $f(q) e^{-c t} \le f(\phi_t(q))$, the prefactor $\theta > 0$ is omitted in the intermediate step; and line 119 writes "$t$ goes to $-\infty$" (for $\phi_t(q) \to 0$ as $t \to +\infty$, whereas $\psi_t(q) = \phi_{-t}(q) \to 0$ as $t \to -\infty$) and "proof of Theorem 3" for Theorem 2. `Papers.arxiv_2103_16343.multidim_vanishing_of_flat` (`Papers/arxiv_2103_16343/MultiDim.lean`) retains the exact factor $\theta > 0$ and takes $t \to +\infty$.

## Source & Attribution

- **Title**: *A Dynamical approach to Quasi-Analytic type Problems*
- **Author(s)**: Ali Taghavi
- **Copyright**: Copyright © 2021 Ali Taghavi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.16343v2 (`arXiv:2103.16343v2`); *Mathematics and computational science*, Volume 2, Issue 2, Spring 2021, Pages 39–43
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled Results Formalized**: Every definition, preliminary lemma, theorem, remark, and example in `main.tex` is formalized in `Papers/arxiv_2103_16343/` with zero `sorry`s:
  - Differential Grönwall inequality (`Gronwal Inequality`), right-isolated zeros, and Taghavi's dynamical proof (`Proof of Theorem 1`) of Stoica's 1D vanishing theorem (Theorem 1) and Remark 1.
  - Multivariable flatness equivalences (Eq. (1), `main.tex`, line 61), recalled 1-to-1 in `Papers.arxiv_2103_16343` from `PaperLib.Analysis.Calculus.Flatness`.
  - ODE uniqueness and local Picard–Lindelöf existence (Eq. (2)), local exponential contraction with full forward uniqueness near a hyperbolic sink (Theorem 3), general strict Lyapunov asymptotic stability (`main.tex`, line 77) and Lyapunov ball global forward stability, the multi-dimensional `G.S.` operator theorem at a hyperbolic sink or source (Section 3, line 126), and the multi-dimensional flat-function vanishing theorem (Theorem 2).
  - The radial Example (`main.tex`, lines 46–48) and the `G.S.` operator claims (`main.tex`, line 126) are proved under the intended bound $\lvert D(f)(x) \rvert \le c \lvert f(x) \rvert$, and the literal printed inequality $\lvert \sum_{i=1}^n x_i \partial_i f(x) \rvert \le c \lvert x \rvert$ (also repeated at lines 123, 126, 141, 148) is refuted globally and on every neighborhood of $0$ by `Papers.arxiv_2103_16343.counterexample_printed_example_bound` (see `## Formalization Notes`).
  - Intended-domain non-vacuity and sharpness witnesses (`witness_gronwall_inequality`, `witness_exists_right_isolated_zero_Icc`, `witness_quasianalyticClass_exp`, `sharpness_stoica_not_flat`, `witness_multidim_rotational_source`).
- **Open Research Proposals**: The open classification proposals and functional-analytic questions in `main.tex`, lines 127–153 (such as classifying Riemannian manifolds whose Laplacian is a `G.S.` operator or invariant subspaces of $V = \{f \in C^\infty([0, 1]) \mid f \text{ is flat at } 0\}$, defined as `flatSmoothIcc`) are stated as open questions in the source paper and are not asserted as theorems.

## Module Map

- `Papers/arxiv_2103_16343/Defs.lean`: quasi-analytic classes (using within-interval derivatives `iteratedDerivWithin`), right-isolated zeros, semi-orbits and time-reversal on Mathlib's canonical `IsIntegralCurveOn`, hyperbolic sinks and sources, Jacobian eigenvalue equivalence, the derivational operator `X.f`, strict Lyapunov functions, manifold-general `G.S.` operators (`IsGSOperatorAt`, `isGSOperatorAt_modelSpace_iff`), flatness equivalence recalls (Eq. (1)), and `flatSmoothIcc`.
- `Papers/arxiv_2103_16343/OneDim.lean`: differential Grönwall inequality (`gronwall_inequality`, `gronwall_const`), right-isolated zero existence (`exists_right_isolated_zero_Icc`), Theorem 1 (`stoica_vanishing_of_flat`), Remark 1 (`stoica_vanishing_dynamical`), the 1D radial `G.S.` operator (`isGSOperatorAt_oneDim_radial`), and 1D non-vacuity/sharpness witnesses.
- `Papers/arxiv_2103_16343/HyperbolicSink.lean`: autonomous ODE uniqueness (`eqOn_of_isIntegralCurveOn_Icc`), local Picard–Lindelöf existence (`exists_isIntegralCurveOn_Icc_of_lipschitzOn`), linear exponential decay (`hyperbolicSink_exists_exp_opNorm_bound`), and Theorem 3 (`hyperbolicSink_exists_exp_decay`) with full forward uniqueness.
- `Papers/arxiv_2103_16343/Lyapunov.lean`: general strict Lyapunov asymptotic stability (`isLyapunovFunction_exists_asymp_stable_flow`) and Lyapunov ball global forward flow (`lyapunov_ball_exists_forward_flow`), both with forward uniqueness.
- `Papers/arxiv_2103_16343/MultiDim.lean`: multi-dimensional `G.S.` operator theorems (`isGSOperatorAt_of_isHyperbolicSink`, `isGSOperatorAt_of_isHyperbolicSource`), Theorem 2 (`multidim_vanishing_of_flat`), repaired Example (`example_radial_vanishing`), formalization note counterexample (`counterexample_printed_example_bound`), and the 2D rotational-source witness (`witness_multidim_rotational_source`).
- `PaperLib/Analysis/Calculus/Flatness.lean`: reusable flat-function predicates (`ContDiff.IsFlatAt`, `ContDiff.IsTaylorFlatAt`) and Taylor/partial-derivative characterizations (Eq. (1), `main.tex`, line 61).

## Source-to-Lean Correspondence

| Source (`main.tex`) | Lean Declaration (`Papers.arxiv_2103_16343.*`) |
|:--- |:--- |
| Quasi-analytic class $C(\{m_n\})$ (line 32) | `quasianalyticClass`, `IsQuasianalyticClass` (`Defs.lean`); `witness_quasianalyticClass_exp` (`OneDim.lean`) |
| Theorem 1 (lines 35–37) & Proof of Theorem 1 (lines 87–100) | `exists_right_isolated_zero_Icc`, `stoica_vanishing_of_flat`, `sharpness_stoica_not_flat` (`OneDim.lean`) |
| Theorem 2 (lines 43–44) & Proof of Theorem 2 (lines 104–119) | `multidim_vanishing_of_flat`, `witness_multidim_rotational_source` (`MultiDim.lean`) |
| Example (lines 46–48) | `example_radial_vanishing` (repair), `counterexample_printed_example_bound` (counterexample) (`MultiDim.lean`) |
| Gronwal Inequality (lines 55–57) | `gronwall_inequality`, `gronwall_const`, `witness_gronwall_inequality` (`OneDim.lean`) |
| Flat functions and Eq. (1) (lines 60–61) | `isFlatAt_iff_tendsto_div_pow`, `isFlatAt_iff_coordinateDeriv_eq_zero`, `forall_coordinateDeriv_eq_zero_iff_tendsto_div_pow` (`Defs.lean`, recalling `PaperLib.Analysis.Calculus.Flatness`) |
| ODE trajectories, orbits, singularities, hyperbolic sinks/sources, Eq. (2) (line 68) | `orbit`, `forwardSemiOrbit`, `negativeSemiOrbit`, `isIntegralCurveOn_neg_field`, `IsSingularity`, `IsHyperbolicSink`, `IsHyperbolicSource`, `isHyperbolicSource_iff_neg_isHyperbolicSink`, `hasEigenvalue_jacobianMatrix_iff` (`Defs.lean`); `eqOn_of_isIntegralCurveOn_Icc`, `exists_isIntegralCurveOn_Icc_of_lipschitzOn` (`HyperbolicSink.lean`) |
| Theorem 3 (lines 69–73) | `hyperbolicSink_exists_exp_opNorm_bound`, `hyperbolicSink_exists_exp_decay` (`HyperbolicSink.lean`) |
| Derivational operator $X.f$ (line 75) | `derivationalOp`, `derivationalOp_eq_fderiv`, `hasDerivWithinAt_comp_integralCurve`, `hasDerivAt_comp_integralCurve` (`Defs.lean`) |
| Lyapunov functions & asymptotic stability (lines 77 & 105) | `IsLyapunovFunction`, `derivationalOp_norm_sq` (`Defs.lean`); `isLyapunovFunction_exists_asymp_stable_flow`, `lyapunov_ball_exists_forward_flow` (`Lyapunov.lean`) |
| Remark 1 (lines 79–85) | `stoica_vanishing_dynamical` (`OneDim.lean`) |
| `G.S.` operators on smooth manifolds and at 1D/multi-dimensional hyperbolic sinks/sources (line 126) | `IsGSOperatorAt`, `isGSOperatorAt_modelSpace_iff` (`Defs.lean`); `isGSOperatorAt_oneDim_radial` (`OneDim.lean`); `isGSOperatorAt_of_isHyperbolicSink`, `isGSOperatorAt_of_isHyperbolicSource`, `counterexample_printed_example_bound` (`MultiDim.lean`) |
| Flat smooth space $V \subset C^\infty([0, 1])$ in Remark 2 (line 143) | `flatSmoothIcc` (`Defs.lean`) |
