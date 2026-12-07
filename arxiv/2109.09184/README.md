# Formalization of `arXiv:2109.09184v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ridha Moussa and James Tipton, *A Unified Approach to Computing the Zeros of Classical Orthogonal Polynomials* (`arXiv:2109.09184v1`).

## Formalization Notes

All citations below refer to the compiled source `body.tex` of `arXiv:2109.09184v1` (*A Unified Approach to Computing the Zeros of Classical Orthogonal Polynomials*, Ridha Moussa and James Tipton). Because `main.tex` declares a shared `[thm]` counter for `lem` and `prop`, the compiled theorem numbering is **Lemma 1** (`body.tex:31`), **Proposition 2** (`body.tex:52`, internally cited as "Proposition 1" at `body.tex:80, 117, 157`), and **Lemmas 3–8** (`body.tex:90, 103, 129, 141, 167, 179`). Each discrepancy below is accompanied by compiling Lean 4 counterexamples or parameter guards on the paper's actual polynomial and variational domains, together with the verified amended results.

---

### 1. Transposed Parameters in the Jacobi Equilibrium Statement (`body.tex:80`)

#### Compiled source statement
In the Jacobi Polynomials subsection (`body.tex:73–84`, `arXiv:2109.09184v1`), the paper writes the Jacobi differential equation for $P_n^{(\alpha,\beta)}(x)$ (`body.tex:77`) and then states at `body.tex:80`:

> "Denote the $n$ distinct zeros of $P_n^{(\beta,\alpha)}(x)$ by $x_1, \dots, x_n$. Let $a = -1$, $b = 0$, $c = 1$, $\mu = -(\alpha+\beta+2)$, and $\nu = \beta-\alpha$. By Proposition 1, we see that the zeros must satisfy ... $\frac{\frac{1}{2}(\alpha+1)}{x_k - 1} + \frac{\frac{1}{2}(\beta+1)}{x_k + 1} + \sum_{j \in J_k} \frac{1}{x_k - x_j} = 0$ (4)."

(Here "Proposition 1" refers to **Proposition 2** at `body.tex:52`.)

#### Explanation
With $\alpha, \beta > -1$, the differential equation at `body.tex:77` is satisfied by $P_n^{(\alpha,\beta)}$, whereas $P_n^{(\beta,\alpha)}(x) = (-1)^n P_n^{(\alpha,\beta)}(-x)$ swaps the boundary weights at $+1$ and $-1$. Consequently, the zeros of $P_n^{(\beta,\alpha)}$ satisfy Eq. `(4)` with $(\alpha, \beta)$ only when $\alpha = \beta$. For degree $n = 1$ and the paper's own Section 4 parameters $\alpha = 1/4$ and $\beta = 1/8$, the unique root of $P_1^{(1/8, 1/4)}(x)$ is $x_0 = 1/19 \in (-1, 1)$, whereas evaluating Eq. `(4)` for $(\alpha, \beta) = (1/4, 1/8)$ at $x_0 = 1/19$ yields a nonzero residual.

#### Lean counterexamples and repair (`Papers/arxiv_2109_09184/Examples.lean`, `Papers/arxiv_2109_09184/Jacobi.lean`)
* **General $n = 1$ equivalence (`Examples.lean`)**: `Papers.arxiv_2109_09184.jacobiEquilibriumSystem_swapped_one_eq_zero_iff` proves that for all `-1 < α` and `-1 < β`, `jacobiEquilibriumSystem α β 1 (jacobiZero β α 1) = 0 ↔ α = β`.
* **Concrete counterexample using Section 4 parameters (`Examples.lean`)**: `Papers.arxiv_2109_09184.jacobi_swapped_param_counterexample` proves that for `α = 1/4 > -1` and `β = 1/8 > -1`, `jacobiZero (1/8) (1/4) 1 0 = 1/19` is a root of `jacobiPoly ℝ (1/8) (1/4) 1` in `jacobiDomain 1` satisfying `jacobiEquilibriumSystem (1/4) (1/8) 1 (jacobiZero (1/8) (1/4) 1) ≠ 0`, while `jacobiZero (1/4) (1/8) 1 0 = -1/19` satisfies `jacobiEquilibriumSystem (1/4) (1/8) 1 (jacobiZero (1/4) (1/8) 1) = 0`.
* **Amended theorems (`Jacobi.lean`)**: `Papers.arxiv_2109_09184.jacobiPoly_roots_satisfy_equilibrium` and `Papers.arxiv_2109_09184.jacobiZero_satisfies_equilibrium` establish Eq. `(4)` for the zeros of `Polynomial.jacobiPoly ℝ α β n` (`P_n^{(\alpha,\beta)}`).

---

### 2. Off-Diagonal Hessian Sign, Summation, and Negative-Definiteness Argument (`body.tex:108–112, 146–150, 184–188`)

#### Compiled source statements
In the proofs of **Lemma 4** (Jacobi, `body.tex:103–113`, specifically lines `108–112`), **Lemma 6** (Hermite, `body.tex:141–151`, specifically lines `146–150`), and **Lemma 8** (generalized Laguerre, `body.tex:179–189`, specifically lines `184–188`)—uniqueness of the critical point of $\ln f$ via concavity on $D_n$ (`arXiv:2109.09184v1`)—each proof states for $i \neq j$:

$$\frac{\partial^2 \ln(f)}{\partial x_i \partial x_j} = -\sum_{j \in J_k} \frac{1}{(x_i - x_j)^2} < 0,$$

and concludes:

> "The Hessian is clearly diagonally dominant, and since the entries are all negative, it must also be negative definite."

#### Explanation
For every $i \neq j$ and every $x \in D_n$, the only term in $\ln f(x)$ depending on both $x_i$ and $x_j$ is $\ln |x_i - x_j|$, whose mixed second partial derivative is

$$\frac{\partial^2 \ln(f)}{\partial x_i \partial x_j} = +\frac{1}{(x_i - x_j)^2} > 0,$$

with no summation over $j \in J_k$ and with a positive (rather than negative) sign. Thus the off-diagonal Hessian entries are strictly positive rather than negative. The negative definiteness of $\nabla^2 \ln(f)$ nevertheless remains true on $D_n$: $-\nabla^2 \ln(f)$ is real symmetric, has strictly positive diagonal entries exceeding the sum of its off-diagonal entry magnitudes in every row (strict row diagonal dominance), and is therefore positive definite.

#### Lean counterexamples and repair (`Papers/arxiv_2109_09184/Concavity.lean`, `Jacobi.lean`, `Hermite.lean`, `Laguerre.lean`, `Examples.lean`)
* **General off-diagonal Hessian positivity (`Examples.lean`)**:
  - `Papers.arxiv_2109_09184.fderiv_fderiv_jacobiLogObj_single_pos`: for all `-1 < α`, `-1 < β`, `x ∈ jacobiDomain n`, and `i ≠ j`, the mixed second Fréchet derivative `fderiv ℝ (fderiv ℝ (jacobiLogObj α β n)) x (Pi.single i 1) (Pi.single j 1)` equals `((x i - x j) ^ 2)⁻¹` and is strictly positive.
  - `Papers.arxiv_2109_09184.fderiv_fderiv_hermiteLogObj_single_pos`: for all `x ∈ strictMonoSet n` and `i ≠ j`, the mixed second Fréchet derivative of `hermiteLogObj n` equals `((x i - x j) ^ 2)⁻¹ > 0`.
  - `Papers.arxiv_2109_09184.fderiv_fderiv_laguerreLogObj_single_pos`: for all `α : ℝ`, `x ∈ laguerreDomain n`, and `i ≠ j`, the mixed second Fréchet derivative of `laguerreLogObj α n` equals `((x i - x j) ^ 2)⁻¹ > 0`.
* **Concrete degree-2 witnesses (`Examples.lean`, `Hermite.lean`)**: `jacobi_hessian_offDiag_pos_witness` (at `jacobiZero 0 0 2`), `hermite_hessian_offDiag_pos_witness` (at `hermiteZero 2`), and `laguerre_hessian_offDiag_pos_witness` (at `genLaguerreZero 0 2`) exhibit strictly positive `(0, 1)` mixed second partial derivatives on actual polynomial zeros.
* **Amended concavity and definiteness (`Concavity.lean`, `Jacobi.lean`, `Hermite.lean`, `Laguerre.lean`)**: `Papers.arxiv_2109_09184.isStrictlyRowDiagDominant_separatedHessian` and `Papers.arxiv_2109_09184.posDef_separatedHessian` establish that `-∇²(ln f) = separatedHessian x d` is symmetric, strictly row diagonally dominant, and positive definite for positive weights `d > 0`, yielding `strictConcaveOn_jacobiLogObj`, `strictConcaveOn_hermiteLogObj`, `strictConcaveOn_laguerreLogObj`, and the unique critical-point and global-extremum characterizations.

---

### 3. Omitted Classical Parameter Condition $-1 < \alpha$ for Generalized Laguerre Polynomials (`body.tex:155`)

#### Compiled source statement
In the Laguerre Polynomials subsection (`body.tex:153–189`, `arXiv:2109.09184v1`), unlike the Jacobi subsection (which explicitly states $\alpha, \beta > -1$ at `body.tex:73`), the text introduces $L_n^{(\alpha)}(x)$ at `body.tex:155` without stating the standing classical orthogonality condition $-1 < \alpha$.

#### Explanation
The hypothesis $-1 < \alpha$ is required for the equilibrium, global-maximum, strict-concavity, and **Lemma 8** uniqueness results on $D_n = \{0 < x_1 < \cdots < x_n < \infty\}$:
* At $\alpha = -1$ and $n = 1$, $\ln f(x_1) = -\frac{1}{2} x_1$ has derivative $-\frac{1}{2} \neq 0$ everywhere, so no critical point exists in $D_1$.
* At $\alpha = -3$ and $n = 1$, $\ln f(x_1) = -\ln x_1 - \frac{1}{2} x_1$ has second derivative $+1/x_1^2 > 0$, so the objective is strictly convex rather than strictly concave on $D_1$.

#### Lean formalization (`Papers/arxiv_2109_09184/Laguerre.lean`)
While **Lemma 7** (`fderiv_laguerreLogObj_eq_zero_iff` and `fderiv_laguerreEnergyObj_eq_zero_iff`) holds for arbitrary `α : ℝ`, the formalization explicitly supplies the classical guard `-1 < α` in `Papers.arxiv_2109_09184.genLaguerreZero_satisfies_equilibrium`, `Papers.arxiv_2109_09184.exists_isMaxOn_laguerreEnergyObj`, `Papers.arxiv_2109_09184.strictConcaveOn_laguerreLogObj`, and `Papers.arxiv_2109_09184.genLaguerreZero_unique_critical_and_maximizer`.

## Source & Attribution

- **Title**: *A Unified Approach to Computing the Zeros of Classical Orthogonal Polynomials*
- **Author(s)**: Ridha Moussa, James Tipton
- **Copyright**: Copyright © 2021 Ridha Moussa, James Tipton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.09184 (`arXiv:2109.09184v1`); arXiv math.CA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized theorems and proofs compile **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized**:
  - Section 1 Sturm–Liouville ODEs and whole-line weight orthogonality bridges for Jacobi (`-1 < α, β`), physicists' Hermite, and generalized Laguerre (`-1 < α`) polynomials (`Examples.lean`).
  - Section 2 logarithmic derivative identities `(1)`–`(2)`, partial-fraction decomposition `(3)`, **Lemma 1** (`body.tex:31`), and **Proposition 2** (`body.tex:52`, internally cited as "Proposition 1" at `body.tex:80, 117, 157`) equilibrium equations (`Method.lean`).
  - Shared ordered-configuration calculus, logarithmic repulsion Hessian, strict row diagonal dominance and positive-definiteness of `separatedHessian`, and separated strict convexity/concavity (`Concavity.lean`).
  - Variational equilibrium equivalence (**Lemmas 3, 5, and 7** at `body.tex:90, 129, 167`), global maximum attainment on the ordered open domain, strict concavity (**Lemmas 4, 6, and 8** at `body.tex:103, 141, 179`), and unique characterization of polynomial zeros as the unique critical point and global optimizer for Jacobi (`Jacobi.lean`), physicists' Hermite (`Hermite.lean`), and generalized Laguerre (`Laguerre.lean`) polynomials.
  - Section 4 Newton-system Jacobian invertibility, unique Newton step solvability, all seven polynomial specializations (General Jacobi `α = 1/4, β = 1/8`, Chebyshev 1st kind `α = β = -1/2`, Gegenbauer `λ = 3/4` / `α = β = 1/4`, Legendre `α = β = 0`, Classical Laguerre `α = 0`, General Laguerre `α = 1`, and Hermite), `n ≥ 2` joint non-vacuity witnesses (`n = 2`, `n = 20`, `n = 25`), and formalization notes counterexamples (`Examples.lean`).
- **Outside formalization scope**:
  - Section 3 historical and literature survey prose (`body.tex:191–208`) summarizing external papers on Freud weights, general electrostatic models, and quasi-orthogonal polynomials.
  - Section 4 floating-point numerical error estimates and 30-iteration Newton numerical tables (`body.tex:215–302`, `CSV/*.csv`).
  - Section 5 concluding remarks on future work (`body.tex:304–307`).

## Section-to-Module Mapping

| Source Location (`body.tex`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`body.tex:6–18`): ODEs & whole-line orthogonality | `Papers/arxiv_2109_09184/Examples.lean` | `jacobiWeightFull`, `jacobi_ode_and_orthogonality`, `hermite_ode_and_orthogonality`, `laguerreWeightFull`, `laguerre_ode_and_orthogonality` |
| Section 2 (`body.tex:20–69`): Eq. `(1)`–`(3)`, Lemma 1, Proposition 2 | `Papers/arxiv_2109_09184/Method.lean` | `factoredRealPoly`, `eval_deriv_div_eval_eq_sum`, `eval_secondDeriv_div_eval_eq_double_sum`, `linear_mul_deriv_div_eval`, `quadratic_mul_secondDeriv_div_eval`, `tendsto_sturmLiouville_residue`, `sturmLiouville_zeros_eq`, `sturmLiouville_zeros_eq_of_roots` |
| Section 2–3 shared concavity & Hessian definiteness | `Papers/arxiv_2109_09184/Concavity.lean` | `strictMonoSet`, `logRepulsionSum`, `repulsionHessianMatrix`, `separatedHessian`, `posDef_separatedHessian`, `separatedHessian_invertible`, `unique_min_of_strictConvexOn`, `separatedLogRepulsion_strictConvexOn` |
| Jacobi subsection (`body.tex:71–113`, line `213`): Eq. `(4)`, Lemmas 3–4 | `Papers/arxiv_2109_09184/Jacobi.lean` | `jacobiDomain`, `jacobiEnergyObj`, `jacobiLogObj`, `jacobiEquilibriumSystem`, `jacobi_equilibrium_iff`, `jacobiZero_satisfies_equilibrium`, `exists_isMaxOn_jacobiEnergyObj`, `fderiv_jacobiLogObj_eq_zero_iff`, `strictConcaveOn_jacobiLogObj`, `jacobiZero_unique_critical_and_maximizer`, `jacobiEquilibriumSystem_jacobian_invertible` |
| Hermite subsection (`body.tex:115–151`, line `213`): Eq. `(5)`, Lemmas 5–6 | `Papers/arxiv_2109_09184/Hermite.lean` | `hermiteEnergyObj`, `hermiteLogObj`, `hermiteEquilibriumSystem`, `hermite_equilibrium_iff`, `hermiteZero_satisfies_equilibrium`, `exists_isMaxOn_hermiteEnergyObj`, `fderiv_hermiteLogObj_eq_zero_iff`, `strictConcaveOn_hermiteLogObj`, `hermiteZero_unique_critical_and_maximizer`, `hermiteEquilibriumSystem_jacobian_invertible` |
| Laguerre subsection (`body.tex:153–189`, line `213`): Eq. `(6)`, Lemmas 7–8 | `Papers/arxiv_2109_09184/Laguerre.lean` | `laguerreDomain`, `laguerreEnergyObj`, `laguerreLogObj`, `laguerreEquilibriumSystem`, `laguerre_equilibrium_iff`, `genLaguerreZero_satisfies_equilibrium`, `exists_isMaxOn_laguerreEnergyObj`, `fderiv_laguerreLogObj_eq_zero_iff`, `strictConcaveOn_laguerreLogObj`, `genLaguerreZero_unique_critical_and_maximizer`, `laguerreEquilibriumSystem_jacobian_invertible` |
| Section 4 specializations & Newton steps (`body.tex:209–263`) | `Papers/arxiv_2109_09184/Examples.lean` | `existsUnique_jacobi_newton_step`, `existsUnique_laguerre_newton_step`, `existsUnique_hermite_newton_step`, `generalJacobi_example_zeros`, `chebyshevT_zeros_satisfy_equilibrium`, `gegenbauer_example_zeros`, `legendre_example_zeros`, `classicalLaguerre_example_zeros`, `generalLaguerre_example_zeros`, `hermite_example_zeros`, `jacobi_legendre_two_witness`, `chebyshev_twenty_twentyfive_witness`, `laguerre_two_witness`, `hermite_two_witness` |

## Minor Typographical Notes in the Source TeX

In addition to the three items documented in `## Formalization Notes`, `body.tex` (`arXiv:2109.09184v1`) contains several routine typographical slips that are normalized silently in the formalization:
- `body.tex:10`: the Hermite eigenvalue parameter `\lambda = ` is left blank in the introduction (completed as `2n` in the Hermite ODE at `body.tex:117`).
- `body.tex:27`: the numerator of the second partial-fraction term in Equation `(3)` prints `b_j` instead of `b x_j` (corrected to `a x_j^2 + b x_j + c` in Lemma 1 at `body.tex:42`).
- `body.tex:80, 117, 157`: the prose refers to "Proposition 1", whereas `main.tex` shares a single `[thm]` counter across `lem` and `prop`, making the compiled numbering Lemma 1 (`body.tex:31`), Proposition 2 (`body.tex:52`), and Lemmas 3–8 (`body.tex:90, 103, 129, 141, 167, 179`).
- `body.tex:92, 130, 168`: the three first-order critical-point lemmas (Lemmas 3, 5, and 7) refer to equations `(1)`, `(2)`, `(3)` instead of `(4)`, `(5)`, `(6)`, respectively.
- `body.tex:213`: the equation references `(5)` and `(6)` are swapped between generalized Laguerre and Hermite polynomials.
- `body.tex:306`: the conclusion prose mentions "Legendre and Laguerre" under "General Laguerre polynomials", whereas Section 4 (`body.tex:211`) correctly classifies Legendre polynomials as Jacobi polynomials with `α = β = 0`.
