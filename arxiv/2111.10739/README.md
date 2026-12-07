# Verification of the Jacobian Conjecture for $d$-Linear Maps in Two Variables (`arXiv:2111.10739v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mario DeFranco, *Verification of the Jacobian Conjecture for $d$-linear maps in two variables* (`arXiv:2111.10739v1`), proving every compiled definition, lemma, example, and theorem of Sections 1–3 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Verification of the Jacobian Conjecture for $d$-linear maps in two variables*
- **Author(s)**: Mario DeFranco
- **Copyright**: Copyright © 2021 Mario DeFranco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.10739 (`arXiv:2111.10739v1`); arXiv math.AC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, constructions, lemmas, examples, and theorems in Sections 1–3 of `arXiv:2111.10739v1` are formalized inside `namespace Papers.arxiv_2111_10739` using canonical polynomial-map, Jacobian, multivariate polynomial, power-series, and permutation carriers. Section 4 (`Further Work`) consists solely of open research questions and contains no theorems to prove.
- The two cited results from DeFranco (`arXiv:2111.03771`, Lemmas 1 and 2)—the tree-series expansion of the universal formal inverse $g \in R[[t, x]]^n$ and the height-$2$ fern-weight factorization for trees of height $\ge 2$—are proved in full in `Papers.arxiv_2111_10739.FormalInverse`.
- Two minor misprints in the printed equations of `arXiv:2111.10739v1` (Eq. `` and Eq. ``) are documented in [Formalization Notes](#formalization-notes), with concrete counterexamples and sharp repairs proved in `Papers.arxiv_2111_10739.Errata`.
- Verification covers all $d \ge 1$ for $n = 2$ (both $d = 1$ via nonsingular linear inversion and $d \ge 2$ via ideal membership in $J_{d,2}$), together with concrete non-vacuous nonlinear and degree-$1$ witnesses.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2111_10739.lean`](Papers/arxiv_2111_10739/) | Entry-point module importing all submodules below |
| [`Defs.lean`](Papers/arxiv_2111_10739/Defs.lean) | $d$-linear maps, universal ring $R = \mathbb{Q}[a_{i,j}]$, Jacobian ideal $J_{d,n}$, compositions, level labelings, Lemma 1 (``), rooted $d$-regular plane trees, and fern weights |
| [`LastRep.lean`](Papers/arxiv_2111_10739/LastRep.lean) | Definition 3: last-repetition indices $(l_1, l_2)$ and cyclic substrings $C_1(\lambda), C_2(\lambda)$ |
| [`GenCayleyHamilton.lean`](Papers/arxiv_2111_10739/GenCayleyHamilton.lean) | Theorem 1 (``): sign-reversing involutions $I_1, I_2$ and both generalized Cayley--Hamilton identities |
| [`FormalInverse.lean`](Papers/arxiv_2111_10739/FormalInverse.lean) | Universal formal inverse $g \in R[[t,x]]^n$, two-sided formal invertibility and uniqueness, height-$2$ fern factorization, and specialization to $\mathbb{Q}$-algebras |
| [`FernIdeal.lean`](Papers/arxiv_2111_10739/FernIdeal.lean) | Example 1 (``), Lemma 2 (``), coordinate-swap automorphism, and Lemma 3 (``) |
| [`MainTheorem.lean`](Papers/arxiv_2111_10739/MainTheorem.lean) | Universal $R[[t,x]]$ ideal membership ($N > d \implies \mathrm{coeff} \in J_{d,2}$), Theorem 2 (``) for all $d \ge 1$, and non-vacuity witnesses |
| [`Errata.lean`](Papers/arxiv_2111_10739/Errata.lean) | Counterexamples and sharp algebraic repairs for Eq. `` and Eq. `` |

## Main Formalized Statements

| Source Reference | Lean Declaration(s) |
| :--- | :--- |
| Section 1, Definition 1 & $J_{d,n}$ | `Papers.arxiv_2111_10739.dLinearPoly`, `dLinearMap`, `IsDLinearPoly`, `IsDLinearMap`, `CoeffRing`, `univJacobian`, `jacobianIdeal` |
| Section 2, Definition 2 & Eqs. ``, `` | `Papers.arxiv_2111_10739.compositions`, `levelLabelingsOfComp`, `permLabelWeight`, `univDiffMatrix_apply`, `univJacobian_eq_sum_jacCoeff` |
| Section 2, Lemma 1 (``) | `Papers.arxiv_2111_10739.jacCoeff`, `jacCompCoeff_eq_jacCoeff`, `coeff_txExp_univJacobian`, `det_jacobianMatrix_dLinearPoly_eq_sum` |
| Section 2, Definition 3 | `Papers.arxiv_2111_10739.IsLastRep`, `lastRepIndices?`, `lastRepC₁`, `lastRepC₂` |
| Section 2, Theorem 1 (``) | `Papers.arxiv_2111_10739.generalizationCH_one` (repaired $n - k$), `Papers.arxiv_2111_10739.generalizationCH_two` |
| Section 2, Example 1 (``) | `Papers.arxiv_2111_10739.example_n2_k0_sum_eq_choose_mul_fernWeight`, `example_n2_k0_sum_eq_explicit`, `example_n2_k1_sum_eq`, `choose_mul_fernWeight_zero_one_eq_neg` |
| Section 3, Lemma 2 (``) | `Papers.arxiv_2111_10739.fernWeight_zero_one_mem_jacobianIdeal`, `fernWeight_zero_mem_jacobianIdeal_of_eq_one` |
| Section 3, Lemma 3 (``) | `Papers.arxiv_2111_10739.fernWeight_zero_mem_jacobianIdeal`, `fernWeight_mem_jacobianIdeal` |
| Section 1 & Section 3, Theorem 2 (``) | `Papers.arxiv_2111_10739.finite_coeff_univFormalInverse_notMem_jacobianIdeal`, `formalInverse_isPoly_dLinearPoly_fin_two`, `hasPolyInverse_dLinearPoly_fin_two`, `hasPolyInverse_of_isDLinearPoly_fin_two`, `exists_poly_inverse_dLinearMap_fin_two` |
| Section 3, Eq. `` | `Papers.arxiv_2111_10739.eq21s_repaired`, `fernWeight_zero_mem_jacobianIdeal_of_eq21s` |

## Formalization Notes

All formalizations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two equations in Mario DeFranco, *Verification of the Jacobian Conjecture for $d$-linear maps in two variables* (`arXiv:2111.10739v1`, `main.tex`), contain typographical discrepancies in their printed statements that are refuted in their literal form and sharply repaired in [`Errata.lean`](Papers/arxiv_2111_10739/Errata.lean) and [`GenCayleyHamilton.lean`](Papers/arxiv_2111_10739/GenCayleyHamilton.lean).

### 1. Index Typo in the First Generalized Cayley--Hamilton Identity

- **Source location**: Section 2, Theorem 1 (``), Eq. `` (`main.tex:171`, `arXiv:2111.10739v1`).
- **Discrepancy**: The displayed equation prints `k` instead of `n - k` in both the level-labeling index set $I(\alpha - \alpha_1, k)$ and the fern tree $\mathrm{fern}_{d,k}$:
  $$\sum_{k=0}^n \sum_{\alpha_1 \in C(k(d-1), n)} \sum_{\nu \in I(\alpha - \alpha_1, k)} z(\mathrm{fern}_{d,k}, (u_0, u_n; \nu)) J_{\alpha_1} = 0.$$
  By contrast, the paper's own proof (`main.tex:190`) expands $z(\mathrm{fern}_{d,n-k}, (u_0, u_n; \nu)) J_{\alpha_1}$ with an $(n - k)$-level labeling $\nu$, and uses `n - k` throughout the involution construction.
- **Formalized counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2111_10739.not_literal_generalizationCH_one_d1_n1`: for $d = 1$, $n = 1$, $u_0 = u_1 = 0$ (0-indexed), and $\alpha = (0) \in C(0, 1)$, `literalGenCH1Sum 1 1 0 0 ![0] ≠ 0` (evaluating to $1$ at the $1 \times 1$ zero matrix).
  - `Papers.arxiv_2111_10739.not_literal_generalizationCH_one_d2_n2`: for $d = 2$, $n = 2$, $u_0 = u_2 = 0$, and $\alpha = (2, 0) \in C(2, 2)$, `literalGenCH1Sum 2 2 0 0 ![2, 0] ≠ 0` (evaluating to $-1$ at the $2 \times 2$ identity matrix).
  - `Papers.arxiv_2111_10739.not_literal_generalizationCH_one_guarded_d2_n2`: restricting the sum explicitly to $\alpha_1 \le \alpha$ (`literalGenCH1SumGuarded`) still gives $-1 \ne 0$ at the $2 \times 2$ identity matrix for $d = 2, n = 2$.
- **Sharp repair (`GenCayleyHamilton.lean`)**: `Papers.arxiv_2111_10739.generalizationCH_one` formalizes the intended $n - k$ identity matching `main.tex:190`, from which Lemma 3 (`Papers.arxiv_2111_10739.fernWeight_zero_mem_jacobianIdeal`) follows as in Section 3.

### 2. Sign and Endpoint Typo in the Two-Variable Height-$2$ Relation

- **Source location**: Section 3 (``), Eq. `` (`main.tex:392-402`, `arXiv:2111.10739v1`).
- **Discrepancy**: For $\alpha_1, \alpha_2 \in C(d - 1, 2)$ with $\alpha_1(1) \ge 1$ (which implicitly requires $d \ge 2$) and $u \in \{1, 2\}$, the text prints
  $$z(\mathrm{fern}_{d,2}, (u, v; \nu)) = \frac{a_{2,u} a_{2,1}^{\alpha_2(1)} a_{2,2}^{\alpha_2(2)}}{\binom{d-1}{\alpha_1(1) - 1}} J_{\alpha_1''} - \frac{a_{2,2} a_{2,1}^{\alpha_2(1)} a_{2,2}^{\alpha_2(2)}}{\binom{d-1}{\alpha_1(2) + \delta_{u,2}}} J_{\alpha_1'} + \frac{a_{1,u} a_{1,1}^{\alpha_1(1)} a_{1,2}^{\alpha_1(2)}}{\binom{d-1}{\alpha_2(1)}} J_{\alpha_2},$$
  with a positive sign on the left-hand side and unlinked endpoints $(u, v)$, whereas the right-hand side does not depend on $v$ and equals $-z(\mathrm{fern}_{d,2}, (1, u; \nu))$ (0-indexed: `-fernWeight d 0 u ν`). (Note also the minor LaTeX comma in `{d-1, \choose ...}`.)
- **Formalized counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2111_10739.not_literal_eq21s_sign`: for $d = 2$, $\alpha_1 = \alpha_2 = (1, 0)$, $u = v = 1$ (0-indexed `0`), and constant $\nu$, the literal left- and right-hand sides differ in sign (evaluating to $1$ and $-1$ at the $2 \times 2$ identity matrix).
  - `Papers.arxiv_2111_10739.not_literal_eq21s_u_one_v_zero`: for $d = 2$, $\alpha_1 = \alpha_2 = (1, 0)$, $u = 2, v = 1$ (0-indexed `u = 1, v = 0`), and constant $\nu$, neither $+z(\mathrm{fern}_{2,2}, (2, 1; \nu))$ nor $-z(\mathrm{fern}_{2,2}, (2, 1; \nu))$ equals the right-hand side (evaluating to $0$ and $-1$ at $\begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$).
- **Sharp repair (`Errata.lean`)**: `Papers.arxiv_2111_10739.eq21s_repaired` proves `-fernWeight d (0 : Fin 2) u ν = eq21sRHS d u α₁ α₂`, and `Papers.arxiv_2111_10739.fernWeight_zero_mem_jacobianIdeal_of_eq21s` establishes the resulting membership `fernWeight d (0 : Fin 2) u ν ∈ jacobianIdeal d 2`.
