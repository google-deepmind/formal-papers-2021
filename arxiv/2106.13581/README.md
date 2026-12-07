# Differentiability of the $n$-Variable Function Deduced by the Differentiability of the $n-1$-Variable Function (`arXiv:2106.13581v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhenglin Ye and Qianqiao Guo, *"Differentiability of the $n$-Variable
Function Deduced by the Differentiability of the $n-1$-Variable Function"* (`arXiv:2106.13581v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Zhenglin Ye and
Qianqiao Guo, *"Differentiability of the $n$-Variable Function Deduced by the Differentiability of
the $n-1$-Variable Function"*, `arXiv:2106.13581v1`
(`main.tex`), together with compiling Lean 4 counterexamples and
sharp amended statements in `Papers/arxiv_2106_13581/`.

---

### Summary of Findings

1. **Proposition 1.1 (``, lines 129–131 of `main.tex`)**: holds verbatim as stated
   (formalized as `differentiableAt_of_continuous_all_partialDeriv` and
   `differentiableAt_of_continuousOn_all_partialDeriv`).
2. **Slice-differentiability implication of Theorem 1.2 (``, lines 194–200
   of `main.tex`)**: if $f$ is differentiable at $a$, then the $(n - 1)$-variable hyperplane
   restriction $(x_1, \dots, x_{i_0 - 1}, x_{i_0 + 1}, \dots, x_n) \mapsto
   f(x_1, \dots, x_{i_0 - 1}, a_{i_0}, x_{i_0 + 1}, \dots, x_n)$ is differentiable at
   $\widehat{a}_{i_0}$ (formalized as `theorem_1_2_slice_differentiableAt`).
3. **Theorem 1.2 (``, lines 136–142), Theorem 1.4 (``,
   lines 154–164), and Corollary 1.5 (``, lines 168–172)**: both the
   sufficient ("if") direction and the necessary ("only if") direction admit counterexamples as
   stated, even for functions $f : \mathbb{R}^n \to \mathbb{R}$ that are continuous everywhere
   and possess all $n$ partial derivatives at every point of $\mathbb{R}^n$.

---

### Discrepancy 1: Sufficient ("If") Direction of Theorem 1.2, Theorem 1.4, and Corollary 1.5

#### Source Location (`arXiv:2106.13581v1`)
- `main.tex`, Section 1 (``):
  - Theorem 1.2 (``, lines 136–142),
  - Theorem 1.4 (``, lines 154–164),
  - Corollary 1.5 (``, lines 168–172),
  - Section 2 (``), proof of Theorem 1.2, compiled equations `(2.5)`–`(2.8)`
    (`` and ``, lines 208–215 and 227–244).

#### Mathematical Explanation
In Theorem 1.2, the partial derivative $f'_{x_{i_0}}$ is assumed to exist and be continuous at
$\widehat{a}_{i_0}$ only after fixing $x_{i_0} = a_{i_0}$ (i.e., as an $(n - 1)$-variable function
on a neighborhood of $\widehat{a}_{i_0} \in \mathbb{R}^{n - 1}$), rather than on an
$n$-dimensional neighborhood of $a \in \mathbb{R}^n$ with continuity at $a$.

In Section 2 (lines 208–215), writing
$$y := (a_1 + \Delta x_1, \dots, a_{i_0 - 1} + \Delta x_{i_0 - 1}, a_{i_0}, a_{i_0 + 1} + \Delta x_{i_0 + 1}, \dots, a_n + \Delta x_n),$$
the existence of $f'_{x_{i_0}}(y)$ yields
$$f(y + \Delta x_{i_0} e_{i_0}) - f(y) = f'_{x_{i_0}}(y)\,\Delta x_{i_0} + \alpha_{i_0}(y, \Delta x_{i_0})\,\Delta x_{i_0},$$
where $\lim_{\Delta x_{i_0} \to 0} \alpha_{i_0}(y, \Delta x_{i_0}) = 0$ for each fixed $y$. However,
because $y$ varies with $(\Delta x_1, \dots, \widehat{\Delta x_{i_0}}, \dots, \Delta x_n)$, pointwise
convergence for fixed $y$ does not ensure $\lim_{\rho_n \to 0} \alpha_{i_0}(y, \Delta x_{i_0}) = 0$
when $\Delta x_{i_0}$ and $\rho_{n - 1}^{i_0}$ tend to $0$ simultaneously. Similarly, in
Theorem 1.4 and Corollary 1.5, the partial derivatives $f'_{x_k}$ are restricted to the
$(n - k)$-dimensional slices $x_1 = a_1, \dots, x_k = a_k$ instead of the $(n - k + 1)$-dimensional
slices $x_1 = a_1, \dots, x_{k - 1} = a_{k - 1}$.

#### Compiling Counterexamples (`Papers/arxiv_2106_13581/Counterexamples.lean`)
For any $n \ge 2$ and distinct coordinates $i_0 \neq j_0$ at $a = 0$:
1. **Parabolic-ridge indicator (`parabolicRidgeIndicator`)**:
   $$f(x) = \begin{cases} 1 & \text{if } x_{j_0} \neq 0 \text{ and } x_{i_0} = x_{j_0}^2, \\ 0 & \text{otherwise.} \end{cases}$$
   All partial derivatives exist and vanish at $0$, $f'_{x_{i_0}}(x) = 0$ everywhere on the
   hyperplane $x_{i_0} = 0$, and the hyperplane slice at $x_{i_0} = 0$ vanishes identically, yet $f$
   is discontinuous (hence not differentiable) at $0$ along $x_{i_0} = x_{j_0}^2 \to 0$
   (`not_differentiableAt_parabolicRidgeIndicator_zero`).
2. **Everywhere-continuous rational counterexample with all partial derivatives everywhere
   (`smoothAwayParabolicCounterexample`)**:
   $$f(x) = \frac{x_{i_0} x_{j_0}^9}{(x_{i_0} - x_{j_0}^2)^2 + x_{j_0}^{10}} \quad ((x_{i_0}, x_{j_0}) \neq (0, 0)), \qquad f(0) = 0.$$
   This function is continuous everywhere on $\mathbb{R}^n$
   (`continuous_smoothAwayParabolicCounterexample`), possesses all $n$ partial derivatives at every
   point of $\mathbb{R}^n$ (`hasPartialDerivAt_smoothAwayParabolicCounterexample`), vanishes
   identically on $x_{i_0} = 0$, and satisfies
   $$f'_{x_{i_0}}(x)\big|_{x_{i_0} = 0} = \frac{x_{j_0}^5}{1 + x_{j_0}^6},$$
   which is continuous everywhere on the hyperplane $x_{i_0} = 0$ (and vanishes on all lower
   cascading slices when $i_0 = 0, j_0 = 1$). Nevertheless, along $x_{i_0} = t^2, x_{j_0} = t \to 0$
   ($t > 0$), $f(x) = t$ while $\|x\| \le \frac{3}{2} t$, so $f$ is not differentiable at $0$
   (`not_theorem_1_2_sufficient`, `not_theorem_1_4_sufficient`, `not_corollary_1_5_sufficient`).

#### Amended Statements (`Papers/arxiv_2106_13581/MainTheorems.lean`)
- **Amended Theorem 1.2 (`differentiableAt_of_continuous_partialDeriv_of_sliceAt`,
  `differentiableAt_of_continuousOn_partialDeriv_of_sliceAt`)**: if $f$ has partial derivative
  $f'_{x_{i_0}}$ in an $n$-dimensional neighborhood of $a$ that is continuous at $a$, and the
  $(n - 1)$-variable slice `sliceAt i₀ f a` is differentiable at `dropCoord i₀ a`, then $f$ is
  differentiable at $a$.
- **Amended Theorem 1.4 (`differentiableAt_of_cascading_continuous_partialDeriv`,
  `differentiableAt_of_cascading_continuous_partialDeriv_ge_two`)**: if for each
  $k \in \{0, \dots, n - 2\}$, the $(n - k)$-variable slice
  $(x_{k + 1}, \dots, x_n) \mapsto f(a_1, \dots, a_k, x_{k + 1}, \dots, x_n)$ has partial
  derivative with respect to its first variable ($x_{k + 1}$) in an $(n - k)$-dimensional
  neighborhood of $(a_{k + 1}, \dots, a_n)$ that is continuous at $(a_{k + 1}, \dots, a_n)$, and
  $f$ has partial derivative $f'_{x_n}(a)$ at $a$, then $f$ is differentiable at $a$.
- **Amended Corollary 1.5 (`differentiableAt_three_of_cascading_continuous_partialDeriv`,
  `differentiableAt_three_of_coordinate_slices`)**: the $n = 3$ specialization of the repaired
  cascading criterion.

---

### Discrepancy 2: Necessary ("Only If") Direction of Theorem 1.2, Theorem 1.4, and Corollary 1.5

#### Source Location (`arXiv:2106.13581v1`)
- `main.tex`, Section 1 (``):
  - The "if and only if" claims in Theorem 1.2 (``, line 137), Theorem 1.4
    (``, line 155), and Corollary 1.5 (``, line 170),
  - Section 2 (``), proof of Theorem 1.2, lines 216–222.

#### Mathematical Explanation
Differentiability of $f$ at $a$ (even together with existence of all partial derivatives everywhere
on $\mathbb{R}^n$) implies condition `(i)` (`theorem_1_2_slice_differentiableAt`), but does not
imply condition `(ii)` (continuity of $f'_{x_{i_0}}$ at $\widehat{a}_{i_0}$ along the hyperplane
$x_{i_0} = a_{i_0}$). In lines 216–220, setting $\Delta x_{i_0} = \rho_{n - 1}^{i_0}$ does not make
$\alpha_{i_0}(y, \rho_{n - 1}^{i_0})$ vanish in the limit; instead, $\alpha_{i_0}(y, \rho_{n - 1}^{i_0})$
and $\Delta f'_{x_{i_0}}$ can cancel each other.

#### Compiling Counterexample (`Papers/arxiv_2106_13581/Counterexamples.lean`)
For any $n \ge 2$ and distinct coordinates $i_0 \neq j_0$ at $a = 0$, consider
$$g(x) = \frac{x_{i_0} x_{j_0}^4}{x_{i_0}^2 + x_{j_0}^4} \quad ((x_{i_0}, x_{j_0}) \neq (0, 0)), \qquad g(0) = 0$$
(`parabolicBumpCounterexample`):
- Since $|g(x)| \le \frac{1}{2} x_{j_0}^2 \le \|x\|^2$ for all $x \in \mathbb{R}^n$, $g$ is
  Fréchet differentiable at $0$ with derivative $0$ (`hasFDerivAt_parabolicBumpCounterexample_zero`).
- $g$ possesses all $n$ partial derivatives at every point of $\mathbb{R}^n$
  (`hasPartialDerivAt_parabolicBumpCounterexample`).
- Along the hyperplane $x_{i_0} = 0$, $g'_{x_{i_0}}(x) = 1$ whenever $x_{j_0} \neq 0$, whereas
  $g'_{x_{i_0}}(0) = 0$ (`partialDeriv_parabolicBumpCounterexample_of_coord_eq_zero`), so
  $g'_{x_{i_0}}|_{x_{i_0} = 0}$ is discontinuous at $0$.

Adding the oscillatory function $w(x) = x_{n - 1}^2 \sin(1 / x_{n - 1})$ (`strictlyWeakerWitness`)
similarly refutes the converse in every cascading slice of Theorem 1.4 and Corollary 1.5
(`not_theorem_1_2_necessary`, `not_theorem_1_4_necessary`, `not_corollary_1_5_necessary`).

#### Exact Equivalence Statement (`Papers/arxiv_2106_13581/MainTheorems.lean`)
A valid necessary and sufficient characterization is given by
`differentiableAt_iff_sliceAt_and_uniformCoordDerivAt`: $f$ is differentiable at $a$ if and only
if `sliceAt i₀ f a` is differentiable at `dropCoord i₀ a` and `HasUniformCoordDerivAt i₀ f a` holds
(i.e., $f(x) - f(y) - f'_{x_{i_0}}(a)(x_{i_0} - a_{i_0}) = o(\|x - a\|)$ as $x \to a$, where $y$ is
the projection of $x$ onto the hyperplane $x_{i_0} = a_{i_0}$).

## Source & Attribution

- **Title**: *Differentiability of the $n$-Variable Function Deduced by the Differentiability of the $n-1$-Variable Function*
- **Author(s)**: Zhenglin Ye, Qianqiao Guo
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2106.13581 (`arXiv:2106.13581v1`); arXiv math.GM (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

This formalization models $n$-variable real-valued functions on `EuclideanSpace ℝ (Fin n)` using
canonical Mathlib differential calculus (`HasFDerivAt`, `DifferentiableAt`, `LineDifferentiableAt`,
`lineDeriv`, `ContinuousAt`). All paper-specific definitions, lemmas, theorems, and counterexamples
live inside `namespace Papers.arxiv_2106_13581`.

While formalizing `arXiv:2106.13581v1`, we verified that:
- **Proposition 1.1** (``, Zorich 2004) and the **slice-differentiability implication**
  of **Theorem 1.2** (``, lines 194–200) hold verbatim as stated.
- **Theorem 1.2** (``), **Theorem 1.4** (``), and
  **Corollary 1.5** (``) have statement discrepancies in both directions
  as written in `arXiv:2106.13581v1`:
  1. In the sufficient ("if") direction, continuity of the distinguished partial derivative $f'_{x_k}$
     is needed on a neighborhood of the base point in the full $(n - k + 1)$-dimensional slice
     rather than only along the $(n - k)$-dimensional hyperplane $x_k = a_k$.
  2. In the necessary ("only if") direction, differentiability of $f$ at $a$ does not imply
     continuity of $f'_{x_k}$ along the hyperplane $x_k = a_k$.

Accordingly, this repository provides:
1. **Faithful formalization** of Proposition 1.1 (`differentiableAt_of_continuous_all_partialDeriv`,
   `differentiableAt_of_continuousOn_all_partialDeriv`,
   `hasFDerivAt_of_continuous_all_partialDeriv`) and the slice-differentiability half of
   Theorem 1.2 (`theorem_1_2_slice_differentiableAt`).
2. **Sharp repaired sufficiency criteria** and an **exact uniform directional equivalence** for
   Theorem 1.2, Theorem 1.4, and Corollary 1.5, together with a derivation of Proposition 1.1 from
   the repaired cascading theorem.
3. **Compiling Lean 4 counterexamples** disproving both directions of the verbatim Theorem 1.2,
   Theorem 1.4, and Corollary 1.5 (even for everywhere-continuous functions possessing all $n$
   partial derivatives at every point of $\mathbb{R}^n$), plus an oscillatory separation witness
   (`strictlyWeakerWitness`) demonstrating that the amended criteria strictly generalize
   Proposition 1.1.

See `## Formalization Notes` for the complete mathematical analysis and counterexample correspondence.

## Module Structure & Source Correspondence

| Module | Contents | Source Correspondence (`arXiv:2106.13581v1`) |
|:--- |:--- |:--- |
| [Papers/arxiv_2106_13581.lean](Papers/arxiv_2106_13581/) | Top-level umbrella module re-exporting all submodules | Full paper umbrella |
| [Defs.lean](Papers/arxiv_2106_13581/Defs.lean) | Coordinate partial derivatives (`HasPartialDerivAt`, `partialDeriv`), single-coordinate splitting (`insertCoord`, `dropCoord`, `coordSplitCLE`, `sliceAt`), Euclidean norm splitting, coordinate reindexing (`reidxCLE`), and cascading prefix-fixed slices (`tailInsert`, `tailDrop`, `tailSlice`) | Section 1–2 setup and Euclidean norm definitions (line 193) |
| [MainTheorems.lean](Papers/arxiv_2106_13581/MainTheorems.lean) | `theorem_1_2_slice_differentiableAt`, `HasUniformCoordDerivAt`, `differentiableAt_iff_sliceAt_and_uniformCoordDerivAt`, `differentiableAt_of_continuous_partialDeriv_of_sliceAt`, `differentiableAt_of_cascading_continuous_partialDeriv`, `differentiableAt_three_of_cascading_continuous_partialDeriv`, `differentiableAt_three_of_coordinate_slices`, `differentiableAt_of_continuous_all_partialDeriv` | Proposition 1.1 (`Cl-Co`), amended Theorem 1.2 (`main results-1`), amended Theorem 1.4 (`main results-2`), amended Corollary 1.5 (`3-dimensionalcase`) |
| [Counterexamples.lean](Papers/arxiv_2106_13581/Counterexamples.lean) | `parabolicRidgeIndicator`, `smoothAwayParabolicCounterexample`, `not_theorem_1_2_sufficient`, `not_theorem_1_4_sufficient`, `not_corollary_1_5_sufficient`, `parabolicBumpCounterexample`, `not_theorem_1_2_necessary`, `not_theorem_1_4_necessary`, `not_corollary_1_5_necessary`, `strictlyWeakerWitness` | Counterexamples to verbatim Theorem 1.2, Theorem 1.4, and Corollary 1.5; strict-weakness witness vs. Proposition 1.1 |

## Verification

All modules compile with zero `sorry`s and use only Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2106_13581'
lake exe axioms --module 'Papers.arxiv_2106_13581'
```
