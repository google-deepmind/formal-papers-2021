# Formalization of arXiv:2104.07136

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional, `sorry`-free Lean 4 formalization (under standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound`) of Alirio Gómez Gómez and Pedro L. Kaufmann,
*On the Vapnik-Chervonenkis dimension of products of intervals in $\mathbb{R}^d$*
(`arxiv.tex`, arXiv:2104.07136, dated 2021-04-14).

## Formalization Notes

This note documents three mathematical discrepancies identified in the compiled LaTeX source
`arxiv.tex` (`arXiv:2104.07136`, dated 2021-04-14) of Alirio Gómez
Gómez and Pedro L. Kaufmann, *On the Vapnik-Chervonenkis dimension of products of intervals in
$\mathbb{R}^d$*, together with compiling Lean counterexamples and amended statements in
[`Errata.lean`](Papers/arxiv_2104_07136/Errata.lean).

---

### 1. Comparison Display Formula for $\mathrm{VC}(\mathcal{C}_d)$ (Section 3, line 346)

- **Source location**: Section 3 (*Final remarks*), display equation `` (`arxiv.tex`,
  line 346):
  $$\left\lfloor \frac{3d}{2} \right\rfloor = \mathrm{VC}\text{-}\mathrm{dim}(\mathcal{D}_d^0) \le \mathrm{VC}\text{-}\mathrm{dim}(\mathcal{D}_d) \le \mathrm{VC}\text{-}\mathrm{dim}(\mathcal{C}_d) = \left\lfloor \frac{3(d+1)}{2} \right\rfloor.$$
- **Note**: The right-hand side $\lfloor 3(d+1)/2 \rfloor$ exceeds the value $\lfloor (3d+1)/2 \rfloor$
  from the Main Theorem (`arxiv.tex`, line 159) by $1$ for every $d \ge 1$. Note that the prose
  immediately following the display (`arxiv.tex`, line 349) writes $\lfloor (3d+1)/2 \rfloor$.
- **Lean counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2104_07136.erratum1_counterexample_d1`: proves
    `vcDim (linftyBallClass 1) ≠ (((3 * (1 + 1) / 2 : ℕ) : ℕ∞))` (specifically $2 \neq 3$).
  - `Papers.arxiv_2104_07136.erratum1_counterexample_all`: proves
    `∀ d : ℕ, 1 ≤ d → vcDim (linftyBallClass d) ≠ (((3 * (d + 1) / 2 : ℕ) : ℕ∞))`.
- **Amended statement (`Errata.lean`, `MainResults.lean`)**:
  - `Papers.arxiv_2104_07136.erratum1_repaired` and
    `Papers.arxiv_2104_07136.vcDim_linftyBallClass_eq`:
    $\mathrm{VC}(\mathcal{C}_d) = \lfloor (3d+1)/2 \rfloor$ for all $d \ge 1$, giving the corrected
    comparison chain `Papers.arxiv_2104_07136.section3_comparison_chain`.

---

### 2. Unlabelled Proposition in Section 3: Odd Dimensions $d \ge 3$ (Section 3, lines 351–352)

- **Source location**: Section 3 (*Final remarks*), unlabelled Proposition (`arxiv.tex`, lines
  351–357):
  > Let $d \ge 1$. If $d$ is odd, $\mathrm{VC}\text{-}\mathrm{dim}(\mathcal{D}_d) = (3d+1)/2$.
  > If $d$ is even, $\frac{3d}{2} \le \mathrm{VC}\text{-}\mathrm{dim}(\mathcal{D}_d) \le \frac{3d}{2} + 1$.
- **Note**:
  - When $d = 1$ (odd), $\mathcal{D}_1 = \{(-\infty, a], [a, \infty), \mathbb{R}\}$ shatters
    $\{0, 1\}$ and shatters no $3$-point set, so $\mathrm{VC}(\mathcal{D}_1) = 2 = (3\cdot 1 + 1)/2$.
  - However, for every odd $d \ge 3$, the equality $\mathrm{VC}(\mathcal{D}_d) = (3d+1)/2$ does not
    hold: the upper bound argument of Theorem A applies verbatim to $\mathcal{D}_d$ whenever
    $d \ge 2$ (because $|S| \ge 3$ guarantees $S \setminus \{\mathbf{l}_d, \mathbf{u}_d\} \neq \emptyset$),
    yielding $\mathrm{VC}(\mathcal{D}_d) = \lfloor 3d/2 \rfloor = (3d-1)/2$. In particular, at
    $d = 3$, $\mathrm{VC}(\mathcal{D}_3) = 4 \neq 5$.
  - In addition, the even-dimension inequalities $3d/2 \le \mathrm{VC}(\mathcal{D}_d) \le 3d/2 + 1$
    hold as stated (`Papers.arxiv_2104_07136.vcDim_degenerateBallClass_even_bounds`), and
    sharpen directly to equality $\mathrm{VC}(\mathcal{D}_d) = 3d/2$
    (`Papers.arxiv_2104_07136.vcDim_degenerateBallClass_even_eq`).
- **Lean counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2104_07136.erratum2_counterexample_d3`: proves
    `vcDim (degenerateBallClass 3) ≠ (((3 * 3 + 1) / 2 : ℕ) : ℕ∞)` ($4 \neq 5$).
  - `Papers.arxiv_2104_07136.erratum2_counterexample_odd_ge_three`: proves
    `∀ d : ℕ, 3 ≤ d → Odd d → vcDim (degenerateBallClass d) ≠ (((3 * d + 1) / 2 : ℕ) : ℕ∞)`.
- **Amended statement (`Errata.lean`, `TheoremA.lean`, `MainResults.lean`)**:
  - `Papers.arxiv_2104_07136.erratum2_repaired`:
    `vcDim (degenerateBallClass 1) = 2 ∧ ∀ d : ℕ, 2 ≤ d → vcDim (degenerateBallClass d) = ((3 * d / 2 : ℕ) : ℕ∞)`
    (equivalently $(3d - 1)/2$ for odd $d \ge 3$,
    `Papers.arxiv_2104_07136.vcDim_degenerateBallClass_odd_eq`).

---

### 3. Set Separation in the Proof of Proposition 2 (Section 2, line 241)

- **Source location**: Section 2, proof of Proposition 2 (``, `arxiv.tex`,
  line 241):
  > For each $j = 1, \dots, k$ such that $\mathbf{x} \in C_j$, note that
  > $d(A \setminus \{\mathbf{x}\}, C_j) > 0$, since $C_j$ is closed.
- **Note**: When $|A| \ge 2$ and $C_j$ contains another element of $A$ besides $\mathbf{x}$
  (for example, the cube $C_j$ realizing $C_j \cap A = A$), the intersection
  $(A \setminus \{\mathbf{x}\}) \cap C_j$ is nonempty, so the set distance
  $d(A \setminus \{\mathbf{x}\}, C_j)$ is $0$. The intended quantity is $d(A \setminus C_j, C_j)$,
  which is strictly positive whenever $A \setminus C_j$ and $C_j$ are nonempty and $C_j$ is closed.
- **Lean counterexample (`Errata.lean`)**:
  - `Papers.arxiv_2104_07136.erratum3_counterexample`: for $A = \{0, 1\} \subset \ell_\infty^1$,
    $x_0 = 0 \in A$, and $C = \overline{B}(1/2, 1/2) \in \mathcal{C}_1$, verifies every local
    assumption ($A$ is $\mathcal{C}_1$-shattered, $x_0 \in C$, $A \cap C = A$, and $A \setminus \{x_0\}$
    and $C$ are nonempty) while $d(A \setminus \{x_0\}, C) = 0$.
- **Amended statement (`Errata.lean`, `Perturbation.lean`)**:
  - `Papers.arxiv_2104_07136.erratum3_repaired`: for any finite $A \subset \ell_\infty^d$ and
    closed $C \subseteq \ell_\infty^d$ with $A \setminus C \neq \emptyset$ and $C \neq \emptyset$,
    `0 < sInf { dist a y | (a ∈ (A : Set (LinftySpace d)) \ C) (y ∈ C) }`.

---

### Minor Typographical Notes (Handled Directly in Formalization)

The following minor typographical slips in `arxiv.tex` do not affect theorem statements and are
resolved quietly in the formal proofs:
- Line 239 (``): writes $A' \subset \mathbb{R}$ where $A' \subset \mathbb{R}^d$
  is intended; line 247 writes $\pi_j(\mathbf{x})$ where the perturbed point $\pi_j(\mathbf{x}')$
  is intended.
- Line 234 & line 236 (`` proof): write $P(S) \in \mathcal{D}_d^0$,
  $P^{-1}(S) \in \mathcal{D}_d^F$, and $\dim(\mathcal{D}_d^0) \ge \mathcal{D}_d^F$ where $P(D)$,
  $P^{-1}(D)$, and $\mathrm{VC}\text{-}\mathrm{dim}$ are intended.
- Line 320 (Theorem B upper bound): writes $\mathcal{D}_{d-1}^{\{\mathbf{x}, \mathbf{y}\}}$ for
  $\mathcal{D}_{d-1}^{\{\pi(\mathbf{x}), \pi(\mathbf{y})\}}$ and "greater than" where "greater than
  or equal to" holds (and suffices for the argument).
- Line 322 (Theorem B lower bound): writes $\ell_\infty^d$ ball where $\ell_\infty^{d-1}$ ball is
  intended.

## Source & Attribution

- **Title**: *On the Vapnik-Chervonenkis dimension of products of intervals in $\mathbb{R}^d$*
- **Authors**: Alirio Gómez Gómez, Pedro L. Kaufmann
- **Source**: https://arxiv.org/abs/2104.07136 (`arXiv:2104.07136v1`, dated 2021-04-14; LaTeX source
  in `arxiv.tex`)
- **Copyright**: Copyright © 2021 Alirio Gómez Gómez and Pedro L. Kaufmann (retained under the
  license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications**: The Lean 4 modules (`Papers/arxiv_2104_07136.lean` and
  `Papers/arxiv_2104_07136/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint; no endorsement by the original
  authors is implied.

## Scope and Results

All formalizable compiled definitions, propositions, main theorems, and final remarks in
`arxiv.tex` are formalized unconditionally under standard Lean axioms
using canonical `Mathlib` and `PaperLib` carriers, with all paper declarations isolated inside
`namespace Papers.arxiv_2104_07136`:

- $\ell_\infty^d$ is modeled directly as `PiLp ⊤ (fun _ : Fin d ↦ ℝ)` (`Papers.arxiv_2104_07136.LinftySpace`).
- Set-family shattering `ProbabilityTheory.ShattersSet` and bounded VC dimension
  `ProbabilityTheory.HasVCDimLe` come from `PaperLib.Probability.EmpiricalProcess.Shattering`,
  while [`VCDimension.lean`](Papers/arxiv_2104_07136/VCDimension.lean) defines `Papers.arxiv_2104_07136.vcDim:
  Set (Set α) → ℕ∞` together with attainment, map-transfer, and `Finset.vcDim` bridge APIs.
- Three compiled-source discrepancies (two in Section 3 and one in the proof of Proposition 2 in
  Section 2) are documented with compiling counterexamples and sharp amended theorems in
  [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2104_07136/Errata.lean). In particular, the formalization
  establishes the exact values of $\mathrm{VC}(\mathcal{D}_d)$ across all dimensions in the
  compiled Section 3 proposition:
  $\mathrm{VC}(\mathcal{D}_1) = 2$ and $\mathrm{VC}(\mathcal{D}_d) = \lfloor 3d / 2 \rfloor$ for
  every $d \ge 2$ (both even and odd).

## Source-to-Module Mapping

| Source Location | Summary | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (lines 130–133) & Section 2 | `vcDim : Set (Set α) → ℕ∞`, characterizations, map transfer, `Finset.vcDim` bridge | [`VCDimension.lean`](Papers/arxiv_2104_07136/VCDimension.lean) | `vcDim`, `vcDim_le_iff_hasVCDimLe`, `exists_shattersSet_card_eq_vcDim`, `vcDim_le_of_preimage`, `vcDim_le_of_image_injOn` |
| Section 1 & Section 2 setup | $\ell_\infty^d$, $\mathcal{C}_d$, $\mathcal{D}_d$, $\mathcal{D}_d^F$, $\mathcal{D}_d^0$, $\Box\text{-}\mathrm{hull}(S)$ | [`Defs.lean`](Papers/arxiv_2104_07136/Defs.lean) | `LinftySpace`, `linftyBallClass`, `degenerateBallClass`, `degenerateBallClassContaining`, `degenerateBallZeroClass`, `rectHull` |
| Section 2, Proposition 1 (``) & Section 3 comparison | Contraction invariance $\mathrm{VC}(\mathcal{D}_d^F) = \mathrm{VC}(\mathcal{D}_d^0)$ and $\mathrm{VC}(\mathcal{D}_d) \le \mathrm{VC}(\mathcal{C}_d)$ | [`Reductions.lean`](Papers/arxiv_2104_07136/Reductions.lean) | `rectContract`, `vcDim_degenerateBallClassContaining_eq_zero`, `vcDim_degenerateBallClass_le_linftyBallClass` |
| Section 2, Proposition 2 (``) & Remark | Coordinate-injective perturbation for $\mathcal{C}_d$, $\mathcal{D}_d^F$, non-degenerate rectangles, and arbitrary-norm closed balls | [`Perturbation.lean`](Papers/arxiv_2104_07136/Perturbation.lean) | `exists_shattersSet_card_eq_injOn_linftyBallClass`, `exists_shattersSet_card_eq_injOn_degenerateBallClassContaining`, `nondegenerateRectClass`, `exists_shattersSet_card_eq_injOn_coord_closedBall` |
| Section 1 & Section 2, Theorem A | $\mathrm{VC}(\mathcal{D}_d^F) = \lfloor 3d / 2 \rfloor$ and exact evaluation of $\mathrm{VC}(\mathcal{D}_d)$ | [`TheoremA.lean`](Papers/arxiv_2104_07136/TheoremA.lean) | `vcDim_degenerateBallZeroClass_eq`, `vcDim_degenerateBallClassContaining_eq`, `vcDim_degenerateBallClass_eq_of_two_le`, `vcDim_degenerateBallClass_one` |
| Section 1 & Section 2, Theorem B & $\mathcal{C}_1$ | $\mathrm{VC}(\mathcal{C}_1) = 2$ and $\mathrm{VC}(\mathcal{C}_d) = \mathrm{VC}(\mathcal{D}_{d-1}^0) + 2$ ($d \ge 2$) | [`TheoremB.lean`](Papers/arxiv_2104_07136/TheoremB.lean) | `vcDim_linftyBallClass_one`, `vcDim_linftyBallClass_eq_vcDim_degenerateBallZeroClass_add_two` |
| Section 1 Main Theorem (lines 158–160) & Section 3 | $\mathrm{VC}(\mathcal{C}_d) = \lfloor (3d + 1) / 2 \rfloor$ ($d \ge 1$), Section 3 bounds & $\ell_\infty^3$ witness | [`MainResults.lean`](Papers/arxiv_2104_07136/MainResults.lean) | `vcDim_linftyBallClass_eq`, `section3_comparison_chain`, `vcDim_degenerateBallClass_even_bounds`, `vcDim_degenerateBallClass_odd_eq`, `exists_intended_domain_witness` |
| Formalization notes & repairs | Counterexamples and sharp amended theorems for Section 2 (line 241) and Section 3 (lines 346, 351–352) | [`Errata.lean`](Papers/arxiv_2104_07136/Errata.lean) | `erratum1_counterexample_d1`, `erratum1_repaired`, `erratum2_counterexample_d3`, `erratum2_repaired`, `erratum3_counterexample`, `erratum3_repaired` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2104_07136'
lake exe module-system 'Papers.arxiv_2104_07136'
```
