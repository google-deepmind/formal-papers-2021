# An Oppenheim Type Inequality for Positive Definite Block Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yongtao Li and Yuejian Peng, *"An Oppenheim type inequality for positive definite block matrices"* (`arXiv:2109.02819`, staged LaTeX source dated May 15, 2020; published in *Linear and Multilinear Algebra* 70 (19) (2022), 4455–4466).

## Formalization Notes

Source checked: `main.tex` (`arXiv:2109.02819`, staged LaTeX source dated May 15, 2020; published in *Linear and Multilinear Algebra* 70 (19) (2022), 4455–4466).

### 1. Omitted $m \ge 2$ condition in Theorems 1.2 and 1.3

- **Compiled source locations**:
  - Theorem 1.2 (``, `main.tex` lines 249–262): states the inequality for positive definite block matrices $\bm{A}^{(i)} \in \mathbb{M}_n(\mathbb{M}_k)$, $i = 1, \ldots, m$, without stating $m \ge 2$.
  - Theorem 1.3 (``, `main.tex` lines 269–278): states the inequality for positive semidefinite block matrices $\bm{A}^{(i)} \in \mathbb{M}_n(\mathbb{M}_k)$, $i = 1, 2, \ldots, m$, without stating $m \ge 2$.
  - Section 1 organization paragraph (`main.tex` lines 280–282): writes *"Our proof of Theorem 1.2 is by induction on positive integer $m$, so we will treat the base case $m=2$ in Section 2 separately"*, and the proof of Theorem 1.2 (`main.tex` lines 546–548) starts induction at $m = 2$.
- **Note**: Both inequalities are intended for $m \ge 2$ (as reflected by the $m = 2$ base case of the proof), and both fail when $m = 1$ for any positive definite block matrix $\bm{A}^{(1)}$ that is not block-diagonal. Indeed, at $m = 1$ the left-hand side of both inequalities simplifies to $\det \bm{A}^{(1)}$, whereas the right-hand side simplifies (via telescoping in Theorem 1.2 and directly in Theorem 1.3) to $\prod_{\mu=1}^n \det A^{(1)}_{\mu\mu}$, which by Fischer's inequality is strictly greater than $\det \bm{A}^{(1)}$ whenever $\bm{A}^{(1)}$ has a nonzero off-diagonal block.
- **Concrete counterexample**: Take $m = 1$, $n = 2$, $k = 1$, and the positive definite matrix
  $$\bm{A}^{(1)} = \begin{bmatrix} 2 & 1 \\ 1 & 2 \end{bmatrix} \in \mathbb{M}_2(\mathbb{M}_1).$$
  Then $\det \bm{A}^{(1)} = 3$, whereas $\det A^{(1)}_{11} \det A^{(1)}_{22} = 2 \cdot 2 = 4$, so both inequalities assert $3 \ge 4$.
- **Lean counterexamples and amended statements** (`Papers/arxiv_2109_02819/GeneralCase.lean`):
  - Counterexamples: `Papers.arxiv_2109_02819.posDef_errataCounterexampleMatrix`, `Papers.arxiv_2109_02819.counterexample_thm11_m_eq_one`, and `Papers.arxiv_2109_02819.counterexample_thm25_m_eq_one` (verified over every `[RCLike 𝕜]`).
  - Amended statements with explicit `hm : 2 ≤ m`: `Papers.arxiv_2109_02819.oppenheim_block_posDef` (Theorem 1.2) and `Papers.arxiv_2109_02819.oppenheim_schur_block_posSemidef` (Theorem 1.3).

## Source & Attribution

- **Title**: An Oppenheim type inequality for positive definite block matrices
- **Author(s)**: Yongtao Li, Yuejian Peng
- **Copyright**: Copyright © 2021 Yongtao Li, Yuejian Peng (retained by the authors under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2109.02819 (`arXiv:2109.02819v1`, staged LaTeX source dated May 15, 2020); published in *Linear and Multilinear Algebra* 70 (19) (2022), 4455–4466, DOI [10.1080/03081087.2021.1882370](https://doi.org/10.1080/03081087.2021.1882370)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is offered as-is and as-available without warranties of any kind (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2109_02819.lean`, `Papers/arxiv_2109_02819/*.lean`, and `README.md`) is an AI-generated adapted work translating the definitions, statements, and proofs of the source preprint into Lean 4, with explicit domain hypotheses (`2 ≤ m` in Theorems 1.2 and 1.3; see `## Formalization Notes`) and proofs over any `[RCLike 𝕜]` ($\mathbb{C}$ and $\mathbb{R}$). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every numbered theorem, proposition, lemma, and corollary in the compiled LaTeX source (`main.tex`, Sections 1–3) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms or conjecture assumptions.

- Matrices in $\mathbb{M}_n(\mathbb{M}_k)$ are modeled canonically as `Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜` over `[RCLike 𝕜]` (covering both $\mathbb{C}$ and $\mathbb{R}$ simultaneously), using Mathlib's `Matrix.PosDef`, `Matrix.PosSemidef`, `Matrix.hadamard`, and `Matrix.det` under `MatrixOrder` and `ComplexOrder`.
- Supporting matrix determinant theory is reused from `PaperLib`:
  - `PaperLib.Analysis.Matrix.DetSupermodularity` (adjugate Loewner monotonicity, matrix determinant lemma, PSD determinant supermodularity, and Lin's four-matrix determinant inequality);
  - `PaperLib.Analysis.Matrix.Fischer` (Fischer's block determinant inequality);
  - `PaperLib.Analysis.Matrix.HadamardProduct` (Hadamard's, Schur's, and Oppenheim's determinant inequalities and Loewner monotonicity of the Hadamard product);
  - `PaperLib.Analysis.Matrix.Loewner.Basic` (block Schur positivity via `Matrix.quadOverLin`).
- Theorems 1.2 (``) and 1.3 (``) are formalized with the sharp condition `2 ≤ m` matching the paper's inductive proof from base case $m = 2$; see `## Formalization Notes` for the $m = 1$ boundary note and compiling counterexamples.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Main Declaration(s) |
|:--- |:--- |:--- |
| §1 Background: Hadamard Eq. (1) (``) & Oppenheim Eqs. (2)–(3) (``, ``) | `PaperLib.Analysis.Matrix.HadamardProduct` | `Matrix.PosSemidef.det_le_prod_diag`, `Matrix.PosSemidef.det_mul_prod_diag_le_det_hadamard`, `Matrix.PosSemidef.det_mul_det_le_det_mul_prod_diag` |
| §1 Block matrices, leading submatrices, multi-matrix & block Hadamard products | `Papers.arxiv_2109_02819.BlockMatrix` | `Papers.arxiv_2109_02819.block`, `Papers.arxiv_2109_02819.leadingSubmatrix`, `Papers.arxiv_2109_02819.leadingBlockSubmatrix`, `Papers.arxiv_2109_02819.leadingBlockSchur`, `Papers.arxiv_2109_02819.hadamardProd`, `Papers.arxiv_2109_02819.blockHadamard`, `Papers.arxiv_2109_02819.posDef_blockHadamard_of_commute` |
| §1 Theorem 1.1 (``, Lin 2014) | `Papers.arxiv_2109_02819.LinTheorem` | `Papers.arxiv_2109_02819.lin_blockHadamard_ineq`, `Papers.arxiv_2109_02819.lin_blockHadamard_nonvacuity_witness`, `Papers.arxiv_2109_02819.lin_blockHadamard_noncommuting_witness` |
| §1 Eq. (4) (``), Oppenheim–Schur | `Papers.arxiv_2109_02819.GeneralCase` | `Papers.arxiv_2109_02819.oppenheim_schur_two` |
| §1 Eq. (5) (``), Chen (2003) | `Papers.arxiv_2109_02819.BaseCase` | `Papers.arxiv_2109_02819.chen_hadamard_det_ineq` |
| §2 Lemma 2.1 (``) | `Papers.arxiv_2109_02819.BaseCase` | `Papers.arxiv_2109_02819.scalar_hadamard_det_ratio_ineq` |
| §2 Lemma 2.2 (``) | `Papers.arxiv_2109_02819.BaseCase` | `Papers.arxiv_2109_02819.lin_det_add_ineq` |
| §2 Corollary 2.3 (``) | `Papers.arxiv_2109_02819.BaseCase` | `Papers.arxiv_2109_02819.prod_add_prod_le_of_box` |
| §2 Eqs. (6)–(8), Proposition 2.4 (``) | `Papers.arxiv_2109_02819.BaseCase` | `Papers.arxiv_2109_02819.leadingBlockSchur_hadamard_loewner_sum`, `Papers.arxiv_2109_02819.leadingBlockSchur_hadamard_loewner_sandwich_left`, `Papers.arxiv_2109_02819.leadingBlockSchur_hadamard_loewner_sandwich_right`, `Papers.arxiv_2109_02819.block_schur_hadamard_det_ineq` |
| §2 Lemma 2.5 (``, Fischer) | `Papers.arxiv_2109_02819.BaseCase` | `Papers.arxiv_2109_02819.fischer_block_ineq` |
| §2 Lemma 2.6 (``) | `Papers.arxiv_2109_02819.BaseCase` | `Papers.arxiv_2109_02819.block_hadamard_det_ratio_ineq` |
| §2 Theorem 2.7 (``, $m = 2$) | `Papers.arxiv_2109_02819.BaseCase` | `Papers.arxiv_2109_02819.oppenheim_block_two` |
| §1 & §3 Theorem 1.2 (``) | `Papers.arxiv_2109_02819.GeneralCase` | `Papers.arxiv_2109_02819.oppenheim_block_posDef` |
| §3 Lemma 3.1 (``), Remark Eq. (11) (``) | `Papers.arxiv_2109_02819.GeneralCase` | `Papers.arxiv_2109_02819.prod_sum_sub_ge_sum_prod_sub`, `Papers.arxiv_2109_02819.prod_add_sub_one_ge` |
| §1 & §3 Eq. (12) (``), Theorem 1.3 (``) | `Papers.arxiv_2109_02819.GeneralCase` | `Papers.arxiv_2109_02819.oppenheim_schur_block_posDef`, `Papers.arxiv_2109_02819.oppenheim_schur_block_posSemidef` |
| Intended-domain witness & $m = 1$ counterexamples | `Papers.arxiv_2109_02819.GeneralCase` | `Papers.arxiv_2109_02819.oppenheim_block_nonvacuity_witness`, `Papers.arxiv_2109_02819.counterexample_thm11_m_eq_one`, `Papers.arxiv_2109_02819.counterexample_thm25_m_eq_one` |

## Building

```bash
lake build
```
