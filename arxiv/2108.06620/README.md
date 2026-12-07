# Formalization of *States of self-stress in symmetric frameworks and applications* (`arXiv:2108.06620v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bernd Schulze, Cameron Millar, Arek Mazurek, and William Baker,
*States of self-stress in symmetric frameworks and applications* (`arXiv:2108.06620v1`).
All definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero external megatheorems, inside `namespace Papers.arxiv_2108_06620`.

## Source & Attribution

- **Title**: *States of self-stress in symmetric frameworks and applications*
- **Author(s)**: Bernd Schulze, Cameron Millar, Arek Mazurek, William Baker
- **Copyright**: Copyright © 2021 Bernd Schulze, Cameron Millar, Arek Mazurek, William Baker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.06620 (`arXiv:2108.06620v1`); arXiv math.MG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Pinned source version**: `arXiv:2108.06620v1` (`stresses_symmetry_gridshells_arxiv.tex`).
- **Coverage**: All mathematical definitions, counting formulas, character tables, observations, remarks, examples, concrete planar TikZ/form-diagram framework witnesses (Figures 2–12), and Appendix Proposition 1 are formalized and proved. Figure 1 (`Altair1.jpg`, `Altair2.jpg`) is an illustrative photograph of the physical gridshell structure whose planar form diagram is Figure 12 (`C2vgridshell_bill.png`), formalized in `PinnedGridshell.lean`; Section 6 (*Further comments and future work*) is informal outlook commentary containing no mathematical claims.
- **Errata**: Two minor repairable source discrepancies (in Appendix Proposition 1 and Example 4, line 1802) are documented with formal counterexamples and repaired theorems in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Coverage |
| --- | --- |
| `Papers/arxiv_2108_06620.lean` | Umbrella re-exporting all 15 modules |
| `Papers/arxiv_2108_06620/Defs.lean` | Section 2.1: planar bar-joint frameworks, rigidity operator & matrix, self-stresses, mechanisms, freedom number $k = 2v - e - 3$, isostaticity, Maxwell's rule (Eq. (1)) |
| `Papers/arxiv_2108_06620/SymmetryMaxwell.lean` | Section 2.2: symmetric frameworks, equivariant block-diagonalisation of the rigidity operator, symmetry-extended Maxwell rule (Eqs. (2) & (4)) |
| `Papers/arxiv_2108_06620/CharacterDecomposition.lean` | Section 2.3: character inner product, isotypic projectors and block dimensions, character decomposition (Eq. (3)), symmetry-detectable self-stress/mechanism duality |
| `Papers/arxiv_2108_06620/PointGroups.lean` | Section 2.4 & Appendix: 2D point groups $\mathcal{C}_s, \mathcal{C}_n, \mathcal{C}_{nv}$, Table 1 character evaluations, planar fixed-element bounds, Appendix Proposition 1 (`sum_rootOfUnity_pow_mul_cos_eq`, with $n = 2$ counterexample `sum_rootOfUnity_pow_mul_cos_two_counterexample`) |
| `Papers/arxiv_2108_06620/RationalPlanar.lean` | Certified rational planar embedding, non-crossing bar verification, and symmetry helpers for concrete paper frameworks |
| `Papers/arxiv_2108_06620/ReflectionSymmetry.lean` | Section 3.1: reflection symmetry $\mathcal{C}_s$, Eq. (5), observations (i)–(iv), Remark 1, Remark 2 / Figure 5, Figure 3, Example 1 / Figure 4(a,b,c) |
| `Papers/arxiv_2108_06620/CyclicSymmetry.lean` | Sections 3.2 & 3.3: half-turn symmetry $\mathcal{C}_2$ and rotational symmetry $\mathcal{C}_n$ ($n \ge 3$), Eqs. (6)–(9), observations (i)–(ii), Remark 3 |
| `Papers/arxiv_2108_06620/DihedralC2v.lean` | Section 3.4: dihedral symmetry $\mathcal{C}_{2v}$, Table 2, Eqs. (10)–(12), parity relations, observations (i)–(iii), Example 2 / Figure 6(a,b) |
| `Papers/arxiv_2108_06620/DihedralC3vC4v.lean` | Section 3.5: dihedral symmetry $\mathcal{C}_{nv}$ ($n \ge 3$), $\mathcal{C}_{3v}$ and $\mathcal{C}_{4v}$ character tables (Table 3) and formulas (Eq. (13)), parity/divisibility rules, affine stress invariance, Example 4 ($v_c = 1$) formulas |
| `Papers/arxiv_2108_06620/DihedralExamples.lean` | Section 3.5 concrete examples: certified planar realizations of Example 3 / Figure 7(a,b) and Example 4 / Figure 8(a,b), plus the line-1802 coefficient counterexample (`fig8a_line1802_erratum_counterexample`) |
| `Papers/arxiv_2108_06620/BeyondSymmetry.lean` | Figure 2(a,b,c) and Section 4 pure-condition analysis on Figure 9 (non-trivial fully-symmetric self-stress and mechanism undetected by $\mathcal{C}_s$) |
| `Papers/arxiv_2108_06620/MirrorDuplication.lean` | Section 4 mirror-duplication construction, Desargues parallel-prism pure condition, and certified frameworks for Figure 10(a,b) |
| `Papers/arxiv_2108_06620/FaceSubdivision.lean` | Section 4 freedom-preserving cube subdivision of quadrilateral faces and nine independent local self-stresses on Figure 11(a,b) |
| `Papers/arxiv_2108_06620/PinnedFrameworks.lean` | Section 5: pinned frameworks, trivial-motion elimination, Eqs. (14)–(15), Table 4, pinned $\mathcal{C}_s, \mathcal{C}_2, \mathcal{C}_{2v}$ formulas, Example 5 abstract $\mathcal{C}_{2v}$ analysis |
| `Papers/arxiv_2108_06620/PinnedGridshell.lean` | Section 5 Example 5 (Figure 12): certified planar $\mathcal{C}_{2v}$ pinned gridshell witness (`553` internal joints, `8` pinned boundary joints, `1102` bars, $k = 4$, $v_c = 1$, $e_{\sigma_v} = 18$, $e_{\sigma_h} = 4$) |

## Formalization Notes

This file records minor mathematical discrepancies identified in the compiled LaTeX source of
Bernd Schulze, Cameron Millar, Arek Mazurek, and William Baker, *States of self-stress in
symmetric frameworks and applications* (`arXiv:2108.06620v1`,
`stresses_symmetry_gridshells_arxiv.tex`), together with formal
counterexamples and repaired statements proved under standard Lean axioms.

### 1. Appendix Proposition 1 (``, `stresses_symmetry_gridshells_arxiv.tex:2453-2457`)

- **Statement in source**:
  For $t \in \{1, \dots, n - 1\}$ and $\epsilon = e^{2\pi i / n}$,
  $$\sum_{j=0}^{n-1} \epsilon^{tj} \cos\!\left(\frac{2\pi j}{n}\right) = \begin{cases} \frac{n}{2} & \text{if } t = 1 \text{ or } n - 1, \\ 0 & \text{otherwise.} \end{cases}$$
- **Discrepancy**: The statement omits the standing Section 3.3 assumption $n \ge 3$. When $n = 2$ and $t = 1$, the index $t = 1 = n - 1$ satisfies both cases simultaneously, and the sum evaluates to $1 \cdot \cos(0) + (-1) \cdot \cos(\pi) = 2 \neq 2/2 = 1$ (equivalently, the proof step dividing by $1 - \epsilon^2$ at line 2468 requires $\epsilon^2 \neq 1$, i.e., $n \ge 3$). Note also a minor typographical omission in the proof at line 2466, which writes $\cos^2 x = \frac{1}{2}\cos 2x + 1$ without parentheses around $\cos 2x + 1$ (corrected in the next display line 2467).
- **Formal counterexample**: `Papers.arxiv_2108_06620.sum_rootOfUnity_pow_mul_cos_two_counterexample` (`Papers/arxiv_2108_06620/PointGroups.lean`).
- **Repaired theorem**: `Papers.arxiv_2108_06620.sum_rootOfUnity_pow_mul_cos_eq` adds the explicit hypothesis `hn : 3 ≤ n` (matching Section 3.3, where Proposition 1 is invoked for $\mathcal{C}_n$, $n \ge 3$), and `sum_rootOfUnity_pow_mul_cos_general` gives the exact value for all $n \ge 2$ as `(if t = 1 then n / 2 else 0) + (if t = n - 1 then n / 2 else 0)`.

### 2. Example 4 (``, `stresses_symmetry_gridshells_arxiv.tex:1802`)

- **Statement in source**: For the $\mathcal{C}_{4v}$-symmetric spiderweb framework in Figure 8(a) with $v_c = 1$, $k = -9$, and $e_{\sigma_v} = e_{\sigma_d} = 8$, line 1802 states:
  $$\Gamma(m) - \Gamma(s) = -5A_1 + 2A_2 - 2B_1 - 2B_2 - 2E, \quad \text{so we find 11 self-stresses.}$$
- **Discrepancy**: Substituting $k = -9$ and $e_{\sigma_v} = e_{\sigma_d} = 8$ into the paper's own $v_c = 1$ $\mathcal{C}_{4v}$ formula (lines 1174–1176) gives
  $$\beta_1 = \frac{k - 2e_{\sigma_v} + 2e_{\sigma_d} + 1}{8} = \frac{-9 + 1}{8} = -1, \qquad \beta_2 = \frac{k + 2e_{\sigma_v} - 2e_{\sigma_d} + 1}{8} = \frac{-9 + 1}{8} = -1,$$
  so the correct character decomposition is
  $$\Gamma(m) - \Gamma(s) = -5A_1 + 2A_2 - B_1 - B_2 - 2E.$$
  Indeed, evaluating the printed expression $-5A_1 + 2A_2 - 2B_1 - 2B_2 - 2E$ at the identity $E$ gives $(-5) + 2 - 2 - 2 - 2(2) = -11 \neq -9 = k$ (and would yield 13 detected self-stresses), whereas the corrected expression evaluates to $(-5) + 2 - 1 - 1 - 2(2) = -9 = k$ and yields $5 + 1 + 1 + 2(2) = 11$ symmetry-detectable self-stresses (matching the paper's stated total of 11).
- **Formal counterexample**: `Papers.arxiv_2108_06620.fig8a_line1802_erratum_counterexample` (`Papers/arxiv_2108_06620/DihedralExamples.lean`) proves on the certified Figure 8(a) framework that the printed character combination mismatches both $k = -9$ and the true character difference at $1$, $C_4$, and $C_2$, and that `c4vRealCoeff (-9) 8 8 1 = ![-5, 2, -1, -1, -2] ≠ ![-5, 2, -2, -2, -2]`.
- **Repaired theorem**: `Papers.arxiv_2108_06620.fig8a_example4_summary` (`Papers/arxiv_2108_06620/DihedralExamples.lean`) proves the corrected character decomposition `-5A_1 + 2A_2 - B_1 - B_2 - 2E` and confirms all downstream conclusions (including at least 11 self-stresses for Figures 8(a) and 8(b), strictly exceeding the 10 detected by $\mathcal{C}_{2v}$ and 9 detected by $\mathcal{C}_s$).
