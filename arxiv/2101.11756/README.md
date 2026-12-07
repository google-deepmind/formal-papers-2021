# A Note on Tight Projective 2-Designs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Joseph W. Iverson, Emily J. King, and Dustin G. Mixon**, *A note on tight projective 2-designs*, `arXiv:2101.11756v2` (2021), inside `namespace Papers.arxiv_2101_11756`.

## Formalization Notes

Source: Joseph W. Iverson, Emily J. King, and Dustin G. Mixon, *A note on tight projective 2-designs*, `arXiv:2101.11756v2` (`main.tex`).

### 1. Projective Distinctness in Proposition 2 (`main.tex:85-100`)

- **Source statement**: In Section 1 (`main.tex:85-90`), a family $X = \{x_k\}_{k \in [n]}$ in the unit sphere $S(\mathbb{C}^d)$ is called *equiangular* if
  $$|\{|\langle x_k, x_\ell \rangle|^2 : k, \ell \in [n],\, k \neq \ell\}| = 1,$$
  and Proposition 2(b) (`main.tex:97-99`, cited as a special case of Proposition 1.1 of Bannai and Hoggar, *Proc. Japan Acad. Ser. A* 61 (1985), 78–82) states that if $X$ is equiangular, then $n \le d^2$, with equality precisely when $X$ is a projective $2$-design.
- **Discrepancy on unit-vector tuples**: Proposition 1.1 of Bannai–Hoggar (1985) is formulated for subsets of complex projective space $\mathbb{P}(\mathbb{C}^d)$, where distinct elements represent distinct projective lines and therefore satisfy $|\langle x_k, x_\ell \rangle|^2 < 1$. When lifted directly to tuples or subsets of unit vectors in $S(\mathbb{C}^d)$ without excluding collinear phase multiples ($|\langle x_k, x_\ell \rangle|^2 = 1$), any $n > d^2$ pairwise distinct unit scalar multiples of a single unit vector — for example, $x_k = (e^{2\pi i k / 5}, 0) \in S(\mathbb{C}^2)$ for $k \in \{0, 1, 2, 3, 4\}$, where $d = 2$ and $n = 5 > 4 = d^2$ — have off-diagonal squared-overlap set $\{1\}$ of cardinality $1$ while exceeding $d^2$. (By contrast, in Section 3, Gerzon's bound Proposition 13 at `main.tex:448-450` explicitly includes the non-collinearity hypothesis $a^2 \neq b$.)
- **Counterexample & formalized resolution**:
  - `Papers.arxiv_2101_11756.counterexample_collinear_unit_vectors_gt_d_sq` (`Papers/arxiv_2101_11756/ComplexChoiThreshold.lean`) exhibits five pairwise distinct unit vectors in $S(\mathbb{C}^2)$ whose off-diagonal squared-overlap set has cardinality $1$ while $5 > 2^2$.
  - `Papers.arxiv_2101_11756.prop_d_sq_threshold_projective` (`Papers/arxiv_2101_11756/ComplexChoiThreshold.lean`) proves Proposition 2 directly for finite nonempty subsets of `Projectivization ℂ (CSpace d)`.
  - `Papers.arxiv_2101_11756.prop_d_sq_threshold` (`Papers/arxiv_2101_11756/ComplexChoiThreshold.lean`) proves Proposition 2 for unit-vector families in $S(\mathbb{C}^d)$ using `IsComplexEquiangularVectors` (requiring distinct projective lines $|\langle x_k, x_\ell \rangle|^2 = c < 1$ for $k \neq \ell$, linked to the angle-set cardinality condition for $n \ge 2$ by `isComplexEquiangularVectors_iff_ncard_angleSet_eq_one`).

### 2. Dimension and Nonemptiness Positivity Guards

Throughout the paper, $d$ is implicitly a positive ambient dimension ($S(\mathbb{C}^d)$ and standard bases $\{e_i\}_{i \in [d]}$ presume $d \ge 1$) and $[n] = \{1, \dots, n\}$ is implicitly nonempty ($n \ge 1$). Because Lean's `ℕ` starts at `0`, theorems whose boundary cases degenerate at `d = 0` or `n = 0` carry explicit positivity guards:

- **Complex setting**: `prop_d_sq_threshold_part_b`, `prop_d_sq_threshold` (`main.tex:91-100`), `thm_weighted2design_to_ebr` (`main.tex:198-201`), `prop_ebrZ` (`main.tex:173-181`), and `cor_weighted2design_caratheodory` (`main.tex:221-223`) take `0 < d` because at `d = 0`, $S(\mathbb{C}^0) = \emptyset$ admits no weighted projective $2$-designs ($\sum_k w_k = 0 \neq 1$), while $\mathrm{ebr}(\mathfrak{Z}_0) = 0 = 0^2$ and the empty family `Fin 0 → CSpace 0` is vacuously equiangular. `prop_proj2design` (`main.tex:66-77`) takes `0 < n` (and deduces `0 < d` from `‖x_0‖ = 1`); `prop_d_sq_threshold_projective` deduces `0 < d` from `S.Nonempty`; and `tightTwoDesign_symSquare_etf` (`main.tex:118-120`) requires no extra dimension guard (`0 < d` follows from `IsTightComplexProjectiveTwoDesign`, and `d = 1` holds with `n = 1`).
- **Finite-field setting**: `prop_parameter_relations_etf` (Proposition 12(b), `main.tex:443-444`) takes `0 < n` (for `n = 0` and $V = \{0\}$, the empty system is vacuously an $(a, b, c)$-ETF while $a(c - a) = (n - 1)b$ can fail, e.g., when $a = 1$, $c = 2$, $b = 0$); `prop_gerzon` (Proposition 13, `main.tex:448-460`) takes `0 < d` (for `d = 0`, `n = 1`, $a = 0$, $b = 1$, `IsFFEquiangularSystem` holds vacuously while $1 \le 0^2$ fails); and `thm_characterization_of_tight_designs` (Theorem 18, `main.tex:625-647`) takes `0 < d` (for `d = 0`, `n = 0`, the empty family is vacuously a $(0, 0, 1)$-projective $2$-design of size $0 = 0^2$ whereas $d \equiv -1 \pmod p$ fails).
- **Quaternionic setting**: `IsQuatProjectiveTwoDesign.card_ge`, `thm_cousin_object`, and `cor_tight_quat_two_design_fusion_frame` require no separate `0 < d` hypothesis (`IsQuatProjectiveTwoDesign` implies `0 < d` via `IsDivAlgProjectiveTwoDesign.d_pos`).

### 3. Quaternionic Tight Design Size in Section 1 Prose (`main.tex:124, 135`)

In Section 1 (`main.tex:124` and `main.tex:135`), the introductory prose writes $2d(d-1)$ for the cardinality of a tight projective $2$-design in $\mathbb{H}^d$, whereas the Abstract (`main.tex:55`), Section 4 (`main.tex:1007`, giving $d + m(d^2 - d)$ with $m = 2$, and `main.tex:1177`, giving $d(2d-1)$), and the concrete dimensions $d = 2$ ($6$ points) and $d = 3$ ($15$ points) at `main.tex:1179-1180` give the true cardinality $d(2d-1)$. The formalization proves the exact bound `d * (2 * d - 1) ≤ n` and tight count `n = d * (2 * d - 1)` in `IsQuatProjectiveTwoDesign.card_ge`, `isQuatTightProjectiveTwoDesign_iff_card_eq`, and `cor_tight_quat_two_design_fusion_frame`, verified concretely on `quatSimplexTwo` ($6$ points at $d = 2$).

## Source & Attribution

- **Title**: *A note on tight projective 2-designs*
- **Author(s)**: Joseph W. Iverson, Emily J. King, Dustin G. Mixon
- **Copyright**: Copyright © 2021 Joseph W. Iverson, Emily J. King, Dustin G. Mixon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.11756 (`arXiv:2101.11756v2`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Open-conjecture hypotheses**:
  - In Section 2, the equivalence between $\mathrm{ebr}(\mathfrak{Z}_d) = d^2$ and Zauner's conjecture in dimension $d$ (`ebr_depolarizingZ_eq_sq_iff_zaunerConjectureFor`) is stated against the canonical predicate `Projectivization.ZaunerConjectureFor` without assuming the conjecture.
  - In Section 3.2, the remark (`main.tex:922`) that infinitely many dimensions satisfy the arithmetic hypotheses of the Singer–Gabor $(2, 1, 2d)$-ETF construction is formalized conditionally with an explicit `(hLPW : PaperLib.Nat.LenstraPomeranceWagstaffConjecture)` hypothesis (`infinite_gerzon_eq_triples_of_lenstraPomeranceWagstaff`).
- **Cited background remark (Section 4, `main.tex:1180`)**: The authors mention in passing that Cohn–Kumar–Minton (2016) established a $15$-point tight projective $2$-design in $\mathbb{HP}^2$ ($d = 3$) via a computer-assisted Newton–Kantorovich argument; our formalization proves the general correspondence (`thm_cousin_object` and `cor_tight_quat_two_design_fusion_frame` for all $d$) together with the paper's explicit $d = 2$ regular simplex realization of $6$ subspaces of dimension $3$ in $\mathbb{R}^{10}$ (`quatSimplexTwo_equiIsoclinic_tightFusionFrame`).

## Module Map & Main Results

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2101_11756/ComplexDefs.lean` | Sections 1–2 | `homComplexSubspace`, `symProjComplex`, `IsComplexProjectiveTDesign`, `IsWeightedComplexProjectiveTDesign`, `IsComplexEquiangularVectors`, `IsTightComplexProjectiveTwoDesign`, `IsEntanglementBreakingDecomp`, `ebr`, `choiMatrix` (bridged to `CStarMatrix.choiMatrix`), `transposeOp`, `depolarizingZ` |
| `Papers/arxiv_2101_11756/ComplexSphereDesign.lean` | Section 1 | `integral_complexSphere_homMonomial`, `finrank_symTensorSubspace`, `prop_proj2design` (Proposition 1), `isWeightedComplexProjectiveTDesign_iff_potential`, `IsComplexProjectiveTDesign.of_succ` |
| `Papers/arxiv_2101_11756/ComplexChoiThreshold.lean` | Sections 1–2 | `weightedTwoDesign_bound_and_tight` (Scott's $d^2$ bound), `prop_d_sq_threshold` & `prop_d_sq_threshold_projective` (Proposition 2), `tightTwoDesign_symSquare_etf`, `lem_ebr_of_T_comp` (Lemma 7), `lem_decomp_vs_choi` (Lemma 8), `lem_choi_of_T_comp_depolarizingZ` (Lemma 9) |
| `Papers/arxiv_2101_11756/ComplexEbrTheorem.lean` | Section 2 | `weightedTwoDesign_of_flat_fourth_moment`, `weightedTwoDesign_of_sidon_pairing`, `isEntanglementBreaking_depolarizingZ`, `thm_weighted2design_to_ebr` & `sInf_weightedTwoDesign_eq_ebr` (Theorem 4) |
| `Papers/arxiv_2101_11756/ComplexEbrDesigns.lean` | Section 2 | `cor_ebrZ_upper_bounds` (`(a)`–`(d)`), `prop_ebrZ` (Proposition 3), `ebr_depolarizingZ_eq_sq_iff_zaunerConjectureFor`, `cor_weighted2design_caratheodory` ($\binom{d+1}{2}^2$ Carathéodory bound) |
| `Papers/arxiv_2101_11756/FiniteFieldFrames.lean` | Section 3 | `ffInner`, `IsFFNondegenerate`, `ffOrthProj`, `IsFFTightFrame`, `IsFFNTF`, `IsFFETF`, `prop_vanishing_frame_bound_redundancy`, `prop_parameter_relations`, `prop_gerzon` (Proposition 13) |
| `Papers/arxiv_2101_11756/FiniteFieldDesigns.lean` | Section 3.1 | `lem_symmetric_tensors_nondegenerate`, `IsFFProjectiveTwoDesign`, `lem_decomposition_of_A`, `thm_finite_field_bound` (Theorem 16), `lem_ebr_esque_move_ff` & `lem_ebr_esque_move_complex` (Lemma 19), `thm_characterization_of_tight_designs` (Theorem 18) |
| `Papers/arxiv_2101_11756/FiniteFieldSinger.lean` | Section 3.2 | `tight_design_of_ternary_zero_etf`, `thm_gerzon_eq_finite_field` & `thm_gerzon_eq_galoisField` (Theorem 20), `cor_singer_gabor_projective_two_design_of_three_lt`, `infinite_gerzon_eq_triples_of_lenstraPomeranceWagstaff`, witnesses for $d \in \{13, 57, 73\}$ |
| `Papers/arxiv_2101_11756/QuaternionicHilbert.lean` | Section 4 | `lem_quatMatrix_realHilbert`, `lem_quat_re_trace_mul_comm`, `IsDivAlgProjectiveTwoDesign`, `IsQuatProjectiveTwoDesign`, `IsQuatProjectiveTwoDesign.card_ge`, `IsEquiIsoclinic`, `IsTightFusionFrame` (`isTightFusionFrame_iff_paperLib` bridged to `PaperLib.InnerProductSpace.IsTightFusionFrame`) |
| `Papers/arxiv_2101_11756/QuaternionicFusion.lean` | Section 4 | `lem_quat_hermitian_ortho_antiHermitian`, `quatAntiHermitianSubspace_eq_orthogonal`, `finrank_quatHermitianSubspace`, `finrank_quatAntiHermitianSubspace`, `quatPureSubspace`, `thm_cousin_object` (Theorem 24), `cor_tight_quat_two_design_fusion_frame`, `quatSimplexTwo_equiIsoclinic_tightFusionFrame` |
