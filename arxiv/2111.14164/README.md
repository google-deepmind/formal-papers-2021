# Formalization of `arXiv:2111.14164`: *Primitive Axial Algebras Are of Jordan Type*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Under standard Lean axioms Lean 4 (`v4.36.0`, `module` system) formalization of the two-sided primitive
axial algebra theory and main results of `main.tex`
(root umbrella: [`Papers/arxiv_2111_14164.lean`](Papers/arxiv_2111_14164/), module
`Papers.arxiv_2111_14164`, namespace `Papers.arxiv_2111_14164`).

## Formalization Notes

All references below are to `main.tex` (Louis Rowen and Yoav
Segev, *Primitive axial algebras are of Jordan type*, `arXiv:2111.14164v3`, published in *Journal
of Pure and Applied Algebra*, 2023-03-01, DOI `https://doi.org/10.1016/j.jpaa.2022.107206`; no
explicit `vN` version metadata file is staged locally).

### Discrepancy 1: Right-Eigenspace Subscript in `Definition \ref{maind}` Item (4)

1. **Source location**: `main.tex`, Section 1 (Introduction),
   `Definition \ref{maind}` item (4), line 399:
   > $a$ is a primitive axis of *Jordan type* if moreover $A_{\lambda, 0} = A_{0, \lambda} = 0$.

2. **Nature of the discrepancy**:
   For a primitive axis $a$ of two-sided type $(\lambda, \delta)$, item (3) of `Definition \ref{maind}`
   (lines 385–390) decomposes $A$ as
   $$A = A_{1,1} \oplus A_{0,0} \oplus A_{0,\delta} \oplus A_{\lambda,0} \oplus A_{\lambda,\delta}.$$
   When $\lambda \ne \delta$ (so $L_a$ has eigenvalues $\{1, 0, \lambda\}$ and $R_a$ has eigenvalues
   $\{1, 0, \delta\}$), $A_{0,\lambda}(a) = A_0(L_a) \cap A_\lambda(R_a)$ always vanishes
   automatically because $\lambda \notin \{1, 0, \delta\}$ unless $\lambda = \delta$, whereas the
   non-Jordan off-diagonal eigenspace appearing in the decomposition of item (3) is $A_{0,\delta}(a)$.
   In the proof of the Main Theorem (`main.tex`, line 1255), the authors explicitly use the intended
   Jordan-type condition $b \in F a + A_{0,0}(a) + A_{\lambda,\delta}(a)$, which requires
   $A_{\lambda,0}(a) = A_{0,\delta}(a) = 0$. Taking the literal printed condition
   $A_{\lambda,0}(a) = A_{0,\lambda}(a) = 0$ fails to characterize Jordan-type axes whenever
   $\lambda \ne \delta$.

3. **Compiling Lean counterexample**
   (`Papers/arxiv_2111_14164/Witnesses.lean`, lines 707–740):
   - `Papers.arxiv_2111_14164.singleAxisNonJordan_literal_subscripts_witness` constructs the
     two-dimensional $\mathbb{Q}$-algebra `SingleAxisNonJordan ℚ (-1)` with basis $\{a, y\}$ and
     multiplication $a^2 = a$, $a y = 0$, $y a = -y$, $y^2 = 0$, and proves that for type
     $(\lambda, \delta) = (2, -1)$:
     - `a` is a genuine two-sided primitive axis of type `(2, -1)`
       (`IsPrimitiveAxis ℚ 2 (-1) axisA`),
     - the literal printed spaces both vanish:
       `biEigenspace ℚ axisA 2 0 = ⊥` and `biEigenspace ℚ axisA 0 2 = ⊥`,
     - yet `biEigenspace ℚ axisA 0 (-1) ≠ ⊥` (witnessed by `vecY ≠ 0`), so
       `¬ IsJordanType ℚ 2 (-1) axisA` (`SingleAxisNonJordan.not_isJordanType_axisA`).

4. **Repaired Lean definition** (`Papers/arxiv_2111_14164/Defs.lean`, lines 343–346):
   - `Papers.arxiv_2111_14164.IsJordanType` defines a primitive axis `a` of type `(l, d)` to be
     of Jordan type by the intended condition
     `biEigenspace F a l 0 = ⊥ ∧ biEigenspace F a 0 d = ⊥` ($A_{\lambda,0}(a) = A_{0,\delta}(a) = 0$).
   - With this intended definition, both the $2$-dimensional non-commutative witness
     `SkewTwoDim ℚ 2 (-1)` (with $\lambda \ne \delta$) and the proof of the Main Theorem
     (`IsPrimitiveAxialAlgebra.isJordanType`) hold without restriction.

## Source & Attribution

- **Title**: *Primitive axial algebras are of Jordan type*
- **Authors**: Louis Rowen, Yoav Segev
- **Publication**: *Journal of Pure and Applied Algebra*, 2023-03-01, DOI
  [`10.1016/j.jpaa.2022.107206`](https://doi.org/10.1016/j.jpaa.2022.107206)
- **Source Preprint**: [`https://arxiv.org/abs/2111.14164`](https://arxiv.org/abs/2111.14164)
  (`arXiv:2111.14164`; staged locally in `main.tex` and
  `SOURCE_LICENSE.txt`, with no explicit `vN` version metadata file)
- **Public-Domain Dedication / Source License**: Creative Commons Zero 1.0 Universal (`CC0 1.0`),
  [`https://creativecommons.org/publicdomain/zero/1.0/`](https://creativecommons.org/publicdomain/zero/1.0/)
  (legal code: [`https://creativecommons.org/publicdomain/zero/1.0/legalcode`](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Warranty Disclaimer**: Provided as-is without warranties of any kind under the terms of CC0 1.0
  (see Section 4(b) of [`https://creativecommons.org/publicdomain/zero/1.0/legalcode`](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modification / Adaptation Notice**: These Lean 4 modules, `## Formalization Notes`, and this
  `README.md` are an AI-generated formalization adapted from the source preprint `arXiv:2111.14164`
  listed above.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors (Louis Rowen
  and Yoav Segev) or publisher is implied.

## Scope

- **Scope boundary**:
  - Formalizes all definitions in Section 1 (`Definition 1.1` through `Definition 1.3`), the spanning
    theorem cited from `[RoSe2, Theorem 3.3]`, every lemma, proposition, and remark in Section 2,
    Theorem `dim401` ($\dim_F A \le 3$ for any $2$-generated primitive axial algebra over a field
    $F$ with $\mathrm{char}(F) \ne 2$), and **Main Theorem part (2)** (in any algebra generated by
    a set of primitive axes, not necessarily of the same type, every primitive axis is of Jordan
    type, so the algebra is a primitive axial algebra of Jordan type).
  - For **Main Theorem part (1)**, the dimension bound $\dim_F A \le 3$ (`finrank_le_three_of_two_axes`
    and `finrank_adjoin_two_axes_le_three`) and the Jordan-type structural consequence
    (`isJordanType_of_two_axes`, `remark_eg`) are proved under standard Lean axioms, while the
    external literature classification cited in `Main Theorem (1)` (`[RoSe2, Theorem C]` and
    `[RoSe1, Theorems A and B]`) is outside the scope of this formalization and not postulated as an
    axiom.
  - Note on `Remark \ref{eg}` (`remark_eg` in `TwoGenerated.lean`): the proof is obtained directly
    from the Section 2 identities without invoking `[RoSe1, Theorem A]` or `[RoSe2, Theorems A–B]`.
- **Note**: One typographical subscript discrepancy in `Definition \ref{maind}`
  item (4) (`main.tex`, line 399: $A_{0,\lambda}$ printed for $A_{0,\delta}$) is documented with a
  compiling Lean counterexample in `## Formalization Notes`.

## Module Overview

| Module | Lines | Mathematical Scope |
|:--- | ---: |:--- |
| [`Papers/arxiv_2111_14164.lean`](Papers/arxiv_2111_14164/) | 113 | Root umbrella exporting all four submodules |
| [`Defs.lean`](Papers/arxiv_2111_14164/Defs.lean) | 1,423 | Two-sided eigenspaces, $\mathbb{Z}_2$-gradings, cubic Lagrange splitting, primitive axes, Jordan type, Miyamoto involutions, automorphism transport, subalgebra restriction, spanning theorem (`[RoSe2, Thm 3.3]`) |
| [`Witnesses.lean`](Papers/arxiv_2111_14164/Witnesses.lean) | 743 | Bridge from commutative $\mathcal{J}(\eta)$-axes, `Matsuo3C ℚ 3` ($\dim = 3$), non-commutative non-associative non-unital `SkewTwoDim ℚ 2 (-1)` ($\dim = 2$), `SingleAxisNonJordan` sharpness & formalization note witness |
| [`TwoGenerated.lean`](Papers/arxiv_2111_14164/TwoGenerated.lean) | 1,147 | Quadratic axis identities (`mul_mul_*`), graded decompositions (`bab`, `b^2`, `abb`), auxiliary elements $\sigma, \sigma'$, spanning & $\dim \le 5$ bound, dimension-4 zero-component analysis (`Yoav1`, `dim51`), $\dim \le 3$ Jordan-type & `remark_eg` |
| [`EqualType.lean`](Papers/arxiv_2111_14164/EqualType.lean) | 870 | Equal-type multiplication table (`f`), $a_{l,l}/a_{0,0}$ collapse (`f+`), Miyamoto generation in dimensions $4$ and $5$ (`dim4`), $\dim_F A \le 3$ theorem (`dim401`), Main Theorem part (2) |

## Source-to-Lean Correspondence

| Source Location (`main.tex`) | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, items (i)–(ii) (lines 351–362) | Left, right, and simultaneous eigenspaces | `Defs.lean`: `leftEigenspace`, `rightEigenspace`, `biEigenspace`, `ppSubspace` |
| Sec. 1, `` (1)–(5) (lines 367–405) | Left/right/two-sided primitive axes, $\mathbb{Z}_2 \times \mathbb{Z}_2$-grading, Jordan type, axial algebras | `Defs.lean`: `axisPoly`, `aeval_axisPoly_eq_zero_iff_sup_eigenspace_eq_top`, `IsLeftAxis`, `IsPrimitiveLeftAxis`, `IsRightAxis`, `IsPrimitiveRightAxis`, `IsPrimitiveAxis`, `IsJordanType`, `IsPrimitiveAxialAlgebra`, `IsPrimitiveAxialAlgebraOfJordanType`, `coeff`, `comp00`, `compL0`, `comp0D`, `compLD`, `IsPrimitiveAxis.eq_decomp`, 16 `mul_mem_*` rules |
| Sec. 1, **Main Theorem** (1) (lines 417–423) | Bound $\dim_F A \le 3$ for 2-generated primitive axial algebras (external `[RoSe1]`/`[RoSe2]` classification omitted) | `EqualType.lean`: `finrank_le_three_of_two_axes`, `finrank_adjoin_two_axes_le_three`, `isJordanType_of_two_axes` |
| Sec. 1, **Main Theorem** (2) (lines 424–427, 1245–1260) | Every primitive axis in a primitive axial algebra is of Jordan type | `EqualType.lean`: `isJordanType_of_adjoin_primitiveAxes`, `IsPrimitiveAxialAlgebra.isJordanType`, `IsPrimitiveAxialAlgebra.isPrimitiveAxialAlgebraOfJordanType` |
| Sec. 1, `` (lines 434–456) | Miyamoto involutions $\tau_{\lambda}, \tau_{\delta}, \tau_{\mathrm{diag}}$ | `Defs.lean`: `miyamotoLeft`, `miyamotoRight`, `miyamotoDiag`, `IsMiyamotoInvolution`, `IsMiyamotoInvolution.mul`, `IsPrimitiveAxis.map_of_isMiyamotoInvolution` |
| Sec. 1, Fusion rules (lines 461–467) | $\mathbb{Z}_2$-grading of eigenspaces | `Defs.lean`: `IsZ2Grading` |
| `[RoSe2, Theorem 3.3]` (line 1250) | Spanning by all primitive axes when $\mathrm{char}(F) \ne 2$ | `Defs.lean`: `span_primitiveAxes_eq_top` |
| Sec. 1, Matsuo examples & sharpness (lines 319–327) | Commutative $\mathcal{J}(\eta)$ bridge, `Matsuo3C`, `SkewTwoDim`, `SingleAxisNonJordan` | `Witnesses.lean`: `isPrimitiveAxis_of_comm_jordan`, `matsuo3C_rat_witness`, `SkewTwoDim`, `skewTwoDim_rat_witness`, `SingleAxisNonJordan`, `singleAxisNonJordan_literal_subscripts_witness` |
| Sec. 2, ``, `\eqref{4-1}`, `\eqref{4-2}` (lines 508–511, 532–538) | 5-element spanning set, finite dimension $\le 5$, dim-4 unique zero component | `TwoGenerated.lean`: `span_axis_comps_eq_top`, `span_axis_comps_eq_span_symm`, `finite_of_two_axes`, `finrank_eq_one_add_nonzero_comps`, `finrank_le_five_of_two_axes`, `exists_unique_zero_comp_of_finrank_eq_four` |
| Sec. 2, `` (lines 516–529) | Dichotomy when same type and $\dim A \le 3$ (proved without `[RoSe1]`/`[RoSe2]`) | `TwoGenerated.lean`: `compL0_comp0D_eq_zero_of_finrank_le_three`, `isJordanType_of_finrank_le_three`, `remark_eg` |
| Sec. 2, `` (lines 544–626) | Components of $b(ab) = (ba)b$ | `TwoGenerated.lean`: `bab_pp_eq`, `bab_compL0_eq`, `bab_comp0D_eq`, `bab_compLD_eq` |
| Sec. 2, `` (lines 629–658) | Components of $b = b^2$ | `TwoGenerated.lean`: `axis_sq_pp_eq`, `axis_sq_compL0_eq`, `axis_sq_comp0D_eq`, `axis_sq_compLD_eq` |
| Sec. 2, `` (`\eqref{6-91}`–`\eqref{6-98}`, lines 662–759) | Quadratic identities for $b(ba)$ and $(ab)b$ | `TwoGenerated.lean`: `mul_mul_left_eq`, `mul_mul_right_eq`, `abb_left_*`, `abb_right_*` |
| Sec. 2, `` (lines 762–791) | Auxiliary elements $\sigma, \sigma'$ and components | `TwoGenerated.lean`: `sigmaLeft`, `sigmaLeft_*`, `sigmaRight`, `mul_sigmaRight_left`, `sigmaRight_compLD_eq` |
| Sec. 2, `` (lines 794–835) | $\beta_a = 0$ when $\dim A = 4$ and one of $x, y, z$ is $0$ | `TwoGenerated.lean`: `coeff_eq_zero_of_finrank_eq_four_of_comp_eq_zero` |
| Sec. 2, `` (1)–(5) (lines 839–932) | Scalar equations, non-vanishing in $\dim \ge 4$, equal-type half-coefficient equation | `TwoGenerated.lean`: `dim51_one`, `dim51_two`, `dim51_three`, `dim51_four`, `dim51_five` |
| Sec. 2, `` (1)–(10) (lines 938–1065) | Ten multiplication identities when $\lambda = \lambda' = \delta = \delta' = 2\alpha_b = 2\beta_a$ | `EqualType.lean`: `compLD_mul_comp00_comm`, `compL0_sq_eq_comp0D_sq`, `compL0_sub_comp0D_eq_symm`, `equal_type_*`, `equal_type_identities` |
| Sec. 2, `` (1)–(5) (lines 1068–1137) | Decomposition of $a_{\lambda,\lambda}, a_{0,0}$ and contradiction for $\dim \ge 4$ | `EqualType.lean`: `equal_type_symm_compLD_formula`, `equal_type_symm_comp00_formula`, `equal_type_symm_compLD_decomp`, `equal_type_symm_comp00_off_pp`, `finrank_le_three_of_equal_type_half_coeff` |
| Sec. 2.1, `` (1)–(2) (lines 1158–1220) | Generating $A$ by $a$ and a Miyamoto image $a^\tau$ in $\dim \in \{4, 5\}$ | `EqualType.lean`: `exists_miyamoto_four_le_finrank_adjoin`, `exists_miyamoto_adjoin_eq_top_of_finrank_eq_four`, `exists_miyamoto_adjoin_eq_top_of_finrank_eq_five` |
| Sec. 2.1, `` (lines 1227–1241) | Every $2$-generated primitive axial algebra has $\dim_F A \le 3$ | `EqualType.lean`: `finrank_le_three_of_two_axes`, `finrank_adjoin_two_axes_le_three` |

## Verification Commands

Run sequentially from repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2111_14164'
lake exe module-system 'Papers.arxiv_2111_14164'
```
