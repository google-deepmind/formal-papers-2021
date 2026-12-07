# Euclidean Algebras (Lean 4 Formalization)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled text of `main.tex` (`arXiv:2107.04896v2`, Xingde Dai and Wei Huang, *Euclidean Algebras*, submitted 2021-07-10). Every discrepancy listed here is backed by a compiling Lean 4 counterexample on genuine carriers satisfying the paper's standing assumptions, paired with its proved sharp replacement.

---

### 1. Group Algebra vs. Quotient Algebra (Abstract, Section 1, and Section 7)

- **Source location**: `arXiv:2107.04896v2`, Abstract (line 128), Section 1 (line 148), and Section 7 (lines 929–933).
- **Note**: The source describes $\mathbb{R}_n$ ($n \ge 2$) as the group algebra $\mathbb{R}[\mathfrak{G}_n]$ of the cyclic shift group $\mathfrak{G}_n = \{\mathfrak{g}^\ell \mid \ell = 1, \dots, 2n\}$, stating in particular that $\mathbb{C} = \mathbb{R}[\mathfrak{G}_2] = \mathbb{R}_2$. Because $\mathfrak{G}_n$ has order $2n$ (`natCard_shiftGroup`), the group algebra $\mathbb{R}[\mathfrak{G}_n]$ has real dimension $2n \ne n = \dim_{\mathbb{R}} \mathbb{R}_n$ for every $n \ge 1$ (for $n = 2$, $\dim_{\mathbb{R}} \mathbb{R}[\mathfrak{G}_2] = 4 \ne 2$).
- **Lean counterexample**: `EuclideanAlgebra.finrank_monoidAlgebra_shiftGroup` and `EuclideanAlgebra.finrank_monoidAlgebra_shiftGroup_ne` (`Papers/arxiv_2107_04896/Hypercomplex.lean`), proving `Module.finrank ℝ (MonoidAlgebra ℝ (shiftGroup n)) = 2 * n` and `Module.finrank ℝ (MonoidAlgebra ℝ (shiftGroup n)) ≠ Module.finrank ℝ (EuclideanAlgebra n)` for all `1 ≤ n`.
- **Formalized statement**: `EuclideanAlgebra.ker_groupAlgebraToEuclidean` and `EuclideanAlgebra.groupAlgebraQuotAlgEquiv` establish the `ℝ`-algebra isomorphism identifying `EuclideanAlgebra n` with the quotient `MonoidAlgebra ℝ (shiftGroup n) ⧸ Ideal.span {MonoidAlgebra.single (shiftGroupGen n ^ n) 1 + 1}`, modulo the relation $\mathfrak{g}^n + I_n = 0$.

---

### 2. Norm Notation and 2D Unoriented-Angle Relation in Direction-Cosine Expansion (Section 3, Remark 4)

- **Source location**: `arXiv:2107.04896v2`, Section 3, Remark 4 (lines 327–333 and 355–360), referencing Remark 1 (line 309) and Remark 2 (line 314).
- **Statement discrepancies**:
  1. Remark 2 defines the double-bar quantity $\|\mathbf{u}\| \equiv |\det \varsigma(\mathbf{u})|$, while Remark 1 denotes the Euclidean norm by $|\mathbf{u}|$. Remark 4 then writes $\mathbf{u} = \|\mathbf{u}\| [u_1 / \|\mathbf{u}\|, \dots, u_n / \|\mathbf{u}\|] = \|\mathbf{u}\| [\cos \theta_1, \dots, \cos \theta_n]$ (lines 330–331). Using the determinant norm `detNorm u` makes $u_k / \mathrm{detNorm}(u) \ne \cos \theta_k$ even for $u = 2 \cdot \mathbf{e}_1 \in \mathbb{R}_2$ (where $\mathrm{detNorm}(u) = 4 \ne 2 = |u|$), and $\mathrm{detNorm}(u) = 0$ on nonzero zero divisors such as $\mathbf{e}_1 - \mathbf{e}_2 + \mathbf{e}_3 \in \mathbb{R}_3$.
  2. Line 333 defines $\theta_k$ ($k = 1, \dots, n$) as the (unoriented) angle between $\mathbf{u}$ and $\mathbf{e}_k$ (`InnerProductGeometry.angle u (basisVec n j) ∈ [0, π]`), and line 360 states that for $n = 2$, $\theta_2 = \frac{\pi}{2} - \theta_1$ for $\mathbf{u} = [u_1, u_2] \in \mathbb{R}_2$ without quadrant restriction. Because unoriented angles take values in $[0, \pi]$, $\theta_2 = \frac{\pi}{2} - \theta_1$ fails outside the first quadrant: at $\mathbf{u} = -\mathbf{e}_1$, $\theta_1 = \pi$ and $\theta_2 = \frac{\pi}{2} \ne -\frac{\pi}{2}$; at $\mathbf{u} = -\mathbf{e}_2$, $\theta_1 = \frac{\pi}{2}$ and $\theta_2 = \pi \ne 0$.
- **Lean counterexamples**: `EuclideanAlgebra.detNorm_ne_norm_remark_four` and `EuclideanAlgebra.angle_two_counterexample` (`Papers/arxiv_2107_04896/DirectionCosines.lean`).
- **Amended statements**: `EuclideanAlgebra.coord_div_norm_eq_cos_angle` and `EuclideanAlgebra.direction_cosine_expansion` prove `u = ‖u‖ • ∑ j, Real.cos (InnerProductGeometry.angle u (basisVec n j)) • basisVec n j` for every `u ≠ 0` using the Euclidean norm `‖u‖`; `EuclideanAlgebra.angle_two_eq_pi_div_two_sub_iff` (and `angle_two_nonneg_eq_pi_div_two_sub`) proves the exact equivalence `InnerProductGeometry.angle u (basisVec 2 1) = Real.pi / 2 - InnerProductGeometry.angle u (basisVec 2 0) ↔ 0 ≤ coord 0 u ∧ 0 ≤ coord 1 u` for `u ≠ 0`; and `EuclideanAlgebra.polar_expansion_two` establishes the unrestricted 2D polar decomposition `u = ‖u‖ • (Real.cos θ • basisVec 2 0 + Real.sin θ • basisVec 2 1)` via the oriented complex argument `θ = (equivComplex u).arg`.

---

### 3. Additive Closure of Zero Divisors (Section 4, Theorem 4.1(1))

- **Source location**: `arXiv:2107.04896v2`, Section 4, Theorem 4.1(1) (lines 446, 455–460; see also line 458 omitting $|\cdot|$ around $\det \varsigma(\mathbf{u})$ and line 471 printing $\mathbf{e}_n$ for $\mathbf{e}_1$).
- **Note**: Part (1) states that for every $n \ge 3$, the zero-divisor set $\mathfrak{Z}_{\mathbb{R}_n}$ is a closed ideal of $\mathbb{R}_n$, while the proof verifies closedness only. Although $\mathfrak{Z}_{\mathbb{R}_n}$ is closed, contains $0$, and is closed under multiplication by any element of $\mathbb{R}_n$, it is never closed under addition for $n \ge 3$, and hence is not an ideal.
- **Lean counterexamples**:
  - Concrete $n = 3$ witness (`EuclideanAlgebra.three_zeroDivisor_add_notMem`): in 0-based coordinates, $x = \mathbf{e}_0 - \mathbf{e}_1 + \mathbf{e}_2$ and $y = 2\mathbf{e}_0 + \mathbf{e}_1 - \mathbf{e}_2$ satisfy $x \cdot y = 0$ (hence both lie in `zeroDivisorSet 3`), while $x + y = 3 \cdot \mathbf{1} \notin \mathrm{zeroDivisorSet}\ 3$.
  - Concrete $n = 4$ witnesses (`EuclideanAlgebra.four_zeroDivisor_add_notMem` and `EuclideanAlgebra.four_zeroDivisor_add_smul_one_notMem`).
  - General $n \ge 3$ refutation (`EuclideanAlgebra.exists_zeroDivisor_add_notMem` and `EuclideanAlgebra.not_exists_ideal_zeroDivisorSet`, `Papers/arxiv_2107_04896/ZeroDivisors.lean`), using a proper coprime factorization $X^n + 1 = p q$ over $\mathbb{R}$ and Bézout identity $a p + b q = 1$.
- **Formalized statement**: `EuclideanAlgebra.unitGroup_spec` (`Papers/arxiv_2107_04896/ZeroDivisors.lean`) replaces the ideal claim in part (1) with closedness, membership of `0`, left and right multiplicative absorption (`mul_mem_zeroDivisorSet_left`, `mul_mem_zeroDivisorSet_right`), and `not_exists_ideal_zeroDivisorSet`.

---

### 4. Second Zero-Divisor Plane in $\mathbb{R}_4$ (Section 4, Example 4.1 and Section 8, Item 5)

- **Source location**: `arXiv:2107.04896v2`, Section 4, Example 4.1 (lines 521–528), repeated in Section 8, item 5 (lines 1111–1115).
- **Note**: The second 2-dimensional plane of $\mathfrak{Z}_{\mathbb{R}_4}$ is written in 1-based coordinates as $\{[s, t, s - \sqrt{2}t, \sqrt{2}s - t] \mid s, t \in \mathbb{R}\}$. Setting $s = 1, t = 0$ yields $\mathbf{u} = [1, 0, 1, \sqrt{2}]$, for which $\det \varsigma(\mathbf{u}) = (1 - 1 + 0)^2 + (2 - 0 + 2)^2 = 16 \ne 0$, so $\mathbf{u}$ is a unit rather than a zero divisor.
- **Lean counterexample**: `EuclideanAlgebra.four_paper_plane_two_notMem` (`Papers/arxiv_2107_04896/ZeroDivisors.lean`), proving that `u = basisVec 4 0 + basisVec 4 2 + √2 • basisVec 4 3` satisfies the printed plane equations yet has determinant `16`, `u ∉ zeroDivisorSet 4`, and `IsUnit u`.
- **Formalized statement**: `EuclideanAlgebra.mem_zeroDivisorSet_four_iff` (`Papers/arxiv_2107_04896/ZeroDivisors.lean`) and `EuclideanAlgebra.zeroDivisorSet_four_eq_union` (`Papers/arxiv_2107_04896/HaarMeasure.lean`) establish the exact two-plane decomposition using the true second plane $\{[s, t, -s - \sqrt{2}t, \sqrt{2}s + t] \mid s, t \in \mathbb{R}\}$.

---

### 5. Closed-Form Laplacians in Example 6.1 (Section 6)

- **Source location**: `arXiv:2107.04896v2`, Section 6, Example 6.1 (lines 808–813 and 852–858; additionally, in the preceding Section 6 derivation on line 676, $-\mathbf{w}^k$ is printed for $+\mathbf{w}^k$, while lines 677–690 have the true signs).
- **Note**: For $f(\mathbf{x}) = \mathbf{x}^2$ on $\mathbb{R}_{2k-1}$ ($k > 1$), the source writes the component Laplacian $\sum_{\ell=1}^{2k-1} \frac{\partial^2 f_m}{\partial x_\ell^2}$ as $m + 1$ when 1-based $m$ is odd and $-m - 2k$ when 1-based $m$ is even. Because for each index $m$ there is a unique diagonal square $\pm x_j^2$ contributing $\pm 2$, the actual Laplacians are constant: $2$ when $m$ is 1-based odd (0-based even), and $-2$ when $m$ is 1-based even (0-based odd). The qualitative conclusion of Example 6.1—that $f_m$ is never harmonic—remains valid.
- **Lean counterexample**: `EuclideanAlgebra.ex_odd_paper_formula_counterexample` (`Papers/arxiv_2107_04896/AnalyticFunctions.lean`), verifying at $k = 2$ ($n = 3$) that the actual Laplacians equal `-2` and `2` rather than `-(2 : ℝ) - 2 * 2` and `(3 : ℝ) + 1`.
- **Formalized statement**: `EuclideanAlgebra.laplacian_coord_sq_odd` and `EuclideanAlgebra.not_harmonicOnNhd_coord_sq_odd` (`Papers/arxiv_2107_04896/AnalyticFunctions.lean`), proving the exact `±2` Laplacian formula and non-harmonicity for every $k > 1$ and every coordinate index.

---

### 6. Solutions of $\mathbf{v}^2 = \pm 1$ in $\mathbb{R}_4$, Isomorphism with Davenport's Algebra, and the Section 7 Conjecture (Section 7)

- **Source location**: `arXiv:2107.04896v2`, Section 7, lines 969–996, Theorem 7.1, and the Section 7 conjecture on lines 999–1003.
- **Note**:
  1. Solving $\mathbf{v}^2 = \pm 1$ in $\mathbb{R}_4$ (`lines 960–967`), the paper overlooks the branch $a_1 = a_3 = 0$, $a_2 = \pm a_4$, $2 a_2^2 = 1$ (1-indexed), stating that there are only 4 solutions $\{\pm \mathbf{e}_1, \pm \mathbf{e}_3\}$ (`lines 989–990`) and hence concluding in Theorem 7.1 (`lines 992–996`) that $\mathbb{R}_4$ admits no basis of elements squaring to $\pm 1$ and is not algebraically isomorphic to Davenport's 4-dimensional algebra $A$. In fact, $\mathbf{v}^2 = \pm 1$ has **8 distinct solutions** in $\mathbb{R}_4$: $\pm \mathbf{e}_1, \pm \mathbf{e}_3, \pm \frac{1}{\sqrt{2}}(\mathbf{e}_2 + \mathbf{e}_4), \pm \frac{1}{\sqrt{2}}(\mathbf{e}_2 - \mathbf{e}_4)$.
  2. Using $\{1, \mathbf{e}_3, \frac{1}{\sqrt{2}}(\mathbf{e}_2 + \mathbf{e}_4), \frac{1}{\sqrt{2}}(\mathbf{e}_4 - \mathbf{e}_2)\}$ (1-indexed) yields a basis of $\mathbb{R}_4$ whose elements square to $\pm 1$ and satisfy Davenport's exact multiplication table, giving an explicit $\mathbb{R}$-algebra isomorphism $\mathbb{R}_4 \cong A$.
  3. The conjecture on lines 1000–1003 asserting that no $\mathbb{R}_n$ with $n \ge 3$ admits a basis of elements squaring to $\pm 1$ holds for all odd $n \ge 3$ and fails for every even $n = 2k \ge 2$ (as $\mathbb{R}_{2k} \cong \mathbb{C}^k$).
- **Counterexample and formalization**:
  - `EuclideanAlgebra.sq_eq_one_or_neg_one_four_iff` and `EuclideanAlgebra.nodup_sq_eq_one_or_neg_one_four` (`Papers/arxiv_2107_04896/Hypercomplex.lean`): exact classification and distinctness of all 8 solutions.
  - `EuclideanAlgebra.davenportBasisInR4`, `EuclideanAlgebra.davenportBasisInR4_sq`, `EuclideanAlgebra.euclideanFourAlgEquivDavenport`, and `EuclideanAlgebra.not_thm_n_eq_four`: explicit basis and isomorphism `EuclideanAlgebra 4 ≃ₐ[ℝ] DavenportAlgebra` refuting Theorem 7.1.
  - `EuclideanAlgebra.not_exists_basis_sq_eq_pm_one_of_odd`, `EuclideanAlgebra.evenAlgEquivComplexPi`, and `EuclideanAlgebra.exists_basis_sq_eq_pm_one_of_even`: complete odd/even classification resolving the Section 7 conjecture.

---

### 7. Compact Containment in the Mean Value Theorem (Section 6, Theorem 6.2)

- **Source location**: `arXiv:2107.04896v2`, Section 6, Theorem 6.2 (lines 870–890).
- **Note**: Theorem 6.2 writes the containment hypothesis as $b(\mathbf{a}, r) \subset \Omega$ while integrating over the boundary sphere $\partial b(\mathbf{a}, r)$. To ensure that the boundary sphere `Metric.sphere a r` lies within the domain of analyticity $\Omega$ (matching Axler–Bourdon–Ramey), the formalization expresses this hypothesis as compact containment `Metric.closedBall a r ⊆ Ω` (which together with `0 < r` implies `a ∈ Ω`).
- **Formalized statement**: `EuclideanAlgebra.meanValue_analyticOn` (`Papers/arxiv_2107_04896/AnalyticFunctions.lean`).

## Source & Attribution

- **Title**: *Euclidean Algebras*
- **Authors / Creators**: Xingde Dai and Wei Huang
- **Copyright**: Copyright © 2021 Xingde Dai and Wei Huang (retained by the authors under the source license).
- **Source**: [arXiv:2107.04896](https://arxiv.org/abs/2107.04896) (`arXiv:2107.04896v2`, submitted 2021-07-10; no DOI supplied in source metadata).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), canonical URL <https://creativecommons.org/licenses/by/4.0/>, legal code <https://creativecommons.org/licenses/by/4.0/legalcode>.
- **Disclaimer of Warranties**: The source preprint is licensed under CC BY 4.0 and provided as-is without warranties of any kind (see Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2107_04896.lean` and `Papers/arxiv_2107_04896/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2107.04896v1`, translating mathematical definitions, statements, and proofs into Lean 4 and documenting verified statement discrepancies and repairs. No endorsement by, sponsorship from, or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview & Verification Scope

This formalization covers all compiled sections (Sections 1–8) of `main.tex` (`arXiv:2107.04896v2`), proved unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

- **Canonical carriers**: `EuclideanAlgebra n` wraps `EuclideanSpace ℝ (Fin n)` with commutative unital `ℝ`-algebra structure transported from the negacyclic shift subalgebra `M_n = shiftSubalgebra n ⊆ Matrix (Fin n) (Fin n) ℝ`, preserving Hilbert norm, Euclidean distance, Borel measurable structure, and Lebesgue volume (`toEuclideanEquiv n`, `measurePreserving_toEuclideanEquiv n`). Similarly, `DavenportAlgebra` models Davenport's 4-dimensional algebra on `EuclideanSpace ℝ (Fin 4)` via `ℂ × ℂ`, and `UnitGroup n` carries its `CommGroup`, `IsTopologicalGroup`, and `LocallyCompactSpace` structures as the open subset `{x | IsUnit x}`.
- **Indexing & routine formalization conventions**: Coordinates are 0-indexed over `Fin n` (`basisVec n 0 = 1`, `genW n hn = basisVec n 1`), matching 1-based `{e_1, ..., e_n}` in the paper. Open sets in Section 6 use `IsOpen Ω` (without requiring connectedness, generalizing `"open region"`), and the mean value theorem (`meanValue_analyticOn`) expresses `b(a, r) ⊂ Ω` as `Metric.closedBall a r ⊆ Ω` (compact containment matching Axler–Bourdon–Ramey, which together with `0 < r` yields `a ∈ Ω`; see [Formalization Notes, Item 7](#7-compact-containment-in-the-mean-value-theorem-section-6-theorem-62)). Uncompiled `%`-commented blocks in `main.tex` are excluded.

---

## Module Architecture & Source Correspondence

| Module | Source sections / labels | Main Lean declarations |
|:--- |:--- |:--- |
| `Algebra.lean` | §2 (Theorem 2.1, (2.1)), §3 Remarks 1–5 (Lemma 3.1) | `shiftMatrix`, `shiftLinearMap`, `shiftMatrix_pow_eq_fromBlocks`, `shiftMatrix_pow_n`, `shiftGroup`, `natCard_shiftGroup`, `shiftSubalgebra`, `shiftSubalgebraBasis`, `finrank_shiftSubalgebra`, `inv_mem_shiftSubalgebra`, `varsigMatrix`, `varsigEquiv`, `varsigAlgEquiv`, `algEquivPolyQuot`, `rfield_algebra`, `basisVec_mul_basisVec`, `genW`, `inv_genW_pow`, `detNorm`, `detNorm_mul`, `equivComplex`, `detNorm_two_eq`, `mul_eq_zero_iff_two`, `varsigRow`, `norm_varsigRow_eq`, `coord_mul_eq_inner`, `mul_eq_vecMul_varsigMatrix` |
| `CalculusBridge.lean` | Multivariable calculus helper for §6 | `partialDeriv`, `HasPartialDerivAt`, `hasFDerivAt_of_continuousOn_partialDeriv`, `contDiffOn_one_of_partialDeriv`, `contDiffOn_two_of_secondPartialDeriv`, `partialDeriv_comm_of_contDiffOn`, `laplacian_eq_sum_partialDeriv`, `harmonicOnNhd_of_contDiffOn_sum_partialDeriv_eq_zero` |
| `ZeroDivisors.lean` | §4 (Lemma 4.1, Theorem 4.1, Example 4.1) | `volume_mvPolynomial_zeroSet_euclideanAlgebra_eq_zero`, `zeroDivisorSet`, `unitSet`, `detVarsigPoly`, `isClosed_zeroDivisorSet`, `mul_mem_zeroDivisorSet_left`, `smul_mem_zeroDivisorSet`, `volume_zeroDivisorSet`, `UnitGroup`, `unitGroupMulEquiv`, `unitGroup_spec`, `three_zeroDivisor_add_notMem`, `exists_zeroDivisor_add_notMem`, `not_exists_ideal_zeroDivisorSet`, `det_varsigMatrix_four`, `mem_zeroDivisorSet_four_iff`, `four_paper_plane_two_notMem` |
| `DirectionCosines.lean` | §3 Remarks 3–4 | `equivComplex_genW`, `coord_div_norm_eq_cos_angle`, `direction_cosine_expansion`, `angle_two_eq_pi_div_two_sub_iff`, `angle_two_nonneg_eq_pi_div_two_sub`, `angle_two_counterexample`, `polar_expansion_two`, `detNorm_ne_norm_remark_four` |
| `Hypercomplex.lean` | §1 & §7 (Theorem 7.1, §7 conjecture), §8 items 1–4 | `groupAlgebraToEuclidean`, `ker_groupAlgebraToEuclidean`, `groupAlgebraQuotAlgEquiv`, `finrank_monoidAlgebra_shiftGroup_ne`, `DavenportAlgebra`, `davenportAlgEquivComplexProd`, `davenport_mul_table`, `davenportBasis`, `dist_four_eq`, `mul_four_basis_table`, `varsigFourMatrix`, `mul_four_eq_vecMul`, `detNorm_four_mul`, `sq_eq_one_or_neg_one_four_iff`, `nodup_sq_eq_one_or_neg_one_four`, `davenportBasisInR4`, `euclideanFourAlgEquivDavenport`, `not_thm_n_eq_four`, `not_exists_basis_sq_eq_pm_one_of_odd`, `evenAlgEquivComplexPi`, `exists_basis_sq_eq_pm_one_of_even` |
| `HaarMeasure.lean` | §5 (Theorem 5.1), §8 items 5–6 | `unitGroupBaseMeasure`, `haarDensity`, `euclideanAlgebraHaar`, `euclideanAlgebraHaar_apply`, `euclideanAlgebraHaar_real_apply`, `haarMeasure_and_unique`, `zeroDivisorSet_four_eq_union`, `euclideanAlgebraHaar_four_real_apply` |
| `AnalyticFunctions.lean` | §6 ((6.1), Theorem 6.1, Cor. 6.1, Example 6.1, Theorem 6.2, Theorem 6.3) | `HasEuclideanDerivAt`, `euclideanDeriv`, `algPartialDeriv`, `HasEuclideanDerivAt.euclideanDeriv_eq_inv_basisVec_mul`, `IsEuclideanAnalyticOn`, `cauchyRiemann_analyticOn`, `pairwise_laplacian_analyticOn`, `sum_algPartialDeriv_coord_eq_zero`, `harmonicOnNhd_coord_analyticOn`, `harmonicOnNhd_analyticOn`, `polynomial_isEuclideanAnalyticOn`, `corollary_poly_harmonic`, `laplacian_coord_sq_odd`, `not_harmonicOnNhd_coord_sq_odd`, `ex_odd_paper_formula_counterexample`, `sphereProbMeasure`, `meanValue_analyticOn`, `liouville_entire` |
| `Papers/arxiv_2107_04896.lean` | Paper umbrella | Re-exports all seven submodules |

---
