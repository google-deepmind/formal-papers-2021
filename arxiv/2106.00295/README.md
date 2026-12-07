# On the Polyhedrality of the Chvátal–Gomory Closure (`arXiv:2106.00295v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Haoran Zhu, *"On the Polyhedrality of the Chvátal–Gomory Closure"* (`arXiv:2106.00295v1`), developed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using no extra axioms or conjectured hypotheses.

## Formalization Notes

The items below document five statement- or proof-level boundary discrepancies observed while formalizing `CGclosure_arxiv.tex` (`arXiv:2106.00295v1`). Every item is backed by compiling Lean counterexample theorems on genuine Euclidean sets satisfying all stated hypotheses of `arXiv:2106.00295v1`, together with the corresponding sharp formalized statements proved under standard Lean axioms.

---

### 1. Intersection with $K$ in the Definition of the Chvátal–Gomory Closure

- **Compiled source (`arXiv:2106.00295v1`)**: Section 1, eq. (1), lines 141–143 (`K' := \bigcap_{c \in \Z^n} \{x \in \R^n \mid c x \le \lfloor \sigma_K(c) \rfloor\}`), and Section 4.2, Example 3, lines 927–929.
- **Note**: For an irrational-slope line or full-dimensional irrational-slope slab $K \subseteq \R^2$, every nonzero $c \in \Z^2$ has $\sigma_K(c) = +\infty$, while $\sigma_K(0) = 0$. Thus the un-intersected intersection `rawCGClosure K = \bigcap_{c \in \Z^n} \{x \mid c x \le \lfloor \sigma_K(c) \rfloor\}` equals all of $\R^2$ (`Set.univ`, which is a rational polyhedron), rather than $K$ itself (which is non-polyhedral in the line case and an irrational polyhedron in the slab case). Defining $K' := K \cap \bigcap_{c \in \Z^n} \{x \in \R^n \mid c x \le \lfloor \sigma_K(c) \rfloor\}$ (`cgClosure K`) restores $K' \subseteq K$ and preserves $K' = K$ in Example 3; the two formulas coincide whenever `rawCGClosure K \subseteq K`.
- **Lean counterexamples**:
  - `Papers.arxiv_2106_00295.irrationalLine` (in `ExamplesAndErrata.lean`): `rawCGClosure_irrationalLine` proves `rawCGClosure irrationalLine = Set.univ`, `rawCGClosure_irrationalLine_ne` proves `rawCGClosure irrationalLine ≠ irrationalLine`, while `cgClosure_irrationalLine` and `not_isRationalPolyhedron_cgClosure_irrationalLine` confirm `cgClosure irrationalLine = irrationalLine` and that it is not a rational polyhedron.
  - `Papers.arxiv_2106_00295.irrationalSlab` (in `ExamplesAndErrata.lean`): `isMotzkinDecomposable_irrationalSlab` shows that the full-dimensional slab $K = \{x \in \R^2 \mid -2 \le \sqrt{2}\, x_0 - x_1 \le 2\}$ is Motzkin-decomposable with $(0, 0) \in \mathrm{int}(K) \cap \Z^2$, yet `rawCGClosure_irrationalSlab` gives `rawCGClosure irrationalSlab = Set.univ` (rational polyhedral) while `cgClosure_irrationalSlab` and `not_isRationalPolyhedron_cgClosure_irrationalSlab` show `cgClosure irrationalSlab` is not a rational polyhedron.
- **Amended formalization**: `cgClosure` in `Defs.lean` is defined as `K ∩ rawCGClosure K`, with bridge `cgClosure_eq_rawCGClosure_of_subset` when `rawCGClosure K ⊆ K`.

---

### 2. Distinctness of Cut Normals in Conical Convergence of CG Cuts

- **Compiled source (`arXiv:2106.00295v1`)**: Section 3, ``, lines 396–418.
- **Note**: The lemma states that *any* sequence $\{(r^i, \lfloor \sigma_K(r^i) \rfloor)\}_{i \in \N} \subseteq \Omega_{\mathrm{CG}}$ has a subsequence conically converging to a valid inequality $r^* x \le r^*_0$ of $K$. However, the proof (line 404) passes to a subsequence with $\|r^i\| \to \infty$, which fails for sequences taking only finitely many values (such as a constant sequence).
- **Lean counterexample**: `K_half` and `w_const` in `ExamplesAndErrata.lean`: for $K = \{1/2\} \subseteq \R^1$, `w_const_mem_cgCutSet` proves every term of the constant sequence `w_const i = liftCut (intVec ![1]) 0` belongs to `cgCutSet K_half`, and `not_exists_subseq_conicallyConverges_valid_w_const` proves that no subsequence of `w_const` conically converges to a lifted valid inequality of `K_half`.
- **Amended formalization**: `exists_conicallyConverges_validInequality_of_cgCutSet` (requiring `Function.Injective r`) and `exists_subseq_conicallyConverges_validInequality_of_mem_cgCutSet` (requiring `Function.Injective w`) in `ClosedConvexCG.lean`. Because Theorem 1 (`isCGFinitelyGenerated_iff_exists_finset_subset`) applies this lemma only to sequences of distinct elements of $\Omega_{\mathrm{CG}}$, the proof of Theorem 1 is unaffected.

---

### 3. Nonemptiness of the Finite CG Relaxation in Closed-Cone Membership

- **Compiled source (`arXiv:2106.00295v1`)**: Section 3, ``, lines 495–520.
- **Note**: The statement assumes only that some finite subset $F \subseteq \Z^n$ satisfies $P := \{x \in \R^n \mid f x \le \lfloor \sigma_K(f) \rfloor, \forall f \in F\} \subseteq K$, and concludes that every $v \in \cl\cone(\Omega_{\mathrm{CG}})$ lies in $\cone(\Lambda_v)$ for a finite $\Lambda_v \subseteq \Omega_{\mathrm{CG}}$. However, the dichotomy in the proof (line 509) relies on `prop: valid_ineq_for_closure` (`\I(\Omega) \neq \emptyset`) to deduce that valid cuts of $P$ lie in $\cone(\{(f, \lfloor \sigma_K(f) \rfloor) : f \in F\} \cup \{e_{n+1}\})$. When $P = \emptyset$, Proposition 1 does not apply and the conclusion can fail.
- **Lean counterexample**: `iceCreamHalf` in `IceCreamCounterexample.lean`: for the closed convex set $K = \{(x_0, x_1, x_2, 1/2) \in \R^4 \mid x_2 \ge 0,\ x_0^2 + x_1^2 \le x_2^2\}$, `iInter_cgHalfspace_iceCreamHalf_eq_empty` shows that $F = \{e_4, -e_4\}$ gives $P = \emptyset \subseteq K$, while `not_exists_finset_cgCutSet_hull_iceCreamHalf` proves that `liftCut (WithLp.toLp 2 ![1, Real.sqrt 2, -Real.sqrt 3, 0]) 0` lies in `closedConeHull (cgCutSet iceCreamHalf)` (via rational Diophantine approximations) yet outside `PointedCone.hull ℝ Λ` for every finite subset $\Lambda \subseteq \mathrm{cgCutSet}(K)$.
- **Amended formalization**: `exists_finset_cgCutSet_hull_of_mem_closedConeHull` in `ClosedConvexCG.lean` makes `(⋂ f ∈ F, cgHalfspace K f).Nonempty` explicit. Moreover, Theorem 1 (`isCGFinitelyGenerated_iff_exists_finset_subset`) remains unconditionally true as stated because $P = \emptyset$ directly forces `cgClosure K = ∅ = P`.

---

### 4. Nonemptiness of $K'$ in Recession-Cone Invariance and Theorem 2

- **Compiled source (`arXiv:2106.00295v1`)**: Section 4.2, `` (lines 888–901) and Section 1.1, `` implications $(1) \to (3)$ and $(2) \to (3)$ (lines 180–188, proved in lines 905–908).
- **Note**: Lemma 14 states $\rec(K) = \rec(K')$ for every closed convex set $K$. The proof checks $\rec(K) \subseteq \rec(K')$ and assumes $\rec(K') \subseteq \rec(K)$ from $K' \subseteq K$. However, when $K' = \emptyset$, $\rec(\emptyset)$ is the entire space $\R^n$ whereas $\rec(K)$ need not be $\R^n$. Consequently, for a Motzkin-decomposable set $K$ with $K' = \emptyset$ and non-rational-polyhedral $\rec(K)$, conditions $(1)$ and $(2)$ of Theorem 2 hold ($K' = \emptyset$ is finitely generated and a rational polyhedron) while condition $(3)$ fails.
- **Lean counterexample**: `motzkinEmptyCG` in `ExamplesAndErrata.lean`: for $K = [0, 1] \times [0, 1] \times [1/4, 3/4] + \cone\{(1, \sqrt{2}, 0)\} \subseteq \R^3$, `isMotzkinDecomposable_motzkinEmptyCG` verifies Motzkin decomposability, `cgClosure_motzkinEmptyCG_eq_empty` and `isCGFinitelyGenerated_motzkinEmptyCG` prove $K' = \emptyset$ is finitely generated (and rational polyhedral), while `recessionCone_motzkinEmptyCG_ne` proves $\rec(K') \neq \rec(K)$ and `not_isRationalPolyhedralCone_recessionCone_motzkinEmptyCG` proves $\rec(K)$ is not a rational polyhedral cone.
- **Amended formalization**: `recessionCone_cgClosure_eq` (`StickyFace.lean`) and `isCGFinitelyGenerated_tfae_of_isMotzkinDecomposable` (`MotzkinDecomposable.lean`) include the hypothesis `(cgClosure K).Nonempty`. Note that implication $(3) \to (1) \to (2)$ (`exists_finset_cgHalfspace_subset_of_isMotzkinDecomposable` and `isCGFinitelyGenerated_of_isMotzkinDecomposable_of_isRationalPolyhedralCone`) and Corollary 1 (`isRationalPolyhedron_cgClosure_iff_isConvexPolyhedron_integerHullEuc`) hold unconditionally as stated (an interior integer point in Corollary 1 guarantees $K' \neq \emptyset$).

---

### 5. Non-Validity of $x_1 \ge 1, x_2 \ge 1$ on $K_1'$ in the Proof of Example 1

- **Compiled source (`arXiv:2106.00295v1`)**: Section 4, ``, lines 621.
- **Note**: Example 1 correctly asserts that for $K_1 = \{x \in \R^2_+ \mid x_1 x_2 \ge 2\}$, the Chvátal–Gomory closure $K_1'$ is not finitely generated. However, line 621 argues that if $K_1'$ were finitely generated, it would have facet-defining inequalities $x_1 \ge 1$ and $x_2 \ge 1$ because $\conv(K_1 \cap \Z^2) \subseteq K_1' \subseteq K_1$ and $\rec(K_1') = \R^2_+$. In reality, $x_1 \ge 1$ and $x_2 \ge 1$ are not valid for $K_1'$: for every $\varepsilon > 0$, the point $(\varepsilon, 4/\varepsilon)$ lies in $K_1'$.
- **Lean witness**: In `ExamplesAndErrata.lean`, `half_eight_mem_cgClosure_hyperbolaSet1` proves `(1/2, 8) ∈ cgClosure hyperbolaSet1` (violating $x_0 \ge 1$), `eps_four_div_mem_cgClosure_hyperbolaSet1` proves `WithLp.toLp 2 ![ε, 4 / ε] ∈ cgClosure hyperbolaSet1` for every `0 < ε`, and `not_isCGFinitelyGenerated_hyperbolaSet1` gives a complete valid proof of Example 1's conclusion (`¬ IsCGFinitelyGenerated hyperbolaSet1`).

## Source & Attribution

- **Title**: *On the Polyhedrality of the Chvátal–Gomory Closure*
- **Author(s)**: Haoran Zhu
- **Copyright**: Copyright © 2021 Haoran Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.00295 (`arXiv:2106.00295v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All formalizable definitions, propositions, lemmas, theorems, corollaries, concrete examples (Examples 1–3), and Appendices A–C from `CGclosure_arxiv.tex` (`arXiv:2106.00295v1`) are formalized in `namespace Papers.arxiv_2106_00295`.
- **Carriers**: Statements are phrased on `EuclideanSpace ℝ (Fin n)` (and `EuclideanSpace ℝ (Fin (n + 1))` for lifted cuts), `PointedCone`, `Set.recessionCone ℝ`, `convexHull ℝ`, and `integerHull`, connecting directly to `PaperLib.Optimization.IntegerProgramming.ChvatalGomory.elemCGClosure` (`ofLp_image_cgClosure`), Meyer's theorem (`PaperLib.Optimization.IntegerProgramming.IntegerHull.Meyer`), Gordan's lemma, Kronecker's theorem, Minkowski–Weyl duality, and Carathéodory's theorem.
- **Boundary refinements**: Four intermediate/equivalence results in `arXiv:2106.00295v1` require mild standard boundary hypotheses (intersecting the Chvátal–Gomory half-spaces with `K`, distinct cut normals in conical convergence, and nonemptiness in affine Farkas and recession-cone invariance), and one intermediate proof remark in Example 1 asserts a stronger inequality than holds on `cgClosure hyperbolaSet1`. Each point is proved cleanly with the sharp hypothesis and paired with a compiling Euclidean counterexample; see `## Formalization Notes`. Note that Theorem 1 (`isCGFinitelyGenerated_iff_exists_finset_subset`) and Corollary 1 (`isRationalPolyhedron_cgClosure_iff_isConvexPolyhedron_integerHullEuc`) hold as stated (the interior integer point hypothesis in Corollary 1 already guarantees `(cgClosure K).Nonempty`).

## Section-to-Module Map

| Paper section / item | Lean module | Key declarations |
|:--- |:--- |:--- |
| §1, eq. (1), §2–§3 defs | `Defs.lean` | `supportFun`, `erealFloor`, `cgHalfspace`, `rawCGClosure`, `cgClosure`, `ofLp_image_cgClosure`, `IsCGFinitelyGenerated`, `IsRationalPolyhedron`, `IsRationalPolyhedralCone`, `liftCut`, `cutClosure`, `cgCutSet` |
| §1.1 (`Motzkin`), §2 Lemmas 1–2, §3 Lemmas 6–7 | `Prelim.lean` | `IsMotzkinDecomposable`, `piFace`, `IsSupportingFace`, `ConicallyConverges`, `dickson_finite_of_isAntichain`, `dickson_no_infinite_antichain`, `conicallyConverges_unique_ray`, `gordan_hilbert_basis`, `exists_infinite_chain_sub_mem_cone_fract_eq` |
| §4 (`defn: subspace_pi`, `lem: pi_subspace`, `lem: kronecker`), App. C | `Kronecker.lean` | `ratAnnihilatorSubspace`, `ratAnnihilatorSubspace_le_of_isRationalSubspace`, `ratAnnihilatorSubspace_eq_of_rat_basis`, `exists_dense_subset_ratAnnihilatorSubspace`, `exists_convex_comb_zero_ratAnnihilatorSubspace` |
| §2 Prop. 1, Cor. 2, Lemmas 3–5; App. A–B | `CuttingPlaneClosure.lean` | `closedConeHull`, `extended_farkas`, `isValidInequality_cutClosure_iff`, `isCutFinitelyGenerated_iff_exists_finset_hull_eq`, `cone_direct_sum_lineality`, `closedConeHull_eq_proj_perp_direct_sum`, `exists_strict_supporting_hyperplane_of_isPointedCone`, `extremePoints_closure_convexHull_subset`, `isExtremeRay_closedConeHull_or_conicallyConverges` |
| §4 `lem: sticky`, `lem: sticky_generalization`, `lem: same_recess`, `prop: integerhull_poly_necessary` | `StickyFace.lean` | `exists_finset_conv_add_cone_of_isConvexPolyhedron_euc`, `sticky_face_maximizerSet`, `sticky_face_supportFun`, `piFace_motzkin_eq`, `sticky_face_motzkin_generalization`, `recessionCone_cgClosure_eq`, `isRationalPolyhedralCone_recessionCone_of_isConvexPolyhedron_integerHull` |
| §4.1 `lem: final_key_lem` & affine-span trapping | `KeyFaceLemma.lean` | `exists_cg_polyhedron_valid_nhds_of_piFace`, `exists_cg_polyhedron_pointwise_valid_nhds_of_piFace`, `exists_finset_cgHalfspace_subset_affineSpan` |
| §1.1 `theo: main_CG`, §3 (`lem: conical_convergence_CG`, `prop: awesome_prop`, `prop: affine_rational_whysohard`) | `ClosedConvexCG.lean` | `exists_conicallyConverges_validInequality_of_cgCutSet`, `exists_subseq_conicallyConverges_validInequality_of_mem_cgCutSet`, `exists_finset_cgCutSet_hull_of_supportFun_gt`, `exists_finset_cgCutSet_hull_of_mem_closedConeHull`, `isCGFinitelyGenerated_iff_exists_finset_subset` |
| §1.1 `theo: motzkin_equiv`, `cor: main`, §4.1 `prop: rational_recession_cone_thin` | `MotzkinDecomposable.lean` | `exists_finset_cgHalfspace_subset_of_isMotzkinDecomposable`, `isCGFinitelyGenerated_tfae_of_isMotzkinDecomposable`, `isRationalPolyhedron_cgClosure_iff_isConvexPolyhedron_integerHullEuc`, `posShiftedQuadrant`, `posShiftedQuadrant_main_theorems_witness` |
| §4 Examples 1–3 & Euclidean counterexamples | `ExamplesAndErrata.lean` | `hyperbolaSet1`, `hyperbolaSet2`, `irrationalLine`, `isConvexPolyhedron_irrationalLine`, `irrationalSlab`, `K_half`, `w_const`, `motzkinEmptyCG` |
| §3 `prop: affine_rational_whysohard` counterexample (`P = ∅`) | `IceCreamCounterexample.lean` | `iceCreamHalf`, `iInter_cgHalfspace_iceCreamHalf_eq_empty`, `not_exists_finset_cgCutSet_hull_iceCreamHalf` |

## Verification

Build and check the entire formalization via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2106_00295'
```
