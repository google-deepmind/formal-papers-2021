# Formalization of `arXiv:2104.09736v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of *Hypervolume-Optimal $\mu$-Distributions on Line/Plane-based Pareto Fronts in Three Dimensions* by Ke Shang, Hisao Ishibuchi, Weiyu Chen, Yang Nan, and Weiduo Liao (`arXiv:2104.09736v1`, DOI `10.1109/TEVC.2021.3093114`).

## Source & Attribution

- **Title**: *Hypervolume-Optimal $\mu$-Distributions on Line/Plane-based Pareto Fronts in Three Dimensions*
- **Author(s)**: Ke Shang, Hisao Ishibuchi, Weiyu Chen, Yang Nan, Weiduo Liao
- **Copyright**: Copyright © 2021 Ke Shang, Hisao Ishibuchi, Weiyu Chen, Yang Nan, Weiduo Liao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.09736 (`arXiv:2104.09736v1`); DOI: https://doi.org/10.1109/TEVC.2021.3093114; arXiv cs.NE (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theoretical definition, lemma, theorem, and remark from `journal_version.tex` is formalized in `Papers.arxiv_2104_09736` on top of the canonical multiobjective hypervolume carrier `PaperLib.Optimization.Multiobjective.Hypervolume` (`Multiobjective.hypervolume`, `Multiobjective.dominatedRegion`, `Multiobjective.hypervolume_affine_pos`), with all proofs verified under standard Lean axioms. Empirical SMS-EMOA simulation tables/figures (`Tables I–II`, `Figs. 1–2, 10–11, 14`) and the illustrative constrained multi-line distance minimization construction (`Section III-E5`, `Fig. 9`) are not algorithm-execution targets; every mathematical proposition is formalized.

## Module Structure

- [`Papers/arxiv_2104_09736.lean`](Papers/arxiv_2104_09736/) — root export module for `Papers.arxiv_2104_09736`.
- [`Papers/arxiv_2104_09736/Basic.lean`](Papers/arxiv_2104_09736/Basic.lean) — maximization dominance (`paretoDomMax`), hypervolume indicator (`hvMax`, proven equivalent to Lebesgue measure of `dominatedRegionMax`), hypervolume contribution (`hvcMax`), global and local $(\mu+1)$ optimality (`IsHvOptimal`, `IsLocallyHvOptimal`), 2D/3D Pareto front definitions (`linearFront2D`, Types I–VIII), DAS and inverted DAS lattices (`dasSet`, `invDasSet`), and the Section II-C Type II non-optimality counterexample (`typeII_uniform_not_optimal`).
- [`Papers/arxiv_2104_09736/LinearFront2D.lean`](Papers/arxiv_2104_09736/LinearFront2D.lean) — exact 2D gap-variance identity (`hvMax_linearFront2D_identity`), Brockhoff's Theorem 3 / Lemma 1 characterization and uniqueness (`lemma1_brockhoff_optimal_unique`, `brockhoff_optimal_unique_of_nonpos`), diagonal/boundary/origin specializations (`lemma1_diag_endpoints_and_hv`, `linear2D_rightZero_optimal_and_hv`, `linear2D_origin_optimal_and_hv`), Type I 3D-to-2D reduction (`typeI_hvMax_eq`, `typeI_uniform_optimal`), and the `journal_version.tex:307` endpoint note (`erratum_lemma1_r_zero_endpoint`).
- [`Papers/arxiv_2104_09736/LineFrontsTwo.lean`](Papers/arxiv_2104_09736/LineFrontsTwo.lean) — Sections III-A–III-B: Type III two-line Pareto front (`typeIIISet`, slice decomposition `typeIII_hvMax_slice_eq`, Theorem 1 odd and even cases `theorem_4_1_odd`, `theorem_4_1_even`) and Type IV two-line Pareto front (`typeIVUniformSet`, Theorem 2 `theorem_4_2_typeIV_uniform_not_optimal`).
- [`Papers/arxiv_2104_09736/TypeVDecomposition.lean`](Papers/arxiv_2104_09736/TypeVDecomposition.lean) — Section III-C: Type V three-line uniform family (`typeVOptSet`) and exact 7-sector Lebesgue hypervolume decomposition (`typeV_hvMax_eq`).
- [`Papers/arxiv_2104_09736/TypeVOptimal.lean`](Papers/arxiv_2104_09736/TypeVOptimal.lean) — Section III-C: Theorem 3 optimality and characterization for Type V (`theorem_5_1_mod3_zero`, `theorem_5_1_mod3_nonzero`) and the `journal_version.tex:456` Type III/V typo disproof (`erratum_theorem5_1_typeIII_typo`).
- [`Papers/arxiv_2104_09736/TypeVIFront.lean`](Papers/arxiv_2104_09736/TypeVIFront.lean) — Section III-D: Type VI three-line Pareto front (`typeVIUniformSet`), Theorem 4 non-optimality (`theorem_5_2_typeVI_uniform_not_optimal`, `theorem_5_2_typeVI_not_optimal`), and Remark 3 small-$\mu$ local optimality (`remark_3_typeVI_small_mu`, `remark_3_typeVI_small_mu_locally_optimal`).
- [`Papers/arxiv_2104_09736/PlaneFronts.lean`](Papers/arxiv_2104_09736/PlaneFronts.lean) — Sections IV-A–IV-B: constant `1/H^3` contribution (`hvcMax_dasSet_eq`, `hvcMax_invDasSet_eq`), Theorem 5 Type VII DAS local optimality (`theorem_6_2_das_locally_optimal`), Remark 4 reference-point sensitivity (`remark_4_typeVII_ref_sensitivity`), Theorem 6 Type VIII inverted DAS local optimality (`theorem_6_4_invDas_locally_optimal`), and Remark 5 reference-point bounds (`remark_5_typeVIII_ref_le`, `remark_5_typeVIII_ref_gt`).

## Formalization Notes

1. **Lemma 1 endpoint threshold for $\mathbf{r} = (r, 0)$ (`journal_version.tex:307`, `arXiv:2104.09736v1`):**
   - **Original statement:** Conclusion 2 of Lemma 1 states: *"If the reference point is $\mathbf{r} = (r, 0)$, then $r \leq -1/\mu$ guarantees the inclusion of one extreme point $(1, 0)$."*
   - **Observation:** For maximization on $f_1 + f_2 = 1$ with $\mathbf{r} = (r, 0)$ and $r \leq -1/\mu$, the optimal $\mu$-distribution places solutions at $x_i = (i-1)/\mu$ for $i = 1, \dots, \mu$, i.e., points $(0, 1), (1/\mu, 1 - 1/\mu), \dots, ((\mu-1)/\mu, 1/\mu)$. Hence $(0, 1)$ is included (not $(1, 0)$, since $x_\mu = (\mu-1)/\mu < 1$ and $f_2 = 0 = r_2$ gives zero vertical margin at $(1, 0)$).
   - **Formalization:** `Papers.arxiv_2104_09736.erratum_lemma1_r_zero_endpoint` proves that at $\mu = 2$ and $\mathbf{r} = (-1/2, 0)$, the unique optimal set is $\{(0, 1), (1/2, 1/2)\}$ (hypervolume $3/4$, omitting $(1, 0)$), whereas every $2$-point set containing $(1, 0)$ achieves at most $9/16 < 3/4$. `Papers.arxiv_2104_09736.linear2D_rightZero_optimal_and_hv` proves the sharp general form with $(0, 1) \in A$ and $(1, 0) \notin A$ for all $\mu \ge 1$ and $r \le -1/\mu$. Notice that in the proof of Theorem 1 (`journal_version.tex:335`), the paper correctly applies this boundary case to include $(0, 1, 0)$ on the second line while omitting $(1, 0, 0)$ from the second count $\mu_2$.

2. **Theorem 3 Pareto front label (`journal_version.tex:456`, `arXiv:2104.09736v1`):**
   - **Original statement:** Line 456 inside Subsection III-C (*Type V Pareto Front*) reads *"For $\mu > 3$ solutions on the Type III Pareto front, ..."* instead of *"Type V Pareto front"*.
   - **Formalization:** `Papers.arxiv_2104_09736.erratum_theorem5_1_typeIII_typo` establishes that the Type V balanced 3-line configurations cannot lie on `typeIIIParetoFront` (e.g. `(0, 1/2, 1/2) ∉ typeIIIParetoFront`, and no `μ ≥ 5` subset of `typeIIIParetoFront` can balance points equally across the three faces `f₂ = 0`, `f₃ = 0`, `f₁ = 0`), while `theorem_5_1_mod3_zero` and `theorem_5_1_mod3_nonzero` formalize Theorem 3 faithfully on `typeVParetoFront`.

3. **Remark 4 (`r < -1/H`) sharpness (`journal_version.tex:734-736`, `arXiv:2104.09736v1`):**
   - Remark 4 notes that when $r < -1/H$, Theorem 5 *"may not hold anymore since the solutions on the boundary of the Pareto front have larger hypervolume contributions than the inner solutions."* Consistent with "may not hold", `remark_4_typeVII_ref_sensitivity` proves both that failure occurs cleanly for sufficiently negative $r$ (specifically $H = 3$ fails for $r < -4/3$) and that every $H \ge 1$ fails when $-1/H < r \le 0$.
