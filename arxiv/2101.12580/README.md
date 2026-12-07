# Formalization of `arXiv:2101.12580v1` (*On the Baire class of $n$-Dimensional Boundary Functions*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *On the Baire class of n-Dimensional Boundary Functions*
- **Author**: Connor Paul Wilson
- **arXiv**: [`arXiv:2101.12580v1`](https://arxiv.org/abs/2101.12580) (`math.FA`, submitted 2021-01-26)
- **Umbrella module**: `Papers.arxiv_2101_12580` ([`Papers/arxiv_2101_12580.lean`](Papers/arxiv_2101_12580/))

## Source & Attribution

- **Title**: *On the Baire class of n-Dimensional Boundary Functions*
- **Author / Creator**: Connor Paul Wilson
- **Copyright**: Copyright © 2021 Connor Paul Wilson (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2101.12580 (`arXiv:2101.12580v1`; staged TeX source in `wilson.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided "as-is" and without warranties of any kind, as set forth in Section 5 of `CC BY 4.0` (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2101_12580/`, `Papers/arxiv_2101_12580.lean`, and `README.md` constitute an AI-generated formal mathematical adaptation and translation of the definitions, lemmas, theorems, and proofs from `arXiv:2101.12580v1` into Lean 4. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope

This directory provides a complete, `sorry`-free formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all compiled definitions, lemmas, and theorems in `arXiv:2101.12580v1` (Sections 1–3). Every declaration in `Papers/arxiv_2101_12580/` resides strictly inside `namespace Papers.arxiv_2101_12580`. No `megatheorem` axioms or unproven conjecture hypotheses are used. In particular, the planar $\boldsymbol{\Sigma}^0_{\xi + 2}$ separation argument cited from T. J. Kaczynski's 1967 University of Michigan doctoral dissertation (*Boundary functions*) in the proof of Theorem 2.1 and the transfinite Lebesgue–Hausdorff–Banach theorem into separable path-connected metric targets underlying Lemma 2.2 are both proved from first principles under standard Lean axioms.

Notice that in Hausdorff spaces (and hence in every metric space), arcwise connectedness and path-connectedness coincide by Mazurkiewicz–Moore arc extraction (`Path.exists_injective_of_ne` in `PaperLib.Topology.Path.ArcConnected`, witnessed directly in `Papers.arxiv_2101_12580.pathConnectedSpace_iff_forall_ne_exists_injective_path`), so arcwise-connected metric targets are represented directly via Mathlib's canonical `PathConnectedSpace` / `IsPathConnected` predicates. In Section 3 (`Theorem 3.1`), `Papers.arxiv_2101_12580.isBaireClass_add_of_isBoundaryFunction_euclidean` holds for every `n : ℕ` (both the degenerate `n = 0` subsingleton target case and `1 ≤ n` via Theorem 2.1), while the non-Baire-class-`1` sharpness witnesses (`Papers.arxiv_2101_12580.exists_boundary_witness_euclidean`) require `1 ≤ n` so the target space contains two distinct points.

## Module Organization

| File | Description |
| :--- | :--- |
| [`Papers/arxiv_2101_12580.lean`](Papers/arxiv_2101_12580/) | Top-level umbrella module re-exporting all six submodules |
| [`Defs.lean`](Papers/arxiv_2101_12580/Defs.lean) | Upper half-plane $H$ and real-axis frontier $X$, strips $H_n$ and horizontal lines $X_n$, simple approach arcs `IsUpperHalfPlaneArcAt`, boundary functions `IsBoundaryFunction`, vertical segments, strip meeting `ArcsMeetInStrip`, and bilateral accumulation `bilateralAcc` |
| [`ArcGeometry.lean`](Papers/arxiv_2101_12580/ArcGeometry.lean) | Strip closures, arcwise/path-connectedness equivalence, metric `ε`-`δ` characterization of `IsBoundaryFunction`, subarc truncation, and parametrization-independent first-hit projections `arcFirstHitPoint` and `arcInitialSubarc` |
| [`PlanarCrossing.lean`](Papers/arxiv_2101_12580/PlanarCrossing.lean) | Maehara planar order preservation `re_arcFirstHitPoint_lt_of_not_arcsMeetInStrip`, planar arch blocking `inter_upperHalfPlaneLine_eq_empty_of_arcsMeetInStrip`, and countable/$G_\delta$ real-line separation helpers |
| [`DiscontinuousBoundary.lean`](Papers/arxiv_2101_12580/DiscontinuousBoundary.lean) | Section 2: closed-sandwich transfinite Baire criterion (Lemma 2.2, `isBaireClass_of_forall_isOpen_exists_borel_subset_preimage_closure`) and Kaczynski's boundary-function Baire-class theorem (Theorem 2.1, `isBaireClass_succ_of_isBoundaryFunction`) |
| [`Witnesses.lean`](Papers/arxiv_2101_12580/Witnesses.lean) | Section 3 first-hit monotonicity (`strictMonoOn_re_arcFirstHitPoint`), planar norm projection (`planarNormProj`, `strictMonoOn_planarNormProj_arcFirstHitPoint`, `strictMonoOn_planarNormProj_xy_arcFirstHitPoint`, non-vacuity witness `exists_witness_planarNormProj_nonneg_re`, negative-real-part sharpness counterexample `exists_counterexample_planarNormProj_of_neg_re`), plus explicit rational-spike Baire-class-`1` boundary-function sharpness and non-vacuity witnesses on $\mathbb{R}$, $\mathbb{R}^n$, and $S^2 \subseteq \mathbb{R}^3$ |
| [`NDimensional.lean`](Papers/arxiv_2101_12580/NDimensional.lean) | Section 3: Baire class of boundary functions into path-connected subsets $Y \subseteq \mathbb{R}^n$ (Theorem 3.1, `isBaireClass_add_of_isBoundaryFunction_euclidean`) and joint intended-domain witnesses (`exists_boundary_witness_unitSphere_fin_three`, `exists_boundary_witness_euclidean`) |

Reusable transfinite Baire infrastructure (`Descriptive.IsBaireClass` and the transfinite Lebesgue–Hausdorff–Banach theorem for separable path-connected metrizable targets, `Descriptive.isBaireClass_iff_forall_isOpen_isSelivanovSigma0_preimage`) lives in `PaperLib.SetTheory.Descriptive.TransfiniteBaire`.

## Source-to-Lean Correspondence

| Source (`wilson.tex`) | Mathematical Statement | Lean Declaration(s) |
| :--- | :--- | :--- |
| Section 1 (lines 86–89) | Upper half-plane $H$, frontier $X$, simple arcs at $x \in X$, and boundary functions $\varphi : E \to Y$ | `UpperHalfPlane.upperHalfPlaneSet`, `Papers.arxiv_2101_12580.frontier_upperHalfPlaneSet`, `Papers.arxiv_2101_12580.IsUpperHalfPlaneArcAt`, `Papers.arxiv_2101_12580.IsBoundaryFunction` (`Defs.lean`) |
| Section 1 (line 90) | Transfinite Baire hierarchy of class $\xi(M, Y)$ | `Descriptive.IsBaireClass`, `Descriptive.isBaireClass_zero_iff`, `Descriptive.isBaireClass_iff_of_one_le` (`PaperLib/SetTheory/Descriptive/TransfiniteBaire.lean`) |
| Section 2, Theorem 2.1 (lines 95–97) | If $Y$ is a separable arcwise-connected metric space, $f : H \to Y$ is of Baire class $\xi \ge 1$, $E \subseteq X$, and $\varphi : E \to Y$ is a boundary function for $f$, then $\varphi$ is of Baire class $\xi + 1$ | `Papers.arxiv_2101_12580.isBaireClass_succ_of_isBoundaryFunction` (`DiscontinuousBoundary.lean`) |
| Section 2, Lemma 2.2 (lines 148–150) | Closed-sandwich $\boldsymbol{\Sigma}^0_{\xi + 1}(E)$ criterion for Baire class $\xi \ge 2$ into separable arcwise-connected metric spaces | `Papers.arxiv_2101_12580.isBaireClass_of_forall_isOpen_exists_borel_subset_preimage_closure` (`DiscontinuousBoundary.lean`), `Descriptive.isBaireClass_of_forall_isOpen_exists_isSelivanovSigma0_subset_preimage_closure` (`PaperLib/SetTheory/Descriptive/TransfiniteBaire.lean`) |
| Section 3 (lines 179–183) | Planar norm projection, horizontal first-hit monotonicity on $X_n$, sharp nonnegative-locus norm monotonicity + non-vacuity witness, and negative-real-part counterexample | `Papers.arxiv_2101_12580.strictMonoOn_re_arcFirstHitPoint`, `Papers.arxiv_2101_12580.planarNormProj`, `Papers.arxiv_2101_12580.strictMonoOn_planarNormProj_arcFirstHitPoint`, `Papers.arxiv_2101_12580.strictMonoOn_planarNormProj_xy_arcFirstHitPoint`, `Papers.arxiv_2101_12580.exists_witness_planarNormProj_nonneg_re`, `Papers.arxiv_2101_12580.exists_counterexample_planarNormProj_of_neg_re` (`Witnesses.lean`) |
| Section 3, Theorem 3.1 (lines 184–186) | For $Y \subseteq \mathbb{R}^n$ separable and arcwise connected, if $f : H \to Y$ is of Baire class $\xi + n - 1$ ($\xi \ge 1$) and $\varphi : E \to Y$ ($E \subseteq X$) is a boundary function for $f$, then $\varphi$ is of Baire class $\xi + n$ | `Papers.arxiv_2101_12580.isBaireClass_add_of_isBoundaryFunction_euclidean`, `Papers.arxiv_2101_12580.exists_boundary_witness_unitSphere_fin_three`, `Papers.arxiv_2101_12580.exists_boundary_witness_euclidean` (`NDimensional.lean`) |

## Formalization Notes

- **Section 3 planar norm projection (`wilson.tex:179-183`, `arXiv:2101.12580v1`)**: The prose writes $\pi : \mathbb{R}^3 \to \mathbb{R}^2$ with $\pi(\langle x, y, z\rangle) = \|\langle x, y\rangle\|_2$ (whose values lie in $\mathbb{R}_{\ge 0} \subseteq \mathbb{R}$, formalized as `Papers.arxiv_2101_12580.planarNormProj : EuclideanSpace ℝ (Fin 3) → ℝ`), and asserts that $\pi(p_n(\|\langle x, y\rangle\|_2))$ is strictly increasing on $M \cap K_n$. In general, even on a positive boundary subset $S = \{1/8, 1/4\} \subseteq (0, \infty)$ with disjoint unit-ball arcs reaching $X_2$, the first-hit point $p_2(x)$ can have negative real part, causing `planarNormProj` to strictly decrease under either lift `(p.re, 0, 1/n)` or `(p.re, 1/n, 0)` (proved in `Papers.arxiv_2101_12580.exists_counterexample_planarNormProj_of_neg_re`). The sharp repair restricts `StrictMonoOn` to `{x : ↥S | 0 ≤ (arcFirstHitPoint ...).re}` (`Papers.arxiv_2101_12580.strictMonoOn_planarNormProj_arcFirstHitPoint` and `strictMonoOn_planarNormProj_xy_arcFirstHitPoint`, witnessed to be nontrivial on `S = {1, 2}` in `Papers.arxiv_2101_12580.exists_witness_planarNormProj_nonneg_re`), while Kaczynski's unconditional monotonicity holds for the horizontal coordinate `(arcFirstHitPoint ...).re` (`Papers.arxiv_2101_12580.strictMonoOn_re_arcFirstHitPoint`). Theorem 3.1 does not depend on this `planarNormProj` claim and follows directly from Theorem 2.1.
- **Section 2 strip-meeting notation (`wilson.tex:119`, `arXiv:2101.12580v1`)**: The definition of $\gamma_x$ meeting $\gamma_y$ in $\operatorname{clos}(H_n)$ contains a minor typographical slip writing "$x \in \gamma_y'$" where "$y \in \gamma_y'$" is intended, and uses Kaczynski's $H_n$ and $X_n$ notation (`upperHalfPlaneStrip n` and `upperHalfPlaneLine n`) without repeating their definitions inline. Both are formalized with their standard intended meanings in `Defs.lean`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2101_12580'
```
