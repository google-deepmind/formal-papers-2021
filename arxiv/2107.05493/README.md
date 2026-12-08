# Integrating an Automated Prover for Projective Geometry as a New Tactic in the Coq Proof Assistant (`arXiv:2107.05493`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations, rank-space axiomatization, synthetic-vs-combinatorial incidence equivalence, statement-translation and point-reordering soundness, `Bip` rank-interval saturation engine, and concrete example theorems from Nicolas Magaud, *Integrating an Automated Prover for Projective Geometry as a New Tactic in the Coq Proof Assistant* (`arXiv:2107.05493`, PxTP 2021).

All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, reusing canonical `Mathlib` and `PaperLib` matroid and projective-geometry carriers (`Matroid`, `Matroid.rk`, `Matroid.ofSubmodularRank`, `Matroid.vectorMatroid`, `Projectivization`).

## Source & Attribution

- **Title**: *Integrating an Automated Prover for Projective Geometry as a New Tactic in the Coq Proof Assistant*
- **Author(s)**: Nicolas Magaud
- **Copyright**: Copyright © 2021 Nicolas Magaud (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.05493 (`arXiv:2107.05493v1`); DOI: https://doi.org/10.4204/EPTCS.336.4
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- **`Papers/arxiv_2107_05493/RankSpace.lean`** — List-based matroid rank axioms (`ListMatroid`) and 3D projective incidence rank spaces (`ProjectiveRankSpace3D`) from Appendix A (`main.tex:404-451`), bidirectional bridges with `Mathlib`/`PaperLib` `Matroid` (`ListMatroid.ofMatroid`, `ListMatroid.toMatroidOn`), and the canonical geometric model `projSpace3D K` on `ℙ K (Fin 4 → K)` over any division ring `K` via `Matroid.vectorMatroid`.
- **`Papers/arxiv_2107_05493/SyntheticEquivalence.lean`** — Synthetic lines as rank-2 flats (`RankTwoFlat`, `ProjLine`), exact equivalence between the synthetic and rank-based three-points-per-line axioms (`main.tex:129-136`), coplanar line intersection (`main.tex:120-121, 442-445`), rank characterizations of collinearity (`main.tex:174-176`), and 3D Desargues' theorem (`main.tex:185`).
- **`Papers/arxiv_2107_05493/BipSaturation.lean`** — Formal rank-equality goals (`CoqRankGoal`), canonicalized `Bip` problems (`BipProblem`), statement translation (`translateGoal`, `main.tex:213-223`), `solve_using` point-and-hypothesis reordering soundness (`solve_using_sound`, `main.tex:311-324`), individual matroid rewrite rules (`rule_5`, `main.tex:499-501`, plus monotonicity and submodularity rules), and the computable `Bip` rank-interval saturation engine (`initTable`, `satStep`, `saturate`) with proofs of rule soundness, unconditional termination at an exact fixed point (`saturate_isFixedPoint`), and end-to-end tactic soundness (`bip_prover_sound`, `bip_tactic_sound`).
- **`Papers/arxiv_2107_05493/Examples.lean`** — All explicit lemmas from Figures 1–2, Sections 3–4, and Appendix B (`ex2`, `labc`, `lb`, `ex2Goal`, `labcProblem`, `lbProblem`, `lacProblem`), `solve_using` replay (`ex2Goal_valid_via_solve_using`), 2-pass automated `Bip` certification (`bipProverCertifies_labc_two`, `bipProverCertifies_labc_saturate`, `ex2Goal_valid_via_bip`), and concrete non-degenerate joint non-vacuity witnesses in `PG(3, ℚ)` and `PG(3, 𝔽₂)`.
- **`Papers/arxiv_2107_05493.lean`** — Root re-export module for `Papers.arxiv_2107_05493`.

## Main Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2107_05493.*`) |
| :--- | :--- |
| `equivlist`, `list_inter` (`main.tex:416-430`) | `EquivList`, `listInter` |
| `rk`, `rk_compat`, `matroid1_a`, `matroid1_b`, `matroid2`, `matroid3` (`main.tex:419-430`) | `ListMatroid`, `ListMatroid.matroid1_a`, `ListMatroid.matroid3_listInter` |
| `rk_singleton_ge`, `rk_couple_ge`, `rk_three_points_on_lines`, `rk_inter`, `rk_lower_dim`, `rk_upper_dim` (`main.tex:432-450`) | `ProjectiveRankSpace3D`, `projSpace3D` |
| Synthetic vs. rank three-points-per-line equivalence (`main.tex:129-136`) | `three_points_on_line_synthetic_iff_rk`, `ProjLine.three_distinct_points`, `ProjectiveRankSpace3D.rk_three_points_on_lines_of_rk_two` |
| Coplanar lines intersect & collinearity rank (`main.tex:120-121, 174-179`) | `ProjLine.coplanar_lines_intersect`, `collinear_iff_rk_le_two`, `collinear_iff_rk_eq_two_of_ne`, `projMatroid_fin_rank_eq` |
| 3D Desargues' theorem (`main.tex:185`) | `desargues_3d`, `desargues_3d_exists`, `desargues_3d_nonvacuity_projSpace3D` |
| `Bip` rank-interval saturation (`main.tex:186-201`) | `RankInterval`, `initTable`, `satStep`, `saturate`, `saturate_isFixedPoint`, `saturate_sound`, `bip_prover_sound` |
| Coq-to-Bip translation & `solve_using` (`main.tex:208-332`) | `CoqRankGoal`, `BipProblem`, `translateGoal`, `solve_using_sound`, `translateGoal_valid_iff_of_no_extra`, `bip_tactic_sound` |
| `Lemma ex2` (Fig. 2 left, `main.tex:229-236`) | `ex2`, `ex2Goal`, `ex2Goal_valid_via_solve_using`, `ex2Goal_valid_via_bip` |
| `Lemma LABC` (`main.tex:300-305, 481-510`) | `labc`, `labcProblem`, `labcProblem_valid`, `bipProverCertifies_labc_two`, `bipProverCertifies_labc_saturate` |
| `Lemma LB`, `Lemma LAC`, `rule_5` (`main.tex:467-476, 500-501`) | `lb`, `lbProblem_valid`, `lacProblem_valid`, `rule_5`, `bipProverCertifies_lb_zero`, `bipProverCertifies_lac_zero` |
| Fig. 1 geometric configuration (`main.tex:138-169`) | `ex2_nonvacuity_projSpace3D`, `ex2_nonvacuity_rat`, `ex2_nonvacuity_zmod2` |

## Formalization Notes

- **Scope:** The formalization covers all mathematical definitions, axiomatizations, rank-interval saturation algorithms, statement-translation/reordering soundness theorems, and explicit projective-geometry lemmas in `arXiv:2107.05493` (`main.tex`, Sections 2–4 and Appendices A–B). System-engineering aspects of Coq plugin integration (OCaml `Unix.system` invocation, `.vo` loading, and Coq State Transaction Machine internals in Sections 3–6) are implementation remarks rather than mathematical theorems and are outside the formalization scope.
- **Hypothesis minimality vs. verbatim generated statements:** In `Lemma ex2` (Fig. 2 left, `main.tex:229-236`) and `Lemma LABC` (`main.tex:300-305, 481-484`), the hypothesis `rk [C, D] = 2` (reflecting the non-degeneracy of the drawing in Fig. 1) is mathematically redundant for deducing `rk [A, C, B] = 3`; similarly, intermediate generated lemmas `LB` and `LAC` (`main.tex:467-476`) carry all four configuration hypotheses by design of the automated script generator (`main.tex:458-459`). To keep standalone Lean declarations sharp and free of unused binders while preserving exact 1-to-1 fidelity with the paper, `ex2`, `labc`, and `lb` omit redundant hypotheses, while `ex2Goal`, `labcProblem`, `lbProblem`, and `lacProblem` preserve the exact four-hypothesis lists verbatim and are proved valid (and jointly inhabited on concrete non-degenerate points in `PG(3, ℚ)` and `PG(3, 𝔽₂)`).
- **Submodularity without a global `DecidableEq` constraint:** Appendix A declares decidable equality `eq_dec` (`main.tex:414`) to define `list_inter` (`main.tex:430`). In `ListMatroid`, `matroid3` is stated equivalently via any list `Z` whose membership is `a ∈ X ∧ a ∈ Y`, avoiding unnecessary `DecidableEq` constraints on classical projective spaces `ℙ K (Fin 4 → K)`, while `ListMatroid.matroid3_listInter` recovers the exact decidable `listInter` form whenever `[DecidableEq Point]` is available.

## Related formalizations

- **Original Rocq/Coq formalization (Nicolas Magaud)** — Original Rocq/Coq formalization described in arXiv:2107.05493; this Lean 4 package is an independent AI-generated formalization from the paper.
