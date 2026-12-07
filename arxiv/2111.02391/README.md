# Topologically-driven impossibility of superposing unknown states

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Zuzana Gavorová's paper *Topologically-driven impossibility of
superposing unknown states* (`arXiv:2111.02391v1`), together with the sharp trace-norm error bound
`2|α||β| / (|α|² + |β|²)`, a matching controlled-SWAP tightness protocol, and the constructive
multi-outcome random superposition protocol.

## Source & Attribution

- **Title**: *Topologically-driven impossibility of superposing unknown states*
- **Author(s)**: Zuzana Gavorová
- **Copyright**: Copyright © 2021 Zuzana Gavorová (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.02391v1 (`arXiv:2111.02391v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [Defs.lean](Papers/arxiv_2111_02391/Defs.lean) — `pureStates`, `nonzeroPosSemidef`, `kronPow`,
  `IsVecMap`, `superposVec`, `superposState`, `PostselectionCircuit`, `MultiOutcomeCircuit`, and
  trace-norm / continuity infrastructure.
- [SuperpositionImpossibility.lean](Papers/arxiv_2111_02391/SuperpositionImpossibility.lean) —
  Lemma 1 (`lem_2homog`), Proposition 1 (`prop_cont`), Theorem 1 (`thm_superpos`), Result 1
  (`result_sup`), the sharp `2|α||β| / (|α|² + |β|²)` impossibility bounds, the `1`-copy
  controlled-SWAP tightness circuit `exists_postselection_tight_superposition`, and non-vacuity
  witness `nonempty_postselectionCircuit_fin_two`.
- [NoSection.lean](Papers/arxiv_2111_02391/NoSection.lean) — Appendix A: Claim 1
  (`claim_complex-projective`), Claim 2 (`claim_alg-top`), Lemma 2 (`thm_alg-top`), and the
  exact-case impossibility proofs for `d ≥ 3`.
- [VectorTomography.lean](Papers/arxiv_2111_02391/VectorTomography.lean) — Definition 2
  (`def_sttom`), Theorem 2 and Result 2 (`not_exists_vectorTomography`), chart maps `vecAt` and
  `dominantIndex`, Definition 3 (`def_sttom2`), `TraceNormTomography`, and Theorem 3
  (`toRelaxedVectorTomography`).
- [ExplicitTomography.lean](Papers/arxiv_2111_02391/ExplicitTomography.lean) — unconditional
  finite-sample pure-state trace-norm tomography via product-basis projective measurements and
  Chebyshev concentration (`exists_traceNormTomography`, `exists_relaxedVectorTomography`).
- [HouseholderBounds.lean](Papers/arxiv_2111_02391/HouseholderBounds.lean) — explicit Householder
  state-preparation unitary (`unitaryMappingZeroTo`), renormalization and column-norm bounds,
  `secondIndexRule` (`eq:r_xy`), and the uniform norm lower bound `norm_estimatedSuperpos_ge`
  (`eq:lower_bound`).
- [RandomSuperposition.lean](Papers/arxiv_2111_02391/RandomSuperposition.lean) — Theorem 4
  (`thm_random_possible`), Definition 4 (`def_approxrandsup`), and the Table 1 separation
  (`table_det-random`).

## Theorem Correspondence

All Lean declarations live in `namespace Papers.arxiv_2111_02391`.

| Paper item (`main.tex`) | Lean declaration |
|---|---|
| Definition 1 (`eq_superpos`, `main.tex:118-124`) | `superposVec`, `superposState` |
| Result 1 (`result_sup`, `main.tex:130-132`) | `not_exists_postselection_approx_superposition`, `not_exists_postselection_approx_superposition_all`, `not_exists_postselection_approx_superposition_tight`, `exists_postselection_tight_superposition` |
| Result 2 (`main.tex:145-147`) & Theorem 2 (`main.tex:484-486`) | `not_exists_vectorTomography` |
| Table 1 (`table_det-random`, `main.tex:153-166, 1032`) | `not_achievesKSuperposition_of_one_left`, `not_achievesKSuperposition_of_one_right`, `achievesKSuperposition_sq` |
| Lemma 1 (`lem_2homog`, `main.tex:209-210`) | `not_exists_continuous_twoHomogeneous` |
| Proposition 1 (`prop_cont`, `main.tex:192-193`) | `PostselectionCircuit.continuous_output` |
| Theorem 1 (`thm_superpos`, `main.tex:197-204`) | `not_exists_continuous_approx_superposition`, `not_exists_continuous_approx_superposition_tight` |
| Definition 2 (`def_sttom`, `main.tex:474-480`) | `VectorTomography` |
| Chart maps `vec_i` (`eq:vec_ex`) & rule `r(x)` (`eq:rule`) | `vecAt`, `dominantIndex`, `isVecMap_vecAt` |
| Definition 3 (`def_sttom2`, `main.tex:535-541`) | `RelaxedVectorTomography` |
| Lemma 2 (`thm_alg-top`, `main.tex:593-595`) | `not_exists_continuous_section_pureStates` |
| Exact Theorem 1 via Lemma 2 (`d ≥ 3`, `main.tex:599-614`) | `not_exists_continuous_exact_superposition_via_no_section`, `not_exists_continuous_exact_superposition_all_via_no_section` |
| Claim 1 (`claim_complex-projective`, `main.tex:618-620`) | `pureStatesHomeomorphCP` |
| Claim 2 (`claim_alg-top`, `main.tex:624-626`) | `not_exists_continuous_section_cp` |
| Theorem 3 (`main.tex:700-702`) & bound `eq:not_inf` | `norm_vecAt_sub_le`, `TraceNormTomography.toRelaxedVectorTomography` |
| Unconditional pure-state tomography (`eq:tom_tr`) | `exists_traceNormTomography`, `exists_relaxedVectorTomography` |
| Rule `r'(x,y)` (`eq:r_xy`) & lower bound `eq:lower_bound` | `secondIndexRule`, `norm_estimatedSuperpos_ge` |
| Theorem 4 (`thm_random_possible`, `main.tex:841-852`) | `exists_randomSuperposition_circuit_uniform`, `exists_randomSuperposition_circuit` |
| Definition 4 (`def_approxrandsup`, `main.tex:1014-1029`) | `AchievesKSuperposition` |

## Modeling Conventions

- **Trace norm (`‖·‖_tr`)**: Matches the paper's convention (`Matrix.traceNorm`, i.e.
  `tr √(X† X)` without the factor `1/2`), so two orthogonal pure states have trace-norm distance
  `2`. Under this convention, `arXiv:2111.02391v1` (`main.tex:201`) states Theorem 1 / Result 1
  with threshold `|α||β| / (|α|² + |β|²)`, whereas the sharp impossibility threshold is
  `2|α||β| / (|α|² + |β|²)`.
- **Unnormalized output space `D_+(H)`**: Formalized as `nonzeroPosSemidef ι` (positive
  semidefinite operators with strictly positive trace), which contains both strictly positive
  definite operators and exact rank-1 pure-state outputs.
- **Dimension hypothesis**: The impossibility theorems (`Theorem 1`, `Result 1`, `Theorem 2`,
  `Result 2`, and the `m = 1` / `k = 1` impossibility cells of `Table 1`) assume the standing
  nontrivial dimension hypothesis `2 ≤ Fintype.card ι`. The constructive theorems (`Theorem 3`,
  `Theorem 4`, and `achievesKSuperposition_sq`) hold for every `0 < d`.

## Formalization Notes

- **Sharp factor-of-2 trace-norm bound and tightness (`Theorem 1`, `Result 1`, `main.tex:130-132, 197-204, 342-350`)**:
  The staged manuscript `arXiv:2111.02391v1` applies `|⟨u⊥ | X | u⟩| ≤ ‖X‖_tr` (`main.tex:342`)
  to deduce the threshold `< |α||β| / (|α|² + |β|²)` (formalized verbatim in
  `not_exists_continuous_approx_superposition` and `not_exists_postselection_approx_superposition`).
  Because both `A / tr(A)` and the target pure superposition state are Hermitian,
  `2 |⟨u⊥ | X | u⟩| ≤ ‖X‖_tr` (`two_mul_norm_inner_le_traceNorm_of_isHermitian`), yielding the
  sharp threshold `< 2|α||β| / (|α|² + |β|²)` (`not_exists_continuous_approx_superposition_tight`,
  `not_exists_postselection_approx_superposition_tight`). Tightness is witnessed by the `1`-copy
  controlled-SWAP postselection circuit `exists_postselection_tight_superposition`, which outputs
  `(|α|² |u⟩⟨u| + |β|² |v⟩⟨v|) / (|α|² + |β|²)` and achieves trace-norm distance
  `2|α||β| / (|α|² + |β|²)` on every orthogonal pair. (A later revised journal version,
  DOI `10.22331/q-2025-11-20-1916`, adopted this sharp factor-of-2 bound together with modified
  generalizations of Definitions 1, 2, and 4.)
- **Exact-case no-section (`Appendix A`, `main.tex:599-614`)**:
  `not_exists_continuous_exact_superposition_via_no_section` assumes exact superposition only on
  orthogonal pairs `⟨u | v⟩ = 0`, and `not_exists_continuous_exact_superposition_all_via_no_section`
  recovers the unrestricted all-pairs statement of `main.tex:604`.
- **Uniform target phases in Theorem 4 (`main.tex:829, 841-852`)**:
  `exists_randomSuperposition_circuit_uniform` fixes the chart-based target phase functions `φ_r`
  independently of the accuracy tolerance `ε > 0`, and `exists_randomSuperposition_circuit` follows
  directly.

## Upstream Reuse

- **Cslib / CslibFrontier**: `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`,
  `Cslib.Quantum.partialTraceRight`, `Cslib.Quantum.normalizeDensity`, `Cslib.Quantum.POVM`,
  `Cslib.Quantum.POVM.densityProb`, `Cslib.Quantum.POVM.half_sum_abs_densityProb_sub_le_traceDistance`,
  `Cslib.Quantum.traceDistance`, `Matrix.traceNorm`, `Matrix.traceNorm_add_le`,
  `Matrix.traceNorm_smul`, `Matrix.re_trace_conjTranspose_mul_le_traceNorm`,
  `Matrix.kronecker_mem_unitary`.
- **TauCeti**: `TauCeti.simplyConnectedSpace_sphere_euclideanSpace_complex`,
  `TauCeti.ComplexProjectiveSpace`, `Circle.fundamentalGroupMulEquiv`, `Circle.degree`.
- **Mathlib**: `EuclideanSpace`, `Matrix.PosSemidef`, `Matrix.unitaryGroup`, `Circle`,
  `Path.Homotopic`, `SimplyConnectedSpace`.
