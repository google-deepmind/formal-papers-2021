# On the Computational Equivalence of co-NP Refutations of a Matrix Being a P-Matrix

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Spencer Gordon and Kevin Shu,
*"On the computational equivalence of co-NP refutations of a matrix being a P-matrix"*
(`arXiv:2110.05644`, https://arxiv.org/abs/2110.05644).

Every compiled definition, lemma, observation, corollary, algorithm, and theorem in
`main.tex` is formalized and proved strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems,
and zero `sorry`s. In addition to the algebraic/structural theorems over ordered fields (`ℚ` and
`ℝ`), all six pairwise reductions among `(PV1)`, `(PV2)`, and `(PV3)` are formalized as genuine
multi-tape Turing machine polynomial-time algorithms (`Turing.MultiTapeTM.ComputableInPolyTime`
from `CslibFrontier`) with full bit-length invariants and exact correctness specifications, paired
with concrete non-symmetric rational non-vacuity witnesses (`n = 2` and `n = 3`).

## Source & Attribution

- **Title**: *On the computational equivalence of co-NP refutations of a matrix being a P-matrix*
- **Author(s)**: Spencer Gordon, Kevin Shu
- **Copyright**: Copyright © 2021 Spencer Gordon, Kevin Shu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.05644 (`arXiv:2110.05644v1`); arXiv:2110.05644
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2110_05644` and are re-exported by
`Papers/arxiv_2110_05644.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2110_05644.Defs` | Complementary matrices, principal minors, P-matrices, non-degenerate matrices/vectors, outmaps/out-directions, hypercube orientations, USOs, Szabó–Welzl condition, and `(PV1)`/`(PV2)`/`(PV2*)`/`(PV3)` certificates |
| `Papers.arxiv_2110_05644.Preliminaries` | Lemma 1 (`lem:nondegenerate`), determinant and signature-matrix identities, outmap/LCP/USO characterizations, and the literal `(PV3)` counterexample |
| `Papers.arxiv_2110_05644.MinorVector` | Section 2 algebraic reductions `(PV1) ↔ (PV2) ↔ (PV2*)` (Theorem 1, Lemmas 2–6, Observation 1, Corollary 1, Definition 9, Theorem 2 / Algorithm 1, plus counterexamples and sharp repairs) |
| `Papers.arxiv_2110_05644.MinorToUSO` | Section 3.1 algebraic reduction `(PV1) → (PV3)` (Lemma 7, Lemma 8 rational bit-size bounds, Theorem 3) |
| `Papers.arxiv_2110_05644.USOToMinor` | Section 3.2 algebraic reduction `(PV3) → (PV1)` (Schur complement identities, Theorem 4, Lemma 9, counterexample and repaired Lemma 10 `lem:newsink`) |
| `Papers.arxiv_2110_05644.PolyTimeLinearAlgebra` | Rational table representations (`RatTable`), bitmask/subtable operations, Bareiss-based rational determinant sign, linear solving, kernel vector, matrix-vector product, and Schur complement algorithms |
| `Papers.arxiv_2110_05644.PolyTimeCerts` | `Turing.MultiTapeTM.ComputableInPolyTime` proofs for all linear-algebra and bitmask primitives plus integer-lift common-denominator size bounds |
| `Papers.arxiv_2110_05644.PolyTimePV1ToPV2` | Polynomial-time `minimalWitnessAlg` (Lemma 7) and `pv1ToPV2` (Theorem 1) with correctness proofs |
| `Papers.arxiv_2110_05644.PolyTimePV2ToPV1` | Polynomial-time `pv2StarToPV1` (Theorem 2 / Algorithm 1) and `pv2ToPV1` (Corollary 1 + Theorem 2) with unconditional common-denominator invariants |
| `Papers.arxiv_2110_05644.PolyTimePV1ToPV3` | Polynomial-time `pv1ToPV3` (Theorem 3) producing explicit `(PV3)` witnesses (`encPV3Witness`) |
| `Papers.arxiv_2110_05644.PolyTimeTwoSinks` | Guarded single-step algorithm `twoSinksStep` (repaired Lemma 10), `isSinkBool`, `twoSinksStep_poly`, and unconditional common-denominator invariant `twoSinksStep_commonDen` |
| `Papers.arxiv_2110_05644.PolyTimeTwoSinksSpec` | Full iterated reduction `twoSinksToPV1` (Lemma 9 + repaired Lemma 10), `twoSinksToPV1_computableInPolyTime`, and exact correctness proofs `twoSinksStep_spec` and `twoSinksToPV1_spec` |
| `Papers.arxiv_2110_05644.PolyTimePV3ToPV1` | Polynomial-time `pv3ToPV1`, `pv3WitnessToPV1` (Theorem 4), composed `pv2ToPV3` and `pv3ToPV2` completing all 6 pairwise reductions, and non-symmetric rational non-vacuity witnesses |

## Theorem & Definition Index

All Lean names below are inside `namespace Papers.arxiv_2110_05644`.

| Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Defs 1–7: Matrix indexing, complementary matrix, identity, `char`, `sgn`, `supp_+`, non-degenerate matrix (`L630–649`) | `principalSubmatrix`, `complementaryMatrix`, `charVec`, `signFun`, `posSupp`, `IsNondegenerateMatrix`, `IsPMatrix`, `signatureMatrix`, `IsSignatureMatrix` |
| Lemma 1 (`lem:nondegenerate`, `L651–673`) | `det_complementaryMatrix`, `isNondegenerateMatrix_iff_forall_det_complementaryMatrix_ne_zero` |
| Def 8: Outmap & out-directions (`L675–683`) | `outmap`, `outdir`, `IsNondegenerateVector`, `IsSink`, `outmap_eq_iff` |
| Certificates `(PV1)`, `(PV2)`, `(PV3)` (`L691–697`) | `IsPV1`, `IsPV2`, `IsPV3` (and `IsPV3Literal`; see Note 1) |
| Sec 1.3–1.4: Hypercube, faces, USOs, Szabó–Welzl, LCP (`L699–767`) | `hypercubeGraph`, `hypercubeFace`, `HypercubeOrientation`, `orientationOutmap`, `IsOrientationSinkOnFace`, `IsUSO`, `SatisfiesSzaboWelzl`, `IsLCPSolution`, `uso_violation_zmod_iff`, `exists_lcp_support_iff` |
| Theorem 1: `(PV1) → (PV2)` in poly time (`L772–780`) | `pv1_to_pv2_exact`, `pv1_to_pv2_real`, `pv1ToPV2`, `pv1ToPV2_computableInPolyTime`, `pv1ToPV2_spec` (see Note 5) |
| Lemma 2 (`lem1`, `L785–792`) | `eq_zero_of_isPMatrix_of_nonneg_of_mulVec_nonpos`, `isPMatrix_iff_not_exists_pv2` |
| Lemma 3 (`lem:conjugation by sign matrix`, `L796–802`) | `isPMatrix_conj_signatureMatrix_iff`, `isPV2_conj_signatureMatrix_iff` |
| Observation 1 (`obs:strictly positive`, `L804–805`) | `isPV2_iff_principalSubmatrix_posSupp` |
| Certificate `(PV2*)` & Corollary 1 (`L808–818`) | `IsPV2Star`, `pv1_of_pv2_of_pv2Star_procedure`, `pv2ToPV1`, `pv2ToPV1_computableInPolyTime`, `pv2ToPV1_spec` |
| Def 9: Reducing a sign-reversing vector (`L822–825`) | `CanReduceAt`, `IsReducibleMatrix`, `reduceTheta`, `reduceVec`, `inv_diag_pos_of_canReduceAt`, `reduceTheta_spec` (see Note 2) |
| Lemma 4 (`lem:reduction preserves sign-reversing`, `L827–835`) | `reduceVec_nonneg_mulVec_nonpos` |
| Lemma 5 (`lem:y^i not all zero`, `L838–843`) | `exists_reduceVec_ne_zero` |
| Lemma 6 (unnumbered, `L846–850`) | `exists_nonpos_minor_or_reduceVec_ne_zero` (see Note 3) |
| Theorem 2 & Algorithm 1 (`alg:find nonpositive minor`, `L852–883`) | `exists_pv1_of_pv2Star`, `exists_pv1_of_pv2`, `pv2StarToPV1`, `pv2StarToPV1_computableInPolyTime`, `pv2StarToPV1_spec` |
| Lemma 7 (`lem:minimalWitness`, `L897–909`) | `exists_minimal_nonpos_minor`, `minimalWitnessAlg`, `minimalWitnessAlg_computableInPolyTime`, `minimalWitnessAlg_spec` |
| Lemma 8 (rational determinant bit-size bound, `L982–984`) | `ratBitSize`, `matrixBitSize`, `det_ratBitSize_le_two_mul`, `det_submatrix_abs_bounds`, `isNondegenerateVector_nondegVec` (see Note 5) |
| Theorem 3: `(PV1) → (PV3)` in poly time (`L913–1005`) | `exists_pv3_of_pv1`, `encPV3Witness`, `decodePV3Witness`, `pv1ToPV3`, `pv1ToPV3_computableInPolyTime`, `pv1ToPV3_spec` |
| Theorem 4: `(PV3) → (PV1)` in poly time (`L1008–1082`) | `principalSchurComplement`, `schurVec`, `principalMinor_union_eq_mul_schurComplement`, `complementaryMatrix_inv_mulVec_schurComplement`, `exists_pv1_of_pv3`, `isPMatrix_iff_not_exists_pv3`, `pv3ToPV1`, `pv3ToPV1_computableInPolyTime`, `pv3ToPV1_spec`, `pv3WitnessToPV1`, `pv3WitnessToPV1_computableInPolyTime`, `pv3WitnessToPV1_spec` (see Note 5) |
| Lemma 9 (two sinks to `(PV1)` in poly time, `L1083–1102`) | `exists_pv1_of_two_sinks`, `twoSinksToPV1`, `twoSinksToPV1_computableInPolyTime`, `twoSinksToPV1_spec` |
| Lemma 10 (`lem:newsink`, `L1092–1136`) | `lem_newsink_repaired`, `twoSinksStep_spec` (see Note 4) |
| Composed pairwise reductions `(PV2) ↔ (PV3)` | `pv2ToPV3`, `pv2ToPV3_computableInPolyTime`, `pv2ToPV3_spec`, `pv3ToPV2`, `pv3ToPV2_computableInPolyTime`, `pv3ToPV2_spec` |
| Intended-domain joint non-vacuity witnesses | `nonvacuity_n2_nonsymmetric`, `nonvacuity_n3_twoSinks` |

## Upstream Library Dependencies

- **`Mathlib`**: `Matrix.det`, `Matrix.adjugate`, `Matrix.inv`, `Matrix.principalMinor` (via `Matrix.submatrix`), `Matrix.toBilin'`, `SimpleGraph`, `Finset.symmDiff`, `ZMod 2`, `Rat`, `Real`, `Complex` eigenvalue/characteristic polynomial tools.
- **`Cslib` & `CslibFrontier`**: `Cslib.RowTable` / `Cslib.RatTable`, `Cslib.Bareiss` (exact integer Bareiss determinant and polynomial-time bit-length bounds), and `Turing.MultiTapeTM.ComputableInPolyTime` together with the `CslibFrontier.Computability.Complexity.PolyTime.*` combinator library (polynomial-time lists, integers, rationals, tables, bounded iteration, and sum elimination).

## Formalization Notes

During formalization of `arXiv:2110.05644` (`main.tex`), five
statements or proof steps required minor precision adjustments to make the Lean 4 statements
completely faithful and unconditionally provable; each discrepancy is accompanied by a compiling
counterexample and sharp repair under standard Lean axioms.

1. **Non-degeneracy of `q` in `(PV3)` (`main.tex:696`)**:
   The printed definition of `(PV3)` states only that `q ∈ ℝ^n` and distinct `α, β ⊆ [n]` satisfy
   `[char(α) ⊕ char(β)] ∩ [out_q(α, M) ⊕ out_q(β, M)] = 0^n`, without explicitly requiring `q` to
   be non-degenerate for `M` (`(C(γ, M)⁻¹ q)_i ≠ 0`). Without non-degeneracy, even the `2 × 2`
   identity P-matrix `I₂` satisfies the literal condition with `q = 0`, `α = ∅`, and `β = {0}`,
   as proved in `Papers.arxiv_2110_05644.pv3_literal_counterexample_identity`. We define
   `Papers.arxiv_2110_05644.IsPV3` with non-vanishing of `(C(α, M)⁻¹ q)_i` and
   `(C(β, M)⁻¹ q)_i` on `i ∈ α ∆ β` (the sharp condition required by Theorem 4 and
   `Papers.arxiv_2110_05644.isPMatrix_iff_not_exists_pv3`), while Theorem 3
   (`Papers.arxiv_2110_05644.exists_pv3_of_pv1`, `Papers.arxiv_2110_05644.pv1ToPV3_spec`)
   additionally produces a globally non-degenerate vector
   `Papers.arxiv_2110_05644.IsNondegenerateVector M q` whenever `M` is non-degenerate.

2. **Numerator index and `det(M) > 0` in Definition 9 (`main.tex:822–825`)**:
   Definition 9 prints `min_{j : A⁻¹_{ji} > 0} x_i / A⁻¹_{ji}` (with `x_i` in the numerator and an
   omitted subscript on `θ_i`), whereas the proof of Lemma 1 (`main.tex:790`) and Lemma 4
   (`main.tex:831`) require `min_{j : A⁻¹_{ji} > 0} x_j / A⁻¹_{ji}` so that `r_i(A, x) ≥ 0`.
   Additionally, Definition 9 states that `x` can be reduced at `i` whenever `M` is invertible and
   `det(M_{[n]-i}) > 0`; if `det(M) < 0`, however, the diagonal entry
   `(M⁻¹)_{ii} = det(M_{[n]-i}) / det(M)` is negative and column `i` of `M⁻¹` need have no positive
   entry at all, as proved on `M = diag(-1, 1)` in
   `Papers.arxiv_2110_05644.canReduceAt_invertible_counterexample`. We formalize
   `Papers.arxiv_2110_05644.CanReduceAt` with `0 < M.det ∧ 0 < M.principalMinor (Finset.univ.erase i)`
   and `reduceTheta` / `reduceVec` with `x j / M⁻¹ j i`, proving
   `Papers.arxiv_2110_05644.inv_diag_pos_of_canReduceAt`,
   `Papers.arxiv_2110_05644.reduceVec_nonneg_mulVec_nonpos`, and
   `Papers.arxiv_2110_05644.exists_reduceVec_ne_zero`.

3. **Unnumbered Lemma 6 (`main.tex:846–850`)**:
   The printed lemma states that for any matrix `M` and strictly positive sign-reversing vector
   `x > 0`, either some `r_i(M, x) ≠ 0` or `det(M) = 0`. For `n = 1`, `M = (-1)`, and `x = (1)`,
   we have `det(M) = -1 ≠ 0` yet `M⁻¹ = (-1)` has no positive entry and `M` is not reducible, as
   proved in `Papers.arxiv_2110_05644.lemma_reduce_or_det_zero_counterexample`. The sharp repair
   `Papers.arxiv_2110_05644.exists_nonpos_minor_or_reduceVec_ne_zero` states that either `M`
   already has a non-positive principal minor (namely `M` itself or an `(n - 1) × (n - 1)`
   principal submatrix) or there exists `i` with `CanReduceAt M i` and `reduceVec M x i ≠ 0`,
   which directly justifies Algorithm 1 (`Papers.arxiv_2110_05644.exists_pv1_of_pv2Star` and
   `Papers.arxiv_2110_05644.pv2StarToPV1_spec`).

4. **Symmetric-difference flip in Lemma 10 (`lem:newsink`, `main.tex:1092–1136`)**:
   Lemma 10 (`lem:newsink`) asserts that given distinct sinks `α, β` for `q` with `α \ β ≠ ∅` and
   positive principal minors at `α`, `β`, and every `β + i` (`i ∈ α \ β`), there is some
   `i ∈ α \ β` and `q'` making both `α` and `β + i` sinks (and its proof takes
   `a = ∑_{j ∈ α Δ β} M_{•,j}` rather than summing columns of `C(β, M)` over `(α Δ β)ᶜ`). On the
   non-symmetric `3 × 3` matrix `M = [[1, 0, 2], [-1, 1, -3], [-2, 2, -3]]` with `α = {0}`,
   `β = {1, 2}`, and `q = (-1, 6, 3)`, every hypothesis of `lem:newsink` holds (`α \ β = {0}` and
   the principal minors at `α`, `β`, and `β ∪ {0}` are all positive), yet no `q' ∈ ℝ³` makes both
   `α` and `β ∪ {0}` sinks simultaneously, as proved in
   `Papers.arxiv_2110_05644.lem_newsink_literal_counterexample`. Allowing the sink step to flip
   any coordinate `k ∈ α Δ β` (`symmDiff β {k}`) and taking `a = C(β, M) · 1_{(α Δ β)ᶜ}` (matching
   the Samelson–Thrall–Wesler construction cited in `main.tex:1104`) always produces a new sink
   `symmDiff β {k}` with strictly smaller symmetric-difference distance `|α Δ (β Δ {k})| = |α Δ β| - 1`,
   proved both algebraically in `Papers.arxiv_2110_05644.lem_newsink_repaired` and in polynomial
   time in `Papers.arxiv_2110_05644.twoSinksStep_spec` and
   `Papers.arxiv_2110_05644.twoSinksToPV1_spec`.

5. **Proof-level refinements in Theorem 1, Lemma 8, and Theorem 4**:
   - *Theorem 1 (`main.tex:779`, Footnote 1)*: Approximating a real eigenvector for a negative
     eigenvalue of `M|_α` does not in general preserve the sign-reversing inequality when an exact
     eigenvector has a zero coordinate, as witnessed on `M = diag(-1, 2)` by
     `Papers.arxiv_2110_05644.eigenvector_perturbation_counterexample`. We formalize both the
     exact real-eigenvector existence proof (`Papers.arxiv_2110_05644.pv1_to_pv2_real`) and an
     exact rational polynomial-time construction (`Papers.arxiv_2110_05644.pv1_to_pv2_exact`,
     `Papers.arxiv_2110_05644.pv1ToPV2`, `Papers.arxiv_2110_05644.pv1ToPV2_computableInPolyTime`,
     `Papers.arxiv_2110_05644.pv1ToPV2_spec`) that first shrinks `α` to a minimal non-positive
     minor `α'` (Lemma 7 / `minimalWitnessAlg`) and then solves `(M|_{α'}) x = e_0` (or finds a
     nonzero kernel vector if singular), yielding an exact rational `(PV2)` witness in polynomial
     time.
   - *Lemma 8 (`main.tex:982–1004`)*: Line 985 prints "denominator is at most `1 / 2^{2σ}`" (for
     `2^{2σ}`) and line 1002 writes `2^{-2(j - 1/2)σ}` inside the tail sum; our formalization
     proves the exact bit-length and magnitude bounds `Papers.arxiv_2110_05644.det_ratBitSize_le_two_mul`
     and `Papers.arxiv_2110_05644.det_submatrix_abs_bounds`, and establishes
     `Papers.arxiv_2110_05644.isNondegenerateVector_nondegVec` for the polynomial-size vector
     `nondegVec d σ j = 2^{-4(j + 1)σ}` (`j ∈ Fin d`, matching 1-indexed `q_i = 2^{-4iσ}`).
   - *Theorem 4 (`main.tex:1032–1044`)*: Eliminating the shared coordinates `S = α ∩ β` by the
     linear map `L` transforms the bottom-right `Sᶜ × Sᶜ` block into the principal Schur complement
     `M / M|_S = M_{Sᶜ, Sᶜ} - M_{Sᶜ, S} (M_{S, S})⁻¹ M_{S, Sᶜ}` (`principalSchurComplement`,
     `ratSchurComplementTable`) rather than the raw principal submatrix `M|_{Sᶜ}`. A non-positive
     principal minor `γ` of `M / M|_S` lifts back to `S ∪ γ` of `M` via the Schur determinant
     identity `Papers.arxiv_2110_05644.principalMinor_union_eq_mul_schurComplement`, completing
     both `Papers.arxiv_2110_05644.exists_pv1_of_pv3` and
     `Papers.arxiv_2110_05644.pv3ToPV1_spec` / `Papers.arxiv_2110_05644.pv3WitnessToPV1_spec`.
