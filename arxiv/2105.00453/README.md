# Formalization of `arXiv:2105.00453`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amélie Lambert, *A tight compact quadratically constrained convex relaxation
of the Optimal Power Flow problem* (`arXiv:2105.00453v1`), placed strictly inside namespace
`Papers.arxiv_2105_00453` and proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Three minor discrepancies in the compiled preprint (`CompactRelaxationsOfOPF.tex`,
`arXiv:2105.00453v1`) were identified and repaired in the formalization (Notes 1–3 below), each
witnessed by a machine-checked counterexample theorem in `Papers/arxiv_2105_00453/Witnesses.lean`
proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Note 4
documents the standard strict Primal Slater constraint qualification used to establish dual
attainment in Corollary 1.

### 1. Omitted multiplier nonnegativity and `c`-vector dimension typo in dual `(D)`

- **Source location**: `CompactRelaxationsOfOPF.tex:458-472`, specifically `L470-471` (`arXiv:2105.00453v1`).
- **Issue**:
  1. The variable declaration of `(D)` at `L471` lists all multipliers as unconstrained real
     vectors `(\phi, \overline{\gamma}, \underline{\gamma}, \overline{\theta}^p, \underline{\theta}^p, \overline{\theta}^q, \underline{\theta}^q, \rho) \in \mathbb{R}^{|C|} \times \mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}^{|N_g|} \times \mathbb{R}^{|N_g|} \times \mathbb{R}^{|N_g|} \times \mathbb{R}^{|N_g|} \times \mathbb{R}` without nonnegativity constraints on the six inequality multiplier vectors, even though the strong-duality argument at `L483` and `L486` explicitly relies on their nonnegativity (`"since all coefficients ... are non-negative"`). Without those sign conditions, `(D)` becomes unbounded above (`+∞`) on feasible Primal-Slater instances because adding `(-t, -t)` to `(\overline{\gamma}, \underline{\gamma})` leaves `\gamma' = \overline{\gamma} - \underline{\gamma}` and the LMI matrix `W` unchanged while adding `\sum_{i \in N} (\overline{v}_i - \underline{v}_i) t` to the dual objective.
  2. At `L470`, the linear cost vector is written `c = (\mathbf{c}, \mathbf{0}_{|N_g| + 2n})`,
     giving total length `2|N_g| + 2n` (or `|N_g| + 2n`), whereas in the LMI block `W` at `L462-463`
     `c` is added to `\overline{\theta} - \underline{\theta} + \sum_{r \in C} \phi_r a_r \in \mathbb{R}^{2|N_g|}` (the intended padding is `\mathbf{0}_{|N_g|}`).
- **Counterexamples**:
  - `Papers.arxiv_2105_00453.erratum_dual_unbounded_without_nonneg` proves on the feasible
    Primal-Slater 2-bus network `twoBusOPF` that `twoBusErratumDual t` satisfies the LMI
    `(twoBusOPF.dualBlockMatrix (twoBusErratumDual t)).PosSemidef` for every `t : ℝ` with
    `twoBusOPF.sdpDualObjective (twoBusErratumDual t) = 5 * t → +∞`, strictly exceeding both
    `twoBusOPF.sdpOptVal` and `twoBusOPF.opfOptVal` (e.g., at `t = 10`, `50 > 36`).
  - `Papers.arxiv_2105_00453.erratum_dual_c_dim_mismatch` proves for every nonempty bus network
    that `Fintype.card (YVar Ng)` (`2|N_g|`) disagrees with both `|N_g| + 2n` and `2|N_g| + 2n`.
- **Formalization**: `OPFProblem.costVec` defines `c = (\mathbf{c}, \mathbf{0}_{|N_g|}) ∈ ℝ^{2|N_g|}`,
  and `OPFProblem.IsSDPDualFeasible` includes `0 ≤ \overline{\gamma}_b, \underline{\gamma}_b, \overline{\theta}^p_i, \underline{\theta}^p_i, \overline{\theta}^q_i, \underline{\theta}^q_i`. Under this repair, strong duality (`sdpDualOptVal_eq_sdpOptVal`) and Theorem 1 (`bestRelaxOptVal_eq_sdpOptVal`, `bestRelaxSymmOptVal_eq_sdpOptVal`) hold unconditionally whenever `∀ i, 0 ≤ C_{i,i}`, while Corollary 1 holds given any dual optimum (`corollary1_of_isSDPDualOptimal`) and establishes dual attainment under the strict Primal Slater condition `HasSDPPrimalSlater` (`exists_isSDPDualOptimal_of_hasSDPPrimalSlater`, `corollary1_of_hasSDPPrimalSlater`; see Note 4 below).

### 2. Eigenvalue-sign and trace-sign slips in the proof of `v(P) ≤ v(SDP)`

- **Source location**: `CompactRelaxationsOfOPF.tex:427-436` (proof of Theorem 1, `arXiv:2105.00453v1`).
- **Issue**: While proving feasibility of `(x = 0, y = \bar{y}, z = \Diag(\bar{X}))` for
  Constraints `(28)–(29)` in `(\overline{OPF}_{\bar{\phi}, \bar{\gamma}'})`, the text asserts
  `\lambda_r \leq 0` and `\lambda_r \sum \bar{X}_{i,i} \leq 0` at `L427`, then writes
  `-\lambda_r \sum \bar{X}_{i,i} \geq 0` and `\langle A_r, \bar{X} \rangle \geq 0` at `L430`,
  and similarly `-\lambda'_r \sum \bar{X}_{i,i} \geq 0` and `\langle -A_r, \bar{X} \rangle \geq 0`
  at `L434-435`. In general, `\lambda_r = \lambda_{\min}(A_r)` (and `\lambda'_r = \lambda_{\min}(-A_r)`)
  need not be nonpositive, `-λ_r \sum \bar{X}_{i,i}` and `λ_r \sum \bar{X}_{i,i}` have opposite signs,
  and `\langle A_r, \bar{X} \rangle` and `\langle -A_r, \bar{X} \rangle` cannot both be nonnegative
  whenever nonzero.
- **Counterexample**: `Papers.arxiv_2105_00453.erratum_thm1_trace_slips` constructs the valid
  1-bus Primal-Slater instance `oneBusOPF` with `(y₁, X₁)` feasible for `(SDP)` and proves
  `0 < oneBusOPF.lambdaMinPos (Sum.inl (Sum.inl 0))`,
  `0 < oneBusOPF.lambdaMinPos (Sum.inl (Sum.inl 0)) * oneBusSlaterX.trace`,
  `-oneBusOPF.lambdaMinPos (Sum.inl (Sum.inl 0)) * oneBusSlaterX.trace < 0`,
  `Matrix.symmTraceInner (-oneBusOPF.quadMat (Sum.inl (Sum.inl 0))) oneBusSlaterX < 0`,
  `Matrix.symmTraceInner (oneBusOPF.quadMat (Sum.inr (Sum.inl 0))) oneBusSlaterX < 0`, and
  `-oneBusOPF.lambdaMinNeg (Sum.inr (Sum.inl 0)) * oneBusSlaterX.trace < 0`, while confirming that
  both convexified inequalities `compactIneqOne ≤ 0` and `compactIneqTwo ≤ 0` hold at `(0, y₁, diag X₁)`.
- **Formalization**: Using `⟨A_r, X⟩ + a_rᵀ y = b_r`, the shifted constraint expressions at `(0, y, diag X)`
  simplify directly to `-⟨A_r - λ_r I, X⟩` and `-⟨-A_r - λ'_r I, X⟩`
  (`compactIneqOne_zero_diag_eq` and `compactIneqTwo_zero_diag_eq` in `DualityWeak.lean`), both of
  which are nonpositive by the Hammer–Rubin PSD shift (`A_r - λ_r I ⪰ 0`, `-A_r - λ'_r I ⪰ 0`)
  and `X ⪰ 0`, proving `isRelaxedOPFFeasible_zero_diag_of_isSDPFeasible` and `v(P) ≤ v(SDP)`
  without any sign assumptions on `λ_r`, `λ'_r`, or `⟨A_r, X⟩`.

### 3. Sign flips in the expanded display of the `(SDP)` equality constraints

- **Source location**: `CompactRelaxationsOfOPF.tex:400-403` (display following Constraint `(32)`, `arXiv:2105.00453v1`).
- **Issue**: When expanding `\langle A_r, X \rangle + a_rᵀ y = b_r` in `(SDP)` at `L400-403`, the
  printout places a minus sign instead of a plus sign before the neighbor sum
  `\sum_{k \in \delta(i)}` in all four lines (and flips the sign of `\mathbf{I}_{i,i}` in `L402-403`),
  inconsistent with Eqs. `(1)–(4)` (`L202-205`) at rank-one `X = x xᵀ` and with `\langle A_r, X \rangle`
  in `L383`.
- **Counterexample**: `Papers.arxiv_2105_00453.erratum_sdp_expansion_sign_flips` evaluates all
  four literal display equations of `L400-403` at the `(OPF)`-feasible and `(SDP)`-feasible
  solution `(e, f, p, q) = (1, 0, 4, 1)` of `twoBusOPF` (`X = x xᵀ`) and proves that all four
  equations fail (`-5 ≠ -1`, `-2 ≠ 2`, `2 ≠ -4`, `1 ≠ -1`), while `\langle A_r, X \rangle + a_rᵀ y = b_r`
  holds for every `r`.
- **Formalization**: `(SDP)` (`OPFProblem.IsSDPFeasible`) uses the exact compact equation
  `Matrix.symmTraceInner (P.quadMat r) X + P.linVec r ⬝ᵥ y = P.rhsVal r` (`L383`), whose exact
  coordinate expansion on any symmetric matrix `X` is established in
  `OPFProblem.symmTraceInner_quadMat_of_isSymm` (`Defs.lean`).

### 4. Strict Primal Slater condition (`HasSDPPrimalSlater`) for dual attainment in Corollary 1

- **Source location**: `CompactRelaxationsOfOPF.tex:496-498` (Corollary 1, `arXiv:2105.00453v1`).
- **Context**: While strong SDP duality `v(D) = v(SDP)` (`sdpDualOptVal_eq_sdpOptVal`) and
  Theorem 1 `v(P) = v(SDP)` (`bestRelaxOptVal_eq_sdpOptVal`, `bestRelaxSymmOptVal_eq_sdpOptVal`)
  hold unconditionally whenever `∀ i, 0 ≤ C_{i,i}`, Corollary 1 constructs optimal parameters
  `(\phi^*, \gamma'^*)` from an *optimal* dual solution of `(D)`. Without a constraint
  qualification, the supremum `v(D)` may fail to be attained by any feasible dual vector even when
  `(SDP)` is feasible and finite.
- **Formalization**: `OPFProblem.corollary1_of_isSDPDualOptimal` recovers all optimality
  equalities of Corollary 1 unconditionally from any dual optimum `d` of `(D)`. To guarantee
  existence of such a dual optimum, `OPFProblem.exists_isSDPDualOptimal_of_hasSDPPrimalSlater` and
  `OPFProblem.corollary1_of_hasSDPPrimalSlater` (in `Papers/arxiv_2105_00453/Corollary1.lean`)
  assume the standard strict Primal Slater condition `OPFProblem.HasSDPPrimalSlater` in addition to
  `∀ i, 0 ≤ C_{i,i}` (and `[Nonempty (Bus Ng Nd)]`, i.e., `n ≥ 1`, stated at `L193, L214`, where
  `(P)` and the McCormick box bounds are defined).

## Source & Attribution

- **Title**: *A tight compact quadratically constrained convex relaxation of the Optimal Power Flow problem*
- **Author(s)**: Amélie Lambert
- **Copyright**: Copyright © 2021 Amélie Lambert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.00453 (`arXiv:2105.00453v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Mathematical content formalized (Sections 1–4, under standard Lean axioms)**:
  - Rectangular AC-OPF formulation `(OPF)` (`Defs.lean`), Hammer–Rubin convexification `(20)–(27)`
    (`Convexification.lean`, `Witnesses.lean`), equivalent reformulation family `(OPF_{φ,γ})`
    (`Convexification.lean`), and compact McCormick convex relaxation `(\overline{OPF}_{φ,γ'})`
    with valid box-node convexity/closedness and lower bound `v(\overline{OPF}_{φ,γ'}) ≤ v(OPF)`.
  - Rank SDP relaxation `(SDP)` and repaired dual SDP `(D)` (`Defs.lean`, `DualityWeak.lean`),
    reduced `(SDP)` equivalence, weak duality `v(D) ≤ v(\overline{OPF}_{φ,γ'}) ≤ v(P) ≤ v(SDP)`
    (`DualityWeak.lean`), and unconditional strong SDP duality `v(D) = v(SDP)` via compactification
    and Hahn–Banach separation (`DualityStrong.lean`).
  - **Theorem 1** (`v(P) = v(SDP)` in `DualityStrong.lean`, plus symmetric-parameter variant
    `v(P_symm) = v(SDP)` in `Corollary1.lean`).
  - **Corollary 1** (`Corollary1.lean`), both given a dual optimum of `(D)`
    (`corollary1_of_isSDPDualOptimal`) and proving dual attainment under the strict Primal Slater
    condition `HasSDPPrimalSlater` (`exists_isSDPDualOptimal_of_hasSDPPrimalSlater`,
    `corollary1_of_hasSDPPrimalSlater`).
  - **Algorithm 1 (`COPF`)** (`AlgorithmCOPF.lean`): root-node tightness, box-tightening
    monotonicity, spatial branching partition validity, exact `(OPF)` recovery under the `2n`
    equalities `z_k = x_k^2`, and quadratic envelope gap bound `(u_k - l_k)^2 / 4`.
  - Non-degenerate 2-bus Primal-Slater joint witness and four counterexample theorems covering all
    three source discrepancies (`Witnesses.lean`, `## Formalization Notes`).
- **Non-mathematical / empirical parts not formalized**: Section 5 (experimental comparisons on
  20 `PG-lib` instances using `Mosek`, `Cplex`, `Baron`, and `Ipopt`, Tables 1–2, and Figure 1
  `perf_profile.png`) and Section 6 (narrative conclusions) are empirical benchmark evaluations and
  prose commentary rather than mathematical definitions or proofs.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2105_00453/Defs.lean` | `(OPF)`, `(A_r, a_r, b_r)`, `(λ_r, λ'_r)`, `(OPF_{φ,γ})`, `(\overline{OPF}_{φ,γ'})`, `(P)`, `(SDP)`, `(D)` |
| `Papers/arxiv_2105_00453/Convexification.lean` | Sections 2–3 convexity, Hammer–Rubin PSD shift, `(OPF) ↔ (OPF_{φ,γ})`, McCormick relaxation |
| `Papers/arxiv_2105_00453/DualityWeak.lean` | Reduced `(SDP)`, repaired `v(P) ≤ v(SDP)`, weak duality `v(D) ≤ v(P) ≤ v(SDP)` |
| `Papers/arxiv_2105_00453/DualityStrong.lean` | Unconditional strong duality `v(D) = v(SDP)` and **Theorem 1** (`v(P) = v(SDP)`) |
| `Papers/arxiv_2105_00453/Corollary1.lean` | Symmetric `(P_symm)` equality and **Corollary 1** (dual-optimal & Primal Slater attainment) |
| `Papers/arxiv_2105_00453/AlgorithmCOPF.lean` | **Algorithm 1 (`COPF`)** spatial branch-and-bound soundness and `2n` exactness |
| `Papers/arxiv_2105_00453/Witnesses.lean` | Expanded `(20)–(27)` equivalence, 2-bus joint witness, `## Formalization Notes` counterexamples |
| `README.md` (`## Formalization Notes`) | Source discrepancies, standard-Lean-axiom counterexamples, and constraint-qualification notes |

## Source Correspondence

| Source item (`CompactRelaxationsOfOPF.tex`) | Lean declaration(s) |
|:--- |:--- |
| `(OPF)`, Eqs. `(1)–(8)` (`L199-214`) | `OPFProblem`, `OPFProblem.IsOPFFeasible`, `OPFProblem.opfObjective`, `OPFProblem.opfOptVal` |
| Squared lift & bounds `(9)–(10), (11)` (`L243-248`) | `quadPairDiff`, `OPFProblem.IsOPFFamilyFeasible`, `OPFProblem.IsRelaxedOPFFeasible` |
| Hammer–Rubin eigenvalues & `(20)–(27)` (`L264-276`) | `OPFProblem.lambdaMinPos`, `OPFProblem.lambdaMinNeg`, `OPFProblem.quadMat_sub_lambdaMinPos_posSemidef`, `OPFProblem.neg_quadMat_sub_lambdaMinNeg_posSemidef`, `OPFProblem.compactIneq_expanded_eq` |
| Compact constraints `(A_r, a_r, b_r)` (`L305-306`) | `OPFProblem.quadMat`, `OPFProblem.linVec`, `OPFProblem.rhsVal`, `OPFProblem.compactEq_iff_powerBalance` |
| Family `(OPF_{φ,γ})` & equivalence (`L314-333`) | `OPFProblem.paramObj`, `OPFProblem.paramObj_symm_eq`, `OPFProblem.isOPFFamilyFeasible_iff_isOPFFeasible`, `OPFProblem.opfFamilyOptVal_eq_opfOptVal` |
| McCormick set `D` & `(\overline{OPF}_{φ,γ'})` (`L342-356`) | `OPFProblem.mcLower`, `OPFProblem.mcUpper`, `OPFProblem.InOPFMcCormick`, `OPFProblem.convex_inOPFMcCormick`, `OPFProblem.isClosed_inOPFMcCormick`, `OPFProblem.convex_isRelaxedOPFFeasible`, `OPFProblem.relaxedOPFOptVal_le_opfOptVal` |
| Problem `(P)` (`L365-374`) | `OPFProblem.IsBestRelaxParamFeasible`, `OPFProblem.bestRelaxOptVal`, `OPFProblem.bestRelaxSymmOptVal` |
| Rank relaxation `(SDP)` (`L380-405`) | `liftYBlock`, `OPFProblem.sdpObjective`, `OPFProblem.IsSDPFeasible`, `OPFProblem.sdpOptVal`, `OPFProblem.sdpOptVal_eq_reducedSDPOptVal`, `OPFProblem.sdpOptVal_le_opfOptVal` |
| Dual SDP `(D)` (`L458-475`) | `OPFDualVars`, `OPFProblem.dualBlockMatrix`, `OPFProblem.IsSDPDualFeasible`, `OPFProblem.sdpDualObjective`, `OPFProblem.sdpDualOptVal`, `OPFProblem.sdpDualOptVal_eq_sdpOptVal` |
| **Theorem 1** (`L409-491`) | `OPFProblem.bestRelaxOptVal_le_sdpOptVal`, `OPFProblem.bestRelaxOptVal_eq_sdpOptVal`, `OPFProblem.bestRelaxSymmOptVal_eq_sdpOptVal` |
| **Corollary 1** (`L496-498`) | `OPFProblem.IsSDPDualOptimal`, `OPFProblem.corollary1_of_isSDPDualOptimal`, `OPFProblem.exists_isSDPDualOptimal_of_hasSDPPrimalSlater`, `OPFProblem.corollary1_of_hasSDPPrimalSlater` |
| **Algorithm 1 (`COPF`)** (`L502-517`) | `OPFProblem.copf_root_sound_of_isSDPDualOptimal`, `OPFProblem.copf_root_sound_of_hasSDPPrimalSlater`, `OPFProblem.copf_box_tightening_mono`, `OPFProblem.copf_node_valid`, `OPFProblem.copf_branch_partition_sound`, `OPFProblem.copf_node_exact_of_sq`, `OPFProblem.copf_global_optimality_of_sq`, `OPFProblem.copf_sq_violation_le` |
| Joint witness & formalization notes | `twoBusOPF_joint_witness`, `erratum_dual_unbounded_without_nonneg`, `erratum_dual_c_dim_mismatch`, `erratum_thm1_trace_slips`, `erratum_sdp_expansion_sign_flips` |
