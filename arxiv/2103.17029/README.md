# Existence and Emergent Dynamics of Quadratically Separable States to the Lohe Tensor Model (`arXiv:2103.17029v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of the results in Seung-Yeal Ha, Dohyun Kim, and Hansol Park, *Existence and emergent dynamics of quadratically separable states to the Lohe tensor model* (`arXiv:2103.17029v1`; *SIAM Journal on Applied Dynamical Systems*, 2022).

**Mathematical Scope.** Every declaration in `namespace Papers.arxiv_2103_17029` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All tensor, sphere, rectangular-matrix, unitary-matrix, and special-orthogonal models, global forward well-posedness results, separability equivalences, Lyapunov dissipation identities, and Appendix C emergence theorems (`Propositions 2.1–2.3`, `Proposition 3.1`, `Lemmas 3.1–3.2`, `Corollary 3.1`, `Definition 4.1`, `Remarks 4.1–4.3`, `Propositions 5.1–5.2`, `Lemmas A.1–A.2`, `Lemmas B.1–B.2`, `Theorem C.1`, `Lemma C.1`, `Proposition C.1`, and `Theorem C.2(1)–(4)`), together with the repaired unitary differential inequalities (`Lemmas 4.1–4.2` and Eq. (4.14)) and pointwise velocity bound Eq. (4.22), are proved in `Papers/arxiv_2103_17029/`. In Section 4 (`U(n) × U(m)`), anti-correlated scalar `U(1)` phase modes prevent asymptotic aggregation and phase-locking: `Theorem 4.1`, `Proposition 4.1`, and `Theorem 4.2(1),(3),(4)` are negated under all standing and local hypotheses in `UnitaryEmergence.lean` (paired with joint standing-hypothesis non-vacuity witnesses), and the strictly dependent asymptotic velocity limit `Theorem 4.2(2)` is omitted (see `## Formalization Notes`). On `SO(n) × SO(m)` (Appendix C), unit determinant and real inner-product symmetry eliminate those scalar `U(1)` phase modes, so exponential aggregation and asymptotic phase-locking hold and are proved in `OrthogonalModel.lean`, `OrthogonalHeterogeneous.lean`, and `OrthogonalPhaseLocking.lean`.

## Formalization Notes

This document records statement discrepancies identified while formalizing Seung-Yeal Ha, Dohyun Kim, and Hansol Park, *Existence and emergent dynamics of quadratically separable states to the Lohe tensor model* (`arXiv:2103.17029v1`, `main.tex`), under standard Lean axioms. Every item below corresponds to a compiled statement in `main.tex` and is paired with a public `0`-`sorry` Lean counterexample or disproof theorem in `namespace Papers.arxiv_2103_17029`.

---

### Part I. Emergence Claims in Section 4 (`U(n) × U(m)`)

On `U(n) × U(m)`, taking the trace of the skew-deviation ODE in the proof of `Lemma A.2` (`main.tex:1421, 1443`) produces `tr(I_n) = n` rather than `‖I_n‖_F = √n` in the skew term `I_{25}` of `Lemma A.2`, changing the linear cross-coupling coefficient from `+4 κ √n S(V)` to `+4 κ n S(V)`. Dynamically, this reflects the global `U(1)` center of `U(n) × U(m)`: anti-correlated scalar phase states `U_j = e^{i φ_j} I_n`, `V_j = e^{-i φ_j} I_m` cancel in the product `⟪V_j, V_k⟫_F U_k` so that non-synchronized equilibria exist arbitrarily close to `(I_n, I_m)` and heterogeneous scalar frequency detunings induce non-convergent relative phase drift for arbitrarily large `κ`. (In Appendix C on `SO(n) × SO(m)`, real Frobenius inner products are symmetric so `c_{ki} - c_{ik} = 0`, removing this obstruction.)

1. **`Theorem 4.1` (`main.tex:791–804`, `arXiv:2103.17029v1`) — Homogeneous DUM complete aggregation.**
   - *Statement in source*: For `n ≥ m > 4 √n` and `L(0) < α_{n, m}`, any solution `(U, V)` of Eq. (4.4) satisfies `lim_{t → ∞} L(t) = 0`.
   - *Disproof & non-vacuity*: On `N = 2`, `n = m = 17` (`U(17) × U(17)`, `17 ≥ 17 > 4 √17`), for every `κ > 0` with `H = G = 0`, small anti-correlated phase states `U ≡ ![I_{17}, e^{i θ} I_{17}]`, `V ≡ ![I_{17}, e^{-i θ} I_{17}]` are stationary solutions of Eq. (4.4) with `0 < L(0) < α_{17, 17}` and constant `L(t) = L(0) > 0`. Formalized in `Papers.arxiv_2103_17029.theorem4_1_disproof` (universally quantified over all `κ > 0`) with standing-hypothesis non-vacuity witness `Papers.arxiv_2103_17029.theorem4_1_nonvacuous` (at `κ = 1`).

2. **`Proposition 4.1` (`main.tex:892–903`, `arXiv:2103.17029v1`) — Heterogeneous DUM practical aggregation.**
   - *Statement in source*: Under `n ≥ m`, `D(H) ≥ D(G)`, `κ ≥ κ_c`, and `L(0) < ν_2`, `lim_{κ → ∞} limsup_{t → ∞} L(t) = 0`.
   - *Disproof & non-vacuity*: On `N = 2`, `U(18) × U(17)` with Hermitian `H = ![0, I_{18}]`, `G = ![0, -I_{17}]` (`0 < D_F(G) ≤ D_F(H)`) and synchronized initial data `U(0) = ![I_{18}, I_{18}]`, `V(0) = ![I_{17}, I_{17}]` (`L(0) = 0 < ν_2(κ)` for all `κ > κ_c`), the exact solution `U(t) = ![I_{18}, e^{-i t} I_{18}]`, `V(t) = ![I_{17}, e^{i t} I_{17}]` is independent of `κ` and satisfies `L(π) = 2 √18 + 2 √17 + 70` periodically, so `limsup_{t → ∞} L(t) ≥ 70` for every `κ`. Formalized in `Papers.arxiv_2103_17029.prop4_1_disproof` with non-vacuity witness `Papers.arxiv_2103_17029.prop4_1_nonvacuous`.

3. **`Theorem 4.2(1),(3),(4)` (`main.tex:963–991`, `arXiv:2103.17029v1`) — Heterogeneous DUM relative convergence, common alignment, and asymptotic phase-locking (and omitted downstream `Theorem 4.2(2)`).**
   - *Statement in source*: Under `n ≥ m > 4 √n`, `0 < D(G) ≤ D(H)`, `κ > κ_p > κ_c`, and `max(L(0), L̃(0)) ≤ ν_2`, (1) `lim_{t → ∞} F(t) = 0`, (2) normalized velocities synchronize asymptotically, (3) `U_i(t)ᴴ Ũ_i(t) → X_∞` and `V_i(t)ᴴ Ṽ_i(t) → Y_∞` for common `(X_∞, Y_∞)`, and (4) `U_i(t) U_j(t)ᴴ` and `V_i(t) V_j(t)ᴴ` converge as `t → ∞`.
   - *Disproofs, non-vacuity & downstream note*: Using `H = ![0, I_{18}]`, `G = ![0, -I_{17}]` on `U(18) × U(17)`, for every `κ_p > κ_c` and `κ > κ_p`, comparing `(U, V)` starting at `(I, I)` (`L(0) = 0 < ν_2`) against `(Ũ, Ṽ)` starting at `(![I_{18}, e^{i θ} I_{18}], ![I_{17}, e^{-i θ} I_{17}])` (`L̃(0) < ν_2`) gives constant `F(t) > 0` (`Papers.arxiv_2103_17029.theorem4_2_part1_disproof`), distinct limits `U_0(t)ᴴ Ũ_0(t) = I_{18} ≠ e^{i θ} I_{18} = U_1(t)ᴴ Ũ_1(t)` (`Papers.arxiv_2103_17029.theorem4_2_part3_disproof`), and non-convergent `U_1(t) U_0(t)ᴴ = e^{-i t} I_{18}` (`Papers.arxiv_2103_17029.theorem4_2_part4_disproof`), with joint hypothesis non-vacuity proved in `Papers.arxiv_2103_17029.theorem4_2_nonvacuous`. Part (2) (`main.tex:974–976`), whose asymptotic limit `lim_{t → ∞} ‖U̇_i U_iᴴ - Ũ̇_i Ũ_iᴴ‖_F = 0` depends directly on `lim_{t → ∞} F(t) = 0` from Part (1) via Eq. (4.22), is therefore omitted; the unconditional pointwise Lipschitz inequality Eq. (4.22) itself is proved in `Papers.arxiv_2103_17029.norm_dumNormVel_sub_le`.

---

### Part II. Amended Statement Discrepancies

1. **`Proposition 2.2` (`main.tex:254–264`, `arXiv:2103.17029v1`) — Positive coupling and uniform natural frequencies.**
   - *Discrepancy*: Complete synchronization on `S^{d_1 - 1} × S^{d_2 - 1}` requires `0 < κ` and agent-independent skew-symmetric natural frequencies `Ω_i = Ω`, `Λ_i = Λ` (as in Theorem 3.3 of the cited work Ha–Kim–Park 2021).
   - *Counterexamples & repair*: `Papers.arxiv_2103_17029.prop2_2_counterexample_hetero_freq` (`κ = 2 > 0`, heterogeneous `Ω_0 ≠ Ω_1` on `S¹ × S¹`) and `Papers.arxiv_2103_17029.prop2_2_counterexample_zero_kappa` (`κ = 0`); repaired in `Papers.arxiv_2103_17029.prop2_2_pos_cone_and_exp_sync` (witness: `Papers.arxiv_2103_17029.sds_s1_s2_sync_witness`).

2. **Equation (2.4) (`main.tex:269–274`, `arXiv:2103.17029v1`) — Free-flow term in gradient-flow representation.**
   - *Discrepancy*: Equation (2.4) omits the skew-symmetric free-flow terms `Ω_i u_i` and `Λ_i v_i` from Eq. (2.1) when `(Ω_i, Λ_i) ≠ (0, 0)`.
   - *Counterexample & repair*: `Papers.arxiv_2103_17029.eq_B4_counterexample_nonzero_freq`; repaired for general `(Ω_i, Λ_i)` in `Papers.arxiv_2103_17029.sds_gradFlow_rhsU` / `sds_gradFlow_rhsV` and for `Ω = Λ = 0` in `sds_gradFlow_rhsU_zeroFreq` / `sds_gradFlow_rhsV_zeroFreq`.

3. **Equation (2.8) and `Proposition 2.3` (`main.tex:314–346`, `arXiv:2103.17029v1`) — Multi-sphere mode mask and `0 < κ`.**
   - *Discrepancy*: For `m ≥ 3`, Eq. (2.8) swaps the singleton index mask `i_*^k` (`l == k`) with its complement `1 - i_*^k` (`l != k`), and `Proposition 2.3(2)` requires `0 < κ`.
   - *Counterexamples & repair*: `Papers.arxiv_2103_17029.eq_B15_counterexample_mode_mask` (`m = 3` on `(S¹)³`) and `Papers.arxiv_2103_17029.prop2_3_counterexample_zero_kappa` (`κ = 0`); repaired using `smsModeMask k` (`l != k`) and `0 < κ` in `Papers.arxiv_2103_17029.prop2_3_separability` and `Papers.arxiv_2103_17029.prop2_3_aggregation` (witness: `Papers.arxiv_2103_17029.sms_s1_s1_s2_sync_witness`).

4. **`Proposition 3.1(1)` (`main.tex:508`), `Proposition 5.1(1)` (`main.tex:1220`), and `Proposition 5.2(1)` (`main.tex:1261`, `arXiv:2103.17029v1`) — Unit Frobenius norm in `Definition 1.1`.**
   - *Discrepancy*: `Definition 1.1` (`main.tex:134`) requires `‖U_i^k‖_F = 1`, which in `Propositions 3.1(1)` and `5.1(1)` holds when `‖U_i^k(0)‖_F = 1`, and in `Proposition 5.2(1)` requires rescaling `U_i^p ∈ U(d_p)` (`‖U_i^p‖_F = √d_p`) by `d_p^{-1/2}` with coupling `(∏_p d_p)(κ_1 + κ_2)`. (In `Lemma 3.1`, non-increasing monotonicity of `dmPotential` likewise uses the standing assumption `κ_1, κ_2 ≥ 0` from Eq. (1.1).)
   - *Counterexamples & repairs*: `Papers.arxiv_2103_17029.prop3_1_prop5_1_counterexample_unnormalized` and `Papers.arxiv_2103_17029.prop5_2_counterexample_unitary_qss`; both unnormalized tensor-flow equivalence and normalized `Definition 1.1` quadratic separability are formalized in `prop3_1_tensorProd_sol`, `prop3_1_qss`, `isLoheTensorSol_tensorProdMatrices_of_isMMSol`, `isQuadraticallySeparable_of_isMMSol`, `isLoheTensorSol_tensorProdMatrices_of_isMUMSol`, and `isQuadraticallySeparable_of_isMUMSol` (witnesses: `dm_u2_u3_witness`, `mum_noncommuting_qss_witness`).

5. **`Lemma 3.2` (`main.tex:589–598`) and Equation (3.15) (`main.tex:656`, `arXiv:2103.17029v1`) — Hamiltonian rank-4 structure and `V_j` coupling constant.**
   - *Discrepancy*: Unitarity preservation in `Lemma 3.2` requires `B_j`, `C_j` to act as skew-Hermitian matrix multiplications (such as `(-i H_j) ⊗ I_n` introduced at `main.tex:642`) rather than arbitrary skew-Hermitian tensors on `ℂ^{n² × n²}`, and the `V_j` equation in Eq. (3.15) has coupling `κ = κ_1 + κ_2` (`main.tex:634, 638`) rather than `κ_1`.
   - *Counterexamples & repair*: `Papers.arxiv_2103_17029.lemma3_2_counterexample_rank4_skew` and `Papers.arxiv_2103_17029.eq_C17_counterexample_kappa1`; repaired in `Papers.arxiv_2103_17029.repaired_lemma3_2_unitary_invariance`.

6. **`Corollary 3.1` (`main.tex:666–671`, `arXiv:2103.17029v1`) — Prefactor `-1 / (κ N)` vs. `-κ / N`.**
   - *Discrepancy*: Because `U̇_j` and `V̇_j` already include a factor of `κ`, factoring `‖U̇_j‖_F^2 + ‖V̇_j‖_F^2` out of `Lemma 3.1` yields `-1 / (κ N)` for `κ ≠ 0` (or `κ dE/dt = -N⁻¹ ∑_j (‖U̇_j‖_F^2 + ‖V̇_j‖_F^2)` for all `κ`) rather than `-κ / N`.
   - *Counterexample & repairs*: `Papers.arxiv_2103_17029.cor3_1_counterexample_kappa_two`; repaired in `Papers.arxiv_2103_17029.repaired_cor3_1_dmPotential_scaled_hasDerivWithinAt` and `repaired_cor3_1_dmPotential_hasDerivWithinAt`.

7. **`Remark 4.3` (`main.tex:1106–1114`, `arXiv:2103.17029v1`) — Rotating-frame phase-locked ansatz.**
   - *Discrepancy*: Substituting `(U_i^∞ e^{-i Γ_U t}, V_i^∞ e^{-i Γ_V t})` into Eq. (4.1) gives index `V_i^∞` (instead of unbound `V_j^∞`) and inner-product order `⟪V_i^∞, V_k^∞⟫_F U_k^∞ (U_i^∞)ᴴ - ⟪V_k^∞, V_i^∞⟫_F U_i^∞ (U_k^∞)ᴴ`.
   - *Counterexample & repair*: `Papers.arxiv_2103_17029.remark4_3_counterexample_pl_order`; repaired equivalence proved in `Papers.arxiv_2103_17029.isDUMSol_rotatingFrame_iff_phaseLocked`.

8. **`Lemma A.2` (`main.tex:1404–1412`) and `Lemma 4.1` (`main.tex:773–780`, Eq. (4.6), `arXiv:2103.17029v1`) — Skew trace factor `n` vs. `√n`.**
   - *Discrepancy*: In the proof of `Lemma A.2` (`main.tex:1421, 1443`), `tr(I_n) = n` (not `√n`), giving `+4 κ n S(V)` and `+4 κ m S(U)` in `Lemma A.2` and linear coefficient `(-2 κ m + 4 κ (n + √n)) L` in `Lemma 4.1` (and analogously in Eq. (4.14)).
   - *Counterexamples & repairs*: `Papers.arxiv_2103_17029.lemmaA_2_counterexample` and `Papers.arxiv_2103_17029.lemma4_1_counterexample`; repaired in `Papers.arxiv_2103_17029.repaired_lemmaA_2_dmSkew_hasDerivWithinAt`, `repaired_lemma4_1_dmTotalAgg_hasDerivWithinAt`, and `repaired_hetero_dmTotalAgg_hasDerivWithinAt`.

9. **`Lemma B.1` (`main.tex:1561–1571`), `Lemma B.2` (`main.tex:1662–1672`), and `Lemma 4.2` (`main.tex:866–875`, `arXiv:2103.17029v1`) — Two-solution `max(L, L̃)` dependence, coupling factors, and Frobenius frequency norm.**
   - *Discrepancy*: Estimating differences between `(U, V)` and `(Ũ, Ṽ)` requires `M = max(L, L̃)` rather than `L` alone (otherwise setting `(U, V)` to a synchronized equilibrium `L = 0` leaves `L̃ > 0` uncontrolled), retains `κ` on all coupling terms in `Lemmas B.1–B.2` and the `m κ` prefactor on `(m κ / N) ∑_k I_{51}` (giving `4 m κ M d(U, Ũ)` rather than `4 L d(U, Ũ)` in `main.tex:1666, 1692, 1701`), interprets the undefined matrix norm `‖·‖_∞` in `D(H)` and `D(G)` (`main.tex:873, 1705`) as the Frobenius norm `D_F(H), D_F(G)` matching the Frobenius Cauchy–Schwarz bound `|I_{52}| = |tr((S_{ij} - S̃_{ij})(H_j - H_i))| ≤ D_F(H) d(U, Ũ)` (`main.tex:1709`, where operator or entrywise max norms fail by `√n`), and replaces `4 √n` by `4 n` in `I_{56}`, yielding linear-in-`M` coefficient `κ(8n + 18) M F` in `Lemma 4.2`.
   - *Counterexample & repairs*: `Papers.arxiv_2103_17029.lemmaB_1_B_2_4_2_counterexample`; repaired in `Papers.arxiv_2103_17029.repaired_lemmaB_1_dmDiff_hasDerivWithinAt`, `repaired_lemmaB_2_dmSkewDiff_hasDerivWithinAt`, and `repaired_lemma4_2_dmRelAgg_hasDerivWithinAt`.

10. **`Theorem C.1` (`main.tex:1818–1827`) and `Lemma C.1(2)` (`main.tex:1896`, `arXiv:2103.17029v1`) — Dimension ordering `m ≤ n`, quadratic root formula, and `max(L, L̃)`.**
    - *Discrepancy*: Combining the diameter and skew differential inequalities in the proof of `Theorem C.1` (`main.tex:1846`) uses `m ≤ n`, and the unique positive root of `(2n + 8/3) s^2 + (4n + 9) s - 2m = 0` has radicand `(12n + 27)^2 + 48m(3n + 4)` (rather than `(12n + 27)^2 + 24m(3n + 4)`) and denominator `4(3n + 4)` (rather than `4(4n + 3)`) in the threshold `α_{n, m}` of `Theorem C.1`. In the second inequality of `Lemma C.1`, as in `Lemma 4.2`, single `L` is replaced by `M = max(L, L̃)` with Frobenius frequency diameters `D_F(Ω), D_F(Ψ)` (interpreting the undefined `‖·‖_∞` in `main.tex:1883` as `‖·‖_F`) and linear-in-`M` coefficient `κ(8n + 18) M F` (carried into `dsomKappaP`, while `Theorem C.2` retains the exact initial-data basin `max(L^0, L̃^0) ≤ ν_2` from `main.tex:1966` via strict negative drift at `L^0 = ν_2` on `SO(n) × SO(m)`).
    - *Counterexamples & repairs*: `Papers.arxiv_2103_17029.theoremC_1_printed_alpha_ne_root`, `Papers.arxiv_2103_17029.theoremC_1_counterexample_omitted_m_le_n`, and `Papers.arxiv_2103_17029.lemmaC_1_counterexample_single_L`; repaired in `Papers.arxiv_2103_17029.repaired_theoremC_1_complete_aggregation`, `repaired_lemmaC_1_dsomRelAgg_hasDerivWithinAt`, and `repaired_theoremC_2_exp_relAgg_decay` / `repaired_theoremC_2_normVel_sync` / `repaired_theoremC_2_common_alignment` / `repaired_theoremC_2_phase_locking` (witnesses: `dsom_so3_so2_sync_witness`, `dsom_hetero_so3_so2_witness`).

## Source & Attribution

- **Title**: *Existence and emergent dynamics of quadratically separable states to the Lohe tensor model*
- **Author(s)**: Seung-Yeal Ha, Dohyun Kim, Hansol Park
- **Copyright**: Copyright © 2022 Seung-Yeal Ha, Dohyun Kim, Hansol Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.17029 (`arXiv:2103.17029v1`); DOI: https://doi.org/10.1137/21m1409664; SIAM Journal on Applied Dynamical Systems
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
|:--- |:--- |
| `LoheTensor.lean` | Rank-`m` complex Lohe tensor model (Eq. (1.1)), norm conservation, global forward existence/uniqueness, interleaved matrix tensor product, and `Definition 1.1` (`IsQuadraticallySeparable`). |
| `DoubleSphere.lean` | Swarm double-sphere (SDS) model (Eq. (2.1)), generalized Lohe matrix reduction (Eqs. (2.2)–(2.3)), sphere/norm trapping, and `Proposition 2.1`. |
| `DoubleSphereDynamics.lean` | Repaired `Proposition 2.2` (positivity-cone trapping and exponential synchronization), Riemannian gradient-flow decomposition (Eqs. (2.4)–(2.5)), energy dissipation, and `S¹ × S²` witness (`sds_s1_s2_sync_witness`). |
| `MultiSphere.lean` | Swarm multi-sphere (SMS) potential and flow (Eqs. (2.6)–(2.7)), repaired mode-mask tensor equation (Eq. (2.8)), repaired `Proposition 2.3`, and `S¹ × S¹ × S²` witness (`sms_s1_s1_s2_sync_witness`). |
| `MultiMatrix.lean` | Rank-`2m` multi-matrix (MM) model (Section 5.1, generalizing Eq. (3.11)), global forward flow, and repaired `Proposition 5.1` (unnormalized and unit-norm QSS equivalences). |
| `MultiUnitary.lean` | Multiple unitary matrix (MUM) model (Section 5.2), unitary-group invariance, repaired `Proposition 5.2`, and non-commuting `U(2) × U(2)` witness (`mum_noncommuting_qss_witness`). |
| `DoubleMatrix.lean` | Double-matrix (DM) model (Eqs. (1.2)/(3.5), (3.9)), repaired `Proposition 3.1`, and zero-frequency Lyapunov dissipation identity (`Lemma 3.1`). |
| `DoubleUnitary.lean` | Double unitary matrix (DUM) model (Eq. (3.15)), repaired `Lemma 3.2`, global `U(n) × U(m)` flow, repaired `Corollary 3.1`, and non-commuting `U(2) × U(3)` witness (`dm_u2_u3_witness`). |
| `UnitaryAggDefs.lean` | `Definition 4.1` (`TendsToPhaseLockedState`), unitary diameter/skew functionals (Eqs. (4.3), (4.8)–(4.11)), unitary skew identity (Appendix A), and Danskin right-hand derivative helper for finite suprema of norms. |
| `UnitaryEstimates.lean` | `Lemma A.1`, repaired `Lemma A.2`, and repaired `Lemma 4.1` (Eq. (4.6)). |
| `UnitaryHeteroEstimates.lean` | Heterogeneous skew-deviation ODE and repaired heterogeneous total-aggregation differential inequality (Eq. (4.14)), plus inner-product-symmetric specialization for real orthogonal embeddings. |
| `UnitaryRelativeEstimates.lean` | Repaired `Lemma B.1`, repaired `Lemma B.2`, repaired `Lemma 4.2` (Eq. (4.12)), symmetric specialization, pointwise normalized-velocity synchronization bound (Eq. (4.22)), and repaired `Remark 4.3`. |
| `UnitaryEmergence.lean` | Homogeneous DUM rotating-frame reduction, `Remark 4.1`, cubic root existence/uniqueness (`Remark 4.2`), and disproofs + standing-hypothesis non-vacuity witnesses for `Theorem 4.1`, `Proposition 4.1`, and `Theorem 4.2(1),(3),(4)`. |
| `OrthogonalModel.lean` | Double special-orthogonal `SO(n) × SO(m)` model (Appendix C), real inner-product symmetry (`Remark C.1`), Galois-conjugation `SO(n) × SO(m)` global flow, repaired `Theorem C.1`, and `SO(3) × SO(2)` witness (`dsom_so3_so2_sync_witness`). |
| `OrthogonalHeterogeneous.lean` | Repaired `Lemma C.1(1),(2)`, cubic root pair `(ν₁, ν₂)` (`Remark C.2`), finite-time entrance barrier, and `Proposition C.1` (practical aggregation as `κ → ∞`). |
| `OrthogonalPhaseLocking.lean` | Explicit threshold `dsomKappaP`, repaired `Theorem C.2(1)–(4)` (exponential `F`-decay, normalized velocity synchronization, common `SO(n) × SO(m)` alignment, and asymptotic phase-locking), and heterogeneous `SO(3) × SO(2)` witness (`dsom_hetero_so3_so2_witness`). |
| `Errata.lean` | Public genuine-carrier counterexamples for amended statement discrepancies in Sections 2, 3, 5, and `Remark 4.3`. |
| `ErrataEstimates.lean` | Public genuine-carrier counterexamples for repaired differential-inequality and threshold discrepancies in Section 4 and Appendices A–C. |
