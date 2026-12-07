# Breaking of Ensemble Equivalence for Dense Random Graphs Under a Single Constraint

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Frank den Hollander and Maarten Markering,
*Breaking of ensemble equivalence for dense random graphs under a single constraint*,
`arXiv:2107.04351` (Journal of Applied Probability, 2023, DOI `10.1017/jpr.2022.127`),
based on the source manuscript `BEE-SC-30092022.tex`.

## Source & Attribution

- **Title**: *Breaking of ensemble equivalence for dense random graphs under a single constraint*
- **Author(s)**: Frank den Hollander, Maarten Markering
- **Copyright**: Copyright © 2023 Frank den Hollander, Maarten Markering (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.04351 (`arXiv:2107.04351v3`); DOI: https://doi.org/10.1017/jpr.2022.127; Journal of Applied Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries of `BEE-SC-30092022.tex` are
formalized in `namespace Papers.arxiv_2107_04351` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Four mathematical discrepancies identified in the source
manuscript are documented in [Formalization Notes](#formalization-notes) together with formal counterexamples on
genuine graph and graphon carriers and sharpened theorem statements.

Supporting reusable graphon prerequisites proved under standard Lean axioms:

- `PaperLib/Combinatorics/DenseGraphLimits/GeneralizedHolder.lean`: Finner's generalized Hölder
  inequality, Chatterjee–Diaconis constant-graphon reduction for single-subgraph ERGM free energy,
  and Lubetzky–Zhao replica-symmetry convex-minorant criterion.
- `PaperLib/Combinatorics/DenseGraphLimits/GraphonOperatorExt.lean`: symmetric integral operators
  on $L^2(\Omega, \mu)$, operator-norm continuity in the cut metric `cutDist`, and exact identity
  between empirical-graphon operator norm and normalized spectral radius `n⁻¹ λ_1(G)`.

## Section-to-Module Map

| Paper Reference | Formalized Declarations | Module |
|---|---|---|
| §1.2.1–§1.2.3, Def. 1.2, Eq. (1.5) | `microcanonicalMeasure`, `canonicalMeasure`, `relativeEntropy`, `relativeEntropy_eq_of_isGraphical`, `graphonEntropy`, `constrainedGraphons`, `IsEnsembleEquivalent` | `Ensembles.lean`, `VariationalLimit.lean` |
| §1.2.3, Theorem 1.3 (`th:Limit`) | `specificRelativeEntropyVar`, `IsMicrocanonicallyRegular`, `th_Limit`, `exists_isMicrocanonicallyRegular`, `th_Limit_thick` | `VariationalLimit.lean` |
| §1.2.3, Lemma 1.4 (`lemma:tuningparameter`) | `existsUnique_canonicalMultiplier`, `lemma_tuningparameter` | `VariationalLimit.lean` |
| §1.2.4 (Maximal eigenvalue) | `maxAdjEigenvalue`, `one_div_mul_maxAdjEigenvalue_eq_graphonOpNormOnSpace`, `spectralGap` | `ConvergenceAndSpectrum.lean` |
| §1.3.1, §2, Theorem 1.5 (`thm:subgraph`) | `thm_subgraph_a`, `thm_subgraph_bee_iff`, `thm_subgraph_b` | `Variational1D.lean`, `ReplicaSymmetry.lean` |
| §1.3.1, §3, Lemma 3.1 (`lemma:convexminorantEE`) | `lemma_convexminorantEE`, `jConvexEnvelope` | `ConvexMinorant.lean`, `ReplicaSymmetry.lean` |
| §3, Lemma 3.2 (`lemma:mono`) | `strictAntiOn_tOne`, `strictMonoOn_tTwo` | `PhaseCurve.lean` |
| §1.3.1, §3, Theorem 1.6 (`thm:phase`) | `kCrit`, `kCrit_unique_min`, `analyticAt_kCrit`, `tendsto_half_rpow_kCrit_div`, `tendsto_kCrit_mul_half_rpow_div`, `thm_phase_a`, `thm_phase` | `CriticalCurve.lean`, `ConvergenceAndSpectrum.lean` |
| §1.3.2, Def. 1.7 (Replica symmetry) | `IsReplicaSymmetric`, `IsUniqueReplicaSymmetric`, `InRSRegion`, `isReplicaSymmetric_of_inRSRegion` | `ReplicaSymmetry.lean` |
| §1.3.2, §4, Theorem 1.8 (`thm:entropy`) | `thm_entropy_exact`, `thm_entropy_asymptotics`, `entropyTaylorCoeff` | `CriticalCurve.lean`, `ReplicaSymmetry.lean` |
| §5, Lemma 5.1 (`lemma:convergencecanonicalminimisers`) | `canonicalMaximizerGraphons`, `limsup_div_sq_log_canonicalMeasure_infDist_lt_zero`, `lemma_convergencecanonicalminimisers` | `ConvergenceAndSpectrum.lean` |
| §5, Corollary 5.2 (`cor:convergencecanonical`) | `cor_convergencecanonical`, `cor_convergencecanonical_probMeasure` | `ConvergenceAndSpectrum.lean` |
| §5, Lemma 5.3 (`lemma:convergencemicrocanonical`) | `microcanonicalMinimizers`, `lemma_convergencemicrocanonical`, `lemma_convergencemicrocanonical_thick` | `ConvergenceAndSpectrum.lean` |
| §1.3.2, §5, Theorem 1.9 (`thm:gap`) | `tendsto_canonical_div_n_maxAdjEigenvalue`, `tendsto_microcanonical_div_n_maxAdjEigenvalue`, `thm_gap_exact`, `thm_gap_asymptotics` | `CriticalCurve.lean`, `ConvergenceAndSpectrum.lean` |
| Errata & Non-Vacuity Witnesses | `erratum1_*`, `erratum2_*`, `erratum3_*`, `erratum4_*`, `intended_domain_witness_K4`, `intended_domain_witness_K6` | `ErrataConstructions.lean`, `ErrataAndWitnesses.lean` |

## Formalization Notes

Source manuscript: Frank den Hollander and Maarten Markering, *Breaking of ensemble equivalence for
dense random graphs under a single constraint*, `arXiv:2107.04351` (`BEE-SC-30092022.tex`, Journal of Applied Probability, 2023, DOI `10.1017/jpr.2022.127`).

The formalization identified four mathematical discrepancies between literal compiled statements in
`BEE-SC-30092022.tex` and what holds unconditionally. Each item below cites the compiled source
location, explains the discrepancy, points to a compiling Lean 4 counterexample on genuine graph
and graphon carriers, and references the sharpened theorem proved in this formalization.

---

### 1. Missing factor of $1/2$ in the second-order entropy Taylor coefficient (Theorem 1.8 & Section 4)

- **Compiled source location**: `BEE-SC-30092022.tex`, Theorem 1.8 (``, lines 582–592) and Section 4 (lines 911–912).
- **Discrepancy**: In the second-order Taylor expansion of $s_\infty(T) = \hat{\theta}(k)(T^* - T) + J_k(T) - J_k(T^*)$ around $T^* \in \{T_1^*(k), T_2^*(k)\}$ (where $J_k'(T^*) = \hat{\theta}(k)$), line 911 writes
  $$s_\infty = [J_k'(T^*) - \hat{\theta}](T - T^*) + J_k''(T^*)(T - T^*)^2 + O((T - T^*)^3),$$
  omitting the $1/2!$ factor in Taylor's theorem. Consequently, the coefficient $C(T^*, k)$ displayed in lines 591 and 912 equals $J_k''(T^*)$, which is twice the true leading coefficient $\tfrac{1}{2} J_k''(T^*)$.
- **Formal counterexample**: On $F = K_4$ ($k = 6 > k_0$, $d = 3 \le k_0$), `entropyTaylorCoeff_eq_half_paper` (`CriticalCurve.lean`) shows $\text{entropyTaylorCoeff}(T^*, k) = \tfrac{1}{2}\,\text{paperEntropyTaylorCoeff}(T^*, k) > 0$, and `erratum1_taylor_coeff_ne` and `erratum1_paper_asymptotic_false` (`ErrataAndWitnesses.lean`) prove that the asymptotic remainder $s_\infty(T) - C_{\text{paper}}(T^*, 6)(T - T^*)^2 = O((T - T^*)^3)$ fails as $T \downarrow T_1^*(6)$ and as $T \uparrow T_2^*(6)$.
- **Repaired statement**: `thm_entropy_asymptotics` (`ReplicaSymmetry.lean`) proves the $O((T - T^*)^3)$ expansion at both $T_1^*(k)$ and $T_2^*(k)$ with the true coefficient `entropyTaylorCoeff T k = jFunDeriv2 k T / 2`.

---

### 2. Replica-symmetry subinterval of the BEE-phase (Section 1.3.2, Theorems 1.8–1.9, Section 4)

- **Compiled source location**: `BEE-SC-30092022.tex`, Section 1.3.2 (line 569), Theorem 1.8 (lines 576–577), Theorem 1.9 (line 605), and Section 4 (line 897).
- **Discrepancy**: Line 569 asserts that for a subgraph $F$ with $k$ edges and maximum degree $d < k$, the replica-symmetric region contains $[(1/2)^k, T_1^*(d)] \cup [T_2^*(d), 1]$, and Theorems 1.8 and 1.9 state their formulas for $T^* \in (T_1^*(k), T_1^*(d)] \cup [T_2^*(d), T_2^*(k))$. Two issues arise:
  1. When $d \le k_0 \approx 4.591$, the coexistence endpoints $T_1^*(d)$ and $T_2^*(d)$ do not exist; in this case $J_d$ is convex on $[(1/2)^d, 1]$ and the entire BEE-phase $(T_1^*(k), T_2^*(k))$ is replica symmetric.
  2. When $k_0 < d < k$, Lubetzky–Zhao's criterion requires $(T^{*\,d/k}, I(T^{*\,1/k}))$—evaluated at $T^{*\,d/k}$ rather than $T^*$—to lie on the convex minorant of $x \mapsto I(x^{1/d})$. The resulting replica-symmetric intervals are $(T_1^*(k), q_1(d)^k] \cup [q_2(d)^k, T_2^*(k))$, where $q_i(d)^k = T_i^*(d)^{k/d}$. Since $q_1(d)^k < T_1^*(d)$ when $d < k$, the interval $(T_1^*(k), T_1^*(d)]$ strictly overshoots the replica-symmetric region (and in line 897 the proof compares $q_1(d)$ directly with $T$ rather than $q_1(d)^k$).
- **Formal counterexample**: On $F = K_8$ ($k = 28$, $d = 7$), `plantedHalfCliqueGraphon` (`ErrataConstructions.lean`) is a symmetric $2 \times 2$ block graphon with $K_8$-density `erratum2Density` satisfying `erratum2Density_mem_paper_rs_interval` ($T \in (T_1^*(28), T_1^*(7))$ with $T_1^*(7) < T_2^*(28)$), yet strictly lower entropy than the constant graphon $T^{1/28}$ (`graphonEntropy_plantedHalfClique_lt_const`). In `ErrataAndWitnesses.lean`, `erratum2_rs_claim_false` refutes replica symmetry and `erratum2_thm_entropy_formula_false` proves that `specificRelativeEntropyVar` is strictly smaller than the formula stated in Theorem 1.8. For the $d \le k_0$ regime, `erratum2_K4_entire_bee_rs` verifies that every $T \in (T_1^*(6), T_2^*(6))$ lies in `InRSRegion` for $K_4$.
- **Repaired statement**: `InRSRegion` (`ReplicaSymmetry.lean`), characterized sharply in both regimes by `inRSRegion_iff_of_le_kZero` and `inRSRegion_iff_of_gt_kZero`, together with `thm_entropy_exact`, `thm_entropy_asymptotics` (`ReplicaSymmetry.lean`), `thm_gap_exact`, and `thm_gap_asymptotics` (`ConvergenceAndSpectrum.lean`).

---

### 3. Uniqueness of $\hat{\theta}(k)$ in Theorem 1.5(b) requires $k > k_0$

- **Compiled source location**: `BEE-SC-30092022.tex`, Theorem 1.5 (``, lines 513 and 519).
- **Discrepancy**: Theorem 1.5(b) states that for $k \in [1, \infty)$ there exists a *unique* $\hat{\theta}(k) \in [0, \infty)$ such that $\theta^*(T^*, k) = \hat{\theta}(k)$ for all $T^*$ in the BEE-phase. When $1 \le k \le k_0$, the BEE-phase is empty (ensemble equivalence holds for all $T^* \in [(1/2)^k, 1)$), so the condition is vacuously satisfied by every $\hat{\theta} \in [0, \infty)$, and uniqueness fails.
- **Formal counterexample**: On $F = K_3$ ($k = 3 \le k_0$), `erratum3_K3_no_bee` and `erratum3_thetaHat_not_unique` (`ErrataAndWitnesses.lean`) prove that ensemble equivalence holds throughout $[(1/2)^3, 1)$ and that the uniqueness claim in Theorem 1.5(b) is false.
- **Repaired statement**: `thm_subgraph_b` (`ReplicaSymmetry.lean`) proves existence and uniqueness of $\hat{\theta}(k) \ge 0$ for all graphs $F$ with $e(F) > k_0$.

---

### 4. Microcanonical volume regularity for exact hard constraints (Theorem 1.3 & Lemma 5.3)

- **Compiled source location**: `BEE-SC-30092022.tex`, Theorem 1.3 (``, lines 422–435) and Lemma 5.3 (``, lines 1037–1065).
- **Discrepancy**: Theorem 1.3 and Lemma 5.3 are stated for an arbitrary graphical sequence $T_n^* \to T_\infty^*$ (with converging canonical multipliers $\theta_n^* \to \theta_\infty^*$) under the exact hard constraint $T(G) = T_n^*$. Without an additional volume-regularity hypothesis on the exact fibers $\{G \in \mathcal{G}_n : t(F, G) = T_n^*\}$ (or a $\delta_n$-thickening $|t(F, G) - T_n^*| \le \delta_n$), arithmetic divisibility constraints on exact homomorphism counts can force the microcanonical fiber onto a negligible subset of graphs whose limiting graphons are bounded away from the unconstrained entropy minimizers in $\widetilde{\mathcal{W}}^*$.
- **Formal counterexample**: On $F = K_2 \oplus_g K_3$ ($k = 4$, $d = 2$) at $T_\infty^* = 32/243 \in ((1/2)^4, 1)$, `ErrataConstructions.lean` constructs an explicit graphical sequence `erratum4Seq n → 32/243` (`erratum4Seq_graphical`, `tendsto_erratum4Seq`) realized by `primeCountGraph n` with prime edge count $p_n \sim \frac{2}{9} n^2$ and prime triangle count $q_n \sim \frac{4}{81} n^3$. By unique prime factorization (`erratum4_prime_rigidity`), every graph in the exact microcanonical fiber has exact counts $(p_n, q_n)$, which forces every subsequential graphon limit to be $\{0,1\}$-valued (`erratum4_graphon_entropy_zero`), driving $n^{-2} \log |\mathcal{M}_n| \to 0$ (`tendsto_erratum4_microcanonical_log_card`) and keeping every microcanonical graph uniformly bounded away in cut distance from the unique constant minimizer $(32/243)^{1/4}$ (`erratum4_microcanonical_bounded_away`). In `ErrataAndWitnesses.lean`, `tendsto_erratum4Theta` constructs the converging canonical multipliers $\theta_n^* \to \theta_\infty^*$, `erratum4_variational_zero` verifies that the variational formula yields $s_\infty = 0$, `erratum4_relativeEntropy_tendsto_pos` proves that $n^{-2} S_n(\mathrm{P}_{\mathrm{mic}} \mid \mathrm{P}_{\mathrm{can}}) \to -J_4(32/243) > 0 \ne 0$ (refuting literal Theorem 1.3), and `erratum4_lemma5_3_false` proves that the microcanonical probability of staying bounded away from the unique minimizer equals $1$ eventually (refuting literal Lemma 5.3).
- **Repaired statements**:
  - `th_Limit` (`VariationalLimit.lean`) and `lemma_convergencemicrocanonical` (`ConvergenceAndSpectrum.lean`) establish Theorem 1.3 and Lemma 5.3 under `IsMicrocanonicallyRegular F T T₀`, and `exists_isMicrocanonicallyRegular` (`VariationalLimit.lean`) proves that such regular graphical sequences exist for every $F$ with $e(F) \ge 1$ and every $T_0 \in [0, 1]$.
  - `th_Limit_thick` (`VariationalLimit.lean`) and `lemma_convergencemicrocanonical_thick` (`ConvergenceAndSpectrum.lean`) establish the corresponding unconditional limits for $\delta$-thickened microcanonical ensembles $|t(F, G) - T_0| \le \delta$ as $n \to \infty$ followed by $\delta \downarrow 0$.
