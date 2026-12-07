# On the Hardness of PAC-learning Stabilizer States with Noise (`arXiv:2102.05174`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aravind Gollakota and Daniel Liang, *"On the Hardness of PAC-learning Stabilizer States with Noise"* (`arXiv:2102.05174`, manuscript dated January 31, 2022; DOI `10.22331/q-2022-02-02-640`). Every compiled definition, lemma, proposition, theorem, and corollary in Sections 2–6 is formalized in `Papers/arxiv_2102_05174/` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including public counterexamples and sharp repairs for three literal quantitative discrepancies identified during formalization (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *On the Hardness of PAC-learning Stabilizer States with Noise*
- **Author(s)**: Aravind Gollakota, Daniel Liang
- **Copyright**: Copyright © 2021–2022 Aravind Gollakota, Daniel Liang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.05174 (`arXiv:2102.05174`, manuscript dated January 31, 2022); DOI: https://doi.org/10.22331/q-2022-02-02-640
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Package Structure

All declarations live inside `namespace Papers.arxiv_2102_05174` and are exported through [Papers/arxiv_2102_05174.lean](Papers/arxiv_2102_05174/). The formalization builds directly on canonical upstream carriers from `Mathlib`, `TauCeti` (Pauli matrices, `SU(2) → SO(3)` adjoint representation, Haar measure on `U(2)`, uniform measure on `S²`), `Cslib` (`Cslib.BitString`, `Cslib.Quantum`, `Cslib.MachineLearning.StatisticalQuery`), and `CslibFrontier` (`IsDensityMatrix`, `POVM`, `pauliString`, `traceDistance`, `OracleComp.IsQueryBounded`, `DifferentiallyPrivate`, `HammingAdjacent`, `discreteLaplace`, Hoeffding concentration, and Kearns's parity SQ lower bound).

| Module | Scope |
| :--- | :--- |
| `Papers.arxiv_2102_05174.Defs` | `QuantumState`, `TwoOutcomePOVM`, `quantumPConcept`, p-concept PAC/SQ learning (`PMF` and `Measure`), average correlation `avgCorr`, and statistical dimension `sda`. |
| `Papers.arxiv_2102_05174.SQLowerBounds` | Lemma 2.5, sharp repaired Theorem 2.4 + literal counterexample, and Kearns's parity SQ lower bound (Theorem 2.6). |
| `Papers.arxiv_2102_05174.NoiseTolerance` | Classification noise (Theorem 3.1), repaired malicious noise + `[0, 1]`-query theorem + literal counterexample (Theorem 3.2), depolarizing noise (Definition 3.3, Theorem 3.4), Kraus channels, diamond norm & bounded-noise tolerance (Theorem 3.5), and distribution-free adjoint pullback (Section 3.4). |
| `Papers.arxiv_2102_05174.Stabilizer` | Signed `n`-qubit Pauli operators, `StabilizerGroup` (Definition 4.1), Proposition 4.2, Lemma 4.3, Lemma 4.4 (+ tightness), and Proposition 4.8. |
| `Papers.arxiv_2102_05174.StabilizerCount` | Symplectic phase space over `ZMod 2`, Aaronson–Gottesman exact stabilizer count (Proposition 4.5), `SDA` of stabilizer states (Theorem 4.6), and `2^{Ω(n²)}` SQ lower bound under uniform Pauli measurements (Corollary 4.7). |
| `Papers.arxiv_2102_05174.ParityReduction` | Parity measurements (Definition 4.9), computational basis states as stabilizer states, SQ and classification-noise PAC equivalence with parities (Proposition 4.10), `Ω(2^n)` SQ lower bound (Corollary 4.11), and LPN hardness (Corollary 4.12). |
| `Papers.arxiv_2102_05174.BlochSphere` | Single-qubit Bloch sphere (`SingleQubitState`, `blochVec`, `ofBlochVec`), trace distance (Definition 5.2, Proposition 5.3), Haar-random `U(2)` measurements pushed forward to uniform `S²`, sphere moments, and Lemma 5.1. |
| `Papers.arxiv_2102_05174.ProductStates` | Multi-qubit `productState` and `reducedState`, single-qubit Haar distribution `D`, Lemma 5.4 (product and general reduced states), sharp repaired Theorem 5.5 (`3n`-query learner + literal counterexample), and `n`-query computational-basis learner. |
| `Papers.arxiv_2102_05174.DifferentialPrivacy` | `α`-DP learners (Definition 6.1), disjoint-block discrete-Laplace SQ-to-DP-PAC reduction (Theorem 6.2, Boolean/p-concept/quantum), copy-level quantum DP (Theorem 6.3), Aaronson–Rothblum measurement DP & `SingleQubitNeighbor` (Definition 6.4), and non-vacuity witnesses. |

## Theorem & Definition Map

Every formalizable definition, lemma, proposition, theorem, and corollary in `main.tex` maps 1:1 to public declarations in `namespace Papers.arxiv_2102_05174`:

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2102_05174.*`) | Notes |
| :--- | :--- | :--- |
| Theorem 1.1 (`main.tex:97–100`) | `StabilizerGroup.stabilizer_uniformPauli_sq_lower_bound`, `StabilizerGroup.maximally_mixed_error_eq` | Intro summary of Corollary 4.7 & Proposition 4.8 (see Formalization Notes on intro typo). |
| Theorem 1.2 (`main.tex:102–104`) | `stabilizer_parityPOVM_sq_lower_bound`, `stabilizer_parityPOVM_sq_lower_bound_one_third` | Intro summary of Corollary 4.11. |
| Theorem 1.3 (`main.tex:106–108`) | `stabilizer_lpn_reduction` | Intro summary of Corollary 4.12. |
| Definition 2.1 (`main.tex:146–154`) | `QuantumState`, `TwoOutcomePOVM`, `quantumPConcept`, `QuantumPACLearns` | PAC-learnability of quantum states. |
| Definition 2.2 (`main.tex:156–160`) | `SQAlgorithm`, `PConceptSQLearns`, `QuantumSQLearns`, `MeasureQuantumSQLearns` | SQ-learnability (both discrete `PMF` and general `Measure`). |
| Definition 2.3 (`main.tex:165–168`) | `avgCorr`, `sda` | Average correlation and `SDA_D(C, γ)`. |
| Theorem 2.4 (`thm:sq_lower_bound`, `main.tex:170–172`) | `sq_lower_bound`, `sq_lower_bound_of_le_div_three`, `sqLowerBound_literal_counterexample` | Repaired sharp statement + public counterexample (see Formalization Notes). |
| Lemma 2.5 (`lemma:sda`, `main.tex:178–180`) | `sda_ge_nat_of_pairwise_corr`, `sda_ge_of_pairwise_corr` | `SDA` lower bound from pairwise correlations. |
| Theorem 2.6 (`thm:kearns_parity`, `main.tex:188–190`) | `kearns_parity_sq_lower_bound`, `kearns_parity_sq_lower_bound_one_third` | Direct recall of `CslibFrontier` parity SQ lower bound. |
| Theorem 3.1 (`main.tex:202–204`) | `classificationNoise_sq_simulation`, `classificationNoise_sample_simulation` | Classification noise tolerance `τ(1 - 2η)` (SQ and sample versions). |
| Theorem 3.2 (`main.tex:206–208`) | `maliciousNoise_sq_simulation`, `maliciousNoise_sample_simulation`, `maliciousNoise_unitInterval_sq_simulation`, `maliciousNoise_literal_counterexample` | Repaired `τ - 2η` for `[-1, 1]` queries, `τ - η` for `[0, 1]` queries + counterexample (see Formalization Notes). |
| Definition 3.3 (`main.tex:215–217`) | `depolarizingChannel`, `depolarizingState` | Global depolarizing channel `Λ_η(ρ) = (1 - η) ρ + η (I / 2^n)`. |
| Theorem 3.4 (`main.tex:219–221`) | `depolarizingNoise_sq_simulation`, `depolarizingNoise_measure_sq_simulation` | Exact `q` queries of tolerance `τ(1 - η)`. |
| Theorem 3.5 (`main.tex:236–238`) | `KrausChannel`, `diamondNorm`, `abs_densityProb_sub_apply_le_of_diamondNorm`, `boundedNoiseChannel_sq_simulation_of_trace_bound`, `boundedNoiseChannel_sq_simulation` | Diamond-norm bounded CPTP channels with tolerance `τ - 2η` (`τ > 2η`). |
| Section 3.4 (`main.tex:250–255`) | `KrausChannel.adjoint`, `KrausChannel.adjointPOVM`, `KrausChannel.densityProb_apply_eq_adjointPOVM`, `distributionFree_generalNoise_sq_simulation` | Known CPTP channel offloaded to adjoint POVM distribution. |
| Definition 4.1 (`main.tex:264–268`) | `SignedPauli`, `StabilizerGroup`, `StabilizerGroup.projector`, `StabilizerGroup.toState`, `StabilizerGroup.exists_unitVec_projector` | Stabilizer groups and pure rank-1 stabilizer states. |
| Proposition 4.2 (`prop:stabilizer_intersection`, `main.tex:270–272`) | `StabilizerGroup.stabilizer_intersection_card_le` | `|S ∩ S'| ≤ 2^{n-1}` for distinct stabilizer groups. |
| Lemma 4.3 (`lemma:pauli_measure_trace`, `main.tex:283–285`) | `StabilizerGroup.pauli_measure_trace_eq` | `Tr(E_P ρ) ∈ {0, 1/2, 1}` characterizing `±P ∈ S`. |
| Lemma 4.4 (`lemma:stabilizer_correlations`, `main.tex:296–298`) | `StabilizerGroup.stabilizer_self_corr`, `StabilizerGroup.stabilizer_abs_corr_le`, `StabilizerGroup.stabilizer_corr_tight` | Self-correlation `1 / 2^n`, off-diagonal bound `≤ 1 / 2^{n+1}`, and tightness witness. |
| Proposition 4.5 (`prop:num_stabilizer`, `main.tex:323–325`) | `StabilizerGroup.card_lagrangianSubspace_eq`, `StabilizerGroup.card_stabilizerGroup_eq`, `StabilizerGroup.card_stabilizerGroup_bounds` | Exact Aaronson–Gottesman count `2^n ∏_{k=1}^n (2^k + 1)` and `2^{Θ(n²)}` bounds. |
| Theorem 4.6 (`main.tex:327–336`) | `StabilizerGroup.stabilizer_sda_eq`, `StabilizerGroup.stabilizer_sda_five_eighths` | `SDA_D(C, 1/2^n) = |Stab_n|` and `SDA_D(C, (5/8)/2^n) ≥ |Stab_n|/4`. |
| Corollary 4.7 (`cor:stab-maxmixed-sq`, `main.tex:338–340`) | `StabilizerGroup.stabilizer_uniformPauli_sq_lower_bound` | `2^{Ω(n²)}` SQ lower bound for `τ ≥ √(5/8)·2^{-n/2}`, `ε ≤ (1/4)·2^{-n}`. |
| Proposition 4.8 (`prop:maximally_mixed_error`, `main.tex:347–350`) | `StabilizerGroup.maximally_mixed_error_eq` | `‖f_ρ‖_D² = ‖f_ρ - f_{I/2^n}‖_D² + 1 / 4^n`. |
| Definition 4.9 (`main.tex:366–368`) | `parityPauli`, `parityPOVM`, `pauliZPow_eq_sum_pureState` | Parity measurements `E_x = (I + Z^x) / 2`. |
| Proposition 4.10 (`prop:parity_hardness`, `main.tex:370–372`) | `basisState_mem_stabilizerStates`, `quantumPConcept_basisState_parityPOVM`, `basisSQ_to_paritySQ`, `paritySQ_to_basisSQ`, `basisPAC_to_parityPAC`, `parityPAC_to_basisPAC` | Full SQ and classification-noise PAC equivalence between computational basis states under parity measurements and learning parities. |
| Corollary 4.11 (`cor:stab-sq-lower`, `main.tex:383–385`) | `stabilizer_parityPOVM_sq_lower_bound`, `stabilizer_parityPOVM_sq_lower_bound_one_third` | `Ω(2^n)` SQ lower bound for stabilizer states under uniform parity measurements at constant error `ε = 1/3`. |
| Corollary 4.12 (`cor:stab-lpn`, `main.tex:390–392`) | `stabilizer_lpn_reduction` | PAC-learning stabilizer states with classification noise rate `η` reduces from LPN at rate `η`. |
| Lemma 5.1 (`lemma:haar_random_single`, `main.tex:407–409`) | `haar_random_single_expect`, `haar_random_single_pureState_expect` | Exact Haar-random single-qubit sign-weighted trace expectation `(1/4) Tr(P_p ρ)`. |
| Definition 5.2 (`main.tex:458–460`) | `traceDistance_eq_half_sum_abs_eigenvalues` | Trace distance `‖ρ - σ‖_tr = (1/2) ∑ |λ_i(ρ - σ)|` via `Cslib.Quantum.traceDistance`. |
| Proposition 5.3 (`prop:trace`, `main.tex:466–468`) | `traceDistance_singleQubit_eq_half_norm_blochVec` | Single-qubit trace distance equals `(1/2) ‖r - s‖₂`. |
| Lemma 5.4 (`lemma:error_product_state`, `main.tex:471–473`) & Remark (`main.tex:403`) | `sqLoss_productState_eq`, `sqLoss_reducedState_eq` | Squared loss `(4 / (3n)) ∑_i ‖ρ_i - σ_i‖_tr²` for product states and general reduced states. |
| Theorem 5.5 (`main.tex:508–510`) & Remark (`main.tex:537`) | `productStateSQLearner`, `productState_sq_learns`, `productState_sq_learns_four_mul`, `productState_sq_literal_counterexample`, `compBasisSQLearner`, `compBasis_sq_learns` | Repaired `3n`-query learner at `τ = √ε / (2n)`, `4ε` bound at `√ε / n`, literal counterexample, and `n`-query exact computational-basis learner (see Formalization Notes). |
| Definition 6.1 (`main.tex:543–545`) | `IsAlphaDPLearner`, `isAlphaDPLearner_iff_pointwise` | Pure `(α, 0)`-differential privacy for PAC learners over `HammingAdjacent`. |
| Theorem 6.2 (`thm:sq_dp`, `main.tex:549–551, 555`) | `dpSimulateSQ`, `dpSimulateSQ_isAlphaDPLearner`, `dpSimulateSQ_accuracy`, `dpSampleComplexity_le`, `sq_implies_dp_pac`, `pconcept_sq_implies_dp_pac`, `quantum_sq_implies_dp_pac` | Disjoint-block discrete-Laplace SQ-to-DP-PAC reduction with explicit `O(q log(q/δ) (1/(ατ) + 1/τ²))` sample complexity. |
| Theorem 6.3 (`main.tex:559–561`) | `copyMeasurementPMF`, `copyLiftLearner`, `copyLiftLearner_isAlphaDP`, `quantum_sq_implies_copy_dp_pac` | Copy-level `α`-DP quantum PAC learning from quantum SQ algorithms. |
| Definition 6.4 (`main.tex:565–567`) & Remark (`main.tex:563`) | `embedQubitChannel`, `SingleQubitNeighbor`, `replaceSingleQubitChannel`, `productState_singleQubitNeighbor`, `IsAlphaDPQuantumMeasurement`, `isAlphaDPQuantumMeasurement_iff_pointwise` | Aaronson–Rothblum quantum differential privacy for measurements and single-qubit product-state neighbors. |

## Formalization Notes

During formalization of `arXiv:2102.05174`, three literal quantitative statements in the source text required minor sharp adjustments (all repairable without affecting any downstream results). Each discrepancy is accompanied by a compiling public counterexample theorem proved unconditionally under standard Lean axioms together with the sharp repaired theorem:

1. **Theorem 2.4 (`thm:sq_lower_bound`, `main.tex:170–172`, `arXiv:2102.05174`) — norm vs. squared norm:**
   The source states $\lVert c \rVert_D \ge \beta$ and $\varepsilon^2 \le \beta / 3$ (while citing Goel et al. 2020, Cor. 4.6, where the lower bound is on the squared $L^2$ norm $\lVert c \rVert_D^2 \ge \beta$ and the squared-loss threshold is linear in $\beta$). Under the literal hypotheses $\lVert c \rVert_D \ge \beta$, $\tau \le \varepsilon$, $\varepsilon^2 \le \beta / 3$, a $0$-query learner outputting the constant-zero hypothesis achieves squared loss $\lVert c \rVert_D^2 \le \varepsilon$ on a scaled 6-bit parity family whose statistical dimension satisfies $\operatorname{SDA}_D(\mathcal{C}, \tau^2) \ge 4$.
   - Public counterexample: `Papers.arxiv_2102_05174.sqLowerBound_literal_counterexample`.
   - Sharp repairs: `Papers.arxiv_2102_05174.sq_lower_bound` (under $\lVert c \rVert_D^2 \ge \beta$ and $\varepsilon + \tau^2 < \beta$) and `Papers.arxiv_2102_05174.sq_lower_bound_of_le_div_three` (under $\lVert c \rVert_D^2 \ge \beta$, $\tau^2 \le \beta / 3$, and $\varepsilon \le \beta / 3$), matching all downstream applications in Section 4.
   - *Introductory summary note (`main.tex:98`):* Informal Theorem 1.1 in the introduction writes tolerance $2^{-O(n^2)}$, whereas the formal proof in Theorem 4.6 and Corollary 4.7 (`cor:stab-maxmixed-sq`, `main.tex:339`) establishes tolerance $\tau \ge \sqrt{5/8} \cdot 2^{-n/2} = 2^{-\Omega(n)}$ with $2^{\Omega(n^2)}$ queries.

2. **Theorem 3.2 (`main.tex:206–208`, `arXiv:2102.05174`) — factor of $2$ in malicious-noise tolerance for $[-1, 1]$-valued queries:**
   Under the paper's Definition 2.2, statistical queries take values in $[-1, 1]$ (width $2$). Consequently, replacing an $\eta$-fraction of examples with an adversarial distribution $Q$ can shift $\mathbb{E}[\varphi]$ by up to $2\eta$ rather than $\eta$, so tolerance $\tau - \eta$ under $\eta < \tau$ does not suffice for $[-1, 1]$-valued queries (the $\tau - \eta$ expression comes from Aslam–Decatur 1998, where queries take values in $[0, 1]$).
   - Public counterexample: `Papers.arxiv_2102_05174.maliciousNoise_literal_counterexample` (exhibiting two concepts at squared distance $2/100$ whose malicious mixtures at rate $\eta = 1/101 < \tau = 1/100$ are identically distributed, preventing any learner from succeeding).
   - Sharp repairs: `Papers.arxiv_2102_05174.maliciousNoise_sq_simulation` and `Papers.arxiv_2102_05174.maliciousNoise_sample_simulation` (tolerance $\tau - 2\eta$ under $2\eta < \tau$ for $[-1, 1]$-valued queries), alongside `Papers.arxiv_2102_05174.maliciousNoise_unitInterval_sq_simulation` (tolerance $\tau - \eta$ under $\eta < \tau$ when $\varphi$ takes values in $[0, 1]$).

3. **Theorem 5.5 (`main.tex:508–535`, `arXiv:2102.05174`) — factor of $2$ in Bloch-coordinate scaling and tolerance:**
   In the proof of Theorem 5.5 (`main.tex:524`), the Bloch coordinate is written as $x_i = \frac{1}{2}\operatorname{Tr}(P_1 \rho_i)$ instead of $\operatorname{Tr}(P_1 \rho_i)$, omitting a factor of $2$ when recovering the Bloch vector from $\mathbb{E}[\varphi_{i,j}] = \frac{1}{2n}\operatorname{Tr}(P_j \rho_i) = \frac{x_{i,j}}{2n}$. As a result, estimating $\mathbb{E}[\varphi_{i,j}]$ to tolerance $\tau$ yields Bloch-coordinate error $2n\tau$ and squared loss at most $(2n\tau)^2$, and the literal tolerance $\tau = \sqrt{\varepsilon}/n$ does not suffice for *any* measurable-query SQ algorithm to guarantee squared loss $\le \varepsilon$.
   - Public counterexample: `Papers.arxiv_2102_05174.productState_sq_literal_counterexample` ($n = 1$, $\varepsilon = 1/16$, $\tau = \sqrt{\varepsilon}/n = 1/4$: the states $\rho_\pm = (I \pm \frac{1}{2}Z)/2$ both lie within query expectation distance $1/4$ of $I/2$ for every measurable query, while any hypothesis incurs squared loss $\ge 1/12 > 1/16$ on at least one of them).
   - Sharp repairs: `Papers.arxiv_2102_05174.productState_sq_learns` ($3n$ queries at tolerance $\tau = \sqrt{\varepsilon}/(2n)$ achieve squared loss $\le \varepsilon$) and `Papers.arxiv_2102_05174.productState_sq_learns_four_mul` (at the paper's literal tolerance $\tau = \sqrt{\varepsilon}/n$, the same $3n$-query learner achieves squared loss $\le 4\varepsilon$).

4. **Sign convention in Section 4.3 (`main.tex:101, 378`):**
   For the parity measurement $E_x = (I + Z^x)/2$ and computational basis state $|y\rangle\langle y|$, $\operatorname{Tr}(E_x |y\rangle\langle y|) = (1 + (-1)^{x \cdot y})/2 = 1 - (x \cdot y \bmod 2)$ (`quantumPConcept_basisState_parityPOVM`), so the Boolean measurement outcome (`false` for $+1$, `true` for $-1$) equals $x \cdot y \bmod 2$ (`measureDensity_basisState_parityPOVM`) and the conditional mean is $f_{|y\rangle\langle y|}(E_x) = (-1)^{x \cdot y}$. Proposition 4.10, Corollary 4.11, and Corollary 4.12 therefore hold verbatim without modification.

## Verification

Build and verify the full package with:

```bash
lake build
lake exe module-system Papers.arxiv_2102_05174
lake exe axioms --module Papers.arxiv_2102_05174
lake exe runLinter --no-build
```
