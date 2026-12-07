# Computation in a General Physical Setting (`arXiv:2108.11454`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package is a complete, `sorry`-free Lean 4 formalization of Ciarán M. Gilligan-Lee, *"Computation in a general physical setting"* (`arXiv:2108.11454`, DOI `10.1088/1751-8121/ac2007`), covering every definition, example, equation, theorem, and conjecture in `main.tex` under `namespace Papers.arxiv_2108_11454`.

## Source & Attribution

- **Title**: *Computation in a general physical setting*
- **Author(s)**: Ciarán M. Gilligan-Lee
- **Copyright**: Copyright © 2021 Ciarán M. Gilligan-Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.11454 (`arXiv:2108.11454v1`); DOI: https://doi.org/10.1088/1751-8121/ac2007
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
|---|---|
| `Papers/arxiv_2108_11454.lean` | Public umbrella re-exporting all 14 submodules |
| `Papers/arxiv_2108_11454/GPT.lean` | `ClosedCircuit`, `GPT`, `FreeGPT`, Definitions 1–4, Eq. (3.1) scaling, Euclidean `2`-norm bound |
| `Papers/arxiv_2108_11454/RealQuantum.lean` | Rebit transformations `T₁`, `T₂`, Bell states, Eq. (2.1), `EvenJWord` basis, `realQuantumGPT` |
| `Papers/arxiv_2108_11454/RealQuantumTomography.lean` | Causality, failure of `1`-local state & transformation tomography, and `2`-local tomography of `realQuantumGPT` |
| `Papers/arxiv_2108_11454/Oracles.lean` | Slit/coherence projectors, qutrit example, Sorkin's `k = 2` theorem, Eq. (3.2), Section 3.2 New Theorem (`PARITY` & `SEARCH` bounds), sharpness witness |
| `Papers/arxiv_2108_11454/BGP.lean` | `PolyTimeComputableReal`, `GateSet`, `UniformCircuitFamily`, Definition 5 (`BGP`), Feynman path-sum & cubic amplification into `AWPP` |
| `Papers/arxiv_2108_11454/BGPPathSum.lean` | General path-sum `AWPP` lifting theorem, `NLocalTomographicGPT`, Section 3.1 New Theorem (`BGP ⊆ AWPP ⊆ PP ⊆ PSPACE`) |
| `Papers/arxiv_2108_11454/BGPBounds.lean` | `TomographicallyLocalGPT`, `toNLocalTomographicGPT`, Theorem 6 (`BGP ⊆ AWPP ⊆ PP ⊆ PSPACE`) |
| `Papers/arxiv_2108_11454/AffineTM.lean` | `AffTM`, `AffTMClass`, `AffTMClassRational`, affine weight sum `= 1`, Euclidean norm bound, forward Theorem 7 (`AffTM ⊆ AWPP`) |
| `Papers/arxiv_2108_11454/AffineTMChar.lean` | Reverse Theorem 7 (`AWPP ⊆ AffTMClassRational`), `afftm_eq_awpp`, `afftm_rational_eq_awpp`, negative-weight witness `headTrueAffTM` |
| `Papers/arxiv_2108_11454/NonFreeTheory.lean` | `affineCircuitGPT`, `affineCircuitTheory : TomographicallyLocalGPT`, causality, non-freeness, 11-gate rational `affineGateSet` |
| `Papers/arxiv_2108_11454/NonFreeTheorySteps.lean` | Layer width validation, `RepresentsState` invariant, single-layer propagation lemmas for all 11 affine gates |
| `Papers/arxiv_2108_11454/NonFreeTheoryRouting.lean` | Polynomial-time wire-routing `swapTwo` and reversible gate compiler `compileGateCodes` over `affineGateSet` |
| `Papers/arxiv_2108_11454/NonFreeTheoryPrep.lean` | `combinedVerifier`, state-preparation & discard layer propagation, `prepState` weight-cancellation identities |
| `Papers/arxiv_2108_11454/NonFreeTheorySim.lean` | `awpp_subset_bgp_affineCircuitTheory`, Theorem 8 (`exists_nonFree_tomographicLocal_causal_bgp_eq_awpp`), `freeNLocalTomographyConjecture`, `bqp_subset_awpp_ref` |

## Upstream Declarations Used

This formalization directly builds on upstream `Cslib`, `CslibFrontier`, and `Mathlib` carriers and theorems:

- **Complexity classes & inclusions**: `Cslib.Complexity.AWPP`, `Cslib.Complexity.BQP`, `Cslib.Complexity.PP`, `Cslib.Complexity.PSPACE`, `Cslib.Complexity.SharpP`, `Cslib.Complexity.GapP`, `Cslib.Complexity.BQP_subset_AWPP`, `Cslib.Complexity.AWPP_subset_PP`, `Cslib.Complexity.PP_subset_PSPACE`.
- **Uniform circuits & reversible compilation**: `Cslib.Complexity.CircuitValue.exists_uniformCircuits`, `Cslib.Quantum.Reversible.toReversibleCircuit`, `Cslib.Quantum.Classical`, `Cslib.Quantum.Uniform`, `Cslib.Circuits.Circuit`.
- **Multi-tape polynomial-time & counting Turing machines**: `Turing.MultiTapeTM.ComputableInPolyTime`, `Turing.MultiTapeTM.CountingTM`, `Turing.MultiTapeTM.Cfg`, binary/unary/list/integer encodings (`encBits`, `encNat`, `encUnary`, `encIntBin`, `encList`, `encPair`).
- **Boolean analysis & query complexity**: `Cslib.BitString`, `Cslib.BitString.lowDegree`, `Cslib.BitString.fourierCoeff`, `Cslib.parity`, `Cslib.threshold`, `Cslib.QueryComplexity.one_sub_two_mul_mul_blockSensitivity_le_of_mem_lowDegree`, `Cslib.QueryComplexity.blockSensitivity_threshold_one_right`.
- **Matrix & linear algebra**: `Matrix.PosSemidef`, trace nonnegativity from `CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace`, `Matrix.mulVec`, `Matrix.kroneckerMap`.

## Statement-by-Statement Coverage

Every numbered and unnumbered definition, example, equation, theorem, and conjecture in `main.tex` maps 1:1 to a public declaration in `namespace Papers.arxiv_2108_11454`:

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2108_11454.*`) | Module | Status |
|---|---|---|---|
| GPT framework & closed circuits (`70–86`) | `ClosedCircuit`, `GPT`, `GPT.allowed_prob_le_one` | `GPT.lean` | Proved |
| **Definition 1** — Causality (`88–90`) | `GPT.IsDeterministicEffect`, `GPT.IsCausal` | `GPT.lean` | Defined |
| **Definition 2** — Tomographic locality for states (`92–94`) | `GPT.SatisfiesStateTomographicLocality` | `GPT.lean` | Defined |
| **Definition 3** — Tomographic locality for transformations (`96–98`) | `GPT.SatisfiesTransfTomographicLocality` | `GPT.lean` | Defined |
| **Definition 4** — $n$-local tomography for states (`104–106`) | `GPT.SatisfiesNLocalTomography`, `.mono`, `satisfiesNLocalTomography_one_of_stateTomographicLocality` | `GPT.lean` | Proved |
| Rebit example: $T_1, T_2$, Bell states & **Eq. (2.1)** `\label{global}` (`109–134`) | `rebitT1`, `rebitT2`, `rebitT1_rebitMatrix_eq_rebitT2`, `rebitT1TensorId_bellPhiPlus`, `rebitT2TensorId_bellPhiPlus`, `rebit_global_diff_eq`, `rebit_global_diff_trace_local_eq_zero` | `RealQuantum.lean` | Proved |
| Real quantum theory: causality, non-1-locality & 2-local tomography (`109–140`) | `realQuantumGPT`, `realQuantumGPT_isCausal`, `realQuantumGPT_not_stateTomographicLocal`, `realQuantumGPT_not_transfTomographicLocal`, `realQuantumGPT_satisfiesTwoLocalTomography` | `RealQuantum.lean`, `RealQuantumTomography.lean` | Proved |
| Referenced quantum bound `BQP ⊆ AWPP` (`143, 284`) | `bqp_subset_awpp_ref` | `NonFreeTheorySim.lean` | Proved |
| Uniform GPT circuit families (`147–161`) | `PolyTimeComputableReal`, `GateSet`, `UniformCircuitFamily` | `BGP.lean` | Defined |
| **Definition 5** — Class `BGP` `\label{BGP}` (`166–171`) | `BGP`, `mem_BGP` | `BGP.lean` | Defined |
| **Theorem 6** — `BGP ⊆ AWPP ⊆ PP ⊆ PSPACE` for tomographically local GPTs `\label{bgp in awpp}` (`175–177`) | `TomographicallyLocalGPT`, `bgp_subset_awpp_of_tomographicLocality`, `bgp_subset_pp_of_tomographicLocality`, `bgp_subset_pspace_of_tomographicLocality` | `BGPBounds.lean` | Proved |
| **Eq. (3.1)** — $n$-local measurement scaling `\label{increasing measurement statistics}` (`191–193`) | `factorial_mul_nLocal_measurement_count_le`, `nLocal_measurement_count_le` | `GPT.lean` | Proved |
| **New Theorem (Sec. 3.1)** — `BGP ⊆ AWPP ⊆ PP ⊆ PSPACE` for $n$-local tomography (`197–199`) | `NLocalTomographicGPT`, `bgp_subset_awpp_of_nLocalTomography`, `bgp_subset_pp_of_nLocalTomography`, `bgp_subset_pspace_of_nLocalTomography` | `BGPPathSum.lean` | Proved |
| Multi-slit projectors, coherence projectors $\omega_I$ & qutrit example (`221–228`) | `SlitProjectorSystem`, `coherenceProj`, `sum_coherenceProj_powerset`, `coherenceProj_comp_coherenceProj`, `qutrit_proj_01`, `qutrit_coherence_01` | `Oracles.lean` | Proved |
| Sorkin's theorem: quantum theory has order $k = 2$ (`219`) | `quantumSlitSystem`, `quantumSlitSystem_hasMaxInterferenceOrder_two` | `Oracles.lean` | Proved |
| **Eq. (3.2)** — Rank-$k$ coherence decomposition `\label{coherence decomposition}` (`231–233`) | `HasMaxInterferenceOrder`, `hasMaxInterferenceOrder_iff` | `Oracles.lean` | Proved |
| **New Theorem (Sec. 3.2)** — `PARITY` (`⌈N / k⌉`) and `SEARCH` (`Ω(√(N / k))`) lower bounds (`238–240`) | `acceptProb_mem_lowDegree`, `parity_boundedError_query_lower_bound`, `parity_query_lower_bound`, `search_query_lower_bound_poly`, `search_query_lower_bound_hybrid`, `rankK_parity_upper_bound` | `Oracles.lean` | Proved |
| Affine Turing machines & affine weight normalization (`247–254`) | `AffTM`, `sum_affineWeightAt_eq_one`, `IsEfficient`, `IsProper`, `DecidesWithBoundedError`, `AffTMClass`, `AffTMClassRational` | `AffineTM.lean` | Proved |
| **Theorem 7** — `AffTM = AWPP` `\label{afftm equal to awpp}` (`255–257`) | `afftm_subset_awpp`, `awpp_subset_afftm_rational`, `afftm_eq_awpp`, `afftm_rational_eq_awpp`, `headTrueAffTM_witness` | `AffineTM.lean`, `AffineTMChar.lean` | Proved |
| Euclidean `2`-norm bound on probability / affine vectors (`264`, Fn. 15) | `euclideanNorm_sq_le_one_of_probVec`, `euclideanNorm_le_one_of_probVec`, `euclideanNorm_sq_le_one_of_nonneg` | `GPT.lean`, `AffineTM.lean` | Proved |
| Free vs. non-free GPTs (`272`) | `FreeGPT`, `affineCircuitGPT`, `affineCircuitTheory`, `affineCircuitTheory_nonFree` | `GPT.lean`, `NonFreeTheory.lean` | Proved |
| **Theorem 8** — Non-free causal tomographically local GPT with `BGP = AWPP` `\label{non-free equal to awpp}` (`277–279`) | `affineCircuitTheory_isCausal`, `awpp_subset_bgp_affineCircuitTheory`, `bgp_affineCircuitTheory_eq_awpp`, `exists_nonFree_tomographicLocal_causal_bgp_eq_awpp` | `NonFreeTheory.lean`, `NonFreeTheorySim.lean` | Proved |
| **New Conjecture** — Quantum simulation of free $n$-locally tomographic GPTs (`285–287`) | `freeNLocalTomographyConjecture` (`Prop` definition, not an axiom) | `NonFreeTheorySim.lean` | Stated |

## Verification

Verified with `lake` on `Papers.arxiv_2108_11454`:
- `lake build`
- `lake exe module-system Papers.arxiv_2108_11454`
- `lake exe axioms --module Papers.arxiv_2108_11454`
- `lake exe runLinter --no-build`
