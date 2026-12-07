# Thresholding Greedy Pursuit for Sparse Recovery Problems (`arXiv:2103.11893v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Omitted sample-complexity and threshold hypotheses in Theorem 1.2 (`tgp.tex` lines 281–286)**:
   The statement of Theorem 1.2 inherits $\tau \ge c_0 \sqrt{\log N} / \sqrt{N}$ from Theorem 1.1 and explicitly lists only $M \le 1 / (4 \mu)$, whereas its proof (`tgp.tex` lines 521–528) relies on two stronger hypotheses stated in Theorem 1.3:
   - **Sample-complexity bound (Eq. (7), `tgp.tex` line 291)**: Lines 521–525 bound every off-diagonal entry of $P^* P - I$—including the noise inner products $\langle \mathbf{a}_i, \mathbf{e}/\|\mathbf{e}\|_2 \rangle$—by $1 / (4 M)$ on the event $\mathcal{O}$, which requires $M c_0 \sqrt{\log N} / \sqrt{N} \le 1 / 4$. Without this bound, the stated hypotheses hold while the conclusion fails: `Papers.arxiv_2103_11893.erratum_no_false_discoveries_counterexample` (`Papers/arxiv_2103_11893/Errata.lean`) exhibits `N = K = 32`, `M = 31`, `γ = κ = 1` (`c₀ = 2`), `A = 1` (`μ = 0`), `x i = if i.1 = 31 then 0 else 1000 ^ (31 - i.1)`, `τ = tgpTau A c₀`, and `e u = u` with `e / ‖e‖₂` uniform on the complex unit sphere, where `P.real {u | tgpOutput A (b u) τ ⊆ support x} = 0 < 15 / 16 = 1 - 2 / N ^ κ`.
   - **Thresholding parameter (Eq. (8), `tgp.tex` line 296)**: Line 528 (Eq. (16)) uses $\tau = \sqrt{\frac{4}{3}\left(\frac{\mu}{4} + \frac{c_0^2 \log N}{N}\right)}$ (`tgpTau A c₀`) rather than Theorem 1.1's weaker lower bound $\tau \ge c_0 \sqrt{\log N} / \sqrt{N}$. Strengthening $\tau$ to Eq. (8) is necessary even when the sample-complexity condition `hM_N` holds, because non-zero mutual coherence $\mu$ and the Gram-inverse factor $4/3$ can otherwise allow false discoveries above $c_0 \sqrt{\log N} / \sqrt{N}$.

   `Papers.arxiv_2103_11893.no_false_discoveries` repairs Theorem 1.2 in the paper's intended regime by including both `hM_N : (M : ℝ) * (4 * c₀ * Real.sqrt (Real.log N)) ≤ Real.sqrt N` (Eq. (7)) and `hτ : τ = tgpTau A c₀` (Eq. (8)).

## Source & Attribution

- **Title**: *Thresholding Greedy Pursuit for Sparse Recovery Problems*
- **Author(s)**: Hai Le, Alexei Novikov
- **Copyright**: Copyright © 2021 Hai Le, Alexei Novikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.11893 (`arXiv:2103.11893v1`); arXiv eess.SP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, algorithm specifications, intermediate estimates, main probabilistic recovery theorems, and a counterexample analysis for Theorem 1.2 of Hai Le and Alexei Novikov, *Thresholding Greedy Pursuit for Sparse Recovery Problems* (`arXiv:2103.11893v1`):

- **Thresholding Greedy Pursuit (TGP) Algorithm & Projections** (`Papers.arxiv_2103_11893.Algorithm`): complex column vectors `col`, unit-norm column normalization `HasUnitColumns`, support `support`, column submatrices `submatrix`, column spans `colSpan`, orthogonal complement projections `orthCompProj`, pseudoinverse projection equivalence `toEuclideanCLM_submatrixProj_eq_starProjection`, recovered signal `tgpRecoveredSignal` ($\mathcal{A}_\Omega^\dagger \mathbf{b}$, Section 1.3), mutual coherence `mutualCoherence` (Eq. (6)), and the iterative TGP algorithm `tgpStep` / `tgpIter` / `tgpOutput` with finite termination in at most `K` iterations (`tgpIter_eq_of_ge_card`).
- **Gram Conditioning, No Phantom Signal, and No False Discoveries** (`Papers.arxiv_2103_11893.Deterministic`): Gram matrix invertibility and inverse operator norm bounds `‖(A_Sᴴ A_S)⁻¹‖ ≤ 4/3` and condition number `κ₂(A_Sᴴ A_S) ≤ 5/3` via Hermitian Gershgorin localization (`PaperLib.Analysis.Matrix.GershgorinOpNorm`), deterministic no-phantom-signal recovery (`tgpOutput_eq_empty_of_noiseEventBound`), and inductive no-false-discoveries analysis (`tgpOutput_subset_support_of_noiseEventBound`).
- **Section 3.3 Parameter and Correlation/Norm Estimates** (`Papers.arxiv_2103_11893.ExactRecoveryBounds`): the noise-to-signal threshold function `noiseThresholdFactor` (`f(M, τ) = F / G`, Eqs. (20)–(21)), parameter bounds `τ ≤ 1 / √(6 M)` and `0.03 √M < f(M, τ)`, and all six correlation and norm estimates of Section 3.3.
- **Exact Support Recovery Analysis** (`Papers.arxiv_2103_11893.ExactRecovery`): single-step detection of the largest undetected signal coordinate (`exists_mem_support_diff_tgpSupp_of_ssubset`) and deterministic exact support recovery under both `f(M, τ)` (`tgpOutput_eq_support_of_subset_and_noiseThresholdFactor`) and `0.03 √M` (`tgpOutput_eq_support_of_subset_and_noise_bound`).
- **Main Probabilistic Recovery Theorems** (`Papers.arxiv_2103_11893.MainTheorems`): high-probability union bound on the spherical noise event (`probReal_noiseEventBound_ge`, Eq. (14)) via `PaperLib.Probability.Concentration.SphericalProjection`, **Theorem 1.1 (No Phantom Signal)** (`no_phantom_signal`), **Theorem 1.2 (No False Discoveries)** (`no_false_discoveries`, repaired with the sample-complexity bound `M c₀ √(log N) / √N ≤ 1/4` from Eq. (7) and the threshold `τ = tgpTau A c₀` from Eq. (8) — see [Formalization Notes](#formalization-notes)), **Remark after Theorem 1.3 / Eqs. (20)–(21)** (`exact_recovery_of_noiseThresholdFactor`), **Theorem 1.3 (Exact Recovery)** (`exact_recovery`), and a constructive non-vacuity witness (`exists_nonvacuous_exact_recovery_instance`).
- **Theorem 1.2 Counterexample** (`Papers.arxiv_2103_11893.Errata`): constructive probabilistic counterexample `erratum_no_false_discoveries_counterexample` showing that Theorem 1.2 fails without the sample-complexity condition `M c₀ √(log N) / √N ≤ 1/4` (see [Formalization Notes](#formalization-notes)).

Numerical experiments and plots comparing empirical runtime and recovery rates against CoSaMP (Section 2.2 and Section 3.4 figures) are empirical illustrations outside the theorem-proving scope.

## Module Map

- `Papers/arxiv_2103_11893.lean`: Root umbrella module exporting all paper modules.
- `Papers/arxiv_2103_11893/Algorithm.lean`: Definitions of the sparse model, mutual coherence, orthogonal projections, recovered signal, and TGP iteration with termination bounds.
- `Papers/arxiv_2103_11893/Deterministic.lean`: Hermitian Gershgorin Gram bounds and deterministic proofs of No Phantom Signal and No False Discoveries on the correlation event.
- `Papers/arxiv_2103_11893/ExactRecoveryBounds.lean`: Threshold factor `f(M, τ)` bounds and the six Section 3.3 correlation and norm estimates.
- `Papers/arxiv_2103_11893/ExactRecovery.lean`: Single-step largest-entry detection and deterministic exact support recovery theorems.
- `Papers/arxiv_2103_11893/MainTheorems.lean`: Probabilistic union bound, Theorems 1.1–1.3 (`no_phantom_signal`, `no_false_discoveries`, `exact_recovery_of_noiseThresholdFactor`, `exact_recovery`), and intended-domain non-vacuity witness.
- `Papers/arxiv_2103_11893/Errata.lean`: Probabilistic counterexample (`erratum_no_false_discoveries_counterexample`) documenting the omitted sample-complexity condition in Theorem 1.2.
