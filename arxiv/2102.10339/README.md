# Formalization of `arxiv-2102.10339`: *The Hilbert cube contains a minimal subshift of full mean dimension*

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) Lean 4 formalization of Lei Jin and Yixiao Qiao, *The Hilbert cube contains a minimal subshift of full mean dimension* (`arXiv:2102.10339v4`).

## Source & Attribution

- **Title**: *The Hilbert cube contains a minimal subshift of full mean dimension*
- **Author(s)**: Lei Jin, Yixiao Qiao
- **Copyright**: Copyright © 2021 Lei Jin, Yixiao Qiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.10339v4 (`arXiv:2102.10339v4`, updated 2023-09-05); Studia Mathematica 274 (2024), 1-10
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

### Shared Prerequisites (`PaperLib`)

- `PaperLib/Dynamics/Amenable/Widim.lean`:
  - Topology-compatible metrics (`TopologicalSpace.IsCompatibleMetric`), $(\rho, \varepsilon)$-embeddings (`Dynamics.IsEpsEmbeddingWith`, `Metric.IsEpsEmbedding`), and Gromov width dimension (`Dynamics.widimWith`, `Metric.widim`) with compact metrizable minimum attainment (`Dynamics.isLeast_widimWith`).
  - Small-scale recovery of Lebesgue covering dimension $\lim_{\varepsilon \to 0^+} \mathrm{Widim}_\varepsilon(X, \rho) = \dim(X)$ (`Dynamics.tendsto_widimWith_nhdsGT_zero`, `Metric.tendsto_widim_nhdsGT_zero`; Remark 2.1 of the paper).
  - Exact $\ell^\infty$ cube width dimension $\mathrm{Widim}_\delta([0, \tau]^n) = n$ for $0 < \delta < \tau$ (`Metric.widim_pi_Icc_const`, `Metric.widim_Icc_const`; Lemma 3.1) and wide-coordinate lower bounds on coordinate boxes (`Metric.widim_pi_Icc_ge_card`).
- `PaperLib/Dynamics/Amenable/GromovMeanDimension.lean`:
  - Bowen–Dinaburg dynamical metrics $\rho_n(x, x') = \max_{0 \le i < n} \rho(T^i x, T^i x')$ (`Dynamics.dynDist`), Fekete subadditivity limit $\lim_{n \to \infty} \mathrm{Widim}_\varepsilon(X, \rho_n) / n$ (`Dynamics.tendsto_widimWith_dynDist_div_atTop`), scale limit $\lim_{\varepsilon \to 0^+}$ (`Dynamics.tendsto_meanWidimWith_nhdsGT_zero`), metric-independent `Dynamics.meanDim`, equivalence with `MulAction.meanDim` for homeomorphisms (`Dynamics.meanDim_homeomorph_eq_mulAction_meanDim`), topological-embedding monotonicity (`Dynamics.DynamicalEmbedsIn.meanDim_le`), iterate scaling (`Dynamics.meanDim_homeomorph_zpow`), and exact full-shift values on $[0, 1]^\mathbb{Z}$, $([0, 1]^D)^\mathbb{Z}$, and $([0, 1]^\mathbb{N})^\mathbb{Z}$.

### Paper Modules (`Papers/arxiv_2102_10339`, namespace `Papers.arxiv_2102_10339`)

- `Papers/arxiv_2102_10339/Defs.lean`: Two-sided shifts `hilbertCubeShift` on `ℤ → unitInterval`, `hilbertCubeShiftFin D` on `ℤ → Fin D → unitInterval`, and `hilbertCubeShiftNat` on `ℤ → ℕ → unitInterval` via `Dynamics.twoSidedShift`; $D$-block grouping conjugacy `hilbertCubeBlockHomeomorph`; compatible metric $d(x, x') = \sum_{n \in \mathbb{Z}} \lvert x_n - x'_n \rvert / 2^{\lvert n \rvert}$ (`hilbertCubeDist`, `isCompatibleMetric_hilbertCubeDist`), finite-window approximation (`exists_window_hilbertCubeDist_lt`) and Section 3.2 (line 119) counterexample (`not_exists_window_hilbertCubeDist_lt_div_two`); parameter schedule `EtaSchedule` / `defaultEtaSchedule`; and closed subintervals `ClosedSubinterval` with equal $2^k$-subdivisions.
- `Papers/arxiv_2102_10339/Construction.lean`: Inductive block stages $(b_k, r_k, I_j^{(k)})$ with $b_k \equiv 1 \pmod D$, block sets $B_k$ (`blockSet`), shift-invariant closed step sets $X_k$ (`stepShiftSet`), limit subshift $X = \bigcap_{k=0}^\infty X_k$ (`limitShiftSet`, `subshiftHomeomorph`), wide-interval density bound (`wideInterval_proportion_ge`), zero-aligned locus (`zeroAlignedSet`), and continuous distance-increasing splicing maps $F_k : B_k \to X$ (`spliceMap`).
- `Papers/arxiv_2102_10339/Minimality.lean`: Exact maximum subdivided interval length $M_k = 1 / 2^k$ (`subdivMaxLen_eq`), subdivision-cover equality (`iUnion_subdiv_subblocks_eq_blockSet`), two-block alignment and $D$-divisible orbit density (`exists_hilbertCubeDist_zpow_mul_lt`, `exists_hilbertCubeDist_zpow_lt`), two-sided and forward minimality (`dense_orbit_subshiftHomeomorph`, `addAction_isMinimal_subshiftHomeomorph`, `isMinimalSubset_univ_subshiftHomeomorph`), dynamical embeddability (`dynamicalEmbedsIn_hilbertCubeShift`), and $D$-block conjugate subshift `(limitBlockShiftSet, blockSubshiftHomeomorph)` inside $([0, 1]^D)^\mathbb{Z}$.
- `Papers/arxiv_2102_10339/MeanDimension.lean`: 1-to-1 recalls of Remark 2.1 (`coveringDim_eq_lim_widimWith`) and Lemma 3.1 (`widim_cube_eq`), full-shift mean dimensions and embedding obstructions (`not_dynamicalEmbedsIn_hilbertCubeShift_of_one_lt_meanDim`), Section 3.3 width-dimension ratio bounds and full mean dimension $\mathrm{mdim}(X, \sigma) = 1$ (`meanDim_subshiftHomeomorph`, `mulAction_meanDim_subshiftHomeomorph`), nontriviality and properness $X \subsetneq [0, 1]^\mathbb{Z}$ (`instNontrivialLimitShiftSet`, `limitShiftSet_ne_univ`), **Main Theorem 1.1** (`exists_minimal_meanDim_eq_one_embedsIn_hilbertCubeShift`), and the finite-$D$ generalization (`meanDim_blockSubshiftHomeomorph`, `exists_minimal_meanDim_eq_embedsIn_hilbertCubeShiftFin`).
- `Papers/arxiv_2102_10339/InfiniteConstruction.lean` & `Papers/arxiv_2102_10339/InfiniteAlphabet.lean`: Full-shift mean dimension $\mathrm{mdim}(([0, 1]^\mathbb{N})^\mathbb{Z}, \sigma) = \infty$ (`meanDim_hilbertCubeShiftNat`), compatible metrics `natAlphabetDist` and `natHilbertCubeDist`, inductive prefix-subdivided block subshift `(natLimitShiftSet, natSubshiftHomeomorph)`, minimality (`dense_orbit_natSubshiftHomeomorph`), infinite mean dimension (`meanDim_natSubshiftHomeomorph = ⊤`, `mulAction_meanDim_natSubshiftHomeomorph = ⊤`), properness (`natLimitShiftSet_ne_univ`), and the $D = +\infty$ existence theorem (`exists_minimal_meanDim_eq_top_embedsIn_hilbertCubeShiftNat`).
- `Papers/arxiv_2102_10339.lean`: Public umbrella re-exporting all modules above.

## Formalization Notes

All top-level theorems, lemmas, and remarks of `main.tex` (`arXiv:2102.10339v4`, updated 2023-09-05; *Studia Mathematica* 274 (2024), 1–10) hold verbatim as stated, with zero added or weakened hypotheses. One internal quantitative constant inside the proof of minimality (Section 3.2) requires a minor adjustment ($\epsilon / 2 \mapsto \epsilon / 4$):

### 1. Finite-Window Threshold in the Two-Sided Product Metric (`main.tex`, Section 3.2, line 119)

- **Source location**: `main.tex`, Section 3.2 (`Minimality of (X, σ)`), line 119 (paired with $1 / 2^N < \epsilon / 2$ on line 121):
  > "We choose a positive integer $L$ depending only on $\epsilon > 0$ such that if two points $x' = (x'_n)_{n \in \mathbb{Z}}$ and $x'' = (x''_n)_{n \in \mathbb{Z}}$ coming from $[0, 1]^\mathbb{Z}$ satisfy that $|x'_n - x''_n| < \epsilon / 2$ for any $-L \le n \le L$, then they will satisfy $d(x', x'') < \epsilon$."

- **Mathematical counterexample**: For the paper's metric
  $$d(x, x') = \sum_{n \in \mathbb{Z}} \frac{\lvert x_n - x'_n \rvert}{2^{\lvert n \rvert}}$$
  (`main.tex`, Section 3.1, line 83), the two-sided geometric series evaluates to
  $$\sum_{n \in \mathbb{Z}} 2^{-\lvert n \rvert} = 1 + 2 \sum_{k=1}^{\infty} 2^{-k} = 3 > 2$$
  (`Papers.arxiv_2102_10339.hasSum_one_div_two_pow_natAbs`). Taking $\epsilon = 1$ and constant sequences $x'_n = 0$, $x''_n = 2/5 \in [0, 1]$ for all $n \in \mathbb{Z}$, we have $\lvert x'_n - x''_n \rvert = 2/5 < 1/2 = \epsilon / 2$ for every $n \in \mathbb{Z}$ (hence for $-L \le n \le L$ for every $L > 0$), yet
  $$d(x', x'') = \frac{2}{5} \cdot 3 = \frac{6}{5} > 1 = \epsilon.$$

- **Compiling Lean disproof**: `Papers.arxiv_2102_10339.not_exists_window_hilbertCubeDist_lt_div_two` in `Papers/arxiv_2102_10339/Defs.lean`:
  ```lean
  theorem not_exists_window_hilbertCubeDist_lt_div_two :
      ¬ ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, 0 < L ∧ ∀ x x' : ℤ → unitInterval,
        (∀ n : ℤ, -(L : ℤ) ≤ n → n ≤ (L : ℤ) → |(x n : ℝ) - (x' n : ℝ)| < ε / 2) →
          hilbertCubeDist x x' < ε
  ```

- **Sharp repair**: Because $3 \cdot (\epsilon / 4) = 3\epsilon / 4 < \epsilon$, replacing $\epsilon / 2$ by $\epsilon / 4$ on line 119 (`Papers.arxiv_2102_10339.exists_window_hilbertCubeDist_lt` in `Papers/arxiv_2102_10339/Defs.lean`, and analogously `Papers.arxiv_2102_10339.exists_window_natHilbertCubeDist_lt` in `Papers/arxiv_2102_10339/InfiniteConstruction.lean`) and choosing $N > 2L + 1$ with $1 / 2^N < \epsilon / 4$ on line 121 repairs the internal bound while leaving the minimality theorem (`Papers.arxiv_2102_10339.dense_orbit_subshiftHomeomorph`) and all other theorem statements in the paper completely unchanged.
