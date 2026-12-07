# Lean 4 Formalization of `arXiv:2108.13332v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization
under standard Lean axioms of the mathematical definitions, algorithms, lemmas, and theorems in
Debarnab Mitra, Lev Tauz, and Lara Dolecek, *"Overcoming Data Availability Attacks in Blockchain
Systems: Short Code-Length LDPC Code Design for Coded Merkle Tree"* (`arXiv:2108.13332v3`,
IEEE Transactions on Communications, 2022; `ms.tex`).

## Formalization Notes

The notes below record mathematical discrepancies and conventions clarified during Lean 4
formalization of Mitra, Tauz, and Dolecek (`arXiv:2108.13332v3`, `ms.tex`).

### 1. Remark 2 (Section III, `ms.tex`, `arXiv:2108.13332v3`)

- **Statement in `arXiv:2108.13332v3`**: For the overall greedy sampling strategy choosing
  $S^{(\rho s)}_{greedy}$ deterministically followed by $s - \rho s$ uniform random
  base-layer samples against a weak adversary hiding a random weight-$\kappa$ stopping set, Remark 2
  writes
  $$P^{(l)}_f(s) = \left[1 - \tau(S^{(\rho s)}_{greedy}, \kappa)\right] \left(1 - \frac{\omega^{(l)}_{\min}}{n_l}\right)^{s - \rho s},$$
  replacing $\kappa$ by the minimum stopping-set weight $\omega^{(l)}_{\min}$.
- **Note**: Each stopping set hidden by the weak adversary has size $\kappa$, so each
  uniform random base-layer sample misses it with probability $1 - \kappa / n_l$ rather than
  $1 - \omega^{(l)}_{\min} / n_l$. When $\kappa > \omega^{(l)}_{\min}$ and $\tau(S^{(\rho
  s)}_{greedy}, \kappa) < 1$ (with $s - \rho s \ge 1$), the formula with $\omega^{(l)}_{\min}$
  is strictly larger than the exact failure probability and is therefore an upper bound rather than
  an equality. Note that Lemma 4 (Section V) later writes the random factor using the stopping-set
  weight $\omega^{(j)}$ itself.
- **Lean counterexample**: `Papers.arxiv_2108_13332.remark2_omegaMin_claim_counterexample` in
  `Papers/arxiv_2108_13332/WeakAdversary.lean` instantiates `InformationTheory.witnessMatrix4x8`
  ($n_l = 8$, $\omega^{(l)}_{\min} = 2$), hides a stopping set of weight $\kappa = 4 > 2$ with
  deterministic set `S_g = {0}` and `sRand = 1`, and proves
  `overallGreedyFailureProb H 4 S_g 1 hSS < (1 - touchedFraction H 4 S_g) * (1 - 2 / 8) ^ 1`.
- **Amended formalization**: `overallGreedyFailureProb_eq` proves the exact identity with $\kappa$,
  and `overallGreedyFailureProb_le` proves the upper bound with $\omega^{(l)}_{\min}$ when
  $\omega^{(l)}_{\min} \le \kappa$.

### 2. Algorithm 2 (Section III-A, `ms.tex`, `arXiv:2108.13332v3`)

- **Statement in `arXiv:2108.13332v3`**: Algorithm 2 initializes `counter = 1` once before
  the outer loop `for j = 1, 2, ..., l - 1 do` and increments `counter += 1` when indexing
  $S^{(j)}_{ordered}[\mathrm{counter}]$ without resetting `counter` between layers.
- **Note**: Every layer $L_j$ has length $n_j$ and assigns all $n_j$ entries of
  $\widetilde{H}_j$. Consequently, after completing layer $j = 1$, `counter` reaches $n_1 + 1$
  (or $n_1$ in zero-based indexing). For any CMT with $l \ge 3$ layers (`3 ≤ P.layers`), on layer
  $j = 2$, `counter` begins at $n_1 + 1 \ge 3$ and advances to $n_1 + n_2 + 1 > n_2$, indexing past
  the length $n_2$ of $S^{(2)}_{ordered}$ while leaving $n_1 \ge 2$ columns unassigned once the index
  exceeds $n_2$.
- **Lean counterexamples**:
  - `Papers.arxiv_2108_13332.alignOuterCounter_outOfBounds_of_three_le_layers` in
    `Papers/arxiv_2108_13332/LayerAlignment.lean` proves for every valid CMT parameter record `P`
    with `3 ≤ P.layers` that `alignOuterCounterTrace` finishes layer `j₁` with counter
    `n₁ + n₂ > n₂`, leaves `n₁ ≥ 2` columns out of bounds, and visits the boundary `counter = n₂`
    with at least `2` columns still unassigned.
  - `Papers.arxiv_2108_13332.cmtFig2_alignOuterCounter_outOfBounds` gives the concrete witness on
    the $(16, 1/2, 4, 3)$ CMT `cmtFig2`, where the counter enters layer `L₂` at `4 = n₁` and exits
    at `12 > 8 = n₂`.
- **Amended formalization**: Resetting the counter to the beginning for each intermediate layer
  `j` yields the exact bijection `alignLayerPerm` satisfying
  `alignLayerPerm_prefix_correspondence` and `alignLayerPerm_greedyOrderPerm_prefix`.

### 3. Remark 3 (Section III-A, `ms.tex`, `arXiv:2108.13332v3`)

- **Convention clarified**: `alignedLayer_systematic_generator_exists` in
  `Papers/arxiv_2108_13332/LayerAlignment.lean` proves that full row rank of the aligned
  parity-check matrix $\widetilde{H}_j$ entails the existence of a systematic generator matrix on
  some information set `s` of cardinality `P.dataLen j` (whereas fixed-prefix systematicity on
  `{0, ..., s_j - 1}` after column alignment would additionally require invertibility of the
  trailing parity columns).

## Source & Attribution

- **Title**: *Overcoming Data Availability Attacks in Blockchain Systems: Short Code-Length LDPC Code Design for Coded Merkle Tree*
- **Author(s)**: Debarnab Mitra, Lev Tauz, Lara Dolecek
- **Copyright**: Copyright © 2021 Debarnab Mitra, Lev Tauz, Lara Dolecek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.13332 (`arXiv:2108.13332v3`); DOI: https://doi.org/10.1109/TCOMM.2022.3194138; arXiv cs.IT (2021; revised 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formal theorems and lemmas in `Papers.arxiv_2108_13332` and supporting reusable modules
under `PaperLib/InformationTheory/Coding/` are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) — no `sorry`s, no extra axioms, and no
external unproved assumptions.

Two statement discrepancies identified in `ms.tex`
(`arXiv:2108.13332v3`, Remark 2 and Algorithm 2) are documented alongside
compiling Lean counterexamples and amended theorems in `## Formalization Notes`. Empirical plots in
Section VI are not formal mathematical claims; all five CMT parameter
sets from Table I are instantiated in `Papers/arxiv_2108_13332/CMT.lean`.

## Module Structure and Source Correspondence

| Module | Source Section / Labels (`ms.tex`, `arXiv:2108.13332v3`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2108_13332/CMT.lean` | Section II-A, Fig. 2, Section IV-A, Appendix ACeD bound, Table I | `CMTLayout`, `CodedMerkleTree`, `merkleProofAt`, `childIdxEquiv`, `aced_merkle_coverage`, `layerSampleMatrix`, `cmtFig2`, `cmtFig2Tree`, `cmtTable2_*` |
| `Papers/arxiv_2108_13332/WeakAdversary.lean` | Section III, Def. 1, Lemma 1, Alg. 1, Remark 2 | `stoppingSetsOfWeight`, `cyclesOfLength`, `vnStoppingSetDist`, `vnCycleDist`, `touchedFraction`, `weakFailureProb_ge_one_sub_tauMax`, `greedySet`, `overallGreedyFailureProb_eq`, `remark2_omegaMin_claim_counterexample` |
| `Papers/arxiv_2108_13332/LayerAlignment.lean` | Section III-A, Alg. 2, Remark 3 | `alignOuterCounterTrace`, `alignOuterCounter_outOfBounds_of_three_le_layers`, `alignLayerPerm`, `alignLayerPerm_greedyOrderPerm_prefix`, `alignedLayer_systematic_generator_exists` |
| `Papers/arxiv_2108_13332/PEGBase.lean` | Section III-B, `PEG` candidate CN selection | `BipartiteTannerGraph`, `tannerMatrix`, `addEdge`, `minDegCNs`, `ballVNs`, `ballCNs`, `pegCandidates`, `pegCandidates_nonempty`, `pegCandidates_none_no_cycle`, `pegCandidates_some_girth_bound`, `finRange_foldl_vnDeg` |
| `Papers/arxiv_2108_13332/PEGDesign.lean` | Section III-B (Alg. 3), Section IV-B (Eq. (3), Remark 4, Alg. 4) | `newCycles`, `normCycleDist`, `jointCycleDist`, `shannonVecEntropy`, `ecPegBuild`, `ecPegBuild_vnDeg`, `max_stoppingSet_le_max_cycle`, `baseLPObj_le_cycleLPObj`, `exists_cycleLP_optimal`, `lpObjectiveValue`, `mcPegBuild`, `lcPegBuild`, `lcPegBuild_vnDeg` |
| `Papers/arxiv_2108_13332/LPSampling.lean` | Section IV (Def. 2, Lemma 2), Section IV-A (Def. 3, Lemma 3), Appendix proofs | `allStoppingSets`, `smallStoppingSets`, `stoppingSetMatrix`, `merkleStoppingMatrix`, `IsBaseSamplingStrategy`, `IsLayerSamplingStrategy`, `base_medFailureProb_eq`, `base_strFailureProb_le`, `layer_medFailureProb_eq`, `layer_strFailureProb_le` |
| `Papers/arxiv_2108_13332/LPOptimization.lean` | Section IV (Eq. (1)), Section IV-A (Eq. (2)) | `baseLPObj`, `baseLPMatrix`, `baseLP_isUnrestrictedIneqPrimalFeasible_iff`, `exists_baseLP_optimal`, `layerScale`, `fullLPObj`, `fullLPMatrix`, `exists_fullLP_optimal`, `exists_cmtFig2_fullLP_witness` |
| `Papers/arxiv_2108_13332/SecurityBounds.lean` | Section V ($\eta_{\mathrm{rec}}$, peeling recovery, coupon-collector & entropy bounds, weak-layer failure) | `recBaseCount`, `etaRec`, `etaRec_eq_sup'`, `peelFix_eq_empty_of_recBaseCount_le`, `ithLargest`, `prob_card_image_le_iidSamplePMF`, `choose_mul_rpow_le_two_rpow`, `weakLayerFailureProb_le` |
| `Papers/arxiv_2108_13332/SystemSecurity.lean` | Section II-C, Section II-D, Section V (Lemma 4 & Lemma 5), Appendix proofs | `CMTNetwork`, `gossipClosure_contains_all`, `SoundnessHolds`, `AgreementHolds`, `lemma4_soundness_agreement_weak`, `lemma5_soundness_agreement_med`, `lemma5_soundness_agreement_str`, `exists_cmtFig2_security_witness` |

Reusable LDPC / Tanner-graph infrastructure supporting this formalization (bipartite Tanner graphs,
extrinsic message degree, stopping sets, minimum stopping-set weight, iterative peeling fixed
points, cycle containment in stopping sets, and girth bounds) lives in
`PaperLib/InformationTheory/Coding/TannerGraph.lean`.

## Concrete Instantiations & Examples

Every main hypothesis bundle and LP/CMT/security construction is inhabited on concrete finite
objects:
- `cmtFig2Tree` (`Papers/arxiv_2108_13332/CMT.lean`) builds an explicit `CodedMerkleTree` instance
  on the 3-layer $(16, 1/2, 4, 3)$ tree, and `cmtTable2_*` instantiate all five Table I CMT
  parameter sets.
- `exists_cmtFig2_fullLP_witness` (`Papers/arxiv_2108_13332/LPOptimization.lean`) solves the
  multi-layer epigraph LP on `cmtFig2` with explicit $\mathbb{F}_2$ parity-check matrices and
  certifies strong LP duality.
- `exists_ecPegBuild_4x3_witness`, `exists_lcPegBuild_4x3_witness`, and `exists_regular_dv3_witness`
  (`Papers/arxiv_2108_13332/PEGDesign.lean`) construct explicit regular LDPC Tanner graphs via
  EC-PEG and LC-PEG.
- `exists_cmtFig2_security_witness` (`Papers/arxiv_2108_13332/SystemSecurity.lean`) instantiates
  Lemmas 4 and 5 jointly on `cmtFig2` with full-rank systematic $\mathbb{F}_2$ layer codes and a
  connected honest full-node network.
