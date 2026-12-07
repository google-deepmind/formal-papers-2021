# On the Query Complexity of Connectivity with Global Queries (`arXiv:2109.02115`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Arinta Auza and Troy Lee,
*"On the query complexity of connectivity with global queries"* (`arXiv:2109.02115`).

Every definition, algorithm, lemma, proposition, theorem, corollary, and remark in
`main.tex`—including all cited algorithmic subroutines
(Lemma 4 / `[LSZ21, Lemma 8]`, Theorem 6 / `[Bshouty19, Theorem 4]`, Theorem 7 /
`[BDKS17, Theorem 2]`, Lemma 10 / `[LSZ21, Lemma 9]`, and Theorem 13 / `[Belovs15]` via an
explicit spectral-theorem-free LMRŠS dual adversary compiler)—is formalized and proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s and zero custom or megatheorem axioms.

## Source & Attribution

- **Title**: *On the query complexity of connectivity with global queries*
- **Author(s)**: Arinta Auza, Troy Lee
- **Copyright**: Copyright © 2021 Arinta Auza, Troy Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.02115 (`arXiv:2109.02115v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live under `namespace Papers.arxiv_2109_02115` and are exported through the root
module [arxiv-2109.02115.lean](Papers/arxiv_2109_02115/):

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2109_02115/Defs.lean) | Weighted graphs (`WeightedGraph`), cuts (`cutWeight`, `minCut`), master-model queries (`masterQuery`), Proposition 2 (`prop_boolean`), classical `QueryTree`/`RandQueryAlg`, and adaptive `QuantumQueryTree`/`RandQuantumQueryAlg` |
| [Boruvka.lean](Papers/arxiv_2109_02115/Boruvka.lean) | Generic Borůvka framework (Algorithms 1–2) and Theorem 1 (`thm_main`) |
| [Sampling.lean](Papers/arxiv_2109_02115/Sampling.lean) | Chernoff bounds, Lemma 4 (`lem_sample`), and non-adaptive group testing Theorem 7 (`thm_cgt`) |
| [Counting.lean](Papers/arxiv_2109_02115/Counting.lean) | Definition 5 (`IsGoodEstimate`) and Bshouty's approximate counting Theorem 6 (`lem_counting`) |
| [MasterModel.lean](Papers/arxiv_2109_02115/MasterModel.lean) | Algorithm 3 (`recoverAlg`), Lemma 3 (`lem_recover`), Theorem 8 (`thm_con_master`), and Corollary 9 (`cor_mv`) |
| [QuantumFourier.lean](Papers/arxiv_2109_02115/QuantumFourier.lean) | Exact Bernstein–Vazirani / modular Fourier recovery Lemma 10 (`lem_exactqalgo`) |
| [QuantumCut.lean](Papers/arxiv_2109_02115/QuantumCut.lean) | Cross-query identity, Corollary 11 (`cor_qcut_recover`), and quantum cut-query Theorem 12 (`thm_qcut`) |
| [DualAdversary.lean](Papers/arxiv_2109_02115/DualAdversary.lean) | Spectral-theorem-free LMRŠS dual adversary compiler (`dualAdversary_to_quantumAlg`) on `Cslib.Quantum.runValue Cslib.Quantum.phaseStep` |
| [QuantumBelovs.lean](Papers/arxiv_2109_02115/QuantumBelovs.lean) | Belovs's trigonometric dual adversary solution and quantum OR-query learning Theorem 13 (`thm_belovs`) |
| [QuantumBIS.lean](Papers/arxiv_2109_02115/QuantumBIS.lean) | Phase-circuit pullback, majority-vote amplification, Corollary 14 (`cor_bipartite`), and quantum BIS Theorem 15 (`thm_bis`) |
| [LinearLowerBound.lean](Papers/arxiv_2109_02115/LinearLowerBound.lean) | Section 6 linear-query model, certificate complexities, LP duality characterization (Lemmas 18 & 20, Remark, Theorem 23, Corollary 24), cycle lower bound (Theorem 25), Corollary 26 (`cor_lin_low`), and concrete $C_4$ witness |

## Formalized Results (1:1 Source Mapping)

| Paper Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Algorithm 1 (`alg:mindeg`, L307) | `Papers.arxiv_2109_02115.IsValidRecoverOutput`, `Papers.arxiv_2109_02115.ImplementsRecover` | [Boruvka.lean](Papers/arxiv_2109_02115/Boruvka.lean) |
| Algorithm 2 (`alg:generic_spanning`, L321) | `Papers.arxiv_2109_02115.boruvkaStep`, `Papers.arxiv_2109_02115.findSpanningForestAlg` | [Boruvka.lean](Papers/arxiv_2109_02115/Boruvka.lean) |
| Theorem 1 (`thm:main`, L358) | `Papers.arxiv_2109_02115.thm_main`, `Papers.arxiv_2109_02115.thm_main_success_prob` | [Boruvka.lean](Papers/arxiv_2109_02115/Boruvka.lean) |
| Proposition 2 (`prop:boolean`, L432) | `Papers.arxiv_2109_02115.prop_boolean`, `Papers.arxiv_2109_02115.masterQuery_eq_boolMasterQuery` | [Defs.lean](Papers/arxiv_2109_02115/Defs.lean) |
| Algorithm 3 (L437) | `Papers.arxiv_2109_02115.recoverAlg` | [MasterModel.lean](Papers/arxiv_2109_02115/MasterModel.lean) |
| Lemma 3 (`lem:recover`, L455) | `Papers.arxiv_2109_02115.lem_recover` | [MasterModel.lean](Papers/arxiv_2109_02115/MasterModel.lean) |
| Lemma 4 (`lem:sample`, L463) | `Papers.arxiv_2109_02115.lem_sample`, `Papers.arxiv_2109_02115.lem_sample_ceil` | [Sampling.lean](Papers/arxiv_2109_02115/Sampling.lean) |
| Definition 5 (`def:good`, L472) | `Papers.arxiv_2109_02115.IsGoodEstimate` | [Counting.lean](Papers/arxiv_2109_02115/Counting.lean) |
| Theorem 6 (`lem:counting`, L478) | `Papers.arxiv_2109_02115.lem_counting`, `Papers.arxiv_2109_02115.lem_counting_list` | [Counting.lean](Papers/arxiv_2109_02115/Counting.lean) |
| Theorem 7 (`thm:cgt`, L490) | `Papers.arxiv_2109_02115.thm_cgt` | [Sampling.lean](Papers/arxiv_2109_02115/Sampling.lean) |
| Theorem 8 (`thm:con_master`, L520) | `Papers.arxiv_2109_02115.thm_con_master` | [MasterModel.lean](Papers/arxiv_2109_02115/MasterModel.lean) |
| Corollary 9 (`cor:mv`, L552) | `Papers.arxiv_2109_02115.cor_mv` | [MasterModel.lean](Papers/arxiv_2109_02115/MasterModel.lean) |
| Lemma 10 (`lem:exactqalgo`, L577) | `Papers.arxiv_2109_02115.lem_exactqalgo` | [QuantumFourier.lean](Papers/arxiv_2109_02115/QuantumFourier.lean) |
| Corollary 11 (`cor:qcut_recover`, L581) | `Papers.arxiv_2109_02115.cor_qcut_recover` | [QuantumCut.lean](Papers/arxiv_2109_02115/QuantumCut.lean) |
| Theorem 12 (`thm:qcut`, L596) | `Papers.arxiv_2109_02115.thm_qcut` | [QuantumCut.lean](Papers/arxiv_2109_02115/QuantumCut.lean) |
| Theorem 13 (`thm:belovs`, L611) | `Papers.arxiv_2109_02115.thm_belovs` | [QuantumBelovs.lean](Papers/arxiv_2109_02115/QuantumBelovs.lean) |
| Corollary 14 (`cor:bipartite`, L616) | `Papers.arxiv_2109_02115.cor_bipartite` | [QuantumBIS.lean](Papers/arxiv_2109_02115/QuantumBIS.lean) |
| Theorem 15 (L628) | `Papers.arxiv_2109_02115.thm_bis` | [QuantumBIS.lean](Papers/arxiv_2109_02115/QuantumBIS.lean) |
| Definition 16 (L681) | `Papers.arxiv_2109_02115.conProblem`, `Papers.arxiv_2109_02115.minCutProblem`, `Papers.arxiv_2109_02115.detLinearComplexity`, `Papers.arxiv_2109_02115.zeroErrorLinearComplexity` | [LinearLowerBound.lean](Papers/arxiv_2109_02115/LinearLowerBound.lean) |
| Definition 17 (L698) | `Papers.arxiv_2109_02115.IsMinCutCert`, `Papers.arxiv_2109_02115.minCutCert`, `Papers.arxiv_2109_02115.IsConCert`, `Papers.arxiv_2109_02115.conCert` | [LinearLowerBound.lean](Papers/arxiv_2109_02115/LinearLowerBound.lean) |
| Lemma 18 (`lem:R0`, L711) | `Papers.arxiv_2109_02115.lem_R0`, `Papers.arxiv_2109_02115.lem_R0_alg` | [LinearLowerBound.lean](Papers/arxiv_2109_02115/LinearLowerBound.lean) |
| Definition 19 (L743) | `Papers.arxiv_2109_02115.IsAtLeastCert`, `Papers.arxiv_2109_02115.atLeastCert` | [LinearLowerBound.lean](Papers/arxiv_2109_02115/LinearLowerBound.lean) |
| Lemma 20 (`lem:gencert`, L748) | `Papers.arxiv_2109_02115.lem_gencert` | [LinearLowerBound.lean](Papers/arxiv_2109_02115/LinearLowerBound.lean) |
| Definition 21 (L786) | `Papers.arxiv_2109_02115.canonicalShores`, `Papers.arxiv_2109_02115.universalCutIncidenceMatrix` | [LinearLowerBound.lean](Papers/arxiv_2109_02115/LinearLowerBound.lean) |
| Definition 22 (`def:cutrank`, L791) | `Papers.arxiv_2109_02115.IsCutRankMatrix`, `Papers.arxiv_2109_02115.cutRank` | [LinearLowerBound.lean](Papers/arxiv_2109_02115/LinearLowerBound.lean) |
| Section 6.1 Remark (L806) | `Papers.arxiv_2109_02115.restrictedCutIncidenceMatrix`, `Papers.arxiv_2109_02115.restrictedCutRank`, `Papers.arxiv_2109_02115.cutRank_eq_restricted` | [LinearLowerBound.lean](Papers/arxiv_2109_02115/LinearLowerBound.lean) |
| Theorem 23 (`thm:rkequiv`, L835) | `Papers.arxiv_2109_02115.thm_rkequiv` | [LinearLowerBound.lean](Papers/arxiv_2109_02115/LinearLowerBound.lean) |
| Corollary 24 (`cor:rk`, L889) | `Papers.arxiv_2109_02115.cor_rk` | [LinearLowerBound.lean](Papers/arxiv_2109_02115/LinearLowerBound.lean) |
| Theorem 25 (`thm:cycle_cert`, L900) | `Papers.arxiv_2109_02115.cycleGraph`, `Papers.arxiv_2109_02115.thm_cycle_cert` | [LinearLowerBound.lean](Papers/arxiv_2109_02115/LinearLowerBound.lean) |
| Corollary 26 (`cor:lin_low`, L925) | `Papers.arxiv_2109_02115.cor_lin_low`, `Papers.arxiv_2109_02115.cor_lin_low_even` | [LinearLowerBound.lean](Papers/arxiv_2109_02115/LinearLowerBound.lean) |

## Upstream Libraries Reused

- **Cslib**: `Cslib.Quantum.ValueState`, `Cslib.Quantum.valueOracle`, `Cslib.Quantum.runValue`,
  `Cslib.Quantum.addStep`, `Cslib.Quantum.phaseStep`, `Cslib.Quantum.measure`,
  `Cslib.Quantum.measureProb` (`Cslib.Quantum.Query.ValueOracle`, `Cslib.Quantum.Measurement`).
- **CslibFrontier**: `CslibFrontier.Probability.IID` (`Cslib.Probability.PMF.iid`,
  `Cslib.Probability.PMF.iid_card_ge_le`), `CslibFrontier.Probability.PMF.{Bind,Event,Uniform}`,
  and `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`
  (`Matrix.exists_isLeast_of_bddBelow`, `Matrix.exists_dual_le_of_forall_le`).
- **TauCeti**: `TauCeti.LinearAlgebra.Matrix.Rank` (`Matrix.rank_le_iff_exists_eq_mul`,
  `Matrix.rank_eq_card_iff_mulVec_injective`).
- **Mathlib**: `SimpleGraph` (`Connected`, `IsAcyclic`, `Reachable`), `PMF`, `EuclideanSpace`,
  `Submodule.reflection`, `LinearIsometry.piLpExtendByZero`, `MeasureTheory.Lp`,
  `stdOrthonormalBasis`, `intervalIntegral`, `ZMod`, and `Matrix.rank`.
