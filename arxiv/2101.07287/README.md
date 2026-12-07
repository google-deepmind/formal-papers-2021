# How Long to Estimate Sparse MIMO Channels (`arXiv:2101.07287v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, lemmas, examples, and theorems of Yahia Shabara, C. Emre Koksal, and Eylem Ekici, *"How Long to Estimate Sparse MIMO Channels"* (`arXiv:2101.07287v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2101_07287`.

## Formalization Notes

- **Paper**: Yahia Shabara, C. Emre Koksal, and Eylem Ekici, *How Long to Estimate Sparse MIMO Channels*, `arXiv:2101.07287v1` (2021).

### 1. Sparsity Order in Theorem 2 (`text/CS.tex:61-69`, ``, ``)

- **Compiled source statement (`arXiv:2101.07287v1`, Section III-A, `text/CS.tex:61-69`)**:
  Theorem 2 (``), citing Theorem 3.5 of M. A. Davenport, *Random observations on random observations: Sparse signal acquisition and processing*, Ph.D. dissertation, Rice University (2010), states that if an $m \times n$ matrix $\boldsymbol{G}$ satisfies the Restricted Isometry Property (RIP) of order $k$ with constant $\delta_k \in (0, 1)$, then
  $$m \geq c_\delta k \log\!\left(\frac{n}{k}\right), \qquad c_\delta = \frac{0.18}{\log\!\left(\sqrt{\frac{1+\delta}{1-\delta}} + 1\right)}.$$
- **Comparison with the cited theorem and downstream usage**:
  In Davenport (2010, Theorem 3.5), the volumetric packing argument bounds pairwise distances between distinct $k$-sparse vectors $\boldsymbol{x}_1 - \boldsymbol{x}_2$, which have support size at most $2k$, and therefore assumes RIP of order **$2k$** rather than $k$. Note that Section IV of `arXiv:2101.07287v1` (`text/lowerBound.tex:3-10` and `text/lowerBound.tex:216-227`) already applies Theorem 2 at sparsity order $2k$, so the main results of the paper (Eq. `` and Theorem 5, ``) are unaffected.
- **Counterexample under all standing assumptions (`k = 1`, `m = 1 < n = 1000`)**:
  Under the standing assumptions of Section III-A ($m < n$ and symmetric tightest $k$-RIP bounds about $1$, `text/CS.tex:2` and `text/CS.tex:57-58`), take $k = 1$, $m = 1$, $n = 1000$, and the $1 \times 1000$ real matrix $\boldsymbol{G}$ whose first entry is $\sqrt{3/2}$, whose second entry is $\sqrt{1/2}$, and whose remaining $998$ entries are $1$. Every $1$-sparse vector $\boldsymbol{x} \in \mathbb{R}^{1000}$ satisfies
  $$\left(1 - \frac{1}{2}\right)\|\boldsymbol{x}\|_2^2 \leq \|\boldsymbol{G}\boldsymbol{x}\|_2^2 \leq \left(1 + \frac{1}{2}\right)\|\boldsymbol{x}\|_2^2,$$
  with both bounds attained on standard basis vectors, so $\boldsymbol{G}$ satisfies symmetric $1$-RIP with exact $1$-RIP constant $\delta_1 = \frac{1}{2} \in (0, 1)$. However,
  $$c_{1/2} \cdot 1 \cdot \log\!\left(\frac{1000}{1}\right) = \frac{0.18 \log 1000}{\log(\sqrt{3} + 1)} > 1.23 > 1 = m.$$
  This counterexample is formalized in `Papers.arxiv_2101_07287.counterexample_thm_davenport_order_k` (`Papers/arxiv_2101_07287/SystemModel.lean`, backed by `Matrix.exists_isSymmetricRIP_one_lt_davenport` in `PaperLib/Analysis/Matrix/DavenportBound.lean`).
- **Formalization**:
  Assuming RIP of order $2k$ with constant $\delta \in (0, 1)$ restores Davenport's volumetric lower bound over both $\mathbb{R}$ and $\mathbb{C}$, formalized in `Papers.arxiv_2101_07287.thm_davenport_bound_real` and `Papers.arxiv_2101_07287.thm_davenport_bound_complex` (`Papers/arxiv_2101_07287/SystemModel.lean`, backed by `Matrix.davenport_rip_lower_bound_real`, `Matrix.davenport_twoMul_rip_lower_bound_real`, `Matrix.davenport_rip_lower_bound_complex`, and `Matrix.davenport_twoMul_rip_lower_bound_complex` in `PaperLib/Analysis/Matrix/DavenportBound.lean`).

## Source & Attribution

- **Title**: *How Long to Estimate Sparse MIMO Channels*
- **Author(s)**: Yahia Shabara, C. Emre Koksal, Eylem Ekici
- **Copyright**: Copyright © 2021 Yahia Shabara, C. Emre Koksal, Eylem Ekici (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.07287 (`arXiv:2101.07287v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2101.07287v1` (submitted 2021-01-18, compiled with `\def\longversion{}` active in `mmWaveCsBound.tex`).
- **Coverage**: All compiled mathematical definitions, constructions, equations, remarks, examples (Example 1), lemmas (Lemmas 3, 4, 6, 7, 9), and theorems (Theorems 1, 2, 5, 8; note that `mmWaveCsBound.tex` shares a single sequential counter across theorem and lemma environments) across Sections II–IV and Appendices A–D are formalized. Figure 1 (`Figs/fixed_k.eps`, `Figs/fixed_n.eps`) is an illustrative plot comparing the scalar expressions $k \log(n_t n_r / k)$ and $k^2 \log(n_t / k) \log(n_r / k)$ and introduces no additional mathematical claims.

## Module Structure

- `Papers/arxiv_2101_07287.lean`: Top-level umbrella module exporting the formalization.
- `Papers/arxiv_2101_07287/SystemModel.lean`:
  - **Section II (`text/sysModel.tex`)**: Complex baseband path gain (`basebandPathGain`, `norm_basebandPathGain`), Uniform Linear Array spatial signatures (`spatialSignature`, `norm_sq_spatialSignature`, `dftMatrix_col_eq_spatialSignature`), multi-path channel matrix and unitary DFT angular transformation (`mimoChannelMatrix`, `angularChannel`, `mimoChannel_of_angularChannel`, `ncard_support_vec_angularChannel_le`), and non-adaptive MIMO/SIMO/MISO measurement models (`mimoMeasurement`, `simoMeasurement`, `misoMeasurement`, `mimoMeasurement_simo`, `mimoMeasurement_miso`).
  - **Section III-A (`text/CS.tex`)**: Donoho–Elad sparse uniqueness criterion (`thm_spark`, `thm_spark_le`, `spark_measurement_lower_bound`) and Davenport volumetric RIP lower bounds at order $2k$ over $\mathbb{R}$ and $\mathbb{C}$ (`thm_davenport_bound_real`, `thm_davenport_bound_complex`), together with the $1 \times 1000$ symmetric-RIP counterexample refuting the un-doubled order-$k$ statement at $k = 1$ (`counterexample_thm_davenport_order_k`; see `## Formalization Notes`).
  - **Section III-B (`text/theProblem.tex`)**: Transmit and receive sensing blocks (`txBlockMatrix`, `rxBlockMatrix`), Kronecker-structured MIMO sensing matrix `G_v = (Fᴴ U_t)* ⊗ (Wᴴ U_r)` (`mimoSensingMatrix`), and the vectorized compressed-sensing measurement equation (`vec_mul_conj_mul`, `vec_mimoMeasurement_eq_mimoSensingMatrix_mulVec_add`).
- `Papers/arxiv_2101_07287/LowerBound.lean`:
  - **Section IV-A & Appendix A (`text/lowerBound.tex:1-242`, `text/RIP_KP.tex`)**: Unstructured $2k$-RIP volumetric bound and logarithmic splitting (`unstructured_rip_lower_bound_real`, `unstructured_rip_lower_bound_complex`, `unstructured_bound_log_split`), Problem P1 Optimum Measurement Length (`ripFeasibleSet`, `optMeasurementLength`) and Lemma 3 (`lemma_nonDecDelta`), Lemma 4 on the $k$-RIP constant of Kronecker products (`lemma_rip_kronecker`, `lemma_rip_kronecker_of_unitCol`, `exists_unnormalized_kronecker_ripConstant_lt_max`), generalized product lower bound and SIMO/MISO conjugation invariance (`lt_spark_factors_of_kronecker_hasRIPWith`, `exists_rescaled_factors_hasRIPWith_of_kronecker`, `generalized_mimo_measurement_lower_bound`, `generalized_mimo_measurement_lower_bound_of_isSymmetricRIP`, `txBlockMatrix_conj_hasRIPWith_iff`), and Theorem 5 (`thm_main_specific_explicit`, `thm_main_specific_omega`, `thm_main_specific`, `exists_mimo_rip_witness_thm_main_specific`).
- `Papers/arxiv_2101_07287/Tightness.lean`:
  - **Section IV-B & Appendices B–D (`text/lowerBound.tex:245-342`, `text/Appendix_V.tex`, `text/Appendix_III.tex`, `text/spark_kron.tex`)**: Appendix D Lemma 9 on the spark of Kronecker products (`lemma_spark_kronecker`), binary syndrome-source-coding MIMO framework (`IsBinarySyndromeEncoder`, `isBinarySyndromeEncoder_iff_lt_spark`, `binaryLiftMatrix`, `exists_mimo_precoder_combiner_hasRIP_of_syndromePair`), Hamming-ball volumetric lower bound (`upsilonBound`, `syndromeLowerBound`, `syndromeLowerBound_le_mul`), Appendix B Lemma 6 (`div_pow_le_choose_and_choose_le_mul_exp_div_pow`, `upsilonBound_explicit_bounds`, `lemma_bsc_lb`), Example 1 and Appendix C Lemma 7 via primitive and shortened binary BCH codes (`example_bch_syndrome_properties`, `bchSyndromeMeasurements`, `log_le_one_add_inv_mul_log_div`, `lemma_measurement_upperbound`), and Theorem 8 on asymptotic $\Theta(k^2 \log(n_t / k) \log(n_r / k))$ tightness of optimum syndrome-source solutions (`syndromeAchievableSet`, `optSyndromeMeasurements`, `thm_optimum_solutions_theta`, `exists_tight_mimo_syndrome_solution`).

## Shared Mathematical Foundations Used

- **Matrix spark, DFT matrices, vectorization & Kronecker products**: `Matrix.spark`, `Matrix.dftMatrix` (`PaperLib.LinearAlgebra.Matrix.Spark`), `Matrix.unique_eq_sparse_mulVec_iff_lt_spark`, `Matrix.lt_spark_zmodTwoLift` (`PaperLib.LinearAlgebra.Matrix.SparkUniqueness`), `Matrix.vec`, `Matrix.kronecker_mulVec_vec` (`Mathlib.LinearAlgebra.Matrix.Vec`), and `Matrix.kroneckerComm` (`PaperLib.LinearAlgebra.Matrix.Kronecker`).
- **Restricted Isometry Property & Davenport bound**: `Matrix.HasRIPWith`, `Matrix.HasRIP`, `Matrix.ripConst`, `Matrix.IsSymmetricRIP`, `Matrix.exists_scaled_isSymmetricRIP_of_lt_spark` (`PaperLib.Analysis.Matrix.RestrictedIsometry`), together with the canonical bridges `Matrix.hasRIPWith_real_iff_isRestrictedIsometry`, `Matrix.ripConst_real_eq_restrictedIsometryConst`, and `Matrix.hasRIPWith_complex_iff_isComplexRestrictedIsometry` (`PaperLib.Analysis.Matrix.RestrictedIsometry`) connecting them to `Matrix.IsRestrictedIsometry` (`PaperLib.Statistics.HighDimensional.RestrictedIsometry`), `Matrix.restrictedIsometryConst` (`PaperLib.Optimization.OptimalThresholding.RestrictedIsometry`), and `Matrix.IsComplexRestrictedIsometry` (`PaperLib.Statistics.HighDimensional.SparseMaximalCovering`); and `Matrix.davenportConst`, `Matrix.davenport_twoMul_rip_lower_bound_real`, `Matrix.davenport_twoMul_rip_lower_bound_complex` (`PaperLib.Analysis.Matrix.DavenportBound`).
- **Linear codes, Hamming balls & BCH syndrome matrices**: `TauCeti.LinearCode`, `TauCeti.LinearCode.IsParityCheckMatrix` (`TauCeti.InformationTheory.Coding.Matrix`), `Set.hammingMinDist` (`TauCeti.InformationTheory.Coding.MinimumDistance.Basic`), `TauCeti.hammingBall`, `TauCeti.hammingBallVolume`, `TauCeti.card_hammingBall` (`PaperLib.InformationTheory.Coding.SpherePacking`), `hammingNorm` (`Mathlib.InformationTheory.Hamming`), `TauCeti.binaryBCHCode`, `TauCeti.binaryBCHSyndromeMap` (`PaperLib.InformationTheory.Coding.BinaryBCH`), and `InformationTheory.bchPrimitiveUnit`, `InformationTheory.bchParityCheckMatrix`, `InformationTheory.shortenedBCHMatrix` (`PaperLib.InformationTheory.Coding.PrimitiveBCH`).
- **Asymptotics**: `Asymptotics.IsBigO` (`=O[Filter.atTop]`) and `Asymptotics.IsTheta` (`=Θ[Filter.atTop]`) (`Mathlib.Analysis.Asymptotics.Defs`).
