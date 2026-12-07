module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G. Hart, Kevin R. Olding, A. M. G.
   Cox, Olga Isupova, J. H. P. Dawes, "Using Echo State Networks to Approximate Value Functions
   for Control", arXiv:2102.06258 (v2), https://arxiv.org/abs/2102.06258. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Probability.CentralLimitTheorem.MDependentProcess
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Statistics.TimeSeries.Mixing
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2102_06258.Defs

import PaperLib.Probability.CentralLimitTheorem.MultivariateMDependent
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Ergodic.StationaryProcess
import PaperLib.Statistics.TimeSeries.MixingCLT
import PaperLib.Statistics.TimeSeries.MixingMoments
import Papers.arxiv_2102_06258.DependentCLTHelpers
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Online Learning ODE Convergence and Repaired Central Limit Theorem

This module formalizes Section 3.2 (online learning for Echo State Networks) and the repaired
Central Limit Theorem of Section 3.1 of *Using Echo State Networks to Approximate Value Functions
for Control* (`arXiv:2102.06258v2`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `linReadoutLp`, `autocorrMatrix`, `isHermitian_autocorrMatrix`, `posSemidef_autocorrMatrix`:
  the `L²(μ)` linear readout map and symmetric positive-semidefinite autocorrelation matrix.
- `minEig`, `maxEig`, `l2CondNumber_autocorrMatrix_eq`, `minEig_mul_norm_sq_le_autocorr`,
  `autocorr_le_maxEig_mul_norm_sq`: extreme eigenvalues, canonical `Matrix.l2CondNumber`
  identification, and Rayleigh bounds.
- `crossCorr`, `projWeights`, `projOntoESN`, `inner_linReadoutLp_sub_projOntoESN`,
  `norm_projOntoESN_le`, `lipschitzWith_projOntoESN`: the exact `L²(μ)` orthogonal projection onto
  the space of linear readouts.
- `onlineDrift`, `onlineDrift_apply`, `onlineDrift_eq_zero_iff`, `projectedBellmanFixedPoint`,
  `existsUnique_onlineDrift_eq_zero`: ODE drift and unique projected fixed point.
- `inner_onlineDrift_sub_le_strong`, `inner_onlineDrift_sub_le`, `online_ode_exp_conv_strong`,
  `online_ode_exp_conv`, `esn_online_ode_exp_conv`: exponential stability of the online learning
  ODE (both the sharpened condition valid for all `0 ≤ τ < 1` and the paper's condition
  `0 ≤ τ < κ⁻¹`).
- `onlineEulerStep`, `norm_onlineDrift_sub_le`, `contractingWith_onlineEulerStep`,
  `onlineAlgorithmStep`, `onlineAlgorithmRun`: explicit Euler contraction bound and single-step
  and iterated online Q-learning updates.
- `stationary_iid_multivariate_clt`, `exists_covMatrix_stationary_iid_multivariate_clt`,
  `stationary_mDependent_multivariate_clt`,
  `exists_covMatrix_stationary_mDependent_multivariate_clt`, `alphaMixingCovMatrix`,
  `posSemidef_alphaMixingCovMatrix`, `stationary_alphaMixing_multivariate_clt`,
  `exists_covMatrix_stationary_alphaMixing_multivariate_clt`: repaired multivariate Central Limit
  Theorems for stationary i.i.d., stationary `m`-dependent `L²`, and stationary `α`-mixing
  (`α(n) = O(n⁻⁵)`, `L¹²`) processes via weak convergence (`TendstoInDistribution`).

## Source correspondence

- `main.tex:608-618`: Theorem 3.5 (Central Limit Theorem; repaired here for stationary i.i.d. `L²`,
  stationary `m`-dependent `L²`, and stationary `α`-mixing `L¹²` processes with convergence in
  distribution; see `Counterexamples.lean`, `CLTCounterexamples.lean`, and `README.md`
  (`## Formalization Notes`) for counterexamples to the literal source statement for arbitrary
  stationary ergodic processes and arbitrary Borel sets).
- `main.tex:806-895`: Lemma 3.7 (exponential convergence of the online learning ODE and
  projected fixed-point characterization).
- `main.tex:907-938`: explicit Euler discretization and Algorithm 1.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2102_06258

public section

variable {n d : ℕ}

private lemma dotProduct_ofLp_eq_inner (U V : EuclideanSpace ℝ (Fin n)) :
    U.ofLp ⬝ᵥ V.ofLp = inner ℝ U V := by
  simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-! ### Autocorrelation matrix, linear readout map, and Rayleigh bounds -/

/-- Each coordinate of an `L²(μ)` reservoir functional lies in `L²(μ)`. -/
theorem memLp_coord {μ : Measure (SeqSpace d)} {H : SeqSpace d → EuclideanSpace ℝ (Fin n)}
    (hH : MemLp H 2 μ) (i : Fin n) : MemLp (fun z ↦ H z i) 2 μ :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp_memLp' hH

/-- Any linear readout `z ↦ ⟪W, H z⟫` of an `L²(μ)` reservoir functional lies in `L²(μ)`. -/
theorem memLp_inner_readout {μ : Measure (SeqSpace d)} {H : SeqSpace d → EuclideanSpace ℝ (Fin n)}
    (hH : MemLp H 2 μ) (W : EuclideanSpace ℝ (Fin n)) :
    MemLp (fun z ↦ inner ℝ W (H z)) 2 μ :=
  (innerSL ℝ W).comp_memLp' hH

/-- The linear readout map `W ↦ (z ↦ ⟪W, H z⟫)` from `ℝ^n` into `L²(μ)`. -/
noncomputable def linReadoutLp (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (hH : MemLp H 2 μ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Lp ℝ 2 μ where
  toFun W := (memLp_inner_readout hH W).toLp (fun z ↦ inner ℝ W (H z))
  map_add' W₁ W₂ := by
    apply Lp.ext
    filter_upwards [(memLp_inner_readout hH (W₁ + W₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_inner_readout hH W₁).toLp _) ((memLp_inner_readout hH W₂).toLp _),
      (memLp_inner_readout hH W₁).coeFn_toLp, (memLp_inner_readout hH W₂).coeFn_toLp]
      with z h12 hadd h1 h2
    rw [h12, hadd, Pi.add_apply, h1, h2, inner_add_left]
  map_smul' c W := by
    apply Lp.ext
    filter_upwards [(memLp_inner_readout hH (c • W)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_inner_readout hH W).toLp _),
      (memLp_inner_readout hH W).coeFn_toLp] with z hcw hsmul hw
    rw [hcw, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hw, real_inner_smul_left]

/-- Definitional equation for `linReadoutLp`. -/
theorem linReadoutLp_apply_eq_toLp (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (hH : MemLp H 2 μ)
    (W : EuclideanSpace ℝ (Fin n)) :
    linReadoutLp μ H hH W = (memLp_inner_readout hH W).toLp (fun z ↦ inner ℝ W (H z)) := by rfl

/-- Almost-everywhere evaluation of `linReadoutLp`. -/
theorem linReadoutLp_coeFn {μ : Measure (SeqSpace d)} {H : SeqSpace d → EuclideanSpace ℝ (Fin n)}
    (hH : MemLp H 2 μ) (W : EuclideanSpace ℝ (Fin n)) :
    (linReadoutLp μ H hH W : SeqSpace d → ℝ) =ᵐ[μ] fun z ↦ inner ℝ W (H z) :=
  (memLp_inner_readout hH W).coeFn_toLp

/-- Almost-everywhere evaluation of `linReadoutLp` specialized to an ESN reservoir functional. -/
theorem linReadoutLp_esnFunctional_coeFn {μ : Measure (SeqSpace d)} {p : ESNParams n d}
    {hESP : HasCausalESP p.update} (hH : MemLp (esnFunctional p hESP) 2 μ)
    (W : EuclideanSpace ℝ (Fin n)) :
    (linReadoutLp μ (esnFunctional p hESP) hH W : SeqSpace d → ℝ) =ᵐ[μ]
      esnOutputFunctional p hESP W := by
  rw [esnOutputFunctional_def]; exact linReadoutLp_coeFn hH W

/-- Autocorrelation (Gram) matrix `S_{i,j} = ∫ H(z)_i H(z)_j dμ` of a reservoir functional. -/
noncomputable def autocorrMatrix (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ z, H z i * H z j ∂μ

/-- Definitional equation for `autocorrMatrix`. -/
theorem autocorrMatrix_def (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) :
    autocorrMatrix μ H = Matrix.of fun i j ↦ ∫ z, H z i * H z j ∂μ := by rfl

@[simp]
lemma autocorrMatrix_apply (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    autocorrMatrix μ H i j = ∫ z, H z i * H z j ∂μ := by rfl

/-- The autocorrelation matrix is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_autocorrMatrix (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) : (autocorrMatrix μ H).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, autocorrMatrix_apply, mul_comm]

/-- Bilinear form identity relating `autocorrMatrix` to the `L²(μ)` inner product of readouts. -/
theorem dotProduct_autocorrMatrix_mulVec_bilin {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ)
    (U V : EuclideanSpace ℝ (Fin n)) :
    U.ofLp ⬝ᵥ (autocorrMatrix μ H *ᵥ V.ofLp) =
      inner ℝ (linReadoutLp μ H hH U) (linReadoutLp μ H hH V) := by
  have hint : ∀ i j : Fin n, Integrable (fun z ↦ (U i * H z i) * (V j * H z j)) μ := fun i j ↦ by
    have hEq : (fun z ↦ (U i * H z i) * (V j * H z j)) =
        fun z ↦ (U i * V j) * (H z i * H z j) := by ext z; ring
    rw [hEq]
    exact ((memLp_coord hH i).integrable_mul (memLp_coord hH j)).const_mul (U i * V j)
  rw [MeasureTheory.L2.inner_def]
  have hcongr :
      (∫ z, inner ℝ ((linReadoutLp μ H hH U : SeqSpace d → ℝ) z)
          ((linReadoutLp μ H hH V : SeqSpace d → ℝ) z) ∂μ) =
        ∫ z, inner ℝ U (H z) * inner ℝ V (H z) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [linReadoutLp_coeFn hH U, linReadoutLp_coeFn hH V] with z hU hV
    rw [hU, hV, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hcongr]
  have hexpand :
      (fun z ↦ inner ℝ U (H z) * inner ℝ V (H z)) =
        fun z ↦ ∑ i : Fin n, ∑ j : Fin n, (U i * H z i) * (V j * H z j) := by
    ext z
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexpand, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp only [dotProduct, Matrix.mulVec, autocorrMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpull :
      (∫ z, (U i * H z i) * (V j * H z j) ∂μ) = (U i * V j) * ∫ z, H z i * H z j ∂μ := by
    rw [← integral_const_mul]; congr 1; ext z; ring
  rw [hpull]
  change U i * ((∫ z, H z i * H z j ∂μ) * V j) = _
  ring

/-- Quadratic form identity for `autocorrMatrix` as an `L²(μ)` integral. -/
theorem dotProduct_autocorrMatrix_mulVec {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ)
    (W : EuclideanSpace ℝ (Fin n)) :
    W.ofLp ⬝ᵥ (autocorrMatrix μ H *ᵥ W.ofLp) = ∫ z, (inner ℝ W (H z)) ^ 2 ∂μ := by
  rw [dotProduct_autocorrMatrix_mulVec_bilin hH W W, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [linReadoutLp_coeFn hH W] with z hW
  rw [hW, RCLike.inner_apply, conj_trivial, sq]

/-- Squared `L²(μ)` norm of a linear readout expressed via the autocorrelation matrix. -/
theorem norm_linReadoutLp_sq {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ)
    (W : EuclideanSpace ℝ (Fin n)) :
    ‖linReadoutLp μ H hH W‖ ^ 2 = W.ofLp ⬝ᵥ (autocorrMatrix μ H *ᵥ W.ofLp) := by
  rw [dotProduct_autocorrMatrix_mulVec_bilin hH W W, real_inner_self_eq_norm_sq]

/-- The autocorrelation matrix of any `L²(μ)` reservoir functional is positive semidefinite. -/
theorem posSemidef_autocorrMatrix {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ) :
    (autocorrMatrix μ H).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_autocorrMatrix μ H, fun x ↦ ?_⟩
  have hEq : star x ⬝ᵥ (autocorrMatrix μ H *ᵥ x) =
      ‖linReadoutLp μ H hH (WithLp.toLp 2 x)‖ ^ 2 := by
    simpa using (norm_linReadoutLp_sq hH (WithLp.toLp 2 x)).symm
  rw [hEq]; exact sq_nonneg _

/-- Smallest eigenvalue of the autocorrelation matrix `autocorrMatrix μ H`. -/
noncomputable def minEig (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (hn : 0 < n) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
    (isHermitian_autocorrMatrix μ H).eigenvalues

/-- Definitional equation for `minEig`. -/
theorem minEig_def (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (hn : 0 < n) :
    minEig μ H hn =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        (isHermitian_autocorrMatrix μ H).eigenvalues := by rfl

/-- Largest eigenvalue of the autocorrelation matrix `autocorrMatrix μ H`. -/
noncomputable def maxEig (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (hn : 0 < n) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
    (isHermitian_autocorrMatrix μ H).eigenvalues

/-- Definitional equation for `maxEig`. -/
theorem maxEig_def (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (hn : 0 < n) :
    maxEig μ H hn =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        (isHermitian_autocorrMatrix μ H).eigenvalues := by rfl

/-- Every eigenvalue is at least `minEig`. -/
theorem minEig_le_eigenvalues (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (hn : 0 < n) (i : Fin n) :
    minEig μ H hn ≤ (isHermitian_autocorrMatrix μ H).eigenvalues i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- Every eigenvalue is at most `maxEig`. -/
theorem eigenvalues_le_maxEig (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (hn : 0 < n) (i : Fin n) :
    (isHermitian_autocorrMatrix μ H).eigenvalues i ≤ maxEig μ H hn :=
  Finset.le_sup' _ (Finset.mem_univ i)

/-- The smallest eigenvalue never exceeds the largest eigenvalue. -/
theorem minEig_le_maxEig (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (hn : 0 < n) :
    minEig μ H hn ≤ maxEig μ H hn :=
  (minEig_le_eigenvalues μ H hn ⟨0, hn⟩).trans (eigenvalues_le_maxEig μ H hn ⟨0, hn⟩)

/-- For a positive-definite autocorrelation matrix, `minEig` is strictly positive. -/
theorem minEig_pos {μ : Measure (SeqSpace d)} {H : SeqSpace d → EuclideanSpace ℝ (Fin n)}
    (hn : 0 < n) (hPos : (autocorrMatrix μ H).PosDef) : 0 < minEig μ H hn := by
  rw [minEig_def, Finset.lt_inf'_iff]; exact fun i _ ↦ hPos.eigenvalues_pos i

/-- For a positive-definite autocorrelation matrix, `maxEig` is strictly positive. -/
theorem maxEig_pos {μ : Measure (SeqSpace d)} {H : SeqSpace d → EuclideanSpace ℝ (Fin n)}
    (hn : 0 < n) (hPos : (autocorrMatrix μ H).PosDef) : 0 < maxEig μ H hn :=
  lt_of_lt_of_le (minEig_pos hn hPos) (minEig_le_maxEig μ H hn)

/-- For a positive-definite autocorrelation matrix, its canonical Euclidean condition number
`Matrix.l2CondNumber` equals `maxEig / minEig`. -/
theorem l2CondNumber_autocorrMatrix_eq {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hn : 0 < n)
    (hPos : (autocorrMatrix μ H).PosDef) :
    (autocorrMatrix μ H).l2CondNumber = maxEig μ H hn / minEig μ H hn := by
  open scoped Matrix.Norms.L2Operator in
  have hA := isHermitian_autocorrMatrix μ H
  have hnorm_A : ‖autocorrMatrix μ H‖ = maxEig μ H hn := by
    rw [hA.l2_opNorm_eq_norm_eigenvalues]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (maxEig_pos hn hPos).le]
      intro i
      rw [Real.norm_of_nonneg (hPos.eigenvalues_pos i).le]
      exact eigenvalues_le_maxEig μ H hn i
    · rw [maxEig_def, Finset.sup'_le_iff]
      intro i _
      exact (le_abs_self _).trans (norm_le_pi_norm hA.eigenvalues i)
  have h0_not_mem : (0 : ℝ) ∉ spectrum ℝ (autocorrMatrix μ H) := by
    rw [spectrum.mem_iff, map_zero, zero_sub, not_not, IsUnit.neg_iff]
    exact hPos.isUnit
  have hnorm_inv : ‖(autocorrMatrix μ H)⁻¹‖ = (minEig μ H hn)⁻¹ := by
    have hres := hA.l2_opNorm_inv_sub_smul_one (z := (0 : ℝ)) h0_not_mem
    simp only [zero_smul, sub_zero, RCLike.ofReal_real_eq_id, id_eq] at hres
    rw [hres]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (minEig_pos hn hPos).le)]
      intro i
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hPos.eigenvalues_pos i).le)]
      exact inv_anti₀ (minEig_pos hn hPos) (minEig_le_eigenvalues μ H hn i)
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) hA.eigenvalues
      have hmin : minEig μ H hn = hA.eigenvalues i₀ := hi₀
      rw [hmin]
      exact (le_abs_self _).trans (norm_le_pi_norm (fun j ↦ (hA.eigenvalues j)⁻¹) i₀)
  rw [Matrix.l2CondNumber_def, hnorm_A, hnorm_inv, div_eq_mul_inv]

private lemma dotProduct_hermitian_mulVec_spectral {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (W : EuclideanSpace ℝ (Fin n)) :
    W.ofLp ⬝ᵥ (A *ᵥ W.ofLp) =
      ∑ i : Fin n, hA.eigenvalues i * (hA.eigenvectorBasis.repr W i) ^ 2 := by
  let b := hA.eigenvectorBasis
  have hW : W = ∑ i : Fin n, b.repr W i • b i := (b.sum_repr W).symm
  have hWof : W.ofLp = ∑ i : Fin n, b.repr W i • (b i).ofLp := by
    conv_lhs => rw [hW]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul]
  have hAW : WithLp.toLp 2 (A *ᵥ W.ofLp) =
      ∑ j : Fin n, (b.repr W j * hA.eigenvalues j) • b j := by
    apply (WithLp.equiv 2 (Fin n → ℝ)).injective
    change A *ᵥ W.ofLp = (∑ j : Fin n, (b.repr W j * hA.eigenvalues j) • b j).ofLp
    rw [WithLp.ofLp_sum, hWof, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis j, smul_smul]
  rw [dotProduct_ofLp_eq_inner W (WithLp.toLp 2 (A *ᵥ W.ofLp)), hAW]
  conv_lhs => arg 2; rw [hW]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, inner_sum]
  simp only [real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private lemma norm_sq_eq_sum_eigenvectorBasis {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (W : EuclideanSpace ℝ (Fin n)) :
    ‖W‖ ^ 2 = ∑ i : Fin n, (hA.eigenvectorBasis.repr W i) ^ 2 := by
  rw [← hA.eigenvectorBasis.repr.norm_map W, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Lower Rayleigh quotient bound `minEig * ‖W‖² ≤ Wᵀ S W`. -/
theorem minEig_mul_norm_sq_le_autocorr (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (hn : 0 < n) (W : EuclideanSpace ℝ (Fin n)) :
    minEig μ H hn * ‖W‖ ^ 2 ≤ W.ofLp ⬝ᵥ (autocorrMatrix μ H *ᵥ W.ofLp) := by
  have hA := isHermitian_autocorrMatrix μ H
  rw [dotProduct_hermitian_mulVec_spectral hA W, norm_sq_eq_sum_eigenvectorBasis hA W,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (minEig_le_eigenvalues μ H hn i) (sq_nonneg _)

/-- Upper Rayleigh quotient bound `Wᵀ S W ≤ maxEig * ‖W‖²`. -/
theorem autocorr_le_maxEig_mul_norm_sq (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (hn : 0 < n) (W : EuclideanSpace ℝ (Fin n)) :
    W.ofLp ⬝ᵥ (autocorrMatrix μ H *ᵥ W.ofLp) ≤ maxEig μ H hn * ‖W‖ ^ 2 := by
  have hA := isHermitian_autocorrMatrix μ H
  rw [dotProduct_hermitian_mulVec_spectral hA W, norm_sq_eq_sum_eigenvectorBasis hA W,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (eigenvalues_le_maxEig μ H hn i) (sq_nonneg _)

/-- Norm bound `‖linReadoutLp W‖ ≤ √maxEig * ‖W‖`. -/
theorem norm_linReadoutLp_le_sqrt_maxEig {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ) (hn : 0 < n)
    (W : EuclideanSpace ℝ (Fin n)) :
    ‖linReadoutLp μ H hH W‖ ≤ Real.sqrt (maxEig μ H hn) * ‖W‖ := by
  have hmax_nonneg : 0 ≤ maxEig μ H hn :=
    le_trans ((posSemidef_autocorrMatrix hH).eigenvalues_nonneg ⟨0, hn⟩)
      (eigenvalues_le_maxEig μ H hn ⟨0, hn⟩)
  have hsq : ‖linReadoutLp μ H hH W‖ ^ 2 ≤ (Real.sqrt (maxEig μ H hn) * ‖W‖) ^ 2 := by
    rw [norm_linReadoutLp_sq hH W, mul_pow, Real.sq_sqrt hmax_nonneg]
    exact autocorr_le_maxEig_mul_norm_sq μ H hn W
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

/-! ### Cross-correlation and exact `L²(μ)` orthogonal projection -/

/-- Cross-correlation vector `∫ H(z) f(z) dμ ∈ ℝ^n` for `f ∈ L²(μ)`. -/
noncomputable def crossCorr (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (f : Lp ℝ 2 μ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ ∫ z, H z i * (f : SeqSpace d → ℝ) z ∂μ)

/-- Definitional equation for `crossCorr`. -/
theorem crossCorr_def (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) :
    crossCorr μ H =
      fun f : Lp ℝ 2 μ ↦ WithLp.toLp 2 (fun i ↦ ∫ z, H z i * (f : SeqSpace d → ℝ) z ∂μ) := by rfl

@[simp]
lemma crossCorr_apply (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (f : Lp ℝ 2 μ) (i : Fin n) :
    crossCorr μ H f i = ∫ z, H z i * (f : SeqSpace d → ℝ) z ∂μ := by rfl

/-- Adjoint identity `⟪W, crossCorr f⟫ = ⟪linReadoutLp W, f⟫_{L²(μ)}`. -/
theorem inner_crossCorr_eq {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ)
    (W : EuclideanSpace ℝ (Fin n)) (f : Lp ℝ 2 μ) :
    inner ℝ W (crossCorr μ H f) = inner ℝ (linReadoutLp μ H hH W) f := by
  have hint : ∀ i : Fin n, Integrable (fun z ↦ (W i * H z i) * (f : SeqSpace d → ℝ) z) μ :=
    fun i ↦ by
      have hEq : (fun z ↦ (W i * H z i) * (f : SeqSpace d → ℝ) z) =
          fun z ↦ W i * (H z i * (f : SeqSpace d → ℝ) z) := by ext z; ring
      rw [hEq]
      exact ((memLp_coord hH i).integrable_mul (Lp.memLp f)).const_mul (W i)
  rw [MeasureTheory.L2.inner_def]
  have hcongr :
      (∫ z, inner ℝ ((linReadoutLp μ H hH W : SeqSpace d → ℝ) z)
          ((f : SeqSpace d → ℝ) z) ∂μ) =
        ∫ z, inner ℝ W (H z) * (f : SeqSpace d → ℝ) z ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [linReadoutLp_coeFn hH W] with z hW
    rw [hW, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hcongr]
  have hexpand :
      (fun z ↦ inner ℝ W (H z) * (f : SeqSpace d → ℝ) z) =
        fun z ↦ ∑ i : Fin n, (W i * H z i) * (f : SeqSpace d → ℝ) z := by
    ext z
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexpand, integral_finsetSum _ fun i _ ↦ hint i]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, crossCorr_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpull :
      (∫ z, (W i * H z i) * (f : SeqSpace d → ℝ) z ∂μ) =
        W i * ∫ z, H z i * (f : SeqSpace d → ℝ) z ∂μ := by
    rw [← integral_const_mul]; congr 1; ext z; ring
  rw [hpull, mul_comm]

/-- `crossCorr` preserves differences in `L²(μ)`. -/
theorem crossCorr_sub {μ : Measure (SeqSpace d)} {H : SeqSpace d → EuclideanSpace ℝ (Fin n)}
    (hH : MemLp H 2 μ) (f g : Lp ℝ 2 μ) :
    crossCorr μ H (f - g) = crossCorr μ H f - crossCorr μ H g := by
  ext i
  simp only [PiLp.sub_apply, crossCorr_apply]
  have hf : Integrable (fun z ↦ H z i * (f : SeqSpace d → ℝ) z) μ :=
    (memLp_coord hH i).integrable_mul (Lp.memLp f)
  have hg : Integrable (fun z ↦ H z i * (g : SeqSpace d → ℝ) z) μ :=
    (memLp_coord hH i).integrable_mul (Lp.memLp g)
  rw [← integral_sub hf hg]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with z hfg
  rw [hfg, Pi.sub_apply, mul_sub]

/-- Applying `crossCorr` to a linear readout reproduces multiplication by `autocorrMatrix`. -/
theorem crossCorr_linReadoutLp {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ)
    (W : EuclideanSpace ℝ (Fin n)) :
    crossCorr μ H (linReadoutLp μ H hH W) = WithLp.toLp 2 (autocorrMatrix μ H *ᵥ W.ofLp) := by
  apply ext_inner_left ℝ
  intro U
  rw [inner_crossCorr_eq hH U (linReadoutLp μ H hH W),
    ← dotProduct_autocorrMatrix_mulVec_bilin hH U W,
    ← dotProduct_ofLp_eq_inner U (WithLp.toLp 2 (autocorrMatrix μ H *ᵥ W.ofLp))]

/-- Projection weight vector `S⁻¹ ∫ H(z) f(z) dμ ∈ ℝ^n`. -/
noncomputable def projWeights (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (f : Lp ℝ 2 μ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((autocorrMatrix μ H)⁻¹ *ᵥ (crossCorr μ H f).ofLp)

/-- Definitional equation for `projWeights`. -/
theorem projWeights_def (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) :
    projWeights μ H =
      fun f : Lp ℝ 2 μ ↦ WithLp.toLp 2 ((autocorrMatrix μ H)⁻¹ *ᵥ (crossCorr μ H f).ofLp) := by
  rfl

@[simp]
lemma projWeights_ofLp (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (f : Lp ℝ 2 μ) :
    (projWeights μ H f).ofLp = (autocorrMatrix μ H)⁻¹ *ᵥ (crossCorr μ H f).ofLp := by rfl

/-- Orthogonal projection `𝒫 f = Hᵀ S⁻¹ ∫ H(z) f(z) dμ` onto the span of linear readouts. -/
noncomputable def projOntoESN (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (hH : MemLp H 2 μ) (f : Lp ℝ 2 μ) :
    Lp ℝ 2 μ :=
  linReadoutLp μ H hH (projWeights μ H f)

/-- Definitional equation for `projOntoESN`. -/
theorem projOntoESN_def (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (hH : MemLp H 2 μ) :
    projOntoESN μ H hH = fun f : Lp ℝ 2 μ ↦ linReadoutLp μ H hH (projWeights μ H f) := by rfl

@[simp]
lemma projOntoESN_apply (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (hH : MemLp H 2 μ) (f : Lp ℝ 2 μ) :
    projOntoESN μ H hH f = linReadoutLp μ H hH (projWeights μ H f) := by rfl

private lemma autocorrMatrix_mul_inv {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hPos : (autocorrMatrix μ H).PosDef) :
    autocorrMatrix μ H * (autocorrMatrix μ H)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hPos.det_pos.ne')

private lemma autocorrMatrix_inv_mul {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hPos : (autocorrMatrix μ H).PosDef) :
    (autocorrMatrix μ H)⁻¹ * autocorrMatrix μ H = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPos.det_pos.ne')

/-- `projWeights` recovers the exact weight vector on any linear readout. -/
theorem projWeights_linReadoutLp {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ)
    (hPos : (autocorrMatrix μ H).PosDef) (W : EuclideanSpace ℝ (Fin n)) :
    projWeights μ H (linReadoutLp μ H hH W) = W := by
  ext i
  have h1 : (projWeights μ H (linReadoutLp μ H hH W)).ofLp = W.ofLp := by
    rw [projWeights_ofLp, crossCorr_linReadoutLp hH W]
    simp only [Matrix.mulVec_mulVec, autocorrMatrix_inv_mul hPos, Matrix.one_mulVec]
  exact congr_fun h1 i

/-- `linReadoutLp` is injective whenever the autocorrelation matrix is positive definite. -/
theorem linReadoutLp_injective {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ)
    (hPos : (autocorrMatrix μ H).PosDef) : Function.Injective (linReadoutLp μ H hH) :=
  fun W₁ W₂ hEq ↦ by
    have h := congr_arg (projWeights μ H) hEq
    rwa [projWeights_linReadoutLp hH hPos W₁, projWeights_linReadoutLp hH hPos W₂] at h

/-- `projOntoESN` fixes every linear readout in `L²(μ)`. -/
theorem projOntoESN_linReadoutLp {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ)
    (hPos : (autocorrMatrix μ H).PosDef) (W : EuclideanSpace ℝ (Fin n)) :
    projOntoESN μ H hH (linReadoutLp μ H hH W) = linReadoutLp μ H hH W := by
  rw [projOntoESN_apply, projWeights_linReadoutLp hH hPos W]

/-- `projOntoESN` is idempotent on `L²(μ)`. -/
theorem projOntoESN_idem {μ : Measure (SeqSpace d)} {H : SeqSpace d → EuclideanSpace ℝ (Fin n)}
    (hH : MemLp H 2 μ) (hPos : (autocorrMatrix μ H).PosDef) (f : Lp ℝ 2 μ) :
    projOntoESN μ H hH (projOntoESN μ H hH f) = projOntoESN μ H hH f :=
  projOntoESN_linReadoutLp hH hPos (projWeights μ H f)

/-- `projOntoESN` preserves differences in `L²(μ)`. -/
theorem projOntoESN_sub {μ : Measure (SeqSpace d)} {H : SeqSpace d → EuclideanSpace ℝ (Fin n)}
    (hH : MemLp H 2 μ) (f g : Lp ℝ 2 μ) :
    projOntoESN μ H hH (f - g) = projOntoESN μ H hH f - projOntoESN μ H hH g := by
  have hw : projWeights μ H (f - g) = projWeights μ H f - projWeights μ H g := by
    apply (WithLp.equiv 2 (Fin n → ℝ)).injective
    change (projWeights μ H (f - g)).ofLp = (projWeights μ H f - projWeights μ H g).ofLp
    rw [WithLp.ofLp_sub, projWeights_ofLp, projWeights_ofLp, projWeights_ofLp,
      crossCorr_sub hH f g, WithLp.ofLp_sub, Matrix.mulVec_sub]
  rw [projOntoESN_apply, projOntoESN_apply, projOntoESN_apply, hw, map_sub]

/-- Orthogonality of the residual `f - projOntoESN f` to every linear readout in `L²(μ)`. -/
theorem inner_linReadoutLp_sub_projOntoESN {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ)
    (hPos : (autocorrMatrix μ H).PosDef) (W : EuclideanSpace ℝ (Fin n)) (f : Lp ℝ 2 μ) :
    inner ℝ (linReadoutLp μ H hH W) (f - projOntoESN μ H hH f) = 0 := by
  rw [inner_sub_right, projOntoESN_apply, ← dotProduct_autocorrMatrix_mulVec_bilin hH,
    projWeights_ofLp, Matrix.mulVec_mulVec, autocorrMatrix_mul_inv hPos, Matrix.one_mulVec,
    dotProduct_ofLp_eq_inner, inner_crossCorr_eq hH W f, sub_self]

/-- The orthogonal projection `projOntoESN` is norm-nonexpansive in `L²(μ)`. -/
theorem norm_projOntoESN_le {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ)
    (hPos : (autocorrMatrix μ H).PosDef) (f : Lp ℝ 2 μ) :
    ‖projOntoESN μ H hH f‖ ≤ ‖f‖ := by
  have horth : inner ℝ (projOntoESN μ H hH f) (f - projOntoESN μ H hH f) = 0 :=
    inner_linReadoutLp_sub_projOntoESN hH hPos (projWeights μ H f) f
  have hpyth : ‖f‖ ^ 2 = ‖projOntoESN μ H hH f‖ ^ 2 + ‖f - projOntoESN μ H hH f‖ ^ 2 := by
    calc ‖f‖ ^ 2 = ‖projOntoESN μ H hH f + (f - projOntoESN μ H hH f)‖ ^ 2 := by
            rw [add_sub_cancel]
      _ = ‖projOntoESN μ H hH f‖ ^ 2 +
            2 * inner ℝ (projOntoESN μ H hH f) (f - projOntoESN μ H hH f) +
            ‖f - projOntoESN μ H hH f‖ ^ 2 := norm_add_sq_real _ _
      _ = ‖projOntoESN μ H hH f‖ ^ 2 + ‖f - projOntoESN μ H hH f‖ ^ 2 := by rw [horth]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg f)]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖f - projOntoESN μ H hH f‖])

/-- `projOntoESN` is 1-Lipschitz on `L²(μ)`. -/
theorem norm_projOntoESN_sub_le {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ)
    (hPos : (autocorrMatrix μ H).PosDef) (f g : Lp ℝ 2 μ) :
    ‖projOntoESN μ H hH f - projOntoESN μ H hH g‖ ≤ ‖f - g‖ := by
  rw [← projOntoESN_sub hH f g]; exact norm_projOntoESN_le hH hPos (f - g)

/-- `projOntoESN` satisfies `LipschitzWith 1` on `L²(μ)`. -/
theorem lipschitzWith_projOntoESN {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ)
    (hPos : (autocorrMatrix μ H).PosDef) : LipschitzWith 1 (projOntoESN μ H hH) := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  exact norm_projOntoESN_sub_le hH hPos f g

/-! ### Online learning ODE drift and unique projected fixed point -/

/-- Drift vector field `h(W) = S W - ∫ H(z) (Φ H_W)(z) dμ` of the online learning ODE. -/
noncomputable def onlineDrift (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (hH : MemLp H 2 μ)
    (Φ : Lp ℝ 2 μ → Lp ℝ 2 μ) (W : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (autocorrMatrix μ H *ᵥ W.ofLp) - crossCorr μ H (Φ (linReadoutLp μ H hH W))

/-- Definitional equation for `onlineDrift`. -/
theorem onlineDrift_def (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (hH : MemLp H 2 μ) (Φ : Lp ℝ 2 μ → Lp ℝ 2 μ) :
    onlineDrift μ H hH Φ =
      fun W ↦ WithLp.toLp 2 (autocorrMatrix μ H *ᵥ W.ofLp) -
        crossCorr μ H (Φ (linReadoutLp μ H hH W)) := by rfl

/-- Coordinate integral expression for `onlineDrift`. -/
theorem onlineDrift_apply {μ : Measure (SeqSpace d)} {H : SeqSpace d → EuclideanSpace ℝ (Fin n)}
    (hH : MemLp H 2 μ) (Φ : Lp ℝ 2 μ → Lp ℝ 2 μ) (W : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    onlineDrift μ H hH Φ W i =
      ∫ z, H z i * (inner ℝ W (H z) - (Φ (linReadoutLp μ H hH W) : SeqSpace d → ℝ) z) ∂μ := by
  have h1 : (WithLp.toLp 2 (autocorrMatrix μ H *ᵥ W.ofLp)) i =
      ∫ z, H z i * inner ℝ W (H z) ∂μ := by
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) (crossCorr_linReadoutLp hH W)
    rw [← hc, crossCorr_apply]
    refine integral_congr_ae ?_
    filter_upwards [linReadoutLp_coeFn hH W] with z hW
    rw [hW]
  have hint1 : Integrable (fun z ↦ H z i * inner ℝ W (H z)) μ :=
    (memLp_coord hH i).integrable_mul (memLp_inner_readout hH W)
  have hint2 : Integrable (fun z ↦ H z i * (Φ (linReadoutLp μ H hH W) : SeqSpace d → ℝ) z) μ :=
    (memLp_coord hH i).integrable_mul (Lp.memLp (Φ (linReadoutLp μ H hH W)))
  rw [onlineDrift, PiLp.sub_apply, h1, crossCorr_apply, ← integral_sub hint1 hint2]
  congr 1; ext z; ring

/-- Inner product identity for differences of `onlineDrift`. -/
theorem inner_onlineDrift_sub {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ)
    (Φ : Lp ℝ 2 μ → Lp ℝ 2 μ) (U V W : EuclideanSpace ℝ (Fin n)) :
    inner ℝ U (onlineDrift μ H hH Φ V - onlineDrift μ H hH Φ W) =
      U.ofLp ⬝ᵥ (autocorrMatrix μ H *ᵥ (V - W).ofLp) -
        inner ℝ (linReadoutLp μ H hH U)
          (Φ (linReadoutLp μ H hH V) - Φ (linReadoutLp μ H hH W)) := by
  have hsub :
      onlineDrift μ H hH Φ V - onlineDrift μ H hH Φ W =
        WithLp.toLp 2 (autocorrMatrix μ H *ᵥ (V - W).ofLp) -
          crossCorr μ H (Φ (linReadoutLp μ H hH V) - Φ (linReadoutLp μ H hH W)) := by
    rw [onlineDrift, onlineDrift, crossCorr_sub hH]
    apply (WithLp.equiv 2 (Fin n → ℝ)).injective
    change ((WithLp.toLp 2 (autocorrMatrix μ H *ᵥ V.ofLp) -
        crossCorr μ H (Φ (linReadoutLp μ H hH V))) -
      (WithLp.toLp 2 (autocorrMatrix μ H *ᵥ W.ofLp) -
        crossCorr μ H (Φ (linReadoutLp μ H hH W)))).ofLp =
      (WithLp.toLp 2 (autocorrMatrix μ H *ᵥ (V - W).ofLp) -
        (crossCorr μ H (Φ (linReadoutLp μ H hH V)) -
          crossCorr μ H (Φ (linReadoutLp μ H hH W)))).ofLp
    simp only [WithLp.ofLp_sub, Matrix.mulVec_sub]
    abel
  rw [hsub, inner_sub_right, inner_crossCorr_eq hH U,
    ← dotProduct_ofLp_eq_inner U (WithLp.toLp 2 (autocorrMatrix μ H *ᵥ (V - W).ofLp))]

/-- Equilibrium characterization `h(W) = 0 ↔ H_W = 𝒫(Φ H_W)`. -/
theorem onlineDrift_eq_zero_iff {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ)
    (hPos : (autocorrMatrix μ H).PosDef) (Φ : Lp ℝ 2 μ → Lp ℝ 2 μ)
    (W : EuclideanSpace ℝ (Fin n)) :
    onlineDrift μ H hH Φ W = 0 ↔
      linReadoutLp μ H hH W = projOntoESN μ H hH (Φ (linReadoutLp μ H hH W)) := by
  constructor
  · intro h0
    have heq : WithLp.toLp 2 (autocorrMatrix μ H *ᵥ W.ofLp) =
        crossCorr μ H (Φ (linReadoutLp μ H hH W)) := sub_eq_zero.mp h0
    have hw : W = projWeights μ H (Φ (linReadoutLp μ H hH W)) := by
      ext i
      have hof := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦
        ((autocorrMatrix μ H)⁻¹ *ᵥ v.ofLp) i) heq
      simpa [projWeights_ofLp, Matrix.mulVec_mulVec, autocorrMatrix_inv_mul hPos] using hof
    rw [projOntoESN_apply, ← hw]
  · intro hproj
    have hw : W = projWeights μ H (Φ (linReadoutLp μ H hH W)) :=
      linReadoutLp_injective hH hPos hproj
    rw [onlineDrift, sub_eq_zero]
    ext i
    have hof := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦
      (autocorrMatrix μ H *ᵥ v.ofLp) i) hw
    simpa [projWeights_ofLp, Matrix.mulVec_mulVec, autocorrMatrix_mul_inv hPos] using hof

/-- The projected operator `𝒫 ∘ Φ` is a `τ`-contraction on `L²(μ)`. -/
theorem contractingWith_projOntoESN_comp {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ)
    (hPos : (autocorrMatrix μ H).PosDef) {τ : ℝ≥0} {Φ : Lp ℝ 2 μ → Lp ℝ 2 μ}
    (hΦ : ContractingWith τ Φ) : ContractingWith τ (fun f ↦ projOntoESN μ H hH (Φ f)) :=
  ⟨hΦ.1, by
    change LipschitzWith τ (projOntoESN μ H hH ∘ Φ)
    simpa only [one_mul] using (lipschitzWith_projOntoESN hH hPos).comp hΦ.2⟩

/-- The unique projected fixed-point weight vector `W*` satisfying `h(W*) = 0`. -/
noncomputable def projectedBellmanFixedPoint (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (hH : MemLp H 2 μ)
    (hPos : (autocorrMatrix μ H).PosDef) {τ : ℝ≥0} {Φ : Lp ℝ 2 μ → Lp ℝ 2 μ}
    (hΦ : ContractingWith τ Φ) : EuclideanSpace ℝ (Fin n) :=
  projWeights μ H
    (Φ ((contractingWith_projOntoESN_comp hH hPos hΦ).fixedPoint
      (fun f ↦ projOntoESN μ H hH (Φ f))))

/-- Definitional equation for `projectedBellmanFixedPoint`. -/
theorem projectedBellmanFixedPoint_def (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (hH : MemLp H 2 μ)
    (hPos : (autocorrMatrix μ H).PosDef) {τ : ℝ≥0} {Φ : Lp ℝ 2 μ → Lp ℝ 2 μ}
    (hΦ : ContractingWith τ Φ) :
    projectedBellmanFixedPoint μ H hH hPos hΦ =
      projWeights μ H
        (Φ ((contractingWith_projOntoESN_comp hH hPos hΦ).fixedPoint
          (fun f ↦ projOntoESN μ H hH (Φ f)))) := by rfl

/-- The readout at `projectedBellmanFixedPoint` is the Banach fixed point of `𝒫 ∘ Φ`. -/
theorem linReadoutLp_projectedBellmanFixedPoint_eq {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ)
    (hPos : (autocorrMatrix μ H).PosDef) {τ : ℝ≥0} {Φ : Lp ℝ 2 μ → Lp ℝ 2 μ}
    (hΦ : ContractingWith τ Φ) :
    linReadoutLp μ H hH (projectedBellmanFixedPoint μ H hH hPos hΦ) =
      (contractingWith_projOntoESN_comp hH hPos hΦ).fixedPoint
        (fun f ↦ projOntoESN μ H hH (Φ f)) :=
  (contractingWith_projOntoESN_comp hH hPos hΦ).fixedPoint_isFixedPt

/-- `projectedBellmanFixedPoint` satisfies `H_{W*} = 𝒫 Φ H_{W*}`. -/
theorem linReadoutLp_projectedBellmanFixedPoint {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ)
    (hPos : (autocorrMatrix μ H).PosDef) {τ : ℝ≥0} {Φ : Lp ℝ 2 μ → Lp ℝ 2 μ}
    (hΦ : ContractingWith τ Φ) :
    linReadoutLp μ H hH (projectedBellmanFixedPoint μ H hH hPos hΦ) =
      projOntoESN μ H hH
        (Φ (linReadoutLp μ H hH (projectedBellmanFixedPoint μ H hH hPos hΦ))) := by
  rw [linReadoutLp_projectedBellmanFixedPoint_eq hH hPos hΦ]
  exact ((contractingWith_projOntoESN_comp hH hPos hΦ).fixedPoint_isFixedPt).symm

/-- `projectedBellmanFixedPoint` is an equilibrium of `onlineDrift`. -/
theorem onlineDrift_projectedBellmanFixedPoint {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ)
    (hPos : (autocorrMatrix μ H).PosDef) {τ : ℝ≥0} {Φ : Lp ℝ 2 μ → Lp ℝ 2 μ}
    (hΦ : ContractingWith τ Φ) :
    onlineDrift μ H hH Φ (projectedBellmanFixedPoint μ H hH hPos hΦ) = 0 :=
  (onlineDrift_eq_zero_iff hH hPos Φ _).mpr (linReadoutLp_projectedBellmanFixedPoint hH hPos hΦ)

/-- Existence and uniqueness of the equilibrium `W*` with `onlineDrift W* = 0`. -/
theorem existsUnique_onlineDrift_eq_zero {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ)
    (hPos : (autocorrMatrix μ H).PosDef) {τ : ℝ≥0} {Φ : Lp ℝ 2 μ → Lp ℝ 2 μ}
    (hΦ : ContractingWith τ Φ) :
    ∃! W_star : EuclideanSpace ℝ (Fin n), onlineDrift μ H hH Φ W_star = 0 := by
  refine ⟨projectedBellmanFixedPoint μ H hH hPos hΦ,
    onlineDrift_projectedBellmanFixedPoint hH hPos hΦ, fun W hW ↦ ?_⟩
  have hfp : Function.IsFixedPt (fun f ↦ projOntoESN μ H hH (Φ f)) (linReadoutLp μ H hH W) :=
    ((onlineDrift_eq_zero_iff hH hPos Φ W).mp hW).symm
  have hEq := (contractingWith_projOntoESN_comp hH hPos hΦ).fixedPoint_unique hfp
  rw [← linReadoutLp_projectedBellmanFixedPoint_eq hH hPos hΦ] at hEq
  exact linReadoutLp_injective hH hPos hEq

/-! ### Strong monotonicity and exponential convergence of the online learning ODE -/

/-- Sharpened strong monotonicity of `onlineDrift`, valid for all contractions `0 ≤ τ < 1`. -/
theorem inner_onlineDrift_sub_le_strong {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ) (hn : 0 < n)
    {τ : ℝ≥0} {Φ : Lp ℝ 2 μ → Lp ℝ 2 μ} (hΦ : ContractingWith τ Φ)
    (W W_star : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (W - W_star) (onlineDrift μ H hH Φ W_star - onlineDrift μ H hH Φ W) ≤
      -((1 - (τ : ℝ)) * minEig μ H hn) * ‖W - W_star‖ ^ 2 := by
  have h1 : inner ℝ (W - W_star) (onlineDrift μ H hH Φ W_star - onlineDrift μ H hH Φ W) =
      -inner ℝ (W - W_star) (onlineDrift μ H hH Φ W - onlineDrift μ H hH Φ W_star) := by
    rw [← inner_neg_right, neg_sub]
  rw [h1, inner_onlineDrift_sub hH Φ (W - W_star) W W_star, neg_sub,
    ← norm_linReadoutLp_sq hH (W - W_star)]
  have hcs := real_inner_le_norm (linReadoutLp μ H hH (W - W_star))
    (Φ (linReadoutLp μ H hH W) - Φ (linReadoutLp μ H hH W_star))
  have hlip :
      ‖Φ (linReadoutLp μ H hH W) - Φ (linReadoutLp μ H hH W_star)‖ ≤
        (τ : ℝ) * ‖linReadoutLp μ H hH (W - W_star)‖ := by
    simpa only [dist_eq_norm, map_sub] using
      hΦ.2.dist_le_mul (linReadoutLp μ H hH W) (linReadoutLp μ H hH W_star)
  have hprod :
      ‖linReadoutLp μ H hH (W - W_star)‖ *
          ‖Φ (linReadoutLp μ H hH W) - Φ (linReadoutLp μ H hH W_star)‖ ≤
        (τ : ℝ) * ‖linReadoutLp μ H hH (W - W_star)‖ ^ 2 := by
    nlinarith [norm_nonneg (linReadoutLp μ H hH (W - W_star))]
  have hray : minEig μ H hn * ‖W - W_star‖ ^ 2 ≤ ‖linReadoutLp μ H hH (W - W_star)‖ ^ 2 := by
    rw [norm_linReadoutLp_sq hH]; exact minEig_mul_norm_sq_le_autocorr μ H hn (W - W_star)
  have h1mt : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.mpr (NNReal.coe_lt_coe.mpr hΦ.1).le
  nlinarith

/-- Strong monotonicity bound with rate `δ = minEig - τ * maxEig`. -/
theorem inner_onlineDrift_sub_le {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ) (hn : 0 < n)
    {τ : ℝ≥0} {Φ : Lp ℝ 2 μ → Lp ℝ 2 μ} (hΦ : ContractingWith τ Φ)
    (W W_star : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (W - W_star) (onlineDrift μ H hH Φ W_star - onlineDrift μ H hH Φ W) ≤
      -(minEig μ H hn - (τ : ℝ) * maxEig μ H hn) * ‖W - W_star‖ ^ 2 := by
  have hstrong := inner_onlineDrift_sub_le_strong hH hn hΦ W W_star
  have hle := minEig_le_maxEig μ H hn
  have hτ : (0 : ℝ) ≤ τ := τ.coe_nonneg
  have hgap : minEig μ H hn - (τ : ℝ) * maxEig μ H hn ≤ (1 - (τ : ℝ)) * minEig μ H hn := by
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hgap (sq_nonneg ‖W - W_star‖)
  linarith

/-- Positivity of `δ = minEig - τ * maxEig` under the condition-number hypothesis `τ < κ⁻¹`. -/
theorem sub_mul_maxEig_pos {μ : Measure (SeqSpace d)} {H : SeqSpace d → EuclideanSpace ℝ (Fin n)}
    (hn : 0 < n) (hPos : (autocorrMatrix μ H).PosDef) {τ : ℝ≥0}
    (hτ : (τ : ℝ) < (autocorrMatrix μ H).l2CondNumber⁻¹) :
    0 < minEig μ H hn - (τ : ℝ) * maxEig μ H hn := by
  have hmax : 0 < maxEig μ H hn := maxEig_pos hn hPos
  rw [l2CondNumber_autocorrMatrix_eq hn hPos, inv_div] at hτ
  linarith [(lt_div_iff₀ hmax).mp hτ]

/-- Derivative of the squared distance `‖W t - W*‖²` along an ODE trajectory. -/
theorem hasDerivAt_norm_sq_sub_of_ode {W v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hW : ∀ t, HasDerivAt W (v t) t) (W_star : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s ↦ ‖W s - W_star‖ ^ 2) (2 * inner ℝ (W t - W_star) (v t)) t := by
  have hsub : HasDerivAt (fun s ↦ W s - W_star) (v t) t := (hW t).sub_const W_star
  have hinner := HasDerivAt.inner ℝ hsub hsub
  have hfun : (fun s ↦ inner ℝ (W s - W_star) (W s - W_star)) = fun s ↦ ‖W s - W_star‖ ^ 2 := by
    ext s; exact real_inner_self_eq_norm_sq _
  have hval : inner ℝ (W t - W_star) (v t) + inner ℝ (v t) (W t - W_star) =
      2 * inner ℝ (W t - W_star) (v t) := by
    rw [real_inner_comm (v t) (W t - W_star)]; ring
  rwa [hfun, hval] at hinner

/-- Derivative of the distance `‖W t - W*‖` away from `W*` along an ODE trajectory. -/
theorem hasDerivAt_norm_sub_of_ode {W v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hW : ∀ t, HasDerivAt W (v t) t) (W_star : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (hne : W t ≠ W_star) :
    HasDerivAt (fun s ↦ ‖W s - W_star‖) (inner ℝ (W t - W_star) (v t) / ‖W t - W_star‖) t := by
  have hsq := hasDerivAt_norm_sq_sub_of_ode hW W_star t
  have hpos : 0 < ‖W t - W_star‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsqrt := hsq.sqrt (pow_ne_zero 2 hpos.ne')
  have hfun : (fun s ↦ Real.sqrt (‖W s - W_star‖ ^ 2)) = fun s ↦ ‖W s - W_star‖ := by
    ext s; exact Real.sqrt_sq (norm_nonneg _)
  have hval : (2 * inner ℝ (W t - W_star) (v t)) / (2 * Real.sqrt (‖W t - W_star‖ ^ 2)) =
      inner ℝ (W t - W_star) (v t) / ‖W t - W_star‖ := by
    rw [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ two_ne_zero]
  rwa [hfun, hval] at hsqrt

private lemma ode_exp_decay_of_monotone {W v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hW : ∀ t, HasDerivAt W (v t) t) {W_star : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ : 0 < δ)
    (hmono : ∀ t, inner ℝ (W t - W_star) (v t) ≤ -δ * ‖W t - W_star‖ ^ 2) :
    (∀ t, W t ≠ W_star → deriv (fun s ↦ ‖W s - W_star‖) t ≤ -δ * ‖W t - W_star‖) ∧
    (∀ t, 0 ≤ t → ‖W t - W_star‖ ≤ Real.exp (-δ * t) * ‖W 0 - W_star‖) ∧
    Tendsto W atTop (𝓝 W_star) := by
  have hderiv_le :
      ∀ t, W t ≠ W_star → deriv (fun s ↦ ‖W s - W_star‖) t ≤ -δ * ‖W t - W_star‖ := fun t hne ↦ by
    rw [(hasDerivAt_norm_sub_of_ode hW W_star hne).deriv,
      div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
    linarith [hmono t, sq ‖W t - W_star‖]
  have hexp_le : ∀ t, 0 ≤ t → ‖W t - W_star‖ ≤ Real.exp (-δ * t) * ‖W 0 - W_star‖ := by
    let g : ℝ → ℝ := fun s ↦ Real.exp (2 * δ * s) * ‖W s - W_star‖ ^ 2
    have hg_deriv : ∀ s, HasDerivAt g
        (Real.exp (2 * δ * s) * (2 * δ) * ‖W s - W_star‖ ^ 2 +
          Real.exp (2 * δ * s) * (2 * inner ℝ (W s - W_star) (v s))) s := fun s ↦ by
      have hexp : HasDerivAt (fun r ↦ Real.exp (2 * δ * r))
          (Real.exp (2 * δ * s) * (2 * δ)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (2 * δ)).exp
      exact hexp.mul (hasDerivAt_norm_sq_sub_of_ode hW W_star s)
    have hanti : Antitone g := by
      refine antitone_of_deriv_nonpos (fun s ↦ (hg_deriv s).differentiableAt) fun s ↦ ?_
      rw [(hg_deriv s).deriv]
      nlinarith [Real.exp_pos (2 * δ * s), hmono s]
    intro t ht
    have hle : g t ≤ g 0 := hanti ht
    simp only [g, mul_zero, Real.exp_zero, one_mul] at hle
    have hsq : ‖W t - W_star‖ ^ 2 ≤ (Real.exp (-δ * t) * ‖W 0 - W_star‖) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-2 * δ * t)).le
      have hcancel : Real.exp (-2 * δ * t) * (Real.exp (2 * δ * t) * ‖W t - W_star‖ ^ 2) =
          ‖W t - W_star‖ ^ 2 := by
        rw [← mul_assoc, ← Real.exp_add, show -2 * δ * t + 2 * δ * t = 0 by ring,
          Real.exp_zero, one_mul]
      have hrhs : Real.exp (-2 * δ * t) * ‖W 0 - W_star‖ ^ 2 =
          (Real.exp (-δ * t) * ‖W 0 - W_star‖) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      rwa [hcancel, hrhs] at hmul
    rw [← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    exact Real.sqrt_le_sqrt hsq
  have htend : Tendsto W atTop (𝓝 W_star) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun t ↦ Real.exp (-δ * t) * ‖W 0 - W_star‖) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hexp_le t ht
    · have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-δ * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ) tendsto_id)
      simpa only [zero_mul] using hexp0.mul_const ‖W 0 - W_star‖
  exact ⟨hderiv_le, hexp_le, htend⟩

/-- Sharpened exponential convergence of the online learning ODE, valid for every contraction
`0 ≤ τ < 1` with rate `δ = (1 - τ) * minEig`. -/
theorem online_ode_exp_conv_strong {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ) (hn : 0 < n)
    (hPos : (autocorrMatrix μ H).PosDef) {τ : ℝ≥0} {Φ : Lp ℝ 2 μ → Lp ℝ 2 μ}
    (hΦ : ContractingWith τ Φ) {W : ℝ → EuclideanSpace ℝ (Fin n)}
    (hW : ∀ t, HasDerivAt W (-onlineDrift μ H hH Φ (W t)) t) :
    let W_star := projectedBellmanFixedPoint μ H hH hPos hΦ
    let δ := (1 - (τ : ℝ)) * minEig μ H hn
    0 < δ ∧
    onlineDrift μ H hH Φ W_star = 0 ∧
    linReadoutLp μ H hH W_star = projOntoESN μ H hH (Φ (linReadoutLp μ H hH W_star)) ∧
    (∀ t, W t ≠ W_star → deriv (fun s ↦ ‖W s - W_star‖) t ≤ -δ * ‖W t - W_star‖) ∧
    (∀ t, 0 ≤ t → ‖W t - W_star‖ ≤ Real.exp (-δ * t) * ‖W 0 - W_star‖) ∧
    Tendsto W atTop (𝓝 W_star) := by
  intro W_star δ
  have hδ : 0 < δ :=
    mul_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hΦ.1)) (minEig_pos hn hPos)
  have h0 := onlineDrift_projectedBellmanFixedPoint hH hPos hΦ
  have hmono : ∀ t, inner ℝ (W t - W_star) (-onlineDrift μ H hH Φ (W t)) ≤
      -δ * ‖W t - W_star‖ ^ 2 := fun t ↦ by
    rw [show -onlineDrift μ H hH Φ (W t) =
      onlineDrift μ H hH Φ W_star - onlineDrift μ H hH Φ (W t) by rw [h0, zero_sub]]
    exact inner_onlineDrift_sub_le_strong hH hn hΦ (W t) W_star
  obtain ⟨hd, hexp, htend⟩ := ode_exp_decay_of_monotone hW hδ hmono
  exact ⟨hδ, h0, linReadoutLp_projectedBellmanFixedPoint hH hPos hΦ, hd, hexp, htend⟩

/-- Exponential convergence of the online learning ODE under the condition-number bound
`0 ≤ τ < κ⁻¹` with rate `δ = minEig - τ * maxEig`. -/
theorem online_ode_exp_conv {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ) (hn : 0 < n)
    (hPos : (autocorrMatrix μ H).PosDef) {τ : ℝ≥0} {Φ : Lp ℝ 2 μ → Lp ℝ 2 μ}
    (hΦ : ContractingWith τ Φ) (hτ : (τ : ℝ) < (autocorrMatrix μ H).l2CondNumber⁻¹)
    {W : ℝ → EuclideanSpace ℝ (Fin n)}
    (hW : ∀ t, HasDerivAt W (-onlineDrift μ H hH Φ (W t)) t) :
    let W_star := projectedBellmanFixedPoint μ H hH hPos hΦ
    let δ := minEig μ H hn - (τ : ℝ) * maxEig μ H hn
    0 < δ ∧
    onlineDrift μ H hH Φ W_star = 0 ∧
    linReadoutLp μ H hH W_star = projOntoESN μ H hH (Φ (linReadoutLp μ H hH W_star)) ∧
    (∀ t, W t ≠ W_star → deriv (fun s ↦ ‖W s - W_star‖) t ≤ -δ * ‖W t - W_star‖) ∧
    (∀ t, 0 ≤ t → ‖W t - W_star‖ ≤ Real.exp (-δ * t) * ‖W 0 - W_star‖) ∧
    Tendsto W atTop (𝓝 W_star) := by
  intro W_star δ
  have hδ : 0 < δ := sub_mul_maxEig_pos hn hPos hτ
  have h0 := onlineDrift_projectedBellmanFixedPoint hH hPos hΦ
  have hmono : ∀ t, inner ℝ (W t - W_star) (-onlineDrift μ H hH Φ (W t)) ≤
      -δ * ‖W t - W_star‖ ^ 2 := fun t ↦ by
    rw [show -onlineDrift μ H hH Φ (W t) =
      onlineDrift μ H hH Φ W_star - onlineDrift μ H hH Φ (W t) by rw [h0, zero_sub]]
    exact inner_onlineDrift_sub_le hH hn hΦ (W t) W_star
  obtain ⟨hd, hexp, htend⟩ := ode_exp_decay_of_monotone hW hδ hmono
  exact ⟨hδ, h0, linReadoutLp_projectedBellmanFixedPoint hH hPos hΦ, hd, hexp, htend⟩

/-- Specialization of `online_ode_exp_conv` to an Echo State Network functional. -/
theorem esn_online_ode_exp_conv {μ : Measure (SeqSpace d)} (p : ESNParams n d)
    (hESP : HasCausalESP p.update) (hH : MemLp (esnFunctional p hESP) 2 μ) (hn : 0 < n)
    (hPos : (autocorrMatrix μ (esnFunctional p hESP)).PosDef)
    {τ : ℝ≥0} {Φ : Lp ℝ 2 μ → Lp ℝ 2 μ} (hΦ : ContractingWith τ Φ)
    (hτ : (τ : ℝ) < (autocorrMatrix μ (esnFunctional p hESP)).l2CondNumber⁻¹)
    {W : ℝ → EuclideanSpace ℝ (Fin n)}
    (hW : ∀ t, HasDerivAt W (-onlineDrift μ (esnFunctional p hESP) hH Φ (W t)) t) :
    let W_star := projectedBellmanFixedPoint μ (esnFunctional p hESP) hH hPos hΦ
    let δ := minEig μ (esnFunctional p hESP) hn - (τ : ℝ) * maxEig μ (esnFunctional p hESP) hn
    0 < δ ∧
    onlineDrift μ (esnFunctional p hESP) hH Φ W_star = 0 ∧
    linReadoutLp μ (esnFunctional p hESP) hH W_star =
      projOntoESN μ (esnFunctional p hESP) hH
        (Φ (linReadoutLp μ (esnFunctional p hESP) hH W_star)) ∧
    ((linReadoutLp μ (esnFunctional p hESP) hH W_star : SeqSpace d → ℝ) =ᵐ[μ]
      esnOutputFunctional p hESP W_star) ∧
    (∀ t, W t ≠ W_star → deriv (fun s ↦ ‖W s - W_star‖) t ≤ -δ * ‖W t - W_star‖) ∧
    (∀ t, 0 ≤ t → ‖W t - W_star‖ ≤ Real.exp (-δ * t) * ‖W 0 - W_star‖) ∧
    Tendsto W atTop (𝓝 W_star) := by
  obtain ⟨hδ, h0, hproj, hd, hexp, htend⟩ := online_ode_exp_conv hH hn hPos hΦ hτ hW
  exact ⟨hδ, h0, hproj, linReadoutLp_esnFunctional_coeFn hH _, hd, hexp, htend⟩

/-! ### Explicit Euler discretization and online Q-learning update -/

/-- One explicit Euler step `W ↦ W - α • h(W)` for the online learning ODE. -/
noncomputable def onlineEulerStep (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (hH : MemLp H 2 μ)
    (Φ : Lp ℝ 2 μ → Lp ℝ 2 μ) (α : ℝ) (W : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  W - α • onlineDrift μ H hH Φ W

/-- Definitional equation for `onlineEulerStep`. -/
theorem onlineEulerStep_def (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (hH : MemLp H 2 μ)
    (Φ : Lp ℝ 2 μ → Lp ℝ 2 μ) (α : ℝ) :
    onlineEulerStep μ H hH Φ α = fun W ↦ W - α • onlineDrift μ H hH Φ W := by rfl

@[simp]
lemma onlineEulerStep_apply (μ : Measure (SeqSpace d))
    (H : SeqSpace d → EuclideanSpace ℝ (Fin n)) (hH : MemLp H 2 μ)
    (Φ : Lp ℝ 2 μ → Lp ℝ 2 μ) (α : ℝ) (W : EuclideanSpace ℝ (Fin n)) :
    onlineEulerStep μ H hH Φ α W = W - α • onlineDrift μ H hH Φ W := by rfl

/-- Global Lipschitz bound `L = maxEig * (1 + τ)` for `onlineDrift`. -/
theorem norm_onlineDrift_sub_le {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ) (hn : 0 < n)
    {τ : ℝ≥0} {Φ : Lp ℝ 2 μ → Lp ℝ 2 μ} (hΦ : ContractingWith τ Φ)
    (W₁ W₂ : EuclideanSpace ℝ (Fin n)) :
    ‖onlineDrift μ H hH Φ W₁ - onlineDrift μ H hH Φ W₂‖ ≤
      (maxEig μ H hn * (1 + (τ : ℝ))) * ‖W₁ - W₂‖ := by
  let dVec := onlineDrift μ H hH Φ W₁ - onlineDrift μ H hH Φ W₂
  let v := W₁ - W₂
  have hmax_nonneg : 0 ≤ maxEig μ H hn :=
    le_trans ((posSemidef_autocorrMatrix hH).eigenvalues_nonneg ⟨0, hn⟩)
      (eigenvalues_le_maxEig μ H hn ⟨0, hn⟩)
  by_cases hd0 : dVec = 0
  · rw [show onlineDrift μ H hH Φ W₁ - onlineDrift μ H hH Φ W₂ = 0 from hd0, norm_zero]
    positivity
  have hd_pos : 0 < ‖dVec‖ := norm_pos_iff.mpr hd0
  have hsq : ‖dVec‖ ^ 2 ≤ (maxEig μ H hn * (1 + (τ : ℝ))) * ‖v‖ * ‖dVec‖ := by
    rw [← real_inner_self_eq_norm_sq, inner_onlineDrift_sub hH Φ dVec W₁ W₂,
      dotProduct_autocorrMatrix_mulVec_bilin hH dVec v, ← inner_sub_right]
    have hcs := real_inner_le_norm (linReadoutLp μ H hH dVec)
      (linReadoutLp μ H hH v - (Φ (linReadoutLp μ H hH W₁) - Φ (linReadoutLp μ H hH W₂)))
    have hlip :
        ‖Φ (linReadoutLp μ H hH W₁) - Φ (linReadoutLp μ H hH W₂)‖ ≤
          (τ : ℝ) * ‖linReadoutLp μ H hH v‖ := by
      have hsub : linReadoutLp μ H hH W₁ - linReadoutLp μ H hH W₂ = linReadoutLp μ H hH v :=
        (map_sub _ _ _).symm
      simpa only [dist_eq_norm, hsub] using
        hΦ.2.dist_le_mul (linReadoutLp μ H hH W₁) (linReadoutLp μ H hH W₂)
    have htri :
        ‖linReadoutLp μ H hH v - (Φ (linReadoutLp μ H hH W₁) - Φ (linReadoutLp μ H hH W₂))‖ ≤
          (1 + (τ : ℝ)) * ‖linReadoutLp μ H hH v‖ := by
      linarith [norm_sub_le (linReadoutLp μ H hH v)
        (Φ (linReadoutLp μ H hH W₁) - Φ (linReadoutLp μ H hH W₂))]
    have hd_bound := norm_linReadoutLp_le_sqrt_maxEig hH hn dVec
    have hv_bound := norm_linReadoutLp_le_sqrt_maxEig hH hn v
    calc inner ℝ (linReadoutLp μ H hH dVec)
            (linReadoutLp μ H hH v - (Φ (linReadoutLp μ H hH W₁) - Φ (linReadoutLp μ H hH W₂)))
        ≤ ‖linReadoutLp μ H hH dVec‖ * ((1 + (τ : ℝ)) * ‖linReadoutLp μ H hH v‖) :=
          hcs.trans (mul_le_mul_of_nonneg_left htri (norm_nonneg _))
      _ ≤ (Real.sqrt (maxEig μ H hn) * ‖dVec‖) *
            ((1 + (τ : ℝ)) * (Real.sqrt (maxEig μ H hn) * ‖v‖)) :=
          mul_le_mul hd_bound (mul_le_mul_of_nonneg_left hv_bound (by positivity))
            (by positivity) (by positivity)
      _ = (Real.sqrt (maxEig μ H hn)) ^ 2 * (1 + (τ : ℝ)) * ‖v‖ * ‖dVec‖ := by ring
      _ = (maxEig μ H hn * (1 + (τ : ℝ))) * ‖v‖ * ‖dVec‖ := by rw [Real.sq_sqrt hmax_nonneg]
  nlinarith

/-- For step size `0 < α < 2 * δ / L²` with `L = maxEig * (1 + τ)` and
`0 < δ ≤ (1 - τ) * minEig`, `onlineEulerStep` is a strict global contraction fixing `W*`. -/
theorem contractingWith_onlineEulerStep {μ : Measure (SeqSpace d)}
    {H : SeqSpace d → EuclideanSpace ℝ (Fin n)} (hH : MemLp H 2 μ) (hn : 0 < n)
    (hPos : (autocorrMatrix μ H).PosDef) {τ : ℝ≥0} {Φ : Lp ℝ 2 μ → Lp ℝ 2 μ}
    (hΦ : ContractingWith τ Φ) {δ α : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ (1 - (τ : ℝ)) * minEig μ H hn) (hα_pos : 0 < α)
    (hα_lt : α < 2 * δ / (maxEig μ H hn * (1 + (τ : ℝ))) ^ 2) :
    let L := maxEig μ H hn * (1 + (τ : ℝ))
    let q := 1 - α * (2 * δ - α * L ^ 2)
    let K : ℝ≥0 := ⟨Real.sqrt q, Real.sqrt_nonneg q⟩
    0 ≤ q ∧ q < 1 ∧
    ContractingWith K (onlineEulerStep μ H hH Φ α) ∧
    onlineEulerStep μ H hH Φ α (projectedBellmanFixedPoint μ H hH hPos hΦ) =
      projectedBellmanFixedPoint μ H hH hPos hΦ := by
  intro L q K
  have hL_pos : 0 < L := mul_pos (maxEig_pos hn hPos) (by positivity)
  have hδ_le_L : δ ≤ L := by
    have hmin_le := minEig_le_maxEig μ H hn
    have hτ_nn : (0 : ℝ) ≤ τ := τ.coe_nonneg
    have hmin_pos := minEig_pos hn hPos
    nlinarith
  have hq_nonneg : 0 ≤ q := by
    rw [show q = (1 - α * δ) ^ 2 + α ^ 2 * (L ^ 2 - δ ^ 2) by simp only [q]; ring]
    have hsq : 0 ≤ L ^ 2 - δ ^ 2 := by nlinarith
    positivity
  have hq_lt : q < 1 := by
    have hαL : α * L ^ 2 < 2 * δ := (lt_div_iff₀ (sq_pos_of_pos hL_pos)).mp hα_lt
    simp only [q]; nlinarith
  have hK_coe : (K : ℝ) = Real.sqrt q := rfl
  have hK_lt : K < 1 := by
    change (K : ℝ) < (1 : ℝ)
    rw [hK_coe, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hq_nonneg hq_lt
  have hlip : LipschitzWith K (onlineEulerStep μ H hH Φ α) := by
    refine LipschitzWith.of_dist_le_mul fun W₁ W₂ ↦ ?_
    rw [hK_coe, dist_eq_norm, dist_eq_norm, onlineEulerStep_apply, onlineEulerStep_apply]
    have hrearr :
        (W₁ - α • onlineDrift μ H hH Φ W₁) - (W₂ - α • onlineDrift μ H hH Φ W₂) =
          (W₁ - W₂) + α • (onlineDrift μ H hH Φ W₂ - onlineDrift μ H hH Φ W₁) := by
      rw [smul_sub]; abel
    rw [hrearr]
    have hsq :
        ‖(W₁ - W₂) + α • (onlineDrift μ H hH Φ W₂ - onlineDrift μ H hH Φ W₁)‖ ^ 2 ≤
          (Real.sqrt q * ‖W₁ - W₂‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hq_nonneg, norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg hα_pos.le, mul_pow]
      have hmono :
          inner ℝ (W₁ - W₂) (onlineDrift μ H hH Φ W₂ - onlineDrift μ H hH Φ W₁) ≤
            -δ * ‖W₁ - W₂‖ ^ 2 := by
        have hstrong := inner_onlineDrift_sub_le_strong hH hn hΦ W₁ W₂
        nlinarith [sq_nonneg ‖W₁ - W₂‖]
      have hdrift :
          ‖onlineDrift μ H hH Φ W₂ - onlineDrift μ H hH Φ W₁‖ ^ 2 ≤ L ^ 2 * ‖W₁ - W₂‖ ^ 2 := by
        rw [norm_sub_rev]
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_onlineDrift_sub_le hH hn hΦ W₁ W₂) 2
        rwa [mul_pow] at h2
      simp only [q]; nlinarith [sq_nonneg α]
    rw [← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    exact Real.sqrt_le_sqrt hsq
  have hfix :
      onlineEulerStep μ H hH Φ α (projectedBellmanFixedPoint μ H hH hPos hΦ) =
        projectedBellmanFixedPoint μ H hH hPos hΦ := by
    rw [onlineEulerStep_apply, onlineDrift_projectedBellmanFixedPoint hH hPos hΦ, smul_zero,
      sub_zero]
  exact ⟨hq_nonneg, hq_lt, ⟨hK_lt, hlip⟩, hfix⟩

/-- Single stochastic online Q-learning update step `(W_k, x_k) ↦ (W_{k+1}, x_{k+1})`. -/
noncomputable def onlineAlgorithmStep {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    (p : ESNParams n d) (α r : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (zAct : 𝒜 → EuclideanSpace ℝ (Fin d))
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  let maxNextQ : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun a ↦ inner ℝ state.1 (p.update state.2 (zAct a))
  (state.1 - (α * (inner ℝ state.1 state.2 - r - maxNextQ)) • state.2, p.update state.2 z)

/-- Definitional equation for `onlineAlgorithmStep`. -/
theorem onlineAlgorithmStep_def {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    (p : ESNParams n d) (α r : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (zAct : 𝒜 → EuclideanSpace ℝ (Fin d)) :
    onlineAlgorithmStep p α r z zAct =
      fun state ↦
        (state.1 - (α * (inner ℝ state.1 state.2 - r -
            Finset.univ.sup' Finset.univ_nonempty
              fun a ↦ inner ℝ state.1 (p.update state.2 (zAct a)))) • state.2,
          p.update state.2 z) := by rfl

@[simp]
lemma onlineAlgorithmStep_fst {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    (p : ESNParams n d) (α r : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (zAct : 𝒜 → EuclideanSpace ℝ (Fin d)) (W x : EuclideanSpace ℝ (Fin n)) :
    (onlineAlgorithmStep p α r z zAct (W, x)).1 =
      W - (α * (inner ℝ W x - r -
        Finset.univ.sup' Finset.univ_nonempty
          fun a ↦ inner ℝ W (p.update x (zAct a)))) • x := by rfl

@[simp]
lemma onlineAlgorithmStep_snd {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    (p : ESNParams n d) (α r : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (zAct : 𝒜 → EuclideanSpace ℝ (Fin d)) (W x : EuclideanSpace ℝ (Fin n)) :
    (onlineAlgorithmStep p α r z zAct (W, x)).2 = p.update x z := by rfl

/-- Multi-step rollout of the stochastic online Q-learning update over `ℓ` steps. -/
noncomputable def onlineAlgorithmRun {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    (p : ESNParams n d) (α r : ℕ → ℝ) (z : ℕ → EuclideanSpace ℝ (Fin d))
    (zAct : ℕ → 𝒜 → EuclideanSpace ℝ (Fin d))
    (init : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => init
  | k + 1 =>
      onlineAlgorithmStep p (α k) (r k) (z k) (zAct k) (onlineAlgorithmRun p α r z zAct init k)

@[simp]
lemma onlineAlgorithmRun_zero {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    (p : ESNParams n d) (α r : ℕ → ℝ) (z : ℕ → EuclideanSpace ℝ (Fin d))
    (zAct : ℕ → 𝒜 → EuclideanSpace ℝ (Fin d))
    (init : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    onlineAlgorithmRun p α r z zAct init 0 = init := by rfl

@[simp]
lemma onlineAlgorithmRun_succ {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    (p : ESNParams n d) (α r : ℕ → ℝ) (z : ℕ → EuclideanSpace ℝ (Fin d))
    (zAct : ℕ → 𝒜 → EuclideanSpace ℝ (Fin d))
    (init : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    onlineAlgorithmRun p α r z zAct init (k + 1) =
      onlineAlgorithmStep p (α k) (r k) (z k) (zAct k)
        (onlineAlgorithmRun p α r z zAct init k) := by rfl

/-! ### Repaired Central Limit Theorem for stationary i.i.d. processes -/

/-- For a stationary process, every integer power of `timeShift` is measure-preserving. -/
theorem measurePreserving_timeShift_zpow {μ : Measure (SeqSpace d)}
    (hstat : IsStationaryProcess μ) (m : ℤ) : MeasurePreserving (timeShift d ^ m) μ μ := by
  have hmp : MeasurePreserving (timeShift d) μ μ := isStationaryProcess_iff.mp hstat
  let e : SeqSpace d ≃ᵐ SeqSpace d := (timeShift d).toMeasurableEquiv
  have he : MeasurePreserving e μ μ := hmp
  have hsymm : MeasurePreserving (timeShift d).symm μ μ := he.symm
  induction m using Int.induction_on with
  | zero =>
    have h0 : ⇑(timeShift d ^ (0 : ℤ)) = id := by
      funext z j; simp only [timeShift_zpow_apply, add_zero, id_eq]
    rw [h0]; exact MeasurePreserving.id μ
  | succ k ih =>
    have hcomp : ⇑(timeShift d ^ ((k : ℤ) + 1)) = ⇑(timeShift d) ∘ ⇑(timeShift d ^ (k : ℤ)) := by
      funext z j
      simp only [Function.comp_apply, timeShift_apply, timeShift_zpow_apply]
      congr 1; ring
    rw [hcomp]; exact hmp.comp ih
  | pred k ih =>
    have hcomp :
        ⇑(timeShift d ^ (-(k : ℤ) - 1)) = ⇑(timeShift d).symm ∘ ⇑(timeShift d ^ (-(k : ℤ))) := by
      funext z j
      simp only [Function.comp_apply, timeShift_symm_apply, timeShift_zpow_apply]
      congr 1; ring
    rw [hcomp]; exact hsymm.comp ih

/-- Every coordinate marginal `z ↦ z m` of a stationary process has the same law as `z ↦ z 0`. -/
theorem identDistrib_eval_of_isStationaryProcess {μ : Measure (SeqSpace d)}
    (hstat : IsStationaryProcess μ) (m : ℤ) :
    IdentDistrib (fun z : SeqSpace d ↦ z m) (fun z : SeqSpace d ↦ z 0) μ μ := by
  have hmp := measurePreserving_timeShift_zpow hstat m
  have hcomp : (fun z : SeqSpace d ↦ z m) = (fun z : SeqSpace d ↦ z 0) ∘ ⇑(timeShift d ^ m) := by
    funext z; simp only [Function.comp_apply, timeShift_zpow_apply, zero_add]
  refine ⟨(measurable_pi_apply m).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
  rw [hcomp, ← Measure.map_map (measurable_pi_apply 0) hmp.measurable, hmp.map_eq]

/-- Repaired multivariate Central Limit Theorem for stationary i.i.d. square-integrable processes
on `(ℝ^d)^ℤ`: the centered `1/√ℓ`-normalized partial sums converge in distribution
(`TendstoInDistribution`) to a centered multivariate Gaussian with covariance matrix
`S = TauCeti.covMatrix (μ.map (fun z ↦ z 0))`.

Note: the literal source statement for arbitrary stationary ergodic processes and arbitrary Borel
sets is false in general and is refuted in `Counterexamples.lean` and `CLTCounterexamples.lean`
(see `README.md`, `## Formalization Notes`). -/
theorem stationary_iid_multivariate_clt {μ : Measure (SeqSpace d)} [IsProbabilityMeasure μ]
    (hstat : IsStationaryProcess μ)
    (hindep : iIndepFun (fun k : ℤ ↦ fun z : SeqSpace d ↦ z k) μ)
    (hLp : MemLp (fun z : SeqSpace d ↦ z 0) 2 μ) (i : ℤ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z
      (multivariateGaussian 0 (TauCeti.covMatrix (μ.map fun z : SeqSpace d ↦ z 0))) P') :
    TendstoInDistribution
      (fun (ℓ : ℕ) (z : SeqSpace d) ↦
        (Real.sqrt (ℓ : ℝ))⁻¹ •
          ∑ k ∈ Finset.range ℓ, (z (i + (k : ℤ)) - ∫ z', z' i ∂μ))
      atTop Z (fun _ ↦ μ) P' := by
  let X : ℕ → SeqSpace d → EuclideanSpace ℝ (Fin d) := fun k z ↦ z (i + (k : ℤ))
  have hX_indep : iIndepFun X μ :=
    hindep.precomp (g := fun k : ℕ ↦ i + (k : ℤ)) fun k₁ k₂ h ↦ by dsimp at h; omega
  have hX0_ident : IdentDistrib (X 0) (fun z : SeqSpace d ↦ z 0) μ μ := by
    simpa only [X, Nat.cast_zero, add_zero] using identDistrib_eval_of_isStationaryProcess hstat i
  have hX_ident : ∀ k : ℕ, IdentDistrib (X k) (X 0) μ μ := fun k ↦
    (identDistrib_eval_of_isStationaryProcess hstat (i + (k : ℤ))).trans hX0_ident.symm
  have hX0_Lp : MemLp (X 0) 2 μ := hX0_ident.memLp_iff.mpr hLp
  have hZ' : HasLaw Z (multivariateGaussian 0 (TauCeti.covMatrix (μ.map (X 0)))) P' := by
    rwa [hX0_ident.map_eq]
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hX_indep hX_ident hX0_Lp hZ'
  have hfun :
      (fun (ℓ : ℕ) (z : SeqSpace d) ↦
        (Real.sqrt (ℓ : ℝ))⁻¹ •
          (∑ k ∈ Finset.range ℓ, X k z - (ℓ : ℝ) • ∫ z', X 0 z' ∂μ)) =
      fun (ℓ : ℕ) (z : SeqSpace d) ↦
        (Real.sqrt (ℓ : ℝ))⁻¹ •
          ∑ k ∈ Finset.range ℓ, (z (i + (k : ℤ)) - ∫ z', z' i ∂μ) := by
    ext ℓ z j
    simp only [X, Nat.cast_zero, add_zero, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ ℓ]
  rwa [hfun] at hclt

/-- Existential form of the repaired multivariate Central Limit Theorem: there exists a symmetric
positive-semidefinite covariance matrix `S` such that for every shift index `i : ℤ`, normalized
centered partial sums converge in distribution to `multivariateGaussian 0 S`. -/
theorem exists_covMatrix_stationary_iid_multivariate_clt {μ : Measure (SeqSpace d)}
    [IsProbabilityMeasure μ] (hstat : IsStationaryProcess μ)
    (hindep : iIndepFun (fun k : ℤ ↦ fun z : SeqSpace d ↦ z k) μ)
    (hLp : MemLp (fun z : SeqSpace d ↦ z 0) 2 μ) :
    ∃ S : Matrix (Fin d) (Fin d) ℝ, S.PosSemidef ∧
      ∀ i : ℤ, TendstoInDistribution
        (fun (ℓ : ℕ) (z : SeqSpace d) ↦
          (Real.sqrt (ℓ : ℝ))⁻¹ •
            ∑ k ∈ Finset.range ℓ, (z (i + (k : ℤ)) - ∫ z', z' i ∂μ))
        atTop id (fun _ ↦ μ) (multivariateGaussian 0 S) :=
  ⟨TauCeti.covMatrix (μ.map fun z : SeqSpace d ↦ z 0), posSemidef_covMatrix_map hLp,
    fun i ↦ stationary_iid_multivariate_clt hstat hindep hLp i HasLaw.id⟩

/-! ### Repaired Central Limit Theorems for stationary `m`-dependent and `α`-mixing processes -/

/-- Repaired multivariate Central Limit Theorem for stationary `m`-dependent square-integrable
processes on `(ℝ^d)^ℤ`: the centered `1/√ℓ`-normalized partial sums converge in distribution
(`TendstoInDistribution`) to a centered multivariate Gaussian with truncated long-run covariance
matrix `S_{a,b} = ∑_{r=-m}^m Cov_μ(Z_{r,a}, Z_{0,b})` (allowing singular `S`). -/
theorem stationary_mDependent_multivariate_clt {μ : Measure (SeqSpace d)}
    [IsProbabilityMeasure μ] (hstat : IsStationaryProcess μ) {m : ℕ}
    (hmdep : IsMDependentProcess (fun k : ℤ ↦ fun z : SeqSpace d ↦ z k) μ m)
    (hLp : MemLp (fun z : SeqSpace d ↦ z 0) 2 μ) (i : ℤ)
    (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : ∀ a b : Fin d,
      S a b = ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        cov[fun z : SeqSpace d ↦ z r a, fun z : SeqSpace d ↦ z 0 b; μ])
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    TendstoInDistribution
      (fun (ℓ : ℕ) (z : SeqSpace d) ↦
        (Real.sqrt (ℓ : ℝ))⁻¹ •
          ∑ k ∈ Finset.range ℓ, (z (i + (k : ℤ)) - ∫ z', z' i ∂μ))
      atTop Z (fun _ ↦ μ) P' := by
  let c : EuclideanSpace ℝ (Fin d) := ∫ z', z' i ∂μ
  let X : ℤ → SeqSpace d → EuclideanSpace ℝ (Fin d) := fun t z ↦ z (i + t - 1) - c
  have hX_stat := isIntStationaryProcess_shifted_centered hstat i c
  have hX_mdep := isMDependentProcess_shifted_centered hmdep i c
  have hX0_ident : IdentDistrib (fun z : SeqSpace d ↦ z (i + (0 : ℤ) - 1))
      (fun z : SeqSpace d ↦ z 0) μ μ :=
    identDistrib_eval_of_isStationaryProcess hstat (i + 0 - 1)
  have hX_Lp : MemLp (X 0) 2 μ :=
    (hX0_ident.memLp_iff.mpr hLp).sub (memLp_const c)
  have hX_mean : ∫ z, X 0 z ∂μ = 0 := by
    have hi_ident := identDistrib_eval_of_isStationaryProcess hstat i
    have hint : Integrable (fun z : SeqSpace d ↦ z (i + (0 : ℤ) - 1)) μ :=
      (hX0_ident.memLp_iff.mpr hLp).integrable one_le_two
    rw [show (fun z : SeqSpace d ↦ X 0 z) = fun z ↦ z (i + (0 : ℤ) - 1) - c from rfl,
      integral_sub hint (integrable_const c)]
    simp only [integral_const, probReal_univ, one_smul]
    rw [hX0_ident.integral_eq, ← hi_ident.integral_eq, sub_self]
  have hS' : ∀ a b : Fin d,
      S a b = ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        cov[fun z : SeqSpace d ↦ X r z a, fun z : SeqSpace d ↦ X 0 z b; μ] := fun a b ↦ by
    rw [hS a b]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact (cov_shifted_centered_eq hstat hLp i r c a b).symm
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_Icc_of_isMDependentProcess
    hX_stat hX_mdep hX_Lp hX_mean S hS' hZ
  have hfun :
      (fun (ℓ : ℕ) (z : SeqSpace d) ↦
        (Real.sqrt (ℓ : ℝ))⁻¹ • ∑ t ∈ Finset.Icc (1 : ℤ) (ℓ : ℤ), X t z) =
      fun (ℓ : ℕ) (z : SeqSpace d) ↦
        (Real.sqrt (ℓ : ℝ))⁻¹ •
          ∑ k ∈ Finset.range ℓ, (z (i + (k : ℤ)) - ∫ z', z' i ∂μ) := by
    ext ℓ z j
    simp only [X, c, sum_Icc_shifted_centered_eq_sum_range]
  rwa [hfun] at hclt

/-- Existential form of the repaired multivariate Central Limit Theorem for stationary
`m`-dependent `L²` processes: there exists a symmetric positive-semidefinite covariance matrix `S`
such that for every shift index `i : ℤ`, normalized centered partial sums converge in distribution
to `multivariateGaussian 0 S`. -/
theorem exists_covMatrix_stationary_mDependent_multivariate_clt {μ : Measure (SeqSpace d)}
    [IsProbabilityMeasure μ] (hstat : IsStationaryProcess μ) {m : ℕ}
    (hmdep : IsMDependentProcess (fun k : ℤ ↦ fun z : SeqSpace d ↦ z k) μ m)
    (hLp : MemLp (fun z : SeqSpace d ↦ z 0) 2 μ) :
    ∃ S : Matrix (Fin d) (Fin d) ℝ, S.PosSemidef ∧
      ∀ i : ℤ, TendstoInDistribution
        (fun (ℓ : ℕ) (z : SeqSpace d) ↦
          (Real.sqrt (ℓ : ℝ))⁻¹ •
            ∑ k ∈ Finset.range ℓ, (z (i + (k : ℤ)) - ∫ z', z' i ∂μ))
        atTop id (fun _ ↦ μ) (multivariateGaussian 0 S) := by
  let S : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b ↦
    ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      cov[fun z : SeqSpace d ↦ z r a, fun z : SeqSpace d ↦ z 0 b; μ]
  have hS : ∀ a b : Fin d,
      S a b = ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        cov[fun z : SeqSpace d ↦ z r a, fun z : SeqSpace d ↦ z 0 b; μ] := fun _ _ ↦ rfl
  have hX_stat := isIntStationaryProcess_shifted_centered hstat 1 0
  have hX_stat' : IsIntStationaryProcess (fun k : ℤ ↦ fun z : SeqSpace d ↦ z k) μ := by
    simpa only [add_sub_cancel_right, sub_zero, add_comm (1 : ℤ)] using hX_stat
  have hS_psd : S.PosSemidef :=
    posSemidef_sum_cov_Icc_of_isMDependentProcess hX_stat' hmdep hLp S hS
  exact ⟨S, hS_psd, fun i ↦
    stationary_mDependent_multivariate_clt hstat hmdep hLp i S hS HasLaw.id⟩

/-- Long-run covariance matrix `S` for a stationary strongly mixing process on `(ℝ^d)^ℤ`, with
entries
`Cov(Z_{0,a}, Z_{0,b}) + ∑_{k ≥ 1} Cov(Z_{0,a}, Z_{k,b}) + ∑_{k ≥ 1} Cov(Z_{0,b}, Z_{k,a})`. -/
@[expose] noncomputable def alphaMixingCovMatrix
    (μ : Measure (SeqSpace d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦
    cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z 0 b; μ] +
      ∑' k : ℕ, cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z ((k : ℤ) + 1) b; μ] +
      ∑' k : ℕ, cov[fun z : SeqSpace d ↦ z 0 b, fun z : SeqSpace d ↦ z ((k : ℤ) + 1) a; μ]

/-- Definitional equation for `alphaMixingCovMatrix`. -/
theorem alphaMixingCovMatrix_def (μ : Measure (SeqSpace d)) :
    alphaMixingCovMatrix μ = Matrix.of fun a b ↦
      cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z 0 b; μ] +
        ∑' k : ℕ, cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z ((k : ℤ) + 1) b; μ] +
        ∑' k : ℕ, cov[fun z : SeqSpace d ↦ z 0 b, fun z : SeqSpace d ↦ z ((k : ℤ) + 1) a; μ] :=
  rfl

@[simp]
lemma alphaMixingCovMatrix_apply (μ : Measure (SeqSpace d)) (a b : Fin d) :
    alphaMixingCovMatrix μ a b =
      cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z 0 b; μ] +
        ∑' k : ℕ, cov[fun z : SeqSpace d ↦ z 0 a, fun z : SeqSpace d ↦ z ((k : ℤ) + 1) b; μ] +
        ∑' k : ℕ, cov[fun z : SeqSpace d ↦ z 0 b, fun z : SeqSpace d ↦ z ((k : ℤ) + 1) a; μ] :=
  rfl

/-- For a stationary `L¹²(μ)` process on `(ℝ^d)^ℤ` with strong mixing rate `α(n) = O(n⁻⁵)`,
the long-run covariance matrix `alphaMixingCovMatrix μ` is symmetric positive semidefinite. -/
theorem posSemidef_alphaMixingCovMatrix {μ : Measure (SeqSpace d)} [IsProbabilityMeasure μ]
    (hstat : IsStationaryProcess μ) (hLp12 : MemLp (fun z : SeqSpace d ↦ z 0) 12 μ)
    (hα : (processAlphaMixing (fun k : ℤ ↦ fun z : SeqSpace d ↦ z k) μ) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ)) :
    (alphaMixingCovMatrix μ).PosSemidef :=
  posSemidef_alphaMixingCovMatrix_aux hstat hLp12 hα (alphaMixingCovMatrix μ)
    (alphaMixingCovMatrix_apply μ)

/-- Repaired multivariate Central Limit Theorem for stationary strongly mixing (`α`-mixing)
processes on `(ℝ^d)^ℤ` with `L¹²(μ)` marginals and polynomial mixing rate `α(n) = O(n⁻⁵)`:
the centered `1/√ℓ`-normalized partial sums converge in distribution (`TendstoInDistribution`)
to a centered multivariate Gaussian with long-run covariance matrix `alphaMixingCovMatrix μ`. -/
theorem stationary_alphaMixing_multivariate_clt {μ : Measure (SeqSpace d)}
    [IsProbabilityMeasure μ] (hstat : IsStationaryProcess μ)
    (hLp12 : MemLp (fun z : SeqSpace d ↦ z 0) 12 μ)
    (hα : (processAlphaMixing (fun k : ℤ ↦ fun z : SeqSpace d ↦ z k) μ) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ)) (i : ℤ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z (multivariateGaussian 0 (alphaMixingCovMatrix μ)) P') :
    TendstoInDistribution
      (fun (ℓ : ℕ) (z : SeqSpace d) ↦
        (Real.sqrt (ℓ : ℝ))⁻¹ •
          ∑ k ∈ Finset.range ℓ, (z (i + (k : ℤ)) - ∫ z', z' i ∂μ))
      atTop Z (fun _ ↦ μ) P' := by
  have hS_psd := posSemidef_alphaMixingCovMatrix hstat hLp12 hα
  have hmeas : ∀ ℓ : ℕ,
      AEMeasurable (fun z : SeqSpace d ↦
        (Real.sqrt (ℓ : ℝ))⁻¹ •
          ∑ k ∈ Finset.range ℓ, (z (i + (k : ℤ)) - ∫ z', z' i ∂μ)) μ := fun ℓ ↦ by
    have hsum :
        Measurable (fun z : SeqSpace d ↦
          ∑ k ∈ Finset.range ℓ, (z (i + (k : ℤ)) - ∫ z', z' i ∂μ)) :=
      Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply (i + (k : ℤ))).sub measurable_const
    exact (measurable_const_smul _).comp hsum |>.aemeasurable
  rw [tendstoInDistribution_multivariateGaussian_iff hS_psd hmeas hZ]
  intro u
  have h1d := tendstoInDistribution_shiftedInnerProcess_of_alphaMixing hstat hLp12 hα
    (alphaMixingCovMatrix μ) (alphaMixingCovMatrix_apply μ) hS_psd i u
  have hpt :
      (fun (ℓ : ℕ) (z : SeqSpace d) ↦
        (Real.sqrt (ℓ : ℝ))⁻¹ * ∑ k ∈ Finset.range ℓ, shiftedInnerProcess μ i u k z) =
      fun (ℓ : ℕ) (z : SeqSpace d) ↦
        inner ℝ ((Real.sqrt (ℓ : ℝ))⁻¹ •
          ∑ k ∈ Finset.range ℓ, (z (i + (k : ℤ)) - ∫ z', z' i ∂μ)) u := by
    ext ℓ z
    simp only [shiftedInnerProcess_apply, real_inner_smul_left, sum_inner]
  simpa only [inner_zero_left, hpt] using h1d

/-- Existential form of the repaired multivariate Central Limit Theorem for stationary `α`-mixing
processes (`α(n) = O(n⁻⁵)`, `L¹²`): there exists a symmetric positive-semidefinite covariance matrix
`S` such that for every shift index `i : ℤ`, normalized centered partial sums converge in
distribution to `multivariateGaussian 0 S`. -/
theorem exists_covMatrix_stationary_alphaMixing_multivariate_clt {μ : Measure (SeqSpace d)}
    [IsProbabilityMeasure μ] (hstat : IsStationaryProcess μ)
    (hLp12 : MemLp (fun z : SeqSpace d ↦ z 0) 12 μ)
    (hα : (processAlphaMixing (fun k : ℤ ↦ fun z : SeqSpace d ↦ z k) μ) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ)) :
    ∃ S : Matrix (Fin d) (Fin d) ℝ, S.PosSemidef ∧
      ∀ i : ℤ, TendstoInDistribution
        (fun (ℓ : ℕ) (z : SeqSpace d) ↦
          (Real.sqrt (ℓ : ℝ))⁻¹ •
            ∑ k ∈ Finset.range ℓ, (z (i + (k : ℤ)) - ∫ z', z' i ∂μ))
        atTop id (fun _ ↦ μ) (multivariateGaussian 0 S) :=
  ⟨alphaMixingCovMatrix μ, posSemidef_alphaMixingCovMatrix hstat hLp12 hα,
    fun i ↦ stationary_alphaMixing_multivariate_clt hstat hLp12 hα i HasLaw.id⟩

end

end Papers.arxiv_2102_06258
