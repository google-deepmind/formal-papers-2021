module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viswanathan Ramachandran, Gabriele Liga,
   Astrid Barreiro, Alex Alvarado, "Capacity Region Bounds for the K user Dispersive Nonlinear
   Optical WDM Channel with Peak Power Constraints", arXiv:2110.09405 (v3),
   https://arxiv.org/abs/2110.09405. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09405.OperationalCapacity
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import TauCeti.Analysis.Matrix.PosSemidef.Determinant
public import TauCeti.Probability.Moments.Covariance
public import TauCeti.Probability.Distributions.Gaussian.Moments

import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

/-!
# Optimal Interferer Lemma and Quadrature Covariance Entropy Bound

Formalization of Lemma 1,
Appendix A (`\label{app:lem:genieK}`, Fig. `\ref{fig:lem1}`), and the single-symbol quadrature
covariance trace/determinant bound (`\label{eq:Kvar1}`–`\label{eq:Kvar2}`) and
Gaussian max-entropy bound (`\label{eq:convKg}` step `(j)`) of Ramachandran, Liga, Barreiro, and
Alvarado (`arXiv:2110.09405v3`), in Lean with standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2110_09405.slidingWindow`, `Papers.arxiv_2110_09405.slidingWindow_three_one`,
  `Papers.arxiv_2110_09405.interfererWeightedSum`,
  `Papers.arxiv_2110_09405.interfererWeightedSum_le_sup_slidingWindow`,
  `Papers.arxiv_2110_09405.interfererWeightedSum_le_of_satisfiesPeakPower`,
  `Papers.arxiv_2110_09405.nliPhaseShift_le_max`,
  `Papers.arxiv_2110_09405.interfererWeightedSum_eq_of_constAmp`,
  `Papers.arxiv_2110_09405.nliPhaseShift_eq_max_of_constAmp`.
- `Papers.arxiv_2110_09405.complexToEuclidean2`,
  `Papers.arxiv_2110_09405.wdmSingleOutputEuclideanLaw`,
  `Papers.arxiv_2110_09405.integral_id_wdmSingleOutputEuclideanLaw`,
  `Papers.arxiv_2110_09405.covMatrix_wdmSingleOutputEuclideanLaw`,
  `Papers.arxiv_2110_09405.posDef_covMatrix_wdmSingleOutputEuclideanLaw`,
  `Papers.arxiv_2110_09405.trace_covMatrix_wdmSingleOutputEuclideanLaw_le`,
  `Papers.arxiv_2110_09405.det_covMatrix_wdmSingleOutputEuclideanLaw_le`,
  `Papers.arxiv_2110_09405.multivariateDiffEntropy_wdmSingleOutputEuclideanLaw_le`.

## Source correspondence

From `arxiv.tex` (`arXiv:2110.09405v3`): Lemma 1 and Appendix A
(`fig_lem1.tikz`, eqs. `\label{eq:lemineq1}`–`\label{eq:lemineq2}`); Appendix B eqs.
(`\label{eq:Kvar1}`–`\label{eq:Kvar2}`, and `\label{eq:convKg}` step `(j)`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2110_09405

/-! ### Lemma 1 and Appendix A: Sliding-window optimal interferer bound -/

section OptimalInterfererLemma

/-- Discrete sliding index window `J_l = {l - M, ..., l + M}` around slot `l`. -/
def slidingWindow (l M : ℕ) : Finset ℕ :=
  Finset.Icc (l - M) (l + M)

/-- Definitional unfolding of `slidingWindow`. -/
theorem slidingWindow_def (l M : ℕ) :
    slidingWindow l M = Finset.Icc (l - M) (l + M) := by rfl

/-- Membership characterization for `slidingWindow`. -/
@[simp, grind =]
theorem mem_slidingWindow_iff (l M j : ℕ) :
    j ∈ slidingWindow l M ↔ l - M ≤ j ∧ j ≤ l + M := by
  simp [slidingWindow_def]

/-- The center index `l` always belongs to `slidingWindow l M`. -/
theorem self_mem_slidingWindow (l M : ℕ) : l ∈ slidingWindow l M := by simp

/-- Concrete sliding window `J_3 = {2, 3, 4}` for `l = 3`, `M = 1`. -/
theorem slidingWindow_three_one :
    slidingWindow 3 1 = ({2, 3, 4} : Finset ℕ) := by decide

/-- Single-interferer weighted NLI power sum
`∑ m ∈ memoryWindow M, c_{k,w}^m * |x_w[i - m]|^2` acting on user `k` at slot `i`. -/
def interfererWeightedSum (params : WDMChannelParams) {n : ℕ} (x : Fin n → ℂ)
    (k w : Fin params.numUsers) (i : Fin n) : ℝ :=
  ∑ m ∈ memoryWindow params.memoryLength,
    params.coeff k w m * Complex.normSq (zeroPadSymbol x ((i : ℤ) - m))

/-- Definitional unfolding of `interfererWeightedSum`. -/
theorem interfererWeightedSum_def (params : WDMChannelParams) {n : ℕ} (x : Fin n → ℂ)
    (k w : Fin params.numUsers) (i : Fin n) :
    interfererWeightedSum params x k w i =
      ∑ m ∈ memoryWindow params.memoryLength,
        params.coeff k w m * Complex.normSq (zeroPadSymbol x ((i : ℤ) - m)) := by rfl

/-- Nonnegativity of `interfererWeightedSum`. -/
theorem interfererWeightedSum_nonneg (params : WDMChannelParams) {n : ℕ} (x : Fin n → ℂ)
    (k w : Fin params.numUsers) (i : Fin n) :
    0 ≤ interfererWeightedSum params x k w i :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (params.coeff_nonneg k w m) (Complex.normSq_nonneg _)

/-- Total nonlinear phase shift `nliPhaseShift` decomposes as the sum of single-interferer
weighted sums across `interfererSet`. -/
theorem nliPhaseShift_eq_sum_interfererWeightedSum (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) (k : Fin params.numUsers) (i : Fin n) :
    nliPhaseShift params x k i =
      ∑ w ∈ interfererSet params.numUsers k, interfererWeightedSum params (x w) k w i := by
  rw [nliPhaseShift_def, Finset.sum_comm]; rfl

/-- Appendix A eq.: at interior slots `M ≤ i` with `i + M < n`,
`interfererWeightedSum` is bounded by the sliding-window maximum symbol power times the
coefficient sum. -/
theorem interfererWeightedSum_le_sup_slidingWindow (params : WDMChannelParams) {n : ℕ}
    (x : Fin n → ℂ) (k w : Fin params.numUsers) (i : Fin n)
    (hi₁ : params.memoryLength ≤ i.1) (hi₂ : i.1 + params.memoryLength < n) :
    interfererWeightedSum params x k w i ≤
      ((Finset.univ.filter fun j : Fin n ↦
          j.1 ∈ slidingWindow i.1 params.memoryLength).sup'
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, self_mem_slidingWindow i.1 _⟩⟩
        fun j ↦ Complex.normSq (x j)) *
        ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m := by
  let J : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ j.1 ∈ slidingWindow i.1 params.memoryLength
  rw [interfererWeightedSum_def, mul_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  rw [mem_memoryWindow_iff] at hm
  let j : Fin n := ⟨((i.1 : ℤ) - m).toNat, (Int.toNat_lt (by omega)).mpr (by omega)⟩
  have hj_mem : j ∈ J := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, (mem_slidingWindow_iff _ _ _).mpr ?_⟩
    dsimp [j]; omega
  refine mul_le_mul_of_nonneg_left ?_ (params.coeff_nonneg k w m)
  rw [zeroPadSymbol_sub_of_mem x hi₁ hi₂ ((mem_memoryWindow_iff _ _).mpr hm)]
  exact Finset.le_sup' (fun u : Fin n ↦ Complex.normSq (x u)) hj_mem

/-- Appendix A eq.: maximum symbol power over any nonempty sliding
window is bounded by `P` under `SatisfiesPeakPower P x`. -/
theorem sup_slidingWindow_le_of_satisfiesPeakPower {n M : ℕ} {P : ℝ} {x : Fin n → ℂ}
    (hx : SatisfiesPeakPower P x) (i : Fin n) :
    ((Finset.univ.filter fun j : Fin n ↦ j.1 ∈ slidingWindow i.1 M).sup'
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, self_mem_slidingWindow i.1 M⟩⟩
      fun j ↦ Complex.normSq (x j)) ≤ P :=
  Finset.sup'_le _ _ fun j _ ↦ hx j

private lemma normSq_zeroPadSymbol_le {n : ℕ} {P : ℝ} (hP : 0 ≤ P) {x : Fin n → ℂ}
    (hx : SatisfiesPeakPower P x) (idx : ℤ) :
    Complex.normSq (zeroPadSymbol x idx) ≤ P := by
  rw [zeroPadSymbol_def]; split_ifs <;> [exact hx _; simpa using hP]

/-- Lemma 1 eq. for a single interferer `w`, valid for all symbol slots
`i : Fin n` (both interior and zero-padded boundary slots). -/
theorem interfererWeightedSum_le_of_satisfiesPeakPower (params : WDMChannelParams) {n : ℕ}
    {x : Fin n → ℂ} {k w : Fin params.numUsers}
    (hx : SatisfiesPeakPower (params.peakPower w) x) (i : Fin n) :
    interfererWeightedSum params x k w i ≤
      params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m := by
  rw [interfererWeightedSum_def, mul_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (params.coeff_nonneg k w m)
  exact normSq_zeroPadSymbol_le (params.peakPower_nonneg w) hx ((i : ℤ) - m)

/-- Global peak-power upper bound on `nliPhaseShift` for every slot `i : Fin n`. -/
theorem nliPhaseShift_le_max (params : WDMChannelParams) {n : ℕ}
    {x : Fin params.numUsers → Fin n → ℂ} {k : Fin params.numUsers}
    (hx : ∀ w ∈ interfererSet params.numUsers k, SatisfiesPeakPower (params.peakPower w) (x w))
    (i : Fin n) :
    nliPhaseShift params x k i ≤
      ∑ w ∈ interfererSet params.numUsers k,
        params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m := by
  rw [nliPhaseShift_eq_sum_interfererWeightedSum]
  exact Finset.sum_le_sum fun w hw ↦
    interfererWeightedSum_le_of_satisfiesPeakPower params (hx w hw) i

/-- Constant-amplitude equality for `interfererWeightedSum` at interior
slots `M ≤ i` and `i + M < n`. -/
theorem interfererWeightedSum_eq_of_constAmp (params : WDMChannelParams) {n : ℕ}
    {x : Fin n → ℂ} {k w : Fin params.numUsers} (i : Fin n)
    (hi₁ : params.memoryLength ≤ i.1) (hi₂ : i.1 + params.memoryLength < n)
    (hx : ∀ j : Fin n, Complex.normSq (x j) = params.peakPower w) :
    interfererWeightedSum params x k w i =
      params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m := by
  rw [interfererWeightedSum_def, mul_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [zeroPadSymbol_sub_of_mem x hi₁ hi₂ hm, hx]

/-- Constant-amplitude equality for `nliPhaseShift` at interior slots
`M ≤ i` and `i + M < n`. -/
theorem nliPhaseShift_eq_max_of_constAmp (params : WDMChannelParams) {n : ℕ}
    {x : Fin params.numUsers → Fin n → ℂ} {k : Fin params.numUsers} (i : Fin n)
    (hi₁ : params.memoryLength ≤ i.1) (hi₂ : i.1 + params.memoryLength < n)
    (hx : ∀ w ∈ interfererSet params.numUsers k, ∀ j : Fin n,
      Complex.normSq (x w j) = params.peakPower w) :
    nliPhaseShift params x k i =
      ∑ w ∈ interfererSet params.numUsers k,
        params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m := by
  rw [nliPhaseShift_eq_sum_interfererWeightedSum]
  exact Finset.sum_congr rfl fun w hw ↦
    interfererWeightedSum_eq_of_constAmp params i hi₁ hi₂ (hx w hw)

end OptimalInterfererLemma

/-! ### Quadrature representation, covariance determinant bound, and max-entropy -/

section QuadratureMaxEntropy

/-- Canonical real linear isometry equivalence identifying `ℂ` with `EuclideanSpace ℝ (Fin 2)` via
`z ↦ (z.re, z.im)`. -/
def complexToEuclidean2 : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.re, z.im]
  invFun v := ⟨v 0, v 1⟩
  left_inv z := by apply Complex.ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' z₁ z₂ := by ext i; fin_cases i <;> simp
  map_smul' c z := by ext i; fin_cases i <;> simp
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
    simp [Fin.sum_univ_two, sq]

/-- Definitional unfolding of `complexToEuclidean2`. -/
theorem complexToEuclidean2_def (z : ℂ) :
    complexToEuclidean2 z = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.re, z.im] := by rfl

/-- Coordinate `0` (in-phase real part) of `complexToEuclidean2 z`. -/
@[simp, grind =]
theorem complexToEuclidean2_apply_zero (z : ℂ) : complexToEuclidean2 z 0 = z.re := by rfl

/-- Coordinate `1` (quadrature imaginary part) of `complexToEuclidean2 z`. -/
@[simp, grind =]
theorem complexToEuclidean2_apply_one (z : ℂ) : complexToEuclidean2 z 1 = z.im := by rfl

/-- Evaluation of `complexToEuclidean2.symm` on `v : EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem complexToEuclidean2_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    complexToEuclidean2.symm v = ⟨v 0, v 1⟩ := by rfl

/-- Squared Euclidean norm under `complexToEuclidean2` equals `Complex.normSq`. -/
theorem norm_sq_complexToEuclidean2 (z : ℂ) :
    ‖complexToEuclidean2 z‖ ^ 2 = Complex.normSq z := by
  rw [complexToEuclidean2.norm_map, Complex.normSq_eq_norm_sq]

/-- Single-symbol quadrature channel output law on `EuclideanSpace ℝ (Fin 2)` for user `k` with
input distribution `μX` and fixed XPM phase shift `φ` (`\label{eq:Kvar1}`–`\label{eq:Kvar2}`). -/
def wdmSingleOutputEuclideanLaw (params : WDMChannelParams) (k : Fin params.numUsers) (φ : ℝ)
    (μX : Measure ℂ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (μX.prod (wdmNoiseMeasure params k)).map
    fun p : ℂ × ℂ ↦ complexToEuclidean2 (p.1 * (1 + Complex.I * (φ : ℂ)) + p.2)

/-- Definitional unfolding of `wdmSingleOutputEuclideanLaw`. -/
theorem wdmSingleOutputEuclideanLaw_def (params : WDMChannelParams) (k : Fin params.numUsers)
    (φ : ℝ) (μX : Measure ℂ) :
    wdmSingleOutputEuclideanLaw params k φ μX =
      (μX.prod (wdmNoiseMeasure params k)).map
        fun p : ℂ × ℂ ↦ complexToEuclidean2 (p.1 * (1 + Complex.I * (φ : ℂ)) + p.2) := by rfl

/-- In-phase quadrature formula:
`Re(x * (1 + j * φ) + n) = Re(x) - φ * Im(x) + Re(n)`. -/
theorem wdmSingleOutput_quadrature_re (φ : ℝ) (x n₀ : ℂ) :
    complexToEuclidean2 (x * (1 + Complex.I * (φ : ℂ)) + n₀) 0 =
      x.re - φ * x.im + n₀.re := by
  simp [Complex.mul_re]; ring

/-- Quadrature-phase formula:
`Im(x * (1 + j * φ) + n) = Im(x) + φ * Re(x) + Im(n)`. -/
theorem wdmSingleOutput_quadrature_im (φ : ℝ) (x n₀ : ℂ) :
    complexToEuclidean2 (x * (1 + Complex.I * (φ : ℂ)) + n₀) 1 =
      x.im + φ * x.re + n₀.im := by
  simp [Complex.mul_im]; ring

private lemma normSq_mul_one_add_I_mul (z : ℂ) (φ : ℝ) :
    Complex.normSq (z * (1 + Complex.I * (φ : ℂ))) = Complex.normSq z * (1 + φ ^ 2) := by
  rw [Complex.normSq_mul]; congr 1; simp [Complex.normSq_apply]; ring

private lemma measurable_wdmSingleOutputMap (φ : ℝ) :
    Measurable (fun p : ℂ × ℂ ↦ complexToEuclidean2 (p.1 * (1 + Complex.I * (φ : ℂ)) + p.2)) :=
  complexToEuclidean2.continuous.measurable.comp
    ((measurable_fst.mul measurable_const).add measurable_snd)

/-- For a deterministic input block `x`, specializing `wdmSingleOutputEuclideanLaw` to
`Measure.dirac (x k i)` and `φ = nliPhaseShift params x k i` recovers the
`complexToEuclidean2`-pushforward of `wdmOutputMeasure params x k i`. -/
theorem wdmSingleOutputEuclideanLaw_dirac (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) (k : Fin params.numUsers) (i : Fin n) :
    wdmSingleOutputEuclideanLaw params k (nliPhaseShift params x k i) (Measure.dirac (x k i)) =
      (wdmOutputMeasure params x k i).map complexToEuclidean2 := by
  rw [wdmSingleOutputEuclideanLaw_def, wdmOutputMeasure_eq_map_add, Measure.dirac_prod,
    Measure.map_map (measurable_wdmSingleOutputMap _) (by fun_prop),
    Measure.map_map complexToEuclidean2.continuous.measurable (measurable_const_add _)]
  rfl

instance instIsProbabilityMeasureWdmSingleOutputEuclideanLaw (params : WDMChannelParams)
    (k : Fin params.numUsers) (φ : ℝ) (μX : Measure ℂ) [IsProbabilityMeasure μX] :
    IsProbabilityMeasure (wdmSingleOutputEuclideanLaw params k φ μX) := by
  rw [wdmSingleOutputEuclideanLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_wdmSingleOutputMap φ).aemeasurable).mpr inferInstance

/-- `MemLp id 2 μ` on `ℂ` holds if and only if `Complex.normSq` is `μ`-integrable. -/
theorem memLp_id_two_iff_integrable_normSq (μ : Measure ℂ) :
    MemLp (id : ℂ → ℂ) 2 μ ↔ Integrable Complex.normSq μ := by
  have h : (fun z : ℂ ↦ ‖id z‖ ^ 2) = Complex.normSq := funext fun z ↦ by
    simp [Complex.normSq_eq_norm_sq]
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id, h]

/-- Any finite measure on `ℂ` supported a.e. inside `{z | Complex.normSq z ≤ P}` satisfies
`MemLp id 2 μ`. -/
theorem memLp_id_two_of_ae_normSq_le {μ : Measure ℂ} [IsFiniteMeasure μ] {P : ℝ}
    (hP : ∀ᵐ z ∂μ, Complex.normSq z ≤ P) :
    MemLp (id : ℂ → ℂ) 2 μ := by
  refine MemLp.of_bound aestronglyMeasurable_id (Real.sqrt (max P 0)) ?_
  filter_upwards [hP] with z hz
  rw [id_eq, ← Real.sqrt_sq (norm_nonneg z), ← Complex.normSq_eq_norm_sq]
  exact Real.sqrt_le_sqrt (hz.trans (le_max_left P 0))

private lemma memLp_id_two_wdmNoiseMeasure (params : WDMChannelParams)
    (k : Fin params.numUsers) :
    MemLp (id : ℂ → ℂ) 2 (wdmNoiseMeasure params k) := by
  let v : ℝ≥0 := ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩
  change MemLp (id : ℂ → ℂ) 2
    (((gaussianReal 0 v).prod (gaussianReal 0 v)).map Complex.measurableEquivRealProd.symm)
  rw [Complex.measurableEquivRealProd.symm.memLp_map_measure_iff]
  change MemLp (fun p : ℝ × ℝ ↦ Complex.measurableEquivRealProd.symm p) 2
    ((gaussianReal 0 v).prod (gaussianReal 0 v))
  rw [memLp_two_iff_integrable_sq_norm
    Complex.measurableEquivRealProd.symm.measurable.aestronglyMeasurable]
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp (memLp_id_gaussianReal 2)
  have hnorm : (fun p : ℝ × ℝ ↦ ‖Complex.measurableEquivRealProd.symm p‖ ^ 2) =
      fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 := funext fun p ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  rw [hnorm]
  exact (hsq.comp_fst (gaussianReal 0 v)).add (hsq.comp_snd (gaussianReal 0 v))

private lemma memLp_sigProj (φ : ℝ) {μX : Measure ℂ} (hμX : MemLp (id : ℂ → ℂ) 2 μX) :
    MemLp (fun z : ℂ ↦ complexToEuclidean2 (z * (1 + Complex.I * (φ : ℂ)))) 2 μX := by
  have hm : AEStronglyMeasurable
      (fun z : ℂ ↦ complexToEuclidean2 (z * (1 + Complex.I * (φ : ℂ)))) μX :=
    (complexToEuclidean2.continuous.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hnorm : (fun z : ℂ ↦ ‖complexToEuclidean2 (z * (1 + Complex.I * (φ : ℂ)))‖ ^ 2) =
      fun z : ℂ ↦ (1 + φ ^ 2) * Complex.normSq z := funext fun z ↦ by
    rw [norm_sq_complexToEuclidean2, normSq_mul_one_add_I_mul, mul_comm]
  rw [hnorm]
  exact ((memLp_id_two_iff_integrable_normSq μX).mp hμX).const_mul (1 + φ ^ 2)

private lemma memLp_id_two_map_sigProj (φ : ℝ) {μX : Measure ℂ} (hμX : MemLp (id : ℂ → ℂ) 2 μX) :
    MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
      (μX.map fun z ↦ complexToEuclidean2 (z * (1 + Complex.I * (φ : ℂ)))) :=
  (memLp_map_measure_iff aestronglyMeasurable_id (complexToEuclidean2.continuous.measurable.comp
    (measurable_id.mul measurable_const)).aemeasurable).mpr (memLp_sigProj φ hμX)

/-- Square-integrability (`MemLp id 2`) of `wdmSingleOutputEuclideanLaw` whenever `μX` has finite
second moment (`MemLp id 2 μX`). -/
theorem memLp_id_two_wdmSingleOutputEuclideanLaw (params : WDMChannelParams)
    (k : Fin params.numUsers) (φ : ℝ) {μX : Measure ℂ} [IsProbabilityMeasure μX]
    (hμX : MemLp (id : ℂ → ℂ) 2 μX) :
    MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
      (wdmSingleOutputEuclideanLaw params k φ μX) := by
  rw [wdmSingleOutputEuclideanLaw_def,
    memLp_map_measure_iff aestronglyMeasurable_id (measurable_wdmSingleOutputMap φ).aemeasurable]
  have hS₁ := (memLp_sigProj φ hμX).comp_fst (wdmNoiseMeasure params k)
  have hS₂ := (complexToEuclidean2.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
    (memLp_id_two_wdmNoiseMeasure params k)).comp_snd μX
  convert hS₁.add hS₂ using 1; ext p; simp [map_add]

private lemma integral_id_wdmNoiseMeasure (params : WDMChannelParams) (k : Fin params.numUsers) :
    ∫ z : ℂ, z ∂(wdmNoiseMeasure params k) = 0 := by
  let v : ℝ≥0 := ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩
  change ∫ z : ℂ, z ∂(((gaussianReal 0 v).prod (gaussianReal 0 v)).map
    Complex.measurableEquivRealProd.symm) = 0
  rw [integral_map_equiv]
  have hint_id : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hmap : (fun p : ℝ × ℝ ↦ Complex.measurableEquivRealProd.symm p) =
      fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I :=
    funext fun p ↦ by apply Complex.ext <;> simp
  have h1 : Integrable (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    (Complex.ofRealCLM.integrable_comp hint_id).comp_fst (gaussianReal 0 v)
  have h2 : Integrable (fun p : ℝ × ℝ ↦ (p.2 : ℂ) * Complex.I)
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    ((Complex.ofRealCLM.integrable_comp hint_id).mul_const Complex.I).comp_snd (gaussianReal 0 v)
  rw [hmap, integral_add h1 h2, integral_prod _ h1, integral_prod _ h2]
  simp only [integral_const, probReal_univ, one_smul, integral_mul_const]
  change (∫ x : ℝ, Complex.ofRealCLM x ∂gaussianReal 0 v) +
    (∫ y : ℝ, Complex.ofRealCLM y ∂gaussianReal 0 v) * Complex.I = 0
  rw [Complex.ofRealCLM.integral_comp_comm hint_id, integral_id_gaussianReal, map_zero,
    zero_mul, add_zero]

private lemma cov_wdmNoiseMeasure_apply (params : WDMChannelParams) (k : Fin params.numUsers)
    (i j : Fin 2) :
    cov[fun w : ℂ ↦ complexToEuclidean2 w i, fun w : ℂ ↦ complexToEuclidean2 w j;
      wdmNoiseMeasure params k] = if i = j then params.noiseVar k else 0 := by
  let v : ℝ≥0 := ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩
  change cov[fun w : ℂ ↦ complexToEuclidean2 w i, fun w : ℂ ↦ complexToEuclidean2 w j;
      ((gaussianReal 0 v).prod (gaussianReal 0 v)).map Complex.measurableEquivRealProd.symm] = _
  rw [covariance_map_equiv]
  have h0 : (fun w : ℂ ↦ complexToEuclidean2 w 0) ∘ Complex.measurableEquivRealProd.symm =
      fun p : ℝ × ℝ ↦ p.1 := by ext ⟨a, b⟩; rfl
  have h1 : (fun w : ℂ ↦ complexToEuclidean2 w 1) ∘ Complex.measurableEquivRealProd.symm =
      fun p : ℝ × ℝ ↦ p.2 := by ext ⟨a, b⟩; rfl
  have hm : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have hvar : Var[id; gaussianReal 0 v] = params.noiseVar k := by
    rw [variance_of_integral_eq_zero measurable_id.aemeasurable integral_id_gaussianReal]
    simp only [id_eq]
    rw [TauCeti.Probability.integral_sq_gaussianReal]
    simp [v]; rfl
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte]
  · rw [h0, covariance_self measurable_fst.aemeasurable,
      ← variance_id_map measurable_fst.aemeasurable,
      (measurePreserving_fst (μ := gaussianReal 0 v) (ν := gaussianReal 0 v)).map_eq, hvar]
  · rw [h0, h1]; exact covariance_fst_snd_prod hm hm
  · rw [h1, h0, covariance_comm]; exact covariance_fst_snd_prod hm hm
  · rw [h1, covariance_self measurable_snd.aemeasurable,
      ← variance_id_map measurable_snd.aemeasurable,
      (measurePreserving_snd (μ := gaussianReal 0 v) (ν := gaussianReal 0 v)).map_eq, hvar]

/-- Mean of `wdmSingleOutputEuclideanLaw params k φ μX`: equals `complexToEuclidean2` applied to
`(∫ z, z ∂μX) * (1 + Complex.I * φ)`. -/
theorem integral_id_wdmSingleOutputEuclideanLaw (params : WDMChannelParams)
    (k : Fin params.numUsers) (φ : ℝ) {μX : Measure ℂ} [IsProbabilityMeasure μX]
    (hμX : MemLp (id : ℂ → ℂ) 2 μX) :
    ∫ y, y ∂(wdmSingleOutputEuclideanLaw params k φ μX) =
      complexToEuclidean2 ((∫ z, z ∂μX) * (1 + Complex.I * (φ : ℂ))) := by
  change ∫ y, id y ∂(wdmSingleOutputEuclideanLaw params k φ μX) = _
  rw [wdmSingleOutputEuclideanLaw_def,
    integral_map (measurable_wdmSingleOutputMap φ).aemeasurable aestronglyMeasurable_id]
  let S₁ : ℂ → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ complexToEuclidean2 (z * (1 + Complex.I * (φ : ℂ)))
  let S₂ : ℂ → EuclideanSpace ℝ (Fin 2) := fun z ↦ complexToEuclidean2 z
  have hS₁ : Integrable (fun p : ℂ × ℂ ↦ S₁ p.1) (μX.prod (wdmNoiseMeasure params k)) :=
    ((memLp_sigProj φ hμX).integrable (by norm_num)).comp_fst (wdmNoiseMeasure params k)
  have hS₂ : Integrable (fun p : ℂ × ℂ ↦ S₂ p.2) (μX.prod (wdmNoiseMeasure params k)) :=
    (complexToEuclidean2.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
      ((memLp_id_two_wdmNoiseMeasure params k).integrable (by norm_num))).comp_snd μX
  have hsplit : (fun p : ℂ × ℂ ↦
      id (complexToEuclidean2 (p.1 * (1 + Complex.I * (φ : ℂ)) + p.2))) =
      fun p : ℂ × ℂ ↦ S₁ p.1 + S₂ p.2 := funext fun p ↦ by simp [S₁, S₂, map_add]
  rw [hsplit, integral_add hS₁ hS₂, integral_prod _ hS₁, integral_prod _ hS₂]
  have hint1 : ∫ x : ℂ, ∫ _y : ℂ, S₁ x ∂(wdmNoiseMeasure params k) ∂μX =
      complexToEuclidean2 ((∫ z, z ∂μX) * (1 + Complex.I * (φ : ℂ))) := by
    simp_rw [integral_const, probReal_univ, one_smul]
    change ∫ z : ℂ, complexToEuclidean2.toLinearIsometry (z * (1 + Complex.I * (φ : ℂ))) ∂μX = _
    rw [complexToEuclidean2.toLinearIsometry.integral_comp_comm,
      integral_mul_const (1 + Complex.I * (φ : ℂ)) (fun z : ℂ ↦ z)]; rfl
  have hint2 : ∫ _x : ℂ, ∫ y : ℂ, S₂ y ∂(wdmNoiseMeasure params k) ∂μX = 0 := by
    have hinner : ∫ y : ℂ, S₂ y ∂(wdmNoiseMeasure params k) = 0 := by
      change ∫ y : ℂ, complexToEuclidean2.toLinearIsometry y ∂(wdmNoiseMeasure params k) = 0
      rw [complexToEuclidean2.toLinearIsometry.integral_comp_comm, integral_id_wdmNoiseMeasure,
        map_zero]
    simp [hinner]
  rw [hint1, hint2, add_zero]

/-- Exact covariance matrix decomposition of `wdmSingleOutputEuclideanLaw params k φ μX` into the
noiseless quadrature signal covariance plus the isotropic ASE noise matrix `σ_k^2 * I_2`. -/
theorem covMatrix_wdmSingleOutputEuclideanLaw (params : WDMChannelParams)
    (k : Fin params.numUsers) (φ : ℝ) {μX : Measure ℂ} [IsProbabilityMeasure μX]
    (hμX : MemLp (id : ℂ → ℂ) 2 μX) :
    TauCeti.covMatrix (wdmSingleOutputEuclideanLaw params k φ μX) =
      TauCeti.covMatrix (μX.map fun z ↦ complexToEuclidean2 (z * (1 + Complex.I * (φ : ℂ)))) +
        params.noiseVar k • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let S₁ : ℂ → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ complexToEuclidean2 (z * (1 + Complex.I * (φ : ℂ)))
  let S₂ : ℂ → EuclideanSpace ℝ (Fin 2) := fun z ↦ complexToEuclidean2 z
  have hS₁_meas : Measurable S₁ :=
    complexToEuclidean2.continuous.measurable.comp (measurable_id.mul measurable_const)
  have hS₂_mem : MemLp S₂ 2 (wdmNoiseMeasure params k) :=
    complexToEuclidean2.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (memLp_id_two_wdmNoiseMeasure params k)
  have hcoord1 : ∀ i : Fin 2, MemLp (fun z : ℂ ↦ S₁ z i) 2 μX := fun i ↦ by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (memLp_sigProj φ hμX)
  have hcoord2 : ∀ i : Fin 2, MemLp (fun z : ℂ ↦ S₂ z i) 2 (wdmNoiseMeasure params k) := fun i ↦ by
    simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hS₂_mem
  have hc1p : ∀ i : Fin 2,
      MemLp (fun p : ℂ × ℂ ↦ S₁ p.1 i) 2 (μX.prod (wdmNoiseMeasure params k)) :=
    fun i ↦ (hcoord1 i).comp_fst (wdmNoiseMeasure params k)
  have hc2p : ∀ i : Fin 2,
      MemLp (fun p : ℂ × ℂ ↦ S₂ p.2 i) 2 (μX.prod (wdmNoiseMeasure params k)) :=
    fun i ↦ (hcoord2 i).comp_snd μX
  have haesm : ∀ (r : Fin 2) (ν : Measure (EuclideanSpace ℝ (Fin 2))),
      AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z r) ν := fun r _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.aestronglyMeasurable
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, TauCeti.covMatrix_apply, TauCeti.covMatrix_apply, wdmSingleOutputEuclideanLaw_def,
    covariance_map_fun (haesm i _) (haesm j _) (measurable_wdmSingleOutputMap φ).aemeasurable,
    covariance_map_fun (haesm i _) (haesm j _) hS₁_meas.aemeasurable]
  have hcomp : ∀ r : Fin 2,
      (fun p : ℂ × ℂ ↦ complexToEuclidean2 (p.1 * (1 + Complex.I * (φ : ℂ)) + p.2) r) =
      (fun p : ℂ × ℂ ↦ S₁ p.1 r) + (fun p : ℂ × ℂ ↦ S₂ p.2 r) := fun r ↦ by
    ext p; simp [S₁, S₂, map_add]
  change cov[fun p : ℂ × ℂ ↦ complexToEuclidean2 (p.1 * (1 + Complex.I * (φ : ℂ)) + p.2) i,
      fun p : ℂ × ℂ ↦ complexToEuclidean2 (p.1 * (1 + Complex.I * (φ : ℂ)) + p.2) j;
      μX.prod (wdmNoiseMeasure params k)] = _
  rw [hcomp i, hcomp j, covariance_add_left (hc1p i) (hc2p i) ((hc1p j).add (hc2p j)),
    covariance_add_right (hc1p i) (hc1p j) (hc2p j),
    covariance_add_right (hc2p i) (hc1p j) (hc2p j)]
  have hc12 : cov[fun p : ℂ × ℂ ↦ S₁ p.1 i, fun p : ℂ × ℂ ↦ S₂ p.2 j;
      μX.prod (wdmNoiseMeasure params k)] = 0 := covariance_fst_snd_prod (hcoord1 i) (hcoord2 j)
  have hc21 : cov[fun p : ℂ × ℂ ↦ S₂ p.2 i, fun p : ℂ × ℂ ↦ S₁ p.1 j;
      μX.prod (wdmNoiseMeasure params k)] = 0 := by
    rw [covariance_comm]; exact covariance_fst_snd_prod (hcoord1 j) (hcoord2 i)
  have hmp₁ := (measurePreserving_fst (μ := μX) (ν := wdmNoiseMeasure params k)).map_eq
  have hmp₂ := (measurePreserving_snd (μ := μX) (ν := wdmNoiseMeasure params k)).map_eq
  have hc11 : cov[fun p : ℂ × ℂ ↦ S₁ p.1 i, fun p : ℂ × ℂ ↦ S₁ p.1 j;
      μX.prod (wdmNoiseMeasure params k)] = cov[fun z : ℂ ↦ S₁ z i, fun z : ℂ ↦ S₁ z j; μX] := by
    have heq := covariance_map_fun (μ := μX.prod (wdmNoiseMeasure params k))
      (X := fun z : ℂ ↦ S₁ z i) (Y := fun z : ℂ ↦ S₁ z j) (Z := Prod.fst)
      (by rw [hmp₁]; exact (hcoord1 i).aestronglyMeasurable)
      (by rw [hmp₁]; exact (hcoord1 j).aestronglyMeasurable) measurable_fst.aemeasurable
    rw [hmp₁] at heq; exact heq.symm
  have hc22 : cov[fun p : ℂ × ℂ ↦ S₂ p.2 i, fun p : ℂ × ℂ ↦ S₂ p.2 j;
      μX.prod (wdmNoiseMeasure params k)] =
      cov[fun w : ℂ ↦ S₂ w i, fun w : ℂ ↦ S₂ w j; wdmNoiseMeasure params k] := by
    have heq := covariance_map_fun (μ := μX.prod (wdmNoiseMeasure params k))
      (X := fun w : ℂ ↦ S₂ w i) (Y := fun w : ℂ ↦ S₂ w j) (Z := Prod.snd)
      (by rw [hmp₂]; exact (hcoord2 i).aestronglyMeasurable)
      (by rw [hmp₂]; exact (hcoord2 j).aestronglyMeasurable) measurable_snd.aemeasurable
    rw [hmp₂] at heq; exact heq.symm
  rw [hc12, hc21, add_zero, zero_add, hc11, hc22]
  congr 1; exact cov_wdmNoiseMeasure_apply params k i j

/-- Positive definiteness of `TauCeti.covMatrix (wdmSingleOutputEuclideanLaw params k φ μX)`,
guaranteed because the ASE noise covariance `σ_k^2 * I_2` is strictly positive definite. -/
theorem posDef_covMatrix_wdmSingleOutputEuclideanLaw (params : WDMChannelParams)
    (k : Fin params.numUsers) (φ : ℝ) {μX : Measure ℂ} [IsProbabilityMeasure μX]
    (hμX : MemLp (id : ℂ → ℂ) 2 μX) :
    (TauCeti.covMatrix (wdmSingleOutputEuclideanLaw params k φ μX)).PosDef := by
  rw [covMatrix_wdmSingleOutputEuclideanLaw params k φ hμX]
  let S₁ : ℂ → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ complexToEuclidean2 (z * (1 + Complex.I * (φ : ℂ)))
  have hS₁_meas : Measurable S₁ :=
    complexToEuclidean2.continuous.measurable.comp (measurable_id.mul measurable_const)
  have _ : IsProbabilityMeasure (μX.map S₁) :=
    (Measure.isProbabilityMeasure_map_iff hS₁_meas.aemeasurable).mpr inferInstance
  exact Matrix.PosDef.posSemidef_add
    (TauCeti.posSemidef_covMatrix (μX.map S₁) (memLp_id_two_map_sigProj φ hμX))
    (Matrix.PosDef.one.smul (params.noiseVar_pos k))

/-- Trace upper bound for the quadrature output covariance matrix (`\label{eq:Kuser2}` step `(b)`):
`trace (covMatrix P) ≤ (1 + φ ^ 2) * (∫ z, Complex.normSq z ∂μX) + 2 * σ_k^2`. -/
theorem trace_covMatrix_wdmSingleOutputEuclideanLaw_le (params : WDMChannelParams)
    (k : Fin params.numUsers) (φ : ℝ) {μX : Measure ℂ} [IsProbabilityMeasure μX]
    (hμX : MemLp (id : ℂ → ℂ) 2 μX) :
    (TauCeti.covMatrix (wdmSingleOutputEuclideanLaw params k φ μX)).trace ≤
      (1 + φ ^ 2) * (∫ z, Complex.normSq z ∂μX) + 2 * params.noiseVar k := by
  rw [covMatrix_wdmSingleOutputEuclideanLaw params k φ hμX, Matrix.trace_add]
  have htr_noise : (params.noiseVar k • (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace =
      2 * params.noiseVar k := by simp [mul_comm]
  rw [htr_noise]; refine add_le_add_left ?_ (2 * params.noiseVar k)
  let S₁ : ℂ → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ complexToEuclidean2 (z * (1 + Complex.I * (φ : ℂ)))
  let μSig : Measure (EuclideanSpace ℝ (Fin 2)) := μX.map S₁
  have hS₁_meas : Measurable S₁ :=
    complexToEuclidean2.continuous.measurable.comp (measurable_id.mul measurable_const)
  have _ : IsProbabilityMeasure μSig :=
    (Measure.isProbabilityMeasure_map_iff hS₁_meas.aemeasurable).mpr inferInstance
  have hnorm_eq := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    μSig (memLp_id_two_map_sigProj φ hμX) 0
  simp only [sub_zero] at hnorm_eq
  have hle_int : (TauCeti.covMatrix μSig).trace ≤ ∫ y, ‖y‖ ^ 2 ∂μSig := by
    linarith [sq_nonneg ‖∫ y, y ∂μSig‖]
  have hnorm_meas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) μSig :=
    (continuous_norm.pow 2).aestronglyMeasurable
  have hint_eq : ∫ y, ‖y‖ ^ 2 ∂μSig = (1 + φ ^ 2) * ∫ z, Complex.normSq z ∂μX := by
    rw [integral_map hS₁_meas.aemeasurable hnorm_meas]
    have hfun : (fun z : ℂ ↦ ‖S₁ z‖ ^ 2) = fun z : ℂ ↦ (1 + φ ^ 2) * Complex.normSq z :=
      funext fun z ↦ by
        simp only [S₁, norm_sq_complexToEuclidean2, normSq_mul_one_add_I_mul, mul_comm]
    rw [hfun, integral_const_mul]
  exact hle_int.trans_eq hint_eq

/-- Appendix B eq.: determinant bound on the 2-by-2 quadrature covariance
matrix via AM-GM (`Matrix.PosSemidef.det_le_trace_div_card_pow`). -/
theorem det_covMatrix_wdmSingleOutputEuclideanLaw_le (params : WDMChannelParams)
    (k : Fin params.numUsers) (φ : ℝ) {μX : Measure ℂ} [IsProbabilityMeasure μX]
    (hμX : MemLp (id : ℂ → ℂ) 2 μX) :
    (TauCeti.covMatrix (wdmSingleOutputEuclideanLaw params k φ μX)).det ≤
      (1 / 4) * ((∫ z, Complex.normSq z ∂μX) * (1 + φ ^ 2) + 2 * params.noiseVar k) ^ 2 := by
  let P := wdmSingleOutputEuclideanLaw params k φ μX
  have hP_pd := posDef_covMatrix_wdmSingleOutputEuclideanLaw params k φ hμX
  have hdet := hP_pd.posSemidef.det_le_trace_div_card_pow
  rw [Fintype.card_fin] at hdet
  have htr : (TauCeti.covMatrix P).trace ≤
      (∫ z, Complex.normSq z ∂μX) * (1 + φ ^ 2) + 2 * params.noiseVar k := by
    simpa [mul_comm] using trace_covMatrix_wdmSingleOutputEuclideanLaw_le params k φ hμX
  have hsq : ((TauCeti.covMatrix P).trace / (2 : ℝ)) ^ 2 ≤
      (((∫ z, Complex.normSq z ∂μX) * (1 + φ ^ 2) + 2 * params.noiseVar k) / (2 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hP_pd.posSemidef.trace_nonneg (by norm_num))
      (div_le_div_of_nonneg_right htr (by norm_num)) 2
  calc (TauCeti.covMatrix P).det ≤ ((TauCeti.covMatrix P).trace / (2 : ℝ)) ^ 2 := by
        simpa using hdet
    _ ≤ (((∫ z, Complex.normSq z ∂μX) * (1 + φ ^ 2) + 2 * params.noiseVar k) / (2 : ℝ)) ^ 2 := hsq
    _ = (1 / 4) * ((∫ z, Complex.normSq z ∂μX) * (1 + φ ^ 2) + 2 * params.noiseVar k) ^ 2 := by ring

/-- Appendix B eq. (`\label{eq:convKg}` step `(j)`): Gaussian maximum-entropy upper bound on the
single-symbol quadrature differential entropy
`h(Y_k[i] | X_{\mathcal{W}_k}^n = x_{\mathcal{W}_k}^n)`. -/
theorem multivariateDiffEntropy_wdmSingleOutputEuclideanLaw_le (params : WDMChannelParams)
    (k : Fin params.numUsers) (φ : ℝ) {μX : Measure ℂ} [IsProbabilityMeasure μX]
    (hμX : MemLp (id : ℂ → ℂ) 2 μX) :
    multivariateDiffEntropy (wdmSingleOutputEuclideanLaw params k φ μX) ≤
      ((Real.log (Real.pi * Real.exp 1 *
        ((∫ z, Complex.normSq z ∂μX) * (1 + φ ^ 2) + 2 * params.noiseVar k)) : ℝ) : EReal) := by
  let P := wdmSingleOutputEuclideanLaw params k φ μX
  have hP_mem := memLp_id_two_wdmSingleOutputEuclideanLaw params k φ hμX
  have hP_pd := posDef_covMatrix_wdmSingleOutputEuclideanLaw params k φ hμX
  have hmax := multivariateDiffEntropy_le_multivariateGaussian_covMatrix hP_mem hP_pd
  rw [multivariateDiffEntropy_multivariateGaussian_eq_half_log (∫ y, y ∂P) hP_pd,
    Fintype.card_fin] at hmax
  refine hmax.trans (EReal.coe_le_coe_iff.mpr ?_)
  set B : ℝ := (∫ z, Complex.normSq z ∂μX) * (1 + φ ^ 2) + 2 * params.noiseVar k
  have hB_pos : 0 < B := by
    have hint_nonneg : 0 ≤ ∫ z, Complex.normSq z ∂μX :=
      integral_nonneg fun z ↦ Complex.normSq_nonneg z
    have hnoise := params.noiseVar_pos k
    nlinarith [sq_nonneg φ]
  have hdet_pos : 0 < (TauCeti.covMatrix P).det := hP_pd.det_pos
  have hdet_le := det_covMatrix_wdmSingleOutputEuclideanLaw_le params k φ hμX
  have harg_le : (2 * Real.pi * Real.exp 1) ^ 2 * (TauCeti.covMatrix P).det ≤
      (Real.pi * Real.exp 1 * B) ^ 2 := by
    calc (2 * Real.pi * Real.exp 1) ^ 2 * (TauCeti.covMatrix P).det
        ≤ (2 * Real.pi * Real.exp 1) ^ 2 * ((1 / 4) * B ^ 2) :=
          mul_le_mul_of_nonneg_left hdet_le (by positivity)
      _ = (Real.pi * Real.exp 1 * B) ^ 2 := by ring
  have hlog_le : Real.log ((2 * Real.pi * Real.exp 1) ^ 2 * (TauCeti.covMatrix P).det) ≤
      Real.log ((Real.pi * Real.exp 1 * B) ^ 2) := Real.log_le_log (by positivity) harg_le
  rw [Real.log_pow, Nat.cast_ofNat] at hlog_le; linarith

/-- Peak-power specialization of `multivariateDiffEntropy_wdmSingleOutputEuclideanLaw_le`,
replacing `∫ z, Complex.normSq z ∂μX` by `params.peakPower k`. -/
theorem multivariateDiffEntropy_wdmSingleOutputEuclideanLaw_le_of_peakPower
    (params : WDMChannelParams) (k : Fin params.numUsers) (φ : ℝ) {μX : Measure ℂ}
    [IsProbabilityMeasure μX] (hpeak : ∀ᵐ z ∂μX, Complex.normSq z ≤ params.peakPower k) :
    multivariateDiffEntropy (wdmSingleOutputEuclideanLaw params k φ μX) ≤
      ((Real.log (Real.pi * Real.exp 1 *
        (params.peakPower k * (1 + φ ^ 2) + 2 * params.noiseVar k)) : ℝ) : EReal) := by
  have hμX : MemLp (id : ℂ → ℂ) 2 μX := memLp_id_two_of_ae_normSq_le hpeak
  refine (multivariateDiffEntropy_wdmSingleOutputEuclideanLaw_le params k φ hμX).trans
    (EReal.coe_le_coe_iff.mpr ?_)
  have hint_le : ∫ z, Complex.normSq z ∂μX ≤ params.peakPower k := by
    calc ∫ z, Complex.normSq z ∂μX
        ≤ ∫ _z, params.peakPower k ∂μX := integral_mono_ae
          ((memLp_id_two_iff_integrable_normSq μX).mp hμX) (integrable_const _) hpeak
      _ = params.peakPower k := by simp
  have hint_nonneg : 0 ≤ ∫ z, Complex.normSq z ∂μX :=
    integral_nonneg fun z ↦ Complex.normSq_nonneg z
  have hnoise := params.noiseVar_pos k
  have hinner_pos : 0 < (∫ z, Complex.normSq z ∂μX) * (1 + φ ^ 2) + 2 * params.noiseVar k := by
    nlinarith [sq_nonneg φ]
  refine Real.log_le_log (mul_pos (mul_pos Real.pi_pos (Real.exp_pos 1)) hinner_pos) ?_
  gcongr

end QuadratureMaxEntropy

end Papers.arxiv_2110_09405

end
