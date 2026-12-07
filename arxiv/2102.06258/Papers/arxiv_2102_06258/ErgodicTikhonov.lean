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

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2102_06258.Defs

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Ergodic Theorem, Cesàro Mixing, and Uniform Tikhonov Least-Squares Convergence

This module formalizes the ergodic-theoretic foundations of Section 3 (Definition 3.2 and
Theorem 3.3) of *Using Echo State Networks to Approximate Value Functions for Control*
(`arXiv:2102.06258v2`) together with the finite-dimensional Tikhonov-regularized least-squares
convergence machinery (handling both invertible and singular population Gram matrices) and the
product-measure Fubini bridge used to prove Theorems 3.4 and 3.6 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsStationaryProcess.measurePreserving`, `IsStationaryProcess.measurePreserving_symm`,
  `IsStationaryProcess.measurePreserving_zpow`: measure-preservation of all integer shifts.
- `ergodic_birkhoff_forward`, `ergodic_birkhoff_backward`, `ergodic_theorem_process`: forward and
  backward Birkhoff ergodic theorems for stationary ergodic two-sided processes (Theorem 3.3).
- `ergodic_cesaro_mixing`, `isErgodicProcess_iff_cesaro_mixing`: equivalence of `IsErgodicProcess`
  and Cesàro mixing (Definition 3.2).
- `popLoss`, `empDesignMatrix`, `empTargetVec`, `empTikhonovLoss`, `empTikhonovMinimizer`,
  `empTikhonovLoss_eq_tikhonovObjective`, `isLeast_empTikhonovLoss`, `empTikhonovLoss_eq_min_iff`:
  empirical and population regularized least-squares objectives and their unique minimizers.
- `ae_tendsto_popLoss_empTikhonovMinimizer_uniform`: almost-sure uniform convergence of empirical
  Tikhonov minimizers over all small regularization parameters `λ ∈ (0, λ*)`.
- `fubini_tikhonov_bridge`: Fubini–Tikhonov bridge lifting pointwise almost-sure convergence for
  fixed random weights to both per-realization and joint high-probability guarantees.

## Source correspondence

- `main.tex:496-506`: Definitions 3.1–3.2 (stationarity and Cesàro-mixing characterization of
  ergodicity).
- `main.tex:510-516`: Theorem 3.3 (Ergodic Theorem for stationary ergodic two-sided processes).
- `main.tex:520-604, 696-798`: Tikhonov-regularized least-squares convergence bridge underlying
  Theorems 3.4 and 3.6.
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2102_06258

public section

/-! ### Part 1: Ergodic theorem and Cesàro mixing for two-sided processes -/

/-- Extract `MeasurePreserving (timeShift d) μ μ` from `IsStationaryProcess μ`. -/
theorem IsStationaryProcess.measurePreserving {d : ℕ} {μ : Measure (SeqSpace d)}
    (hstat : IsStationaryProcess μ) : MeasurePreserving (timeShift d) μ μ :=
  isStationaryProcess_iff.mp hstat

/-- For a stationary two-sided process, the inverse shift `T⁻¹` is also measure-preserving. -/
theorem IsStationaryProcess.measurePreserving_symm {d : ℕ} {μ : Measure (SeqSpace d)}
    (hstat : IsStationaryProcess μ) : MeasurePreserving (timeShift d).symm μ μ :=
  (show MeasurePreserving (timeShift d).toMeasurableEquiv μ μ from hstat.measurePreserving).symm

private lemma timeShift_iterate_eq_zpow (d k : ℕ) (z : SeqSpace d) :
    (⇑(timeShift d))^[k] z = (timeShift d ^ (k : ℤ)) z := by
  ext t j; rw [timeShift_iterate_apply, timeShift_zpow_apply]

private lemma timeShift_symm_iterate_eq_zpow (d k : ℕ) (z : SeqSpace d) :
    (⇑(timeShift d).symm)^[k] z = (timeShift d ^ (-(k : ℤ))) z := by
  induction k generalizing z with
  | zero => simp
  | succ m ih =>
    ext t j
    simp only [Function.iterate_succ_apply', timeShift_symm_apply, ih, timeShift_zpow_apply]
    exact congrArg (fun a : ℤ ↦ z a j) (by push_cast; ring)

/-- For a stationary two-sided process, every integer power `T^m` is measure-preserving. -/
theorem IsStationaryProcess.measurePreserving_zpow {d : ℕ} {μ : Measure (SeqSpace d)}
    (hstat : IsStationaryProcess μ) (m : ℤ) : MeasurePreserving (timeShift d ^ m) μ μ := by
  cases m with
  | ofNat n =>
    exact (show (⇑(timeShift d ^ (n : ℤ)) : SeqSpace d → SeqSpace d) =
        (⇑(timeShift d))^[n] from funext fun z ↦ (timeShift_iterate_eq_zpow d n z).symm) ▸
      hstat.measurePreserving.iterate n
  | negSucc n =>
    exact (show (⇑(timeShift d ^ Int.negSucc n) : SeqSpace d → SeqSpace d) =
        (⇑(timeShift d).symm)^[n + 1] by
          ext z t j; simp only [timeShift_symm_iterate_eq_zpow, timeShift_zpow_apply]
          exact congrArg (fun a : ℤ ↦ z a j) (by rw [Int.negSucc_eq]; push_cast; ring)) ▸
      hstat.measurePreserving_symm.iterate (n + 1)

private lemma ergodic_birkhoff_finDim {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure α} [IsProbabilityMeasure μ]
    {T : α → α} (hT : Ergodic T μ) {f : α → E} (hf : Integrable f μ) :
    ∀ᵐ z ∂μ, Tendsto (fun ℓ : ℕ ↦ birkhoffAverage ℝ T f ℓ z) atTop (𝓝 (∫ y, f y ∂μ)) := by
  let b := Module.finBasis ℝ E
  filter_upwards [ae_all_iff.mpr fun j : Fin (Module.finrank ℝ E) ↦
    hT.ae_tendsto_birkhoffAverage_integral ((b.coord j).toContinuousLinearMap.integrable_comp hf)]
    with z hz
  rw [← b.sum_repr (∫ y, f y ∂μ), show ∑ j, b.repr (∫ y, f y ∂μ) j • b j =
      ∑ j, (∫ y, b.coord j (f y) ∂μ) • b j from Finset.sum_congr rfl fun j _ ↦
        congrArg (· • b j) ((b.coord j).toContinuousLinearMap.integral_comp_comm hf).symm]
  refine (tendsto_finsetSum _ fun j _ ↦ (hz j).smul_const (b j)).congr fun ℓ ↦ ?_
  rw [← b.sum_repr (birkhoffAverage ℝ T f ℓ z)]
  exact Finset.sum_congr rfl fun j _ ↦
    congrArg (· • b j) (by simp [birkhoffAverage, birkhoffSum, map_smul, map_sum])

/-- Forward Birkhoff ergodic theorem for finite-dimensional observables on stationary ergodic
two-sided processes. -/
theorem ergodic_birkhoff_forward {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {μ : Measure (SeqSpace d)} [IsProbabilityMeasure μ]
    (herg : IsErgodicProcess μ) {f : SeqSpace d → E} (hf : Integrable f μ) :
    ∀ᵐ z ∂μ, Tendsto
      (fun ℓ : ℕ ↦ (ℓ : ℝ)⁻¹ • ∑ k ∈ Finset.range ℓ, f ((timeShift d ^ (k : ℤ)) z))
      atTop (𝓝 (∫ y, f y ∂μ)) := by
  filter_upwards [ergodic_birkhoff_finDim (isErgodicProcess_iff.mp herg) hf] with z hz
  exact hz.congr fun ℓ ↦ by simp only [birkhoffAverage, birkhoffSum, timeShift_iterate_eq_zpow]

/-- Backward Birkhoff ergodic theorem for finite-dimensional observables on stationary ergodic
two-sided processes. -/
theorem ergodic_birkhoff_backward {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {μ : Measure (SeqSpace d)} [IsProbabilityMeasure μ]
    (herg : IsErgodicProcess μ) {f : SeqSpace d → E} (hf : Integrable f μ) :
    ∀ᵐ z ∂μ, Tendsto
      (fun ℓ : ℕ ↦ (ℓ : ℝ)⁻¹ • ∑ k ∈ Finset.range ℓ, f ((timeShift d ^ (-(k : ℤ))) z))
      atTop (𝓝 (∫ y, f y ∂μ)) := by
  filter_upwards [ergodic_birkhoff_finDim herg.ergodic_symm hf] with z hz
  exact hz.congr fun ℓ ↦ by simp only [birkhoffAverage, birkhoffSum, timeShift_symm_iterate_eq_zpow]

/-- **Theorem 3.3 (Ergodic Theorem, `main.tex:510-516`).** For any stationary ergodic integrable
two-sided process `μ` and any time index `i : ℤ`, the forward Cesàro average converges almost
surely to `𝔼_μ[Z_i]`. -/
theorem ergodic_theorem_process {d : ℕ} {μ : Measure (SeqSpace d)} [IsProbabilityMeasure μ]
    (herg : IsErgodicProcess μ) (hint : Integrable (fun z : SeqSpace d ↦ z 0) μ) (i : ℤ) :
    ∀ᵐ z ∂μ, Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ)⁻¹ • ∑ k ∈ Finset.range ℓ, z (i + k))
      atTop (𝓝 (∫ y, y i ∂μ)) := by
  filter_upwards [ergodic_birkhoff_forward herg ((show (fun z : SeqSpace d ↦ z i) =
    (fun z : SeqSpace d ↦ z 0) ∘ (timeShift d ^ i) by ext; simp [timeShift_zpow_apply]) ▸
    (herg.isStationaryProcess.measurePreserving_zpow i).integrable_comp_of_integrable hint)]
    with z hz
  exact hz.congr fun ℓ ↦ congrArg ((ℓ : ℝ)⁻¹ • ·)
    (Finset.sum_congr rfl fun k _ ↦ timeShift_zpow_apply d (k : ℤ) z i)

/-- Every compactly supported probability process has integrable time-`0` marginal. -/
theorem integrable_eval_zero_of_supportedIn_isCompact {d : ℕ} {μ : Measure (SeqSpace d)}
    [IsProbabilityMeasure μ] {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsCompact D) (hsupp : SupportedInSet μ D) : Integrable (fun z : SeqSpace d ↦ z 0) μ := by
  obtain ⟨R, hR⟩ := hD.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  refine Integrable.of_bound (continuous_apply (0 : ℤ)).aestronglyMeasurable (max R 0) ?_
  filter_upwards [supportedInSet_iff.mp hsupp 0] with z hz
  exact (dist_zero_right (z 0) ▸ Metric.mem_closedBall.mp (hR hz)).trans (le_max_left R 0)

/-- **Cesàro mixing characterization (Definition 3.2, `main.tex:500-506`).** For any stationary
ergodic process `μ` and any measurable events `A, B ⊆ (ℝ^d)^ℤ`, the Cesàro average of
`μ(A ∩ T^{-k} B)` converges to `μ(A) * μ(B)`. -/
theorem ergodic_cesaro_mixing {d : ℕ} {μ : Measure (SeqSpace d)} [IsProbabilityMeasure μ]
    (herg : IsErgodicProcess μ) {A B : Set (SeqSpace d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto
      (fun ℓ : ℕ ↦ (ℓ : ℝ)⁻¹ * ∑ k ∈ Finset.range ℓ, μ.real (A ∩ (⇑(timeShift d))^[k] ⁻¹' B))
      atTop (𝓝 (μ.real A * μ.real B)) := by
  have hind : ∀ (S : Set (SeqSpace d)) (z), |S.indicator (1 : SeqSpace d → ℝ) z| ≤ 1 :=
    fun S z ↦ by by_cases hz : z ∈ S <;> simp [hz]
  have hT_m : ∀ k : ℕ, Measurable (⇑(timeShift d))^[k] := fun k ↦
    (timeShift d).continuous.measurable.iterate k
  have htend := tendsto_integral_of_dominated_convergence (F := fun ℓ z ↦
      A.indicator 1 z * birkhoffAverage ℝ (timeShift d) (B.indicator 1) ℓ z) (fun _ ↦ (1 : ℝ))
    (fun ℓ ↦ ((measurable_const.indicator hA).mul (measurable_const.mul (Finset.measurable_sum _
      fun k _ ↦ (measurable_const.indicator hB).comp (hT_m k)))).aestronglyMeasurable)
    (integrable_const 1) (fun ℓ ↦ Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul (hind A z) ?_ (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      rcases eq_or_ne ℓ 0 with rfl | hℓ
      · simp [birkhoffAverage, birkhoffSum]
      · have hpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hℓ)
        rw [birkhoffAverage, birkhoffSum, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hpos,
          inv_mul_le_iff₀ hpos, mul_one]
        exact (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun k _ ↦ hind B ((⇑(timeShift d))^[k] z)).trans_eq (by simp))
    (by
      filter_upwards [(isErgodicProcess_iff.mp herg).ae_tendsto_birkhoffAverage_indicator_prob hB]
        with z hz
      exact tendsto_const_nhds.mul hz)
  rw [integral_mul_const, integral_indicator_one hA] at htend
  refine htend.congr fun ℓ ↦ ?_
  have hset : ∀ k : ℕ, MeasurableSet (A ∩ (⇑(timeShift d))^[k] ⁻¹' B) :=
    fun k ↦ hA.inter (hB.preimage (hT_m k))
  dsimp only [birkhoffAverage, birkhoffSum]
  simp_rw [smul_eq_mul, ← mul_assoc,
    mul_comm (A.indicator (1 : SeqSpace d → ℝ) _) (ℓ : ℝ)⁻¹, mul_assoc, integral_const_mul]
  congr 1
  simp_rw [Finset.mul_sum, show ∀ (z : SeqSpace d) (k : ℕ),
    A.indicator (1 : SeqSpace d → ℝ) z * B.indicator 1 ((⇑(timeShift d))^[k] z) =
      (A ∩ (⇑(timeShift d))^[k] ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) z from fun z k ↦ by
    by_cases hzA : z ∈ A <;> by_cases hzB : (⇑(timeShift d))^[k] z ∈ B <;> simp [hzA, hzB]]
  rw [integral_finsetSum _ fun k _ ↦ (integrable_const (1 : ℝ)).indicator (hset k)]
  exact Finset.sum_congr rfl fun k _ ↦ integral_indicator_one (hset k)

/-- **Equivalence of ergodicity and Cesàro mixing (Definition 3.2, `main.tex:500-506`).**
A stationary probability process `μ` on `(ℝ^d)^ℤ` is ergodic if and only if for all measurable
events `A, B`, the Cesàro average of `μ(A ∩ T^{-k} B)` converges to `μ(A) * μ(B)`. -/
theorem isErgodicProcess_iff_cesaro_mixing {d : ℕ} {μ : Measure (SeqSpace d)}
    [IsProbabilityMeasure μ] (hstat : IsStationaryProcess μ) :
    IsErgodicProcess μ ↔
      ∀ A B : Set (SeqSpace d), MeasurableSet A → MeasurableSet B →
        Tendsto
          (fun ℓ : ℕ ↦ (ℓ : ℝ)⁻¹ * ∑ k ∈ Finset.range ℓ, μ.real (A ∩ (⇑(timeShift d))^[k] ⁻¹' B))
          atTop (𝓝 (μ.real A * μ.real B)) := by
  refine ⟨fun herg _ _ hA hB ↦ ergodic_cesaro_mixing herg hA hB, fun hmix ↦ ?_⟩
  rw [isErgodicProcess_iff]
  refine Ergodic.of_preimage_eq hstat.measurePreserving fun s hs hinv ↦ ?_
  have hiter : ∀ k : ℕ, (⇑(timeShift d))^[k] ⁻¹' s = s := fun k ↦ by
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ', Set.preimage_comp, hinv, ih]
  have hconst : ∀ ℓ : ℕ, 0 < ℓ →
      (ℓ : ℝ)⁻¹ * ∑ k ∈ Finset.range ℓ, μ.real (s ∩ (⇑(timeShift d))^[k] ⁻¹' s) = μ.real s := by
    intro ℓ hℓ
    have hpos : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
    simp [hiter, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hpos]
  have htend_const : Tendsto
      (fun ℓ : ℕ ↦ (ℓ : ℝ)⁻¹ * ∑ k ∈ Finset.range ℓ, μ.real (s ∩ (⇑(timeShift d))^[k] ⁻¹' s))
      atTop (𝓝 (μ.real s)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
      exact (hconst ℓ hℓ).symm)
  have hsq : μ.real s = μ.real s * μ.real s :=
    tendsto_nhds_unique htend_const (hmix s s hs hs)
  have hcases : μ.real s = 0 ∨ μ.real s = 1 := by
    have hfac : μ.real s * (μ.real s - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hcases with h0 | h1
  · have hzero : μ s = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top μ s)
    exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (ae_iff.mpr (by simpa using hzero)))
  · have hs1 : μ s = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ s), ← measureReal_def, h1, ENNReal.ofReal_one]
    have hcompl : μ sᶜ = 0 := by rw [prob_compl_eq_one_sub hs, hs1, tsub_self]
    exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (ae_iff.mpr hcompl))

/-! ### Part 2: Finite-dimensional Tikhonov least-squares convergence -/

/-- Population squared-error loss `𝔼_μ[(⟨W, ψ(Z)⟩ - r(Z))²]`. -/
noncomputable def popLoss {d m : ℕ} (μ : Measure (SeqSpace d))
    (ψ : SeqSpace d → EuclideanSpace ℝ (Fin m)) (r : SeqSpace d → ℝ)
    (W : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ y, (inner ℝ W (ψ y) - r y) ^ 2 ∂μ

/-- Definitional equation for `popLoss`. -/
theorem popLoss_def {d m : ℕ} (μ : Measure (SeqSpace d))
    (ψ : SeqSpace d → EuclideanSpace ℝ (Fin m)) (r : SeqSpace d → ℝ)
    (W : EuclideanSpace ℝ (Fin m)) :
    popLoss μ ψ r W = ∫ y, (inner ℝ W (ψ y) - r y) ^ 2 ∂μ := by rfl

/-- Rescaled `ℓ × m` empirical design matrix `A_{k,i} = (√ℓ)⁻¹ ψ(T^{-k} z)_i`. -/
noncomputable def empDesignMatrix {d m : ℕ} (ψ : SeqSpace d → EuclideanSpace ℝ (Fin m))
    (ℓ : ℕ) (z : SeqSpace d) : Matrix (Fin ℓ) (Fin m) ℝ :=
  Matrix.of fun k i ↦ (Real.sqrt (ℓ : ℝ))⁻¹ * ψ ((timeShift d ^ (-(k.1 : ℤ))) z) i

/-- Definitional equation for `empDesignMatrix`. -/
theorem empDesignMatrix_def {d m : ℕ} (ψ : SeqSpace d → EuclideanSpace ℝ (Fin m))
    (ℓ : ℕ) (z : SeqSpace d) :
    empDesignMatrix ψ ℓ z =
      Matrix.of fun k i ↦ (Real.sqrt (ℓ : ℝ))⁻¹ * ψ ((timeShift d ^ (-(k.1 : ℤ))) z) i := by rfl

/-- Rescaled empirical target vector `b_k = (√ℓ)⁻¹ r(T^{-k} z)`. -/
noncomputable def empTargetVec {d : ℕ} (r : SeqSpace d → ℝ) (ℓ : ℕ) (z : SeqSpace d) :
    EuclideanSpace ℝ (Fin ℓ) :=
  WithLp.toLp 2 fun k : Fin ℓ ↦ (Real.sqrt (ℓ : ℝ))⁻¹ * r ((timeShift d ^ (-(k.1 : ℤ))) z)

/-- Definitional equation for `empTargetVec`. -/
theorem empTargetVec_def {d : ℕ} (r : SeqSpace d → ℝ) (ℓ : ℕ) (z : SeqSpace d) :
    empTargetVec r ℓ z = WithLp.toLp 2 fun k : Fin ℓ ↦
      (Real.sqrt (ℓ : ℝ))⁻¹ * r ((timeShift d ^ (-(k.1 : ℤ))) z) := by rfl

/-- Empirical Tikhonov-regularized least-squares objective along `z, T⁻¹ z, ..., T^{-(ℓ-1)} z`. -/
noncomputable def empTikhonovLoss {d m : ℕ} (ψ : SeqSpace d → EuclideanSpace ℝ (Fin m))
    (r : SeqSpace d → ℝ) (ℓ : ℕ) (lam : ℝ) (z : SeqSpace d) (W : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (ℓ : ℝ)⁻¹ * ∑ k ∈ Finset.range ℓ, (inner ℝ W (ψ ((timeShift d ^ (-(k : ℤ))) z)) -
    r ((timeShift d ^ (-(k : ℤ))) z)) ^ 2 + lam * ‖W‖ ^ 2

/-- Definitional equation for `empTikhonovLoss`. -/
theorem empTikhonovLoss_def {d m : ℕ} (ψ : SeqSpace d → EuclideanSpace ℝ (Fin m))
    (r : SeqSpace d → ℝ) (ℓ : ℕ) (lam : ℝ) (z : SeqSpace d) (W : EuclideanSpace ℝ (Fin m)) :
    empTikhonovLoss ψ r ℓ lam z W = (ℓ : ℝ)⁻¹ * ∑ k ∈ Finset.range ℓ,
      (inner ℝ W (ψ ((timeShift d ^ (-(k : ℤ))) z)) - r ((timeShift d ^ (-(k : ℤ))) z)) ^ 2 +
      lam * ‖W‖ ^ 2 := by rfl

/-- Explicit Tikhonov least-squares minimizer built from `Matrix.tikhonovMatrix`. -/
noncomputable def empTikhonovMinimizer {d m : ℕ} (ψ : SeqSpace d → EuclideanSpace ℝ (Fin m))
    (r : SeqSpace d → ℝ) (ℓ : ℕ) (lam : ℝ) (z : SeqSpace d) : EuclideanSpace ℝ (Fin m) :=
  ((empDesignMatrix ψ ℓ z).tikhonovMatrix lam).toEuclideanLin (empTargetVec r ℓ z)

/-- Definitional equation for `empTikhonovMinimizer`. -/
theorem empTikhonovMinimizer_def {d m : ℕ} (ψ : SeqSpace d → EuclideanSpace ℝ (Fin m))
    (r : SeqSpace d → ℝ) (ℓ : ℕ) (lam : ℝ) (z : SeqSpace d) :
    empTikhonovMinimizer ψ r ℓ lam z =
      ((empDesignMatrix ψ ℓ z).tikhonovMatrix lam).toEuclideanLin (empTargetVec r ℓ z) := by rfl

/-- `empTikhonovLoss` coincides with `Matrix.tikhonovObjective` on the rescaled design matrix. -/
theorem empTikhonovLoss_eq_tikhonovObjective {d m : ℕ}
    (ψ : SeqSpace d → EuclideanSpace ℝ (Fin m)) (r : SeqSpace d → ℝ)
    (ℓ : ℕ) (lam : ℝ) (z : SeqSpace d) (W : EuclideanSpace ℝ (Fin m)) :
    empTikhonovLoss ψ r ℓ lam z W =
      (empDesignMatrix ψ ℓ z).tikhonovObjective (empTargetVec r ℓ z) lam W := by
  rw [empTikhonovLoss_def, Matrix.tikhonovObjective_def]; congr 1; rw [EuclideanSpace.norm_sq_eq]
  have hlin : ∀ k : Fin ℓ, (empDesignMatrix ψ ℓ z).toEuclideanLin W k =
      (Real.sqrt (ℓ : ℝ))⁻¹ * inner ℝ W (ψ ((timeShift d ^ (-(k.1 : ℤ))) z)) := fun k ↦ by
    change (empDesignMatrix ψ ℓ z *ᵥ W.ofLp) k = _
    rw [Matrix.mulVec, dotProduct, PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [empDesignMatrix_def, Matrix.of_apply, RCLike.inner_apply, conj_trivial]; ring
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (inner ℝ W (ψ ((timeShift d ^ (-(k : ℤ))) z)) -
      r ((timeShift d ^ (-(k : ℤ))) z)) ^ 2) ℓ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.sub_apply, hlin, empTargetVec_def, Real.norm_eq_abs, sq_abs]
  change _ = ((Real.sqrt (ℓ : ℝ))⁻¹ * inner ℝ W (ψ ((timeShift d ^ (-(k.1 : ℤ))) z)) -
      (Real.sqrt (ℓ : ℝ))⁻¹ * r ((timeShift d ^ (-(k.1 : ℤ))) z)) ^ 2
  rw [← mul_sub, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg ℓ)]

/-- For every `lam > 0`, `empTikhonovMinimizer` is a global minimizer of `empTikhonovLoss`. -/
theorem isLeast_empTikhonovLoss {d m : ℕ} (ψ : SeqSpace d → EuclideanSpace ℝ (Fin m))
    (r : SeqSpace d → ℝ) (ℓ : ℕ) {lam : ℝ} (hlam : 0 < lam) (z : SeqSpace d) :
    IsLeast (Set.range (empTikhonovLoss ψ r ℓ lam z))
      (empTikhonovLoss ψ r ℓ lam z (empTikhonovMinimizer ψ r ℓ lam z)) := by
  rw [show empTikhonovLoss ψ r ℓ lam z =
      (empDesignMatrix ψ ℓ z).tikhonovObjective (empTargetVec r ℓ z) lam from
    funext (empTikhonovLoss_eq_tikhonovObjective ψ r ℓ lam z), empTikhonovMinimizer_def]
  exact Matrix.isLeast_tikhonovObjective _ _ hlam

/-- For every `lam > 0`, `empTikhonovMinimizer` is the unique global minimizer of
`empTikhonovLoss`. -/
theorem empTikhonovLoss_eq_min_iff {d m : ℕ} (ψ : SeqSpace d → EuclideanSpace ℝ (Fin m))
    (r : SeqSpace d → ℝ) (ℓ : ℕ) {lam : ℝ} (hlam : 0 < lam) (z : SeqSpace d)
    (W : EuclideanSpace ℝ (Fin m)) :
    empTikhonovLoss ψ r ℓ lam z W =
        empTikhonovLoss ψ r ℓ lam z (empTikhonovMinimizer ψ r ℓ lam z) ↔
      W = empTikhonovMinimizer ψ r ℓ lam z := by
  rw [empTikhonovLoss_eq_tikhonovObjective, empTikhonovLoss_eq_tikhonovObjective,
    empTikhonovMinimizer_def]
  exact Matrix.tikhonovObjective_eq_iff _ _ hlam W

section GramHelpers
variable {d m : ℕ}

private noncomputable def popGram (μ : Measure (SeqSpace d))
    (ψ : SeqSpace d → EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ∫ y, ψ y i * ψ y j ∂μ

private noncomputable def popCross (μ : Measure (SeqSpace d))
    (ψ : SeqSpace d → EuclideanSpace ℝ (Fin m)) (r : SeqSpace d → ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ ∫ y, r y * ψ y i ∂μ

private noncomputable def empGram (ψ : SeqSpace d → EuclideanSpace ℝ (Fin m))
    (ℓ : ℕ) (z : SeqSpace d) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    (ℓ : ℝ)⁻¹ * ∑ k ∈ Finset.range ℓ, ψ ((timeShift d ^ (-(k : ℤ))) z) i *
      ψ ((timeShift d ^ (-(k : ℤ))) z) j

private noncomputable def empCross (ψ : SeqSpace d → EuclideanSpace ℝ (Fin m))
    (r : SeqSpace d → ℝ) (ℓ : ℕ) (z : SeqSpace d) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ (ℓ : ℝ)⁻¹ * ∑ k ∈ Finset.range ℓ,
    r ((timeShift d ^ (-(k : ℤ))) z) * ψ ((timeShift d ^ (-(k : ℤ))) z) i

private def entryL1Norm (M : Matrix (Fin m) (Fin m) ℝ) : ℝ := ∑ i : Fin m, ∑ j : Fin m, |M i j|

private lemma inner_mul_inner_eq_sum (u v w : EuclideanSpace ℝ (Fin m)) :
    inner ℝ u w * inner ℝ v w = ∑ i : Fin m, ∑ j : Fin m, (u i * v j) * (w i * w j) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma inner_toEuclideanLin_eq_dotProduct (M : Matrix (Fin m) (Fin m) ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) :
    inner ℝ u (M.toEuclideanLin v) = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change (M *ᵥ v.ofLp) i * u i = u i * (M *ᵥ v.ofLp) i; ring

private lemma memLp_coord_of_memLp {μ : Measure (SeqSpace d)}
    {ψ : SeqSpace d → EuclideanSpace ℝ (Fin m)} (hψ : MemLp ψ 2 μ) (i : Fin m) :
    MemLp (fun y ↦ ψ y i) 2 μ := by
  let p : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj i
  exact (Lp.memLp (p.compLp (hψ.toLp ψ))).ae_eq <| by
    filter_upwards [p.coeFn_compLp (hψ.toLp ψ), hψ.coeFn_toLp] with y h1 h2; rw [h1, h2]; rfl

private lemma quad_popGram_eq_integral {μ : Measure (SeqSpace d)}
    {ψ : SeqSpace d → EuclideanSpace ℝ (Fin m)} (hψ : MemLp ψ 2 μ)
    (v : EuclideanSpace ℝ (Fin m)) :
    v.ofLp ⬝ᵥ (popGram μ ψ *ᵥ v.ofLp) = ∫ y, (inner ℝ v (ψ y)) ^ 2 ∂μ := by
  have hint : ∀ i j, Integrable (fun y ↦ ψ y i * ψ y j) μ := fun i j ↦
    (memLp_coord_of_memLp hψ i).integrable_mul (memLp_coord_of_memLp hψ j)
  simp_rw [sq, inner_mul_inner_eq_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _,
    dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hint i j).const_mul _, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_const_mul, popGram, Matrix.of_apply]; ring

private lemma popLoss_expand {μ : Measure (SeqSpace d)}
    {ψ : SeqSpace d → EuclideanSpace ℝ (Fin m)} (hψ : MemLp ψ 2 μ)
    {r : SeqSpace d → ℝ} (hr : MemLp r 2 μ) (W : EuclideanSpace ℝ (Fin m)) :
    popLoss μ ψ r W = W.ofLp ⬝ᵥ (popGram μ ψ *ᵥ W.ofLp) - 2 * inner ℝ W (popCross μ ψ r) +
      ∫ y, (r y) ^ 2 ∂μ := by
  have h1 : Integrable (fun y ↦ (inner ℝ W (ψ y)) ^ 2) μ := (hψ.const_inner W).integrable_sq
  have h2 : Integrable (fun y ↦ 2 * (r y * inner ℝ W (ψ y))) μ := by
    simpa only [Pi.mul_apply] using (hr.integrable_mul (hψ.const_inner W)).const_mul 2
  have h12 : Integrable (fun y ↦ (inner ℝ W (ψ y)) ^ 2 - 2 * (r y * inner ℝ W (ψ y))) μ := h1.sub h2
  rw [popLoss_def, show (fun y ↦ (inner ℝ W (ψ y) - r y) ^ 2) =
      fun y ↦ ((inner ℝ W (ψ y)) ^ 2 - 2 * (r y * inner ℝ W (ψ y))) + (r y) ^ 2 by ext; ring,
    integral_add h12 hr.integrable_sq, integral_sub h1 h2, quad_popGram_eq_integral hψ W,
    integral_const_mul]
  congr 3
  simp_rw [show ∀ y, r y * inner ℝ W (ψ y) = ∑ i : Fin m, W i * (r y * ψ y i) from fun y ↦ by
    rw [PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; ring]
  rw [integral_finsetSum _ fun i _ ↦ by simpa only [Pi.mul_apply] using
    (hr.integrable_mul (memLp_coord_of_memLp hψ i)).const_mul (W i), PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_const_mul, popCross]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma empGram_inner_eq (ψ : SeqSpace d → EuclideanSpace ℝ (Fin m))
    (ℓ : ℕ) (z : SeqSpace d) (u v : EuclideanSpace ℝ (Fin m)) :
    u.ofLp ⬝ᵥ (empGram ψ ℓ z *ᵥ v.ofLp) = (ℓ : ℝ)⁻¹ * ∑ k ∈ Finset.range ℓ,
      inner ℝ u (ψ ((timeShift d ^ (-(k : ℤ))) z)) *
        inner ℝ v (ψ ((timeShift d ^ (-(k : ℤ))) z)) := by
  simp_rw [inner_mul_inner_eq_sum]; rw [Finset.sum_comm, Finset.mul_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [empGram, Matrix.of_apply, ← Finset.mul_sum]; ring

private lemma empCross_inner_eq (ψ : SeqSpace d → EuclideanSpace ℝ (Fin m))
    (r : SeqSpace d → ℝ) (ℓ : ℕ) (z : SeqSpace d) (u : EuclideanSpace ℝ (Fin m)) :
    inner ℝ u (empCross ψ r ℓ z) = (ℓ : ℝ)⁻¹ * ∑ k ∈ Finset.range ℓ,
      r ((timeShift d ^ (-(k : ℤ))) z) * inner ℝ u (ψ ((timeShift d ^ (-(k : ℤ))) z)) := by
  simp_rw [show ∀ k : ℕ, r ((timeShift d ^ (-(k : ℤ))) z) *
        inner ℝ u (ψ ((timeShift d ^ (-(k : ℤ))) z)) = ∑ i : Fin m, u i *
      (r ((timeShift d ^ (-(k : ℤ))) z) * ψ ((timeShift d ^ (-(k : ℤ))) z) i) from fun k ↦ by
    rw [PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; ring]
  rw [Finset.sum_comm, Finset.mul_sum, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [empCross, ← Finset.mul_sum]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma empTikhonovMinimizer_normal_eq (ψ : SeqSpace d → EuclideanSpace ℝ (Fin m))
    (r : SeqSpace d → ℝ) (ℓ : ℕ) {lam : ℝ} (hlam : 0 < lam) (z : SeqSpace d) :
    (empGram ψ ℓ z).toEuclideanLin (empTikhonovMinimizer ψ r ℓ lam z) +
        lam • empTikhonovMinimizer ψ r ℓ lam z = empCross ψ r ℓ z := by
  let A := empDesignMatrix ψ ℓ z; let b := empTargetVec r ℓ z
  let W := empTikhonovMinimizer ψ r ℓ lam z
  have hsq : (Real.sqrt (ℓ : ℝ))⁻¹ * (Real.sqrt (ℓ : ℝ))⁻¹ = (ℓ : ℝ)⁻¹ := by
    rw [← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg ℓ)]
  have hAtA : Aᴴ * A = empGram ψ ℓ z := by
    ext i j; simp only [A, Matrix.mul_apply, empGram, Matrix.of_apply, Matrix.conjTranspose_apply,
      star_trivial, empDesignMatrix_def]
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ψ ((timeShift d ^ (-(k : ℤ))) z) i *
      ψ ((timeShift d ^ (-(k : ℤ))) z) j) ℓ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← hsq]; ring
  have hAtb : Aᴴ.toEuclideanLin b = empCross ψ r ℓ z := by
    ext i; change (Aᴴ *ᵥ b.ofLp) i = (ℓ : ℝ)⁻¹ * ∑ k ∈ Finset.range ℓ,
      r ((timeShift d ^ (-(k : ℤ))) z) * ψ ((timeShift d ^ (-(k : ℤ))) z) i
    rw [Matrix.mulVec, dotProduct, ← Fin.sum_univ_eq_sum_range (fun k ↦
      r ((timeShift d ^ (-(k : ℤ))) z) * ψ ((timeShift d ^ (-(k : ℤ))) z) i) ℓ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      change (Real.sqrt (ℓ : ℝ))⁻¹ * ψ ((timeShift d ^ (-(k.1 : ℤ))) z) i *
        ((Real.sqrt (ℓ : ℝ))⁻¹ * r ((timeShift d ^ (-(k.1 : ℤ))) z)) = _; rw [← hsq]; ring
  have hstat := Matrix.tikhonovMatrix_stationary_eq A b hlam
  dsimp only at hstat; change Aᴴ.toEuclideanLin (A.toEuclideanLin W - b) + lam • W = 0 at hstat
  rw [map_sub, hAtb, show Aᴴ.toEuclideanLin (A.toEuclideanLin W) = (empGram ψ ℓ z).toEuclideanLin W
    by rw [← hAtA]; ext i; exact congr_fun (Matrix.mulVec_mulVec W.ofLp Aᴴ A) i] at hstat
  exact sub_eq_zero.mp (by convert hstat using 1; exact (sub_add_eq_add_sub _ _ _).symm)

private lemma abs_quad_le_entryL1Norm (M : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : |v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)| ≤ entryL1Norm M * ‖v‖ ^ 2 := by
  rw [show v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = ∑ i : Fin m, ∑ j : Fin m, M i j * (v i * v j) by
      rw [dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring, entryL1Norm, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_mul, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j)
    (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)

private lemma exists_coercivity_on_ker_orthogonal {μ : Measure (SeqSpace d)}
    {ψ : SeqSpace d → EuclideanSpace ℝ (Fin m)} (hψ : MemLp ψ 2 μ) {v₀ : EuclideanSpace ℝ (Fin m)}
    (hv₀_mem : v₀ ∈ (LinearMap.ker (popGram μ ψ).toEuclideanLin)ᗮ) (hv₀_ne : v₀ ≠ 0) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ v ∈ (LinearMap.ker (popGram μ ψ).toEuclideanLin)ᗮ,
      σ₀ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (popGram μ ψ *ᵥ v.ofLp) := by
  let K := LinearMap.ker (popGram μ ψ).toEuclideanLin
  let q : EuclideanSpace ℝ (Fin m) → ℝ := fun v ↦ v.ofLp ⬝ᵥ (popGram μ ψ *ᵥ v.ofLp)
  obtain ⟨v_min, hv_min_mem, hv_min_le⟩ := ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1
      ).inter_left (Submodule.isClosed_of_finiteDimensional Kᗮ)).exists_isMinOn
    ⟨‖v₀‖⁻¹ • v₀, Kᗮ.smul_mem _ hv₀_mem, by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]⟩
    ((continuous_id.inner (LinearMap.continuous_of_finiteDimensional
      (popGram μ ψ).toEuclideanLin)).congr fun v ↦ inner_toEuclideanLin_eq_dotProduct _ v v
      ).continuousOn
  have hq_nn : 0 ≤ q v_min :=
    (integral_nonneg fun _ ↦ sq_nonneg (inner ℝ v_min (ψ _))).trans_eq
      (quad_popGram_eq_integral hψ v_min).symm
  refine ⟨q v_min, lt_of_le_of_ne hq_nn fun hzero ↦ ?_, fun v hv ↦ ?_⟩
  · have hae0 : ∀ᵐ z ∂μ, inner ℝ v_min (ψ z) = 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦
        sq_nonneg _) (hψ.const_inner v_min).integrable_sq).mp
        ((quad_popGram_eq_integral hψ v_min).symm.trans hzero.symm)] with z hz
      exact sq_eq_zero_iff.mp hz
    have hv_in_K : v_min ∈ K := by
      change (popGram μ ψ).toEuclideanLin v_min = 0; ext i
      change (popGram μ ψ *ᵥ v_min.ofLp) i = 0; rw [Matrix.mulVec, dotProduct]
      rw [show ∑ j : Fin m, popGram μ ψ i j * v_min j = ∫ z, ψ z i * inner ℝ v_min (ψ z) ∂μ by
        simp_rw [show ∀ z : SeqSpace d, ψ z i * inner ℝ v_min (ψ z) =
            ∑ j : Fin m, v_min j * (ψ z i * ψ z j) from fun z ↦ by
          rw [PiLp.inner_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
            simp only [RCLike.inner_apply, conj_trivial]; ring]
        conv_rhs => rw [integral_finsetSum _ fun j _ ↦ by simpa only [Pi.mul_apply] using
          ((memLp_coord_of_memLp hψ i).integrable_mul (memLp_coord_of_memLp hψ j)).const_mul _]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [integral_const_mul, popGram, Matrix.of_apply]; ring]
      exact integral_eq_zero_of_ae (by filter_upwards [hae0] with z hz; simp [hz])
    simpa [(inner_self_eq_zero (𝕜 := ℝ)).mp ((Submodule.mem_orthogonal K v_min).mp
      hv_min_mem.1 v_min hv_in_K), Metric.mem_sphere] using hv_min_mem.2
  · by_cases hv0 : v = 0
    · simp [hv0]
    · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hscale : q v = ‖v‖ ^ 2 * q (‖v‖⁻¹ • v) := by
        dsimp only [q]; rw [quad_popGram_eq_integral hψ, quad_popGram_eq_integral hψ,
          ← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
        dsimp only; rw [real_inner_smul_left, mul_pow, inv_pow]
        have hne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'; field_simp
      change q v_min * ‖v‖ ^ 2 ≤ q v; rw [hscale]
      have hqu : q v_min ≤ q (‖v‖⁻¹ • v) :=
        hv_min_le ⟨Kᗮ.smul_mem _ hv, by simp [norm_smul, inv_mul_cancel₀ hpos.ne']⟩
      nlinarith [sq_nonneg ‖v‖]

private lemma abs_empLoss_sub_popLoss_le {μ : Measure (SeqSpace d)}
    {ψ : SeqSpace d → EuclideanSpace ℝ (Fin m)} (hψ : MemLp ψ 2 μ)
    {r : SeqSpace d → ℝ} (hr : MemLp r 2 μ) (ℓ : ℕ) (z : SeqSpace d)
    {R_W : ℝ} {W : EuclideanSpace ℝ (Fin m)} (hW : ‖W‖ ≤ R_W) :
    |(ℓ : ℝ)⁻¹ * ∑ k ∈ Finset.range ℓ, (inner ℝ W (ψ ((timeShift d ^ (-(k : ℤ))) z)) -
        r ((timeShift d ^ (-(k : ℤ))) z)) ^ 2 - popLoss μ ψ r W| ≤
      entryL1Norm (empGram ψ ℓ z - popGram μ ψ) * R_W ^ 2 +
        2 * ‖empCross ψ r ℓ z - popCross μ ψ r‖ * R_W + |(ℓ : ℝ)⁻¹ * ∑ k ∈ Finset.range ℓ,
          (r ((timeShift d ^ (-(k : ℤ))) z)) ^ 2 - ∫ y, (r y) ^ 2 ∂μ| := by
  let dG := empGram ψ ℓ z - popGram μ ψ; let db := empCross ψ r ℓ z - popCross μ ψ r
  let dc := (ℓ : ℝ)⁻¹ * ∑ k ∈ Finset.range ℓ, (r ((timeShift d ^ (-(k : ℤ))) z)) ^ 2 -
    ∫ y, (r y) ^ 2 ∂μ
  rw [show (ℓ : ℝ)⁻¹ * ∑ k ∈ Finset.range ℓ, (inner ℝ W (ψ ((timeShift d ^ (-(k : ℤ))) z)) -
        r ((timeShift d ^ (-(k : ℤ))) z)) ^ 2 = W.ofLp ⬝ᵥ (empGram ψ ℓ z *ᵥ W.ofLp) -
        2 * inner ℝ W (empCross ψ r ℓ z) + (ℓ : ℝ)⁻¹ * ∑ k ∈ Finset.range ℓ,
        (r ((timeShift d ^ (-(k : ℤ))) z)) ^ 2 by
      rw [empGram_inner_eq, empCross_inner_eq, ← mul_assoc, mul_comm 2, mul_assoc, ← mul_sub,
        ← mul_add, Finset.mul_sum]; conv_rhs =>
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    popLoss_expand hψ hr, show W.ofLp ⬝ᵥ (empGram ψ ℓ z *ᵥ W.ofLp) -
      2 * inner ℝ W (empCross ψ r ℓ z) + (ℓ : ℝ)⁻¹ * ∑ k ∈ Finset.range ℓ,
        (r ((timeShift d ^ (-(k : ℤ))) z)) ^ 2 - (W.ofLp ⬝ᵥ (popGram μ ψ *ᵥ W.ofLp) -
        2 * inner ℝ W (popCross μ ψ r) + ∫ y, (r y) ^ 2 ∂μ) =
      W.ofLp ⬝ᵥ (dG *ᵥ W.ofLp) - 2 * inner ℝ W db + dc by
      dsimp only [dG, db, dc]; rw [Matrix.sub_mulVec, dotProduct_sub, inner_sub_right]; ring]
  have h1 := (abs_quad_le_entryL1Norm dG W).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hW 2)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have h2 : |2 * inner ℝ W db| ≤ 2 * ‖db‖ * R_W := by
    rw [abs_mul, abs_of_pos two_pos]; nlinarith [abs_real_inner_le_norm W db, norm_nonneg db]
  linarith [abs_add_le (W.ofLp ⬝ᵥ (dG *ᵥ W.ofLp) - 2 * inner ℝ W db) dc,
    abs_sub (W.ofLp ⬝ᵥ (dG *ᵥ W.ofLp)) (2 * inner ℝ W db)]

/-- **Key Tikhonov Convergence Theorem.** For any stationary ergodic probability process `μ`,
square-integrable feature map `ψ : (ℝ^d)^ℤ → ℝ^m`, and square-integrable target `r : (ℝ^d)^ℤ → ℝ`,
for `μ`-almost every realization `z`, every `W₀ ∈ ℝ^m`, every `ε > 0`, and every `λ* > 0` with
`λ* * ‖W₀‖² < ε / 4`, there exists `L₀` such that the empirical Tikhonov minimizers achieve
population loss `< popLoss(W₀) + ε` uniformly for all `ℓ ≥ L₀` (`0 < ℓ`) and all
`lam ∈ (0, λ*)`. Handles both invertible and singular population Gram matrices. -/
theorem ae_tendsto_popLoss_empTikhonovMinimizer_uniform
    {μ : Measure (SeqSpace d)} [IsProbabilityMeasure μ] (herg : IsErgodicProcess μ)
    {ψ : SeqSpace d → EuclideanSpace ℝ (Fin m)} (hψ : MemLp ψ 2 μ)
    {r : SeqSpace d → ℝ} (hr : MemLp r 2 μ) :
    ∀ᵐ z ∂μ, ∀ (W₀ : EuclideanSpace ℝ (Fin m)) {ε lamStar : ℝ},
      0 < ε → 0 < lamStar → lamStar * ‖W₀‖ ^ 2 < ε / 4 →
      ∃ L₀ : ℕ, ∀ ℓ : ℕ, L₀ ≤ ℓ → 0 < ℓ → ∀ lam ∈ Set.Ioo (0 : ℝ) lamStar,
        popLoss μ ψ r (empTikhonovMinimizer ψ r ℓ lam z) < popLoss μ ψ r W₀ + ε := by
  let G := popGram μ ψ; let b := popCross μ ψ r; let c := ∫ y, (r y) ^ 2 ∂μ
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := LinearMap.ker G.toEuclideanLin
  let eK := Module.finBasis ℝ K
  have hK_ae : ∀ v ∈ K, ∀ᵐ y ∂μ, inner ℝ v (ψ y) = 0 := fun v hv ↦ by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦
      sq_nonneg _) (hψ.const_inner v).integrable_sq).mp (by
        rw [← quad_popGram_eq_integral hψ v, ← inner_toEuclideanLin_eq_dotProduct]
        change inner ℝ v (G.toEuclideanLin v) = 0; rw [hv, inner_zero_right])] with y hy
    exact sq_eq_zero_iff.mp hy
  have hK_traj : ∀ᵐ z ∂μ, ∀ (k : ℕ) (v : EuclideanSpace ℝ (Fin m)),
      v ∈ K → inner ℝ v (ψ ((timeShift d ^ (-(k : ℤ))) z)) = 0 := by
    filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ ae_all_iff.mpr fun q : Fin (Module.finrank ℝ K) ↦
      (herg.isStationaryProcess.measurePreserving_zpow (-(k : ℤ))).quasiMeasurePreserving.ae
        (hK_ae (eK q) (eK q).2)] with z hz k v hv
    rw [show v = ∑ q, (eK.repr ⟨v, hv⟩ q) • (eK q : EuclideanSpace ℝ (Fin m)) by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        (congr_arg Subtype.val (eK.sum_repr ⟨v, hv⟩)).symm, sum_inner]
    exact Finset.sum_eq_zero fun q _ ↦ by rw [real_inner_smul_left, hz k q, mul_zero]
  filter_upwards [hK_traj, ae_all_iff.mpr fun i : Fin m ↦ ae_all_iff.mpr fun j : Fin m ↦
    ergodic_birkhoff_backward herg ((memLp_coord_of_memLp hψ i).integrable_mul
      (memLp_coord_of_memLp hψ j)), ae_all_iff.mpr fun i : Fin m ↦ ergodic_birkhoff_backward herg
        (hr.integrable_mul (memLp_coord_of_memLp hψ i)),
    ergodic_birkhoff_backward herg hr.integrable_sq] with z hzK hzG' hzb' hzc'
  intro W₀ ε lamStar hε hlamStar hlamW₀
  have hW_orth : ∀ (ℓ : ℕ) {lam : ℝ}, 0 < lam → empTikhonovMinimizer ψ r ℓ lam z ∈ Kᗮ :=
    fun ℓ lam hlam ↦ (Submodule.mem_orthogonal K _).mpr fun v hv ↦ by
      have hinner := congr_arg (inner ℝ v) (empTikhonovMinimizer_normal_eq ψ r ℓ hlam z)
      rw [inner_add_right, real_inner_smul_right, inner_toEuclideanLin_eq_dotProduct,
        empGram_inner_eq, empCross_inner_eq,
        Finset.sum_eq_zero (fun k _ ↦ by rw [hzK k v hv, zero_mul]),
        Finset.sum_eq_zero (fun k _ ↦ by rw [hzK k v hv, mul_zero]), mul_zero, zero_add] at hinner
      exact (mul_eq_zero.mp hinner).resolve_left hlam.ne'
  by_cases hKp : ∃ v₀ : EuclideanSpace ℝ (Fin m), v₀ ∈ Kᗮ ∧ v₀ ≠ 0
  · obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hKp
    obtain ⟨σ₀, hσ₀_pos, hcoerc⟩ := exists_coercivity_on_ker_orthogonal hψ hv₀_mem hv₀_ne
    have hG_err : Tendsto (fun ℓ ↦ entryL1Norm (empGram ψ ℓ z - G)) atTop (𝓝 0) :=
      (show (0 : ℝ) = ∑ _i : Fin m, ∑ _j : Fin m, |(0 : ℝ)| by simp) ▸
      tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ by
        simpa [empGram, G, popGram, smul_eq_mul, sub_self] using
          ((hzG' i j).sub (tendsto_const_nhds (x := G i j))).abs
    have hb_err : Tendsto (fun ℓ ↦ ‖empCross ψ r ℓ z - b‖) atTop (𝓝 0) := by
      have hsq : Tendsto (fun ℓ ↦ ∑ i : Fin m, (empCross ψ r ℓ z i - b i) ^ 2) atTop (𝓝 0) :=
        (show (0 : ℝ) = ∑ _i : Fin m, (0 : ℝ) ^ 2 by simp) ▸ tendsto_finsetSum _ fun i _ ↦ by
          simpa [empCross, b, popCross, smul_eq_mul, sub_self] using
            ((hzb' i).sub (tendsto_const_nhds (x := b i))).pow 2
      exact (Real.sqrt_zero ▸ hsq.sqrt).congr fun ℓ ↦ by
        rw [EuclideanSpace.norm_eq]
        exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs])
    obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp ((hG_err.eventually
      (gt_mem_nhds (half_pos hσ₀_pos))).and (hb_err.eventually (gt_mem_nhds zero_lt_one)))
    let M_W : ℝ := 2 * (‖b‖ + 1) / σ₀; let R_W : ℝ := max M_W ‖W₀‖
    have hW_bd : ∀ ℓ ≥ L₁, ∀ lam : ℝ, 0 < lam → ‖empTikhonovMinimizer ψ r ℓ lam z‖ ≤ M_W := by
      intro ℓ hℓ lam hlam; set Wstar := empTikhonovMinimizer ψ r ℓ lam z
      have hinner_eq := congr_arg (inner ℝ Wstar) (empTikhonovMinimizer_normal_eq ψ r ℓ hlam z)
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        inner_toEuclideanLin_eq_dotProduct] at hinner_eq
      have hdiff_quad : |Wstar.ofLp ⬝ᵥ (empGram ψ ℓ z *ᵥ Wstar.ofLp) -
          Wstar.ofLp ⬝ᵥ (G *ᵥ Wstar.ofLp)| ≤ (σ₀ / 2) * ‖Wstar‖ ^ 2 := by
        rw [← dotProduct_sub, ← Matrix.sub_mulVec]
        exact (abs_quad_le_entryL1Norm _ Wstar).trans
          (mul_le_mul_of_nonneg_right (hL₁ ℓ hℓ).1.le (sq_nonneg _))
      have hup : (σ₀ / 2) * ‖Wstar‖ ^ 2 ≤ (‖b‖ + 1) * ‖Wstar‖ := by
        nlinarith [hcoerc Wstar (hW_orth ℓ hlam), (abs_le.mp hdiff_quad).1,
          real_inner_le_norm Wstar (empCross ψ r ℓ z), norm_sub_norm_le (empCross ψ r ℓ z) b,
          (hL₁ ℓ hℓ).2, norm_nonneg Wstar, mul_nonneg hlam.le (sq_nonneg ‖Wstar‖)]
      rcases eq_or_lt_of_le (norm_nonneg Wstar) with h0 | hpos
      · rw [← h0]; dsimp only [M_W]; positivity
      · dsimp only [M_W]; rw [le_div_iff₀ hσ₀_pos]; nlinarith [sq ‖Wstar‖]
    have herr_tend : Tendsto (fun ℓ ↦ entryL1Norm (empGram ψ ℓ z - G) * R_W ^ 2 +
        2 * ‖empCross ψ r ℓ z - b‖ * R_W + |(ℓ : ℝ)⁻¹ * ∑ k ∈ Finset.range ℓ,
          (r ((timeShift d ^ (-(k : ℤ))) z)) ^ 2 - c|) atTop (𝓝 0) :=
      (show (0 : ℝ) = 0 * R_W ^ 2 + 2 * 0 * R_W + 0 by ring) ▸
      ((hG_err.mul_const _).add ((tendsto_const_nhds.mul hb_err).mul_const _)).add
        (by simpa [c, smul_eq_mul, sub_self] using (hzc'.sub (tendsto_const_nhds (x := c))).abs)
    obtain ⟨L₂, hL₂⟩ := Filter.eventually_atTop.mp
      (herr_tend.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))
    refine ⟨max (max L₁ L₂) 1, fun ℓ hℓ _ lam hlam ↦ ?_⟩
    have hunif : ∀ W : EuclideanSpace ℝ (Fin m), ‖W‖ ≤ R_W →
        |(ℓ : ℝ)⁻¹ * ∑ k ∈ Finset.range ℓ, (inner ℝ W (ψ ((timeShift d ^ (-(k : ℤ))) z)) -
            r ((timeShift d ^ (-(k : ℤ))) z)) ^ 2 - popLoss μ ψ r W| < ε / 4 := fun W hW ↦
      (abs_empLoss_sub_popLoss_le hψ hr ℓ z hW).trans_lt
        (hL₂ ℓ ((le_max_right L₁ L₂).trans ((le_max_left _ 1).trans hℓ)))
    set Wstar := empTikhonovMinimizer ψ r ℓ lam z
    have hmin := (isLeast_empTikhonovLoss ψ r ℓ hlam.1 z).2 ⟨W₀, rfl⟩
    rw [empTikhonovLoss_def, empTikhonovLoss_def] at hmin
    linarith [(abs_lt.mp (hunif Wstar ((hW_bd ℓ ((le_max_left L₁ L₂).trans
        ((le_max_left _ 1).trans hℓ)) lam hlam.1).trans (le_max_left _ _)))).1,
      (abs_lt.mp (hunif W₀ (le_max_right _ _))).2, (mul_le_mul_of_nonneg_right hlam.2.le
        (sq_nonneg ‖W₀‖)).trans_lt hlamW₀, mul_nonneg hlam.1.le (sq_nonneg ‖Wstar‖)]
  · push Not at hKp
    have hK_top : K = ⊤ := by
      rw [← K.orthogonal_orthogonal,
        (eq_bot_iff.mpr fun w hw ↦ (Submodule.mem_bot ℝ).mpr (hKp w hw) : Kᗮ = ⊥),
        Submodule.bot_orthogonal_eq_top]
    refine ⟨1, fun ℓ _ _ lam _ ↦ ?_⟩
    have hpop_eq : ∀ W : EuclideanSpace ℝ (Fin m), popLoss μ ψ r W = c := fun W ↦
      integral_congr_ae (by filter_upwards [hK_ae W (hK_top ▸ trivial)] with y hy; simp [hy])
    rw [hpop_eq, hpop_eq]; linarith

/-! ### Part 3: Measurability, continuity, and Fubini–Tikhonov bridge -/

private lemma continuousOn_popLoss_empTikhonovMinimizer {μ : Measure (SeqSpace d)}
    {ψ : SeqSpace d → EuclideanSpace ℝ (Fin m)} (hψ : MemLp ψ 2 μ)
    {r : SeqSpace d → ℝ} (hr : MemLp r 2 μ) (ℓ : ℕ) (z : SeqSpace d) :
    ContinuousOn
      (fun lam : ℝ ↦ popLoss μ ψ r (empTikhonovMinimizer ψ r ℓ lam z)) (Set.Ioi (0 : ℝ)) := by
  let A := empDesignMatrix ψ ℓ z; let b_vec := empTargetVec r ℓ z
  let M : ℝ → Matrix (Fin m) (Fin m) ℝ := fun lam ↦ Aᴴ * A + lam • 1
  have hM : ContinuousOn M (Set.Ioi 0) :=
    continuousOn_const.add (continuousOn_id.smul continuousOn_const)
  have hinv : ContinuousOn (fun lam ↦ (M lam)⁻¹) (Set.Ioi 0) := by
    rw [show (fun lam ↦ (M lam)⁻¹) = fun lam ↦ ((M lam).det)⁻¹ • (M lam).adjugate by
      ext; simp [Matrix.inv_def]]
    exact ((continuous_id.matrix_det.continuousOn.comp hM (Set.mapsTo_univ _ _)).inv₀ fun lam hlam ↦
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.isUnit_conjTranspose_mul_self_add_smul_one A hlam)).ne_zero).smul
      (continuous_id.matrix_adjugate.continuousOn.comp hM (Set.mapsTo_univ _ _))
  have hmin : ContinuousOn (fun lam ↦ empTikhonovMinimizer ψ r ℓ lam z) (Set.Ioi 0) := by
    rw [show (fun lam ↦ empTikhonovMinimizer ψ r ℓ lam z) = fun lam ↦ WithLp.toLp 2 fun i ↦
        ∑ k : Fin ℓ, (∑ j : Fin m, (M lam)⁻¹ i j * A k j) * b_vec k by
      ext lam i; change ((((M lam)⁻¹ * Aᴴ) *ᵥ b_vec.ofLp) i) = _
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]]
    exact (PiLp.continuous_toLp 2 _).continuousOn.comp (continuousOn_pi.mpr fun i ↦
      continuousOn_finsetSum _ fun k _ ↦ (continuousOn_finsetSum _ fun j _ ↦
        (continuousOn_pi.mp (continuousOn_pi.mp hinv i) j).mul continuousOn_const).mul
          continuousOn_const) (Set.mapsTo_univ _ _)
  have hpop : Continuous (popLoss μ ψ r) := by
    rw [show popLoss μ ψ r = fun W ↦ inner ℝ W ((popGram μ ψ).toEuclideanLin W) -
        2 * inner ℝ W (popCross μ ψ r) + ∫ y, (r y) ^ 2 ∂μ from funext fun W ↦ by
      rw [popLoss_expand hψ hr, inner_toEuclideanLin_eq_dotProduct]]
    exact ((continuous_id.inner (LinearMap.continuous_of_finiteDimensional
      (popGram μ ψ).toEuclideanLin)).sub (continuous_const.mul
      (continuous_id.inner continuous_const))).add continuous_const
  exact hpop.continuousOn.comp hmin (Set.mapsTo_univ _ _)

private lemma le_on_Ioo_of_rat {f : ℝ → ℝ} {a C : ℝ} (hf : ContinuousOn f (Set.Ioi 0))
    (hrat : ∀ q : ℚ, (q : ℝ) ∈ Set.Ioo 0 a → f q ≤ C) : ∀ x ∈ Set.Ioo 0 a, f x ≤ C := fun x hx ↦ by
  choose u hlo hhi using fun n : ℕ ↦
    exists_rat_btwn (max_lt hx.1 (sub_lt_self x (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
  exact le_of_tendsto ((hf.continuousAt (Ioi_mem_nhds hx.1)).tendsto.comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le (by
      simpa [sub_zero, max_eq_right hx.1.le] using (tendsto_const_nhds (x := (0 : ℝ))).max
        ((tendsto_const_nhds (x := x)).sub tendsto_one_div_add_atTop_nhds_zero_nat))
      tendsto_const_nhds (fun n ↦ (hlo n).le) (fun n ↦ (hhi n).le)))
    (Filter.Eventually.of_forall fun n ↦
      hrat (u n) ⟨lt_of_le_of_lt (le_max_left _ _) (hlo n), (hhi n).trans hx.2⟩)

private lemma measurable_popLoss_empTikhonovMinimizer {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure (SeqSpace d)} [IsProbabilityMeasure μ]
    {ψ : Ω → SeqSpace d → EuclideanSpace ℝ (Fin m)} (hψ_meas : Measurable (Function.uncurry ψ))
    (hψ_L2 : ∀ ω, MemLp (ψ ω) 2 μ) {r : SeqSpace d → ℝ} (hr_meas : Measurable r)
    (hr_L2 : MemLp r 2 μ) (ℓ : ℕ) (lam : ℝ) :
    Measurable (fun p : Ω × SeqSpace d ↦
      popLoss μ (ψ p.1) r (empTikhonovMinimizer (ψ p.1) r ℓ lam p.2)) := by
  let A : Ω × SeqSpace d → Matrix (Fin ℓ) (Fin m) ℝ := fun p ↦ empDesignMatrix (ψ p.1) ℓ p.2
  let M : Ω × SeqSpace d → Matrix (Fin m) (Fin m) ℝ := fun p ↦ (A p)ᴴ * A p + lam • 1
  let W : Ω × SeqSpace d → EuclideanSpace ℝ (Fin m) :=
    fun p ↦ empTikhonovMinimizer (ψ p.1) r ℓ lam p.2
  have hdet : ∀ {N : Ω × SeqSpace d → Matrix (Fin m) (Fin m) ℝ},
      (∀ i j, Measurable (fun p ↦ N p i j)) → Measurable (fun p ↦ (N p).det) := fun {N} hN ↦
    (show (fun p ↦ (N p).det) = fun p ↦ ∑ σ : Equiv.Perm (Fin m),
      Equiv.Perm.sign σ • ∏ i : Fin m, N p (σ i) i from funext fun _ ↦ Matrix.det_apply _) ▸
    Finset.measurable_sum _ fun σ _ ↦ (Finset.measurable_prod _ fun i _ ↦ hN (σ i) i).const_smul _
  have hG : ∀ i j : Fin m, Measurable (fun ω : Ω ↦ popGram μ (ψ ω) i j) := fun i j ↦
    (((PiLp.continuous_apply 2 _ i).measurable.comp hψ_meas).mul ((PiLp.continuous_apply 2 _ j
      ).measurable.comp hψ_meas)).stronglyMeasurable.integral_prod_right.measurable
  have hb : ∀ i : Fin m, Measurable (fun ω : Ω ↦ popCross μ (ψ ω) r i) := fun i ↦
    ((hr_meas.comp measurable_snd).mul ((PiLp.continuous_apply 2 _ i).measurable.comp
      hψ_meas)).stronglyMeasurable.integral_prod_right.measurable
  have hA : ∀ (k : Fin ℓ) (i : Fin m), Measurable (fun p ↦ A p k i) := fun k i ↦
    measurable_const.mul ((PiLp.continuous_apply 2 _ i).measurable.comp (hψ_meas.comp
      (measurable_fst.prodMk ((timeShift d ^ (-(k.1 : ℤ))).continuous.measurable.comp
        measurable_snd))))
  have hM : ∀ i j : Fin m, Measurable (fun p ↦ M p i j) := fun i j ↦ by
    rw [show (fun p ↦ M p i j) = fun p ↦ (∑ k : Fin ℓ, A p k i * A p k j) +
      (lam • (1 : Matrix (Fin m) (Fin m) ℝ)) i j by ext; simp [M, Matrix.mul_apply]]
    exact (Finset.measurable_sum _ fun k _ ↦ (hA k i).mul (hA k j)).add measurable_const
  have hinv : ∀ i j : Fin m, Measurable (fun p ↦ (M p)⁻¹ i j) := fun i j ↦ by
    rw [show (fun p ↦ (M p)⁻¹ i j) = fun p ↦ ((M p).det)⁻¹ * ((M p).updateRow j (Pi.single i 1)).det
      by ext; simp [Matrix.inv_def, Matrix.adjugate_apply]]
    exact (hdet hM).inv.mul (hdet (N := fun p ↦ (M p).updateRow j (Pi.single i 1)) fun r c ↦ by
      by_cases hr : r = j
      · subst hr; simp [Matrix.updateRow_self]
      · simpa [Matrix.updateRow_ne hr] using hM r c)
  have hW : ∀ i : Fin m, Measurable (fun p ↦ W p i) := fun i ↦ by
    rw [show (fun p ↦ W p i) = fun p ↦ ∑ k : Fin ℓ, (∑ j : Fin m, (M p)⁻¹ i j * A p k j) *
        empTargetVec r ℓ p.2 k by ext p; change ((((M p)⁻¹ * (A p)ᴴ) *ᵥ
        (empTargetVec r ℓ p.2).ofLp) i) = _; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]]
    exact Finset.measurable_sum _ fun k _ ↦ (Finset.measurable_sum _ fun j _ ↦
      (hinv i j).mul (hA k j)).mul (measurable_const.mul
      (hr_meas.comp ((timeShift d ^ (-(k.1 : ℤ))).continuous.measurable.comp measurable_snd)))
  rw [show (fun p : Ω × SeqSpace d ↦ popLoss μ (ψ p.1) r (W p)) = fun p ↦
      (∑ i : Fin m, ∑ j : Fin m, W p i * (popGram μ (ψ p.1) i j * W p j)) -
      2 * (∑ i : Fin m, popCross μ (ψ p.1) r i * W p i) + ∫ y, (r y) ^ 2 ∂μ by
    ext p; rw [popLoss_expand (hψ_L2 p.1) hr_L2]
    refine congrArg (· + _) (congrArg₂ (· - ·) ?_ (congrArg (2 * ·) ?_))
    · rw [dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    · rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial]]
  exact ((Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    (hW i).mul (((hG i j).comp measurable_fst).mul (hW j))).sub (measurable_const.mul
    (Finset.measurable_sum _ fun i _ ↦ ((hb i).comp measurable_fst).mul (hW i)))).add
    measurable_const

/-- **Fubini–Tikhonov Bridge.** Given a random feature family `ψ : Ω → (ℝ^d)^ℤ → ℝ^m`, a
high-probability event `E` on which a uniformly norm-bounded readout `W ω` achieves population loss
`< ε_target`, and a stationary ergodic process `μ`, there exists `lamStar > 0` such that:
1. for `μ`-almost every trajectory `z`, there exists `L₀` achieving population loss
   `< ε_target + ε_slack` with `ν`-probability `≥ 1 - δ` for all `ℓ ≥ L₀` and `lam ∈ (0, lamStar)`;
2. there exists a deterministic `L₀` achieving the same uniform bound with joint `(ν × μ)`
   probability `≥ 1 - δ`. -/
theorem fubini_tikhonov_bridge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure (SeqSpace d)} [IsProbabilityMeasure μ] (herg : IsErgodicProcess μ)
    {ν : Measure Ω} [IsProbabilityMeasure ν] {ψ : Ω → SeqSpace d → EuclideanSpace ℝ (Fin m)}
    (hψ_meas : Measurable (Function.uncurry ψ)) (hψ_L2 : ∀ ω, MemLp (ψ ω) 2 μ)
    {r : SeqSpace d → ℝ} (hr_meas : Measurable r) (hr_L2 : MemLp r 2 μ)
    {E : Set Ω} (hE_meas : MeasurableSet E) {W : Ω → EuclideanSpace ℝ (Fin m)}
    {C_W ε_target ε_slack δ : ℝ} (hW_bd : ∀ ω, ‖W ω‖ ≤ C_W) (hε_slack : 0 < ε_slack)
    (hE_prob : 1 - δ < ν.real E) (hE_loss : ∀ ω ∈ E, popLoss μ (ψ ω) r (W ω) < ε_target) :
    ∃ lamStar : ℝ, 0 < lamStar ∧
      (∀ᵐ z ∂μ, ∃ L₀ : ℕ, ∀ ℓ : ℕ, L₀ ≤ ℓ → 0 < ℓ → ∀ lam ∈ Set.Ioo (0 : ℝ) lamStar,
        1 - δ ≤ ν.real {ω | popLoss μ (ψ ω) r
          (empTikhonovMinimizer (ψ ω) r ℓ lam z) < ε_target + ε_slack}) ∧
      (∃ L₀ : ℕ, 1 - δ ≤ (ν.prod μ).real {p : Ω × SeqSpace d |
        ∀ ℓ : ℕ, L₀ ≤ ℓ → 0 < ℓ → ∀ lam ∈ Set.Ioo (0 : ℝ) lamStar, popLoss μ (ψ p.1) r
            (empTikhonovMinimizer (ψ p.1) r ℓ lam p.2) < ε_target + ε_slack}) := by
  let φ (ω : Ω) (z : SeqSpace d) (ℓ : ℕ) (lam : ℝ) : ℝ :=
    popLoss μ (ψ ω) r (empTikhonovMinimizer (ψ ω) r ℓ lam z)
  let lamStar : ℝ := ε_slack / (16 * (C_W ^ 2 + 1)); have hlamPos : 0 < lamStar := by positivity
  have hlamBd : ∀ ω, lamStar * ‖W ω‖ ^ 2 < (ε_slack / 2) / 4 := fun ω ↦ by
    have hden : (0 : ℝ) < 16 * (C_W ^ 2 + 1) := by positivity
    have h1 : lamStar * ‖W ω‖ ^ 2 < lamStar * (C_W ^ 2 + 1) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hW_bd ω) 2)
        hlamPos.le).trans_lt (mul_lt_mul_of_pos_left (lt_add_one _) hlamPos)
    have h2 : lamStar * (C_W ^ 2 + 1) = ε_slack / 16 := by dsimp only [lamStar]; field_simp
    linarith
  let B : ℕ → Set (Ω × SeqSpace d) := fun L ↦ {p | p.1 ∈ E ∧ ∀ ℓ ≥ L, 0 < ℓ →
    ∀ q : ℚ, (q : ℝ) ∈ Set.Ioo (0 : ℝ) lamStar → φ p.1 p.2 ℓ q ≤ ε_target + ε_slack / 2}
  have hB_meas : ∀ L, MeasurableSet (B L) := fun L ↦
    (show B L = (E ×ˢ Set.univ) ∩ ⋂ ℓ, ⋂ (_ : L ≤ ℓ), ⋂ (_ : 0 < ℓ), ⋂ q : ℚ,
      ⋂ (_ : (q : ℝ) ∈ Set.Ioo (0 : ℝ) lamStar), {p : Ω × SeqSpace d |
        φ p.1 p.2 ℓ q ≤ ε_target + ε_slack / 2} by
      ext p; simp only [B, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
        Set.mem_iInter]; rfl) ▸ (hE_meas.prod MeasurableSet.univ).inter
      (MeasurableSet.iInter fun ℓ ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ measurableSet_le
          (measurable_popLoss_empTikhonovMinimizer hψ_meas hψ_L2 hr_meas hr_L2 ℓ q)
          measurable_const)
  have hB_mono : Monotone B := fun _ _ hL _ hp ↦ ⟨hp.1, fun ℓ hℓ hpos q hq ↦
    hp.2 ℓ (hL.trans hℓ) hpos q hq⟩
  have hB_imp : ∀ {L : ℕ} {p : Ω × SeqSpace d}, p ∈ B L → ∀ ℓ ≥ L, 0 < ℓ →
      ∀ lam ∈ Set.Ioo (0 : ℝ) lamStar, φ p.1 p.2 ℓ lam < ε_target + ε_slack :=
    fun hp ℓ hℓ hpos lam hlam ↦ lt_of_le_of_lt (le_on_Ioo_of_rat
      (continuousOn_popLoss_empTikhonovMinimizer (hψ_L2 _) hr_L2 ℓ _)
      (fun q hq ↦ hp.2 ℓ hℓ hpos q hq) lam hlam) (by linarith)
  let U : Set (Ω × SeqSpace d) := ⋃ L : ℕ, B L; have hU_meas : MeasurableSet U := .iUnion hB_meas
  have hslice_ω : ∀ ω ∈ E, μ (Prod.mk ω ⁻¹' U) = 1 := fun ω hω ↦ by
    have h := prob_compl_eq_one_sub (μ := μ) (s := Prod.mk ω ⁻¹' U)
      (hU_meas.preimage measurable_prodMk_left)
    have h0 : μ (Prod.mk ω ⁻¹' U)ᶜ = 0 := ae_iff.mp <| by
      filter_upwards [ae_tendsto_popLoss_empTikhonovMinimizer_uniform herg (hψ_L2 ω) hr_L2]
        with z hz; obtain ⟨L₀, hL₀⟩ := hz (W ω) (half_pos hε_slack) hlamPos (hlamBd ω)
      exact Set.mem_iUnion.mpr ⟨L₀, hω, fun ℓ hℓ hpos q hq ↦ by
        linarith [hL₀ ℓ hℓ hpos (q : ℝ) hq, hE_loss ω hω]⟩
    rw [h0] at h; exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h.symm)
  have hprod_U : (ν.prod μ) U = ν E := by
    rw [Measure.prod_apply hU_meas, show (fun ω ↦ μ (Prod.mk ω ⁻¹' U)) =
        E.indicator (1 : Ω → ℝ≥0∞) by
      ext ω; by_cases hω : ω ∈ E
      · simp [hω, hslice_ω ω hω]
      · simp [hω, show Prod.mk ω ⁻¹' U = ∅ by ext; simp [U, B, hω]],
      lintegral_indicator_one hE_meas]
  let cut : SeqSpace d → Set Ω := fun z ↦ (fun ω ↦ (ω, z)) ⁻¹' U
  have hae_z : ∀ᵐ z ∂μ, ν (cut z) = ν E := by
    have hsub : ∀ z, ν (cut z) ≤ ν E := fun z ↦
      measure_mono fun ω hω ↦ (Set.mem_iUnion.mp hω).choose_spec.1
    have hint_eq : ∫⁻ z, ν (cut z) ∂μ = ∫⁻ _z, ν E ∂μ := by
      rw [← Measure.prod_apply_symm hU_meas, hprod_U, lintegral_const, measure_univ, mul_one]
    have hdiff : ∫⁻ z, (ν E - ν (cut z)) ∂μ = 0 := by
      rw [lintegral_sub (measurable_measure_prodMk_right hU_meas)
        (by rw [hint_eq, lintegral_const, measure_univ, mul_one]; exact measure_ne_top _ _)
        (Filter.Eventually.of_forall hsub), hint_eq, tsub_self]
    filter_upwards [(lintegral_eq_zero_iff
      (measurable_const.sub (measurable_measure_prodMk_right hU_meas))).mp hdiff] with z hz
    exact le_antisymm (hsub z) (tsub_eq_zero_iff_le.mp hz)
  refine ⟨lamStar, hlamPos, ?_, ?_⟩
  · filter_upwards [hae_z] with z hz; have h1 := tendsto_measure_iUnion_atTop (μ := ν)
      (fun _ _ hL _ h ↦ hB_mono hL h : Monotone fun L ↦ (fun ω ↦ (ω, z)) ⁻¹' B L)
    rw [show (⋃ L : ℕ, (fun ω ↦ (ω, z)) ⁻¹' B L) = cut z by ext; simp [cut, U], hz] at h1
    obtain ⟨L₀, hL₀⟩ := ((((ENNReal.tendsto_toReal (measure_ne_top ν E)).comp h1).congr
      fun _ ↦ rfl).eventually (lt_mem_nhds hE_prob)).exists
    exact ⟨L₀, fun ℓ hℓ hpos lam hlam ↦
      hL₀.le.trans (measureReal_mono fun ω hω ↦ hB_imp hω ℓ hℓ hpos lam hlam)⟩
  · obtain ⟨L₀, hL₀⟩ := ((((ENNReal.tendsto_toReal (measure_ne_top ν E)).comp
      (hprod_U ▸ tendsto_measure_iUnion_atTop (μ := ν.prod μ) hB_mono)).congr
        fun _ ↦ rfl).eventually (lt_mem_nhds hE_prob)).exists
    exact ⟨L₀, hL₀.le.trans (measureReal_mono fun p hp ℓ hℓ hpos lam hlam ↦
      hB_imp hp ℓ hℓ hpos lam hlam)⟩

end GramHelpers

end

end Papers.arxiv_2102_06258
