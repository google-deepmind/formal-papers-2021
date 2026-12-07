module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wiebke Bartolomaeus, Youness Boutaib,
   Sandra Nestler, Holger Rauhut, "Path classification by stochastic linear recurrent neural
   networks", arXiv:2108.03090 (v2), https://arxiv.org/abs/2108.03090, DOI:
   https://doi.org/10.1186/s13662-022-03686-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.EmpiricalProcess.Basic
public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoMoment
public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import PaperLib.Probability.LinearQuadraticGaussian.NonAnticipatingL2
public import PaperLib.Probability.LinearQuadraticGaussian.Picard
public import PaperLib.Probability.LinearQuadraticGaussian.Sensorimotor
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.StochasticFubini
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stochastic Linear Recurrent Neural Networks: Paths, Labels, and SDE Solution

Formalization of the path spaces, binary labels, continuous-time stochastic linear recurrent
neural network (RNN) SDE predicate, variation-of-constants strong $L^2$ solution `rnnState`,
and pathwise uniqueness up to indistinguishability from Bartolomaeus, Boutaib, Nestler, and
Rauhut, *Path classification by stochastic linear recurrent neural networks* (`arXiv:2108.03090v2`).

## Main declarations

* `Papers.arxiv_2108_03090.BinaryLabel`, `pathExtend`, `pathL2Ball`, `pathL1Ball`.
* `Papers.arxiv_2108_03090.IsLinearRNNSDESolution`,
  `isLinearRNNSDESolution_iff_isLinearItoSDESolution`, `rnnState`, `rnnState_ae_eq`,
  `isLinearRNNSDESolution_rnnState`, `indist_rnnState_of_isLinearRNNSDESolution`.

## Source correspondence

* `arXiv:2108.03090`
  `Path-classification-by-stochastic-linear-recurrent-neural-networks.tex`
  (`arXiv:2108.03090v2`), Sections 2.1, 3.1, 3.2, and 4.3.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix RealInnerProductSpace

namespace Papers.arxiv_2108_03090

/-! ### 1. Paths & Binary Labels -/

section PathsAndLabels

/-- Binary classification labels `±1` represented as a subtype of `ℝ`. -/
abbrev BinaryLabel : Type := {v : ℝ // v = 1 ∨ v = -1}

@[simp] theorem binaryLabel_sq (v : BinaryLabel) : (v.1 : ℝ) ^ 2 = 1 := by
  rcases v.2 with h | h <;> rw [h] <;> norm_num

/-- Every binary label is nonzero as a real number. -/
theorem binaryLabel_ne_zero (v : BinaryLabel) : (v.1 : ℝ) ≠ 0 := by
  rcases v.2 with h | h <;> rw [h] <;> norm_num

/-- Zero-extension of a continuous path `x : C(Set.Icc (0 : ℝ) T, E)` to all of `ℝ`. -/
def pathExtend {E : Type*} [TopologicalSpace E] [Zero E] {T : ℝ}
    (x : C(Set.Icc (0 : ℝ) T, E)) (s : ℝ) : E :=
  if h : s ∈ Set.Icc (0 : ℝ) T then x ⟨s, h⟩ else 0

/-- Definitional unfolding lemma for `pathExtend`. -/
theorem pathExtend_def {E : Type*} [TopologicalSpace E] [Zero E] {T : ℝ}
    (x : C(Set.Icc (0 : ℝ) T, E)) :
    pathExtend x = fun s ↦ if h : s ∈ Set.Icc (0 : ℝ) T then x ⟨s, h⟩ else 0 := rfl

@[simp] theorem pathExtend_of_mem {E : Type*} [TopologicalSpace E] [Zero E] {T : ℝ}
    (x : C(Set.Icc (0 : ℝ) T, E)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    pathExtend x s = x ⟨s, hs⟩ := dite_eq_left hs

/-- Outside `[0, T]`, `pathExtend x` evaluates to `0`. -/
theorem pathExtend_of_notMem {E : Type*} [TopologicalSpace E] [Zero E] {T : ℝ}
    (x : C(Set.Icc (0 : ℝ) T, E)) {s : ℝ} (hs : s ∉ Set.Icc (0 : ℝ) T) :
    pathExtend x s = 0 := dite_eq_right hs

/-- `pathExtend x` is continuous on `[0, T]`. -/
theorem continuousOn_pathExtend {E : Type*} [TopologicalSpace E] [Zero E] {T : ℝ}
    (x : C(Set.Icc (0 : ℝ) T, E)) : ContinuousOn (pathExtend x) (Set.Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (Set.Icc (0 : ℝ) T).domRestrict (pathExtend x) = x := by
    ext ⟨s, hs⟩; exact pathExtend_of_mem x hs
  rw [h]; exact x.continuous

/-- `pathExtend x` is Borel measurable. -/
theorem measurable_pathExtend {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [Zero E] {T : ℝ} (x : C(Set.Icc (0 : ℝ) T, E)) :
    Measurable (pathExtend x) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  obtain ⟨V, hVo, hV⟩ :=
    Topology.IsInducing.subtypeVal.isOpen_iff.mp (x.continuous.isOpen_preimage U hU)
  have hpre : pathExtend x ⁻¹' U =
      (Set.Icc (0 : ℝ) T ∩ V) ∪ ((Set.Icc (0 : ℝ) T)ᶜ ∩ pathExtend x ⁻¹' U) :=
    (Set.inter_union_compl (pathExtend x ⁻¹' U) (Set.Icc (0 : ℝ) T)).symm.trans (by
      rw [Set.inter_comm (pathExtend x ⁻¹' U), Set.inter_comm (pathExtend x ⁻¹' U)]
      congr 1; ext s
      by_cases hs : s ∈ Set.Icc (0 : ℝ) T
      · have hsV : s ∈ V ↔ (⟨s, hs⟩ : Set.Icc (0 : ℝ) T) ∈ Subtype.val ⁻¹' V := Iff.rfl
        simp [hs, pathExtend_of_mem, hsV, hV]
      · simp [hs])
  rw [hpre]
  refine (measurableSet_Icc.inter hVo.measurableSet).union ?_
  by_cases h0 : (0 : E) ∈ U
  · rw [Set.inter_eq_left.mpr fun s hs ↦ by simpa [pathExtend_of_notMem x hs] using h0]
    exact measurableSet_Icc.compl
  · have hempty : ((Set.Icc (0 : ℝ) T)ᶜ ∩ pathExtend x ⁻¹' U) = ∅ :=
      Set.eq_empty_of_forall_notMem fun s ⟨hs, hsU⟩ ↦
        h0 (by simpa [pathExtend_of_notMem x hs] using hsU)
    rw [hempty]
    exact MeasurableSet.empty

/-- `pathExtend x` is Bochner integrable on `ℝ` with respect to Lebesgue measure. -/
theorem integrable_pathExtend {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    (x : C(Set.Icc (0 : ℝ) T, E)) : Integrable (pathExtend x) := by
  have hind : (Set.Icc (0 : ℝ) T).indicator (pathExtend x) = pathExtend x := by
    ext s; by_cases hs : s ∈ Set.Icc (0 : ℝ) T <;> simp [hs, pathExtend_of_notMem]
  rw [← hind]
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    (continuousOn_pathExtend x).integrableOn_Icc

/-- `pathExtend x` is interval integrable on every real interval `[a, b]`. -/
theorem intervalIntegrable_pathExtend {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    (x : C(Set.Icc (0 : ℝ) T, E)) (a b : ℝ) : IntervalIntegrable (pathExtend x) volume a b :=
  (integrable_pathExtend x).intervalIntegrable

/-- Pointwise norm of `pathExtend x s` is bounded by the supremum norm `‖x‖`. -/
theorem norm_pathExtend_le {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    (x : C(Set.Icc (0 : ℝ) T, E)) (s : ℝ) : ‖pathExtend x s‖ ≤ ‖x‖ := by
  by_cases hs : s ∈ Set.Icc (0 : ℝ) T
  · rw [pathExtend_of_mem x hs]; exact ContinuousMap.norm_coe_le_norm x ⟨s, hs⟩
  · rw [pathExtend_of_notMem x hs, norm_zero]; exact norm_nonneg x

/-- Closed `L²([0, T])` ball of radius `R` in `C([0, T], EuclideanSpace ℝ (Fin r))`. -/
def pathL2Ball (r : ℕ) (T R : ℝ) : Set (C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) :=
  {x | Real.sqrt (∫ s in (0 : ℝ)..T, ‖pathExtend x s‖ ^ 2) ≤ R}

/-- Definitional unfolding lemma for `pathL2Ball`. -/
theorem pathL2Ball_def (r : ℕ) (T R : ℝ) :
    pathL2Ball r T R = {x | Real.sqrt (∫ s in (0 : ℝ)..T, ‖pathExtend x s‖ ^ 2) ≤ R} := rfl

@[simp] theorem mem_pathL2Ball {r : ℕ} {T R : ℝ}
    {x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))} :
    x ∈ pathL2Ball r T R ↔ Real.sqrt (∫ s in (0 : ℝ)..T, ‖pathExtend x s‖ ^ 2) ≤ R := Iff.rfl

/-- Closed `L¹([0, T])` ball of radius `R` in `C([0, T], EuclideanSpace ℝ (Fin r))`. -/
def pathL1Ball (r : ℕ) (T R : ℝ) : Set (C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) :=
  {x | ∫ s in (0 : ℝ)..T, ‖pathExtend x s‖ ≤ R}

/-- Definitional unfolding lemma for `pathL1Ball`. -/
theorem pathL1Ball_def (r : ℕ) (T R : ℝ) :
    pathL1Ball r T R = {x | ∫ s in (0 : ℝ)..T, ‖pathExtend x s‖ ≤ R} := rfl

@[simp] theorem mem_pathL1Ball {r : ℕ} {T R : ℝ}
    {x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))} :
    x ∈ pathL1Ball r T R ↔ ∫ s in (0 : ℝ)..T, ‖pathExtend x s‖ ≤ R := Iff.rfl

end PathsAndLabels

/-! ### 2. Continuous-Time Stochastic Linear RNN SDE -/

section LinearRNNSDE

private def expMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp (s • A)

private def expMatMul {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (s : ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  expMat (W - 1) s * Sigma

private lemma continuous_expMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Continuous (expMat A) := by
  open scoped Matrix.Norms.L2Operator in exact (differentiable_exp_smul_const ℝ A).continuous

private lemma continuous_expMatMul {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (T : ℝ) (i : Fin n) (k : Fin d) :
    Continuous (fun s : ℝ ↦ expMatMul W Sigma (T - s) i k) := by
  have h1 : Continuous (fun s : ℝ ↦ expMat (W - 1) (T - s)) :=
    (continuous_expMat (W - 1)).comp (continuous_const.sub continuous_id)
  simp_rw [expMatMul, Matrix.mul_apply]
  exact continuous_finsetSum Finset.univ fun j _ ↦
    ((continuous_apply j).comp ((continuous_apply i).comp h1)).mul continuous_const

private lemma expMat_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t s : ℝ) :
    expMat A (t - s) = expMat A t * expMat A (-s) := by
  simp only [expMat, sub_eq_add_neg, add_smul]
  exact Matrix.exp_add_of_commute (t • A) ((-s) • A)
    (((Commute.refl A).smul_left t).smul_right (-s))

private lemma expMat_mul_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    expMat A s * expMat A (-s) = 1 := by
  simp only [expMat]
  rw [← Matrix.exp_add_of_commute (s • A) ((-s) • A)
    (((Commute.refl A).smul_left s).smul_right (-s)), ← add_smul, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero]

private lemma intervalIntegral_mul_expMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) (a b : ℝ) :
    ∫ s in a..b, (A * expMat A s) i j = expMat A b i j - expMat A a i j := by
  open scoped Matrix.Norms.L2Operator in
  let proj : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (continuous_apply j).comp (continuous_apply i) }
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ proj.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' A s))
    ((proj.continuous.comp (continuous_const.mul (continuous_expMat A))).intervalIntegrable a b)

private lemma integral_Ioc_nnvolume_coe {a b : ℝ≥0} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ s in Set.Ioc a b, f (s : ℝ) ∂nnvolume) = ∫ s in (a : ℝ)..(b : ℝ), f s := by
  have hind : (Set.Ioc a b).indicator (fun s : ℝ≥0 ↦ f (s : ℝ)) =
      fun s : ℝ≥0 ↦ (Set.Ioc (a : ℝ) (b : ℝ)).indicator f (s : ℝ) := by
    ext s; have hs' : (s : ℝ) ∈ Set.Ioc (a : ℝ) (b : ℝ) ↔ s ∈ Set.Ioc a b := by simp
    by_cases hs : s ∈ Set.Ioc a b <;> simp [hs, hs']
  rw [← integral_indicator measurableSet_Ioc, hind,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map, map_coe_nnvolume,
    setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (fun s (hx : s ∈ Set.Ioc (a : ℝ) (b : ℝ)) ↦
      a.coe_nonneg.trans hx.1.le),
    intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)]

private lemma comap_volume_restrict_Ioc_eq_timeMeasure (T : ℝ≥0) :
    (volume.restrict (Set.Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ) = timeMeasure T :=
  (NNReal.comap_volume_restrict_Ioc T).trans (timeMeasure_def T).symm

private lemma ae_le_timeMeasure (T : ℝ≥0) : ∀ᵐ s : ℝ≥0 ∂(timeMeasure T), s ≤ T := by
  rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.2

private lemma brownianIntegrable_of_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {f : ℝ≥0 → ℝ} (hf : Continuous f) : BrownianIntegrable ℱ P (fun t (_ : Ω) ↦ f t) := by
  refine ⟨hf.measurable.stronglyMeasurable.comp_measurable ℱ.measurable_fst_predictable,
    fun T ↦ ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hf.continuousOn
  rw [comap_volume_restrict_Ioc_eq_timeMeasure T]
  exact MemLp.of_bound
    ((hf.measurable.stronglyMeasurable.comp_measurable
      ℱ.measurable_fst_predictable).mono ℱ.predictable_le_prod).aestronglyMeasurable
    C ((Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_le_timeMeasure T)).mono
      fun p hp ↦ hC p.1 ⟨bot_le, hp⟩)

private lemma brownianIntegrable_continuous_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {f : ℝ≥0 → ℝ} {H : ℝ≥0 → Ω → ℝ}
    (hf : Continuous f) (hH : BrownianIntegrable ℱ P H) :
    BrownianIntegrable ℱ P (fun t ω ↦ f t * H t ω) := by
  have hpred : IsStronglyPredictable ℱ (fun t ω ↦ f t * H t ω) :=
    (hf.measurable.stronglyMeasurable.comp_measurable ℱ.measurable_fst_predictable).mul
      hH.isStronglyPredictable
  refine ⟨hpred, fun T ↦ ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hf.continuousOn
  have hC_nn : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0 ⟨le_rfl, bot_le⟩)
  rw [comap_volume_restrict_Ioc_eq_timeMeasure T]
  refine ((hH.memLp_timeMeasure T).const_mul C).mono
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_le_timeMeasure T)]
  rintro ⟨t, ω⟩ ht
  change ‖f t * H t ω‖ ≤ ‖C * H t ω‖
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hC_nn]
  exact mul_le_mul_of_nonneg_right (hC t ⟨bot_le, ht⟩) (norm_nonneg _)

private lemma brownianIntegrable_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    BrownianIntegrable ℱ P (hW.itoIntegral H) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hX : IsMultiItoProcess ℱ (fun _ : Unit ↦ W) P (fun _ ↦ hW)
      (hW.itoIntegral H) 0 0 (fun _ ↦ H) := by
    rw [isMultiItoProcess_iff]
    exact ⟨stronglyMeasurable_const, memLp_const 0,
      hW.isStronglyPredictable_itoIntegral hc hH, hW.ae_continuous_itoIntegral hc hH,
      hW.memLp_itoIntegral hc hH,
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩,
      fun _ ↦ hH, fun t ↦ .of_forall fun ω ↦ by simp⟩
  exact hX.brownianIntegrable (fun _ ↦ hc)

private lemma brownianIntegrable_finsetSum {κ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (s : Finset κ) {H : κ → ℝ≥0 → Ω → ℝ} (hH : ∀ k ∈ s, BrownianIntegrable ℱ P (H k)) :
    BrownianIntegrable ℱ P (fun t ω ↦ ∑ k ∈ s, H k t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  | insert a s ha ih =>
    rw [show (fun t ω ↦ ∑ k ∈ insert a s, H k t ω) = H a + fun t ω ↦ ∑ k ∈ s, H k t ω by
      ext t ω; simp [Finset.sum_insert ha]]
    exact (hH a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hH k (Finset.mem_insert_of_mem hk))

private lemma itoIntegral_finsetSum {κ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (s : Finset κ) {H : κ → ℝ≥0 → Ω → ℝ} (hH : ∀ k ∈ s, BrownianIntegrable ℱ P (H k)) :
    BrownianIntegrable ℱ P (fun t ω ↦ ∑ k ∈ s, H k t ω) ∧
      hW.itoIntegral (fun t ω ↦ ∑ k ∈ s, H k t ω) ≡ᵐ[P]
        fun t ω ↦ ∑ k ∈ s, hW.itoIntegral (H k) t ω := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨brownianIntegrable_finsetSum s hH, ?_⟩
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (0 : ℝ≥0 → Ω → ℝ) = fun _ _ ↦ 0 := rfl
    exact (hW.itoIntegral_zero_indist hc).mono fun ω hω t ↦ by rw [← h0]; exact hω t
  | insert a s ha ih =>
    have hbi_s := brownianIntegrable_finsetSum s fun k hk ↦ hH k (Finset.mem_insert_of_mem hk)
    rw [show (fun t ω ↦ ∑ k ∈ insert a s, H k t ω) = H a + fun t ω ↦ ∑ k ∈ s, H k t ω by
      ext t ω; simp [Finset.sum_insert ha]]
    filter_upwards [hW.itoIntegral_add_indist hc (hH a (Finset.mem_insert_self a s)) hbi_s,
      ih fun k hk ↦ hH k (Finset.mem_insert_of_mem hk)] with ω h1 h2 t
    simp only [Pi.add_apply] at h1; rw [h1 t, h2 t, Finset.sum_insert ha]

private lemma integrable_continuous_mul_pathExtend {n r : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : Continuous A)
    (u : Matrix (Fin n) (Fin r) ℝ) {T : ℝ}
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (i : Fin n) :
    Integrable (fun s : ℝ ↦ (A s *ᵥ (u *ᵥ (pathExtend x s).ofLp)) i) := by
  let g : ℝ → ℝ := fun s ↦ (A s *ᵥ (u *ᵥ (pathExtend x s).ofLp)) i
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := by
    rw [show g = fun s ↦ ∑ j : Fin n, A s i j *
        ∑ l : Fin r, u j l * (pathExtend x s).ofLp l by ext s; simp [g, Matrix.mulVec, dotProduct]]
    refine continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuous_apply j |>.comp (continuous_apply i |>.comp hA)).continuousOn.mul
        (continuousOn_finsetSum Finset.univ fun l _ ↦ continuousOn_const.mul ?_)
    exact ((continuous_apply l).comp (PiLp.continuous_ofLp 2 fun _ : Fin r ↦ ℝ)).comp_continuousOn
      (continuousOn_pathExtend x)
  have hind : (Set.Icc (0 : ℝ) T).indicator g = g := by
    ext s; by_cases hs : s ∈ Set.Icc (0 : ℝ) T <;> simp [g, hs, pathExtend_of_notMem]
  change Integrable g; rw [← hind]
  exact (integrable_indicator_iff measurableSet_Icc).mpr hg_cont.integrableOn_Icc

private lemma measurable_input_mulVec {n r : ℕ} (u : Matrix (Fin n) (Fin r) ℝ) {T : ℝ}
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (i : Fin n) :
    Measurable (fun s : ℝ≥0 ↦ (u *ᵥ (pathExtend x s).ofLp) i) := by
  rw [show (fun s : ℝ≥0 ↦ (u *ᵥ (pathExtend x s).ofLp) i) =
      fun s : ℝ≥0 ↦ ∑ l : Fin r, u i l * (pathExtend x s).ofLp l by
    ext s; simp [Matrix.mulVec, dotProduct]]
  exact Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul
    (((continuous_apply l).comp (PiLp.continuous_ofLp 2 fun _ : Fin r ↦ ℝ)).measurable.comp
      ((measurable_pathExtend x).comp NNReal.continuous_coe.measurable))

private lemma abs_input_mulVec_le {n r : ℕ} (u : Matrix (Fin n) (Fin r) ℝ) {T : ℝ}
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (i : Fin n) (s : ℝ≥0) :
    |(u *ᵥ (pathExtend x s).ofLp) i| ≤ ∑ l : Fin r, |u i l| * ‖x‖ := by
  rw [show (u *ᵥ (pathExtend x s).ofLp) i = ∑ l : Fin r, u i l * (pathExtend x s).ofLp l by
    simp [Matrix.mulVec, dotProduct]]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((PiLp.norm_apply_le (pathExtend x s) l).trans (norm_pathExtend_le x s)) (abs_nonneg _)

/-- Strong $L^2$ solution predicate for the continuous-time stochastic linear recurrent neural
network SDE $\mathrm{d}y_t = (-y_t + W y_t + u x_t)\,\mathrm{d}t + \Sigma\,\mathrm{d}B_t$,
$y_0 = 0$. -/
def IsLinearRNNSDESolution {n r d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ) (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)))
    (y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin n, IsMultiItoProcess ℱ B P (fun k ↦ hB.coord_isFilteredPreBrownianReal k)
    (fun t ω ↦ (y t ω).ofLp i) 0
    (fun s ω ↦ -(y s ω).ofLp i + (W *ᵥ (y s ω).ofLp) i + (u *ᵥ (pathExtend x s).ofLp) i)
    (fun k _ _ ↦ Sigma i k)

/-- Definitional unfolding lemma for `IsLinearRNNSDESolution`. -/
theorem isLinearRNNSDESolution_def {n r d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ) (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)))
    (y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    IsLinearRNNSDESolution W u Sigma hB T x y =
      ∀ i : Fin n, IsMultiItoProcess ℱ B P (fun k ↦ hB.coord_isFilteredPreBrownianReal k)
        (fun t ω ↦ (y t ω).ofLp i) 0
        (fun s ω ↦ -(y s ω).ofLp i + (W *ᵥ (y s ω).ofLp) i + (u *ᵥ (pathExtend x s).ofLp) i)
        (fun k _ _ ↦ Sigma i k) := rfl

@[simp] theorem isLinearRNNSDESolution_iff {n r d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ) (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)))
    (y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    IsLinearRNNSDESolution W u Sigma hB T x y ↔
      ∀ i : Fin n, IsMultiItoProcess ℱ B P (fun k ↦ hB.coord_isFilteredPreBrownianReal k)
        (fun t ω ↦ (y t ω).ofLp i) 0
        (fun s ω ↦ -(y s ω).ofLp i + (W *ᵥ (y s ω).ofLp) i + (u *ᵥ (pathExtend x s).ofLp) i)
        (fun k _ _ ↦ Sigma i k) := Iff.rfl

/-- Equivalence between `IsLinearRNNSDESolution` and `ProbabilityTheory.IsLinearItoSDESolution`. -/
theorem isLinearRNNSDESolution_iff_isLinearItoSDESolution {n r d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ) (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)))
    (y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    IsLinearRNNSDESolution W u Sigma hB T x y ↔
      ProbabilityTheory.IsLinearItoSDESolution ℱ B P
        (fun k ↦ hB.coord_isFilteredPreBrownianReal k) (fun _ ↦ W - 1)
        (fun s _ ↦ WithLp.toLp 2 (u *ᵥ (pathExtend x s).ofLp)) (fun _ _ ↦ 0)
        (fun k _ _ ↦ WithLp.toLp 2 fun i ↦ Sigma i k) 0 y := by
  rw [isLinearRNNSDESolution_iff, ProbabilityTheory.isLinearItoSDESolution_iff]
  refine forall_congr' fun i ↦ ?_
  have ha : (fun s ω ↦ -(y s ω).ofLp i + (W *ᵥ (y s ω).ofLp) i + (u *ᵥ (pathExtend x s).ofLp) i) =
      fun s ω ↦ ((W - 1) *ᵥ (y s ω).ofLp) i +
        (WithLp.toLp 2 (u *ᵥ (pathExtend x s).ofLp)).ofLp i := by
    ext s ω; simp [Matrix.sub_mulVec]; ring
  have hb : (fun (k : Fin d) (_ : ℝ≥0) (_ : Ω) ↦ Sigma i k) =
      fun k s ω ↦ ((0 : Matrix (Fin n) (Fin n) ℝ) *ᵥ (y s ω).ofLp) i +
        (WithLp.toLp 2 fun j ↦ Sigma j k).ofLp i := by
    ext k s ω; simp
  rw [ha, hb]; rfl

/-- Explicit variation-of-constants strong solution of the stochastic linear RNN SDE. -/
def rnnState {n r d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ) (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)))
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    (∫ s in (0 : ℝ)..(t : ℝ),
      (NormedSpace.exp (((t : ℝ) - s) • (W - 1)) *ᵥ (u *ᵥ (pathExtend x s).ofLp)) i) +
    ∑ j : Fin n, (NormedSpace.exp ((t : ℝ) • (W - 1))) i j *
      ∑ k : Fin d, (hB.coord_isFilteredPreBrownianReal k).itoIntegral
        (fun (s : ℝ≥0) (_ : Ω) ↦ (NormedSpace.exp ((-(s : ℝ)) • (W - 1)) * Sigma) j k) t ω

/-- Pointwise-in-time `P`-almost-sure equality between `rnnState` and the unfactored variation-of-
constants stochastic integral formula. -/
theorem rnnState_ae_eq {n r d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun s ↦ B k s ω))
    (T : ℝ) (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (t : ℝ≥0) :
    rnnState W u Sigma hB T x t =ᵐ[P] fun ω ↦ WithLp.toLp 2 fun i ↦
      (∫ s in (0 : ℝ)..(t : ℝ),
        (NormedSpace.exp (((t : ℝ) - s) • (W - 1)) *ᵥ (u *ᵥ (pathExtend x s).ofLp)) i) +
      ∑ k : Fin d, (hB.coord_isFilteredPreBrownianReal k).itoIntegral
        (fun (s : ℝ≥0) (_ : Ω) ↦ (NormedSpace.exp (((t : ℝ) - (s : ℝ)) • (W - 1)) * Sigma) i k)
        t ω := by
  have := hB.isProbabilityMeasure
  let W₀ : Matrix (Fin n) (Fin n) ℝ := W - 1
  let G (j : Fin n) (k : Fin d) (s : ℝ≥0) (_ : Ω) : ℝ := expMatMul W Sigma (-(s : ℝ)) j k
  have hG_bi (j : Fin n) (k : Fin d) : BrownianIntegrable ℱ P (G j k) := by
    have hc0 : Continuous (fun s : ℝ ↦ expMatMul W Sigma (-s) j k) := by
      simpa only [zero_sub] using continuous_expMatMul W Sigma 0 j k
    exact brownianIntegrable_of_continuous (hc0.comp NNReal.continuous_coe)
  have hcoord (i : Fin n) :
      (fun ω ↦ (rnnState W u Sigma hB T x t ω).ofLp i) =ᵐ[P] fun ω ↦
        (∫ s in (0 : ℝ)..(t : ℝ),
          (expMat W₀ ((t : ℝ) - s) *ᵥ (u *ᵥ (pathExtend x s).ofLp)) i) +
        ∑ k : Fin d, (hB.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun (s : ℝ≥0) (_ : Ω) ↦ expMatMul W Sigma ((t : ℝ) - s) i k) t ω := by
    have hk_eq (k : Fin d) :
        (fun ω ↦ ∑ j : Fin n, expMat W₀ t i j *
          (hB.coord_isFilteredPreBrownianReal k).itoIntegral (G j k) t ω) =ᵐ[P]
        (hB.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun (s : ℝ≥0) (_ : Ω) ↦ expMatMul W Sigma ((t : ℝ) - s) i k) t := by
      obtain ⟨_, hsum_ind⟩ := itoIntegral_finsetSum (hB.coord_isFilteredPreBrownianReal k)
        (hB_cont k) Finset.univ fun j _ ↦ (hG_bi j k).const_mul _
      have hmul_ae (j : Fin n) :=
        ((hB.coord_isFilteredPreBrownianReal k).itoIntegral_const_mul_indist
          (hB_cont k) (hG_bi j k) (expMat W₀ t i j)).ae_eq_eval t
      have hcongr_fn :
          (fun (s : ℝ≥0) (ω : Ω) ↦ ∑ j : Fin n, expMat W₀ t i j * G j k s ω) =
          fun (s : ℝ≥0) (_ : Ω) ↦ expMatMul W Sigma ((t : ℝ) - s) i k := by
        ext s ω
        simp only [G, expMatMul, W₀, expMat_sub (W - 1) (t : ℝ) (s : ℝ), Matrix.mul_apply,
          Finset.mul_sum]
        simp_rw [← mul_assoc]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ (Finset.sum_mul _ _ _).symm
      filter_upwards [hsum_ind.ae_eq_eval t, ae_all_iff.mpr hmul_ae] with ω hs hm
      rw [← hcongr_fn, hs]; exact Finset.sum_congr rfl fun j _ ↦ (hm j).symm
    filter_upwards [ae_all_iff.mpr hk_eq] with ω hω
    have hlhs : (rnnState W u Sigma hB T x t ω).ofLp i =
        (∫ s in (0 : ℝ)..(t : ℝ),
          (expMat W₀ ((t : ℝ) - s) *ᵥ (u *ᵥ (pathExtend x s).ofLp)) i) +
        ∑ j : Fin n, expMat W₀ t i j *
          ∑ k : Fin d, (hB.coord_isFilteredPreBrownianReal k).itoIntegral (G j k) t ω := rfl
    rw [hlhs]; congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ hω k
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  exact WithLp.ofLp_injective 2 (funext hω)

private lemma integrable_detFubini_kernel {n : ℕ} (W₀ : Matrix (Fin n) (Fin n) ℝ)
    (v : ℝ → Fin n → ℝ) (hv_int : ∀ l : Fin n, Integrable (fun r_var ↦ v r_var l))
    (t : ℝ≥0) (i : Fin n) :
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (t : ℝ))
    Integrable (fun p : ℝ × ℝ ↦
      if p.2 ≤ p.1 then ((W₀ * expMat W₀ (p.1 - p.2)) *ᵥ v p.2) i else 0) (μ.prod μ) := by
  intro μ
  have hK_cont (l : Fin n) : Continuous (fun p : ℝ × ℝ ↦ (W₀ * expMat W₀ (p.1 - p.2)) i l) :=
    (continuous_apply l).comp ((continuous_apply i).comp
      (continuous_const.mul ((continuous_expMat W₀).comp (continuous_fst.sub continuous_snd))))
  have hind : (fun p : ℝ × ℝ ↦
      if p.2 ≤ p.1 then ((W₀ * expMat W₀ (p.1 - p.2)) *ᵥ v p.2) i else 0) =
      {p : ℝ × ℝ | p.2 ≤ p.1}.indicator
        (fun p : ℝ × ℝ ↦ ∑ l : Fin n, (W₀ * expMat W₀ (p.1 - p.2)) i l * v p.2 l) := by
    ext p; by_cases hp : p.2 ≤ p.1 <;> simp [hp, Matrix.mulVec, dotProduct]
  have hF_aesm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      if p.2 ≤ p.1 then ((W₀ * expMat W₀ (p.1 - p.2)) *ᵥ v p.2) i else 0) (μ.prod μ) := by
    rw [hind]
    exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ ↦
      (hK_cont l).aestronglyMeasurable.mul
        (hv_int l).integrableOn.aestronglyMeasurable.comp_snd).indicator
      (isClosed_le continuous_snd continuous_fst).measurableSet
  choose C hC using fun l : Fin n ↦
    ((isCompact_Icc (a := (0 : ℝ)) (b := (t : ℝ))).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := (t : ℝ)))).exists_bound_of_continuousOn
      (hK_cont l).continuousOn
  have hC_nn (l : Fin n) : 0 ≤ C l :=
    (norm_nonneg _).trans (hC l (0, 0) ⟨⟨le_rfl, t.coe_nonneg⟩, ⟨le_rfl, t.coe_nonneg⟩⟩)
  refine (integrable_finsetSum Finset.univ fun l _ ↦
    Integrable.comp_snd (μ := μ) ((hv_int l).integrableOn.norm.const_mul (C l))).mono' hF_aesm ?_
  filter_upwards
    [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ Set.Ioc_subset_Icc_self hs),
     Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ Set.Ioc_subset_Icc_self hs)]
    with p hp1 hp2
  split_ifs
  · rw [show ((W₀ * expMat W₀ (p.1 - p.2)) *ᵥ v p.2) i =
        ∑ l : Fin n, (W₀ * expMat W₀ (p.1 - p.2)) i l * v p.2 l by
      simp [Matrix.mulVec, dotProduct]]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦
      by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC l p ⟨hp1, hp2⟩) (norm_nonneg _))
  · rw [norm_zero]; exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hC_nn l) (norm_nonneg _)

private lemma det_fubini_identity {n r : ℕ} (W₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) {T : ℝ}
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (t : ℝ≥0) (i : Fin n) :
    (∫ s in Set.Ioc (0 : ℝ≥0) t,
      (W₀ *ᵥ fun j ↦ ∫ r_var in (0 : ℝ)..(s : ℝ),
        (expMat W₀ ((s : ℝ) - r_var) *ᵥ (u *ᵥ (pathExtend x r_var).ofLp)) j) i ∂nnvolume) =
    (∫ r_var in (0 : ℝ)..(t : ℝ),
      (expMat W₀ ((t : ℝ) - r_var) *ᵥ (u *ᵥ (pathExtend x r_var).ofLp)) i) -
    ∫ r_var in (0 : ℝ)..(t : ℝ), (u *ᵥ (pathExtend x r_var).ofLp) i := by
  let v : ℝ → Fin n → ℝ := fun r_var ↦ u *ᵥ (pathExtend x r_var).ofLp
  have hv_int (l : Fin n) : Integrable (fun r_var ↦ v r_var l) := by
    simpa [v] using integrable_continuous_mul_pathExtend (fun _ ↦ 1) continuous_const u x l
  have hinner_eq (s : ℝ) :
      (W₀ *ᵥ fun j ↦ ∫ r_var in (0 : ℝ)..s, (expMat W₀ (s - r_var) *ᵥ v r_var) j) i =
      ∫ r_var in (0 : ℝ)..s, ((W₀ * expMat W₀ (s - r_var)) *ᵥ v r_var) i := by
    simp only [Matrix.mulVec, dotProduct]
    have hint_j (j : Fin n) : IntervalIntegrable
        (fun r_var ↦ ∑ l : Fin n, expMat W₀ (s - r_var) j l * v r_var l) volume 0 s :=
      (integrable_continuous_mul_pathExtend (fun r_var ↦ expMat W₀ (s - r_var))
        ((continuous_expMat W₀).comp (continuous_const.sub continuous_id)) u x j).intervalIntegrable
    rw [show (∑ j : Fin n, W₀ i j * ∫ r_var in (0 : ℝ)..s,
          ∑ l : Fin n, expMat W₀ (s - r_var) j l * v r_var l) =
        ∑ j : Fin n, ∫ r_var in (0 : ℝ)..s,
          W₀ i j * ∑ l : Fin n, expMat W₀ (s - r_var) j l * v r_var l from
      Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_const_mul (W₀ i j) _).symm]
    rw [← intervalIntegral.integral_finsetSum
      (f := fun j r_var ↦ W₀ i j * ∑ l : Fin n, expMat W₀ (s - r_var) j l * v r_var l)
      fun j _ ↦ (hint_j j).const_mul (W₀ i j)]
    refine intervalIntegral.integral_congr fun r_var _ ↦ ?_
    calc ∑ j : Fin n, W₀ i j * ∑ l : Fin n, expMat W₀ (s - r_var) j l * v r_var l
        = ∑ j : Fin n, ∑ l : Fin n, (W₀ i j * expMat W₀ (s - r_var) j l) * v r_var l :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ (mul_assoc _ _ _).symm
      _ = ∑ l : Fin n, ∑ j : Fin n, (W₀ i j * expMat W₀ (s - r_var) j l) * v r_var l :=
          Finset.sum_comm
      _ = ∑ l : Fin n, (W₀ * expMat W₀ (s - r_var)) i l * v r_var l :=
          Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.mul_apply, Finset.sum_mul]
  rw [integral_Ioc_nnvolume_coe (zero_le : (0 : ℝ≥0) ≤ t)
    (fun s : ℝ ↦ (W₀ *ᵥ fun j ↦ ∫ r_var in (0 : ℝ)..s,
      (expMat W₀ (s - r_var) *ᵥ (u *ᵥ (pathExtend x r_var).ofLp)) j) i),
    intervalIntegral.integral_congr fun s _ ↦ hinner_eq s]
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (t : ℝ))
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let F : ℝ × ℝ → ℝ := fun p ↦
    if p.2 ≤ p.1 then ((W₀ * expMat W₀ (p.1 - p.2)) *ᵥ v p.2) i else 0
  have hF_int : Integrable F (μ.prod μ) := integrable_detFubini_kernel W₀ v hv_int t i
  have hlhs : (∫ s in (0 : ℝ)..(t : ℝ),
      ∫ r_var in (0 : ℝ)..s, ((W₀ * expMat W₀ (s - r_var)) *ᵥ v r_var) i) =
      ∫ p, F p ∂(μ.prod μ) := by
    rw [integral_prod F hF_int, intervalIntegral.integral_of_le t.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hind : (fun r_var ↦ F (s, r_var)) = (Set.Iic s).indicator
        (fun r_var ↦ ((W₀ * expMat W₀ (s - r_var)) *ᵥ v r_var) i) := by
      ext r_var; by_cases hrs : r_var ≤ s <;> simp [F, hrs]
    have hinter : Set.Iic s ∩ Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 s := by
      ext r_var; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs.2⟩⟩
    rw [hind, setIntegral_indicator measurableSet_Iic, Set.inter_comm, hinter,
      intervalIntegral.integral_of_le hs.1.le]
  have hrhs : ∫ p, F p ∂(μ.prod μ) =
      (∫ r_var in (0 : ℝ)..(t : ℝ), (expMat W₀ ((t : ℝ) - r_var) *ᵥ v r_var) i) -
      ∫ r_var in (0 : ℝ)..(t : ℝ), v r_var i := by
    rw [integral_prod_symm F hF_int,
      ← intervalIntegral.integral_sub
        (integrable_continuous_mul_pathExtend (fun r_var ↦ expMat W₀ ((t : ℝ) - r_var))
          ((continuous_expMat W₀).comp (continuous_const.sub continuous_id))
          u x i).intervalIntegrable
        (hv_int i).intervalIntegrable,
      intervalIntegral.integral_of_le t.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun r_var hr ↦ ?_
    have hind : (fun s ↦ F (s, r_var)) = (Set.Ici r_var).indicator
        (fun s ↦ ((W₀ * expMat W₀ (s - r_var)) *ᵥ v r_var) i) := by
      ext s; by_cases hrs : r_var ≤ s <;> simp [F, hrs]
    have hinter : Set.Ici r_var ∩ Set.Ioc (0 : ℝ) (t : ℝ) = Set.Icc r_var (t : ℝ) := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hr.1.trans_le h1, h2⟩⟩
    rw [hind, setIntegral_indicator measurableSet_Ici, Set.inter_comm, hinter,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.2]
    have hcont_l (l : Fin n) :
        Continuous (fun s : ℝ ↦ (W₀ * expMat W₀ (s - r_var)) i l * v r_var l) :=
      ((continuous_apply l).comp ((continuous_apply i).comp
        ((continuous_const : Continuous (fun _ : ℝ ↦ W₀)).mul
          ((continuous_expMat W₀).comp (continuous_id.sub continuous_const))))).mul
        continuous_const
    have hlin : (∫ s in r_var..(t : ℝ), ((W₀ * expMat W₀ (s - r_var)) *ᵥ v r_var) i) =
        ∑ l : Fin n,
          (∫ s in r_var..(t : ℝ), (W₀ * expMat W₀ (s - r_var)) i l) * v r_var l := by
      simp only [Matrix.mulVec, dotProduct]
      rw [intervalIntegral.integral_finsetSum fun l _ ↦ (hcont_l l).intervalIntegrable r_var t]
      exact Finset.sum_congr rfl fun l _ ↦ intervalIntegral.integral_mul_const _ _
    rw [hlin]
    have hftc (l : Fin n) :
        (∫ s in r_var..(t : ℝ), (W₀ * expMat W₀ (s - r_var)) i l) =
        expMat W₀ ((t : ℝ) - r_var) i l - (1 : Matrix (Fin n) (Fin n) ℝ) i l := by
      rw [intervalIntegral.integral_comp_sub_right
        (fun u_var ↦ (W₀ * expMat W₀ u_var) i l) r_var,
        sub_self, intervalIntegral_mul_expMat]; simp [expMat]
    simp_rw [hftc, sub_mul, Finset.sum_sub_distrib]
    congr 1; simp [v, Matrix.mulVec, dotProduct, Matrix.one_apply]
  exact hlhs.trans hrhs

private lemma brownianIntegrable_Ioc_integral_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {w : ℝ≥0 → ℝ} {G : ℝ≥0 → Ω → ℝ}
    (hw : Continuous w) (hG : BrownianIntegrable ℱ P G) (t : ℝ≥0)
    (hclosed : ∃ g : ℝ≥0 → ℝ, Measurable g ∧
      ∀ u_var ∈ Set.Ioc 0 t, (∫ s in Set.Ioc u_var t, w s ∂nnvolume) = g u_var) :
    BrownianIntegrable ℱ P (fun u_var ω' ↦
      (if u_var ∈ Set.Ioc 0 t then ∫ s in Set.Ioc u_var t, w s ∂nnvolume else 0) * G u_var ω') := by
  obtain ⟨g, hg_m, hg_eq⟩ := hclosed
  have htail_m : Measurable (fun u_var : ℝ≥0 ↦
      if u_var ∈ Set.Ioc 0 t then ∫ s in Set.Ioc u_var t, w s ∂nnvolume else 0) := by
    rw [show (fun u_var : ℝ≥0 ↦
        if u_var ∈ Set.Ioc 0 t then ∫ s in Set.Ioc u_var t, w s ∂nnvolume else 0) =
        fun u_var : ℝ≥0 ↦ if u_var ∈ Set.Ioc 0 t then g u_var else 0 by
      ext u_var; split_ifs with hu; exacts [hg_eq u_var hu, rfl]]
    exact Measurable.ite measurableSet_Ioc hg_m measurable_const
  have hpred : IsStronglyPredictable ℱ (fun u_var ω' ↦
      (if u_var ∈ Set.Ioc 0 t then ∫ s in Set.Ioc u_var t, w s ∂nnvolume else 0) * G u_var ω') :=
    (htail_m.stronglyMeasurable.comp_measurable ℱ.measurable_fst_predictable).mul
      hG.isStronglyPredictable
  refine ⟨hpred, fun T' ↦ ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hw.continuousOn
  let B_bnd : ℝ := C * (t : ℝ)
  have hB_nn : 0 ≤ B_bnd := mul_nonneg ((norm_nonneg _).trans (hC 0 ⟨le_rfl, bot_le⟩)) t.coe_nonneg
  rw [comap_volume_restrict_Ioc_eq_timeMeasure T']
  refine ((hG.memLp_timeMeasure T').const_mul B_bnd).mono
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
  filter_upwards with ⟨u_var, ω'⟩
  change |(if u_var ∈ Set.Ioc 0 t then ∫ s in Set.Ioc u_var t, w s ∂nnvolume else 0) *
      G u_var ω'| ≤ ‖B_bnd * G u_var ω'‖
  rw [norm_mul, Real.norm_of_nonneg hB_nn, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  split_ifs with hp
  · have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc u_var t)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    calc |∫ s in Set.Ioc u_var t, w s ∂nnvolume|
        ≤ ∫ s in Set.Ioc u_var t, |w s| ∂nnvolume := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ w s)
      _ ≤ ∫ _ in Set.Ioc u_var t, C ∂nnvolume :=
          setIntegral_mono_on
            (hw.continuousOn.integrableOn_Icc.mono_set
              (Set.Ioc_subset_Ioc_left bot_le |>.trans Set.Ioc_subset_Icc_self)).norm
            (continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            measurableSet_Ioc fun s hs ↦ hC s ⟨bot_le, hs.2⟩
      _ = ((t - u_var : ℝ≥0) : ℝ) * C := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc,
            ENNReal.coe_toReal, mul_comm]
      _ ≤ C * (t : ℝ) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr tsub_le_self)
            ((norm_nonneg _).trans (hC 0 ⟨le_rfl, bot_le⟩))
  · rw [abs_zero]; exact hB_nn

private lemma stochastic_fubini_rnn_sum {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin n) (Fin d) ℝ)
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (t : ℝ≥0) (i : Fin n) (k : Fin d) :
    let W₀ : Matrix (Fin n) (Fin n) ℝ := W - 1
    let G (j : Fin n) (s : ℝ≥0) (_ : Ω) : ℝ := expMatMul W Sigma (-(s : ℝ)) j k
    let M (j : Fin n) (s : ℝ≥0) (ω : Ω) : ℝ :=
      (hB.coord_isFilteredPreBrownianReal k).itoIntegral (G j) s ω
    (fun ω ↦ ∑ l : Fin n, ∫ s in Set.Ioc 0 t,
      (W₀ * expMat W₀ s) i l * (M l s ω - M l 0 ω) ∂nnvolume) =ᵐ[P]
    fun ω ↦ (∑ l : Fin n, expMat W₀ t i l * M l t ω) -
      (hB.coord_isFilteredPreBrownianReal k).itoIntegral (fun _ _ ↦ Sigma i k) t ω := by
  intro W₀ G M
  have := hB.isProbabilityMeasure
  let w_fn (l : Fin n) (s : ℝ≥0) : ℝ := (W₀ * expMat W₀ s) i l
  have hw_cont (l : Fin n) : Continuous (w_fn l) :=
    (continuous_apply l).comp ((continuous_apply i).comp
      (continuous_const.mul ((continuous_expMat W₀).comp NNReal.continuous_coe)))
  have hexp_cont (l : Fin n) : Continuous (fun s : ℝ≥0 ↦ expMat W₀ s i l) :=
    (continuous_apply l).comp ((continuous_apply i).comp
      ((continuous_expMat W₀).comp NNReal.continuous_coe))
  have hG_bi (l : Fin n) : BrownianIntegrable ℱ P (G l) := by
    have hc0 : Continuous (fun s : ℝ ↦ expMatMul W Sigma (-s) l k) := by
      simpa only [zero_sub] using continuous_expMatMul W Sigma 0 l k
    exact brownianIntegrable_of_continuous (hc0.comp NNReal.continuous_coe)
  let K₂ (l : Fin n) : ℝ≥0 → Ω → ℝ := fun u_var ω' ↦
    (if u_var ≤ t then expMat W₀ t i l - expMat W₀ u_var i l else 0) * G l u_var ω'
  have hK₂_bi (l : Fin n) : BrownianIntegrable ℱ P (K₂ l) := by
    have hpred : IsStronglyPredictable ℱ (K₂ l) :=
      ((Measurable.ite measurableSet_Iic (measurable_const.sub (hexp_cont l).measurable)
        measurable_const).stronglyMeasurable.comp_measurable ℱ.measurable_fst_predictable).mul
        (hG_bi l).isStronglyPredictable
    refine ⟨hpred, fun T' ↦ ?_⟩
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
      (hexp_cont l).continuousOn
    let B_bnd : ℝ := |expMat W₀ t i l| + C
    have hB_nn : 0 ≤ B_bnd := add_nonneg (abs_nonneg _)
      ((norm_nonneg _).trans (hC 0 ⟨le_rfl, bot_le⟩))
    rw [comap_volume_restrict_Ioc_eq_timeMeasure T']
    refine ((hG_bi l).memLp_timeMeasure T').const_mul B_bnd |>.mono
      (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
    filter_upwards with ⟨u_var, ω'⟩
    change |K₂ l u_var ω'| ≤ ‖B_bnd * G l u_var ω'‖
    dsimp only [K₂]; rw [norm_mul, Real.norm_of_nonneg hB_nn, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    split_ifs with hp
    · exact (abs_sub _ _).trans (add_le_add le_rfl
        (by simpa only [Real.norm_eq_abs] using hC u_var ⟨bot_le, hp⟩))
    · rw [abs_zero]; exact hB_nn
  have hfub_l (l : Fin n) :
      (fun ω ↦ ∫ s in Set.Ioc 0 t, w_fn l s * (M l s ω - M l 0 ω) ∂nnvolume) =ᵐ[P]
      fun ω ↦ (hB.coord_isFilteredPreBrownianReal k).itoIntegral (K₂ l) t ω := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
      (hw_cont l).continuousOn
    have hfub := (hB.coord_isFilteredPreBrownianReal k).weighted_stochastic_fubini_Ioc_ae_eq
      (hB_cont k) (hG_bi l) (zero_le : (0 : ℝ≥0) ≤ t) (hw_cont l).aestronglyMeasurable
      ⟨C, fun s hs ↦ hC s (Set.Ioc_subset_Icc_self hs)⟩
    have hK₁_bi := brownianIntegrable_Ioc_integral_mul (hw_cont l) (hG_bi l) t
      ⟨fun u_var ↦ expMat W₀ t i l - expMat W₀ u_var i l,
        measurable_const.sub (hexp_cont l).measurable,
        fun u_var hu ↦ by
          rw [integral_Ioc_nnvolume_coe hu.2 (fun s ↦ (W₀ * expMat W₀ s) i l),
            intervalIntegral_mul_expMat]⟩
    have hcongr : (hB.coord_isFilteredPreBrownianReal k).itoIntegral
        (fun u_var ω' ↦ (if u_var ∈ Set.Ioc 0 t then
          ∫ s in Set.Ioc u_var t, w_fn l s ∂nnvolume else 0) * G l u_var ω') ≡ᵐ[P]
        (hB.coord_isFilteredPreBrownianReal k).itoIntegral (K₂ l) := by
      refine (hB.coord_isFilteredPreBrownianReal k).itoIntegral_congr_indist
        (hB_cont k) hK₁_bi (hK₂_bi l).isStronglyPredictable fun T' ↦ ?_
      have hnull : ((timeMeasure T').prod P) (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) = 0 := by
        rw [Measure.prod_prod, timeMeasure_singleton_zero, zero_mul]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨u_var, ω'⟩ hu
      have hu_pos : (0 : ℝ≥0) < u_var := pos_iff_ne_zero.mpr fun h0 ↦ hu ⟨h0, trivial⟩
      dsimp only [Function.uncurry_apply_pair, K₂]
      by_cases hut : u_var ≤ t
      · rw [ite_eq_left ⟨hu_pos, hut⟩, ite_eq_left hut,
          integral_Ioc_nnvolume_coe hut (fun s ↦ (W₀ * expMat W₀ s) i l),
          intervalIntegral_mul_expMat]
      · rw [ite_eq_right (fun h ↦ hut h.2), ite_eq_right hut]
    exact hfub.trans (hcongr.ae_eq_eval t)
  obtain ⟨hsum_bi, hsum_ind⟩ := itoIntegral_finsetSum (hB.coord_isFilteredPreBrownianReal k)
    (hB_cont k) Finset.univ fun l _ ↦ hK₂_bi l
  let H_k : ℝ≥0 → Ω → ℝ := fun u_var ω' ↦
    (∑ l : Fin n, expMat W₀ t i l * G l u_var ω') - Sigma i k
  have hbi1 := (itoIntegral_finsetSum (hB.coord_isFilteredPreBrownianReal k) (hB_cont k)
    Finset.univ fun l _ ↦ (hG_bi l).const_mul (expMat W₀ t i l)).1
  have hbi2 : BrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ Sigma i k) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩
  have hHk_bi : BrownianIntegrable ℱ P H_k := hbi1.sub hbi2
  have hcongr_sum : (hB.coord_isFilteredPreBrownianReal k).itoIntegral
      (fun u_var ω' ↦ ∑ l : Fin n, K₂ l u_var ω') ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal k).itoIntegral
        (fun u_var ω' ↦ if u_var ≤ t then H_k u_var ω' else 0) := by
    refine (hB.coord_isFilteredPreBrownianReal k).itoIntegral_congr_indist
      (hB_cont k) hsum_bi (hHk_bi.ite_le_const t).isStronglyPredictable
      fun T' ↦ .of_forall fun ⟨u_var, ω'⟩ ↦ ?_
    dsimp only [Function.uncurry_apply_pair, K₂, H_k]
    split_ifs with hut
    · simp_rw [sub_mul, Finset.sum_sub_distrib]
      have hid : (∑ l : Fin n, expMat W₀ u_var i l * G l u_var ω') = Sigma i k := by
        have hmul : (∑ l : Fin n, expMat W₀ u_var i l * (expMat W₀ (-u_var) * Sigma) l k) =
            (expMat W₀ u_var * (expMat W₀ (-u_var) * Sigma)) i k := by rw [Matrix.mul_apply]
        dsimp only [G, expMatMul]
        rw [hmul, ← Matrix.mul_assoc, expMat_mul_neg W₀ (u_var : ℝ), Matrix.one_mul]
      exact congrArg (fun x ↦ (∑ l : Fin n, expMat W₀ t i l * G l u_var ω') - x) hid
    · simp
  have hstop := (hB.coord_isFilteredPreBrownianReal k).itoIntegral_indicator_Iic_indist
    (hB_cont k) hHk_bi t
  have hsub := (hB.coord_isFilteredPreBrownianReal k).itoIntegral_sub_indist (hB_cont k) hbi1 hbi2
  have hsum1 := (itoIntegral_finsetSum (hB.coord_isFilteredPreBrownianReal k) (hB_cont k)
    Finset.univ fun l _ ↦ (hG_bi l).const_mul (expMat W₀ t i l)).2
  have hmul (l : Fin n) := (hB.coord_isFilteredPreBrownianReal k).itoIntegral_const_mul_indist
    (hB_cont k) (hG_bi l) (expMat W₀ t i l)
  filter_upwards [ae_all_iff.mpr hfub_l, hsum_ind.ae_eq_eval t,
    hcongr_sum.ae_eq_eval t, hstop.ae_eq_eval t, hsub.ae_eq_eval t, hsum1.ae_eq_eval t,
    ae_all_iff.mpr fun l ↦ (hmul l).ae_eq_eval t] with ω h1 h2 h3 h4 h5 h6 h7
  rw [Finset.sum_congr rfl fun l _ ↦ h1 l, ← h2, h3, h4, min_self]
  change (hB.coord_isFilteredPreBrownianReal k).itoIntegral
    ((fun u_var ω' ↦ ∑ l : Fin n, expMat W₀ t i l * G l u_var ω') - fun _ _ ↦ Sigma i k) t ω = _
  rw [h5]; dsimp only [Pi.sub_apply]; rw [h6]; congr 1
  exact Finset.sum_congr rfl fun l _ ↦ h7 l

private lemma continuous_rnnDetTerm {n r : ℕ} (W₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) {T : ℝ}
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (i : Fin n) :
    Continuous (fun t : ℝ≥0 ↦
      ∫ s in (0 : ℝ)..(t : ℝ), (expMat W₀ ((t : ℝ) - s) *ᵥ (u *ᵥ (pathExtend x s).ofLp)) i) := by
  have hrew : (fun t : ℝ≥0 ↦
      ∫ s in (0 : ℝ)..(t : ℝ), (expMat W₀ ((t : ℝ) - s) *ᵥ (u *ᵥ (pathExtend x s).ofLp)) i) =
      fun t : ℝ≥0 ↦ ∑ j : Fin n, expMat W₀ t i j *
        ∫ s in (0 : ℝ)..(t : ℝ), (expMat W₀ (-s) *ᵥ (u *ᵥ (pathExtend x s).ofLp)) j := by
    ext t
    have hint_j (j : Fin n) : IntervalIntegrable
        (fun s ↦ (expMat W₀ (-s) *ᵥ (u *ᵥ (pathExtend x s).ofLp)) j) volume 0 (t : ℝ) :=
      (integrable_continuous_mul_pathExtend (fun s ↦ expMat W₀ (-s))
        ((continuous_expMat W₀).comp continuous_neg) u x j).intervalIntegrable
    rw [show (∑ j : Fin n, expMat W₀ t i j *
          ∫ s in (0 : ℝ)..(t : ℝ), (expMat W₀ (-s) *ᵥ (u *ᵥ (pathExtend x s).ofLp)) j) =
        ∑ j : Fin n, ∫ s in (0 : ℝ)..(t : ℝ),
          expMat W₀ t i j * (expMat W₀ (-s) *ᵥ (u *ᵥ (pathExtend x s).ofLp)) j from
      Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_const_mul (expMat W₀ t i j) _).symm]
    rw [← intervalIntegral.integral_finsetSum
      (f := fun j s ↦ expMat W₀ t i j * (expMat W₀ (-s) *ᵥ (u *ᵥ (pathExtend x s).ofLp)) j)
      fun j _ ↦ (hint_j j).const_mul (expMat W₀ t i j)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [expMat_sub W₀ (t : ℝ) s, ← Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct]
  rw [hrew]
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  refine ((continuous_apply j).comp ((continuous_apply i).comp
    ((continuous_expMat W₀).comp NNReal.continuous_coe))).mul ?_
  exact (intervalIntegral.continuous_primitive
    (fun a b ↦ (integrable_continuous_mul_pathExtend (fun s ↦ expMat W₀ (-s))
      ((continuous_expMat W₀).comp continuous_neg) u x j).intervalIntegrable)
    0).comp NNReal.continuous_coe

/-- `rnnState` is a strong $L^2$ solution of the stochastic linear RNN SDE
(`IsLinearRNNSDESolution`) whenever every driving Brownian coordinate `B k` has almost surely
continuous sample paths. -/
theorem isLinearRNNSDESolution_rnnState {n r d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (T : ℝ) (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) :
    IsLinearRNNSDESolution W u Sigma hB T x (rnnState W u Sigma hB T x) := by
  have := hB.isProbabilityMeasure
  let W₀ : Matrix (Fin n) (Fin n) ℝ := W - 1
  let detTerm (i : Fin n) (t : ℝ≥0) : ℝ :=
    ∫ s in (0 : ℝ)..(t : ℝ), (expMat W₀ ((t : ℝ) - s) *ᵥ (u *ᵥ (pathExtend x s).ofLp)) i
  let G (j : Fin n) (k : Fin d) (s : ℝ≥0) (_ : Ω) : ℝ := expMatMul W Sigma (-(s : ℝ)) j k
  let M (j : Fin n) (k : Fin d) (t : ℝ≥0) (ω : Ω) : ℝ :=
    (hB.coord_isFilteredPreBrownianReal k).itoIntegral (G j k) t ω
  have hdet_cont (i : Fin n) : Continuous (detTerm i) := continuous_rnnDetTerm W₀ u x i
  have hexp_cont (i j : Fin n) : Continuous (fun t : ℝ≥0 ↦ expMat W₀ t i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp
      ((continuous_expMat W₀).comp NNReal.continuous_coe))
  have hG_bi (j : Fin n) (k : Fin d) : BrownianIntegrable ℱ P (G j k) := by
    have hc0 : Continuous (fun s : ℝ ↦ expMatMul W Sigma (-s) j k) := by
      simpa only [zero_sub] using continuous_expMatMul W Sigma 0 j k
    exact brownianIntegrable_of_continuous (hc0.comp NNReal.continuous_coe)
  have hY_bi (i : Fin n) :
      BrownianIntegrable ℱ P (fun t ω ↦ (rnnState W u Sigma hB T x t ω).ofLp i) := by
    rw [show (fun t ω ↦ (rnnState W u Sigma hB T x t ω).ofLp i) =
        fun t ω ↦ detTerm i t + ∑ j : Fin n, ∑ k : Fin d, expMat W₀ t i j * M j k t ω by
      ext t ω; dsimp only [rnnState, WithLp.ofLp_toLp, detTerm, expMat, expMatMul, M, G, W₀]
      simp_rw [Finset.mul_sum]]
    exact (brownianIntegrable_of_continuous (hdet_cont i)).add
      (brownianIntegrable_finsetSum Finset.univ fun j _ ↦
        brownianIntegrable_finsetSum Finset.univ fun k _ ↦
          brownianIntegrable_continuous_mul (hexp_cont i j)
            (brownianIntegrable_itoIntegral (hB.coord_isFilteredPreBrownianReal k)
              (hB_cont k) (hG_bi j k)))
  have hu_bi (i : Fin n) :
      BrownianIntegrable ℱ P (fun (s : ℝ≥0) (_ : Ω) ↦ (u *ᵥ (pathExtend x s).ofLp) i) := by
    refine ⟨(measurable_input_mulVec u x i).stronglyMeasurable.comp_measurable
      ℱ.measurable_fst_predictable, fun T' ↦ ?_⟩
    rw [comap_volume_restrict_Ioc_eq_timeMeasure T']
    exact MemLp.of_bound
      (((measurable_input_mulVec u x i).stronglyMeasurable.comp_measurable
        ℱ.measurable_fst_predictable).mono ℱ.predictable_le_prod).aestronglyMeasurable
      (∑ l : Fin r, |u i l| * ‖x‖) (.of_forall fun p ↦ abs_input_mulVec_le u x i p.1)
  intro i; rw [isMultiItoProcess_iff]
  refine ⟨stronglyMeasurable_const, memLp_const 0, (hY_bi i).isStronglyPredictable, ?_,
    fun t ↦ ?_, ?_, fun k ↦ (brownianIntegrable_const_iff (P := P)).mpr
      ⟨stronglyMeasurable_const, memLp_const _⟩, fun t ↦ ?_⟩
  · filter_upwards [ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦
      (hB.coord_isFilteredPreBrownianReal k).ae_continuous_itoIntegral (hB_cont k) (hG_bi j k)]
      with ω hω
    simp only [rnnState, WithLp.ofLp_toLp]
    exact (hdet_cont i).add (continuous_finsetSum Finset.univ fun j _ ↦
      (hexp_cont i j).mul (continuous_finsetSum Finset.univ fun k _ ↦ hω j k))
  · simp only [rnnState, WithLp.ofLp_toLp]
    exact (memLp_const _).add (memLp_finsetSum Finset.univ fun j _ ↦
      (memLp_finsetSum Finset.univ fun k _ ↦
        (hB.coord_isFilteredPreBrownianReal k).memLp_itoIntegral
          (hB_cont k) (hG_bi j k) t).const_mul _)
  · rw [show (fun s ω ↦ -(rnnState W u Sigma hB T x s ω).ofLp i +
        (W *ᵥ (rnnState W u Sigma hB T x s ω).ofLp) i + (u *ᵥ (pathExtend x s).ofLp) i) =
        fun s ω ↦ (∑ j : Fin n, W₀ i j * (rnnState W u Sigma hB T x s ω).ofLp j) +
          (u *ᵥ (pathExtend x s).ofLp) i by
      ext s ω; simp [W₀, Matrix.mulVec, dotProduct, Matrix.one_apply, sub_mul,
        Finset.sum_sub_distrib]; ring]
    exact (brownianIntegrable_finsetSum Finset.univ fun j _ ↦
      (hY_bi j).const_mul (W₀ i j)).add (hu_bi i)
  · simp_rw [show ∀ (s : ℝ≥0) (ω : Ω),
        -(rnnState W u Sigma hB T x s ω).ofLp i +
          (W *ᵥ (rnnState W u Sigma hB T x s ω).ofLp) i + (u *ᵥ (pathExtend x s).ofLp) i =
        (W₀ *ᵥ (rnnState W u Sigma hB T x s ω).ofLp) i + (u *ᵥ (pathExtend x s).ofLp) i from
      fun s ω ↦ by simp [W₀, Matrix.sub_mulVec]; ring]
    let w_fn (m l : Fin n) (s : ℝ≥0) : ℝ := (W₀ * expMat W₀ s) m l
    have hw_cont (m l : Fin n) : Continuous (w_fn m l) :=
      (continuous_apply l).comp ((continuous_apply m).comp
        (continuous_const.mul ((continuous_expMat W₀).comp NNReal.continuous_coe)))
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    filter_upwards
      [ae_all_iff.mpr fun l ↦ ae_all_iff.mpr fun k ↦
        (hB.coord_isFilteredPreBrownianReal k).ae_continuous_itoIntegral (hB_cont k) (hG_bi l k),
       ae_all_iff.mpr fun l ↦ ae_all_iff.mpr fun k ↦
        (hB.coord_isFilteredPreBrownianReal k).itoIntegral_zero_ae_eq (hB_cont k) (hG_bi l k),
       ae_all_iff.mpr fun k ↦ stochastic_fubini_rnn_sum W Sigma hB hB_cont t i k]
      with ω hmc hm0 hsk
    have hint1 : IntegrableOn (fun s : ℝ≥0 ↦ (W₀ *ᵥ fun m ↦ detTerm m s) i)
        (Set.Ioc 0 t) nnvolume :=
      (continuous_finsetSum Finset.univ fun m _ ↦
        continuous_const.mul (hdet_cont m)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun s : ℝ≥0 ↦ (u *ᵥ (pathExtend x s).ofLp) i)
        (Set.Ioc 0 t) nnvolume :=
      Integrable.of_bound (measurable_input_mulVec u x i).aestronglyMeasurable
        (∑ l : Fin r, |u i l| * ‖x‖) (.of_forall fun s ↦ abs_input_mulVec_le u x i s)
    have hint12 : IntegrableOn
        (fun s : ℝ≥0 ↦ (W₀ *ᵥ fun m ↦ detTerm m s) i + (u *ᵥ (pathExtend x s).ofLp) i)
        (Set.Ioc 0 t) nnvolume := hint1.add hint2
    have hint_lk (l : Fin n) (k : Fin d) :
        IntegrableOn (fun s : ℝ≥0 ↦ w_fn i l s * (M l k s ω - M l k 0 ω))
          (Set.Ioc 0 t) nnvolume :=
      ((hw_cont i l).mul ((hmc l k).sub continuous_const)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hint_stoch : IntegrableOn (fun s : ℝ≥0 ↦
        ∑ l : Fin n, ∑ k : Fin d, w_fn i l s * (M l k s ω - M l k 0 ω))
        (Set.Ioc 0 t) nnvolume :=
      integrable_finsetSum Finset.univ fun l _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hint_lk l k
    have hsplit_fn : (fun s : ℝ≥0 ↦ (W₀ *ᵥ (rnnState W u Sigma hB T x s ω).ofLp) i +
          (u *ᵥ (pathExtend x s).ofLp) i) =
        fun s : ℝ≥0 ↦ ((W₀ *ᵥ fun m ↦ detTerm m s) i + (u *ᵥ (pathExtend x s).ofLp) i) +
          ∑ l : Fin n, ∑ k : Fin d, w_fn i l s * (M l k s ω - M l k 0 ω) := by
      ext s
      have hstate_eq : (rnnState W u Sigma hB T x s ω).ofLp =
          fun m ↦ detTerm m s + ∑ l : Fin n, expMat W₀ s m l * ∑ k : Fin d, M l k s ω := rfl
      have hlin : (W₀ *ᵥ fun m ↦ detTerm m s +
            ∑ l : Fin n, expMat W₀ s m l * ∑ k : Fin d, M l k s ω) i =
          (W₀ *ᵥ fun m ↦ detTerm m s) i +
            ∑ l : Fin n, ∑ k : Fin d, w_fn i l s * M l k s ω := by
        simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, w_fn,
          Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
      rw [hstate_eq, hlin]
      have hm0' (l : Fin n) (k : Fin d) : M l k 0 ω = 0 := hm0 l k
      simp_rw [hm0', sub_zero]; ring
    change (rnnState W u Sigma hB T x t ω).ofLp i =
      0 + (∫ s in Set.Ioc 0 t, (W₀ *ᵥ (rnnState W u Sigma hB T x s ω).ofLp) i +
        (u *ᵥ (pathExtend x s).ofLp) i ∂nnvolume) +
      ∑ k : Fin d, (hB.coord_isFilteredPreBrownianReal k).itoIntegral (fun _ _ ↦ Sigma i k) t ω
    rw [hsplit_fn, integral_add hint12 hint_stoch, integral_add hint1 hint2,
      det_fubini_identity W₀ u x t i,
      integral_Ioc_nnvolume_coe (zero_le : (0 : ℝ≥0) ≤ t)
        (fun s ↦ (u *ᵥ (pathExtend x s).ofLp) i)]
    have hstoch_int_eq :
        (∫ s in Set.Ioc 0 t,
          ∑ l : Fin n, ∑ k : Fin d, w_fn i l s * (M l k s ω - M l k 0 ω) ∂nnvolume) =
        (∑ l : Fin n, expMat W₀ t i l * ∑ k : Fin d, M l k t ω) -
          ∑ k : Fin d, (hB.coord_isFilteredPreBrownianReal k).itoIntegral
            (fun _ _ ↦ Sigma i k) t ω := by
      rw [integral_finsetSum Finset.univ fun l _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hint_lk l k]
      simp_rw [integral_finsetSum Finset.univ fun k _ ↦ hint_lk _ k]
      rw [Finset.sum_comm]
      have hsk' (k : Fin d) :
          (∑ l : Fin n, ∫ s in Set.Ioc 0 t, w_fn i l s * (M l k s ω - M l k 0 ω) ∂nnvolume) =
          (∑ l : Fin n, expMat W₀ t i l * M l k t ω) -
            (hB.coord_isFilteredPreBrownianReal k).itoIntegral (fun _ _ ↦ Sigma i k) t ω := hsk k
      rw [Finset.sum_congr rfl fun k _ ↦ hsk' k, Finset.sum_sub_distrib]
      congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
    have hstate_t : (rnnState W u Sigma hB T x t ω).ofLp i =
        detTerm i t + ∑ l : Fin n, expMat W₀ t i l * ∑ k : Fin d, M l k t ω := rfl
    rw [hstoch_int_eq, hstate_t, NNReal.coe_zero]; ring

/-- Pathwise uniqueness up to indistinguishability for strong $L^2$ solutions of the stochastic
linear RNN SDE: any solution `y` is `P`-indistinguishable from `rnnState`. -/
theorem indist_rnnState_of_isLinearRNNSDESolution {n r d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (T : ℝ) (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)))
    {y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsLinearRNNSDESolution W u Sigma hB T x y) :
    y ≡ᵐ[P] rnnState W u Sigma hB T x := by
  have := hB.isProbabilityMeasure
  have hy_sde := (isLinearRNNSDESolution_iff_isLinearItoSDESolution W u Sigma hB T x y).mp hy
  have hrnn_sde := (isLinearRNNSDESolution_iff_isLinearItoSDESolution W u Sigma hB T x
    (rnnState W u Sigma hB T x)).mp (isLinearRNNSDESolution_rnnState W u Sigma hB hB_cont T x)
  exact hy_sde.indist hB_cont
    (fun T' i j ↦ ⟨|(W - 1) i j|, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩)
    (fun T' k i j ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩)
    EventuallyEq.rfl hrnn_sde

end LinearRNNSDE

end Papers.arxiv_2108_03090

end
