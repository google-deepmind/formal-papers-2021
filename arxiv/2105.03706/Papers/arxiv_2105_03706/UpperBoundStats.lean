module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Griffin Johnston, Michael Tait, and Craig
   Timmons, "Upper and lower bounds on the size of $B_k[g]$ sets", arXiv:2105.03706 (v2),
   https://arxiv.org/abs/2105.03706. Original paper copyright (c) 2021 Griffin Johnston, Michael
   Tait, and Craig Timmons, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2105_03706.Defs

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.SharpConstant
import Papers.arxiv_2105_03706.GaussianCdf
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Uniform i.i.d. Sampling Model and Moments for $B_k[g]$ Sets

This module formalizes the uniform i.i.d. sampling model, coordinate independence, point-mass
counting bridge, and moment identities in Section 2 of Johnston, Tait, and Timmons
(`arXiv:2105.03706v2`), establishing:

1. **Uniform i.i.d. sampling model on `Fin k → ↥A`**: `sidonCoordMeasure`,
   `sidonSampleMeasure`, `centeredCoordRV`, `sumRV`, `posHalfRV`, `negHalfRV`, and `diffRV`,
   together with their algebraic expansions (`sumRV_eq_sub_intMean`, `diffRV_eq_sub_intMean`).
2. **Independence and counting bridge**: `iIndepFun_centeredCoordRV`,
   `indepFun_posHalfRV_negHalfRV`, and `measureReal_sidonSampleMeasure`.
3. **First, second, and third moments**: `integral_centeredCoordRV`,
   `integral_centeredCoordRV_sq`, `integral_sumRV_sq`, `integral_posHalfRV`, `integral_negHalfRV`,
   `integral_posHalfRV_sq`, `integral_negHalfRV_sq`, `integral_diffRV_sq`, and
   `integral_abs_centeredCoordRV_cube_le`.

## Main declarations

* `Papers.arxiv_2105_03706.sidonCoordMeasure`,
  `Papers.arxiv_2105_03706.sidonSampleMeasure`, `Papers.arxiv_2105_03706.centeredCoordRV`,
  `Papers.arxiv_2105_03706.sumRV`, `Papers.arxiv_2105_03706.posHalfRV`,
  `Papers.arxiv_2105_03706.negHalfRV`, `Papers.arxiv_2105_03706.diffRV`.
* `Papers.arxiv_2105_03706.iIndepFun_centeredCoordRV`,
  `Papers.arxiv_2105_03706.indepFun_posHalfRV_negHalfRV`,
  `Papers.arxiv_2105_03706.measureReal_sidonSampleMeasure`.
* `Papers.arxiv_2105_03706.integral_centeredCoordRV`,
  `Papers.arxiv_2105_03706.integral_centeredCoordRV_sq`,
  `Papers.arxiv_2105_03706.integral_sumRV_sq`,
  `Papers.arxiv_2105_03706.integral_posHalfRV`,
  `Papers.arxiv_2105_03706.integral_negHalfRV`,
  `Papers.arxiv_2105_03706.integral_posHalfRV_sq`,
  `Papers.arxiv_2105_03706.integral_negHalfRV_sq`,
  `Papers.arxiv_2105_03706.integral_diffRV_sq`,
  `Papers.arxiv_2105_03706.integral_abs_centeredCoordRV_cube_le`.

## Source correspondence

* Section 2 (`main.tex:151-174, 221-229`):
  `sidonCoordMeasure`, `sidonSampleMeasure`, `centeredCoordRV`, `sumRV`, `posHalfRV`, `negHalfRV`,
  `diffRV`, independence properties, point-mass counting bridge, and moment identities.
-/

public section

namespace Papers.arxiv_2105_03706

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

/-! ### 1. Uniform i.i.d. Sampling Model on `Fin k → ↥A` -/

/-- Uniform single-coordinate probability measure on the finite subtype `↥A`. -/
noncomputable def sidonCoordMeasure (A : Finset ℤ) : Measure ↥A :=
  (A.card : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional equality unfolding `sidonCoordMeasure`. -/
theorem sidonCoordMeasure_def (A : Finset ℤ) :
    sidonCoordMeasure A = (A.card : ℝ≥0∞)⁻¹ • Measure.count := by
  rfl

/-- Singleton measure under `sidonCoordMeasure`. -/
@[simp]
theorem sidonCoordMeasure_singleton (A : Finset ℤ) (a : ↥A) :
    sidonCoordMeasure A {a} = (A.card : ℝ≥0∞)⁻¹ := by
  rw [sidonCoordMeasure_def, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

/-- Real-valued singleton measure under `sidonCoordMeasure`. -/
@[simp]
theorem sidonCoordMeasure_real_singleton (A : Finset ℤ) (a : ↥A) :
    (sidonCoordMeasure A).real {a} = (A.card : ℝ)⁻¹ := by
  simp [Measure.real]

/-- When `↥A` is nonempty, `sidonCoordMeasure A` is a probability measure. -/
scoped instance instIsProbabilityMeasureSidonCoordMeasure (A : Finset ℤ) [Nonempty ↥A] :
    IsProbabilityMeasure (sidonCoordMeasure A) where
  measure_univ := by
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨(Classical.arbitrary ↥A).1,
      (Classical.arbitrary ↥A).2⟩
    rw [sidonCoordMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_coe, ENat.toENNReal_coe,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)]

/-- Every finite set `A : Finset ℤ` carries a finite `sidonCoordMeasure A`. -/
scoped instance instIsFiniteMeasureSidonCoordMeasure (A : Finset ℤ) :
    IsFiniteMeasure (sidonCoordMeasure A) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · constructor
    rw [sidonCoordMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_coe, Finset.card_empty]
    simp
  · have hne : Nonempty ↥A := hA.to_subtype
    infer_instance

/-- Integral against `sidonCoordMeasure A` equals the empirical average over `A`. -/
theorem integral_sidonCoordMeasure (A : Finset ℤ) (f : ↥A → ℝ) :
    ∫ a, f a ∂(sidonCoordMeasure A) = (A.card : ℝ)⁻¹ * ∑ a : ↥A, f a := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have : IsEmpty ↥(∅ : Finset ℤ) := Finset.instIsEmpty
    rw [integral_of_isEmpty, Finset.card_empty, Nat.cast_zero, inv_zero, zero_mul]
  · have hne : Nonempty ↥A := hA.to_subtype
    rw [integral_fintype Integrable.of_finite]
    simp only [sidonCoordMeasure_real_singleton, smul_eq_mul, Finset.mul_sum]

/-- Uniform product probability measure on `Fin k → ↥A` modeling `k` i.i.d. uniform draws from
`A`. -/
noncomputable def sidonSampleMeasure (k : ℕ) (A : Finset ℤ) : Measure (Fin k → ↥A) :=
  Measure.pi fun _ : Fin k ↦ sidonCoordMeasure A

/-- Definitional equality unfolding `sidonSampleMeasure`. -/
theorem sidonSampleMeasure_def (k : ℕ) (A : Finset ℤ) :
    sidonSampleMeasure k A = Measure.pi fun _ : Fin k ↦ sidonCoordMeasure A := by
  rfl

/-- When `↥A` is nonempty, `sidonSampleMeasure k A` is a probability measure. -/
scoped instance instIsProbabilityMeasureSidonSampleMeasure (k : ℕ) (A : Finset ℤ) [Nonempty ↥A] :
    IsProbabilityMeasure (sidonSampleMeasure k A) := by
  rw [sidonSampleMeasure_def]
  infer_instance

/-- Every `k : ℕ` and `A : Finset ℤ` carry a finite `sidonSampleMeasure k A`. -/
scoped instance instIsFiniteMeasureSidonSampleMeasure (k : ℕ) (A : Finset ℤ) :
    IsFiniteMeasure (sidonSampleMeasure k A) := by
  rw [sidonSampleMeasure_def]
  infer_instance

/-- Point mass of any sample `ω : Fin k → ↥A` under `sidonSampleMeasure k A`. -/
@[simp]
theorem sidonSampleMeasure_singleton (k : ℕ) (A : Finset ℤ) (ω : Fin k → ↥A) :
    sidonSampleMeasure k A {ω} = ((A.card : ℝ≥0∞)⁻¹) ^ k := by
  rw [sidonSampleMeasure_def, Measure.pi_singleton]
  simp [sidonCoordMeasure_singleton]

/-- Real-valued point mass of any sample `ω : Fin k → ↥A` under `sidonSampleMeasure k A`. -/
@[simp]
theorem sidonSampleMeasure_real_singleton (k : ℕ) (A : Finset ℤ) (ω : Fin k → ↥A) :
    (sidonSampleMeasure k A).real {ω} = ((A.card : ℝ) ^ k)⁻¹ := by
  simp [Measure.real, ENNReal.toReal_inv, inv_pow]

/-- Point-mass counting bridge: for any decidable predicate `Q` on `Fin k → ↥A`, the probability
`(sidonSampleMeasure k A).real {ω | Q ω}` equals `(Finset.univ.filter Q).card / A.card ^ k`. -/
theorem measureReal_sidonSampleMeasure {k : ℕ} {A : Finset ℤ}
    (Q : (Fin k → ↥A) → Prop) [DecidablePred Q] :
    (sidonSampleMeasure k A).real {ω | Q ω} =
      ((Finset.univ.filter Q).card : ℝ) / ((A.card : ℝ) ^ k) := by
  have hset : {ω : Fin k → ↥A | Q ω} = ↑(Finset.univ.filter Q) := by
    ext ω
    simp
  rw [hset, ← sum_measureReal_singleton]
  simp only [sidonSampleMeasure_real_singleton, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Expectation under `sidonSampleMeasure k A` equals the uniform average over `Fin k → ↥A`. -/
theorem integral_sidonSampleMeasure (k : ℕ) (A : Finset ℤ) (f : (Fin k → ↥A) → ℝ) :
    ∫ ω, f ω ∂(sidonSampleMeasure k A) =
      (∑ ω : Fin k → ↥A, f ω) / ((A.card : ℝ) ^ k) := by
  rw [integral_fintype Integrable.of_finite]
  simp only [sidonSampleMeasure_real_singleton, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]

/-- The centered `i`-th coordinate random variable `X_i(ω) = (ω i : ℝ) - intMean A`. -/
noncomputable def centeredCoordRV {k : ℕ} (A : Finset ℤ) (i : Fin k) (ω : Fin k → ↥A) : ℝ :=
  ((ω i : ℤ) : ℝ) - intMean A

/-- Definitional equality unfolding `centeredCoordRV`. -/
theorem centeredCoordRV_def {k : ℕ} (A : Finset ℤ) (i : Fin k) :
    centeredCoordRV A i = fun ω ↦ ((ω i : ℤ) : ℝ) - intMean A := by
  rfl

/-- Evaluation of `centeredCoordRV` at a sample `ω`. -/
@[simp, grind =]
theorem centeredCoordRV_apply {k : ℕ} (A : Finset ℤ) (i : Fin k) (ω : Fin k → ↥A) :
    centeredCoordRV A i ω = ((ω i : ℤ) : ℝ) - intMean A := by
  rfl

/-- The centered sum random variable `Z = ∑ i : Fin k, X_i`. -/
noncomputable def sumRV (k : ℕ) (A : Finset ℤ) (ω : Fin k → ↥A) : ℝ :=
  ∑ i : Fin k, centeredCoordRV A i ω

/-- Definitional equality unfolding `sumRV`. -/
theorem sumRV_def (k : ℕ) (A : Finset ℤ) :
    sumRV k A = fun ω ↦ ∑ i : Fin k, centeredCoordRV A i ω := by
  rfl

/-- Evaluation of `sumRV` at a sample `ω`. -/
@[simp, grind =]
theorem sumRV_apply (k : ℕ) (A : Finset ℤ) (ω : Fin k → ↥A) :
    sumRV k A ω = ∑ i : Fin k, centeredCoordRV A i ω := by
  rfl

/-- The positive half-sum random variable `Y₁ = ∑ i < ⌈k/2⌉, X_i`. -/
noncomputable def posHalfRV (k : ℕ) (A : Finset ℤ) (ω : Fin k → ↥A) : ℝ :=
  ∑ i : Fin ((k + 1) / 2), centeredCoordRV A (Fin.castLE (by omega) i) ω

/-- Definitional equality unfolding `posHalfRV`. -/
theorem posHalfRV_def (k : ℕ) (A : Finset ℤ) :
    posHalfRV k A =
      fun ω ↦ ∑ i : Fin ((k + 1) / 2), centeredCoordRV A (Fin.castLE (by omega) i) ω := by
  rfl

/-- Evaluation of `posHalfRV` at a sample `ω`. -/
theorem posHalfRV_apply (k : ℕ) (A : Finset ℤ) (ω : Fin k → ↥A) :
    posHalfRV k A ω =
      ∑ i : Fin ((k + 1) / 2), centeredCoordRV A (Fin.castLE (by omega) i) ω := by
  rfl

/-- The negative half-sum random variable `Y₂ = ∑ j < ⌊k/2⌋, X_{⌈k/2⌉ + j}`. -/
noncomputable def negHalfRV (k : ℕ) (A : Finset ℤ) (ω : Fin k → ↥A) : ℝ :=
  ∑ j : Fin (k / 2),
    centeredCoordRV A
      (Fin.cast (ceil_half_add_floor_half k) (Fin.natAdd ((k + 1) / 2) j)) ω

/-- Definitional equality unfolding `negHalfRV`. -/
theorem negHalfRV_def (k : ℕ) (A : Finset ℤ) :
    negHalfRV k A = fun ω ↦
      ∑ j : Fin (k / 2),
        centeredCoordRV A
          (Fin.cast (ceil_half_add_floor_half k) (Fin.natAdd ((k + 1) / 2) j)) ω := by
  rfl

/-- Evaluation of `negHalfRV` at a sample `ω`. -/
theorem negHalfRV_apply (k : ℕ) (A : Finset ℤ) (ω : Fin k → ↥A) :
    negHalfRV k A ω =
      ∑ j : Fin (k / 2),
        centeredCoordRV A
          (Fin.cast (ceil_half_add_floor_half k) (Fin.natAdd ((k + 1) / 2) j)) ω := by
  rfl

/-- The difference random variable `Y = Y₁ - Y₂`. -/
noncomputable def diffRV (k : ℕ) (A : Finset ℤ) (ω : Fin k → ↥A) : ℝ :=
  posHalfRV k A ω - negHalfRV k A ω

/-- Definitional equality unfolding `diffRV`. -/
theorem diffRV_def (k : ℕ) (A : Finset ℤ) :
    diffRV k A = fun ω ↦ posHalfRV k A ω - negHalfRV k A ω := by
  rfl

/-- Evaluation of `diffRV` at a sample `ω`. -/
@[simp, grind =]
theorem diffRV_apply (k : ℕ) (A : Finset ℤ) (ω : Fin k → ↥A) :
    diffRV k A ω = posHalfRV k A ω - negHalfRV k A ω := by
  rfl

/-- Algebraic expansion of `sumRV` as integer sum minus `k * intMean A`. -/
theorem sumRV_eq_sub_intMean (k : ℕ) (A : Finset ℤ) (ω : Fin k → ↥A) :
    sumRV k A ω = ((∑ i : Fin k, (ω i : ℤ) : ℤ) : ℝ) - (k : ℝ) * intMean A := by
  simp only [sumRV_apply, centeredCoordRV_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, Int.cast_sum]

/-- Algebraic expansion of `diffRV` as integer difference minus
`(((k + 1) / 2 : ℝ) - (k / 2 : ℝ)) * intMean A`. -/
theorem diffRV_eq_sub_intMean (k : ℕ) (A : Finset ℤ) (ω : Fin k → ↥A) :
    diffRV k A ω =
      (((∑ i : Fin ((k + 1) / 2), (ω (Fin.castLE (by omega) i) : ℤ)) -
        (∑ j : Fin (k / 2),
          (ω (Fin.cast (ceil_half_add_floor_half k) (Fin.natAdd ((k + 1) / 2) j)) : ℤ)) :
        ℤ) : ℝ) -
        ((((k + 1) / 2 : ℕ) : ℝ) - ((k / 2 : ℕ) : ℝ)) * intMean A := by
  simp only [diffRV_apply, posHalfRV_apply, negHalfRV_apply, centeredCoordRV_apply,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Int.cast_sub,
    Int.cast_sum]
  ring

/-- The centered coordinate random variables `centeredCoordRV A i` are mutually independent under
`sidonSampleMeasure k A` when `A` is nonempty. -/
theorem iIndepFun_centeredCoordRV {k : ℕ} {A : Finset ℤ} (hA : A.Nonempty) :
    iIndepFun (centeredCoordRV (k := k) A) (sidonSampleMeasure k A) := by
  have hne : Nonempty ↥A := hA.to_subtype
  rw [sidonSampleMeasure_def]
  exact iIndepFun_pi (X := fun (_ : Fin k) (a : ↥A) ↦ ((a : ℤ) : ℝ) - intMean A)
    fun _ ↦ (measurable_of_finite _).aemeasurable

/-- The positive half-sum `posHalfRV k A` and negative half-sum `negHalfRV k A` are independent
under `sidonSampleMeasure k A` when `A` is nonempty. -/
theorem indepFun_posHalfRV_negHalfRV {k : ℕ} {A : Finset ℤ} (hA : A.Nonempty) :
    IndepFun (posHalfRV k A) (negHalfRV k A) (sidonSampleMeasure k A) := by
  let S : Set (Fin k) := {i : Fin k | i.val < (k + 1) / 2}
  let T : Set (Fin k) := {i : Fin k | (k + 1) / 2 ≤ i.val}
  have hST : Disjoint S T := Set.disjoint_left.mpr fun i hiS hiT ↦ by
    change i.val < (k + 1) / 2 at hiS
    change (k + 1) / 2 ≤ i.val at hiT
    omega
  have hindep_sigma := TauCeti.Probability.indep_blockSigma_of_disjoint
    (iIndepFun_centeredCoordRV hA) (fun _ ↦ measurable_of_finite _) hST
  have hpos_meas : Measurable[TauCeti.Probability.blockSigma (centeredCoordRV (k := k) A) S]
      (posHalfRV k A) := by
    rw [posHalfRV_def]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      TauCeti.Probability.measurable_blockSigma_of_mem (show Fin.castLE _ i ∈ S by simp [S])
  have hneg_meas : Measurable[TauCeti.Probability.blockSigma (centeredCoordRV (k := k) A) T]
      (negHalfRV k A) := by
    rw [negHalfRV_def]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      TauCeti.Probability.measurable_blockSigma_of_mem
        (show Fin.cast (ceil_half_add_floor_half k) (Fin.natAdd ((k + 1) / 2) j) ∈ T by
          simp [T])
  exact indep_of_indep_of_le hindep_sigma hpos_meas.comap_le hneg_meas.comap_le

/-- Each centered coordinate `centeredCoordRV A i` has expectation `0` under
`sidonSampleMeasure k A`. -/
theorem integral_centeredCoordRV {k : ℕ} (A : Finset ℤ) (i : Fin k) :
    ∫ ω, centeredCoordRV A i ω ∂(sidonSampleMeasure k A) = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have : IsEmpty (Fin k → ↥(∅ : Finset ℤ)) :=
      ⟨fun ω ↦ (Finset.instIsEmpty : IsEmpty ↥(∅ : Finset ℤ)).false (ω i)⟩
    exact integral_of_isEmpty
  · have hne : Nonempty ↥A := hA.to_subtype
    let f : ↥A → ℝ := fun a ↦ ((a : ℤ) : ℝ) - intMean A
    have heval : ∫ ω : Fin k → ↥A, centeredCoordRV A i ω ∂(sidonSampleMeasure k A) =
        ∫ ω : Fin k → ↥A, f (ω i) ∂(Measure.pi fun _ : Fin k ↦ sidonCoordMeasure A) := rfl
    rw [heval, integral_comp_eval (measurable_of_finite _).aestronglyMeasurable,
      integral_sidonCoordMeasure]
    have hcard_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
    have hsum : ∑ a : ↥A, f a = 0 := by
      dsimp only [f]
      rw [Finset.sum_coe_sort A (fun z ↦ (z : ℝ) - intMean A), Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, intMean_def, mul_div_cancel₀ _ hcard_ne, sub_self]
    rw [hsum, mul_zero]

/-- Each centered coordinate `centeredCoordRV A i` has second moment `intVariance A` under
`sidonSampleMeasure k A`. -/
theorem integral_centeredCoordRV_sq {k : ℕ} (A : Finset ℤ) (i : Fin k) :
    ∫ ω, (centeredCoordRV A i ω) ^ 2 ∂(sidonSampleMeasure k A) = intVariance A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have : IsEmpty (Fin k → ↥(∅ : Finset ℤ)) :=
      ⟨fun ω ↦ (Finset.instIsEmpty : IsEmpty ↥(∅ : Finset ℤ)).false (ω i)⟩
    rw [integral_of_isEmpty, intVariance_empty]
  · have hne : Nonempty ↥A := hA.to_subtype
    let f : ↥A → ℝ := fun a ↦ (((a : ℤ) : ℝ) - intMean A) ^ 2
    have heval : ∫ ω : Fin k → ↥A, (centeredCoordRV A i ω) ^ 2 ∂(sidonSampleMeasure k A) =
        ∫ ω : Fin k → ↥A, f (ω i) ∂(Measure.pi fun _ : Fin k ↦ sidonCoordMeasure A) := rfl
    rw [heval, integral_comp_eval (measurable_of_finite _).aestronglyMeasurable,
      integral_sidonCoordMeasure]
    dsimp only [f]
    simp only [Finset.sum_coe_sort A (fun z ↦ ((z : ℝ) - intMean A) ^ 2), intVariance_def,
      div_eq_inv_mul]

private lemma integral_sum_centeredCoordRV_sq {k m : ℕ} (A : Finset ℤ)
    (f : Fin m → Fin k) (hf : Function.Injective f) :
    ∫ ω, (∑ j : Fin m, centeredCoordRV A (f j) ω) ^ 2 ∂(sidonSampleMeasure k A) =
      (m : ℝ) * intVariance A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · by_cases hm : m = 0
    · subst hm
      simp
    · have : IsEmpty (Fin k → ↥(∅ : Finset ℤ)) :=
        ⟨fun ω ↦ (Finset.instIsEmpty : IsEmpty ↥(∅ : Finset ℤ)).false
          (ω (f ⟨0, Nat.pos_of_ne_zero hm⟩))⟩
      rw [integral_of_isEmpty, intVariance_empty, mul_zero]
  · have hne : Nonempty ↥A := hA.to_subtype
    have hind : iIndepFun (fun j ω ↦ centeredCoordRV A (f j) ω) (sidonSampleMeasure k A) :=
      (iIndepFun_centeredCoordRV hA).precomp hf
    have hsq_exp : ∀ ω : Fin k → ↥A, (∑ j : Fin m, centeredCoordRV A (f j) ω) ^ 2 =
        ∑ j : Fin m, ∑ l : Fin m, centeredCoordRV A (f j) ω * centeredCoordRV A (f l) ω :=
      fun ω ↦ by
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    simp_rw [hsq_exp]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hrow : ∀ j : Fin m,
        (∫ ω, ∑ l : Fin m, centeredCoordRV A (f j) ω * centeredCoordRV A (f l) ω
            ∂(sidonSampleMeasure k A)) = intVariance A := fun j ↦ by
      rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
        Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp_rw [← sq]
        exact integral_centeredCoordRV_sq A (f j)
      · intro l _ hlj
        have hmul := (hind.indepFun hlj.symm).integral_mul_eq_mul_integral
          (measurable_of_finite _).aestronglyMeasurable
          (measurable_of_finite _).aestronglyMeasurable
        change ∫ ω, (centeredCoordRV A (f j) * centeredCoordRV A (f l)) ω
          ∂(sidonSampleMeasure k A) = 0
        rw [hmul, integral_centeredCoordRV, zero_mul]
    simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- The full centered sum `sumRV k A` has second moment `k * intVariance A` under
`sidonSampleMeasure k A`. -/
theorem integral_sumRV_sq (k : ℕ) (A : Finset ℤ) :
    ∫ ω, (sumRV k A ω) ^ 2 ∂(sidonSampleMeasure k A) = (k : ℝ) * intVariance A := by
  simp_rw [sumRV_apply]
  exact integral_sum_centeredCoordRV_sq A id Function.injective_id

/-- The positive half-sum `posHalfRV k A` has expectation `0` under `sidonSampleMeasure k A`. -/
theorem integral_posHalfRV (k : ℕ) (A : Finset ℤ) :
    ∫ ω, posHalfRV k A ω ∂(sidonSampleMeasure k A) = 0 := by
  simp_rw [posHalfRV_apply]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_eq_zero fun _ _ ↦ integral_centeredCoordRV A _

/-- The negative half-sum `negHalfRV k A` has expectation `0` under `sidonSampleMeasure k A`. -/
theorem integral_negHalfRV (k : ℕ) (A : Finset ℤ) :
    ∫ ω, negHalfRV k A ω ∂(sidonSampleMeasure k A) = 0 := by
  simp_rw [negHalfRV_apply]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_eq_zero fun _ _ ↦ integral_centeredCoordRV A _

/-- The positive half-sum `posHalfRV k A` has second moment `((k + 1) / 2) * intVariance A`. -/
theorem integral_posHalfRV_sq (k : ℕ) (A : Finset ℤ) :
    ∫ ω, (posHalfRV k A ω) ^ 2 ∂(sidonSampleMeasure k A) =
      (((k + 1) / 2 : ℕ) : ℝ) * intVariance A := by
  simp_rw [posHalfRV_apply]
  exact integral_sum_centeredCoordRV_sq A (Fin.castLE (by omega))
    (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))

/-- The negative half-sum `negHalfRV k A` has second moment `(k / 2) * intVariance A`. -/
theorem integral_negHalfRV_sq (k : ℕ) (A : Finset ℤ) :
    ∫ ω, (negHalfRV k A ω) ^ 2 ∂(sidonSampleMeasure k A) =
      ((k / 2 : ℕ) : ℝ) * intVariance A := by
  simp_rw [negHalfRV_apply]
  exact integral_sum_centeredCoordRV_sq A
    (fun j ↦ Fin.cast (ceil_half_add_floor_half k) (Fin.natAdd ((k + 1) / 2) j))
    (fun a b h ↦ Fin.ext (by
      have hval := congrArg Fin.val h
      simp only [Fin.val_cast, Fin.val_natAdd] at hval
      omega))

/-- The difference `diffRV k A` has second moment `k * intVariance A` under
`sidonSampleMeasure k A`. -/
theorem integral_diffRV_sq (k : ℕ) (A : Finset ℤ) :
    ∫ ω, (diffRV k A ω) ^ 2 ∂(sidonSampleMeasure k A) = (k : ℝ) * intVariance A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · by_cases hk : k = 0
    · subst hk
      rw [diffRV_def, posHalfRV_def, negHalfRV_def]
      simp
    · have : IsEmpty (Fin k → ↥(∅ : Finset ℤ)) :=
        ⟨fun ω ↦ (Finset.instIsEmpty : IsEmpty ↥(∅ : Finset ℤ)).false
          (ω ⟨0, Nat.pos_of_ne_zero hk⟩)⟩
      rw [integral_of_isEmpty, intVariance_empty, mul_zero]
  · have hmul : ∫ ω, (posHalfRV k A * negHalfRV k A) ω ∂(sidonSampleMeasure k A) =
        (∫ ω, posHalfRV k A ω ∂(sidonSampleMeasure k A)) *
          (∫ ω, negHalfRV k A ω ∂(sidonSampleMeasure k A)) :=
      (indepFun_posHalfRV_negHalfRV hA).integral_mul_eq_mul_integral
        (measurable_of_finite _).aestronglyMeasurable
        (measurable_of_finite _).aestronglyMeasurable
    have hadd : ∫ ω, (posHalfRV k A ω ^ 2 + negHalfRV k A ω ^ 2) ∂(sidonSampleMeasure k A) =
        (∫ ω, posHalfRV k A ω ^ 2 ∂(sidonSampleMeasure k A)) +
          (∫ ω, negHalfRV k A ω ^ 2 ∂(sidonSampleMeasure k A)) :=
      integral_add (f := fun ω ↦ posHalfRV k A ω ^ 2) (g := fun ω ↦ negHalfRV k A ω ^ 2)
        Integrable.of_finite Integrable.of_finite
    have hsub : ∫ ω, ((posHalfRV k A ω ^ 2 + negHalfRV k A ω ^ 2) -
          2 * (posHalfRV k A ω * negHalfRV k A ω)) ∂(sidonSampleMeasure k A) =
        (∫ ω, (posHalfRV k A ω ^ 2 + negHalfRV k A ω ^ 2) ∂(sidonSampleMeasure k A)) -
          ∫ ω, (2 * (posHalfRV k A ω * negHalfRV k A ω)) ∂(sidonSampleMeasure k A) :=
      integral_sub (f := fun ω ↦ posHalfRV k A ω ^ 2 + negHalfRV k A ω ^ 2)
        (g := fun ω ↦ 2 * (posHalfRV k A ω * negHalfRV k A ω))
        Integrable.of_finite Integrable.of_finite
    have heq : (fun ω : Fin k → ↥A ↦ (diffRV k A ω) ^ 2) =
        fun ω ↦ posHalfRV k A ω ^ 2 + negHalfRV k A ω ^ 2 -
          2 * (posHalfRV k A ω * negHalfRV k A ω) := by
      ext ω
      simp [diffRV_apply]
      ring
    rw [heq, hsub, hadd, integral_const_mul]
    change (∫ ω, posHalfRV k A ω ^ 2 ∂(sidonSampleMeasure k A)) +
        (∫ ω, negHalfRV k A ω ^ 2 ∂(sidonSampleMeasure k A)) -
        2 * ∫ ω, (posHalfRV k A * negHalfRV k A) ω ∂(sidonSampleMeasure k A) =
      (k : ℝ) * intVariance A
    rw [hmul, integral_posHalfRV, zero_mul, mul_zero, sub_zero,
      integral_posHalfRV_sq, integral_negHalfRV_sq, ← add_mul, ← Nat.cast_add,
      ceil_half_add_floor_half]

/-- Third-moment bound for `A ⊆ {1, ..., n}`:
`∫ ω, |centeredCoordRV A i ω| ^ 3 ∂(sidonSampleMeasure k A) ≤ n * intVariance A`. -/
theorem integral_abs_centeredCoordRV_cube_le {k n : ℕ} {A : Finset ℤ}
    (hA : A ⊆ Finset.Icc 1 (n : ℤ)) (i : Fin k) :
    ∫ ω, |centeredCoordRV A i ω| ^ 3 ∂(sidonSampleMeasure k A) ≤ (n : ℝ) * intVariance A := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · have : IsEmpty (Fin k → ↥(∅ : Finset ℤ)) :=
      ⟨fun ω ↦ (Finset.instIsEmpty : IsEmpty ↥(∅ : Finset ℤ)).false (ω i)⟩
    rw [integral_of_isEmpty, intVariance_empty, mul_zero]
  · have hne : Nonempty ↥A := hAne.to_subtype
    have hpt : ∀ ω : Fin k → ↥A,
        |centeredCoordRV A i ω| ^ 3 ≤ (n : ℝ) * (centeredCoordRV A i ω) ^ 2 := fun ω ↦ by
      have habs : |centeredCoordRV A i ω| ≤ (n : ℝ) := by
        rw [centeredCoordRV_apply]
        exact abs_sub_intMean_le_natCast hA (ω i).2
      calc |centeredCoordRV A i ω| ^ 3
          = |centeredCoordRV A i ω| * |centeredCoordRV A i ω| ^ 2 := by ring
        _ ≤ (n : ℝ) * |centeredCoordRV A i ω| ^ 2 := mul_le_mul_of_nonneg_right habs (sq_nonneg _)
        _ = (n : ℝ) * (centeredCoordRV A i ω) ^ 2 := by rw [sq_abs]
    calc ∫ ω, |centeredCoordRV A i ω| ^ 3 ∂(sidonSampleMeasure k A)
        ≤ ∫ ω, (n : ℝ) * (centeredCoordRV A i ω) ^ 2 ∂(sidonSampleMeasure k A) :=
          integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = (n : ℝ) * intVariance A := by rw [integral_const_mul, integral_centeredCoordRV_sq]

/-! ### 2. Variance Upper Bounds -/

private lemma card_sq_sub_one_div_twelve_le_intVariance {A : Finset ℤ} (hA : A.Nonempty) :
    ((A.card : ℝ) ^ 2 - 1) / 12 ≤ intVariance A := by
  have hne : Nonempty ↥A := hA.to_subtype
  have h := div_twelve_le_mean_sq_sub_of_fiber_le (fun a : ↥A ↦ (a : ℤ)) le_rfl fun c ↦
    Finset.card_le_one.mpr fun a ha b hb ↦ by
      rw [Finset.mem_filter] at ha hb
      exact Subtype.ext (ha.2.trans hb.2.symm)
  have hmean : (∑ a : ↥A, ((a : ℤ) : ℝ)) / (A.card : ℝ) = intMean A := by
    rw [Finset.sum_coe_sort A (fun z ↦ (z : ℝ)), intMean_def]
  have hvar : (∑ a : ↥A, (((a : ℤ) : ℝ) - intMean A) ^ 2) / (A.card : ℝ) = intVariance A := by
    rw [Finset.sum_coe_sort A (fun z ↦ ((z : ℝ) - intMean A) ^ 2), intVariance_def]
  rw [Fintype.card_coe A, hmean, hvar] at h
  simpa using h

/-- Exact non-asymptotic variance bound for general $B_k[g]$ sets (`1 ≤ g`, `A.Nonempty`):
`|A|^(2k) / (12 * (g * k!)^2) ≤ k * intVariance A + 1 / 12`. -/
theorem card_pow_two_mul_div_le_intVariance {k g : ℕ} (hg : 1 ≤ g)
    {A : Finset ℤ} (hA : A.Nonempty) (hSidon : Set.IsAddSidonOfOrder (A : Set ℤ) k g) :
    (A.card : ℝ) ^ (2 * k) / (12 * ((g * k.factorial : ℕ) : ℝ) ^ 2) ≤
      (k : ℝ) * intVariance A + 1 / 12 := by
  have hne_sub : Nonempty ↥A := hA.to_subtype
  have hne : Nonempty (Fin k → ↥A) := ⟨fun _ ↦ Classical.arbitrary ↥A⟩
  have h := div_twelve_le_mean_sq_sub_of_fiber_le
    (fun ω : Fin k → ↥A ↦ ∑ i, (ω i : ℤ)) (Nat.mul_pos hg (Nat.factorial_pos k))
    (card_sum_fiber_le_of_isAddSidonOfOrder hSidon)
  have hcard : Fintype.card (Fin k → ↥A) = A.card ^ k := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  have hmean_sum : (∑ ω : Fin k → ↥A, ((∑ i, (ω i : ℤ) : ℤ) : ℝ)) / ((A.card : ℝ) ^ k) =
      (k : ℝ) * intMean A := by
    rw [← integral_sidonSampleMeasure]
    have hrew : (fun ω : Fin k → ↥A ↦ ((∑ i, (ω i : ℤ) : ℤ) : ℝ)) =
        fun ω ↦ sumRV k A ω + (k : ℝ) * intMean A := by
      ext ω
      rw [sumRV_eq_sub_intMean, sub_add_cancel]
    have hzero : ∫ ω, sumRV k A ω ∂(sidonSampleMeasure k A) = 0 := by
      simp_rw [sumRV_apply]
      rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      exact Finset.sum_eq_zero fun _ _ ↦ integral_centeredCoordRV A _
    rw [hrew, integral_add Integrable.of_finite Integrable.of_finite, hzero, zero_add,
      integral_const, probReal_univ, one_smul]
  have hvar_sum : (∑ ω : Fin k → ↥A,
        (((∑ i, (ω i : ℤ) : ℤ) : ℝ) - (k : ℝ) * intMean A) ^ 2) / ((A.card : ℝ) ^ k) =
      (k : ℝ) * intVariance A := by
    rw [← integral_sidonSampleMeasure]
    simp_rw [← sumRV_eq_sub_intMean, integral_sumRV_sq]
  rw [hcard, Nat.cast_pow, hmean_sum, hvar_sum] at h
  have hpow : (((A.card : ℝ) ^ k / ((g * k.factorial : ℕ) : ℝ)) ^ 2 - 1) / 12 =
      (A.card : ℝ) ^ (2 * k) / (12 * ((g * k.factorial : ℕ) : ℝ) ^ 2) - 1 / 12 := by
    rw [div_pow, ← pow_mul, show k * 2 = 2 * k by ring]
    ring
  linarith

/-- Equivalence splitting a `Fin k → ↥A` sample into its first `⌈k/2⌉` coordinates and its
remaining `⌊k/2⌋` coordinates. -/
noncomputable def splitHalfEquiv (k : ℕ) (A : Finset ℤ) :
    (Fin k → ↥A) ≃ (Fin ((k + 1) / 2) → ↥A) × (Fin (k / 2) → ↥A) where
  toFun ω :=
    (fun i ↦ ω (Fin.castLE (by omega) i),
     fun j ↦ ω (Fin.cast (ceil_half_add_floor_half k) (Fin.natAdd ((k + 1) / 2) j)))
  invFun ab i :=
    if hi : i.val < (k + 1) / 2 then ab.1 ⟨i.val, hi⟩
    else ab.2 ⟨i.val - (k + 1) / 2, by omega⟩
  left_inv ω := by
    ext i
    dsimp only
    by_cases hi : i.val < (k + 1) / 2
    · rw [dite_eq_left hi]
      rfl
    · rw [dite_eq_right hi]
      have hj : Fin.cast (ceil_half_add_floor_half k)
          (Fin.natAdd ((k + 1) / 2) ⟨i.val - (k + 1) / 2, by omega⟩) = i :=
        Fin.ext (by dsimp only [Fin.cast, Fin.natAdd]; omega)
      rw [hj]
  right_inv ab := by
    ext i
    · simp
    · simp only [Fin.val_cast, Fin.val_natAdd]
      have hnot : ¬ (k + 1) / 2 + i.val < (k + 1) / 2 := by omega
      simp [hnot]

/-- First projection of `splitHalfEquiv k A ω` at `i`. -/
@[simp]
theorem splitHalfEquiv_fst (k : ℕ) (A : Finset ℤ) (ω : Fin k → ↥A)
    (i : Fin ((k + 1) / 2)) :
    (splitHalfEquiv k A ω).1 i = ω (Fin.castLE (by omega) i) := by
  rfl

/-- Second projection of `splitHalfEquiv k A ω` at `j`. -/
@[simp]
theorem splitHalfEquiv_snd (k : ℕ) (A : Finset ℤ) (ω : Fin k → ↥A)
    (j : Fin (k / 2)) :
    (splitHalfEquiv k A ω).2 j =
      ω (Fin.cast (ceil_half_add_floor_half k) (Fin.natAdd ((k + 1) / 2) j)) := by
  rfl

/-- Exact non-asymptotic variance bound for $B_k[1]$ sets (`1 ≤ k`,
`((k + 1) / 2) * (k / 2) < A.card`):
`(1 - ((k + 1) / 2 * (k / 2)) / |A|)^3 * (|A|^(2k) / (12 * (⌈k/2⌉! * ⌊k/2⌋!)^2)) ≤
  k * intVariance A + 1 / 12`. -/
theorem card_pow_two_mul_div_le_intVariance_one {k : ℕ} (hk : 1 ≤ k) {A : Finset ℤ}
    (hcard_gt : ((k + 1) / 2) * (k / 2) < A.card)
    (hSidon : Set.IsAddSidonOfOrder (A : Set ℤ) k 1) :
    (1 - ((((k + 1) / 2) * (k / 2) : ℕ) : ℝ) / (A.card : ℝ)) ^ 3 *
        ((A.card : ℝ) ^ (2 * k) /
          (12 * ((⌈(k : ℝ) / 2⌉₊.factorial * ⌊(k : ℝ) / 2⌋₊.factorial : ℕ) : ℝ) ^ 2)) ≤
      (k : ℝ) * intVariance A + 1 / 12 := by
  classical
  let p := (k + 1) / 2
  let q := k / 2
  have hA_pos : 0 < A.card := Nat.lt_of_le_of_lt (Nat.zero_le _) hcard_gt
  have hA_real_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_pos
  have hAk_pos : (0 : ℝ) < (A.card : ℝ) ^ k := pow_pos hA_real_pos k
  let s : Finset ((Fin p → ↥A) × (Fin q → ↥A)) :=
    Finset.univ.filter fun ab ↦ ∀ i j, ab.1 i ≠ ab.2 j
  let z : (Fin p → ↥A) × (Fin q → ↥A) → ℤ :=
    fun ab ↦ (∑ i, (ab.1 i : ℤ)) - (∑ j, (ab.2 j : ℤ))
  let M : ℕ := p.factorial * q.factorial
  have hM : 1 ≤ M := Nat.mul_pos (Nat.factorial_pos p) (Nat.factorial_pos q)
  have hfiber : ∀ c : ℤ, (s.filter fun ab ↦ z ab = c).card ≤ M := fun c ↦ by
    have hfilt : s.filter (fun ab ↦ z ab = c) =
        Finset.univ.filter fun ab : (Fin p → ↥A) × (Fin q → ↥A) ↦
          (∀ i j, ab.1 i ≠ ab.2 j) ∧ z ab = c := by
      ext ab
      simp [s, z]
    rw [hfilt]
    exact card_disjoint_diff_fiber_le_of_isAddSidonOfOrder hSidon c
  let μ : ℝ := ((p : ℝ) - (q : ℝ)) * intMean A
  have htub := mul_div_twelve_le_sum_sq_sub_of_fiber_le s z hM hfiber μ
  have hsum_all : ∑ ab : (Fin p → ↥A) × (Fin q → ↥A), ((z ab : ℝ) - μ) ^ 2 =
      (A.card : ℝ) ^ k * ((k : ℝ) * intVariance A) := by
    rw [← (splitHalfEquiv k A).sum_comp
      (fun ab : (Fin p → ↥A) × (Fin q → ↥A) ↦ ((z ab : ℝ) - μ) ^ 2)]
    have hdiff_eq : ∀ ω : Fin k → ↥A,
        ((z (splitHalfEquiv k A ω) : ℝ) - μ) ^ 2 = (diffRV k A ω) ^ 2 := fun ω ↦ by
      rw [diffRV_eq_sub_intMean]
      rfl
    simp_rw [hdiff_eq]
    have hint := integral_diffRV_sq k A
    rw [integral_sidonSampleMeasure, div_eq_iff hAk_pos.ne'] at hint
    linarith
  have hsum_s_le : ∑ ab ∈ s, ((z ab : ℝ) - μ) ^ 2 ≤
      (A.card : ℝ) ^ k * ((k : ℝ) * intVariance A) :=
    hsum_all ▸ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hovlp := card_overlap_pairs_le hk A
  have hcompl_eq : sᶜ = Finset.univ.filter fun ab : (Fin p → ↥A) × (Fin q → ↥A) ↦
      ∃ i j, ab.1 i = ab.2 j := by
    ext ab
    simp [s]
  have huniv_card : Fintype.card ((Fin p → ↥A) × (Fin q → ↥A)) = A.card ^ k := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
      Fintype.card_fin, ← pow_add, ceil_half_add_floor_half]
  have hs_add_compl : s.card + sᶜ.card = A.card ^ k := by
    rw [Finset.card_add_card_compl, Fintype.card_eq_nat_card, Nat.card_eq_fintype_card,
      huniv_card]
  have hs_le_Ak : s.card ≤ A.card ^ k := by omega
  have hs_ge_nat : A.card ^ k - p * q * A.card ^ (k - 1) ≤ s.card := by
    have hsc_le : sᶜ.card ≤ p * q * A.card ^ (k - 1) := by
      rw [hcompl_eq]
      exact hovlp
    omega
  have hpq_le : (p * q : ℝ) / (A.card : ℝ) ≤ 1 :=
    (div_le_one hA_real_pos).mpr (by exact_mod_cast hcard_gt.le)
  have hs_ge_real : (1 - (p * q : ℝ) / (A.card : ℝ)) * (A.card : ℝ) ^ k ≤ (s.card : ℝ) := by
    have hpow_k : (A.card : ℝ) ^ k = (A.card : ℝ) * (A.card : ℝ) ^ (k - 1) := by
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk) with ⟨m, rfl⟩
      simp [pow_succ']
    have hnat_cast : ((A.card ^ k - p * q * A.card ^ (k - 1) : ℕ) : ℝ) ≤ (s.card : ℝ) := by
      exact_mod_cast hs_ge_nat
    have hsub_le : (A.card : ℝ) ^ k - (p * q : ℝ) * (A.card : ℝ) ^ (k - 1) ≤
        ((A.card ^ k - p * q * A.card ^ (k - 1) : ℕ) : ℝ) := by
      by_cases hle : p * q * A.card ^ (k - 1) ≤ A.card ^ k
      · rw [Nat.cast_sub hle]
        push_cast
        rfl
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]
        have hlt : (A.card : ℝ) ^ k ≤ (p * q : ℝ) * (A.card : ℝ) ^ (k - 1) := by
          exact_mod_cast (le_of_not_ge hle)
        linarith
    have heq : (1 - (p * q : ℝ) / (A.card : ℝ)) * (A.card : ℝ) ^ k =
        (A.card : ℝ) ^ k - (p * q : ℝ) * (A.card : ℝ) ^ (k - 1) := by
      rw [sub_mul, one_mul, hpow_k]
      field_simp [hA_real_pos.ne']
    linarith
  have hs_cubed :
      (1 - (p * q : ℝ) / (A.card : ℝ)) ^ 3 * ((A.card : ℝ) ^ k) ^ 3 ≤ (s.card : ℝ) ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hpq_le) hAk_pos.le) hs_ge_real 3
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hstep : (s.card : ℝ) ^ 3 / (12 * (M : ℝ) ^ 2) - (A.card : ℝ) ^ k / 12 ≤
      (A.card : ℝ) ^ k * ((k : ℝ) * intVariance A) := by
    have h1 : (s.card : ℝ) ^ 3 / (12 * (M : ℝ) ^ 2) - (s.card : ℝ) / 12 =
        (s.card : ℝ) * (((s.card : ℝ) / (M : ℝ)) ^ 2 - 1) / 12 := by field_simp [hM_pos.ne']
    have h2 : (s.card : ℝ) / 12 ≤ (A.card : ℝ) ^ k / 12 := by
      have : (s.card : ℝ) ≤ (A.card : ℝ) ^ k := by exact_mod_cast hs_le_Ak
      linarith
    linarith
  have hdiv : (s.card : ℝ) ^ 3 / (12 * (M : ℝ) ^ 2 * (A.card : ℝ) ^ k) ≤
      (k : ℝ) * intVariance A + 1 / 12 := by
    have hadd : (s.card : ℝ) ^ 3 / (12 * (M : ℝ) ^ 2) ≤
        (A.card : ℝ) ^ k * ((k : ℝ) * intVariance A) + (A.card : ℝ) ^ k / 12 := by linarith
    calc (s.card : ℝ) ^ 3 / (12 * (M : ℝ) ^ 2 * (A.card : ℝ) ^ k)
        = ((s.card : ℝ) ^ 3 / (12 * (M : ℝ) ^ 2)) / (A.card : ℝ) ^ k := by ring
      _ ≤ ((A.card : ℝ) ^ k * ((k : ℝ) * intVariance A) + (A.card : ℝ) ^ k / 12) /
          (A.card : ℝ) ^ k := div_le_div_of_nonneg_right hadd hAk_pos.le
      _ = (k : ℝ) * intVariance A + 1 / 12 := by field_simp [hAk_pos.ne']
  rw [ceil_half_natCast, floor_half_natCast]
  have hpow_2k : ((A.card : ℝ) ^ k) ^ 3 / (A.card : ℝ) ^ k = (A.card : ℝ) ^ (2 * k) := by
    have : ((A.card : ℝ) ^ k) ^ 3 = (A.card : ℝ) ^ (2 * k) * (A.card : ℝ) ^ k := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [this, mul_div_cancel_right₀ _ hAk_pos.ne']
  calc (1 - ((p * q : ℕ) : ℝ) / (A.card : ℝ)) ^ 3 *
          ((A.card : ℝ) ^ (2 * k) / (12 * ((M : ℕ) : ℝ) ^ 2))
      = ((1 - (p * q : ℝ) / (A.card : ℝ)) ^ 3 * ((A.card : ℝ) ^ k) ^ 3) /
          (12 * (M : ℝ) ^ 2 * (A.card : ℝ) ^ k) := by
        push_cast
        rw [← hpow_2k]
        ring
    _ ≤ (s.card : ℝ) ^ 3 / (12 * (M : ℝ) ^ 2 * (A.card : ℝ) ^ k) :=
        div_le_div_of_nonneg_right hs_cubed (by positivity)
    _ ≤ (k : ℝ) * intVariance A + 1 / 12 := hdiv

/-- Asymptotic variance upper bound for $B_k[1]$ sets: for any `1 ≤ k` and `0 < ε`, once `|A|` is
sufficiently large, `|A|^(2k) / (12 * (⌈k/2⌉! * ⌊k/2⌋!)^2) ≤ (k + ε) * intVariance A`. -/
theorem eventually_card_pow_div_le_intVariance_one {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ {A : Finset ℤ},
      Set.IsAddSidonOfOrder (A : Set ℤ) k 1 → M ≤ A.card →
        (A.card : ℝ) ^ (2 * k) /
            (12 * ((⌈(k : ℝ) / 2⌉₊.factorial * ⌊(k : ℝ) / 2⌋₊.factorial : ℕ) : ℝ) ^ 2) ≤
          ((k : ℝ) + ε) * intVariance A := by
  let p := (k + 1) / 2
  let q := k / 2
  let M₁ := 6 * (p * q) + 1
  let M₂ := ⌈1 + 4 / ε⌉₊
  let M₃ := ⌈(6 * (p * q : ℝ) * ((k : ℝ) + ε / 2)) / ε⌉₊
  refine ⟨max M₁ (max M₂ M₃), fun {A} hSidon hM ↦ ?_⟩
  have hM1 : M₁ ≤ A.card := (le_max_left _ _).trans hM
  have hM2 : M₂ ≤ A.card := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM3 : M₃ ≤ A.card := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
  have hbase := card_pow_two_mul_div_le_intVariance_one hk (by omega : p * q < A.card) hSidon
  set α : ℝ := ((p * q : ℕ) : ℝ) / (A.card : ℝ)
  have hα_eq : α = (p * q : ℝ) / (A.card : ℝ) := by
    dsimp only [α]
    push_cast
    rfl
  have h3α_le_half : 3 * α ≤ 1 / 2 := by
    have h6 : (6 * (p * q : ℝ)) ≤ (A.card : ℝ) := by
      exact_mod_cast (by omega : 6 * (p * q) ≤ A.card)
    rw [hα_eq, ← sub_nonneg]
    have hsub : 1 / 2 - 3 * ((p * q : ℝ) / (A.card : ℝ)) =
        ((A.card : ℝ) - 6 * (p * q : ℝ)) / (2 * (A.card : ℝ)) := by
      field_simp [hA_pos.ne']
      ring
    rw [hsub]
    exact div_nonneg (sub_nonneg.mpr h6) (by positivity)
  have hbern : 1 - 3 * α ≤ (1 - α) ^ 3 := by
    have hα_le3 : α ≤ 3 := by linarith [show 0 ≤ α by positivity]
    have hid : (1 - α) ^ 3 - (1 - 3 * α) = α ^ 2 * (3 - α) := by ring
    nlinarith [sq_nonneg α]
  have h13α_pos : 0 < 1 - 3 * α := by linarith
  have hvar_ge : 1 / (3 * ε) ≤ intVariance A := by
    have hvar := card_sq_sub_one_div_twelve_le_intVariance hA_ne
    have hM2_le : 1 + 4 / ε ≤ (A.card : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM2)
    have h1 : 1 ≤ (A.card : ℝ) := by linarith [show 0 < 4 / ε by positivity]
    have hsq : 1 + 4 / ε ≤ (A.card : ℝ) ^ 2 := by nlinarith
    have heq : (4 / ε) / 12 = 1 / (3 * ε) := by
      field_simp [hε.ne']
      ring
    linarith
  have hk_div : (k : ℝ) / (1 - 3 * α) ≤ (k : ℝ) + ε / 2 := by
    have hM3_le : (6 * (p * q : ℝ) * ((k : ℝ) + ε / 2)) / ε ≤ (A.card : ℝ) := by
      have hcast : (M₃ : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hM3
      exact (Nat.le_ceil _).trans hcast
    have hke : 0 < (k : ℝ) + ε / 2 := by positivity
    have h3α_eps : 3 * α ≤ (ε / 2) / ((k : ℝ) + ε / 2) := by
      rw [hα_eq, mul_div_assoc', div_le_div_iff₀ (by positivity) hke]
      rw [div_le_iff₀ hε] at hM3_le
      linarith
    rw [div_le_iff₀ h13α_pos]
    rw [le_div_iff₀ hke] at h3α_eps
    linarith
  set Q : ℝ := (A.card : ℝ) ^ (2 * k) /
    (12 * ((⌈(k : ℝ) / 2⌉₊.factorial * ⌊(k : ℝ) / 2⌋₊.factorial : ℕ) : ℝ) ^ 2)
  have hQ1 : (1 - 3 * α) * Q ≤ (k : ℝ) * intVariance A + 1 / 12 :=
    (mul_le_mul_of_nonneg_right hbern (by positivity : 0 ≤ Q)).trans hbase
  have hQ2 : Q ≤ ((k : ℝ) * intVariance A + 1 / 12) / (1 - 3 * α) :=
    (le_div_iff₀ h13α_pos).mpr (by linarith)
  have hQ3 : ((k : ℝ) * intVariance A + 1 / 12) / (1 - 3 * α) ≤
      ((k : ℝ) + ε / 2) * intVariance A + 1 / 6 := by
    rw [add_div]
    have ht1 : (k : ℝ) * intVariance A / (1 - 3 * α) ≤ ((k : ℝ) + ε / 2) * intVariance A := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hk_div (intVariance_nonneg A)
    have ht2 : (1 / 12 : ℝ) / (1 - 3 * α) ≤ 1 / 6 := by
      rw [div_le_iff₀ h13α_pos]
      linarith
    linarith
  have hQ4 : (1 / 6 : ℝ) ≤ (ε / 2) * intVariance A := by
    have := mul_le_mul_of_nonneg_left hvar_ge (by positivity : 0 ≤ ε / 2)
    have heq : (ε / 2) * (1 / (3 * ε)) = 1 / 6 := by
      field_simp [hε.ne']
      ring
    linarith
  have hadd : ((k : ℝ) + ε / 2) * intVariance A + (ε / 2) * intVariance A =
      ((k : ℝ) + ε) * intVariance A := by ring
  linarith

/-- Asymptotic variance upper bound for $B_k[g]$ sets (`1 ≤ g`): for any `1 ≤ g` and `0 < ε`,
once `|A|` is sufficiently large,
`|A|^(2k) / (12 * (g * k!)^2) ≤ (k + ε) * intVariance A`. -/
theorem eventually_card_pow_div_le_intVariance_gt_one {k g : ℕ} (hg : 1 ≤ g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ {A : Finset ℤ},
      Set.IsAddSidonOfOrder (A : Set ℤ) k g → M ≤ A.card →
        (A.card : ℝ) ^ (2 * k) / (12 * ((g * k.factorial : ℕ) : ℝ) ^ 2) ≤
          ((k : ℝ) + ε) * intVariance A := by
  refine ⟨max 1 ⌈1 + 1 / ε⌉₊, fun {A} hSidon hM ↦ ?_⟩
  have hM1 : 1 ≤ A.card := (le_max_left _ _).trans hM
  have hM2 : ⌈1 + 1 / ε⌉₊ ≤ A.card := (le_max_right _ _).trans hM
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hbase := card_pow_two_mul_div_le_intVariance hg hA_ne hSidon
  have hvar := card_sq_sub_one_div_twelve_le_intVariance hA_ne
  have hM2_le : 1 + 1 / ε ≤ (A.card : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM2)
  have h1 : 1 ≤ (A.card : ℝ) := by linarith [show 0 < 1 / ε by positivity]
  have hsq : 1 + 1 / ε ≤ (A.card : ℝ) ^ 2 := by nlinarith
  have h12 : 1 / (12 * ε) ≤ intVariance A := by
    have heq : (1 / ε) / 12 = 1 / (12 * ε) := by field_simp [hε.ne']
    linarith
  have h_eps : 1 / 12 ≤ ε * intVariance A := by
    have := mul_le_mul_of_nonneg_left h12 hε.le
    have heq : ε * (1 / (12 * ε)) = 1 / 12 := by field_simp [hε.ne']
    linarith
  linarith

private lemma intVariance_pos_of_two_le_card_local {A : Finset ℤ} (hA2 : 2 ≤ A.card) :
    0 < intVariance A := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hnot_sub : ¬ (A : Set ℤ).Subsingleton := fun hsub ↦ by
    have := Finset.card_le_one.mpr fun a ha b hb ↦
      hsub (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb)
    omega
  exact (intVariance_nonneg A).lt_of_ne'
    ((intVariance_eq_zero_iff hAne).not.mpr hnot_sub)

/-- Explicit `o(1)` formulation of the `g = 1` variance bound as `|A| → ∞` (for non-singleton
`B_k[1]` sets `2 ≤ A.card`): there exists `o : ℕ → ℝ` with `o(|A|) → 0` as `|A| → ∞` such that
`|A|^(2k) / (12 * (⌈k/2⌉! * ⌊k/2⌋!)^2) ≤ (k + o |A|) * intVariance A`. -/
theorem exists_tendsto_zero_card_pow_div_le_intVariance_one {k : ℕ} (hk : 1 ≤ k) :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ {A : Finset ℤ}, 2 ≤ A.card → Set.IsAddSidonOfOrder (A : Set ℤ) k 1 →
        (A.card : ℝ) ^ (2 * k) /
            (12 * ((⌈(k : ℝ) / 2⌉₊.factorial * ⌊(k : ℝ) / 2⌋₊.factorial : ℕ) : ℝ) ^ 2) ≤
          ((k : ℝ) + o A.card) * intVariance A := by
  let S : ℕ → Set ℝ := fun m ↦
    {ε : ℝ | 0 ≤ ε ∧ ∀ {A : Finset ℤ}, A.card = m → Set.IsAddSidonOfOrder (A : Set ℤ) k 1 →
      (A.card : ℝ) ^ (2 * k) /
          (12 * ((⌈(k : ℝ) / 2⌉₊.factorial * ⌊(k : ℝ) / 2⌋₊.factorial : ℕ) : ℝ) ^ 2) ≤
        ((k : ℝ) + ε) * intVariance A}
  let o : ℕ → ℝ := fun m ↦ if 2 ≤ m then sInf (S m) else 0
  have hS_bdd : ∀ m, BddBelow (S m) := fun m ↦ ⟨0, fun _ h ↦ h.1⟩
  have hS_ne : ∀ m, 2 ≤ m → (S m).Nonempty := fun m hm ↦ by
    let fac : ℝ := ((⌈(k : ℝ) / 2⌉₊.factorial * ⌊(k : ℝ) / 2⌋₊.factorial : ℕ) : ℝ)
    let C : ℝ := ((m : ℝ) ^ (2 * k) / (12 * fac ^ 2)) * 4
    refine ⟨max 0 C, le_max_left _ _, fun {A} hcard _ ↦ ?_⟩
    have hA2 : 2 ≤ A.card := hcard ▸ hm
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hvar : (1 / 4 : ℝ) ≤ intVariance A := by
      have h1 : ((A.card : ℝ) ^ 2 - 1) / 12 ≤ intVariance A :=
        card_sq_sub_one_div_twelve_le_intVariance hAne
      have h2 : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA2
      nlinarith
    have hC_nn : 0 ≤ C := by positivity
    have hC_le : C ≤ max 0 C := le_max_right _ _
    have hk_nn : 0 ≤ (k : ℝ) * intVariance A := mul_nonneg (Nat.cast_nonneg k) (by linarith)
    calc (A.card : ℝ) ^ (2 * k) / (12 * fac ^ 2)
        = C * (1 / 4) := by
          dsimp only [C]
          rw [hcard]
          ring
      _ ≤ C * intVariance A := mul_le_mul_of_nonneg_left hvar hC_nn
      _ ≤ max 0 C * intVariance A := mul_le_mul_of_nonneg_right hC_le (by linarith)
      _ ≤ ((k : ℝ) + max 0 C) * intVariance A := by
          rw [add_mul]
          linarith
  have ho_bound : ∀ {A : Finset ℤ}, 2 ≤ A.card → Set.IsAddSidonOfOrder (A : Set ℤ) k 1 →
      (A.card : ℝ) ^ (2 * k) /
          (12 * ((⌈(k : ℝ) / 2⌉₊.factorial * ⌊(k : ℝ) / 2⌋₊.factorial : ℕ) : ℝ) ^ 2) ≤
        ((k : ℝ) + o A.card) * intVariance A := by
    intro A hA2 hSidon
    have hvar_pos : 0 < intVariance A := intVariance_pos_of_two_le_card_local hA2
    let Q : ℝ := (A.card : ℝ) ^ (2 * k) /
      (12 * ((⌈(k : ℝ) / 2⌉₊.factorial * ⌊(k : ℝ) / 2⌋₊.factorial : ℕ) : ℝ) ^ 2)
    have ho_eq : o A.card = sInf (S A.card) := ite_eq_left_iff.mpr (fun h ↦ (h hA2).elim)
    have hgoal_le : (Q / intVariance A) - (k : ℝ) ≤ o A.card := by
      rw [ho_eq]
      refine le_csInf (hS_ne A.card hA2) fun ε hε ↦ ?_
      have hε_bound := hε.2 rfl hSidon
      rw [sub_le_iff_le_add', div_le_iff₀ hvar_pos]
      simpa [Q] using hε_bound
    rw [sub_le_iff_le_add', div_le_iff₀ hvar_pos] at hgoal_le
    simpa [Q] using hgoal_le
  have ho_tendsto : Filter.Tendsto o Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := eventually_card_pow_div_le_intVariance_one hk (half_pos hε)
    refine ⟨max M 2, fun m hm ↦ ?_⟩
    have hm2 : 2 ≤ m := (le_max_right M 2).trans hm
    have hmM : M ≤ m := (le_max_left M 2).trans hm
    have ho_eq : o m = sInf (S m) := ite_eq_left_iff.mpr (fun h ↦ (h hm2).elim)
    have ho_nonneg : 0 ≤ o m := by
      rw [ho_eq]
      exact le_csInf (hS_ne m hm2) fun x hx ↦ hx.1
    have hmem : ε / 2 ∈ S m := ⟨(half_pos hε).le, fun {A} hcard hSidon ↦
      hM hSidon (hcard.symm ▸ hmM)⟩
    have ho_le : o m ≤ ε / 2 := by
      rw [ho_eq]
      exact csInf_le (hS_bdd m) hmem
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ho_nonneg]
    linarith
  exact ⟨o, ho_tendsto, ho_bound⟩

/-- Explicit `o(1)` formulation of the `g ≥ 1` variance bound as `|A| → ∞` (for non-singleton
`B_k[g]` sets `2 ≤ A.card`): there exists `o : ℕ → ℝ` with `o(|A|) → 0` as `|A| → ∞` such that
`|A|^(2k) / (12 * (g * k!)^2) ≤ (k + o |A|) * intVariance A`. -/
theorem exists_tendsto_zero_card_pow_div_le_intVariance_gt_one {k g : ℕ} (hg : 1 ≤ g) :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ {A : Finset ℤ}, 2 ≤ A.card → Set.IsAddSidonOfOrder (A : Set ℤ) k g →
        (A.card : ℝ) ^ (2 * k) / (12 * ((g * k.factorial : ℕ) : ℝ) ^ 2) ≤
          ((k : ℝ) + o A.card) * intVariance A := by
  let o : ℕ → ℝ := fun m ↦ (4 / 3 : ℝ) / (m : ℝ) ^ 2
  have ho_tendsto : Filter.Tendsto o Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2) Filter.atTop Filter.atTop := by
      have hcast : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop
      simpa [sq] using hcast.atTop_mul_atTop₀ hcast
    have hinv : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hsq
    simpa [o, div_eq_mul_inv, mul_zero] using hinv.const_mul (4 / 3 : ℝ)
  refine ⟨o, ho_tendsto, fun {A} hA2 hSidon ↦ ?_⟩
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hbase := card_pow_two_mul_div_le_intVariance hg hAne hSidon
  have hvar := card_sq_sub_one_div_twelve_le_intVariance hAne
  have hA2_r : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA2
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by linarith
  have hA_sq_ge : 4 ≤ (A.card : ℝ) ^ 2 := by nlinarith
  have hvar_ge : (A.card : ℝ) ^ 2 / 16 ≤ intVariance A := by linarith
  have h12 : 1 / 12 ≤ o A.card * intVariance A := by
    have hmul : ((4 / 3 : ℝ) / (A.card : ℝ) ^ 2) * ((A.card : ℝ) ^ 2 / 16) ≤
        o A.card * intVariance A :=
      mul_le_mul_of_nonneg_left hvar_ge (by positivity)
    have heq : ((4 / 3 : ℝ) / (A.card : ℝ) ^ 2) * ((A.card : ℝ) ^ 2 / 16) = 1 / 12 := by
      field_simp [hA_pos.ne']
      norm_num
    linarith
  linarith

/-! ### 3. Berry–Esseen Normal Approximation of `sumRV` and `diffRV` -/

private lemma sSup_abs_signed_block_sum_le {k n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (n : ℤ))
    (hvar : 0 < intVariance A) (f : Fin m → Fin k) (hf : Function.Injective f)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    sSup (Set.range fun x : ℝ ↦
        |(sidonSampleMeasure k A).real
            {ω | (∑ j : Fin m, s * centeredCoordRV A (f j) ω) ≤ x} -
          cdf (gaussianReal 0 ⟨(m : ℝ) * intVariance A, by positivity⟩) x|) ≤
      27 / √((m : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := by
  have hAne : A.Nonempty := by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp at hvar
    · exact hne
  have hne : Nonempty ↥A := hAne.to_subtype
  let P := sidonSampleMeasure k A
  let X : Fin m → (Fin k → ↥A) → ℝ := fun j ω ↦ s * centeredCoordRV A (f j) ω
  have hX : ∀ j, AEMeasurable (X j) P := fun _ ↦ (measurable_of_finite _).aemeasurable
  have hind : iIndepFun X P :=
    ((iIndepFun_centeredCoordRV hAne).precomp hf).comp (fun _ u ↦ s * u)
      fun _ ↦ measurable_const_mul s
  have hint3 : ∀ j, Integrable (fun ω ↦ |X j ω| ^ 3) P := fun _ ↦ Integrable.of_finite
  have hmean : ∀ j, ∫ ω, X j ω ∂P = 0 := fun j ↦ by
    dsimp only [X]
    rw [integral_const_mul, integral_centeredCoordRV, mul_zero]
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hvar_j : ∀ j : Fin m, ∫ ω, X j ω ^ 2 ∂P = intVariance A := fun j ↦ by
    have hrew : (fun ω ↦ X j ω ^ 2) = fun ω ↦ (centeredCoordRV A (f j) ω) ^ 2 := by
      ext ω
      dsimp only [X]
      rw [mul_pow, hs_sq, one_mul]
    rw [hrew, integral_centeredCoordRV_sq]
  have hsum_var : ∑ j : Fin m, ∫ ω, X j ω ^ 2 ∂P = (m : ℝ) * intVariance A := by
    simp [hvar_j]
  have hB : 0 < ∑ j : Fin m, ∫ ω, X j ω ^ 2 ∂P := by
    rw [hsum_var]
    positivity
  have hbe := sSup_abs_measureReal_fintypeSum_le_sub_cdf_gaussianReal_le hX hind hint3 hmean hB
  have hv_eq : (⟨∑ j : Fin m, ∫ ω, X j ω ^ 2 ∂P, hB.le⟩ : ℝ≥0) =
      ⟨(m : ℝ) * intVariance A, by positivity⟩ := Subtype.ext hsum_var
  have hcube_j : ∀ j : Fin m, ∫ ω, |X j ω| ^ 3 ∂P ≤ (n : ℝ) * intVariance A := fun j ↦ by
    have hrew : (fun ω ↦ |X j ω| ^ 3) = fun ω ↦ |centeredCoordRV A (f j) ω| ^ 3 := by
      ext ω
      dsimp only [X]
      rw [abs_mul, hs_abs, one_mul]
    rw [hrew]
    exact integral_abs_centeredCoordRV_cube_le hA (f j)
  have hsum_cube : ∑ j : Fin m, ∫ ω, |X j ω| ^ 3 ∂P ≤ (m : ℝ) * (n : ℝ) * intVariance A := by
    calc ∑ j : Fin m, ∫ ω, |X j ω| ^ 3 ∂P
        ≤ ∑ _j : Fin m, (n : ℝ) * intVariance A := Finset.sum_le_sum fun j _ ↦ hcube_j j
      _ = (m : ℝ) * (n : ℝ) * intVariance A := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
  rw [hv_eq] at hbe
  refine hbe.trans ?_
  rw [hsum_var]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hδ_pos : 0 < intVariance A / (n : ℝ) ^ 2 := div_pos hvar (sq_pos_of_pos hn_pos)
  have h_sqrt_eq : √((m : ℝ) * intVariance A) =
      √((m : ℝ) * (intVariance A / (n : ℝ) ^ 2)) * (n : ℝ) := by
    have h1 :
        (m : ℝ) * intVariance A = (m : ℝ) * (intVariance A / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 := by
      field_simp [hn_pos.ne']
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq hn_pos.le]
  have h_num : (m : ℝ) * (n : ℝ) * intVariance A =
      (√((m : ℝ) * (intVariance A / (n : ℝ) ^ 2))) ^ 2 * (n : ℝ) ^ 3 := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hn_pos.ne']
  have h_rhs :
      27 * ((√((m : ℝ) * intVariance A)) ^ 3)⁻¹ * ((m : ℝ) * (n : ℝ) * intVariance A) =
        27 / √((m : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := by
    rw [h_sqrt_eq, h_num]
    have hs_pos : 0 < √((m : ℝ) * (intVariance A / (n : ℝ) ^ 2)) :=
      Real.sqrt_pos.mpr (mul_pos hm_pos hδ_pos)
    field_simp [hs_pos.ne', hn_pos.ne']
  calc 27 * ((√((m : ℝ) * intVariance A)) ^ 3)⁻¹ * ∑ j : Fin m, ∫ ω, |X j ω| ^ 3 ∂P
      ≤ 27 * ((√((m : ℝ) * intVariance A)) ^ 3)⁻¹ * ((m : ℝ) * (n : ℝ) * intVariance A) :=
        mul_le_mul_of_nonneg_left hsum_cube (by positivity)
    _ = 27 / √((m : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := h_rhs

/-- Berry–Esseen normal approximation for `sumRV`:
for `1 ≤ k`, `1 ≤ n`, `A ⊆ {1, ..., n}`, and `0 < intVariance A`, writing
`δ = intVariance A / n^2`,
`sSup_x |P{sumRV k A ≤ x} - Φ_{0, k δ n^2}(x)| ≤ 27 / √(k δ)`. -/
theorem sSup_abs_sumRV_sub_cdf_gaussianReal_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (n : ℤ)) (hvar : 0 < intVariance A) :
    sSup (Set.range fun x : ℝ ↦
        |(sidonSampleMeasure k A).real {ω | sumRV k A ω ≤ x} -
          cdf (gaussianReal 0 ⟨(k : ℝ) * (intVariance A / (n : ℝ) ^ 2) * (n : ℝ) ^ 2,
            by positivity⟩) x|) ≤
      27 / √((k : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_eq : (⟨(k : ℝ) * (intVariance A / (n : ℝ) ^ 2) * (n : ℝ) ^ 2, by positivity⟩ : ℝ≥0) =
      ⟨(k : ℝ) * intVariance A, by positivity⟩ := by
    ext
    dsimp only
    field_simp [hn_ne]
  have hsum_eq : ∀ ω : Fin k → ↥A,
      sumRV k A ω = ∑ j : Fin k, (1 : ℝ) * centeredCoordRV A (id j) ω := fun ω ↦ by
    simp [sumRV_apply]
  simp_rw [h_eq, hsum_eq]
  exact sSup_abs_signed_block_sum_le hn hk hA hvar id Function.injective_id 1 (Or.inl rfl)

/-- Berry–Esseen normal approximation for `diffRV`:
for `2 ≤ k`, `1 ≤ n`, `A ⊆ {1, ..., n}`, and `0 < intVariance A`, writing
`δ = intVariance A / n^2`,
`sSup_x |P{diffRV k A ≤ x} - Φ_{0, k δ n^2}(x)| ≤ 4 * (27 / √(⌊k/2⌋₊ δ))`. -/
theorem sSup_abs_diffRV_sub_cdf_gaussianReal_le {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (n : ℤ)) (hvar : 0 < intVariance A) :
    sSup (Set.range fun x : ℝ ↦
        |(sidonSampleMeasure k A).real {ω | diffRV k A ω ≤ x} -
          cdf (gaussianReal 0 ⟨(k : ℝ) * (intVariance A / (n : ℝ) ^ 2) * (n : ℝ) ^ 2,
            by positivity⟩) x|) ≤
      4 * (27 / √((⌊(k : ℝ) / 2⌋₊ : ℝ) * (intVariance A / (n : ℝ) ^ 2))) := by
  have hp1 : 1 ≤ (k + 1) / 2 := by omega
  have hq1 : 1 ≤ k / 2 := by omega
  have hAne : A.Nonempty := by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp at hvar
    · exact hne
  have hne : Nonempty ↥A := hAne.to_subtype
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let v₁ : ℝ≥0 := ⟨(((k + 1) / 2 : ℕ) : ℝ) * intVariance A, by positivity⟩
  let v₂ : ℝ≥0 := ⟨((k / 2 : ℕ) : ℝ) * intVariance A, by positivity⟩
  have hv_add : v₁ + v₂ =
      ⟨(k : ℝ) * (intVariance A / (n : ℝ) ^ 2) * (n : ℝ) ^ 2, by positivity⟩ := by
    ext
    dsimp only [v₁, v₂, NNReal.coe_add]
    have hadd_nat : (((k + 1) / 2 : ℕ) : ℝ) + ((k / 2 : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast ceil_half_add_floor_half k
    calc (((k + 1) / 2 : ℕ) : ℝ) * intVariance A + ((k / 2 : ℕ) : ℝ) * intVariance A
        = ((((k + 1) / 2 : ℕ) : ℝ) + ((k / 2 : ℕ) : ℝ)) * intVariance A := by ring
      _ = (k : ℝ) * (intVariance A / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 := by
          rw [hadd_nat]
          field_simp [hn_ne]
  have hconv := sSup_abs_measureReal_sub_le_sub_cdf_gaussianReal_add_le
    (measurable_of_finite (posHalfRV k A)).aemeasurable
    (measurable_of_finite (negHalfRV k A)).aemeasurable
    (indepFun_posHalfRV_negHalfRV hAne) v₁ v₂
  have hdiff_eq : ∀ ω : Fin k → ↥A, posHalfRV k A ω - negHalfRV k A ω = diffRV k A ω :=
    fun _ ↦ rfl
  simp_rw [hdiff_eq, hv_add] at hconv
  have h1_eq : ∀ ω : Fin k → ↥A, posHalfRV k A ω = ∑ i : Fin ((k + 1) / 2),
      (1 : ℝ) * centeredCoordRV A (Fin.castLE (by omega) i) ω := fun ω ↦ by
    simp [posHalfRV_apply]
  have h2_eq : ∀ ω : Fin k → ↥A, -negHalfRV k A ω = ∑ j : Fin (k / 2),
      (-1 : ℝ) * centeredCoordRV A
        (Fin.cast (ceil_half_add_floor_half k) (Fin.natAdd ((k + 1) / 2) j)) ω :=
    fun ω ↦ by simp [negHalfRV_apply]
  have hb1 : sSup (Set.range fun u : ℝ ↦
        |(sidonSampleMeasure k A).real {ω | posHalfRV k A ω ≤ u} -
          cdf (gaussianReal 0 v₁) u|) ≤
      27 / √((((k + 1) / 2 : ℕ) : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := by
    simp_rw [h1_eq]
    exact sSup_abs_signed_block_sum_le hn hp1 hA hvar (Fin.castLE (by omega))
      (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) 1 (Or.inl rfl)
  have hb2 : sSup (Set.range fun u : ℝ ↦
        |(sidonSampleMeasure k A).real {ω | -negHalfRV k A ω ≤ u} -
          cdf (gaussianReal 0 v₂) u|) ≤
      27 / √(((k / 2 : ℕ) : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := by
    simp_rw [h2_eq]
    exact sSup_abs_signed_block_sum_le hn hq1 hA hvar
      (fun j ↦ Fin.cast (ceil_half_add_floor_half k) (Fin.natAdd ((k + 1) / 2) j))
      (fun a b h ↦ Fin.ext (by
        have hval := congrArg Fin.val h
        simp only [Fin.val_cast, Fin.val_natAdd] at hval
        omega))
      (-1) (Or.inr rfl)
  have hqp : ((k / 2 : ℕ) : ℝ) ≤ (((k + 1) / 2 : ℕ) : ℝ) :=
    by exact_mod_cast (by omega : k / 2 ≤ (k + 1) / 2)
  have hδ_pos : 0 < intVariance A / (n : ℝ) ^ 2 := by positivity
  have hsqrt_le : √(((k / 2 : ℕ) : ℝ) * (intVariance A / (n : ℝ) ^ 2)) ≤
      √((((k + 1) / 2 : ℕ) : ℝ) * (intVariance A / (n : ℝ) ^ 2)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hqp hδ_pos.le)
  have hsqrt_pos : 0 < √(((k / 2 : ℕ) : ℝ) * (intVariance A / (n : ℝ) ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hq1) hδ_pos)
  have hb1_le : 27 / √((((k + 1) / 2 : ℕ) : ℝ) * (intVariance A / (n : ℝ) ^ 2)) ≤
      27 / √(((k / 2 : ℕ) : ℝ) * (intVariance A / (n : ℝ) ^ 2)) :=
    div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le
  have hcomb : 27 / √((((k + 1) / 2 : ℕ) : ℝ) * (intVariance A / (n : ℝ) ^ 2)) +
      27 / √(((k / 2 : ℕ) : ℝ) * (intVariance A / (n : ℝ) ^ 2)) ≤
      4 * (27 / √((⌊(k : ℝ) / 2⌋₊ : ℝ) * (intVariance A / (n : ℝ) ^ 2))) := by
    rw [floor_half_natCast]
    have hnn : 0 ≤ 27 / √(((k / 2 : ℕ) : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := by positivity
    linarith
  exact hconv.trans ((add_le_add hb1 hb2).trans hcomb)

private lemma sSup_abs_signed_block_sum_le_shevtsova {k n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (n : ℤ))
    (hvar : 0 < intVariance A) (f : Fin m → Fin k) (hf : Function.Injective f)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    sSup (Set.range fun x : ℝ ↦
        |(sidonSampleMeasure k A).real
            {ω | (∑ j : Fin m, s * centeredCoordRV A (f j) ω) ≤ x} -
          cdf (gaussianReal 0 ⟨(m : ℝ) * intVariance A, by positivity⟩) x|) ≤
      (56 / 100 : ℝ) / √((m : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := by
  have hAne : A.Nonempty := by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp at hvar
    · exact hne
  have hne : Nonempty ↥A := hAne.to_subtype
  let P := sidonSampleMeasure k A
  let g : ↥A → ℝ := fun a ↦ s * (((a : ℤ) : ℝ) - intMean A)
  let Y : Fin m → (Fin k → ↥A) → ℝ := fun j ω ↦ g (ω (f j))
  have hY_eq : ∀ j ω, Y j ω = s * centeredCoordRV A (f j) ω := fun _ _ ↦ rfl
  have hind : iIndepFun Y P :=
    ((iIndepFun_centeredCoordRV hAne).precomp hf).comp (fun _ u ↦ s * u)
      fun _ ↦ measurable_const_mul s
  have hident : ∀ j : Fin m, IdentDistrib (Y j) (Y ⟨0, hm⟩) P P := fun j ↦ by
    have hev (i : Fin m) : MeasurePreserving (Function.eval (f i)) P (sidonCoordMeasure A) := by
      rw [show P = Measure.pi fun _ : Fin k ↦ sidonCoordMeasure A from sidonSampleMeasure_def k A]
      exact measurePreserving_eval (fun _ : Fin k ↦ sidonCoordMeasure A) (f i)
    refine IdentDistrib.mk (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aemeasurable ?_
    change Measure.map (g ∘ Function.eval (f j)) P =
      Measure.map (g ∘ Function.eval (f ⟨0, hm⟩)) P
    rw [← Measure.map_map (measurable_of_finite g) (measurable_pi_apply (f j)),
      ← Measure.map_map (measurable_of_finite g) (measurable_pi_apply (f ⟨0, hm⟩)),
      (hev j).map_eq, (hev ⟨0, hm⟩).map_eq]
  have hmean : ∫ ω, Y ⟨0, hm⟩ ω ∂P = 0 := by
    simp only [hY_eq]
    rw [integral_const_mul, integral_centeredCoordRV, mul_zero]
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  set σ : ℝ := √(intVariance A)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hvar_eq : ∫ ω, (Y ⟨0, hm⟩ ω) ^ 2 ∂P = σ ^ 2 := by
    have hrew : (fun ω ↦ (Y ⟨0, hm⟩ ω) ^ 2) = fun ω ↦ (centeredCoordRV A (f ⟨0, hm⟩) ω) ^ 2 := by
      ext ω
      rw [hY_eq, mul_pow, hs_sq, one_mul]
    rw [hrew, integral_centeredCoordRV_sq]
    exact (Real.sq_sqrt hvar.le).symm
  have hint3 : Integrable (fun ω ↦ |Y ⟨0, hm⟩ ω| ^ 3) P := Integrable.of_finite
  have hshev := sSup_abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova_of_sigma
    hm hind hident hmean hσ_pos hvar_eq hint3
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hc_pos : 0 < σ * √(m : ℝ) := mul_pos hσ_pos (Real.sqrt_pos.mpr hm_pos)
  have hvar_m : (σ * √(m : ℝ)) ^ 2 = (m : ℝ) * intVariance A := by
    rw [mul_pow, Real.sq_sqrt hvar.le, Real.sq_sqrt hm_pos.le]
    ring
  let v : ℝ≥0 := ⟨(m : ℝ) * intVariance A, by positivity⟩
  have hv_eq : v = ⟨(σ * √(m : ℝ)) ^ 2, sq_nonneg _⟩ := Subtype.ext hvar_m.symm
  have hc_inv_pos : 0 < (σ * √(m : ℝ))⁻¹ := inv_pos.mpr hc_pos
  have hterm_eq : ∀ x : ℝ,
      |P.real {ω | (∑ j : Fin m, s * centeredCoordRV A (f j) ω) ≤ x} -
          cdf (gaussianReal 0 v) x| =
        |P.real {ω | (σ * √(m : ℝ))⁻¹ * ∑ j : Fin m, Y j ω ≤ (σ * √(m : ℝ))⁻¹ * x} -
          cdf (gaussianReal 0 1) ((σ * √(m : ℝ))⁻¹ * x)| := fun x ↦ by
    have hset : {ω | (σ * √(m : ℝ))⁻¹ * ∑ j : Fin m, Y j ω ≤ (σ * √(m : ℝ))⁻¹ * x} =
        {ω | (∑ j : Fin m, s * centeredCoordRV A (f j) ω) ≤ x} := by
      ext ω
      simp only [Set.mem_ofPred_eq, mul_le_mul_iff_right₀ hc_inv_pos, hY_eq]
    rw [hset, hv_eq, cdf_gaussianReal_zero_eq_std hc_pos x]
  have hrange_eq :
      (Set.range fun x : ℝ ↦
          |P.real {ω | (∑ j : Fin m, s * centeredCoordRV A (f j) ω) ≤ x} -
            cdf (gaussianReal 0 v) x|) =
        Set.range fun y : ℝ ↦
          |P.real {ω | (σ * √(m : ℝ))⁻¹ * ∑ j : Fin m, Y j ω ≤ y} -
            cdf (gaussianReal 0 1) y| := by
    ext r
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(σ * √(m : ℝ))⁻¹ * x, (hterm_eq x).symm⟩
    · rintro ⟨y, rfl⟩
      refine ⟨(σ * √(m : ℝ)) * y, ?_⟩
      have hy : (σ * √(m : ℝ))⁻¹ * ((σ * √(m : ℝ)) * y) = y := by
        field_simp [hc_pos.ne']
      dsimp only
      rw [hterm_eq ((σ * √(m : ℝ)) * y), hy]
  have hsup_eq :
      sSup (Set.range fun x : ℝ ↦
          |P.real {ω | (∑ j : Fin m, s * centeredCoordRV A (f j) ω) ≤ x} -
            cdf (gaussianReal 0 ⟨(m : ℝ) * intVariance A, by positivity⟩) x|) =
        sSup (Set.range fun x : ℝ ↦
          |P.real {ω | (σ * √(m : ℝ))⁻¹ * ∑ j : Fin m, Y j ω ≤ x} -
            cdf (gaussianReal 0 1) x|) :=
    congrArg sSup hrange_eq
  have hcube : ∫ ω, |Y ⟨0, hm⟩ ω| ^ 3 ∂P ≤ (n : ℝ) * intVariance A := by
    have hrew : (fun ω ↦ |Y ⟨0, hm⟩ ω| ^ 3) =
        fun ω ↦ |centeredCoordRV A (f ⟨0, hm⟩) ω| ^ 3 := by
      ext ω
      rw [hY_eq, abs_mul, hs_abs, one_mul]
    rw [hrew]
    exact integral_abs_centeredCoordRV_cube_le hA (f ⟨0, hm⟩)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ_pos : 0 < intVariance A / (n : ℝ) ^ 2 := div_pos hvar (sq_pos_of_pos hn_pos)
  have h_sqrt_eq : σ * √(m : ℝ) = √((m : ℝ) * (intVariance A / (n : ℝ) ^ 2)) * (n : ℝ) := by
    have hsq1 :
        (σ * √(m : ℝ)) ^ 2 = (√((m : ℝ) * (intVariance A / (n : ℝ) ^ 2)) * (n : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hvar.le, Real.sq_sqrt hm_pos.le,
        Real.sq_sqrt (by positivity)]
      field_simp [hn_pos.ne']
    exact (sq_eq_sq₀ hc_pos.le (by positivity)).mp hsq1
  have h_num : (n : ℝ) * intVariance A =
      (√((m : ℝ) * (intVariance A / (n : ℝ) ^ 2))) ^ 2 * (n : ℝ) ^ 3 / (m : ℝ) := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hm_pos.ne', hn_pos.ne']
  have h_rhs :
      (4748 / 10000 : ℝ) * ((n : ℝ) * intVariance A) / (σ ^ 3 * √(m : ℝ)) =
        (4748 / 10000 : ℝ) / √((m : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := by
    have hσ_eq : σ = √((m : ℝ) * (intVariance A / (n : ℝ) ^ 2)) * (n : ℝ) / √(m : ℝ) := by
      have := h_sqrt_eq
      field_simp [Real.sqrt_pos.mpr hm_pos |>.ne'] at this ⊢
      linarith
    have hs_pos : 0 < √((m : ℝ) * (intVariance A / (n : ℝ) ^ 2)) :=
      Real.sqrt_pos.mpr (mul_pos hm_pos hδ_pos)
    have hσ3 : σ ^ 3 * √(m : ℝ) =
        (√((m : ℝ) * (intVariance A / (n : ℝ) ^ 2))) ^ 3 * (n : ℝ) ^ 3 / (m : ℝ) := by
      rw [hσ_eq, div_pow, mul_pow]
      have hm_sqrt : (√(m : ℝ)) ^ 3 = (m : ℝ) * √(m : ℝ) := by
        calc (√(m : ℝ)) ^ 3 = (√(m : ℝ)) ^ 2 * √(m : ℝ) := by ring
          _ = (m : ℝ) * √(m : ℝ) := by rw [Real.sq_sqrt hm_pos.le]
      rw [hm_sqrt]
      field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']
    rw [h_num, hσ3]
    field_simp [hs_pos.ne', hm_pos.ne', hn_pos.ne']
  have hconst : (4748 / 10000 : ℝ) / √((m : ℝ) * (intVariance A / (n : ℝ) ^ 2)) ≤
      (56 / 100 : ℝ) / √((m : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := by
    exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  rw [hsup_eq]
  calc sSup (Set.range fun x : ℝ ↦
          |P.real {ω | (σ * √(m : ℝ))⁻¹ * ∑ j : Fin m, Y j ω ≤ x} -
            cdf (gaussianReal 0 1) x|)
      ≤ (4748 / 10000 : ℝ) * (∫ ω, |Y ⟨0, hm⟩ ω| ^ 3 ∂P) / (σ ^ 3 * √(m : ℝ)) := hshev
    _ ≤ (4748 / 10000 : ℝ) * ((n : ℝ) * intVariance A) / (σ ^ 3 * √(m : ℝ)) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcube (by norm_num))
          (by positivity)
    _ = (4748 / 10000 : ℝ) / √((m : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := h_rhs
    _ ≤ (56 / 100 : ℝ) / √((m : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := hconst

/-- Shevtsova-constant (`0.56`) Berry–Esseen normal approximation for `sumRV`
(Lemma 2.6): for `1 ≤ k`, `1 ≤ n`, `A ⊆ {1, ..., n}`, and `0 < intVariance A`, writing
`δ = intVariance A / n^2`,
`sSup_x |P{sumRV k A ≤ x} - Φ_{0, k δ n^2}(x)| ≤ (56 / 100) / √(k δ)`. -/
theorem sSup_abs_sumRV_sub_cdf_gaussianReal_le_shevtsova {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (n : ℤ)) (hvar : 0 < intVariance A) :
    sSup (Set.range fun x : ℝ ↦
        |(sidonSampleMeasure k A).real {ω | sumRV k A ω ≤ x} -
          cdf (gaussianReal 0 ⟨(k : ℝ) * (intVariance A / (n : ℝ) ^ 2) * (n : ℝ) ^ 2,
            by positivity⟩) x|) ≤
      (56 / 100 : ℝ) / √((k : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_eq : (⟨(k : ℝ) * (intVariance A / (n : ℝ) ^ 2) * (n : ℝ) ^ 2, by positivity⟩ : ℝ≥0) =
      ⟨(k : ℝ) * intVariance A, by positivity⟩ := by
    ext
    dsimp only
    field_simp [hn_ne]
  have hsum_eq : ∀ ω : Fin k → ↥A,
      sumRV k A ω = ∑ j : Fin k, (1 : ℝ) * centeredCoordRV A (id j) ω := fun ω ↦ by
    simp [sumRV_apply]
  simp_rw [h_eq, hsum_eq]
  exact sSup_abs_signed_block_sum_le_shevtsova hn hk hA hvar id Function.injective_id 1
    (Or.inl rfl)

/-- Shevtsova-constant (`0.56`) Berry–Esseen normal approximation for `diffRV`
(Lemma 2.6): for `2 ≤ k`, `1 ≤ n`, `A ⊆ {1, ..., n}`, and `0 < intVariance A`, writing
`δ = intVariance A / n^2`,
`sSup_x |P{diffRV k A ≤ x} - Φ_{0, k δ n^2}(x)| ≤ 4 * ((56 / 100) / √(⌊k/2⌋₊ δ))`. -/
theorem sSup_abs_diffRV_sub_cdf_gaussianReal_le_shevtsova {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (n : ℤ)) (hvar : 0 < intVariance A) :
    sSup (Set.range fun x : ℝ ↦
        |(sidonSampleMeasure k A).real {ω | diffRV k A ω ≤ x} -
          cdf (gaussianReal 0 ⟨(k : ℝ) * (intVariance A / (n : ℝ) ^ 2) * (n : ℝ) ^ 2,
            by positivity⟩) x|) ≤
      4 * ((56 / 100 : ℝ) / √((⌊(k : ℝ) / 2⌋₊ : ℝ) * (intVariance A / (n : ℝ) ^ 2))) := by
  have hp1 : 1 ≤ (k + 1) / 2 := by omega
  have hq1 : 1 ≤ k / 2 := by omega
  have hAne : A.Nonempty := by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp at hvar
    · exact hne
  have hne : Nonempty ↥A := hAne.to_subtype
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let v₁ : ℝ≥0 := ⟨(((k + 1) / 2 : ℕ) : ℝ) * intVariance A, by positivity⟩
  let v₂ : ℝ≥0 := ⟨((k / 2 : ℕ) : ℝ) * intVariance A, by positivity⟩
  have hv_add : v₁ + v₂ =
      ⟨(k : ℝ) * (intVariance A / (n : ℝ) ^ 2) * (n : ℝ) ^ 2, by positivity⟩ := by
    ext
    dsimp only [v₁, v₂, NNReal.coe_add]
    have hadd_nat : (((k + 1) / 2 : ℕ) : ℝ) + ((k / 2 : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast ceil_half_add_floor_half k
    calc (((k + 1) / 2 : ℕ) : ℝ) * intVariance A + ((k / 2 : ℕ) : ℝ) * intVariance A
        = ((((k + 1) / 2 : ℕ) : ℝ) + ((k / 2 : ℕ) : ℝ)) * intVariance A := by ring
      _ = (k : ℝ) * (intVariance A / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 := by
          rw [hadd_nat]
          field_simp [hn_ne]
  have hconv := sSup_abs_measureReal_sub_le_sub_cdf_gaussianReal_add_le
    (measurable_of_finite (posHalfRV k A)).aemeasurable
    (measurable_of_finite (negHalfRV k A)).aemeasurable
    (indepFun_posHalfRV_negHalfRV hAne) v₁ v₂
  have hdiff_eq : ∀ ω : Fin k → ↥A, posHalfRV k A ω - negHalfRV k A ω = diffRV k A ω :=
    fun _ ↦ rfl
  simp_rw [hdiff_eq, hv_add] at hconv
  have h1_eq : ∀ ω : Fin k → ↥A, posHalfRV k A ω = ∑ i : Fin ((k + 1) / 2),
      (1 : ℝ) * centeredCoordRV A (Fin.castLE (by omega) i) ω := fun ω ↦ by
    simp [posHalfRV_apply]
  have h2_eq : ∀ ω : Fin k → ↥A, -negHalfRV k A ω = ∑ j : Fin (k / 2),
      (-1 : ℝ) * centeredCoordRV A
        (Fin.cast (ceil_half_add_floor_half k) (Fin.natAdd ((k + 1) / 2) j)) ω :=
    fun ω ↦ by simp [negHalfRV_apply]
  have hb1 : sSup (Set.range fun u : ℝ ↦
        |(sidonSampleMeasure k A).real {ω | posHalfRV k A ω ≤ u} -
          cdf (gaussianReal 0 v₁) u|) ≤
      (56 / 100 : ℝ) / √((((k + 1) / 2 : ℕ) : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := by
    simp_rw [h1_eq]
    exact sSup_abs_signed_block_sum_le_shevtsova hn hp1 hA hvar (Fin.castLE (by omega))
      (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) 1 (Or.inl rfl)
  have hb2 : sSup (Set.range fun u : ℝ ↦
        |(sidonSampleMeasure k A).real {ω | -negHalfRV k A ω ≤ u} -
          cdf (gaussianReal 0 v₂) u|) ≤
      (56 / 100 : ℝ) / √(((k / 2 : ℕ) : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := by
    simp_rw [h2_eq]
    exact sSup_abs_signed_block_sum_le_shevtsova hn hq1 hA hvar
      (fun j ↦ Fin.cast (ceil_half_add_floor_half k) (Fin.natAdd ((k + 1) / 2) j))
      (fun a b h ↦ Fin.ext (by
        have hval := congrArg Fin.val h
        simp only [Fin.val_cast, Fin.val_natAdd] at hval
        omega))
      (-1) (Or.inr rfl)
  have hqp : ((k / 2 : ℕ) : ℝ) ≤ (((k + 1) / 2 : ℕ) : ℝ) :=
    by exact_mod_cast (by omega : k / 2 ≤ (k + 1) / 2)
  have hδ_pos : 0 < intVariance A / (n : ℝ) ^ 2 := by positivity
  have hsqrt_le : √(((k / 2 : ℕ) : ℝ) * (intVariance A / (n : ℝ) ^ 2)) ≤
      √((((k + 1) / 2 : ℕ) : ℝ) * (intVariance A / (n : ℝ) ^ 2)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hqp hδ_pos.le)
  have hsqrt_pos : 0 < √(((k / 2 : ℕ) : ℝ) * (intVariance A / (n : ℝ) ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hq1) hδ_pos)
  have hb1_le : (56 / 100 : ℝ) / √((((k + 1) / 2 : ℕ) : ℝ) * (intVariance A / (n : ℝ) ^ 2)) ≤
      (56 / 100 : ℝ) / √(((k / 2 : ℕ) : ℝ) * (intVariance A / (n : ℝ) ^ 2)) :=
    div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le
  have hcomb : (56 / 100 : ℝ) / √((((k + 1) / 2 : ℕ) : ℝ) * (intVariance A / (n : ℝ) ^ 2)) +
      (56 / 100 : ℝ) / √(((k / 2 : ℕ) : ℝ) * (intVariance A / (n : ℝ) ^ 2)) ≤
      4 * ((56 / 100 : ℝ) / √((⌊(k : ℝ) / 2⌋₊ : ℝ) * (intVariance A / (n : ℝ) ^ 2))) := by
    rw [floor_half_natCast]
    have hnn : 0 ≤ (56 / 100 : ℝ) / √(((k / 2 : ℕ) : ℝ) * (intVariance A / (n : ℝ) ^ 2)) := by
      positivity
    linarith
  exact hconv.trans ((add_le_add hb1 hb2).trans hcomb)

end Papers.arxiv_2105_03706

