module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Dvorak, Ohad Klein, "Probability
   Mass of Rademacher Sums Beyond One Standard Deviation", arXiv:2104.10005v4,
   https://arxiv.org/abs/2104.10005, DOI: https://doi.org/10.1137/21m1428212. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import PaperLib.Probability.Combinatorics.LittlewoodOfford
public import PaperLib.Computability.CommunicationComplexity.BooleanFourier

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Foundational Rademacher Sum Setup and Variable Elimination

This module develops the foundational probabilistic setup, hypercube law bridge, moment and
Chebyshev inequalities, weight normalization/sorting reduction, and prefix variable-elimination
identities for `arXiv:2104.10005v4` under standard Lean axioms:

- **Canonical Rademacher families and hypercube law equivalence**: `IsRademacherFamily`,
  `cubeRademacherSum`, `cubeProb`, pushforward law equivalence with the uniform Boolean cube
  measure, exact first/second moment and variance formulas, Chebyshev's inequality, negation
  symmetry, tail identities, product-splitting conditioning, and the normalization/sorting
  reduction `IsNormalizedWeights`.
- **Variable elimination identities**: `takeWeights`, `dropWeights`, general `k`-variable prefix
  elimination, and specialized 1-, 2-, and 3-variable closed-tail and strict-tail elimination
  formulas and inequalities.

## Source correspondence

- `editedarxivjune.tex`:
  - Section 2 (Eq. (2)): `IsRademacherFamily`, `cubeRademacherSum`,
    `cubeProb`, `IsRademacherFamily.measureReal_sum_mem_eq_cubeProb`,
    `IsRademacherFamily.variance_sum_eq`, `cubeProb_ge_eq_half_abs_ge`,
    `cubeProb_abs_ge_le_sum_sq_div`, `IsNormalizedWeights`,
    `exists_isNormalizedWeights_eq_cubeProb`.
  - Section 3.4 and Section 4.2.3 (Eq. (38)):
    `takeWeights`, `dropWeights`, `cubeProb_elim_prefix`, `cubeProb_ge_elim_one`,
    `cubeProb_gt_elim_one`, `cubeProb_ge_elim_two`, `cubeProb_gt_elim_two`,
    `cubeProb_abs_ge_one_elim_two_ge`, `cubeProb_ge_elim_three`, `cubeProb_gt_elim_three`,
    `cubeProb_ge_one_elim_three_ge`, `cubeProb_ge_one_elim_three_eq`,
    `cubeProb_ge_one_of_three_step_interval_le`.
-/

public section

namespace Papers.arxiv_2104_10005

open MeasureTheory ProbabilityTheory CommunicationComplexity
open scoped ENNReal Finset

/-! ### Rademacher Families, Hypercube Law Bridge, Moments & Normalization -/

/-- A family `ε : ι → Ω → ℝ` of random variables on a measure space `(Ω, P)` is an independent
Rademacher family if `P` is a probability measure, `ε` is mutually independent under `P`, and
each coordinate `ε i` has pushforward law `TauCeti.Probability.rademacherMeasure`. -/
def IsRademacherFamily {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε : ι → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ iIndepFun ε P ∧
    ∀ i, P.map (ε i) = TauCeti.Probability.rademacherMeasure

/-- Definitional equality for `IsRademacherFamily`. -/
theorem isRademacherFamily_def {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε : ι → Ω → ℝ) :
    IsRademacherFamily P ε =
      (IsProbabilityMeasure P ∧ iIndepFun ε P ∧
        ∀ i, P.map (ε i) = TauCeti.Probability.rademacherMeasure) := by exact rfl

/-- Characterization of `IsRademacherFamily` in terms of probability measure, mutual
independence, and Rademacher marginals. -/
@[grind =]
theorem isRademacherFamily_iff {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε : ι → Ω → ℝ) :
    IsRademacherFamily P ε ↔
      IsProbabilityMeasure P ∧ iIndepFun ε P ∧
        ∀ i, P.map (ε i) = TauCeti.Probability.rademacherMeasure := Iff.rfl

/-- Weighted Rademacher sum `∑ i, a i * boolSign (ω i)` on `ι → Bool`. -/
def cubeRademacherSum {ι : Type*} [Fintype ι] (a : ι → ℝ) (ω : ι → Bool) : ℝ :=
  ∑ i, a i * boolSign (ω i)

/-- Unapplied definitional equality for `cubeRademacherSum`. -/
theorem cubeRademacherSum_def {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    cubeRademacherSum a = fun ω ↦ ∑ i, a i * boolSign (ω i) := by exact rfl

/-- Evaluation formula for `cubeRademacherSum`. -/
@[simp, grind =]
theorem cubeRademacherSum_apply {ι : Type*} [Fintype ι] (a : ι → ℝ) (ω : ι → Bool) :
    cubeRademacherSum a ω = ∑ i, a i * boolSign (ω i) := by exact rfl

/-- Real probability `(uniformBoolCubeMeasure ι).real E` of an event `E` on `ι → Bool`. -/
noncomputable def cubeProb {ι : Type*} [Fintype ι] (E : Set (ι → Bool)) : ℝ :=
  (uniformBoolCubeMeasure ι).real E

/-- Unapplied definitional equality for `cubeProb`. -/
theorem cubeProb_def {ι : Type*} [Fintype ι] :
    cubeProb (ι := ι) = fun E ↦ (uniformBoolCubeMeasure ι).real E := by exact rfl

/-- Evaluation formula for `cubeProb` via `(uniformBoolCubeMeasure ι).real`. -/
@[simp, grind =]
theorem cubeProb_apply {ι : Type*} [Fintype ι] (E : Set (ι → Bool)) :
    cubeProb E = (uniformBoolCubeMeasure ι).real E := by exact rfl

/-- Counting formula `cubeProb E = E.ncard / 2 ^ Fintype.card ι` on the Boolean cube. -/
theorem cubeProb_eq_ncard_div {ι : Type*} [Fintype ι] (E : Set (ι → Bool)) :
    cubeProb E = (E.ncard : ℝ) / 2 ^ Fintype.card ι :=
  uniformBoolCubeMeasure_real_apply E

/-- Integral of the `{0, 1}`-valued indicator of `E` equals `cubeProb E`. -/
theorem integral_indicator_eq_cubeProb {ι : Type*} [Fintype ι] (E : Set (ι → Bool)) :
    ∫ ω, E.indicator (1 : (ι → Bool) → ℝ) ω ∂uniformBoolCubeMeasure ι = cubeProb E := by
  rw [integral_indicator_one .of_discrete, cubeProb_apply]

/-- Finite-sum representation of `cubeProb E` via indicator values over `ι → Bool`. -/
theorem cubeProb_eq_sum_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Set (ι → Bool)) :
    cubeProb E =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ ω : ι → Bool, E.indicator (1 : (ι → Bool) → ℝ) ω := by
  rw [← integral_indicator_eq_cubeProb, integral_uniformBoolCubeMeasure, smul_eq_mul]

/-- The empty event on `ι → Bool` has probability zero. -/
theorem cubeProb_empty (ι : Type*) [Fintype ι] : cubeProb (∅ : Set (ι → Bool)) = 0 := by
  rw [cubeProb_apply]; simp

/-- The full hypercube `Set.univ` has probability one. -/
theorem cubeProb_univ (ι : Type*) [Fintype ι] : cubeProb (Set.univ : Set (ι → Bool)) = 1 := by
  rw [cubeProb_apply]; simp

/-- Hypercube event probabilities are nonnegative. -/
theorem cubeProb_nonneg {ι : Type*} [Fintype ι] (E : Set (ι → Bool)) : 0 ≤ cubeProb E :=
  measureReal_nonneg

/-- Monotonicity of `cubeProb` with respect to set inclusion. -/
theorem cubeProb_mono {ι : Type*} [Fintype ι] {E F : Set (ι → Bool)} (h : E ⊆ F) :
    cubeProb E ≤ cubeProb F :=
  measureReal_mono h (measure_ne_top _ _)

/-- Every event on `ι → Bool` has probability at most one. -/
theorem cubeProb_le_one {ι : Type*} [Fintype ι] (E : Set (ι → Bool)) : cubeProb E ≤ 1 := by
  have h := cubeProb_mono (Set.subset_univ E)
  rwa [cubeProb_univ] at h

/-- Finite additivity of `cubeProb` on disjoint events. -/
theorem cubeProb_union_disjoint {ι : Type*} [Fintype ι] {E F : Set (ι → Bool)}
    (h : Disjoint E F) :
    cubeProb (E ∪ F) = cubeProb E + cubeProb F :=
  measureReal_union h .of_discrete

/-- Complement probability formula `cubeProb Eᶜ = 1 - cubeProb E`. -/
theorem cubeProb_compl {ι : Type*} [Fintype ι] (E : Set (ι → Bool)) :
    cubeProb Eᶜ = 1 - cubeProb E := by
  have h := cubeProb_union_disjoint (disjoint_compl_right (a := E))
  rw [Set.union_compl_self, cubeProb_univ] at h; linarith

/-- Subadditivity of `cubeProb` on binary unions. -/
theorem cubeProb_union_le {ι : Type*} [Fintype ι] (E F : Set (ι → Bool)) :
    cubeProb (E ∪ F) ≤ cubeProb E + cubeProb F :=
  measureReal_union_le E F

/-- Invariance of `cubeProb` under any bijection between equal-cardinality Boolean cubes. -/
theorem cubeProb_preimage_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hcard : Fintype.card ι = Fintype.card κ) (e : (ι → Bool) ≃ (κ → Bool))
    (E : Set (κ → Bool)) :
    cubeProb (e ⁻¹' E) = cubeProb E := by
  rw [cubeProb_eq_ncard_div, cubeProb_eq_ncard_div, hcard, ← e.image_symm_eq_preimage,
    Set.ncard_image_of_injective E e.symm.injective]

/-- Invariance of `cubeProb` under any permutation of `ι → Bool`. -/
theorem cubeProb_preimage_perm {ι : Type*} [Fintype ι] (e : (ι → Bool) ≃ (ι → Bool))
    (E : Set (ι → Bool)) :
    cubeProb (e ⁻¹' E) = cubeProb E :=
  cubeProb_preimage_equiv rfl e E

/-- Every permutation of `ι → Bool` is measure-preserving for `uniformBoolCubeMeasure ι`. -/
theorem measurePreserving_uniformBoolCubeMeasure_equiv {ι : Type*} [Fintype ι]
    (e : (ι → Bool) ≃ (ι → Bool)) :
    MeasurePreserving e (uniformBoolCubeMeasure ι) (uniformBoolCubeMeasure ι) := by
  refine ⟨measurable_of_finite e, ?_⟩
  ext S hS
  rw [Measure.map_apply (measurable_of_finite e) hS, uniformBoolCubeMeasure_apply,
    uniformBoolCubeMeasure_apply, ← e.image_symm_eq_preimage,
    Set.ncard_image_of_injective S e.symm.injective]

/-- Reindexing invariance of the distribution of `cubeRademacherSum` along `e : κ ≃ ι`. -/
theorem cubeProb_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (a : ι → ℝ) (S : Set ℝ) :
    cubeProb {ω : κ → Bool | cubeRademacherSum (a ∘ e) ω ∈ S} =
      cubeProb {ω : ι → Bool | cubeRademacherSum a ω ∈ S} := by
  let Φ : (κ → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  rw [← cubeProb_preimage_equiv (Fintype.card_congr e) Φ]
  congr 1; ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, cubeRademacherSum_apply, Function.comp_apply]
  have h1 : ∑ i : κ, a (e i) * boolSign (Φ ω (e i)) = ∑ j : ι, a j * boolSign (Φ ω j) :=
    Equiv.sum_comp e (fun j ↦ a j * boolSign (Φ ω j))
  have h2 : ∑ i : κ, a (e i) * boolSign (ω i) = ∑ i : κ, a (e i) * boolSign (Φ ω (e i)) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Φ, Equiv.arrowCongr]
  rw [h2, h1]

private theorem map_boolSign_uniformBool :
    (Measure.uniformOfFinset (Finset.univ : Finset Bool)).map boolSign =
      TauCeti.Probability.rademacherMeasure := by
  ext s hs
  have hmb : Measurable boolSign := measurable_of_finite _
  rw [Measure.map_apply hmb hs, TauCeti.Probability.rademacherMeasure_eq]
  have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
  simp only [Measure.uniformOfFinset, Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat]
  rw [huniv, Finset.sum_pair (by decide : true ≠ false)]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hs.preimage hmb)]
  have hind₁ : (boolSign ⁻¹' s).indicator (1 : Bool → ℝ≥0∞) true =
      s.indicator (1 : ℝ → ℝ≥0∞) (-1) := by
    by_cases h : (-1 : ℝ) ∈ s <;> simp [Set.indicator, h]
  have hind₂ : (boolSign ⁻¹' s).indicator (1 : Bool → ℝ≥0∞) false =
      s.indicator (1 : ℝ → ℝ≥0∞) 1 := by
    by_cases h : (1 : ℝ) ∈ s <;> simp [Set.indicator, h]
  rw [hind₁, hind₂]
  have hc : ((1 / 2 : NNReal) : ℝ≥0∞) = 2⁻¹ := by norm_num
  change 2⁻¹ * s.indicator 1 (-1) + 2⁻¹ * s.indicator 1 1 =
    ((1 / 2 : NNReal) : ℝ≥0∞) * s.indicator 1 (-1) +
      ((1 / 2 : NNReal) : ℝ≥0∞) * s.indicator 1 1
  rw [hc]

/-- The coordinate signs `ω ↦ boolSign (ω i)` on `(ι → Bool, uniformBoolCubeMeasure ι)` form a
canonical `IsRademacherFamily`. -/
theorem isRademacherFamily_uniformBoolCubeMeasure (ι : Type*) [Fintype ι] :
    IsRademacherFamily (uniformBoolCubeMeasure ι) (fun i ω ↦ boolSign (ω i)) := by
  refine ⟨inferInstance, ?_, fun i ↦ ?_⟩
  · exact (iIndepFun_eval_uniformBoolCubeMeasure ι).comp (fun _ ↦ boolSign)
      (fun _ ↦ measurable_of_finite _)
  · have hmap := Measure.map_map (μ := uniformBoolCubeMeasure ι)
      (g := boolSign) (f := fun ω : ι → Bool ↦ ω i)
      (measurable_of_finite _) (measurable_pi_apply i)
    exact hmap.symm.trans (by
      rw [(measurePreserving_eval_uniformBoolCubeMeasure i).map_eq, map_boolSign_uniformBool])

/-- Joint pushforward law of a finite `IsRademacherFamily` equals the product Rademacher measure
on `ι → ℝ`. -/
theorem IsRademacherFamily.map_pi_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {ε : ι → Ω → ℝ} (hε : IsRademacherFamily P ε) :
    P.map (fun ω i ↦ ε i ω) = Measure.pi (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) := by
  rcases hε with ⟨hprob, hindep, hmarg⟩
  have hae : ∀ i, AEMeasurable (ε i) P := fun i ↦
    TauCeti.Probability.aemeasurable_of_map_eq_rademacherMeasure (hmarg i)
  simpa [hmarg] using (iIndepFun_iff_map_fun_eq_pi_map hae).mp hindep

private theorem IsRademacherFamily.aemeasurable_sum {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {ε : ι → Ω → ℝ} (hε : IsRademacherFamily P ε) (a : ι → ℝ) :
    AEMeasurable (fun ω ↦ ∑ i, a i * ε i ω) P := by
  have h := Finset.aemeasurable_sum (Finset.univ : Finset ι) fun i _ ↦
    (TauCeti.Probability.aemeasurable_of_map_eq_rademacherMeasure (hε.2.2 i)).const_mul (a i)
  exact h.congr (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- Pushforward measure of `∑ i, a i * ε i ω` under any `IsRademacherFamily P ε` coincides with
the pushforward of `cubeRademacherSum a` under `uniformBoolCubeMeasure ι`. -/
theorem IsRademacherFamily.map_sum_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {ε : ι → Ω → ℝ} (hε : IsRademacherFamily P ε) (a : ι → ℝ) :
    P.map (fun ω ↦ ∑ i, a i * ε i ω) =
      (uniformBoolCubeMeasure ι).map (cubeRademacherSum a) := by
  let L : (ι → ℝ) → ℝ := fun x ↦ ∑ i, a i * x i
  have hL : Measurable L := by fun_prop
  have hae₁ : AEMeasurable (fun ω i ↦ ε i ω) P := by
    rw [aemeasurable_pi_iff]
    exact fun i ↦ TauCeti.Probability.aemeasurable_of_map_eq_rademacherMeasure (hε.2.2 i)
  calc
    P.map (fun ω ↦ ∑ i, a i * ε i ω)
        = (P.map (fun ω i ↦ ε i ω)).map L :=
        (AEMeasurable.map_map_of_aemeasurable hL.aemeasurable hae₁).symm
    _ = (Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure).map L := by
        rw [hε.map_pi_eq]
    _ = ((uniformBoolCubeMeasure ι).map (fun ω i ↦ boolSign (ω i))).map L := by
        rw [(isRademacherFamily_uniformBoolCubeMeasure ι).map_pi_eq]
    _ = (uniformBoolCubeMeasure ι).map (cubeRademacherSum a) :=
        Measure.map_map hL (measurable_of_finite _)

/-- Law equivalence bridge: for any `IsRademacherFamily P ε` on a finite index set `ι` and any
measurable set `S ⊆ ℝ`, `P.real {ω | (∑ i, a i * ε i ω) ∈ S}` equals
`cubeProb {ω | cubeRademacherSum a ω ∈ S}`. -/
theorem IsRademacherFamily.measureReal_sum_mem_eq_cubeProb {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {ε : ι → Ω → ℝ} (hε : IsRademacherFamily P ε)
    (a : ι → ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    P.real {ω | (∑ i, a i * ε i ω) ∈ S} = cubeProb {ω | cubeRademacherSum a ω ∈ S} := by
  simp only [cubeProb_apply, measureReal_def]; congr 1
  calc
    P ((fun ω ↦ ∑ i, a i * ε i ω) ⁻¹' S)
        = (P.map (fun ω ↦ ∑ i, a i * ε i ω)) S :=
        (Measure.map_apply_of_aemeasurable (hε.aemeasurable_sum a) hS).symm
    _ = ((uniformBoolCubeMeasure ι).map (cubeRademacherSum a)) S := by rw [hε.map_sum_eq a]
    _ = uniformBoolCubeMeasure ι (cubeRademacherSum a ⁻¹' S) :=
        Measure.map_apply (measurable_of_finite _) hS

/-- Bitwise negation equivalence `ω ↦ fun i ↦ !ω i` on `ι → Bool`. -/
def negBoolCube (ι : Type*) : (ι → Bool) ≃ (ι → Bool) where
  toFun ω i := !ω i
  invFun ω i := !ω i
  left_inv ω := by ext i; simp
  right_inv ω := by ext i; simp

/-- Coordinate evaluation of `negBoolCube`. -/
@[simp, grind =]
theorem negBoolCube_apply (ι : Type*) (ω : ι → Bool) (i : ι) :
    negBoolCube ι ω i = !ω i := by exact rfl

/-- `negBoolCube` is self-inverse. -/
@[simp]
theorem negBoolCube_symm (ι : Type*) : (negBoolCube ι).symm = negBoolCube ι := by exact rfl

/-- Bitwise negation negates `cubeRademacherSum`. -/
theorem cubeRademacherSum_negBoolCube {ι : Type*} [Fintype ι] (a : ι → ℝ) (ω : ι → Bool) :
    cubeRademacherSum a (negBoolCube ι ω) = -cubeRademacherSum a ω := by
  simp [cubeRademacherSum_apply, mul_neg, Finset.sum_neg_distrib]

/-- Negation symmetry of `cubeRademacherSum` under `cubeProb`. -/
theorem cubeProb_neg_mem {ι : Type*} [Fintype ι] (a : ι → ℝ) (S : Set ℝ) :
    cubeProb {ω | -cubeRademacherSum a ω ∈ S} = cubeProb {ω | cubeRademacherSum a ω ∈ S} := by
  rw [← cubeProb_preimage_perm (negBoolCube ι) {ω | cubeRademacherSum a ω ∈ S}]
  congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, cubeRademacherSum_negBoolCube]

/-- Every `cubeRademacherSum` has mean zero under `uniformBoolCubeMeasure`. -/
theorem integral_cubeRademacherSum {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ∫ ω, cubeRademacherSum a ω ∂uniformBoolCubeMeasure ι = 0 := by
  classical
  rw [integral_uniformBoolCubeMeasure, smul_eq_mul]
  have hsum : ∑ x : ι → Bool, cubeRademacherSum a x = 0 := by
    have hneg := Equiv.sum_comp (negBoolCube ι) (cubeRademacherSum a)
    simp only [cubeRademacherSum_negBoolCube, Finset.sum_neg_distrib] at hneg; linarith
  change ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → Bool, cubeRademacherSum a x = 0
  rw [hsum, mul_zero]

private theorem sum_boolSign_mul_boolSign {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ∑ ω : ι → Bool, boolSign (ω i) * boolSign (ω j) =
      if i = j then (2 : ℝ) ^ Fintype.card ι else 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]
    let φ : (ι → Bool) ≃ (ι → Bool) :=
      { toFun := fun ω ↦ Function.update ω i (!ω i)
        invFun := fun ω ↦ Function.update ω i (!ω i)
        left_inv := fun ω ↦ by ext k; by_cases hk : k = i <;> simp [hk]
        right_inv := fun ω ↦ by ext k; by_cases hk : k = i <;> simp [hk] }
    have hφ := Equiv.sum_comp φ (fun ω ↦ boolSign (ω i) * boolSign (ω j))
    have heval : ∀ ω : ι → Bool,
        boolSign (φ ω i) * boolSign (φ ω j) = -(boolSign (ω i) * boolSign (ω j)) := fun ω ↦ by
      simp [φ, Function.update_of_ne (Ne.symm hij)]
    simp only [heval, Finset.sum_neg_distrib] at hφ; linarith

/-- Second moment identity `𝔼[(cubeRademacherSum a)^2] = ∑ i, a i ^ 2` on the Boolean cube. -/
theorem integral_sq_cubeRademacherSum {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ∫ ω, (cubeRademacherSum a ω) ^ 2 ∂uniformBoolCubeMeasure ι = ∑ i, a i ^ 2 := by
  classical
  rw [integral_uniformBoolCubeMeasure, smul_eq_mul]
  have hexp : ∀ ω : ι → Bool, (cubeRademacherSum a ω) ^ 2 =
      ∑ i, ∑ j, a i * a j * (boolSign (ω i) * boolSign (ω j)) := fun ω ↦ by
    rw [cubeRademacherSum_apply, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexp]; rw [Finset.sum_comm]
  have hinner : ∀ i ∈ (Finset.univ : Finset ι),
      ∑ x : ι → Bool, ∑ j : ι, a i * a j * (boolSign (x i) * boolSign (x j)) =
        (2 : ℝ) ^ Fintype.card ι * a i ^ 2 := by
    intro i _; rw [Finset.sum_comm]
    have hj : ∀ j ∈ (Finset.univ : Finset ι),
        ∑ x : ι → Bool, a i * a j * (boolSign (x i) * boolSign (x j)) =
          if i = j then (2 : ℝ) ^ Fintype.card ι * a i ^ 2 else 0 := by
      intro j _; rw [← Finset.mul_sum, sum_boolSign_mul_boolSign]
      split_ifs with hij; · subst hij; ring
      · ring
    rw [Finset.sum_congr rfl hj]; simp
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hne : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  field_simp [hne]

/-- Variance identity `Var[cubeRademacherSum a] = ∑ i, a i ^ 2` on the Boolean cube. -/
@[simp]
theorem variance_cubeRademacherSum {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    Var[cubeRademacherSum a; uniformBoolCubeMeasure ι] = ∑ i, a i ^ 2 := by
  rw [variance_of_integral_eq_zero (measurable_of_finite _).aemeasurable
    (integral_cubeRademacherSum a), integral_sq_cubeRademacherSum]

/-- First moment `𝔼[∑ i, a i * ε i] = 0` for any finite `IsRademacherFamily`. -/
theorem IsRademacherFamily.integral_sum_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {ε : ι → Ω → ℝ} (hε : IsRademacherFamily P ε) (a : ι → ℝ) :
    ∫ ω, (∑ i, a i * ε i ω) ∂P = 0 := by
  calc
    ∫ ω, (∑ i, a i * ε i ω) ∂P
        = ∫ x, x ∂P.map (fun ω ↦ ∑ i, a i * ε i ω) :=
        (integral_map (hε.aemeasurable_sum a) measurable_id.aestronglyMeasurable).symm
    _ = ∫ x, x ∂(uniformBoolCubeMeasure ι).map (cubeRademacherSum a) := by rw [hε.map_sum_eq a]
    _ = ∫ ω, cubeRademacherSum a ω ∂uniformBoolCubeMeasure ι :=
        integral_map (measurable_of_finite _).aemeasurable measurable_id.aestronglyMeasurable
    _ = 0 := integral_cubeRademacherSum a

/-- Second moment `𝔼[(∑ i, a i * ε i)^2] = ∑ i, a i ^ 2` for any finite `IsRademacherFamily`. -/
theorem IsRademacherFamily.integral_sq_sum_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {ε : ι → Ω → ℝ} (hε : IsRademacherFamily P ε) (a : ι → ℝ) :
    ∫ ω, (∑ i, a i * ε i ω) ^ 2 ∂P = ∑ i, a i ^ 2 := by
  have hsq : Measurable fun x : ℝ ↦ x ^ 2 := by fun_prop
  calc
    ∫ ω, (∑ i, a i * ε i ω) ^ 2 ∂P
        = ∫ x, x ^ 2 ∂P.map (fun ω ↦ ∑ i, a i * ε i ω) :=
        (integral_map (hε.aemeasurable_sum a) hsq.aestronglyMeasurable).symm
    _ = ∫ x, x ^ 2 ∂(uniformBoolCubeMeasure ι).map (cubeRademacherSum a) := by rw [hε.map_sum_eq a]
    _ = ∫ ω, (cubeRademacherSum a ω) ^ 2 ∂uniformBoolCubeMeasure ι :=
        integral_map (measurable_of_finite _).aemeasurable hsq.aestronglyMeasurable
    _ = ∑ i, a i ^ 2 := integral_sq_cubeRademacherSum a

/-- Variance identity `Var[∑ i, a i * ε i; P] = ∑ i, a i ^ 2` for any finite
`IsRademacherFamily`. -/
theorem IsRademacherFamily.variance_sum_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {ε : ι → Ω → ℝ} (hε : IsRademacherFamily P ε) (a : ι → ℝ) :
    Var[fun ω ↦ ∑ i, a i * ε i ω; P] = ∑ i, a i ^ 2 := by
  rw [variance_of_integral_eq_zero (hε.aemeasurable_sum a) (hε.integral_sum_eq_zero a),
    hε.integral_sq_sum_eq a]

/-- Chebyshev inequality for Rademacher sums on the Boolean hypercube: for `0 < t`, the
two-sided closed tail `|cubeRademacherSum b ω| ≥ t` has probability at most
`(∑ i, b i ^ 2) / t ^ 2`. -/
theorem cubeProb_abs_ge_le_sum_sq_div {ι : Type*} [Fintype ι] (b : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    cubeProb {ω : ι → Bool | t ≤ |cubeRademacherSum b ω|} ≤ (∑ i, b i ^ 2) / t ^ 2 := by
  let E : Set (ι → Bool) := {ω | t ≤ |cubeRademacherSum b ω|}
  have hpt : ∀ ω : ι → Bool,
      t ^ 2 * E.indicator (1 : (ι → Bool) → ℝ) ω ≤ (cubeRademacherSum b ω) ^ 2 := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one, ← sq_abs (cubeRademacherSum b ω)]
      exact pow_le_pow_left₀ ht.le hω 2
    · rw [Set.indicator_of_notMem hω, mul_zero]
      exact sq_nonneg _
  have hint := integral_mono (μ := uniformBoolCubeMeasure ι)
    (Integrable.of_finite) (Integrable.of_finite) hpt
  rw [integral_const_mul, integral_indicator_eq_cubeProb, integral_sq_cubeRademacherSum] at hint
  rwa [le_div_iff₀ (sq_pos_of_pos ht), mul_comm]

/-- Strict-tail Chebyshev inequality for Rademacher sums on the Boolean hypercube. -/
theorem cubeProb_abs_gt_le_sum_sq_div {ι : Type*} [Fintype ι] (b : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    cubeProb {ω : ι → Bool | t < |cubeRademacherSum b ω|} ≤ (∑ i, b i ^ 2) / t ^ 2 := by
  refine (cubeProb_mono fun ω hω ↦ ?_).trans (cubeProb_abs_ge_le_sum_sq_div b ht)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact le_of_lt hω

/-- Symmetry between lower and upper closed tails of `cubeRademacherSum`. -/
theorem cubeProb_le_neg_eq {ι : Type*} [Fintype ι] (a : ι → ℝ) (t : ℝ) :
    cubeProb {ω | cubeRademacherSum a ω ≤ -t} = cubeProb {ω | t ≤ cubeRademacherSum a ω} := by
  have hset : {ω | cubeRademacherSum a ω ≤ -t} =
      {ω | -cubeRademacherSum a ω ∈ Set.Ici t} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Ici]; constructor <;> intro h <;> linarith
  rw [hset, cubeProb_neg_mem]; rfl

/-- Symmetry between lower and upper strict tails of `cubeRademacherSum`. -/
theorem cubeProb_lt_neg_eq {ι : Type*} [Fintype ι] (a : ι → ℝ) (t : ℝ) :
    cubeProb {ω | cubeRademacherSum a ω < -t} = cubeProb {ω | t < cubeRademacherSum a ω} := by
  have hset : {ω | cubeRademacherSum a ω < -t} =
      {ω | -cubeRademacherSum a ω ∈ Set.Ioi t} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Ioi]; constructor <;> intro h <;> linarith
  rw [hset, cubeProb_neg_mem]; rfl

/-- Closed-tail symmetry identity: for `0 < t`, the upper tail `cubeRademacherSum a ω ≥ t` has
half the probability of the two-sided tail `|cubeRademacherSum a ω| ≥ t`. -/
theorem cubeProb_ge_eq_half_abs_ge {ι : Type*} [Fintype ι] (a : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    cubeProb {ω | t ≤ cubeRademacherSum a ω} =
      (1 / 2) * cubeProb {ω | t ≤ |cubeRademacherSum a ω|} := by
  have hunion : {ω | t ≤ |cubeRademacherSum a ω|} =
      {ω | t ≤ cubeRademacherSum a ω} ∪ {ω | cubeRademacherSum a ω ≤ -t} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
    constructor
    · rintro (h | h); · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h); · exact Or.inl h
      · exact Or.inr (by linarith)
  have hdisj : Disjoint {ω | t ≤ cubeRademacherSum a ω}
      {ω | cubeRademacherSum a ω ≤ -t} := by
    rw [Set.disjoint_left]; intro ω h₁ h₂; simp only [Set.mem_ofPred_eq] at h₁ h₂; linarith
  rw [hunion, cubeProb_union_disjoint hdisj, cubeProb_le_neg_eq]; ring

/-- Open-tail symmetry identity: for `0 ≤ t`, the strict upper tail `cubeRademacherSum a ω > t`
has half the probability of `|cubeRademacherSum a ω| > t`. -/
theorem cubeProb_gt_eq_half_abs_gt {ι : Type*} [Fintype ι] (a : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    cubeProb {ω | t < cubeRademacherSum a ω} =
      (1 / 2) * cubeProb {ω | t < |cubeRademacherSum a ω|} := by
  have hunion : {ω | t < |cubeRademacherSum a ω|} =
      {ω | t < cubeRademacherSum a ω} ∪ {ω | cubeRademacherSum a ω < -t} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, lt_abs]
    constructor
    · rintro (h | h); · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h); · exact Or.inl h
      · exact Or.inr (by linarith)
  have hdisj : Disjoint {ω | t < cubeRademacherSum a ω}
      {ω | cubeRademacherSum a ω < -t} := by
    rw [Set.disjoint_left]; intro ω h₁ h₂; simp only [Set.mem_ofPred_eq] at h₁ h₂; linarith
  rw [hunion, cubeProb_union_disjoint hdisj, cubeProb_lt_neg_eq]; ring

/-- Union bound decomposing `{ω | t ≤ |cubeRademacherSum a ω|}` into upper and lower tails at
arbitrary real threshold `t`. -/
theorem cubeProb_abs_ge_le_add_tails {ι : Type*} [Fintype ι] (a : ι → ℝ) (t : ℝ) :
    cubeProb {ω | t ≤ |cubeRademacherSum a ω|} ≤
      cubeProb {ω | t ≤ cubeRademacherSum a ω} +
        cubeProb {ω | cubeRademacherSum a ω ≤ -t} := by
  have hsub : {ω | t ≤ |cubeRademacherSum a ω|} ⊆
      {ω | t ≤ cubeRademacherSum a ω} ∪ {ω | cubeRademacherSum a ω ≤ -t} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, le_abs] at hω
    rcases hω with h | h; · exact Or.inl h
    · exact Or.inr (by simp only [Set.mem_ofPred_eq]; linarith)
  exact (cubeProb_mono hsub).trans (cubeProb_union_le _ _)

/-- For any real threshold `t`, the two-sided closed tail `|cubeRademacherSum b v| ≥ t` has
probability at most twice the upper closed tail `cubeRademacherSum b v ≥ t`. -/
theorem cubeProb_abs_ge_le_two_mul_ge {ι : Type*} [Fintype ι] (b : ι → ℝ) (t : ℝ) :
    cubeProb {v | t ≤ |cubeRademacherSum b v|} ≤
      2 * cubeProb {v | t ≤ cubeRademacherSum b v} := by
  have h := cubeProb_abs_ge_le_add_tails b t; rw [cubeProb_le_neg_eq] at h; linarith

/-- Complement identity between the two-sided closed tail `|cubeRademacherSum a ω| ≥ t` and the
symmetric open interval `(-t, t)`. -/
theorem cubeProb_abs_ge_eq_one_sub_Ioo {ι : Type*} [Fintype ι] (a : ι → ℝ) (t : ℝ) :
    cubeProb {ω : ι → Bool | t ≤ |cubeRademacherSum a ω|} =
      1 - cubeProb {ω : ι → Bool | cubeRademacherSum a ω ∈ Set.Ioo (-t) t} := by
  have hset : {ω : ι → Bool | t ≤ |cubeRademacherSum a ω|} =
      {ω : ι → Bool | cubeRademacherSum a ω ∈ Set.Ioo (-t) t}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Ioo, ← abs_lt, not_lt]
  rw [hset, cubeProb_compl]

/-- Every symmetric Rademacher sum is nonnegative with probability at least `1 / 2`. -/
theorem half_le_cubeProb_nonneg {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    1 / 2 ≤ cubeProb {ω | 0 ≤ cubeRademacherSum a ω} := by
  have h := cubeProb_abs_ge_le_add_tails a 0
  have huniv : {ω : ι → Bool | 0 ≤ |cubeRademacherSum a ω|} = Set.univ := by ext ω; simp
  have hsym := cubeProb_le_neg_eq a 0
  rw [neg_zero] at h hsym; rw [huniv, cubeProb_univ, hsym] at h; linarith

/-- Every symmetric Rademacher sum is strictly positive with probability at most `1 / 2`. -/
theorem cubeProb_pos_le_half {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    cubeProb {ω | 0 < cubeRademacherSum a ω} ≤ 1 / 2 := by
  rw [cubeProb_gt_eq_half_abs_gt a le_rfl]
  linarith [cubeProb_le_one {ω | 0 < |cubeRademacherSum a ω|}]

/-- Replacing each weight `a i` by `|a i|` preserves the distribution of `cubeRademacherSum`. -/
theorem cubeProb_abs_weights {ι : Type*} [Fintype ι] (a : ι → ℝ) (S : Set ℝ) :
    cubeProb {ω | cubeRademacherSum (fun i ↦ |a i|) ω ∈ S} =
      cubeProb {ω | cubeRademacherSum a ω ∈ S} := by
  classical
  let φ : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun ω i ↦ if a i < 0 then !ω i else ω i
      invFun := fun ω i ↦ if a i < 0 then !ω i else ω i
      left_inv := fun ω ↦ by ext i; by_cases h : a i < 0 <;> simp [h]
      right_inv := fun ω ↦ by ext i; by_cases h : a i < 0 <;> simp [h] }
  rw [← cubeProb_preimage_perm φ {ω | cubeRademacherSum a ω ∈ S}]
  congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, cubeRademacherSum_apply]
  have hterm : ∀ i, a i * boolSign (φ ω i) = |a i| * boolSign (ω i) := fun i ↦ by
    by_cases h : a i < 0; · simp [φ, h, abs_of_neg h]
    · simp [φ, h, abs_of_nonneg (not_lt.mp h)]
  simp_rw [hterm]

/-- Restricting a hypercube event that depends only on `s : Finset ι` preserves `cubeProb`. -/
theorem cubeProb_restrict_finset {ι : Type*} [Fintype ι] (s : Finset ι)
    (E : Set (s → Bool)) :
    cubeProb {ω : ι → Bool | (fun i : s ↦ ω i) ∈ E} = cubeProb E := by
  classical
  let eSplit : (ι → Bool) ≃ (s → Bool) × ({i : ι // i ∉ s} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun i ↦ i ∈ s) (fun _ ↦ Bool)
  have hpre : {ω : ι → Bool | (fun i : s ↦ ω i) ∈ E} =
      eSplit ⁻¹' (E ×ˢ (Set.univ : Set ({i : ι // i ∉ s} → Bool))) := by
    ext ω; simp [eSplit, Equiv.piEquivPiSubtypeProd]
  rw [hpre, cubeProb_eq_ncard_div, cubeProb_eq_ncard_div,
    ← eSplit.image_symm_eq_preimage, Set.ncard_image_of_injective _ eSplit.symm.injective,
    Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]
  have hcard : Fintype.card ι = Fintype.card s + Fintype.card {i : ι // i ∉ s} := by
    simpa using (Fintype.card_congr (Equiv.sumCompl (fun i : ι ↦ i ∈ s))).symm
  rw [hcard, pow_add]; push_cast
  have hne : (2 : ℝ) ^ Fintype.card {i : ι // i ∉ s} ≠ 0 := by positivity
  field_simp [hne]

/-- Dropping zero-weight coordinates outside `s : Finset ι` preserves the distribution of
`cubeRademacherSum`. -/
theorem cubeProb_sum_finset_of_eq_zero {ι : Type*} [Fintype ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i, i ∉ s → a i = 0) (S : Set ℝ) :
    cubeProb {ω : ι → Bool | cubeRademacherSum a ω ∈ S} =
      cubeProb {u : s → Bool | cubeRademacherSum (fun i : s ↦ a i) u ∈ S} := by
  classical
  rw [← cubeProb_restrict_finset s {u : s → Bool | cubeRademacherSum (fun i : s ↦ a i) u ∈ S}]
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, cubeRademacherSum_apply]
  have hattach : ∑ i : s, a i * boolSign (ω i) = ∑ i ∈ s, a i * boolSign (ω i) := by
    simpa using Finset.sum_attach s (fun i ↦ a i * boolSign (ω i))
  rw [hattach, ← Finset.sum_subset (Finset.subset_univ s) (fun i _ his ↦ by simp [ha i his])]

/-- Product-splitting conditioning formula on `s : Finset ι`, expressing `cubeProb E` as the
average over outside coordinates `v : {i : ι // i ∉ s} → Bool` of slice probabilities on `s`. -/
theorem cubeProb_conditioning_finset {ι : Type*} [Fintype ι]
    (s : Finset ι) (E : Set (ι → Bool)) :
    have := Classical.decEq ι
    cubeProb E =
      ∫ v : {i : ι // i ∉ s} → Bool,
        cubeProb {u : s → Bool |
          (fun i : ι ↦ if h : i ∈ s then u ⟨i, h⟩ else v ⟨i, h⟩) ∈ E}
        ∂uniformBoolCubeMeasure {i : ι // i ∉ s} := by
  classical
  extract_lets
  let eSplit : (ι → Bool) ≃ (s → Bool) × ({i : ι // i ∉ s} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun i ↦ i ∈ s) (fun _ ↦ Bool)
  rw [integral_uniformBoolCubeMeasure, cubeProb_eq_sum_indicator, smul_eq_mul]
  have hsum_eq : ∑ ω : ι → Bool, E.indicator (1 : (ι → Bool) → ℝ) ω =
      ∑ v : {i : ι // i ∉ s} → Bool, ∑ u : s → Bool,
        {u : s → Bool |
          (fun i : ι ↦ if h : i ∈ s then u ⟨i, h⟩ else v ⟨i, h⟩) ∈ E}.indicator
          (1 : (s → Bool) → ℝ) u := by
    rw [← Equiv.sum_comp eSplit.symm (fun ω ↦ E.indicator (1 : (ι → Bool) → ℝ) ω),
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    have hsymm : eSplit.symm (u, v) =
        fun i : ι ↦ if h : i ∈ s then u ⟨i, h⟩ else v ⟨i, h⟩ := by
      ext i; by_cases hi : i ∈ s <;> simp [eSplit, Equiv.piEquivPiSubtypeProd, hi]
    rw [hsymm]
    by_cases hmem : (fun i : ι ↦ if h : i ∈ s then u ⟨i, h⟩ else v ⟨i, h⟩) ∈ E <;>
      simp [Set.indicator, hmem]
  have hslice : ∀ v : {i : ι // i ∉ s} → Bool,
      cubeProb {u : s → Bool |
        (fun i : ι ↦ if h : i ∈ s then u ⟨i, h⟩ else v ⟨i, h⟩) ∈ E} =
        ((2 : ℝ) ^ Fintype.card s)⁻¹ *
          ∑ u : s → Bool,
            {u : s → Bool |
              (fun i : ι ↦ if h : i ∈ s then u ⟨i, h⟩ else v ⟨i, h⟩) ∈ E}.indicator
              (1 : (s → Bool) → ℝ) u := fun _ ↦ cubeProb_eq_sum_indicator _
  simp_rw [hslice, ← Finset.mul_sum, ← hsum_eq]
  have hcard : Fintype.card ι = Fintype.card s + Fintype.card {i : ι // i ∉ s} := by
    simpa using (Fintype.card_congr (Equiv.sumCompl (fun i : ι ↦ i ∈ s))).symm
  calc
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ ω, E.indicator 1 ω
        = ((2 : ℝ) ^ Fintype.card {i : ι // i ∉ s})⁻¹ *
            (((2 : ℝ) ^ Fintype.card s)⁻¹ * ∑ ω, E.indicator 1 ω) := by
          rw [hcard, pow_add, mul_inv_rev]; ring
    _ = ((2 : ℝ) ^ Fintype.card {i : ι // i ∉ s})⁻¹ * _ := rfl

/-- Normalized weight assumption: nonincreasing positive weights
`a 0 ≥ a 1 ≥ ... ≥ a (n - 1) > 0` with unit `ℓ²` norm `∑ i, a i ^ 2 = 1`. -/
def IsNormalizedWeights {n : ℕ} (a : Fin n → ℝ) : Prop :=
  Antitone a ∧ (∀ i, 0 < a i) ∧ ∑ i, a i ^ 2 = 1

/-- Definitional equality for `IsNormalizedWeights`. -/
theorem isNormalizedWeights_def {n : ℕ} (a : Fin n → ℝ) :
    IsNormalizedWeights a = (Antitone a ∧ (∀ i, 0 < a i) ∧ ∑ i, a i ^ 2 = 1) := by exact rfl

/-- Characterization of `IsNormalizedWeights`. -/
@[grind =]
theorem isNormalizedWeights_iff {n : ℕ} (a : Fin n → ℝ) :
    IsNormalizedWeights a ↔ Antitone a ∧ (∀ i, 0 < a i) ∧ ∑ i, a i ^ 2 = 1 := Iff.rfl

/-- Nonincreasing ordering projection from `IsNormalizedWeights`. -/
theorem IsNormalizedWeights.antitone {n : ℕ} {a : Fin n → ℝ} (ha : IsNormalizedWeights a) :
    Antitone a := ha.1

/-- Strict positivity projection from `IsNormalizedWeights`. -/
theorem IsNormalizedWeights.pos {n : ℕ} {a : Fin n → ℝ} (ha : IsNormalizedWeights a)
    (i : Fin n) : 0 < a i := ha.2.1 i

/-- Unit `ℓ²` norm projection from `IsNormalizedWeights`. -/
theorem IsNormalizedWeights.sum_sq {n : ℕ} {a : Fin n → ℝ} (ha : IsNormalizedWeights a) :
    ∑ i, a i ^ 2 = 1 := ha.2.2

/-- Every `IsNormalizedWeights` tuple has length at least `1`. -/
theorem IsNormalizedWeights.one_le_length {n : ℕ} {a : Fin n → ℝ} (ha : IsNormalizedWeights a) :
    1 ≤ n := by
  by_contra hn; have h0 : n = 0 := by omega
  subst h0; have := ha.sum_sq; simp at this

/-- Every coordinate of an `IsNormalizedWeights` tuple is at most `1`. -/
theorem IsNormalizedWeights.le_one {n : ℕ} {a : Fin n → ℝ} (ha : IsNormalizedWeights a)
    (i : Fin n) : a i ≤ 1 := by
  have hsq : a i ^ 2 ≤ 1 := by
    rw [← ha.sum_sq]; exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ i)
  nlinarith [ha.pos i]

/-- Normalization and sorting reduction: any weight family `a : ι → ℝ` with positive variance
can be rescaled, stripped of zero coordinates, made positive, and sorted into an
`IsNormalizedWeights` tuple `b : Fin n → ℝ` with identical normalized Rademacher distribution. -/
theorem exists_isNormalizedWeights_eq_cubeProb {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (hvar : 0 < ∑ i, a i ^ 2) :
    ∃ (n : ℕ) (b : Fin n → ℝ),
      1 ≤ n ∧ IsNormalizedWeights b ∧
      ((∃ i j, i ≠ j ∧ a i ≠ 0 ∧ a j ≠ 0) → 2 ≤ n) ∧
      ∀ S : Set ℝ,
        cubeProb {ω : ι → Bool | cubeRademacherSum a ω / √(∑ i, a i ^ 2) ∈ S} =
          cubeProb {ω : Fin n → Bool | cubeRademacherSum b ω ∈ S} := by
  classical
  set σ : ℝ := √(∑ i, a i ^ 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hσ_sq : σ ^ 2 = ∑ i, a i ^ 2 := Real.sq_sqrt hvar.le
  let supp : Finset ι := Finset.univ.filter fun i ↦ a i ≠ 0
  let n : ℕ := supp.card
  have hn_pos : 1 ≤ n := by
    have hex : ∃ i, a i ≠ 0 := by by_contra hall; push Not at hall; simp [hall] at hvar
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.one_le_card.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let eSupp : Fin n ≃ supp :=
    (finCongr (Fintype.card_coe supp).symm).trans (Fintype.equivFin supp).symm
  let raw : Fin n → ℝ := fun k ↦ |a (eSupp k)| / σ
  let perm : Equiv.Perm (Fin n) := Tuple.sortDesc raw
  let b : Fin n → ℝ := raw ∘ perm
  refine ⟨n, b, hn_pos, ⟨Tuple.antitone_sortDesc raw, ?_, ?_⟩, ?_, ?_⟩
  · intro k; exact div_pos (abs_pos.mpr (Finset.mem_filter.mp (eSupp (perm k)).2).2) hσ_pos
  · have hperm_sq : ∑ k : Fin n, b k ^ 2 = ∑ k : Fin n, raw k ^ 2 :=
      Equiv.sum_comp perm (fun k ↦ raw k ^ 2)
    rw [hperm_sq]
    have hraw_sq : ∑ k : Fin n, raw k ^ 2 = (∑ x : supp, (a x) ^ 2) / σ ^ 2 := by
      simp only [raw, div_pow, sq_abs, ← Finset.sum_div]
      exact congrArg (· / σ ^ 2) (Equiv.sum_comp eSupp fun x : supp ↦ (a x) ^ 2)
    have hsupp_sq : ∑ x : supp, (a x) ^ 2 = ∑ i : ι, a i ^ 2 := by
      have hattach : ∑ x : supp, (a x) ^ 2 = ∑ i ∈ supp, a i ^ 2 := by
        simpa using Finset.sum_attach supp (fun i ↦ a i ^ 2)
      rw [hattach]
      exact Finset.sum_subset (Finset.subset_univ supp) fun i _ hi ↦ by
        have h0 : a i = 0 := by simpa [supp] using hi
        simp [h0]
    rw [hraw_sq, hsupp_sq, hσ_sq, div_self hvar.ne']
  · rintro ⟨i, j, hij, hai, haj⟩
    exact Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩,
      j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, haj⟩, hij⟩
  · intro S
    let aScaled : ι → ℝ := fun i ↦ a i / σ
    have hscale : {ω : ι → Bool | cubeRademacherSum a ω / σ ∈ S} =
        {ω : ι → Bool | cubeRademacherSum aScaled ω ∈ S} := by
      ext ω; simp only [Set.mem_ofPred_eq, cubeRademacherSum_apply, aScaled, Finset.sum_div]
      have hmul : ∑ i, a i * boolSign (ω i) / σ = ∑ i, a i / σ * boolSign (ω i) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmul]
    have ha0 : ∀ i, i ∉ supp → |aScaled i| = 0 := fun i hi ↦ by
      have h0 : a i = 0 := by simpa [supp] using hi
      simp [aScaled, h0]
    rw [hscale, ← cubeProb_abs_weights aScaled S,
      cubeProb_sum_finset_of_eq_zero supp (fun i ↦ |aScaled i|) ha0 S]
    have hsub : (fun x : supp ↦ |aScaled x|) = fun x : supp ↦ |a x| / σ := by
      ext x; simp [aScaled, abs_div, abs_of_pos hσ_pos]
    rw [hsub, ← cubeProb_reindex eSupp (fun x : supp ↦ |a x| / σ) S]
    exact (cubeProb_reindex perm raw S).symm

/-! ### Variable Elimination Identities -/

/-- Prefix weight vector `(a 0, ..., a (k - 1))` of length `k`. -/
def takeWeights {n : ℕ} (k : ℕ) (hk : k ≤ n) (a : Fin n → ℝ) : Fin k → ℝ :=
  fun i ↦ a ⟨i.1, by omega⟩

/-- Unapplied definitional equality for `takeWeights`. -/
theorem takeWeights_def {n : ℕ} (k : ℕ) (hk : k ≤ n) (a : Fin n → ℝ) :
    takeWeights k hk a = fun i : Fin k ↦ a ⟨i.1, by omega⟩ := by exact rfl

/-- Coordinate evaluation of `takeWeights`. -/
@[simp, grind =]
theorem takeWeights_apply {n : ℕ} (k : ℕ) (hk : k ≤ n) (a : Fin n → ℝ) (i : Fin k) :
    takeWeights k hk a i = a ⟨i.1, by omega⟩ := by exact rfl

/-- Suffix weight vector `(a k, ..., a (n - 1))` of length `n - k`. -/
def dropWeights {n : ℕ} (k : ℕ) (a : Fin n → ℝ) : Fin (n - k) → ℝ :=
  fun i ↦ a ⟨k + i.1, by omega⟩

/-- Unapplied definitional equality for `dropWeights`. -/
theorem dropWeights_def {n : ℕ} (k : ℕ) (a : Fin n → ℝ) :
    dropWeights k a = fun i : Fin (n - k) ↦ a ⟨k + i.1, by omega⟩ := by exact rfl

/-- Coordinate evaluation of `dropWeights`. -/
@[simp, grind =]
theorem dropWeights_apply {n : ℕ} (k : ℕ) (a : Fin n → ℝ) (i : Fin (n - k)) :
    dropWeights k a i = a ⟨k + i.1, by omega⟩ := by exact rfl

/-- Sum of squares of `dropWeights k a` equals total sum of squares minus prefix sum of
squares. -/
theorem sum_sq_dropWeights {n : ℕ} (k : ℕ) (hk : k ≤ n) (a : Fin n → ℝ) :
    ∑ i : Fin (n - k), (dropWeights k a i) ^ 2 =
      ∑ i : Fin n, a i ^ 2 - ∑ i : Fin k, (takeWeights k hk a i) ^ 2 := by
  let eIdx : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  rw [← Equiv.sum_comp eIdx (fun i ↦ a i ^ 2), Fintype.sum_sum_type]
  have hl : ∑ i : Fin k, a (eIdx (Sum.inl i)) ^ 2 =
      ∑ i : Fin k, (takeWeights k hk a i) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
    have hi : eIdx (Sum.inl i) = ⟨i.1, by omega⟩ := by ext; simp [eIdx]
    rw [hi, takeWeights_apply]
  have hr : ∑ j : Fin (n - k), a (eIdx (Sum.inr j)) ^ 2 =
      ∑ j : Fin (n - k), (dropWeights k a j) ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
    have hj : eIdx (Sum.inr j) = ⟨k + j.1, by omega⟩ := by ext; simp [eIdx]
    rw [hj, dropWeights_apply]
  rw [hl, hr]; ring

/-- General `k`-variable prefix elimination identity for `cubeRademacherSum` into `S : Set ℝ`. -/
theorem cubeProb_elim_prefix {n : ℕ} (k : ℕ) (hk : k ≤ n) (a : Fin n → ℝ) (S : Set ℝ) :
    cubeProb {ω : Fin n → Bool | cubeRademacherSum a ω ∈ S} =
      ((2 : ℝ) ^ k)⁻¹ * ∑ u : Fin k → Bool,
        cubeProb {v : Fin (n - k) → Bool |
          cubeRademacherSum (takeWeights k hk a) u +
            cubeRademacherSum (dropWeights k a) v ∈ S} := by
  let eIdx : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  let eCube : (Fin k → Bool) × (Fin (n - k) → Bool) ≃ (Fin n → Bool) :=
    (Equiv.sumArrowEquivProdArrow (Fin k) (Fin (n - k)) Bool).symm.trans
      (Equiv.arrowCongr eIdx (Equiv.refl Bool))
  rw [cubeProb_eq_sum_indicator, Fintype.card_fin]
  let E : Set (Fin n → Bool) := {ω | cubeRademacherSum a ω ∈ S}
  let Eu (u : Fin k → Bool) : Set (Fin (n - k) → Bool) :=
    {v | cubeRademacherSum (takeWeights k hk a) u +
      cubeRademacherSum (dropWeights k a) v ∈ S}
  have hsum : ∑ ω : Fin n → Bool, E.indicator (1 : (Fin n → Bool) → ℝ) ω =
      ∑ u : Fin k → Bool, ∑ v : Fin (n - k) → Bool,
        (Eu u).indicator (1 : (Fin (n - k) → Bool) → ℝ) v := by
    rw [← Equiv.sum_comp eCube (fun ω ↦ E.indicator (1 : (Fin n → Bool) → ℝ) ω),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    have hsplit : cubeRademacherSum a (eCube (u, v)) =
        cubeRademacherSum (takeWeights k hk a) u +
          cubeRademacherSum (dropWeights k a) v := by
      simp only [cubeRademacherSum_apply]
      rw [← Equiv.sum_comp eIdx (fun i ↦ a i * boolSign (eCube (u, v) i)), Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : eIdx (Sum.inl i) = ⟨i.1, by omega⟩ := by ext; simp [eIdx]
        have hev : eCube (u, v) (eIdx (Sum.inl i)) = u i := by simp [eCube, Equiv.arrowCongr]
        rw [hev, hi, takeWeights_apply]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : eIdx (Sum.inr j) = ⟨k + j.1, by omega⟩ := by ext; simp [eIdx]
        have hev : eCube (u, v) (eIdx (Sum.inr j)) = v j := by simp [eCube, Equiv.arrowCongr]
        rw [hev, hj, dropWeights_apply]
    by_cases hmem : v ∈ Eu u
    · have hmem' : eCube (u, v) ∈ E := by
        simpa only [E, Eu, Set.mem_ofPred_eq, hsplit] using hmem
      rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]; rfl
    · have hmem' : eCube (u, v) ∉ E := by
        simpa only [E, Eu, Set.mem_ofPred_eq, hsplit] using hmem
      rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem]
  have hslice : ∀ u : Fin k → Bool,
      cubeProb (Eu u) =
        ((2 : ℝ) ^ (n - k))⁻¹ * ∑ v : Fin (n - k) → Bool,
          (Eu u).indicator (1 : (Fin (n - k) → Bool) → ℝ) v := fun _ ↦ by
    rw [cubeProb_eq_sum_indicator, Fintype.card_fin]
  change ((2 : ℝ) ^ n)⁻¹ * ∑ ω, E.indicator 1 ω =
    ((2 : ℝ) ^ k)⁻¹ * ∑ u, cubeProb (Eu u)
  simp_rw [hslice, ← Finset.mul_sum, ← hsum]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hpow, mul_inv_rev]; ring

private theorem sum_fin1_bool (f : (Fin 1 → Bool) → ℝ) :
    ∑ u : Fin 1 → Bool, f u = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  let e : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ ↦ b, invFun := fun u ↦ u 0,
      left_inv := fun _ ↦ rfl, right_inv := fun u ↦ by ext i; fin_cases i; rfl }
  rw [← Equiv.sum_comp e f, Fintype.sum_bool]
  change f (fun _ ↦ true) + f (fun _ ↦ false) = f (fun _ ↦ false) + f (fun _ ↦ true); ring

private theorem sum_fin2_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ u : Fin 2 → Bool, f u =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun u ↦ (u 0, u 1),
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun u ↦ by ext i; fin_cases i <;> simp }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]; simp only [Fintype.sum_bool]
  change (f ![true, true] + f ![true, false]) + (f ![false, true] + f ![false, false]) = _; ring

private theorem sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) :
    ∑ u : Fin 3 → Bool, f u =
      f ![false, false, false] + f ![false, false, true] +
      f ![false, true, false] + f ![false, true, true] +
      f ![true, false, false] + f ![true, false, true] +
      f ![true, true, false] + f ![true, true, true] := by
  let e : Bool × (Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2], invFun := fun u ↦ (u 0, (u 1, u 2)),
      left_inv := fun ⟨_, _, _⟩ ↦ by simp, right_inv := fun u ↦ by ext i; fin_cases i <;> simp }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  change ((f ![true, true, true] + f ![true, true, false]) +
      (f ![true, false, true] + f ![true, false, false])) +
    ((f ![false, true, true] + f ![false, true, false]) +
      (f ![false, false, true] + f ![false, false, false])) = _; ring

/-- One-variable closed-tail elimination formula. -/
theorem cubeProb_ge_elim_one {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (x : ℝ) :
    cubeProb {ω : Fin n → Bool | x ≤ cubeRademacherSum a ω} =
      (1 / 2) *
        (cubeProb {v | x - a ⟨0, by omega⟩ ≤ cubeRademacherSum (dropWeights 1 a) v} +
         cubeProb {v | x + a ⟨0, by omega⟩ ≤ cubeRademacherSum (dropWeights 1 a) v}) := by
  have h := cubeProb_elim_prefix 1 hn a (Set.Ici x)
  simp only [Set.mem_Ici] at h; rw [h, sum_fin1_bool]
  have h0 : cubeRademacherSum (takeWeights 1 hn a) (fun _ ↦ false) = a ⟨0, by omega⟩ := by
    simp [cubeRademacherSum_apply, takeWeights_apply]
  have h1 : cubeRademacherSum (takeWeights 1 hn a) (fun _ ↦ true) = -a ⟨0, by omega⟩ := by
    simp [cubeRademacherSum_apply, takeWeights_apply]
  have hshift (s : ℝ) : {v | x ≤ s + cubeRademacherSum (dropWeights 1 a) v} =
      {v | x - s ≤ cubeRademacherSum (dropWeights 1 a) v} := by
    ext v; simp only [Set.mem_ofPred_eq]; constructor <;> intro hv <;> linarith
  rw [h0, h1, hshift, hshift]; ring_nf

/-- One-variable strict-tail elimination formula. -/
theorem cubeProb_gt_elim_one {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (x : ℝ) :
    cubeProb {ω : Fin n → Bool | x < cubeRademacherSum a ω} =
      (1 / 2) *
        (cubeProb {v | x - a ⟨0, by omega⟩ < cubeRademacherSum (dropWeights 1 a) v} +
         cubeProb {v | x + a ⟨0, by omega⟩ < cubeRademacherSum (dropWeights 1 a) v}) := by
  have h := cubeProb_elim_prefix 1 hn a (Set.Ioi x)
  simp only [Set.mem_Ioi] at h; rw [h, sum_fin1_bool]
  have h0 : cubeRademacherSum (takeWeights 1 hn a) (fun _ ↦ false) = a ⟨0, by omega⟩ := by
    simp [cubeRademacherSum_apply, takeWeights_apply]
  have h1 : cubeRademacherSum (takeWeights 1 hn a) (fun _ ↦ true) = -a ⟨0, by omega⟩ := by
    simp [cubeRademacherSum_apply, takeWeights_apply]
  have hshift (s : ℝ) : {v | x < s + cubeRademacherSum (dropWeights 1 a) v} =
      {v | x - s < cubeRademacherSum (dropWeights 1 a) v} := by
    ext v; simp only [Set.mem_ofPred_eq]; constructor <;> intro hv <;> linarith
  rw [h0, h1, hshift, hshift]; ring_nf

/-- Two-variable closed-tail elimination formula. -/
theorem cubeProb_ge_elim_two {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (x : ℝ) :
    cubeProb {ω : Fin n → Bool | x ≤ cubeRademacherSum a ω} =
      (1 / 4) *
        (cubeProb {v | x - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤
            cubeRademacherSum (dropWeights 2 a) v} +
         cubeProb {v | x - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≤
            cubeRademacherSum (dropWeights 2 a) v} +
         cubeProb {v | x + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤
            cubeRademacherSum (dropWeights 2 a) v} +
         cubeProb {v | x + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≤
            cubeRademacherSum (dropWeights 2 a) v}) := by
  have h := cubeProb_elim_prefix 2 hn a (Set.Ici x)
  simp only [Set.mem_Ici] at h; rw [h, sum_fin2_bool]
  have heval (b₀ b₁ : Bool) :
      cubeRademacherSum (takeWeights 2 hn a) ![b₀, b₁] =
        a ⟨0, by omega⟩ * boolSign b₀ + a ⟨1, by omega⟩ * boolSign b₁ := by
    simp [cubeRademacherSum_apply, Fin.sum_univ_two, takeWeights_apply]
  have hshift (s : ℝ) : {v | x ≤ s + cubeRademacherSum (dropWeights 2 a) v} =
      {v | x - s ≤ cubeRademacherSum (dropWeights 2 a) v} := by
    ext v; simp only [Set.mem_ofPred_eq]; constructor <;> intro hv <;> linarith
  simp only [heval, hshift, boolSign_false, boolSign_true, mul_one, mul_neg]; ring_nf

/-- Two-variable strict-tail elimination formula. -/
theorem cubeProb_gt_elim_two {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (x : ℝ) :
    cubeProb {ω : Fin n → Bool | x < cubeRademacherSum a ω} =
      (1 / 4) *
        (cubeProb {v | x - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ <
            cubeRademacherSum (dropWeights 2 a) v} +
         cubeProb {v | x - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ <
            cubeRademacherSum (dropWeights 2 a) v} +
         cubeProb {v | x + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ <
            cubeRademacherSum (dropWeights 2 a) v} +
         cubeProb {v | x + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ <
            cubeRademacherSum (dropWeights 2 a) v}) := by
  have h := cubeProb_elim_prefix 2 hn a (Set.Ioi x)
  simp only [Set.mem_Ioi] at h; rw [h, sum_fin2_bool]
  have heval (b₀ b₁ : Bool) :
      cubeRademacherSum (takeWeights 2 hn a) ![b₀, b₁] =
        a ⟨0, by omega⟩ * boolSign b₀ + a ⟨1, by omega⟩ * boolSign b₁ := by
    simp [cubeRademacherSum_apply, Fin.sum_univ_two, takeWeights_apply]
  have hshift (s : ℝ) : {v | x < s + cubeRademacherSum (dropWeights 2 a) v} =
      {v | x - s < cubeRademacherSum (dropWeights 2 a) v} := by
    ext v; simp only [Set.mem_ofPred_eq]; constructor <;> intro hv <;> linarith
  simp only [heval, hshift, boolSign_false, boolSign_true, mul_one, mul_neg]; ring_nf

/-- Two-variable two-sided tail lower bound discarding the largest threshold `1 + a 0 + a 1`. -/
theorem cubeProb_abs_ge_one_elim_two_ge {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) :
    (1 / 4) *
      (cubeProb {v | 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤
          |cubeRademacherSum (dropWeights 2 a) v|} +
       cubeProb {v | 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≤
          |cubeRademacherSum (dropWeights 2 a) v|} +
       cubeProb {v | 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤
          |cubeRademacherSum (dropWeights 2 a) v|}) ≤
      cubeProb {ω : Fin n → Bool | 1 ≤ |cubeRademacherSum a ω|} := by
  have hsym := cubeProb_ge_eq_half_abs_ge a (t := 1) zero_lt_one
  have helim := cubeProb_ge_elim_two hn a 1
  have hp₁ := cubeProb_abs_ge_le_two_mul_ge (dropWeights 2 a)
    (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩)
  have hp₂ := cubeProb_abs_ge_le_two_mul_ge (dropWeights 2 a)
    (1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩)
  have hp₃ := cubeProb_abs_ge_le_two_mul_ge (dropWeights 2 a)
    (1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩)
  have hp₄ := cubeProb_nonneg {v | 1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≤
    cubeRademacherSum (dropWeights 2 a) v}
  linarith

/-- Three-variable closed-tail elimination formula. -/
theorem cubeProb_ge_elim_three {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) (x : ℝ) :
    cubeProb {ω : Fin n → Bool | x ≤ cubeRademacherSum a ω} =
      (1 / 8) *
        (cubeProb {v | x - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
            cubeRademacherSum (dropWeights 3 a) v} +
         cubeProb {v | x - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
            cubeRademacherSum (dropWeights 3 a) v} +
         cubeProb {v | x - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
            cubeRademacherSum (dropWeights 3 a) v} +
         cubeProb {v | x - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
            cubeRademacherSum (dropWeights 3 a) v} +
         cubeProb {v | x + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
            cubeRademacherSum (dropWeights 3 a) v} +
         cubeProb {v | x + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
            cubeRademacherSum (dropWeights 3 a) v} +
         cubeProb {v | x + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
            cubeRademacherSum (dropWeights 3 a) v} +
         cubeProb {v | x + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
            cubeRademacherSum (dropWeights 3 a) v}) := by
  have h := cubeProb_elim_prefix 3 hn a (Set.Ici x)
  simp only [Set.mem_Ici] at h; rw [h, sum_fin3_bool]
  have heval (b₀ b₁ b₂ : Bool) :
      cubeRademacherSum (takeWeights 3 hn a) ![b₀, b₁, b₂] =
        a ⟨0, by omega⟩ * boolSign b₀ + a ⟨1, by omega⟩ * boolSign b₁ +
          a ⟨2, by omega⟩ * boolSign b₂ := by
    simp [cubeRademacherSum_apply, Fin.sum_univ_three, takeWeights_apply, add_assoc]
  have hshift (s : ℝ) : {v | x ≤ s + cubeRademacherSum (dropWeights 3 a) v} =
      {v | x - s ≤ cubeRademacherSum (dropWeights 3 a) v} := by
    ext v; simp only [Set.mem_ofPred_eq]; constructor <;> intro hv <;> linarith
  simp only [heval, hshift, boolSign_false, boolSign_true, mul_one, mul_neg]; ring_nf

/-- Three-variable strict-tail elimination formula. -/
theorem cubeProb_gt_elim_three {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) (x : ℝ) :
    cubeProb {ω : Fin n → Bool | x < cubeRademacherSum a ω} =
      (1 / 8) *
        (cubeProb {v | x - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ <
            cubeRademacherSum (dropWeights 3 a) v} +
         cubeProb {v | x - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ <
            cubeRademacherSum (dropWeights 3 a) v} +
         cubeProb {v | x - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩ <
            cubeRademacherSum (dropWeights 3 a) v} +
         cubeProb {v | x - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ <
            cubeRademacherSum (dropWeights 3 a) v} +
         cubeProb {v | x + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ <
            cubeRademacherSum (dropWeights 3 a) v} +
         cubeProb {v | x + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ <
            cubeRademacherSum (dropWeights 3 a) v} +
         cubeProb {v | x + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩ <
            cubeRademacherSum (dropWeights 3 a) v} +
         cubeProb {v | x + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ <
            cubeRademacherSum (dropWeights 3 a) v}) := by
  have h := cubeProb_elim_prefix 3 hn a (Set.Ioi x)
  simp only [Set.mem_Ioi] at h; rw [h, sum_fin3_bool]
  have heval (b₀ b₁ b₂ : Bool) :
      cubeRademacherSum (takeWeights 3 hn a) ![b₀, b₁, b₂] =
        a ⟨0, by omega⟩ * boolSign b₀ + a ⟨1, by omega⟩ * boolSign b₁ +
          a ⟨2, by omega⟩ * boolSign b₂ := by
    simp [cubeRademacherSum_apply, Fin.sum_univ_three, takeWeights_apply, add_assoc]
  have hshift (s : ℝ) : {v | x < s + cubeRademacherSum (dropWeights 3 a) v} =
      {v | x - s < cubeRademacherSum (dropWeights 3 a) v} := by
    ext v; simp only [Set.mem_ofPred_eq]; constructor <;> intro hv <;> linarith
  simp only [heval, hshift, boolSign_false, boolSign_true, mul_one, mul_neg]; ring_nf

/-- Three-variable two-sided elimination lower bound for `cubeProb {ω | 1 ≤ cubeRademacherSum a ω}`
as `1 / 16` times the sum of all eight residual two-sided tail probabilities. -/
theorem cubeProb_ge_one_elim_three_ge {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) :
    (1 / 16) *
      (cubeProb {v | 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
          |cubeRademacherSum (dropWeights 3 a) v|} +
       cubeProb {v | 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
          |cubeRademacherSum (dropWeights 3 a) v|} +
       cubeProb {v | 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
          |cubeRademacherSum (dropWeights 3 a) v|} +
       cubeProb {v | 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
          |cubeRademacherSum (dropWeights 3 a) v|} +
       cubeProb {v | 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
          |cubeRademacherSum (dropWeights 3 a) v|} +
       cubeProb {v | 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
          |cubeRademacherSum (dropWeights 3 a) v|} +
       cubeProb {v | 1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
          |cubeRademacherSum (dropWeights 3 a) v|} +
       cubeProb {v | 1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
          |cubeRademacherSum (dropWeights 3 a) v|}) ≤
      cubeProb {ω : Fin n → Bool | 1 ≤ cubeRademacherSum a ω} := by
  rw [cubeProb_ge_elim_three hn a 1]
  have h₁ := cubeProb_abs_ge_le_two_mul_ge (dropWeights 3 a)
    (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩)
  have h₂ := cubeProb_abs_ge_le_two_mul_ge (dropWeights 3 a)
    (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩)
  have h₃ := cubeProb_abs_ge_le_two_mul_ge (dropWeights 3 a)
    (1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩)
  have h₄ := cubeProb_abs_ge_le_two_mul_ge (dropWeights 3 a)
    (1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩)
  have h₅ := cubeProb_abs_ge_le_two_mul_ge (dropWeights 3 a)
    (1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩)
  have h₆ := cubeProb_abs_ge_le_two_mul_ge (dropWeights 3 a)
    (1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩)
  have h₇ := cubeProb_abs_ge_le_two_mul_ge (dropWeights 3 a)
    (1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩)
  have h₈ := cubeProb_abs_ge_le_two_mul_ge (dropWeights 3 a)
    (1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩)
  linarith

/-- Exact three-variable two-sided elimination equality when `a 0, a 1, a 2 ≥ 0` and
`a 0 + a 1 + a 2 < 1`. -/
theorem cubeProb_ge_one_elim_three_eq {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ)
    (ha₀ : 0 ≤ a ⟨0, by omega⟩) (ha₁ : 0 ≤ a ⟨1, by omega⟩) (ha₂ : 0 ≤ a ⟨2, by omega⟩)
    (hsum : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ < 1) :
    cubeProb {ω : Fin n → Bool | 1 ≤ cubeRademacherSum a ω} =
      (1 / 16) *
        (cubeProb {v | 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
            |cubeRademacherSum (dropWeights 3 a) v|} +
         cubeProb {v | 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
            |cubeRademacherSum (dropWeights 3 a) v|} +
         cubeProb {v | 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
            |cubeRademacherSum (dropWeights 3 a) v|} +
         cubeProb {v | 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
            |cubeRademacherSum (dropWeights 3 a) v|} +
         cubeProb {v | 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
            |cubeRademacherSum (dropWeights 3 a) v|} +
         cubeProb {v | 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
            |cubeRademacherSum (dropWeights 3 a) v|} +
         cubeProb {v | 1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
            |cubeRademacherSum (dropWeights 3 a) v|} +
         cubeProb {v | 1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤
            |cubeRademacherSum (dropWeights 3 a) v|}) := by
  rw [cubeProb_ge_elim_three hn a 1]
  rw [cubeProb_ge_eq_half_abs_ge (dropWeights 3 a) (by linarith),
    cubeProb_ge_eq_half_abs_ge (dropWeights 3 a) (by linarith),
    cubeProb_ge_eq_half_abs_ge (dropWeights 3 a) (by linarith),
    cubeProb_ge_eq_half_abs_ge (dropWeights 3 a) (by linarith),
    cubeProb_ge_eq_half_abs_ge (dropWeights 3 a) (by linarith),
    cubeProb_ge_eq_half_abs_ge (dropWeights 3 a) (by linarith),
    cubeProb_ge_eq_half_abs_ge (dropWeights 3 a) (by linarith),
    cubeProb_ge_eq_half_abs_ge (dropWeights 3 a) (by linarith)]
  ring

/-- Three-variable elimination reduction: when `a 2 ≤ a 1 ≤ a 0`, `a 0 + a 1 < 1`, and
`1 < a 0 + a 1 + a 2`, bounding the open-interval mass of `|cubeRademacherSum (dropWeights 3 a)|`
on `(a 0 + a 1 + a 2 - 1, 1 - a 0 - a 1 + a 2)` by `1 / 2` plus the two residual tail terms yields
`3 / 32 ≤ cubeProb {ω | 1 ≤ cubeRademacherSum a ω}`. -/
theorem cubeProb_ge_one_of_three_step_interval_le {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ)
    (ha₀₁ : a ⟨1, by omega⟩ ≤ a ⟨0, by omega⟩)
    (ha₁₂ : a ⟨2, by omega⟩ ≤ a ⟨1, by omega⟩)
    (h12 : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ < 1)
    (h123 : 1 < a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩)
    (hIoo :
      cubeProb {v | |cubeRademacherSum (dropWeights 3 a) v| ∈
        Set.Ioo (a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ - 1)
          (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩)} ≤
        1 / 2 +
          cubeProb {v | 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
            |cubeRademacherSum (dropWeights 3 a) v|} +
          cubeProb {v | 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤
            |cubeRademacherSum (dropWeights 3 a) v|}) :
    3 / 32 ≤ cubeProb {ω : Fin n → Bool | 1 ≤ cubeRademacherSum a ω} := by
  let Y := cubeRademacherSum (dropWeights 3 a)
  let L₁ : ℝ := a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ - 1
  let L₂ : ℝ := 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩
  let L₃ : ℝ := 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩
  let L₄ : ℝ := 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩
  have hL₁_pos : 0 < L₁ := by dsimp [L₁]; linarith
  have hL₁₂ : L₁ < L₂ := by dsimp [L₁, L₂]; linarith
  rw [cubeProb_ge_elim_three hn a 1]
  have hterm₁ : cubeProb {v | 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤ Y v} =
      1 - (1 / 2) * cubeProb {v | L₁ < |Y v|} := by
    have hcompl : {v | 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤ Y v} =
        {v | Y v < -L₁}ᶜ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt, L₁]
      constructor <;> intro hv <;> linarith
    rw [hcompl, cubeProb_compl, cubeProb_lt_neg_eq, cubeProb_gt_eq_half_abs_gt _ hL₁_pos.le]
  have hpart : cubeProb {v | L₁ < |Y v|} =
      cubeProb {v | |Y v| ∈ Set.Ioo L₁ L₂} + cubeProb {v | L₂ ≤ |Y v|} := by
    have hunion : {v | L₁ < |Y v|} =
        {v | |Y v| ∈ Set.Ioo L₁ L₂} ∪ {v | L₂ ≤ |Y v|} := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioo]
      constructor
      · intro hv; by_cases h₂ : |Y v| < L₂
        · exact Or.inl ⟨hv, h₂⟩
        · exact Or.inr (not_lt.mp h₂)
      · rintro (⟨hv, _⟩ | hv)
        · exact hv
        · exact lt_of_lt_of_le hL₁₂ hv
    have hdisj : Disjoint {v | |Y v| ∈ Set.Ioo L₁ L₂} {v | L₂ ≤ |Y v|} := by
      rw [Set.disjoint_left]; intro v hv₁ hv₂
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo] at hv₁ hv₂; linarith
    rw [hunion, cubeProb_union_disjoint hdisj]
  have hterm₂ := cubeProb_ge_eq_half_abs_ge (dropWeights 3 a) (lt_trans hL₁_pos hL₁₂)
  have hterm₃ :=
    cubeProb_ge_eq_half_abs_ge (dropWeights 3 a) (show 0 < L₃ by dsimp [L₃]; linarith)
  have hterm₄ :=
    cubeProb_ge_eq_half_abs_ge (dropWeights 3 a) (show 0 < L₄ by dsimp [L₄]; linarith)
  have h5 := cubeProb_nonneg {v | 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤ Y v}
  have h6 := cubeProb_nonneg {v | 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤ Y v}
  have h7 := cubeProb_nonneg {v | 1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤ Y v}
  have h8 := cubeProb_nonneg {v | 1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤ Y v}
  change cubeProb {v | |Y v| ∈ Set.Ioo L₁ L₂} ≤
    1 / 2 + cubeProb {v | L₃ ≤ |Y v|} + cubeProb {v | L₄ ≤ |Y v|} at hIoo
  change 3 / 32 ≤ (1 / 8) *
    (cubeProb {v | 1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤ Y v} +
     cubeProb {v | L₂ ≤ Y v} + cubeProb {v | L₃ ≤ Y v} +
     cubeProb {v | 1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤ Y v} +
     cubeProb {v | L₄ ≤ Y v} +
     cubeProb {v | 1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤ Y v} +
     cubeProb {v | 1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩ ≤ Y v} +
     cubeProb {v | 1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤ Y v})
  rw [hterm₁, hpart, hterm₂, hterm₃, hterm₄]; linarith

end Papers.arxiv_2104_10005
