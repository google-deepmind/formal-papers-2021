module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Black, Philipp Schulze, Benjamin
   Unger, "Decomposition of flow data via gradient-based transport optimization",
   arXiv:2107.03481 (v1), https://arxiv.org/abs/2107.03481. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2107_03481.Defs

import all Papers.arxiv_2107_03481.Defs
import PaperLib.Analysis.Sobolev.Duality.Basic
import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Periodic Sobolev Space, Shift Semigroup, and Path-Derivative Counterexample

Periodic Sobolev spaces `H¹_per(0, L)`, the periodic shift operator `T(p) φ = φ(· - p)` on
`L²(0, L)` via `AddCircle L`, verification of the shift semigroup generator `-∂_x` and of
Assumptions 1, 2, and 6, and the directional-derivative counterexample (`Example 2`) on `(0, 2π)`
from Black–Schulze–Unger (`arXiv:2107.03481v2`). All results use standard Lean axioms.

## Main declarations

- `H1Per`, `isClosed_h1Per`, `completeSpace_h1Per`, `h1Per_surjective_inclusionInDoubleDual`:
  the closed periodic Sobolev subspace `H¹_per(0, L) ⊆ H¹(0, L)`, completeness, and reflexivity.
- `h1PerEmbed`, `injective_h1PerEmbed`, `isCompactOperator_h1PerEmbed`: compact injective
  embedding `H¹_per(0, L) ↪ L²(0, L)`.
- `periodicShiftL`, `periodicShiftL_apply_ae`, `periodicShiftL_preserves_h1Per`: unitary periodic
  shift group on `L²(0, L)` preserving `H¹_per(0, L)`.
- `hasDerivAt_periodicShiftL_h1Per`, `contDiff_periodicShiftL_h1Per`, `periodicShiftOp`,
  `periodicShift_satisfies_assumptions`: semigroup generator `-∂/∂x` and verification of
  Assumptions 1, 2, and 6 and uniform operator-norm boundedness.
- `cosMode`, `sinMode`, `z_fn`, `z_ex`, `a_ex`, `example2_integrand_ae`,
  `example2_integrableOn_iff`, `example2_dirDeriv_integral_eq`,
  `example2_dirDeriv_embedData_integral_eq`, `example2_dirDerivPath_eq`,
  `example2_not_integrableOn`: Example 2 demonstrating that `∂_{p, g} J` need not be finite when
  `p, g` are taken only in `L²(0, T)`.

## Source correspondence

- Compiled source `BlaSU21c.tex` (`arXiv:2107.03481v2`): Remark 1 at L549–555 (uniform
  boundedness), Example 2 (`ex:counterExampleDirectionalDerivative`, L559–571), and Appendix A
  (`sec:shiftedInnerProducts`, Lemma 1, L1080–1132).

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2107_03481

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

section PeriodicSobolev

/-- The periodic Sobolev space `H¹_per(0, L)` of `H¹(0, L)` functions with matching endpoint
traces `u(0) = u(L)`. -/
def H1Per (L : ℝ) (hL : 0 < L) : Submodule ℝ (PathScalarSpace L) where
  carrier := {u | (TauCeti.W1p.intervalTraceL hL u).1 = (TauCeti.W1p.intervalTraceL hL u).2}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, map_add, Prod.fst_add, Prod.snd_add]
    rw [hu, hv]
  smul_mem' c {u} hu := by
    simp only [Set.mem_ofPred_eq, map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [hu]

/-- Unfolded characterization of the carrier of `H1Per L hL`. -/
theorem H1Per_def (L : ℝ) (hL : 0 < L) :
    (H1Per L hL : Set (PathScalarSpace L)) =
      {u | (TauCeti.W1p.intervalTraceL hL u).1 = (TauCeti.W1p.intervalTraceL hL u).2} := by
  rfl

/-- Membership characterization for `H1Per L hL`. -/
@[simp]
theorem mem_h1Per_iff {L : ℝ} (hL : 0 < L) {u : PathScalarSpace L} :
    u ∈ H1Per L hL ↔
      (TauCeti.W1p.intervalTraceL hL u).1 = (TauCeti.W1p.intervalTraceL hL u).2 := by
  rfl

/-- `H1Per L hL` is a closed subspace of `H¹(0, L)`. -/
theorem isClosed_h1Per (L : ℝ) (hL : 0 < L) :
    IsClosed (H1Per L hL : Set (PathScalarSpace L)) := by
  rw [H1Per_def]
  exact isClosed_eq
    (continuous_fst.comp (TauCeti.W1p.intervalTraceL hL).continuous)
    (continuous_snd.comp (TauCeti.W1p.intervalTraceL hL).continuous)

/-- `H1Per L hL` is complete. -/
theorem completeSpace_h1Per (L : ℝ) (hL : 0 < L) : CompleteSpace (H1Per L hL) :=
  (isClosed_h1Per L hL).completeSpace_coe

/-- `H1Per L hL` is reflexive (surjective canonical bidual map). -/
theorem h1Per_surjective_inclusionInDoubleDual (L : ℝ) (hL : 0 < L) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (H1Per L hL)) :=
  Submodule.surjective_inclusionInDoubleDual (H1Per L hL) (isClosed_h1Per L hL)
    (TauCeti.W1p.surjective_inclusionInDoubleDual (by norm_num : (1 : ℝ≥0∞) < 2)
      (by simp : (2 : ℝ≥0∞) ≠ ∞))

/-- Canonical bounded linear embedding `ι : H¹_per(0, L) →L[ℝ] L²(0, L)`. -/
noncomputable def h1PerEmbed (L : ℝ) (hL : 0 < L) :
    H1Per L hL →L[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo 0 L)) :=
  (TauCeti.W1p.valueL (mu := volume) (Omega := ⟨Set.Ioo 0 L, isOpen_Ioo⟩) (p := 2)).comp
    (H1Per L hL).subtypeL

/-- Unfolded definition of `h1PerEmbed`. -/
theorem h1PerEmbed_def (L : ℝ) (hL : 0 < L) :
    h1PerEmbed L hL =
      (TauCeti.W1p.valueL (mu := volume) (Omega := ⟨Set.Ioo 0 L, isOpen_Ioo⟩) (p := 2)).comp
        (H1Per L hL).subtypeL := by
  rfl

/-- Application formula for `h1PerEmbed`. -/
@[simp]
theorem h1PerEmbed_apply (L : ℝ) (hL : 0 < L) (φ : H1Per L hL) :
    h1PerEmbed L hL φ = TauCeti.W1p.value (φ : PathScalarSpace L) := by
  rw [h1PerEmbed_def, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    TauCeti.W1p.valueL_apply]

/-- `h1PerEmbed L hL` is injective. -/
theorem injective_h1PerEmbed (L : ℝ) (hL : 0 < L) :
    Function.Injective (h1PerEmbed L hL) := by
  intro φ ψ h
  apply Subtype.ext
  exact TauCeti.W1p.ext_value (by simpa [h1PerEmbed_apply] using h)

/-- Rellich–Kondrachov compactness of `h1PerEmbed : H¹_per(0, L) →L[ℝ] L²(0, L)`. -/
theorem isCompactOperator_h1PerEmbed (L : ℝ) (hL : 0 < L) :
    IsCompactOperator (h1PerEmbed L hL) :=
  (TauCeti.W1p.isCompactOperator_valueL_interval (p := 2) (by simp) hL).comp_clm
    (H1Per L hL).subtypeL

end PeriodicSobolev

section PeriodicShift

private lemma restrict_Ioo_eq_restrict_Ioc_add (L : ℝ) :
    volume.restrict (Set.Ioo 0 L) = volume.restrict (Set.Ioc 0 (0 + L)) := by
  rw [zero_add, MeasureTheory.restrict_Ioo_eq_restrict_Ioc]

private lemma measurePreserving_toAddCircle (L : ℝ) (hL : 0 < L) :
    let : Fact (0 < L) := ⟨hL⟩
    MeasurePreserving ((↑) : ℝ → AddCircle L)
      (volume.restrict (Set.Ioo 0 L)) (volume : Measure (AddCircle L)) := by
  have : Fact (0 < L) := ⟨hL⟩
  rw [restrict_Ioo_eq_restrict_Ioc_add]
  exact AddCircle.measurePreserving_mk L 0

private lemma measurePreserving_fromAddCircleIoc (L : ℝ) (hL : 0 < L) :
    let : Fact (0 < L) := ⟨hL⟩
    MeasurePreserving (fun z : AddCircle L ↦ (AddCircle.equivIoc L 0 z : ℝ))
      (volume : Measure (AddCircle L)) (volume.restrict (Set.Ioo 0 L)) := by
  have : Fact (0 < L) := ⟨hL⟩
  rw [restrict_Ioo_eq_restrict_Ioc_add]
  exact (measurePreserving_subtype_coe measurableSet_Ioc).comp
    (AddCircle.measurePreserving_equivIoc L)

private lemma ae_ne_zero_addCircle (L : ℝ) (hL : 0 < L) :
    let : Fact (0 < L) := ⟨hL⟩
    ∀ᵐ z : AddCircle L ∂volume, z ≠ 0 := by
  have : Fact (0 < L) := ⟨hL⟩
  rw [ae_iff]
  have hset : {z : AddCircle L | ¬ z ≠ 0} = {(0 : AddCircle L)} := by
    ext z
    simp
  rw [hset, ← Metric.closedBall_zero, AddCircle.volume_closedBall]
  simp [hL.le]

private lemma fromAddCircleIco_ae_eq_Ioc (L : ℝ) (hL : 0 < L) :
    let : Fact (0 < L) := ⟨hL⟩
    (fun z : AddCircle L ↦ (AddCircle.equivIco L 0 z : ℝ)) =ᵐ[volume]
      fun z : AddCircle L ↦ (AddCircle.equivIoc L 0 z : ℝ) := by
  have : Fact (0 < L) := ⟨hL⟩
  filter_upwards [ae_ne_zero_addCircle L hL] with z hz
  exact (AddCircle.liftIoc_eq_liftIco_of_ne (f := id) hz).symm

private lemma measurePreserving_fromAddCircleIco (L : ℝ) (hL : 0 < L) :
    let : Fact (0 < L) := ⟨hL⟩
    MeasurePreserving (fun z : AddCircle L ↦ (AddCircle.equivIco L 0 z : ℝ))
      (volume : Measure (AddCircle L)) (volume.restrict (Set.Ioo 0 L)) := by
  have : Fact (0 < L) := ⟨hL⟩
  have hm : Measurable (fun z : AddCircle L ↦ (AddCircle.equivIco L 0 z : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco L 0).measurable
  refine ⟨hm, ?_⟩
  rw [Measure.map_congr (fromAddCircleIco_ae_eq_Ioc L hL)]
  exact (measurePreserving_fromAddCircleIoc L hL).map_eq

private noncomputable def intervalCircleEquiv (L : ℝ) (hL : 0 < L) :
    let : Fact (0 < L) := ⟨hL⟩
    Lp ℝ 2 (volume : Measure (AddCircle L)) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioo 0 L)) :=
  let : Fact (0 < L) := ⟨hL⟩
  Lp.compMeasurePreservingₗᵢEquiv ℝ
    (measurePreserving_toAddCircle L hL)
    (measurePreserving_fromAddCircleIco L hL)
    (Filter.EventuallyEq.of_eq (funext fun _ ↦ AddCircle.coe_equivIco))

/-- Periodic shift operator `T(p) φ = φ(· - p)` on `L²(0, L)` as a linear isometric
equivalence, constructed via `AddCircle L` and `MeasureTheory.Measure.translateLp`. -/
noncomputable def periodicShiftL (L : ℝ) (hL : 0 < L) (p : ℝ) :
    Lp ℝ 2 (volume.restrict (Set.Ioo 0 L)) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioo 0 L)) :=
  let : Fact (0 < L) := ⟨hL⟩
  (intervalCircleEquiv L hL).symm.trans
    ((Measure.translateLp (volume : Measure (AddCircle L)) 2 (-(p : AddCircle L))).trans
      (intervalCircleEquiv L hL))

/-- `periodicShiftL` preserves the `L²(0, L)` norm. -/
theorem norm_periodicShiftL (L : ℝ) (hL : 0 < L) (p : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo 0 L))) :
    ‖periodicShiftL L hL p f‖ = ‖f‖ :=
  (periodicShiftL L hL p).norm_map f

/-- `periodicShiftL` preserves the `L²(0, L)` inner product. -/
theorem inner_periodicShiftL (L : ℝ) (hL : 0 < L) (p : ℝ)
    (f g : Lp ℝ 2 (volume.restrict (Set.Ioo 0 L))) :
    ⟪periodicShiftL L hL p f, periodicShiftL L hL p g⟫_ℝ = ⟪f, g⟫_ℝ :=
  (periodicShiftL L hL p).inner_map_map f g

/-- Shifting by `0` is the identity on `L²(0, L)`. -/
@[simp]
theorem periodicShiftL_zero (L : ℝ) (hL : 0 < L)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo 0 L))) :
    periodicShiftL L hL 0 f = f := by
  have : Fact (0 < L) := ⟨hL⟩
  simp [periodicShiftL]

/-- Semigroup / group law `T(p + q) = T(p) ∘ T(q)` on `L²(0, L)`. -/
theorem periodicShiftL_add (L : ℝ) (hL : 0 < L) (p q : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo 0 L))) :
    periodicShiftL L hL (p + q) f =
      periodicShiftL L hL p (periodicShiftL L hL q f) := by
  have : Fact (0 < L) := ⟨hL⟩
  have hcoe : -((p + q : ℝ) : AddCircle L) = -(p : AddCircle L) + -(q : AddCircle L) := by
    rw [AddCircle.coe_add]
    abel
  simp only [periodicShiftL, LinearIsometryEquiv.trans_apply, hcoe, Measure.translateLp_add,
    LinearIsometryEquiv.symm_apply_apply]

/-- The inverse of `periodicShiftL L hL p` is `periodicShiftL L hL (-p)`. -/
@[simp]
theorem periodicShiftL_symm (L : ℝ) (hL : 0 < L) (p : ℝ) :
    (periodicShiftL L hL p).symm = periodicShiftL L hL (-p) := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  rw [LinearIsometryEquiv.symm_apply_eq, ← periodicShiftL_add, add_neg_cancel,
    periodicShiftL_zero]

/-- Inner product identity `⟪T(p) f, T(q) g⟫ = ⟪T(p - q) f, g⟫` on `L²(0, L)`. -/
theorem inner_periodicShiftL_periodicShiftL (L : ℝ) (hL : 0 < L) (p q : ℝ)
    (f g : Lp ℝ 2 (volume.restrict (Set.Ioo 0 L))) :
    ⟪periodicShiftL L hL p f, periodicShiftL L hL q g⟫_ℝ =
      ⟪periodicShiftL L hL (p - q) f, g⟫_ℝ := by
  have hp : p = q + (p - q) := by ring
  conv_lhs => rw [hp, periodicShiftL_add]
  exact inner_periodicShiftL L hL q (periodicShiftL L hL (p - q) f) g

/-- Strong continuity of `p ↦ periodicShiftL L hL p f` from `ℝ` to `L²(0, L)`. -/
theorem continuous_periodicShiftL (L : ℝ) (hL : 0 < L)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo 0 L))) :
    Continuous (fun p : ℝ ↦ periodicShiftL L hL p f) := by
  have : Fact (0 < L) := ⟨hL⟩
  have htr : Continuous (fun z : AddCircle L ↦
      Measure.translateLp (volume : Measure (AddCircle L)) 2 z
        ((intervalCircleEquiv L hL).symm f)) :=
    Measure.continuous_translateLp ENNReal.ofNat_ne_top ((intervalCircleEquiv L hL).symm f)
  have hshift : Continuous (fun p : ℝ ↦ -((p : ℝ) : AddCircle L)) :=
    continuous_neg.comp (AddCircle.continuous_mk' L)
  exact (intervalCircleEquiv L hL).continuous.comp (htr.comp hshift)

private lemma equivIco_sub_coe (L : ℝ) (hL : 0 < L) (x p : ℝ) :
    let : Fact (0 < L) := ⟨hL⟩
    (AddCircle.equivIco L 0 (((x : AddCircle L) + -(p : AddCircle L))) : ℝ) =
      Int.fract ((x - p) / L) * L := by
  have : Fact (0 < L) := ⟨hL⟩
  have hsub : (x : AddCircle L) + -(p : AddCircle L) = ((x - p : ℝ) : AddCircle L) := by
    rw [← sub_eq_add_neg, AddCircle.coe_sub]
  rw [hsub]
  dsimp only [AddCircle.equivIco]
  rw [QuotientAddGroup.equivIcoMod_coe]
  exact toIcoMod_eq_fract_mul hL (x - p)

private lemma measurePreserving_fractShift (L : ℝ) (hL : 0 < L) (p : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ Int.fract ((x - p) / L) * L)
      (volume.restrict (Set.Ioo 0 L)) (volume.restrict (Set.Ioo 0 L)) := by
  have : Fact (0 < L) := ⟨hL⟩
  have hcomp : (fun x : ℝ ↦ Int.fract ((x - p) / L) * L) =
      (fun z : AddCircle L ↦ (AddCircle.equivIco L 0 z : ℝ)) ∘
        (fun z : AddCircle L ↦ z + -(p : AddCircle L)) ∘
        ((↑) : ℝ → AddCircle L) := by
    ext x
    exact (equivIco_sub_coe L hL x p).symm
  rw [hcomp]
  exact ((measurePreserving_fromAddCircleIco L hL).comp
    (measurePreserving_add_right (volume : Measure (AddCircle L)) (-(p : AddCircle L)))).comp
    (measurePreserving_toAddCircle L hL)

/-- Pointwise almost-everywhere formula for `periodicShiftL` on `(0, L)`. -/
theorem periodicShiftL_apply_ae (L : ℝ) (hL : 0 < L) (p : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo 0 L))) :
    (periodicShiftL L hL p f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 L)]
      fun x ↦ f (Int.fract ((x - p) / L) * L) := by
  have : Fact (0 < L) := ⟨hL⟩
  let g := (intervalCircleEquiv L hL).symm f
  let h := Measure.translateLp (volume : Measure (AddCircle L)) 2 (-(p : AddCircle L)) g
  have h1 : (intervalCircleEquiv L hL h : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 L)]
      fun x ↦ h (x : AddCircle L) :=
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ
      (measurePreserving_toAddCircle L hL)
      (measurePreserving_fromAddCircleIco L hL) _ h
  have h2 : (h : AddCircle L → ℝ) =ᵐ[volume]
      fun z ↦ g (z + -(p : AddCircle L)) :=
    Measure.coeFn_translateLp (-(p : AddCircle L)) g
  have h3 : (g : AddCircle L → ℝ) =ᵐ[volume]
      fun z ↦ f (AddCircle.equivIco L 0 z : ℝ) :=
    Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℝ
      (measurePreserving_toAddCircle L hL)
      (measurePreserving_fromAddCircleIco L hL) _ f
  have h2' := (measurePreserving_toAddCircle L hL).quasiMeasurePreserving.ae_eq_comp h2
  have h3' := ((measurePreserving_add_right (volume : Measure (AddCircle L))
    (-(p : AddCircle L))).comp
      (measurePreserving_toAddCircle L hL)).quasiMeasurePreserving.ae_eq_comp h3
  filter_upwards [h1, h2', h3'] with x hx1 hx2 hx3
  change (intervalCircleEquiv L hL h) x = _
  rw [hx1]
  have hx2' : h (x : AddCircle L) = g ((x : AddCircle L) + -(p : AddCircle L)) := hx2
  have hx3' : g ((x : AddCircle L) + -(p : AddCircle L)) =
      f (AddCircle.equivIco L 0 ((x : AddCircle L) + -(p : AddCircle L)) : ℝ) := hx3
  rw [hx2', hx3', equivIco_sub_coe L hL x p]

private noncomputable def periodicRep {L : ℝ} (hL : 0 < L) (φ : H1Per L hL) (x : ℝ) : ℝ :=
  TauCeti.W1p.intervalRepresentativeL hL (φ : PathScalarSpace L)
    ⟨Int.fract (x / L) * L, mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico L x hL)⟩

private lemma periodicRep_periodic {L : ℝ} (hL : 0 < L) (φ : H1Per L hL) :
    Function.Periodic (periodicRep hL φ) L := by
  intro x
  simp only [periodicRep, add_div, div_self hL.ne', Int.fract_add_one]

private lemma periodicRep_eq_on_Icc {L : ℝ} (hL : 0 < L) (φ : H1Per L hL)
    {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    periodicRep hL φ x =
      TauCeti.W1p.intervalRepresentativeL hL (φ : PathScalarSpace L) ⟨x, hx⟩ := by
  rcases eq_or_lt_of_le hx.2 with hxL | hx_lt
  · have hsub : (⟨x, hx⟩ : Set.Icc 0 L) = ⟨L, right_mem_Icc.2 hL.le⟩ := Subtype.ext hxL
    rw [hsub, hxL]
    have hper : periodicRep hL φ L = periodicRep hL φ 0 := by
      simpa using periodicRep_periodic hL φ 0
    rw [hper]
    simp only [periodicRep, zero_div, Int.fract_zero, zero_mul]
    simpa [TauCeti.W1p.intervalTraceL_apply] using (mem_h1Per_iff hL).mp φ.2
  · have hfr : Int.fract (x / L) * L = x := by
      rw [Int.fract_eq_self.mpr ⟨div_nonneg hx.1 hL.le, (div_lt_one hL).mpr hx_lt⟩,
        div_mul_cancel₀ _ hL.ne']
    simp only [periodicRep, hfr]

private noncomputable def periodicGradRep {L : ℝ} (hL : 0 < L) (φ : H1Per L hL) (x : ℝ) : ℝ :=
  let g₀ := (Lp.aestronglyMeasurable
    (TauCeti.W1p.gradient (φ : PathScalarSpace L))).mk
      (TauCeti.W1p.gradient (φ : PathScalarSpace L))
  g₀ (Int.fract (x / L) * L)

private lemma measurable_periodicGradRep {L : ℝ} (hL : 0 < L) (φ : H1Per L hL) :
    Measurable (periodicGradRep hL φ) := by
  have hg₀ : Measurable ((Lp.aestronglyMeasurable
      (TauCeti.W1p.gradient (φ : PathScalarSpace L))).mk
        (TauCeti.W1p.gradient (φ : PathScalarSpace L))) :=
    (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable
  have hfr : Measurable (fun x : ℝ ↦ Int.fract (x / L) * L) :=
    (Measurable.comp measurable_fract (measurable_id.div_const L)).mul_const L
  exact hg₀.comp hfr

private lemma periodicGradRep_periodic {L : ℝ} (hL : 0 < L) (φ : H1Per L hL) :
    Function.Periodic (periodicGradRep hL φ) L := by
  intro x
  simp only [periodicGradRep, add_div, div_self hL.ne', Int.fract_add_one]

private lemma periodicGradRep_ae_eq_Ioo {L : ℝ} (hL : 0 < L) (φ : H1Per L hL) :
    periodicGradRep hL φ =ᵐ[volume.restrict (Set.Ioo 0 L)]
      TauCeti.W1p.gradient (φ : PathScalarSpace L) := by
  have hae : (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (φ : PathScalarSpace L))).mk
      (TauCeti.W1p.gradient (φ : PathScalarSpace L)) =ᵐ[volume.restrict (Set.Ioo 0 L)]
        TauCeti.W1p.gradient (φ : PathScalarSpace L) := by
    simpa only [TopologicalSpace.Opens.coe_mk] using (Lp.aestronglyMeasurable _).ae_eq_mk.symm
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  have hfr : Int.fract (x / L) * L = x := by
    rw [Int.fract_eq_self.mpr ⟨div_nonneg hxIoo.1.le hL.le, (div_lt_one hL).mpr hxIoo.2⟩,
      div_mul_cancel₀ _ hL.ne']
  simpa [periodicGradRep, hfr] using hx

private lemma periodicGradRep_shift_ae_eq {L : ℝ} (hL : 0 < L) (φ : H1Per L hL) (q : ℝ) :
    (fun x ↦ periodicGradRep hL φ (x - q)) =ᵐ[volume.restrict (Set.Ioo 0 L)]
      periodicShiftL L hL q (TauCeti.W1p.gradient (φ : PathScalarSpace L)) := by
  have hae : (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (φ : PathScalarSpace L))).mk
      (TauCeti.W1p.gradient (φ : PathScalarSpace L)) =ᵐ[volume.restrict (Set.Ioo 0 L)]
        TauCeti.W1p.gradient (φ : PathScalarSpace L) := by
    simpa only [TopologicalSpace.Opens.coe_mk] using (Lp.aestronglyMeasurable _).ae_eq_mk.symm
  have hcomp := (measurePreserving_fractShift L hL q).quasiMeasurePreserving.ae_eq_comp hae
  filter_upwards [hcomp,
    periodicShiftL_apply_ae L hL q (TauCeti.W1p.gradient (φ : PathScalarSpace L))]
    with x hx1 hx2
  rw [hx2]
  simpa [periodicGradRep] using hx1

private lemma periodicRep_shift_ae_eq {L : ℝ} (hL : 0 < L) (φ : H1Per L hL) (q : ℝ) :
    (fun x ↦ periodicRep hL φ (x - q)) =ᵐ[volume.restrict (Set.Ioo 0 L)]
      periodicShiftL L hL q (h1PerEmbed L hL φ) := by
  have hae : (fun x ↦ TauCeti.W1p.intervalRepresentativeL hL (φ : PathScalarSpace L)
      (Set.projIcc 0 L hL.le x)) =ᵐ[volume.restrict (Set.Ioo 0 L)]
        h1PerEmbed L hL φ := by
    rw [h1PerEmbed_apply]
    exact (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL (φ : PathScalarSpace L)).symm
  have hcomp := (measurePreserving_fractShift L hL q).quasiMeasurePreserving.ae_eq_comp hae
  filter_upwards [hcomp,
    periodicShiftL_apply_ae L hL q (h1PerEmbed L hL φ)] with x hx1 hx2
  rw [hx2]
  have hmem := Int.fract_div_mul_self_mem_Ico L (x - q) hL
  have hproj : Set.projIcc 0 L hL.le (Int.fract ((x - q) / L) * L) =
      ⟨Int.fract ((x - q) / L) * L, mem_Icc_of_Ico hmem⟩ :=
    Set.projIcc_of_mem hL.le (mem_Icc_of_Ico hmem)
  have hx1' : TauCeti.W1p.intervalRepresentativeL hL (φ : PathScalarSpace L)
      (Set.projIcc 0 L hL.le (Int.fract ((x - q) / L) * L)) =
        (h1PerEmbed L hL φ) (Int.fract ((x - q) / L) * L) := hx1
  simpa [periodicRep, hproj] using hx1'

private lemma intervalIntegrable_periodicGradRep {L : ℝ} (hL : 0 < L) (φ : H1Per L hL)
    (a b : ℝ) :
    IntervalIntegrable (periodicGradRep hL φ) volume a b := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 L)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 L
  have hint0 : IntegrableOn (periodicGradRep hL φ) (Set.Ioo 0 L) volume := by
    have hg_mem : MemLp (TauCeti.W1p.gradient (φ : PathScalarSpace L)) 2
        (volume.restrict (Set.Ioo 0 L)) := by
      simpa only [TopologicalSpace.Opens.coe_mk] using
        Lp.memLp (TauCeti.W1p.gradient (φ : PathScalarSpace L))
    have hg_int : IntegrableOn (TauCeti.W1p.gradient (φ : PathScalarSpace L))
        (Set.Ioo 0 L) volume :=
      hg_mem.integrable (by norm_num)
    exact hg_int.congr_fun_ae (periodicGradRep_ae_eq_Ioo hL φ).symm
  have hint0L : IntervalIntegrable (periodicGradRep hL φ) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr hint0
  exact (periodicGradRep_periodic hL φ).intervalIntegrable₀ hL.ne' hint0L a b

private lemma intervalIntegrable_periodicGradRep_sq {L : ℝ} (hL : 0 < L) (φ : H1Per L hL)
    (a b : ℝ) :
    IntervalIntegrable (fun x ↦ periodicGradRep hL φ x ^ 2) volume a b := by
  have hint0 : IntegrableOn (fun x ↦ periodicGradRep hL φ x ^ 2) (Set.Ioo 0 L) volume := by
    have hsq : IntegrableOn (fun x ↦ (TauCeti.W1p.gradient (φ : PathScalarSpace L) x) ^ 2)
        (Set.Ioo 0 L) volume := by
      simpa only [IntegrableOn, TopologicalSpace.Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
        (Lp.memLp (TauCeti.W1p.gradient (φ : PathScalarSpace L))).integrable_sq
    refine hsq.congr_fun_ae ?_
    filter_upwards [periodicGradRep_ae_eq_Ioo hL φ] with x hx
    rw [hx]
  have hint0L : IntervalIntegrable (fun x ↦ periodicGradRep hL φ x ^ 2) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr hint0
  exact ((periodicGradRep_periodic hL φ).comp (fun y ↦ y ^ 2)).intervalIntegrable₀
    hL.ne' hint0L a b

private lemma integral_periodicGradRep_period {L : ℝ} (hL : 0 < L) (φ : H1Per L hL) :
    ∫ s in (0 : ℝ)..L, periodicGradRep hL φ s = 0 := by
  have hcongr : ∫ s in (0 : ℝ)..L, periodicGradRep hL φ s =
      ∫ s in (0 : ℝ)..L, TauCeti.W1p.gradient (φ : PathScalarSpace L) s := by
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (periodicGradRep_ae_eq_Ioo hL φ)
  rw [hcongr, TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hL
    (φ : PathScalarSpace L) ⟨0, left_mem_Icc.2 hL.le⟩ ⟨L, right_mem_Icc.2 hL.le⟩]
  have htr := (mem_h1Per_iff hL).mp φ.2
  rw [TauCeti.W1p.intervalTraceL_apply] at htr
  dsimp only at htr
  linarith

private lemma periodicRep_sub_eq_intervalIntegral {L : ℝ} (hL : 0 < L) (φ : H1Per L hL)
    (a b : ℝ) :
    periodicRep hL φ b - periodicRep hL φ a = ∫ s in a..b, periodicGradRep hL φ s := by
  have h0 : ∀ t : ℝ, periodicRep hL φ t - periodicRep hL φ 0 =
      ∫ s in (0 : ℝ)..t, periodicGradRep hL φ s := by
    intro t
    let ε := Int.fract (t / L) * L
    have hε_ico : ε ∈ Set.Ico 0 L := Int.fract_div_mul_self_mem_Ico L t hL
    have hε_icc : ε ∈ Set.Icc 0 L := mem_Icc_of_Ico hε_ico
    have hsplit : ∫ s in (0 : ℝ)..t, periodicGradRep hL φ s =
        (∫ s in (0 : ℝ)..ε, periodicGradRep hL φ s) +
          ∫ s in ε..(ε + ⌊t / L⌋ • L), periodicGradRep hL φ s := by
      conv_lhs => rw [← Int.fract_div_mul_self_add_zsmul_eq L t hL.ne']
      exact (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_periodicGradRep hL φ 0 ε)
        (intervalIntegrable_periodicGradRep hL φ ε (ε + ⌊t / L⌋ • L))).symm
    have hper_part : ∫ s in ε..(ε + ⌊t / L⌋ • L), periodicGradRep hL φ s = 0 := by
      rw [(periodicGradRep_periodic hL φ).intervalIntegral_add_zsmul_eq ⌊t / L⌋ ε
        (intervalIntegrable_periodicGradRep hL φ),
        (periodicGradRep_periodic hL φ).intervalIntegral_add_eq ε 0, zero_add,
        integral_periodicGradRep_period hL φ, smul_zero]
    have h0ε : ∫ s in (0 : ℝ)..ε, periodicGradRep hL φ s =
        ∫ s in (0 : ℝ)..ε, TauCeti.W1p.gradient (φ : PathScalarSpace L) s := by
      rw [intervalIntegral.integral_of_le hε_icc.1, intervalIntegral.integral_of_le hε_icc.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
        (Set.Ioo_subset_Ioo le_rfl hε_icc.2) (periodicGradRep_ae_eq_Ioo hL φ))
    rw [hsplit, hper_part, add_zero, h0ε,
      TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hL (φ : PathScalarSpace L)
        ⟨0, left_mem_Icc.2 hL.le⟩ ⟨ε, hε_icc⟩]
    have hrep0 : periodicRep hL φ 0 =
        TauCeti.W1p.intervalRepresentativeL hL (φ : PathScalarSpace L)
          ⟨0, left_mem_Icc.2 hL.le⟩ :=
      periodicRep_eq_on_Icc hL φ (left_mem_Icc.2 hL.le)
    have hrept : periodicRep hL φ t =
        TauCeti.W1p.intervalRepresentativeL hL (φ : PathScalarSpace L) ⟨ε, hε_icc⟩ := rfl
    rw [hrep0, hrept]
  rw [← intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_periodicGradRep hL φ 0 b)
    (intervalIntegrable_periodicGradRep hL φ 0 a), ← h0 b, ← h0 a]
  ring

private lemma continuous_periodicRep {L : ℝ} (hL : 0 < L) (φ : H1Per L hL) :
    Continuous (periodicRep hL φ) := by
  have heq : periodicRep hL φ = fun t ↦ periodicRep hL φ 0 +
      ∫ s in (0 : ℝ)..t, periodicGradRep hL φ s := by
    ext t
    linarith [periodicRep_sub_eq_intervalIntegral hL φ 0 t]
  rw [heq]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (intervalIntegrable_periodicGradRep hL φ) 0)

/-- `periodicShiftL L hL p` leaves `h1PerEmbed (H1Per L hL)` invariant. -/
theorem periodicShiftL_preserves_h1Per (L : ℝ) (hL : 0 < L) (φ : H1Per L hL) (p : ℝ) :
    periodicShiftL L hL p (h1PerEmbed L hL φ) ∈ Set.range (h1PerEmbed L hL) := by
  let w : ℝ → ℝ := fun x ↦ periodicRep hL φ (x - p)
  let g : ℝ → ℝ := fun x ↦ periodicGradRep hL φ (x - p)
  have hg_int : IntegrableOn g (Set.Ioo 0 L) volume := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mp ?_
    simpa [g] using (intervalIntegrable_periodicGradRep hL φ (0 - p) (L - p)).comp_sub_right p
  have h0x : ∀ x : ℝ, w x = w 0 + ∫ s in (0 : ℝ)..x, g s := by
    intro x
    have hsub := periodicRep_sub_eq_intervalIntegral hL φ (0 - p) (x - p)
    have hcomp : ∫ s in (0 : ℝ)..x, g s =
        ∫ u in (0 - p)..(x - p), periodicGradRep hL φ u := by
      simp [g]
    rw [hcomp, ← hsub]
    simp [w]
  have hw_weak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ w g 1 := by
    have hweak_prim := TauCeti.hasWeakLineDerivOn_intervalIntegral_left (a := 0) (b := L)
      (u' := g) hg_int
    have hconst := TauCeti.hasWeakLineDerivOn_const (μ := volume)
      (Ω := ⟨Set.Ioo 0 L, isOpen_Ioo⟩) (v := 1) (w 0)
    have hsum := (hconst.add hweak_prim).congr_ae
      (Filter.EventuallyEq.of_eq (funext fun x ↦ (h0x x).symm))
    exact hsum.congr_ae_deriv (Filter.EventuallyEq.of_eq (zero_add g))
  have hval_mem : MemLp w 2 (volume.restrict (Set.Ioo 0 L)) :=
    (Lp.memLp (periodicShiftL L hL p (h1PerEmbed L hL φ))).ae_eq
      (periodicRep_shift_ae_eq hL φ p).symm
  have hgrad_mem : MemLp g 2 (volume.restrict (Set.Ioo 0 L)) :=
    (Lp.memLp (periodicShiftL L hL p (TauCeti.W1p.gradient (φ : PathScalarSpace L)))).ae_eq
      (periodicGradRep_shift_ae_eq hL φ p).symm
  have hw_fderiv : TauCeti.HasWeakFDerivOn volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ w
      (fun x ↦ InnerProductSpace.toDual ℝ ℝ (g x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hline : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ w (v • g) v := by
      simpa only [smul_eq_mul, mul_one] using hw_weak.smul_direction v
    refine hline.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [InnerProductSpace.toDual_apply_apply, RCLike.inner_apply, smul_eq_mul]
  have hD_mem : MemLp (fun x ↦ InnerProductSpace.toDual ℝ ℝ (g x)) 2
      (volume.restrict (Set.Ioo 0 L)) :=
    hgrad_mem.of_le ((InnerProductSpace.toDual ℝ ℝ).continuous.comp_aestronglyMeasurable
      hgrad_mem.aestronglyMeasurable) (Filter.Eventually.of_forall fun _ ↦ by simp)
  obtain ⟨u, hu_val, _⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hval_mem hD_mem hw_fderiv
  let wMap : C(Set.Icc 0 L, ℝ) :=
    ⟨fun t : Set.Icc 0 L ↦ w t.1,
      (continuous_periodicRep hL φ).comp (continuous_subtype_val.sub continuous_const)⟩
  have hu_rep : TauCeti.W1p.intervalRepresentativeL hL u = wMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hL u wMap).mpr
    filter_upwards [hu_val, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
    rw [ht, Set.projIcc_of_mem hL.le (Set.Ioo_subset_Icc_self htIoo)]
    rfl
  have hu_mem : u ∈ H1Per L hL := by
    rw [mem_h1Per_iff, TauCeti.W1p.intervalTraceL_apply, hu_rep]
    dsimp only [wMap]
    change periodicRep hL φ (0 - p) = periodicRep hL φ (L - p)
    have hLsub : L - p = (0 - p) + L := by ring
    rw [hLsub, periodicRep_periodic hL φ]
  refine ⟨⟨u, hu_mem⟩, ?_⟩
  apply Lp.ext
  rw [h1PerEmbed_apply]
  exact hu_val.trans (periodicRep_shift_ae_eq hL φ p)

private lemma intervalIntegrable_periodicGradRep_sub_mul {L : ℝ} (hL : 0 < L) (φ : H1Per L hL)
    (x h : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ periodicGradRep hL φ (x - t * h)) volume 0 1 := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have h1 : IntervalIntegrable (fun y : ℝ ↦ periodicGradRep hL φ (x - y)) volume 0 h := by
    simpa using ((intervalIntegrable_periodicGradRep hL φ (x - h) x).comp_sub_left x).symm
  simpa [hh] using h1.comp_mul_right (c := h)

private lemma intervalIntegrable_periodicGradRep_sq_sub_mul {L : ℝ} (hL : 0 < L)
    (φ : H1Per L hL) (x h : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦
      (periodicGradRep hL φ (x - t * h) - periodicGradRep hL φ x) ^ 2) volume 0 1 := by
  have hsq1 : IntervalIntegrable (fun t : ℝ ↦ periodicGradRep hL φ (x - t * h) ^ 2)
      volume 0 1 := by
    rcases eq_or_ne h 0 with rfl | hh
    · simp
    have h1 : IntervalIntegrable (fun y : ℝ ↦ periodicGradRep hL φ (x - y) ^ 2) volume 0 h := by
      simpa using ((intervalIntegrable_periodicGradRep_sq hL φ (x - h) x).comp_sub_left x).symm
    simpa [hh] using h1.comp_mul_right (c := h)
  have hsq2 : IntervalIntegrable (fun _ : ℝ ↦ periodicGradRep hL φ x ^ 2) volume 0 1 :=
    intervalIntegrable_const
  have hbound : IntervalIntegrable
      (fun t : ℝ ↦ 2 * (periodicGradRep hL φ (x - t * h) ^ 2 + periodicGradRep hL φ x ^ 2))
      volume 0 1 :=
    (hsq1.add hsq2).const_mul 2
  have hm : AEStronglyMeasurable
      (fun t : ℝ ↦ (periodicGradRep hL φ (x - t * h) - periodicGradRep hL φ x) ^ 2)
      (volume.restrict (Set.uIoc 0 1)) := by
    have hm0 : Measurable (fun t : ℝ ↦
        (periodicGradRep hL φ (x - t * h) - periodicGradRep hL φ x) ^ 2) :=
      (((measurable_periodicGradRep hL φ).comp
        (measurable_const.sub (measurable_id.mul_const h))).sub measurable_const).pow_const 2
    exact hm0.aestronglyMeasurable.restrict
  refine hbound.mono_fun hm ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (periodicGradRep hL φ (x - t * h) + periodicGradRep hL φ x)]

private lemma periodicRep_sub_mul_integral_identity {L : ℝ} (hL : 0 < L) (φ : H1Per L hL)
    (x h : ℝ) :
    periodicRep hL φ (x - h) - periodicRep hL φ x + h * periodicGradRep hL φ x =
      -h * ∫ t in (0 : ℝ)..1,
        (periodicGradRep hL φ (x - t * h) - periodicGradRep hL φ x) := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hint1 := intervalIntegrable_periodicGradRep_sub_mul hL φ x h
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ periodicGradRep hL φ x) volume 0 1 :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const,
    sub_zero, one_smul, mul_sub]
  have hs := intervalIntegral.smul_integral_comp_sub_mul (periodicGradRep hL φ) h x
    (a := 0) (b := 1)
  simp only [smul_eq_mul, mul_zero, mul_one, sub_zero] at hs
  have hcomm : ∫ t in (0 : ℝ)..1, periodicGradRep hL φ (x - t * h) =
      ∫ t in (0 : ℝ)..1, periodicGradRep hL φ (x - h * t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [mul_comm t h]
  rw [hcomm, neg_mul, hs, ← periodicRep_sub_eq_intervalIntegral hL φ (x - h) x]
  ring

private lemma sq_integral_le_integral_sq_unit {f : ℝ → ℝ}
    (hf1 : IntervalIntegrable f volume 0 1)
    (hf2 : IntervalIntegrable (fun t ↦ f t ^ 2) volume 0 1) :
    (∫ t in (0 : ℝ)..1, f t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, f t ^ 2 := by
  set I := ∫ t in (0 : ℝ)..1, f t
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (f t - I) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hexp : (fun t ↦ (f t - I) ^ 2) =
      fun t ↦ f t ^ 2 - 2 * I * f t + I ^ 2 := by
    ext t
    ring
  rw [hexp, intervalIntegral.integral_add (hf2.sub (hf1.const_mul (2 * I)))
    intervalIntegrable_const, intervalIntegral.integral_sub hf2 (hf1.const_mul (2 * I)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, one_smul]
    at hnn
  change 0 ≤ (∫ t in (0 : ℝ)..1, f t ^ 2) - 2 * I * I + I ^ 2 at hnn
  linarith

private lemma norm_periodicShiftL_sub_add_le {L : ℝ} (hL : 0 < L) (φ : H1Per L hL)
    {h ε : ℝ} (hε : 0 ≤ ε)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖periodicShiftL L hL (t * h) (TauCeti.W1p.gradient (φ : PathScalarSpace L)) -
        TauCeti.W1p.gradient (φ : PathScalarSpace L)‖ ≤ ε) :
    ‖periodicShiftL L hL h (h1PerEmbed L hL φ) - h1PerEmbed L hL φ +
      h • TauCeti.W1p.gradient (φ : PathScalarSpace L)‖ ≤ |h| * ε := by
  let u := (φ : PathScalarSpace L)
  let R := periodicShiftL L hL h (h1PerEmbed L hL φ) - h1PerEmbed L hL φ +
    h • TauCeti.W1p.gradient u
  let ψ : ℝ → ℝ → ℝ := fun x t ↦ periodicGradRep hL φ (x - t * h) - periodicGradRep hL φ x
  have hR_ae : (R : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 L)]
      fun x ↦ -h * ∫ t in (0 : ℝ)..1, ψ x t := by
    filter_upwards [Lp.coeFn_add
        (periodicShiftL L hL h (h1PerEmbed L hL φ) - h1PerEmbed L hL φ)
        (h • TauCeti.W1p.gradient u),
      Lp.coeFn_sub (periodicShiftL L hL h (h1PerEmbed L hL φ)) (h1PerEmbed L hL φ),
      Lp.coeFn_smul h (TauCeti.W1p.gradient u),
      periodicRep_shift_ae_eq hL φ h,
      periodicRep_shift_ae_eq hL φ 0,
      periodicGradRep_ae_eq_Ioo hL φ] with x hadd hsub hsmul hr1 hr0 hg
    have hr0' : periodicRep hL φ x = (h1PerEmbed L hL φ) x := by
      simpa [sub_zero, periodicShiftL_zero] using hr0
    rw [hadd, Pi.add_apply, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul,
      ← hr1, ← hr0', ← hg]
    exact periodicRep_sub_mul_integral_identity hL φ x h
  have hR_int : Integrable (fun x ↦ R x ^ 2) (volume.restrict (Set.Ioo 0 L)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp R).integrable_sq
  have hR_norm_sq : ‖R‖ ^ 2 = ∫ x in Set.Ioo 0 L, R x ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq R]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp [Real.norm_eq_abs, sq_abs])
  have hF_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (ψ p.1 p.2 ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((((measurable_periodicGradRep hL φ).comp
          (measurable_fst.sub (measurable_snd.mul measurable_const))).sub
        ((measurable_periodicGradRep hL φ).comp measurable_fst)).pow_const 2)
  have hpt : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 L),
      ENNReal.ofReal (R x ^ 2) ≤
        ENNReal.ofReal (h ^ 2) * ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (ψ x t ^ 2) := by
    filter_upwards [hR_ae] with x hx
    have hψ1 : IntervalIntegrable (ψ x) volume 0 1 :=
      (intervalIntegrable_periodicGradRep_sub_mul hL φ x h).sub intervalIntegrable_const
    have hψ2 : IntervalIntegrable (fun t ↦ ψ x t ^ 2) volume 0 1 :=
      intervalIntegrable_periodicGradRep_sq_sub_mul hL φ x h
    have hcs := sq_integral_le_integral_sq_unit hψ1 hψ2
    have hcs' : (∫ t in (0 : ℝ)..1, ψ x t) ^ 2 ≤ ∫ t in Set.Ioo (0 : ℝ) 1, ψ x t ^ 2 := by
      conv at hcs =>
        rhs
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact hcs
    have hR_sq : R x ^ 2 ≤ h ^ 2 * ∫ t in Set.Ioo (0 : ℝ) 1, ψ x t ^ 2 := by
      rw [hx, mul_pow, neg_sq]
      exact mul_le_mul_of_nonneg_left hcs' (sq_nonneg h)
    have hψ2_int : IntegrableOn (fun t ↦ ψ x t ^ 2) (Set.Ioo (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hψ2
    calc ENNReal.ofReal (R x ^ 2)
        ≤ ENNReal.ofReal (h ^ 2 * ∫ t in Set.Ioo (0 : ℝ) 1, ψ x t ^ 2) :=
          ENNReal.ofReal_le_ofReal hR_sq
      _ = ENNReal.ofReal (h ^ 2) * ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) 1, ψ x t ^ 2) :=
          ENNReal.ofReal_mul (sq_nonneg h)
      _ = ENNReal.ofReal (h ^ 2) * ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (ψ x t ^ 2) := by
          rw [ofReal_integral_eq_lintegral_ofReal hψ2_int (Filter.Eventually.of_forall fun _ ↦
            sq_nonneg _)]
  have ht_bound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∫⁻ x in Set.Ioo 0 L, ENNReal.ofReal (ψ x t ^ 2) ≤ ENNReal.ofReal (ε ^ 2) := by
    intro t ht
    let D := periodicShiftL L hL (t * h) (TauCeti.W1p.gradient u) - TauCeti.W1p.gradient u
    have hD_ae : (fun x ↦ ENNReal.ofReal (ψ x t ^ 2)) =ᵐ[volume.restrict (Set.Ioo 0 L)]
        fun x ↦ ENNReal.ofReal (D x ^ 2) := by
      filter_upwards [periodicGradRep_shift_ae_eq hL φ (t * h), periodicGradRep_ae_eq_Ioo hL φ,
        Lp.coeFn_sub (periodicShiftL L hL (t * h) (TauCeti.W1p.gradient u))
          (TauCeti.W1p.gradient u)] with x h1 h2 h3
      rw [h3, Pi.sub_apply, ← h1, ← h2]
    have hD_int : Integrable (fun x ↦ D x ^ 2) (volume.restrict (Set.Ioo 0 L)) := by
      simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp D).integrable_sq
    have hD_norm : ∫ x in Set.Ioo 0 L, D x ^ 2 = ‖D‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq D]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simp [Real.norm_eq_abs, sq_abs])
    rw [lintegral_congr_ae hD_ae,
      ← ofReal_integral_eq_lintegral_ofReal hD_int (Filter.Eventually.of_forall fun _ ↦
        sq_nonneg _), hD_norm]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg D)
      (hbound t (Set.Ioo_subset_Icc_self ht)) 2)
  have hmain : ENNReal.ofReal (‖R‖ ^ 2) ≤ ENNReal.ofReal ((|h| * ε) ^ 2) := by
    calc ENNReal.ofReal (‖R‖ ^ 2)
        = ∫⁻ x in Set.Ioo 0 L, ENNReal.ofReal (R x ^ 2) := by
          rw [hR_norm_sq, ofReal_integral_eq_lintegral_ofReal hR_int
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      _ ≤ ∫⁻ x in Set.Ioo 0 L,
            ENNReal.ofReal (h ^ 2) * ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (ψ x t ^ 2) :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal (h ^ 2) *
            ∫⁻ x in Set.Ioo 0 L, ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (ψ x t ^ 2) :=
          lintegral_const_mul _ hF_meas.lintegral_prod_right'
      _ = ENNReal.ofReal (h ^ 2) *
            ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ x in Set.Ioo 0 L, ENNReal.ofReal (ψ x t ^ 2) := by
          rw [lintegral_lintegral_swap hF_meas.aemeasurable]
      _ ≤ ENNReal.ofReal (h ^ 2) * ∫⁻ (_ : ℝ) in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (ε ^ 2) :=
          mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo ht_bound) _
      _ = ENNReal.ofReal ((|h| * ε) ^ 2) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one,
            ← ENNReal.ofReal_mul (sq_nonneg h), mul_pow, sq_abs]
  have hsq_le : ‖R‖ ^ 2 ≤ (|h| * ε) ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hmain
  exact le_of_sq_le_sq hsq_le (mul_nonneg (abs_nonneg h) hε)

private lemma hasDerivAt_periodicShiftL_zero_h1Per (L : ℝ) (hL : 0 < L) (φ : H1Per L hL) :
    HasDerivAt (fun q ↦ periodicShiftL L hL q (h1PerEmbed L hL φ))
      (-TauCeti.W1p.gradient (φ : PathScalarSpace L)) 0 := by
  let u := (φ : PathScalarSpace L)
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  have hcont : ContinuousAt (fun q : ℝ ↦ periodicShiftL L hL q (TauCeti.W1p.gradient u)) 0 :=
    (continuous_periodicShiftL L hL (TauCeti.W1p.gradient u)).continuousAt
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun {h} hh_ball ↦ ?_⟩
  rcases eq_or_ne h 0 with rfl | hh_ne
  · simpa using hε
  rw [Real.dist_eq, sub_zero]
  have hh_lt : |h| < δ := by simpa [Real.dist_eq, sub_zero] using hh_ball
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖periodicShiftL L hL (t * h) (TauCeti.W1p.gradient u) - TauCeti.W1p.gradient u‖ ≤
        ε / 2 := by
    intro t ht
    have hth : dist (t * h) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg ht.1]
      calc t * |h| ≤ 1 * |h| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg h)
        _ = |h| := one_mul _
        _ < δ := hh_lt
    simpa [dist_eq_norm, periodicShiftL_zero] using (hδ_bound hth).le
  have hnorm := norm_periodicShiftL_sub_add_le hL φ (half_pos hε).le hbound
  have hrew :
      periodicShiftL L hL h (h1PerEmbed L hL φ) - periodicShiftL L hL 0 (h1PerEmbed L hL φ) -
        (h - 0) • (-TauCeti.W1p.gradient u) =
      periodicShiftL L hL h (h1PerEmbed L hL φ) - h1PerEmbed L hL φ +
        h • TauCeti.W1p.gradient u := by
    rw [periodicShiftL_zero, sub_zero, smul_neg, sub_neg_eq_add]
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)), hrew]
  calc ‖h - 0‖⁻¹ * ‖periodicShiftL L hL h (h1PerEmbed L hL φ) - h1PerEmbed L hL φ +
          h • TauCeti.W1p.gradient u‖
      ≤ ‖h - 0‖⁻¹ * (|h| * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (norm_nonneg _))
    _ = ε / 2 := by
        rw [sub_zero, Real.norm_eq_abs, ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hh_ne).ne',
          one_mul]
    _ < ε := half_lt_self hε

/-- Semigroup generator of `periodicShiftL` on `H¹_per(0, L)`:
`(d/dp) (T(p)(ι φ)) = - T(p)(∂_x φ)`. -/
theorem hasDerivAt_periodicShiftL_h1Per (L : ℝ) (hL : 0 < L) (φ : H1Per L hL) (p : ℝ) :
    HasDerivAt (fun q ↦ periodicShiftL L hL q (h1PerEmbed L hL φ))
      (-periodicShiftL L hL p (TauCeti.W1p.gradient (φ : PathScalarSpace L))) p := by
  let T_p := (periodicShiftL L hL p).toLinearIsometry.toContinuousLinearMap
  have h1 : HasDerivAt (fun q : ℝ ↦ q - p) 1 p := by
    simpa using (hasDerivAt_id p).sub_const p
  have h2 : HasDerivAt (fun h : ℝ ↦ periodicShiftL L hL h (h1PerEmbed L hL φ))
      (-TauCeti.W1p.gradient (φ : PathScalarSpace L)) 0 :=
    hasDerivAt_periodicShiftL_zero_h1Per L hL φ
  have h3 : HasDerivAt
      ((fun h : ℝ ↦ periodicShiftL L hL h (h1PerEmbed L hL φ)) ∘ fun q : ℝ ↦ q - p)
      ((1 : ℝ) • (-TauCeti.W1p.gradient (φ : PathScalarSpace L))) p :=
    HasDerivAt.scomp_of_eq p h2 h1 (sub_self p).symm
  have h4 := T_p.hasFDerivAt.comp_hasDerivAt p h3
  have heq : (⇑T_p ∘
      ((fun h : ℝ ↦ periodicShiftL L hL h (h1PerEmbed L hL φ)) ∘ fun q : ℝ ↦ q - p)) =
      fun q ↦ periodicShiftL L hL q (h1PerEmbed L hL φ) := by
    funext q
    change periodicShiftL L hL p (periodicShiftL L hL (q - p) (h1PerEmbed L hL φ)) = _
    rw [← periodicShiftL_add, add_sub_cancel]
  rw [heq] at h4
  simpa [T_p, map_neg, one_smul] using h4

/-- Continuous differentiability (`C¹`) of `q ↦ periodicShiftL L hL q (h1PerEmbed L hL φ)`. -/
theorem contDiff_periodicShiftL_h1Per (L : ℝ) (hL : 0 < L) (φ : H1Per L hL) :
    ContDiff ℝ 1 (fun q ↦ periodicShiftL L hL q (h1PerEmbed L hL φ)) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun q ↦ (hasDerivAt_periodicShiftL_h1Per L hL φ q).differentiableAt, ?_⟩
  have heq : deriv (fun q ↦ periodicShiftL L hL q (h1PerEmbed L hL φ)) =
      fun q ↦ -periodicShiftL L hL q (TauCeti.W1p.gradient (φ : PathScalarSpace L)) :=
    funext fun q ↦ (hasDerivAt_periodicShiftL_h1Per L hL φ q).deriv
  rw [heq]
  exact (continuous_periodicShiftL L hL (TauCeti.W1p.gradient (φ : PathScalarSpace L))).neg

/-- The `r`-tuple of periodic shift operators `T_i(q) = periodicShiftL L hL q` as continuous
linear operators on `L²(0, L)`. -/
noncomputable def periodicShiftOp (L : ℝ) (hL : 0 < L) (r : ℕ) :
    Fin r → ℝ →
      (Lp ℝ 2 (volume.restrict (Set.Ioo 0 L)) →L[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Ioo 0 L))) :=
  fun _ q ↦ (periodicShiftL L hL q).toLinearIsometry.toContinuousLinearMap

/-- Unfolded definition of `periodicShiftOp`. -/
theorem periodicShiftOp_def (L : ℝ) (hL : 0 < L) (r : ℕ) :
    periodicShiftOp L hL r =
      fun _ q ↦ (periodicShiftL L hL q).toLinearIsometry.toContinuousLinearMap := by
  rfl

/-- Application formula for `periodicShiftOp`. -/
@[simp]
theorem periodicShiftOp_apply (L : ℝ) (hL : 0 < L) (r : ℕ) (i : Fin r) (q : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo 0 L))) :
    periodicShiftOp L hL r i q f = periodicShiftL L hL q f := by
  rfl

/-- Path derivative of `periodicShiftOp` on an embedded mode `φ ∈ H¹_per(0, L)`. -/
theorem pathDerivOp_periodicShiftOp (L : ℝ) (hL : 0 < L) (r : ℕ) (i : Fin r)
    (φ : H1Per L hL) (q : ℝ) :
    pathDerivOp (periodicShiftOp L hL r) (h1PerEmbed L hL) i φ q =
      -periodicShiftL L hL q (TauCeti.W1p.gradient (φ : PathScalarSpace L)) := by
  rw [pathDerivOp_def]
  exact (hasDerivAt_periodicShiftL_h1Per L hL φ q).deriv

/-- Operator-norm bound `‖periodicShiftOp L hL r i q‖ ≤ 1`. -/
theorem norm_periodicShiftOp_le (L : ℝ) (hL : 0 < L) (r : ℕ) (i : Fin r) (q : ℝ) :
    ‖periodicShiftOp L hL r i q‖ ≤ 1 := by
  rw [periodicShiftOp_def]
  exact (periodicShiftL L hL q).toLinearIsometry.norm_toContinuousLinearMap_le

/-- The periodic shift operator family satisfies `TransformationAssumption`,
`UniformlyOpNormBounded`, `TransformedModesInL2`, and `TransformationDerivAssumption`. -/
theorem periodicShift_satisfies_assumptions (L : ℝ) (hL : 0 < L) (r : ℕ) {T : ℝ} (hT : 0 < T) :
    TransformationAssumption (h1PerEmbed L hL) (periodicShiftOp L hL r) ∧
      UniformlyOpNormBounded (periodicShiftOp L hL r) ∧
      TransformedModesInL2 hT (h1PerEmbed L hL) (periodicShiftOp L hL r) ∧
      TransformationDerivAssumption hT (h1PerEmbed L hL) (periodicShiftOp L hL r) := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_⟩, ⟨?_, ?_⟩⟩
  · intro _ q φ
    exact periodicShiftL_preserves_h1Per L hL φ q
  · intro _ φ
    exact continuous_periodicShiftL L hL (h1PerEmbed L hL φ)
  · intro i
    exact ⟨1, fun q ↦ norm_periodicShiftOp_le L hL r i q⟩
  · intro i a p φ
    have hcont : Continuous (fun t ↦
        periodicShiftOp L hL r i (pathRep hT p t) (h1PerEmbed L hL φ)) :=
      (continuous_periodicShiftL L hL (h1PerEmbed L hL φ)).comp (continuous_pathRep hT p)
    have hm : AEStronglyMeasurable
        (fun t ↦ a t • periodicShiftOp L hL r i (pathRep hT p t) (h1PerEmbed L hL φ))
        (volume.restrict (Set.Ioo 0 T)) :=
      (Lp.aestronglyMeasurable a).smul hcont.aestronglyMeasurable
    refine (Lp.memLp a).of_le_mul (c := ‖h1PerEmbed L hL φ‖) hm
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have hnorm : ‖periodicShiftOp L hL r i (pathRep hT p t) (h1PerEmbed L hL φ)‖ =
        ‖h1PerEmbed L hL φ‖ :=
      norm_periodicShiftL L hL (pathRep hT p t) (h1PerEmbed L hL φ)
    rw [norm_smul, hnorm, mul_comm]
  · intro _ φ
    exact contDiff_periodicShiftL_h1Per L hL φ
  · intro i a p φ
    have heq : (fun t ↦
          a t • pathDerivOp (periodicShiftOp L hL r) (h1PerEmbed L hL) i φ (pathRep hT p t)) =
        fun t ↦
          a t • (-periodicShiftL L hL (pathRep hT p t)
            (TauCeti.W1p.gradient (φ : PathScalarSpace L))) := by
      ext t
      rw [pathDerivOp_periodicShiftOp]
    rw [heq]
    have hcont : Continuous (fun t ↦
        -periodicShiftL L hL (pathRep hT p t) (TauCeti.W1p.gradient (φ : PathScalarSpace L))) :=
      ((continuous_periodicShiftL L hL (TauCeti.W1p.gradient (φ : PathScalarSpace L))).comp
        (continuous_pathRep hT p)).neg
    have hm : AEStronglyMeasurable (fun t ↦
        a t • (-periodicShiftL L hL (pathRep hT p t)
          (TauCeti.W1p.gradient (φ : PathScalarSpace L))))
        (volume.restrict (Set.Ioo 0 T)) :=
      (Lp.aestronglyMeasurable a).smul hcont.aestronglyMeasurable
    refine (Lp.memLp a).of_le_mul (c := ‖TauCeti.W1p.gradient (φ : PathScalarSpace L)‖) hm
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have hnorm : ‖-periodicShiftL L hL (pathRep hT p t)
        (TauCeti.W1p.gradient (φ : PathScalarSpace L))‖ =
        ‖TauCeti.W1p.gradient (φ : PathScalarSpace L)‖ := by
      rw [norm_neg, norm_periodicShiftL]
    rw [norm_smul, hnorm, mul_comm]

end PeriodicShift

section CounterExample

private lemma exists_cos_w1p :
    ∃ u : PathScalarSpace (2 * Real.pi),
      TauCeti.W1p.value u =ᵐ[volume.restrict (Set.Ioo 0 (2 * Real.pi))] Real.cos ∧
      TauCeti.W1p.gradient u =ᵐ[volume.restrict (Set.Ioo 0 (2 * Real.pi))]
        fun x ↦ -Real.sin x := by
  obtain ⟨u, hv, hg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := ⟨Set.Ioo 0 (2 * Real.pi), isOpen_Ioo⟩) (p := 2)
    isOpen_univ Real.contDiff_cos.contDiffOn isCompact_Icc Set.Ioo_subset_Icc_self
    (Set.subset_univ _)
  refine ⟨u, hv, hg.trans (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  exact (Real.hasDerivAt_cos x).hasGradientAt.gradient

private lemma exists_sin_w1p :
    ∃ u : PathScalarSpace (2 * Real.pi),
      TauCeti.W1p.value u =ᵐ[volume.restrict (Set.Ioo 0 (2 * Real.pi))] Real.sin ∧
      TauCeti.W1p.gradient u =ᵐ[volume.restrict (Set.Ioo 0 (2 * Real.pi))] Real.cos := by
  obtain ⟨u, hv, hg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := ⟨Set.Ioo 0 (2 * Real.pi), isOpen_Ioo⟩) (p := 2)
    isOpen_univ Real.contDiff_sin.contDiffOn isCompact_Icc Set.Ioo_subset_Icc_self
    (Set.subset_univ _)
  refine ⟨u, hv, hg.trans (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  exact (Real.hasDerivAt_sin x).hasGradientAt.gradient

/-- The cosine mode `cos ∈ H¹_per(0, 2π)`. -/
noncomputable def cosMode : H1Per (2 * Real.pi) Real.two_pi_pos :=
  let u := exists_cos_w1p.choose
  let wMap : C(Set.Icc 0 (2 * Real.pi), ℝ) :=
    ⟨fun t : Set.Icc 0 (2 * Real.pi) ↦ Real.cos t.1,
      Real.continuous_cos.comp continuous_subtype_val⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL Real.two_pi_pos u = wMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff Real.two_pi_pos u wMap).mpr
    filter_upwards [exists_cos_w1p.choose_spec.1, ae_restrict_mem measurableSet_Ioo]
      with t ht htIoo
    rw [ht, Set.projIcc_of_mem Real.two_pi_pos.le (Set.Ioo_subset_Icc_self htIoo)]
    rfl
  ⟨u, by
    rw [mem_h1Per_iff, TauCeti.W1p.intervalTraceL_apply, hrep]
    dsimp only [wMap]
    simp⟩

/-- Almost-everywhere value of `cosMode` on `(0, 2π)`. -/
theorem value_cosMode_ae :
    (h1PerEmbed (2 * Real.pi) Real.two_pi_pos cosMode : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo 0 (2 * Real.pi))]
      Real.cos := by
  rw [h1PerEmbed_apply]
  exact exists_cos_w1p.choose_spec.1

/-- Almost-everywhere weak gradient of `cosMode` on `(0, 2π)`. -/
theorem gradient_cosMode_ae :
    (TauCeti.W1p.gradient (cosMode : PathScalarSpace (2 * Real.pi)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo 0 (2 * Real.pi))]
      fun x ↦ -Real.sin x :=
  exists_cos_w1p.choose_spec.2

/-- The sine mode `sin ∈ H¹_per(0, 2π)`. -/
noncomputable def sinMode : H1Per (2 * Real.pi) Real.two_pi_pos :=
  let u := exists_sin_w1p.choose
  let wMap : C(Set.Icc 0 (2 * Real.pi), ℝ) :=
    ⟨fun t : Set.Icc 0 (2 * Real.pi) ↦ Real.sin t.1,
      Real.continuous_sin.comp continuous_subtype_val⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL Real.two_pi_pos u = wMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff Real.two_pi_pos u wMap).mpr
    filter_upwards [exists_sin_w1p.choose_spec.1, ae_restrict_mem measurableSet_Ioo]
      with t ht htIoo
    rw [ht, Set.projIcc_of_mem Real.two_pi_pos.le (Set.Ioo_subset_Icc_self htIoo)]
    rfl
  ⟨u, by
    rw [mem_h1Per_iff, TauCeti.W1p.intervalTraceL_apply, hrep]
    dsimp only [wMap]
    simp⟩

/-- Almost-everywhere value of `sinMode` on `(0, 2π)`. -/
theorem value_sinMode_ae :
    (h1PerEmbed (2 * Real.pi) Real.two_pi_pos sinMode : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo 0 (2 * Real.pi))]
      Real.sin := by
  rw [h1PerEmbed_apply]
  exact exists_sin_w1p.choose_spec.1

/-- Almost-everywhere weak gradient of `sinMode` on `(0, 2π)`. -/
theorem gradient_sinMode_ae :
    (TauCeti.W1p.gradient (sinMode : PathScalarSpace (2 * Real.pi)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo 0 (2 * Real.pi))]
      Real.cos :=
  exists_sin_w1p.choose_spec.2

/-- Weak gradient of `sinMode` equals `h1PerEmbed _ _ cosMode` in `L²(0, 2π)`. -/
theorem gradient_sinMode_eq_h1PerEmbed_cosMode :
    TauCeti.W1p.gradient (sinMode : PathScalarSpace (2 * Real.pi)) =
      h1PerEmbed (2 * Real.pi) Real.two_pi_pos cosMode := by
  apply Lp.ext
  exact gradient_sinMode_ae.trans value_cosMode_ae.symm

/-- Orthogonality `⟪sin, cos⟫_{L²(0, 2π)} = 0`. -/
theorem inner_h1PerEmbed_sinMode_cosMode :
    ⟪h1PerEmbed (2 * Real.pi) Real.two_pi_pos sinMode,
      h1PerEmbed (2 * Real.pi) Real.two_pi_pos cosMode⟫_ℝ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hcongr : (∫ x in Set.Ioo 0 (2 * Real.pi),
        inner ℝ (h1PerEmbed (2 * Real.pi) Real.two_pi_pos sinMode x)
          (h1PerEmbed (2 * Real.pi) Real.two_pi_pos cosMode x)) =
      ∫ x in Set.Ioo 0 (2 * Real.pi), Real.sin x * Real.cos x := by
    refine integral_congr_ae ?_
    filter_upwards [value_sinMode_ae, value_cosMode_ae] with x hs hc
    rw [hs, hc, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hderiv : ∀ x ∈ Set.uIcc 0 (2 * Real.pi),
      HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.sin t ^ 2) (Real.sin x * Real.cos x) x := by
    intro x _
    have hpow := (Real.hasDerivAt_sin x).pow 2
    convert hpow.const_mul (1 / 2 : ℝ) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable 0 (2 * Real.pi))]
  simp

/-- Squared norm `‖cos‖²_{L²(0, 2π)} = π`. -/
theorem norm_sq_h1PerEmbed_cosMode :
    ‖h1PerEmbed (2 * Real.pi) Real.two_pi_pos cosMode‖ ^ 2 = Real.pi := by
  have hsq : ‖h1PerEmbed (2 * Real.pi) Real.two_pi_pos cosMode‖ ^ 2 =
      ∫ x in Set.Ioo 0 (2 * Real.pi), Real.cos x ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [value_cosMode_ae] with x hc
    rw [hc, Real.norm_eq_abs, sq_abs]
  rw [hsq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hderiv : ∀ x ∈ Set.uIcc 0 (2 * Real.pi),
      HasDerivAt (fun t ↦ t / 2 + Real.sin t * Real.cos t / 2) (Real.cos x ^ 2) x := by
    intro x _
    have hd : HasDerivAt (fun t ↦ t / 2 + Real.sin t * Real.cos t / 2)
        (1 / 2 + (Real.cos x * Real.cos x + Real.sin x * (-Real.sin x)) / 2) x := by
      exact ((hasDerivAt_id x).div_const 2).add
        (((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)).div_const 2)
    convert hd using 1
    have hcs := Real.sin_sq_add_cos_sq x
    linarith [sq (Real.sin x), sq (Real.cos x)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.pow 2).intervalIntegrable 0 (2 * Real.pi))]
  simp

/-- Pointwise data function `z(t) = t^(-1/3) cos` in `H¹_per(0, 2π)`. -/
noncomputable def z_fn (t : ℝ) : H1Per (2 * Real.pi) Real.two_pi_pos :=
  t ^ (-(1 / 3 : ℝ)) • cosMode

/-- Unfolded definition of `z_fn`. -/
theorem z_fn_def (t : ℝ) :
    z_fn t = t ^ (-(1 / 3 : ℝ)) • cosMode := by
  rfl

private lemma memLp_rpow_neg_third {T : ℝ} (hT : 0 < T) :
    MemLp (fun t : ℝ ↦ t ^ (-(1 / 3 : ℝ))) 2 (volume.restrict (Set.Ioo 0 T)) := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-(1 / 3 : ℝ)))
      (volume.restrict (Set.Ioo 0 T)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    exact continuousOn_id.rpow_const fun x hx ↦ Or.inl hx.1.ne'
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-(2 / 3 : ℝ))) (Set.Ioo 0 T) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hT).mpr (by norm_num)
  refine hint.congr_fun ?_ measurableSet_Ioo
  intro t ht
  dsimp only
  rw [Real.norm_eq_abs, sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]
  norm_num

private lemma memLp_z_fn {T : ℝ} (hT : 0 < T) :
    MemLp z_fn 2 (volume.restrict (Set.Ioo 0 T)) := by
  have hm : AEStronglyMeasurable z_fn (volume.restrict (Set.Ioo 0 T)) :=
    (memLp_rpow_neg_third hT).aestronglyMeasurable.smul_const cosMode
  refine (memLp_rpow_neg_third hT).of_le_mul (c := ‖cosMode‖) hm
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [z_fn_def, norm_smul, mul_comm]

/-- Data `z_ex ∈ L²(0, T; H¹_per(0, 2π))` given by `z(t, x) = t^(-1/3) cos(x)`. -/
noncomputable def z_ex {T : ℝ} (hT : 0 < T) :
    DataSpace (H1Per (2 * Real.pi) Real.two_pi_pos) T :=
  (memLp_z_fn hT).toLp z_fn

/-- Almost-everywhere evaluation of `z_ex`. -/
theorem z_ex_apply_ae {T : ℝ} (hT : 0 < T) :
    (z_ex hT : ℝ → H1Per (2 * Real.pi) Real.two_pi_pos) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      z_fn :=
  (memLp_z_fn hT).coeFn_toLp

/-- Scalar coefficient and path-direction function `a_ex(t) = t^(-1/3)` in `L²(0, T)`. -/
noncomputable def a_ex {T : ℝ} (hT : 0 < T) : CoeffScalarSpace T :=
  (memLp_rpow_neg_third hT).toLp (fun t : ℝ ↦ t ^ (-(1 / 3 : ℝ)))

/-- Almost-everywhere evaluation of `a_ex`. -/
theorem a_ex_apply_ae {T : ℝ} (hT : 0 < T) :
    (a_ex hT : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)] fun t : ℝ ↦ t ^ (-(1 / 3 : ℝ)) :=
  (memLp_rpow_neg_third hT).coeFn_toLp

private lemma example2_inner_pointwise (α₁_t t : ℝ) :
    ⟪α₁_t • h1PerEmbed (2 * Real.pi) Real.two_pi_pos sinMode -
        t ^ (-(1 / 3 : ℝ)) • h1PerEmbed (2 * Real.pi) Real.two_pi_pos cosMode,
      α₁_t • (-h1PerEmbed (2 * Real.pi) Real.two_pi_pos cosMode)⟫_ℝ =
      Real.pi * (t ^ (-(1 / 3 : ℝ)) * α₁_t) := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, inner_neg_right, inner_neg_right, inner_h1PerEmbed_sinMode_cosMode,
    real_inner_self_eq_norm_sq, norm_sq_h1PerEmbed_cosMode]
  ring

/-- Almost-everywhere evaluation on `(0, T)` of the path-directional-derivative integrand for
`z_ex`, `p₁ ≡ 0`, and `φ₁ = sinMode`. -/
theorem example2_integrand_ae {T : ℝ} (hT : 0 < T) (α₁ g₁ : CoeffScalarSpace T) :
    (fun t : ℝ ↦
      ⟪α₁ t • h1PerEmbed (2 * Real.pi) Real.two_pi_pos sinMode -
          embedData (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) T (z_ex hT) t,
        α₁ t • pathDerivOp (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 1)
          (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) 0 sinMode 0⟫_ℝ * g₁ t)
      =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t : ℝ ↦ Real.pi * (t ^ (-(1 / 3 : ℝ)) * α₁ t * g₁ t) := by
  have hder : pathDerivOp (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 1)
      (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) 0 sinMode 0 =
      -h1PerEmbed (2 * Real.pi) Real.two_pi_pos cosMode := by
    rw [pathDerivOp_periodicShiftOp, periodicShiftL_zero,
      gradient_sinMode_eq_h1PerEmbed_cosMode]
  filter_upwards [embedData_apply_ae (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) T (z_ex hT),
    z_ex_apply_ae hT] with t ht1 ht2
  rw [ht1, ht2, z_fn_def, map_smul, hder, example2_inner_pointwise]
  ring

/-- Integrability equivalence on `(0, T)` between the path-directional-derivative integrand and
the scalar product `t ↦ t^(-1/3) α₁(t) g₁(t)`. -/
theorem example2_integrableOn_iff {T : ℝ} (hT : 0 < T) (α₁ g₁ : CoeffScalarSpace T) :
    IntegrableOn (fun t : ℝ ↦
      ⟪α₁ t • h1PerEmbed (2 * Real.pi) Real.two_pi_pos sinMode -
          embedData (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) T (z_ex hT) t,
        α₁ t • pathDerivOp (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 1)
          (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) 0 sinMode 0⟫_ℝ * g₁ t)
      (Set.Ioo 0 T) ↔
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 3 : ℝ)) * α₁ t * g₁ t) (Set.Ioo 0 T) := by
  constructor
  · intro h
    simpa [IntegrableOn, Real.pi_ne_zero] using
      (h.congr_fun_ae (example2_integrand_ae hT α₁ g₁)).const_mul (Real.pi⁻¹)
  · intro h
    exact IntegrableOn.congr_fun_ae (h.const_mul Real.pi) (example2_integrand_ae hT α₁ g₁).symm

/-- Integral identity `∫_0^T ⟪α₁(t) sin - t^(-1/3) cos, α₁(t) (-cos)⟫ g₁(t) dt =
π ∫_0^T t^(-1/3) α₁(t) g₁(t) dt` when `t ↦ t^(-1/3) α₁(t) g₁(t)` is integrable on `(0, T)`. -/
theorem example2_dirDeriv_integral_eq {T : ℝ} {α₁ g₁ : CoeffScalarSpace T}
    (hint : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 3 : ℝ)) * α₁ t * g₁ t) (Set.Ioo 0 T)) :
    IntegrableOn (fun t : ℝ ↦
        ⟪α₁ t • h1PerEmbed (2 * Real.pi) Real.two_pi_pos sinMode -
            t ^ (-(1 / 3 : ℝ)) • h1PerEmbed (2 * Real.pi) Real.two_pi_pos cosMode,
          α₁ t • (-h1PerEmbed (2 * Real.pi) Real.two_pi_pos cosMode)⟫_ℝ * g₁ t)
      (Set.Ioo 0 T) ∧
    ∫ t in Set.Ioo 0 T,
      ⟪α₁ t • h1PerEmbed (2 * Real.pi) Real.two_pi_pos sinMode -
          t ^ (-(1 / 3 : ℝ)) • h1PerEmbed (2 * Real.pi) Real.two_pi_pos cosMode,
        α₁ t • (-h1PerEmbed (2 * Real.pi) Real.two_pi_pos cosMode)⟫_ℝ * g₁ t =
      Real.pi * ∫ t in Set.Ioo 0 T, t ^ (-(1 / 3 : ℝ)) * α₁ t * g₁ t := by
  have heq : (fun t : ℝ ↦
      ⟪α₁ t • h1PerEmbed (2 * Real.pi) Real.two_pi_pos sinMode -
          t ^ (-(1 / 3 : ℝ)) • h1PerEmbed (2 * Real.pi) Real.two_pi_pos cosMode,
        α₁ t • (-h1PerEmbed (2 * Real.pi) Real.two_pi_pos cosMode)⟫_ℝ * g₁ t) =
      fun t : ℝ ↦ Real.pi * (t ^ (-(1 / 3 : ℝ)) * α₁ t * g₁ t) := by
    ext t
    rw [example2_inner_pointwise]
    ring
  rw [heq]
  exact ⟨hint.const_mul Real.pi, integral_const_mul _ _⟩

/-- Integral identity expressed via `embedData` and `pathDerivOp` when
`t ↦ t^(-1/3) α₁(t) g₁(t)` is integrable on `(0, T)`. -/
theorem example2_dirDeriv_embedData_integral_eq {T : ℝ} (hT : 0 < T)
    {α₁ g₁ : CoeffScalarSpace T}
    (hint : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 3 : ℝ)) * α₁ t * g₁ t) (Set.Ioo 0 T)) :
    IntegrableOn (fun t : ℝ ↦
        ⟪α₁ t • h1PerEmbed (2 * Real.pi) Real.two_pi_pos sinMode -
            embedData (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) T (z_ex hT) t,
          α₁ t • pathDerivOp (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 1)
            (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) 0 sinMode 0⟫_ℝ * g₁ t)
      (Set.Ioo 0 T) ∧
    ∫ t in Set.Ioo 0 T,
      ⟪α₁ t • h1PerEmbed (2 * Real.pi) Real.two_pi_pos sinMode -
          embedData (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) T (z_ex hT) t,
        α₁ t • pathDerivOp (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 1)
          (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) 0 sinMode 0⟫_ℝ * g₁ t =
      Real.pi * ∫ t in Set.Ioo 0 T, t ^ (-(1 / 3 : ℝ)) * α₁ t * g₁ t := by
  refine ⟨(example2_integrableOn_iff hT α₁ g₁).mpr hint, ?_⟩
  rw [integral_congr_ae (example2_integrand_ae hT α₁ g₁), integral_const_mul]

/-- For any genuine Sobolev path direction `g ∈ H¹(0, T; ℝ¹)`, the directional derivative
`dirDerivPath` at `(α₁, 0, sinMode)` has an integrable integrand on `(0, T)` and equals
`π ∫_0^T t^(-1/3) α₁(t) g₁(t) dt`. -/
theorem example2_dirDerivPath_eq {T : ℝ} (hT : 0 < T) (α₁ : CoeffScalarSpace T)
    (g : PathSpace 1 T) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 3 : ℝ)) * α₁ t * pathRep hT (g 0) t) (Set.Ioo 0 T) ∧
    dirDerivPath hT (h1PerEmbed (2 * Real.pi) Real.two_pi_pos)
        (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 1)
        (periodicShift_satisfies_assumptions (2 * Real.pi) Real.two_pi_pos 1 hT).2.2.1
        (periodicShift_satisfies_assumptions (2 * Real.pi) Real.two_pi_pos 1 hT).2.2.2
        (embedData (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) T (z_ex hT))
        (coeffOfComps (fun _ ↦ α₁), 0,
          (WithLp.equiv 2 (Fin 1 → H1Per (2 * Real.pi) Real.two_pi_pos)).symm
            (fun _ ↦ sinMode)) g =
      Real.pi * ∫ t in Set.Ioo 0 T, t ^ (-(1 / 3 : ℝ)) * α₁ t * pathRep hT (g 0) t := by
  let ι := h1PerEmbed (2 * Real.pi) Real.two_pi_pos
  let T_op := periodicShiftOp (2 * Real.pi) Real.two_pi_pos 1
  let hL2 := (periodicShift_satisfies_assumptions (2 * Real.pi) Real.two_pi_pos 1 hT).2.2.1
  let hD := (periodicShift_satisfies_assumptions (2 * Real.pi) Real.two_pi_pos 1 hT).2.2.2
  let w : CombinedSpace (H1Per (2 * Real.pi) Real.two_pi_pos) 1 T :=
    (coeffOfComps (fun _ ↦ α₁), 0,
      (WithLp.equiv 2 (Fin 1 → H1Per (2 * Real.pi) Real.two_pi_pos)).symm (fun _ ↦ sinMode))
  have hg_top : MemLp (pathRep hT (g 0)) ⊤ (volume.restrict (Set.Ioo 0 T)) :=
    memLp_top_of_bound (continuous_pathRep hT (g 0)).aestronglyMeasurable
      (TauCeti.sobolevIntervalConst T * ‖g 0‖)
      (Filter.Eventually.of_forall fun t ↦ by
        simpa [Real.norm_eq_abs] using abs_pathRep_le hT (g 0) t)
  have hαg : MemLp (fun t : ℝ ↦ pathRep hT (g 0) t * α₁ t) 2 (volume.restrict (Set.Ioo 0 T)) :=
    hg_top.smul (Lp.memLp α₁)
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 3 : ℝ)) * α₁ t * pathRep hT (g 0) t)
      (Set.Ioo 0 T) := by
    refine IntegrableOn.congr_fun_ae ((memLp_rpow_neg_third hT).integrable_mul hαg)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Pi.mul_apply]
    ring
  refine ⟨hint, ?_⟩
  rw [dirDerivPath_def, Fin.sum_univ_one, MeasureTheory.L2.inner_def]
  have hder : pathDerivOp T_op ι 0 sinMode 0 = -ι cosMode := by
    rw [pathDerivOp_periodicShiftOp, periodicShiftL_zero,
      gradient_sinMode_eq_h1PerEmbed_cosMode]
  have hbeta : (betaMap hT ι T_op hL2 w : ℝ → Lp ℝ 2 (volume.restrict (Set.Ioo 0 (2 * Real.pi))))
      =ᵐ[volume.restrict (Set.Ioo 0 T)] fun t ↦ α₁ t • ι sinMode := by
    filter_upwards [betaMap_apply_ae hT ι T_op hL2 w] with t ht
    rw [ht, Fin.sum_univ_one]
    simp [w, T_op]
  have hz_ae : (embedData ι T (z_ex hT) :
        ℝ → Lp ℝ 2 (volume.restrict (Set.Ioo 0 (2 * Real.pi)))) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ t ^ (-(1 / 3 : ℝ)) • ι cosMode := by
    filter_upwards [embedData_apply_ae ι T (z_ex hT), z_ex_apply_ae hT] with t ht1 ht2
    rw [ht1, ht2, z_fn_def, map_smul]
  have hterm : (pathDerivTerm hT ι T_op hD 0 (coeffComp w.1 0) (w.2.1 0) (w.2.2 0) (g 0) :
        ℝ → Lp ℝ 2 (volume.restrict (Set.Ioo 0 (2 * Real.pi)))) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ (α₁ t * pathRep hT (g 0) t) • (-ι cosMode) := by
    have hcomp : coeffComp w.1 0 = α₁ := coeffComp_coeffOfComps (fun _ ↦ α₁) 0
    filter_upwards [pathDerivTerm_apply_ae hT ι T_op hD 0 (coeffComp w.1 0) (w.2.1 0) (w.2.2 0)
      (g 0)] with t ht
    rw [ht, hcomp]
    change (α₁ t * pathRep hT (g 0) t) • pathDerivOp T_op ι 0 sinMode (pathRep hT 0 t) = _
    simp [pathRep_def, hder]
  have hcongr : (fun t : ℝ ↦
        inner ℝ ((betaMap hT ι T_op hL2 w - embedData ι T (z_ex hT)) t)
          (pathDerivTerm hT ι T_op hD 0 (coeffComp w.1 0) (w.2.1 0) (w.2.2 0) (g 0) t))
      =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t : ℝ ↦ Real.pi * (t ^ (-(1 / 3 : ℝ)) * α₁ t * pathRep hT (g 0) t) := by
    filter_upwards [Lp.coeFn_sub (betaMap hT ι T_op hL2 w) (embedData ι T (z_ex hT)),
      hbeta, hz_ae, hterm] with t hsub hb hz hpt
    have hsub' : ((betaMap hT ι T_op hL2 w - embedData ι T (z_ex hT) : DataSpace _ T) : ℝ → _) t =
        betaMap hT ι T_op hL2 w t - embedData ι T (z_ex hT) t := hsub
    rw [hsub', hb, hz, hpt, mul_comm (α₁ t) (pathRep hT (g 0) t), ← smul_smul,
      real_inner_smul_right]
    change pathRep hT (g 0) t * ⟪α₁ t • ι sinMode - t ^ (-(1 / 3 : ℝ)) • ι cosMode,
      α₁ t • (-ι cosMode)⟫_ℝ = _
    rw [example2_inner_pointwise]
    ring
  rw [integral_congr_ae hcongr, integral_const_mul]

/-- When `α₁ = g₁ = a_ex`, both `t ↦ t^(-1/3) α₁(t) g₁(t)` and the path-directional-derivative
integrand fail to lie in `L¹(0, T)`. -/
theorem example2_not_integrableOn {T : ℝ} (hT : 0 < T) :
    ¬ IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 3 : ℝ)) * a_ex hT t * a_ex hT t) (Set.Ioo 0 T) ∧
    ¬ IntegrableOn (fun t : ℝ ↦
      ⟪a_ex hT t • h1PerEmbed (2 * Real.pi) Real.two_pi_pos sinMode -
          embedData (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) T (z_ex hT) t,
        a_ex hT t • pathDerivOp (periodicShiftOp (2 * Real.pi) Real.two_pi_pos 1)
          (h1PerEmbed (2 * Real.pi) Real.two_pi_pos) 0 sinMode 0⟫_ℝ * a_ex hT t)
      (Set.Ioo 0 T) := by
  have hnot : ¬ IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 3 : ℝ)) * a_ex hT t * a_ex hT t)
      (Set.Ioo 0 T) := by
    intro hint
    have hae : (fun t : ℝ ↦ t ^ (-(1 / 3 : ℝ)) * a_ex hT t * a_ex hT t)
        =ᵐ[volume.restrict (Set.Ioo 0 T)] fun t : ℝ ↦ t ^ (-1 : ℝ) := by
      filter_upwards [a_ex_apply_ae hT, ae_restrict_mem measurableSet_Ioo] with t hat htIoo
      rw [hat, ← Real.rpow_add htIoo.1, ← Real.rpow_add htIoo.1]
      norm_num
    have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff hT).mp (hint.congr_fun_ae hae)
    norm_num at hlt
  exact ⟨hnot, fun h ↦ hnot ((example2_integrableOn_iff hT (a_ex hT) (a_ex hT)).mp h)⟩

end CounterExample

end Papers.arxiv_2107_03481
