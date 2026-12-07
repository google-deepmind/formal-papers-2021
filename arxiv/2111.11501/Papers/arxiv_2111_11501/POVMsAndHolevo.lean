module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Emmanuel Frion,
   Jean-Pierre Gazeau, "Quantum Description of Angles in the Plane", arXiv:2111.11501 (v2),
   https://arxiv.org/abs/2111.11501, DOI: https://doi.org/10.14311/AP.2022.62.0008. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorDilation.OperatorMeasure
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology

import PaperLib.Analysis.PositiveTrace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# POVMs, Quantum States, and the Holevo Correspondence

This module formalizes the foundational definitions and properties of Section 2.1 of Beneduci,
Frion, and Gazeau, *Quantum Description of Angles in the Plane* (`arXiv:2111.11501v2`), under
standard Lean axioms. See `MatrixHolevo.lean` and `OperatorHolevo.lean` for the matrix and
general Hilbert-space Holevo bijections.

## Main declarations

- `IsNormalizedPOVM`, `IsPVM`: normalized positive operator-valued measures and projection-valued
  measures on a measurable space `Ω` with values in `H →L[𝕜] H`, together with countable additivity
  in the weak operator topology and bridge `posOpValMeasure_isNormalizedPOVM` from
  `OperatorDilation.PosOpValMeasure`.
- `IsDensityOperator`, `isDensityOperator_convexCombo`, `convex_setOf_isDensityOperator`:
  trace-class density operators forming the convex state space `S(H)`.
- `holevoMeasure`, `isProbabilityMeasure_holevoMeasure`, `holevoMeasure_convex`,
  `holevoMeasure_injective`: the affine Holevo correspondence `ρ ↦ (Δ ↦ Re Tr(ρ F(Δ)))` from
  quantum states to probability measures and its injectivity on POVMs.
- `IsMatrixPOVM`, `IsAffineStateMeasure`, `IsMatrixPOVM.isPOVM_of_partition`,
  `IsMatrixPOVM.isEffect`: matrix POVM predicate, partition bridge to `Matrix.IsPOVM`, and
  affine-map predicate for density matrices.
- `exists_isNormalizedPOVM_and_isDensityOperator_witness`: non-vacuity witness on `ℂ²`.

## Source correspondence

`QuantumAnglesPlane.tex` (`arXiv:2111.11501v2`), Section 2.1:
- Eq. `\eqref{unF}`: `IsNormalizedPOVM`, `IsPVM`, `posOpValMeasure_isNormalizedPOVM`.
- Space of quantum states `S(H)` and convexity: `IsDensityOperator`,
  `isDensityOperator_convexCombo`, `convex_setOf_isDensityOperator`.
- Holevo correspondence `F ↔ (ρ ↦ μ_ρ)`: `holevoMeasure`, `isProbabilityMeasure_holevoMeasure`,
  `holevoMeasure_convex`, `holevoMeasure_injective`, `IsMatrixPOVM`, `IsAffineStateMeasure`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2111_11501

section OperatorPOVM

variable {Ω 𝕜 H : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A normalized Positive-Operator Valued measure (POVM) `F : Set Ω → (H →L[𝕜] H)` on the
measurable sets of `Ω` (Eq. `unF`), with countable additivity in the weak operator topology. -/
def IsNormalizedPOVM (F : Set Ω → (H →L[𝕜] H)) : Prop :=
  (∀ Δ, MeasurableSet Δ → (F Δ).IsPositive) ∧
    F Set.univ = 1 ∧
    ∀ (Δ : ℕ → Set Ω), (∀ n, MeasurableSet (Δ n)) → Pairwise (Disjoint on Δ) →
      HasSum (fun n ↦ ContinuousLinearMapWOT.ofCLM (F (Δ n)))
        (ContinuousLinearMapWOT.ofCLM (F (⋃ n, Δ n)))

theorem isNormalizedPOVM_def (F : Set Ω → (H →L[𝕜] H)) :
    IsNormalizedPOVM F =
      ((∀ Δ, MeasurableSet Δ → (F Δ).IsPositive) ∧ F Set.univ = 1 ∧
        ∀ (Δ : ℕ → Set Ω), (∀ n, MeasurableSet (Δ n)) → Pairwise (Disjoint on Δ) →
          HasSum (fun n ↦ ContinuousLinearMapWOT.ofCLM (F (Δ n)))
            (ContinuousLinearMapWOT.ofCLM (F (⋃ n, Δ n)))) := by rfl

@[simp]
theorem isNormalizedPOVM_iff {F : Set Ω → (H →L[𝕜] H)} :
    IsNormalizedPOVM F ↔
      (∀ Δ, MeasurableSet Δ → (F Δ).IsPositive) ∧ F Set.univ = 1 ∧
        ∀ (Δ : ℕ → Set Ω), (∀ n, MeasurableSet (Δ n)) → Pairwise (Disjoint on Δ) →
          HasSum (fun n ↦ ContinuousLinearMapWOT.ofCLM (F (Δ n)))
            (ContinuousLinearMapWOT.ofCLM (F (⋃ n, Δ n))) := by rfl

theorem IsNormalizedPOVM.isPositive {F : Set Ω → (H →L[𝕜] H)} (hF : IsNormalizedPOVM F)
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) : (F Δ).IsPositive := hF.1 Δ hΔ

theorem IsNormalizedPOVM.univ {F : Set Ω → (H →L[𝕜] H)} (hF : IsNormalizedPOVM F) :
    F Set.univ = 1 := hF.2.1

theorem IsNormalizedPOVM.hasSum {F : Set Ω → (H →L[𝕜] H)} (hF : IsNormalizedPOVM F)
    {Δ : ℕ → Set Ω} (hΔ : ∀ n, MeasurableSet (Δ n)) (hdisj : Pairwise (Disjoint on Δ)) :
    HasSum (fun n ↦ ContinuousLinearMapWOT.ofCLM (F (Δ n)))
      (ContinuousLinearMapWOT.ofCLM (F (⋃ n, Δ n))) := hF.2.2 Δ hΔ hdisj

/-- A Projection-Valued Measure (PVM): a normalized POVM whose values are projections. -/
def IsPVM (F : Set Ω → (H →L[𝕜] H)) : Prop :=
  IsNormalizedPOVM F ∧ ∀ Δ, MeasurableSet Δ → IsIdempotentElem (F Δ)

theorem isPVM_def (F : Set Ω → (H →L[𝕜] H)) :
    IsPVM F = (IsNormalizedPOVM F ∧ ∀ Δ, MeasurableSet Δ → IsIdempotentElem (F Δ)) := by rfl

@[simp]
theorem isPVM_iff {F : Set Ω → (H →L[𝕜] H)} :
    IsPVM F ↔ IsNormalizedPOVM F ∧ ∀ Δ, MeasurableSet Δ → IsIdempotentElem (F Δ) := by rfl

variable [CompleteSpace H]

lemma wot_hasSum_iff_inner {f : ℕ → H →L[𝕜] H} {L : H →L[𝕜] H} :
    HasSum (fun n ↦ ContinuousLinearMapWOT.ofCLM (f n)) (ContinuousLinearMapWOT.ofCLM L) ↔
      ∀ ψ ξ : H, HasSum (fun n ↦ ⟪ψ, f n ξ⟫_𝕜) ⟪ψ, L ξ⟫_𝕜 := by
  simp only [HasSum, ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
  have hsum : ∀ (s : Finset ℕ) (x y : H),
      ⟪y, (∑ n ∈ s, ContinuousLinearMapWOT.ofCLM (f n)) x⟫_𝕜 =
        ∑ n ∈ s, ⟪y, f n x⟫_𝕜 := by
    intro s x y
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ContinuousLinearMapWOT.add_apply,
        ContinuousLinearMapWOT.ofCLM_apply, inner_add_right, ih]
  simp only [hsum, ContinuousLinearMapWOT.ofCLM_apply]
  exact ⟨fun h ψ ξ ↦ h ξ ψ, fun h ξ ψ ↦ h ψ ξ⟩

theorem IsNormalizedPOVM.hasSum_inner {F : Set Ω → (H →L[𝕜] H)} (hF : IsNormalizedPOVM F)
    {Δ : ℕ → Set Ω} (hΔ : ∀ n, MeasurableSet (Δ n)) (hdisj : Pairwise (Disjoint on Δ))
    (ψ ξ : H) :
    HasSum (fun n ↦ ⟪ψ, F (Δ n) ξ⟫_𝕜) ⟪ψ, F (⋃ n, Δ n) ξ⟫_𝕜 :=
  wot_hasSum_iff_inner.mp (hF.2.2 Δ hΔ hdisj) ψ ξ

theorem IsNormalizedPOVM.op_empty {F : Set Ω → (H →L[𝕜] H)} (hF : IsNormalizedPOVM F) :
    F ∅ = 0 := by
  have h0 := hF.hasSum_inner (fun _ ↦ MeasurableSet.empty) (fun _ _ _ ↦ disjoint_empty _)
  simp only [iUnion_empty] at h0
  have hre : ∀ x : H, RCLike.re ⟪x, F ∅ x⟫_𝕜 = 0 := by
    intro x
    have hs := RCLike.reCLM.hasSum (h0 x x)
    by_contra hne
    have hpos : 0 < RCLike.re ⟪x, F ∅ x⟫_𝕜 :=
      lt_of_le_of_ne ((hF.1 ∅ MeasurableSet.empty).re_inner_nonneg_right x) (Ne.symm hne)
    have ht : Tendsto (fun n : ℕ ↦ ∑ _ ∈ Finset.range n, RCLike.re ⟪x, F ∅ x⟫_𝕜)
        atTop (𝓝 (RCLike.re ⟪x, F ∅ x⟫_𝕜)) := by
      simpa [RCLike.reCLM_apply] using hs.tendsto_sum_nat
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at ht
    exact not_tendsto_atTop_of_tendsto_nhds ht
      (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)
  ext x
  have hsq : ‖F ∅ x‖ ^ 2 = 0 := by
    have hcs := (hF.1 ∅ MeasurableSet.empty).re_inner_sq_le_mul x (F ∅ x)
    have hl : RCLike.re ⟪F ∅ x, x⟫_𝕜 = 0 := by
      rw [(hF.1 ∅ MeasurableSet.empty).inner_left_eq_inner_right]; exact hre x
    have hr : RCLike.re ⟪F ∅ x, F ∅ x⟫_𝕜 = ‖F ∅ x‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [hl, hr, zero_mul] at hcs
    exact le_antisymm (by nlinarith) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Bridge from `OperatorDilation.PosOpValMeasure` over `ℂ` to `IsNormalizedPOVM`. -/
theorem posOpValMeasure_isNormalizedPOVM {Hℂ : Type*} [NormedAddCommGroup Hℂ]
    [InnerProductSpace ℂ Hℂ] [CompleteSpace Hℂ] (Q : OperatorDilation.PosOpValMeasure Ω Hℂ) :
    IsNormalizedPOVM (𝕜 := ℂ) (H := Hℂ)
      (fun Δ ↦ by classical exact if h : MeasurableSet Δ then Q.op Δ h else 0) := by
  classical
  refine ⟨fun Δ hΔ ↦ ?_, ?_, fun Δ hΔ hdisj ↦ wot_hasSum_iff_inner.mpr fun ψ ξ ↦ ?_⟩
  · simpa [hΔ] using Q.isPositive_op Δ hΔ
  · simp [Q.op_univ]; rfl
  · simpa [hΔ _, MeasurableSet.iUnion hΔ] using
      Q.hasSum_inner_op_of_pairwise_disjoint hΔ hdisj ψ ξ

/-- A trace-class density operator (quantum state) in `S(H)`: trace-class, positive, and unit
trace. -/
def IsDensityOperator (ρ : H →L[𝕜] H) : Prop :=
  ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule ∧
    ρ.IsPositive ∧ ρ.operatorTrace = 1

theorem isDensityOperator_def (ρ : H →L[𝕜] H) :
    IsDensityOperator ρ =
      (ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule ∧
        ρ.IsPositive ∧ ρ.operatorTrace = 1) := by rfl

@[simp]
theorem isDensityOperator_iff {ρ : H →L[𝕜] H} :
    IsDensityOperator ρ ↔
      ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule ∧
        ρ.IsPositive ∧ ρ.operatorTrace = 1 := by rfl

theorem IsDensityOperator.mem_traceClass {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ) :
    ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule := hρ.1

theorem IsDensityOperator.isPositive {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ) :
    ρ.IsPositive := hρ.2.1

theorem IsDensityOperator.operatorTrace {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ) :
    ρ.operatorTrace = 1 := hρ.2.2

theorem isDensityOperator_convexCombo {ρ₁ ρ₂ : H →L[𝕜] H} (hρ₁ : IsDensityOperator ρ₁)
    (hρ₂ : IsDensityOperator ρ₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsDensityOperator ((a : 𝕜) • ρ₁ + (b : 𝕜) • ρ₂) := by
  have haK : (0 : 𝕜) ≤ (a : 𝕜) := by simp [ha]
  have hbK : (0 : 𝕜) ≤ (b : 𝕜) := by simp [hb]
  have hmem1 := Submodule.smul_mem _ (a : 𝕜) hρ₁.1
  have hmem2 := Submodule.smul_mem _ (b : 𝕜) hρ₂.1
  refine ⟨Submodule.add_mem _ hmem1 hmem2,
    (hρ₁.2.1.smul_of_nonneg haK).add (hρ₂.2.1.smul_of_nonneg hbK), ?_⟩
  let b₀ := (exists_hilbertBasis 𝕜 H).choose_spec.choose
  have hs1 := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hmem1 b₀
  have hs2 := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hmem2 b₀
  rw [ContinuousLinearMap.operatorTrace_add hs1 hs2,
    ContinuousLinearMap.operatorTrace_smul, ContinuousLinearMap.operatorTrace_smul,
    hρ₁.2.2, hρ₂.2.2, mul_one, mul_one, ← RCLike.ofReal_add, hab, RCLike.ofReal_one]

/-- The space of quantum states `S(H)` is convex. -/
theorem convex_setOf_isDensityOperator [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] :
    Convex ℝ {ρ : H →L[𝕜] H | IsDensityOperator ρ} := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab
  have h1 : (a : ℝ) • ρ₁ = (a : 𝕜) • ρ₁ := by ext x; simp
  have h2 : (b : ℝ) • ρ₂ = (b : 𝕜) • ρ₂ := by ext x; simp
  change IsDensityOperator ((a : ℝ) • ρ₁ + (b : ℝ) • ρ₂)
  rw [h1, h2]
  exact isDensityOperator_convexCombo hρ₁ hρ₂ ha hb hab

private lemma trace_comp_eq_conj_posSqrt {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ)
    (A : H →L[𝕜] H) :
    (ρ ∘L A).operatorTrace = (ρ.posSqrt ∘L A ∘L ρ.posSqrt).operatorTrace := by
  have hρ0 : 0 ≤ ρ := ContinuousLinearMap.nonneg_iff_isPositive.mpr hρ.2.1
  have hHS := hρ.2.1.isHilbertSchmidt_posSqrt hρ.1
  have hcomm := (hHS.comp_right A).operatorTrace_comp_comm hHS
  calc (ρ ∘L A).operatorTrace
      = ((ρ.posSqrt ∘L ρ.posSqrt) ∘L A).operatorTrace := by
        rw [ContinuousLinearMap.posSqrt_comp_posSqrt hρ0]
    _ = (ρ.posSqrt ∘L (ρ.posSqrt ∘L A)).operatorTrace := by rw [ContinuousLinearMap.comp_assoc]
    _ = ((ρ.posSqrt ∘L A) ∘L ρ.posSqrt).operatorTrace := hcomm.symm
    _ = (ρ.posSqrt ∘L A ∘L ρ.posSqrt).operatorTrace := by rw [ContinuousLinearMap.comp_assoc]

lemma holevo_nonneg {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ)
    {A : H →L[𝕜] H} (hA : A.IsPositive) : 0 ≤ RCLike.re (ρ ∘L A).operatorTrace := by
  rw [trace_comp_eq_conj_posSqrt hρ A]
  have hpos : (ρ.posSqrt ∘L A ∘L ρ.posSqrt).IsPositive := by
    simpa [ContinuousLinearMap.adjoint_posSqrt] using hA.conj_adjoint ρ.posSqrt
  exact hpos.re_operatorTrace_nonneg

private lemma holevo_hasSum {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ)
    {F : Set Ω → (H →L[𝕜] H)} (hF : IsNormalizedPOVM F)
    {Δ : ℕ → Set Ω} (hΔ : ∀ n, MeasurableSet (Δ n)) (hdisj : Pairwise (Disjoint on Δ)) :
    HasSum (fun n ↦ RCLike.re (ρ ∘L F (Δ n)).operatorTrace)
      (RCLike.re (ρ ∘L F (⋃ n, Δ n)).operatorTrace) := by
  have hρ0 : 0 ≤ ρ := ContinuousLinearMap.nonneg_iff_isPositive.mpr hρ.2.1
  let U := ⋃ n, Δ n
  have hU : MeasurableSet U := MeasurableSet.iUnion hΔ
  let S : ℕ → H →L[𝕜] H := fun n ↦ ∑ k ∈ Finset.range n, F (Δ k)
  let R : ℕ → H →L[𝕜] H := fun n ↦ ρ.posSqrt ∘L (F U - S n) ∘L ρ.posSqrt
  have hpos_sub : ∀ n, (F U - S n).IsPositive := by
    intro n
    refine ContinuousLinearMap.isPositive_def'.mpr ⟨?_, fun x ↦ ?_⟩
    · exact (hF.1 U hU).isSelfAdjoint.sub
        (ContinuousLinearMap.isPositive_sum _ fun k _ ↦ hF.1 (Δ k) (hΔ k)).isSelfAdjoint
    · have hs := RCLike.reCLM.hasSum (hF.hasSum_inner hΔ hdisj x x)
      have hnn : ∀ k, 0 ≤ RCLike.re ⟪x, F (Δ k) x⟫_𝕜 := fun k ↦
        (hF.1 (Δ k) (hΔ k)).re_inner_nonneg_right x
      have hts : (∑' k, RCLike.re ⟪x, F (Δ k) x⟫_𝕜) = RCLike.re ⟪x, F U x⟫_𝕜 := by
        simpa [RCLike.reCLM_apply] using hs.tsum_eq
      have hs_summ : Summable fun k ↦ RCLike.re ⟪x, F (Δ k) x⟫_𝕜 := by
        simpa [RCLike.reCLM_apply] using hs.summable
      have hle := hs_summ.sum_le_tsum (Finset.range n) (fun k _ ↦ hnn k)
      rw [hts] at hle
      have hsub : RCLike.re ⟪(F U - S n) x, x⟫_𝕜 =
          RCLike.re ⟪x, F U x⟫_𝕜 - ∑ k ∈ Finset.range n, RCLike.re ⟪x, F (Δ k) x⟫_𝕜 := by
        have hS_apply : S n x = ∑ k ∈ Finset.range n, F (Δ k) x := by simp [S]
        rw [sub_apply, hS_apply, inner_sub_left, map_sub, sum_inner, map_sum,
          (hF.1 U hU).inner_left_eq_inner_right]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦
          congrArg RCLike.re ((hF.1 (Δ k) (hΔ k)).inner_left_eq_inner_right x x)
      change 0 ≤ RCLike.re ⟪(F U - S n) x, x⟫_𝕜
      linarith
  have hpos_R : ∀ n, (R n).IsPositive := fun n ↦ by
    simpa [R, ContinuousLinearMap.adjoint_posSqrt] using (hpos_sub n).conj_adjoint ρ.posSqrt
  have hle_R0 : ∀ n, R n ≤ R 0 := fun n ↦ by
    rw [ContinuousLinearMap.le_def]
    have hdiff : R 0 - R n = ρ.posSqrt ∘L S n ∘L ρ.posSqrt := by
      simp only [R, S, Finset.range_zero, Finset.sum_empty, sub_zero]
      ext x; simp
    rw [hdiff]
    simpa [ContinuousLinearMap.adjoint_posSqrt] using
      (ContinuousLinearMap.isPositive_sum _ fun k _ ↦ hF.1 (Δ k) (hΔ k)).conj_adjoint ρ.posSqrt
  let b₀ := (exists_hilbertBasis 𝕜 H).choose_spec.choose
  have hR0_mem : R 0 ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule := by
    simpa [R, S] using ContinuousLinearMap.posSqrt_comp_comp_posSqrt_mem_traceClass hρ0 hρ.1 (F U)
  have hsum0 := ContinuousLinearMap.summable_re_inner_of_mem_traceClass hR0_mem b₀
  have hlim_diag : ∀ i, Tendsto (fun n ↦ RCLike.re ⟪b₀ i, R n (b₀ i)⟫_𝕜) atTop (𝓝 0) := by
    intro i
    have hs : HasSum (fun n ↦ RCLike.re ⟪ρ.posSqrt (b₀ i), F (Δ n) (ρ.posSqrt (b₀ i))⟫_𝕜)
        (RCLike.re ⟪ρ.posSqrt (b₀ i), F U (ρ.posSqrt (b₀ i))⟫_𝕜) := by
      simpa [RCLike.reCLM_apply] using
        RCLike.reCLM.hasSum (hF.hasSum_inner hΔ hdisj (ρ.posSqrt (b₀ i)) (ρ.posSqrt (b₀ i)))
    have heq : (fun n ↦ RCLike.re ⟪b₀ i, R n (b₀ i)⟫_𝕜) =
        fun n ↦ RCLike.re ⟪ρ.posSqrt (b₀ i), F U (ρ.posSqrt (b₀ i))⟫_𝕜 -
          ∑ k ∈ Finset.range n,
            RCLike.re ⟪ρ.posSqrt (b₀ i), F (Δ k) (ρ.posSqrt (b₀ i))⟫_𝕜 := by
      ext n
      simp only [R, S, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left ρ.posSqrt, ContinuousLinearMap.adjoint_posSqrt,
        sub_apply, FunLike.coe_sum, Finset.sum_apply, inner_sub_right, inner_sum, map_sub,
        map_sum]
    rw [heq]
    have ht := (tendsto_const_nhds (x :=
      RCLike.re ⟪ρ.posSqrt (b₀ i), F U (ρ.posSqrt (b₀ i))⟫_𝕜)).sub hs.tendsto_sum_nat
    simpa [sub_self] using ht
  have hbound : ∀ᶠ n in atTop, ∀ i,
      ‖RCLike.re ⟪b₀ i, R n (b₀ i)⟫_𝕜‖ ≤ RCLike.re ⟪b₀ i, R 0 (b₀ i)⟫_𝕜 := by
    refine Eventually.of_forall fun n i ↦ ?_
    have hnn := (hpos_R n).re_inner_self_nonneg (b₀ i)
    have hsub := (ContinuousLinearMap.le_def.mp (hle_R0 n)).re_inner_self_nonneg (b₀ i)
    simp only [sub_apply, inner_sub_right, map_sub, sub_nonneg] at hsub
    rwa [Real.norm_of_nonneg hnn]
  have hlim_tr : Tendsto (fun n ↦ RCLike.re (R n).operatorTrace) atTop (𝓝 0) := by
    have hlim := tendsto_tsum_of_dominated_convergence hsum0 hlim_diag hbound
    rw [tsum_zero] at hlim
    exact hlim.congr fun n ↦ (hpos_R n).tsum_re_inner_eq_re_operatorTrace b₀
  have hR_tr : ∀ n, RCLike.re (R n).operatorTrace =
      RCLike.re (ρ ∘L F U).operatorTrace -
        ∑ k ∈ Finset.range n, RCLike.re (ρ ∘L F (Δ k)).operatorTrace := by
    intro n
    have hdecomp : R n = (ρ.posSqrt ∘L F U ∘L ρ.posSqrt) -
        ∑ k ∈ Finset.range n, (ρ.posSqrt ∘L F (Δ k) ∘L ρ.posSqrt) := by
      ext x
      simp [R, S, ContinuousLinearMap.comp_apply, map_sum]
    have hUm := ContinuousLinearMap.posSqrt_comp_comp_posSqrt_mem_traceClass hρ0 hρ.1 (F U)
    have hkm : ∀ k, (ρ.posSqrt ∘L F (Δ k) ∘L ρ.posSqrt) ∈
        ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
      fun k ↦ ContinuousLinearMap.posSqrt_comp_comp_posSqrt_mem_traceClass hρ0 hρ.1 (F (Δ k))
    have hs_sum : ∑ k ∈ Finset.range n, (ρ.posSqrt ∘L F (Δ k) ∘L ρ.posSqrt) ∈
        ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
      Submodule.sum_mem _ fun k _ ↦ hkm k
    have hsub_tr : (R n).operatorTrace = (ρ.posSqrt ∘L F U ∘L ρ.posSqrt).operatorTrace -
        (∑ k ∈ Finset.range n, (ρ.posSqrt ∘L F (Δ k) ∘L ρ.posSqrt)).operatorTrace := by
      rw [hdecomp, sub_eq_add_neg, ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hUm
        (Submodule.neg_mem _ hs_sum), ContinuousLinearMap.operatorTrace_neg, sub_eq_add_neg]
    have hfin_tr : (∑ k ∈ Finset.range n, (ρ.posSqrt ∘L F (Δ k) ∘L ρ.posSqrt)).operatorTrace =
        ∑ k ∈ Finset.range n, (ρ.posSqrt ∘L F (Δ k) ∘L ρ.posSqrt).operatorTrace :=
      ContinuousLinearMap.operatorTrace_finset_sum fun k _ ↦
        ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass (hkm k) b₀
    rw [hsub_tr, hfin_tr, map_sub, map_sum, ← trace_comp_eq_conj_posSqrt hρ (F U)]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← trace_comp_eq_conj_posSqrt hρ (F (Δ k))]
  have hsum_tend : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, RCLike.re (ρ ∘L F (Δ k)).operatorTrace)
      atTop (𝓝 (RCLike.re (ρ ∘L F U).operatorTrace)) := by
    have h := tendsto_const_nhds (x := RCLike.re (ρ ∘L F U).operatorTrace) |>.sub hlim_tr
    simp only [sub_zero] at h
    exact h.congr fun n ↦ by rw [hR_tr n]; ring
  have hsumm : Summable fun k ↦ RCLike.re (ρ ∘L F (Δ k)).operatorTrace :=
    summable_of_sum_range_le (fun k ↦ holevo_nonneg hρ (hF.1 (Δ k) (hΔ k))) fun n ↦ by
      have hsub := (hpos_R n).re_operatorTrace_nonneg
      rw [hR_tr n] at hsub
      linarith
  exact hsumm.hasSum_iff_tendsto_nat.mpr hsum_tend

/-- The Holevo probability measure `μ_ρ(Δ) = Re Tr(ρ F(Δ))` induced by a trace-class density
operator `ρ` and a normalized POVM `F`. -/
noncomputable def holevoMeasure {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ)
    {F : Set Ω → (H →L[𝕜] H)} (hF : IsNormalizedPOVM F) : Measure Ω :=
  Measure.ofMeasurable
    (fun Δ _ ↦ ENNReal.ofReal (RCLike.re (ρ ∘L F Δ).operatorTrace))
    (by simp [hF.op_empty])
    (fun Δ hΔ hdisj ↦ by
      have hs := holevo_hasSum hρ hF hΔ hdisj
      rw [← hs.tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun n ↦ holevo_nonneg hρ (hF.1 (Δ n) (hΔ n)))
        hs.summable)

@[simp]
theorem holevoMeasure_apply {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ)
    {F : Set Ω → (H →L[𝕜] H)} (hF : IsNormalizedPOVM F) {Δ : Set Ω} (hΔ : MeasurableSet Δ) :
    holevoMeasure hρ hF Δ = ENNReal.ofReal (RCLike.re (ρ ∘L F Δ).operatorTrace) :=
  Measure.ofMeasurable_apply Δ hΔ

theorem holevoMeasure_real_apply {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ)
    {F : Set Ω → (H →L[𝕜] H)} (hF : IsNormalizedPOVM F) {Δ : Set Ω} (hΔ : MeasurableSet Δ) :
    (holevoMeasure hρ hF).real Δ = RCLike.re (ρ ∘L F Δ).operatorTrace := by
  rw [measureReal_def, holevoMeasure_apply hρ hF hΔ,
    ENNReal.toReal_ofReal (holevo_nonneg hρ (hF.1 Δ hΔ))]

/-- The Holevo measure of any density operator and normalized POVM is a probability measure. -/
theorem isProbabilityMeasure_holevoMeasure {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ)
    {F : Set Ω → (H →L[𝕜] H)} (hF : IsNormalizedPOVM F) :
    IsProbabilityMeasure (holevoMeasure hρ hF) := by
  refine ⟨?_⟩
  rw [holevoMeasure_apply hρ hF MeasurableSet.univ, hF.2.1]
  have h1 : ρ ∘L (1 : H →L[𝕜] H) = ρ := by ext x; simp
  rw [h1, hρ.2.2, RCLike.one_re, ENNReal.ofReal_one]

/-- Affinity of `holevoMeasure` in the density operator `ρ`. -/
theorem holevoMeasure_convex {ρ₁ ρ₂ : H →L[𝕜] H} (hρ₁ : IsDensityOperator ρ₁)
    (hρ₂ : IsDensityOperator ρ₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {F : Set Ω → (H →L[𝕜] H)} (hF : IsNormalizedPOVM F) {Δ : Set Ω} (hΔ : MeasurableSet Δ) :
    (holevoMeasure (isDensityOperator_convexCombo hρ₁ hρ₂ ha hb hab) hF).real Δ =
      a * (holevoMeasure hρ₁ hF).real Δ + b * (holevoMeasure hρ₂ hF).real Δ := by
  rw [holevoMeasure_real_apply _ hF hΔ, holevoMeasure_real_apply hρ₁ hF hΔ,
    holevoMeasure_real_apply hρ₂ hF hΔ]
  have hcomp : (((a : 𝕜) • ρ₁ + (b : 𝕜) • ρ₂) ∘L F Δ) =
      (a : 𝕜) • (ρ₁ ∘L F Δ) + (b : 𝕜) • (ρ₂ ∘L F Δ) := by ext x; simp
  have hρ₁_nucl : ρ₁.nuclearENorm < ∞ :=
    (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top).mp
      ((TauCeti.mem_nuclearOperators_iff_mem_traceClass).mpr hρ₁.1)
  have hρ₂_nucl : ρ₂.nuclearENorm < ∞ :=
    (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top).mp
      ((TauCeti.mem_nuclearOperators_iff_mem_traceClass).mpr hρ₂.1)
  have hm1 := Submodule.smul_mem _ (a : 𝕜)
    (ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hρ₁_nucl (F Δ))
  have hm2 := Submodule.smul_mem _ (b : 𝕜)
    (ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hρ₂_nucl (F Δ))
  rw [hcomp, ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hm1 hm2,
    ContinuousLinearMap.operatorTrace_smul, ContinuousLinearMap.operatorTrace_smul,
    map_add, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul]

/-- Injectivity of the Holevo map: two normalized POVMs inducing the same probability measures
on all density operators agree on every measurable set. -/
theorem holevoMeasure_injective {F₁ F₂ : Set Ω → (H →L[𝕜] H)}
    (hF₁ : IsNormalizedPOVM F₁) (hF₂ : IsNormalizedPOVM F₂)
    (heq : ∀ (ρ : H →L[𝕜] H) (hρ : IsDensityOperator ρ),
      holevoMeasure hρ hF₁ = holevoMeasure hρ hF₂) :
    ∀ Δ, MeasurableSet Δ → F₁ Δ = F₂ Δ := by
  intro Δ hΔ
  have hdiag : ∀ x : H, RCLike.re ⟪x, (F₁ Δ - F₂ Δ) x⟫_𝕜 = 0 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · let u : H := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      let ρ := InnerProductSpace.rankOne 𝕜 u u
      have hρ : IsDensityOperator ρ := by
        refine ⟨ContinuousLinearMap.rankOne_mem_traceClass u u,
          InnerProductSpace.isPositive_rankOne_self u, ?_⟩
        rw [ContinuousLinearMap.operatorTrace_rankOne, inner_self_eq_norm_sq_to_K, hu_norm]
        simp
      have hmeas := heq ρ hρ
      have hval1 : (holevoMeasure hρ hF₁).real Δ = RCLike.re ⟪u, F₁ Δ u⟫_𝕜 := by
        rw [holevoMeasure_real_apply hρ hF₁ hΔ]
        have hc : ρ ∘L F₁ Δ =
            InnerProductSpace.rankOne 𝕜 u (ContinuousLinearMap.adjoint (F₁ Δ) u) := by
          ext y; simp [ρ, InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left]
        rw [hc, ContinuousLinearMap.operatorTrace_rankOne,
          ContinuousLinearMap.adjoint_inner_left]
      have hval2 : (holevoMeasure hρ hF₂).real Δ = RCLike.re ⟪u, F₂ Δ u⟫_𝕜 := by
        rw [holevoMeasure_real_apply hρ hF₂ hΔ]
        have hc : ρ ∘L F₂ Δ =
            InnerProductSpace.rankOne 𝕜 u (ContinuousLinearMap.adjoint (F₂ Δ) u) := by
          ext y; simp [ρ, InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left]
        rw [hc, ContinuousLinearMap.operatorTrace_rankOne,
          ContinuousLinearMap.adjoint_inner_left]
      have hu_eq : RCLike.re ⟪u, F₁ Δ u⟫_𝕜 = RCLike.re ⟪u, F₂ Δ u⟫_𝕜 := by
        rw [← hval1, ← hval2, hmeas]
      have hxu : x = ((‖x‖ : ℝ) : 𝕜) • u := by
        simp only [u, smul_smul]
        rw [← RCLike.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), RCLike.ofReal_one,
          one_smul]
      rw [hxu]
      simp only [sub_apply, map_smul, inner_smul_left, inner_smul_right,
        inner_sub_right, RCLike.conj_ofReal, ← mul_sub, RCLike.re_ofReal_mul, map_sub]
      rw [sub_eq_zero.mpr hu_eq, mul_zero, mul_zero]
  have hsymm : ((F₁ Δ - F₂ Δ : H →L[𝕜] H) : H →ₗ[𝕜] H).IsSymmetric :=
    (hF₁.1 Δ hΔ).isSymmetric.sub (hF₂.1 Δ hΔ).isSymmetric
  have hre_xy : ∀ x y : H, RCLike.re ⟪x, (F₁ Δ - F₂ Δ) y⟫_𝕜 = 0 := by
    intro x y
    have hyx : RCLike.re ⟪y, (F₁ Δ - F₂ Δ) x⟫_𝕜 = RCLike.re ⟪x, (F₁ Δ - F₂ Δ) y⟫_𝕜 := by
      have hs : (F₁ Δ - F₂ Δ) y = ((F₁ Δ - F₂ Δ : H →L[𝕜] H) : H →ₗ[𝕜] H) y := rfl
      have hsx : (F₁ Δ - F₂ Δ) x = ((F₁ Δ - F₂ Δ : H →L[𝕜] H) : H →ₗ[𝕜] H) x := rfl
      rw [hsx, ← hsymm y x, ← hs, ← inner_conj_symm, RCLike.conj_re]
    have h4 : 4 * RCLike.re ⟪x, (F₁ Δ - F₂ Δ) y⟫_𝕜 =
        RCLike.re ⟪x + y, (F₁ Δ - F₂ Δ) (x + y)⟫_𝕜 -
          RCLike.re ⟪x - y, (F₁ Δ - F₂ Δ) (x - y)⟫_𝕜 := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right]
      linarith [hyx]
    rw [hdiag (x + y), hdiag (x - y), sub_zero] at h4
    linarith
  have hzero : F₁ Δ - F₂ Δ = 0 := by
    ext x
    have hsq : ‖(F₁ Δ - F₂ Δ) x‖ ^ 2 = 0 := by
      have h := hre_xy ((F₁ Δ - F₂ Δ) x) x
      rwa [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact sub_eq_zero.mp hzero

end OperatorPOVM

section MatrixHolevoBijection

variable {Ω m 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]

/-- A matrix-valued normalized POVM on the measurable sets of `Ω`. -/
def IsMatrixPOVM [DecidableEq m] (F : Set Ω → Matrix m m 𝕜) : Prop :=
  (∀ Δ, MeasurableSet Δ → (F Δ).PosSemidef) ∧
    F Set.univ = 1 ∧
    ∀ (Δ : ℕ → Set Ω), (∀ n, MeasurableSet (Δ n)) → Pairwise (Disjoint on Δ) →
      HasSum (fun n ↦ F (Δ n)) (F (⋃ n, Δ n))

theorem isMatrixPOVM_def [DecidableEq m] (F : Set Ω → Matrix m m 𝕜) :
    IsMatrixPOVM F =
      ((∀ Δ, MeasurableSet Δ → (F Δ).PosSemidef) ∧ F Set.univ = 1 ∧
        ∀ (Δ : ℕ → Set Ω), (∀ n, MeasurableSet (Δ n)) → Pairwise (Disjoint on Δ) →
          HasSum (fun n ↦ F (Δ n)) (F (⋃ n, Δ n))) := by rfl

@[simp]
theorem isMatrixPOVM_iff [DecidableEq m] {F : Set Ω → Matrix m m 𝕜} :
    IsMatrixPOVM F ↔
      (∀ Δ, MeasurableSet Δ → (F Δ).PosSemidef) ∧ F Set.univ = 1 ∧
        ∀ (Δ : ℕ → Set Ω), (∀ n, MeasurableSet (Δ n)) → Pairwise (Disjoint on Δ) →
          HasSum (fun n ↦ F (Δ n)) (F (⋃ n, Δ n)) := by rfl

theorem IsMatrixPOVM.posSemidef [DecidableEq m] {F : Set Ω → Matrix m m 𝕜}
    (hF : IsMatrixPOVM F) {Δ : Set Ω} (hΔ : MeasurableSet Δ) : (F Δ).PosSemidef := hF.1 Δ hΔ

theorem IsMatrixPOVM.univ [DecidableEq m] {F : Set Ω → Matrix m m 𝕜} (hF : IsMatrixPOVM F) :
    F Set.univ = 1 := hF.2.1

theorem IsMatrixPOVM.hasSum [DecidableEq m] {F : Set Ω → Matrix m m 𝕜} (hF : IsMatrixPOVM F)
    {Δ : ℕ → Set Ω} (hΔ : ∀ n, MeasurableSet (Δ n)) (hdisj : Pairwise (Disjoint on Δ)) :
    HasSum (fun n ↦ F (Δ n)) (F (⋃ n, Δ n)) := hF.2.2 Δ hΔ hdisj

/-- An affine map from density matrices to probability measures on `Ω`. -/
def IsAffineStateMeasure [Fintype m]
    (Φ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix} → Measure Ω) : Prop :=
  (∀ ρ, IsProbabilityMeasure (Φ ρ)) ∧
    ∀ (ρ₁ ρ₂ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix}) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
      (Δ : Set Ω), MeasurableSet Δ →
        (Φ ⟨(1 - t) • ρ₁.1 + t • ρ₂.1,
          Matrix.convex_setOf_isDensityMatrix ρ₁.2 ρ₂.2 (sub_nonneg.mpr ht1) ht0
            (sub_add_cancel 1 t)⟩).real Δ =
          (1 - t) * (Φ ρ₁).real Δ + t * (Φ ρ₂).real Δ

theorem isAffineStateMeasure_def [Fintype m]
    (Φ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix} → Measure Ω) :
    IsAffineStateMeasure Φ =
      ((∀ ρ, IsProbabilityMeasure (Φ ρ)) ∧
        ∀ (ρ₁ ρ₂ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix}) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
          (Δ : Set Ω), MeasurableSet Δ →
            (Φ ⟨(1 - t) • ρ₁.1 + t • ρ₂.1,
              Matrix.convex_setOf_isDensityMatrix ρ₁.2 ρ₂.2 (sub_nonneg.mpr ht1) ht0
                (sub_add_cancel 1 t)⟩).real Δ =
              (1 - t) * (Φ ρ₁).real Δ + t * (Φ ρ₂).real Δ) := by rfl

@[simp]
theorem isAffineStateMeasure_iff [Fintype m]
    {Φ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix} → Measure Ω} :
    IsAffineStateMeasure Φ ↔
      (∀ ρ, IsProbabilityMeasure (Φ ρ)) ∧
        ∀ (ρ₁ ρ₂ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix}) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
          (Δ : Set Ω), MeasurableSet Δ →
            (Φ ⟨(1 - t) • ρ₁.1 + t • ρ₂.1,
              Matrix.convex_setOf_isDensityMatrix ρ₁.2 ρ₂.2 (sub_nonneg.mpr ht1) ht0
                (sub_add_cancel 1 t)⟩).real Δ =
              (1 - t) * (Φ ρ₁).real Δ + t * (Φ ρ₂).real Δ := by rfl

theorem IsAffineStateMeasure.isProbabilityMeasure [Fintype m]
    {Φ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix} → Measure Ω}
    (hΦ : IsAffineStateMeasure Φ) (ρ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix}) :
    IsProbabilityMeasure (Φ ρ) := hΦ.1 ρ

theorem IsAffineStateMeasure.affine [Fintype m]
    {Φ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix} → Measure Ω}
    (hΦ : IsAffineStateMeasure Φ) (ρ₁ ρ₂ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix})
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {Δ : Set Ω} (hΔ : MeasurableSet Δ) :
    (Φ ⟨(1 - t) • ρ₁.1 + t • ρ₂.1,
      Matrix.convex_setOf_isDensityMatrix ρ₁.2 ρ₂.2 (sub_nonneg.mpr ht1) ht0
        (sub_add_cancel 1 t)⟩).real Δ =
      (1 - t) * (Φ ρ₁).real Δ + t * (Φ ρ₂).real Δ := hΦ.2 ρ₁ ρ₂ t ht0 ht1 Δ hΔ

lemma posSemidef_re_trace_mul_nonneg [Fintype m] {A B : Matrix m m 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ RCLike.re (A * B).trace := by
  have h := hA.re_frobenius_inner_nonneg hB
  rwa [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hA.isHermitian.eq] at h

lemma isMatrixPOVM_empty [DecidableEq m] {F : Set Ω → Matrix m m 𝕜}
    (hF : IsMatrixPOVM F) : F ∅ = 0 := by
  have h0 := hF.2.2 (fun _ ↦ ∅) (fun _ ↦ MeasurableSet.empty) (fun _ _ _ ↦ disjoint_empty _)
  simp only [iUnion_empty] at h0
  ext i j
  let eval : Matrix m m 𝕜 →L[ℝ] 𝕜 :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply j).comp (continuous_apply i) }
  exact tendsto_nhds_unique tendsto_const_nhds (eval.hasSum h0).summable.tendsto_cofinite_zero

/-- Any finite measurable partition turns an `IsMatrixPOVM` into a finite `Matrix.IsPOVM`. -/
theorem IsMatrixPOVM.isPOVM_of_partition [DecidableEq m] {F : Set Ω → Matrix m m 𝕜}
    (hF : IsMatrixPOVM F) {ι : Type*} [Fintype ι] {Δ : ι → Set Ω}
    (hΔ : ∀ i, MeasurableSet (Δ i)) (hdisj : Pairwise (Disjoint on Δ))
    (huniv : (⋃ i, Δ i) = Set.univ) :
    Matrix.IsPOVM (fun i ↦ F (Δ i)) := by
  classical
  refine Matrix.isPOVM_iff.mpr ⟨fun i ↦ hF.1 (Δ i) (hΔ i), ?_⟩
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let g : ℕ → Set Ω := fun n ↦ if h : n < Fintype.card ι then Δ (e ⟨n, h⟩) else ∅
  have hg_meas : ∀ n, MeasurableSet (g n) := fun n ↦ by
    dsimp only [g]; split_ifs; exacts [hΔ _, MeasurableSet.empty]
  have hg_disj : Pairwise (Disjoint on g) := fun a b hab ↦ by
    dsimp only [Function.onFun, g]
    split_ifs with ha hb
    · exact hdisj fun h ↦ hab (Fin.ext_iff.mp (e.injective h))
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  have hg_univ : (⋃ n, g n) = Set.univ := by
    rw [← huniv]; ext x; simp only [Set.mem_iUnion]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨(Fintype.equivFin ι i).1, ?_⟩⟩
    · dsimp only [g] at hn; split_ifs at hn with h; exacts [⟨e ⟨n, h⟩, hn⟩, hn.elim]
    · dsimp only [g]; split_ifs with h
      · simpa [e] using hi
      · exact absurd (Fintype.equivFin ι i).2 h
  have hsum := hF.2.2 g hg_meas hg_disj
  rw [hg_univ, hF.2.1] at hsum
  have hfin : ∑ k ∈ Finset.range (Fintype.card ι), F (g k) = 1 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hsum.tendsto_sum_nat
    refine Filter.eventually_atTop.mpr ⟨Fintype.card ι, fun n hn ↦ ?_⟩
    have hsub : ∑ k ∈ Finset.range (Fintype.card ι), F (g k) =
        ∑ k ∈ Finset.range n, F (g k) := by
      refine Finset.sum_subset (Finset.range_mono hn) fun k _ hk ↦ ?_
      have hk' : ¬ k < Fintype.card ι := fun h ↦ hk (Finset.mem_range.mpr h)
      have hgk : g k = ∅ := by dsimp only [g]; split_ifs; rfl
      rw [hgk]; exact isMatrixPOVM_empty hF
    exact hsub
  calc ∑ i : ι, F (Δ i)
      = ∑ k : Fin (Fintype.card ι), F (Δ (e k)) := (Equiv.sum_comp e _).symm
    _ = ∑ k ∈ Finset.range (Fintype.card ι), F (g k) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun k _ ↦ by
          have hk : (k : ℕ) < Fintype.card ι := k.2
          have hgk : g k = Δ (e k) := by dsimp only [g]; split_ifs; rfl
          rw [hgk]
    _ = 1 := hfin

/-- Every measurable value `F Δ` of a normalized matrix POVM is a `Matrix.IsEffect`. -/
theorem IsMatrixPOVM.isEffect [DecidableEq m] {F : Set Ω → Matrix m m 𝕜}
    (hF : IsMatrixPOVM F) {Δ : Set Ω} (hΔ : MeasurableSet Δ) :
    Matrix.IsEffect (F Δ) := by
  let P : Bool → Set Ω := fun b ↦ bif b then Δ else Δᶜ
  refine (hF.isPOVM_of_partition (Δ := P) (fun b ↦ by cases b <;> simp [P, hΔ, hΔ.compl])
    (fun a b hab ↦ by
      dsimp only [Function.onFun, P]
      cases a <;> cases b <;> simp only [Bool.cond_true, Bool.cond_false]
      exacts [absurd rfl hab, disjoint_compl_left, disjoint_compl_right, absurd rfl hab])
    (Set.eq_univ_of_forall fun x ↦ by
      by_cases hx : x ∈ Δ
      · exact Set.mem_iUnion.mpr ⟨true, hx⟩
      · exact Set.mem_iUnion.mpr ⟨false, hx⟩)).isEffect true

end MatrixHolevoBijection

section Witness

/-- Non-vacuity witness for operator-valued POVMs, trace-class density operators, and their
Holevo probability measures. -/
theorem exists_isNormalizedPOVM_and_isDensityOperator_witness :
    ∃ (F : Set Bool → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (ρ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (hF : IsNormalizedPOVM F) (hρ : IsDensityOperator ρ),
      IsPVM F ∧
      (holevoMeasure hρ hF).real {true} = 1 ∧ (holevoMeasure hρ hF).real {false} = 0 := by
  classical
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  let P₀ := InnerProductSpace.rankOne ℂ e₀ e₀
  let P₁ := InnerProductSpace.rankOne ℂ e₁ e₁
  let F : Set Bool → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun Δ ↦ (if true ∈ Δ then P₀ else 0) + (if false ∈ Δ then P₁ else 0)
  have hF : IsPVM F := by
    refine ⟨⟨fun Δ _ ↦ ?_, ?_, fun Δ _ hdisj ↦ wot_hasSum_iff_inner.mpr fun ψ ξ ↦ ?_⟩, fun Δ _ ↦ ?_⟩
    · refine ((?_) : (if true ∈ Δ then P₀ else 0).IsPositive).add ?_
      · split_ifs
        · exact InnerProductSpace.isPositive_rankOne_self e₀
        · exact ContinuousLinearMap.isPositive_zero
      · split_ifs
        · exact InnerProductSpace.isPositive_rankOne_self e₁
        · exact ContinuousLinearMap.isPositive_zero
    · ext x i
      fin_cases i <;>
        simp [F, P₀, P₁, e₀, e₁, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left]
    · have hsum_pt : ∀ (b : Bool) (P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
          HasSum (fun n ↦ ⟪ψ, (if b ∈ Δ n then P else 0) ξ⟫_ℂ)
            ⟪ψ, (if b ∈ ⋃ n, Δ n then P else 0) ξ⟫_ℂ := by
        intro b P
        by_cases hb : b ∈ ⋃ n, Δ n
        · rcases Set.mem_iUnion.mp hb with ⟨k, hk⟩
          have hzero : ∀ n ≠ k, ⟪ψ, (if b ∈ Δ n then P else 0) ξ⟫_ℂ = 0 := by
            intro n hn
            have hnb : b ∉ Δ n := fun h ↦ Set.disjoint_left.mp (hdisj hn) h hk
            simp [hnb]
          simpa [hb, hk] using hasSum_single k hzero
        · have hzero : ∀ n, ⟪ψ, (if b ∈ Δ n then P else 0) ξ⟫_ℂ = 0 := by
            intro n
            have hnb : b ∉ Δ n := fun h ↦ hb (Set.mem_iUnion.mpr ⟨n, h⟩)
            simp [hnb]
          simp [hb, hzero]
      simpa [F, inner_add_right] using (hsum_pt true P₀).add (hsum_pt false P₁)
    · ext x i
      fin_cases i <;> by_cases ht : true ∈ Δ <;> by_cases hf : false ∈ Δ <;>
        simp [ContinuousLinearMap.mul_def, F, P₀, P₁, e₀, e₁, ht, hf,
          InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left]
  have hρ : IsDensityOperator P₀ := by
    refine ⟨ContinuousLinearMap.rankOne_mem_traceClass e₀ e₀,
      InnerProductSpace.isPositive_rankOne_self e₀, ?_⟩
    rw [ContinuousLinearMap.operatorTrace_rankOne]
    simp [e₀]
  refine ⟨F, P₀, hF.1, hρ, hF, ?_, ?_⟩
  · rw [holevoMeasure_real_apply hρ hF.1 (MeasurableSet.singleton true)]
    have hc : P₀ ∘L F {true} = P₀ := by
      ext x i
      fin_cases i <;>
        simp [F, P₀, P₁, e₀, e₁, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left]
    rw [hc, hρ.2.2, RCLike.one_re]
  · rw [holevoMeasure_real_apply hρ hF.1 (MeasurableSet.singleton false)]
    have hc : P₀ ∘L F {false} = 0 := by
      ext x i
      fin_cases i <;>
        simp [F, P₀, P₁, e₀, e₁, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left]
    rw [hc, ContinuousLinearMap.operatorTrace_zero, map_zero]

end Witness

end Papers.arxiv_2111_11501

end
