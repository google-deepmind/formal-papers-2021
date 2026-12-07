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

public import Papers.arxiv_2111_11501.POVMsAndHolevo
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sesquilinear Form and Operator-Valued POVM Reconstruction for Holevo Maps

This module formalizes the first half of the general Hilbert-space Holevo bijection from
Section 2.1 of Beneduci, Frion, and Gazeau, *Quantum Description of Angles in the Plane*
(`arXiv:2111.11501v2`), under standard Lean axioms. Given an affine map `Φ` from trace-class
density operators `S(H)` to probability measures on `Ω`, we reconstruct a positive operator-valued
measure `holevoOp Φ` via polarization on rank-one states and the Riesz–Fréchet representation.
See `OperatorHolevo.lean` for the spectral trace-class approximation and full equivalence
`holevoOperatorEquiv`.

## Main declarations

- `IsAffineOpStateMeasure`, `isAffineOpStateMeasure_holevoMeasure`: affine maps from trace-class
  density operators `{ρ : H →L[𝕜] H // IsDensityOperator ρ}` to probability measures on `Ω`.
- `rankOneState`, `qOp`: normalized rank-one density operator and associated quadratic form.
- `holevoOp`, `holevoOp_isPositive`, `holevoOp_re_inner_self`, `holevoOp_isNormalizedPOVM`,
  `holevoOp_nonMeas`: the reconstructed normalized operator-valued POVM for any
  `IsAffineOpStateMeasure`.
- `eq_of_isSymmetric_re_inner_eq`: uniqueness of symmetric operators with equal real quadratic
  forms.

## Source correspondence

`QuantumAnglesPlane.tex` (`arXiv:2111.11501v2`), Section 2.1,
lines 258–259 (general Hilbert-space Holevo correspondence `F ↔ (ρ ↦ μ_ρ)` with
`μ_ρ(Δ) = Re Tr(ρ F(Δ))`).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2111_11501

section OperatorHolevoForm

variable {Ω 𝕜 H : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- An affine map from the convex space `S(H)` of trace-class density operators to probability
measures on `Ω` (Section 2.1). -/
def IsAffineOpStateMeasure
    (Φ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω) : Prop :=
  (∀ ρ, IsProbabilityMeasure (Φ ρ)) ∧
    ∀ (ρ₁ ρ₂ : {ρ : H →L[𝕜] H // IsDensityOperator ρ}) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
      (Δ : Set Ω), MeasurableSet Δ →
        (Φ ⟨((1 - t : ℝ) : 𝕜) • ρ₁.1 + (t : 𝕜) • ρ₂.1,
          isDensityOperator_convexCombo ρ₁.2 ρ₂.2 (sub_nonneg.mpr ht1) ht0
            (sub_add_cancel 1 t)⟩).real Δ =
          (1 - t) * (Φ ρ₁).real Δ + t * (Φ ρ₂).real Δ

theorem isAffineOpStateMeasure_def
    (Φ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω) :
    IsAffineOpStateMeasure Φ =
      ((∀ ρ, IsProbabilityMeasure (Φ ρ)) ∧
        ∀ (ρ₁ ρ₂ : {ρ : H →L[𝕜] H // IsDensityOperator ρ}) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
          (Δ : Set Ω), MeasurableSet Δ →
            (Φ ⟨((1 - t : ℝ) : 𝕜) • ρ₁.1 + (t : 𝕜) • ρ₂.1,
              isDensityOperator_convexCombo ρ₁.2 ρ₂.2 (sub_nonneg.mpr ht1) ht0
                (sub_add_cancel 1 t)⟩).real Δ =
              (1 - t) * (Φ ρ₁).real Δ + t * (Φ ρ₂).real Δ) := by rfl

@[simp]
theorem isAffineOpStateMeasure_iff
    {Φ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω} :
    IsAffineOpStateMeasure Φ ↔
      (∀ ρ, IsProbabilityMeasure (Φ ρ)) ∧
        ∀ (ρ₁ ρ₂ : {ρ : H →L[𝕜] H // IsDensityOperator ρ}) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
          (Δ : Set Ω), MeasurableSet Δ →
            (Φ ⟨((1 - t : ℝ) : 𝕜) • ρ₁.1 + (t : 𝕜) • ρ₂.1,
              isDensityOperator_convexCombo ρ₁.2 ρ₂.2 (sub_nonneg.mpr ht1) ht0
                (sub_add_cancel 1 t)⟩).real Δ =
              (1 - t) * (Φ ρ₁).real Δ + t * (Φ ρ₂).real Δ := by rfl

theorem IsAffineOpStateMeasure.isProbabilityMeasure
    {Φ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω}
    (hΦ : IsAffineOpStateMeasure Φ) (ρ : {ρ : H →L[𝕜] H // IsDensityOperator ρ}) :
    IsProbabilityMeasure (Φ ρ) := hΦ.1 ρ

theorem IsAffineOpStateMeasure.affine
    {Φ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω}
    (hΦ : IsAffineOpStateMeasure Φ) (ρ₁ ρ₂ : {ρ : H →L[𝕜] H // IsDensityOperator ρ})
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {Δ : Set Ω} (hΔ : MeasurableSet Δ) :
    (Φ ⟨((1 - t : ℝ) : 𝕜) • ρ₁.1 + (t : 𝕜) • ρ₂.1,
      isDensityOperator_convexCombo ρ₁.2 ρ₂.2 (sub_nonneg.mpr ht1) ht0
        (sub_add_cancel 1 t)⟩).real Δ =
      (1 - t) * (Φ ρ₁).real Δ + t * (Φ ρ₂).real Δ := hΦ.2 ρ₁ ρ₂ t ht0 ht1 Δ hΔ

/-- Any normalized operator POVM `F` induces an affine map `ρ ↦ holevoMeasure ρ.2 hF`. -/
theorem isAffineOpStateMeasure_holevoMeasure {F : Set Ω → (H →L[𝕜] H)}
    (hF : IsNormalizedPOVM F) :
    IsAffineOpStateMeasure (fun ρ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} ↦
      holevoMeasure ρ.2 hF) :=
  ⟨fun ρ ↦ isProbabilityMeasure_holevoMeasure ρ.2 hF,
   fun ρ₁ ρ₂ t ht0 ht1 _Δ hΔ ↦
    holevoMeasure_convex ρ₁.2 ρ₂.2 (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t) hF hΔ⟩

/-- Normalized rank-one density state `|u⟩⟨u|` associated with a nonzero vector `x`. -/
noncomputable def rankOneState (x : H) (hx : x ≠ 0) :
    {ρ : H →L[𝕜] H // IsDensityOperator ρ} :=
  let u : H := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  ⟨InnerProductSpace.rankOne 𝕜 u u,
    isDensityOperator_iff.mpr
      ⟨ContinuousLinearMap.rankOne_mem_traceClass u u,
       InnerProductSpace.isPositive_rankOne_self u,
       by rw [ContinuousLinearMap.operatorTrace_rankOne, inner_self_eq_norm_sq_to_K, hu]; simp⟩⟩

theorem rankOneState_val (x : H) (hx : x ≠ 0) :
    (rankOneState x hx).1 =
      InnerProductSpace.rankOne 𝕜 (((‖x‖⁻¹ : ℝ) : 𝕜) • x) (((‖x‖⁻¹ : ℝ) : 𝕜) • x) := by rfl

theorem rankOneState_of_norm_eq_one {u : H} (hu : ‖u‖ = 1) (hu0 : u ≠ 0) :
    (rankOneState u hu0).1 = InnerProductSpace.rankOne 𝕜 u u := by
  simp [rankOneState, hu]

private lemma rankOneState_smul {c : 𝕜} (hc : c ≠ 0) {x : H} (hx : x ≠ 0)
    (hcx : c • x ≠ 0) :
    rankOneState (c • x) hcx = rankOneState (𝕜 := 𝕜) x hx := by
  apply Subtype.ext
  let u₁ : H := ((‖c • x‖⁻¹ : ℝ) : 𝕜) • (c • x)
  let u₂ : H := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
  let ω : 𝕜 := ((‖c‖⁻¹ : ℝ) : 𝕜) * c
  have hu1 : u₁ = ω • u₂ := by
    simp only [u₁, u₂, ω, norm_smul, mul_inv, RCLike.ofReal_mul, smul_smul]
    congr 1; ring
  have hω_norm : ‖ω‖ = 1 := by
    simp [ω, norm_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]
  have hω_sq : (starRingEnd 𝕜) ω * ω = 1 := by
    rw [RCLike.conj_mul, hω_norm]; simp
  change InnerProductSpace.rankOne 𝕜 u₁ u₁ = InnerProductSpace.rankOne 𝕜 u₂ u₂
  rw [hu1]
  ext v
  simp only [InnerProductSpace.rankOne_apply, inner_smul_left, smul_smul]
  rw [show (starRingEnd 𝕜) ω * ⟪u₂, v⟫_𝕜 * ω = ((starRingEnd 𝕜) ω * ω) * ⟪u₂, v⟫_𝕜 by ring,
    hω_sq, one_mul]

private lemma rankOne_eq_norm_sq_smul {x : H} (hx : x ≠ 0) :
    InnerProductSpace.rankOne 𝕜 x x = ((‖x‖ ^ 2 : ℝ) : 𝕜) • (rankOneState x hx).1 := by
  let u : H := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
  have hxu : x = ((‖x‖ : ℝ) : 𝕜) • u := by
    simp only [u, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),
      RCLike.ofReal_one, one_smul]
  ext v
  change (InnerProductSpace.rankOne 𝕜 x x) v =
    (((‖x‖ ^ 2 : ℝ) : 𝕜) • InnerProductSpace.rankOne 𝕜 u u) v
  conv_lhs => rw [hxu]
  simp only [InnerProductSpace.rankOne_apply, smul_apply, inner_smul_left,
    RCLike.conj_ofReal, smul_smul, RCLike.ofReal_pow]
  ring_nf

/-- Quadratic form `x ↦ ‖x‖² (Φ(|x̂⟩⟨x̂|))(Δ)` associated with an affine state measure `Φ`. -/
noncomputable def qOp
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    (Δ : Set Ω) (x : H) : ℝ := by
  classical
  exact if hx : x = 0 then 0 else ‖x‖ ^ 2 * (Φ.1 (rankOneState x hx)).real Δ

@[simp]
theorem qOp_zero (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω //
    IsAffineOpStateMeasure Ψ}) (Δ : Set Ω) : qOp Φ Δ 0 = 0 := by simp [qOp]

theorem qOp_apply_ne_zero
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    (Δ : Set Ω) {x : H} (hx : x ≠ 0) :
    qOp Φ Δ x = ‖x‖ ^ 2 * (Φ.1 (rankOneState x hx)).real Δ := by
  simp [qOp, hx]

private lemma qOp_nonneg (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω //
    IsAffineOpStateMeasure Ψ}) (Δ : Set Ω) (x : H) : 0 ≤ qOp Φ Δ x := by
  dsimp only [qOp]; split_ifs
  · exact le_rfl
  · exact mul_nonneg (sq_nonneg _) measureReal_nonneg

private lemma qOp_le_norm_sq (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω //
    IsAffineOpStateMeasure Ψ}) (Δ : Set Ω) (x : H) : qOp Φ Δ x ≤ ‖x‖ ^ 2 := by
  dsimp only [qOp]; split_ifs with hx
  · simp [hx]
  · have := Φ.2.1 (rankOneState x hx)
    have hle : (Φ.1 (rankOneState x hx)).real Δ ≤ 1 := by
      have h := measureReal_mono (μ := Φ.1 (rankOneState x hx)) (Set.subset_univ Δ)
      simpa [measureReal_def] using h
    nlinarith [sq_nonneg ‖x‖]

private lemma qOp_univ (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω //
    IsAffineOpStateMeasure Ψ}) (x : H) : qOp Φ Set.univ x = ‖x‖ ^ 2 := by
  dsimp only [qOp]; split_ifs with hx
  · simp [hx]
  · have := Φ.2.1 (rankOneState x hx)
    simp [measureReal_def]

private lemma qOp_smul (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω //
    IsAffineOpStateMeasure Ψ}) (Δ : Set Ω) (c : 𝕜) (x : H) :
    qOp Φ Δ (c • x) = ‖c‖ ^ 2 * qOp Φ Δ x := by
  by_cases hc : c = 0
  · simp [hc, qOp_zero]
  · by_cases hx : x = 0
    · simp [hx, qOp_zero]
    · have hcx : c • x ≠ 0 := smul_ne_zero hc hx
      simp only [qOp, hcx, hx, ↓reduceDIte, rankOneState_smul hc hx hcx, norm_smul, mul_pow]
      ring

private lemma qOp_neg (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω //
    IsAffineOpStateMeasure Ψ}) (Δ : Set Ω) (x : H) : qOp Φ Δ (-x) = qOp Φ Δ x := by
  simpa using qOp_smul Φ Δ (-1 : 𝕜) x

omit [CompleteSpace H] in
private lemma rankOne_parallelogram (x y : H) :
    InnerProductSpace.rankOne 𝕜 (x + y) (x + y) + InnerProductSpace.rankOne 𝕜 (x - y) (x - y) =
      (2 : 𝕜) • InnerProductSpace.rankOne 𝕜 x x + (2 : 𝕜) • InnerProductSpace.rankOne 𝕜 y y := by
  ext v
  simp only [add_apply,
    InnerProductSpace.rankOne_apply, inner_add_left, inner_sub_left, add_smul, sub_smul,
    smul_add, smul_sub, two_smul]
  module

private lemma qOp_parallelogram
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) (x y : H) :
    qOp Φ Δ (x + y) + qOp Φ Δ (x - y) = 2 * qOp Φ Δ x + 2 * qOp Φ Δ y := by
  by_cases hx : x = 0
  · subst hx; simp [qOp_zero, qOp_neg]; ring
  · by_cases hy : y = 0
    · subst hy; simp [qOp_zero]; ring
    · by_cases hadd : x + y = 0
      · have hyx : y = -x := eq_neg_of_add_eq_zero_right hadd
        subst hyx
        have h2 : x - -x = (2 : 𝕜) • x := by module
        rw [hadd, qOp_zero, zero_add, h2, qOp_smul, qOp_neg,
          show ‖(2 : 𝕜)‖ = 2 by norm_num]; ring
      · by_cases hsub : x - y = 0
        · have hyx : y = x := (sub_eq_zero.mp hsub).symm
          subst y
          have h2 : x + x = (2 : 𝕜) • x := by module
          rw [hsub, qOp_zero, add_zero, h2, qOp_smul, show ‖(2 : 𝕜)‖ = 2 by norm_num]; ring
        · have hM_pos : 0 < 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
            have := norm_pos_iff.mpr hx; have := norm_pos_iff.mpr hy; positivity
          let M : ℝ := 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)
          have hpar := parallelogram_law_with_norm 𝕜 x y
          have hnorm_sum : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = M := by
            dsimp only [M]; linarith [sq ‖x + y‖, sq ‖x - y‖, sq ‖x‖, sq ‖y‖]
          let tR : ℝ := 2 * ‖y‖ ^ 2 / M
          have htR0 : 0 ≤ tR := by positivity
          have htR1 : tR ≤ 1 := (div_le_one hM_pos).mpr (by linarith [sq_nonneg ‖x‖])
          have h1tR : 1 - tR = 2 * ‖x‖ ^ 2 / M := by
            dsimp only [tR, M]; field_simp [hM_pos.ne']; ring
          let tL : ℝ := ‖x - y‖ ^ 2 / M
          have htL0 : 0 ≤ tL := by positivity
          have htL1 : tL ≤ 1 := by
            change ‖x - y‖ ^ 2 / M ≤ 1
            rw [div_le_one hM_pos, ← hpar]; linarith [sq_nonneg ‖x + y‖]
          have h1tL : 1 - tL = ‖x + y‖ ^ 2 / M := by
            dsimp only [tL]; rw [← hnorm_sum]; field_simp [hM_pos.ne']; ring
          let ρR : {ρ : H →L[𝕜] H // IsDensityOperator ρ} :=
            ⟨((1 - tR : ℝ) : 𝕜) • (rankOneState x hx).1 + (tR : 𝕜) • (rankOneState y hy).1,
              isDensityOperator_convexCombo (rankOneState x hx).2 (rankOneState y hy).2
                (sub_nonneg.mpr htR1) htR0 (sub_add_cancel 1 tR)⟩
          let ρL : {ρ : H →L[𝕜] H // IsDensityOperator ρ} :=
            ⟨((1 - tL : ℝ) : 𝕜) • (rankOneState (x + y) hadd).1 +
                (tL : 𝕜) • (rankOneState (x - y) hsub).1,
              isDensityOperator_convexCombo (rankOneState (x + y) hadd).2
                (rankOneState (x - y) hsub).2 (sub_nonneg.mpr htL1) htL0 (sub_add_cancel 1 tL)⟩
          have hρ_eq : ρL = ρR := by
            apply Subtype.ext
            have hL_val : ρL.1 = ((M⁻¹ : ℝ) : 𝕜) •
                (InnerProductSpace.rankOne 𝕜 (x + y) (x + y) +
                  InnerProductSpace.rankOne 𝕜 (x - y) (x - y)) := by
              dsimp only [ρL]
              rw [h1tL, smul_add, rankOne_eq_norm_sq_smul hadd, rankOne_eq_norm_sq_smul hsub,
                smul_smul, smul_smul]
              simp only [tL, div_eq_inv_mul, RCLike.ofReal_mul, RCLike.ofReal_inv]
            have hR_val : ρR.1 = ((M⁻¹ : ℝ) : 𝕜) •
                ((2 : 𝕜) • InnerProductSpace.rankOne 𝕜 x x +
                  (2 : 𝕜) • InnerProductSpace.rankOne 𝕜 y y) := by
              dsimp only [ρR]
              rw [h1tR, smul_add, smul_smul, smul_smul, rankOne_eq_norm_sq_smul hx,
                rankOne_eq_norm_sq_smul hy, smul_smul, smul_smul]
              simp only [tR, div_eq_inv_mul, RCLike.ofReal_mul, RCLike.ofReal_inv,
                RCLike.ofReal_ofNat]
              exact congrArg₂ (· + ·) (congrArg (· • _) (by ring)) (congrArg (· • _) (by ring))
            rw [hL_val, hR_val, rankOne_parallelogram]
          have haffR := Φ.2.2 (rankOneState x hx) (rankOneState y hy) tR htR0 htR1 Δ hΔ
          have haffL := Φ.2.2 (rankOneState (x + y) hadd) (rankOneState (x - y) hsub) tL htL0 htL1
            Δ hΔ
          change (Φ.1 ρR).real Δ = (1 - tR) * (Φ.1 (rankOneState x hx)).real Δ +
            tR * (Φ.1 (rankOneState y hy)).real Δ at haffR
          change (Φ.1 ρL).real Δ = (1 - tL) * (Φ.1 (rankOneState (x + y) hadd)).real Δ +
            tL * (Φ.1 (rankOneState (x - y) hsub)).real Δ at haffL
          rw [hρ_eq, haffR, h1tR, h1tL] at haffL
          have hmul := congrArg (M * ·) haffL
          have hLHS : M * (‖x + y‖ ^ 2 / M * (Φ.1 (rankOneState (x + y) hadd)).real Δ +
              ‖x - y‖ ^ 2 / M * (Φ.1 (rankOneState (x - y) hsub)).real Δ) =
              qOp Φ Δ (x + y) + qOp Φ Δ (x - y) := by
            simp only [qOp, hadd, hsub, ↓reduceDIte]
            rw [show M * (‖x + y‖ ^ 2 / M * (Φ.1 (rankOneState (x + y) hadd)).real Δ +
                ‖x - y‖ ^ 2 / M * (Φ.1 (rankOneState (x - y) hsub)).real Δ) =
                (M * M⁻¹) * (‖x + y‖ ^ 2 * (Φ.1 (rankOneState (x + y) hadd)).real Δ +
                  ‖x - y‖ ^ 2 * (Φ.1 (rankOneState (x - y) hsub)).real Δ) by ring,
              mul_inv_cancel₀ hM_pos.ne', one_mul]
          have hRHS : M * (2 * ‖x‖ ^ 2 / M * (Φ.1 (rankOneState x hx)).real Δ +
              2 * ‖y‖ ^ 2 / M * (Φ.1 (rankOneState y hy)).real Δ) =
              2 * qOp Φ Δ x + 2 * qOp Φ Δ y := by
            simp only [qOp, hx, hy, ↓reduceDIte]
            rw [show M * (2 * ‖x‖ ^ 2 / M * (Φ.1 (rankOneState x hx)).real Δ +
                2 * ‖y‖ ^ 2 / M * (Φ.1 (rankOneState y hy)).real Δ) =
                (M * M⁻¹) * (2 * (‖x‖ ^ 2 * (Φ.1 (rankOneState x hx)).real Δ) +
                  2 * (‖y‖ ^ 2 * (Φ.1 (rankOneState y hy)).real Δ)) by ring,
              mul_inv_cancel₀ hM_pos.ne', one_mul]
          linarith

private noncomputable def bReal
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    (Δ : Set Ω) (x y : H) : ℝ :=
  (qOp Φ Δ (x + y) - qOp Φ Δ (x - y)) / 4

private lemma bReal_symm (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω //
    IsAffineOpStateMeasure Ψ}) (Δ : Set Ω) (x y : H) : bReal Φ Δ x y = bReal Φ Δ y x := by
  simp only [bReal, add_comm x y, show y - x = -(x - y) by abel, qOp_neg]

private lemma bReal_self (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω //
    IsAffineOpStateMeasure Ψ}) (Δ : Set Ω) (x : H) : bReal Φ Δ x x = qOp Φ Δ x := by
  simp only [bReal, sub_self, qOp_zero, sub_zero, show x + x = (2 : 𝕜) • x by module, qOp_smul]
  have h2n : ‖(2 : 𝕜)‖ = 2 := by norm_num
  rw [h2n]; ring

private lemma bReal_zero_left (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω //
    IsAffineOpStateMeasure Ψ}) (Δ : Set Ω) (y : H) : bReal Φ Δ 0 y = 0 := by
  simp [bReal, qOp_neg]

private lemma bReal_zero_right (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω //
    IsAffineOpStateMeasure Ψ}) (Δ : Set Ω) (x : H) : bReal Φ Δ x 0 = 0 := by
  rw [bReal_symm, bReal_zero_left]

private lemma bReal_neg_left (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω //
    IsAffineOpStateMeasure Ψ}) (Δ : Set Ω) (x y : H) : bReal Φ Δ (-x) y = -bReal Φ Δ x y := by
  simp only [bReal]
  have h1 : -x + y = -(x - y) := by abel
  have h2 : -x - y = -(x + y) := by abel
  rw [h1, h2, qOp_neg, qOp_neg]; ring

private lemma bReal_parallelogram_first
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) (x₁ x₂ y : H) :
    bReal Φ Δ (x₁ + x₂) y + bReal Φ Δ (x₁ - x₂) y = 2 * bReal Φ Δ x₁ y := by
  simp only [bReal]
  have hp1 := qOp_parallelogram Φ hΔ (x₁ + y) x₂
  have hp2 := qOp_parallelogram Φ hΔ (x₁ - y) x₂
  have e1 : x₁ + x₂ + y = (x₁ + y) + x₂ := by abel
  have e2 : x₁ - x₂ + y = (x₁ + y) - x₂ := by abel
  have e3 : x₁ + x₂ - y = (x₁ - y) + x₂ := by abel
  have e4 : x₁ - x₂ - y = (x₁ - y) - x₂ := by abel
  rw [e1, e2, e3, e4]
  linarith

private lemma bReal_two_smul
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) (x y : H) :
    bReal Φ Δ ((2 : 𝕜) • x) y = 2 * bReal Φ Δ x y := by
  have h := bReal_parallelogram_first Φ hΔ x x y
  rwa [sub_self, bReal_zero_left, add_zero, ← two_smul 𝕜 x] at h

private lemma bReal_add_left
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) (a b y : H) :
    bReal Φ Δ (a + b) y = bReal Φ Δ a y + bReal Φ Δ b y := by
  let half : 𝕜 := ((2⁻¹ : ℝ) : 𝕜)
  have h2half : (2 : 𝕜) * half = 1 := by
    dsimp [half]; rw [← RCLike.ofReal_ofNat, ← RCLike.ofReal_mul]; norm_num
  let x₁ : H := half • (a + b)
  let x₂ : H := half • (a - b)
  have hadd : x₁ + x₂ = a := by
    rw [← smul_add, show (a + b) + (a - b) = (2 : 𝕜) • a by module,
      smul_smul, mul_comm, h2half, one_smul]
  have hsub : x₁ - x₂ = b := by
    rw [← smul_sub, show (a + b) - (a - b) = (2 : 𝕜) • b by module,
      smul_smul, mul_comm, h2half, one_smul]
  have h2x1 : (2 : 𝕜) • x₁ = a + b := by
    rw [show (2 : 𝕜) • x₁ = ((2 : 𝕜) * half) • (a + b) from smul_smul _ _ _, h2half, one_smul]
  have hpar := bReal_parallelogram_first Φ hΔ x₁ x₂ y
  rw [hadd, hsub, ← bReal_two_smul Φ hΔ x₁ y, h2x1] at hpar
  exact hpar.symm

private lemma bReal_add_right
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) (x a b : H) :
    bReal Φ Δ x (a + b) = bReal Φ Δ x a + bReal Φ Δ x b := by
  rw [bReal_symm, bReal_add_left Φ hΔ a b x, bReal_symm Φ Δ a x, bReal_symm Φ Δ b x]

private lemma bReal_nat_smul
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) (n : ℕ) (x y : H) :
    bReal Φ Δ ((n : 𝕜) • x) y = (n : ℝ) * bReal Φ Δ x y := by
  induction n with
  | zero => simp [bReal_zero_left]
  | succ k ih =>
    rw [Nat.cast_succ, add_smul, one_smul, bReal_add_left Φ hΔ _ x y, ih, Nat.cast_succ]; ring

private lemma bReal_int_smul
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) (k : ℤ) (x y : H) :
    bReal Φ Δ ((k : 𝕜) • x) y = (k : ℝ) * bReal Φ Δ x y := by
  cases k with
  | ofNat n => simpa using bReal_nat_smul Φ hΔ n x y
  | negSucc n =>
    rw [Int.cast_negSucc, neg_smul, bReal_neg_left, bReal_nat_smul Φ hΔ (n + 1) x y]
    push_cast; ring

private lemma bReal_rat_smul
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) (q : ℚ) (x y : H) :
    bReal Φ Δ ((q : 𝕜) • x) y = (q : ℝ) * bReal Φ Δ x y := by
  have hden : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hq : ((q.den : ℕ) : 𝕜) • ((q : 𝕜) • x) = (q.num : 𝕜) • x := by
    have hqc : ((q.den : ℕ) : 𝕜) * (q : 𝕜) = (q.num : 𝕜) := by
      have h := congrArg (Rat.cast (K := 𝕜))
        (show ((q.den : ℕ) : ℚ) * q = (q.num : ℚ) by rw [mul_comm]; exact q.mul_den_eq_num)
      simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] using h
    rw [smul_smul, hqc]
  have h1 := bReal_nat_smul Φ hΔ q.den ((q : 𝕜) • x) y
  rw [hq, bReal_int_smul Φ hΔ q.num x y] at h1
  have hdenR : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hqR : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast q.mul_den_eq_num
  apply mul_left_cancel₀ hdenR
  calc (q.den : ℝ) * bReal Φ Δ ((q : 𝕜) • x) y = (q.num : ℝ) * bReal Φ Δ x y := h1.symm
    _ = ((q : ℝ) * (q.den : ℝ)) * bReal Φ Δ x y := by rw [hqR]
    _ = (q.den : ℝ) * ((q : ℝ) * bReal Φ Δ x y) := by ring

private lemma abs_bReal_le
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) (u v : H) :
    |bReal Φ Δ u v| ≤ ‖u‖ * ‖v‖ := by
  have hquad : ∀ q : ℚ,
      0 ≤ bReal Φ Δ u u + 2 * (q : ℝ) * bReal Φ Δ u v + (q : ℝ) ^ 2 * bReal Φ Δ v v := by
    intro q
    have h0 : 0 ≤ qOp Φ Δ (u + (q : 𝕜) • v) := qOp_nonneg Φ Δ _
    rw [← bReal_self, bReal_add_left Φ hΔ, bReal_add_right Φ hΔ, bReal_add_right Φ hΔ,
      bReal_rat_smul Φ hΔ q v u, bReal_symm Φ Δ u ((q : 𝕜) • v),
      bReal_rat_smul Φ hΔ q v u, bReal_rat_smul Φ hΔ q v ((q : 𝕜) • v),
      bReal_symm Φ Δ v ((q : 𝕜) • v), bReal_rat_smul Φ hΔ q v v,
      bReal_symm Φ Δ v u] at h0
    linarith [show (q : ℝ) ^ 2 * bReal Φ Δ v v = (q : ℝ) * ((q : ℝ) * bReal Φ Δ v v) by ring]
  have hsq_le : bReal Φ Δ u v ^ 2 ≤ bReal Φ Δ u u * bReal Φ Δ v v := by
    by_contra hlt
    push Not at hlt
    by_cases hv : bReal Φ Δ v v = 0
    · rw [hv, mul_zero] at hlt
      have hne : bReal Φ Δ u v ≠ 0 := fun h ↦ by simp [h] at hlt
      let target : ℝ := -(bReal Φ Δ u u + 1) / (2 * bReal Φ Δ u v)
      rcases exists_rat_lt target with ⟨q, hq⟩
      rcases exists_rat_gt target with ⟨q', hq'⟩
      have hcontra := hquad (if 0 < bReal Φ Δ u v then q else q')
      rw [hv, mul_zero, add_zero] at hcontra
      by_cases hp : 0 < bReal Φ Δ u v
      · simp only [hp, ↓reduceIte] at hcontra
        have : (q : ℝ) * (2 * bReal Φ Δ u v) < -(bReal Φ Δ u u + 1) := by
          calc (q : ℝ) * (2 * bReal Φ Δ u v) < target * (2 * bReal Φ Δ u v) :=
                mul_lt_mul_of_pos_right hq (by linarith)
            _ = -(bReal Φ Δ u u + 1) := div_mul_cancel₀ _ (by linarith)
        linarith
      · simp only [hp, ↓reduceIte] at hcontra
        have hneg : bReal Φ Δ u v < 0 := lt_of_le_of_ne (not_lt.mp hp) hne
        have : (q' : ℝ) * (2 * bReal Φ Δ u v) < -(bReal Φ Δ u u + 1) := by
          calc (q' : ℝ) * (2 * bReal Φ Δ u v) < target * (2 * bReal Φ Δ u v) :=
                mul_lt_mul_of_neg_right hq' (by linarith)
            _ = -(bReal Φ Δ u u + 1) := div_mul_cancel₀ _ (by linarith)
        linarith
    · have hv_pos : 0 < bReal Φ Δ v v :=
        lt_of_le_of_ne (by rw [bReal_self]; exact qOp_nonneg Φ Δ v) (Ne.symm hv)
      let f : ℝ → ℝ := fun t ↦ bReal Φ Δ u u + 2 * t * bReal Φ Δ u v + t ^ 2 * bReal Φ Δ v v
      let t₀ : ℝ := -bReal Φ Δ u v / bReal Φ Δ v v
      have ht₀ : f t₀ < 0 := by
        dsimp only [f, t₀]
        have heq : bReal Φ Δ u u + 2 * (-bReal Φ Δ u v / bReal Φ Δ v v) * bReal Φ Δ u v +
            (-bReal Φ Δ u v / bReal Φ Δ v v) ^ 2 * bReal Φ Δ v v =
            (bReal Φ Δ u u * bReal Φ Δ v v - bReal Φ Δ u v ^ 2) / bReal Φ Δ v v := by
          field_simp [hv_pos.ne']; ring
        rw [heq]
        exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) hv_pos
      have hcont : Continuous f := by fun_prop
      have hnhds : ∀ᶠ t in 𝓝 t₀, f t < 0 := hcont.continuousAt.tendsto (Iio_mem_nhds ht₀)
      obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t₀ - δ / 2 < t₀ + δ / 2 by linarith)
      have hdist : dist (q : ℝ) t₀ < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      exact absurd (hquad q) (not_le.mpr (hδ hdist))
  have hnorm_sq : bReal Φ Δ u v ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    calc bReal Φ Δ u v ^ 2 ≤ bReal Φ Δ u u * bReal Φ Δ v v := hsq_le
      _ ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
        rw [bReal_self, bReal_self]
        exact mul_le_mul (qOp_le_norm_sq Φ Δ u) (qOp_le_norm_sq Φ Δ v) (qOp_nonneg Φ Δ v)
          (sq_nonneg _)
      _ = (‖u‖ * ‖v‖) ^ 2 := by ring
  rw [← abs_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
  exact sq_le_sq.mp hnorm_sq

private lemma bReal_real_smul
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) (r : ℝ) (x y : H) :
    bReal Φ Δ ((r : 𝕜) • x) y = r * bReal Φ Δ x y := by
  by_contra hne
  let d : ℝ := |bReal Φ Δ ((r : 𝕜) • x) y - r * bReal Φ Δ x y|
  have hd : 0 < d := abs_sub_pos.mpr hne
  let C : ℝ := ‖x‖ * ‖y‖ + |bReal Φ Δ x y| + 1
  have hC : 0 < C := by positivity
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
    (show r - d / (2 * C) < r + d / (2 * C) by linarith [div_pos hd (mul_pos zero_lt_two hC)])
  have hrq : |r - q| < d / (2 * C) := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdiff : bReal Φ Δ ((r : 𝕜) • x) y - r * bReal Φ Δ x y =
      bReal Φ Δ (((r - q : ℝ) : 𝕜) • x) y - (r - q) * bReal Φ Δ x y := by
    have hsm : ((r : 𝕜) • x) = (((r - q : ℝ) : 𝕜) • x) + ((q : 𝕜) • x) := by
      rw [← add_smul]
      congr 1
      push_cast
      ring
    conv_lhs => rw [hsm, bReal_add_left Φ hΔ, bReal_rat_smul Φ hΔ q x y]
    ring
  have hbd : d ≤ |r - q| * C := by
    dsimp only [d]
    rw [hdiff]
    calc |bReal Φ Δ (((r - q : ℝ) : 𝕜) • x) y - (r - q) * bReal Φ Δ x y|
        ≤ |bReal Φ Δ (((r - q : ℝ) : 𝕜) • x) y| + |(r - q) * bReal Φ Δ x y| := abs_sub _ _
      _ ≤ ‖((r - q : ℝ) : 𝕜) • x‖ * ‖y‖ + |r - q| * |bReal Φ Δ x y| :=
          add_le_add (abs_bReal_le Φ hΔ _ _) (by rw [abs_mul])
      _ = |r - q| * (‖x‖ * ‖y‖ + |bReal Φ Δ x y|) := by
          rw [norm_smul, RCLike.norm_ofReal]; ring
      _ ≤ |r - q| * C := mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) (abs_nonneg _)
  have hlt : |r - q| * C < d / 2 := by
    calc |r - q| * C < (d / (2 * C)) * C := mul_lt_mul_of_pos_right hrq hC
      _ = d / 2 := by field_simp [hC.ne']
  linarith

private lemma bReal_real_smul_right
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) (r : ℝ) (x y : H) :
    bReal Φ Δ x ((r : 𝕜) • y) = r * bReal Φ Δ x y := by
  rw [bReal_symm, bReal_real_smul Φ hΔ, bReal_symm]

private lemma bReal_I_smul_I
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    (Δ : Set Ω) (hI : (RCLike.I : 𝕜) * RCLike.I = -1) (x y : H) :
    bReal Φ Δ ((RCLike.I : 𝕜) • x) ((RCLike.I : 𝕜) • y) = bReal Φ Δ x y := by
  have hnormI : ‖(RCLike.I : 𝕜)‖ = 1 := by
    have hsq : ‖(RCLike.I : 𝕜)‖ ^ 2 = 1 := by
      rw [sq, ← norm_mul, hI, norm_neg, norm_one]
    nlinarith [norm_nonneg (RCLike.I : 𝕜)]
  simp only [bReal, ← smul_add, ← smul_sub, qOp_smul, hnormI, one_pow, one_mul]

private lemma bReal_smul_I_right
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    (Δ : Set Ω) (hI : (RCLike.I : 𝕜) * RCLike.I = -1) (x y : H) :
    bReal Φ Δ x ((RCLike.I : 𝕜) • y) = -bReal Φ Δ ((RCLike.I : 𝕜) • x) y := by
  have h := bReal_I_smul_I Φ Δ hI x ((RCLike.I : 𝕜) • y)
  have hII : (RCLike.I : 𝕜) • ((RCLike.I : 𝕜) • y) = -y := by
    rw [smul_smul, hI, neg_one_smul]
  rw [hII, bReal_symm, bReal_neg_left, bReal_symm] at h
  linarith

private noncomputable def bSesqui
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) : H →L⋆[𝕜] H →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦
            (bReal Φ Δ x y : 𝕜) + (RCLike.I : 𝕜) * (bReal Φ Δ ((RCLike.I : 𝕜) • x) y : 𝕜)
          map_add' := fun y₁ y₂ ↦ by
            rw [bReal_add_right Φ hΔ, bReal_add_right Φ hΔ]
            push_cast; ring
          map_smul' := fun c y ↦ by
            have hc : c = (RCLike.re c : 𝕜) + (RCLike.im c : 𝕜) * (RCLike.I : 𝕜) :=
              (RCLike.re_add_im c).symm
            rw [hc, add_smul, mul_smul]
            simp only [RingHom.id_apply, smul_eq_mul]
            rw [bReal_add_right Φ hΔ, bReal_add_right Φ hΔ]
            rcases RCLike.I_mul_I (K := 𝕜) with hI | hI2
            · simp [hI, bReal_zero_right, bReal_real_smul_right Φ hΔ]
            · rw [bReal_real_smul_right Φ hΔ, bReal_real_smul_right Φ hΔ,
                bReal_real_smul_right Φ hΔ, bReal_real_smul_right Φ hΔ,
                bReal_I_smul_I Φ Δ hI2, bReal_smul_I_right Φ Δ hI2]
              calc _ = ((RCLike.re c : 𝕜) + (RCLike.im c : 𝕜) * (RCLike.I : 𝕜)) *
                    ((bReal Φ Δ x y : 𝕜) +
                      (RCLike.I : 𝕜) * (bReal Φ Δ ((RCLike.I : 𝕜) • x) y : 𝕜)) -
                  (RCLike.im c : 𝕜) * ((RCLike.I : 𝕜) * (RCLike.I : 𝕜) + 1) *
                    (bReal Φ Δ ((RCLike.I : 𝕜) • x) y : 𝕜) := by push_cast; ring
                _ = _ := by rw [hI2]; simp }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [smul_add, bReal_add_left Φ hΔ, bReal_add_left Φ hΔ]
        push_cast; ring
      map_smul' := fun c x ↦ by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
        have hc : c = (RCLike.re c : 𝕜) + (RCLike.im c : 𝕜) * (RCLike.I : 𝕜) :=
          (RCLike.re_add_im c).symm
        rw [hc, add_smul, mul_smul]
        rw [bReal_add_left Φ hΔ, smul_add, bReal_add_left Φ hΔ]
        rcases RCLike.I_mul_I (K := 𝕜) with hI | hI2
        · simp [hI, bReal_zero_left, bReal_real_smul Φ hΔ]
        · rw [smul_comm (RCLike.I : 𝕜) (RCLike.re c : 𝕜) x,
            smul_comm (RCLike.I : 𝕜) (RCLike.im c : 𝕜) ((RCLike.I : 𝕜) • x),
            smul_smul (RCLike.I : 𝕜) (RCLike.I : 𝕜) x, hI2, neg_one_smul, smul_neg,
            bReal_neg_left, bReal_real_smul Φ hΔ, bReal_real_smul Φ hΔ,
            bReal_real_smul Φ hΔ, bReal_real_smul Φ hΔ]
          simp only [map_add, map_mul, RCLike.conj_ofReal, RCLike.conj_I]
          calc _ = ((RCLike.re c : 𝕜) + (RCLike.im c : 𝕜) * (-(RCLike.I : 𝕜))) *
                  ((bReal Φ Δ x y : 𝕜) +
                    (RCLike.I : 𝕜) * (bReal Φ Δ ((RCLike.I : 𝕜) • x) y : 𝕜)) +
                (RCLike.im c : 𝕜) * ((RCLike.I : 𝕜) * (RCLike.I : 𝕜) + 1) *
                  (bReal Φ Δ ((RCLike.I : 𝕜) • x) y : 𝕜) := by push_cast; ring
            _ = _ := by rw [hI2]; simp }
    2
    (fun x y ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hnormI_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
        rcases RCLike.I_mul_I (K := 𝕜) with hI | hI
        · simp [hI]
        · have hsq : ‖(RCLike.I : 𝕜)‖ ^ 2 = 1 := by rw [sq, ← norm_mul, hI, norm_neg, norm_one]
          nlinarith [norm_nonneg (RCLike.I : 𝕜)]
      have h1 : ‖(bReal Φ Δ x y : 𝕜)‖ ≤ ‖x‖ * ‖y‖ := by
        rw [RCLike.norm_ofReal]; exact abs_bReal_le Φ hΔ x y
      have h2 : ‖(RCLike.I : 𝕜) * (bReal Φ Δ ((RCLike.I : 𝕜) • x) y : 𝕜)‖ ≤ ‖x‖ * ‖y‖ := by
        calc ‖(RCLike.I : 𝕜) * (bReal Φ Δ ((RCLike.I : 𝕜) • x) y : 𝕜)‖
            = ‖(RCLike.I : 𝕜)‖ * ‖(bReal Φ Δ ((RCLike.I : 𝕜) • x) y : 𝕜)‖ := norm_mul _ _
          _ ≤ 1 * (‖(RCLike.I : 𝕜) • x‖ * ‖y‖) := by
              refine mul_le_mul hnormI_le ?_ (norm_nonneg _) zero_le_one
              rw [RCLike.norm_ofReal]; exact abs_bReal_le Φ hΔ _ _
          _ ≤ 1 * ((1 * ‖x‖) * ‖y‖) := by
              gcongr; rw [norm_smul]
              exact mul_le_mul_of_nonneg_right hnormI_le (norm_nonneg x)
          _ = ‖x‖ * ‖y‖ := by ring
      calc ‖(bReal Φ Δ x y : 𝕜) + (RCLike.I : 𝕜) * (bReal Φ Δ ((RCLike.I : 𝕜) • x) y : 𝕜)‖
          ≤ ‖(bReal Φ Δ x y : 𝕜)‖ +
              ‖(RCLike.I : 𝕜) * (bReal Φ Δ ((RCLike.I : 𝕜) • x) y : 𝕜)‖ := norm_add_le _ _
        _ ≤ ‖x‖ * ‖y‖ + ‖x‖ * ‖y‖ := add_le_add h1 h2
        _ = 2 * ‖x‖ * ‖y‖ := by ring)

/-- Normalized POVM reconstructed from an affine state measure `Φ` via polarization and
Riesz–Fréchet representation (vanishing on non-measurable sets). -/
noncomputable def holevoOp
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    (Δ : Set Ω) : H →L[𝕜] H := by
  classical
  exact if hΔ : MeasurableSet Δ then
    InnerProductSpace.continuousLinearMapOfBilin (bSesqui Φ hΔ)
  else 0

private lemma inner_holevoOp
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) (v w : H) :
    ⟪holevoOp Φ Δ v, w⟫_𝕜 =
      (bReal Φ Δ v w : 𝕜) + (RCLike.I : 𝕜) * (bReal Φ Δ ((RCLike.I : 𝕜) • v) w : 𝕜) := by
  classical
  simp only [holevoOp, hΔ, ↓reduceDIte]
  exact InnerProductSpace.continuousLinearMapOfBilin_apply (bSesqui Φ hΔ) v w

theorem holevoOp_isPositive
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    (Δ : Set Ω) : (holevoOp Φ Δ).IsPositive := by
  classical
  by_cases hΔ : MeasurableSet Δ
  · have hsym : ((holevoOp Φ Δ : H →L[𝕜] H) : H →ₗ[𝕜] H).IsSymmetric := by
      intro v w
      change ⟪holevoOp Φ Δ v, w⟫_𝕜 = ⟪v, holevoOp Φ Δ w⟫_𝕜
      conv_rhs => rw [← inner_conj_symm]
      rw [inner_holevoOp Φ hΔ v w, inner_holevoOp Φ hΔ w v]
      rcases RCLike.I_mul_I (K := 𝕜) with hI | hI2
      · simp [hI, bReal_symm]
      · rw [map_add, map_mul, RCLike.conj_ofReal, RCLike.conj_ofReal,
          RCLike.conj_I, bReal_symm Φ Δ w v, bReal_symm Φ Δ ((RCLike.I : 𝕜) • w) v,
          bReal_smul_I_right Φ Δ hI2 v w]
        push_cast; ring
    refine ContinuousLinearMap.isPositive_def'.mpr ⟨hsym.isSelfAdjoint, fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_holevoOp Φ hΔ x x]
    have hre : RCLike.re ((bReal Φ Δ x x : 𝕜) +
        (RCLike.I : 𝕜) * (bReal Φ Δ ((RCLike.I : 𝕜) • x) x : 𝕜)) = bReal Φ Δ x x := by simp
    rw [hre, bReal_self]
    exact qOp_nonneg Φ Δ x
  · simp [holevoOp, hΔ, ContinuousLinearMap.isPositive_zero]

theorem holevoOp_re_inner_self
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) (x : H) :
    RCLike.re ⟪x, holevoOp Φ Δ x⟫_𝕜 = qOp Φ Δ x := by
  have hsym := (holevoOp_isPositive Φ Δ).isSymmetric
  have hs : ⟪x, holevoOp Φ Δ x⟫_𝕜 = ⟪holevoOp Φ Δ x, x⟫_𝕜 := (hsym x x).symm
  rw [hs, inner_holevoOp Φ hΔ x x, map_add, RCLike.ofReal_re, RCLike.I_mul_re,
    RCLike.ofReal_im, neg_zero, add_zero, bReal_self]

omit [CompleteSpace H] in
/-- Uniqueness of symmetric continuous linear operators with equal real quadratic forms. -/
theorem eq_of_isSymmetric_re_inner_eq {A B : H →L[𝕜] H}
    (hA : (A : H →ₗ[𝕜] H).IsSymmetric) (hB : (B : H →ₗ[𝕜] H).IsSymmetric)
    (hdiag : ∀ x : H, RCLike.re ⟪x, A x⟫_𝕜 = RCLike.re ⟪x, B x⟫_𝕜) : A = B := by
  have hsym : ((A - B : H →L[𝕜] H) : H →ₗ[𝕜] H).IsSymmetric := hA.sub hB
  have h0 : ∀ x : H, RCLike.re ⟪x, (A - B) x⟫_𝕜 = 0 := fun x ↦ by
    simp [inner_sub_right, hdiag x]
  have hre_xy : ∀ x y : H, RCLike.re ⟪x, (A - B) y⟫_𝕜 = 0 := by
    intro x y
    have hyx : RCLike.re ⟪y, (A - B) x⟫_𝕜 = RCLike.re ⟪x, (A - B) y⟫_𝕜 := by
      have hsx : (A - B) x = ((A - B : H →L[𝕜] H) : H →ₗ[𝕜] H) x := rfl
      have hsy : (A - B) y = ((A - B : H →L[𝕜] H) : H →ₗ[𝕜] H) y := rfl
      rw [hsx, ← hsym y x, ← hsy, ← inner_conj_symm, RCLike.conj_re]
    have h4 : 4 * RCLike.re ⟪x, (A - B) y⟫_𝕜 =
        RCLike.re ⟪x + y, (A - B) (x + y)⟫_𝕜 - RCLike.re ⟪x - y, (A - B) (x - y)⟫_𝕜 := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right]
      linarith [hyx]
    rw [h0 (x + y), h0 (x - y), sub_zero] at h4
    linarith
  have hdiff : A - B = 0 := by
    ext x
    have hsq : ‖(A - B) x‖ ^ 2 = 0 := by
      have h := hre_xy ((A - B) x) x
      rwa [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact sub_eq_zero.mp hdiff

theorem holevoOp_isNormalizedPOVM
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ}) :
    IsNormalizedPOVM (holevoOp Φ) := by
  rw [isNormalizedPOVM_iff]
  refine ⟨fun Δ _ ↦ holevoOp_isPositive Φ Δ, ?_, fun Δ hΔ hdisj ↦ wot_hasSum_iff_inner.mpr ?_⟩
  · refine eq_of_isSymmetric_re_inner_eq (holevoOp_isPositive Φ Set.univ).isSymmetric
      ContinuousLinearMap.isPositive_one.isSymmetric fun x ↦ ?_
    rw [holevoOp_re_inner_self Φ MeasurableSet.univ x, qOp_univ, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  · intro ψ ξ
    have hq : ∀ x : H, HasSum (fun n ↦ qOp Φ (Δ n) x) (qOp Φ (⋃ n, Δ n) x) := by
      intro x; by_cases hx : x = 0
      · simp [hx, qOp_zero, hasSum_zero]
      · simp only [qOp, hx, ↓reduceDIte]
        have := Φ.2.1 (rankOneState x hx)
        have hμ : (∑' n, Φ.1 (rankOneState x hx) (Δ n)) =
            Φ.1 (rankOneState x hx) (⋃ n, Δ n) := (measure_iUnion hdisj hΔ).symm
        have hs := ENNReal.summable_toReal (hμ ▸ measure_ne_top (Φ.1 (rankOneState x hx)) _)
        have hhas : HasSum (fun n ↦ (Φ.1 (rankOneState x hx)).real (Δ n))
            ((Φ.1 (rankOneState x hx)).real (⋃ n, Δ n)) := by
          rw [measureReal_def, ← hμ,
            ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top (Φ.1 (rankOneState x hx)) (Δ n))]
          exact hs.hasSum
        exact hhas.mul_left (‖x‖ ^ 2)
    have hb : ∀ x y : H, HasSum (fun n ↦ bReal Φ (Δ n) x y) (bReal Φ (⋃ n, Δ n) x y) :=
      fun x y ↦ ((hq (x + y)).sub (hq (x - y))).div_const 4
    have hs1 : HasSum (fun n ↦ (bReal Φ (Δ n) ψ ξ : 𝕜)) (bReal Φ (⋃ n, Δ n) ψ ξ : 𝕜) :=
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).hasSum (hb ψ ξ)
    have hs2 : HasSum (fun n ↦ (RCLike.I : 𝕜) * (bReal Φ (Δ n) ((RCLike.I : 𝕜) • ψ) ξ : 𝕜))
        ((RCLike.I : 𝕜) * (bReal Φ (⋃ n, Δ n) ((RCLike.I : 𝕜) • ψ) ξ : 𝕜)) :=
      ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).hasSum (hb ((RCLike.I : 𝕜) • ψ) ξ)).mul_left (RCLike.I : 𝕜)
    have heq : ∀ S, MeasurableSet S →
        (bReal Φ S ψ ξ : 𝕜) + (RCLike.I : 𝕜) * (bReal Φ S ((RCLike.I : 𝕜) • ψ) ξ : 𝕜) =
          ⟪ψ, holevoOp Φ S ξ⟫_𝕜 := fun S hS ↦ by
      have hsym : ⟪ψ, holevoOp Φ S ξ⟫_𝕜 = ⟪holevoOp Φ S ψ, ξ⟫_𝕜 :=
        ((holevoOp_isPositive Φ S).isSymmetric ψ ξ).symm
      rw [hsym, inner_holevoOp Φ hS ψ ξ]
    have hs12 := hs1.add hs2
    rw [heq (⋃ n, Δ n) (MeasurableSet.iUnion hΔ)] at hs12
    exact hs12.congr_fun fun n ↦ (heq (Δ n) (hΔ n)).symm

theorem holevoOp_nonMeas
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    {Δ : Set Ω} (hΔ : ¬ MeasurableSet Δ) : holevoOp Φ Δ = 0 := by
  classical
  simp [holevoOp, hΔ]

end OperatorHolevoForm

end Papers.arxiv_2111_11501
