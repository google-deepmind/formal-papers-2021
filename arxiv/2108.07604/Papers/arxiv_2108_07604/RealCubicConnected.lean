module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Evan Schwartz, "A Textbook Case of
   Pentagram Rigidity", arXiv:2108.07604 (v3), https://arxiv.org/abs/2108.07604. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2108_07604.RealCubicEmbedding

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Compactness.Compact
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Nonsingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Topology

/-!
# Circle Parametrization and Connected Subgroup Structure of `W_λ^0`

Formalizes the explicit circle parametrization of the identity component `W_λ^0 = {0} ∪ {X > 0}`
of the real elliptic curve `W_λ(ℝ)` (`λ ∈ ℝ \ {0, ±2}`), proves that `W_λ^0` and its upper half
`{P ∈ W_λ^0 | Y > 0}` are connected, promotes `W_λ^0` to a closed additive subgroup
`identityComponentSubgroup`, and shows `2 • Q_λ ∈ W_λ^0`.

## Main declarations

* `Papers.arxiv_2108_07604.octaRootPos`, `octaRootNeg`: the positive and negative `2`-torsion
  roots `X_+ > 0` and `X_- < 0` of `W_λ(ℝ)`.
* `Papers.arxiv_2108_07604.idCompHomeoUnitAddCircle`: topological homeomorphism
  `UnitAddCircle ≃ₜ {P | IsIdentityComponentPoint lam P}`.
* `Papers.arxiv_2108_07604.isConnected_isIdentityComponentPoint`,
  `Papers.arxiv_2108_07604.isConnected_isIdCompPosY`: connectedness of `W_λ^0` and `W_λ^{0,+}`.
* `Papers.arxiv_2108_07604.identityComponentSubgroup`: additive subgroup structure on `W_λ^0`.
* `Papers.arxiv_2108_07604.two_smul_octaRealShiftPoint_mem_identityComponentSubgroup`:
  `Q_λ + Q_λ ∈ W_λ^0`.

## Source correspondence

* `2back.tex` lines 97–115, 160–210 (``,
  ``).
* `3proof.tex` lines 255–274, 318–339.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_07604

open WeierstrassCurve
open scoped Topology

/-! ### 1. Positive and Negative `2`-Torsion Roots of `W_λ(ℝ)` -/

/-- Positive `2`-torsion abscissa `X_+ = (-λ² + √(λ²(λ² + 32))) / 2` of `W_λ(ℝ)`. -/
@[expose] noncomputable def octaRootPos (lam : ℝ) : ℝ :=
  (-lam ^ 2 + Real.sqrt (lam ^ 2 * (lam ^ 2 + 32))) / 2

/-- Negative `2`-torsion abscissa `X_- = (-λ² - √(λ²(λ² + 32))) / 2` of `W_λ(ℝ)`. -/
@[expose] noncomputable def octaRootNeg (lam : ℝ) : ℝ :=
  (-lam ^ 2 - Real.sqrt (lam ^ 2 * (lam ^ 2 + 32))) / 2

theorem octaRootPos_pos {lam : ℝ} (h0 : lam ≠ 0) : 0 < octaRootPos lam := by
  have hdisc : 0 < lam ^ 2 * (lam ^ 2 + 32) := by positivity
  have hsd_sq : Real.sqrt (lam ^ 2 * (lam ^ 2 + 32)) ^ 2 = lam ^ 2 * (lam ^ 2 + 32) :=
    Real.sq_sqrt hdisc.le
  have hsd_nn : 0 ≤ Real.sqrt (lam ^ 2 * (lam ^ 2 + 32)) := Real.sqrt_nonneg _
  have hgt : lam ^ 2 < Real.sqrt (lam ^ 2 * (lam ^ 2 + 32)) := by
    nlinarith [sq_pos_of_ne_zero h0]
  dsimp only [octaRootPos]
  linarith

theorem octaRootNeg_neg (lam : ℝ) : octaRootNeg lam ≤ 0 := by
  have hsd_nn : 0 ≤ Real.sqrt (lam ^ 2 * (lam ^ 2 + 32)) := Real.sqrt_nonneg _
  dsimp only [octaRootNeg]
  linarith [sq_nonneg lam]

theorem octaRootNeg_lt_octaRootPos {lam : ℝ} (h0 : lam ≠ 0) :
    octaRootNeg lam < octaRootPos lam :=
  lt_of_le_of_lt (octaRootNeg_neg lam) (octaRootPos_pos h0)

theorem octaWeierstrassReal_rhs_factor (lam X : ℝ) :
    X ^ 3 + (lam ^ 2 + 8) * X ^ 2 - 64 * lam ^ 2 =
      (X + 8) * (X - octaRootNeg lam) * (X - octaRootPos lam) := by
  have hsd_sq : Real.sqrt (lam ^ 2 * (lam ^ 2 + 32)) ^ 2 = lam ^ 2 * (lam ^ 2 + 32) :=
    Real.sq_sqrt (by positivity)
  have hquad : (X - octaRootNeg lam) * (X - octaRootPos lam) =
      X ^ 2 + lam ^ 2 * X - 8 * lam ^ 2 := by
    dsimp only [octaRootPos, octaRootNeg]
    linear_combination -(1 / 4 : ℝ) * hsd_sq
  rw [mul_assoc, hquad]
  ring

/-! ### 2. Explicit Circle Parametrization of `W_λ^0` -/

/-- Explicit homogeneous circle parametrization of the identity component `W_λ^0` (`t ∈ ℝ`). -/
@[expose] noncomputable def idCompVec (lam t : ℝ) : Fin 3 → ℝ :=
  let c := Real.sin (Real.pi * t)
  let σ := Real.cos (Real.pi * t)
  let Xp := octaRootPos lam
  let Xm := octaRootNeg lam
  let Z := c ^ 3
  let X := c * (Xp * c ^ 2 + σ ^ 2)
  let Y := σ * Real.sqrt (((Xp + 8) * c ^ 2 + σ ^ 2) * ((Xp - Xm) * c ^ 2 + σ ^ 2))
  ![X, Y, Z]

@[simp]
theorem idCompVec_zero (lam t : ℝ) :
    idCompVec lam t 0 =
      Real.sin (Real.pi * t) *
        (octaRootPos lam * Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2) := rfl

@[simp]
theorem idCompVec_one (lam t : ℝ) :
    idCompVec lam t 1 =
      Real.cos (Real.pi * t) *
        Real.sqrt
          (((octaRootPos lam + 8) * Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2) *
           ((octaRootPos lam - octaRootNeg lam) * Real.sin (Real.pi * t) ^ 2 +
             Real.cos (Real.pi * t) ^ 2)) := rfl

@[simp]
theorem idCompVec_two (lam t : ℝ) : idCompVec lam t 2 = Real.sin (Real.pi * t) ^ 3 := rfl

@[simp]
theorem idCompVec_at_zero (lam : ℝ) : idCompVec lam 0 = ![0, 1, 0] := by
  ext i
  fin_cases i <;> simp

theorem continuous_idCompVec (lam : ℝ) : Continuous (idCompVec lam) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · change Continuous fun t ↦ idCompVec lam t 0
    simp only [idCompVec_zero]
    fun_prop
  · change Continuous fun t ↦ idCompVec lam t 1
    simp only [idCompVec_one]
    fun_prop
  · change Continuous fun t ↦ idCompVec lam t 2
    simp only [idCompVec_two]
    fun_prop

theorem idCompVec_add_one (lam t : ℝ) : idCompVec lam (t + 1) = -idCompVec lam t := by
  have hsin : Real.sin (Real.pi * (t + 1)) = -Real.sin (Real.pi * t) := by
    rw [mul_add, mul_one, Real.sin_add_pi]
  have hcos : Real.cos (Real.pi * (t + 1)) = -Real.cos (Real.pi * t) := by
    rw [mul_add, mul_one, Real.cos_add_pi]
  ext i
  fin_cases i
  · change idCompVec lam (t + 1) 0 = -idCompVec lam t 0
    rw [idCompVec_zero, idCompVec_zero, hsin, hcos, neg_sq]
    ring
  · change idCompVec lam (t + 1) 1 = -idCompVec lam t 1
    rw [idCompVec_one, idCompVec_one, hsin, hcos, neg_sq, neg_sq]
    ring
  · change idCompVec lam (t + 1) 2 = -idCompVec lam t 2
    rw [idCompVec_two, idCompVec_two, hsin]
    ring

private lemma idCompVec_add_int (lam t : ℝ) (n : ℤ) :
    ∃ u : ℝˣ, idCompVec lam (t + n) = u • idCompVec lam t := by
  induction n using Int.induction_on with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨-u, ?_⟩
    rw [show t + ((k + 1 : ℤ) : ℝ) = (t + (k : ℤ)) + 1 by push_cast; ring,
      idCompVec_add_one, hu, Units.neg_smul]
  | pred k ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨-u, ?_⟩
    have hstep := idCompVec_add_one lam (t + ((-k - 1 : ℤ) : ℝ))
    have hidx : t + ((-k - 1 : ℤ) : ℝ) + 1 = t + ((-k : ℤ) : ℝ) := by push_cast; ring
    rw [hidx, hu] at hstep
    exact (neg_eq_iff_eq_neg.mp hstep.symm).trans (Units.neg_smul u _).symm

private lemma idCompVec_rad_pos {lam : ℝ} (h0 : lam ≠ 0) (t : ℝ) :
    0 < ((octaRootPos lam + 8) * Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2) ∧
      0 < ((octaRootPos lam - octaRootNeg lam) * Real.sin (Real.pi * t) ^ 2 +
        Real.cos (Real.pi * t) ^ 2) := by
  have hXp : 0 < octaRootPos lam := octaRootPos_pos h0
  have hdiff : 0 < octaRootPos lam - octaRootNeg lam :=
    sub_pos.mpr (octaRootNeg_lt_octaRootPos h0)
  have hsc : Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  by_cases hs : Real.sin (Real.pi * t) = 0
  · have hcos : Real.cos (Real.pi * t) ^ 2 = 1 := by rw [hs] at hsc; linarith
    constructor <;> simp [hs, hcos]
  · have hs_pos : 0 < Real.sin (Real.pi * t) ^ 2 := sq_pos_of_ne_zero hs
    have hc_nn : 0 ≤ Real.cos (Real.pi * t) ^ 2 := sq_nonneg _
    exact ⟨add_pos_of_pos_of_nonneg (mul_pos (by linarith) hs_pos) hc_nn,
      add_pos_of_pos_of_nonneg (mul_pos hdiff hs_pos) hc_nn⟩

theorem idCompVec_ne_zero (lam t : ℝ) : idCompVec lam t ≠ 0 := by
  intro h0'
  by_cases hc : Real.sin (Real.pi * t) = 0
  · have hcos_sq : Real.cos (Real.pi * t) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (Real.pi * t)
      rw [hc] at this
      linarith
    have hy := congrFun h0' 1
    simp only [idCompVec_one, hc, hcos_sq, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add,
      mul_one, Real.sqrt_one, Pi.zero_apply] at hy
    rw [hy, zero_pow (by decide : 2 ≠ 0)] at hcos_sq
    norm_num at hcos_sq
  · have hz := congrFun h0' 2
    simp only [idCompVec_two, Pi.zero_apply] at hz
    exact hc (eq_zero_of_pow_eq_zero hz)

theorem idCompVec_nonsingular {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) (t : ℝ) :
    (octaWeierstrassReal lam).toProjective.Nonsingular (idCompVec lam t) := by
  have _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  refine (WeierstrassCurve.Projective.equation_iff_nonsingular_of_ne_zero
    (idCompVec_ne_zero lam t)).mp ?_
  by_cases hc : Real.sin (Real.pi * t) = 0
  · rw [octaWeierstrassReal_projective_equation_iff]
    simp [hc]
  · have hz : idCompVec lam t 2 ≠ 0 := by simp [hc]
    rw [WeierstrassCurve.Projective.equation_of_Z_ne_zero hz]
    change (octaWeierstrassReal lam).toAffine.Equation
      (idCompVec lam t 0 / idCompVec lam t 2) (idCompVec lam t 1 / idCompVec lam t 2)
    rw [octaWeierstrassReal_affine_equation_iff, octaWeierstrassReal_rhs_factor]
    set c := Real.sin (Real.pi * t)
    set σ := Real.cos (Real.pi * t)
    set Xp := octaRootPos lam
    set Xm := octaRootNeg lam
    obtain ⟨h1_pos, h2_pos⟩ := idCompVec_rad_pos h0 t
    set R := Real.sqrt (((Xp + 8) * c ^ 2 + σ ^ 2) * ((Xp - Xm) * c ^ 2 + σ ^ 2))
    have hR_sq : R ^ 2 = ((Xp + 8) * c ^ 2 + σ ^ 2) * ((Xp - Xm) * c ^ 2 + σ ^ 2) :=
      Real.sq_sqrt (mul_pos h1_pos h2_pos).le
    have hX0 : idCompVec lam t 0 / idCompVec lam t 2 = Xp + (σ / c) ^ 2 := by
      change c * (Xp * c ^ 2 + σ ^ 2) / c ^ 3 = Xp + (σ / c) ^ 2
      field_simp [hc]
    have hY0 : (idCompVec lam t 1 / idCompVec lam t 2) ^ 2 = σ ^ 2 * R ^ 2 / c ^ 6 := by
      change (σ * R / c ^ 3) ^ 2 = σ ^ 2 * R ^ 2 / c ^ 6
      ring
    rw [hY0, hR_sq, hX0]
    field_simp [hc]
    ring

private noncomputable def idCompCircleMap {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    UnitAddCircle → {P : (octaWeierstrassReal lam).toProjective.Point |
      IsIdentityComponentPoint lam P} :=
  Quotient.lift
    (fun t : ℝ ↦
      ⟨WeierstrassCurve.Projective.Point.mk ((WeierstrassCurve.Projective.nonsingularLift_iff _).mpr
        (idCompVec_nonsingular h0 h2 hm2 t)), by
        by_cases hc : Real.sin (Real.pi * t) = 0
        · have hpt0 : WeierstrassCurve.Projective.Point.mk
              ((WeierstrassCurve.Projective.nonsingularLift_iff _).mpr
                (idCompVec_nonsingular h0 h2 hm2 t)) = 0 := by
            have hcos_sq : Real.cos (Real.pi * t) ^ 2 = 1 := by
              have := Real.sin_sq_add_cos_sq (Real.pi * t)
              rw [hc] at this
              linarith
            have hcos_ne : Real.cos (Real.pi * t) ≠ 0 := by
              intro hcos; rw [hcos] at hcos_sq; norm_num at hcos_sq
            have hr : idCompVec lam t = ![0, Real.cos (Real.pi * t), 0] := by
              ext i; fin_cases i <;> simp [hc, hcos_sq]
            rw [WeierstrassCurve.Projective.Point.ext_iff,
              WeierstrassCurve.Projective.Point.mk_point,
              WeierstrassCurve.Projective.Point.zero_point, Quotient.eq]
            refine ⟨Units.mk0 (Real.cos (Real.pi * t)) hcos_ne, ?_⟩
            rw [hr]
            ext i; fin_cases i <;> simp [Units.smul_def]
          change IsIdentityComponentPoint lam _
          rw [hpt0]
          exact isIdentityComponentPoint_zero lam
        · have hz : idCompVec lam t 2 ≠ 0 := by simp [hc]
          change IsIdentityComponentPoint lam _
          rw [isIdentityComponentPoint_iff_of_toAffineLift_some
            (WeierstrassCurve.Projective.Point.toAffineLift_of_Z_ne_zero hz)]
          simp only [idCompVec_zero, idCompVec_two]
          have hXp : 0 < octaRootPos lam := octaRootPos_pos h0
          have hid : Real.sin (Real.pi * t) *
              (octaRootPos lam * Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2) /
              Real.sin (Real.pi * t) ^ 3 =
              octaRootPos lam + (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) ^ 2 := by
            field_simp [hc]
          rw [hid]
          exact add_pos_of_pos_of_nonneg hXp (sq_nonneg _)⟩)
    (fun t₁ t₂ hrel ↦ by
      have hsub : t₂ - t₁ ∈ AddSubgroup.zmultiples (1 : ℝ) := by
        simpa [sub_eq_neg_add] using QuotientAddGroup.leftRel_apply.mp hrel
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hsub
      have ht₂ : t₂ = t₁ + n := by rw [zsmul_eq_mul, mul_one] at hn; linarith
      obtain ⟨u, hu⟩ := idCompVec_add_int lam t₁ n
      apply Subtype.ext
      rw [WeierstrassCurve.Projective.Point.ext_iff,
        WeierstrassCurve.Projective.Point.mk_point,
        WeierstrassCurve.Projective.Point.mk_point,
        ht₂, hu, Units.smul_def, WeierstrassCurve.Projective.smul_eq _ u.isUnit])

private lemma idCompCircleMap_coe {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    (t : ℝ) :
    (idCompCircleMap h0 h2 hm2 (t : UnitAddCircle) :
      (octaWeierstrassReal lam).toProjective.Point) =
      WeierstrassCurve.Projective.Point.mk
        ((WeierstrassCurve.Projective.nonsingularLift_iff _).mpr
          (idCompVec_nonsingular h0 h2 hm2 t)) := rfl

private lemma continuous_idCompCircleMap {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) : Continuous (idCompCircleMap h0 h2 hm2) := by
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  refine Continuous.subtype_mk ?_ _
  rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff]
  exact WeierstrassCurve.Projective.Point.continuous_mk (continuous_idCompVec lam)
    (idCompVec_nonsingular h0 h2 hm2)

private lemma injective_idCompCircleMap {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) : Function.Injective (idCompCircleMap h0 h2 hm2) := by
  intro u₁ u₂ hu
  obtain ⟨t₁, ht₁, rfl⟩ := AddCircle.eq_coe_Ico u₁
  obtain ⟨t₂, ht₂, rfl⟩ := AddCircle.eq_coe_Ico u₂
  replace hu := congrArg Subtype.val hu
  rw [idCompCircleMap_coe, idCompCircleMap_coe, WeierstrassCurve.Projective.Point.ext_iff,
    WeierstrassCurve.Projective.Point.mk_point,
    WeierstrassCurve.Projective.Point.mk_point, Quotient.eq] at hu
  obtain ⟨c, hc⟩ := hu
  have hsin_eq_zero_iff : ∀ t ∈ Set.Ico (0 : ℝ) 1, Real.sin (Real.pi * t) = 0 ↔ t = 0 := by
    intro t ht
    refine ⟨fun hsin ↦ ?_, fun h0' ↦ by simp [h0']⟩
    by_contra ht0
    have hmem : Real.pi * t ∈ Set.Ioo 0 Real.pi :=
      ⟨mul_pos Real.pi_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)), by nlinarith [Real.pi_pos, ht.2]⟩
    exact (Real.sin_pos_of_mem_Ioo hmem).ne' hsin
  have h2' := congrFun hc 2
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, idCompVec_two] at h2'
  by_cases hc₁ : Real.sin (Real.pi * t₁) = 0
  · obtain rfl : t₁ = 0 := (hsin_eq_zero_iff t₁ ht₁).mp hc₁
    simp only [mul_zero, Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0)] at h2'
    have hc₂ : Real.sin (Real.pi * t₂) = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2').resolve_left (Units.ne_zero c))
    obtain rfl : t₂ = 0 := (hsin_eq_zero_iff t₂ ht₂).mp hc₂
    rfl
  · by_cases hc₂ : Real.sin (Real.pi * t₂) = 0
    · obtain rfl : t₂ = 0 := (hsin_eq_zero_iff t₂ ht₂).mp hc₂
      simp only [mul_zero, Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0)] at h2'
      exact absurd (eq_zero_of_pow_eq_zero h2'.symm) hc₁
    · have ht1_mem : Real.pi * t₁ ∈ Set.Icc 0 Real.pi :=
        ⟨mul_nonneg Real.pi_pos.le ht₁.1, by nlinarith [Real.pi_pos, ht₁.2]⟩
      have ht2_mem : Real.pi * t₂ ∈ Set.Icc 0 Real.pi :=
        ⟨mul_nonneg Real.pi_pos.le ht₂.1, by nlinarith [Real.pi_pos, ht₂.2]⟩
      have hc1_pos : 0 < Real.sin (Real.pi * t₁) :=
        lt_of_le_of_ne (Real.sin_nonneg_of_mem_Icc ht1_mem) (Ne.symm hc₁)
      have hc2_pos : 0 < Real.sin (Real.pi * t₂) :=
        lt_of_le_of_ne (Real.sin_nonneg_of_mem_Icc ht2_mem) (Ne.symm hc₂)
      have hc_pos : 0 < (c : ℝ) := by
        have hz1 : 0 < Real.sin (Real.pi * t₁) ^ 3 := pow_pos hc1_pos 3
        have hz2 : 0 < Real.sin (Real.pi * t₂) ^ 3 := pow_pos hc2_pos 3
        nlinarith
      have h0' := congrFun hc 0
      have h1' := congrFun hc 1
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, idCompVec_zero, idCompVec_one]
        at h0' h1'
      set c₁ := Real.sin (Real.pi * t₁)
      set c₂ := Real.sin (Real.pi * t₂)
      set σ₁ := Real.cos (Real.pi * t₁)
      set σ₂ := Real.cos (Real.pi * t₂)
      set Xp := octaRootPos lam
      set Xm := octaRootNeg lam
      have hx_div : c₁ * (Xp * c₁ ^ 2 + σ₁ ^ 2) / c₁ ^ 3 =
          c₂ * (Xp * c₂ ^ 2 + σ₂ ^ 2) / c₂ ^ 3 := by
        rw [← h0', ← h2']
        field_simp [hc2_pos.ne', Units.ne_zero c]
      have hcot_sq : (σ₁ / c₁) ^ 2 = (σ₂ / c₂) ^ 2 := by
        have hx1 : c₁ * (Xp * c₁ ^ 2 + σ₁ ^ 2) / c₁ ^ 3 = Xp + (σ₁ / c₁) ^ 2 := by
          field_simp [hc1_pos.ne']
        have hx2 : c₂ * (Xp * c₂ ^ 2 + σ₂ ^ 2) / c₂ ^ 3 = Xp + (σ₂ / c₂) ^ 2 := by
          field_simp [hc2_pos.ne']
        linarith
      obtain ⟨h11, h12⟩ := idCompVec_rad_pos h0 t₁
      obtain ⟨h21, h22⟩ := idCompVec_rad_pos h0 t₂
      set R₁ := Real.sqrt (((Xp + 8) * c₁ ^ 2 + σ₁ ^ 2) * ((Xp - Xm) * c₁ ^ 2 + σ₁ ^ 2))
      set R₂ := Real.sqrt (((Xp + 8) * c₂ ^ 2 + σ₂ ^ 2) * ((Xp - Xm) * c₂ ^ 2 + σ₂ ^ 2))
      have hR1_pos : 0 < R₁ := Real.sqrt_pos.mpr (mul_pos h11 h12)
      have hR2_pos : 0 < R₂ := Real.sqrt_pos.mpr (mul_pos h21 h22)
      have hsign_prod : 0 ≤ (σ₁ / c₁) * (σ₂ / c₂) := by
        have hmul : (σ₁ / c₁) * (σ₂ / c₂) = ((c : ℝ) * R₂ / (R₁ * c₁ * c₂)) * σ₂ ^ 2 := by
          calc (σ₁ / c₁) * (σ₂ / c₂)
              = (σ₁ * R₁) * σ₂ / (R₁ * c₁ * c₂) := by
                  field_simp [hR1_pos.ne', hc1_pos.ne', hc2_pos.ne']
            _ = ((c : ℝ) * (σ₂ * R₂)) * σ₂ / (R₁ * c₁ * c₂) := by rw [← h1']
            _ = ((c : ℝ) * R₂ / (R₁ * c₁ * c₂)) * σ₂ ^ 2 := by ring
        rw [hmul]
        positivity
      have hcot_eq : σ₁ / c₁ = σ₂ / c₂ := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcot_sq with hpos | hneg
        · exact hpos
        · have hsq0 : (σ₂ / c₂) ^ 2 ≤ 0 := by
            rw [hneg] at hsign_prod
            linarith [show -(σ₂ / c₂) * (σ₂ / c₂) = -(σ₂ / c₂) ^ 2 by ring]
          have h00 : σ₂ / c₂ = 0 := eq_zero_of_pow_eq_zero (le_antisymm hsq0 (sq_nonneg _))
          rw [h00, neg_zero] at hneg
          rw [h00, hneg]
      have hsin_sub : Real.sin (Real.pi * t₂ - Real.pi * t₁) = 0 := by
        rw [Real.sin_sub]
        have hcross : σ₁ * c₂ = σ₂ * c₁ := (div_eq_div_iff hc1_pos.ne' hc2_pos.ne').mp hcot_eq
        linear_combination hcross
      have hdiff_lt : Real.pi * t₂ - Real.pi * t₁ < Real.pi := by
        nlinarith [Real.pi_pos, ht₁.1, ht₂.2]
      have hneg_lt : -Real.pi < Real.pi * t₂ - Real.pi * t₁ := by
        nlinarith [Real.pi_pos, ht₁.2, ht₂.1]
      have hzero : Real.pi * t₂ - Real.pi * t₁ = 0 := by
        rcases lt_trichotomy (Real.pi * t₂ - Real.pi * t₁) 0 with hlt | heq | hgt
        · exfalso
          have hmem : -(Real.pi * t₂ - Real.pi * t₁) ∈ Set.Ioo 0 Real.pi :=
            ⟨by linarith, by linarith⟩
          have hsp := Real.sin_pos_of_mem_Ioo hmem
          rw [Real.sin_neg] at hsp
          linarith
        · exact heq
        · exfalso
          exact (Real.sin_pos_of_mem_Ioo ⟨hgt, hdiff_lt⟩).ne' hsin_sub
      have ht_eq : t₁ = t₂ := by
        have hpi_diff : Real.pi * (t₂ - t₁) = 0 := by linarith
        rcases mul_eq_zero.mp hpi_diff with hpi | hdiff
        · exact absurd hpi Real.pi_ne_zero
        · linarith
      rw [ht_eq]

private lemma idCompCircleMap_param_of_pos {lam X Y : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) (hXY : (octaWeierstrassReal lam).toAffine.Nonsingular X Y) (hX : 0 < X) :
    let t : ℝ := 1 / 2 - Real.arctan (Y / Real.sqrt ((X + 8) * (X - octaRootNeg lam))) / Real.pi
    (idCompCircleMap h0 h2 hm2 (t : UnitAddCircle) :
      (octaWeierstrassReal lam).toProjective.Point) =
      WeierstrassCurve.Projective.Point.fromAffine (.some X Y hXY) ∧
      (0 < Y → t ∈ Set.Ioo (0 : ℝ) (1 / 2)) := by
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  set Xp := octaRootPos lam
  set Xm := octaRootNeg lam
  have hXm_neg : Xm ≤ 0 := octaRootNeg_neg lam
  have hq_pos : 0 < (X + 8) * (X - Xm) := mul_pos (by linarith) (by linarith)
  have hsqrt_pos : 0 < Real.sqrt ((X + 8) * (X - Xm)) := Real.sqrt_pos.mpr hq_pos
  set s : ℝ := Y / Real.sqrt ((X + 8) * (X - Xm))
  have hs_sq : s ^ 2 = X - Xp := by
    have hEq := hXY.1
    rw [octaWeierstrassReal_affine_equation_iff, octaWeierstrassReal_rhs_factor] at hEq
    have hs2 : s ^ 2 = Y ^ 2 / ((X + 8) * (X - Xm)) := by
      simp only [s, div_pow, Real.sq_sqrt hq_pos.le]
    rw [hs2, hEq]
    dsimp only [Xp, Xm]
    have hx8 : X + 8 ≠ 0 := by linarith
    have hxm : X - octaRootNeg lam ≠ 0 := by linarith
    field_simp [hx8, hxm]
  have hYs : Y = s * Real.sqrt ((X + 8) * (X - Xm)) := by
    simp only [s]; field_simp [hsqrt_pos.ne']
  set t : ℝ := 1 / 2 - Real.arctan s / Real.pi
  refine ⟨?_, fun hY ↦ ?_⟩
  · rw [idCompCircleMap_coe, WeierstrassCurve.Projective.Point.fromAffine_some,
      WeierstrassCurve.Projective.Point.ext_iff,
      WeierstrassCurve.Projective.Point.mk_point, Quotient.eq]
    have hpt : Real.pi * t = Real.pi / 2 - Real.arctan s := by
      simp only [t]; field_simp [Real.pi_ne_zero]
    have hsin_t : Real.sin (Real.pi * t) = 1 / Real.sqrt (1 + s ^ 2) := by
      rw [hpt, Real.sin_pi_div_two_sub, Real.cos_arctan]
    have hcos_t : Real.cos (Real.pi * t) = s / Real.sqrt (1 + s ^ 2) := by
      rw [hpt, Real.cos_pi_div_two_sub, Real.sin_arctan]
    set c := Real.sin (Real.pi * t)
    have hc_pos : 0 < c := by rw [hsin_t]; positivity
    have hZ_ne : c ^ 3 ≠ 0 := pow_ne_zero 3 hc_pos.ne'
    refine ⟨Units.mk0 (c ^ 3) hZ_ne, ?_⟩
    have hcos_c : Real.cos (Real.pi * t) = s * c := by rw [hcos_t, hsin_t]; ring
    have hxs : X = Xp + s ^ 2 := by linarith [hs_sq]
    have hcs_sq : Xp * c ^ 2 + Real.cos (Real.pi * t) ^ 2 = X * c ^ 2 := by
      rw [hcos_c]; linear_combination -c ^ 2 * hxs
    have hrad : ((Xp + 8) * c ^ 2 + Real.cos (Real.pi * t) ^ 2) *
        ((Xp - Xm) * c ^ 2 + Real.cos (Real.pi * t) ^ 2) =
        c ^ 4 * ((X + 8) * (X - Xm)) := by
      rw [hcos_c]
      calc ((Xp + 8) * c ^ 2 + (s * c) ^ 2) * ((Xp - Xm) * c ^ 2 + (s * c) ^ 2)
          = c ^ 4 * ((Xp + s ^ 2 + 8) * (Xp + s ^ 2 - Xm)) := by ring
        _ = c ^ 4 * ((X + 8) * (X - Xm)) := by rw [← hxs]
    have hsqrt_rad : Real.sqrt (((Xp + 8) * c ^ 2 + Real.cos (Real.pi * t) ^ 2) *
          ((Xp - Xm) * c ^ 2 + Real.cos (Real.pi * t) ^ 2)) =
        c ^ 2 * Real.sqrt ((X + 8) * (X - Xm)) := by
      rw [hrad, Real.sqrt_mul (by positivity), show c ^ 4 = (c ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg c)]
    ext i
    fin_cases i
    · change c ^ 3 * (![X, Y, 1] 0) = idCompVec lam t 0
      rw [Matrix.cons_val_zero, idCompVec_zero]
      change c ^ 3 * X = c * (Xp * c ^ 2 + Real.cos (Real.pi * t) ^ 2)
      rw [hcs_sq]; ring
    · change c ^ 3 * (![X, Y, 1] 1) = idCompVec lam t 1
      simp only [Fin.isValue, Matrix.cons_val_one, idCompVec_one]
      change c ^ 3 * Y = Real.cos (Real.pi * t) * Real.sqrt _
      rw [hsqrt_rad, hcos_c, hYs]
      ring
    · change c ^ 3 * (![X, Y, 1] 2) = idCompVec lam t 2
      simp only [Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        idCompVec_two, mul_one]
      rfl
  · have hs_pos : 0 < s := div_pos hY hsqrt_pos
    have hat_pos : 0 < Real.arctan s := Real.arctan_pos.mpr hs_pos
    have hat_lt : Real.arctan s < Real.pi / 2 := Real.arctan_lt_pi_div_two s
    constructor
    · rw [sub_pos, div_lt_iff₀ Real.pi_pos]; linarith
    · dsimp only [t]; linarith [div_pos hat_pos Real.pi_pos]

private lemma surjective_idCompCircleMap {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) : Function.Surjective (idCompCircleMap h0 h2 hm2) := by
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  rintro ⟨P, hP⟩
  rcases eq_zero_or_exists_of_isIdentityComponentPoint hP with hP0 | ⟨X, Y, hXY, hA, hX⟩
  · have hP0' : P = 0 := (toAffineLift_eq_zero_iff P).mp hP0
    subst hP0'
    refine ⟨(0 : UnitAddCircle), Subtype.ext ?_⟩
    dsimp only
    rw [← AddCircle.coe_zero (1 : ℝ), idCompCircleMap_coe,
      WeierstrassCurve.Projective.Point.ext_iff,
      WeierstrassCurve.Projective.Point.mk_point,
      WeierstrassCurve.Projective.Point.zero_point,
      idCompVec_at_zero]
  · obtain ⟨hpt, _⟩ := idCompCircleMap_param_of_pos h0 h2 hm2 hXY hX
    let t0 : ℝ :=
      1 / 2 - Real.arctan (Y / Real.sqrt ((X + 8) * (X - octaRootNeg lam))) / Real.pi
    refine ⟨(t0 : UnitAddCircle), Subtype.ext ?_⟩
    rw [hpt, ← (toAffineLift_eq_some_iff P hXY).mp hA]

/-- Explicit topological homeomorphism `UnitAddCircle ≃ₜ W_λ^0` for `λ ∈ ℝ \ {0, ±2}`. -/
noncomputable def idCompHomeoUnitAddCircle {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) :
    UnitAddCircle ≃ₜ
      {P : (octaWeierstrassReal lam).toProjective.Point | IsIdentityComponentPoint lam P} :=
  (continuous_idCompCircleMap h0 h2 hm2).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (idCompCircleMap h0 h2 hm2)
      ⟨injective_idCompCircleMap h0 h2 hm2, surjective_idCompCircleMap h0 h2 hm2⟩)

theorem isConnected_isIdentityComponentPoint {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) :
    IsConnected
      {P : (octaWeierstrassReal lam).toProjective.Point | IsIdentityComponentPoint lam P} := by
  rw [isConnected_iff_connectedSpace]
  exact (idCompHomeoUnitAddCircle h0 h2 hm2).symm.connectedSpace_iff.mpr inferInstance

/-! ### 3. Subgroup Structure `identityComponentSubgroup` and Upper Half `W_λ^{0,+}` -/

/-- The identity component `W_λ^0 = {0} ∪ {X > 0}` as an additive subgroup of `W_λ(ℝ)`. -/
def identityComponentSubgroup {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    AddSubgroup (octaWeierstrassReal lam).toProjective.Point where
  carrier := {P | IsIdentityComponentPoint lam P}
  zero_mem' := isIdentityComponentPoint_zero lam
  neg_mem' hP := (isIdentityComponentPoint_neg_iff lam _).mpr hP
  add_mem' {P Q} hP hQ := by
    let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
    let S₀ : Set (octaWeierstrassReal lam).toProjective.Point :=
      {R | IsIdentityComponentPoint lam R}
    let S₁ : Set (octaWeierstrassReal lam).toProjective.Point :=
      {R | IsBoundedOvalPoint lam R}
    have hcl0 := isClopen_isIdentityComponentPoint h0 h2 hm2
    have hcl1 := isClopen_isBoundedOvalPoint h0 h2 hm2
    have hdisj : Disjoint S₀ S₁ := by
      rw [Set.disjoint_left]
      intro R hR0 hR1
      exact (isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 R).mp hR0 hR1
    have hS0_conn : IsConnected S₀ := isConnected_isIdentityComponentPoint h0 h2 hm2
    have himg_pre : IsPreconnected ((· + Q) '' S₀) :=
      hS0_conn.isPreconnected.image (· + Q) (continuous_id.add continuous_const).continuousOn
    have hsub : (· + Q) '' S₀ ⊆ S₀ ∪ S₁ := by
      rintro R _
      by_cases hR : IsBoundedOvalPoint lam R
      · exact Or.inr hR
      · exact Or.inl ((isIdentityComponentPoint_iff_not_isBoundedOvalPoint h0 R).mpr hR)
    have hne : ((· + Q) '' S₀ ∩ S₀).Nonempty :=
      ⟨Q, ⟨0, isIdentityComponentPoint_zero lam, zero_add Q⟩, hQ⟩
    exact (himg_pre.subset_left_of_subset_union hcl0.isOpen hcl1.isOpen hdisj hsub hne)
      ⟨P, hP, rfl⟩

@[simp]
theorem mem_identityComponentSubgroup_iff {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2)
    (hm2 : lam ≠ -2) (P : (octaWeierstrassReal lam).toProjective.Point) :
    P ∈ identityComponentSubgroup h0 h2 hm2 ↔ IsIdentityComponentPoint lam P := Iff.rfl

theorem two_smul_octaRealShiftPoint_mem_identityComponentSubgroup {lam : ℝ} (h0 : lam ≠ 0)
    (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    octaRealShiftPoint h0 h2 hm2 + octaRealShiftPoint h0 h2 hm2 ∈
      identityComponentSubgroup h0 h2 hm2 := by
  have hQ_oval : IsBoundedOvalPoint lam (octaRealShiftPoint h0 h2 hm2) :=
    octaRealShiftPoint_isBoundedOvalPoint h0 h2 hm2
  have hQT_mem : octaRealShiftPoint h0 h2 hm2 + octaRealTZero h0 h2 hm2 ∈
      identityComponentSubgroup h0 h2 hm2 :=
    (add_octaRealTZero_mem_iff h0 h2 hm2 (octaRealShiftPoint h0 h2 hm2)).2.mp hQ_oval
  have hsum_eq : octaRealShiftPoint h0 h2 hm2 + octaRealShiftPoint h0 h2 hm2 =
      (octaRealShiftPoint h0 h2 hm2 + octaRealTZero h0 h2 hm2) +
        (octaRealShiftPoint h0 h2 hm2 + octaRealTZero h0 h2 hm2) := by
    calc octaRealShiftPoint h0 h2 hm2 + octaRealShiftPoint h0 h2 hm2
        = octaRealShiftPoint h0 h2 hm2 + octaRealShiftPoint h0 h2 hm2 +
            (octaRealTZero h0 h2 hm2 + octaRealTZero h0 h2 hm2) := by
          rw [octaRealTZero_add_self, add_zero]
      _ = (octaRealShiftPoint h0 h2 hm2 + octaRealTZero h0 h2 hm2) +
            (octaRealShiftPoint h0 h2 hm2 + octaRealTZero h0 h2 hm2) := by abel
  rw [hsum_eq]
  exact (identityComponentSubgroup h0 h2 hm2).add_mem hQT_mem hQT_mem

/-- The positive-`Y` open semicircle `W_λ^{0,+} = {P ∈ W_λ^0 | Y(P) > 0}`. -/
def IsIdCompPosY (lam : ℝ) (P : (octaWeierstrassReal lam).toProjective.Point) : Prop :=
  ∃ (X Y : ℝ) (hXY : (octaWeierstrassReal lam).toAffine.Nonsingular X Y),
    P.toAffineLift = .some X Y hXY ∧ 0 < X ∧ 0 < Y

theorem IsIdCompPosY.isIdentityComponentPoint {lam : ℝ}
    {P : (octaWeierstrassReal lam).toProjective.Point} (hP : IsIdCompPosY lam P) :
    IsIdentityComponentPoint lam P := by
  obtain ⟨X, Y, hXY, hA, hX, _⟩ := hP
  exact (isIdentityComponentPoint_iff_of_toAffineLift_some hA).mpr hX

theorem IsIdCompPosY.neg_not_mem {lam : ℝ} {P : (octaWeierstrassReal lam).toProjective.Point}
    (hP : IsIdCompPosY lam P) : ¬ IsIdCompPosY lam (-P) := by
  rintro ⟨X', Y', hXY', hA', _, hY'⟩
  obtain ⟨X, Y, hXY, hA, _, hY⟩ := hP
  rw [WeierstrassCurve.Projective.Point.toAffineLift_neg, hA,
    WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq,
    octaWeierstrassReal_negY] at hA'
  linarith

theorem IsIdCompPosY.two_smul_ne_zero {lam : ℝ} {P : (octaWeierstrassReal lam).toProjective.Point}
    (hP : IsIdCompPosY lam P) : P + P ≠ 0 := by
  intro hsum
  have hneg : P = -P := eq_neg_of_add_eq_zero_left hsum
  exact hP.neg_not_mem (hneg ▸ hP)

theorem isConnected_isIdCompPosY {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2) :
    IsConnected
      {P : identityComponentSubgroup h0 h2 hm2 | IsIdCompPosY lam P.1} := by
  let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
  let φ : ℝ → identityComponentSubgroup h0 h2 hm2 := fun t ↦
    ⟨(idCompHomeoUnitAddCircle h0 h2 hm2 (t : UnitAddCircle)).1,
      (idCompHomeoUnitAddCircle h0 h2 hm2 (t : UnitAddCircle)).2⟩
  have hφ_cont : Continuous φ :=
    Continuous.subtype_mk
      (continuous_subtype_val.comp
        ((idCompHomeoUnitAddCircle h0 h2 hm2).continuous.comp (AddCircle.continuous_mk' (1 : ℝ))))
      _
  have hfn : ∀ t : ℝ, (φ t : (octaWeierstrassReal lam).toProjective.Point) =
      (idCompCircleMap h0 h2 hm2 (t : UnitAddCircle) :
        (octaWeierstrassReal lam).toProjective.Point) := fun t ↦ by
    dsimp [φ, idCompHomeoUnitAddCircle]
    exact congrArg (fun e : UnitAddCircle ≃ {P // IsIdentityComponentPoint lam P} ↦
      (e (t : UnitAddCircle) : (octaWeierstrassReal lam).toProjective.Point))
      ((continuous_idCompCircleMap h0 h2 hm2).toEquiv_homeoOfEquivCompactToT2
        (f := Equiv.ofBijective (idCompCircleMap h0 h2 hm2)
          ⟨injective_idCompCircleMap h0 h2 hm2, surjective_idCompCircleMap h0 h2 hm2⟩))
  have himg : φ '' Set.Ioo (0 : ℝ) (1 / 2) =
      {P : identityComponentSubgroup h0 h2 hm2 | IsIdCompPosY lam P.1} := by
    ext ⟨P, hP⟩
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, hPt⟩
      have hPeq : P = (idCompCircleMap h0 h2 hm2 (t : UnitAddCircle) :
          (octaWeierstrassReal lam).toProjective.Point) := by
        rw [← hfn t]; exact congrArg Subtype.val hPt.symm
      have hpi : Real.pi * t ∈ Set.Ioo 0 (Real.pi / 2) :=
        ⟨mul_pos Real.pi_pos ht0, by nlinarith [Real.pi_pos, ht1]⟩
      have hsin : 0 < Real.sin (Real.pi * t) :=
        Real.sin_pos_of_mem_Ioo ⟨hpi.1, hpi.2.trans (half_lt_self Real.pi_pos)⟩
      have hcos : 0 < Real.cos (Real.pi * t) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hpi.1], hpi.2⟩
      have hz : idCompVec lam t 2 ≠ 0 := by simp [hsin.ne']
      rw [hPeq, idCompCircleMap_coe]
      refine ⟨idCompVec lam t 0 / idCompVec lam t 2,
        idCompVec lam t 1 / idCompVec lam t 2, ?_,
        WeierstrassCurve.Projective.Point.toAffineLift_of_Z_ne_zero hz, ?_, ?_⟩
      · exact ((octaWeierstrassReal lam).toAffine.equation_iff_nonsingular).mp
          ((WeierstrassCurve.Projective.equation_of_Z_ne_zero hz).mp
            (idCompVec_nonsingular h0 h2 hm2 t).1)
      · have hXp := octaRootPos_pos h0
        simp only [idCompVec_zero, idCompVec_two]
        exact div_pos (mul_pos hsin (add_pos (mul_pos hXp (pow_pos hsin 2)) (pow_pos hcos 2)))
          (pow_pos hsin 3)
      · obtain ⟨hr1, hr2⟩ := idCompVec_rad_pos h0 t
        have hr_pos : 0 < Real.sqrt
            (((octaRootPos lam + 8) * Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2) *
             ((octaRootPos lam - octaRootNeg lam) * Real.sin (Real.pi * t) ^ 2 +
               Real.cos (Real.pi * t) ^ 2)) :=
          Real.sqrt_pos.mpr (mul_pos hr1 hr2)
        simp only [idCompVec_one, idCompVec_two]
        exact div_pos (mul_pos hcos hr_pos) (pow_pos hsin 3)
    · rintro ⟨X, Y, hXY, hA, hX, hY⟩
      obtain ⟨hpt, hmem⟩ := idCompCircleMap_param_of_pos h0 h2 hm2 hXY hX
      refine ⟨_, hmem hY, Subtype.ext ?_⟩
      rw [hfn, hpt, ← (toAffineLift_eq_some_iff P hXY).mp hA]
  rw [← himg]
  exact (isConnected_Ioo (by norm_num : (0 : ℝ) < 1 / 2)).image φ hφ_cont.continuousOn

theorem isIdCompPosY_iff_of_toAffineLift_some {lam : ℝ}
    {P : (octaWeierstrassReal lam).toProjective.Point} {X Y : ℝ}
    {hXY : (octaWeierstrassReal lam).toAffine.Nonsingular X Y}
    (hA : P.toAffineLift = .some X Y hXY) :
    IsIdCompPosY lam P ↔ 0 < X ∧ 0 < Y := by
  refine ⟨?_, fun ⟨hX, hY⟩ ↦ ⟨X, Y, hXY, hA, hX, hY⟩⟩
  rintro ⟨X', Y', hXY', hA', hX', hY'⟩
  rw [hA, WeierstrassCurve.Affine.Point.some.injEq] at hA'
  rcases hA' with ⟨rfl, rfl⟩
  exact ⟨hX', hY'⟩

theorem isIdCompPosY_fromAffine_some {lam : ℝ} (h0 : lam ≠ 0) (h2 : lam ≠ 2) (hm2 : lam ≠ -2)
    {X Y : ℝ} (hXY : (octaWeierstrassReal lam).toAffine.Nonsingular X Y) :
    let _ : (octaWeierstrassReal lam).IsElliptic := octaWeierstrassReal_isElliptic h0 h2 hm2
    IsIdCompPosY lam (WeierstrassCurve.Projective.Point.fromAffine (.some X Y hXY)) ↔
      0 < X ∧ 0 < Y := by
  let _ := octaWeierstrassReal_isElliptic h0 h2 hm2
  exact isIdCompPosY_iff_of_toAffineLift_some (toAffineLift_fromAffine_eq _ _)

end Papers.arxiv_2108_07604
