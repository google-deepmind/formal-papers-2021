module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youhei Akimoto, "Saddle Point Optimization
   with Approximate Minimization Oracle", arXiv:2103.15985 (v2),
   https://arxiv.org/abs/2103.15985, DOI: https://doi.org/10.1145/3449639.3459266. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15985.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field

/-!
# Discussion: Optimal Learning Rate, Necessity on 1D Quadratic, and Simultaneous Gradient

This module formalizes Section 4.3 (`gecco.tex:472-520`) of Youhei Akimoto,
*Saddle Point Optimization with Approximate Minimization Oracle* (`arXiv:2103.15985v2`):

1. **Optimal learning rate and repaired optimal rate** (`gecco.tex:479-488`, Equation (17)):
   defines `optimalEta` (`\eta^*`) and the repaired optimal contraction rate
   `repairedOptimalGamma` (`\bar{\gamma}^*`), proves `0 < optimalEta σ ε < etaThreshold σ ε`,
   shows `optimalEta σ ε` globally minimizes `rateBound · σ ε` with minimum value
   `repairedOptimalGamma σ ε < 1`, verifies the exact-oracle specialization `ε = 0` and
   strictly monotone limiting behavior as `ε ↑ 1`, and establishes the halving-iteration bound.
2. **Necessity on the 1D quadratic model** (`gecco.tex:492-502`): analyzes
   `f(x, y) = x² / 2 + σ x y - y² / 2` under any exact minimization oracles on positive-definite
   `1 × 1` matrices, proving the exact 1-step recurrence, squared-norm decay/growth formula,
   repaired 2-step coordinate recurrence, the necessary and sufficient convergence condition
   `η < 2 / (1 + σ²)` (`= etaThreshold σ 0`), and non-convergence for RARL (`η = 1`, `σ ≥ 1`).
3. **Simultaneous gradient comparison** (`gecco.tex:504-519`): computes the eigenvalues
   `(1 - η) ± i η σ` of the `2 × 2` simultaneous gradient update matrix on the 1D quadratic
   model and proves that their modulus is `((1 - η)² + η² σ²)^{1/2}`, yielding the exact same
   stability threshold `η < 2 / (1 + σ²)`.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2103_15985

open Filter Matrix
open scoped Topology

public section

/-! ### Section 1: Optimal Learning Rate and Repaired Optimal Convergence Rate -/

/-- Optimal learning rate `\eta^*(\sigma, \varepsilon)` minimizing the convergence rate bound
`\gamma(\eta, \sigma, \varepsilon)` (Equation (17), `gecco.tex:483`). -/
noncomputable def optimalEta (σ ε : ℝ) : ℝ :=
  (1 - Real.sqrt (σ ^ 2 * ε ^ 2 / (1 - ε ^ 2 + σ ^ 2))) / (1 + σ ^ 2)

/-- Repaired optimal convergence rate `\bar{\gamma}^*(\sigma, \varepsilon)` attained at
`\eta = \eta^*(\sigma, \varepsilon)` (repairing Equation (17), `gecco.tex:484`). -/
noncomputable def repairedOptimalGamma (σ ε : ℝ) : ℝ :=
  (σ * Real.sqrt (1 - ε ^ 2 + σ ^ 2) + ε) / (1 + σ ^ 2)

lemma optimalEta_def (σ ε : ℝ) :
    optimalEta σ ε = (1 - Real.sqrt (σ ^ 2 * ε ^ 2 / (1 - ε ^ 2 + σ ^ 2))) / (1 + σ ^ 2) := by
  rfl

lemma repairedOptimalGamma_def (σ ε : ℝ) :
    repairedOptimalGamma σ ε = (σ * Real.sqrt (1 - ε ^ 2 + σ ^ 2) + ε) / (1 + σ ^ 2) := by
  rfl

private lemma one_sub_sq_add_sq_pos {σ ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    0 < 1 - ε ^ 2 + σ ^ 2 := by
  have hεsq : ε ^ 2 < 1 := by nlinarith
  linarith [sq_nonneg σ]

private lemma sqrt_sq_mul_sq_div {σ ε D : ℝ} (hσ : 0 ≤ σ) (hε0 : 0 ≤ ε) :
    Real.sqrt (σ ^ 2 * ε ^ 2 / D) = σ * ε / Real.sqrt D := by
  have hsq : σ ^ 2 * ε ^ 2 / D = (σ * ε) ^ 2 / D := by ring
  rw [hsq, Real.sqrt_div (sq_nonneg (σ * ε)), Real.sqrt_sq (mul_nonneg hσ hε0)]

/-- Positivity of the optimal learning rate `\eta^*(\sigma, \varepsilon)` for `\sigma \ge 0`
and `\varepsilon \in [0, 1)`. -/
theorem optimalEta_pos {σ ε : ℝ} (hσ : 0 ≤ σ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    0 < optimalEta σ ε := by
  rw [optimalEta_def]
  set D : ℝ := 1 - ε ^ 2 + σ ^ 2
  have hD : 0 < D := one_sub_sq_add_sq_pos hε0 hε1
  have hden : 0 < 1 + σ ^ 2 := by positivity
  refine div_pos (sub_pos.mpr ?_) hden
  rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hD]
  have hεsq : ε ^ 2 < 1 := by nlinarith
  have hprod : 0 < (1 - ε ^ 2) * (1 + σ ^ 2) := mul_pos (by linarith) hden
  have hnonneg : 0 ≤ σ * ε := mul_nonneg hσ hε0
  nlinarith [sq_nonneg (σ * ε)]

/-- The optimal learning rate `\eta^*(\sigma, \varepsilon)` strictly satisfies the threshold
`\eta^*(\sigma, \varepsilon) < \bar{\eta}(\sigma, \varepsilon)`. -/
theorem optimalEta_lt_etaThreshold {σ ε : ℝ} (hσ : 0 ≤ σ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    optimalEta σ ε < etaThreshold σ ε := by
  rw [optimalEta_def, etaThreshold_def]
  set D : ℝ := 1 - ε ^ 2 + σ ^ 2
  have hD : 0 < D := one_sub_sq_add_sq_pos hε0 hε1
  have hden : 0 < 1 + σ ^ 2 := by positivity
  have hD_eq : 1 + σ ^ 2 - ε ^ 2 = D := by simp only [D]; ring
  rw [hD_eq, div_lt_div_iff₀ hden hD]
  have hs : Real.sqrt (σ ^ 2 * ε ^ 2 / D) * D = σ * ε * Real.sqrt D := by
    rw [sqrt_sq_mul_sq_div hσ hε0]
    calc
      σ * ε / Real.sqrt D * D = σ * ε * (D / Real.sqrt D) := by ring
      _ = σ * ε * Real.sqrt D := by rw [Real.div_sqrt]
  have hσ_le : σ ≤ Real.sqrt D := by
    have hεsq : ε ^ 2 < 1 := by nlinarith
    exact (Real.sqrt_sq hσ).symm.trans_le (Real.sqrt_le_sqrt (by simp only [D]; linarith))
  have hprod_le : σ ^ 2 * ε ≤ Real.sqrt (σ ^ 2 * ε ^ 2 / D) * D := by
    rw [hs]
    have hσε : 0 ≤ σ * ε := mul_nonneg hσ hε0
    calc
      σ ^ 2 * ε = σ * ε * σ := by ring
      _ ≤ σ * ε * Real.sqrt D := mul_le_mul_of_nonneg_left hσ_le hσε
  have hgap_pos : 0 < (1 - ε) * (1 - ε + σ ^ 2) :=
    mul_pos (by linarith) (by linarith [sq_nonneg σ])
  nlinarith

/-- Evaluating `rateBound` at `optimalEta σ ε` yields `repairedOptimalGamma σ ε`. -/
theorem rateBound_optimalEta {σ ε : ℝ} (hσ : 0 ≤ σ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    rateBound (optimalEta σ ε) σ ε = repairedOptimalGamma σ ε := by
  rw [rateBound_def, optimalEta_def, repairedOptimalGamma_def]
  set D : ℝ := 1 - ε ^ 2 + σ ^ 2
  have hD : 0 < D := one_sub_sq_add_sq_pos hε0 hε1
  have hsD : Real.sqrt D ≠ 0 := Real.sqrt_ne_zero'.mpr hD
  have hden : (1 + σ ^ 2 : ℝ) ≠ 0 := by positivity
  have hsqD : Real.sqrt (1 - ε ^ 2 + σ ^ 2) ^ 2 = 1 - ε ^ 2 + σ ^ 2 := Real.sq_sqrt hD.le
  rw [sqrt_sq_mul_sq_div hσ hε0]
  set η : ℝ := (1 - σ * ε / Real.sqrt D) / (1 + σ ^ 2)
  have hrad : (1 - η) ^ 2 + η ^ 2 * σ ^ 2 = σ ^ 2 / D := by
    dsimp [η]; field_simp; ring_nf; simp only [D]; rw [hsqD]; ring
  have hsqrt : Real.sqrt ((1 - η) ^ 2 + η ^ 2 * σ ^ 2) = σ / Real.sqrt D := by
    rw [hrad, Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ]
  rw [hsqrt]
  dsimp [η]; field_simp; ring_nf; simp only [D]; rw [hsqD]; ring

/-- Global optimality of `optimalEta σ ε`: for every learning rate `η : ℝ`,
`repairedOptimalGamma σ ε ≤ rateBound η σ ε`. -/
theorem repairedOptimalGamma_le_rateBound {σ ε : ℝ} (hσ : 0 ≤ σ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (η : ℝ) :
    repairedOptimalGamma σ ε ≤ rateBound η σ ε := by
  rw [repairedOptimalGamma_def, rateBound_def]
  set D : ℝ := 1 - ε ^ 2 + σ ^ 2
  have hD : 0 < D := one_sub_sq_add_sq_pos hε0 hε1
  have hden : 0 < 1 + σ ^ 2 := by positivity
  set u : ℝ := (1 + σ ^ 2) * η - 1
  set A : ℝ := Real.sqrt (1 + σ ^ 2) * Real.sqrt (σ ^ 2 + u ^ 2)
  set B : ℝ := σ * Real.sqrt D - u * ε
  have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  have hA2 : A ^ 2 = (1 + σ ^ 2) * (σ ^ 2 + u ^ 2) := by
    dsimp [A]; rw [mul_pow, Real.sq_sqrt hden.le, Real.sq_sqrt (by positivity)]
  have hB2 : B ^ 2 = σ ^ 2 * D - 2 * σ * u * ε * Real.sqrt D + u ^ 2 * ε ^ 2 := by
    dsimp [B]; linear_combination σ ^ 2 * hsqD
  have hR2 : (u * Real.sqrt D + σ * ε) ^ 2 =
      u ^ 2 * D + 2 * u * σ * ε * Real.sqrt D + σ ^ 2 * ε ^ 2 := by
    linear_combination u ^ 2 * hsqD
  have hBA_sq : B ^ 2 ≤ A ^ 2 := by
    have hdiff : A ^ 2 - B ^ 2 = (u * Real.sqrt D + σ * ε) ^ 2 := by
      rw [hA2, hB2, hR2]; simp only [D]; ring
    linarith [sq_nonneg (u * Real.sqrt D + σ * ε)]
  have hBA : B ≤ A := (abs_le_of_sq_le_sq' hBA_sq (by positivity)).2
  have hA_eq : A = (1 + σ ^ 2) * Real.sqrt ((1 - η) ^ 2 + η ^ 2 * σ ^ 2) := by
    have hid : (1 + σ ^ 2) * (σ ^ 2 + u ^ 2) =
        (1 + σ ^ 2) ^ 2 * ((1 - η) ^ 2 + η ^ 2 * σ ^ 2) := by dsimp [u]; ring
    dsimp [A]
    rw [← Real.sqrt_mul hden.le, hid, Real.sqrt_mul (sq_nonneg (1 + σ ^ 2)), Real.sqrt_sq hden.le]
  have hnonneg : 0 ≤ σ * ε := mul_nonneg hσ hε0
  rw [div_le_iff₀ hden]
  have h1 : σ * Real.sqrt D + ε = B + (1 + u) * ε := by dsimp [B]; ring
  have h2 : (1 + u) * ε = (1 + σ ^ 2) * η * ε := by dsimp [u]; ring
  linarith [hA_eq, hnonneg]

/-- Strict contraction of the repaired optimal rate: `repairedOptimalGamma σ ε < 1`
for `0 ≤ σ` and `0 ≤ ε < 1`. -/
theorem repairedOptimalGamma_lt_one {σ ε : ℝ} (hσ : 0 ≤ σ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    repairedOptimalGamma σ ε < 1 := by
  rw [repairedOptimalGamma_def]
  set D : ℝ := 1 - ε ^ 2 + σ ^ 2
  have hD : 0 < D := one_sub_sq_add_sq_pos hε0 hε1
  have hden : 0 < 1 + σ ^ 2 := by positivity
  rw [div_lt_one hden]
  set A : ℝ := σ * Real.sqrt D
  set B : ℝ := 1 + σ ^ 2 - ε
  have hA : 0 ≤ A := by positivity
  have hB : 0 < B := by linarith [sq_nonneg σ]
  have hA2 : A ^ 2 = σ ^ 2 * D := by dsimp [A]; rw [mul_pow, Real.sq_sqrt hD.le]
  have hpos : 0 < (1 - ε) ^ 2 * (1 + σ ^ 2) := mul_pos (sq_pos_of_pos (by linarith)) hden
  have hsq : A ^ 2 < B ^ 2 := by
    have hB2 : B ^ 2 - σ ^ 2 * D = (1 - ε) ^ 2 * (1 + σ ^ 2) := by dsimp [B, D]; ring
    linarith
  by_contra! hle
  nlinarith

/-- Positivity of `repairedOptimalGamma σ ε` for `0 < σ` and `0 ≤ ε < 1`. -/
lemma repairedOptimalGamma_pos {σ ε : ℝ} (hσ : 0 < σ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    0 < repairedOptimalGamma σ ε := by
  rw [repairedOptimalGamma_def]
  have hD : 0 < 1 - ε ^ 2 + σ ^ 2 := one_sub_sq_add_sq_pos hε0 hε1
  positivity

/-- Exact-oracle specialization (`ε = 0`) of the optimal learning rate (`gecco.tex:487`):
`\eta^*(\sigma, 0) = 1 / (1 + \sigma^2)`. -/
theorem optimalEta_zero (σ : ℝ) :
    optimalEta σ 0 = 1 / (1 + σ ^ 2) := by
  simp [optimalEta_def]

/-- Exact-oracle specialization (`ε = 0`) of the repaired optimal convergence rate
(`gecco.tex:487`): `\bar{\gamma}^*(\sigma, 0) = \sigma / \sqrt{1 + \sigma^2}`. -/
theorem repairedOptimalGamma_zero (σ : ℝ) :
    repairedOptimalGamma σ 0 = σ / Real.sqrt (1 + σ ^ 2) := by
  rw [repairedOptimalGamma_def]
  have hden : (1 + σ ^ 2 : ℝ) ≠ 0 := by positivity
  have hs : Real.sqrt (1 + σ ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, add_zero]
  field_simp
  rw [Real.sq_sqrt (by positivity)]

/-- Strict monotonicity of `optimalEta σ` on `[0, 1)` for `0 < σ` (`gecco.tex:487`):
`\eta^*(\sigma, \varepsilon)` strictly decreases as `\varepsilon` increases in `[0, 1)`. -/
theorem optimalEta_strictAntiOn {σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (optimalEta σ) (Set.Ico 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  rw [optimalEta_def, optimalEta_def, div_lt_div_iff_of_pos_right (by positivity),
    sub_lt_sub_iff_left, sqrt_sq_mul_sq_div hσ.le hε₂.1, sqrt_sq_mul_sq_div hσ.le hε₁.1]
  have hD₁ : 0 < 1 - ε₁ ^ 2 + σ ^ 2 := one_sub_sq_add_sq_pos hε₁.1 hε₁.2
  have hD₂ : 0 < 1 - ε₂ ^ 2 + σ ^ 2 := one_sub_sq_add_sq_pos hε₂.1 hε₂.2
  have hD_lt : 1 - ε₂ ^ 2 + σ ^ 2 < 1 - ε₁ ^ 2 + σ ^ 2 := by nlinarith [hε₁.1, hε₂.2]
  have hs_lt : Real.sqrt (1 - ε₂ ^ 2 + σ ^ 2) < Real.sqrt (1 - ε₁ ^ 2 + σ ^ 2) :=
    Real.sqrt_lt_sqrt hD₂.le hD_lt
  have hs₁_pos : 0 < Real.sqrt (1 - ε₁ ^ 2 + σ ^ 2) := Real.sqrt_pos.mpr hD₁
  have hs₂_pos : 0 < Real.sqrt (1 - ε₂ ^ 2 + σ ^ 2) := Real.sqrt_pos.mpr hD₂
  rw [div_lt_div_iff₀ hs₁_pos hs₂_pos]
  calc
    σ * ε₁ * Real.sqrt (1 - ε₂ ^ 2 + σ ^ 2)
        ≤ σ * ε₁ * Real.sqrt (1 - ε₁ ^ 2 + σ ^ 2) :=
          mul_le_mul_of_nonneg_left hs_lt.le (mul_nonneg hσ.le hε₁.1)
    _ < σ * ε₂ * Real.sqrt (1 - ε₁ ^ 2 + σ ^ 2) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hσ) hs₁_pos

/-- Monotone non-increase of `optimalEta σ` on `[0, 1)` for `0 ≤ σ` (`gecco.tex:487`). -/
theorem optimalEta_antitoneOn {σ : ℝ} (hσ : 0 ≤ σ) :
    AntitoneOn (optimalEta σ) (Set.Ico 0 1) := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · intro ε₁ _ ε₂ _ _
    simp [optimalEta_def]
  · exact (optimalEta_strictAntiOn hσ_pos).antitoneOn

/-- Strict monotonicity of `repairedOptimalGamma σ` on `[0, 1)` for `0 ≤ σ` (`gecco.tex:487`):
`\bar{\gamma}^*(\sigma, \varepsilon)` strictly increases as `\varepsilon` increases in `[0, 1)`. -/
theorem repairedOptimalGamma_strictMonoOn {σ : ℝ} (hσ : 0 ≤ σ) :
    StrictMonoOn (repairedOptimalGamma σ) (Set.Ico 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  rw [repairedOptimalGamma_def, repairedOptimalGamma_def,
    div_lt_div_iff_of_pos_right (by positivity)]
  set D₁ : ℝ := 1 - ε₁ ^ 2 + σ ^ 2
  set D₂ : ℝ := 1 - ε₂ ^ 2 + σ ^ 2
  have hD₁ : 0 < D₁ := one_sub_sq_add_sq_pos hε₁.1 hε₁.2
  have hD₂ : 0 < D₂ := one_sub_sq_add_sq_pos hε₂.1 hε₂.2
  have hs₁_pos : 0 < Real.sqrt D₁ := Real.sqrt_pos.mpr hD₁
  have hs₂_pos : 0 < Real.sqrt D₂ := Real.sqrt_pos.mpr hD₂
  have hdiff_sqrt : (Real.sqrt D₁ - Real.sqrt D₂) * (Real.sqrt D₁ + Real.sqrt D₂) =
      (ε₂ - ε₁) * (ε₂ + ε₁) := by
    nlinarith [Real.sq_sqrt hD₁.le, Real.sq_sqrt hD₂.le]
  have hσε₁ : σ * ε₁ < Real.sqrt D₁ := by
    rw [← Real.sqrt_sq (mul_nonneg hσ hε₁.1)]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    have hε₁_sq : ε₁ ^ 2 < 1 := by nlinarith [hε₁.1, hε₁.2]
    have hσ_sq : σ ^ 2 * ε₁ ^ 2 ≤ σ ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg σ) hε₁_sq.le
    dsimp [D₁]; linarith
  have hσε₂ : σ * ε₂ < Real.sqrt D₂ := by
    rw [← Real.sqrt_sq (mul_nonneg hσ hε₂.1)]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    have hε₂_sq : ε₂ ^ 2 < 1 := by nlinarith [hε₂.1, hε₂.2]
    have hσ_sq : σ ^ 2 * ε₂ ^ 2 ≤ σ ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg σ) hε₂_sq.le
    dsimp [D₂]; linarith
  have hsum_pos : 0 < Real.sqrt D₁ + Real.sqrt D₂ := add_pos hs₁_pos hs₂_pos
  have hnum_lt : σ * (Real.sqrt D₁ - Real.sqrt D₂) < ε₂ - ε₁ := by
    have hmul : σ * (ε₂ + ε₁) < Real.sqrt D₁ + Real.sqrt D₂ := by linarith
    have hmul2 : σ * (Real.sqrt D₁ - Real.sqrt D₂) * (Real.sqrt D₁ + Real.sqrt D₂) <
        (ε₂ - ε₁) * (Real.sqrt D₁ + Real.sqrt D₂) := by
      calc
        σ * (Real.sqrt D₁ - Real.sqrt D₂) * (Real.sqrt D₁ + Real.sqrt D₂)
            = σ * (ε₂ + ε₁) * (ε₂ - ε₁) := by linear_combination σ * hdiff_sqrt
        _ < (Real.sqrt D₁ + Real.sqrt D₂) * (ε₂ - ε₁) :=
            mul_lt_mul_of_pos_right hmul (sub_pos.mpr hlt)
        _ = (ε₂ - ε₁) * (Real.sqrt D₁ + Real.sqrt D₂) := mul_comm _ _
    exact lt_of_mul_lt_mul_right hmul2 hsum_pos.le
  linarith

/-- Limiting behavior of `optimalEta σ ε` as `ε ↑ 1` for `σ > 0` (`gecco.tex:487`):
`\eta^*(\sigma, \varepsilon) \to 0`. The condition `0 < σ` is necessary since
`optimalEta 0 ε = 1` identically. -/
theorem tendsto_optimalEta_one {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun ε => optimalEta σ ε) (𝓝[<] 1) (𝓝 0) := by
  have hval : optimalEta σ 1 = 0 := by
    rw [optimalEta_def]
    have hσne : σ ≠ 0 := hσ.ne'
    have hdiv : σ ^ 2 * (1 : ℝ) ^ 2 / (1 - (1 : ℝ) ^ 2 + σ ^ 2) = 1 := by field_simp; ring
    rw [hdiv, Real.sqrt_one, sub_self, zero_div]
  have hcont : ContinuousAt (fun ε => optimalEta σ ε) 1 := by
    simp only [optimalEta_def]
    refine ContinuousAt.div ?_ continuousAt_const (by positivity)
    refine continuousAt_const.sub (Real.continuous_sqrt.continuousAt.comp ?_)
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by linarith [sq_pos_of_pos hσ])
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Monotone right-sided approach `\eta^*(\sigma, \varepsilon) \downarrow 0` as
`\varepsilon \uparrow 1` for `0 < σ` (`gecco.tex:487`). -/
theorem tendsto_optimalEta_one_gt {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun ε => optimalEta σ ε) (𝓝[<] 1) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_optimalEta_one hσ, ?_⟩
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with ε hε
  exact optimalEta_pos hσ.le hε.1 hε.2

/-- Limiting behavior of `repairedOptimalGamma σ ε` as `ε ↑ 1` for `σ ≥ 0` (`gecco.tex:487`):
`\bar{\gamma}^*(\sigma, \varepsilon) \to 1`. -/
theorem tendsto_repairedOptimalGamma_one {σ : ℝ} (hσ : 0 ≤ σ) :
    Tendsto (fun ε => repairedOptimalGamma σ ε) (𝓝[<] 1) (𝓝 1) := by
  have hval : repairedOptimalGamma σ 1 = 1 := by
    rw [repairedOptimalGamma_def]
    have h1 : (1 : ℝ) - (1 : ℝ) ^ 2 + σ ^ 2 = σ ^ 2 := by ring
    have hden : (1 + σ ^ 2 : ℝ) ≠ 0 := by positivity
    rw [h1, Real.sqrt_sq hσ]
    field_simp
    ring
  have hcont : ContinuousAt (fun ε => repairedOptimalGamma σ ε) 1 := by
    simp only [repairedOptimalGamma_def]
    refine ContinuousAt.div ?_ continuousAt_const (by positivity)
    exact (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp (by fun_prop))).add
      continuousAt_id
  convert hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact hval.symm

/-- Monotone left-sided approach `\bar{\gamma}^*(\sigma, \varepsilon) \uparrow 1` as
`\varepsilon \uparrow 1` for `0 ≤ σ` (`gecco.tex:487`). -/
theorem tendsto_repairedOptimalGamma_one_lt {σ : ℝ} (hσ : 0 ≤ σ) :
    Tendsto (fun ε => repairedOptimalGamma σ ε) (𝓝[<] 1) (𝓝[<] 1) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_repairedOptimalGamma_one hσ, ?_⟩
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with ε hε
  exact repairedOptimalGamma_lt_one hσ hε.1 hε.2

/-- Halving-iteration bound (`gecco.tex:488`): for `0 < γ < 1` and `t : ℕ`,
`\gamma^{2t} \le 1/2` if and only if `\log 2 / \log(1 / \gamma^2) \le t`. -/
theorem gamma_pow_two_mul_le_half_iff {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (t : ℕ) :
    γ ^ (2 * t) ≤ 1 / 2 ↔ Real.log 2 / Real.log (1 / γ ^ 2) ≤ (t : ℝ) := by
  have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ0
  have hγ2_lt : γ ^ 2 < 1 := by nlinarith
  have hlog_pos : 0 < Real.log (1 / γ ^ 2) := Real.log_pos ((one_lt_div hγ2_pos).mpr hγ2_lt)
  have hlog_eq : Real.log (1 / γ ^ 2) = -(2 * Real.log γ) := by
    rw [one_div, Real.log_inv, Real.log_pow]; norm_num
  rw [← Real.log_le_log_iff (pow_pos hγ0 _) (by norm_num : (0 : ℝ) < 1 / 2),
    Real.log_pow, one_div, Real.log_inv, div_le_iff₀ hlog_pos, hlog_eq]
  push_cast
  constructor <;> intro h <;> linarith

/-- Halving-iteration bound specialized to `γ = repairedOptimalGamma σ ε` for `σ > 0`
and `ε ∈ [0, 1)`. -/
theorem repairedOptimalGamma_pow_two_mul_le_half_iff {σ ε : ℝ} (hσ : 0 < σ)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (t : ℕ) :
    repairedOptimalGamma σ ε ^ (2 * t) ≤ 1 / 2 ↔
      Real.log 2 / Real.log (1 / repairedOptimalGamma σ ε ^ 2) ≤ (t : ℝ) :=
  gamma_pow_two_mul_le_half_iff (repairedOptimalGamma_pos hσ hε0 hε1)
    (repairedOptimalGamma_lt_one hσ.le hε0 hε1) t

/-! ### Section 2: Necessity on the 1D Quadratic Model -/

/-- The 1D strongly convex–concave quadratic saddle model
`f(x, y) = x² / 2 + σ x y - y² / 2` (`gecco.tex:494`). -/
noncomputable def modelQuad1D (σ : ℝ)
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (p.1.ofLp 0) ^ 2 / 2 + σ * p.1.ofLp 0 * p.2.ofLp 0 - (p.2.ofLp 0) ^ 2 / 2

lemma modelQuad1D_def (σ : ℝ)
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    modelQuad1D σ p =
      (p.1.ofLp 0) ^ 2 / 2 + σ * p.1.ofLp 0 * p.2.ofLp 0 - (p.2.ofLp 0) ^ 2 / 2 := by
  rfl

private lemma euclideanFin1_ext_iff {u v : EuclideanSpace ℝ (Fin 1)} :
    u = v ↔ u.ofLp 0 = v.ofLp 0 :=
  ⟨fun h => by rw [h], fun h => by ext i; fin_cases i; exact h⟩

private lemma euclideanFin1_norm_sq (u : EuclideanSpace ℝ (Fin 1)) :
    ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Finset.univ_unique, Fin.default_eq_zero, Real.norm_eq_abs, sq_abs]

/-- Exact `x`-response map (`gecco.tex:496`): `\hat{x}(y) = -\sigma y` is the unique global
minimizer of `x' ↦ modelQuad1D σ (x', y)`. -/
theorem isUniqueMinOn_modelQuad1D_x (σ : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    IsUniqueMinOn (fun x' => modelQuad1D σ (x', y)) Set.univ ((-σ) • y) := by
  refine ⟨Set.mem_univ _, fun x' _ hne => ?_⟩
  have hne0 : x'.ofLp 0 ≠ -σ * y.ofLp 0 :=
    fun h => hne (euclideanFin1_ext_iff.mpr (by simpa using h))
  have hdiff : modelQuad1D σ (x', y) - modelQuad1D σ ((-σ) • y, y) =
      (x'.ofLp 0 + σ * y.ofLp 0) ^ 2 / 2 := by
    simp only [modelQuad1D_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hpos : 0 < (x'.ofLp 0 + σ * y.ofLp 0) ^ 2 / 2 := by
    have hsum : x'.ofLp 0 + σ * y.ofLp 0 ≠ 0 := fun h => hne0 (by linarith)
    positivity
  linarith

/-- Exact `y`-response map (`gecco.tex:496`): `\hat{y}(x) = \sigma x` is the unique global
minimizer of `y' ↦ -modelQuad1D σ (x, y')`. -/
theorem isUniqueMinOn_modelQuad1D_y (σ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    IsUniqueMinOn (fun y' => -modelQuad1D σ (x, y')) Set.univ (σ • x) := by
  refine ⟨Set.mem_univ _, fun y' _ hne => ?_⟩
  have hne0 : y'.ofLp 0 ≠ σ * x.ofLp 0 :=
    fun h => hne (euclideanFin1_ext_iff.mpr (by simpa using h))
  have hdiff : -modelQuad1D σ (x, y') - -modelQuad1D σ (x, σ • x) =
      (y'.ofLp 0 - σ * x.ofLp 0) ^ 2 / 2 := by
    simp only [modelQuad1D_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hpos : 0 < (y'.ofLp 0 - σ * x.ofLp 0) ^ 2 / 2 := by
    have hsub : y'.ofLp 0 - σ * x.ofLp 0 ≠ 0 := sub_ne_zero.mpr hne0
    positivity
  linarith

/-- `(0, 0)` is a strict global saddle point of `modelQuad1D σ` for every `σ : ℝ`. -/
theorem isStrictGlobalSaddlePoint_modelQuad1D (σ : ℝ) :
    IsStrictGlobalSaddlePoint (modelQuad1D σ) 0 0 := by
  have hx := isUniqueMinOn_modelQuad1D_x σ 0
  have hy := isUniqueMinOn_modelQuad1D_y σ 0
  rw [smul_zero] at hx hy
  refine ⟨fun x hx0 => hx.2 x (Set.mem_univ x) hx0, fun y hy0 => ?_⟩
  linarith [hy.2 y (Set.mem_univ y) hy0]

/-- Any exact global minimization oracle `IsApproxMinOracle A 0 ⊤ M` with `A.PosDef` returns
the exact unique global minimizer `zStar`. -/
theorem exactOracle_eq_uniqueMin {ℓ : ℕ} {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : A.PosDef)
    {M : (EuclideanSpace ℝ (Fin ℓ) → ℝ) → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin ℓ)}
    (hM : IsApproxMinOracle A 0 ⊤ M) {g : EuclideanSpace ℝ (Fin ℓ) → ℝ}
    {z zStar : EuclideanSpace ℝ (Fin ℓ)} (hz : IsUniqueMinOn g Set.univ zStar) :
    M g z = zStar := by
  have hz' : IsUniqueMinOn g (matrixBall A z ⊤) zStar := by simpa using hz
  have hle : matrixNormSq A (M g z - zStar) ≤ 0 := by simpa using hM g z zStar hz'
  by_contra hne
  have hne' : (M g z - zStar).ofLp ≠ 0 := fun h0 =>
    hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
  have hpos : 0 < matrixNormSq A (M g z - zStar) := by
    simpa [matrixNormSq_def] using hA.dotProduct_mulVec_pos hne'
  linarith

private noncomputable def exactMinChoice {ℓ : ℕ}
    (g : EuclideanSpace ℝ (Fin ℓ) → ℝ) (_ : EuclideanSpace ℝ (Fin ℓ)) :
    EuclideanSpace ℝ (Fin ℓ) := by
  classical
  exact if h : ∃ zStar, IsUniqueMinOn g Set.univ zStar then h.choose else 0

/-- Existence of an exact global minimization oracle `IsApproxMinOracle A 0 ⊤ M` for any
matrix `A : Matrix (Fin ℓ) (Fin ℓ) ℝ` (non-vacuity witness). -/
theorem exists_exactMinOracle {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    ∃ M : (EuclideanSpace ℝ (Fin ℓ) → ℝ) → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin ℓ),
      IsApproxMinOracle A 0 ⊤ M := by
  refine ⟨exactMinChoice, fun g z zStar hz => ?_⟩
  simp only [exactMinChoice]
  split_ifs with h
  · have huniq : h.choose = zStar := by
      by_contra hne
      have h1 : g h.choose < g zStar := h.choose_spec.2 zStar (Set.mem_univ _) (Ne.symm hne)
      have h2 : g zStar < g h.choose := hz.2 h.choose (by simp) hne
      linarith
    rw [huniq]; simp
  · exact absurd ⟨zStar, by simpa using hz⟩ h

/-- Exact 1-step vector recurrence for `modelQuad1D σ` under any exact minimization oracles
`Mx, My` on positive-definite `1 × 1` matrices `Ax, Ay`. -/
theorem modelQuad1D_one_step {Ax Ay : Matrix (Fin 1) (Fin 1) ℝ} (hAx : Ax.PosDef) (hAy : Ay.PosDef)
    {Mx My : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hMx : IsApproxMinOracle Ax 0 ⊤ Mx) (hMy : IsApproxMinOracle Ay 0 ⊤ My)
    (σ η : ℝ) (x0 y0 : EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    (oracleIter Mx My η (modelQuad1D σ) x0 y0 (t + 1)).1 =
      (1 - η) • (oracleIter Mx My η (modelQuad1D σ) x0 y0 t).1 -
        (η * σ) • (oracleIter Mx My η (modelQuad1D σ) x0 y0 t).2 ∧
    (oracleIter Mx My η (modelQuad1D σ) x0 y0 (t + 1)).2 =
      (η * σ) • (oracleIter Mx My η (modelQuad1D σ) x0 y0 t).1 +
        (1 - η) • (oracleIter Mx My η (modelQuad1D σ) x0 y0 t).2 := by
  set p := oracleIter Mx My η (modelQuad1D σ) x0 y0 t
  have hmx : Mx (fun x' => modelQuad1D σ (x', p.2)) p.1 = (-σ) • p.2 :=
    exactOracle_eq_uniqueMin hAx hMx (isUniqueMinOn_modelQuad1D_x σ p.2)
  have hmy : My (fun y' => -modelQuad1D σ (p.1, y')) p.2 = σ • p.1 :=
    exactOracle_eq_uniqueMin hAy hMy (isUniqueMinOn_modelQuad1D_y σ p.1)
  rw [oracleIter_succ]
  exact ⟨by rw [oracleStep_fst, hmx, smul_smul, mul_neg, neg_smul, ← sub_eq_add_neg],
    by rw [oracleStep_snd, hmy, smul_smul, add_comm]⟩

/-- Exact 1-step coordinate recurrence for `modelQuad1D σ` under any exact minimization
oracles `Mx, My` on positive-definite `1 × 1` matrices `Ax, Ay`. -/
theorem modelQuad1D_one_step_coord {Ax Ay : Matrix (Fin 1) (Fin 1) ℝ}
    (hAx : Ax.PosDef) (hAy : Ay.PosDef)
    {Mx My : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hMx : IsApproxMinOracle Ax 0 ⊤ Mx) (hMy : IsApproxMinOracle Ay 0 ⊤ My)
    (σ η : ℝ) (x0 y0 : EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    (oracleIter Mx My η (modelQuad1D σ) x0 y0 (t + 1)).1.ofLp 0 =
      (1 - η) * (oracleIter Mx My η (modelQuad1D σ) x0 y0 t).1.ofLp 0 -
        η * σ * (oracleIter Mx My η (modelQuad1D σ) x0 y0 t).2.ofLp 0 ∧
    (oracleIter Mx My η (modelQuad1D σ) x0 y0 (t + 1)).2.ofLp 0 =
      η * σ * (oracleIter Mx My η (modelQuad1D σ) x0 y0 t).1.ofLp 0 +
        (1 - η) * (oracleIter Mx My η (modelQuad1D σ) x0 y0 t).2.ofLp 0 := by
  obtain ⟨h1, h2⟩ := modelQuad1D_one_step hAx hAy hMx hMy σ η x0 y0 t
  exact ⟨by rw [h1]; simp [mul_assoc], by rw [h2]; simp [mul_assoc]⟩

/-- Exact 1-step squared-norm recurrence on `modelQuad1D σ`:
`‖x_{t+1}‖² + ‖y_{t+1}‖² = ((1 - η)² + η² σ²) (‖x_t‖² + ‖y_t‖²)`. -/
theorem modelQuad1D_normSq_succ {Ax Ay : Matrix (Fin 1) (Fin 1) ℝ}
    (hAx : Ax.PosDef) (hAy : Ay.PosDef)
    {Mx My : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hMx : IsApproxMinOracle Ax 0 ⊤ Mx) (hMy : IsApproxMinOracle Ay 0 ⊤ My)
    (σ η : ℝ) (x0 y0 : EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    ‖(oracleIter Mx My η (modelQuad1D σ) x0 y0 (t + 1)).1‖ ^ 2 +
      ‖(oracleIter Mx My η (modelQuad1D σ) x0 y0 (t + 1)).2‖ ^ 2 =
      ((1 - η) ^ 2 + η ^ 2 * σ ^ 2) *
        (‖(oracleIter Mx My η (modelQuad1D σ) x0 y0 t).1‖ ^ 2 +
          ‖(oracleIter Mx My η (modelQuad1D σ) x0 y0 t).2‖ ^ 2) := by
  obtain ⟨hx, hy⟩ := modelQuad1D_one_step_coord hAx hAy hMx hMy σ η x0 y0 t
  simp only [euclideanFin1_norm_sq, hx, hy]
  ring

/-- Closed-form `t`-step squared-norm formula on `modelQuad1D σ`:
`‖x_t‖² + ‖y_t‖² = ((1 - η)² + η² σ²)^t (‖x_0‖² + ‖y_0‖²)`. -/
theorem modelQuad1D_normSq_iter {Ax Ay : Matrix (Fin 1) (Fin 1) ℝ}
    (hAx : Ax.PosDef) (hAy : Ay.PosDef)
    {Mx My : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hMx : IsApproxMinOracle Ax 0 ⊤ Mx) (hMy : IsApproxMinOracle Ay 0 ⊤ My)
    (σ η : ℝ) (x0 y0 : EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    ‖(oracleIter Mx My η (modelQuad1D σ) x0 y0 t).1‖ ^ 2 +
      ‖(oracleIter Mx My η (modelQuad1D σ) x0 y0 t).2‖ ^ 2 =
      ((1 - η) ^ 2 + η ^ 2 * σ ^ 2) ^ t * (‖x0‖ ^ 2 + ‖y0‖ ^ 2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [modelQuad1D_normSq_succ hAx hAy hMx hMy σ η x0 y0 t, ih,
      pow_succ' ((1 - η) ^ 2 + η ^ 2 * σ ^ 2) t, mul_assoc]

/-- Exact 2-step coordinate recurrence on `modelQuad1D σ` (repairing `gecco.tex:498`):
`x_{t+2} = ((1 - η)² - η² σ²) x_t - 2 η (1 - η) σ y_t` and
`y_{t+2} = 2 η (1 - η) σ x_t + ((1 - η)² - η² σ²) y_t`. -/
theorem modelQuad1D_two_step_coord {Ax Ay : Matrix (Fin 1) (Fin 1) ℝ}
    (hAx : Ax.PosDef) (hAy : Ay.PosDef)
    {Mx My : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hMx : IsApproxMinOracle Ax 0 ⊤ Mx) (hMy : IsApproxMinOracle Ay 0 ⊤ My)
    (σ η : ℝ) (x0 y0 : EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    (oracleIter Mx My η (modelQuad1D σ) x0 y0 (t + 2)).1.ofLp 0 =
      ((1 - η) ^ 2 - η ^ 2 * σ ^ 2) *
        (oracleIter Mx My η (modelQuad1D σ) x0 y0 t).1.ofLp 0 -
        2 * η * (1 - η) * σ * (oracleIter Mx My η (modelQuad1D σ) x0 y0 t).2.ofLp 0 ∧
    (oracleIter Mx My η (modelQuad1D σ) x0 y0 (t + 2)).2.ofLp 0 =
      2 * η * (1 - η) * σ *
        (oracleIter Mx My η (modelQuad1D σ) x0 y0 t).1.ofLp 0 +
        ((1 - η) ^ 2 - η ^ 2 * σ ^ 2) *
          (oracleIter Mx My η (modelQuad1D σ) x0 y0 t).2.ofLp 0 := by
  obtain ⟨hx1, hy1⟩ := modelQuad1D_one_step_coord hAx hAy hMx hMy σ η x0 y0 t
  obtain ⟨hx2, hy2⟩ := modelQuad1D_one_step_coord hAx hAy hMx hMy σ η x0 y0 (t + 1)
  exact ⟨by rw [hx2, hx1, hy1]; ring, by rw [hy2, hx1, hy1]; ring⟩

/-- Exact 2-step vector recurrence on `modelQuad1D σ`. -/
theorem modelQuad1D_two_step {Ax Ay : Matrix (Fin 1) (Fin 1) ℝ} (hAx : Ax.PosDef) (hAy : Ay.PosDef)
    {Mx My : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hMx : IsApproxMinOracle Ax 0 ⊤ Mx) (hMy : IsApproxMinOracle Ay 0 ⊤ My)
    (σ η : ℝ) (x0 y0 : EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    (oracleIter Mx My η (modelQuad1D σ) x0 y0 (t + 2)).1 =
      ((1 - η) ^ 2 - η ^ 2 * σ ^ 2) •
        (oracleIter Mx My η (modelQuad1D σ) x0 y0 t).1 -
        (2 * η * (1 - η) * σ) • (oracleIter Mx My η (modelQuad1D σ) x0 y0 t).2 ∧
    (oracleIter Mx My η (modelQuad1D σ) x0 y0 (t + 2)).2 =
      (2 * η * (1 - η) * σ) • (oracleIter Mx My η (modelQuad1D σ) x0 y0 t).1 +
        ((1 - η) ^ 2 - η ^ 2 * σ ^ 2) •
          (oracleIter Mx My η (modelQuad1D σ) x0 y0 t).2 := by
  obtain ⟨hx, hy⟩ := modelQuad1D_two_step_coord hAx hAy hMx hMy σ η x0 y0 t
  constructor <;> rw [euclideanFin1_ext_iff]
  · simpa [mul_assoc] using hx
  · simpa [mul_assoc] using hy

/-- Specialization of `etaThreshold` to exact oracles (`ρ = 0`):
`\bar{\eta}(\sigma, 0) = 2 / (1 + \sigma^2)` (`gecco.tex:499`). -/
theorem etaThreshold_zero (σ : ℝ) :
    etaThreshold σ 0 = 2 / (1 + σ ^ 2) := by
  simp [etaThreshold_def]

private lemma one_sub_sq_add_mul_sq_lt_one_iff {η σ : ℝ} (hη : 0 < η) :
    (1 - η) ^ 2 + η ^ 2 * σ ^ 2 < 1 ↔ η < 2 / (1 + σ ^ 2) := by
  rw [lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> by_contra! hle <;> nlinarith

private lemma tendsto_prod_zero_iff_normSq_tendsto_zero
    (p : ℕ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    Tendsto p atTop (𝓝 (0, 0)) ↔
      Tendsto (fun t => ‖(p t).1‖ ^ 2 + ‖(p t).2‖ ^ 2) atTop (𝓝 0) := by
  constructor
  · intro hp
    have hcont : Continuous
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
          ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := by fun_prop
    have h0 : (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
        ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) (0, 0) = 0 := by simp
    exact h0 ▸ (hcont.tendsto (0, 0)).comp hp
  · intro hnorm
    have h1 : Tendsto (fun t => ‖(p t).1‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm
        (fun t => sq_nonneg _) (fun t => le_add_of_nonneg_right (sq_nonneg _))
    have h2 : Tendsto (fun t => ‖(p t).2‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm
        (fun t => sq_nonneg _) (fun t => le_add_of_nonneg_left (sq_nonneg _))
    have hp1 : Tendsto (fun t => (p t).1) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1' : Tendsto (fun t => Real.sqrt (‖(p t).1‖ ^ 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h1
      simpa [Real.sqrt_sq (norm_nonneg _)] using h1'
    have hp2 : Tendsto (fun t => (p t).2) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h2' : Tendsto (fun t => Real.sqrt (‖(p t).2‖ ^ 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h2
      simpa [Real.sqrt_sq (norm_nonneg _)] using h2'
    simpa [nhds_prod_eq] using hp1.prodMk hp2

/-- Necessity and sufficiency of `\eta < 2 / (1 + \sigma^2)` on `modelQuad1D σ`
(`gecco.tex:499`): for any `η > 0`, `(x0, y0) ≠ (0, 0)`, and exact minimization oracles
`Mx, My`, the iterates converge to `(0, 0)` if and only if `\eta < 2 / (1 + \sigma^2)`. -/
theorem modelQuad1D_tendsto_zero_iff {Ax Ay : Matrix (Fin 1) (Fin 1) ℝ}
    (hAx : Ax.PosDef) (hAy : Ay.PosDef)
    {Mx My : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hMx : IsApproxMinOracle Ax 0 ⊤ Mx) (hMy : IsApproxMinOracle Ay 0 ⊤ My)
    (σ : ℝ) {η : ℝ} (hη : 0 < η) {x0 y0 : EuclideanSpace ℝ (Fin 1)}
    (h0 : (x0, y0) ≠ (0, 0)) :
    Tendsto (fun t => oracleIter Mx My η (modelQuad1D σ) x0 y0 t) atTop (𝓝 (0, 0)) ↔
      η < 2 / (1 + σ ^ 2) := by
  rw [tendsto_prod_zero_iff_normSq_tendsto_zero]
  simp_rw [modelQuad1D_normSq_iter hAx hAy hMx hMy σ η x0 y0]
  set r : ℝ := (1 - η) ^ 2 + η ^ 2 * σ ^ 2
  set C : ℝ := ‖x0‖ ^ 2 + ‖y0‖ ^ 2
  have hr0 : 0 ≤ r := by positivity
  have hC : 0 < C := by
    by_contra! hle
    have hx0 : x0 = 0 := by
      simpa using (by nlinarith [sq_nonneg ‖x0‖, sq_nonneg ‖y0‖] : ‖x0‖ ^ 2 = 0)
    have hy0 : y0 = 0 := by
      simpa using (by nlinarith [sq_nonneg ‖x0‖, sq_nonneg ‖y0‖] : ‖y0‖ ^ 2 = 0)
    exact h0 (Prod.ext hx0 hy0)
  rw [← one_sub_sq_add_mul_sq_lt_one_iff hη]
  change Tendsto (fun t => r ^ t * C) atTop (𝓝 0) ↔ r < 1
  constructor
  · intro ht
    by_contra! hr1
    have hle : ∀ t : ℕ, C ≤ r ^ t * C := fun t => le_mul_of_one_le_left hC.le (one_le_pow₀ hr1)
    linarith [ge_of_tendsto ht (Filter.Eventually.of_forall hle)]
  · intro hr1
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const C

/-- Equivalence between convergence on `modelQuad1D σ` and `η < etaThreshold σ 0`. -/
theorem modelQuad1D_tendsto_zero_iff_lt_etaThreshold {Ax Ay : Matrix (Fin 1) (Fin 1) ℝ}
    (hAx : Ax.PosDef) (hAy : Ay.PosDef)
    {Mx My : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hMx : IsApproxMinOracle Ax 0 ⊤ Mx) (hMy : IsApproxMinOracle Ay 0 ⊤ My)
    (σ : ℝ) {η : ℝ} (hη : 0 < η) {x0 y0 : EuclideanSpace ℝ (Fin 1)}
    (h0 : (x0, y0) ≠ (0, 0)) :
    Tendsto (fun t => oracleIter Mx My η (modelQuad1D σ) x0 y0 t) atTop (𝓝 (0, 0)) ↔
      η < etaThreshold σ 0 := by
  rw [etaThreshold_zero]
  exact modelQuad1D_tendsto_zero_iff hAx hAy hMx hMy σ hη h0

/-- Exact squared-norm identity for RARL (`η = 1`, `gecco.tex:501`):
`‖x_t‖² + ‖y_t‖² = σ^{2t} (‖x_0‖² + ‖y_0‖²)`. -/
theorem modelQuad1D_rarl_normSq {Ax Ay : Matrix (Fin 1) (Fin 1) ℝ}
    (hAx : Ax.PosDef) (hAy : Ay.PosDef)
    {Mx My : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hMx : IsApproxMinOracle Ax 0 ⊤ Mx) (hMy : IsApproxMinOracle Ay 0 ⊤ My)
    (σ : ℝ) (x0 y0 : EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    ‖(oracleIter Mx My 1 (modelQuad1D σ) x0 y0 t).1‖ ^ 2 +
      ‖(oracleIter Mx My 1 (modelQuad1D σ) x0 y0 t).2‖ ^ 2 =
      σ ^ (2 * t) * (‖x0‖ ^ 2 + ‖y0‖ ^ 2) := by
  rw [modelQuad1D_normSq_iter hAx hAy hMx hMy σ 1 x0 y0 t]
  have hbase : (1 - (1 : ℝ)) ^ 2 + (1 : ℝ) ^ 2 * σ ^ 2 = σ ^ 2 := by ring
  rw [hbase, ← pow_mul]

/-- Non-contraction of RARL (`η = 1`) when `σ ≥ 1` (`gecco.tex:501-502`):
`‖x_0‖² + ‖y_0‖² ≤ ‖x_t‖² + ‖y_t‖²` for all `t : ℕ`. -/
theorem modelQuad1D_rarl_normSq_ge {Ax Ay : Matrix (Fin 1) (Fin 1) ℝ}
    (hAx : Ax.PosDef) (hAy : Ay.PosDef)
    {Mx My : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hMx : IsApproxMinOracle Ax 0 ⊤ Mx) (hMy : IsApproxMinOracle Ay 0 ⊤ My)
    {σ : ℝ} (hσ : 1 ≤ σ) (x0 y0 : EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    ‖x0‖ ^ 2 + ‖y0‖ ^ 2 ≤
      ‖(oracleIter Mx My 1 (modelQuad1D σ) x0 y0 t).1‖ ^ 2 +
        ‖(oracleIter Mx My 1 (modelQuad1D σ) x0 y0 t).2‖ ^ 2 := by
  rw [modelQuad1D_rarl_normSq hAx hAy hMx hMy σ x0 y0 t]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hσ)

/-- Non-convergence of RARL (`η = 1`) when `σ ≥ 1` from any nonzero initialization
`(x0, y0) ≠ (0, 0)` (`gecco.tex:501-502`). -/
theorem modelQuad1D_rarl_not_tendsto {Ax Ay : Matrix (Fin 1) (Fin 1) ℝ}
    (hAx : Ax.PosDef) (hAy : Ay.PosDef)
    {Mx My : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hMx : IsApproxMinOracle Ax 0 ⊤ Mx) (hMy : IsApproxMinOracle Ay 0 ⊤ My)
    {σ : ℝ} (hσ : 1 ≤ σ) {x0 y0 : EuclideanSpace ℝ (Fin 1)} (h0 : (x0, y0) ≠ (0, 0)) :
    ¬ Tendsto (fun t => oracleIter Mx My 1 (modelQuad1D σ) x0 y0 t) atTop (𝓝 (0, 0)) := by
  rw [modelQuad1D_tendsto_zero_iff hAx hAy hMx hMy σ one_pos h0, lt_div_iff₀ (by positivity)]
  nlinarith

/-! ### Section 3: Simultaneous Gradient Comparison -/

/-- The `2 × 2` complex Jacobian matrix of the simultaneous gradient update on `modelQuad1D σ`
(`gecco.tex:505-516`): `[[1 - η, -η σ], [η σ, 1 - η]]`. -/
noncomputable def simGradMatrix (η σ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(1 - η : ℂ), -(η * σ : ℂ)], ![(η * σ : ℂ), (1 - η : ℂ)]]

lemma simGradMatrix_def (η σ : ℝ) :
    simGradMatrix η σ = ![![(1 - η : ℂ), -(η * σ : ℂ)], ![(η * σ : ℂ), (1 - η : ℂ)]] := by
  rfl

/-- Exact characteristic polynomial of `simGradMatrix η σ`:
`\det(\lambda I - M) = (\lambda - (1 - \eta))^2 + (\eta \sigma)^2`. -/
theorem det_sub_simGradMatrix (η σ : ℝ) (lam : ℂ) :
    Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - simGradMatrix η σ) =
      (lam - (1 - η : ℂ)) ^ 2 + (η * σ : ℂ) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp [simGradMatrix]
  ring

/-- Eigenvalue characterization for `simGradMatrix η σ` (`gecco.tex:518`):
`\det(\lambda I - M) = 0` iff `\lambda = (1 - \eta) + i \eta \sigma` or
`\lambda = (1 - \eta) - i \eta \sigma`. -/
theorem det_sub_simGradMatrix_eq_zero_iff (η σ : ℝ) (lam : ℂ) :
    Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - simGradMatrix η σ) = 0 ↔
      lam = (1 - η : ℂ) + Complex.I * (η * σ : ℂ) ∨
        lam = (1 - η : ℂ) - Complex.I * (η * σ : ℂ) := by
  rw [det_sub_simGradMatrix]
  have hfac : (lam - (1 - η : ℂ)) ^ 2 + (η * σ : ℂ) ^ 2 =
      (lam - ((1 - η : ℂ) + Complex.I * (η * σ : ℂ))) *
        (lam - ((1 - η : ℂ) - Complex.I * (η * σ : ℂ))) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Modulus of every complex eigenvalue of `simGradMatrix η σ` (`gecco.tex:518`):
`‖\lambda‖ = ((1 - \eta)^2 + \eta^2 \sigma^2)^{1/2}`. -/
theorem norm_eigenvalue_simGradMatrix {η σ : ℝ} {lam : ℂ}
    (hlam : Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - simGradMatrix η σ) = 0) :
    ‖lam‖ = Real.sqrt ((1 - η) ^ 2 + η ^ 2 * σ ^ 2) := by
  rw [det_sub_simGradMatrix_eq_zero_iff] at hlam
  rcases hlam with rfl | rfl <;>
  · rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp
    ring_nf

/-- Stability threshold for the simultaneous gradient update (`gecco.tex:519`):
for `η > 0`, every eigenvalue `λ` of `simGradMatrix η σ` satisfies `‖λ‖ < 1` if and only if
`\eta < 2 / (1 + \sigma^2)`. -/
theorem norm_eigenvalue_simGradMatrix_lt_one_iff {η σ : ℝ} (hη : 0 < η) {lam : ℂ}
    (hlam : Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - simGradMatrix η σ) = 0) :
    ‖lam‖ < 1 ↔ η < 2 / (1 + σ ^ 2) := by
  rw [norm_eigenvalue_simGradMatrix hlam, Real.sqrt_lt' one_pos, one_pow]
  exact one_sub_sq_add_mul_sq_lt_one_iff hη

end

end Papers.arxiv_2103_15985
