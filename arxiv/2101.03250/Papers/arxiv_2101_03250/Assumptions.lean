module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giang T. Nguyen, Oscar Peralta, "Wong--Zakai approximations with convergence rate for stochastic
differential equations with regime switching", arXiv:2101.03250, https://arxiv.org/abs/2101.03250.
Original paper copyright (c) 2021 Giang T. Nguyen and Oscar Peralta, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2101_03250.Regularity
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity

/-!
# Standing Coefficient Assumptions for Regime-Switching SDEs

Standing regularity, linear-growth, Lipschitz, uniform ellipticity, and time-derivative bounds on
the regime-dependent drift `μ` and diffusion `σ`, together with derived regularity/growth lemmas
for the Stratonovich correction `μ - (1/2) σ ∂₂ σ` and Lamperti coefficient quotients, plus
constant-coefficient witnesses.

## Main declarations

* `Papers.arxiv_2101_03250.HasSigmaBounds`, `HasSigmaTimeDerivBound`: uniform two-sided positive
  ellipticity bounds `0 < v < σ i t x < V` and uniform normalized time-derivative bound
  `|∂₁ (σ i) (t, x)| / (σ i t x)² ≤ K`.
* `Papers.arxiv_2101_03250.RegimeSDEAssump1`, `RegimeSDEAssump2`: standing coefficient hypotheses
  for well-posedness of regime-switching SDEs and Wong--Zakai / Lamperti approximations.
* `Papers.arxiv_2101_03250.RegimeSDEAssump1.sigma_mul_partial2_locLip`,
  `RegimeSDEAssump1.sigma_mul_partial2_linearGrowth`,
  `RegimeSDEAssump1.mu_sub_half_sigma_partial2_c00`,
  `RegimeSDEAssump1.mu_sub_half_sigma_partial2_locLip`,
  `RegimeSDEAssump1.mu_sub_half_sigma_partial2_linearGrowth`: Stratonovich drift regularity and
  growth consequences.
* `Papers.arxiv_2101_03250.regimeSDEAssump1_const`, `regimeSDEAssump2_const`: constant-coefficient
  witnesses.

## Source correspondence

* `On_Wong_Zakai_approximations_for_MMSDE.tex`:
  * Section 2 (Assumption 1, lines 409--424): `RegimeSDEAssump1`.
  * Section 3.1 (Assumption 2, lines 435--445): `HasSigmaBounds`,
    `HasSigmaTimeDerivBound`, `RegimeSDEAssump2`.
  * Section 4 (Proposition 4.1, lines 617--636): `sigma_mul_partial2_*` and
    `mu_sub_half_sigma_partial2_*`.
  * Section 6 (line 990) and Appendix Lemma 7.1 (lines 1010--1209): constant witnesses and
    quotient bounds.
-/

public section

namespace Papers.arxiv_2101_03250

/-! ### 1. Uniform Diffusion and Time-Derivative Bounds -/

section Bounds

/-- Uniform two-sided positive bounds `0 < v < σ i t x < V` across all regimes `i`, times
`0 ≤ t`, and states `x`. -/
@[expose] def HasSigmaBounds {E : Type*} (σ : E → ℝ → ℝ → ℝ) (v V : ℝ) : Prop :=
  0 < v ∧ v < V ∧ ∀ i, ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, v < σ i t x ∧ σ i t x < V

@[grind =]
theorem hasSigmaBounds_iff {E : Type*} (σ : E → ℝ → ℝ → ℝ) (v V : ℝ) :
    HasSigmaBounds σ v V ↔
      0 < v ∧ v < V ∧ ∀ i, ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, v < σ i t x ∧ σ i t x < V := Iff.rfl

theorem HasSigmaBounds.v_pos {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (h : HasSigmaBounds σ v V) : 0 < v := h.1

theorem HasSigmaBounds.v_lt_V {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (h : HasSigmaBounds σ v V) : v < V := h.2.1

theorem HasSigmaBounds.V_pos {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (h : HasSigmaBounds σ v V) : 0 < V := h.1.trans h.2.1

theorem HasSigmaBounds.lt_sigma {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (h : HasSigmaBounds σ v V) (i : E) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : v < σ i t x :=
  (h.2.2 i t ht x).1

theorem HasSigmaBounds.sigma_lt {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (h : HasSigmaBounds σ v V) (i : E) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : σ i t x < V :=
  (h.2.2 i t ht x).2

theorem HasSigmaBounds.sigma_pos {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (h : HasSigmaBounds σ v V) (i : E) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : 0 < σ i t x :=
  h.1.trans (h.lt_sigma i ht x)

theorem HasSigmaBounds.sigma_ne_zero {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (h : HasSigmaBounds σ v V) (i : E) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : σ i t x ≠ 0 :=
  (h.sigma_pos i ht x).ne'

theorem HasSigmaBounds.le_abs_sigma {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (h : HasSigmaBounds σ v V) (i : E) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : v ≤ |σ i t x| :=
  (h.lt_sigma i ht x).le.trans (le_abs_self _)

theorem HasSigmaBounds.abs_sigma_lt {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (h : HasSigmaBounds σ v V) (i : E) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : |σ i t x| < V := by
  rw [abs_of_pos (h.sigma_pos i ht x)]
  exact h.sigma_lt i ht x

theorem HasSigmaBounds.abs_sigma_le {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (h : HasSigmaBounds σ v V) (i : E) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : |σ i t x| ≤ V :=
  (h.abs_sigma_lt i ht x).le

theorem HasSigmaBounds.inv_sigma_pos {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (h : HasSigmaBounds σ v V) (i : E) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : 0 < (σ i t x)⁻¹ :=
  inv_pos.mpr (h.sigma_pos i ht x)

theorem HasSigmaBounds.inv_sigma_lt_inv_v {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (h : HasSigmaBounds σ v V) (i : E) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : (σ i t x)⁻¹ < v⁻¹ :=
  (inv_lt_inv₀ (h.sigma_pos i ht x) h.v_pos).mpr (h.lt_sigma i ht x)

theorem HasSigmaBounds.inv_V_lt_inv_sigma {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (h : HasSigmaBounds σ v V) (i : E) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : V⁻¹ < (σ i t x)⁻¹ :=
  (inv_lt_inv₀ h.V_pos (h.sigma_pos i ht x)).mpr (h.sigma_lt i ht x)

theorem HasSigmaBounds.v_sq_le_abs_sigma_sq {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (h : HasSigmaBounds σ v V) (i : E) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    v ^ 2 ≤ |(σ i t x) ^ 2| := by
  rw [abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (by linarith [h.v_pos, h.lt_sigma i ht x]) (h.lt_sigma i ht x).le

/-- Uniform bound `|∂₁^+ (σ i) (t, x)| / (σ i t x)² ≤ K` with `K > 0` across all regimes, times
`0 ≤ t`, and states `x`. -/
@[expose] def HasSigmaTimeDerivBound {E : Type*} (σ : E → ℝ → ℝ → ℝ) (K : ℝ) : Prop :=
  0 < K ∧ ∀ i, ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, |partial1Within (σ i) t x| / (σ i t x) ^ 2 ≤ K

@[grind =]
theorem hasSigmaTimeDerivBound_iff {E : Type*} (σ : E → ℝ → ℝ → ℝ) (K : ℝ) :
    HasSigmaTimeDerivBound σ K ↔
      0 < K ∧ ∀ i, ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, |partial1Within (σ i) t x| / (σ i t x) ^ 2 ≤ K :=
  Iff.rfl

theorem HasSigmaTimeDerivBound.pos {E : Type*} {σ : E → ℝ → ℝ → ℝ} {K : ℝ}
    (h : HasSigmaTimeDerivBound σ K) : 0 < K := h.1

theorem HasSigmaTimeDerivBound.div_sq_le {E : Type*} {σ : E → ℝ → ℝ → ℝ} {K : ℝ}
    (h : HasSigmaTimeDerivBound σ K) (i : E) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |partial1Within (σ i) t x| / (σ i t x) ^ 2 ≤ K := h.2 i t ht x

theorem HasSigmaTimeDerivBound.abs_div_sq_le {E : Type*} {σ : E → ℝ → ℝ → ℝ} {K : ℝ}
    (h : HasSigmaTimeDerivBound σ K) (i : E) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |partial1Within (σ i) t x / (σ i t x) ^ 2| ≤ K := by
  simpa only [abs_div, abs_sq] using h.div_sq_le i ht x

end Bounds

/-! ### 2. Standing Coefficient Hypotheses -/

section Assumptions

/-- Regularity, linear-growth, and Lipschitz conditions on the regime-dependent drift `μ` and
diffusion `σ` on `[0, ∞) × ℝ` ensuring well-posedness of regime-switching SDEs. -/
structure RegimeSDEAssump1 {E : Type*} (μ σ : E → ℝ → ℝ → ℝ) : Prop where
  /-- Joint continuity `𝒞^{0,0}([0, ∞) × ℝ)` of each drift coefficient `μ i`. -/
  mu_c00 : ∀ i, IsC00HalfPlane (μ i)
  /-- Linear growth of each drift coefficient `μ i` on `t ≥ 0`. -/
  mu_linearGrowth : ∀ i, HasLinearGrowth (μ i)
  /-- Half-plane local Lipschitz continuity of each drift coefficient `μ i`. -/
  mu_locLip : ∀ i, IsLocallyLipschitzHalfPlane (μ i)
  /-- Continuous first-order partial differentiability `𝒞^{1,1}([0, ∞) × ℝ)` of `σ i`. -/
  sigma_c11 : ∀ i, IsC11HalfPlane (σ i)
  /-- Linear growth of each diffusion coefficient `σ i` on `t ≥ 0`. -/
  sigma_linearGrowth : ∀ i, HasLinearGrowth (σ i)
  /-- Half-plane local Lipschitz continuity of each diffusion coefficient `σ i`. -/
  sigma_locLip : ∀ i, IsLocallyLipschitzHalfPlane (σ i)
  /-- Uniform second-entry Lipschitz continuity of each diffusion coefficient `σ i`. -/
  sigma_sndLip : ∀ i, IsSecondEntryLipschitz (σ i)
  /-- Half-plane local Lipschitz continuity of `∂₁^+ (σ i)`. -/
  partial1_sigma_locLip : ∀ i, IsLocallyLipschitzHalfPlane (partial1Within (σ i))
  /-- Half-plane local Lipschitz continuity of `∂₂ (σ i)`. -/
  partial2_sigma_locLip : ∀ i, IsLocallyLipschitzHalfPlane (partial2 (σ i))

@[grind =]
theorem regimeSDEAssump1_iff {E : Type*} (μ σ : E → ℝ → ℝ → ℝ) :
    RegimeSDEAssump1 μ σ ↔
      (∀ i, IsC00HalfPlane (μ i)) ∧ (∀ i, HasLinearGrowth (μ i)) ∧
        (∀ i, IsLocallyLipschitzHalfPlane (μ i)) ∧ (∀ i, IsC11HalfPlane (σ i)) ∧
        (∀ i, HasLinearGrowth (σ i)) ∧ (∀ i, IsLocallyLipschitzHalfPlane (σ i)) ∧
        (∀ i, IsSecondEntryLipschitz (σ i)) ∧
        (∀ i, IsLocallyLipschitzHalfPlane (partial1Within (σ i))) ∧
        (∀ i, IsLocallyLipschitzHalfPlane (partial2 (σ i))) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩⟩

/-- Uniform positive boundedness and time-derivative control on `σ` on `[0, ∞) × ℝ` required for
the Lamperti transform and Wong--Zakai approximations. -/
structure RegimeSDEAssump2 {E : Type*} (σ : E → ℝ → ℝ → ℝ) : Prop where
  /-- Existence of uniform positive lower and upper bounds `0 < v < σ i t x < V` on `t ≥ 0`. -/
  exists_bounds : ∃ v V, HasSigmaBounds σ v V
  /-- Existence of a uniform bound `|∂₁^+ (σ i) (t, x)| / (σ i t x)² ≤ K` on `t ≥ 0`. -/
  exists_timeDeriv_bound : ∃ K, HasSigmaTimeDerivBound σ K

@[grind =]
theorem regimeSDEAssump2_iff {E : Type*} (σ : E → ℝ → ℝ → ℝ) :
    RegimeSDEAssump2 σ ↔
      (∃ v V, HasSigmaBounds σ v V) ∧ (∃ K, HasSigmaTimeDerivBound σ K) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

end Assumptions

/-! ### 3. Derived Stratonovich Drift, Quotient Consequences, and Witnesses -/

section Consequences

/-- Under `RegimeSDEAssump1`, the spatial derivative `∂₂ (σ i)` is uniformly bounded on `t ≥ 0`. -/
theorem RegimeSDEAssump1.abs_partial2_sigma_le {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h : RegimeSDEAssump1 μ σ) (i : E) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, |partial2 (σ i) t x| ≤ B := by
  obtain ⟨B, hB⟩ := h.sigma_sndLip i
  exact ⟨B, hB.pos, fun _ ht x ↦
    hB.abs_partial2_le_of_differentiableAt ht ((h.sigma_c11 i).differentiable_snd ht x)⟩

/-- Under `RegimeSDEAssump1`, `σ i * ∂₂ (σ i)` is jointly continuous on `[0, ∞) × ℝ`. -/
theorem RegimeSDEAssump1.sigma_mul_partial2_c00 {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h : RegimeSDEAssump1 μ σ) (i : E) :
    IsC00HalfPlane (fun t x ↦ σ i t x * partial2 (σ i) t x) :=
  (h.sigma_c11 i).isC00HalfPlane.mul (h.sigma_c11 i).continuousOn_partial2

/-- Under `RegimeSDEAssump1`, `σ i * ∂₂ (σ i)` is locally Lipschitz on `[0, ∞) × ℝ`. -/
theorem RegimeSDEAssump1.sigma_mul_partial2_locLip {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h : RegimeSDEAssump1 μ σ) (i : E) :
    IsLocallyLipschitzHalfPlane (fun t x ↦ σ i t x * partial2 (σ i) t x) :=
  (h.sigma_locLip i).mul (h.partial2_sigma_locLip i)

/-- Under `RegimeSDEAssump1`, `σ i * ∂₂ (σ i)` has linear growth on `t ≥ 0`. -/
theorem RegimeSDEAssump1.sigma_mul_partial2_linearGrowth {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h : RegimeSDEAssump1 μ σ) (i : E) :
    HasLinearGrowth (fun t x ↦ σ i t x * partial2 (σ i) t x) :=
  (h.sigma_linearGrowth i).mul_partial2_of_sndLip (h.sigma_sndLip i)
    fun _ ht ↦ (h.sigma_c11 i).differentiable_snd ht

/-- Under `RegimeSDEAssump1`, the Stratonovich-corrected drift `μ i - (1 / 2) * σ i * ∂₂ (σ i)`
is jointly continuous on `[0, ∞) × ℝ`. -/
theorem RegimeSDEAssump1.mu_sub_half_sigma_partial2_c00 {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h : RegimeSDEAssump1 μ σ) (i : E) :
    IsC00HalfPlane (fun t x ↦ μ i t x - (1 / 2 : ℝ) * (σ i t x * partial2 (σ i) t x)) :=
  (h.mu_c00 i).sub ((h.sigma_mul_partial2_c00 i).const_mul (1 / 2))

/-- Under `RegimeSDEAssump1`, the Stratonovich-corrected drift `μ i - (1 / 2) * σ i * ∂₂ (σ i)`
is locally Lipschitz on `[0, ∞) × ℝ`. -/
theorem RegimeSDEAssump1.mu_sub_half_sigma_partial2_locLip {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h : RegimeSDEAssump1 μ σ) (i : E) :
    IsLocallyLipschitzHalfPlane
      (fun t x ↦ μ i t x - (1 / 2 : ℝ) * (σ i t x * partial2 (σ i) t x)) :=
  (h.mu_locLip i).sub ((h.sigma_mul_partial2_locLip i).const_mul (1 / 2))

/-- Under `RegimeSDEAssump1`, the Stratonovich-corrected drift `μ i - (1 / 2) * σ i * ∂₂ (σ i)`
has linear growth on `t ≥ 0`. -/
theorem RegimeSDEAssump1.mu_sub_half_sigma_partial2_linearGrowth {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h : RegimeSDEAssump1 μ σ) (i : E) :
    HasLinearGrowth (fun t x ↦ μ i t x - (1 / 2 : ℝ) * (σ i t x * partial2 (σ i) t x)) :=
  (h.mu_linearGrowth i).sub ((h.sigma_mul_partial2_linearGrowth i).const_mul (1 / 2))

/-- Under `RegimeSDEAssump1` and `RegimeSDEAssump2`, `(σ i)⁻¹` is locally Lipschitz on
`[0, ∞) × ℝ`. -/
theorem inv_sigma_locLip {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (i : E) :
    IsLocallyLipschitzHalfPlane (fun t x ↦ (σ i t x)⁻¹) := by
  obtain ⟨v, _, hb⟩ := h₂.exists_bounds
  exact (h₁.sigma_locLip i).inv_of_pos_bound hb.v_pos fun _ ht x ↦ hb.le_abs_sigma i ht x

/-- Under `RegimeSDEAssump1` and `RegimeSDEAssump2`, `μ i / σ i` is jointly continuous on
`[0, ∞) × ℝ`. -/
theorem mu_div_sigma_c00 {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (i : E) :
    IsC00HalfPlane (fun t x ↦ μ i t x / σ i t x) := by
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  exact (h₁.mu_c00 i).div (h₁.sigma_c11 i).isC00HalfPlane fun p hp ↦
    hb.sigma_ne_zero i hp.1 p.2

/-- Under `RegimeSDEAssump1` and `RegimeSDEAssump2`, `μ i / σ i` is locally Lipschitz on
`[0, ∞) × ℝ`. -/
theorem mu_div_sigma_locLip {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (i : E) :
    IsLocallyLipschitzHalfPlane (fun t x ↦ μ i t x / σ i t x) := by
  obtain ⟨v, _, hb⟩ := h₂.exists_bounds
  exact (h₁.mu_locLip i).div_of_pos_bound (h₁.sigma_locLip i) hb.v_pos
    fun _ ht x ↦ hb.le_abs_sigma i ht x

/-- Under `RegimeSDEAssump1` and `RegimeSDEAssump2`, `μ i / σ i` has linear growth on `t ≥ 0`. -/
theorem mu_div_sigma_linearGrowth {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (i : E) :
    HasLinearGrowth (fun t x ↦ μ i t x / σ i t x) := by
  obtain ⟨v, _, hb⟩ := h₂.exists_bounds
  exact (h₁.mu_linearGrowth i).div_of_pos_bound hb.v_pos fun _ ht x ↦ hb.le_abs_sigma i ht x

/-- Under `RegimeSDEAssump1` and `RegimeSDEAssump2`, `∂₁^+ (σ i) / (σ i)²` is jointly continuous on
`[0, ∞) × ℝ`. -/
theorem partial1_sigma_div_sq_c00 {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (i : E) :
    IsC00HalfPlane (fun t x ↦ partial1Within (σ i) t x / (σ i t x) ^ 2) := by
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  exact (h₁.sigma_c11 i).continuousOn_partial1Within.div
    ((h₁.sigma_c11 i).isC00HalfPlane.pow 2)
    fun p hp ↦ pow_ne_zero 2 (hb.sigma_ne_zero i hp.1 p.2)

/-- Under `RegimeSDEAssump1` and `RegimeSDEAssump2`, `∂₁^+ (σ i) / (σ i)²` is locally Lipschitz on
`[0, ∞) × ℝ`. -/
theorem partial1_sigma_div_sq_locLip {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (i : E) :
    IsLocallyLipschitzHalfPlane (fun t x ↦ partial1Within (σ i) t x / (σ i t x) ^ 2) := by
  obtain ⟨v, _, hb⟩ := h₂.exists_bounds
  have hsq : IsLocallyLipschitzHalfPlane (fun t x ↦ (σ i t x) ^ 2) := by
    simpa only [sq] using (h₁.sigma_locLip i).mul (h₁.sigma_locLip i)
  exact (h₁.partial1_sigma_locLip i).div_of_pos_bound hsq (sq_pos_of_pos hb.v_pos)
    fun _ ht x ↦ hb.v_sq_le_abs_sigma_sq i ht x

/-- Regime-constant drift and diffusion coefficients `(t, x) ↦ μ₀ i` and `(t, x) ↦ σ₀ i` satisfy
`RegimeSDEAssump1`. -/
theorem regimeSDEAssump1_const {E : Type*} (μ₀ σ₀ : E → ℝ) :
    RegimeSDEAssump1 (fun i _ _ ↦ μ₀ i) (fun i _ _ ↦ σ₀ i) where
  mu_c00 _ := IsC00HalfPlane.const _
  mu_linearGrowth i := HasLinearGrowth.const (μ₀ i)
  mu_locLip i := IsLocallyLipschitzHalfPlane.const (μ₀ i)
  sigma_c11 i := IsC11HalfPlane.const (σ₀ i)
  sigma_linearGrowth i := HasLinearGrowth.const (σ₀ i)
  sigma_locLip i := IsLocallyLipschitzHalfPlane.const (σ₀ i)
  sigma_sndLip _ := ⟨1, zero_lt_one, fun _ _ _ _ ↦ by simp⟩
  partial1_sigma_locLip i := by
    have hp1 : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ,
        partial1Within (fun _ _ : ℝ ↦ σ₀ i) t x = (fun _ _ : ℝ ↦ (0 : ℝ)) t x := fun t ht x ↦ by
      rw [partial1Within_eq_partial1_of_differentiableAt ht (differentiable_const _ t)]
      simp [partial1_apply]
    intro C hC hC_sub
    refine ⟨1, zero_lt_one, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
    rw [hp1 p₁.1 (hC_sub hp₁).1 p₁.2, hp1 p₂.1 (hC_sub hp₂).1 p₂.2]
    simp only [sub_self, abs_zero, one_mul]
    positivity
  partial2_sigma_locLip i := by
    have hp2 : partial2 (fun _ _ : ℝ ↦ σ₀ i) = fun _ _ ↦ 0 := by
      ext t x; exact partial2_const (σ₀ i) t x
    exact hp2 ▸ IsLocallyLipschitzHalfPlane.const 0

/-- Regime-constant diffusion coefficients `(t, x) ↦ σ₀ i` uniformly bounded between `0 < v < V`
satisfy `RegimeSDEAssump2`. -/
theorem regimeSDEAssump2_const {E : Type*} {σ₀ : E → ℝ} {v V : ℝ}
    (hv : 0 < v) (hvV : v < V) (hσ : ∀ i, v < σ₀ i ∧ σ₀ i < V) :
    RegimeSDEAssump2 (fun i _ _ ↦ σ₀ i) where
  exists_bounds := ⟨v, V, hv, hvV, fun i _ _ _ ↦ hσ i⟩
  exists_timeDeriv_bound := ⟨1, zero_lt_one, fun i t ht x ↦ by
    rw [partial1Within_eq_partial1_of_differentiableAt ht (differentiable_const _ t)]
    simp [partial1_apply]⟩

/-- Time-inhomogeneous diffusion `σ i t x = 2 + exp (-t)` satisfies `RegimeSDEAssump2` on
`[0, ∞) × ℝ` with bounds `(v, V) = (1, 4)` and time-derivative quotient bound `K = 1`. -/
theorem regimeSDEAssump2_expTime {E : Type*} :
    RegimeSDEAssump2 (fun (_ : E) (t _ : ℝ) ↦ 2 + Real.exp (-t)) where
  exists_bounds := ⟨1, 4, zero_lt_one, by norm_num, fun _ t ht _ ↦
    ⟨by linarith [Real.exp_pos (-t)], by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)]⟩⟩
  exists_timeDeriv_bound := ⟨1, zero_lt_one, fun _ t ht _ ↦ by
    have hd : DifferentiableAt ℝ (fun s : ℝ ↦ 2 + Real.exp (-s)) t :=
      ((differentiable_const (2 : ℝ)).add
        (Real.differentiable_exp.comp differentiable_neg)).differentiableAt
    rw [partial1Within_eq_partial1_of_differentiableAt ht hd, partial1_apply]
    have hderiv : deriv (fun s : ℝ ↦ 2 + Real.exp (-s)) t = -Real.exp (-t) := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 + Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using ((hasDerivAt_id t).neg.exp).const_add (2 : ℝ)
      exact h1.deriv
    rw [hderiv, abs_neg, abs_of_pos (Real.exp_pos (-t))]
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    have hden : 4 ≤ (2 + Real.exp (-t)) ^ 2 := by nlinarith [Real.exp_pos (-t)]
    rw [div_le_one (by positivity)]
    linarith⟩

end Consequences

end Papers.arxiv_2101_03250
