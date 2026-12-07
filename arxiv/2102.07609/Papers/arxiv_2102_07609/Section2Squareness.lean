module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Shvartsman, "On the Core of a Low
   Dimensional Set-Valued Mapping", arXiv:2102.07609v2, https://arxiv.org/abs/2102.07609
   (published in Rev. Mat. Iberoam. 2022, https://doi.org/10.4171/rmi/1334). Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Modulus of Squareness in Normed and Inner Product Spaces (`arXiv:2102.07609v2`, Section 2.1)

Complete formalization (under standard Lean axioms) of Part 1 of Section 2 (*Neighborhoods of
intersections of convex sets in a Banach space*) of Pavel Shvartsman, *On the Core of a Low
Dimensional Set-Valued Mapping*, `arXiv:2102.07609v2`
(`THE_CORE_VERSION_2_ARXIV_JAN_2022_.tex`, lines `1660–1740` and
`2078–2227`).

## Main declarations

- **Modulus of squareness**:
  `Papers.arxiv_2102_07609.existsUnique_mem_segment_norm_eq_one`,
  `Papers.arxiv_2102_07609.unitSphereSegmentPoint`,
  `Papers.arxiv_2102_07609.unitSphereSegmentPoint_mem_segment`,
  `Papers.arxiv_2102_07609.norm_unitSphereSegmentPoint`,
  `Papers.arxiv_2102_07609.unitSphereSegmentPoint_unique`,
  `Papers.arxiv_2102_07609.eq_unitSphereSegmentPoint_iff`,
  `Papers.arxiv_2102_07609.squarenessRatio`,
  `Papers.arxiv_2102_07609.squarenessRatio_def`,
  `Papers.arxiv_2102_07609.one_le_squarenessRatio`,
  `Papers.arxiv_2102_07609.modulusOfSquareness`,
  `Papers.arxiv_2102_07609.modulusOfSquareness_def`,
  `Papers.arxiv_2102_07609.banachSquarenessBound`,
  `Papers.arxiv_2102_07609.banachSquarenessBound_def`,
  `Papers.arxiv_2102_07609.hilbertSquarenessBound`,
  `Papers.arxiv_2102_07609.hilbertSquarenessBound_def`,
  `Papers.arxiv_2102_07609.hilbertSquarenessBound_eq_one_div_sqrt`,
  `Papers.arxiv_2102_07609.bddAbove_setOf_squarenessRatio`,
  `Papers.arxiv_2102_07609.modulusOfSquareness_nonneg`,
  `Papers.arxiv_2102_07609.squarenessRatio_le_modulusOfSquareness`,
  `Papers.arxiv_2102_07609.one_le_modulusOfSquareness`,
  `Papers.arxiv_2102_07609.modulusOfSquareness_le_banachSquarenessBound`,
  `Papers.arxiv_2102_07609.modulusOfSquareness_le_hilbertSquarenessBound`,
  `Papers.arxiv_2102_07609.modulusOfSquareness_real_eq_one`,
  `Papers.arxiv_2102_07609.modulusOfSquareness_real_half_ne_hilbertSquarenessBound`,
  `Papers.arxiv_2102_07609.not_forall_modulusOfSquareness_eq_hilbertSquarenessBound`,
  `Papers.arxiv_2102_07609.modulusOfSquareness_eq_hilbertSquarenessBound`.

## Source correspondence

- Eq. (2.1), Eq. (2.19):
  `Papers.arxiv_2102_07609.existsUnique_mem_segment_norm_eq_one`,
  `Papers.arxiv_2102_07609.unitSphereSegmentPoint`,
  `Papers.arxiv_2102_07609.squarenessRatio`.
- Eq. (2.2), Eq. (2.20):
  `Papers.arxiv_2102_07609.modulusOfSquareness`,
  `Papers.arxiv_2102_07609.one_le_modulusOfSquareness`.
- Eq. (2.3), Eq. (2.4), Eq. (2.5), Eq. (2.21):
  `Papers.arxiv_2102_07609.banachSquarenessBound`,
  `Papers.arxiv_2102_07609.hilbertSquarenessBound`,
  `Papers.arxiv_2102_07609.modulusOfSquareness_le_banachSquarenessBound`,
  `Papers.arxiv_2102_07609.modulusOfSquareness_le_hilbertSquarenessBound`,
  `Papers.arxiv_2102_07609.modulusOfSquareness_eq_hilbertSquarenessBound`,
  `Papers.arxiv_2102_07609.modulusOfSquareness_real_eq_one`,
  `Papers.arxiv_2102_07609.modulusOfSquareness_real_half_ne_hilbertSquarenessBound`,
  `Papers.arxiv_2102_07609.not_forall_modulusOfSquareness_eq_hilbertSquarenessBound`.

## Formalization notes

As a source divergence in equations Eq. (2.5) (lines `1735–1739`) and Eq. (2.21) (lines
`2140–2142`), $\xi_X(\beta) = (1 - \beta^2)^{-1/2}$ is stated for every Euclidean space $X$
without assuming $\dim_{\mathbb{R}} X \ge 2$. On $X = \mathbb{R}$, $\xi_{\mathbb{R}}(\beta) = 1$
for all $\beta \in [0, 1)$ (`Papers.arxiv_2102_07609.modulusOfSquareness_real_eq_one`), refuting
the equality at $\beta = 1/2$
(`Papers.arxiv_2102_07609.modulusOfSquareness_real_half_ne_hilbertSquarenessBound`,
`Papers.arxiv_2102_07609.not_forall_modulusOfSquareness_eq_hilbertSquarenessBound`). The upper
bound $\xi_X(\beta) \le (1 - \beta^2)^{-1/2}$ holds unconditionally in every real inner product
space (`Papers.arxiv_2102_07609.modulusOfSquareness_le_hilbertSquarenessBound`), while exact
equality holds whenever $2 \le \mathrm{rank}_{\mathbb{R}} X$
(`Papers.arxiv_2102_07609.modulusOfSquareness_eq_hilbertSquarenessBound`).
-/

namespace Papers.arxiv_2102_07609

public section

open Convex
open scoped ENNReal Pointwise

/-! ### 1. Unit-sphere segment intersection and modulus of squareness -/

/-- Universal Banach-space upper-bound function $\varphi(\beta) = (1 + \beta) / (1 - \beta)$ for
the modulus of squareness. -/
noncomputable def banachSquarenessBound (β : ℝ) : ℝ := (1 + β) / (1 - β)

theorem banachSquarenessBound_def (β : ℝ) : banachSquarenessBound β = (1 + β) / (1 - β) := (rfl)

/-- Euclidean/Hilbert squareness-bound function $\psi(\beta) = (1 - \beta^2)^{-1/2}$. -/
noncomputable def hilbertSquarenessBound (β : ℝ) : ℝ := (1 - β ^ 2) ^ (-(1 / 2 : ℝ))

theorem hilbertSquarenessBound_def (β : ℝ) :
    hilbertSquarenessBound β = (1 - β ^ 2) ^ (-(1 / 2 : ℝ)) := (rfl)

/-- For $\beta \in [0, 1)$, $\psi(\beta) = 1 / \sqrt{1 - \beta^2}$. -/
theorem hilbertSquarenessBound_eq_one_div_sqrt {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    hilbertSquarenessBound β = 1 / Real.sqrt (1 - β ^ 2) := by
  have hpos : 0 < 1 - β ^ 2 := by nlinarith
  rw [hilbertSquarenessBound_def, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, one_div]

section NormedSpaceImplicit

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma norm_lineCombo_lt_one {x y : X} (hy : ‖y‖ < 1) {t₁ t₂ : ℝ}
    (hlt : t₁ < t₂) (ht₂ : t₂ ≤ 1) (hz₁ : ‖(1 - t₁) • x + t₁ • y‖ = 1) :
    ‖(1 - t₂) • x + t₂ • y‖ < 1 := by
  have h1t₁ : 0 < 1 - t₁ := by linarith
  let α : ℝ := (t₂ - t₁) / (1 - t₁)
  have hα_pos : 0 < α := div_pos (by linarith) h1t₁
  have h1α_nonneg : 0 ≤ 1 - α := by
    linarith [(div_le_one h1t₁).mpr (by linarith : t₂ - t₁ ≤ 1 - t₁)]
  have h1α_mul : (1 - α) * (1 - t₁) = 1 - t₂ := by dsimp [α]; field_simp; ring
  have ht₂_eq : (1 - α) * t₁ + α = t₂ := by dsimp [α]; field_simp; ring
  have hcomb : (1 - t₂) • x + t₂ • y = (1 - α) • ((1 - t₁) • x + t₁ • y) + α • y := by
    rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul, h1α_mul, ht₂_eq]
  rw [hcomb]
  calc ‖(1 - α) • ((1 - t₁) • x + t₁ • y) + α • y‖
      ≤ ‖(1 - α) • ((1 - t₁) • x + t₁ • y)‖ + ‖α • y‖ := norm_add_le _ _
    _ = (1 - α) * ‖(1 - t₁) • x + t₁ • y‖ + α * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1α_nonneg, Real.norm_of_nonneg hα_pos.le]
    _ = (1 - α) + α * ‖y‖ := by rw [hz₁, mul_one]
    _ < (1 - α) + α * 1 := by nlinarith
    _ = 1 := by ring

/-- In any real normed vector space, if `‖y‖ < 1` and `1 < ‖x‖`, there exists a unique point `z`
on the closed line segment `segment ℝ x y` with `‖z‖ = 1`. -/
theorem existsUnique_mem_segment_norm_eq_one {x y : X} (hy : ‖y‖ < 1) (hx : 1 < ‖x‖) :
    ∃! z : X, z ∈ segment ℝ x y ∧ ‖z‖ = 1 := by
  let γ : ℝ → X := fun t ↦ (1 - t) • x + t • y
  have hnorm_cont : ContinuousOn (fun t ↦ ‖γ t‖) (Set.Icc (0 : ℝ) 1) :=
    (continuous_norm.comp (by fun_prop : Continuous γ)).continuousOn
  have h0 : ‖γ 0‖ = ‖x‖ := by simp [γ]
  have h1 : ‖γ 1‖ = ‖y‖ := by simp [γ]
  obtain ⟨t₀, ht₀, ht₀_norm⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hnorm_cont
    (⟨by linarith, by linarith⟩ : (1 : ℝ) ∈ Set.Icc ‖γ 1‖ ‖γ 0‖)
  refine ⟨γ t₀, ⟨⟨1 - t₀, t₀, by linarith [ht₀.2], ht₀.1, by ring, rfl⟩, ht₀_norm⟩, ?_⟩
  rintro z ⟨⟨a, b, ha, _, hab, rfl⟩, hz_norm⟩
  obtain rfl : a = 1 - b := by linarith
  rcases lt_trichotomy b t₀ with hlt | rfl | hgt
  · exact absurd hz_norm (by linarith [norm_lineCombo_lt_one hy hlt ht₀.2 hz_norm])
  · rfl
  · exact absurd ht₀_norm (by linarith [norm_lineCombo_lt_one hy hgt (by linarith) ht₀_norm])

/-- The unique point of norm `1` on the closed line segment `segment ℝ x y` when `‖y‖ < 1` and
`1 < ‖x‖`. -/
noncomputable def unitSphereSegmentPoint (x y : X) (hy : ‖y‖ < 1) (hx : 1 < ‖x‖) : X :=
  (existsUnique_mem_segment_norm_eq_one hy hx).choose

/-- The point `Papers.arxiv_2102_07609.unitSphereSegmentPoint x y hy hx` lies on
`segment ℝ x y`. -/
theorem unitSphereSegmentPoint_mem_segment {x y : X} (hy : ‖y‖ < 1) (hx : 1 < ‖x‖) :
    unitSphereSegmentPoint x y hy hx ∈ segment ℝ x y :=
  ((existsUnique_mem_segment_norm_eq_one hy hx).choose_spec.1).1

@[simp, grind =]
theorem norm_unitSphereSegmentPoint {x y : X} (hy : ‖y‖ < 1) (hx : 1 < ‖x‖) :
    ‖unitSphereSegmentPoint x y hy hx‖ = 1 :=
  ((existsUnique_mem_segment_norm_eq_one hy hx).choose_spec.1).2

/-- Uniqueness of `Papers.arxiv_2102_07609.unitSphereSegmentPoint`: any `z ∈ segment ℝ x y` of
norm `1` equals `Papers.arxiv_2102_07609.unitSphereSegmentPoint x y hy hx`. -/
theorem unitSphereSegmentPoint_unique {x y z : X} (hy : ‖y‖ < 1) (hx : 1 < ‖x‖)
    (hz_seg : z ∈ segment ℝ x y) (hz_norm : ‖z‖ = 1) :
    z = unitSphereSegmentPoint x y hy hx :=
  (existsUnique_mem_segment_norm_eq_one hy hx).choose_spec.2 z ⟨hz_seg, hz_norm⟩

theorem eq_unitSphereSegmentPoint_iff {x y z : X} (hy : ‖y‖ < 1) (hx : 1 < ‖x‖) :
    z = unitSphereSegmentPoint x y hy hx ↔ z ∈ segment ℝ x y ∧ ‖z‖ = 1 :=
  ⟨fun h ↦ h ▸ ⟨unitSphereSegmentPoint_mem_segment hy hx, norm_unitSphereSegmentPoint hy hx⟩,
    fun ⟨hs, hn⟩ ↦ unitSphereSegmentPoint_unique hy hx hs hn⟩

/-- The Przesławski–Yost ratio $\omega(x, y) = \|x - z(x, y)\| / (\|x\| - 1)$ for `‖y‖ < 1 < ‖x‖`,
where $z(x, y)$ is the unique unit-norm point on `segment ℝ x y`. -/
noncomputable def squarenessRatio (x y : X) (hy : ‖y‖ < 1) (hx : 1 < ‖x‖) : ℝ :=
  ‖x - unitSphereSegmentPoint x y hy hx‖ / (‖x‖ - 1)

theorem squarenessRatio_def (x y : X) (hy : ‖y‖ < 1) (hx : 1 < ‖x‖) :
    squarenessRatio x y hy hx = ‖x - unitSphereSegmentPoint x y hy hx‖ / (‖x‖ - 1) := (rfl)

/-- Every squareness ratio satisfies $1 \le \omega(x, y)$. -/
theorem one_le_squarenessRatio {x y : X} (hy : ‖y‖ < 1) (hx : 1 < ‖x‖) :
    1 ≤ squarenessRatio x y hy hx := by
  rw [squarenessRatio_def, one_le_div (by linarith)]
  simpa using norm_sub_norm_le x (unitSphereSegmentPoint x y hy hx)

private lemma squarenessRatio_le_banachSquarenessBound {x y : X} {β : ℝ}
    (hy : ‖y‖ < 1) (hx : 1 < ‖x‖) (hyβ : ‖y‖ ≤ β) (hβ1 : β < 1) :
    squarenessRatio x y hy hx ≤ banachSquarenessBound β := by
  have hβ0 : 0 ≤ β := (norm_nonneg y).trans hyβ
  obtain ⟨a, b, ha, hb, hab, hz⟩ := unitSphereSegmentPoint_mem_segment hy hx
  have ha_eq : a = 1 - b := by linarith
  have hz_norm : ‖(1 - b) • x + b • y‖ = 1 := by rw [← ha_eq, hz, norm_unitSphereSegmentPoint]
  have hb_bound : b * (‖x‖ - β) ≤ ‖x‖ - 1 := by
    have htri : 1 ≤ (1 - b) * ‖x‖ + b * β :=
      calc 1 = ‖(1 - b) • x + b • y‖ := hz_norm.symm
        _ ≤ ‖(1 - b) • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = (1 - b) * ‖x‖ + b * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hb]
        _ ≤ (1 - b) * ‖x‖ + b * β := by nlinarith
    linarith
  have hxz : x - unitSphereSegmentPoint x y hy hx = b • (x - y) := by
    rw [← hz, ha_eq, sub_smul, one_smul, smul_sub]; abel
  have hxz_norm : ‖x - unitSphereSegmentPoint x y hy hx‖ ≤ b * (‖x‖ + β) := by
    rw [hxz, norm_smul, Real.norm_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le x y).trans (by linarith)) hb
  have hxβ_pos : 0 < ‖x‖ - β := by linarith
  rw [squarenessRatio_def, banachSquarenessBound_def, div_le_div_iff₀ (by linarith) (by linarith)]
  have hstep1 : ‖x - unitSphereSegmentPoint x y hy hx‖ * (‖x‖ - β) ≤ (‖x‖ - 1) * (‖x‖ + β) :=
    calc ‖x - unitSphereSegmentPoint x y hy hx‖ * (‖x‖ - β)
        ≤ (b * (‖x‖ + β)) * (‖x‖ - β) := mul_le_mul_of_nonneg_right hxz_norm hxβ_pos.le
      _ = (b * (‖x‖ - β)) * (‖x‖ + β) := by ring
      _ ≤ (‖x‖ - 1) * (‖x‖ + β) := mul_le_mul_of_nonneg_right hb_bound (by linarith)
  have hstep2 : (‖x‖ + β) * (1 - β) ≤ (1 + β) * (‖x‖ - β) := by nlinarith
  nlinarith

end NormedSpaceImplicit

section NormedSpaceExplicit

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The Przesławski–Yost modulus of squareness $\xi_X(\beta)$ of a real normed vector space `X`:
$\xi_X(\beta) = \sup\{\omega(x, y) : x, y \in X,\ \|y\| \le \beta < 1 < \|x\|\}$. -/
noncomputable def modulusOfSquareness (β : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (x y : X) (hy : ‖y‖ < 1) (hx : 1 < ‖x‖),
    ‖y‖ ≤ β ∧ r = squarenessRatio x y hy hx}

theorem modulusOfSquareness_def (β : ℝ) :
    modulusOfSquareness X β =
      sSup {r : ℝ | ∃ (x y : X) (hy : ‖y‖ < 1) (hx : 1 < ‖x‖),
        ‖y‖ ≤ β ∧ r = squarenessRatio x y hy hx} :=
  (rfl)

/-- For every $\beta < 1$, the defining set of squareness ratios for $\xi_X(\beta)$ is bounded
above. -/
theorem bddAbove_setOf_squarenessRatio {β : ℝ} (hβ1 : β < 1) :
    BddAbove {r : ℝ | ∃ (x y : X) (hy : ‖y‖ < 1) (hx : 1 < ‖x‖),
      ‖y‖ ≤ β ∧ r = squarenessRatio x y hy hx} := by
  refine ⟨max 0 (banachSquarenessBound β), ?_⟩
  rintro r ⟨x, y, hy, hx, hyβ, rfl⟩
  exact (squarenessRatio_le_banachSquarenessBound hy hx hyβ hβ1).trans (le_max_right _ _)

/-- For $\beta < 1$, the modulus of squareness $\xi_X(\beta)$ is nonnegative. -/
theorem modulusOfSquareness_nonneg {β : ℝ} (hβ1 : β < 1) :
    0 ≤ modulusOfSquareness X β := by
  rw [modulusOfSquareness_def]
  set S := {r : ℝ | ∃ (x y : X) (hy : ‖y‖ < 1) (hx : 1 < ‖x‖),
    ‖y‖ ≤ β ∧ r = squarenessRatio x y hy hx}
  rcases S.eq_empty_or_nonempty with hS | ⟨r, x, y, hy, hx, hyβ, rfl⟩
  · simp [hS]
  · have h0 : (0 : ℝ) ≤ squarenessRatio x y hy hx := by linarith [one_le_squarenessRatio hy hx]
    exact h0.trans (le_csSup (bddAbove_setOf_squarenessRatio X hβ1) ⟨x, y, hy, hx, hyβ, rfl⟩)

/-- In every real normed vector space, $\xi_X(\beta) \le (1 + \beta) / (1 - \beta)$ for all
$\beta \in [0, 1)$. -/
theorem modulusOfSquareness_le_banachSquarenessBound {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    modulusOfSquareness X β ≤ banachSquarenessBound β := by
  rw [modulusOfSquareness_def]
  set S := {r : ℝ | ∃ (x y : X) (hy : ‖y‖ < 1) (hx : 1 < ‖x‖),
    ‖y‖ ≤ β ∧ r = squarenessRatio x y hy hx}
  have hφ_nonneg : 0 ≤ banachSquarenessBound β :=
    by rw [banachSquarenessBound_def]; exact div_nonneg (by linarith) (by linarith)
  rcases S.eq_empty_or_nonempty with hS | hSne
  · simpa [hS] using hφ_nonneg
  · refine csSup_le hSne ?_
    rintro r ⟨x, y, hy, hx, hyβ, rfl⟩
    exact squarenessRatio_le_banachSquarenessBound hy hx hyβ hβ1

end NormedSpaceExplicit

/-- Every admissible squareness ratio with `‖y‖ ≤ β < 1` is bounded above by
`Papers.arxiv_2102_07609.modulusOfSquareness X β`. -/
theorem squarenessRatio_le_modulusOfSquareness {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X} {β : ℝ} (hy : ‖y‖ < 1) (hx : 1 < ‖x‖) (hyβ : ‖y‖ ≤ β) (hβ1 : β < 1) :
    squarenessRatio x y hy hx ≤ modulusOfSquareness X β := by
  rw [modulusOfSquareness_def]
  exact le_csSup (bddAbove_setOf_squarenessRatio X hβ1) ⟨x, y, hy, hx, hyβ, rfl⟩

/-- In any nontrivial real normed space, $1 \le \xi_X(\beta)$ for all $\beta \in [0, 1)$. -/
theorem one_le_modulusOfSquareness (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    1 ≤ modulusOfSquareness X β := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x : X := (2 / ‖v‖) • v
  have hx : 1 < ‖x‖ := by
    have hx_eq : ‖x‖ = 2 := by
      dsimp [x]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv_pos.ne']
    linarith
  have hy : ‖(0 : X)‖ < 1 := by simp
  have hyβ : ‖(0 : X)‖ ≤ β := by simpa using hβ0
  exact (one_le_squarenessRatio hy hx).trans
    (squarenessRatio_le_modulusOfSquareness hy hx hyβ hβ1)

section InnerProductSpaceImplicit

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma hilbert_line_ratio_le {nx s a β : ℝ}
    (hnx : 1 < nx) (hs_pos : 0 < s) (hs_lt_a : s < a) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hd_le : nx ^ 2 - a ^ 2 ≤ β ^ 2)
    (hz_quad : (s - a) ^ 2 + (nx ^ 2 - a ^ 2) = 1) :
    s / (nx - 1) ≤ 1 / Real.sqrt (1 - β ^ 2) := by
  let dSq : ℝ := nx ^ 2 - a ^ 2
  have ha_pos : 0 < a := lt_trans hs_pos hs_lt_a
  have ha_eq : Real.sqrt (nx ^ 2 - dSq) = a := by
    rw [show nx ^ 2 - dSq = a ^ 2 by dsimp [dSq]; ring, Real.sqrt_sq ha_pos.le]
  have has_eq : Real.sqrt (1 - dSq) = a - s := by
    rw [show 1 - dSq = (a - s) ^ 2 by dsimp [dSq] at *; linarith, Real.sqrt_sq (by linarith)]
  have hs_diff : s = Real.sqrt (nx ^ 2 - dSq) - Real.sqrt (1 - dSq) := by rw [ha_eq, has_eq]; ring
  have hs_prod :
      s * (Real.sqrt (nx ^ 2 - dSq) + Real.sqrt (1 - dSq)) = (nx - 1) * (nx + 1) := by
    rw [hs_diff]
    have hsq1 : Real.sqrt (nx ^ 2 - dSq) ^ 2 = nx ^ 2 - dSq :=
      Real.sq_sqrt (by dsimp [dSq]; nlinarith)
    have hsq2 : Real.sqrt (1 - dSq) ^ 2 = 1 - dSq := Real.sq_sqrt (by dsimp [dSq] at *; nlinarith)
    nlinarith
  have hsqrt1 : nx * Real.sqrt (1 - β ^ 2) ≤ Real.sqrt (nx ^ 2 - dSq) := by
    rw [show nx * Real.sqrt (1 - β ^ 2) = Real.sqrt (nx ^ 2 * (1 - β ^ 2)) by
      rw [Real.sqrt_mul (sq_nonneg nx), Real.sqrt_sq (by linarith)]]
    have hmul : 0 ≤ (nx ^ 2 - 1) * β ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg β)
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt2 : Real.sqrt (1 - β ^ 2) ≤ Real.sqrt (1 - dSq) :=
    Real.sqrt_le_sqrt (by dsimp [dSq] at *; linarith)
  have hprod_le : s * ((nx + 1) * Real.sqrt (1 - β ^ 2)) ≤ (nx - 1) * (nx + 1) :=
    calc s * ((nx + 1) * Real.sqrt (1 - β ^ 2))
        = s * (nx * Real.sqrt (1 - β ^ 2) + Real.sqrt (1 - β ^ 2)) := by ring
      _ ≤ s * (Real.sqrt (nx ^ 2 - dSq) + Real.sqrt (1 - dSq)) :=
          mul_le_mul_of_nonneg_left (add_le_add hsqrt1 hsqrt2) hs_pos.le
      _ = (nx - 1) * (nx + 1) := hs_prod
  have hs_mul_le : s * Real.sqrt (1 - β ^ 2) ≤ nx - 1 := by nlinarith
  rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by nlinarith))]
  linarith

private lemma squarenessRatio_le_hilbertSquarenessBound {x y : X} {β : ℝ}
    (hy : ‖y‖ < 1) (hx : 1 < ‖x‖) (hyβ : ‖y‖ ≤ β) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    squarenessRatio x y hy hx ≤ hilbertSquarenessBound β := by
  let z := unitSphereSegmentPoint x y hy hx
  have hz_norm : ‖z‖ = 1 := norm_unitSphereSegmentPoint hy hx
  obtain ⟨t₁, t, ht₁, ht, htt, hz_seg⟩ := unitSphereSegmentPoint_mem_segment hy hx
  have hz_eq : z = (1 - t) • x + t • y := by dsimp [z]; rw [← hz_seg, show t₁ = 1 - t by linarith]
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · have hzx : z = x := by simpa using hz_eq
      rw [hzx] at hz_norm; linarith
    · exact hpos
  have ht_lt_one : t < 1 := by
    rcases eq_or_lt_of_le (by linarith : t ≤ 1) with rfl | hlt
    · have hzy : z = y := by simpa using hz_eq
      rw [hzy] at hz_norm; linarith
    · exact hlt
  let u : X := x - y
  have hu_pos : 0 < ‖u‖ := by linarith [norm_sub_norm_le x y]
  let e : X := (‖u‖⁻¹) • u
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
      inv_mul_cancel₀ hu_pos.ne']
  let s : ℝ := t * ‖u‖
  have hs_pos : 0 < s := mul_pos ht_pos hu_pos
  have hs_lt_u : s < ‖u‖ := by nlinarith
  have hxz : x - z = s • e := by
    rw [show x - z = t • u by dsimp [u]; rw [hz_eq, sub_smul, one_smul, smul_sub]; abel]
    dsimp [s, e]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hu_pos.ne', mul_one]
  have hxz_norm : ‖x - z‖ = s := by
    rw [hxz, norm_smul, he_norm, mul_one, Real.norm_of_nonneg hs_pos.le]
  have hxy_e : x - ‖u‖ • e = y := by
    dsimp [e, u]; rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]; abel
  let a : ℝ := inner ℝ x e
  have hquad : ∀ τ : ℝ, ‖x - τ • e‖ ^ 2 = (τ - a) ^ 2 + (‖x‖ ^ 2 - a ^ 2) := fun τ ↦ by
    rw [norm_sub_sq_real, norm_smul, he_norm, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right]
    dsimp [a]; ring
  have hz_quad : (s - a) ^ 2 + (‖x‖ ^ 2 - a ^ 2) = 1 := by
    have h := hquad s; rw [show x - s • e = z by rw [← hxz]; abel, hz_norm] at h; linarith
  have hy_quad : (‖u‖ - a) ^ 2 + (‖x‖ ^ 2 - a ^ 2) ≤ β ^ 2 := by
    have h := hquad ‖u‖; rw [hxy_e] at h
    have hy_sq : ‖y‖ ^ 2 ≤ β ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg y), abs_of_nonneg hβ0])
    linarith
  have hs_lt_a : s < a := by
    have hprod : (‖u‖ - s) * (‖u‖ + s - 2 * a) < 0 := by nlinarith
    by_contra hge; push Not at hge
    linarith [mul_nonneg (by linarith : 0 ≤ ‖u‖ - s) (by linarith : 0 ≤ ‖u‖ + s - 2 * a)]
  rw [hilbertSquarenessBound_eq_one_div_sqrt hβ0 hβ1, squarenessRatio_def]
  change ‖x - z‖ / (‖x‖ - 1) ≤ 1 / Real.sqrt (1 - β ^ 2)
  rw [hxz_norm]
  exact hilbert_line_ratio_le hx hs_pos hs_lt_a hβ0 hβ1 (by nlinarith) hz_quad

private lemma exists_ortho_unit_pair_of_two_le_rank (hrank : 2 ≤ Module.rank ℝ X) :
    ∃ e₁ e₂ : X, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0 := by
  have hnt : Nontrivial X := by
    by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
    have hr0 : Module.rank ℝ X = 0 := rank_subsingleton' ℝ X
    exact not_le_of_gt (by norm_num : (0 : Cardinal) < 2) (hr0 ▸ hrank)
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : X)
  have hv₁_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁
  let e₁ : X := (‖v₁‖⁻¹) • v₁
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp [e₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₁_pos.le),
      inv_mul_cancel₀ hv₁_pos.ne']
  have hex_v₂ : ∃ v₂ : X, v₂ ≠ (inner ℝ e₁ v₂) • e₁ := by
    by_contra hspan; push Not at hspan
    let φ : ℝ →ₗ[ℝ] X := LinearMap.toSpanSingleton ℝ X e₁
    have hrange : LinearMap.range φ = ⊤ :=
      LinearMap.range_eq_top.mpr fun v₂ ↦ ⟨inner ℝ e₁ v₂, (hspan v₂).symm⟩
    have hr := lift_rank_range_le φ
    rw [hrange, rank_top, CommSemiring.rank_self ℝ, Cardinal.lift_one, Cardinal.lift_id'] at hr
    exact not_le_of_gt (by norm_num : (1 : Cardinal) < 2) (hrank.trans hr)
  obtain ⟨v₂, hv₂⟩ := hex_v₂
  let w : X := v₂ - (inner ℝ e₁ v₂) • e₁
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv₂)
  let e₂ : X := (‖w‖⁻¹) • w
  have he₂_norm : ‖e₂‖ = 1 := by
    dsimp [e₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
      inv_mul_cancel₀ hw_pos.ne']
  have hortho : inner ℝ e₁ e₂ = 0 := by
    dsimp [e₂, w]; rw [inner_smul_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, he₁_norm, one_pow, mul_one, sub_self, mul_zero]
  exact ⟨e₁, e₂, he₁_norm, he₂_norm, hortho⟩

end InnerProductSpaceImplicit

section InnerProductSpaceExplicit

variable (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- In every real inner product space of arbitrary dimension,
$\xi_X(\beta) \le (1 - \beta^2)^{-1/2}$ for all $\beta \in [0, 1)$. -/
theorem modulusOfSquareness_le_hilbertSquarenessBound {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    modulusOfSquareness X β ≤ hilbertSquarenessBound β := by
  rw [modulusOfSquareness_def]
  set S := {r : ℝ | ∃ (x y : X) (hy : ‖y‖ < 1) (hx : 1 < ‖x‖),
    ‖y‖ ≤ β ∧ r = squarenessRatio x y hy hx}
  have hψ_nonneg : 0 ≤ hilbertSquarenessBound β := by
    rw [hilbertSquarenessBound_eq_one_div_sqrt hβ0 hβ1]; positivity
  rcases S.eq_empty_or_nonempty with hS | hSne
  · simpa [hS] using hψ_nonneg
  · refine csSup_le hSne ?_
    rintro r ⟨x, y, hy, hx, hyβ, rfl⟩
    exact squarenessRatio_le_hilbertSquarenessBound hy hx hyβ hβ0 hβ1

/-- Sharp repaired Euclidean modulus-of-squareness formula (Eq. (2.5) and Eq. (2.21)): in
every real inner product space `X` with $2 \le \mathrm{rank}_{\mathbb{R}} X$,
$\xi_X(\beta) = (1 - \beta^2)^{-1/2}$ for all $\beta \in [0, 1)$. -/
theorem modulusOfSquareness_eq_hilbertSquarenessBound (hrank : 2 ≤ Module.rank ℝ X)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    modulusOfSquareness X β = hilbertSquarenessBound β := by
  refine le_antisymm (modulusOfSquareness_le_hilbertSquarenessBound X hβ0 hβ1) ?_
  obtain ⟨e₁, e₂, he₁, he₂, hortho⟩ := exists_ortho_unit_pair_of_two_le_rank hrank
  have hortho' : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, hortho]
  let s₀ : ℝ := Real.sqrt (1 - β ^ 2)
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (by nlinarith)
  have hs₀_sq : s₀ ^ 2 = 1 - β ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [hilbertSquarenessBound_eq_one_div_sqrt hβ0 hβ1]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ := s₀ ^ 2 * ε
  have hη_pos : 0 < η := by positivity
  let u : ℝ := s₀ + η
  have hu_pos : 0 < u := by linarith
  let y : X := β • e₂
  let x : X := β • e₂ + u • e₁
  let z : X := β • e₂ + s₀ • e₁
  have hy_norm : ‖y‖ = β := by dsimp [y]; rw [norm_smul, he₂, mul_one, Real.norm_of_nonneg hβ0]
  have hy_lt : ‖y‖ < 1 := hy_norm.symm ▸ hβ1
  have hnorm_ortho : ∀ c : ℝ, ‖β • e₂ + c • e₁‖ ^ 2 = β ^ 2 + c ^ 2 := fun c ↦ by
    rw [norm_add_sq_real, norm_smul, norm_smul, he₂, he₁, mul_one, mul_one,
      Real.norm_of_nonneg hβ0, Real.norm_eq_abs, sq_abs, inner_smul_left, inner_smul_right, hortho']
    ring
  have hz_norm : ‖z‖ = 1 := by
    have hz_sq : ‖z‖ ^ 2 = 1 := by dsimp [z]; rw [hnorm_ortho s₀, hs₀_sq]; ring
    simpa [Real.sqrt_sq (norm_nonneg z)] using congrArg Real.sqrt hz_sq
  have hx_sq : ‖x‖ ^ 2 = 1 + 2 * s₀ * η + η ^ 2 := by
    dsimp [x, u]; rw [hnorm_ortho (s₀ + η)]; nlinarith
  have hx_gt : 1 < ‖x‖ := by nlinarith [norm_nonneg x]
  have hz_seg : z ∈ segment ℝ x y := by
    refine ⟨s₀ / u, 1 - s₀ / u, div_nonneg hs₀_pos.le hu_pos.le, ?_, by ring, ?_⟩
    · linarith [(div_le_one hu_pos).mpr (by dsimp [u]; linarith : s₀ ≤ u)]
    · dsimp [x, y, z]
      rw [smul_add, smul_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hu_pos.ne',
        add_comm ((s₀ / u * β) • e₂) (s₀ • e₁), add_assoc, ← add_smul,
        show s₀ / u * β + (1 - s₀ / u) * β = β by ring, add_comm]
  have hz_usp : unitSphereSegmentPoint x y hy_lt hx_gt = z :=
    (unitSphereSegmentPoint_unique hy_lt hx_gt hz_seg hz_norm).symm
  have hxz_norm : ‖x - z‖ = η := by
    rw [show x - z = η • e₁ by dsimp [x, z, u]; rw [add_sub_add_left_eq_sub, ← sub_smul,
      add_sub_cancel_left], norm_smul, he₁, mul_one, Real.norm_of_nonneg hη_pos.le]
  have hratio_ge : 1 / (s₀ + η / 2) ≤ squarenessRatio x y hy_lt hx_gt := by
    rw [squarenessRatio_def, hz_usp, hxz_norm, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [show (‖x‖ - 1) * (‖x‖ + 1) = η * (2 * s₀ + η) by nlinarith]
  have hdiff_le : 1 / s₀ ≤ 1 / (s₀ + η / 2) + ε := by
    have hden_pos : 0 < s₀ + η / 2 := by linarith
    rw [div_le_iff₀ hs₀_pos]
    have hmul : (1 / (s₀ + η / 2) + ε) * s₀ * (s₀ + η / 2) = s₀ + (s₀ + η / 2) * (s₀ * ε) := by
      field_simp [hden_pos.ne']
    have hge : s₀ + η / 2 ≤ s₀ + (s₀ + η / 2) * (s₀ * ε) := by dsimp [η]; nlinarith
    nlinarith
  linarith [hratio_ge.trans (squarenessRatio_le_modulusOfSquareness hy_lt hx_gt hy_norm.le hβ1)]

end InnerProductSpaceExplicit

private lemma one_mem_segment_real_of_lt {x y : ℝ} (hy : y < 1) (hx : 1 < x) :
    (1 : ℝ) ∈ segment ℝ x y := by
  have ht0 : 0 ≤ (x - 1) / (x - y) := div_nonneg (by linarith) (by linarith)
  have h1t0 : 0 ≤ 1 - (x - 1) / (x - y) := by
    linarith [(div_le_one (by linarith : 0 < x - y)).mpr (by linarith : x - 1 ≤ x - y)]
  refine ⟨1 - (x - 1) / (x - y), (x - 1) / (x - y), h1t0, ht0, by ring, ?_⟩
  have hxy : x - y ≠ 0 := by linarith
  simp only [smul_eq_mul]; field_simp; ring

/-- On the one-dimensional Euclidean space `ℝ`, $\xi_{\mathbb{R}}(\beta) = 1$ for every
$\beta \in [0, 1)$. -/
theorem modulusOfSquareness_real_eq_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    modulusOfSquareness ℝ β = 1 := by
  refine le_antisymm ?_ (one_le_modulusOfSquareness ℝ hβ0 hβ1)
  rw [modulusOfSquareness_def]
  set S := {r : ℝ | ∃ (x y : ℝ) (hy : ‖y‖ < 1) (hx : 1 < ‖x‖),
    ‖y‖ ≤ β ∧ r = squarenessRatio x y hy hx}
  rcases S.eq_empty_or_nonempty with hS | hSne
  · simp [hS]
  · refine csSup_le hSne ?_
    rintro r ⟨x, y, hy, hx, _, rfl⟩
    have hy_bounds : -1 < y ∧ y < 1 := abs_lt.mp (by simpa [Real.norm_eq_abs] using hy)
    have hx_abs : 1 < |x| := by simpa [Real.norm_eq_abs] using hx
    have hx_ne : x ≠ 0 := by rintro rfl; norm_num at hx_abs
    rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
    · have hx_lt : x < -1 := by rw [abs_of_neg hx_neg] at hx_abs; linarith
      obtain ⟨a, b, ha, hb, hab, heq⟩ := one_mem_segment_real_of_lt (x := -x) (y := -y)
        (by linarith) (by linarith)
      have hseg : (-1 : ℝ) ∈ segment ℝ x y :=
        ⟨a, b, ha, hb, hab, by simp only [smul_eq_mul] at heq ⊢; linarith⟩
      rw [squarenessRatio_def, (unitSphereSegmentPoint_unique hy hx hseg (by norm_num)).symm,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (by linarith : x - -1 < 0),
        abs_of_neg hx_neg, show -(x - -1) = -x - 1 by ring, div_self (by linarith)]
    · have hx_gt : 1 < x := by rwa [abs_of_pos hx_pos] at hx_abs
      rw [squarenessRatio_def,
        (unitSphereSegmentPoint_unique hy hx (one_mem_segment_real_of_lt hy_bounds.2 hx_gt)
          (by norm_num)).symm, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < x - 1), abs_of_pos hx_pos, div_self (by linarith)]

/-- Disproof of the unguarded one-dimensional case of Eq. (2.5) and Eq. (2.21): on the
one-dimensional Euclidean space `ℝ` at $\beta = 1/2 \in [0, 1)$,
$\xi_{\mathbb{R}}(1/2) = 1 \ne (1 - (1/2)^2)^{-1/2} = \psi(1/2)$. -/
theorem modulusOfSquareness_real_half_ne_hilbertSquarenessBound :
    modulusOfSquareness ℝ (1 / 2) ≠ hilbertSquarenessBound (1 / 2) := by
  rw [modulusOfSquareness_real_eq_one (by norm_num) (by norm_num),
    hilbertSquarenessBound_eq_one_div_sqrt (by norm_num) (by norm_num)]
  intro h
  have hsqrt_pos : 0 < Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2)
    (show Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = 1 by field_simp [hsqrt_pos.ne'] at h; linarith)
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- Negation of the unguarded universal Euclidean equality (Eq. (2.5), Eq. (2.21)):
`modulusOfSquareness X β = hilbertSquarenessBound β` fails over all nontrivial finite-dimensional
real inner product spaces `X` and `β ∈ [0, 1)`. -/
theorem not_forall_modulusOfSquareness_eq_hilbertSquarenessBound :
    ¬ ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
      [Nontrivial X] (β : ℝ),
      0 ≤ β → β < 1 → modulusOfSquareness X β = hilbertSquarenessBound β :=
  fun h ↦ modulusOfSquareness_real_half_ne_hilbertSquarenessBound
    (h ℝ (1 / 2) (by norm_num) (by norm_num))

end

end Papers.arxiv_2102_07609
