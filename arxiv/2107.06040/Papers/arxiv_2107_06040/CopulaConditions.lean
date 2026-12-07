module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingya Long, Zhengbang Li, Wei Zhang,
   Qizhai Li, "The Cauchy Combination Test under Arbitrary Dependence Structures",
   arXiv:2107.06040 (v4), https://arxiv.org/abs/2107.06040. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_06040.CopulaFamilies

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Verification of Conditions (D1) and (D2) for Product, FGM, Cuadras–Augé, and Normal Copulas

Section 5 verification of conditions (D1) and (D2) (`ArkivCCT.tex:511–620`) for the Product,
Farlie–Gumbel–Morgenstern (FGM), Cuadras–Augé (`θ ∈ [0, 1)`), and Normal (`|ρ_{ij}| ≤ ρ_max < 1`)
copula families.

## Main declarations

- `Papers.«arxiv-2107.06040».fgmCopula_satisfiesCondD1`,
  `Papers.«arxiv-2107.06040».fgmCopula_satisfiesCondD2`,
  `Papers.«arxiv-2107.06040».fgmCopula_uniformWeights_satisfiesCondD2`
- `Papers.«arxiv-2107.06040».productCopula_satisfiesCondD1`,
  `Papers.«arxiv-2107.06040».productCopula_satisfiesCondD2`,
  `Papers.«arxiv-2107.06040».productCopula_uniformWeights_satisfiesCondD2`
- `Papers.«arxiv-2107.06040».cuadrasAugeCopula_satisfiesCondD1`,
  `Papers.«arxiv-2107.06040».cuadrasAugeCopula_satisfiesCondD2`,
  `Papers.«arxiv-2107.06040».cuadrasAugeCopula_uniformWeights_satisfiesCondD2`
- `Papers.«arxiv-2107.06040».normalCopula_satisfiesCondD1`,
  `Papers.«arxiv-2107.06040».normalCopula_satisfiesCondD2`,
  `Papers.«arxiv-2107.06040».normalCopula_uniformWeights_satisfiesCondD2`

## Source correspondence

- `ArkivCCT.tex` (`arXiv:2107.06040v4`), Section 5
  (`ArkivCCT.tex:511–620`).

## Formalization notes

- For `(D2)` (`ArkivCCT.tex:162–172, 529–620`), with general weights `ω_i` and
  `m(t) = O(t^{γ/2})`, the exponent range narrows relative to equal weights `ω_i = 1 / m`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_06040

open Filter MeasureTheory ProbabilityTheory Real Set Asymptotics TauCeti.Probability
open scoped ENNReal NNReal Topology

/-- Explicit-rate wrapper for `satisfiesCondD1_of_uniform_copula_bound` preventing `whnf` unfolding
of concrete `δ` and `B` definitions during elaboration. -/
theorem satisfiesCondD1_of_explicit_bound {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ω : Fin m → ℝ} {p : Fin m → Ω → ℝ} {C : Fin m → Fin m → Copula}
    {δ B : ℝ → ℝ} (hω : IsCctWeights ω) (hC : HasPairwiseCopulas P p C)
    (hδ_pos : ∀ᶠ t in atTop, 0 < δ t) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hδt : Tendsto (fun t ↦ δ t * t) atTop atTop)
    (hB : B =o[atTop] (fun t : ℝ ↦ 1 / t))
    (hbound : ∀ᶠ t in atTop, ∀ ⦃i j : Fin m⦄, i ≠ j →
      ∀ (ha : ((ω i / π) * ((m : ℝ) / t)) ∈ Icc (0 : ℝ) 1)
        (hb : ((ω j / π) * ((m : ℝ) / (δ t * t))) ∈ Icc (0 : ℝ) 1)
        (ha' : ((ω i / π) * ((m : ℝ) / ((1 + δ t) * t))) ∈ Icc (0 : ℝ) 1),
        C i j ⟨_, ha⟩ ⟨_, hb⟩ ≤ B t ∧
          ((ω i / π) * ((m : ℝ) / ((1 + δ t) * t))) -
            C i j ⟨_, ha'⟩ ⟨1 - _, ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩⟩ ≤ B t) :
    SatisfiesCondD1 P ω p :=
  satisfiesCondD1_of_uniform_copula_bound hω hC hδ_pos hδ_zero hδt hB hbound

/-- Explicit-rate wrapper for `satisfiesCondD2_of_uniform_copula_bound` preventing `whnf` unfolding
of concrete `δ` and `B` definitions during elaboration. -/
theorem satisfiesCondD2_of_explicit_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ : ℝ} {m : ℝ → ℕ}
    {ω : ∀ t, Fin (m t) → ℝ} {p : ∀ t, Fin (m t) → Ω → ℝ} {C : ∀ t, Fin (m t) → Fin (m t) → Copula}
    {δ B : ℝ → ℝ}
    (hω : ∀ᶠ t in atTop, IsCctWeights (ω t))
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t) (C t))
    (hδ_pos : ∀ᶠ t in atTop, 0 < δ t) (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hδt : Tendsto (fun t ↦ δ t * t) atTop atTop)
    (hm_t : Tendsto (fun t : ℝ ↦ (m t : ℝ) / t) atTop (𝓝 0))
    (hm_δt : Tendsto (fun t : ℝ ↦ (m t : ℝ) / (δ t * t)) atTop (𝓝 0))
    (hB_nn : ∀ᶠ t in atTop, 0 ≤ B t)
    (hB : B =o[atTop] (fun t : ℝ ↦ 1 / t ^ (1 + γ)))
    (hbound : ∀ᶠ t in atTop, ∀ ⦃i j : Fin (m t)⦄, i ≠ j →
      ∀ (ha : ((ω t i / π) * ((m t : ℝ) / t)) ∈ Icc (0 : ℝ) 1)
        (hb : ((ω t j / π) * ((m t : ℝ) / (δ t * t))) ∈ Icc (0 : ℝ) 1)
        (ha' : ((ω t i / π) * ((m t : ℝ) / ((1 + δ t) * t))) ∈ Icc (0 : ℝ) 1),
        C t i j ⟨_, ha⟩ ⟨_, hb⟩ ≤ B t ∧
          ((ω t i / π) * ((m t : ℝ) / ((1 + δ t) * t))) -
            C t i j ⟨_, ha'⟩ ⟨1 - _, ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩⟩ ≤ B t) :
    SatisfiesCondD2 P γ m ω p :=
  satisfiesCondD2_of_uniform_copula_bound hω hC hδ_pos hδ_zero hδt hm_t hm_δt hB_nn hB hbound

/-! ### 5. Verification of (D1) and (D2) for Product and FGM Copulas -/

private theorem fgmCopula_quadrant_le {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1)
    {a b a' : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1) :
    fgmCopula θ hθ ⟨a, ha⟩ ⟨b, hb⟩ ≤ 2 * (a * b) ∧
      a' - fgmCopula θ hθ ⟨a', ha'⟩ ⟨1 - b, ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩⟩ ≤
        2 * (a' * b) := by
  have h1a : 1 - a ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ha.2, sub_le_self 1 ha.1⟩
  have h1b : 1 - b ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩
  have h1a' : 1 - a' ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ha'.2, sub_le_self 1 ha'.1⟩
  refine ⟨?_, ?_⟩
  · rw [fgmCopula_apply θ hθ]
    have hp1 : (1 - a) * (1 - b) ≤ 1 := (mul_le_of_le_one_left h1b.1 h1a.2).trans h1b.2
    have hp0 : 0 ≤ (1 - a) * (1 - b) := mul_nonneg h1a.1 h1b.1
    have hfac : 1 + θ * (1 - a) * (1 - b) ≤ 2 := by
      have hmul : θ * (1 - a) * (1 - b) ≤ 1 := by
        calc θ * (1 - a) * (1 - b) = θ * ((1 - a) * (1 - b)) := by ring
          _ ≤ 1 * ((1 - a) * (1 - b)) := mul_le_mul_of_nonneg_right hθ.2 hp0
          _ ≤ 1 := by linarith
      linarith
    calc a * b * (1 + θ * (1 - a) * (1 - b)) ≤ a * b * 2 :=
          mul_le_mul_of_nonneg_left hfac (mul_nonneg ha.1 hb.1)
      _ = 2 * (a * b) := by ring
  · rw [fgmCopula_apply θ hθ]
    have heq : a' - a' * (1 - b) * (1 + θ * (1 - a') * (1 - (1 - b))) =
        (a' * b) * (1 - θ * (1 - a') * (1 - b)) := by ring
    rw [heq]
    have hp1 : (1 - a') * (1 - b) ≤ 1 := (mul_le_of_le_one_left h1b.1 h1a'.2).trans h1b.2
    have hp0 : 0 ≤ (1 - a') * (1 - b) := mul_nonneg h1a'.1 h1b.1
    have hfac : 1 - θ * (1 - a') * (1 - b) ≤ 2 := by
      have hmul : -1 ≤ θ * (1 - a') * (1 - b) := by
        calc (-1 : ℝ) ≤ -1 * ((1 - a') * (1 - b)) := by linarith
          _ ≤ θ * ((1 - a') * (1 - b)) := mul_le_mul_of_nonneg_right hθ.1 hp0
          _ = θ * (1 - a') * (1 - b) := by ring
      linarith
    calc a' * b * (1 - θ * (1 - a') * (1 - b)) ≤ a' * b * 2 :=
          mul_le_mul_of_nonneg_left hfac (mul_nonneg ha'.1 hb.1)
      _ = 2 * (a' * b) := by ring

/-- **FGM copula satisfies (D1)** (`ArkivCCT.tex:535–553`) for all `θ ∈ [-1, 1]`. -/
theorem fgmCopula_satisfiesCondD1 {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ω : Fin m → ℝ} {p : Fin m → Ω → ℝ}
    {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1)
    (hω : IsCctWeights ω)
    (hC : HasPairwiseCopulas P p (fun _ _ ↦ fgmCopula θ hθ)) :
    SatisfiesCondD1 P ω p := by
  refine satisfiesCondD1_of_sq_div_bound (c := 2) hω hC ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht i j _ ha hb ha'
  obtain ⟨hb1, hb2⟩ := prod_thresh_le hω ht (Real.rpow_pos_of_pos ht _) i j
  obtain ⟨hq1, hq2⟩ := fgmCopula_quadrant_le hθ ha hb ha'
  exact ⟨hq1.trans (by linarith), hq2.trans (by linarith)⟩

/-- **FGM copula satisfies (D2)** (`ArkivCCT.tex:554–559`) for all `θ ∈ [-1, 1]` and general
weights when `0 < γ < 1 / 2` and `m(t) = O(t^{γ/2})`. -/
theorem fgmCopula_satisfiesCondD2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ : ℝ} {m : ℝ → ℕ}
    {ω : ∀ t, Fin (m t) → ℝ} {p : ∀ t, Fin (m t) → Ω → ℝ}
    {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1)
    (hγ0 : 0 < γ) (hγ_half : γ < 1 / 2)
    (hm : (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)))
    (hω : ∀ᶠ t in atTop, IsCctWeights (ω t))
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t) (fun _ _ ↦ fgmCopula θ hθ)) :
    SatisfiesCondD2 P γ m ω p := by
  refine satisfiesCondD2_of_sq_div_bound zero_le_two hγ0 hγ_half hm hω hC ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hω] with t ht hωt i j _ ha hb ha'
  obtain ⟨hb1, hb2⟩ := prod_thresh_le hωt ht (Real.rpow_pos_of_pos ht _) i j
  obtain ⟨hq1, hq2⟩ := fgmCopula_quadrant_le hθ ha hb ha'
  exact ⟨hq1.trans (by linarith), hq2.trans (by linarith)⟩

/-- **FGM copula satisfies (D2)** under equal weights `ω_i = 1 / m` for `θ ∈ [-1, 1]` and
`0 < γ < 1`. -/
theorem fgmCopula_uniformWeights_satisfiesCondD2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ : ℝ} {m : ℝ → ℕ} {p : ∀ t, Fin (m t) → Ω → ℝ}
    {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hm_pos : ∀ᶠ t in atTop, 0 < m t)
    (hm : (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)))
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t) (fun _ _ ↦ fgmCopula θ hθ)) :
    SatisfiesCondD2 P γ m (fun t ↦ uniformCctWeights (m t)) p := by
  refine satisfiesCondD2_uniform_of_inv_bound zero_le_two hγ0 hγ1 hm_pos hm hC ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht i j _ ha hb ha'
  obtain ⟨hb1, hb2⟩ := prod_thresh_uniform_le ht (Real.rpow_pos_of_pos ht _) i j
  obtain ⟨hq1, hq2⟩ := fgmCopula_quadrant_le hθ ha hb ha'
  exact ⟨hq1.trans (by linarith), hq2.trans (by linarith)⟩

private theorem productCopula_eq_fgm :
    productCopula = fgmCopula 0 ⟨by norm_num, by norm_num⟩ := by
  let h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  ext u v
  rw [productCopula_apply, fgmCopula_apply 0 h0]
  ring

/-- **Product copula satisfies (D1)** (`ArkivCCT.tex:511–528`). -/
theorem productCopula_satisfiesCondD1 {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ω : Fin m → ℝ} {p : Fin m → Ω → ℝ}
    (hω : IsCctWeights ω)
    (hC : HasPairwiseCopulas P p (fun _ _ ↦ productCopula)) :
    SatisfiesCondD1 P ω p :=
  fgmCopula_satisfiesCondD1 ⟨by norm_num, by norm_num⟩ hω (productCopula_eq_fgm ▸ hC)

/-- **Product copula satisfies (D2)** (`ArkivCCT.tex:529–534`) for general weights when
`0 < γ < 1 / 2` and `m(t) = O(t^{γ/2})`. -/
theorem productCopula_satisfiesCondD2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ : ℝ} {m : ℝ → ℕ}
    {ω : ∀ t, Fin (m t) → ℝ} {p : ∀ t, Fin (m t) → Ω → ℝ}
    (hγ0 : 0 < γ) (hγ_half : γ < 1 / 2)
    (hm : (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)))
    (hω : ∀ᶠ t in atTop, IsCctWeights (ω t))
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t) (fun _ _ ↦ productCopula)) :
    SatisfiesCondD2 P γ m ω p :=
  fgmCopula_satisfiesCondD2 ⟨by norm_num, by norm_num⟩ hγ0 hγ_half hm hω
    (productCopula_eq_fgm ▸ hC)

/-- **Product copula satisfies (D2)** under equal weights `ω_i = 1 / m` for `0 < γ < 1` and
`m(t) = O(t^{γ/2})`. -/
theorem productCopula_uniformWeights_satisfiesCondD2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ : ℝ} {m : ℝ → ℕ} {p : ∀ t, Fin (m t) → Ω → ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hm_pos : ∀ᶠ t in atTop, 0 < m t)
    (hm : (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)))
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t) (fun _ _ ↦ productCopula)) :
    SatisfiesCondD2 P γ m (fun t ↦ uniformCctWeights (m t)) p :=
  fgmCopula_uniformWeights_satisfiesCondD2 ⟨by norm_num, by norm_num⟩ hγ0 hγ1 hm_pos hm
    (productCopula_eq_fgm ▸ hC)

/-! ### 6. Verification of (D1) and (D2) for Cuadras–Augé Copula (`θ ∈ [0, 1)`) -/

private theorem self_le_rpow_of_mem_Icc {x α : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) : x ≤ x ^ α := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · rw [Real.zero_rpow hα0.ne']
  · simpa using Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hα1

private theorem cuadrasAugeCopula_quadrant_le {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    {a b a' : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1)
    (ha'b : a' ≤ 1 - b) :
    let hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ₀, hθ₁.le⟩
    cuadrasAugeCopula θ hθ ⟨a, ha⟩ ⟨b, hb⟩ ≤ a * b ^ (1 - θ) ∧
      a' - cuadrasAugeCopula θ hθ ⟨a', ha'⟩
        ⟨1 - b, ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩⟩ ≤ a' * b := by
  intro hθ
  have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ₁
  refine ⟨?_, ?_⟩
  · rw [cuadrasAugeCopula_apply θ hθ, Real.mul_rpow ha.1 hb.1, ← mul_assoc]
    have hmin : (min a b) ^ θ ≤ a ^ θ :=
      Real.rpow_le_rpow (le_min ha.1 hb.1) (min_le_left a b) hθ₀
    have ha_pow : a ^ θ * a ^ (1 - θ) = a := by
      rw [← Real.rpow_add_of_nonneg ha.1 hθ₀ h1θ0.le]; norm_num
    calc (min a b) ^ θ * a ^ (1 - θ) * b ^ (1 - θ)
        ≤ (a ^ θ * a ^ (1 - θ)) * b ^ (1 - θ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hmin (Real.rpow_nonneg ha.1 _)) (Real.rpow_nonneg hb.1 _)
      _ = a * b ^ (1 - θ) := by rw [ha_pow]
  · rw [cuadrasAugeCopula_apply θ hθ, min_eq_left ha'b,
      Real.mul_rpow ha'.1 (sub_nonneg.mpr hb.2), ← mul_assoc]
    have ha'_pow : a' ^ θ * a' ^ (1 - θ) = a' := by
      rw [← Real.rpow_add_of_nonneg ha'.1 hθ₀ h1θ0.le]; norm_num
    rw [ha'_pow]
    have hpow_ge : 1 - b ≤ (1 - b) ^ (1 - θ) :=
      self_le_rpow_of_mem_Icc (sub_nonneg.mpr hb.2) (sub_le_self 1 hb.1) h1θ0 (by linarith)
    nlinarith [ha'.1]

private theorem cuadrasAuge_thresh_le {m : ℕ} {ω : Fin m → ℝ} (hω : IsCctWeights ω)
    {θ t δ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (ht : 0 < t) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm_δt : (m : ℝ) / (δ * t) ≤ 1 / 2) (i j : Fin m) :
    let a := (ω i / π) * ((m : ℝ) / t)
    let b := (ω j / π) * ((m : ℝ) / (δ * t))
    let a' := (ω i / π) * ((m : ℝ) / ((1 + δ) * t))
    a' ≤ 1 - b ∧
      a * b ^ (1 - θ) ≤ ((m : ℝ) / t) * ((m : ℝ) / (δ * t)) ^ (1 - θ) ∧
      a' * b ≤ ((m : ℝ) / t) * ((m : ℝ) / (δ * t)) ^ (1 - θ) := by
  intro a b a'
  have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hwi : ω i / π ≤ 1 := div_le_one_of_le₀ ((hω.le_one i).trans hpi1) pi_pos.le
  have hwj : ω j / π ≤ 1 := div_le_one_of_le₀ ((hω.le_one j).trans hpi1) pi_pos.le
  have hwi0 : 0 ≤ ω i := hω.1 i
  have hwj0 : 0 ≤ ω j := hω.1 j
  have ha0 : 0 ≤ a := by dsimp only [a]; positivity
  have hb0 : 0 ≤ b := by dsimp only [b]; positivity
  have ha'0 : 0 ≤ a' := by dsimp only [a']; positivity
  have ha_le : a ≤ (m : ℝ) / t := mul_le_of_le_one_left (by positivity) hwi
  have hb_le : b ≤ (m : ℝ) / (δ * t) := mul_le_of_le_one_left (by positivity) hwj
  have ha'_le : a' ≤ (m : ℝ) / t :=
    (mul_le_mul hwi (div_le_div_of_nonneg_left (Nat.cast_nonneg m) ht (by nlinarith))
      (by positivity) zero_le_one).trans_eq (one_mul _)
  have hmt1 : (m : ℝ) / t ≤ 1 / 2 :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg m) (mul_pos hδ ht) (by nlinarith)).trans hm_δt
  have h1 : a * b ^ (1 - θ) ≤ ((m : ℝ) / t) * ((m : ℝ) / (δ * t)) ^ (1 - θ) :=
    mul_le_mul ha_le (Real.rpow_le_rpow hb0 hb_le h1θ0.le) (Real.rpow_nonneg hb0 _) (by positivity)
  have h2 : a' * b ≤ ((m : ℝ) / t) * ((m : ℝ) / (δ * t)) ^ (1 - θ) := by
    have hm_δt1 : (m : ℝ) / (δ * t) ≤ 1 := hm_δt.trans (by norm_num)
    have hb_rpow : b ≤ ((m : ℝ) / (δ * t)) ^ (1 - θ) :=
      hb_le.trans (self_le_rpow_of_mem_Icc (by positivity) hm_δt1 h1θ0 (by linarith))
    exact mul_le_mul ha'_le hb_rpow hb0 (by positivity)
  exact ⟨by linarith [hb_le.trans hm_δt, ha'_le.trans hmt1], h1, h2⟩

/-- **Cuadras–Augé copula satisfies (D1)** (`ArkivCCT.tex:560–577`) for all `θ ∈ [0, 1)`. -/
theorem cuadrasAugeCopula_satisfiesCondD1 {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ω : Fin m → ℝ} {p : Fin m → Ω → ℝ}
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hω : IsCctWeights ω)
    (hC : HasPairwiseCopulas P p (fun _ _ ↦ cuadrasAugeCopula θ ⟨hθ₀, hθ₁.le⟩)) :
    SatisfiesCondD1 P ω p := by
  let δ : ℝ → ℝ := fun t ↦ t ^ (-(1 - θ) / 2)
  let B : ℝ → ℝ := fun t ↦ ((m : ℝ) / t) * ((m : ℝ) / (δ t * t)) ^ (1 - θ)
  have hδt_lim : Tendsto (fun t : ℝ ↦ δ t * t) atTop atTop :=
    tendsto_rpow_mul_self_atTop (by linarith : 0 < -(1 - θ) / 2 + 1)
  have hB_o : B =o[atTop] (fun t : ℝ ↦ 1 / t) := by
    have hprod_pos : 0 < (1 - θ) * (1 + θ) := mul_pos (sub_pos.mpr hθ₁) (by linarith)
    have hbase : (fun t : ℝ ↦ t ^ (-(1 + (1 - θ ^ 2) / 2))) =o[atTop] (fun t : ℝ ↦ 1 / t) :=
      (isLittleO_rpow_one_div (by linarith : -(1 + (1 - θ ^ 2) / 2) < -(1 : ℝ))).congr
        (fun _ ↦ rfl) (fun _ ↦ by rw [Real.rpow_one])
    refine (hbase.const_mul_left ((m : ℝ) ^ (2 - θ))).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (m : ℝ) / t = (m : ℝ) * t ^ (-1 : ℝ) := by
      rw [Real.rpow_neg ht.le, Real.rpow_one, div_eq_mul_inv]
    have h2 : (m : ℝ) / (δ t * t) = (m : ℝ) * t ^ (-((1 + θ) / 2)) := by
      have hden : δ t * t = t ^ ((1 + θ) / 2) := by
        dsimp only [δ]; rw [rpow_mul_self_eq ht]; ring_nf
      rw [hden, div_eq_mul_inv, ← Real.rpow_neg ht.le]
    have hm_pow : (m : ℝ) * (m : ℝ) ^ (1 - θ) = (m : ℝ) ^ (2 - θ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add_of_nonneg hm0 zero_le_one (sub_nonneg.mpr hθ₁.le)]
      congr 1; ring
    have ht_pow : t ^ (-1 : ℝ) * (t ^ (-((1 + θ) / 2))) ^ (1 - θ) =
        t ^ (-(1 + (1 - θ ^ 2) / 2)) := by
      rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]
      congr 1; ring
    dsimp only [B]
    rw [h1, h2, Real.mul_rpow hm0 (Real.rpow_nonneg ht.le _)]
    symm
    calc (m : ℝ) * t ^ (-1 : ℝ) * ((m : ℝ) ^ (1 - θ) * (t ^ (-((1 + θ) / 2))) ^ (1 - θ))
        = ((m : ℝ) * (m : ℝ) ^ (1 - θ)) * (t ^ (-1 : ℝ) * (t ^ (-((1 + θ) / 2))) ^ (1 - θ)) := by
          ring
      _ = (m : ℝ) ^ (2 - θ) * t ^ (-(1 + (1 - θ ^ 2) / 2)) := by rw [hm_pow, ht_pow]
  refine satisfiesCondD1_of_explicit_bound hω hC
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact Real.rpow_pos_of_pos ht _)
    ((tendsto_rpow_neg_atTop (by linarith : 0 < (1 - θ) / 2)).congr (fun _ ↦ by congr 1; ring))
    hδt_lim hB_o ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_const_nhds.div_atTop hδt_lim).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t ht1 hm_half i j _ ha hb ha'
  have ht : 0 < t := zero_lt_one.trans ht1
  have hδ1 : δ t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)
  obtain ⟨ha'b, hb1, hb2⟩ :=
    cuadrasAuge_thresh_le hω hθ₀ hθ₁ ht (Real.rpow_pos_of_pos ht _) hδ1 hm_half i j
  obtain ⟨hq1, hq2⟩ := cuadrasAugeCopula_quadrant_le hθ₀ hθ₁ ha hb ha' ha'b
  exact ⟨hq1.trans hb1, hq2.trans hb2⟩

/-- **Cuadras–Augé copula satisfies (D2)** (`ArkivCCT.tex:578–583`) for `θ ∈ [0, 1)`,
`0 < γ < 2 (1 - θ) / (4 - θ)`, and `m(t) = O(t^{γ/2})`. -/
theorem cuadrasAugeCopula_satisfiesCondD2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ : ℝ} {m : ℝ → ℕ}
    {ω : ∀ t, Fin (m t) → ℝ} {p : ∀ t, Fin (m t) → Ω → ℝ}
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hγ0 : 0 < γ) (hγ_ub : γ < 2 * (1 - θ) / (4 - θ))
    (hm : (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)))
    (hω : ∀ᶠ t in atTop, IsCctWeights (ω t))
    (hC : ∀ᶠ t in atTop,
      HasPairwiseCopulas P (p t) (fun _ _ ↦ cuadrasAugeCopula θ ⟨hθ₀, hθ₁.le⟩)) :
    SatisfiesCondD2 P γ m ω p := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have h4θ : 0 < 4 - θ := by linarith
  have hgap_pos : 0 < (1 - θ) - (4 - θ) * γ / 2 := by rw [lt_div_iff₀ h4θ] at hγ_ub; linarith
  set β : ℝ := ((1 - θ) - (4 - θ) * γ / 2) / (2 * (1 - θ))
  have hβ0 : 0 < β := div_pos hgap_pos (by positivity)
  have hβ_half : β < 1 / 2 := by rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith
  have hγ_half : γ < 1 / 2 := by
    have : 2 * (1 - θ) / (4 - θ) ≤ 1 / 2 := by rw [div_le_div_iff₀ h4θ zero_lt_two]; linarith
    linarith
  let δ : ℝ → ℝ := fun t ↦ t ^ (-β)
  have hδt_lim : Tendsto (fun t : ℝ ↦ δ t * t) atTop atTop :=
    tendsto_rpow_mul_self_atTop (by linarith : 0 < -β + 1)
  have hm_t_lim : Tendsto (fun t : ℝ ↦ (m t : ℝ) / t) atTop (𝓝 0) :=
    (tendsto_div_rpow_zero hm (by linarith : γ / 2 < 1)).congr (fun _ ↦ by rw [Real.rpow_one])
  have hm_δt_lim : Tendsto (fun t : ℝ ↦ (m t : ℝ) / (δ t * t)) atTop (𝓝 0) :=
    (tendsto_div_rpow_zero hm (by linarith : γ / 2 < -β + 1)).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [δ]; rw [rpow_mul_self_eq ht])
  let B : ℝ → ℝ := fun t ↦ ((m t : ℝ) / t) * ((m t : ℝ) / (δ t * t)) ^ (1 - θ)
  have hB_o : B =o[atTop] (fun t : ℝ ↦ 1 / t ^ (1 + γ)) := by
    obtain ⟨C₀, hC₀⟩ := hm.bound
    set C : ℝ := max C₀ 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hexp_lt : (γ / 2 - 1) + (1 - θ) * (γ / 2 - (1 - β)) < -(1 + γ) := by
      have hβ_eq : (1 - θ) * β = ((1 - θ) - (4 - θ) * γ / 2) / 2 := by
        dsimp only [β]; field_simp [h1θ.ne']
      nlinarith
    have hbig : B =O[atTop] (fun t : ℝ ↦ t ^ ((γ / 2 - 1) + (1 - θ) * (γ / 2 - (1 - β)))) := by
      rw [Asymptotics.isBigO_iff]; refine ⟨C * C ^ (1 - θ), ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ), hC₀] with t ht hmt
      have hden : δ t * t = t ^ (1 - β) := by dsimp only [δ]; rw [rpow_mul_self_eq ht]; ring_nf
      have hmt' : (m t : ℝ) ≤ C * t ^ (γ / 2) := by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
          Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)] at hmt
        exact hmt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.le _))
      have h1 : (m t : ℝ) / t ≤ C * t ^ (γ / 2 - 1) := by
        rw [Real.rpow_sub ht (γ / 2) 1, Real.rpow_one, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hmt' ht.le
      have h2 : (m t : ℝ) / (δ t * t) ≤ C * t ^ (γ / 2 - (1 - β)) := by
        rw [hden, Real.rpow_sub ht (γ / 2) (1 - β), ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hmt' (Real.rpow_nonneg ht.le _)
      rw [Real.norm_of_nonneg (by dsimp only [B]; positivity),
        Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), Real.rpow_add ht,
        mul_comm (1 - θ), Real.rpow_mul ht.le]
      dsimp only [B]
      calc ((m t : ℝ) / t) * ((m t : ℝ) / (δ t * t)) ^ (1 - θ)
          ≤ (C * t ^ (γ / 2 - 1)) * (C * t ^ (γ / 2 - (1 - β))) ^ (1 - θ) :=
            mul_le_mul h1 (Real.rpow_le_rpow (by positivity) h2 h1θ.le)
              (Real.rpow_nonneg (by positivity) _) (by positivity)
        _ = C * C ^ (1 - θ) * (t ^ (γ / 2 - 1) * (t ^ (γ / 2 - (1 - β))) ^ (1 - θ)) := by
            rw [Real.mul_rpow hC_pos.le (Real.rpow_nonneg ht.le _)]; ring
    exact hbig.trans_isLittleO (isLittleO_rpow_one_div hexp_lt)
  refine satisfiesCondD2_of_explicit_bound hω hC
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact Real.rpow_pos_of_pos ht _)
    (tendsto_rpow_neg_atTop (by linarith)) hδt_lim hm_t_lim hm_δt_lim
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; dsimp only [B]; positivity) hB_o ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hω,
    hm_δt_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    t ht1 hωt hm_half i j _ ha hb ha'
  have ht : 0 < t := zero_lt_one.trans ht1
  have hδ1 : δ t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)
  obtain ⟨ha'b, hb1, hb2⟩ :=
    cuadrasAuge_thresh_le hωt hθ₀ hθ₁ ht (Real.rpow_pos_of_pos ht _) hδ1 hm_half i j
  obtain ⟨hq1, hq2⟩ := cuadrasAugeCopula_quadrant_le hθ₀ hθ₁ ha hb ha' ha'b
  exact ⟨hq1.trans hb1, hq2.trans hb2⟩

/-- **Cuadras–Augé copula satisfies (D2)** under equal weights `ω_i = 1 / m` for `θ ∈ [0, 1)`,
`0 < γ < 1 - θ`, and `m(t) = O(t^{γ/2})`. -/
theorem cuadrasAugeCopula_uniformWeights_satisfiesCondD2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ : ℝ} {m : ℝ → ℕ} {p : ∀ t, Fin (m t) → Ω → ℝ}
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hγ0 : 0 < γ) (hγ_ub : γ < 1 - θ)
    (hm_pos : ∀ᶠ t in atTop, 0 < m t)
    (hm : (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)))
    (hC : ∀ᶠ t in atTop,
      HasPairwiseCopulas P (p t) (fun _ _ ↦ cuadrasAugeCopula θ ⟨hθ₀, hθ₁.le⟩)) :
    SatisfiesCondD2 P γ m (fun t ↦ uniformCctWeights (m t)) p := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hgap : 0 < 1 - θ - γ := sub_pos.mpr hγ_ub
  set β : ℝ := (1 - θ - γ) / (2 * (1 - θ))
  have hβ0 : 0 < β := div_pos hgap (by positivity)
  have hβ_half : β < 1 / 2 := by rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith
  let δ : ℝ → ℝ := fun t ↦ t ^ (-β)
  have hδt_lim : Tendsto (fun t : ℝ ↦ δ t * t) atTop atTop :=
    tendsto_rpow_mul_self_atTop (by linarith : 0 < -β + 1)
  have hm_t_lim : Tendsto (fun t : ℝ ↦ (m t : ℝ) / t) atTop (𝓝 0) :=
    (tendsto_div_rpow_zero hm (by linarith : γ / 2 < 1)).congr (fun _ ↦ by rw [Real.rpow_one])
  have hm_δt_lim : Tendsto (fun t : ℝ ↦ (m t : ℝ) / (δ t * t)) atTop (𝓝 0) :=
    (tendsto_div_rpow_zero hm (by linarith : γ / 2 < -β + 1)).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [δ]; rw [rpow_mul_self_eq ht])
  let B : ℝ → ℝ := fun t ↦ (1 / t) * (1 / (δ t * t)) ^ (1 - θ)
  have hB_o : B =o[atTop] (fun t : ℝ ↦ 1 / t ^ (1 + γ)) := by
    have hβ_eq : (1 - θ) * β = (1 - θ - γ) / 2 := by dsimp only [β]; field_simp [h1θ.ne']
    have hexp_lt : -1 - (1 - θ) * (1 - β) < -(1 + γ) := by nlinarith
    refine (isLittleO_rpow_one_div hexp_lt).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hden : δ t * t = t ^ (1 - β) := by dsimp only [δ]; rw [rpow_mul_self_eq ht]; ring_nf
    dsimp only [B]
    rw [hden, one_div, one_div, Real.inv_rpow (Real.rpow_nonneg ht.le _),
      ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le, ← Real.rpow_neg_one t, ← Real.rpow_add ht]
    congr 1; ring
  have hω : ∀ᶠ t in atTop, IsCctWeights (uniformCctWeights (m t)) := by
    filter_upwards [hm_pos] with t hmt
    have : NeZero (m t) := ⟨hmt.ne'⟩
    exact (isPosCctWeights_uniformCctWeights (m t)).isCctWeights
  have hB_nn : ∀ᶠ t in atTop, 0 ≤ B t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; dsimp only [B]; positivity
  refine satisfiesCondD2_of_explicit_bound hω hC
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact Real.rpow_pos_of_pos ht _)
    (tendsto_rpow_neg_atTop hβ0) hδt_lim hm_t_lim hm_δt_lim hB_nn hB_o ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hm_pos,
    (tendsto_const_nhds.div_atTop hδt_lim).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    t ht1 hmt_pos hδt_half i j _ ha hb ha'
  have ht : 0 < t := zero_lt_one.trans ht1
  have hδ : 0 < δ t := Real.rpow_pos_of_pos ht _
  have hδ1 : δ t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)
  have hm_ne : ((m t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmt_pos.ne'
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have ha_le : (uniformCctWeights (m t) i / π) * ((m t : ℝ) / t) ≤ 1 / t := by
    simp only [uniformCctWeights_apply]; field_simp [hm_ne, pi_ne_zero, ht.ne']; nlinarith
  have ha'_le : (uniformCctWeights (m t) i / π) * ((m t : ℝ) / ((1 + δ t) * t)) ≤ 1 / t := by
    simp only [uniformCctWeights_apply]
    field_simp [hm_ne, pi_ne_zero, ht.ne', (show 1 + δ t ≠ 0 by linarith)]
    nlinarith [hδ]
  have hb_le : (uniformCctWeights (m t) j / π) * ((m t : ℝ) / (δ t * t)) ≤ 1 / (δ t * t) := by
    simp only [uniformCctWeights_apply]; field_simp [hm_ne, pi_ne_zero, hδ.ne', ht.ne']; nlinarith
  have h1t_le : 1 / t ≤ 1 / (δ t * t) :=
    div_le_div_of_nonneg_left zero_le_one (mul_pos hδ ht) (mul_le_of_le_one_left ht.le hδ1)
  have ha'b : (uniformCctWeights (m t) i / π) * ((m t : ℝ) / ((1 + δ t) * t)) ≤
      1 - (uniformCctWeights (m t) j / π) * ((m t : ℝ) / (δ t * t)) := by
    linarith [ha'_le.trans (h1t_le.trans hδt_half), hb_le.trans hδt_half]
  obtain ⟨hq1, hq2⟩ := cuadrasAugeCopula_quadrant_le hθ₀ hθ₁ ha hb ha' ha'b
  have h1 : ((uniformCctWeights (m t) i / π) * ((m t : ℝ) / t)) *
      ((uniformCctWeights (m t) j / π) * ((m t : ℝ) / (δ t * t))) ^ (1 - θ) ≤ B t :=
    mul_le_mul ha_le (Real.rpow_le_rpow hb.1 hb_le h1θ.le) (Real.rpow_nonneg hb.1 _)
      (by positivity)
  have h2 : ((uniformCctWeights (m t) i / π) * ((m t : ℝ) / ((1 + δ t) * t))) *
      ((uniformCctWeights (m t) j / π) * ((m t : ℝ) / (δ t * t))) ≤ B t := by
    have hpow : (uniformCctWeights (m t) j / π) * ((m t : ℝ) / (δ t * t)) ≤
        (1 / (δ t * t)) ^ (1 - θ) :=
      hb_le.trans (self_le_rpow_of_mem_Icc (by positivity) (hδt_half.trans (by norm_num))
        h1θ (by linarith))
    exact mul_le_mul ha'_le hpow hb.1 (by positivity)
  exact ⟨hq1.trans h1, hq2.trans h2⟩

/-! ### 7. Verification of (D1) and (D2) for Normal Copula (`|ρ_{ij}| ≤ ρ_max < 1`) -/

private theorem normalCopula_bivariate_bound {ρ_max ρ y₀ u a b a' : ℝ}
    (_hρmax0 : 0 ≤ ρ_max) (hρmax1 : ρ_max < 1) (hρ : |ρ| ≤ ρ_max)
    (hy₀_le : y₀ ≤ Real.exp (-18))
    (hsand : ∀ y ∈ Ioo (0 : ℝ) y₀,
      Real.sqrt (Real.log (1 / y ^ 2) + 1) - 1 ≤ (gaussianReal 0 1).quantile (1 - y))
    (hu0 : 0 < u) (hu_lt : u < y₀)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1)
    (hau : a ≤ u) (hbu : b ≤ u) (ha'u : a' ≤ u) :
    let hρ_mem : ρ ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [(abs_le.mp hρ).1], by linarith [(abs_le.mp hρ).2]⟩
    let c := Real.sqrt (Real.log (1 / u ^ 2) + 1) - 1
    (normalCopula ρ hρ_mem).cdf a b ≤
      (2 * π * Real.sqrt (1 - ρ_max))⁻¹ * (2 : ℝ) ^ ((3 : ℝ) / 2) *
        Real.exp (-c ^ 2 / (1 + ρ_max)) ∧
    a' - (normalCopula ρ hρ_mem).cdf a' (1 - b) ≤
      (2 * π * Real.sqrt (1 - ρ_max))⁻¹ * (2 : ℝ) ^ ((3 : ℝ) / 2) *
        Real.exp (-c ^ 2 / (1 + ρ_max)) := by
  intro hρ_mem c
  obtain ⟨hρ_lb, hρ_ub⟩ := abs_le.mp hρ
  have hu_e18 : u < Real.exp (-18) := hu_lt.trans_le hy₀_le
  have hu1 : u < 1 := hu_e18.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  have hlog_gt : 36 < Real.log (1 / u ^ 2) := by
    rw [one_div, Real.log_inv, Real.log_pow]
    have hlu : Real.log u < -18 := (Real.log_lt_iff_lt_exp hu0).mpr hu_e18
    norm_num; linarith
  have hc_ge5 : 5 ≤ c := by
    have hsq : (6 : ℝ) ≤ Real.sqrt (Real.log (1 / u ^ 2) + 1) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    dsimp only [c]; linarith
  have hc_pos : 0 < c := by linarith
  have hc_le_qu : c ≤ (gaussianReal 0 1).quantile (1 - u) := hsand u ⟨hu0, hu_lt⟩
  have hq_mono : ∀ {x : ℝ}, 0 < x → x ≤ u → c ≤ (gaussianReal 0 1).quantile (1 - x) := by
    intro x hx0 hxu
    have hx1 : x < 1 := hxu.trans_lt hu1
    exact hc_le_qu.trans (Measure.monotoneOn_quantile (gaussianReal 0 1)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
  have htail_bound : ∀ {r : ℝ}, |r| ≤ ρ_max →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 r)).real
          {z : EuclideanSpace ℝ (Fin 2) | c < z 0 ∧ c < z 1} ≤
        (2 * π * Real.sqrt (1 - ρ_max))⁻¹ * (2 : ℝ) ^ ((3 : ℝ) / 2) *
          Real.exp (-c ^ 2 / (1 + ρ_max)) := by
    intro r hr
    obtain ⟨hr_lb, hr_ub⟩ := abs_le.mp hr
    have hr1 : -1 < r := by linarith
    have hr2 : r < 1 := by linarith
    calc (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 r)).real
            {z : EuclideanSpace ℝ (Fin 2) | c < z 0 ∧ c < z 1}
        ≤ bivariateNormalTailAsymp r c :=
          measureReal_multivariateGaussian_bivariate_Ioi_le hr1 hr2 hc_pos
      _ = (2 * π * Real.sqrt (1 - r) * c ^ 2)⁻¹ * Real.exp (-c ^ 2 / (1 + r)) *
            (1 + r) ^ ((3 : ℝ) / 2) := bivariateNormalTailAsymp_def r c
      _ ≤ (2 * π * Real.sqrt (1 - ρ_max))⁻¹ * (2 : ℝ) ^ ((3 : ℝ) / 2) *
            Real.exp (-c ^ 2 / (1 + ρ_max)) := by
          have h1r : 0 < 1 - ρ_max := by linarith
          have hden : 2 * π * Real.sqrt (1 - ρ_max) ≤ 2 * π * Real.sqrt (1 - r) * c ^ 2 := by
            have hc2 : 1 ≤ c ^ 2 := by nlinarith
            calc 2 * π * Real.sqrt (1 - ρ_max)
                ≤ 2 * π * Real.sqrt (1 - r) :=
                  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity)
              _ ≤ 2 * π * Real.sqrt (1 - r) * c ^ 2 :=
                  le_mul_of_one_le_right (by positivity) hc2
          have hinv := inv_anti₀ (by positivity) hden
          have hrpow : (1 + r) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
          have hexp : Real.exp (-c ^ 2 / (1 + r)) ≤ Real.exp (-c ^ 2 / (1 + ρ_max)) := by
            rw [Real.exp_le_exp, neg_div, neg_div]
            have hdiv : c ^ 2 / (1 + ρ_max) ≤ c ^ 2 / (1 + r) :=
              div_le_div_of_nonneg_left (sq_nonneg c) (by linarith) (by linarith)
            linarith
          have hinv_nn : 0 ≤ (2 * π * Real.sqrt (1 - ρ_max))⁻¹ := inv_nonneg.mpr (by positivity)
          calc (2 * π * Real.sqrt (1 - r) * c ^ 2)⁻¹ * Real.exp (-c ^ 2 / (1 + r)) *
                (1 + r) ^ ((3 : ℝ) / 2)
              ≤ (2 * π * Real.sqrt (1 - ρ_max))⁻¹ * Real.exp (-c ^ 2 / (1 + ρ_max)) *
                  (2 : ℝ) ^ ((3 : ℝ) / 2) :=
                mul_le_mul (mul_le_mul hinv hexp (Real.exp_pos _).le hinv_nn)
                  hrpow (Real.rpow_nonneg (by linarith) _)
                  (mul_nonneg hinv_nn (Real.exp_pos _).le)
            _ = (2 * π * Real.sqrt (1 - ρ_max))⁻¹ * (2 : ℝ) ^ ((3 : ℝ) / 2) *
                  Real.exp (-c ^ 2 / (1 + ρ_max)) := by ring
  refine ⟨?_, ?_⟩
  · rcases ha.1.eq_or_lt with ha0 | ha_pos
    · have : (⟨a, ha⟩ : unitInterval) = 0 := Subtype.ext ha0.symm
      rw [Copula.cdf_of_mem_Icc _ ha hb, this, Copula.zero_left]; positivity
    · rcases hb.1.eq_or_lt with hb0 | hb_pos
      · have : (⟨b, hb⟩ : unitInterval) = 0 := Subtype.ext hb0.symm
        rw [Copula.cdf_of_mem_Icc _ ha hb, this, Copula.zero_right]; positivity
      · rw [normalCopula_cdf_apply hρ_mem ⟨ha_pos, hau.trans_lt hu1⟩ ⟨hb_pos, hbu.trans_lt hu1⟩]
        have hsub : {z : EuclideanSpace ℝ (Fin 2) |
            (gaussianReal 0 1).quantile (1 - a) < z.ofLp 0 ∧
            (gaussianReal 0 1).quantile (1 - b) < z.ofLp 1} ⊆
            {z : EuclideanSpace ℝ (Fin 2) | c < z.ofLp 0 ∧ c < z.ofLp 1} :=
          fun _ h ↦ ⟨(hq_mono ha_pos hau).trans_lt h.1, (hq_mono hb_pos hbu).trans_lt h.2⟩
        exact (measureReal_mono hsub).trans (htail_bound hρ)
  · have h1b : 1 - b ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩
    rcases ha'.1.eq_or_lt with ha'0 | ha'_pos
    · have : (⟨a', ha'⟩ : unitInterval) = 0 := Subtype.ext ha'0.symm
      rw [Copula.cdf_of_mem_Icc _ ha' h1b, this, Copula.zero_left, ← ha'0, sub_zero]; positivity
    · rcases hb.1.eq_or_lt with hb0 | hb_pos
      · have : (⟨1 - b, h1b⟩ : unitInterval) = 1 := by ext; simp [← hb0]
        rw [Copula.cdf_of_mem_Icc _ ha' h1b, this, Copula.one_right, sub_self]; positivity
      · rw [normalCopula_sub_cdf_one_sub hρ_mem ⟨ha'_pos, ha'u.trans_lt hu1⟩
          ⟨hb_pos, hbu.trans_lt hu1⟩]
        have hsub : {z : EuclideanSpace ℝ (Fin 2) |
            (gaussianReal 0 1).quantile (1 - a') < z.ofLp 0 ∧
            (gaussianReal 0 1).quantile (1 - b) < z.ofLp 1} ⊆
            {z : EuclideanSpace ℝ (Fin 2) | c < z.ofLp 0 ∧ c < z.ofLp 1} :=
          fun _ h ↦ ⟨(hq_mono ha'_pos ha'u).trans_lt h.1, (hq_mono hb_pos hbu).trans_lt h.2⟩
        exact (measureReal_mono hsub).trans (htail_bound (by rwa [abs_neg]))

private theorem exp_neg_sq_sqrt_log_le_rpow {κ α : ℝ} (hκ : 0 < κ) (hα : 0 < α) :
    ∃ z₀ > 0, ∀ z ∈ Ioo (0 : ℝ) z₀,
      Real.exp (-(Real.sqrt (Real.log (1 / z ^ 2) + 1) - 1) ^ 2 / κ) ≤
        z ^ (2 / κ - α) := by
  set M := max 8 (32 / (κ ^ 2 * α ^ 2) + 2)
  refine ⟨Real.exp (-M / 2), Real.exp_pos _, fun z hz ↦ ?_⟩
  have hz0 : 0 < z := hz.1
  have hlogz : Real.log z < -M / 2 := (Real.log_lt_iff_lt_exp hz0).mpr hz.2
  set L := Real.log (1 / z ^ 2)
  have hL_eq : L = -2 * Real.log z := by
    dsimp only [L]; rw [one_div, Real.log_inv, Real.log_pow]; norm_num
  have hLM : M < L := by linarith
  have hL8 : 8 < L := (le_max_left _ _).trans_lt hLM
  have hsqrt_le : 2 * Real.sqrt (L + 1) / κ ≤ (α / 2) * L := by
    have hsq_le : (2 * Real.sqrt (L + 1) / κ) ^ 2 ≤ ((α / 2) * L) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]; norm_num
      rw [div_le_iff₀ (sq_pos_of_pos hκ)]
      have hM2 : 32 / (κ ^ 2 * α ^ 2) + 2 ≤ L := (le_max_right _ _).trans hLM.le
      have hM2' : 32 / (κ ^ 2 * α ^ 2) ≤ L - 2 := by linarith
      rw [div_le_iff₀ (by positivity)] at hM2'
      have hL_quad : 4 * (L + 1) ≤ (L - 2) * L := by nlinarith
      nlinarith [sq_pos_of_pos hκ, sq_pos_of_pos hα]
    have h1 : 0 ≤ 2 * Real.sqrt (L + 1) / κ :=
      div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hκ.le
    have h2 : 0 ≤ (α / 2) * L := mul_nonneg (half_pos hα).le (by linarith)
    nlinarith
  have hsq_ge : L - 2 * Real.sqrt (L + 1) ≤ (Real.sqrt (L + 1) - 1) ^ 2 := by
    have h1 : Real.sqrt (L + 1) ^ 2 = L + 1 := Real.sq_sqrt (by linarith)
    nlinarith
  have hexp_le : -(Real.sqrt (L + 1) - 1) ^ 2 / κ ≤ (2 / κ - α) * Real.log z := by
    have hdiv : -(Real.sqrt (L + 1) - 1) ^ 2 / κ ≤ -L / κ + 2 * Real.sqrt (L + 1) / κ := by
      calc -(Real.sqrt (L + 1) - 1) ^ 2 / κ
          ≤ (-L + 2 * Real.sqrt (L + 1)) / κ :=
            div_le_div_of_nonneg_right (by linarith) hκ.le
        _ = -L / κ + 2 * Real.sqrt (L + 1) / κ := add_div _ _ _
    have hL_part : -L / κ = (2 / κ) * Real.log z := by rw [hL_eq]; ring
    have hsqrt_le' : 2 * Real.sqrt (L + 1) / κ ≤ -α * Real.log z := by
      calc 2 * Real.sqrt (L + 1) / κ ≤ (α / 2) * L := hsqrt_le
        _ = -α * Real.log z := by rw [hL_eq]; ring
    linarith
  calc Real.exp (-(Real.sqrt (L + 1) - 1) ^ 2 / κ)
      ≤ Real.exp ((2 / κ - α) * Real.log z) := Real.exp_le_exp.mpr hexp_le
    _ = z ^ (2 / κ - α) := by rw [Real.rpow_def_of_pos hz0, mul_comm]

private theorem normalCopula_thresh_le {m : ℕ} {ω : Fin m → ℝ} (hω : IsCctWeights ω)
    {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (i j : Fin m) :
    (ω i / π) * ((m : ℝ) / t) ≤ (m : ℝ) / (δ * t) ∧
      (ω j / π) * ((m : ℝ) / (δ * t)) ≤ (m : ℝ) / (δ * t) ∧
      (ω i / π) * ((m : ℝ) / ((1 + δ) * t)) ≤ (m : ℝ) / (δ * t) := by
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hwi : ω i / π ≤ 1 := div_le_one_of_le₀ ((hω.le_one i).trans hpi1) pi_pos.le
  have hwj : ω j / π ≤ 1 := div_le_one_of_le₀ ((hω.le_one j).trans hpi1) pi_pos.le
  refine ⟨(mul_le_mul hwi (div_le_div_of_nonneg_left (Nat.cast_nonneg m) (mul_pos hδ ht)
      (by nlinarith)) (by positivity) zero_le_one).trans_eq (one_mul _),
    mul_le_of_le_one_left (by positivity) hwj,
    (mul_le_mul hwi (div_le_div_of_nonneg_left (Nat.cast_nonneg m) (mul_pos hδ ht)
      (by nlinarith)) (by positivity) zero_le_one).trans_eq (one_mul _)⟩

private theorem normalCopula_tail_setup {ρ_max α : ℝ} (hρmax0 : 0 ≤ ρ_max) (hα : 0 < α) :
    ∃ y₀ > 0, ∃ z₀ > 0,
      y₀ ≤ z₀ ∧ y₀ ≤ Real.exp (-18) ∧
      (∀ y ∈ Ioo (0 : ℝ) y₀,
        Real.sqrt (Real.log (1 / y ^ 2) + 1) - 1 ≤ (gaussianReal 0 1).quantile (1 - y)) ∧
      (∀ u ∈ Ioo (0 : ℝ) y₀,
        Real.exp (-(Real.sqrt (Real.log (1 / u ^ 2) + 1) - 1) ^ 2 / (1 + ρ_max)) ≤
          u ^ (2 / (1 + ρ_max) - α)) := by
  have h1ρ : 0 < 1 + ρ_max := by linarith
  obtain ⟨y₁, hy₁, hsand⟩ := lemma2_ii_lower_exists
  obtain ⟨z₀, hz₀, hexp_rpow⟩ := exp_neg_sq_sqrt_log_le_rpow h1ρ hα
  refine ⟨min (min y₁ z₀) (Real.exp (-18)), lt_min (lt_min hy₁ hz₀) (Real.exp_pos _),
    z₀, hz₀, (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _, ?_, ?_⟩
  · exact fun y hy ↦ hsand y ⟨hy.1, hy.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  · exact fun u hu ↦
      hexp_rpow u ⟨hu.1, hu.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩

/-- **Normal copula satisfies (D1)** (`ArkivCCT.tex:584–614`) whenever `|ρ_{ij}| ≤ ρ_max < 1`. -/
theorem normalCopula_satisfiesCondD1 {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ω : Fin m → ℝ} {p : Fin m → Ω → ℝ}
    {ρ_max : ℝ} (hρmax0 : 0 ≤ ρ_max) (hρmax1 : ρ_max < 1)
    {ρ : Fin m → Fin m → ℝ} (hρ : ∀ ⦃i j : Fin m⦄, i ≠ j → |ρ i j| ≤ ρ_max)
    (hω : IsCctWeights ω)
    (hC : HasPairwiseCopulas P p (fun i j ↦
      if hij : i ≠ j then normalCopula (ρ i j)
        ⟨by linarith [(abs_le.mp (hρ hij)).1], by linarith [(abs_le.mp (hρ hij)).2]⟩
      else productCopula)) :
    SatisfiesCondD1 P ω p := by
  by_cases hm0 : m = 0
  · rw [satisfiesCondD1_def]
    refine ⟨fun t ↦ t ^ (-(1 / 2 : ℝ)),
      by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact Real.rpow_pos_of_pos ht _,
      tendsto_rpow_neg_atTop (by norm_num), tendsto_rpow_mul_self_atTop (by norm_num),
      fun i _ _ ↦ False.elim (Nat.not_lt_zero i.1 (hm0 ▸ i.2))⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have h1ρ : 0 < 1 + ρ_max := by linarith
  have h2ρ_gt1 : 1 < 2 / (1 + ρ_max) := by rw [one_lt_div h1ρ]; linarith
  set ε : ℝ := (2 / (1 + ρ_max) - 1) / 3
  have hε0 : 0 < ε := by dsimp only [ε]; linarith
  have hε_third : ε ≤ 1 / 3 := by
    have h2ρ_le : 2 / (1 + ρ_max) ≤ 2 := (div_le_iff₀ h1ρ).mpr (by nlinarith [hρmax0])
    calc ε = (2 / (1 + ρ_max) - 1) / 3 := rfl
      _ ≤ (2 - 1) / 3 := div_le_div_of_nonneg_right (by linarith [h2ρ_le]) (by norm_num)
      _ = 1 / 3 := by norm_num
  let δ : ℝ → ℝ := fun t ↦ t ^ (-ε)
  let u : ℝ → ℝ := fun t ↦ (m : ℝ) / (δ t * t)
  have hδt_lim : Tendsto (fun t : ℝ ↦ δ t * t) atTop atTop :=
    tendsto_rpow_mul_self_atTop (by linarith : 0 < -ε + 1)
  have hu_lim : Tendsto u atTop (𝓝 0) := tendsto_const_nhds.div_atTop hδt_lim
  obtain ⟨y₀, hy₀, _, _, _, hy₀_exp, hsand, hexp_rpow⟩ := normalCopula_tail_setup hρmax0 hε0
  let K : ℝ := (2 * π * Real.sqrt (1 - ρ_max))⁻¹ * (2 : ℝ) ^ ((3 : ℝ) / 2)
  let B : ℝ → ℝ := fun t ↦ K * Real.exp (-(Real.sqrt (Real.log (1 / (u t) ^ 2) + 1) - 1) ^ 2 /
    (1 + ρ_max))
  have hB_o : B =o[atTop] (fun t : ℝ ↦ 1 / t) := by
    have hexp_lt : -(1 - ε) * (2 / (1 + ρ_max) - ε) < -(1 : ℝ) := by
      have : 2 / (1 + ρ_max) - ε = 1 + 2 * ε := by dsimp only [ε]; ring
      nlinarith
    have hbig : B =O[atTop] (fun t : ℝ ↦ t ^ (-(1 - ε) * (2 / (1 + ρ_max) - ε))) := by
      rw [Asymptotics.isBigO_iff]; refine ⟨K * (m : ℝ) ^ (2 / (1 + ρ_max) - ε), ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ), hu_lim.eventually (Iio_mem_nhds hy₀)] with
        t ht hu_lt
      have hut_pos : 0 < u t := by dsimp only [u, δ]; positivity
      have hden : δ t * t = t ^ (1 - ε) := by dsimp only [δ]; rw [rpow_mul_self_eq ht]; ring_nf
      have hu_eq : u t = (m : ℝ) * t ^ (-(1 - ε)) := by
        dsimp only [u]; rw [hden, div_eq_mul_inv, ← Real.rpow_neg ht.le]
      rw [Real.norm_of_nonneg (by dsimp only [B]; positivity),
        Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
      calc B t ≤ K * (u t) ^ (2 / (1 + ρ_max) - ε) :=
            mul_le_mul_of_nonneg_left (hexp_rpow (u t) ⟨hut_pos, hu_lt⟩)
              (by dsimp only [K]; positivity)
        _ = K * (m : ℝ) ^ (2 / (1 + ρ_max) - ε) * t ^ (-(1 - ε) * (2 / (1 + ρ_max) - ε)) := by
            rw [hu_eq, Real.mul_rpow hm_pos.le (Real.rpow_nonneg ht.le _),
              ← Real.rpow_mul ht.le]; ring
    exact hbig.trans_isLittleO
      ((isLittleO_rpow_one_div hexp_lt).congr (fun _ ↦ rfl) (fun _ ↦ by rw [Real.rpow_one]))
  refine satisfiesCondD1_of_explicit_bound hω hC
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact Real.rpow_pos_of_pos ht _)
    (tendsto_rpow_neg_atTop (by linarith)) hδt_lim hB_o ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hu_lim.eventually (Iio_mem_nhds hy₀)] with
    t ht1 hu_lt i j hij ha hb ha'
  have ht : 0 < t := zero_lt_one.trans ht1
  have hδ : 0 < δ t := Real.rpow_pos_of_pos ht _
  have hδ1 : δ t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)
  obtain ⟨hau, hbu, ha'u⟩ := normalCopula_thresh_le hω ht hδ hδ1 i j
  obtain ⟨hb1, hb2⟩ := normalCopula_bivariate_bound hρmax0 hρmax1 (hρ hij)
    hy₀_exp hsand (by dsimp only [u]; positivity) hu_lt ha hb ha' hau hbu ha'u
  rw [dite_eq_left hij, ← Copula.cdf_of_mem_Icc _ ha hb,
    ← Copula.cdf_of_mem_Icc _ ha' ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩]
  exact ⟨hb1, hb2⟩

/-- **Normal copula satisfies (D2)** (`ArkivCCT.tex:615–620`) for general weights when
`|ρ_{ij}| ≤ ρ_max < 1`, `0 < γ < (1 - ρ_max) / (2 + ρ_max)`, and `m(t) = O(t^{γ/2})`. -/
theorem normalCopula_satisfiesCondD2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ : ℝ} {m : ℝ → ℕ}
    {ω : ∀ t, Fin (m t) → ℝ} {p : ∀ t, Fin (m t) → Ω → ℝ}
    {ρ_max : ℝ} (hρmax0 : 0 ≤ ρ_max) (hρmax1 : ρ_max < 1)
    {ρ : ∀ t, Fin (m t) → Fin (m t) → ℝ}
    (hρ_mem : ∀ t ⦃i j : Fin (m t)⦄, i ≠ j → ρ t i j ∈ Ioo (-1 : ℝ) 1)
    (hρ : ∀ᶠ t in atTop, ∀ ⦃i j : Fin (m t)⦄, i ≠ j → |ρ t i j| ≤ ρ_max)
    (hγ0 : 0 < γ) (hγ_ub : γ < (1 - ρ_max) / (2 + ρ_max))
    (hm_pos : ∀ᶠ t in atTop, 0 < m t)
    (hm : (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)))
    (hω : ∀ᶠ t in atTop, IsCctWeights (ω t))
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t) (fun i j ↦
      if hij : i ≠ j then normalCopula (ρ t i j) (hρ_mem t hij) else productCopula)) :
    SatisfiesCondD2 P γ m ω p := by
  have h1ρ : 0 < 1 + ρ_max := by linarith
  have h2ρ : 0 < 2 + ρ_max := by linarith
  have hgap_pos : 0 < (1 - γ / 2) * (2 / (1 + ρ_max)) - (1 + γ) := by
    rw [lt_div_iff₀ h2ρ] at hγ_ub
    have hmul : (1 - γ / 2) * 2 - (1 + γ) * (1 + ρ_max) > 0 := by nlinarith
    rw [sub_pos, ← mul_div_assoc, lt_div_iff₀ h1ρ]; linarith [hmul]
  have hγ_half : γ < 1 / 2 := by
    have : (1 - ρ_max) / (2 + ρ_max) ≤ 1 / 2 := by rw [div_le_div_iff₀ h2ρ zero_lt_two]; linarith
    linarith
  set η : ℝ := min (((1 - γ / 2) * (2 / (1 + ρ_max)) - (1 + γ)) /
    (2 * (2 / (1 + ρ_max) + 1))) (1 / 4)
  have hη0 : 0 < η := lt_min (div_pos hgap_pos (by positivity)) (by norm_num)
  have hη_quarter : η ≤ 1 / 4 := min_le_right _ _
  have hη_bound : η ≤ ((1 - γ / 2) * (2 / (1 + ρ_max)) - (1 + γ)) /
      (2 * (2 / (1 + ρ_max) + 1)) := min_le_left _ _
  let δ : ℝ → ℝ := fun t ↦ t ^ (-η)
  let u : ℝ → ℝ := fun t ↦ (m t : ℝ) / (δ t * t)
  have hδt_lim : Tendsto (fun t : ℝ ↦ δ t * t) atTop atTop :=
    tendsto_rpow_mul_self_atTop (by linarith : 0 < -η + 1)
  have hm_t_lim : Tendsto (fun t : ℝ ↦ (m t : ℝ) / t) atTop (𝓝 0) :=
    (tendsto_div_rpow_zero hm (by linarith : γ / 2 < 1)).congr (fun _ ↦ by rw [Real.rpow_one])
  have hu_lim : Tendsto u atTop (𝓝 0) :=
    (tendsto_div_rpow_zero hm (by linarith : γ / 2 < -η + 1)).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [u, δ]; rw [rpow_mul_self_eq ht])
  obtain ⟨y₀, hy₀, _, _, _, hy₀_exp, hsand, hexp_rpow⟩ := normalCopula_tail_setup hρmax0 hη0
  let K : ℝ := (2 * π * Real.sqrt (1 - ρ_max))⁻¹ * (2 : ℝ) ^ ((3 : ℝ) / 2)
  let B : ℝ → ℝ := fun t ↦ K * Real.exp (-(Real.sqrt (Real.log (1 / (u t) ^ 2) + 1) - 1) ^ 2 /
    (1 + ρ_max))
  have hB_o : B =o[atTop] (fun t : ℝ ↦ 1 / t ^ (1 + γ)) := by
    obtain ⟨C, hC_pos, hC_bound⟩ := hm.exists_pos
    set κ := 2 / (1 + ρ_max) - η
    have hκ_pos : 0 < κ := by
      have : 1 < 2 / (1 + ρ_max) := by rw [one_lt_div h1ρ]; linarith
      dsimp only [κ]; linarith
    have hexp_lt : (γ / 2 - (1 - η)) * κ < -(1 + γ) := by
      have hb1 : 2 * (2 / (1 + ρ_max) + 1) * η ≤
          (1 - γ / 2) * (2 / (1 + ρ_max)) - (1 + γ) := by
        rw [le_div_iff₀ (by positivity)] at hη_bound; linarith
      dsimp only [κ]; nlinarith [sq_nonneg η]
    have hbig : B =O[atTop] (fun t : ℝ ↦ t ^ ((γ / 2 - (1 - η)) * κ)) := by
      rw [Asymptotics.isBigO_iff]; refine ⟨K * C ^ κ, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ), hm_pos, hC_bound.bound,
        hu_lim.eventually (Iio_mem_nhds hy₀)] with t ht hmt_pos hmt hu_lt
      have hut_pos : 0 < u t := by
        have : (0 : ℝ) < m t := Nat.cast_pos.mpr hmt_pos; dsimp only [u, δ]; positivity
      have hden : δ t * t = t ^ (1 - η) := by dsimp only [δ]; rw [rpow_mul_self_eq ht]; ring_nf
      have hmt' : (m t : ℝ) ≤ C * t ^ (γ / 2) := by
        rwa [Real.norm_of_nonneg (Nat.cast_nonneg _),
          Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)] at hmt
      have hu_le : u t ≤ C * t ^ (γ / 2 - (1 - η)) := by
        dsimp only [u]; rw [hden, Real.rpow_sub ht (γ / 2) (1 - η), ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hmt' (Real.rpow_nonneg ht.le _)
      have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
      rw [Real.norm_of_nonneg (by dsimp only [B]; positivity),
        Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), Real.rpow_mul ht.le]
      calc B t ≤ K * (u t) ^ κ := mul_le_mul_of_nonneg_left (hexp_rpow (u t) ⟨hut_pos, hu_lt⟩) hK_nn
        _ ≤ K * (C * t ^ (γ / 2 - (1 - η))) ^ κ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hut_pos.le hu_le hκ_pos.le) hK_nn
        _ = K * C ^ κ * (t ^ (γ / 2 - (1 - η))) ^ κ := by
            rw [Real.mul_rpow hC_pos.le (Real.rpow_nonneg ht.le _)]; ring
    exact hbig.trans_isLittleO (isLittleO_rpow_one_div hexp_lt)
  refine satisfiesCondD2_of_explicit_bound hω hC
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact Real.rpow_pos_of_pos ht _)
    (tendsto_rpow_neg_atTop (by linarith)) hδt_lim hm_t_lim hu_lim
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; dsimp only [B]; positivity) hB_o ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hm_pos, hω, hρ,
    hu_lim.eventually (Iio_mem_nhds hy₀)] with t ht1 hmt_pos hωt hρt hu_lt i j hij ha hb ha'
  have ht : 0 < t := zero_lt_one.trans ht1
  have hδ : 0 < δ t := Real.rpow_pos_of_pos ht _
  have hδ1 : δ t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)
  obtain ⟨hau, hbu, ha'u⟩ := normalCopula_thresh_le hωt ht hδ hδ1 i j
  obtain ⟨hb1, hb2⟩ := normalCopula_bivariate_bound hρmax0 hρmax1 (hρt hij)
    hy₀_exp hsand (by dsimp only [u]; positivity) hu_lt ha hb ha' hau hbu ha'u
  rw [dite_eq_left hij, ← Copula.cdf_of_mem_Icc _ ha hb,
    ← Copula.cdf_of_mem_Icc _ ha' ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩]
  exact ⟨hb1, hb2⟩

/-- **Normal copula satisfies (D2)** under equal weights `ω_i = 1 / m` for `|ρ_{ij}| ≤ ρ_max < 1`,
`0 < γ < (1 - ρ_max) / (1 + ρ_max)`, and `m(t) = O(t^{γ/2})`. -/
theorem normalCopula_uniformWeights_satisfiesCondD2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ : ℝ} {m : ℝ → ℕ} {p : ∀ t, Fin (m t) → Ω → ℝ}
    {ρ_max : ℝ} (hρmax0 : 0 ≤ ρ_max) (hρmax1 : ρ_max < 1)
    {ρ : ∀ t, Fin (m t) → Fin (m t) → ℝ}
    (hρ_mem : ∀ t ⦃i j : Fin (m t)⦄, i ≠ j → ρ t i j ∈ Ioo (-1 : ℝ) 1)
    (hρ : ∀ᶠ t in atTop, ∀ ⦃i j : Fin (m t)⦄, i ≠ j → |ρ t i j| ≤ ρ_max)
    (hγ0 : 0 < γ) (hγ_ub : γ < (1 - ρ_max) / (1 + ρ_max))
    (hm_pos : ∀ᶠ t in atTop, 0 < m t)
    (hm : (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)))
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t) (fun i j ↦
      if hij : i ≠ j then normalCopula (ρ t i j) (hρ_mem t hij) else productCopula)) :
    SatisfiesCondD2 P γ m (fun t ↦ uniformCctWeights (m t)) p := by
  have h1ρ : 0 < 1 + ρ_max := by linarith
  have hgap_pos : 0 < 2 / (1 + ρ_max) - (1 + γ) := by
    rw [lt_div_iff₀ h1ρ] at hγ_ub; rw [sub_pos, lt_div_iff₀ h1ρ]; linarith
  have hγ1 : γ < 1 := by
    have : (1 - ρ_max) / (1 + ρ_max) ≤ 1 := (div_le_iff₀ h1ρ).mpr (by linarith)
    linarith
  set η : ℝ := min ((2 / (1 + ρ_max) - (1 + γ)) / (2 * (2 / (1 + ρ_max) + 1))) (1 / 4)
  have hη0 : 0 < η := lt_min (div_pos hgap_pos (by positivity)) (by norm_num)
  have hη_quarter : η ≤ 1 / 4 := min_le_right _ _
  have hη_bound : η ≤ (2 / (1 + ρ_max) - (1 + γ)) / (2 * (2 / (1 + ρ_max) + 1)) :=
    min_le_left _ _
  let δ : ℝ → ℝ := fun t ↦ t ^ (-η)
  let u : ℝ → ℝ := fun t ↦ 1 / (δ t * t)
  have hδt_lim : Tendsto (fun t : ℝ ↦ δ t * t) atTop atTop :=
    tendsto_rpow_mul_self_atTop (by linarith : 0 < -η + 1)
  have hu_lim : Tendsto u atTop (𝓝 0) := tendsto_const_nhds.div_atTop hδt_lim
  have hm_t_lim : Tendsto (fun t : ℝ ↦ (m t : ℝ) / t) atTop (𝓝 0) :=
    (tendsto_div_rpow_zero hm (by linarith : γ / 2 < 1)).congr (fun _ ↦ by rw [Real.rpow_one])
  have hm_δt_lim : Tendsto (fun t : ℝ ↦ (m t : ℝ) / (δ t * t)) atTop (𝓝 0) :=
    (tendsto_div_rpow_zero hm (by linarith : γ / 2 < -η + 1)).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [δ]; rw [rpow_mul_self_eq ht])
  obtain ⟨y₀, hy₀, _, _, _, hy₀_exp, hsand, hexp_rpow⟩ := normalCopula_tail_setup hρmax0 hη0
  let K : ℝ := (2 * π * Real.sqrt (1 - ρ_max))⁻¹ * (2 : ℝ) ^ ((3 : ℝ) / 2)
  let B : ℝ → ℝ := fun t ↦ K * Real.exp (-(Real.sqrt (Real.log (1 / (u t) ^ 2) + 1) - 1) ^ 2 /
    (1 + ρ_max))
  have hB_o : B =o[atTop] (fun t : ℝ ↦ 1 / t ^ (1 + γ)) := by
    set κ := 2 / (1 + ρ_max) - η
    have hκ_pos : 0 < κ := by
      have : 1 < 2 / (1 + ρ_max) := by rw [one_lt_div h1ρ]; linarith
      dsimp only [κ]; linarith
    have hexp_lt : -(1 - η) * κ < -(1 + γ) := by
      have hb1 : 2 * (2 / (1 + ρ_max) + 1) * η ≤ 2 / (1 + ρ_max) - (1 + γ) := by
        rw [le_div_iff₀ (by positivity)] at hη_bound; linarith
      dsimp only [κ]; nlinarith [sq_nonneg η]
    have hbig : B =O[atTop] (fun t : ℝ ↦ t ^ (-(1 - η) * κ)) := by
      rw [Asymptotics.isBigO_iff]; refine ⟨K, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ), hu_lim.eventually (Iio_mem_nhds hy₀)] with
        t ht hu_lt
      have hut_pos : 0 < u t := by dsimp only [u, δ]; positivity
      have hden : δ t * t = t ^ (1 - η) := by dsimp only [δ]; rw [rpow_mul_self_eq ht]; ring_nf
      have hu_eq : u t = t ^ (-(1 - η)) := by
        dsimp only [u]; rw [hden, one_div, ← Real.rpow_neg ht.le]
      rw [Real.norm_of_nonneg (by dsimp only [B]; positivity),
        Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
      calc B t ≤ K * (u t) ^ κ :=
            mul_le_mul_of_nonneg_left (hexp_rpow (u t) ⟨hut_pos, hu_lt⟩)
              (by dsimp only [K]; positivity)
        _ = K * t ^ (-(1 - η) * κ) := by rw [hu_eq, ← Real.rpow_mul ht.le]
    exact hbig.trans_isLittleO (isLittleO_rpow_one_div hexp_lt)
  have hω : ∀ᶠ t in atTop, IsCctWeights (uniformCctWeights (m t)) := by
    filter_upwards [hm_pos] with t hmt
    have : NeZero (m t) := ⟨hmt.ne'⟩
    exact (isPosCctWeights_uniformCctWeights (m t)).isCctWeights
  refine satisfiesCondD2_of_explicit_bound hω hC
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact Real.rpow_pos_of_pos ht _)
    (tendsto_rpow_neg_atTop (by linarith)) hδt_lim hm_t_lim hm_δt_lim
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; dsimp only [B]; positivity) hB_o ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hm_pos, hω, hρ,
    hu_lim.eventually (Iio_mem_nhds hy₀)] with t ht1 hmt_pos hωt hρt hu_lt i j hij ha hb ha'
  have ht : 0 < t := zero_lt_one.trans ht1
  have hδ : 0 < δ t := Real.rpow_pos_of_pos ht _
  have hδ1 : δ t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)
  have hm_ne : ((m t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmt_pos.ne'
  have hau : (uniformCctWeights (m t) i / π) * ((m t : ℝ) / t) ≤ u t := by
    dsimp only [u]; simp only [uniformCctWeights_apply]
    field_simp [hm_ne, pi_ne_zero, hδ.ne', ht.ne']; nlinarith [Real.pi_gt_three]
  have hbu : (uniformCctWeights (m t) j / π) * ((m t : ℝ) / (δ t * t)) ≤ u t := by
    dsimp only [u]; simp only [uniformCctWeights_apply]
    field_simp [hm_ne, pi_ne_zero, hδ.ne', ht.ne']; nlinarith [Real.pi_gt_three]
  have ha'u : (uniformCctWeights (m t) i / π) * ((m t : ℝ) / ((1 + δ t) * t)) ≤ u t := by
    dsimp only [u]; simp only [uniformCctWeights_apply]
    field_simp [hm_ne, pi_ne_zero, hδ.ne', ht.ne', (show 1 + δ t ≠ 0 by linarith)]
    nlinarith [Real.pi_gt_three]
  obtain ⟨hb1, hb2⟩ := normalCopula_bivariate_bound hρmax0 hρmax1 (hρt hij)
    hy₀_exp hsand (by dsimp only [u]; positivity) hu_lt ha hb ha' hau hbu ha'u
  rw [dite_eq_left hij, ← Copula.cdf_of_mem_Icc _ ha hb,
    ← Copula.cdf_of_mem_Icc _ ha' ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩]
  exact ⟨hb1, hb2⟩

end Papers.arxiv_2107_06040
