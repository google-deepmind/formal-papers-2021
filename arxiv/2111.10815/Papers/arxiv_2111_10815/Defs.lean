module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Baccelli, B. Liu, L. Decreusefond, R.
   Song, "A User Centric Blockage Model for Wireless Networks", arXiv:2111.10815 (v2),
   https://arxiv.org/abs/2111.10815. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions and Geometry of the Radial Cascade Blockage Model

Defines the equal-area concentric circle radii, annular sector boxes, binary cascade obstacle tree,
Rayleigh-fading and compound-Poisson box Laplace transforms, functional recursion operators,
finite-stage backward recurrences, and SIR coverage functional from Sections II–III of
Baccelli–Liu–Decreusefond–Song (`arXiv:2111.10815v2`).

## Main declarations

- `Papers.arxiv_2111_10815.cascadeRadius`, `Papers.arxiv_2111_10815.cascadeRadius_sq_succ`,
  `Papers.arxiv_2111_10815.boxArea`, `Papers.arxiv_2111_10815.annularSector`,
  `Papers.arxiv_2111_10815.cascadeBox`, `Papers.arxiv_2111_10815.volume_cascadeBox`:
  equal-area concentric circle schedule `R_n = R √(2^n - 1)` and 2D Lebesgue box area `π R^2 / 2`.
- `Papers.arxiv_2111_10815.CascadeNode`, `Papers.arxiv_2111_10815.ancestorArc`,
  `Papers.arxiv_2111_10815.pathBlockageCount`: binary tree of radial blockage arcs.
- `Papers.arxiv_2111_10815.rayleighLaplace`, `Papers.arxiv_2111_10815.boxLaplace`,
  `Papers.arxiv_2111_10815.cascadeStepOp`, `Papers.arxiv_2111_10815.cascadeIter`,
  `Papers.arxiv_2111_10815.cascadeLimit`, `Papers.arxiv_2111_10815.finiteCascadeLaplace`,
  `Papers.arxiv_2111_10815.omnidirectionalTotalLaplace`,
  `Papers.arxiv_2111_10815.rayleighCoverage`: Laplace transform kernels, cascade functional
  equation operators, iterative schemes, and omnidirectional SIR coverage probability.

## Source correspondence

- `cas_model_final_V6.tex`:
  - Section II.A, Eq. (1) (lines 252–257): `cascadeRadius`, `cascadeRadius_zero`,
    `cascadeRadius_one`, `cascadeRadius_sq_succ`, `cascadeRadius_strictMono`, `CascadeNode`,
    `ancestorArc`, `pathBlockageCount`.
  - Section II.B (lines 312–313): `boxArea`, `annularSector`, `cascadeBox`,
    `volume_cascadeBox`.
  - Section III.A, Eqs. (3)–(8), `\label{Lap}`, `\label{Lapbis}` (lines 343–436):
    `rayleighLaplace`, `boxLaplace`, `cascadeStepOp`, `cascadeIter`, `cascadeLimit`,
    `finiteCascadeLaplace`, `omnidirectionalTotalLaplace`, `rayleighCoverage`.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2111_10815

/-! ### Concentric Equal-Area Circle Radii and Annular Boxes -/

/-- Radius `R_n = R √(2^n - 1)` of the `n`-th concentric circle in the equal-area radial
cascade blockage model (`R_0 = 0`, `R_1 = R`). -/
def cascadeRadius (R : ℝ) (n : ℕ) : ℝ :=
  R * Real.sqrt ((2 : ℝ) ^ n - 1)

theorem cascadeRadius_def (R : ℝ) (n : ℕ) :
    cascadeRadius R n = R * Real.sqrt ((2 : ℝ) ^ n - 1) := by
  rfl

@[simp]
theorem cascadeRadius_zero (R : ℝ) : cascadeRadius R 0 = 0 := by
  simp [cascadeRadius_def]

@[simp]
theorem cascadeRadius_one (R : ℝ) : cascadeRadius R 1 = R := by
  norm_num [cascadeRadius_def]

theorem cascadeRadius_nonneg {R : ℝ} (hR : 0 ≤ R) (n : ℕ) : 0 ≤ cascadeRadius R n :=
  mul_nonneg hR (Real.sqrt_nonneg _)

theorem cascadeRadius_pos {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n) :
    0 < cascadeRadius R n := by
  rw [cascadeRadius_def]
  refine mul_pos hR (Real.sqrt_pos.mpr ?_)
  have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num) hn
  linarith

theorem cascadeRadius_sq (R : ℝ) (n : ℕ) :
    (cascadeRadius R n) ^ 2 = R ^ 2 * ((2 : ℝ) ^ n - 1) := by
  have hnonneg : 0 ≤ (2 : ℝ) ^ n - 1 := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith
  rw [cascadeRadius_def, mul_pow, Real.sq_sqrt hnonneg]

/-- Equal-area radius recurrence `R_{n+1}^2 = R_n^2 + 2^n R^2` (Eq. (1)). -/
theorem cascadeRadius_sq_succ (R : ℝ) (n : ℕ) :
    (cascadeRadius R (n + 1)) ^ 2 = (cascadeRadius R n) ^ 2 + (2 : ℝ) ^ n * R ^ 2 := by
  rw [cascadeRadius_sq, cascadeRadius_sq, pow_succ]
  ring

theorem cascadeRadius_strictMono {R : ℝ} (hR : 0 < R) : StrictMono (cascadeRadius R) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [cascadeRadius_def, cascadeRadius_def]
  refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ?_ ?_) hR
  · have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith
  · have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [pow_succ]
    linarith

/-- Constant area `V = π R^2 / 2` of every stage-`n` annular box in the basic cascade model. -/
def boxArea (R : ℝ) : ℝ :=
  Real.pi * R ^ 2 / 2

theorem boxArea_def (R : ℝ) : boxArea R = Real.pi * R ^ 2 / 2 := by
  rfl

theorem boxArea_nonneg (R : ℝ) : 0 ≤ boxArea R := by
  rw [boxArea_def]
  positivity

theorem boxArea_pos {R : ℝ} (hR : 0 < R) : 0 < boxArea R := by
  rw [boxArea_def]
  positivity

/-- Open-closed annular sector `{(r cos θ, r sin θ) | r ∈ (r₁, r₂], θ ∈ (θ₁, θ₂)}` in `ℝ × ℝ`. -/
def annularSector (r₁ r₂ θ₁ θ₂ : ℝ) : Set (ℝ × ℝ) :=
  polarCoord.symm '' (Ioc r₁ r₂ ×ˢ Ioo θ₁ θ₂)

theorem annularSector_def (r₁ r₂ θ₁ θ₂ : ℝ) :
    annularSector r₁ r₂ θ₁ θ₂ = polarCoord.symm '' (Ioc r₁ r₂ ×ˢ Ioo θ₁ θ₂) := by
  rfl

theorem measurableSet_annularSector {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hθ₁ : -Real.pi ≤ θ₁) (hθ₂ : θ₂ ≤ Real.pi) :
    MeasurableSet (annularSector r₁ r₂ θ₁ θ₂) := by
  have hsub : Ioc r₁ r₂ ×ˢ Ioo θ₁ θ₂ ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨lt_of_le_of_lt hr₁ hr.1, lt_of_le_of_lt hθ₁ hθ.1, lt_of_lt_of_le hθ.2 hθ₂⟩
  rw [annularSector_def]
  exact measurable_image_of_fderivWithin (measurableSet_Ioc.prod measurableSet_Ioo)
    (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    (polarCoord.symm.injOn.mono hsub)

/-- Stage-`n` (`n ≥ 1`), sector-`l` (`l < 2^n`) box in the cascade partition of `ℝ × ℝ`, shifted
in angle to `(-π, π)` so `polarCoord` covers each sector without branch-cut ambiguity. -/
def cascadeBox (R : ℝ) (n l : ℕ) : Set (ℝ × ℝ) :=
  annularSector (cascadeRadius R (n - 1)) (cascadeRadius R n)
    (-Real.pi + 2 * Real.pi * (l : ℝ) / (2 : ℝ) ^ n)
    (-Real.pi + 2 * Real.pi * ((l : ℝ) + 1) / (2 : ℝ) ^ n)

theorem cascadeBox_def (R : ℝ) (n l : ℕ) :
    cascadeBox R n l =
      annularSector (cascadeRadius R (n - 1)) (cascadeRadius R n)
        (-Real.pi + 2 * Real.pi * (l : ℝ) / (2 : ℝ) ^ n)
        (-Real.pi + 2 * Real.pi * ((l : ℝ) + 1) / (2 : ℝ) ^ n) := by
  rfl

/-- Area of an annular sector `(r₁, r₂] × (θ₁, θ₂)` in `ℝ × ℝ` when `0 ≤ r₁ ≤ r₂` and
`-π ≤ θ₁, θ₂ ≤ π`. -/
theorem volume_annularSector {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂)
    (hθ₁ : -Real.pi ≤ θ₁) (hθ₂ : θ₂ ≤ Real.pi) :
    MeasureTheory.volume (annularSector r₁ r₂ θ₁ θ₂) =
      ENNReal.ofReal ((θ₂ - θ₁) * (r₂ ^ 2 - r₁ ^ 2) / 2) := by
  have hsub : Ioc r₁ r₂ ×ˢ Ioo θ₁ θ₂ ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨lt_of_le_of_lt hr₁ hr.1, lt_of_le_of_lt hθ₁ hθ.1, lt_of_lt_of_le hθ.2 hθ₂⟩
  have hmeas_dom : MeasurableSet (Ioc r₁ r₂ ×ˢ Ioo θ₁ θ₂) :=
    measurableSet_Ioc.prod measurableSet_Ioo
  rw [annularSector_def, ← lintegral_abs_det_fderiv_eq_addHaar_image volume hmeas_dom
    (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    (polarCoord.symm.injOn.mono hsub)]
  have hcongr : ∀ p ∈ Ioc r₁ r₂ ×ˢ Ioo θ₁ θ₂,
      ENNReal.ofReal |(fderivPolarCoordSymm p).det| =
        ENNReal.ofReal p.1 * (1 : ℝ≥0∞) := by
    intro p hp
    rw [det_fderivPolarCoordSymm, abs_of_pos (lt_of_le_of_lt hr₁ hp.1.1), mul_one]
  rw [setLIntegral_congr_fun hmeas_dom hcongr]
  have hvol_eq : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) := rfl
  rw [hvol_eq, ← Measure.prod_restrict]
  rw [lintegral_prod_mul (f := fun r : ℝ ↦ ENNReal.ofReal r) (g := fun _ : ℝ ↦ (1 : ℝ≥0∞))
    (by fun_prop) (by fun_prop)]
  have hr_int : ∫⁻ r in Ioc r₁ r₂, ENNReal.ofReal r = ENNReal.ofReal ((r₂ ^ 2 - r₁ ^ 2) / 2) := by
    have hint : IntegrableOn (fun r : ℝ ↦ r) (Ioc r₁ r₂) := by
      simpa [uIoc_of_le hr₁₂] using
        (intervalIntegral.intervalIntegrable_id (μ := volume) (a := r₁) (b := r₂)).1
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc r₁ r₂)] fun r : ℝ ↦ r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (lt_of_le_of_lt hr₁ hr.1).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← intervalIntegral.integral_of_le hr₁₂, integral_id]
  have hθ_int : ∫⁻ _ in Ioo θ₁ θ₂, (1 : ℝ≥0∞) = ENNReal.ofReal (θ₂ - θ₁) := by
    simp [Real.volume_Ioo]
  rw [hr_int, hθ_int, ← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr
    (pow_le_pow_left₀ hr₁ hr₁₂ 2)) (by norm_num))]
  congr 1
  ring

/-- Every stage-`n` (`n ≥ 1`), sector-`l` (`l < 2^n`) box has constant Lebesgue area
`V = π R^2 / 2` (Section II.B). -/
theorem volume_cascadeBox {R : ℝ} (hR : 0 < R) {n l : ℕ} (hn : 1 ≤ n) (hl : l < 2 ^ n) :
    MeasureTheory.volume (cascadeBox R n l) = ENNReal.ofReal (boxArea R) := by
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have hr₁ : 0 ≤ cascadeRadius R (n - 1) := cascadeRadius_nonneg hR.le _
  have hr₁₂ : cascadeRadius R (n - 1) ≤ cascadeRadius R n :=
    (cascadeRadius_strictMono hR).monotone (Nat.sub_le n 1)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hl_le : (l : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.succ_le_of_lt hl
  have hθ₁ : -Real.pi ≤ -Real.pi + 2 * Real.pi * (l : ℝ) / (2 : ℝ) ^ n := by
    have : 0 ≤ 2 * Real.pi * (l : ℝ) / (2 : ℝ) ^ n := by positivity
    linarith
  have hθ₂ : -Real.pi + 2 * Real.pi * ((l : ℝ) + 1) / (2 : ℝ) ^ n ≤ Real.pi := by
    have hdiv : 2 * Real.pi * ((l : ℝ) + 1) / (2 : ℝ) ^ n ≤ 2 * Real.pi := by
      rw [div_le_iff₀ h2n_pos]
      nlinarith [Real.pi_pos]
    linarith
  rw [cascadeBox_def, volume_annularSector hr₁ hr₁₂ hθ₁ hθ₂]
  congr 1
  have hrad : (cascadeRadius R n) ^ 2 - (cascadeRadius R (n - 1)) ^ 2 =
      (2 : ℝ) ^ (n - 1) * R ^ 2 := by
    have hsucc := cascadeRadius_sq_succ R (n - 1)
    rw [hn_eq] at hsucc
    linarith
  have hang : (-Real.pi + 2 * Real.pi * ((l : ℝ) + 1) / (2 : ℝ) ^ n) -
      (-Real.pi + 2 * Real.pi * (l : ℝ) / (2 : ℝ) ^ n) = 2 * Real.pi / (2 : ℝ) ^ n := by ring
  rw [hang, hrad, boxArea_def]
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← hn_eq, pow_succ']
  rw [hpow]
  field_simp

/-! ### Binary Cascade Tree and Ancestor Blockage Count -/

/-- Node in the infinite binary cascade tree of obstacles: stage index `m ≥ 1` (stored as
`m - 1 : ℕ`) and dyadic angular arc index `l < 2^m`. -/
abbrev CascadeNode := (m : ℕ) × Fin (2 ^ (m + 1))

/-- Ancestor angular arc index at stage `m` (`1 ≤ m ≤ n`) of a stage-`n` sector `l`. -/
def ancestorArc (m n l : ℕ) : ℕ :=
  l / 2 ^ (n - m)

theorem ancestorArc_def (m n l : ℕ) : ancestorArc m n l = l / 2 ^ (n - m) := by
  rfl

theorem ancestorArc_lt {m n l : ℕ} (hmn : m ≤ n) (hl : l < 2 ^ n) :
    ancestorArc m n l < 2 ^ m := by
  rw [ancestorArc_def, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (n - m))]
  rwa [← pow_add, Nat.add_sub_of_le hmn]

/-- Total number `N_x` of active blockages along the ray from the origin to a point inside
stage-`n` (`n ≥ 1`), sector-`l` (`l < 2^n`) box, summing over ancestor arcs at stages
`1 ≤ m ≤ n - 1` (Eq. (2) and Fig. 2). -/
def pathBlockageCount (b : CascadeNode → Bool) (n l : ℕ) (hl : l < 2 ^ n) : ℕ :=
  ∑ m ∈ Finset.Ico 1 n,
    if h : 1 ≤ m ∧ m < n then
      if b ⟨m - 1, ⟨ancestorArc m n l, by
        have h1 : m - 1 + 1 = m := Nat.sub_add_cancel h.1
        rw [h1]
        exact ancestorArc_lt h.2.le hl⟩⟩ then 1 else 0
    else 0

theorem pathBlockageCount_def (b : CascadeNode → Bool) (n l : ℕ) (hl : l < 2 ^ n) :
    pathBlockageCount b n l hl =
      ∑ m ∈ Finset.Ico 1 n,
        if h : 1 ≤ m ∧ m < n then
          if b ⟨m - 1, ⟨ancestorArc m n l, by
            have h1 : m - 1 + 1 = m := Nat.sub_add_cancel h.1
            rw [h1]
            exact ancestorArc_lt h.2.le hl⟩⟩ then 1 else 0
        else 0 := by
  rfl

@[simp]
theorem pathBlockageCount_one (b : CascadeNode → Bool) (l : ℕ) (hl : l < 2 ^ 1) :
    pathBlockageCount b 1 l hl = 0 := by
  simp [pathBlockageCount_def]

/-! ### Laplace Transform Kernels and Functional Operators -/

/-- Laplace transform `F(s) = 1 / (1 + s)` of unit-mean Rayleigh fading `Exp(1)`. -/
def rayleighLaplace (s : ℝ) : ℝ :=
  1 / (1 + s)

theorem rayleighLaplace_def (s : ℝ) : rayleighLaplace s = 1 / (1 + s) := by
  rfl

@[simp]
theorem rayleighLaplace_zero : rayleighLaplace 0 = 1 := by
  norm_num [rayleighLaplace_def]

theorem rayleighLaplace_pos {s : ℝ} (hs : 0 ≤ s) : 0 < rayleighLaplace s := by
  rw [rayleighLaplace_def]
  positivity

theorem rayleighLaplace_le_one {s : ℝ} (hs : 0 ≤ s) : rayleighLaplace s ≤ 1 := by
  rw [rayleighLaplace_def, div_le_one (by linarith)]
  linarith

theorem rayleighLaplace_antitone {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    rayleighLaplace s₂ ≤ rayleighLaplace s₁ := by
  rw [rayleighLaplace_def, rayleighLaplace_def]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- Laplace transform `𝒜(s, V) = exp(-λ V (1 - F(s))) = exp(-λ V s / (1 + s))` of the
compound-Poisson local interference `A(V)` in a box of area `V` (Eq. (3)). -/
def boxLaplace (lam V s : ℝ) : ℝ :=
  Real.exp (-lam * V * (1 - rayleighLaplace s))

theorem boxLaplace_def (lam V s : ℝ) :
    boxLaplace lam V s = Real.exp (-lam * V * (1 - rayleighLaplace s)) := by
  rfl

theorem boxLaplace_eq_div (lam V : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    boxLaplace lam V s = Real.exp (-lam * V * s / (1 + s)) := by
  rw [boxLaplace_def, rayleighLaplace_def]
  congr 1
  have : 1 + s ≠ 0 := by linarith
  field_simp
  ring

@[simp]
theorem boxLaplace_zero (lam V : ℝ) : boxLaplace lam V 0 = 1 := by
  simp [boxLaplace_def]

theorem boxLaplace_pos (lam V s : ℝ) : 0 < boxLaplace lam V s :=
  Real.exp_pos _

theorem boxLaplace_le_one {lam V s : ℝ} (hlam : 0 ≤ lam) (hV : 0 ≤ V) (hs : 0 ≤ s) :
    boxLaplace lam V s ≤ 1 := by
  rw [boxLaplace_def, Real.exp_le_one_iff]
  have h1 : 0 ≤ 1 - rayleighLaplace s := sub_nonneg.mpr (rayleighLaplace_le_one hs)
  have hprod : 0 ≤ lam * V * (1 - rayleighLaplace s) :=
    mul_nonneg (mul_nonneg hlam hV) h1
  linarith

theorem boxLaplace_antitone {lam V s₁ s₂ : ℝ} (hlam : 0 ≤ lam) (hV : 0 ≤ V)
    (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    boxLaplace lam V s₂ ≤ boxLaplace lam V s₁ := by
  rw [boxLaplace_def, boxLaplace_def, Real.exp_le_exp]
  have hanti : rayleighLaplace s₂ ≤ rayleighLaplace s₁ := rayleighLaplace_antitone hs₁ hs
  have hdiff : 1 - rayleighLaplace s₁ ≤ 1 - rayleighLaplace s₂ := by linarith
  have hmul : lam * V * (1 - rayleighLaplace s₁) ≤ lam * V * (1 - rayleighLaplace s₂) :=
    mul_le_mul_of_nonneg_left hdiff (mul_nonneg hlam hV)
  linarith

theorem boxLaplace_mul_add_area (lam V₁ V₂ s : ℝ) :
    boxLaplace lam V₁ s * boxLaplace lam V₂ s = boxLaplace lam (V₁ + V₂) s := by
  rw [boxLaplace_def, boxLaplace_def, boxLaplace_def, ← Real.exp_add]
  congr 1
  ring

/-- One-step cascade Laplace functional operator
`T(f)(s) = (p f(Ks)^2 + (1 - p) f(s)^2) 𝒜(s, V)` (Eqs. (5)–(7), `\ref{Lap}`). -/
def cascadeStepOp (p K lam V : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  (p * (f (K * s)) ^ 2 + (1 - p) * (f s) ^ 2) * boxLaplace lam V s

theorem cascadeStepOp_def (p K lam V : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    cascadeStepOp p K lam V f s =
      (p * (f (K * s)) ^ 2 + (1 - p) * (f s) ^ 2) * boxLaplace lam V s := by
  rfl

/-- `n`-th iterate `Q^{(n)}(s)` of the infinite-cascade scheme starting from
`Q^{(0)}(s) = 𝒜(s, V)` (Eq. (6)). -/
def cascadeIter (p K lam V : ℝ) : ℕ → ℝ → ℝ
  | 0, s => boxLaplace lam V s
  | n + 1, s => cascadeStepOp p K lam V (cascadeIter p K lam V n) s

@[simp]
theorem cascadeIter_zero (p K lam V s : ℝ) :
    cascadeIter p K lam V 0 s = boxLaplace lam V s := by
  rfl

@[simp]
theorem cascadeIter_succ (p K lam V : ℝ) (n : ℕ) (s : ℝ) :
    cascadeIter p K lam V (n + 1) s =
      cascadeStepOp p K lam V (cascadeIter p K lam V n) s := by
  rfl

/-- Infinite-cascade Laplace transform `Q^{(∞)}(s) = inf_n Q^{(n)}(s)` of half-plane
interference `I_1` (Eqs. (5)–(6)). -/
def cascadeLimit (p K lam V s : ℝ) : ℝ :=
  ⨅ n : ℕ, cascadeIter p K lam V n s

theorem cascadeLimit_def (p K lam V s : ℝ) :
    cascadeLimit p K lam V s = ⨅ n : ℕ, cascadeIter p K lam V n s := by
  rfl

/-- Finite-stage backward recurrence `M^{(n)}(s)` for an `N`-stage cascade (`1 ≤ n ≤ N`,
Eq. (7), `\ref{Lapbis}`), defined for general `n, N : ℕ` by `N - n` iterations from the
outermost stage `N`. -/
def finiteCascadeLaplace (p K lam V : ℝ) (N n : ℕ) (s : ℝ) : ℝ :=
  cascadeIter p K lam V (N - n) s

theorem finiteCascadeLaplace_def (p K lam V : ℝ) (N n : ℕ) (s : ℝ) :
    finiteCascadeLaplace p K lam V N n s = cascadeIter p K lam V (N - n) s := by
  rfl

@[simp]
theorem finiteCascadeLaplace_self (p K lam V : ℝ) (N : ℕ) (s : ℝ) :
    finiteCascadeLaplace p K lam V N N s = boxLaplace lam V s := by
  simp [finiteCascadeLaplace_def]

theorem finiteCascadeLaplace_step (p K lam V : ℝ) {N n : ℕ} (hn : n < N) (s : ℝ) :
    finiteCascadeLaplace p K lam V N n s =
      cascadeStepOp p K lam V (finiteCascadeLaplace p K lam V N (n + 1)) s := by
  have hsub : N - n = (N - (n + 1)) + 1 := by omega
  have hfun : finiteCascadeLaplace p K lam V N (n + 1) =
      cascadeIter p K lam V (N - (n + 1)) := by
    ext t
    exact finiteCascadeLaplace_def p K lam V N (n + 1) t
  rw [finiteCascadeLaplace_def, hfun, hsub, cascadeIter_succ]

/-- Full-plane omnidirectional interference Laplace transform `ℒ_J(s) = ℒ_I(s)^2` obtained by
combining the northern and southern half-planes (Section III.A). -/
def omnidirectionalTotalLaplace (p K lam V s : ℝ) : ℝ :=
  (cascadeLimit p K lam V s) ^ 2

theorem omnidirectionalTotalLaplace_def (p K lam V s : ℝ) :
    omnidirectionalTotalLaplace p K lam V s = (cascadeLimit p K lam V s) ^ 2 := by
  rfl

/-- Downlink SIR coverage probability `P_cov(θ) = ℒ_I(θ / G)` under unit-mean Rayleigh fading
with antenna gain `G > 0` and SIR threshold `θ ≥ 0` (Eq. (8)). -/
def rayleighCoverage (L : ℝ → ℝ) (theta G : ℝ) : ℝ :=
  L (theta / G)

theorem rayleighCoverage_def (L : ℝ → ℝ) (theta G : ℝ) :
    rayleighCoverage L theta G = L (theta / G) := by
  rfl

end Papers.arxiv_2111_10815
