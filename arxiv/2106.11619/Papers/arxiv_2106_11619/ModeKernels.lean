module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maor Siboni, Pavel Sasorov, Baruch Meerson,
   "Fluctuations of a swarm of Brownian bees", arXiv:2106.11619 (v2),
   https://arxiv.org/abs/2106.11619, DOI: https://doi.org/10.1103/PhysRevE.104.054131. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11619.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Space-Time Eigenmode Kernels and Exact Covariance Integrals

Defines the causal exponential memory kernel and the $L^2(\mathbb{R}^2)$ branching and
Brownian-diffusion white-noise test kernels for the density, center-of-mass, and swarm radius
eigenmodes of the linearized Brownian bees Langevin system, verifies their $L^2(\mathbb{R}^2)$
membership, and evaluates their exact trigonometric spatial-temporal inner products.

## Main declarations

- `Papers.«arxiv-2106.11619».expPastKernel`: causal exponential memory kernel $e^{-\lambda(t-s)}
  \mathbf{1}_{s \le t}$ and its exact $L^2(\mathbb{R})$ inner product `integral_expPastKernel_mul`.
- `Papers.«arxiv-2106.11619».densityBranchKernel`, `Papers.«arxiv-2106.11619».densityDiffKernel`:
  $L^2(\mathbb{R}^2)$ white-noise test kernels for the $n$-th density fluctuation mode
  (Eq. `LIN160`).
- `Papers.«arxiv-2106.11619».comBranchKernel`, `Papers.«arxiv-2106.11619».comDiffKernel`:
  $L^2(\mathbb{R}^2)$ white-noise test kernels for the $n$-th center-of-mass mode (Eq. `COM30`).
- `Papers.«arxiv-2106.11619».radiusBranchKernel`, `Papers.«arxiv-2106.11619».radiusDiffKernel`:
  $L^2(\mathbb{R}^2)$ white-noise test kernels for the $n$-th swarm radius mode
  (Eqs. `LIN170`, `L40`).
- `Papers.«arxiv-2106.11619».integral_cos_mul_cos_two_mul`: exact spatial overlap
  $\int_{-\pi/2}^{\pi/2} \cos x \cos(2 k x)\, dx = -2 (-1)^k / (4 k^2 - 1)$.
- `Papers.«arxiv-2106.11619».integral_comKernel_sum_spaceTime`,
  `Papers.«arxiv-2106.11619».integral_radiusBranchKernel_mul_spaceTime`,
  `Papers.«arxiv-2106.11619».integral_radiusDiffKernel_mul_spaceTime`: exact space-time kernel
  inner products yielding Eqs. `COM40`–`COM50` and `L60`–`L80`.

## Source correspondence

- `SSM_revision_final.tex` Eqs. `LAN90`–`LAN100`, `LIN70`, `LIN110`, `LIN160`–`LIN170`,
  `COM10`–`COM50`, and `L40`–`L80`.
-/

public section

namespace Papers.arxiv_2106_11619

open MeasureTheory Set Real

/-! ### Causal Exponential Memory Kernel -/

/-- Causal exponential decay kernel $s \mapsto e^{-\lambda (t - s)} \mathbf{1}_{s \le t}$. -/
@[expose] noncomputable def expPastKernel (lam t s : ℝ) : ℝ :=
  if s ≤ t then Real.exp (-lam * (t - s)) else 0

/-- Definitional formula for `expPastKernel`. -/
lemma expPastKernel_def (lam t s : ℝ) :
    expPastKernel lam t s = if s ≤ t then Real.exp (-lam * (t - s)) else 0 := rfl

/-- Evaluation of `expPastKernel` for $s \le t$. -/
@[simp] lemma expPastKernel_of_le {lam t s : ℝ} (hs : s ≤ t) :
    expPastKernel lam t s = Real.exp (-lam * (t - s)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hs h

/-- Vanishing of `expPastKernel` for $t < s$. -/
@[simp] lemma expPastKernel_of_lt {lam t s : ℝ} (hs : t < s) :
    expPastKernel lam t s = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs)

private lemma expPastKernel_eq_indicator (lam t : ℝ) :
    expPastKernel lam t =
      (Iic t).indicator (fun s ↦ Real.exp (-lam * t) * Real.exp (lam * s)) := by
  ext s
  by_cases hs : s ≤ t
  · simp only [expPastKernel_of_le hs, mem_Iic, hs, indicator_of_mem, ← Real.exp_add]
    congr 1; ring
  · simp [expPastKernel_of_lt (lt_of_not_ge hs), hs]

/-- For $\lambda > 0$, `expPastKernel lam t` belongs to $L^2(\mathbb{R})$. -/
lemma expPastKernel_memLp_two {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    MemLp (expPastKernel lam t) 2 volume := by
  have hm : AEStronglyMeasurable (expPastKernel lam t) volume := by
    rw [expPastKernel_eq_indicator]
    exact (Measurable.indicator (by fun_prop) measurableSet_Iic).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  have hsq : (fun s ↦ expPastKernel lam t s ^ 2) =
      (Iic t).indicator (fun s ↦ Real.exp (-2 * lam * t) * Real.exp ((2 * lam) * s)) := by
    ext s
    by_cases hs : s ≤ t
    · simp only [expPastKernel_of_le hs, mem_Iic, hs, indicator_of_mem, sq, ← Real.exp_add]
      congr 1; ring
    · simp [expPastKernel_of_lt (lt_of_not_ge hs), hs]
  rw [hsq]
  exact IntegrableOn.integrable_indicator
    ((integrableOn_exp_mul_Iic (by positivity) t).const_mul _) measurableSet_Iic

/-- Exact $L^2(\mathbb{R})$ inner product of two causal exponential memory kernels. -/
theorem integral_expPastKernel_mul {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (t₁ t₂ : ℝ) :
    ∫ s : ℝ, expPastKernel lam₁ t₁ s * expPastKernel lam₂ t₂ s =
      Real.exp (-(if t₁ ≤ t₂ then lam₂ else lam₁) * |t₁ - t₂|) / (lam₁ + lam₂) := by
  have hprod : (fun s ↦ expPastKernel lam₁ t₁ s * expPastKernel lam₂ t₂ s) =
      (Iic (min t₁ t₂)).indicator
        (fun s ↦ Real.exp (-(lam₁ * t₁ + lam₂ * t₂)) * Real.exp ((lam₁ + lam₂) * s)) := by
    ext s
    by_cases hs : s ≤ min t₁ t₂
    · have hs₁ : s ≤ t₁ := le_trans hs (min_le_left _ _)
      have hs₂ : s ≤ t₂ := le_trans hs (min_le_right _ _)
      simp only [expPastKernel_of_le hs₁, expPastKernel_of_le hs₂, mem_Iic, hs,
        indicator_of_mem, ← Real.exp_add]
      congr 1; ring
    · simp only [mem_Iic, hs, not_false_eq_true, indicator_of_notMem]
      have hnot : ¬ (s ≤ t₁ ∧ s ≤ t₂) := fun h ↦ hs (le_min h.1 h.2)
      rcases not_and_or.mp hnot with hlt₁ | hlt₂
      · rw [expPastKernel_of_lt (lt_of_not_ge hlt₁), zero_mul]
      · rw [expPastKernel_of_lt (lt_of_not_ge hlt₂), mul_zero]
  rw [hprod, integral_indicator measurableSet_Iic, integral_const_mul,
    integral_exp_mul_Iic (add_pos h₁ h₂) (min t₁ t₂), ← mul_div_assoc, ← Real.exp_add]
  congr 2
  by_cases hle : t₁ ≤ t₂
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), min_eq_left hle,
      abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  · have hlt : t₂ < t₁ := lt_of_not_ge hle
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle), min_eq_right hlt.le,
      abs_of_pos (sub_pos.mpr hlt)]
    ring

/-! ### Space-Time Eigenmode White-Noise Kernels (Eqs. `LIN160`–`LIN170`, `COM30`, `L40`) -/

/-- Branching space-time white-noise kernel for mode $n \ge 1$ of the density fluctuation
$v(x, t)$ (Eq. `LIN160`). -/
@[expose] noncomputable def densityBranchKernel (N : ℝ) (n : ℕ) (x t : ℝ) (z : ℝ × ℝ) : ℝ :=
  if |z.2| ≤ steadyRadius then
    (2 / Real.pi) * expPastKernel (eigenvalue n) t z.1 *
      Real.sqrt (steadyDensity z.2 / N) *
      (Real.cos (2 * (n : ℝ) * (x - z.2)) - (-1 : ℝ) ^ n * Real.cos (2 * (n : ℝ) * x))
  else 0

/-- Definitional formula for `densityBranchKernel`. -/
lemma densityBranchKernel_def (N : ℝ) (n : ℕ) (x t : ℝ) (z : ℝ × ℝ) :
    densityBranchKernel N n x t z =
      if |z.2| ≤ steadyRadius then
        (2 / Real.pi) * expPastKernel (eigenvalue n) t z.1 *
          Real.sqrt (steadyDensity z.2 / N) *
          (Real.cos (2 * (n : ℝ) * (x - z.2)) - (-1 : ℝ) ^ n * Real.cos (2 * (n : ℝ) * x))
      else 0 := rfl

/-- Brownian-diffusion space-time white-noise kernel for mode $n \ge 1$ of the density
fluctuation $v(x, t)$ (Eq. `LIN160`). -/
@[expose] noncomputable def densityDiffKernel (N : ℝ) (n : ℕ) (x t : ℝ) (z : ℝ × ℝ) : ℝ :=
  if |z.2| ≤ steadyRadius then
    (2 / Real.pi) * expPastKernel (eigenvalue n) t z.1 *
      (-Real.sqrt (2 * steadyDensity z.2 / N) *
        (2 * (n : ℝ) * Real.sin (2 * (n : ℝ) * (x - z.2))))
  else 0

/-- Definitional formula for `densityDiffKernel`. -/
lemma densityDiffKernel_def (N : ℝ) (n : ℕ) (x t : ℝ) (z : ℝ × ℝ) :
    densityDiffKernel N n x t z =
      if |z.2| ≤ steadyRadius then
        (2 / Real.pi) * expPastKernel (eigenvalue n) t z.1 *
          (-Real.sqrt (2 * steadyDensity z.2 / N) *
            (2 * (n : ℝ) * Real.sin (2 * (n : ℝ) * (x - z.2))))
      else 0 := rfl

/-- Branching space-time white-noise kernel for mode $n \ge 1$ of the center of mass $X(t)$
(Eq. `COM30`). -/
@[expose] noncomputable def comBranchKernel (N : ℝ) (n : ℕ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  if |z.2| ≤ steadyRadius then
    ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) * expPastKernel (eigenvalue n) t z.1 *
      Real.sqrt (steadyDensity z.2 / N) * Real.sin (2 * (n : ℝ) * z.2)
  else 0

/-- Definitional formula for `comBranchKernel`. -/
lemma comBranchKernel_def (N : ℝ) (n : ℕ) (t : ℝ) (z : ℝ × ℝ) :
    comBranchKernel N n t z =
      if |z.2| ≤ steadyRadius then
        ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) * expPastKernel (eigenvalue n) t z.1 *
          Real.sqrt (steadyDensity z.2 / N) * Real.sin (2 * (n : ℝ) * z.2)
      else 0 := rfl

/-- Brownian-diffusion space-time white-noise kernel for mode $n \ge 1$ of the center of mass
$X(t)$ (Eq. `COM30`). -/
@[expose] noncomputable def comDiffKernel (N : ℝ) (n : ℕ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  if |z.2| ≤ steadyRadius then
    ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) * expPastKernel (eigenvalue n) t z.1 *
      (-Real.sqrt (2 * steadyDensity z.2 / N) * (2 * (n : ℝ) * Real.cos (2 * (n : ℝ) * z.2)))
  else 0

/-- Definitional formula for `comDiffKernel`. -/
lemma comDiffKernel_def (N : ℝ) (n : ℕ) (t : ℝ) (z : ℝ × ℝ) :
    comDiffKernel N n t z =
      if |z.2| ≤ steadyRadius then
        ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) * expPastKernel (eigenvalue n) t z.1 *
          (-Real.sqrt (2 * steadyDensity z.2 / N) * (2 * (n : ℝ) * Real.cos (2 * (n : ℝ) * z.2)))
      else 0 := rfl

/-- Branching space-time white-noise kernel for mode $n \ge 1$ of the swarm radius
fluctuation $\delta\ell_b(t)$ (Eqs. `LIN170`, `L40`). -/
@[expose] noncomputable def radiusBranchKernel (N : ℝ) (n : ℕ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  if |z.2| ≤ steadyRadius then
    (4 / Real.pi) * (-1 : ℝ) ^ n * expPastKernel (eigenvalue n) t z.1 *
      Real.sqrt (steadyDensity z.2 / N) * (Real.cos (2 * (n : ℝ) * z.2) - (-1 : ℝ) ^ n)
  else 0

/-- Definitional formula for `radiusBranchKernel`. -/
lemma radiusBranchKernel_def (N : ℝ) (n : ℕ) (t : ℝ) (z : ℝ × ℝ) :
    radiusBranchKernel N n t z =
      if |z.2| ≤ steadyRadius then
        (4 / Real.pi) * (-1 : ℝ) ^ n * expPastKernel (eigenvalue n) t z.1 *
          Real.sqrt (steadyDensity z.2 / N) * (Real.cos (2 * (n : ℝ) * z.2) - (-1 : ℝ) ^ n)
      else 0 := rfl

/-- Brownian-diffusion space-time white-noise kernel for mode $n \ge 1$ of the swarm radius
fluctuation $\delta\ell_d(t)$ (Eqs. `LIN170`, `L40`). -/
@[expose] noncomputable def radiusDiffKernel (N : ℝ) (n : ℕ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  if |z.2| ≤ steadyRadius then
    (4 / Real.pi) * (-1 : ℝ) ^ n * expPastKernel (eigenvalue n) t z.1 *
      (Real.sqrt (2 * steadyDensity z.2 / N) * (2 * (n : ℝ) * Real.sin (2 * (n : ℝ) * z.2)))
  else 0

/-- Definitional formula for `radiusDiffKernel`. -/
lemma radiusDiffKernel_def (N : ℝ) (n : ℕ) (t : ℝ) (z : ℝ × ℝ) :
    radiusDiffKernel N n t z =
      if |z.2| ≤ steadyRadius then
        (4 / Real.pi) * (-1 : ℝ) ^ n * expPastKernel (eigenvalue n) t z.1 *
          (Real.sqrt (2 * steadyDensity z.2 / N) * (2 * (n : ℝ) * Real.sin (2 * (n : ℝ) * z.2)))
      else 0 := rfl

/-- Boundary identity $\delta\ell(t) = 2 v(\pi/2, t)$ (Eq. `LIN70`) at the branching kernel
level. -/
theorem two_mul_densityBranchKernel_steadyRadius (N : ℝ) (n : ℕ) (t : ℝ) (z : ℝ × ℝ) :
    2 * densityBranchKernel N n steadyRadius t z = radiusBranchKernel N n t z := by
  rw [densityBranchKernel_def, radiusBranchKernel_def]
  split_ifs with hz
  · have hcos : Real.cos (2 * (n : ℝ) * (steadyRadius - z.2)) =
        (-1 : ℝ) ^ n * Real.cos (2 * (n : ℝ) * z.2) := by
      have harg : 2 * (n : ℝ) * (steadyRadius - z.2) = (n : ℝ) * Real.pi - 2 * (n : ℝ) * z.2 := by
        rw [steadyRadius_def]; ring
      rw [harg, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
      ring
    have hcos_pi : Real.cos (2 * (n : ℝ) * steadyRadius) = (-1 : ℝ) ^ n := by
      have harg : 2 * (n : ℝ) * steadyRadius = (n : ℝ) * Real.pi := by
        rw [steadyRadius_def]; ring
      rw [harg, Real.cos_nat_mul_pi]
    rw [hcos, hcos_pi]
    ring
  · ring

/-- Boundary identity $\delta\ell(t) = 2 v(\pi/2, t)$ (Eq. `LIN70`) at the diffusion kernel
level. -/
theorem two_mul_densityDiffKernel_steadyRadius (N : ℝ) (n : ℕ) (t : ℝ) (z : ℝ × ℝ) :
    2 * densityDiffKernel N n steadyRadius t z = radiusDiffKernel N n t z := by
  rw [densityDiffKernel_def, radiusDiffKernel_def]
  split_ifs with hz
  · have hsin : Real.sin (2 * (n : ℝ) * (steadyRadius - z.2)) =
        -((-1 : ℝ) ^ n * Real.sin (2 * (n : ℝ) * z.2)) := by
      have harg : 2 * (n : ℝ) * (steadyRadius - z.2) = (n : ℝ) * Real.pi - 2 * (n : ℝ) * z.2 := by
        rw [steadyRadius_def]; ring
      rw [harg, Real.sin_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
      ring
    rw [hsin]
    ring
  · ring

private lemma memLp_two_spaceTime_of_factor {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    {Φ : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g)
    (hg_supp : ∀ x, steadyRadius < |x| → g x = 0)
    (hfac : ∀ z : ℝ × ℝ, Φ z = expPastKernel (eigenvalue n) t z.1 * g z.2) :
    MemLp Φ 2 spaceTimeMeasure := by
  have hg_lp : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable]
    have hsq : (fun x ↦ g x ^ 2) =
        (Icc (-steadyRadius) steadyRadius).indicator (fun x ↦ g x ^ 2) := by
      ext x
      by_cases hx : x ∈ Icc (-steadyRadius) steadyRadius
      · simp [hx]
      · have hgt : steadyRadius < |x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with h1 | h2
          · exact lt_abs.mpr (Or.inr (by linarith))
          · exact lt_abs.mpr (Or.inl h2)
        simp [hx, hg_supp x hgt]
    rw [hsq]
    exact ((hg_cont.pow 2).continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hf_lp := expPastKernel_memLp_two (eigenvalue_pos hn) t
  have heq : Φ = fun z : ℝ × ℝ ↦ expPastKernel (eigenvalue n) t z.1 * g z.2 := funext hfac
  rw [heq, spaceTimeMeasure_def]
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ expPastKernel (eigenvalue n) t z.1 * g z.2)
      (volume.prod volume) :=
    hf_lp.aestronglyMeasurable.comp_fst.mul hg_lp.aestronglyMeasurable.comp_snd
  rw [memLp_two_iff_integrable_sq hm]
  have hsq : (fun z : ℝ × ℝ ↦ (expPastKernel (eigenvalue n) t z.1 * g z.2) ^ 2) =
      fun z : ℝ × ℝ ↦ expPastKernel (eigenvalue n) t z.1 ^ 2 * g z.2 ^ 2 :=
    funext fun z ↦ mul_pow _ _ 2
  rw [hsq]
  exact hf_lp.integrable_sq.mul_prod hg_lp.integrable_sq

/-- `comBranchKernel` belongs to $L^2(\mathbb{R}^2)$ for $n \ge 1$. -/
lemma comBranchKernel_memLp_two {N : ℝ} {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    MemLp (comBranchKernel N n t) 2 spaceTimeMeasure := by
  let g : ℝ → ℝ := fun x ↦
    ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) * Real.sqrt (steadyDensity x / N) * Real.sin (2 * (n : ℝ) * x)
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun x ↦ Real.sqrt (steadyDensity x / N)) :=
      (continuous_steadyDensity.div_const N).sqrt
    fun_prop
  have hg_supp : ∀ x, steadyRadius < |x| → g x = 0 := fun x hx ↦ by
    simp [g, steadyDensity_of_steadyRadius_lt hx]
  refine memLp_two_spaceTime_of_factor hn t hg_cont hg_supp fun z ↦ ?_
  rw [comBranchKernel_def]
  by_cases hz : |z.2| ≤ steadyRadius
  · simp only [hz, ↓reduceIte, g]; ring
  · simp [hz, hg_supp z.2 (lt_of_not_ge hz)]

/-- `comDiffKernel` belongs to $L^2(\mathbb{R}^2)$ for $n \ge 1$. -/
lemma comDiffKernel_memLp_two {N : ℝ} {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    MemLp (comDiffKernel N n t) 2 spaceTimeMeasure := by
  let g : ℝ → ℝ := fun x ↦
    ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) *
      (-Real.sqrt (2 * steadyDensity x / N) * (2 * (n : ℝ) * Real.cos (2 * (n : ℝ) * x)))
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun x ↦ Real.sqrt (2 * steadyDensity x / N)) :=
      ((continuous_const.mul continuous_steadyDensity).div_const N).sqrt
    fun_prop
  have hg_supp : ∀ x, steadyRadius < |x| → g x = 0 := fun x hx ↦ by
    simp [g, steadyDensity_of_steadyRadius_lt hx]
  refine memLp_two_spaceTime_of_factor hn t hg_cont hg_supp fun z ↦ ?_
  rw [comDiffKernel_def]
  by_cases hz : |z.2| ≤ steadyRadius
  · simp only [hz, ↓reduceIte, g]; ring
  · simp [hz, hg_supp z.2 (lt_of_not_ge hz)]

/-- `radiusBranchKernel` belongs to $L^2(\mathbb{R}^2)$ for $n \ge 1$. -/
lemma radiusBranchKernel_memLp_two {N : ℝ} {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    MemLp (radiusBranchKernel N n t) 2 spaceTimeMeasure := by
  let g : ℝ → ℝ := fun x ↦
    (4 / Real.pi) * (-1 : ℝ) ^ n * Real.sqrt (steadyDensity x / N) *
      (Real.cos (2 * (n : ℝ) * x) - (-1 : ℝ) ^ n)
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun x ↦ Real.sqrt (steadyDensity x / N)) :=
      (continuous_steadyDensity.div_const N).sqrt
    fun_prop
  have hg_supp : ∀ x, steadyRadius < |x| → g x = 0 := fun x hx ↦ by
    simp [g, steadyDensity_of_steadyRadius_lt hx]
  refine memLp_two_spaceTime_of_factor hn t hg_cont hg_supp fun z ↦ ?_
  rw [radiusBranchKernel_def]
  by_cases hz : |z.2| ≤ steadyRadius
  · simp only [hz, ↓reduceIte, g]; ring
  · simp [hz, hg_supp z.2 (lt_of_not_ge hz)]

/-- `radiusDiffKernel` belongs to $L^2(\mathbb{R}^2)$ for $n \ge 1$. -/
lemma radiusDiffKernel_memLp_two {N : ℝ} {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    MemLp (radiusDiffKernel N n t) 2 spaceTimeMeasure := by
  let g : ℝ → ℝ := fun x ↦
    (4 / Real.pi) * (-1 : ℝ) ^ n *
      (Real.sqrt (2 * steadyDensity x / N) * (2 * (n : ℝ) * Real.sin (2 * (n : ℝ) * x)))
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun x ↦ Real.sqrt (2 * steadyDensity x / N)) :=
      ((continuous_const.mul continuous_steadyDensity).div_const N).sqrt
    fun_prop
  have hg_supp : ∀ x, steadyRadius < |x| → g x = 0 := fun x hx ↦ by
    simp [g, steadyDensity_of_steadyRadius_lt hx]
  refine memLp_two_spaceTime_of_factor hn t hg_cont hg_supp fun z ↦ ?_
  rw [radiusDiffKernel_def]
  by_cases hz : |z.2| ≤ steadyRadius
  · simp only [hz, ↓reduceIte, g]; ring
  · simp [hz, hg_supp z.2 (lt_of_not_ge hz)]

/-! ### Exact Spatial Trigonometric Integrals on $[-\pi/2, \pi/2]$ -/

/-- Odd-symmetry vanishing $\int_{-\pi/2}^{\pi/2} x \cos(2 n x)\, dx = 0$. -/
theorem integral_mul_cos_two_mul_eq (n : ℕ) :
    ∫ x in (-steadyRadius)..steadyRadius, x * Real.cos (2 * (n : ℝ) * x) = 0 := by
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one, integral_id]
    ring
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    let a : ℝ := 2 * (n : ℝ)
    have ha : a ≠ 0 := mul_ne_zero two_ne_zero hn0
    let F : ℝ → ℝ := fun x ↦ x * Real.sin (a * x) / a + Real.cos (a * x) / a ^ 2
    have hderiv : ∀ x ∈ uIcc (-steadyRadius) steadyRadius,
        HasDerivAt F (x * Real.cos (a * x)) x := by
      intro x _
      have hsin : HasDerivAt (fun y ↦ Real.sin (a * y)) (Real.cos (a * x) * a) x := by
        have h0 := (Real.hasDerivAt_sin (a * x)).comp x ((hasDerivAt_id x).const_mul a)
        simpa only [Function.comp_def, mul_one] using h0
      have hcos : HasDerivAt (fun y ↦ Real.cos (a * y)) (-Real.sin (a * x) * a) x := by
        have h0 := (Real.hasDerivAt_cos (a * x)).comp x ((hasDerivAt_id x).const_mul a)
        simpa only [Function.comp_def, mul_one] using h0
      have hmul : HasDerivAt (fun y ↦ y * Real.sin (a * y))
          (1 * Real.sin (a * x) + x * (Real.cos (a * x) * a)) x :=
        (hasDerivAt_id x).mul hsin
      convert (hmul.div_const a).add (hcos.div_const (a ^ 2)) using 1
      field_simp [ha]
      ring
    have hint : IntervalIntegrable (fun x ↦ x * Real.cos (a * x)) volume
        (-steadyRadius) steadyRadius := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have harg_pos : a * steadyRadius = (n : ℝ) * Real.pi := by
      dsimp [a]; rw [steadyRadius_def]; ring
    have harg_neg : a * (-steadyRadius) = -((n : ℝ) * Real.pi) := by
      rw [mul_neg, harg_pos]
    dsimp [F] at hftc
    rw [harg_pos, harg_neg, Real.sin_neg, Real.sin_nat_mul_pi, Real.cos_neg, Real.cos_nat_mul_pi]
      at hftc
    rw [hftc]
    ring

/-- First-moment sine projection $\int_{-\pi/2}^{\pi/2} x \sin(2 n x)\, dx =
\frac{\pi (-1)^{n+1}}{2 n}$ for $n \ge 1$ (connecting Eq. `LIN160` to Eq. `COM30`). -/
theorem integral_mul_sin_two_mul_eq {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (-steadyRadius)..steadyRadius, x * Real.sin (2 * (n : ℝ) * x) =
      Real.pi * (-1 : ℝ) ^ (n + 1) / (2 * (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let a : ℝ := 2 * (n : ℝ)
  have ha : a ≠ 0 := mul_ne_zero two_ne_zero hn0
  let F : ℝ → ℝ := fun x ↦ Real.sin (a * x) / a ^ 2 - x * Real.cos (a * x) / a
  have hderiv : ∀ x ∈ uIcc (-steadyRadius) steadyRadius,
      HasDerivAt F (x * Real.sin (a * x)) x := by
    intro x _
    have hsin : HasDerivAt (fun y ↦ Real.sin (a * y)) (Real.cos (a * x) * a) x := by
      have h0 := (Real.hasDerivAt_sin (a * x)).comp x ((hasDerivAt_id x).const_mul a)
      simpa only [Function.comp_def, mul_one] using h0
    have hcos : HasDerivAt (fun y ↦ Real.cos (a * y)) (-Real.sin (a * x) * a) x := by
      have h0 := (Real.hasDerivAt_cos (a * x)).comp x ((hasDerivAt_id x).const_mul a)
      simpa only [Function.comp_def, mul_one] using h0
    have hmul : HasDerivAt (fun y ↦ y * Real.cos (a * y))
        (1 * Real.cos (a * x) + x * (-Real.sin (a * x) * a)) x :=
      (hasDerivAt_id x).mul hcos
    convert (hsin.div_const (a ^ 2)).sub (hmul.div_const a) using 1
    field_simp [ha]
    ring
  have hint : IntervalIntegrable (fun x ↦ x * Real.sin (a * x)) volume
      (-steadyRadius) steadyRadius := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have harg_pos : a * steadyRadius = (n : ℝ) * Real.pi := by
    dsimp [a]; rw [steadyRadius_def]; ring
  have harg_neg : a * (-steadyRadius) = -((n : ℝ) * Real.pi) := by
    rw [mul_neg, harg_pos]
  dsimp [F] at hftc
  rw [harg_pos, harg_neg, Real.sin_neg, Real.sin_nat_mul_pi, Real.cos_neg, Real.cos_nat_mul_pi]
    at hftc
  rw [hftc, steadyRadius_def]
  dsimp [a]
  rw [pow_succ']
  field_simp [hn0]
  ring

/-- Universal spatial overlap integral $\int_{-\pi/2}^{\pi/2} \cos x \cos(2 k x)\, dx =
\frac{-2 (-1)^k}{4 k^2 - 1}$ for every integer $k \in \mathbb{Z}$. -/
theorem integral_cos_mul_cos_two_mul (k : ℤ) :
    ∫ x in (-steadyRadius)..steadyRadius, Real.cos x * Real.cos (2 * (k : ℝ) * x) =
      -2 * (-1 : ℝ) ^ k / (4 * (k : ℝ) ^ 2 - 1) := by
  let a : ℝ := 2 * (k : ℝ) + 1
  let b : ℝ := 2 * (k : ℝ) - 1
  have ha_int : (2 * k + 1 : ℤ) ≠ 0 := by omega
  have hb_int : (2 * k - 1 : ℤ) ≠ 0 := by omega
  have ha : a ≠ 0 := by dsimp [a]; exact_mod_cast ha_int
  have hb : b ≠ 0 := by dsimp [b]; exact_mod_cast hb_int
  let G : ℝ → ℝ := fun x ↦ Real.sin (a * x) / (2 * a) + Real.sin (b * x) / (2 * b)
  have hderiv : ∀ x ∈ uIcc (-steadyRadius) steadyRadius,
      HasDerivAt G (Real.cos x * Real.cos (2 * (k : ℝ) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y ↦ Real.sin (a * y)) (Real.cos (a * x) * a) x := by
      have h0 := (Real.hasDerivAt_sin (a * x)).comp x ((hasDerivAt_id x).const_mul a)
      simpa only [Function.comp_def, mul_one] using h0
    have h2 : HasDerivAt (fun y ↦ Real.sin (b * y)) (Real.cos (b * x) * b) x := by
      have h0 := (Real.hasDerivAt_sin (b * x)).comp x ((hasDerivAt_id x).const_mul b)
      simpa only [Function.comp_def, mul_one] using h0
    convert (h1.div_const (2 * a)).add (h2.div_const (2 * b)) using 1
    have hcos_sum : Real.cos (a * x) + Real.cos (b * x) =
        2 * (Real.cos x * Real.cos (2 * (k : ℝ) * x)) := by
      have ha_eq : a * x = 2 * (k : ℝ) * x + x := by dsimp [a]; ring
      have hb_eq : b * x = 2 * (k : ℝ) * x - x := by dsimp [b]; ring
      rw [ha_eq, hb_eq, Real.cos_add, Real.cos_sub]
      ring
    field_simp [ha, hb]
    simp only [mul_comm x] at *
    linarith
  have hint : IntervalIntegrable (fun x ↦ Real.cos x * Real.cos (2 * (k : ℝ) * x)) volume
      (-steadyRadius) steadyRadius := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hsin_a : Real.sin (a * steadyRadius) = (-1 : ℝ) ^ k := by
    have harg : a * steadyRadius = (k : ℝ) * Real.pi + Real.pi / 2 := by
      dsimp [a]; rw [steadyRadius_def]; ring
    rw [harg, Real.sin_add_pi_div_two, Real.cos_int_mul_pi]
  have hsin_b : Real.sin (b * steadyRadius) = -((-1 : ℝ) ^ k) := by
    have harg : b * steadyRadius = (k : ℝ) * Real.pi - Real.pi / 2 := by
      dsimp [b]; rw [steadyRadius_def]; ring
    rw [harg, Real.sin_sub_pi_div_two, Real.cos_int_mul_pi]
  dsimp [G] at hftc
  rw [mul_neg, mul_neg, Real.sin_neg, Real.sin_neg, hsin_a, hsin_b] at hftc
  rw [hftc]
  have hden : 4 * (k : ℝ) ^ 2 - 1 = a * b := by dsimp [a, b]; ring
  rw [hden]
  field_simp [ha, hb]
  ring

/-- Natural-number specialization of `integral_cos_mul_cos_two_mul`. -/
theorem integral_cos_mul_cos_two_mul_nat (n : ℕ) :
    ∫ x in (-steadyRadius)..steadyRadius, Real.cos x * Real.cos (2 * (n : ℝ) * x) =
      -2 * (-1 : ℝ) ^ n / (4 * (n : ℝ) ^ 2 - 1) := by
  simpa using integral_cos_mul_cos_two_mul (n : ℤ)

private lemma neg_one_zpow_sub_eq_pow_add (n m : ℕ) :
    (-1 : ℝ) ^ ((n : ℤ) - (m : ℤ)) = (-1 : ℝ) ^ (n + m) := by
  have h1 : (-1 : ℝ) ^ ((n : ℤ) - (m : ℤ)) * (-1 : ℝ) ^ ((2 * m : ℕ) : ℤ) =
      (-1 : ℝ) ^ ((n + m : ℕ) : ℤ) := by
    rw [← zpow_add₀ (by norm_num)]
    congr 1
    push_cast
    ring
  have h2 : (-1 : ℝ) ^ ((2 * m : ℕ) : ℤ) = 1 := by
    norm_cast
    rw [pow_mul]
    norm_num
  rw [h2, mul_one] at h1
  exact_mod_cast h1

/-- Triple cosine integral $\int_{-\pi/2}^{\pi/2} \cos x \cos(2 n x) \cos(2 m x)\, dx$. -/
theorem integral_cos_mul_cos_mul_cos (n m : ℕ) :
    ∫ x in (-steadyRadius)..steadyRadius,
        Real.cos x * Real.cos (2 * (n : ℝ) * x) * Real.cos (2 * (m : ℝ) * x) =
      -(-1 : ℝ) ^ (n + m) *
        (1 / (4 * ((n : ℝ) + m) ^ 2 - 1) + 1 / (4 * ((n : ℝ) - m) ^ 2 - 1)) := by
  have hfn : (fun x ↦ Real.cos x * Real.cos (2 * (n : ℝ) * x) * Real.cos (2 * (m : ℝ) * x)) =
      fun x ↦ (1 / 2 : ℝ) * (Real.cos x * Real.cos (2 * (((n : ℤ) + (m : ℤ) : ℤ) : ℝ) * x) +
        Real.cos x * Real.cos (2 * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * x)) := by
    ext x
    push_cast
    have hadd : 2 * ((n : ℝ) + m) * x = 2 * (n : ℝ) * x + 2 * (m : ℝ) * x := by ring
    have hsub : 2 * ((n : ℝ) - m) * x = 2 * (n : ℝ) * x - 2 * (m : ℝ) * x := by ring
    rw [hadd, hsub, Real.cos_add, Real.cos_sub]
    ring
  have hint₁ : IntervalIntegrable
      (fun x ↦ Real.cos x * Real.cos (2 * (((n : ℤ) + (m : ℤ) : ℤ) : ℝ) * x)) volume
      (-steadyRadius) steadyRadius := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint₂ : IntervalIntegrable
      (fun x ↦ Real.cos x * Real.cos (2 * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * x)) volume
      (-steadyRadius) steadyRadius := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [hfn, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint₁ hint₂,
    integral_cos_mul_cos_two_mul ((n : ℤ) + (m : ℤ)),
    integral_cos_mul_cos_two_mul ((n : ℤ) - (m : ℤ))]
  push_cast
  have hp₁ : (-1 : ℝ) ^ ((n : ℤ) + (m : ℤ)) = (-1 : ℝ) ^ (n + m) := by
    norm_cast
  rw [hp₁, neg_one_zpow_sub_eq_pow_add n m]
  ring

/-- Cosine-sine-sine integral $\int_{-\pi/2}^{\pi/2} \cos x \sin(2 n x) \sin(2 m x)\, dx$. -/
theorem integral_cos_mul_sin_mul_sin (n m : ℕ) :
    ∫ x in (-steadyRadius)..steadyRadius,
        Real.cos x * Real.sin (2 * (n : ℝ) * x) * Real.sin (2 * (m : ℝ) * x) =
      (-1 : ℝ) ^ (n + m) *
        (1 / (4 * ((n : ℝ) + m) ^ 2 - 1) - 1 / (4 * ((n : ℝ) - m) ^ 2 - 1)) := by
  have hfn : (fun x ↦ Real.cos x * Real.sin (2 * (n : ℝ) * x) * Real.sin (2 * (m : ℝ) * x)) =
      fun x ↦ (1 / 2 : ℝ) * (Real.cos x * Real.cos (2 * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * x) -
        Real.cos x * Real.cos (2 * (((n : ℤ) + (m : ℤ) : ℤ) : ℝ) * x)) := by
    ext x
    push_cast
    have hadd : 2 * ((n : ℝ) + m) * x = 2 * (n : ℝ) * x + 2 * (m : ℝ) * x := by ring
    have hsub : 2 * ((n : ℝ) - m) * x = 2 * (n : ℝ) * x - 2 * (m : ℝ) * x := by ring
    rw [hadd, hsub, Real.cos_add, Real.cos_sub]
    ring
  have hint₁ : IntervalIntegrable
      (fun x ↦ Real.cos x * Real.cos (2 * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * x)) volume
      (-steadyRadius) steadyRadius := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint₂ : IntervalIntegrable
      (fun x ↦ Real.cos x * Real.cos (2 * (((n : ℤ) + (m : ℤ) : ℤ) : ℝ) * x)) volume
      (-steadyRadius) steadyRadius := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [hfn, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint₁ hint₂,
    integral_cos_mul_cos_two_mul ((n : ℤ) - (m : ℤ)),
    integral_cos_mul_cos_two_mul ((n : ℤ) + (m : ℤ))]
  push_cast
  have hp₁ : (-1 : ℝ) ^ ((n : ℤ) + (m : ℤ)) = (-1 : ℝ) ^ (n + m) := by
    norm_cast
  rw [hp₁, neg_one_zpow_sub_eq_pow_add n m]
  ring

/-! ### Exact Space-Time Inner Products of Mode Kernels (Eqs. `COM40`–`COM50`, `L60`–`L80`) -/

private lemma integral_expPastProd_mul_spatial_of_eqOn {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (t₁ t₂ c : ℝ) {Φ : ℝ × ℝ → ℝ} {h k : ℝ → ℝ}
    (hprod : ∀ z : ℝ × ℝ, Φ z =
      (expPastKernel (eigenvalue n) t₁ z.1 * expPastKernel (eigenvalue m) t₂ z.1) *
        (if |z.2| ≤ steadyRadius then h z.2 else 0))
    (hcongr : ∀ x, |x| ≤ steadyRadius → h x = c * k x) :
    ∫ z, Φ z ∂spaceTimeMeasure =
      (Real.exp (-(if t₁ ≤ t₂ then eigenvalue m else eigenvalue n) * |t₁ - t₂|) /
        (eigenvalue n + eigenvalue m)) *
      (c * ∫ x in (-steadyRadius)..steadyRadius, k x) := by
  let g : ℝ → ℝ := fun x ↦ if |x| ≤ steadyRadius then h x else 0
  have hΦ : Φ = fun z : ℝ × ℝ ↦
      (expPastKernel (eigenvalue n) t₁ z.1 * expPastKernel (eigenvalue m) t₂ z.1) * g z.2 :=
    funext hprod
  rw [spaceTimeMeasure_def, hΦ,
    integral_prod_mul (f := fun s ↦ expPastKernel (eigenvalue n) t₁ s *
      expPastKernel (eigenvalue m) t₂ s) (g := g),
    integral_expPastKernel_mul (eigenvalue_pos hn) (eigenvalue_pos hm) t₁ t₂]
  congr 1
  have hle : -steadyRadius ≤ steadyRadius := by linarith [steadyRadius_pos]
  have hsupp : g = (Icc (-steadyRadius) steadyRadius).indicator g := by
    ext x
    by_cases hx : x ∈ Icc (-steadyRadius) steadyRadius
    · simp [hx]
    · have hgt : steadyRadius < |x| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with h1 | h2
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl h2)
      simp [hx, g, ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_le_of_gt hgt)]
  rw [hsupp, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle]
  have heq_on : EqOn g (fun x ↦ c * k x) (uIcc (-steadyRadius) steadyRadius) := by
    intro x hx
    rw [uIcc_of_le hle] at hx
    have habs : |x| ≤ steadyRadius := abs_le.mpr hx
    simp only [g, habs, ↓reduceIte, hcongr x habs]
  rw [intervalIntegral.integral_congr heq_on, intervalIntegral.integral_const_mul]

private lemma four_sq_sub_one_ne_zero (k : ℤ) : (4 * (k : ℝ) ^ 2 - 1 : ℝ) ≠ 0 := by
  have hfac : 4 * (k : ℝ) ^ 2 - 1 = (2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 1) := by ring
  rw [hfac]
  have h1 : (2 * k - 1 : ℤ) ≠ 0 := by omega
  have h2 : (2 * k + 1 : ℤ) ≠ 0 := by omega
  exact mul_ne_zero (by exact_mod_cast h1) (by exact_mod_cast h2)

private lemma neg_one_pow_cancel (n m : ℕ) :
    (-1 : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (n + m)) = 1 := by
  rw [← pow_add, ← pow_add]
  have hexp : n + 1 + (m + 1 + (n + m)) = 2 * (n + m + 1) := by ring
  rw [hexp, pow_mul]
  norm_num

private lemma neg_one_pow_double_eq_one (n m : ℕ) :
    (-1 : ℝ) ^ n * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (n + m)) = 1 := by
  rw [← pow_add, ← pow_add]
  have hexp : n + (m + (n + m)) = 2 * (n + m) := by ring
  rw [hexp, pow_mul]
  norm_num

/-- Exact space-time inner product of the COM branching kernels (`COM40` branching piece). -/
theorem integral_comBranchKernel_mul_spaceTime {N : ℝ} (hN : 0 < N) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (t₁ t₂ : ℝ) :
    ∫ z, comBranchKernel N n t₁ z * comBranchKernel N m t₂ z ∂spaceTimeMeasure =
      (Real.exp (-(if t₁ ≤ t₂ then eigenvalue m else eigenvalue n) * |t₁ - t₂|) /
        (eigenvalue n + eigenvalue m)) *
      (-8 / (N * (4 * ((n : ℝ) + m) ^ 2 - 1) * (4 * ((n : ℝ) - m) ^ 2 - 1))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_expPastProd_mul_spatial_of_eqOn hn hm t₁ t₂
    (((-1 : ℝ) ^ (n + 1) / (n : ℝ)) * ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) / (2 * N))
    (h := fun x ↦ ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) * ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) *
      (steadyDensity x / N) * Real.sin (2 * (n : ℝ) * x) * Real.sin (2 * (m : ℝ) * x))
    (k := fun x ↦ Real.cos x * Real.sin (2 * (n : ℝ) * x) * Real.sin (2 * (m : ℝ) * x))
    (fun z ↦ by
      rw [comBranchKernel_def, comBranchKernel_def]
      by_cases hz : |z.2| ≤ steadyRadius
      · simp only [hz, ↓reduceIte]
        have hnonneg : 0 ≤ steadyDensity z.2 / N := div_nonneg (steadyDensity_nonneg _) hN.le
        calc ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) * expPastKernel (eigenvalue n) t₁ z.1 *
              Real.sqrt (steadyDensity z.2 / N) * Real.sin (2 * (n : ℝ) * z.2) *
              (((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * expPastKernel (eigenvalue m) t₂ z.1 *
                Real.sqrt (steadyDensity z.2 / N) * Real.sin (2 * (m : ℝ) * z.2))
            = (expPastKernel (eigenvalue n) t₁ z.1 * expPastKernel (eigenvalue m) t₂ z.1) *
                (((-1 : ℝ) ^ (n + 1) / (n : ℝ)) * ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) *
                  (Real.sqrt (steadyDensity z.2 / N) * Real.sqrt (steadyDensity z.2 / N)) *
                  Real.sin (2 * (n : ℝ) * z.2) * Real.sin (2 * (m : ℝ) * z.2)) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hnonneg]
      · simp [hz])
    (fun x habs ↦ by simp only [steadyDensity_of_abs_le habs]; ring),
    integral_cos_mul_sin_mul_sin n m]
  have hden₁ : (4 * ((n : ℝ) + m) ^ 2 - 1 : ℝ) ≠ 0 := by
    simpa using four_sq_sub_one_ne_zero ((n : ℤ) + (m : ℤ))
  have hden₂ : (4 * ((n : ℝ) - m) ^ 2 - 1 : ℝ) ≠ 0 := by
    simpa using four_sq_sub_one_ne_zero ((n : ℤ) - (m : ℤ))
  have hN0 : N ≠ 0 := hN.ne'
  have hsgn := neg_one_pow_cancel n m
  congr 1
  field_simp [hn0, hm0, hN0, hden₁, hden₂]
  calc (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (n + m) *
        (4 * ((n : ℝ) - (m : ℝ)) ^ 2 - 1 - (4 * ((n : ℝ) + (m : ℝ)) ^ 2 - 1))
      = ((-1 : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (n + m))) *
          (-16 * (n : ℝ) * (m : ℝ)) := by ring
    _ = -((n : ℝ) * (m : ℝ) * 2 * 8) := by rw [hsgn]; ring

/-- Exact space-time inner product of the COM Brownian-diffusion kernels (`COM40` diffusion
piece). -/
theorem integral_comDiffKernel_mul_spaceTime {N : ℝ} (hN : 0 < N) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (t₁ t₂ : ℝ) :
    ∫ z, comDiffKernel N n t₁ z * comDiffKernel N m t₂ z ∂spaceTimeMeasure =
      (Real.exp (-(if t₁ ≤ t₂ then eigenvalue m else eigenvalue n) * |t₁ - t₂|) /
        (eigenvalue n + eigenvalue m)) *
      ((-32 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) + 8) /
        (N * (4 * ((n : ℝ) + m) ^ 2 - 1) * (4 * ((n : ℝ) - m) ^ 2 - 1))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_expPastProd_mul_spatial_of_eqOn hn hm t₁ t₂
    (((-1 : ℝ) ^ (n + 1) / (n : ℝ)) * ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) *
      (4 * (n : ℝ) * (m : ℝ)) / N)
    (h := fun x ↦ ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) * ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) *
      (2 * steadyDensity x / N) * (4 * (n : ℝ) * (m : ℝ)) *
      Real.cos (2 * (n : ℝ) * x) * Real.cos (2 * (m : ℝ) * x))
    (k := fun x ↦ Real.cos x * Real.cos (2 * (n : ℝ) * x) * Real.cos (2 * (m : ℝ) * x))
    (fun z ↦ by
      rw [comDiffKernel_def, comDiffKernel_def]
      by_cases hz : |z.2| ≤ steadyRadius
      · simp only [hz, ↓reduceIte]
        have hnonneg : 0 ≤ 2 * steadyDensity z.2 / N :=
          div_nonneg (mul_nonneg two_pos.le (steadyDensity_nonneg _)) hN.le
        calc ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) * expPastKernel (eigenvalue n) t₁ z.1 *
              (-Real.sqrt (2 * steadyDensity z.2 / N) *
                (2 * (n : ℝ) * Real.cos (2 * (n : ℝ) * z.2))) *
              (((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * expPastKernel (eigenvalue m) t₂ z.1 *
                (-Real.sqrt (2 * steadyDensity z.2 / N) *
                  (2 * (m : ℝ) * Real.cos (2 * (m : ℝ) * z.2))))
            = (expPastKernel (eigenvalue n) t₁ z.1 * expPastKernel (eigenvalue m) t₂ z.1) *
                (((-1 : ℝ) ^ (n + 1) / (n : ℝ)) * ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) *
                  (Real.sqrt (2 * steadyDensity z.2 / N) * Real.sqrt (2 * steadyDensity z.2 / N)) *
                  (4 * (n : ℝ) * (m : ℝ)) *
                  Real.cos (2 * (n : ℝ) * z.2) * Real.cos (2 * (m : ℝ) * z.2)) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hnonneg]
      · simp [hz])
    (fun x habs ↦ by simp only [steadyDensity_of_abs_le habs]; ring),
    integral_cos_mul_cos_mul_cos n m]
  have hden₁ : (4 * ((n : ℝ) + m) ^ 2 - 1 : ℝ) ≠ 0 := by
    simpa using four_sq_sub_one_ne_zero ((n : ℤ) + (m : ℤ))
  have hden₂ : (4 * ((n : ℝ) - m) ^ 2 - 1 : ℝ) ≠ 0 := by
    simpa using four_sq_sub_one_ne_zero ((n : ℤ) - (m : ℤ))
  have hN0 : N ≠ 0 := hN.ne'
  have hsgn := neg_one_pow_cancel n m
  congr 1
  field_simp [hn0, hm0, hN0, hden₁, hden₂]
  calc -((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (m + 1) * 4 * (-1 : ℝ) ^ (n + m) *
        (4 * ((n : ℝ) - (m : ℝ)) ^ 2 - 1 + (4 * ((n : ℝ) + (m : ℝ)) ^ 2 - 1)))
      = -(((-1 : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (n + m))) *
          4 * (8 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) - 2)) := by ring
    _ = -(32 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) + 8 := by rw [hsgn]; ring

/-- Combined branching + diffusion space-time kernel integral for the COM modes (Eq. `COM50`). -/
theorem integral_comKernel_sum_spaceTime {N : ℝ} (hN : 0 < N) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (t₁ t₂ : ℝ) :
    (∫ z, comBranchKernel N n t₁ z * comBranchKernel N m t₂ z ∂spaceTimeMeasure) +
      (∫ z, comDiffKernel N n t₁ z * comDiffKernel N m t₂ z ∂spaceTimeMeasure) =
    (1 / N) * (-16 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) *
      Real.exp (-(if t₁ ≤ t₂ then eigenvalue m else eigenvalue n) * |t₁ - t₂|) /
      ((4 * ((n : ℝ) + m) ^ 2 - 1) * (4 * ((n : ℝ) - m) ^ 2 - 1) *
        (2 * (n : ℝ) ^ 2 + 2 * (m : ℝ) ^ 2 - 1))) := by
  rw [integral_comBranchKernel_mul_spaceTime hN hn hm t₁ t₂,
    integral_comDiffKernel_mul_spaceTime hN hn hm t₁ t₂, eigenvalue_add n m]
  have hden₁ : (4 * ((n : ℝ) + m) ^ 2 - 1 : ℝ) ≠ 0 := by
    simpa using four_sq_sub_one_ne_zero ((n : ℤ) + (m : ℤ))
  have hden₂ : (4 * ((n : ℝ) - m) ^ 2 - 1 : ℝ) ≠ 0 := by
    simpa using four_sq_sub_one_ne_zero ((n : ℤ) - (m : ℤ))
  have hden₃ : (2 * (n : ℝ) ^ 2 + 2 * (m : ℝ) ^ 2 - 1 : ℝ) ≠ 0 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hrel : 4 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) - 2 =
      2 * (2 * (n : ℝ) ^ 2 + 2 * (m : ℝ) ^ 2 - 1) := by ring
  rw [hrel]
  have hN0 : N ≠ 0 := hN.ne'
  field_simp [hN0, hden₁, hden₂, hden₃]
  ring

/-- Exact space-time inner product of the swarm-radius branching kernels (Eqs. `L60`, `L80`). -/
theorem integral_radiusBranchKernel_mul_spaceTime {N : ℝ} (hN : 0 < N) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (t₁ t₂ : ℝ) :
    ∫ z, radiusBranchKernel N n t₁ z * radiusBranchKernel N m t₂ z ∂spaceTimeMeasure =
      (8 / (Real.pi ^ 2 * N)) *
      (Real.exp (-(if t₁ ≤ t₂ then eigenvalue m else eigenvalue n) * |t₁ - t₂|) /
        (4 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) - 2)) *
      (-(1 / (4 * ((n : ℝ) + m) ^ 2 - 1)) - 1 / (4 * ((n : ℝ) - m) ^ 2 - 1) +
        2 / (4 * (n : ℝ) ^ 2 - 1) + 2 / (4 * (m : ℝ) ^ 2 - 1) + 2) := by
  rw [integral_expPastProd_mul_spatial_of_eqOn hn hm t₁ t₂
    ((8 / (Real.pi ^ 2 * N)) * (-1 : ℝ) ^ n * (-1 : ℝ) ^ m)
    (h := fun x ↦ (16 / Real.pi ^ 2) * (-1 : ℝ) ^ n * (-1 : ℝ) ^ m * (steadyDensity x / N) *
      (Real.cos (2 * (n : ℝ) * x) - (-1 : ℝ) ^ n) * (Real.cos (2 * (m : ℝ) * x) - (-1 : ℝ) ^ m))
    (k := fun x ↦ Real.cos x * Real.cos (2 * (n : ℝ) * x) * Real.cos (2 * (m : ℝ) * x) -
      (-1 : ℝ) ^ m * (Real.cos x * Real.cos (2 * (n : ℝ) * x)) -
      (-1 : ℝ) ^ n * (Real.cos x * Real.cos (2 * (m : ℝ) * x)) +
      (-1 : ℝ) ^ (n + m) * Real.cos x)
    (fun z ↦ by
      rw [radiusBranchKernel_def, radiusBranchKernel_def]
      by_cases hz : |z.2| ≤ steadyRadius
      · simp only [hz, ↓reduceIte]
        have hnonneg : 0 ≤ steadyDensity z.2 / N := div_nonneg (steadyDensity_nonneg _) hN.le
        calc (4 / Real.pi) * (-1 : ℝ) ^ n * expPastKernel (eigenvalue n) t₁ z.1 *
              Real.sqrt (steadyDensity z.2 / N) * (Real.cos (2 * (n : ℝ) * z.2) - (-1 : ℝ) ^ n) *
              ((4 / Real.pi) * (-1 : ℝ) ^ m * expPastKernel (eigenvalue m) t₂ z.1 *
                Real.sqrt (steadyDensity z.2 / N) * (Real.cos (2 * (m : ℝ) * z.2) - (-1 : ℝ) ^ m))
            = (expPastKernel (eigenvalue n) t₁ z.1 * expPastKernel (eigenvalue m) t₂ z.1) *
                ((16 / Real.pi ^ 2) * (-1 : ℝ) ^ n * (-1 : ℝ) ^ m *
                  (Real.sqrt (steadyDensity z.2 / N) * Real.sqrt (steadyDensity z.2 / N)) *
                  (Real.cos (2 * (n : ℝ) * z.2) - (-1 : ℝ) ^ n) *
                  (Real.cos (2 * (m : ℝ) * z.2) - (-1 : ℝ) ^ m)) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hnonneg]
      · simp [hz])
    (fun x habs ↦ by simp only [steadyDensity_of_abs_le habs, pow_add]; ring),
    eigenvalue_add n m]
  have hi1 : IntervalIntegrable
      (fun x ↦ Real.cos x * Real.cos (2 * (n : ℝ) * x) * Real.cos (2 * (m : ℝ) * x)) volume
      (-steadyRadius) steadyRadius := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun x ↦ (-1 : ℝ) ^ m * (Real.cos x * Real.cos (2 * (n : ℝ) * x))) volume
      (-steadyRadius) steadyRadius := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi3 : IntervalIntegrable
      (fun x ↦ (-1 : ℝ) ^ n * (Real.cos x * Real.cos (2 * (m : ℝ) * x))) volume
      (-steadyRadius) steadyRadius := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun x ↦ (-1 : ℝ) ^ (n + m) * Real.cos x) volume
      (-steadyRadius) steadyRadius := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((hi1.sub hi2).sub hi3) hi4,
    intervalIntegral.integral_sub (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cos_mul_cos_mul_cos n m,
    integral_cos_mul_cos_two_mul_nat n,
    integral_cos_mul_cos_two_mul_nat m]
  have hcos_int : ∫ x in (-steadyRadius)..steadyRadius, Real.cos x = 2 := by
    rw [integral_cos, steadyRadius_def, Real.sin_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
    ring
  rw [hcos_int]
  have hsgn := neg_one_pow_double_eq_one n m
  have hsq_n : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsq_m : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hlin : (-1 : ℝ) ^ n * (-1 : ℝ) ^ m *
      (-(-1 : ℝ) ^ (n + m) *
          (1 / (4 * ((n : ℝ) + m) ^ 2 - 1) + 1 / (4 * ((n : ℝ) - m) ^ 2 - 1)) -
        (-1 : ℝ) ^ m * (-2 * (-1 : ℝ) ^ n / (4 * (n : ℝ) ^ 2 - 1)) -
        (-1 : ℝ) ^ n * (-2 * (-1 : ℝ) ^ m / (4 * (m : ℝ) ^ 2 - 1)) +
        (-1 : ℝ) ^ (n + m) * 2) =
      -(1 / (4 * ((n : ℝ) + m) ^ 2 - 1)) - 1 / (4 * ((n : ℝ) - m) ^ 2 - 1) +
        2 / (4 * (n : ℝ) ^ 2 - 1) + 2 / (4 * (m : ℝ) ^ 2 - 1) + 2 := by
    calc (-1 : ℝ) ^ n * (-1 : ℝ) ^ m *
          (-(-1 : ℝ) ^ (n + m) *
              (1 / (4 * ((n : ℝ) + m) ^ 2 - 1) + 1 / (4 * ((n : ℝ) - m) ^ 2 - 1)) -
            (-1 : ℝ) ^ m * (-2 * (-1 : ℝ) ^ n / (4 * (n : ℝ) ^ 2 - 1)) -
            (-1 : ℝ) ^ n * (-2 * (-1 : ℝ) ^ m / (4 * (m : ℝ) ^ 2 - 1)) +
            (-1 : ℝ) ^ (n + m) * 2)
        = -((-1 : ℝ) ^ n * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (n + m))) *
            (1 / (4 * ((n : ℝ) + m) ^ 2 - 1) + 1 / (4 * ((n : ℝ) - m) ^ 2 - 1)) +
          ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
            (2 / (4 * (n : ℝ) ^ 2 - 1)) +
          ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
            (2 / (4 * (m : ℝ) ^ 2 - 1)) +
          ((-1 : ℝ) ^ n * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (n + m))) * 2 := by ring
      _ = -(1 / (4 * ((n : ℝ) + m) ^ 2 - 1)) - 1 / (4 * ((n : ℝ) - m) ^ 2 - 1) +
            2 / (4 * (n : ℝ) ^ 2 - 1) + 2 / (4 * (m : ℝ) ^ 2 - 1) + 2 := by
          rw [hsgn, hsq_n, hsq_m]; ring
  rw [← mul_assoc]
  calc (Real.exp (-(if t₁ ≤ t₂ then eigenvalue m else eigenvalue n) * |t₁ - t₂|) /
          (4 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) - 2)) *
        ((8 / (Real.pi ^ 2 * N)) * (-1 : ℝ) ^ n * (-1 : ℝ) ^ m) *
        (-(-1 : ℝ) ^ (n + m) *
            (1 / (4 * ((n : ℝ) + m) ^ 2 - 1) + 1 / (4 * ((n : ℝ) - m) ^ 2 - 1)) -
          (-1 : ℝ) ^ m * (-2 * (-1 : ℝ) ^ n / (4 * (n : ℝ) ^ 2 - 1)) -
          (-1 : ℝ) ^ n * (-2 * (-1 : ℝ) ^ m / (4 * (m : ℝ) ^ 2 - 1)) +
          (-1 : ℝ) ^ (n + m) * 2)
      = (8 / (Real.pi ^ 2 * N)) *
          (Real.exp (-(if t₁ ≤ t₂ then eigenvalue m else eigenvalue n) * |t₁ - t₂|) /
            (4 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) - 2)) *
          ((-1 : ℝ) ^ n * (-1 : ℝ) ^ m *
            (-(-1 : ℝ) ^ (n + m) *
                (1 / (4 * ((n : ℝ) + m) ^ 2 - 1) + 1 / (4 * ((n : ℝ) - m) ^ 2 - 1)) -
              (-1 : ℝ) ^ m * (-2 * (-1 : ℝ) ^ n / (4 * (n : ℝ) ^ 2 - 1)) -
              (-1 : ℝ) ^ n * (-2 * (-1 : ℝ) ^ m / (4 * (m : ℝ) ^ 2 - 1)) +
              (-1 : ℝ) ^ (n + m) * 2)) := by ring
    _ = _ := by rw [hlin]

/-- Exact space-time inner product of the swarm-radius Brownian-diffusion kernels
(Eqs. `L60`, `L70`). -/
theorem integral_radiusDiffKernel_mul_spaceTime {N : ℝ} (hN : 0 < N) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (t₁ t₂ : ℝ) :
    ∫ z, radiusDiffKernel N n t₁ z * radiusDiffKernel N m t₂ z ∂spaceTimeMeasure =
      (8 / (Real.pi ^ 2 * N)) *
      (Real.exp (-(if t₁ ≤ t₂ then eigenvalue m else eigenvalue n) * |t₁ - t₂|) /
        (4 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) - 2)) *
      (8 * (n : ℝ) * (m : ℝ) *
        (1 / (4 * ((n : ℝ) + m) ^ 2 - 1) - 1 / (4 * ((n : ℝ) - m) ^ 2 - 1))) := by
  rw [integral_expPastProd_mul_spatial_of_eqOn hn hm t₁ t₂
    ((8 / (Real.pi ^ 2 * N)) * (-1 : ℝ) ^ n * (-1 : ℝ) ^ m * (8 * (n : ℝ) * (m : ℝ)))
    (h := fun x ↦ (16 / Real.pi ^ 2) * (-1 : ℝ) ^ n * (-1 : ℝ) ^ m * (2 * steadyDensity x / N) *
      (4 * (n : ℝ) * (m : ℝ)) * Real.sin (2 * (n : ℝ) * x) * Real.sin (2 * (m : ℝ) * x))
    (k := fun x ↦ Real.cos x * Real.sin (2 * (n : ℝ) * x) * Real.sin (2 * (m : ℝ) * x))
    (fun z ↦ by
      rw [radiusDiffKernel_def, radiusDiffKernel_def]
      by_cases hz : |z.2| ≤ steadyRadius
      · simp only [hz, ↓reduceIte]
        have hnonneg : 0 ≤ 2 * steadyDensity z.2 / N :=
          div_nonneg (mul_nonneg two_pos.le (steadyDensity_nonneg _)) hN.le
        calc (4 / Real.pi) * (-1 : ℝ) ^ n * expPastKernel (eigenvalue n) t₁ z.1 *
              (Real.sqrt (2 * steadyDensity z.2 / N) *
                (2 * (n : ℝ) * Real.sin (2 * (n : ℝ) * z.2))) *
              ((4 / Real.pi) * (-1 : ℝ) ^ m * expPastKernel (eigenvalue m) t₂ z.1 *
                (Real.sqrt (2 * steadyDensity z.2 / N) *
                  (2 * (m : ℝ) * Real.sin (2 * (m : ℝ) * z.2))))
            = (expPastKernel (eigenvalue n) t₁ z.1 * expPastKernel (eigenvalue m) t₂ z.1) *
                ((16 / Real.pi ^ 2) * (-1 : ℝ) ^ n * (-1 : ℝ) ^ m *
                  (Real.sqrt (2 * steadyDensity z.2 / N) * Real.sqrt (2 * steadyDensity z.2 / N)) *
                  (4 * (n : ℝ) * (m : ℝ)) *
                  Real.sin (2 * (n : ℝ) * z.2) * Real.sin (2 * (m : ℝ) * z.2)) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hnonneg]
      · simp [hz])
    (fun x habs ↦ by simp only [steadyDensity_of_abs_le habs]; ring),
    integral_cos_mul_sin_mul_sin n m, eigenvalue_add n m]
  have hsgn := neg_one_pow_double_eq_one n m
  rw [← mul_assoc]
  calc (Real.exp (-(if t₁ ≤ t₂ then eigenvalue m else eigenvalue n) * |t₁ - t₂|) /
          (4 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) - 2)) *
        ((8 / (Real.pi ^ 2 * N)) * (-1 : ℝ) ^ n * (-1 : ℝ) ^ m * (8 * (n : ℝ) * (m : ℝ))) *
        ((-1 : ℝ) ^ (n + m) *
          (1 / (4 * ((n : ℝ) + m) ^ 2 - 1) - 1 / (4 * ((n : ℝ) - m) ^ 2 - 1)))
      = (8 / (Real.pi ^ 2 * N)) *
          (Real.exp (-(if t₁ ≤ t₂ then eigenvalue m else eigenvalue n) * |t₁ - t₂|) /
            (4 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) - 2)) *
          ((-1 : ℝ) ^ n * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (n + m)) *
            (8 * (n : ℝ) * (m : ℝ) *
              (1 / (4 * ((n : ℝ) + m) ^ 2 - 1) - 1 / (4 * ((n : ℝ) - m) ^ 2 - 1)))) := by ring
    _ = _ := by rw [hsgn, one_mul]

end Papers.arxiv_2106_11619
