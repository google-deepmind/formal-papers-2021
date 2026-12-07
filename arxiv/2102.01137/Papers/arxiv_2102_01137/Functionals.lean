/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2102_01137.SpatialWeight
public import Papers.arxiv_2102_01137.WeakFormulation

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Distribution.TestFunction.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Test Functionals and Coercivity Estimates for Einstein–de Sitter Waves

Formalization of the weighted test functionals `𝓤(t)`, `𝓥(t)`, the initial-data constant
`C(f, g)`, the weak-formulation reduction, `C¹`/AC regularity, and the large-time coercivity
estimates for Einstein–de Sitter waves.

## Main declarations

* `Papers.arxiv_2102_01137.initDataConst`, `Papers.arxiv_2102_01137.initDataConst_nonneg`,
  `Papers.arxiv_2102_01137.initDataConst_pos`: initial-data constant `C(f, g)` and its
  nonnegativity and positivity for nontrivial nonnegative compactly supported data.
* `Papers.arxiv_2102_01137.functionalU`, `Papers.arxiv_2102_01137.functionalV`,
  `Papers.arxiv_2102_01137.nonlinWeightIntegral`,
  `Papers.arxiv_2102_01137.dampingMultiplier`: weighted functionals `𝓤(t)` and `𝓥(t)`, the
  weighted nonlinear integral `∫ |u_t|^p ψ`, and the damping multiplier `Γ(t)`.
* `Papers.arxiv_2102_01137.IsEnergySolution.functionalV_add_mul_functionalU_eq`: reduced weak
  identity obtained by cutting off the adjoint test weight `ψ(x, t)`.
* `Papers.arxiv_2102_01137.HasCompactPropagation.hasDerivWithinAt_functionalU`,
  `Papers.arxiv_2102_01137.IsEnergySolution.hasDerivWithinAt_functionalU_add_eq`:
  differentiability of `𝓤(t)`.
* `Papers.arxiv_2102_01137.IsEnergySolution.exists_functionalU_lowerBound`,
  `Papers.arxiv_2102_01137.IsEnergySolution.exists_functionalU_lowerBound'`:
  large-time lower bound `𝓤(t) ≥ C_𝓤 ε t^k`.
* `Papers.arxiv_2102_01137.IsEnergySolution.absolutelyContinuousOnInterval_functionalV`,
  `Papers.arxiv_2102_01137.IsEnergySolution.ae_hasDerivAt_functionalV_eq`,
  `Papers.arxiv_2102_01137.IsEnergySolution.rpow_mul_functionalV_div_eq`,
  `Papers.arxiv_2102_01137.IsEnergySolution.exists_functionalV_lowerBound`:
  absolute continuity and a.e. ODE of `𝓥(t)` and the large-time lower bound `𝓥(t) ≥ C_𝓥 ε`.

## Source correspondence

* `arXiv:2102.01137v2`:
  - `\eqref{F1def}`: `Papers.arxiv_2102_01137.functionalU`
  - `\eqref{F2def}`: `Papers.arxiv_2102_01137.functionalV`
  - `\eqref{Cfg}`: `Papers.arxiv_2102_01137.initDataConst`
  - `\eqref{gamma}`: `Papers.arxiv_2102_01137.dampingMultiplier`
  - `\eqref{eq5bis}`:
    `Papers.arxiv_2102_01137.IsEnergySolution.functionalV_add_mul_functionalU_eq`
  - `\eqref{def23}`, `\eqref{eq6}`:
    `Papers.arxiv_2102_01137.HasCompactPropagation.hasDerivWithinAt_functionalU`,
    `Papers.arxiv_2102_01137.IsEnergySolution.hasDerivWithinAt_functionalU_add_eq`
  - ``: `Papers.arxiv_2102_01137.IsEnergySolution.exists_functionalU_lowerBound`
  - `\eqref{F1+bis2}`, `\eqref{G2++}`, `\eqref{G23+}`:
    `Papers.arxiv_2102_01137.IsEnergySolution.ae_hasDerivAt_functionalV_eq`,
    `Papers.arxiv_2102_01137.IsEnergySolution.rpow_mul_functionalV_div_eq`
  - ``: `Papers.arxiv_2102_01137.IsEnergySolution.exists_functionalV_lowerBound`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_01137

open MeasureTheory Set Filter TopologicalSpace Metric Laplacian
open scoped Distributions ContDiff InnerProductSpace Topology

/-! ### Initial data constant `C(f, g)` -/

private lemma memLp_value_volume {N : ℕ} (w : H1Space N) :
    MemLp (TauCeti.W1p.value w) 2 (volume : Measure (EuclideanSpace ℝ (Fin N))) := by
  simpa [Opens.coe_top, Measure.restrict_univ] using TauCeti.W1p.memLp_value w

private lemma u_one_value_ae {N : ℕ} {k μ pExp : ℝ} {f : H1Space N} {g : L2Space N}
    {ε : ℝ} {T : WithTop ℝ} {u : ℝ → H1Space N} {ut : ℝ → L2Space N}
    (hsol : IsEnergySolution N k μ pExp f g ε T u ut) :
    (TauCeti.W1p.value (u 1) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume]
      fun x ↦ ε * TauCeti.W1p.value f x := by
  have h := TauCeti.W1p.value_smul_ae (mu := (volume : Measure (EuclideanSpace ℝ (Fin N))))
    (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin N)))) (p := 2) ε f
  have htop : (volume : Measure (EuclideanSpace ℝ (Fin N))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  rw [hsol.u_one]
  exact (h.filter_mono (ae_mono htop.ge)).mono fun x hx ↦ by simpa [Pi.smul_apply, smul_eq_mul]

/-- Initial-data constant `C(f, g) := ρ(1) ∫ ((μ - ρ'(1)/ρ(1)) f(x) + g(x)) φ(x) dx`. -/
def initDataConst (N : ℕ) (k μ : ℝ) (f : H1Space N) (g : L2Space N) : ℝ :=
  besselWeight k μ 1 * ∫ x : EuclideanSpace ℝ (Fin N),
    ((μ - deriv (besselWeight k μ) 1 / besselWeight k μ 1) * TauCeti.W1p.value f x + g x) *
      spatialWeight N x

/-- Definitional unfolding of `initDataConst`. -/
theorem initDataConst_def (N : ℕ) (k μ : ℝ) (f : H1Space N) (g : L2Space N) :
    initDataConst N k μ f g = besselWeight k μ 1 * ∫ x : EuclideanSpace ℝ (Fin N),
      ((μ - deriv (besselWeight k μ) 1 / besselWeight k μ 1) * TauCeti.W1p.value f x + g x) *
        spatialWeight N x := by rfl

private lemma integrable_initDataIntegrand {N : ℕ} (k μ : ℝ) {R : ℝ} {f : H1Space N}
    {g : L2Space N} (hf_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      R < ‖x‖ → TauCeti.W1p.value f x = 0)
    (hg_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), R < ‖x‖ → g x = 0) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ((μ - deriv (besselWeight k μ) 1 / besselWeight k μ 1) * TauCeti.W1p.value f x + g x) *
        spatialWeight N x) :=
  (((integrable_mul_spatialWeight_of_memLp (memLp_value_volume f) hf_supp).const_mul
      (μ - deriv (besselWeight k μ) 1 / besselWeight k μ 1)).add
    (integrable_mul_spatialWeight_of_memLp (Lp.memLp g) hg_supp)).congr
    (Eventually.of_forall fun x ↦ by simp only [Pi.add_apply]; ring)

/-- Nonnegativity `0 ≤ C(f, g)` for `1 ≤ N`, `k < 1`, and nonnegative compactly supported Cauchy
data `(f, g)`. -/
theorem initDataConst_nonneg {N : ℕ} (hN : 1 ≤ N) {k μ R : ℝ} (hk : k < 1)
    {f : H1Space N} {g : L2Space N}
    (hf_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value f x)
    (hg_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), 0 ≤ g x)
    (hf_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      R < ‖x‖ → TauCeti.W1p.value f x = 0)
    (hg_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), R < ‖x‖ → g x = 0) :
    0 ≤ initDataConst N k μ f g := by
  have hc := sub_deriv_besselWeight_div_pos_at_one (μ := μ) hk
  have hnn : (0 : EuclideanSpace ℝ (Fin N) → ℝ) ≤ᵐ[volume] fun x ↦
      ((μ - deriv (besselWeight k μ) 1 / besselWeight k μ 1) * TauCeti.W1p.value f x + g x) *
        spatialWeight N x := by
    filter_upwards [hf_nonneg, hg_nonneg] with x hfx hgx
    exact mul_nonneg (add_nonneg (mul_nonneg hc.le hfx) hgx) (spatialWeight_pos hN x).le
  rw [initDataConst_def]
  exact mul_nonneg (besselWeight_pos hk zero_lt_one).le (by
    simpa only [Pi.zero_apply, integral_zero] using
      integral_mono_ae (integrable_zero _ _ _) (integrable_initDataIntegrand k μ hf_supp hg_supp)
        hnn)

/-- Strict positivity `0 < C(f, g)` when additionally `f ≠ 0 ∨ g ≠ 0`. -/
theorem initDataConst_pos {N : ℕ} (hN : 1 ≤ N) {k μ R : ℝ} (hk : k < 1)
    {f : H1Space N} {g : L2Space N}
    (hf_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value f x)
    (hg_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), 0 ≤ g x)
    (hf_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      R < ‖x‖ → TauCeti.W1p.value f x = 0)
    (hg_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), R < ‖x‖ → g x = 0)
    (hfg : f ≠ 0 ∨ g ≠ 0) : 0 < initDataConst N k μ f g := by
  have hc := sub_deriv_besselWeight_div_pos_at_one (μ := μ) hk
  let c : ℝ := μ - deriv (besselWeight k μ) 1 / besselWeight k μ 1
  let integrand : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    (c * TauCeti.W1p.value f x + g x) * spatialWeight N x
  have hnonneg : 0 ≤ᵐ[volume] integrand := by
    filter_upwards [hf_nonneg, hg_nonneg] with x hfx hgx
    exact mul_nonneg (add_nonneg (mul_nonneg hc.le hfx) hgx) (spatialWeight_pos hN x).le
  rw [initDataConst_def]
  refine mul_pos (besselWeight_pos hk zero_lt_one)
    ((MeasureTheory.integral_pos_iff_support_of_nonneg_ae hnonneg
      (integrable_initDataIntegrand k μ hf_supp hg_supp)).mpr ?_)
  by_contra hsupp_zero
  have hvol0 : (volume : Measure (EuclideanSpace ℝ (Fin N))) (Function.support integrand) = 0 :=
    le_antisymm (not_lt.mp hsupp_zero) bot_le
  rw [Function.support, ← ae_iff] at hvol0
  have hfg0 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value f x = 0 ∧ g x = 0 := by
    filter_upwards [hvol0, hf_nonneg, hg_nonneg] with x hix hfx hgx
    have hmul0 := (mul_eq_zero.mp hix).resolve_right (spatialWeight_pos hN x).ne'
    have hc0 : 0 ≤ c * TauCeti.W1p.value f x := mul_nonneg hc.le hfx
    exact ⟨(mul_eq_zero.mp (by linarith : c * TauCeti.W1p.value f x = 0)).resolve_left hc.ne',
      by linarith⟩
  rcases hfg with hf_ne | hg_ne
  · apply hf_ne; apply h1ValueToL2_injective N; rw [map_zero]; apply Lp.ext
    filter_upwards [h1ValueToL2_apply_ae f, hfg0, Lp.coeFn_zero ℝ 2
      (volume : Measure (EuclideanSpace ℝ (Fin N)))] with x hxf hxf0 hz
    simp only [hxf, hxf0.1, Pi.zero_apply] at hz ⊢; exact hz.symm
  · apply hg_ne; apply Lp.ext
    filter_upwards [hfg0, Lp.coeFn_zero ℝ 2
      (volume : Measure (EuclideanSpace ℝ (Fin N)))] with x hxg0 hz
    simpa [Pi.zero_apply] using hxg0.2.trans hz.symm

/-! ### Test functionals `𝓤(t)`, `𝓥(t)`, nonlinear integral, and damping multiplier -/

/-- Weighted displacement functional `𝓤(t) := ∫ u(x, t) ψ(x, t) dx`. -/
def functionalU {N : ℕ} (u : ℝ → H1Space N) (k μ t : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin N), TauCeti.W1p.value (u t) x * spaceTimeWeight N k μ (x, t)

/-- Definitional unfolding of `functionalU`. -/
theorem functionalU_def {N : ℕ} (u : ℝ → H1Space N) (k μ t : ℝ) :
    functionalU u k μ t = ∫ x : EuclideanSpace ℝ (Fin N),
      TauCeti.W1p.value (u t) x * spaceTimeWeight N k μ (x, t) := by rfl

/-- Weighted velocity functional `𝓥(t) := ∫ u_t(x, t) ψ(x, t) dx`. -/
def functionalV {N : ℕ} (ut : ℝ → L2Space N) (k μ t : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin N), ut t x * spaceTimeWeight N k μ (x, t)

/-- Definitional unfolding of `functionalV`. -/
theorem functionalV_def {N : ℕ} (ut : ℝ → L2Space N) (k μ t : ℝ) :
    functionalV ut k μ t =
      ∫ x : EuclideanSpace ℝ (Fin N), ut t x * spaceTimeWeight N k μ (x, t) := by rfl

/-- Weighted nonlinear integral `∫ |u_t(x, t)|^p ψ(x, t) dx`. -/
def nonlinWeightIntegral {N : ℕ} (ut : ℝ → L2Space N) (k μ pExp t : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin N), |ut t x| ^ pExp * spaceTimeWeight N k μ (x, t)

/-- Definitional unfolding of `nonlinWeightIntegral`. -/
theorem nonlinWeightIntegral_def {N : ℕ} (ut : ℝ → L2Space N) (k μ pExp t : ℝ) :
    nonlinWeightIntegral ut k μ pExp t =
      ∫ x : EuclideanSpace ℝ (Fin N), |ut t x| ^ pExp * spaceTimeWeight N k μ (x, t) := by rfl

/-- Damping multiplier `Γ(t) := μ / t - 2 ρ'(t) / ρ(t)`. -/
def dampingMultiplier (k μ t : ℝ) : ℝ :=
  μ / t - 2 * deriv (besselWeight k μ) t / besselWeight k μ t

/-- Definitional unfolding of `dampingMultiplier`. -/
theorem dampingMultiplier_def (k μ t : ℝ) :
    dampingMultiplier k μ t = μ / t - 2 * deriv (besselWeight k μ) t / besselWeight k μ t := by
  rfl

/-- Nonnegativity `0 ≤ 𝓤(1)` for nonnegative initial displacement `f` and `ε ≥ 0`. -/
theorem functionalU_one_nonneg {N : ℕ} {k μ pExp : ℝ} {f : H1Space N} {g : L2Space N}
    {ε : ℝ} {T : WithTop ℝ} {u : ℝ → H1Space N} {ut : ℝ → L2Space N}
    (hk : k < 1) (hsol : IsEnergySolution N k μ pExp f g ε T u ut) (hε : 0 ≤ ε)
    (hf_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value f x) :
    0 ≤ functionalU u k μ 1 := by
  rw [functionalU_def]; refine integral_nonneg_of_ae ?_
  filter_upwards [u_one_value_ae hsol, hf_nonneg] with x hx hfx
  rw [hx]; exact mul_nonneg (mul_nonneg hε hfx) (spaceTimeWeight_nonneg hk zero_lt_one)

/-- Nonnegativity `0 ≤ 𝓥(1)` for nonnegative initial velocity `g` and `ε ≥ 0`. -/
theorem functionalV_one_nonneg {N : ℕ} {k μ pExp : ℝ} {f : H1Space N} {g : L2Space N}
    {ε : ℝ} {T : WithTop ℝ} {u : ℝ → H1Space N} {ut : ℝ → L2Space N}
    (hk : k < 1) (hsol : IsEnergySolution N k μ pExp f g ε T u ut) (hε : 0 ≤ ε)
    (hg_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), 0 ≤ g x) :
    0 ≤ functionalV ut k μ 1 := by
  have hut1_val : (ut 1 : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume] fun x ↦ ε * g x := by
    rw [hsol.ut_one]; exact Lp.coeFn_smul ε g
  rw [functionalV_def]; refine integral_nonneg_of_ae ?_
  filter_upwards [hut1_val, hg_nonneg] with x hx hgx
  rw [hx]; exact mul_nonneg (mul_nonneg hε hgx) (spaceTimeWeight_nonneg hk zero_lt_one)

/-- Nonnegativity `0 ≤ ∫ |u_t(x, t)|^p ψ(x, t) dx` for `k < 1` and `0 < t`. -/
theorem nonlinWeightIntegral_nonneg {N : ℕ} (ut : ℝ → L2Space N) {k μ pExp t : ℝ}
    (hk : k < 1) (ht : 0 < t) : 0 ≤ nonlinWeightIntegral ut k μ pExp t := by
  rw [nonlinWeightIntegral_def]
  exact integral_nonneg fun x ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (spaceTimeWeight_nonneg hk ht)

/-! ### Smooth space-time cutoff and weak-formulation reduction -/

private lemma exists_gt_mem_timeInterval {T : WithTop ℝ} {t : ℝ} (ht : t ∈ timeInterval T) :
    ∃ b ∈ timeInterval T, t < b := by
  have ht1 : 1 ≤ t := (mem_timeInterval.mp ht).1
  cases T with
  | top => exact ⟨t + 1, mem_timeInterval.mpr ⟨by linarith, WithTop.coe_lt_top _⟩, by linarith⟩
  | coe B =>
      have htB : t < B := WithTop.coe_lt_coe.mp (mem_timeInterval.mp ht).2
      exact ⟨(t + B) / 2, mem_timeInterval.mpr ⟨by linarith,
        WithTop.coe_lt_coe.mpr (by linarith)⟩, by linarith⟩

private lemma exists_spatialWeight_cutoff (N : ℕ) (R₀ : ℝ) :
    ∃ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ), ∃ U : Set (EuclideanSpace ℝ (Fin N)),
      IsOpen U ∧ closedBall (0 : EuclideanSpace ℝ (Fin N)) R₀ ⊆ U ∧
        EqOn (φ : EuclideanSpace ℝ (Fin N) → ℝ) (spatialWeight N) U := by
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cpt, _⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R₀).exists_contDiff_cutoff
      isOpen_univ (subset_univ _)
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ) :=
    ⟨fun x ↦ χ x * spatialWeight N x, hχ_cd.mul (contDiff_spatialWeight N),
      hχ_cpt.mul_right, subset_univ _⟩
  refine ⟨φ, interior (χ ⁻¹' {1}), isOpen_interior, hχ_one, fun x hx ↦ ?_⟩
  have hx1 : χ x = 1 := interior_subset hx; simp [φ, hx1]

private lemma exists_spaceTimeWeight_cutoff {N : ℕ} {k μ R : ℝ} {T : WithTop ℝ} (hk : k < 1)
    {t : ℝ} (ht : t ∈ timeInterval T) :
    ∃ Φ : 𝓓(timeSliceOpen N T, ℝ), ∃ U : Set (EuclideanSpace ℝ (Fin N) × ℝ),
      IsOpen U ∧ closedBall (0 : EuclideanSpace ℝ (Fin N)) (scaleFun k t + R) ×ˢ Icc (1 : ℝ) t ⊆ U ∧
        EqOn (Φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (spaceTimeWeight N k μ) U := by
  obtain ⟨φ, Ux, hUx_open, hUx_sub, hφ_eq⟩ := exists_spatialWeight_cutoff N (scaleFun k t + R)
  obtain ⟨b, hbT, htb⟩ := exists_gt_mem_timeInterval ht
  let Ot : Opens ℝ := ⟨Ioo (1 / 2) b, isOpen_Ioo⟩
  obtain ⟨χt, hχt_cd, _, hχt_one, hχt_cpt, hχt_ts⟩ :=
    (isCompact_Icc (a := (1 : ℝ)) (b := t)).exists_contDiff_cutoff Ot.isOpen
      (fun s hs ↦ ⟨by linarith [hs.1], hs.2.trans_lt htb⟩)
  have hρ_cd_Ot : ContDiffOn ℝ ∞ (besselWeight k μ) (Ot : Set ℝ) :=
    (contDiffOn_besselWeight_Ioi hk).mono fun s hs ↦
      mem_Ioi.mpr (by simp only [Ot, Opens.coe_mk, mem_Ioo] at hs; linarith [hs.1])
  let ρcut : 𝓓(Ot, ℝ) := ⟨fun s ↦ χt s • besselWeight k μ s,
    hρ_cd_Ot.contDiff_smul_of_tsupport_subset Ot.isOpen hχt_cd.contDiffOn hχt_ts,
    hχt_cpt.mul_right, (tsupport_smul_subset_left χt (besselWeight k μ)).trans hχt_ts⟩
  have hprod_sub : ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _) ×ˢ (Ot : Set ℝ) ⊆
      (timeSliceOpen N T : Set (EuclideanSpace ℝ (Fin N) × ℝ)) := fun ⟨_, s⟩ ⟨_, hsO⟩ ↦
    mem_timeSliceOpen.mpr (lt_trans (WithTop.coe_lt_coe.mpr hsO.2) (mem_timeInterval.mp hbT).2)
  refine ⟨TestFunction.prodSMulCLM ρcut hprod_sub φ, Ux ×ˢ interior (χt ⁻¹' {1}),
    hUx_open.prod isOpen_interior, prod_mono hUx_sub hχt_one, fun ⟨x, s⟩ ⟨hx, hs⟩ ↦ ?_⟩
  have hχs : χt s = 1 := interior_subset hs
  simp only [TestFunction.prodSMulCLM_apply, ρcut, TestFunction.coe_mk, smul_eq_mul, hχs,
    one_mul, hφ_eq hx, spaceTimeWeight_def]; ring

private lemma timeDeriv_eq_of_eqOn_open {N : ℕ} {F G : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin N) × ℝ)} (hU : IsOpen U) (hFG : EqOn F G U)
    {q : EuclideanSpace ℝ (Fin N) × ℝ} (hq : q ∈ U) : timeDeriv F q = timeDeriv G q := by
  rw [timeDeriv_def, timeDeriv_def]
  have hev : (fun r ↦ F (q.1, r)) =ᶠ[𝓝 q.2] fun r ↦ G (q.1, r) :=
    (((continuous_const.prodMk continuous_id).continuousAt.eventually (hU.mem_nhds hq)).mono
      fun _ hr ↦ hFG hr)
  exact hev.deriv_eq

private lemma spatialLaplacian_eq_of_eqOn_open {N : ℕ} {F G : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin N) × ℝ)} (hU : IsOpen U) (hFG : EqOn F G U)
    {q : EuclideanSpace ℝ (Fin N) × ℝ} (hq : q ∈ U) :
    spatialLaplacian F q = spatialLaplacian G q := by
  rw [spatialLaplacian_def, spatialLaplacian_def]
  have hev : (fun y ↦ F (y, q.2)) =ᶠ[𝓝 q.1] fun y ↦ G (y, q.2) :=
    (((continuous_id.prodMk continuous_const).continuousAt.eventually (hU.mem_nhds hq)).mono
      fun _ hy ↦ hFG hy)
  exact (InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds

private lemma integratedWeak_lhs_eq {N : ℕ} {k μ pExp R : ℝ} {f : H1Space N} {g : L2Space N}
    {ε : ℝ} {T : WithTop ℝ} {u : ℝ → H1Space N} {ut : ℝ → L2Space N} (hk : k < 1)
    (hsol : IsEnergySolution N k μ pExp f g ε T u ut)
    (hsupp : HasCompactPropagation N k R T u) {t : ℝ} (ht : t ∈ timeInterval T)
    {Φ : 𝓓(timeSliceOpen N T, ℝ)} {U : Set (EuclideanSpace ℝ (Fin N) × ℝ)} (hU_open : IsOpen U)
    (hU_sub : closedBall (0 : EuclideanSpace ℝ (Fin N)) (scaleFun k t + R) ×ˢ Icc (1 : ℝ) t ⊆ U)
    (hΦ_eq : EqOn (Φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (spaceTimeWeight N k μ) U) :
    (∫ x : EuclideanSpace ℝ (Fin N), (ut t x * Φ (x, t) -
        TauCeti.W1p.value (u t) x * timeDeriv Φ (x, t) +
        (μ / t) * TauCeti.W1p.value (u t) x * Φ (x, t))) +
      (∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N), TauCeti.W1p.value (u s) x *
        (timeDeriv (timeDeriv Φ) (x, s) - s ^ (-2 * k) * spatialLaplacian Φ (x, s) -
          timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s))) =
      functionalV ut k μ t +
        (μ / t - deriv (besselWeight k μ) t / besselWeight k μ t) * functionalU u k μ t := by
  have ht1 : 1 ≤ t := (mem_timeInterval.mp ht).1
  have ht_pos : 0 < t := pos_of_mem_timeInterval ht
  have hρt_ne := besselWeight_ne_zero (μ := μ) hk ht_pos
  have hU_td : EqOn (timeDeriv (Φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ))
      (timeDeriv (spaceTimeWeight N k μ)) U :=
    fun q hq ↦ timeDeriv_eq_of_eqOn_open hU_open hΦ_eq hq
  have hfn : spaceTimeWeight N k μ = fun q ↦ spatialWeight N q.1 * besselWeight k μ q.2 :=
    funext (spaceTimeWeight_def N k μ)
  have hΦ_lhs1 : (∫ x : EuclideanSpace ℝ (Fin N), (ut t x * Φ (x, t) -
      TauCeti.W1p.value (u t) x * timeDeriv Φ (x, t) +
      (μ / t) * TauCeti.W1p.value (u t) x * Φ (x, t))) =
      functionalV ut k μ t +
        (μ / t - deriv (besselWeight k μ) t / besselWeight k μ t) * functionalU u k μ t := by
    have hae : (fun x : EuclideanSpace ℝ (Fin N) ↦
        ut t x * Φ (x, t) - TauCeti.W1p.value (u t) x * timeDeriv Φ (x, t) +
          (μ / t) * TauCeti.W1p.value (u t) x * Φ (x, t)) =ᵐ[volume]
        fun x ↦ ut t x * spaceTimeWeight N k μ (x, t) +
          (μ / t - deriv (besselWeight k μ) t / besselWeight k μ t) *
            (TauCeti.W1p.value (u t) x * spaceTimeWeight N k μ (x, t)) := by
      filter_upwards [(hasCompactPropagation_iff.mp hsupp) t ht,
        hsupp.ut_ae_eq_zero hsol ht] with x hxu hxv
      by_cases hxR : ‖x‖ ≤ scaleFun k t + R
      · have hmem : (x, t) ∈ U := hU_sub ⟨mem_closedBall_zero_iff.mpr hxR, ht1, le_rfl⟩
        have htdxt : timeDeriv Φ (x, t) =
            (deriv (besselWeight k μ) t / besselWeight k μ t) * spaceTimeWeight N k μ (x, t) := by
          rw [timeDeriv_eq_of_eqOn_open hU_open hΦ_eq hmem, hfn, timeDeriv_mul_fst_snd, ← hfn,
            spaceTimeWeight_def]; field_simp [hρt_ne]
        rw [hΦ_eq hmem, htdxt]; ring
      · rw [hxu (lt_of_not_ge hxR), hxv (lt_of_not_ge hxR)]; ring
    have hi_v := integrable_mul_spaceTimeWeight_of_memLp (k := k) (μ := μ) (t := t)
      (Lp.memLp (ut t)) (hsupp.ut_ae_eq_zero hsol ht)
    have hi_u := integrable_mul_spaceTimeWeight_of_memLp (k := k) (μ := μ) (t := t)
      (memLp_value_volume (u t)) ((hasCompactPropagation_iff.mp hsupp) t ht)
    rw [integral_congr_ae hae, integral_add hi_v (hi_u.const_mul _),
      integral_const_mul, ← functionalV_def, ← functionalU_def]
  have hΦ_lhs2 : (∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N),
      TauCeti.W1p.value (u s) x * (timeDeriv (timeDeriv Φ) (x, s) -
        s ^ (-2 * k) * spatialLaplacian Φ (x, s) -
        timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s))) = 0 := by
    have hzero : ∀ s ∈ uIcc (1 : ℝ) t, (∫ x : EuclideanSpace ℝ (Fin N),
        TauCeti.W1p.value (u s) x * (timeDeriv (timeDeriv Φ) (x, s) -
          s ^ (-2 * k) * spatialLaplacian Φ (x, s) -
          timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s))) = 0 := by
      intro s hs; rw [uIcc_of_le ht1] at hs
      have hsc_le := (strictMonoOn_scaleFun hk).monotoneOn (zero_lt_one.trans_le hs.1) ht_pos hs.2
      have hae0 : (fun x : EuclideanSpace ℝ (Fin N) ↦
          TauCeti.W1p.value (u s) x * (timeDeriv (timeDeriv Φ) (x, s) -
            s ^ (-2 * k) * spatialLaplacian Φ (x, s) -
            timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s))) =ᵐ[volume] 0 := by
        filter_upwards [(hasCompactPropagation_iff.mp hsupp) s (Icc_subset_timeInterval ht hs)]
          with x hxu
        by_cases hxR : ‖x‖ ≤ scaleFun k t + R
        · have hmem : (x, s) ∈ U := hU_sub ⟨mem_closedBall_zero_iff.mpr hxR, hs⟩
          have h3 : timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s) =
              timeDeriv (fun q ↦ (μ / q.2) * spaceTimeWeight N k μ q) (x, s) :=
            timeDeriv_eq_of_eqOn_open hU_open (fun q hq ↦ by simp [hΦ_eq hq]) hmem
          rw [timeDeriv_eq_of_eqOn_open hU_open hU_td hmem,
            spatialLaplacian_eq_of_eqOn_open hU_open hΦ_eq hmem, h3,
            pde_spaceTimeWeight hk x (zero_lt_one.trans_le hs.1), mul_zero, Pi.zero_apply]
        · have hgt : scaleFun k s + R < ‖x‖ := by linarith [lt_of_not_ge hxR]
          rw [hxu hgt, zero_mul, Pi.zero_apply]
      rw [integral_congr_ae hae0]; simp
    rw [intervalIntegral.integral_congr hzero]; simp
  linarith

private lemma integratedWeak_rhs_eq {N : ℕ} {k μ pExp R : ℝ} {f : H1Space N} {g : L2Space N}
    {ε : ℝ} {T : WithTop ℝ} {u : ℝ → H1Space N} {ut : ℝ → L2Space N}
    {utJoint : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hk : k < 1) (hp : 1 < pExp)
    (hsol : IsEnergySolution N k μ pExp f g ε T u ut)
    (hsupp : HasCompactPropagation N k R T u) {t : ℝ} (ht : t ∈ timeInterval T)
    (hut_ae : ∀ s ∈ timeInterval T, (fun x ↦ utJoint (x, s)) =ᵐ[volume] ut s)
    (hweak : WeakEq N k μ pExp g ε T u ut utJoint)
    {Φ : 𝓓(timeSliceOpen N T, ℝ)} {U : Set (EuclideanSpace ℝ (Fin N) × ℝ)} (hU_open : IsOpen U)
    (hU_sub : closedBall (0 : EuclideanSpace ℝ (Fin N)) (scaleFun k t + R) ×ˢ Icc (1 : ℝ) t ⊆ U)
    (hΦ_eq : EqOn (Φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (spaceTimeWeight N k μ) U) :
    IntervalIntegrable (nonlinWeightIntegral ut k μ pExp) volume 1 t ∧
      (∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N), |utJoint (x, s)| ^ pExp * Φ (x, s)) +
        ε * ∫ x : EuclideanSpace ℝ (Fin N), (-TauCeti.W1p.value f x * timeDeriv Φ (x, 1) +
          (μ * TauCeti.W1p.value f x + g x) * Φ (x, 1)) =
      (∫ s in (1 : ℝ)..t, nonlinWeightIntegral ut k μ pExp s) + ε * initDataConst N k μ f g := by
  have ht1 : 1 ≤ t := (mem_timeInterval.mp ht).1
  have ht_pos : 0 < t := pos_of_mem_timeInterval ht
  have hρ1_ne := besselWeight_ne_zero (μ := μ) hk zero_lt_one
  let R' : ℝ := scaleFun k t + R
  let wClamp : EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun q ↦ spatialWeight N q.1 * besselWeight k μ (max 1 q.2)
  have hfubini := HasCompactPropagation.nonlin_mul_weight_fubini hp hk hut_ae
    (fun s hs ↦ hsupp.ut_ae_eq_zero hsol hs) le_rfl ht1 (mem_timeInterval.mp ht).2
    (IsEnergySolution.integrableOn_utJoint_rpow hweak (isCompact_closedBall 0 R') le_rfl ht1
      (mem_timeInterval.mp ht).2) (continuous_spaceTimeWeight_clamp (N := N) (μ := μ) hk)
  refine ⟨hfubini.2.2.1.congr_uIoo fun s hs ↦ ?_, ?_⟩
  · rw [uIoo, min_eq_left ht1, max_eq_right ht1] at hs; rw [nonlinWeightIntegral_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp [max_eq_right hs.1.le, spaceTimeWeight_def])
  have hΦ_rhs1 : (∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N),
      |utJoint (x, s)| ^ pExp * Φ (x, s)) =
      ∫ s in (1 : ℝ)..t, nonlinWeightIntegral ut k μ pExp s := by
    have hp0 : pExp ≠ 0 := by linarith
    have heq_joint : (∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N),
        |utJoint (x, s)| ^ pExp * Φ (x, s)) =
        ∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N),
          |utJoint (x, s)| ^ pExp * wClamp (x, s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht1] at hs
      have hsT : s ∈ timeInterval T := Icc_subset_timeInterval ht hs
      have hsc_le := (strictMonoOn_scaleFun hk).monotoneOn (zero_lt_one.trans_le hs.1) ht_pos hs.2
      refine integral_congr_ae ?_
      filter_upwards [hut_ae s hsT, hsupp.ut_ae_eq_zero hsol hsT] with x hxj hxv
      by_cases hxR : ‖x‖ ≤ R'
      · have hmem : (x, s) ∈ U := hU_sub ⟨mem_closedBall_zero_iff.mpr hxR, hs⟩
        rw [hΦ_eq hmem, spaceTimeWeight_def]; dsimp only [wClamp]; rw [max_eq_right hs.1]
      · have hgt : scaleFun k s + R < ‖x‖ := by
          have hlt : R' < ‖x‖ := lt_of_not_ge hxR; dsimp [R'] at hlt; linarith
        simp [hxj.trans (hxv hgt), Real.zero_rpow hp0]
    rw [heq_joint, ← hfubini.2.2.2]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht1] at hs; rw [nonlinWeightIntegral_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [spaceTimeWeight_def, max_eq_right hs.1])
  have hΦ_rhs2 : ε * ∫ x : EuclideanSpace ℝ (Fin N),
      (-TauCeti.W1p.value f x * timeDeriv Φ (x, 1) +
        (μ * TauCeti.W1p.value f x + g x) * Φ (x, 1)) = ε * initDataConst N k μ f g := by
    by_cases hε0 : ε = 0
    · simp [hε0]
    have h1T : (1 : ℝ) ∈ timeInterval T := one_mem_timeInterval hsol.one_lt_T
    have hut1_val : (ut 1 : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume] fun x ↦ ε * g x := by
      rw [hsol.ut_one]; exact Lp.coeFn_smul ε g
    have hsc1_le := (strictMonoOn_scaleFun hk).monotoneOn zero_lt_one ht_pos ht1
    have hfg_supp1 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
        scaleFun k 1 + R < ‖x‖ → TauCeti.W1p.value f x = 0 ∧ g x = 0 := by
      filter_upwards [(hasCompactPropagation_iff.mp hsupp) 1 h1T, u_one_value_ae hsol,
        hsupp.ut_ae_eq_zero hsol h1T, hut1_val] with x hxu hxv hyu hyv hgt
      exact ⟨(mul_eq_zero.mp (hxv ▸ hxu hgt)).resolve_left hε0,
        (mul_eq_zero.mp (hyv ▸ hyu hgt)).resolve_left hε0⟩
    have hfn : spaceTimeWeight N k μ = fun q ↦ spatialWeight N q.1 * besselWeight k μ q.2 :=
      funext (spaceTimeWeight_def N k μ)
    have hae_fg : (fun x : EuclideanSpace ℝ (Fin N) ↦
        -TauCeti.W1p.value f x * timeDeriv Φ (x, 1) +
          (μ * TauCeti.W1p.value f x + g x) * Φ (x, 1)) =ᵐ[volume]
        fun x ↦ besselWeight k μ 1 *
          (((μ - deriv (besselWeight k μ) 1 / besselWeight k μ 1) *
            TauCeti.W1p.value f x + g x) * spatialWeight N x) := by
      filter_upwards [hfg_supp1] with x hfg
      by_cases hxR : ‖x‖ ≤ R'
      · have hmem : (x, (1 : ℝ)) ∈ U := hU_sub ⟨mem_closedBall_zero_iff.mpr hxR, le_rfl, ht1⟩
        have htdx1 : timeDeriv Φ (x, 1) = spatialWeight N x * deriv (besselWeight k μ) 1 := by
          rw [timeDeriv_eq_of_eqOn_open hU_open hΦ_eq hmem, hfn, timeDeriv_mul_fst_snd]
        rw [hΦ_eq hmem, spaceTimeWeight_def, htdx1]; field_simp [hρ1_ne]; ring
      · have hgt : scaleFun k 1 + R < ‖x‖ := by
          have hlt : R' < ‖x‖ := lt_of_not_ge hxR; dsimp [R'] at hlt; linarith
        rw [(hfg hgt).1, (hfg hgt).2]; ring
    congr 1; rw [integral_congr_ae hae_fg, integral_const_mul, initDataConst_def]
  linarith

/-- **Weak-formulation reduction**:
For an energy solution `(u, u_t)` with finite-speed propagation in `closedBall 0 (φ_k(t) + R)`,
the weighted nonlinear integral `∫ |u_t|^p ψ` is interval integrable on `[1, t]` and
`𝓥(t) + (μ / t - ρ'(t) / ρ(t)) 𝓤(t) = ∫_1^t ∫ |u_t|^p ψ + ε C(f, g)`. -/
theorem IsEnergySolution.functionalV_add_mul_functionalU_eq {N : ℕ}
    {k μ pExp R : ℝ} {f : H1Space N} {g : L2Space N} {ε : ℝ} {T : WithTop ℝ}
    {u : ℝ → H1Space N} {ut : ℝ → L2Space N} (hk : k < 1) (hp : 1 < pExp)
    (hsol : IsEnergySolution N k μ pExp f g ε T u ut)
    (hsupp : HasCompactPropagation N k R T u) {t : ℝ} (ht : t ∈ timeInterval T) :
    IntervalIntegrable (nonlinWeightIntegral ut k μ pExp) volume 1 t ∧
      functionalV ut k μ t + (μ / t - deriv (besselWeight k μ) t / besselWeight k μ t) *
        functionalU u k μ t =
      (∫ s in (1 : ℝ)..t, nonlinWeightIntegral ut k μ pExp s) + ε * initDataConst N k μ f g := by
  obtain ⟨utJoint, _, hut_ae, _, hweak⟩ := hsol.exists_utJoint
  obtain ⟨Φ, U, hU_open, hU_sub, hΦ_eq⟩ :=
    exists_spaceTimeWeight_cutoff (N := N) (μ := μ) (R := R) hk ht
  have hlhs := integratedWeak_lhs_eq hk hsol hsupp ht hU_open hU_sub hΦ_eq
  have hrhs := integratedWeak_rhs_eq hk hp hsol hsupp ht hut_ae hweak hU_open hU_sub hΦ_eq
  have hweq := (integratedWeakEq_iff.mp (hsol.integratedWeakEq hweak)) Φ t ht
  exact ⟨hrhs.1, by linarith⟩

/-! ### `C¹` derivative of `𝓤(t)` and lower bound for `𝓤(t)` -/

private lemma integral_mul_spaceTimeWeight_eq_inner {N : ℕ} {k μ R : ℝ} (hk : k < 1)
    {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (hsb : s ≤ b)
    {w : L2Space N} (hw : ∀ᵐ x ∂volume, scaleFun k s + R < ‖x‖ → w x = 0)
    {φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ)}
    (hφ : EqOn (φ : EuclideanSpace ℝ (Fin N) → ℝ) (spatialWeight N)
      (closedBall 0 (scaleFun k b + R))) :
    ∫ x : EuclideanSpace ℝ (Fin N), w x * spaceTimeWeight N k μ (x, s) =
      besselWeight k μ s * ⟪w, TestFunction.ambientToLp 2 volume φ⟫_ℝ := by
  have hsc_le := (strictMonoOn_scaleFun hk).monotoneOn hs hb hsb
  rw [TestFunction.inner_ambientToLp, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hw] with x hx0; simp only [RCLike.inner_apply, conj_trivial]
  by_cases hx : ‖x‖ ≤ scaleFun k b + R
  · rw [hφ (mem_closedBall_zero_iff.mpr hx), spaceTimeWeight_def]; ring
  · have hgt : scaleFun k s + R < ‖x‖ := by
      have hlt : scaleFun k b + R < ‖x‖ := lt_of_not_ge hx; linarith
    rw [hx0 hgt, zero_mul, mul_zero, mul_zero]

private lemma functionalU_eq_besselWeight_mul_inner {N : ℕ} {k μ R : ℝ} {T : WithTop ℝ}
    {u : ℝ → H1Space N} (hk : k < 1) (hsupp : HasCompactPropagation N k R T u)
    {b : ℝ} (hb : b ∈ timeInterval T) {φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ)}
    (hφ : EqOn (φ : EuclideanSpace ℝ (Fin N) → ℝ) (spatialWeight N)
      (closedBall 0 (scaleFun k b + R))) {s : ℝ} (hs : s ∈ timeInterval T) (hsb : s ≤ b) :
    functionalU u k μ s =
      besselWeight k μ s * ⟪h1ValueToL2 N (u s), TestFunction.ambientToLp 2 volume φ⟫_ℝ := by
  have hw : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      scaleFun k s + R < ‖x‖ → (h1ValueToL2 N (u s)) x = 0 := by
    filter_upwards [h1ValueToL2_apply_ae (u s), (hasCompactPropagation_iff.mp hsupp) s hs]
      with x hxu hx0 hgt; rw [hxu, hx0 hgt]
  rw [← integral_mul_spaceTimeWeight_eq_inner hk (pos_of_mem_timeInterval hb)
    (pos_of_mem_timeInterval hs) hsb hw hφ, functionalU_def]
  exact integral_congr_ae ((h1ValueToL2_apply_ae (u s)).mono fun x hxu ↦ by
    dsimp only; rw [← hxu])

/-- Time derivative of `𝓤(t)`: `𝓤'(t) = 𝓥(t) + (ρ'(t) / ρ(t)) 𝓤(t)` within `[1, T)`. -/
theorem HasCompactPropagation.hasDerivWithinAt_functionalU {N : ℕ} {k μ pExp R : ℝ}
    {f : H1Space N} {g : L2Space N} {ε : ℝ} {T : WithTop ℝ}
    {u : ℝ → H1Space N} {ut : ℝ → L2Space N} (hk : k < 1)
    (hsol : IsEnergySolution N k μ pExp f g ε T u ut)
    (hsupp : HasCompactPropagation N k R T u) {t : ℝ} (ht : t ∈ timeInterval T) :
    HasDerivWithinAt (functionalU u k μ) (functionalV ut k μ t +
      (deriv (besselWeight k μ) t / besselWeight k μ t) * functionalU u k μ t)
      (timeInterval T) t := by
  obtain ⟨b, hbT, htb⟩ := exists_gt_mem_timeInterval ht
  obtain ⟨φ, U, _, hU_sub, hφ_eq⟩ := exists_spatialWeight_cutoff N (scaleFun k b + R)
  have hφ_ball : EqOn (φ : EuclideanSpace ℝ (Fin N) → ℝ) (spatialWeight N)
      (closedBall 0 (scaleFun k b + R)) := fun x hx ↦ hφ_eq (hU_sub hx)
  let lφ : L2Space N := TestFunction.ambientToLp 2 volume φ
  let F : ℝ → ℝ := fun s ↦ besselWeight k μ s * ⟪h1ValueToL2 N (u s), lφ⟫_ℝ
  have ht_pos : 0 < t := pos_of_mem_timeInterval ht
  have hρ_deriv := (differentiableAt_besselWeight (μ := μ) hk ht_pos).hasDerivAt.hasDerivWithinAt
    (s := timeInterval T)
  have hu_deriv : HasDerivWithinAt (fun s ↦ ⟪h1ValueToL2 N (u s), lφ⟫_ℝ)
      ⟪ut t, lφ⟫_ℝ (timeInterval T) t := by
    simpa using (hsol.hasDerivWithinAt ht).inner ℝ (hasDerivWithinAt_const t (timeInterval T) lφ)
  have hev_eq : F =ᶠ[𝓝[timeInterval T] t] functionalU u k μ := by
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [isOpen_Iio.mem_nhds (mem_Iio.mpr htb)] with s hsb hsT
    exact (functionalU_eq_besselWeight_mul_inner hk hsupp hbT hφ_ball hsT hsb.le).symm
  have hFt : F t = functionalU u k μ t :=
    (functionalU_eq_besselWeight_mul_inner hk hsupp hbT hφ_ball ht htb.le).symm
  refine ((hρ_deriv.mul hu_deriv).congr_of_eventuallyEq hev_eq.symm hFt.symm).congr_deriv ?_
  have hVt : besselWeight k μ t * ⟪ut t, lφ⟫_ℝ = functionalV ut k μ t := by
    rw [functionalV_def, integral_mul_spaceTimeWeight_eq_inner hk (pos_of_mem_timeInterval hbT)
      ht_pos htb.le (hsupp.ut_ae_eq_zero hsol ht) hφ_ball]
  have hUt : besselWeight k μ t * ⟪h1ValueToL2 N (u t), lφ⟫_ℝ = functionalU u k μ t := hFt
  rw [hVt, ← hUt]; field_simp [besselWeight_ne_zero hk ht_pos]; ring

/-- Differential equation for `𝓤(t)`:
`𝓤'(t) = ∫_1^t ∫ |u_t|^p ψ + ε C(f, g) - Γ(t) 𝓤(t)` within `[1, T)`. -/
theorem IsEnergySolution.hasDerivWithinAt_functionalU_add_eq {N : ℕ}
    {k μ pExp R : ℝ} {f : H1Space N} {g : L2Space N} {ε : ℝ} {T : WithTop ℝ}
    {u : ℝ → H1Space N} {ut : ℝ → L2Space N} (hk : k < 1) (hp : 1 < pExp)
    (hsol : IsEnergySolution N k μ pExp f g ε T u ut)
    (hsupp : HasCompactPropagation N k R T u) {t : ℝ} (ht : t ∈ timeInterval T) :
    HasDerivWithinAt (functionalU u k μ)
      ((∫ s in (1 : ℝ)..t, nonlinWeightIntegral ut k μ pExp s) +
        ε * initDataConst N k μ f g - dampingMultiplier k μ t * functionalU u k μ t)
      (timeInterval T) t := by
  have heq := (hsol.functionalV_add_mul_functionalU_eq hk hp hsupp ht).2
  refine (hsupp.hasDerivWithinAt_functionalU hk hsol ht).congr_deriv ?_
  rw [dampingMultiplier_def]; linear_combination heq

private lemma continuousOn_functionalV {N : ℕ} {k μ pExp R : ℝ} {f : H1Space N}
    {g : L2Space N} {ε : ℝ} {T : WithTop ℝ} {u : ℝ → H1Space N} {ut : ℝ → L2Space N}
    (hk : k < 1) (hsol : IsEnergySolution N k μ pExp f g ε T u ut)
    (hsupp : HasCompactPropagation N k R T u) :
    ContinuousOn (functionalV ut k μ) (timeInterval T) := by
  intro t ht
  obtain ⟨b, hbT, htb⟩ := exists_gt_mem_timeInterval ht
  obtain ⟨φ, U, _, hU_sub, hφ_eq⟩ := exists_spatialWeight_cutoff N (scaleFun k b + R)
  have hφ_ball : EqOn (φ : EuclideanSpace ℝ (Fin N) → ℝ) (spatialWeight N)
      (closedBall 0 (scaleFun k b + R)) := fun x hx ↦ hφ_eq (hU_sub hx)
  let lφ : L2Space N := TestFunction.ambientToLp 2 volume φ
  let F : ℝ → ℝ := fun s ↦ besselWeight k μ s * ⟪ut s, lφ⟫_ℝ
  have hF_cont : ContinuousWithinAt F (timeInterval T) t :=
    ((continuousOn_besselWeight_Ioi hk).continuousAt
      (isOpen_Ioi.mem_nhds (pos_of_mem_timeInterval ht)) |>.continuousWithinAt).mul
      ((hsol.continuousOn_ut t ht).inner continuousWithinAt_const)
  have hev : F =ᶠ[𝓝[timeInterval T] t] functionalV ut k μ := by
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [isOpen_Iio.mem_nhds (mem_Iio.mpr htb)] with s hsb hsT
    rw [functionalV_def, integral_mul_spaceTimeWeight_eq_inner hk (pos_of_mem_timeInterval hbT)
      (pos_of_mem_timeInterval hsT) hsb.le (hsupp.ut_ae_eq_zero hsol hsT) hφ_ball]
  have hFt : F t = functionalV ut k μ t := by
    rw [functionalV_def, integral_mul_spaceTimeWeight_eq_inner hk (pos_of_mem_timeInterval hbT)
      (pos_of_mem_timeInterval ht) htb.le (hsupp.ut_ae_eq_zero hsol ht) hφ_ball]
  exact hF_cont.congr_of_eventuallyEq hev.symm hFt.symm

private lemma functionalU_lowerBound_integral {N : ℕ}
    {k μ pExp R : ℝ} {f : H1Space N} {g : L2Space N} {ε : ℝ} {T : WithTop ℝ}
    {u : ℝ → H1Space N} {ut : ℝ → L2Space N} (hk : k < 1) (hp : 1 < pExp)
    (hε : 0 ≤ ε)
    (hf_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value f x)
    (hsol : IsEnergySolution N k μ pExp f g ε T u ut)
    (hsupp : HasCompactPropagation N k R T u) {t : ℝ} (ht : t ∈ timeInterval T) :
    ε * initDataConst N k μ f g * ((besselWeight k μ t) ^ 2 / t ^ μ) *
        (∫ s in (1 : ℝ)..t, s ^ μ / (besselWeight k μ s) ^ 2) ≤
      functionalU u k μ t := by
  have ht1 : 1 ≤ t := (mem_timeInterval.mp ht).1
  have ht_pos : 0 < t := pos_of_mem_timeInterval ht
  let w : ℝ → ℝ := fun s ↦ s ^ μ / (besselWeight k μ s) ^ 2
  have hw_cont : ContinuousOn w (Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne').div
      ((continuousOn_besselWeight_Ioi hk).pow 2) fun s hs ↦
      pow_ne_zero 2 (besselWeight_ne_zero hk (mem_Ioi.mp hs))
  have hw_pos : ∀ s, 0 < s → 0 < w s := fun s hs ↦
    div_pos (Real.rpow_pos_of_pos hs μ) (pow_pos (besselWeight_pos hk hs) 2)
  have hw_deriv : ∀ s, 0 < s → HasDerivAt w (w s * dampingMultiplier k μ s) s := by
    intro s hs
    have hd := (differentiableAt_besselWeight (μ := μ) hk hs).hasDerivAt
    have h2 : HasDerivAt (fun r : ℝ ↦ (besselWeight k μ r) ^ 2)
        (2 * besselWeight k μ s * deriv (besselWeight k μ) s) s :=
      ((hd.mul hd).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ sq _)).congr_deriv (by ring)
    refine ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).div h2
      (pow_ne_zero 2 (besselWeight_ne_zero hk hs))).congr_deriv ?_
    rw [show s ^ (μ - 1) = s ^ μ * s⁻¹ by rw [Real.rpow_sub hs, Real.rpow_one, div_eq_mul_inv],
      dampingMultiplier_def]
    dsimp only [w]; field_simp [hs.ne', besselWeight_ne_zero hk hs]
  let H : ℝ → ℝ := fun s ↦ w s * functionalU u k μ s -
    ε * initDataConst N k μ f g * ∫ τ in (1 : ℝ)..s, w τ
  have hH_deriv : ∀ s ∈ Icc (1 : ℝ) t, HasDerivWithinAt H
      (w s * ∫ τ in (1 : ℝ)..s, nonlinWeightIntegral ut k μ pExp τ) (Icc 1 t) s := by
    intro s hs; have hs_pos : 0 < s := zero_lt_one.trans_le hs.1
    have hU_d := (hsol.hasDerivWithinAt_functionalU_add_eq hk hp hsupp
      (Icc_subset_timeInterval ht hs)).mono (Icc_subset_timeInterval ht)
    have hI_int : IntervalIntegrable w volume 1 s :=
      (hw_cont.mono fun τ hτ ↦ zero_lt_one.trans_le (mem_Icc.mp hτ).1).intervalIntegrable_of_Icc
        hs.1
    have hI_d := (intervalIntegral.integral_hasDerivAt_right hI_int
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hw_cont s hs_pos)
      (hw_cont.continuousAt (isOpen_Ioi.mem_nhds hs_pos))).hasDerivWithinAt (s := Icc 1 t)
    exact (((hw_deriv s hs_pos).hasDerivWithinAt.mul hU_d).sub
      (hI_d.const_mul (ε * initDataConst N k μ f g))).congr_deriv (by ring)
  have hH_mono : MonotoneOn H (Icc 1 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 t)
      (fun s hs ↦ (hH_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hH_deriv s (interior_subset hs)).mono interior_subset) fun s hs ↦ ?_
    have hs_icc : s ∈ Icc (1 : ℝ) t := interior_subset hs
    exact mul_nonneg (hw_pos s (zero_lt_one.trans_le hs_icc.1)).le
      (intervalIntegral.integral_nonneg hs_icc.1 fun τ hτ ↦
        nonlinWeightIntegral_nonneg ut hk (zero_lt_one.trans_le hτ.1))
  have hH1_nn : 0 ≤ H 1 := by
    dsimp [H]; rw [intervalIntegral.integral_same, mul_zero, sub_zero]
    exact mul_nonneg (hw_pos 1 zero_lt_one).le (functionalU_one_nonneg hk hsol hε hf_nonneg)
  have hHt_nn := hH1_nn.trans (hH_mono (left_mem_Icc.mpr ht1) (right_mem_Icc.mpr ht1) ht1)
  have hwt_pos := hw_pos t ht_pos
  have hdiv := div_le_div_of_nonneg_right
    (show ε * initDataConst N k μ f g * ∫ τ in (1 : ℝ)..t, w τ ≤ w t * functionalU u k μ t by
      dsimp [H] at hHt_nn; linarith) hwt_pos.le
  rw [mul_div_cancel_left₀ _ hwt_pos.ne'] at hdiv
  refine le_trans (le_of_eq ?_) hdiv
  dsimp [w]; field_simp [(Real.rpow_pos_of_pos ht_pos μ).ne', besselWeight_ne_zero hk ht_pos]

private lemma functionalU_nonneg {N : ℕ} (hN : 1 ≤ N)
    {k μ pExp R : ℝ} {f : H1Space N} {g : L2Space N} {ε : ℝ} {T : WithTop ℝ}
    {u : ℝ → H1Space N} {ut : ℝ → L2Space N} (hk : k < 1) (hp : 1 < pExp)
    (hε : 0 ≤ ε)
    (hf_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value f x)
    (hg_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), 0 ≤ g x)
    (hf_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      R < ‖x‖ → TauCeti.W1p.value f x = 0)
    (hg_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), R < ‖x‖ → g x = 0)
    (hsol : IsEnergySolution N k μ pExp f g ε T u ut)
    (hsupp : HasCompactPropagation N k R T u) {t : ℝ} (ht : t ∈ timeInterval T) :
    0 ≤ functionalU u k μ t := by
  have hC_nn := initDataConst_nonneg (μ := μ) hN hk hf_nonneg hg_nonneg hf_supp hg_supp
  have hint_nn : 0 ≤ ∫ s in (1 : ℝ)..t, s ^ μ / (besselWeight k μ s) ^ 2 :=
    intervalIntegral.integral_nonneg (mem_timeInterval.mp ht).1 fun s hs ↦
      div_nonneg (Real.rpow_nonneg (zero_lt_one.trans_le hs.1).le μ) (sq_nonneg _)
  exact (mul_nonneg (mul_nonneg (mul_nonneg hε hC_nn) (div_nonneg (sq_nonneg _)
    (Real.rpow_nonneg (pos_of_mem_timeInterval ht).le μ))) hint_nn).trans
    (functionalU_lowerBound_integral hk hp hε hf_nonneg hsol hsupp ht)

private lemma exp_scaleFun_weighted_integral_lower {k c A F t T₀ : ℝ}
    (hk : k < 1) (hc : 0 < c) (hA : 0 ≤ A) (hT0 : 0 < T₀) (ht : T₀ ≤ t)
    {G : ℝ → ℝ} (hG : ContinuousOn G (Icc (t / 2) t))
    (hpt : ∀ s ∈ Icc (t / 2) t,
      A * Real.exp (-c * scaleFun k t) * (s ^ (-k) * Real.exp (c * scaleFun k s)) ≤ F * G s) :
    A * c⁻¹ * (1 - Real.exp (-c * (scaleFun k T₀ - scaleFun k (T₀ / 2)))) ≤
      F * ∫ s in (t / 2)..t, G s := by
  have ht_pos : 0 < t := hT0.trans_le ht
  have hhalf_le : t / 2 ≤ t := by linarith
  have h1k : 0 < 1 - k := sub_pos.mpr hk
  have hsub_mono : scaleFun k T₀ - scaleFun k (T₀ / 2) ≤ scaleFun k t - scaleFun k (t / 2) := by
    have hfac : ∀ r : ℝ, 0 < r →
        scaleFun k r - scaleFun k (r / 2) = ((1 - (2 : ℝ) ^ (k - 1)) / (1 - k)) * r ^ (1 - k) :=
      fun r hr ↦ by
        rw [scaleFun_def, scaleFun_def, div_eq_mul_inv r 2,
          Real.mul_rpow hr.le (inv_nonneg.mpr zero_le_two), Real.inv_rpow zero_le_two,
          ← Real.rpow_neg zero_le_two, neg_sub]; ring
    have h2k : (2 : ℝ) ^ (k - 1) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (sub_neg.mpr hk)
    rw [hfac T₀ hT0, hfac t ht_pos]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT0.le ht h1k.le)
      (div_nonneg (sub_nonneg.mpr h2k.le) h1k.le)
  have hg_cont : ContinuousOn (fun s ↦ s ^ (-k) * Real.exp (c * scaleFun k s)) (Icc (t / 2) t) :=
    (ContinuousOn.rpow_const continuousOn_id fun s hs ↦
      Or.inl ((half_pos ht_pos).trans_le (mem_Icc.mp hs).1).ne').mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        ((continuousOn_scaleFun k).mono fun s hs ↦
          (half_pos ht_pos).trans_le (mem_Icc.mp hs).1)))
  have hint_g : ∫ s in (t / 2)..t, s ^ (-k) * Real.exp (c * scaleFun k s) =
      c⁻¹ * (Real.exp (c * scaleFun k t) - Real.exp (c * scaleFun k (t / 2))) := by
    have hd : ∀ s ∈ uIcc (t / 2) t, HasDerivAt (fun r ↦ c⁻¹ * Real.exp (c * scaleFun k r))
        (s ^ (-k) * Real.exp (c * scaleFun k s)) s := fun s hs ↦ by
      rw [uIcc_of_le hhalf_le] at hs
      exact (((hasDerivAt_scaleFun hk.ne ((half_pos ht_pos).trans_le hs.1)).const_mul c)
        |>.exp.const_mul c⁻¹).congr_deriv (by field_simp [hc.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hg_cont.intervalIntegrable_of_Icc hhalf_le)]; ring
  have hint_le : A * Real.exp (-c * scaleFun k t) *
      ∫ s in (t / 2)..t, s ^ (-k) * Real.exp (c * scaleFun k s) ≤ F * ∫ s in (t / 2)..t, G s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hhalf_le
      ((hg_cont.const_mul _).intervalIntegrable_of_Icc hhalf_le)
      ((hG.const_mul F).intervalIntegrable_of_Icc hhalf_le) hpt
  have hexp_eq : A * Real.exp (-c * scaleFun k t) *
      ∫ s in (t / 2)..t, s ^ (-k) * Real.exp (c * scaleFun k s) =
      A * c⁻¹ * (1 - Real.exp (-c * (scaleFun k t - scaleFun k (t / 2)))) := by
    rw [hint_g, mul_assoc A, mul_left_comm (Real.exp _), mul_sub, ← Real.exp_add, ← Real.exp_add,
      show -c * scaleFun k t + c * scaleFun k t = 0 by ring, Real.exp_zero,
      show -c * scaleFun k t + c * scaleFun k (t / 2) = -c * (scaleFun k t - scaleFun k (t / 2)) by
        ring]; ring
  have h1exp : 1 - Real.exp (-c * (scaleFun k T₀ - scaleFun k (T₀ / 2))) ≤
      1 - Real.exp (-c * (scaleFun k t - scaleFun k (t / 2))) := by
    linarith [Real.exp_le_exp.mpr (by nlinarith :
      -c * (scaleFun k t - scaleFun k (t / 2)) ≤ -c * (scaleFun k T₀ - scaleFun k (T₀ / 2)))]
  exact (mul_le_mul_of_nonneg_left h1exp (mul_nonneg hA (inv_nonneg.mpr hc.le))).trans
    (hexp_eq ▸ hint_le)

private lemma besselWeight_sq_div_rpow_eq {k μ r : ℝ} (hk : k < 1) (hr : 0 < r) :
    (besselWeight k μ r) ^ 2 / r ^ μ = (1 - k) * r ^ k *
      (scaleFun k r * (Real.besselK (besselOrder k μ) (scaleFun k r)) ^ 2) := by
  rw [besselWeight_def, mul_pow, scaleFun_def]
  have h1 : (r ^ ((1 + μ) / 2)) ^ 2 = r ^ (1 + μ) := by
    rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul hr.le]; ring_nf
  have h2 : r ^ (1 + μ) = r ^ μ * (r ^ k * r ^ (1 - k)) := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
  rw [h1, h2]; field_simp [(Real.rpow_pos_of_pos hr μ).ne', (sub_pos.mpr hk).ne']

private lemma besselWeight_sq_ratio_lower {k μ s t : ℝ} (hk : k < 1) (hs : 0 < s) (ht : 0 < t)
    (hbt : scaleFun k t * (Real.besselK (besselOrder k μ) (scaleFun k t)) ^ 2 >
      Real.pi / 4 * Real.exp (-2 * scaleFun k t))
    (hbs : (scaleFun k s)⁻¹ * (Real.besselK (besselOrder k μ) (scaleFun k s)) ^ (-2 : ℤ) >
      Real.pi⁻¹ * Real.exp (2 * scaleFun k s)) :
    (1 / 4 : ℝ) * t ^ k * Real.exp (-2 * scaleFun k t) * (s ^ (-k) * Real.exp (2 * scaleFun k s)) ≤
      ((besselWeight k μ t) ^ 2 / t ^ μ) * (s ^ μ / (besselWeight k μ s) ^ 2) := by
  have h1k : 0 < 1 - k := sub_pos.mpr hk
  have hs_eq : s ^ μ / (besselWeight k μ s) ^ 2 = (1 - k)⁻¹ * s ^ (-k) *
      ((scaleFun k s)⁻¹ * (Real.besselK (besselOrder k μ) (scaleFun k s)) ^ (-2 : ℤ)) := by
    rw [← inv_div, besselWeight_sq_div_rpow_eq hk hs, mul_inv, mul_inv,
      ← Real.rpow_neg hs.le k, mul_inv, zpow_neg, zpow_two]; ring
  rw [besselWeight_sq_div_rpow_eq hk ht, hs_eq]
  have hlt := mul_le_mul_of_nonneg_left hbt.le (mul_nonneg h1k.le (Real.rpow_nonneg ht.le k))
  have hls := mul_le_mul_of_nonneg_left hbs.le (mul_nonneg (inv_nonneg.mpr h1k.le)
    (Real.rpow_nonneg hs.le (-k)))
  have hprod := mul_le_mul hlt hls
    (mul_nonneg (mul_nonneg (inv_nonneg.mpr h1k.le) (Real.rpow_nonneg hs.le (-k))) (by positivity))
    (mul_nonneg (mul_nonneg h1k.le (Real.rpow_nonneg ht.le k))
      (mul_nonneg (scaleFun_pos hk ht).le (sq_nonneg _)))
  have hpi : (1 - k) * (1 - k)⁻¹ = 1 ∧ Real.pi * Real.pi⁻¹ = 1 :=
    ⟨mul_inv_cancel₀ h1k.ne', mul_inv_cancel₀ Real.pi_ne_zero⟩
  calc (1 / 4 : ℝ) * t ^ k * Real.exp (-2 * scaleFun k t) *
        (s ^ (-k) * Real.exp (2 * scaleFun k s)) =
        ((1 - k) * t ^ k * (Real.pi / 4 * Real.exp (-2 * scaleFun k t))) *
          ((1 - k)⁻¹ * s ^ (-k) * (Real.pi⁻¹ * Real.exp (2 * scaleFun k s))) := by
          calc _ = ((1 - k) * (1 - k)⁻¹) * (Real.pi * Real.pi⁻¹) * (1 / 4 : ℝ) * t ^ k *
                Real.exp (-2 * scaleFun k t) * (s ^ (-k) * Real.exp (2 * scaleFun k s)) := by
                rw [hpi.1, hpi.2]; ring
            _ = _ := by ring
    _ ≤ _ := hprod

/-- Large-time coercivity lower bound for `𝓤(t)`: for `1 ≤ N`, `k < 1`, `1 < p`, there exist
`T₀ > 2` and `κ > 0` depending only on `k, μ` such that for any nonnegative Cauchy data `(f, g)`
supported in `closedBall 0 R`, any `ε > 0`, and any energy solution `(u, u_t)` with finite-speed
propagation, `κ C(f, g) ε t^k ≤ 𝓤(t)` for all `t ∈ [1, T)` with `t ≥ T₀`. -/
theorem IsEnergySolution.exists_functionalU_lowerBound {N : ℕ} (hN : 1 ≤ N)
    {k μ pExp R : ℝ} (hk1 : k < 1) (hp : 1 < pExp) :
    ∃ T₀ : ℝ, 2 < T₀ ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ (f : H1Space N) (g : L2Space N),
        (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), 0 ≤ TauCeti.W1p.value f x) →
        (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), 0 ≤ g x) →
        (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
          R < ‖x‖ → TauCeti.W1p.value f x = 0) →
        (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), R < ‖x‖ → g x = 0) →
        ∀ (ε : ℝ), 0 < ε → ∀ (T : WithTop ℝ) (u : ℝ → H1Space N) (ut : ℝ → L2Space N),
          IsEnergySolution N k μ pExp f g ε T u ut → HasCompactPropagation N k R T u →
          ∀ t ∈ timeInterval T, T₀ ≤ t →
            (κ * initDataConst N k μ f g) * ε * t ^ k ≤ functionalU u k μ t := by
  obtain ⟨T₀, hT0, hbd⟩ := exists_besselWeight_largeTime_double_bounds (μ := μ) hk1
  have hT0_pos : 0 < T₀ := zero_lt_two.trans hT0
  let κ : ℝ := (1 / 8 : ℝ) * (1 - Real.exp (-2 * (scaleFun k T₀ - scaleFun k (T₀ / 2))))
  have hdiff0 := sub_pos.mpr ((strictMonoOn_scaleFun hk1) (half_pos hT0_pos) hT0_pos
    (half_lt_self hT0_pos))
  have hκ_pos : 0 < κ := by
    have hexp := Real.exp_lt_one_iff.mpr
      (by linarith : -2 * (scaleFun k T₀ - scaleFun k (T₀ / 2)) < 0)
    dsimp [κ]; linarith
  refine ⟨T₀, hT0, κ, hκ_pos, fun f g hf_nn hg_nn hf_sp hg_sp ε hε T u ut hsol hsupp t ht
      htT0 ↦ ?_⟩
  have hC_nn := initDataConst_nonneg (μ := μ) hN hk1 hf_nn hg_nn hf_sp hg_sp
  have ht_pos : 0 < t := hT0_pos.trans_le htT0
  let w : ℝ → ℝ := fun s ↦ s ^ μ / (besselWeight k μ s) ^ 2
  have hw_cont : ContinuousOn w (Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne').div
      ((continuousOn_besselWeight_Ioi hk1).pow 2) fun s hs ↦
      pow_ne_zero 2 (besselWeight_ne_zero hk1 (mem_Ioi.mp hs))
  have hmono_int : ∫ s in (t / 2)..t, w s ≤ ∫ s in (1 : ℝ)..t, w s :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        div_nonneg (Real.rpow_nonneg (zero_lt_one.trans hs.1).le μ) (sq_nonneg _))
      ((hw_cont.mono fun s hs ↦ zero_lt_one.trans_le (mem_Icc.mp hs).1).intervalIntegrable_of_Icc
        (by linarith))
  have hcoeff_bd := exp_scaleFun_weighted_integral_lower (F := (besselWeight k μ t) ^ 2 / t ^ μ)
    hk1 two_pos (mul_nonneg (by norm_num) (Real.rpow_nonneg ht_pos.le k)) hT0_pos htT0
    (hw_cont.mono fun s hs ↦ (half_pos ht_pos).trans_le (mem_Icc.mp hs).1)
    fun s hs ↦ besselWeight_sq_ratio_lower hk1 ((half_pos ht_pos).trans_le hs.1) ht_pos
      (hbd t ((half_le_self hT0_pos.le).trans htT0)).2.1 (hbd s (by linarith [hs.1])).2.2
  have hκ_eq : ((1 / 4 : ℝ) * t ^ k) * (2 : ℝ)⁻¹ *
      (1 - Real.exp (-2 * (scaleFun k T₀ - scaleFun k (T₀ / 2)))) = κ * t ^ k := by
    dsimp [κ]; ring
  have hbound : κ * t ^ k ≤ ((besselWeight k μ t) ^ 2 / t ^ μ) * ∫ s in (1 : ℝ)..t, w s :=
    (hκ_eq ▸ hcoeff_bd).trans (mul_le_mul_of_nonneg_left hmono_int
      (div_nonneg (sq_nonneg _) (Real.rpow_nonneg ht_pos.le μ)))
  calc (κ * initDataConst N k μ f g) * ε * t ^ k =
        ε * initDataConst N k μ f g * (κ * t ^ k) := by ring
    _ ≤ ε * initDataConst N k μ f g *
          (((besselWeight k μ t) ^ 2 / t ^ μ) * ∫ s in (1 : ℝ)..t, w s) :=
        mul_le_mul_of_nonneg_left hbound (mul_nonneg hε.le hC_nn)
    _ = ε * initDataConst N k μ f g * ((besselWeight k μ t) ^ 2 / t ^ μ) *
          (∫ s in (1 : ℝ)..t, s ^ μ / (besselWeight k μ s) ^ 2) := by ring
    _ ≤ functionalU u k μ t :=
        functionalU_lowerBound_integral hk1 hp hε.le hf_nn hsol hsupp ht

/-- Nontrivial-data specialization of the large-time lower bound for `𝓤(t)`, bundling
`C_𝓤 := κ C(f, g) > 0` when `f ≠ 0 ∨ g ≠ 0`. -/
theorem IsEnergySolution.exists_functionalU_lowerBound' {N : ℕ} (hN : 1 ≤ N)
    {k μ pExp R : ℝ} (hk1 : k < 1) (hp : 1 < pExp)
    {f : H1Space N} {g : L2Space N}
    (hf_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value f x)
    (hg_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), 0 ≤ g x)
    (hf_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      R < ‖x‖ → TauCeti.W1p.value f x = 0)
    (hg_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), R < ‖x‖ → g x = 0)
    (hfg : f ≠ 0 ∨ g ≠ 0) :
    ∃ T₀ : ℝ, 2 < T₀ ∧ ∃ C_U : ℝ, 0 < C_U ∧
      ∀ (ε : ℝ), 0 < ε → ∀ (T : WithTop ℝ) (u : ℝ → H1Space N) (ut : ℝ → L2Space N),
        IsEnergySolution N k μ pExp f g ε T u ut → HasCompactPropagation N k R T u →
        ∀ t ∈ timeInterval T, T₀ ≤ t → C_U * ε * t ^ k ≤ functionalU u k μ t := by
  obtain ⟨T₀, hT0, κ, hκ, hbd⟩ := exists_functionalU_lowerBound (μ := μ) (R := R) hN hk1 hp
  exact ⟨T₀, hT0, κ * initDataConst N k μ f g,
    mul_pos hκ (initDataConst_pos (μ := μ) hN hk1 hf_nonneg hg_nonneg hf_supp hg_supp hfg),
    fun ε hε T u ut hsol hsupp t ht htT0 ↦
      hbd f g hf_nonneg hg_nonneg hf_supp hg_supp ε hε T u ut hsol hsupp t ht htT0⟩

/-! ### AC regularity and large-time coercivity of `𝓥(t)` -/

private lemma absolutelyContinuousOnInterval_of_contOn_hasDerivAt
    {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) : AbsolutelyContinuousOnInterval f a b := by
  have hf_u : ContinuousOn f (uIcc a b) := by rwa [uIcc_of_le hab]
  have hd_u : ∀ t ∈ Ioo (min a b) (max a b) \ (∅ : Set ℝ), HasDerivAt f (f' t) t := by
    intro t ht; rw [min_eq_left hab, max_eq_right hab, sdiff_empty] at ht; exact hd t ht
  exact ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hf_u
    countable_empty hd_u (hf'.intervalIntegrable_of_Icc hab)

private lemma continuousOn_dampingLogDeriv {k μ : ℝ} (hk : k < 1) :
    ContinuousOn (fun s ↦ deriv (besselWeight k μ) s / besselWeight k μ s) (Ioi 0) :=
  (continuousOn_deriv_besselWeight_Ioi hk).div (continuousOn_besselWeight_Ioi hk)
    fun _ hs ↦ besselWeight_ne_zero hk (mem_Ioi.mp hs)

private lemma hasDerivAt_dampingRatio {k μ t : ℝ} (hk : k < 1) (ht : 0 < t) :
    HasDerivAt (fun s ↦ μ / s - deriv (besselWeight k μ) s / besselWeight k μ s)
      (-t ^ (-2 * k) - (μ / t - deriv (besselWeight k μ) t / besselWeight k μ t) *
        (deriv (besselWeight k μ) t / besselWeight k μ t)) t := by
  have hρ_ne : besselWeight k μ t ≠ 0 := besselWeight_ne_zero hk ht
  have h1 : HasDerivAt (fun s : ℝ ↦ μ / s) (-μ / t ^ 2) t := by
    rw [show (fun s : ℝ ↦ μ / s) = fun s ↦ μ * s⁻¹ by ext s; ring]
    exact ((hasDerivAt_inv ht.ne').const_mul μ).congr_deriv (by ring)
  have h2 := (differentiableAt_deriv_besselWeight (μ := μ) hk ht).hasDerivAt.div
    (differentiableAt_besselWeight hk ht).hasDerivAt hρ_ne
  refine (h1.sub h2).congr_deriv ?_
  have hdam_d : deriv (fun s ↦ (μ / s) * besselWeight k μ s) t =
      (-μ / t ^ 2) * besselWeight k μ t + (μ / t) * deriv (besselWeight k μ) t :=
    (h1.mul (differentiableAt_besselWeight (μ := μ) hk ht).hasDerivAt).deriv
  have hρ'' : deriv (deriv (besselWeight k μ)) t = t ^ (-2 * k) * besselWeight k μ t +
      ((-μ / t ^ 2) * besselWeight k μ t + (μ / t) * deriv (besselWeight k μ) t) := by
    linarith [ode_besselWeight (μ := μ) hk ht, hdam_d]
  rw [hρ'']; field_simp [hρ_ne, ht.ne']; ring

/-- Absolute continuity of `𝓥(t)` on any compact subinterval `[a, b] ⊂ [1, T)`. -/
theorem IsEnergySolution.absolutelyContinuousOnInterval_functionalV {N : ℕ}
    {k μ pExp R : ℝ} {f : H1Space N} {g : L2Space N} {ε : ℝ} {T : WithTop ℝ}
    {u : ℝ → H1Space N} {ut : ℝ → L2Space N} (hk : k < 1) (hp : 1 < pExp)
    (hsol : IsEnergySolution N k μ pExp f g ε T u ut)
    (hsupp : HasCompactPropagation N k R T u) {a b : ℝ}
    (ha : a ∈ timeInterval T) (hb : b ∈ timeInterval T) :
    AbsolutelyContinuousOnInterval (functionalV ut k μ) a b := by
  let c : ℝ := max a b
  have hcT : c ∈ timeInterval T := by
    rcases le_total a b with hab | hba
    · simpa [c, max_eq_right hab] using hb
    · simpa [c, max_eq_left hba] using ha
  have hc1 : 1 ≤ c := (mem_timeInterval.mp hcT).1
  have hI_ac := (hsol.functionalV_add_mul_functionalU_eq hk hp hsupp
    hcT).1.absolutelyContinuousOnInterval_intervalIntegral' (by simp [hc1] : (1 : ℝ) ∈ uIcc 1 c)
  have hconst_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ ε * initDataConst N k μ f g) 1 c :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  let α : ℝ → ℝ := fun t ↦ μ / t - deriv (besselWeight k μ) t / besselWeight k μ t
  have hlog_cont := continuousOn_dampingLogDeriv (μ := μ) hk
  have hα_cont : ContinuousOn α (Ioi 0) :=
    (continuousOn_const.div continuousOn_id fun s hs ↦ (mem_Ioi.mp hs).ne').sub hlog_cont
  have hα'_cont : ContinuousOn
      (fun t ↦ -t ^ (-2 * k) - α t * (deriv (besselWeight k μ) t / besselWeight k μ t)) (Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun s hs ↦
      Or.inl (mem_Ioi.mp hs).ne').neg.sub (hα_cont.mul hlog_cont)
  have hα_ac : AbsolutelyContinuousOnInterval α 1 c :=
    absolutelyContinuousOnInterval_of_contOn_hasDerivAt hc1
      (hα_cont.mono fun s hs ↦ zero_lt_one.trans_le (mem_Icc.mp hs).1)
      (hα'_cont.mono fun s hs ↦ zero_lt_one.trans_le (mem_Icc.mp hs).1)
      fun s hs ↦ hasDerivAt_dampingRatio hk (zero_lt_one.trans hs.1)
  have hU_cont : ContinuousOn (functionalU u k μ) (Icc 1 c) :=
    ContinuousOn.mono
      (fun t ht ↦ (hsupp.hasDerivWithinAt_functionalU hk hsol ht).continuousWithinAt)
      (Icc_subset_timeInterval hcT)
  have hU'_cont : ContinuousOn (fun s ↦ functionalV ut k μ s +
      (deriv (besselWeight k μ) s / besselWeight k μ s) * functionalU u k μ s) (Icc 1 c) :=
    ((continuousOn_functionalV hk hsol hsupp).mono (Icc_subset_timeInterval hcT)).add
      ((hlog_cont.mono fun s hs ↦ zero_lt_one.trans_le (mem_Icc.mp hs).1).mul hU_cont)
  have hU_ac : AbsolutelyContinuousOnInterval (functionalU u k μ) 1 c :=
    absolutelyContinuousOnInterval_of_contOn_hasDerivAt hc1 hU_cont hU'_cont fun s hs ↦
      (hsupp.hasDerivWithinAt_functionalU hk hsol ((Ioo_subset_Icc_self.trans
        (Icc_subset_timeInterval hcT)) hs)).hasDerivAt (mem_nhds_iff.mpr
        ⟨Ioo 1 c, Ioo_subset_Icc_self.trans (Icc_subset_timeInterval hcT), isOpen_Ioo, hs⟩)
  have hV_ac_1c : AbsolutelyContinuousOnInterval (functionalV ut k μ) 1 c := by
    refine ((hI_ac.add hconst_ac).sub (hα_ac.mul hU_ac)).congr fun s hs ↦ ?_
    rw [uIcc_of_le hc1] at hs
    have heq := (hsol.functionalV_add_mul_functionalU_eq hk hp hsupp
      (Icc_subset_timeInterval hcT hs)).2
    dsimp [α]; linarith
  refine hV_ac_1c.mono ?_
  rw [uIcc_of_le hc1]; intro s hs
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hs
    exact ⟨(mem_timeInterval.mp ha).1.trans hs.1, hs.2.trans (le_max_right a b)⟩
  · rw [uIcc_of_ge hba] at hs
    exact ⟨(mem_timeInterval.mp hb).1.trans hs.1, hs.2.trans (le_max_left a b)⟩

/-- Almost-everywhere ODE for `𝓥(t)`:
for any `a, b ∈ [1, T)`, for a.e. `t` in `[a, b]` with `t ∈ (a, b)`,
`𝓥'(t) = -(μ / t - ρ'(t) / ρ(t)) 𝓥(t) + t^{-2k} 𝓤(t) + ∫ |u_t|^p ψ`. -/
theorem IsEnergySolution.ae_hasDerivAt_functionalV_eq {N : ℕ}
    {k μ pExp R : ℝ} {f : H1Space N} {g : L2Space N} {ε : ℝ} {T : WithTop ℝ}
    {u : ℝ → H1Space N} {ut : ℝ → L2Space N} (hk : k < 1) (hp : 1 < pExp)
    (hsol : IsEnergySolution N k μ pExp f g ε T u ut)
    (hsupp : HasCompactPropagation N k R T u) {a b : ℝ}
    (ha : a ∈ timeInterval T) (hb : b ∈ timeInterval T) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)), t ∈ Ioo a b →
      HasDerivAt (functionalV ut k μ)
        (-(μ / t - deriv (besselWeight k μ) t / besselWeight k μ t) * functionalV ut k μ t +
          t ^ (-2 * k) * functionalU u k μ t + nonlinWeightIntegral ut k μ pExp t) t := by
  have hae := (hsol.functionalV_add_mul_functionalU_eq hk hp hsupp
    hb).1.ae_hasDerivAt_integral.filter_mono (ae_mono (Measure.restrict_le_self (s := Icc a b)))
  have hb1 : 1 ≤ b := (mem_timeInterval.mp hb).1
  have ha1 : 1 ≤ a := (mem_timeInterval.mp ha).1
  filter_upwards [hae] with t ht_int ht_ioo
  have hI_d := ht_int (by rw [uIcc_of_le hb1]; exact ⟨ha1.trans ht_ioo.1.le, ht_ioo.2.le⟩) 1
    left_mem_uIcc
  have ht_pos : 0 < t := zero_lt_one.trans (ha1.trans_lt ht_ioo.1)
  have hIoo_sub : Ioo a b ⊆ timeInterval T :=
    Ioo_subset_Icc_self.trans fun s hs ↦ mem_timeInterval.mpr
      ⟨ha1.trans hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) (mem_timeInterval.mp hb).2⟩
  have hU_d := (hsupp.hasDerivWithinAt_functionalU hk hsol (hIoo_sub ht_ioo)).hasDerivAt
    (mem_nhds_iff.mpr ⟨Ioo a b, hIoo_sub, isOpen_Ioo, ht_ioo⟩)
  let α : ℝ → ℝ := fun s ↦ μ / s - deriv (besselWeight k μ) s / besselWeight k μ s
  have hcomb_d := (hI_d.add (hasDerivAt_const t (ε * initDataConst N k μ f g))).sub
    ((hasDerivAt_dampingRatio (μ := μ) hk ht_pos).mul hU_d)
  have hev_V : (fun s ↦ (∫ r in (1 : ℝ)..s, nonlinWeightIntegral ut k μ pExp r) +
      ε * initDataConst N k μ f g - α s * functionalU u k μ s) =ᶠ[𝓝 t] functionalV ut k μ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht_ioo] with s hs
    have heq := (hsol.functionalV_add_mul_functionalU_eq hk hp hsupp (hIoo_sub hs)).2
    dsimp [α]; linarith
  exact (hcomb_d.congr_of_eventuallyEq hev_V.symm).congr_deriv (by ring)

/-- Weighted integral identity for `𝓥(t)`:
`t^μ 𝓥(t) / ρ(t) = 𝓥(1) / ρ(1) + ∫_1^t (s^μ / ρ(s)) (s^{-2k} 𝓤(s) + ∫ |u_t|^p ψ) ds`. -/
theorem IsEnergySolution.rpow_mul_functionalV_div_eq {N : ℕ}
    {k μ pExp R : ℝ} {f : H1Space N} {g : L2Space N} {ε : ℝ} {T : WithTop ℝ}
    {u : ℝ → H1Space N} {ut : ℝ → L2Space N} (hk : k < 1) (hp : 1 < pExp)
    (hsol : IsEnergySolution N k μ pExp f g ε T u ut)
    (hsupp : HasCompactPropagation N k R T u) {t : ℝ} (ht : t ∈ timeInterval T) :
    IntervalIntegrable (fun s ↦ (s ^ μ / besselWeight k μ s) *
        (s ^ (-2 * k) * functionalU u k μ s + nonlinWeightIntegral ut k μ pExp s)) volume 1 t ∧
      t ^ μ * (functionalV ut k μ t / besselWeight k μ t) =
        functionalV ut k μ 1 / besselWeight k μ 1 +
          ∫ s in (1 : ℝ)..t, (s ^ μ / besselWeight k μ s) *
            (s ^ (-2 * k) * functionalU u k μ s + nonlinWeightIntegral ut k μ pExp s) := by
  have ht1 : 1 ≤ t := (mem_timeInterval.mp ht).1
  have h1T : (1 : ℝ) ∈ timeInterval T := one_mem_timeInterval hsol.one_lt_T
  let q : ℝ → ℝ := fun s ↦ s ^ μ / besselWeight k μ s
  have hq_cont : ContinuousOn q (Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne').div
      (continuousOn_besselWeight_Ioi hk) fun s hs ↦ besselWeight_ne_zero hk (mem_Ioi.mp hs)
  have hq_deriv : ∀ {s : ℝ}, 0 < s →
      HasDerivAt q (q s * (μ / s - deriv (besselWeight k μ) s / besselWeight k μ s)) s := by
    intro s hs
    refine ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).div
      (differentiableAt_besselWeight hk hs).hasDerivAt (besselWeight_ne_zero hk hs)).congr_deriv ?_
    rw [show s ^ (μ - 1) = s ^ μ * s⁻¹ by rw [Real.rpow_sub hs, Real.rpow_one, div_eq_mul_inv]]
    dsimp [q]; field_simp [hs.ne', besselWeight_ne_zero hk hs]
  have hq'_cont : ContinuousOn
      (fun s ↦ q s * (μ / s - deriv (besselWeight k μ) s / besselWeight k μ s)) (Ioi 0) :=
    hq_cont.mul ((continuousOn_const.div continuousOn_id fun s hs ↦ (mem_Ioi.mp hs).ne').sub
      (continuousOn_dampingLogDeriv hk))
  have hq_ac : AbsolutelyContinuousOnInterval q 1 t :=
    absolutelyContinuousOnInterval_of_contOn_hasDerivAt ht1
      (hq_cont.mono fun s hs ↦ zero_lt_one.trans_le (mem_Icc.mp hs).1)
      (hq'_cont.mono fun s hs ↦ zero_lt_one.trans_le (mem_Icc.mp hs).1)
      fun s hs ↦ hq_deriv (zero_lt_one.trans hs.1)
  have hW_ac := hq_ac.mul (hsol.absolutelyContinuousOnInterval_functionalV hk hp hsupp h1T ht)
  have hV_ae := hsol.ae_hasDerivAt_functionalV_eq hk hp hsupp h1T ht
  have hae_deriv : ∀ᵐ s : ℝ, s ∈ uIoc 1 t → HasDerivAt (fun r ↦ q r * functionalV ut k μ r)
      (q s * (s ^ (-2 * k) * functionalU u k μ s + nonlinWeightIntegral ut k μ pExp s)) s := by
    have hnet : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hV_ae, hnet] with s hs_V hst hs_u
    rw [uIoc_of_le ht1] at hs_u
    have hs_ioo : s ∈ Ioo 1 t := ⟨hs_u.1, lt_of_le_of_ne hs_u.2 hst⟩
    exact ((hq_deriv (zero_lt_one.trans hs_ioo.1)).mul
      (hs_V (Ioo_subset_Icc_self hs_ioo) hs_ioo)).congr_deriv (by ring)
  refine ⟨hW_ac.intervalIntegrable_of_ae_hasDerivAt hae_deriv, ?_⟩
  have hftc := hW_ac.integral_eq_sub_of_ae_hasDerivAt hae_deriv
  dsimp only [Pi.mul_apply, q] at hftc; rw [Real.one_rpow] at hftc
  linarith [hftc, show t ^ μ * (functionalV ut k μ t / besselWeight k μ t) =
    t ^ μ / besselWeight k μ t * functionalV ut k μ t by ring,
    show functionalV ut k μ 1 / besselWeight k μ 1 =
      1 / besselWeight k μ 1 * functionalV ut k μ 1 by ring]

private lemma rpow_ratio_lower {k μ s t : ℝ} (hk0 : 0 ≤ k) (hμ : 0 < μ) (hs : 0 < s)
    (ht2 : t / 2 ≤ s) (hst : s ≤ t) :
    (1 / 2 : ℝ) ^ (μ / 2 + 1) ≤ (1 / 2 : ℝ) * s ^ ((μ - k) / 2) * t ^ ((k - μ) / 2) := by
  have ht_pos : 0 < t := hs.trans_le hst
  have hpow_st : s ^ ((μ - k) / 2) * t ^ ((k - μ) / 2) = (s / t) ^ ((μ - k) / 2) := by
    rw [show (k - μ) / 2 = -((μ - k) / 2) by ring, Real.rpow_neg ht_pos.le,
      ← div_eq_mul_inv, Real.div_rpow hs.le ht_pos.le]
  have hmid : (1 / 2 : ℝ) ^ (μ / 2) ≤ (s / t) ^ ((μ - k) / 2) := by
    rcases le_or_gt k μ with hkμ | hμk
    · exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)).trans
        (Real.rpow_le_rpow (by norm_num) (by rw [le_div_iff₀ ht_pos]; linarith) (by linarith))
    · exact (Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)).trans
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos hs ht_pos)
          ((div_le_one ht_pos).mpr hst) (by linarith))
  rw [show (1 / 2 : ℝ) ^ (μ / 2 + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (μ / 2) by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm], mul_assoc, hpow_st]
  exact mul_le_mul_of_nonneg_left hmid (by norm_num)

private lemma besselWeight_ratio_lower {k μ s t : ℝ} (hk : k < 1) (hs : 0 < s) (ht : 0 < t)
    (hbt : Real.sqrt (scaleFun k t) * Real.besselK (besselOrder k μ) (scaleFun k t) >
      Real.sqrt Real.pi / 2 * Real.exp (-scaleFun k t))
    (hbs : (Real.sqrt (scaleFun k s))⁻¹ * (Real.besselK (besselOrder k μ) (scaleFun k s))⁻¹ >
      (Real.sqrt Real.pi)⁻¹ * Real.exp (scaleFun k s)) :
    (1 / 2 : ℝ) * s ^ ((μ - k) / 2) * t ^ ((k - μ) / 2) *
        (Real.exp (-scaleFun k t) * (s ^ (-k) * Real.exp (scaleFun k s))) ≤
      (besselWeight k μ t / t ^ μ) * (s ^ (μ - k) / besselWeight k μ s) := by
  have h1k : 0 < 1 - k := sub_pos.mpr hk
  have hsqrt_ratio : (Real.sqrt (scaleFun k t))⁻¹ * Real.sqrt (scaleFun k s) =
      t ^ (-(1 - k) / 2) * s ^ ((1 - k) / 2) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr (scaleFun_pos hk ht).le),
      inv_mul_eq_div, scaleFun_def, scaleFun_def, div_div_div_cancel_right₀ h1k.ne',
      Real.sqrt_div (Real.rpow_nonneg hs.le _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hs.le, ← Real.rpow_mul ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le]
    ring_nf
  have hmul_bessel := mul_le_mul hbt.le hbs.le (by positivity)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.besselK_pos _ (scaleFun_pos hk ht)).le)
  have hpre : (besselWeight k μ t / t ^ μ) * (s ^ (μ - k) / besselWeight k μ s) =
      (s ^ ((μ - k) / 2) * t ^ ((k - μ) / 2) * s ^ (-k)) *
        ((Real.sqrt (scaleFun k t) * Real.besselK (besselOrder k μ) (scaleFun k t)) *
          ((Real.sqrt (scaleFun k s))⁻¹ *
            (Real.besselK (besselOrder k μ) (scaleFun k s))⁻¹)) := by
    have hsc_t : t ^ ((k - μ) / 2) = (t ^ ((1 + μ) / 2) / t ^ μ) * t ^ (-(1 - k) / 2) := by
      rw [← Real.rpow_sub ht, ← Real.rpow_add ht]; congr 1; ring
    have hsc_s : s ^ ((μ - k) / 2) * s ^ (-k) =
        (s ^ (μ - k) / s ^ ((1 + μ) / 2)) * s ^ ((1 - k) / 2) := by
      rw [← Real.rpow_sub hs, ← Real.rpow_add hs, ← Real.rpow_add hs]; congr 1; ring
    have hst_mul : s ^ ((μ - k) / 2) * t ^ ((k - μ) / 2) * s ^ (-k) =
        ((t ^ ((1 + μ) / 2) / t ^ μ) * (s ^ (μ - k) / s ^ ((1 + μ) / 2))) *
          (t ^ (-(1 - k) / 2) * s ^ ((1 - k) / 2)) := by
      rw [mul_right_comm _ _ (s ^ (-k)), hsc_s, hsc_t]; ring
    rw [hst_mul, ← hsqrt_ratio, besselWeight_def, besselWeight_def]
    field_simp [(Real.sqrt_pos.mpr (scaleFun_pos hk ht)).ne',
      (Real.sqrt_pos.mpr (scaleFun_pos hk hs)).ne']
  rw [hpre]
  have hrhs_eq : (Real.sqrt Real.pi / 2 * Real.exp (-scaleFun k t)) *
      ((Real.sqrt Real.pi)⁻¹ * Real.exp (scaleFun k s)) =
      (1 / 2 : ℝ) * (Real.exp (-scaleFun k t) * Real.exp (scaleFun k s)) := by
    rw [show (Real.sqrt Real.pi / 2 * Real.exp (-scaleFun k t)) *
        ((Real.sqrt Real.pi)⁻¹ * Real.exp (scaleFun k s)) =
        (Real.sqrt Real.pi * (Real.sqrt Real.pi)⁻¹) * (1 / 2 : ℝ) *
          (Real.exp (-scaleFun k t) * Real.exp (scaleFun k s)) by ring,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne', one_mul]
  calc (1 / 2 : ℝ) * s ^ ((μ - k) / 2) * t ^ ((k - μ) / 2) *
        (Real.exp (-scaleFun k t) * (s ^ (-k) * Real.exp (scaleFun k s))) =
        (s ^ ((μ - k) / 2) * t ^ ((k - μ) / 2) * s ^ (-k)) *
          ((Real.sqrt Real.pi / 2 * Real.exp (-scaleFun k t)) *
            ((Real.sqrt Real.pi)⁻¹ * Real.exp (scaleFun k s))) := by rw [hrhs_eq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmul_bessel (by positivity)

/-- Large-time coercivity lower bound for `𝓥(t)`: for `1 ≤ N`, `0 ≤ k < 1`, `0 < μ`, `1 < p`, and
nontrivial nonnegative Cauchy data `(f, g)` supported in `closedBall 0 R`, there exist
`T₁ > 4` and `C_𝓥 > 0` independent of `ε, T, u, u_t` such that
`C_𝓥 ε ≤ 𝓥(t)` for all `ε > 0` and all `t ∈ [1, T)` with `t ≥ T₁`. -/
theorem IsEnergySolution.exists_functionalV_lowerBound {N : ℕ} (hN : 1 ≤ N)
    {k μ pExp R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hμ : 0 < μ) (hp : 1 < pExp)
    {f : H1Space N} {g : L2Space N}
    (hf_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value f x)
    (hg_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), 0 ≤ g x)
    (hf_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      R < ‖x‖ → TauCeti.W1p.value f x = 0)
    (hg_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), R < ‖x‖ → g x = 0)
    (hfg : f ≠ 0 ∨ g ≠ 0) :
    ∃ T₁ : ℝ, 4 < T₁ ∧ ∃ C_V : ℝ, 0 < C_V ∧
      ∀ (ε : ℝ), 0 < ε → ∀ (T : WithTop ℝ) (u : ℝ → H1Space N) (ut : ℝ → L2Space N),
        IsEnergySolution N k μ pExp f g ε T u ut → HasCompactPropagation N k R T u →
        ∀ t ∈ timeInterval T, T₁ ≤ t → C_V * ε ≤ functionalV ut k μ t := by
  obtain ⟨T₀, hT0, hbd⟩ := exists_besselWeight_largeTime_double_bounds (μ := μ) hk1
  obtain ⟨T₀', hT0', κ, hκ, hU_bd⟩ := exists_functionalU_lowerBound (μ := μ) (R := R) hN hk1 hp
  let M₀ : ℝ := max T₀ T₀'
  let T₁ : ℝ := 2 * M₀
  have hT1_gt : 4 < T₁ := by dsimp [T₁, M₀]; linarith [le_max_left T₀ T₀']
  have hT1_pos : 0 < T₁ := by linarith
  let C_U : ℝ := κ * initDataConst N k μ f g
  have hCU_pos : 0 < C_U :=
    mul_pos hκ (initDataConst_pos (μ := μ) hN hk1 hf_nonneg hg_nonneg hf_supp hg_supp hfg)
  let C_V : ℝ := C_U * (1 / 2 : ℝ) ^ (μ / 2 + 1) *
    (1 - Real.exp (-(scaleFun k T₁ - scaleFun k (T₁ / 2))))
  have hCV_pos : 0 < C_V := by
    have hexp_lt := Real.exp_lt_one_iff.mpr (by
      linarith [(strictMonoOn_scaleFun hk1) (half_pos hT1_pos) hT1_pos (half_lt_self hT1_pos)] :
      -(scaleFun k T₁ - scaleFun k (T₁ / 2)) < 0)
    exact mul_pos (mul_pos hCU_pos (Real.rpow_pos_of_pos (by norm_num) _)) (by linarith)
  refine ⟨T₁, hT1_gt, C_V, hCV_pos, fun ε hε T u ut hsol hsupp t ht htT1 ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have hhalf_ge_M0 : M₀ ≤ t / 2 := by dsimp [T₁] at htT1; linarith
  have hhalf_ge1 : 1 ≤ t / 2 := by linarith [le_max_left T₀ T₀']
  have hhalf_le : t / 2 ≤ t := by linarith
  have hG23 := hsol.rpow_mul_functionalV_div_eq hk1 hp hsupp ht
  let rhsW : ℝ → ℝ := fun s ↦ (s ^ μ / besselWeight k μ s) *
    (s ^ (-2 * k) * functionalU u k μ s + nonlinWeightIntegral ut k μ pExp s)
  have hV1_nn : 0 ≤ functionalV ut k μ 1 / besselWeight k μ 1 :=
    div_nonneg (functionalV_one_nonneg hk1 hsol hε.le hg_nonneg)
      (besselWeight_pos hk1 zero_lt_one).le
  have hrhsW_ae_nn : ∀ᵐ s ∂(volume.restrict (Ioc 1 t)), 0 ≤ rhsW s := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
    have hsT : s ∈ timeInterval T := mem_timeInterval.mpr
      ⟨hs.1.le, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) (mem_timeInterval.mp ht).2⟩
    have hs_pos : 0 < s := zero_lt_one.trans hs.1
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg hs_pos.le μ) (besselWeight_pos hk1 hs_pos).le)
      (add_nonneg (mul_nonneg (Real.rpow_nonneg hs_pos.le (-2 * k))
        (functionalU_nonneg hN hk1 hp hε.le hf_nonneg hg_nonneg hf_supp hg_supp hsol
          hsupp hsT)) (nonlinWeightIntegral_nonneg ut hk1 hs_pos))
  have hmono_int := intervalIntegral.integral_mono_interval hhalf_ge1 hhalf_le le_rfl
    hrhsW_ae_nn hG23.1
  let w2 : ℝ → ℝ := fun s ↦ s ^ (μ - k) / besselWeight k μ s
  have hw2_cont : ContinuousOn w2 (Icc (t / 2) t) :=
    (ContinuousOn.rpow_const continuousOn_id fun s hs ↦
      Or.inl ((half_pos ht_pos).trans_le (mem_Icc.mp hs).1).ne').div
      ((continuousOn_besselWeight_Ioi hk1).mono fun s hs ↦
        (half_pos ht_pos).trans_le (mem_Icc.mp hs).1)
      fun s hs ↦ besselWeight_ne_zero hk1 ((half_pos ht_pos).trans_le (mem_Icc.mp hs).1)
  have hw2_le_rhsW : ∀ s ∈ Icc (t / 2) t, C_U * ε * w2 s ≤ rhsW s := by
    intro s hs; have hs_pos : 0 < s := (half_pos ht_pos).trans_le hs.1
    have hUs := hU_bd f g hf_nonneg hg_nonneg hf_supp hg_supp ε hε T u ut hsol hsupp s
      (Icc_subset_timeInterval ht ⟨hhalf_ge1.trans hs.1, hs.2⟩)
      ((le_max_right T₀ T₀').trans (hhalf_ge_M0.trans hs.1))
    have h2k_mul : s ^ (-2 * k) * (C_U * ε * s ^ k) = C_U * ε * s ^ (-k) := by
      rw [mul_left_comm, ← Real.rpow_add hs_pos, show -2 * k + k = -k by ring]
    have hterm_le : C_U * ε * s ^ (-k) ≤
        s ^ (-2 * k) * functionalU u k μ s + nonlinWeightIntegral ut k μ pExp s := by
      have h1 := mul_le_mul_of_nonneg_left hUs (Real.rpow_nonneg hs_pos.le (-2 * k))
      linarith [nonlinWeightIntegral_nonneg ut (μ := μ) (pExp := pExp) hk1 hs_pos]
    have hmul_le := mul_le_mul_of_nonneg_left hterm_le
      (div_nonneg (Real.rpow_nonneg hs_pos.le μ) (besselWeight_pos (μ := μ) hk1 hs_pos).le)
    refine le_trans (le_of_eq ?_) hmul_le
    dsimp [w2]; rw [← show s ^ μ * s ^ (-k) = s ^ (μ - k) by
      rw [← Real.rpow_add hs_pos, sub_eq_add_neg]]; ring
  have hw2_int_le : C_U * ε * ∫ s in (t / 2)..t, w2 s ≤ ∫ s in (t / 2)..t, rhsW s := by
    rw [← intervalIntegral.integral_const_mul]
    have hsub : uIcc (t / 2) t ⊆ uIcc 1 t := by
      rw [uIcc_of_le hhalf_le, uIcc_of_le (mem_timeInterval.mp ht).1]
      exact fun _ hx ↦ ⟨hhalf_ge1.trans hx.1, hx.2⟩
    exact intervalIntegral.integral_mono_on hhalf_le
      ((hw2_cont.const_mul (C_U * ε)).intervalIntegrable_of_Icc hhalf_le)
      (hG23.1.mono_set hsub) hw2_le_rhsW
  have hV_ge_w2 : C_U * ε * (besselWeight k μ t / t ^ μ) * ∫ s in (t / 2)..t, w2 s ≤
      functionalV ut k μ t := by
    have hpos_fac := div_pos (besselWeight_pos (μ := μ) hk1 ht_pos) (Real.rpow_pos_of_pos ht_pos μ)
    have h2 := mul_le_mul_of_nonneg_left (show C_U * ε * ∫ s in (t / 2)..t, w2 s ≤
        t ^ μ * (functionalV ut k μ t / besselWeight k μ t) by
      linarith [hw2_int_le.trans hmono_int, hG23.2]) hpos_fac.le
    have hrhs : besselWeight k μ t / t ^ μ *
        (t ^ μ * (functionalV ut k μ t / besselWeight k μ t)) = functionalV ut k μ t := by
      field_simp [(Real.rpow_pos_of_pos ht_pos μ).ne', besselWeight_ne_zero hk1 ht_pos]
    linarith [h2, hrhs]
  have hint_g := exp_scaleFun_weighted_integral_lower (F := besselWeight k μ t / t ^ μ) hk1
    one_pos (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (μ / 2 + 1)) hT1_pos htT1 hw2_cont
    fun s hs ↦ by
      have hs_pos : 0 < s := (half_pos ht_pos).trans_le hs.1
      have hrat := mul_le_mul_of_nonneg_right (rpow_ratio_lower hk0 hμ hs_pos hs.1 hs.2)
        (mul_nonneg (Real.exp_pos (-scaleFun k t)).le
          (mul_nonneg (Real.rpow_nonneg hs_pos.le (-k)) (Real.exp_pos (scaleFun k s)).le))
      have hbd_r := besselWeight_ratio_lower hk1 hs_pos ht_pos
        (hbd t ((half_le_self (zero_lt_two.trans hT0).le).trans ((le_max_left T₀ T₀').trans
          (hhalf_ge_M0.trans hhalf_le)))).1.1
        (hbd s ((half_le_self (zero_lt_two.trans hT0).le).trans ((le_max_left T₀ T₀').trans
          (hhalf_ge_M0.trans hs.1)))).1.2
      simpa only [one_mul, neg_mul, mul_assoc, w2] using hrat.trans hbd_r
  have hint_final : C_V ≤ C_U * (besselWeight k μ t / t ^ μ) * ∫ s in (t / 2)..t, w2 s := by
    have hCV_eq : C_V = C_U * ((1 / 2 : ℝ) ^ (μ / 2 + 1) * (1 : ℝ)⁻¹ *
        (1 - Real.exp (-1 * (scaleFun k T₁ - scaleFun k (T₁ / 2))))) := by
      dsimp [C_V]; simp only [inv_one, mul_one, neg_one_mul]; ring
    linarith [hCV_eq ▸ mul_le_mul_of_nonneg_left hint_g hCU_pos.le]
  calc C_V * ε ≤ (C_U * (besselWeight k μ t / t ^ μ) * ∫ s in (t / 2)..t, w2 s) * ε :=
        mul_le_mul_of_nonneg_right hint_final hε.le
    _ = C_U * ε * (besselWeight k μ t / t ^ μ) * ∫ s in (t / 2)..t, w2 s := by ring
    _ ≤ functionalV ut k μ t := hV_ge_w2

end Papers.arxiv_2102_01137

end
