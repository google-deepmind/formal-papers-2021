module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. R. Parthasarathy,
"A pedagogical note on the computation of relative entropy of two n-mode gaussian states",
arXiv:2102.06708 (v2), https://arxiv.org/abs/2102.06708. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06708.CoherentStates

import PaperLib.Analysis.Fourier.BochnerPlancherel
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous

/-!
# Irreducibility and Projective Uniqueness of the $n$-Mode Weyl System

This module establishes the Stone–von Neumann irreducibility of the unitary Weyl displacement
operators `weylUnitary` on the $n$-mode boson Fock space `BosonFockSpace n` ($L^2(\mathbb{R}^n)$),
cyclicity of the Fock vacuum `vacuumState n` (completeness of coherent states), non-vanishing of
Fock-basis Weyl matrix elements, and projective uniqueness up to a unit-modulus scalar of unitary
intertwiners conjugating the Weyl operators (Theorem 1, Section 3 of K. R. Parthasarathy,
*"A pedagogical note on the computation of relative entropy of two $n$-mode gaussian states"*,
`arXiv:2102.06708v2`).

## Main declarations

* `Papers.«arxiv-2102.06708».integral_hermiteFunction_mul_eq_zero_of_cexp_sqrt2`,
  `Papers.«arxiv-2102.06708».ae_eq_zero_of_forall_integral_cexp_sqrt2_eq_zero`,
  `Papers.«arxiv-2102.06708».ae_eq_zero_of_forall_integral_cexp_sqrt2_sum_eq_zero`:
  one-dimensional and $n$-dimensional $L^1$ Fourier uniqueness at angular frequency $\sqrt{2}$.
* `Papers.«arxiv-2102.06708».not_forall_integral_hermiteFunction_weylPhase_eq_zero`,
  `Papers.«arxiv-2102.06708».exists_integral_hermiteFunction_weylPhase_ne_zero`,
  `Papers.«arxiv-2102.06708».exists_inner_fockBasis_weylUnitary_ne_zero`:
  non-vanishing of 1D Hermite and $n$-mode Fock-basis Weyl matrix elements.
* `Papers.«arxiv-2102.06708».eq_zero_of_forall_inner_weylUnitary_vacuumState_eq_zero`,
  `Papers.«arxiv-2102.06708».eq_zero_of_forall_inner_coherentState_eq_zero`,
  `Papers.«arxiv-2102.06708».topologicalClosure_span_range_coherentState`,
  `Papers.«arxiv-2102.06708».eq_of_forall_apply_weylUnitary_vacuumState`:
  cyclicity of `vacuumState n` and density of the linear span of coherent states in
  `BosonFockSpace n`.
* `Papers.«arxiv-2102.06708».weylUnitary_comm_eq_inner_vacuumState_smul`,
  `Papers.«arxiv-2102.06708».weylUnitary_irreducible`,
  `Papers.«arxiv-2102.06708».weylUnitary_comm_iff`:
  Schur irreducibility of `{weylUnitary u : u ∈ ℂ^n}` on `BosonFockSpace n`.
* `Papers.«arxiv-2102.06708».weylUnitary_comm_unitary_eq_smul`,
  `Papers.«arxiv-2102.06708».weylUnitary_conj_unique`,
  `Papers.«arxiv-2102.06708».weylUnitary_intertwine_unique`:
  projective uniqueness up to a scalar of modulus $1$ of unitary operators conjugating the Weyl
  displacement group (Section 3, Theorem 1, lines 226–229).

## Source correspondence

* Section 2 (Eq. 2.1, 2.8, 2.14) and Section 3 (Theorem 1, lines 205–230): irreducibility of
  $W(\mathbf{u})$ on $L^2(\mathbb{R}^n)$ and uniqueness up to a unit-modulus scalar of unitary
  symmetries implementing automorphisms of the Weyl relations.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped BigOperators InnerProductSpace FourierTransform

namespace Papers.arxiv_2102_06708

variable {n : ℕ}

/-! ### 1. Fourier uniqueness and non-vanishing of Hermite–Weyl matrix elements -/

private theorem integral_schwartz_mul_eq_zero_of_forall_integral_cexp_sqrt2_eq_zero
    {g : ℝ → ℂ} (hg : Integrable g volume)
    (h : ∀ y : ℝ,
      ∫ ξ : ℝ, Complex.exp (Complex.I * ((Real.sqrt 2 * y * ξ : ℝ) : ℂ)) * g ξ = 0)
    (φ : SchwartzMap ℝ ℂ) :
    ∫ ξ : ℝ, φ ξ * g ξ = 0 := by
  let Fφ : SchwartzMap ℝ ℂ := 𝓕 φ
  let ψ : ℝ → ℂ := fun t ↦ bochnerFourier (φ : ℝ → ℂ) (-t)
  have hc_neg : -(2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by
    have hpos : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
    linarith
  have hψ_eq : ψ = fun t ↦
      ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
        (Fφ : ℝ → ℂ) ((-(2 * Real.pi)⁻¹) • t) := by
    ext t
    dsimp only [ψ, Fφ]
    rw [bochnerFourier_eq_smul_fourier]
    have hneg : (2 * Real.pi)⁻¹ • (-t) = (-(2 * Real.pi)⁻¹) • t := by
      rw [smul_neg, neg_smul]
    rw [hneg]
    rfl
  have hψ_int : Integrable ψ volume := by
    rw [hψ_eq]
    exact ((Fφ.integrable (μ := volume)).comp_smul hc_neg).smul
      ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ)
  have hF_freq (t : ℝ) :
      ∫ ξ : ℝ, Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * g ξ = 0 := by
    have hy := h (-(t / Real.sqrt 2))
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    refine (integral_congr_ae (.of_forall fun ξ ↦ ?_)).trans hy
    congr 2
    have hmul : Real.sqrt 2 * -(t / Real.sqrt 2) * ξ = -(t * ξ) := by
      field_simp [h2]
    rw [hmul]
    push_cast
    ring
  let H : ℝ → ℝ → ℂ := fun t ξ ↦
    ψ t * (Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * g ξ)
  have hH_int : Integrable (Function.uncurry H) (volume.prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ ‖ψ p.1‖ * ‖g p.2‖) (volume.prod volume) :=
      hψ_int.norm.mul_prod hg.norm
    have hmeas_cexp : Continuous (fun p : ℝ × ℝ ↦
        Complex.exp (-((p.1 * p.2 : ℝ) : ℂ) * Complex.I)) := by fun_prop
    have hmeas : AEStronglyMeasurable (Function.uncurry H) (volume.prod volume) :=
      (hψ_int.aestronglyMeasurable.comp_fst).mul
        (hmeas_cexp.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd)
    refine hdom.mono' hmeas (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, H]
    rw [norm_mul, norm_mul]
    have h1 : ‖Complex.exp (-((p.1 * p.2 : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      simpa using Complex.norm_exp_ofReal_mul_I (-(p.1 * p.2))
    rw [h1, one_mul]
  have hzero : ∫ t : ℝ, ∫ ξ : ℝ, H t ξ = 0 := by
    have hinner (t : ℝ) : ∫ ξ : ℝ, H t ξ = 0 := by
      dsimp only [H]
      rw [integral_const_mul, hF_freq t, mul_zero]
    simp_rw [hinner, integral_zero]
  rw [integral_integral_swap hH_int] at hzero
  have hinv (ξ : ℝ) :
      ∫ t : ℝ, H t ξ = (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * (φ ξ * g ξ) := by
    have hbf := Lp.bochnerFourier_bochnerFourier_neg_schwartz φ ξ
    dsimp only [H]
    rw [show (fun t : ℝ ↦ ψ t * (Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * g ξ)) =
        fun t : ℝ ↦ (Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * ψ t) * g ξ from
          funext fun t ↦ by ring,
      integral_mul_const]
    have hbf' : bochnerFourier ψ ξ = φ ξ := hbf
    rw [bochnerFourier_def, Module.finrank_self] at hbf'
    have hinner (t : ℝ) :
        Complex.exp (-(⟪t, ξ⟫_ℝ : ℂ) * Complex.I) • ψ t =
          Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * ψ t := by
      rw [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm ξ t]
    simp_rw [hinner] at hbf'
    have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hmul := congrArg (fun z : ℂ ↦ ((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) • z) hbf'
    rw [smul_smul, ← Real.rpow_add hpos] at hmul
    have hexp : (1 : ℝ) / 2 + -((1 : ℕ) : ℝ) / 2 = 0 := by norm_num
    rw [hexp, Real.rpow_zero, one_smul, Complex.real_smul] at hmul
    rw [hmul]
    ring
  simp_rw [hinv] at hzero
  rw [integral_const_mul] at hzero
  have hpi_ne : (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _).ne'
  exact (mul_eq_zero.mp hzero).resolve_left hpi_ne

/-- If $g \in L^1(\mathbb{R})$ has vanishing $\sqrt{2}$-rescaled Fourier integral
$\int_{\mathbb{R}} e^{i\sqrt{2} y \xi} g(\xi)\,\mathrm{d}\xi = 0$ for all $y \in \mathbb{R}$, then
$g$ is orthogonal to every Hermite function $h_m(\xi)$ ($m \in \mathbb{N}$). -/
theorem integral_hermiteFunction_mul_eq_zero_of_cexp_sqrt2
    {g : ℝ → ℂ} (hg : Integrable g volume)
    (h : ∀ y : ℝ,
      ∫ ξ : ℝ, Complex.exp (Complex.I * ((Real.sqrt 2 * y * ξ : ℝ) : ℂ)) * g ξ = 0)
    (m : ℕ) :
    ∫ ξ : ℝ, (TauCeti.hermiteFunction m ξ : ℂ) * g ξ = 0 := by
  let φ : SchwartzMap ℝ ℂ := (TauCeti.hermiteSchwartzMap m).postcompCLM Complex.ofRealCLM
  have hφ := integral_schwartz_mul_eq_zero_of_forall_integral_cexp_sqrt2_eq_zero hg h φ
  refine (integral_congr_ae (.of_forall fun ξ ↦ ?_)).trans hφ
  dsimp only [φ]
  rw [SchwartzMap.postcompCLM_apply, TauCeti.hermiteSchwartzMap_apply, Complex.ofRealCLM_apply]

private theorem integral_gaussian_prod_mul_eq_zero {g : (Fin n → ℝ) → ℂ}
    (hg : Integrable g (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)))
    (h : ∀ y : Fin n → ℝ,
      ∫ ξ : Fin n → ℝ,
        Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, y k * ξ k : ℝ) : ℂ)) * g ξ
          ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) = 0)
    {a : ℝ} (ha : 0 < a) (x : Fin n → ℝ) :
    ∫ ξ : Fin n → ℝ,
      (∏ k : Fin n, Real.exp (-a * (ξ k - x k) ^ 2)) • g ξ
        ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) = 0 := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)
  let b : ℝ := (2 * a)⁻¹
  have hb_pos : 0 < b := by positivity
  let F : (Fin n → ℝ) → (Fin n → ℝ) → ℂ := fun y ξ ↦
    ((∏ k : Fin n, Real.exp (-b * (y k) ^ 2) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, y k * x k : ℝ) : ℂ)) *
      (Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, y k * ξ k : ℝ) : ℂ)) * g ξ)
  have hgauss_int : Integrable (fun y : Fin n → ℝ ↦ ∏ k : Fin n, Real.exp (-b * (y k) ^ 2)) μ :=
    Integrable.fintype_prod (f := fun _ (t : ℝ) ↦ Real.exp (-b * t ^ 2))
      fun _ ↦ integrable_exp_neg_mul_sq hb_pos
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    have hdom : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (∏ k : Fin n, Real.exp (-b * (p.1 k) ^ 2)) * ‖g p.2‖) (μ.prod μ) :=
      hgauss_int.mul_prod hg.norm
    have hcont : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ((∏ k : Fin n, Real.exp (-b * (p.1 k) ^ 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, p.1 k * x k : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, p.1 k * p.2 k : ℝ) : ℂ))) := by
      fun_prop
    have hmeas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
      refine (hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd).congr
        (.of_forall fun p ↦ ?_)
      simp only [Function.uncurry, F, Pi.mul_apply]
      ring
    refine hdom.mono' hmeas (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, F]
    rw [norm_mul, norm_mul, norm_mul]
    have h1 : ‖Complex.exp (-Complex.I *
        ((Real.sqrt 2 * ∑ k : Fin n, p.1 k * x k : ℝ) : ℂ))‖ = 1 := by
      have hr : -Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, p.1 k * x k : ℝ) : ℂ) =
          (-(Real.sqrt 2 * ∑ k : Fin n, p.1 k * x k) : ℝ) * Complex.I := by
        push_cast; ring
      rw [hr, Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖Complex.exp (Complex.I *
        ((Real.sqrt 2 * ∑ k : Fin n, p.1 k * p.2 k : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
    have hpos : 0 ≤ ∏ k : Fin n, Real.exp (-b * (p.1 k) ^ 2) :=
      Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
    rw [Complex.norm_of_nonneg hpos, h1, h2, mul_one, one_mul]
  have hzero : ∫ y : Fin n → ℝ, (∫ ξ : Fin n → ℝ, F y ξ ∂μ) ∂μ = 0 := by
    have hy0 (y : Fin n → ℝ) : ∫ ξ : Fin n → ℝ, F y ξ ∂μ = 0 := by
      dsimp only [F]
      rw [integral_const_mul, h y, mul_zero]
    simp_rw [hy0, integral_zero]
  rw [integral_integral_swap hF_int] at hzero
  let C₀ : ℂ := ((Real.pi / ((b : ℂ))) ^ (1 / 2 : ℂ)) ^ n
  have h1d (u : ℝ) :
      ∫ t : ℝ, Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2 +
          (Complex.I * ((Real.sqrt 2 * u : ℝ) : ℂ)) * (t : ℂ) + 0) =
        (Real.pi / (b : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp ((-(a * u ^ 2) : ℝ) : ℂ) := by
    have hbre : (-(b : ℂ)).re < 0 := by simp [hb_pos]
    rw [integral_cexp_quadratic hbre, neg_neg]
    congr 2
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, sq, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hb_eq : (b : ℂ) = (2 * (a : ℂ))⁻¹ := by dsimp only [b]; push_cast; rfl
    push_cast
    rw [hb_eq, show (Complex.I * (((Real.sqrt 2 : ℝ) : ℂ) * (u : ℂ))) ^ 2 = -2 * (u : ℂ) ^ 2 by
      linear_combination (u : ℂ) ^ 2 * (Complex.I ^ 2 * hsq + 2 * Complex.I_sq)]
    field_simp [ha_ne]
    ring
  have hinner_eval (ξ : Fin n → ℝ) :
      ∫ y : Fin n → ℝ, F y ξ ∂μ =
        C₀ * ((∏ k : Fin n, Real.exp (-a * (ξ k - x k) ^ 2)) • g ξ) := by
    have hprod_eq (y : Fin n → ℝ) :
        F y ξ = (∏ k : Fin n, Complex.exp (-(b : ℂ) * (y k : ℂ) ^ 2 +
          (Complex.I * ((Real.sqrt 2 * (ξ k - x k) : ℝ) : ℂ)) * (y k : ℂ) + 0)) * g ξ := by
      dsimp only [F]
      rw [← mul_assoc]
      congr 1
      simp only [Complex.ofReal_prod, Complex.ofReal_exp]
      have hexp1 :
          Complex.exp (-Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, y k * x k : ℝ) : ℂ)) =
            ∏ k : Fin n, Complex.exp (-Complex.I * ((Real.sqrt 2 * (y k * x k) : ℝ) : ℂ)) := by
        rw [← Complex.exp_sum]
        congr 1
        push_cast
        simp only [Finset.mul_sum, neg_mul]
      have hexp2 :
          Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, y k * ξ k : ℝ) : ℂ)) =
            ∏ k : Fin n, Complex.exp (Complex.I * ((Real.sqrt 2 * (y k * ξ k) : ℝ) : ℂ)) := by
        rw [← Complex.exp_sum]
        congr 1
        push_cast
        simp only [Finset.mul_sum]
      rw [hexp1, hexp2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hprod_eq]
    rw [integral_mul_const]
    dsimp only [μ]
    rw [integral_fintype_prod_eq_prod
      (f := fun k (t : ℝ) ↦ Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2 +
        (Complex.I * ((Real.sqrt 2 * (ξ k - x k) : ℝ) : ℂ)) * (t : ℂ) + 0))]
    simp_rw [h1d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    dsimp only [C₀]
    rw [Complex.real_smul, Complex.ofReal_prod]
    simp only [Complex.ofReal_exp, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 1
    push_cast
    ring
  simp_rw [hinner_eval] at hzero
  rw [integral_const_mul] at hzero
  have hC₀_ne : C₀ ≠ 0 := by
    dsimp only [C₀]
    refine pow_ne_zero n ?_
    have hdiv_pos : 0 < Real.pi / b := div_pos Real.pi_pos hb_pos
    have hrw : (Real.pi : ℂ) / (b : ℂ) = ((Real.pi / b : ℝ) : ℂ) := by push_cast; rfl
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hrw, hhalf, ← Complex.ofReal_cpow hdiv_pos.le]
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hdiv_pos _).ne'
  exact (mul_eq_zero.mp hzero).resolve_left hC₀_ne

/-- **$n$-dimensional $L^1$ Fourier uniqueness at angular frequency $\sqrt{2}$**: if
$g \in L^1(\mathbb{R}^n)$ satisfies
$\int_{\mathbb{R}^n} e^{i\sqrt{2}\sum_{k=1}^n y_k \xi_k} g(\xi)\,\mathrm{d}\xi = 0$ for every
$\mathbf{y} \in \mathbb{R}^n$, then $g = 0$ almost everywhere on $\mathbb{R}^n$. -/
theorem ae_eq_zero_of_forall_integral_cexp_sqrt2_sum_eq_zero {g : (Fin n → ℝ) → ℂ}
    (hg : Integrable g (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)))
    (h : ∀ y : Fin n → ℝ,
      ∫ ξ : Fin n → ℝ,
        Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, y k * ξ k : ℝ) : ℂ)) * g ξ
          ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) = 0) :
    g =ᵐ[Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)] 0 := by
  change Integrable g (volume : Measure (Fin n → ℝ)) at hg
  change g =ᵐ[(volume : Measure (Fin n → ℝ))] 0
  refine hg.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero fun φ hφ hφc ↦ ?_
  have hφ_int : Integrable φ (volume : Measure (Fin n → ℝ)) :=
    hφ.integrable_of_hasCompactSupport hφc
  obtain ⟨C₀, hC₀⟩ := hφc.exists_bound_of_continuous hφ
  let M : ℝ := max C₀ 0
  have hφ_le (x : Fin n → ℝ) : ‖φ x‖ ≤ M := (hC₀ x).trans (le_max_left C₀ 0)
  let G₁ : (Fin n → ℝ) → ℝ := fun u ↦ ∏ k : Fin n, ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(u k) ^ 2))
  have hG₁_nonneg (u : Fin n → ℝ) : 0 ≤ G₁ u :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  have hG₁_int : Integrable G₁ (volume : Measure (Fin n → ℝ)) :=
    Integrable.fintype_prod (f := fun _ (t : ℝ) ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2))
      fun _ ↦ ((integrable_exp_neg_mul_sq one_pos).const_mul (Real.sqrt Real.pi)⁻¹).congr
        (.of_forall fun t ↦ by dsimp only; congr 2; ring)
  have hG₁_one : ∫ u : Fin n → ℝ, G₁ u = 1 := by
    dsimp only [G₁]
    rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2))]
    have h1 : ∫ t : ℝ, (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2) = 1 := by
      have hg1 := integral_gaussian 1
      simp only [neg_one_mul, div_one] at hg1
      rw [integral_const_mul, hg1, inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [h1, one_pow]
  let sm : ℕ → ℝ := fun m ↦ Real.sqrt ((m : ℝ) + 1)
  have hsm_pos (m : ℕ) : 0 < sm m := Real.sqrt_pos.mpr (by positivity)
  let Km : ℕ → (Fin n → ℝ) → ℝ := fun m z ↦
    ∏ k : Fin n, (sm m * (Real.sqrt Real.pi)⁻¹ * Real.exp (-((m : ℝ) + 1) * (z k) ^ 2))
  let φm : ℕ → (Fin n → ℝ) → ℝ := fun m ξ ↦
    ∫ x : Fin n → ℝ, φ x * Km m (ξ - x)
  have hφm_int_zero (m : ℕ) : ∫ ξ : Fin n → ℝ, φm m ξ • g ξ = 0 := by
    let F : (Fin n → ℝ) → (Fin n → ℝ) → ℂ := fun x ξ ↦ (φ x * Km m (ξ - x)) • g ξ
    have hKm_le (z : Fin n → ℝ) : ‖Km m z‖ ≤ (sm m * (Real.sqrt Real.pi)⁻¹) ^ n := by
      have hnn : 0 ≤ Km m z := Finset.prod_nonneg fun _ _ ↦ by positivity
      rw [Real.norm_of_nonneg hnn]
      have hprod : Km m z ≤ ∏ _ : Fin n, (sm m * (Real.sqrt Real.pi)⁻¹ * 1) := by
        dsimp only [Km]
        gcongr
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      simpa using hprod
    have hF_int : Integrable (Function.uncurry F)
        ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (Fin n → ℝ))) := by
      have hdom : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
          (‖φ p.1‖ * (sm m * (Real.sqrt Real.pi)⁻¹) ^ n) * ‖g p.2‖)
          ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (Fin n → ℝ))) :=
        (hφ_int.norm.mul_const _).mul_prod hg.norm
      have hcont : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ φ p.1 * Km m (p.2 - p.1)) := by
        dsimp only [Km]
        fun_prop
      have hmeas : AEStronglyMeasurable (Function.uncurry F)
          ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (Fin n → ℝ))) :=
        hcont.aestronglyMeasurable.smul hg.aestronglyMeasurable.comp_snd
      refine hdom.mono' hmeas (.of_forall fun p ↦ ?_)
      dsimp only [Function.uncurry, F]
      rw [norm_smul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hKm_le _) (norm_nonneg _)) (norm_nonneg _)
    have hx_zero (x : Fin n → ℝ) : ∫ ξ : Fin n → ℝ, F x ξ = 0 := by
      have hK_eq (ξ : Fin n → ℝ) :
          Km m (ξ - x) = (sm m * (Real.sqrt Real.pi)⁻¹) ^ n *
            ∏ k : Fin n, Real.exp (-((m : ℝ) + 1) * (ξ k - x k) ^ 2) := by
        dsimp only [Km]
        simp only [Pi.sub_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← mul_pow]
      have hstep (ξ : Fin n → ℝ) :
          F x ξ = (φ x * (sm m * (Real.sqrt Real.pi)⁻¹) ^ n) •
            ((∏ k : Fin n, Real.exp (-((m : ℝ) + 1) * (ξ k - x k) ^ 2)) • g ξ) := by
        dsimp only [F]
        rw [hK_eq ξ, ← mul_assoc, mul_smul]
      have ha_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hg0 : ∫ ξ : Fin n → ℝ,
          (∏ k : Fin n, Real.exp (-((m : ℝ) + 1) * (ξ k - x k) ^ 2)) • g ξ = 0 :=
        integral_gaussian_prod_mul_eq_zero hg h ha_pos x
      simp_rw [hstep]
      rw [integral_smul, hg0, smul_zero]
    have hswap := (integral_integral_swap hF_int).symm
    have hrhs : ∫ x : Fin n → ℝ, ∫ ξ : Fin n → ℝ, F x ξ = 0 := by
      simp_rw [hx_zero, integral_zero]
    rw [hrhs] at hswap
    have hlhs : (∫ ξ : Fin n → ℝ, ∫ x : Fin n → ℝ, F x ξ) = ∫ ξ : Fin n → ℝ, φm m ξ • g ξ := by
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only [F, φm]
      exact integral_smul_const _ (g ξ)
    rwa [hlhs] at hswap
  have hφm_eq (m : ℕ) (ξ : Fin n → ℝ) :
      φm m ξ = ∫ u : Fin n → ℝ, φ (ξ - (sm m)⁻¹ • u) * G₁ u := by
    dsimp only [φm]
    have hsub := integral_sub_left_eq_self
      (μ := (volume : Measure (Fin n → ℝ))) (fun x ↦ φ x * Km m (ξ - x)) ξ
    simp only [sub_sub_cancel] at hsub
    rw [← hsub]
    let f_u : (Fin n → ℝ) → ℝ := fun u ↦ φ (ξ - (sm m)⁻¹ • u) * G₁ u
    have hsm_ne : sm m ≠ 0 := (hsm_pos m).ne'
    have hfin : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    have hdil := Measure.integral_comp_smul_of_nonneg
      (μ := (volume : Measure (Fin n → ℝ))) f_u (sm m) (hR := (hsm_pos m).le)
    rw [hfin, smul_eq_mul] at hdil
    have hpoint (v : Fin n → ℝ) :
        φ (ξ - v) * Km m v = sm m ^ n * f_u (sm m • v) := by
      dsimp only [f_u, G₁, Km]
      rw [inv_smul_smul₀ hsm_ne]
      have hpow : sm m ^ n * ∏ k : Fin n, ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(sm m * v k) ^ 2)) =
          ∏ k : Fin n, (sm m * (Real.sqrt Real.pi)⁻¹ * Real.exp (-((m : ℝ) + 1) * (v k) ^ 2)) := by
        have hc : sm m ^ n = ∏ _ : Fin n, sm m := by simp
        rw [hc, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hsq : -(sm m * v k) ^ 2 = -((m : ℝ) + 1) * (v k) ^ 2 := by
          dsimp only [sm]
          rw [mul_pow, Real.sq_sqrt (by positivity), neg_mul]
        rw [hsq, ← mul_assoc]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc (sm m ^ n), mul_comm (sm m ^ n) (φ (ξ - v)), mul_assoc, hpow]
    simp_rw [hpoint]
    rw [integral_const_mul, hdil, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hsm_ne), one_mul]
  have hφm_le (m : ℕ) (ξ : Fin n → ℝ) : ‖φm m ξ‖ ≤ M := by
    rw [hφm_eq m ξ]
    calc ‖∫ u : Fin n → ℝ, φ (ξ - (sm m)⁻¹ • u) * G₁ u‖
      ≤ ∫ u : Fin n → ℝ, ‖φ (ξ - (sm m)⁻¹ • u) * G₁ u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : Fin n → ℝ, M * G₁ u := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (hG₁_int.const_mul M) (.of_forall fun u ↦ ?_)
        dsimp only
        rw [norm_mul, Real.norm_of_nonneg (hG₁_nonneg u)]
        exact mul_le_mul_of_nonneg_right (hφ_le _) (hG₁_nonneg u)
      _ = M := by rw [integral_const_mul, hG₁_one, mul_one]
  have hsm_inv_tendsto : Tendsto (fun m : ℕ ↦ (sm m)⁻¹) atTop (𝓝 0) := by
    have htop : Tendsto sm atTop atTop := by
      dsimp only [sm]
      exact Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    exact tendsto_inv_atTop_zero.comp htop
  have hφm_tendsto (ξ : Fin n → ℝ) : Tendsto (fun m : ℕ ↦ φm m ξ) atTop (𝓝 (φ ξ)) := by
    simp_rw [hφm_eq _ ξ]
    have hlim : Tendsto (fun m : ℕ ↦ ∫ u : Fin n → ℝ, φ (ξ - (sm m)⁻¹ • u) * G₁ u)
        atTop (𝓝 (∫ u : Fin n → ℝ, φ ξ * G₁ u)) := by
      refine tendsto_integral_of_dominated_convergence (fun u ↦ M * G₁ u)
        (fun m ↦ ?_) (hG₁_int.const_mul M) (fun m ↦ .of_forall fun u ↦ ?_) (.of_forall fun u ↦ ?_)
      · have hc : Continuous (fun u : Fin n → ℝ ↦ φ (ξ - (sm m)⁻¹ • u)) :=
          hφ.comp (by fun_prop : Continuous fun u : Fin n → ℝ ↦ ξ - (sm m)⁻¹ • u)
        exact hc.aestronglyMeasurable.mul hG₁_int.aestronglyMeasurable
      · rw [norm_mul, Real.norm_of_nonneg (hG₁_nonneg u)]
        exact mul_le_mul_of_nonneg_right (hφ_le _) (hG₁_nonneg u)
      · have harg : Tendsto (fun m : ℕ ↦ ξ - (sm m)⁻¹ • u) atTop (𝓝 ξ) := by
          simpa using tendsto_const_nhds.sub (hsm_inv_tendsto.smul_const u)
        exact ((hφ.tendsto ξ).comp harg).mul_const (G₁ u)
    simpa [integral_const_mul, hG₁_one] using hlim
  have hφm_meas (m : ℕ) : AEStronglyMeasurable (φm m) (volume : Measure (Fin n → ℝ)) := by
    have hcont : Continuous (Function.uncurry fun x ξ : Fin n → ℝ ↦ φ x * Km m (ξ - x)) := by
      dsimp only [Function.uncurry, Km]
      fun_prop
    exact (hcont.stronglyMeasurable.integral_prod_left).aestronglyMeasurable
  have hfinal : Tendsto (fun m : ℕ ↦ ∫ ξ : Fin n → ℝ, φm m ξ • g ξ)
      atTop (𝓝 (∫ ξ : Fin n → ℝ, φ ξ • g ξ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ξ ↦ M * ‖g ξ‖)
      (fun m ↦ (hφm_meas m).smul hg.aestronglyMeasurable) (hg.norm.const_mul M)
      (fun m ↦ .of_forall fun ξ ↦ ?_) (.of_forall fun ξ ↦ (hφm_tendsto ξ).smul_const (g ξ))
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hφm_le m ξ) (norm_nonneg _)
  simp only [hφm_int_zero] at hfinal
  exact tendsto_nhds_unique hfinal tendsto_const_nhds

/-- **1D $L^1$ Fourier uniqueness at angular frequency $\sqrt{2}$**: if $g \in L^1(\mathbb{R})$
satisfies $\int_{\mathbb{R}} e^{i\sqrt{2} y \xi} g(\xi)\,\mathrm{d}\xi = 0$ for every
$y \in \mathbb{R}$, then $g = 0$ almost everywhere on $\mathbb{R}$. -/
theorem ae_eq_zero_of_forall_integral_cexp_sqrt2_eq_zero {g : ℝ → ℂ}
    (hg : Integrable g volume)
    (h : ∀ y : ℝ,
      ∫ ξ : ℝ, Complex.exp (Complex.I * ((Real.sqrt 2 * y * ξ : ℝ) : ℂ)) * g ξ = 0) :
    g =ᵐ[volume] 0 := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e (volume : Measure (Fin 1 → ℝ)) volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  have hg1 : Integrable (g ∘ e) (Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ)) :=
    hmp.integrable_comp_of_integrable hg
  have h1 : ∀ y : Fin 1 → ℝ,
      ∫ ξ : Fin 1 → ℝ,
        Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin 1, y k * ξ k : ℝ) : ℂ)) * (g ∘ e) ξ
          ∂(Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ)) = 0 := by
    intro y
    change ∫ ξ : Fin 1 → ℝ,
      Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin 1, y k * ξ k : ℝ) : ℂ)) * (g ∘ e) ξ = 0
    have hchg := hmp.integral_comp' (fun t : ℝ ↦
      Complex.exp (Complex.I * ((Real.sqrt 2 * y 0 * t : ℝ) : ℂ)) * g t)
    refine (integral_congr_ae (.of_forall fun ξ ↦ ?_)).trans (hchg.trans (h (y 0)))
    dsimp only [Function.comp_apply]
    have he : e ξ = ξ 0 := rfl
    rw [he, Fin.sum_univ_one, mul_assoc]
  have hae1 := ae_eq_zero_of_forall_integral_cexp_sqrt2_sum_eq_zero hg1 h1
  have hmp_symm : MeasurePreserving e.symm volume (volume : Measure (Fin 1 → ℝ)) := hmp.symm e
  have hae := hmp_symm.quasiMeasurePreserving.ae_eq_comp hae1
  filter_upwards [hae] with t ht
  simpa [Function.comp_apply] using ht

/-- **Non-vanishing of 1D Hermite–Weyl matrix elements** (contradiction form): for any Hermite mode
indices $a, b \in \mathbb{N}$, the shifted-modulated overlap integrals
$\int_{\mathbb{R}} \overline{h_a(\xi)} e^{i(\sqrt{2} y \xi - x y)} h_b(\xi - \sqrt{2} x)\,
\mathrm{d}\xi$ cannot vanish for all $(x, y) \in \mathbb{R}^2$. -/
theorem not_forall_integral_hermiteFunction_weylPhase_eq_zero (a b : ℕ) :
    ¬ ∀ (x y : ℝ),
      ∫ ξ : ℝ, star ((TauCeti.hermiteFunction a ξ : ℂ)) *
        (Complex.exp (Complex.I * ((Real.sqrt 2 * y * ξ - x * y : ℝ) : ℂ)) *
          (TauCeti.hermiteFunction b (ξ - Real.sqrt 2 * x) : ℂ)) = 0 := by
  intro hall
  have hgx_zero (x : ℝ) :
      ∀ ξ : ℝ, star ((TauCeti.hermiteFunction a ξ : ℂ)) *
        (TauCeti.hermiteFunction b (ξ - Real.sqrt 2 * x) : ℂ) = 0 := by
    let gx : ℝ → ℂ := fun ξ ↦
      star ((TauCeti.hermiteFunction a ξ : ℂ)) *
        (TauCeti.hermiteFunction b (ξ - Real.sqrt 2 * x) : ℂ)
    have hcont_a : Continuous (TauCeti.hermiteFunction a) := by
      rw [← TauCeti.coe_hermiteSchwartzMap a]
      exact (TauCeti.hermiteSchwartzMap a).continuous
    have hcont_b : Continuous (TauCeti.hermiteFunction b) := by
      rw [← TauCeti.coe_hermiteSchwartzMap b]
      exact (TauCeti.hermiteSchwartzMap b).continuous
    have hgx_cont : Continuous gx := by
      dsimp only [gx]
      fun_prop
    have ha2 : MemLp (fun ξ : ℝ ↦ star ((TauCeti.hermiteFunction a ξ : ℂ))) 2 volume := by
      have hm := (TauCeti.hermiteSchwartzMap a).memLp 2 volume
      rw [TauCeti.coe_hermiteSchwartzMap] at hm
      exact hm.of_le_mul (c := 1) (by fun_prop) (.of_forall fun ξ ↦ by simp)
    have hb2 : MemLp (fun ξ : ℝ ↦ (TauCeti.hermiteFunction b (ξ - Real.sqrt 2 * x) : ℂ))
        2 volume := by
      have hm := ((TauCeti.hermiteSchwartzMap b).memLp 2 volume).comp_measurePreserving
        (measurePreserving_sub_right volume (Real.sqrt 2 * x))
      rw [TauCeti.coe_hermiteSchwartzMap] at hm
      exact hm.of_le_mul (c := 1) (by fun_prop)
        (.of_forall fun ξ ↦ by simp [Function.comp_apply])
    have hgx_int : Integrable gx volume := ha2.integrable_mul hb2
    have hfour (y : ℝ) :
        ∫ ξ : ℝ, Complex.exp (Complex.I * ((Real.sqrt 2 * y * ξ : ℝ) : ℂ)) * gx ξ = 0 := by
      have hxy := hall x y
      have hrew (ξ : ℝ) :
          star ((TauCeti.hermiteFunction a ξ : ℂ)) *
            (Complex.exp (Complex.I * ((Real.sqrt 2 * y * ξ - x * y : ℝ) : ℂ)) *
              (TauCeti.hermiteFunction b (ξ - Real.sqrt 2 * x) : ℂ)) =
          Complex.exp (-Complex.I * ((x * y : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((Real.sqrt 2 * y * ξ : ℝ) : ℂ)) * gx ξ) := by
        dsimp only [gx]
        have hexp :
            Complex.exp (Complex.I * ((Real.sqrt 2 * y * ξ - x * y : ℝ) : ℂ)) =
              Complex.exp (-Complex.I * ((x * y : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((Real.sqrt 2 * y * ξ : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [hexp]
        ring
      simp_rw [hrew] at hxy
      rw [integral_const_mul] at hxy
      exact (mul_eq_zero.mp hxy).resolve_left (Complex.exp_ne_zero _)
    have hae := ae_eq_zero_of_forall_integral_cexp_sqrt2_eq_zero hgx_int hfour
    have heq : gx = 0 := Measure.eq_of_ae_eq hae hgx_cont continuous_const
    exact fun ξ ↦ congrFun heq ξ
  have ha_ne : ∃ ξ₀ : ℝ, TauCeti.hermiteFunction a ξ₀ ≠ 0 := by
    by_contra h_all_zero
    push Not at h_all_zero
    have hint := TauCeti.integral_hermiteFunction_mul_hermiteFunction a a
    simp [h_all_zero] at hint
  have hb_ne : ∃ η₀ : ℝ, TauCeti.hermiteFunction b η₀ ≠ 0 := by
    by_contra h_all_zero
    push Not at h_all_zero
    have hint := TauCeti.integral_hermiteFunction_mul_hermiteFunction b b
    simp [h_all_zero] at hint
  obtain ⟨ξ₀, hξ₀⟩ := ha_ne
  obtain ⟨η₀, hη₀⟩ := hb_ne
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hzero := hgx_zero ((ξ₀ - η₀) / Real.sqrt 2) ξ₀
  have hshift : ξ₀ - Real.sqrt 2 * ((ξ₀ - η₀) / Real.sqrt 2) = η₀ := by
    field_simp [h2]
    ring
  rw [hshift, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_eq_zero] at hzero
  exact mul_ne_zero hξ₀ hη₀ hzero

/-- Existential form of 1D Hermite–Weyl matrix-element non-vanishing: for every $a, b \in
\mathbb{N}$, there exist $x, y \in \mathbb{R}$ for which the 1D Hermite–Weyl overlap integral is
nonzero. -/
theorem exists_integral_hermiteFunction_weylPhase_ne_zero (a b : ℕ) :
    ∃ x y : ℝ,
      ∫ ξ : ℝ, star ((TauCeti.hermiteFunction a ξ : ℂ)) *
        (Complex.exp (Complex.I * ((Real.sqrt 2 * y * ξ - x * y : ℝ) : ℂ)) *
          (TauCeti.hermiteFunction b (ξ - Real.sqrt 2 * x) : ℂ)) ≠ 0 := by
  by_contra h
  push Not at h
  exact not_forall_integral_hermiteFunction_weylPhase_eq_zero a b h

/-- For every pair of $n$-mode Fock number basis states $\vert\mathbf{a}\rangle,
\vert\mathbf{b}\rangle$, there exists $\mathbf{u} \in \mathbb{C}^n$ with non-vanishing Weyl matrix
element $\langle \mathbf{a} \vert W(\mathbf{u}) \vert \mathbf{b} \rangle \ne 0$. -/
theorem exists_inner_fockBasis_weylUnitary_ne_zero (a b : Fin n → ℕ) :
    ∃ u : Fin n → ℂ, ⟪fockBasis n a, weylUnitary u (fockBasis n b)⟫_ℂ ≠ 0 := by
  choose x y hxy using fun k : Fin n ↦
    exists_integral_hermiteFunction_weylPhase_ne_zero (a k) (b k)
  let u : Fin n → ℂ := fun k ↦ ⟨x k, y k⟩
  refine ⟨u, ?_⟩
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)
  have hfactor :
      ⟪fockBasis n a, weylUnitary u (fockBasis n b)⟫_ℂ =
        ∏ k : Fin n, ∫ ξ : ℝ, star ((TauCeti.hermiteFunction (a k) ξ : ℂ)) *
          (Complex.exp (Complex.I * ((Real.sqrt 2 * y k * ξ - x k * y k : ℝ) : ℂ)) *
            (TauCeti.hermiteFunction (b k) (ξ - Real.sqrt 2 * x k) : ℂ)) := by
    rw [L2.inner_def, fockBasis_def]
    have hmp : MeasurePreserving (fun ξ : Fin n → ℝ ↦ fun k ↦ ξ k - Real.sqrt 2 * (u k).re) μ μ :=
      MeasureTheory.measurePreserving_pi (fun _ : Fin n ↦ (volume : Measure ℝ))
        (fun _ : Fin n ↦ (volume : Measure ℝ))
        (f := fun k t ↦ t - Real.sqrt 2 * (u k).re)
        fun k ↦ MeasureTheory.measurePreserving_sub_right volume (Real.sqrt 2 * (u k).re)
    have hTb := hmp.quasiMeasurePreserving.tendsto_ae.eventually
      (TauCeti.coeFn_hermiteFunctionPiBasis ℂ (Fin n) b)
    have hcongr :
        ∫ ξ : Fin n → ℝ, ⟪fockBasis n a ξ, weylUnitary u (fockBasis n b) ξ⟫_ℂ ∂μ =
          ∫ ξ : Fin n → ℝ, ∏ k : Fin n, star ((TauCeti.hermiteFunction (a k) (ξ k) : ℂ)) *
            (Complex.exp (Complex.I * ((Real.sqrt 2 * y k * ξ k - x k * y k : ℝ) : ℂ)) *
              (TauCeti.hermiteFunction (b k) (ξ k - Real.sqrt 2 * x k) : ℂ)) ∂μ := by
      rw [fockBasis_def]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.coeFn_hermiteFunctionPiBasis ℂ (Fin n) a,
        coeFn_weylUnitary u (TauCeti.hermiteFunctionPiBasis ℂ (Fin n) b), hTb]
        with ξ ha hweyl hb
      rw [hweyl, weylOp_def, ha, hb, RCLike.inner_apply]
      have hexp :
          Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, (u k).im * ξ k -
            ∑ k : Fin n, (u k).re * (u k).im : ℝ) : ℂ)) =
          ∏ k : Fin n, Complex.exp (Complex.I *
            ((Real.sqrt 2 * y k * ξ k - x k * y k : ℝ) : ℂ)) := by
        rw [← Complex.exp_sum]
        congr 1
        dsimp only [u]
        push_cast
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      simp only [RCLike.algebraMap_eq_ofReal, map_prod, starRingEnd_apply]
      rw [mul_comm, hexp, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      rfl
    rw [← fockBasis_def, hcongr]
    dsimp only [μ]
    exact integral_fintype_prod_eq_prod (f := fun k (ξ : ℝ) ↦
      star ((TauCeti.hermiteFunction (a k) ξ : ℂ)) *
        (Complex.exp (Complex.I * ((Real.sqrt 2 * y k * ξ - x k * y k : ℝ) : ℂ)) *
          (TauCeti.hermiteFunction (b k) (ξ - Real.sqrt 2 * x k) : ℂ)))
  rw [hfactor]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hxy k

/-! ### 2. Cyclicity of the Fock vacuum and completeness of coherent states -/

private def imagPhase (y : Fin n → ℝ) : Fin n → ℂ :=
  fun k ↦ Complex.I * (y k : ℂ)

private def realPhase (x : Fin n → ℝ) : Fin n → ℂ :=
  fun k ↦ (x k : ℂ)

private def vacuumWavefun (n : ℕ) (ξ : Fin n → ℝ) : ℝ :=
  ∏ k : Fin n, TauCeti.hermiteFunction 0 (ξ k)

private theorem vacuumWavefun_pos (ξ : Fin n → ℝ) : 0 < vacuumWavefun n ξ := by
  dsimp only [vacuumWavefun]
  refine Finset.prod_pos fun k _ ↦ ?_
  rw [TauCeti.hermiteFunction_zero]
  positivity

private theorem vacuumWavefun_ofReal_ne_zero (ξ : Fin n → ℝ) :
    (vacuumWavefun n ξ : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (vacuumWavefun_pos ξ).ne'

private theorem memLp_vacuumWavefun (n : ℕ) :
    MemLp (fun ξ : Fin n → ℝ ↦ (vacuumWavefun n ξ : ℂ)) 2
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) :=
  (Lp.memLp (vacuumState n)).ae_eq (coeFn_vacuumState n)

private theorem coeFn_weylUnitary_imagPhase (y : Fin n → ℝ) (ψ : BosonFockSpace n) :
    ⇑(weylUnitary (imagPhase y) ψ) =ᵐ[Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)]
      fun ξ : Fin n → ℝ ↦
        Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, y k * ξ k : ℝ) : ℂ)) * ψ ξ := by
  filter_upwards [coeFn_weylUnitary (imagPhase y) ψ] with ξ hξ
  rw [hξ, weylOp_def]
  simp [imagPhase]

private theorem eq_zero_of_forall_inner_imagPhase_vacuumState_eq_zero {ψ : BosonFockSpace n}
    (h : ∀ y : Fin n → ℝ, ⟪weylUnitary (imagPhase y) (vacuumState n), ψ⟫_ℂ = 0) :
    ψ = 0 := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)
  have hint : Integrable (fun ξ : Fin n → ℝ ↦ (vacuumWavefun n ξ : ℂ) * ψ ξ) μ :=
    (memLp_vacuumWavefun n).integrable_mul (Lp.memLp ψ)
  have hfour (y : Fin n → ℝ) :
      ∫ ξ : Fin n → ℝ,
        Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, y k * ξ k : ℝ) : ℂ)) *
          ((vacuumWavefun n ξ : ℂ) * ψ ξ) ∂μ = 0 := by
    have hy := h (-y)
    rw [L2.inner_def] at hy
    refine (integral_congr_ae ?_).trans hy
    filter_upwards [coeFn_weylUnitary_imagPhase (-y) (vacuumState n), coeFn_vacuumState n]
      with ξ hweyl hvac
    rw [RCLike.inner_apply, hweyl, hvac]
    change Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, y k * ξ k : ℝ) : ℂ)) *
        ((vacuumWavefun n ξ : ℂ) * ψ ξ) =
      ψ ξ * (starRingEnd ℂ) (Complex.exp (Complex.I *
        ((Real.sqrt 2 * ∑ k : Fin n, (-y) k * ξ k : ℝ) : ℂ)) * (vacuumWavefun n ξ : ℂ))
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (Complex.I *
        ((Real.sqrt 2 * ∑ k : Fin n, (-y) k * ξ k : ℝ) : ℂ)) =
        Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, y k * ξ k : ℝ) : ℂ) := by
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg, Complex.ofReal_neg,
        map_mul, Complex.conj_I, map_neg, Complex.conj_ofReal, neg_neg]
    rw [hconj]
    ring
  have hae := ae_eq_zero_of_forall_integral_cexp_sqrt2_sum_eq_zero hint hfour
  rw [Lp.ext_iff]
  filter_upwards [hae, Lp.coeFn_zero ℂ 2 μ] with ξ hξ h0
  rw [h0, Pi.zero_apply]
  exact (mul_eq_zero.mp hξ).resolve_left (vacuumWavefun_ofReal_ne_zero ξ)

/-- Any vector in `BosonFockSpace n` orthogonal to `weylUnitary u (vacuumState n)` for all
$\mathbf{u} \in \mathbb{C}^n$ vanishes. -/
theorem eq_zero_of_forall_inner_weylUnitary_vacuumState_eq_zero {ψ : BosonFockSpace n}
    (h : ∀ u : Fin n → ℂ, ⟪weylUnitary u (vacuumState n), ψ⟫_ℂ = 0) :
    ψ = 0 :=
  eq_zero_of_forall_inner_imagPhase_vacuumState_eq_zero fun y ↦ h (imagPhase y)

/-- Any vector in `BosonFockSpace n` orthogonal to every coherent state `coherentState m`
vanishes. -/
theorem eq_zero_of_forall_inner_coherentState_eq_zero {ψ : BosonFockSpace n}
    (h : ∀ m : Fin n → ℂ, ⟪coherentState m, ψ⟫_ℂ = 0) :
    ψ = 0 := by
  simp_rw [coherentState_def] at h
  exact eq_zero_of_forall_inner_weylUnitary_vacuumState_eq_zero h

private theorem topologicalClosure_span_range_imagPhase_vacuumState (n : ℕ) :
    (Submodule.span ℂ
      (Set.range fun y : Fin n → ℝ ↦ weylUnitary (imagPhase y) (vacuumState n))).topologicalClosure
      = ⊤ := by
  let S : Submodule ℂ (BosonFockSpace n) :=
    (Submodule.span ℂ
      (Set.range fun y : Fin n → ℝ ↦ weylUnitary (imagPhase y) (vacuumState n))).topologicalClosure
  have hclosed : IsClosed (S : Set (BosonFockSpace n)) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace S := hclosed.completeSpace_coe
  rw [← Submodule.orthogonal_eq_bot_iff (K := S), Submodule.eq_bot_iff]
  intro ψ hψ
  refine eq_zero_of_forall_inner_imagPhase_vacuumState_eq_zero fun y ↦ ?_
  have hmem : weylUnitary (imagPhase y) (vacuumState n) ∈ S :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨y, rfl⟩)
  exact (Submodule.mem_orthogonal S ψ).mp hψ _ hmem

/-- **Cyclicity of the vacuum / completeness of coherent states**: the $\mathbb{C}$-linear span of
all coherent states $\{\vert W(\mathbf{m})\Omega\rangle : \mathbf{m} \in \mathbb{C}^n\}$ is dense in
`BosonFockSpace n`. -/
theorem topologicalClosure_span_range_coherentState (n : ℕ) :
    (Submodule.span ℂ (Set.range (coherentState (n := n)))).topologicalClosure = ⊤ := by
  refine top_unique ?_
  rw [← topologicalClosure_span_range_imagPhase_vacuumState n]
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro _ ⟨y, rfl⟩
  exact ⟨imagPhase y, coherentState_def (imagPhase y)⟩

private theorem clm_eq_of_forall_imagPhase_vacuumState
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : BosonFockSpace n →L[ℂ] E}
    (h : ∀ y : Fin n → ℝ,
      A (weylUnitary (imagPhase y) (vacuumState n)) =
        B (weylUnitary (imagPhase y) (vacuumState n))) :
    A = B := by
  ext ψ
  have hker : Submodule.span ℂ
      (Set.range fun y : Fin n → ℝ ↦ weylUnitary (imagPhase y) (vacuumState n)) ≤
      LinearMap.ker (A - B).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    simp [LinearMap.mem_ker, h y]
  have hclosed : IsClosed (LinearMap.ker (A - B).toLinearMap : Set (BosonFockSpace n)) :=
    (A - B).isClosed_ker
  have htop : (⊤ : Submodule ℂ (BosonFockSpace n)) ≤ LinearMap.ker (A - B).toLinearMap := by
    rw [← topologicalClosure_span_range_imagPhase_vacuumState n]
    exact Submodule.topologicalClosure_minimal _ hker hclosed
  have hmem : ψ ∈ LinearMap.ker (A - B).toLinearMap := htop Submodule.mem_top
  exact sub_eq_zero.mp hmem

/-- Two continuous linear maps from `BosonFockSpace n` into a complex normed space that agree on
all coherent states `weylUnitary u (vacuumState n)` are equal. -/
theorem eq_of_forall_apply_weylUnitary_vacuumState
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : BosonFockSpace n →L[ℂ] E}
    (h : ∀ u : Fin n → ℂ,
      A (weylUnitary u (vacuumState n)) = B (weylUnitary u (vacuumState n))) :
    A = B :=
  clm_eq_of_forall_imagPhase_vacuumState fun y ↦ h (imagPhase y)

/-! ### 3. Multidimensional Weyl irreducibility (`weylUnitary_irreducible`) -/

private theorem memLp_conj_fock (φ : BosonFockSpace n) :
    MemLp (fun ξ : Fin n → ℝ ↦ star (φ ξ)) 2
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) :=
  (Lp.memLp φ).of_le_mul (c := 1)
    (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable φ))
    (.of_forall fun ξ ↦ by simp)

private def conjFock (φ : BosonFockSpace n) : BosonFockSpace n :=
  (memLp_conj_fock φ).toLp (fun ξ ↦ star (φ ξ))

private theorem coeFn_conjFock (φ : BosonFockSpace n) :
    ⇑(conjFock φ) =ᵐ[Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)] fun ξ ↦ star (φ ξ) :=
  (memLp_conj_fock φ).coeFn_toLp

private theorem vacuumWavefun_mul_comm_apply_ae
    (V : BosonFockSpace n →L[ℂ] BosonFockSpace n)
    (hV : ∀ (u : Fin n → ℂ) (ψ : BosonFockSpace n), V (weylUnitary u ψ) = weylUnitary u (V ψ))
    (ψ : BosonFockSpace n) :
    (fun ξ : Fin n → ℝ ↦ (vacuumWavefun n ξ : ℂ) * V ψ ξ)
      =ᵐ[Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)]
      fun ξ : Fin n → ℝ ↦ V (vacuumState n) ξ * ψ ξ := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)
  let η : BosonFockSpace n := V (vacuumState n)
  have hfunc_eq (z : Fin n → ℝ) :
      ⟪weylUnitary (imagPhase z) (vacuumState n), V ψ⟫_ℂ =
        ⟪weylUnitary (imagPhase z) (conjFock η), ψ⟫_ℂ := by
    let fz : BosonFockSpace n →L[ℂ] ℂ :=
      (innerSL ℂ (weylUnitary (imagPhase z) (vacuumState n))).comp V
    let gz : BosonFockSpace n →L[ℂ] ℂ :=
      innerSL ℂ (weylUnitary (imagPhase z) (conjFock η))
    suffices hfg : fz = gz from congrArg (fun L : BosonFockSpace n →L[ℂ] ℂ ↦ L ψ) hfg
    refine clm_eq_of_forall_imagPhase_vacuumState fun y ↦ ?_
    dsimp only [fz, gz, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [hV (imagPhase y) (vacuumState n), L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_weylUnitary_imagPhase z (vacuumState n), coeFn_vacuumState n,
      coeFn_weylUnitary_imagPhase y η, coeFn_weylUnitary_imagPhase z (conjFock η),
      coeFn_conjFock η, coeFn_weylUnitary_imagPhase y (vacuumState n)]
      with ξ hWz hvac hWyη hWzη hconj hWy
    rw [RCLike.inner_apply, RCLike.inner_apply, hWz, hvac, hWyη, hWzη, hconj, hWy, hvac]
    simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply, star_def]
    ring
  have hdiff_int :
      Integrable (fun ξ : Fin n → ℝ ↦ (vacuumWavefun n ξ : ℂ) * V ψ ξ - η ξ * ψ ξ) μ :=
    ((memLp_vacuumWavefun n).integrable_mul (Lp.memLp (V ψ))).sub
      ((Lp.memLp η).integrable_mul (Lp.memLp ψ))
  have hfour (y : Fin n → ℝ) :
      ∫ ξ : Fin n → ℝ,
        Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, y k * ξ k : ℝ) : ℂ)) *
          ((vacuumWavefun n ξ : ℂ) * V ψ ξ - η ξ * ψ ξ) ∂μ = 0 := by
    have hz := sub_eq_zero.mpr (hfunc_eq (-y))
    rw [L2.inner_def, L2.inner_def, ← integral_sub
      (L2.integrable_inner _ _) (L2.integrable_inner _ _)] at hz
    refine (integral_congr_ae ?_).trans hz
    filter_upwards [coeFn_weylUnitary_imagPhase (-y) (vacuumState n), coeFn_vacuumState n,
      coeFn_weylUnitary_imagPhase (-y) (conjFock η), coeFn_conjFock η]
      with ξ hWz hvac hWzη hconj
    rw [RCLike.inner_apply, RCLike.inner_apply, hWz, hvac, hWzη, hconj]
    change Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, y k * ξ k : ℝ) : ℂ)) *
        ((vacuumWavefun n ξ : ℂ) * V ψ ξ - η ξ * ψ ξ) =
      V ψ ξ * (starRingEnd ℂ) (Complex.exp (Complex.I *
          ((Real.sqrt 2 * ∑ k : Fin n, (-y) k * ξ k : ℝ) : ℂ)) * (vacuumWavefun n ξ : ℂ)) -
        ψ ξ * (starRingEnd ℂ) (Complex.exp (Complex.I *
          ((Real.sqrt 2 * ∑ k : Fin n, (-y) k * ξ k : ℝ) : ℂ)) * (starRingEnd ℂ) (η ξ))
    rw [map_mul, map_mul, Complex.conj_ofReal, starRingEnd_self_apply, ← Complex.exp_conj]
    have hconj_exp : (starRingEnd ℂ) (Complex.I *
        ((Real.sqrt 2 * ∑ k : Fin n, (-y) k * ξ k : ℝ) : ℂ)) =
        Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, y k * ξ k : ℝ) : ℂ) := by
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg, Complex.ofReal_neg,
        map_mul, Complex.conj_I, map_neg, Complex.conj_ofReal, neg_neg]
    rw [hconj_exp]
    ring
  have hae := ae_eq_zero_of_forall_integral_cexp_sqrt2_sum_eq_zero hdiff_int hfour
  filter_upwards [hae] with ξ hξ
  exact sub_eq_zero.mp hξ

/-- **Explicit Schur scalar formula for the Weyl system**: any continuous linear operator $V$ on
`BosonFockSpace n` commuting with all `weylUnitary u` equals
$\langle \Omega, V\Omega \rangle_{\mathbb{C}}\,\mathrm{id}$. -/
theorem weylUnitary_comm_eq_inner_vacuumState_smul
    (V : BosonFockSpace n →L[ℂ] BosonFockSpace n)
    (hV : ∀ (u : Fin n → ℂ) (ψ : BosonFockSpace n), V (weylUnitary u ψ) = weylUnitary u (V ψ)) :
    V = ⟪vacuumState n, V (vacuumState n)⟫_ℂ • ContinuousLinearMap.id ℂ (BosonFockSpace n) := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)
  let η : BosonFockSpace n := V (vacuumState n)
  let c : ℂ := ⟪vacuumState n, η⟫_ℂ
  let p : (Fin n → ℝ) → ℂ := fun u ↦ ((vacuumWavefun n u) ^ 2 : ℂ)
  let q : (Fin n → ℝ) → ℂ := fun u ↦ (vacuumWavefun n u : ℂ) * η u
  have hp_int : Integrable p μ := by
    have hm := (memLp_vacuumWavefun n).integrable_mul (memLp_vacuumWavefun n)
    exact hm.congr (.of_forall fun u ↦ by simp only [p, Pi.mul_apply]; ring)
  have hq_int : Integrable q μ := (memLp_vacuumWavefun n).integrable_mul (Lp.memLp η)
  have hp_int_eq : ∫ u : Fin n → ℝ, p u ∂μ = 1 := by
    have hnorm : ⟪vacuumState n, vacuumState n⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_vacuumState]
      norm_num
    rw [L2.inner_def] at hnorm
    refine (integral_congr_ae ?_).trans hnorm
    filter_upwards [coeFn_vacuumState n] with u hu
    rw [RCLike.inner_apply, hu]
    change ((vacuumWavefun n u) ^ 2 : ℂ) =
      (vacuumWavefun n u : ℂ) * (starRingEnd ℂ) (vacuumWavefun n u : ℂ)
    rw [Complex.conj_ofReal, sq]
  have hq_int_eq : ∫ u : Fin n → ℝ, q u ∂μ = c := by
    dsimp only [c]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_vacuumState n] with u hu
    rw [RCLike.inner_apply, hu]
    change (vacuumWavefun n u : ℂ) * η u =
      η u * (starRingEnd ℂ) (vacuumWavefun n u : ℂ)
    rw [Complex.conj_ofReal, mul_comm]
  have hpq_shift (s : Fin n → ℝ) :
      ∀ᵐ ξ : Fin n → ℝ ∂μ, p ξ * q (ξ + s) = q ξ * p (ξ + s) := by
    let x : Fin n → ℝ := fun k ↦ -(Real.sqrt 2)⁻¹ * s k
    have hx_mul (ξ : Fin n → ℝ) : (fun k ↦ ξ k - Real.sqrt 2 * (realPhase x k).re) = ξ + s := by
      ext k
      simp only [realPhase, x, Pi.add_apply, Complex.ofReal_re]
      have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp [h2]
      ring
    have hmp : MeasurePreserving (fun ξ : Fin n → ℝ ↦ ξ + s) μ μ :=
      measurePreserving_add_right μ s
    have hmul := vacuumWavefun_mul_comm_apply_ae V hV (weylUnitary (realPhase x) (vacuumState n))
    rw [hV (realPhase x) (vacuumState n)] at hmul
    have hvac_s := hmp.quasiMeasurePreserving.tendsto_ae.eventually (coeFn_vacuumState n)
    filter_upwards [hmul, coeFn_weylUnitary (realPhase x) η,
      coeFn_weylUnitary (realPhase x) (vacuumState n), hvac_s] with ξ h1 h2 h3 h4
    have h2' : weylUnitary (realPhase x) η ξ = η (ξ + s) := by
      rw [h2, weylOp_def, hx_mul]
      simp [realPhase]
    have h3' : weylUnitary (realPhase x) (vacuumState n) ξ = (vacuumWavefun n (ξ + s) : ℂ) := by
      rw [h3, weylOp_def, hx_mul, h4]
      simp [realPhase, vacuumWavefun]
    rw [h2', h3'] at h1
    dsimp only [p, q]
    linear_combination (vacuumWavefun n ξ : ℂ) * (vacuumWavefun n (ξ + s) : ℂ) * h1
  have hq_eq_cp : q =ᵐ[μ] fun ξ ↦ c * p ξ := by
    have hdiff_int : Integrable (fun ξ : Fin n → ℝ ↦ q ξ - c * p ξ)
        (volume : Measure (Fin n → ℝ)) :=
      hq_int.sub (hp_int.const_mul c)
    change (fun ξ ↦ q ξ) =ᵐ[(volume : Measure (Fin n → ℝ))] fun ξ ↦ c * p ξ
    have hzero := hdiff_int.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero
      fun φ hφ hφc ↦ ?_
    · filter_upwards [hzero] with ξ hξ
      exact sub_eq_zero.mp hξ
    · obtain ⟨C₀, hC₀⟩ := hφc.exists_bound_of_continuous hφ
      let M : ℝ := max C₀ 0
      have hφ_le (ξ : Fin n → ℝ) : ‖φ ξ‖ ≤ M := (hC₀ ξ).trans (le_max_left C₀ 0)
      let vol : Measure (Fin n → ℝ) := volume
      have hp_vol : ∫ x : Fin n → ℝ, p x ∂vol = 1 := hp_int_eq
      have hq_vol : ∫ x : Fin n → ℝ, q x ∂vol = c := hq_int_eq
      have hshear : MeasurePreserving
          (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ (w.2, w.2 + w.1))
          (vol.prod vol) (vol.prod vol) :=
        ((MeasurePreserving.id vol).skew_product measurable_add
          (.of_forall fun ξ ↦ (measurePreserving_add_left vol ξ).map_eq)).comp
          Measure.measurePreserving_swap
      have hint_L : Integrable (Function.uncurry fun s ξ : Fin n → ℝ ↦ φ ξ • (p ξ * q (ξ + s)))
          (vol.prod vol) := by
        have hprod : Integrable (fun u : (Fin n → ℝ) × (Fin n → ℝ) ↦ (φ u.1 • p u.1) * q u.2)
            (vol.prod vol) :=
          (hp_int.bdd_smul M hφ.aestronglyMeasurable (.of_forall hφ_le)).mul_prod hq_int
        have hcomp := hshear.integrable_comp_of_integrable hprod
        exact hcomp.congr (.of_forall fun w ↦ by
          dsimp only [Function.uncurry, Function.comp_apply]
          rw [smul_mul_assoc])
      have hint_R : Integrable (Function.uncurry fun s ξ : Fin n → ℝ ↦ φ ξ • (q ξ * p (ξ + s)))
          (vol.prod vol) := by
        have hprod : Integrable (fun u : (Fin n → ℝ) × (Fin n → ℝ) ↦ (φ u.1 • q u.1) * p u.2)
            (vol.prod vol) :=
          (hq_int.bdd_smul M hφ.aestronglyMeasurable (.of_forall hφ_le)).mul_prod hp_int
        have hcomp := hshear.integrable_comp_of_integrable hprod
        exact hcomp.congr (.of_forall fun w ↦ by
          dsimp only [Function.uncurry, Function.comp_apply]
          rw [smul_mul_assoc])
      have hs_eq (s : Fin n → ℝ) :
          (∫ ξ : Fin n → ℝ, φ ξ • (p ξ * q (ξ + s)) ∂vol) =
            ∫ ξ : Fin n → ℝ, φ ξ • (q ξ * p (ξ + s)) ∂vol := by
        refine integral_congr_ae ?_
        filter_upwards [hpq_shift s] with ξ hξ
        rw [hξ]
      have hint_s :
          (∫ s : Fin n → ℝ, ∫ ξ : Fin n → ℝ, φ ξ • (p ξ * q (ξ + s)) ∂vol ∂vol) =
            ∫ s : Fin n → ℝ, ∫ ξ : Fin n → ℝ, φ ξ • (q ξ * p (ξ + s)) ∂vol ∂vol := by
        simp_rw [hs_eq]
      rw [integral_integral_swap hint_L, integral_integral_swap hint_R] at hint_s
      have evalL (ξ : Fin n → ℝ) :
          (∫ s : Fin n → ℝ, φ ξ • (p ξ * q (ξ + s)) ∂vol) = φ ξ • (c * p ξ) := by
        rw [integral_smul, integral_const_mul, integral_add_left_eq_self (μ := vol) q ξ, hq_vol,
          mul_comm (p ξ) c]
      have evalR (ξ : Fin n → ℝ) :
          (∫ s : Fin n → ℝ, φ ξ • (q ξ * p (ξ + s)) ∂vol) = φ ξ • q ξ := by
        rw [integral_smul, integral_const_mul, integral_add_left_eq_self (μ := vol) p ξ, hp_vol,
          mul_one]
      simp_rw [evalL, evalR] at hint_s
      have hφq_int : Integrable (fun ξ : Fin n → ℝ ↦ φ ξ • q ξ) vol :=
        hq_int.bdd_smul M hφ.aestronglyMeasurable (.of_forall hφ_le)
      have hφcp_int : Integrable (fun ξ : Fin n → ℝ ↦ φ ξ • (c * p ξ)) vol :=
        (hp_int.const_mul c).bdd_smul M hφ.aestronglyMeasurable (.of_forall hφ_le)
      simp_rw [smul_sub]
      rw [show (∫ x : Fin n → ℝ, φ x • q x - φ x • (c * p x)) =
          ∫ x : Fin n → ℝ, φ x • q x - φ x • (c * p x) ∂vol from rfl,
        integral_sub hφq_int hφcp_int, hint_s, sub_self]
  have hη_eq : ⇑η =ᵐ[μ] fun ξ ↦ c * (vacuumWavefun n ξ : ℂ) := by
    filter_upwards [hq_eq_cp] with ξ hξ
    dsimp only [q, p] at hξ
    have hne := vacuumWavefun_ofReal_ne_zero ξ
    apply mul_left_cancel₀ hne
    linear_combination hξ
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply]
  rw [Lp.ext_iff]
  filter_upwards [vacuumWavefun_mul_comm_apply_ae V hV ψ, hη_eq, Lp.coeFn_smul c ψ]
    with ξ hmul hη hsmul
  rw [hsmul, Pi.smul_apply, smul_eq_mul]
  apply mul_left_cancel₀ (vacuumWavefun_ofReal_ne_zero ξ)
  rw [hmul, hη]
  ring

/-- **Irreducibility of the $n$-mode Weyl system** (`weylUnitary_irreducible`, Stone–von Neumann
commutant theorem): every continuous linear operator on `BosonFockSpace n` commuting with
`weylUnitary u` for all $\mathbf{u} \in \mathbb{C}^n$ is a scalar multiple of the identity. -/
theorem weylUnitary_irreducible (V : BosonFockSpace n →L[ℂ] BosonFockSpace n)
    (hV : ∀ (u : Fin n → ℂ) (ψ : BosonFockSpace n), V (weylUnitary u ψ) = weylUnitary u (V ψ)) :
    ∃ c : ℂ, V = c • ContinuousLinearMap.id ℂ (BosonFockSpace n) :=
  ⟨⟪vacuumState n, V (vacuumState n)⟫_ℂ, weylUnitary_comm_eq_inner_vacuumState_smul V hV⟩

/-- Commutant characterization of `{weylUnitary u : u ∈ ℂ^n}`: a bounded operator $V$ on
`BosonFockSpace n` commutes with every Weyl unitary if and only if $V$ is a scalar multiple of the
identity. -/
theorem weylUnitary_comm_iff (V : BosonFockSpace n →L[ℂ] BosonFockSpace n) :
    (∀ (u : Fin n → ℂ) (ψ : BosonFockSpace n), V (weylUnitary u ψ) = weylUnitary u (V ψ)) ↔
      ∃ c : ℂ, V = c • ContinuousLinearMap.id ℂ (BosonFockSpace n) := by
  refine ⟨weylUnitary_irreducible V, ?_⟩
  rintro ⟨c, rfl⟩ u ψ
  simp [map_smul]

/-! ### 4. Projective uniqueness of unitary Weyl intertwiners (`weylUnitary_conj_unique`) -/

/-- Any unitary operator on `BosonFockSpace n` commuting with all `weylUnitary u` is multiplication
by a scalar $c \in \mathbb{C}$ of modulus $\Vert c\Vert = 1$. -/
theorem weylUnitary_comm_unitary_eq_smul (U : BosonFockSpace n ≃ₗᵢ[ℂ] BosonFockSpace n)
    (hU : ∀ (u : Fin n → ℂ) (ψ : BosonFockSpace n), U (weylUnitary u ψ) = weylUnitary u (U ψ)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ ψ : BosonFockSpace n, U ψ = c • ψ := by
  obtain ⟨c, hc⟩ := weylUnitary_irreducible U.toLinearIsometry.toContinuousLinearMap hU
  have happ (ψ : BosonFockSpace n) : U ψ = c • ψ := by
    have h := congrArg (fun T : BosonFockSpace n →L[ℂ] BosonFockSpace n ↦ T ψ) hc
    simpa using h
  have hnorm : ‖c‖ = 1 := by
    have hv := congrArg norm (happ (vacuumState n))
    rw [U.norm_map, norm_smul, norm_vacuumState, mul_one] at hv
    exact hv.symm
  exact ⟨c, hnorm, happ⟩

/-- **Projective uniqueness of Weyl conjugation** (Section 3, Theorem 1, line 226): if two unitary
operators $U_1, U_2$ on `BosonFockSpace n` induce the same conjugation action
$U_1 W(\mathbf{u}) U_1^{-1} = U_2 W(\mathbf{u}) U_2^{-1}$ for all $\mathbf{u} \in \mathbb{C}^n$,
then $U_1 = c\, U_2$ for some scalar $c \in \mathbb{C}$ with $\Vert c\Vert = 1$. -/
theorem weylUnitary_conj_unique (U₁ U₂ : BosonFockSpace n ≃ₗᵢ[ℂ] BosonFockSpace n)
    (hU : ∀ (u : Fin n → ℂ) (ψ : BosonFockSpace n),
      U₁ (weylUnitary u (U₁.symm ψ)) = U₂ (weylUnitary u (U₂.symm ψ))) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ ψ : BosonFockSpace n, U₁ ψ = c • U₂ ψ := by
  let U : BosonFockSpace n ≃ₗᵢ[ℂ] BosonFockSpace n := U₁.trans U₂.symm
  have hcomm (u : Fin n → ℂ) (ψ : BosonFockSpace n) :
      U (weylUnitary u ψ) = weylUnitary u (U ψ) := by
    dsimp only [U, LinearIsometryEquiv.trans_apply]
    conv_lhs => rw [← U₁.symm_apply_apply ψ]
    rw [hU u (U₁ ψ), U₂.symm_apply_apply]
  obtain ⟨c, hc_norm, hc_app⟩ := weylUnitary_comm_unitary_eq_smul U hcomm
  refine ⟨c, hc_norm, fun ψ ↦ ?_⟩
  have h := congrArg U₂ (hc_app ψ)
  dsimp only [U, LinearIsometryEquiv.trans_apply] at h
  rw [U₂.apply_symm_apply, map_smul] at h
  exact h

/-- Intertwiner formulation of projective uniqueness: if $U_1, U_2$ satisfy
$U_i W(\mathbf{u})\psi = F(\mathbf{u})(U_i \psi)$ for the same operator family $F$, then
$U_1 = c\, U_2$ for some scalar $c \in \mathbb{C}$ with $\Vert c\Vert = 1$. -/
theorem weylUnitary_intertwine_unique
    {F : (Fin n → ℂ) → BosonFockSpace n → BosonFockSpace n}
    (U₁ U₂ : BosonFockSpace n ≃ₗᵢ[ℂ] BosonFockSpace n)
    (hU₁ : ∀ (u : Fin n → ℂ) (ψ : BosonFockSpace n), U₁ (weylUnitary u ψ) = F u (U₁ ψ))
    (hU₂ : ∀ (u : Fin n → ℂ) (ψ : BosonFockSpace n), U₂ (weylUnitary u ψ) = F u (U₂ ψ)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ ψ : BosonFockSpace n, U₁ ψ = c • U₂ ψ := by
  refine weylUnitary_conj_unique U₁ U₂ fun u ψ ↦ ?_
  rw [hU₁ u (U₁.symm ψ), U₁.apply_symm_apply, hU₂ u (U₂.symm ψ), U₂.apply_symm_apply]

end Papers.arxiv_2102_06708
