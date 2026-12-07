module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Comment on `Exact solution of
   the position-dependent effective mass and angular frequency Schr\"odinger equation: harmonic
   oscillator model with quantized confinement parameter'", arXiv:2105.02707 (v2),
   https://arxiv.org/abs/2105.02707. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CrumDarboux
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Point Canonical Transformation for Position-Dependent Mass Schrödinger Equations

Formalization of the BenDaniel–Duke position-dependent mass (PDM) Schrödinger operator and the
general point canonical transformation (PCT) framework from
`main.tex` (`arXiv:2105.02707v2`, standard Lean axioms).

## Main declarations

* `pdmSchrodingerOp`: BenDaniel–Duke 1D position-dependent mass Schrödinger operator.
* `pctEffectivePotential`, `pctEnergy`, `pctWavefunction`: point canonical transformation maps for
  the effective potential, energy eigenvalues, and transformed wavefunctions.
* `pdmSchrodingerOp_pct_eq`, `pdmSchrodingerOp_pct_of_primitive`, `pdmSchrodingerOp_pct_eigenvalue`:
  operator intertwining and eigenvalue transfer under a point canonical transformation.
* `pct_strictMonoOn_Ioo`, `integral_pctWavefunction_norm_sq_Ioo`,
  `integrableOn_pctWavefunction_norm_sq_Ioo_iff`: strict monotonicity and `L²` norm preservation.
* `pct_tanh_witness`: concrete non-vacuity witness on `(-1, 1)` for `M(x) = (1 - x^2)^(-2)`.

## Source correspondence

* Eq. (1) `` (L54–57): `pdmSchrodingerOp`.
* Eq. (7) `` (L96–98): `ODE.schrodingerOp` from
  `PaperLib.Analysis.ODE.CrumDarboux`.
* Eq. (8) `` (L102–104): coordinate map `u(x) = aBar * v(x) + bBar` with
  `v'(x) = √(M(x))` (`pdmSchrodingerOp_pct_of_primitive`).
* Eq. (9) `` (L108–110): wavefunction transform `pctWavefunction`.
* Eq. (10) `` (L114–117): effective potential `pctEffectivePotential` and the
  operator intertwining identity `pdmSchrodingerOp_pct_eq`.
* Eq. (11) `` (L121–123): energy relation `pctEnergy` and
  `pdmSchrodingerOp_pct_eigenvalue`.
* Normalization (L160, L218): `pct_strictMonoOn_Ioo`, `integral_pct_norm_sq_Ioo`,
  `integral_pctWavefunction_norm_sq_Ioo`, `integrableOn_pct_norm_sq_Ioo_iff`,
  `integrableOn_pctWavefunction_norm_sq_Ioo_iff`, and non-vacuity witness `pct_tanh_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_02707

open Filter Set MeasureTheory
open scoped ContDiff Topology

/-! ### 1. Operators and Point Canonical Transformation Definitions -/

/-- The BenDaniel–Duke position-dependent mass (PDM) 1D Schrödinger operator, mapping a mass
profile `M`, effective potential `V_eff`, and wavefunction `ψ` to
`(- d/dx (1/M(x) d/dx) + V_eff(x)) ψ(x)`. -/
noncomputable def pdmSchrodingerOp (M V_eff ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun t ↦ (M t)⁻¹ * deriv ψ t) x + V_eff x * ψ x

/-- Unapplied definitional formula for `pdmSchrodingerOp`. -/
theorem pdmSchrodingerOp_def (M V_eff ψ : ℝ → ℝ) :
    pdmSchrodingerOp M V_eff ψ =
      fun x ↦ -deriv (fun t ↦ (M t)⁻¹ * deriv ψ t) x + V_eff x * ψ x := by
  rfl

/-- Applied definitional formula for `pdmSchrodingerOp`. -/
@[simp, grind =]
theorem pdmSchrodingerOp_apply (M V_eff ψ : ℝ → ℝ) (x : ℝ) :
    pdmSchrodingerOp M V_eff ψ x = -deriv (fun t ↦ (M t)⁻¹ * deriv ψ t) x + V_eff x * ψ x := by
  rfl

/-- Local congruence for `pdmSchrodingerOp`. -/
theorem pdmSchrodingerOp_congr {M₁ M₂ V₁ V₂ ψ₁ ψ₂ : ℝ → ℝ} {x : ℝ}
    (hM : M₁ =ᶠ[𝓝 x] M₂) (hV : V₁ x = V₂ x) (hψ : ψ₁ =ᶠ[𝓝 x] ψ₂) :
    pdmSchrodingerOp M₁ V₁ ψ₁ x = pdmSchrodingerOp M₂ V₂ ψ₂ x := by
  have hev : (fun t ↦ (M₁ t)⁻¹ * deriv ψ₁ t) =ᶠ[𝓝 x] fun t ↦ (M₂ t)⁻¹ * deriv ψ₂ t := by
    filter_upwards [hM, hψ.deriv] with t htM htψ
    rw [htM, htψ]
  rw [pdmSchrodingerOp_apply, pdmSchrodingerOp_apply, hev.deriv_eq, hV, hψ.eq_of_nhds]

/-- Scalar homogeneity of `pdmSchrodingerOp`. -/
theorem pdmSchrodingerOp_smul (M V_eff : ℝ → ℝ) (c : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    pdmSchrodingerOp M V_eff (fun t ↦ c * ψ t) x = c * pdmSchrodingerOp M V_eff ψ x := by
  have h1 : (fun t ↦ (M t)⁻¹ * deriv (fun s ↦ c * ψ s) t) =
      fun t ↦ c * ((M t)⁻¹ * deriv ψ t) := by
    ext t
    rw [deriv_const_mul_field]
    ring
  rw [pdmSchrodingerOp_apply, h1, deriv_const_mul_field, pdmSchrodingerOp_apply]
  ring

/-- Effective PDM potential induced from a constant-mass potential `U` via the coordinate map `u`,
mass profile `M`, scaling parameter `aBar`, and energy shift `cBar`. -/
noncomputable def pctEffectivePotential (M U u : ℝ → ℝ) (aBar cBar x : ℝ) : ℝ :=
  aBar ^ 2 * U (u x) + deriv (deriv M) x / (4 * (M x) ^ 2) -
    7 * (deriv M x) ^ 2 / (16 * (M x) ^ 3) + cBar

/-- Unapplied definitional formula for `pctEffectivePotential`. -/
theorem pctEffectivePotential_def (M U u : ℝ → ℝ) (aBar cBar : ℝ) :
    pctEffectivePotential M U u aBar cBar = fun x ↦
      aBar ^ 2 * U (u x) + deriv (deriv M) x / (4 * (M x) ^ 2) -
        7 * (deriv M x) ^ 2 / (16 * (M x) ^ 3) + cBar := by
  rfl

/-- Applied definitional formula for `pctEffectivePotential`. -/
@[simp, grind =]
theorem pctEffectivePotential_apply (M U u : ℝ → ℝ) (aBar cBar x : ℝ) :
    pctEffectivePotential M U u aBar cBar x =
      aBar ^ 2 * U (u x) + deriv (deriv M) x / (4 * (M x) ^ 2) -
        7 * (deriv M x) ^ 2 / (16 * (M x) ^ 3) + cBar := by
  rfl

/-- Energy eigenvalue transformation `aBar ^ 2 * eps + cBar` under the point canonical
transformation. -/
noncomputable def pctEnergy (aBar cBar eps : ℝ) : ℝ :=
  aBar ^ 2 * eps + cBar

/-- Unapplied definitional formula for `pctEnergy`. -/
theorem pctEnergy_def : pctEnergy = fun aBar cBar eps ↦ aBar ^ 2 * eps + cBar := by
  rfl

/-- Applied definitional formula for `pctEnergy`. -/
@[simp, grind =]
theorem pctEnergy_apply (aBar cBar eps : ℝ) : pctEnergy aBar cBar eps = aBar ^ 2 * eps + cBar := by
  rfl

/-- Wavefunction transformation `x ↦ c * (M x) ^ (1 / 4) * φ (u x)` under the point canonical
transformation. -/
noncomputable def pctWavefunction (M u : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  c * (M x) ^ (1 / 4 : ℝ) * φ (u x)

/-- Unapplied definitional formula for `pctWavefunction`. -/
theorem pctWavefunction_def (M u : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    pctWavefunction M u c φ = fun x ↦ c * (M x) ^ (1 / 4 : ℝ) * φ (u x) := by
  rfl

/-- Applied definitional formula for `pctWavefunction`. -/
@[simp, grind =]
theorem pctWavefunction_apply (M u : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    pctWavefunction M u c φ x = c * (M x) ^ (1 / 4 : ℝ) * φ (u x) := by
  rfl

/-! ### 2. Point Canonical Intertwining Identity -/

private lemma hasDerivAt_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt f (deriv f x) x :=
  (hf.differentiableAt (by norm_num)).hasDerivAt

private lemma hasDerivAt_deriv_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt

private lemma eventually_differentiableAt_of_two {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t :=
  (hf.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt (by norm_num)

private lemma contDiffAt_two_of_eventually_hasDerivAt {f f' : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ t in 𝓝 x, HasDerivAt f (f' t) t) (hf' : ContDiffAt ℝ 1 f' x) :
    ContDiffAt ℝ 2 f x := by
  rw [show (2 : ℕ∞ω) = ((1 : ℕ) + 1) by norm_num, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun t ↦ (f' t) • ContinuousLinearMap.id ℝ ℝ, ?_, hf'.smul contDiffAt_const⟩
  obtain ⟨s, hs, hsf⟩ := eventually_iff_exists_mem.mp hf
  refine ⟨s, hs, fun t ht ↦ (hsf t ht).hasFDerivAt.congr_fderiv ?_⟩
  ext
  simp [mul_comm]

private lemma hasDerivAt_rpow_quarter {M : ℝ → ℝ} {t : ℝ}
    (hM_pos : 0 < M t) (hM : DifferentiableAt ℝ M t) :
    HasDerivAt (fun r ↦ (M r) ^ (1 / 4 : ℝ))
      (deriv M t / (4 * M t) * (M t) ^ (1 / 4 : ℝ)) t := by
  have hr := (hM.hasDerivAt.rpow_const (p := (1 / 4 : ℝ)) (Or.inl hM_pos.ne'))
  refine hr.congr_deriv ?_
  rw [Real.rpow_sub hM_pos (1 / 4) 1, Real.rpow_one]
  ring

/-- **Point canonical transformation intertwining identity**: for a locally `C^2`, positive mass
`M`, a `C^2` coordinate map `u` satisfying `u' = aBar * √M` near `x`, and a `C^2` wavefunction
`φ` at `u x`, the BenDaniel–Duke PDM operator on `pctWavefunction M u c φ` reduces to the
constant-mass Schrödinger operator `ODE.schrodingerOp U φ` at `u x`. -/
theorem pdmSchrodingerOp_pct_eq {M U u φ : ℝ → ℝ} {aBar cBar c x : ℝ}
    (hM_pos : 0 < M x) (hM : ContDiffAt ℝ 2 M x) (hu : ContDiffAt ℝ 2 u x)
    (hdu : ∀ᶠ t in 𝓝 x, deriv u t = aBar * Real.sqrt (M t))
    (hφ : ContDiffAt ℝ 2 φ (u x)) :
    pdmSchrodingerOp M (pctEffectivePotential M U u aBar cBar)
      (pctWavefunction M u c φ) x =
      c * (M x) ^ (1 / 4 : ℝ) *
        (aBar ^ 2 * ODE.schrodingerOp U φ (u x) + cBar * φ (u x)) := by
  have hwf : pctWavefunction M u c φ = fun t ↦ c * ((M t) ^ (1 / 4 : ℝ) * φ (u t)) := by
    ext t
    rw [pctWavefunction_apply, mul_assoc]
  rw [hwf, pdmSchrodingerOp_smul]
  set q : ℝ → ℝ := fun t ↦ (M t) ^ (1 / 4 : ℝ)
  set s : ℝ → ℝ := fun t ↦ Real.sqrt (M t)
  set ψ₀ : ℝ → ℝ := fun t ↦ q t * φ (u t)
  have hM_ev_pos : ∀ᶠ t in 𝓝 x, 0 < M t :=
    hM.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hM_pos)
  have hφ_ev_diff : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ φ (u t) :=
    hu.continuousAt.eventually (eventually_differentiableAt_of_two hφ)
  have hev : (fun t ↦ (M t)⁻¹ * deriv ψ₀ t) =ᶠ[𝓝 x]
      fun t ↦ q t * (deriv M t / (4 * (M t) ^ 2) * φ (u t) +
        (aBar / s t) * deriv φ (u t)) := by
    filter_upwards [hM_ev_pos, eventually_differentiableAt_of_two hM,
      eventually_differentiableAt_of_two hu, hdu, hφ_ev_diff]
      with t ht_pos ht_M ht_u ht_du ht_φ
    have hq_t : HasDerivAt q (deriv M t / (4 * M t) * q t) t :=
      hasDerivAt_rpow_quarter ht_pos ht_M
    have hφu_t : HasDerivAt (fun r ↦ φ (u r)) (deriv φ (u t) * (aBar * s t)) t := by
      have hcomp := ht_φ.hasDerivAt.comp t ht_u.hasDerivAt
      rw [Function.comp_def, ht_du] at hcomp
      exact hcomp
    have hψ₀_t : HasDerivAt ψ₀
        (deriv M t / (4 * M t) * q t * φ (u t) +
          q t * (deriv φ (u t) * (aBar * s t))) t :=
      hq_t.fun_mul hφu_t
    rw [hψ₀_t.deriv]
    have hs2 : (s t) ^ 2 = M t := Real.sq_sqrt ht_pos.le
    have hs_ne : s t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    have hm_ne : M t ≠ 0 := ht_pos.ne'
    rw [← hs2]
    field_simp
  have hM1 := hasDerivAt_of_two hM
  have hM2 := hasDerivAt_deriv_of_two hM
  have hu1 := hasDerivAt_of_two hu
  have hdux : deriv u x = aBar * s x := hdu.self_of_nhds
  have hq_x : HasDerivAt q (deriv M x / (4 * M x) * q x) x :=
    hasDerivAt_rpow_quarter hM_pos hM1.differentiableAt
  have hs_x : HasDerivAt s (deriv M x / (2 * s x)) x := by
    have hcomp := (Real.hasDerivAt_sqrt hM_pos.ne').comp x hM1
    rw [Function.comp_def] at hcomp
    exact hcomp.congr_deriv (by ring)
  have hA_x : HasDerivAt (fun t ↦ deriv M t / (4 * (M t) ^ 2))
      ((deriv (deriv M) x * (4 * (M x) ^ 2) -
        deriv M x * (4 * (2 * (M x) ^ 1 * deriv M x))) / (4 * (M x) ^ 2) ^ 2) x :=
    hM2.fun_div ((hM1.fun_pow 2).const_mul 4) (by positivity)
  have hφu_x : HasDerivAt (fun t ↦ φ (u t)) (deriv φ (u x) * (aBar * s x)) x := by
    have hcomp := (hasDerivAt_of_two hφ).comp x hu1
    rw [Function.comp_def, hdux] at hcomp
    exact hcomp
  have hB_x : HasDerivAt (fun t ↦ aBar / s t)
      ((-aBar * (deriv M x / (2 * s x))) / (s x) ^ 2) x := by
    simpa only [zero_mul, zero_sub, neg_mul] using
      (hasDerivAt_const x aBar).fun_div hs_x (Real.sqrt_pos.mpr hM_pos).ne'
  have hdφu_x : HasDerivAt (fun t ↦ deriv φ (u t))
      (deriv (deriv φ) (u x) * (aBar * s x)) x := by
    have hcomp := (hasDerivAt_deriv_of_two hφ).comp x hu1
    rw [Function.comp_def, hdux] at hcomp
    exact hcomp
  have hR_x := hq_x.fun_mul ((hA_x.fun_mul hφu_x).fun_add (hB_x.fun_mul hdφu_x))
  rw [pdmSchrodingerOp_apply, hev.deriv_eq, hR_x.deriv, pctEffectivePotential_apply,
    ODE.schrodingerOp_apply]
  have hs2x : (s x) ^ 2 = M x := Real.sq_sqrt hM_pos.le
  have hsx_ne : s x ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
  have hmx_ne : M x ≠ 0 := hM_pos.ne'
  dsimp only [ψ₀, q]
  rw [← hs2x]
  field_simp
  ring

/-- Specialization of `pdmSchrodingerOp_pct_eq` to a coordinate map `u(x) = aBar * v(x) + bBar`
where `v` is a local primitive of `√M`. -/
theorem pdmSchrodingerOp_pct_of_primitive {M U v φ : ℝ → ℝ} {aBar bBar cBar c x : ℝ}
    (hM_pos : 0 < M x) (hM : ContDiffAt ℝ 2 M x)
    (hv : ∀ᶠ t in 𝓝 x, HasDerivAt v (Real.sqrt (M t)) t)
    (hφ : ContDiffAt ℝ 2 φ (aBar * v x + bBar)) :
    pdmSchrodingerOp M (pctEffectivePotential M U (fun t ↦ aBar * v t + bBar) aBar cBar)
      (pctWavefunction M (fun t ↦ aBar * v t + bBar) c φ) x =
      c * (M x) ^ (1 / 4 : ℝ) *
        (aBar ^ 2 * ODE.schrodingerOp U φ (aBar * v x + bBar) +
          cBar * φ (aBar * v x + bBar)) := by
  have hu_deriv : ∀ᶠ t in 𝓝 x, HasDerivAt (fun r ↦ aBar * v r + bBar)
      (aBar * Real.sqrt (M t)) t :=
    hv.mono fun _ ht ↦ (ht.const_mul aBar).add_const bBar
  have hM1 : ContDiffAt ℝ 1 M x := hM.of_le (by norm_num)
  have hu_C2 : ContDiffAt ℝ 2 (fun t ↦ aBar * v t + bBar) x :=
    contDiffAt_two_of_eventually_hasDerivAt hu_deriv
      (contDiffAt_const.mul (hM1.sqrt hM_pos.ne'))
  exact pdmSchrodingerOp_pct_eq hM_pos hM hu_C2 (hu_deriv.mono fun _ ht ↦ ht.deriv) hφ

/-- Eigenvalue transformation under the point canonical transformation: an eigenfunction `φ` of
`ODE.schrodingerOp U` at eigenvalue `eps` maps to an eigenfunction `pctWavefunction M u c φ`
of `pdmSchrodingerOp` at eigenvalue `pctEnergy aBar cBar eps`. -/
theorem pdmSchrodingerOp_pct_eigenvalue {M U u φ : ℝ → ℝ} {aBar cBar c eps x : ℝ}
    (hM_pos : 0 < M x) (hM : ContDiffAt ℝ 2 M x) (hu : ContDiffAt ℝ 2 u x)
    (hdu : ∀ᶠ t in 𝓝 x, deriv u t = aBar * Real.sqrt (M t))
    (hφ : ContDiffAt ℝ 2 φ (u x)) (heig : ODE.schrodingerOp U φ (u x) = eps * φ (u x)) :
    pdmSchrodingerOp M (pctEffectivePotential M U u aBar cBar)
      (pctWavefunction M u c φ) x =
      pctEnergy aBar cBar eps * pctWavefunction M u c φ x := by
  rw [pdmSchrodingerOp_pct_eq hM_pos hM hu hdu hφ, heig, pctEnergy_apply, pctWavefunction_apply]
  ring

/-! ### 3. Norm Preservation and Interval Integral Bridges -/

/-- Strict monotonicity of the PCT coordinate map `u` on an open interval `Ioo α β` when
`aBar > 0` and `M > 0` on `Ioo α β`. -/
theorem pct_strictMonoOn_Ioo {M u : ℝ → ℝ} {α β aBar : ℝ}
    (ha : 0 < aBar) (hM : ∀ x ∈ Ioo α β, 0 < M x)
    (hu : ∀ x ∈ Ioo α β, HasDerivAt u (aBar * Real.sqrt (M x)) x) :
    StrictMonoOn u (Ioo α β) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo α β)
    (fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hu x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ mul_pos ha (Real.sqrt_pos.mpr (hM x (interior_subset hx))))

private lemma pct_sq_integrand_eq {M u φ ψ : ℝ → ℝ} {α β aBar : ℝ}
    (ha : 0 < aBar) (hM : ∀ x ∈ Ioo α β, 0 < M x)
    (hψ : ∀ x ∈ Ioo α β, ψ x = Real.sqrt aBar * (M x) ^ (1 / 4 : ℝ) * φ (u x))
    {x : ℝ} (hx : x ∈ Ioo α β) :
    |aBar * Real.sqrt (M x)| • (φ (u x)) ^ 2 = (ψ x) ^ 2 := by
  have hm_le : 0 ≤ M x := (hM x hx).le
  have hq2 : ((M x) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (M x) := by
    calc
      ((M x) ^ (1 / 4 : ℝ)) ^ 2 = ((M x) ^ (1 / 4 : ℝ)) ^ (2 : ℝ) := by norm_cast
      _ = (M x) ^ ((1 / 4 : ℝ) * 2) := (Real.rpow_mul hm_le _ _).symm
      _ = (M x) ^ (1 / 2 : ℝ) := by norm_num
      _ = Real.sqrt (M x) := (Real.sqrt_eq_rpow _).symm
  rw [smul_eq_mul, abs_of_pos (mul_pos ha (Real.sqrt_pos.mpr (hM x hx))), hψ x hx]
  calc
    aBar * Real.sqrt (M x) * (φ (u x)) ^ 2 =
        (Real.sqrt aBar) ^ 2 * ((M x) ^ (1 / 4 : ℝ)) ^ 2 * (φ (u x)) ^ 2 := by
      rw [Real.sq_sqrt ha.le, hq2]
    _ = (Real.sqrt aBar * (M x) ^ (1 / 4 : ℝ) * φ (u x)) ^ 2 := by ring

/-- $L^2$-norm preservation on `(α, β)` under the point canonical transformation with
normalization factor `√aBar`. -/
theorem integral_pct_norm_sq_Ioo {M u φ ψ : ℝ → ℝ} {α β aBar : ℝ}
    (ha : 0 < aBar) (hM : ∀ x ∈ Ioo α β, 0 < M x)
    (hu : ∀ x ∈ Ioo α β, HasDerivAt u (aBar * Real.sqrt (M x)) x)
    (hψ : ∀ x ∈ Ioo α β, ψ x = Real.sqrt aBar * (M x) ^ (1 / 4 : ℝ) * φ (u x)) :
    ∫ x in Ioo α β, (ψ x) ^ 2 = ∫ s in u '' Ioo α β, (φ s) ^ 2 := by
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x hx ↦ (hu x hx).hasDerivWithinAt) (pct_strictMonoOn_Ioo ha hM hu).injOn
    (fun s ↦ (φ s) ^ 2)
  rw [hcov]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
    (pct_sq_integrand_eq ha hM hψ hx).symm

/-- Specialized $L^2$-norm preservation on `(α, β)` for `pctWavefunction M u (Real.sqrt aBar) φ`.
-/
theorem integral_pctWavefunction_norm_sq_Ioo {M u φ : ℝ → ℝ} {α β aBar : ℝ}
    (ha : 0 < aBar) (hM : ∀ x ∈ Ioo α β, 0 < M x)
    (hu : ∀ x ∈ Ioo α β, HasDerivAt u (aBar * Real.sqrt (M x)) x) :
    ∫ x in Ioo α β, (pctWavefunction M u (Real.sqrt aBar) φ x) ^ 2 =
      ∫ s in u '' Ioo α β, (φ s) ^ 2 :=
  integral_pct_norm_sq_Ioo ha hM hu fun _ _ ↦ pctWavefunction_apply M u (Real.sqrt aBar) φ _

/-- Equivalence of `IntegrableOn` for `(ψ x) ^ 2` on `Ioo α β` and `(φ s) ^ 2` on `u '' Ioo α β`
under the point canonical transformation. -/
theorem integrableOn_pct_norm_sq_Ioo_iff {M u φ ψ : ℝ → ℝ} {α β aBar : ℝ}
    (ha : 0 < aBar) (hM : ∀ x ∈ Ioo α β, 0 < M x)
    (hu : ∀ x ∈ Ioo α β, HasDerivAt u (aBar * Real.sqrt (M x)) x)
    (hψ : ∀ x ∈ Ioo α β, ψ x = Real.sqrt aBar * (M x) ^ (1 / 4 : ℝ) * φ (u x)) :
    IntegrableOn (fun x ↦ (ψ x) ^ 2) (Ioo α β) ↔
      IntegrableOn (fun s ↦ (φ s) ^ 2) (u '' Ioo α β) := by
  have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun x hx ↦ (hu x hx).hasDerivWithinAt) (pct_strictMonoOn_Ioo ha hM hu).injOn
    (fun s ↦ (φ s) ^ 2)
  rw [hiff]
  exact integrableOn_congr_fun (fun x hx ↦ (pct_sq_integrand_eq ha hM hψ hx).symm)
    measurableSet_Ioo

/-- Specialized `IntegrableOn` equivalence for `pctWavefunction M u (Real.sqrt aBar) φ`. -/
theorem integrableOn_pctWavefunction_norm_sq_Ioo_iff {M u φ : ℝ → ℝ} {α β aBar : ℝ}
    (ha : 0 < aBar) (hM : ∀ x ∈ Ioo α β, 0 < M x)
    (hu : ∀ x ∈ Ioo α β, HasDerivAt u (aBar * Real.sqrt (M x)) x) :
    IntegrableOn (fun x ↦ (pctWavefunction M u (Real.sqrt aBar) φ x) ^ 2) (Ioo α β) ↔
      IntegrableOn (fun s ↦ (φ s) ^ 2) (u '' Ioo α β) :=
  integrableOn_pct_norm_sq_Ioo_iff ha hM hu
    fun _ _ ↦ pctWavefunction_apply M u (Real.sqrt aBar) φ _

/-! ### 4. Domain-Authentic Non-Vacuity Witness -/

/-- Non-vacuity witness on `x ∈ (-1, 1)` for `M(x) = (1 - x^2)^(-2)`, `u(x) = artanh x`,
`aBar = 1`, `U(u) = -2 / (cosh u)^2`, and `φ(u) = (cosh u)⁻¹`: confirms `0 < M x`, the
intertwining identity `pdmSchrodingerOp_pct_eq`, `pctEffectivePotential = -1`,
`pctWavefunction = 1`, and the resulting PDM eigenvalue `-1`. -/
theorem pct_tanh_witness {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    let M : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (-2 : ℤ)
    let U : ℝ → ℝ := fun s ↦ -2 / (Real.cosh s) ^ 2
    let φ : ℝ → ℝ := fun s ↦ (Real.cosh s)⁻¹
    0 < M x ∧
      pdmSchrodingerOp M (pctEffectivePotential M U Real.artanh 1 0)
        (pctWavefunction M Real.artanh 1 φ) x =
        (M x) ^ (1 / 4 : ℝ) * ODE.schrodingerOp U φ (Real.artanh x) ∧
      pctEffectivePotential M U Real.artanh 1 0 x = -1 ∧
      pctWavefunction M Real.artanh 1 φ x = 1 ∧
      pdmSchrodingerOp M (pctEffectivePotential M U Real.artanh 1 0)
        (pctWavefunction M Real.artanh 1 φ) x =
        pctEnergy 1 0 (-1) * pctWavefunction M Real.artanh 1 φ x := by
  intro M U φ
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hM_eq : M = fun t ↦ ((1 - t ^ 2) ^ 2)⁻¹ := by
    ext t
    simp [M, zpow_neg]
  have hM_pos : 0 < M x := by
    rw [hM_eq]
    exact inv_pos.mpr (sq_pos_of_pos h1x)
  have hM_C2 : ContDiffAt ℝ 2 M x := by
    rw [hM_eq]
    have hbase : ContDiffAt ℝ 2 (fun t : ℝ ↦ 1 - t ^ 2) x :=
      contDiffAt_const.sub (contDiffAt_id.pow 2)
    exact (hbase.pow 2).inv (pow_ne_zero 2 h1x.ne')
  have h_artanh_deriv : ∀ᶠ t in 𝓝 x, HasDerivAt Real.artanh (1 - t ^ 2)⁻¹ t :=
    (isOpen_Ioo.eventually_mem hx).mono fun _ ht ↦ Real.hasDerivAt_artanh ht
  have hdu_ev : ∀ᶠ t in 𝓝 x, deriv Real.artanh t = 1 * Real.sqrt (M t) := by
    filter_upwards [isOpen_Ioo.eventually_mem hx] with t ht
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsq : Real.sqrt (M t) = (1 - t ^ 2)⁻¹ := by
      rw [hM_eq, Real.sqrt_inv, Real.sqrt_sq h1t.le]
    rw [one_mul, hsq, Real.deriv_artanh ht]
  have hu_C2 : ContDiffAt ℝ 2 Real.artanh x := by
    have hinv1 : ContDiffAt ℝ 1 (fun t : ℝ ↦ (1 - t ^ 2)⁻¹) x :=
      (contDiffAt_const.sub (contDiffAt_id.pow 2)).inv h1x.ne'
    exact contDiffAt_two_of_eventually_hasDerivAt h_artanh_deriv hinv1
  have hφ_C2 : ContDiffAt ℝ 2 φ (Real.artanh x) :=
    Real.contDiff_cosh.contDiffAt.inv (Real.cosh_pos _).ne'
  have hpct := pdmSchrodingerOp_pct_eq (U := U) (aBar := 1) (cBar := 0) (c := 1)
    hM_pos hM_C2 hu_C2 hdu_ev hφ_C2
  have hpct' : pdmSchrodingerOp M (pctEffectivePotential M U Real.artanh 1 0)
      (pctWavefunction M Real.artanh 1 φ) x =
      (M x) ^ (1 / 4 : ℝ) * ODE.schrodingerOp U φ (Real.artanh x) := by
    simpa only [one_mul, one_pow, zero_mul, add_zero] using hpct
  have hd_cosh_inv : ∀ s : ℝ, deriv φ s = -Real.tanh s * (Real.cosh s)⁻¹ :=
    fun s ↦ (Real.hasDerivAt_inv_cosh s).deriv
  have hd2_cosh_inv : deriv (deriv φ) (Real.artanh x) =
      (1 - 2 / (Real.cosh (Real.artanh x)) ^ 2) * (Real.cosh (Real.artanh x))⁻¹ := by
    have hfun : deriv φ = fun s ↦ -Real.tanh s * (Real.cosh s)⁻¹ := funext hd_cosh_inv
    rw [hfun]
    have h1 : HasDerivAt (fun s ↦ -Real.tanh s)
        (-(1 / Real.cosh (Real.artanh x) ^ 2)) (Real.artanh x) :=
      (Real.hasDerivAt_tanh (Real.artanh x)).neg
    rw [(h1.fun_mul (Real.hasDerivAt_inv_cosh (Real.artanh x))).deriv]
    have hcsq : (Real.cosh (Real.artanh x)) ^ 2 - (Real.sinh (Real.artanh x)) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq _
    have hc_ne : Real.cosh (Real.artanh x) ≠ 0 := (Real.cosh_pos _).ne'
    have htanh : Real.tanh (Real.artanh x) =
        Real.sinh (Real.artanh x) / Real.cosh (Real.artanh x) :=
      Real.tanh_eq_sinh_div_cosh _
    rw [htanh]
    field_simp
    nlinarith [hcsq]
  have heig : ODE.schrodingerOp U φ (Real.artanh x) = (-1) * φ (Real.artanh x) := by
    rw [ODE.schrodingerOp_apply, hd2_cosh_inv]
    dsimp [U, φ]
    ring
  have hwf : pctWavefunction M Real.artanh 1 φ x = 1 := by
    rw [pctWavefunction_apply, one_mul]
    dsimp [φ]
    have hc : (Real.cosh (Real.artanh x))⁻¹ = √(1 - x ^ 2) := by
      rw [Real.cosh_artanh hx, one_div, inv_inv]
    rw [hM_eq, hc, Real.sqrt_eq_rpow]
    rw [Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul h1x.le]
    have h14 : ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 := by norm_num
    rw [h14]
    have hpos_half : (1 - x ^ 2) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1x _).ne'
    exact inv_mul_cancel₀ hpos_half
  have hM_deriv_pt : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt M (4 * t / (1 - t ^ 2) ^ 3) t := by
    intro t ht
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsub : HasDerivAt (fun r : ℝ ↦ (1 - r ^ 2) ^ 2) (-4 * t * (1 - t ^ 2)) t := by
      have hb : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (0 - 2 * t ^ 1) t :=
        (hasDerivAt_const t 1).sub (hasDerivAt_pow 2 t)
      exact (hb.pow 2).congr_deriv (by ring)
    have hinv := hsub.inv (pow_ne_zero 2 h1t.ne')
    rw [hM_eq]
    refine hinv.congr_deriv ?_
    have hne : 1 - t ^ 2 ≠ 0 := h1t.ne'
    field_simp
  have hM_deriv_ev : deriv M =ᶠ[𝓝 x] fun t ↦ 4 * t / (1 - t ^ 2) ^ 3 :=
    (isOpen_Ioo.eventually_mem hx).mono fun t ht ↦ (hM_deriv_pt t ht).deriv
  have hM_deriv_x : deriv M x = 4 * x / (1 - x ^ 2) ^ 3 := (hM_deriv_pt x hx).deriv
  have hM_deriv2_x : deriv (deriv M) x =
      (4 * (1 - x ^ 2) ^ 3 - 4 * x * (3 * (1 - x ^ 2) ^ 2 * (-2 * x))) /
        ((1 - x ^ 2) ^ 3) ^ 2 := by
    rw [hM_deriv_ev.deriv_eq]
    have hnum : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul 4
    have hden : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ 3)
        (3 * (1 - x ^ 2) ^ 2 * (-2 * x)) x := by
      have hb : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (0 - 2 * x ^ 1) x :=
        (hasDerivAt_const x 1).sub (hasDerivAt_pow 2 x)
      refine (hb.pow 3).congr_deriv ?_
      ring
    exact (hnum.div hden (pow_ne_zero 3 h1x.ne')).deriv
  have hV : pctEffectivePotential M U Real.artanh 1 0 x = -1 := by
    rw [pctEffectivePotential_apply]
    dsimp [U]
    rw [Real.cosh_artanh hx, hM_deriv_x, hM_deriv2_x, hM_eq, one_pow, one_mul, add_zero]
    have hsq : (1 / √(1 - x ^ 2)) ^ 2 = (1 - x ^ 2)⁻¹ := by
      rw [div_pow, one_pow, Real.sq_sqrt h1x.le, one_div]
    rw [hsq]
    have h1x_ne : 1 - x ^ 2 ≠ 0 := h1x.ne'
    field_simp
    ring
  refine ⟨hM_pos, hpct', hV, hwf, ?_⟩
  rw [hpct', heig, pctEnergy_apply, pctWavefunction_apply]
  ring

end Papers.arxiv_2105_02707
