module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Berx, Joseph O. Indekeu, "The BLUES
   function method applied to partial differential equations and analytic approximants for
   interface growth under shear", arXiv:2103.08356 (v4), https://arxiv.org/abs/2103.08356, DOI:
   https://doi.org/10.1103/PhysRevResearch.3.033113. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08356.OperatorFramework
public import Papers.arxiv_2103_08356.GeneralNonlinearity
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Burgers–KPZ Shear Interface Growth with Gaussian Initial Condition

Formalizes Section 5.1 (`sec:interface`, "Gaussian initial condition") and Appendix A
(`app:interfaces`) of Berx and Indekeu (`arXiv:2103.08356v4`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Burgers–KPZ shear interface equation and residual**: the combined nonlinear PDE
   $\mathcal{N}_{t,x} u = u_t - D u_{xx} + \alpha u u_x + \beta u_x^2 = 0$ and its residual
   $\mathcal{R}_x u = -\alpha u u_x - \beta u_x^2$.
2. **Appendix A moment specializations and Duhamel reduction**: evaluation of the shifted
   Gaussian moments $\Xi$ for $(m, n) = (1, 1)$ (Burgers convection) and $(m, n) = (0, 2)$
   (KPZ lateral growth), and reduction of the first-order space-time Duhamel integral
   $B \ast \mathcal{R}_x u^{(0)}$ to one-dimensional time integrals.
3. **Closed-form first BLUES approximant $u^{(1)}(x,t)$**: fundamental-theorem-of-calculus
   evaluation of the Burgers and KPZ time integrals in terms of $\mathrm{erf}$ and Gaussians.
4. **Parity and integrated bump excess mass**: odd/even spatial symmetry of the Burgers and KPZ
   corrections, exact total spatial integral $\int_{\mathbb{R}} u^{(1)}(x,t)\,dx$, and
   monotonicity in $t > 0$ for $\beta \le 0$.

## Main declarations

- `shearInterfacePDE`, `shearInterfaceResidual`: Burgers–KPZ PDE and residual operators.
- `xi_burgers_eq`, `xi_kpz_eq`: Appendix A specializations of `shiftedGaussianMoment`.
- `burgersGaussianCorrectionTime`, `kpzGaussianCorrectionTime`,
  `bluesSpaceTimeConv_shearInterfaceResidual`: time-domain Duhamel integrals.
- `burgersGaussianClosedCorr`, `kpzGaussianClosedCorr`, `interfaceGaussianBluesOne`:
  closed-form Burgers, KPZ, and full first BLUES approximants.
- `burgersGaussianCorrectionTime_eq`, `kpzGaussianCorrectionTime_eq`,
  `bluesStep_shearInterface_gaussian`: exact evaluation of $u^{(1)}(x,t)$.
- `burgersGaussianClosedCorr_neg_x`, `kpzGaussianClosedCorr_neg_x`,
  `integral_interfaceGaussianBluesOne`, `monotoneOn_integral_interfaceGaussianBluesOne`:
  spatial parity, integrated bump excess mass, and temporal monotonicity.

## Source correspondence

- Section 5.1 (`sec:interface`, "Gaussian initial condition"), equations `(655)`, `(666)`,
  `(672)`, `(683)`–`(685)`, `(696)` in `BLUESPDE21JulyResub.tex`.
- Appendix A (`app:interfaces`, "First approximant for the minimalistic interface growth model
  under shear"), equations `(842)`–`(886)` in `BLUESPDE21JulyResub.tex`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2103_08356

open MeasureTheory intervalIntegral

@[expose] public section

/-! ### 1. Burgers–KPZ Shear Interface PDE and Residual Operator -/

/-- Nonlinear Burgers–KPZ operator
$\mathcal{N}_{t,x} u = u_t - D u_{xx} + \alpha u u_x + \beta u_x^2$
modeling interface growth under externally imposed linear shear flow. -/
noncomputable def shearInterfacePDE (D α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  linearHeatOp D u x t + α * u x t * deriv (fun z ↦ u z t) x +
    β * (deriv (fun z ↦ u z t) x) ^ 2

theorem shearInterfacePDE_def (D α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    shearInterfacePDE D α β u x t =
      linearHeatOp D u x t + α * u x t * deriv (fun z ↦ u z t) x +
        β * (deriv (fun z ↦ u z t) x) ^ 2 :=
  rfl

@[simp]
theorem shearInterfacePDE_apply (D α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    shearInterfacePDE D α β u x t =
      linearHeatOp D u x t + α * u x t * deriv (fun z ↦ u z t) x +
        β * (deriv (fun z ↦ u z t) x) ^ 2 :=
  rfl

/-- Nonlinear residual operator $\mathcal{R}_x u = -\alpha u u_x - \beta u_x^2$ for the
Burgers–KPZ shear interface equation, decomposed into $(m,n) = (1,1)$ and $(0,2)$ terms. -/
noncomputable def shearInterfaceResidual (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -α * generalResidual 1 1 u x t - β * generalResidual 0 2 u x t

theorem shearInterfaceResidual_def (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    shearInterfaceResidual α β u x t =
      -α * generalResidual 1 1 u x t - β * generalResidual 0 2 u x t :=
  rfl

@[simp]
theorem shearInterfaceResidual_apply (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    shearInterfaceResidual α β u x t =
      -α * generalResidual 1 1 u x t - β * generalResidual 0 2 u x t :=
  rfl

/-- The Burgers–KPZ residual equals $\mathcal{L}_{t,x} u - \mathcal{N}_{t,x} u$. -/
theorem shearInterfaceResidual_eq_residualOp (D α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    shearInterfaceResidual α β u x t =
      residualOp (linearHeatOp D) (shearInterfacePDE D α β) u x t := by
  simp only [shearInterfaceResidual_apply, residualOp_apply, linearHeatOp_apply,
    shearInterfacePDE_apply, generalResidual_apply, pow_one, pow_zero, one_mul]
  ring

/-- Explicit derivative form $\mathcal{R}_x u = -\alpha u u_x - \beta u_x^2$ of the
Burgers–KPZ residual. -/
theorem shearInterfaceResidual_eq_explicit (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    shearInterfaceResidual α β u x t =
      -α * u x t * deriv (fun z ↦ u z t) x - β * (deriv (fun z ↦ u z t) x) ^ 2 := by
  simp only [shearInterfaceResidual_apply, generalResidual_apply, pow_one, pow_zero, one_mul]
  ring

/-! ### 2. Appendix A Moment Specializations and Duhamel Reduction -/

private lemma spreadVarSq_pos_of_nonneg {σ D s : ℝ} (hσ : 0 < σ) (hD : 0 < D) (hs : 0 ≤ s) :
    0 < spreadVarSq σ D s := by
  rw [spreadVarSq_apply]; positivity

private lemma shiftVarSq_two_pos {σ D t s : ℝ} (hσ : 0 < σ) (hD : 0 < D) (hs0 : 0 ≤ s)
    (hst : s ≤ t) (m n : ℕ) (hmn : ((m + n : ℕ) : ℝ) = 2) :
    0 < generalShiftVarSq σ D m n t s := by
  have hS : 0 < spreadVarSq σ D s := spreadVarSq_pos_of_nonneg hσ hD hs0
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hcast : (m : ℝ) + (n : ℝ) = 2 := by exact_mod_cast hmn
  rw [generalShiftVarSq_apply, hcast]; positivity

/-- Appendix A evaluation of the first shifted Gaussian moment $\Xi$ for the Burgers
nonlinearity $(m, n) = (1, 1)$ when $\sigma > 0$, $D > 0$, and $0 \le s < t$. -/
theorem xi_burgers_eq {σ D t s : ℝ} (hσ : 0 < σ) (hD : 0 < D) (hs0 : 0 ≤ s) (hst : s < t)
    (x : ℝ) :
    shiftedGaussianMoment (generalQuadRate σ D 1 1 t s)
        (generalShiftCoeff σ D 1 1 t s * x) 1 =
      (Real.sqrt Real.pi * Real.sqrt (2 * D * (t - s)) / 2) *
        (Real.sqrt (spreadVarSq σ D s) ^ 3 /
          Real.sqrt (generalShiftVarSq σ D 1 1 t s) ^ 3) * x := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hA : 0 < spreadVarSq σ D s := spreadVarSq_pos_of_nonneg hσ hD hs0
  have hB : 0 < generalShiftVarSq σ D 1 1 t s :=
    shiftVarSq_two_pos hσ hD hs0 hst.le 1 1 (by norm_num)
  have hα : 0 < generalQuadRate σ D 1 1 t s := by rw [generalQuadRate_apply]; positivity
  have hsqA_ne : Real.sqrt (spreadVarSq σ D s) ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hsqB_ne : Real.sqrt (generalShiftVarSq σ D 1 1 t s) ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
  rw [shiftedGaussianMoment_one hα]
  have hpi_div :
      Real.pi / generalQuadRate σ D 1 1 t s =
        (Real.pi * (2 * D * (t - s)) * spreadVarSq σ D s) /
          generalShiftVarSq σ D 1 1 t s := by
    rw [generalQuadRate_apply]; field_simp [hD.ne', hts.ne', hA.ne', hB.ne']; norm_num
  have hsqrt_pi :
      Real.sqrt (Real.pi / generalQuadRate σ D 1 1 t s) =
        Real.sqrt Real.pi * Real.sqrt (2 * D * (t - s)) * Real.sqrt (spreadVarSq σ D s) /
          Real.sqrt (generalShiftVarSq σ D 1 1 t s) := by
    rw [hpi_div, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul Real.pi_pos.le]
  rw [hsqrt_pi, generalShiftCoeff_apply]
  field_simp [hsqA_ne, hsqB_ne]
  rw [Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]; ring

/-- Appendix A evaluation of the second shifted Gaussian moment $\Xi$ for the KPZ
nonlinearity $(m, n) = (0, 2)$ when $\sigma > 0$, $D > 0$, and $0 \le s < t$. -/
theorem xi_kpz_eq {σ D t s : ℝ} (hσ : 0 < σ) (hD : 0 < D) (hs0 : 0 ≤ s) (hst : s < t)
    (x : ℝ) :
    shiftedGaussianMoment (generalQuadRate σ D 0 2 t s)
        (generalShiftCoeff σ D 0 2 t s * x) 2 =
      Real.sqrt (2 * D * (t - s)) * (Real.sqrt Real.pi / 2) *
        (Real.sqrt (spreadVarSq σ D s) ^ 3 /
          Real.sqrt (generalShiftVarSq σ D 0 2 t s) ^ 3) *
        (2 * D * (t - s) + (x ^ 2 / 2) *
          (spreadVarSq σ D s / generalShiftVarSq σ D 0 2 t s)) := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hA : 0 < spreadVarSq σ D s := spreadVarSq_pos_of_nonneg hσ hD hs0
  have hB : 0 < generalShiftVarSq σ D 0 2 t s :=
    shiftVarSq_two_pos hσ hD hs0 hst.le 0 2 (by norm_num)
  have hα : 0 < generalQuadRate σ D 0 2 t s := by rw [generalQuadRate_apply]; positivity
  have hsqA_ne : Real.sqrt (spreadVarSq σ D s) ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hsqB_ne : Real.sqrt (generalShiftVarSq σ D 0 2 t s) ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
  rw [shiftedGaussianMoment_two hα]
  have hpi_div :
      Real.pi / generalQuadRate σ D 0 2 t s =
        (Real.pi * (2 * D * (t - s)) * spreadVarSq σ D s) /
          generalShiftVarSq σ D 0 2 t s := by
    rw [generalQuadRate_apply]; field_simp [hD.ne', hts.ne', hA.ne', hB.ne']; norm_num
  have hsqrt_pi :
      Real.sqrt (Real.pi / generalQuadRate σ D 0 2 t s) =
        Real.sqrt Real.pi * Real.sqrt (2 * D * (t - s)) * Real.sqrt (spreadVarSq σ D s) /
          Real.sqrt (generalShiftVarSq σ D 0 2 t s) := by
    rw [hpi_div, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul Real.pi_pos.le]
  have hquad :
      (generalShiftCoeff σ D 0 2 t s * x) ^ 2 + 1 / (2 * generalQuadRate σ D 0 2 t s) =
        (spreadVarSq σ D s / (2 * generalShiftVarSq σ D 0 2 t s)) *
          (2 * D * (t - s) + (x ^ 2 / 2) *
            (spreadVarSq σ D s / generalShiftVarSq σ D 0 2 t s)) := by
    rw [generalShiftCoeff_apply, generalQuadRate_apply]
    field_simp [hD.ne', hts.ne', hA.ne', hB.ne']; ring
  rw [hsqrt_pi, hquad]
  field_simp [hsqA_ne, hsqB_ne]
  rw [Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]; ring

/-- One-dimensional time integral representing the first-order Burgers convective correction
$B \ast (-\alpha u^{(0)} u_x^{(0)})$ in Appendix A equation `(849)`. -/
noncomputable def burgersGaussianCorrectionTime (σ D α x t : ℝ) : ℝ :=
  (α * x / (4 * Real.sqrt 2 * Real.pi)) *
    ∫ s in (0 : ℝ)..t,
      Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 1 1 t s)) /
        (Real.sqrt (spreadVarSq σ D s) * Real.sqrt (generalShiftVarSq σ D 1 1 t s) ^ 3)

theorem burgersGaussianCorrectionTime_def (σ D α x t : ℝ) :
    burgersGaussianCorrectionTime σ D α x t =
      (α * x / (4 * Real.sqrt 2 * Real.pi)) *
        ∫ s in (0 : ℝ)..t,
          Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 1 1 t s)) /
            (Real.sqrt (spreadVarSq σ D s) * Real.sqrt (generalShiftVarSq σ D 1 1 t s) ^ 3) :=
  rfl

@[simp]
theorem burgersGaussianCorrectionTime_apply (σ D α x t : ℝ) :
    burgersGaussianCorrectionTime σ D α x t =
      (α * x / (4 * Real.sqrt 2 * Real.pi)) *
        ∫ s in (0 : ℝ)..t,
          Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 1 1 t s)) /
            (Real.sqrt (spreadVarSq σ D s) * Real.sqrt (generalShiftVarSq σ D 1 1 t s) ^ 3) :=
  rfl

/-- One-dimensional time integral representing the first-order KPZ lateral-growth correction
$B \ast (-\beta (u_x^{(0)})^2)$ in Appendix A equation `(865)`. -/
noncomputable def kpzGaussianCorrectionTime (σ D β x t : ℝ) : ℝ :=
  -(β / (4 * Real.pi * Real.sqrt 2)) *
    ∫ s in (0 : ℝ)..t,
      (Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 0 2 t s)) /
        (Real.sqrt (spreadVarSq σ D s) ^ 3 * Real.sqrt (generalShiftVarSq σ D 0 2 t s) ^ 3)) *
        (2 * D * (t - s) + spreadVarSq σ D s * x ^ 2 /
          (2 * generalShiftVarSq σ D 0 2 t s))

theorem kpzGaussianCorrectionTime_def (σ D β x t : ℝ) :
    kpzGaussianCorrectionTime σ D β x t =
      -(β / (4 * Real.pi * Real.sqrt 2)) *
        ∫ s in (0 : ℝ)..t,
          (Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 0 2 t s)) /
            (Real.sqrt (spreadVarSq σ D s) ^ 3 * Real.sqrt (generalShiftVarSq σ D 0 2 t s) ^ 3)) *
            (2 * D * (t - s) + spreadVarSq σ D s * x ^ 2 /
              (2 * generalShiftVarSq σ D 0 2 t s)) :=
  rfl

@[simp]
theorem kpzGaussianCorrectionTime_apply (σ D β x t : ℝ) :
    kpzGaussianCorrectionTime σ D β x t =
      -(β / (4 * Real.pi * Real.sqrt 2)) *
        ∫ s in (0 : ℝ)..t,
          (Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 0 2 t s)) /
            (Real.sqrt (spreadVarSq σ D s) ^ 3 * Real.sqrt (generalShiftVarSq σ D 0 2 t s) ^ 3)) *
            (2 * D * (t - s) + spreadVarSq σ D s * x ^ 2 /
              (2 * generalShiftVarSq σ D 0 2 t s)) :=
  rfl

private lemma integrable_pow_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Integrable (fun y : ℝ ↦ y ^ n * Real.exp (-a * y ^ 2)) := by
  have hn : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos : Integrable (fun y : ℝ ↦ y ^ (n : ℝ) * Real.exp (-a * y ^ 2)) :=
    integrable_rpow_mul_exp_neg_mul_sq ha hn
  have hneg : Integrable (fun y : ℝ ↦ (-y) ^ (n : ℝ) * Real.exp (-a * (-y) ^ 2)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding |>.mpr hpos
  refine (hpos.norm.add hneg.norm).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  rcases le_or_gt 0 y with hy | hy
  · have hle : |y| ^ n * Real.exp (-a * y ^ 2) ≤ ‖y ^ (n : ℝ) * Real.exp (-a * y ^ 2)‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hy _),
        abs_of_pos (Real.exp_pos _), abs_of_nonneg hy, Real.rpow_natCast]
    exact hle.trans (le_add_of_nonneg_right (norm_nonneg _))
  · have hny : 0 ≤ -y := neg_nonneg.mpr hy.le
    have hle : |y| ^ n * Real.exp (-a * y ^ 2) ≤
        ‖(-y) ^ (n : ℝ) * Real.exp (-a * (-y) ^ 2)‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hny _),
        abs_of_pos (Real.exp_pos _), Real.rpow_natCast, abs_of_neg hy, neg_sq]
    exact hle.trans (le_add_of_nonneg_left (norm_nonneg _))

private lemma integrable_heatKernel1D_mul_generalResidual {σ D t s : ℝ} (hσ : 0 < σ) (hD : 0 < D)
    (hs : 0 < s) (hst : s < t) {m n : ℕ} (hmn : 1 ≤ m + n) (x : ℝ) :
    Integrable (fun y : ℝ ↦
      heatKernel1D D (x - y) (t - s) * generalResidual m n (generalBluesZero σ D) y s) := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hA : 0 < spreadVarSq σ D s := spreadVarSq_pos_of_nonneg hσ hD hs.le
  have hmn_pos : (0 : ℝ) < (m + n : ℝ) := by exact_mod_cast hmn
  set a : ℝ := (m + n : ℝ) / (2 * spreadVarSq σ D s)
  have ha : 0 < a := by dsimp [a]; positivity
  set C : ℝ :=
    (1 / Real.sqrt (4 * Real.pi * D * (t - s))) *
      (1 / ((2 * Real.pi) ^ ((m + n : ℝ) / 2) * Real.sqrt (spreadVarSq σ D s) ^ (m + 3 * n)))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ heatKernel1D D (x - y) (t - s) *
        generalResidual m n (generalBluesZero σ D) y s) volume := by
    have heq :
        (fun y : ℝ ↦ heatKernel1D D (x - y) (t - s) *
          generalResidual m n (generalBluesZero σ D) y s) =
          fun y : ℝ ↦
            (Real.exp (-(x - y) ^ 2 / (4 * D * (t - s))) /
              Real.sqrt (4 * Real.pi * D * (t - s))) *
            ((-1 : ℝ) ^ n * (y ^ n *
              Real.exp (-((m + n : ℝ) * y ^ 2) / (2 * spreadVarSq σ D s)) /
              ((2 * Real.pi) ^ ((m + n : ℝ) / 2) *
                Real.sqrt (spreadVarSq σ D s) ^ (m + 3 * n)))) := by
      ext y; rw [heatKernel1D_apply, generalResidual_bluesZero hσ hD hs m n y]
    rw [heq]; exact Continuous.aestronglyMeasurable (by fun_prop)
  refine ((integrable_pow_mul_exp_neg_sq ha n).norm.const_mul C).mono'
    hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [generalResidual_bluesZero hσ hD hs m n y, heatKernel1D_apply, Real.norm_eq_abs,
    abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div,
    abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
    abs_of_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (pow_pos (Real.sqrt_pos.mpr hA) _))]
  have hexp_le : Real.exp (-(x - y) ^ 2 / (4 * D * (t - s))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hexp_eq :
      Real.exp (-((m + n : ℝ) * y ^ 2) / (2 * spreadVarSq σ D s)) = Real.exp (-a * y ^ 2) := by
    congr 1; dsimp [a]; ring
  rw [hexp_eq, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  calc (Real.exp (-(x - y) ^ 2 / (4 * D * (t - s))) / Real.sqrt (4 * Real.pi * D * (t - s))) *
        (|y| ^ n * Real.exp (-a * y ^ 2) /
          ((2 * Real.pi) ^ ((m + n : ℝ) / 2) * Real.sqrt (spreadVarSq σ D s) ^ (m + 3 * n)))
      ≤ (1 / Real.sqrt (4 * Real.pi * D * (t - s))) *
          (|y| ^ n * Real.exp (-a * y ^ 2) /
            ((2 * Real.pi) ^ ((m + n : ℝ) / 2) *
              Real.sqrt (spreadVarSq σ D s) ^ (m + 3 * n))) := by gcongr
    _ = C * (|y| ^ n * Real.exp (-a * y ^ 2)) := by dsimp [C]; ring

private lemma two_mul_pi_rpow_three_halves :
    (2 * Real.pi) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 * Real.pi * Real.sqrt Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add h2pi, Real.rpow_one,
    ← Real.sqrt_eq_rpow, Real.sqrt_mul two_pos.le Real.pi]; ring

private lemma integral_heatKernel1D_mul_generalResidual_eq {σ D t s : ℝ} (hσ : 0 < σ)
    (hD : 0 < D) (hs : 0 < s) (hst : s < t) {m n : ℕ} (hmn : 1 ≤ m + n) (x : ℝ) :
    (∫ y : ℝ, heatKernel1D D (x - y) (t - s) * generalResidual m n (generalBluesZero σ D) y s) =
      ((-1 : ℝ) ^ n / (2 * Real.pi) ^ ((m + n + 1 : ℝ) / 2)) *
        (Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D m n t s)) /
          (Real.sqrt (2 * D * (t - s)) * Real.sqrt (spreadVarSq σ D s) ^ (m + 3 * n))) *
        shiftedGaussianMoment (generalQuadRate σ D m n t s)
          (generalShiftCoeff σ D m n t s * x) n := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hA : 0 < spreadVarSq σ D s := spreadVarSq_pos_of_nonneg hσ hD hs.le
  have hmn_pos : (0 : ℝ) < (m + n : ℝ) := by exact_mod_cast hmn
  have hB : 0 < generalShiftVarSq σ D m n t s := by rw [generalShiftVarSq_apply]; positivity
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hexp_y : ∀ y : ℝ,
      Real.exp (-(x - y) ^ 2 / (4 * D * (t - s))) *
          Real.exp (-((m + n : ℝ) * y ^ 2) / (2 * spreadVarSq σ D s)) =
        Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D m n t s)) *
          Real.exp (-generalQuadRate σ D m n t s *
            (y - generalShiftCoeff σ D m n t s * x) ^ 2) := by
    intro y; rw [← Real.exp_add, ← Real.exp_add]; congr 1
    simp only [generalQuadRate_apply, generalShiftCoeff_apply, generalShiftVarSq_apply]
    field_simp [hmn_pos.ne', hA.ne', hD.ne', hts.ne', hB.ne']; ring
  have h2pi_comb :
      Real.sqrt (4 * Real.pi * D * (t - s)) * (2 * Real.pi) ^ ((m + n : ℝ) / 2) =
        (2 * Real.pi) ^ ((m + n + 1 : ℝ) / 2) * Real.sqrt (2 * D * (t - s)) := by
    have hsplit2 : 4 * Real.pi * D * (t - s) = (2 * Real.pi) * (2 * D * (t - s)) := by ring
    rw [hsplit2, Real.sqrt_mul h2pi_pos.le, Real.sqrt_eq_rpow (2 * Real.pi),
      mul_right_comm ((2 * Real.pi) ^ (1 / 2 : ℝ)), ← Real.rpow_add h2pi_pos]
    congr 2; ring
  have hrew :
      (fun y : ℝ ↦ heatKernel1D D (x - y) (t - s) *
          generalResidual m n (generalBluesZero σ D) y s) =
        fun y : ℝ ↦
          (((-1 : ℝ) ^ n * Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D m n t s))) /
            ((2 * Real.pi) ^ ((m + n + 1 : ℝ) / 2) *
              (Real.sqrt (2 * D * (t - s)) * Real.sqrt (spreadVarSq σ D s) ^ (m + 3 * n)))) *
          (y ^ n * Real.exp (-generalQuadRate σ D m n t s *
            (y - generalShiftCoeff σ D m n t s * x) ^ 2)) := by
    ext y; rw [heatKernel1D_apply, generalResidual_bluesZero hσ hD hs m n y]
    calc (Real.exp (-(x - y) ^ 2 / (4 * D * (t - s))) / Real.sqrt (4 * Real.pi * D * (t - s))) *
          ((-1 : ℝ) ^ n *
            (y ^ n * Real.exp (-((m + n : ℝ) * y ^ 2) / (2 * spreadVarSq σ D s)) /
              ((2 * Real.pi) ^ ((m + n : ℝ) / 2) *
                Real.sqrt (spreadVarSq σ D s) ^ (m + 3 * n))))
        = ((-1 : ℝ) ^ n * y ^ n *
            (Real.exp (-(x - y) ^ 2 / (4 * D * (t - s))) *
              Real.exp (-((m + n : ℝ) * y ^ 2) / (2 * spreadVarSq σ D s)))) /
            ((Real.sqrt (4 * Real.pi * D * (t - s)) * (2 * Real.pi) ^ ((m + n : ℝ) / 2)) *
              Real.sqrt (spreadVarSq σ D s) ^ (m + 3 * n)) := by ring
      _ = (((-1 : ℝ) ^ n * Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D m n t s))) /
            ((2 * Real.pi) ^ ((m + n + 1 : ℝ) / 2) *
              (Real.sqrt (2 * D * (t - s)) * Real.sqrt (spreadVarSq σ D s) ^ (m + 3 * n)))) *
          (y ^ n * Real.exp (-generalQuadRate σ D m n t s *
            (y - generalShiftCoeff σ D m n t s * x) ^ 2)) := by rw [hexp_y, h2pi_comb]; ring
  rw [hrew, MeasureTheory.integral_const_mul, shiftedGaussianMoment_apply]; ring

private lemma continuousOn_burgersCorrectionIntegrand {σ D x t : ℝ} (hσ : 0 < σ) (hD : 0 < D)
    (ht : 0 < t) :
    ContinuousOn (fun s : ℝ ↦
      Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 1 1 t s)) /
        (Real.sqrt (spreadVarSq σ D s) * Real.sqrt (generalShiftVarSq σ D 1 1 t s) ^ 3))
      (Set.uIcc 0 t) := by
  rw [Set.uIcc_of_le ht.le]; intro s hs
  have hA : 0 < spreadVarSq σ D s := spreadVarSq_pos_of_nonneg hσ hD hs.1
  have hB : 0 < generalShiftVarSq σ D 1 1 t s :=
    shiftVarSq_two_pos hσ hD hs.1 hs.2 1 1 (by norm_num)
  have hden : Real.sqrt (spreadVarSq σ D s) * Real.sqrt (generalShiftVarSq σ D 1 1 t s) ^ 3 ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr hA).ne' (pow_ne_zero 3 (Real.sqrt_pos.mpr hB).ne')
  have h2B : 2 * generalShiftVarSq σ D 1 1 t s ≠ 0 := by positivity
  refine ContinuousAt.continuousWithinAt ?_
  simp only [generalShiftVarSq_apply, spreadVarSq_apply]; fun_prop (disch := assumption)

private lemma continuousOn_kpzCorrectionIntegrand {σ D x t : ℝ} (hσ : 0 < σ) (hD : 0 < D)
    (ht : 0 < t) :
    ContinuousOn (fun s : ℝ ↦
      (Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 0 2 t s)) /
        (Real.sqrt (spreadVarSq σ D s) ^ 3 * Real.sqrt (generalShiftVarSq σ D 0 2 t s) ^ 3)) *
        (2 * D * (t - s) + spreadVarSq σ D s * x ^ 2 /
          (2 * generalShiftVarSq σ D 0 2 t s)))
      (Set.uIcc 0 t) := by
  rw [Set.uIcc_of_le ht.le]; intro s hs
  have hA : 0 < spreadVarSq σ D s := spreadVarSq_pos_of_nonneg hσ hD hs.1
  have hB : 0 < generalShiftVarSq σ D 0 2 t s :=
    shiftVarSq_two_pos hσ hD hs.1 hs.2 0 2 (by norm_num)
  have hden :
      Real.sqrt (spreadVarSq σ D s) ^ 3 * Real.sqrt (generalShiftVarSq σ D 0 2 t s) ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 (Real.sqrt_pos.mpr hA).ne')
      (pow_ne_zero 3 (Real.sqrt_pos.mpr hB).ne')
  have h2B : 2 * generalShiftVarSq σ D 0 2 t s ≠ 0 := by positivity
  refine ContinuousAt.continuousWithinAt ?_
  simp only [generalShiftVarSq_apply, spreadVarSq_apply]; fun_prop (disch := assumption)

private lemma burgersIntegrand_ae_eq {σ D t : ℝ} (hσ : 0 < σ) (hD : 0 < D) (ht : 0 < t)
    (α x : ℝ) :
    ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t →
      (-α) * (∫ y : ℝ, heatKernel1D D (x - y) (t - s) *
          generalResidual 1 1 (generalBluesZero σ D) y s) =
        (α * x / (4 * Real.sqrt 2 * Real.pi)) *
          (Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 1 1 t s)) /
            (Real.sqrt (spreadVarSq σ D s) * Real.sqrt (generalShiftVarSq σ D 1 1 t s) ^ 3)) := by
  rw [Set.uIoc_of_le ht.le]
  have hae : ∀ᵐ s ∂volume, s ≠ t := ae_iff.mpr (by simp)
  filter_upwards [hae] with s hst hs
  have hst' : s < t := lt_of_le_of_ne hs.2 hst
  have hts : 0 < t - s := sub_pos.mpr hst'
  have hA : 0 < spreadVarSq σ D s := spreadVarSq_pos_of_nonneg hσ hD hs.1.le
  have hB : 0 < generalShiftVarSq σ D 1 1 t s :=
    shiftVarSq_two_pos hσ hD hs.1.le hs.2 1 1 (by norm_num)
  rw [integral_heatKernel1D_mul_generalResidual_eq hσ hD hs.1 hst' (by norm_num) x,
    xi_burgers_eq hσ hD hs.1.le hst' x,
    show (((1 : ℕ) + (1 : ℕ) + 1 : ℝ) / 2) = 3 / 2 by norm_num,
    two_mul_pi_rpow_three_halves, show 1 + 3 * 1 = 4 by norm_num]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * D * (t - s))).ne',
    (Real.sqrt_pos.mpr hA).ne', (Real.sqrt_pos.mpr hB).ne',
    (Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', Real.pi_pos.ne']
  ring

private lemma kpzIntegrand_ae_eq {σ D t : ℝ} (hσ : 0 < σ) (hD : 0 < D) (ht : 0 < t)
    (β x : ℝ) :
    ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t →
      (-β) * (∫ y : ℝ, heatKernel1D D (x - y) (t - s) *
          generalResidual 0 2 (generalBluesZero σ D) y s) =
        -(β / (4 * Real.pi * Real.sqrt 2)) *
          ((Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 0 2 t s)) /
            (Real.sqrt (spreadVarSq σ D s) ^ 3 * Real.sqrt (generalShiftVarSq σ D 0 2 t s) ^ 3)) *
            (2 * D * (t - s) + spreadVarSq σ D s * x ^ 2 /
              (2 * generalShiftVarSq σ D 0 2 t s))) := by
  rw [Set.uIoc_of_le ht.le]
  have hae : ∀ᵐ s ∂volume, s ≠ t := ae_iff.mpr (by simp)
  filter_upwards [hae] with s hst hs
  have hst' : s < t := lt_of_le_of_ne hs.2 hst
  have hts : 0 < t - s := sub_pos.mpr hst'
  have hA : 0 < spreadVarSq σ D s := spreadVarSq_pos_of_nonneg hσ hD hs.1.le
  have hB : 0 < generalShiftVarSq σ D 0 2 t s :=
    shiftVarSq_two_pos hσ hD hs.1.le hs.2 0 2 (by norm_num)
  rw [integral_heatKernel1D_mul_generalResidual_eq hσ hD hs.1 hst' (by norm_num) x,
    xi_kpz_eq hσ hD hs.1.le hst' x,
    show (((0 : ℕ) + (2 : ℕ) + 1 : ℝ) / 2) = 3 / 2 by norm_num,
    two_mul_pi_rpow_three_halves, show 0 + 3 * 2 = 6 by norm_num]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * D * (t - s))).ne',
    (Real.sqrt_pos.mpr hA).ne', (Real.sqrt_pos.mpr hB).ne',
    (Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', Real.pi_pos.ne']
  ring

/-- Space-time Duhamel convolution of the heat kernel with the Burgers–KPZ residual on the
zeroth Gaussian approximant splits into the Burgers and KPZ time-domain integrals. -/
theorem bluesSpaceTimeConv_shearInterfaceResidual {σ D t : ℝ} (hσ : 0 < σ) (hD : 0 < D)
    (ht : 0 < t) (α β x : ℝ) :
    bluesSpaceTimeConv (heatKernel1D D)
        (shearInterfaceResidual α β (generalBluesZero σ D)) x t =
      burgersGaussianCorrectionTime σ D α x t + kpzGaussianCorrectionTime σ D β x t := by
  have hae1 :
      (fun s : ℝ ↦ (-α) * ∫ y : ℝ, heatKernel1D D (x - y) (t - s) *
        generalResidual 1 1 (generalBluesZero σ D) y s) =ᵐ[volume.restrict (Set.uIoc 0 t)]
      fun s : ℝ ↦ (α * x / (4 * Real.sqrt 2 * Real.pi)) *
        (Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 1 1 t s)) /
          (Real.sqrt (spreadVarSq σ D s) * Real.sqrt (generalShiftVarSq σ D 1 1 t s) ^ 3)) :=
    (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (burgersIntegrand_ae_eq hσ hD ht α x)
  have hae2 :
      (fun s : ℝ ↦ (-β) * ∫ y : ℝ, heatKernel1D D (x - y) (t - s) *
        generalResidual 0 2 (generalBluesZero σ D) y s) =ᵐ[volume.restrict (Set.uIoc 0 t)]
      fun s : ℝ ↦ -(β / (4 * Real.pi * Real.sqrt 2)) *
        ((Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 0 2 t s)) /
          (Real.sqrt (spreadVarSq σ D s) ^ 3 * Real.sqrt (generalShiftVarSq σ D 0 2 t s) ^ 3)) *
          (2 * D * (t - s) + spreadVarSq σ D s * x ^ 2 /
            (2 * generalShiftVarSq σ D 0 2 t s))) :=
    (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (kpzIntegrand_ae_eq hσ hD ht β x)
  have hint1 :
      IntervalIntegrable (fun s : ℝ ↦
        (-α) * ∫ y : ℝ, heatKernel1D D (x - y) (t - s) *
          generalResidual 1 1 (generalBluesZero σ D) y s) volume 0 t :=
    ((continuousOn_burgersCorrectionIntegrand hσ hD ht).const_mul _).intervalIntegrable.congr_ae
      hae1.symm
  have hint2 :
      IntervalIntegrable (fun s : ℝ ↦
        (-β) * ∫ y : ℝ, heatKernel1D D (x - y) (t - s) *
          generalResidual 0 2 (generalBluesZero σ D) y s) volume 0 t :=
    ((continuousOn_kpzCorrectionIntegrand hσ hD ht).const_mul _).intervalIntegrable.congr_ae
      hae2.symm
  have hsplit :
      bluesSpaceTimeConv (heatKernel1D D)
          (shearInterfaceResidual α β (generalBluesZero σ D)) x t =
        ∫ s in (0 : ℝ)..t,
          ((-α) * ∫ y : ℝ, heatKernel1D D (x - y) (t - s) *
              generalResidual 1 1 (generalBluesZero σ D) y s) +
            ((-β) * ∫ y : ℝ, heatKernel1D D (x - y) (t - s) *
              generalResidual 0 2 (generalBluesZero σ D) y s) := by
    rw [bluesSpaceTimeConv_apply]; refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le ht.le]
    have hae : ∀ᵐ s ∂volume, s ≠ t := ae_iff.mpr (by simp)
    filter_upwards [hae] with s hst hs
    have hst' : s < t := lt_of_le_of_ne hs.2 hst
    have hi1 := (integrable_heatKernel1D_mul_generalResidual hσ hD hs.1 hst'
      (by norm_num : 1 ≤ 1 + 1) x).const_mul (-α)
    have hi2 := (integrable_heatKernel1D_mul_generalResidual hσ hD hs.1 hst'
      (by norm_num : 1 ≤ 0 + 2) x).const_mul (-β)
    have hfun :
        (fun y : ℝ ↦ heatKernel1D D (x - y) (t - s) *
            shearInterfaceResidual α β (generalBluesZero σ D) y s) =
          fun y : ℝ ↦
            (-α) * (heatKernel1D D (x - y) (t - s) *
                generalResidual 1 1 (generalBluesZero σ D) y s) +
              (-β) * (heatKernel1D D (x - y) (t - s) *
                generalResidual 0 2 (generalBluesZero σ D) y s) := by
      ext y; simp only [shearInterfaceResidual_apply]; ring
    rw [hfun, MeasureTheory.integral_add hi1 hi2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
  rw [hsplit, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_congr_ae (burgersIntegrand_ae_eq hσ hD ht α x),
    intervalIntegral.integral_congr_ae (kpzIntegrand_ae_eq hσ hD ht β x),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    burgersGaussianCorrectionTime_apply, kpzGaussianCorrectionTime_apply]

/-! ### 3. Closed-Form First BLUES Approximant $u^{(1)}(x,t)$ -/

/-- Closed-form first-order Burgers convective correction in equation `(684)`. -/
noncomputable def burgersGaussianClosedCorr (σ D α x t : ℝ) : ℝ :=
  (α / (4 * D * Real.sqrt (2 * Real.pi))) *
    (Real.exp (-x ^ 2 / (2 * spreadVarSq σ D t)) / Real.sqrt (spreadVarSq σ D t) *
      (TauCeti.Real.erf (x / (Real.sqrt 2 * Real.sqrt (spreadVarSq σ D t))) -
        TauCeti.Real.erf (σ * x / (Real.sqrt 2 * Real.sqrt (spreadVarSq σ D t) *
          Real.sqrt (spreadVarSq σ D (2 * t))))))

theorem burgersGaussianClosedCorr_def (σ D α x t : ℝ) :
    burgersGaussianClosedCorr σ D α x t =
      (α / (4 * D * Real.sqrt (2 * Real.pi))) *
        (Real.exp (-x ^ 2 / (2 * spreadVarSq σ D t)) / Real.sqrt (spreadVarSq σ D t) *
          (TauCeti.Real.erf (x / (Real.sqrt 2 * Real.sqrt (spreadVarSq σ D t))) -
            TauCeti.Real.erf (σ * x / (Real.sqrt 2 * Real.sqrt (spreadVarSq σ D t) *
              Real.sqrt (spreadVarSq σ D (2 * t)))))) :=
  rfl

@[simp]
theorem burgersGaussianClosedCorr_apply (σ D α x t : ℝ) :
    burgersGaussianClosedCorr σ D α x t =
      (α / (4 * D * Real.sqrt (2 * Real.pi))) *
        (Real.exp (-x ^ 2 / (2 * spreadVarSq σ D t)) / Real.sqrt (spreadVarSq σ D t) *
          (TauCeti.Real.erf (x / (Real.sqrt 2 * Real.sqrt (spreadVarSq σ D t))) -
            TauCeti.Real.erf (σ * x / (Real.sqrt 2 * Real.sqrt (spreadVarSq σ D t) *
              Real.sqrt (spreadVarSq σ D (2 * t)))))) :=
  rfl

/-- Closed-form first-order KPZ lateral-growth correction in equation `(683)`. -/
noncomputable def kpzGaussianClosedCorr (σ D β x t : ℝ) : ℝ :=
  (β / (4 * Real.pi * D)) *
    (Real.exp (-x ^ 2 / spreadVarSq σ D t) / spreadVarSq σ D t -
      Real.exp (-x ^ 2 / spreadVarSq σ D (2 * t)) /
        (Real.sqrt (spreadVarSq σ D (2 * t)) * σ))

theorem kpzGaussianClosedCorr_def (σ D β x t : ℝ) :
    kpzGaussianClosedCorr σ D β x t =
      (β / (4 * Real.pi * D)) *
        (Real.exp (-x ^ 2 / spreadVarSq σ D t) / spreadVarSq σ D t -
          Real.exp (-x ^ 2 / spreadVarSq σ D (2 * t)) /
            (Real.sqrt (spreadVarSq σ D (2 * t)) * σ)) :=
  rfl

@[simp]
theorem kpzGaussianClosedCorr_apply (σ D β x t : ℝ) :
    kpzGaussianClosedCorr σ D β x t =
      (β / (4 * Real.pi * D)) *
        (Real.exp (-x ^ 2 / spreadVarSq σ D t) / spreadVarSq σ D t -
          Real.exp (-x ^ 2 / spreadVarSq σ D (2 * t)) /
            (Real.sqrt (spreadVarSq σ D (2 * t)) * σ)) :=
  rfl

/-- Closed-form first BLUES approximant $u^{(1)}(x,t)$ for the Burgers–KPZ shear interface
equation with Gaussian initial condition in equations `(683)`–`(685)`. -/
noncomputable def interfaceGaussianBluesOne (σ D α β x t : ℝ) : ℝ :=
  generalBluesZero σ D x t + kpzGaussianClosedCorr σ D β x t +
    burgersGaussianClosedCorr σ D α x t

theorem interfaceGaussianBluesOne_def (σ D α β x t : ℝ) :
    interfaceGaussianBluesOne σ D α β x t =
      generalBluesZero σ D x t + kpzGaussianClosedCorr σ D β x t +
        burgersGaussianClosedCorr σ D α x t :=
  rfl

@[simp]
theorem interfaceGaussianBluesOne_apply (σ D α β x t : ℝ) :
    interfaceGaussianBluesOne σ D α β x t =
      generalBluesZero σ D x t + kpzGaussianClosedCorr σ D β x t +
        burgersGaussianClosedCorr σ D α x t :=
  rfl

private lemma hasDerivAt_spreadVarSq {σ D : ℝ} (s : ℝ) :
    HasDerivAt (fun τ ↦ spreadVarSq σ D τ) (2 * D) s := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ σ ^ 2 + 2 * D * τ) (0 + 2 * D * 1) s :=
    (hasDerivAt_const s (σ ^ 2)).add ((hasDerivAt_id s).const_mul (2 * D))
  convert h1 using 1
  · ext τ; simp [spreadVarSq_apply]
  · ring

private lemma hasDerivAt_shiftVarSq_two {σ D t : ℝ} {m n : ℕ} (hmn : ((m + n : ℕ) : ℝ) = 2)
    (s : ℝ) :
    HasDerivAt (fun τ ↦ generalShiftVarSq σ D m n t τ) (-D) s := by
  have hcast : (m : ℝ) + (n : ℝ) = 2 := by exact_mod_cast hmn
  have h1 :
      HasDerivAt (fun τ : ℝ ↦ 2 * D * (t - τ) + spreadVarSq σ D τ / 2)
        (2 * D * (0 - 1) + (2 * D) / 2) s :=
    (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (2 * D)).add
      ((hasDerivAt_spreadVarSq s).div_const 2)
  convert h1 using 1
  · ext τ; simp only [generalShiftVarSq_apply]; rw [hcast]
  · ring

/-- Closed-form evaluation of the Burgers time-domain Duhamel integral via FTC on $[0, t]$. -/
theorem burgersGaussianCorrectionTime_eq {σ D t : ℝ} (hσ : 0 < σ) (hD : 0 < D) (ht : 0 < t)
    (α x : ℝ) :
    burgersGaussianCorrectionTime σ D α x t = burgersGaussianClosedCorr σ D α x t := by
  have hC : 0 < spreadVarSq σ D t := spreadVarSq_pos_of_nonneg hσ hD ht.le
  have hC2 : 0 < spreadVarSq σ D (2 * t) := spreadVarSq_pos_of_nonneg hσ hD (by positivity)
  have hsqC_ne : Real.sqrt (spreadVarSq σ D t) ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
  have hsqC_sq : Real.sqrt (spreadVarSq σ D t) ^ 2 = spreadVarSq σ D t := Real.sq_sqrt hC.le
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  let w : ℝ → ℝ := fun τ ↦
    (x / (2 * Real.sqrt (spreadVarSq σ D t))) *
      (Real.sqrt (spreadVarSq σ D τ) / Real.sqrt (generalShiftVarSq σ D 1 1 t τ))
  let K : ℝ :=
    (α / (4 * D * Real.sqrt (2 * Real.pi))) *
      (Real.exp (-x ^ 2 / (2 * spreadVarSq σ D t)) / Real.sqrt (spreadVarSq σ D t))
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ K * TauCeti.Real.erf (w τ))
        ((α * x / (4 * Real.sqrt 2 * Real.pi)) *
          (Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 1 1 t s)) /
            (Real.sqrt (spreadVarSq σ D s) *
              Real.sqrt (generalShiftVarSq σ D 1 1 t s) ^ 3))) s := by
    intro s hs; rw [Set.uIcc_of_le ht.le] at hs
    have hA : 0 < spreadVarSq σ D s := spreadVarSq_pos_of_nonneg hσ hD hs.1
    have hB : 0 < generalShiftVarSq σ D 1 1 t s :=
      shiftVarSq_two_pos hσ hD hs.1 hs.2 1 1 (by norm_num)
    have hsqA_ne : Real.sqrt (spreadVarSq σ D s) ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    have hsqB_ne : Real.sqrt (generalShiftVarSq σ D 1 1 t s) ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
    have hsqA_sq : Real.sqrt (spreadVarSq σ D s) ^ 2 = spreadVarSq σ D s := Real.sq_sqrt hA.le
    have hsqB_sq : Real.sqrt (generalShiftVarSq σ D 1 1 t s) ^ 2 =
        generalShiftVarSq σ D 1 1 t s := Real.sq_sqrt hB.le
    have hAB_rel :
        2 * generalShiftVarSq σ D 1 1 t s + spreadVarSq σ D s = 2 * spreadVarSq σ D t := by
      simp only [generalShiftVarSq_apply, spreadVarSq_apply]; ring
    have hq_d :
        HasDerivAt (fun τ ↦ Real.sqrt (spreadVarSq σ D τ) /
            Real.sqrt (generalShiftVarSq σ D 1 1 t τ))
          ((D * spreadVarSq σ D t) /
            (Real.sqrt (spreadVarSq σ D s) *
              Real.sqrt (generalShiftVarSq σ D 1 1 t s) ^ 3)) s := by
      convert (HasDerivAt.sqrt (hasDerivAt_spreadVarSq s) hA.ne').div
        (HasDerivAt.sqrt (hasDerivAt_shiftVarSq_two (by norm_num) s) hB.ne') hsqB_ne using 1
      field_simp [hsqA_ne, hsqB_ne]; rw [hsqA_sq, hsqB_sq]; linarith [hAB_rel]
    have hw_d :
        HasDerivAt w
          ((D * x * Real.sqrt (spreadVarSq σ D t)) /
            (2 * Real.sqrt (spreadVarSq σ D s) *
              Real.sqrt (generalShiftVarSq σ D 1 1 t s) ^ 3)) s := by
      convert hq_d.const_mul (x / (2 * Real.sqrt (spreadVarSq σ D t))) using 1
      field_simp [hsqC_ne, hsqA_ne, hsqB_ne]; rw [hsqC_sq]
    have herf_d :
        HasDerivAt (fun τ ↦ K * TauCeti.Real.erf (w τ))
          (K * ((2 / Real.sqrt Real.pi * Real.exp (-(w s) ^ 2)) *
            ((D * x * Real.sqrt (spreadVarSq σ D t)) /
              (2 * Real.sqrt (spreadVarSq σ D s) *
                Real.sqrt (generalShiftVarSq σ D 1 1 t s) ^ 3)))) s :=
      ((TauCeti.Real.hasDerivAt_erf (w s)).comp s hw_d).const_mul K
    have hexp_comb :
        Real.exp (-x ^ 2 / (2 * spreadVarSq σ D t)) * Real.exp (-(w s) ^ 2) =
          Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 1 1 t s)) := by
      rw [← Real.exp_add]; congr 1; simp only [w]
      rw [mul_pow, div_pow, div_pow, mul_pow, hsqC_sq, hsqA_sq, hsqB_sq]
      field_simp [hC.ne', hA.ne', hB.ne']
      linear_combination -x ^ 2 * hAB_rel
    have hrhs :
        K * ((2 / Real.sqrt Real.pi * Real.exp (-(w s) ^ 2)) *
          ((D * x * Real.sqrt (spreadVarSq σ D t)) /
            (2 * Real.sqrt (spreadVarSq σ D s) *
              Real.sqrt (generalShiftVarSq σ D 1 1 t s) ^ 3))) =
        (α * x / (4 * Real.sqrt 2 * Real.pi)) *
          (Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 1 1 t s)) /
            (Real.sqrt (spreadVarSq σ D s) *
              Real.sqrt (generalShiftVarSq σ D 1 1 t s) ^ 3)) := by
      simp only [K]; rw [Real.sqrt_mul two_pos.le Real.pi]
      have hfac :
          (α / (4 * D * (Real.sqrt 2 * Real.sqrt Real.pi))) *
              (Real.exp (-x ^ 2 / (2 * spreadVarSq σ D t)) / Real.sqrt (spreadVarSq σ D t)) *
              ((2 / Real.sqrt Real.pi * Real.exp (-(w s) ^ 2)) *
                ((D * x * Real.sqrt (spreadVarSq σ D t)) /
                  (2 * Real.sqrt (spreadVarSq σ D s) *
                    Real.sqrt (generalShiftVarSq σ D 1 1 t s) ^ 3))) =
            (α * x / (4 * Real.sqrt 2 * Real.pi)) *
              ((Real.exp (-x ^ 2 / (2 * spreadVarSq σ D t)) * Real.exp (-(w s) ^ 2)) /
                (Real.sqrt (spreadVarSq σ D s) *
                  Real.sqrt (generalShiftVarSq σ D 1 1 t s) ^ 3)) *
              (Real.pi / Real.sqrt Real.pi ^ 2) := by
        field_simp [hD.ne', hsq2_ne, hsqpi_ne, hpi_ne, hsqC_ne, hsqA_ne, hsqB_ne]
      rw [hfac, hexp_comb, Real.sq_sqrt Real.pi_pos.le, div_self hpi_ne, mul_one]
    rwa [← hrhs]
  have hint :
      IntervalIntegrable (fun s : ℝ ↦
        (α * x / (4 * Real.sqrt 2 * Real.pi)) *
          (Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 1 1 t s)) /
            (Real.sqrt (spreadVarSq σ D s) *
              Real.sqrt (generalShiftVarSq σ D 1 1 t s) ^ 3))) volume 0 t :=
    ((continuousOn_burgersCorrectionIntegrand hσ hD ht).const_mul _).intervalIntegrable
  rw [burgersGaussianCorrectionTime_apply, ← intervalIntegral.integral_const_mul,
    integral_eq_sub_of_hasDerivAt hderiv hint, ← mul_sub, burgersGaussianClosedCorr_apply]
  have hwt : w t = x / (Real.sqrt 2 * Real.sqrt (spreadVarSq σ D t)) := by
    have hBt : generalShiftVarSq σ D 1 1 t t = spreadVarSq σ D t / 2 := by
      simp only [generalShiftVarSq_apply, spreadVarSq_apply]; ring
    simp only [w, hBt, Real.sqrt_div hC.le]
    field_simp [hsqC_ne, hsq2_ne]; rw [Real.sq_sqrt two_pos.le]
  have hw0 :
      w 0 = σ * x / (Real.sqrt 2 * Real.sqrt (spreadVarSq σ D t) *
        Real.sqrt (spreadVarSq σ D (2 * t))) := by
    have hA0 : spreadVarSq σ D 0 = σ ^ 2 := by simp [spreadVarSq_apply]
    have hB0 : generalShiftVarSq σ D 1 1 t 0 = spreadVarSq σ D (2 * t) / 2 := by
      simp only [generalShiftVarSq_apply, spreadVarSq_apply]; ring
    simp only [w, hA0, Real.sqrt_sq hσ.le, hB0, Real.sqrt_div hC2.le]
    field_simp [hsqC_ne, (Real.sqrt_pos.mpr hC2).ne', hsq2_ne]; rw [Real.sq_sqrt two_pos.le]
  rw [hwt, hw0]; dsimp [K]; ring

/-- Closed-form evaluation of the KPZ time-domain Duhamel integral via FTC on $[0, t]$. -/
theorem kpzGaussianCorrectionTime_eq {σ D t : ℝ} (hσ : 0 < σ) (hD : 0 < D) (ht : 0 < t)
    (β x : ℝ) :
    kpzGaussianCorrectionTime σ D β x t = kpzGaussianClosedCorr σ D β x t := by
  have hC : 0 < spreadVarSq σ D t := spreadVarSq_pos_of_nonneg hσ hD ht.le
  have hC2 : 0 < spreadVarSq σ D (2 * t) := spreadVarSq_pos_of_nonneg hσ hD (by positivity)
  have hsqC_ne : Real.sqrt (spreadVarSq σ D t) ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
  have hsqC2_ne : Real.sqrt (spreadVarSq σ D (2 * t)) ≠ 0 := (Real.sqrt_pos.mpr hC2).ne'
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  let K : ℝ := β / (4 * Real.pi * D * Real.sqrt 2)
  let G : ℝ → ℝ := fun τ ↦
    Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 0 2 t τ)) /
      (Real.sqrt (spreadVarSq σ D τ) * Real.sqrt (generalShiftVarSq σ D 0 2 t τ))
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ K * G τ)
        (-(β / (4 * Real.pi * Real.sqrt 2)) *
          ((Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 0 2 t s)) /
            (Real.sqrt (spreadVarSq σ D s) ^ 3 *
              Real.sqrt (generalShiftVarSq σ D 0 2 t s) ^ 3)) *
            (2 * D * (t - s) + spreadVarSq σ D s * x ^ 2 /
              (2 * generalShiftVarSq σ D 0 2 t s)))) s := by
    intro s hs; rw [Set.uIcc_of_le ht.le] at hs
    have hA : 0 < spreadVarSq σ D s := spreadVarSq_pos_of_nonneg hσ hD hs.1
    have hB : 0 < generalShiftVarSq σ D 0 2 t s :=
      shiftVarSq_two_pos hσ hD hs.1 hs.2 0 2 (by norm_num)
    have hsqA_ne : Real.sqrt (spreadVarSq σ D s) ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    have hsqB_ne : Real.sqrt (generalShiftVarSq σ D 0 2 t s) ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
    have hBA_rel :
        2 * generalShiftVarSq σ D 0 2 t s - spreadVarSq σ D s = 4 * D * (t - s) := by
      simp only [generalShiftVarSq_apply, spreadVarSq_apply]; ring
    have hinv_d :
        HasDerivAt (fun τ ↦ (generalShiftVarSq σ D 0 2 t τ)⁻¹)
          (-(-D) / generalShiftVarSq σ D 0 2 t s ^ 2) s :=
      HasDerivAt.inv (hasDerivAt_shiftVarSq_two (by norm_num) s) hB.ne'
    have harg_d :
        HasDerivAt (fun τ ↦ -x ^ 2 / (2 * generalShiftVarSq σ D 0 2 t τ))
          ((-D * x ^ 2) / (2 * generalShiftVarSq σ D 0 2 t s ^ 2)) s := by
      convert hinv_d.const_mul (-x ^ 2 / 2) using 1
      · ext τ; ring
      · field_simp [hB.ne']
    have hexp_d :
        HasDerivAt (fun τ ↦ Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 0 2 t τ)))
          (Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 0 2 t s)) *
            ((-D * x ^ 2) / (2 * generalShiftVarSq σ D 0 2 t s ^ 2))) s :=
      (Real.hasDerivAt_exp _).comp s harg_d
    have hden_d :
        HasDerivAt (fun τ ↦ Real.sqrt (spreadVarSq σ D τ) *
            Real.sqrt (generalShiftVarSq σ D 0 2 t τ))
          (((2 * D) / (2 * Real.sqrt (spreadVarSq σ D s))) *
              Real.sqrt (generalShiftVarSq σ D 0 2 t s) +
            Real.sqrt (spreadVarSq σ D s) *
              ((-D) / (2 * Real.sqrt (generalShiftVarSq σ D 0 2 t s)))) s :=
      (HasDerivAt.sqrt (hasDerivAt_spreadVarSq s) hA.ne').mul
        (HasDerivAt.sqrt (hasDerivAt_shiftVarSq_two (by norm_num) s) hB.ne')
    have hG_d :
        HasDerivAt G
          (-(D * Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 0 2 t s)) /
              (Real.sqrt (spreadVarSq σ D s) ^ 3 *
                Real.sqrt (generalShiftVarSq σ D 0 2 t s) ^ 3)) *
            (2 * D * (t - s) + spreadVarSq σ D s * x ^ 2 /
              (2 * generalShiftVarSq σ D 0 2 t s))) s := by
      convert hexp_d.div hden_d (mul_ne_zero hsqA_ne hsqB_ne) using 1
      field_simp [hsqA_ne, hsqB_ne, hB.ne']
      rw [Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]
      linear_combination generalShiftVarSq σ D 0 2 t s ^ 2 * hBA_rel
    convert hG_d.const_mul K using 1
    dsimp [K]; field_simp [hD.ne', hpi_ne, hsq2_ne, hsqA_ne, hsqB_ne, hB.ne']
  have hint :
      IntervalIntegrable (fun s : ℝ ↦
        -(β / (4 * Real.pi * Real.sqrt 2)) *
          ((Real.exp (-x ^ 2 / (2 * generalShiftVarSq σ D 0 2 t s)) /
            (Real.sqrt (spreadVarSq σ D s) ^ 3 *
              Real.sqrt (generalShiftVarSq σ D 0 2 t s) ^ 3)) *
            (2 * D * (t - s) + spreadVarSq σ D s * x ^ 2 /
              (2 * generalShiftVarSq σ D 0 2 t s)))) volume 0 t :=
    ((continuousOn_kpzCorrectionIntegrand hσ hD ht).const_mul _).intervalIntegrable
  rw [kpzGaussianCorrectionTime_apply, ← intervalIntegral.integral_const_mul,
    integral_eq_sub_of_hasDerivAt hderiv hint, ← mul_sub, kpzGaussianClosedCorr_apply]
  have hGt :
      G t = Real.sqrt 2 * (Real.exp (-x ^ 2 / spreadVarSq σ D t) / spreadVarSq σ D t) := by
    have hBt : generalShiftVarSq σ D 0 2 t t = spreadVarSq σ D t / 2 := by
      simp only [generalShiftVarSq_apply, spreadVarSq_apply]; ring
    simp only [G, hBt, show 2 * (spreadVarSq σ D t / 2) = spreadVarSq σ D t by ring,
      Real.sqrt_div hC.le]
    field_simp [hC.ne', hsqC_ne, hsq2_ne]; rw [Real.sq_sqrt hC.le]
  have hG0 :
      G 0 = Real.sqrt 2 * (Real.exp (-x ^ 2 / spreadVarSq σ D (2 * t)) /
        (Real.sqrt (spreadVarSq σ D (2 * t)) * σ)) := by
    have hA0 : spreadVarSq σ D 0 = σ ^ 2 := by simp [spreadVarSq_apply]
    have hB0 : generalShiftVarSq σ D 0 2 t 0 = spreadVarSq σ D (2 * t) / 2 := by
      simp only [generalShiftVarSq_apply, spreadVarSq_apply]; ring
    simp only [G, hA0, Real.sqrt_sq hσ.le, hB0,
      show 2 * (spreadVarSq σ D (2 * t) / 2) = spreadVarSq σ D (2 * t) by ring,
      Real.sqrt_div hC2.le]
    field_simp [hσ.ne', hC2.ne', hsqC2_ne, hsq2_ne]
  rw [hGt, hG0]; dsimp [K]; field_simp [hD.ne', hpi_ne, hsq2_ne]

/-- Closed-form first BLUES approximant
$u^{(1)}(x,t) = (u^{(0)} + B \ast \mathcal{R}_x u^{(0)})(x,t)$ for the Burgers–KPZ shear
interface equation with Gaussian initial datum (equations `(683)`–`(685)`). -/
theorem bluesStep_shearInterface_gaussian {σ D t : ℝ} (hσ : 0 < σ) (hD : 0 < D) (ht : 0 < t)
    (α β x : ℝ) :
    bluesStep (heatKernel1D D) (gaussianIC σ) (shearInterfaceResidual α β)
        (generalBluesZero σ D) x t =
      interfaceGaussianBluesOne σ D α β x t := by
  rw [bluesStep_apply, bluesSpatialConv_heatKernel1D_gaussianIC hσ hD ht x,
    bluesSpaceTimeConv_shearInterfaceResidual hσ hD ht α β x,
    burgersGaussianCorrectionTime_eq hσ hD ht α x,
    kpzGaussianCorrectionTime_eq hσ hD ht β x,
    interfaceGaussianBluesOne_apply]
  ring

/-! ### 4. Parity and Integrated Bump Excess Mass -/

/-- The first-order Burgers convective correction is odd in $x$ (line `687`). -/
theorem burgersGaussianClosedCorr_neg_x (σ D α x t : ℝ) :
    burgersGaussianClosedCorr σ D α (-x) t = -burgersGaussianClosedCorr σ D α x t := by
  simp only [burgersGaussianClosedCorr_apply, neg_sq, neg_div, mul_neg, TauCeti.Real.erf_neg]
  ring

/-- The first-order KPZ lateral-growth correction is even in $x$ (line `687`). -/
theorem kpzGaussianClosedCorr_neg_x (σ D β x t : ℝ) :
    kpzGaussianClosedCorr σ D β (-x) t = kpzGaussianClosedCorr σ D β x t := by
  simp only [kpzGaussianClosedCorr_apply, neg_sq]

private lemma integrable_exp_neg_div {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2 / c)) := by
  have h : (fun x : ℝ ↦ Real.exp (-x ^ 2 / c)) = fun x : ℝ ↦ Real.exp (-(1 / c) * x ^ 2) := by
    ext x; ring_nf
  rw [h]; exact integrable_exp_neg_mul_sq (by positivity)

private lemma integral_exp_neg_div {c : ℝ} (hc : 0 < c) :
    (∫ x : ℝ, Real.exp (-x ^ 2 / c)) = Real.sqrt Real.pi * Real.sqrt c := by
  have h : (fun x : ℝ ↦ Real.exp (-x ^ 2 / c)) = fun x : ℝ ↦ Real.exp (-(1 / c) * x ^ 2) := by
    ext x; ring_nf
  rw [h, integral_gaussian (1 / c),
    show Real.pi / (1 / c) = Real.pi * c by field_simp, Real.sqrt_mul Real.pi_pos.le]

private lemma integrable_generalBluesZero {σ D t : ℝ} (hσ : 0 < σ) (hD : 0 < D) (ht : 0 < t) :
    Integrable (fun x : ℝ ↦ generalBluesZero σ D x t) := by
  have hC : 0 < spreadVarSq σ D t := spreadVarSq_pos_of_nonneg hσ hD ht.le
  simp only [generalBluesZero_apply]; exact (integrable_exp_neg_div (by positivity)).div_const _

private lemma integral_generalBluesZero {σ D t : ℝ} (hσ : 0 < σ) (hD : 0 < D) (ht : 0 < t) :
    (∫ x : ℝ, generalBluesZero σ D x t) = 1 := by
  have hC : 0 < spreadVarSq σ D t := spreadVarSq_pos_of_nonneg hσ hD ht.le
  simp only [generalBluesZero_apply, MeasureTheory.integral_div]
  rw [integral_exp_neg_div (by positivity),
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) (spreadVarSq σ D t),
    Real.sqrt_mul two_pos.le Real.pi, Real.sqrt_mul two_pos.le (spreadVarSq σ D t),
    mul_left_comm (Real.sqrt Real.pi) (Real.sqrt 2) (Real.sqrt (spreadVarSq σ D t)),
    ← mul_assoc,
    div_self (mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr two_pos).ne'
      (Real.sqrt_pos.mpr Real.pi_pos).ne') (Real.sqrt_pos.mpr hC).ne')]

private lemma integrable_kpzGaussianClosedCorr {σ D t : ℝ} (hσ : 0 < σ) (hD : 0 < D) (ht : 0 < t)
    (β : ℝ) :
    Integrable (fun x : ℝ ↦ kpzGaussianClosedCorr σ D β x t) := by
  have hC : 0 < spreadVarSq σ D t := spreadVarSq_pos_of_nonneg hσ hD ht.le
  have hC2 : 0 < spreadVarSq σ D (2 * t) := spreadVarSq_pos_of_nonneg hσ hD (by positivity)
  simp only [kpzGaussianClosedCorr_apply]
  exact (((integrable_exp_neg_div hC).div_const _).sub
    ((integrable_exp_neg_div hC2).div_const _)).const_mul _

private lemma integral_kpzGaussianClosedCorr {σ D t : ℝ} (hσ : 0 < σ) (hD : 0 < D) (ht : 0 < t)
    (β : ℝ) :
    (∫ x : ℝ, kpzGaussianClosedCorr σ D β x t) =
      (β / (4 * D * Real.sqrt Real.pi)) * ((Real.sqrt (spreadVarSq σ D t))⁻¹ - σ⁻¹) := by
  have hC : 0 < spreadVarSq σ D t := spreadVarSq_pos_of_nonneg hσ hD ht.le
  have hC2 : 0 < spreadVarSq σ D (2 * t) := spreadVarSq_pos_of_nonneg hσ hD (by positivity)
  have hsq : Real.sqrt (spreadVarSq σ D t) * Real.sqrt (spreadVarSq σ D t) =
      spreadVarSq σ D t := by
    rw [← sq, Real.sq_sqrt hC.le]
  simp only [kpzGaussianClosedCorr_apply]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub ((integrable_exp_neg_div hC).div_const _)
      ((integrable_exp_neg_div hC2).div_const _),
    MeasureTheory.integral_div, MeasureTheory.integral_div,
    integral_exp_neg_div hC, integral_exp_neg_div hC2]
  field_simp [hC.ne', (Real.sqrt_pos.mpr hC).ne', (Real.sqrt_pos.mpr hC2).ne',
    hσ.ne', hD.ne', Real.pi_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [Real.sq_sqrt Real.pi_pos.le]
  linear_combination β * Real.pi * σ * hsq

private lemma integrable_burgersGaussianClosedCorr {σ D t : ℝ} (hσ : 0 < σ) (hD : 0 < D)
    (ht : 0 < t) (α : ℝ) :
    Integrable (fun x : ℝ ↦ burgersGaussianClosedCorr σ D α x t) := by
  have hC : 0 < spreadVarSq σ D t := spreadVarSq_pos_of_nonneg hσ hD ht.le
  have hsqC_pos : 0 < Real.sqrt (spreadVarSq σ D t) := Real.sqrt_pos.mpr hC
  set K : ℝ :=
    (|α| / |4 * D * Real.sqrt (2 * Real.pi)|) * (2 / Real.sqrt (spreadVarSq σ D t))
  refine ((integrable_exp_neg_div (by positivity : 0 < 2 * spreadVarSq σ D t)).const_mul K).mono'
    (Continuous.aestronglyMeasurable (by
      simp only [burgersGaussianClosedCorr_apply]
      have h1 := TauCeti.Real.continuous_erf; fun_prop))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have herf_bound :
      |TauCeti.Real.erf (x / (Real.sqrt 2 * Real.sqrt (spreadVarSq σ D t))) -
        TauCeti.Real.erf (σ * x / (Real.sqrt 2 * Real.sqrt (spreadVarSq σ D t) *
          Real.sqrt (spreadVarSq σ D (2 * t))))| ≤ 2 := by
    calc |TauCeti.Real.erf (x / (Real.sqrt 2 * Real.sqrt (spreadVarSq σ D t))) -
            TauCeti.Real.erf (σ * x / (Real.sqrt 2 * Real.sqrt (spreadVarSq σ D t) *
              Real.sqrt (spreadVarSq σ D (2 * t))))|
        ≤ |TauCeti.Real.erf (x / (Real.sqrt 2 * Real.sqrt (spreadVarSq σ D t)))| +
            |TauCeti.Real.erf (σ * x / (Real.sqrt 2 * Real.sqrt (spreadVarSq σ D t) *
              Real.sqrt (spreadVarSq σ D (2 * t))))| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (TauCeti.Real.abs_erf_lt_one _).le
            (TauCeti.Real.abs_erf_lt_one _).le
      _ = 2 := by norm_num
  rw [burgersGaussianClosedCorr_apply, Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div,
    abs_of_pos (Real.exp_pos _), abs_of_pos hsqC_pos]
  calc (|α| / |4 * D * Real.sqrt (2 * Real.pi)|) *
        (Real.exp (-x ^ 2 / (2 * spreadVarSq σ D t)) / Real.sqrt (spreadVarSq σ D t) *
          |TauCeti.Real.erf (x / (Real.sqrt 2 * Real.sqrt (spreadVarSq σ D t))) -
            TauCeti.Real.erf (σ * x / (Real.sqrt 2 * Real.sqrt (spreadVarSq σ D t) *
              Real.sqrt (spreadVarSq σ D (2 * t))))|)
      ≤ (|α| / |4 * D * Real.sqrt (2 * Real.pi)|) *
          (Real.exp (-x ^ 2 / (2 * spreadVarSq σ D t)) /
            Real.sqrt (spreadVarSq σ D t) * 2) := by gcongr
    _ = K * Real.exp (-x ^ 2 / (2 * spreadVarSq σ D t)) := by dsimp [K]; ring

private lemma integral_burgersGaussianClosedCorr (σ D α t : ℝ) :
    (∫ x : ℝ, burgersGaussianClosedCorr σ D α x t) = 0 := by
  have hneg :
      (∫ x : ℝ, burgersGaussianClosedCorr σ D α (-x) t) =
        ∫ x : ℝ, burgersGaussianClosedCorr σ D α x t :=
    (Measure.measurePreserving_neg volume).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x ↦ burgersGaussianClosedCorr σ D α x t)
  simp_rw [burgersGaussianClosedCorr_neg_x, MeasureTheory.integral_neg] at hneg
  linarith

/-- Total spatial integral (bump mass) of the first BLUES approximant $u^{(1)}(x,t)$
for $\sigma > 0$, $D > 0$, and $t > 0$ in equation `(696)`:
$$\int_{\mathbb{R}} u^{(1)}(x,t)\,dx = 1 + \frac{\beta}{4D\sqrt{\pi}}
  \left(\Sigma^{-1}(t) - \sigma^{-1}\right).$$ -/
theorem integral_interfaceGaussianBluesOne {σ D t : ℝ} (hσ : 0 < σ) (hD : 0 < D) (ht : 0 < t)
    (α β : ℝ) :
    (∫ x : ℝ, interfaceGaussianBluesOne σ D α β x t) =
      1 + (β / (4 * D * Real.sqrt Real.pi)) * ((Real.sqrt (spreadVarSq σ D t))⁻¹ - σ⁻¹) := by
  have hi0 := integrable_generalBluesZero hσ hD ht
  have hi1 := integrable_kpzGaussianClosedCorr hσ hD ht β
  have hi2 := integrable_burgersGaussianClosedCorr hσ hD ht α
  have hi01 : Integrable (fun x : ℝ ↦ generalBluesZero σ D x t + kpzGaussianClosedCorr σ D β x t) :=
    hi0.add hi1
  simp only [interfaceGaussianBluesOne_apply]
  rw [MeasureTheory.integral_add hi01 hi2, MeasureTheory.integral_add hi0 hi1,
    integral_generalBluesZero hσ hD ht, integral_kpzGaussianClosedCorr hσ hD ht β,
    integral_burgersGaussianClosedCorr σ D α t, add_zero]

/-- For $\beta \le 0$, the integrated bump mass $\int_{\mathbb{R}} u^{(1)}(x,t)\,dx$ is
non-decreasing in time $t > 0$ (line `699`). -/
theorem monotoneOn_integral_interfaceGaussianBluesOne {σ D β : ℝ} (hσ : 0 < σ) (hD : 0 < D)
    (hβ : β ≤ 0) (α : ℝ) :
    MonotoneOn (fun t ↦ ∫ x : ℝ, interfaceGaussianBluesOne σ D α β x t) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂; dsimp only
  rw [integral_interfaceGaussianBluesOne hσ hD ht₁ α β,
    integral_interfaceGaussianBluesOne hσ hD ht₂ α β]
  have hS1 : 0 < spreadVarSq σ D t₁ := spreadVarSq_pos_of_nonneg hσ hD (le_of_lt ht₁)
  have hS12 : spreadVarSq σ D t₁ ≤ spreadVarSq σ D t₂ := by
    simp only [spreadVarSq_apply]; nlinarith
  have hinv_sub :
      (Real.sqrt (spreadVarSq σ D t₂))⁻¹ - (Real.sqrt (spreadVarSq σ D t₁))⁻¹ ≤ 0 :=
    sub_nonpos.mpr (inv_anti₀ (Real.sqrt_pos.mpr hS1) (Real.sqrt_le_sqrt hS12))
  have hcoeff : β / (4 * D * Real.sqrt Real.pi) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hβ (by positivity)
  linarith [mul_nonneg_of_nonpos_of_nonpos hcoeff hinv_sub]

end

end Papers.arxiv_2103_08356
