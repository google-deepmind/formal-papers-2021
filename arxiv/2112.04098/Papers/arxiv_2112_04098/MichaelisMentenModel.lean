module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Santiago Schnell,
   Sebastian Walcher, "On the anti-quasi-steady-state conditions of enzyme kinetics",
   arXiv:2112.04098 (v3), https://arxiv.org/abs/2112.04098, DOI:
   https://doi.org/10.1016/j.mbs.2022.108870. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.MassAction
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Irreversible Michaelis--Menten Mechanism and Dimensionless QSS Qualifiers

Formalizes the irreversible Michaelis--Menten reaction mechanism `S + E ⇌ C → E + P` on
`ODE.michaelisMentenNetwork`, its planar substrate-complex ODE reduction via total enzyme
conservation, its linearization at the origin, the standard quasi-steady-state reduction (sQSSA),
and the classical dimensionless QSSA parameters (`ε_HTA`, `ε_SSl`, `ε_BdBS`, `ε_T`, `ε_RS`)
including Tzafriri's uniform upper bound `ε_T ≤ K / (4 K_M) ≤ 1 / 4`.

## Main declarations

- `Papers.arxiv_2112_04098.mmDrift`: planar Michaelis--Menten vector field for `(s, c)`.
- `Papers.arxiv_2112_04098.massActionDrift_michaelisMentenNetwork_irrev`: reduction of
  `ODE.michaelisMentenNetwork k₁ km₁ k₂ 0` to `mmDrift` under `e + c = e₀`.
- `Papers.arxiv_2112_04098.mmJacobianZero`: `2 × 2` Jacobian matrix at `(0, 0)`.
- `Papers.arxiv_2112_04098.michaelisConst`, `Papers.arxiv_2112_04098.catalyticRatio`:
  kinetic constants `K_M = (k_{-1} + k₂) / k₁` and `K = k₂ / k₁`.
- `Papers.arxiv_2112_04098.sqssManifold`, `Papers.arxiv_2112_04098.sqssReducedDrift`:
  `c`-nullcline and sQSSA reduced differential equation.
- `Papers.arxiv_2112_04098.epsHTA`, `Papers.arxiv_2112_04098.epsSSl`,
  `Papers.arxiv_2112_04098.epsBdBS`, `Papers.arxiv_2112_04098.epsTzafriri`,
  `Papers.arxiv_2112_04098.epsRS`: classical QSSA qualifiers and `epsTzafriri_le_quarter`.

## Source correspondence

* `main.tex`: `\label{mm1}`,
  and Section 2 (`\varepsilon_{HTA}`, `\varepsilon_{SSl}`, `\varepsilon_{BdBS}`, `\varepsilon_T`,
  `\varepsilon_{RS}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_04098

noncomputable section

open Real Set

/-- Planar irreversible Michaelis--Menten vector field
`(s, c) ↦ (-k₁ * e₀ * s + (k₁ * s + km₁) * c, k₁ * e₀ * s - (k₁ * s + km₁ + k₂) * c)`. -/
def mmDrift (k₁ km₁ k₂ e₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-k₁ * e₀ * p.1 + (k₁ * p.1 + km₁) * p.2,
    k₁ * e₀ * p.1 - (k₁ * p.1 + km₁ + k₂) * p.2)

theorem mmDrift_def (k₁ km₁ k₂ e₀ : ℝ) (p : ℝ × ℝ) :
    mmDrift k₁ km₁ k₂ e₀ p =
      (-k₁ * e₀ * p.1 + (k₁ * p.1 + km₁) * p.2,
        k₁ * e₀ * p.1 - (k₁ * p.1 + km₁ + k₂) * p.2) :=
  rfl

@[simp]
theorem mmDrift_apply (k₁ km₁ k₂ e₀ s c : ℝ) :
    mmDrift k₁ km₁ k₂ e₀ (s, c) =
      (-k₁ * e₀ * s + (k₁ * s + km₁) * c,
        k₁ * e₀ * s - (k₁ * s + km₁ + k₂) * c) :=
  rfl

/-- Total enzyme `e + c` is invariant along any differentiable trajectory of the irreversible
Michaelis--Menten mass-action network `ODE.michaelisMentenNetwork k₁ km₁ k₂ 0`. -/
theorem enzyme_conservation_of_michaelisMentenNetwork {k₁ km₁ k₂ : ℝ} {x : ℝ → Fin 4 → ℝ}
    (hx : ∀ t : ℝ,
      HasDerivAt x ((ODE.michaelisMentenNetwork k₁ km₁ k₂ 0).massActionDrift (x t)) t)
    (t : ℝ) :
    x t 0 + x t 2 = x 0 0 + x 0 2 := by
  have hderiv : ∀ τ : ℝ, HasDerivAt (fun τ ↦ x τ 0 + x τ 2) 0 τ := by
    intro τ
    have h0 : HasDerivAt (fun τ ↦ x τ 0)
        ((ODE.michaelisMentenNetwork k₁ km₁ k₂ 0).massActionDrift (x τ) 0) τ :=
      (hasDerivAt_pi.mp (hx τ)) 0
    have h2 : HasDerivAt (fun τ ↦ x τ 2)
        ((ODE.michaelisMentenNetwork k₁ km₁ k₂ 0).massActionDrift (x τ) 2) τ :=
      (hasDerivAt_pi.mp (hx τ)) 2
    have hsum := h0.add h2
    have hdrift : (ODE.michaelisMentenNetwork k₁ km₁ k₂ 0).massActionDrift (x τ) 0 +
        (ODE.michaelisMentenNetwork k₁ km₁ k₂ 0).massActionDrift (x τ) 2 = 0 := by
      rw [ODE.massActionDrift_michaelisMentenNetwork]; simp
    rwa [hdrift] at hsum
  exact is_const_of_deriv_eq_zero (fun τ ↦ (hderiv τ).differentiableAt)
    (fun τ ↦ (hderiv τ).deriv) t 0

/-- Under enzyme conservation `e + c = e₀`, the `(s, c)` drift coordinates of
`ODE.michaelisMentenNetwork k₁ km₁ k₂ 0` coincide with `mmDrift k₁ km₁ k₂ e₀ (s, c)`. -/
theorem massActionDrift_michaelisMentenNetwork_irrev {k₁ km₁ k₂ e₀ e s c p : ℝ}
    (hcons : e + c = e₀) :
    ((ODE.michaelisMentenNetwork k₁ km₁ k₂ 0).massActionDrift ![e, s, c, p] 1,
      (ODE.michaelisMentenNetwork k₁ km₁ k₂ 0).massActionDrift ![e, s, c, p] 2) =
      mmDrift k₁ km₁ k₂ e₀ (s, c) := by
  have he : e = e₀ - c := by linarith
  rw [ODE.massActionDrift_michaelisMentenNetwork]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mmDrift_apply, he]
  ext <;> simp <;> ring

/-- Jacobian matrix `A = [[-k₁ e₀, k_{-1}], [k₁ e₀, -(k_{-1} + k₂)]]` of `mmDrift` at `(0, 0)`. -/
def mmJacobianZero (k₁ km₁ k₂ e₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -k₁ * e₀
    | 0, 1 => km₁
    | 1, 0 => k₁ * e₀
    | 1, 1 => -(km₁ + k₂)

theorem mmJacobianZero_def (k₁ km₁ k₂ e₀ : ℝ) :
    mmJacobianZero k₁ km₁ k₂ e₀ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -k₁ * e₀
        | 0, 1 => km₁
        | 1, 0 => k₁ * e₀
        | 1, 1 => -(km₁ + k₂) :=
  rfl

@[simp]
theorem mmJacobianZero_zero_zero (k₁ km₁ k₂ e₀ : ℝ) :
    mmJacobianZero k₁ km₁ k₂ e₀ 0 0 = -k₁ * e₀ := rfl

@[simp]
theorem mmJacobianZero_zero_one (k₁ km₁ k₂ e₀ : ℝ) :
    mmJacobianZero k₁ km₁ k₂ e₀ 0 1 = km₁ := rfl

@[simp]
theorem mmJacobianZero_one_zero (k₁ km₁ k₂ e₀ : ℝ) :
    mmJacobianZero k₁ km₁ k₂ e₀ 1 0 = k₁ * e₀ := rfl

@[simp]
theorem mmJacobianZero_one_one (k₁ km₁ k₂ e₀ : ℝ) :
    mmJacobianZero k₁ km₁ k₂ e₀ 1 1 = -(km₁ + k₂) := rfl

@[simp]
theorem mmJacobianZero_trace (k₁ km₁ k₂ e₀ : ℝ) :
    (mmJacobianZero k₁ km₁ k₂ e₀).trace = -(km₁ + k₂ + k₁ * e₀) := by
  simp [Matrix.trace, Fin.sum_univ_two]

@[simp]
theorem mmJacobianZero_det (k₁ km₁ k₂ e₀ : ℝ) :
    (mmJacobianZero k₁ km₁ k₂ e₀).det = k₁ * k₂ * e₀ := by
  simp [Matrix.det_fin_two]; ring

/-- The origin `(0, 0)` is an equilibrium of `mmDrift`. -/
theorem mmDrift_zero (k₁ km₁ k₂ e₀ : ℝ) :
    mmDrift k₁ km₁ k₂ e₀ (0, 0) = (0, 0) := by
  simp

/-- Fréchet differentiability of `mmDrift` at `(0, 0)` with derivative `mmJacobianZero`. -/
theorem hasFDerivAt_mmDrift_zero (k₁ km₁ k₂ e₀ : ℝ) :
    HasFDerivAt (mmDrift k₁ km₁ k₂ e₀)
      (ODE.prodMatrixCLM (mmJacobianZero k₁ km₁ k₂ e₀)) (0, 0) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ (mmDrift k₁ km₁ k₂ e₀ p).1)
      ((-k₁ * e₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        km₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
    have hlin : HasFDerivAt (fun p : ℝ × ℝ ↦ -k₁ * e₀ * p.1)
        ((-k₁ * e₀) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_fst.const_mul (-k₁ * e₀)
    have hprod : HasFDerivAt (fun p : ℝ × ℝ ↦ (k₁ * p.1 + km₁) * p.2)
        ((k₁ * (0 : ℝ × ℝ).1 + km₁) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (0 : ℝ × ℝ).2 • (k₁ • ContinuousLinearMap.fst ℝ ℝ ℝ)) (0, 0) :=
      ((hasFDerivAt_fst.const_mul k₁).add_const km₁).mul hasFDerivAt_snd
    exact (hlin.add hprod).congr_fderiv (by ext <;> simp)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (mmDrift k₁ km₁ k₂ e₀ p).2)
      ((k₁ * e₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(km₁ + k₂)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
    have hlin : HasFDerivAt (fun p : ℝ × ℝ ↦ k₁ * e₀ * p.1)
        ((k₁ * e₀) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_fst.const_mul (k₁ * e₀)
    have hprod : HasFDerivAt (fun p : ℝ × ℝ ↦ (k₁ * p.1 + km₁ + k₂) * p.2)
        ((k₁ * (0 : ℝ × ℝ).1 + km₁ + k₂) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (0 : ℝ × ℝ).2 • (k₁ • ContinuousLinearMap.fst ℝ ℝ ℝ)) (0, 0) :=
      (((hasFDerivAt_fst.const_mul k₁).add_const km₁).add_const k₂).mul hasFDerivAt_snd
    exact (hlin.sub hprod).congr_fderiv (by ext <;> simp [sub_eq_add_neg])
  rw [ODE.prodMatrixCLM_def, mmJacobianZero_zero_zero, mmJacobianZero_zero_one,
    mmJacobianZero_one_zero, mmJacobianZero_one_one]
  exact h1.prodMk h2

/-- The Michaelis constant `K_M = (k_{-1} + k₂) / k₁`. -/
def michaelisConst (k₁ km₁ k₂ : ℝ) : ℝ :=
  (km₁ + k₂) / k₁

theorem michaelisConst_def (k₁ km₁ k₂ : ℝ) :
    michaelisConst k₁ km₁ k₂ = (km₁ + k₂) / k₁ :=
  rfl

/-- Positivity of `K_M` when `k₁, k₂ > 0` and `k_{-1} ≥ 0`. -/
theorem michaelisConst_pos {k₁ km₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) :
    0 < michaelisConst k₁ km₁ k₂ :=
  div_pos (by linarith) hk₁

/-- The van Slyke--Cullen / catalytic ratio `K = k₂ / k₁`. -/
def catalyticRatio (k₁ k₂ : ℝ) : ℝ :=
  k₂ / k₁

theorem catalyticRatio_def (k₁ k₂ : ℝ) :
    catalyticRatio k₁ k₂ = k₂ / k₁ :=
  rfl

/-- Positivity of `K = k₂ / k₁` when `k₁, k₂ > 0`. -/
theorem catalyticRatio_pos {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    0 < catalyticRatio k₁ k₂ :=
  div_pos hk₂ hk₁

/-- `K ≤ K_M` whenever `k₁ > 0` and `k_{-1} ≥ 0`. -/
theorem catalyticRatio_le_michaelisConst {k₁ km₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) :
    catalyticRatio k₁ k₂ ≤ michaelisConst k₁ km₁ k₂ :=
  div_le_div_of_nonneg_right (by linarith) hk₁.le

/-- Standard quasi-steady-state (sQSS) manifold `c = e₀ * s / (K_M + s)` (`c`-nullcline). -/
def sqssManifold (k₁ km₁ k₂ e₀ s : ℝ) : ℝ :=
  e₀ * s / (michaelisConst k₁ km₁ k₂ + s)

theorem sqssManifold_def (k₁ km₁ k₂ e₀ s : ℝ) :
    sqssManifold k₁ km₁ k₂ e₀ s = e₀ * s / (michaelisConst k₁ km₁ k₂ + s) :=
  rfl

/-- On the sQSS manifold `c = sqssManifold k₁ km₁ k₂ e₀ s`, the complex rate `dc/dt` vanishes
whenever `k₁ ≠ 0` and `K_M + s ≠ 0`. -/
theorem mmDrift_snd_sqssManifold {k₁ km₁ k₂ e₀ s : ℝ} (hk₁ : k₁ ≠ 0)
    (hdenom : michaelisConst k₁ km₁ k₂ + s ≠ 0) :
    (mmDrift k₁ km₁ k₂ e₀ (s, sqssManifold k₁ km₁ k₂ e₀ s)).2 = 0 := by
  have hdenom' : km₁ + k₂ + k₁ * s ≠ 0 := by
    intro h0
    apply hdenom
    rw [michaelisConst_def]
    field_simp [hk₁]
    linarith
  rw [mmDrift_apply, sqssManifold_def, michaelisConst_def]
  field_simp [hk₁, hdenom, hdenom']
  ring

/-- Standard Michaelis--Menten reduced substrate drift `-k₂ * e₀ * s / (K_M + s)`. -/
def sqssReducedDrift (k₁ km₁ k₂ e₀ s : ℝ) : ℝ :=
  -(k₂ * e₀ * s / (michaelisConst k₁ km₁ k₂ + s))

theorem sqssReducedDrift_def (k₁ km₁ k₂ e₀ s : ℝ) :
    sqssReducedDrift k₁ km₁ k₂ e₀ s = -(k₂ * e₀ * s / (michaelisConst k₁ km₁ k₂ + s)) :=
  rfl

/-- Evaluating the first component of `mmDrift` along the sQSS manifold yields the
Michaelis--Menten rate law `-k₁ k₂ e₀ s / (k_{-1} + k₂ + k₁ s) = -k₂ e₀ s / (K_M + s)`. -/
theorem mmDrift_fst_sqssManifold {k₁ km₁ k₂ e₀ s : ℝ} (hk₁ : k₁ ≠ 0)
    (hdenom : michaelisConst k₁ km₁ k₂ + s ≠ 0) :
    (mmDrift k₁ km₁ k₂ e₀ (s, sqssManifold k₁ km₁ k₂ e₀ s)).1 =
      -(k₁ * k₂ * e₀ * s / (km₁ + k₂ + k₁ * s)) ∧
    -(k₁ * k₂ * e₀ * s / (km₁ + k₂ + k₁ * s)) =
      sqssReducedDrift k₁ km₁ k₂ e₀ s := by
  have hdenom' : km₁ + k₂ + k₁ * s ≠ 0 := by
    intro h0
    apply hdenom
    rw [michaelisConst_def]
    field_simp [hk₁]
    linarith
  rw [mmDrift_apply, sqssManifold_def, sqssReducedDrift_def, michaelisConst_def]
  constructor
  · field_simp [hk₁, hdenom, hdenom']; ring
  · field_simp [hk₁, hdenom, hdenom']

/-- Heineken--Tsuchiya--Aris dimensionless parameter `ε_HTA = e₀ / s₀`. -/
def epsHTA (e₀ s₀ : ℝ) : ℝ :=
  e₀ / s₀

theorem epsHTA_def (e₀ s₀ : ℝ) :
    epsHTA e₀ s₀ = e₀ / s₀ :=
  rfl

/-- Segel--Slemrod dimensionless parameter `ε_SSl = k₁ e₀ / (k_{-1} + k₂ + k₁ s₀)`. -/
def epsSSl (k₁ km₁ k₂ e₀ s₀ : ℝ) : ℝ :=
  k₁ * e₀ / (km₁ + k₂ + k₁ * s₀)

theorem epsSSl_def (k₁ km₁ k₂ e₀ s₀ : ℝ) :
    epsSSl k₁ km₁ k₂ e₀ s₀ = k₁ * e₀ / (km₁ + k₂ + k₁ * s₀) :=
  rfl

/-- Identity `ε_SSl = e₀ / (K_M + s₀)` for `k₁ ≠ 0`. -/
theorem epsSSl_eq_michaelisConst {k₁ km₁ k₂ e₀ s₀ : ℝ} (hk₁ : k₁ ≠ 0)
    (hdenom : michaelisConst k₁ km₁ k₂ + s₀ ≠ 0) :
    epsSSl k₁ km₁ k₂ e₀ s₀ = e₀ / (michaelisConst k₁ km₁ k₂ + s₀) := by
  have hdenom' : km₁ + k₂ + k₁ * s₀ ≠ 0 := by
    intro h0
    apply hdenom
    rw [michaelisConst_def]
    field_simp [hk₁]
    linarith
  rw [epsSSl_def, michaelisConst_def]
  field_simp [hk₁, hdenom, hdenom']

/-- Borghans--de Boer--Segel total QSS parameter `ε_BdBS = K e₀ / (K_M + e₀ + s₀)²`. -/
def epsBdBS (k₁ km₁ k₂ e₀ s₀ : ℝ) : ℝ :=
  catalyticRatio k₁ k₂ * e₀ / (michaelisConst k₁ km₁ k₂ + e₀ + s₀) ^ 2

theorem epsBdBS_def (k₁ km₁ k₂ e₀ s₀ : ℝ) :
    epsBdBS k₁ km₁ k₂ e₀ s₀ =
      catalyticRatio k₁ k₂ * e₀ / (michaelisConst k₁ km₁ k₂ + e₀ + s₀) ^ 2 :=
  rfl

/-- Comparison `ε_BdBS ≤ ε_SSl` for `k₁, k₂ > 0` and `k_{-1}, e₀, s₀ ≥ 0`. -/
theorem epsBdBS_le_epsSSl {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 ≤ e₀) (hs₀ : 0 ≤ s₀) :
    epsBdBS k₁ km₁ k₂ e₀ s₀ ≤ epsSSl k₁ km₁ k₂ e₀ s₀ := by
  have hKM : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos hk₁ hkm₁ hk₂
  have hK_le : catalyticRatio k₁ k₂ ≤ michaelisConst k₁ km₁ k₂ :=
    catalyticRatio_le_michaelisConst (k₁ := k₁) (km₁ := km₁) (k₂ := k₂) hk₁ hkm₁
  have hd1 : 0 < michaelisConst k₁ km₁ k₂ + s₀ := by linarith
  have hd2 : 0 < michaelisConst k₁ km₁ k₂ + e₀ + s₀ := by linarith
  rw [epsBdBS_def, epsSSl_eq_michaelisConst hk₁.ne' hd1.ne']
  have hsq : (michaelisConst k₁ km₁ k₂ + s₀) * michaelisConst k₁ km₁ k₂ ≤
      (michaelisConst k₁ km₁ k₂ + e₀ + s₀) ^ 2 := by
    nlinarith [he₀, hs₀, hKM]
  calc catalyticRatio k₁ k₂ * e₀ / (michaelisConst k₁ km₁ k₂ + e₀ + s₀) ^ 2
      ≤ michaelisConst k₁ km₁ k₂ * e₀ /
          ((michaelisConst k₁ km₁ k₂ + s₀) * michaelisConst k₁ km₁ k₂) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hK_le he₀)
          (mul_pos hd1 hKM) hsq
    _ = e₀ / (michaelisConst k₁ km₁ k₂ + s₀) := by field_simp [hKM.ne', hd1.ne']

/-- Discriminant `(K_M + e₀ + s₀)² - 4 e₀ s₀` appearing in Tzafriri's timescales. -/
def tzafririDiscriminant (k₁ km₁ k₂ e₀ s₀ : ℝ) : ℝ :=
  (michaelisConst k₁ km₁ k₂ + e₀ + s₀) ^ 2 - 4 * e₀ * s₀

theorem tzafririDiscriminant_def (k₁ km₁ k₂ e₀ s₀ : ℝ) :
    tzafririDiscriminant k₁ km₁ k₂ e₀ s₀ =
      (michaelisConst k₁ km₁ k₂ + e₀ + s₀) ^ 2 - 4 * e₀ * s₀ :=
  rfl

/-- Lower bound `tzafririDiscriminant ≥ 4 K_M e₀` for all parameter values. -/
theorem tzafririDiscriminant_ge (k₁ km₁ k₂ e₀ s₀ : ℝ) :
    4 * michaelisConst k₁ km₁ k₂ * e₀ ≤ tzafririDiscriminant k₁ km₁ k₂ e₀ s₀ := by
  rw [tzafririDiscriminant_def]
  nlinarith [sq_nonneg (michaelisConst k₁ km₁ k₂ + s₀ - e₀)]

/-- Strict positivity of `tzafririDiscriminant` when `k₁, k₂, e₀ > 0` and `k_{-1} ≥ 0`. -/
theorem tzafririDiscriminant_pos {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    0 < tzafririDiscriminant k₁ km₁ k₂ e₀ s₀ :=
  lt_of_lt_of_le (by positivity [michaelisConst_pos hk₁ hkm₁ hk₂])
    (tzafririDiscriminant_ge k₁ km₁ k₂ e₀ s₀)

/-- Tzafriri's fast complex timescale `t_C = 1 / (k₁ √((K_M + e₀ + s₀)² - 4 e₀ s₀))`. -/
def tzafririTimescaleC (k₁ km₁ k₂ e₀ s₀ : ℝ) : ℝ :=
  1 / (k₁ * Real.sqrt (tzafririDiscriminant k₁ km₁ k₂ e₀ s₀))

theorem tzafririTimescaleC_def (k₁ km₁ k₂ e₀ s₀ : ℝ) :
    tzafririTimescaleC k₁ km₁ k₂ e₀ s₀ =
      1 / (k₁ * Real.sqrt (tzafririDiscriminant k₁ km₁ k₂ e₀ s₀)) :=
  rfl

/-- Tzafriri's slow substrate timescale
`t_S = 2 s₀ / (k₂ (K_M + e₀ + s₀ - √((K_M + e₀ + s₀)² - 4 e₀ s₀)))`. -/
def tzafririTimescaleS (k₁ km₁ k₂ e₀ s₀ : ℝ) : ℝ :=
  2 * s₀ / (k₂ * (michaelisConst k₁ km₁ k₂ + e₀ + s₀ -
    Real.sqrt (tzafririDiscriminant k₁ km₁ k₂ e₀ s₀)))

theorem tzafririTimescaleS_def (k₁ km₁ k₂ e₀ s₀ : ℝ) :
    tzafririTimescaleS k₁ km₁ k₂ e₀ s₀ =
      2 * s₀ / (k₂ * (michaelisConst k₁ km₁ k₂ + e₀ + s₀ -
        Real.sqrt (tzafririDiscriminant k₁ km₁ k₂ e₀ s₀))) :=
  rfl

/-- Tzafriri's timescale ratio `ε_T = t_C / t_S`. -/
def epsTzafriri (k₁ km₁ k₂ e₀ s₀ : ℝ) : ℝ :=
  tzafririTimescaleC k₁ km₁ k₂ e₀ s₀ / tzafririTimescaleS k₁ km₁ k₂ e₀ s₀

theorem epsTzafriri_def (k₁ km₁ k₂ e₀ s₀ : ℝ) :
    epsTzafriri k₁ km₁ k₂ e₀ s₀ =
      tzafririTimescaleC k₁ km₁ k₂ e₀ s₀ / tzafririTimescaleS k₁ km₁ k₂ e₀ s₀ :=
  rfl

/-- **Tzafriri's uniform upper bound**: for all `k₁, k₂, e₀, s₀ > 0` and `k_{-1} ≥ 0`,
`ε_T ≤ K / (4 K_M) ≤ 1 / 4`. -/
theorem epsTzafriri_le_quarter {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 < s₀) :
    epsTzafriri k₁ km₁ k₂ e₀ s₀ ≤ catalyticRatio k₁ k₂ / (4 * michaelisConst k₁ km₁ k₂) ∧
      catalyticRatio k₁ k₂ / (4 * michaelisConst k₁ km₁ k₂) ≤ 1 / 4 := by
  set KM := michaelisConst k₁ km₁ k₂
  set M := KM + e₀ + s₀
  set D := tzafririDiscriminant k₁ km₁ k₂ e₀ s₀
  have hKM : 0 < KM := michaelisConst_pos hk₁ hkm₁ hk₂
  have hM : 0 < M := by dsimp [M]; linarith
  have hD : 0 < D := tzafririDiscriminant_pos hk₁ hkm₁ hk₂ he₀
  have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  have hsqrtD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hdiff_identity : (M - Real.sqrt D) * (M + Real.sqrt D) = 4 * e₀ * s₀ := by
    have hD_eq : D = M ^ 2 - 4 * e₀ * s₀ := tzafririDiscriminant_def k₁ km₁ k₂ e₀ s₀
    nlinarith [hsqD, hD_eq]
  have hplus_pos : 0 < M + Real.sqrt D := by linarith
  have hminus_eq : M - Real.sqrt D = 4 * e₀ * s₀ / (M + Real.sqrt D) :=
    eq_div_of_mul_eq hplus_pos.ne' hdiff_identity
  have hsqrtD_ge : 2 * Real.sqrt (KM * e₀) ≤ Real.sqrt D := by
    have h1 : (2 * Real.sqrt (KM * e₀)) ^ 2 ≤ D := by
      calc (2 * Real.sqrt (KM * e₀)) ^ 2 = 4 * (Real.sqrt (KM * e₀) ^ 2) := by ring
        _ = 4 * (KM * e₀) := by rw [Real.sq_sqrt (mul_nonneg hKM.le he₀.le)]
        _ = 4 * KM * e₀ := by ring
        _ ≤ D := tzafririDiscriminant_ge k₁ km₁ k₂ e₀ s₀
    nlinarith [Real.sqrt_nonneg (KM * e₀)]
  have hplus_ge : 4 * Real.sqrt (KM * e₀) ≤ M + Real.sqrt D := by
    have hamgm : 2 * Real.sqrt (KM * e₀) ≤ KM + e₀ := by
      have hsq : 0 ≤ (Real.sqrt KM - Real.sqrt e₀) ^ 2 := sq_nonneg _
      have hmul : Real.sqrt (KM * e₀) = Real.sqrt KM * Real.sqrt e₀ := Real.sqrt_mul hKM.le e₀
      nlinarith [Real.sq_sqrt hKM.le, Real.sq_sqrt he₀.le, hmul]
    dsimp [M]; linarith
  have hdenom_ge : 8 * (KM * e₀) ≤ Real.sqrt D * (M + Real.sqrt D) := by
    have hprod := mul_le_mul hsqrtD_ge hplus_ge
      (by positivity) (by positivity)
    calc 8 * (KM * e₀) = 8 * (Real.sqrt (KM * e₀) ^ 2) := by
          rw [Real.sq_sqrt (mul_nonneg hKM.le he₀.le)]
      _ = (2 * Real.sqrt (KM * e₀)) * (4 * Real.sqrt (KM * e₀)) := by ring
      _ ≤ Real.sqrt D * (M + Real.sqrt D) := hprod
  have heps_eq : epsTzafriri k₁ km₁ k₂ e₀ s₀ =
      2 * catalyticRatio k₁ k₂ * e₀ / (Real.sqrt D * (M + Real.sqrt D)) := by
    rw [epsTzafriri_def, tzafririTimescaleC_def, tzafririTimescaleS_def, catalyticRatio_def]
    change 1 / (k₁ * Real.sqrt D) / (2 * s₀ / (k₂ * (M - Real.sqrt D))) =
      2 * (k₂ / k₁) * e₀ / (Real.sqrt D * (M + Real.sqrt D))
    rw [hminus_eq]
    field_simp [hk₁.ne', hk₂.ne', hs₀.ne', hsqrtD_pos.ne', hplus_pos.ne']
    norm_num
  constructor
  · rw [heps_eq, catalyticRatio_def]
    have hK_nonneg : 0 ≤ k₂ / k₁ := (div_pos hk₂ hk₁).le
    calc 2 * (k₂ / k₁) * e₀ / (Real.sqrt D * (M + Real.sqrt D))
        ≤ 2 * (k₂ / k₁) * e₀ / (8 * (KM * e₀)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom_ge
      _ = (k₂ / k₁) / (4 * KM) := by field_simp [hKM.ne', he₀.ne']; ring
  · rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    linarith [catalyticRatio_le_michaelisConst (k₁ := k₁) (km₁ := km₁) (k₂ := k₂) hk₁ hkm₁]

/-- Reich--Selkov local parameter `ε_RS = e₀ / K_M`. -/
def epsRS (k₁ km₁ k₂ e₀ : ℝ) : ℝ :=
  e₀ / michaelisConst k₁ km₁ k₂

theorem epsRS_def (k₁ km₁ k₂ e₀ : ℝ) :
    epsRS k₁ km₁ k₂ e₀ = e₀ / michaelisConst k₁ km₁ k₂ :=
  rfl

end

end Papers.arxiv_2112_04098
