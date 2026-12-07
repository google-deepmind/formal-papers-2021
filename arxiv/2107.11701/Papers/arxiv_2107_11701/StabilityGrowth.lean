module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min-Jhe Lu, Wenrui Hao, Chun Liu, John
   Lowengrub, Shuwang Li, "Nonlinear simulation of vascular tumor growth with chemotaxis and the
   control of necrosis", arXiv:2107.11701v2, https://arxiv.org/abs/2107.11701, DOI:
   https://doi.org/10.1016/j.jcp.2022.111153. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Filter
public import Papers.arxiv_2107_11701.LinearStability
public import TauCeti.Analysis.SpecialFunctions.BesselI
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Linear Stability Analysis: Pressure System, Growth Rates, Repairs, and Cristini Limits

This module completes the linear stability analysis of a radially symmetric vascular tumor with a
fixed necrotic core of radius `R₀` and perturbed outer boundary `r(θ, t) = R(t) + δ(t) cos(l θ)`.

All results are proved under standard Lean axioms using `Papers.arxiv_2107_11701.LinearStability`
and canonical `Real.besselI`/`Real.besselK` APIs. We establish:
- first-order `HasDerivAt` expansions at `δ = 0` of the planar polar curvature `κ` and radial
  projection `n · x`;
- the exact modified-pressure linear system, uniqueness of `(C₁, C₂, D₁, D₂)`, repaired pressure
  field `p(r)`, necrotic pressure `p|_{Γ₀}`, and outer pressure flux `(∂p/∂n)|_Γ`;
- genuine counterexamples and repairs for three algebraic/sign discrepancies in the chemotaxis
  (`χ_σ`) terms of the source derivation (spurious `-(R₀/R) F₀` inside `D₁, D₂`, swapped radial
  basis factor in `p(r)` and `p|_{Γ₀}`, and missing sign flip on `-χ_σ` in `δ⁻¹ dδ/dt`), together
  with exact agreement at `χ_σ = 0`;
- the evolution equations `dR/dt`, `R⁻¹ dR/dt`, `δ⁻¹ dδ/dt`, `(δ/R)⁻¹ d(δ/R)/dt`, and the critical
  apoptosis threshold `𝒜_c` separating stable and unstable regimes;
- exact convergence in the iterated limit `R₀ → 0+` followed by `β → +∞` to the Cristini et al.
  (2003/2010) radius and shape-factor growth rates.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_11701

open Filter Set Topology

/-! ### Perturbed-Circle Geometry: Signed Curvature and Normal Projection -/

/-- Planar signed curvature of a polar curve `r(θ)` in terms of `(r, r', r'')`:
`κ = (r^2 + 2 r'^2 - r r'') / (r^2 + r'^2)^(3/2)`. -/
def polarCurvature (r r' r'' : ℝ) : ℝ :=
  (r ^ 2 + 2 * r' ^ 2 - r * r'') / (r ^ 2 + r' ^ 2) ^ ((3 : ℝ) / 2)

/-- Definitional unfolding of `polarCurvature`. -/
theorem polarCurvature_def :
    polarCurvature = fun r r' r'' ↦
      (r ^ 2 + 2 * r' ^ 2 - r * r'') / (r ^ 2 + r' ^ 2) ^ ((3 : ℝ) / 2) := by rfl

/-- Pointwise evaluation of `polarCurvature`. -/
@[simp]
theorem polarCurvature_apply (r r' r'' : ℝ) :
    polarCurvature r r' r'' =
      (r ^ 2 + 2 * r' ^ 2 - r * r'') / (r ^ 2 + r' ^ 2) ^ ((3 : ℝ) / 2) := by rfl

/-- Outward radial projection `n · x = r^2 / √(r^2 + r'^2)` for a polar curve `r(θ)`. -/
def polarNormalDotPos (r r' : ℝ) : ℝ :=
  r ^ 2 / Real.sqrt (r ^ 2 + r' ^ 2)

/-- Definitional unfolding of `polarNormalDotPos`. -/
theorem polarNormalDotPos_def :
    polarNormalDotPos = fun r r' ↦ r ^ 2 / Real.sqrt (r ^ 2 + r' ^ 2) := by rfl

/-- Pointwise evaluation of `polarNormalDotPos`. -/
@[simp]
theorem polarNormalDotPos_apply (r r' : ℝ) :
    polarNormalDotPos r r' = r ^ 2 / Real.sqrt (r ^ 2 + r' ^ 2) := by rfl

/-- On an unperturbed circle of radius `R > 0`, `polarCurvature R 0 0 = 1 / R`. -/
theorem polarCurvature_circle {R : ℝ} (hR : 0 < R) :
    polarCurvature R 0 0 = 1 / R := by
  simp only [polarCurvature_apply, sq, mul_zero, add_zero, sub_zero]
  have hrpow : (R * R) ^ ((3 : ℝ) / 2) = R ^ 3 := by
    rw [← sq, ← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]
    norm_num
  rw [hrpow]
  field_simp [hR.ne']

/-- On an unperturbed circle of radius `R > 0`, `polarNormalDotPos R 0 = R`. -/
theorem polarNormalDotPos_circle {R : ℝ} (hR : 0 < R) :
    polarNormalDotPos R 0 = R := by
  simp only [polarNormalDotPos_apply, sq, mul_zero, add_zero, Real.sqrt_mul_self hR.le]
  field_simp [hR.ne']

/-- First-order linearization of the signed curvature of `r(θ) = R + δ cos(l θ)` at `δ = 0`:
`dκ/dδ|_{δ = 0} = ((l^2 - 1) / R^2) cos(l θ)`. -/
theorem hasDerivAt_polarCurvature_perturbed {R : ℝ} (hR : 0 < R) (l : ℕ) (θ : ℝ) :
    HasDerivAt
      (fun δ : ℝ ↦ polarCurvature (R + δ * Real.cos ((l : ℝ) * θ))
        (-(δ * (l : ℝ) * Real.sin ((l : ℝ) * θ)))
        (-(δ * (l : ℝ) ^ 2 * Real.cos ((l : ℝ) * θ))))
      (((l : ℝ) ^ 2 - 1) / R ^ 2 * Real.cos ((l : ℝ) * θ)) 0 := by
  set c : ℝ := Real.cos ((l : ℝ) * θ)
  set s : ℝ := Real.sin ((l : ℝ) * θ)
  have hr : HasDerivAt (fun δ : ℝ ↦ R + δ * c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add R
  have hr' : HasDerivAt (fun δ : ℝ ↦ -(δ * (l : ℝ) * s)) (-((l : ℝ) * s)) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).mul_const (l : ℝ)).mul_const s).neg).congr_deriv (by ring)
  have hr'' : HasDerivAt (fun δ : ℝ ↦ -(δ * (l : ℝ) ^ 2 * c)) (-((l : ℝ) ^ 2 * c)) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).mul_const ((l : ℝ) ^ 2)).mul_const c).neg).congr_deriv (by ring)
  have hnum : HasDerivAt
      (fun δ : ℝ ↦ (R + δ * c) ^ 2 + 2 * (-(δ * (l : ℝ) * s)) ^ 2 -
        (R + δ * c) * (-(δ * (l : ℝ) ^ 2 * c)))
      (R * (2 + (l : ℝ) ^ 2) * c) 0 :=
    ((((hr.pow 2).add ((hr'.pow 2).const_mul 2)).sub (hr.mul hr'')).congr_deriv (by ring))
  have hsum : HasDerivAt
      (fun δ : ℝ ↦ (R + δ * c) ^ 2 + (-(δ * (l : ℝ) * s)) ^ 2) (2 * R * c) 0 :=
    (((hr.pow 2).add (hr'.pow 2)).congr_deriv (by ring))
  have hbase : (R + (0 : ℝ) * c) ^ 2 + (-(0 * (l : ℝ) * s)) ^ 2 = R ^ 2 := by ring
  have hden : HasDerivAt
      (fun δ : ℝ ↦ ((R + δ * c) ^ 2 + (-(δ * (l : ℝ) * s)) ^ 2) ^ ((3 : ℝ) / 2))
      (3 * R ^ 2 * c) 0 := by
    refine (hsum.rpow_const (p := (3 : ℝ) / 2)
      (Or.inl (by rw [hbase]; exact pow_ne_zero 2 hR.ne'))).congr_deriv ?_
    rw [hbase, show (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 by norm_num, ← Real.rpow_natCast R 2,
      ← Real.rpow_mul hR.le]
    norm_num; ring
  have hden0 : ((R + (0 : ℝ) * c) ^ 2 + (-(0 * (l : ℝ) * s)) ^ 2) ^ ((3 : ℝ) / 2) = R ^ 3 := by
    rw [hbase, ← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]; norm_num
  have hq := hnum.div hden (by rw [hden0]; exact pow_ne_zero 3 hR.ne')
  simp only [polarCurvature_apply]
  refine hq.congr_deriv ?_
  rw [hden0, show (R + (0 : ℝ) * c) ^ 2 + 2 * (-(0 * (l : ℝ) * s)) ^ 2 -
      (R + (0 : ℝ) * c) * (-(0 * (l : ℝ) ^ 2 * c)) = R ^ 2 by ring]
  field_simp [hR.ne']; ring

/-- First-order linearization of the outward normal projection `n · x` of `r(θ) = R + δ cos(l θ)`
at `δ = 0`: `d(n · x)/dδ|_{δ = 0} = cos(l θ)`. -/
theorem hasDerivAt_polarNormalDotPos_perturbed {R : ℝ} (hR : 0 < R) (l : ℕ) (θ : ℝ) :
    HasDerivAt
      (fun δ : ℝ ↦ polarNormalDotPos (R + δ * Real.cos ((l : ℝ) * θ))
        (-(δ * (l : ℝ) * Real.sin ((l : ℝ) * θ))))
      (Real.cos ((l : ℝ) * θ)) 0 := by
  set c : ℝ := Real.cos ((l : ℝ) * θ)
  set s : ℝ := Real.sin ((l : ℝ) * θ)
  have hr : HasDerivAt (fun δ : ℝ ↦ R + δ * c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add R
  have hr' : HasDerivAt (fun δ : ℝ ↦ -(δ * (l : ℝ) * s)) (-((l : ℝ) * s)) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).mul_const (l : ℝ)).mul_const s).neg).congr_deriv (by ring)
  have hnum : HasDerivAt (fun δ : ℝ ↦ (R + δ * c) ^ 2) (2 * R * c) 0 :=
    (hr.pow 2).congr_deriv (by ring)
  have hsum : HasDerivAt
      (fun δ : ℝ ↦ (R + δ * c) ^ 2 + (-(δ * (l : ℝ) * s)) ^ 2) (2 * R * c) 0 :=
    ((hr.pow 2).add (hr'.pow 2)).congr_deriv (by ring)
  have hbase : (R + (0 : ℝ) * c) ^ 2 + (-(0 * (l : ℝ) * s)) ^ 2 = R ^ 2 := by ring
  have hsq : Real.sqrt ((R + (0 : ℝ) * c) ^ 2 + (-(0 * (l : ℝ) * s)) ^ 2) = R := by
    rw [hbase, Real.sqrt_sq hR.le]
  have hden : HasDerivAt
      (fun δ : ℝ ↦ Real.sqrt ((R + δ * c) ^ 2 + (-(δ * (l : ℝ) * s)) ^ 2)) c 0 := by
    refine (hsum.sqrt (by rw [hbase]; exact pow_ne_zero 2 hR.ne')).congr_deriv ?_
    rw [hsq]; field_simp [hR.ne']
  have hq := hnum.div hden (by rw [hsq]; exact hR.ne')
  simp only [polarNormalDotPos_apply]
  refine hq.congr_deriv ?_
  rw [hsq, show (R + (0 : ℝ) * c) ^ 2 = R ^ 2 by ring]; field_simp [hR.ne']; ring

/-! ### Shorthand Nutrient Trace Combinations and Pressure Ansatz -/

/-- First-order outer nutrient trace `S₁ = A₁ I₁(R) - A₂ K₁(R) + B₁ I_l(R) + B₂ K_l(R)`. -/
def outerNutrientPert (l : ℕ) (σ_u R₀ R β : ℝ) : ℝ :=
  coeffA1 σ_u R₀ R β * Real.besselI 1 R - coeffA2 σ_u R₀ R β * Real.besselK 1 R +
    coeffB1 l σ_u R₀ R β * Real.besselI (l : ℝ) R +
    coeffB2 l σ_u R₀ R β * Real.besselK (l : ℝ) R

/-- Pointwise evaluation of `outerNutrientPert`. -/
@[simp]
theorem outerNutrientPert_apply (l : ℕ) (σ_u R₀ R β : ℝ) :
    outerNutrientPert l σ_u R₀ R β =
      coeffA1 σ_u R₀ R β * Real.besselI 1 R - coeffA2 σ_u R₀ R β * Real.besselK 1 R +
        coeffB1 l σ_u R₀ R β * Real.besselI (l : ℝ) R +
        coeffB2 l σ_u R₀ R β * Real.besselK (l : ℝ) R := by rfl

/-- Radial necrotic-boundary nutrient flux `F₀ = A₁ I₁(R₀) - A₂ K₁(R₀)`. -/
def necroticRadialFlux (σ_u R₀ R β : ℝ) : ℝ :=
  coeffA1 σ_u R₀ R β * Real.besselI 1 R₀ - coeffA2 σ_u R₀ R β * Real.besselK 1 R₀

/-- Pointwise evaluation of `necroticRadialFlux`. -/
@[simp]
theorem necroticRadialFlux_apply (σ_u R₀ R β : ℝ) :
    necroticRadialFlux σ_u R₀ R β =
      coeffA1 σ_u R₀ R β * Real.besselI 1 R₀ - coeffA2 σ_u R₀ R β * Real.besselK 1 R₀ := by rfl

/-- First-order necrotic-boundary nutrient flux `F₁ = B₁ I_{l - 1}(R₀) - B₂ K_{l - 1}(R₀)`. -/
def necroticPertFlux (l : ℕ) (σ_u R₀ R β : ℝ) : ℝ :=
  coeffB1 l σ_u R₀ R β * Real.besselI ((l : ℝ) - 1) R₀ -
    coeffB2 l σ_u R₀ R β * Real.besselK ((l : ℝ) - 1) R₀

/-- Pointwise evaluation of `necroticPertFlux`. -/
@[simp]
theorem necroticPertFlux_apply (l : ℕ) (σ_u R₀ R β : ℝ) :
    necroticPertFlux l σ_u R₀ R β =
      coeffB1 l σ_u R₀ R β * Real.besselI ((l : ℝ) - 1) R₀ -
        coeffB2 l σ_u R₀ R β * Real.besselK ((l : ℝ) - 1) R₀ := by rfl

/-- Annular harmonic mode factor `(R^(2 l) - R₀^(2 l)) / (R^(2 l) + R₀^(2 l))`. -/
def modeRatio (l : ℕ) (R₀ R : ℝ) : ℝ :=
  (R ^ (2 * l) - R₀ ^ (2 * l)) / (R ^ (2 * l) + R₀ ^ (2 * l))

/-- Pointwise evaluation of `modeRatio`. -/
@[simp]
theorem modeRatio_apply (l : ℕ) (R₀ R : ℝ) :
    modeRatio l R₀ R = (R ^ (2 * l) - R₀ ^ (2 * l)) / (R ^ (2 * l) + R₀ ^ (2 * l)) := by rfl

/-- Equivalent form `modeRatio l R₀ R = 1 - 2 R₀^(2 l) / (R^(2 l) + R₀^(2 l))`. -/
theorem modeRatio_eq_one_sub (l : ℕ) {R₀ R : ℝ} (hpos : 0 < R ^ (2 * l) + R₀ ^ (2 * l)) :
    modeRatio l R₀ R = 1 - 2 * R₀ ^ (2 * l) / (R ^ (2 * l) + R₀ ^ (2 * l)) := by
  simp only [modeRatio_apply]; field_simp [hpos.ne']; ring

/-- First-order perturbed modified-pressure ansatz
`p(r) = C₁ + C₂ log r + δ e (D₁ r^l + D₂ / r^l)`. -/
def perturbedPressure (C₁ C₂ D₁ D₂ : ℝ) (l : ℕ) (e δ r : ℝ) : ℝ :=
  C₁ + C₂ * Real.log r + δ * e * (D₁ * r ^ l + D₂ / r ^ l)

/-- Definitional unfolding of `perturbedPressure`. -/
theorem perturbedPressure_def (C₁ C₂ D₁ D₂ : ℝ) (l : ℕ) (e δ : ℝ) :
    perturbedPressure C₁ C₂ D₁ D₂ l e δ = fun r ↦
      C₁ + C₂ * Real.log r + δ * e * (D₁ * r ^ l + D₂ / r ^ l) := by rfl

/-- Pointwise evaluation of `perturbedPressure`. -/
@[simp]
theorem perturbedPressure_apply (C₁ C₂ D₁ D₂ : ℝ) (l : ℕ) (e δ r : ℝ) :
    perturbedPressure C₁ C₂ D₁ D₂ l e δ r =
      C₁ + C₂ * Real.log r + δ * e * (D₁ * r ^ l + D₂ / r ^ l) := by rfl

/-- Radial derivative `∂_r p` of `perturbedPressure` for `l ≥ 1`, `r > 0`. -/
def perturbedPressureDerivR (C₂ D₁ D₂ : ℝ) (l : ℕ) (e δ r : ℝ) : ℝ :=
  C₂ / r + δ * e * (l : ℝ) * (D₁ * r ^ (l - 1) - D₂ / r ^ (l + 1))

/-- Definitional unfolding of `perturbedPressureDerivR`. -/
theorem perturbedPressureDerivR_def (C₂ D₁ D₂ : ℝ) (l : ℕ) (e δ : ℝ) :
    perturbedPressureDerivR C₂ D₁ D₂ l e δ = fun r ↦
      C₂ / r + δ * e * (l : ℝ) * (D₁ * r ^ (l - 1) - D₂ / r ^ (l + 1)) := by rfl

/-- Pointwise evaluation of `perturbedPressureDerivR`. -/
@[simp]
theorem perturbedPressureDerivR_apply (C₂ D₁ D₂ : ℝ) (l : ℕ) (e δ r : ℝ) :
    perturbedPressureDerivR C₂ D₁ D₂ l e δ r =
      C₂ / r + δ * e * (l : ℝ) * (D₁ * r ^ (l - 1) - D₂ / r ^ (l + 1)) := by rfl

/-- The radial derivative of `perturbedPressure` for `r ≠ 0` equals `perturbedPressureDerivR`. -/
theorem hasDerivAt_perturbedPressure_r (C₁ C₂ D₁ D₂ : ℝ) {l : ℕ} (hl : 1 ≤ l) (e δ : ℝ)
    {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (perturbedPressure C₁ C₂ D₁ D₂ l e δ)
      (perturbedPressureDerivR C₂ D₁ D₂ l e δ r) r := by
  rw [perturbedPressure_def, perturbedPressureDerivR_apply]
  have hlog : HasDerivAt (fun s : ℝ ↦ C₁ + C₂ * Real.log s) (C₂ / r) r := by
    have h := ((Real.hasDerivAt_log hr).const_mul C₂).const_add C₁
    exact h.congr_deriv (by rw [div_eq_mul_inv])
  have hpow1 := (hasDerivAt_pow l r).const_mul D₁
  have hpow2 : HasDerivAt (fun s : ℝ ↦ D₂ / s ^ l) (-(D₂ * (l : ℝ) / r ^ (l + 1))) r := by
    have h := (hasDerivAt_const r D₂).div (hasDerivAt_pow l r) (pow_ne_zero l hr)
    refine h.congr_deriv ?_
    cases l with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, zero_mul, zero_sub]
      field_simp [hr]
      ring
  have htot := hlog.add ((hpow1.add hpow2).const_mul (δ * e))
  refine htot.congr_deriv ?_
  ring

/-- First-order outer boundary expansion (`HasDerivAt` at `δ = 0`) of `p(R + δ e, δ)`. -/
theorem hasDerivAt_perturbedPressure_outer (C₁ C₂ D₁ D₂ : ℝ) (l : ℕ) (e : ℝ)
    {R : ℝ} (hR : R ≠ 0) :
    HasDerivAt (fun δ : ℝ ↦ perturbedPressure C₁ C₂ D₁ D₂ l e δ (R + δ * e))
      (e * (C₂ / R + D₁ * R ^ l + D₂ / R ^ l)) 0 := by
  simp only [perturbedPressure_apply]
  have hr : HasDerivAt (fun δ : ℝ ↦ R + δ * e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const e).const_add R
  have hr0 : R + (0 : ℝ) * e = R := by ring
  have hlog : HasDerivAt (fun δ : ℝ ↦ C₁ + C₂ * Real.log (R + δ * e)) (C₂ * (e / R)) 0 := by
    have h := ((hr.log (by rwa [hr0])).const_mul C₂).const_add C₁
    refine h.congr_deriv ?_; rw [hr0]
  have hdiff : DifferentiableAt ℝ (fun δ : ℝ ↦ D₁ * (R + δ * e) ^ l + D₂ / (R + δ * e) ^ l) 0 :=
    ((hr.pow l).const_mul D₁).differentiableAt.add
      ((differentiableAt_const D₂).div (hr.pow l).differentiableAt
        (by rw [hr0]; exact pow_ne_zero l hR))
  have hmul := ((hasDerivAt_id (0 : ℝ)).mul_const e).mul hdiff.hasDerivAt
  refine (hlog.add hmul).congr_deriv ?_
  simp only [id_eq, zero_mul, add_zero]; ring

/-- First-order outer boundary expansion (`HasDerivAt` at `δ = 0`) of `∂_r p(R + δ e, δ)`. -/
theorem hasDerivAt_perturbedPressureDerivR_outer (C₂ D₁ D₂ : ℝ) (l : ℕ) (e : ℝ)
    {R : ℝ} (hR : R ≠ 0) :
    HasDerivAt (fun δ : ℝ ↦ perturbedPressureDerivR C₂ D₁ D₂ l e δ (R + δ * e))
      (e * (-C₂ / R ^ 2 + (l : ℝ) * (D₁ * R ^ (l - 1) - D₂ / R ^ (l + 1)))) 0 := by
  simp only [perturbedPressureDerivR_apply]
  have hr : HasDerivAt (fun δ : ℝ ↦ R + δ * e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const e).const_add R
  have hr0 : R + (0 : ℝ) * e = R := by ring
  have h0 : HasDerivAt (fun δ : ℝ ↦ C₂ / (R + δ * e)) (-C₂ * e / R ^ 2) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) C₂).div hr (by rwa [hr0])
    refine h.congr_deriv ?_; rw [hr0]; ring
  have hdiff : DifferentiableAt ℝ
      (fun δ : ℝ ↦ D₁ * (R + δ * e) ^ (l - 1) - D₂ / (R + δ * e) ^ (l + 1)) 0 :=
    ((hr.pow (l - 1)).const_mul D₁).differentiableAt.sub
      ((differentiableAt_const D₂).div (hr.pow (l + 1)).differentiableAt
        (by rw [hr0]; exact pow_ne_zero (l + 1) hR))
  have hmul := (((hasDerivAt_id (0 : ℝ)).mul_const e).mul_const (l : ℝ)).mul hdiff.hasDerivAt
  refine (h0.add hmul).congr_deriv ?_
  simp only [id_eq, zero_mul, add_zero]; ring

/-! ### Exact Pressure Coefficients `(C₁, C₂, D₁, D₂)` and Chemotaxis Repair -/

/-- Radial logarithmic pressure coefficient `C₂`. -/
def coeffC2 (P A σ_u R₀ R β : ℝ) : ℝ :=
  P * necroticRadialFlux σ_u R₀ R β * R₀ - (P * A / 2) * R₀ ^ 2

/-- Pointwise evaluation of `coeffC2`. -/
@[simp]
theorem coeffC2_apply (P A σ_u R₀ R β : ℝ) :
    coeffC2 P A σ_u R₀ R β =
      P * necroticRadialFlux σ_u R₀ R β * R₀ - (P * A / 2) * R₀ ^ 2 := by rfl

/-- Radial constant pressure coefficient `C₁`. -/
def coeffC1 (P A invG χ σ_u R₀ R β : ℝ) : ℝ :=
  P * (coeffA1 σ_u R₀ R β * (Real.besselI 0 R - R₀ * Real.log R * Real.besselI 1 R₀) +
        coeffA2 σ_u R₀ R β * (Real.besselK 0 R + R₀ * Real.log R * Real.besselK 1 R₀)) -
    χ * (coeffA1 σ_u R₀ R β * Real.besselI 0 R + coeffA2 σ_u R₀ R β * Real.besselK 0 R) +
    (P * A / 2) * (R₀ ^ 2 * Real.log R - R ^ 2 / 2) + invG / R

/-- Pointwise evaluation of `coeffC1`. -/
@[simp]
theorem coeffC1_apply (P A invG χ σ_u R₀ R β : ℝ) :
    coeffC1 P A invG χ σ_u R₀ R β =
      P * (coeffA1 σ_u R₀ R β * (Real.besselI 0 R - R₀ * Real.log R * Real.besselI 1 R₀) +
            coeffA2 σ_u R₀ R β * (Real.besselK 0 R + R₀ * Real.log R * Real.besselK 1 R₀)) -
        χ * (coeffA1 σ_u R₀ R β * Real.besselI 0 R + coeffA2 σ_u R₀ R β * Real.besselK 0 R) +
        (P * A / 2) * (R₀ ^ 2 * Real.log R - R ^ 2 / 2) + invG / R := by rfl

/-- Uniqueness of `(coeffC1, coeffC2)` for the radial pressure boundary-value system. -/
theorem pressure_radial_system_iff {P A invG χ σ_u R₀ R β c₁ c₂ : ℝ} (hR₀ : R₀ ≠ 0) :
    (c₁ + c₂ * Real.log R =
        invG / R - P * A * R ^ 2 / 4 +
          (P - χ) * (coeffA1 σ_u R₀ R β * Real.besselI 0 R +
            coeffA2 σ_u R₀ R β * Real.besselK 0 R) ∧
      c₂ / R₀ = P * necroticRadialFlux σ_u R₀ R β - P * A * R₀ / 2) ↔
      (c₁ = coeffC1 P A invG χ σ_u R₀ R β ∧ c₂ = coeffC2 P A σ_u R₀ R β) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hc₂ : c₂ = coeffC2 P A σ_u R₀ R β := by
      simp only [coeffC2_apply]
      field_simp [hR₀] at h2 ⊢; linarith
    refine ⟨?_, hc₂⟩
    rw [hc₂] at h1
    simp only [coeffC1_apply, coeffC2_apply, necroticRadialFlux_apply] at h1 ⊢
    linarith
  · rintro ⟨rfl, rfl⟩
    simp only [coeffC1_apply, coeffC2_apply, necroticRadialFlux_apply]
    exact ⟨by ring, by field_simp [hR₀]⟩

/-- Right-hand side forcing `RHS₁ = (P - χ) S₁ - C₂ / R + invG (l^2 - 1)/R^2 - P A R / 2`
for the first-order perturbed outer pressure boundary condition. -/
def pressureOuterRHS (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ) : ℝ :=
  P * (outerNutrientPert l σ_u R₀ R β - necroticRadialFlux σ_u R₀ R β * (R₀ / R)) -
    χ * outerNutrientPert l σ_u R₀ R β +
    (P * A * R₀ ^ 2 / (2 * R) - P * A * R / 2 + invG * ((l : ℝ) ^ 2 - 1) / R ^ 2)

/-- Pointwise evaluation of `pressureOuterRHS`. -/
@[simp]
theorem pressureOuterRHS_apply (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ) :
    pressureOuterRHS l P A invG χ σ_u R₀ R β =
      P * (outerNutrientPert l σ_u R₀ R β - necroticRadialFlux σ_u R₀ R β * (R₀ / R)) -
        χ * outerNutrientPert l σ_u R₀ R β +
        (P * A * R₀ ^ 2 / (2 * R) - P * A * R / 2 + invG * ((l : ℝ) ^ 2 - 1) / R ^ 2) := by rfl

/-- Exact first-order perturbed pressure coefficient `D₁` solving the linearized boundary-value
system without the spurious `-(R₀/R) F₀` term inside `χ_σ`. -/
def coeffD1 (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ) : ℝ :=
  (R ^ l * pressureOuterRHS l P A invG χ σ_u R₀ R β +
      P * (R₀ ^ (l + 1) / (l : ℝ)) * necroticPertFlux l σ_u R₀ R β) /
    (R ^ (2 * l) + R₀ ^ (2 * l))

/-- Pointwise evaluation of `coeffD1`. -/
@[simp]
theorem coeffD1_apply (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ) :
    coeffD1 l P A invG χ σ_u R₀ R β =
      (R ^ l * pressureOuterRHS l P A invG χ σ_u R₀ R β +
          P * (R₀ ^ (l + 1) / (l : ℝ)) * necroticPertFlux l σ_u R₀ R β) /
        (R ^ (2 * l) + R₀ ^ (2 * l)) := by rfl

/-- Exact first-order perturbed pressure coefficient `D₂`. -/
def coeffD2 (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ) : ℝ :=
  (R ^ l * R₀ ^ (2 * l) * pressureOuterRHS l P A invG χ σ_u R₀ R β -
      P * (R ^ (2 * l) * R₀ ^ (l + 1) / (l : ℝ)) * necroticPertFlux l σ_u R₀ R β) /
    (R ^ (2 * l) + R₀ ^ (2 * l))

/-- Pointwise evaluation of `coeffD2`. -/
@[simp]
theorem coeffD2_apply (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ) :
    coeffD2 l P A invG χ σ_u R₀ R β =
      (R ^ l * R₀ ^ (2 * l) * pressureOuterRHS l P A invG χ σ_u R₀ R β -
          P * (R ^ (2 * l) * R₀ ^ (l + 1) / (l : ℝ)) * necroticPertFlux l σ_u R₀ R β) /
        (R ^ (2 * l) + R₀ ^ (2 * l)) := by rfl

/-- Uniqueness of `(coeffD1, coeffD2)` for the first-order perturbed pressure linear system
when `1 ≤ l` and `0 < R₀`, `0 < R`. -/
theorem pressure_perturbed_system_iff {l : ℕ} (hl : 1 ≤ l)
    {P A invG χ σ_u R₀ R β d₁ d₂ : ℝ} (hR₀ : 0 < R₀) (hR : 0 < R) :
    (coeffC2 P A σ_u R₀ R β / R + d₁ * R ^ l + d₂ / R ^ l =
        invG * ((l : ℝ) ^ 2 - 1) / R ^ 2 - P * A * R / 2 +
          (P - χ) * outerNutrientPert l σ_u R₀ R β ∧
      (l : ℝ) * (d₁ * R₀ ^ (l - 1) - d₂ / R₀ ^ (l + 1)) =
        P * necroticPertFlux l σ_u R₀ R β) ↔
      (d₁ = coeffD1 l P A invG χ σ_u R₀ R β ∧ d₂ = coeffD2 l P A invG χ σ_u R₀ R β) := by
  have hlne : (l : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hden_pos : 0 < R ^ (2 * l) + R₀ ^ (2 * l) := by positivity
  have hden : R ^ (2 * l) + R₀ ^ (2 * l) ≠ 0 := hden_pos.ne'
  have hRl : R ^ l ≠ 0 := pow_ne_zero l hR.ne'
  have hR₀l : R₀ ^ (l + 1) ≠ 0 := pow_ne_zero (l + 1) hR₀.ne'
  have hpow2R : R ^ (2 * l) = R ^ l * R ^ l := by rw [two_mul, pow_add]
  have hpow2R₀ : R₀ ^ (2 * l) = R₀ ^ (l - 1) * R₀ ^ (l + 1) := by
    rw [← pow_add]; congr 1; omega
  have hrhs_eq :
      invG * ((l : ℝ) ^ 2 - 1) / R ^ 2 - P * A * R / 2 +
          (P - χ) * outerNutrientPert l σ_u R₀ R β - coeffC2 P A σ_u R₀ R β / R =
      pressureOuterRHS l P A invG χ σ_u R₀ R β := by
    simp only [pressureOuterRHS_apply, coeffC2_apply]; field_simp [hR.ne']; ring
  constructor
  · rintro ⟨h1, h2⟩
    have he1 : d₁ * R ^ (2 * l) + d₂ = R ^ l * pressureOuterRHS l P A invG χ σ_u R₀ R β := by
      rw [← hrhs_eq, hpow2R]; field_simp [hRl] at h1 ⊢; linarith
    have he2 : d₁ * R₀ ^ (2 * l) - d₂ =
        P * (R₀ ^ (l + 1) / (l : ℝ)) * necroticPertFlux l σ_u R₀ R β := by
      rw [hpow2R₀]; field_simp [hR₀l, hlne] at h2 ⊢; linarith
    constructor
    · rw [coeffD1_apply, eq_div_iff hden]; linarith
    · rw [coeffD2_apply, eq_div_iff hden]
      linear_combination R₀ ^ (2 * l) * he1 - R ^ (2 * l) * he2
  · rintro ⟨rfl, rfl⟩
    constructor
    · suffices h : coeffD1 l P A invG χ σ_u R₀ R β * R ^ l +
          coeffD2 l P A invG χ σ_u R₀ R β / R ^ l =
          pressureOuterRHS l P A invG χ σ_u R₀ R β by linarith
      simp only [coeffD1_apply, coeffD2_apply]
      field_simp [hden, hRl, hlne]; rw [hpow2R]; ring
    · simp only [coeffD1_apply, coeffD2_apply]
      field_simp [hden, hR₀l, hlne]; rw [hpow2R₀]; ring

/-- Literal manuscript formula for `D₁` containing the spurious `-(R₀/R) F₀` inside the `χ_σ`
term. -/
def paperCoeffD1 (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ) : ℝ :=
  coeffD1 l P A invG χ σ_u R₀ R β +
    (χ * R ^ l * (R₀ / R) * necroticRadialFlux σ_u R₀ R β) / (R ^ (2 * l) + R₀ ^ (2 * l))

/-- Pointwise evaluation of `paperCoeffD1`. -/
@[simp]
theorem paperCoeffD1_apply (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ) :
    paperCoeffD1 l P A invG χ σ_u R₀ R β =
      coeffD1 l P A invG χ σ_u R₀ R β +
        (χ * R ^ l * (R₀ / R) * necroticRadialFlux σ_u R₀ R β) /
          (R ^ (2 * l) + R₀ ^ (2 * l)) := by rfl

/-- Literal manuscript formula for `D₂` containing the spurious `-(R₀/R) F₀` inside the `χ_σ`
term. -/
def paperCoeffD2 (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ) : ℝ :=
  coeffD2 l P A invG χ σ_u R₀ R β +
    (χ * R ^ l * R₀ ^ (2 * l) * (R₀ / R) * necroticRadialFlux σ_u R₀ R β) /
      (R ^ (2 * l) + R₀ ^ (2 * l))

/-- Pointwise evaluation of `paperCoeffD2`. -/
@[simp]
theorem paperCoeffD2_apply (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ) :
    paperCoeffD2 l P A invG χ σ_u R₀ R β =
      coeffD2 l P A invG χ σ_u R₀ R β +
        (χ * R ^ l * R₀ ^ (2 * l) * (R₀ / R) * necroticRadialFlux σ_u R₀ R β) /
          (R ^ (2 * l) + R₀ ^ (2 * l)) := by rfl

/-- At `χ = 0`, the literal manuscript formulas `paperCoeffD1, paperCoeffD2` coincide identically
with the repaired `coeffD1, coeffD2`. -/
theorem paperCoeffD_eq_of_chi_zero (l : ℕ) (P A invG σ_u R₀ R β : ℝ) :
    paperCoeffD1 l P A invG 0 σ_u R₀ R β = coeffD1 l P A invG 0 σ_u R₀ R β ∧
      paperCoeffD2 l P A invG 0 σ_u R₀ R β = coeffD2 l P A invG 0 σ_u R₀ R β := by
  simp

/-- Positivity of the radial necrotic flux `F₀ = A₁ I₁(R₀) - A₂ K₁(R₀) > 0` when `σ_u = 0`,
`0 < R₀ < R`, and `0 < β`. -/
theorem necroticRadialFlux_pos_of_zero {R₀ R β : ℝ} (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 < β) :
    0 < necroticRadialFlux 0 R₀ R β := by
  have hd : 0 < denomA R₀ R β := denomA_pos hR₀ hR hβ.le
  have hK₀ : 0 < Real.besselK 0 R₀ := Real.besselK_pos 0 hR₀
  have hI₀ : 0 < Real.besselI 0 R₀ := Real.besselI_pos (ν := 0) (by norm_num) hR₀
  have hI₁ : 0 < Real.besselI 1 R₀ := Real.besselI_pos (ν := 1) (by norm_num) hR₀
  have hK₁ : 0 < Real.besselK 1 R₀ := Real.besselK_pos 1 hR₀
  have hA1 : 0 < coeffA1 0 R₀ R β := by
    simp only [coeffA1_apply, zero_mul, zero_add]; exact div_pos (mul_pos hβ hK₀) hd
  have hA2 : coeffA2 0 R₀ R β < 0 := by
    simp only [coeffA2_apply, zero_mul, zero_sub]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hβ hI₀)) hd
  simp only [necroticRadialFlux_apply]; nlinarith

/-- Counterexample witnessing that the literal manuscript formulas `paperCoeffD1, paperCoeffD2`
violate the first-order outer pressure boundary condition whenever `χ > 0`, `σ_u = 0`, `β > 0`,
and `0 < R₀ < R`. -/
theorem paper_coeffD_erratum_counterexample :
    ∃ (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ),
      2 ≤ l ∧ 0 < P ∧ 0 ≤ A ∧ 0 < invG ∧ 0 < χ ∧ 0 ≤ σ_u ∧ 0 < R₀ ∧ R₀ < R ∧ 0 < β ∧
      coeffC2 P A σ_u R₀ R β / R +
          paperCoeffD1 l P A invG χ σ_u R₀ R β * R ^ l +
          paperCoeffD2 l P A invG χ σ_u R₀ R β / R ^ l ≠
        invG * ((l : ℝ) ^ 2 - 1) / R ^ 2 - P * A * R / 2 +
          (P - χ) * outerNutrientPert l σ_u R₀ R β := by
  refine ⟨2, 1, 0, 1, 1, 0, 1, 2, 1,
    by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  have hF0 : 0 < necroticRadialFlux 0 1 2 1 :=
    necroticRadialFlux_pos_of_zero (by norm_num) (by norm_num) (by norm_num)
  have hexact := ((pressure_perturbed_system_iff (l := 2) (by decide)
    (P := 1) (A := 0) (invG := 1) (χ := 1) (σ_u := 0) (R₀ := 1) (R := 2) (β := 1)
    (by norm_num) (by norm_num)).mpr ⟨rfl, rfl⟩).1
  intro heq
  have hdiff :
      (coeffC2 1 0 0 1 2 1 / 2 + paperCoeffD1 2 1 0 1 1 0 1 2 1 * 2 ^ 2 +
          paperCoeffD2 2 1 0 1 1 0 1 2 1 / 2 ^ 2) -
        (coeffC2 1 0 0 1 2 1 / 2 + coeffD1 2 1 0 1 1 0 1 2 1 * 2 ^ 2 +
          coeffD2 2 1 0 1 1 0 1 2 1 / 2 ^ 2) =
      (1 / 2 : ℝ) * necroticRadialFlux 0 1 2 1 := by
    simp only [paperCoeffD1_apply, paperCoeffD2_apply]; ring
  linarith

/-! ### Exact Pressure Field, Boundary Traces, and Radial Basis Repair -/

/-- Exact repaired radial basis factor multiplying the `-χ_σ S₁` term in the first-order pressure:
`((R r)^l + (R₀ R)^l (R₀ / r)^l) / (R^(2 l) + R₀^(2 l))`. -/
def repairedChiRadialFactor (l : ℕ) (R₀ R r : ℝ) : ℝ :=
  ((R * r) ^ l + (R₀ * R) ^ l * (R₀ / r) ^ l) / (R ^ (2 * l) + R₀ ^ (2 * l))

/-- Definitional unfolding of `repairedChiRadialFactor`. -/
theorem repairedChiRadialFactor_def :
    repairedChiRadialFactor = fun (l : ℕ) R₀ R r ↦
      ((R * r) ^ l + (R₀ * R) ^ l * (R₀ / r) ^ l) / (R ^ (2 * l) + R₀ ^ (2 * l)) := by rfl

/-- Pointwise evaluation of `repairedChiRadialFactor`. -/
@[simp]
theorem repairedChiRadialFactor_apply (l : ℕ) (R₀ R r : ℝ) :
    repairedChiRadialFactor l R₀ R r =
      ((R * r) ^ l + (R₀ * R) ^ l * (R₀ / r) ^ l) / (R ^ (2 * l) + R₀ ^ (2 * l)) := by rfl

/-- Literal manuscript radial factor in the `-χ_σ` term of `p(r)` (`tumor.tex:1460`):
`((R₀ r)^l - R^(2 l) (R₀ / r)^l) / (R^(2 l) + R₀^(2 l))`. -/
def paperChiRadialFactor (l : ℕ) (R₀ R r : ℝ) : ℝ :=
  ((R₀ * r) ^ l - R ^ (2 * l) * (R₀ / r) ^ l) / (R ^ (2 * l) + R₀ ^ (2 * l))

/-- Definitional unfolding of `paperChiRadialFactor`. -/
theorem paperChiRadialFactor_def :
    paperChiRadialFactor = fun (l : ℕ) R₀ R r ↦
      ((R₀ * r) ^ l - R ^ (2 * l) * (R₀ / r) ^ l) / (R ^ (2 * l) + R₀ ^ (2 * l)) := by rfl

/-- Pointwise evaluation of `paperChiRadialFactor`. -/
@[simp]
theorem paperChiRadialFactor_apply (l : ℕ) (R₀ R r : ℝ) :
    paperChiRadialFactor l R₀ R r =
      ((R₀ * r) ^ l - R ^ (2 * l) * (R₀ / r) ^ l) / (R ^ (2 * l) + R₀ ^ (2 * l)) := by rfl

/-- The repaired radial factor equals `1` on the outer boundary `r = R`. -/
theorem repairedChiRadialFactor_outer_eq_one (l : ℕ) {R₀ R : ℝ} (hR₀ : 0 < R₀) (hR : 0 < R) :
    repairedChiRadialFactor l R₀ R R = 1 := by
  have hden : R ^ (2 * l) + R₀ ^ (2 * l) ≠ 0 := by positivity
  simp only [repairedChiRadialFactor_apply, mul_pow, div_pow]
  field_simp [hden, pow_ne_zero l hR.ne']
  rw [two_mul, pow_add, pow_add]; ring

/-- The repaired radial factor has vanishing radial derivative on the necrotic core `r = R₀`. -/
theorem hasDerivAt_repairedChiRadialFactor_necrotic_zero {l : ℕ} (hl : 1 ≤ l)
    {R₀ R : ℝ} (hR₀ : 0 < R₀) (hR : 0 < R) :
    HasDerivAt (repairedChiRadialFactor l R₀ R) 0 R₀ := by
  have h1 : HasDerivAt (fun r : ℝ ↦ (R * r) ^ l) ((l : ℝ) * R ^ l * R₀ ^ (l - 1)) R₀ := by
    refine (((hasDerivAt_id R₀).const_mul R).pow l).congr_deriv ?_
    simp only [id_eq, mul_pow]
    have hpowR : R * R ^ (l - 1) = R ^ l := by rw [← pow_succ']; congr 1; omega
    linear_combination (l : ℝ) * R₀ ^ (l - 1) * hpowR
  have h2 : HasDerivAt (fun r : ℝ ↦ (R₀ * R) ^ l * (R₀ / r) ^ l)
      (-((l : ℝ) * R ^ l * R₀ ^ (l - 1))) R₀ := by
    have hd : HasDerivAt (fun r : ℝ ↦ R₀ / r) (-R₀ / R₀ ^ 2) R₀ := by
      refine ((hasDerivAt_const R₀ R₀).div (hasDerivAt_id R₀) hR₀.ne').congr_deriv ?_
      simp only [id_eq]; ring
    refine ((hd.pow l).const_mul ((R₀ * R) ^ l)).congr_deriv ?_
    rw [div_self hR₀.ne', one_pow, mul_pow]
    cases l with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      field_simp [hR₀.ne']; ring
  rw [repairedChiRadialFactor_def]
  exact ((h1.add h2).div_const (R ^ (2 * l) + R₀ ^ (2 * l))).congr_deriv (by simp)

/-- Counterexample (`tumor.tex:719, 1460`): the literal radial factor `paperChiRadialFactor`
vanishes on the outer boundary `r = R` (instead of equalling `1`) and has strictly positive radial
derivative `l / R₀ ≠ 0` on the necrotic core `r = R₀` (instead of `0`). -/
theorem paper_chiRadialFactor_erratum_counterexample {l : ℕ} (hl : 1 ≤ l)
    {R₀ R : ℝ} (hR₀ : 0 < R₀) (hR : 0 < R) :
    paperChiRadialFactor l R₀ R R = 0 ∧
      HasDerivAt (paperChiRadialFactor l R₀ R) ((l : ℝ) / R₀) R₀ ∧
      (l : ℝ) / R₀ ≠ 0 := by
  have hden : R ^ (2 * l) + R₀ ^ (2 * l) ≠ 0 := by positivity
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hl)
  refine ⟨?_, ?_, (div_pos hlpos hR₀).ne'⟩
  · simp only [paperChiRadialFactor_apply, mul_pow, div_pow]
    rw [div_eq_zero_iff]; left
    field_simp [pow_ne_zero l hR.ne']; rw [two_mul, pow_add]; ring
  · have h1 : HasDerivAt (fun r : ℝ ↦ (R₀ * r) ^ l) ((l : ℝ) * R₀ ^ (2 * l - 1)) R₀ := by
      refine (((hasDerivAt_id R₀).const_mul R₀).pow l).congr_deriv ?_
      simp only [id_eq, mul_pow]
      have hpow : R₀ ^ (l - 1) * R₀ ^ (l - 1) * R₀ = R₀ ^ (2 * l - 1) := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      linear_combination (l : ℝ) * hpow
    have h2 : HasDerivAt (fun r : ℝ ↦ R ^ (2 * l) * (R₀ / r) ^ l)
        (-((l : ℝ) * R ^ (2 * l) / R₀)) R₀ := by
      have hd : HasDerivAt (fun r : ℝ ↦ R₀ / r) (-R₀ / R₀ ^ 2) R₀ := by
        refine ((hasDerivAt_const R₀ R₀).div (hasDerivAt_id R₀) hR₀.ne').congr_deriv ?_
        simp only [id_eq]; ring
      refine ((hd.pow l).const_mul (R ^ (2 * l))).congr_deriv ?_
      rw [div_self hR₀.ne', one_pow]; field_simp [hR₀.ne']
    rw [paperChiRadialFactor_def]
    refine ((h1.sub h2).div_const (R ^ (2 * l) + R₀ ^ (2 * l))).congr_deriv ?_
    have hpow : R₀ ^ (2 * l - 1) * R₀ = R₀ ^ (2 * l) := by rw [← pow_succ]; congr 1; omega
    field_simp [hden, hR₀.ne']
    have h1' : (l : ℝ) * R₀ ^ (2 * l - 1) * R₀ = (l : ℝ) * R₀ ^ (2 * l) := by rw [mul_assoc, hpow]
    linarith

/-- Exact repaired modified pressure field `p(r)` obtained by substituting `(coeffC1, coeffC2,
coeffD1, coeffD2)` into `perturbedPressure`. -/
theorem perturbedPressure_exact_eq {l : ℕ} (hl : 1 ≤ l)
    (P A invG χ σ_u e δ : ℝ) {R₀ R r β : ℝ} (hR₀ : 0 < R₀) (hR : 0 < R) (hr : 0 < r) :
    perturbedPressure (coeffC1 P A invG χ σ_u R₀ R β) (coeffC2 P A σ_u R₀ R β)
        (coeffD1 l P A invG χ σ_u R₀ R β) (coeffD2 l P A invG χ σ_u R₀ R β) l e δ r =
      P * (coeffA1 σ_u R₀ R β * (Real.besselI 0 R + Real.besselI 1 R₀ * R₀ * Real.log (r / R)) +
            coeffA2 σ_u R₀ R β * (Real.besselK 0 R - Real.besselK 1 R₀ * R₀ * Real.log (r / R))) -
        χ * (coeffA1 σ_u R₀ R β * Real.besselI 0 R + coeffA2 σ_u R₀ R β * Real.besselK 0 R) -
        (P * A / 2) * (R₀ ^ 2 * Real.log (r / R) + R ^ 2 / 2) + invG / R +
      δ * e * (pressureOuterRHS l P A invG χ σ_u R₀ R β * repairedChiRadialFactor l R₀ R r +
        P * (R₀ / (l : ℝ)) * necroticPertFlux l σ_u R₀ R β * paperChiRadialFactor l R₀ R r) := by
  have hlne : (l : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hden : R ^ (2 * l) + R₀ ^ (2 * l) ≠ 0 := by positivity
  simp only [perturbedPressure_apply, coeffC1_apply, coeffC2_apply, coeffD1_apply, coeffD2_apply,
    necroticRadialFlux_apply, repairedChiRadialFactor_apply, paperChiRadialFactor_apply,
    Real.log_div hr.ne' hR.ne', mul_pow, div_pow, pow_succ]
  field_simp [hden, hlne, pow_ne_zero l hr.ne', hR.ne']
  ring

/-- Exact repaired necrotic-boundary pressure `p|_{Γ₀}` at `r = R₀`. -/
theorem necroticPressure_exact_eq {l : ℕ} (hl : 1 ≤ l)
    (P A invG χ σ_u e δ : ℝ) {R₀ R β : ℝ} (hR₀ : 0 < R₀) (hR : 0 < R) :
    perturbedPressure (coeffC1 P A invG χ σ_u R₀ R β) (coeffC2 P A σ_u R₀ R β)
        (coeffD1 l P A invG χ σ_u R₀ R β) (coeffD2 l P A invG χ σ_u R₀ R β) l e δ R₀ =
      P * (coeffA1 σ_u R₀ R β * (Real.besselI 0 R + Real.besselI 1 R₀ * R₀ * Real.log (R₀ / R)) +
            coeffA2 σ_u R₀ R β * (Real.besselK 0 R - Real.besselK 1 R₀ * R₀ * Real.log (R₀ / R))) -
        χ * (coeffA1 σ_u R₀ R β * Real.besselI 0 R + coeffA2 σ_u R₀ R β * Real.besselK 0 R) -
        (P * A / 2) * (R₀ ^ 2 * Real.log (R₀ / R) + R ^ 2 / 2) + invG / R +
      δ * e * (pressureOuterRHS l P A invG χ σ_u R₀ R β *
          (2 * (R * R₀) ^ l / (R ^ (2 * l) + R₀ ^ (2 * l))) +
        P * (R₀ / (l : ℝ)) * necroticPertFlux l σ_u R₀ R β *
          ((R₀ ^ (2 * l) - R ^ (2 * l)) / (R ^ (2 * l) + R₀ ^ (2 * l)))) := by
  rw [perturbedPressure_exact_eq hl P A invG χ σ_u e δ hR₀ hR hR₀]
  have h1 : repairedChiRadialFactor l R₀ R R₀ =
      2 * (R * R₀) ^ l / (R ^ (2 * l) + R₀ ^ (2 * l)) := by
    simp only [repairedChiRadialFactor_apply, div_self hR₀.ne', one_pow, mul_one, mul_comm R₀ R]
    ring
  have h2 : paperChiRadialFactor l R₀ R R₀ =
      (R₀ ^ (2 * l) - R ^ (2 * l)) / (R ^ (2 * l) + R₀ ^ (2 * l)) := by
    simp only [paperChiRadialFactor_apply, div_self hR₀.ne', one_pow, mul_one, mul_pow,
      two_mul, pow_add]
  rw [h1, h2]

/-- Exact repaired first-order outer pressure flux coefficient
`∂_δ (∂_r p(R + δ e, δ))|_{δ = 0} / e`. -/
def outerPressureFluxPert (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ) : ℝ :=
  -P * necroticRadialFlux σ_u R₀ R β * (R₀ / R ^ 2) +
    (P * A / 2) * (R₀ / R) ^ 2 +
    pressureOuterRHS l P A invG χ σ_u R₀ R β * modeRatio l R₀ R * ((l : ℝ) / R) +
    2 * P * necroticPertFlux l σ_u R₀ R β * (R ^ l * R₀ ^ l / (R ^ (2 * l) + R₀ ^ (2 * l))) *
      (R₀ / R)

/-- Pointwise evaluation of `outerPressureFluxPert`. -/
@[simp]
theorem outerPressureFluxPert_apply (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ) :
    outerPressureFluxPert l P A invG χ σ_u R₀ R β =
      -P * necroticRadialFlux σ_u R₀ R β * (R₀ / R ^ 2) +
        (P * A / 2) * (R₀ / R) ^ 2 +
        pressureOuterRHS l P A invG χ σ_u R₀ R β * modeRatio l R₀ R * ((l : ℝ) / R) +
        2 * P * necroticPertFlux l σ_u R₀ R β * (R ^ l * R₀ ^ l / (R ^ (2 * l) + R₀ ^ (2 * l))) *
          (R₀ / R) := by rfl

/-- The exact repaired `(C₂, D₁, D₂)` outer pressure flux linearization gives
`outerPressureFluxPert` at `O(δ)`. -/
theorem outerPressureFlux_exact_eq {l : ℕ} (hl : 1 ≤ l)
    (P A invG χ σ_u R₀ R β : ℝ) (hR₀ : 0 < R₀) (hR : 0 < R) :
    -coeffC2 P A σ_u R₀ R β / R ^ 2 +
        (l : ℝ) * (coeffD1 l P A invG χ σ_u R₀ R β * R ^ (l - 1) -
          coeffD2 l P A invG χ σ_u R₀ R β / R ^ (l + 1)) =
      outerPressureFluxPert l P A invG χ σ_u R₀ R β := by
  have hlne : (l : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hden : R ^ (2 * l) + R₀ ^ (2 * l) ≠ 0 := by positivity
  simp only [outerPressureFluxPert_apply, coeffC2_apply, coeffD1_apply, coeffD2_apply,
    modeRatio_apply]
  cases l with
  | zero => omega
  | succ k =>
    have hpow2 : R ^ (2 * (k + 1)) = R ^ (k + 1) * R ^ (k + 1) := by rw [two_mul, pow_add]
    simp only [Nat.add_sub_cancel]
    field_simp [hden, hlne, hR.ne']
    rw [hpow2, pow_succ R (k + 1), pow_succ R₀ (k + 1), pow_succ R k]
    ring

/-! ### Evolution Equations `dR/dt`, `δ⁻¹ dδ/dt`, `(δ/R)⁻¹ d(δ/R)/dt`, Sign Repair, and `𝒜_c` -/

/-- Unperturbed tumor radius evolution rate `dR/dt`. -/
def radiusGrowthRate (P A σ_u R₀ R β : ℝ) : ℝ :=
  P * (coeffA1 σ_u R₀ R β * Real.besselI 1 R - coeffA2 σ_u R₀ R β * Real.besselK 1 R -
        (R₀ / R) * necroticRadialFlux σ_u R₀ R β) -
    (P * A / 2) * ((R ^ 2 - R₀ ^ 2) / R)

/-- Pointwise evaluation of `radiusGrowthRate`. -/
@[simp]
theorem radiusGrowthRate_apply (P A σ_u R₀ R β : ℝ) :
    radiusGrowthRate P A σ_u R₀ R β =
      P * (coeffA1 σ_u R₀ R β * Real.besselI 1 R - coeffA2 σ_u R₀ R β * Real.besselK 1 R -
            (R₀ / R) * necroticRadialFlux σ_u R₀ R β) -
        (P * A / 2) * ((R ^ 2 - R₀ ^ 2) / R) := by rfl

/-- Relative radius growth rate `R⁻¹ dR/dt`. -/
def relRadiusGrowthRate (P A σ_u R₀ R β : ℝ) : ℝ :=
  radiusGrowthRate P A σ_u R₀ R β / R

/-- Pointwise evaluation of `relRadiusGrowthRate`. -/
@[simp]
theorem relRadiusGrowthRate_apply (P A σ_u R₀ R β : ℝ) :
    relRadiusGrowthRate P A σ_u R₀ R β = radiusGrowthRate P A σ_u R₀ R β / R := by rfl

/-- Derivation of `dR/dt` from the zeroth-order normal velocity
`-(∂p/∂n)|_{Γ,0} - P (A R / 2 - β (1 - σ|_{Γ,0}))`, simplified via the Robin BC. -/
theorem radiusGrowthRate_from_velocity (P A σ_u : ℝ) {R₀ R β : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) :
    -(coeffC2 P A σ_u R₀ R β / R) -
        P * (A * R / 2 - β * (1 - (coeffA1 σ_u R₀ R β * Real.besselI 0 R +
          coeffA2 σ_u R₀ R β * Real.besselK 0 R))) =
      radiusGrowthRate P A σ_u R₀ R β := by
  have hRne : R ≠ 0 := (lt_trans hR₀ hR).ne'
  have hrob := coeffA_satisfies_robin (σ_u := σ_u) hR₀ hR hβ
  have hrob' : β * (1 - (coeffA1 σ_u R₀ R β * Real.besselI 0 R +
      coeffA2 σ_u R₀ R β * Real.besselK 0 R)) =
      coeffA1 σ_u R₀ R β * Real.besselI 1 R - coeffA2 σ_u R₀ R β * Real.besselK 1 R := by
    linarith
  simp only [radiusGrowthRate_apply, coeffC2_apply]
  rw [hrob']; field_simp [hRne]; ring

/-- Repaired first-order perturbation growth rate `δ⁻¹ dδ/dt` derived directly from
`V = -(∂p/∂n)|_Γ - P (A (n · x)/2 - β (1 - σ|_Γ))`. -/
def pertGrowthRate (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ) : ℝ :=
  -outerPressureFluxPert l P A invG χ σ_u R₀ R β -
    P * (A / 2 + β * outerNutrientPert l σ_u R₀ R β)

/-- Pointwise evaluation of `pertGrowthRate`. -/
@[simp]
theorem pertGrowthRate_apply (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ) :
    pertGrowthRate l P A invG χ σ_u R₀ R β =
      -outerPressureFluxPert l P A invG χ σ_u R₀ R β -
        P * (A / 2 + β * outerNutrientPert l σ_u R₀ R β) := by rfl

/-- Expanded form of `pertGrowthRate` (repaired Eq. (96), `tumor.tex:1527–1533`, with `+χ_σ S₁`). -/
theorem pertGrowthRate_eq_expanded (l : ℕ) (P A invG χ σ_u : ℝ) {R₀ R β : ℝ} (hR : R ≠ 0) :
    pertGrowthRate l P A invG χ σ_u R₀ R β =
      (P * A / 2) * ((R ^ 2 - R₀ ^ 2) / R ^ 2 * modeRatio l R₀ R * (l : ℝ) -
          (R ^ 2 + R₀ ^ 2) / R ^ 2) -
        invG * ((l : ℝ) * ((l : ℝ) ^ 2 - 1) / R ^ 3) * modeRatio l R₀ R -
        P * β * outerNutrientPert l σ_u R₀ R β +
        P * (necroticRadialFlux σ_u R₀ R β * (R₀ / R ^ 2) -
          (outerNutrientPert l σ_u R₀ R β - necroticRadialFlux σ_u R₀ R β * (R₀ / R)) *
            modeRatio l R₀ R * ((l : ℝ) / R) -
          2 * necroticPertFlux l σ_u R₀ R β *
            (R ^ l * R₀ ^ l / (R ^ (2 * l) + R₀ ^ (2 * l))) * (R₀ / R)) +
        χ * outerNutrientPert l σ_u R₀ R β * modeRatio l R₀ R * ((l : ℝ) / R) := by
  simp only [pertGrowthRate_apply, outerPressureFluxPert_apply, pressureOuterRHS_apply]
  field_simp [hR]; ring

/-- Literal manuscript formula for `δ⁻¹ dδ/dt` (`tumor.tex:1493–1497, 1527–1532`), which carries
the unflipped `-χ_σ` sign when negating `-(∂p/∂n)|_Γ` (and also includes the `-(R₀/R) F₀` term). -/
def paperPertGrowthRate (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ) : ℝ :=
  pertGrowthRate l P A invG 0 σ_u R₀ R β -
    χ * (outerNutrientPert l σ_u R₀ R β - necroticRadialFlux σ_u R₀ R β * (R₀ / R)) *
      modeRatio l R₀ R * ((l : ℝ) / R)

/-- Pointwise evaluation of `paperPertGrowthRate`. -/
@[simp]
theorem paperPertGrowthRate_apply (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ) :
    paperPertGrowthRate l P A invG χ σ_u R₀ R β =
      pertGrowthRate l P A invG 0 σ_u R₀ R β -
        χ * (outerNutrientPert l σ_u R₀ R β - necroticRadialFlux σ_u R₀ R β * (R₀ / R)) *
          modeRatio l R₀ R * ((l : ℝ) / R) := by rfl

/-- Repaired shape-factor growth rate `(δ/R)⁻¹ d(δ/R)/dt = δ⁻¹ dδ/dt - R⁻¹ dR/dt`. -/
def shapeGrowthRate (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ) : ℝ :=
  pertGrowthRate l P A invG χ σ_u R₀ R β - relRadiusGrowthRate P A σ_u R₀ R β

/-- Pointwise evaluation of `shapeGrowthRate`. -/
@[simp]
theorem shapeGrowthRate_apply (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ) :
    shapeGrowthRate l P A invG χ σ_u R₀ R β =
      pertGrowthRate l P A invG χ σ_u R₀ R β - relRadiusGrowthRate P A σ_u R₀ R β := by rfl

/-- Expanded form of the repaired shape-factor growth rate (matching Eq. (50), `tumor.tex:767–779`,
and Eq. (97), `tumor.tex:1538–1551`, with the repaired chemotaxis term `+χ_σ S₁`). -/
theorem shapeGrowthRate_eq_expanded (l : ℕ) (P A invG χ σ_u : ℝ) {R₀ R β : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) :
    shapeGrowthRate l P A invG χ σ_u R₀ R β =
      P * A * ((1 - (R₀ / R) ^ 2) * modeRatio l R₀ R * ((l : ℝ) / 2) - (R₀ / R) ^ 2) -
        invG * ((l : ℝ) * ((l : ℝ) ^ 2 - 1) / R ^ 3) * modeRatio l R₀ R -
        P * β * (1 / R +
          coeffA1 σ_u R₀ R β * (Real.besselI 1 R - Real.besselI 0 R / R) -
          coeffA2 σ_u R₀ R β * (Real.besselK 1 R + Real.besselK 0 R / R) +
          coeffB1 l σ_u R₀ R β * Real.besselI (l : ℝ) R +
          coeffB2 l σ_u R₀ R β * Real.besselK (l : ℝ) R) +
        χ * outerNutrientPert l σ_u R₀ R β * modeRatio l R₀ R * ((l : ℝ) / R) +
        P * (necroticRadialFlux σ_u R₀ R β * (R₀ / R ^ 2) * (2 + (l : ℝ) * modeRatio l R₀ R) -
          2 * necroticPertFlux l σ_u R₀ R β *
            (R ^ l * R₀ ^ l / (R ^ (2 * l) + R₀ ^ (2 * l))) * (R₀ / R)) -
        P * (outerNutrientPert l σ_u R₀ R β * modeRatio l R₀ R * ((l : ℝ) / R)) := by
  have hRne : R ≠ 0 := (lt_trans hR₀ hR).ne'
  have hrob := coeffA_satisfies_robin (σ_u := σ_u) hR₀ hR hβ
  rw [shapeGrowthRate_apply, pertGrowthRate_eq_expanded l P A invG χ σ_u hRne]
  simp only [relRadiusGrowthRate_apply, radiusGrowthRate_apply, outerNutrientPert_apply]
  have h1 : (R ^ 2 - R₀ ^ 2) / R ^ 2 = 1 - (R₀ / R) ^ 2 := by field_simp [hRne]
  have h2 : (R ^ 2 + R₀ ^ 2) / R ^ 2 = 1 + (R₀ / R) ^ 2 := by field_simp [hRne]
  have h3 : (R ^ 2 - R₀ ^ 2) / R / R = 1 - (R₀ / R) ^ 2 := by field_simp [hRne]
  have h4 :
      -(P * (coeffA1 σ_u R₀ R β * Real.besselI 1 R - coeffA2 σ_u R₀ R β * Real.besselK 1 R) / R) =
        -(P * β * (1 / R - coeffA1 σ_u R₀ R β * (Real.besselI 0 R / R) -
          coeffA2 σ_u R₀ R β * (Real.besselK 0 R / R))) := by
    rw [hrob]; ring
  have h5 : R₀ / R * necroticRadialFlux σ_u R₀ R β / R =
      necroticRadialFlux σ_u R₀ R β * (R₀ / R ^ 2) := by ring
  rw [h1, h2]
  linear_combination h4 + (P * A / 2) * h3 + P * h5

/-- Literal manuscript shape-factor growth rate (`tumor.tex:768–778, 1542–1550`), which flips the
chemotaxis term back to `+χ_σ` (creating an internal inconsistency with `paperPertGrowthRate`). -/
def paperShapeGrowthRate (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ) : ℝ :=
  shapeGrowthRate l P A invG 0 σ_u R₀ R β +
    χ * (outerNutrientPert l σ_u R₀ R β - necroticRadialFlux σ_u R₀ R β * (R₀ / R)) *
      modeRatio l R₀ R * ((l : ℝ) / R)

/-- Pointwise evaluation of `paperShapeGrowthRate`. -/
@[simp]
theorem paperShapeGrowthRate_apply (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ) :
    paperShapeGrowthRate l P A invG χ σ_u R₀ R β =
      shapeGrowthRate l P A invG 0 σ_u R₀ R β +
        χ * (outerNutrientPert l σ_u R₀ R β - necroticRadialFlux σ_u R₀ R β * (R₀ / R)) *
          modeRatio l R₀ R * ((l : ℝ) / R) := by rfl

/-- At `χ = 0`, `paperShapeGrowthRate` coincides identically with the repaired `shapeGrowthRate`. -/
theorem paperShapeGrowthRate_eq_of_chi_zero (l : ℕ) (P A invG σ_u R₀ R β : ℝ) :
    paperShapeGrowthRate l P A invG 0 σ_u R₀ R β =
      shapeGrowthRate l P A invG 0 σ_u R₀ R β := by
  simp

/-- Counterexample (`tumor.tex:1497, 1532, 1545`): `paperPertGrowthRate - relRadiusGrowthRate`
differs from `paperShapeGrowthRate` because `paperPertGrowthRate` retains `-χ_σ` instead of
`+χ_σ` when negating `-(∂p/∂n)|_Γ`. Taking `R₀ = 1, R = 2, l = 2, σ_u = 0` and sufficiently
large `β > 0`, `S₁(β) → 0` while
`F₀(β) → (K₀(1) I₁(1) + I₀(1) K₁(1)) / (K₀(1) I₀(2) - I₀(1) K₀(2)) > 0`. -/
theorem paper_pertGrowthRate_sign_erratum_counterexample :
    ∃ (l : ℕ) (P A invG χ σ_u R₀ R β : ℝ),
      2 ≤ l ∧ 0 < P ∧ 0 ≤ A ∧ 0 < invG ∧ 0 < χ ∧ 0 < R₀ ∧ R₀ < R ∧ 0 < β ∧
      paperPertGrowthRate l P A invG χ σ_u R₀ R β - relRadiusGrowthRate P A σ_u R₀ R β ≠
        paperShapeGrowthRate l P A invG χ σ_u R₀ R β := by
  have hR₀ : (0 : ℝ) < 1 := by norm_num
  have hR : (1 : ℝ) < 2 := by norm_num
  have hq : 0 < modeRatio 2 1 2 := by simp only [modeRatio_apply]; norm_num
  have hc0 := besselK_mul_besselI_sub_pos (ν := 0) le_rfl hR₀ hR
  have hc2 := besselK_mul_besselI_sub_pos (ν := 2) (by norm_num) hR₀ hR
  have hlimS1 : Tendsto (fun β ↦ outerNutrientPert 2 0 1 2 β) atTop (𝓝 0) := by
    have hB1 := (tendsto_coeffB1_atTop (l := 2) 0 hR₀ hR).mul_const
      (Real.besselI (2 : ℕ) 2)
    have hB2 := (tendsto_coeffB2_atTop (l := 2) 0 hR₀ hR).mul_const
      (Real.besselK (2 : ℕ) 2)
    have h := (((tendsto_coeffA1_atTop 0 hR₀ hR).mul_const (Real.besselI 1 2)).sub
      ((tendsto_coeffA2_atTop 0 hR₀ hR).mul_const (Real.besselK 1 2))).add (hB1.add hB2)
    have h0 :
        (Real.besselK 0 1 - 0 * Real.besselK 0 2) /
            (Real.besselK 0 1 * Real.besselI 0 2 - Real.besselI 0 1 * Real.besselK 0 2) *
            Real.besselI 1 2 -
          (0 * Real.besselI 0 2 - Real.besselI 0 1) /
            (Real.besselK 0 1 * Real.besselI 0 2 - Real.besselI 0 1 * Real.besselK 0 2) *
            Real.besselK 1 2 +
          (-(2 * Real.besselK (2 : ℕ) 1 *
              (Real.besselI 1 2 * Real.besselK 0 1 + Real.besselI 0 1 * Real.besselK 1 2) -
            0 * Real.besselK (2 : ℕ) 1) /
            (2 * (Real.besselI 0 1 * Real.besselK 0 2 - Real.besselI 0 2 * Real.besselK 0 1) *
              (Real.besselI (2 : ℕ) 1 * Real.besselK (2 : ℕ) 2 -
                Real.besselI (2 : ℕ) 2 * Real.besselK (2 : ℕ) 1)) * Real.besselI (2 : ℕ) 2 +
          -(0 * Real.besselI (2 : ℕ) 1 - 2 * Real.besselI (2 : ℕ) 1 *
              (Real.besselI 1 2 * Real.besselK 0 1 + Real.besselI 0 1 * Real.besselK 1 2)) /
            (2 * (Real.besselI 0 1 * Real.besselK 0 2 - Real.besselI 0 2 * Real.besselK 0 1) *
              (Real.besselI (2 : ℕ) 1 * Real.besselK (2 : ℕ) 2 -
                Real.besselI (2 : ℕ) 2 * Real.besselK (2 : ℕ) 1)) *
            Real.besselK (2 : ℕ) 2) = 0 := by
      set d0 := Real.besselK 0 1 * Real.besselI 0 2 - Real.besselI 0 1 * Real.besselK 0 2
      set d2 := Real.besselK (2 : ℕ) 1 * Real.besselI (2 : ℕ) 2 -
        Real.besselI (2 : ℕ) 1 * Real.besselK (2 : ℕ) 2
      have hd0 : d0 ≠ 0 := hc0.ne'
      have hd2 : d2 ≠ 0 := by simpa [d2] using hc2.ne'
      have hneg0 :
          Real.besselI 0 1 * Real.besselK 0 2 - Real.besselI 0 2 * Real.besselK 0 1 = -d0 := by
        simp only [d0]; ring
      have hneg2 : Real.besselI (2 : ℕ) 1 * Real.besselK (2 : ℕ) 2 -
          Real.besselI (2 : ℕ) 2 * Real.besselK (2 : ℕ) 1 = -d2 := by
        simp only [d2]; ring
      rw [hneg0, hneg2]
      field_simp [hd0, hd2]; simp only [d2]; ring
    rw [h0] at h
    exact h.congr fun β ↦ by simp only [outerNutrientPert_apply]; ring
  set L : ℝ := (Real.besselK 0 1 * Real.besselI 1 1 + Real.besselI 0 1 * Real.besselK 1 1) /
    (Real.besselK 0 1 * Real.besselI 0 2 - Real.besselI 0 1 * Real.besselK 0 2)
  have hLpos : 0 < L := div_pos
    (add_pos (mul_pos (Real.besselK_pos 0 hR₀) (Real.besselI_pos (ν := 1) (by norm_num) hR₀))
      (mul_pos (Real.besselI_pos (ν := 0) (by norm_num) hR₀) (Real.besselK_pos 1 hR₀))) hc0
  have hlimF0 : Tendsto (fun β ↦ necroticRadialFlux 0 1 2 β) atTop (𝓝 L) := by
    have h := ((tendsto_coeffA1_atTop 0 hR₀ hR).mul_const (Real.besselI 1 1)).sub
      ((tendsto_coeffA2_atTop 0 hR₀ hR).mul_const (Real.besselK 1 1))
    have hL :
        (Real.besselK 0 1 - 0 * Real.besselK 0 2) /
            (Real.besselK 0 1 * Real.besselI 0 2 - Real.besselI 0 1 * Real.besselK 0 2) *
            Real.besselI 1 1 -
          (0 * Real.besselI 0 2 - Real.besselI 0 1) /
            (Real.besselK 0 1 * Real.besselI 0 2 - Real.besselI 0 1 * Real.besselK 0 2) *
            Real.besselK 1 1 = L := by
      simp only [L]; ring
    rw [hL] at h
    exact h.congr fun β ↦ (necroticRadialFlux_apply 0 1 2 β).symm
  have hlimSub : Tendsto
      (fun β ↦ outerNutrientPert 2 0 1 2 β - necroticRadialFlux 0 1 2 β * (1 / 2))
      atTop (𝓝 (-(L / 2))) := by
    convert hlimS1.sub (hlimF0.mul_const (1 / 2 : ℝ)) using 2; ring
  have hneg_lim : -(L / 2) < (0 : ℝ) := by linarith
  rcases ((eventually_gt_atTop (0 : ℝ)).and
      (hlimSub.eventually (Iio_mem_nhds hneg_lim))).exists with ⟨β₀, hβ₀, hneg⟩
  refine ⟨2, 1, 0, 1, 1, 0, 1, 2, β₀, by decide, by norm_num, by norm_num, by norm_num,
    by norm_num, hR₀, hR, hβ₀, ?_⟩
  intro heq
  have hdiff :
      (paperPertGrowthRate 2 1 0 1 1 0 1 2 β₀ - relRadiusGrowthRate 1 0 0 1 2 β₀) -
        paperShapeGrowthRate 2 1 0 1 1 0 1 2 β₀ =
      -2 * (outerNutrientPert 2 0 1 2 β₀ - necroticRadialFlux 0 1 2 β₀ * (1 / 2)) *
        modeRatio 2 1 2 := by
    simp only [paperPertGrowthRate_apply, paperShapeGrowthRate_apply, shapeGrowthRate_apply]
    ring
  nlinarith

/-- Apoptosis coefficient `c_A(l, R₀, R) = (1 - (R₀/R)^2) modeRatio(l, R₀, R) (l / 2) - (R₀/R)^2`
multiplying `P * A` in `shapeGrowthRate`. -/
def apoptosisCoeff (l : ℕ) (R₀ R : ℝ) : ℝ :=
  (1 - (R₀ / R) ^ 2) * modeRatio l R₀ R * ((l : ℝ) / 2) - (R₀ / R) ^ 2

/-- Pointwise evaluation of `apoptosisCoeff`. -/
@[simp]
theorem apoptosisCoeff_apply (l : ℕ) (R₀ R : ℝ) :
    apoptosisCoeff l R₀ R =
      (1 - (R₀ / R) ^ 2) * modeRatio l R₀ R * ((l : ℝ) / 2) - (R₀ / R) ^ 2 := by rfl

/-- Repaired critical apoptosis threshold `𝒜_c` satisfying `shapeGrowthRate = 0 ↔ 𝒜 = 𝒜_c`. -/
def criticalApoptosis (l : ℕ) (P invG χ σ_u R₀ R β : ℝ) : ℝ :=
  -(shapeGrowthRate l P 0 invG χ σ_u R₀ R β) / (P * apoptosisCoeff l R₀ R)

/-- Pointwise evaluation of `criticalApoptosis`. -/
@[simp]
theorem criticalApoptosis_apply (l : ℕ) (P invG χ σ_u R₀ R β : ℝ) :
    criticalApoptosis l P invG χ σ_u R₀ R β =
      -(shapeGrowthRate l P 0 invG χ σ_u R₀ R β) / (P * apoptosisCoeff l R₀ R) := by rfl

/-- Explicit repaired formula for `criticalApoptosis` (`tumor.tex:802–816` and
`tumor.tex:1557–1570`) with the repaired chemotaxis term `-(χ_σ / 𝒫) S₁`. -/
theorem criticalApoptosis_eq_expanded (l : ℕ) {P invG χ σ_u R₀ R β : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) (hP : P ≠ 0) (hcA : apoptosisCoeff l R₀ R ≠ 0) :
    criticalApoptosis l P invG χ σ_u R₀ R β =
      (invG * ((l : ℝ) * ((l : ℝ) ^ 2 - 1) / (P * R ^ 3)) * modeRatio l R₀ R +
        β * (1 / R +
          coeffA1 σ_u R₀ R β * (Real.besselI 1 R - Real.besselI 0 R / R) -
          coeffA2 σ_u R₀ R β * (Real.besselK 1 R + Real.besselK 0 R / R) +
          coeffB1 l σ_u R₀ R β * Real.besselI (l : ℝ) R +
          coeffB2 l σ_u R₀ R β * Real.besselK (l : ℝ) R) -
        (χ / P) * outerNutrientPert l σ_u R₀ R β * modeRatio l R₀ R * ((l : ℝ) / R) -
        necroticRadialFlux σ_u R₀ R β * (R₀ / R ^ 2) * (2 + (l : ℝ) * modeRatio l R₀ R) +
        outerNutrientPert l σ_u R₀ R β * modeRatio l R₀ R * ((l : ℝ) / R) +
        2 * necroticPertFlux l σ_u R₀ R β *
          (R ^ l * R₀ ^ l / (R ^ (2 * l) + R₀ ^ (2 * l))) * (R₀ / R)) /
      apoptosisCoeff l R₀ R := by
  have hRne : R ≠ 0 := (lt_trans hR₀ hR).ne'
  rw [criticalApoptosis_apply, shapeGrowthRate_eq_expanded l P 0 invG χ σ_u hR₀ hR hβ]
  set cA : ℝ := apoptosisCoeff l R₀ R
  set m : ℝ := modeRatio l R₀ R
  set S1 : ℝ := outerNutrientPert l σ_u R₀ R β
  set F0 : ℝ := necroticRadialFlux σ_u R₀ R β
  set F1 : ℝ := necroticPertFlux l σ_u R₀ R β
  set k : ℝ := R ^ l * R₀ ^ l / (R ^ (2 * l) + R₀ ^ (2 * l))
  set B : ℝ := 1 / R +
    coeffA1 σ_u R₀ R β * (Real.besselI 1 R - Real.besselI 0 R / R) -
    coeffA2 σ_u R₀ R β * (Real.besselK 1 R + Real.besselK 0 R / R) +
    coeffB1 l σ_u R₀ R β * Real.besselI (l : ℝ) R +
    coeffB2 l σ_u R₀ R β * Real.besselK (l : ℝ) R
  change -(P * 0 * ((1 - (R₀ / R) ^ 2) * m * ((l : ℝ) / 2) - (R₀ / R) ^ 2) -
      invG * ((l : ℝ) * ((l : ℝ) ^ 2 - 1) / R ^ 3) * m - P * β * B +
      χ * S1 * m * ((l : ℝ) / R) +
      P * (F0 * (R₀ / R ^ 2) * (2 + (l : ℝ) * m) - 2 * F1 * k * (R₀ / R)) -
      P * (S1 * m * ((l : ℝ) / R))) / (P * cA) =
    (invG * ((l : ℝ) * ((l : ℝ) ^ 2 - 1) / (P * R ^ 3)) * m + β * B -
      (χ / P) * S1 * m * ((l : ℝ) / R) - F0 * (R₀ / R ^ 2) * (2 + (l : ℝ) * m) +
      S1 * m * ((l : ℝ) / R) + 2 * F1 * k * (R₀ / R)) / cA
  field_simp [hP, hcA, hRne]; ring

/-- Exact affine factorization `shapeGrowthRate = P * apoptosisCoeff * (𝒜 - 𝒜_c)`. -/
theorem shapeGrowthRate_eq_mul_sub_criticalApoptosis (l : ℕ) {P A invG χ σ_u R₀ R β : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) (hP : P ≠ 0) (hcA : apoptosisCoeff l R₀ R ≠ 0) :
    shapeGrowthRate l P A invG χ σ_u R₀ R β =
      P * apoptosisCoeff l R₀ R * (A - criticalApoptosis l P invG χ σ_u R₀ R β) := by
  have hlin : shapeGrowthRate l P A invG χ σ_u R₀ R β =
      P * A * apoptosisCoeff l R₀ R + shapeGrowthRate l P 0 invG χ σ_u R₀ R β := by
    rw [shapeGrowthRate_eq_expanded l P A invG χ σ_u hR₀ hR hβ,
      shapeGrowthRate_eq_expanded l P 0 invG χ σ_u hR₀ hR hβ, apoptosisCoeff_apply]
    ring
  rw [hlin, criticalApoptosis_apply]
  field_simp [hP, hcA]; ring

/-- Critical apoptosis characterization: `shapeGrowthRate = 0 ↔ 𝒜 = 𝒜_c`. -/
theorem shapeGrowthRate_eq_zero_iff (l : ℕ) {P A invG χ σ_u R₀ R β : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) (hP : P ≠ 0) (hcA : apoptosisCoeff l R₀ R ≠ 0) :
    shapeGrowthRate l P A invG χ σ_u R₀ R β = 0 ↔
      A = criticalApoptosis l P invG χ σ_u R₀ R β := by
  rw [shapeGrowthRate_eq_mul_sub_criticalApoptosis l hR₀ hR hβ hP hcA, mul_eq_zero,
    or_iff_right (mul_ne_zero hP hcA), sub_eq_zero]

/-- Stable morphological regime: when `P > 0` and `apoptosisCoeff > 0`,
`shapeGrowthRate < 0 ↔ 𝒜 < 𝒜_c`. -/
theorem shapeGrowthRate_lt_zero_iff (l : ℕ) {P A invG χ σ_u R₀ R β : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) (hP : 0 < P) (hcA : 0 < apoptosisCoeff l R₀ R) :
    shapeGrowthRate l P A invG χ σ_u R₀ R β < 0 ↔
      A < criticalApoptosis l P invG χ σ_u R₀ R β := by
  rw [shapeGrowthRate_eq_mul_sub_criticalApoptosis l hR₀ hR hβ hP.ne' hcA.ne', mul_neg_iff]
  have hpos : 0 < P * apoptosisCoeff l R₀ R := mul_pos hP hcA
  exact ⟨by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith, fun h ↦ Or.inl ⟨hpos, by linarith⟩⟩

/-- Unstable morphological regime: when `P > 0` and `apoptosisCoeff > 0`,
`shapeGrowthRate > 0 ↔ 𝒜 > 𝒜_c`. -/
theorem shapeGrowthRate_gt_zero_iff (l : ℕ) {P A invG χ σ_u R₀ R β : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) (hP : 0 < P) (hcA : 0 < apoptosisCoeff l R₀ R) :
    0 < shapeGrowthRate l P A invG χ σ_u R₀ R β ↔
      criticalApoptosis l P invG χ σ_u R₀ R β < A := by
  rw [shapeGrowthRate_eq_mul_sub_criticalApoptosis l hR₀ hR hβ hP.ne' hcA.ne', mul_pos_iff]
  have hpos : 0 < P * apoptosisCoeff l R₀ R := mul_pos hP hcA
  exact ⟨by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith, fun h ↦ Or.inl ⟨hpos, by linarith⟩⟩

/-- Reversed stable morphological regime in thin viable rims: when `P > 0` and
`apoptosisCoeff < 0`, `shapeGrowthRate < 0 ↔ 𝒜 > 𝒜_c`. -/
theorem shapeGrowthRate_lt_zero_iff_of_neg (l : ℕ) {P A invG χ σ_u R₀ R β : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) (hP : 0 < P) (hcA : apoptosisCoeff l R₀ R < 0) :
    shapeGrowthRate l P A invG χ σ_u R₀ R β < 0 ↔
      criticalApoptosis l P invG χ σ_u R₀ R β < A := by
  rw [shapeGrowthRate_eq_mul_sub_criticalApoptosis l hR₀ hR hβ hP.ne' hcA.ne, mul_neg_iff]
  have hneg : P * apoptosisCoeff l R₀ R < 0 := mul_neg_of_pos_of_neg hP hcA
  exact ⟨by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith, fun h ↦ Or.inr ⟨hneg, by linarith⟩⟩

/-- Reversed unstable morphological regime in thin viable rims: when `P > 0` and
`apoptosisCoeff < 0`, `shapeGrowthRate > 0 ↔ 𝒜 < 𝒜_c`. -/
theorem shapeGrowthRate_gt_zero_iff_of_neg (l : ℕ) {P A invG χ σ_u R₀ R β : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) (hP : 0 < P) (hcA : apoptosisCoeff l R₀ R < 0) :
    0 < shapeGrowthRate l P A invG χ σ_u R₀ R β ↔
      A < criticalApoptosis l P invG χ σ_u R₀ R β := by
  rw [shapeGrowthRate_eq_mul_sub_criticalApoptosis l hR₀ hR hβ hP.ne' hcA.ne, mul_pos_iff]
  have hneg : P * apoptosisCoeff l R₀ R < 0 := mul_neg_of_pos_of_neg hP hcA
  exact ⟨by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith, fun h ↦ Or.inr ⟨hneg, by linarith⟩⟩

/-- Explicit thin-rim witness (`l = 2`, `R₀ = 4 / 5`, `R = 1`) where `apoptosisCoeff < 0`,
reversing the `𝒜 < 𝒜_c` stability inequality. -/
theorem apoptosisCoeff_thin_rim_neg : apoptosisCoeff 2 (4 / 5) 1 < 0 := by
  simp only [apoptosisCoeff_apply, modeRatio_apply]
  norm_num

/-! ### Cristini et al. (2003/2010) Limit Recovery (`R₀ → 0+`, then `β → +∞`) -/

/-- Vanishing-core (`R₀ → 0+`) radius growth rate at finite vascularization `β > 0`. -/
def radiusGrowthRateZeroCore (P A R β : ℝ) : ℝ :=
  P * (Real.besselI 1 R / (Real.besselI 0 R + Real.besselI 1 R / β)) - (P * A / 2) * R

/-- Pointwise evaluation of `radiusGrowthRateZeroCore`. -/
@[simp]
theorem radiusGrowthRateZeroCore_apply (P A R β : ℝ) :
    radiusGrowthRateZeroCore P A R β =
      P * (Real.besselI 1 R / (Real.besselI 0 R + Real.besselI 1 R / β)) - (P * A / 2) * R := by rfl

/-- Cristini et al. (2003) Eq. (7) radius growth rate `𝒫 I₁(R)/I₀(R) - (𝒫 𝒜 / 2) R`. -/
def cristiniRadiusGrowthRate (P A R : ℝ) : ℝ :=
  P * (Real.besselI 1 R / Real.besselI 0 R) - (P * A / 2) * R

/-- Pointwise evaluation of `cristiniRadiusGrowthRate`. -/
@[simp]
theorem cristiniRadiusGrowthRate_apply (P A R : ℝ) :
    cristiniRadiusGrowthRate P A R =
      P * (Real.besselI 1 R / Real.besselI 0 R) - (P * A / 2) * R := by rfl

/-- Convergence of `radiusGrowthRate` as `R₀ → 0+` to `radiusGrowthRateZeroCore`. -/
theorem tendsto_radiusGrowthRate_nhdsGT_zero (P A σ_u : ℝ) {R β : ℝ} (hR : 0 < R) (hβ : 0 < β) :
    Tendsto (fun R₀ ↦ radiusGrowthRate P A σ_u R₀ R β) (𝓝[>] 0)
      (𝓝 (radiusGrowthRateZeroCore P A R β)) := by
  have h1 := (tendsto_coeffA1_nhdsGT_zero σ_u hR hβ).mul_const (Real.besselI 1 R)
  have h2 := (tendsto_coeffA2_nhdsGT_zero σ_u hR hβ).mul_const (Real.besselK 1 R)
  have h3 := (tendsto_mul_necroticRadialFlux_nhdsGT_zero σ_u hR hβ).div_const R
  have hR₀_sq : Tendsto (fun R₀ : ℝ ↦ (R ^ 2 - R₀ ^ 2) / R) (𝓝[>] 0) (𝓝 ((R ^ 2 - 0 ^ 2) / R)) :=
    (((continuousAt_const.sub (continuousAt_id.pow 2)).div_const R).tendsto).mono_left
      nhdsWithin_le_nhds
  have htot := (((h1.sub h2).sub h3).const_mul P).sub (hR₀_sq.const_mul (P * A / 2))
  have hlim :
      P * (1 / (Real.besselI 0 R + Real.besselI 1 R / β) * Real.besselI 1 R -
            0 * Real.besselK 1 R - 0 / R) - P * A / 2 * ((R ^ 2 - 0 ^ 2) / R) =
      radiusGrowthRateZeroCore P A R β := by
    simp only [radiusGrowthRateZeroCore_apply]; field_simp [hR.ne']; ring
  rw [hlim] at htot
  exact htot.congr fun R₀ ↦ by simp only [radiusGrowthRate_apply, necroticRadialFlux_apply]; ring

/-- Convergence of `radiusGrowthRateZeroCore` as `β → +∞` to Cristini et al. (2003) Eq. (7). -/
theorem tendsto_radiusGrowthRateZeroCore_atTop (P A : ℝ) {R : ℝ} :
    Tendsto (fun β ↦ radiusGrowthRateZeroCore P A R β) atTop
      (𝓝 (cristiniRadiusGrowthRate P A R)) := by
  have hI0 : Real.besselI 0 R ≠ 0 := (Real.besselI_zero_left_pos R).ne'
  have hden : Tendsto (fun β ↦ Real.besselI 0 R + Real.besselI 1 R / β) atTop
      (𝓝 (Real.besselI 0 R)) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.const_mul (Real.besselI 1 R)).const_add (Real.besselI 0 R)
  have hq := (((tendsto_const_nhds (x := Real.besselI 1 R)).div hden hI0).const_mul P).sub
    (tendsto_const_nhds (x := (P * A / 2) * R))
  exact hq.congr fun β ↦ by simp [radiusGrowthRateZeroCore_apply]

/-- Exact `β`-free rewrite of the `Angiogenesis` bracket in `shapeGrowthRate` using both the
zeroth-order and first-order Robin boundary conditions. -/
theorem angiogenesisTerm_eq_robin_free {l : ℕ} (σ_u : ℝ) {R₀ R β : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hβ : 0 ≤ β) :
    -β * (1 / R +
        coeffA1 σ_u R₀ R β * (Real.besselI 1 R - Real.besselI 0 R / R) -
        coeffA2 σ_u R₀ R β * (Real.besselK 1 R + Real.besselK 0 R / R) +
        coeffB1 l σ_u R₀ R β * Real.besselI (l : ℝ) R +
        coeffB2 l σ_u R₀ R β * Real.besselK (l : ℝ) R) =
      -(coeffA1 σ_u R₀ R β * Real.besselI 1 R - coeffA2 σ_u R₀ R β * Real.besselK 1 R) / R +
        coeffA1 σ_u R₀ R β * (Real.besselI 0 R - Real.besselI 1 R / R) +
        coeffA2 σ_u R₀ R β * (Real.besselK 0 R + Real.besselK 1 R / R) +
        coeffB1 l σ_u R₀ R β *
          (Real.besselI ((l : ℝ) - 1) R - (l : ℝ) / R * Real.besselI (l : ℝ) R) -
        coeffB2 l σ_u R₀ R β *
          (Real.besselK ((l : ℝ) - 1) R + (l : ℝ) / R * Real.besselK (l : ℝ) R) := by
  have hRne : R ≠ 0 := (lt_trans hR₀ hR).ne'
  have hrobA := coeffA_satisfies_robin (σ_u := σ_u) hR₀ hR hβ
  have hrobB := coeffB_satisfies_robin (l := l) (σ_u := σ_u) hR₀ hR hβ
  field_simp [hRne] at hrobB ⊢
  linear_combination hrobA - hrobB

/-- Zero-core (`R₀ → 0+`) limiting coefficient `A₁(0+)` at finite `β > 0`. -/
def coeffA1ZeroCore (R β : ℝ) : ℝ :=
  1 / (Real.besselI 0 R + Real.besselI 1 R / β)

/-- Pointwise evaluation of `coeffA1ZeroCore`. -/
@[simp]
theorem coeffA1ZeroCore_apply (R β : ℝ) :
    coeffA1ZeroCore R β = 1 / (Real.besselI 0 R + Real.besselI 1 R / β) := by rfl

/-- Zero-core (`R₀ → 0+`) limiting coefficient `B₁(0+)` at finite `β > 0`. -/
def coeffB1ZeroCore (l : ℕ) (R β : ℝ) : ℝ :=
  -(coeffA1ZeroCore R β * ((β * R - 1) * Real.besselI 1 R + R * Real.besselI 0 R)) /
    ((β * R - (l : ℝ)) * Real.besselI (l : ℝ) R + R * Real.besselI ((l : ℝ) - 1) R)

/-- Pointwise evaluation of `coeffB1ZeroCore`. -/
@[simp]
theorem coeffB1ZeroCore_apply (l : ℕ) (R β : ℝ) :
    coeffB1ZeroCore l R β =
      -(coeffA1ZeroCore R β * ((β * R - 1) * Real.besselI 1 R + R * Real.besselI 0 R)) /
        ((β * R - (l : ℝ)) * Real.besselI (l : ℝ) R + R * Real.besselI ((l : ℝ) - 1) R) := by rfl

/-- Vanishing-core (`R₀ → 0+`) shape-factor growth rate for any finite `β > 0` and `χ`. -/
def shapeGrowthRateZeroCore (l : ℕ) (P A invG χ R β : ℝ) : ℝ :=
  P * A * ((l : ℝ) / 2) - invG * ((l : ℝ) * ((l : ℝ) ^ 2 - 1) / R ^ 3) +
    P * (coeffA1ZeroCore R β * (Real.besselI 0 R - 2 * Real.besselI 1 R / R) +
      coeffB1ZeroCore l R β *
        (Real.besselI ((l : ℝ) - 1) R - (l : ℝ) / R * Real.besselI (l : ℝ) R)) +
    (χ - P) * (coeffA1ZeroCore R β * Real.besselI 1 R +
      coeffB1ZeroCore l R β * Real.besselI (l : ℝ) R) * ((l : ℝ) / R)

/-- Pointwise evaluation of `shapeGrowthRateZeroCore`. -/
@[simp]
theorem shapeGrowthRateZeroCore_apply (l : ℕ) (P A invG χ R β : ℝ) :
    shapeGrowthRateZeroCore l P A invG χ R β =
      P * A * ((l : ℝ) / 2) - invG * ((l : ℝ) * ((l : ℝ) ^ 2 - 1) / R ^ 3) +
        P * (coeffA1ZeroCore R β * (Real.besselI 0 R - 2 * Real.besselI 1 R / R) +
          coeffB1ZeroCore l R β *
            (Real.besselI ((l : ℝ) - 1) R - (l : ℝ) / R * Real.besselI (l : ℝ) R)) +
        (χ - P) * (coeffA1ZeroCore R β * Real.besselI 1 R +
          coeffB1ZeroCore l R β * Real.besselI (l : ℝ) R) * ((l : ℝ) / R) := by rfl

/-- Cristini et al. (2010) Eq. (4.7a) planar shape-factor growth rate:
`𝒫 𝒜 (l / 2) - 𝒢⁻¹ l (l^2 - 1) / R^3` plus
`𝒫 (1 - 2 I₁(R)/(R I₀(R)) - (I₁(R)/I₀(R)) (I_{l-1}(R)/I_l(R) - l/R))`. -/
def cristiniShapeGrowthRate (l : ℕ) (P A invG R : ℝ) : ℝ :=
  P * A * ((l : ℝ) / 2) - invG * ((l : ℝ) * ((l : ℝ) ^ 2 - 1) / R ^ 3) +
    P * (1 - 2 * Real.besselI 1 R / (R * Real.besselI 0 R) -
      (Real.besselI 1 R / Real.besselI 0 R) *
        (Real.besselI ((l : ℝ) - 1) R / Real.besselI (l : ℝ) R - (l : ℝ) / R))

/-- Pointwise evaluation of `cristiniShapeGrowthRate`. -/
@[simp]
theorem cristiniShapeGrowthRate_apply (l : ℕ) (P A invG R : ℝ) :
    cristiniShapeGrowthRate l P A invG R =
      P * A * ((l : ℝ) / 2) - invG * ((l : ℝ) * ((l : ℝ) ^ 2 - 1) / R ^ 3) +
        P * (1 - 2 * Real.besselI 1 R / (R * Real.besselI 0 R) -
          (Real.besselI 1 R / Real.besselI 0 R) *
            (Real.besselI ((l : ℝ) - 1) R / Real.besselI (l : ℝ) R - (l : ℝ) / R)) := by rfl

/-- Equivalent `I_{l + 1}` form of `cristiniShapeGrowthRate` via
`I_{l - 1}(R) - I_{l + 1}(R) = (2 l / R) I_l(R)`. -/
theorem cristiniShapeGrowthRate_eq_besselI_add_one (l : ℕ) (P A invG : ℝ) {R : ℝ} (hR : 0 < R) :
    cristiniShapeGrowthRate l P A invG R =
      P * A * ((l : ℝ) / 2) - invG * ((l : ℝ) * ((l : ℝ) ^ 2 - 1) / R ^ 3) +
        P * (1 - (Real.besselI 1 R / Real.besselI 0 R) *
          (Real.besselI ((l : ℝ) + 1) R / Real.besselI (l : ℝ) R + ((l : ℝ) + 2) / R)) := by
  have hIl : Real.besselI (l : ℝ) R ≠ 0 :=
    (Real.besselI_pos (ν := (l : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) l]) hR).ne'
  have hI0 : Real.besselI 0 R ≠ 0 := (Real.besselI_zero_left_pos R).ne'
  have hrec : Real.besselI ((l : ℝ) - 1) R =
      Real.besselI ((l : ℝ) + 1) R + 2 * (l : ℝ) / R * Real.besselI (l : ℝ) R := by
    linarith [Real.besselI_sub_besselI (l : ℝ) hR.ne']
  simp only [cristiniShapeGrowthRate_apply]
  rw [hrec]; field_simp [hR.ne', hIl, hI0]; ring

/-- Translation-invariance sanity check: at mode `l = 1`, `cristiniShapeGrowthRate` equals
`-cristiniRadiusGrowthRate / R` (corresponding to `dδ/dt = 0`). -/
theorem cristiniShapeGrowthRate_one (P A invG : ℝ) {R : ℝ} (hR : 0 < R) :
    cristiniShapeGrowthRate 1 P A invG R = -cristiniRadiusGrowthRate P A R / R := by
  have hI0 : Real.besselI 0 R ≠ 0 := (Real.besselI_zero_left_pos R).ne'
  have hI1 : Real.besselI 1 R ≠ 0 := (Real.besselI_pos (ν := 1) (by norm_num) hR).ne'
  simp only [cristiniShapeGrowthRate_apply, cristiniRadiusGrowthRate_apply, Nat.cast_one, sub_self]
  field_simp [hR.ne', hI0, hI1]; ring

private theorem tendsto_pow_nhdsGT_zero {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun x : ℝ ↦ x ^ n) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ ↦ x ^ n) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ n)) :=
    (continuousAt_id.pow n).tendsto
  rw [zero_pow hn] at h
  exact h.mono_left nhdsWithin_le_nhds

private theorem tendsto_modeRatio_nhdsGT_zero {l : ℕ} (hl : 1 ≤ l) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun R₀ ↦ modeRatio l R₀ R) (𝓝[>] 0) (𝓝 1) := by
  have hpow := tendsto_pow_nhdsGT_zero (n := 2 * l) (by omega)
  have hq := (hpow.const_sub (R ^ (2 * l))).div (hpow.const_add (R ^ (2 * l)))
    (by simp [pow_ne_zero (2 * l) hR.ne'])
  have hlim : (R ^ (2 * l) - 0) / (R ^ (2 * l) + 0) = 1 := by
    rw [sub_zero, add_zero, div_self (pow_ne_zero (2 * l) hR.ne')]
  rw [hlim] at hq
  exact hq.congr fun R₀ ↦ by simp [modeRatio_apply]

/-- Convergence of the repaired `shapeGrowthRate` as `R₀ → 0+` to `shapeGrowthRateZeroCore`. -/
theorem tendsto_shapeGrowthRate_nhdsGT_zero {l : ℕ} (hl : 1 ≤ l)
    (P A invG χ σ_u : ℝ) {R β : ℝ} (hR : 0 < R) (hβ : 0 < β) :
    Tendsto (fun R₀ ↦ shapeGrowthRate l P A invG χ σ_u R₀ R β) (𝓝[>] 0)
      (𝓝 (shapeGrowthRateZeroCore l P A invG χ R β)) := by
  have hA1 : Tendsto (fun R₀ ↦ coeffA1 σ_u R₀ R β) (𝓝[>] 0) (𝓝 (coeffA1ZeroCore R β)) :=
    tendsto_coeffA1_nhdsGT_zero σ_u hR hβ
  have hA2 := tendsto_coeffA2_nhdsGT_zero σ_u hR hβ
  have hB1 : Tendsto (fun R₀ ↦ coeffB1 l σ_u R₀ R β) (𝓝[>] 0) (𝓝 (coeffB1ZeroCore l R β)) := by
    convert tendsto_coeffB1_nhdsGT_zero hl σ_u hR hβ using 2
    simp only [coeffB1ZeroCore_apply, coeffA1ZeroCore_apply]; ring
  have hB2 := tendsto_coeffB2_nhdsGT_zero hl σ_u hR hβ
  have hq := tendsto_modeRatio_nhdsGT_zero hl hR
  have hR₀2 : Tendsto (fun R₀ : ℝ ↦ (R₀ / R) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa [div_pow] using (tendsto_pow_nhdsGT_zero (n := 2) (by decide)).div_const (R ^ 2)
  have hF0 := tendsto_mul_necroticRadialFlux_nhdsGT_zero σ_u hR hβ
  have hF1 := tendsto_mul_necroticPertFlux_nhdsGT_zero hl σ_u hR hβ
  have hR₀l_ratio : Tendsto (fun R₀ : ℝ ↦ R ^ l * R₀ ^ l / (R ^ (2 * l) + R₀ ^ (2 * l)))
      (𝓝[>] 0) (𝓝 0) := by
    have hnum := (tendsto_pow_nhdsGT_zero (n := l) (by omega)).const_mul (R ^ l)
    have hden := (tendsto_pow_nhdsGT_zero (n := 2 * l) (by omega)).const_add (R ^ (2 * l))
    have h := hnum.div hden (by simp [pow_ne_zero (2 * l) hR.ne'])
    have hlim : R ^ l * 0 / (R ^ (2 * l) + 0) = 0 := by simp
    rw [hlim] at h; exact h.congr fun _ ↦ rfl
  have hS1 : Tendsto (fun R₀ ↦ outerNutrientPert l σ_u R₀ R β) (𝓝[>] 0)
      (𝓝 (coeffA1ZeroCore R β * Real.besselI 1 R +
        coeffB1ZeroCore l R β * Real.besselI (l : ℝ) R)) := by
    simpa [outerNutrientPert_apply] using
      (((hA1.mul_const (Real.besselI 1 R)).sub (hA2.mul_const (Real.besselK 1 R))).add
        (hB1.mul_const (Real.besselI (l : ℝ) R))).add (hB2.mul_const (Real.besselK (l : ℝ) R))
  have htA : Tendsto
      (fun R₀ ↦ P * A * ((1 - (R₀ / R) ^ 2) * modeRatio l R₀ R * ((l : ℝ) / 2) - (R₀ / R) ^ 2))
      (𝓝[>] 0) (𝓝 (P * A * ((l : ℝ) / 2))) := by
    simpa using ((((hR₀2.const_sub 1).mul hq).mul_const ((l : ℝ) / 2)).sub hR₀2).const_mul (P * A)
  have htG := hq.const_mul (invG * ((l : ℝ) * ((l : ℝ) ^ 2 - 1) / R ^ 3))
  have htAng : Tendsto
      (fun R₀ ↦ P * (-(coeffA1 σ_u R₀ R β * Real.besselI 1 R -
          coeffA2 σ_u R₀ R β * Real.besselK 1 R) / R +
        coeffA1 σ_u R₀ R β * (Real.besselI 0 R - Real.besselI 1 R / R) +
        coeffA2 σ_u R₀ R β * (Real.besselK 0 R + Real.besselK 1 R / R) +
        coeffB1 l σ_u R₀ R β *
          (Real.besselI ((l : ℝ) - 1) R - (l : ℝ) / R * Real.besselI (l : ℝ) R) -
        coeffB2 l σ_u R₀ R β *
          (Real.besselK ((l : ℝ) - 1) R + (l : ℝ) / R * Real.besselK (l : ℝ) R)))
      (𝓝[>] 0)
      (𝓝 (P * (coeffA1ZeroCore R β * (Real.besselI 0 R - 2 * Real.besselI 1 R / R) +
        coeffB1ZeroCore l R β *
          (Real.besselI ((l : ℝ) - 1) R - (l : ℝ) / R * Real.besselI (l : ℝ) R)))) := by
    have h := (((((((hA1.mul_const (Real.besselI 1 R)).sub
        (hA2.mul_const (Real.besselK 1 R))).neg).div_const R).add
      (hA1.mul_const (Real.besselI 0 R - Real.besselI 1 R / R))).add
      (hA2.mul_const (Real.besselK 0 R + Real.besselK 1 R / R))).add
      (hB1.mul_const (Real.besselI ((l : ℝ) - 1) R - (l : ℝ) / R * Real.besselI (l : ℝ) R))).sub
      (hB2.mul_const (Real.besselK ((l : ℝ) - 1) R + (l : ℝ) / R * Real.besselK (l : ℝ) R))
    convert h.const_mul P using 2; ring
  have htChiP : Tendsto
      (fun R₀ ↦ (χ - P) * (outerNutrientPert l σ_u R₀ R β * modeRatio l R₀ R * ((l : ℝ) / R)))
      (𝓝[>] 0)
      (𝓝 ((χ - P) * (coeffA1ZeroCore R β * Real.besselI 1 R +
        coeffB1ZeroCore l R β * Real.besselI (l : ℝ) R) * ((l : ℝ) / R))) := by
    convert ((hS1.mul hq).mul_const ((l : ℝ) / R)).const_mul (χ - P) using 2; ring
  have htNec : Tendsto
      (fun R₀ ↦ P * ((R₀ * necroticRadialFlux σ_u R₀ R β) / R ^ 2 *
          (2 + (l : ℝ) * modeRatio l R₀ R) -
        2 * (R₀ * necroticPertFlux l σ_u R₀ R β) *
          (R ^ l * R₀ ^ l / (R ^ (2 * l) + R₀ ^ (2 * l))) / R))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 := (hF0.div_const (R ^ 2)).mul ((hq.const_mul (l : ℝ)).const_add 2)
    have h2 := ((hF1.const_mul 2).mul hR₀l_ratio).div_const R
    simpa [necroticRadialFlux_apply, necroticPertFlux_apply] using (h1.sub h2).const_mul P
  have htot := (((htA.sub htG).add htAng).add htChiP).add htNec
  have hlim :
      P * A * ((l : ℝ) / 2) - invG * ((l : ℝ) * ((l : ℝ) ^ 2 - 1) / R ^ 3) * 1 +
        P * (coeffA1ZeroCore R β * (Real.besselI 0 R - 2 * Real.besselI 1 R / R) +
          coeffB1ZeroCore l R β *
            (Real.besselI ((l : ℝ) - 1) R - (l : ℝ) / R * Real.besselI (l : ℝ) R)) +
        (χ - P) * (coeffA1ZeroCore R β * Real.besselI 1 R +
          coeffB1ZeroCore l R β * Real.besselI (l : ℝ) R) * ((l : ℝ) / R) + 0 =
      shapeGrowthRateZeroCore l P A invG χ R β := by
    simp [shapeGrowthRateZeroCore_apply]
  rw [hlim] at htot
  refine htot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with R₀ hR₀
  rw [shapeGrowthRate_eq_expanded l P A invG χ σ_u hR₀.1 hR₀.2 hβ.le]
  have hang := angiogenesisTerm_eq_robin_free (l := l) σ_u hR₀.1 hR₀.2 hβ.le
  linear_combination -P * hang

/-- Convergence of `shapeGrowthRateZeroCore` as `β → +∞` (for any `χ`, including `χ = 0`) to
Cristini et al. (2010) Eq. (4.7a). -/
theorem tendsto_shapeGrowthRateZeroCore_atTop {l : ℕ}
    (P A invG χ : ℝ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun β ↦ shapeGrowthRateZeroCore l P A invG χ R β) atTop
      (𝓝 (cristiniShapeGrowthRate l P A invG R)) := by
  have hI0_pos : 0 < Real.besselI 0 R := Real.besselI_zero_left_pos R
  have hIl_pos : 0 < Real.besselI (l : ℝ) R :=
    Real.besselI_pos (ν := (l : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) l]) hR
  have hA1 : Tendsto (fun β ↦ coeffA1ZeroCore R β) atTop (𝓝 ((Real.besselI 0 R)⁻¹)) := by
    have hden : Tendsto (fun β ↦ Real.besselI 0 R + Real.besselI 1 R / β) atTop
        (𝓝 (Real.besselI 0 R)) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.const_mul (Real.besselI 1 R)).const_add (Real.besselI 0 R)
    simpa [coeffA1ZeroCore_apply, one_div] using hden.inv₀ hI0_pos.ne'
  have hB1 : Tendsto (fun β ↦ coeffB1ZeroCore l R β) atTop
      (𝓝 (-(Real.besselI 1 R / (Real.besselI 0 R * Real.besselI (l : ℝ) R)))) := by
    have hinv := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have hnum : Tendsto
        (fun β ↦ -(coeffA1ZeroCore R β *
          (R * Real.besselI 1 R + (R * Real.besselI 0 R - Real.besselI 1 R) * β⁻¹)))
        atTop (𝓝 (-((Real.besselI 0 R)⁻¹ * (R * Real.besselI 1 R)))) :=
      (hA1.mul (by simpa using (hinv.const_mul
        (R * Real.besselI 0 R - Real.besselI 1 R)).const_add (R * Real.besselI 1 R))).neg
    have hden : Tendsto
        (fun β ↦ R * Real.besselI (l : ℝ) R +
          (R * Real.besselI ((l : ℝ) - 1) R - (l : ℝ) * Real.besselI (l : ℝ) R) * β⁻¹)
        atTop (𝓝 (R * Real.besselI (l : ℝ) R)) := by
      simpa using (hinv.const_mul
        (R * Real.besselI ((l : ℝ) - 1) R - (l : ℝ) * Real.besselI (l : ℝ) R)).const_add _
    have hq := hnum.div hden (mul_pos hR hIl_pos).ne'
    have hlim : -((Real.besselI 0 R)⁻¹ * (R * Real.besselI 1 R)) / (R * Real.besselI (l : ℝ) R) =
        -(Real.besselI 1 R / (Real.besselI 0 R * Real.besselI (l : ℝ) R)) := by
      field_simp [hR.ne', hI0_pos.ne', hIl_pos.ne']
    rw [hlim] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    simp only [Pi.div_apply, coeffB1ZeroCore_apply]
    have hβne : β ≠ 0 := hβ.ne'
    rw [show -(coeffA1ZeroCore R β *
          (R * Real.besselI 1 R + (R * Real.besselI 0 R - Real.besselI 1 R) * β⁻¹)) =
        -(coeffA1ZeroCore R β * ((β * R - 1) * Real.besselI 1 R + R * Real.besselI 0 R)) / β by
          field_simp [hβne]; ring,
      show R * Real.besselI (l : ℝ) R +
          (R * Real.besselI ((l : ℝ) - 1) R - (l : ℝ) * Real.besselI (l : ℝ) R) * β⁻¹ =
        ((β * R - (l : ℝ)) * Real.besselI (l : ℝ) R + R * Real.besselI ((l : ℝ) - 1) R) / β by
          field_simp [hβne]; ring,
      div_div_div_cancel_right₀ hβne]
  have h1 := ((hA1.mul_const (Real.besselI 0 R - 2 * Real.besselI 1 R / R)).add
    (hB1.mul_const (Real.besselI ((l : ℝ) - 1) R - (l : ℝ) / R * Real.besselI (l : ℝ) R))).const_mul
    P
  have h2 := (((hA1.mul_const (Real.besselI 1 R)).add
    (hB1.mul_const (Real.besselI (l : ℝ) R))).const_mul (χ - P)).mul_const ((l : ℝ) / R)
  have htot := ((tendsto_const_nhds
    (x := P * A * ((l : ℝ) / 2) - invG * ((l : ℝ) * ((l : ℝ) ^ 2 - 1) / R ^ 3))).add h1).add h2
  have hlim :
      P * A * ((l : ℝ) / 2) - invG * ((l : ℝ) * ((l : ℝ) ^ 2 - 1) / R ^ 3) +
        P * ((Real.besselI 0 R)⁻¹ * (Real.besselI 0 R - 2 * Real.besselI 1 R / R) +
          -(Real.besselI 1 R / (Real.besselI 0 R * Real.besselI (l : ℝ) R)) *
            (Real.besselI ((l : ℝ) - 1) R - (l : ℝ) / R * Real.besselI (l : ℝ) R)) +
        (χ - P) * ((Real.besselI 0 R)⁻¹ * Real.besselI 1 R +
          -(Real.besselI 1 R / (Real.besselI 0 R * Real.besselI (l : ℝ) R)) *
            Real.besselI (l : ℝ) R) * ((l : ℝ) / R) =
      cristiniShapeGrowthRate l P A invG R := by
    simp only [cristiniShapeGrowthRate_apply]
    field_simp [hR.ne', hI0_pos.ne', hIl_pos.ne']; ring
  rw [hlim] at htot
  exact htot.congr fun β ↦ (shapeGrowthRateZeroCore_apply l P A invG χ R β).symm

end Papers.arxiv_2107_11701
