module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "Confined Klein-Gordon
   oscillator from a (2+1)-dimensional G\"{u}rses to a G\"{u}rses or a pseudo-G\"{u}rses
   space-time backgrounds: Invariance and isospectrality", arXiv:2110.13833 (v2),
   https://arxiv.org/abs/2110.13833, DOI: https://doi.org/10.1140/epjc/s10052-022-10085-7.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2110_13833.Metrics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Confined Klein–Gordon Oscillator in the `(2+1)`-Dimensional Gürses Background

Formalizes Section 2 (Eqs. 5–16) of `Gurses-PDM.tex`
(`arXiv:2110.13833v2`) under standard Lean axioms: `coordDeriv`, `coordDeriv_comm`,
`kgOscillatorOp`, Eq. (8) `gursesKgOscillator_eq_expanded`, separation `separatedWavefun`
(`gursesKgOscillator_separated_iff`), unconfined HO eigenstates/orthogonality/completeness
(`radialHOEigenfun_ode`, `integral_radialHOEigenfun_mul`, `radialHOEigenvalue_eq_of_l2_solution`,
`gursesKgOscillator_unconfined_exact_solution`), and Cornell reduction
`radialKgOpReal_cornell_eq`.

## Formalization notes
None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace Topology
open scoped ContDiff Nat

namespace Papers.arxiv_2110_13833

/-! ### 1. Coordinate Partial Derivatives on `ℝ × ℝ × ℝ → ℂ` -/
/-- Directional coordinate partial derivative `∂_i Ψ` at `x` along `spacetimeCoordVec i`. -/
def coordDeriv (i : Fin 3) (Ψ : (ℝ × ℝ × ℝ) → ℂ) (x : ℝ × ℝ × ℝ) : ℂ :=
  deriv (fun h : ℝ ↦ Ψ (x + h • spacetimeCoordVec i)) 0
theorem coordDeriv_def (i : Fin 3) (Ψ : (ℝ × ℝ × ℝ) → ℂ) (x : ℝ × ℝ × ℝ) :
    coordDeriv i Ψ x = deriv (fun h : ℝ ↦ Ψ (x + h • spacetimeCoordVec i)) 0 := by
  dsimp [coordDeriv]

private lemma coordDeriv_shift (i : Fin 3) (v : ℝ × ℝ × ℝ) (hv : spacetimeCoordVec i = v)
    (f : ℝ → ℝ × ℝ × ℝ) (t : ℝ) (hf : ∀ h, f (t + h) = f t + h • v) (Ψ : (ℝ × ℝ × ℝ) → ℂ) :
    coordDeriv i Ψ (f t) = deriv (fun s ↦ Ψ (f s)) t := by
  simpa [coordDeriv_def, hv, show (fun h ↦ Ψ (f t + h • v)) = fun h ↦ Ψ (f (t + h)) from
    funext fun h ↦ by rw [hf h]] using deriv_comp_const_add (fun s ↦ Ψ (f s)) t 0

@[simp] theorem coordDeriv_zero (Ψ : (ℝ × ℝ × ℝ) → ℂ) (t r θ : ℝ) :
    coordDeriv 0 Ψ (t, r, θ) = deriv (fun s ↦ Ψ (s, r, θ)) t := coordDeriv_shift
  0 (1, 0, 0) spacetimeCoordVec_zero (fun s ↦ (s, r, θ)) t (fun h ↦ by ext <;> simp) Ψ
@[simp] theorem coordDeriv_one (Ψ : (ℝ × ℝ × ℝ) → ℂ) (t r θ : ℝ) :
    coordDeriv 1 Ψ (t, r, θ) = deriv (fun s ↦ Ψ (t, s, θ)) r := coordDeriv_shift
  1 (0, 1, 0) spacetimeCoordVec_one (fun s ↦ (t, s, θ)) r (fun h ↦ by ext <;> simp) Ψ
@[simp] theorem coordDeriv_two (Ψ : (ℝ × ℝ × ℝ) → ℂ) (t r θ : ℝ) :
    coordDeriv 2 Ψ (t, r, θ) = deriv (fun s ↦ Ψ (t, r, s)) θ := coordDeriv_shift
  2 (0, 0, 1) spacetimeCoordVec_two (fun s ↦ (t, r, s)) θ (fun h ↦ by ext <;> simp) Ψ

/-- For a differentiable function `Ψ`, `coordDeriv i Ψ x = fderiv ℝ Ψ x (spacetimeCoordVec i)`. -/
theorem coordDeriv_eq_fderiv {Ψ : (ℝ × ℝ × ℝ) → ℂ} {x : ℝ × ℝ × ℝ}
    (hΨ : DifferentiableAt ℝ Ψ x) (i : Fin 3) :
    coordDeriv i Ψ x = fderiv ℝ Ψ x (spacetimeCoordVec i) := by
  have hγ : HasDerivAt (fun h : ℝ ↦ x + h • spacetimeCoordVec i) (spacetimeCoordVec i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (spacetimeCoordVec i)).const_add x
  simpa [coordDeriv_def, Function.comp_def] using
    ((by simpa using hΨ.hasFDerivAt : HasFDerivAt Ψ _ _).comp_hasDerivAt 0 hγ).deriv

private lemma coordDeriv_ev_fderiv {Ψ : (ℝ × ℝ × ℝ) → ℂ} {x : ℝ × ℝ × ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ x) (j : Fin 3) :
    coordDeriv j Ψ =ᶠ[𝓝 x] fun y ↦ fderiv ℝ Ψ y (spacetimeCoordVec j) :=
  (hΨ.eventually (by norm_num)).mono fun _ hy ↦
    coordDeriv_eq_fderiv (hy.differentiableAt two_ne_zero) j
private lemma differentiableAt_coordDeriv_of_contDiffAt {Ψ : (ℝ × ℝ × ℝ) → ℂ} {x : ℝ × ℝ × ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ x) (j : Fin 3) : DifferentiableAt ℝ (coordDeriv j Ψ) x :=
  ((ContinuousLinearMap.apply ℝ ℂ (spacetimeCoordVec j)).differentiableAt.comp x
    ((hΨ.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
      one_ne_zero)).congr_of_eventuallyEq (coordDeriv_ev_fderiv hΨ j)

/-- Symmetry of mixed coordinate partial derivatives for `C^2` functions (Clairaut's theorem). -/
theorem coordDeriv_comm {Ψ : (ℝ × ℝ × ℝ) → ℂ} {x : ℝ × ℝ × ℝ} (hΨ : ContDiffAt ℝ 2 Ψ x)
    (i j : Fin 3) : coordDeriv i (coordDeriv j Ψ) x = coordDeriv j (coordDeriv i Ψ) x := by
  have hstep : ∀ a b : Fin 3, coordDeriv a (coordDeriv b Ψ) x =
      fderiv ℝ (fderiv ℝ Ψ) x (spacetimeCoordVec a) (spacetimeCoordVec b) := fun a b ↦ by
    have hf := ((ContinuousLinearMap.apply ℝ ℂ (spacetimeCoordVec b)).hasFDerivAt.comp x
      ((hΨ.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
        one_ne_zero).hasFDerivAt).fderiv
    rw [coordDeriv_eq_fderiv (differentiableAt_coordDeriv_of_contDiffAt hΨ b) a,
      (coordDeriv_ev_fderiv hΨ b).fderiv_eq]
    simpa [Function.comp_def] using congrFun (congrArg DFunLike.coe hf) (spacetimeCoordVec a)
  rw [hstep i j, hstep j i]
  exact (hΨ.isSymmSndFDerivAt (by norm_num)).eq (spacetimeCoordVec i) (spacetimeCoordVec j)

private lemma hasDerivAt_coord0 {Φ : (ℝ × ℝ × ℝ) → ℂ} {t r θ : ℝ}
    (h : DifferentiableAt ℝ Φ (t, r, θ)) : HasDerivAt (fun s : ℝ ↦ Φ (s, r, θ))
    (coordDeriv 0 Φ (t, r, θ)) t := coordDeriv_zero Φ t r θ ▸ (h.comp t
  (differentiableAt_id.prodMk (differentiableAt_const (r, θ)))).hasDerivAt
private lemma hasDerivAt_coord1 {Φ : (ℝ × ℝ × ℝ) → ℂ} {t r θ : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (t, r, θ)) :
    HasDerivAt (fun s : ℝ ↦ Φ (t, s, θ)) (coordDeriv 1 Φ (t, r, θ)) r :=
  coordDeriv_one Φ t r θ ▸ (hΦ.comp r ((differentiableAt_const t).prodMk
    (differentiableAt_id.prodMk (differentiableAt_const θ)))).hasDerivAt
private lemma hasDerivAt_coord2 {Φ : (ℝ × ℝ × ℝ) → ℂ} {t r θ : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (t, r, θ)) :
    HasDerivAt (fun s : ℝ ↦ Φ (t, r, s)) (coordDeriv 2 Φ (t, r, θ)) θ :=
  coordDeriv_two Φ t r θ ▸ (hΦ.comp θ ((differentiableAt_const t).prodMk
    ((differentiableAt_const r).prodMk differentiableAt_id))).hasDerivAt

/-! ### 2. Covariant Klein–Gordon Oscillator PDE and Eq. (8) Expansion -/
/-- Covariant Klein–Gordon oscillator differential operator (Eqs. 5 and 7). -/
def kgOscillatorOp (gInv : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (sqrtNegDet : ℝ → ℝ)
    (χ : ℝ → Fin 3 → ℝ) (η : ℝ) (Ψ : (ℝ × ℝ × ℝ) → ℂ) (x : ℝ × ℝ × ℝ) : ℂ :=
  ((sqrtNegDet x.2.1 : ℝ) : ℂ)⁻¹ * ∑ μ : Fin 3,
    let Jμ : (ℝ × ℝ × ℝ) → ℂ := fun y ↦ ((sqrtNegDet y.2.1 : ℝ) : ℂ) * ∑ ν : Fin 3,
      ((gInv y.2.1 μ ν : ℝ) : ℂ) * (coordDeriv ν Ψ y - ((η * χ y.2.1 ν : ℝ) : ℂ) * Ψ y);
    coordDeriv μ Jμ x + ((η * χ x.2.1 μ : ℝ) : ℂ) * Jμ x
theorem kgOscillatorOp_def (gInv : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (sqrtNegDet : ℝ → ℝ)
    (χ : ℝ → Fin 3 → ℝ) (η : ℝ) (Ψ : (ℝ × ℝ × ℝ) → ℂ) (x : ℝ × ℝ × ℝ) :
    kgOscillatorOp gInv sqrtNegDet χ η Ψ x = ((sqrtNegDet x.2.1 : ℝ) : ℂ)⁻¹ * ∑ μ : Fin 3,
      let Jμ : (ℝ × ℝ × ℝ) → ℂ := fun y ↦ ((sqrtNegDet y.2.1 : ℝ) : ℂ) * ∑ ν : Fin 3,
        ((gInv y.2.1 μ ν : ℝ) : ℂ) * (coordDeriv ν Ψ y - ((η * χ y.2.1 ν : ℝ) : ℂ) * Ψ y);
      coordDeriv μ Jμ x + ((η * χ x.2.1 μ : ℝ) : ℂ) * Jμ x := by dsimp [kgOscillatorOp]

/-- Specialization `η = 0` of `kgOscillatorOp` recovers the covariant KG operator of Eq. (5). -/
theorem kgOscillatorOp_zero_eta (gInv : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (sqrtNegDet : ℝ → ℝ)
    (χ : ℝ → Fin 3 → ℝ) (Ψ : (ℝ × ℝ × ℝ) → ℂ) (x : ℝ × ℝ × ℝ) :
    kgOscillatorOp gInv sqrtNegDet χ 0 Ψ x = ((sqrtNegDet x.2.1 : ℝ) : ℂ)⁻¹ * ∑ μ : Fin 3,
      coordDeriv μ (fun y ↦ ((sqrtNegDet y.2.1 : ℝ) : ℂ) *
        ∑ ν : Fin 3, ((gInv y.2.1 μ ν : ℝ) : ℂ) * coordDeriv ν Ψ y) x := by
  simp [kgOscillatorOp_def]

/-- Radial oscillator coupling vector `χ_μ(r) = (0, r, 0)` from Eq. (6). -/
def gursesChi (r : ℝ) (μ : Fin 3) : ℝ := if μ = 1 then r else 0
theorem gursesChi_def (r : ℝ) (μ : Fin 3) : gursesChi r μ = if μ = 1 then r else 0 := by
  dsimp [gursesChi]
@[simp] theorem gursesChi_zero (r : ℝ) : gursesChi r 0 = 0 := by simp [gursesChi_def]
@[simp] theorem gursesChi_one (r : ℝ) : gursesChi r 1 = r := by simp [gursesChi_def]
@[simp] theorem gursesChi_two (r : ℝ) : gursesChi r 2 = 0 := by simp [gursesChi_def]

/-- Expanded Klein–Gordon oscillator operator in the specific Gürses background (Eq. 8). -/
def gursesExpandedKGOp (Ω η m : ℝ) (S : ℝ → ℝ) (Ψ : (ℝ × ℝ × ℝ) → ℂ) (x : ℝ × ℝ × ℝ) : ℂ :=
  let L : ((ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ) → ℂ := fun Φ y ↦
    ((Ω * y.2.1 : ℝ) : ℂ) * coordDeriv 0 Φ y - ((y.2.1 : ℂ)⁻¹) * coordDeriv 2 Φ y;
  (-coordDeriv 0 (coordDeriv 0 Ψ) x) + L (L Ψ) x + coordDeriv 1 (coordDeriv 1 Ψ) x +
    (x.2.1 : ℂ)⁻¹ * coordDeriv 1 Ψ x -
    ((η ^ 2 * x.2.1 ^ 2 + 2 * η + (m + S x.2.1) ^ 2 : ℝ) : ℂ) * Ψ x
theorem gursesExpandedKGOp_def (Ω η m : ℝ) (S : ℝ → ℝ) (Ψ : (ℝ × ℝ × ℝ) → ℂ) (x : ℝ × ℝ × ℝ) :
    gursesExpandedKGOp Ω η m S Ψ x =
      (let L : ((ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ) → ℂ := fun Φ y ↦
        ((Ω * y.2.1 : ℝ) : ℂ) * coordDeriv 0 Φ y - ((y.2.1 : ℂ)⁻¹) * coordDeriv 2 Φ y;
      (-coordDeriv 0 (coordDeriv 0 Ψ) x) + L (L Ψ) x + coordDeriv 1 (coordDeriv 1 Ψ) x +
        (x.2.1 : ℂ)⁻¹ * coordDeriv 1 Ψ x -
        ((η ^ 2 * x.2.1 ^ 2 + 2 * η + (m + S x.2.1) ^ 2 : ℝ) : ℂ) * Ψ x) := by
  dsimp [gursesExpandedKGOp]

/-- **Eq. (8) expansion**: for any `C^2` wave function `Ψ` at `x` with `x.2.1 ≠ 0`, the covariant
Klein–Gordon oscillator PDE in the specific Gürses metric agrees with `gursesExpandedKGOp`. -/
theorem gursesKgOscillator_eq_expanded (Ω η m : ℝ) (S : ℝ → ℝ)
    {Ψ : (ℝ × ℝ × ℝ) → ℂ} {x : ℝ × ℝ × ℝ} (hΨ : ContDiffAt ℝ 2 Ψ x) (hr : x.2.1 ≠ 0) :
    kgOscillatorOp (gursesInvMatrix Ω) id gursesChi η Ψ x -
      ((m + S x.2.1 : ℝ) : ℂ) ^ 2 * Ψ x = gursesExpandedKGOp Ω η m S Ψ x := by
  rcases x with ⟨t, r, θ⟩; dsimp only at hr
  have hd := fun j ↦ differentiableAt_coordDeriv_of_contDiffAt hΨ j
  let J : Fin 3 → (ℝ × ℝ × ℝ) → ℂ := fun μ y ↦ (y.2.1 : ℂ) * ∑ ν : Fin 3,
    ((gursesInvMatrix Ω y.2.1 μ ν : ℝ) : ℂ) *
      (coordDeriv ν Ψ y - ((η * gursesChi y.2.1 ν : ℝ) : ℂ) * Ψ y)
  let L : ((ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ) → ℂ := fun Φ y ↦
    ((Ω * y.2.1 : ℝ) : ℂ) * coordDeriv 0 Φ y - ((y.2.1 : ℂ)⁻¹) * coordDeriv 2 Φ y
  have hJ0_d := ((coordDeriv_zero (J 0) t r θ).trans <| congrArg (fun f ↦ deriv f t) <|
    funext fun s : ℝ ↦ show J 0 (s, r, θ) = (r : ℂ) * (-(1 - (Ω : ℂ) ^ 2 * (r : ℂ) ^ 2) *
      coordDeriv 0 Ψ (s, r, θ) - (Ω : ℂ) * coordDeriv 2 Ψ (s, r, θ)) by
      dsimp only [J]; congr 1; simp [Fin.sum_univ_three, gursesInvMatrix_apply]; ring).trans
    ((((hasDerivAt_coord0 (hd 0)).const_mul _).sub
      ((hasDerivAt_coord0 (hd 2)).const_mul _)).const_mul (r : ℂ) |>.deriv)
  have hidC : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) r := by
    simpa using (hasDerivAt_id r).ofReal_comp
  have hJ1_d := ((coordDeriv_one (J 1) t r θ).trans <| congrArg (fun f ↦ deriv f r) <|
    funext fun s : ℝ ↦ show J 1 (t, s, θ) = (s : ℂ) * (coordDeriv 1 Ψ (t, s, θ) -
      (η : ℂ) * (s : ℂ) * Ψ (t, s, θ)) by
      dsimp only [J]; congr 1; simp [Fin.sum_univ_three, gursesInvMatrix_apply, mul_assoc]).trans
    (((hidC.mul ((hasDerivAt_coord1 (hd 1)).sub ((hidC.const_mul (η : ℂ)).mul (hasDerivAt_coord1
      (hΨ.differentiableAt two_ne_zero))))).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun s ↦ by simp only [Pi.mul_apply, Pi.sub_apply, mul_assoc])).deriv)
  have hJ2_d := ((coordDeriv_two (J 2) t r θ).trans <| congrArg (fun f ↦ deriv f θ) <|
    funext fun s : ℝ ↦ show J 2 (t, r, s) = (r : ℂ) * (-(Ω : ℂ) * coordDeriv 0 Ψ (t, r, s) +
      ((r : ℂ) ^ 2)⁻¹ * coordDeriv 2 Ψ (t, r, s)) by
      dsimp only [J]; congr 1; simp [Fin.sum_univ_three, gursesInvMatrix_apply]).trans
    ((((hasDerivAt_coord2 (hd 0)).const_mul _).add
      ((hasDerivAt_coord2 (hd 2)).const_mul _)).const_mul (r : ℂ) |>.deriv)
  have hL0 := (coordDeriv_zero (L Ψ) t r θ).trans ((((hasDerivAt_coord0 (hd 0)).const_mul
    ((Ω * r : ℝ) : ℂ)).sub ((hasDerivAt_coord0 (hd 2)).const_mul (r : ℂ)⁻¹)).deriv)
  have hL2 := (coordDeriv_two (L Ψ) t r θ).trans ((((hasDerivAt_coord2 (hd 0)).const_mul
    ((Ω * r : ℝ) : ℂ)).sub ((hasDerivAt_coord2 (hd 2)).const_mul (r : ℂ)⁻¹)).deriv)
  dsimp only [L] at hL0 hL2; rw [kgOscillatorOp_def]; dsimp only [id_eq]
  rw [Fin.sum_univ_three, hJ0_d, hJ1_d, hJ2_d]; simp only [gursesExpandedKGOp_def]
  rw [hL0, hL2, coordDeriv_comm hΨ 2 0]; simp [Fin.sum_univ_three, gursesInvMatrix_apply]
  field_simp [Complex.ofReal_ne_zero.mpr hr]; ring

/-! ### 3. Separation of Variables (Eqs. 9–11) -/
/-- Separated ansatz `Ψ(t, r, θ) = exp(i (ℓ θ - E t)) R(r) / √r` (Eq. 9). -/
def separatedWavefun (E ℓ : ℝ) (R : ℝ → ℂ) (x : ℝ × ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * ((ℓ : ℂ) * x.2.2 - (E : ℂ) * x.1)) *
    (R x.2.1 / (Real.sqrt x.2.1 : ℂ))
theorem separatedWavefun_def (E ℓ : ℝ) (R : ℝ → ℂ) (x : ℝ × ℝ × ℝ) :
    separatedWavefun E ℓ R x = Complex.exp (Complex.I * ((ℓ : ℂ) * x.2.2 - (E : ℂ) * x.1)) *
      (R x.2.1 / (Real.sqrt x.2.1 : ℂ)) := by dsimp [separatedWavefun]
@[simp] theorem separatedWavefun_apply (E ℓ : ℝ) (R : ℝ → ℂ) (t r θ : ℝ) :
    separatedWavefun E ℓ R (t, r, θ) = Complex.exp (Complex.I * ((ℓ : ℂ) * θ - (E : ℂ) * t)) *
      (R r / (Real.sqrt r : ℂ)) := by dsimp [separatedWavefun]

/-- Effective radial eigenvalue parameter `λ = E^2 - 2 Ω ℓ E - 2 η - m^2` (Eq. 11). -/
def kgLambda (E Ω ℓ η m : ℝ) : ℝ := E ^ 2 - 2 * Ω * ℓ * E - 2 * η - m ^ 2
theorem kgLambda_def (E Ω ℓ η m : ℝ) :
    kgLambda E Ω ℓ η m = E ^ 2 - 2 * Ω * ℓ * E - 2 * η - m ^ 2 := by dsimp [kgLambda]
/-- Effective squared oscillator frequency `ω̃^2 = Ω^2 E^2 + η^2` (Eq. 11). -/
def kgTildeOmegaSq (Ω E η : ℝ) : ℝ := Ω ^ 2 * E ^ 2 + η ^ 2
theorem kgTildeOmegaSq_def (Ω E η : ℝ) :
    kgTildeOmegaSq Ω E η = Ω ^ 2 * E ^ 2 + η ^ 2 := by dsimp [kgTildeOmegaSq]

/-- Complex radial Schrödinger-like KG-oscillator operator (Eq. 10). -/
def radialKgOp (lam ωTildeSq ℓ m : ℝ) (S : ℝ → ℝ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv (deriv R) r + ((lam - (ℓ ^ 2 - 1 / 4) / r ^ 2 - ωTildeSq * r ^ 2 -
    2 * m * S r - S r ^ 2 : ℝ) : ℂ) * R r
theorem radialKgOp_def (lam ωTildeSq ℓ m : ℝ) (S : ℝ → ℝ) (R : ℝ → ℂ) (r : ℝ) :
    radialKgOp lam ωTildeSq ℓ m S R r = deriv (deriv R) r + ((lam - (ℓ ^ 2 - 1 / 4) / r ^ 2 -
      ωTildeSq * r ^ 2 - 2 * m * S r - S r ^ 2 : ℝ) : ℂ) * R r := by dsimp [radialKgOp]
/-- Real radial Schrödinger-like KG-oscillator operator (Eq. 10). -/
def radialKgOpReal (lam ωTildeSq ℓ m : ℝ) (S : ℝ → ℝ) (R : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv R) r +
    (lam - (ℓ ^ 2 - 1 / 4) / r ^ 2 - ωTildeSq * r ^ 2 - 2 * m * S r - S r ^ 2) * R r
theorem radialKgOpReal_def (lam ωTildeSq ℓ m : ℝ) (S : ℝ → ℝ) (R : ℝ → ℝ) (r : ℝ) :
    radialKgOpReal lam ωTildeSq ℓ m S R r = deriv (deriv R) r + (lam - (ℓ ^ 2 - 1 / 4) / r ^ 2 -
      ωTildeSq * r ^ 2 - 2 * m * S r - S r ^ 2) * R r := by dsimp [radialKgOpReal]

private lemma deriv_ofReal_comp (f : ℝ → ℝ) (r : ℝ) :
    deriv (fun s : ℝ ↦ (f s : ℂ)) r = ((deriv f r : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f r
  · exact hf.hasDerivAt.ofReal_comp.deriv
  · rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt
      fun hc ↦ hf <| by simpa [Function.comp_def] using Complex.reCLM.differentiableAt.comp r hc]
    simp

/-- Bridge between the complex and real radial KG-oscillator operators for real radial `R`. -/
theorem radialKgOp_ofReal (lam ωTildeSq ℓ m : ℝ) (S : ℝ → ℝ) (R : ℝ → ℝ) (r : ℝ) :
    radialKgOp lam ωTildeSq ℓ m S (fun s ↦ (R s : ℂ)) r =
      (radialKgOpReal lam ωTildeSq ℓ m S R r : ℂ) := by
  rw [radialKgOp_def, radialKgOpReal_def,
    show deriv (fun s : ℝ ↦ (R s : ℂ)) = fun s : ℝ ↦ ((deriv R s : ℝ) : ℂ) from
      funext (deriv_ofReal_comp R), deriv_ofReal_comp]; push_cast; rfl

/-- Regularity transfer: if `R` is `C^2` at `x.2.1 > 0`, `separatedWavefun E ℓ R` is `C^2`. -/
theorem contDiffAt_separatedWavefun {E ℓ : ℝ} {R : ℝ → ℂ} {x : ℝ × ℝ × ℝ}
    (hr : 0 < x.2.1) (hR : ContDiffAt ℝ 2 R x.2.1) :
    ContDiffAt ℝ 2 (separatedWavefun E ℓ R) x := by
  have hexp : ContDiff ℝ 2 (fun y : ℝ × ℝ × ℝ ↦
      Complex.exp (Complex.I * ((ℓ : ℂ) * y.2.2 - (E : ℂ) * y.1))) :=
    (Complex.contDiff_exp (𝕜 := ℝ) (n := 2)).comp <| contDiff_const.mul ((contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd))).sub
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)))
  have hsqrt : ContDiffAt ℝ 2 (fun y : ℝ × ℝ × ℝ ↦ (Real.sqrt y.2.1 : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((ContDiffAt.sqrt contDiffAt_id hr.ne').comp x (contDiff_fst.comp contDiff_snd).contDiffAt)
  have h2 : ContDiffAt ℝ 2 (fun y : ℝ × ℝ × ℝ ↦ R y.2.1 * (Real.sqrt y.2.1 : ℂ)⁻¹) x :=
    (hR.comp x (contDiff_fst.comp contDiff_snd).contDiffAt).mul
      (hsqrt.inv (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'))
  exact hexp.contDiffAt.mul (by simpa only [div_eq_mul_inv] using h2)

private lemma deriv_cexp_linear (a b c : ℂ) (t : ℝ) :
    deriv (fun s : ℝ ↦ Complex.exp (Complex.I * (a * s + b)) * c) t =
      (Complex.I * a) * (Complex.exp (Complex.I * (a * t + b)) * c) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Complex.I * (a * s + b)) (Complex.I * a) t := by
    simpa using (((hasDerivAt_id t).ofReal_comp.const_mul a).add_const b).const_mul Complex.I
  simpa [mul_assoc, mul_comm, mul_left_comm] using (hd.cexp.mul_const c).deriv
private lemma coordDeriv0_separatedWavefun (E ℓ : ℝ) (R : ℝ → ℂ) (x : ℝ × ℝ × ℝ) :
    coordDeriv 0 (separatedWavefun E ℓ R) x =
      (-Complex.I * (E : ℂ)) * separatedWavefun E ℓ R x := by
  rcases x with ⟨t, r, θ⟩; rw [coordDeriv_zero]
  simpa [separatedWavefun_apply, sub_eq_add_neg, neg_mul, mul_neg, add_comm] using
    deriv_cexp_linear (-(E : ℂ)) ((ℓ : ℂ) * θ) (R r / (Real.sqrt r : ℂ)) t
private lemma coordDeriv2_separatedWavefun (E ℓ : ℝ) (R : ℝ → ℂ) (x : ℝ × ℝ × ℝ) :
    coordDeriv 2 (separatedWavefun E ℓ R) x =
      (Complex.I * (ℓ : ℂ)) * separatedWavefun E ℓ R x := by
  rcases x with ⟨t, r, θ⟩; rw [coordDeriv_two]
  simpa [separatedWavefun_apply, sub_eq_add_neg] using
    deriv_cexp_linear (ℓ : ℂ) (-((E : ℂ) * t)) (R r / (Real.sqrt r : ℂ)) θ

/-- Explicit separation identity for `gursesExpandedKGOp` on `separatedWavefun` (Eqs. 10–11). -/
theorem gursesExpandedKGOp_separatedWavefun (Ω η m E ℓ : ℝ) (S : ℝ → ℝ)
    {R : ℝ → ℂ} {x : ℝ × ℝ × ℝ} (hr : 0 < x.2.1) (hR : ContDiffAt ℝ 2 R x.2.1) :
    gursesExpandedKGOp Ω η m S (separatedWavefun E ℓ R) x =
      (Complex.exp (Complex.I * ((ℓ : ℂ) * x.2.2 - (E : ℂ) * x.1)) / (Real.sqrt x.2.1 : ℂ)) *
        radialKgOp (kgLambda E Ω ℓ η m) (kgTildeOmegaSq Ω E η) ℓ m S R x.2.1 := by
  rcases x with ⟨t, r, θ⟩; dsimp only at hr hR
  let Φ : ℂ := Complex.exp (Complex.I * ((ℓ : ℂ) * θ - (E : ℂ) * t))
  let ψ : ℝ → ℂ := fun s ↦ R s / (Real.sqrt s : ℂ); let S' := separatedWavefun E ℓ R
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsqrt_ne : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  have hc00 : coordDeriv 0 (coordDeriv 0 S') (t, r, θ) = -(E : ℂ) ^ 2 * S' (t, r, θ) := by
    rw [show coordDeriv 0 S' = fun y ↦ (-Complex.I * (E : ℂ)) * S' y from
        funext (coordDeriv0_separatedWavefun E ℓ R), coordDeriv_zero, deriv_const_mul_field,
      ← coordDeriv_zero, coordDeriv0_separatedWavefun]
    linear_combination (E : ℂ) ^ 2 * S' (t, r, θ) * Complex.I_mul_I
  let L : ((ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ) → ℂ := fun F y ↦
    ((Ω * y.2.1 : ℝ) : ℂ) * coordDeriv 0 F y - ((y.2.1 : ℂ)⁻¹) * coordDeriv 2 F y
  have hLL : L (L S') (t, r, θ) =
      (-(((Ω * r : ℝ) : ℂ) * (E : ℂ) + (r : ℂ)⁻¹ * (ℓ : ℂ)) ^ 2) * S' (t, r, θ) := by
    let α : ℂ := -Complex.I * (((Ω * r : ℝ) : ℂ) * (E : ℂ) + (r : ℂ)⁻¹ * (ℓ : ℂ))
    have hL_eval : ∀ y : ℝ × ℝ × ℝ, L S' y = (-Complex.I *
        (((Ω * y.2.1 : ℝ) : ℂ) * (E : ℂ) + (y.2.1 : ℂ)⁻¹ * (ℓ : ℂ))) * S' y := fun y ↦ by
      simp only [L, S', coordDeriv0_separatedWavefun, coordDeriv2_separatedWavefun]; ring
    dsimp only [L]; rw [coordDeriv_zero, show (fun s ↦ L S' (s, r, θ)) = fun s ↦ α * S' (s, r, θ)
        from funext fun s ↦ hL_eval (s, r, θ), coordDeriv_two, show (fun s ↦ L S' (t, r, s)) =
        fun s ↦ α * S' (t, r, s) from funext fun s ↦ hL_eval (t, r, s), deriv_const_mul_field,
      deriv_const_mul_field, ← coordDeriv_zero, ← coordDeriv_two, coordDeriv0_separatedWavefun,
      coordDeriv2_separatedWavefun]
    linear_combination (((Ω * r : ℝ) : ℂ) * (E : ℂ) + (r : ℂ)⁻¹ * (ℓ : ℂ)) ^ 2 *
      S' (t, r, θ) * Complex.I_mul_I
  have hψ_deriv : deriv ψ =ᶠ[𝓝 r]
      fun s ↦ (deriv R s - R s / (2 * (s : ℂ))) / (Real.sqrt s : ℂ) := by
    filter_upwards [hR.eventually (by norm_num), Ioi_mem_nhds hr] with s hc2 (hs : 0 < s)
    have hsn : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
    rw [show ψ = R / fun u ↦ (Real.sqrt u : ℂ) from rfl, ((hc2.differentiableAt two_ne_zero
      ).hasDerivAt.div (Real.hasDerivAt_sqrt hs.ne').ofReal_comp hsn).deriv]
    push_cast; field_simp [hsn, Complex.ofReal_ne_zero.mpr hs.ne']
    rw [show (Real.sqrt s : ℂ) ^ 2 = (s : ℂ) from mod_cast Real.sq_sqrt hs.le]; ring
  have hψ_2 : deriv (deriv ψ) r = (deriv (deriv R) r - deriv R r / (r : ℂ) +
      3 * R r / (4 * (r : ℂ) ^ 2)) / (Real.sqrt r : ℂ) := by
    rw [hψ_deriv.deriv_eq.trans ((((hR.derivWithin (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasDerivAt.sub ((hR.differentiableAt two_ne_zero).hasDerivAt.div
      ((hasDerivAt_id r).ofReal_comp.const_mul (2 : ℂ)) (mul_ne_zero two_ne_zero hrC))).div
      (Real.hasDerivAt_sqrt hr.ne').ofReal_comp hsqrt_ne).deriv]
    dsimp only [Pi.sub_apply, Pi.div_apply, id_eq]; push_cast; field_simp [hrC, hsqrt_ne]
    rw [show (Real.sqrt r : ℂ) ^ 2 = (r : ℂ) from mod_cast Real.sq_sqrt hr.le]; ring
  have hc1 : coordDeriv 1 S' (t, r, θ) = Φ * deriv ψ r :=
    (coordDeriv_one S' t r θ).trans (deriv_const_mul_field (v := ψ) Φ)
  have hc11 : coordDeriv 1 (coordDeriv 1 S') (t, r, θ) = Φ * deriv (deriv ψ) r :=
    (coordDeriv_one _ t r θ).trans <| (congrArg (fun f ↦ deriv f r) <| funext fun s ↦
      (coordDeriv_one S' t s θ).trans (deriv_const_mul_field (v := ψ) Φ)).trans
      (deriv_const_mul_field (v := deriv ψ) Φ)
  dsimp only [S'] at hc00 hLL hc11 hc1; dsimp only [L] at hLL; rw [gursesExpandedKGOp_def]
  dsimp only; rw [hc00, hLL, hc11, hc1, hψ_deriv.eq_of_nhds, hψ_2]
  simp only [separatedWavefun_apply, radialKgOp_def, kgLambda_def, kgTildeOmegaSq_def]
  change _ = (Φ / (Real.sqrt r : ℂ)) * _; push_cast; field_simp [hrC, hsqrt_ne]; ring

/-- **Separation equivalence**: for `0 < x.2.1` and `ContDiffAt ℝ 2 R x.2.1`, the 3D covariant
KG-oscillator PDE on `separatedWavefun E ℓ R` holds iff the radial ODE `radialKgOp ... = 0`. -/
theorem gursesKgOscillator_separated_iff (Ω η m E ℓ : ℝ) (S : ℝ → ℝ)
    {R : ℝ → ℂ} {x : ℝ × ℝ × ℝ} (hr : 0 < x.2.1) (hR : ContDiffAt ℝ 2 R x.2.1) :
    kgOscillatorOp (gursesInvMatrix Ω) id gursesChi η (separatedWavefun E ℓ R) x -
        ((m + S x.2.1 : ℝ) : ℂ) ^ 2 * separatedWavefun E ℓ R x = 0 ↔
      radialKgOp (kgLambda E Ω ℓ η m) (kgTildeOmegaSq Ω E η) ℓ m S R x.2.1 = 0 := by
  rw [gursesKgOscillator_eq_expanded Ω η m S (contDiffAt_separatedWavefun hr hR) hr.ne',
    gursesExpandedKGOp_separatedWavefun Ω η m E ℓ S hr hR]
  exact mul_eq_zero_iff_left <| div_ne_zero (Complex.exp_ne_zero _)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne')

/-! ### 4. Unconfined Harmonic Oscillator Exact Solutions (Eqs. 12–13) -/
/-- Exact radial harmonic-oscillator eigenvalue `λ_{n_r, ℓ} = 2 ω̃ (2 n_r + |ℓ| + 1)` (Eq. 12). -/
def radialHOEigenvalue (ωTilde ℓ : ℝ) (n_r : ℕ) : ℝ := 2 * ωTilde * (2 * (n_r : ℝ) + |ℓ| + 1)
theorem radialHOEigenvalue_def (ωTilde ℓ : ℝ) (n_r : ℕ) :
    radialHOEigenvalue ωTilde ℓ n_r = 2 * ωTilde * (2 * (n_r : ℝ) + |ℓ| + 1) := by
  dsimp [radialHOEigenvalue]

/-- Exact radial eigenfunction `R(r) = r^{|ℓ| + 1/2} exp(-ω̃ r^2 / 2) L_{n_r}^{(|ℓ|)}(ω̃ r^2)`
(Eq. 13). -/
def radialHOEigenfun (ωTilde ℓ : ℝ) (n_r : ℕ) (r : ℝ) : ℝ :=
  r ^ (|ℓ| + 1 / 2) * Real.exp (-ωTilde * r ^ 2 / 2) *
    Polynomial.eval (ωTilde * r ^ 2) (Polynomial.genLaguerre ℝ |ℓ| n_r)
theorem radialHOEigenfun_def (ωTilde ℓ : ℝ) (n_r : ℕ) (r : ℝ) :
    radialHOEigenfun ωTilde ℓ n_r r = r ^ (|ℓ| + 1 / 2) * Real.exp (-ωTilde * r ^ 2 / 2) *
      Polynomial.eval (ωTilde * r ^ 2) (Polynomial.genLaguerre ℝ |ℓ| n_r) := by
  dsimp [radialHOEigenfun]

/-- Reduced radial wave function `ψ(r) = r^{|ℓ|} exp(-ω̃ r^2 / 2) L_{n_r}^{(|ℓ|)}(ω̃ r^2)`
(Eq. 13). -/
def radialHOWavefun (ωTilde ℓ : ℝ) (n_r : ℕ) (r : ℝ) : ℝ :=
  r ^ |ℓ| * Real.exp (-ωTilde * r ^ 2 / 2) *
    Polynomial.eval (ωTilde * r ^ 2) (Polynomial.genLaguerre ℝ |ℓ| n_r)
theorem radialHOWavefun_def (ωTilde ℓ : ℝ) (n_r : ℕ) (r : ℝ) :
    radialHOWavefun ωTilde ℓ n_r r = r ^ |ℓ| * Real.exp (-ωTilde * r ^ 2 / 2) *
      Polynomial.eval (ωTilde * r ^ 2) (Polynomial.genLaguerre ℝ |ℓ| n_r) := by
  dsimp [radialHOWavefun]

/-- Ratio relation `R(r) / √r = ψ(r)` for `0 < r` (Eqs. 9 and 13). -/
theorem radialHOEigenfun_div_sqrt (ωTilde ℓ : ℝ) (n_r : ℕ) {r : ℝ} (hr : 0 < r) :
    radialHOEigenfun ωTilde ℓ n_r r / Real.sqrt r = radialHOWavefun ωTilde ℓ n_r r := by
  rw [radialHOEigenfun_def, radialHOWavefun_def, Real.sqrt_eq_rpow, ← show r ^ (|ℓ| + 1 / 2) /
    r ^ (1 / 2 : ℝ) = r ^ |ℓ| by rw [← Real.rpow_sub hr, add_sub_cancel_right]]; ring

/-- Smoothness of `radialHOEigenfun` on `(0, ∞)`. -/
theorem contDiffAt_radialHOEigenfun (ωTilde ℓ : ℝ) (n_r : ℕ) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 (radialHOEigenfun ωTilde ℓ n_r) r := by
  have hp : ContDiff ℝ 2 (fun x : ℝ ↦ (Polynomial.genLaguerre ℝ |ℓ| n_r).eval x) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using
      (Polynomial.genLaguerre ℝ |ℓ| n_r).contDiff_aeval (𝕜 := ℝ) 2
  exact ((Real.contDiffAt_rpow_const_of_ne hr.ne').mul (Real.contDiff_exp.contDiffAt.comp r
    ((contDiffAt_const.mul (contDiffAt_id.pow 2)).div_const 2))).mul
    (hp.contDiffAt.comp r (contDiffAt_const.mul (contDiffAt_id.pow 2)))

private lemma hasDerivAt_poly_mul_sq (P : Polynomial ℝ) (ωTilde r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ P.eval (ωTilde * s ^ 2))
      (2 * ωTilde * r * P.derivative.eval (ωTilde * r ^ 2)) r := by
  have ha : HasDerivAt (fun s : ℝ ↦ ωTilde * s ^ 2) (2 * ωTilde * r) r :=
    ((hasDerivAt_pow 2 r).const_mul ωTilde).congr_deriv (by simp [Nat.cast_ofNat]; ring)
  exact ((Polynomial.hasDerivAt P (ωTilde * r ^ 2)).comp r ha).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_radialHOEigenfun_pieces (ωTilde ℓ : ℝ) (n_r : ℕ) {r : ℝ} (hr : 0 < r) :
    let L := Polynomial.genLaguerre ℝ |ℓ| n_r
    HasDerivAt (fun s : ℝ ↦ s ^ (|ℓ| + 1 / 2)) ((|ℓ| + 1 / 2) * r ^ (|ℓ| + 1 / 2 - 1)) r ∧
    HasDerivAt (fun s : ℝ ↦ Real.exp (-ωTilde * s ^ 2 / 2))
      (-ωTilde * r * Real.exp (-ωTilde * r ^ 2 / 2)) r ∧
    HasDerivAt (fun s : ℝ ↦ L.eval (ωTilde * s ^ 2))
      (2 * ωTilde * r * L.derivative.eval (ωTilde * r ^ 2)) r :=
  ⟨by simpa using Real.hasDerivAt_rpow_const (p := |ℓ| + 1 / 2) (Or.inl hr.ne'),
   (((hasDerivAt_pow 2 r).const_mul (-ωTilde)).div_const 2).exp.congr_deriv (by simp; ring),
   hasDerivAt_poly_mul_sq _ ωTilde r⟩

/-- **Exact radial harmonic oscillator ODE** (Eq. 12): for `0 < r`, `radialHOEigenfun ω̃ ℓ n_r`
solves `radialKgOpReal` with eigenvalue `radialHOEigenvalue ω̃ ℓ n_r`. -/
theorem radialHOEigenfun_ode (ωTilde ℓ m : ℝ) (n_r : ℕ) {r : ℝ} (hr : 0 < r) :
    radialKgOpReal (radialHOEigenvalue ωTilde ℓ n_r) (ωTilde ^ 2) ℓ m (fun _ ↦ 0)
      (radialHOEigenfun ωTilde ℓ n_r) r = 0 := by
  let L := Polynomial.genLaguerre ℝ |ℓ| n_r
  let g : ℝ → ℝ := fun s ↦ ((|ℓ| + 1 / 2) / s - ωTilde * s) * L.eval (ωTilde * s ^ 2) +
    2 * ωTilde * s * L.derivative.eval (ωTilde * s ^ 2)
  have hev : deriv (radialHOEigenfun ωTilde ℓ n_r) =ᶠ[𝓝 r]
      fun s ↦ s ^ (|ℓ| + 1 / 2) * Real.exp (-ωTilde * s ^ 2 / 2) * g s := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    obtain ⟨hp, he, hq⟩ := hasDerivAt_radialHOEigenfun_pieces ωTilde ℓ n_r hs
    exact (((hp.mul he).mul hq).congr_deriv (by
      rw [Real.rpow_sub hs, Real.rpow_one]; dsimp only [g, Pi.mul_apply]
      field_simp [hs.ne']; ring)).deriv
  obtain ⟨hpow, hexp, hL⟩ := hasDerivAt_radialHOEigenfun_pieces ωTilde ℓ n_r hr
  have hc : HasDerivAt (fun s : ℝ ↦ (|ℓ| + 1 / 2) / s - ωTilde * s)
      (-(|ℓ| + 1 / 2) / r ^ 2 - ωTilde) r :=
    (((hasDerivAt_const r (|ℓ| + 1 / 2)).div (hasDerivAt_id r) hr.ne').sub
      ((hasDerivAt_id r).const_mul ωTilde)).congr_deriv (by dsimp; ring)
  have hg := (hc.mul hL).add (((hasDerivAt_id r).const_mul (2 * ωTilde)).congr_deriv
    (mul_one _) |>.mul (hasDerivAt_poly_mul_sq L.derivative ωTilde r))
  have hR2 := hev.deriv_eq.trans ((hpow.mul hexp).mul hg).deriv
  have hode := congrArg (Polynomial.eval (ωTilde * r ^ 2)) (Polynomial.genLaguerre_ode ℝ |ℓ| n_r)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero] at hode
  rw [radialKgOpReal_def, radialHOEigenvalue_def, hR2, radialHOEigenfun_def,
    Real.rpow_sub hr, Real.rpow_one]; dsimp only [g, Pi.mul_apply, Pi.add_apply, id_eq]
  set P := r ^ (|ℓ| + 1 / 2); set E := Real.exp (-ωTilde * r ^ 2 / 2)
  set y0 := L.eval (ωTilde * r ^ 2); set y1 := L.derivative.eval (ωTilde * r ^ 2)
  set y2 := L.derivative.derivative.eval (ωTilde * r ^ 2); field_simp [hr.ne']
  linear_combination (64 * ωTilde * r ^ 2 * P * E) * hode + (16 * P * E * y0) * (sq_abs ℓ)

private lemma const_mul_sq_aux {ωTilde : ℝ} (hω : 0 < ωTilde) :
    (fun r : ℝ ↦ ωTilde * r ^ 2) '' Set.Ioi 0 = Set.Ioi 0 ∧
      Set.InjOn (fun r : ℝ ↦ ωTilde * r ^ 2) (Set.Ioi 0) ∧
      ∀ r : ℝ, HasDerivWithinAt (fun s : ℝ ↦ ωTilde * s ^ 2) (2 * ωTilde * r) (Set.Ioi 0) r :=
  ⟨Set.ext fun x ↦ ⟨fun ⟨_, hr, h⟩ ↦ h ▸ mul_pos hω (sq_pos_of_pos hr), fun hx ↦
    ⟨Real.sqrt (x / ωTilde), Real.sqrt_pos.mpr (div_pos hx hω), by
      dsimp only; rw [Real.sq_sqrt (div_pos hx hω).le, mul_div_cancel₀ _ hω.ne']⟩⟩,
   fun _ h1 _ h2 he ↦ (sq_eq_sq₀ h1.le h2.le).mp (mul_left_cancel₀ hω.ne' he),
   fun r ↦ (((hasDerivAt_pow 2 r).const_mul ωTilde).hasDerivWithinAt).congr_deriv (by simp; ring)⟩
private lemma integrableOn_Ioi_iff_const_mul_sq {ωTilde : ℝ} (hω : 0 < ωTilde) (F : ℝ → ℝ) :
    IntegrableOn F (Set.Ioi 0) ↔
      IntegrableOn (fun r : ℝ ↦ (2 * ωTilde * r) * F (ωTilde * r ^ 2)) (Set.Ioi 0) := by
  obtain ⟨him, hinj, hder⟩ := const_mul_sq_aux hω
  conv_lhs => rw [← him, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi (fun r _ ↦ hder r) hinj F]
  exact integrableOn_congr_fun (fun r (hr : 0 < r) ↦ by
    rw [smul_eq_mul, abs_of_pos (mul_pos (mul_pos two_pos hω) hr)]) measurableSet_Ioi
private lemma integral_Ioi_const_mul_sq {ωTilde : ℝ} (hω : 0 < ωTilde) (F : ℝ → ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), F x =
      ∫ r in Set.Ioi (0 : ℝ), (2 * ωTilde * r) * F (ωTilde * r ^ 2) := by
  obtain ⟨him, hinj, hder⟩ := const_mul_sq_aux hω
  conv_lhs => rw [← him, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi (fun r _ ↦ hder r) hinj F]
  exact setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
    rw [smul_eq_mul, abs_of_pos (mul_pos (mul_pos two_pos hω) hr)]

private lemma radialHOEigenfun_mul_eq {ωTilde : ℝ} (hω : 0 < ωTilde) (ℓ : ℝ) (k n : ℕ) {r : ℝ}
    (hr : 0 < r) :
    radialHOEigenfun ωTilde ℓ k r * radialHOEigenfun ωTilde ℓ n r =
      (2 * ωTilde ^ (|ℓ| + 1))⁻¹ * ((2 * ωTilde * r) *
        ((Polynomial.genLaguerre ℝ |ℓ| k).eval (ωTilde * r ^ 2) *
          (Polynomial.genLaguerre ℝ |ℓ| n).eval (ωTilde * r ^ 2) *
          ((ωTilde * r ^ 2) ^ |ℓ| * Real.exp (-(ωTilde * r ^ 2))))) := by
  have hr_pow : r ^ (|ℓ| + 1 / 2) * r ^ (|ℓ| + 1 / 2) = r * (r ^ 2) ^ |ℓ| := by
    rw [← Real.rpow_add hr, show |ℓ| + 1 / 2 + (|ℓ| + 1 / 2) = 1 + 2 * |ℓ| by ring,
      Real.rpow_add hr, Real.rpow_one, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; norm_num
  have hexp : Real.exp (-ωTilde * r ^ 2 / 2) * Real.exp (-ωTilde * r ^ 2 / 2) =
      Real.exp (-(ωTilde * r ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
  rw [radialHOEigenfun_def, radialHOEigenfun_def, Real.mul_rpow hω.le (sq_nonneg r),
    Real.rpow_add hω, Real.rpow_one]
  calc _ = (r ^ (|ℓ| + 1 / 2) * r ^ (|ℓ| + 1 / 2)) * (Real.exp (-ωTilde * r ^ 2 / 2) *
        Real.exp (-ωTilde * r ^ 2 / 2)) * ((Polynomial.genLaguerre ℝ |ℓ| k).eval
        (ωTilde * r ^ 2) * (Polynomial.genLaguerre ℝ |ℓ| n).eval (ωTilde * r ^ 2)) := by ring
    _ = _ := by rw [hr_pow, hexp]; field_simp [hω.ne', (Real.rpow_pos_of_pos hω _).ne']

/-- Integrability of `radialHOEigenfun ω̃ ℓ k * radialHOEigenfun ω̃ ℓ n` on `(0, ∞)`. -/
theorem integrableOn_radialHOEigenfun_mul {ωTilde : ℝ} (hω : 0 < ωTilde) (ℓ : ℝ) (k n : ℕ) :
    IntegrableOn (fun r : ℝ ↦ radialHOEigenfun ωTilde ℓ k r * radialHOEigenfun ωTilde ℓ n r)
      (Set.Ioi 0) := by
  let G : ℝ → ℝ := fun x ↦ (Polynomial.genLaguerre ℝ |ℓ| k).eval x *
    (Polynomial.genLaguerre ℝ |ℓ| n).eval x * (x ^ |ℓ| * Real.exp (-x))
  have hG : IntegrableOn G (Set.Ioi 0) := (Polynomial.integrableOn_poly_mul_laguerreWeight
    (by linarith [abs_nonneg ℓ] : -1 < |ℓ|) (Polynomial.genLaguerre ℝ |ℓ| k *
      Polynomial.genLaguerre ℝ |ℓ| n)).congr_fun
    (fun x _ ↦ by dsimp only [G]; rw [Polynomial.eval_mul]) measurableSet_Ioi
  rw [integrableOn_Ioi_iff_const_mul_sq hω G] at hG
  exact IntegrableOn.congr_fun (hG.const_mul (2 * ωTilde ^ (|ℓ| + 1))⁻¹)
    (fun r hr ↦ (radialHOEigenfun_mul_eq hω ℓ k n hr).symm) measurableSet_Ioi

/-- **Exact orthogonality and squared `L²` norm** of `radialHOEigenfun` on `(0, ∞)`. -/
theorem integral_radialHOEigenfun_mul {ωTilde : ℝ} (hω : 0 < ωTilde) (ℓ : ℝ) (k n : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), radialHOEigenfun ωTilde ℓ k r * radialHOEigenfun ωTilde ℓ n r =
      if k = n then Real.Gamma (|ℓ| + n + 1) / (2 * ωTilde ^ (|ℓ| + 1) * (n ! : ℝ)) else 0 := by
  let G : ℝ → ℝ := fun x ↦ (Polynomial.genLaguerre ℝ |ℓ| k).eval x *
    (Polynomial.genLaguerre ℝ |ℓ| n).eval x * (x ^ |ℓ| * Real.exp (-x))
  have heq : ∫ r in Set.Ioi (0 : ℝ),
      radialHOEigenfun ωTilde ℓ k r * radialHOEigenfun ωTilde ℓ n r =
      (2 * ωTilde ^ (|ℓ| + 1))⁻¹ * ∫ x in Set.Ioi (0 : ℝ), G x := by
    rw [integral_Ioi_const_mul_sq hω G, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ radialHOEigenfun_mul_eq hω ℓ k n hr
  rw [heq, Polynomial.integral_genLaguerre_mul (by linarith [abs_nonneg ℓ] : -1 < |ℓ|) k n]
  split_ifs with hkn <;> [ring; simp]

private lemma integral_sq_pos_of_continuousOn {R : ℝ → ℝ}
    (hR_cont : ContinuousOn R (Set.Ioi 0)) (hR_l2 : IntegrableOn (fun r ↦ R r ^ 2) (Set.Ioi 0))
    (hR_ne : ∃ r ∈ Set.Ioi (0 : ℝ), R r ≠ 0) : 0 < ∫ r in Set.Ioi (0 : ℝ), R r ^ 2 := by
  obtain ⟨r₀, hr₀, hne⟩ := hR_ne
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem (((hR_cont.continuousAt
    (Ioi_mem_nhds hr₀)).pow 2).eventually (lt_mem_nhds (sq_pos_of_ne_zero hne)))
    (Ioi_mem_nhds hr₀)
  refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall
    fun r ↦ sq_nonneg (R r)) hR_l2).mpr (lt_of_lt_of_le (by rw [Real.volume_Ioo]; simp [hδ])
    (measure_mono (s := Set.Ioo (r₀ - δ) (r₀ + δ)) fun r hr ↦ ?_))
  have hb : r ∈ {r : ℝ | 0 < R r ^ 2} ∩ Set.Ioi 0 := hball <| Metric.mem_ball.mpr
    (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  exact ⟨hb.1.ne', hb.2⟩

private lemma l2_orthogonal_of_wronskian {ωTilde : ℝ} (hω : 0 < ωTilde) (ℓ m lam : ℝ)
    {R : ℝ → ℝ} (hR_smooth : ∀ r ∈ Set.Ioi (0 : ℝ), ContDiffAt ℝ 2 R r)
    (hR_ode : ∀ r ∈ Set.Ioi (0 : ℝ), radialKgOpReal lam (ωTilde ^ 2) ℓ m (fun _ ↦ 0) R r = 0)
    (hR_l2 : IntegrableOn (fun r : ℝ ↦ R r ^ 2) (Set.Ioi 0))
    (hW_zero : ∀ n : ℕ, Tendsto (fun r : ℝ ↦ deriv R r * radialHOEigenfun ωTilde ℓ n r -
      R r * deriv (radialHOEigenfun ωTilde ℓ n) r) (𝓝[>] 0) (𝓝 0))
    (hW_top : ∀ n : ℕ, Tendsto (fun r : ℝ ↦ deriv R r * radialHOEigenfun ωTilde ℓ n r -
      R r * deriv (radialHOEigenfun ωTilde ℓ n) r) atTop (𝓝 0))
    (hnot : ∀ n : ℕ, lam ≠ radialHOEigenvalue ωTilde ℓ n) (n : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), R r * radialHOEigenfun ωTilde ℓ n r = 0 := by
  let phi := radialHOEigenfun ωTilde ℓ n; let lamN := radialHOEigenvalue ωTilde ℓ n
  let W : ℝ → ℝ := fun r ↦ deriv R r * phi r - R r * deriv phi r
  let W' : ℝ → ℝ := fun r ↦ (lamN - lam) * (R r * phi r)
  have hW'_int : IntegrableOn W' (Set.Ioi 0) :=
    (((hR_l2.add (by simpa only [sq] using integrableOn_radialHOEigenfun_mul hω ℓ n n)).div_const
      2).mono' ((ContinuousOn.mul (fun r hr ↦ (hR_smooth r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (contDiffAt_radialHOEigenfun ωTilde ℓ n hr).continuousAt.continuousWithinAt
      )).aestronglyMeasurable measurableSet_Ioi) (Filter.Eventually.of_forall fun r ↦ by
      rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply, Pi.mul_apply, phi]
      nlinarith [sq_nonneg (|R r| - |phi r|), abs_mul (R r) (phi r), sq_abs (R r),
        sq_abs (phi r)])).const_mul _
  have hW_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt W (W' r) r := fun r hr ↦ by
    have hRc2 := hR_smooth r hr; have hpc2 := contDiffAt_radialHOEigenfun ωTilde ℓ n hr
    refine ((((hRc2.derivWithin (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasDerivAt.mul (hpc2.differentiableAt two_ne_zero).hasDerivAt).sub
      ((hRc2.differentiableAt two_ne_zero).hasDerivAt.mul ((hpc2.derivWithin (m := 1)
        (by norm_num)).differentiableAt one_ne_zero).hasDerivAt)).congr_deriv ?_
    have hodeR := hR_ode r hr; have hodep := radialHOEigenfun_ode ωTilde ℓ m n hr
    rw [radialKgOpReal_def] at hodeR hodep; linear_combination phi r * hodeR - R r * hodep
  let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹; let b : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hint_k : ∀ k : ℕ, ∫ r in Set.Ioi (0 : ℝ), (Set.Ioc (a k) (b k)).indicator W' r =
      W (b k) - W (a k) := fun k ↦ by
    have ha : 0 < a k := by dsimp only [a]; positivity
    have hab : a k ≤ b k := (inv_le_one_of_one_le₀ (by linarith)).trans (by dsimp [b]; linarith)
    have hsub : Set.Ioc (a k) (b k) ⊆ Set.Ioi 0 := fun r hr ↦ lt_trans ha hr.1
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
      ← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦ hW_deriv r (lt_of_lt_of_le ha
      (Set.uIcc_of_le hab ▸ hr).1)) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hW'_int.mono_set hsub))
  have htend_int : Tendsto (fun k : ℕ ↦ ∫ r in Set.Ioi (0 : ℝ),
      (Set.Ioc (a k) (b k)).indicator W' r) atTop (𝓝 (∫ r in Set.Ioi (0 : ℝ), W' r)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun r ↦ ‖W' r‖)
      (fun k ↦ hW'_int.aestronglyMeasurable.indicator measurableSet_Ioc) hW'_int.norm
      (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hr; obtain ⟨N₂, hN₂⟩ := exists_nat_gt r
    refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun k hk ↦ Set.indicator_of_mem
      (⟨lt_of_le_of_lt (inv_anti₀ (by positivity) (by exact_mod_cast (by omega : N₁ + 1 ≤ k + 1) :
        (N₁ : ℝ) + 1 ≤ (k : ℝ) + 1)) (by simpa [one_div] using hN₁), hN₂.le.trans
        (show (N₂ : ℝ) ≤ b k by dsimp [b]; exact_mod_cast (by omega : N₂ ≤ k + 1))⟩ :
        r ∈ Set.Ioc (a k) (b k)) _
  have htend_W : Tendsto (fun k : ℕ ↦ W (b k) - W (a k)) atTop (𝓝 0) := by
    simpa using ((hW_top n).comp (tendsto_atTop_add_const_right atTop 1
      tendsto_natCast_atTop_atTop)).sub ((hW_zero n).comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [a, ← one_div] using tendsto_one_div_add_atTop_nhds_zero_nat,
       Filter.Eventually.of_forall fun k ↦ show 0 < a k from by dsimp only [a]; positivity⟩))
  have hzero := tendsto_nhds_unique (by simpa only [hint_k] using htend_int) htend_W
  simp only [W', integral_const_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (hnot n).symm)

/-- **Spectral completeness of the unconfined radial harmonic oscillator** (Eq. 12): any
nontrivial `C^2` `L²(0, ∞)` solution of `radialKgOpReal lam (ω̃^2) ℓ m 0 R = 0` satisfying
vanishing Wronskian boundary limits against every `radialHOEigenfun ω̃ ℓ n` has eigenvalue
`lam = radialHOEigenvalue ω̃ ℓ n_r` for some `n_r : ℕ`. -/
theorem radialHOEigenvalue_eq_of_l2_solution {ωTilde : ℝ} (hω : 0 < ωTilde) (ℓ m lam : ℝ)
    {R : ℝ → ℝ} (hR_smooth : ∀ r ∈ Set.Ioi (0 : ℝ), ContDiffAt ℝ 2 R r)
    (hR_ode : ∀ r ∈ Set.Ioi (0 : ℝ), radialKgOpReal lam (ωTilde ^ 2) ℓ m (fun _ ↦ 0) R r = 0)
    (hR_l2 : IntegrableOn (fun r : ℝ ↦ R r ^ 2) (Set.Ioi 0))
    (hR_ne : ∃ r ∈ Set.Ioi (0 : ℝ), R r ≠ 0)
    (hW_zero : ∀ n : ℕ, Tendsto (fun r : ℝ ↦ deriv R r * radialHOEigenfun ωTilde ℓ n r -
      R r * deriv (radialHOEigenfun ωTilde ℓ n) r) (𝓝[>] 0) (𝓝 0))
    (hW_top : ∀ n : ℕ, Tendsto (fun r : ℝ ↦ deriv R r * radialHOEigenfun ωTilde ℓ n r -
      R r * deriv (radialHOEigenfun ωTilde ℓ n) r) atTop (𝓝 0)) :
    ∃ n_r : ℕ, lam = radialHOEigenvalue ωTilde ℓ n_r := by
  by_contra hnot; push Not at hnot
  have horth := l2_orthogonal_of_wronskian hω ℓ m lam hR_smooth hR_ode hR_l2 hW_zero hW_top hnot
  have hR_cont : ContinuousOn R (Set.Ioi 0) := fun r hr ↦
    (hR_smooth r hr).continuousAt.continuousWithinAt
  let μ : Measure ℝ := gammaMeasure (|ℓ| + 1) 1; have hα : 0 < |ℓ| + 1 := by positivity
  let g : ℝ → ℝ :=
    fun x ↦ R (Real.sqrt (x / ωTilde)) * x ^ (-(|ℓ| / 2 + 1 / 4)) * Real.exp (x / 2)
  have hg_val : ∀ r : ℝ, 0 < r → g (ωTilde * r ^ 2) = R r * (ωTilde * r ^ 2) ^
      (-(|ℓ| / 2 + 1 / 4)) * Real.exp (ωTilde * r ^ 2 / 2) := fun r hr ↦ by
    dsimp only [g]; rw [mul_div_cancel_left₀ _ hω.ne', Real.sqrt_sq hr.le]
  have hg_aesm : AEStronglyMeasurable g μ := by
    rw [← (Measure.restrict_eq_self_of_ae_mem
      (TauCeti.Probability.ae_pos_gammaMeasure (|ℓ| + 1) 1) : μ.restrict (Set.Ioi 0) = μ)]
    exact (((hR_cont.comp (s := Set.Ioi 0) (t := Set.Ioi 0) ((continuous_id.div_const
      ωTilde).sqrt.continuousOn.mono (Set.subset_univ _)) fun x (hx : 0 < x) ↦
      Real.sqrt_pos.mpr (div_pos hx hω)).mul (continuousOn_id.rpow_const fun x (hx : 0 < x) ↦
      Or.inl hx.ne')).mul (Real.continuous_exp.comp
      (continuous_id.div_const 2)).continuousOn).aestronglyMeasurable measurableSet_Ioi
  have hsq_r : ∀ r ∈ Set.Ioi (0 : ℝ), (2 * ωTilde * r) * ((1 ^ (|ℓ| + 1) / Real.Gamma (|ℓ| + 1) *
      (ωTilde * r ^ 2) ^ (|ℓ| + 1 - 1) * Real.exp (-(1 * (ωTilde * r ^ 2)))) *
      g (ωTilde * r ^ 2) ^ 2) = (2 * Real.sqrt ωTilde / Real.Gamma (|ℓ| + 1)) * R r ^ 2 := by
    intro r (hr : 0 < r); set u := ωTilde * r ^ 2; have hx : 0 < u := by positivity
    have h12 : Real.sqrt ωTilde * r * (u ^ |ℓ| * (u ^ (-(|ℓ| / 2 + 1 / 4))) ^ 2 *
        (Real.exp (-u) * Real.exp (u / 2) ^ 2)) = 1 := by
      rw [sq (u ^ _), ← Real.rpow_add hx, ← Real.rpow_add hx, show |ℓ| + (-(|ℓ| / 2 + 1 / 4) +
          -(|ℓ| / 2 + 1 / 4)) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow,
        Real.sqrt_mul hω.le, Real.sqrt_sq hr.le, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add,
        show -u + (u / 2 + u / 2) = 0 by ring, Real.exp_zero, mul_one,
        mul_inv_cancel₀ (mul_pos (Real.sqrt_pos.mpr hω) hr).ne']
    rw [hg_val r hr, Real.one_rpow, one_div, add_sub_cancel_right, one_mul, mul_pow, mul_pow]
    nth_rw 1 [← Real.sq_sqrt hω.le]
    linear_combination (2 * Real.sqrt ωTilde / Real.Gamma (|ℓ| + 1) * R r ^ 2) * h12
  have hg_sq_int : Integrable (fun x : ℝ ↦ g x ^ 2) μ := by
    rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hα one_pos,
      integrableOn_Ioi_iff_const_mul_sq hω]
    exact IntegrableOn.congr_fun (hR_l2.const_mul (2 * Real.sqrt ωTilde / Real.Gamma (|ℓ| + 1)))
      (fun r hr ↦ by simpa [smul_eq_mul] using (hsq_r r hr).symm) measurableSet_Ioi
  have hint_g : ∫ x : ℝ, g x ^ 2 ∂μ =
      (2 * Real.sqrt ωTilde / Real.Gamma (|ℓ| + 1)) * ∫ r in Set.Ioi (0 : ℝ), R r ^ 2 := by
    rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hα one_pos,
      integral_Ioi_const_mul_sq hω, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by simpa using hsq_r r hr
  let memG : MemLp g 2 μ := (MeasureTheory.memLp_two_iff_integrable_sq hg_aesm).mpr hg_sq_int
  let G : Lp ℝ 2 μ := memG.toLp g; let b := Polynomial.laguerreHilbertBasis ℝ hα one_pos
  have hb_orth : ∀ n : ℕ, inner ℝ (b n) G = 0 := fun n ↦ by
    have hae : (fun x ↦ inner ℝ ((b n : ℝ → ℝ) x) ((G : ℝ → ℝ) x)) =ᵐ[μ] fun x ↦
        ((-1 : ℝ) ^ n / Real.sqrt (Ring.choose ((n : ℝ) + (|ℓ| + 1) - 1) n)) *
          ((Polynomial.genLaguerre ℝ |ℓ| n).eval x * g x) := by
      filter_upwards [Polynomial.coeFn_laguerreHilbertBasis ℝ hα one_pos n, memG.coeFn_toLp]
        with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm,
        Polynomial.orthonormalLaguerrePoly_def]
      simp only [Algebra.algebraMap_self_apply, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_X, one_mul, add_sub_cancel_right]; ring
    have hH_r : ∀ r ∈ Set.Ioi (0 : ℝ), (2 * ωTilde * r) * ((1 ^ (|ℓ| + 1) /
        Real.Gamma (|ℓ| + 1) * (ωTilde * r ^ 2) ^ (|ℓ| + 1 - 1) *
        Real.exp (-(1 * (ωTilde * r ^ 2)))) • ((Polynomial.genLaguerre ℝ |ℓ| n).eval
        (ωTilde * r ^ 2) * g (ωTilde * r ^ 2))) = (2 * ωTilde * ωTilde ^ (|ℓ| / 2 - 1 / 4) *
        (Real.Gamma (|ℓ| + 1))⁻¹) * (R r * radialHOEigenfun ωTilde ℓ n r) := by
      intro r (hr : 0 < r); set u := ωTilde * r ^ 2; have hx : 0 < u := by positivity
      have hp : r * (u ^ |ℓ| * u ^ (-(|ℓ| / 2 + 1 / 4))) =
          ωTilde ^ (|ℓ| / 2 - 1 / 4) * r ^ (|ℓ| + 1 / 2) := by
        rw [← Real.rpow_add hx, show |ℓ| + -(|ℓ| / 2 + 1 / 4) = |ℓ| / 2 - 1 / 4 by ring,
          Real.mul_rpow hω.le (sq_nonneg r), ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
          show (↑(2 : ℕ) : ℝ) * (|ℓ| / 2 - 1 / 4) = |ℓ| - 1 / 2 by norm_num; ring,
          show |ℓ| + 1 / 2 = |ℓ| - 1 / 2 + 1 by ring, Real.rpow_add_one hr.ne']; ring
      have hexp : Real.exp (-u) * Real.exp (u / 2) = Real.exp (-ωTilde * r ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
      rw [hg_val r hr, radialHOEigenfun_def, Real.one_rpow, one_div, add_sub_cancel_right,
        one_mul, smul_eq_mul]
      linear_combination (Real.Gamma (|ℓ| + 1))⁻¹ * (2 * ωTilde) * R r *
        (Polynomial.genLaguerre ℝ |ℓ| n).eval u * ((Real.exp (-u) * Real.exp (u / 2)) * hp +
          ωTilde ^ (|ℓ| / 2 - 1 / 4) * r ^ (|ℓ| + 1 / 2) * hexp)
    rw [MeasureTheory.L2.inner_def, integral_congr_ae hae, integral_const_mul,
      TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hα one_pos,
      integral_Ioi_const_mul_sq hω, setIntegral_congr_fun measurableSet_Ioi hH_r,
      integral_const_mul, horth n, mul_zero, mul_zero]
  have hG_ae : (⇑G : ℝ → ℝ) =ᵐ[μ] 0 := (show G = 0 from by
    simpa [hb_orth] using (b.tsum_inner_mul_inner G G).symm) ▸ Lp.coeFn_zero ℝ 2 μ
  rw [integral_congr_ae ((memG.coeFn_toLp.symm.trans hG_ae).mono fun x hx ↦ show g x ^ 2 =
    (fun _ : ℝ ↦ 0) x by simp [hx]), integral_zero] at hint_g
  exact (integral_sq_pos_of_continuousOn hR_cont hR_l2 hR_ne).ne'
    ((mul_eq_zero.mp hint_g.symm).resolve_left (by positivity))

/-- **Full 3D unconfined KG-oscillator exact eigenstates** (Eqs. 7–13). -/
theorem gursesKgOscillator_unconfined_exact_solution {Ω η m E ℓ ωTilde : ℝ} {n_r : ℕ}
    (hω : 0 < ωTilde) (hω_sq : kgTildeOmegaSq Ω E η = ωTilde ^ 2)
    (hlam : kgLambda E Ω ℓ η m = radialHOEigenvalue ωTilde ℓ n_r) :
    let R : ℝ → ℂ := fun r ↦ (radialHOEigenfun ωTilde ℓ n_r r : ℂ);
    let Ψ : (ℝ × ℝ × ℝ) → ℂ := separatedWavefun E ℓ R;
    (∀ x : ℝ × ℝ × ℝ, 0 < x.2.1 →
      ContDiffAt ℝ 2 Ψ x ∧
      kgOscillatorOp (gursesInvMatrix Ω) id gursesChi η Ψ x - (m : ℂ) ^ 2 * Ψ x = 0 ∧
      Ψ x = Complex.exp (Complex.I * ((ℓ : ℂ) * x.2.2 - (E : ℂ) * x.1)) *
        (radialHOWavefun ωTilde ℓ n_r x.2.1 : ℂ)) ∧
    IntegrableOn (fun r : ℝ ↦ radialHOEigenfun ωTilde ℓ n_r r ^ 2) (Set.Ioi 0) ∧
    ∫ r in Set.Ioi (0 : ℝ), radialHOEigenfun ωTilde ℓ n_r r ^ 2 =
      Real.Gamma (|ℓ| + n_r + 1) / (2 * ωTilde ^ (|ℓ| + 1) * (n_r ! : ℝ)) := by
  intro R Ψ; refine ⟨fun x hx ↦ ?_,
    by simpa only [sq] using integrableOn_radialHOEigenfun_mul hω ℓ n_r n_r,
    by simpa only [sq, ↓reduceIte] using integral_radialHOEigenfun_mul hω ℓ n_r n_r⟩
  have hRc2 : ContDiffAt ℝ 2 R x.2.1 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x.2.1 (contDiffAt_radialHOEigenfun ωTilde ℓ n_r hx)
  refine ⟨contDiffAt_separatedWavefun hx hRc2, ?_, ?_⟩
  · have hpde := (gursesKgOscillator_separated_iff Ω η m E ℓ (fun _ ↦ 0) hx hRc2).mpr
    simp only [add_zero] at hpde; apply hpde; rw [hω_sq, hlam]; dsimp only [R]
    rw [radialKgOp_ofReal, radialHOEigenfun_ode ωTilde ℓ m n_r hx, Complex.ofReal_zero]
  · simp only [Ψ, separatedWavefun_def, R]
    rw [← Complex.ofReal_div, radialHOEigenfun_div_sqrt ωTilde ℓ n_r hx]

/-! ### 5. Cornell Potential Reduction (Eqs. 14–16) -/
/-- Cornell-type scalar confinement potential `S(r) = A r + B / r` (Eq. 14). -/
def cornellPotential (A B r : ℝ) : ℝ := A * r + B / r
theorem cornellPotential_def (A B r : ℝ) : cornellPotential A B r = A * r + B / r := by
  dsimp [cornellPotential]
/-- Shifted Cornell eigenvalue parameter `λ̃ = E^2 - 2 Ω ℓ E - 2 η - m^2 - 2 A B` (Eq. 16). -/
def cornellTildeLambda (E Ω ℓ η m A B : ℝ) : ℝ :=
  E ^ 2 - 2 * Ω * ℓ * E - 2 * η - m ^ 2 - 2 * A * B
theorem cornellTildeLambda_def (E Ω ℓ η m A B : ℝ) : cornellTildeLambda E Ω ℓ η m A B =
    E ^ 2 - 2 * Ω * ℓ * E - 2 * η - m ^ 2 - 2 * A * B := by dsimp [cornellTildeLambda]
/-- Effective squared angular momentum parameter `ℓ̃^2 = ℓ^2 + B^2` (Eq. 16). -/
def cornellTildeEllSq (ℓ B : ℝ) : ℝ := ℓ ^ 2 + B ^ 2
theorem cornellTildeEllSq_def (ℓ B : ℝ) : cornellTildeEllSq ℓ B = ℓ ^ 2 + B ^ 2 := by
  dsimp [cornellTildeEllSq]
/-- Effective squared confining frequency `β^2 = Ω^2 E^2 + η^2 + A^2` (Eq. 16). -/
def cornellBetaSq (Ω E η A : ℝ) : ℝ := Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2
theorem cornellBetaSq_def (Ω E η A : ℝ) :
    cornellBetaSq Ω E η A = Ω ^ 2 * E ^ 2 + η ^ 2 + A ^ 2 := by dsimp [cornellBetaSq]

/-- Radial KG-oscillator operator with Cornell scalar potential (Eq. 15). -/
def cornellRadialOp (lamTilde βSq tEllSq m A B : ℝ) (R : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv R) r +
    (lamTilde - (tEllSq - 1 / 4) / r ^ 2 - βSq * r ^ 2 - 2 * m * A * r - 2 * m * B / r) * R r
theorem cornellRadialOp_def (lamTilde βSq tEllSq m A B : ℝ) (R : ℝ → ℝ) (r : ℝ) :
    cornellRadialOp lamTilde βSq tEllSq m A B R r = deriv (deriv R) r + (lamTilde -
      (tEllSq - 1 / 4) / r ^ 2 - βSq * r ^ 2 - 2 * m * A * r - 2 * m * B / r) * R r := by
  dsimp [cornellRadialOp]

/-- **Eq. (15) radial Cornell reduction**: substituting `S(r) = A r + B / r` into Eq. (10)
identically produces `cornellRadialOp` with parameters `λ̃`, `β^2`, `ℓ̃^2` from Eq. (16). -/
theorem radialKgOpReal_cornell_eq (E Ω ℓ η m A B : ℝ) (R : ℝ → ℝ) {r : ℝ} (hr : r ≠ 0) :
    radialKgOpReal (kgLambda E Ω ℓ η m) (kgTildeOmegaSq Ω E η) ℓ m (cornellPotential A B) R r =
      cornellRadialOp (cornellTildeLambda E Ω ℓ η m A B) (cornellBetaSq Ω E η A)
        (cornellTildeEllSq ℓ B) m A B R r := by
  rw [radialKgOpReal_def, cornellRadialOp_def, kgLambda_def, kgTildeOmegaSq_def,
    cornellPotential_def, cornellTildeLambda_def, cornellBetaSq_def, cornellTildeEllSq_def]
  field_simp [hr]; ring

/-- **Full 3D separated equivalence with Cornell confinement** (Eqs. 7–16). -/
theorem gursesKgOscillator_cornell_separated_iff (Ω η m E ℓ A B : ℝ)
    {R : ℝ → ℝ} {x : ℝ × ℝ × ℝ} (hr : 0 < x.2.1) (hR : ContDiffAt ℝ 2 R x.2.1) :
    kgOscillatorOp (gursesInvMatrix Ω) id gursesChi η
        (separatedWavefun E ℓ (fun r ↦ (R r : ℂ))) x -
        ((m + cornellPotential A B x.2.1 : ℝ) : ℂ) ^ 2 *
          separatedWavefun E ℓ (fun r ↦ (R r : ℂ)) x = 0 ↔
      cornellRadialOp (cornellTildeLambda E Ω ℓ η m A B) (cornellBetaSq Ω E η A)
        (cornellTildeEllSq ℓ B) m A B R x.2.1 = 0 := by
  have hRc2 : ContDiffAt ℝ 2 (fun r ↦ (R r : ℂ)) x.2.1 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x.2.1 hR
  rw [gursesKgOscillator_separated_iff Ω η m E ℓ (cornellPotential A B) hr hRc2,
    radialKgOp_ofReal, radialKgOpReal_cornell_eq E Ω ℓ η m A B R hr.ne', Complex.ofReal_eq_zero]

end Papers.arxiv_2110_13833
end
