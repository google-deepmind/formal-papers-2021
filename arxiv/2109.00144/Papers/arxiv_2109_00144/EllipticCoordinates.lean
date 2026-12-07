module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "Hitting distribution of a correlated planar Brownian motion in a disk", arXiv:2109.00144
   (v1), https://arxiv.org/abs/2109.00144, DOI: https://doi.org/10.3390/math10040536. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2109_00144.GhizzettiMap

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2109_00144.CoordinateInversion

/-!
# Elliptic Coordinates, Conformal Laplacian Pullback, and Separated Elliptic Modes

This module formalizes the elliptic-coordinate geometry, Laplacian pullback, and separated
harmonic modes of Section 4 (`Solution in elliptic coordinates`) and the Section 5 coordinate
correspondence of Manfred Marvin Marchione and Enzo Orsingher, *Hitting distribution of a
correlated planar Brownian motion in a disk* (`arXiv:2109.00144v3`), under standard Lean axioms.

Given an ellipse $E = \{(w, z) \in \mathbb{R}^2 : w^2 / a^2 + z^2 / b^2 < 1\}$ with semi-axes
$0 < b < a$ and inner Ghizzetti annulus radius $q = \sqrt{(a - b) / (a + b)}$, the elliptic
coordinate chart $(\eta, \varphi) \in (0, \hat{\eta}) \times [0, 2\pi]$ with
$\hat{\eta} = -\log q > 0$ is given by
$$w = \sqrt{a^2 - b^2} \cosh \eta \cos \varphi, \qquad
  z = \sqrt{a^2 - b^2} \sinh \eta \sin \varphi.$$
Under the change of variables $(r, \theta) = (q e^\eta, \varphi)$, this chart matches the Ghizzetti
annulus map identically, pulls the planar Laplacian back to
$\frac{1}{(a^2 - b^2)(\sin^2 \varphi + \sinh^2 \eta)} (\partial_\eta^2 + \partial_\varphi^2)$, and
admits normalized separated harmonic modes satisfying the interfocal evenness and odd-slope
conditions.

## Main declarations

* `Papers.arxiv_2109_00144.ellipticHatEta`, `Papers.arxiv_2109_00144.ellipticHatEta_pos`,
  `Papers.arxiv_2109_00144.exp_neg_ellipticHatEta`,
  `Papers.arxiv_2109_00144.exp_ellipticHatEta`: boundary elliptic parameter
  $\hat{\eta} = -\log q > 0$ satisfying $e^{-\hat{\eta}} = q$ and $e^{\hat{\eta}} = q^{-1}$.
* `Papers.arxiv_2109_00144.ellipticW`, `Papers.arxiv_2109_00144.ellipticZ`,
  `Papers.arxiv_2109_00144.ellipticVec`, `Papers.arxiv_2109_00144.ellipticLaplacianFactor`:
  elliptic coordinate map and Laplacian conformal scale factor.
* `Papers.arxiv_2109_00144.ellipticW_eq_ghizzettiW`,
  `Papers.arxiv_2109_00144.ellipticZ_eq_ghizzettiZ`,
  `Papers.arxiv_2109_00144.ellipticVec_eq_ghizzettiVec`,
  `Papers.arxiv_2109_00144.ellipticVec_eq_ghizzettiVec_iff`: exact correspondence with the
  Ghizzetti annulus map under $r = q e^\eta$ and $\theta \equiv \varphi \pmod{2\pi}$.
* `Papers.arxiv_2109_00144.ellipticVec_hatEta_mem_boundary`,
  `Papers.arxiv_2109_00144.ellipticVec_zero_eq_focal`,
  `Papers.arxiv_2109_00144.ellipticVec_mem_ellipse`: image of $\eta = \hat{\eta}$, $\eta = 0$,
  and $0 < \eta < \hat{\eta}$.
* `Papers.arxiv_2109_00144.ellipticLaplacianFactor_pos`,
  `Papers.arxiv_2109_00144.ellipticLaplacian_comp_ellipticVec`,
  `Papers.arxiv_2109_00144.ellipticLaplacian_pde_iff`: elliptic-coordinate Laplacian pullback.
* `Papers.arxiv_2109_00144.ellipticAngular_ode_solution`,
  `Papers.arxiv_2109_00144.ellipticRadial_ode_solution`,
  `Papers.arxiv_2109_00144.ellipticCosMode`, `Papers.arxiv_2109_00144.ellipticSinMode`:
  separation-of-variables ODE solutions and normalized elliptic Fourier modes together with their
  harmonicity, focal symmetry, and boundary evaluation theorems.

## Source correspondence

Corresponds to Section 4 (`Solution in elliptic coordinates`) and Section 5
(``) of `MarchioneOrsingherManuscript.tex`
(`arXiv:2109.00144v3`):
* Elliptic coordinates and boundary $\hat{\eta} = -\log q$ (``,
  line 259): `ellipticHatEta`, `ellipticW`, `ellipticZ`, `ellipticVec`,
  `ellipticVec_hatEta_mem_boundary`, `ellipticVec_zero_eq_focal`, `ellipticVec_mem_ellipse`.
* Coordinate correspondence with the circular annulus (``, line 350):
  `ellipticW_eq_ghizzettiW`, `ellipticZ_eq_ghizzettiZ`, `ellipticVec_eq_ghizzettiVec`,
  `ellipticVec_eq_ghizzettiVec_iff`.
* Elliptic Laplacian pullback (line 261, ``): `ellipticLaplacianFactor`,
  `ellipticLaplacianFactor_pos`, `ellipticLaplacian_comp_ellipticVec`,
  `ellipticLaplacian_pde_iff`.
* Separated ODEs and normalized elliptic harmonic modes (``, ``,
  ``): `ellipticAngular_ode_solution`, `ellipticRadial_ode_solution`,
  `ellipticCosMode`, `ellipticSinMode`, `ellipticCosMode_pde`, `ellipticSinMode_pde`,
  `ellipticCosMode_zero_even`, `ellipticSinMode_zero_even`, `ellipticCosMode_deriv_zero_odd`,
  `ellipticSinMode_deriv_zero_odd`, `ellipticCosMode_boundary`, `ellipticSinMode_boundary`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2109_00144

/-! ### Elliptic Coordinates and Correspondence with the Ghizzetti Map -/

/-- Boundary elliptic coordinate $\hat{\eta} = -\log q$, where $q = \sqrt{(a - b) / (a + b)}$ is
the inner Ghizzetti annulus radius. -/
noncomputable def ellipticHatEta (a b : ℝ) : ℝ :=
  -Real.log (annulusRadiusQ a b)

/-- Definitional unfolding of `ellipticHatEta`. -/
theorem ellipticHatEta_def (a b : ℝ) :
    ellipticHatEta a b = -Real.log (annulusRadiusQ a b) := rfl

/-- For $0 < b < a$, the boundary elliptic coordinate `ellipticHatEta a b` is strictly positive. -/
theorem ellipticHatEta_pos {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    0 < ellipticHatEta a b := by
  rw [ellipticHatEta_def, Right.neg_pos_iff]
  exact Real.log_neg (annulusRadiusQ_pos hb hba) (annulusRadiusQ_lt_one hb hba)

/-- For $0 < b < a$, $e^{-\hat{\eta}} = q$. -/
theorem exp_neg_ellipticHatEta {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    Real.exp (-ellipticHatEta a b) = annulusRadiusQ a b := by
  rw [ellipticHatEta_def, neg_neg]
  exact Real.exp_log (annulusRadiusQ_pos hb hba)

/-- For $0 < b < a$, $e^{\hat{\eta}} = q^{-1}$. -/
theorem exp_ellipticHatEta {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    Real.exp (ellipticHatEta a b) = (annulusRadiusQ a b)⁻¹ := by
  rw [ellipticHatEta_def, Real.exp_neg, Real.exp_log (annulusRadiusQ_pos hb hba)]

/-- Horizontal elliptic coordinate $w(\eta, \varphi) = \sqrt{a^2 - b^2} \cosh \eta \cos \varphi$. -/
noncomputable def ellipticW (a b η φ : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 - b ^ 2) * Real.cosh η * Real.cos φ

/-- Definitional unfolding of `ellipticW`. -/
theorem ellipticW_def (a b η φ : ℝ) :
    ellipticW a b η φ = Real.sqrt (a ^ 2 - b ^ 2) * Real.cosh η * Real.cos φ := rfl

/-- Evenness of `ellipticW` in the angular variable $\varphi$. -/
@[simp, grind =]
theorem ellipticW_neg_angle (a b η φ : ℝ) :
    ellipticW a b η (-φ) = ellipticW a b η φ := by
  simp [ellipticW_def]

/-- Evenness of `ellipticW` in the radial elliptic variable $\eta$. -/
@[simp, grind =]
theorem ellipticW_neg_eta (a b η φ : ℝ) :
    ellipticW a b (-η) φ = ellipticW a b η φ := by
  simp [ellipticW_def]

/-- Evaluation of `ellipticW` on the focal segment $\eta = 0$. -/
@[simp, grind =]
theorem ellipticW_zero_eta (a b φ : ℝ) :
    ellipticW a b 0 φ = Real.sqrt (a ^ 2 - b ^ 2) * Real.cos φ := by
  simp [ellipticW_def]

/-- Vertical elliptic coordinate $z(\eta, \varphi) = \sqrt{a^2 - b^2} \sinh \eta \sin \varphi$. -/
noncomputable def ellipticZ (a b η φ : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 - b ^ 2) * Real.sinh η * Real.sin φ

/-- Definitional unfolding of `ellipticZ`. -/
theorem ellipticZ_def (a b η φ : ℝ) :
    ellipticZ a b η φ = Real.sqrt (a ^ 2 - b ^ 2) * Real.sinh η * Real.sin φ := rfl

/-- Oddness of `ellipticZ` in the angular variable $\varphi$. -/
@[simp, grind =]
theorem ellipticZ_neg_angle (a b η φ : ℝ) :
    ellipticZ a b η (-φ) = -ellipticZ a b η φ := by
  simp [ellipticZ_def]

/-- Oddness of `ellipticZ` in the radial elliptic variable $\eta$. -/
@[simp, grind =]
theorem ellipticZ_neg_eta (a b η φ : ℝ) :
    ellipticZ a b (-η) φ = -ellipticZ a b η φ := by
  simp [ellipticZ_def]

/-- Vanishing of `ellipticZ` on the focal segment $\eta = 0$. -/
@[simp, grind =]
theorem ellipticZ_zero_eta (a b φ : ℝ) :
    ellipticZ a b 0 φ = 0 := by
  simp [ellipticZ_def]

/-- Vector form $(w(\eta, \varphi), z(\eta, \varphi)) \in \mathbb{R}^2$ of the elliptic coordinate
parametrization in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ellipticVec (a b η φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ellipticW a b η φ, ellipticZ a b η φ]

/-- Definitional unfolding of `ellipticVec`. -/
theorem ellipticVec_def (a b η φ : ℝ) :
    ellipticVec a b η φ = WithLp.toLp 2 ![ellipticW a b η φ, ellipticZ a b η φ] := rfl

/-- Coordinate evaluation of `ellipticVec`. -/
@[simp, grind =]
theorem ellipticVec_apply (a b η φ : ℝ) (i : Fin 2) :
    ellipticVec a b η φ i = ![ellipticW a b η φ, ellipticZ a b η φ] i := rfl

/-- First coordinate of `ellipticVec`. -/
theorem ellipticVec_zero (a b η φ : ℝ) :
    ellipticVec a b η φ 0 = ellipticW a b η φ := rfl

/-- Second coordinate of `ellipticVec`. -/
theorem ellipticVec_one (a b η φ : ℝ) :
    ellipticVec a b η φ 1 = ellipticZ a b η φ := rfl

/-- Scale factor $(a^2 - b^2)(\sin^2 \varphi + \sinh^2 \eta)$ relating the elliptic Laplacian
$\partial_\eta^2 + \partial_\varphi^2$ to the Cartesian planar Laplacian. -/
noncomputable def ellipticLaplacianFactor (a b η φ : ℝ) : ℝ :=
  (a ^ 2 - b ^ 2) * (Real.sin φ ^ 2 + Real.sinh η ^ 2)

/-- Definitional unfolding of `ellipticLaplacianFactor`. -/
theorem ellipticLaplacianFactor_def (a b η φ : ℝ) :
    ellipticLaplacianFactor a b η φ =
      (a ^ 2 - b ^ 2) * (Real.sin φ ^ 2 + Real.sinh η ^ 2) := rfl

/-- For $0 < b < a$ and $\eta > 0$, `ellipticLaplacianFactor a b η φ` is strictly positive. -/
theorem ellipticLaplacianFactor_pos {a b η : ℝ} (hb : 0 < b) (hba : b < a)
    (hη : 0 < η) (φ : ℝ) :
    0 < ellipticLaplacianFactor a b η φ := by
  have hc : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hsinh : 0 < Real.sinh η := Real.sinh_pos_iff.mpr hη
  rw [ellipticLaplacianFactor_def]
  positivity

private lemma focal_q_mul_identities {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    (a + b) / 2 * annulusRadiusQ a b = Real.sqrt (a ^ 2 - b ^ 2) / 2 ∧
      (a - b) / 2 * (1 / annulusRadiusQ a b) = Real.sqrt (a ^ 2 - b ^ 2) / 2 := by
  set q := annulusRadiusQ a b
  have hq : 0 < q := annulusRadiusQ_pos hb hba
  have hq2 : q ^ 2 = (a - b) / (a + b) := annulusRadiusQ_sq hb hba
  have hab : a + b ≠ 0 := by linarith
  have hc : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hAq_nn : 0 ≤ (a + b) / 2 * q := mul_nonneg (by linarith) hq.le
  have h1 : (a + b) / 2 * q = Real.sqrt (a ^ 2 - b ^ 2) / 2 := by
    rw [← Real.sqrt_sq hAq_nn]
    have hsq : ((a + b) / 2 * q) ^ 2 = (a ^ 2 - b ^ 2) / 4 := by
      rw [mul_pow, hq2]
      field_simp
      ring
    rw [hsq, Real.sqrt_div hc.le,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  refine ⟨h1, ?_⟩
  have hq_ne : q ≠ 0 := hq.ne'
  have hsq' : ((a + b) / 2 * q) * q = (a - b) / 2 := by
    calc
      ((a + b) / 2 * q) * q = (a + b) / 2 * q ^ 2 := by ring
      _ = (a + b) / 2 * ((a - b) / (a + b)) := by rw [hq2]
      _ = (a - b) / 2 := by field_simp
  calc
    (a - b) / 2 * (1 / q) = (((a + b) / 2 * q) * q) * (1 / q) := by rw [hsq']
    _ = ((a + b) / 2 * q) * (q * (1 / q)) := by ring
    _ = Real.sqrt (a ^ 2 - b ^ 2) / 2 := by rw [mul_one_div_cancel hq_ne, mul_one, h1]

/-- Horizontal coordinate correspondence between elliptic coordinates $(\eta, \varphi)$ and
Ghizzetti coordinates $(r, \theta) = (q e^\eta, \varphi)$. -/
theorem ellipticW_eq_ghizzettiW {a b : ℝ} (hb : 0 < b) (hba : b < a) (η φ : ℝ) :
    ellipticW a b η φ = ghizzettiW a b (annulusRadiusQ a b * Real.exp η) φ := by
  obtain ⟨hAq, hBq⟩ := focal_q_mul_identities hb hba
  rw [ellipticW_def, ghizzettiW_def, Real.cosh_eq]
  have hinv : 1 / (annulusRadiusQ a b * Real.exp η) =
      (1 / annulusRadiusQ a b) * Real.exp (-η) := by
    rw [Real.exp_neg, one_div, mul_inv, one_div, mul_comm]
  rw [hinv, ← mul_assoc ((a + b) / 2), hAq, ← mul_assoc ((a - b) / 2), hBq]
  ring

/-- Vertical coordinate correspondence between elliptic coordinates $(\eta, \varphi)$ and
Ghizzetti coordinates $(r, \theta) = (q e^\eta, \varphi)$. -/
theorem ellipticZ_eq_ghizzettiZ {a b : ℝ} (hb : 0 < b) (hba : b < a) (η φ : ℝ) :
    ellipticZ a b η φ = ghizzettiZ a b (annulusRadiusQ a b * Real.exp η) φ := by
  obtain ⟨hAq, hBq⟩ := focal_q_mul_identities hb hba
  rw [ellipticZ_def, ghizzettiZ_def, Real.sinh_eq]
  have hinv : 1 / (annulusRadiusQ a b * Real.exp η) =
      (1 / annulusRadiusQ a b) * Real.exp (-η) := by
    rw [Real.exp_neg, one_div, mul_inv, one_div, mul_comm]
  rw [hinv, ← mul_assoc ((a + b) / 2), hAq, ← mul_assoc ((a - b) / 2), hBq]
  ring

/-- Vector correspondence `ellipticVec a b η φ = ghizzettiVec a b (q * exp η) φ` for
$0 < b < a$. -/
theorem ellipticVec_eq_ghizzettiVec {a b : ℝ} (hb : 0 < b) (hba : b < a) (η φ : ℝ) :
    ellipticVec a b η φ = ghizzettiVec a b (annulusRadiusQ a b * Real.exp η) φ := by
  ext i
  fin_cases i
  · exact ellipticW_eq_ghizzettiW hb hba η φ
  · exact ellipticZ_eq_ghizzettiZ hb hba η φ

/-- Exact equivalence between Ghizzetti annulus coordinates $(r, \theta)$ ($r > q$) and elliptic
coordinates $(\eta, \varphi)$ ($\eta \ge 0$): `ghizzettiVec a b r θ = ellipticVec a b η φ` holds
if and only if $r = q e^\eta$ and $\theta = \varphi + 2\pi k$ for some $k \in \mathbb{Z}$. -/
theorem ellipticVec_eq_ghizzettiVec_iff {a b r η : ℝ} (hb : 0 < b) (hba : b < a)
    (hr : annulusRadiusQ a b < r) (hη : 0 ≤ η) (θ φ : ℝ) :
    ghizzettiVec a b r θ = ellipticVec a b η φ ↔
      r = annulusRadiusQ a b * Real.exp η ∧ ∃ k : ℤ, θ = φ + 2 * Real.pi * k := by
  have hiff := ghizzettiMap_eq_elliptic_iff hb hba hr hη θ φ
  dsimp only at hiff
  rw [← annulusRadiusQ_def] at hiff
  rw [← hiff]
  simp only [ghizzettiVec_def, ellipticVec_def, ghizzettiW_def, ghizzettiZ_def,
    ellipticW_def, ellipticZ_def, mul_one_div]
  constructor
  · intro h
    ext
    · exact congr_arg (fun v ↦ v 0) h
    · exact congr_arg (fun v ↦ v 1) h
  · intro h
    ext i
    fin_cases i
    · exact congr_arg Prod.fst h
    · exact congr_arg Prod.snd h

/-- The outer boundary $\eta = \hat{\eta}$ maps onto the canonical ellipse boundary
$w^2 / a^2 + z^2 / b^2 = 1$. -/
theorem ellipticVec_hatEta_mem_boundary {a b : ℝ} (hb : 0 < b) (hba : b < a) (φ : ℝ) :
    (ellipticVec a b (ellipticHatEta a b) φ 0) ^ 2 / a ^ 2 +
      (ellipticVec a b (ellipticHatEta a b) φ 1) ^ 2 / b ^ 2 = 1 := by
  have ha : a ≠ 0 := (hb.trans hba).ne'
  have hq : annulusRadiusQ a b ≠ 0 := (annulusRadiusQ_pos hb hba).ne'
  have hr1 : annulusRadiusQ a b * Real.exp (ellipticHatEta a b) = 1 := by
    rw [exp_ellipticHatEta hb hba, mul_inv_cancel₀ hq]
  rw [ellipticVec_eq_ghizzettiVec hb hba, hr1]
  exact ghizzettiVec_one_mem_boundary ha hb.ne' φ

/-- The segment $\eta = 0$ maps onto the interfocal segment
$(\sqrt{a^2 - b^2} \cos \varphi, 0)$. -/
theorem ellipticVec_zero_eq_focal (a b φ : ℝ) :
    ellipticVec a b 0 φ = WithLp.toLp 2 ![Real.sqrt (a ^ 2 - b ^ 2) * Real.cos φ, 0] := by
  ext i
  fin_cases i <;> simp

/-- For $0 < b < a$ and $0 < \eta < \hat{\eta}$, `ellipticVec a b η φ` lies strictly inside the
open ellipse $w^2 / a^2 + z^2 / b^2 < 1$. -/
theorem ellipticVec_mem_ellipse {a b η : ℝ} (hb : 0 < b) (hba : b < a)
    (hη0 : 0 < η) (hη1 : η < ellipticHatEta a b) (φ : ℝ) :
    (ellipticVec a b η φ 0) ^ 2 / a ^ 2 + (ellipticVec a b η φ 1) ^ 2 / b ^ 2 < 1 := by
  have hq_pos : 0 < annulusRadiusQ a b := annulusRadiusQ_pos hb hba
  have hr_gt : annulusRadiusQ a b < annulusRadiusQ a b * Real.exp η :=
    lt_mul_of_one_lt_right hq_pos (Real.one_lt_exp_iff.mpr hη0)
  have hr_lt : annulusRadiusQ a b * Real.exp η < 1 := by
    calc
      annulusRadiusQ a b * Real.exp η
        < annulusRadiusQ a b * Real.exp (ellipticHatEta a b) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hη1) hq_pos
      _ = 1 := by rw [exp_ellipticHatEta hb hba, mul_inv_cancel₀ hq_pos.ne']
  rw [ellipticVec_eq_ghizzettiVec hb hba]
  exact ghizzettiVec_mem_ellipse hb hba hr_gt hr_lt φ

/-! ### Elliptic Laplacian Pullback -/

private lemma second_deriv_comp_exp (q : ℝ) {g : ℝ → ℝ} {η : ℝ}
    (hg : ContDiffAt ℝ 2 g (q * Real.exp η)) :
    deriv (fun η' ↦ deriv (fun t ↦ g (q * Real.exp t)) η') η =
      (q * Real.exp η) ^ 2 * deriv (deriv g) (q * Real.exp η) +
        (q * Real.exp η) * deriv g (q * Real.exp η) := by
  let ρ : ℝ → ℝ := fun t ↦ q * Real.exp t
  have hρ : ∀ t, HasDerivAt ρ (ρ t) t := fun t ↦ by
    simpa [ρ] using (Real.hasDerivAt_exp t).const_mul q
  obtain ⟨U, hU_nhds, hU_cd⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVU, hV_open, hρV⟩ := mem_nhds_iff.mp hU_nhds
  have hdiff_ev : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ g (ρ t) := by
    filter_upwards [(hρ η).continuousAt.preimage_mem_nhds (hV_open.mem_nhds hρV)] with t ht
    exact (hU_cd.differentiableOn two_ne_zero (ρ t) (hVU ht)).differentiableAt
      (Filter.mem_of_superset (hV_open.mem_nhds ht) hVU)
  have hderiv1 : ∀ᶠ t in 𝓝 η, deriv (fun s ↦ g (ρ s)) t = deriv g (ρ t) * ρ t := by
    filter_upwards [hdiff_ev] with t hgt
    exact (hgt.hasDerivAt.comp t (hρ t)).deriv
  have hdg_diff : DifferentiableAt ℝ (deriv g) (ρ η) := by
    have hf1 : DifferentiableAt ℝ (fderiv ℝ g) (ρ η) :=
      (hg.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hclm : DifferentiableAt ℝ (fun x ↦ fderiv ℝ g x 1) (ρ η) :=
      hf1.clm_apply (differentiableAt_const 1)
    convert hclm using 1
    ext x
    exact (fderiv_apply_one_eq_deriv (f := g) (x := x)).symm
  have hderiv2 : HasDerivAt (fun t ↦ deriv g (ρ t) * ρ t)
      ((deriv (deriv g) (ρ η) * ρ η) * ρ η + deriv g (ρ η) * ρ η) η :=
    (hdg_diff.hasDerivAt.comp η (hρ η)).mul (hρ η)
  rw [Filter.EventuallyEq.deriv_eq hderiv1, hderiv2.deriv]
  ring

private lemma contDiffAt_ghizzettiVec_radial (a b r φ : ℝ) (hr : r ≠ 0) :
    ContDiffAt ℝ 2 (fun s ↦ ghizzettiVec a b s φ) r := by
  have hw : ContDiffAt ℝ 2 (fun s ↦ ghizzettiW a b s φ) r := by
    simp_rw [ghizzettiW_def, one_div]
    exact (((contDiffAt_const.mul contDiffAt_id).add
      (contDiffAt_const.mul (contDiffAt_id.inv hr))).mul contDiffAt_const)
  have hz : ContDiffAt ℝ 2 (fun s ↦ ghizzettiZ a b s φ) r := by
    simp_rw [ghizzettiZ_def, one_div]
    exact (((contDiffAt_const.mul contDiffAt_id).sub
      (contDiffAt_const.mul (contDiffAt_id.inv hr))).mul contDiffAt_const)
  have hcomb : (fun s ↦ ghizzettiVec a b s φ) = fun s ↦
      ghizzettiW a b s φ • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        ghizzettiZ a b s φ • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext s i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hcomb]
  exact (hw.smul contDiffAt_const).add (hz.smul contDiffAt_const)

private lemma ellipticLaplacianFactor_eq_r_sq_mul {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (η φ : ℝ) :
    (annulusRadiusQ a b * Real.exp η) ^ 2 *
        ghizzettiConformalFactor a b (annulusRadiusQ a b * Real.exp η) φ =
      ellipticLaplacianFactor a b η φ := by
  obtain ⟨hAq, hBq⟩ := focal_q_mul_identities hb hba
  set q := annulusRadiusQ a b
  set r := q * Real.exp η
  have hq_ne : q ≠ 0 := (annulusRadiusQ_pos hb hba).ne'
  have hexp_ne : Real.exp η ≠ 0 := Real.exp_ne_zero η
  have hr_ne : r ≠ 0 := mul_ne_zero hq_ne hexp_ne
  have hrad : (a + b) / 2 * r - (a - b) / 2 * (1 / r) =
      Real.sqrt (a ^ 2 - b ^ 2) * Real.sinh η := by
    have hinv : 1 / r = (1 / q) * Real.exp (-η) := by
      dsimp only [r]
      rw [Real.exp_neg, one_div, mul_inv, one_div, mul_comm]
    dsimp only [r]
    rw [hinv, ← mul_assoc ((a + b) / 2), hAq, ← mul_assoc ((a - b) / 2), hBq, Real.sinh_eq]
    ring
  have hc_sq : Real.sqrt (a ^ 2 - b ^ 2) ^ 2 = a ^ 2 - b ^ 2 := by
    apply Real.sq_sqrt
    nlinarith
  rw [ghizzettiConformalFactor_def, ellipticLaplacianFactor_def]
  calc
    r ^ 2 * (((a + b) / 2 - (a - b) / 2 * (1 / r ^ 2)) ^ 2 +
        (a ^ 2 - b ^ 2) * Real.sin φ ^ 2 / r ^ 2)
      = ((a + b) / 2 * r - (a - b) / 2 * (1 / r)) ^ 2 + (a ^ 2 - b ^ 2) * Real.sin φ ^ 2 := by
        field_simp
    _ = (Real.sqrt (a ^ 2 - b ^ 2) * Real.sinh η) ^ 2 + (a ^ 2 - b ^ 2) * Real.sin φ ^ 2 := by
        rw [hrad]
    _ = (a ^ 2 - b ^ 2) * (Real.sin φ ^ 2 + Real.sinh η ^ 2) := by
        rw [mul_pow, hc_sq]
        ring

/-- Pullback of the planar Laplacian under the elliptic coordinate map: for $0 < b < a$, $\eta > 0$,
and $u$ of class $C^2$ at `ellipticVec a b η φ`,
$\partial_\eta^2 (u \circ \mathrm{ellipticVec}) + \partial_\varphi^2 (u \circ \mathrm{ellipticVec})
= \mathrm{ellipticLaplacianFactor}(a, b, \eta, \varphi) \cdot \Delta u$. -/
theorem ellipticLaplacian_comp_ellipticVec {a b η : ℝ} (hb : 0 < b) (hba : b < a)
    (hη : 0 < η) (φ : ℝ) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiffAt ℝ 2 u (ellipticVec a b η φ)) :
    deriv (fun η' ↦ deriv (fun t ↦ u (ellipticVec a b t φ)) η') η +
      deriv (fun φ' ↦ deriv (fun s ↦ u (ellipticVec a b η s)) φ') φ =
      ellipticLaplacianFactor a b η φ * Laplacian.laplacian u (ellipticVec a b η φ) := by
  set q := annulusRadiusQ a b
  set r := q * Real.exp η
  have hq_pos : 0 < q := annulusRadiusQ_pos hb hba
  have hr_gt_q : q < r := lt_mul_of_one_lt_right hq_pos (Real.one_lt_exp_iff.mpr hη)
  have hr_ne : r ≠ 0 := (hq_pos.trans hr_gt_q).ne'
  have hu' : ContDiffAt ℝ 2 u (ghizzettiVec a b r φ) := by
    rwa [← ellipticVec_eq_ghizzettiVec hb hba η φ]
  have hg_cd : ContDiffAt ℝ 2 (fun s ↦ u (ghizzettiVec a b s φ)) r :=
    hu'.comp r (contDiffAt_ghizzettiVec_radial a b r φ hr_ne)
  have h_eta_eq : (fun η' ↦ deriv (fun t ↦ u (ellipticVec a b t φ)) η') =
      fun η' ↦ deriv (fun t ↦ u (ghizzettiVec a b (q * Real.exp t) φ)) η' := by
    ext η'
    simp_rw [ellipticVec_eq_ghizzettiVec hb hba _ φ]
    rfl
  have h_phi_eq : (fun φ' ↦ deriv (fun s ↦ u (ellipticVec a b η s)) φ') =
      fun φ' ↦ deriv (fun s ↦ u (ghizzettiVec a b r s)) φ' := by
    ext φ'
    simp_rw [ellipticVec_eq_ghizzettiVec hb hba η _]
    rfl
  rw [h_eta_eq, h_phi_eq, second_deriv_comp_exp q hg_cd]
  have hpolar := polarLaplacian_comp_ghizzettiVec a b r φ hr_ne hu'
  have hsum :
      r ^ 2 * deriv (fun s ↦ deriv (fun t ↦ u (ghizzettiVec a b t φ)) s) r +
        r * deriv (fun t ↦ u (ghizzettiVec a b t φ)) r +
        deriv (fun ψ ↦ deriv (fun s ↦ u (ghizzettiVec a b r s)) ψ) φ =
      r ^ 2 * polarLaplacian (fun s ψ ↦ u (ghizzettiVec a b s ψ)) r φ := by
    rw [polarLaplacian_def]
    field_simp
  rw [hsum, hpolar, ← mul_assoc, ellipticLaplacianFactor_eq_r_sq_mul hb hba η φ,
    ← ellipticVec_eq_ghizzettiVec hb hba η φ]

/-- For $0 < b < a$, $\eta > 0$, and $u$ of class $C^2$ at `ellipticVec a b η φ`, $u$ is harmonic at
`ellipticVec a b η φ` if and only if $\partial_\eta^2 (u \circ \mathrm{ellipticVec}) +
\partial_\varphi^2 (u \circ \mathrm{ellipticVec}) = 0$. -/
theorem ellipticLaplacian_pde_iff {a b η : ℝ} (hb : 0 < b) (hba : b < a)
    (hη : 0 < η) (φ : ℝ) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiffAt ℝ 2 u (ellipticVec a b η φ)) :
    Laplacian.laplacian u (ellipticVec a b η φ) = 0 ↔
      deriv (fun η' ↦ deriv (fun t ↦ u (ellipticVec a b t φ)) η') η +
        deriv (fun φ' ↦ deriv (fun s ↦ u (ellipticVec a b η s)) φ') φ = 0 := by
  have hfac : ellipticLaplacianFactor a b η φ ≠ 0 :=
    (ellipticLaplacianFactor_pos hb hba hη φ).ne'
  rw [ellipticLaplacian_comp_ellipticVec hb hba hη φ hu, mul_eq_zero, or_iff_right hfac]

/-! ### Separation-of-Variables ODEs and Elliptic Fourier Modes -/

/-- General solution $\Phi(\varphi) = A \cos(\gamma \varphi) + B \sin(\gamma \varphi)$ of the
separated angular ODE $\Phi''(\varphi) + \gamma^2 \Phi(\varphi) = 0$. -/
theorem ellipticAngular_ode_solution (A B γ φ : ℝ) :
    deriv (deriv (fun ψ ↦ A * Real.cos (γ * ψ) + B * Real.sin (γ * ψ))) φ +
      γ ^ 2 * (A * Real.cos (γ * φ) + B * Real.sin (γ * φ)) = 0 := by
  have h1 : ∀ ψ : ℝ,
      HasDerivAt (fun s ↦ A * Real.cos (γ * s) + B * Real.sin (γ * s))
        (-A * γ * Real.sin (γ * ψ) + B * γ * Real.cos (γ * ψ)) ψ := by
    intro ψ
    have hmul : HasDerivAt (fun s ↦ γ * s) γ ψ := by
      simpa using (hasDerivAt_id ψ).const_mul γ
    have hc : HasDerivAt (fun s ↦ A * Real.cos (γ * s)) (-A * γ * Real.sin (γ * ψ)) ψ :=
      (hmul.cos.const_mul A).congr_deriv (by ring)
    have hs : HasDerivAt (fun s ↦ B * Real.sin (γ * s)) (B * γ * Real.cos (γ * ψ)) ψ :=
      (hmul.sin.const_mul B).congr_deriv (by ring)
    exact hc.add hs
  have hderiv1 : deriv (fun s ↦ A * Real.cos (γ * s) + B * Real.sin (γ * s)) =
      fun ψ ↦ -A * γ * Real.sin (γ * ψ) + B * γ * Real.cos (γ * ψ) :=
    funext fun ψ ↦ (h1 ψ).deriv
  rw [hderiv1]
  have hmul : HasDerivAt (fun s ↦ γ * s) γ φ := by
    simpa using (hasDerivAt_id φ).const_mul γ
  have h2c : HasDerivAt (fun s ↦ -A * γ * Real.sin (γ * s))
      (-A * γ ^ 2 * Real.cos (γ * φ)) φ :=
    (hmul.sin.const_mul (-A * γ)).congr_deriv (by ring)
  have h2s : HasDerivAt (fun s ↦ B * γ * Real.cos (γ * s))
      (-B * γ ^ 2 * Real.sin (γ * φ)) φ :=
    (hmul.cos.const_mul (B * γ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun ψ ↦ -A * γ * Real.sin (γ * ψ) + B * γ * Real.cos (γ * ψ))
      (-A * γ ^ 2 * Real.cos (γ * φ) + -B * γ ^ 2 * Real.sin (γ * φ)) φ :=
    h2c.add h2s
  rw [h2.deriv]
  ring

/-- General solution $H(\eta) = C \cosh(\gamma \eta) + D \sinh(\gamma \eta)$ of the separated
radial elliptic ODE $H''(\eta) - \gamma^2 H(\eta) = 0$. -/
theorem ellipticRadial_ode_solution (C D γ η : ℝ) :
    deriv (deriv (fun t ↦ C * Real.cosh (γ * t) + D * Real.sinh (γ * t))) η -
      γ ^ 2 * (C * Real.cosh (γ * η) + D * Real.sinh (γ * η)) = 0 := by
  have h1 : ∀ t : ℝ,
      HasDerivAt (fun s ↦ C * Real.cosh (γ * s) + D * Real.sinh (γ * s))
        (C * γ * Real.sinh (γ * t) + D * γ * Real.cosh (γ * t)) t := by
    intro t
    have hmul : HasDerivAt (fun s ↦ γ * s) γ t := by
      simpa using (hasDerivAt_id t).const_mul γ
    have hc : HasDerivAt (fun s ↦ C * Real.cosh (γ * s)) (C * γ * Real.sinh (γ * t)) t :=
      (hmul.cosh.const_mul C).congr_deriv (by ring)
    have hs : HasDerivAt (fun s ↦ D * Real.sinh (γ * s)) (D * γ * Real.cosh (γ * t)) t :=
      (hmul.sinh.const_mul D).congr_deriv (by ring)
    exact hc.add hs
  have hderiv1 : deriv (fun s ↦ C * Real.cosh (γ * s) + D * Real.sinh (γ * s)) =
      fun t ↦ C * γ * Real.sinh (γ * t) + D * γ * Real.cosh (γ * t) :=
    funext fun t ↦ (h1 t).deriv
  rw [hderiv1]
  have hmul : HasDerivAt (fun s ↦ γ * s) γ η := by
    simpa using (hasDerivAt_id η).const_mul γ
  have h2c : HasDerivAt (fun s ↦ C * γ * Real.sinh (γ * s))
      (C * γ ^ 2 * Real.cosh (γ * η)) η :=
    (hmul.sinh.const_mul (C * γ)).congr_deriv (by ring)
  have h2s : HasDerivAt (fun s ↦ D * γ * Real.cosh (γ * s))
      (D * γ ^ 2 * Real.sinh (γ * η)) η :=
    (hmul.cosh.const_mul (D * γ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t ↦ C * γ * Real.sinh (γ * t) + D * γ * Real.cosh (γ * t))
      (C * γ ^ 2 * Real.cosh (γ * η) + D * γ ^ 2 * Real.sinh (γ * η)) η :=
    h2c.add h2s
  rw [h2.deriv]
  ring

/-- Normalized cosine elliptic harmonic mode
$\frac{\cosh(k \eta)}{\cosh(k \hat{\eta})} \cos(k \varphi)$. -/
noncomputable def ellipticCosMode (hatEta : ℝ) (k : ℕ) (η φ : ℝ) : ℝ :=
  (Real.cosh (k * η) / Real.cosh (k * hatEta)) * Real.cos (k * φ)

/-- Definitional unfolding of `ellipticCosMode`. -/
theorem ellipticCosMode_def (hatEta : ℝ) (k : ℕ) (η φ : ℝ) :
    ellipticCosMode hatEta k η φ =
      (Real.cosh (k * η) / Real.cosh (k * hatEta)) * Real.cos (k * φ) := rfl

/-- Normalized sine elliptic harmonic mode
$\frac{\sinh(k \eta)}{\sinh(k \hat{\eta})} \sin(k \varphi)$. -/
noncomputable def ellipticSinMode (hatEta : ℝ) (k : ℕ) (η φ : ℝ) : ℝ :=
  (Real.sinh (k * η) / Real.sinh (k * hatEta)) * Real.sin (k * φ)

/-- Definitional unfolding of `ellipticSinMode`. -/
theorem ellipticSinMode_def (hatEta : ℝ) (k : ℕ) (η φ : ℝ) :
    ellipticSinMode hatEta k η φ =
      (Real.sinh (k * η) / Real.sinh (k * hatEta)) * Real.sin (k * φ) := rfl

/-- Every `ellipticCosMode` satisfies $\partial_\eta^2 + \partial_\varphi^2 = 0$. -/
theorem ellipticCosMode_pde (hatEta : ℝ) (k : ℕ) (η φ : ℝ) :
    deriv (fun η' ↦ deriv (fun t ↦ ellipticCosMode hatEta k t φ) η') η +
      deriv (fun φ' ↦ deriv (fun s ↦ ellipticCosMode hatEta k η s) φ') φ = 0 := by
  have heta : (fun t ↦ ellipticCosMode hatEta k t φ) = fun t ↦
      (Real.cos (k * φ) / Real.cosh (k * hatEta)) * Real.cosh ((k : ℝ) * t) +
        0 * Real.sinh ((k : ℝ) * t) := by
    ext t
    simp [ellipticCosMode_def]
    ring
  have hphi : (fun s ↦ ellipticCosMode hatEta k η s) = fun s ↦
      (Real.cosh (k * η) / Real.cosh (k * hatEta)) * Real.cos ((k : ℝ) * s) +
        0 * Real.sin ((k : ℝ) * s) := by
    ext s
    simp [ellipticCosMode_def]
  have h1 := ellipticRadial_ode_solution (Real.cos (k * φ) / Real.cosh (k * hatEta)) 0 k η
  have h2 := ellipticAngular_ode_solution (Real.cosh (k * η) / Real.cosh (k * hatEta)) 0 k φ
  rw [heta, hphi]
  linear_combination h1 + h2

/-- Every `ellipticSinMode` satisfies $\partial_\eta^2 + \partial_\varphi^2 = 0$. -/
theorem ellipticSinMode_pde (hatEta : ℝ) (k : ℕ) (η φ : ℝ) :
    deriv (fun η' ↦ deriv (fun t ↦ ellipticSinMode hatEta k t φ) η') η +
      deriv (fun φ' ↦ deriv (fun s ↦ ellipticSinMode hatEta k η s) φ') φ = 0 := by
  have heta : (fun t ↦ ellipticSinMode hatEta k t φ) = fun t ↦
      0 * Real.cosh ((k : ℝ) * t) +
        (Real.sin (k * φ) / Real.sinh (k * hatEta)) * Real.sinh ((k : ℝ) * t) := by
    ext t
    simp [ellipticSinMode_def]
    ring
  have hphi : (fun s ↦ ellipticSinMode hatEta k η s) = fun s ↦
      0 * Real.cos ((k : ℝ) * s) +
        (Real.sinh (k * η) / Real.sinh (k * hatEta)) * Real.sin ((k : ℝ) * s) := by
    ext s
    simp [ellipticSinMode_def]
  have h1 := ellipticRadial_ode_solution 0 (Real.sin (k * φ) / Real.sinh (k * hatEta)) k η
  have h2 := ellipticAngular_ode_solution 0 (Real.sinh (k * η) / Real.sinh (k * hatEta)) k φ
  rw [heta, hphi]
  linear_combination h1 + h2

/-- Evenness of `ellipticCosMode` at $\eta = 0$. -/
theorem ellipticCosMode_zero_even (hatEta : ℝ) (k : ℕ) (φ : ℝ) :
    ellipticCosMode hatEta k 0 (-φ) = ellipticCosMode hatEta k 0 φ := by
  simp [ellipticCosMode_def]

/-- Evenness of `ellipticSinMode` at $\eta = 0$. -/
theorem ellipticSinMode_zero_even (hatEta : ℝ) (k : ℕ) (φ : ℝ) :
    ellipticSinMode hatEta k 0 (-φ) = ellipticSinMode hatEta k 0 φ := by
  simp [ellipticSinMode_def]

/-- Oddness of $\partial_\eta \mathrm{ellipticCosMode}$ at $\eta = 0$. -/
theorem ellipticCosMode_deriv_zero_odd (hatEta : ℝ) (k : ℕ) (φ : ℝ) :
    deriv (fun t ↦ ellipticCosMode hatEta k t (-φ)) 0 =
      -deriv (fun t ↦ ellipticCosMode hatEta k t φ) 0 := by
  have hd : ∀ ψ : ℝ, deriv (fun t ↦ ellipticCosMode hatEta k t ψ) 0 = 0 := by
    intro ψ
    have hmul : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * t) k 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (k : ℝ)
    have h : HasDerivAt (fun t ↦ ellipticCosMode hatEta k t ψ)
        (((k : ℝ) * Real.sinh ((k : ℝ) * 0) / Real.cosh (k * hatEta)) * Real.cos (k * ψ)) 0 := by
      simp_rw [ellipticCosMode_def]
      exact ((hmul.cosh.div_const (Real.cosh (k * hatEta))).mul_const
        (Real.cos (k * ψ))).congr_deriv (by ring)
    rw [h.deriv]
    simp
  rw [hd (-φ), hd φ, neg_zero]

/-- Oddness of $\partial_\eta \mathrm{ellipticSinMode}$ at $\eta = 0$. -/
theorem ellipticSinMode_deriv_zero_odd (hatEta : ℝ) (k : ℕ) (φ : ℝ) :
    deriv (fun t ↦ ellipticSinMode hatEta k t (-φ)) 0 =
      -deriv (fun t ↦ ellipticSinMode hatEta k t φ) 0 := by
  have hd : ∀ ψ : ℝ, deriv (fun t ↦ ellipticSinMode hatEta k t ψ) 0 =
      ((k : ℝ) / Real.sinh (k * hatEta)) * Real.sin (k * ψ) := by
    intro ψ
    have hmul : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * t) k 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (k : ℝ)
    have h : HasDerivAt (fun t ↦ ellipticSinMode hatEta k t ψ)
        (((k : ℝ) * Real.cosh ((k : ℝ) * 0) / Real.sinh (k * hatEta)) * Real.sin (k * ψ)) 0 := by
      simp_rw [ellipticSinMode_def]
      exact ((hmul.sinh.div_const (Real.sinh (k * hatEta))).mul_const
        (Real.sin (k * ψ))).congr_deriv (by ring)
    rw [h.deriv]
    simp
  rw [hd (-φ), hd φ]
  simp [mul_neg]

/-- Boundary evaluation `ellipticCosMode hatEta k hatEta φ = Real.cos (k * φ)`. -/
theorem ellipticCosMode_boundary (hatEta : ℝ) (k : ℕ) (φ : ℝ) :
    ellipticCosMode hatEta k hatEta φ = Real.cos (k * φ) := by
  rw [ellipticCosMode_def, div_self (Real.cosh_pos _).ne', one_mul]

/-- Boundary evaluation `ellipticSinMode hatEta k hatEta φ = Real.sin (k * φ)` for $\hat{\eta} > 0$
and $k \ge 1$. -/
theorem ellipticSinMode_boundary {hatEta : ℝ} (hhat : 0 < hatEta) {k : ℕ} (hk : 1 ≤ k) (φ : ℝ) :
    ellipticSinMode hatEta k hatEta φ = Real.sin (k * φ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  have hsinh_ne : Real.sinh ((k : ℝ) * hatEta) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos hk_pos hhat)).ne'
  rw [ellipticSinMode_def, div_self hsinh_ne, one_mul]

end Papers.arxiv_2109_00144
