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
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.NumericalAnalysis.Approximation.Joukowsky
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Ghizzetti Conformal Annulus Transformation and Polar-Annulus Laplacian

This module formalizes Section 3 of Manfred Marvin Marchione and Enzo Orsingher, *Hitting
distribution of a correlated planar Brownian motion in a disk* (`arXiv:2109.00144v3`), under
standard Lean axioms.

Given an ellipse $E = \{(w, z) \in \mathbb{R}^2 : w^2 / a^2 + z^2 / b^2 < 1\}$ with semi-axes
$0 < b < a$, Ghizzetti's transformation maps the concentric circular annulus
$\{(r, \theta) : q < r < 1,\; 0 \le \theta \le 2\pi\}$ of inner radius
$q = \sqrt{(a - b) / (a + b)}$ onto the slit ellipse
$E \setminus [-\sqrt{a^2 - b^2}, \sqrt{a^2 - b^2}] \times \{0\}$ via
$$w = \left(\frac{a + b}{2} r + \frac{a - b}{2 r}\right) \cos \theta, \qquad
  z = \left(\frac{a + b}{2} r - \frac{a - b}{2 r}\right) \sin \theta.$$
In complex coordinates $\xi = r e^{i\theta}$, this map coincides with the rescaled Joukowsky map
$\zeta = \frac{a + b}{2} \xi + \frac{a - b}{2} \xi^{-1}$. Under this conformal change of
variables, the planar Laplacian pulls back to the polar Laplacian divided by the strictly positive
conformal factor $\Lambda(r, \theta) = \left(\frac{a + b}{2} - \frac{a - b}{2 r^2}\right)^2 +
\frac{(a^2 - b^2) \sin^2 \theta}{r^2}$, while the inner boundary $r = q$ folds onto the
interfocal segment with even trace $f(q, -\theta) = f(q, \theta)$, odd normal derivative
$\partial_r f(q, -\theta) = -\partial_r f(q, \theta)$, and a jump discontinuity of distance
$2 q \sin \theta_0$ across focal crossings.

## Main declarations

* `Papers.arxiv_2109_00144.annulusRadiusQ`: the inner annulus radius
  $q = \sqrt{(a - b) / (a + b)}$.
* `Papers.arxiv_2109_00144.ghizzettiW`, `Papers.arxiv_2109_00144.ghizzettiZ`,
  `Papers.arxiv_2109_00144.ghizzettiVec`: Cartesian coordinates and vector form of the Ghizzetti
  transformation.
* `Papers.arxiv_2109_00144.joukowskyMap`: complex rescaled Joukowsky map
  $\xi \mapsto \frac{a + b}{2} \xi + \frac{a - b}{2} \xi^{-1}$.
* `Papers.arxiv_2109_00144.ghizzettiConformalFactor`,
  `Papers.arxiv_2109_00144.polarLaplacian`: conformal scale factor and polar-coordinate
  Laplacian operator.
* `Papers.arxiv_2109_00144.ghizzettiVec_one_mem_boundary`,
  `Papers.arxiv_2109_00144.ghizzettiVec_q_eq_focal`,
  `Papers.arxiv_2109_00144.ghizzettiVec_mem_confocal_ellipse`,
  `Papers.arxiv_2109_00144.ghizzettiVec_mem_ellipse`: image of the outer boundary, inner focal
  segment, and confocal level ellipses.
* `Papers.arxiv_2109_00144.joukowskyMap_polar_eq`,
  `Papers.arxiv_2109_00144.joukowskyMap_bijOn_annulus`: polar identity and bijectivity of
  `joukowskyMap` from the open annulus $\{q < \|\xi\| < 1\}$ onto the slit ellipse.
* `Papers.arxiv_2109_00144.ghizzetti_mem_hyperbola`: confocal hyperbola relation for fixed
  $\theta$.
* `Papers.arxiv_2109_00144.ghizzetti_focal_even`,
  `Papers.arxiv_2109_00144.ghizzetti_focal_deriv_odd`: evenness and opposite radial slope along
  the focal segment $r = q$.
* `Papers.arxiv_2109_00144.ghizzetti_focal_jump_discontinuity`: jump discontinuity of upper and
  lower slit-ellipse preimages approaching $(\sqrt{a^2 - b^2} \cos \theta_0, \pm \varepsilon)$.
* `Papers.arxiv_2109_00144.ghizzettiConformalFactor_pos`,
  `Papers.arxiv_2109_00144.polarLaplacian_comp_ghizzettiVec`,
  `Papers.arxiv_2109_00144.kolmogorov_pde_comp_ghizzettiVec`: positivity of the conformal factor,
  polar-annulus Laplacian pullback, and transformed Kolmogorov transition PDE.

## Source correspondence

Corresponds to Section 3 (`Mapping the ellipse into a circular annulus`) of
`MarchioneOrsingherManuscript.tex` (`arXiv:2109.00144v3`):
* Ghizzetti map and inner radius (``): `annulusRadiusQ`, `ghizzettiW`,
  `ghizzettiZ`, `ghizzettiVec`, `joukowskyMap`, `joukowskyMap_polar_eq`.
* Boundary, focal segment, and confocal ellipses (``):
  `ghizzettiVec_one_mem_boundary`, `ghizzettiVec_q_eq_focal`, `ghizzettiVec_mem_confocal_ellipse`,
  `ghizzettiVec_mem_ellipse`, `joukowskyMap_bijOn_annulus`.
* Polar-annulus Laplacian identity (display following ``):
  `ghizzettiConformalFactor`, `ghizzettiConformalFactor_pos`, `polarLaplacian`,
  `polarLaplacian_comp_ghizzettiVec`.
* Focal symmetry, radial derivative oddness, and hyperbolas (``, ``,
  Figure 2): `ghizzetti_focal_even`, `ghizzetti_focal_deriv_odd`, `ghizzetti_mem_hyperbola`.
* Transformed Kolmogorov transition PDE and focal-crossing discontinuity (display preceding
  ``, ``): `kolmogorov_pde_comp_ghizzettiVec`,
  `ghizzetti_focal_jump_discontinuity`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2109_00144

/-! ### Definitions and Basic API -/

/-- Inner radius $q = \sqrt{(a - b) / (a + b)}$ of the Ghizzetti circular annulus associated with
an ellipse of semi-axes $a > b > 0$. -/
noncomputable def annulusRadiusQ (a b : ℝ) : ℝ :=
  Real.sqrt ((a - b) / (a + b))

/-- Definitional unfolding of `annulusRadiusQ`. -/
theorem annulusRadiusQ_def (a b : ℝ) :
    annulusRadiusQ a b = Real.sqrt ((a - b) / (a + b)) := rfl

/-- When $a = b$, the inner annulus radius degenerates to $0$. -/
@[simp, grind =]
theorem annulusRadiusQ_self (a : ℝ) : annulusRadiusQ a a = 0 := by
  simp [annulusRadiusQ_def]

/-- The inner annulus radius `annulusRadiusQ a b` is always nonnegative. -/
theorem annulusRadiusQ_nonneg (a b : ℝ) : 0 ≤ annulusRadiusQ a b :=
  Real.sqrt_nonneg _

/-- For $0 < b < a$, the inner annulus radius `annulusRadiusQ a b` is strictly positive. -/
theorem annulusRadiusQ_pos {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    0 < annulusRadiusQ a b := by
  rw [annulusRadiusQ_def]
  exact Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hba) (by linarith))

/-- For $0 < b < a$, the inner annulus radius `annulusRadiusQ a b` is strictly less than $1$. -/
theorem annulusRadiusQ_lt_one {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    annulusRadiusQ a b < 1 := by
  rw [annulusRadiusQ_def, Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by linarith)]
  linarith

/-- For $0 < b < a$, the square of `annulusRadiusQ a b` equals $(a - b) / (a + b)$. -/
theorem annulusRadiusQ_sq {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    annulusRadiusQ a b ^ 2 = (a - b) / (a + b) := by
  rw [annulusRadiusQ_def]
  exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hba.le) (by linarith))

/-- Horizontal coordinate $w(r, \theta) = \left(\frac{a + b}{2} r + \frac{a - b}{2 r}\right)
\cos \theta$ of the Ghizzetti transformation. -/
noncomputable def ghizzettiW (a b r θ : ℝ) : ℝ :=
  ((a + b) / 2 * r + (a - b) / 2 * (1 / r)) * Real.cos θ

/-- Definitional unfolding of `ghizzettiW`. -/
theorem ghizzettiW_def (a b r θ : ℝ) :
    ghizzettiW a b r θ = ((a + b) / 2 * r + (a - b) / 2 * (1 / r)) * Real.cos θ := rfl

/-- Evenness of `ghizzettiW` in the angular variable $\theta$. -/
@[simp, grind =]
theorem ghizzettiW_neg_angle (a b r θ : ℝ) :
    ghizzettiW a b r (-θ) = ghizzettiW a b r θ := by
  simp [ghizzettiW_def]

/-- Evaluation of `ghizzettiW` on the outer unit circle $r = 1$. -/
@[simp, grind =]
theorem ghizzettiW_one (a b θ : ℝ) :
    ghizzettiW a b 1 θ = a * Real.cos θ := by
  rw [ghizzettiW_def]
  ring

/-- Evaluation of `ghizzettiW` on the inner circle $r = q$. -/
theorem ghizzettiW_q {a b : ℝ} (hb : 0 < b) (hba : b < a) (θ : ℝ) :
    ghizzettiW a b (annulusRadiusQ a b) θ = Real.sqrt (a ^ 2 - b ^ 2) * Real.cos θ := by
  have hq : 0 < annulusRadiusQ a b := annulusRadiusQ_pos hb hba
  have hq2 : annulusRadiusQ a b ^ 2 = (a - b) / (a + b) := annulusRadiusQ_sq hb hba
  have hab : a + b ≠ 0 := by linarith
  have hrad : (a + b) / 2 * annulusRadiusQ a b + (a - b) / 2 * (1 / annulusRadiusQ a b) =
      Real.sqrt (a ^ 2 - b ^ 2) := by
    have hnonneg : 0 ≤ (a + b) / 2 * annulusRadiusQ a b +
        (a - b) / 2 * (1 / annulusRadiusQ a b) := by
      have hab_pos : 0 < a + b := by linarith
      have hsub_pos : 0 < a - b := sub_pos.mpr hba
      positivity
    symm
    rw [← Real.sqrt_sq hnonneg]
    congr 1
    have hq_ne : annulusRadiusQ a b ≠ 0 := hq.ne'
    calc
      a ^ 2 - b ^ 2
        = ((a + b) ^ 2 * ((a - b) / (a + b)) + 2 * (a ^ 2 - b ^ 2) +
            (a - b) ^ 2 / ((a - b) / (a + b))) / 4 := by
          have : a - b ≠ 0 := (sub_pos.mpr hba).ne'
          field_simp
          ring
      _ = ((a + b) ^ 2 * annulusRadiusQ a b ^ 2 + 2 * (a ^ 2 - b ^ 2) +
            (a - b) ^ 2 / annulusRadiusQ a b ^ 2) / 4 := by rw [hq2]
      _ = ((a + b) / 2 * annulusRadiusQ a b + (a - b) / 2 * (1 / annulusRadiusQ a b)) ^ 2 := by
          field_simp
          ring
  rw [ghizzettiW_def, hrad]

/-- Vertical coordinate $z(r, \theta) = \left(\frac{a + b}{2} r - \frac{a - b}{2 r}\right)
\sin \theta$ of the Ghizzetti transformation. -/
noncomputable def ghizzettiZ (a b r θ : ℝ) : ℝ :=
  ((a + b) / 2 * r - (a - b) / 2 * (1 / r)) * Real.sin θ

/-- Definitional unfolding of `ghizzettiZ`. -/
theorem ghizzettiZ_def (a b r θ : ℝ) :
    ghizzettiZ a b r θ = ((a + b) / 2 * r - (a - b) / 2 * (1 / r)) * Real.sin θ := rfl

/-- Oddness of `ghizzettiZ` in the angular variable $\theta$. -/
@[simp, grind =]
theorem ghizzettiZ_neg_angle (a b r θ : ℝ) :
    ghizzettiZ a b r (-θ) = -ghizzettiZ a b r θ := by
  simp [ghizzettiZ_def]

/-- Evaluation of `ghizzettiZ` on the outer unit circle $r = 1$. -/
@[simp, grind =]
theorem ghizzettiZ_one (a b θ : ℝ) :
    ghizzettiZ a b 1 θ = b * Real.sin θ := by
  rw [ghizzettiZ_def]
  ring

/-- Vanishing of `ghizzettiZ` on the inner circle $r = q$. -/
theorem ghizzettiZ_q {a b : ℝ} (hb : 0 < b) (hba : b < a) (θ : ℝ) :
    ghizzettiZ a b (annulusRadiusQ a b) θ = 0 := by
  have hq : annulusRadiusQ a b ≠ 0 := (annulusRadiusQ_pos hb hba).ne'
  have hq2 : annulusRadiusQ a b ^ 2 = (a - b) / (a + b) := annulusRadiusQ_sq hb hba
  have hab : a + b ≠ 0 := by linarith
  have hrad : (a + b) / 2 * annulusRadiusQ a b - (a - b) / 2 * (1 / annulusRadiusQ a b) = 0 := by
    have hnum : (a + b) * annulusRadiusQ a b ^ 2 - (a - b) = 0 := by
      rw [hq2]
      field_simp
      ring
    calc
      (a + b) / 2 * annulusRadiusQ a b - (a - b) / 2 * (1 / annulusRadiusQ a b)
        = ((a + b) * annulusRadiusQ a b ^ 2 - (a - b)) / (2 * annulusRadiusQ a b) := by
          field_simp
      _ = 0 := by rw [hnum, zero_div]
  rw [ghizzettiZ_def, hrad, zero_mul]

/-- Vector form $(w(r, \theta), z(r, \theta)) \in \mathbb{R}^2$ of the Ghizzetti map in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ghizzettiVec (a b r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ghizzettiW a b r θ, ghizzettiZ a b r θ]

/-- Definitional unfolding of `ghizzettiVec`. -/
theorem ghizzettiVec_def (a b r θ : ℝ) :
    ghizzettiVec a b r θ = WithLp.toLp 2 ![ghizzettiW a b r θ, ghizzettiZ a b r θ] := rfl

/-- Coordinate evaluation of `ghizzettiVec`. -/
@[simp, grind =]
theorem ghizzettiVec_apply (a b r θ : ℝ) (i : Fin 2) :
    ghizzettiVec a b r θ i = ![ghizzettiW a b r θ, ghizzettiZ a b r θ] i := rfl

/-- First coordinate of `ghizzettiVec`. -/
theorem ghizzettiVec_zero (a b r θ : ℝ) :
    ghizzettiVec a b r θ 0 = ghizzettiW a b r θ := rfl

/-- Second coordinate of `ghizzettiVec`. -/
theorem ghizzettiVec_one (a b r θ : ℝ) :
    ghizzettiVec a b r θ 1 = ghizzettiZ a b r θ := rfl

/-- Rescaled complex Joukowsky map $\xi \mapsto \frac{a + b}{2} \xi + \frac{a - b}{2} \xi^{-1}$
associated with the ellipse semi-axes $a$ and $b$. -/
noncomputable def joukowskyMap (a b : ℝ) (ξ : ℂ) : ℂ :=
  ((a + b) / 2 : ℝ) * ξ + ((a - b) / 2 : ℝ) * ξ⁻¹

/-- Definitional unfolding of `joukowskyMap`. -/
theorem joukowskyMap_def (a b : ℝ) (ξ : ℂ) :
    joukowskyMap a b ξ = ((a + b) / 2 : ℝ) * ξ + ((a - b) / 2 : ℝ) * ξ⁻¹ := rfl

/-- Totalized value of `joukowskyMap` at the origin. -/
@[simp, grind =]
theorem joukowskyMap_zero (a b : ℝ) : joukowskyMap a b 0 = 0 := by
  simp [joukowskyMap_def]

/-- Oddness of `joukowskyMap` under negation. -/
@[simp, grind =]
theorem joukowskyMap_neg (a b : ℝ) (ξ : ℂ) :
    joukowskyMap a b (-ξ) = -joukowskyMap a b ξ := by
  rw [joukowskyMap_def, joukowskyMap_def, inv_neg]
  ring

/-- Commutation of `joukowskyMap` with complex conjugation. -/
@[simp, grind =]
theorem joukowskyMap_conj (a b : ℝ) (ξ : ℂ) :
    joukowskyMap a b (starRingEnd ℂ ξ) = starRingEnd ℂ (joukowskyMap a b ξ) := by
  rw [joukowskyMap_def, joukowskyMap_def, map_add, map_mul, map_mul, map_inv₀,
    Complex.conj_ofReal, Complex.conj_ofReal]

/-- Conformal pullback factor
$\left(\frac{a + b}{2} - \frac{a - b}{2 r^2}\right)^2 + \frac{(a^2 - b^2) \sin^2 \theta}{r^2}$
relating the polar-annulus Laplacian to the Cartesian planar Laplacian. -/
noncomputable def ghizzettiConformalFactor (a b r θ : ℝ) : ℝ :=
  ((a + b) / 2 - (a - b) / 2 * (1 / r ^ 2)) ^ 2 + (a ^ 2 - b ^ 2) * Real.sin θ ^ 2 / r ^ 2

/-- Definitional unfolding of `ghizzettiConformalFactor`. -/
theorem ghizzettiConformalFactor_def (a b r θ : ℝ) :
    ghizzettiConformalFactor a b r θ =
      ((a + b) / 2 - (a - b) / 2 * (1 / r ^ 2)) ^ 2 +
        (a ^ 2 - b ^ 2) * Real.sin θ ^ 2 / r ^ 2 := rfl

/-- Evenness of `ghizzettiConformalFactor` in the angular coordinate $\theta$. -/
@[simp, grind =]
theorem ghizzettiConformalFactor_neg_angle (a b r θ : ℝ) :
    ghizzettiConformalFactor a b r (-θ) = ghizzettiConformalFactor a b r θ := by
  simp [ghizzettiConformalFactor_def]

/-- Planar Laplacian in polar coordinates $(r, \theta)$:
$\frac{\partial^2 f}{\partial r^2} + \frac{1}{r} \frac{\partial f}{\partial r} +
\frac{1}{r^2} \frac{\partial^2 f}{\partial \theta^2}$. -/
noncomputable def polarLaplacian (f : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  deriv (fun s ↦ deriv (fun t ↦ f t θ) s) r + (1 / r) * deriv (fun t ↦ f t θ) r +
    (1 / r ^ 2) * deriv (fun ψ ↦ deriv (fun φ ↦ f r φ) ψ) θ

/-- Definitional unfolding of `polarLaplacian`. -/
theorem polarLaplacian_def (f : ℝ → ℝ → ℝ) (r θ : ℝ) :
    polarLaplacian f r θ =
      deriv (fun s ↦ deriv (fun t ↦ f t θ) s) r + (1 / r) * deriv (fun t ↦ f t θ) r +
        (1 / r ^ 2) * deriv (fun ψ ↦ deriv (fun φ ↦ f r φ) ψ) θ := rfl

/-- The polar Laplacian of a constant function vanishes everywhere. -/
theorem polarLaplacian_const (c r θ : ℝ) :
    polarLaplacian (fun _ _ ↦ c) r θ = 0 := by
  simp [polarLaplacian_def]

/-- The polar Laplacian of the zero function vanishes everywhere. -/
@[simp, grind =]
theorem polarLaplacian_zero (r θ : ℝ) :
    polarLaplacian 0 r θ = 0 :=
  polarLaplacian_const 0 r θ

/-! ### Geometry of the Ghizzetti Map: Boundary, Focal Segment, Confocal Ellipses, Hyperbolas -/

/-- The outer boundary circle $r = 1$ maps into the ellipse boundary
$w^2 / a^2 + z^2 / b^2 = 1$. -/
theorem ghizzettiVec_one_mem_boundary {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (θ : ℝ) :
    (ghizzettiVec a b 1 θ 0) ^ 2 / a ^ 2 + (ghizzettiVec a b 1 θ 1) ^ 2 / b ^ 2 = 1 := by
  simp only [ghizzettiVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ghizzettiW_one, ghizzettiZ_one]
  rw [mul_pow, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 ha),
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hb)]
  exact Real.cos_sq_add_sin_sq θ

/-- For $a > 0$ and $b > 0$, the outer boundary circle $r = 1$ surjects onto the ellipse
$w^2 / a^2 + z^2 / b^2 = 1$. -/
theorem ghizzettiVec_one_surj_boundary {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : (p 0) ^ 2 / a ^ 2 + (p 1) ^ 2 / b ^ 2 = 1) :
    ∃ θ ∈ Set.Icc 0 (2 * Real.pi), ghizzettiVec a b 1 θ = p := by
  let u : ℂ := ⟨p 0 / a, p 1 / b⟩
  have hnsq : Complex.normSq u = 1 := by
    rw [Complex.normSq_apply]
    change (p 0 / a) * (p 0 / a) + (p 1 / b) * (p 1 / b) = 1
    linear_combination hp
  have hnorm : ‖u‖ = 1 := by
    rw [Complex.norm_def, hnsq, Real.sqrt_one]
  let θ : ℝ := if 0 ≤ u.arg then u.arg else u.arg + 2 * Real.pi
  have hθ_mem : θ ∈ Set.Icc 0 (2 * Real.pi) := by
    dsimp [θ]
    split_ifs with h0
    · exact ⟨h0, (Complex.arg_le_pi u).trans (by linarith [Real.pi_pos])⟩
    · push Not at h0
      exact ⟨by linarith [Complex.neg_pi_lt_arg u], by linarith⟩
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) = u := by
    have hbase : Complex.exp ((u.arg : ℂ) * Complex.I) = u := by
      simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I u
    dsimp [θ]
    split_ifs with h0
    · exact hbase
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.exp_two_pi_mul_I, mul_one, hbase]
  have hcos : Real.cos θ = p 0 / a := by
    simpa [u] using congr_arg Complex.re hexp
  have hsin : Real.sin θ = p 1 / b := by
    simpa [u] using congr_arg Complex.im hexp
  refine ⟨θ, hθ_mem, ?_⟩
  ext i
  fin_cases i
  · simp [hcos, mul_div_cancel₀ _ ha.ne']
  · simp [hsin, mul_div_cancel₀ _ hb.ne']

/-- For $0 < b < a$, the inner circle $r = q$ maps onto the interfocal segment
$(\sqrt{a^2 - b^2} \cos \theta, 0)$. -/
theorem ghizzettiVec_q_eq_focal {a b : ℝ} (hb : 0 < b) (hba : b < a) (θ : ℝ) :
    ghizzettiVec a b (annulusRadiusQ a b) θ =
      WithLp.toLp 2 ![Real.sqrt (a ^ 2 - b ^ 2) * Real.cos θ, 0] := by
  ext i
  fin_cases i
  · simp [ghizzettiW_q hb hba]
  · simp [ghizzettiZ_q hb hba]

/-- Opposite angles $\theta$ and $-\theta$ on the inner circle $r = q$ map to the same focal
point. -/
theorem ghizzettiVec_q_neg_angle {a b : ℝ} (hb : 0 < b) (hba : b < a) (θ : ℝ) :
    ghizzettiVec a b (annulusRadiusQ a b) (-θ) = ghizzettiVec a b (annulusRadiusQ a b) θ := by
  rw [ghizzettiVec_q_eq_focal hb hba (-θ), ghizzettiVec_q_eq_focal hb hba θ, Real.cos_neg]

/-- Confocal semi-axes relation: for any $r \neq 0$, the squared semi-axes of the Ghizzetti level
curve differ by $a^2 - b^2$. -/
theorem ghizzetti_semiAxes_sq_sub {a b r : ℝ} (hr : r ≠ 0) :
    ((a + b) / 2 * r + (a - b) / 2 * (1 / r)) ^ 2 -
      ((a + b) / 2 * r - (a - b) / 2 * (1 / r)) ^ 2 = a ^ 2 - b ^ 2 := by
  field_simp
  ring

/-- For $0 < b < a$ and $q < r$, `ghizzettiVec a b r θ` lies on the confocal ellipse with semi-axes
$\frac{a + b}{2} r + \frac{a - b}{2 r}$ and $\frac{a + b}{2} r - \frac{a - b}{2 r}$. -/
theorem ghizzettiVec_mem_confocal_ellipse {a b r : ℝ} (hb : 0 < b) (hba : b < a)
    (hr : annulusRadiusQ a b < r) (θ : ℝ) :
    (ghizzettiVec a b r θ 0) ^ 2 /
        ((a + b) / 2 * r + (a - b) / 2 * (1 / r)) ^ 2 +
      (ghizzettiVec a b r θ 1) ^ 2 /
        ((a + b) / 2 * r - (a - b) / 2 * (1 / r)) ^ 2 = 1 := by
  have hq : 0 < annulusRadiusQ a b := annulusRadiusQ_pos hb hba
  have hr0 : 0 < r := hq.trans hr
  have hq2 : annulusRadiusQ a b ^ 2 < r ^ 2 := pow_lt_pow_left₀ hr hq.le two_ne_zero
  rw [annulusRadiusQ_sq hb hba] at hq2
  have hab : 0 < a + b := by linarith
  have hsub : 0 < a - b := sub_pos.mpr hba
  have hA : (a + b) / 2 * r + (a - b) / 2 * (1 / r) ≠ 0 := by positivity
  have hB : 0 < (a + b) / 2 * r - (a - b) / 2 * (1 / r) := by
    have hnum : 0 < (a + b) * r ^ 2 - (a - b) := by
      have := (div_lt_iff₀ hab).mp hq2
      linarith
    have heq : (a + b) / 2 * r - (a - b) / 2 * (1 / r) =
        ((a + b) * r ^ 2 - (a - b)) / (2 * r) := by
      field_simp
    rw [heq]
    positivity
  simp only [ghizzettiVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ghizzettiW_def, ghizzettiZ_def]
  rw [mul_pow, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hA),
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hB.ne')]
  exact Real.cos_sq_add_sin_sq θ

/-- For $0 < b < a$ and $q < r < 1$, `ghizzettiVec a b r θ` lies strictly inside the open ellipse
$w^2 / a^2 + z^2 / b^2 < 1$. -/
theorem ghizzettiVec_mem_ellipse {a b r : ℝ} (hb : 0 < b) (hba : b < a)
    (hr_gt : annulusRadiusQ a b < r) (hr_lt : r < 1) (θ : ℝ) :
    (ghizzettiVec a b r θ 0) ^ 2 / a ^ 2 + (ghizzettiVec a b r θ 1) ^ 2 / b ^ 2 < 1 := by
  have ha : 0 < a := hb.trans hba
  have hq_pos : 0 < annulusRadiusQ a b := annulusRadiusQ_pos hb hba
  have hq_lt1 : annulusRadiusQ a b < 1 := annulusRadiusQ_lt_one hb hba
  have hr0 : 0 < r := hq_pos.trans hr_gt
  have hq2 : annulusRadiusQ a b ^ 2 = (a - b) / (a + b) := annulusRadiusQ_sq hb hba
  have hab : 0 < a + b := by linarith
  have hsub : 0 < a - b := sub_pos.mpr hba
  have hq2_lt_q : annulusRadiusQ a b ^ 2 < annulusRadiusQ a b := by nlinarith
  have hq2_lt_r : (a - b) / (a + b) < r := hq2 ▸ hq2_lt_q.trans hr_gt
  have hA_pos : 0 < (a + b) / 2 * r + (a - b) / 2 * (1 / r) := by positivity
  have hA_lt : (a + b) / 2 * r + (a - b) / 2 * (1 / r) < a := by
    have hdiff : a - ((a + b) / 2 * r + (a - b) / 2 * (1 / r)) =
        (1 - r) * ((a + b) * r - (a - b)) / (2 * r) := by
      field_simp
      ring
    have hnum1 : 0 < 1 - r := sub_pos.mpr hr_lt
    have hnum2 : 0 < (a + b) * r - (a - b) := by
      have := (div_lt_iff₀ hab).mp hq2_lt_r
      linarith
    have : 0 < (1 - r) * ((a + b) * r - (a - b)) / (2 * r) := by positivity
    linarith
  have hB_pos : 0 < (a + b) / 2 * r - (a - b) / 2 * (1 / r) := by
    have hq2_r2 : (a - b) / (a + b) < r ^ 2 :=
      hq2 ▸ pow_lt_pow_left₀ hr_gt hq_pos.le two_ne_zero
    have heq : (a + b) / 2 * r - (a - b) / 2 * (1 / r) =
        ((a + b) * r ^ 2 - (a - b)) / (2 * r) := by
      field_simp
    rw [heq]
    have : 0 < (a + b) * r ^ 2 - (a - b) := by
      have := (div_lt_iff₀ hab).mp hq2_r2
      linarith
    positivity
  have hB_lt : (a + b) / 2 * r - (a - b) / 2 * (1 / r) < b := by
    have hdiff : b - ((a + b) / 2 * r - (a - b) / 2 * (1 / r)) =
        (1 - r) * ((a + b) * r + (a - b)) / (2 * r) := by
      field_simp
      ring
    have : 0 < (1 - r) * ((a + b) * r + (a - b)) / (2 * r) := by
      have : 0 < 1 - r := sub_pos.mpr hr_lt
      positivity
    linarith
  set A := (a + b) / 2 * r + (a - b) / 2 * (1 / r)
  set B := (a + b) / 2 * r - (a - b) / 2 * (1 / r)
  have hA2 : A ^ 2 < a ^ 2 := pow_lt_pow_left₀ hA_lt hA_pos.le two_ne_zero
  have hB2 : B ^ 2 < b ^ 2 := pow_lt_pow_left₀ hB_lt hB_pos.le two_ne_zero
  have hA_div : A ^ 2 / a ^ 2 < 1 := (div_lt_one (sq_pos_of_pos ha)).mpr hA2
  have hB_div : B ^ 2 / b ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hb)).mpr hB2
  let c := min (1 - A ^ 2 / a ^ 2) (1 - B ^ 2 / b ^ 2)
  have hc : 0 < c := lt_min (sub_pos.mpr hA_div) (sub_pos.mpr hB_div)
  simp only [ghizzettiVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ghizzettiW_def, ghizzettiZ_def]
  have hgap : 1 - ((A * Real.cos θ) ^ 2 / a ^ 2 + (B * Real.sin θ) ^ 2 / b ^ 2) =
      (1 - A ^ 2 / a ^ 2) * Real.cos θ ^ 2 + (1 - B ^ 2 / b ^ 2) * Real.sin θ ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq θ
    field_simp
    linear_combination -a ^ 2 * b ^ 2 * hcs
  have hge : c ≤ (1 - A ^ 2 / a ^ 2) * Real.cos θ ^ 2 +
      (1 - B ^ 2 / b ^ 2) * Real.sin θ ^ 2 := by
    calc
      c = c * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = c * Real.cos θ ^ 2 + c * Real.sin θ ^ 2 := by ring
      _ ≤ (1 - A ^ 2 / a ^ 2) * Real.cos θ ^ 2 + (1 - B ^ 2 / b ^ 2) * Real.sin θ ^ 2 := by
          gcongr
          · exact min_le_left _ _
          · exact min_le_right _ _
  linarith

/-- Polar form of `joukowskyMap`: evaluating at `r * exp (θ * I)` recovers
`ghizzettiW a b r θ + ghizzettiZ a b r θ * I`. -/
theorem joukowskyMap_polar_eq (a b r θ : ℝ) :
    joukowskyMap a b ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (ghizzettiW a b r θ : ℂ) + (ghizzettiZ a b r θ : ℂ) * Complex.I := by
  have hinv : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      ((1 / r : ℝ) : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_inv, ← Complex.exp_neg, ← Complex.ofReal_inv, one_div]
    congr 2
    push_cast
    ring
  rw [joukowskyMap_def, hinv, ghizzettiW_def, ghizzettiZ_def]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.I_re, Complex.I_im, mul_zero,
      add_zero]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.I_re, Complex.I_im, mul_one,
      mul_zero]
    ring

private lemma focal_scale_identities {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    let q := annulusRadiusQ a b
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    0 < c ∧ c * q = a - b ∧ c * q⁻¹ = a + b ∧
      Complex.bernsteinSemiMajor q⁻¹ = a / c ∧ Complex.bernsteinSemiMinor q⁻¹ = b / c := by
  intro q c
  have hsub : 0 < a - b := sub_pos.mpr hba
  have hab : 0 < a + b := by linarith
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
  have hc2 : c ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have hq_pos : 0 < q := annulusRadiusQ_pos hb hba
  have hq2 : q ^ 2 = (a - b) / (a + b) := annulusRadiusQ_sq hb hba
  have hcq_sq : (c * q) ^ 2 = (a - b) ^ 2 := by
    rw [mul_pow, hc2, hq2]
    field_simp
    ring
  have hcq : c * q = a - b := by
    nlinarith [mul_pos hc_pos hq_pos]
  have hcq_inv : c * q⁻¹ = a + b := by
    have hq_ne : q ≠ 0 := hq_pos.ne'
    have hmul : (c * q⁻¹) * q = (a + b) * q := by
      calc
        (c * q⁻¹) * q = c * (q⁻¹ * q) := by ring
        _ = c := by rw [inv_mul_cancel₀ hq_ne, mul_one]
        _ = (a + b) * q := by
          have h1 : (c * q) * (a + b) = (a - b) * (a + b) := by rw [hcq]
          have h2 : c ^ 2 = (a - b) * (a + b) := by linarith
          nlinarith
    exact mul_right_cancel₀ hq_ne hmul
  have hsmaj : Complex.bernsteinSemiMajor q⁻¹ = a / c := by
    rw [Complex.bernsteinSemiMajor_def, inv_inv]
    have hc_ne : c ≠ 0 := hc_pos.ne'
    calc
      (q⁻¹ + q) / 2 = (c * q⁻¹ + c * q) / (2 * c) := by field_simp
      _ = ((a + b) + (a - b)) / (2 * c) := by rw [hcq_inv, hcq]
      _ = a / c := by ring
  have hsmin : Complex.bernsteinSemiMinor q⁻¹ = b / c := by
    rw [Complex.bernsteinSemiMinor_def, inv_inv]
    have hc_ne : c ≠ 0 := hc_pos.ne'
    calc
      (q⁻¹ - q) / 2 = (c * q⁻¹ - c * q) / (2 * c) := by field_simp
      _ = ((a + b) - (a - b)) / (2 * c) := by rw [hcq_inv, hcq]
      _ = b / c := by ring
  exact ⟨hc_pos, hcq, hcq_inv, hsmaj, hsmin⟩

private lemma joukowskyMap_eq_scale_joukowsky {a b : ℝ} (hb : 0 < b) (hba : b < a) (ξ : ℂ) :
    joukowskyMap a b ξ =
      (Real.sqrt (a ^ 2 - b ^ 2) : ℂ) *
        Complex.joukowsky (((annulusRadiusQ a b)⁻¹ : ℝ) * ξ) := by
  obtain ⟨_, hcq, hcq_inv, _, _⟩ := focal_scale_identities hb hba
  set q := annulusRadiusQ a b
  set c := Real.sqrt (a ^ 2 - b ^ 2)
  rw [joukowskyMap_def, Complex.joukowsky_def, mul_inv, ← Complex.ofReal_inv, inv_inv]
  have h1 : (c : ℂ) * (((q⁻¹ : ℝ) : ℂ) * ξ + (q : ℂ) * ξ⁻¹) / 2 =
      ((c * q⁻¹ : ℝ) : ℂ) * ξ / 2 + ((c * q : ℝ) : ℂ) * ξ⁻¹ / 2 := by
    push_cast
    ring
  rw [mul_div_assoc', h1, hcq_inv, hcq]
  push_cast
  ring

/-- For $0 < b < a$, `joukowskyMap a b` maps the open annulus `{ξ : ℂ | q < ‖ξ‖ ∧ ‖ξ‖ < 1}`
bijectively onto the slit ellipse
`{ζ : ℂ | ζ.re ^ 2 / a ^ 2 + ζ.im ^ 2 / b ^ 2 < 1} \ {ζ : ℂ | ζ.im = 0 ∧ |ζ.re| ≤ √(a^2 - b^2)}`. -/
theorem joukowskyMap_bijOn_annulus {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    Set.BijOn (joukowskyMap a b)
      {ξ : ℂ | annulusRadiusQ a b < ‖ξ‖ ∧ ‖ξ‖ < 1}
      ({ζ : ℂ | ζ.re ^ 2 / a ^ 2 + ζ.im ^ 2 / b ^ 2 < 1} \
        {ζ : ℂ | ζ.im = 0 ∧ |ζ.re| ≤ Real.sqrt (a ^ 2 - b ^ 2)}) := by
  obtain ⟨hc_pos, _, _, hsmaj, hsmin⟩ := focal_scale_identities hb hba
  set q := annulusRadiusQ a b
  set c := Real.sqrt (a ^ 2 - b ^ 2)
  have hq_pos : 0 < q := annulusRadiusQ_pos hb hba
  have hq_lt1 : q < 1 := annulusRadiusQ_lt_one hb hba
  have hρ_gt1 : 1 < q⁻¹ := one_lt_inv₀ hq_pos |>.mpr hq_lt1
  have ha : 0 < a := hb.trans hba
  have h1 : Set.BijOn (fun ξ : ℂ ↦ ((q⁻¹ : ℝ) : ℂ) * ξ)
      {ξ : ℂ | q < ‖ξ‖ ∧ ‖ξ‖ < 1} {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < q⁻¹} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ξ ⟨hξ1, hξ2⟩
      simp only [Set.mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hq_pos)]
      refine ⟨(lt_inv_mul_iff₀ hq_pos).mpr (by simpa using hξ1), ?_⟩
      simpa using mul_lt_mul_of_pos_left hξ2 (inv_pos.mpr hq_pos)
    · intro ξ₁ _ ξ₂ _ heq
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hq_pos.ne')) heq
    · rintro w ⟨hw1, hw2⟩
      refine ⟨(q : ℂ) * w, ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hq_pos]
        refine ⟨by simpa using mul_lt_mul_of_pos_left hw1 hq_pos, ?_⟩
        calc
          q * ‖w‖ < q * q⁻¹ := mul_lt_mul_of_pos_left hw2 hq_pos
          _ = 1 := mul_inv_cancel₀ hq_pos.ne'
      · dsimp only
        rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hq_pos.ne',
          Complex.ofReal_one, one_mul]
  have h2 := Complex.bijOn_joukowsky_annulus hρ_gt1
  have h3 : Set.BijOn (fun z : ℂ ↦ (c : ℂ) * z)
      (Complex.bernsteinEllipse q⁻¹ \ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1))
      ({ζ : ℂ | ζ.re ^ 2 / a ^ 2 + ζ.im ^ 2 / b ^ 2 < 1} \
        {ζ : ℂ | ζ.im = 0 ∧ |ζ.re| ≤ c}) := by
    have hmem_ell : ∀ z : ℂ, ((c : ℂ) * z).re ^ 2 / a ^ 2 + ((c : ℂ) * z).im ^ 2 / b ^ 2 < 1 ↔
        z ∈ Complex.bernsteinEllipse q⁻¹ := by
      intro z
      rw [Complex.mem_bernsteinEllipse_iff hρ_gt1, hsmaj, hsmin, Complex.mul_re, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      have hc_ne : c ≠ 0 := hc_pos.ne'
      have ha_ne : a ≠ 0 := ha.ne'
      have hb_ne : b ≠ 0 := hb.ne'
      have hrew : (c * z.re) ^ 2 / a ^ 2 + (c * z.im) ^ 2 / b ^ 2 =
          (z.re / (a / c)) ^ 2 + (z.im / (b / c)) ^ 2 := by
        field_simp
      rw [hrew]
    have hmem_seg : ∀ z : ℂ, (((c : ℂ) * z).im = 0 ∧ |((c : ℂ) * z).re| ≤ c) ↔
        z ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
      intro z
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, sub_zero, mul_eq_zero, hc_pos.ne', false_or, abs_mul, abs_of_pos hc_pos,
        mul_le_iff_le_one_right hc_pos, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨hz_im, hz_re⟩
        exact ⟨z.re, abs_le.mp hz_re, Complex.ext rfl hz_im.symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨rfl, abs_le.mpr hx⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro z ⟨hzE, hzS⟩
      exact ⟨(hmem_ell z).mpr hzE, fun h ↦ hzS ((hmem_seg z).mp h)⟩
    · intro z₁ _ z₂ _ heq
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne') heq
    · rintro ζ ⟨hζE, hζS⟩
      refine ⟨((c⁻¹ : ℝ) : ℂ) * ζ, ⟨?_, ?_⟩, ?_⟩
      · rw [← hmem_ell, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_pos.ne',
          Complex.ofReal_one, one_mul]
        exact hζE
      · intro h
        apply hζS
        rw [← hmem_seg] at h
        rwa [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_pos.ne',
          Complex.ofReal_one, one_mul] at h
      · dsimp only
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_pos.ne',
          Complex.ofReal_one, one_mul]
  have hcomp := h3.comp (h2.comp h1)
  refine hcomp.congr fun ξ _ ↦ ?_
  exact (joukowskyMap_eq_scale_joukowsky hb hba ξ).symm

/-- For $r \neq 0$ and $\theta$ away from the coordinate axes ($\cos \theta \neq 0$ and
$\sin \theta \neq 0$), the Ghizzetti image $(w, z)$ lies on the confocal hyperbola
$w^2 / \cos^2 \theta - z^2 / \sin^2 \theta = a^2 - b^2$. -/
theorem ghizzetti_mem_hyperbola (a b r θ : ℝ) (hr : r ≠ 0) (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) :
    ghizzettiW a b r θ ^ 2 / Real.cos θ ^ 2 - ghizzettiZ a b r θ ^ 2 / Real.sin θ ^ 2 =
      a ^ 2 - b ^ 2 := by
  rw [ghizzettiW_def, ghizzettiZ_def, mul_pow, mul_pow,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 hcos), mul_div_cancel_right₀ _ (pow_ne_zero 2 hsin)]
  exact ghizzetti_semiAxes_sq_sub hr

/-! ### Focal Symmetry, Opposite Radial Slopes, and Jump Discontinuity -/

private lemma toLp_fin2_eq (x y : ℝ) :
    WithLp.toLp 2 ![x, y] =
      x • EuclideanSpace.basisFun (Fin 2) ℝ 0 + y • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

private lemma hasDerivAt_toLp_fin2 {w z : ℝ → ℝ} {w' z' t₀ : ℝ}
    (hw : HasDerivAt w w' t₀) (hz : HasDerivAt z z' t₀) :
    HasDerivAt (fun t ↦ WithLp.toLp 2 ![w t, z t]) (WithLp.toLp 2 ![w', z']) t₀ := by
  simp_rw [toLp_fin2_eq]
  exact (hw.smul_const _).add (hz.smul_const _)

private lemma hasDerivAt_ghizzettiW_r (a b r θ : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun s ↦ ghizzettiW a b s θ)
      (((a + b) / 2 - (a - b) / 2 * (1 / r ^ 2)) * Real.cos θ) r := by
  simp_rw [ghizzettiW_def]
  have h1 : HasDerivAt (fun s : ℝ ↦ (a + b) / 2 * s) ((a + b) / 2) r := by
    simpa using (hasDerivAt_id r).const_mul ((a + b) / 2)
  have h2 : HasDerivAt (fun s : ℝ ↦ (a - b) / 2 * (1 / s)) (-((a - b) / 2 * (1 / r ^ 2))) r := by
    have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-1 / r ^ 2) r := by
      convert hasDerivAt_inv hr using 1
      · ext s
        exact one_div s
      · rw [neg_div, one_div]
    convert hinv.const_mul ((a - b) / 2) using 1
    ring
  convert (h1.add h2).mul_const (Real.cos θ) using 1

private lemma hasDerivAt_ghizzettiZ_r (a b r θ : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun s ↦ ghizzettiZ a b s θ)
      (((a + b) / 2 + (a - b) / 2 * (1 / r ^ 2)) * Real.sin θ) r := by
  simp_rw [ghizzettiZ_def]
  have h1 : HasDerivAt (fun s : ℝ ↦ (a + b) / 2 * s) ((a + b) / 2) r := by
    simpa using (hasDerivAt_id r).const_mul ((a + b) / 2)
  have h2 : HasDerivAt (fun s : ℝ ↦ (a - b) / 2 * (1 / s)) (-((a - b) / 2 * (1 / r ^ 2))) r := by
    have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-1 / r ^ 2) r := by
      convert hasDerivAt_inv hr using 1
      · ext s
        exact one_div s
      · rw [neg_div, one_div]
    convert hinv.const_mul ((a - b) / 2) using 1
    ring
  convert (h1.sub h2).mul_const (Real.sin θ) using 1
  ring

/-- Radial tangent vector of `ghizzettiVec` along the inner circle $r = q$: the horizontal
component vanishes and the vertical component equals $(a + b) \sin \theta$. -/
theorem ghizzettiVec_q_hasDerivAt {a b : ℝ} (hb : 0 < b) (hba : b < a) (θ : ℝ) :
    HasDerivAt (fun r ↦ ghizzettiVec a b r θ)
      (WithLp.toLp 2 ![0, (a + b) * Real.sin θ]) (annulusRadiusQ a b) := by
  set q := annulusRadiusQ a b
  have hq : q ≠ 0 := (annulusRadiusQ_pos hb hba).ne'
  have hq2 : q ^ 2 = (a - b) / (a + b) := annulusRadiusQ_sq hb hba
  have hab : a + b ≠ 0 := by linarith
  have hsub : a - b ≠ 0 := (sub_pos.mpr hba).ne'
  have hw0 : ((a + b) / 2 - (a - b) / 2 * (1 / q ^ 2)) * Real.cos θ = 0 := by
    have : (a + b) / 2 - (a - b) / 2 * (1 / q ^ 2) = 0 := by
      rw [hq2]
      field_simp
      ring
    rw [this, zero_mul]
  have hz0 : ((a + b) / 2 + (a - b) / 2 * (1 / q ^ 2)) * Real.sin θ = (a + b) * Real.sin θ := by
    have : (a + b) / 2 + (a - b) / 2 * (1 / q ^ 2) = a + b := by
      rw [hq2]
      field_simp
      ring
    rw [this]
  exact hasDerivAt_toLp_fin2
    (hw0 ▸ hasDerivAt_ghizzettiW_r a b q θ hq)
    (hz0 ▸ hasDerivAt_ghizzettiZ_r a b q θ hq)

/-- Evenness on the inner circle $r = q$: for any function $u$ on $\mathbb{R}^2$, its pullback
$f(r, \theta) = u(\mathrm{ghizzettiVec}(a, b, r, \theta))$ satisfies
$f(q, -\theta) = f(q, \theta)$. -/
theorem ghizzetti_focal_even {a b : ℝ} (hb : 0 < b) (hba : b < a) (θ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    u (ghizzettiVec a b (annulusRadiusQ a b) (-θ)) = u (ghizzettiVec a b (annulusRadiusQ a b) θ) :=
  congrArg u (ghizzettiVec_q_neg_angle hb hba θ)

/-- Oddness of the radial derivative on $r = q$: if $u$ is differentiable at
`ghizzettiVec a b q θ`, then the radial derivatives at $(q, -\theta)$ and $(q, \theta)$ are
opposite. -/
theorem ghizzetti_focal_deriv_odd {a b : ℝ} (hb : 0 < b) (hba : b < a) (θ : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : DifferentiableAt ℝ u (ghizzettiVec a b (annulusRadiusQ a b) θ)) :
    deriv (fun r ↦ u (ghizzettiVec a b r (-θ))) (annulusRadiusQ a b) =
      -deriv (fun r ↦ u (ghizzettiVec a b r θ)) (annulusRadiusQ a b) := by
  set q := annulusRadiusQ a b
  have h1 : HasDerivAt (fun r ↦ u (ghizzettiVec a b r θ))
      (fderiv ℝ u (ghizzettiVec a b q θ) (WithLp.toLp 2 ![0, (a + b) * Real.sin θ])) q :=
    hu.hasFDerivAt.comp_hasDerivAt q (ghizzettiVec_q_hasDerivAt hb hba θ)
  have hu' : DifferentiableAt ℝ u (ghizzettiVec a b q (-θ)) := by
    rwa [ghizzettiVec_q_neg_angle hb hba θ]
  have hneg_vec : WithLp.toLp 2 ![0, (a + b) * Real.sin (-θ)] =
      -(WithLp.toLp 2 ![0, (a + b) * Real.sin θ] : EuclideanSpace ℝ (Fin 2)) := by
    ext i
    fin_cases i <;> simp
  have h2 : HasDerivAt (fun r ↦ u (ghizzettiVec a b r (-θ)))
      (fderiv ℝ u (ghizzettiVec a b q θ) (-(WithLp.toLp 2 ![0, (a + b) * Real.sin θ]))) q := by
    have hcomp := hu'.hasFDerivAt.comp_hasDerivAt q (ghizzettiVec_q_hasDerivAt hb hba (-θ))
    rwa [ghizzettiVec_q_neg_angle hb hba θ, hneg_vec] at hcomp
  rw [h1.deriv, h2.deriv, map_neg]

private lemma tendsto_norm_of_joukowsky_branch {θ₀ s c : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hs : s ^ 2 = 1) (hc : 0 < c) {w : ℝ → ℂ}
    (hw : ∀ᶠ ε in 𝓝[>] 0,
      1 < ‖w ε‖ ∧ Complex.joukowsky (w ε) = (Real.cos θ₀ : ℂ) + ((s * ε / c : ℝ) : ℂ) * Complex.I) :
    Tendsto (fun ε ↦ ‖w ε‖) (𝓝[>] 0) (𝓝 1) := by
  have hsin_pos : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀.1 hθ₀.2
  have hbound : ∀ᶠ ε in 𝓝[>] 0,
      0 ≤ ‖w ε‖ - 1 ∧ ‖w ε‖ - 1 ≤ (2 * Real.sqrt 2 / (c * Real.sin θ₀)) * ε := by
    filter_upwards [hw, self_mem_nhdsWithin,
      Ioo_mem_nhdsGT (mul_pos hc (half_pos hsin_pos))] with ε ⟨hr1, hJ⟩ (hε : 0 < ε) hε_small
    have hr0 : 0 < ‖w ε‖ := zero_lt_one.trans hr1
    have hnsq : Complex.normSq (w ε) = ‖w ε‖ ^ 2 := Complex.normSq_eq_norm_sq (w ε)
    have hJre : (Complex.joukowsky (w ε)).re = Real.cos θ₀ := by
      rw [hJ]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    have hJim : (Complex.joukowsky (w ε)).im = s * ε / c := by
      rw [hJ]
      simp
    have hJre_f : (Complex.joukowsky (w ε)).re =
        ((w ε).re / ‖w ε‖) * ((‖w ε‖ + ‖w ε‖⁻¹) / 2) := by
      rw [Complex.joukowsky_def]
      simp only [Complex.div_ofNat_re, Complex.add_re, Complex.inv_re, hnsq]
      field_simp
    have hJim_f : (Complex.joukowsky (w ε)).im =
        ((w ε).im / ‖w ε‖) * ((‖w ε‖ - ‖w ε‖⁻¹) / 2) := by
      rw [Complex.joukowsky_def]
      simp only [Complex.div_ofNat_im, Complex.add_im, Complex.inv_im, hnsq]
      field_simp
      ring
    set r := ‖w ε‖
    set t := (r - r⁻¹) / 2
    set y := s * ε / c
    have ht_pos : 0 < t := by
      have : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
      dsimp [t]
      linarith
    have hunit : (w ε).re ^ 2 + (w ε).im ^ 2 = r ^ 2 := by
      rw [← hnsq, Complex.normSq_apply]
      ring
    have hrel : Real.cos θ₀ ^ 2 * t ^ 2 + y ^ 2 * (1 + t ^ 2) = (1 + t ^ 2) * t ^ 2 := by
      have h1 : ((r + r⁻¹) / 2) ^ 2 = 1 + t ^ 2 := by
        dsimp [t]
        field_simp
        ring
      have hx : Real.cos θ₀ = ((w ε).re / r) * ((r + r⁻¹) / 2) := hJre ▸ hJre_f
      have hy : y = ((w ε).im / r) * t := hJim ▸ hJim_f
      calc
        Real.cos θ₀ ^ 2 * t ^ 2 + y ^ 2 * (1 + t ^ 2)
          = ((w ε).re / r) ^ 2 * ((r + r⁻¹) / 2) ^ 2 * t ^ 2 +
              ((w ε).im / r) ^ 2 * t ^ 2 * (1 + t ^ 2) := by rw [hx, hy]; ring
        _ = (1 + t ^ 2) * t ^ 2 * (((w ε).re ^ 2 + (w ε).im ^ 2) / r ^ 2) := by
            rw [h1]
            ring
        _ = (1 + t ^ 2) * t ^ 2 := by rw [hunit, div_self (pow_ne_zero 2 hr0.ne'), mul_one]
    have hy2 : y ^ 2 = (ε / c) ^ 2 := by
      dsimp [y]
      calc
        (s * ε / c) ^ 2 = s ^ 2 * (ε / c) ^ 2 := by ring
        _ = (ε / c) ^ 2 := by rw [hs, one_mul]
    have hy_lt : y ^ 2 < Real.sin θ₀ ^ 2 / 4 := by
      rw [hy2]
      have hlt : ε / c < Real.sin θ₀ / 2 := (div_lt_iff₀ hc).mpr (by linarith [hε_small.2])
      nlinarith [div_pos hε hc]
    have hcs : Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₀
    have ht_sq_le : t ^ 2 ≤ 2 * (ε / c) ^ 2 / Real.sin θ₀ ^ 2 := by
      have hquart : t ^ 4 + (Real.sin θ₀ ^ 2 - y ^ 2) * t ^ 2 = y ^ 2 := by
        linear_combination -hrel + t ^ 2 * hcs
      have hsin2 : 0 < Real.sin θ₀ ^ 2 := sq_pos_of_pos hsin_pos
      have hcoeff : Real.sin θ₀ ^ 2 / 2 ≤ Real.sin θ₀ ^ 2 - y ^ 2 := by linarith
      have hquad : (Real.sin θ₀ ^ 2 / 2) * t ^ 2 ≤ y ^ 2 := by
        nlinarith [sq_nonneg (t ^ 2), sq_nonneg t]
      rw [hy2] at hquad
      rw [le_div_iff₀ hsin2]
      linarith
    have hr_sub_le : r - 1 ≤ 2 * t := by
      have : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
      dsimp [t]
      linarith
    have hsq_bound : (r - 1) ^ 2 ≤ ((2 * Real.sqrt 2 / (c * Real.sin θ₀)) * ε) ^ 2 := by
      have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hc_ne : c ≠ 0 := hc.ne'
      have hs_ne' : Real.sin θ₀ ≠ 0 := hsin_pos.ne'
      have hrew : ((2 * Real.sqrt 2 / (c * Real.sin θ₀)) * ε) ^ 2 =
          4 * (2 * (ε / c) ^ 2 / Real.sin θ₀ ^ 2) := by
        calc
          ((2 * Real.sqrt 2 / (c * Real.sin θ₀)) * ε) ^ 2
            = 4 * (Real.sqrt 2 ^ 2 * (ε / c) ^ 2 / Real.sin θ₀ ^ 2) := by field_simp; ring
          _ = 4 * (2 * (ε / c) ^ 2 / Real.sin θ₀ ^ 2) := by rw [hsqrt2]
      rw [hrew]
      nlinarith [ht_pos]
    refine ⟨sub_nonneg.mpr hr1.le, ?_⟩
    have hrhs_nn : 0 ≤ (2 * Real.sqrt 2 / (c * Real.sin θ₀)) * ε := by positivity
    nlinarith [sub_nonneg.mpr hr1.le]
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ (2 * Real.sqrt 2 / (c * Real.sin θ₀)) * ε)
      (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (2 * Real.sqrt 2 / (c * Real.sin θ₀))
    rw [mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hzero : Tendsto (fun ε ↦ ‖w ε‖ - 1) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2) hlim_rhs
  simpa only [sub_add_cancel, zero_add] using hzero.add (tendsto_const_nhds (x := (1 : ℝ)))

private lemma tendsto_joukowsky_branch {θ₀ s c : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hs : s ^ 2 = 1) (hc : 0 < c) {w : ℝ → ℂ}
    (hw : ∀ᶠ ε in 𝓝[>] 0,
      1 < ‖w ε‖ ∧ Complex.joukowsky (w ε) = (Real.cos θ₀ : ℂ) + ((s * ε / c : ℝ) : ℂ) * Complex.I) :
    Tendsto w (𝓝[>] 0) (𝓝 (Complex.exp (((s * θ₀ : ℝ) : ℂ) * Complex.I))) := by
  have hsin_pos : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀.1 hθ₀.2
  have hw_im_eq : ∀ᶠ ε in 𝓝[>] 0,
      (w ε).im = s * Real.sqrt (‖w ε‖ ^ 2 - (w ε).re ^ 2) := by
    filter_upwards [hw, self_mem_nhdsWithin] with ε ⟨hr1, hJ⟩ (hε : 0 < ε)
    have hr0 : 0 < ‖w ε‖ := zero_lt_one.trans hr1
    have hnsq : Complex.normSq (w ε) = ‖w ε‖ ^ 2 := Complex.normSq_eq_norm_sq (w ε)
    have hJim : (Complex.joukowsky (w ε)).im = s * ε / c := by
      rw [hJ]
      simp
    have hJim_formula : (Complex.joukowsky (w ε)).im =
        (w ε).im * (‖w ε‖ ^ 2 - 1) / (2 * ‖w ε‖ ^ 2) := by
      rw [Complex.joukowsky_def]
      simp only [Complex.div_ofNat_im, Complex.add_im, Complex.inv_im, hnsq]
      field_simp
      ring
    have hprod_pos : 0 < (s * (w ε).im) * ((‖w ε‖ ^ 2 - 1) / (2 * ‖w ε‖ ^ 2)) := by
      have heq : (s * (w ε).im) * ((‖w ε‖ ^ 2 - 1) / (2 * ‖w ε‖ ^ 2)) = s ^ 2 * (ε / c) := by
        calc
          (s * (w ε).im) * ((‖w ε‖ ^ 2 - 1) / (2 * ‖w ε‖ ^ 2))
            = s * ((w ε).im * (‖w ε‖ ^ 2 - 1) / (2 * ‖w ε‖ ^ 2)) := by ring
          _ = s * (s * ε / c) := by rw [← hJim_formula, hJim]
          _ = s ^ 2 * (ε / c) := by ring
      rw [heq, hs, one_mul]
      exact div_pos hε hc
    have hfac_pos : 0 < (‖w ε‖ ^ 2 - 1) / (2 * ‖w ε‖ ^ 2) :=
      div_pos (by nlinarith) (by positivity)
    have hsim_pos : 0 < s * (w ε).im := pos_of_mul_pos_left hprod_pos hfac_pos.le
    have hpyth : (w ε).re ^ 2 + (w ε).im ^ 2 = ‖w ε‖ ^ 2 := by
      rw [← hnsq, Complex.normSq_apply]
      ring
    have hsim_sq : (s * (w ε).im) ^ 2 = ‖w ε‖ ^ 2 - (w ε).re ^ 2 := by
      calc
        (s * (w ε).im) ^ 2 = s ^ 2 * (w ε).im ^ 2 := by ring
        _ = (w ε).im ^ 2 := by rw [hs, one_mul]
        _ = ‖w ε‖ ^ 2 - (w ε).re ^ 2 := by linarith
    have hsim_eq : s * (w ε).im = Real.sqrt (‖w ε‖ ^ 2 - (w ε).re ^ 2) := by
      rw [← hsim_sq, Real.sqrt_sq hsim_pos.le]
    calc
      (w ε).im = s ^ 2 * (w ε).im := by rw [hs, one_mul]
      _ = s * (s * (w ε).im) := by ring
      _ = s * Real.sqrt (‖w ε‖ ^ 2 - (w ε).re ^ 2) := by rw [hsim_eq]
  have hnorm_lim : Tendsto (fun ε ↦ ‖w ε‖) (𝓝[>] 0) (𝓝 1) :=
    tendsto_norm_of_joukowsky_branch hθ₀ hs hc hw
  have hre_eq : ∀ᶠ ε in 𝓝[>] 0,
      (w ε).re = Real.cos θ₀ * (2 * ‖w ε‖ ^ 2 / (‖w ε‖ ^ 2 + 1)) := by
    filter_upwards [hw] with ε ⟨hr1, hJ⟩
    have hr0 : 0 < ‖w ε‖ := zero_lt_one.trans hr1
    have hnsq : Complex.normSq (w ε) = ‖w ε‖ ^ 2 := Complex.normSq_eq_norm_sq (w ε)
    have hJre : (Complex.joukowsky (w ε)).re = Real.cos θ₀ := by
      rw [hJ]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    have hJre_f : (Complex.joukowsky (w ε)).re =
        (w ε).re * (‖w ε‖ ^ 2 + 1) / (2 * ‖w ε‖ ^ 2) := by
      rw [Complex.joukowsky_def]
      simp only [Complex.div_ofNat_re, Complex.add_re, Complex.inv_re, hnsq]
      field_simp
    have hden : ‖w ε‖ ^ 2 + 1 ≠ 0 := by positivity
    have hden2 : 2 * ‖w ε‖ ^ 2 ≠ 0 := by positivity
    rw [hJre_f] at hJre
    field_simp at hJre ⊢
    linarith
  have hre_lim : Tendsto (fun ε ↦ (w ε).re) (𝓝[>] 0) (𝓝 (Real.cos θ₀)) := by
    refine Tendsto.congr' (hre_eq.mono fun _ h ↦ h.symm) ?_
    have hcont : ContinuousAt (fun r : ℝ ↦ Real.cos θ₀ * (2 * r ^ 2 / (r ^ 2 + 1))) 1 := by
      fun_prop (disch := norm_num)
    have hcomp : Tendsto (fun ε ↦ Real.cos θ₀ * (2 * ‖w ε‖ ^ 2 / (‖w ε‖ ^ 2 + 1)))
        (𝓝[>] 0) (𝓝 (Real.cos θ₀ * (2 * 1 ^ 2 / (1 ^ 2 + 1)))) :=
      hcont.tendsto.comp hnorm_lim
    convert hcomp using 2
    ring
  have him_lim : Tendsto (fun ε ↦ (w ε).im) (𝓝[>] 0) (𝓝 (s * Real.sin θ₀)) := by
    refine Tendsto.congr' (hw_im_eq.mono fun _ h ↦ h.symm) ?_
    have hinner : Tendsto (fun ε ↦ ‖w ε‖ ^ 2 - (w ε).re ^ 2) (𝓝[>] 0)
        (𝓝 (1 ^ 2 - Real.cos θ₀ ^ 2)) :=
      (hnorm_lim.pow 2).sub (hre_lim.pow 2)
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hinner).const_mul s
    have hcs : 1 ^ 2 - Real.cos θ₀ ^ 2 = Real.sin θ₀ ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq θ₀]
    rwa [hcs, Real.sqrt_sq hsin_pos.le] at hsqrt
  have hexp_eq : Complex.exp (((s * θ₀ : ℝ) : ℂ) * Complex.I) =
      (Real.cos θ₀ : ℂ) + ((s * Real.sin θ₀ : ℝ) : ℂ) * Complex.I := by
    have hcos_s : Real.cos (s * θ₀) = Real.cos θ₀ := by
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp
    have hsin_s : Real.sin (s * θ₀) = s * Real.sin θ₀ := by
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, hcos_s]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    · rw [Complex.exp_ofReal_mul_I_im, hsin_s]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
        Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
  rw [hexp_eq]
  have hre_c := Complex.continuous_ofReal.continuousAt.tendsto.comp hre_lim
  have him_c :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp him_lim).mul
      (tendsto_const_nhds (x := Complex.I))
  simpa only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, Complex.re_add_im] using
    hre_c.add him_c

/-- Convergence of upper and lower annulus preimage branches approaching the focal segment at
$(\sqrt{a^2 - b^2} \cos \theta_0, \pm \varepsilon)$ as $\varepsilon \to 0^+$. -/
theorem tendsto_annulus_preimage_focal {a b θ₀ : ℝ} (hb : 0 < b) (hba : b < a)
    (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) {ξ_pos ξ_neg : ℝ → ℂ}
    (hξ_pos : ∀ᶠ ε in 𝓝[>] 0,
      (annulusRadiusQ a b < ‖ξ_pos ε‖ ∧ ‖ξ_pos ε‖ < 1) ∧
      joukowskyMap a b (ξ_pos ε) =
        (Real.sqrt (a ^ 2 - b ^ 2) * Real.cos θ₀ : ℂ) + (ε : ℂ) * Complex.I)
    (hξ_neg : ∀ᶠ ε in 𝓝[>] 0,
      (annulusRadiusQ a b < ‖ξ_neg ε‖ ∧ ‖ξ_neg ε‖ < 1) ∧
      joukowskyMap a b (ξ_neg ε) =
        (Real.sqrt (a ^ 2 - b ^ 2) * Real.cos θ₀ : ℂ) - (ε : ℂ) * Complex.I) :
    Tendsto ξ_pos (𝓝[>] 0)
        (𝓝 ((annulusRadiusQ a b : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))) ∧
      Tendsto ξ_neg (𝓝[>] 0)
        (𝓝 ((annulusRadiusQ a b : ℂ) * Complex.exp (-(θ₀ : ℂ) * Complex.I))) := by
  obtain ⟨hc_pos, _, _, _, _⟩ := focal_scale_identities hb hba
  set q := annulusRadiusQ a b
  set c := Real.sqrt (a ^ 2 - b ^ 2)
  have hq_pos : 0 < q := annulusRadiusQ_pos hb hba
  have hw_gen : ∀ (ξ : ℝ → ℂ) (s : ℝ), s ^ 2 = 1 →
      (∀ᶠ ε in 𝓝[>] 0,
        (q < ‖ξ ε‖ ∧ ‖ξ ε‖ < 1) ∧
        joukowskyMap a b (ξ ε) = (c * Real.cos θ₀ : ℂ) + ((s * ε : ℝ) : ℂ) * Complex.I) →
      Tendsto ξ (𝓝[>] 0) (𝓝 ((q : ℂ) * Complex.exp (((s * θ₀ : ℝ) : ℂ) * Complex.I))) := by
    intro ξ s hs hξ
    let w : ℝ → ℂ := fun ε ↦ ((q⁻¹ : ℝ) : ℂ) * ξ ε
    have hw_cond : ∀ᶠ ε in 𝓝[>] 0,
        1 < ‖w ε‖ ∧
          Complex.joukowsky (w ε) = (Real.cos θ₀ : ℂ) + ((s * ε / c : ℝ) : ℂ) * Complex.I := by
      filter_upwards [hξ] with ε ⟨⟨hgt, _⟩, hmap⟩
      refine ⟨?_, ?_⟩
      · simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hq_pos)]
        exact (lt_inv_mul_iff₀ hq_pos).mpr (by simpa using hgt)
      · have hscale : (c : ℂ) * Complex.joukowsky (w ε) =
            (c : ℂ) * ((Real.cos θ₀ : ℂ) + ((s * ε / c : ℝ) : ℂ) * Complex.I) := by
          rw [← joukowskyMap_eq_scale_joukowsky hb hba (ξ ε), hmap]
          have hc_ne : c ≠ 0 := hc_pos.ne'
          apply Complex.ext <;> simp [mul_div_cancel₀ _ hc_ne]
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne') hscale
    have hw_lim := tendsto_joukowsky_branch hθ₀ hs hc_pos hw_cond
    have hξ_eq : ξ = fun ε ↦ (q : ℂ) * w ε := by
      ext ε
      simp [w, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hq_pos.ne')]
    rw [hξ_eq]
    exact tendsto_const_nhds.mul hw_lim
  refine ⟨?_, ?_⟩
  · simpa using hw_gen ξ_pos 1 (by norm_num) (hξ_pos.mono fun ε h ↦ by simpa using h)
  · have hlim := hw_gen ξ_neg (-1) (by norm_num) (hξ_neg.mono fun ε h ↦ by
      refine ⟨h.1, ?_⟩
      rw [h.2]
      push_cast
      ring)
    simpa [neg_mul] using hlim

/-- Jump discontinuity across the focal cut: for $0 < b < a$ and $\theta_0 \in (0, \pi)$, there
exist upper and lower slit-ellipse preimage families $\xi_+, \xi_-$ in $\{q < \|\xi\| < 1\}$
mapping to $(\sqrt{a^2 - b^2} \cos \theta_0, \pm \varepsilon)$ for small $\varepsilon > 0$, and as
$\varepsilon \to 0^+$ they converge to $q e^{i\theta_0}$ and $q e^{-i\theta_0}$ at positive
Euclidean distance $2 q \sin \theta_0 > 0$. -/
theorem ghizzetti_focal_jump_discontinuity {a b θ₀ : ℝ} (hb : 0 < b) (hba : b < a)
    (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) :
    ∃ ξ_pos ξ_neg : ℝ → ℂ,
      (∀ᶠ ε in 𝓝[>] 0,
        (annulusRadiusQ a b < ‖ξ_pos ε‖ ∧ ‖ξ_pos ε‖ < 1) ∧
        joukowskyMap a b (ξ_pos ε) =
          (Real.sqrt (a ^ 2 - b ^ 2) * Real.cos θ₀ : ℂ) + (ε : ℂ) * Complex.I) ∧
      (∀ᶠ ε in 𝓝[>] 0,
        (annulusRadiusQ a b < ‖ξ_neg ε‖ ∧ ‖ξ_neg ε‖ < 1) ∧
        joukowskyMap a b (ξ_neg ε) =
          (Real.sqrt (a ^ 2 - b ^ 2) * Real.cos θ₀ : ℂ) - (ε : ℂ) * Complex.I) ∧
      Tendsto ξ_pos (𝓝[>] 0)
        (𝓝 ((annulusRadiusQ a b : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))) ∧
      Tendsto ξ_neg (𝓝[>] 0)
        (𝓝 ((annulusRadiusQ a b : ℂ) * Complex.exp (-(θ₀ : ℂ) * Complex.I))) ∧
      dist ((annulusRadiusQ a b : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))
        ((annulusRadiusQ a b : ℂ) * Complex.exp (-(θ₀ : ℂ) * Complex.I)) =
        2 * annulusRadiusQ a b * Real.sin θ₀ ∧
      0 < 2 * annulusRadiusQ a b * Real.sin θ₀ := by
  classical
  have ha : 0 < a := hb.trans hba
  set q := annulusRadiusQ a b
  set c := Real.sqrt (a ^ 2 - b ^ 2)
  have hq_pos : 0 < q := annulusRadiusQ_pos hb hba
  have hsin_pos : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀.1 hθ₀.2
  have hbij := joukowskyMap_bijOn_annulus hb hba
  let ζ_pos : ℝ → ℂ := fun ε ↦ (c * Real.cos θ₀ : ℂ) + (ε : ℂ) * Complex.I
  let ζ_neg : ℝ → ℂ := fun ε ↦ (c * Real.cos θ₀ : ℂ) - (ε : ℂ) * Complex.I
  have hmem : ∀ s : ℝ, s ^ 2 = 1 → ∀ ε ∈ Set.Ioo (0 : ℝ) (b ^ 2 / a),
      (c * Real.cos θ₀ : ℂ) + ((s * ε : ℝ) : ℂ) * Complex.I ∈
        ({ζ : ℂ | ζ.re ^ 2 / a ^ 2 + ζ.im ^ 2 / b ^ 2 < 1} \
          {ζ : ℂ | ζ.im = 0 ∧ |ζ.re| ≤ c}) := by
    intro s hs ε ⟨hε0, hε_hi⟩
    have hs_ne : s ≠ 0 := by
      intro h0
      rw [h0] at hs
      norm_num at hs
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero,
        add_zero, Complex.add_im, Complex.mul_im, zero_mul, zero_add]
      have hc2 : c ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
      have hcos2 : Real.cos θ₀ ^ 2 ≤ 1 := Real.cos_sq_le_one θ₀
      have h1 : (c * Real.cos θ₀) ^ 2 / a ^ 2 ≤ (a ^ 2 - b ^ 2) / a ^ 2 := by
        rw [mul_pow, hc2]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by nlinarith) hcos2)
          (sq_nonneg a)
      have hε_sq : ε ^ 2 < b ^ 4 / a ^ 2 := by
        have : (b ^ 2 / a) ^ 2 = b ^ 4 / a ^ 2 := by ring
        rw [← this]
        exact pow_lt_pow_left₀ hε_hi hε0.le two_ne_zero
      have h2 : (s * ε) ^ 2 / b ^ 2 < b ^ 2 / a ^ 2 := by
        have hseq : (s * ε) ^ 2 = ε ^ 2 := by
          calc
            (s * ε) ^ 2 = s ^ 2 * ε ^ 2 := by ring
            _ = ε ^ 2 := by rw [hs, one_mul]
        rw [hseq]
        have : ε ^ 2 / b ^ 2 < (b ^ 4 / a ^ 2) / b ^ 2 :=
          div_lt_div_of_pos_right hε_sq (sq_pos_of_pos hb)
        have hrew : (b ^ 4 / a ^ 2) / b ^ 2 = b ^ 2 / a ^ 2 := by
          have : b ≠ 0 := hb.ne'
          field_simp
        rwa [hrew] at this
      have hsum : (a ^ 2 - b ^ 2) / a ^ 2 + b ^ 2 / a ^ 2 = 1 := by
        have : a ≠ 0 := ha.ne'
        field_simp
        ring
      linarith
    · simp [hs_ne, hε0.ne']
  have hex_pos : ∀ ε ∈ Set.Ioo (0 : ℝ) (b ^ 2 / a),
      ∃ ξ, (q < ‖ξ‖ ∧ ‖ξ‖ < 1) ∧ joukowskyMap a b ξ = ζ_pos ε := by
    intro ε hε
    simpa [ζ_pos] using hbij.surjOn (hmem 1 (by norm_num) ε hε)
  have hex_neg : ∀ ε ∈ Set.Ioo (0 : ℝ) (b ^ 2 / a),
      ∃ ξ, (q < ‖ξ‖ ∧ ‖ξ‖ < 1) ∧ joukowskyMap a b ξ = ζ_neg ε := by
    intro ε hε
    have h := hbij.surjOn (hmem (-1) (by norm_num) ε hε)
    rcases h with ⟨ξ, hξA, hξeq⟩
    refine ⟨ξ, hξA, ?_⟩
    rw [hξeq]
    dsimp [ζ_neg]
    push_cast
    ring
  let ξ_pos : ℝ → ℂ := fun ε ↦
    if h : ε ∈ Set.Ioo (0 : ℝ) (b ^ 2 / a) then (hex_pos ε h).choose else 0
  let ξ_neg : ℝ → ℂ := fun ε ↦
    if h : ε ∈ Set.Ioo (0 : ℝ) (b ^ 2 / a) then (hex_neg ε h).choose else 0
  have hξ_pos : ∀ᶠ ε in 𝓝[>] 0,
      (q < ‖ξ_pos ε‖ ∧ ‖ξ_pos ε‖ < 1) ∧ joukowskyMap a b (ξ_pos ε) = ζ_pos ε := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos (sq_pos_of_pos hb) ha)] with ε hε
    dsimp only [ξ_pos]
    simp only [hε, ↓reduceDIte]
    exact (hex_pos ε hε).choose_spec
  have hξ_neg : ∀ᶠ ε in 𝓝[>] 0,
      (q < ‖ξ_neg ε‖ ∧ ‖ξ_neg ε‖ < 1) ∧ joukowskyMap a b (ξ_neg ε) = ζ_neg ε := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos (sq_pos_of_pos hb) ha)] with ε hε
    dsimp only [ξ_neg]
    simp only [hε, ↓reduceDIte]
    exact (hex_neg ε hε).choose_spec
  obtain ⟨hlim_pos, hlim_neg⟩ := tendsto_annulus_preimage_focal hb hba hθ₀ hξ_pos hξ_neg
  have hdist : dist ((q : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))
      ((q : ℂ) * Complex.exp (-(θ₀ : ℂ) * Complex.I)) = 2 * q * Real.sin θ₀ := by
    rw [dist_eq_norm, ← mul_sub]
    have hdiff : Complex.exp ((θ₀ : ℂ) * Complex.I) - Complex.exp (-(θ₀ : ℂ) * Complex.I) =
        ((2 * Real.sin θ₀ : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, ← Complex.ofReal_neg,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg]
        simp only [sub_self, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one]
      · rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, ← Complex.ofReal_neg,
          Complex.exp_ofReal_mul_I_im, Real.sin_neg]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero]
        ring
    rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hq_pos,
      abs_of_pos (mul_pos two_pos hsin_pos)]
    ring
  exact ⟨ξ_pos, ξ_neg, hξ_pos, hξ_neg, hlim_pos, hlim_neg, hdist, by positivity⟩

/-! ### Polar-Annulus Laplacian Pullback and Transformed Kolmogorov PDE -/

/-- For $0 < b < a$ and $q < r$ (in particular throughout $q < r \le 1$), the conformal factor
`ghizzettiConformalFactor a b r θ` is strictly positive. -/
theorem ghizzettiConformalFactor_pos {a b r : ℝ} (hb : 0 < b) (hba : b < a)
    (hr : annulusRadiusQ a b < r) (θ : ℝ) :
    0 < ghizzettiConformalFactor a b r θ := by
  have hq_pos : 0 < annulusRadiusQ a b := annulusRadiusQ_pos hb hba
  have hr0 : 0 < r := hq_pos.trans hr
  have hq2 : (a - b) / (a + b) < r ^ 2 :=
    annulusRadiusQ_sq hb hba ▸ pow_lt_pow_left₀ hr hq_pos.le two_ne_zero
  have hab : 0 < a + b := by linarith
  have hrad_pos : 0 < (a + b) / 2 - (a - b) / 2 * (1 / r ^ 2) := by
    have hnum : 0 < (a + b) * r ^ 2 - (a - b) := by
      have := (div_lt_iff₀ hab).mp hq2
      linarith
    have heq : (a + b) / 2 - (a - b) / 2 * (1 / r ^ 2) =
        ((a + b) * r ^ 2 - (a - b)) / (2 * r ^ 2) := by
      field_simp
    rw [heq]
    positivity
  have hterm2_nn : 0 ≤ (a ^ 2 - b ^ 2) * Real.sin θ ^ 2 / r ^ 2 := by
    have : 0 < a ^ 2 - b ^ 2 := by nlinarith
    positivity
  rw [ghizzettiConformalFactor_def]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hrad_pos) hterm2_nn

private lemma second_deriv_comp_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {γ γ' : ℝ → E} {v a : E} {t₀ : ℝ}
    (hu : ContDiffAt ℝ 2 u (γ t₀))
    (hγ_ev : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (γ' t) t)
    (hγ : HasDerivAt γ v t₀)
    (hγ' : HasDerivAt γ' a t₀) :
    deriv (fun s ↦ deriv (fun t ↦ u (γ t)) s) t₀ =
      fderiv ℝ (fderiv ℝ u) (γ t₀) v v + fderiv ℝ u (γ t₀) a := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hu.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVU, hV_open, hγV⟩ := mem_nhds_iff.mp hU_nhds
  have hdiff_ev : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ u (γ t) := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (hV_open.mem_nhds hγV)] with t ht
    exact (hU_cd.differentiableOn two_ne_zero (γ t) (hVU ht)).differentiableAt
      (Filter.mem_of_superset (hV_open.mem_nhds ht) hVU)
  have hderiv1 : ∀ᶠ t in 𝓝 t₀, deriv (fun s ↦ u (γ s)) t = fderiv ℝ u (γ t) (γ' t) := by
    filter_upwards [hdiff_ev, hγ_ev] with t hdu hγt
    exact (hdu.hasFDerivAt.comp_hasDerivAt t hγt).deriv
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ u) (γ t₀) :=
    (hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hv : γ' t₀ = v := hγ_ev.self_of_nhds.unique hγ
  have hderiv2 : HasDerivAt (fun t ↦ fderiv ℝ u (γ t) (γ' t))
      (fderiv ℝ (fderiv ℝ u) (γ t₀) v v + fderiv ℝ u (γ t₀) a) t₀ := by
    simpa [hv] using (hf'_diff.hasFDerivAt.comp_hasDerivAt t₀ hγ).clm_apply hγ'
  rw [Filter.EventuallyEq.deriv_eq hderiv1, hderiv2.deriv]

private lemma ghizzetti_radial_curve_derivs (a b r θ : ℝ) (hr : r ≠ 0) :
    let vr : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![((a + b) / 2 - (a - b) / 2 * (1 / r ^ 2)) * Real.cos θ,
        ((a + b) / 2 + (a - b) / 2 * (1 / r ^ 2)) * Real.sin θ]
    let ar : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![((a - b) / r ^ 3) * Real.cos θ, -((a - b) / r ^ 3) * Real.sin θ]
    (∀ᶠ s in 𝓝 r, HasDerivAt (fun t ↦ ghizzettiVec a b t θ)
      (WithLp.toLp 2 ![((a + b) / 2 - (a - b) / 2 * (1 / s ^ 2)) * Real.cos θ,
        ((a + b) / 2 + (a - b) / 2 * (1 / s ^ 2)) * Real.sin θ]) s) ∧
      HasDerivAt (fun t ↦ ghizzettiVec a b t θ) vr r ∧
      HasDerivAt (fun s : ℝ ↦
        (WithLp.toLp 2 ![((a + b) / 2 - (a - b) / 2 * (1 / s ^ 2)) * Real.cos θ,
          ((a + b) / 2 + (a - b) / 2 * (1 / s ^ 2)) * Real.sin θ] : EuclideanSpace ℝ (Fin 2)))
        ar r := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [eventually_ne_nhds hr] with s hs
    exact hasDerivAt_toLp_fin2 (hasDerivAt_ghizzettiW_r a b s θ hs)
      (hasDerivAt_ghizzettiZ_r a b s θ hs)
  · exact hasDerivAt_toLp_fin2 (hasDerivAt_ghizzettiW_r a b r θ hr)
      (hasDerivAt_ghizzettiZ_r a b r θ hr)
  · have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
      convert (hasDerivAt_id r).mul (hasDerivAt_id r) using 1
      · ext s
        simp [sq]
      · simp [two_mul]
    have hpow : HasDerivAt (fun s : ℝ ↦ 1 / s ^ 2) (-(2 * r) / (r ^ 2) ^ 2) r := by
      convert hsq.inv (pow_ne_zero 2 hr) using 1
      ext s
      exact one_div (s ^ 2)
    have h1 : HasDerivAt (fun s : ℝ ↦ ((a + b) / 2 - (a - b) / 2 * (1 / s ^ 2)) * Real.cos θ)
        (((a - b) / r ^ 3) * Real.cos θ) r := by
      have hsub := (hasDerivAt_const r ((a + b) / 2)).sub (hpow.const_mul ((a - b) / 2))
      convert hsub.mul_const (Real.cos θ) using 1
      field_simp
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ ((a + b) / 2 + (a - b) / 2 * (1 / s ^ 2)) * Real.sin θ)
        (-((a - b) / r ^ 3) * Real.sin θ) r := by
      have hadd := (hasDerivAt_const r ((a + b) / 2)).add (hpow.const_mul ((a - b) / 2))
      convert hadd.mul_const (Real.sin θ) using 1
      field_simp
      ring
    exact hasDerivAt_toLp_fin2 h1 h2

private lemma ghizzetti_angular_curve_derivs (a b r θ : ℝ) :
    let A := (a + b) / 2 * r + (a - b) / 2 * (1 / r)
    let B := (a + b) / 2 * r - (a - b) / 2 * (1 / r)
    let vθ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-A * Real.sin θ, B * Real.cos θ]
    let aθ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-A * Real.cos θ, -B * Real.sin θ]
    (∀ φ : ℝ, HasDerivAt (fun ψ ↦ ghizzettiVec a b r ψ)
      (WithLp.toLp 2 ![-A * Real.sin φ, B * Real.cos φ]) φ) ∧
      HasDerivAt (fun ψ ↦ ghizzettiVec a b r ψ) vθ θ ∧
      HasDerivAt (fun φ : ℝ ↦
        (WithLp.toLp 2 ![-A * Real.sin φ, B * Real.cos φ] : EuclideanSpace ℝ (Fin 2)))
        aθ θ := by
  intro A B vθ aθ
  have h1 : ∀ φ : ℝ, HasDerivAt (fun ψ ↦ ghizzettiVec a b r ψ)
      (WithLp.toLp 2 ![-A * Real.sin φ, B * Real.cos φ]) φ := by
    intro φ
    simp_rw [ghizzettiVec_def, ghizzettiW_def, ghizzettiZ_def]
    refine hasDerivAt_toLp_fin2 ?_ ?_
    · convert (Real.hasDerivAt_cos φ).const_mul A using 1
      ring
    · convert (Real.hasDerivAt_sin φ).const_mul B using 1
  refine ⟨h1, h1 θ, ?_⟩
  refine hasDerivAt_toLp_fin2 ?_ ?_
  · convert (Real.hasDerivAt_sin θ).const_mul (-A) using 1
  · convert (Real.hasDerivAt_cos θ).const_mul B using 1
    ring

/-- Pullback of the planar Laplacian under the Ghizzetti transformation: for $r \neq 0$ and $u$
of class $C^2$ at `ghizzettiVec a b r θ`, the polar Laplacian of
$(s, \varphi) \mapsto u(\mathrm{ghizzettiVec}(a, b, s, \varphi))$ equals
`ghizzettiConformalFactor a b r θ * Laplacian.laplacian u (ghizzettiVec a b r θ)`. -/
theorem polarLaplacian_comp_ghizzettiVec (a b r θ : ℝ) (hr : r ≠ 0)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiffAt ℝ 2 u (ghizzettiVec a b r θ)) :
    polarLaplacian (fun s φ ↦ u (ghizzettiVec a b s φ)) r θ =
      ghizzettiConformalFactor a b r θ * Laplacian.laplacian u (ghizzettiVec a b r θ) := by
  obtain ⟨hr_ev, hvr, har⟩ := ghizzetti_radial_curve_derivs a b r θ hr
  obtain ⟨hθ_all, hvθ, haθ⟩ := ghizzetti_angular_curve_derivs a b r θ
  have hd_rr := second_deriv_comp_curve (γ := fun t ↦ ghizzettiVec a b t θ) (t₀ := r)
    hu hr_ev hvr har
  have hd_θθ := second_deriv_comp_curve (γ := fun ψ ↦ ghizzettiVec a b r ψ) (t₀ := θ)
    hu (Eventually.of_forall hθ_all) hvθ haθ
  obtain ⟨U, hU_nhds, hU_cd⟩ := hu.contDiffOn le_rfl (by simp)
  have hu_diff : DifferentiableAt ℝ u (ghizzettiVec a b r θ) :=
    (hU_cd.differentiableOn two_ne_zero _ (mem_of_mem_nhds hU_nhds)).differentiableAt hU_nhds
  have hd_r : deriv (fun t ↦ u (ghizzettiVec a b t θ)) r =
      fderiv ℝ u (ghizzettiVec a b r θ)
        (WithLp.toLp 2 ![((a + b) / 2 - (a - b) / 2 * (1 / r ^ 2)) * Real.cos θ,
          ((a + b) / 2 + (a - b) / 2 * (1 / r ^ 2)) * Real.sin θ]) :=
    (hu_diff.hasFDerivAt.comp_hasDerivAt r hvr).deriv
  set G := fderiv ℝ u (ghizzettiVec a b r θ)
  set H := fderiv ℝ (fderiv ℝ u) (ghizzettiVec a b r θ)
  let A := (a + b) / 2 * r + (a - b) / 2 * (1 / r)
  let B := (a + b) / 2 * r - (a - b) / 2 * (1 / r)
  let α := ((a + b) / 2 - (a - b) / 2 * (1 / r ^ 2)) * Real.cos θ
  let β := ((a + b) / 2 + (a - b) / 2 * (1 / r ^ 2)) * Real.sin θ
  have hG_cancel :
      G (WithLp.toLp 2 ![((a - b) / r ^ 3) * Real.cos θ, -((a - b) / r ^ 3) * Real.sin θ]) +
        (1 / r) * G (WithLp.toLp 2 ![α, β]) +
        (1 / r ^ 2) * G (WithLp.toLp 2 ![-A * Real.cos θ, -B * Real.sin θ]) = 0 := by
    have hvec_zero :
        (WithLp.toLp 2 ![((a - b) / r ^ 3) * Real.cos θ, -((a - b) / r ^ 3) * Real.sin θ] :
          EuclideanSpace ℝ (Fin 2)) +
          (1 / r) • WithLp.toLp 2 ![α, β] +
          (1 / r ^ 2) • WithLp.toLp 2 ![-A * Real.cos θ, -B * Real.sin θ] = 0 := by
      ext i
      fin_cases i
      · change ((a - b) / r ^ 3) * Real.cos θ + (1 / r) * α + (1 / r ^ 2) * (-A * Real.cos θ) = 0
        dsimp only [α, A]
        field_simp
        ring
      · change -((a - b) / r ^ 3) * Real.sin θ + (1 / r) * β + (1 / r ^ 2) * (-B * Real.sin θ) = 0
        dsimp only [β, B]
        field_simp
        ring
    calc
      G (WithLp.toLp 2 ![((a - b) / r ^ 3) * Real.cos θ, -((a - b) / r ^ 3) * Real.sin θ]) +
          (1 / r) * G (WithLp.toLp 2 ![α, β]) +
          (1 / r ^ 2) * G (WithLp.toLp 2 ![-A * Real.cos θ, -B * Real.sin θ])
        = G ((WithLp.toLp 2 ![((a - b) / r ^ 3) * Real.cos θ, -((a - b) / r ^ 3) * Real.sin θ] :
            EuclideanSpace ℝ (Fin 2)) +
            (1 / r) • WithLp.toLp 2 ![α, β] +
            (1 / r ^ 2) • WithLp.toLp 2 ![-A * Real.cos θ, -B * Real.sin θ]) := by
          simp [map_add, map_smul]
      _ = G 0 := by rw [hvec_zero]
      _ = 0 := map_zero G
  let e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e₁ := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hvθ_rot :
      (WithLp.toLp 2 ![-A * Real.sin θ, B * Real.cos θ] : EuclideanSpace ℝ (Fin 2)) =
        r • ((-β) • e₀ + α • e₁) := by
    ext i
    fin_cases i
    · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, e₀, e₁,
        EuclideanSpace.basisFun_apply]
      change -A * Real.sin θ =
        r * ((-β) * (Pi.single (M := fun _ ↦ ℝ) (0 : Fin 2) (1 : ℝ)) 0 +
          α * (Pi.single (M := fun _ ↦ ℝ) (1 : Fin 2) (1 : ℝ)) 0)
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide)]
      dsimp only [A, β]
      field_simp
      ring
    · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, e₀, e₁,
        EuclideanSpace.basisFun_apply]
      change B * Real.cos θ =
        r * ((-β) * (Pi.single (M := fun _ ↦ ℝ) (0 : Fin 2) (1 : ℝ)) 1 +
          α * (Pi.single (M := fun _ ↦ ℝ) (1 : Fin 2) (1 : ℝ)) 1)
      rw [Pi.single_eq_of_ne (by decide), Pi.single_eq_same]
      dsimp only [B, α]
      field_simp
      ring
  have hH_expand :
      H (WithLp.toLp 2 ![α, β]) (WithLp.toLp 2 ![α, β]) +
        (1 / r ^ 2) * H (WithLp.toLp 2 ![-A * Real.sin θ, B * Real.cos θ])
          (WithLp.toLp 2 ![-A * Real.sin θ, B * Real.cos θ]) =
        (α ^ 2 + β ^ 2) * (H e₀ e₀ + H e₁ e₁) := by
    rw [toLp_fin2_eq α β, hvθ_rot]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    field_simp
    ring
  have hconf_eq : α ^ 2 + β ^ 2 = ghizzettiConformalFactor a b r θ := by
    dsimp [α, β]
    rw [ghizzettiConformalFactor_def]
    have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq θ]
    rw [mul_pow, mul_pow, hcs]
    field_simp
    ring
  have hlap : Laplacian.laplacian u (ghizzettiVec a b r θ) = H e₀ e₀ + H e₁ e₁ := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
      (EuclideanSpace.basisFun (Fin 2) ℝ)]
    dsimp only
    rw [Fin.sum_univ_two, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    rfl
  rw [polarLaplacian_def, hd_rr, hd_r, hd_θθ, hlap, ← hconf_eq, ← hH_expand]
  linear_combination hG_cancel

/-- Equivalence between the Cartesian heat equation $\partial_t u = \Delta u$ and the rescaled
polar-annulus PDE in Ghizzetti coordinates for $0 < b < a$ and $q < r$. -/
theorem kolmogorov_pde_comp_ghizzettiVec_iff {a b r : ℝ} (hb : 0 < b) (hba : b < a)
    (hr : annulusRadiusQ a b < r) (θ t : ℝ) {u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiffAt ℝ 2 (u t) (ghizzettiVec a b r θ)) :
    deriv (fun s ↦ u s (ghizzettiVec a b r θ)) t =
        Laplacian.laplacian (u t) (ghizzettiVec a b r θ) ↔
      deriv (fun s ↦ u s (ghizzettiVec a b r θ)) t =
        (1 / ghizzettiConformalFactor a b r θ) *
          polarLaplacian (fun s φ ↦ u t (ghizzettiVec a b s φ)) r θ := by
  have hr0 : r ≠ 0 := ((annulusRadiusQ_pos hb hba).trans hr).ne'
  have hΛ : ghizzettiConformalFactor a b r θ ≠ 0 :=
    (ghizzettiConformalFactor_pos hb hba hr θ).ne'
  rw [polarLaplacian_comp_ghizzettiVec a b r θ hr0 hu, one_div,
    inv_mul_cancel_left₀ hΛ]

/-- Transformed Kolmogorov transition PDE in Ghizzetti annulus coordinates: if $0 < b < a$,
$q < r$, $u(t, \cdot)$ is $C^2$ at `ghizzettiVec a b r θ`, and $u$ satisfies
$\partial_t u = \Delta u$, then $\partial_t u = \Lambda(r, \theta)^{-1} \Delta_{(r, \theta)} u$. -/
theorem kolmogorov_pde_comp_ghizzettiVec {a b r : ℝ} (hb : 0 < b) (hba : b < a)
    (hr : annulusRadiusQ a b < r) (θ t : ℝ) {u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiffAt ℝ 2 (u t) (ghizzettiVec a b r θ))
    (hpde : deriv (fun s ↦ u s (ghizzettiVec a b r θ)) t =
      Laplacian.laplacian (u t) (ghizzettiVec a b r θ)) :
    deriv (fun s ↦ u s (ghizzettiVec a b r θ)) t =
      (1 / ghizzettiConformalFactor a b r θ) *
        polarLaplacian (fun s φ ↦ u t (ghizzettiVec a b s φ)) r θ :=
  (kolmogorov_pde_comp_ghizzettiVec_iff hb hba hr θ t hu).mp hpde

end Papers.arxiv_2109_00144
