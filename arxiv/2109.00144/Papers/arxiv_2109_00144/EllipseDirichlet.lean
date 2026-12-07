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

public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import Papers.arxiv_2109_00144.CoordinateInversion
public import Papers.arxiv_2109_00144.EllipticPoisson
public import Papers.arxiv_2109_00144.GhizzettiPoisson

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison

/-!
# Canonical-Ellipse and Correlated-Disk Classical Dirichlet Problem Solutions

This module bridges the polar-annulus (`GhizzettiPoisson`) and elliptic-coordinate
(`EllipticPoisson`) boundary-value solutions back to Cartesian coordinates on the full canonical
ellipse (including across the interfocal segment) and pulls the resulting classical solution back
to the correlated Dirichlet problem on the disk $C_R$, formalizing the global Cartesian assembly of
Sections 2–5 of Manfred Marvin Marchione and Enzo Orsingher, *Hitting distribution of a correlated
planar Brownian motion in a disk* (`arXiv:2109.00144v3`), under standard Lean axioms.

Because the Ghizzetti conformal factor degenerates at the focal endpoints
$(\pm\sqrt{a^2 - b^2}, 0)$ and folds the inner circle $r = q$ two-to-one onto the interfocal
segment, interior harmonicity across the focal segment is proved directly in Cartesian coordinates
by identifying each separated Fourier-annulus mode with the real or imaginary part of a rescaled
Chebyshev polynomial $T_k(\zeta / \sqrt{a^2 - b^2})$ via `Complex.eval_chebyshevT_joukowsky`.
Uniform geometric bounds on confocal Bernstein sub-ellipses yield locally uniform holomorphic
convergence on the entire open ellipse, hence real-analyticity and
`InnerProductSpace.HarmonicOnNhd` everywhere inside $E$. Boundary continuity up to $\partial E$
follows from the compact-to-Hausdorff quotient property of the closed-annulus Ghizzetti map.

## Main declarations

* `Papers.arxiv_2109_00144.ellipseAngularTrace`, `Papers.arxiv_2109_00144.diskBoundaryCurve`,
  `Papers.arxiv_2109_00144.diskAngularTrace`: boundary curves and $2\pi$-periodic angular traces
  on $\partial E$ and $\partial C_R$.
* `Papers.arxiv_2109_00144.chebyshev_joukowsky_modes_ghizzettiVec`: Chebyshev-Joukowsky
  polynomial realization of `ghizzettiCosMode` and `ghizzettiSinMode`.
* `Papers.arxiv_2109_00144.ellipseHarmonicSeries`,
  `Papers.arxiv_2109_00144.ellipseDirichletSolution`,
  `Papers.arxiv_2109_00144.ellipseHarmonicSeries_ghizzettiVec`,
  `Papers.arxiv_2109_00144.ellipseDirichletSolution_ghizzettiVec`,
  `Papers.arxiv_2109_00144.ellipseDirichletSolution_ellipticVec`: global Cartesian interior
  Chebyshev-Fourier series, Dirichlet solution on the closed ellipse, and exact agreement with the
  Ghizzetti and elliptic-coordinate Poisson extensions.
* `Papers.arxiv_2109_00144.ghizzettiVec_surj_closedEllipse`: surjectivity of `ghizzettiVec` from
  $[q, 1] \times [0, 2\pi]$ onto the closed ellipse with coordinate-inverted $(r, |\sin\theta|)$.
* `Papers.arxiv_2109_00144.harmonicOnNhd_ellipseHarmonicSeries`,
  `Papers.arxiv_2109_00144.harmonicOnNhd_ellipseDirichletSolution`,
  `Papers.arxiv_2109_00144.continuousOn_ellipseDirichletSolution`,
  `Papers.arxiv_2109_00144.ellipseDirichletSolution_solves_canonicalEllipse`: interior
  harmonicity across the focal segment, boundary continuity, and uniqueness on the closed ellipse.
* `Papers.arxiv_2109_00144.diskCorrelatedSolution`,
  `Papers.arxiv_2109_00144.diskCorrelatedSolution_eq_integral_ghizzettiKernel`,
  `Papers.arxiv_2109_00144.diskCorrelatedSolution_solves_dirichlet`: classical
  $C^2(\mathrm{ball}) \cap C(\overline{\mathrm{ball}})$ existence, integral representation, and
  uniqueness for the correlated Dirichlet problem on $C_R$.

## Source correspondence

Corresponds to Sections 1–5 of `MarchioneOrsingherManuscript.tex`
(`arXiv:2109.00144v3`):
* Correlated disk and canonical-ellipse Dirichlet problems (``,
  ``, ``): `ellipseDirichletSolution`,
  `ellipseDirichletSolution_solves_canonicalEllipse`, `diskCorrelatedSolution`,
  `diskCorrelatedSolution_solves_dirichlet`.
* Equivalence of Cartesian, Ghizzetti-annulus, and elliptic-coordinate solutions
  (``, ``, ``, ``,
  ``): `chebyshev_joukowsky_modes_ghizzettiVec`,
  `ellipseHarmonicSeries_ghizzettiVec`, `ellipseDirichletSolution_ghizzettiVec`,
  `ellipseDirichletSolution_ellipticVec`, `ghizzettiVec_surj_closedEllipse`,
  `diskCorrelatedSolution_eq_integral_ghizzettiKernel`.

## Formalization Notes

None in this module (for the sign branch in ``, `ghizzettiVec_surj_closedEllipse`
uses the repaired modulus formula `|Real.sin θ| = ghizzettiInvSinAbs a b (p 0) (p 1)`; see
`README.md#formalization-notes`).
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology

namespace Papers.arxiv_2109_00144

/-! ### Boundary Curves and $2\pi$-Periodic Angular Traces -/

/-- $2\pi$-periodicity of `ghizzettiVec a b r` in the angular argument $\theta$. -/
@[simp]
theorem ghizzettiVec_add_two_pi (a b r θ : ℝ) :
    ghizzettiVec a b r (θ + 2 * Real.pi) = ghizzettiVec a b r θ := by
  ext i; fin_cases i <;> simp [ghizzettiVec_apply, ghizzettiW_def, ghizzettiZ_def]

/-- `ghizzettiVec a b r` is $2\pi$-periodic as a function of $\theta$. -/
theorem ghizzettiVec_periodic (a b r : ℝ) :
    Function.Periodic (ghizzettiVec a b r) (2 * Real.pi) :=
  ghizzettiVec_add_two_pi a b r

/-- Continuity of `θ ↦ ghizzettiVec a b r θ` on $\mathbb{R}$. -/
theorem continuous_ghizzettiVec_angle (a b r : ℝ) :
    Continuous (ghizzettiVec a b r) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, ghizzettiW_def]; fun_prop
  · simp only [Fin.mk_one, Matrix.cons_val_one, ghizzettiZ_def]; fun_prop

/-- Angular boundary trace $h(\theta) = H(a \cos\theta, b \sin\theta)$ of a function $H$ on the
ellipse boundary $w^2 / a^2 + z^2 / b^2 = 1$. -/
noncomputable def ellipseAngularTrace (a b : ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : ℝ) : ℝ :=
  H (ghizzettiVec a b 1 θ)

/-- Definitional unfolding of `ellipseAngularTrace`. -/
theorem ellipseAngularTrace_def (a b : ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ellipseAngularTrace a b H = fun θ ↦ H (ghizzettiVec a b 1 θ) := rfl

/-- Pointwise evaluation of `ellipseAngularTrace`. -/
theorem ellipseAngularTrace_apply (a b : ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : ℝ) :
    ellipseAngularTrace a b H θ = H (ghizzettiVec a b 1 θ) := rfl

/-- $2\pi$-periodicity of `ellipseAngularTrace`. -/
theorem ellipseAngularTrace_periodic (a b : ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Function.Periodic (ellipseAngularTrace a b H) (2 * Real.pi) := fun θ ↦ by
  rw [ellipseAngularTrace_apply, ellipseAngularTrace_apply, ghizzettiVec_add_two_pi]

/-- Shifting the angle by $2\pi$ preserves `ellipseAngularTrace`. -/
@[simp]
theorem ellipseAngularTrace_add_two_pi (a b : ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : ℝ) :
    ellipseAngularTrace a b H (θ + 2 * Real.pi) = ellipseAngularTrace a b H θ :=
  ellipseAngularTrace_periodic a b H θ

/-- If $H$ is continuous on the ellipse boundary $\{w^2 / a^2 + z^2 / b^2 = 1\}$ ($a, b \neq 0$),
then its angular trace `ellipseAngularTrace a b H` is continuous on $\mathbb{R}$. -/
theorem continuous_ellipseAngularTrace {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {H : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : ContinuousOn H {p | (p 0) ^ 2 / a ^ 2 + (p 1) ^ 2 / b ^ 2 = 1}) :
    Continuous (ellipseAngularTrace a b H) := by
  rw [ellipseAngularTrace_def]
  exact hH.comp_continuous (continuous_ghizzettiVec_angle a b 1) fun θ ↦
    ghizzettiVec_one_mem_boundary ha hb θ

/-- Parametrization $\theta \mapsto T(\rho)^{-1}(a \cos\theta, b \sin\theta)$ of the disk boundary
$\partial C_R = \mathrm{sphere}(0, R)$ induced by the Cholesky-rotation equivalence and the outer
Ghizzetti circle $r = 1$. -/
noncomputable def diskBoundaryCurve (R ρ θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  choleskyInvLinearMap ρ (ghizzettiVec (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ) 1 θ)

/-- Definitional unfolding of `diskBoundaryCurve`. -/
theorem diskBoundaryCurve_def (R ρ : ℝ) :
    diskBoundaryCurve R ρ = fun θ ↦
      choleskyInvLinearMap ρ (ghizzettiVec (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ) 1 θ) :=
  rfl

/-- Pointwise evaluation of `diskBoundaryCurve`. -/
theorem diskBoundaryCurve_apply (R ρ θ : ℝ) :
    diskBoundaryCurve R ρ θ =
      choleskyInvLinearMap ρ (ghizzettiVec (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ) 1 θ) :=
  rfl

/-- Continuity of `diskBoundaryCurve R ρ` on $\mathbb{R}$. -/
theorem continuous_diskBoundaryCurve (R ρ : ℝ) : Continuous (diskBoundaryCurve R ρ) := by
  rw [diskBoundaryCurve_def]
  exact (choleskyInvLinearMap ρ).continuous.comp
    (continuous_ghizzettiVec_angle (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ) 1)

/-- $2\pi$-periodicity of `diskBoundaryCurve R ρ`. -/
theorem diskBoundaryCurve_periodic (R ρ : ℝ) :
    Function.Periodic (diskBoundaryCurve R ρ) (2 * Real.pi) := fun θ ↦ by
  rw [diskBoundaryCurve_apply, diskBoundaryCurve_apply, ghizzettiVec_add_two_pi]

/-- Shifting the angle by $2\pi$ preserves `diskBoundaryCurve`. -/
@[simp]
theorem diskBoundaryCurve_add_two_pi (R ρ θ : ℝ) :
    diskBoundaryCurve R ρ (θ + 2 * Real.pi) = diskBoundaryCurve R ρ θ :=
  diskBoundaryCurve_periodic R ρ θ

/-- For $R > 0$ and $\rho \in (-1, 1) \setminus \{0\}$, `diskBoundaryCurve R ρ θ` lies on the
circle `Metric.sphere 0 R` for all $\theta \in \mathbb{R}$. -/
theorem diskBoundaryCurve_mem_sphere {R ρ : ℝ} (hR : 0 < R) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (hρ0 : ρ ≠ 0) (θ : ℝ) :
    diskBoundaryCurve R ρ θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R := by
  have ha : ellipseSemiMajor R ρ ≠ 0 := (ellipseSemiMajor_pos hR hρ).ne'
  have hb : ellipseSemiMinor R ρ ≠ 0 := (ellipseSemiMinor_pos hR).ne'
  rw [← choleskyLinearMap_mem_canonicalEllipseBoundary_iff hR hρ hρ0, diskBoundaryCurve_apply,
    choleskyLinearMap_choleskyInvLinearMap hρ hρ0, mem_canonicalEllipseBoundary_iff]
  exact ghizzettiVec_one_mem_boundary ha hb θ

/-- Surjectivity of `diskBoundaryCurve R ρ` from $[0, 2\pi]$ onto `Metric.sphere 0 R` for $R > 0$
and $\rho \in (-1, 1) \setminus \{0\}$. -/
theorem diskBoundaryCurve_surj_sphere {R ρ : ℝ} (hR : 0 < R) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (hρ0 : ρ ≠ 0) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R) :
    ∃ θ ∈ Set.Icc 0 (2 * Real.pi), diskBoundaryCurve R ρ θ = x := by
  have ha : 0 < ellipseSemiMajor R ρ := ellipseSemiMajor_pos hR hρ
  have hb : 0 < ellipseSemiMinor R ρ := ellipseSemiMinor_pos hR
  have hxE : choleskyLinearMap ρ x ∈ canonicalEllipseBoundary R ρ :=
    (choleskyLinearMap_mem_canonicalEllipseBoundary_iff hR hρ hρ0 x).mpr hx
  obtain ⟨θ, hθ, hvec⟩ := ghizzettiVec_one_surj_boundary ha hb
    (mem_canonicalEllipseBoundary_iff.mp hxE)
  refine ⟨θ, hθ, ?_⟩
  rw [diskBoundaryCurve_apply, hvec, choleskyInvLinearMap_choleskyLinearMap hρ hρ0]

/-- Angular trace $h(\theta) = g(\mathrm{diskBoundaryCurve}(R, \rho, \theta))$ of a disk boundary
function $g : \mathbb{R}^2 \to \mathbb{R}$ pulled back to $[0, 2\pi]$. -/
noncomputable def diskAngularTrace (R ρ : ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : ℝ) : ℝ :=
  g (diskBoundaryCurve R ρ θ)

/-- Definitional unfolding of `diskAngularTrace`. -/
theorem diskAngularTrace_def (R ρ : ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    diskAngularTrace R ρ g = fun θ ↦ g (diskBoundaryCurve R ρ θ) := rfl

/-- Pointwise evaluation of `diskAngularTrace`. -/
theorem diskAngularTrace_apply (R ρ : ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : ℝ) :
    diskAngularTrace R ρ g θ = g (diskBoundaryCurve R ρ θ) := rfl

/-- Identification of `diskAngularTrace R ρ g` with `ellipseAngularTrace` of `g ∘ T(ρ)⁻¹`. -/
theorem diskAngularTrace_eq_ellipseAngularTrace (R ρ : ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    diskAngularTrace R ρ g =
      ellipseAngularTrace (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ)
        (fun p ↦ g (choleskyInvLinearMap ρ p)) := rfl

/-- $2\pi$-periodicity of `diskAngularTrace`. -/
theorem diskAngularTrace_periodic (R ρ : ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Function.Periodic (diskAngularTrace R ρ g) (2 * Real.pi) := fun θ ↦ by
  rw [diskAngularTrace_apply, diskAngularTrace_apply, diskBoundaryCurve_add_two_pi]

/-- Shifting the angle by $2\pi$ preserves `diskAngularTrace`. -/
@[simp]
theorem diskAngularTrace_add_two_pi (R ρ : ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : ℝ) :
    diskAngularTrace R ρ g (θ + 2 * Real.pi) = diskAngularTrace R ρ g θ :=
  diskAngularTrace_periodic R ρ g θ

/-- For $R > 0$, $\rho \in (-1, 1) \setminus \{0\}$, and $g$ continuous on `Metric.sphere 0 R`,
`diskAngularTrace R ρ g` is continuous on $\mathbb{R}$. -/
theorem continuous_diskAngularTrace {R ρ : ℝ} (hR : 0 < R) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (hρ0 : ρ ≠ 0) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContinuousOn g (Metric.sphere 0 R)) :
    Continuous (diskAngularTrace R ρ g) := by
  rw [diskAngularTrace_def]
  exact hg.comp_continuous (continuous_diskBoundaryCurve R ρ)
    (diskBoundaryCurve_mem_sphere hR hρ hρ0)

/-! ### Chebyshev-Joukowsky Polynomial Modes and Interior Harmonic Series -/

private noncomputable def euclideanFin2ToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun p := ⟨p 0, p 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv z := by apply Complex.ext <;> rfl
  map_add' p q := by apply Complex.ext <;> simp
  map_smul' c p := by apply Complex.ext <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq]

private lemma focal_scale_eq {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    let q := annulusRadiusQ a b; let c := Real.sqrt (a ^ 2 - b ^ 2)
    0 < c ∧ c * q = a - b ∧ c * q⁻¹ = a + b := by
  intro q c
  have hab : 0 < a + b := by linarith
  have hsub : 0 < a - b := sub_pos.mpr hba
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
  have hc2 : c ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have hq_pos : 0 < q := annulusRadiusQ_pos hb hba
  have hq2 : q ^ 2 = (a - b) / (a + b) := annulusRadiusQ_sq hb hba
  have hcq_sq : (c * q) ^ 2 = (a - b) ^ 2 := by rw [mul_pow, hc2, hq2]; field_simp; ring
  have hcq : c * q = a - b := by nlinarith [mul_pos hc_pos hq_pos]
  have hcq_inv : c * q⁻¹ = a + b := by
    have hq_ne : q ≠ 0 := hq_pos.ne'
    apply mul_right_cancel₀ hq_ne
    calc (c * q⁻¹) * q = c * (q⁻¹ * q) := by ring
      _ = c := by rw [inv_mul_cancel₀ hq_ne, mul_one]
      _ = (a + b) * q := by
        have h1 : (c * q) * (a + b) = (a - b) * (a + b) := by rw [hcq]
        nlinarith
  exact ⟨hc_pos, hcq, hcq_inv⟩

private lemma ghizzettiVec_div_focal_eq_joukowsky {a b r : ℝ} (hb : 0 < b) (hba : b < a)
    (θ : ℝ) :
    let q := annulusRadiusQ a b; let c := Real.sqrt (a ^ 2 - b ^ 2)
    let p := ghizzettiVec a b r θ
    (⟨p 0, p 1⟩ : ℂ) / (c : ℂ) =
      Complex.joukowsky (((q⁻¹ * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  obtain ⟨hc_pos, hcq, hcq_inv⟩ := focal_scale_eq hb hba
  set q := annulusRadiusQ a b; set c := Real.sqrt (a ^ 2 - b ^ 2)
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  set ξ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hpol : joukowskyMap a b ξ =
      (ghizzettiW a b r θ : ℂ) + (ghizzettiZ a b r θ : ℂ) * Complex.I :=
    joukowskyMap_polar_eq a b r θ
  have hp_eq : (⟨ghizzettiVec a b r θ 0, ghizzettiVec a b r θ 1⟩ : ℂ) =
      (ghizzettiW a b r θ : ℂ) + (ghizzettiZ a b r θ : ℂ) * Complex.I := by
    rw [ghizzettiVec_zero, ghizzettiVec_one]; apply Complex.ext <;> simp
  have hz_eq : ((q⁻¹ * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
      ((q⁻¹ : ℝ) : ℂ) * ξ := by dsimp only [ξ]; push_cast; ring
  have hq_inv : (((q⁻¹ : ℝ) : ℂ))⁻¹ = (q : ℂ) := by rw [Complex.ofReal_inv, inv_inv]
  dsimp only
  rw [hp_eq, ← hpol, hz_eq, div_eq_iff hc_ne, joukowskyMap_def, Complex.joukowsky_def,
    mul_inv ((q⁻¹ : ℝ) : ℂ) ξ, hq_inv]
  have hscale : (((q⁻¹ : ℝ) : ℂ) * ξ + (q : ℂ) * ξ⁻¹) / 2 * (c : ℂ) =
      ((c * q⁻¹ : ℝ) : ℂ) / 2 * ξ + ((c * q : ℝ) : ℂ) / 2 * ξ⁻¹ := by push_cast; ring
  rw [hscale, hcq_inv, hcq]; push_cast; ring

/-- Chebyshev-Joukowsky mode identity: for $0 < b < a$, $r > 0$, $\theta \in \mathbb{R}$, and
$k \in \mathbb{N}$, evaluating $2 q^k T_k(\zeta / \sqrt{a^2 - b^2})$ at the complexified Ghizzetti
point $\zeta = w(r, \theta) + i z(r, \theta)$ yields `ghizzettiCosMode q k r θ` as its real part
and `ghizzettiSinMode q k r θ` as its imaginary part. -/
theorem chebyshev_joukowsky_modes_ghizzettiVec {a b r : ℝ} (hb : 0 < b) (hba : b < a)
    (hr : 0 < r) (θ : ℝ) (k : ℕ) :
    let q := annulusRadiusQ a b; let c := Real.sqrt (a ^ 2 - b ^ 2)
    let p := ghizzettiVec a b r θ; let ζ : ℂ := ⟨p 0, p 1⟩
    2 * q ^ k * ((Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (ζ / (c : ℂ))).re =
        ghizzettiCosMode q k r θ ∧
      2 * q ^ k * ((Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (ζ / (c : ℂ))).im =
        ghizzettiSinMode q k r θ := by
  dsimp only; set q := annulusRadiusQ a b
  have hq_pos : 0 < q := annulusRadiusQ_pos hb hba
  set z : ℂ := ((q⁻¹ * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_ne : z ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (mul_pos (inv_pos.mpr hq_pos) hr).ne') (Complex.exp_ne_zero _)
  rw [ghizzettiVec_div_focal_eq_joukowsky hb hba θ,
    Complex.eval_chebyshevT_joukowsky hz_ne (k : ℤ), zpow_natCast, zpow_neg, zpow_natCast]
  have h1 : (q : ℂ) ^ k * z ^ k =
      ((r ^ k : ℝ) : ℂ) * Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    dsimp only [z]
    rw [← mul_pow, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel_left₀ hq_pos.ne',
      mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have hqz_inv : (q : ℂ) * z⁻¹ =
      ((q ^ 2 / r : ℝ) : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    dsimp only [z]
    rw [mul_inv, ← Complex.exp_neg, ← Complex.ofReal_inv, ← mul_assoc, ← Complex.ofReal_mul]
    congr 1
    · congr 1
      have hq_ne : q ≠ 0 := hq_pos.ne'
      have hr_ne : r ≠ 0 := hr.ne'
      field_simp
    · congr 1; push_cast; ring
  have h2 : (q : ℂ) ^ k * (z ^ k)⁻¹ =
      ((q ^ (2 * k) / r ^ k : ℝ) : ℂ) *
        Complex.exp (((-((k : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
    rw [← inv_pow, ← mul_pow, hqz_inv, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    congr 1
    · congr 1; rw [div_pow, ← pow_mul]
    · congr 1; push_cast; ring
  have hcomb : (2 : ℂ) * (q : ℂ) ^ k * ((z ^ k + (z ^ k)⁻¹) / 2) =
      (ghizzettiCosMode q k r θ : ℂ) + (ghizzettiSinMode q k r θ : ℂ) * Complex.I := by
    rw [show (2 : ℂ) * (q : ℂ) ^ k * ((z ^ k + (z ^ k)⁻¹) / 2) =
      (q : ℂ) ^ k * z ^ k + (q : ℂ) ^ k * (z ^ k)⁻¹ by ring,
      h1, h2, ghizzettiCosMode_def, ghizzettiSinMode_def]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.I_re, Complex.I_im, mul_zero,
        add_zero]; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.I_re, Complex.I_im, mul_one]
      ring
  have hre : ((2 : ℂ) * (q : ℂ) ^ k * ((z ^ k + (z ^ k)⁻¹) / 2)).re =
      2 * q ^ k * (((z ^ k + (z ^ k)⁻¹) / 2)).re := by
    rw [show (2 : ℂ) * (q : ℂ) ^ k = ((2 * q ^ k : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have him : ((2 : ℂ) * (q : ℂ) ^ k * ((z ^ k + (z ^ k)⁻¹) / 2)).im =
      2 * q ^ k * (((z ^ k + (z ^ k)⁻¹) / 2)).im := by
    rw [show (2 : ℂ) * (q : ℂ) ^ k = ((2 * q ^ k : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact ⟨by rw [← hre, hcomb]; simp, by rw [← him, hcomb]; simp⟩

/-- Global Cartesian harmonic Chebyshev-Fourier series on the canonical ellipse $E$ associated
with semi-axes $a, b$ and $2\pi$-periodic boundary data $h$:
$$u(w, z) = \frac{1}{2\pi}\int_0^{2\pi} h(\tau)\,d\tau + \sum_{k=1}^{\infty} 2 q^k
  \left(A_k \mathrm{Re}\, T_k\!\left(\frac{w + i z}{\sqrt{a^2 - b^2}}\right) +
        B_k \mathrm{Im}\, T_k\!\left(\frac{w + i z}{\sqrt{a^2 - b^2}}\right)\right).$$ -/
noncomputable def ellipseHarmonicSeries (a b : ℝ) (h : ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let q := annulusRadiusQ a b; let c := Real.sqrt (a ^ 2 - b ^ 2); let ζ : ℂ := ⟨p 0, p 1⟩
  (1 / (2 * Real.pi)) * (∫ τ in (0 : ℝ)..(2 * Real.pi), h τ) +
    ∑' n : ℕ,
      let k := n + 1
      let w := (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (ζ / (c : ℂ))
      ghizzettiFourierA q h k * (2 * q ^ k * w.re) +
        ghizzettiFourierB q h k * (2 * q ^ k * w.im)

/-- Definitional unfolding of `ellipseHarmonicSeries`. -/
theorem ellipseHarmonicSeries_def (a b : ℝ) (h : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ellipseHarmonicSeries a b h p =
      let q := annulusRadiusQ a b; let c := Real.sqrt (a ^ 2 - b ^ 2); let ζ : ℂ := ⟨p 0, p 1⟩
      (1 / (2 * Real.pi)) * (∫ τ in (0 : ℝ)..(2 * Real.pi), h τ) +
        ∑' n : ℕ,
          let k := n + 1
          let w := (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (ζ / (c : ℂ))
          ghizzettiFourierA q h k * (2 * q ^ k * w.re) +
            ghizzettiFourierB q h k * (2 * q ^ k * w.im) := rfl

/-- Exact agreement between `ellipseHarmonicSeries` and `ghizzettiPoissonIntegral` across the
half-open annulus $r \in [q, 1)$ (including the interfocal circle $r = q$). -/
theorem ellipseHarmonicSeries_ghizzettiVec {a b r : ℝ} (hb : 0 < b) (hba : b < a)
    (hr : r ∈ Set.Ico (annulusRadiusQ a b) 1) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume 0 (2 * Real.pi)) (θ : ℝ) :
    ellipseHarmonicSeries a b h (ghizzettiVec a b r θ) = ghizzettiPoissonIntegral a b h r θ := by
  have hr_pos : 0 < r := (annulusRadiusQ_pos hb hba).trans_le hr.1
  rw [ellipseHarmonicSeries_def, ghizzettiPoissonIntegral_eq_fourier_series hb hba hr hh θ]
  dsimp only; congr 1; refine tsum_congr fun n ↦ ?_
  obtain ⟨hre, him⟩ := chebyshev_joukowsky_modes_ghizzettiVec hb hba hr_pos θ (n + 1)
  dsimp only at hre him; rw [hre, him]

/-- Cartesian Dirichlet solution on the canonical ellipse of semi-axes $a > b > 0$ with boundary
values $H : \mathbb{R}^2 \to \mathbb{R}$: equals `ellipseHarmonicSeries` of
`ellipseAngularTrace a b H` inside $\{w^2 / a^2 + z^2 / b^2 < 1\}$ and $H$ on the complement. -/
noncomputable def ellipseDirichletSolution (a b : ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if (p 0) ^ 2 / a ^ 2 + (p 1) ^ 2 / b ^ 2 < 1 then
    ellipseHarmonicSeries a b (ellipseAngularTrace a b H) p
  else
    H p

/-- Definitional unfolding of `ellipseDirichletSolution`. -/
theorem ellipseDirichletSolution_def (a b : ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ellipseDirichletSolution a b H p =
      if (p 0) ^ 2 / a ^ 2 + (p 1) ^ 2 / b ^ 2 < 1 then
        ellipseHarmonicSeries a b (ellipseAngularTrace a b H) p
      else
        H p := rfl

/-- On the open ellipse $\{w^2 / a^2 + z^2 / b^2 < 1\}$, `ellipseDirichletSolution` equals
`ellipseHarmonicSeries a b (ellipseAngularTrace a b H)`. -/
theorem ellipseDirichletSolution_of_mem_ellipse {a b : ℝ} (H : EuclideanSpace ℝ (Fin 2) → ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : (p 0) ^ 2 / a ^ 2 + (p 1) ^ 2 / b ^ 2 < 1) :
    ellipseDirichletSolution a b H p =
      ellipseHarmonicSeries a b (ellipseAngularTrace a b H) p := by
  rw [ellipseDirichletSolution_def, ite_eq_left hp]

/-- On the ellipse boundary $\{w^2 / a^2 + z^2 / b^2 = 1\}$, `ellipseDirichletSolution` evaluates
to $H$. -/
theorem ellipseDirichletSolution_of_mem_boundary {a b : ℝ} (H : EuclideanSpace ℝ (Fin 2) → ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : (p 0) ^ 2 / a ^ 2 + (p 1) ^ 2 / b ^ 2 = 1) :
    ellipseDirichletSolution a b H p = H p := by
  rw [ellipseDirichletSolution_def, ite_eq_right (by linarith)]

private lemma ghizzettiVec_mem_open_ellipse_of_mem_Ico {a b r : ℝ} (hb : 0 < b) (hba : b < a)
    (hr : r ∈ Set.Ico (annulusRadiusQ a b) 1) (θ : ℝ) :
    (ghizzettiVec a b r θ 0) ^ 2 / a ^ 2 + (ghizzettiVec a b r θ 1) ^ 2 / b ^ 2 < 1 := by
  rcases eq_or_lt_of_le hr.1 with rfl | hgt
  · have ha : 0 < a := hb.trans hba
    have hc_nn : 0 ≤ a ^ 2 - b ^ 2 := by nlinarith
    rw [ghizzettiVec_q_eq_focal hb hba θ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow two_ne_zero, zero_div, add_zero,
      mul_pow, Real.sq_sqrt hc_nn]
    have hcos : Real.cos θ ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
    exact (div_lt_one (sq_pos_of_pos ha)).mpr (by nlinarith)
  · exact ghizzettiVec_mem_ellipse hb hba hgt hr.2 θ

/-- Exact agreement between `ellipseDirichletSolution` and `ghizzettiPoissonExt` on the entire
closed annulus $r \in [q, 1]$. -/
theorem ellipseDirichletSolution_ghizzettiVec {a b r : ℝ} (hb : 0 < b) (hba : b < a)
    (hr : r ∈ Set.Icc (annulusRadiusQ a b) 1) {H : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : IntervalIntegrable (ellipseAngularTrace a b H) volume 0 (2 * Real.pi)) (θ : ℝ) :
    ellipseDirichletSolution a b H (ghizzettiVec a b r θ) =
      ghizzettiPoissonExt a b (ellipseAngularTrace a b H) r θ := by
  have ha : 0 < a := hb.trans hba
  rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
  · rw [ellipseDirichletSolution_of_mem_boundary H
      (ghizzettiVec_one_mem_boundary ha.ne' hb.ne' θ), ghizzettiPoissonExt_one,
      ellipseAngularTrace_apply]
  · have hmem := ghizzettiVec_mem_open_ellipse_of_mem_Ico hb hba ⟨hr.1, hr_lt⟩ θ
    rw [ellipseDirichletSolution_of_mem_ellipse H hmem,
      ellipseHarmonicSeries_ghizzettiVec hb hba ⟨hr.1, hr_lt⟩ hH θ, ghizzettiPoissonExt_def,
      ite_eq_right hr_lt.ne]

/-- Exact agreement between `ellipseDirichletSolution` and `ellipticPoissonExt` across the closed
elliptic strip $\eta \in [0, \hat{\eta}]$. -/
theorem ellipseDirichletSolution_ellipticVec {a b η : ℝ} (hb : 0 < b) (hba : b < a)
    (hη : η ∈ Set.Icc 0 (ellipticHatEta a b)) {H : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : IntervalIntegrable (ellipseAngularTrace a b H) volume 0 (2 * Real.pi)) (φ : ℝ) :
    ellipseDirichletSolution a b H (ellipticVec a b η φ) =
      ellipticPoissonExt a b (ellipseAngularTrace a b H) η φ := by
  set q := annulusRadiusQ a b
  have hq_pos : 0 < q := annulusRadiusQ_pos hb hba
  have hr_ge : q ≤ q * Real.exp η := le_mul_of_one_le_right hq_pos.le (Real.one_le_exp hη.1)
  have hr_le : q * Real.exp η ≤ 1 := by
    calc q * Real.exp η ≤ q * Real.exp (ellipticHatEta a b) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hη.2) hq_pos.le
      _ = 1 := by rw [exp_ellipticHatEta hb hba, mul_inv_cancel₀ hq_pos.ne']
  rw [ellipticVec_eq_ghizzettiVec hb hba η φ,
    ellipseDirichletSolution_ghizzettiVec hb hba ⟨hr_ge, hr_le⟩ hH φ]
  rcases eq_or_lt_of_le hη.2 with rfl | hη_lt
  · have hr1 : q * Real.exp (ellipticHatEta a b) = 1 := by
      rw [exp_ellipticHatEta hb hba, mul_inv_cancel₀ hq_pos.ne']
    rw [hr1, ghizzettiPoissonExt_one, ellipticPoissonExt_hatEta]
  · have hr_lt : q * Real.exp η < 1 := by
      calc q * Real.exp η < q * Real.exp (ellipticHatEta a b) :=
            mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hη_lt) hq_pos
        _ = 1 := by rw [exp_ellipticHatEta hb hba, mul_inv_cancel₀ hq_pos.ne']
    rw [ghizzettiPoissonExt_def, ite_eq_right hr_lt.ne, ellipticPoissonExt_of_ne _ hη_lt.ne,
      ellipticPoissonIntegral_eq_ghizzetti_integral hb hba, ghizzettiPoissonIntegral_def]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [ghizzettiKernel_def]; rfl

/-! ### Closed-Ellipse Surjectivity and Coordinate Inversion -/

/-- Surjectivity of `ghizzettiVec a b` from the compact rectangle $[q, 1] \times [0, 2\pi]$ onto
the closed ellipse $\{w^2 / a^2 + z^2 / b^2 \le 1\}$, together with explicit coordinate recovery
`ghizzettiInvR a b (p 0) (p 1) = r` and `|Real.sin θ| = ghizzettiInvSinAbs a b (p 0) (p 1)`. -/
theorem ghizzettiVec_surj_closedEllipse {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : (p 0) ^ 2 / a ^ 2 + (p 1) ^ 2 / b ^ 2 ≤ 1) :
    ∃ r ∈ Set.Icc (annulusRadiusQ a b) 1, ∃ θ ∈ Set.Icc 0 (2 * Real.pi),
      ghizzettiVec a b r θ = p ∧
        ghizzettiInvR a b (p 0) (p 1) = r ∧
        |Real.sin θ| = ghizzettiInvSinAbs a b (p 0) (p 1) := by
  have ha : 0 < a := hb.trans hba
  set q := annulusRadiusQ a b
  have hq_pos : 0 < q := annulusRadiusQ_pos hb hba
  have hq_lt1 : q < 1 := annulusRadiusQ_lt_one hb hba
  suffices hex : ∃ r ∈ Set.Icc q 1, ∃ θ ∈ Set.Icc 0 (2 * Real.pi), ghizzettiVec a b r θ = p by
    obtain ⟨r, hr, θ, hθ, hp_eq⟩ := hex
    refine ⟨r, hr, θ, hθ, hp_eq, ?_, ?_⟩
    · rw [← hp_eq, ghizzettiVec_zero, ghizzettiVec_one, ghizzettiW_def, ghizzettiZ_def,
        ← div_eq_mul_one_div]
      exact ghizzettiInvR_ghizzettiMap hb hba hr.1 θ
    · rw [← hp_eq, ghizzettiVec_zero, ghizzettiVec_one, ghizzettiW_def, ghizzettiZ_def,
        ← div_eq_mul_one_div]
      exact ghizzettiInvSinAbs_ghizzettiMap hb hba hr.1 θ
  rcases eq_or_lt_of_le hp with hp_bdry | hp_int
  · obtain ⟨θ, hθ, hvec⟩ := ghizzettiVec_one_surj_boundary ha hb hp_bdry
    exact ⟨1, ⟨hq_lt1.le, le_rfl⟩, θ, hθ, hvec⟩
  · set c := Real.sqrt (a ^ 2 - b ^ 2)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
    by_cases hfoc : p 1 = 0 ∧ |p 0| ≤ c
    · obtain ⟨hp1, hp0⟩ := hfoc
      have hdiv : p 0 / c ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Set.mem_Icc, div_le_iff₀ hc_pos, le_div_iff₀ hc_pos]
        exact ⟨by linarith [(abs_le.mp hp0).1], by linarith [(abs_le.mp hp0).2]⟩
      let θ := Real.arccos (p 0 / c)
      refine ⟨q, ⟨le_rfl, hq_lt1.le⟩, θ,
        ⟨Real.arccos_nonneg _, (Real.arccos_le_pi _).trans (by linarith [Real.pi_pos])⟩, ?_⟩
      rw [ghizzettiVec_q_eq_focal hb hba θ]
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        change c * Real.cos θ = p 0
        rw [Real.cos_arccos hdiv.1 hdiv.2, mul_div_cancel₀ _ hc_pos.ne']
      · simp [hp1]
    · have hmem_t : (⟨p 0, p 1⟩ : ℂ) ∈
          {ζ : ℂ | ζ.re ^ 2 / a ^ 2 + ζ.im ^ 2 / b ^ 2 < 1} \
            {ζ | ζ.im = 0 ∧ |ζ.re| ≤ Real.sqrt (a ^ 2 - b ^ 2)} := ⟨hp_int, hfoc⟩
      obtain ⟨ξ, ⟨hξ_gt, hξ_lt⟩, hξ_eq⟩ := (joukowskyMap_bijOn_annulus hb hba).surjOn hmem_t
      let r := ‖ξ‖
      let θ : ℝ := if 0 ≤ ξ.arg then ξ.arg else ξ.arg + 2 * Real.pi
      have hθ_mem : θ ∈ Set.Icc 0 (2 * Real.pi) := by
        dsimp only [θ]; split_ifs with h0
        · exact ⟨h0, (Complex.arg_le_pi ξ).trans (by linarith [Real.pi_pos])⟩
        · push Not at h0; exact ⟨by linarith [Complex.neg_pi_lt_arg ξ], by linarith⟩
      have hpolar_ξ : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = ξ := by
        have hbase : (r : ℂ) * Complex.exp ((ξ.arg : ℂ) * Complex.I) = ξ :=
          Complex.norm_mul_exp_arg_mul_I ξ
        dsimp only [θ]; split_ifs with h0
        · exact hbase
        · rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
            Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one, hbase]
      rw [← hpolar_ξ, joukowskyMap_polar_eq] at hξ_eq
      refine ⟨r, ⟨hξ_gt.le, hξ_lt.le⟩, θ, hθ_mem, ?_⟩
      ext i; fin_cases i
      · simpa [ghizzettiVec_zero] using congr_arg Complex.re hξ_eq
      · simpa [ghizzettiVec_one] using congr_arg Complex.im hξ_eq

/-! ### Harmonicity Across the Focal Segment and Continuity on the Closed Ellipse -/

private noncomputable def complexChebyshevTerm (a b : ℝ) (h : ℝ → ℝ) (n : ℕ) (ζ : ℂ) : ℂ :=
  let q := annulusRadiusQ a b; let c := Real.sqrt (a ^ 2 - b ^ 2); let k := n + 1
  ((ghizzettiFourierA q h k : ℂ) - Complex.I * (ghizzettiFourierB q h k : ℂ)) *
    ((2 * (q : ℂ) ^ k) * (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (ζ / (c : ℂ)))

private lemma complexChebyshevTerm_re (a b : ℝ) (h : ℝ → ℝ) (n : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (complexChebyshevTerm a b h n ⟨p 0, p 1⟩).re =
      let q := annulusRadiusQ a b; let c := Real.sqrt (a ^ 2 - b ^ 2); let k := n + 1
      let w := (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval ((⟨p 0, p 1⟩ : ℂ) / (c : ℂ))
      ghizzettiFourierA q h k * (2 * q ^ k * w.re) +
        ghizzettiFourierB q h k * (2 * q ^ k * w.im) := by
  dsimp only [complexChebyshevTerm]
  set q := annulusRadiusQ a b; set c := Real.sqrt (a ^ 2 - b ^ 2); set k := n + 1
  have h2q : (2 : ℂ) * (q : ℂ) ^ k = ((2 * q ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [h2q]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, add_zero]
  ring

private lemma norm_ghizzettiFourier_pair_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume 0 (2 * Real.pi)) (n : ℕ) :
    ‖(ghizzettiFourierA q h (n + 1) : ℂ) -
        Complex.I * (ghizzettiFourierB q h (n + 1) : ℂ)‖ ≤
      (2 / (Real.pi * (1 - q ^ 2))) * ∫ τ in (0 : ℝ)..(2 * Real.pi), |h τ| := by
  set k := n + 1
  have hpi2 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hq2_pos : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith)
  have hq2k_le : q ^ (2 * k) ≤ q ^ 2 := pow_le_pow_of_le_one hq0 hq1.le (by omega)
  have hh_abs : IntervalIntegrable (fun τ ↦ |h τ|) volume 0 (2 * Real.pi) := by
    simpa only [Real.norm_eq_abs] using hh.norm
  have hint_le : ∀ g : ℝ → ℝ, (∀ τ, |g τ| ≤ 1) →
      |∫ τ in (0 : ℝ)..(2 * Real.pi), h τ * g τ| ≤ ∫ τ in (0 : ℝ)..(2 * Real.pi), |h τ| :=
    fun g hg ↦ Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_of_norm_le hpi2
      (Filter.Eventually.of_forall fun τ _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hg τ)) hh_abs
  set M := (1 / (Real.pi * (1 - q ^ 2))) * ∫ τ in (0 : ℝ)..(2 * Real.pi), |h τ|
  have hA : |ghizzettiFourierA q h k| ≤ M := by
    rw [ghizzettiFourierA_def, abs_mul, abs_of_pos (one_div_pos.mpr (by positivity))]
    exact mul_le_mul
      (div_le_div₀ zero_le_one le_rfl (mul_pos Real.pi_pos hq2_pos)
        (mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hq0 (2 * k)]) Real.pi_pos.le))
      (hint_le _ fun _ ↦ Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
  have hB : |ghizzettiFourierB q h k| ≤ M := by
    rw [ghizzettiFourierB_def, abs_mul, abs_of_pos (one_div_pos.mpr
      (mul_pos Real.pi_pos (by linarith)))]
    exact mul_le_mul
      (div_le_div₀ zero_le_one le_rfl (mul_pos Real.pi_pos hq2_pos)
        (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le))
      (hint_le _ fun _ ↦ Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
  have h2M : (2 / (Real.pi * (1 - q ^ 2))) * (∫ τ in (0 : ℝ)..(2 * Real.pi), |h τ|) = M + M := by
    dsimp only [M]; ring
  rw [h2M]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add hA hB

private lemma norm_chebyshev_scaled_le_on_bernstein {a b r₀ : ℝ} (hb : 0 < b) (hba : b < a)
    (hr₀ : r₀ ∈ Set.Ioo (annulusRadiusQ a b) 1) {ζ : ℂ}
    (hζ : ζ / (Real.sqrt (a ^ 2 - b ^ 2) : ℂ) ∈
      Complex.bernsteinEllipse (r₀ / annulusRadiusQ a b)) (k : ℕ) :
    ‖(2 * (annulusRadiusQ a b : ℂ) ^ k) *
      (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (ζ / (Real.sqrt (a ^ 2 - b ^ 2) : ℂ))‖ ≤
      2 * r₀ ^ k := by
  set q := annulusRadiusQ a b
  have hq_pos : 0 < q := annulusRadiusQ_pos hb hba
  have hr₀_pos : 0 < r₀ := hq_pos.trans hr₀.1
  rw [Complex.bernsteinEllipse_def] at hζ
  obtain ⟨z, ⟨hz1, hz2⟩, hz_eq⟩ := hζ
  rw [inv_div] at hz1
  have hz_pos : 0 < ‖z‖ := (div_pos hq_pos hr₀_pos).trans hz1
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  rw [← hz_eq, Complex.eval_chebyshevT_joukowsky hz_ne (k : ℤ), zpow_natCast, zpow_neg,
    zpow_natCast]
  rw [show (2 * (q : ℂ) ^ k) * ((z ^ k + (z ^ k)⁻¹) / 2) =
      ((q : ℂ) * z) ^ k + ((q : ℂ) * z⁻¹) ^ k by rw [mul_pow, mul_pow, inv_pow]; ring]
  have hqz1 : ‖(q : ℂ) * z‖ ≤ r₀ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq_pos.le]
    calc q * ‖z‖ ≤ q * (r₀ / q) := mul_le_mul_of_nonneg_left hz2.le hq_pos.le
      _ = r₀ := mul_div_cancel₀ r₀ hq_pos.ne'
  have hqz2 : ‖(q : ℂ) * z⁻¹‖ ≤ r₀ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hq_pos.le, ← div_eq_mul_inv]
    calc q / ‖z‖ ≤ q / (q / r₀) := div_le_div_of_nonneg_left hq_pos.le (div_pos hq_pos hr₀_pos)
          hz1.le
      _ = r₀ := by have := hq_pos.ne'; have := hr₀_pos.ne'; field_simp
  calc ‖((q : ℂ) * z) ^ k + ((q : ℂ) * z⁻¹) ^ k‖
      ≤ ‖((q : ℂ) * z) ^ k‖ + ‖((q : ℂ) * z⁻¹) ^ k‖ := norm_add_le _ _
    _ = ‖(q : ℂ) * z‖ ^ k + ‖(q : ℂ) * z⁻¹‖ ^ k := by rw [norm_pow, norm_pow]
    _ ≤ r₀ ^ k + r₀ ^ k := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hqz1 k)
          (pow_le_pow_left₀ (norm_nonneg _) hqz2 k)
    _ = 2 * r₀ ^ k := by ring

private lemma exists_subellipse_mem {a b : ℝ} (hb : 0 < b) (hba : b < a) {ζ : ℂ}
    (hζ : ζ.re ^ 2 / a ^ 2 + ζ.im ^ 2 / b ^ 2 < 1) :
    ∃ r₀ ∈ Set.Ioo (annulusRadiusQ a b) 1,
      ζ / (Real.sqrt (a ^ 2 - b ^ 2) : ℂ) ∈
        Complex.bernsteinEllipse (r₀ / annulusRadiusQ a b) := by
  obtain ⟨hc_pos, hcq, hcq_inv⟩ := focal_scale_eq hb hba
  set q := annulusRadiusQ a b; set c := Real.sqrt (a ^ 2 - b ^ 2)
  have hq_pos : 0 < q := annulusRadiusQ_pos hb hba
  have hq_lt1 : q < 1 := annulusRadiusQ_lt_one hb hba
  have ha : 0 < a := hb.trans hba
  let A : ℝ → ℝ := fun r ↦ (a + b) / 2 * r + (a - b) / 2 * r⁻¹
  let B : ℝ → ℝ := fun r ↦ (a + b) / 2 * r - (a - b) / 2 * r⁻¹
  have hA1 : A 1 = a := by dsimp [A]; ring
  have hB1 : B 1 = b := by dsimp [B]; ring
  let φ : ℝ → ℝ := fun r ↦ ζ.re ^ 2 / A r ^ 2 + ζ.im ^ 2 / B r ^ 2
  have hφ_cont : ContinuousAt φ 1 := by
    have hA_cont : ContinuousAt A 1 := by dsimp [A]; fun_prop (disch := norm_num)
    have hB_cont : ContinuousAt B 1 := by dsimp [B]; fun_prop (disch := norm_num)
    exact (continuousAt_const.div (hA_cont.pow 2) (by change A 1 ^ 2 ≠ 0; rw [hA1]; positivity)).add
      (continuousAt_const.div (hB_cont.pow 2) (by change B 1 ^ 2 ≠ 0; rw [hB1]; positivity))
  have hev : ∀ᶠ r in 𝓝 1, φ r < 1 :=
    (tendsto_order.mp hφ_cont.tendsto).2 1 (by simpa [φ, hA1, hB1] using hζ)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let r₀ := max ((q + 1) / 2) (1 - δ / 2)
  have hr₀_gt : q < r₀ := (show q < (q + 1) / 2 by linarith).trans_le (le_max_left _ _)
  have hr₀_lt : r₀ < 1 := max_lt (by linarith) (by linarith)
  have hr₀_dist : dist r₀ 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith [le_max_right ((q + 1) / 2) (1 - δ / 2)]
  have hρ_gt1 : 1 < r₀ / q := (one_lt_div hq_pos).mpr hr₀_gt
  refine ⟨r₀, ⟨hr₀_gt, hr₀_lt⟩, (Complex.mem_bernsteinEllipse_iff hρ_gt1).mpr ?_⟩
  have hr₀_ne : r₀ ≠ 0 := (hq_pos.trans hr₀_gt).ne'
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hsmaj : Complex.bernsteinSemiMajor (r₀ / q) = A r₀ / c := by
    rw [Complex.bernsteinSemiMajor_def, inv_div]; dsimp only [A]; rw [← hcq_inv, ← hcq]; field_simp
  have hsmin : Complex.bernsteinSemiMinor (r₀ / q) = B r₀ / c := by
    rw [Complex.bernsteinSemiMinor_def, inv_div]; dsimp only [B]; rw [← hcq_inv, ← hcq]; field_simp
  have hre : (ζ / (c : ℂ)).re = ζ.re / c := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
  have him : (ζ / (c : ℂ)).im = ζ.im / c := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, div_eq_mul_inv]
  rw [hre, him, hsmaj, hsmin, div_div_div_cancel_right₀ hc_ne, div_div_div_cancel_right₀ hc_ne,
    div_pow, div_pow]
  exact hδ hr₀_dist

/-- Genuine planar harmonicity of `ellipseHarmonicSeries a b h` across the entire open ellipse
$\{w^2 / a^2 + z^2 / b^2 < 1\}$ (including the interfocal segment) for $0 < b < a$ and
interval-integrable boundary data $h$. -/
theorem harmonicOnNhd_ellipseHarmonicSeries {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 (2 * Real.pi)) :
    InnerProductSpace.HarmonicOnNhd (ellipseHarmonicSeries a b h)
      {p : EuclideanSpace ℝ (Fin 2) | (p 0) ^ 2 / a ^ 2 + (p 1) ^ 2 / b ^ 2 < 1} := by
  intro p₀ hp₀
  set q := annulusRadiusQ a b; set c := Real.sqrt (a ^ 2 - b ^ 2)
  have hq_pos : 0 < q := annulusRadiusQ_pos hb hba
  have hq_lt1 : q < 1 := annulusRadiusQ_lt_one hb hba
  obtain ⟨r₀, hr₀, hζ₀⟩ := exists_subellipse_mem hb hba (ζ := euclideanFin2ToComplex p₀) hp₀
  have hρ_gt1 : 1 < r₀ / q := (one_lt_div hq_pos).mpr hr₀.1
  let U : Set ℂ := (fun ζ : ℂ ↦ ζ / (c : ℂ)) ⁻¹' Complex.bernsteinEllipse (r₀ / q)
  have hU_open : IsOpen U :=
    (Complex.isOpen_bernsteinEllipse hρ_gt1).preimage (continuous_id.div_const (c : ℂ))
  set C₀ := (2 / (Real.pi * (1 - q ^ 2))) * ∫ τ in (0 : ℝ)..(2 * Real.pi), |h τ|
  let u_maj : ℕ → ℝ := fun n ↦ (2 * C₀) * r₀ ^ (n + 1)
  have hu_sum : Summable u_maj :=
    ((summable_geometric_of_lt_one (hq_pos.trans hr₀.1).le hr₀.2).mul_left (2 * C₀ * r₀)).congr
      fun _ ↦ by ring
  have hterm_diff : ∀ n : ℕ, DifferentiableOn ℂ (complexChebyshevTerm a b h n) U := fun n ↦
    ((differentiable_const _).mul ((differentiable_const _).mul
      ((Polynomial.Chebyshev.T ℂ ((n + 1 : ℕ) : ℤ)).differentiable.comp
        (differentiable_id.div_const _)))).differentiableOn
  have hterm_le : ∀ (n : ℕ) (ζ : ℂ), ζ ∈ U → ‖complexChebyshevTerm a b h n ζ‖ ≤ u_maj n := by
    intro n ζ hζU
    have h1 := norm_ghizzettiFourier_pair_le hq_pos.le hq_lt1 hh n
    have h2 := norm_chebyshev_scaled_le_on_bernstein hb hba hr₀ hζU (n + 1)
    dsimp only [complexChebyshevTerm, u_maj]; rw [norm_mul]
    exact (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)).trans_eq (by ring)
  have htsum_diff : DifferentiableOn ℂ (fun ζ ↦ ∑' n : ℕ, complexChebyshevTerm a b h n ζ) U :=
    Complex.differentiableOn_tsum_of_summable_norm hu_sum hterm_diff hU_open hterm_le
  let Φ : ℂ → ℂ := fun ζ ↦
    (((1 / (2 * Real.pi)) * ∫ τ in (0 : ℝ)..(2 * Real.pi), h τ : ℝ) : ℂ) +
      ∑' n : ℕ, complexChebyshevTerm a b h n ζ
  have hΦ_anal : AnalyticAt ℂ Φ (euclideanFin2ToComplex p₀) :=
    (((differentiableOn_const _).add htsum_diff).analyticOnNhd hU_open) _ hζ₀
  have hpull : InnerProductSpace.HarmonicAt
      ((fun ζ : ℂ ↦ (Φ ζ).re) ∘ euclideanFin2ToComplex) p₀ :=
    (TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff euclideanFin2ToComplex).mpr
      hΦ_anal.harmonicAt_re
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mp hpull
  filter_upwards [(hU_open.preimage euclideanFin2ToComplex.continuous).mem_nhds hζ₀] with p hpU
  have hsum_p : Summable (fun n : ℕ ↦ complexChebyshevTerm a b h n (euclideanFin2ToComplex p)) :=
    Summable.of_norm_bounded hu_sum fun n ↦ hterm_le n _ hpU
  dsimp only [Function.comp_apply, Φ]
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_tsum hsum_p, ellipseHarmonicSeries_def]
  dsimp only; congr 1
  exact tsum_congr fun n ↦ complexChebyshevTerm_re a b h n p

/-- Interior harmonicity of `ellipseDirichletSolution a b H` on the open ellipse
$\{w^2 / a^2 + z^2 / b^2 < 1\}$ for $0 < b < a$ and $H$ continuous on the boundary
$\{w^2 / a^2 + z^2 / b^2 = 1\}$. -/
theorem harmonicOnNhd_ellipseDirichletSolution {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {H : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : ContinuousOn H {p | (p 0) ^ 2 / a ^ 2 + (p 1) ^ 2 / b ^ 2 = 1}) :
    InnerProductSpace.HarmonicOnNhd (ellipseDirichletSolution a b H)
      {p : EuclideanSpace ℝ (Fin 2) | (p 0) ^ 2 / a ^ 2 + (p 1) ^ 2 / b ^ 2 < 1} := by
  have ha : 0 < a := hb.trans hba
  have hh_int : IntervalIntegrable (ellipseAngularTrace a b H) volume 0 (2 * Real.pi) :=
    (continuous_ellipseAngularTrace ha.ne' hb.ne' hH).intervalIntegrable 0 (2 * Real.pi)
  have hser := harmonicOnNhd_ellipseHarmonicSeries hb hba hh_int
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) |
      (p 0) ^ 2 / a ^ 2 + (p 1) ^ 2 / b ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  intro p hp
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mp (hser p hp)
  filter_upwards [hopen.mem_nhds hp] with y hy
  exact (ellipseDirichletSolution_of_mem_ellipse H hy).symm

/-- Continuity of `ellipseDirichletSolution a b H` on the closed ellipse
$\{w^2 / a^2 + z^2 / b^2 \le 1\}$ for $0 < b < a$ and $H$ continuous on
$\{w^2 / a^2 + z^2 / b^2 = 1\}$. -/
theorem continuousOn_ellipseDirichletSolution {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {H : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : ContinuousOn H {p | (p 0) ^ 2 / a ^ 2 + (p 1) ^ 2 / b ^ 2 = 1}) :
    ContinuousOn (ellipseDirichletSolution a b H)
      {p : EuclideanSpace ℝ (Fin 2) | (p 0) ^ 2 / a ^ 2 + (p 1) ^ 2 / b ^ 2 ≤ 1} := by
  have ha : 0 < a := hb.trans hba
  set q := annulusRadiusQ a b
  have hq_pos : 0 < q := annulusRadiusQ_pos hb hba
  let K : Set (ℝ × ℝ) := Set.Icc q 1 ×ˢ Set.Icc 0 (2 * Real.pi)
  let Ebar : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | (p 0) ^ 2 / a ^ 2 + (p 1) ^ 2 / b ^ 2 ≤ 1}
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hmap_mem : ∀ x : K, ghizzettiVec a b x.1.1 x.1.2 ∈ Ebar := by
    rintro ⟨⟨r, θ⟩, hr, _⟩
    rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
    · exact (ghizzettiVec_one_mem_boundary ha.ne' hb.ne' θ).le
    · exact (ghizzettiVec_mem_open_ellipse_of_mem_Ico hb hba ⟨hr.1, hr_lt⟩ θ).le
  let Φ : K → Ebar := fun x ↦ ⟨ghizzettiVec a b x.1.1 x.1.2, hmap_mem x⟩
  have hΦ_cont : Continuous Φ := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
    have hr_ne : ∀ x : K, x.1.1 ≠ 0 := fun x ↦ (hq_pos.trans_le x.2.1.1).ne'
    have hr_cont : Continuous (fun x : K ↦ x.1.1) := continuous_fst.comp continuous_subtype_val
    have hθ_cont : Continuous (fun x : K ↦ x.1.2) := continuous_snd.comp continuous_subtype_val
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, ghizzettiW_def, one_div]
      exact (((continuous_const.mul hr_cont).add
        (continuous_const.mul (hr_cont.inv₀ hr_ne))).mul (Real.continuous_cos.comp hθ_cont))
    · simp only [Fin.mk_one, Matrix.cons_val_one, ghizzettiZ_def, one_div]
      exact (((continuous_const.mul hr_cont).sub
        (continuous_const.mul (hr_cont.inv₀ hr_ne))).mul (Real.continuous_sin.comp hθ_cont))
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨p, hp⟩
    obtain ⟨r, hr, θ, hθ, hp_eq, _, _⟩ := ghizzettiVec_surj_closedEllipse hb hba hp
    exact ⟨⟨(r, θ), hr, hθ⟩, Subtype.ext hp_eq⟩
  have hΦ_quot : Topology.IsQuotientMap Φ :=
    hΦ_cont.isClosedMap.isQuotientMap hΦ_cont hΦ_surj
  have hh_cont : Continuous (ellipseAngularTrace a b H) :=
    continuous_ellipseAngularTrace ha.ne' hb.ne' hH
  have hExt_cont : ContinuousOn
      (fun x : ℝ × ℝ ↦ ghizzettiPoissonExt a b (ellipseAngularTrace a b H) x.1 x.2)
      (Set.Icc q 1 ×ˢ Set.univ) :=
    continuousOn_ghizzettiPoissonExt hb hba hh_cont (ellipseAngularTrace_periodic a b H)
  have hcomp_cont : Continuous ((Ebar.domRestrict (ellipseDirichletSolution a b H)) ∘ Φ) := by
    have heq : (Ebar.domRestrict (ellipseDirichletSolution a b H)) ∘ Φ =
        fun x : K ↦ ghizzettiPoissonExt a b (ellipseAngularTrace a b H) x.1.1 x.1.2 := by
      ext x
      exact ellipseDirichletSolution_ghizzettiVec hb hba x.2.1
        (hh_cont.intervalIntegrable 0 (2 * Real.pi)) x.1.2
    rw [heq]
    exact hExt_cont.comp_continuous continuous_subtype_val fun x ↦ ⟨x.2.1, trivial⟩
  exact continuousOn_iff_continuous_domRestrict.mpr (hΦ_quot.continuous_iff.mpr hcomp_cont)

/-- Existence and uniqueness of the classical Dirichlet problem on `canonicalEllipse R ρ`
($R > 0$, $\rho \in (-1, 1) \setminus \{0\}$) for continuous boundary data $H$ on
`canonicalEllipseBoundary R ρ`. -/
theorem ellipseDirichletSolution_solves_canonicalEllipse {R ρ : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0) {H : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : ContinuousOn H (canonicalEllipseBoundary R ρ)) :
    let u := ellipseDirichletSolution (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ) H
    InnerProductSpace.HarmonicOnNhd u (canonicalEllipse R ρ) ∧
      ContinuousOn u (closure (canonicalEllipse R ρ)) ∧
      (∀ p ∈ canonicalEllipseBoundary R ρ, u p = H p) ∧
      ∀ v : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContinuousOn v (closure (canonicalEllipse R ρ)) →
        InnerProductSpace.HarmonicOnNhd v (canonicalEllipse R ρ) →
        (∀ p ∈ canonicalEllipseBoundary R ρ, v p = H p) →
        Set.EqOn v u (closure (canonicalEllipse R ρ)) := by
  dsimp only; set a := ellipseSemiMajor R ρ; set b := ellipseSemiMinor R ρ
  have hb : 0 < b := ellipseSemiMinor_pos hR
  have hba : b < a := ellipseSemiMinor_lt_ellipseSemiMajor hR hρ hρ0
  have hharm : InnerProductSpace.HarmonicOnNhd (ellipseDirichletSolution a b H)
      (canonicalEllipse R ρ) := harmonicOnNhd_ellipseDirichletSolution hb hba hH
  have hcont : ContinuousOn (ellipseDirichletSolution a b H) (closure (canonicalEllipse R ρ)) := by
    rw [closure_canonicalEllipse_eq hR hρ]
    exact continuousOn_ellipseDirichletSolution hb hba hH
  have hbdry : ∀ p ∈ canonicalEllipseBoundary R ρ, ellipseDirichletSolution a b H p = H p :=
    fun p hp ↦ ellipseDirichletSolution_of_mem_boundary H (mem_canonicalEllipseBoundary_iff.mp hp)
  refine ⟨hharm, hcont, hbdry, fun v hvc hvh hvb ↦ ?_⟩
  let e := choleskyLinearEquiv hρ hρ0
  have he_pre_ball : e.symm ⁻¹' Metric.ball 0 R = canonicalEllipse R ρ := by
    ext q; rw [Set.mem_preimage, ← choleskyLinearMap_mem_canonicalEllipse_iff hR hρ hρ0]
    have : choleskyLinearMap ρ (e.symm q) = q := e.apply_symm_apply q; rw [this]
  have he_pre_sphere : e.symm ⁻¹' Metric.sphere 0 R = canonicalEllipseBoundary R ρ := by
    ext q; rw [Set.mem_preimage, ← choleskyLinearMap_mem_canonicalEllipseBoundary_iff hR hρ hρ0]
    have : choleskyLinearMap ρ (e.symm q) = q := e.apply_symm_apply q; rw [this]
  have he_pre_cball : e.symm ⁻¹' Metric.closedBall 0 R = closure (canonicalEllipse R ρ) := by
    have hcl := Homeomorph.preimage_closure e.symm.toHomeomorph
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)
    change e.symm ⁻¹' closure (Metric.ball 0 R) = closure (e.symm ⁻¹' Metric.ball 0 R) at hcl
    rw [← closure_ball (0 : EuclideanSpace ℝ (Fin 2)) hR.ne', hcl, he_pre_ball]
  have hint : interior (closure (canonicalEllipse R ρ)) = canonicalEllipse R ρ := by
    have hi := Homeomorph.preimage_interior e.symm.toHomeomorph
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
    change e.symm ⁻¹' interior (Metric.closedBall 0 R) =
      interior (e.symm ⁻¹' Metric.closedBall 0 R) at hi
    rw [← he_pre_cball, ← hi, interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) hR.ne',
      he_pre_ball]
  have hfr : frontier (closure (canonicalEllipse R ρ)) = canonicalEllipseBoundary R ρ := by
    have hf := Homeomorph.preimage_frontier e.symm.toHomeomorph
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
    change e.symm ⁻¹' frontier (Metric.closedBall 0 R) =
      frontier (e.symm ⁻¹' Metric.closedBall 0 R) at hf
    rw [← he_pre_cball, ← hf, frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) hR.ne',
      he_pre_sphere]
  exact TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier
    (isBounded_canonicalEllipse hR hρ).isCompact_closure hvc hcont
    (hint.symm ▸ hvh) (hint.symm ▸ hharm)
    (fun p hp ↦ by rw [hfr] at hp; rw [hvb p hp, hbdry p hp])

/-! ### Correlated Disk Dirichlet Problem Solution -/

/-- Classical solution $u(x, y)$ of the $\rho$-correlated Dirichlet problem
$\partial_x^2 u + 2\rho\partial_{xy} u + \partial_y^2 u = 0$ on $C_R = \mathrm{ball}(0, R)$ with
boundary data $g$ on $\partial C_R = \mathrm{sphere}(0, R)$, defined by pulling back
`ellipseDirichletSolution` along `choleskyLinearMap ρ`. -/
noncomputable def diskCorrelatedSolution (R ρ : ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ellipseDirichletSolution (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ)
    (fun p ↦ g (choleskyInvLinearMap ρ p)) (choleskyLinearMap ρ x)

/-- Definitional unfolding of `diskCorrelatedSolution`. -/
theorem diskCorrelatedSolution_def (R ρ : ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    diskCorrelatedSolution R ρ g x =
      ellipseDirichletSolution (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ)
        (fun p ↦ g (choleskyInvLinearMap ρ p)) (choleskyLinearMap ρ x) := rfl

/-- Integral representation of `diskCorrelatedSolution R ρ g x` against `ghizzettiKernel` when
`choleskyLinearMap ρ x = ghizzettiVec a b r θ` with $r \in [q, 1)$. -/
theorem diskCorrelatedSolution_eq_integral_ghizzettiKernel {R ρ r θ : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0)
    (hr : r ∈ Set.Ico (annulusRadiusQ (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ)) 1)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContinuousOn g (Metric.sphere 0 R))
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : choleskyLinearMap ρ x =
      ghizzettiVec (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ) r θ) :
    diskCorrelatedSolution R ρ g x =
      ∫ τ in (0 : ℝ)..(2 * Real.pi),
        g (diskBoundaryCurve R ρ τ) *
          ghizzettiKernel
            (annulusRadiusQ (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ)) r θ τ := by
  have hb : 0 < ellipseSemiMinor R ρ := ellipseSemiMinor_pos hR
  have hba : ellipseSemiMinor R ρ < ellipseSemiMajor R ρ :=
    ellipseSemiMinor_lt_ellipseSemiMajor hR hρ hρ0
  have htrace_int : IntervalIntegrable
      (ellipseAngularTrace (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ)
        (fun p ↦ g (choleskyInvLinearMap ρ p))) volume 0 (2 * Real.pi) := by
    rw [← diskAngularTrace_eq_ellipseAngularTrace]
    exact (continuous_diskAngularTrace hR hρ hρ0 hg).intervalIntegrable 0 (2 * Real.pi)
  rw [diskCorrelatedSolution_def, hx,
    ellipseDirichletSolution_ghizzettiVec hb hba ⟨hr.1, hr.2.le⟩ htrace_int θ,
    ghizzettiPoissonExt_def, ite_eq_right hr.2.ne, ghizzettiPoissonIntegral_def,
    ← diskAngularTrace_eq_ellipseAngularTrace]
  rfl

/-- Complete existence, regularity, boundary attainment, and uniqueness for the correlated
Dirichlet problem on the disk $C_R$ ($R > 0$, $\rho \in (-1, 1) \setminus \{0\}$, $g$ continuous on
`Metric.sphere 0 R`):
(1) `ContDiffOn ℝ 2 (diskCorrelatedSolution R ρ g) (Metric.ball 0 R)`,
(2) `correlatedLaplacian ρ (diskCorrelatedSolution R ρ g) x = 0` on `Metric.ball 0 R`,
(3) `ContinuousOn (diskCorrelatedSolution R ρ g) (Metric.closedBall 0 R)`,
(4) `diskCorrelatedSolution R ρ g x = g x` on `Metric.sphere 0 R`, and
(5) uniqueness among all $C(\overline{B}_R) \cap C^2(B_R)$ solutions. -/
theorem diskCorrelatedSolution_solves_dirichlet {R ρ : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρ0 : ρ ≠ 0) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContinuousOn g (Metric.sphere 0 R)) :
    ContDiffOn ℝ 2 (diskCorrelatedSolution R ρ g) (Metric.ball 0 R) ∧
      (∀ x ∈ Metric.ball 0 R, correlatedLaplacian ρ (diskCorrelatedSolution R ρ g) x = 0) ∧
      ContinuousOn (diskCorrelatedSolution R ρ g) (Metric.closedBall 0 R) ∧
      (∀ x ∈ Metric.sphere 0 R, diskCorrelatedSolution R ρ g x = g x) ∧
      ∀ u : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContinuousOn u (Metric.closedBall 0 R) →
        ContDiffOn ℝ 2 u (Metric.ball 0 R) →
        (∀ x ∈ Metric.ball 0 R, correlatedLaplacian ρ u x = 0) →
        (∀ x ∈ Metric.sphere 0 R, u x = g x) →
        Set.EqOn u (diskCorrelatedSolution R ρ g) (Metric.closedBall 0 R) := by
  let H : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ g (choleskyInvLinearMap ρ p)
  have hH_cont : ContinuousOn H (canonicalEllipseBoundary R ρ) :=
    hg.comp (choleskyInvLinearMap ρ).continuous.continuousOn fun p hp ↦ by
      rw [← choleskyLinearMap_mem_canonicalEllipseBoundary_iff hR hρ hρ0,
        choleskyLinearMap_choleskyInvLinearMap hρ hρ0]
      exact hp
  obtain ⟨hharm, hv_cont, hv_bdry, _⟩ :=
    ellipseDirichletSolution_solves_canonicalEllipse hR hρ hρ0 hH_cont
  set v := ellipseDirichletSolution (ellipseSemiMajor R ρ) (ellipseSemiMinor R ρ) H
  have hcd : ContDiffOn ℝ 2 (diskCorrelatedSolution R ρ g) (Metric.ball 0 R) :=
    hharm.contDiffOn.comp (choleskyLinearMap ρ).contDiff.contDiffOn fun x hx ↦
      (choleskyLinearMap_mem_canonicalEllipse_iff hR hρ hρ0 x).mpr hx
  have hlap : ∀ x ∈ Metric.ball 0 R,
      correlatedLaplacian ρ (diskCorrelatedSolution R ρ g) x = 0 := by
    intro x hx
    have hxE : choleskyLinearMap ρ x ∈ canonicalEllipse R ρ :=
      (choleskyLinearMap_mem_canonicalEllipse_iff hR hρ hρ0 x).mpr hx
    have hpull := correlatedLaplacian_eq_laplacian_comp_choleskyLinearMap hρ hρ0 (hharm _ hxE).1
    change correlatedLaplacian ρ (fun y ↦ v (choleskyLinearMap ρ y)) x = 0
    rw [hpull]
    simpa using (hharm _ hxE).2.self_of_nhds
  have hc_cball : ContinuousOn (diskCorrelatedSolution R ρ g) (Metric.closedBall 0 R) := by
    refine hv_cont.comp (choleskyLinearMap ρ).continuous.continuousOn fun x hx ↦ ?_
    rw [closure_canonicalEllipse_eq hR hρ, Set.mem_ofPred_eq,
      choleskyLinearMap_ellipse_quad_eq hR.ne' hρ hρ0, div_le_one (sq_pos_of_pos hR)]
    rw [mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) hR.le,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hx
    simpa [Real.norm_eq_abs, sq_abs] using hx
  have hsp : ∀ x ∈ Metric.sphere 0 R, diskCorrelatedSolution R ρ g x = g x := by
    intro x hx
    have hxB : choleskyLinearMap ρ x ∈ canonicalEllipseBoundary R ρ :=
      (choleskyLinearMap_mem_canonicalEllipseBoundary_iff hR hρ hρ0 x).mpr hx
    rw [diskCorrelatedSolution_def]
    change v (choleskyLinearMap ρ x) = g x
    rw [hv_bdry _ hxB]
    exact congrArg g (choleskyInvLinearMap_choleskyLinearMap hρ hρ0 x)
  exact ⟨hcd, hlap, hc_cball, hsp, fun u huc hus huL hub ↦
    eqOn_of_correlatedLaplacian_eq_zero hR hρ hρ0 huc hc_cball hus hcd huL hlap
      fun x hx ↦ by rw [hub x hx, hsp x hx]⟩

end Papers.arxiv_2109_00144
