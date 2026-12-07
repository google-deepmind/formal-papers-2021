module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Yampolsky, N. L. Harshman, Vanja
   Dunjko, Zaijong Hwang, Maxim Olshanii, "Quantum Chirikov criterion: Two particles in a box as
   a toy model for a quantum gas", arXiv:2104.12193 (v4), https://arxiv.org/abs/2104.12193, DOI:
   https://doi.org/10.21468/SciPostPhys.12.1.035. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Two-Particle Hard-Core Box Model and Resonant Canonical Transformation

This module formalizes the physical set-up and resonant canonical transformation of Yampolsky,
Harshman, Dunjko, Hwang, and Olshanii (`arXiv:2104.12193v4`), Sections 2–3 and Appendix A.1.

## Main declarations

- `TwoParticleSystem`: physical parameters $(M_1, M_2, L, \hbar)$ for two one-dimensional
  hard-core particles of unequal masses $0 < M_1 < M_2$ in a box of length $L > 0$.
- `TwoParticleSystem.reducedMass`, `TwoParticleSystem.massDefect`,
  `TwoParticleSystem.energyScale`: derived effective mass $M_0$, relative mass defect
  $\epsilon = (M_2 - M_1)/(M_1 + M_2) \in (0, 1)$, and quantum energy unit
  $T_0 = \hbar^2 \pi^2 / (2 M_0 L^2)$.
- `TwoParticleSystem.classicalHamiltonian_eq`: exact decomposition
  $\frac{p_1^2}{2M_1} + \frac{p_2^2}{2M_2} = H_0(p_1, p_2) + \epsilon V(p_1, p_2)$.
- `TwoParticleSystem.billiardRescale`, `TwoParticleSystem.billiardTriangle_angles`:
  mass-rescaling map to an isotropic right-triangular billiard with angles $\pi/2$,
  $\alpha/2 = \arctan\sqrt{M_2/M_1}$, and $\pi/2 - \alpha/2$.
- `TwoParticleSystem.singleMode`, `TwoParticleSystem.unperturbedEigenstate`: single-particle
  Dirichlet modes $\phi_n(x)$ and antisymmetric two-particle eigenstates $\Psi^{(0)}_{n_1, n_2}$.
- `TwoParticleSystem.unperturbedEigenstate_orthonormal`: exact $L^2(\Delta_L)$-orthonormality on
  the configuration simplex $0 \le x_1 \le x_2 \le L$.
- `TwoParticleSystem.unperturbedEigenstate_schrodinger_pde` and
  `TwoParticleSystem.perturbationOperator_iteratedDeriv_eq`: genuine `iteratedDeriv 2`
  differential eigenvalue and perturbation operator identities.
- `resonantAngle`, `resonantAction`, `resonantTransform_symplectic`,
  `resonantLinearTerm_eq_zero`, `resonantHamiltonian_quadratic_exact`: Section 2 linear
  canonical transformation, symplectic invariance, vanishing linear drift, and exact quadratic
  resonant Hamiltonian.

## Source correspondence

- Section 2 (`\eqref{resonance}`, `\eqref{calHclassical}`): `resonantAngle`, `resonantAction`,
  `resonantTransform_symplectic`, `resonantLinearTerm_eq_zero`,
  `resonantHamiltonian_quadratic_exact`.
- Section 3 (`\eqref{eq:model}`–`\eqref{V}`): `TwoParticleSystem`, `billiardRescale`,
  `billiardTriangle_angles`, `unperturbedEigenstate`, `unperturbedEigenstate_orthonormal`,
  `unperturbedEigenstate_schrodinger_pde`, `perturbationOperator_iteratedDeriv_eq`.
- Appendix A.1 (`\eqref{Hs}`–`\eqref{Vs}`): `classicalHamiltonian_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_12193

open Real MeasureTheory intervalIntegral

/-- Physical parameters for two one-dimensional hard-core particles of masses $0 < M_1 < M_2$
confined to a hard-wall box $[0, L]$ with reduced Planck constant $\hbar > 0$. -/
@[ext]
structure TwoParticleSystem where
  /-- Mass of the lighter first particle. -/
  mass1 : ℝ
  /-- Mass of the heavier second particle. -/
  mass2 : ℝ
  /-- Length of the one-dimensional box. -/
  boxLength : ℝ
  /-- Reduced Planck constant. -/
  hbar : ℝ
  /-- Positivity of the first particle mass. -/
  mass1_pos : 0 < mass1
  /-- Strict mass ordering $M_1 < M_2$. -/
  mass1_lt_mass2 : mass1 < mass2
  /-- Positivity of the box length $L > 0$. -/
  boxLength_pos : 0 < boxLength
  /-- Positivity of $\hbar > 0$. -/
  hbar_pos : 0 < hbar

namespace TwoParticleSystem

variable (sys : TwoParticleSystem)

/-- Positivity of the second particle mass $M_2 > 0$. -/
lemma mass2_pos : 0 < sys.mass2 :=
  sys.mass1_pos.trans sys.mass1_lt_mass2

/-- Effective reference mass $M_0$ defined by $\frac{1}{M_0} = \frac{1}{2M_1} + \frac{1}{2M_2}$,
i.e. $M_0 = \frac{2 M_1 M_2}{M_1 + M_2}$. -/
noncomputable def reducedMass : ℝ :=
  2 * sys.mass1 * sys.mass2 / (sys.mass1 + sys.mass2)

/-- Definitional formula for `TwoParticleSystem.reducedMass`. -/
lemma reducedMass_def :
    sys.reducedMass = 2 * sys.mass1 * sys.mass2 / (sys.mass1 + sys.mass2) := by rfl

/-- Positivity of the effective mass $M_0 > 0$. -/
lemma reducedMass_pos : 0 < sys.reducedMass := by
  rw [reducedMass_def]
  have h1 := sys.mass1_pos
  have h2 := sys.mass2_pos
  positivity

/-- Reciprocal relation $\frac{1}{M_0} = \frac{1}{2M_1} + \frac{1}{2M_2}$. -/
lemma inv_reducedMass_eq :
    1 / sys.reducedMass = 1 / (2 * sys.mass1) + 1 / (2 * sys.mass2) := by
  rw [reducedMass_def]
  have h1 : sys.mass1 ≠ 0 := sys.mass1_pos.ne'
  have h2 : sys.mass2 ≠ 0 := sys.mass2_pos.ne'
  have h12 : sys.mass1 + sys.mass2 ≠ 0 := (add_pos sys.mass1_pos sys.mass2_pos).ne'
  field_simp
  ring

/-- Inverse effective mass parameter $\eta^{(0)} = \frac{1}{2M_0}$. -/
noncomputable def etaZero : ℝ :=
  1 / (2 * sys.reducedMass)

/-- Definitional formula for `TwoParticleSystem.etaZero`. -/
lemma etaZero_def : sys.etaZero = 1 / (2 * sys.reducedMass) := by rfl

/-- Positivity of $\eta^{(0)} > 0$. -/
lemma etaZero_pos : 0 < sys.etaZero := by
  rw [etaZero_def]
  exact div_pos one_pos (mul_pos two_pos sys.reducedMass_pos)

/-- Dimensionless relative mass defect $\epsilon = \frac{M_2 - M_1}{M_1 + M_2}$. -/
noncomputable def massDefect : ℝ :=
  (sys.mass2 - sys.mass1) / (sys.mass1 + sys.mass2)

/-- Definitional formula for `TwoParticleSystem.massDefect`. -/
lemma massDefect_def :
    sys.massDefect = (sys.mass2 - sys.mass1) / (sys.mass1 + sys.mass2) := by rfl

/-- Strict bounds $0 < \epsilon < 1$ on the dimensionless mass defect for $0 < M_1 < M_2$. -/
lemma massDefect_mem_Ioo : 0 < sys.massDefect ∧ sys.massDefect < 1 := by
  rw [massDefect_def]
  have h1 := sys.mass1_pos
  have h2 := sys.mass2_pos
  have hlt := sys.mass1_lt_mass2
  constructor
  · exact div_pos (sub_pos.mpr hlt) (add_pos h1 h2)
  · rw [div_lt_one (add_pos h1 h2)]
    linarith

/-- Quantum energy scale $T_0 = \frac{\hbar^2 \pi^2}{2 M_0 L^2}$. -/
noncomputable def energyScale : ℝ :=
  sys.hbar ^ 2 * π ^ 2 / (2 * sys.reducedMass * sys.boxLength ^ 2)

/-- Definitional formula for `TwoParticleSystem.energyScale`. -/
lemma energyScale_def :
    sys.energyScale = sys.hbar ^ 2 * π ^ 2 / (2 * sys.reducedMass * sys.boxLength ^ 2) := by
  rfl

/-- Positivity of the quantum energy scale $T_0 > 0$. -/
lemma energyScale_pos : 0 < sys.energyScale := by
  rw [energyScale_def]
  have hh := sys.hbar_pos
  have hm := sys.reducedMass_pos
  have hl := sys.boxLength_pos
  positivity

/-- Classical unperturbed kinetic Hamiltonian $H_0(p_1, p_2) = \eta^{(0)} (p_1^2 + p_2^2)$. -/
noncomputable def classicalH0 (p₁ p₂ : ℝ) : ℝ :=
  sys.etaZero * (p₁ ^ 2 + p₂ ^ 2)

/-- Definitional formula for `TwoParticleSystem.classicalH0`. -/
lemma classicalH0_def (p₁ p₂ : ℝ) :
    sys.classicalH0 p₁ p₂ = sys.etaZero * (p₁ ^ 2 + p₂ ^ 2) := by rfl

/-- Classical perturbation Hamiltonian $V(p_1, p_2) = -\eta^{(0)} (p_2^2 - p_1^2)$. -/
noncomputable def classicalV (p₁ p₂ : ℝ) : ℝ :=
  -sys.etaZero * (p₂ ^ 2 - p₁ ^ 2)

/-- Definitional formula for `TwoParticleSystem.classicalV`. -/
lemma classicalV_def (p₁ p₂ : ℝ) :
    sys.classicalV p₁ p₂ = -sys.etaZero * (p₂ ^ 2 - p₁ ^ 2) := by rfl

/-- Exact classical Hamiltonian decomposition:
$\frac{p_1^2}{2M_1} + \frac{p_2^2}{2M_2} = H_0(p_1, p_2) + \epsilon V(p_1, p_2)$. -/
theorem classicalHamiltonian_eq (p₁ p₂ : ℝ) :
    p₁ ^ 2 / (2 * sys.mass1) + p₂ ^ 2 / (2 * sys.mass2) =
      sys.classicalH0 p₁ p₂ + sys.massDefect * sys.classicalV p₁ p₂ := by
  rw [classicalH0_def, classicalV_def, etaZero_def, reducedMass_def, massDefect_def]
  have h1 : sys.mass1 ≠ 0 := sys.mass1_pos.ne'
  have h2 : sys.mass2 ≠ 0 := sys.mass2_pos.ne'
  have h12 : sys.mass1 + sys.mass2 ≠ 0 := (add_pos sys.mass1_pos sys.mass2_pos).ne'
  field_simp
  ring

/-- Mass-rescaled billiard coordinate map $(x_1, x_2) \mapsto (\sqrt{M_1/M}\,x_1,
\sqrt{M_2/M}\,x_2)$ reducing the unequal-mass hard-core box to an isotropic scalar-mass
right-triangular billiard. -/
noncomputable def billiardRescale (M_ref x₁ x₂ : ℝ) : ℝ × ℝ :=
  (Real.sqrt (sys.mass1 / M_ref) * x₁, Real.sqrt (sys.mass2 / M_ref) * x₂)

/-- Definitional formula for `TwoParticleSystem.billiardRescale`. -/
lemma billiardRescale_def (M_ref x₁ x₂ : ℝ) :
    sys.billiardRescale M_ref x₁ x₂ =
      (Real.sqrt (sys.mass1 / M_ref) * x₁, Real.sqrt (sys.mass2 / M_ref) * x₂) := by rfl

/-- Kinetic energy invariance under the canonical billiard rescaling: with conjugate momenta
$q_i = \sqrt{M / M_i}\, p_i$, the kinetic energy becomes isotropic $\frac{q_1^2 + q_2^2}{2M}$. -/
theorem billiardKinetic_eq {M_ref : ℝ} (hM : 0 < M_ref) (p₁ p₂ : ℝ) :
    let q₁ := Real.sqrt (M_ref / sys.mass1) * p₁
    let q₂ := Real.sqrt (M_ref / sys.mass2) * p₂
    p₁ ^ 2 / (2 * sys.mass1) + p₂ ^ 2 / (2 * sys.mass2) =
      (q₁ ^ 2 + q₂ ^ 2) / (2 * M_ref) := by
  have h1 := sys.mass1_pos
  have h2 := sys.mass2_pos
  have hsq1 : Real.sqrt (M_ref / sys.mass1) ^ 2 = M_ref / sys.mass1 :=
    Real.sq_sqrt (div_pos hM h1).le
  have hsq2 : Real.sqrt (M_ref / sys.mass2) ^ 2 = M_ref / sys.mass2 :=
    Real.sq_sqrt (div_pos hM h2).le
  dsimp only
  rw [mul_pow, mul_pow, hsq1, hsq2]
  field_simp

/-- Right-triangular billiard geometry: for $0 \le x_1 \le x_2 \le L$, the rescaled coordinates
$(y_1, y_2)$ lie in the right triangle $0 \le y_1 \le \sqrt{M_1/M_2}\, y_2$ and
$y_2 \le \sqrt{M_2/M}\, L$, whose acute angles are $\alpha / 2 = \arctan\sqrt{M_2/M_1}$ and
$\pi / 2 - \alpha / 2 = \arctan\sqrt{M_1/M_2}$. -/
theorem billiardTriangle_angles {M_ref : ℝ} (hM : 0 < M_ref)
    {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ ≤ sys.boxLength) :
    let y := sys.billiardRescale M_ref x₁ x₂
    let halfAlpha := Real.arctan (Real.sqrt (sys.mass2 / sys.mass1))
    0 ≤ y.1 ∧ y.1 ≤ Real.sqrt (sys.mass1 / sys.mass2) * y.2 ∧
      y.2 ≤ Real.sqrt (sys.mass2 / M_ref) * sys.boxLength ∧
      halfAlpha ∈ Set.Ioo (π / 4) (π / 2) ∧
      Real.arctan (Real.sqrt (sys.mass1 / sys.mass2)) = π / 2 - halfAlpha := by
  rw [billiardRescale_def]
  have h1 := sys.mass1_pos
  have h2 := sys.mass2_pos
  have hlt := sys.mass1_lt_mass2
  dsimp only
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hx₁, ?_, ?_, ?_, ?_⟩
  · have hmul : Real.sqrt (sys.mass1 / sys.mass2) * Real.sqrt (sys.mass2 / M_ref) =
        Real.sqrt (sys.mass1 / M_ref) := by
      rw [← Real.sqrt_mul (div_pos h1 h2).le]
      congr 1
      field_simp
    calc Real.sqrt (sys.mass1 / M_ref) * x₁
        ≤ Real.sqrt (sys.mass1 / M_ref) * x₂ :=
          mul_le_mul_of_nonneg_left hx₁₂ (Real.sqrt_nonneg _)
      _ = Real.sqrt (sys.mass1 / sys.mass2) * (Real.sqrt (sys.mass2 / M_ref) * x₂) := by
          rw [← mul_assoc, hmul]
  · exact mul_le_mul_of_nonneg_left hx₂ (Real.sqrt_nonneg _)
  · have hgt1 : 1 < Real.sqrt (sys.mass2 / sys.mass1) := by
      rw [Real.lt_sqrt zero_le_one, one_pow, one_lt_div h1]
      exact hlt
    exact ⟨by simpa [Real.arctan_one] using Real.arctan_strictMono hgt1,
      Real.arctan_lt_pi_div_two _⟩
  · have hinv : Real.sqrt (sys.mass1 / sys.mass2) = (Real.sqrt (sys.mass2 / sys.mass1))⁻¹ := by
      rw [← Real.sqrt_inv, inv_div]
    rw [hinv]
    exact Real.arctan_inv_of_pos (Real.sqrt_pos.mpr (div_pos h2 h1))

/-- Single-particle wavenumber $k_n = \frac{\pi n}{L}$. -/
noncomputable def wavenumber (n : ℕ) : ℝ :=
  π * (n : ℝ) / sys.boxLength

/-- Definitional formula for `TwoParticleSystem.wavenumber`. -/
lemma wavenumber_def (n : ℕ) : sys.wavenumber n = π * (n : ℝ) / sys.boxLength := by rfl

/-- Single-particle Dirichlet box eigenmode $\phi_n(x) = \sqrt{\frac{2}{L}} \sin(k_n x)$. -/
noncomputable def singleMode (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / sys.boxLength) * Real.sin (sys.wavenumber n * x)

/-- Definitional formula for `TwoParticleSystem.singleMode`. -/
lemma singleMode_def (n : ℕ) (x : ℝ) :
    sys.singleMode n x = Real.sqrt (2 / sys.boxLength) * Real.sin (sys.wavenumber n * x) := by
  rfl

/-- Antisymmetric two-particle unperturbed eigenstate
$\Psi^{(0)}_{(n_1, n_2)}(x_1, x_2) =
\phi_{n_1}(x_1)\phi_{n_2}(x_2) - \phi_{n_2}(x_1)\phi_{n_1}(x_2)$. -/
noncomputable def unperturbedEigenstate (n₁ n₂ : ℕ) (x₁ x₂ : ℝ) : ℝ :=
  sys.singleMode n₁ x₁ * sys.singleMode n₂ x₂ - sys.singleMode n₂ x₁ * sys.singleMode n₁ x₂

/-- Definitional formula for `TwoParticleSystem.unperturbedEigenstate`. -/
lemma unperturbedEigenstate_def (n₁ n₂ : ℕ) (x₁ x₂ : ℝ) :
    sys.unperturbedEigenstate n₁ n₂ x₁ x₂ =
      sys.singleMode n₁ x₁ * sys.singleMode n₂ x₂ -
        sys.singleMode n₂ x₁ * sys.singleMode n₁ x₂ := by rfl

/-- Unperturbed eigenenergy $E^{(0)}_{(n_1, n_2)} = T_0 (n_1^2 + n_2^2)$. -/
noncomputable def unperturbedEnergy (n₁ n₂ : ℕ) : ℝ :=
  sys.energyScale * ((n₁ : ℝ) ^ 2 + (n₂ : ℝ) ^ 2)

/-- Definitional formula for `TwoParticleSystem.unperturbedEnergy`. -/
lemma unperturbedEnergy_def (n₁ n₂ : ℕ) :
    sys.unperturbedEnergy n₁ n₂ = sys.energyScale * ((n₁ : ℝ) ^ 2 + (n₂ : ℝ) ^ 2) := by rfl

/-- Hard-wall Dirichlet boundary condition at $x_1 = 0$: $\Psi^{(0)}_{(n_1, n_2)}(0, x_2) = 0$. -/
@[simp]
lemma unperturbedEigenstate_zero_left (n₁ n₂ : ℕ) (x₂ : ℝ) :
    sys.unperturbedEigenstate n₁ n₂ 0 x₂ = 0 := by
  simp [unperturbedEigenstate_def, singleMode_def]

/-- Hard-wall Dirichlet boundary condition at $x_2 = L$: $\Psi^{(0)}_{(n_1, n_2)}(x_1, L) = 0$. -/
@[simp]
lemma unperturbedEigenstate_boxLength_right (n₁ n₂ : ℕ) (x₁ : ℝ) :
    sys.unperturbedEigenstate n₁ n₂ x₁ sys.boxLength = 0 := by
  have hL : sys.boxLength ≠ 0 := sys.boxLength_pos.ne'
  have hsin : ∀ n : ℕ, Real.sin (sys.wavenumber n * sys.boxLength) = 0 := fun n ↦ by
    rw [wavenumber_def, div_mul_cancel₀ _ hL, mul_comm]
    exact Real.sin_nat_mul_pi n
  simp [unperturbedEigenstate_def, singleMode_def, hsin]

/-- Hard-core contact boundary condition at $x_1 = x_2$: $\Psi^{(0)}_{(n_1, n_2)}(x, x) = 0$. -/
@[simp]
lemma unperturbedEigenstate_diag (n₁ n₂ : ℕ) (x : ℝ) :
    sys.unperturbedEigenstate n₁ n₂ x x = 0 := by
  rw [unperturbedEigenstate_def, mul_comm (sys.singleMode n₂ x), sub_self]

/-- Antisymmetry under particle exchange:
$\Psi^{(0)}_{(n_1, n_2)}(x_2, x_1) = -\Psi^{(0)}_{(n_1, n_2)}(x_1, x_2)$. -/
lemma unperturbedEigenstate_swap (n₁ n₂ : ℕ) (x₁ x₂ : ℝ) :
    sys.unperturbedEigenstate n₁ n₂ x₂ x₁ = -sys.unperturbedEigenstate n₁ n₂ x₁ x₂ := by
  rw [unperturbedEigenstate_def, unperturbedEigenstate_def]
  ring

/-- First derivative of a single-particle mode:
$\phi_n'(x) = \sqrt{\frac{2}{L}} k_n \cos(k_n x)$. -/
lemma hasDerivAt_singleMode (n : ℕ) (x : ℝ) :
    HasDerivAt (sys.singleMode n)
      (Real.sqrt (2 / sys.boxLength) * sys.wavenumber n * Real.cos (sys.wavenumber n * x)) x := by
  have h1 : HasDerivAt (fun y ↦ sys.wavenumber n * y) (sys.wavenumber n) x := by
    simpa using (hasDerivAt_id x).const_mul (sys.wavenumber n)
  have h2 : HasDerivAt (fun y ↦ Real.sin (sys.wavenumber n * y))
      (Real.cos (sys.wavenumber n * x) * sys.wavenumber n) x :=
    (Real.hasDerivAt_sin (sys.wavenumber n * x)).comp x h1
  have h3 := h2.const_mul (Real.sqrt (2 / sys.boxLength))
  have hfun : (fun y ↦ Real.sqrt (2 / sys.boxLength) * Real.sin (sys.wavenumber n * y)) =
      sys.singleMode n := by
    ext y
    exact (sys.singleMode_def n y).symm
  rw [hfun] at h3
  convert h3 using 1
  ring

/-- Explicit first derivative function of `TwoParticleSystem.singleMode`. -/
lemma deriv_singleMode (n : ℕ) :
    deriv (sys.singleMode n) =
      fun x ↦ Real.sqrt (2 / sys.boxLength) * sys.wavenumber n *
        Real.cos (sys.wavenumber n * x) := by
  ext x
  exact (sys.hasDerivAt_singleMode n x).deriv

/-- Second derivative of a single-particle mode: $\phi_n''(x) = -k_n^2 \phi_n(x)$. -/
lemma hasDerivAt_singleMode_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y ↦ Real.sqrt (2 / sys.boxLength) * sys.wavenumber n *
        Real.cos (sys.wavenumber n * y))
      (-(sys.wavenumber n) ^ 2 * sys.singleMode n x) x := by
  have h1 : HasDerivAt (fun y ↦ sys.wavenumber n * y) (sys.wavenumber n) x := by
    simpa using (hasDerivAt_id x).const_mul (sys.wavenumber n)
  have h2 : HasDerivAt (fun y ↦ Real.cos (sys.wavenumber n * y))
      (-Real.sin (sys.wavenumber n * x) * sys.wavenumber n) x :=
    (Real.hasDerivAt_cos (sys.wavenumber n * x)).comp x h1
  convert h2.const_mul (Real.sqrt (2 / sys.boxLength) * sys.wavenumber n) using 1
  rw [singleMode_def]
  ring

/-- Exact second iterated derivative of a single-particle mode:
$\phi_n''(x) = -k_n^2 \phi_n(x)$. -/
theorem singleMode_iteratedDeriv_two (n : ℕ) (x : ℝ) :
    iteratedDeriv 2 (sys.singleMode n) x = -(sys.wavenumber n) ^ 2 * sys.singleMode n x := by
  rw [iteratedDeriv_succ, show iteratedDeriv 1 (sys.singleMode n) = deriv (sys.singleMode n) from
    by rw [iteratedDeriv_one], sys.deriv_singleMode n]
  exact (sys.hasDerivAt_singleMode_deriv n x).deriv

private lemma hasDerivAt_linearComb_modes (c₁ c₂ : ℝ) (n₁ n₂ : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ c₁ * sys.singleMode n₁ t - c₂ * sys.singleMode n₂ t)
      (c₁ * deriv (sys.singleMode n₁) x - c₂ * deriv (sys.singleMode n₂) x) x := by
  have h1 : HasDerivAt (fun t ↦ c₁ * sys.singleMode n₁ t) (c₁ * deriv (sys.singleMode n₁) x) x := by
    rw [sys.deriv_singleMode n₁]
    exact (sys.hasDerivAt_singleMode n₁ x).const_mul c₁
  have h2 : HasDerivAt (fun t ↦ c₂ * sys.singleMode n₂ t) (c₂ * deriv (sys.singleMode n₂) x) x := by
    rw [sys.deriv_singleMode n₂]
    exact (sys.hasDerivAt_singleMode n₂ x).const_mul c₂
  exact h1.sub h2

private lemma iteratedDeriv_two_linearComb_modes (c₁ c₂ : ℝ) (n₁ n₂ : ℕ) (x : ℝ) :
    iteratedDeriv 2 (fun t ↦ c₁ * sys.singleMode n₁ t - c₂ * sys.singleMode n₂ t) x =
      -(sys.wavenumber n₁) ^ 2 * (c₁ * sys.singleMode n₁ x) +
        (sys.wavenumber n₂) ^ 2 * (c₂ * sys.singleMode n₂ x) := by
  have hfst : deriv (fun t ↦ c₁ * sys.singleMode n₁ t - c₂ * sys.singleMode n₂ t) =
      fun t ↦ c₁ * deriv (sys.singleMode n₁) t - c₂ * deriv (sys.singleMode n₂) t := by
    ext t
    exact (sys.hasDerivAt_linearComb_modes c₁ c₂ n₁ n₂ t).deriv
  rw [iteratedDeriv_succ, show iteratedDeriv 1 _ = deriv _ from by rw [iteratedDeriv_one], hfst]
  have hd1 : HasDerivAt (fun t ↦ c₁ * deriv (sys.singleMode n₁) t)
      (c₁ * (-(sys.wavenumber n₁) ^ 2 * sys.singleMode n₁ x)) x := by
    rw [sys.deriv_singleMode n₁]
    exact (sys.hasDerivAt_singleMode_deriv n₁ x).const_mul c₁
  have hd2 : HasDerivAt (fun t ↦ c₂ * deriv (sys.singleMode n₂) t)
      (c₂ * (-(sys.wavenumber n₂) ^ 2 * sys.singleMode n₂ x)) x := by
    rw [sys.deriv_singleMode n₂]
    exact (sys.hasDerivAt_singleMode_deriv n₂ x).const_mul c₂
  have hd : HasDerivAt
      (fun t ↦ c₁ * deriv (sys.singleMode n₁) t - c₂ * deriv (sys.singleMode n₂) t)
      (c₁ * (-(sys.wavenumber n₁) ^ 2 * sys.singleMode n₁ x) -
        c₂ * (-(sys.wavenumber n₂) ^ 2 * sys.singleMode n₂ x)) x := hd1.sub hd2
  exact hd.deriv.trans (by ring)

/-- Genuine `iteratedDeriv 2` stationary Schrödinger eigenvalue equation on $\mathbb{R}^2$:
$-\frac{\hbar^2}{2M_0}(\partial_{x_1}^2 + \partial_{x_2}^2)\Psi^{(0)}_{(n_1,n_2)}(x_1, x_2)
= E^{(0)}_{(n_1, n_2)} \Psi^{(0)}_{(n_1, n_2)}(x_1, x_2)$. -/
theorem unperturbedEigenstate_schrodinger_pde (n₁ n₂ : ℕ) (x₁ x₂ : ℝ) :
    -(sys.hbar ^ 2 / (2 * sys.reducedMass)) *
        (iteratedDeriv 2 (fun t ↦ sys.unperturbedEigenstate n₁ n₂ t x₂) x₁ +
          iteratedDeriv 2 (fun t ↦ sys.unperturbedEigenstate n₁ n₂ x₁ t) x₂) =
      sys.unperturbedEnergy n₁ n₂ * sys.unperturbedEigenstate n₁ n₂ x₁ x₂ := by
  have hf1 : (fun t ↦ sys.unperturbedEigenstate n₁ n₂ t x₂) =
      fun t ↦ sys.singleMode n₂ x₂ * sys.singleMode n₁ t -
        sys.singleMode n₁ x₂ * sys.singleMode n₂ t := by
    ext t
    rw [unperturbedEigenstate_def]
    ring
  have hf2 : (fun t ↦ sys.unperturbedEigenstate n₁ n₂ x₁ t) =
      fun t ↦ sys.singleMode n₁ x₁ * sys.singleMode n₂ t -
        sys.singleMode n₂ x₁ * sys.singleMode n₁ t := by
    ext t
    rw [unperturbedEigenstate_def]
  rw [hf1, hf2, sys.iteratedDeriv_two_linearComb_modes, sys.iteratedDeriv_two_linearComb_modes,
    unperturbedEnergy_def, energyScale_def, unperturbedEigenstate_def,
    wavenumber_def, wavenumber_def]
  have hL : sys.boxLength ≠ 0 := sys.boxLength_pos.ne'
  have hm : sys.reducedMass ≠ 0 := sys.reducedMass_pos.ne'
  field_simp
  ring

/-- Action of the differential perturbation operator
$\hat{V} = \frac{\hbar^2}{2M_0}(\partial_{x_2}^2 - \partial_{x_1}^2)$ on an unperturbed
eigenstate $\Psi^{(0)}_{(n_1, n_2)}$:
$\hat{V} \Psi^{(0)}_{(n_1, n_2)}(x_1, x_2) =
T_0 (n_1^2 - n_2^2) (\phi_{n_1}(x_1)\phi_{n_2}(x_2) + \phi_{n_2}(x_1)\phi_{n_1}(x_2))$. -/
theorem perturbationOperator_iteratedDeriv_eq (n₁ n₂ : ℕ) (x₁ x₂ : ℝ) :
    (sys.hbar ^ 2 / (2 * sys.reducedMass)) *
        (iteratedDeriv 2 (fun t ↦ sys.unperturbedEigenstate n₁ n₂ x₁ t) x₂ -
          iteratedDeriv 2 (fun t ↦ sys.unperturbedEigenstate n₁ n₂ t x₂) x₁) =
      sys.energyScale * ((n₁ : ℝ) ^ 2 - (n₂ : ℝ) ^ 2) *
        (sys.singleMode n₁ x₁ * sys.singleMode n₂ x₂ +
          sys.singleMode n₂ x₁ * sys.singleMode n₁ x₂) := by
  have hf1 : (fun t ↦ sys.unperturbedEigenstate n₁ n₂ t x₂) =
      fun t ↦ sys.singleMode n₂ x₂ * sys.singleMode n₁ t -
        sys.singleMode n₁ x₂ * sys.singleMode n₂ t := by
    ext t
    rw [unperturbedEigenstate_def]
    ring
  have hf2 : (fun t ↦ sys.unperturbedEigenstate n₁ n₂ x₁ t) =
      fun t ↦ sys.singleMode n₁ x₁ * sys.singleMode n₂ t -
        sys.singleMode n₂ x₁ * sys.singleMode n₁ t := by
    ext t
    rw [unperturbedEigenstate_def]
  rw [hf1, hf2, sys.iteratedDeriv_two_linearComb_modes, sys.iteratedDeriv_two_linearComb_modes,
    energyScale_def, wavenumber_def, wavenumber_def]
  have hL : sys.boxLength ≠ 0 := sys.boxLength_pos.ne'
  have hm : sys.reducedMass ≠ 0 := sys.reducedMass_pos.ne'
  field_simp
  ring

/-- 1D $L^2([0, L])$ orthonormality of single-particle modes:
$\int_0^L \phi_a(x) \phi_b(x) \, dx = \delta_{a, b}$ for all $a, b \ge 1$. -/
theorem singleMode_orthonormal {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in (0 : ℝ)..sys.boxLength, sys.singleMode a x * sys.singleMode b x =
      if a = b then 1 else 0 := by
  have hL : 0 < sys.boxLength := sys.boxLength_pos
  have hL_ne : sys.boxLength ≠ 0 := hL.ne'
  have hsqrt : Real.sqrt (2 / sys.boxLength) * Real.sqrt (2 / sys.boxLength) = 2 / sys.boxLength :=
    Real.mul_self_sqrt (by positivity)
  have hrew : (fun x ↦ sys.singleMode a x * sys.singleMode b x) =
      (fun x ↦ (2 / sys.boxLength) *
        (Real.sin (sys.wavenumber a * x) * Real.sin (sys.wavenumber b * x))) := by
    ext x
    rw [singleMode_def, singleMode_def]
    calc Real.sqrt (2 / sys.boxLength) * Real.sin (sys.wavenumber a * x) *
          (Real.sqrt (2 / sys.boxLength) * Real.sin (sys.wavenumber b * x))
        = (Real.sqrt (2 / sys.boxLength) * Real.sqrt (2 / sys.boxLength)) *
            (Real.sin (sys.wavenumber a * x) * Real.sin (sys.wavenumber b * x)) := by ring
      _ = (2 / sys.boxLength) *
            (Real.sin (sys.wavenumber a * x) * Real.sin (sys.wavenumber b * x)) := by
        rw [hsqrt]
  rw [hrew, intervalIntegral.integral_const_mul]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hsq : (fun x ↦ Real.sin (sys.wavenumber a * x) * Real.sin (sys.wavenumber a * x)) =
        (fun x ↦ Real.sin (sys.wavenumber a * x) ^ 2) := by
      ext x; ring
    rw [hsq]
    have hk_ne : sys.wavenumber a ≠ 0 := by
      rw [wavenumber_def]
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
      positivity
    have hcomp : ∫ x in (0 : ℝ)..sys.boxLength, Real.sin (sys.wavenumber a * x) ^ 2 =
        (sys.wavenumber a)⁻¹ *
          ∫ y in (0 : ℝ)..(sys.wavenumber a * sys.boxLength), Real.sin y ^ 2 := by
      have hc := intervalIntegral.integral_comp_mul_left (fun y ↦ Real.sin y ^ 2) hk_ne
        (a := 0) (b := sys.boxLength)
      rw [mul_zero] at hc
      exact hc
    rw [hcomp, integral_sin_sq]
    have hsin0 : Real.sin 0 = 0 := Real.sin_zero
    have hsinL : Real.sin (sys.wavenumber a * sys.boxLength) = 0 := by
      rw [wavenumber_def, div_mul_cancel₀ _ hL_ne, mul_comm]
      exact Real.sin_nat_mul_pi a
    rw [hsin0, hsinL]
    field_simp
    ring
  · simp only [hab, ↓reduceIte]
    have hprod : (fun x ↦ Real.sin (sys.wavenumber a * x) * Real.sin (sys.wavenumber b * x)) =
        (fun x ↦ (1 / 2 : ℝ) *
          (Real.cos ((sys.wavenumber a - sys.wavenumber b) * x) -
           Real.cos ((sys.wavenumber a + sys.wavenumber b) * x))) := by
      ext x
      have hcos1 := Real.cos_sub (sys.wavenumber a * x) (sys.wavenumber b * x)
      have hcos2 := Real.cos_add (sys.wavenumber a * x) (sys.wavenumber b * x)
      have h1 : (sys.wavenumber a - sys.wavenumber b) * x =
          sys.wavenumber a * x - sys.wavenumber b * x := by ring
      have h2 : (sys.wavenumber a + sys.wavenumber b) * x =
          sys.wavenumber a * x + sys.wavenumber b * x := by ring
      rw [h1, h2, hcos1, hcos2]
      ring
    rw [hprod, intervalIntegral.integral_const_mul]
    have hm_ne : sys.wavenumber a - sys.wavenumber b ≠ 0 := by
      rw [wavenumber_def, wavenumber_def]
      intro h
      apply hab
      have hsub : ((a : ℝ) - (b : ℝ)) * (π / sys.boxLength) = 0 := by
        calc ((a : ℝ) - (b : ℝ)) * (π / sys.boxLength)
            = π * (a : ℝ) / sys.boxLength - π * (b : ℝ) / sys.boxLength := by ring
          _ = 0 := h
      rcases mul_eq_zero.mp hsub with h0 | h0
      · exact Nat.cast_injective (sub_eq_zero.mp h0)
      · exact absurd h0 (div_pos Real.pi_pos hL).ne'
    have hp_ne : sys.wavenumber a + sys.wavenumber b ≠ 0 := by
      rw [wavenumber_def, wavenumber_def]
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
      positivity
    have hi1 : Continuous (fun x ↦ Real.cos ((sys.wavenumber a - sys.wavenumber b) * x)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hi2 : Continuous (fun x ↦ Real.cos ((sys.wavenumber a + sys.wavenumber b) * x)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_sub (hi1.intervalIntegrable _ _) (hi2.intervalIntegrable _ _)]
    have hc1 : ∫ x in (0 : ℝ)..sys.boxLength,
        Real.cos ((sys.wavenumber a - sys.wavenumber b) * x) = 0 := by
      have hcomp := intervalIntegral.integral_comp_mul_left Real.cos hm_ne
        (a := 0) (b := sys.boxLength)
      simp only [mul_zero, integral_cos, Real.sin_zero, sub_zero] at hcomp
      have hsin : Real.sin ((sys.wavenumber a - sys.wavenumber b) * sys.boxLength) = 0 := by
        have harg : (sys.wavenumber a - sys.wavenumber b) * sys.boxLength =
            (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * π := by
          rw [wavenumber_def, wavenumber_def]
          push_cast
          field_simp
        rw [harg]
        exact Real.sin_int_mul_pi ((a : ℤ) - (b : ℤ))
      rw [hcomp, hsin, smul_zero]
    have hc2 : ∫ x in (0 : ℝ)..sys.boxLength,
        Real.cos ((sys.wavenumber a + sys.wavenumber b) * x) = 0 := by
      have hcomp := intervalIntegral.integral_comp_mul_left Real.cos hp_ne
        (a := 0) (b := sys.boxLength)
      simp only [mul_zero, integral_cos, Real.sin_zero, sub_zero] at hcomp
      have hsin : Real.sin ((sys.wavenumber a + sys.wavenumber b) * sys.boxLength) = 0 := by
        have harg : (sys.wavenumber a + sys.wavenumber b) * sys.boxLength =
            (((a + b : ℕ) : ℝ)) * π := by
          rw [wavenumber_def, wavenumber_def]
          push_cast
          field_simp
        rw [harg]
        exact Real.sin_nat_mul_pi (a + b)
      rw [hcomp, hsin, smul_zero]
    rw [hc1, hc2]
    ring

private lemma continuous_intervalIntegral_left {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    Continuous (fun x ↦ ∫ t in a..x, f t) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hderiv : HasDerivAt (fun y ↦ ∫ t in a..y, f t) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a x)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  exact hderiv.continuousAt

/-- Iterated product integral over the configuration simplex $0 \le x_1 \le x_2 \le L$:
by symmetry of $f(x_1) g(x_2) + g(x_1) f(x_2)$,
$\int_0^L \int_0^{x_2} (f(x_1) g(x_2) + g(x_1) f(x_2)) \, dx_1 \, dx_2 =
(\int_0^L f(x) \, dx) (\int_0^L g(x) \, dx)$. -/
theorem integral_simplex_symm_prod {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (a b : ℝ) :
    ∫ x₂ in a..b, ∫ x₁ in a..x₂, (f x₁ * g x₂ + g x₁ * f x₂) =
      (∫ x in a..b, f x) * (∫ x in a..b, g x) := by
  let F : ℝ → ℝ := fun x ↦ ∫ t in a..x, f t
  let G : ℝ → ℝ := fun x ↦ ∫ t in a..x, g t
  have hF_deriv : ∀ x, HasDerivAt F (f x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a x)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hG_deriv : ∀ x, HasDerivAt G (g x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a x)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hinner : ∀ x₂, ∫ x₁ in a..x₂, (f x₁ * g x₂ + g x₁ * f x₂) =
      F x₂ * g x₂ + G x₂ * f x₂ := fun x₂ ↦ by
    have hi1 : IntervalIntegrable (fun x₁ ↦ f x₁ * g x₂) volume a x₂ :=
      (hf.mul continuous_const).intervalIntegrable a x₂
    have hi2 : IntervalIntegrable (fun x₁ ↦ g x₁ * f x₂) volume a x₂ :=
      (hg.mul continuous_const).intervalIntegrable a x₂
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  simp_rw [hinner]
  have hFG_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t ↦ F t * G t)
      (F x * g x + G x * f x) x := fun x _ ↦ by
    have h := (hF_deriv x).mul (hG_deriv x)
    convert h using 1
    ring
  have hcont : Continuous (fun x ↦ F x * g x + G x * f x) :=
    ((continuous_intervalIntegral_left hf a).mul hg).add
      ((continuous_intervalIntegral_left hg a).mul hf)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFG_deriv (hcont.intervalIntegrable a b)]
  simp [F, G]

/-- Exact 2D $L^2(\Delta_L)$-orthonormality of unperturbed two-particle eigenstates on the
configuration triangle $0 \le x_1 \le x_2 \le L$:
$\int_0^L \int_0^{x_2} \Psi^{(0)}_{(n_1, n_2)}(x_1, x_2) \Psi^{(0)}_{(n_1', n_2')}(x_1, x_2)
\, dx_1 \, dx_2 = \delta_{n_1, n_1'} \delta_{n_2, n_2'}$ for all $1 \le n_1 < n_2$ and
$1 \le n_1' < n_2'$. -/
theorem unperturbedEigenstate_orthonormal {n₁ n₂ m₁ m₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₁₂ : n₁ < n₂) (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂) :
    ∫ x₂ in (0 : ℝ)..sys.boxLength,
      ∫ x₁ in (0 : ℝ)..x₂,
        sys.unperturbedEigenstate n₁ n₂ x₁ x₂ * sys.unperturbedEigenstate m₁ m₂ x₁ x₂ =
      if n₁ = m₁ ∧ n₂ = m₂ then 1 else 0 := by
  have hn₂ : 0 < n₂ := hn₁.trans hn₁₂
  have hm₂ : 0 < m₂ := hm₁.trans hm₁₂
  have hcont : ∀ k : ℕ, Continuous (sys.singleMode k) := fun k ↦
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hsplit : ∀ x₁ x₂ : ℝ,
      sys.unperturbedEigenstate n₁ n₂ x₁ x₂ * sys.unperturbedEigenstate m₁ m₂ x₁ x₂ =
        ((sys.singleMode n₁ x₁ * sys.singleMode m₁ x₁) *
          (sys.singleMode n₂ x₂ * sys.singleMode m₂ x₂) +
         (sys.singleMode n₂ x₁ * sys.singleMode m₂ x₁) *
          (sys.singleMode n₁ x₂ * sys.singleMode m₁ x₂)) -
        ((sys.singleMode n₁ x₁ * sys.singleMode m₂ x₁) *
          (sys.singleMode n₂ x₂ * sys.singleMode m₁ x₂) +
         (sys.singleMode n₂ x₁ * sys.singleMode m₁ x₁) *
          (sys.singleMode n₁ x₂ * sys.singleMode m₂ x₂)) := fun x₁ x₂ ↦ by
    rw [unperturbedEigenstate_def, unperturbedEigenstate_def]
    ring
  simp_rw [hsplit]
  have hcontA : Continuous (fun p : ℝ × ℝ ↦
      (sys.singleMode n₁ p.1 * sys.singleMode m₁ p.1) *
        (sys.singleMode n₂ p.2 * sys.singleMode m₂ p.2) +
      (sys.singleMode n₂ p.1 * sys.singleMode m₂ p.1) *
        (sys.singleMode n₁ p.2 * sys.singleMode m₁ p.2)) := by
    fun_prop
  have hcontB : Continuous (fun p : ℝ × ℝ ↦
      (sys.singleMode n₁ p.1 * sys.singleMode m₂ p.1) *
        (sys.singleMode n₂ p.2 * sys.singleMode m₁ p.2) +
      (sys.singleMode n₂ p.1 * sys.singleMode m₁ p.1) *
        (sys.singleMode n₁ p.2 * sys.singleMode m₂ p.2)) := by
    fun_prop
  have hinner : ∀ x₂ : ℝ,
      ∫ x₁ in (0 : ℝ)..x₂,
        (((sys.singleMode n₁ x₁ * sys.singleMode m₁ x₁) *
          (sys.singleMode n₂ x₂ * sys.singleMode m₂ x₂) +
         (sys.singleMode n₂ x₁ * sys.singleMode m₂ x₁) *
          (sys.singleMode n₁ x₂ * sys.singleMode m₁ x₂)) -
        ((sys.singleMode n₁ x₁ * sys.singleMode m₂ x₁) *
          (sys.singleMode n₂ x₂ * sys.singleMode m₁ x₂) +
         (sys.singleMode n₂ x₁ * sys.singleMode m₁ x₁) *
          (sys.singleMode n₁ x₂ * sys.singleMode m₂ x₂))) =
      (∫ x₁ in (0 : ℝ)..x₂,
        ((sys.singleMode n₁ x₁ * sys.singleMode m₁ x₁) *
          (sys.singleMode n₂ x₂ * sys.singleMode m₂ x₂) +
         (sys.singleMode n₂ x₁ * sys.singleMode m₂ x₁) *
          (sys.singleMode n₁ x₂ * sys.singleMode m₁ x₂))) -
      (∫ x₁ in (0 : ℝ)..x₂,
        ((sys.singleMode n₁ x₁ * sys.singleMode m₂ x₁) *
          (sys.singleMode n₂ x₂ * sys.singleMode m₁ x₂) +
         (sys.singleMode n₂ x₁ * sys.singleMode m₁ x₁) *
          (sys.singleMode n₁ x₂ * sys.singleMode m₂ x₂))) := fun x₂ ↦
    intervalIntegral.integral_sub
      ((hcontA.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 x₂)
      ((hcontB.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 x₂)
  simp_rw [hinner]
  have houtA : Continuous (fun x₂ : ℝ ↦ ∫ x₁ in (0 : ℝ)..x₂,
      ((sys.singleMode n₁ x₁ * sys.singleMode m₁ x₁) *
        (sys.singleMode n₂ x₂ * sys.singleMode m₂ x₂) +
       (sys.singleMode n₂ x₁ * sys.singleMode m₂ x₁) *
        (sys.singleMode n₁ x₂ * sys.singleMode m₁ x₂))) := by
    have h1 : Continuous (fun x₂ : ℝ ↦
        (∫ x₁ in (0 : ℝ)..x₂, sys.singleMode n₁ x₁ * sys.singleMode m₁ x₁) *
          (sys.singleMode n₂ x₂ * sys.singleMode m₂ x₂) +
        (∫ x₁ in (0 : ℝ)..x₂, sys.singleMode n₂ x₁ * sys.singleMode m₂ x₁) *
          (sys.singleMode n₁ x₂ * sys.singleMode m₁ x₂)) :=
      ((continuous_intervalIntegral_left ((hcont n₁).mul (hcont m₁)) 0).mul
        ((hcont n₂).mul (hcont m₂))).add
        ((continuous_intervalIntegral_left ((hcont n₂).mul (hcont m₂)) 0).mul
          ((hcont n₁).mul (hcont m₁)))
    refine h1.congr fun x₂ ↦ ?_
    have ha1 : IntervalIntegrable
        (fun x₁ ↦ (sys.singleMode n₁ x₁ * sys.singleMode m₁ x₁) *
          (sys.singleMode n₂ x₂ * sys.singleMode m₂ x₂)) volume 0 x₂ :=
      (((hcont n₁).mul (hcont m₁)).mul continuous_const).intervalIntegrable 0 x₂
    have ha2 : IntervalIntegrable
        (fun x₁ ↦ (sys.singleMode n₂ x₁ * sys.singleMode m₂ x₁) *
          (sys.singleMode n₁ x₂ * sys.singleMode m₁ x₂)) volume 0 x₂ :=
      (((hcont n₂).mul (hcont m₂)).mul continuous_const).intervalIntegrable 0 x₂
    rw [intervalIntegral.integral_add ha1 ha2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  have houtB : Continuous (fun x₂ : ℝ ↦ ∫ x₁ in (0 : ℝ)..x₂,
      ((sys.singleMode n₁ x₁ * sys.singleMode m₂ x₁) *
        (sys.singleMode n₂ x₂ * sys.singleMode m₁ x₂) +
       (sys.singleMode n₂ x₁ * sys.singleMode m₁ x₁) *
        (sys.singleMode n₁ x₂ * sys.singleMode m₂ x₂))) := by
    have h1 : Continuous (fun x₂ : ℝ ↦
        (∫ x₁ in (0 : ℝ)..x₂, sys.singleMode n₁ x₁ * sys.singleMode m₂ x₁) *
          (sys.singleMode n₂ x₂ * sys.singleMode m₁ x₂) +
        (∫ x₁ in (0 : ℝ)..x₂, sys.singleMode n₂ x₁ * sys.singleMode m₁ x₁) *
          (sys.singleMode n₁ x₂ * sys.singleMode m₂ x₂)) :=
      ((continuous_intervalIntegral_left ((hcont n₁).mul (hcont m₂)) 0).mul
        ((hcont n₂).mul (hcont m₁))).add
        ((continuous_intervalIntegral_left ((hcont n₂).mul (hcont m₁)) 0).mul
          ((hcont n₁).mul (hcont m₂)))
    refine h1.congr fun x₂ ↦ ?_
    have hb1 : IntervalIntegrable
        (fun x₁ ↦ (sys.singleMode n₁ x₁ * sys.singleMode m₂ x₁) *
          (sys.singleMode n₂ x₂ * sys.singleMode m₁ x₂)) volume 0 x₂ :=
      (((hcont n₁).mul (hcont m₂)).mul continuous_const).intervalIntegrable 0 x₂
    have hb2 : IntervalIntegrable
        (fun x₁ ↦ (sys.singleMode n₂ x₁ * sys.singleMode m₁ x₁) *
          (sys.singleMode n₁ x₂ * sys.singleMode m₂ x₂)) volume 0 x₂ :=
      (((hcont n₂).mul (hcont m₁)).mul continuous_const).intervalIntegrable 0 x₂
    rw [intervalIntegral.integral_add hb1 hb2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_sub
    (houtA.intervalIntegrable 0 sys.boxLength)
    (houtB.intervalIntegrable 0 sys.boxLength)]
  have hA_eq :
      (∫ x₂ in (0 : ℝ)..sys.boxLength, ∫ x₁ in (0 : ℝ)..x₂,
        ((sys.singleMode n₁ x₁ * sys.singleMode m₁ x₁) *
          (sys.singleMode n₂ x₂ * sys.singleMode m₂ x₂) +
         (sys.singleMode n₂ x₁ * sys.singleMode m₂ x₁) *
          (sys.singleMode n₁ x₂ * sys.singleMode m₁ x₂))) =
      (∫ x in (0 : ℝ)..sys.boxLength, sys.singleMode n₁ x * sys.singleMode m₁ x) *
        (∫ x in (0 : ℝ)..sys.boxLength, sys.singleMode n₂ x * sys.singleMode m₂ x) :=
    integral_simplex_symm_prod ((hcont n₁).mul (hcont m₁)) ((hcont n₂).mul (hcont m₂))
      0 sys.boxLength
  have hB_eq :
      (∫ x₂ in (0 : ℝ)..sys.boxLength, ∫ x₁ in (0 : ℝ)..x₂,
        ((sys.singleMode n₁ x₁ * sys.singleMode m₂ x₁) *
          (sys.singleMode n₂ x₂ * sys.singleMode m₁ x₂) +
         (sys.singleMode n₂ x₁ * sys.singleMode m₁ x₁) *
          (sys.singleMode n₁ x₂ * sys.singleMode m₂ x₂))) =
      (∫ x in (0 : ℝ)..sys.boxLength, sys.singleMode n₁ x * sys.singleMode m₂ x) *
        (∫ x in (0 : ℝ)..sys.boxLength, sys.singleMode n₂ x * sys.singleMode m₁ x) :=
    integral_simplex_symm_prod ((hcont n₁).mul (hcont m₂)) ((hcont n₂).mul (hcont m₁))
      0 sys.boxLength
  rw [hA_eq, hB_eq,
    sys.singleMode_orthonormal hn₁ hm₁, sys.singleMode_orthonormal hn₂ hm₂,
    sys.singleMode_orthonormal hn₁ hm₂, sys.singleMode_orthonormal hn₂ hm₁]
  by_cases h1 : n₁ = m₁ <;> by_cases h2 : n₂ = m₂
  · subst h1 h2
    have hne : n₁ ≠ n₂ := hn₁₂.ne
    have hne' : n₂ ≠ n₁ := hn₁₂.ne.symm
    simp [hne, hne']
  · have hne2 : n₂ ≠ m₁ := by omega
    simp [h1, h2, hne2]
  · have hne1 : n₁ ≠ m₂ := by omega
    simp [h1, h2, hne1]
  · by_cases h12 : n₁ = m₂ <;> by_cases h21 : n₂ = m₁ <;>
      simp [h1, h2, h12, h21]; omega

end TwoParticleSystem

/-- Canonical example system ($M_1 = 1$, $M_2 = 2$, $L = 1$, $\hbar = 1$) witnessing that
`TwoParticleSystem` is inhabited by genuine non-degenerate physical parameters. -/
noncomputable def standardTwoParticleSystem : TwoParticleSystem where
  mass1 := 1
  mass2 := 2
  boxLength := 1
  hbar := 1
  mass1_pos := zero_lt_one
  mass1_lt_mass2 := one_lt_two
  boxLength_pos := zero_lt_one
  hbar_pos := zero_lt_one

/-! ### Section 2: Resonant Canonical Transformation and Effective Hamiltonian -/

/-- Resonant angle coordinate $\theta = p \theta_1 - q \theta_2$. -/
def resonantAngle (p q : ℤ) (θ₁ θ₂ : ℝ) : ℝ :=
  (p : ℝ) * θ₁ - (q : ℝ) * θ₂

/-- Definitional formula for `resonantAngle`. -/
lemma resonantAngle_def (p q : ℤ) (θ₁ θ₂ : ℝ) :
    resonantAngle p q θ₁ θ₂ = (p : ℝ) * θ₁ - (q : ℝ) * θ₂ := by rfl

/-- Complementary slow angle coordinate $\tilde{\theta} = q \theta_1 + p \theta_2$. -/
def complementaryAngle (p q : ℤ) (θ₁ θ₂ : ℝ) : ℝ :=
  (q : ℝ) * θ₁ + (p : ℝ) * θ₂

/-- Definitional formula for `complementaryAngle`. -/
lemma complementaryAngle_def (p q : ℤ) (θ₁ θ₂ : ℝ) :
    complementaryAngle p q θ₁ θ₂ = (q : ℝ) * θ₁ + (p : ℝ) * θ₂ := by rfl

/-- Resonant action coordinate
$\mathcal{I} = \frac{p(I_1 - \bar{I}_1) - q(I_2 - \bar{I}_2)}{p^2 + q^2}$. -/
noncomputable def resonantAction (p q : ℤ) (Ibar₁ Ibar₂ I₁ I₂ : ℝ) : ℝ :=
  ((p : ℝ) * (I₁ - Ibar₁) - (q : ℝ) * (I₂ - Ibar₂)) / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)

/-- Definitional formula for `resonantAction`. -/
lemma resonantAction_def (p q : ℤ) (Ibar₁ Ibar₂ I₁ I₂ : ℝ) :
    resonantAction p q Ibar₁ Ibar₂ I₁ I₂ =
      ((p : ℝ) * (I₁ - Ibar₁) - (q : ℝ) * (I₂ - Ibar₂)) / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by rfl

/-- Second integral of motion
$\tilde{I} = \frac{q(I_1 - \bar{I}_1) + p(I_2 - \bar{I}_2)}{p^2 + q^2}$. -/
noncomputable def complementaryAction (p q : ℤ) (Ibar₁ Ibar₂ I₁ I₂ : ℝ) : ℝ :=
  ((q : ℝ) * (I₁ - Ibar₁) + (p : ℝ) * (I₂ - Ibar₂)) / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)

/-- Definitional formula for `complementaryAction`. -/
lemma complementaryAction_def (p q : ℤ) (Ibar₁ Ibar₂ I₁ I₂ : ℝ) :
    complementaryAction p q Ibar₁ Ibar₂ I₁ I₂ =
      ((q : ℝ) * (I₁ - Ibar₁) + (p : ℝ) * (I₂ - Ibar₂)) / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by rfl

/-- Exact inversion of the angle transformation:
$\theta_1 = \frac{p \theta + q \tilde{\theta}}{p^2 + q^2}$ and
$\theta_2 = \frac{-q \theta + p \tilde{\theta}}{p^2 + q^2}$. -/
theorem angle_transform_inv {p q : ℤ} (hpq : p ^ 2 + q ^ 2 ≠ 0) (θ₁ θ₂ : ℝ) :
    ((p : ℝ) * resonantAngle p q θ₁ θ₂ + (q : ℝ) * complementaryAngle p q θ₁ θ₂) /
        ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) = θ₁ ∧
      (-(q : ℝ) * resonantAngle p q θ₁ θ₂ + (p : ℝ) * complementaryAngle p q θ₁ θ₂) /
        ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) = θ₂ := by
  have hden : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hpq
  rw [resonantAngle_def, complementaryAngle_def]
  constructor <;> { field_simp; ring }

/-- Exact inversion of the action transformation:
$I_1 = \bar{I}_1 + p \mathcal{I} + q \tilde{I}$ and
$I_2 = \bar{I}_2 - q \mathcal{I} + p \tilde{I}$. -/
theorem action_transform_inv {p q : ℤ} (hpq : p ^ 2 + q ^ 2 ≠ 0)
    (Ibar₁ Ibar₂ I₁ I₂ : ℝ) :
    Ibar₁ + (p : ℝ) * resonantAction p q Ibar₁ Ibar₂ I₁ I₂ +
        (q : ℝ) * complementaryAction p q Ibar₁ Ibar₂ I₁ I₂ = I₁ ∧
      Ibar₂ - (q : ℝ) * resonantAction p q Ibar₁ Ibar₂ I₁ I₂ +
        (p : ℝ) * complementaryAction p q Ibar₁ Ibar₂ I₁ I₂ = I₂ := by
  have hden : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hpq
  rw [resonantAction_def, complementaryAction_def]
  constructor <;> { field_simp; ring }

/-- Canonical (symplectic) Jacobian determinant identity for the resonant transformation:
the $2 \times 2$ angle Jacobian
$A = \frac{1}{p^2+q^2}\begin{pmatrix} p & q \\ -q & p \end{pmatrix}$ and action Jacobian
$B = \begin{pmatrix} p & q \\ -q & p \end{pmatrix}$ satisfy $A^T B = I_2$ and
$\det A \cdot \det B = 1$. -/
theorem resonantTransform_symplectic {p q : ℤ} (hpq : p ^ 2 + q ^ 2 ≠ 0) :
    let d : ℝ := (p : ℝ) ^ 2 + (q : ℝ) ^ 2
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (p : ℝ) / d
      | 0, 1 => (q : ℝ) / d
      | 1, 0 => -(q : ℝ) / d
      | 1, 1 => (p : ℝ) / d
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (p : ℝ)
      | 0, 1 => (q : ℝ)
      | 1, 0 => -(q : ℝ)
      | 1, 1 => (p : ℝ)
    A.transpose * B = 1 ∧ A.det * B.det = 1 := by
  have hden : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hpq
  dsimp only
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  · simp [Matrix.det_fin_two]
    field_simp
    ring

/-- Vanishing of the linear $\mathcal{I}$-derivative along the resonance line:
at a resonance point $(\bar{I}_1, \bar{I}_2)$ where $\omega_2 / \omega_1 = p / q$
(i.e. $p \omega_1 = q \omega_2$), the directional derivative
$\left.\frac{d}{d\mathcal{I}}\right|_{\mathcal{I}=0} H_0(\bar{I}_1 + p\mathcal{I},
\bar{I}_2 - q\mathcal{I}) = 0$. -/
theorem resonantLinearTerm_eq_zero {H₀ : ℝ × ℝ → ℝ} {ω₁ ω₂ Ibar₁ Ibar₂ : ℝ}
    (hderiv : HasFDerivAt H₀
      (ω₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + ω₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Ibar₁, Ibar₂))
    {p q : ℤ} (hres : (p : ℝ) * ω₁ = (q : ℝ) * ω₂) :
    HasDerivAt (fun calI : ℝ ↦ H₀ (Ibar₁ + (p : ℝ) * calI, Ibar₂ - (q : ℝ) * calI)) 0 0 := by
  have hpath : HasDerivAt (fun calI : ℝ ↦ (Ibar₁ + (p : ℝ) * calI, Ibar₂ - (q : ℝ) * calI))
      ((p : ℝ), -(q : ℝ)) (0 : ℝ) := by
    have h1 : HasDerivAt (fun calI : ℝ ↦ Ibar₁ + (p : ℝ) * calI) (p : ℝ) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (p : ℝ)).const_add Ibar₁
    have h2 : HasDerivAt (fun calI : ℝ ↦ Ibar₂ - (q : ℝ) * calI) (-(q : ℝ)) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (q : ℝ)).const_sub Ibar₂
    exact h1.prodMk h2
  have hderiv' : HasFDerivAt H₀
      (ω₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + ω₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Ibar₁ + (p : ℝ) * 0, Ibar₂ - (q : ℝ) * 0) := by
    simpa using hderiv
  have hcomp := hderiv'.comp_hasDerivAt (0 : ℝ) hpath
  have heval : (ω₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + ω₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((p : ℝ), -(q : ℝ)) = 0 := by
    change ω₁ * (p : ℝ) + ω₂ * (-(q : ℝ)) = 0
    linarith
  rw [heval] at hcomp
  exact hcomp

/-- Exact quadratic resonant unperturbed Hamiltonian for two particles in a box with action
variables $I_i = \hbar n_i$:
$H_0(\bar{I}_1 + p\mathcal{I}, \bar{I}_2 - q\mathcal{I}) =
H_0(\bar{I}_1, \bar{I}_2) + \frac{\mathcal{I}^2}{2\mathcal{J}}$ whenever
$p \bar{I}_1 = q \bar{I}_2$, where $\frac{1}{2\mathcal{J}} = \frac{T_0 (p^2 + q^2)}{\hbar^2}$. -/
theorem resonantHamiltonian_quadratic_exact (sys : TwoParticleSystem)
    {p q : ℤ} {Ibar₁ Ibar₂ : ℝ} (hres : (p : ℝ) * Ibar₁ = (q : ℝ) * Ibar₂) (calI : ℝ) :
    let H₀Action : ℝ → ℝ → ℝ := fun I₁ I₂ ↦
      sys.energyScale * ((I₁ / sys.hbar) ^ 2 + (I₂ / sys.hbar) ^ 2)
    let invTwoJ : ℝ := sys.energyScale * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) / sys.hbar ^ 2
    H₀Action (Ibar₁ + (p : ℝ) * calI) (Ibar₂ - (q : ℝ) * calI) =
      H₀Action Ibar₁ Ibar₂ + invTwoJ * calI ^ 2 := by
  dsimp only
  have hh : sys.hbar ≠ 0 := sys.hbar_pos.ne'
  have hcross : (p : ℝ) * Ibar₁ - (q : ℝ) * Ibar₂ = 0 := sub_eq_zero.mpr hres
  field_simp
  linear_combination 2 * sys.energyScale * calI * hcross

/-- Second-order `iteratedDeriv 2` identification of the effective inverse moment of inertia
$1 / \mathcal{J} = 2 T_0 (p^2 + q^2) / \hbar^2$ along the resonant tangent line. -/
theorem resonantInertia_iteratedDeriv_two (sys : TwoParticleSystem)
    (p q : ℤ) (Ibar₁ Ibar₂ calI : ℝ) :
    iteratedDeriv 2
        (fun t : ℝ ↦
          sys.energyScale * (((Ibar₁ + (p : ℝ) * t) / sys.hbar) ^ 2 +
            ((Ibar₂ - (q : ℝ) * t) / sys.hbar) ^ 2)) calI =
      2 * sys.energyScale * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) / sys.hbar ^ 2 := by
  have hh : sys.hbar ≠ 0 := sys.hbar_pos.ne'
  have h1 : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ ↦
        sys.energyScale * (((Ibar₁ + (p : ℝ) * s) / sys.hbar) ^ 2 +
          ((Ibar₂ - (q : ℝ) * s) / sys.hbar) ^ 2))
      (2 * sys.energyScale / sys.hbar ^ 2 *
        ((p : ℝ) * (Ibar₁ + (p : ℝ) * t) - (q : ℝ) * (Ibar₂ - (q : ℝ) * t))) t := by
    intro t
    have ha : HasDerivAt (fun s : ℝ ↦ (Ibar₁ + (p : ℝ) * s) / sys.hbar)
        ((p : ℝ) / sys.hbar) t := by
      simpa using (((hasDerivAt_id t).const_mul (p : ℝ)).const_add Ibar₁).div_const sys.hbar
    have hb : HasDerivAt (fun s : ℝ ↦ (Ibar₂ - (q : ℝ) * s) / sys.hbar)
        (-(q : ℝ) / sys.hbar) t := by
      simpa [neg_div] using
        (((hasDerivAt_id t).const_mul (q : ℝ)).const_sub Ibar₂).div_const sys.hbar
    convert ((ha.pow 2).add (hb.pow 2)).const_mul sys.energyScale using 1
    norm_num
    field_simp
    ring
  have hderiv : deriv (fun s : ℝ ↦
      sys.energyScale * (((Ibar₁ + (p : ℝ) * s) / sys.hbar) ^ 2 +
        ((Ibar₂ - (q : ℝ) * s) / sys.hbar) ^ 2)) =
      fun t : ℝ ↦ 2 * sys.energyScale / sys.hbar ^ 2 *
        ((p : ℝ) * (Ibar₁ + (p : ℝ) * t) - (q : ℝ) * (Ibar₂ - (q : ℝ) * t)) := by
    ext t
    exact (h1 t).deriv
  rw [iteratedDeriv_succ, show iteratedDeriv 1 _ = deriv _ from by rw [iteratedDeriv_one], hderiv]
  have h2 : HasDerivAt
      (fun t : ℝ ↦ 2 * sys.energyScale / sys.hbar ^ 2 *
        ((p : ℝ) * (Ibar₁ + (p : ℝ) * t) - (q : ℝ) * (Ibar₂ - (q : ℝ) * t)))
      (2 * sys.energyScale * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) / sys.hbar ^ 2) calI := by
    have ha : HasDerivAt (fun t : ℝ ↦ (p : ℝ) * (Ibar₁ + (p : ℝ) * t)) ((p : ℝ) ^ 2) calI := by
      simpa [pow_two] using
        (((hasDerivAt_id calI).const_mul (p : ℝ)).const_add Ibar₁).const_mul (p : ℝ)
    have hb : HasDerivAt (fun t : ℝ ↦ (q : ℝ) * (Ibar₂ - (q : ℝ) * t)) (-((q : ℝ) ^ 2)) calI := by
      simpa [pow_two] using
        (((hasDerivAt_id calI).const_mul (q : ℝ)).const_sub Ibar₂).const_mul (q : ℝ)
    convert (ha.sub hb).const_mul (2 * sys.energyScale / sys.hbar ^ 2) using 1
    ring
  exact h2.deriv

end Papers.arxiv_2104_12193
