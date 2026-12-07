module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Khuri, Gilbert Weinstein, Sumio
   Yamada, "Balancing Static Vacuum Black Holes with Signed Masses in 4 and 5 Dimensions",
   arXiv:2105.13260 (v2), https://arxiv.org/abs/2105.13260, DOI:
   https://doi.org/10.1103/PhysRevD.104.044063. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13260.QuadraturePrimitives
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# 5D Bi-Axisymmetric Weyl–Papapetrou Metric Tensor, Signature, and Quadrature Integrability

Five-dimensional static bi-axisymmetric Lorentzian Weyl–Papapetrou metric tensor on $\mathbb{R}^5$
with coordinates $(t, \phi, \psi, \rho, z) = (x_0, x_1, x_2, x_3, x_4)$ and line element
$g = -e^{-u-v}\rho^2\,dt^2 + e^u\,d\phi^2 + e^v\,d\psi^2 + e^{2\alpha}(d\rho^2 + dz^2)$ over
`TauCeti.PDE.meridionalHalfPlane` ($\{\rho > 0\}$), together with Lorentzian signature $(1, 4)$,
orthogonal $\mathbb{R} \times U(1)^2$ Killing generators, Hodge-star volume weight cancellation, and
integrability of the 5D $\alpha$-quadrature equations via `TauCeti.PDE.axisymmetricLaplacian`.

## Main declarations

- **Coordinates, metric & Lorentzian signature `(1, 4)`**: `mkWp5Pt`, `wp5Domain`, `wp5Metric`,
  `wp5Metric_00_eq_neg_exp_neg_U`, `wp5InvMetric`, `det_wp5Metric`, `wp5Metric_mul_wp5InvMetric`,
  `wp5InvMetric_mul_wp5Metric`, `wp5Bilin`, `wp5BilinForm`, `wp5Quad`, `wp5LorentzFrame`,
  `wp5LorentzFrameMatrix`, `exists_lorentz_basis_wp5Quad`, `wp5KillingT`, `wp5KillingPhi`,
  `wp5KillingPsi`, `sqrt_abs_det_wp5Metric_mul_inv_mul_exp_neg_U`.
- **5D quadrature equations & integrability**: `wp5AlphaRhoRhs`, `wp5AlphaZRhs`,
  `partialZ_wp5AlphaRhoRhs_sub_partialRho_wp5AlphaZRhs`, `wp5Alpha_integrability_of_harmonic`,
  `partialRho_wp5AlphaRhoRhs_add_partialZ_wp5AlphaZRhs`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
``, ``, ``, and ``.

## Formalization Notes

None in this module (the printed $e^{2\alpha - U}$ Hodge-star factor in `` is
analyzed in `KomarMass5D.lean` using `sqrt_abs_det_wp5Metric_mul_inv_mul_exp_neg_U`).
-/

public section

open scoped BigOperators ContDiff Matrix Topology
open Filter Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-! ### 1. 5D Bi-Axisymmetric Weyl–Papapetrou Metric Tensor & Lorentzian Signature -/

section CoordinatesAndDomains

/-- Construct a 5D Weyl–Papapetrou coordinate point $(t, \phi, \psi, \rho, z)$ in `Fin 5 → ℝ`. -/
def mkWp5Pt (t φ ψ ρ z : ℝ) : Fin 5 → ℝ := ![t, φ, ψ, ρ, z]

theorem mkWp5Pt_def (t φ ψ ρ z : ℝ) : mkWp5Pt t φ ψ ρ z = ![t, φ, ψ, ρ, z] := by rfl
@[simp, grind =] theorem mkWp5Pt_zero (t φ ψ ρ z : ℝ) : mkWp5Pt t φ ψ ρ z 0 = t := by rfl
@[simp, grind =] theorem mkWp5Pt_one (t φ ψ ρ z : ℝ) : mkWp5Pt t φ ψ ρ z 1 = φ := by rfl
@[simp, grind =] theorem mkWp5Pt_two (t φ ψ ρ z : ℝ) : mkWp5Pt t φ ψ ρ z 2 = ψ := by rfl
@[simp, grind =] theorem mkWp5Pt_three (t φ ψ ρ z : ℝ) : mkWp5Pt t φ ψ ρ z 3 = ρ := by rfl
@[simp, grind =] theorem mkWp5Pt_four (t φ ψ ρ z : ℝ) : mkWp5Pt t φ ψ ρ z 4 = z := by rfl

@[simp] theorem mkWp5Pt_eta (x : Fin 5 → ℝ) : mkWp5Pt (x 0) (x 1) (x 2) (x 3) (x 4) = x := by
  ext i; fin_cases i <;> rfl

/-- The 5D Weyl–Papapetrou open half-space domain $\{x \in \mathbb{R}^5 \mid 0 < x_3\}$. -/
def wp5Domain : Set (Fin 5 → ℝ) := {x | 0 < x 3}

theorem wp5Domain_def : wp5Domain = {x : Fin 5 → ℝ | 0 < x 3} := by rfl
@[simp, grind =] theorem mem_wp5Domain_iff {x : Fin 5 → ℝ} : x ∈ wp5Domain ↔ 0 < x 3 := by rfl
theorem mem_wp5Domain_mk {t φ ψ ρ z : ℝ} :
    mkWp5Pt t φ ψ ρ z ∈ wp5Domain ↔ 0 < ρ := by simp [mem_wp5Domain_iff]

/-- `wp5Domain` is an open subset of `Fin 5 → ℝ`. -/
theorem isOpen_wp5Domain : IsOpen wp5Domain := isOpen_Ioi.preimage (continuous_apply 3)

/-- `wp5Domain` is convex. -/
theorem convex_wp5Domain : Convex ℝ wp5Domain :=
  fun _ hx _ hy _ _ ha hb hab ↦ convex_Ioi (0 : ℝ) hx hy ha hb hab

/-- Explicit witness point $(0, 0, 0, 1, 0)$ in `wp5Domain`. -/
theorem mem_wp5Domain_witness : mkWp5Pt 0 0 0 1 0 ∈ wp5Domain := by simp

/-- `wp5Domain` is nonempty. -/
theorem nonempty_wp5Domain : wp5Domain.Nonempty := ⟨mkWp5Pt 0 0 0 1 0, mem_wp5Domain_witness⟩

/-- `wp5Domain` is connected. -/
theorem isConnected_wp5Domain : IsConnected wp5Domain :=
  ⟨nonempty_wp5Domain, convex_wp5Domain.isPreconnected⟩

theorem zero_notMem_wp5Domain : (0 : Fin 5 → ℝ) ∉ wp5Domain := by simp

end CoordinatesAndDomains

section MetricAndSignature

variable (u v α : ℝ × ℝ → ℝ) (x : Fin 5 → ℝ)

/-- Diagonal coordinate matrix of the 5D bi-axisymmetric Weyl–Papapetrou metric
$g = -e^{-u-v} \rho^2\,dt^2 + e^u\,d\phi^2 + e^v\,d\psi^2 + e^{2\alpha}(d\rho^2 + dz^2)$. -/
noncomputable def wp5Metric : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal
    ![-Real.exp (-u (x 3, x 4) - v (x 3, x 4)) * (x 3) ^ 2, Real.exp (u (x 3, x 4)),
      Real.exp (v (x 3, x 4)), Real.exp (2 * α (x 3, x 4)), Real.exp (2 * α (x 3, x 4))]

theorem wp5Metric_def :
    wp5Metric u v α x = Matrix.diagonal
      ![-Real.exp (-u (x 3, x 4) - v (x 3, x 4)) * (x 3) ^ 2, Real.exp (u (x 3, x 4)),
        Real.exp (v (x 3, x 4)), Real.exp (2 * α (x 3, x 4)), Real.exp (2 * α (x 3, x 4))] := by rfl

@[simp, grind =] theorem wp5Metric_00 :
    wp5Metric u v α x 0 0 = -Real.exp (-u (x 3, x 4) - v (x 3, x 4)) * (x 3) ^ 2 := by rfl
@[simp, grind =] theorem wp5Metric_11 : wp5Metric u v α x 1 1 = Real.exp (u (x 3, x 4)) := by rfl
@[simp, grind =] theorem wp5Metric_22 : wp5Metric u v α x 2 2 = Real.exp (v (x 3, x 4)) := by rfl
@[simp, grind =] theorem wp5Metric_33 :
    wp5Metric u v α x 3 3 = Real.exp (2 * α (x 3, x 4)) := by rfl
@[simp, grind =] theorem wp5Metric_44 :
    wp5Metric u v α x 4 4 = Real.exp (2 * α (x 3, x 4)) := by rfl
theorem wp5Metric_apply_of_ne {i j : Fin 5} (h : i ≠ j) : wp5Metric u v α x i j = 0 :=
  Matrix.diagonal_apply_ne _ h

/-- Symmetry of the 5D Weyl–Papapetrou metric matrix. -/
theorem isSymm_wp5Metric : (wp5Metric u v α x).IsSymm := Matrix.isSymm_diagonal _

/-- Rewritten lapse identity $-e^{-u-v}\rho^2 = -e^{-U}$ when $U = u + v - 2 \log \rho$ for
$\rho > 0$. -/
theorem neg_exp_neg_add_mul_sq_eq_neg_exp_neg_U {uVal vVal ρ : ℝ} (hρ : 0 < ρ) :
    -Real.exp (-uVal - vVal) * ρ ^ 2 = -Real.exp (-(uVal + vVal - 2 * Real.log ρ)) := by
  have hlog : Real.exp (2 * Real.log ρ) = ρ ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hρ, sq]
  rw [show -(uVal + vVal - 2 * Real.log ρ) = (-uVal - vVal) + 2 * Real.log ρ by ring,
    Real.exp_add, hlog, neg_mul]

/-- In terms of $U(\rho, z) = u(\rho, z) + v(\rho, z) - 2 \log \rho$, the $(0, 0)$ component of
`wp5Metric` on `wp5Domain` equals $-e^{-U(\rho, z)}$. -/
theorem wp5Metric_00_eq_neg_exp_neg_U {U : ℝ × ℝ → ℝ} {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain)
    (hU : U (x 3, x 4) = u (x 3, x 4) + v (x 3, x 4) - 2 * Real.log (x 3)) :
    wp5Metric u v α x 0 0 = -Real.exp (-U (x 3, x 4)) := by
  rw [wp5Metric_00, hU, neg_exp_neg_add_mul_sq_eq_neg_exp_neg_U hx]

/-- Inverse coordinate matrix $g^{\mu\nu}$ of `wp5Metric u v α x` on `wp5Domain`. -/
noncomputable def wp5InvMetric : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal
    ![-Real.exp (u (x 3, x 4) + v (x 3, x 4)) / (x 3) ^ 2, Real.exp (-u (x 3, x 4)),
      Real.exp (-v (x 3, x 4)), Real.exp (-2 * α (x 3, x 4)), Real.exp (-2 * α (x 3, x 4))]

theorem wp5InvMetric_def :
    wp5InvMetric u v α x = Matrix.diagonal
      ![-Real.exp (u (x 3, x 4) + v (x 3, x 4)) / (x 3) ^ 2, Real.exp (-u (x 3, x 4)),
        Real.exp (-v (x 3, x 4)), Real.exp (-2 * α (x 3, x 4)),
        Real.exp (-2 * α (x 3, x 4))] := by rfl

@[simp, grind =] theorem wp5InvMetric_00 :
    wp5InvMetric u v α x 0 0 = -Real.exp (u (x 3, x 4) + v (x 3, x 4)) / (x 3) ^ 2 := by rfl
@[simp, grind =] theorem wp5InvMetric_11 :
    wp5InvMetric u v α x 1 1 = Real.exp (-u (x 3, x 4)) := by rfl
@[simp, grind =] theorem wp5InvMetric_22 :
    wp5InvMetric u v α x 2 2 = Real.exp (-v (x 3, x 4)) := by rfl
@[simp, grind =] theorem wp5InvMetric_33 :
    wp5InvMetric u v α x 3 3 = Real.exp (-2 * α (x 3, x 4)) := by rfl
@[simp, grind =] theorem wp5InvMetric_44 :
    wp5InvMetric u v α x 4 4 = Real.exp (-2 * α (x 3, x 4)) := by rfl
theorem wp5InvMetric_apply_of_ne {i j : Fin 5} (h : i ≠ j) : wp5InvMetric u v α x i j = 0 :=
  Matrix.diagonal_apply_ne _ h

/-- Symmetry of the inverse metric matrix `wp5InvMetric`. -/
theorem isSymm_wp5InvMetric : (wp5InvMetric u v α x).IsSymm := Matrix.isSymm_diagonal _

/-- Exact determinant of `wp5Metric u v α x`: $\det g = -\rho^2 e^{4\alpha}$, independent of $u$
and $v$. -/
theorem det_wp5Metric :
    (wp5Metric u v α x).det = -(x 3) ^ 2 * Real.exp (4 * α (x 3, x 4)) := by
  rw [wp5Metric_def, Matrix.det_diagonal, Fin.prod_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc -Real.exp (-u (x 3, x 4) - v (x 3, x 4)) * (x 3) ^ 2 * Real.exp (u (x 3, x 4)) *
        Real.exp (v (x 3, x 4)) * Real.exp (2 * α (x 3, x 4)) * Real.exp (2 * α (x 3, x 4))
      = -(x 3) ^ 2 * (Real.exp (-u (x 3, x 4) - v (x 3, x 4)) * Real.exp (u (x 3, x 4)) *
          Real.exp (v (x 3, x 4)) * Real.exp (2 * α (x 3, x 4)) *
          Real.exp (2 * α (x 3, x 4))) := by ring
    _ = -(x 3) ^ 2 * Real.exp ((-u (x 3, x 4) - v (x 3, x 4)) + u (x 3, x 4) + v (x 3, x 4) +
          2 * α (x 3, x 4) + 2 * α (x 3, x 4)) := by simp only [← Real.exp_add]
    _ = -(x 3) ^ 2 * Real.exp (4 * α (x 3, x 4)) := by ring_nf

/-- On `wp5Domain`, `det (wp5Metric u v α x)` is strictly negative (`¬ 0 ≤ det`). -/
theorem det_wp5Metric_not_nonneg {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain) :
    ¬ 0 ≤ (wp5Metric u v α x).det := by
  rw [det_wp5Metric]; linarith [mul_pos (sq_pos_of_pos hx) (Real.exp_pos (4 * α (x 3, x 4)))]

theorem det_wp5Metric_ne_zero {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain) :
    (wp5Metric u v α x).det ≠ 0 := ne_of_lt (not_le.mp (det_wp5Metric_not_nonneg u v α hx))

/-- Right inverse identity $g \cdot g^{-1} = I_5$ on `wp5Domain`. -/
theorem wp5Metric_mul_wp5InvMetric {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain) :
    wp5Metric u v α x * wp5InvMetric u v α x = 1 := by
  have hρ : (x 3) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hx)
  rw [wp5Metric_def, wp5InvMetric_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; fin_cases i <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk]
  · calc -Real.exp (-u (x 3, x 4) - v (x 3, x 4)) * (x 3) ^ 2 *
          (-Real.exp (u (x 3, x 4) + v (x 3, x 4)) / (x 3) ^ 2)
        = Real.exp (-u (x 3, x 4) - v (x 3, x 4)) * Real.exp (u (x 3, x 4) + v (x 3, x 4)) *
            ((x 3) ^ 2 / (x 3) ^ 2) := by ring
      _ = 1 := by rw [← Real.exp_add, div_self hρ]; ring_nf; simp
  · rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · rw [← Real.exp_add]; ring_nf; simp
  · rw [← Real.exp_add]; ring_nf; simp

/-- Left inverse identity $g^{-1} \cdot g = I_5$ on `wp5Domain`. -/
theorem wp5InvMetric_mul_wp5Metric {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain) :
    wp5InvMetric u v α x * wp5Metric u v α x = 1 := by
  have h := congrArg Matrix.transpose (wp5Metric_mul_wp5InvMetric u v α hx)
  rwa [Matrix.transpose_mul, Matrix.transpose_one, (isSymm_wp5InvMetric u v α x).eq,
    (isSymm_wp5Metric u v α x).eq] at h

/-- Symmetric bilinear pairing $g_x(\xi, \eta) = \xi \cdot (g_x \eta)$. -/
noncomputable def wp5Bilin (ξ η : Fin 5 → ℝ) : ℝ := ξ ⬝ᵥ (wp5Metric u v α x *ᵥ η)
theorem wp5Bilin_def (ξ η : Fin 5 → ℝ) :
    wp5Bilin u v α x ξ η = ξ ⬝ᵥ (wp5Metric u v α x *ᵥ η) := by rfl

/-- Bundled `LinearMap.BilinForm` associated to `wp5Metric u v α x`. -/
noncomputable def wp5BilinForm : LinearMap.BilinForm ℝ (Fin 5 → ℝ) :=
  Matrix.toBilin' (wp5Metric u v α x)
theorem wp5BilinForm_def : wp5BilinForm u v α x = Matrix.toBilin' (wp5Metric u v α x) := by rfl
@[simp, grind =] theorem wp5BilinForm_apply (ξ η : Fin 5 → ℝ) :
    wp5BilinForm u v α x ξ η = wp5Bilin u v α x ξ η := by
  rw [wp5BilinForm_def, Matrix.toBilin'_apply', wp5Bilin_def]

/-- Explicit coordinate expansion of `wp5Bilin u v α x ξ η`. -/
theorem wp5Bilin_eq (ξ η : Fin 5 → ℝ) :
    wp5Bilin u v α x ξ η =
      -Real.exp (-u (x 3, x 4) - v (x 3, x 4)) * (x 3) ^ 2 * (ξ 0 * η 0) +
        Real.exp (u (x 3, x 4)) * (ξ 1 * η 1) + Real.exp (v (x 3, x 4)) * (ξ 2 * η 2) +
        Real.exp (2 * α (x 3, x 4)) * (ξ 3 * η 3 + ξ 4 * η 4) := by
  simp [wp5Bilin_def, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_five, wp5Metric_def]; ring

theorem wp5Bilin_comm (ξ η : Fin 5 → ℝ) : wp5Bilin u v α x ξ η = wp5Bilin u v α x η ξ := by
  rw [wp5Bilin_eq, wp5Bilin_eq]; ring

/-- Nondegeneracy of matrix-vector multiplication by `wp5Metric u v α x` on `wp5Domain`. -/
theorem wp5Metric_mulVec_eq_zero_iff {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain) (ξ : Fin 5 → ℝ) :
    wp5Metric u v α x *ᵥ ξ = 0 ↔ ξ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hmul : wp5InvMetric u v α x *ᵥ (wp5Metric u v α x *ᵥ ξ) = 0 := by simp [h]
  rwa [Matrix.mulVec_mulVec, wp5InvMetric_mul_wp5Metric u v α hx, Matrix.one_mulVec] at hmul

/-- Nondegeneracy of `wp5Bilin` on `wp5Domain`. -/
theorem wp5Bilin_eq_zero_of_forall {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain) {ξ : Fin 5 → ℝ}
    (hξ : ∀ η, wp5Bilin u v α x ξ η = 0) : ξ = 0 := by
  refine (wp5Metric_mulVec_eq_zero_iff u v α hx ξ).mp (funext fun i ↦ ?_)
  have hi := hξ (Pi.single i 1); rw [wp5Bilin_comm] at hi
  simpa [wp5Bilin_def, dotProduct_single] using hi

/-- Quadratic form $g_x(\xi, \xi) = \xi \cdot (g_x \xi)$ of the 5D Weyl–Papapetrou metric. -/
noncomputable def wp5Quad (ξ : Fin 5 → ℝ) : ℝ := ξ ⬝ᵥ (wp5Metric u v α x *ᵥ ξ)
theorem wp5Quad_def (ξ : Fin 5 → ℝ) : wp5Quad u v α x ξ = ξ ⬝ᵥ (wp5Metric u v α x *ᵥ ξ) := by rfl
theorem wp5Quad_eq_wp5Bilin (ξ : Fin 5 → ℝ) : wp5Quad u v α x ξ = wp5Bilin u v α x ξ ξ := by rfl

/-- Explicit coordinate expansion of `wp5Quad u v α x ξ`. -/
theorem wp5Quad_eq (ξ : Fin 5 → ℝ) :
    wp5Quad u v α x ξ =
      -Real.exp (-u (x 3, x 4) - v (x 3, x 4)) * (x 3) ^ 2 * ξ 0 ^ 2 +
        Real.exp (u (x 3, x 4)) * ξ 1 ^ 2 + Real.exp (v (x 3, x 4)) * ξ 2 ^ 2 +
        Real.exp (2 * α (x 3, x 4)) * (ξ 3 ^ 2 + ξ 4 ^ 2) := by
  rw [wp5Quad_eq_wp5Bilin, wp5Bilin_eq]; ring

/-- Explicit `wp5Metric`-orthonormal Lorentzian frame at $x$ with signature $(-, +, +, +, +)$. -/
noncomputable def wp5LorentzFrame : Fin 5 → Fin 5 → ℝ
  | 0 => ![Real.exp ((u (x 3, x 4) + v (x 3, x 4)) / 2) / x 3, 0, 0, 0, 0]
  | 1 => ![0, Real.exp (-u (x 3, x 4) / 2), 0, 0, 0]
  | 2 => ![0, 0, Real.exp (-v (x 3, x 4) / 2), 0, 0]
  | 3 => ![0, 0, 0, Real.exp (-α (x 3, x 4)), 0]
  | 4 => ![0, 0, 0, 0, Real.exp (-α (x 3, x 4))]

/-- Matrix whose rows are the five Lorentzian frame vectors `wp5LorentzFrame u v α x`. -/
noncomputable def wp5LorentzFrameMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of (wp5LorentzFrame u v α x)
theorem wp5LorentzFrameMatrix_def :
    wp5LorentzFrameMatrix u v α x = Matrix.of (wp5LorentzFrame u v α x) := by rfl

/-- Gram pairing of the Lorentzian frame vectors `wp5LorentzFrame`: $g(e_i, e_j) = \eta_{ij}$. -/
theorem wp5Bilin_wp5LorentzFrame {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain) (i j : Fin 5) :
    wp5Bilin u v α x (wp5LorentzFrame u v α x i) (wp5LorentzFrame u v α x j) =
      Matrix.diagonal ![-1, 1, 1, 1, 1] i j := by
  have hρ : x 3 ≠ 0 := ne_of_gt hx
  fin_cases i <;> fin_cases j <;>
    simp only [wp5Bilin_eq, wp5LorentzFrame, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
  · calc -Real.exp (-u (x 3, x 4) - v (x 3, x 4)) * (x 3) ^ 2 *
          (Real.exp ((u (x 3, x 4) + v (x 3, x 4)) / 2) / x 3 *
            (Real.exp ((u (x 3, x 4) + v (x 3, x 4)) / 2) / x 3))
        = -(Real.exp (-u (x 3, x 4) - v (x 3, x 4)) *
            Real.exp ((u (x 3, x 4) + v (x 3, x 4)) / 2) *
            Real.exp ((u (x 3, x 4) + v (x 3, x 4)) / 2)) * ((x 3) ^ 2 / (x 3) ^ 2) := by ring
      _ = -1 := by rw [← Real.exp_add, ← Real.exp_add, div_self (pow_ne_zero 2 hρ)]; ring_nf; simp
  · rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf; simp
  · rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf; simp
  · rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf; simp
  · rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf; simp

/-- Congruence diagonalization $E g E^{\mathsf{T}} = \mathrm{diag}(-1, 1, 1, 1, 1)$ establishing
Lorentzian signature $(1, 4)$ on `wp5Domain`. -/
theorem wp5LorentzFrameMatrix_mul_wp5Metric_mul_transpose {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain) :
    wp5LorentzFrameMatrix u v α x * wp5Metric u v α x * (wp5LorentzFrameMatrix u v α x)ᵀ =
      Matrix.diagonal ![-1, 1, 1, 1, 1] := by
  ext i j; rw [← wp5Bilin_wp5LorentzFrame u v α hx i j, wp5Bilin_def]
  simp only [wp5LorentzFrameMatrix_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Fin.sum_univ_five]; ring

/-- Linear independence of `wp5LorentzFrame u v α x` on `wp5Domain`. -/
theorem linearIndependent_wp5LorentzFrame {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain) :
    LinearIndependent ℝ (wp5LorentzFrame u v α x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hzero : wp5BilinForm u v α x (∑ j, c j • wp5LorentzFrame u v α x j)
      (wp5LorentzFrame u v α x i) = 0 := by simp [hc]
  have hsum : ∑ j, c j * wp5Bilin u v α x (wp5LorentzFrame u v α x j)
      (wp5LorentzFrame u v α x i) = 0 := by
    simpa [map_sum, map_smul, LinearMap.sum_apply, wp5BilinForm_apply] using hzero
  simp only [wp5Bilin_wp5LorentzFrame u v α hx, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  fin_cases i <;> simpa using hsum

/-- On `wp5Domain`, `wp5Metric u v α x` admits a linearly independent frame with Gram matrix
$\mathrm{diag}(-1, 1, 1, 1, 1)$. -/
theorem exists_lorentz_basis_wp5Quad {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain) :
    ∃ e : Fin 5 → Fin 5 → ℝ, LinearIndependent ℝ e ∧
      Matrix.of (fun i j ↦ wp5Bilin u v α x (e i) (e j)) = Matrix.diagonal ![-1, 1, 1, 1, 1] :=
  ⟨wp5LorentzFrame u v α x, linearIndependent_wp5LorentzFrame u v α hx, by
    ext i j; exact wp5Bilin_wp5LorentzFrame u v α hx i j⟩

/-- Static timelike Killing generator $\partial_t = (1, 0, 0, 0, 0)$. -/
def wp5KillingT : Fin 5 → ℝ := ![1, 0, 0, 0, 0]
/-- First rotational $U(1)$ Killing generator $\partial_\phi = (0, 1, 0, 0, 0)$ (rod structure
$(1, 0)$). -/
def wp5KillingPhi : Fin 5 → ℝ := ![0, 1, 0, 0, 0]
/-- Second rotational $U(1)$ Killing generator $\partial_\psi = (0, 0, 1, 0, 0)$ (rod structure
$(0, 1)$). -/
def wp5KillingPsi : Fin 5 → ℝ := ![0, 0, 1, 0, 0]

@[simp, grind =] theorem wp5Bilin_wp5KillingT_wp5KillingPhi :
    wp5Bilin u v α x wp5KillingT wp5KillingPhi = 0 := by
  simp [wp5Bilin_eq, wp5KillingT, wp5KillingPhi]
@[simp, grind =] theorem wp5Bilin_wp5KillingT_wp5KillingPsi :
    wp5Bilin u v α x wp5KillingT wp5KillingPsi = 0 := by
  simp [wp5Bilin_eq, wp5KillingT, wp5KillingPsi]
@[simp, grind =] theorem wp5Bilin_wp5KillingPhi_wp5KillingPsi :
    wp5Bilin u v α x wp5KillingPhi wp5KillingPsi = 0 := by
  simp [wp5Bilin_eq, wp5KillingPhi, wp5KillingPsi]
@[simp, grind =] theorem wp5Quad_wp5KillingT :
    wp5Quad u v α x wp5KillingT = -Real.exp (-u (x 3, x 4) - v (x 3, x 4)) * (x 3) ^ 2 := by
  simp [wp5Quad_eq, wp5KillingT]
@[simp, grind =] theorem wp5Quad_wp5KillingPhi :
    wp5Quad u v α x wp5KillingPhi = Real.exp (u (x 3, x 4)) := by simp [wp5Quad_eq, wp5KillingPhi]
@[simp, grind =] theorem wp5Quad_wp5KillingPsi :
    wp5Quad u v α x wp5KillingPsi = Real.exp (v (x 3, x 4)) := by simp [wp5Quad_eq, wp5KillingPsi]

/-- On `wp5Domain`, the static Killing generator $\partial_t$ is strictly timelike. -/
theorem wp5Quad_wp5KillingT_lt_zero {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain) :
    wp5Quad u v α x wp5KillingT < 0 := by
  rw [wp5Quad_wp5KillingT]
  linarith [mul_pos (Real.exp_pos (-u (x 3, x 4) - v (x 3, x 4))) (sq_pos_of_pos hx)]

/-- The rotational Killing generator $\partial_\phi$ is strictly spacelike. -/
theorem wp5Quad_wp5KillingPhi_pos : 0 < wp5Quad u v α x wp5KillingPhi := by
  rw [wp5Quad_wp5KillingPhi]; exact Real.exp_pos _

/-- The rotational Killing generator $\partial_\psi$ is strictly spacelike. -/
theorem wp5Quad_wp5KillingPsi_pos : 0 < wp5Quad u v α x wp5KillingPsi := by
  rw [wp5Quad_wp5KillingPsi]; exact Real.exp_pos _

/-- Exact Hodge-star metric weight cancellation $\sqrt{-\det g}\,(-g^{00})\,g^{33}\,e^{-U} = \rho$
on `wp5Domain` when $U(\rho, z) = u(\rho, z) + v(\rho, z) - 2 \log \rho$. -/
theorem sqrt_abs_det_wp5Metric_mul_inv_mul_exp_neg_U {U : ℝ × ℝ → ℝ} {x : Fin 5 → ℝ}
    (hx : x ∈ wp5Domain)
    (hU : U (x 3, x 4) = u (x 3, x 4) + v (x 3, x 4) - 2 * Real.log (x 3)) :
    Real.sqrt (-(wp5Metric u v α x).det) * (-wp5InvMetric u v α x 0 0) *
        wp5InvMetric u v α x 3 3 * Real.exp (-U (x 3, x 4)) = x 3 := by
  have hρ : 0 < x 3 := hx
  have hρ_ne : (x 3) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hρ)
  have hsqrt : Real.sqrt (-(wp5Metric u v α x).det) = x 3 * Real.exp (2 * α (x 3, x 4)) := by
    rw [det_wp5Metric, neg_mul, neg_neg,
      show (x 3) ^ 2 * Real.exp (4 * α (x 3, x 4)) =
        (x 3 * Real.exp (2 * α (x 3, x 4))) ^ 2 by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf,
      Real.sqrt_sq (mul_nonneg (le_of_lt hρ) (le_of_lt (Real.exp_pos _)))]
  have hexpU : Real.exp (-U (x 3, x 4)) =
      Real.exp (-u (x 3, x 4) - v (x 3, x 4)) * (x 3) ^ 2 := by
    have h := neg_exp_neg_add_mul_sq_eq_neg_exp_neg_U (uVal := u (x 3, x 4))
      (vVal := v (x 3, x 4)) hρ
    rw [← hU] at h; linarith
  rw [hsqrt, wp5InvMetric_00, wp5InvMetric_33, hexpU]
  calc x 3 * Real.exp (2 * α (x 3, x 4)) *
        (-(-Real.exp (u (x 3, x 4) + v (x 3, x 4)) / (x 3) ^ 2)) *
        Real.exp (-2 * α (x 3, x 4)) * (Real.exp (-u (x 3, x 4) - v (x 3, x 4)) * (x 3) ^ 2)
      = x 3 * (Real.exp (2 * α (x 3, x 4)) * Real.exp (-2 * α (x 3, x 4))) *
          (Real.exp (u (x 3, x 4) + v (x 3, x 4)) * Real.exp (-u (x 3, x 4) - v (x 3, x 4))) *
          ((x 3) ^ 2 / (x 3) ^ 2) := by ring
    _ = x 3 := by rw [← Real.exp_add, ← Real.exp_add, div_self hρ_ne]; ring_nf; simp

end MetricAndSignature

/-! ### 2. 5D Quadrature Equations and Integrability on the Meridional Half-Plane -/

section QuadratureIntegrability

/-- Right-hand side $P_5(u, v)$ of the radial $\alpha_\rho$ quadrature equation:
$\frac{\rho}{4}\left(u_\rho^2 - u_z^2 + v_\rho^2 - v_z^2 + u_\rho v_\rho - u_z v_z -
\frac{2}{\rho}(u_\rho + v_\rho)\right)$. -/
noncomputable def wp5AlphaRhoRhs (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 / 4) * (partialRho u p ^ 2 - partialZ u p ^ 2 +
    partialRho v p ^ 2 - partialZ v p ^ 2 +
    partialRho u p * partialRho v p - partialZ u p * partialZ v p -
    (2 / p.1) * (partialRho u p + partialRho v p))

theorem wp5AlphaRhoRhs_def (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wp5AlphaRhoRhs u v p =
      (p.1 / 4) * (partialRho u p ^ 2 - partialZ u p ^ 2 +
        partialRho v p ^ 2 - partialZ v p ^ 2 +
        partialRho u p * partialRho v p - partialZ u p * partialZ v p -
        (2 / p.1) * (partialRho u p + partialRho v p)) := by rfl

/-- Right-hand side $Q_5(u, v)$ of the axial $\alpha_z$ quadrature equation:
$\frac{\rho}{4}\left(2 u_\rho u_z + 2 v_\rho v_z + u_\rho v_z + u_z v_\rho -
\frac{2}{\rho}(u_z + v_z)\right)$. -/
noncomputable def wp5AlphaZRhs (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 / 4) * (2 * partialRho u p * partialZ u p +
    2 * partialRho v p * partialZ v p +
    partialRho u p * partialZ v p + partialZ u p * partialRho v p -
    (2 / p.1) * (partialZ u p + partialZ v p))

theorem wp5AlphaZRhs_def (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wp5AlphaZRhs u v p =
      (p.1 / 4) * (2 * partialRho u p * partialZ u p +
        2 * partialRho v p * partialZ v p +
        partialRho u p * partialZ v p + partialZ u p * partialRho v p -
        (2 / p.1) * (partialZ u p + partialZ v p)) := by rfl

/-- Exchange symmetry $P_5(u, v) = P_5(v, u)$ of the radial quadrature right-hand side. -/
theorem wp5AlphaRhoRhs_comm (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wp5AlphaRhoRhs u v p = wp5AlphaRhoRhs v u p := by
  rw [wp5AlphaRhoRhs_def, wp5AlphaRhoRhs_def]; ring

/-- Exchange symmetry $Q_5(u, v) = Q_5(v, u)$ of the axial quadrature right-hand side. -/
theorem wp5AlphaZRhs_comm (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wp5AlphaZRhs u v p = wp5AlphaZRhs v u p := by
  rw [wp5AlphaZRhs_def, wp5AlphaZRhs_def]; ring

private theorem hasDerivAt_pRho_rho {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    HasDerivAt (fun r ↦ partialRho f (r, p.2)) (partialRho (partialRho f) p) p.1 :=
  hasDerivAt_partialRho_slice
    ((contDiffAt_partialRho hf (by norm_num)).differentiableAt one_ne_zero)

private theorem hasDerivAt_pRho_z {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    HasDerivAt (fun z ↦ partialRho f (p.1, z)) (partialZ (partialRho f) p) p.2 :=
  hasDerivAt_partialZ_slice
    ((contDiffAt_partialRho hf (by norm_num)).differentiableAt one_ne_zero)

private theorem hasDerivAt_pZ_rho {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    HasDerivAt (fun r ↦ partialZ f (r, p.2)) (partialRho (partialZ f) p) p.1 :=
  hasDerivAt_partialRho_slice
    ((contDiffAt_partialZ hf (by norm_num)).differentiableAt one_ne_zero)

private theorem hasDerivAt_pZ_z {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    HasDerivAt (fun z ↦ partialZ f (p.1, z)) (partialZ (partialZ f) p) p.2 :=
  hasDerivAt_partialZ_slice
    ((contDiffAt_partialZ hf (by norm_num)).differentiableAt one_ne_zero)

/-- Exact 5D quadrature integrability identity: for $C^2$ functions $u, v$ at $p = (\rho, z)$ with
$\rho \neq 0$,
$\partial_z P_5(u, v) - \partial_\rho Q_5(u, v) =
-\frac{\rho}{4}\left((2 u_z + v_z)\,\Delta_{\mathrm{ax}} u +
(2 v_z + u_z)\,\Delta_{\mathrm{ax}} v\right)$. -/
theorem partialZ_wp5AlphaRhoRhs_sub_partialRho_wp5AlphaZRhs
    {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 ≠ 0)
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    partialZ (wp5AlphaRhoRhs u v) p - partialRho (wp5AlphaZRhs u v) p =
      -(p.1 / 4) * ((2 * partialZ u p + partialZ v p) * axisymmetricLaplacian u p +
        (2 * partialZ v p + partialZ u p) * axisymmetricLaplacian v p) := by
  have hur_z := hasDerivAt_pRho_z hu; have huz_z := hasDerivAt_pZ_z hu
  have hvr_z := hasDerivAt_pRho_z hv; have hvz_z := hasDerivAt_pZ_z hv
  have hP_z : HasDerivAt (fun z ↦ wp5AlphaRhoRhs u v (p.1, z)) _ p.2 :=
    (((((((((hur_z.fun_mul hur_z).fun_sub (huz_z.fun_mul huz_z)).fun_add
      (hvr_z.fun_mul hvr_z)).fun_sub (hvz_z.fun_mul hvz_z)).fun_add
      (hur_z.fun_mul hvr_z)).fun_sub (huz_z.fun_mul hvz_z)).fun_sub
      ((hur_z.fun_add hvr_z).const_mul (2 / p.1))).const_mul (p.1 / 4)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by dsimp only; rw [wp5AlphaRhoRhs_def]; ring))
  have hur_r := hasDerivAt_pRho_rho hu; have huz_r := hasDerivAt_pZ_rho hu
  have hvr_r := hasDerivAt_pRho_rho hv; have hvz_r := hasDerivAt_pZ_rho hv
  have hr : HasDerivAt (fun r : ℝ ↦ r / 4) (1 / 4) p.1 := by
    simpa using (hasDerivAt_id p.1).div_const (4 : ℝ)
  have hQ_r : HasDerivAt (fun r ↦ wp5AlphaZRhs u v (r, p.2)) _ p.1 :=
    (((hr.fun_mul (((((hur_r.fun_mul huz_r).const_mul 2).fun_add
      ((hvr_r.fun_mul hvz_r).const_mul 2)).fun_add (hur_r.fun_mul hvz_r)).fun_add
      (huz_r.fun_mul hvr_r))).fun_sub ((huz_r.fun_add hvz_r).const_mul
      (1 / 2))).congr_of_eventuallyEq (by
        filter_upwards [isOpen_ne.mem_nhds hp] with r hr_ne
        rw [wp5AlphaZRhs_def]; field_simp [hr_ne]; ring))
  rw [partialZ_def (wp5AlphaRhoRhs u v), hP_z.deriv, partialRho_def (wp5AlphaZRhs u v), hQ_r.deriv]
  simp only [Prod.mk.eta]
  rw [partialRho_partialZ_comm hu, partialRho_partialZ_comm hv,
    axisymmetricLaplacian_def, axisymmetricLaplacian_def]
  field_simp [hp]; ring

/-- When $u$ and $v$ are $C^2$ and axisymmetric harmonic ($\Delta_{\mathrm{ax}} u = 0$ and
$\Delta_{\mathrm{ax}} v = 0$) at $p = (\rho, z)$ with $\rho \neq 0$, the compatibility equation
$\partial_z P_5(u, v) = \partial_\rho Q_5(u, v)$ holds at $p$. -/
theorem wp5Alpha_integrability_of_harmonic
    {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 ≠ 0)
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p)
    (hdu : axisymmetricLaplacian u p = 0) (hdv : axisymmetricLaplacian v p = 0) :
    partialZ (wp5AlphaRhoRhs u v) p = partialRho (wp5AlphaZRhs u v) p := by
  have h := partialZ_wp5AlphaRhoRhs_sub_partialRho_wp5AlphaZRhs hp hu hv
  rw [hdu, hdv] at h; linarith

/-- Planar divergence identity $\partial_\rho P_5(u, v) + \partial_z Q_5(u, v)$ for the 5D
quadrature right-hand sides at $p = (\rho, z)$ with $\rho \neq 0$. -/
theorem partialRho_wp5AlphaRhoRhs_add_partialZ_wp5AlphaZRhs
    {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 ≠ 0)
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    partialRho (wp5AlphaRhoRhs u v) p + partialZ (wp5AlphaZRhs u v) p =
      -(1 / 4) * (partialRho u p ^ 2 + partialZ u p ^ 2 +
          partialRho v p ^ 2 + partialZ v p ^ 2 +
          partialRho u p * partialRho v p + partialZ u p * partialZ v p) +
        (partialRho u p + partialRho v p) / (2 * p.1) +
        ((p.1 / 4) * (2 * partialRho u p + partialRho v p) - 1 / 2) *
          axisymmetricLaplacian u p +
        ((p.1 / 4) * (2 * partialRho v p + partialRho u p) - 1 / 2) *
          axisymmetricLaplacian v p := by
  have hur_r := hasDerivAt_pRho_rho hu; have huz_r := hasDerivAt_pZ_rho hu
  have hvr_r := hasDerivAt_pRho_rho hv; have hvz_r := hasDerivAt_pZ_rho hv
  have hr : HasDerivAt (fun r : ℝ ↦ r / 4) (1 / 4) p.1 := by
    simpa using (hasDerivAt_id p.1).div_const (4 : ℝ)
  have hP_r : HasDerivAt (fun r ↦ wp5AlphaRhoRhs u v (r, p.2)) _ p.1 :=
    (((hr.fun_mul ((((((hur_r.fun_mul hur_r).fun_sub (huz_r.fun_mul huz_r)).fun_add
      (hvr_r.fun_mul hvr_r)).fun_sub (hvz_r.fun_mul hvz_r)).fun_add
      (hur_r.fun_mul hvr_r)).fun_sub (huz_r.fun_mul hvz_r))).fun_sub
      ((hur_r.fun_add hvr_r).const_mul (1 / 2))).congr_of_eventuallyEq (by
        filter_upwards [isOpen_ne.mem_nhds hp] with r hr_ne
        rw [wp5AlphaRhoRhs_def]; field_simp [hr_ne]; ring))
  have hur_z := hasDerivAt_pRho_z hu; have huz_z := hasDerivAt_pZ_z hu
  have hvr_z := hasDerivAt_pRho_z hv; have hvz_z := hasDerivAt_pZ_z hv
  have hQ_z : HasDerivAt (fun z ↦ wp5AlphaZRhs u v (p.1, z)) _ p.2 :=
    ((((((((hur_z.fun_mul huz_z).const_mul 2).fun_add
      ((hvr_z.fun_mul hvz_z).const_mul 2)).fun_add (hur_z.fun_mul hvz_z)).fun_add
      (huz_z.fun_mul hvr_z)).fun_sub ((huz_z.fun_add hvz_z).const_mul (2 / p.1))).const_mul
      (p.1 / 4)).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        dsimp only; rw [wp5AlphaZRhs_def]; ring))
  rw [partialRho_def (wp5AlphaRhoRhs u v), hP_r.deriv, partialZ_def (wp5AlphaZRhs u v), hQ_z.deriv]
  simp only [Prod.mk.eta]
  rw [partialRho_partialZ_comm hu, partialRho_partialZ_comm hv,
    axisymmetricLaplacian_def, axisymmetricLaplacian_def]
  field_simp [hp]; ring

end QuadratureIntegrability

end Papers.arxiv_2105_13260
