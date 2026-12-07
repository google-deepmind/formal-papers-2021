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

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Papers.arxiv_2105_13260.QuadraturePrimitives

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# 4D Weyl–Papapetrou Spacetime Metric, Lorentzian Signature, and Hodge-Star Factor

Four-dimensional static axisymmetric Lorentzian metric in Weyl–Papapetrou coordinates
$(t, \phi, \rho, z) = (x_0, x_1, x_2, x_3)$ over `TauCeti.PDE.meridionalHalfPlane` ($\rho > 0$)
with line element
$$g = -e^{-u}\rho^2\,dt^2 + e^u\,d\phi^2 + e^{2\alpha}(d\rho^2 + dz^2),$$
its inverse, determinant, Lorentzian orthonormal frame certifying signature $(1, 3)$, static and
rotational Killing vectors, normalized $\bar{u}$ metric rewrite, and exact Hodge-star
metric-inverse cancellation.

## Main declarations

- **Coordinates & domain**: `mkWp4Pt`, `wp4Domain`, `mem_wp4Domain_iff`, `isOpen_wp4Domain`,
  `convex_wp4Domain`, `isConnected_wp4Domain`, `pair_mem_meridionalHalfPlane_iff`.
- **Metric, signature $(1, 3)$ & Killing vectors**: `wp4Metric`, `wp4InvMetric`, `wp4Metric_isSymm`,
  `det_wp4Metric`, `wp4Metric_mul_wp4InvMetric`, `wp4InvMetric_mul_wp4Metric`, `wp4Bilin`,
  `wp4BilinForm`, `wp4Quad`, `wp4LorentzFrame`, `wp4LorentzFrameMatrix`,
  `wp4LorentzFrameMatrix_mul_wp4Metric_mul_transpose`, `linearIndependent_wp4LorentzFrame`,
  `exists_lorentz_basis_wp4Quad`, `wp4KillingT`, `wp4KillingPhi`, `wp4Metric_eq_of_uBar`,
  `sqrt_abs_det_wp4Metric_mul_inv_mul_exp_neg_uBar`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 2 (``), ``: `wp4Metric`, `wp4InvMetric`, `det_wp4Metric`,
  `exists_lorentz_basis_wp4Quad`, `wp4KillingT`, `wp4KillingPhi`.
- Section 4.3 (``), ``: `wp4Metric_eq_of_uBar`,
  `sqrt_abs_det_wp4Metric_mul_inv_mul_exp_neg_uBar`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Topology
open Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

section CoordinatesAndDomains

/-- Construct a 4D Weyl–Papapetrou coordinate point $(t, \phi, \rho, z)$ in `Fin 4 → ℝ`. -/
def mkWp4Pt (t φ ρ z : ℝ) : Fin 4 → ℝ := ![t, φ, ρ, z]

theorem mkWp4Pt_def (t φ ρ z : ℝ) : mkWp4Pt t φ ρ z = ![t, φ, ρ, z] := by rfl
@[simp, grind =] theorem mkWp4Pt_zero (t φ ρ z : ℝ) : mkWp4Pt t φ ρ z 0 = t := by rfl
@[simp, grind =] theorem mkWp4Pt_one (t φ ρ z : ℝ) : mkWp4Pt t φ ρ z 1 = φ := by rfl
@[simp, grind =] theorem mkWp4Pt_two (t φ ρ z : ℝ) : mkWp4Pt t φ ρ z 2 = ρ := by rfl
@[simp, grind =] theorem mkWp4Pt_three (t φ ρ z : ℝ) : mkWp4Pt t φ ρ z 3 = z := by rfl
@[simp] theorem mkWp4Pt_eta (x : Fin 4 → ℝ) : mkWp4Pt (x 0) (x 1) (x 2) (x 3) = x := by
  ext i; fin_cases i <;> rfl

/-- Open 4D Weyl–Papapetrou coordinate domain $\{x \in \mathbb{R}^4 \mid x_2 > 0\}$. -/
def wp4Domain : Set (Fin 4 → ℝ) := {x | 0 < x 2}

theorem wp4Domain_def : wp4Domain = {x : Fin 4 → ℝ | 0 < x 2} := by rfl
@[simp, grind =] theorem mem_wp4Domain_iff {x : Fin 4 → ℝ} : x ∈ wp4Domain ↔ 0 < x 2 := by rfl
theorem mem_wp4Domain_mk {t φ ρ z : ℝ} :
    mkWp4Pt t φ ρ z ∈ wp4Domain ↔ 0 < ρ := by rfl

theorem isOpen_wp4Domain : IsOpen wp4Domain := isOpen_Ioi.preimage (continuous_apply 2)
theorem convex_wp4Domain : Convex ℝ wp4Domain :=
  fun _ hx _ hy _ _ ha hb hab ↦ convex_Ioi (0 : ℝ) hx hy ha hb hab
theorem mem_wp4Domain_witness : mkWp4Pt 0 0 1 0 ∈ wp4Domain := by simp
theorem nonempty_wp4Domain : wp4Domain.Nonempty := ⟨mkWp4Pt 0 0 1 0, mem_wp4Domain_witness⟩
theorem isConnected_wp4Domain : IsConnected wp4Domain :=
  ⟨nonempty_wp4Domain, convex_wp4Domain.isPreconnected⟩

theorem pair_mem_meridionalHalfPlane_iff {x : Fin 4 → ℝ} :
    (x 2, x 3) ∈ meridionalHalfPlane ↔ x ∈ wp4Domain := by
  rw [mem_meridionalHalfPlane_iff, mem_wp4Domain_iff]

end CoordinatesAndDomains

section MetricAndSignature

variable (u α : ℝ × ℝ → ℝ) (x : Fin 4 → ℝ)

/-- Coordinate matrix of the 4D Weyl–Papapetrou spacetime metric
$g = -e^{-u} \rho^2\,dt^2 + e^u\,d\phi^2 + e^{2\alpha}(d\rho^2 + dz^2)$ at $x = (t, \phi, \rho, z)$.
-/
noncomputable def wp4Metric : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-Real.exp (-u (x 2, x 3)) * (x 2) ^ 2, Real.exp (u (x 2, x 3)),
    Real.exp (2 * α (x 2, x 3)), Real.exp (2 * α (x 2, x 3))]

theorem wp4Metric_def :
    wp4Metric u α x = Matrix.diagonal ![-Real.exp (-u (x 2, x 3)) * (x 2) ^ 2,
      Real.exp (u (x 2, x 3)), Real.exp (2 * α (x 2, x 3)), Real.exp (2 * α (x 2, x 3))] := by rfl
@[simp, grind =] theorem wp4Metric_00 :
    wp4Metric u α x 0 0 = -Real.exp (-u (x 2, x 3)) * (x 2) ^ 2 := by rfl
@[simp, grind =] theorem wp4Metric_11 : wp4Metric u α x 1 1 = Real.exp (u (x 2, x 3)) := by rfl
@[simp, grind =] theorem wp4Metric_22 :
    wp4Metric u α x 2 2 = Real.exp (2 * α (x 2, x 3)) := by rfl
@[simp, grind =] theorem wp4Metric_33 :
    wp4Metric u α x 3 3 = Real.exp (2 * α (x 2, x 3)) := by rfl
theorem wp4Metric_apply_of_ne {μ ν : Fin 4} (h : μ ≠ ν) : wp4Metric u α x μ ν = 0 :=
  Matrix.diagonal_apply_ne _ h
theorem wp4Metric_isSymm : (wp4Metric u α x).IsSymm := Matrix.isSymm_diagonal _

/-- Inverse coordinate matrix $g^{\mu\nu}$ of `wp4Metric u α x`. -/
noncomputable def wp4InvMetric : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-Real.exp (u (x 2, x 3)) / (x 2) ^ 2, Real.exp (-u (x 2, x 3)),
    Real.exp (-2 * α (x 2, x 3)), Real.exp (-2 * α (x 2, x 3))]

theorem wp4InvMetric_def :
    wp4InvMetric u α x = Matrix.diagonal ![-Real.exp (u (x 2, x 3)) / (x 2) ^ 2,
      Real.exp (-u (x 2, x 3)), Real.exp (-2 * α (x 2, x 3)), Real.exp (-2 * α (x 2, x 3))] := by
  rfl
@[simp, grind =] theorem wp4InvMetric_00 :
    wp4InvMetric u α x 0 0 = -Real.exp (u (x 2, x 3)) / (x 2) ^ 2 := by rfl
@[simp, grind =] theorem wp4InvMetric_11 :
    wp4InvMetric u α x 1 1 = Real.exp (-u (x 2, x 3)) := by rfl
@[simp, grind =] theorem wp4InvMetric_22 :
    wp4InvMetric u α x 2 2 = Real.exp (-2 * α (x 2, x 3)) := by rfl
@[simp, grind =] theorem wp4InvMetric_33 :
    wp4InvMetric u α x 3 3 = Real.exp (-2 * α (x 2, x 3)) := by rfl
theorem wp4InvMetric_apply_of_ne {μ ν : Fin 4} (h : μ ≠ ν) : wp4InvMetric u α x μ ν = 0 :=
  Matrix.diagonal_apply_ne _ h
theorem wp4InvMetric_isSymm : (wp4InvMetric u α x).IsSymm := Matrix.isSymm_diagonal _

private theorem exp_neg_mul_exp (a : ℝ) : Real.exp (-a) * Real.exp a = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
private theorem exp_mul_exp_neg (a : ℝ) : Real.exp a * Real.exp (-a) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Exact determinant $\det g = -\rho^2 e^{4\alpha}$ of `wp4Metric u α x`. -/
theorem det_wp4Metric :
    (wp4Metric u α x).det = -(x 2) ^ 2 * Real.exp (4 * α (x 2, x 3)) := by
  rw [wp4Metric_def, Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc (-Real.exp (-u (x 2, x 3)) * x 2 ^ 2) * Real.exp (u (x 2, x 3)) *
        Real.exp (2 * α (x 2, x 3)) * Real.exp (2 * α (x 2, x 3))
      = -(x 2) ^ 2 * (Real.exp (-u (x 2, x 3)) * Real.exp (u (x 2, x 3))) *
          (Real.exp (2 * α (x 2, x 3)) * Real.exp (2 * α (x 2, x 3))) := by ring
    _ = -(x 2) ^ 2 * Real.exp (4 * α (x 2, x 3)) := by
        rw [exp_neg_mul_exp, mul_one, ← Real.exp_add]; ring_nf

theorem det_wp4Metric_neg {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain) :
    (wp4Metric u α x).det < 0 := by
  rw [det_wp4Metric]
  linarith [mul_pos (sq_pos_of_pos (mem_wp4Domain_iff.mp hx)) (Real.exp_pos (4 * α (x 2, x 3)))]

theorem det_wp4Metric_ne_zero {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain) :
    (wp4Metric u α x).det ≠ 0 := ne_of_lt (det_wp4Metric_neg u α hx)

/-- Right-inverse identity $g g^{-1} = I_4$ on `wp4Domain`. -/
theorem wp4Metric_mul_wp4InvMetric {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain) :
    wp4Metric u α x * wp4InvMetric u α x = 1 := by
  have hρ : x 2 ≠ 0 := ne_of_gt (mem_wp4Domain_iff.mp hx)
  rw [wp4Metric_def, wp4InvMetric_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; fin_cases i
  · change (-Real.exp (-u (x 2, x 3)) * x 2 ^ 2) * (-Real.exp (u (x 2, x 3)) / x 2 ^ 2) = 1
    calc (-Real.exp (-u (x 2, x 3)) * x 2 ^ 2) * (-Real.exp (u (x 2, x 3)) / x 2 ^ 2)
        = (Real.exp (-u (x 2, x 3)) * Real.exp (u (x 2, x 3))) * (x 2 ^ 2 / x 2 ^ 2) := by ring
      _ = 1 := by rw [exp_neg_mul_exp, div_self (pow_ne_zero 2 hρ), mul_one]
  · exact exp_mul_exp_neg (u (x 2, x 3))
  · change Real.exp (2 * α (x 2, x 3)) * Real.exp (-2 * α (x 2, x 3)) = 1
    rw [show -2 * α (x 2, x 3) = -(2 * α (x 2, x 3)) by ring, exp_mul_exp_neg]
  · change Real.exp (2 * α (x 2, x 3)) * Real.exp (-2 * α (x 2, x 3)) = 1
    rw [show -2 * α (x 2, x 3) = -(2 * α (x 2, x 3)) by ring, exp_mul_exp_neg]

/-- Left-inverse identity $g^{-1} g = I_4$ on `wp4Domain`. -/
theorem wp4InvMetric_mul_wp4Metric {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain) :
    wp4InvMetric u α x * wp4Metric u α x = 1 := by
  have h := congrArg Matrix.transpose (wp4Metric_mul_wp4InvMetric u α hx)
  rwa [Matrix.transpose_mul, Matrix.transpose_one, (wp4InvMetric_isSymm u α x).eq,
    (wp4Metric_isSymm u α x).eq] at h

/-- Symmetric bilinear pairing $g_x(v, w) = v \cdot (g(x) w)$. -/
noncomputable def wp4Bilin (v w : Fin 4 → ℝ) : ℝ := v ⬝ᵥ (wp4Metric u α x *ᵥ w)
theorem wp4Bilin_def (v w : Fin 4 → ℝ) : wp4Bilin u α x v w = v ⬝ᵥ (wp4Metric u α x *ᵥ w) := by rfl

/-- Bundled `LinearMap.BilinForm` associated to `wp4Metric u α x`. -/
noncomputable def wp4BilinForm : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  Matrix.toBilin' (wp4Metric u α x)
theorem wp4BilinForm_apply (v w : Fin 4 → ℝ) :
    wp4BilinForm u α x v w = wp4Bilin u α x v w := by
  rw [wp4BilinForm, Matrix.toBilin'_apply', wp4Bilin]

theorem wp4Bilin_eq (v w : Fin 4 → ℝ) :
    wp4Bilin u α x v w = -Real.exp (-u (x 2, x 3)) * (x 2) ^ 2 * (v 0 * w 0) +
      Real.exp (u (x 2, x 3)) * (v 1 * w 1) +
      Real.exp (2 * α (x 2, x 3)) * (v 2 * w 2 + v 3 * w 3) := by
  simp [wp4Bilin, dotProduct, Matrix.mulVec, Fin.sum_univ_four, wp4Metric]; ring

theorem wp4Bilin_comm (v w : Fin 4 → ℝ) : wp4Bilin u α x v w = wp4Bilin u α x w v := by
  rw [wp4Bilin_eq, wp4Bilin_eq]; ring

theorem wp4Metric_mulVec_eq_zero_iff {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain) (v : Fin 4 → ℝ) :
    wp4Metric u α x *ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hmul : wp4InvMetric u α x *ᵥ (wp4Metric u α x *ᵥ v) = 0 := by simp [h]
  rwa [Matrix.mulVec_mulVec, wp4InvMetric_mul_wp4Metric u α hx, Matrix.one_mulVec] at hmul

/-- Quadratic form $g_x(v, v)$ of the 4D Weyl–Papapetrou metric. -/
noncomputable def wp4Quad (v : Fin 4 → ℝ) : ℝ := v ⬝ᵥ (wp4Metric u α x *ᵥ v)
theorem wp4Quad_def (v : Fin 4 → ℝ) : wp4Quad u α x v = v ⬝ᵥ (wp4Metric u α x *ᵥ v) := by rfl
theorem wp4Quad_eq_wp4Bilin (v : Fin 4 → ℝ) : wp4Quad u α x v = wp4Bilin u α x v v := by rfl

theorem wp4Quad_eq (v : Fin 4 → ℝ) :
    wp4Quad u α x v = -Real.exp (-u (x 2, x 3)) * (x 2) ^ 2 * v 0 ^ 2 +
      Real.exp (u (x 2, x 3)) * v 1 ^ 2 + Real.exp (2 * α (x 2, x 3)) * (v 2 ^ 2 + v 3 ^ 2) := by
  rw [wp4Quad_eq_wp4Bilin, wp4Bilin_eq]; ring

/-- Explicit `wp4Metric`-orthonormal Lorentzian frame at $x$ with signature $(-, +, +, +)$. -/
noncomputable def wp4LorentzFrame : Fin 4 → Fin 4 → ℝ
  | 0 => ![Real.exp (u (x 2, x 3) / 2) / x 2, 0, 0, 0]
  | 1 => ![0, Real.exp (-u (x 2, x 3) / 2), 0, 0]
  | 2 => ![0, 0, Real.exp (-α (x 2, x 3)), 0]
  | 3 => ![0, 0, 0, Real.exp (-α (x 2, x 3))]

/-- Matrix whose rows are the four Lorentzian frame vectors `wp4LorentzFrame u α x`. -/
noncomputable def wp4LorentzFrameMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (wp4LorentzFrame u α x)

theorem wp4Bilin_wp4LorentzFrame {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain) (i j : Fin 4) :
    wp4Bilin u α x (wp4LorentzFrame u α x i) (wp4LorentzFrame u α x j) =
      Matrix.diagonal ![-1, 1, 1, 1] i j := by
  have hρ : x 2 ≠ 0 := ne_of_gt (mem_wp4Domain_iff.mp hx)
  have hu1 : -Real.exp (-u (x 2, x 3)) * x 2 ^ 2 *
      (Real.exp (u (x 2, x 3) / 2) / x 2 * (Real.exp (u (x 2, x 3) / 2) / x 2)) = -1 := by
    calc -Real.exp (-u (x 2, x 3)) * x 2 ^ 2 *
          (Real.exp (u (x 2, x 3) / 2) / x 2 * (Real.exp (u (x 2, x 3) / 2) / x 2))
        = -(Real.exp (-u (x 2, x 3)) *
            (Real.exp (u (x 2, x 3) / 2) * Real.exp (u (x 2, x 3) / 2))) *
            (x 2 ^ 2 / x 2 ^ 2) := by ring
      _ = -1 := by
          rw [← Real.exp_add, ← Real.exp_add, div_self (pow_ne_zero 2 hρ)]; simp [add_halves]
  have hu2 : Real.exp (u (x 2, x 3)) *
      (Real.exp (-u (x 2, x 3) / 2) * Real.exp (-u (x 2, x 3) / 2)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add,
      show u (x 2, x 3) + (-u (x 2, x 3) / 2 + -u (x 2, x 3) / 2) = 0 by ring, Real.exp_zero]
  have hα : Real.exp (2 * α (x 2, x 3)) *
      (Real.exp (-α (x 2, x 3)) * Real.exp (-α (x 2, x 3))) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add,
      show 2 * α (x 2, x 3) + (-α (x 2, x 3) + -α (x 2, x 3)) = 0 by ring, Real.exp_zero]
  fin_cases i <;> fin_cases j <;>
    simp only [wp4Bilin_eq, wp4LorentzFrame, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Fin.reduceFinMk, ne_eq, Fin.reduceEq, not_false_eq_true, mul_zero, zero_mul,
      add_zero, zero_add]
  · linarith [hu1]
  · exact hu2
  · exact hα
  · exact hα

/-- Congruence diagonalization $E g E^{\mathsf{T}} = \mathrm{diag}(-1, 1, 1, 1)$ establishing
Lorentzian signature $(1, 3)$ on `wp4Domain`. -/
theorem wp4LorentzFrameMatrix_mul_wp4Metric_mul_transpose {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain) :
    wp4LorentzFrameMatrix u α x * wp4Metric u α x * (wp4LorentzFrameMatrix u α x)ᵀ =
      Matrix.diagonal ![-1, 1, 1, 1] := by
  ext i j; rw [← wp4Bilin_wp4LorentzFrame u α hx i j, wp4Bilin, Matrix.mul_apply]
  simp only [wp4LorentzFrameMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring

theorem linearIndependent_wp4LorentzFrame {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain) :
    LinearIndependent ℝ (wp4LorentzFrame u α x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hzero : wp4BilinForm u α x (∑ j, c j • wp4LorentzFrame u α x j)
      (wp4LorentzFrame u α x i) = 0 := by simp [hc]
  have hsum :
      ∑ j, c j * wp4Bilin u α x (wp4LorentzFrame u α x j) (wp4LorentzFrame u α x i) = 0 := by
    simpa [map_sum, map_smul, LinearMap.sum_apply, wp4BilinForm_apply] using hzero
  simp only [wp4Bilin_wp4LorentzFrame u α hx, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  fin_cases i <;> simpa using hsum

/-- On `wp4Domain`, `wp4Metric u α x` admits a linearly independent basis with Gram matrix
$\mathrm{diag}(-1, 1, 1, 1)$, certifying Lorentzian signature $(1, 3)$. -/
theorem exists_lorentz_basis_wp4Quad {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain) :
    ∃ e : Fin 4 → Fin 4 → ℝ, LinearIndependent ℝ e ∧
      Matrix.of (fun i j ↦ wp4Bilin u α x (e i) (e j)) = Matrix.diagonal ![-1, 1, 1, 1] :=
  ⟨wp4LorentzFrame u α x, linearIndependent_wp4LorentzFrame u α hx, by
    ext i j; exact wp4Bilin_wp4LorentzFrame u α hx i j⟩

/-- Static time-translation Killing coordinate vector $\partial_t = (1, 0, 0, 0)$. -/
def wp4KillingT : Fin 4 → ℝ := ![1, 0, 0, 0]
theorem wp4KillingT_def : wp4KillingT = ![1, 0, 0, 0] := by rfl
@[simp, grind =] theorem wp4KillingT_zero : wp4KillingT 0 = 1 := by rfl
@[simp, grind =] theorem wp4KillingT_one : wp4KillingT 1 = 0 := by rfl
@[simp, grind =] theorem wp4KillingT_two : wp4KillingT 2 = 0 := by rfl
@[simp, grind =] theorem wp4KillingT_three : wp4KillingT 3 = 0 := by rfl

/-- Rotational $U(1)$ Killing coordinate vector $\partial_\phi = (0, 1, 0, 0)$. -/
def wp4KillingPhi : Fin 4 → ℝ := ![0, 1, 0, 0]
theorem wp4KillingPhi_def : wp4KillingPhi = ![0, 1, 0, 0] := by rfl
@[simp, grind =] theorem wp4KillingPhi_zero : wp4KillingPhi 0 = 0 := by rfl
@[simp, grind =] theorem wp4KillingPhi_one : wp4KillingPhi 1 = 1 := by rfl
@[simp, grind =] theorem wp4KillingPhi_two : wp4KillingPhi 2 = 0 := by rfl
@[simp, grind =] theorem wp4KillingPhi_three : wp4KillingPhi 3 = 0 := by rfl

theorem hasDerivAt_wp4Metric_t (μ ν : Fin 4) :
    HasDerivAt (fun s ↦ wp4Metric u α (Function.update x 0 (x 0 + s)) μ ν) 0 0 := by
  have h : (fun s ↦ wp4Metric u α (Function.update x 0 (x 0 + s)) μ ν) =
      fun _ ↦ wp4Metric u α x μ ν := by ext s; simp [wp4Metric_def]
  rw [h]; exact hasDerivAt_const 0 _

theorem hasDerivAt_wp4Metric_phi (μ ν : Fin 4) :
    HasDerivAt (fun s ↦ wp4Metric u α (Function.update x 1 (x 1 + s)) μ ν) 0 0 := by
  have h : (fun s ↦ wp4Metric u α (Function.update x 1 (x 1 + s)) μ ν) =
      fun _ ↦ wp4Metric u α x μ ν := by ext s; simp [wp4Metric_def]
  rw [h]; exact hasDerivAt_const 0 _

@[simp, grind =] theorem wp4Bilin_killingT_killingPhi :
    wp4Bilin u α x wp4KillingT wp4KillingPhi = 0 := by
  simp [wp4Bilin_eq, wp4KillingT_def, wp4KillingPhi_def]
@[simp, grind =] theorem wp4Quad_killingT :
    wp4Quad u α x wp4KillingT = -Real.exp (-u (x 2, x 3)) * (x 2) ^ 2 := by
  simp [wp4Quad_eq, wp4KillingT_def]
theorem wp4Quad_killingT_neg {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain) :
    wp4Quad u α x wp4KillingT < 0 := by
  rw [wp4Quad_killingT]
  linarith [mul_pos (Real.exp_pos (-u (x 2, x 3))) (sq_pos_of_pos (mem_wp4Domain_iff.mp hx))]
@[simp, grind =] theorem wp4Quad_killingPhi :
    wp4Quad u α x wp4KillingPhi = Real.exp (u (x 2, x 3)) := by
  simp [wp4Quad_eq, wp4KillingPhi_def]
theorem wp4Quad_killingPhi_pos : 0 < wp4Quad u α x wp4KillingPhi := by
  rw [wp4Quad_killingPhi]; exact Real.exp_pos _

theorem wp4Metric_00_eq_of_uBar {uBar : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hρ : 0 < p.1)
    (hu : u p = 2 * Real.log p.1 + uBar p) :
    -Real.exp (-u p) * p.1 ^ 2 = -Real.exp (-uBar p) := by
  rw [hu, show -(2 * Real.log p.1 + uBar p) = -uBar p - (Real.log p.1 + Real.log p.1) by ring,
    Real.exp_sub, Real.exp_add, Real.exp_log hρ, ← sq]
  field_simp [pow_ne_zero 2 (ne_of_gt hρ)]

theorem wp4Metric_11_eq_of_uBar {uBar : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hρ : 0 < p.1)
    (hu : u p = 2 * Real.log p.1 + uBar p) :
    Real.exp (u p) = Real.exp (uBar p) * p.1 ^ 2 := by
  rw [hu, show 2 * Real.log p.1 + uBar p = uBar p + (Real.log p.1 + Real.log p.1) by ring,
    Real.exp_add, Real.exp_add, Real.exp_log hρ, ← sq]

/-- Rewritten 4D Weyl–Papapetrou metric matrix
$g = -e^{-\bar{u}}\,dt^2 + e^{\bar{u}} \rho^2\,d\phi^2 + e^{2\alpha}(d\rho^2 + dz^2)$ on `wp4Domain`
when $u(\rho, z) = 2 \log \rho + \bar{u}(\rho, z)$. -/
theorem wp4Metric_eq_of_uBar {uBar : ℝ × ℝ → ℝ} {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain)
    (hu : u (x 2, x 3) = 2 * Real.log (x 2) + uBar (x 2, x 3)) :
    wp4Metric u α x =
      Matrix.diagonal ![-Real.exp (-uBar (x 2, x 3)), Real.exp (uBar (x 2, x 3)) * (x 2) ^ 2,
        Real.exp (2 * α (x 2, x 3)), Real.exp (2 * α (x 2, x 3))] := by
  have hρ : 0 < (x 2, x 3).1 := mem_wp4Domain_iff.mp hx
  rw [wp4Metric_def, wp4Metric_00_eq_of_uBar u hρ hu, wp4Metric_11_eq_of_uBar u hρ hu]

/-- Exact 4D Hodge-star metric-inverse cancellation on `wp4Domain`: when
$u(\rho, z) = 2 \log \rho + \bar{u}(\rho, z)$, the volume-and-inverse-metric prefactor
$\sqrt{-\det g}\,(-g^{00})\,g^{22}\,e^{-\bar{u}}$ simplifies identically to $\rho = x_2$. -/
theorem sqrt_abs_det_wp4Metric_mul_inv_mul_exp_neg_uBar {uBar : ℝ × ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ wp4Domain) (hu : u (x 2, x 3) = 2 * Real.log (x 2) + uBar (x 2, x 3)) :
    Real.sqrt (-(wp4Metric u α x).det) * (-wp4InvMetric u α x 0 0) * wp4InvMetric u α x 2 2 *
        Real.exp (-uBar (x 2, x 3)) = x 2 := by
  have hρ : 0 < x 2 := mem_wp4Domain_iff.mp hx
  have hdet : -(wp4Metric u α x).det = (x 2 * Real.exp (2 * α (x 2, x 3))) ^ 2 := by
    rw [det_wp4Metric, mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hsqrt : Real.sqrt (-(wp4Metric u α x).det) = x 2 * Real.exp (2 * α (x 2, x 3)) := by
    rw [hdet, Real.sqrt_sq (mul_nonneg hρ.le (Real.exp_nonneg _))]
  have h11 := wp4Metric_11_eq_of_uBar u (p := (x 2, x 3)) hρ hu
  have h00 : -wp4InvMetric u α x 0 0 = Real.exp (uBar (x 2, x 3)) := by
    rw [wp4InvMetric_00, h11]; field_simp [pow_ne_zero 2 hρ.ne']
  have hexp1 : Real.exp (2 * α (x 2, x 3)) * Real.exp (-2 * α (x 2, x 3)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hexp2 := exp_mul_exp_neg (uBar (x 2, x 3))
  rw [hsqrt, h00, wp4InvMetric_22]
  calc x 2 * Real.exp (2 * α (x 2, x 3)) * Real.exp (uBar (x 2, x 3)) *
        Real.exp (-2 * α (x 2, x 3)) * Real.exp (-uBar (x 2, x 3))
      = x 2 * (Real.exp (2 * α (x 2, x 3)) * Real.exp (-2 * α (x 2, x 3))) *
          (Real.exp (uBar (x 2, x 3)) * Real.exp (-uBar (x 2, x 3))) := by ring
    _ = x 2 := by rw [hexp1, hexp2]; ring

end MetricAndSignature

end Papers.arxiv_2105_13260
