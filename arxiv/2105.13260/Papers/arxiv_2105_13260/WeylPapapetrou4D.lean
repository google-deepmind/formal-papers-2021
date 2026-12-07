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

public import Papers.arxiv_2105_13260.WeylPapapetrouMetric4D

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# 4D Weyl–Papapetrou Levi-Civita Connection, Ricci Tensor, and Vacuum Einstein System

Levi-Civita connection, Koszul identities, full coordinate Ricci curvature tensor, integrability of
the $\alpha$-quadrature equations, and equivalence of the static axisymmetric 4D vacuum Einstein
equations with axisymmetric harmonicity of $u$ and the quadrature system for $\alpha$ on
`TauCeti.PDE.meridionalHalfPlane`.

## Main declarations

- **Levi-Civita connection & Ricci tensor**: `wp4MetricDeriv`, `hasDerivAt_wp4Metric_coord`,
  `wp4Christoffel`, `wp4Christoffel_symm`, `two_mul_sum_wp4Metric_mul_wp4Christoffel`,
  `two_mul_sum_wp4Metric_mul_wp4Christoffel_eq_deriv`, `wp4ChristoffelDeriv`,
  `hasDerivAt_wp4Christoffel_coord`, `wp4Ricci`, `wp4Ricci_00`, `wp4Ricci_11`, `wp4Ricci_22`,
  `wp4Ricci_23`, `wp4Ricci_32`, `wp4Ricci_33`, `wp4Ricci_of_offDiag`, `wp4RicciTensor`.
- **Vacuum Einstein PDE system & integrability**: `wp4AlphaRhoRhs`, `wp4AlphaZRhs`,
  `IsWp4VacuumOn`, `wp4AlphaRhs_integrability`, `wp4Ricci_eq_zero_iff_vacuum`,
  `wp4RicciTensor_eq_zero_iff_isWp4VacuumOn`, `partialRho_sub_half_uBar`,
  `partialZ_sub_half_uBar`, `isWp4VacuumOn_of_uBar`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 2 (``), `` and ``: `wp4Christoffel`,
  `wp4Ricci`, `wp4RicciTensor`, `IsWp4VacuumOn`, `wp4AlphaRhs_integrability`,
  `wp4Ricci_eq_zero_iff_vacuum`, `wp4RicciTensor_eq_zero_iff_isWp4VacuumOn`.
- Section 4.3 (``), ``: `partialRho_sub_half_uBar`,
  `partialZ_sub_half_uBar`, `isWp4VacuumOn_of_uBar`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ContDiff Matrix Topology
open Filter Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-! ### 1. Levi-Civita Connection and Coordinate Ricci Curvature Tensor -/

section LeviCivitaAndRicci

/-- Coordinate partial derivatives $\partial_\gamma g_{\mu\nu}$ of `wp4Metric u α` at $x$. -/
noncomputable def wp4MetricDeriv (u ur uz α αr αz : ℝ × ℝ → ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![0, 0,
    Matrix.diagonal
      ![Real.exp (-u (x 2, x 3)) * ((x 2) ^ 2 * ur (x 2, x 3) - 2 * x 2),
        Real.exp (u (x 2, x 3)) * ur (x 2, x 3),
        2 * αr (x 2, x 3) * Real.exp (2 * α (x 2, x 3)),
        2 * αr (x 2, x 3) * Real.exp (2 * α (x 2, x 3))],
    Matrix.diagonal
      ![Real.exp (-u (x 2, x 3)) * (x 2) ^ 2 * uz (x 2, x 3),
        Real.exp (u (x 2, x 3)) * uz (x 2, x 3),
        2 * αz (x 2, x 3) * Real.exp (2 * α (x 2, x 3)),
        2 * αz (x 2, x 3) * Real.exp (2 * α (x 2, x 3))]]

theorem wp4MetricDeriv_symm (u ur uz α αr αz : ℝ × ℝ → ℝ) (x : Fin 4 → ℝ) (γ μ ν : Fin 4) :
    wp4MetricDeriv u ur uz α αr αz x γ μ ν = wp4MetricDeriv u ur uz α αr αz x γ ν μ := by
  fin_cases γ <;> fin_cases μ <;> fin_cases ν <;> rfl

private theorem hasDerivAt_shift {g : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt g d a) :
    HasDerivAt (fun τ ↦ g (a + τ)) d 0 := by
  simpa [Function.comp_def, mul_one] using HasDerivAt.comp (0 : ℝ) (by simpa [add_zero] using h)
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_add a : HasDerivAt (fun τ : ℝ ↦ a + τ) 1 0)

private theorem hasDerivAt_congr {f g : ℝ → ℝ} {d d' : ℝ} (h : HasDerivAt f d 0)
    (hfg : ∀ s, g s = f s) (hdd : d = d') : HasDerivAt g d' 0 := by rwa [funext hfg, ← hdd]

/-- Verification that `wp4MetricDeriv` computes $\partial_\gamma g_{\mu\nu}$ at $x$. -/
theorem hasDerivAt_wp4Metric_coord {u ur uz α αr αz : ℝ × ℝ → ℝ} {x : Fin 4 → ℝ}
    (hur : HasDerivAt (fun r ↦ u (r, x 3)) (ur (x 2, x 3)) (x 2))
    (huz : HasDerivAt (fun z ↦ u (x 2, z)) (uz (x 2, x 3)) (x 3))
    (hαr : HasDerivAt (fun r ↦ α (r, x 3)) (αr (x 2, x 3)) (x 2))
    (hαz : HasDerivAt (fun z ↦ α (x 2, z)) (αz (x 2, x 3)) (x 3))
    (γ μ ν : Fin 4) :
    HasDerivAt (fun s ↦ wp4Metric u α (Function.update x γ (x γ + s)) μ ν)
      (wp4MetricDeriv u ur uz α αr αz x γ μ ν) 0 := by
  have h_sq : HasDerivAt (fun s : ℝ ↦ (x 2 + s) ^ 2) (2 * x 2) 0 :=
    hasDerivAt_congr (hasDerivAt_shift ((hasDerivAt_id (x 2)).pow 2)) (fun _ ↦ rfl) (by simp)
  fin_cases γ <;> fin_cases μ <;> fin_cases ν <;>
    simp only [wp4Metric_def, wp4MetricDeriv, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Fin.reduceFinMk, Function.update_self, Function.update_of_ne, ne_eq,
      Fin.reduceEq, not_false_eq_true, Pi.zero_apply] <;>
    try exact hasDerivAt_const 0 _
  · exact hasDerivAt_congr (((hasDerivAt_shift hur).neg.exp.neg).mul h_sq)
      (fun _ ↦ rfl) (by simp only [Pi.neg_apply, add_zero]; ring)
  · exact hasDerivAt_congr (hasDerivAt_shift hur).exp (fun _ ↦ rfl) (by simp only [add_zero])
  · exact hasDerivAt_congr ((hasDerivAt_shift hαr).const_mul 2).exp
      (fun _ ↦ rfl) (by simp only [add_zero]; ring)
  · exact hasDerivAt_congr ((hasDerivAt_shift hαr).const_mul 2).exp
      (fun _ ↦ rfl) (by simp only [add_zero]; ring)
  · exact hasDerivAt_congr (((hasDerivAt_shift huz).neg.exp.neg).mul_const ((x 2) ^ 2))
      (fun _ ↦ rfl) (by simp only [Pi.neg_apply, add_zero]; ring)
  · exact hasDerivAt_congr (hasDerivAt_shift huz).exp (fun _ ↦ rfl) (by simp only [add_zero])
  · exact hasDerivAt_congr ((hasDerivAt_shift hαz).const_mul 2).exp
      (fun _ ↦ rfl) (by simp only [add_zero]; ring)
  · exact hasDerivAt_congr ((hasDerivAt_shift hαz).const_mul 2).exp
      (fun _ ↦ rfl) (by simp only [add_zero]; ring)

/-- Levi-Civita Christoffel symbols $\Gamma^\gamma_{\mu\nu}$ of `wp4Metric u α`. -/
noncomputable def wp4Christoffel (u ur uz α αr αz : ℝ × ℝ → ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → Fin 4 → ℝ :=
  let p := (x 2, x 3); let ρ := x 2
  ![![![0, 0, 1 / ρ - ur p / 2, -uz p / 2], 0,
      ![1 / ρ - ur p / 2, 0, 0, 0], ![-uz p / 2, 0, 0, 0]],
    ![0, ![0, 0, ur p / 2, uz p / 2], ![0, ur p / 2, 0, 0], ![0, uz p / 2, 0, 0]],
    ![![Real.exp (-u p - 2 * α p) * (ρ - ρ ^ 2 * ur p / 2), 0, 0, 0],
      ![0, -(1 / 2) * Real.exp (u p - 2 * α p) * ur p, 0, 0],
      ![0, 0, αr p, αz p], ![0, 0, αz p, -αr p]],
    ![![-(1 / 2) * Real.exp (-u p - 2 * α p) * ρ ^ 2 * uz p, 0, 0, 0],
      ![0, -(1 / 2) * Real.exp (u p - 2 * α p) * uz p, 0, 0],
      ![0, 0, -αz p, αr p], ![0, 0, αr p, αz p]]]

theorem wp4Christoffel_symm (u ur uz α αr αz : ℝ × ℝ → ℝ) (x : Fin 4 → ℝ) (γ μ ν : Fin 4) :
    wp4Christoffel u ur uz α αr αz x γ μ ν = wp4Christoffel u ur uz α αr αz x γ ν μ := by
  fin_cases γ <;> fin_cases μ <;> fin_cases ν <;> rfl

private theorem exp_two_mul_mul_exp_sub (a b : ℝ) :
    Real.exp (2 * b) * Real.exp (a - 2 * b) = Real.exp a := by rw [← Real.exp_add, add_sub_cancel]
private theorem exp_two_mul_mul_neg_half_mul_exp_sub (a b : ℝ) :
    Real.exp (2 * b) * -(1 / 2) * Real.exp (a - 2 * b) = -(1 / 2) * Real.exp a := by
  calc Real.exp (2 * b) * -(1 / 2) * Real.exp (a - 2 * b)
      = -(1 / 2) * (Real.exp (2 * b) * Real.exp (a - 2 * b)) := by ring
    _ = -(1 / 2) * Real.exp a := by rw [exp_two_mul_mul_exp_sub]

/-- Algebraic Koszul identity
$2 \sum_\gamma g_{\alpha\gamma} \Gamma^\gamma_{\mu\nu} = \partial_\mu g_{\nu\alpha} +
\partial_\nu g_{\mu\alpha} - \partial_\alpha g_{\mu\nu}$ on `wp4Domain`. -/
theorem two_mul_sum_wp4Metric_mul_wp4Christoffel (u ur uz α αr αz : ℝ × ℝ → ℝ)
    {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain) (α₀ μ ν : Fin 4) :
    2 * ∑ γ : Fin 4, wp4Metric u α x α₀ γ * wp4Christoffel u ur uz α αr αz x γ μ ν =
      wp4MetricDeriv u ur uz α αr αz x μ ν α₀ + wp4MetricDeriv u ur uz α αr αz x ν μ α₀ -
        wp4MetricDeriv u ur uz α αr αz x α₀ μ ν := by
  have hρ : x 2 ≠ 0 := ne_of_gt (mem_wp4Domain_iff.mp hx)
  have he1 := exp_two_mul_mul_exp_sub (-u (x 2, x 3)) (α (x 2, x 3))
  have he2 := exp_two_mul_mul_neg_half_mul_exp_sub (-u (x 2, x 3)) (α (x 2, x 3))
  have he3 := exp_two_mul_mul_neg_half_mul_exp_sub (u (x 2, x 3)) (α (x 2, x 3))
  fin_cases α₀ <;> fin_cases μ <;> fin_cases ν <;>
    simp only [Fin.sum_univ_four, wp4Metric_def, wp4Christoffel, wp4MetricDeriv,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Fin.reduceFinMk, ne_eq, Fin.reduceEq, not_false_eq_true, Pi.zero_apply,
      mul_zero, zero_mul, add_zero, zero_add, ← mul_assoc, he1, he2, he3] <;>
    field_simp [hρ] <;> ring

/-- Analytic Koszul identity in terms of coordinate `deriv`s of `wp4Metric u α` on `wp4Domain`. -/
theorem two_mul_sum_wp4Metric_mul_wp4Christoffel_eq_deriv {u ur uz α αr αz : ℝ × ℝ → ℝ}
    {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain)
    (hur : HasDerivAt (fun r ↦ u (r, x 3)) (ur (x 2, x 3)) (x 2))
    (huz : HasDerivAt (fun z ↦ u (x 2, z)) (uz (x 2, x 3)) (x 3))
    (hαr : HasDerivAt (fun r ↦ α (r, x 3)) (αr (x 2, x 3)) (x 2))
    (hαz : HasDerivAt (fun z ↦ α (x 2, z)) (αz (x 2, x 3)) (x 3))
    (α₀ μ ν : Fin 4) :
    2 * ∑ γ : Fin 4, wp4Metric u α x α₀ γ * wp4Christoffel u ur uz α αr αz x γ μ ν =
      deriv (fun s ↦ wp4Metric u α (Function.update x μ (x μ + s)) ν α₀) 0 +
        deriv (fun s ↦ wp4Metric u α (Function.update x ν (x ν + s)) μ α₀) 0 -
        deriv (fun s ↦ wp4Metric u α (Function.update x α₀ (x α₀ + s)) μ ν) 0 := by
  rw [(hasDerivAt_wp4Metric_coord hur huz hαr hαz μ ν α₀).deriv,
    (hasDerivAt_wp4Metric_coord hur huz hαr hαz ν μ α₀).deriv,
    (hasDerivAt_wp4Metric_coord hur huz hαr hαz α₀ μ ν).deriv]
  exact two_mul_sum_wp4Metric_mul_wp4Christoffel u ur uz α αr αz hx α₀ μ ν

/-- Coordinate partial derivatives $\partial_c \Gamma^i_{jk}$ of `wp4Christoffel` at $x$. -/
noncomputable def wp4ChristoffelDeriv
    (u ur uz urr urz uzz α αr αz αrr αrz αzz : ℝ × ℝ → ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  let p := (x 2, x 3); let ρ := x 2
  let em := Real.exp (-u p - 2 * α p); let ep := Real.exp (u p - 2 * α p)
  ![0, 0,
    ![![![0, 0, -1 / ρ ^ 2 - urr p / 2, -urz p / 2], 0,
        ![-1 / ρ ^ 2 - urr p / 2, 0, 0, 0], ![-urz p / 2, 0, 0, 0]],
      ![0, ![0, 0, urr p / 2, urz p / 2], ![0, urr p / 2, 0, 0], ![0, urz p / 2, 0, 0]],
      ![![em * ((-ur p - 2 * αr p) * (ρ - ρ ^ 2 * ur p / 2) +
            (1 - ρ * ur p - ρ ^ 2 * urr p / 2)), 0, 0, 0],
        ![0, -(1 / 2) * ep * ((ur p - 2 * αr p) * ur p + urr p), 0, 0],
        ![0, 0, αrr p, αrz p], ![0, 0, αrz p, -αrr p]],
      ![![-(1 / 2) * em * ((-ur p - 2 * αr p) * ρ ^ 2 * uz p +
            2 * ρ * uz p + ρ ^ 2 * urz p), 0, 0, 0],
        ![0, -(1 / 2) * ep * ((ur p - 2 * αr p) * uz p + urz p), 0, 0],
        ![0, 0, -αrz p, αrr p], ![0, 0, αrr p, αrz p]]],
    ![![![0, 0, -urz p / 2, -uzz p / 2], 0,
        ![-urz p / 2, 0, 0, 0], ![-uzz p / 2, 0, 0, 0]],
      ![0, ![0, 0, urz p / 2, uzz p / 2], ![0, urz p / 2, 0, 0], ![0, uzz p / 2, 0, 0]],
      ![![em * ((-uz p - 2 * αz p) * (ρ - ρ ^ 2 * ur p / 2) - ρ ^ 2 * urz p / 2), 0, 0, 0],
        ![0, -(1 / 2) * ep * ((uz p - 2 * αz p) * ur p + urz p), 0, 0],
        ![0, 0, αrz p, αzz p], ![0, 0, αzz p, -αrz p]],
      ![![-(1 / 2) * em * ((-uz p - 2 * αz p) * ρ ^ 2 * uz p + ρ ^ 2 * uzz p), 0, 0, 0],
        ![0, -(1 / 2) * ep * ((uz p - 2 * αz p) * uz p + uzz p), 0, 0],
        ![0, 0, -αzz p, αrz p], ![0, 0, αrz p, αzz p]]]]

private theorem hasDerivAt_neg_div_two {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0) :
    HasDerivAt (fun s ↦ -f s / 2) (-d / 2) 0 :=
  hasDerivAt_congr (h.div_const 2).neg (fun _ ↦ by simp [neg_div]) (by ring)
private theorem hasDerivAt_const_sub_div_two (c : ℝ) {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0) :
    HasDerivAt (fun s ↦ c - f s / 2) (-d / 2) 0 :=
  hasDerivAt_congr ((h.div_const 2).const_sub c) (fun _ ↦ rfl) (by ring)

/-- Verification that `wp4ChristoffelDeriv` computes $\partial_c \Gamma^i_{jk}$ on `wp4Domain`. -/
theorem hasDerivAt_wp4Christoffel_coord
    {u ur uz urr urz uzz α αr αz αrr αrz αzz : ℝ × ℝ → ℝ} {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain)
    (hur : HasDerivAt (fun r ↦ u (r, x 3)) (ur (x 2, x 3)) (x 2))
    (huz : HasDerivAt (fun z ↦ u (x 2, z)) (uz (x 2, x 3)) (x 3))
    (hurr : HasDerivAt (fun r ↦ ur (r, x 3)) (urr (x 2, x 3)) (x 2))
    (hurz : HasDerivAt (fun z ↦ ur (x 2, z)) (urz (x 2, x 3)) (x 3))
    (huzr : HasDerivAt (fun r ↦ uz (r, x 3)) (urz (x 2, x 3)) (x 2))
    (huzz : HasDerivAt (fun z ↦ uz (x 2, z)) (uzz (x 2, x 3)) (x 3))
    (hαr : HasDerivAt (fun r ↦ α (r, x 3)) (αr (x 2, x 3)) (x 2))
    (hαz : HasDerivAt (fun z ↦ α (x 2, z)) (αz (x 2, x 3)) (x 3))
    (hαrr : HasDerivAt (fun r ↦ αr (r, x 3)) (αrr (x 2, x 3)) (x 2))
    (hαrz : HasDerivAt (fun z ↦ αr (x 2, z)) (αrz (x 2, x 3)) (x 3))
    (hαzr : HasDerivAt (fun r ↦ αz (r, x 3)) (αrz (x 2, x 3)) (x 2))
    (hαzz : HasDerivAt (fun z ↦ αz (x 2, z)) (αzz (x 2, x 3)) (x 3))
    (c i j k : Fin 4) :
    HasDerivAt (fun s ↦ wp4Christoffel u ur uz α αr αz (Function.update x c (x c + s)) i j k)
      (wp4ChristoffelDeriv u ur uz urr urz uzz α αr αz αrr αrz αzz x c i j k) 0 := by
  have hρ : x 2 ≠ 0 := ne_of_gt (mem_wp4Domain_iff.mp hx)
  have h_id : HasDerivAt (fun s : ℝ ↦ x 2 + s) 1 0 := hasDerivAt_shift (hasDerivAt_id (x 2))
  have h_inv : HasDerivAt (fun s : ℝ ↦ 1 / (x 2 + s)) (-1 / (x 2) ^ 2) 0 :=
    hasDerivAt_congr (h_id.inv (by simpa using hρ)) (fun _ ↦ by simp [one_div]) (by simp [add_zero])
  have h_sq : HasDerivAt (fun s : ℝ ↦ (x 2 + s) ^ 2) (2 * x 2) 0 :=
    hasDerivAt_congr (hasDerivAt_shift ((hasDerivAt_id (x 2)).pow 2)) (fun _ ↦ rfl) (by simp)
  have h_em_r : HasDerivAt (fun s : ℝ ↦ Real.exp (-u (x 2 + s, x 3) - 2 * α (x 2 + s, x 3)))
      (Real.exp (-u (x 2, x 3) - 2 * α (x 2, x 3)) * (-ur (x 2, x 3) - 2 * αr (x 2, x 3))) 0 := by
    simpa [add_zero] using
      ((hasDerivAt_shift hur).neg.sub ((hasDerivAt_shift hαr).const_mul 2)).exp
  have h_ep_r : HasDerivAt (fun s : ℝ ↦ Real.exp (u (x 2 + s, x 3) - 2 * α (x 2 + s, x 3)))
      (Real.exp (u (x 2, x 3) - 2 * α (x 2, x 3)) * (ur (x 2, x 3) - 2 * αr (x 2, x 3))) 0 := by
    simpa [add_zero] using ((hasDerivAt_shift hur).sub ((hasDerivAt_shift hαr).const_mul 2)).exp
  have h_em_z : HasDerivAt (fun s : ℝ ↦ Real.exp (-u (x 2, x 3 + s) - 2 * α (x 2, x 3 + s)))
      (Real.exp (-u (x 2, x 3) - 2 * α (x 2, x 3)) * (-uz (x 2, x 3) - 2 * αz (x 2, x 3))) 0 := by
    simpa [add_zero] using
      ((hasDerivAt_shift huz).neg.sub ((hasDerivAt_shift hαz).const_mul 2)).exp
  have h_ep_z : HasDerivAt (fun s : ℝ ↦ Real.exp (u (x 2, x 3 + s) - 2 * α (x 2, x 3 + s)))
      (Real.exp (u (x 2, x 3) - 2 * α (x 2, x 3)) * (uz (x 2, x 3) - 2 * αz (x 2, x 3))) 0 := by
    simpa [add_zero] using ((hasDerivAt_shift huz).sub ((hasDerivAt_shift hαz).const_mul 2)).exp
  fin_cases c <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [wp4Christoffel, wp4ChristoffelDeriv, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
      Pi.zero_apply] <;>
    try first
      | exact hasDerivAt_const 0 _
      | exact hasDerivAt_shift hαrr | exact hasDerivAt_shift hαzr
      | exact hasDerivAt_shift hαrz | exact hasDerivAt_shift hαzz
      | exact (hasDerivAt_shift hαrr).neg | exact (hasDerivAt_shift hαzr).neg
      | exact (hasDerivAt_shift hαrz).neg | exact (hasDerivAt_shift hαzz).neg
      | exact (hasDerivAt_shift hurr).div_const 2 | exact (hasDerivAt_shift huzr).div_const 2
      | exact (hasDerivAt_shift hurz).div_const 2 | exact (hasDerivAt_shift huzz).div_const 2
      | exact hasDerivAt_neg_div_two (hasDerivAt_shift huzr)
      | exact hasDerivAt_neg_div_two (hasDerivAt_shift huzz)
      | exact h_inv.sub ((hasDerivAt_shift hurr).div_const 2)
      | exact hasDerivAt_const_sub_div_two (1 / x 2) (hasDerivAt_shift hurz)
  · convert h_em_r.mul (h_id.sub ((h_sq.mul (hasDerivAt_shift hurr)).div_const 2)) using 1
    simp only [Pi.sub_apply, Pi.mul_apply, add_zero]; ring
  · convert ((h_ep_r.const_mul (-(1 / 2 : ℝ))).mul (hasDerivAt_shift hurr)) using 1
    simp only [add_zero]; ring
  · convert (((h_em_r.const_mul (-(1 / 2 : ℝ))).mul h_sq).mul (hasDerivAt_shift huzr)) using 1
    simp only [Pi.mul_apply, add_zero]; ring
  · convert ((h_ep_r.const_mul (-(1 / 2 : ℝ))).mul (hasDerivAt_shift huzr)) using 1
    simp only [add_zero]; ring
  · convert h_em_z.mul (((hasDerivAt_shift hurz).const_mul ((x 2) ^ 2)).div_const 2 |>.const_sub
      (x 2)) using 1; simp only [add_zero]; ring
  · convert ((h_ep_z.const_mul (-(1 / 2 : ℝ))).mul (hasDerivAt_shift hurz)) using 1
    simp only [add_zero]; ring
  · convert (((h_em_z.const_mul (-(1 / 2 : ℝ))).mul_const ((x 2) ^ 2)).mul
      (hasDerivAt_shift huzz)) using 1; simp only [add_zero]; ring
  · convert ((h_ep_z.const_mul (-(1 / 2 : ℝ))).mul (hasDerivAt_shift huzz)) using 1
    simp only [add_zero]; ring

/-- Coordinate Ricci curvature tensor $R_{jk}$ of `wp4Metric u α`. -/
noncomputable def wp4Ricci (u ur uz urr urz uzz α αr αz αrr αrz αzz : ℝ × ℝ → ℝ)
    (x : Fin 4 → ℝ) (j k : Fin 4) : ℝ :=
  ∑ i : Fin 4,
    (wp4ChristoffelDeriv u ur uz urr urz uzz α αr αz αrr αrz αzz x i i j k -
      wp4ChristoffelDeriv u ur uz urr urz uzz α αr αz αrr αrz αzz x k i j i +
      ∑ m : Fin 4,
        (wp4Christoffel u ur uz α αr αz x i i m * wp4Christoffel u ur uz α αr αz x m j k -
          wp4Christoffel u ur uz α αr αz x i k m * wp4Christoffel u ur uz α αr αz x m j i))

theorem wp4Ricci_def (u ur uz urr urz uzz α αr αz αrr αrz αzz : ℝ × ℝ → ℝ)
    (x : Fin 4 → ℝ) (j k : Fin 4) :
    wp4Ricci u ur uz urr urz uzz α αr αz αrr αrz αzz x j k =
      ∑ i : Fin 4, (wp4ChristoffelDeriv u ur uz urr urz uzz α αr αz αrr αrz αzz x i i j k -
        wp4ChristoffelDeriv u ur uz urr urz uzz α αr αz αrr αrz αzz x k i j i +
        ∑ m : Fin 4, (wp4Christoffel u ur uz α αr αz x i i m *
          wp4Christoffel u ur uz α αr αz x m j k -
          wp4Christoffel u ur uz α αr αz x i k m * wp4Christoffel u ur uz α αr αz x m j i)) := by
  rfl

variable (u ur uz urr urz uzz α αr αz αrr αrz αzz : ℝ × ℝ → ℝ)

theorem wp4Ricci_00 {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain) :
    wp4Ricci u ur uz urr urz uzz α αr αz αrr αrz αzz x 0 0 =
      -(Real.exp (-u (x 2, x 3) - 2 * α (x 2, x 3)) * (x 2) ^ 2 / 2) *
        (urr (x 2, x 3) + uzz (x 2, x 3) + ur (x 2, x 3) / x 2) := by
  have hρ : x 2 ≠ 0 := ne_of_gt (mem_wp4Domain_iff.mp hx)
  simp only [wp4Ricci, Fin.sum_univ_four, wp4Christoffel, wp4ChristoffelDeriv,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Pi.zero_apply]
  field_simp [hρ]; ring

theorem wp4Ricci_11 {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain) :
    wp4Ricci u ur uz urr urz uzz α αr αz αrr αrz αzz x 1 1 =
      -(Real.exp (u (x 2, x 3) - 2 * α (x 2, x 3)) / 2) *
        (urr (x 2, x 3) + uzz (x 2, x 3) + ur (x 2, x 3) / x 2) := by
  have hρ : x 2 ≠ 0 := ne_of_gt (mem_wp4Domain_iff.mp hx)
  simp only [wp4Ricci, Fin.sum_univ_four, wp4Christoffel, wp4ChristoffelDeriv,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Pi.zero_apply]
  field_simp [hρ]; ring

theorem wp4Ricci_22 {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain) :
    wp4Ricci u ur uz urr urz uzz α αr αz αrr αrz αzz x 2 2 =
      -(αrr (x 2, x 3) + αzz (x 2, x 3)) + αr (x 2, x 3) / x 2 +
        ur (x 2, x 3) / x 2 - (1 / 2) * ur (x 2, x 3) ^ 2 := by
  have hρ : x 2 ≠ 0 := ne_of_gt (mem_wp4Domain_iff.mp hx)
  simp only [wp4Ricci, Fin.sum_univ_four, wp4Christoffel, wp4ChristoffelDeriv,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Pi.zero_apply]
  field_simp [hρ]; ring

theorem wp4Ricci_23 {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain) :
    wp4Ricci u ur uz urr urz uzz α αr αz αrr αrz αzz x 2 3 =
      αz (x 2, x 3) / x 2 + uz (x 2, x 3) / (2 * x 2) -
        (1 / 2) * ur (x 2, x 3) * uz (x 2, x 3) := by
  have hρ : x 2 ≠ 0 := ne_of_gt (mem_wp4Domain_iff.mp hx)
  simp only [wp4Ricci, Fin.sum_univ_four, wp4Christoffel, wp4ChristoffelDeriv,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Pi.zero_apply]
  field_simp [hρ]; ring

theorem wp4Ricci_32 {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain) :
    wp4Ricci u ur uz urr urz uzz α αr αz αrr αrz αzz x 3 2 =
      αz (x 2, x 3) / x 2 + uz (x 2, x 3) / (2 * x 2) -
        (1 / 2) * ur (x 2, x 3) * uz (x 2, x 3) := by
  have hρ : x 2 ≠ 0 := ne_of_gt (mem_wp4Domain_iff.mp hx)
  simp only [wp4Ricci, Fin.sum_univ_four, wp4Christoffel, wp4ChristoffelDeriv,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Pi.zero_apply]
  field_simp [hρ]; ring

theorem wp4Ricci_33 {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain) :
    wp4Ricci u ur uz urr urz uzz α αr αz αrr αrz αzz x 3 3 =
      -(αrr (x 2, x 3) + αzz (x 2, x 3)) - αr (x 2, x 3) / x 2 -
        (1 / 2) * uz (x 2, x 3) ^ 2 := by
  have hρ : x 2 ≠ 0 := ne_of_gt (mem_wp4Domain_iff.mp hx)
  simp only [wp4Ricci, Fin.sum_univ_four, wp4Christoffel, wp4ChristoffelDeriv,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Pi.zero_apply]
  field_simp [hρ]; ring

theorem wp4Ricci_of_offDiag (x : Fin 4 → ℝ) {j k : Fin 4} (hjk : j ≠ k)
    (h23 : ¬(j = 2 ∧ k = 3)) (h32 : ¬(j = 3 ∧ k = 2)) :
    wp4Ricci u ur uz urr urz uzz α αr αz αrr αrz αzz x j k = 0 := by
  have h_eval (a b : Fin 4) (hab : a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨ a = 0 ∧ b = 3 ∨
      a = 1 ∧ b = 0 ∨ a = 1 ∧ b = 2 ∨ a = 1 ∧ b = 3 ∨
      a = 2 ∧ b = 0 ∨ a = 2 ∧ b = 1 ∨ a = 3 ∧ b = 0 ∨ a = 3 ∧ b = 1) :
      wp4Ricci u ur uz urr urz uzz α αr αz αrr αrz αzz x a b = 0 := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [wp4Ricci, Fin.sum_univ_four, wp4Christoffel, wp4ChristoffelDeriv,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Pi.zero_apply] <;>
      ring
  apply h_eval; fin_cases j <;> fin_cases k <;> simp_all

theorem wp4Ricci_symm {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain) (j k : Fin 4) :
    wp4Ricci u ur uz urr urz uzz α αr αz αrr αrz αzz x j k =
      wp4Ricci u ur uz urr urz uzz α αr αz αrr αrz αzz x k j := by
  by_cases hjk : j = k
  · subst hjk; rfl
  · by_cases h23 : j = 2 ∧ k = 3
    · rcases h23 with ⟨rfl, rfl⟩
      rw [wp4Ricci_23 u ur uz urr urz uzz α αr αz αrr αrz αzz hx,
        wp4Ricci_32 u ur uz urr urz uzz α αr αz αrr αrz αzz hx]
    · by_cases h32 : j = 3 ∧ k = 2
      · rcases h32 with ⟨rfl, rfl⟩
        rw [wp4Ricci_32 u ur uz urr urz uzz α αr αz αrr αrz αzz hx,
          wp4Ricci_23 u ur uz urr urz uzz α αr αz αrr αrz αzz hx]
      · rw [wp4Ricci_of_offDiag u ur uz urr urz uzz α αr αz αrr αrz αzz x hjk h23 h32,
          wp4Ricci_of_offDiag u ur uz urr urz uzz α αr αz αrr αrz αzz x (Ne.symm hjk)
            (by tauto) (by tauto)]

/-- Coordinate Ricci curvature tensor of `wp4Metric u α` evaluated on `TauCeti.PDE` derivatives. -/
noncomputable def wp4RicciTensor (u α : ℝ × ℝ → ℝ) (x : Fin 4 → ℝ) (j k : Fin 4) : ℝ :=
  wp4Ricci u (partialRho u) (partialZ u) (partialRho (partialRho u)) (partialZ (partialRho u))
    (partialZ (partialZ u)) α (partialRho α) (partialZ α) (partialRho (partialRho α))
    (partialZ (partialRho α)) (partialZ (partialZ α)) x j k

theorem wp4RicciTensor_def (u α : ℝ × ℝ → ℝ) (x : Fin 4 → ℝ) (j k : Fin 4) :
    wp4RicciTensor u α x j k = wp4Ricci u (partialRho u) (partialZ u) (partialRho (partialRho u))
      (partialZ (partialRho u)) (partialZ (partialZ u)) α (partialRho α) (partialZ α)
      (partialRho (partialRho α)) (partialZ (partialRho α)) (partialZ (partialZ α)) x j k := by rfl

end LeviCivitaAndRicci

/-! ### 2. Static Axisymmetric Vacuum Einstein System and Quadrature Integrability -/

section VacuumEinsteinPDE

private theorem hasDerivAt_congrPt {f g : ℝ → ℝ} {d d' x₀ : ℝ} (h : HasDerivAt f d x₀)
    (hfg : ∀ s, g s = f s) (hdd : d = d') : HasDerivAt g d' x₀ := by rwa [funext hfg, ← hdd]

/-- Right-hand side $\frac{\rho}{4}(u_\rho^2 - u_z^2 - \frac{2}{\rho} u_\rho)$ of the radial
$\alpha$-quadrature equation for a 4D Weyl–Papapetrou spacetime. -/
noncomputable def wp4AlphaRhoRhs (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 / 4) * (partialRho u p ^ 2 - partialZ u p ^ 2 - (2 / p.1) * partialRho u p)
theorem wp4AlphaRhoRhs_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wp4AlphaRhoRhs u p =
      (p.1 / 4) * (partialRho u p ^ 2 - partialZ u p ^ 2 - (2 / p.1) * partialRho u p) := by rfl

/-- Right-hand side $\frac{\rho}{2}(u_\rho u_z - \frac{1}{\rho} u_z)$ of the axial
$\alpha$-quadrature equation for a 4D Weyl–Papapetrou spacetime. -/
noncomputable def wp4AlphaZRhs (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 / 2) * (partialRho u p * partialZ u p - (1 / p.1) * partialZ u p)
theorem wp4AlphaZRhs_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wp4AlphaZRhs u p =
      (p.1 / 2) * (partialRho u p * partialZ u p - (1 / p.1) * partialZ u p) := by rfl

/-- Static axisymmetric 4D Weyl–Papapetrou vacuum Einstein PDE system on $s \subseteq \mathbb{R}^2$.
-/
def IsWp4VacuumOn (s : Set (ℝ × ℝ)) (u α : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u s ∧ ContDiffOn ℝ 2 α s ∧ IsAxisymmetricHarmonicOn u s ∧
    ∀ p ∈ s, partialRho α p = wp4AlphaRhoRhs u p ∧ partialZ α p = wp4AlphaZRhs u p

theorem isWp4VacuumOn_def (s : Set (ℝ × ℝ)) (u α : ℝ × ℝ → ℝ) :
    IsWp4VacuumOn s u α ↔ ContDiffOn ℝ 2 u s ∧ ContDiffOn ℝ 2 α s ∧ IsAxisymmetricHarmonicOn u s ∧
      ∀ p ∈ s, partialRho α p = wp4AlphaRhoRhs u p ∧ partialZ α p = wp4AlphaZRhs u p := by rfl

/-- Exact integrability identity $\partial_z P_4(u) - \partial_\rho Q_4(u) = -\frac{\rho}{2} u_z
\Delta_{\mathrm{ax}} u$ for the 4D $\alpha$-quadrature 1-form at any $C^2$ point with $\rho \neq 0$.
-/
theorem wp4AlphaRhs_integrability {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hρ : p.1 ≠ 0) :
    partialZ (wp4AlphaRhoRhs u) p - partialRho (wp4AlphaZRhs u) p =
      -(p.1 / 2) * partialZ u p * axisymmetricLaplacian u p := by
  have hur_d := (contDiffAt_partialRho hu (by norm_num)).differentiableAt one_ne_zero
  have huz_d := (contDiffAt_partialZ hu (by norm_num)).differentiableAt one_ne_zero
  have hur_z := hasDerivAt_partialZ_slice hur_d; have huz_z := hasDerivAt_partialZ_slice huz_d
  have hur_r := hasDerivAt_partialRho_slice hur_d; have huz_r := hasDerivAt_partialRho_slice huz_d
  have h1 : HasDerivAt (fun z ↦ wp4AlphaRhoRhs u (p.1, z))
      ((p.1 / 4) * ((2 * partialRho u p * partialZ (partialRho u) p -
        2 * partialZ u p * partialZ (partialZ u) p) -
        (2 / p.1) * partialZ (partialRho u) p)) p.2 :=
    hasDerivAt_congrPt
      ((((hur_z.pow 2).sub (huz_z.pow 2)).sub (hur_z.const_mul (2 / p.1))).const_mul (p.1 / 4))
      (fun _ ↦ rfl) (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
  have h_inv : HasDerivAt (fun r : ℝ ↦ 1 / r) (-(1 / p.1 ^ 2)) p.1 :=
    hasDerivAt_congrPt (hasDerivAt_inv hρ) (fun _ ↦ by simp [one_div]) (by ring)
  have h2 : HasDerivAt (fun r ↦ wp4AlphaZRhs u (r, p.2))
      ((1 / 2) * (partialRho u p * partialZ u p - (1 / p.1) * partialZ u p) +
        (p.1 / 2) * ((partialRho (partialRho u) p * partialZ u p +
          partialRho u p * partialRho (partialZ u) p) -
          (-(1 / p.1 ^ 2) * partialZ u p + (1 / p.1) * partialRho (partialZ u) p))) p.1 :=
    ((hasDerivAt_id p.1).div_const 2).mul ((hur_r.mul huz_r).sub (h_inv.mul huz_r))
  rw [partialZ_def (wp4AlphaRhoRhs u) p, h1.deriv, partialRho_def (wp4AlphaZRhs u) p, h2.deriv,
    partialRho_partialZ_comm hu, axisymmetricLaplacian_def]
  field_simp [hρ]; ring

private theorem partialRho_wp4AlphaRhoRhs_add_partialZ_wp4AlphaZRhs {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hρ : p.1 ≠ 0) :
    partialRho (wp4AlphaRhoRhs u) p + partialZ (wp4AlphaZRhs u) p =
      -(1 / 4) * (partialRho u p ^ 2 + partialZ u p ^ 2) + partialRho u p / (2 * p.1) +
        ((p.1 / 2) * partialRho u p - 1 / 2) * axisymmetricLaplacian u p := by
  have hur_d := (contDiffAt_partialRho hu (by norm_num)).differentiableAt one_ne_zero
  have huz_d := (contDiffAt_partialZ hu (by norm_num)).differentiableAt one_ne_zero
  have hur_r := hasDerivAt_partialRho_slice hur_d; have huz_r := hasDerivAt_partialRho_slice huz_d
  have hur_z := hasDerivAt_partialZ_slice hur_d; have huz_z := hasDerivAt_partialZ_slice huz_d
  have h_inv2 : HasDerivAt (fun r : ℝ ↦ 2 / r) (-(2 / p.1 ^ 2)) p.1 :=
    hasDerivAt_congrPt ((hasDerivAt_inv hρ).const_mul 2)
      (fun _ ↦ by simp [div_eq_mul_inv]) (by ring)
  have h1 : HasDerivAt (fun r ↦ wp4AlphaRhoRhs u (r, p.2))
      ((1 / 4) * (partialRho u p ^ 2 - partialZ u p ^ 2 - (2 / p.1) * partialRho u p) +
        (p.1 / 4) * ((2 * partialRho u p * partialRho (partialRho u) p -
          2 * partialZ u p * partialRho (partialZ u) p) -
          (-(2 / p.1 ^ 2) * partialRho u p + (2 / p.1) * partialRho (partialRho u) p))) p.1 :=
    ((hasDerivAt_id p.1).div_const 4).mul
      (((hasDerivAt_congrPt (hur_r.pow 2) (fun _ ↦ rfl) (by simp)).sub
        (hasDerivAt_congrPt (huz_r.pow 2) (fun _ ↦ rfl) (by simp))).sub (h_inv2.mul hur_r))
  have h2 : HasDerivAt (fun z ↦ wp4AlphaZRhs u (p.1, z))
      ((p.1 / 2) * ((partialZ (partialRho u) p * partialZ u p +
        partialRho u p * partialZ (partialZ u) p) -
        (1 / p.1) * partialZ (partialZ u) p)) p.2 :=
    ((hur_z.mul huz_z).sub (huz_z.const_mul (1 / p.1))).const_mul (p.1 / 2)
  rw [partialRho_def (wp4AlphaRhoRhs u) p, h1.deriv, partialZ_def (wp4AlphaZRhs u) p, h2.deriv,
    partialRho_partialZ_comm hu, axisymmetricLaplacian_def]
  field_simp [hρ]; ring

private theorem vacuum_of_wp4Ricci_eq_zero
    {u ur uz urr urz uzz α αr αz αrr αrz αzz : ℝ × ℝ → ℝ} {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain)
    (hR : ∀ j k : Fin 4, wp4Ricci u ur uz urr urz uzz α αr αz αrr αrz αzz x j k = 0) :
    urr (x 2, x 3) + uzz (x 2, x 3) + ur (x 2, x 3) / x 2 = 0 ∧
      αr (x 2, x 3) =
        (x 2 / 4) * (ur (x 2, x 3) ^ 2 - uz (x 2, x 3) ^ 2 - (2 / x 2) * ur (x 2, x 3)) ∧
      αz (x 2, x 3) =
        (x 2 / 2) * (ur (x 2, x 3) * uz (x 2, x 3) - (1 / x 2) * uz (x 2, x 3)) := by
  have hρ_pos : 0 < x 2 := mem_wp4Domain_iff.mp hx
  have hρ : x 2 ≠ 0 := ne_of_gt hρ_pos
  have h00 := hR 0 0; rw [wp4Ricci_00 u ur uz urr urz uzz α αr αz αrr αrz αzz hx] at h00
  have h_pre : -(Real.exp (-u (x 2, x 3) - 2 * α (x 2, x 3)) * x 2 ^ 2 / 2) ≠ 0 := by
    linarith [mul_pos (Real.exp_pos (-u (x 2, x 3) - 2 * α (x 2, x 3))) (sq_pos_of_pos hρ_pos)]
  have h_lap := (mul_eq_zero.mp h00).resolve_left h_pre
  have h23 := hR 2 3; rw [wp4Ricci_23 u ur uz urr urz uzz α αr αz αrr αrz αzz hx] at h23
  have h_αz : αz (x 2, x 3) =
      (x 2 / 2) * (ur (x 2, x 3) * uz (x 2, x 3) - (1 / x 2) * uz (x 2, x 3)) := by
    have h23' : x 2 * (αz (x 2, x 3) / x 2 + uz (x 2, x 3) / (2 * x 2) -
        (1 / 2) * ur (x 2, x 3) * uz (x 2, x 3)) = 0 := by rw [h23, mul_zero]
    have h23'' : αz (x 2, x 3) -
        (x 2 / 2) * (ur (x 2, x 3) * uz (x 2, x 3) - (1 / x 2) * uz (x 2, x 3)) =
        x 2 * (αz (x 2, x 3) / x 2 + uz (x 2, x 3) / (2 * x 2) -
          (1 / 2) * ur (x 2, x 3) * uz (x 2, x 3)) := by field_simp [hρ]; ring
    linarith
  have h22 := hR 2 2; rw [wp4Ricci_22 u ur uz urr urz uzz α αr αz αrr αrz αzz hx] at h22
  have h33 := hR 3 3; rw [wp4Ricci_33 u ur uz urr urz uzz α αr αz αrr αrz αzz hx] at h33
  have h_αr : αr (x 2, x 3) =
      (x 2 / 4) * (ur (x 2, x 3) ^ 2 - uz (x 2, x 3) ^ 2 - (2 / x 2) * ur (x 2, x 3)) := by
    have hdiff : (x 2 / 2) *
        ((-(αrr (x 2, x 3) + αzz (x 2, x 3)) + αr (x 2, x 3) / x 2 +
          ur (x 2, x 3) / x 2 - (1 / 2) * ur (x 2, x 3) ^ 2) -
        (-(αrr (x 2, x 3) + αzz (x 2, x 3)) - αr (x 2, x 3) / x 2 -
          (1 / 2) * uz (x 2, x 3) ^ 2)) = 0 := by rw [h22, h33, sub_self, mul_zero]
    have hdiff' : αr (x 2, x 3) -
        (x 2 / 4) * (ur (x 2, x 3) ^ 2 - uz (x 2, x 3) ^ 2 - (2 / x 2) * ur (x 2, x 3)) =
        (x 2 / 2) *
          ((-(αrr (x 2, x 3) + αzz (x 2, x 3)) + αr (x 2, x 3) / x 2 +
            ur (x 2, x 3) / x 2 - (1 / 2) * ur (x 2, x 3) ^ 2) -
          (-(αrr (x 2, x 3) + αzz (x 2, x 3)) - αr (x 2, x 3) / x 2 -
            (1 / 2) * uz (x 2, x 3) ^ 2)) := by field_simp [hρ]; ring
    linarith
  exact ⟨h_lap, h_αr, h_αz⟩

/-- Component-level equivalence between vanishing of `wp4Ricci` on `wp4Domain` and the 4D
axisymmetric harmonic-quadrature vacuum equations. -/
theorem wp4Ricci_eq_zero_iff_vacuum
    {u ur uz urr urz uzz α αr αz αrr αrz αzz : ℝ × ℝ → ℝ} {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain)
    (hα_lap : αrr (x 2, x 3) + αzz (x 2, x 3) =
      -(1 / 4) * (ur (x 2, x 3) ^ 2 + uz (x 2, x 3) ^ 2) + ur (x 2, x 3) / (2 * x 2)) :
    (∀ j k : Fin 4, wp4Ricci u ur uz urr urz uzz α αr αz αrr αrz αzz x j k = 0) ↔
      urr (x 2, x 3) + uzz (x 2, x 3) + ur (x 2, x 3) / x 2 = 0 ∧
        αr (x 2, x 3) =
          (x 2 / 4) * (ur (x 2, x 3) ^ 2 - uz (x 2, x 3) ^ 2 - (2 / x 2) * ur (x 2, x 3)) ∧
        αz (x 2, x 3) =
          (x 2 / 2) * (ur (x 2, x 3) * uz (x 2, x 3) - (1 / x 2) * uz (x 2, x 3)) := by
  have hρ : x 2 ≠ 0 := ne_of_gt (mem_wp4Domain_iff.mp hx)
  refine ⟨vacuum_of_wp4Ricci_eq_zero hx, ?_⟩
  rintro ⟨h_lap, h_αr, h_αz⟩ j k
  by_cases h_off : j ≠ k ∧ ¬(j = 2 ∧ k = 3) ∧ ¬(j = 3 ∧ k = 2)
  · exact wp4Ricci_of_offDiag u ur uz urr urz uzz α αr αz αrr αrz αzz x
      h_off.1 h_off.2.1 h_off.2.2
  · have hcases : j = 0 ∧ k = 0 ∨ j = 1 ∧ k = 1 ∨ j = 2 ∧ k = 2 ∨
        j = 2 ∧ k = 3 ∨ j = 3 ∧ k = 2 ∨ j = 3 ∧ k = 3 := by
      fin_cases j <;> fin_cases k <;> simp_all
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [wp4Ricci_00 u ur uz urr urz uzz α αr αz αrr αrz αzz hx, h_lap, mul_zero]
    · rw [wp4Ricci_11 u ur uz urr urz uzz α αr αz αrr αrz αzz hx, h_lap, mul_zero]
    · rw [wp4Ricci_22 u ur uz urr urz uzz α αr αz αrr αrz αzz hx, hα_lap, h_αr]
      field_simp [hρ]; ring
    · rw [wp4Ricci_23 u ur uz urr urz uzz α αr αz αrr αrz αzz hx, h_αz]; field_simp [hρ]; ring
    · rw [wp4Ricci_32 u ur uz urr urz uzz α αr αz αrr αrz αzz hx, h_αz]; field_simp [hρ]; ring
    · rw [wp4Ricci_33 u ur uz urr urz uzz α αr αz αrr αrz αzz hx, hα_lap, h_αr]
      field_simp [hρ]; ring

/-- On any open subset $s \subseteq \mathrm{meridionalHalfPlane}$, a $C^2$ pair $(u, \alpha)$ has
vanishing 4D Ricci tensor `wp4RicciTensor u α x = 0` at all points $x$ over $s$ if and only if
$(u, \alpha)$ satisfies `IsWp4VacuumOn s u α`. -/
theorem wp4RicciTensor_eq_zero_iff_isWp4VacuumOn {s : Set (ℝ × ℝ)} (hs : IsOpen s)
    (hsub : s ⊆ meridionalHalfPlane) {u α : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u s) (hα : ContDiffOn ℝ 2 α s) :
    (∀ x : Fin 4 → ℝ, (x 2, x 3) ∈ s → ∀ j k : Fin 4, wp4RicciTensor u α x j k = 0) ↔
      IsWp4VacuumOn s u α := by
  refine ⟨fun hR ↦ ⟨hu, hα, fun p hp ↦ ?_, fun p hp ↦ ?_⟩, fun ⟨_, _, hharm, hquad⟩ x hx j k ↦ ?_⟩
  · let x := mkWp4Pt 0 0 p.1 p.2
    have hxp : (x 2, x 3) = p := Prod.ext (mkWp4Pt_two 0 0 p.1 p.2) (mkWp4Pt_three 0 0 p.1 p.2)
    have hx_dom : x ∈ wp4Domain :=
      (mem_wp4Domain_mk).mpr ((mem_meridionalHalfPlane_iff p).mp (hsub hp))
    have hvac := vacuum_of_wp4Ricci_eq_zero hx_dom (fun j k ↦ by
      rw [← wp4RicciTensor_def]; exact hR x (by rwa [hxp]) j k)
    have hlap := hvac.1; simp only [x, mkWp4Pt_two, mkWp4Pt_three] at hlap
    rw [axisymmetricLaplacian_def]; linarith
  · let x := mkWp4Pt 0 0 p.1 p.2
    have hxp : (x 2, x 3) = p := Prod.ext (mkWp4Pt_two 0 0 p.1 p.2) (mkWp4Pt_three 0 0 p.1 p.2)
    have hx_dom : x ∈ wp4Domain :=
      (mem_wp4Domain_mk).mpr ((mem_meridionalHalfPlane_iff p).mp (hsub hp))
    have hvac := vacuum_of_wp4Ricci_eq_zero hx_dom (fun j k ↦ by
      rw [← wp4RicciTensor_def]; exact hR x (by rwa [hxp]) j k)
    have h2 := hvac.2.1; have h3 := hvac.2.2
    simp only [x, mkWp4Pt_two, mkWp4Pt_three] at h2 h3
    exact ⟨by rwa [wp4AlphaRhoRhs_def], by rwa [wp4AlphaZRhs_def]⟩
  · set p := (x 2, x 3)
    have hρ_pos : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp (hsub hx)
    have hx_dom : x ∈ wp4Domain := mem_wp4Domain_iff.mpr hρ_pos
    have hev_r : (fun r ↦ partialRho α (r, p.2)) =ᶠ[𝓝 p.1]
        fun r ↦ wp4AlphaRhoRhs u (r, p.2) := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hs.mem_nhds hx)] with r hr
      exact (hquad (r, p.2) hr).1
    have hev_z : (fun z ↦ partialZ α (p.1, z)) =ᶠ[𝓝 p.2]
        fun z ↦ wp4AlphaZRhs u (p.1, z) := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hs.mem_nhds hx)] with z hz
      exact (hquad (p.1, z) hz).2
    have hα_lap : partialRho (partialRho α) p + partialZ (partialZ α) p =
        -(1 / 4) * (partialRho u p ^ 2 + partialZ u p ^ 2) + partialRho u p / (2 * x 2) := by
      rw [partialRho_def (partialRho α) p, hev_r.deriv_eq, ← partialRho_def,
        partialZ_def (partialZ α) p, hev_z.deriv_eq, ← partialZ_def,
        partialRho_wp4AlphaRhoRhs_add_partialZ_wp4AlphaZRhs (hu.contDiffAt (hs.mem_nhds hx))
          hρ_pos.ne', hharm p hx]
      dsimp only [p]; ring
    have h_u_lap : partialRho (partialRho u) p + partialZ (partialZ u) p +
        partialRho u p / x 2 = 0 := by
      have hh := hharm p hx; rw [axisymmetricLaplacian_def] at hh; dsimp only [p] at hh; linarith
    rw [wp4RicciTensor_def]
    exact (wp4Ricci_eq_zero_iff_vacuum (u := u) (urz := partialZ (partialRho u))
      (α := α) (αrz := partialZ (partialRho α)) hx_dom hα_lap).mpr
      ⟨h_u_lap, (hquad p hx).1, (hquad p hx).2⟩ j k

private theorem partialRho_eq_of_uBar {u uBar : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hρ : p.1 ≠ 0) (hu_r : ∀ᶠ r in 𝓝 p.1, u (r, p.2) = 2 * Real.log r + uBar (r, p.2))
    (huBar_r : DifferentiableAt ℝ (fun r ↦ uBar (r, p.2)) p.1) :
    partialRho u p = 2 / p.1 + partialRho uBar p := by
  have h1 : HasDerivAt (fun r ↦ 2 * Real.log r + uBar (r, p.2))
      (2 / p.1 + partialRho uBar p) p.1 :=
    hasDerivAt_congrPt (((Real.hasDerivAt_log hρ).const_mul 2).add huBar_r.hasDerivAt)
      (fun _ ↦ rfl) (by rw [partialRho_def, div_eq_mul_inv])
  exact (h1.congr_of_eventuallyEq hu_r).deriv

private theorem partialZ_eq_of_uBar {u uBar : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu_z : ∀ᶠ z in 𝓝 p.2, u (p.1, z) = 2 * Real.log p.1 + uBar (p.1, z))
    (huBar_z : DifferentiableAt ℝ (fun z ↦ uBar (p.1, z)) p.2) :
    partialZ u p = partialZ uBar p := by
  have h2 : HasDerivAt (fun z ↦ 2 * Real.log p.1 + uBar (p.1, z)) (partialZ uBar p) p.2 :=
    hasDerivAt_congrPt ((hasDerivAt_const p.2 (2 * Real.log p.1)).add huBar_z.hasDerivAt)
      (fun _ ↦ rfl) (by rw [partialZ_def, zero_add])
  exact (h2.congr_of_eventuallyEq hu_z).deriv

/-- Rewritten radial quadrature equation: when $u(r, z) = 2 \log r + \bar{u}(r, z)$ and
$\partial_\rho \alpha = P_4(u)$, one has
$\partial_\rho(\alpha - \frac{1}{2}\bar{u}) = \frac{1}{2} \mathrm{quadFieldFst}(\bar{u}, \bar{u})$.
-/
theorem partialRho_sub_half_uBar {u uBar α : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hρ : p.1 ≠ 0)
    (hu_r : ∀ᶠ r in 𝓝 p.1, u (r, p.2) = 2 * Real.log r + uBar (r, p.2))
    (hu_z : ∀ᶠ z in 𝓝 p.2, u (p.1, z) = 2 * Real.log p.1 + uBar (p.1, z))
    (huBar_r : DifferentiableAt ℝ (fun r ↦ uBar (r, p.2)) p.1)
    (huBar_z : DifferentiableAt ℝ (fun z ↦ uBar (p.1, z)) p.2)
    (hα_r : DifferentiableAt ℝ (fun r ↦ α (r, p.2)) p.1)
    (hα_eq : partialRho α p = wp4AlphaRhoRhs u p) :
    partialRho (fun q ↦ α q - (1 / 2) * uBar q) p = (1 / 2) * quadFieldFst uBar uBar p := by
  have hsub : HasDerivAt (fun r ↦ α (r, p.2) - (1 / 2) * uBar (r, p.2))
      (partialRho α p - (1 / 2) * partialRho uBar p) p.1 :=
    hα_r.hasDerivAt.sub (huBar_r.hasDerivAt.const_mul (1 / 2))
  rw [partialRho_def, hsub.deriv, hα_eq, wp4AlphaRhoRhs_def, quadFieldFst_def,
    partialRho_eq_of_uBar hρ hu_r huBar_r, partialZ_eq_of_uBar hu_z huBar_z]
  field_simp [hρ]; ring

/-- Rewritten axial quadrature equation: when $u(r, z) = 2 \log r + \bar{u}(r, z)$ and
$\partial_z \alpha = Q_4(u)$, one has
$\partial_z(\alpha - \frac{1}{2}\bar{u}) = \frac{1}{2} \mathrm{quadFieldSnd}(\bar{u}, \bar{u})$. -/
theorem partialZ_sub_half_uBar {u uBar α : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hρ : p.1 ≠ 0)
    (hu_r : ∀ᶠ r in 𝓝 p.1, u (r, p.2) = 2 * Real.log r + uBar (r, p.2))
    (hu_z : ∀ᶠ z in 𝓝 p.2, u (p.1, z) = 2 * Real.log p.1 + uBar (p.1, z))
    (huBar_r : DifferentiableAt ℝ (fun r ↦ uBar (r, p.2)) p.1)
    (huBar_z : DifferentiableAt ℝ (fun z ↦ uBar (p.1, z)) p.2)
    (hα_z : DifferentiableAt ℝ (fun z ↦ α (p.1, z)) p.2)
    (hα_eq : partialZ α p = wp4AlphaZRhs u p) :
    partialZ (fun q ↦ α q - (1 / 2) * uBar q) p = (1 / 2) * quadFieldSnd uBar uBar p := by
  have hsub : HasDerivAt (fun z ↦ α (p.1, z) - (1 / 2) * uBar (p.1, z))
      (partialZ α p - (1 / 2) * partialZ uBar p) p.2 :=
    hα_z.hasDerivAt.sub (huBar_z.hasDerivAt.const_mul (1 / 2))
  rw [partialZ_def, hsub.deriv, hα_eq, wp4AlphaZRhs_def, quadFieldSnd_def,
    partialRho_eq_of_uBar hρ hu_r huBar_r, partialZ_eq_of_uBar hu_z huBar_z]
  field_simp [hρ]; ring

/-- Sufficient criterion for `IsWp4VacuumOn` on an open subset $s \subseteq
\mathrm{meridionalHalfPlane}$ from the normalized potential decomposition
$u = 2 \log \rho + \bar{u}$ and quadratic $\bar{u}$-quadrature identities. -/
theorem isWp4VacuumOn_of_uBar {s : Set (ℝ × ℝ)} (hs : IsOpen s) (hsub : s ⊆ meridionalHalfPlane)
    {u uBar α : ℝ × ℝ → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u s) (huBar_cd : ContDiffOn ℝ 2 uBar s)
    (hα_cd : ContDiffOn ℝ 2 α s) (hharm : IsAxisymmetricHarmonicOn u s)
    (hu_eq : ∀ p ∈ s, u p = 2 * Real.log p.1 + uBar p)
    (h_rho : ∀ p ∈ s,
      partialRho (fun q ↦ α q - (1 / 2) * uBar q) p = (1 / 2) * quadFieldFst uBar uBar p)
    (h_z : ∀ p ∈ s,
      partialZ (fun q ↦ α q - (1 / 2) * uBar q) p = (1 / 2) * quadFieldSnd uBar uBar p) :
    IsWp4VacuumOn s u α := by
  refine ⟨hu_cd, hα_cd, hharm, fun p hp ↦ ?_⟩
  have hρ : p.1 ≠ 0 := ((mem_meridionalHalfPlane_iff p).mp (hsub hp)).ne'
  have huBar_d : DifferentiableAt ℝ uBar p :=
    (huBar_cd.contDiffAt (hs.mem_nhds hp)).differentiableAt (by norm_num)
  have hα_d : DifferentiableAt ℝ α p :=
    (hα_cd.contDiffAt (hs.mem_nhds hp)).differentiableAt (by norm_num)
  have hu_r : ∀ᶠ r in 𝓝 p.1, u (r, p.2) = 2 * Real.log r + uBar (r, p.2) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hs.mem_nhds hp)] with r hr
    exact hu_eq (r, p.2) hr
  have hu_z : ∀ᶠ z in 𝓝 p.2, u (p.1, z) = 2 * Real.log p.1 + uBar (p.1, z) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hs.mem_nhds hp)] with z hz
    exact hu_eq (p.1, z) hz
  have hur := partialRho_eq_of_uBar hρ hu_r (hasDerivAt_partialRho_slice huBar_d).differentiableAt
  have huz := partialZ_eq_of_uBar hu_z (hasDerivAt_partialZ_slice huBar_d).differentiableAt
  have hsub_r : partialRho (fun q ↦ α q - (1 / 2) * uBar q) p =
      partialRho α p - (1 / 2) * partialRho uBar p := by
    rw [partialRho_def]
    exact ((hasDerivAt_partialRho_slice hα_d).sub
      ((hasDerivAt_partialRho_slice huBar_d).const_mul (1 / 2))).deriv
  have hsub_z : partialZ (fun q ↦ α q - (1 / 2) * uBar q) p =
      partialZ α p - (1 / 2) * partialZ uBar p := by
    rw [partialZ_def]
    exact ((hasDerivAt_partialZ_slice hα_d).sub
      ((hasDerivAt_partialZ_slice huBar_d).const_mul (1 / 2))).deriv
  have hr_eq := h_rho p hp; rw [hsub_r, quadFieldFst_def] at hr_eq
  have hz_eq := h_z p hp; rw [hsub_z, quadFieldSnd_def] at hz_eq
  constructor
  · rw [wp4AlphaRhoRhs_def, hur, huz]
    have h_alg : (p.1 / 4) * ((2 / p.1 + partialRho uBar p) ^ 2 - partialZ uBar p ^ 2 -
        (2 / p.1) * (2 / p.1 + partialRho uBar p)) =
        (1 / 2) * partialRho uBar p +
          (1 / 2) * ((p.1 / 2) * (partialRho uBar p ^ 2 - partialZ uBar p ^ 2)) := by
      field_simp [hρ]; ring
    linarith
  · rw [wp4AlphaZRhs_def, hur, huz]
    have h_alg : (p.1 / 2) * ((2 / p.1 + partialRho uBar p) * partialZ uBar p -
        (1 / p.1) * partialZ uBar p) =
        (1 / 2) * partialZ uBar p +
          (1 / 2) * ((p.1 / 2) * (partialRho uBar p * partialZ uBar p +
            partialZ uBar p * partialRho uBar p)) := by
      field_simp [hρ]; ring
    linarith

end VacuumEinsteinPDE

end Papers.arxiv_2105_13260
