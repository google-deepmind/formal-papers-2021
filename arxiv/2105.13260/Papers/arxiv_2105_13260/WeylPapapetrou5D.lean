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

public import Papers.arxiv_2105_13260.Metric5D

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# 5D Weyl–Papapetrou Levi-Civita Connection, Ricci Tensor, and Vacuum Equivalence

Levi-Civita Christoffel connection, algebraic and analytic Koszul identities, coordinate-contraction
Ricci curvature tensor, and equivalence between vanishing of the 5D Ricci tensor $R_{jk} = 0$ and
the harmonic-quadrature system `IsWp5VacuumOn` for static bi-axisymmetric 5D Weyl–Papapetrou
metrics over open subsets of `TauCeti.PDE.meridionalHalfPlane`.

## Main declarations

- **Coordinate metric derivatives & Christoffel symbols**: `wp5MetricDeriv`, `wp5MetricDeriv_symm`,
  `hasDerivAt_wp5Metric_coord`, `wp5Christoffel`, `wp5Christoffel_symm`,
  `two_mul_sum_wp5Metric_mul_wp5Christoffel`, `two_mul_sum_wp5Metric_mul_wp5Christoffel_eq_deriv`,
  `wp5ChristoffelDeriv`, `hasDerivAt_wp5Christoffel_coord`.
- **Coordinate Ricci tensor & vacuum Einstein reduction**: `wp5Ricci`, `wp5Ricci_00`,
  `wp5Ricci_11`, `wp5Ricci_22`, `wp5Ricci_33_sub_wp5Ricci_44`, `wp5Ricci_34_eq`, `wp5Ricci_43_eq`,
  `wp5Ricci_33_add_wp5Ricci_44`, `wp5Ricci_of_offDiag`, `wp5Ricci_symm`, `IsWp5VacuumOn`,
  `wp5Ricci_eq_zero_iff_vacuum`, `isWp5VacuumOn_two_log_rho`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
``, ``, and ``.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ContDiff Matrix Topology
open Filter Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

section LeviCivitaAndRicci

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

/-- Coordinate partial derivatives $\partial_\gamma g_{\mu\nu}$ of `wp5Metric u v α`. -/
noncomputable def wp5MetricDeriv (u ur uz v vr vz α αr αz : ℝ × ℝ → ℝ) (x : Fin 5 → ℝ) :
    Fin 5 → Fin 5 → Fin 5 → ℝ :=
  let p := (x 3, x 4); let ρ := x 3
  ![0, 0, 0,
    Matrix.diagonal
      ![Real.exp (-u p - v p) * (ρ ^ 2 * (ur p + vr p) - 2 * ρ), Real.exp (u p) * ur p,
        Real.exp (v p) * vr p, 2 * αr p * Real.exp (2 * α p), 2 * αr p * Real.exp (2 * α p)],
    Matrix.diagonal
      ![Real.exp (-u p - v p) * ρ ^ 2 * (uz p + vz p), Real.exp (u p) * uz p,
        Real.exp (v p) * vz p, 2 * αz p * Real.exp (2 * α p), 2 * αz p * Real.exp (2 * α p)]]

/-- Symmetry $\partial_\gamma g_{\mu\nu} = \partial_\gamma g_{\nu\mu}$ of `wp5MetricDeriv`. -/
theorem wp5MetricDeriv_symm (u ur uz v vr vz α αr αz : ℝ × ℝ → ℝ) (x : Fin 5 → ℝ)
    (γ μ ν : Fin 5) :
    wp5MetricDeriv u ur uz v vr vz α αr αz x γ μ ν =
      wp5MetricDeriv u ur uz v vr vz α αr αz x γ ν μ := by
  fin_cases γ <;> fin_cases μ <;> fin_cases ν <;> rfl

private theorem hasDerivAt_shift {g : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt g d a) :
    HasDerivAt (fun τ ↦ g (a + τ)) d 0 := by
  simpa [Function.comp_def, mul_one] using HasDerivAt.comp (0 : ℝ) (by simpa [add_zero] using h)
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_add a : HasDerivAt (fun τ : ℝ ↦ a + τ) 1 0)

private theorem hasDerivAt_congr {f g : ℝ → ℝ} {d d' : ℝ} (h : HasDerivAt f d 0)
    (hfg : ∀ s, g s = f s) (hdd : d = d') : HasDerivAt g d' 0 := by rwa [funext hfg, ← hdd]

private theorem wp5Metric_eq_of_three_four {u v α : ℝ × ℝ → ℝ} {x y : Fin 5 → ℝ}
    (h3 : y 3 = x 3) (h4 : y 4 = x 4) : wp5Metric u v α y = wp5Metric u v α x := by
  simp only [wp5Metric_def, h3, h4]

/-- Analytic check that `wp5MetricDeriv` equals the coordinate partial derivative
$\partial_\gamma g_{\mu\nu}$ of `wp5Metric u v α` at $x$. -/
theorem hasDerivAt_wp5Metric_coord {u ur uz v vr vz α αr αz : ℝ × ℝ → ℝ} {x : Fin 5 → ℝ}
    (hur : HasDerivAt (fun r ↦ u (r, x 4)) (ur (x 3, x 4)) (x 3))
    (huz : HasDerivAt (fun z ↦ u (x 3, z)) (uz (x 3, x 4)) (x 4))
    (hvr : HasDerivAt (fun r ↦ v (r, x 4)) (vr (x 3, x 4)) (x 3))
    (hvz : HasDerivAt (fun z ↦ v (x 3, z)) (vz (x 3, x 4)) (x 4))
    (hαr : HasDerivAt (fun r ↦ α (r, x 4)) (αr (x 3, x 4)) (x 3))
    (hαz : HasDerivAt (fun z ↦ α (x 3, z)) (αz (x 3, x 4)) (x 4))
    (γ μ ν : Fin 5) :
    HasDerivAt (fun s ↦ wp5Metric u v α (Function.update x γ (x γ + s)) μ ν)
      (wp5MetricDeriv u ur uz v vr vz α αr αz x γ μ ν) 0 := by
  have h_sq : HasDerivAt (fun s : ℝ ↦ (x 3 + s) ^ 2) (2 * x 3) 0 :=
    hasDerivAt_congr (hasDerivAt_shift ((hasDerivAt_id (x 3)).pow 2)) (fun _ ↦ rfl) (by simp)
  fin_cases γ
  · exact hasDerivAt_congr (hasDerivAt_const 0 (wp5Metric u v α x μ ν))
      (fun s ↦ congrFun (congrFun (wp5Metric_eq_of_three_four (x := x) (by simp) (by simp)) μ) ν)
      (by simp [wp5MetricDeriv])
  · exact hasDerivAt_congr (hasDerivAt_const 0 (wp5Metric u v α x μ ν))
      (fun s ↦ congrFun (congrFun (wp5Metric_eq_of_three_four (x := x) (by simp) (by simp)) μ) ν)
      (by simp [wp5MetricDeriv])
  · exact hasDerivAt_congr (hasDerivAt_const 0 (wp5Metric u v α x μ ν))
      (fun s ↦ congrFun (congrFun (wp5Metric_eq_of_three_four (x := x) (by simp) (by simp)) μ) ν)
      (by simp [wp5MetricDeriv])
  · fin_cases μ <;> fin_cases ν <;>
      simp only [wp5Metric_def, wp5MetricDeriv, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Function.update_of_ne,
        Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true] <;>
      (try exact hasDerivAt_const (0 : ℝ) (0 : ℝ))
    · exact hasDerivAt_congr
        (((((hasDerivAt_shift hur).neg.fun_sub (hasDerivAt_shift hvr)).exp).neg).fun_mul h_sq)
        (fun _ ↦ rfl) (by simp only [Pi.neg_apply, add_zero]; ring)
    · exact hasDerivAt_congr (hasDerivAt_shift hur).exp (fun _ ↦ rfl) (by simp only [add_zero])
    · exact hasDerivAt_congr (hasDerivAt_shift hvr).exp (fun _ ↦ rfl) (by simp only [add_zero])
    · exact hasDerivAt_congr ((hasDerivAt_shift hαr).const_mul 2).exp (fun _ ↦ rfl)
        (by simp only [add_zero]; ring)
    · exact hasDerivAt_congr ((hasDerivAt_shift hαr).const_mul 2).exp (fun _ ↦ rfl)
        (by simp only [add_zero]; ring)
  · fin_cases μ <;> fin_cases ν <;>
      simp only [wp5Metric_def, wp5MetricDeriv, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Function.update_of_ne,
        Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true] <;>
      (try exact hasDerivAt_const (0 : ℝ) (0 : ℝ))
    · exact hasDerivAt_congr
        (((((hasDerivAt_shift huz).neg.fun_sub (hasDerivAt_shift hvz)).exp).neg).mul_const
          ((x 3) ^ 2))
        (fun _ ↦ rfl) (by simp only [Pi.neg_apply, add_zero]; ring)
    · exact hasDerivAt_congr (hasDerivAt_shift huz).exp (fun _ ↦ rfl) (by simp only [add_zero])
    · exact hasDerivAt_congr (hasDerivAt_shift hvz).exp (fun _ ↦ rfl) (by simp only [add_zero])
    · exact hasDerivAt_congr ((hasDerivAt_shift hαz).const_mul 2).exp (fun _ ↦ rfl)
        (by simp only [add_zero]; ring)
    · exact hasDerivAt_congr ((hasDerivAt_shift hαz).const_mul 2).exp (fun _ ↦ rfl)
        (by simp only [add_zero]; ring)

/-- Levi-Civita Christoffel symbols $\Gamma^\gamma_{\mu\nu}$ of `wp5Metric u v α`. -/
noncomputable def wp5Christoffel (u ur uz v vr vz α αr αz : ℝ × ℝ → ℝ) (x : Fin 5 → ℝ) :
    Fin 5 → Fin 5 → Fin 5 → ℝ :=
  let p := (x 3, x 4); let ρ := x 3
  ![![![0, 0, 0, 1 / ρ - (ur p + vr p) / 2, -(uz p + vz p) / 2], 0, 0,
      ![1 / ρ - (ur p + vr p) / 2, 0, 0, 0, 0], ![-(uz p + vz p) / 2, 0, 0, 0, 0]],
    ![0, ![0, 0, 0, ur p / 2, uz p / 2], 0, ![0, ur p / 2, 0, 0, 0], ![0, uz p / 2, 0, 0, 0]],
    ![0, 0, ![0, 0, 0, vr p / 2, vz p / 2], ![0, 0, vr p / 2, 0, 0], ![0, 0, vz p / 2, 0, 0]],
    ![![Real.exp (-u p - v p - 2 * α p) * (ρ - ρ ^ 2 * (ur p + vr p) / 2), 0, 0, 0, 0],
      ![0, -(1 / 2) * Real.exp (u p - 2 * α p) * ur p, 0, 0, 0],
      ![0, 0, -(1 / 2) * Real.exp (v p - 2 * α p) * vr p, 0, 0],
      ![0, 0, 0, αr p, αz p], ![0, 0, 0, αz p, -αr p]],
    ![![-(1 / 2) * Real.exp (-u p - v p - 2 * α p) * ρ ^ 2 * (uz p + vz p), 0, 0, 0, 0],
      ![0, -(1 / 2) * Real.exp (u p - 2 * α p) * uz p, 0, 0, 0],
      ![0, 0, -(1 / 2) * Real.exp (v p - 2 * α p) * vz p, 0, 0],
      ![0, 0, 0, -αz p, αr p], ![0, 0, 0, αr p, αz p]]]

/-- Symmetry $\Gamma^\gamma_{\mu\nu} = \Gamma^\gamma_{\nu\mu}$ of `wp5Christoffel`. -/
theorem wp5Christoffel_symm (u ur uz v vr vz α αr αz : ℝ × ℝ → ℝ) (x : Fin 5 → ℝ)
    (γ μ ν : Fin 5) :
    wp5Christoffel u ur uz v vr vz α αr αz x γ μ ν =
      wp5Christoffel u ur uz v vr vz α αr αz x γ ν μ := by
  fin_cases γ <;> fin_cases μ <;> fin_cases ν <;> rfl

/-- Exact algebraic Koszul identity
$2 \sum_\gamma g_{\alpha\gamma} \Gamma^\gamma_{\mu\nu} =
\partial_\mu g_{\nu\alpha} + \partial_\nu g_{\mu\alpha} - \partial_\alpha g_{\mu\nu}$ on
`wp5Domain`. -/
theorem two_mul_sum_wp5Metric_mul_wp5Christoffel (u ur uz v vr vz α αr αz : ℝ × ℝ → ℝ)
    {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain) (α₀ μ ν : Fin 5) :
    2 * ∑ γ : Fin 5,
        wp5Metric u v α x α₀ γ * wp5Christoffel u ur uz v vr vz α αr αz x γ μ ν =
      wp5MetricDeriv u ur uz v vr vz α αr αz x μ ν α₀ +
        wp5MetricDeriv u ur uz v vr vz α αr αz x ν μ α₀ -
        wp5MetricDeriv u ur uz v vr vz α αr αz x α₀ μ ν := by
  have hρ : x 3 ≠ 0 := ne_of_gt (mem_wp5Domain_iff.mp hx)
  have he : Real.exp (2 * α (x 3, x 4)) ≠ 0 := Real.exp_ne_zero _
  rw [Finset.sum_eq_single α₀
    (fun γ _ hγ ↦ by rw [wp5Metric_apply_of_ne u v α x hγ.symm, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ α₀) h)]
  fin_cases α₀ <;> fin_cases μ <;> fin_cases ν <;>
    simp only [wp5Metric_def, wp5Christoffel, wp5MetricDeriv,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Fin.reduceFinMk, ne_eq, Fin.reduceEq, not_false_eq_true, Pi.zero_apply,
      mul_zero, add_zero, zero_add, Real.exp_sub] <;>
    field_simp [hρ, he] <;> ring

/-- Analytic Koszul identity in terms of coordinate `deriv`s of `wp5Metric u v α` on
`wp5Domain`. -/
theorem two_mul_sum_wp5Metric_mul_wp5Christoffel_eq_deriv
    {u ur uz v vr vz α αr αz : ℝ × ℝ → ℝ} {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain)
    (hur : HasDerivAt (fun r ↦ u (r, x 4)) (ur (x 3, x 4)) (x 3))
    (huz : HasDerivAt (fun z ↦ u (x 3, z)) (uz (x 3, x 4)) (x 4))
    (hvr : HasDerivAt (fun r ↦ v (r, x 4)) (vr (x 3, x 4)) (x 3))
    (hvz : HasDerivAt (fun z ↦ v (x 3, z)) (vz (x 3, x 4)) (x 4))
    (hαr : HasDerivAt (fun r ↦ α (r, x 4)) (αr (x 3, x 4)) (x 3))
    (hαz : HasDerivAt (fun z ↦ α (x 3, z)) (αz (x 3, x 4)) (x 4))
    (α₀ μ ν : Fin 5) :
    2 * ∑ γ : Fin 5,
        wp5Metric u v α x α₀ γ * wp5Christoffel u ur uz v vr vz α αr αz x γ μ ν =
      deriv (fun s ↦ wp5Metric u v α (Function.update x μ (x μ + s)) ν α₀) 0 +
        deriv (fun s ↦ wp5Metric u v α (Function.update x ν (x ν + s)) μ α₀) 0 -
        deriv (fun s ↦ wp5Metric u v α (Function.update x α₀ (x α₀ + s)) μ ν) 0 := by
  rw [(hasDerivAt_wp5Metric_coord hur huz hvr hvz hαr hαz μ ν α₀).deriv,
    (hasDerivAt_wp5Metric_coord hur huz hvr hvz hαr hαz ν μ α₀).deriv,
    (hasDerivAt_wp5Metric_coord hur huz hvr hvz hαr hαz α₀ μ ν).deriv]
  exact two_mul_sum_wp5Metric_mul_wp5Christoffel u ur uz v vr vz α αr αz hx α₀ μ ν

/-- Coordinate partial derivatives $\partial_c \Gamma^i_{jk}$ of `wp5Christoffel` at $x$. -/
noncomputable def wp5ChristoffelDeriv
    (u ur uz urr urz uzz v vr vz vrr vrz vzz α αr αz αrr αrz αzz : ℝ × ℝ → ℝ)
    (x : Fin 5 → ℝ) : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ :=
  let p := (x 3, x 4); let ρ := x 3
  let em := Real.exp (-u p - v p - 2 * α p)
  let eu := Real.exp (u p - 2 * α p); let ev := Real.exp (v p - 2 * α p)
  ![0, 0, 0,
    ![![![0, 0, 0, -1 / ρ ^ 2 - (urr p + vrr p) / 2, -(urz p + vrz p) / 2], 0, 0,
        ![-1 / ρ ^ 2 - (urr p + vrr p) / 2, 0, 0, 0, 0], ![-(urz p + vrz p) / 2, 0, 0, 0, 0]],
      ![0, ![0, 0, 0, urr p / 2, urz p / 2], 0,
        ![0, urr p / 2, 0, 0, 0], ![0, urz p / 2, 0, 0, 0]],
      ![0, 0, ![0, 0, 0, vrr p / 2, vrz p / 2],
        ![0, 0, vrr p / 2, 0, 0], ![0, 0, vrz p / 2, 0, 0]],
      ![![em * ((-ur p - vr p - 2 * αr p) * (ρ - ρ ^ 2 * (ur p + vr p) / 2) +
            (1 - ρ * (ur p + vr p) - ρ ^ 2 * (urr p + vrr p) / 2)), 0, 0, 0, 0],
        ![0, -(1 / 2) * eu * ((ur p - 2 * αr p) * ur p + urr p), 0, 0, 0],
        ![0, 0, -(1 / 2) * ev * ((vr p - 2 * αr p) * vr p + vrr p), 0, 0],
        ![0, 0, 0, αrr p, αrz p], ![0, 0, 0, αrz p, -αrr p]],
      ![![-(1 / 2) * em * ((-ur p - vr p - 2 * αr p) * ρ ^ 2 * (uz p + vz p) +
            2 * ρ * (uz p + vz p) + ρ ^ 2 * (urz p + vrz p)), 0, 0, 0, 0],
        ![0, -(1 / 2) * eu * ((ur p - 2 * αr p) * uz p + urz p), 0, 0, 0],
        ![0, 0, -(1 / 2) * ev * ((vr p - 2 * αr p) * vz p + vrz p), 0, 0],
        ![0, 0, 0, -αrz p, αrr p], ![0, 0, 0, αrr p, αrz p]]],
    ![![![0, 0, 0, -(urz p + vrz p) / 2, -(uzz p + vzz p) / 2], 0, 0,
        ![-(urz p + vrz p) / 2, 0, 0, 0, 0], ![-(uzz p + vzz p) / 2, 0, 0, 0, 0]],
      ![0, ![0, 0, 0, urz p / 2, uzz p / 2], 0,
        ![0, urz p / 2, 0, 0, 0], ![0, uzz p / 2, 0, 0, 0]],
      ![0, 0, ![0, 0, 0, vrz p / 2, vzz p / 2],
        ![0, 0, vrz p / 2, 0, 0], ![0, 0, vzz p / 2, 0, 0]],
      ![![em * ((-uz p - vz p - 2 * αz p) * (ρ - ρ ^ 2 * (ur p + vr p) / 2) -
            ρ ^ 2 * (urz p + vrz p) / 2), 0, 0, 0, 0],
        ![0, -(1 / 2) * eu * ((uz p - 2 * αz p) * ur p + urz p), 0, 0, 0],
        ![0, 0, -(1 / 2) * ev * ((vz p - 2 * αz p) * vr p + vrz p), 0, 0],
        ![0, 0, 0, αrz p, αzz p], ![0, 0, 0, αzz p, -αrz p]],
      ![![-(1 / 2) * em * ((-uz p - vz p - 2 * αz p) * ρ ^ 2 * (uz p + vz p) +
            ρ ^ 2 * (uzz p + vzz p)), 0, 0, 0, 0],
        ![0, -(1 / 2) * eu * ((uz p - 2 * αz p) * uz p + uzz p), 0, 0, 0],
        ![0, 0, -(1 / 2) * ev * ((vz p - 2 * αz p) * vz p + vzz p), 0, 0],
        ![0, 0, 0, -αzz p, αrz p], ![0, 0, 0, αrz p, αzz p]]]]

private theorem wp5Christoffel_eq_of_three_four
    {u ur uz v vr vz α αr αz : ℝ × ℝ → ℝ} {x y : Fin 5 → ℝ}
    (h3 : y 3 = x 3) (h4 : y 4 = x 4) :
    wp5Christoffel u ur uz v vr vz α αr αz y = wp5Christoffel u ur uz v vr vz α αr αz x := by
  simp only [wp5Christoffel, h3, h4]

private theorem hasDerivAt_neg_div_two {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0) :
    HasDerivAt (fun s ↦ -f s / 2) (-d / 2) 0 :=
  hasDerivAt_congr (h.div_const 2).neg (fun _ ↦ by simp [neg_div]) (by ring)

private theorem hasDerivAt_const_sub_div_two (c : ℝ) {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0) :
    HasDerivAt (fun s ↦ c - f s / 2) (-d / 2) 0 :=
  hasDerivAt_congr ((h.div_const 2).const_sub c) (fun _ ↦ rfl) (by ring)

/-- Analytic check that `wp5ChristoffelDeriv` equals the coordinate partial derivative
$\partial_c \Gamma^i_{jk}$ of `wp5Christoffel` on `wp5Domain`. -/
theorem hasDerivAt_wp5Christoffel_coord
    {u ur uz urr urz uzz v vr vz vrr vrz vzz α αr αz αrr αrz αzz : ℝ × ℝ → ℝ} {x : Fin 5 → ℝ}
    (hx : x ∈ wp5Domain)
    (hur : HasDerivAt (fun r ↦ u (r, x 4)) (ur (x 3, x 4)) (x 3))
    (huz : HasDerivAt (fun z ↦ u (x 3, z)) (uz (x 3, x 4)) (x 4))
    (hurr : HasDerivAt (fun r ↦ ur (r, x 4)) (urr (x 3, x 4)) (x 3))
    (hurz : HasDerivAt (fun z ↦ ur (x 3, z)) (urz (x 3, x 4)) (x 4))
    (huzr : HasDerivAt (fun r ↦ uz (r, x 4)) (urz (x 3, x 4)) (x 3))
    (huzz : HasDerivAt (fun z ↦ uz (x 3, z)) (uzz (x 3, x 4)) (x 4))
    (hvr : HasDerivAt (fun r ↦ v (r, x 4)) (vr (x 3, x 4)) (x 3))
    (hvz : HasDerivAt (fun z ↦ v (x 3, z)) (vz (x 3, x 4)) (x 4))
    (hvrr : HasDerivAt (fun r ↦ vr (r, x 4)) (vrr (x 3, x 4)) (x 3))
    (hvrz : HasDerivAt (fun z ↦ vr (x 3, z)) (vrz (x 3, x 4)) (x 4))
    (hvzr : HasDerivAt (fun r ↦ vz (r, x 4)) (vrz (x 3, x 4)) (x 3))
    (hvzz : HasDerivAt (fun z ↦ vz (x 3, z)) (vzz (x 3, x 4)) (x 4))
    (hαr : HasDerivAt (fun r ↦ α (r, x 4)) (αr (x 3, x 4)) (x 3))
    (hαz : HasDerivAt (fun z ↦ α (x 3, z)) (αz (x 3, x 4)) (x 4))
    (hαrr : HasDerivAt (fun r ↦ αr (r, x 4)) (αrr (x 3, x 4)) (x 3))
    (hαrz : HasDerivAt (fun z ↦ αr (x 3, z)) (αrz (x 3, x 4)) (x 4))
    (hαzr : HasDerivAt (fun r ↦ αz (r, x 4)) (αrz (x 3, x 4)) (x 3))
    (hαzz : HasDerivAt (fun z ↦ αz (x 3, z)) (αzz (x 3, x 4)) (x 4))
    (c i j k : Fin 5) :
    HasDerivAt
      (fun s ↦ wp5Christoffel u ur uz v vr vz α αr αz (Function.update x c (x c + s)) i j k)
      (wp5ChristoffelDeriv u ur uz urr urz uzz v vr vz vrr vrz vzz α αr αz αrr αrz αzz
        x c i j k) 0 := by
  have hρ : x 3 ≠ 0 := ne_of_gt (mem_wp5Domain_iff.mp hx)
  have h_id : HasDerivAt (fun s : ℝ ↦ x 3 + s) 1 0 := hasDerivAt_shift (hasDerivAt_id (x 3))
  have h_inv : HasDerivAt (fun s : ℝ ↦ 1 / (x 3 + s)) (-1 / (x 3) ^ 2) 0 :=
    hasDerivAt_congr (h_id.inv (by simpa using hρ)) (fun _ ↦ by simp [one_div]) (by simp [add_zero])
  have h_sq : HasDerivAt (fun s : ℝ ↦ (x 3 + s) ^ 2) (2 * x 3) 0 :=
    hasDerivAt_congr (hasDerivAt_shift ((hasDerivAt_id (x 3)).pow 2)) (fun _ ↦ rfl) (by simp)
  have h_uvrr := (hasDerivAt_shift hurr).fun_add (hasDerivAt_shift hvrr)
  have h_uvzr := (hasDerivAt_shift huzr).fun_add (hasDerivAt_shift hvzr)
  have h_uvrz := (hasDerivAt_shift hurz).fun_add (hasDerivAt_shift hvrz)
  have h_uvzz := (hasDerivAt_shift huzz).fun_add (hasDerivAt_shift hvzz)
  fin_cases c
  · exact hasDerivAt_congr
      (hasDerivAt_const 0 (wp5Christoffel u ur uz v vr vz α αr αz x i j k))
      (fun s ↦ congrFun (congrFun (congrFun
        (wp5Christoffel_eq_of_three_four (x := x) (by simp) (by simp)) i) j) k)
      (by simp [wp5ChristoffelDeriv])
  · exact hasDerivAt_congr
      (hasDerivAt_const 0 (wp5Christoffel u ur uz v vr vz α αr αz x i j k))
      (fun s ↦ congrFun (congrFun (congrFun
        (wp5Christoffel_eq_of_three_four (x := x) (by simp) (by simp)) i) j) k)
      (by simp [wp5ChristoffelDeriv])
  · exact hasDerivAt_congr
      (hasDerivAt_const 0 (wp5Christoffel u ur uz v vr vz α αr αz x i j k))
      (fun s ↦ congrFun (congrFun (congrFun
        (wp5Christoffel_eq_of_three_four (x := x) (by simp) (by simp)) i) j) k)
      (by simp [wp5ChristoffelDeriv])
  · have h_em_r : HasDerivAt
        (fun s : ℝ ↦ Real.exp (-u (x 3 + s, x 4) - v (x 3 + s, x 4) - 2 * α (x 3 + s, x 4)))
        (Real.exp (-u (x 3, x 4) - v (x 3, x 4) - 2 * α (x 3, x 4)) *
          (-ur (x 3, x 4) - vr (x 3, x 4) - 2 * αr (x 3, x 4))) 0 := by
      simpa [Pi.neg_apply, add_zero] using
        (((hasDerivAt_shift hur).neg.fun_sub (hasDerivAt_shift hvr)).fun_sub
          ((hasDerivAt_shift hαr).const_mul 2)).exp
    have h_eu_r : HasDerivAt (fun s : ℝ ↦ Real.exp (u (x 3 + s, x 4) - 2 * α (x 3 + s, x 4)))
        (Real.exp (u (x 3, x 4) - 2 * α (x 3, x 4)) * (ur (x 3, x 4) - 2 * αr (x 3, x 4))) 0 := by
      simpa [add_zero] using
        ((hasDerivAt_shift hur).fun_sub ((hasDerivAt_shift hαr).const_mul 2)).exp
    have h_ev_r : HasDerivAt (fun s : ℝ ↦ Real.exp (v (x 3 + s, x 4) - 2 * α (x 3 + s, x 4)))
        (Real.exp (v (x 3, x 4) - 2 * α (x 3, x 4)) * (vr (x 3, x 4) - 2 * αr (x 3, x 4))) 0 := by
      simpa [add_zero] using
        ((hasDerivAt_shift hvr).fun_sub ((hasDerivAt_shift hαr).const_mul 2)).exp
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [wp5Christoffel, wp5ChristoffelDeriv, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
        Function.update_of_ne, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
        Pi.zero_apply] <;>
      (try exact hasDerivAt_const (0 : ℝ) (0 : ℝ)) <;>
      (try exact hasDerivAt_shift hαrr) <;> (try exact hasDerivAt_shift hαzr) <;>
      (try exact (hasDerivAt_shift hαrr).neg) <;> (try exact (hasDerivAt_shift hαzr).neg) <;>
      (try exact (hasDerivAt_shift hurr).div_const 2) <;>
      (try exact (hasDerivAt_shift huzr).div_const 2) <;>
      (try exact (hasDerivAt_shift hvrr).div_const 2) <;>
      (try exact (hasDerivAt_shift hvzr).div_const 2) <;>
      (try exact hasDerivAt_neg_div_two h_uvzr) <;>
      (try exact h_inv.fun_sub (h_uvrr.div_const 2))
    · convert h_em_r.fun_mul (h_id.fun_sub ((h_sq.fun_mul h_uvrr).div_const 2)) using 1
      simp only [add_zero]; ring
    · convert (h_eu_r.const_mul (-(1 / 2 : ℝ))).fun_mul (hasDerivAt_shift hurr) using 1
      simp only [add_zero]; ring
    · convert (h_ev_r.const_mul (-(1 / 2 : ℝ))).fun_mul (hasDerivAt_shift hvrr) using 1
      simp only [add_zero]; ring
    · convert ((h_em_r.const_mul (-(1 / 2 : ℝ))).fun_mul h_sq).fun_mul h_uvzr using 1
      simp only [add_zero]; ring
    · convert (h_eu_r.const_mul (-(1 / 2 : ℝ))).fun_mul (hasDerivAt_shift huzr) using 1
      simp only [add_zero]; ring
    · convert (h_ev_r.const_mul (-(1 / 2 : ℝ))).fun_mul (hasDerivAt_shift hvzr) using 1
      simp only [add_zero]; ring
  · have h_em_z : HasDerivAt
        (fun s : ℝ ↦ Real.exp (-u (x 3, x 4 + s) - v (x 3, x 4 + s) - 2 * α (x 3, x 4 + s)))
        (Real.exp (-u (x 3, x 4) - v (x 3, x 4) - 2 * α (x 3, x 4)) *
          (-uz (x 3, x 4) - vz (x 3, x 4) - 2 * αz (x 3, x 4))) 0 := by
      simpa [Pi.neg_apply, add_zero] using
        (((hasDerivAt_shift huz).neg.fun_sub (hasDerivAt_shift hvz)).fun_sub
          ((hasDerivAt_shift hαz).const_mul 2)).exp
    have h_eu_z : HasDerivAt (fun s : ℝ ↦ Real.exp (u (x 3, x 4 + s) - 2 * α (x 3, x 4 + s)))
        (Real.exp (u (x 3, x 4) - 2 * α (x 3, x 4)) * (uz (x 3, x 4) - 2 * αz (x 3, x 4))) 0 := by
      simpa [add_zero] using
        ((hasDerivAt_shift huz).fun_sub ((hasDerivAt_shift hαz).const_mul 2)).exp
    have h_ev_z : HasDerivAt (fun s : ℝ ↦ Real.exp (v (x 3, x 4 + s) - 2 * α (x 3, x 4 + s)))
        (Real.exp (v (x 3, x 4) - 2 * α (x 3, x 4)) * (vz (x 3, x 4) - 2 * αz (x 3, x 4))) 0 := by
      simpa [add_zero] using
        ((hasDerivAt_shift hvz).fun_sub ((hasDerivAt_shift hαz).const_mul 2)).exp
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [wp5Christoffel, wp5ChristoffelDeriv, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
        Function.update_of_ne, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
        Pi.zero_apply] <;>
      (try exact hasDerivAt_const (0 : ℝ) (0 : ℝ)) <;>
      (try exact hasDerivAt_shift hαrz) <;> (try exact hasDerivAt_shift hαzz) <;>
      (try exact (hasDerivAt_shift hαrz).neg) <;> (try exact (hasDerivAt_shift hαzz).neg) <;>
      (try exact (hasDerivAt_shift hurz).div_const 2) <;>
      (try exact (hasDerivAt_shift huzz).div_const 2) <;>
      (try exact (hasDerivAt_shift hvrz).div_const 2) <;>
      (try exact (hasDerivAt_shift hvzz).div_const 2) <;>
      (try exact hasDerivAt_neg_div_two h_uvzz) <;>
      (try exact hasDerivAt_const_sub_div_two (1 / x 3) h_uvrz)
    · convert h_em_z.fun_mul (((h_uvrz.const_mul ((x 3) ^ 2)).div_const 2).const_sub (x 3)) using 1
      simp only [add_zero]; ring
    · convert (h_eu_z.const_mul (-(1 / 2 : ℝ))).fun_mul (hasDerivAt_shift hurz) using 1
      simp only [add_zero]; ring
    · convert (h_ev_z.const_mul (-(1 / 2 : ℝ))).fun_mul (hasDerivAt_shift hvrz) using 1
      simp only [add_zero]; ring
    · convert ((h_em_z.const_mul (-(1 / 2 : ℝ))).mul_const ((x 3) ^ 2)).fun_mul h_uvzz using 1
      simp only [add_zero]; ring
    · convert (h_eu_z.const_mul (-(1 / 2 : ℝ))).fun_mul (hasDerivAt_shift huzz) using 1
      simp only [add_zero]; ring
    · convert (h_ev_z.const_mul (-(1 / 2 : ℝ))).fun_mul (hasDerivAt_shift hvzz) using 1
      simp only [add_zero]; ring

/-- Coordinate Ricci curvature tensor
$R_{jk} = \sum_i \left(\partial_i \Gamma^i_{jk} - \partial_k \Gamma^i_{ji} +
\sum_m (\Gamma^i_{im} \Gamma^m_{jk} - \Gamma^i_{km} \Gamma^m_{ji})\right)$ of `wp5Metric u v α`
defined directly via coordinate `deriv`s of `wp5Christoffel`. -/
noncomputable def wp5Ricci (u v α : ℝ × ℝ → ℝ) (x : Fin 5 → ℝ) (j k : Fin 5) : ℝ :=
  let Γ := wp5Christoffel u (partialRho u) (partialZ u) v (partialRho v) (partialZ v)
    α (partialRho α) (partialZ α)
  ∑ i : Fin 5,
    (deriv (fun s ↦ Γ (Function.update x i (x i + s)) i j k) 0 -
      deriv (fun s ↦ Γ (Function.update x k (x k + s)) i j i) 0 +
      ∑ m : Fin 5, (Γ x i i m * Γ x m j k - Γ x i k m * Γ x m j i))

theorem wp5Ricci_def (u v α : ℝ × ℝ → ℝ) (x : Fin 5 → ℝ) (j k : Fin 5) :
    wp5Ricci u v α x j k =
      let Γ := wp5Christoffel u (partialRho u) (partialZ u) v (partialRho v) (partialZ v)
        α (partialRho α) (partialZ α)
      ∑ i : Fin 5,
        (deriv (fun s ↦ Γ (Function.update x i (x i + s)) i j k) 0 -
          deriv (fun s ↦ Γ (Function.update x k (x k + s)) i j i) 0 +
          ∑ m : Fin 5, (Γ x i i m * Γ x m j k - Γ x i k m * Γ x m j i)) := by rfl

private theorem wp5Ricci_eq_christoffelDeriv {u v α : ℝ × ℝ → ℝ} {x : Fin 5 → ℝ}
    (hx : x ∈ wp5Domain)
    (hu : ContDiffAt ℝ 2 u (x 3, x 4)) (hv : ContDiffAt ℝ 2 v (x 3, x 4))
    (hα : ContDiffAt ℝ 2 α (x 3, x 4)) (j k : Fin 5) :
    wp5Ricci u v α x j k =
      let Γ := wp5Christoffel u (partialRho u) (partialZ u) v (partialRho v) (partialZ v)
        α (partialRho α) (partialZ α) x
      let dΓ := wp5ChristoffelDeriv
        u (partialRho u) (partialZ u) (partialRho (partialRho u)) (partialZ (partialRho u))
          (partialZ (partialZ u))
        v (partialRho v) (partialZ v) (partialRho (partialRho v)) (partialZ (partialRho v))
          (partialZ (partialZ v))
        α (partialRho α) (partialZ α) (partialRho (partialRho α)) (partialZ (partialRho α))
          (partialZ (partialZ α)) x
      ∑ i : Fin 5, (dΓ i i j k - dΓ k i j i +
        ∑ m : Fin 5, (Γ i i m * Γ m j k - Γ i k m * Γ m j i)) := by
  have hd (c i a b : Fin 5) := (hasDerivAt_wp5Christoffel_coord hx
    (hasDerivAt_partialRho_slice (hu.differentiableAt (by norm_num)))
    (hasDerivAt_partialZ_slice (hu.differentiableAt (by norm_num)))
    (hasDerivAt_pRho_rho hu) (hasDerivAt_pRho_z hu)
    (partialRho_partialZ_comm hu ▸ hasDerivAt_pZ_rho hu) (hasDerivAt_pZ_z hu)
    (hasDerivAt_partialRho_slice (hv.differentiableAt (by norm_num)))
    (hasDerivAt_partialZ_slice (hv.differentiableAt (by norm_num)))
    (hasDerivAt_pRho_rho hv) (hasDerivAt_pRho_z hv)
    (partialRho_partialZ_comm hv ▸ hasDerivAt_pZ_rho hv) (hasDerivAt_pZ_z hv)
    (hasDerivAt_partialRho_slice (hα.differentiableAt (by norm_num)))
    (hasDerivAt_partialZ_slice (hα.differentiableAt (by norm_num)))
    (hasDerivAt_pRho_rho hα) (hasDerivAt_pRho_z hα)
    (partialRho_partialZ_comm hα ▸ hasDerivAt_pZ_rho hα) (hasDerivAt_pZ_z hα)
    c i a b).deriv
  rw [wp5Ricci_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hd i i j k, hd k i j i]

/-- Exact $(0, 0)$ component of `wp5Ricci` on `wp5Domain`. -/
theorem wp5Ricci_00 {u v α : ℝ × ℝ → ℝ} {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain)
    (hu : ContDiffAt ℝ 2 u (x 3, x 4)) (hv : ContDiffAt ℝ 2 v (x 3, x 4))
    (hα : ContDiffAt ℝ 2 α (x 3, x 4)) :
    wp5Ricci u v α x 0 0 =
      -(1 / 2) * Real.exp (-u (x 3, x 4) - v (x 3, x 4) - 2 * α (x 3, x 4)) * (x 3) ^ 2 *
        (axisymmetricLaplacian u (x 3, x 4) + axisymmetricLaplacian v (x 3, x 4)) := by
  rw [wp5Ricci_eq_christoffelDeriv hx hu hv hα]
  simp only [Fin.sum_univ_five, wp5Christoffel, wp5ChristoffelDeriv, axisymmetricLaplacian_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Pi.zero_apply]
  field_simp [ne_of_gt (mem_wp5Domain_iff.mp hx)]; ring

/-- Exact $(1, 1)$ component of `wp5Ricci` on `wp5Domain`. -/
theorem wp5Ricci_11 {u v α : ℝ × ℝ → ℝ} {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain)
    (hu : ContDiffAt ℝ 2 u (x 3, x 4)) (hv : ContDiffAt ℝ 2 v (x 3, x 4))
    (hα : ContDiffAt ℝ 2 α (x 3, x 4)) :
    wp5Ricci u v α x 1 1 =
      -(1 / 2) * Real.exp (u (x 3, x 4) - 2 * α (x 3, x 4)) *
        axisymmetricLaplacian u (x 3, x 4) := by
  rw [wp5Ricci_eq_christoffelDeriv hx hu hv hα]
  simp only [Fin.sum_univ_five, wp5Christoffel, wp5ChristoffelDeriv, axisymmetricLaplacian_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Pi.zero_apply]
  field_simp [ne_of_gt (mem_wp5Domain_iff.mp hx)]; ring

/-- Exact $(2, 2)$ component of `wp5Ricci` on `wp5Domain`. -/
theorem wp5Ricci_22 {u v α : ℝ × ℝ → ℝ} {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain)
    (hu : ContDiffAt ℝ 2 u (x 3, x 4)) (hv : ContDiffAt ℝ 2 v (x 3, x 4))
    (hα : ContDiffAt ℝ 2 α (x 3, x 4)) :
    wp5Ricci u v α x 2 2 =
      -(1 / 2) * Real.exp (v (x 3, x 4) - 2 * α (x 3, x 4)) *
        axisymmetricLaplacian v (x 3, x 4) := by
  rw [wp5Ricci_eq_christoffelDeriv hx hu hv hα]
  simp only [Fin.sum_univ_five, wp5Christoffel, wp5ChristoffelDeriv, axisymmetricLaplacian_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Pi.zero_apply]
  field_simp [ne_of_gt (mem_wp5Domain_iff.mp hx)]; ring

/-- Difference $R_{33} - R_{44} = \frac{2}{\rho}(\alpha_\rho - P_5(u, v))$ on `wp5Domain`. -/
theorem wp5Ricci_33_sub_wp5Ricci_44 {u v α : ℝ × ℝ → ℝ} {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain)
    (hu : ContDiffAt ℝ 2 u (x 3, x 4)) (hv : ContDiffAt ℝ 2 v (x 3, x 4))
    (hα : ContDiffAt ℝ 2 α (x 3, x 4)) :
    wp5Ricci u v α x 3 3 - wp5Ricci u v α x 4 4 =
      (2 / x 3) * (partialRho α (x 3, x 4) - wp5AlphaRhoRhs u v (x 3, x 4)) := by
  rw [wp5Ricci_eq_christoffelDeriv hx hu hv hα, wp5Ricci_eq_christoffelDeriv hx hu hv hα]
  simp only [Fin.sum_univ_five, wp5Christoffel, wp5ChristoffelDeriv, wp5AlphaRhoRhs_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Pi.zero_apply]
  field_simp [ne_of_gt (mem_wp5Domain_iff.mp hx)]; ring

/-- Off-diagonal component $R_{34} = \frac{1}{\rho}(\alpha_z - Q_5(u, v))$ on `wp5Domain`. -/
theorem wp5Ricci_34_eq {u v α : ℝ × ℝ → ℝ} {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain)
    (hu : ContDiffAt ℝ 2 u (x 3, x 4)) (hv : ContDiffAt ℝ 2 v (x 3, x 4))
    (hα : ContDiffAt ℝ 2 α (x 3, x 4)) :
    wp5Ricci u v α x 3 4 =
      (1 / x 3) * (partialZ α (x 3, x 4) - wp5AlphaZRhs u v (x 3, x 4)) := by
  rw [wp5Ricci_eq_christoffelDeriv hx hu hv hα]
  simp only [Fin.sum_univ_five, wp5Christoffel, wp5ChristoffelDeriv, wp5AlphaZRhs_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Pi.zero_apply]
  field_simp [ne_of_gt (mem_wp5Domain_iff.mp hx)]; ring

/-- Off-diagonal component $R_{43} = \frac{1}{\rho}(\alpha_z - Q_5(u, v))$ on `wp5Domain`. -/
theorem wp5Ricci_43_eq {u v α : ℝ × ℝ → ℝ} {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain)
    (hu : ContDiffAt ℝ 2 u (x 3, x 4)) (hv : ContDiffAt ℝ 2 v (x 3, x 4))
    (hα : ContDiffAt ℝ 2 α (x 3, x 4)) :
    wp5Ricci u v α x 4 3 =
      (1 / x 3) * (partialZ α (x 3, x 4) - wp5AlphaZRhs u v (x 3, x 4)) := by
  rw [wp5Ricci_eq_christoffelDeriv hx hu hv hα]
  simp only [Fin.sum_univ_five, wp5Christoffel, wp5ChristoffelDeriv, wp5AlphaZRhs_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Pi.zero_apply]
  field_simp [ne_of_gt (mem_wp5Domain_iff.mp hx)]; ring

/-- Trace $R_{33} + R_{44}$ on the $(\rho, z)$ meridional half-plane. -/
theorem wp5Ricci_33_add_wp5Ricci_44 {u v α : ℝ × ℝ → ℝ} {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain)
    (hu : ContDiffAt ℝ 2 u (x 3, x 4)) (hv : ContDiffAt ℝ 2 v (x 3, x 4))
    (hα : ContDiffAt ℝ 2 α (x 3, x 4)) :
    wp5Ricci u v α x 3 3 + wp5Ricci u v α x 4 4 =
      -2 * (partialRho (partialRho α) (x 3, x 4) + partialZ (partialZ α) (x 3, x 4)) +
        (partialRho u (x 3, x 4) + partialRho v (x 3, x 4)) / x 3 -
        (1 / 2) * (partialRho u (x 3, x 4) ^ 2 + partialZ u (x 3, x 4) ^ 2 +
          partialRho v (x 3, x 4) ^ 2 + partialZ v (x 3, x 4) ^ 2 +
          partialRho u (x 3, x 4) * partialRho v (x 3, x 4) +
          partialZ u (x 3, x 4) * partialZ v (x 3, x 4)) := by
  have hρ : x 3 ≠ 0 := ne_of_gt (mem_wp5Domain_iff.mp hx)
  rw [wp5Ricci_eq_christoffelDeriv hx hu hv hα, wp5Ricci_eq_christoffelDeriv hx hu hv hα]
  simp only [Fin.sum_univ_five, wp5Christoffel, wp5ChristoffelDeriv,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Pi.zero_apply]
  field_simp [hρ]; ring

/-- Every off-diagonal component of `wp5Ricci` vanishes except $(3, 4)$ and $(4, 3)$. -/
theorem wp5Ricci_of_offDiag {u v α : ℝ × ℝ → ℝ} {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain)
    (hu : ContDiffAt ℝ 2 u (x 3, x 4)) (hv : ContDiffAt ℝ 2 v (x 3, x 4))
    (hα : ContDiffAt ℝ 2 α (x 3, x 4)) {j k : Fin 5} (hjk : j ≠ k)
    (h34 : ¬(j = 3 ∧ k = 4)) (h43 : ¬(j = 4 ∧ k = 3)) :
    wp5Ricci u v α x j k = 0 := by
  rw [wp5Ricci_eq_christoffelDeriv hx hu hv hα]
  fin_cases j <;> fin_cases k <;>
    (try exact absurd rfl hjk) <;>
    (try exact absurd ⟨rfl, rfl⟩ h34) <;>
    (try exact absurd ⟨rfl, rfl⟩ h43) <;>
    (simp only [Fin.sum_univ_five, wp5Christoffel, wp5ChristoffelDeriv,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Fin.reduceFinMk, Pi.zero_apply]; ring)

/-- Symmetry $R_{jk} = R_{kj}$ of `wp5Ricci` on `wp5Domain`. -/
theorem wp5Ricci_symm {u v α : ℝ × ℝ → ℝ} {x : Fin 5 → ℝ} (hx : x ∈ wp5Domain)
    (hu : ContDiffAt ℝ 2 u (x 3, x 4)) (hv : ContDiffAt ℝ 2 v (x 3, x 4))
    (hα : ContDiffAt ℝ 2 α (x 3, x 4)) (j k : Fin 5) :
    wp5Ricci u v α x j k = wp5Ricci u v α x k j := by
  by_cases hjk : j = k
  · subst hjk; rfl
  · by_cases h34 : j = 3 ∧ k = 4
    · rcases h34 with ⟨rfl, rfl⟩; rw [wp5Ricci_34_eq hx hu hv hα, wp5Ricci_43_eq hx hu hv hα]
    · by_cases h43 : j = 4 ∧ k = 3
      · rcases h43 with ⟨rfl, rfl⟩; rw [wp5Ricci_43_eq hx hu hv hα, wp5Ricci_34_eq hx hu hv hα]
      · rw [wp5Ricci_of_offDiag hx hu hv hα hjk h34 h43,
          wp5Ricci_of_offDiag hx hu hv hα (Ne.symm hjk) (by tauto) (by tauto)]

/-- The 5D static bi-axisymmetric Weyl–Papapetrou vacuum system on $s \subseteq \mathbb{R}^2$:
$u, v, \alpha$ are $C^2$ on $s$, $u$ and $v$ satisfy `IsAxisymmetricHarmonicOn` on $s$, and
$\alpha$ satisfies the quadrature system $\alpha_\rho = P_5(u, v)$ and $\alpha_z = Q_5(u, v)$ on
$s$. -/
def IsWp5VacuumOn (s : Set (ℝ × ℝ)) (u v α : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u s ∧ ContDiffOn ℝ 2 v s ∧ ContDiffOn ℝ 2 α s ∧
    IsAxisymmetricHarmonicOn u s ∧ IsAxisymmetricHarmonicOn v s ∧
    ∀ p ∈ s, partialRho α p = wp5AlphaRhoRhs u v p ∧ partialZ α p = wp5AlphaZRhs u v p

theorem isWp5VacuumOn_def (s : Set (ℝ × ℝ)) (u v α : ℝ × ℝ → ℝ) :
    IsWp5VacuumOn s u v α ↔
      ContDiffOn ℝ 2 u s ∧ ContDiffOn ℝ 2 v s ∧ ContDiffOn ℝ 2 α s ∧
        IsAxisymmetricHarmonicOn u s ∧ IsAxisymmetricHarmonicOn v s ∧
        ∀ p ∈ s, partialRho α p = wp5AlphaRhoRhs u v p ∧ partialZ α p = wp5AlphaZRhs u v p := by
  rfl

/-- Equivalence between vanishing of the 5D Ricci tensor `wp5Ricci u v α x` over an open subset
$s \subseteq \{\rho > 0\}$ and the reduced harmonic-quadrature system `IsWp5VacuumOn s u v α`. -/
theorem wp5Ricci_eq_zero_iff_vacuum {s : Set (ℝ × ℝ)} (hs : IsOpen s)
    (hρ : s ⊆ meridionalHalfPlane) {u v α : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u s) (hv : ContDiffOn ℝ 2 v s) (hα : ContDiffOn ℝ 2 α s) :
    (∀ x : Fin 5 → ℝ, (x 3, x 4) ∈ s → ∀ j k : Fin 5, wp5Ricci u v α x j k = 0) ↔
      IsWp5VacuumOn s u v α := by
  rw [isWp5VacuumOn_def]
  have h_pt (p : ℝ × ℝ) (hp : p ∈ s) :
      let x := mkWp5Pt 0 0 0 p.1 p.2
      x ∈ wp5Domain ∧ x 3 = p.1 ∧ (x 3, x 4) = p ∧ (x 3, x 4) ∈ s ∧
        ContDiffAt ℝ 2 u (x 3, x 4) ∧ ContDiffAt ℝ 2 v (x 3, x 4) ∧
        ContDiffAt ℝ 2 α (x 3, x 4) := by
    have hp_pos : 0 < p.1 := hρ hp
    refine ⟨by simpa [mem_wp5Domain_iff] using hp_pos, by simp, by simp, by simpa using hp,
      ?_, ?_, ?_⟩
    · simpa using hu.contDiffAt (hs.mem_nhds hp)
    · simpa using hv.contDiffAt (hs.mem_nhds hp)
    · simpa using hα.contDiffAt (hs.mem_nhds hp)
  refine ⟨fun hR ↦ ⟨hu, hv, hα, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩,
    fun ⟨_, _, _, hdu, hdv, hquad⟩ x hx j k ↦ ?_⟩
  · obtain ⟨hxd, _, hxp, hxs, hua, hva, hαa⟩ := h_pt p hp
    have h11 := wp5Ricci_11 hxd hua hva hαa
    rw [hR _ hxs 1 1, hxp] at h11; nlinarith [Real.exp_pos (u p - 2 * α p)]
  · obtain ⟨hxd, _, hxp, hxs, hua, hva, hαa⟩ := h_pt p hp
    have h22 := wp5Ricci_22 hxd hua hva hαa
    rw [hR _ hxs 2 2, hxp] at h22; nlinarith [Real.exp_pos (v p - 2 * α p)]
  · obtain ⟨hxd, hx3, hxp, hxs, hua, hva, hαa⟩ := h_pt p hp
    have hsub := wp5Ricci_33_sub_wp5Ricci_44 hxd hua hva hαa
    have h34 := wp5Ricci_34_eq hxd hua hva hαa
    rw [hR _ hxs 3 3, hR _ hxs 4 4, sub_self, hxp, hx3] at hsub
    rw [hR _ hxs 3 4, hxp, hx3] at h34
    have hp_pos : 0 < p.1 := hρ hp
    exact ⟨by nlinarith [div_pos two_pos hp_pos], by nlinarith [div_pos one_pos hp_pos]⟩
  · set p := (x 3, x 4)
    have hp_pos : 0 < p.1 := hρ hx
    have hx_dom : x ∈ wp5Domain := mem_wp5Domain_iff.mpr hp_pos
    have hu_at : ContDiffAt ℝ 2 u p := hu.contDiffAt (hs.mem_nhds hx)
    have hv_at : ContDiffAt ℝ 2 v p := hv.contDiffAt (hs.mem_nhds hx)
    have hα_at : ContDiffAt ℝ 2 α p := hα.contDiffAt (hs.mem_nhds hx)
    obtain ⟨hαr_p, hαz_p⟩ := hquad p hx
    have hαrr : partialRho (partialRho α) p = partialRho (wp5AlphaRhoRhs u v) p :=
      partialRho_congr_open hs (fun q hq ↦ (hquad q hq).1) hx
    have hαzz : partialZ (partialZ α) p = partialZ (wp5AlphaZRhs u v) p :=
      partialZ_congr_open hs (fun q hq ↦ (hquad q hq).2) hx
    have h_div := partialRho_wp5AlphaRhoRhs_add_partialZ_wp5AlphaZRhs hp_pos.ne' hu_at hv_at
    rw [hdu p hx, hdv p hx] at h_div
    have h_sum34 : wp5Ricci u v α x 3 3 + wp5Ricci u v α x 4 4 = 0 := by
      rw [wp5Ricci_33_add_wp5Ricci_44 hx_dom hu_at hv_at hα_at, show (x 3, x 4) = p from rfl,
        show x 3 = p.1 from rfl, hαrr, hαzz, h_div]
      field_simp [hp_pos.ne']; ring
    have h_sub34 : wp5Ricci u v α x 3 3 - wp5Ricci u v α x 4 4 = 0 := by
      rw [wp5Ricci_33_sub_wp5Ricci_44 hx_dom hu_at hv_at hα_at, hαr_p, sub_self, mul_zero]
    have h33 : wp5Ricci u v α x 3 3 = 0 := by linarith
    have h44 : wp5Ricci u v α x 4 4 = 0 := by linarith
    have h34 : wp5Ricci u v α x 3 4 = 0 := by
      rw [wp5Ricci_34_eq hx_dom hu_at hv_at hα_at, hαz_p, sub_self, mul_zero]
    have h43 : wp5Ricci u v α x 4 3 = 0 := by
      rw [wp5Ricci_43_eq hx_dom hu_at hv_at hα_at, hαz_p, sub_self, mul_zero]
    have h00 : wp5Ricci u v α x 0 0 = 0 := by
      rw [wp5Ricci_00 hx_dom hu_at hv_at hα_at, hdu p hx, hdv p hx]; ring
    have h11 : wp5Ricci u v α x 1 1 = 0 := by
      rw [wp5Ricci_11 hx_dom hu_at hv_at hα_at, hdu p hx]; ring
    have h22 : wp5Ricci u v α x 2 2 = 0 := by
      rw [wp5Ricci_22 hx_dom hu_at hv_at hα_at, hdv p hx]; ring
    by_cases hjk : j = k
    · subst hjk; fin_cases j <;> assumption
    · by_cases h_34 : j = 3 ∧ k = 4
      · rcases h_34 with ⟨rfl, rfl⟩; exact h34
      · by_cases h_43 : j = 4 ∧ k = 3
        · rcases h_43 with ⟨rfl, rfl⟩; exact h43
        · exact wp5Ricci_of_offDiag hx_dom hu_at hv_at hα_at hjk h_34 h_43

/-- Concrete cylindrical 5D Minkowski vacuum witness $(u, v, \alpha) = (2 \log \rho, 0, 0)$
inhabiting `IsWp5VacuumOn meridionalHalfPlane`. -/
theorem isWp5VacuumOn_two_log_rho :
    IsWp5VacuumOn meridionalHalfPlane zAxisGreen (fun _ ↦ 0) (fun _ ↦ 0) := by
  rw [isWp5VacuumOn_def]
  refine ⟨contDiffOn_zAxisGreen, contDiffOn_const, contDiffOn_const,
    isAxisymmetricHarmonicOn_zAxisGreen, IsAxisymmetricHarmonicOn.const 0 _, fun p hp ↦ ?_⟩
  have hp_pos : 0 < p.1 := hp
  have hur : partialRho zAxisGreen p = 2 / p.1 := by
    rw [partialRho_congr_open isOpen_meridionalHalfPlane
      (fun _ hq ↦ zAxisGreen_eq_axisymmetricLogPot hq) hp, partialRho_axisymmetricLogPot hp]
  have huz : partialZ zAxisGreen p = 0 := by simp [partialZ_def, zAxisGreen_def]
  have hc_r : partialRho (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p = 0 := by simp [partialRho_def]
  have hc_z : partialZ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p = 0 := by simp [partialZ_def]
  refine ⟨?_, ?_⟩
  · rw [hc_r, wp5AlphaRhoRhs_def, hur, huz, hc_r, hc_z]; field_simp [hp_pos.ne']; ring
  · rw [hc_z, wp5AlphaZRhs_def, hur, huz, hc_r, hc_z]; ring

end LeviCivitaAndRicci

end Papers.arxiv_2105_13260
