module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanna Okrasińska-Płociniczak, Łukasz
   Płociniczak, "Second order scheme for self-similar solutions of a time-fractional porous
   medium equation on the half-line", arXiv:2106.05138v2, https://arxiv.org/abs/2106.05138, DOI:
   https://doi.org/10.1016/j.amc.2022.127033. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Self-Similar Reduction of the Time-Fractional Porous Medium Equation

Formalizes the time-fractional porous medium PDE, self-similar scaling exponents and boundary
conditions (Dirichlet, Neumann, and Robin), Erdélyi–Kober fractional integral operator, $G_\alpha$
integral operator with regularity/growth bounds and shifted-variable form, Riemann–Liouville
self-similar time-derivative reduction, and wetting-front boundary parameter equivalences from
Sections 1–2 of Okrasińska-Płociniczak and Płociniczak (`arXiv:2106.05138v2`).

## Main declarations

* `Papers.arxiv_2106_05138.SelfSimilarExponents`,
  `Papers.arxiv_2106_05138.IsSelfSimilarConsistent`,
  `Papers.arxiv_2106_05138.dirichletExponents`,
  `Papers.arxiv_2106_05138.neumannExponents`,
  `Papers.arxiv_2106_05138.robinExponents`,
  `Papers.arxiv_2106_05138.not_isSelfSimilarConsistent_neumannTable1Literal`:
  self-similar scaling exponents and boundary parameter tuples with consistency proofs, sign
  bounds, and refutation of the literal Neumann Table 1 entry.
* `Papers.arxiv_2106_05138.IsFractionalPmeSolAt`,
  `Papers.arxiv_2106_05138.VanishingFarFieldAndIC`,
  `Papers.arxiv_2106_05138.DirichletBC`,
  `Papers.arxiv_2106_05138.NeumannBC`,
  `Papers.arxiv_2106_05138.RobinBC`,
  `Papers.arxiv_2106_05138.selfSimilarAnsatz`: time-fractional porous medium PDE,
  initial/far-field/boundary predicates, and self-similar flux/boundary reductions.
* `Papers.arxiv_2106_05138.erdelyiKoberIntegral`,
  `Papers.arxiv_2106_05138.gAlphaOp`,
  `Papers.arxiv_2106_05138.continuousOn_gAlphaOp`,
  `Papers.arxiv_2106_05138.gAlphaOp_zero`,
  `Papers.arxiv_2106_05138.gAlphaOp_nonneg`,
  `Papers.arxiv_2106_05138.gAlphaOp_pos_of_pos`,
  `Papers.arxiv_2106_05138.gAlphaOp_rpow_le`,
  `Papers.arxiv_2106_05138.gAlphaOp_eq_shifted`,
  `Papers.arxiv_2106_05138.not_gAlpha_prose_substitution_eq`,
  `Papers.arxiv_2106_05138.erdelyiKoberIntegral_selfSimilarProfile`,
  `Papers.arxiv_2106_05138.riemannLiouvilleIntegral_selfSimilarProfile`:
  Erdélyi–Kober fractional integral, operator $G_\alpha$, continuity, positivity, growth bounds,
  shifted-variable identity, and Riemann–Liouville reduction.
* `Papers.arxiv_2106_05138.dirichlet_wettingFront_bc`,
  `Papers.arxiv_2106_05138.neumann_wettingFront_bc`,
  `Papers.arxiv_2106_05138.robin_wettingFront_bc`: exact equivalences between the
  wetting-front formulas for $\eta^*$ and the boundary conditions at $\eta = 0$.

## Source correspondence

* `arXiv:2106.05138v2` (`main3.tex`, Sections 1–2):
  - `\label{eqn:DiffEqPDE}`–`\label{eqn:CondPDE}`: `IsFractionalPmeSolAt`,
    `VanishingFarFieldAndIC`.
  - `\label{eqn:SelfSimialarVars}`–`\label{eqn:SelfSimilarEq}`, `\label{tab:AB}`:
    `SelfSimilarExponents`, `IsSelfSimilarConsistent`, `dirichletExponents`, `neumannExponents`,
    `robinExponents`, `selfSimilarAnsatz`, `erdelyiKoberIntegral_selfSimilarProfile`,
    `riemannLiouvilleIntegral_selfSimilarProfile`.
  - `\label{eqn:Dirichlet}`–`\label{eqn:Robin}`: `DirichletBC`, `NeumannBC`,
    `RobinBC`, `dirichlet_wettingFront_bc`, `neumann_wettingFront_bc`,
    `robin_wettingFront_bc`.
  - `\label{eqn:EK}`, `\label{eqn:G}`: `erdelyiKoberIntegral`, `gAlphaOp`,
    `continuousOn_gAlphaOp`, `gAlphaOp_eq_shifted`.

## Formalization Notes

* Table 1 (`\label{tab:AB}`, Neumann row): the source writes $A = 1 - \frac{m+1}{m+2}$; from
  the consistency relation $A = 1 - \alpha + a$ with $a = \frac{\alpha}{m+2}$, the factor
  $\alpha$ is missing and the corrected formula is $A = 1 - \frac{m+1}{m+2}\alpha$ (proved in
  `isSelfSimilarConsistent_neumannExponents`; counterexample to the literal table entry in
  `not_isSelfSimilarConsistent_neumannTable1Literal`).
* After `\label{eqn:G}` (`main3.tex` line 196): the prose writes $w = 1 - s^{-a}(1 - z)$ for
  the change of variables; the exponent matching the integrand in `\label{eqn:G}` is $-b$,
  i.e., $w = 1 - s^{-b}(1 - z)$ (`gAlphaOp_eq_shifted`, with counterexample to the prose
  formula in `not_gAlpha_prose_substitution_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2106_05138

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Self-Similar Parameter Tuples -/

/-- Self-similar exponent and ODE parameter tuple $(a, b, A, B)$ for the time-fractional
porous medium equation. -/
@[ext] structure SelfSimilarExponents where
  /-- Temporal scaling exponent $a$ in $u(x, t) = t^a U(x t^{-b})$. -/
  a : ℝ
  /-- Spatial similarity exponent $b$ in $\eta = x t^{-b}$. -/
  b : ℝ
  /-- Zeroth-order coefficient $A$ in the similarity ODE. -/
  A : ℝ
  /-- First-order derivative coefficient $B$ in the similarity ODE. -/
  B : ℝ

/-- Consistency relation for the self-similar parameter tuple $(a, b, A, B)$ at fractional order
$\alpha$ and nonlinearity exponent $m$: $2b - m a = \alpha$, $A = 1 - \alpha + a$, and $B = b$. -/
def IsSelfSimilarConsistent (α m : ℝ) (P : SelfSimilarExponents) : Prop :=
  2 * P.b - m * P.a = α ∧ P.A = 1 - α + P.a ∧ P.B = P.b

@[simp, grind =] theorem isSelfSimilarConsistent_iff {α m : ℝ} {P : SelfSimilarExponents} :
    IsSelfSimilarConsistent α m P ↔
      2 * P.b - m * P.a = α ∧ P.A = 1 - α + P.a ∧ P.B = P.b :=
  Iff.rfl

/-- Canonical parameter tuple for the Dirichlet boundary problem $u(0, t) = 1$. -/
noncomputable def dirichletExponents (α _m : ℝ) : SelfSimilarExponents where
  a := 0
  b := α / 2
  A := 1 - α
  B := α / 2

@[simp] theorem dirichletExponents_a (α m : ℝ) : (dirichletExponents α m).a = 0 := rfl
@[simp] theorem dirichletExponents_b (α m : ℝ) : (dirichletExponents α m).b = α / 2 := rfl
@[simp] theorem dirichletExponents_A (α m : ℝ) : (dirichletExponents α m).A = 1 - α := rfl
@[simp] theorem dirichletExponents_B (α m : ℝ) : (dirichletExponents α m).B = α / 2 := rfl

/-- Canonical parameter tuple for the Neumann constant-flux problem $u^m(0, t) u_x(0, t) = -1$,
with $A = 1 - \frac{m+1}{m+2}\alpha$. -/
noncomputable def neumannExponents (α m : ℝ) : SelfSimilarExponents where
  a := α / (m + 2)
  b := (m + 1) / (m + 2) * α
  A := 1 - (m + 1) / (m + 2) * α
  B := (m + 1) / (m + 2) * α

@[simp] theorem neumannExponents_a (α m : ℝ) : (neumannExponents α m).a = α / (m + 2) := rfl
@[simp] theorem neumannExponents_b (α m : ℝ) :
    (neumannExponents α m).b = (m + 1) / (m + 2) * α := rfl
@[simp] theorem neumannExponents_A (α m : ℝ) :
    (neumannExponents α m).A = 1 - (m + 1) / (m + 2) * α := rfl
@[simp] theorem neumannExponents_B (α m : ℝ) :
    (neumannExponents α m).B = (m + 1) / (m + 2) * α := rfl

/-- Canonical parameter tuple for the Robin problem $u^m(0, t) u_x(0, t) = -u(0, t)$. -/
noncomputable def robinExponents (α m : ℝ) : SelfSimilarExponents where
  a := α / m
  b := α
  A := 1 - (m - 1) / m * α
  B := α

@[simp] theorem robinExponents_a (α m : ℝ) : (robinExponents α m).a = α / m := rfl
@[simp] theorem robinExponents_b (α m : ℝ) : (robinExponents α m).b = α := rfl
@[simp] theorem robinExponents_A (α m : ℝ) :
    (robinExponents α m).A = 1 - (m - 1) / m * α := rfl
@[simp] theorem robinExponents_B (α m : ℝ) : (robinExponents α m).B = α := rfl

/-- The Dirichlet parameter tuple is self-similarly consistent for all $\alpha, m \in \mathbb{R}$.
-/
theorem isSelfSimilarConsistent_dirichletExponents (α m : ℝ) :
    IsSelfSimilarConsistent α m (dirichletExponents α m) := by
  rw [isSelfSimilarConsistent_iff]
  refine ⟨?_, by simp, rfl⟩
  simp
  ring

/-- The corrected Neumann parameter tuple is self-similarly consistent whenever $m + 2 \ne 0$. -/
theorem isSelfSimilarConsistent_neumannExponents {α m : ℝ} (hm : m + 2 ≠ 0) :
    IsSelfSimilarConsistent α m (neumannExponents α m) := by
  rw [isSelfSimilarConsistent_iff]
  refine ⟨?_, ?_, rfl⟩ <;> simp <;> field_simp [hm] <;> ring

/-- The Robin parameter tuple is self-similarly consistent whenever $m \ne 0$. -/
theorem isSelfSimilarConsistent_robinExponents {α m : ℝ} (hm : m ≠ 0) :
    IsSelfSimilarConsistent α m (robinExponents α m) := by
  rw [isSelfSimilarConsistent_iff]
  refine ⟨?_, ?_, rfl⟩ <;> simp <;> field_simp [hm] <;> ring

/-- Counterexample showing that $A = 1 - \frac{m+1}{m+2}$ without the factor $\alpha$ fails
`IsSelfSimilarConsistent` whenever $\alpha \ne 1$, $m + 1 \ne 0$, and $m + 2 \ne 0$. -/
theorem not_isSelfSimilarConsistent_neumannTable1Literal {α m : ℝ}
    (hα : α ≠ 1) (hm1 : m + 1 ≠ 0) (hm2 : m + 2 ≠ 0) :
    ¬ IsSelfSimilarConsistent α m
        ⟨α / (m + 2), (m + 1) / (m + 2) * α,
          1 - (m + 1) / (m + 2), (m + 1) / (m + 2) * α⟩ := by
  intro h
  rw [isSelfSimilarConsistent_iff] at h
  have hA := h.2.1
  have hmul : (1 - (m + 1) / (m + 2)) * (m + 2) = (1 - α + α / (m + 2)) * (m + 2) :=
    congrArg (· * (m + 2)) hA
  have hlin : (1 : ℝ) = (1 - α) * (m + 2) + α := by
    calc (1 : ℝ) = (1 - (m + 1) / (m + 2)) * (m + 2) := by field_simp [hm2]; ring
      _ = (1 - α + α / (m + 2)) * (m + 2) := hmul
      _ = (1 - α) * (m + 2) + α := by field_simp [hm2]
  have hprod : (1 - α) * (m + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact hα (by linarith)
  · exact hm1 h2

/-- Sign and unit-interval bounds for `dirichletExponents` when $0 < \alpha < 1$. -/
theorem dirichletExponents_bounds {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 ≤ (dirichletExponents α m).A ∧ 0 < (dirichletExponents α m).B ∧
      (dirichletExponents α m).B < 1 := by
  simp only [dirichletExponents_A, dirichletExponents_B]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Sign and unit-interval bounds for `neumannExponents` when $0 < \alpha < 1$ and $1 < m$. -/
theorem neumannExponents_bounds {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 1 < m) :
    0 ≤ (neumannExponents α m).A ∧ 0 < (neumannExponents α m).B ∧
      (neumannExponents α m).B < 1 := by
  have hm2 : 0 < m + 2 := by linarith
  have hfrac_pos : 0 < (m + 1) / (m + 2) := div_pos (by linarith) hm2
  have hfrac_lt : (m + 1) / (m + 2) < 1 := (div_lt_one hm2).mpr (by linarith)
  have hB_lt : (m + 1) / (m + 2) * α < 1 := by nlinarith
  simp only [neumannExponents_A, neumannExponents_B]
  exact ⟨by linarith, mul_pos hfrac_pos hα0, hB_lt⟩

/-- Sign and unit-interval bounds for `robinExponents` when $0 < \alpha < 1$ and $1 < m$. -/
theorem robinExponents_bounds {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 1 < m) :
    0 ≤ (robinExponents α m).A ∧ 0 < (robinExponents α m).B ∧ (robinExponents α m).B < 1 := by
  have hm0 : 0 < m := by linarith
  have hfrac_pos : 0 < (m - 1) / m := div_pos (by linarith) hm0
  have hfrac_lt : (m - 1) / m < 1 := (div_lt_one hm0).mpr (by linarith)
  have hprod : (m - 1) / m * α < 1 := by nlinarith
  simp only [robinExponents_A, robinExponents_B]
  exact ⟨by linarith, hα0, hα1⟩

/-! ### Time-Fractional Porous Medium PDE and Boundary Predicates -/

/-- Pointwise time-fractional porous medium PDE at $(x, t)$ with explicit integrability,
nonnegativity, and differentiability guards:
$D_{0^+}^\alpha u(x, \cdot)(t) = \partial_x (u^m u_x)(x, t)$. -/
def IsFractionalPmeSolAt (α m : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  (∀ᶠ τ in 𝓝 t, MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0 (fun s ↦ u x s) τ) ∧
  DifferentiableAt ℝ (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ u x s)) t ∧
  (∀ᶠ ξ in 𝓝 x, 0 ≤ u ξ t ∧ DifferentiableAt ℝ (fun ζ ↦ u ζ t) ξ) ∧
  DifferentiableAt ℝ (fun ξ ↦ u ξ t ^ m * deriv (fun ζ ↦ u ζ t) ξ) x ∧
  MeasureTheory.riemannLiouvilleDeriv α 0 (fun s ↦ u x s) t =
    deriv (fun ξ ↦ u ξ t ^ m * deriv (fun ζ ↦ u ζ t) ξ) x

@[simp, grind =] theorem isFractionalPmeSolAt_iff {α m : ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsFractionalPmeSolAt α m u x t ↔
      (∀ᶠ τ in 𝓝 t, MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0 (fun s ↦ u x s) τ) ∧
      DifferentiableAt ℝ (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ u x s)) t ∧
      (∀ᶠ ξ in 𝓝 x, 0 ≤ u ξ t ∧ DifferentiableAt ℝ (fun ζ ↦ u ζ t) ξ) ∧
      DifferentiableAt ℝ (fun ξ ↦ u ξ t ^ m * deriv (fun ζ ↦ u ζ t) ξ) x ∧
      MeasureTheory.riemannLiouvilleDeriv α 0 (fun s ↦ u x s) t =
        deriv (fun ξ ↦ u ξ t ^ m * deriv (fun ζ ↦ u ζ t) ξ) x :=
  Iff.rfl

/-- Vanishing initial condition $u(x, 0) = 0$ (with right limit $0$ as $t \to 0^+$) and dry
far-field condition $u(\infty, t) = 0$ for $x > 0$ and $t > 0$. -/
def VanishingFarFieldAndIC (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x > 0, u x 0 = 0 ∧ Tendsto (fun t ↦ u x t) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ t > 0, Tendsto (fun x ↦ u x t) atTop (𝓝 0)

@[simp, grind =] theorem vanishingFarFieldAndIC_iff {u : ℝ → ℝ → ℝ} :
    VanishingFarFieldAndIC u ↔
      (∀ x > 0, u x 0 = 0 ∧ Tendsto (fun t ↦ u x t) (𝓝[>] 0) (𝓝 0)) ∧
        ∀ t > 0, Tendsto (fun x ↦ u x t) atTop (𝓝 0) :=
  Iff.rfl

/-- Constant-concentration Dirichlet boundary condition $u(0, t) = 1$ for $t > 0$. -/
def DirichletBC (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t > 0, u 0 t = 1

@[simp, grind =] theorem dirichletBC_iff {u : ℝ → ℝ → ℝ} :
    DirichletBC u ↔ ∀ t > 0, u 0 t = 1 :=
  Iff.rfl

/-- Constant-flux Neumann boundary condition $u^m(0, t) \partial_x^+ u(0, t) = -1$ for $t > 0$,
with explicit nonnegativity and right-differentiability guards at $x = 0$. -/
def NeumannBC (m : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t > 0, 0 ≤ u 0 t ∧ DifferentiableWithinAt ℝ (fun x ↦ u x t) (Ici 0) 0 ∧
    u 0 t ^ m * derivWithin (fun x ↦ u x t) (Ici 0) 0 = -1

@[simp, grind =] theorem neumannBC_iff {m : ℝ} {u : ℝ → ℝ → ℝ} :
    NeumannBC m u ↔
      ∀ t > 0, 0 ≤ u 0 t ∧ DifferentiableWithinAt ℝ (fun x ↦ u x t) (Ici 0) 0 ∧
        u 0 t ^ m * derivWithin (fun x ↦ u x t) (Ici 0) 0 = -1 :=
  Iff.rfl

/-- Robin boundary condition $u^m(0, t) \partial_x^+ u(0, t) = -u(0, t)$ for $t > 0$, with
explicit nonnegativity and right-differentiability guards at $x = 0$. -/
def RobinBC (m : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t > 0, 0 ≤ u 0 t ∧ DifferentiableWithinAt ℝ (fun x ↦ u x t) (Ici 0) 0 ∧
    u 0 t ^ m * derivWithin (fun x ↦ u x t) (Ici 0) 0 = -u 0 t

@[simp, grind =] theorem robinBC_iff {m : ℝ} {u : ℝ → ℝ → ℝ} :
    RobinBC m u ↔
      ∀ t > 0, 0 ≤ u 0 t ∧ DifferentiableWithinAt ℝ (fun x ↦ u x t) (Ici 0) 0 ∧
        u 0 t ^ m * derivWithin (fun x ↦ u x t) (Ici 0) 0 = -u 0 t :=
  Iff.rfl

/-- Self-similar profile ansatz $u(x, t) = t^a U(x t^{-b})$ for $t > 0$ (and $0$ for $t \le 0$ so
that the initial trace $u(x, 0) = 0$ holds unconditionally). -/
noncomputable def selfSimilarAnsatz (a b : ℝ) (U : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if 0 < t then t ^ a * U (x * t ^ (-b)) else 0

lemma selfSimilarAnsatz_def (a b : ℝ) (U : ℝ → ℝ) (x t : ℝ) :
    selfSimilarAnsatz a b U x t = if 0 < t then t ^ a * U (x * t ^ (-b)) else 0 := rfl

@[simp] theorem selfSimilarAnsatz_of_nonpos {a b : ℝ} {U : ℝ → ℝ} {x t : ℝ} (ht : t ≤ 0) :
    selfSimilarAnsatz a b U x t = 0 := by
  simp [selfSimilarAnsatz_def, not_lt.mpr ht]

@[simp] theorem selfSimilarAnsatz_of_pos {a b : ℝ} {U : ℝ → ℝ} {x t : ℝ} (ht : 0 < t) :
    selfSimilarAnsatz a b U x t = t ^ a * U (x * t ^ (-b)) := by
  simp [selfSimilarAnsatz_def, ht]

/-- Spatial flux `HasDerivAt` scaling formula for `selfSimilarAnsatz` at $x \in \mathbb{R}$,
$t > 0$, when $U$ is twice differentiable near $\eta = x t^{-b}$ and nonnegative there. -/
theorem hasDerivAt_flux_selfSimilarAnsatz {a b m x t flux' : ℝ} {U : ℝ → ℝ}
    (ht : 0 < t) (hU_nn : ∀ᶠ η in 𝓝 (x * t ^ (-b)), 0 ≤ U η)
    (hU_deriv : ∀ᶠ ξ in 𝓝 x, HasDerivAt U (deriv U (ξ * t ^ (-b))) (ξ * t ^ (-b)))
    (hflux : HasDerivAt (fun η ↦ U η ^ m * deriv U η) flux' (x * t ^ (-b))) :
    HasDerivAt (fun ξ ↦ selfSimilarAnsatz a b U ξ t ^ m *
        deriv (fun ζ ↦ selfSimilarAnsatz a b U ζ t) ξ)
      (t ^ (a * (m + 1) - 2 * b) * flux') x := by
  have hcont : ContinuousAt (fun ξ ↦ ξ * t ^ (-b)) x := continuousAt_id.mul continuousAt_const
  have hU_nn_x : ∀ᶠ ξ in 𝓝 x, 0 ≤ U (ξ * t ^ (-b)) := hcont.tendsto.eventually hU_nn
  have hev_flux : (fun ξ ↦ selfSimilarAnsatz a b U ξ t ^ m *
        deriv (fun ζ ↦ selfSimilarAnsatz a b U ζ t) ξ) =ᶠ[𝓝 x]
      fun ξ ↦ t ^ (a * m + a - b) * (U (ξ * t ^ (-b)) ^ m * deriv U (ξ * t ^ (-b))) := by
    filter_upwards [hU_nn_x, hU_deriv] with ξ hξ_nn hξ_d
    have hd_aff : HasDerivAt (fun ζ ↦ ζ * t ^ (-b)) (1 * t ^ (-b)) ξ :=
      (hasDerivAt_id ξ).mul_const (t ^ (-b))
    have hd_u : HasDerivAt (fun ζ ↦ selfSimilarAnsatz a b U ζ t)
        (t ^ a * (deriv U (ξ * t ^ (-b)) * (1 * t ^ (-b)))) ξ := by
      have hcomp := (hξ_d.comp ξ hd_aff).const_mul (t ^ a)
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards with ζ
      simp [selfSimilarAnsatz_of_pos ht]
    rw [selfSimilarAnsatz_of_pos ht, hd_u.deriv,
      Real.mul_rpow (Real.rpow_nonneg ht.le a) hξ_nn, ← Real.rpow_mul ht.le]
    have hexp : t ^ (a * m) * t ^ a * t ^ (-b) = t ^ (a * m + a - b) := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]
      ring_nf
    calc (t ^ (a * m) * U (ξ * t ^ (-b)) ^ m) *
          (t ^ a * (deriv U (ξ * t ^ (-b)) * (1 * t ^ (-b))))
        = (t ^ (a * m) * t ^ a * t ^ (-b)) *
            (U (ξ * t ^ (-b)) ^ m * deriv U (ξ * t ^ (-b))) := by ring
      _ = t ^ (a * m + a - b) * (U (ξ * t ^ (-b)) ^ m * deriv U (ξ * t ^ (-b))) := by
          rw [hexp]
  have hd_aff : HasDerivAt (fun ξ ↦ ξ * t ^ (-b)) (1 * t ^ (-b)) x :=
    (hasDerivAt_id x).mul_const (t ^ (-b))
  have hd_rhs : HasDerivAt
      (fun ξ ↦ t ^ (a * m + a - b) * (U (ξ * t ^ (-b)) ^ m * deriv U (ξ * t ^ (-b))))
      (t ^ (a * m + a - b) * (flux' * (1 * t ^ (-b)))) x :=
    (hflux.comp x hd_aff).const_mul _
  have hexp2 : t ^ (a * m + a - b) * t ^ (-b) = t ^ (a * (m + 1) - 2 * b) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hval : t ^ (a * m + a - b) * (flux' * (1 * t ^ (-b))) =
      t ^ (a * (m + 1) - 2 * b) * flux' := by
    calc t ^ (a * m + a - b) * (flux' * (1 * t ^ (-b)))
        = (t ^ (a * m + a - b) * t ^ (-b)) * flux' := by ring
      _ = t ^ (a * (m + 1) - 2 * b) * flux' := by rw [hexp2]
  exact (hd_rhs.congr_of_eventuallyEq hev_flux).congr_deriv hval

/-- Spatial flux-derivative scaling formula for `selfSimilarAnsatz` at $x \in \mathbb{R}$,
$t > 0$, when $U$ is twice differentiable near $\eta = x t^{-b}$ and nonnegative there. -/
theorem deriv_flux_selfSimilarAnsatz {a b m x t flux' : ℝ} {U : ℝ → ℝ}
    (ht : 0 < t) (hU_nn : ∀ᶠ η in 𝓝 (x * t ^ (-b)), 0 ≤ U η)
    (hU_deriv : ∀ᶠ ξ in 𝓝 x, HasDerivAt U (deriv U (ξ * t ^ (-b))) (ξ * t ^ (-b)))
    (hflux : HasDerivAt (fun η ↦ U η ^ m * deriv U η) flux' (x * t ^ (-b))) :
    (deriv (fun ξ ↦ selfSimilarAnsatz a b U ξ t ^ m *
        deriv (fun ζ ↦ selfSimilarAnsatz a b U ζ t) ξ) x) =
      t ^ (a * (m + 1) - 2 * b) * flux' :=
  (hasDerivAt_flux_selfSimilarAnsatz ht hU_nn hU_deriv hflux).deriv

/-- If $b > 0$, $a \ge 0$, and $U(\eta) \to 0$ as $\eta \to \infty$, then `selfSimilarAnsatz`
satisfies `VanishingFarFieldAndIC`. -/
theorem vanishingFarFieldAndIC_selfSimilarAnsatz {a b : ℝ} {U : ℝ → ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hU : Tendsto U atTop (𝓝 0)) :
    VanishingFarFieldAndIC (selfSimilarAnsatz a b U) := by
  rw [vanishingFarFieldAndIC_iff]
  refine ⟨fun x hx ↦ ⟨selfSimilarAnsatz_of_nonpos le_rfl, ?_⟩, fun t ht ↦ ?_⟩
  · have hpow_gt : Tendsto (fun t : ℝ ↦ t ^ b) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc := (Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).continuousWithinAt (s := Ioi 0)
        simpa [Real.zero_rpow hb.ne'] using hc.tendsto
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Real.rpow_pos_of_pos (mem_Ioi.mp ht) b
    have hpow_top : Tendsto (fun t : ℝ ↦ t ^ (-b)) (𝓝[>] 0) atTop := by
      refine (tendsto_inv_nhdsGT_zero.comp hpow_gt).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (Real.rpow_neg (mem_Ioi.mp ht).le b).symm
    have harg : Tendsto (fun t : ℝ ↦ x * t ^ (-b)) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop hx hpow_top
    have hU_t : Tendsto (fun t : ℝ ↦ U (x * t ^ (-b))) (𝓝[>] 0) (𝓝 0) := hU.comp harg
    have ha_t : Tendsto (fun t : ℝ ↦ t ^ a) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ a)) :=
      (Real.continuousAt_rpow_const 0 a (Or.inr ha)).continuousWithinAt
    have hprod : Tendsto (fun t : ℝ ↦ t ^ a * U (x * t ^ (-b))) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ a * 0)) :=
      ha_t.mul hU_t
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (selfSimilarAnsatz_of_pos (mem_Ioi.mp ht)).symm
  · have htb : 0 < t ^ (-b) := Real.rpow_pos_of_pos ht (-b)
    have harg : Tendsto (fun x : ℝ ↦ x * t ^ (-b)) atTop atTop :=
      Tendsto.atTop_mul_const htb tendsto_id
    have hlim : Tendsto (fun x : ℝ ↦ t ^ a * U (x * t ^ (-b))) atTop (𝓝 (t ^ a * 0)) :=
      tendsto_const_nhds.mul (hU.comp harg)
    rw [mul_zero] at hlim
    exact hlim.congr fun x ↦ (selfSimilarAnsatz_of_pos ht).symm

/-- For $a = 0$, `selfSimilarAnsatz` satisfies `DirichletBC` iff $U(0) = 1$. -/
theorem dirichletBC_selfSimilarAnsatz {b : ℝ} {U : ℝ → ℝ} :
    DirichletBC (selfSimilarAnsatz 0 b U) ↔ U 0 = 1 := by
  rw [dirichletBC_iff]
  refine ⟨fun h ↦ ?_, fun h t ht ↦ ?_⟩
  · simpa [selfSimilarAnsatz_of_pos one_pos] using h 1 one_pos
  · simp [selfSimilarAnsatz_of_pos ht, h]

private lemma hasDerivWithinAt_selfSimilarAnsatz_zero {a b t U'0 : ℝ} {U : ℝ → ℝ}
    (ht : 0 < t) (hUd : HasDerivWithinAt U U'0 (Ici 0) 0) :
    HasDerivWithinAt (fun x ↦ selfSimilarAnsatz a b U x t)
      (t ^ a * (U'0 * (1 * t ^ (-b)))) (Ici 0) 0 := by
  have htb : 0 ≤ t ^ (-b) := (Real.rpow_pos_of_pos ht (-b)).le
  have hmap : MapsTo (fun x ↦ x * t ^ (-b)) (Ici 0) (Ici 0) := fun x hx ↦
    mul_nonneg (mem_Ici.mp hx) htb
  have haff : HasDerivWithinAt (fun x ↦ x * t ^ (-b)) (1 * t ^ (-b)) (Ici 0) 0 :=
    ((hasDerivWithinAt_id (0 : ℝ) (Ici 0)).mul_const (t ^ (-b)))
  have hUd0 : HasDerivWithinAt U U'0 (Ici 0) (0 * t ^ (-b)) := by
    simpa [zero_mul] using hUd
  have hcomp : HasDerivWithinAt (fun x ↦ t ^ a * U (x * t ^ (-b)))
      (t ^ a * (U'0 * (1 * t ^ (-b)))) (Ici 0) 0 :=
    (hUd0.comp (0 : ℝ) haff hmap).const_mul (t ^ a)
  exact hcomp.congr (fun x _ ↦ selfSimilarAnsatz_of_pos ht) (selfSimilarAnsatz_of_pos ht)

private lemma selfSimilarAnsatz_boundaryFlux {a b m t U'0 : ℝ} {U : ℝ → ℝ}
    (ht : 0 < t) (hU0 : 0 ≤ U 0) (hUd : HasDerivWithinAt U U'0 (Ici 0) 0) :
    selfSimilarAnsatz a b U 0 t ^ m *
        derivWithin (fun x ↦ selfSimilarAnsatz a b U x t) (Ici 0) 0 =
      t ^ (a * (m + 1) - b) * (U 0 ^ m * U'0) := by
  have hd := hasDerivWithinAt_selfSimilarAnsatz_zero (a := a) (b := b) ht hUd
  rw [hd.derivWithin (uniqueDiffWithinAt_Ici 0), selfSimilarAnsatz_of_pos ht, zero_mul,
    Real.mul_rpow (Real.rpow_nonneg ht.le a) hU0, ← Real.rpow_mul ht.le]
  have hexp : t ^ (a * m) * t ^ a * t ^ (-b) = t ^ (a * (m + 1) - b) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
  calc t ^ (a * m) * U 0 ^ m * (t ^ a * (U'0 * (1 * t ^ (-b))))
      = (t ^ (a * m) * t ^ a * t ^ (-b)) * (U 0 ^ m * U'0) := by ring
    _ = t ^ (a * (m + 1) - b) * (U 0 ^ m * U'0) := by rw [hexp]

/-- For the Neumann exponents ($a = \frac{\alpha}{m+2}$, $b = \frac{m+1}{m+2}\alpha$ with
$m + 2 \ne 0$), `selfSimilarAnsatz` satisfies `NeumannBC` iff $U(0)^m U'_+(0) = -1$. -/
theorem neumannBC_selfSimilarAnsatz {α m U'0 : ℝ} {U : ℝ → ℝ}
    (hm : m + 2 ≠ 0) (hU0 : 0 ≤ U 0) (hUd : HasDerivWithinAt U U'0 (Ici 0) 0) :
    NeumannBC m (selfSimilarAnsatz (neumannExponents α m).a (neumannExponents α m).b U) ↔
      U 0 ^ m * U'0 = -1 := by
  have hexp : (neumannExponents α m).a * (m + 1) - (neumannExponents α m).b = 0 := by
    simp; field_simp [hm]; ring
  rw [neumannBC_iff]
  constructor
  · intro h
    have h1 := (h 1 one_pos).2.2
    rw [selfSimilarAnsatz_boundaryFlux one_pos hU0 hUd, hexp, Real.rpow_zero, one_mul] at h1
    exact h1
  · intro h t ht
    refine ⟨?_, (hasDerivWithinAt_selfSimilarAnsatz_zero ht hUd).differentiableWithinAt, ?_⟩
    · rw [selfSimilarAnsatz_of_pos ht, zero_mul]
      exact mul_nonneg (Real.rpow_pos_of_pos ht _).le hU0
    · rw [selfSimilarAnsatz_boundaryFlux ht hU0 hUd, hexp, Real.rpow_zero, one_mul, h]

/-- For the Robin exponents ($a = \frac{\alpha}{m}$, $b = \alpha$ with $m \ne 0$),
`selfSimilarAnsatz` satisfies `RobinBC` iff $U(0)^m U'_+(0) = -U(0)$. -/
theorem robinBC_selfSimilarAnsatz {α m U'0 : ℝ} {U : ℝ → ℝ}
    (hm : m ≠ 0) (hU0 : 0 ≤ U 0) (hUd : HasDerivWithinAt U U'0 (Ici 0) 0) :
    RobinBC m (selfSimilarAnsatz (robinExponents α m).a (robinExponents α m).b U) ↔
      U 0 ^ m * U'0 = -U 0 := by
  have hexp :
      (robinExponents α m).a * (m + 1) - (robinExponents α m).b = (robinExponents α m).a := by
    simp; field_simp [hm]; ring
  rw [robinBC_iff]
  constructor
  · intro h
    have h1 := (h 1 one_pos).2.2
    rw [selfSimilarAnsatz_boundaryFlux one_pos hU0 hUd, selfSimilarAnsatz_of_pos one_pos,
      zero_mul, hexp, Real.one_rpow, one_mul, one_mul] at h1
    exact h1
  · intro h t ht
    refine ⟨?_, (hasDerivWithinAt_selfSimilarAnsatz_zero ht hUd).differentiableWithinAt, ?_⟩
    · rw [selfSimilarAnsatz_of_pos ht, zero_mul]
      exact mul_nonneg (Real.rpow_pos_of_pos ht _).le hU0
    · rw [selfSimilarAnsatz_boundaryFlux ht hU0 hUd, selfSimilarAnsatz_of_pos ht, zero_mul, hexp,
        h, mul_neg]

/-! ### Erdélyi–Kober Operator and the $G_\alpha$ Operator -/

/-- Erdélyi–Kober fractional integral operator
$(I^{\beta,\gamma}_\delta U)(\eta) =
\frac{1}{\Gamma(\gamma)} \int_0^1 (1 - z)^{\gamma - 1} z^\beta
U(\eta z^{1/\delta})\,\mathrm{d}z$. -/
noncomputable def erdelyiKoberIntegral (δ β γ : ℝ) (U : ℝ → ℝ) (η : ℝ) : ℝ :=
  (Real.Gamma γ)⁻¹ * ∫ z in (0 : ℝ)..1, (1 - z) ^ (γ - 1) * z ^ β * U (η * z ^ (1 / δ))

/-- Definitional unfolding of `erdelyiKoberIntegral`. -/
lemma erdelyiKoberIntegral_def (δ β γ : ℝ) (U : ℝ → ℝ) (η : ℝ) :
    erdelyiKoberIntegral δ β γ U η =
      (Real.Gamma γ)⁻¹ * ∫ z in (0 : ℝ)..1, (1 - z) ^ (γ - 1) * z ^ β * U (η * z ^ (1 / δ)) :=
  rfl

/-- Similarity-profile integral operator $G_\alpha$ defined by
$(G_\alpha y)(z) = \frac{1}{\Gamma(1 - \alpha)} \int_{(1-z)^{1/b}}^1
(1 - s)^{-\alpha} s^a y(1 - s^{-b}(1 - z))\,\mathrm{d}s$. -/
noncomputable def gAlphaOp (α a b : ℝ) (y : ℝ → ℝ) (z : ℝ) : ℝ :=
  (Real.Gamma (1 - α))⁻¹ *
    ∫ s in ((1 - z) ^ (1 / b))..1, (1 - s) ^ (-α) * s ^ a * y (1 - s ^ (-b) * (1 - z))

/-- Definitional unfolding of `gAlphaOp`. -/
lemma gAlphaOp_def (α a b : ℝ) (y : ℝ → ℝ) (z : ℝ) :
    gAlphaOp α a b y z = (Real.Gamma (1 - α))⁻¹ *
      ∫ s in ((1 - z) ^ (1 / b))..1, (1 - s) ^ (-α) * s ^ a * y (1 - s ^ (-b) * (1 - z)) :=
  rfl

/-- At the wetting-front endpoint $z = 0$, $G_\alpha y(0) = 0$. -/
@[simp] theorem gAlphaOp_zero (α a b : ℝ) (y : ℝ → ℝ) : gAlphaOp α a b y 0 = 0 := by
  simp [gAlphaOp_def]

/-- `gAlphaOp` maps the zero function to `0`. -/
@[simp] theorem gAlphaOp_zero_fun (α a b z : ℝ) : gAlphaOp α a b 0 z = 0 := by
  simp [gAlphaOp_def]

private lemma clamp01_mem_Icc (x : ℝ) : max 0 (min 1 x) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clamp01_eq_self {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : max 0 (min 1 x) = x := by
  rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma exists_continuous_bound_Icc01 (y : ℝ → ℝ) (hy : ContinuousOn y (Icc 0 1)) :
    ∃ yext : ℝ → ℝ, Continuous yext ∧ EqOn yext y (Icc 0 1) ∧
      ∃ M ≥ 0, ∀ t, ‖yext t‖ ≤ M := by
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hc : Continuous fun t ↦ y (clamp t) :=
    hy.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      clamp01_mem_Icc
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  refine ⟨fun t ↦ y (clamp t), hc, fun t ht ↦ ?_, M,
    (norm_nonneg (y 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩), fun t ↦ hM _ (clamp01_mem_Icc t)⟩
  simp [clamp, clamp01_eq_self ht]

private lemma continuous_integral_Ioo_interval {a b : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b)
    (hab : ∀ x, a x ≤ b x) (ha0 : ∀ x, 0 ≤ a x) (hb1 : ∀ x, b x ≤ 1)
    (hg : IntegrableOn g (Ioo (0 : ℝ) 1))
    (hK_meas : ∀ x, AEStronglyMeasurable (K x) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hK_bound : ∀ x, ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖K x s‖ ≤ g s)
    (hK_cont : ∀ s ∈ Ioo (0 : ℝ) 1, Continuous (fun x ↦ K x s)) :
    Continuous (fun x ↦ ∫ s in (a x)..(b x), K x s) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  let F : ℝ → ℝ → ℝ := fun x s ↦ (Ioo (a x) (b x)).indicator (K x) s
  have hcont : Continuous (fun x ↦ ∫ s, F x s ∂μ) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    refine continuousAt_of_dominated ?_ ?_ hg ?_
    · exact Eventually.of_forall fun x ↦ (hK_meas x).indicator measurableSet_Ioo
    · refine Eventually.of_forall fun x ↦ ?_
      filter_upwards [hK_bound x] with s hs
      exact (norm_indicator_le_norm_self (K x) s).trans hs
    · have hne_a : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ a x₀ := by rw [ae_iff]; simp
      have hne_b : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ b x₀ := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne_a,
        ae_restrict_of_ae hne_b] with s hs hsa hsb
      by_cases hmem : s ∈ Ioo (a x₀) (b x₀)
      · refine (hK_cont s hs).continuousAt.congr ?_
        have hopen : IsOpen {x | a x < s ∧ s < b x} :=
          (isOpen_lt ha_cont continuous_const).inter (isOpen_lt continuous_const hb_cont)
        filter_upwards [hopen.mem_nhds hmem] with x hx
        exact (indicator_of_mem hx (K x)).symm
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        have hlt_or : s < a x₀ ∨ b x₀ < s := by
          rcases lt_or_gt_of_ne hsa with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (lt_of_le_of_ne (not_lt.mp fun h2 ↦ hmem ⟨h1, h2⟩) hsb.symm)
        have hopen : IsOpen {x | s < a x ∨ b x < s} :=
          (isOpen_lt continuous_const ha_cont).union (isOpen_lt hb_cont continuous_const)
        filter_upwards [hopen.mem_nhds hlt_or] with x hx
        have hnot : s ∉ Ioo (a x) (b x) := by
          intro h; rcases hx with h1 | h2
          · linarith [h.1]
          · linarith [h.2]
        exact (indicator_of_notMem hnot (K x)).symm
  refine hcont.congr fun x ↦ ?_
  have hsub : Ioo (a x) (b x) ⊆ Ioo 0 1 := Ioo_subset_Ioo (ha0 x) (hb1 x)
  dsimp only [F, μ]
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hab x)]

private lemma gAlphaArg_mem_Icc {b z s : ℝ} (hb : 0 < b) (hz1 : z ≤ 1)
    (hs0 : (1 - z) ^ (1 / b) < s) :
    1 - s ^ (-b) * (1 - z) ∈ Icc (0 : ℝ) 1 := by
  have hs_pos : 0 < s := (Real.rpow_nonneg (sub_nonneg.mpr hz1) (1 / b)).trans_lt hs0
  have h1z : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have hsb_pos : 0 < s ^ b := Real.rpow_pos_of_pos hs_pos b
  have hle_sb : 1 - z ≤ s ^ b := by
    rcases eq_or_lt_of_le h1z with h0 | hpos
    · rw [← h0]; exact hsb_pos.le
    · have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg h1z _) hs0 hb
      rw [← Real.rpow_mul h1z, one_div_mul_cancel hb.ne', Real.rpow_one] at h1
      exact h1.le
  have hprod_le : s ^ (-b) * (1 - z) ≤ 1 := by
    rw [Real.rpow_neg hs_pos.le, inv_mul_le_one₀ hsb_pos]
    exact hle_sb
  exact ⟨sub_nonneg.mpr hprod_le,
    sub_le_self 1 (mul_nonneg (Real.rpow_nonneg hs_pos.le (-b)) h1z)⟩

private lemma gAlphaArg_le_self {b z s : ℝ} (hb : 0 < b) (hz1 : z ≤ 1)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    1 - s ^ (-b) * (1 - z) ≤ z := by
  have hsb_le : s ^ b ≤ 1 := Real.rpow_le_one hs0.le hs1 hb.le
  have hsb_pos : 0 < s ^ b := Real.rpow_pos_of_pos hs0 b
  have hinv_ge : 1 ≤ s ^ (-b) := by
    rw [Real.rpow_neg hs0.le]
    exact one_le_inv₀ hsb_pos |>.mpr hsb_le
  have hmul : 1 - z ≤ s ^ (-b) * (1 - z) :=
    le_mul_of_one_le_left (sub_nonneg.mpr hz1) hinv_ge
  linarith

private lemma one_sub_rpow_le_of_mem_Icc {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr : 0 < r) :
    1 - t ^ r ≤ max 1 r * (1 - t) := by
  rcases le_or_gt r 1 with hr1 | hr1
  · have htr : t ≤ t ^ r := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' ht0 ht1 hr.le hr1
    calc 1 - t ^ r ≤ 1 - t := by linarith
      _ ≤ max 1 r * (1 - t) := le_mul_of_one_le_left (sub_nonneg.mpr ht1) (le_max_left 1 r)
  · rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [Real.zero_rpow hr.ne']
      linarith [le_max_right (1 : ℝ) r]
    · let f : ℝ → ℝ := fun s ↦ s ^ r - (1 - r * (1 - s))
      have hf_cont : ContinuousOn f (Icc t 1) :=
        (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hr.le).sub
          (continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)))
      have hf_anti : AntitoneOn f (Icc t 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t 1) hf_cont ?_ ?_
        · intro s hs
          rw [interior_Icc] at hs
          have h1 := Real.hasDerivAt_rpow_const (p := r) (Or.inl (ht_pos.trans hs.1).ne')
          have h2 := (hasDerivAt_const s 1).sub
            (((hasDerivAt_const s 1).sub (hasDerivAt_id s)).const_mul r)
          exact (h1.sub h2).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          have hs0 : 0 < s := ht_pos.trans hs.1
          have hd : HasDerivAt f (r * s ^ (r - 1) - r) s := by
            have h1 := Real.hasDerivAt_rpow_const (p := r) (Or.inl hs0.ne')
            have h2 : HasDerivAt (fun s : ℝ ↦ 1 - r * (1 - s)) r s := by
              have hd0 := ((hasDerivAt_const s 1).sub (hasDerivAt_id s)).const_mul r
              exact ((hasDerivAt_const s 1).sub hd0).congr_deriv (by ring)
            exact h1.sub h2
          rw [hd.deriv]
          have hsr : s ^ (r - 1) ≤ 1 := Real.rpow_le_one hs0.le hs.2.le (by linarith)
          nlinarith
      have hft := hf_anti ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
      dsimp only [f] at hft
      simp only [Real.one_rpow, sub_self, mul_zero, sub_zero] at hft
      calc 1 - t ^ r ≤ r * (1 - t) := by linarith
        _ ≤ max 1 r * (1 - t) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 r) (sub_nonneg.mpr ht1)

/-- Continuity of $z \mapsto G_\alpha y(z)$ on $[0, 1]$ when $y$ is continuous on $[0, 1]$,
$\alpha < 1$, $-1 < a$, and $0 < b$. -/
theorem continuousOn_gAlphaOp {α a b : ℝ} {y : ℝ → ℝ}
    (hα1 : α < 1) (ha : -1 < a) (hb : 0 < b) (hy : ContinuousOn y (Icc 0 1)) :
    ContinuousOn (gAlphaOp α a b y) (Icc 0 1) := by
  obtain ⟨yext, hyext_cont, hyext_eq, M, _, hyext_le⟩ := exists_continuous_bound_Icc01 y hy
  let clamp : ℝ → ℝ := fun z ↦ max 0 (min 1 z)
  let w : ℝ → ℝ := fun z ↦ (1 - clamp z) ^ (1 / b)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hw_cont : Continuous w :=
    (continuous_const.sub hclamp_cont).rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hb).le
  have hw_mem : ∀ z, w z ∈ Icc (0 : ℝ) 1 := fun z ↦ by
    have hz := clamp01_mem_Icc z
    exact ⟨Real.rpow_nonneg (sub_nonneg.mpr hz.2) _,
      Real.rpow_le_one (sub_nonneg.mpr hz.2) (sub_le_self 1 hz.1) (one_div_pos.mpr hb).le⟩
  have hg : IntegrableOn (fun s : ℝ ↦ M * (1 - s) ^ (-α) * s ^ a) (Ioo 0 1) := by
    have hbeta : IntegrableOn (fun s : ℝ ↦ s ^ ((a + 1) - 1) * (1 - s) ^ ((1 - α) - 1))
        (Ioo 0 1) :=
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith, by linarith⟩
    have hbeta_mul : IntegrableOn
        (fun s : ℝ ↦ M * (s ^ ((a + 1) - 1) * (1 - s) ^ ((1 - α) - 1))) (Ioo 0 1) :=
      hbeta.const_mul M
    refine hbeta_mul.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
    rw [show a + 1 - 1 = a by ring, show (1 : ℝ) - α - 1 = -α by ring]
    ring
  let K : ℝ → ℝ → ℝ := fun z s ↦
    (1 - s) ^ (-α) * s ^ a * yext (1 - s ^ (-b) * (1 - clamp z))
  have hK_cont : ∀ s ∈ Ioo (0 : ℝ) 1, Continuous (fun z ↦ K z s) := fun s _ ↦
    continuous_const.mul (hyext_cont.comp
      (continuous_const.sub (continuous_const.mul (continuous_const.sub hclamp_cont))))
  have hK_meas : ∀ z, AEStronglyMeasurable (K z) (volume.restrict (Ioo 0 1)) := by
    intro z
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have h1 : ContinuousOn (fun s : ℝ ↦ (1 - s) ^ (-α)) (Ioo 0 1) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
        Or.inl (sub_ne_zero.mpr hs.2.ne')
    have h2 : ContinuousOn (fun s : ℝ ↦ s ^ a) (Ioo 0 1) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl hs.1.ne'
    have hsb : ContinuousOn (fun s : ℝ ↦ s ^ (-b)) (Ioo 0 1) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl hs.1.ne'
    have h3 : ContinuousOn (fun s : ℝ ↦ yext (1 - s ^ (-b) * (1 - clamp z))) (Ioo 0 1) :=
      hyext_cont.comp_continuousOn
        (continuousOn_const.sub (hsb.mul continuousOn_const))
    exact (h1.mul h2).mul h3
  have hK_bound : ∀ z, ∀ᵐ s ∂(volume.restrict (Ioo 0 1)),
      ‖K z s‖ ≤ M * (1 - s) ^ (-α) * s ^ a := by
    intro z
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) (-α)),
      abs_of_pos (Real.rpow_pos_of_pos hs.1 a), ← Real.norm_eq_abs]
    have hnn : 0 ≤ (1 - s) ^ (-α) * s ^ a :=
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (Real.rpow_nonneg hs.1.le _)
    calc (1 - s) ^ (-α) * s ^ a * ‖yext (1 - s ^ (-b) * (1 - clamp z))‖
        ≤ (1 - s) ^ (-α) * s ^ a * M := mul_le_mul_of_nonneg_left (hyext_le _) hnn
      _ = M * (1 - s) ^ (-α) * s ^ a := by ring
  have hcont_int := continuous_integral_Ioo_interval hw_cont continuous_const
    (fun z ↦ (hw_mem z).2) (fun z ↦ (hw_mem z).1) (fun _ ↦ le_rfl) hg
    hK_meas hK_bound hK_cont
  have hcont : Continuous fun z ↦ (Real.Gamma (1 - α))⁻¹ * ∫ s in (w z)..1, K z s :=
    continuous_const.mul hcont_int
  refine hcont.continuousOn.congr fun z hz ↦ ?_
  rw [gAlphaOp_def]
  congr 1
  have hz_eq : clamp z = z := clamp01_eq_self hz
  have hw_eq : w z = (1 - z) ^ (1 / b) := by simp [w, hz_eq]
  rw [← hw_eq, intervalIntegral.integral_of_le (hw_mem z).2,
    intervalIntegral.integral_of_le (hw_mem z).2, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [hw_eq] at hs
  dsimp only [K]
  rw [hz_eq, hyext_eq (gAlphaArg_mem_Icc hb hz.2 hs.1)]

private lemma gAlphaOp_intervalIntegrable {α a b z : ℝ} {y : ℝ → ℝ}
    (hα1 : α < 1) (ha : -1 < a) (hb : 0 < b) (hz : z ∈ Icc (0 : ℝ) 1)
    (hy : ContinuousOn y (Icc 0 1)) :
    IntervalIntegrable (fun s ↦ (1 - s) ^ (-α) * s ^ a * y (1 - s ^ (-b) * (1 - z)))
      volume ((1 - z) ^ (1 / b)) 1 := by
  obtain ⟨yext, hyext_cont, hyext_eq, M, _, hyext_le⟩ :=
    exists_continuous_bound_Icc01 y hy
  have h1z : 0 ≤ 1 - z := sub_nonneg.mpr hz.2
  have hw0 : 0 ≤ (1 - z) ^ (1 / b) := Real.rpow_nonneg h1z _
  have hw1 : (1 - z) ^ (1 / b) ≤ 1 :=
    Real.rpow_le_one h1z (sub_le_self 1 hz.1) (one_div_pos.mpr hb).le
  have hbeta : IntegrableOn (fun s : ℝ ↦ M * (1 - s) ^ (-α) * s ^ a) (Ioo 0 1) := by
    have h : IntegrableOn (fun s : ℝ ↦ s ^ ((a + 1) - 1) * (1 - s) ^ ((1 - α) - 1))
        (Ioo 0 1) :=
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith, by linarith⟩
    have h_mul : IntegrableOn
        (fun s : ℝ ↦ M * (s ^ ((a + 1) - 1) * (1 - s) ^ ((1 - α) - 1))) (Ioo 0 1) :=
      h.const_mul M
    refine h_mul.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
    rw [show a + 1 - 1 = a by ring, show (1 : ℝ) - α - 1 = -α by ring]; ring
  have hdom : IntegrableOn (fun s : ℝ ↦ M * (1 - s) ^ (-α) * s ^ a)
      (Ioo ((1 - z) ^ (1 / b)) 1) :=
    hbeta.mono_set (Ioo_subset_Ioo_left hw0)
  have hmeas : AEStronglyMeasurable
      (fun s ↦ (1 - s) ^ (-α) * s ^ a * y (1 - s ^ (-b) * (1 - z)))
      (volume.restrict (Ioo ((1 - z) ^ (1 / b)) 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have h1 : ContinuousOn (fun s : ℝ ↦ (1 - s) ^ (-α)) (Ioo ((1 - z) ^ (1 / b)) 1) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
        Or.inl (sub_ne_zero.mpr hs.2.ne')
    have h2 : ContinuousOn (fun s : ℝ ↦ s ^ a) (Ioo ((1 - z) ^ (1 / b)) 1) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl (hw0.trans_lt hs.1).ne'
    have hsb : ContinuousOn (fun s : ℝ ↦ s ^ (-b)) (Ioo ((1 - z) ^ (1 / b)) 1) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl (hw0.trans_lt hs.1).ne'
    have h3 : ContinuousOn (fun s : ℝ ↦ y (1 - s ^ (-b) * (1 - z)))
        (Ioo ((1 - z) ^ (1 / b)) 1) :=
      (hyext_cont.comp_continuousOn
        (continuousOn_const.sub (hsb.mul continuousOn_const))).congr fun s hs ↦
          (hyext_eq (gAlphaArg_mem_Icc hb hz.2 hs.1)).symm
    exact (h1.mul h2).mul h3
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hw1).mpr (hdom.mono' hmeas ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs0 : 0 < s := hw0.trans_lt hs.1
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos h1s (-α)),
    abs_of_pos (Real.rpow_pos_of_pos hs0 a), ← Real.norm_eq_abs,
    ← hyext_eq (gAlphaArg_mem_Icc hb hz.2 hs.1)]
  calc (1 - s) ^ (-α) * s ^ a * ‖yext (1 - s ^ (-b) * (1 - z))‖
      ≤ (1 - s) ^ (-α) * s ^ a * M := mul_le_mul_of_nonneg_left (hyext_le _) (by positivity)
    _ = M * (1 - s) ^ (-α) * s ^ a := by ring

/-- Nonnegativity of `gAlphaOp α a b y z` on $[0, 1]$ for $\alpha < 1$, $b > 0$, and $y \ge 0$
on $[0, 1]$. -/
theorem gAlphaOp_nonneg {α a b z : ℝ} {y : ℝ → ℝ}
    (hα : α < 1) (hb : 0 < b) (hz : z ∈ Icc (0 : ℝ) 1) (hy : ∀ w ∈ Icc 0 1, 0 ≤ y w) :
    0 ≤ gAlphaOp α a b y z := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα)
  have h1z : 0 ≤ 1 - z := sub_nonneg.mpr hz.2
  have hw0 : 0 ≤ (1 - z) ^ (1 / b) := Real.rpow_nonneg h1z _
  have hw1 : (1 - z) ^ (1 / b) ≤ 1 :=
    Real.rpow_le_one h1z (sub_le_self 1 hz.1) (one_div_pos.mpr hb).le
  rw [gAlphaOp_def]
  refine mul_nonneg (inv_nonneg.mpr hG.le) ?_
  refine intervalIntegral.integral_nonneg hw1 fun s hs ↦ ?_
  rcases eq_or_lt_of_le hs.1 with rfl | hlt
  · have harg : 1 - ((1 - z) ^ (1 / b)) ^ (-b) * (1 - z) ∈ Icc (0 : ℝ) 1 := by
      rcases eq_or_lt_of_le h1z with h0 | hpos
      · simp [← h0]
      · rw [← Real.rpow_mul h1z, show (1 / b) * (-b) = -1 by field_simp [hb.ne'],
          Real.rpow_neg_one, inv_mul_cancel₀ hpos.ne', sub_self]
        exact ⟨le_rfl, zero_le_one⟩
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
      (Real.rpow_nonneg (hw0.trans hs.1) _)) (hy _ harg)
  · have harg := gAlphaArg_mem_Icc hb hz.2 hlt
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
      (Real.rpow_nonneg (hw0.trans hs.1) _)) (hy _ harg)

/-- Strict positivity of $G_\alpha y(z)$ for $z \in (0, 1]$ when $y$ is continuous and nonnegative
on $[0, 1]$ and $y(z) > 0$. -/
theorem gAlphaOp_pos_of_pos {α a b z : ℝ} {y : ℝ → ℝ}
    (hα : α < 1) (ha : -1 < a) (hb : 0 < b) (hz0 : 0 < z) (hz1 : z ≤ 1)
    (hy_cont : ContinuousOn y (Icc 0 1)) (hy_nn : ∀ w ∈ Icc 0 1, 0 ≤ y w) (hy_pos : 0 < y z) :
    0 < gAlphaOp α a b y z := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα)
  have h1z : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have hw0 : 0 ≤ (1 - z) ^ (1 / b) := Real.rpow_nonneg h1z _
  have hw_lt : (1 - z) ^ (1 / b) < 1 := by
    rcases eq_or_lt_of_le h1z with h0 | hpos
    · rw [← h0, Real.zero_rpow (one_div_pos.mpr hb).ne']; exact zero_lt_one
    · exact Real.rpow_lt_one h1z (by linarith) (one_div_pos.mpr hb)
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le hw_lt.le).mp
    (gAlphaOp_intervalIntegrable hα ha hb ⟨hz0.le, hz1⟩ hy_cont)
  rw [gAlphaOp_def, intervalIntegral.integral_of_le hw_lt.le, integral_Ioc_eq_integral_Ioo]
  refine mul_pos (inv_pos.mpr hG) ?_
  let f : ℝ → ℝ := fun s ↦ (1 - s) ^ (-α) * s ^ a * y (1 - s ^ (-b) * (1 - z))
  have hf_nn : ∀ s ∈ Ioo ((1 - z) ^ (1 / b)) 1, 0 ≤ f s := fun s hs ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
      (Real.rpow_nonneg (hw0.trans_lt hs.1).le _))
      (hy_nn _ (gAlphaArg_mem_Icc hb hz1 hs.1))
  have hlim_arg : Tendsto (fun s : ℝ ↦ 1 - s ^ (-b) * (1 - z)) (𝓝[<] 1) (𝓝[Icc 0 1] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun s : ℝ ↦ 1 - s ^ (-b) * (1 - z)) 1 :=
        continuousAt_const.sub
          ((Real.continuousAt_rpow_const 1 (-b) (Or.inl one_ne_zero)).mul continuousAt_const)
      simpa using (hc.continuousWithinAt (s := Iio 1)).tendsto
    · filter_upwards [Ioo_mem_nhdsLT hw_lt] with s hs
      exact gAlphaArg_mem_Icc hb hz1 hs.1
  have hy_lim : Tendsto (fun s : ℝ ↦ y (1 - s ^ (-b) * (1 - z))) (𝓝[<] 1) (𝓝 (y z)) :=
    (hy_cont z ⟨hz0.le, hz1⟩).tendsto.comp hlim_arg
  have hev_pos : ∀ᶠ s in 𝓝[<] 1, s ∈ Ioo ((1 - z) ^ (1 / b)) 1 ∧
      0 < y (1 - s ^ (-b) * (1 - z)) :=
    Filter.inter_mem (Ioo_mem_nhdsLT hw_lt) (hy_lim.eventually (Ioi_mem_nhds hy_pos))
  obtain ⟨l, hl1, hl_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev_pos
  have hsub_supp : Ioo (max l ((1 - z) ^ (1 / b))) 1 ⊆
      Function.support f ∩ Ioo ((1 - z) ^ (1 / b)) 1 := by
    intro s hs
    have hsl : s ∈ Ioo l 1 := ⟨(le_max_left _ _).trans_lt hs.1, hs.2⟩
    obtain ⟨hs_mem, hy_s⟩ := hl_sub hsl
    have hs0 : 0 < s := hw0.trans_lt hs_mem.1
    have h1s : 0 < 1 - s := sub_pos.mpr hs_mem.2
    have hfs_pos : 0 < f s :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos h1s _) (Real.rpow_pos_of_pos hs0 _)) hy_s
    exact ⟨Function.mem_support.mpr hfs_pos.ne', hs_mem⟩
  have hvol_pos : 0 < volume (Ioo (max l ((1 - z) ^ (1 / b))) 1) := by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr (max_lt hl1 hw_lt)
  have hsupp : 0 < volume (Function.support f ∩ Ioo ((1 - z) ^ (1 / b)) 1) :=
    hvol_pos.trans_le (measure_mono hsub_supp)
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · exact hsupp
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hf_nn s hs

/-- Power growth bound for `gAlphaOp`: if $\alpha < 1$, $a \ge 0$, $b > 0$, $p \ge 0$, $M \ge 0$,
and $y(w) \le M w^p$ on $[0, 1]$, then
$G_\alpha y(z) \le \frac{M \max(1, b^{-1})^{1 - \alpha}}{\Gamma(2 - \alpha)} z^{1 - \alpha + p}$
for all $z \in [0, 1]$. -/
theorem gAlphaOp_rpow_le {α a b p M z : ℝ} {y : ℝ → ℝ}
    (hα : α < 1) (ha : 0 ≤ a) (hb : 0 < b) (hp : 0 ≤ p) (hM : 0 ≤ M)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hy_cont : ContinuousOn y (Icc 0 1)) (hy_le : ∀ w ∈ Icc 0 1, y w ≤ M * w ^ p) :
    gAlphaOp α a b y z ≤
      M * (max 1 b⁻¹) ^ (1 - α) / Real.Gamma (2 - α) * z ^ (1 - α + p) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  rcases eq_or_lt_of_le hz0 with rfl | hz_pos
  · rw [gAlphaOp_zero]
    positivity
  · have h1z : 0 ≤ 1 - z := sub_nonneg.mpr hz1
    have hw0 : 0 ≤ (1 - z) ^ (1 / b) := Real.rpow_nonneg h1z _
    have hw1 : (1 - z) ^ (1 / b) ≤ 1 :=
      Real.rpow_le_one h1z (sub_le_self 1 hz0) (one_div_pos.mpr hb).le
    have hint_lhs := gAlphaOp_intervalIntegrable (a := a) hα (by linarith) hb ⟨hz0, hz1⟩ hy_cont
    have hint_rpow : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ (-α))
        volume ((1 - z) ^ (1 / b)) 1 := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume 0 (1 - (1 - z) ^ (1 / b)) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      simpa [sub_self] using (h0.comp_sub_left 1).symm
    have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ (M * z ^ p) * (1 - s) ^ (-α))
        volume ((1 - z) ^ (1 / b)) 1 := hint_rpow.const_mul _
    have hmono : (∫ s in ((1 - z) ^ (1 / b))..1,
          (1 - s) ^ (-α) * s ^ a * y (1 - s ^ (-b) * (1 - z))) ≤
        ∫ s in ((1 - z) ^ (1 / b))..1, (M * z ^ p) * (1 - s) ^ (-α) := by
      rw [intervalIntegral.integral_of_le hw1, intervalIntegral.integral_of_le hw1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hw1).mp hint_lhs)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hw1).mp hint_rhs)
        measurableSet_Ioo fun s hs ↦ ?_
      have hs0 : 0 < s := hw0.trans_lt hs.1
      have h1s : 0 < 1 - s := sub_pos.mpr hs.2
      have harg_mem := gAlphaArg_mem_Icc hb hz1 hs.1
      have harg_le := gAlphaArg_le_self hb hz1 hs0 hs.2.le
      have hy_bd : y (1 - s ^ (-b) * (1 - z)) ≤ M * z ^ p :=
        (hy_le _ harg_mem).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow harg_mem.1 harg_le hp) hM)
      have hsa : s ^ a ≤ 1 := Real.rpow_le_one hs0.le hs.2.le ha
      have hprod : s ^ a * y (1 - s ^ (-b) * (1 - z)) ≤ M * z ^ p := by
        rcases le_or_gt 0 (y (1 - s ^ (-b) * (1 - z))) with hy0 | hy0
        · exact (mul_le_mul_of_nonneg_right hsa hy0).trans (by simpa using hy_bd)
        · exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hs0.le _) hy0.le).trans
            (by positivity)
      calc (1 - s) ^ (-α) * s ^ a * y (1 - s ^ (-b) * (1 - z))
          = (1 - s) ^ (-α) * (s ^ a * y (1 - s ^ (-b) * (1 - z))) := by ring
        _ ≤ (1 - s) ^ (-α) * (M * z ^ p) :=
            mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg h1s.le _)
        _ = (M * z ^ p) * (1 - s) ^ (-α) := by ring
    have hint_val : ∫ s in ((1 - z) ^ (1 / b))..1, (1 - s) ^ (-α) =
        (1 - (1 - z) ^ (1 / b)) ^ (1 - α) / (1 - α) := by
      have hcomp := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-α)) 1
        (a := (1 - z) ^ (1 / b)) (b := 1)
      rw [hcomp, sub_self, integral_rpow (Or.inl (by linarith)), show (-α + 1 : ℝ) = 1 - α by ring,
        Real.zero_rpow h1α.ne', sub_zero]
    have hpow_le : (1 - (1 - z) ^ (1 / b)) ^ (1 - α) ≤ (max 1 b⁻¹) ^ (1 - α) * z ^ (1 - α) := by
      have h1w := one_sub_rpow_le_of_mem_Icc h1z (sub_le_self 1 hz0) (one_div_pos.mpr hb)
      rw [sub_sub_cancel] at h1w
      have hpow := Real.rpow_le_rpow (sub_nonneg.mpr hw1) h1w h1α.le
      rw [Real.mul_rpow (le_trans zero_le_one (le_max_left _ _)) hz_pos.le] at hpow
      simpa only [one_div] using hpow
    have hGamma2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
      rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α.ne']
    rw [gAlphaOp_def]
    calc (Real.Gamma (1 - α))⁻¹ *
          ∫ s in ((1 - z) ^ (1 / b))..1, (1 - s) ^ (-α) * s ^ a * y (1 - s ^ (-b) * (1 - z))
        ≤ (Real.Gamma (1 - α))⁻¹ *
            ∫ s in ((1 - z) ^ (1 / b))..1, (M * z ^ p) * (1 - s) ^ (-α) :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hG1.le)
      _ = (Real.Gamma (1 - α))⁻¹ *
            ((M * z ^ p) * ((1 - (1 - z) ^ (1 / b)) ^ (1 - α) / (1 - α))) := by
          rw [intervalIntegral.integral_const_mul, hint_val]
      _ ≤ (Real.Gamma (1 - α))⁻¹ *
            ((M * z ^ p) * (((max 1 b⁻¹) ^ (1 - α) * z ^ (1 - α)) / (1 - α))) := by
          gcongr
      _ = M * (max 1 b⁻¹) ^ (1 - α) / Real.Gamma (2 - α) * (z ^ (1 - α) * z ^ p) := by
          rw [hGamma2]; field_simp [hG1.ne', h1α.ne']
      _ = M * (max 1 b⁻¹) ^ (1 - α) / Real.Gamma (2 - α) * z ^ (1 - α + p) := by
          rw [← Real.rpow_add hz_pos]

/-- Shifted-variable representation of $G_\alpha$: for $b > 0$ and $0 \le z < 1$,
$(G_\alpha y)(z) = \frac{1}{b\,\Gamma(1 - \alpha)} (1 - z)^{\frac{a + 1}{b}}
\int_0^z \left(1 - \left(\frac{1 - z}{1 - w}\right)^{1/b}\right)^{-\alpha}
\frac{y(w)}{(1 - w)^{1 + \frac{a + 1}{b}}}\,\mathrm{d}w$. -/
theorem gAlphaOp_eq_shifted {α a b z : ℝ} {y : ℝ → ℝ}
    (hb : 0 < b) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    gAlphaOp α a b y z =
      (b * Real.Gamma (1 - α))⁻¹ * (1 - z) ^ ((a + 1) / b) *
        ∫ w in (0 : ℝ)..z,
          (1 - ((1 - z) / (1 - w)) ^ (1 / b)) ^ (-α) *
            (y w / (1 - w) ^ (1 + (a + 1) / b)) := by
  rcases eq_or_lt_of_le hz0 with rfl | hz_pos
  · simp
  · have h1z : 0 < 1 - z := sub_pos.mpr hz1
    have hs0_pos : 0 < (1 - z) ^ (1 / b) := Real.rpow_pos_of_pos h1z _
    have hs0_lt : (1 - z) ^ (1 / b) < 1 :=
      Real.rpow_lt_one h1z.le (by linarith) (one_div_pos.mpr hb)
    let φ : ℝ → ℝ := fun s ↦ 1 - s ^ (-b) * (1 - z)
    have hφ_deriv : ∀ s ∈ Ioo ((1 - z) ^ (1 / b)) 1,
        HasDerivWithinAt φ (b * s ^ (-b - 1) * (1 - z)) (Ioo ((1 - z) ^ (1 / b)) 1) s := by
      intro s hs
      have hs_pos : 0 < s := hs0_pos.trans hs.1
      have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (-b)) (-b * s ^ (-b - 1)) s :=
        Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')
      have hd2 : HasDerivAt φ (0 - (-b * s ^ (-b - 1)) * (1 - z)) s :=
        (hasDerivAt_const s 1).sub (hd1.mul_const (1 - z))
      exact (hd2.congr_deriv (by ring)).hasDerivWithinAt
    have hφ_inj : InjOn φ (Ioo ((1 - z) ^ (1 / b)) 1) := by
      intro s₁ hs₁ s₂ hs₂ h
      have hs₁_pos : 0 < s₁ := hs0_pos.trans hs₁.1
      have hs₂_pos : 0 < s₂ := hs0_pos.trans hs₂.1
      have h1 : s₁ ^ (-b) * (1 - z) = s₂ ^ (-b) * (1 - z) := by
        dsimp only [φ] at h; linarith
      have h2 : s₁ ^ (-b) = s₂ ^ (-b) := mul_right_cancel₀ h1z.ne' h1
      exact Real.rpow_left_injOn (neg_ne_zero.mpr hb.ne') hs₁_pos.le hs₂_pos.le h2
    have hφ_img : φ '' Ioo ((1 - z) ^ (1 / b)) 1 = Ioo 0 z := by
      ext w
      constructor
      · rintro ⟨s, hs, rfl⟩
        have hs_pos : 0 < s := hs0_pos.trans hs.1
        have hsb_gt : 1 - z < s ^ b := by
          have h1 := Real.rpow_lt_rpow hs0_pos.le hs.1 hb
          rwa [← Real.rpow_mul h1z.le, one_div_mul_cancel hb.ne', Real.rpow_one] at h1
        have hsb_lt : s ^ b < 1 := Real.rpow_lt_one hs_pos.le hs.2 hb
        have hsb_pos : 0 < s ^ b := Real.rpow_pos_of_pos hs_pos b
        have hw0 : 0 < 1 - s ^ (-b) * (1 - z) := by
          rw [Real.rpow_neg hs_pos.le, sub_pos, inv_mul_lt_one₀ hsb_pos]
          exact hsb_gt
        have hwz : 1 - s ^ (-b) * (1 - z) < z := by
          have hinv : 1 < s ^ (-b) := by
            rw [Real.rpow_neg hs_pos.le]
            exact one_lt_inv₀ hsb_pos |>.mpr hsb_lt
          linarith [lt_mul_of_one_lt_left h1z hinv]
        exact ⟨hw0, hwz⟩
      · intro hw
        have h1w : 0 < 1 - w := sub_pos.mpr (hw.2.trans hz1)
        let s : ℝ := ((1 - z) / (1 - w)) ^ (1 / b)
        have hratio_pos : 0 < (1 - z) / (1 - w) := div_pos h1z h1w
        have hratio_lt : (1 - z) / (1 - w) < 1 := (div_lt_one h1w).mpr (by linarith [hw.2])
        have h1z_lt_ratio : 1 - z < (1 - z) / (1 - w) :=
          lt_div_iff₀ h1w |>.mpr (mul_lt_of_lt_one_right h1z (by linarith [hw.1]))
        refine ⟨s, ⟨Real.rpow_lt_rpow h1z.le h1z_lt_ratio (one_div_pos.mpr hb),
          Real.rpow_lt_one hratio_pos.le hratio_lt (one_div_pos.mpr hb)⟩, ?_⟩
        dsimp only [φ, s]
        rw [← Real.rpow_mul hratio_pos.le, show (1 / b) * (-b) = -1 by field_simp [hb.ne'],
          Real.rpow_neg_one, inv_div, div_mul_cancel₀ _ h1z.ne']
        ring
    let G : ℝ → ℝ := fun w ↦
      (1 - ((1 - z) / (1 - w)) ^ (1 / b)) ^ (-α) * (y w / (1 - w) ^ (1 + (a + 1) / b))
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj G
    rw [hφ_img] at hcov
    have hfactor : ∀ s ∈ Ioo ((1 - z) ^ (1 / b)) 1,
        (1 - z) ^ ((a + 1) / b) * (|b * s ^ (-b - 1) * (1 - z)| • G (φ s)) =
          b * ((1 - s) ^ (-α) * s ^ a * y (φ s)) := by
      intro s hs
      have hs_pos : 0 < s := hs0_pos.trans hs.1
      have h1φ : 1 - φ s = s ^ (-b) * (1 - z) := by dsimp only [φ]; ring
      have hratio : (1 - z) / (1 - φ s) = s ^ b := by
        rw [h1φ, mul_comm (s ^ (-b)), ← div_div, div_self h1z.ne', one_div,
          Real.rpow_neg hs_pos.le, inv_inv]
      have hpow_ratio : ((1 - z) / (1 - φ s)) ^ (1 / b) = s := by
        rw [hratio, ← Real.rpow_mul hs_pos.le, mul_one_div_cancel hb.ne', Real.rpow_one]
      have hpow_den : (1 - φ s) ^ (1 + (a + 1) / b) =
          s ^ (-b - a - 1) * (1 - z) ^ (1 + (a + 1) / b) := by
        rw [h1φ, Real.mul_rpow (Real.rpow_nonneg hs_pos.le _) h1z.le, ← Real.rpow_mul hs_pos.le]
        congr 1
        congr 1
        field_simp [hb.ne']
        ring
      have hderiv_pos : 0 < b * s ^ (-b - 1) * (1 - z) := by positivity
      dsimp only [G]
      rw [smul_eq_mul, abs_of_pos hderiv_pos, hpow_ratio, hpow_den]
      have hzp : (1 - z) ^ ((a + 1) / b) * (1 - z) / (1 - z) ^ (1 + (a + 1) / b) = 1 := by
        rw [← Real.rpow_add_one h1z.ne', add_comm ((a + 1) / b) 1]
        exact div_self (Real.rpow_pos_of_pos h1z _).ne'
      have hsp : s ^ (-b - 1) / s ^ (-b - a - 1) = s ^ a := by
        rw [← Real.rpow_sub hs_pos]
        congr 1
        ring
      calc (1 - z) ^ ((a + 1) / b) *
            ((b * s ^ (-b - 1) * (1 - z)) *
              ((1 - s) ^ (-α) * (y (φ s) / (s ^ (-b - a - 1) * (1 - z) ^ (1 + (a + 1) / b)))))
          = b * ((1 - z) ^ ((a + 1) / b) * (1 - z) / (1 - z) ^ (1 + (a + 1) / b)) *
              (s ^ (-b - 1) / s ^ (-b - a - 1)) * ((1 - s) ^ (-α) * y (φ s)) := by ring
        _ = b * ((1 - s) ^ (-α) * s ^ a * y (φ s)) := by rw [hzp, hsp]; ring
    have hmul : (1 - z) ^ ((a + 1) / b) * ∫ w in (0 : ℝ)..z, G w =
        b * ∫ s in ((1 - z) ^ (1 / b))..1, (1 - s) ^ (-α) * s ^ a * y (φ s) := by
      rw [intervalIntegral.integral_of_le hz_pos.le, intervalIntegral.integral_of_le hs0_lt.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, hcov,
        ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hfactor s hs
    have hG_eq : (b * Real.Gamma (1 - α))⁻¹ * (1 - z) ^ ((a + 1) / b) *
          ∫ w in (0 : ℝ)..z, G w =
        (Real.Gamma (1 - α))⁻¹ *
          ∫ s in ((1 - z) ^ (1 / b))..1, (1 - s) ^ (-α) * s ^ a * y (φ s) := by
      calc (b * Real.Gamma (1 - α))⁻¹ * (1 - z) ^ ((a + 1) / b) * ∫ w in (0 : ℝ)..z, G w
          = (b * Real.Gamma (1 - α))⁻¹ * ((1 - z) ^ ((a + 1) / b) * ∫ w in (0 : ℝ)..z, G w) := by
            ring
        _ = (b * Real.Gamma (1 - α))⁻¹ *
              (b * ∫ s in ((1 - z) ^ (1 / b))..1, (1 - s) ^ (-α) * s ^ a * y (φ s)) := by
            rw [hmul]
        _ = (Real.Gamma (1 - α))⁻¹ *
              ∫ s in ((1 - z) ^ (1 / b))..1, (1 - s) ^ (-α) * s ^ a * y (φ s) := by
            field_simp [hb.ne']
    rw [gAlphaOp_def]
    exact hG_eq.symm

/-- For $0 < \alpha < 1$ and $1 < m$, and each canonical boundary exponent tuple `P`
(`dirichletExponents`, `neumannExponents`, `robinExponents`), the expression
$1 - s^{-a}(1 - z)$ differs from the integrand argument $1 - s^{-b}(1 - z)$ of `gAlphaOp` for all
$z < 1$ and $s \in (0, 1)$. -/
theorem not_gAlpha_prose_substitution_eq {α m z s : ℝ} {P : SelfSimilarExponents}
    (hα0 : 0 < α) (hm : 1 < m)
    (hP : P = dirichletExponents α m ∨ P = neumannExponents α m ∨ P = robinExponents α m)
    (hz1 : z < 1) (hs0 : 0 < s) (hs1 : s < 1) :
    1 - s ^ (-P.a) * (1 - z) ≠ 1 - s ^ (-P.b) * (1 - z) := by
  have hab : P.a < P.b := by
    rcases hP with rfl | rfl | rfl
    · simp only [dirichletExponents_a, dirichletExponents_b]; linarith
    · simp only [neumannExponents_a, neumannExponents_b]
      rw [show (m + 1) / (m + 2) * α = (m + 1) * (α / (m + 2)) by ring]
      exact lt_mul_of_one_lt_left (div_pos hα0 (by linarith)) (by linarith)
    · simp only [robinExponents_a, robinExponents_b]
      exact div_lt_self hα0 hm
  intro h
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  have hpow : s ^ (-P.a) = s ^ (-P.b) := mul_right_cancel₀ h1z.ne' (by linarith)
  have hlog := congrArg Real.log hpow
  rw [Real.log_rpow hs0, Real.log_rpow hs0] at hlog
  have heq : -P.a = -P.b := mul_right_cancel₀ (Real.log_neg hs0 hs1).ne hlog
  linarith

/-! ### Self-Similar Erdélyi–Kober and Riemann–Liouville Reductions -/

/-- On a compactly supported self-similar profile $U(\eta) = C\,y(1 - \eta / \eta^*)$ ($\eta \le
\eta^*$, $0$ for $\eta > \eta^*$), the Erdélyi–Kober operator $I_{-1/b}^{a, 1-\alpha} U$ at
$\eta = \eta^* (1 - z)$ reduces to $C\,(G_\alpha y)(z)$ for all $z \in [0, 1]$. -/
theorem erdelyiKoberIntegral_selfSimilarProfile {α a b C ηstar z : ℝ} {U y : ℝ → ℝ}
    (hα : α < 1) (ha : -1 < a) (hb : 0 < b) (hη : 0 < ηstar) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hy : ContinuousOn y (Icc 0 1))
    (hU_supp : ∀ η > ηstar, U η = 0)
    (hU_eq : ∀ η ∈ Icc 0 ηstar, U η = C * y (1 - η / ηstar)) :
    erdelyiKoberIntegral (-1 / b) a (1 - α) U (ηstar * (1 - z)) = C * gAlphaOp α a b y z := by
  have h1z : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  let w : ℝ := (1 - z) ^ (1 / b)
  have hw0 : 0 ≤ w := Real.rpow_nonneg h1z _
  have hw1 : w ≤ 1 := Real.rpow_le_one h1z (sub_le_self 1 hz0) (one_div_pos.mpr hb).le
  have hinv_b : 1 / (-1 / b) = -b := by field_simp [hb.ne']
  rw [erdelyiKoberIntegral_def, gAlphaOp_def, hinv_b]
  simp_rw [show (1 - α) - 1 = -α by ring]
  let f : ℝ → ℝ := fun s ↦ (1 - s) ^ (-α) * s ^ a * U (ηstar * (1 - z) * s ^ (-b))
  let g : ℝ → ℝ := fun s ↦ (1 - s) ^ (-α) * s ^ a * y (1 - s ^ (-b) * (1 - z))
  have hf_zero : ∀ᵐ s ∂volume, s ∈ uIoc 0 w → f s = 0 := by
    have hs_ne : ∀ᵐ s ∂volume, s ≠ w := by rw [ae_iff]; simp
    filter_upwards [hs_ne] with s hsw hs
    rw [uIoc_of_le hw0] at hs
    have hs_lt : s < w := lt_of_le_of_ne hs.2 hsw
    have hs_pos : 0 < s := hs.1
    have h1z_pos : 0 < 1 - z := by
      rcases eq_or_lt_of_le h1z with h0 | hpos
      · exfalso
        have hw_zero : w = 0 := by
          dsimp only [w]; rw [← h0, Real.zero_rpow (one_div_pos.mpr hb).ne']
        linarith
      · exact hpos
    have hsb_lt : s ^ b < 1 - z := by
      have h1 := Real.rpow_lt_rpow hs_pos.le hs_lt hb
      rwa [show w ^ b = 1 - z by
        dsimp only [w]; rw [← Real.rpow_mul h1z, one_div_mul_cancel hb.ne', Real.rpow_one]] at h1
    have hsb_pos : 0 < s ^ b := Real.rpow_pos_of_pos hs_pos b
    have harg_gt : ηstar < ηstar * (1 - z) * s ^ (-b) := by
      rw [mul_assoc, Real.rpow_neg hs_pos.le]
      have h1 : 1 < (1 - z) * (s ^ b)⁻¹ := by
        rw [← div_eq_mul_inv]
        exact (one_lt_div hsb_pos).mpr hsb_lt
      calc ηstar = ηstar * 1 := (mul_one ηstar).symm
        _ < ηstar * ((1 - z) * (s ^ b)⁻¹) := mul_lt_mul_of_pos_left h1 hη
    dsimp only [f]
    rw [hU_supp _ harg_gt, mul_zero]
  have hf_right : ∀ᵐ s ∂volume, s ∈ uIoc w 1 → f s = C * g s := by
    filter_upwards with s hs
    rw [uIoc_of_le hw1] at hs
    have hs_gt : w < s := hs.1
    have hs_pos : 0 < s := hw0.trans_lt hs_gt
    have hsb_pos : 0 < s ^ b := Real.rpow_pos_of_pos hs_pos b
    have hle_sb : 1 - z ≤ s ^ b := by
      rcases eq_or_lt_of_le h1z with h0 | hpos
      · rw [← h0]; exact hsb_pos.le
      · have h1 := Real.rpow_lt_rpow hw0 hs_gt hb
        have hwb : w ^ b = 1 - z := by
          dsimp only [w]; rw [← Real.rpow_mul h1z, one_div_mul_cancel hb.ne', Real.rpow_one]
        rw [hwb] at h1
        exact h1.le
    have harg_mem : ηstar * (1 - z) * s ^ (-b) ∈ Icc 0 ηstar := by
      refine ⟨mul_nonneg (mul_nonneg hη.le h1z) (Real.rpow_nonneg hs_pos.le _), ?_⟩
      rw [mul_assoc, Real.rpow_neg hs_pos.le]
      calc ηstar * ((1 - z) * (s ^ b)⁻¹)
          ≤ ηstar * 1 := mul_le_mul_of_nonneg_left
              (mul_inv_le_one_of_le₀ hle_sb hsb_pos.le) hη.le
        _ = ηstar := mul_one ηstar
    have hquot : 1 - ηstar * (1 - z) * s ^ (-b) / ηstar = 1 - s ^ (-b) * (1 - z) := by
      field_simp [hη.ne']
    dsimp only [f, g]
    rw [hU_eq _ harg_mem, hquot]
    ring
  have hint_left : IntervalIntegrable f volume 0 w :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ (0 : ℝ)) volume 0 w).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hf_zero.mono fun s hs hmem ↦ (hs hmem).symm))
  have hint_g : IntervalIntegrable g volume w 1 :=
    gAlphaOp_intervalIntegrable hα ha hb ⟨hz0, hz1⟩ hy
  have hint_right : IntervalIntegrable f volume w 1 :=
    (hint_g.const_mul C).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hf_right.mono fun s hs hmem ↦ (hs hmem).symm))
  have hint0 : ∫ s in (0 : ℝ)..w, f s = 0 := by
    rw [intervalIntegral.integral_congr_ae hf_zero, intervalIntegral.integral_zero]
  have hint1 : ∫ s in w..1, f s = C * ∫ s in w..1, g s := by
    rw [intervalIntegral.integral_congr_ae hf_right, intervalIntegral.integral_const_mul]
  change (Real.Gamma (1 - α))⁻¹ * ∫ s in (0 : ℝ)..1, f s =
    C * ((Real.Gamma (1 - α))⁻¹ * ∫ s in w..1, g s)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right, hint0, zero_add,
    hint1]
  ring

/-- Time-fractional Riemann–Liouville reduction for the self-similar ansatz $u(x, t) =
t^a U(x t^{-b})$: for $b > 0$ and $t > 0$,
$(I_{0^+}^{1 - \alpha} u(x, \cdot))(t) = t^{a - \alpha + 1}
\bigl(I_{-1/b}^{a, 1 - \alpha} U\bigr)(x t^{-b})$. -/
theorem riemannLiouvilleIntegral_selfSimilarProfile {α a b x t : ℝ} {U : ℝ → ℝ}
    (hb : 0 < b) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun τ ↦ selfSimilarAnsatz a b U x τ) t =
      t ^ (a - α + 1) * erdelyiKoberIntegral (-1 / b) a (1 - α) U (x * t ^ (-b)) := by
  have hinv_b : 1 / (-1 / b) = -b := by field_simp [hb.ne']
  rw [MeasureTheory.riemannLiouvilleIntegral_def, erdelyiKoberIntegral_def, hinv_b]
  simp_rw [show (1 - α) - 1 = -α by ring, smul_eq_mul]
  let φ : ℝ → ℝ := fun s ↦ t * s
  have hφ_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ t (Ioo 0 1) s := fun s _ ↦
    (((hasDerivAt_id s).const_mul t).congr_deriv (mul_one t)).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioo 0 1) := fun _ _ _ _ h ↦ mul_left_cancel₀ ht.ne' h
  have hφ_img : φ '' Ioo 0 1 = Ioo 0 t := by
    ext τ
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨mul_pos ht hs.1, mul_lt_of_lt_one_right ht hs.2⟩
    · intro hτ
      refine ⟨τ / t, ⟨div_pos hτ.1 ht, (div_lt_one ht).mpr hτ.2⟩, ?_⟩
      dsimp only [φ]
      exact mul_div_cancel₀ _ ht.ne'
  let K : ℝ → ℝ := fun τ ↦
    ((t - τ) ^ (-α) / Real.Gamma (1 - α)) * selfSimilarAnsatz a b U x τ
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj K
  rw [hφ_img] at hcov
  rw [hcov]
  have hpull : (t ^ (a - α + 1) *
        ((Real.Gamma (1 - α))⁻¹ *
          ∫ s in (0 : ℝ)..1, (1 - s) ^ (-α) * s ^ a * U (x * t ^ (-b) * s ^ (-b)))) =
      ∫ s in Ioo (0 : ℝ) 1,
        t ^ (a - α + 1) * (Real.Gamma (1 - α))⁻¹ *
          ((1 - s) ^ (-α) * s ^ a * U (x * t ^ (-b) * s ^ (-b))) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
  rw [hpull]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hs0 : 0 < s := hs.1
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hts : 0 < t * s := mul_pos ht hs0
  dsimp only [φ, K]
  rw [smul_eq_mul, abs_of_pos ht, selfSimilarAnsatz_of_pos hts]
  have h1 : (t - t * s) ^ (-α) = t ^ (-α) * (1 - s) ^ (-α) := by
    rw [show t - t * s = t * (1 - s) by ring, Real.mul_rpow ht.le h1s.le]
  have h2 : (t * s) ^ a = t ^ a * s ^ a := Real.mul_rpow ht.le hs0.le
  have h3 : x * (t * s) ^ (-b) = x * t ^ (-b) * s ^ (-b) := by
    rw [Real.mul_rpow ht.le hs0.le]; ring
  have h4 : t * (t ^ (-α) * t ^ a) = t ^ (a - α + 1) := by
    calc t * (t ^ (-α) * t ^ a) = t ^ (1 : ℝ) * t ^ (-α) * t ^ a := by rw [Real.rpow_one]; ring
      _ = t ^ (1 + -α) * t ^ a := by rw [← Real.rpow_add ht]
      _ = t ^ (a - α + 1) := by rw [← Real.rpow_add ht]; congr 1; ring
  rw [h1, h2, h3]
  calc t * (((t ^ (-α) * (1 - s) ^ (-α)) / Real.Gamma (1 - α)) *
        ((t ^ a * s ^ a) * U (x * t ^ (-b) * s ^ (-b))))
      = (t * (t ^ (-α) * t ^ a)) * (Real.Gamma (1 - α))⁻¹ *
          ((1 - s) ^ (-α) * s ^ a * U (x * t ^ (-b) * s ^ (-b))) := by ring
    _ = t ^ (a - α + 1) * (Real.Gamma (1 - α))⁻¹ *
          ((1 - s) ^ (-α) * s ^ a * U (x * t ^ (-b) * s ^ (-b))) := by rw [h4]

/-! ### Wetting-Front Boundary Parameter Equivalences -/

/-- Exact equivalence between the Dirichlet wetting-front formula $\eta^* = y(1)^{-m/2}$ and the
boundary condition $U(0) = (\eta^*)^{2/m} y(1) = 1$. -/
theorem dirichlet_wettingFront_bc {m ηstar y1 : ℝ}
    (hm : 0 < m) (hη : 0 < ηstar) (hy1 : 0 < y1) :
    ηstar ^ (2 / m) * y1 = 1 ↔ ηstar = 1 / Real.sqrt (y1 ^ m) := by
  have hy1m : 0 < y1 ^ m := Real.rpow_pos_of_pos hy1 m
  have hsqrt : Real.sqrt (y1 ^ m) = y1 ^ (m / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hy1.le]
    ring_nf
  constructor
  · intro h
    have hpow : ηstar ^ (2 / m) = y1⁻¹ := eq_inv_of_mul_eq_one_left h
    have h2 : (ηstar ^ (2 / m)) ^ (m / 2) = (y1⁻¹) ^ (m / 2) := congrArg (· ^ (m / 2)) hpow
    rw [← Real.rpow_mul hη.le, show (2 / m) * (m / 2) = (1 : ℝ) by field_simp [hm.ne'],
      Real.rpow_one, Real.inv_rpow hy1.le, ← one_div, ← hsqrt] at h2
    exact h2
  · intro h
    subst h
    rw [one_div, hsqrt, Real.inv_rpow (Real.rpow_pos_of_pos hy1 _).le,
      ← Real.rpow_mul hy1.le, show (m / 2) * (2 / m) = (1 : ℝ) by field_simp [hm.ne'],
      Real.rpow_one, inv_mul_cancel₀ hy1.ne']

/-- Exact equivalence between the Neumann wetting-front formula
$\eta^* = \left(\frac{m + 1}{(y^{m + 1})'(1)}\right)^{m / (m + 2)}$ and the boundary flux
condition $U(0)^m U'_+(0) = -1$ for $U(\eta) = (\eta^*)^{2/m} y(1 - \eta / \eta^*)$ on
$[0, \eta^*]$. -/
theorem neumann_wettingFront_bc {m ηstar y1 y'1 : ℝ} {U y : ℝ → ℝ}
    (hm : 0 < m) (hη : 0 < ηstar) (hy1 : 0 < y1) (hy'1 : 0 < y'1)
    (hy_val : y 1 = y1) (hy_deriv : HasDerivWithinAt y y'1 (Iic 1) 1)
    (hU_eq : EqOn U (fun η ↦ ηstar ^ (2 / m) * y (1 - η / ηstar)) (Icc 0 ηstar)) :
    U 0 ^ m * derivWithin U (Ici 0) 0 = -1 ↔
      ηstar = ((m + 1) / ((m + 1) * y1 ^ m * y'1)) ^ (m / (m + 2)) := by
  have hC : 0 < ηstar ^ (2 / m) := Real.rpow_pos_of_pos hη _
  have hmap : MapsTo (fun η : ℝ ↦ 1 - η / ηstar) (Icc 0 ηstar) (Iic 1) := fun η hη_mem ↦
    sub_le_self 1 (div_nonneg hη_mem.1 hη.le)
  have haff : HasDerivWithinAt (fun η : ℝ ↦ 1 - η / ηstar) (-ηstar⁻¹) (Icc 0 ηstar) 0 := by
    have h0 := ((hasDerivAt_const (0 : ℝ) 1).sub ((hasDerivAt_id (0 : ℝ)).div_const ηstar))
    exact (h0.congr_deriv (by ring)).hasDerivWithinAt
  have hy_deriv' : HasDerivWithinAt y y'1 (Iic 1) (1 - 0 / ηstar) := by
    simpa [zero_div, sub_zero] using hy_deriv
  have hcomp : HasDerivWithinAt (fun η ↦ ηstar ^ (2 / m) * y (1 - η / ηstar))
      (ηstar ^ (2 / m) * (y'1 * (-ηstar⁻¹))) (Icc 0 ηstar) 0 :=
    (hy_deriv'.comp (0 : ℝ) haff hmap).const_mul (ηstar ^ (2 / m))
  have hIcc_mem : Icc 0 ηstar ∈ 𝓝[Ici (0 : ℝ)] 0 := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iio ηstar, Iio_mem_nhds hη, fun η ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩
  have hUd : HasDerivWithinAt U (ηstar ^ (2 / m) * (y'1 * (-ηstar⁻¹))) (Ici 0) 0 := by
    refine (hcomp.mono_of_mem_nhdsWithin hIcc_mem).congr_of_eventuallyEq ?_
      (hU_eq ⟨le_rfl, hη.le⟩)
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hη] with η hη_lt hη_ge
    exact hU_eq ⟨hη_ge, hη_lt.le⟩
  have hU0 : U 0 = ηstar ^ (2 / m) * y1 := by
    rw [hU_eq ⟨le_rfl, hη.le⟩]
    simp [hy_val]
  have hflux_eq : U 0 ^ m * derivWithin U (Ici 0) 0 =
      -(ηstar ^ ((m + 2) / m) * (y1 ^ m * y'1)) := by
    rw [hUd.derivWithin (uniqueDiffWithinAt_Ici 0), hU0,
      Real.mul_rpow hC.le hy1.le, ← Real.rpow_mul hη.le,
      show (2 / m) * m = 2 by field_simp [hm.ne'],
      show ηstar ^ (2 : ℝ) * y1 ^ m * (ηstar ^ (2 / m) * (y'1 * (-ηstar⁻¹))) =
        -(ηstar ^ (2 : ℝ) * ηstar ^ (2 / m) * ηstar⁻¹ * (y1 ^ m * y'1)) by ring]
    congr 1
    have hexp : ηstar ^ (2 : ℝ) * ηstar ^ (2 / m) * ηstar⁻¹ = ηstar ^ ((m + 2) / m) := by
      rw [← Real.rpow_add hη, ← Real.rpow_neg_one, ← Real.rpow_add hη]
      congr 1
      field_simp [hm.ne']
      ring
    rw [hexp]
  rw [hflux_eq]
  have hsimp : (m + 1) / ((m + 1) * y1 ^ m * y'1) = (y1 ^ m * y'1)⁻¹ := by
    field_simp [show m + 1 ≠ 0 by linarith, (Real.rpow_pos_of_pos hy1 _).ne', hy'1.ne']
  rw [hsimp]
  constructor
  · intro h
    have hpos : ηstar ^ ((m + 2) / m) * (y1 ^ m * y'1) = 1 := by linarith
    have hinv : ηstar ^ ((m + 2) / m) = (y1 ^ m * y'1)⁻¹ := eq_inv_of_mul_eq_one_left hpos
    have hpow := congrArg (· ^ (m / (m + 2))) hinv
    rwa [← Real.rpow_mul hη.le,
      show ((m + 2) / m) * (m / (m + 2)) = (1 : ℝ) by
        field_simp [hm.ne', show m + 2 ≠ 0 by linarith],
      Real.rpow_one] at hpow
  · intro h
    subst h
    rw [← Real.rpow_mul (inv_nonneg.mpr (by positivity)),
      show (m / (m + 2)) * ((m + 2) / m) = (1 : ℝ) by
        field_simp [hm.ne', show m + 2 ≠ 0 by linarith],
      Real.rpow_one, inv_mul_cancel₀ (mul_pos (Real.rpow_pos_of_pos hy1 _) hy'1).ne']

/-- Exact equivalence between the Robin wetting-front formula $\eta^* = \frac{m}{(y^m)'(1)}$ and
the boundary flux condition $U(0)^m U'_+(0) = -U(0)$ for
$U(\eta) = (\eta^*)^{2/m} y(1 - \eta / \eta^*)$ on $[0, \eta^*]$. -/
theorem robin_wettingFront_bc {m ηstar y1 y'1 : ℝ} {U y : ℝ → ℝ}
    (hm : 0 < m) (hη : 0 < ηstar) (hy1 : 0 < y1) (hy'1 : 0 < y'1)
    (hy_val : y 1 = y1) (hy_deriv : HasDerivWithinAt y y'1 (Iic 1) 1)
    (hU_eq : EqOn U (fun η ↦ ηstar ^ (2 / m) * y (1 - η / ηstar)) (Icc 0 ηstar)) :
    U 0 ^ m * derivWithin U (Ici 0) 0 = -U 0 ↔
      ηstar = m / (m * y1 ^ (m - 1) * y'1) := by
  have hC : 0 < ηstar ^ (2 / m) := Real.rpow_pos_of_pos hη _
  have hmap : MapsTo (fun η : ℝ ↦ 1 - η / ηstar) (Icc 0 ηstar) (Iic 1) := fun η hη_mem ↦
    sub_le_self 1 (div_nonneg hη_mem.1 hη.le)
  have haff : HasDerivWithinAt (fun η : ℝ ↦ 1 - η / ηstar) (-ηstar⁻¹) (Icc 0 ηstar) 0 := by
    have h0 := ((hasDerivAt_const (0 : ℝ) 1).sub ((hasDerivAt_id (0 : ℝ)).div_const ηstar))
    exact (h0.congr_deriv (by ring)).hasDerivWithinAt
  have hy_deriv' : HasDerivWithinAt y y'1 (Iic 1) (1 - 0 / ηstar) := by
    simpa [zero_div, sub_zero] using hy_deriv
  have hcomp : HasDerivWithinAt (fun η ↦ ηstar ^ (2 / m) * y (1 - η / ηstar))
      (ηstar ^ (2 / m) * (y'1 * (-ηstar⁻¹))) (Icc 0 ηstar) 0 :=
    (hy_deriv'.comp (0 : ℝ) haff hmap).const_mul (ηstar ^ (2 / m))
  have hIcc_mem : Icc 0 ηstar ∈ 𝓝[Ici (0 : ℝ)] 0 := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iio ηstar, Iio_mem_nhds hη, fun η ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩
  have hUd : HasDerivWithinAt U (ηstar ^ (2 / m) * (y'1 * (-ηstar⁻¹))) (Ici 0) 0 := by
    refine (hcomp.mono_of_mem_nhdsWithin hIcc_mem).congr_of_eventuallyEq ?_
      (hU_eq ⟨le_rfl, hη.le⟩)
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hη] with η hη_lt hη_ge
    exact hU_eq ⟨hη_ge, hη_lt.le⟩
  have hU0 : U 0 = ηstar ^ (2 / m) * y1 := by
    rw [hU_eq ⟨le_rfl, hη.le⟩]
    simp [hy_val]
  rw [hUd.derivWithin (uniqueDiffWithinAt_Ici 0), hU0,
    Real.mul_rpow hC.le hy1.le, ← Real.rpow_mul hη.le,
    show (2 / m) * m = 2 by field_simp [hm.ne'],
    Real.rpow_two]
  have hsimp : m / (m * y1 ^ (m - 1) * y'1) = (y1 ^ (m - 1) * y'1)⁻¹ := by
    field_simp [hm.ne', (Real.rpow_pos_of_pos hy1 _).ne', hy'1.ne']
  rw [hsimp]
  have hy1_eq : y1 ^ m = y1 * y1 ^ (m - 1) := by
    conv_lhs => rw [show m = 1 + (m - 1) by ring]
    rw [Real.rpow_add hy1, Real.rpow_one]
  constructor
  · intro h
    have h1 : ηstar * (y1 ^ (m - 1) * y'1) = 1 := by
      have h' : (ηstar ^ (2 / m) * y1) * (ηstar * (y1 ^ (m - 1) * y'1)) =
          (ηstar ^ (2 / m) * y1) * 1 := by
        calc (ηstar ^ (2 / m) * y1) * (ηstar * (y1 ^ (m - 1) * y'1))
            = -(ηstar ^ 2 * (y1 * y1 ^ (m - 1)) * (ηstar ^ (2 / m) * (y'1 * (-ηstar⁻¹)))) := by
              field_simp [hη.ne']
          _ = -(ηstar ^ 2 * y1 ^ m * (ηstar ^ (2 / m) * (y'1 * (-ηstar⁻¹)))) := by rw [← hy1_eq]
          _ = -(-(ηstar ^ (2 / m) * y1)) := by rw [h]
          _ = (ηstar ^ (2 / m) * y1) * 1 := by ring
      exact mul_left_cancel₀ (mul_pos hC hy1).ne' h'
    exact eq_inv_of_mul_eq_one_left h1
  · intro h
    subst h
    have hy1m1_pos : 0 < y1 ^ (m - 1) := Real.rpow_pos_of_pos hy1 _
    rw [hy1_eq]
    field_simp [hy1.ne', hy1m1_pos.ne', hy'1.ne']

end Papers.arxiv_2106_05138
