module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Camilli, Adriano Festa, "A system of
   of Hamilton-Jacobi equations characterizing geodesic centroidal tessellations",
   arXiv:2106.10663 (v3), https://arxiv.org/abs/2106.10663. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10663.MetricExamples
public import Papers.arxiv_2106_10663.ViscosityUniqueness
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.Compact

/-!
# Mean Field Games Interpretation and Vanishing Viscosity Limit

Formalization of Section 4 of Camilli–Festa (`arXiv:2106.10663v3`) on
canonical `TauCeti.Probability` multivariate Gaussian and Gaussian-mixture carriers:

* Gaussian mixture model (`\eqref{eq:intro_mix}`) via
  `TauCeti.Probability.multivariateGaussianMixturePDFReal` and posterior responsibilities
  (`mixtureResponsibility`, `\eqref{eq:intro_resp}`).
* Exact exponential-value representation `multivariateGaussianPDFReal_eq_exp_value` of the
  Gaussian ansatz `\eqref{eq:intro_sol}` and unit-mass verification via `IsProbabilityMeasure`.
* Weighted and unweighted soft-clustering cluster equivalences
  (`soft_clustering_cell_iff_weighted_value_min`, `soft_clustering_cell_iff_value_min`,
  `Camilli_Festa_17_5_22.tex:470-475`), together with the unweighted counterexample
  `soft_clustering_unweighted_counterexample` for unequal mixture weights.
* Second-order verification (`mfg_gaussian_hjb_exact`, `mfg_gaussian_fokker_planck_exact`) of the
  viscous multi-population Mean Field Games system `\eqref{eq:intro_MFG}`, including coordinate
  Laplacian and vanishing flux divergence.
* Small-variance / vanishing viscosity limit (`vanishing_viscosity_ergodic_and_value`,
  `vanishing_viscosity_responsibility_limit`, `sigma_linear_scaling_limit_counterexample`,
  `vanishing_viscosity_dirac_continuity`, `ergodic_constant_quadratic_eq_zero`,
  `quadratic_limit_is_viscosity_sol`, `quadratic_to_eikonal_equivalence`,
  `\eqref{eq:intro_MFG_limit}`).

## Main declarations

* `mixtureResponsibility`, `mixtureResponsibility_nonneg`, `sum_mixtureResponsibility_eq_one`,
  `mixtureResponsibility_gaussianMixture_eq`: posterior responsibilities and relation to
  `TauCeti.Probability.multivariateGaussianMixturePDFReal`.
* `multivariateGaussianPDFReal_eq_exp_value`: exact `\eqref{eq:intro_sol}` density formula,
  nonnegativity, and normalization.
* `soft_clustering_cell_iff_weighted_value_min`, `soft_clustering_cell_iff_value_min`,
  `soft_clustering_unweighted_counterexample`: soft-clustering equivalence and counterexample.
* `mfg_gaussian_hjb_exact`, `mfg_gaussian_fokker_planck_exact`, `mfg_gaussian_system_posDef`:
  exact second-order viscous HJB and Fokker–Planck PDE verification.
* `vanishing_viscosity_ergodic_and_value`, `sigma_linear_scaling_limit_counterexample`,
  `vanishing_viscosity_dirac_continuity`, `vanishing_viscosity_responsibility_limit`,
  `ergodic_constant_quadratic_eq_zero`, `quadratic_limit_is_viscosity_sol`,
  `quadratic_to_eikonal_equivalence`: vanishing viscosity limit, ergodic constant `λ = 0`,
  viscosity solution verification, and eikonal equivalence.

## Source correspondence

Read against `Camilli_Festa_17_5_22.tex` (`arXiv:2106.10663v3`),
Section 4 (`\label{sec:MFG_inter}`, `\eqref{eq:intro_mix}`–`\eqref{eq:intro_mean_limit}`).

## Formalization notes

* Line 477 of `Camilli_Festa_17_5_22.tex` prints `\Sigma_k = \sigma I` with
  `\varepsilon / \sigma^2 \to 1`; `sigma_linear_scaling_limit_counterexample` shows
  `\Sigma_k = \sigma I` gives limit `0`, while variance scaling `\Sigma_k = \sigma^2 I` yields
  `\frac{1}{2}|x - \mu_k|^2` (`vanishing_viscosity_ergodic_and_value`).
* Lines 470–475 identify `S^k_{u,\varepsilon}` via `max_j \gamma_{j,\varepsilon}` with unweighted
  `min_j u_{j,\varepsilon}`; `soft_clustering_cell_iff_weighted_value_min` and
  `soft_clustering_unweighted_counterexample` show that unequal `\alpha_k C_k` shift the cell
  comparison by `-\varepsilon \ln(\alpha_k C_k)`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2106_10663

section GaussianMixtureAndMFG

/-- Posterior responsibility `γ_k(x) = (α_k m_k(x)) / ∑_j α_j m_j(x)` (`\eqref{eq:intro_resp}`). -/
@[expose]
def mixtureResponsibility {d K : ℕ}
    (α : Fin K → ℝ) (m : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (α k * m k x) / ∑ j : Fin K, α j * m j x

/-- Defining formula for `mixtureResponsibility`. -/
lemma mixtureResponsibility_def {d K : ℕ}
    (α : Fin K → ℝ) (m : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    mixtureResponsibility α m = fun k x ↦ (α k * m k x) / ∑ j : Fin K, α j * m j x :=
  rfl

/-- Evaluation formula for `mixtureResponsibility`. -/
@[simp]
lemma mixtureResponsibility_apply {d K : ℕ}
    (α : Fin K → ℝ) (m : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    mixtureResponsibility α m k x = (α k * m k x) / ∑ j : Fin K, α j * m j x :=
  rfl

lemma mixtureResponsibility_nonneg {d K : ℕ}
    {α : Fin K → ℝ} {m : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    (hα : ∀ j, 0 ≤ α j) (hm : ∀ j x, 0 ≤ m j x) (k : Fin K)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ mixtureResponsibility α m k x :=
  div_nonneg (mul_nonneg (hα k) (hm k x))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hα j) (hm j x))

lemma sum_mixtureResponsibility_eq_one {d K : ℕ}
    {α : Fin K → ℝ} {m : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hpos : 0 < ∑ j : Fin K, α j * m j x) :
    ∑ k : Fin K, mixtureResponsibility α m k x = 1 := by
  simp only [mixtureResponsibility_apply, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- When `α` is a simplex weight vector and every covariance matrix `Σ k` is positive definite,
the responsibility denominator equals `TauCeti.Probability.multivariateGaussianMixturePDFReal`
and `mixtureResponsibility` specializes to the Gaussian mixture posterior. -/
theorem mixtureResponsibility_gaussianMixture_eq {d K : ℕ}
    (α : Convexity.StdSimplex ℝ≥0 (Fin K))
    (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (S : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (hS : ∀ k, (S k).PosDef)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin K, (α.weights j : ℝ) *
        TauCeti.Probability.multivariateGaussianPDFReal (μ j) (S j) x) =
      TauCeti.Probability.multivariateGaussianMixturePDFReal α μ S x ∧
    mixtureResponsibility (fun j ↦ (α.weights j : ℝ))
        (fun j z ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ j) (S j) z) k x =
      ((α.weights k : ℝ) * TauCeti.Probability.multivariateGaussianPDFReal (μ k) (S k) x) /
        TauCeti.Probability.multivariateGaussianMixturePDFReal α μ S x := by
  have hsum :
      (∑ j : Fin K, (α.weights j : ℝ) *
          TauCeti.Probability.multivariateGaussianPDFReal (μ j) (S j) x) =
        TauCeti.Probability.multivariateGaussianMixturePDFReal α μ S x :=
    (TauCeti.Probability.multivariateGaussianMixturePDFReal_eq_sum_of_posDef
      (fun j _ ↦ hS j) x).symm
  refine ⟨hsum, ?_⟩
  rw [mixtureResponsibility_apply, hsum]

/-- Exact `\eqref{eq:intro_sol}` representation of `TauCeti.Probability.multivariateGaussianPDFReal`
in terms of the quadratic value function `u(z) = (ε / 2) * ⟪S⁻¹ (z - μ), z - μ⟫`, together with
nonnegativity and unit total integral via `IsProbabilityMeasure`. -/
theorem multivariateGaussianPDFReal_eq_exp_value {d : ℕ}
    {ε : ℝ} (hε : 0 < ε)
    (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ (ε / 2) * ⟪S⁻¹.toEuclideanLin (z - μ), z - μ⟫
    TauCeti.Probability.multivariateGaussianPDFReal μ S x =
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) * Real.exp (-u x / ε) ∧
    0 ≤ TauCeti.Probability.multivariateGaussianPDFReal μ S x ∧
    ∫ z, TauCeti.Probability.multivariateGaussianPDFReal μ S z = 1 := by
  intro u
  refine ⟨?_, TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ S x, ?_⟩
  · rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [Fintype.card_fin, u]
    congr 2
    rw [real_inner_comm (x - μ) (S⁻¹.toEuclideanLin (x - μ))]
    field_simp [hε.ne']
  · have hmeas_eq :
        (fun z ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal μ S z)) =
          TauCeti.Probability.multivariateGaussianPDF μ S := by
      ext z
      rw [TauCeti.Probability.multivariateGaussianPDF_def]
    have hlint :
        ∫⁻ z, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal μ S z) ∂volume =
          1 := by
      rw [hmeas_eq, ← setLIntegral_univ, ← MeasureTheory.withDensity_apply _ MeasurableSet.univ,
        ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ]
      exact measure_univ
    have heq := MeasureTheory.integral_eq_lintegral_of_nonneg_ae (μ := volume)
      (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ S))
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ S).aestronglyMeasurable
    rw [hlint, ENNReal.toReal_one] at heq
    exact heq

/-- General weighted soft-clustering equivalence (`Camilli_Festa_17_5_22.tex:470-475`): when
`m_j(x) = C_j * exp(-u_j(x) / ε)` with `0 < ε`, `0 < α_j`, `0 < C_j`, maximizing posterior
responsibility `γ_k(x)` is equivalent to minimizing the log-weight-shifted value function
`u_k(x) - ε * log(α_k * C_k)`. -/
theorem soft_clustering_cell_iff_weighted_value_min {d K : ℕ}
    {ε : ℝ} (hε : 0 < ε)
    {α C : Fin K → ℝ} (hα : ∀ j, 0 < α j) (hC : ∀ j, 0 < C j)
    (u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    let m : Fin K → EuclideanSpace ℝ (Fin d) → ℝ := fun j z ↦ C j * Real.exp (-u j z / ε)
    (∀ j : Fin K, mixtureResponsibility α m j x ≤ mixtureResponsibility α m k x) ↔
      (∀ j : Fin K, u k x - ε * Real.log (α k * C k) ≤ u j x - ε * Real.log (α j * C j)) := by
  intro m
  have hden_pos : 0 < ∑ l : Fin K, α l * m l x :=
    Finset.sum_pos (fun l _ ↦ mul_pos (hα l) (mul_pos (hC l) (Real.exp_pos _)))
      ⟨k, Finset.mem_univ k⟩
  have hterm : ∀ j : Fin K,
      α j * m j x = Real.exp (-(u j x - ε * Real.log (α j * C j)) / ε) := by
    intro j
    have hexp_eq :
        -(u j x - ε * Real.log (α j * C j)) / ε = Real.log (α j * C j) + -u j x / ε := by
      field_simp [hε.ne']
      ring
    rw [hexp_eq, Real.exp_add, Real.exp_log (mul_pos (hα j) (hC j))]
    dsimp only [m]
    ring
  refine forall_congr' fun j ↦ ?_
  rw [mixtureResponsibility_apply, mixtureResponsibility_apply,
    div_le_div_iff_of_pos_right hden_pos, hterm j, hterm k, Real.exp_le_exp,
    div_le_div_iff_of_pos_right hε]
  constructor <;> intro h <;> linarith

/-- Soft-clustering equivalence (`Camilli_Festa_17_5_22.tex:470-475`): when
`m_j(x) = C_0 * exp(-u_j(x)/ε)` with `0 < ε`, `0 < C_0`, and equal mixture weights `α_j = α_0 > 0`,
maximizing posterior responsibility `γ_k(x)` is equivalent to minimizing the value function
`u_k(x)`. -/
theorem soft_clustering_cell_iff_value_min {d K : ℕ}
    {ε C₀ α₀ : ℝ} (hε : 0 < ε) (hC₀ : 0 < C₀) (hα₀ : 0 < α₀)
    (u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    let m : Fin K → EuclideanSpace ℝ (Fin d) → ℝ := fun j z ↦ C₀ * Real.exp (-u j z / ε)
    (∀ j : Fin K, mixtureResponsibility (fun _ ↦ α₀) m j x ≤
        mixtureResponsibility (fun _ ↦ α₀) m k x) ↔
      (∀ j : Fin K, u k x ≤ u j x) := by
  intro m
  have hw := soft_clustering_cell_iff_weighted_value_min hε (fun _ ↦ hα₀) (fun _ ↦ hC₀) u k x
  dsimp only at hw
  rw [hw]
  refine forall_congr' fun j ↦ ?_
  constructor <;> intro h <;> linarith

/-- Concrete counterexample showing that unweighted value minimization `min_j u_j(x)` differs from
posterior responsibility maximization `max_j γ_j(x)` when mixture weights `α_k` are unequal
(`K = 2, d = 1, ε = 1, α = ![1/4, 3/4], C_0 = 1`): at `x = 0`, `u_0(0) = 0 < 1/2 = u_1(0)`,
yet `γ_0(0) < γ_1(0)` since `3 * exp(-1/2) > 1`. -/
theorem soft_clustering_unweighted_counterexample :
    let α : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let μ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, WithLp.toLp 2 ![1]]
    let u : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun j z ↦ (1 / 2 : ℝ) * ‖z - μ j‖ ^ 2
    let m : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun j z ↦ (1 : ℝ) * Real.exp (-u j z / 1)
    (∀ j : Fin 2, 0 < α j) ∧
      (∑ j : Fin 2, α j = 1) ∧
      u 0 0 < u 1 0 ∧
      mixtureResponsibility α m 0 0 < mixtureResponsibility α m 1 0 ∧
      (∀ j : Fin 2, u 0 0 ≤ u j 0) ∧
      ¬ (∀ j : Fin 2, mixtureResponsibility α m j 0 ≤ mixtureResponsibility α m 0 0) := by
  intro α μ u m
  have hα_pos : ∀ j : Fin 2, 0 < α j := fun j ↦ by
    fin_cases j <;> norm_num [α]
  have hα_sum : ∑ j : Fin 2, α j = 1 := by
    simp [Fin.sum_univ_two, α]
    norm_num
  have hu0 : u 0 0 = 0 := by
    simp [u, μ]
  have hu1 : u 1 0 = 1 / 2 := by
    simp [u, μ, EuclideanSpace.norm_sq_eq]
  have hexp_half_lt : Real.exp (1 / 2 : ℝ) < 3 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hlt9 : Real.exp (1 / 2 : ℝ) ^ 2 < (3 : ℝ) ^ 2 := by
      rw [hsq]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hm_lt : α 0 * m 0 0 < α 1 * m 1 0 := by
    have hm0 : α 0 * m 0 0 = 1 / 4 := by
      simp [α, m, hu0]
    have hm1 : α 1 * m 1 0 = (3 / 4 : ℝ) * (Real.exp (1 / 2 : ℝ))⁻¹ := by
      simp only [α, m, hu1, one_mul, div_one]
      rw [Real.exp_neg]
      rfl
    rw [hm0, hm1]
    have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    rw [lt_mul_inv_iff₀ hexp_pos]
    linarith
  have hden_pos : 0 < ∑ j : Fin 2, α j * m j 0 :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hα_pos j) (mul_pos one_pos (Real.exp_pos _)))
      ⟨0, Finset.mem_univ 0⟩
  have hresp_lt : mixtureResponsibility α m 0 0 < mixtureResponsibility α m 1 0 := by
    simp only [mixtureResponsibility_apply]
    exact div_lt_div_of_pos_right hm_lt hden_pos
  have hu01 : u 0 0 < u 1 0 := by linarith
  refine ⟨hα_pos, hα_sum, hu01, hresp_lt, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact le_rfl
    · exact hu01.le
  · intro hmax
    exact hresp_lt.not_ge (hmax 1)

/-- Exact verification of the second-order viscous Hamilton–Jacobi equation in
`\eqref{eq:intro_MFG}` for `u(x) = (ε / 2) * ⟪prec (x - μ), x - μ⟫` and
`λ = ε ^ 2 * ∑ i, ⟪prec (e i), e i⟫`, explicitly computing the coordinate Laplacian
`Δu(x) = ∑ i, deriv (fun t ↦ ⟪Du (x + t • e_i), e_i⟫) 0` and verifying
`-ε * Δu(x) + (1/2) * ‖Du(x)‖^2 + λ = (ε^2 / 2) * ⟪(prec^* * prec) (x - μ), x - μ⟫` and
`u(μ) = 0`. -/
theorem mfg_gaussian_hjb_exact {d : ℕ}
    (ε : ℝ)
    (prec : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hprec_symm : ∀ a b, ⟪prec a, b⟫ = ⟪a, prec b⟫)
    (μ x : EuclideanSpace ℝ (Fin d)) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (ε / 2) * ⟪prec (z - μ), z - μ⟫
    let Du : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ ε • prec (z - μ)
    let lapU : ℝ :=
      ∑ i : Fin d,
        deriv
          (fun t : ℝ ↦ ⟪Du (x + t • EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫) 0
    let lam : ℝ :=
      ε ^ 2 * ∑ i : Fin d, ⟪prec (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫
    u μ = 0 ∧
      (∀ z, HasFDerivAt u (InnerProductSpace.toDual ℝ _ (Du z)) z) ∧
      (∀ i : Fin d,
        HasDerivAt
          (fun t : ℝ ↦ ⟪Du (x + t • EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫)
          (ε * ⟪prec (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫) 0) ∧
      lapU = ε * ∑ i : Fin d, ⟪prec (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫ ∧
      -ε * lapU + (1 / 2 : ℝ) * ‖Du x‖ ^ 2 + lam =
        (ε ^ 2 / 2 : ℝ) * ⟪(ContinuousLinearMap.adjoint prec * prec) (x - μ), x - μ⟫ := by
  intro u Du lapU lam
  have hderiv : ∀ i : Fin d,
      HasDerivAt
        (fun t : ℝ ↦ ⟪Du (x + t • EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫)
        (ε * ⟪prec (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫) 0 := by
    intro i
    have hline : ∀ t : ℝ,
        ⟪Du (x + t • EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫ =
          ⟪Du x, EuclideanSpace.single i 1⟫ +
            t * (ε * ⟪prec (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫) := by
      intro t
      dsimp only [Du]
      have hsub : x + t • EuclideanSpace.single i 1 - μ =
          (x - μ) + t • EuclideanSpace.single i 1 := by abel
      rw [hsub]
      simp only [map_add, map_smul, smul_add, smul_smul, inner_add_left, real_inner_smul_left]
      ring
    simp_rw [hline]
    have hd := ((hasDerivAt_id (0 : ℝ)).mul_const
      (ε * ⟪prec (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫)).const_add
      ⟪Du x, EuclideanSpace.single i 1⟫
    simpa using hd
  have hlap_eq :
      lapU = ε * ∑ i : Fin d, ⟪prec (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫ := by
    dsimp only [lapU]
    simp_rw [fun i ↦ (hderiv i).deriv]
    rw [← Finset.mul_sum]
  refine ⟨by simp [u], fun z ↦ ?_, hderiv, hlap_eq, ?_⟩
  · have hsub : HasFDerivAt (fun w ↦ w - μ) (ContinuousLinearMap.id ℝ _) z :=
      (hasFDerivAt_id z).sub_const μ
    have h1 : HasFDerivAt (fun w ↦ prec (w - μ)) prec z := by
      simpa [Function.comp_def] using prec.hasFDerivAt.comp z hsub
    have h2 : HasFDerivAt (fun w ↦ w - μ) (ContinuousLinearMap.id ℝ _) z := hsub
    have hprod : HasFDerivAt (fun w ↦ ⟪prec (w - μ), w - μ⟫)
        (InnerProductSpace.toDual ℝ _
          (prec (z - μ) + ContinuousLinearMap.adjoint prec (z - μ))) z := by
      have hcomp := (isBoundedBilinearMap_inner (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin d))).hasFDerivAt (prec (z - μ), z - μ) |>.comp z (h1.prodMk h2)
      refine hcomp.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, IsBoundedBilinearMap.deriv_apply,
        InnerProductSpace.toDual_apply_apply]
      rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
        real_inner_comm (prec v) (z - μ)]
    have hadj_self : ContinuousLinearMap.adjoint prec (z - μ) = prec (z - μ) := by
      apply ext_inner_right ℝ
      intro w
      rw [ContinuousLinearMap.adjoint_inner_left, hprec_symm]
    rw [hadj_self, ← two_smul ℝ (prec (z - μ))] at hprod
    have hscaled := hprod.const_mul (ε / 2)
    refine hscaled.congr_fderiv ?_
    ext v
    simp only [Du, smul_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, smul_eq_mul]
    ring
  · have hnorm_sq : ‖Du x‖ ^ 2 =
        ε ^ 2 * ⟪(ContinuousLinearMap.adjoint prec * prec) (x - μ), x - μ⟫ := by
      dsimp only [Du]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_left]
    rw [hlap_eq, hnorm_sq]
    dsimp only [lam]
    ring

/-- Exact verification of the Fokker–Planck / stationary continuity equation in
`\eqref{eq:intro_MFG}` for `m(x) = C_0 * exp(-u(x) / ε)` (`ε ≠ 0`): the diffusive-advective
probability flux `J(z) = ε • Dm(z) + m(z) • Du(z)` vanishes identically everywhere on `ℝ^d`, so
`HasFDerivAt J 0 z` and the coordinate divergence `div(ε Dm + m Du) = ε Δm + div(m Du)` vanishes
at every `x`. -/
theorem mfg_gaussian_fokker_planck_exact {d : ℕ}
    {ε : ℝ} (hε : ε ≠ 0) (C₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (Du : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hu : ∀ z, HasFDerivAt u (InnerProductSpace.toDual ℝ _ (Du z)) z)
    (x : EuclideanSpace ℝ (Fin d)) :
    let m : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ C₀ * Real.exp (-u z / ε)
    let Dm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ (-(m z / ε : ℝ)) • Du z
    let flux : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ ε • Dm z + m z • Du z
    (∀ z, HasFDerivAt m (InnerProductSpace.toDual ℝ _ (Dm z)) z) ∧
      (∀ z, flux z = 0) ∧
      (∀ z, HasFDerivAt flux
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) z) ∧
      (∑ i : Fin d,
        deriv (fun t : ℝ ↦
          ⟪flux (x + t • EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫) 0 = 0) := by
  intro m Dm flux
  have hm_deriv : ∀ z, HasFDerivAt m (InnerProductSpace.toDual ℝ _ (Dm z)) z := by
    intro z
    have hdiv : HasFDerivAt (fun w ↦ -u w / ε)
        ((-ε⁻¹) • InnerProductSpace.toDual ℝ _ (Du z)) z := by
      convert (hu z).const_mul (-ε⁻¹) using 1
      ext w
      ring
    have hexp : HasFDerivAt (fun w ↦ Real.exp (-u w / ε))
        (Real.exp (-u z / ε) • ((-ε⁻¹) • InnerProductSpace.toDual ℝ _ (Du z))) z :=
      hdiv.exp
    have hmul := hexp.const_mul C₀
    refine hmul.congr_fderiv ?_
    ext v
    simp only [m, Dm, smul_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, smul_eq_mul]
    field_simp [hε]
  have hflux_zero : ∀ z, flux z = 0 := by
    intro z
    dsimp only [flux, Dm]
    rw [smul_smul, ← add_smul]
    have hcoeff : ε * -(m z / ε) + m z = 0 := by
      field_simp [hε]
      ring
    rw [hcoeff, zero_smul]
  have hflux_deriv :
      ∀ z, HasFDerivAt flux (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) z := by
    intro z
    have hfun : flux = fun _ ↦ (0 : EuclideanSpace ℝ (Fin d)) := funext hflux_zero
    rw [hfun]
    exact hasFDerivAt_const 0 z
  have hdiv_zero :
      ∑ i : Fin d,
        deriv (fun t : ℝ ↦
          ⟪flux (x + t • EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫) 0 = 0 := by
    have hinner_zero : ∀ i : Fin d, ∀ t : ℝ,
        ⟪flux (x + t • EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫ = 0 := by
      intro i t
      rw [hflux_zero, inner_zero_left]
    simp_rw [hinner_zero, deriv_const']
    simp
  exact ⟨hm_deriv, hflux_zero, hflux_deriv, hdiv_zero⟩

/-- Unified second-order viscous Mean Field Games verification
(`\eqref{eq:intro_MFG}`–`\eqref{eq:intro_sol}`) for a positive-definite covariance matrix `S`
(`hS : S.PosDef`) and viscosity `0 < ε`: connects the Gaussian ansatz
`m = \mathcal{N}(\cdot; \mu, S) = C_0 \exp(-u/\varepsilon)`
(`multivariateGaussianPDFReal_eq_exp_value`), the viscous Hamilton–Jacobi equation with
`prec = S⁻¹`, `λ = ε^2 \mathrm{Tr}(S^{-1})`, and `prec^* prec = (S^{-1})^t S^{-1}`
(`mfg_gaussian_hjb_exact`), and the stationary Fokker–Planck equation
`\varepsilon \Delta m + \mathrm{div}(m Du) = 0` (`mfg_gaussian_fokker_planck_exact`). -/
theorem mfg_gaussian_system_posDef {d : ℕ}
    {ε : ℝ} (hε : 0 < ε)
    (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    let prec : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
    let lam : ℝ := ε ^ 2 * S⁻¹.trace
    let u : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ (ε / 2) * ⟪S⁻¹.toEuclideanLin (z - μ), z - μ⟫
    let Du : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ ε • prec (z - μ)
    let lapU : ℝ :=
      ∑ i : Fin d,
        deriv
          (fun t : ℝ ↦ ⟪Du (x + t • EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫) 0
    let C₀ : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
    let m : EuclideanSpace ℝ (Fin d) → ℝ :=
      TauCeti.Probability.multivariateGaussianPDFReal μ S
    let Dm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ (-(m z / ε : ℝ)) • Du z
    let flux : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ ε • Dm z + m z • Du z
    (∀ z, m z = C₀ * Real.exp (-u z / ε)) ∧
      (∀ z, 0 ≤ m z) ∧
      (∫ z, m z = 1) ∧
      u μ = 0 ∧
      (∀ z, HasFDerivAt u (InnerProductSpace.toDual ℝ _ (Du z)) z) ∧
      (∑ i : Fin d, ⟪prec (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫ =
        S⁻¹.trace) ∧
      lapU = ε * S⁻¹.trace ∧
      ContinuousLinearMap.adjoint prec * prec =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (S⁻¹ᵀ * S⁻¹) ∧
      -ε * lapU + (1 / 2 : ℝ) * ‖Du x‖ ^ 2 + lam =
        (ε ^ 2 / 2 : ℝ) * ⟪(S⁻¹ᵀ * S⁻¹).toEuclideanLin (x - μ), x - μ⟫ ∧
      (∀ z, HasFDerivAt m (InnerProductSpace.toDual ℝ _ (Dm z)) z) ∧
      (∀ z, flux z = 0) ∧
      (∀ z, HasFDerivAt flux
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) z) ∧
      (∑ i : Fin d,
        deriv (fun t : ℝ ↦
          ⟪flux (x + t • EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫) 0 = 0) := by
  intro prec lam u Du lapU C₀ m Dm flux
  have hm_eq : ∀ z, m z = C₀ * Real.exp (-u z / ε) :=
    fun z ↦ (multivariateGaussianPDFReal_eq_exp_value hε μ hS z).1
  have hm_nonneg : ∀ z, 0 ≤ m z :=
    fun z ↦ (multivariateGaussianPDFReal_eq_exp_value hε μ hS z).2.1
  have hm_int : ∫ z, m z = 1 :=
    (multivariateGaussianPDFReal_eq_exp_value hε μ hS x).2.2
  have hprec_symm : ∀ a b, ⟪prec a, b⟫ = ⟪a, prec b⟫ := by
    intro a b
    have hadj : prec.adjoint = prec := by
      rw [Matrix.adjoint_toEuclideanCLM, hS.inv.isHermitian.eq]
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
  have htrace :
      (∑ i : Fin d, ⟪prec (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫) =
        S⁻¹.trace := by
    simp [prec, EuclideanSpace.inner_single_right, Matrix.trace]
  have hadj_mul :
      ContinuousLinearMap.adjoint prec * prec =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (S⁻¹ᵀ * S⁻¹) := by
    rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ))]
  have hu_eq : (fun z ↦ (ε / 2) * ⟪prec (z - μ), z - μ⟫) = u := by
    ext z
    dsimp only [u, prec]
    rw [Matrix.toEuclideanCLM_apply]
  obtain ⟨huμ_hjb, hu_fderiv_hjb, _, hlapU_hjb, hhjb_eq⟩ :=
    mfg_gaussian_hjb_exact ε prec hprec_symm μ x
  have huμ : u μ = 0 := by
    rw [← hu_eq]
    exact huμ_hjb
  have hu_fderiv : ∀ z, HasFDerivAt u (InnerProductSpace.toDual ℝ _ (Du z)) z := by
    rw [← hu_eq]
    exact hu_fderiv_hjb
  have hlapU : lapU = ε * S⁻¹.trace := by
    dsimp only [lapU, Du]
    rw [hlapU_hjb, htrace]
  have hhjb_eq' :
      -ε * lapU + (1 / 2 : ℝ) * ‖Du x‖ ^ 2 + lam =
        (ε ^ 2 / 2 : ℝ) * ⟪(S⁻¹ᵀ * S⁻¹).toEuclideanLin (x - μ), x - μ⟫ := by
    dsimp only [lam, lapU, Du]
    rw [← htrace, hhjb_eq, hadj_mul, Matrix.toEuclideanCLM_apply]
  have hfp := mfg_gaussian_fokker_planck_exact hε.ne' C₀ u Du hu_fderiv x
  dsimp only at hfp
  have hm_pt : ∀ z, C₀ * Real.exp (-u z / ε) = m z :=
    fun z ↦ (hm_eq z).symm
  simp_rw [hm_pt] at hfp
  rcases hfp with ⟨hm_fderiv, hflux_zero, hflux_fderiv, hdiv_zero⟩
  exact ⟨hm_eq, hm_nonneg, hm_int, huμ, hu_fderiv, htrace, hlapU, hadj_mul, hhjb_eq',
    hm_fderiv, hflux_zero, hflux_fderiv, hdiv_zero⟩

private lemma hasFDerivAt_half_norm_sq {d : ℕ} (μ x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z - μ‖ ^ 2)
      (InnerProductSpace.toDual ℝ _ (x - μ)) x := by
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - μ)
      (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).sub_const μ
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - μ‖ ^ 2)
      (InnerProductSpace.toDual ℝ _ ((2 : ℝ) • (x - μ))) x := by
    have hcomp : HasFDerivAt (fun z ↦ ‖z - μ‖ ^ 2)
        ((isBoundedBilinearMap_inner (𝕜 := ℝ)
          (E := EuclideanSpace ℝ (Fin d))).deriv (x - μ, x - μ) ∘L
          ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _))) x := by
      simpa only [Function.comp_def, real_inner_self_eq_norm_sq] using
        (isBoundedBilinearMap_inner (𝕜 := ℝ)
          (E := EuclideanSpace ℝ (Fin d))).hasFDerivAt (x - μ, x - μ) |>.comp x
          (hsub.prodMk hsub)
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, IsBoundedBilinearMap.deriv_apply,
      InnerProductSpace.toDual_apply_apply]
    rw [real_inner_smul_left, real_inner_comm v]
    ring
  have hscaled := hsq.const_mul (1 / 2 : ℝ)
  refine hscaled.congr_fderiv ?_
  ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, smul_eq_mul]
  ring

/-- Small-variance / vanishing viscosity limit (`\eqref{eq:intro_MFG_limit}`): under variance
scaling `Σ_{k,ε} = σ^2 I` with `ε, σ → 0^+` and `ε / σ^2 → 1` (and `μ_{k,ε} → μ_k`), the ergodic
constant `λ_{k,ε} = ε^2 d / σ^2 → 0`, the value function `u_{k,ε}(x) → (1/2) ‖x - μ_k‖^2`, and
the limit `u_k(x) = (1/2) ‖x - μ_k‖^2` satisfies the first-order Hamilton–Jacobi equation
`(1/2) ‖Du_k(x)‖^2 = (1/2) ‖x - μ_k‖^2`, `u_k(μ_k) = 0`. -/
theorem vanishing_viscosity_ergodic_and_value {d : ℕ}
    {ι : Type*} {l : Filter ι}
    {ε σ : ι → ℝ} {μ_seq : ι → EuclideanSpace ℝ (Fin d)}
    {μ : EuclideanSpace ℝ (Fin d)}
    (hε_lim : Tendsto ε l (𝓝 0))
    (hratio_lim : Tendsto (fun n ↦ ε n / (σ n) ^ 2) l (𝓝 1))
    (hμ_lim : Tendsto μ_seq l (𝓝 μ))
    (x : EuclideanSpace ℝ (Fin d)) :
    let lam_seq : ι → ℝ := fun n ↦ (ε n) ^ 2 * (d : ℝ) / (σ n) ^ 2
    let u_seq : ι → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun n z ↦ (ε n / (2 * (σ n) ^ 2)) * ‖z - μ_seq n‖ ^ 2
    let u_lim : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z - μ‖ ^ 2
    Tendsto lam_seq l (𝓝 0) ∧
      Tendsto (fun n ↦ u_seq n x) l (𝓝 (u_lim x)) ∧
      u_lim μ = 0 ∧
      HasFDerivAt u_lim (InnerProductSpace.toDual ℝ _ (x - μ)) x ∧
      (1 / 2 : ℝ) * ‖x - μ‖ ^ 2 + 0 = (1 / 2 : ℝ) * ‖x - μ‖ ^ 2 := by
  intro lam_seq u_seq u_lim
  refine ⟨?_, ?_, by simp [u_lim], hasFDerivAt_half_norm_sq μ x, add_zero _⟩
  · have h1 : Tendsto (fun n ↦ (ε n * (d : ℝ)) * (ε n / (σ n) ^ 2)) l (𝓝 ((0 * (d : ℝ)) * 1)) :=
      (hε_lim.mul_const (d : ℝ)).mul hratio_lim
    rw [zero_mul, zero_mul] at h1
    refine h1.congr fun n ↦ ?_
    dsimp only [lam_seq]
    ring
  · have hcoeff : Tendsto (fun n ↦ (ε n / (σ n) ^ 2) / 2) l (𝓝 (1 / 2 : ℝ)) :=
      hratio_lim.div_const 2
    have hnorm : Tendsto (fun n ↦ ‖x - μ_seq n‖ ^ 2) l (𝓝 (‖x - μ‖ ^ 2)) :=
      ((tendsto_const_nhds.sub hμ_lim).norm).pow 2
    have hprod := hcoeff.mul hnorm
    refine hprod.congr fun n ↦ ?_
    dsimp only [u_seq]
    ring

/-- Counterexample to the printed linear covariance scaling `Σ_k = σ I` in Section 4
(`\label{sec:MFG_inter}`, line 477): with `σ_n = 1/(n+1)` and `ε_n = σ_n^2` (so `ε_n, σ_n → 0^+`
and `ε_n / σ_n^2 = 1 → 1`), the value function `u_n(x) = (ε_n / (2 σ_n)) ‖x - μ‖^2` converges to
`0`, which differs from `(1/2) ‖x - μ‖^2 = 1/2` at `d = 1, μ = 0, x = 1`. -/
theorem sigma_linear_scaling_limit_counterexample :
    let σ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let ε : ℕ → ℝ := fun n ↦ (σ n) ^ 2
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    Tendsto ε atTop (𝓝 0) ∧
      Tendsto σ atTop (𝓝 0) ∧
      (∀ n : ℕ, ε n / (σ n) ^ 2 = 1) ∧
      Tendsto (fun n ↦ (ε n / (2 * σ n)) * ‖x - 0‖ ^ 2) atTop (𝓝 0) ∧
      (0 : ℝ) ≠ (1 / 2 : ℝ) * ‖x - 0‖ ^ 2 := by
  intro σ ε x
  have hσ_tendsto : Tendsto σ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using hσ_tendsto.pow 2
  have hratio : ∀ n : ℕ, ε n / (σ n) ^ 2 = 1 := fun n ↦ by
    have hpos : 0 < (σ n) ^ 2 := by
      dsimp only [σ]
      positivity
    exact div_self hpos.ne'
  have hx_norm : ‖x - 0‖ ^ 2 = 1 := by
    simp [x, EuclideanSpace.norm_eq]
  have hu_tendsto : Tendsto (fun n ↦ (ε n / (2 * σ n)) * ‖x - 0‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (1 / 2 : ℝ) * σ n) atTop (𝓝 ((1 / 2 : ℝ) * 0)) :=
      tendsto_const_nhds.mul hσ_tendsto
    rw [mul_zero] at h1
    refine h1.congr fun n ↦ ?_
    rw [hx_norm, mul_one]
    have hne : σ n ≠ 0 := by
      dsimp only [σ]
      positivity
    dsimp only [ε]
    field_simp [hne]
  refine ⟨hε_tendsto, hσ_tendsto, hratio, hu_tendsto, ?_⟩
  rw [hx_norm]
  norm_num

/-- Distributional continuity equation (`\eqref{eq:intro_MFG_limit}`, line 2): for the limiting
quadratic value function `u_k(x) = (1/2) ‖x - μ_k‖^2`, the Dirac measure `Measure.dirac (μ k)`
is a probability measure satisfying `\int ⟪Du_k(x), Dφ(x)⟫ dδ_{μ_k}(x) = 0` for every test
function `φ`. -/
theorem vanishing_viscosity_dirac_continuity {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d))
    (Dφ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (Measure.dirac μ) Set.univ = 1 ∧
      ∫ x, ⟪x - μ, Dφ x⟫ ∂(Measure.dirac μ) = 0 := by
  refine ⟨Measure.dirac_apply' μ MeasurableSet.univ ▸
    Set.indicator_of_mem (Set.mem_univ μ) 1, ?_⟩
  rw [MeasureTheory.integral_dirac]
  simp

/-- Convergence of Gaussian-mixture posterior responsibilities (`\eqref{eq:intro_resp}`) in the
vanishing-variance limit (`\eqref{eq:intro_MFG_limit}`): with isotropic covariances
`Σ_seq n k = (σ n ^ 2) • 1`, `σ n > 0`, `ε n > 0`, `ε n → 0`, `ε n / (σ n)^2 → 1`,
`μ_seq n j → μ j`, and `α_seq n j → α j > 0`, if `x` is strictly closer to `μ k` than to all
other `μ j` (`j ≠ k`), then `γ_{k,n}(x) → 1` and `γ_{j,n}(x) → 0` for `j ≠ k`. -/
theorem vanishing_viscosity_responsibility_limit {d K : ℕ}
    {ε σ : ℕ → ℝ} {μ_seq : ℕ → Fin K → EuclideanSpace ℝ (Fin d)}
    {α_seq : ℕ → Fin K → ℝ}
    {μ : Fin K → EuclideanSpace ℝ (Fin d)} {α : Fin K → ℝ}
    (hσ_pos : ∀ n, 0 < σ n)
    (hε_pos : ∀ n, 0 < ε n)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (hratio_lim : Tendsto (fun n ↦ ε n / (σ n) ^ 2) atTop (𝓝 1))
    (hμ_lim : ∀ j, Tendsto (fun n ↦ μ_seq n j) atTop (𝓝 (μ j)))
    (hα_lim : ∀ j, Tendsto (fun n ↦ α_seq n j) atTop (𝓝 (α j)))
    (hα_pos : ∀ j, 0 < α j)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin d))
    (hstrict : ∀ j, j ≠ k → ‖x - μ k‖ < ‖x - μ j‖) :
    let m_seq : ℕ → Fin K → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun n j z ↦
        TauCeti.Probability.multivariateGaussianPDFReal
          (μ_seq n j) ((σ n ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) z
    Tendsto (fun n ↦ mixtureResponsibility (α_seq n) (m_seq n) k x) atTop (𝓝 1) ∧
      ∀ j, j ≠ k →
        Tendsto (fun n ↦ mixtureResponsibility (α_seq n) (m_seq n) j x) atTop (𝓝 0) := by
  intro m_seq
  have hS_inv : ∀ n : ℕ,
      ((σ n ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
        ((σ n ^ 2)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    intro n
    have hσ2_ne : σ n ^ 2 ≠ 0 := (pow_pos (hσ_pos n) 2).ne'
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ hσ2_ne, one_smul]
  have hS_det_pos : ∀ n : ℕ,
      0 < ((σ n ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det := by
    intro n
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_pos (pow_pos (hσ_pos n) 2) _
  have hm_eq : ∀ n (j : Fin K),
      m_seq n j x =
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
          ((σ n ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det ^ (-(1 : ℝ) / 2)) *
          Real.exp (-‖x - μ_seq n j‖ ^ 2 / (2 * σ n ^ 2)) := by
    intro n j
    dsimp only [m_seq]
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin, hS_inv n]
    dsimp only
    congr 2
    have hlin :
        (((σ n ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin) (x - μ_seq n j) =
          (σ n ^ 2)⁻¹ • (x - μ_seq n j) := by
      rw [← Matrix.toEuclideanCLM_apply]
      ext i
      simp
    rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  let C_n : ℕ → ℝ := fun n ↦
    (2 * Real.pi) ^ (-(d : ℝ) / 2) *
      ((σ n ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det ^ (-(1 : ℝ) / 2)
  have hC_pos : ∀ n, 0 < C_n n := fun n ↦
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (hS_det_pos n) _)
  let r : ℕ → Fin K → ℝ := fun n j ↦
    (α_seq n j / α_seq n k) *
      Real.exp (-(‖x - μ_seq n j‖ ^ 2 - ‖x - μ_seq n k‖ ^ 2) / (2 * σ n ^ 2))
  have hαk_ev : ∀ᶠ n in atTop, 0 < α_seq n k :=
    (hα_lim k).eventually (Ioi_mem_nhds (hα_pos k))
  have hresp_eq : ∀ (j : Fin K), ∀ᶠ n in atTop,
      mixtureResponsibility (α_seq n) (m_seq n) j x = r n j / ∑ l : Fin K, r n l := by
    intro j
    filter_upwards [hαk_ev] with n hn
    have hfk_pos : 0 < α_seq n k * m_seq n k x := by
      rw [hm_eq n k]
      exact mul_pos hn (mul_pos (hC_pos n) (Real.exp_pos _))
    have hdiv_num : (α_seq n j * m_seq n j x) / (α_seq n k * m_seq n k x) = r n j := by
      rw [hm_eq n j, hm_eq n k]
      dsimp only [r]
      have hCn_ne : C_n n ≠ 0 := (hC_pos n).ne'
      have hmul_div :
          (α_seq n j * (C_n n * Real.exp (-‖x - μ_seq n j‖ ^ 2 / (2 * σ n ^ 2)))) /
            (α_seq n k * (C_n n * Real.exp (-‖x - μ_seq n k‖ ^ 2 / (2 * σ n ^ 2)))) =
            (α_seq n j / α_seq n k) *
              (Real.exp (-‖x - μ_seq n j‖ ^ 2 / (2 * σ n ^ 2)) /
                Real.exp (-‖x - μ_seq n k‖ ^ 2 / (2 * σ n ^ 2))) := by
        field_simp [hCn_ne, hn.ne']
      rw [hmul_div, ← Real.exp_sub]
      congr 2
      ring
    have hdiv_den :
        (∑ l : Fin K, α_seq n l * m_seq n l x) / (α_seq n k * m_seq n k x) =
          ∑ l : Fin K, r n l := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hm_eq n l, hm_eq n k]
      dsimp only [r]
      have hCn_ne : C_n n ≠ 0 := (hC_pos n).ne'
      have hmul_div :
          (α_seq n l * (C_n n * Real.exp (-‖x - μ_seq n l‖ ^ 2 / (2 * σ n ^ 2)))) /
            (α_seq n k * (C_n n * Real.exp (-‖x - μ_seq n k‖ ^ 2 / (2 * σ n ^ 2)))) =
            (α_seq n l / α_seq n k) *
              (Real.exp (-‖x - μ_seq n l‖ ^ 2 / (2 * σ n ^ 2)) /
                Real.exp (-‖x - μ_seq n k‖ ^ 2 / (2 * σ n ^ 2))) := by
        field_simp [hCn_ne, hn.ne']
      rw [hmul_div, ← Real.exp_sub]
      congr 2
      ring
    rw [mixtureResponsibility_apply, ← hdiv_num, ← hdiv_den, div_div_div_cancel_right₀ hfk_pos.ne']
  have hσ2_lim : Tendsto (fun n ↦ 2 * σ n ^ 2) atTop (𝓝[>] 0) := by
    have hdiv : Tendsto (fun n ↦ ε n / (ε n / σ n ^ 2)) atTop (𝓝 (0 / 1)) :=
      hε_lim.div hratio_lim one_ne_zero
    rw [zero_div] at hdiv
    have hσ2_zero : Tendsto (fun n ↦ σ n ^ 2) atTop (𝓝 0) := by
      refine hdiv.congr fun n ↦ ?_
      have hne1 : ε n ≠ 0 := (hε_pos n).ne'
      have hne2 : σ n ^ 2 ≠ 0 := (pow_pos (hσ_pos n) 2).ne'
      field_simp [hne1, hne2]
    have h2σ2_zero : Tendsto (fun n ↦ 2 * σ n ^ 2) atTop (𝓝 0) := by
      simpa using hσ2_zero.const_mul 2
    rw [tendsto_nhdsWithin_iff]
    exact ⟨h2σ2_zero, Eventually.of_forall fun n ↦ mul_pos two_pos (pow_pos (hσ_pos n) 2)⟩
  have hinv_atTop : Tendsto (fun n ↦ (2 * σ n ^ 2)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hσ2_lim
  have hr_k : ∀ᶠ n in atTop, r n k = 1 := by
    filter_upwards [hαk_ev] with n hn
    simp [r, div_self hn.ne']
  have hr_lim : ∀ j : Fin K, Tendsto (fun n ↦ r n j) atTop (𝓝 (if j = k then 1 else 0)) := by
    intro j
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      exact tendsto_const_nhds.congr' (hr_k.mono fun _ h ↦ h.symm)
    · simp only [hjk, ↓reduceIte]
      have hdiff_lim : Tendsto (fun n ↦ ‖x - μ_seq n j‖ ^ 2 - ‖x - μ_seq n k‖ ^ 2) atTop
          (𝓝 (‖x - μ j‖ ^ 2 - ‖x - μ k‖ ^ 2)) :=
        (((tendsto_const_nhds.sub (hμ_lim j)).norm).pow 2).sub
          (((tendsto_const_nhds.sub (hμ_lim k)).norm).pow 2)
      have hdiff_pos : 0 < ‖x - μ j‖ ^ 2 - ‖x - μ k‖ ^ 2 := by
        have hlt := hstrict j hjk
        nlinarith [norm_nonneg (x - μ k), norm_nonneg (x - μ j)]
      have hexp_arg_atBot :
          Tendsto (fun n ↦ -(‖x - μ_seq n j‖ ^ 2 - ‖x - μ_seq n k‖ ^ 2) / (2 * σ n ^ 2))
            atTop atBot := by
        have hpos_atTop :
            Tendsto (fun n ↦ (‖x - μ_seq n j‖ ^ 2 - ‖x - μ_seq n k‖ ^ 2) * (2 * σ n ^ 2)⁻¹)
              atTop atTop :=
          hdiff_lim.pos_mul_atTop hdiff_pos hinv_atTop
        refine (tendsto_neg_atTop_atBot.comp hpos_atTop).congr fun n ↦ ?_
        dsimp only [Function.comp_def]
        ring
      have hexp_zero :
          Tendsto
            (fun n ↦ Real.exp (-(‖x - μ_seq n j‖ ^ 2 - ‖x - μ_seq n k‖ ^ 2) / (2 * σ n ^ 2)))
            atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hexp_arg_atBot
      have hα_ratio : Tendsto (fun n ↦ α_seq n j / α_seq n k) atTop (𝓝 (α j / α k)) :=
        (hα_lim j).div (hα_lim k) (hα_pos k).ne'
      simpa [r] using hα_ratio.mul hexp_zero
  have hsum_lim : Tendsto (fun n ↦ ∑ l : Fin K, r n l) atTop (𝓝 1) := by
    have hsum_gen : ∀ s : Finset (Fin K),
        Tendsto (fun n ↦ ∑ l ∈ s, r n l) atTop
          (𝓝 (∑ l ∈ s, if l = k then (1 : ℝ) else 0)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hr_lim a).add ih
    simpa using hsum_gen Finset.univ
  refine ⟨?_, fun j hjk ↦ ?_⟩
  · have hlim_k : Tendsto (fun n ↦ r n k / ∑ l : Fin K, r n l) atTop (𝓝 1) := by
      have hdiv :
          Tendsto (fun n ↦ r n k / ∑ l : Fin K, r n l) atTop
            (𝓝 ((if k = k then (1 : ℝ) else 0) / 1)) :=
        (hr_lim k).div hsum_lim one_ne_zero
      simpa only [↓reduceIte, div_one] using hdiv
    exact hlim_k.congr' ((hresp_eq k).mono fun _ h ↦ h.symm)
  · have hlim_j : Tendsto (fun n ↦ r n j / ∑ l : Fin K, r n l) atTop (𝓝 0) := by
      have hdiv :
          Tendsto (fun n ↦ r n j / ∑ l : Fin K, r n l) atTop
            (𝓝 ((if j = k then (1 : ℝ) else 0) / 1)) :=
        (hr_lim j).div hsum_lim one_ne_zero
      simpa only [hjk, ↓reduceIte, zero_div] using hdiv
    exact hlim_j.congr' ((hresp_eq j).mono fun _ h ↦ h.symm)

private lemma gradient_eq_of_isLocalMax {d : ℕ}
    {u φ : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x₀) (hφ : DifferentiableAt ℝ φ x₀)
    (hmax : IsLocalMax (fun z ↦ u z - φ z) x₀)
    (du : EuclideanSpace ℝ (Fin d))
    (hdu : HasFDerivAt u (InnerProductSpace.toDual ℝ _ du) x₀) :
    gradient φ x₀ = du := by
  by_cases hd : d = 0
  · subst hd
    exact Subsingleton.elim _ _
  · have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
      refine ⟨⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1, 0, ?_⟩⟩
      intro h
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, Nat.pos_of_ne_zero hd⟩) h
      simp at this
    have hsub_zero : fderiv ℝ (u - φ) x₀ = 0 := hmax.fderiv_eq_zero
    rw [fderiv_sub hu hφ, sub_eq_zero] at hsub_zero
    have hfderiv_φ : fderiv ℝ φ x₀ = InnerProductSpace.toDual ℝ _ du := by
      rw [← hsub_zero, hdu.fderiv]
    rw [gradient, hfderiv_φ, LinearIsometryEquiv.symm_apply_apply]

private lemma gradient_eq_of_isLocalMin {d : ℕ}
    {u φ : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x₀) (hφ : DifferentiableAt ℝ φ x₀)
    (hmin : IsLocalMin (fun z ↦ u z - φ z) x₀)
    (du : EuclideanSpace ℝ (Fin d))
    (hdu : HasFDerivAt u (InnerProductSpace.toDual ℝ _ du) x₀) :
    gradient φ x₀ = du := by
  by_cases hd : d = 0
  · subst hd
    exact Subsingleton.elim _ _
  · have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
      refine ⟨⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1, 0, ?_⟩⟩
      intro h
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, Nat.pos_of_ne_zero hd⟩) h
      simp at this
    have hsub_zero : fderiv ℝ (u - φ) x₀ = 0 := hmin.fderiv_eq_zero
    rw [fderiv_sub hu hφ, sub_eq_zero] at hsub_zero
    have hfderiv_φ : fderiv ℝ φ x₀ = InnerProductSpace.toDual ℝ _ du := by
      rw [← hsub_zero, hdu.fderiv]
    rw [gradient, hfderiv_φ, LinearIsometryEquiv.symm_apply_apply]

/-- Viscosity solution verification for the quadratic limit (`\eqref{eq:intro_MFG_limit}`):
`u(z) = (1/2) ‖z - μ‖^2` satisfies `u(μ) = 0` and both the Crandall–Lions viscosity subsolution
and supersolution inequalities for `(1/2) ‖Du‖^2 = (1/2) ‖x - μ‖^2` on `ℝ^d`. -/
theorem quadratic_limit_is_viscosity_sol {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z - μ‖ ^ 2
    Continuous u ∧
      u μ = 0 ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
        DifferentiableAt ℝ φ x₀ →
        IsLocalMax (fun z ↦ u z - φ z) x₀ →
        (1 / 2 : ℝ) * ‖gradient φ x₀‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x₀ - μ‖ ^ 2) ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
        DifferentiableAt ℝ φ x₀ →
        IsLocalMin (fun z ↦ u z - φ z) x₀ →
        (1 / 2 : ℝ) * ‖x₀ - μ‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖gradient φ x₀‖ ^ 2) := by
  intro u
  have hcont : Continuous u :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
  refine ⟨hcont, by simp [u], fun x₀ φ hφ hmax ↦ ?_, fun x₀ φ hφ hmin ↦ ?_⟩
  · have hdu := hasFDerivAt_half_norm_sq μ x₀
    have hgrad := gradient_eq_of_isLocalMax hdu.differentiableAt hφ hmax (x₀ - μ) hdu
    rw [hgrad]
  · have hdu := hasFDerivAt_half_norm_sq μ x₀
    have hgrad := gradient_eq_of_isLocalMin hdu.differentiableAt hφ hmin (x₀ - μ) hdu
    rw [hgrad]

/-- Ergodic constant characterization (Section 4, line 494 of `Camilli_Festa_17_5_22.tex`):
the supremum of `λ : ℝ` for which `(1/2) ‖Du‖^2 + λ ≤ (1/2) ‖x - μ‖^2` admits a continuous
viscosity subsolution `u` on `ℝ^d` equals `0`. -/
theorem ergodic_constant_quadratic_eq_zero {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) :
    sSup {lam : ℝ | ∃ u : EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous u ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
        DifferentiableAt ℝ φ x₀ →
        IsLocalMax (fun z ↦ u z - φ z) x₀ →
        (1 / 2 : ℝ) * ‖gradient φ x₀‖ ^ 2 + lam ≤ (1 / 2 : ℝ) * ‖x₀ - μ‖ ^ 2} = 0 := by
  let S : Set ℝ := {lam : ℝ | ∃ u : EuclideanSpace ℝ (Fin d) → ℝ,
    Continuous u ∧
    ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      DifferentiableAt ℝ φ x₀ →
      IsLocalMax (fun z ↦ u z - φ z) x₀ →
      (1 / 2 : ℝ) * ‖gradient φ x₀‖ ^ 2 + lam ≤ (1 / 2 : ℝ) * ‖x₀ - μ‖ ^ 2}
  have h0_mem : (0 : ℝ) ∈ S := by
    refine ⟨fun z ↦ (1 / 2 : ℝ) * ‖z - μ‖ ^ 2,
      (quadratic_limit_is_viscosity_sol μ).1, fun x₀ φ hφ hmax ↦ ?_⟩
    rw [add_zero]
    exact (quadratic_limit_is_viscosity_sol μ).2.2.1 x₀ φ hφ hmax
  have hle_zero : ∀ lam ∈ S, lam ≤ 0 := by
    intro lam ⟨u, hu_cont, hu_sub⟩
    by_contra hnot
    have hlam_pos : 0 < lam := lt_of_not_ge hnot
    let r : ℝ := Real.sqrt lam
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hlam_pos
    have hcomp : IsCompact (Metric.closedBall μ r) := isCompact_closedBall μ r
    obtain ⟨z_max, _, hz_max⟩ :=
      hcomp.exists_isMaxOn ⟨μ, Metric.mem_closedBall_self hr_pos.le⟩ hu_cont.continuousOn
    let M : ℝ := u z_max
    let c : ℝ := (M - u μ + 1) / r ^ 2
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ c * ‖z - μ‖ ^ 2
    have hφ_cont : Continuous φ :=
      continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
    have hφ_diff : ∀ z, DifferentiableAt ℝ φ z := by
      intro z
      have h2 := (hasFDerivAt_half_norm_sq μ z).differentiableAt.const_mul (2 * c)
      refine DifferentiableAt.congr_of_eventuallyEq h2 (Eventually.of_forall fun w ↦ ?_)
      dsimp only [φ]
      ring
    have hbound : ∀ z' ∈ Metric.closedBall μ r \ Metric.ball μ r,
        u z' - φ z' < u μ - φ μ := by
      intro z' ⟨hz'_cl, hz'_not_ball⟩
      have hdist_eq : ‖z' - μ‖ = r := by
        rw [← dist_eq_norm]
        exact le_antisymm (Metric.mem_closedBall.mp hz'_cl) (le_of_not_gt hz'_not_ball)
      have hφ_z' : φ z' = M - u μ + 1 := by
        dsimp only [φ, c]
        rw [hdist_eq, div_mul_cancel₀ _ (pow_pos hr_pos 2).ne']
      have hu_le : u z' ≤ M := hz_max hz'_cl
      have hφ_μ : φ μ = 0 := by simp [φ]
      linarith
    obtain ⟨x₀, hx₀_ball, hx₀_max⟩ := hcomp.exists_isMaxOn_mem_subset
      (hu_cont.sub hφ_cont).continuousOn
      (Metric.mem_closedBall_self hr_pos.le)
      hbound
    have hx₀_lmax : IsLocalMax (fun z ↦ u z - φ z) x₀ :=
      hx₀_max.isLocalMax (Metric.closedBall_mem_nhds_of_mem hx₀_ball)
    have hpde := hu_sub x₀ φ (hφ_diff x₀) hx₀_lmax
    have hgrad_nn : 0 ≤ (1 / 2 : ℝ) * ‖gradient φ x₀‖ ^ 2 := by positivity
    have hx₀_norm_lt : ‖x₀ - μ‖ < r := by
      rw [← dist_eq_norm]
      exact Metric.mem_ball.mp hx₀_ball
    have hsq_lt : ‖x₀ - μ‖ ^ 2 < lam := by
      calc ‖x₀ - μ‖ ^ 2 < r ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (x₀ - μ)]) hx₀_norm_lt
        _ = lam := Real.sq_sqrt hlam_pos.le
    linarith
  exact le_antisymm (csSup_le ⟨0, h0_mem⟩ hle_zero) (le_csSup ⟨0, hle_zero⟩ h0_mem)

/-- Equivalence between the quadratic first-order MFG limit (`u_k(x) = (1/2) ‖x - μ_k‖^2`) and
the unit-speed Euclidean eikonal system (`v_k(x) = ‖x - μ_k‖ = d_C(μ_k, x)`, `\eqref{HJ}`): both
induce identical Voronoi cells and `v_k` solves
`IsEikonalValueSol euclideanControlField (μ k) 0`. -/
theorem quadratic_to_eikonal_equivalence {d K : ℕ}
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    (∀ k : Fin K, IsEikonalValueSol euclideanControlField (μ k) 0
      (fun x ↦ geodesicDist euclideanControlField (μ k) x)) ∧
    (∀ (k : Fin K) (x : EuclideanSpace ℝ (Fin d)),
      (∀ j : Fin K, (1 / 2 : ℝ) * ‖x - μ k‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x - μ j‖ ^ 2) ↔
        (∀ j : Fin K,
          geodesicDist euclideanControlField (μ k) x ≤
            geodesicDist euclideanControlField (μ j) x)) := by
  refine ⟨fun k ↦ ?_, fun k x ↦ ?_⟩
  · have h0 := isEikonalValueSol_geodesicDist
      (isAdmissible_euclideanControlField (d := d)).1 (μ k) 0
    simp only [neg_zero, zero_add] at h0
    exact h0
  · refine forall_congr' fun j ↦ ?_
    rw [(geodesicDist_euclidean (μ k) x).1, (geodesicDist_euclidean (μ j) x).1,
      dist_eq_norm, dist_eq_norm, norm_sub_rev (μ k) x, norm_sub_rev (μ j) x]
    constructor
    · intro h
      nlinarith [norm_nonneg (x - μ k), norm_nonneg (x - μ j)]
    · intro h
      nlinarith [norm_nonneg (x - μ k), norm_nonneg (x - μ j)]

end GaussianMixtureAndMFG

end Papers.arxiv_2106_10663
