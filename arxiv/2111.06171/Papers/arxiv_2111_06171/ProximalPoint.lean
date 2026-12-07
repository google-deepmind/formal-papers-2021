module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Lyle Kim, Panos Toulis, Anastasios
   Kyrillidis, "Convergence and Stability of the Stochastic Proximal Point Algorithm with
   Momentum", arXiv:2111.06171 (v1), https://arxiv.org/abs/2111.06171. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Calculus.Gradient

/-!
# Strongly Convex Proximal Point Contraction and Spectral Rates

Hilbert-space foundations, proximal operator properties, contraction matrix spectral radius,
and repaired acceleration and exponential initial-condition discount conditions for the
Stochastic Proximal Point Algorithm with Momentum (SPPAM).

## Main declarations

* `existsUnique_minimizer_of_strongConvexOn`, `minimizerOfStrongConvex`,
  `isMinOn_minimizerOfStrongConvex`, `gradient_minimizerOfStrongConvex_eq_zero`,
  `eq_minimizerOfStrongConvex_of_gradient_eq_zero`, `sq_mul_norm_sub_sq_le_norm_gradient_sq`,
  `two_mul_sub_le_norm_gradient_sq`, `isPolyakLojasiewicz_of_strongConvexOn`:
  existence and uniqueness of global minimizers for differentiable strongly convex potentials on
  real Hilbert spaces and the Polyak–Łojasiewicz gradient-dominance bounds.
* `proxPoint`, `proxPoint_eq_sub_smul_gradient`, `eq_proxPoint_iff`, `norm_proxPoint_sub_le`,
  `continuous_proxPoint`, `proxPoint_eq_tauCeti_proximalMap`, `sppamDetStep_isMinOn_variational`,
  `norm_ppamDetStep_sub_sq_le`: exact implicit proximal operator, equivalence with
  `TauCeti.proximalMap`, variational momentum characterization, `(1 + η * μ)⁻¹`-Lipschitz
  continuity, and the one-step deterministic PPAM contraction bound.
* `sppamMatrix`, `sppamTau`, `sppamMaxEigenvalue`, `sppamMinEigenvalue`, `sppamTheta`,
  `sppamMaxEigenvalue_isRoot_charpoly`, `sppamMinEigenvalue_isRoot_charpoly`,
  `sppamMinEigenvalue_le_maxEigenvalue`, `abs_sppamMinEigenvalue_lt_maxEigenvalue`,
  `sppamMatrix_spectralRadius_eq`: `2 × 2` contraction matrix, explicit eigenvalues, and exact
  complex spectral radius formula.
* `sppamMaxEigenvalue_lt_sppaRate_iff`, `cor_acc_condition_unrepaired_counterexample`:
  necessary and sufficient acceleration condition comparing SPPAM against SPPA and a concrete
  counterexample to the misprinted denominator in the main text.
* `two_mul_maxEigenvalue_pow_div_eq`, `init_discount_bound_of_tau_lt_half`,
  `thm_init_discount_unrepaired_counterexample`: exponential initial-condition discount bounds
  and counterexample showing the `T = 1` equality claim fails for all positive parameters.

## Source correspondence

From `sppam-l4dc2022-final.tex` and
`supplement.tex` (`arXiv:2111.06171v5`):

* Supplement `\label{lemma:pl-condition}`: `sq_mul_norm_sub_sq_le_norm_gradient_sq`,
  `two_mul_sub_le_norm_gradient_sq`, `isPolyakLojasiewicz_of_strongConvexOn`.
* Section 2 variational formulation, Supplement `\label{eq:acc-ppa-supp}`,
  and `\label{eq:igdhb-onestep}`: `proxPoint`, `proxPoint_eq_sub_smul_gradient`, `eq_proxPoint_iff`,
  `norm_proxPoint_sub_le`, `continuous_proxPoint`, `proxPoint_eq_tauCeti_proximalMap`,
  `sppamDetStep_isMinOn_variational`, `norm_ppamDetStep_sub_sq_le`.
* Main text `\label{lem:SPPAM-contraction}`:
  `sppamMatrix`, `sppamTau`, `sppamMaxEigenvalue`, `sppamMinEigenvalue`, `sppamTheta`,
  `sppamMaxEigenvalue_isRoot_charpoly`, `sppamMinEigenvalue_isRoot_charpoly`,
  `sppamMinEigenvalue_le_maxEigenvalue`, `abs_sppamMinEigenvalue_lt_maxEigenvalue`,
  `sppamMatrix_spectralRadius_eq`.
* Main text `\label{cor:acc-condition}` (repaired and counterexample):
  `sppamMaxEigenvalue_lt_sppaRate_iff`, `cor_acc_condition_unrepaired_counterexample`.
* Main text `\label{thm:init-discount-condition}` (repaired and counterexample):
  `two_mul_maxEigenvalue_pow_div_eq`, `init_discount_bound_of_tau_lt_half`,
  `thm_init_discount_unrepaired_counterexample`.

## Formalization Notes

1. Acceleration condition (`\label{cor:acc-condition}` in `sppam-l4dc2022-final.tex`): the
   main-text inequality displays `(1 + η * μ)^2` in the denominator of the right-hand side
   instead of `(1 + 2 * η * μ)^2` (as derived in `supplement.tex`). At `μ = 1`, `η = 7`,
   `β = 1 / 8`, the main-text inequality and `τ < 1 / 2` both hold while
   `1 / (1 + 2 * η * μ) < σ₁` (`cor_acc_condition_unrepaired_counterexample`);
   `sppamMaxEigenvalue_lt_sppaRate_iff` proves the exact equivalence with `(1 + 2 * η * μ)^2`.
2. Exponential initial-condition discount (`\label{thm:init-discount-condition}` in
   `sppam-l4dc2022-final.tex`): the main-text display asserts an exact equality
   `2 * σ₁^T / (σ₁ - σ₂) = C^T` for some `C ∈ (0, 1)` when `τ < 1 / 2`. At `T = 1`, the
   left-hand side equals `1 + 2 / (τ * (1 + η * μ)^2) > 1` for all `μ, η > 0` and `β ∈ [0, 1)`
   (witnessed with `τ < 1 / 2` at `μ = 1`, `η = 2`, `β = 0` in
   `thm_init_discount_unrepaired_counterexample`); `init_discount_bound_of_tau_lt_half` proves
   the sharp upper bounds `≤ 2 * C^(T - 1)` and `≤ τ⁻¹ * C^T` with `C = 2 * τ ∈ (0, 1)`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Matrix Polynomial Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2111_06171

/-! ### Strongly convex minimizers and Polyak–Łojasiewicz inequality -/

section StronglyConvexMinimizer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma strongConvexOn_tangent_le {f : H → ℝ} {μ : ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hd : Differentiable ℝ f) (x y : H) :
    f x + ⟪gradient f x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y :=
  hf.add_inner_add_half_le_of_hasFDerivAt (hd x).hasGradientAt.hasFDerivAt y

private lemma bddBelow_range_of_strongConvexOn {f : H → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hf : StrongConvexOn Set.univ μ f) (hd : Differentiable ℝ f) :
    BddBelow (Set.range f) := by
  refine ⟨f 0 - ‖gradient f 0‖ ^ 2 / (2 * μ), ?_⟩
  rintro _ ⟨y, rfl⟩
  have htan := strongConvexOn_tangent_le hf hd 0 y
  simp only [sub_zero] at htan
  have hcs : -‖gradient f 0‖ * ‖y‖ ≤ ⟪gradient f 0, y⟫_ℝ := by
    have h := neg_le_of_abs_le (abs_real_inner_le_norm (gradient f 0) y)
    linarith
  have hsq : 0 ≤ μ / 2 * (‖y‖ - ‖gradient f 0‖ / μ) ^ 2 := by positivity
  have hid : μ / 2 * ‖y‖ ^ 2 - ‖gradient f 0‖ * ‖y‖ =
      μ / 2 * (‖y‖ - ‖gradient f 0‖ / μ) ^ 2 - ‖gradient f 0‖ ^ 2 / (2 * μ) := by
    field_simp
    ring
  linarith

private lemma gradient_eq_zero_of_isMinOn {f : H → ℝ} (hd : Differentiable ℝ f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) :
    gradient f xStar = 0 := by
  have hloc : IsLocalMin f xStar := Eventually.of_forall fun y ↦ hxStar (mem_univ y)
  have hf0 : fderiv ℝ f xStar = 0 := hloc.hasFDerivAt_eq_zero (hd xStar).hasFDerivAt
  rw [gradient, hf0, map_zero]

/-- Existence and uniqueness of a global minimizer on `Set.univ` for a differentiable
`μ`-strongly convex function (`0 < μ`) on a real Hilbert space. -/
theorem existsUnique_minimizer_of_strongConvexOn
    {f : H → ℝ} {μ : ℝ} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hd : Differentiable ℝ f) :
    ∃! xStar : H, IsMinOn f Set.univ xStar := by
  have hbdd : BddBelow (Set.range f) := bddBelow_range_of_strongConvexOn hμ hf hd
  set m : ℝ := sInf (Set.range f)
  have hex : ∀ n : ℕ, ∃ x : H, f x < m + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : m < m + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right m (by positivity)
    rcases exists_lt_of_csInf_lt (Set.range_nonempty f) hlt with ⟨_, ⟨x, rfl⟩, hx⟩
    exact ⟨x, hx⟩
  choose seq hseq using hex
  have hm_le : ∀ x : H, m ≤ f x := fun x ↦ csInf_le hbdd (mem_range_self x)
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / (μ * ε ^ 2))
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    have hmid := hf.2 (mem_univ (seq p)) (mem_univ (seq q))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have hm_mid : m ≤ f ((1 / 2 : ℝ) • seq p + (1 / 2 : ℝ) • seq q) := hm_le _
    have hp1 : (N : ℝ) < (p : ℝ) + 1 := lt_of_le_of_lt (Nat.cast_le.2 hp) (by linarith)
    have hq1 : (N : ℝ) < (q : ℝ) + 1 := lt_of_le_of_lt (Nat.cast_le.2 hq) (by linarith)
    have h1 : 8 < (N : ℝ) * (μ * ε ^ 2) := (div_lt_iff₀ (by positivity)).1 hN
    have hp_bound : 1 / ((p : ℝ) + 1) < μ * ε ^ 2 / 8 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have h2 : (N : ℝ) * (μ * ε ^ 2) < ((p : ℝ) + 1) * (μ * ε ^ 2) :=
        mul_lt_mul_of_pos_right hp1 (by positivity)
      linarith
    have hq_bound : 1 / ((q : ℝ) + 1) < μ * ε ^ 2 / 8 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have h2 : (N : ℝ) * (μ * ε ^ 2) < ((q : ℝ) + 1) * (μ * ε ^ 2) :=
        mul_lt_mul_of_pos_right hq1 (by positivity)
      linarith
    have hnorm_sq : μ / 8 * ‖seq p - seq q‖ ^ 2 < μ * ε ^ 2 / 8 := by
      linarith [hseq p, hseq q]
    have hsq_lt : ‖seq p - seq q‖ ^ 2 < ε ^ 2 := by nlinarith
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (seq p - seq q), hε]
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hf_lim : Tendsto (f ∘ seq) atTop (𝓝 (f xStar)) :=
    hd.continuous.continuousAt.tendsto.comp hxStar
  have hm_lim : Tendsto (f ∘ seq) atTop (𝓝 m) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ hm_le (seq n)) (fun n ↦ (hseq n).le)
    simpa using (tendsto_const_nhds (x := m)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hfxStar : f xStar = m := tendsto_nhds_unique hf_lim hm_lim
  refine ⟨xStar, fun y _ ↦ hfxStar.symm ▸ hm_le y, fun y hy ↦ ?_⟩
  have hgrowth := hf.half_mul_norm_sub_sq_le_of_isMin (fun z _ ↦ hfxStar.symm ▸ hm_le z) y
  have hymin : f y ≤ f xStar := hy (mem_univ xStar)
  have hle0 : μ / 2 * ‖y - xStar‖ ^ 2 ≤ 0 := by linarith
  have hsq0 : ‖y - xStar‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle0 (half_pos hμ)) (sq_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0))

/-- The unique global minimizer on `Set.univ` of a differentiable `μ`-strongly convex function
(`0 < μ`) on a real Hilbert space. -/
noncomputable def minimizerOfStrongConvex
    (f : H → ℝ) {μ : ℝ} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hd : Differentiable ℝ f) : H :=
  Classical.choose (existsUnique_minimizer_of_strongConvexOn hμ hf hd).exists

/-- Defining formula for `minimizerOfStrongConvex`. -/
theorem minimizerOfStrongConvex_def
    (f : H → ℝ) {μ : ℝ} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hd : Differentiable ℝ f) :
    minimizerOfStrongConvex f hμ hf hd =
      Classical.choose (existsUnique_minimizer_of_strongConvexOn hμ hf hd).exists := rfl

/-- `minimizerOfStrongConvex f hμ hf hd` minimizes `f` globally on `Set.univ`. -/
theorem isMinOn_minimizerOfStrongConvex
    {f : H → ℝ} {μ : ℝ} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hd : Differentiable ℝ f) :
    IsMinOn f Set.univ (minimizerOfStrongConvex f hμ hf hd) :=
  Classical.choose_spec (existsUnique_minimizer_of_strongConvexOn hμ hf hd).exists

/-- Any global minimizer of a differentiable `μ`-strongly convex function (`0 < μ`) equals
`minimizerOfStrongConvex f hμ hf hd`. -/
theorem eq_minimizerOfStrongConvex_of_isMinOn
    {f : H → ℝ} {μ : ℝ} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hd : Differentiable ℝ f) {x : H} (hx : IsMinOn f Set.univ x) :
    x = minimizerOfStrongConvex f hμ hf hd :=
  (existsUnique_minimizer_of_strongConvexOn hμ hf hd).unique
    hx (isMinOn_minimizerOfStrongConvex hμ hf hd)

/-- The gradient of `f` vanishes at `minimizerOfStrongConvex f hμ hf hd`. -/
theorem gradient_minimizerOfStrongConvex_eq_zero
    {f : H → ℝ} {μ : ℝ} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hd : Differentiable ℝ f) :
    gradient f (minimizerOfStrongConvex f hμ hf hd) = 0 :=
  gradient_eq_zero_of_isMinOn hd (isMinOn_minimizerOfStrongConvex hμ hf hd)

/-- Any stationary point `gradient f x = 0` of a differentiable `μ`-strongly convex function
(`0 < μ`) equals `minimizerOfStrongConvex f hμ hf hd`. -/
theorem eq_minimizerOfStrongConvex_of_gradient_eq_zero
    {f : H → ℝ} {μ : ℝ} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hd : Differentiable ℝ f) {x : H} (hg : gradient f x = 0) :
    x = minimizerOfStrongConvex f hμ hf hd := by
  have hmin_x : IsMinOn f Set.univ x := by
    intro y _
    have hconv := (hf.convexOn fun _ ↦ by positivity).add_inner_le_of_hasFDerivAt
      (hd x).hasGradientAt.hasFDerivAt y
    simp only [hg, inner_zero_left, add_zero] at hconv
    exact hconv
  exact (existsUnique_minimizer_of_strongConvexOn hμ hf hd).unique
    hmin_x (isMinOn_minimizerOfStrongConvex hμ hf hd)

/-- **Polyak–Łojasiewicz inequality for strongly convex functions:** if `0 < μ`, `f` is
differentiable and `μ`-strongly convex on `Set.univ`, and `xStar` is a global minimizer of `f`,
then `μ ^ 2 * ‖x - xStar‖ ^ 2 ≤ ‖gradient f x‖ ^ 2` for every `x : H`. -/
theorem sq_mul_norm_sub_sq_le_norm_gradient_sq
    {f : H → ℝ} {μ : ℝ} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hd : Differentiable ℝ f) {xStar : H} (hxStar : IsMinOn f Set.univ xStar) (x : H) :
    μ ^ 2 * ‖x - xStar‖ ^ 2 ≤ ‖gradient f x‖ ^ 2 := by
  by_cases hx0 : ‖x - xStar‖ = 0
  · simp [hx0]
  · have hxpos : 0 < ‖x - xStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
    have h1 := strongConvexOn_tangent_le hf hd x xStar
    have h2 := strongConvexOn_tangent_le hf hd xStar x
    rw [gradient_eq_zero_of_isMinOn hd hxStar, inner_zero_left, add_zero] at h2
    rw [norm_sub_rev xStar x] at h1
    have hinner : μ * ‖x - xStar‖ ^ 2 ≤ ⟪gradient f x, x - xStar⟫_ℝ := by
      have hneg : ⟪gradient f x, xStar - x⟫_ℝ = -⟪gradient f x, x - xStar⟫_ℝ := by
        rw [show xStar - x = -(x - xStar) by abel, inner_neg_right]
      linarith
    have hcs : μ * ‖x - xStar‖ ^ 2 ≤ ‖gradient f x‖ * ‖x - xStar‖ :=
      hinner.trans (real_inner_le_norm (gradient f x) (x - xStar))
    have hlin : μ * ‖x - xStar‖ ≤ ‖gradient f x‖ :=
      le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hcs) hxpos
    nlinarith

/-- Function-value Polyak–Łojasiewicz inequality for strongly convex functions:
`2 * μ * (f x - f xStar) ≤ ‖gradient f x‖ ^ 2` for every `x xStar : H`. -/
theorem two_mul_sub_le_norm_gradient_sq
    {f : H → ℝ} {μ : ℝ} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hd : Differentiable ℝ f) (x xStar : H) :
    2 * μ * (f x - f xStar) ≤ ‖gradient f x‖ ^ 2 := by
  have h1 := strongConvexOn_tangent_le hf hd x xStar
  rw [real_inner_comm] at h1
  have hsq : 0 ≤ μ / 2 * ‖(xStar - x) + (1 / μ) • gradient f x‖ ^ 2 := by positivity
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_pow] at hsq
  have hid : μ / 2 * (‖xStar - x‖ ^ 2 + 2 * (1 / μ * ⟪xStar - x, gradient f x⟫_ℝ) +
      (1 / μ) ^ 2 * ‖gradient f x‖ ^ 2) =
      ⟪xStar - x, gradient f x⟫_ℝ + μ / 2 * ‖xStar - x‖ ^ 2 +
        ‖gradient f x‖ ^ 2 / (2 * μ) := by
    field_simp
    ring
  rw [hid] at hsq
  have hdiff : f x - f xStar ≤ ‖gradient f x‖ ^ 2 / (2 * μ) := by linarith
  rw [le_div_iff₀ (by positivity)] at hdiff
  linarith

/-- Bridge from `StrongConvexOn Set.univ μ f` to the canonical `TauCeti.IsPolyakLojasiewicz`
predicate at a global minimizer `xStar`. -/
theorem isPolyakLojasiewicz_of_strongConvexOn
    {f : H → ℝ} {μ : ℝ} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hd : Differentiable ℝ f) {xStar : H} (hxStar : IsMinOn f Set.univ xStar) :
    TauCeti.IsPolyakLojasiewicz μ (f xStar) f (gradient f) :=
  ⟨hμ, fun x ↦ ⟨hxStar (mem_univ x), two_mul_sub_le_norm_gradient_sq hμ hf hd x xStar⟩⟩

end StronglyConvexMinimizer

/-! ### Exact implicit proximal operator and deterministic PPAM contraction -/

section ProximalOperator

/-- Exact implicit proximal point operator
`prox_{η f}(z) = argmin_y { f y + (1 / (2 * η)) ‖y - z‖² }` on a real normed space. -/
noncomputable def proxPoint {H : Type*} [NormedAddCommGroup H]
    (f : H → ℝ) (η : ℝ) (z : H) : H :=
  Classical.epsilon fun xStar : H ↦
    IsMinOn (fun y ↦ f y + (1 / (2 * η)) * ‖y - z‖ ^ 2) Set.univ xStar

/-- Defining formula for `proxPoint`. -/
theorem proxPoint_def {H : Type*} [NormedAddCommGroup H]
    (f : H → ℝ) (η : ℝ) (z : H) :
    proxPoint f η z = Classical.epsilon fun xStar : H ↦
      IsMinOn (fun y ↦ f y + (1 / (2 * η)) * ‖y - z‖ ^ 2) Set.univ xStar := rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma strongConvexOn_proxObj {f : H → ℝ} {μ η : ℝ}
    (hf : StrongConvexOn Set.univ μ f) (z : H) :
    StrongConvexOn Set.univ (μ + 1 / η) (fun w ↦ f w + (1 / (2 * η)) * ‖w - z‖ ^ 2) := by
  rcases eq_or_ne η 0 with rfl | hη
  · simpa using hf
  · rw [strongConvexOn_iff_convex]
    have hconv_f : ConvexOn ℝ Set.univ (fun w : H ↦ f w - μ / 2 * ‖w‖ ^ 2) :=
      strongConvexOn_iff_convex.1 hf
    have hconv_lin : ConvexOn ℝ Set.univ
        (fun w : H ↦ -(1 / η) * ⟪w, z⟫_ℝ + (1 / (2 * η)) * ‖z‖ ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ le_of_eq ?_⟩
      simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
      calc -(1 / η) * (a * ⟪x, z⟫_ℝ + b * ⟪y, z⟫_ℝ) + 1 / (2 * η) * ‖z‖ ^ 2
          = -(1 / η) * (a * ⟪x, z⟫_ℝ + b * ⟪y, z⟫_ℝ) +
              (a + b) * (1 / (2 * η) * ‖z‖ ^ 2) := by rw [hab, one_mul]
        _ = a * (-(1 / η) * ⟪x, z⟫_ℝ + 1 / (2 * η) * ‖z‖ ^ 2) +
              b * (-(1 / η) * ⟪y, z⟫_ℝ + 1 / (2 * η) * ‖z‖ ^ 2) := by ring
    refine (hconv_f.add hconv_lin).congr fun w _ ↦ ?_
    simp only [Pi.add_apply]
    rw [norm_sub_sq_real]
    field_simp
    ring

private lemma hasGradientAt_proxObj {f : H → ℝ} {η : ℝ} (hη : η ≠ 0)
    (hd : Differentiable ℝ f) (z y : H) :
    HasGradientAt (fun w ↦ f w + (1 / (2 * η)) * ‖w - z‖ ^ 2)
      (gradient f y + (1 / η) • (y - z)) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun w : H ↦ w - z) (ContinuousLinearMap.id ℝ H) y :=
    (hasFDerivAt_id y).sub_const z
  have hsq : HasFDerivAt (fun w : H ↦ ‖w - z‖ ^ 2)
      ((2 • innerSL ℝ (y - z)).comp (ContinuousLinearMap.id ℝ H)) y := by
    change HasFDerivAt ((fun x : H ↦ ‖x‖ ^ 2) ∘ fun w : H ↦ w - z)
      ((2 • innerSL ℝ (y - z)).comp (ContinuousLinearMap.id ℝ H)) y
    exact (hasStrictFDerivAt_norm_sq (y - z)).hasFDerivAt.comp y hsub
  refine ((hd y).hasGradientAt.hasFDerivAt.add (hsq.const_mul (1 / (2 * η)))).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, toDual_apply_apply, innerSL_apply_apply, inner_add_left,
    real_inner_smul_left, nsmul_eq_mul, smul_eq_mul]
  field_simp
  ring

private lemma differentiable_proxObj {f : H → ℝ} {η : ℝ} (hη : η ≠ 0)
    (hd : Differentiable ℝ f) (z : H) :
    Differentiable ℝ (fun w ↦ f w + (1 / (2 * η)) * ‖w - z‖ ^ 2) :=
  fun y ↦ (hasGradientAt_proxObj hη hd z y).differentiableAt

private lemma proxPoint_eq_minimizerOfStrongConvex {f : H → ℝ} {μ η : ℝ} (hμ : 0 < μ)
    (hη : 0 < η) (hf : StrongConvexOn Set.univ μ f) (hd : Differentiable ℝ f) (z : H) :
    proxPoint f η z =
      minimizerOfStrongConvex (fun w ↦ f w + (1 / (2 * η)) * ‖w - z‖ ^ 2)
        (by positivity) (strongConvexOn_proxObj hf z)
        (differentiable_proxObj hη.ne' hd z) := by
  have hex : ∃ xStar : H, IsMinOn (fun w ↦ f w + (1 / (2 * η)) * ‖w - z‖ ^ 2) Set.univ xStar :=
    (existsUnique_minimizer_of_strongConvexOn (by positivity)
      (strongConvexOn_proxObj hf z) (differentiable_proxObj hη.ne' hd z)).exists
  have hspec : IsMinOn (fun w ↦ f w + (1 / (2 * η)) * ‖w - z‖ ^ 2) Set.univ (proxPoint f η z) :=
    Classical.epsilon_spec hex
  exact (existsUnique_minimizer_of_strongConvexOn (by positivity)
    (strongConvexOn_proxObj hf z) (differentiable_proxObj hη.ne' hd z)).unique
    hspec (isMinOn_minimizerOfStrongConvex _ _ _)

/-- Implicit Euler characterization of the proximal point operator:
`proxPoint f η z = z - η • gradient f (proxPoint f η z)`. -/
theorem proxPoint_eq_sub_smul_gradient {f : H → ℝ} {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hf : StrongConvexOn Set.univ μ f) (hd : Differentiable ℝ f) (z : H) :
    proxPoint f η z = z - η • gradient f (proxPoint f η z) := by
  have heq := proxPoint_eq_minimizerOfStrongConvex hμ hη hf hd z
  have hgrad0 : gradient (fun w ↦ f w + (1 / (2 * η)) * ‖w - z‖ ^ 2) (proxPoint f η z) = 0 := by
    rw [heq]
    exact gradient_minimizerOfStrongConvex_eq_zero _ _ _
  rw [(hasGradientAt_proxObj hη.ne' hd z (proxPoint f η z)).gradient] at hgrad0
  have hsmul : (1 / η) • (proxPoint f η z - z) = -gradient f (proxPoint f η z) :=
    eq_neg_of_add_eq_zero_right hgrad0
  have hsub : proxPoint f η z - z = -(η • gradient f (proxPoint f η z)) := by
    calc proxPoint f η z - z = η • ((1 / η) • (proxPoint f η z - z)) := by
          rw [smul_smul, mul_one_div_cancel hη.ne', one_smul]
      _ = η • (-gradient f (proxPoint f η z)) := by rw [hsmul]
      _ = -(η • gradient f (proxPoint f η z)) := smul_neg η _
  calc proxPoint f η z = (proxPoint f η z - z) + z := (sub_add_cancel _ _).symm
    _ = -(η • gradient f (proxPoint f η z)) + z := by rw [hsub]
    _ = z - η • gradient f (proxPoint f η z) := by rw [add_comm, ← sub_eq_add_neg]

/-- Fixed-point / implicit-gradient characterization:
`y = proxPoint f η z` if and only if `y = z - η • gradient f y`. -/
theorem eq_proxPoint_iff {f : H → ℝ} {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hf : StrongConvexOn Set.univ μ f) (hd : Differentiable ℝ f) (y z : H) :
    y = proxPoint f η z ↔ y = z - η • gradient f y := by
  refine ⟨fun hy ↦ hy ▸ proxPoint_eq_sub_smul_gradient hμ hη hf hd z, fun hy ↦ ?_⟩
  rw [proxPoint_eq_minimizerOfStrongConvex hμ hη hf hd z]
  refine eq_minimizerOfStrongConvex_of_gradient_eq_zero _ _ _ ?_
  rw [(hasGradientAt_proxObj hη.ne' hd z y).gradient]
  have hyz : y - z = -(η • gradient f y) := by
    nth_rw 1 [hy]
    exact sub_sub_cancel_left z _
  rw [hyz, smul_neg, smul_smul, one_div_mul_cancel hη.ne', one_smul, add_neg_cancel]

/-- Global `(1 + η * μ)⁻¹`-Lipschitz contraction of `proxPoint f η` for `μ`-strongly convex `f`. -/
theorem norm_proxPoint_sub_le {f : H → ℝ} {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hf : StrongConvexOn Set.univ μ f) (hd : Differentiable ℝ f) (z₁ z₂ : H) :
    ‖proxPoint f η z₁ - proxPoint f η z₂‖ ≤ (1 / (1 + η * μ)) * ‖z₁ - z₂‖ := by
  set y₁ : H := proxPoint f η z₁
  set y₂ : H := proxPoint f η z₂
  have hy₁ : y₁ = z₁ - η • gradient f y₁ := proxPoint_eq_sub_smul_gradient hμ hη hf hd z₁
  have hy₂ : y₂ = z₂ - η • gradient f y₂ := proxPoint_eq_sub_smul_gradient hμ hη hf hd z₂
  have h1 := strongConvexOn_tangent_le hf hd y₁ y₂
  have h2 := strongConvexOn_tangent_le hf hd y₂ y₁
  rw [norm_sub_rev y₂ y₁] at h1
  have hmono : μ * ‖y₁ - y₂‖ ^ 2 ≤ ⟪gradient f y₁ - gradient f y₂, y₁ - y₂⟫_ℝ := by
    have hin : ⟪gradient f y₁ - gradient f y₂, y₁ - y₂⟫_ℝ =
        -⟪gradient f y₁, y₂ - y₁⟫_ℝ - ⟪gradient f y₂, y₁ - y₂⟫_ℝ := by
      rw [inner_sub_left, show y₂ - y₁ = -(y₁ - y₂) by abel, inner_neg_right]
      ring
    linarith
  have hzy₁ : z₁ - y₁ = η • gradient f y₁ := by
    nth_rw 1 [hy₁]
    exact sub_sub_cancel z₁ _
  have hzy₂ : z₂ - y₂ = η • gradient f y₂ := by
    nth_rw 1 [hy₂]
    exact sub_sub_cancel z₂ _
  have hdiff : z₁ - z₂ - (y₁ - y₂) = η • (gradient f y₁ - gradient f y₂) := by
    calc z₁ - z₂ - (y₁ - y₂) = (z₁ - y₁) - (z₂ - y₂) := by abel
      _ = η • gradient f y₁ - η • gradient f y₂ := by rw [hzy₁, hzy₂]
      _ = η • (gradient f y₁ - gradient f y₂) := (smul_sub η _ _).symm
  have hinner_eq : η * ⟪gradient f y₁ - gradient f y₂, y₁ - y₂⟫_ℝ =
      ⟪z₁ - z₂, y₁ - y₂⟫_ℝ - ‖y₁ - y₂‖ ^ 2 := by
    rw [← real_inner_smul_left, ← hdiff, inner_sub_left, real_inner_self_eq_norm_sq]
  have hcoerc : (1 + η * μ) * ‖y₁ - y₂‖ ^ 2 ≤ ‖z₁ - z₂‖ * ‖y₁ - y₂‖ := by
    have hηmono := mul_le_mul_of_nonneg_left hmono hη.le
    have hcs := real_inner_le_norm (z₁ - z₂) (y₁ - y₂)
    nlinarith
  have hdenom : 0 < 1 + η * μ := by positivity
  by_cases hy0 : ‖y₁ - y₂‖ = 0
  · rw [hy0]
    positivity
  · have hypos : 0 < ‖y₁ - y₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
    have hmul : (1 + η * μ) * ‖y₁ - y₂‖ ≤ ‖z₁ - z₂‖ :=
      le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hcoerc) hypos
    rw [one_div_mul_eq_div, le_div_iff₀' hdenom]
    exact hmul

/-- Continuity of the proximal point map `proxPoint f η` for `0 < μ` and `0 < η`. -/
theorem continuous_proxPoint {f : H → ℝ} {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hf : StrongConvexOn Set.univ μ f) (hd : Differentiable ℝ f) :
    Continuous (proxPoint f η) := by
  have hlip : LipschitzWith (Real.toNNReal (1 / (1 + η * μ))) (proxPoint f η) := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact norm_proxPoint_sub_le hμ hη hf hd z₁ z₂
  exact hlip.continuous

/-- Any global minimizer `xStar` of `f` is a fixed point of `proxPoint f η`. -/
theorem proxPoint_of_isMinOn {f : H → ℝ} {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hf : StrongConvexOn Set.univ μ f) (hd : Differentiable ℝ f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) :
    proxPoint f η xStar = xStar := by
  symm
  refine (eq_proxPoint_iff hμ hη hf hd xStar xStar).2 ?_
  rw [gradient_eq_zero_of_isMinOn hd hxStar, smul_zero, sub_zero]

/-- Coincidence between `proxPoint f η z` and the canonical extended-real Hilbert proximal operator
`TauCeti.proximalMap` applied to `y ↦ (f y : EReal)` for `0 < μ` and `0 < η`. -/
theorem proxPoint_eq_tauCeti_proximalMap {f : H → ℝ} {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hf : StrongConvexOn Set.univ μ f) (hd : Differentiable ℝ f) (z : H) :
    proxPoint f η z = TauCeti.proximalMap (fun y ↦ (f y : EReal)) ⟨η, hη.le⟩ z := by
  let φ : H → EReal := fun y ↦ (f y : EReal)
  let τ : ℝ≥0 := ⟨η, hη.le⟩
  have hφ : TauCeti.IsProper φ := TauCeti.isProper_coe f
  have hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
    have heq : {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)} =
        {p : H × ℝ | p.1 ∈ Set.univ ∧ f p.1 ≤ p.2} := by
      ext p
      simp [φ]
    rw [heq]
    exact (hf.convexOn fun _ ↦ by positivity).convex_epigraph
  have hlsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp hd.continuous).lowerSemicontinuous
  have hτ : 0 < τ := hη
  set p := TauCeti.proximalMap φ τ z
  have hmin : IsMinOn (fun w ↦ f w + (1 / (2 * η)) * ‖w - z‖ ^ 2) Set.univ p := by
    intro y _
    have hineq := TauCeti.apply_proximalMap_add_add_le_apply_add hφ hconv hlsc hτ z y
    have hτ_eq : (τ : ℝ) = η := rfl
    have hnn : (0 : EReal) ≤ ((‖y - p‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (div_nonneg (sq_nonneg _) (by positivity))
    have hdrop : φ p + ((‖z - p‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤
        φ y + ((‖z - y‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
      calc φ p + ((‖z - p‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)
          = φ p + ((‖z - p‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) + 0 := (add_zero _).symm
        _ ≤ φ p + ((‖z - p‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) +
              ((‖y - p‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := add_le_add_right hnn _
        _ ≤ φ y + ((‖z - y‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := hineq
    simp only [φ, ← EReal.coe_add, EReal.coe_le_coe_iff] at hdrop
    rw [hτ_eq, norm_sub_rev z p, norm_sub_rev z y] at hdrop
    simpa [div_eq_inv_mul] using hdrop
  rw [proxPoint_eq_minimizerOfStrongConvex hμ hη hf hd z]
  exact (eq_minimizerOfStrongConvex_of_isMinOn _ _ _ hmin).symm

/-- Variational momentum characterization of the deterministic PPAM step:
`y = proxPoint f η (xCurr + β • (xCurr - xPrev))` is the unique global minimizer of
`w ↦ f w + (1 / (2 * η)) * ‖w - xCurr‖² - (β / η) * ⟪xCurr - xPrev, w⟫`. -/
theorem sppamDetStep_isMinOn_variational {f : H → ℝ} {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hf : StrongConvexOn Set.univ μ f) (hd : Differentiable ℝ f) (β : ℝ) (xCurr xPrev : H) :
    let y := proxPoint f η (xCurr + β • (xCurr - xPrev))
    IsMinOn (fun w ↦ f w + (1 / (2 * η)) * ‖w - xCurr‖ ^ 2 -
      (β / η) * ⟪xCurr - xPrev, w⟫_ℝ) Set.univ y := by
  intro y w _
  set d := xCurr - xPrev
  set z := xCurr + β • d
  have hy_min : IsMinOn (fun u ↦ f u + (1 / (2 * η)) * ‖u - z‖ ^ 2) Set.univ y := by
    rw [show y = minimizerOfStrongConvex (fun u ↦ f u + (1 / (2 * η)) * ‖u - z‖ ^ 2)
        (by positivity) (strongConvexOn_proxObj hf z)
        (differentiable_proxObj hη.ne' hd z) from
      proxPoint_eq_minimizerOfStrongConvex hμ hη hf hd z]
    exact isMinOn_minimizerOfStrongConvex _ _ _
  have hle : f y + (1 / (2 * η)) * ‖y - z‖ ^ 2 ≤ f w + (1 / (2 * η)) * ‖w - z‖ ^ 2 :=
    hy_min (mem_univ w)
  have hid : ∀ u : H,
      (1 / (2 * η)) * ‖u - z‖ ^ 2 =
        (1 / (2 * η)) * ‖u - xCurr‖ ^ 2 - (β / η) * ⟪d, u⟫_ℝ +
          ((β / η) * ⟪d, xCurr⟫_ℝ + (β ^ 2 / (2 * η)) * ‖d‖ ^ 2) := by
    intro u
    rw [show u - z = (u - xCurr) - β • d by dsimp only [z]; module, norm_sub_sq_real,
      real_inner_smul_right, inner_sub_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm u d, real_inner_comm xCurr d]
    have hηne : η ≠ 0 := hη.ne'
    field_simp
    ring
  rw [hid y, hid w] at hle
  change f y + (1 / (2 * η)) * ‖y - xCurr‖ ^ 2 - (β / η) * ⟪d, y⟫_ℝ ≤
    f w + (1 / (2 * η)) * ‖w - xCurr‖ ^ 2 - (β / η) * ⟪d, w⟫_ℝ
  linarith

omit [CompleteSpace H] in
private lemma young_norm_sub_sq_le (a b : H) {ζ : ℝ} (hζ : 0 < ζ) :
    ‖a - b‖ ^ 2 ≤ (1 + ζ) * ‖a‖ ^ 2 + (1 + 1 / ζ) * ‖b‖ ^ 2 := by
  have hnonneg : 0 ≤ ‖Real.sqrt ζ • a + (1 / Real.sqrt ζ) • b‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg ζ), Real.norm_of_nonneg (by positivity), mul_pow,
    mul_pow, Real.sq_sqrt hζ.le, _root_.one_div_pow, Real.sq_sqrt hζ.le] at hnonneg
  have hsqrt : Real.sqrt ζ * (1 / Real.sqrt ζ) = 1 :=
    mul_one_div_cancel (Real.sqrt_pos.2 hζ).ne'
  rw [← mul_assoc (Real.sqrt ζ), hsqrt, one_mul] at hnonneg
  rw [norm_sub_sq_real]
  linarith

/-- **Deterministic one-step PPAM contraction bound:** for `0 < μ`, `0 < η`, `β ∈ [0, 1)`,
and a global minimizer `xStar` of a differentiable `μ`-strongly convex function `f`,
`xPlus = proxPoint f η (x + β • (x - xPrev))` satisfies
`‖xPlus - xStar‖² ≤ (4 / (1 + η * μ)²) ‖x - xStar‖² +`
`(4 * β² / ((1 + η * μ)² * (4 - (1 + β)²))) ‖xPrev - xStar‖²`. -/
theorem norm_ppamDetStep_sub_sq_le {f : H → ℝ} {μ η β : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hf : StrongConvexOn Set.univ μ f) (hd : Differentiable ℝ f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) (x xPrev : H) :
    let xPlus := proxPoint f η (x + β • (x - xPrev))
    ‖xPlus - xStar‖ ^ 2 ≤
      (4 / (1 + η * μ) ^ 2) * ‖x - xStar‖ ^ 2 +
        (4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))) * ‖xPrev - xStar‖ ^ 2 := by
  intro xPlus
  have hxStar_prox : proxPoint f η xStar = xStar :=
    proxPoint_of_isMinOn hμ hη hf hd hxStar
  set z : H := x + β • (x - xPrev)
  have hprox_norm : ‖xPlus - xStar‖ ≤ (1 / (1 + η * μ)) * ‖z - xStar‖ := by
    have h := norm_proxPoint_sub_le hμ hη hf hd z xStar
    rwa [hxStar_prox] at h
  have hprox_sq : ‖xPlus - xStar‖ ^ 2 ≤ (1 / (1 + η * μ) ^ 2) * ‖z - xStar‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hprox_norm 2
    simpa [mul_pow, _root_.one_div_pow] using hsq
  have hdenom_pos : 0 < 1 + η * μ := by positivity
  rcases hβ.1.eq_or_lt with rfl | hβpos
  · have hz_eq : z = x := by simp [z]
    rw [hz_eq] at hprox_sq
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div]
    have h14 : (1 / (1 + η * μ) ^ 2) * ‖x - xStar‖ ^ 2 ≤
        (4 / (1 + η * μ) ^ 2) * ‖x - xStar‖ ^ 2 + 0 * ‖xPrev - xStar‖ ^ 2 := by
      rw [zero_mul, add_zero]
      gcongr
      norm_num
    exact hprox_sq.trans h14
  · have hz_decomp : z - xStar = (1 + β) • (x - xStar) - β • (xPrev - xStar) := by
      dsimp only [z]
      module
    have h1β_lt : 1 + β < 2 := by linarith [hβ.2]
    have h1β_gt : 1 < 1 + β := by linarith
    have h4β_pos : 0 < 4 - (1 + β) ^ 2 := by nlinarith
    set ζ : ℝ := 4 / (1 + β) ^ 2 - 1
    have hζ_pos : 0 < ζ := by
      rw [sub_pos, one_lt_div (by positivity)]
      nlinarith
    have hyoung := young_norm_sub_sq_le ((1 + β) • (x - xStar)) (β • (xPrev - xStar)) hζ_pos
    rw [← hz_decomp, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg hβpos.le, mul_pow, mul_pow] at hyoung
    have hcoeff1 : (1 + ζ) * ((1 + β) ^ 2 * ‖x - xStar‖ ^ 2) = 4 * ‖x - xStar‖ ^ 2 := by
      dsimp only [ζ]
      field_simp
      ring
    have hcoeff2 : (1 + 1 / ζ) * (β ^ 2 * ‖xPrev - xStar‖ ^ 2) =
        (4 * β ^ 2 / (4 - (1 + β) ^ 2)) * ‖xPrev - xStar‖ ^ 2 := by
      have hζne : ζ ≠ 0 := hζ_pos.ne'
      have h4ne : 4 - (1 + β) ^ 2 ≠ 0 := h4β_pos.ne'
      have h1βne : 1 + β ≠ 0 := by linarith
      dsimp only [ζ] at hζne ⊢
      field_simp
      ring
    rw [hcoeff1, hcoeff2] at hyoung
    have hmul := mul_le_mul_of_nonneg_left hyoung (by positivity : 0 ≤ 1 / (1 + η * μ) ^ 2)
    have hfinal : 1 / (1 + η * μ) ^ 2 *
          (4 * ‖x - xStar‖ ^ 2 + 4 * β ^ 2 / (4 - (1 + β) ^ 2) * ‖xPrev - xStar‖ ^ 2) =
        (4 / (1 + η * μ) ^ 2) * ‖x - xStar‖ ^ 2 +
          (4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))) * ‖xPrev - xStar‖ ^ 2 := by
      have h4ne : 4 - (1 + β) ^ 2 ≠ 0 := h4β_pos.ne'
      have h1ηne : (1 + η * μ) ^ 2 ≠ 0 := by positivity
      field_simp
    exact hprox_sq.trans (hmul.trans_eq hfinal)

end ProximalOperator

/-! ### Contraction matrix, eigenvalues, and spectral radius -/

section ContractionMatrix

/-- Two-by-two contraction matrix governing the coupled SPPAM error recursion. -/
def sppamMatrix (η μ β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 4 / (1 + η * μ) ^ 2
    | 0, 1 => 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))
    | 1, 0 => 1
    | 1, 1 => 0

/-- Defining formula for `sppamMatrix`. -/
theorem sppamMatrix_def (η μ β : ℝ) :
    sppamMatrix η μ β = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 4 / (1 + η * μ) ^ 2
      | 0, 1 => 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))
      | 1, 0 => 1
      | 1, 1 => 0 := rfl

@[simp, grind =]
theorem sppamMatrix_zero_zero (η μ β : ℝ) :
    sppamMatrix η μ β 0 0 = 4 / (1 + η * μ) ^ 2 := rfl

@[simp, grind =]
theorem sppamMatrix_zero_one (η μ β : ℝ) :
    sppamMatrix η μ β 0 1 = 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2)) := rfl

@[simp, grind =]
theorem sppamMatrix_one_zero (η μ β : ℝ) :
    sppamMatrix η μ β 1 0 = 1 := rfl

@[simp, grind =]
theorem sppamMatrix_one_one (η μ β : ℝ) :
    sppamMatrix η μ β 1 1 = 0 := rfl

/-- Discriminant square-root parameter `τ` appearing in the eigenvalues of `sppamMatrix`. -/
def sppamTau (η μ β : ℝ) : ℝ :=
  Real.sqrt (4 / (1 + η * μ) ^ 4 + 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2)))

/-- Defining formula for `sppamTau`. -/
theorem sppamTau_def (η μ β : ℝ) :
    sppamTau η μ β =
      Real.sqrt (4 / (1 + η * μ) ^ 4 + 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))) := rfl

/-- Dominant eigenvalue `σ₁` of `sppamMatrix`. -/
def sppamMaxEigenvalue (η μ β : ℝ) : ℝ :=
  2 / (1 + η * μ) ^ 2 + sppamTau η μ β

/-- Defining formula for `sppamMaxEigenvalue`. -/
theorem sppamMaxEigenvalue_def (η μ β : ℝ) :
    sppamMaxEigenvalue η μ β = 2 / (1 + η * μ) ^ 2 + sppamTau η μ β := rfl

/-- Secondary eigenvalue `σ₂` of `sppamMatrix`. -/
def sppamMinEigenvalue (η μ β : ℝ) : ℝ :=
  2 / (1 + η * μ) ^ 2 - sppamTau η μ β

/-- Defining formula for `sppamMinEigenvalue`. -/
theorem sppamMinEigenvalue_def (η μ β : ℝ) :
    sppamMinEigenvalue η μ β = 2 / (1 + η * μ) ^ 2 - sppamTau η μ β := rfl

/-- Row sum `θ` of the first row of `sppamMatrix`. -/
def sppamTheta (η μ β : ℝ) : ℝ :=
  4 / (1 + η * μ) ^ 2 + 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))

/-- Defining formula for `sppamTheta`. -/
theorem sppamTheta_def (η μ β : ℝ) :
    sppamTheta η μ β =
      4 / (1 + η * μ) ^ 2 + 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2)) := rfl

private lemma eval_charpoly_fin_two {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (r : R) :
    M.charpoly.eval r = (r - M 0 0) * (r - M 1 1) - M 0 1 * M 1 0 := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  rw [Matrix.diagonal_apply_ne (fun _ : Fin 2 ↦ r) (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne (fun _ : Fin 2 ↦ r) (by decide : (1 : Fin 2) ≠ 0)]
  ring

private lemma sppamTau_sq {η μ β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    sppamTau η μ β ^ 2 =
      (2 / (1 + η * μ) ^ 2) ^ 2 + 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2)) := by
  have h4β : 0 < 4 - (1 + β) ^ 2 := by nlinarith [hβ.1, hβ.2]
  have hrad : 0 ≤ 4 / (1 + η * μ) ^ 4 + 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2)) := by
    positivity
  have hpow : (2 / (1 + η * μ) ^ 2) ^ 2 = 4 / (1 + η * μ) ^ 4 := by
    rw [div_pow, ← pow_mul]
    norm_num
  rw [sppamTau_def, Real.sq_sqrt hrad, hpow]

/-- `sppamMaxEigenvalue η μ β` is a root of the characteristic polynomial of `sppamMatrix η μ β`. -/
theorem sppamMaxEigenvalue_isRoot_charpoly {η μ β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    Polynomial.IsRoot (sppamMatrix η μ β).charpoly (sppamMaxEigenvalue η μ β) := by
  rw [Polynomial.IsRoot, eval_charpoly_fin_two]
  simp only [sppamMatrix_zero_zero, sppamMatrix_one_one, sppamMatrix_zero_one, sppamMatrix_one_zero,
    sub_zero, mul_one, sppamMaxEigenvalue_def]
  have htau2 := sppamTau_sq (η := η) (μ := μ) hβ
  set m : ℝ := 2 / (1 + η * μ) ^ 2
  set b : ℝ := 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))
  set τ : ℝ := sppamTau η μ β
  have h4m : 4 / (1 + η * μ) ^ 2 = 2 * m := by dsimp only [m]; ring
  rw [h4m]
  nlinarith

/-- `sppamMinEigenvalue η μ β` is a root of the characteristic polynomial of `sppamMatrix η μ β`. -/
theorem sppamMinEigenvalue_isRoot_charpoly {η μ β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    Polynomial.IsRoot (sppamMatrix η μ β).charpoly (sppamMinEigenvalue η μ β) := by
  rw [Polynomial.IsRoot, eval_charpoly_fin_two]
  simp only [sppamMatrix_zero_zero, sppamMatrix_one_one, sppamMatrix_zero_one, sppamMatrix_one_zero,
    sub_zero, mul_one, sppamMinEigenvalue_def]
  have htau2 := sppamTau_sq (η := η) (μ := μ) hβ
  set m : ℝ := 2 / (1 + η * μ) ^ 2
  set b : ℝ := 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))
  set τ : ℝ := sppamTau η μ β
  have h4m : 4 / (1 + η * μ) ^ 2 = 2 * m := by dsimp only [m]; ring
  rw [h4m]
  nlinarith

/-- Ordering of the two eigenvalues of `sppamMatrix`:
`sppamMinEigenvalue η μ β ≤ sppamMaxEigenvalue η μ β`. -/
theorem sppamMinEigenvalue_le_maxEigenvalue (η μ β : ℝ) :
    sppamMinEigenvalue η μ β ≤ sppamMaxEigenvalue η μ β := by
  rw [sppamMinEigenvalue_def, sppamMaxEigenvalue_def]
  have hnonneg : 0 ≤ sppamTau η μ β := Real.sqrt_nonneg _
  linarith

private lemma two_div_sq_le_sppamTau {η μ β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    2 / (1 + η * μ) ^ 2 ≤ sppamTau η μ β := by
  have h4β : 0 < 4 - (1 + β) ^ 2 := by nlinarith [hβ.1, hβ.2]
  have hsq : (2 / (1 + η * μ) ^ 2) ^ 2 ≤
      4 / (1 + η * μ) ^ 4 + 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2)) := by
    have hpow : (2 / (1 + η * μ) ^ 2) ^ 2 = 4 / (1 + η * μ) ^ 4 := by
      rw [div_pow, ← pow_mul]
      norm_num
    rw [hpow, le_add_iff_nonneg_right]
    positivity
  exact Real.le_sqrt_of_sq_le hsq

private lemma sppamTau_pos {η μ β : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    0 < sppamTau η μ β := by
  have hm_pos : 0 < 2 / (1 + η * μ) ^ 2 := by positivity
  exact hm_pos.trans_le (two_div_sq_le_sppamTau hβ)

/-- Strict dominance of the top eigenvalue:
`|sppamMinEigenvalue η μ β| < sppamMaxEigenvalue η μ β` for `0 < μ`, `0 < η`, `β ∈ [0, 1)`. -/
theorem abs_sppamMinEigenvalue_lt_maxEigenvalue {η μ β : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    |sppamMinEigenvalue η μ β| < sppamMaxEigenvalue η μ β := by
  have hm_pos : 0 < 2 / (1 + η * μ) ^ 2 := by positivity
  have hm_le : 2 / (1 + η * μ) ^ 2 ≤ sppamTau η μ β := two_div_sq_le_sppamTau hβ
  rw [sppamMinEigenvalue_def, sppamMaxEigenvalue_def, abs_of_nonpos (by linarith)]
  linarith

/-- **Spectral radius of the SPPAM contraction matrix:** for `0 < μ`, `0 < η`, and `β ∈ [0, 1)`,
the complex spectral radius of `(sppamMatrix η μ β).map Complex.ofReal` equals
`ENNReal.ofReal (sppamMaxEigenvalue η μ β)`. -/
theorem sppamMatrix_spectralRadius_eq {η μ β : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    spectralRadius ℂ ((sppamMatrix η μ β).map Complex.ofReal) =
      ENNReal.ofReal (sppamMaxEigenvalue η μ β) := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := (sppamMatrix η μ β).map Complex.ofReal
  set σ₁ : ℝ := sppamMaxEigenvalue η μ β
  set σ₂ : ℝ := sppamMinEigenvalue η μ β
  have hspec : ∀ z : ℂ, z ∈ spectrum ℂ M ↔ z = (σ₁ : ℂ) ∨ z = (σ₂ : ℂ) := by
    intro z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, eval_charpoly_fin_two]
    simp only [M, Matrix.map_apply, sppamMatrix_zero_zero, sppamMatrix_one_one,
      sppamMatrix_zero_one, sppamMatrix_one_zero, Complex.ofReal_zero, Complex.ofReal_one,
      sub_zero, mul_one]
    have htau2 := sppamTau_sq (η := η) (μ := μ) hβ
    set m : ℝ := 2 / (1 + η * μ) ^ 2
    set b : ℝ := 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))
    set τ : ℝ := sppamTau η μ β
    have h4m : ((4 / (1 + η * μ) ^ 2 : ℝ) : ℂ) = 2 * (m : ℂ) := by
      exact_mod_cast (show 4 / (1 + η * μ) ^ 2 = 2 * m by dsimp only [m]; ring)
    have hb_eq : ((b : ℝ) : ℂ) = (τ : ℂ) ^ 2 - (m : ℂ) ^ 2 := by
      exact_mod_cast (show b = τ ^ 2 - m ^ 2 by linarith)
    have hσ₁_eq : (σ₁ : ℂ) = (m : ℂ) + (τ : ℂ) := by
      exact_mod_cast (show σ₁ = m + τ by rfl)
    have hσ₂_eq : (σ₂ : ℂ) = (m : ℂ) - (τ : ℂ) := by
      exact_mod_cast (show σ₂ = m - τ by rfl)
    change (z - ((4 / (1 + η * μ) ^ 2 : ℝ) : ℂ)) * z - ((b : ℝ) : ℂ) = 0 ↔
      z = (σ₁ : ℂ) ∨ z = (σ₂ : ℂ)
    rw [h4m, hb_eq, hσ₁_eq, hσ₂_eq]
    have hfac : (z - 2 * (m : ℂ)) * z - ((τ : ℂ) ^ 2 - (m : ℂ) ^ 2) =
        (z - ((m : ℂ) + (τ : ℂ))) * (z - ((m : ℂ) - (τ : ℂ))) := by ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hσ₁_nonneg : 0 ≤ σ₁ := by
    have hτ := sppamTau_pos hμ hη hβ
    have hm : 0 < 2 / (1 + η * μ) ^ 2 := by positivity
    exact (add_pos hm hτ).le
  have habs_le : |σ₂| ≤ σ₁ := (abs_sppamMinEigenvalue_lt_maxEigenvalue hμ hη hβ).le
  have hcoe_nn : ∀ x : ℝ, ((‖(x : ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal |x| := by
    intro x
    rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg x)]
    congr 1
    ext
    simp
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun z hz ↦ ?_
    rcases (hspec z).1 hz with rfl | rfl
    · rw [hcoe_nn σ₁, abs_of_nonneg hσ₁_nonneg]
    · rw [hcoe_nn σ₂]
      exact ENNReal.ofReal_le_ofReal habs_le
  · refine le_iSup₂_of_le (σ₁ : ℂ) ((hspec (σ₁ : ℂ)).2 (Or.inl rfl)) ?_
    rw [hcoe_nn σ₁, abs_of_nonneg hσ₁_nonneg]

end ContractionMatrix

/-! ### Repaired acceleration condition and main-text counterexample -/

section AccelerationCondition

/-- **Necessary and sufficient acceleration condition:** for `0 < μ`, `0 < η`, and `β ∈ [0, 1)`,
the SPPAM contraction rate `sppamMaxEigenvalue η μ β` is strictly smaller than the SPPA rate
`(1 + 2 * η * μ)⁻¹` if and only if
`4 * β² / (4 - (1 + β)²) < (η² * μ² - 6 * η * μ - 3) / (1 + 2 * η * μ)²`. -/
theorem sppamMaxEigenvalue_lt_sppaRate_iff {η μ β : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    sppamMaxEigenvalue η μ β < 1 / (1 + 2 * η * μ) ↔
      4 * β ^ 2 / (4 - (1 + β) ^ 2) <
        (η ^ 2 * μ ^ 2 - 6 * η * μ - 3) / (1 + 2 * η * μ) ^ 2 := by
  set x : ℝ := η * μ
  have hx : 0 < x := mul_pos hη hμ
  have h1x : 0 < 1 + x := by linarith
  have h12x : 0 < 1 + 2 * x := by linarith
  have h4β : 0 < 4 - (1 + β) ^ 2 := by nlinarith [hβ.1, hβ.2]
  set B : ℝ := 4 * β ^ 2 / (4 - (1 + β) ^ 2)
  have hB : 0 ≤ B := by positivity
  rw [sppamMaxEigenvalue_def, sppamTau_def]
  have hB_eq : 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2)) = B / (1 + x) ^ 2 := by
    dsimp only [B, x]
    rw [div_div, mul_comm ((1 + η * μ) ^ 2)]
  have hnum_eq : η ^ 2 * μ ^ 2 - 6 * η * μ - 3 = x ^ 2 - 6 * x - 3 := by
    dsimp only [x]
    ring
  have h2x_eq : 2 * η * μ = 2 * x := by
    dsimp only [x]
    ring
  rw [hB_eq, hnum_eq, h2x_eq, ← lt_sub_iff_add_lt']
  have hrhs_eq : 1 / (1 + 2 * x) - 2 / (1 + x) ^ 2 =
      (x ^ 2 - 2 * x - 1) / ((1 + 2 * x) * (1 + x) ^ 2) := by
    field_simp
    ring
  by_cases hsign : x ^ 2 - 2 * x - 1 ≤ 0
  · have hrhs_nonpos : 1 / (1 + 2 * x) - 2 / (1 + x) ^ 2 ≤ 0 := by
      rw [hrhs_eq]
      exact div_nonpos_of_nonpos_of_nonneg hsign (by positivity)
    have hsqrt_pos : 0 < Real.sqrt (4 / (1 + x) ^ 4 + B / (1 + x) ^ 2) :=
      Real.sqrt_pos.2 (by positivity)
    have hneg_rhs : (x ^ 2 - 6 * x - 3) / (1 + 2 * x) ^ 2 < 0 := by
      refine div_neg_of_neg_of_pos ?_ (by positivity)
      linarith
    have hnot1 : ¬ (Real.sqrt (4 / (1 + x) ^ 4 + B / (1 + x) ^ 2) <
        1 / (1 + 2 * x) - 2 / (1 + x) ^ 2) := not_lt.2 (hrhs_nonpos.trans hsqrt_pos.le)
    have hnot2 : ¬ (B < (x ^ 2 - 6 * x - 3) / (1 + 2 * x) ^ 2) :=
      not_lt.2 (hneg_rhs.le.trans hB)
    exact iff_of_false hnot1 hnot2
  · push Not at hsign
    have hrhs_pos : 0 < 1 / (1 + 2 * x) - 2 / (1 + x) ^ 2 := by
      rw [hrhs_eq]
      exact div_pos hsign (by positivity)
    rw [Real.sqrt_lt' hrhs_pos]
    have hsq_id : (1 / (1 + 2 * x) - 2 / (1 + x) ^ 2) ^ 2 - 4 / (1 + x) ^ 4 =
        ((x ^ 2 - 6 * x - 3) / (1 + 2 * x) ^ 2) / (1 + x) ^ 2 := by
      field_simp
      ring
    constructor
    · intro h
      have h1 : B / (1 + x) ^ 2 < ((x ^ 2 - 6 * x - 3) / (1 + 2 * x) ^ 2) / (1 + x) ^ 2 := by
        linarith
      exact (div_lt_div_iff_of_pos_right (by positivity : 0 < (1 + x) ^ 2)).1 h1
    · intro h
      have h1 : B / (1 + x) ^ 2 < ((x ^ 2 - 6 * x - 3) / (1 + 2 * x) ^ 2) / (1 + x) ^ 2 :=
        (div_lt_div_iff_of_pos_right (by positivity : 0 < (1 + x) ^ 2)).2 h
      linarith

/-- **Counterexample to the unrepaired main-text acceleration condition:** at `μ = 1`, `η = 7`,
`β = 1 / 8`, the main-text inequality with `(1 + η * μ)²` in the denominator and `τ < 1 / 2`
both hold, yet `(1 + 2 * η * μ)⁻¹ < sppamMaxEigenvalue η μ β`. -/
theorem cor_acc_condition_unrepaired_counterexample :
    (4 * (1 / 8 : ℝ) ^ 2 / (4 - (1 + 1 / 8 : ℝ) ^ 2) <
        ((7 : ℝ) ^ 2 * 1 ^ 2 - 6 * 7 * 1 - 3) / (1 + 7 * 1 : ℝ) ^ 2 ∧
      sppamTau 7 1 (1 / 8) < 1 / 2) ∧
      1 / (1 + 2 * 7 * 1 : ℝ) < sppamMaxEigenvalue 7 1 (1 / 8) := by
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · rw [sppamTau_def, Real.sqrt_lt' (by norm_num)]
    norm_num
  · have hiff := sppamMaxEigenvalue_lt_sppaRate_iff
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 7)
      (by norm_num : (1 / 8 : ℝ) ∈ Set.Ico 0 1)
    have hnot : ¬ (4 * (1 / 8 : ℝ) ^ 2 / (4 - (1 + 1 / 8 : ℝ) ^ 2) <
        ((7 : ℝ) ^ 2 * 1 ^ 2 - 6 * 7 * 1 - 3) / (1 + 2 * 7 * 1 : ℝ) ^ 2) := by
      norm_num
    have hle : 1 / (1 + 2 * 7 * 1 : ℝ) ≤ sppamMaxEigenvalue 7 1 (1 / 8) :=
      not_lt.1 (mt hiff.1 hnot)
    have hne : sppamMaxEigenvalue 7 1 (1 / 8) ≠ 1 / (1 + 2 * 7 * 1 : ℝ) := by
      intro heq
      rw [sppamMaxEigenvalue_def, sppamTau_def] at heq
      have hsq : Real.sqrt (4 / (1 + 7 * 1 : ℝ) ^ 4 +
          4 * (1 / 8 : ℝ) ^ 2 / ((1 + 7 * 1 : ℝ) ^ 2 * (4 - (1 + 1 / 8 : ℝ) ^ 2))) ^ 2 =
          (1 / (1 + 2 * 7 * 1 : ℝ) - 2 / (1 + 7 * 1 : ℝ) ^ 2) ^ 2 := by
        rw [eq_sub_of_add_eq' heq]
      rw [Real.sq_sqrt (by norm_num)] at hsq
      norm_num at hsq
    exact lt_of_le_of_ne hle (Ne.symm hne)

end AccelerationCondition

/-! ### Exponential initial-condition discount bounds and counterexample -/

section InitialConditionDiscount

/-- Exact algebraic identity for the initial-condition amplification coefficient:
`2 * σ₁^T / (σ₁ - σ₂) = τ⁻¹ * (2 / (1 + η * μ)² + τ)^T`. -/
theorem two_mul_maxEigenvalue_pow_div_eq {η μ β : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (T : ℕ) :
    2 * (sppamMaxEigenvalue η μ β) ^ T /
        (sppamMaxEigenvalue η μ β - sppamMinEigenvalue η μ β) =
      (sppamTau η μ β)⁻¹ * (2 / (1 + η * μ) ^ 2 + sppamTau η μ β) ^ T := by
  have hτ : sppamTau η μ β ≠ 0 := (sppamTau_pos hμ hη hβ).ne'
  have hdiff : sppamMaxEigenvalue η μ β - sppamMinEigenvalue η μ β = 2 * sppamTau η μ β := by
    rw [sppamMaxEigenvalue_def, sppamMinEigenvalue_def]
    ring
  rw [hdiff, eq_comm]
  refine eq_div_of_mul_eq (mul_ne_zero two_ne_zero hτ) ?_
  rw [sppamMaxEigenvalue_def]
  calc (sppamTau η μ β)⁻¹ * (2 / (1 + η * μ) ^ 2 + sppamTau η μ β) ^ T * (2 * sppamTau η μ β)
      = 2 * ((sppamTau η μ β)⁻¹ * sppamTau η μ β) *
          (2 / (1 + η * μ) ^ 2 + sppamTau η μ β) ^ T := by ring
    _ = 2 * (2 / (1 + η * μ) ^ 2 + sppamTau η μ β) ^ T := by
        rw [inv_mul_cancel₀ hτ, mul_one]

/-- **Repaired exponential initial-condition discount theorem:** for `0 < μ`, `0 < η`,
`β ∈ [0, 1)`, and `sppamTau η μ β < 1 / 2`, setting `C := 2 * sppamTau η μ β` gives
`C ∈ (0, 1)`, `sppamMaxEigenvalue η μ β ≤ C`, `sppamTheta η μ β < 1`, and for all `T ≥ 1`,
`2 * σ₁^T / (σ₁ - σ₂) ≤ 2 * C^(T - 1)` and `2 * σ₁^T / (σ₁ - σ₂) ≤ τ⁻¹ * C^T`. -/
theorem init_discount_bound_of_tau_lt_half {η μ β : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (htau : sppamTau η μ β < 1 / 2) :
    let C := 2 * sppamTau η μ β
    C ∈ Set.Ioo (0 : ℝ) 1 ∧
      sppamMaxEigenvalue η μ β ≤ C ∧
      sppamTheta η μ β < 1 ∧
      ∀ T : ℕ, 1 ≤ T →
        2 * (sppamMaxEigenvalue η μ β) ^ T /
            (sppamMaxEigenvalue η μ β - sppamMinEigenvalue η μ β) ≤
          2 * C ^ (T - 1) ∧
        2 * (sppamMaxEigenvalue η μ β) ^ T /
            (sppamMaxEigenvalue η μ β - sppamMinEigenvalue η μ β) ≤
          (sppamTau η μ β)⁻¹ * C ^ T := by
  intro C
  have hτ_pos : 0 < sppamTau η μ β := sppamTau_pos hμ hη hβ
  have hC_mem : C ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hm_le : 2 / (1 + η * μ) ^ 2 ≤ sppamTau η μ β := two_div_sq_le_sppamTau hβ
  have hσ₁_le : sppamMaxEigenvalue η μ β ≤ C := by
    rw [sppamMaxEigenvalue_def]
    linarith
  have hσ₁_nonneg : 0 ≤ sppamMaxEigenvalue η μ β := by
    rw [sppamMaxEigenvalue_def]
    positivity
  have hθ_lt : sppamTheta η μ β < 1 := by
    have hτ2 := sppamTau_sq (η := η) (μ := μ) hβ
    set m : ℝ := 2 / (1 + η * μ) ^ 2
    set b : ℝ := 4 * β ^ 2 / ((1 + η * μ) ^ 2 * (4 - (1 + β) ^ 2))
    set τ : ℝ := sppamTau η μ β
    have h1_sub_σ₁ : 0 < 1 - (m + τ) := by linarith [hC_mem.2]
    have h1_sub_σ₂ : 0 < 1 - (m - τ) := by linarith [hC_mem.2, hτ_pos]
    have hprod : 0 < (1 - (m + τ)) * (1 - (m - τ)) := mul_pos h1_sub_σ₁ h1_sub_σ₂
    have hid : (1 - (m + τ)) * (1 - (m - τ)) = 1 - sppamTheta η μ β := by
      rw [sppamTheta_def]
      have h4m : 4 / (1 + η * μ) ^ 2 = 2 * m := by dsimp only [m]; ring
      rw [h4m]
      nlinarith
    linarith
  refine ⟨hC_mem, hσ₁_le, hθ_lt, fun T hT ↦ ?_⟩
  have hid := two_mul_maxEigenvalue_pow_div_eq hμ hη hβ T
  rw [← sppamMaxEigenvalue_def] at hid
  have hpow_le : (sppamMaxEigenvalue η μ β) ^ T ≤ C ^ T :=
    pow_le_pow_left₀ hσ₁_nonneg hσ₁_le T
  have hupper : 2 * (sppamMaxEigenvalue η μ β) ^ T /
      (sppamMaxEigenvalue η μ β - sppamMinEigenvalue η μ β) ≤ (sppamTau η μ β)⁻¹ * C ^ T := by
    rw [hid]
    exact mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.2 hτ_pos.le)
  have hC_pow_eq : (sppamTau η μ β)⁻¹ * C ^ T = 2 * C ^ (T - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
    simp only [Nat.succ_sub_one, pow_succ]
    have hτne : sppamTau η μ β ≠ 0 := hτ_pos.ne'
    dsimp only [C]
    field_simp
  exact ⟨hupper.trans_eq hC_pow_eq, hupper⟩

/-- **Counterexample to the unrepaired exponential-discount equality:** for every `0 < μ`, `0 < η`,
and `β ∈ [0, 1)`, at `T = 1` the quantity `τ⁻¹ * (2 / (1 + η * μ)² + τ)^1` is strictly greater
than `1` and therefore cannot equal `C^1` for any `C ∈ (0, 1)`, even when `τ < 1 / 2` (as at
`μ = 1`, `η = 2`, `β = 0`). -/
theorem thm_init_discount_unrepaired_counterexample :
    (∀ {η μ β : ℝ}, 0 < μ → 0 < η → β ∈ Set.Ico (0 : ℝ) 1 →
      1 < (sppamTau η μ β)⁻¹ * (2 / (1 + η * μ) ^ 2 + sppamTau η μ β) ^ 1 ∧
      ¬ ∃ C ∈ Set.Ioo (0 : ℝ) 1,
        (sppamTau η μ β)⁻¹ * (2 / (1 + η * μ) ^ 2 + sppamTau η μ β) ^ 1 = C ^ 1) ∧
    (sppamTau 2 1 0 < 1 / 2 ∧
      ¬ ∃ C ∈ Set.Ioo (0 : ℝ) 1,
        (sppamTau 2 1 0)⁻¹ * (2 / (1 + 2 * 1) ^ 2 + sppamTau 2 1 0) ^ 1 = C ^ 1) := by
  have huniv : ∀ {η μ β : ℝ}, 0 < μ → 0 < η → β ∈ Set.Ico (0 : ℝ) 1 →
      1 < (sppamTau η μ β)⁻¹ * (2 / (1 + η * μ) ^ 2 + sppamTau η μ β) ^ 1 ∧
      ¬ ∃ C ∈ Set.Ioo (0 : ℝ) 1,
        (sppamTau η μ β)⁻¹ * (2 / (1 + η * μ) ^ 2 + sppamTau η μ β) ^ 1 = C ^ 1 := by
    intro η μ β hμ hη hβ
    have hτ : 0 < sppamTau η μ β := sppamTau_pos hμ hη hβ
    have hm : 0 < 2 / (1 + η * μ) ^ 2 := by positivity
    have hgt : 1 < (sppamTau η μ β)⁻¹ * (2 / (1 + η * μ) ^ 2 + sppamTau η μ β) ^ 1 := by
      rw [pow_one, mul_add, inv_mul_cancel₀ hτ.ne', lt_add_iff_pos_left]
      exact mul_pos (inv_pos.2 hτ) hm
    refine ⟨hgt, ?_⟩
    rintro ⟨C, hC, heq⟩
    rw [pow_one] at heq
    linarith [hC.2]
  refine ⟨fun hμ hη hβ ↦ huniv hμ hη hβ, ?_⟩
  refine ⟨?_, (huniv (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩).2⟩
  rw [sppamTau_def, Real.sqrt_lt' (by norm_num)]
  norm_num

end InitialConditionDiscount

/-! ### Quadratic benchmark witness -/

section BenchmarkWitness

/-- Explicit closed-form evaluation of `proxPoint` on the one-dimensional strongly convex
quadratic `x ↦ (μ / 2) * x ^ 2` (`0 < μ`, `0 < η`): `proxPoint f η z = (1 + η * μ)⁻¹ * z`. -/
theorem proxPoint_half_mul_sq_real {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η) (z : ℝ) :
    proxPoint (fun x : ℝ ↦ (μ / 2) * x ^ 2) η z = (1 / (1 + η * μ)) * z := by
  let f : ℝ → ℝ := fun x ↦ (μ / 2) * x ^ 2
  have hf : StrongConvexOn Set.univ μ f := by
    rw [strongConvexOn_iff_convex]
    simpa [f] using (convexOn_const (0 : ℝ) convex_univ)
  have hd : Differentiable ℝ f := fun x ↦ ((differentiable_id.pow 2) x).const_mul (μ / 2)
  symm
  refine (eq_proxPoint_iff hμ hη hf hd ((1 / (1 + η * μ)) * z) z).2 ?_
  have hgrad : gradient f ((1 / (1 + η * μ)) * z) = μ * ((1 / (1 + η * μ)) * z) := by
    have hg : HasGradientAt f (μ * ((1 / (1 + η * μ)) * z)) ((1 / (1 + η * μ)) * z) := by
      simpa [f, smul_eq_mul] using
        TauCeti.hasGradientAt_mul_norm_sq_add μ (0 : ℝ) ((1 / (1 + η * μ)) * z)
    exact hg.gradient
  rw [hgrad, smul_eq_mul]
  have hdenom : 1 + η * μ ≠ 0 := by positivity
  field_simp
  ring

end BenchmarkWitness

end Papers.arxiv_2111_06171

end
