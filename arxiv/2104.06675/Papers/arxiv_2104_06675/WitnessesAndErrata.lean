module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Besançon, Alejandro Carderera, and
   Sebastian Pokutta, "FrankWolfe.jl: A high-performance and flexible toolbox for Frank-Wolfe
   algorithms and Conditional Gradients", arXiv:2104.06675 (2021-04-14),
   https://arxiv.org/abs/2104.06675. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_06675.Applications
public import Papers.arxiv_2104_06675.RationalArithmetic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.NumberTheory.Real.Irrational

/-!
# Intended-Domain Non-Vacuity Witnesses and Source Discrepancy Counterexamples

Provides verification witnesses and formalization-note counterexamples for `arXiv:2104.06675v2`:

1. **Joint intended-domain non-vacuity witnesses**:
   - Concrete `N = 2`, `m = 3` polynomial regression instance over `Optimization.l1Ball (95 / 100)`
     jointly inhabiting `sub_le_and_card_support_le_polyRegIterates` and
     `exists_isMinOn_polyRegObj_l1Ball`.
   - Concrete `2 × 2` matrix completion instance over `nuclearNormBall 2 2 10` jointly inhabiting
     `sub_le_and_rank_le_matrixCompIterates` and `exists_isMinOn_matrixCompObj_nuclearNormBall`.
   - Concrete `2 × 2` Birkhoff polytope assignment LMO witness with non-identity optimal
     permutation.
   - Concrete `n = 100` exact rational Frank–Wolfe trajectory initialized at `uniformRatSimplex 100`
     (`fill(big(1)//100, 100)` from Section 4.3, lines 484–486) minimizing a convex smooth
     objective whose gradient has irrational coordinates (`Real.sqrt 2`), confirming that every
     iterate remains in `ratSimplex 100 1`.
2. **Compiling counterexamples on genuine carriers (see `README.md#formalization-notes`)**:
   - **Formalization Note 1 (Section 2, Algorithm 2.1, `main.tex` line 136)**: `γ_t > 0` without
     `γ_t ≤ 1` fails feasibility `x_1 ∈ C` for `f(x) = (x + 1) ^ 2` on `C = Icc 0 1 ⊆ ℝ` at
     `x_0 = 1`, `v_0 = 0`, `γ_0 = 2 > 0` (`x_1 = -1 ∉ Icc 0 1`).
   - **Formalization Note 2 (Section 2, dual gap display, `main.tex` line 167)**:
     `f(x) - f(x*) ≤ ⟪∇f(x_t), x_t - v_t⟫` fails when `x ≠ x_t` for `f(x) = x ^ 2` on
     `C = Icc 0 1 ⊆ ℝ` at `x_t = xStar = 0`, `v_t = 0`, `x = 1` (`f(1) - f(0) = 1 > 0 = dualGap`).
   - **Formalization Note 3 (Section 4.3, `rationalshortstep`, `main.tex` line 491)**: on
     `f(x) = x ^ 2 / 2` (convex and `1`-smooth with rational gradient `g(x) = x` and sharp `L = 1`),
     (a) on `C = Icc (3 / 4) 1 ⊆ ℝ` at `x_0 = 1`, `v_0 = 3 / 4`, the verbatim unclamped step is
         `γ_0 = rationalShortstepRaw 1 (g x_0) x_0 v_0 = 2`, giving `x_1 = 1 / 2 ∉ C`;
     (b) on `C = Icc 0 1 ⊆ ℝ` at `x_0 = 1 / 2`, `v_0 = 0`, the verbatim step is `γ_0 = 1 / 2`,
         which strictly fails to minimize the `L`-smoothness quadratic upper bound over `γ ∈ [0, 1]`
         (attained uniquely at `γ* = rationalShortstepSharp 1 (g x_0) x_0 v_0 = 1`).

## Main declarations

- `Papers.arxiv_2104_06675.polyReg_fin3_intended_witness`,
  `Papers.arxiv_2104_06675.matrixComp_fin2_intended_witness`,
  `Papers.arxiv_2104_06675.birkhoff_fin2_swap_witness`,
  `Papers.arxiv_2104_06675.ratAgnostic_dim100_irrational_grad_witness`.
- `Papers.arxiv_2104_06675.erratum1_unbounded_stepsize_leaves_feasible_set`,
  `Papers.arxiv_2104_06675.erratum2_dualGap_arbitrary_point_counterexample`,
  `Papers.arxiv_2104_06675.erratum3a_rationalShortstepRaw_leaves_feasible_set`,
  `Papers.arxiv_2104_06675.erratum3b_rationalShortstepRaw_not_min_smooth_quad`.

## Source correspondence

- Section 2 (`main.tex`, lines 130–143, 166–168):
  `erratum1_unbounded_stepsize_leaves_feasible_set`,
  `erratum2_dualGap_arbitrary_point_counterexample`.
- Sections 4.1–4.5 (`main.tex`, lines 363–525):
  `polyReg_fin3_intended_witness`, `matrixComp_fin2_intended_witness`,
  `birkhoff_fin2_swap_witness`, `ratAgnostic_dim100_irrational_grad_witness`,
  `erratum3a_rationalShortstepRaw_leaves_feasible_set`,
  `erratum3b_rationalShortstepRaw_not_min_smooth_quad`.
-/

public section

open Finset Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2104_06675

section IntendedDomainWitnesses

/-- Concrete intended-domain witness for Section 4.1 (`N = 2` samples, `m = 3` polynomial features
in `1` variable up to degree `2`) over `Optimization.l1Ball (95 / 100)`: verifies non-vacuous
inhabitation of the sparse Frank–Wolfe convergence theorem and global minimum attainment. -/
theorem polyReg_fin3_intended_witness :
    let pts : Fin 2 → (Fin 1 → ℝ) := ![fun _ ↦ 1, fun _ ↦ 2]
    let basis : Fin 3 → (Fin 1 → ℕ) := ![fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2]
    let A : Matrix (Fin 2) (Fin 3) ℝ := polyDesignMatrix pts basis
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 3]
    let r : ℝ := 95 / 100
    A ≠ 0 ∧
      (∃ cStar ∈ Optimization.l1Ball r, IsMinOn (polyRegObj A y) (Optimization.l1Ball r) cStar) ∧
      (∀ t, polyRegIterates A y r t ∈ Optimization.l1Ball r ∧
        (Finset.univ.filter fun i : Fin 3 ↦ polyRegIterates A y r t i ≠ 0).card ≤ t) := by
  intro pts basis A y r
  have hr : 0 ≤ r := by norm_num [r]
  have hA_ne : A ≠ 0 := by
    intro h0
    have h12 := congrFun (congrFun h0 1) 2
    simp [A, pts, basis, polyDesignMatrix_apply, monomialEval_apply] at h12
  obtain ⟨_, hmem, hsupp, _⟩ := sub_le_and_card_support_le_polyRegIterates A y hr
  exact ⟨hA_ne, exists_isMinOn_polyRegObj_l1Ball A y hr, fun t ↦ ⟨hmem t, hsupp t⟩⟩

/-- Concrete intended-domain witness for Section 4.2 (`2 × 2` partially observed target matrix over
`nuclearNormBall 2 2 10`): verifies non-vacuous inhabitation of the low-rank Frank–Wolfe
convergence theorem, rank-`1` extreme LMO atoms, and global minimum attainment. -/
theorem matrixComp_fin2_intended_witness :
    let I : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1), (1, 0)}
    let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 0]]
    let τ : ℝ := 10
    Y ≠ 0 ∧
      (∃ XStar ∈ nuclearNormBall 2 2 τ,
        IsMinOn (matrixCompObj I Y) (nuclearNormBall 2 2 τ) XStar) ∧
      (∀ t, matrixCompIterates I Y τ t ∈ nuclearNormBall 2 2 τ ∧
        (matrixCompIterates I Y τ t).rank ≤ t) ∧
      (nuclearNormLMO τ (matrixCompGrad I Y 0)).rank = 1 := by
  intro I Y τ
  have hτ : 0 < τ := by norm_num [τ]
  have hY_ne : Y ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [Y] at h00
  obtain ⟨_, hmem, hv, hrank, _⟩ := sub_le_and_rank_le_matrixCompIterates I Y hτ
  exact ⟨hY_ne, exists_isMinOn_matrixCompObj_nuclearNormBall I Y hτ.le,
    fun t ↦ ⟨hmem t, hrank t⟩, (hv 0).2⟩

/-- Concrete `2 × 2` Birkhoff polytope witness (Section 4.5): for off-diagonal zero cost matrix
`C = [[2, 0], [0, 3]]`, the swap permutation `Equiv.swap 0 1` uniquely solves the Birkhoff LMO with
support size `2`, strictly beating the identity permutation. -/
theorem birkhoff_fin2_swap_witness :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 3]]
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    IsLinearMin (doublyStochastic ℝ (Fin 2) : Set (Matrix (Fin 2) (Fin 2) ℝ))
        C (σ.permMatrix ℝ) ∧
      (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ σ.permMatrix ℝ p.1 p.2 ≠ 0).card = 2 ∧
      ⟪C, σ.permMatrix ℝ⟫_ℝ < ⟪C, (1 : Equiv.Perm (Fin 2)).permMatrix ℝ⟫_ℝ := by
  intro C σ
  have hC_nn (i j : Fin 2) : 0 ≤ C i j := by
    fin_cases i <;> fin_cases j <;> norm_num [C]
  have hmin : IsLinearMin (doublyStochastic ℝ (Fin 2) : Set (Matrix (Fin 2) (Fin 2) ℝ))
      C (σ.permMatrix ℝ) := by
    rw [isLinearMin_doublyStochastic_permMatrix_iff]
    intro τ
    have hσ_sum : ∑ i : Fin 2, C i (σ i) = 0 := by
      simp [Fin.sum_univ_two, C, σ]
    rw [hσ_sum]
    exact Finset.sum_nonneg fun i _ ↦ hC_nn i (τ i)
  have hlt : ⟪C, σ.permMatrix ℝ⟫_ℝ < ⟪C, (1 : Equiv.Perm (Fin 2)).permMatrix ℝ⟫_ℝ := by
    rw [frobenius_inner_permMatrix, frobenius_inner_permMatrix]
    simp only [Fin.sum_univ_two, C, σ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.Perm.one_apply]
    norm_num
  exact ⟨hmin, card_support_permMatrix σ, hlt⟩

/-- Concrete `n = 100` rational Frank–Wolfe witness matching Section 4.3 (`lines 483–487`,
`n = 100; x = fill(big(1)//100, n)`): minimizes `f(x) = ‖x‖ ^ 2 / 2 + ⟪w, x⟫_ℝ` where
`w_0 = Real.sqrt 2` is irrational, confirming that all iterates `q t` remain in `ratSimplex 100 1`
and satisfy the `O(1 / t)` primal convergence bound despite irrational gradients. -/
theorem ratAgnostic_dim100_irrational_grad_witness :
    let w : EuclideanSpace ℝ (Fin 100) := EuclideanSpace.single 0 (Real.sqrt 2)
    let f : EuclideanSpace ℝ (Fin 100) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2 + ⟪w, x⟫_ℝ
    let g : EuclideanSpace ℝ (Fin 100) → EuclideanSpace ℝ (Fin 100) := fun x ↦ x + w
    let q := ratAgnosticIterates g (ratSimplexLMO 1) (uniformRatSimplex 100)
    ¬ IsRationalVec (g (ratToEuclidean 100 (q 0))) ∧
      (∀ k, q k ∈ ratSimplex 100 1) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin 100)}, xStar ∈ scaledSimplex 100 1 →
        ∀ {t : ℕ}, 1 ≤ t →
          f (ratToEuclidean 100 (q t)) - f xStar ≤
            2 * (1 * Metric.diam (scaledSimplex 100 1) ^ 2) / ((t : ℝ) + 2) := by
  intro w f g q
  have h_irrat : ¬ IsRationalVec (g (ratToEuclidean 100 (q 0))) := by
    rintro ⟨p, hp⟩
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 100) ↦ z 0) hp
    simp only [ratToEuclidean_apply, g, q, ratAgnosticIterates_zero, uniformRatSimplex_apply,
      PiLp.add_apply, w, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte] at h0
    have hsqrt_rat : ((p 0 - 1 / 100 : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      linarith
    exact irrational_sqrt_two ⟨p 0 - 1 / 100, hsqrt_rat⟩
  have hf_conv : ConvexOn ℝ (scaledSimplex 100 ((1 : ℚ) : ℝ)) f := by
    refine ⟨convex_scaledSimplex 100 _, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have hlin : ⟪w, a • x + b • y⟫_ℝ = a * ⟪w, x⟫_ℝ + b * ⟪w, y⟫_ℝ := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg ha, abs_of_nonneg hb]
    have hsq : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      have hid : a * ‖x‖ ^ 2 + (1 - a) * ‖y‖ ^ 2 - (a * ‖x‖ + (1 - a) * ‖y‖) ^ 2 =
          a * (1 - a) * (‖x‖ - ‖y‖) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
    have hnorm_sq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
    linarith
  have hsmooth : TauCeti.HasLipschitzGrad 1 f g := by
    have hhalf := TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 100))
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd1 := hhalf.hasFDerivAt x
      have hd2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 100) ↦ ⟪w, z⟫_ℝ) (innerSL ℝ w) x :=
        (innerSL ℝ w).hasFDerivAt
      refine (hd1.add hd2).congr_fderiv ?_
      ext u
      simp [g]
    · simp [g]
  have hq0 : uniformRatSimplex 100 ∈ ratSimplex 100 1 := uniformRatSimplex_mem 100
  have hx0 : ratToEuclidean 100 (uniformRatSimplex 100) ∈ scaledSimplex 100 ((1 : ℚ) : ℝ) :=
    mem_ratToEuclidean_scaledSimplex_iff.2 hq0
  have hmem_all : ∀ k, q k ∈ ratSimplex 100 1 :=
    (sub_le_ratAgnostic_scaledSimplex (r := 1) zero_le_one hf_conv hsmooth hq0 hx0
      (t := 1) le_rfl).1
  refine ⟨h_irrat, hmem_all, fun {xStar} hxStar {_} ht ↦ ?_⟩
  have hxStar' : xStar ∈ scaledSimplex 100 ((1 : ℚ) : ℝ) := by simpa using hxStar
  simpa using (sub_le_ratAgnostic_scaledSimplex (r := 1) zero_le_one
    hf_conv hsmooth hq0 hxStar' ht).2

end IntendedDomainWitnesses

section SourceErrataCounterexamples

/-- **Counterexample to Algorithm 2.1 (`main.tex` line 136) without `γ_t ≤ 1`
(Formalization Note 1)**: on the compact convex set `C = Icc 0 1 ⊆ ℝ` with the smooth convex
objective `f(x) = (x + 1) ^ 2` (gradient `g(x) = 2 * (x + 1)`), starting at `x 0 = 1 ∈ C` with
positive stepsizes `γ t = 2 > 0` and unique extreme-point LMO atoms `v t`, Algorithm 2.1 produces
`x 1 = -1 ∉ C`. -/
theorem erratum1_unbounded_stepsize_leaves_feasible_set :
    let C : Set ℝ := Icc 0 1
    let f : ℝ → ℝ := fun x ↦ (x + 1) ^ 2
    let g : ℝ → ℝ := fun x ↦ 2 * (x + 1)
    let γ : ℕ → ℝ := fun _ ↦ 2
    IsCompact C ∧ Convex ℝ C ∧ ConvexOn ℝ C f ∧ TauCeti.HasLipschitzGrad 2 f g ∧
      (∀ t, 0 < γ t) ∧
      ∃ x v : ℕ → ℝ, x 0 ∈ C ∧ IsVanillaFWSeq C g γ x v ∧ x 1 ∉ C := by
  intro C f g γ
  have hcomp : IsCompact C := isCompact_Icc
  have hconv : Convex ℝ C := convex_Icc 0 1
  have hf_conv : ConvexOn ℝ C f := by
    refine ⟨hconv, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    have hid : a * (x + 1) ^ 2 + (1 - a) * (y + 1) ^ 2 - (a * x + (1 - a) * y + 1) ^ 2 =
        a * (1 - a) * (x - y) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  have hsmooth : TauCeti.HasLipschitzGrad 2 f g := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd := ((hasDerivAt_id x).add_const (1 : ℝ)).pow 2
      refine hd.hasFDerivAt.congr_fderiv ?_
      ext
      simp [g]
    · simp only [g, Real.norm_eq_abs]
      rw [show 2 * (x + 1) - 2 * (y + 1) = 2 * (x - y) by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨x, v, hx0, hseq, _⟩ := exists_isVanillaFWSeq_of_isCompact hcomp g γ
    (show (1 : ℝ) ∈ C by simp [C])
  have hv0 : v 0 = 0 := by
    have hmin := (hseq.2 0).1
    have hmem : v 0 ∈ Icc (0 : ℝ) 1 := hmin.mem
    have hle : ⟪g (x 0), v 0⟫_ℝ ≤ ⟪g (x 0), (0 : ℝ)⟫_ℝ := hmin.inner_le (by simp [C])
    simp only [hx0, g, RCLike.inner_apply, conj_trivial] at hle
    linarith [hmem.1]
  have hx1_not : x 1 ∉ C := by
    have hstep := (hseq.2 0).2
    rw [hx0, hv0] at hstep
    simp only [γ, smul_eq_mul] at hstep
    have hx1 : x 1 = -1 := by linarith
    rw [hx1]
    simp [C]
  exact ⟨hcomp, hconv, hf_conv, hsmooth, fun _ ↦ by norm_num [γ],
    x, v, by simp [hx0, C], hseq, hx1_not⟩

/-- **Counterexample to the literal dual gap display `f(x) - f(x*) ≤ ⟪∇f(x_t), x_t - v_t⟫`
(Section 2, `main.tex` line 167, Formalization Note 2)**: on `C = Icc 0 1 ⊆ ℝ` with `f(x) = x ^ 2`,
global minimizer `xStar = 0`, iterate `x_t = 0`, LMO atom `v_t = 0`, and feasible point
`x = 1 ∈ C`, `f x - f xStar = 1 > 0 = dualGap g x_t v_t`. -/
theorem erratum2_dualGap_arbitrary_point_counterexample :
    let C : Set ℝ := Icc 0 1
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    let g : ℝ → ℝ := fun x ↦ 2 * x
    let xStar : ℝ := 0
    let xt : ℝ := 0
    let vt : ℝ := 0
    let x : ℝ := 1
    IsCompact C ∧ Convex ℝ C ∧ ConvexOn ℝ C f ∧ TauCeti.HasLipschitzGrad 2 f g ∧
      IsMinOn f C xStar ∧ xt ∈ C ∧ x ∈ C ∧ IsLinearMin C (g xt) vt ∧
      ¬ (f x - f xStar ≤ dualGap g xt vt) := by
  intro C f g xStar xt vt x
  have hconv : Convex ℝ C := convex_Icc 0 1
  have hf_conv : ConvexOn ℝ C f := by
    refine ⟨hconv, fun u _ w _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - w))]
  have hsmooth : TauCeti.HasLipschitzGrad 2 f g := by
    refine ⟨by norm_num, fun u ↦ ?_, fun u w ↦ ?_⟩
    · refine (hasDerivAt_pow 2 u).hasFDerivAt.congr_fderiv ?_
      ext; simp [g]
    · simp only [g, Real.norm_eq_abs]
      rw [show 2 * u - 2 * w = 2 * (u - w) by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hmin : IsMinOn f C xStar := fun u _ ↦ by simp [f, xStar, sq_nonneg u]
  have hv : IsLinearMin C (g xt) vt := ⟨by simp [C, vt], fun u _ ↦ by simp [g, xt, vt]⟩
  have hnot : ¬ (f x - f xStar ≤ dualGap g xt vt) := by
    simp [f, g, x, xStar, xt, vt, dualGap_apply]
  exact ⟨isCompact_Icc, hconv, hf_conv, hsmooth, hmin, by simp [C, xt], by simp [C, x], hv, hnot⟩

/-- **Counterexample to unclamped `rationalshortstep` feasibility (Section 4.3, `main.tex` line 491,
Formalization Note 3a)**: on the rational-endpoint compact convex set `C = Icc (3 / 4) 1 ⊆ ℝ`
with the
rational quadratic `f(x) = x ^ 2 / 2` (rational gradient `g(x) = x` and sharp Lipschitz constant
`L = 1`), at `x₀ = 1 ∈ C` and LMO atom `v₀ = 3 / 4 ∈ C`, `rationalShortstepRaw 1 (g x₀) x₀ v₀ = 2`
yields `x₀ + γ₀ • (v₀ - x₀) = 1 / 2 ∉ C`. -/
theorem erratum3a_rationalShortstepRaw_leaves_feasible_set :
    let C : Set ℝ := Icc (3 / 4) 1
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let g : ℝ → ℝ := id
    let L : ℝ := 1
    let x₀ : ℝ := 1
    let v₀ : ℝ := 3 / 4
    IsCompact C ∧ Convex ℝ C ∧ TauCeti.HasLipschitzGrad L f g ∧
      x₀ ∈ C ∧ IsLinearMin C (g x₀) v₀ ∧
      rationalShortstepRaw L (g x₀) x₀ v₀ = 2 ∧
      x₀ + rationalShortstepRaw L (g x₀) x₀ v₀ • (v₀ - x₀) ∉ C := by
  intro C f g L x₀ v₀
  have hsmooth : TauCeti.HasLipschitzGrad L f g := by
    refine ⟨zero_le_one, fun u ↦ ?_, fun u w ↦ by simp [L, g]⟩
    have hd := ((hasDerivAt_pow 2 u).div_const (2 : ℝ)).hasFDerivAt
    refine hd.congr_fderiv ?_
    ext; simp [g]
  have hv₀ : IsLinearMin C (g x₀) v₀ := by
    refine ⟨by norm_num [C, v₀], fun u hu ↦ ?_⟩
    simp only [g, id_eq, x₀, v₀, RCLike.inner_apply, conj_trivial]
    linarith [hu.1]
  have hraw : rationalShortstepRaw L (g x₀) x₀ v₀ = 2 := by
    rw [rationalShortstepRaw_def]
    simp only [L, g, id_eq, x₀, v₀, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
    norm_num
  have hnot : x₀ + rationalShortstepRaw L (g x₀) x₀ v₀ • (v₀ - x₀) ∉ C := by
    rw [hraw]
    norm_num [C, x₀, v₀]
  exact ⟨isCompact_Icc, convex_Icc _ _, hsmooth, by norm_num [C, x₀], hv₀, hraw, hnot⟩

/-- **Counterexample to `rationalshortstep` minimizing the `L`-smoothness inequality (Section 4.3,
`main.tex` lines 490–491, Formalization Note 3b)**: on the unit simplex/interval `C = Icc 0 1 ⊆
ℝ` with `f(x) = x ^ 2 / 2`
(`g(x) = x`, sharp `L = 1`), at `x₀ = 1 / 2 ∈ C` and LMO atom `v₀ = 0 ∈ C`, the verbatim formula
gives `γ_raw = rationalShortstepRaw 1 (g x₀) x₀ v₀ = 1 / 2 ∈ [0, 1]`, whereas the `L`-smoothness
quadratic upper bound `γ ↦ f(x₀) + γ ⟪g(x₀), v₀ - x₀⟫ + (L / 2) γ^2 ‖v₀ - x₀‖^2` on `[0, 1]` is
strictly smaller at `γ* = rationalShortstepSharp 1 (g x₀) x₀ v₀ = 1` (`0 < 1 / 32`). -/
theorem erratum3b_rationalShortstepRaw_not_min_smooth_quad :
    let C : Set ℝ := Icc 0 1
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let g : ℝ → ℝ := id
    let L : ℝ := 1
    let x₀ : ℝ := 1 / 2
    let v₀ : ℝ := 0
    let Q : ℝ → ℝ := fun γ ↦ f x₀ + γ * ⟪g x₀, v₀ - x₀⟫_ℝ + L / 2 * (γ ^ 2 * ‖v₀ - x₀‖ ^ 2)
    let γRaw := rationalShortstepRaw L (g x₀) x₀ v₀
    let γSharp := rationalShortstepSharp L (g x₀) x₀ v₀
    TauCeti.HasLipschitzGrad L f g ∧ x₀ ∈ C ∧ IsLinearMin C (g x₀) v₀ ∧
      γRaw ∈ Icc (0 : ℝ) 1 ∧ γSharp ∈ Icc (0 : ℝ) 1 ∧
      Q γSharp < Q γRaw ∧ ¬ IsMinOn Q (Icc 0 1) γRaw := by
  intro C f g L x₀ v₀ Q γRaw γSharp
  have hsmooth : TauCeti.HasLipschitzGrad L f g := by
    refine ⟨zero_le_one, fun u ↦ ?_, fun u w ↦ by simp [L, g]⟩
    have hd := ((hasDerivAt_pow 2 u).div_const (2 : ℝ)).hasFDerivAt
    refine hd.congr_fderiv ?_
    ext; simp [g]
  have hv₀ : IsLinearMin C (g x₀) v₀ := by
    refine ⟨by norm_num [C, v₀], fun u hu ↦ ?_⟩
    simp only [g, id_eq, x₀, v₀, RCLike.inner_apply, conj_trivial]
    linarith [hu.1]
  have hRaw_val : γRaw = 1 / 2 := by
    simp only [γRaw, rationalShortstepRaw_def, L, g, id_eq, x₀, v₀, RCLike.inner_apply,
      conj_trivial, Real.norm_eq_abs]
    norm_num
  have hSharp_val : γSharp = 1 := by
    simp only [γSharp, rationalShortstepSharp_def, L, g, id_eq, x₀, v₀, RCLike.inner_apply,
      conj_trivial, Real.norm_eq_abs]
    norm_num
  have hQ_lt : Q γSharp < Q γRaw := by
    rw [hRaw_val, hSharp_val]
    simp only [Q, f, L, g, id_eq, x₀, v₀, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
    norm_num
  have hSharp_mem : γSharp ∈ Icc (0 : ℝ) 1 := by rw [hSharp_val]; norm_num
  have hnot_min : ¬ IsMinOn Q (Icc 0 1) γRaw := fun hmin ↦
    (not_le_of_gt hQ_lt) (hmin hSharp_mem)
  exact ⟨hsmooth, by norm_num [C, x₀], hv₀, by rw [hRaw_val]; norm_num,
    hSharp_mem, hQ_lt, hnot_min⟩

end SourceErrataCounterexamples

end Papers.arxiv_2104_06675
