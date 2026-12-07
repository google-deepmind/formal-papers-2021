module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Eskenazis, Paata Ivanisvili,
   "Learning low-degree functions from a logarithmic number of random queries", arXiv:2109.10162
   (v1), https://arxiv.org/abs/2109.10162. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.SubexponentialBohnenblustHille
public import PaperLib.Analysis.BooleanFunction.ComplexSpectral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2109_10162.LearningTheorems

import Mathlib.Algebra.Polynomial.HasseDeriv

/-!
# Concluding Remarks on Spectrum of Low-Degree Functions and Query Complexity Lower Bounds

This module formalizes the four concluding remarks of Eskenazis and Ivanisvili,
*Learning low-degree functions from a logarithmic number of random queries* (`arXiv:2109.10162v3`):
(1) level-$\ell$ Rademacher projections $\mathrm{Rad}_\ell f$, the harmonic extension $\tilde{f}$ on
$[-1, 1]^n$, ray polynomials $h_x(t)$, and V. A. Markov / Chebyshev derivative bounds;
(2) level-$\ell$ $\ell_1$-Fourier growth bounds via Bohnenblust–Hille and the unconditional
Defant–Mastyło–Pérez theorem `BooleanFunction.defant_mastylo_perez_bohnenblustHille` (Corollary 3
in both large-level $C = 1$ and all-level scaled forms), elementary factorial/binomial estimates,
small-$\ell$ threshold analysis, and repaired power-decay bounds; (3) Boolean sign rounding
$\|\mathrm{sign}(h) - f\|_{L_2}^2 \le 4 \|h - f\|_{L_2}^2$ and its Boolean-output learning
corollary; and (4) the $N > \log_2 n$ random query lower bound for learning bounded homogeneous
linear and affine-linear (degree-$\le 1$) functions.

## Main declarations

- `rademacherProj`, `harmonicExtension`, `harmonicExtension_boolSign`,
  `abs_harmonicExtension_le_norm`, `sSup_abs_harmonicExtension_eq_norm`, `rayPoly`, `eval_rayPoly`,
  `coeff_rayPoly`, `eval_zero_iterate_derivative_div_factorial`,
  `eval_zero_iterate_derivative_rayPoly_div_factorial`, `abs_chebyshevTildeCoeff_eq_ite_coeff`,
  `abs_chebyshevTildeCoeff_eq_ite_deriv_zero`, `norm_rademacherProj_le_chebyshev`,
  `norm_rademacherProj_le_chebyshev_deriv_zero`, `norm_rademacherProj_le_factorial`.
- `sum_powersetCard_abs_fourierCoeff_le_discreteBohnenblustHilleConst_mul_factorial`,
  `sum_powersetCard_abs_fourierCoeff_le_exp_sqrt_log_mul_factorial`,
  `exists_const_sum_powersetCard_abs_fourierCoeff_le_exp_mul_factorial`,
  `choose_le_mul_exp_div_pow`, `not_cor3_second_ineq_at_two_of_kappa_ge`,
  `not_forall_cor3_second_ineq_of_one_le_kappa`, `not_cor3_bhConst_second_ineq_at_two_of_half_le`,
  `cor3_second_ineq_at_one`, `choose_rpow_mul_exp_mul_div_factorial_le_large_level`,
  `cor3ScaleConst`, `choose_rpow_mul_exp_mul_div_factorial_le_mul_cor3ScaleConst`,
  `sum_powersetCard_abs_fourierCoeff_le_mul_cor3ScaleConst`,
  `exists_const_corollary3_level_l1_fourier_bound`,
  `exists_const_corollary3_large_level_l1_fourier_bound`.
- `signRound`, `cubeExpect_signRound_sub_sq_eq`, `four_mul_prob_signRound_ne_le`,
  `four_mul_prob_one_le_abs_sub_le`, `cubeExpect_signRound_sub_sq_le`,
  `exists_boolQueryLearner_cubeExpect_lt_four_mul_of_learner`,
  `exists_const_boolQueryLearner_cubeExpect_lt_four_mul_exp`.
- `IsHomogeneousLinear`, `isHomogeneousLinear_iff_exists_linear`, `rademacherCoord`,
  `cubeExpect_rademacherCoord_sub_sq`, `coordAgreeEvent`, `prob_coordAgreeEvent`,
  `query_lower_bound_of_gt_homogeneousLinear`, `query_lower_bound_homogeneousLinear`,
  `query_lower_bound_of_gt`, `query_lower_bound`, `exists_query_lower_bound_witness`.

## Source correspondence

- `BH-learning.tex`, Section 3 (`\label{sec:3}`, lines 284–386):
  Remark 1 (lines 286–319), Remark 2 and Corollary 3
  (lines 322–348), Remark 3 (lines 353–358), Remark 4 and Proposition 4
  (lines 361–386).

## Formalization Notes

- In Corollary 3 (`\label{eq:cor3}`, line 331), the unprefactored second inequality
  $\binom{n}{\ell}^{(\ell - 1)/(2\ell)} e^{\kappa \sqrt{\ell \log \ell}} \frac{d^\ell}{\ell!} \le
  n^{(\ell - 1)/2} d^\ell \ell^{-c \ell}$ fails at $(n, d, \ell) = (2, 2, 2)$ for every $c \in
  (0, 1)$ whenever $\kappa \ge \frac{3 \sqrt{\log 2}}{2 \sqrt{2}} \approx 0.8835$
  (`not_cor3_second_ineq_at_two_of_kappa_ge`, `not_forall_cor3_second_ineq_of_one_le_kappa`), and
  even with $B_2^{\{\pm 1\}} \ge \sqrt{2}$ fails for $c > 1 / 2$
  (`not_cor3_bhConst_second_ineq_at_two_of_half_le`). It holds as printed for $\ell = 1$
  (`cor3_second_ineq_at_one`) and $\ell \ge \exp\bigl((1 + \max(\kappa, 0)) / (1 - c)\bigr)$
  (`choose_rpow_mul_exp_mul_div_factorial_le_large_level`,
  `exists_const_corollary3_large_level_l1_fourier_bound`), and for all $\ell \ge 1$ with leading
  constant `cor3ScaleConst κ c` (`choose_rpow_mul_exp_mul_div_factorial_le_mul_cor3ScaleConst`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2109_10162

open scoped BigOperators Polynomial
open CommunicationComplexity (boolSign_false boolSign_true boolSign_not boolSign_mul_self
  boolSign_sq boolSign_eq_one_or_neg_one abs_boolSign)

local notation "σ" => CommunicationComplexity.boolSign

private lemma norm_eq_of_fintype {ι : Type*} (inst₁ inst₂ : Fintype (ι → Bool))
    (f : (ι → Bool) → ℝ) :
    @norm ((ι → Bool) → ℝ)
      (@SeminormedAddCommGroup.toNorm _ (@Pi.seminormedAddCommGroup _ _ inst₁ _)) f =
    @norm ((ι → Bool) → ℝ)
      (@SeminormedAddCommGroup.toNorm _ (@Pi.seminormedAddCommGroup _ _ inst₂ _)) f := by
  obtain rfl := Subsingleton.elim inst₁ inst₂; rfl
private lemma sum_eq_of_fintype {α : Type*} (inst₁ inst₂ : Fintype α) (f : α → ℝ) :
    @Finset.sum α ℝ _ (@Finset.univ α inst₁) f = @Finset.sum α ℝ _ (@Finset.univ α inst₂) f := by
  obtain rfl := Subsingleton.elim inst₁ inst₂; rfl

/-! ### Section 1: Rademacher Projection, Harmonic Extension, Ray Polynomial, and Markov Bounds -/

section Remark1

/-- The level-$\ell$ Rademacher projection $\mathrm{Rad}_\ell f(x) = \sum_{|S| = \ell}
\widehat{f}(S) w_S(x)$ of a real-valued function $f$ on the $n$-dimensional Boolean hypercube. -/
def rademacherProj {n : ℕ} (ℓ : ℕ) (f : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  BooleanFunction.fourierLevelProj ℓ f
/-- Definitional unfolding of `rademacherProj`. -/
lemma rademacherProj_def {n : ℕ} (ℓ : ℕ) (f : (Fin n → Bool) → ℝ) :
    rademacherProj ℓ f = BooleanFunction.fourierLevelProj ℓ f := rfl
/-- Pointwise evaluation of `rademacherProj`. -/
@[simp, grind =]
lemma rademacherProj_apply {n : ℕ} (ℓ : ℕ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    rademacherProj ℓ f x = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
        BooleanFunction.fourierCoeff f S * BooleanFunction.walshChar S x := rfl
/-- Walsh–Fourier coefficients of `rademacherProj ℓ f`: $\widehat{\mathrm{Rad}_\ell f}(S)$ equals
$\widehat{f}(S)$ when $|S| = \ell$ and $0$ otherwise. -/
@[simp, grind =]
theorem fourierCoeff_rademacherProj {n : ℕ} (ℓ : ℕ) (f : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    BooleanFunction.fourierCoeff (rademacherProj ℓ f) S =
      if S.card = ℓ then BooleanFunction.fourierCoeff f S else 0 := by
  change BooleanFunction.fourierCoeff (fun x ↦ ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
      BooleanFunction.fourierCoeff f T * BooleanFunction.walshChar T x) S = _
  rw [BooleanFunction.fourierCoeff_sum]
  simp_rw [BooleanFunction.fourierCoeff_smul, BooleanFunction.fourierCoeff_walshChar]
  split_ifs with hS
  · rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [hTS])
      (fun hm ↦ absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩) hm)]
    simp
  · exact Finset.sum_eq_zero fun T hT ↦ by
      simp [show T ≠ S from fun h ↦ hS (h ▸ (Finset.mem_powersetCard.mp hT).2)]
/-- The level-$\ell$ Rademacher projection has Walsh–Fourier degree at most $\ell$. -/
theorem hasFourierDegreeLE_rademacherProj {n : ℕ} (ℓ : ℕ) (f : (Fin n → Bool) → ℝ) :
    BooleanFunction.HasFourierDegreeLE ℓ (rademacherProj ℓ f) := fun S hS ↦ by
  simp [fourierCoeff_rademacherProj, hS.ne']
/-- The total $\ell_1$-Fourier weight of $\mathrm{Rad}_\ell f$ equals the level-$\ell$
$\ell_1$-Fourier weight of $f$: $\sum_{S \subseteq \{1, \dots, n\}} |\widehat{\mathrm{Rad}_\ell
f}(S)| = \sum_{|S| = \ell} |\widehat{f}(S)|$. -/
theorem sum_abs_fourierCoeff_rademacherProj {n : ℕ} (ℓ : ℕ) (f : (Fin n → Bool) → ℝ) :
    ∑ S : Finset (Fin n), |BooleanFunction.fourierCoeff (rademacherProj ℓ f) S| =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ, |BooleanFunction.fourierCoeff f S| := by
  have hite (S : Finset (Fin n)) :
      |BooleanFunction.fourierCoeff (rademacherProj ℓ f) S| =
        if S.card = ℓ then |BooleanFunction.fourierCoeff f S| else 0 := by
    rw [fourierCoeff_rademacherProj]; split_ifs <;> simp
  simp_rw [hite, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S; simp [Finset.mem_powersetCard]
/-- The multilinear harmonic extension $\tilde{f} : \mathbb{R}^n \to \mathbb{R}$ of a Boolean
hypercube function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$, given by
$\tilde{f}(x_1, \dots, x_n) = \sum_{S \subseteq \{1, \dots, n\}} \widehat{f}(S) \prod_{j \in S}
x_j$. -/
def harmonicExtension {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), BooleanFunction.fourierCoeff f S * ∏ j ∈ S, x j
/-- Definitional unfolding of `harmonicExtension`. -/
lemma harmonicExtension_def {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → ℝ) :
    harmonicExtension f x =
      ∑ S : Finset (Fin n), BooleanFunction.fourierCoeff f S * ∏ j ∈ S, x j := rfl
/-- Evaluating `harmonicExtension f` at a Boolean sign vector $(\sigma(x_1), \dots, \sigma(x_n))$
reconstructs $f(x)$. -/
theorem harmonicExtension_boolSign {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    harmonicExtension f (fun i ↦ σ (x i)) = f x := by
  rw [harmonicExtension_def, BooleanFunction.fourier_inversion f x]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [BooleanFunction.walshChar_def]
private def harmonicWeight {n : ℕ} (x : Fin n → ℝ) (y : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, (1 + x i * σ (y i)) / 2
private lemma harmonicWeight_eq_sum_walshChar {n : ℕ} (x : Fin n → ℝ) (y : Fin n → Bool) :
    harmonicWeight x y =
      (∑ S : Finset (Fin n), (∏ j ∈ S, x j) * BooleanFunction.walshChar S y) / (2 : ℝ) ^ n := by
  rw [harmonicWeight, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_one_add, Finset.powerset_univ]
  congr 1
  exact Finset.sum_congr rfl fun S _ ↦ by
    rw [BooleanFunction.walshChar_def, Finset.prod_mul_distrib]
private lemma harmonicWeight_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1)
    (y : Fin n → Bool) : 0 ≤ harmonicWeight x y := by
  rw [harmonicWeight]
  refine Finset.prod_nonneg fun i _ ↦ div_nonneg ?_ zero_le_two
  have h1 : |x i * σ (y i)| ≤ 1 := by rw [abs_mul, abs_boolSign, mul_one]; exact hx i
  linarith [(abs_le.mp h1).1]
private lemma harmonicExtension_eq_sum_harmonicWeight {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (x : Fin n → ℝ) :
    harmonicExtension f x = ∑ y : Fin n → Bool, harmonicWeight x y * f y := by
  have hterm (y : Fin n → Bool) :
      harmonicWeight x y * f y = ∑ S : Finset (Fin n),
          (∏ j ∈ S, x j) * (f y * BooleanFunction.walshChar S y) * ((2 : ℝ) ^ n)⁻¹ := by
    rw [harmonicWeight_eq_sum_walshChar, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun S _ ↦ by ring
  simp_rw [hterm]; rw [Finset.sum_comm, harmonicExtension_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← div_eq_mul_inv, BooleanFunction.fourierCoeff_def,
    BooleanFunction.cubeInner_def, BooleanFunction.cubeExpect_def, Fintype.card_fin,
    sum_eq_of_fintype Pi.instFintype BooleanFunction.instFintypeBoolCube]
  ring
private lemma sum_harmonicWeight_eq_one {n : ℕ} (x : Fin n → ℝ) :
    ∑ y : Fin n → Bool, harmonicWeight x y = 1 := by
  have h1 := harmonicExtension_eq_sum_harmonicWeight (fun _ : Fin n → Bool ↦ (1 : ℝ)) x
  simp only [mul_one] at h1; rw [← h1, harmonicExtension_def]
  simp_rw [BooleanFunction.fourierCoeff_const]; rw [Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS; simp [Finset.nonempty_iff_ne_empty.mpr hS]
  · intro hnot; exact absurd (Finset.mem_univ ∅) hnot
/-- **Convexity maximum principle for the harmonic extension**: for every $x \in [-1, 1]^n$,
$|\tilde{f}(x)| \le \|f\|_{L^\infty(\{-1, 1\}^n)}$. -/
theorem abs_harmonicExtension_le_norm {n : ℕ} (f : (Fin n → Bool) → ℝ) {x : Fin n → ℝ}
    (hx : ∀ i, |x i| ≤ 1) : |harmonicExtension f x| ≤ ‖f‖ := by
  rw [harmonicExtension_eq_sum_harmonicWeight]
  calc |∑ y : Fin n → Bool, harmonicWeight x y * f y|
      ≤ ∑ y : Fin n → Bool, |harmonicWeight x y * f y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : Fin n → Bool, harmonicWeight x y * |f y| :=
        Finset.sum_congr rfl fun y _ ↦ by rw [abs_mul, abs_of_nonneg (harmonicWeight_nonneg hx y)]
    _ ≤ ∑ y : Fin n → Bool, harmonicWeight x y * ‖f‖ :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
          (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm f y) (harmonicWeight_nonneg hx y)
    _ = ‖f‖ := by rw [← Finset.sum_mul, sum_harmonicWeight_eq_one, one_mul]
/-- **Sup-norm identity for the harmonic extension on $[-1, 1]^n$**: $\sup_{x \in [-1, 1]^n}
|\tilde{f}(x)| = \|f\|_{L^\infty(\{-1, 1\}^n)}$. -/
theorem sSup_abs_harmonicExtension_eq_norm {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    sSup ((fun x : Fin n → ℝ ↦ |harmonicExtension f x|) '' {x | ∀ i, |x i| ≤ 1}) = ‖f‖ := by
  let g : (Fin n → ℝ) → ℝ := fun x ↦ |harmonicExtension f x|
  let K : Set (Fin n → ℝ) := {x | ∀ i, |x i| ≤ 1}
  have h0_mem : (fun _ : Fin n ↦ (0 : ℝ)) ∈ K := fun _ ↦ by norm_num
  have hne : (g '' K).Nonempty := ⟨g (fun _ ↦ 0), Set.mem_image_of_mem g h0_mem⟩
  have hbdd : BddAbove (g '' K) :=
    ⟨‖f‖, fun _ ⟨x, hx, heq⟩ ↦ heq ▸ abs_harmonicExtension_le_norm f hx⟩
  refine le_antisymm
    (csSup_le hne fun _ ⟨x, hx, heq⟩ ↦ heq ▸ abs_harmonicExtension_le_norm f hx) ?_
  have hsup_nn : 0 ≤ sSup (g '' K) :=
    le_trans (abs_nonneg _) (le_csSup hbdd (Set.mem_image_of_mem g h0_mem))
  refine (pi_norm_le_iff_of_nonneg hsup_nn).mpr fun y ↦ ?_
  have hy_mem : (fun i ↦ σ (y i)) ∈ K := fun i ↦ by rw [abs_boolSign]
  rw [Real.norm_eq_abs, ← harmonicExtension_boolSign f y]
  exact le_csSup hbdd (Set.mem_image_of_mem g hy_mem)
/-- The univariate ray polynomial $h_x(t) = \sum_{S \subseteq \{1, \dots, n\}} \widehat{f}(S) w_S(x)
t^{|S|} \in \mathbb{R}[X]$ obtained by restricting $\tilde{f}$ to the ray $t (x_1, \dots, x_n)$. -/
def rayPoly {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ[X] :=
  ∑ S : Finset (Fin n),
    Polynomial.C (BooleanFunction.fourierCoeff f S * BooleanFunction.walshChar S x) *
      Polynomial.X ^ S.card
/-- Definitional unfolding of `rayPoly`. -/
lemma rayPoly_def {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    rayPoly f x = ∑ S : Finset (Fin n),
        Polynomial.C (BooleanFunction.fourierCoeff f S * BooleanFunction.walshChar S x) *
          Polynomial.X ^ S.card := rfl
/-- Evaluating `rayPoly f x` at $t \in \mathbb{R}$ coincides with the harmonic extension
$\tilde{f}(t \sigma(x_1), \dots, t \sigma(x_n))$ along the ray through $x$. -/
theorem eval_rayPoly {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) (t : ℝ) :
    (rayPoly f x).eval t = harmonicExtension f (fun i ↦ t * σ (x i)) := by
  rw [rayPoly_def, harmonicExtension_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Finset.prod_mul_distrib, Finset.prod_const, ← BooleanFunction.walshChar_def]
  ring
/-- Evaluating `rayPoly f x` at $t \in \mathbb{R}$ also coincides with the Beckner noise operator
$T_t f(x)$. -/
theorem eval_rayPoly_eq_noiseOp {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) (t : ℝ) :
    (rayPoly f x).eval t = BooleanFunction.noiseOp t f x := by
  rw [rayPoly_def, BooleanFunction.noiseOp_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  ring
/-- On $[-1, 1]$, the ray polynomial satisfies $|h_x(t)| \le \|f\|_{L^\infty}$ for every $x \in
\{-1, 1\}^n$. -/
theorem abs_eval_rayPoly_le_norm {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool)
    {t : ℝ} (ht : |t| ≤ 1) : |(rayPoly f x).eval t| ≤ ‖f‖ := by
  rw [eval_rayPoly]
  exact abs_harmonicExtension_le_norm f fun i ↦ by rw [abs_mul, abs_boolSign, mul_one]; exact ht
/-- If $f$ has Walsh–Fourier degree at most $d$, then $\deg(h_x) \le d$ for every $x \in \{-1,
1\}^n$. -/
theorem degree_rayPoly_le {n d : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : BooleanFunction.HasFourierDegreeLE d f) (x : Fin n → Bool) :
    (rayPoly f x).degree ≤ d := by
  rw [rayPoly_def]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  by_cases hSd : S.card ≤ d
  · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans (by exact_mod_cast hSd)
  · rw [hf S (Nat.lt_of_not_ge hSd), zero_mul, map_zero, zero_mul, Polynomial.degree_zero]
    exact bot_le
/-- The $\ell$-th monomial coefficient of `rayPoly f x` equals $\mathrm{Rad}_\ell f(x)$. -/
@[simp, grind =]
theorem coeff_rayPoly {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) (ℓ : ℕ) :
    (rayPoly f x).coeff ℓ = rademacherProj ℓ f x := by
  rw [rayPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
    mul_one, mul_zero]
  rw [← Finset.sum_filter, rademacherProj_apply]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S; simp [Finset.mem_powersetCard, eq_comm]
/-- For any real polynomial $P \in \mathbb{R}[X]$ and order $\ell \in \mathbb{N}$, $P^{(\ell)}(0) /
\ell! = [X^\ell] P$. -/
theorem eval_zero_iterate_derivative_div_factorial (P : ℝ[X]) (ℓ : ℕ) :
    (Polynomial.derivative^[ℓ] P).eval 0 / (ℓ.factorial : ℝ) = P.coeff ℓ := by
  rw [← Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply,
    ← Polynomial.coeff_zero_eq_eval_zero, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ))]
/-- Taylor derivative identity for the ray polynomial at $t = 0$: $h_x^{(\ell)}(0) / \ell! =
\mathrm{Rad}_\ell f(x)$. -/
theorem eval_zero_iterate_derivative_rayPoly_div_factorial {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) (ℓ : ℕ) :
    (Polynomial.derivative^[ℓ] (rayPoly f x)).eval 0 / (ℓ.factorial : ℝ) =
      rademacherProj ℓ f x := by
  rw [eval_zero_iterate_derivative_div_factorial, coeff_rayPoly]
/-- Absolute-value derivative representation $|\mathrm{Rad}_\ell f(x)| = |h_x^{(\ell)}(0)| / \ell!$.
-/
theorem abs_rademacherProj_eq_abs_iterate_derivative_rayPoly_div_factorial {n : ℕ}
    (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) (ℓ : ℕ) :
    |rademacherProj ℓ f x| =
      |(Polynomial.derivative^[ℓ] (rayPoly f x)).eval 0| / (ℓ.factorial : ℝ) := by
  have hfac : |(ℓ.factorial : ℝ)| = (ℓ.factorial : ℝ) :=
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos ℓ))
  rw [← eval_zero_iterate_derivative_rayPoly_div_factorial, abs_div, hfac]
/-- Parity split of `|Polynomial.Chebyshev.chebyshevTildeCoeff d ℓ|` for $\ell \le d$ in terms of
monomial coefficients of $T_d$ and $T_{d - 1}$. -/
theorem abs_chebyshevTildeCoeff_eq_ite_coeff {d ℓ : ℕ} (hℓd : ℓ ≤ d) :
    |Polynomial.Chebyshev.chebyshevTildeCoeff d ℓ| =
      if Even (d - ℓ) then |(Polynomial.Chebyshev.T ℝ d).coeff ℓ|
      else |(Polynomial.Chebyshev.T ℝ (d - 1 : ℕ)).coeff ℓ| := by
  split_ifs with hev
  · rw [Polynomial.Chebyshev.chebyshevTildeCoeff_eq_of_even hℓd hev]
  · have hodd : Odd (d - ℓ) := Nat.not_even_iff_odd.mp hev
    have hd_pos : 1 ≤ d := by rcases hodd with ⟨r, hr⟩; omega
    rw [Polynomial.Chebyshev.chebyshevTildeCoeff_eq_of_odd hodd,
      show (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) by omega]
/-- Parity split of `|Polynomial.Chebyshev.chebyshevTildeCoeff d ℓ|` for $\ell \le d$ in terms of
iterated derivatives at $0$, matching $|T_d^{(\ell)}(0)| / \ell!$ when $d - \ell$ is even and $|T_{d
- 1}^{(\ell)}(0)| / \ell!$ when $d - \ell$ is odd. -/
theorem abs_chebyshevTildeCoeff_eq_ite_deriv_zero {d ℓ : ℕ} (hℓd : ℓ ≤ d) :
    |Polynomial.Chebyshev.chebyshevTildeCoeff d ℓ| = if Even (d - ℓ) then
        |(Polynomial.derivative^[ℓ] (Polynomial.Chebyshev.T ℝ d)).eval 0| / (ℓ.factorial : ℝ)
      else
        |(Polynomial.derivative^[ℓ] (Polynomial.Chebyshev.T ℝ (d - 1 : ℕ))).eval 0| /
          (ℓ.factorial : ℝ) := by
  have hfac : |(ℓ.factorial : ℝ)| = (ℓ.factorial : ℝ) :=
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos ℓ))
  rw [abs_chebyshevTildeCoeff_eq_ite_coeff hℓd]
  split_ifs <;> rw [← eval_zero_iterate_derivative_div_factorial, abs_div, hfac]
/-- Pointwise V. A. Markov bound for the level-$\ell$ Rademacher projection via `rayPoly`: if $f$
has Walsh–Fourier degree at most $d$, then $|\mathrm{Rad}_\ell f(x)| \le |\tilde{c}(d,
\ell)|\,\|f\|_{L^\infty}$. -/
theorem abs_rademacherProj_le_chebyshev {n d ℓ : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : BooleanFunction.HasFourierDegreeLE d f) (x : Fin n → Bool) :
    |rademacherProj ℓ f x| ≤ |Polynomial.Chebyshev.chebyshevTildeCoeff d ℓ| * ‖f‖ := by
  by_cases hℓd : ℓ ≤ d
  · rw [← coeff_rayPoly]
    exact Polynomial.Chebyshev.abs_coeff_le_chebyshevTildeCoeff hℓd (degree_rayPoly_le hf x)
      (norm_nonneg f) fun t ht ↦ abs_eval_rayPoly_le_norm f x (abs_le.mpr (Set.mem_Icc.mp ht))
  · rw [rademacherProj_def, hf.fourierLevelProj_eq_zero (Nat.lt_of_not_ge hℓd), Pi.zero_apply,
      abs_zero]
    exact mul_nonneg (abs_nonneg _) (norm_nonneg f)
/-- Pointwise V. A. Markov derivative-at-$0$ bound for $\mathrm{Rad}_\ell f(x)$ when $\ell \le d$.
-/
theorem abs_rademacherProj_le_chebyshev_deriv_zero {n d ℓ : ℕ} (hℓd : ℓ ≤ d)
    {f : (Fin n → Bool) → ℝ} (hf : BooleanFunction.HasFourierDegreeLE d f) (x : Fin n → Bool) :
    |rademacherProj ℓ f x| ≤ (if Even (d - ℓ) then
        |(Polynomial.derivative^[ℓ] (Polynomial.Chebyshev.T ℝ d)).eval 0| / (ℓ.factorial : ℝ)
      else
        |(Polynomial.derivative^[ℓ] (Polynomial.Chebyshev.T ℝ (d - 1 : ℕ))).eval 0| /
          (ℓ.factorial : ℝ)) * ‖f‖ := by
  rw [← abs_chebyshevTildeCoeff_eq_ite_deriv_zero hℓd]; exact abs_rademacherProj_le_chebyshev hf x
/-- **$L^\infty$ Rademacher projection inequality (Chebyshev coefficient form)**: if $f$ has
Walsh–Fourier degree at most $d$, then $\|\mathrm{Rad}_\ell f\|_{L^\infty} \le |\tilde{c}(d,
\ell)|\,\|f\|_{L^\infty}$. -/
theorem norm_rademacherProj_le_chebyshev {n d ℓ : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : BooleanFunction.HasFourierDegreeLE d f) :
    ‖rademacherProj ℓ f‖ ≤ |Polynomial.Chebyshev.chebyshevTildeCoeff d ℓ| * ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg f))).mpr fun x ↦ by
    simpa only [Real.norm_eq_abs] using abs_rademacherProj_le_chebyshev hf x
/-- **$L^\infty$ Rademacher projection inequality (Chebyshev derivative-at-$0$ parity-split form)**:
if $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ has Walsh–Fourier degree at most $d$ and
$\ell \le d$, then $\|\mathrm{Rad}_\ell f\|_{L^\infty}$ is bounded by $(|T_d^{(\ell)}(0)| /
\ell!)\,\|f\|_{L^\infty}$ when $d - \ell$ is even and by $(|T_{d - 1}^{(\ell)}(0)| /
\ell!)\,\|f\|_{L^\infty}$ when $d - \ell$ is odd. -/
theorem norm_rademacherProj_le_chebyshev_deriv_zero {n d ℓ : ℕ} (hℓd : ℓ ≤ d)
    {f : (Fin n → Bool) → ℝ} (hf : BooleanFunction.HasFourierDegreeLE d f) :
    ‖rademacherProj ℓ f‖ ≤ (if Even (d - ℓ) then
        |(Polynomial.derivative^[ℓ] (Polynomial.Chebyshev.T ℝ d)).eval 0| / (ℓ.factorial : ℝ)
      else
        |(Polynomial.derivative^[ℓ] (Polynomial.Chebyshev.T ℝ (d - 1 : ℕ))).eval 0| /
          (ℓ.factorial : ℝ)) * ‖f‖ := by
  rw [← abs_chebyshevTildeCoeff_eq_ite_deriv_zero hℓd]; exact norm_rademacherProj_le_chebyshev hf
/-- **Factorial $L^\infty$ Rademacher projection bound**: if $f$ has Walsh–Fourier degree at most
$d$, then $\|\mathrm{Rad}_\ell f\|_{L^\infty} \le \frac{d^\ell}{\ell!}\,\|f\|_{L^\infty}$. -/
theorem norm_rademacherProj_le_factorial {n d ℓ : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : BooleanFunction.HasFourierDegreeLE d f) :
    ‖rademacherProj ℓ f‖ ≤ ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) * ‖f‖ :=
  (norm_rademacherProj_le_chebyshev hf).trans
    (mul_le_mul_of_nonneg_right (Polynomial.Chebyshev.abs_chebyshevTildeCoeff_le d ℓ)
      (norm_nonneg f))

end Remark1

/-! ### Section 2: Level-$\ell$ $\ell_1$-Fourier Growth and Bohnenblust–Hille Consequences -/

section Remark2

/-- Level-$\ell$ $\ell_1$-Fourier growth bound in terms of $\|\mathrm{Rad}_\ell f\|_{L^\infty}$ and
the optimal discrete Bohnenblust–Hille constant $B_\ell^{\{\pm 1\}}$: $\sum_{|S| = \ell}
|\widehat{f}(S)| \le \binom{n}{\ell}^{(\ell - 1)/(2\ell)} B_\ell^{\{\pm 1\}} \|\mathrm{Rad}_\ell
f\|_{L^\infty}$. -/
theorem sum_powersetCard_abs_fourierCoeff_le_norm_rademacherProj {n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (f : (Fin n → Bool) → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ, |BooleanFunction.fourierCoeff f S| ≤
      (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
        BooleanFunction.discreteBohnenblustHilleConst ℓ * ‖rademacherProj ℓ f‖ := by
  simpa only [rademacherProj_def,
    norm_eq_of_fintype BooleanFunction.instFintypeBoolCube Pi.instFintype] using
    BooleanFunction.sum_powersetCard_abs_fourierCoeff_le_norm_fourierLevelProj hℓ f
/-- Unconditional level-$\ell$ $\ell_1$-Fourier growth bound with Chebyshev factor $|\tilde{c}(d,
\ell)|$ for bounded functions $\|f\|_{L^\infty} \le 1$ of degree at most $d$. -/
theorem sum_powersetCard_abs_fourierCoeff_le_discreteBohnenblustHilleConst_mul_chebyshev
    {n d ℓ : ℕ} (hℓ : 1 ≤ ℓ) {f : (Fin n → Bool) → ℝ}
    (hf : BooleanFunction.HasFourierDegreeLE d f) (hfb : ‖f‖ ≤ 1) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ, |BooleanFunction.fourierCoeff f S| ≤
      (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
        BooleanFunction.discreteBohnenblustHilleConst ℓ *
        |Polynomial.Chebyshev.chebyshevTildeCoeff d ℓ| := by
  have h1 :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ, |BooleanFunction.fourierCoeff f S| ≤
        (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
          BooleanFunction.discreteBohnenblustHilleConst ℓ *
          |Polynomial.Chebyshev.chebyshevTildeCoeff d ℓ| * ‖f‖ := by
    simpa only [norm_eq_of_fintype BooleanFunction.instFintypeBoolCube Pi.instFintype] using
      hf.sum_powersetCard_abs_fourierCoeff_le_chebyshevTildeCoeff hℓ
  have hbh := (BooleanFunction.discreteBohnenblustHilleConst_pos hℓ).le
  exact h1.trans (mul_le_of_le_one_right (by positivity) hfb)
/-- Unconditional level-$\ell$ $\ell_1$-Fourier growth bound with factorial factor $d^\ell / \ell!$
and optimal constant $B_\ell^{\{\pm 1\}}$ for bounded functions $\|f\|_{L^\infty} \le 1$ of degree
at most $d$: $\sum_{|S| = \ell} |\widehat{f}(S)| \le \binom{n}{\ell}^{(\ell - 1)/(2\ell)}
B_\ell^{\{\pm 1\}} \frac{d^\ell}{\ell!}$. -/
theorem sum_powersetCard_abs_fourierCoeff_le_discreteBohnenblustHilleConst_mul_factorial
    {n d ℓ : ℕ} (hℓ : 1 ≤ ℓ) {f : (Fin n → Bool) → ℝ}
    (hf : BooleanFunction.HasFourierDegreeLE d f) (hfb : ‖f‖ ≤ 1) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ, |BooleanFunction.fourierCoeff f S| ≤
      (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
        BooleanFunction.discreteBohnenblustHilleConst ℓ * ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) := by
  have h1 :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ, |BooleanFunction.fourierCoeff f S| ≤
        (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
          BooleanFunction.discreteBohnenblustHilleConst ℓ *
          ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) * ‖f‖ := by
    simpa only [norm_eq_of_fintype BooleanFunction.instFintypeBoolCube Pi.instFintype] using
      hf.sum_powersetCard_abs_fourierCoeff_le_factorial hℓ
  have hbh := (BooleanFunction.discreteBohnenblustHilleConst_pos hℓ).le
  exact h1.trans (mul_le_of_le_one_right (by positivity) hfb)
/-- Level-$\ell$ $\ell_1$-Fourier growth bound under a subexponential Bohnenblust–Hille bound
$B_\ell^{\{\pm 1\}} \le \exp(\kappa \sqrt{\ell \log \ell})$: $\sum_{|S| = \ell} |\widehat{f}(S)| \le
\binom{n}{\ell}^{(\ell - 1)/(2\ell)} e^{\kappa \sqrt{\ell \log \ell}} \frac{d^\ell}{\ell!}$. -/
theorem sum_powersetCard_abs_fourierCoeff_le_exp_sqrt_log_mul_factorial
    {n d ℓ : ℕ} {κ : ℝ} (hℓ : 1 ≤ ℓ)
    (hbh : BooleanFunction.discreteBohnenblustHilleConst ℓ ≤
      Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))))
    {f : (Fin n → Bool) → ℝ} (hf : BooleanFunction.HasFourierDegreeLE d f) (hfb : ‖f‖ ≤ 1) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ, |BooleanFunction.fourierCoeff f S| ≤
      (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
        Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))) * ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) :=
  (sum_powersetCard_abs_fourierCoeff_le_discreteBohnenblustHilleConst_mul_factorial hℓ hf hfb).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbh (by positivity)) (by positivity))
private lemma choose_mul_factorial_le_pow (n ℓ : ℕ) :
    (n.choose ℓ : ℝ) * (ℓ.factorial : ℝ) ≤ (n : ℝ) ^ ℓ := by
  have hnat : n.choose ℓ * ℓ.factorial ≤ n ^ ℓ := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n ℓ
  exact_mod_cast hnat
private lemma pow_div_factorial_le_exp_pow (ℓ : ℕ) :
    (ℓ : ℝ) ^ ℓ / (ℓ.factorial : ℝ) ≤ (Real.exp 1) ^ ℓ := by
  calc (ℓ : ℝ) ^ ℓ / (ℓ.factorial : ℝ)
      ≤ ∑ k ∈ Finset.range (ℓ + 1), (ℓ : ℝ) ^ k / (k.factorial : ℝ) :=
        Finset.single_le_sum (f := fun k : ℕ ↦ (ℓ : ℝ) ^ k / (k.factorial : ℝ))
          (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self ℓ))
    _ ≤ Real.exp (ℓ : ℝ) := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg ℓ) (ℓ + 1)
    _ = (Real.exp 1) ^ ℓ := by rw [← Real.exp_nat_mul, mul_one]
private lemma inv_factorial_le_exp_div_pow {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    1 / (ℓ.factorial : ℝ) ≤ (Real.exp 1 / (ℓ : ℝ)) ^ ℓ := by
  have hpow_pos : (0 : ℝ) < (ℓ : ℝ) ^ ℓ := pow_pos (Nat.cast_pos.mpr hℓ) ℓ
  rw [div_pow, le_div_iff₀ hpow_pos, one_div_mul_eq_div]; exact pow_div_factorial_le_exp_pow ℓ
/-- Elementary binomial upper bound $\binom{n}{\ell} \le \bigl(\frac{n e}{\ell}\bigr)^\ell$ for
$\ell \ge 1$. -/
theorem choose_le_mul_exp_div_pow {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (n.choose ℓ : ℝ) ≤ ((n : ℝ) * Real.exp 1 / (ℓ : ℝ)) ^ ℓ := by
  have hfac_pos : (0 : ℝ) < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ℓ)
  have h1 : (n.choose ℓ : ℝ) ≤ (n : ℝ) ^ ℓ * (1 / (ℓ.factorial : ℝ)) := by
    rw [mul_one_div, le_div_iff₀ hfac_pos]; exact choose_mul_factorial_le_pow n ℓ
  calc (n.choose ℓ : ℝ)
      ≤ (n : ℝ) ^ ℓ * (1 / (ℓ.factorial : ℝ)) := h1
    _ ≤ (n : ℝ) ^ ℓ * (Real.exp 1 / (ℓ : ℝ)) ^ ℓ :=
        mul_le_mul_of_nonneg_left (inv_factorial_le_exp_div_pow hℓ) (by positivity)
    _ = ((n : ℝ) * Real.exp 1 / (ℓ : ℝ)) ^ ℓ := by rw [← mul_pow, mul_div_assoc]
/-- **Small-level counterexample to the unprefactored power-decay inequality at $(n, d, \ell) = (2,
2, 2)$**: whenever $\kappa \ge \frac{3 \sqrt{\log 2}}{2 \sqrt{2}}$ and $c > 0$, $\binom{2}{2}^{(2 -
1)/(2 \cdot 2)} e^{\kappa \sqrt{2 \log 2}} \frac{2^2}{2!} > 2^{(2 - 1)/2} \cdot 2^2 \cdot 2^{-2c}$.
-/
theorem not_cor3_second_ineq_at_two_of_kappa_ge {κ c : ℝ}
    (hκ : 3 * Real.sqrt (Real.log 2) / (2 * Real.sqrt 2) ≤ κ) (hc : 0 < c) :
    ¬ ((Nat.choose 2 2 : ℝ) ^ (((2 : ℝ) - 1) / (2 * (2 : ℝ))) *
        Real.exp (κ * Real.sqrt ((2 : ℝ) * Real.log (2 : ℝ))) *
        ((2 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ)) ≤
      (2 : ℝ) ^ (((2 : ℝ) - 1) / 2) * (2 : ℝ) ^ 2 * (2 : ℝ) ^ (-c * (2 : ℝ))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hκ_mul : (3 / 2 : ℝ) * Real.log 2 ≤ κ * Real.sqrt (2 * Real.log 2) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 := mul_le_mul_of_nonneg_right hκ (mul_pos hsqrt2_pos (Real.sqrt_pos.mpr hlog2_pos)).le
    have h2 :
        3 * Real.sqrt (Real.log 2) / (2 * Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt (Real.log 2)) =
          (3 / 2 : ℝ) * Real.log 2 := by
      have hs2 : Real.sqrt 2 ≠ 0 := hsqrt2_pos.ne'
      have hsq := Real.mul_self_sqrt hlog2_pos.le
      calc 3 * Real.sqrt (Real.log 2) / (2 * Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt (Real.log 2))
          = (3 / 2 : ℝ) * (Real.sqrt 2 / Real.sqrt 2) *
              (Real.sqrt (Real.log 2) * Real.sqrt (Real.log 2)) := by ring
        _ = (3 / 2 : ℝ) * Real.log 2 := by rw [div_self hs2, mul_one, hsq]
    rwa [h2] at h1
  have hexp_ge : (2 : ℝ) ^ (1 / 2 : ℝ) * 2 ≤ Real.exp (κ * Real.sqrt (2 * Real.log 2)) := by
    have h2pow : (2 : ℝ) ^ (1 / 2 : ℝ) * 2 = Real.exp ((3 / 2 : ℝ) * Real.log 2) := by
      rw [show (2 : ℝ) ^ (1 / 2 : ℝ) * 2 = (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 : ℝ) by simp,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_comm (Real.log 2)]
    rw [h2pow]; exact Real.exp_le_exp.mpr hκ_mul
  have hlhs :
      (2 : ℝ) ^ (1 / 2 : ℝ) * 4 ≤ (Nat.choose 2 2 : ℝ) ^ (((2 : ℝ) - 1) / (2 * (2 : ℝ))) *
          Real.exp (κ * Real.sqrt ((2 : ℝ) * Real.log (2 : ℝ))) *
          ((2 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ)) := by
    have hch : (Nat.choose 2 2 : ℝ) = 1 := by norm_num
    have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hch, Real.one_rpow, one_mul, hfac]; linarith
  have hrpow_lt : (2 : ℝ) ^ (-c * (2 : ℝ)) < 1 := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have h2half_pos : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hrhs :
      (2 : ℝ) ^ (((2 : ℝ) - 1) / 2) * (2 : ℝ) ^ 2 * (2 : ℝ) ^ (-c * (2 : ℝ)) <
        (2 : ℝ) ^ (1 / 2 : ℝ) * 4 := by
    rw [show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, show ((2 : ℝ) ^ 2 : ℝ) = 4 by norm_num]
    nlinarith
  exact not_le_of_gt (hrhs.trans_le hlhs)
/-- For every $\kappa \ge 1$, no constant $c \in (0, 1)$ satisfies
$\binom{n}{\ell}^{(\ell - 1)/(2\ell)} e^{\kappa \sqrt{\ell \log \ell}} \frac{d^\ell}{\ell!} \le
n^{(\ell - 1)/2} d^\ell \ell^{-c \ell}$ across all $1 \le \ell \le d \le n$. -/
theorem not_forall_cor3_second_ineq_of_one_le_kappa {κ : ℝ} (hκ : 1 ≤ κ) :
    ¬ ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ (n d ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ d → d ≤ n →
        (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
          Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))) *
          ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) ≤
        (n : ℝ) ^ (((ℓ : ℝ) - 1) / 2) * (d : ℝ) ^ ℓ * (ℓ : ℝ) ^ (-c * (ℓ : ℝ)) := by
  rintro ⟨c, hc0, _, hall⟩
  have hlog43 : Real.log (4 / 3) ≤ 1 / 3 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlog32 : Real.log (3 / 2) ≤ 1 / 2 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlog2 : Real.log 2 ≤ 8 / 9 := by
    rw [show (2 : ℝ) = (4 / 3) * (3 / 2) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hthresh : 3 * Real.sqrt (Real.log 2) / (2 * Real.sqrt 2) ≤ κ := by
    have hnum : 3 * Real.sqrt (Real.log 2) ≤ 2 * Real.sqrt 2 := by
      have hlhs : 3 * Real.sqrt (Real.log 2) = Real.sqrt (9 * Real.log 2) := by
        rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have hrhs : 2 * Real.sqrt 2 = Real.sqrt 8 := by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      rw [hlhs, hrhs]; exact Real.sqrt_le_sqrt (by linarith)
    exact ((div_le_one (by positivity)).mpr hnum).trans hκ
  exact not_cor3_second_ineq_at_two_of_kappa_ge hthresh hc0 (hall 2 2 2 (by omega) le_rfl le_rfl)
/-- Even when $\exp(\kappa \sqrt{\ell \log \ell})$ is replaced by the optimal discrete
Bohnenblust–Hille constant $B_\ell^{\{\pm 1\}}$, the unprefactored power-decay inequality at
$(n, d, \ell) = (2, 2, 2)$ fails for every $c > 1 / 2$ since $B_2^{\{\pm 1\}} \ge \sqrt{2}$. -/
theorem not_cor3_bhConst_second_ineq_at_two_of_half_le {c : ℝ} (hc : 1 / 2 < c) :
    ¬ ((Nat.choose 2 2 : ℝ) ^ (((2 : ℝ) - 1) / (2 * (2 : ℝ))) *
        BooleanFunction.discreteBohnenblustHilleConst 2 * ((2 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ)) ≤
      (2 : ℝ) ^ (((2 : ℝ) - 1) / 2) * (2 : ℝ) ^ 2 * (2 : ℝ) ^ (-c * (2 : ℝ))) := by
  have hB2 := BooleanFunction.sqrt_two_le_discreteBohnenblustHilleConst_two.1
  have hsqrt_eq : (2 : ℝ) ^ (((2 : ℝ) - 1) / 2) = Real.sqrt 2 := by
    rw [show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have hlhs :
      2 * Real.sqrt 2 ≤ (Nat.choose 2 2 : ℝ) ^ (((2 : ℝ) - 1) / (2 * (2 : ℝ))) *
          BooleanFunction.discreteBohnenblustHilleConst 2 *
          ((2 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ)) := by
    have hch : (Nat.choose 2 2 : ℝ) = 1 := by norm_num
    have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hch, Real.one_rpow, one_mul, hfac]; linarith
  have hrpow_lt : (2 : ℝ) ^ (-c * (2 : ℝ)) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by rw [one_div, ← Real.rpow_neg_one]]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrhs :
      (2 : ℝ) ^ (((2 : ℝ) - 1) / 2) * (2 : ℝ) ^ 2 * (2 : ℝ) ^ (-c * (2 : ℝ)) < 2 * Real.sqrt 2 := by
    rw [hsqrt_eq, show ((2 : ℝ) ^ 2 : ℝ) = 4 by norm_num]; nlinarith
  exact not_le_of_gt (hrhs.trans_le hlhs)
/-- At level $\ell = 1$, $\binom{n}{1}^{(1 - 1)/2} e^{\kappa \sqrt{1 \log 1}} \frac{d^1}{1!} =
n^{(1 - 1)/2} d^1 \cdot 1^{-c}$ holds identically (both sides equal $d$) for all $n, d \in
\mathbb{N}$ and $\kappa, c \in \mathbb{R}$. -/
theorem cor3_second_ineq_at_one (n d : ℕ) (κ c : ℝ) :
    (n.choose 1 : ℝ) ^ (((1 : ℝ) - 1) / (2 * (1 : ℝ))) *
      Real.exp (κ * Real.sqrt ((1 : ℝ) * Real.log (1 : ℝ))) *
      ((d : ℝ) ^ 1 / ((1 : ℕ).factorial : ℝ)) =
    (n : ℝ) ^ (((1 : ℝ) - 1) / 2) * (d : ℝ) ^ 1 * (1 : ℝ) ^ (-c * (1 : ℝ)) := by simp
private lemma choose_rpow_le_rpow_half {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) ≤ (n : ℝ) ^ (((ℓ : ℝ) - 1) / 2) := by
  have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := zero_lt_one.trans_le hℓR
  have hfac_ge : (1 : ℝ) ≤ (ℓ.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos ℓ)
  have hch_le : (n.choose ℓ : ℝ) ≤ (n : ℝ) ^ ℓ :=
    (le_mul_of_one_le_right (by positivity) hfac_ge).trans (choose_mul_factorial_le_pow n ℓ)
  calc (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ)))
      ≤ ((n : ℝ) ^ ℓ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) :=
        Real.rpow_le_rpow (by positivity) hch_le (by positivity)
    _ = (n : ℝ) ^ (((ℓ : ℝ) - 1) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        congr 1; field_simp [hℓ_pos.ne']
private lemma exp_mul_div_factorial_le_exp_mul_rpow {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (κ c : ℝ) :
    Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))) / (ℓ.factorial : ℝ) ≤
      Real.exp ((1 + max κ 0) * (ℓ : ℝ) - (1 - c) * (ℓ : ℝ) * Real.log (ℓ : ℝ)) *
        (ℓ : ℝ) ^ (-c * (ℓ : ℝ)) := by
  have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := zero_lt_one.trans_le hℓR
  have hlog_le : Real.log (ℓ : ℝ) ≤ (ℓ : ℝ) :=
    (Real.log_le_sub_one_of_pos hℓ_pos).trans (by linarith)
  have hsqrt_le : Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ)) ≤ (ℓ : ℝ) :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le hℓ_pos.le)).trans_eq
      (Real.sqrt_mul_self hℓ_pos.le)
  have hκ_le : κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ)) ≤ max κ 0 * (ℓ : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left κ 0) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hsqrt_le (le_max_right κ 0))
  have hinv_fac : 1 / (ℓ.factorial : ℝ) ≤ Real.exp ((ℓ : ℝ) - (ℓ : ℝ) * Real.log (ℓ : ℝ)) := by
    calc 1 / (ℓ.factorial : ℝ)
        ≤ (Real.exp 1 / (ℓ : ℝ)) ^ ℓ := inv_factorial_le_exp_div_pow hℓ
      _ = (Real.exp 1) ^ ℓ / (ℓ : ℝ) ^ ℓ := div_pow _ _ ℓ
      _ = Real.exp (ℓ : ℝ) / Real.exp (Real.log (ℓ : ℝ) * (ℓ : ℝ)) := by
          rw [← Real.exp_nat_mul, mul_one, ← Real.rpow_natCast, Real.rpow_def_of_pos hℓ_pos]
      _ = Real.exp ((ℓ : ℝ) - (ℓ : ℝ) * Real.log (ℓ : ℝ)) := by
          rw [← Real.exp_sub, mul_comm (Real.log (ℓ : ℝ))]
  calc Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))) / (ℓ.factorial : ℝ)
      = Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))) * (1 / (ℓ.factorial : ℝ)) :=
        div_eq_mul_one_div _ _
    _ ≤ Real.exp (max κ 0 * (ℓ : ℝ)) * Real.exp ((ℓ : ℝ) - (ℓ : ℝ) * Real.log (ℓ : ℝ)) :=
        mul_le_mul (Real.exp_le_exp.mpr hκ_le) hinv_fac (by positivity) (by positivity)
    _ = Real.exp ((1 + max κ 0) * (ℓ : ℝ) - (1 - c) * (ℓ : ℝ) * Real.log (ℓ : ℝ)) *
          Real.exp (Real.log (ℓ : ℝ) * (-c * (ℓ : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ = Real.exp ((1 + max κ 0) * (ℓ : ℝ) - (1 - c) * (ℓ : ℝ) * Real.log (ℓ : ℝ)) *
          (ℓ : ℝ) ^ (-c * (ℓ : ℝ)) := by rw [← Real.rpow_def_of_pos hℓ_pos]
/-- **Large-level factorial-to-power-decay bound**: for any $c < 1$ and $\kappa \in \mathbb{R}$,
whenever $1 \le \ell$ and $\ell \ge \exp\bigl(\frac{1 + \max(\kappa, 0)}{1 - c}\bigr)$,
$\binom{n}{\ell}^{(\ell - 1)/(2\ell)} e^{\kappa \sqrt{\ell \log \ell}} \frac{d^\ell}{\ell!} \le
n^{(\ell - 1)/2} d^\ell \ell^{-c \ell}$. -/
theorem choose_rpow_mul_exp_mul_div_factorial_le_large_level {n d ℓ : ℕ} {κ c : ℝ}
    (hℓ : 1 ≤ ℓ) (hc1 : c < 1)
    (hℓ_large : Real.exp ((1 + max κ 0) / (1 - c)) ≤ (ℓ : ℝ)) :
    (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
        Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))) * ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) ≤
      (n : ℝ) ^ (((ℓ : ℝ) - 1) / 2) * (d : ℝ) ^ ℓ * (ℓ : ℝ) ^ (-c * (ℓ : ℝ)) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have h1mc : 0 < 1 - c := sub_pos.mpr hc1
  have hlog_ge : (1 + max κ 0) / (1 - c) ≤ Real.log (ℓ : ℝ) := by
    rw [← Real.log_exp ((1 + max κ 0) / (1 - c))]; exact Real.log_le_log (Real.exp_pos _) hℓ_large
  have hexp_nonpos : (1 + max κ 0) * (ℓ : ℝ) - (1 - c) * (ℓ : ℝ) * Real.log (ℓ : ℝ) ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ h1mc).mp hlog_ge) hℓ_pos.le
    linarith
  have hfac_bound :
      Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))) / (ℓ.factorial : ℝ) ≤
        (ℓ : ℝ) ^ (-c * (ℓ : ℝ)) := (exp_mul_div_factorial_le_exp_mul_rpow hℓ κ c).trans
      ((mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hexp_nonpos) (by positivity)).trans_eq
        (one_mul _))
  calc (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
        Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))) * ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ))
      = (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) * (d : ℝ) ^ ℓ *
          (Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))) / (ℓ.factorial : ℝ)) := by ring
    _ ≤ (n : ℝ) ^ (((ℓ : ℝ) - 1) / 2) * (d : ℝ) ^ ℓ * (ℓ : ℝ) ^ (-c * (ℓ : ℝ)) := mul_le_mul
          (mul_le_mul_of_nonneg_right (choose_rpow_le_rpow_half hℓ) (by positivity))
          hfac_bound (by positivity) (by positivity)
/-- Explicit multiplicative prefactor $C(\kappa, c) := \exp\bigl((1 + \max(\kappa, 0))
\exp\bigl(\frac{1 + \max(\kappa, 0)}{1 - c}\bigr)\bigr)$ for the all-level power-decay bound on
$\ell \ge 1$. -/
def cor3ScaleConst (κ c : ℝ) : ℝ :=
  Real.exp ((1 + max κ 0) * Real.exp ((1 + max κ 0) / (1 - c)))
/-- Definitional unfolding of `cor3ScaleConst`. -/
lemma cor3ScaleConst_def (κ c : ℝ) :
    cor3ScaleConst κ c = Real.exp ((1 + max κ 0) * Real.exp ((1 + max κ 0) / (1 - c))) := rfl
/-- Strict positivity of `cor3ScaleConst`. -/
theorem cor3ScaleConst_pos (κ c : ℝ) : 0 < cor3ScaleConst κ c := Real.exp_pos _
/-- **Scaled factorial-to-power-decay bound for all levels $\ell \ge 1$**: for every $c < 1$,
$\kappa \in \mathbb{R}$, and $n, d, \ell \in \mathbb{N}$ with $\ell \ge 1$,
$\binom{n}{\ell}^{(\ell - 1)/(2\ell)} e^{\kappa \sqrt{\ell \log \ell}} \frac{d^\ell}{\ell!} \le
C(\kappa, c) \cdot n^{(\ell - 1)/2} d^\ell \ell^{-c \ell}$ with $C(\kappa, c) =$
`cor3ScaleConst κ c`. -/
theorem choose_rpow_mul_exp_mul_div_factorial_le_mul_cor3ScaleConst {n d ℓ : ℕ} {κ c : ℝ}
    (hℓ : 1 ≤ ℓ) (hc1 : c < 1) :
    (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
        Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))) * ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) ≤
      cor3ScaleConst κ c *
        ((n : ℝ) ^ (((ℓ : ℝ) - 1) / 2) * (d : ℝ) ^ ℓ * (ℓ : ℝ) ^ (-c * (ℓ : ℝ))) := by
  have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
  have h1mc : 0 < 1 - c := sub_pos.mpr hc1
  have hlog_nn : 0 ≤ Real.log (ℓ : ℝ) := Real.log_nonneg hℓR
  have hexp_le :
      Real.exp ((1 + max κ 0) * (ℓ : ℝ) - (1 - c) * (ℓ : ℝ) * Real.log (ℓ : ℝ)) ≤
        cor3ScaleConst κ c := by
    rw [cor3ScaleConst]
    refine Real.exp_le_exp.mpr ?_
    by_cases hlarge : Real.exp ((1 + max κ 0) / (1 - c)) ≤ (ℓ : ℝ)
    · have hlog_ge : (1 + max κ 0) / (1 - c) ≤ Real.log (ℓ : ℝ) := by
        rw [← Real.log_exp ((1 + max κ 0) / (1 - c))]; exact Real.log_le_log (Real.exp_pos _) hlarge
      have hmul :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ h1mc).mp hlog_ge) (zero_le_one.trans hℓR)
      have hnn : 0 ≤ (1 + max κ 0) * Real.exp ((1 + max κ 0) / (1 - c)) :=
        mul_nonneg (by linarith [le_max_right κ 0]) (Real.exp_nonneg _)
      linarith
    · push Not at hlarge
      have hterm_nn : 0 ≤ (1 - c) * (ℓ : ℝ) * Real.log (ℓ : ℝ) := by positivity
      have hsub :
          (1 + max κ 0) * (ℓ : ℝ) - (1 - c) * (ℓ : ℝ) * Real.log (ℓ : ℝ) ≤
            (1 + max κ 0) * (ℓ : ℝ) := by linarith
      exact hsub.trans
        (mul_le_mul_of_nonneg_left hlarge.le (by linarith [le_max_right κ 0]))
  have hfac_bound :
      Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))) / (ℓ.factorial : ℝ) ≤
        cor3ScaleConst κ c * (ℓ : ℝ) ^ (-c * (ℓ : ℝ)) :=
    (exp_mul_div_factorial_le_exp_mul_rpow hℓ κ c).trans
      (mul_le_mul_of_nonneg_right hexp_le (by positivity))
  calc (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
        Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))) * ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ))
      = (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) * (d : ℝ) ^ ℓ *
          (Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))) / (ℓ.factorial : ℝ)) := by ring
    _ ≤ (n : ℝ) ^ (((ℓ : ℝ) - 1) / 2) * (d : ℝ) ^ ℓ *
          (cor3ScaleConst κ c * (ℓ : ℝ) ^ (-c * (ℓ : ℝ))) := mul_le_mul
          (mul_le_mul_of_nonneg_right (choose_rpow_le_rpow_half hℓ) (by positivity))
          hfac_bound (by positivity) (by positivity)
    _ = cor3ScaleConst κ c *
          ((n : ℝ) ^ (((ℓ : ℝ) - 1) / 2) * (d : ℝ) ^ ℓ * (ℓ : ℝ) ^ (-c * (ℓ : ℝ))) := by ring
/-- **Scaled level-$\ell$ $\ell_1$-Fourier power-decay bound**: under $B_\ell^{\{\pm 1\}} \le
\exp(\kappa \sqrt{\ell \log \ell})$, for every $c < 1$, $\ell \ge 1$, and $f : (\mathrm{Fin}\,n \to
\mathrm{Bool}) \to \mathbb{R}$ of Walsh–Fourier degree at most $d$ with $\|f\|_{L^\infty} \le 1$,
$\sum_{|S| = \ell} |\widehat{f}(S)| \le C(\kappa, c) \cdot n^{(\ell - 1)/2} d^\ell \ell^{-c \ell}$
with $C(\kappa, c) =$ `cor3ScaleConst κ c`. -/
theorem sum_powersetCard_abs_fourierCoeff_le_mul_cor3ScaleConst {n d ℓ : ℕ} {κ c : ℝ}
    (hℓ : 1 ≤ ℓ) (hc1 : c < 1)
    (hbh : BooleanFunction.discreteBohnenblustHilleConst ℓ ≤
      Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))))
    {f : (Fin n → Bool) → ℝ} (hf : BooleanFunction.HasFourierDegreeLE d f) (hfb : ‖f‖ ≤ 1) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ, |BooleanFunction.fourierCoeff f S| ≤
      cor3ScaleConst κ c *
        ((n : ℝ) ^ (((ℓ : ℝ) - 1) / 2) * (d : ℝ) ^ ℓ * (ℓ : ℝ) ^ (-c * (ℓ : ℝ))) :=
  (sum_powersetCard_abs_fourierCoeff_le_exp_sqrt_log_mul_factorial hℓ hbh hf hfb).trans
    (choose_rpow_mul_exp_mul_div_factorial_le_mul_cor3ScaleConst hℓ hc1)

/-- **Subexponential level-$\ell$ $\ell_1$-Fourier growth bound** (proved via
`BooleanFunction.defant_mastylo_perez_bohnenblustHille`): there exists a universal constant
$\kappa > 0$ such that for every $n, d, \ell \in \mathbb{N}$ with $\ell \ge 1$ and every $f :
(\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ of Walsh–Fourier degree at most $d$ with
$\|f\|_{L^\infty} \le 1$, $\sum_{|S| = \ell} |\widehat{f}(S)| \le \binom{n}{\ell}^{(\ell -
1)/(2\ell)} e^{\kappa \sqrt{\ell \log \ell}} \frac{d^\ell}{\ell!}$. -/
theorem exists_const_sum_powersetCard_abs_fourierCoeff_le_exp_mul_factorial :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {n d ℓ : ℕ}, 1 ≤ ℓ →
        ∀ {f : (Fin n → Bool) → ℝ},
          BooleanFunction.HasFourierDegreeLE d f → ‖f‖ ≤ 1 →
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
                |BooleanFunction.fourierCoeff f S| ≤
              (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
                Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))) *
                ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) := by
  obtain ⟨κ, hκ, hBH⟩ := BooleanFunction.defant_mastylo_perez_bohnenblustHille
  exact ⟨κ, hκ, fun {n d ℓ} hℓ {f} hf hfb ↦
    sum_powersetCard_abs_fourierCoeff_le_exp_sqrt_log_mul_factorial hℓ (hBH ℓ hℓ) hf hfb⟩

/-- **All-level $\ell_1$-Fourier growth and scaled power-decay bound** (proved via
`BooleanFunction.defant_mastylo_perez_bohnenblustHille`): there exist universal constants $\kappa >
0$, $c \in (0, 1)$, and $C > 0$ such that for every $n, d, \ell \in \mathbb{N}$ with $\ell \ge 1$
and every $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ of Walsh–Fourier degree at most
$d$ with $\|f\|_{L^\infty} \le 1$, $\sum_{|S| = \ell} |\widehat{f}(S)| \le
\binom{n}{\ell}^{(\ell - 1)/(2\ell)} e^{\kappa \sqrt{\ell \log \ell}} \frac{d^\ell}{\ell!} \le C
\cdot n^{(\ell - 1)/2} d^\ell \ell^{-c \ell}$. -/
theorem exists_const_corollary3_level_l1_fourier_bound :
    ∃ κ c C : ℝ, 0 < κ ∧ 0 < c ∧ c < 1 ∧ 0 < C ∧
      ∀ {n d ℓ : ℕ}, 1 ≤ ℓ →
        ∀ {f : (Fin n → Bool) → ℝ},
          BooleanFunction.HasFourierDegreeLE d f → ‖f‖ ≤ 1 →
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
                |BooleanFunction.fourierCoeff f S| ≤
              (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
                Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))) *
                ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) ∧
            (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
                Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))) *
                ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) ≤
              C * ((n : ℝ) ^ (((ℓ : ℝ) - 1) / 2) * (d : ℝ) ^ ℓ *
                (ℓ : ℝ) ^ (-c * (ℓ : ℝ))) := by
  obtain ⟨κ, hκ, hBH⟩ := BooleanFunction.defant_mastylo_perez_bohnenblustHille
  refine ⟨κ, 1 / 2, cor3ScaleConst κ (1 / 2), hκ, by norm_num, by norm_num,
    cor3ScaleConst_pos κ (1 / 2), fun {n d ℓ} hℓ {f} hf hfb ↦ ?_⟩
  exact ⟨sum_powersetCard_abs_fourierCoeff_le_exp_sqrt_log_mul_factorial hℓ (hBH ℓ hℓ) hf hfb,
    choose_rpow_mul_exp_mul_div_factorial_le_mul_cor3ScaleConst hℓ (by norm_num)⟩

/-- **Large-level $\ell_1$-Fourier growth and unprefactored power-decay bound** (proved via
`BooleanFunction.defant_mastylo_perez_bohnenblustHille`): there exist universal constants $\kappa >
0$, $c \in (0, 1)$, and $\ell_0 \ge 1$ such that for every $n, d, \ell \in \mathbb{N}$ with
$\ell \ge \ell_0$ and every $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ of
Walsh–Fourier degree at most $d$ with $\|f\|_{L^\infty} \le 1$, $\sum_{|S| = \ell} |\widehat{f}(S)|
\le \binom{n}{\ell}^{(\ell - 1)/(2\ell)} e^{\kappa \sqrt{\ell \log \ell}} \frac{d^\ell}{\ell!} \le
n^{(\ell - 1)/2} d^\ell \ell^{-c \ell}$. -/
theorem exists_const_corollary3_large_level_l1_fourier_bound :
    ∃ κ c : ℝ, ∃ ℓ₀ : ℕ, 0 < κ ∧ 0 < c ∧ c < 1 ∧ 1 ≤ ℓ₀ ∧
      ∀ {n d ℓ : ℕ}, ℓ₀ ≤ ℓ →
        ∀ {f : (Fin n → Bool) → ℝ},
          BooleanFunction.HasFourierDegreeLE d f → ‖f‖ ≤ 1 →
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
                |BooleanFunction.fourierCoeff f S| ≤
              (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
                Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))) *
                ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) ∧
            (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
                Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))) *
                ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) ≤
              (n : ℝ) ^ (((ℓ : ℝ) - 1) / 2) * (d : ℝ) ^ ℓ *
                (ℓ : ℝ) ^ (-c * (ℓ : ℝ)) := by
  obtain ⟨κ, hκ, hBH⟩ := BooleanFunction.defant_mastylo_perez_bohnenblustHille
  refine ⟨κ, 1 / 2, max 1 ⌈Real.exp ((1 + max κ 0) / (1 - 1 / 2))⌉₊, hκ, by norm_num,
    by norm_num, le_max_left _ _, fun {n d ℓ} hℓ₀ {f} hf hfb ↦ ?_⟩
  have hℓ : 1 ≤ ℓ := (le_max_left _ _).trans hℓ₀
  have hℓ_large : Real.exp ((1 + max κ 0) / (1 - 1 / 2)) ≤ (ℓ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hℓ₀)
  exact ⟨sum_powersetCard_abs_fourierCoeff_le_exp_sqrt_log_mul_factorial hℓ (hBH ℓ hℓ) hf hfb,
    choose_rpow_mul_exp_mul_div_factorial_le_large_level hℓ (by norm_num) hℓ_large⟩

end Remark2

/-! ### Section 3: Boolean Sign Rounding -/

section Remark3

private lemma uniformCubeMeasure_real_eq_cubeExpect {n : ℕ} (S : Set (Fin n → Bool))
    [DecidablePred (· ∈ S)] :
    (BooleanFunction.uniformCubeMeasure (Fin n)).real S =
      BooleanFunction.cubeExpect (fun x ↦ if x ∈ S then (1 : ℝ) else 0) := by
  let A : Finset (Fin n → Bool) := Finset.univ.filter (· ∈ S)
  have hcount : MeasureTheory.Measure.count S = A.card := by
    have hA : (↑A : Set (Fin n → Bool)) = S := by ext x; simp [A]
    rw [← hA, MeasureTheory.Measure.count_apply_finset]
  rw [MeasureTheory.measureReal_def, BooleanFunction.uniformCubeMeasure_def,
    smul_apply, smul_eq_mul, hcount,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast, BooleanFunction.cubeExpect_def,
    sum_eq_of_fintype BooleanFunction.instFintypeBoolCube Pi.instFintype, Finset.sum_boole,
    inv_mul_eq_div]
/-- Pointwise sign-rounding operator $\mathrm{sign}_{s_0}(h)(x)$, returning $1$ when $h(x) > 0$,
$-1$ when $h(x) < 0$, and $s_0 \in \{-1, 1\}$ when $h(x) = 0$. -/
def signRound {n : ℕ} (s0 : ℝ) (h : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  if 0 < h x then 1 else if h x < 0 then -1 else s0
/-- Definitional unfolding of `signRound`. -/
lemma signRound_def {n : ℕ} (s0 : ℝ) (h : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    signRound s0 h x = if 0 < h x then 1 else if h x < 0 then -1 else s0 := rfl
@[simp, grind =]
lemma signRound_apply {n : ℕ} (s0 : ℝ) (h : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    signRound s0 h x = if 0 < h x then 1 else if h x < 0 then -1 else s0 := rfl
/-- When $|s_0| = 1$, `signRound s0 h` is a $\{-1, 1\}$-valued Boolean function. -/
theorem isBoolValued_signRound {n : ℕ} {s0 : ℝ} (hs0 : |s0| = 1) (h : (Fin n → Bool) → ℝ) :
    BooleanFunction.IsBoolValued (signRound s0 h) := by
  rw [BooleanFunction.isBoolValued_iff]
  intro x; rw [signRound_apply]; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (abs_eq zero_le_one).mp hs0
/-- **First step of the Boolean sign-rounding inequality**: for $|s_0| = 1$ and any $\{-1,
1\}$-valued function $f$, $\|\mathrm{sign}(h) - f\|_{L_2}^2 = 4 \mathbb{P}\{\mathrm{sign}(h) \ne
f\}$. -/
theorem cubeExpect_signRound_sub_sq_eq {n : ℕ} {s0 : ℝ} (hs0 : |s0| = 1)
    {f : (Fin n → Bool) → ℝ} (hf : BooleanFunction.IsBoolValued f) (h : (Fin n → Bool) → ℝ) :
    BooleanFunction.cubeExpect (fun x ↦ (signRound s0 h x - f x) ^ 2) =
      4 * (BooleanFunction.uniformCubeMeasure (Fin n)).real {x | signRound s0 h x ≠ f x} := by
  classical
  rw [uniformCubeMeasure_real_eq_cubeExpect, ← BooleanFunction.cubeExpect_smul]
  refine congrArg BooleanFunction.cubeExpect (funext fun x ↦ ?_)
  have hsx := BooleanFunction.isBoolValued_iff.mp (isBoolValued_signRound hs0 h) x
  have hfx := BooleanFunction.isBoolValued_iff.mp hf x
  simp only [Set.mem_ofPred_eq]
  split_ifs with hne
  · rcases hsx with h1 | h1 <;> rcases hfx with h2 | h2
    · exact False.elim (hne (h1.trans h2.symm))
    · rw [h1, h2]; norm_num
    · rw [h1, h2]; norm_num
    · exact False.elim (hne (h1.trans h2.symm))
  · push Not at hne; rw [hne]; norm_num
/-- **Second step of the Boolean sign-rounding inequality**: for $|s_0| = 1$ and any $\{-1,
1\}$-valued function $f$, $4 \mathbb{P}\{\mathrm{sign}(h) \ne f\} \le 4 \mathbb{P}\{|h - f| \ge
1\}$. -/
theorem four_mul_prob_signRound_ne_le {n : ℕ} {s0 : ℝ} (hs0 : |s0| = 1)
    {f : (Fin n → Bool) → ℝ} (hf : BooleanFunction.IsBoolValued f) (h : (Fin n → Bool) → ℝ) :
    4 * (BooleanFunction.uniformCubeMeasure (Fin n)).real {x | signRound s0 h x ≠ f x} ≤
      4 * (BooleanFunction.uniformCubeMeasure (Fin n)).real {x | 1 ≤ |h x - f x|} := by
  classical
  rw [uniformCubeMeasure_real_eq_cubeExpect, uniformCubeMeasure_real_eq_cubeExpect]
  refine mul_le_mul_of_nonneg_left (BooleanFunction.cubeExpect_mono fun x ↦ ?_) (by norm_num)
  simp only [Set.mem_ofPred_eq]
  split_ifs with hne hge
  · exact le_rfl
  · exfalso
    apply hge
    have hsx := BooleanFunction.isBoolValued_iff.mp (isBoolValued_signRound hs0 h) x
    have hfx := BooleanFunction.isBoolValued_iff.mp hf x
    have hprod_nn : 0 ≤ signRound s0 h x * h x := by
      rw [signRound_apply]
      split_ifs with hpos hneg
      · linarith
      · linarith
      · rw [le_antisymm (not_lt.mp hpos) (not_lt.mp hneg), mul_zero]
    rcases hsx with h1 | h1 <;> rcases hfx with h2 | h2
    · exact False.elim (hne (h1.trans h2.symm))
    · rw [h1] at hprod_nn; rw [h2, sub_neg_eq_add, abs_of_pos (by linarith)]; linarith
    · rw [h1] at hprod_nn; rw [h2, abs_of_neg (by linarith)]; linarith
    · exact False.elim (hne (h1.trans h2.symm))
  · norm_num
  · exact le_rfl
/-- **Third step of the Boolean sign-rounding inequality**: for arbitrary real functions $f, h$, $4
\mathbb{P}\{|h - f| \ge 1\} \le 4 \|h - f\|_{L_2}^2$. -/
theorem four_mul_prob_one_le_abs_sub_le {n : ℕ} (f h : (Fin n → Bool) → ℝ) :
    4 * (BooleanFunction.uniformCubeMeasure (Fin n)).real {x | 1 ≤ |h x - f x|} ≤
      4 * BooleanFunction.cubeExpect (fun x ↦ (h x - f x) ^ 2) := by
  classical
  rw [uniformCubeMeasure_real_eq_cubeExpect]
  refine mul_le_mul_of_nonneg_left (BooleanFunction.cubeExpect_mono fun x ↦ ?_) (by norm_num)
  simp only [Set.mem_ofPred_eq]
  split_ifs with hge
  · rw [← sq_abs (h x - f x)]; nlinarith
  · exact sq_nonneg _
/-- **Combined Boolean sign-rounding $L_2^2$ bound**: for $|s_0| = 1$, any $\{-1, 1\}$-valued
Boolean function $f$, and any real function $h$, $\|\mathrm{sign}(h) - f\|_{L_2}^2 \le 4 \|h -
f\|_{L_2}^2$. -/
theorem cubeExpect_signRound_sub_sq_le {n : ℕ} {s0 : ℝ} (hs0 : |s0| = 1)
    {f : (Fin n → Bool) → ℝ} (hf : BooleanFunction.IsBoolValued f) (h : (Fin n → Bool) → ℝ) :
    BooleanFunction.cubeExpect (fun x ↦ (signRound s0 h x - f x) ^ 2) ≤
      4 * BooleanFunction.cubeExpect (fun x ↦ (h x - f x) ^ 2) :=
  (cubeExpect_signRound_sub_sq_eq hs0 hf h).le.trans
    ((four_mul_prob_signRound_ne_le hs0 hf h).trans (four_mul_prob_one_le_abs_sub_le f h))

private lemma isUnitBounded_of_isBoolValued {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : BooleanFunction.IsBoolValued f) : IsUnitBounded f := by
  rw [isUnitBounded_iff_abs_le_one]
  intro x
  rcases BooleanFunction.isBoolValued_iff.mp hf x with h1 | hm1
  · rw [h1, abs_one]
  · rw [hm1, abs_neg, abs_one]

/-- **Boolean-output sign-rounded learner transfer**: if an $N$-query algorithm `alg` learns every
unit-bounded function of Walsh–Fourier degree at most $d$ with $L_2^2$-error $< \varepsilon$ and
confidence $\ge 1 - \delta$, then $\tilde{h} = \mathrm{sign}_{s_0}(\mathrm{alg}(q))$ (for $|s_0| =
1$) outputs a $\{-1, 1\}$-valued Boolean function achieving $L_2^2$-error $< 4\varepsilon$ with
confidence $\ge 1 - \delta$ on every Boolean function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to
\{-1, 1\}$ of Walsh–Fourier degree at most $d$. -/
theorem exists_boolQueryLearner_cubeExpect_lt_four_mul_of_learner {n N d : ℕ} {s0 : ℝ}
    (hs0 : |s0| = 1) {ε δ : ℝ}
    (alg : (Fin N → (Fin n → Bool) × ℝ) → (Fin n → Bool) → ℝ)
    (halg : ∀ f : (Fin n → Bool) → ℝ, BooleanFunction.HasFourierDegreeLE d f → IsUnitBounded f →
      1 - δ ≤ (sampleMeasure n N).real
        {X : SampleCube n N |
          BooleanFunction.cubeExpect (fun x ↦ (alg (querySample f X) x - f x) ^ 2) < ε}) :
    ∃ boolAlg : (Fin N → (Fin n → Bool) × ℝ) → (Fin n → Bool) → ℝ,
      (∀ q, BooleanFunction.IsBoolValued (boolAlg q)) ∧
      ∀ f : (Fin n → Bool) → ℝ, BooleanFunction.HasFourierDegreeLE d f →
        BooleanFunction.IsBoolValued f →
          1 - δ ≤ (sampleMeasure n N).real
            {X : SampleCube n N |
              BooleanFunction.cubeExpect
                (fun x ↦ (boolAlg (querySample f X) x - f x) ^ 2) < 4 * ε} := by
  refine ⟨fun q ↦ signRound s0 (alg q), fun q ↦ isBoolValued_signRound hs0 (alg q),
    fun f hf_deg hf_bool ↦ ?_⟩
  refine (halg f hf_deg (isUnitBounded_of_isBoolValued hf_bool)).trans
    (MeasureTheory.measureReal_mono fun X hX ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hX ⊢
  exact (cubeExpect_signRound_sub_sq_le hs0 hf_bool (alg (querySample f X))).trans_lt
    (by linarith)
/-- **Boolean-output $4\varepsilon$-approximation from logarithmic random queries** (proved via
`BooleanFunction.defant_mastylo_perez_bohnenblustHille`): there exists a universal constant $C > 0$
such that for all $2 \le d \le n$, $\varepsilon > 0$, $\delta \in (0, 1)$, and $N \ge
\min\bigl(\exp(C d^{3/2} \sqrt{\log d}) / \varepsilon^{d + 1},\; 4 d n^d / \varepsilon\bigr)
\log(n / \delta)$, there is an $N$-query learner outputting $\{-1, 1\}$-valued Boolean hypotheses
with $L_2^2$-error $< 4\varepsilon$ with probability at least $1 - \delta$ on every Boolean
function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \{-1, 1\}$ of Walsh–Fourier degree at most
$d$. -/
theorem exists_const_boolQueryLearner_cubeExpect_lt_four_mul_exp :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n N d : ℕ}, 2 ≤ n → 2 ≤ d → d ≤ n →
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 →
          min (Real.exp (C * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (d : ℝ))) /
                ε ^ (d + 1))
              (4 * (d : ℝ) * (n : ℝ) ^ d / ε) * Real.log ((n : ℝ) / δ) ≤ (N : ℝ) →
            ∃ boolAlg : (Fin N → (Fin n → Bool) × ℝ) → (Fin n → Bool) → ℝ,
              (∀ q, BooleanFunction.IsBoolValued (boolAlg q)) ∧
              ∀ f : (Fin n → Bool) → ℝ, BooleanFunction.HasFourierDegreeLE d f →
                BooleanFunction.IsBoolValued f →
                  1 - δ ≤ (sampleMeasure n N).real
                    {X : SampleCube n N |
                      BooleanFunction.cubeExpect
                        (fun x ↦ (boolAlg (querySample f X) x - f x) ^ 2) < 4 * ε} := by
  obtain ⟨C, hC, hmain⟩ := exists_const_queryLearner_cubeExpect_lt_min_exp
  refine ⟨C, hC, fun {n N d} hn hd hdn {ε δ} hε hδ hδ1 hN ↦ ?_⟩
  obtain ⟨alg, halg⟩ := @hmain n N d hn hd hdn ε δ hε hδ hδ1 hN
  exact exists_boolQueryLearner_cubeExpect_lt_four_mul_of_learner abs_one alg halg

end Remark3

/-! ### Section 4: Logarithmic Random Query Lower Bound (Proposition 4) -/

section Remark4

private lemma probReal_compl_eq {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure μ]
    {s : Set α} (hs : MeasurableSet s) : μ.real sᶜ = 1 - μ.real s := by
  have h := MeasureTheory.measureReal_union (μ := μ) disjoint_compl_right hs.compl
  have huniv : μ.real Set.univ = 1 := by simp [MeasureTheory.measureReal_def]
  rw [Set.union_compl_self, huniv] at h; linarith
private lemma cubeExpect_walshChar_singleton_mul_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    BooleanFunction.cubeExpect
      (fun x ↦ BooleanFunction.walshChar {i} x * BooleanFunction.walshChar {j} x) = 0 := by
  rw [← BooleanFunction.cubeInner_def, ← BooleanFunction.fourierCoeff_def,
    BooleanFunction.fourierCoeff_walshChar]
  simp [Finset.singleton_injective.ne hij]
/-- Predicate asserting that $\ell : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ is
homogeneous linear, i.e., all Walsh–Fourier coefficients outside level $1$ vanish. -/
def IsHomogeneousLinear {n : ℕ} (ℓ : (Fin n → Bool) → ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≠ 1 → BooleanFunction.fourierCoeff ℓ S = 0
/-- Definitional unfolding of `IsHomogeneousLinear`. -/
lemma isHomogeneousLinear_def {n : ℕ} (ℓ : (Fin n → Bool) → ℝ) :
    IsHomogeneousLinear ℓ =
      (∀ S : Finset (Fin n), S.card ≠ 1 → BooleanFunction.fourierCoeff ℓ S = 0) := rfl
/-- Characterization of `IsHomogeneousLinear` by vanishing Walsh–Fourier coefficients outside level
$1$. -/
@[simp, grind =]
lemma isHomogeneousLinear_iff {n : ℕ} {ℓ : (Fin n → Bool) → ℝ} :
    IsHomogeneousLinear ℓ ↔
      ∀ S : Finset (Fin n), S.card ≠ 1 → BooleanFunction.fourierCoeff ℓ S = 0 := Iff.rfl
/-- Every homogeneous linear function has Walsh–Fourier degree at most $1$. -/
theorem IsHomogeneousLinear.hasFourierDegreeLE_one {n : ℕ} {ℓ : (Fin n → Bool) → ℝ}
    (hℓ : IsHomogeneousLinear ℓ) : BooleanFunction.HasFourierDegreeLE 1 ℓ :=
  fun S hS ↦ hℓ S hS.ne'
/-- A function $\ell : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ is homogeneous linear if
and only if $\ell(x) = \sum_{i = 1}^n a_i \sigma(x_i)$ for some $a : \mathrm{Fin}\,n \to
\mathbb{R}$. -/
theorem isHomogeneousLinear_iff_exists_linear {n : ℕ} {ℓ : (Fin n → Bool) → ℝ} :
    IsHomogeneousLinear ℓ ↔ ∃ a : Fin n → ℝ, ∀ x, ℓ x = ∑ i : Fin n, a i * σ (x i) := by
  constructor
  · intro hℓ
    refine ⟨fun i ↦ BooleanFunction.fourierCoeff ℓ {i}, fun x ↦ ?_⟩
    rw [BooleanFunction.fourier_inversion ℓ x, ← Finset.sum_subset
      (Finset.subset_univ (Finset.univ.image fun i : Fin n ↦ ({i} : Finset (Fin n))))]
    · rw [Finset.sum_image fun _ _ _ _ hij ↦ Finset.singleton_injective hij]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [BooleanFunction.walshChar_singleton]
    · intro S _ hnot
      rw [hℓ S (fun hc ↦ by obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc; exact hnot (by simp)),
        zero_mul]
  · rintro ⟨a, ha⟩ S hS
    have hfun : ℓ = fun x ↦ ∑ i : Fin n, a i * BooleanFunction.walshChar {i} x :=
      funext fun x ↦ (ha x).trans (Finset.sum_congr rfl fun i _ ↦ by
        rw [BooleanFunction.walshChar_singleton])
    rw [hfun, BooleanFunction.fourierCoeff_sum]
    simp_rw [BooleanFunction.fourierCoeff_smul, BooleanFunction.fourierCoeff_walshChar]
    exact Finset.sum_eq_zero fun i _ ↦ by
      simp [show ({i} : Finset (Fin n)) ≠ S from fun h ↦ hS (h ▸ Finset.card_singleton i)]
/-- Homogeneous linearity is preserved under pointwise negation. -/
theorem IsHomogeneousLinear.neg {n : ℕ} {ℓ : (Fin n → Bool) → ℝ}
    (hℓ : IsHomogeneousLinear ℓ) : IsHomogeneousLinear (-ℓ) := fun S hS ↦ by
  change BooleanFunction.fourierCoeff (fun x ↦ -ℓ x) S = 0
  rw [BooleanFunction.fourierCoeff_neg, hℓ S hS, neg_zero]
/-- The $i$-th Rademacher coordinate dictator function $r_i(x) = \sigma(x_i) \in \{-1, 1\}$. -/
def rademacherCoord {n : ℕ} (i : Fin n) (x : Fin n → Bool) : ℝ := σ (x i)
/-- Definitional unfolding of `rademacherCoord`. -/
lemma rademacherCoord_def {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    rademacherCoord i x = σ (x i) := rfl
/-- Pointwise evaluation of `rademacherCoord`. -/
@[simp, grind =]
lemma rademacherCoord_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    rademacherCoord i x = σ (x i) := rfl
/-- `rademacherCoord i` coincides with the singleton Walsh character $\chi_{\{i\}}$. -/
theorem rademacherCoord_eq_walshChar {n : ℕ} (i : Fin n) :
    rademacherCoord i = BooleanFunction.walshChar {i} := by
  ext x; simp [BooleanFunction.walshChar_singleton]
/-- Every coordinate dictator `rademacherCoord i` is homogeneous linear. -/
theorem isHomogeneousLinear_rademacherCoord {n : ℕ} (i : Fin n) :
    IsHomogeneousLinear (rademacherCoord i) := by
  rw [rademacherCoord_eq_walshChar]; intro S hS; rw [BooleanFunction.fourierCoeff_walshChar]
  simp [show ({i} : Finset (Fin n)) ≠ S from fun h ↦ hS (h ▸ Finset.card_singleton i)]
/-- Every coordinate dictator `rademacherCoord i` has Walsh–Fourier degree at most $1$. -/
theorem hasFourierDegreeLE_rademacherCoord {n : ℕ} (i : Fin n) :
    BooleanFunction.HasFourierDegreeLE 1 (rademacherCoord i) :=
  (isHomogeneousLinear_rademacherCoord i).hasFourierDegreeLE_one
/-- Every coordinate dictator `rademacherCoord i` is $\{-1, 1\}$-valued. -/
theorem isBoolValued_rademacherCoord {n : ℕ} (i : Fin n) :
    BooleanFunction.IsBoolValued (rademacherCoord i) :=
  BooleanFunction.isBoolValued_iff.mpr fun x ↦ boolSign_eq_one_or_neg_one (x i)
/-- Every coordinate dictator `rademacherCoord i` takes values in $[-1, 1]$. -/
theorem rademacherCoord_mem_Icc {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    rademacherCoord i x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (by simp)
/-- For distinct coordinates $i \ne j$, $\mathbb{E}_x[(r_i(x) - r_j(x))^2] = 2$. -/
theorem cubeExpect_rademacherCoord_sub_sq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    BooleanFunction.cubeExpect (fun x ↦ (rademacherCoord i x - rademacherCoord j x) ^ 2) = 2 := by
  have hpt : (fun x : Fin n → Bool ↦ (rademacherCoord i x - rademacherCoord j x) ^ 2) =
      fun x ↦ (2 : ℝ) - 2 * (BooleanFunction.walshChar {i} x * BooleanFunction.walshChar {j} x) :=
    funext fun x ↦ by
      rw [rademacherCoord_apply, rademacherCoord_apply, BooleanFunction.walshChar_singleton,
        BooleanFunction.walshChar_singleton]
      linear_combination boolSign_sq (x i) + boolSign_sq (x j)
  rw [hpt, BooleanFunction.cubeExpect_sub, BooleanFunction.cubeExpect_const,
    BooleanFunction.cubeExpect_smul, cubeExpect_walshChar_singleton_mul_eq_zero hij, mul_zero,
    sub_zero]
private lemma cubeExpect_rademacherCoord_add_sq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    BooleanFunction.cubeExpect
      (fun x ↦ (rademacherCoord i x - (-rademacherCoord j x)) ^ 2) = 2 := by
  have hpt : (fun x : Fin n → Bool ↦ (rademacherCoord i x - (-rademacherCoord j x)) ^ 2) =
      fun x ↦ (2 : ℝ) + 2 * (BooleanFunction.walshChar {i} x * BooleanFunction.walshChar {j} x) :=
    funext fun x ↦ by
      rw [rademacherCoord_apply, rademacherCoord_apply, BooleanFunction.walshChar_singleton,
        BooleanFunction.walshChar_singleton]
      linear_combination boolSign_sq (x i) + boolSign_sq (x j)
  rw [hpt, BooleanFunction.cubeExpect_add, BooleanFunction.cubeExpect_const,
    BooleanFunction.cubeExpect_smul, cubeExpect_walshChar_singleton_mul_eq_zero hij, mul_zero,
    add_zero]
/-- The $N$-sample coordinate-agreement event $\mathscr{W}_{i, j} := \{X \in (\{-1, 1\}^n)^N \mid
\forall k \in \mathrm{Fin}\,N,\; X_k(i) = X_k(j)\}$. -/
def coordAgreeEvent {n N : ℕ} (i j : Fin n) : Set (Fin N → (Fin n → Bool)) :=
  {X | ∀ k : Fin N, X k i = X k j}
/-- Definitional unfolding of `coordAgreeEvent`. -/
lemma coordAgreeEvent_def {n N : ℕ} (i j : Fin n) :
    (coordAgreeEvent i j : Set (Fin N → (Fin n → Bool))) = {X | ∀ k : Fin N, X k i = X k j} := rfl
/-- Membership characterization of `coordAgreeEvent`. -/
@[simp, grind =]
lemma mem_coordAgreeEvent_iff {n N : ℕ} {i j : Fin n} {X : Fin N → (Fin n → Bool)} :
    X ∈ coordAgreeEvent i j ↔ ∀ k : Fin N, X k i = X k j := Iff.rfl
private lemma bool_eq_indicator_eq_half_add (b₁ b₂ : Bool) :
    (if b₁ = b₂ then (1 : ℝ) else 0) = (1 / 2 : ℝ) + (1 / 2 : ℝ) * (σ b₁ * σ b₂) := by
  cases b₁ <;> cases b₂ <;> simp <;> norm_num
private lemma bool_ne_indicator_eq_half_sub (b₁ b₂ : Bool) :
    (if b₁ ≠ b₂ then (1 : ℝ) else 0) = (1 / 2 : ℝ) - (1 / 2 : ℝ) * (σ b₁ * σ b₂) := by
  cases b₁ <;> cases b₂ <;> simp <;> norm_num
private lemma single_coordAgree_prob {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (BooleanFunction.uniformCubeMeasure (Fin n)).real {x : Fin n → Bool | x i = x j} = 1 / 2 := by
  rw [uniformCubeMeasure_real_eq_cubeExpect]
  have hpt : (fun x : Fin n → Bool ↦ if x ∈ {x : Fin n → Bool | x i = x j} then (1 : ℝ) else 0) =
      fun x ↦ (1 / 2 : ℝ) +
        (1 / 2 : ℝ) * (BooleanFunction.walshChar {i} x * BooleanFunction.walshChar {j} x) :=
    funext fun x ↦ by
      simp only [Set.mem_ofPred_eq, BooleanFunction.walshChar_singleton]
      exact bool_eq_indicator_eq_half_add (x i) (x j)
  rw [hpt, BooleanFunction.cubeExpect_add, BooleanFunction.cubeExpect_const,
    BooleanFunction.cubeExpect_smul, cubeExpect_walshChar_singleton_mul_eq_zero hij, mul_zero,
    add_zero]
private lemma single_coordDisagree_prob {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (BooleanFunction.uniformCubeMeasure (Fin n)).real {x : Fin n → Bool | x i ≠ x j} = 1 / 2 := by
  rw [uniformCubeMeasure_real_eq_cubeExpect]
  have hpt : (fun x : Fin n → Bool ↦ if x ∈ {x : Fin n → Bool | x i ≠ x j} then (1 : ℝ) else 0) =
      fun x ↦ (1 / 2 : ℝ) -
        (1 / 2 : ℝ) * (BooleanFunction.walshChar {i} x * BooleanFunction.walshChar {j} x) :=
    funext fun x ↦ by
      simp only [Set.mem_ofPred_eq, BooleanFunction.walshChar_singleton]
      exact bool_ne_indicator_eq_half_sub (x i) (x j)
  rw [hpt, BooleanFunction.cubeExpect_sub, BooleanFunction.cubeExpect_const,
    BooleanFunction.cubeExpect_smul, cubeExpect_walshChar_singleton_mul_eq_zero hij, mul_zero,
    sub_zero]
/-- For distinct coordinates $i \ne j$, the probability of the $N$-sample agreement event
$\mathscr{W}_{i, j}$ under $N$ i.i.d. uniform draws from $\{-1, 1\}^n$ equals $2^{-N}$. -/
theorem prob_coordAgreeEvent {n N : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (MeasureTheory.Measure.pi (fun _ : Fin N ↦ BooleanFunction.uniformCubeMeasure (Fin n))).real
      (coordAgreeEvent i j) = 1 / (2 : ℝ) ^ N := by
  have hpi : coordAgreeEvent i j =
      Set.pi Set.univ (fun _ : Fin N ↦ {x : Fin n → Bool | x i = x j}) := by
    ext X; simp [coordAgreeEvent_def]
  rw [hpi, MeasureTheory.measureReal_def, MeasureTheory.Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [← MeasureTheory.measureReal_def, single_coordAgree_prob hij, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, one_div, inv_pow]
private lemma prob_coordDisagreeEvent {n N : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (MeasureTheory.Measure.pi (fun _ : Fin N ↦ BooleanFunction.uniformCubeMeasure (Fin n))).real
      {X : Fin N → (Fin n → Bool) | ∀ k : Fin N, X k i ≠ X k j} = 1 / (2 : ℝ) ^ N := by
  have hpi : {X : Fin N → (Fin n → Bool) | ∀ k : Fin N, X k i ≠ X k j} =
      Set.pi Set.univ (fun _ : Fin N ↦ {x : Fin n → Bool | x i ≠ x j}) := by ext X; simp
  rw [hpi, MeasureTheory.measureReal_def, MeasureTheory.Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [← MeasureTheory.measureReal_def, single_coordDisagree_prob hij, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, one_div, inv_pow]
private lemma not_both_close_of_agree_on_samples {n N : ℕ}
    (alg : (Fin N → (Fin n → Bool) × ℝ) → (Fin n → Bool) → ℝ) {ℓ₁ ℓ₂ : (Fin n → Bool) → ℝ}
    (hdist : 2 ≤ BooleanFunction.cubeExpect (fun x ↦ (ℓ₁ x - ℓ₂ x) ^ 2))
    {X : Fin N → (Fin n → Bool)} (hagree : ∀ k : Fin N, ℓ₁ (X k) = ℓ₂ (X k))
    (h1 : BooleanFunction.cubeExpect
      (fun x ↦ (alg (fun k ↦ (X k, ℓ₁ (X k))) x - ℓ₁ x) ^ 2) < 1 / 2)
    (h2 : BooleanFunction.cubeExpect
      (fun x ↦ (alg (fun k ↦ (X k, ℓ₂ (X k))) x - ℓ₂ x) ^ 2) < 1 / 2) : False := by
  let h : (Fin n → Bool) → ℝ := alg (fun k ↦ (X k, ℓ₁ (X k)))
  have hsample : (fun k : Fin N ↦ (X k, ℓ₂ (X k))) = (fun k : Fin N ↦ (X k, ℓ₁ (X k))) :=
    funext fun k ↦ Prod.ext rfl (hagree k).symm
  rw [hsample] at h2
  have hpt (x : Fin n → Bool) :
      (ℓ₁ x - ℓ₂ x) ^ 2 ≤ 2 * (h x - ℓ₁ x) ^ 2 + 2 * (h x - ℓ₂ x) ^ 2 := by
    nlinarith [sq_nonneg (2 * h x - ℓ₁ x - ℓ₂ x)]
  have hexp : BooleanFunction.cubeExpect (fun x ↦ (ℓ₁ x - ℓ₂ x) ^ 2) ≤
      2 * BooleanFunction.cubeExpect (fun x ↦ (h x - ℓ₁ x) ^ 2) +
        2 * BooleanFunction.cubeExpect (fun x ↦ (h x - ℓ₂ x) ^ 2) := by
    refine (BooleanFunction.cubeExpect_mono hpt).trans_eq ?_
    rw [BooleanFunction.cubeExpect_add, BooleanFunction.cubeExpect_smul,
      BooleanFunction.cubeExpect_smul]
  linarith
private lemma query_pos_of_learn_homogeneousLinear {n N : ℕ} (hn : 1 ≤ n)
    (alg : (Fin N → (Fin n → Bool) × ℝ) → (Fin n → Bool) → ℝ)
    (hlearn : ∀ ℓ : (Fin n → Bool) → ℝ, IsHomogeneousLinear ℓ →
      (∀ x, ℓ x ∈ Set.Icc (-1 : ℝ) 1) → 1 - 1 / (2 * (n : ℝ)) ≤ (MeasureTheory.Measure.pi
          (fun _ : Fin N ↦ BooleanFunction.uniformCubeMeasure (Fin n))).real
          {X | BooleanFunction.cubeExpect
            (fun x ↦ (alg (fun k ↦ (X k, ℓ (X k))) x - ℓ x) ^ 2) < 1 / 2}) :
    0 < N := by
  refine Nat.pos_of_ne_zero fun hN ↦ ?_
  subst hN
  let μ0 := MeasureTheory.Measure.pi (fun _ : Fin 0 ↦ BooleanFunction.uniformCubeMeasure (Fin n))
  let i₀ : Fin n := ⟨0, hn⟩; let r₀ := rademacherCoord i₀
  let r₀_neg : (Fin n → Bool) → ℝ := fun x ↦ -r₀ x
  have hr₀_neg_icc : ∀ x, r₀_neg x ∈ Set.Icc (-1 : ℝ) 1 := fun x ↦ by
    obtain ⟨hlo, hhi⟩ := rademacherCoord_mem_Icc i₀ x; exact ⟨by linarith, by linarith⟩
  have hΩ₀ := hlearn r₀ (isHomogeneousLinear_rademacherCoord i₀) (rademacherCoord_mem_Icc i₀)
  have hΩ₀_neg := hlearn r₀_neg (isHomogeneousLinear_rademacherCoord i₀).neg hr₀_neg_icc
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hthresh : (0 : ℝ) < 1 - 1 / (2 * (n : ℝ)) := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ 2 * n)]
  let X₀ : Fin 0 → (Fin n → Bool) := Fin.elim0
  have hX₀_mem : ∀ {S : Set (Fin 0 → (Fin n → Bool))}, 0 < μ0.real S → X₀ ∈ S := fun {S} hS ↦ by
    by_contra hnot
    have hemp : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun X hX ↦
      hnot ((funext fun k ↦ Fin.elim0 k : X = X₀) ▸ hX)
    rw [hemp, MeasureTheory.measureReal_empty] at hS; exact lt_irrefl 0 hS
  have hdist : 2 ≤ BooleanFunction.cubeExpect (fun x ↦ (r₀ x - r₀_neg x) ^ 2) := by
    have hpt : (fun x : Fin n → Bool ↦ (r₀ x - r₀_neg x) ^ 2) = fun _ ↦ (4 : ℝ) :=
      funext fun x ↦ by dsimp [r₀, r₀_neg]; linear_combination 4 * boolSign_sq (x i₀)
    rw [hpt, BooleanFunction.cubeExpect_const]; norm_num
  exact not_both_close_of_agree_on_samples alg hdist (fun k ↦ Fin.elim0 k)
    (hX₀_mem (hthresh.trans_le hΩ₀)) (hX₀_mem (hthresh.trans_le hΩ₀_neg))
/-- **Logarithmic random query lower bound for homogeneous linear functions (strict confidence
form)**: for $n \ge 1$, if an $N$-query algorithm learns every bounded homogeneous linear function
$\ell : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to [-1, 1]$ with $L_2^2$-error $< 1 / 2$ with
probability strictly greater than $1 - \frac{1}{2n}$, then $N > \log_2 n$. -/
theorem query_lower_bound_of_gt_homogeneousLinear {n N : ℕ} (hn : 1 ≤ n)
    (alg : (Fin N → (Fin n → Bool) × ℝ) → (Fin n → Bool) → ℝ)
    (hlearn : ∀ ℓ : (Fin n → Bool) → ℝ, IsHomogeneousLinear ℓ →
      (∀ x, ℓ x ∈ Set.Icc (-1 : ℝ) 1) → 1 - 1 / (2 * (n : ℝ)) < (MeasureTheory.Measure.pi
          (fun _ : Fin N ↦ BooleanFunction.uniformCubeMeasure (Fin n))).real
          {X | BooleanFunction.cubeExpect
            (fun x ↦ (alg (fun k ↦ (X k, ℓ (X k))) x - ℓ x) ^ 2) < 1 / 2}) :
    Real.log (n : ℝ) / Real.log 2 < (N : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Nat.cast_one, Real.log_one, zero_div]
    exact Nat.cast_pos.mpr
      (query_pos_of_learn_homogeneousLinear le_rfl alg fun ℓ hlin hicc ↦ (hlearn ℓ hlin hicc).le)
  let μN := MeasureTheory.Measure.pi (fun _ : Fin N ↦ BooleanFunction.uniformCubeMeasure (Fin n))
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hij : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; norm_num [i₀, i₁] at this
  let r₀ := rademacherCoord i₀; let r₁ := rademacherCoord i₁
  let Ω₀ : Set (Fin N → (Fin n → Bool)) :=
    {X | BooleanFunction.cubeExpect (fun x ↦ (alg (fun k ↦ (X k, r₀ (X k))) x - r₀ x) ^ 2) < 1 / 2}
  let Ω₁ : Set (Fin N → (Fin n → Bool)) :=
    {X | BooleanFunction.cubeExpect (fun x ↦ (alg (fun k ↦ (X k, r₁ (X k))) x - r₁ x) ^ 2) < 1 / 2}
  have hΩ₀ := hlearn r₀ (isHomogeneousLinear_rademacherCoord i₀) (rademacherCoord_mem_Icc i₀)
  have hΩ₁ := hlearn r₁ (isHomogeneousLinear_rademacherCoord i₁) (rademacherCoord_mem_Icc i₁)
  have hsub : coordAgreeEvent i₀ i₁ ⊆ Ω₀ᶜ ∪ Ω₁ᶜ := fun X hX ↦ by
    by_contra hnot
    rw [Set.mem_union, Set.mem_compl_iff, Set.mem_compl_iff, not_or, not_not, not_not] at hnot
    exact not_both_close_of_agree_on_samples alg (cubeExpect_rademacherCoord_sub_sq hij).ge
      (fun k ↦ by change σ (X k i₀) = σ (X k i₁); rw [hX k]) hnot.1 hnot.2
  have hW_le : μN.real (coordAgreeEvent i₀ i₁) ≤ μN.real Ω₀ᶜ + μN.real Ω₁ᶜ :=
    (MeasureTheory.measureReal_mono hsub).trans (MeasureTheory.measureReal_union_le Ω₀ᶜ Ω₁ᶜ)
  rw [prob_coordAgreeEvent hij, probReal_compl_eq μN MeasurableSet.of_discrete,
    probReal_compl_eq μN MeasurableSet.of_discrete] at hW_le
  have hinv_lt : 1 / (2 : ℝ) ^ N < 1 / (n : ℝ) := by
    have hsum : (1 - μN.real Ω₀) + (1 - μN.real Ω₁) < 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) :=
      add_lt_add (by linarith) (by linarith)
    linarith [show 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) = 1 / (n : ℝ) by ring]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog := Real.log_lt_log hn_pos ((one_div_lt_one_div (by positivity) hn_pos).mp hinv_lt)
  rw [Real.log_pow] at hlog; exact (div_lt_iff₀ (Real.log_pos (by norm_num))).mpr hlog
/-- **Logarithmic random query lower bound for homogeneous linear functions**: for $n \ge 1$, if
bounded homogeneous linear functions $\ell : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to [-1, 1]$ can be
learned with $L_2^2$-error $< 1 / 2$ and confidence at least $1 - \frac{1}{2n}$ from $N$ random
queries, then $N > \log_2 n$. -/
theorem query_lower_bound_homogeneousLinear {n N : ℕ} (hn : 1 ≤ n)
    (alg : (Fin N → (Fin n → Bool) × ℝ) → (Fin n → Bool) → ℝ)
    (hlearn : ∀ ℓ : (Fin n → Bool) → ℝ, IsHomogeneousLinear ℓ →
      (∀ x, ℓ x ∈ Set.Icc (-1 : ℝ) 1) → 1 - 1 / (2 * (n : ℝ)) ≤ (MeasureTheory.Measure.pi
          (fun _ : Fin N ↦ BooleanFunction.uniformCubeMeasure (Fin n))).real
          {X | BooleanFunction.cubeExpect
            (fun x ↦ (alg (fun k ↦ (X k, ℓ (X k))) x - ℓ x) ^ 2) < 1 / 2}) :
    Real.log (n : ℝ) / Real.log 2 < (N : ℝ) := by
  have hN_pos : 0 < N := query_pos_of_learn_homogeneousLinear hn alg hlearn
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Nat.cast_one, Real.log_one, zero_div]; exact Nat.cast_pos.mpr hN_pos
  let μN := MeasureTheory.Measure.pi (fun _ : Fin N ↦ BooleanFunction.uniformCubeMeasure (Fin n))
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hij : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; norm_num [i₀, i₁] at this
  let r₀ := rademacherCoord i₀; let r₁ := rademacherCoord i₁
  let r₁_neg : (Fin n → Bool) → ℝ := fun x ↦ -r₁ x
  let Ω₀ : Set (Fin N → (Fin n → Bool)) :=
    {X | BooleanFunction.cubeExpect (fun x ↦ (alg (fun k ↦ (X k, r₀ (X k))) x - r₀ x) ^ 2) < 1 / 2}
  let Ω₁ : Set (Fin N → (Fin n → Bool)) :=
    {X | BooleanFunction.cubeExpect (fun x ↦ (alg (fun k ↦ (X k, r₁ (X k))) x - r₁ x) ^ 2) < 1 / 2}
  let Ω₁_neg : Set (Fin N → (Fin n → Bool)) := {X | BooleanFunction.cubeExpect
      (fun x ↦ (alg (fun k ↦ (X k, r₁_neg (X k))) x - r₁_neg x) ^ 2) < 1 / 2}
  have hr₁_neg_icc : ∀ x, r₁_neg x ∈ Set.Icc (-1 : ℝ) 1 := fun x ↦ by
    obtain ⟨hlo, hhi⟩ := rademacherCoord_mem_Icc i₁ x; exact ⟨by linarith, by linarith⟩
  have hΩ₀ := hlearn r₀ (isHomogeneousLinear_rademacherCoord i₀) (rademacherCoord_mem_Icc i₀)
  have hΩ₁ := hlearn r₁ (isHomogeneousLinear_rademacherCoord i₁) (rademacherCoord_mem_Icc i₁)
  have hΩ₁_neg := hlearn r₁_neg (isHomogeneousLinear_rademacherCoord i₁).neg hr₁_neg_icc
  have hcompl₀ : μN.real Ω₀ᶜ = 1 - μN.real Ω₀ := probReal_compl_eq μN MeasurableSet.of_discrete
  have hcompl₁ : μN.real Ω₁ᶜ = 1 - μN.real Ω₁ := probReal_compl_eq μN MeasurableSet.of_discrete
  have hcompl₁_neg : μN.real Ω₁_negᶜ = 1 - μN.real Ω₁_neg :=
    probReal_compl_eq μN MeasurableSet.of_discrete
  have hsubPlus : coordAgreeEvent i₀ i₁ ⊆ Ω₀ᶜ ∪ Ω₁ᶜ := fun X hX ↦ by
    by_contra hnot
    rw [Set.mem_union, Set.mem_compl_iff, Set.mem_compl_iff, not_or, not_not, not_not] at hnot
    exact not_both_close_of_agree_on_samples alg (cubeExpect_rademacherCoord_sub_sq hij).ge
      (fun k ↦ by change σ (X k i₀) = σ (X k i₁); rw [hX k]) hnot.1 hnot.2
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_two.trans_le hn_ge2
  let Wminus : Set (Fin N → (Fin n → Bool)) := {X | ∀ k : Fin N, X k i₀ ≠ X k i₁}
  have hdisj : Disjoint (coordAgreeEvent i₀ i₁) Wminus :=
    Set.disjoint_left.mpr fun X h1 h2 ↦ h2 ⟨0, hN_pos⟩ (h1 ⟨0, hN_pos⟩)
  have hsubUnion : coordAgreeEvent i₀ i₁ ∪ Wminus ⊆ Ω₀ᶜ ∪ Ω₁ᶜ ∪ Ω₁_negᶜ := fun X hX ↦ by
    rcases hX with hplus | hminus
    · exact Or.inl (hsubPlus hplus)
    · by_contra hnot
      rw [Set.mem_union, Set.mem_union, Set.mem_compl_iff, Set.mem_compl_iff,
        Set.mem_compl_iff, not_or, not_or, not_not, not_not, not_not] at hnot
      have hagree_neg : ∀ k : Fin N, r₀ (X k) = r₁_neg (X k) := fun k ↦ by
        change σ (X k i₀) = -σ (X k i₁)
        cases h0 : X k i₀ <;> cases h1 : X k i₁
        · exact False.elim (hminus k (h0.trans h1.symm))
        · rw [boolSign_false, boolSign_true]; norm_num
        · rw [boolSign_true, boolSign_false]
        · exact False.elim (hminus k (h0.trans h1.symm))
      exact not_both_close_of_agree_on_samples alg (cubeExpect_rademacherCoord_add_sq hij).ge
        hagree_neg hnot.1.1 hnot.2
  have hmeas_union : μN.real (coordAgreeEvent i₀ i₁) + μN.real Wminus ≤
      μN.real Ω₀ᶜ + μN.real Ω₁ᶜ + μN.real Ω₁_negᶜ := by
    rw [← MeasureTheory.measureReal_union hdisj MeasurableSet.of_discrete]
    exact (MeasureTheory.measureReal_mono hsubUnion).trans
      ((MeasureTheory.measureReal_union_le (Ω₀ᶜ ∪ Ω₁ᶜ) Ω₁_negᶜ).trans
        (add_le_add (MeasureTheory.measureReal_union_le Ω₀ᶜ Ω₁ᶜ) le_rfl))
  rw [prob_coordAgreeEvent hij, prob_coordDisagreeEvent hij, hcompl₀, hcompl₁,
    hcompl₁_neg] at hmeas_union
  have hinv_lt : 1 / (2 : ℝ) ^ N < 1 / (n : ℝ) := by
    have h3 : (1 - μN.real Ω₀) + (1 - μN.real Ω₁) + (1 - μN.real Ω₁_neg) ≤ 3 / (2 * (n : ℝ)) := by
      have hsum := add_le_add (add_le_add (by linarith : 1 - μN.real Ω₀ ≤ 1 / (2 * (n : ℝ)))
        (by linarith : 1 - μN.real Ω₁ ≤ 1 / (2 * (n : ℝ))))
        (by linarith : 1 - μN.real Ω₁_neg ≤ 1 / (2 * (n : ℝ)))
      linarith [show 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) =
        3 / (2 * (n : ℝ)) by ring]
    have h3_lt : 3 / (2 * (n : ℝ)) < 2 / (n : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hn_pos]; linarith
    linarith [show 2 / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring]
  have hlog := Real.log_lt_log hn_pos ((one_div_lt_one_div (by positivity) hn_pos).mp hinv_lt)
  rw [Real.log_pow] at hlog; exact (div_lt_iff₀ (Real.log_pos (by norm_num))).mpr hlog
/-- **Logarithmic random query lower bound for degree-$\le 1$ functions (strict confidence form)**:
for $n \ge 1$, if an $N$-query algorithm learns every bounded function $\ell : (\mathrm{Fin}\,n \to
\mathrm{Bool}) \to [-1, 1]$ of Walsh–Fourier degree at most $1$ with $L_2^2$-error $< 1 / 2$ with
probability strictly greater than $1 - \frac{1}{2n}$, then $N > \log_2 n$. -/
theorem query_lower_bound_of_gt {n N : ℕ} (hn : 1 ≤ n)
    (alg : (Fin N → (Fin n → Bool) × ℝ) → (Fin n → Bool) → ℝ)
    (hlearn : ∀ ℓ : (Fin n → Bool) → ℝ, BooleanFunction.HasFourierDegreeLE 1 ℓ →
      (∀ x, ℓ x ∈ Set.Icc (-1 : ℝ) 1) → 1 - 1 / (2 * (n : ℝ)) < (MeasureTheory.Measure.pi
          (fun _ : Fin N ↦ BooleanFunction.uniformCubeMeasure (Fin n))).real
          {X | BooleanFunction.cubeExpect
            (fun x ↦ (alg (fun k ↦ (X k, ℓ (X k))) x - ℓ x) ^ 2) < 1 / 2}) :
    Real.log (n : ℝ) / Real.log 2 < (N : ℝ) :=
  query_lower_bound_of_gt_homogeneousLinear hn alg fun ℓ hlin ↦ hlearn ℓ hlin.hasFourierDegreeLE_one
/-- **Logarithmic random query lower bound for degree-$\le 1$ functions**: for $n \ge 1$, if
bounded functions $\ell : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to [-1, 1]$ of Walsh–Fourier degree
at most $1$ can be learned with $L_2^2$-error $< 1 / 2$ and confidence at least $1 - \frac{1}{2n}$
from $N$ random queries, then $N > \log_2 n$. -/
theorem query_lower_bound {n N : ℕ} (hn : 1 ≤ n)
    (alg : (Fin N → (Fin n → Bool) × ℝ) → (Fin n → Bool) → ℝ)
    (hlearn : ∀ ℓ : (Fin n → Bool) → ℝ, BooleanFunction.HasFourierDegreeLE 1 ℓ →
      (∀ x, ℓ x ∈ Set.Icc (-1 : ℝ) 1) → 1 - 1 / (2 * (n : ℝ)) ≤ (MeasureTheory.Measure.pi
          (fun _ : Fin N ↦ BooleanFunction.uniformCubeMeasure (Fin n))).real
          {X | BooleanFunction.cubeExpect
            (fun x ↦ (alg (fun k ↦ (X k, ℓ (X k))) x - ℓ x) ^ 2) < 1 / 2}) :
    Real.log (n : ℝ) / Real.log 2 < (N : ℝ) :=
  query_lower_bound_homogeneousLinear hn alg fun ℓ hlin ↦ hlearn ℓ hlin.hasFourierDegreeLE_one
private def sampleLookupAlg {n N : ℕ} (samples : Fin N → (Fin n → Bool) × ℝ)
    (x : Fin n → Bool) : ℝ := by
  classical
  exact if h : ∃ k : Fin N, (samples k).1 = x then (samples (Classical.choose h)).2 else 0
private lemma sampleLookupAlg_eq_of_exists {n N : ℕ} (X : Fin N → (Fin n → Bool))
    (ℓ : (Fin n → Bool) → ℝ) {x : Fin n → Bool} (hx : ∃ k : Fin N, X k = x) :
    sampleLookupAlg (fun k ↦ (X k, ℓ (X k))) x = ℓ x := by
  simp only [sampleLookupAlg, hx, ↓reduceDIte]; exact congrArg ℓ (Classical.choose_spec hx)
private lemma single_miss_prob_fin_two (x₀ : Fin 2 → Bool) :
    (BooleanFunction.uniformCubeMeasure (Fin 2)).real {x : Fin 2 → Bool | x ≠ x₀} = 3 / 4 := by
  have hcompl : {x : Fin 2 → Bool | x ≠ x₀} = ({x₀} : Set (Fin 2 → Bool))ᶜ := rfl
  rw [hcompl, probReal_compl_eq _ MeasurableSet.of_discrete,
    MeasureTheory.measureReal_def, BooleanFunction.uniformCubeMeasure_singleton, Fintype.card_fin]
  norm_num
/-- **Joint non-vacuity witness for the logarithmic random query lower bound**: at $n = 2$ and
$N = 10 > \log_2 2$, there exists a concrete $N$-query algorithm `alg` that learns every bounded
function $\ell : (\mathrm{Fin}\,2 \to \mathrm{Bool}) \to [-1, 1]$ of Walsh–Fourier degree at most
$1$ (and hence every bounded homogeneous linear function) with $L_2^2$-error $< 1 / 2$ with
probability strictly greater than $1 - \frac{1}{2 \cdot 2} = \frac{3}{4}$. -/
theorem exists_query_lower_bound_witness :
    ∃ alg : (Fin 10 → (Fin 2 → Bool) × ℝ) → (Fin 2 → Bool) → ℝ, (∀ ℓ : (Fin 2 → Bool) → ℝ,
        BooleanFunction.HasFourierDegreeLE 1 ℓ → (∀ x, ℓ x ∈ Set.Icc (-1 : ℝ) 1) →
        1 - 1 / (2 * (2 : ℝ)) < (MeasureTheory.Measure.pi
            (fun _ : Fin 10 ↦ BooleanFunction.uniformCubeMeasure (Fin 2))).real
            {X | BooleanFunction.cubeExpect
              (fun x ↦ (alg (fun k ↦ (X k, ℓ (X k))) x - ℓ x) ^ 2) < 1 / 2}) ∧
      Real.log (2 : ℝ) / Real.log 2 < (10 : ℝ) := by
  classical
  let μ10 := MeasureTheory.Measure.pi (fun _ : Fin 10 ↦ BooleanFunction.uniformCubeMeasure (Fin 2))
  let Miss (x₀ : Fin 2 → Bool) : Set (Fin 10 → (Fin 2 → Bool)) := {X | ∀ k : Fin 10, X k ≠ x₀}
  have hMiss_prob (x₀ : Fin 2 → Bool) : μ10.real (Miss x₀) = (3 / 4 : ℝ) ^ 10 := by
    have hpi : Miss x₀ = Set.pi Set.univ (fun _ : Fin 10 ↦ {x : Fin 2 → Bool | x ≠ x₀}) := by
      ext X; simp [Miss]
    rw [hpi, MeasureTheory.measureReal_def, MeasureTheory.Measure.pi_pi, ENNReal.toReal_prod]
    simp_rw [← MeasureTheory.measureReal_def, single_miss_prob_fin_two x₀, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  let Surj : Set (Fin 10 → (Fin 2 → Bool)) := {X | ∀ x : Fin 2 → Bool, ∃ k : Fin 10, X k = x}
  have hSurj_compl : Surjᶜ = ⋃ x₀ ∈ (Finset.univ : Finset (Fin 2 → Bool)), Miss x₀ := by
    ext X; simp [Surj, Miss]
  have hSurj_compl_le : μ10.real Surjᶜ ≤ 4 * (3 / 4 : ℝ) ^ 10 := by
    rw [hSurj_compl]
    refine (MeasureTheory.measureReal_biUnion_finset_le _ _).trans ?_
    simp_rw [hMiss_prob, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_fin, nsmul_eq_mul]
    norm_num
  have hSurj_gt : 1 - 1 / (2 * (2 : ℝ)) < μ10.real Surj := by
    linarith [probReal_compl_eq μ10 (s := Surj) MeasurableSet.of_discrete]
  refine ⟨sampleLookupAlg, fun ℓ _ _ ↦ hSurj_gt.trans_le (MeasureTheory.measureReal_mono ?_), ?_⟩
  · intro X hX; simp only [Set.mem_ofPred_eq]
    have hlookup : (fun x : Fin 2 → Bool ↦
        (sampleLookupAlg (fun k ↦ (X k, ℓ (X k))) x - ℓ x) ^ 2) = fun _ ↦ 0 := funext fun x ↦ by
      rw [sampleLookupAlg_eq_of_exists X ℓ (hX x), sub_self, sq, zero_mul]
    rw [hlookup, BooleanFunction.cubeExpect_const]; norm_num
  · rw [div_self (Real.log_pos (by norm_num)).ne']; norm_num

end Remark4

end Papers.arxiv_2109_10162

end
