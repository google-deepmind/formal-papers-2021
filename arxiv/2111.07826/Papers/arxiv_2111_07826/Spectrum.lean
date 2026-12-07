module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria I. Delova, Olga S. Rozanova,
   "The Interplay of Regularizing Factors in the Model of Upper Hybrid Oscillations of Cold
   Plasma", arXiv:2111.07826 (v3), https://arxiv.org/abs/2111.07826, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126449. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Analysis.Real.CardanoCubic
public import Papers.arxiv_2111_07826.Equations

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Upper Hybrid Plasma Oscillations: Characteristic Cubic, Routh–Hurwitz Stability, and Spectrum

Spectral theory for the collisional upper hybrid oscillation model (`arXiv:2111.07826v3`,
`Hybrid2.tex`), covering:

1. **Characteristic polynomials and Routh–Hurwitz stability (``)**: the cubic
   `uhCubicPoly B₀ ν` (`λ³ + 2ν λ² + (1 + B₀² + ν²) λ + ν`), the block characteristic polynomial
   `X * uhCubicPoly B₀ ν` of `uhM B₀ ν`, characterization of all eigenvalues of `uhM B₀ ν`
   (including `λ₁ = 0`), Routh–Hurwitz stability of `uhM₂₂ B₀ ν` for `0 < ν`, uniform
   exponential decay of `uhCharState`, and asymptotic stabilization `uhQ → 1 - s₀`.
2. **Discriminant `K` and Cardano formulas (`\eqref{K}`–`\eqref{K1K2}`)**: the corrected cubic
   discriminant `uhK B₀ ν`, depressed cubic coordinates `(uhDepP, uhDepQ)`, Cardano parameters
   `uhK₁`, `uhK₂`, the canonical real root `uhRealRoot B₀ ν` (`λ₂`) with its explicit `K₁, K₂`
   formula, and the removable-singularity witness at `(B₀, ν) = (0, √3)`.
3. **Complex conjugate roots and spectral dichotomy**: `uhComplexPlus` (`λ₃`), `uhComplexMinus`
   (`λ₄`), the sign-aligned branch `uhOscBranch`, complete linear factorization of `uhCubicPoly`
   over `ℂ[X]`, explicit `\eqref{K1K2}` formulas for `λ₃, λ₄` when `0 ≤ uhK` and `uhK₁ ≠ 0`, and
   the dichotomy between nonreal conjugate roots (`0 < uhK`) and three strictly ordered real roots
   (`uhK < 0`).

## Main declarations

* `uhCubicPoly`, `uhCubicEval`, `uhM₂₂_charpoly`, `uhM_charpoly`, `aeval_uhM_charpoly_iff`,
  `isEigenvalue_uhM_complex_iff`, `hasEigenvalue_uhM_zero`, `isHurwitzStable_uhM₂₂`,
  `re_lt_zero_of_uhCubicPoly_root`, `re_lt_zero_of_uhM_charpoly_root_ne_zero`,
  `aeval_uhM_charpoly_re_lt_zero`, `uhCharState_vec_hasDerivAt`, `exists_exp_decay_uhCharState`,
  `tendsto_uhCharState_atTop_zero`, `tendsto_uhQ_atTop`.
* `uhK`, `uhK_eq_biquadratic`, `uhDepP`, `uhDepQ`, `uhCubicEval_sub_two_thirds_nu`,
  `depressedCubicRadicand_uh`, `depressedCubicDiscriminant_uh`, `uhK₁`, `uhK₂`, `uhK₂_eq_zero_iff`,
  `uhDepP_eq_three_mul_uhK₂`, `uhK₁_div_six_eq`, `uhRealRoot`, `bddAbove_uhCubicEval_zero`,
  `uhCubicEval_uhRealRoot`, `uhRealRoot_eq_neg_div_add_err`, `uhRealRoot_eq_uhK₁_sub`,
  `uhK_zero_sqrt_three`.
* `uhComplexPlus`, `uhComplexMinus`, `uhOscBranch`, `uhOscBranch_of_nonneg`, `uhOscBranch_of_neg`,
  `uhComplexPlus_of_lt`, `uhComplexPlus_of_ge`, `uhComplexMinus_of_lt`, `uhComplexMinus_of_ge`,
  `uhCubicPoly_map_eq`, `uhCubicEval_eq_zero_of_aeval_ofReal`, `uhK_quad_disc_identity`,
  `uhComplexMinus_eq_star_of_uhK_nonneg`, `uhCubicPoly_map_eq_star_of_uhK_nonneg`,
  `uhComplexPlus_eq_paper_formula`, `uhComplexMinus_eq_paper_formula`,
  `im_uhComplexPlus_pos_of_uhK_pos`, `uhK_pos_iff_exists_im_ne_zero`,
  `uhK_nonpos_iff_forall_im_eq_zero`, `three_real_roots_ordered_of_uhK_neg`,
  `exists_three_distinct_real_roots_of_uhK_neg`.

## Source correspondence

* `Hybrid2.tex` (`arXiv:2111.07826v3`):
  * Lemma 1 (``, ll. 321–329) & `\eqref{eqlam}`: `uhCubicPoly`, `uhM₂₂_charpoly`,
    `uhM_charpoly`, `aeval_uhM_charpoly_iff`, `isEigenvalue_uhM_complex_iff`,
    `hasEigenvalue_uhM_zero`, `isHurwitzStable_uhM₂₂`, `re_lt_zero_of_uhCubicPoly_root`,
    `re_lt_zero_of_uhM_charpoly_root_ne_zero`, `aeval_uhM_charpoly_re_lt_zero`,
    `exists_exp_decay_uhCharState`, `tendsto_uhCharState_atTop_zero`, `tendsto_uhQ_atTop`.
  * Discriminant `\eqref{K}` & Cardano `\eqref{K1K2}` (ll. 365–376, 474–476): `uhK`, `uhDepP`,
    `uhDepQ`, `uhK₁`, `uhK₂`, `uhK₂_eq_zero_iff`, `uhRealRoot`, `uhRealRoot_eq_uhK₁_sub`,
    `uhComplexPlus`, `uhComplexMinus`, `uhComplexPlus_eq_paper_formula`,
    `uhComplexMinus_eq_paper_formula`, `uhK_zero_sqrt_three`.
  * Spectral dichotomy (Theorem 4 / ``, part 2, ll. 458–460, 472–490): `uhOscBranch`,
    `uhCubicPoly_map_eq`, `uhComplexMinus_eq_star_of_uhK_nonneg`,
    `uhCubicPoly_map_eq_star_of_uhK_nonneg`, `im_uhComplexPlus_pos_of_uhK_pos`,
    `uhK_pos_iff_exists_im_ne_zero`, `uhK_nonpos_iff_forall_im_eq_zero`,
    `three_real_roots_ordered_of_uhK_neg`, `exists_three_distinct_real_roots_of_uhK_neg`.

## Formalization Notes

* **Erratum 1 (`\eqref{K}`, `Hybrid2.tex` l. 368; `README.md#formalization-notes`)**: `1 - 3/4 ν²`
  is a misprint for
  `1 - 1/4 ν²` (at `B₀ = 0`, `(λ + ν)(λ² + νλ + 1)` has quadratic discriminant
  `ν² - 4 = -4(1 - 1/4 ν²)`, matching `depressedCubicRadicand_uh`; fixed in `uhK`).
* **Erratum 2 (`Hybrid2.tex` l. 476; `README.md#formalization-notes`)**: `3 B₀² - ν² + 9 = 0` is a
  misprint for
  `3 B₀² - ν² + 3 = 0` (`uhK₂_eq_zero_iff`); at `(0, √3)`, `uhK = 1/4 > 0` while
  `uhK₁ = uhK₂ = 0` (`uhK_zero_sqrt_three`).
-/

public section

namespace Papers.arxiv_2111_07826

open Filter Matrix Polynomial Topology

/-! ### 1. Characteristic Polynomial and Routh–Hurwitz Stability -/

section CharacteristicPoly

/-- Characteristic cubic `λ³ + 2ν λ² + (1 + B₀² + ν²) λ + ν` of `uhM₂₂ B₀ ν`. -/
noncomputable def uhCubicPoly (B₀ ν : ℝ) : ℝ[X] :=
  X ^ 3 + C (2 * ν) * X ^ 2 + C (1 + B₀ ^ 2 + ν ^ 2) * X + C ν

/-- Definitional expansion of `uhCubicPoly`. -/
theorem uhCubicPoly_def (B₀ ν : ℝ) :
    uhCubicPoly B₀ ν = X ^ 3 + C (2 * ν) * X ^ 2 + C (1 + B₀ ^ 2 + ν ^ 2) * X + C ν := by rfl

/-- Real evaluation `x³ + 2ν x² + (1 + B₀² + ν²) x + ν` of `uhCubicPoly B₀ ν`. -/
noncomputable def uhCubicEval (B₀ ν x : ℝ) : ℝ :=
  x ^ 3 + 2 * ν * x ^ 2 + (1 + B₀ ^ 2 + ν ^ 2) * x + ν

/-- Definitional expansion of `uhCubicEval`. -/
theorem uhCubicEval_def (B₀ ν x : ℝ) :
    uhCubicEval B₀ ν x = x ^ 3 + 2 * ν * x ^ 2 + (1 + B₀ ^ 2 + ν ^ 2) * x + ν := by rfl

@[simp, grind =] theorem uhCubicEval_zero (B₀ ν : ℝ) : uhCubicEval B₀ ν 0 = ν := by
  simp [uhCubicEval_def]

@[simp, grind =] theorem eval_uhCubicPoly (B₀ ν x : ℝ) :
    (uhCubicPoly B₀ ν).eval x = uhCubicEval B₀ ν x := by simp [uhCubicPoly_def, uhCubicEval_def]

/-- Algebra evaluation `aeval z (uhCubicPoly B₀ ν)` over any `ℝ`-algebra `S`. -/
theorem aeval_uhCubicPoly {S : Type*} [Ring S] [Algebra ℝ S] (B₀ ν : ℝ) (z : S) :
    aeval z (uhCubicPoly B₀ ν) = z ^ 3 + algebraMap ℝ S (2 * ν) * z ^ 2 +
      algebraMap ℝ S (1 + B₀ ^ 2 + ν ^ 2) * z + algebraMap ℝ S ν := by
  simp only [uhCubicPoly_def, map_add, map_mul, map_pow, aeval_X, aeval_C]

/-- Characteristic polynomial of `uhM₂₂ B₀ ν`. -/
theorem uhM₂₂_charpoly (B₀ ν : ℝ) : (uhM₂₂ B₀ ν).charpoly = uhCubicPoly B₀ ν := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three, uhCubicPoly_def]
  simp only [uhM₂₂_apply, sub_eq_add_neg, ← neg_mul, ← C_neg]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
    (congrArg (· * X ^ 2) (congrArg C (by ring))))
    (congrArg (· * X) (congrArg C (by ring)))) (congrArg C (by ring))

/-- Characteristic polynomial of `uhM B₀ ν`: `X * uhCubicPoly B₀ ν`. -/
theorem uhM_charpoly (B₀ ν : ℝ) : (uhM B₀ ν).charpoly = X * uhCubicPoly B₀ ν := by
  rw [uhM_def, show uhM₂₁ = (0 : Matrix (Fin 3) (Fin 1) ℝ) from uhM₂₁_def,
    Matrix.charpoly_fromBlocks_zero₂₁, uhM₁₁_def, uhM₂₂_charpoly, Matrix.charpoly,
    Matrix.det_fin_one]
  simp

/-- Eigenvalue characterization for `(uhM B₀ ν).charpoly` (``). -/
theorem aeval_uhM_charpoly_iff (B₀ ν : ℝ) (z : ℂ) :
    aeval z (uhM B₀ ν).charpoly = 0 ↔ z = 0 ∨ aeval z (uhCubicPoly B₀ ν) = 0 := by
  rw [uhM_charpoly, map_mul, aeval_X, mul_eq_zero]

/-- Complex eigenvalue characterization for `(uhM B₀ ν).map (algebraMap ℝ ℂ)` (``):
`z` has a nonzero complex eigenvector if and only if `z = 0` or `z` is a root of `uhCubicPoly`. -/
theorem isEigenvalue_uhM_complex_iff (B₀ ν : ℝ) (z : ℂ) :
    (∃ v : Fin 1 ⊕ Fin 3 → ℂ, v ≠ 0 ∧
      (uhM B₀ ν).map (algebraMap ℝ ℂ) *ᵥ v = z • v) ↔
      z = 0 ∨ aeval z (uhCubicPoly B₀ ν) = 0 := by
  have haeval : aeval z (uhM B₀ ν).charpoly =
      ((uhM B₀ ν).map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [← aeval_uhM_charpoly_iff, haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]

/-- `0` is an eigenvalue of `(uhM B₀ ν).map (algebraMap ℝ ℂ)` (``: `λ₁ = 0`), witnessed
by `[1; 0; 0; 0]`. -/
theorem hasEigenvalue_uhM_zero (B₀ ν : ℝ) :
    ∃ v : Fin 1 ⊕ Fin 3 → ℂ, v ≠ 0 ∧
      (uhM B₀ ν).map (algebraMap ℝ ℂ) *ᵥ v = (0 : ℂ) • v := by
  refine ⟨fun i ↦ match i with | Sum.inl 0 => 1 | Sum.inr _ => 0, ?_, ?_⟩
  · intro h0; have h1 := congrFun h0 (Sum.inl 0); simp at h1
  · ext i; rcases i with i | i <;> fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, uhM_apply, uhM₁₁_apply, uhM₁₂_apply, uhM₂₁_apply,
        uhM₂₂_apply]

/-- For `0 < ν`, `uhM₂₂ B₀ ν` is Hurwitz stable (``). -/
theorem isHurwitzStable_uhM₂₂ {B₀ ν : ℝ} (hν : 0 < ν) : (uhM₂₂ B₀ ν).IsHurwitzStable := by
  refine Matrix.isHurwitzStable_fin_three_of_routhHurwitz (uhM₂₂_charpoly B₀ ν)
    (by linarith) (by positivity) hν ?_
  nlinarith [sq_nonneg B₀, sq_nonneg ν]

/-- For `0 < ν`, every complex root of `uhCubicPoly B₀ ν` lies in the open left half-plane. -/
theorem re_lt_zero_of_uhCubicPoly_root {B₀ ν : ℝ} (hν : 0 < ν) {z : ℂ}
    (hz : aeval z (uhCubicPoly B₀ ν) = 0) : z.re < 0 := by
  have hstab := (Matrix.isHurwitzStable_iff (M := uhM₂₂ B₀ ν)).mp (isHurwitzStable_uhM₂₂ hν) z
  rw [uhM₂₂_charpoly] at hstab; exact hstab hz

/-- For `0 < ν`, every nonzero complex root of `(uhM B₀ ν).charpoly` has strictly negative real
part (``). -/
theorem re_lt_zero_of_uhM_charpoly_root_ne_zero {B₀ ν : ℝ} (hν : 0 < ν) {z : ℂ}
    (hz : aeval z (uhM B₀ ν).charpoly = 0) (hne : z ≠ 0) : z.re < 0 :=
  re_lt_zero_of_uhCubicPoly_root hν (((aeval_uhM_charpoly_iff B₀ ν z).mp hz).resolve_left hne)

/-- For `0 < ν`, every complex root of `(uhM B₀ ν).charpoly` is either `0` or lies in the open
left half-plane (``). -/
theorem aeval_uhM_charpoly_re_lt_zero {B₀ ν : ℝ} (hν : 0 < ν) {z : ℂ}
    (hz : aeval z (uhM B₀ ν).charpoly = 0) : z = 0 ∨ z.re < 0 :=
  ((aeval_uhM_charpoly_iff B₀ ν z).mp hz).imp_right (re_lt_zero_of_uhCubicPoly_root hν)

/-- Vector ODE `e'(θ) = uhM₂₂ B₀ ν *ᵥ e θ` for the `Fin 3 → ℝ` view of `uhCharState`. -/
theorem uhCharState_vec_hasDerivAt (B₀ ν v₁₀ v₂₀ e₀ : ℝ) :
    let e : ℝ → Fin 3 → ℝ := fun τ i ↦ match i with
      | 0 => (uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).1
      | 1 => (uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).2.1
      | 2 => (uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).2.2
    ∀ θ : ℝ, HasDerivAt e (uhM₂₂ B₀ ν *ᵥ e θ) θ := by
  intro e θ; obtain ⟨h1, h2, h3⟩ := hasDerivAt_uhCharState B₀ ν v₁₀ v₂₀ e₀ θ
  refine hasDerivAt_pi.2 fun i ↦ ?_; fin_cases i
  · exact h1.congr_deriv (by
      simp [e, Matrix.mulVec, dotProduct, Fin.sum_univ_three, uhM₂₂_apply]; ring)
  · exact h2.congr_deriv (by
      simp [e, Matrix.mulVec, dotProduct, Fin.sum_univ_three, uhM₂₂_apply]; ring)
  · exact h3.congr_deriv (by simp [e, Matrix.mulVec, dotProduct, Fin.sum_univ_three, uhM₂₂_apply])

/-- Uniform exponential decay along characteristic trajectories for `0 < ν`. -/
theorem exists_exp_decay_uhCharState {B₀ ν : ℝ} (hν : 0 < ν) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ v₁₀ v₂₀ e₀ θ : ℝ, 0 ≤ θ →
      ‖uhCharState B₀ ν v₁₀ v₂₀ e₀ θ‖ ≤ K * Real.exp (-α * θ) * ‖(v₁₀, v₂₀, e₀)‖ := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := (isHurwitzStable_uhM₂₂ hν).exists_exp_decay
  refine ⟨K, α, hK, hα, fun v₁₀ v₂₀ e₀ θ hθ ↦ ?_⟩
  let e : ℝ → Fin 3 → ℝ := fun τ i ↦ match i with
    | 0 => (uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).1
    | 1 => (uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).2.1
    | 2 => (uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).2.2
  have h1 : ‖uhCharState B₀ ν v₁₀ v₂₀ e₀ θ‖ ≤ ‖e θ‖ := by
    simp only [Prod.norm_def]
    exact max_le (norm_le_pi_norm (e θ) 0)
      (max_le (norm_le_pi_norm (e θ) 1) (norm_le_pi_norm (e θ) 2))
  have h0 : ‖e 0‖ ≤ ‖(v₁₀, v₂₀, e₀)‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by fin_cases i <;> simp [e, Prod.norm_def]
  exact h1.trans ((hdecay θ hθ e (uhCharState_vec_hasDerivAt B₀ ν v₁₀ v₂₀ e₀)).trans
    (mul_le_mul_of_nonneg_left h0 (mul_nonneg hK.le (Real.exp_pos _).le)))

/-- Asymptotic convergence `uhCharState → (0, 0, 0)` as `θ → +∞` for `0 < ν`. -/
theorem tendsto_uhCharState_atTop_zero {B₀ ν : ℝ} (hν : 0 < ν) (v₁₀ v₂₀ e₀ : ℝ) :
    Tendsto (uhCharState B₀ ν v₁₀ v₂₀ e₀) atTop (𝓝 (0, 0, 0)) := by
  have hpi := tendsto_pi_nhds.1 ((isHurwitzStable_uhM₂₂ hν).tendsto_atTop_zero
    (uhCharState_vec_hasDerivAt B₀ ν v₁₀ v₂₀ e₀))
  change Tendsto (fun τ ↦ ((uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).1,
    (uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).2.1, (uhCharState B₀ ν v₁₀ v₂₀ e₀ τ).2.2)) atTop (𝓝 (0, 0, 0))
  rw [nhds_prod_eq, nhds_prod_eq]
  exact Tendsto.prodMk (by simpa using hpi 0)
    (Tendsto.prodMk (by simpa using hpi 1) (by simpa using hpi 2))

/-- Asymptotic stabilization `uhQ θ → 1 - s₀` as `θ → +∞` for `0 < ν`. -/
theorem tendsto_uhQ_atTop {B₀ ν : ℝ} (hν : 0 < ν) (q₁₀ q₂₀ s₀ : ℝ) :
    Tendsto (uhQ B₀ ν q₁₀ q₂₀ s₀) atTop (𝓝 (1 - s₀)) := by
  rw [show uhQ B₀ ν q₁₀ q₂₀ s₀ = fun θ ↦ 1 + (uhCharState B₀ ν q₁₀ q₂₀ s₀ θ).2.2 - s₀ from
    funext fun θ ↦ uhQ_eq_one_add_charState_sub B₀ ν q₁₀ q₂₀ s₀ θ]
  have hc : Tendsto (fun θ ↦ (uhCharState B₀ ν q₁₀ q₂₀ s₀ θ).2.2) atTop (𝓝 0) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp
      (tendsto_uhCharState_atTop_zero hν q₁₀ q₂₀ s₀)
  simpa using (tendsto_const_nhds.add hc).sub_const s₀

end CharacteristicPoly

/-! ### 2. Discriminant `K`, Depressed Cubic, and Cardano Formulas -/

section DiscriminantCardano

/-- Discriminant `K(B₀, ν)` (with `1 - 1/4 ν²` constant-in-`B₀` term). -/
noncomputable def uhK (B₀ ν : ℝ) : ℝ :=
  B₀ ^ 6 + (2 * ν ^ 2 + 3) * B₀ ^ 4 + (ν ^ 4 - 5 * ν ^ 2 + 3) * B₀ ^ 2 + (1 - 1 / 4 * ν ^ 2)

/-- Definitional expansion of `uhK`. -/
theorem uhK_def (B₀ ν : ℝ) : uhK B₀ ν = B₀ ^ 6 + (2 * ν ^ 2 + 3) * B₀ ^ 4 +
    (ν ^ 4 - 5 * ν ^ 2 + 3) * B₀ ^ 2 + (1 - 1 / 4 * ν ^ 2) := by rfl

@[simp, grind =] theorem uhK_zero_left (ν : ℝ) : uhK 0 ν = 1 - 1 / 4 * ν ^ 2 := by simp [uhK_def]
@[simp, grind =] theorem uhK_zero_right (B₀ : ℝ) : uhK B₀ 0 = (1 + B₀ ^ 2) ^ 3 := by
  simp [uhK_def]; ring
@[simp, grind =] theorem uhK_neg_left (B₀ ν : ℝ) : uhK (-B₀) ν = uhK B₀ ν := by
  rw [uhK_def, uhK_def]; ring
@[simp, grind =] theorem uhK_neg_right (B₀ ν : ℝ) : uhK B₀ (-ν) = uhK B₀ ν := by
  rw [uhK_def, uhK_def]; ring

/-- Biquadratic rearrangement of `uhK` in `ν²`. -/
theorem uhK_eq_biquadratic (B₀ ν : ℝ) :
    uhK B₀ ν = B₀ ^ 2 * ν ^ 4 + (2 * B₀ ^ 4 - 5 * B₀ ^ 2 - 1 / 4) * ν ^ 2 + (1 + B₀ ^ 2) ^ 3 := by
  rw [uhK_def]; ring

/-- Depressed cubic linear coefficient `p(B₀, ν) = 1 + B₀² - ν² / 3`. -/
noncomputable def uhDepP (B₀ ν : ℝ) : ℝ := 1 + B₀ ^ 2 - ν ^ 2 / 3

/-- Definitional expansion of `uhDepP`. -/
theorem uhDepP_def (B₀ ν : ℝ) : uhDepP B₀ ν = 1 + B₀ ^ 2 - ν ^ 2 / 3 := by rfl
@[simp, grind =] theorem uhDepP_zero_right (B₀ : ℝ) : uhDepP B₀ 0 = 1 + B₀ ^ 2 := by
  simp [uhDepP_def]

/-- Depressed cubic constant term `q(B₀, ν) = -(2ν³ + 18 B₀² ν - 9ν) / 27`. -/
noncomputable def uhDepQ (B₀ ν : ℝ) : ℝ := -(2 * ν ^ 3 + 18 * B₀ ^ 2 * ν - 9 * ν) / 27

/-- Definitional expansion of `uhDepQ`. -/
theorem uhDepQ_def (B₀ ν : ℝ) :
    uhDepQ B₀ ν = -(2 * ν ^ 3 + 18 * B₀ ^ 2 * ν - 9 * ν) / 27 := by rfl
@[simp, grind =] theorem uhDepQ_zero_right (B₀ : ℝ) : uhDepQ B₀ 0 = 0 := by simp [uhDepQ_def]

/-- Depression shift identity under `λ = x - 2ν / 3`. -/
theorem uhCubicEval_sub_two_thirds_nu (B₀ ν x : ℝ) :
    uhCubicEval B₀ ν (x - 2 * ν / 3) = Real.depressedCubic (uhDepP B₀ ν) (uhDepQ B₀ ν) x := by
  rw [uhCubicEval_def, Real.depressedCubic_def, uhDepP_def, uhDepQ_def]; ring

/-- Cardano radicand `q² / 4 + p³ / 27` equals `uhK B₀ ν / 27`. -/
theorem depressedCubicRadicand_uh (B₀ ν : ℝ) :
    Real.depressedCubicRadicand (uhDepP B₀ ν) (uhDepQ B₀ ν) = uhK B₀ ν / 27 := by
  rw [Real.depressedCubicRadicand_def, uhDepP_def, uhDepQ_def, uhK_def]; ring

/-- Depressed cubic discriminant `-(4p³ + 27q²)` equals `-4 * uhK B₀ ν`. -/
theorem depressedCubicDiscriminant_uh (B₀ ν : ℝ) :
    Real.depressedCubicDiscriminant (uhDepP B₀ ν) (uhDepQ B₀ ν) = -4 * uhK B₀ ν := by
  rw [Real.depressedCubicDiscriminant_def, uhDepP_def, uhDepQ_def, uhK_def]; ring

/-- Cardano outer radical `K₁(B₀, ν)` via `Real.signedCbrt`. -/
noncomputable def uhK₁ (B₀ ν : ℝ) : ℝ :=
  Real.signedCbrt (8 * ν ^ 3 + 36 * (2 * B₀ ^ 2 - 1) * ν + 24 * Real.sqrt (3 * uhK B₀ ν))

/-- Definitional expansion of `uhK₁`. -/
theorem uhK₁_def (B₀ ν : ℝ) : uhK₁ B₀ ν = Real.signedCbrt
    (8 * ν ^ 3 + 36 * (2 * B₀ ^ 2 - 1) * ν + 24 * Real.sqrt (3 * uhK B₀ ν)) := by rfl

/-- Cardano parameter `K₂(B₀, ν) = (3 + 3 B₀² - ν²) / 9`. -/
noncomputable def uhK₂ (B₀ ν : ℝ) : ℝ := (3 + 3 * B₀ ^ 2 - ν ^ 2) / 9

/-- Definitional expansion of `uhK₂`. -/
theorem uhK₂_def (B₀ ν : ℝ) : uhK₂ B₀ ν = (3 + 3 * B₀ ^ 2 - ν ^ 2) / 9 := by rfl

/-- Exact vanishing locus of `uhK₂`: `3 B₀² - ν² + 3 = 0`. -/
theorem uhK₂_eq_zero_iff (B₀ ν : ℝ) : uhK₂ B₀ ν = 0 ↔ 3 * B₀ ^ 2 - ν ^ 2 + 3 = 0 := by
  rw [uhK₂_def]; constructor <;> intro h <;> linarith

/-- Proportionality `uhDepP B₀ ν = 3 * uhK₂ B₀ ν`. -/
theorem uhDepP_eq_three_mul_uhK₂ (B₀ ν : ℝ) : uhDepP B₀ ν = 3 * uhK₂ B₀ ν := by
  rw [uhDepP_def, uhK₂_def]; ring

/-- Identification of `uhK₁ B₀ ν / 6` with the first Cardano cube-root term. -/
theorem uhK₁_div_six_eq (B₀ ν : ℝ) : uhK₁ B₀ ν / 6 = Real.signedCbrt (-(uhDepQ B₀ ν) / 2 +
    Real.sqrt (Real.depressedCubicRadicand (uhDepP B₀ ν) (uhDepQ B₀ ν))) := by
  have h6 : (6 : ℝ) = Real.signedCbrt 216 := by
    rw [show (216 : ℝ) = 6 ^ 3 by norm_num, Real.signedCbrt_cube]
  rw [uhK₁_def, h6, ← Real.signedCbrt_div, depressedCubicRadicand_uh]; congr 1
  have h81 : Real.sqrt ((81 : ℝ)⁻¹ * (3 * uhK B₀ ν)) = (1 / 9) * Real.sqrt (3 * uhK B₀ ν) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_inv, show (81 : ℝ) = 9 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  rw [show uhK B₀ ν / 27 = (81 : ℝ)⁻¹ * (3 * uhK B₀ ν) by ring, h81, uhDepQ_def]; ring

/-- Canonical real root `uhRealRoot B₀ ν` (`λ₂`) of `uhCubicPoly B₀ ν`. -/
noncomputable def uhRealRoot (B₀ ν : ℝ) : ℝ :=
  if 0 ≤ uhK B₀ ν then Real.cardanoRoot (uhDepP B₀ ν) (uhDepQ B₀ ν) - 2 * ν / 3
  else sSup {r : ℝ | uhCubicEval B₀ ν r = 0}

/-- Definitional expansion of `uhRealRoot`. -/
theorem uhRealRoot_def (B₀ ν : ℝ) : uhRealRoot B₀ ν = if 0 ≤ uhK B₀ ν then
    Real.cardanoRoot (uhDepP B₀ ν) (uhDepQ B₀ ν) - 2 * ν / 3
    else sSup {r : ℝ | uhCubicEval B₀ ν r = 0} := by rfl

/-- The real root set `{r : ℝ | uhCubicEval B₀ ν r = 0}` is bounded above. -/
theorem bddAbove_uhCubicEval_zero (B₀ ν : ℝ) :
    BddAbove {r : ℝ | uhCubicEval B₀ ν r = 0} := by
  refine ⟨max 1 (2 * |ν| + (1 + B₀ ^ 2 + ν ^ 2) + |ν|), fun r hr ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hr1 : 1 < r := lt_of_le_of_lt (le_max_left _ _) hlt
  have hM : 2 * |ν| + (1 + B₀ ^ 2 + ν ^ 2) + |ν| < r := lt_of_le_of_lt (le_max_right _ _) hlt
  have h0 : r ^ 3 + 2 * ν * r ^ 2 + (1 + B₀ ^ 2 + ν ^ 2) * r + ν = 0 := by
    simpa [uhCubicEval_def] using hr
  have ha1 : -2 * ν * r ^ 2 ≤ 2 * |ν| * r ^ 2 := by
    have := neg_le_abs (2 * ν * r ^ 2)
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg r)] at this; linarith
  nlinarith [show 0 ≤ 1 + B₀ ^ 2 + ν ^ 2 by positivity, neg_le_abs ν, abs_nonneg ν,
    sq_pos_of_pos (by linarith : 0 < r)]

/-- Unconditionally, `uhRealRoot B₀ ν` is a real root of `uhCubicEval B₀ ν`. -/
@[simp, grind =] theorem uhCubicEval_uhRealRoot (B₀ ν : ℝ) :
    uhCubicEval B₀ ν (uhRealRoot B₀ ν) = 0 := by
  rw [uhRealRoot_def]; split_ifs with hK
  · rw [uhCubicEval_sub_two_thirds_nu]
    exact Real.depressedCubic_cardanoRoot (by rw [depressedCubicDiscriminant_uh]; linarith)
  · have hcont : Continuous (fun r : ℝ ↦ uhCubicEval B₀ ν r) := by
      simp only [uhCubicEval_def]; fun_prop
    obtain ⟨r₀, hr₀⟩ := Polynomial.exists_real_root_of_cubic (2 * ν) (1 + B₀ ^ 2 + ν ^ 2) ν
    exact (isClosed_eq hcont continuous_const).csSup_mem
      ⟨r₀, show uhCubicEval B₀ ν r₀ = 0 by rw [uhCubicEval_def]; exact hr₀⟩
      (bddAbove_uhCubicEval_zero B₀ ν)

/-- `uhRealRoot B₀ ν` is a polynomial root of `uhCubicPoly B₀ ν`. -/
theorem isRoot_uhCubicPoly_uhRealRoot (B₀ ν : ℝ) :
    (uhCubicPoly B₀ ν).IsRoot (uhRealRoot B₀ ν) := by
  rw [Polynomial.IsRoot.def, eval_uhCubicPoly]; exact uhCubicEval_uhRealRoot B₀ ν

@[simp, grind =] theorem aeval_uhCubicPoly_uhRealRoot (B₀ ν : ℝ) :
    aeval (uhRealRoot B₀ ν : ℂ) (uhCubicPoly B₀ ν) = 0 := by
  have hcast : aeval (algebraMap ℝ ℂ (uhRealRoot B₀ ν)) (uhCubicPoly B₀ ν) =
      algebraMap ℝ ℂ ((uhCubicPoly B₀ ν).eval (uhRealRoot B₀ ν)) := by
    rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id]
  change aeval (algebraMap ℝ ℂ (uhRealRoot B₀ ν)) (uhCubicPoly B₀ ν) = 0
  rw [hcast, (isRoot_uhCubicPoly_uhRealRoot B₀ ν).eq_zero, map_zero]

/-- Algebraic equation `r * ((r + ν)² + 1 + B₀²) = -ν` satisfied by `r = uhRealRoot B₀ ν`. -/
theorem uhRealRoot_eq_neg_div_add_err (B₀ ν : ℝ) :
    uhRealRoot B₀ ν * ((uhRealRoot B₀ ν + ν) ^ 2 + 1 + B₀ ^ 2) = -ν := by
  have hr := uhCubicEval_uhRealRoot B₀ ν; rw [uhCubicEval_def] at hr; linarith

private lemma uhCardano_uv {B₀ ν : ℝ} (hK : 0 ≤ uhK B₀ ν) (hK₁ : uhK₁ B₀ ν ≠ 0) :
    let s := Real.sqrt (Real.depressedCubicRadicand (uhDepP B₀ ν) (uhDepQ B₀ ν))
    let u := Real.signedCbrt (-(uhDepQ B₀ ν) / 2 + s)
    let v := Real.signedCbrt (-(uhDepQ B₀ ν) / 2 - s)
    u = uhK₁ B₀ ν / 6 ∧ v = -6 * uhK₂ B₀ ν / uhK₁ B₀ ν ∧
      u * v = -uhK₂ B₀ ν ∧ v ≤ u ∧ uhRealRoot B₀ ν = u + v - 2 * ν / 3 := by
  dsimp only
  set s := Real.sqrt (Real.depressedCubicRadicand (uhDepP B₀ ν) (uhDepQ B₀ ν))
  set u := Real.signedCbrt (-(uhDepQ B₀ ν) / 2 + s)
  set v := Real.signedCbrt (-(uhDepQ B₀ ν) / 2 - s)
  have hu : u = uhK₁ B₀ ν / 6 := (uhK₁_div_six_eq B₀ ν).symm
  have hs2 : s ^ 2 = Real.depressedCubicRadicand (uhDepP B₀ ν) (uhDepQ B₀ ν) :=
    Real.sq_sqrt (by rw [depressedCubicRadicand_uh]; positivity)
  have hp : (-(uhDepQ B₀ ν) / 2 + s) * (-(uhDepQ B₀ ν) / 2 - s) = (-(uhDepP B₀ ν) / 3) ^ 3 := by
    rw [show (-(uhDepQ B₀ ν) / 2 + s) * (-(uhDepQ B₀ ν) / 2 - s) =
      (uhDepQ B₀ ν) ^ 2 / 4 - s ^ 2 by ring, hs2, Real.depressedCubicRadicand_def]; ring
  have huv : u * v = -uhK₂ B₀ ν := by
    rw [← Real.signedCbrt_mul, hp, Real.signedCbrt_cube, uhDepP_eq_three_mul_uhK₂]; ring
  have hv : v = -6 * uhK₂ B₀ ν / uhK₁ B₀ ν := by
    have hu_ne : uhK₁ B₀ ν / 6 ≠ 0 := div_ne_zero hK₁ (by norm_num)
    rw [eq_div_of_mul_eq (by rwa [hu]) (by linarith [huv] : v * u = -uhK₂ B₀ ν), hu]
    field_simp [hK₁]
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hvu_le : v ≤ u := Real.strictMono_signedCbrt.monotone (by linarith)
  have hr : uhRealRoot B₀ ν = u + v - 2 * ν / 3 := by
    rw [uhRealRoot_def, ite_eq_left hK, Real.cardanoRoot_def]
  exact ⟨hu, hv, huv, hvu_le, hr⟩

/-- Explicit `K₁, K₂` ratio form whenever `0 ≤ uhK B₀ ν` and `uhK₁ B₀ ν ≠ 0`. -/
theorem uhRealRoot_eq_uhK₁_sub {B₀ ν : ℝ} (hK : 0 ≤ uhK B₀ ν) (hK₁ : uhK₁ B₀ ν ≠ 0) :
    uhRealRoot B₀ ν = uhK₁ B₀ ν / 6 - 6 * uhK₂ B₀ ν / uhK₁ B₀ ν - 2 * ν / 3 := by
  obtain ⟨hu, hv, _, _, hr⟩ := uhCardano_uv hK hK₁
  rw [hr, hu, hv]; ring

/-- Removable-singularity witness at `(B₀ = 0, ν = √3)`: `uhK = 1/4`, `uhK₁ = 0`, `uhK₂ = 0`,
and `uhRealRoot 0 √3 = -√3`. -/
theorem uhK_zero_sqrt_three :
    uhK 0 (Real.sqrt 3) = 1 / 4 ∧ uhK₁ 0 (Real.sqrt 3) = 0 ∧
      uhK₂ 0 (Real.sqrt 3) = 0 ∧ uhRealRoot 0 (Real.sqrt 3) = -Real.sqrt 3 := by
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq, mul_comm]
  have hK : uhK 0 (Real.sqrt 3) = 1 / 4 := by rw [uhK_zero_left, hsq]; norm_num
  have hK₁ : uhK₁ 0 (Real.sqrt 3) = 0 := by
    rw [uhK₁_def, hK, h3, show (3 : ℝ) * (1 / 4) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show 8 * (3 * Real.sqrt 3) + 36 * (2 * (0 : ℝ) ^ 2 - 1) * Real.sqrt 3 +
        24 * (Real.sqrt 3 / 2) = 0 by ring, Real.signedCbrt_zero]
  have hroot : uhRealRoot 0 (Real.sqrt 3) = -Real.sqrt 3 := by
    rw [uhRealRoot_def, ite_eq_left (by linarith [hK])]
    have hp : uhDepP 0 (Real.sqrt 3) = 0 := by rw [uhDepP_def, hsq]; norm_num
    have hcard : Real.depressedCubic (uhDepP 0 (Real.sqrt 3)) (uhDepQ 0 (Real.sqrt 3))
        (-Real.sqrt 3 / 3) = 0 := by
      rw [Real.depressedCubic_def, hp, uhDepQ_def, zero_mul, add_zero,
        show (-Real.sqrt 3 / 3) ^ 3 = -(Real.sqrt 3) ^ 3 / 27 by ring, h3]
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero]; ring
    rw [← (Real.depressedCubic_eq_zero_iff_eq_cardanoRoot hp.ge _ _).mp hcard]; ring
  exact ⟨hK, hK₁, by rw [uhK₂_def, hsq]; norm_num, hroot⟩

end DiscriminantCardano

/-! ### 3. Complex Roots, Cardano Formulas, and Spectral Dichotomy -/

section SpectralDichotomy

/-- Second root `λ₃(B₀, ν)` of `uhCubicPoly B₀ ν`. -/
noncomputable def uhComplexPlus (B₀ ν : ℝ) : ℂ :=
  let r := uhRealRoot B₀ ν; let b := 2 * ν + r; let c := 1 + B₀ ^ 2 + ν ^ 2 + r * b
  if b ^ 2 < 4 * c then ⟨-b / 2, Real.sqrt (4 * c - b ^ 2) / 2⟩
  else ⟨(-b - Real.sqrt (b ^ 2 - 4 * c)) / 2, 0⟩

/-- Definitional expansion of `uhComplexPlus`. -/
theorem uhComplexPlus_def (B₀ ν : ℝ) : uhComplexPlus B₀ ν =
    let r := uhRealRoot B₀ ν; let b := 2 * ν + r; let c := 1 + B₀ ^ 2 + ν ^ 2 + r * b
    if b ^ 2 < 4 * c then ⟨-b / 2, Real.sqrt (4 * c - b ^ 2) / 2⟩
    else ⟨(-b - Real.sqrt (b ^ 2 - 4 * c)) / 2, 0⟩ := by rfl

/-- Third root `λ₄(B₀, ν)` of `uhCubicPoly B₀ ν`. -/
noncomputable def uhComplexMinus (B₀ ν : ℝ) : ℂ :=
  let r := uhRealRoot B₀ ν; let b := 2 * ν + r; let c := 1 + B₀ ^ 2 + ν ^ 2 + r * b
  if b ^ 2 < 4 * c then ⟨-b / 2, -Real.sqrt (4 * c - b ^ 2) / 2⟩
  else ⟨(-b + Real.sqrt (b ^ 2 - 4 * c)) / 2, 0⟩

/-- Definitional expansion of `uhComplexMinus`. -/
theorem uhComplexMinus_def (B₀ ν : ℝ) : uhComplexMinus B₀ ν =
    let r := uhRealRoot B₀ ν; let b := 2 * ν + r; let c := 1 + B₀ ^ 2 + ν ^ 2 + r * b
    if b ^ 2 < 4 * c then ⟨-b / 2, -Real.sqrt (4 * c - b ^ 2) / 2⟩
    else ⟨(-b + Real.sqrt (b ^ 2 - 4 * c)) / 2, 0⟩ := by rfl

/-- Sign-aligned oscillatory branch: `uhComplexPlus B₀ ν` for `0 ≤ B₀` and `star` for `B₀ < 0`. -/
noncomputable def uhOscBranch (B₀ ν : ℝ) : ℂ :=
  if 0 ≤ B₀ then uhComplexPlus B₀ ν else star (uhComplexPlus B₀ ν)

/-- Definitional expansion of `uhOscBranch`. -/
theorem uhOscBranch_def (B₀ ν : ℝ) :
    uhOscBranch B₀ ν = if 0 ≤ B₀ then uhComplexPlus B₀ ν else star (uhComplexPlus B₀ ν) := by rfl

/-- For `0 ≤ B₀`, `uhOscBranch B₀ ν` equals `uhComplexPlus B₀ ν`. -/
theorem uhOscBranch_of_nonneg {B₀ : ℝ} (hB₀ : 0 ≤ B₀) (ν : ℝ) :
    uhOscBranch B₀ ν = uhComplexPlus B₀ ν :=
  ite_eq_left hB₀

/-- For `B₀ < 0`, `uhOscBranch B₀ ν` equals `star (uhComplexPlus B₀ ν)`. -/
theorem uhOscBranch_of_neg {B₀ : ℝ} (hB₀ : B₀ < 0) (ν : ℝ) :
    uhOscBranch B₀ ν = star (uhComplexPlus B₀ ν) :=
  ite_eq_right (not_le_of_gt hB₀)

/-- Explicit conjugate-pair formula for `uhComplexPlus B₀ ν` when `b² < 4c`. -/
theorem uhComplexPlus_of_lt {B₀ ν : ℝ} (h : (2 * ν + uhRealRoot B₀ ν) ^ 2 <
    4 * (1 + B₀ ^ 2 + ν ^ 2 + uhRealRoot B₀ ν * (2 * ν + uhRealRoot B₀ ν))) :
    uhComplexPlus B₀ ν = ⟨-(2 * ν + uhRealRoot B₀ ν) / 2, Real.sqrt (4 * (1 + B₀ ^ 2 + ν ^ 2 +
      uhRealRoot B₀ ν * (2 * ν + uhRealRoot B₀ ν)) - (2 * ν + uhRealRoot B₀ ν) ^ 2) / 2⟩ := by
  rw [uhComplexPlus_def]; exact ite_eq_left h

/-- Explicit real-root formula for `uhComplexPlus B₀ ν` when `4c ≤ b²`. -/
theorem uhComplexPlus_of_ge {B₀ ν : ℝ} (h : 4 * (1 + B₀ ^ 2 + ν ^ 2 +
    uhRealRoot B₀ ν * (2 * ν + uhRealRoot B₀ ν)) ≤ (2 * ν + uhRealRoot B₀ ν) ^ 2) :
    uhComplexPlus B₀ ν = ⟨(-(2 * ν + uhRealRoot B₀ ν) - Real.sqrt ((2 * ν +
      uhRealRoot B₀ ν) ^ 2 - 4 * (1 + B₀ ^ 2 + ν ^ 2 +
      uhRealRoot B₀ ν * (2 * ν + uhRealRoot B₀ ν)))) / 2, 0⟩ := by
  rw [uhComplexPlus_def]; exact ite_eq_right (not_lt.mpr h)

/-- Explicit conjugate-pair formula for `uhComplexMinus B₀ ν` when `b² < 4c`. -/
theorem uhComplexMinus_of_lt {B₀ ν : ℝ} (h : (2 * ν + uhRealRoot B₀ ν) ^ 2 <
    4 * (1 + B₀ ^ 2 + ν ^ 2 + uhRealRoot B₀ ν * (2 * ν + uhRealRoot B₀ ν))) :
    uhComplexMinus B₀ ν = ⟨-(2 * ν + uhRealRoot B₀ ν) / 2, -Real.sqrt (4 * (1 + B₀ ^ 2 + ν ^ 2 +
      uhRealRoot B₀ ν * (2 * ν + uhRealRoot B₀ ν)) - (2 * ν + uhRealRoot B₀ ν) ^ 2) / 2⟩ := by
  rw [uhComplexMinus_def]; exact ite_eq_left h

/-- Explicit real-root formula for `uhComplexMinus B₀ ν` when `4c ≤ b²`. -/
theorem uhComplexMinus_of_ge {B₀ ν : ℝ} (h : 4 * (1 + B₀ ^ 2 + ν ^ 2 +
    uhRealRoot B₀ ν * (2 * ν + uhRealRoot B₀ ν)) ≤ (2 * ν + uhRealRoot B₀ ν) ^ 2) :
    uhComplexMinus B₀ ν = ⟨(-(2 * ν + uhRealRoot B₀ ν) + Real.sqrt ((2 * ν +
      uhRealRoot B₀ ν) ^ 2 - 4 * (1 + B₀ ^ 2 + ν ^ 2 +
      uhRealRoot B₀ ν * (2 * ν + uhRealRoot B₀ ν)))) / 2, 0⟩ := by
  rw [uhComplexMinus_def]; exact ite_eq_right (not_lt.mpr h)

private lemma uhComplex_sum_mul (B₀ ν : ℝ) :
    let r := uhRealRoot B₀ ν; let b := 2 * ν + r; let c := 1 + B₀ ^ 2 + ν ^ 2 + r * b
    uhComplexPlus B₀ ν + uhComplexMinus B₀ ν = ((-b : ℝ) : ℂ) ∧
      uhComplexPlus B₀ ν * uhComplexMinus B₀ ν = ((c : ℝ) : ℂ) := by
  dsimp only; set r := uhRealRoot B₀ ν; set b := 2 * ν + r; set c := 1 + B₀ ^ 2 + ν ^ 2 + r * b
  by_cases h : b ^ 2 < 4 * c
  · rw [uhComplexPlus_of_lt h, uhComplexMinus_of_lt h]
    have hsq : Real.sqrt (4 * c - b ^ 2) ^ 2 = 4 * c - b ^ 2 := Real.sq_sqrt (by linarith)
    constructor <;> apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    · change -b / 2 + -b / 2 = -b; ring
    · change Real.sqrt (4 * c - b ^ 2) / 2 + -Real.sqrt (4 * c - b ^ 2) / 2 = 0; ring
    · change (-b / 2) * (-b / 2) - (Real.sqrt (4 * c - b ^ 2) / 2) *
        (-Real.sqrt (4 * c - b ^ 2) / 2) = c; linear_combination 1 / 4 * hsq
    · change (-b / 2) * (-Real.sqrt (4 * c - b ^ 2) / 2) +
        (Real.sqrt (4 * c - b ^ 2) / 2) * (-b / 2) = 0; ring
  · have hle : 4 * c ≤ b ^ 2 := not_lt.mp h
    rw [uhComplexPlus_of_ge hle, uhComplexMinus_of_ge hle]
    have hsq : Real.sqrt (b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt (by linarith)
    constructor <;> apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      add_zero, mul_zero, zero_mul, sub_zero]
    · change (-b - Real.sqrt (b ^ 2 - 4 * c)) / 2 + (-b + Real.sqrt (b ^ 2 - 4 * c)) / 2 = -b; ring
    · change ((-b - Real.sqrt (b ^ 2 - 4 * c)) / 2) * ((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2) = c
      linear_combination -1 / 4 * hsq

/-- Complete complex linear factorization of `uhCubicPoly B₀ ν` over `ℂ[X]`. -/
theorem uhCubicPoly_map_eq (B₀ ν : ℝ) :
    Polynomial.map (algebraMap ℝ ℂ) (uhCubicPoly B₀ ν) =
      (X - C (uhRealRoot B₀ ν : ℂ)) * (X - C (uhComplexPlus B₀ ν)) *
        (X - C (uhComplexMinus B₀ ν)) := by
  set r := uhRealRoot B₀ ν; set b := 2 * ν + r; set c := 1 + B₀ ^ 2 + ν ^ 2 + r * b
  obtain ⟨hsum, hprod⟩ := uhComplex_sum_mul B₀ ν
  have hquad : X ^ 2 + C (b : ℂ) * X + C (c : ℂ) =
      (X - C (uhComplexPlus B₀ ν)) * (X - C (uhComplexMinus B₀ ν)) := by
    calc X ^ 2 + C (b : ℂ) * X + C (c : ℂ) = X ^ 2 - C (uhComplexPlus B₀ ν +
          uhComplexMinus B₀ ν) * X + C (uhComplexPlus B₀ ν * uhComplexMinus B₀ ν) := by
            rw [hsum, hprod, Complex.ofReal_neg, map_neg]; ring
      _ = (X - C (uhComplexPlus B₀ ν)) * (X - C (uhComplexMinus B₀ ν)) := by
            simp only [map_add, map_mul]; ring
  rw [mul_assoc, ← hquad, uhCubicPoly_def]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Complex.coe_algebraMap]
  have hr : r ^ 3 + 2 * ν * r ^ 2 + (1 + B₀ ^ 2 + ν ^ 2) * r + ν = 0 := by
    simpa [uhCubicEval_def] using uhCubicEval_uhRealRoot B₀ ν
  have hb' : (b : ℂ) - (r : ℂ) = ((2 * ν : ℝ) : ℂ) := by
    exact_mod_cast (by dsimp [b]; ring : b - r = 2 * ν)
  have hc' : (c : ℂ) - (r : ℂ) * (b : ℂ) = ((1 + B₀ ^ 2 + ν ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast (by dsimp [b, c]; ring : c - r * b = 1 + B₀ ^ 2 + ν ^ 2)
  have hrc : -((r : ℂ) * (c : ℂ)) = (ν : ℂ) := by
    exact_mod_cast (by dsimp [b, c]; linear_combination -hr : -(r * c) = ν)
  rw [← hb', ← hc', ← hrc]; simp only [map_sub, map_mul, map_neg]; ring

@[simp, grind =] theorem aeval_uhCubicPoly_uhComplexPlus (B₀ ν : ℝ) :
    aeval (uhComplexPlus B₀ ν) (uhCubicPoly B₀ ν) = 0 := by
  have h := congrArg (Polynomial.eval (uhComplexPlus B₀ ν)) (uhCubicPoly_map_eq B₀ ν)
  rw [Polynomial.eval_map_algebraMap] at h; simpa using h

@[simp, grind =] theorem aeval_uhCubicPoly_uhComplexMinus (B₀ ν : ℝ) :
    aeval (uhComplexMinus B₀ ν) (uhCubicPoly B₀ ν) = 0 := by
  have h := congrArg (Polynomial.eval (uhComplexMinus B₀ ν)) (uhCubicPoly_map_eq B₀ ν)
  rw [Polynomial.eval_map_algebraMap] at h; simpa using h

@[simp, grind =] theorem aeval_uhCubicPoly_uhOscBranch (B₀ ν : ℝ) :
    aeval (uhOscBranch B₀ ν) (uhCubicPoly B₀ ν) = 0 := by
  rw [uhOscBranch_def]; split_ifs
  · exact aeval_uhCubicPoly_uhComplexPlus B₀ ν
  · have hc : aeval (starRingEnd ℂ (uhComplexPlus B₀ ν)) (uhCubicPoly B₀ ν) =
        starRingEnd ℂ (aeval (uhComplexPlus B₀ ν) (uhCubicPoly B₀ ν)) := by
      simp only [aeval_uhCubicPoly, map_add, map_mul, map_pow, Complex.coe_algebraMap,
        Complex.conj_ofReal]
    rw [show star (uhComplexPlus B₀ ν) = starRingEnd ℂ (uhComplexPlus B₀ ν) from rfl, hc,
      aeval_uhCubicPoly_uhComplexPlus, map_zero]

/-- Real evaluation `uhCubicEval B₀ ν x = 0` deduced from `aeval (x : ℂ) (uhCubicPoly B₀ ν) = 0`. -/
theorem uhCubicEval_eq_zero_of_aeval_ofReal {B₀ ν x : ℝ}
    (h : aeval (x : ℂ) (uhCubicPoly B₀ ν) = 0) : uhCubicEval B₀ ν x = 0 := by
  have hcast : aeval (algebraMap ℝ ℂ x) (uhCubicPoly B₀ ν) =
      algebraMap ℝ ℂ ((uhCubicPoly B₀ ν).eval x) := by
    rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id]
  change aeval (algebraMap ℝ ℂ x) (uhCubicPoly B₀ ν) = 0 at h
  rw [hcast, eval_uhCubicPoly] at h; exact Complex.ofReal_eq_zero.mp h

/-- Quadratic-factor discriminant identity linking `4 * uhK B₀ ν` to `4 * c - b ^ 2` along the
deflated quadratic factor at `r = uhRealRoot B₀ ν`. -/
theorem uhK_quad_disc_identity (B₀ ν : ℝ) :
    let r := uhRealRoot B₀ ν; let b := 2 * ν + r; let c := 1 + B₀ ^ 2 + ν ^ 2 + r * b
    let x := r + 2 * ν / 3
    4 * uhK B₀ ν = (4 * c - b ^ 2) * (3 * x ^ 2 + uhDepP B₀ ν) ^ 2 ∧
      r ^ 2 + b * r + c = 3 * x ^ 2 + uhDepP B₀ ν := by
  dsimp only; set r := uhRealRoot B₀ ν; set x := r + 2 * ν / 3
  have hx : Real.depressedCubic (uhDepP B₀ ν) (uhDepQ B₀ ν) x = 0 := by
    rw [← uhCubicEval_sub_two_thirds_nu, show x - 2 * ν / 3 = r by ring]
    exact uhCubicEval_uhRealRoot B₀ ν
  have hq : uhDepQ B₀ ν = -(x ^ 3 + uhDepP B₀ ν * x) := by
    rw [Real.depressedCubic_def] at hx; linarith
  have hdisc : 4 * uhDepP B₀ ν ^ 3 + 27 * uhDepQ B₀ ν ^ 2 = 4 * uhK B₀ ν := by
    have h := depressedCubicDiscriminant_uh B₀ ν
    rw [Real.depressedCubicDiscriminant_def] at h; linarith
  have hcb : 4 * (1 + B₀ ^ 2 + ν ^ 2 + r * (2 * ν + r)) - (2 * ν + r) ^ 2 =
      3 * x ^ 2 + 4 * uhDepP B₀ ν := by rw [uhDepP_def]; dsimp only [x]; ring
  refine ⟨by rw [← hdisc, hq, hcb]; ring, ?_⟩; rw [uhDepP_def]; dsimp only [x]; ring

private lemma four_mul_uhK_eq_of_complex_root {B₀ ν : ℝ} {z : ℂ}
    (hz : aeval z (uhCubicPoly B₀ ν) = 0) (him : z.im ≠ 0) :
    4 * uhK B₀ ν = 4 * z.im ^ 2 * (z.im ^ 2 + 9 * (z.re + 2 * ν / 3) ^ 2) ^ 2 := by
  set α := z.re + 2 * ν / 3; set β := z.im; set w : ℂ := ⟨α, β⟩
  have hw0 : w ^ 3 + (uhDepP B₀ ν : ℂ) * w + (uhDepQ B₀ ν : ℂ) = 0 := by
    rw [aeval_uhCubicPoly] at hz
    have hpoly : z ^ 3 + algebraMap ℝ ℂ (2 * ν) * z ^ 2 +
        algebraMap ℝ ℂ (1 + B₀ ^ 2 + ν ^ 2) * z + algebraMap ℝ ℂ ν =
        w ^ 3 + (uhDepP B₀ ν : ℂ) * w + (uhDepQ B₀ ν : ℂ) := by
      rw [show z = w - ((2 * ν / 3 : ℝ) : ℂ) by apply Complex.ext <;> simp [w, α, β],
        uhDepP_def, uhDepQ_def]; simp only [Complex.coe_algebraMap]; push_cast; ring
    rwa [hpoly] at hz
  have hw3 : w ^ 3 = ⟨α ^ 3 - 3 * α * β ^ 2, 3 * α ^ 2 * β - β ^ 3⟩ := by
    rw [show w ^ 3 = w * (w * w) by ring]; apply Complex.ext <;> simp [w] <;> ring
  have hre : α ^ 3 - 3 * α * β ^ 2 + uhDepP B₀ ν * α + uhDepQ B₀ ν = 0 := by
    have h := congrArg Complex.re hw0; rw [hw3] at h
    simp only [w, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.zero_re] at h; linarith
  have hp_eq : uhDepP B₀ ν = β ^ 2 - 3 * α ^ 2 := by
    have h := congrArg Complex.im hw0; rw [hw3] at h
    simp only [w, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.zero_im] at h
    have hm : (3 * α ^ 2 - β ^ 2 + uhDepP B₀ ν) * β = 0 := by linarith
    linarith [(mul_eq_zero.mp hm).resolve_right him]
  have hdisc : 4 * uhK B₀ ν = 4 * uhDepP B₀ ν ^ 3 + 27 * uhDepQ B₀ ν ^ 2 := by
    have h := depressedCubicDiscriminant_uh B₀ ν
    rw [Real.depressedCubicDiscriminant_def] at h; linarith
  rw [hdisc, hp_eq, show uhDepQ B₀ ν = 2 * α * (α ^ 2 + β ^ 2) by rw [hp_eq] at hre; linarith]; ring

private lemma four_mul_c_sub_b_sq_eq_zero_of_uhK_eq_zero {B₀ ν : ℝ} (hK : uhK B₀ ν = 0) :
    let r := uhRealRoot B₀ ν; let b := 2 * ν + r; let c := 1 + B₀ ^ 2 + ν ^ 2 + r * b
    4 * c - b ^ 2 = 0 := by
  dsimp only; set r := uhRealRoot B₀ ν; set p := uhDepP B₀ ν; set q := uhDepQ B₀ ν
  have hx : r + 2 * ν / 3 = Real.cardanoRoot p q := by
    simp only [r, uhRealRoot_def, ite_eq_left hK.ge]; ring
  set u := Real.signedCbrt (-q / 2)
  have hcard : Real.cardanoRoot p q = 2 * u := by
    rw [Real.cardanoRoot_def, depressedCubicRadicand_uh, hK, zero_div, Real.sqrt_zero, add_zero,
      sub_zero]; ring
  have h4p : 4 * p ^ 3 + 27 * q ^ 2 = 0 := by
    have h := depressedCubicDiscriminant_uh B₀ ν
    rw [Real.depressedCubicDiscriminant_def, hK, mul_zero] at h; linarith
  have hfac : (p + 3 * u ^ 2) * ((p - 3 / 2 * u ^ 2) ^ 2 + 27 / 4 * u ^ 4) = 0 := by
    have hq2 : q = -2 * u ^ 3 := by linarith [Real.signedCbrt_pow_three (-q / 2)]
    rw [hq2] at h4p; linear_combination (1 / 4 : ℝ) * h4p
  have hp_eq : p = -3 * u ^ 2 := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · have hu0 : u = 0 := (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp
        (by nlinarith [sq_nonneg (p - 3 / 2 * u ^ 2), sq_nonneg (u ^ 2)])
      have hp0 : p = 0 := by
        have hsq : (p - 3 / 2 * u ^ 2) ^ 2 = 0 := by rw [hu0] at h2 ⊢; linarith
        rw [hu0] at hsq; nlinarith
      rw [hu0, hp0]; ring
  rw [show 4 * (1 + B₀ ^ 2 + ν ^ 2 + r * (2 * ν + r)) - (2 * ν + r) ^ 2 =
    3 * (r + 2 * ν / 3) ^ 2 + 4 * p by dsimp [p]; rw [uhDepP_def]; ring, hx, hcard, hp_eq]; ring

/-- When `0 ≤ uhK B₀ ν`, `uhComplexMinus B₀ ν = star (uhComplexPlus B₀ ν)`. -/
theorem uhComplexMinus_eq_star_of_uhK_nonneg {B₀ ν : ℝ} (hK : 0 ≤ uhK B₀ ν) :
    uhComplexMinus B₀ ν = star (uhComplexPlus B₀ ν) := by
  set r := uhRealRoot B₀ ν; set b := 2 * ν + r; set c := 1 + B₀ ^ 2 + ν ^ 2 + r * b
  rcases hK.eq_or_lt with h0 | hpos
  · have hcb : 4 * c - b ^ 2 = 0 := four_mul_c_sub_b_sq_eq_zero_of_uhK_eq_zero h0.symm
    rw [uhComplexMinus_of_ge (by linarith), uhComplexPlus_of_ge (by linarith),
      show b ^ 2 - 4 * c = 0 by linarith, Real.sqrt_zero]; apply Complex.ext <;> simp
  · obtain ⟨hid, _⟩ := uhK_quad_disc_identity B₀ ν
    have hpos_cb : 0 < 4 * c - b ^ 2 := pos_of_mul_pos_left
      (by linarith [hid] : 0 < (4 * c - b ^ 2) * (3 * (r + 2 * ν / 3) ^ 2 + uhDepP B₀ ν) ^ 2)
      (sq_nonneg _)
    rw [uhComplexMinus_of_lt (by linarith), uhComplexPlus_of_lt (by linarith)]
    apply Complex.ext <;> simp; ring

/-- Conjugate factorization over `ℂ[X]` when `0 ≤ uhK B₀ ν`. -/
theorem uhCubicPoly_map_eq_star_of_uhK_nonneg {B₀ ν : ℝ} (hK : 0 ≤ uhK B₀ ν) :
    Polynomial.map (algebraMap ℝ ℂ) (uhCubicPoly B₀ ν) =
      (X - C (uhRealRoot B₀ ν : ℂ)) * (X - C (uhComplexPlus B₀ ν)) *
        (X - C (star (uhComplexPlus B₀ ν))) := by
  rw [uhCubicPoly_map_eq, uhComplexMinus_eq_star_of_uhK_nonneg hK]

/-- Explicit Cardano `\eqref{K1K2}` formula for `uhComplexPlus B₀ ν` (`λ₃`) when
`0 ≤ uhK B₀ ν` and `uhK₁ B₀ ν ≠ 0`. -/
theorem uhComplexPlus_eq_paper_formula {B₀ ν : ℝ} (hK : 0 ≤ uhK B₀ ν) (hK₁ : uhK₁ B₀ ν ≠ 0) :
    uhComplexPlus B₀ ν =
      ⟨-(uhK₁ B₀ ν) / 12 + 3 * uhK₂ B₀ ν / uhK₁ B₀ ν - 2 * ν / 3,
        Real.sqrt 3 / 2 * (uhK₁ B₀ ν / 6 + 6 * uhK₂ B₀ ν / uhK₁ B₀ ν)⟩ := by
  obtain ⟨hu, hv, huv, hvu_le, hr⟩ := uhCardano_uv hK hK₁
  set s := Real.sqrt (Real.depressedCubicRadicand (uhDepP B₀ ν) (uhDepQ B₀ ν))
  set u := Real.signedCbrt (-(uhDepQ B₀ ν) / 2 + s)
  set v := Real.signedCbrt (-(uhDepQ B₀ ν) / 2 - s)
  have hb_eq : -(2 * ν + uhRealRoot B₀ ν) / 2 =
      -(uhK₁ B₀ ν) / 12 + 3 * uhK₂ B₀ ν / uhK₁ B₀ ν - 2 * ν / 3 := by
    rw [hr, hu, hv]; ring
  have hdiff_eq : u - v = uhK₁ B₀ ν / 6 + 6 * uhK₂ B₀ ν / uhK₁ B₀ ν := by
    rw [hu, hv]; ring
  have hdiff_nn : 0 ≤ u - v := sub_nonneg.mpr hvu_le
  have hp_eq : uhDepP B₀ ν = -3 * (u * v) := by
    rw [uhDepP_eq_three_mul_uhK₂, huv]; ring
  have hcb_eq : 4 * (1 + B₀ ^ 2 + ν ^ 2 + uhRealRoot B₀ ν * (2 * ν + uhRealRoot B₀ ν)) -
      (2 * ν + uhRealRoot B₀ ν) ^ 2 = 3 * (u - v) ^ 2 := by
    have h1 : 4 * (1 + B₀ ^ 2 + ν ^ 2 + uhRealRoot B₀ ν * (2 * ν + uhRealRoot B₀ ν)) -
        (2 * ν + uhRealRoot B₀ ν) ^ 2 =
        3 * (uhRealRoot B₀ ν + 2 * ν / 3) ^ 2 + 4 * uhDepP B₀ ν := by
      rw [uhDepP_def]; ring
    rw [h1, hr, hp_eq]; ring
  by_cases hbc : (2 * ν + uhRealRoot B₀ ν) ^ 2 <
      4 * (1 + B₀ ^ 2 + ν ^ 2 + uhRealRoot B₀ ν * (2 * ν + uhRealRoot B₀ ν))
  · rw [uhComplexPlus_of_lt hbc]
    have hsqrt : Real.sqrt (4 * (1 + B₀ ^ 2 + ν ^ 2 + uhRealRoot B₀ ν *
        (2 * ν + uhRealRoot B₀ ν)) - (2 * ν + uhRealRoot B₀ ν) ^ 2) / 2 =
        Real.sqrt 3 / 2 * (u - v) := by
      rw [hcb_eq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hdiff_nn]; ring
    apply Complex.ext
    · simpa using hb_eq
    · simpa [hdiff_eq] using hsqrt
  · have hle := not_lt.mp hbc
    rw [uhComplexPlus_of_ge hle]
    have huv0 : u - v = 0 :=
      sq_eq_zero_iff.mp (by linarith [sq_nonneg (u - v), hcb_eq])
    have hbc0 : (2 * ν + uhRealRoot B₀ ν) ^ 2 -
        4 * (1 + B₀ ^ 2 + ν ^ 2 + uhRealRoot B₀ ν * (2 * ν + uhRealRoot B₀ ν)) = 0 := by
      rw [huv0] at hcb_eq; linarith
    apply Complex.ext
    · rw [hbc0, Real.sqrt_zero, sub_zero]; linarith [hb_eq]
    · simp [← hdiff_eq, huv0]

/-- Explicit Cardano `\eqref{K1K2}` formula for `uhComplexMinus B₀ ν` (`λ₄`) when
`0 ≤ uhK B₀ ν` and `uhK₁ B₀ ν ≠ 0`. -/
theorem uhComplexMinus_eq_paper_formula {B₀ ν : ℝ} (hK : 0 ≤ uhK B₀ ν) (hK₁ : uhK₁ B₀ ν ≠ 0) :
    uhComplexMinus B₀ ν =
      ⟨-(uhK₁ B₀ ν) / 12 + 3 * uhK₂ B₀ ν / uhK₁ B₀ ν - 2 * ν / 3,
        -(Real.sqrt 3 / 2 * (uhK₁ B₀ ν / 6 + 6 * uhK₂ B₀ ν / uhK₁ B₀ ν))⟩ := by
  rw [uhComplexMinus_eq_star_of_uhK_nonneg hK, uhComplexPlus_eq_paper_formula hK hK₁]
  apply Complex.ext <;> simp

/-- For `0 < uhK B₀ ν`, `uhComplexPlus B₀ ν` has strictly positive imaginary part. -/
theorem im_uhComplexPlus_pos_of_uhK_pos {B₀ ν : ℝ} (hK : 0 < uhK B₀ ν) :
    0 < (uhComplexPlus B₀ ν).im := by
  set r := uhRealRoot B₀ ν; set b := 2 * ν + r; set c := 1 + B₀ ^ 2 + ν ^ 2 + r * b
  obtain ⟨hid, _⟩ := uhK_quad_disc_identity B₀ ν
  have hpos_cb : 0 < 4 * c - b ^ 2 := pos_of_mul_pos_left
    (by linarith [hid] : 0 < (4 * c - b ^ 2) * (3 * (r + 2 * ν / 3) ^ 2 + uhDepP B₀ ν) ^ 2)
    (sq_nonneg _)
  rw [uhComplexPlus_of_lt (by linarith)]; exact half_pos (Real.sqrt_pos.mpr hpos_cb)

/-- Strict positivity `0 < uhK B₀ ν` holds iff `uhCubicPoly B₀ ν` has a nonreal root. -/
theorem uhK_pos_iff_exists_im_ne_zero (B₀ ν : ℝ) :
    0 < uhK B₀ ν ↔ ∃ z : ℂ, aeval z (uhCubicPoly B₀ ν) = 0 ∧ z.im ≠ 0 := by
  refine ⟨fun hK ↦ ⟨uhComplexPlus B₀ ν, aeval_uhCubicPoly_uhComplexPlus B₀ ν,
      (im_uhComplexPlus_pos_of_uhK_pos hK).ne'⟩, ?_⟩
  rintro ⟨z, hz, him⟩; have hid := four_mul_uhK_eq_of_complex_root hz him
  have hpos : 0 < 4 * z.im ^ 2 * (z.im ^ 2 + 9 * (z.re + 2 * ν / 3) ^ 2) ^ 2 :=
    mul_pos (by positivity [sq_pos_of_ne_zero him]) (by positivity [sq_pos_of_ne_zero him])
  linarith

/-- Nonpositivity `uhK B₀ ν ≤ 0` holds iff all complex roots of `uhCubicPoly B₀ ν` are real. -/
theorem uhK_nonpos_iff_forall_im_eq_zero (B₀ ν : ℝ) :
    uhK B₀ ν ≤ 0 ↔ ∀ z : ℂ, aeval z (uhCubicPoly B₀ ν) = 0 → z.im = 0 := by
  rw [← not_lt, uhK_pos_iff_exists_im_ne_zero]; push Not; rfl

/-- When `uhK B₀ ν < 0`, `uhComplexPlus`, `uhComplexMinus`, and `uhRealRoot` are all real and
strictly ordered. -/
theorem three_real_roots_ordered_of_uhK_neg {B₀ ν : ℝ} (hK : uhK B₀ ν < 0) :
    (uhComplexPlus B₀ ν).re < (uhComplexMinus B₀ ν).re ∧
      (uhComplexMinus B₀ ν).re < uhRealRoot B₀ ν ∧
      (uhComplexPlus B₀ ν).im = 0 ∧ (uhComplexMinus B₀ ν).im = 0 := by
  set r := uhRealRoot B₀ ν; set b := 2 * ν + r; set c := 1 + B₀ ^ 2 + ν ^ 2 + r * b
  obtain ⟨hid, hquad⟩ := uhK_quad_disc_identity B₀ ν
  have hneg_cb : 4 * c - b ^ 2 < 0 := by
    by_contra h; push Not at h
    linarith [mul_nonneg h (sq_nonneg (3 * (r + 2 * ν / 3) ^ 2 + uhDepP B₀ ν))]
  have hne_quad : 3 * (r + 2 * ν / 3) ^ 2 + uhDepP B₀ ν ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide : 2 ≠ 0), mul_zero] at hid; linarith
  have hle : 4 * c ≤ b ^ 2 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (b ^ 2 - 4 * c) := Real.sqrt_pos.mpr (by linarith)
  have hp_lt_m : (uhComplexPlus B₀ ν).re < (uhComplexMinus B₀ ν).re := by
    rw [uhComplexPlus_of_ge hle, uhComplexMinus_of_ge hle]; dsimp; linarith
  have him1 : (uhComplexPlus B₀ ν).im = 0 := by rw [uhComplexPlus_of_ge hle]
  have him2 : (uhComplexMinus B₀ ν).im = 0 := by rw [uhComplexMinus_of_ge hle]
  set r₂ := (uhComplexMinus B₀ ν).re
  have hr₂_le : r₂ ≤ r := by
    dsimp only [r]; rw [uhRealRoot_def, ite_eq_right (not_le_of_gt hK)]
    refine le_csSup (bddAbove_uhCubicEval_zero B₀ ν) (uhCubicEval_eq_zero_of_aeval_ofReal ?_)
    rw [show (r₂ : ℂ) = uhComplexMinus B₀ ν from Complex.ext rfl him2.symm]
    exact aeval_uhCubicPoly_uhComplexMinus B₀ ν
  have hr₂_ne : r₂ ≠ r := fun heq ↦ by
    have hsq : Real.sqrt (b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt (by linarith)
    have hr₂_eq : r₂ = (-b + Real.sqrt (b ^ 2 - 4 * c)) / 2 := by
      dsimp only [r₂]; rw [uhComplexMinus_of_ge hle]
    have hquad_r₂ : r₂ ^ 2 + b * r₂ + c = 0 := by rw [hr₂_eq]; linear_combination (1 / 4 : ℝ) * hsq
    rw [heq, hquad] at hquad_r₂; exact hne_quad hquad_r₂
  exact ⟨hp_lt_m, lt_of_le_of_ne hr₂_le hr₂_ne, him1, him2⟩

/-- Strictly negative `uhK B₀ ν < 0` yields three strictly ordered real roots. -/
theorem exists_three_distinct_real_roots_of_uhK_neg {B₀ ν : ℝ} (hK : uhK B₀ ν < 0) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      uhCubicEval B₀ ν r₁ = 0 ∧ uhCubicEval B₀ ν r₂ = 0 ∧ uhCubicEval B₀ ν r₃ = 0 := by
  obtain ⟨h12, h23, him1, him2⟩ := three_real_roots_ordered_of_uhK_neg hK
  refine ⟨(uhComplexPlus B₀ ν).re, (uhComplexMinus B₀ ν).re, uhRealRoot B₀ ν, h12, h23, ?_, ?_,
    uhCubicEval_uhRealRoot B₀ ν⟩
  · exact uhCubicEval_eq_zero_of_aeval_ofReal (by
      rw [show ((uhComplexPlus B₀ ν).re : ℂ) = uhComplexPlus B₀ ν from Complex.ext rfl him1.symm]
      exact aeval_uhCubicPoly_uhComplexPlus B₀ ν)
  · exact uhCubicEval_eq_zero_of_aeval_ofReal (by
      rw [show ((uhComplexMinus B₀ ν).re : ℂ) = uhComplexMinus B₀ ν from Complex.ext rfl him2.symm]
      exact aeval_uhCubicPoly_uhComplexMinus B₀ ν)

end SpectralDichotomy

end Papers.arxiv_2111_07826
