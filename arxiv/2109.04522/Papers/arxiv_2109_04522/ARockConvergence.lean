module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Feyzmahdavian, Mikael Johansson,
   "Asynchronous Iterations in Optimization: New Sequence Results and Sharper Algorithmic
   Guarantees", arXiv:2109.04522 (v1), https://arxiv.org/abs/2109.04522. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2109_04522.ARockReadError

import Papers.arxiv_2109_04522.Sequences

/-!
# Lyapunov Convergence Analysis of ARock and Asynchronous Coordinate Descent

Formalization of the one-step expected distance Lyapunov recurrence, geometric convergence rate,
and iteration complexity bound for the ARock asynchronous Krasnosel'skiĭ–Mann fixed-point iteration
on a block Hilbert space `PiLp 2 B`, together with its specialization to asynchronous composite
proximal coordinate descent with coordinatewise separable regularizers and an intended-domain
non-vacuity witness.

## Main declarations

* `Papers.arxiv_2109_04522.arock_lyapunov_recurrence`,
  `Papers.arxiv_2109_04522.arock_lyapunov_recurrence_zero`: one-step expected squared-distance
  Lyapunov recurrences for positive delay bound `0 < τ` and zero delay `τ = 0`.
* `Papers.arxiv_2109_04522.arock_linear_rate`,
  `Papers.arxiv_2109_04522.arock_iteration_complexity`: geometric convergence rate in expectation
  and `ε`-accuracy iteration complexity bound for all `τ : ℕ`.
* `Papers.arxiv_2109_04522.isProper_sum_piLp`,
  `Papers.arxiv_2109_04522.lowerSemicontinuous_sum_piLp`,
  `Papers.arxiv_2109_04522.convex_epigraph_sum_piLp`,
  `Papers.arxiv_2109_04522.proximalMap_sum_piLp_apply`: properness, lower semicontinuity,
  epigraph convexity, and coordinatewise proximal decomposition for separable regularizers
  `x ↦ ∑ i, r i (x i)` on `PiLp 2 B`.
* `Papers.arxiv_2109_04522.isEuclidPseudoContraction_proxGradStep`,
  `Papers.arxiv_2109_04522.arockIter_succ_proxGradStep_sum_piLp`,
  `Papers.arxiv_2109_04522.arock_coordDescent_rate`,
  `Papers.arxiv_2109_04522.one_sub_four_div_sq_eq`: contraction modulus `(Q - 1) / (Q + 1)` of
  the proximal-gradient operator, single-block proximal coordinate update step, linear convergence
  rate of asynchronous proximal coordinate descent, and reduction to `((Q - 1) / (Q + 1)) ^ 2` when
  `m = 1, τ = 0, h = 1`.
* `Papers.arxiv_2109_04522.arock_nonvacuity_witness`: concrete non-vacuity instantiation on
  `PiLp 2 (fun _ : Fin 2 ↦ ℝ)` with `Measure.infinitePi` and `ProbabilityTheory.uniformOn`.

## Source correspondence

From `PIAG1.tex` (Subsection `` and Appendix E
``, `arXiv:2109.04522v2`):

* Lemma 4.19 (``, Appendix ``):
  `arock_lyapunov_recurrence` (for `0 < τ`, guarding `2 * γ ^ 2 / ((m : ℝ) * (τ : ℝ))`) and
  `arock_lyapunov_recurrence_zero` (for `τ = 0`).
* Theorem 4.20 (``, ``, ``,
  Appendix ``): `arock_linear_rate`, `arock_iteration_complexity`.
* Special Case — Asynchronous Coordinate Descent (``,
  ``): `isProper_sum_piLp`, `lowerSemicontinuous_sum_piLp`,
  `convex_epigraph_sum_piLp`, `proximalMap_sum_piLp_apply`,
  `isEuclidPseudoContraction_proxGradStep`, `arockIter_succ_proxGradStep_sum_piLp`,
  `arock_coordDescent_rate`, `one_sub_four_div_sq_eq`.

## Formalization Notes

None. (Note: `arock_lyapunov_recurrence` makes `0 < τ` explicit to guard
`2 * γ ^ 2 / ((m : ℝ) * (τ : ℝ))` against division by zero, paired with
`arock_lyapunov_recurrence_zero` for `τ = 0` so that `arock_linear_rate` and
`arock_iteration_complexity` hold unconditionally for all `τ : ℕ`.)
-/

@[expose] public section

namespace Papers.arxiv_2109_04522

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace NNReal

section ARockDelayedSumCond

private lemma arock_delayed_sum_cond {τ m : ℕ} [NeZero m] (hτ : τ ≠ 0) {c h : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hh₀ : 0 < h) (hh₁ : h ≤ 1) :
    let Γ : ℝ := (τ : ℝ) / m + Real.sqrt ((τ : ℝ) / m)
    let γ : ℝ := h / (1 + 5 * Γ)
    let q : ℝ := 1 - γ * (1 - c ^ 2) / ((m : ℝ) * (1 + γ * Γ))
    let p : ℝ := (2 * γ ^ 2 / ((m : ℝ) * (τ : ℝ))) * Γ
    let r : ℝ := (γ / (m : ℝ)) * (1 - γ * (1 + Γ)) + p
    0 < p ∧ 0 < q ∧ q < 1 ∧ (2 * (τ : ℝ) + 1) ≤ min (1 / (1 - q)) (r / p) := by
  intro Γ γ q p r
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hτ)
  have hΓ_pos : 0 < Γ := by
    have hdiv : 0 < (τ : ℝ) / (m : ℝ) := div_pos hτ_pos hm_pos
    have hsqrt : 0 < Real.sqrt ((τ : ℝ) / (m : ℝ)) := Real.sqrt_pos.mpr hdiv
    dsimp only [Γ]
    linarith
  have hγ_pos : 0 < γ := div_pos hh₀ (by linarith)
  have hγ_le_one : γ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hc_pos : 0 < 1 - c ^ 2 := by nlinarith
  have hc_le_one : 1 - c ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  have hq_lt_one : q < 1 := by
    have hpos : 0 < γ * (1 - c ^ 2) / ((m : ℝ) * (1 + γ * Γ)) := by positivity
    linarith
  have hq_pos : 0 < q := by
    have hden_pos : 0 < (m : ℝ) * (1 + γ * Γ) := by positivity
    have hden_gt : 1 < (m : ℝ) * (1 + γ * Γ) := by nlinarith [mul_pos hγ_pos hΓ_pos]
    have hnum_le : γ * (1 - c ^ 2) ≤ 1 := by nlinarith
    linarith [(div_lt_one hden_pos).mpr (hnum_le.trans_lt hden_gt)]
  have hp_pos : 0 < p := by positivity
  have h15_pos : 0 < 1 + 5 * Γ := by linarith
  have hτq : (2 * (τ : ℝ) + 1) ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ (sub_pos.mpr hq_lt_one)]
    have h1q_eq : 1 - q = γ * (1 - c ^ 2) / ((m : ℝ) * (1 + γ * Γ)) := by
      dsimp only [q]
      ring
    rw [h1q_eq, mul_div_assoc', div_le_one (by positivity : 0 < (m : ℝ) * (1 + γ * Γ))]
    have hleft_le : (2 * (τ : ℝ) + 1) * (h * (1 - c ^ 2)) ≤ 2 * (τ : ℝ) + 1 := by
      have hhc : h * (1 - c ^ 2) ≤ 1 := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) τ]
    have hΓ_ge : (τ : ℝ) / (m : ℝ) ≤ Γ := by
      dsimp only [Γ]
      linarith [Real.sqrt_nonneg ((τ : ℝ) / (m : ℝ))]
    have hmid : 2 * (τ : ℝ) + 1 ≤ (5 + h) * (τ : ℝ) + (m : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) τ]
    have hright_ge : (5 + h) * (τ : ℝ) + (m : ℝ) ≤ (m : ℝ) * (1 + 5 * Γ + h * Γ) := by
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hmul := mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left hΓ_ge (by linarith : 0 ≤ 5 + h)) 1) hm_pos.le
      have hid : (m : ℝ) * (1 + (5 + h) * ((τ : ℝ) / (m : ℝ))) =
          (5 + h) * (τ : ℝ) + (m : ℝ) := by
        field_simp
        ring
      nlinarith
    have hdiv := div_le_div_of_nonneg_right (hleft_le.trans (hmid.trans hright_ge)) h15_pos.le
    have hlhs : (2 * (τ : ℝ) + 1) * (h * (1 - c ^ 2)) / (1 + 5 * Γ) =
        (2 * (τ : ℝ) + 1) * (γ * (1 - c ^ 2)) := by
      dsimp only [γ]
      ring
    have hrhs : (m : ℝ) * (1 + 5 * Γ + h * Γ) / (1 + 5 * Γ) = (m : ℝ) * (1 + γ * Γ) := by
      have h15_ne : 1 + 5 * Γ ≠ 0 := h15_pos.ne'
      dsimp only [γ]
      field_simp
    rwa [hlhs, hrhs] at hdiv
  have hτp : (2 * (τ : ℝ) + 1) ≤ r / p := by
    rw [le_div_iff₀ hp_pos]
    have h4 : 2 * (τ : ℝ) * p = 4 * γ ^ 2 * Γ / (m : ℝ) := by
      have hτ_ne : (τ : ℝ) ≠ 0 := hτ_pos.ne'
      dsimp only [p]
      field_simp
      ring
    have hγ_ident : γ * (1 + 5 * Γ) = h := div_mul_cancel₀ h h15_pos.ne'
    have hdiff : 4 * γ * Γ ≤ 1 - γ * (1 + Γ) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ γ / (m : ℝ))
    have halg : (γ / (m : ℝ)) * (4 * γ * Γ) = 4 * γ ^ 2 * Γ / (m : ℝ) := by ring
    dsimp only [r]
    linarith
  exact ⟨hp_pos, hq_pos, hq_lt_one, le_min hτq hτp⟩

end ARockDelayedSumCond

section ARockConvergence

variable {m : ℕ} [NeZero m] {B : Fin m → Type*}
  [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma arock_lyapunov_identity (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ)
    {γ : ℝ} (hγ : 0 < γ) (x₀ xStar : PiLp 2 B) {idx : ℕ → Ω → Fin m}
    [∀ i, CompleteSpace (B i)] (hind : iIndepFun idx μ) (hmeas : ∀ j, Measurable (idx j))
    (hmap : ∀ j, μ.map (idx j) = ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) (k : ℕ) :
    ∫ ω, ‖arockIter S J γ x₀ idx (k + 1) ω - xStar‖ ^ 2 ∂μ =
      ∫ ω, ‖arockIter S J γ x₀ idx k ω - xStar‖ ^ 2 ∂μ -
        2 * (γ / (m : ℝ)) *
          (∫ ω, ⟪arockRead S J γ x₀ idx k ω - xStar, S (arockRead S J γ x₀ idx k ω)⟫_ℝ ∂μ) +
        2 * (γ / (m : ℝ)) *
          (∫ ω, ⟪arockRead S J γ x₀ idx k ω - arockIter S J γ x₀ idx k ω,
            S (arockRead S J γ x₀ idx k ω)⟫_ℝ ∂μ) +
        (γ ^ 2 / (m : ℝ)) * (∫ ω, ‖S (arockRead S J γ x₀ idx k ω)‖ ^ 2 ∂μ) := by
  let x := arockIter S J γ x₀ idx
  let xHat := arockRead S J γ x₀ idx
  let X : Ω → (Fin k → Fin m) := fun ω r ↦ idx r.1 ω
  let f : (Fin k → Fin m) → PiLp 2 B := fun p ↦ arockDet S J γ x₀ (padPrefix p) k - xStar
  let v : (Fin k → Fin m) → PiLp 2 B := fun p ↦ S (arockDetRead S J γ x₀ (padPrefix p) k)
  have hf_eq : ∀ ω, x k ω - xStar = f (X ω) := fun ω ↦ by
    dsimp only [x, f, X]
    rw [arockIter_eq_comp_prefix S J γ x₀ idx le_rfl ω]
  have hv_eq : ∀ ω, S (xHat k ω) = v (X ω) := fun ω ↦ by
    dsimp only [xHat, v, X]
    rw [arockRead_eq_comp_prefix S J γ x₀ idx le_rfl ω]
  have hint_f : Integrable (fun ω ↦ ‖f (X ω)‖ ^ 2) μ :=
    integrable_arock_prefix (μ := μ) hmeas k (fun p ↦ ‖f p‖ ^ 2) fun _ ↦ rfl
  have hint_in : Integrable (fun ω ↦
      2 * γ * ⟪f (X ω), PiLp.single 2 (idx k ω) (v (X ω) (idx k ω))⟫_ℝ) μ :=
    integrable_arock_prefix (μ := μ) hmeas (k + 1)
      (fun p ↦ let p' : Fin k → Fin m := fun r ↦ p ⟨r.1, Nat.lt_succ_of_lt r.2⟩
        2 * γ * ⟪f p', PiLp.single 2 (p ⟨k, Nat.lt_succ_self k⟩)
          (v p' (p ⟨k, Nat.lt_succ_self k⟩))⟫_ℝ) fun _ ↦ rfl
  have hint_sq : Integrable (fun ω ↦
      γ ^ 2 * ‖PiLp.single 2 (idx k ω) (v (X ω) (idx k ω))‖ ^ 2) μ :=
    integrable_arock_prefix (μ := μ) hmeas (k + 1)
      (fun p ↦ let p' : Fin k → Fin m := fun r ↦ p ⟨r.1, Nat.lt_succ_of_lt r.2⟩
        γ ^ 2 * ‖PiLp.single 2 (p ⟨k, Nat.lt_succ_self k⟩)
          (v p' (p ⟨k, Nat.lt_succ_self k⟩))‖ ^ 2) fun _ ↦ rfl
  have hint_fi : Integrable (fun ω ↦
      ‖f (X ω)‖ ^ 2 - 2 * γ * ⟪f (X ω), PiLp.single 2 (idx k ω) (v (X ω) (idx k ω))⟫_ℝ) μ :=
    hint_f.sub hint_in
  have hexp_succ : ∀ ω, ‖x (k + 1) ω - xStar‖ ^ 2 =
      (‖f (X ω)‖ ^ 2 - 2 * γ * ⟪f (X ω), PiLp.single 2 (idx k ω) (v (X ω) (idx k ω))⟫_ℝ) +
        γ ^ 2 * ‖PiLp.single 2 (idx k ω) (v (X ω) (idx k ω))‖ ^ 2 := fun ω ↦ by
    have hstep :
        x (k + 1) ω - xStar = f (X ω) - γ • PiLp.single 2 (idx k ω) (v (X ω) (idx k ω)) := by
      rw [← hf_eq ω, ← hv_eq ω]
      dsimp only [x, xHat]
      rw [arockIter_succ]
      abel
    rw [hstep, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ.le, real_inner_smul_right,
      real_inner_comm, mul_pow]
    ring
  change ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ = _
  rw [integral_congr_ae (ae_of_all _ hexp_succ), integral_add hint_fi hint_sq,
    integral_sub hint_f hint_in, integral_const_mul, integral_const_mul,
    integral_inner_piLp_single_of_indepFun hind hmeas hmap k f v,
    integral_norm_piLp_single_sq_of_indepFun hind hmeas hmap k v]
  have hsplit_in : ∀ ω, ⟪f (X ω), v (X ω)⟫_ℝ =
      ⟪xHat k ω - xStar, S (xHat k ω)⟫_ℝ - ⟪xHat k ω - x k ω, S (xHat k ω)⟫_ℝ := fun ω ↦ by
    rw [← hf_eq ω, ← hv_eq ω, ← inner_sub_left]
    congr 1
    abel
  have hterm1 : ∫ ω, ‖f (X ω)‖ ^ 2 ∂μ = ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω ↦ congrArg (‖·‖ ^ 2) (hf_eq ω).symm)
  have hterm2 : ∫ ω, ⟪f (X ω), v (X ω)⟫_ℝ ∂μ =
      ∫ ω, ⟪xHat k ω - xStar, S (xHat k ω)⟫_ℝ ∂μ -
        ∫ ω, ⟪xHat k ω - x k ω, S (xHat k ω)⟫_ℝ ∂μ := by
    have hint_h1 : Integrable (fun ω ↦ ⟪xHat k ω - xStar, S (xHat k ω)⟫_ℝ) μ :=
      integrable_arock_prefix (μ := μ) hmeas k
        (fun p ↦ ⟪arockDetRead S J γ x₀ (padPrefix p) k - xStar,
          S (arockDetRead S J γ x₀ (padPrefix p) k)⟫_ℝ)
        fun ω ↦ by
          dsimp only [xHat]
          rw [arockRead_eq_comp_prefix S J γ x₀ idx le_rfl ω]
    have hint_h2 : Integrable (fun ω ↦ ⟪xHat k ω - x k ω, S (xHat k ω)⟫_ℝ) μ :=
      integrable_arock_prefix (μ := μ) hmeas k
        (fun p ↦ ⟪arockDetRead S J γ x₀ (padPrefix p) k - arockDet S J γ x₀ (padPrefix p) k,
          S (arockDetRead S J γ x₀ (padPrefix p) k)⟫_ℝ)
        fun ω ↦ by
          dsimp only [xHat, x]
          rw [arockRead_eq_comp_prefix S J γ x₀ idx le_rfl ω,
            arockIter_eq_comp_prefix S J γ x₀ idx le_rfl ω]
    rw [integral_congr_ae (ae_of_all _ hsplit_in), integral_sub hint_h1 hint_h2]
  have hterm3 : ∫ ω, ‖v (X ω)‖ ^ 2 ∂μ = ∫ ω, ‖S (xHat k ω)‖ ^ 2 ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω ↦ congrArg (‖·‖ ^ 2) (hv_eq ω).symm)
  rw [hterm1, hterm2, hterm3]
  dsimp only [x, xHat]
  ring

private lemma arock_hy_integral_le {T : PiLp 2 B → PiLp 2 B} {xStar : PiLp 2 B} {c : ℝ}
    (hT : IsEuclidPseudoContraction T xStar c) (J : ℕ → Finset ℕ) (γ : ℝ) (x₀ : PiLp 2 B)
    {idx : ℕ → Ω → Fin m} (hmeas : ∀ j, Measurable (idx j)) (k : ℕ) :
    -(∫ ω, ⟪arockRead (fun x ↦ x - T x) J γ x₀ idx k ω - xStar,
        arockRead (fun x ↦ x - T x) J γ x₀ idx k ω -
          T (arockRead (fun x ↦ x - T x) J γ x₀ idx k ω)⟫_ℝ ∂μ) ≤
      -((1 - c ^ 2) / 2) *
          (∫ ω, ‖arockRead (fun x ↦ x - T x) J γ x₀ idx k ω - xStar‖ ^ 2 ∂μ) -
        (1 / 2) * (∫ ω, ‖arockRead (fun x ↦ x - T x) J γ x₀ idx k ω -
          T (arockRead (fun x ↦ x - T x) J γ x₀ idx k ω)‖ ^ 2 ∂μ) := by
  let S : PiLp 2 B → PiLp 2 B := fun x ↦ x - T x
  let xHat := arockRead S J γ x₀ idx
  have hint_lhs : Integrable (fun ω ↦ -⟪xHat k ω - xStar, S (xHat k ω)⟫_ℝ) μ :=
    integrable_arock_prefix (μ := μ) hmeas k
      (fun p ↦ -⟪arockDetRead S J γ x₀ (padPrefix p) k - xStar,
        S (arockDetRead S J γ x₀ (padPrefix p) k)⟫_ℝ)
      fun ω ↦ by
        dsimp only [xHat]
        rw [arockRead_eq_comp_prefix S J γ x₀ idx le_rfl ω]
  have hint_xHat := integrable_arockRead_sub_norm_sq (μ := μ) (l := k) (k := k) S J γ x₀ xStar
    hmeas le_rfl
  have hint_S := integrable_arockRead_op_norm_sq (μ := μ) (l := k) (k := k) S J γ x₀ hmeas le_rfl
  have hint_rhs : Integrable (fun ω ↦
      -((1 - c ^ 2) / 2) * ‖xHat k ω - xStar‖ ^ 2 - (1 / 2) * ‖S (xHat k ω)‖ ^ 2) μ :=
    (hint_xHat.const_mul _).sub (hint_S.const_mul _)
  have hm := integral_mono hint_lhs hint_rhs
    fun ω ↦ neg_inner_sub_le_of_pseudoContraction hT (xHat k ω)
  rw [integral_neg, integral_sub (hint_xHat.const_mul _) (hint_S.const_mul _),
    integral_const_mul, integral_const_mul] at hm
  exact hm

/-- One-step expected distance Lyapunov recurrence for ARock in the zero-delay regime (`τ = 0`):
when `IsARockDelaySet 0 J`, `arockRead` coincides with `arockIter` and for any Euclidean
pseudo-contraction `T` (`S x = x - T x`) at fixed point `xStar` with modulus `c`, step size
`0 < γ`, and mutually independent uniformly distributed block indices `idx`,
`𝔼[‖x (k + 1) - xStar‖ ^ 2]` is bounded by
`(1 - γ * (1 - c ^ 2) / m) * 𝔼[‖x k - xStar‖ ^ 2] - (γ / m) * (1 - γ) * 𝔼[‖S (xHat k)‖ ^ 2]`. -/
theorem arock_lyapunov_recurrence_zero {T : PiLp 2 B → PiLp 2 B} {xStar : PiLp 2 B}
    {c : ℝ} (hT : IsEuclidPseudoContraction T xStar c) {J : ℕ → Finset ℕ}
    (hJ : IsARockDelaySet 0 J) {γ : ℝ} (hγ : 0 < γ) (x₀ : PiLp 2 B) {idx : ℕ → Ω → Fin m}
    [∀ i, CompleteSpace (B i)] (hind : iIndepFun idx μ) (hmeas : ∀ j, Measurable (idx j))
    (hmap : ∀ j, μ.map (idx j) = ProbabilityTheory.uniformOn (Set.univ : Set (Fin m)))
    (k : ℕ) :
    ∫ ω, ‖arockIter (fun x ↦ x - T x) J γ x₀ idx (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
      (1 - γ * (1 - c ^ 2) / (m : ℝ)) *
        (∫ ω, ‖arockIter (fun x ↦ x - T x) J γ x₀ idx k ω - xStar‖ ^ 2 ∂μ) -
        (γ / (m : ℝ)) * (1 - γ) *
          (∫ ω, ‖arockRead (fun x ↦ x - T x) J γ x₀ idx k ω -
            T (arockRead (fun x ↦ x - T x) J γ x₀ idx k ω)‖ ^ 2 ∂μ) := by
  let S : PiLp 2 B → PiLp 2 B := fun x ↦ x - T x
  have hV_eq := arock_lyapunov_identity S J hγ x₀ xStar hind hmeas hmap k
  have hhy_int := arock_hy_integral_le (μ := μ) hT J γ x₀ hmeas k
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hxHat_eq : ∀ ω, arockRead S J γ x₀ idx k ω = arockIter S J γ x₀ idx k ω :=
    fun ω ↦ arockRead_eq_arockIter_of_zero_delay S hJ γ x₀ idx k ω
  have hcross : ∫ ω, ⟪arockRead S J γ x₀ idx k ω - arockIter S J γ x₀ idx k ω,
      S (arockRead S J γ x₀ idx k ω)⟫_ℝ ∂μ = 0 := by
    have h0 : ∀ ω, arockRead S J γ x₀ idx k ω - arockIter S J γ x₀ idx k ω = 0 :=
      fun ω ↦ sub_eq_zero.mpr (hxHat_eq ω)
    simp_rw [h0, inner_zero_left, integral_zero]
  have hnorm_eq : ∫ ω, ‖arockRead S J γ x₀ idx k ω - xStar‖ ^ 2 ∂μ =
      ∫ ω, ‖arockIter S J γ x₀ idx k ω - xStar‖ ^ 2 ∂μ := by
    simp_rw [hxHat_eq]
  rw [hcross, mul_zero, add_zero] at hV_eq
  change -(∫ ω, ⟪arockRead S J γ x₀ idx k ω - xStar, S (arockRead S J γ x₀ idx k ω)⟫_ℝ ∂μ) ≤
      -((1 - c ^ 2) / 2) * (∫ ω, ‖arockRead S J γ x₀ idx k ω - xStar‖ ^ 2 ∂μ) -
        (1 / 2) * (∫ ω, ‖S (arockRead S J γ x₀ idx k ω)‖ ^ 2 ∂μ) at hhy_int
  rw [hnorm_eq] at hhy_int
  have hmul := mul_le_mul_of_nonneg_left hhy_int (by positivity : 0 ≤ 2 * (γ / (m : ℝ)))
  change ∫ ω, ‖arockIter S J γ x₀ idx (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
    (1 - γ * (1 - c ^ 2) / (m : ℝ)) * (∫ ω, ‖arockIter S J γ x₀ idx k ω - xStar‖ ^ 2 ∂μ) -
      (γ / (m : ℝ)) * (1 - γ) * (∫ ω, ‖S (arockRead S J γ x₀ idx k ω)‖ ^ 2 ∂μ)
  have halg :
      ∫ ω, ‖arockIter S J γ x₀ idx k ω - xStar‖ ^ 2 ∂μ +
        2 * (γ / (m : ℝ)) * (-((1 - c ^ 2) / 2) *
          (∫ ω, ‖arockIter S J γ x₀ idx k ω - xStar‖ ^ 2 ∂μ) -
          (1 / 2) * (∫ ω, ‖S (arockRead S J γ x₀ idx k ω)‖ ^ 2 ∂μ)) +
        (γ ^ 2 / (m : ℝ)) * (∫ ω, ‖S (arockRead S J γ x₀ idx k ω)‖ ^ 2 ∂μ) =
      (1 - γ * (1 - c ^ 2) / (m : ℝ)) * (∫ ω, ‖arockIter S J γ x₀ idx k ω - xStar‖ ^ 2 ∂μ) -
        (γ / (m : ℝ)) * (1 - γ) * (∫ ω, ‖S (arockRead S J γ x₀ idx k ω)‖ ^ 2 ∂μ) := by ring
  linarith [hV_eq, hmul, halg]

private lemma arock_lyapunov_delay_coef {mRef τRef γ : ℝ} (hm : 0 < mRef) (hτ : 0 < τRef)
    (hγ : 0 < γ) :
    let Γ : ℝ := τRef / mRef + Real.sqrt (τRef / mRef)
    let η : ℝ := γ * Γ
    2 * (γ / mRef) * ((γ / 2) * Γ * (1 / τRef)) +
        (γ / (mRef * η)) * (γ ^ 2 * (Real.sqrt mRef + Real.sqrt τRef) ^ 2 / mRef ^ 2) =
      (2 * γ ^ 2 / (mRef * τRef)) * Γ := by
  intro Γ η
  have hΓ_pos : 0 < Γ := by
    have hdiv : 0 < τRef / mRef := div_pos hτ hm
    have hsqrt : 0 < Real.sqrt (τRef / mRef) := Real.sqrt_pos.mpr hdiv
    dsimp only [Γ]; linarith
  have hm_ne : mRef ≠ 0 := hm.ne'
  have hτ_ne : τRef ≠ 0 := hτ.ne'
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hΓ_ne : Γ ≠ 0 := hΓ_pos.ne'
  have hΓ_sq_div : (Real.sqrt mRef + Real.sqrt τRef) ^ 2 / mRef ^ 2 = Γ ^ 2 / τRef := by
    dsimp only [Γ]
    rw [Real.sqrt_div hτ.le]
    field_simp
    rw [Real.sq_sqrt hm.le]
    calc mRef * (Real.sqrt mRef + Real.sqrt τRef) ^ 2 * τRef
        = (Real.sqrt mRef * Real.sqrt mRef) * (Real.sqrt mRef + Real.sqrt τRef) ^ 2 *
            (Real.sqrt τRef * Real.sqrt τRef) := by
          rw [Real.mul_self_sqrt hm.le, Real.mul_self_sqrt hτ.le]
      _ = (Real.sqrt mRef * (Real.sqrt τRef * Real.sqrt τRef) +
            Real.sqrt τRef * (Real.sqrt mRef * Real.sqrt mRef)) ^ 2 := by ring
      _ = (Real.sqrt mRef * τRef + Real.sqrt τRef * mRef) ^ 2 := by
          rw [Real.mul_self_sqrt hm.le, Real.mul_self_sqrt hτ.le]
  rw [show γ ^ 2 * (Real.sqrt mRef + Real.sqrt τRef) ^ 2 / mRef ^ 2 =
    γ ^ 2 * ((Real.sqrt mRef + Real.sqrt τRef) ^ 2 / mRef ^ 2) by ring, hΓ_sq_div]
  dsimp only [η]; field_simp; ring

/-- One-step expected distance Lyapunov recurrence for ARock under positive delay bound `0 < τ`:
for a Euclidean pseudo-contraction `T` (`S x = x - T x`) at fixed point `xStar` with modulus `c`,
bounded delays `IsARockDelaySet τ J`, step size `0 < γ`, and mutually independent uniformly
distributed block indices `idx`, with `Γ = τ / m + √(τ / m)`, `𝔼[‖x (k + 1) - xStar‖ ^ 2]` is
bounded by `(1 - γ * (1 - c ^ 2) / (m * (1 + γ * Γ))) * 𝔼[‖x k - xStar‖ ^ 2]` plus
`(2 * γ ^ 2 / (m * τ)) * Γ * ∑ l ∈ Ico (k - τ) k, 𝔼[‖S (xHat l)‖ ^ 2]` minus
`(γ / m) * (1 - γ * (1 + Γ)) * 𝔼[‖S (xHat k)‖ ^ 2]`. -/
theorem arock_lyapunov_recurrence {τ : ℕ} (hτ_pos : 0 < τ) {T : PiLp 2 B → PiLp 2 B}
    {xStar : PiLp 2 B} {c : ℝ} (hT : IsEuclidPseudoContraction T xStar c) {J : ℕ → Finset ℕ}
    (hJ : IsARockDelaySet τ J) {γ : ℝ} (hγ : 0 < γ) (x₀ : PiLp 2 B) {idx : ℕ → Ω → Fin m}
    [∀ i, CompleteSpace (B i)] (hind : iIndepFun idx μ) (hmeas : ∀ j, Measurable (idx j))
    (hmap : ∀ j, μ.map (idx j) = ProbabilityTheory.uniformOn (Set.univ : Set (Fin m)))
    (k : ℕ) :
    ∫ ω, ‖arockIter (fun x ↦ x - T x) J γ x₀ idx (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
      (1 - γ * (1 - c ^ 2) /
          ((m : ℝ) * (1 + γ * ((τ : ℝ) / m + Real.sqrt ((τ : ℝ) / m))))) *
        (∫ ω, ‖arockIter (fun x ↦ x - T x) J γ x₀ idx k ω - xStar‖ ^ 2 ∂μ) +
        (2 * γ ^ 2 / ((m : ℝ) * (τ : ℝ))) * ((τ : ℝ) / m + Real.sqrt ((τ : ℝ) / m)) *
          (∑ l ∈ Finset.Ico (k - τ) k,
            ∫ ω, ‖arockRead (fun x ↦ x - T x) J γ x₀ idx l ω -
              T (arockRead (fun x ↦ x - T x) J γ x₀ idx l ω)‖ ^ 2 ∂μ) -
        (γ / (m : ℝ)) * (1 - γ * (1 + ((τ : ℝ) / m + Real.sqrt ((τ : ℝ) / m)))) *
          (∫ ω, ‖arockRead (fun x ↦ x - T x) J γ x₀ idx k ω -
            T (arockRead (fun x ↦ x - T x) J γ x₀ idx k ω)‖ ^ 2 ∂μ) := by
  let S : PiLp 2 B → PiLp 2 B := fun x ↦ x - T x
  let x := arockIter S J γ x₀ idx
  let xHat := arockRead S J γ x₀ idx
  let Γ : ℝ := (τ : ℝ) / m + Real.sqrt ((τ : ℝ) / m)
  have hV_eq := arock_lyapunov_identity S J hγ x₀ xStar hind hmeas hmap k
  have hhy_int := arock_hy_integral_le (μ := μ) hT J γ x₀ hmeas k
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hc_bounds := isEuclidPseudoContraction_iff.mp hT
  have hc_pos : 0 < 1 - c ^ 2 := by nlinarith [hc_bounds.1, hc_bounds.2.1]
  have hc_le_one : 1 - c ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  have hτ_real : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ_pos
  have hΓ_pos : 0 < Γ := by
    have hdiv : 0 < (τ : ℝ) / (m : ℝ) := div_pos hτ_real hm_pos
    have hsqrt : 0 < Real.sqrt ((τ : ℝ) / (m : ℝ)) := Real.sqrt_pos.mpr hdiv
    dsimp only [Γ]
    linarith
  let η : ℝ := γ * Γ
  have hη_pos : 0 < η := mul_pos hγ hΓ_pos
  have hint_xHat : Integrable (fun ω ↦ ‖xHat k ω - xStar‖ ^ 2) μ :=
    integrable_arockRead_sub_norm_sq (μ := μ) (l := k) (k := k) S J γ x₀ xStar hmeas le_rfl
  have hint_xHat_neg : Integrable (fun ω ↦ -‖xHat k ω - xStar‖ ^ 2) μ := hint_xHat.neg
  have hint_x : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ :=
    integrable_arock_prefix hmeas k (fun p ↦ ‖arockDet S J γ x₀ (padPrefix p) k - xStar‖ ^ 2)
      fun ω ↦ by
        dsimp only [x]
        rw [arockIter_eq_comp_prefix S J γ x₀ idx le_rfl ω]
  have hint_diff : Integrable (fun ω ↦ ‖x k ω - xHat k ω‖ ^ 2) μ :=
    integrable_arock_prefix hmeas k
      (fun p ↦ ‖arockDet S J γ x₀ (padPrefix p) k - arockDetRead S J γ x₀ (padPrefix p) k‖ ^ 2)
      fun ω ↦ by
        dsimp only [x, xHat]
        rw [arockIter_eq_comp_prefix S J γ x₀ idx le_rfl ω,
          arockRead_eq_comp_prefix S J γ x₀ idx le_rfl ω]
  have hyoung_int : -(∫ ω, ‖xHat k ω - xStar‖ ^ 2 ∂μ) ≤
      -(1 / (1 + η)) * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
        (1 / η) * (∫ ω, ‖x k ω - xHat k ω‖ ^ 2 ∂μ) := by
    have hm := integral_mono hint_xHat_neg ((hint_x.const_mul _).add (hint_diff.const_mul _))
      fun ω ↦ by
        have hy := neg_norm_sq_le_young (xHat k ω - xStar) (x k ω - xStar) hη_pos
        rw [show (xHat k ω - xStar) - (x k ω - xStar) = xHat k ω - x k ω by abel,
          norm_sub_rev (xHat k ω) (x k ω)] at hy
        change -‖xHat k ω - xStar‖ ^ 2 ≤
          -(1 / (1 + η)) * ‖x k ω - xStar‖ ^ 2 + (1 / η) * ‖x k ω - xHat k ω‖ ^ 2
        linarith [show -‖x k ω - xStar‖ ^ 2 / (1 + η) =
            -(1 / (1 + η)) * ‖x k ω - xStar‖ ^ 2 by ring,
          show ‖x k ω - xHat k ω‖ ^ 2 / η = (1 / η) * ‖x k ω - xHat k ω‖ ^ 2 by ring]
    have hr : (fun ω ↦ -(1 / (1 + η)) * ‖x k ω - xStar‖ ^ 2 +
        (1 / η) * ‖x k ω - xHat k ω‖ ^ 2) =
        (fun ω ↦ -(1 / (1 + η)) * ‖x k ω - xStar‖ ^ 2) +
        (fun ω ↦ (1 / η) * ‖x k ω - xHat k ω‖ ^ 2) := rfl
    rw [integral_neg, ← hr, integral_add (hint_x.const_mul _) (hint_diff.const_mul _),
      integral_const_mul, integral_const_mul] at hm
    exact hm
  have hV_step : ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
      (1 - γ * (1 - c ^ 2) / ((m : ℝ) * (1 + η))) * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
        2 * (γ / (m : ℝ)) * (∫ ω, ⟪xHat k ω - x k ω, S (xHat k ω)⟫_ℝ ∂μ) +
        (γ / ((m : ℝ) * η)) * (∫ ω, ‖x k ω - xHat k ω‖ ^ 2 ∂μ) -
        (γ / (m : ℝ)) * (1 - γ) * (∫ ω, ‖S (xHat k ω)‖ ^ 2 ∂μ) := by
    have hmul_y := mul_le_mul_of_nonneg_left hyoung_int (by positivity : 0 ≤ (1 - c ^ 2) / 2)
    have hb1 : ((1 - c ^ 2) / 2) * (-(1 / (1 + η)) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) =
        -((1 - c ^ 2) / (2 * (1 + η))) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ := by
      rw [← mul_assoc, mul_neg, div_mul_div_comm, mul_one]
    have hb2 : ((1 - c ^ 2) / 2) * ((1 / η) * ∫ ω, ‖x k ω - xHat k ω‖ ^ 2 ∂μ) =
        ((1 - c ^ 2) / (2 * η)) * ∫ ω, ‖x k ω - xHat k ω‖ ^ 2 ∂μ := by
      rw [← mul_assoc, div_mul_div_comm, mul_one]
    have hdrop : ((1 - c ^ 2) / (2 * η)) * ∫ ω, ‖x k ω - xHat k ω‖ ^ 2 ∂μ ≤
        (1 / (2 * η)) * ∫ ω, ‖x k ω - xHat k ω‖ ^ 2 ∂μ :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hc_le_one (by positivity))
        (integral_nonneg fun _ ↦ sq_nonneg _)
    change -(∫ ω, ⟪xHat k ω - xStar, S (xHat k ω)⟫_ℝ ∂μ) ≤
        -((1 - c ^ 2) / 2) * (∫ ω, ‖xHat k ω - xStar‖ ^ 2 ∂μ) -
          (1 / 2) * (∫ ω, ‖S (xHat k ω)‖ ^ 2 ∂μ) at hhy_int
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith [hhy_int, hmul_y, hb1, hb2, hdrop] :
        -(∫ ω, ⟪xHat k ω - xStar, S (xHat k ω)⟫_ℝ ∂μ) ≤
          -((1 - c ^ 2) / (2 * (1 + η))) * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
            (1 / (2 * η)) * (∫ ω, ‖x k ω - xHat k ω‖ ^ 2 ∂μ) -
            (1 / 2) * (∫ ω, ‖S (xHat k ω)‖ ^ 2 ∂μ))
      (by positivity : 0 ≤ 2 * (γ / (m : ℝ)))
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have h1_ne : 1 + η ≠ 0 := (add_pos one_pos hη_pos).ne'
    have hη_ne : η ≠ 0 := hη_pos.ne'
    have ha1 : 2 * (γ / (m : ℝ)) * ((1 - c ^ 2) / (2 * (1 + η))) =
        γ * (1 - c ^ 2) / ((m : ℝ) * (1 + η)) := by field_simp
    have ha2 : 2 * (γ / (m : ℝ)) * (1 / (2 * η)) = γ / ((m : ℝ) * η) := by field_simp
    have ha3 : 2 * (γ / (m : ℝ)) * (1 / 2) = γ / (m : ℝ) := by field_simp
    have hmul_eq :
        2 * (γ / (m : ℝ)) *
          (-((1 - c ^ 2) / (2 * (1 + η))) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ +
            (1 / (2 * η)) * ∫ ω, ‖x k ω - xHat k ω‖ ^ 2 ∂μ -
            (1 / 2) * ∫ ω, ‖S (xHat k ω)‖ ^ 2 ∂μ) =
        -(γ * (1 - c ^ 2) / ((m : ℝ) * (1 + η))) * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
          (γ / ((m : ℝ) * η)) * (∫ ω, ‖x k ω - xHat k ω‖ ^ 2 ∂μ) -
          (γ / (m : ℝ)) * (∫ ω, ‖S (xHat k ω)‖ ^ 2 ∂μ) := by
      calc 2 * (γ / (m : ℝ)) *
              (-((1 - c ^ 2) / (2 * (1 + η))) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ +
                (1 / (2 * η)) * ∫ ω, ‖x k ω - xHat k ω‖ ^ 2 ∂μ -
                (1 / 2) * ∫ ω, ‖S (xHat k ω)‖ ^ 2 ∂μ)
          = -(2 * (γ / (m : ℝ)) * ((1 - c ^ 2) / (2 * (1 + η)))) *
              (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
            (2 * (γ / (m : ℝ)) * (1 / (2 * η))) * (∫ ω, ‖x k ω - xHat k ω‖ ^ 2 ∂μ) -
            (2 * (γ / (m : ℝ)) * (1 / 2)) * (∫ ω, ‖S (xHat k ω)‖ ^ 2 ∂μ) := by ring
        _ = _ := by rw [ha1, ha2, ha3]
    have ha0 :
        ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ -
          (γ * (1 - c ^ 2) / ((m : ℝ) * (1 + η))) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ =
        (1 - γ * (1 - c ^ 2) / ((m : ℝ) * (1 + η))) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ := by ring
    have ha4 :
        (γ ^ 2 / (m : ℝ)) * (∫ ω, ‖S (xHat k ω)‖ ^ 2 ∂μ) -
          (γ / (m : ℝ)) * (∫ ω, ‖S (xHat k ω)‖ ^ 2 ∂μ) =
        -(γ / (m : ℝ)) * (1 - γ) * (∫ ω, ‖S (xHat k ω)‖ ^ 2 ∂μ) := by ring
    change ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ =
      ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ -
        2 * (γ / (m : ℝ)) * (∫ ω, ⟪xHat k ω - xStar, S (xHat k ω)⟫_ℝ ∂μ) +
        2 * (γ / (m : ℝ)) * (∫ ω, ⟪xHat k ω - x k ω, S (xHat k ω)⟫_ℝ ∂μ) +
        (γ ^ 2 / (m : ℝ)) * (∫ ω, ‖S (xHat k ω)‖ ^ 2 ∂μ) at hV_eq
    linarith [hV_eq, hmul, hmul_eq, ha0, ha4]
  have hlem1_s := mul_le_mul_of_nonneg_left
    (arock_read_error_le S hJ γ x₀ hind hmeas hmap k) (by positivity : 0 ≤ γ / ((m : ℝ) * η))
  have hlem2_s := mul_le_mul_of_nonneg_left
    (arock_read_inner_le hτ_pos S hJ hγ x₀ hind hmeas hmap k)
    (by positivity : 0 ≤ 2 * (γ / (m : ℝ)))
  have hsum_coef :
      2 * (γ / (m : ℝ)) * ((γ / 2) * Γ * (1 / (τ : ℝ))) +
          (γ / ((m : ℝ) * η)) * (γ ^ 2 * (Real.sqrt m + Real.sqrt τ) ^ 2 / (m : ℝ) ^ 2) =
        (2 * γ ^ 2 / ((m : ℝ) * (τ : ℝ))) * Γ :=
    arock_lyapunov_delay_coef hm_pos hτ_real hγ
  calc ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ
      ≤ (1 - γ * (1 - c ^ 2) / ((m : ℝ) * (1 + η))) * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
          (2 * (γ / (m : ℝ)) * ((γ / 2) * Γ * (1 / (τ : ℝ))) +
            (γ / ((m : ℝ) * η)) * (γ ^ 2 * (Real.sqrt m + Real.sqrt τ) ^ 2 / (m : ℝ) ^ 2)) *
            (∑ l ∈ Finset.Ico (k - τ) k, ∫ ω, ‖S (xHat l ω)‖ ^ 2 ∂μ) +
          (2 * (γ / (m : ℝ)) * ((γ / 2) * Γ) - (γ / (m : ℝ)) * (1 - γ)) *
            (∫ ω, ‖S (xHat k ω)‖ ^ 2 ∂μ) := by linarith [hV_step, hlem1_s, hlem2_s]
    _ = _ := by
        rw [hsum_coef, show 2 * (γ / (m : ℝ)) * ((γ / 2) * Γ) - (γ / (m : ℝ)) * (1 - γ) =
          -(γ / (m : ℝ)) * (1 - γ * (1 + Γ)) by ring]
        dsimp only [S, x, xHat, Γ, η]
        ring

/-- Linear convergence rate of ARock in expectation: for a Euclidean pseudo-contraction `T` at
fixed point `xStar` with modulus `c`, bounded delays `IsARockDelaySet τ J`, step-size parameter
`h ∈ (0, 1]`, step size `γ = h / (1 + 5 * Γ)` with `Γ = τ / m + √(τ / m)`, and mutually
independent uniformly distributed block choices `idx`,
`𝔼[‖x k - xStar‖ ^ 2] ≤ (1 - h * (1 - c ^ 2) / (m * (1 + 6 * Γ))) ^ k * ‖x₀ - xStar‖ ^ 2`
for all `k : ℕ`. -/
theorem arock_linear_rate {τ : ℕ} {T : PiLp 2 B → PiLp 2 B} {xStar : PiLp 2 B}
    {c h : ℝ} (hT : IsEuclidPseudoContraction T xStar c) {J : ℕ → Finset ℕ}
    (hJ : IsARockDelaySet τ J) (hh₀ : 0 < h) (hh₁ : h ≤ 1) (x₀ : PiLp 2 B)
    {idx : ℕ → Ω → Fin m} [∀ i, CompleteSpace (B i)] (hind : iIndepFun idx μ)
    (hmeas : ∀ j, Measurable (idx j))
    (hmap : ∀ j, μ.map (idx j) = ProbabilityTheory.uniformOn (Set.univ : Set (Fin m)))
    (k : ℕ) :
    ∫ ω, ‖arockIter (fun x ↦ x - T x) J
        (h / (1 + 5 * ((τ : ℝ) / m + Real.sqrt ((τ : ℝ) / m)))) x₀ idx k ω - xStar‖ ^ 2 ∂μ ≤
      (1 - h * (1 - c ^ 2) /
          ((m : ℝ) * (1 + 6 * ((τ : ℝ) / m + Real.sqrt ((τ : ℝ) / m))))) ^ k *
        ‖x₀ - xStar‖ ^ 2 := by
  let S : PiLp 2 B → PiLp 2 B := fun x ↦ x - T x
  let Γ : ℝ := (τ : ℝ) / m + Real.sqrt ((τ : ℝ) / m)
  let γ : ℝ := h / (1 + 5 * Γ)
  let V : ℕ → ℝ := fun n ↦ ∫ ω, ‖arockIter S J γ x₀ idx n ω - xStar‖ ^ 2 ∂μ
  let W : ℕ → ℝ := fun n ↦ ∫ ω, ‖S (arockRead S J γ x₀ idx n ω)‖ ^ 2 ∂μ
  have hV_nonneg : ∀ n, 0 ≤ V n := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hW_nonneg : ∀ n, 0 ≤ W n := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hV₀ : V 0 = ‖x₀ - xStar‖ ^ 2 := by
    dsimp only [V]
    simp_rw [arockIter_zero]
    rw [integral_const, probReal_univ, one_smul]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hΓ_nonneg : 0 ≤ Γ := by dsimp only [Γ]; positivity
  have hγ_pos : 0 < γ := div_pos hh₀ (by linarith)
  have hc_bounds := isEuclidPseudoContraction_iff.mp hT
  have hc_pos : 0 < 1 - c ^ 2 := by nlinarith [hc_bounds.1, hc_bounds.2.1]
  have hc_le_one : 1 - c ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  rcases Nat.eq_zero_or_pos τ with rfl | hτ_pos
  · have hΓ0 : Γ = 0 := by simp [Γ]
    have hγh : γ = h := by simp [γ, hΓ0]
    have hstep : ∀ n, V (n + 1) ≤ (1 - h * (1 - c ^ 2) / (m : ℝ)) * V n := fun n ↦ by
      have hrec := arock_lyapunov_recurrence_zero hT hJ hγ_pos x₀ hind hmeas hmap n
      change V (n + 1) ≤ (1 - γ * (1 - c ^ 2) / (m : ℝ)) * V n -
        (γ / (m : ℝ)) * (1 - γ) * W n at hrec
      rw [hγh] at hrec
      have hdrop := mul_nonneg (mul_nonneg (div_nonneg hh₀.le hm_pos.le) (sub_nonneg.mpr hh₁))
        (hW_nonneg n)
      linarith
    have hq_nonneg : 0 ≤ 1 - h * (1 - c ^ 2) / (m : ℝ) := by
      rw [sub_nonneg, div_le_one hm_pos]
      nlinarith
    have hpow : ∀ n, V n ≤ (1 - h * (1 - c ^ 2) / (m : ℝ)) ^ n * ‖x₀ - xStar‖ ^ 2 := fun n ↦ by
      induction n with
      | zero => simp [hV₀]
      | succ n ih =>
        calc V (n + 1) ≤ (1 - h * (1 - c ^ 2) / (m : ℝ)) * V n := hstep n
          _ ≤ (1 - h * (1 - c ^ 2) / (m : ℝ)) *
                ((1 - h * (1 - c ^ 2) / (m : ℝ)) ^ n * ‖x₀ - xStar‖ ^ 2) :=
              mul_le_mul_of_nonneg_left ih hq_nonneg
          _ = (1 - h * (1 - c ^ 2) / (m : ℝ)) ^ (n + 1) * ‖x₀ - xStar‖ ^ 2 := by ring
    simpa [V, S, Γ, γ, hΓ0] using hpow k
  · obtain ⟨hp_pos, hq_pos, hq_lt_one, hτ_le⟩ :=
      arock_delayed_sum_cond (m := m) hτ_pos.ne' hc_bounds.1 hc_bounds.2.1 hh₀ hh₁
    let q : ℝ := 1 - γ * (1 - c ^ 2) / ((m : ℝ) * (1 + γ * Γ))
    let p : ℝ := (2 * γ ^ 2 / ((m : ℝ) * (τ : ℝ))) * Γ
    let r : ℝ := (γ / (m : ℝ)) * (1 - γ * (1 + Γ)) + p
    have hrec_seq : ∀ n,
        (0 : ℝ) + V (n + 1) ≤
          q * V n + p * (∑ l ∈ Finset.Icc (n - τ) n, W l) - r * W n + 0 := fun n ↦ by
      have hrec := arock_lyapunov_recurrence hτ_pos hT hJ hγ_pos x₀ hind hmeas hmap n
      have hIcc : ∑ l ∈ Finset.Icc (n - τ) n, W l =
          (∑ l ∈ Finset.Ico (n - τ) n, W l) + W n := by
        rw [← Finset.insert_right_Ico (Nat.sub_le n τ),
          Finset.sum_insert Finset.right_notMem_Ico]
        ring
      dsimp only [V, W, q, p, r]
      rw [hIcc]
      linarith
    have hseq_rate : ∀ n, V n ≤ q ^ n * ‖x₀ - xStar‖ ^ 2 := fun n ↦ by
      cases n with
      | zero => simp [hV₀]
      | succ K =>
        have hmain := (le_and_sum_div_le_of_delayed_sum (q := fun _ ↦ q) (e := fun _ ↦ 0)
          hV_nonneg hW_nonneg (fun _ ↦ le_rfl) hp_pos hq_pos hq_lt_one (fun _ ↦ le_rfl)
          (fun _ ↦ le_rfl) hτ_le hrec_seq K).1
        simp only [cumProd_const, zero_div, Finset.sum_const_zero, add_zero, hV₀] at hmain
        exact hmain
    have hq_le_target : q ≤ 1 - h * (1 - c ^ 2) / ((m : ℝ) * (1 + 6 * Γ)) := by
      have h15_pos : 0 < 1 + 5 * Γ := by linarith
      have hden_le : (m : ℝ) * (1 + γ * Γ) * (1 + 5 * Γ) ≤ (m : ℝ) * (1 + 6 * Γ) := by
        have hγ_ident : γ * (1 + 5 * Γ) = h := div_mul_cancel₀ h h15_pos.ne'
        have h1 : (1 + γ * Γ) * (1 + 5 * Γ) = 1 + 5 * Γ + h * Γ := by
          calc (1 + γ * Γ) * (1 + 5 * Γ) = 1 + 5 * Γ + (γ * (1 + 5 * Γ)) * Γ := by ring
            _ = 1 + 5 * Γ + h * Γ := by rw [hγ_ident]
        nlinarith [mul_le_mul_of_nonneg_right hh₁ hΓ_nonneg]
      have hq_rew : q = 1 - h * (1 - c ^ 2) / ((m : ℝ) * (1 + γ * Γ) * (1 + 5 * Γ)) := by
        dsimp only [q, γ]
        have h15_ne : 1 + 5 * Γ ≠ 0 := h15_pos.ne'
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        have h1g_ne : 1 + h / (1 + 5 * Γ) * Γ ≠ 0 := by positivity
        field_simp
      rw [hq_rew]
      linarith [div_le_div_of_nonneg_left (mul_nonneg hh₀.le hc_pos.le)
        (by positivity : 0 < (m : ℝ) * (1 + γ * Γ) * (1 + 5 * Γ)) hden_le]
    exact (hseq_rate k).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq_pos.le hq_le_target k) (sq_nonneg _))

/-- Iteration complexity of ARock: for a Euclidean pseudo-contraction `T` at fixed point `xStar`
with modulus `c`, bounded delays `IsARockDelaySet τ J`, step-size parameter `h ∈ (0, 1]`, target
accuracy `0 < ε`, and mutually independent uniformly distributed block choices `idx`,
`𝔼[‖x k - xStar‖ ^ 2] ≤ ε` whenever
`k ≥ (m * (1 + 6 * Γ)) / (h * (1 - c ^ 2)) * log (‖x₀ - xStar‖ ^ 2 / ε)` with
`Γ = τ / m + √(τ / m)`. -/
theorem arock_iteration_complexity {τ : ℕ} {T : PiLp 2 B → PiLp 2 B} {xStar : PiLp 2 B}
    {c h ε : ℝ} (hT : IsEuclidPseudoContraction T xStar c) {J : ℕ → Finset ℕ}
    (hJ : IsARockDelaySet τ J) (hh₀ : 0 < h) (hh₁ : h ≤ 1) (hε : 0 < ε) (x₀ : PiLp 2 B)
    {idx : ℕ → Ω → Fin m} [∀ i, CompleteSpace (B i)] (hind : iIndepFun idx μ)
    (hmeas : ∀ j, Measurable (idx j))
    (hmap : ∀ j, μ.map (idx j) = ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) {k : ℕ}
    (hk :
      ((m : ℝ) * (1 + 6 * ((τ : ℝ) / m + Real.sqrt ((τ : ℝ) / m)))) / (h * (1 - c ^ 2)) *
        Real.log (‖x₀ - xStar‖ ^ 2 / ε) ≤ (k : ℝ)) :
    ∫ ω, ‖arockIter (fun x ↦ x - T x) J
        (h / (1 + 5 * ((τ : ℝ) / m + Real.sqrt ((τ : ℝ) / m)))) x₀ idx k ω - xStar‖ ^ 2 ∂μ ≤
      ε := by
  let Γ : ℝ := (τ : ℝ) / m + Real.sqrt ((τ : ℝ) / m)
  let ρ : ℝ := 1 - h * (1 - c ^ 2) / ((m : ℝ) * (1 + 6 * Γ))
  have hrate := arock_linear_rate hT hJ hh₀ hh₁ x₀ hind hmeas hmap k
  rcases eq_or_lt_of_le (sq_nonneg ‖x₀ - xStar‖) with hx₀ | hx₀_pos
  · rw [← hx₀, mul_zero] at hrate
    exact hrate.trans hε.le
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    have hΓ_nonneg : 0 ≤ Γ := by dsimp only [Γ]; positivity
    have hc_bounds := isEuclidPseudoContraction_iff.mp hT
    have hc_pos : 0 < 1 - c ^ 2 := by nlinarith [hc_bounds.1, hc_bounds.2.1]
    have hc_le_one : 1 - c ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
    have hden_pos : 0 < (m : ℝ) * (1 + 6 * Γ) := by positivity
    have hnum_pos : 0 < h * (1 - c ^ 2) := mul_pos hh₀ hc_pos
    have hρ_nonneg : 0 ≤ ρ := by
      have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast NeZero.pos m
      have hnum_le : h * (1 - c ^ 2) ≤ (m : ℝ) * (1 + 6 * Γ) := by nlinarith
      dsimp only [ρ]
      rw [sub_nonneg, div_le_one hden_pos]
      exact hnum_le
    cases k with
    | zero =>
      have hk0 : ((m : ℝ) * (1 + 6 * Γ)) / (h * (1 - c ^ 2)) *
          Real.log (‖x₀ - xStar‖ ^ 2 / ε) ≤ 0 := by simpa [Γ] using hk
      have hlog_nonpos : Real.log (‖x₀ - xStar‖ ^ 2 / ε) ≤ 0 :=
        nonpos_of_mul_nonpos_right hk0 (div_pos hden_pos hnum_pos)
      have hx_le : ‖x₀ - xStar‖ ^ 2 ≤ ε :=
        (div_le_one hε).mp ((Real.log_nonpos_iff (div_pos hx₀_pos hε).le).mp hlog_nonpos)
      change _ ≤ ε
      calc _ ≤ ρ ^ 0 * ‖x₀ - xStar‖ ^ 2 := hrate
        _ = ‖x₀ - xStar‖ ^ 2 := by simp
        _ ≤ ε := hx_le
    | succ n =>
      rcases eq_or_lt_of_le hρ_nonneg with hρ0 | hρ_pos
      · have hpow0 : ρ ^ (n + 1) = 0 := by rw [← hρ0, zero_pow (Nat.succ_ne_zero n)]
        change _ ≤ ε
        calc _ ≤ ρ ^ (n + 1) * ‖x₀ - xStar‖ ^ 2 := hrate
          _ = 0 := by rw [hpow0, zero_mul]
          _ ≤ ε := hε.le
      · have hlog_ρ : Real.log ρ ≤ -(h * (1 - c ^ 2) / ((m : ℝ) * (1 + 6 * Γ))) := by
          have h1 := Real.log_le_sub_one_of_pos hρ_pos
          dsimp only [ρ] at h1 ⊢
          linarith
        have hmul_log : ((n + 1 : ℕ) : ℝ) * Real.log ρ ≤
            -((n + 1 : ℕ) : ℝ) * (h * (1 - c ^ 2) / ((m : ℝ) * (1 + 6 * Γ))) := by
          linarith [mul_le_mul_of_nonneg_left hlog_ρ (Nat.cast_nonneg (n + 1))]
        have hk_rearr : Real.log (‖x₀ - xStar‖ ^ 2 / ε) ≤
            ((n + 1 : ℕ) : ℝ) * (h * (1 - c ^ 2) / ((m : ℝ) * (1 + 6 * Γ))) := by
          have h1 := mul_le_mul_of_nonneg_left hk (div_nonneg hnum_pos.le hden_pos.le)
          have hcancel : (h * (1 - c ^ 2)) / ((m : ℝ) * (1 + 6 * Γ)) *
              (((m : ℝ) * (1 + 6 * Γ)) / (h * (1 - c ^ 2)) *
                Real.log (‖x₀ - xStar‖ ^ 2 / ε)) = Real.log (‖x₀ - xStar‖ ^ 2 / ε) := by
            field_simp [hnum_pos.ne', hden_pos.ne']
          rw [hcancel] at h1
          linarith
        have hlog_exp : ((n + 1 : ℕ) : ℝ) * Real.log ρ ≤ Real.log (ε / ‖x₀ - xStar‖ ^ 2) := by
          rw [Real.log_div hε.ne' hx₀_pos.ne',
            ← neg_sub (Real.log (‖x₀ - xStar‖ ^ 2)) (Real.log ε),
            ← Real.log_div hx₀_pos.ne' hε.ne']
          linarith
        have hexp_le : ρ ^ (n + 1) ≤ ε / ‖x₀ - xStar‖ ^ 2 := by
          have hexp := Real.exp_le_exp.mpr hlog_exp
          rwa [Real.exp_nat_mul, Real.exp_log hρ_pos, Real.exp_log (div_pos hε hx₀_pos)] at hexp
        exact hrate.trans ((le_div_iff₀ hx₀_pos).mp hexp_le)

end ARockConvergence

section AsynchronousCoordinateDescent

section SeparableRegularizer

variable {m : ℕ} {B : Fin m → Type*}

private lemma sum_ereal_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, EReal.add_ne_bot_iff]
    exact ⟨hf a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma sum_ereal_ne_top {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊤) : ∑ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact EReal.add_ne_top (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma mem_sum_ereal_ne_top_of_sum_ne_top {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hbot : ∀ i ∈ s, f i ≠ ⊥) (htop : ∑ i ∈ s, f i ≠ ⊤) : ∀ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i hi; simp at hi
  | @insert a s has ih =>
    rw [Finset.sum_insert has] at htop
    have ha_nb := hbot a (Finset.mem_insert_self a s)
    have hs_nb := sum_ereal_ne_bot s f fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi)
    have ha_nt : f a ≠ ⊤ := fun ha ↦ by
      rw [ha, EReal.top_add_of_ne_bot hs_nb] at htop
      exact htop rfl
    have hs_nt : ∑ i ∈ s, f i ≠ ⊤ := fun hs ↦ by
      rw [hs, EReal.add_top_of_ne_bot ha_nb] at htop
      exact htop rfl
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact ha_nt
    · exact ih (fun j hj ↦ hbot j (Finset.mem_insert_of_mem hj)) hs_nt i his

private lemma sum_ereal_coe_toReal {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hbot : ∀ i ∈ s, f i ≠ ⊥) (htop : ∀ i ∈ s, f i ≠ ⊤) :
    ∑ i ∈ s, f i = ((∑ i ∈ s, (f i).toReal : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, EReal.coe_add,
      EReal.coe_toReal (htop a (Finset.mem_insert_self a s))
        (hbot a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ htop i (Finset.mem_insert_of_mem hi))]

/-- A coordinatewise separable sum `x ↦ ∑ i, r i (x i)` on `PiLp 2 B` is proper whenever each
component functional `r i : B i → EReal` is proper. -/
theorem isProper_sum_piLp {r : (i : Fin m) → B i → EReal}
    (hr : ∀ i, TauCeti.IsProper (r i)) :
    TauCeti.IsProper (fun x : PiLp 2 B ↦ ∑ i : Fin m, r i (x i)) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun x ↦ sum_ereal_ne_bot Finset.univ _ fun i _ ↦ (hr i).ne_bot (x i), ?_⟩
  choose v hv using fun i ↦ (hr i).exists_ne_top
  exact ⟨WithLp.toLp 2 v, sum_ereal_ne_top Finset.univ _ fun i _ ↦ by simpa using hv i⟩

/-- A coordinatewise separable sum `x ↦ ∑ i, r i (x i)` on `PiLp 2 B` is lower semicontinuous
whenever each component functional `r i` never takes `⊥` and is lower semicontinuous. -/
theorem lowerSemicontinuous_sum_piLp [∀ i, NormedAddCommGroup (B i)]
    {r : (i : Fin m) → B i → EReal} (hbot : ∀ i v, r i v ≠ ⊥)
    (hlsc : ∀ i, LowerSemicontinuous (r i)) :
    LowerSemicontinuous (fun x : PiLp 2 B ↦ ∑ i : Fin m, r i (x i)) := by
  have hcomp : ∀ i : Fin m, LowerSemicontinuous (fun x : PiLp 2 B ↦ r i (x i)) := fun i ↦
    (hlsc i).comp (PiLp.continuous_apply 2 B i)
  have hind : ∀ s : Finset (Fin m),
      LowerSemicontinuous (fun x : PiLp 2 B ↦ ∑ i ∈ s, r i (x i)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using lowerSemicontinuous_const
    | @insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      exact (hcomp a).add' ih fun x ↦ EReal.continuousAt_add
        (.inr (sum_ereal_ne_bot s (fun i ↦ r i (x i)) fun i _ ↦ hbot i (x i)))
        (.inl (hbot a (x a)))
  exact hind Finset.univ

/-- A coordinatewise separable sum `x ↦ ∑ i, r i (x i)` on `PiLp 2 B` has convex real epigraph
whenever each component functional `r i` avoids `⊥` and has convex real epigraph. -/
theorem convex_epigraph_sum_piLp [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]
    {r : (i : Fin m) → B i → EReal} (hbot : ∀ i v, r i v ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {p : B i × ℝ | r i p.1 ≤ p.2}) :
    Convex ℝ {p : PiLp 2 B × ℝ | (∑ i : Fin m, r i (p.1 i)) ≤ p.2} := by
  rintro ⟨x, tx⟩ hx ⟨y, ty⟩ hy a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hx hy ⊢
  have hx_i : ∀ i : Fin m, r i (x i) ≠ ⊤ := fun i ↦
    mem_sum_ereal_ne_top_of_sum_ne_top Finset.univ (fun j ↦ r j (x j))
      (fun j _ ↦ hbot j (x j)) (ne_top_of_le_ne_top (EReal.coe_ne_top tx) hx) i (Finset.mem_univ i)
  have hy_i : ∀ i : Fin m, r i (y i) ≠ ⊤ := fun i ↦
    mem_sum_ereal_ne_top_of_sum_ne_top Finset.univ (fun j ↦ r j (y j))
      (fun j _ ↦ hbot j (y j)) (ne_top_of_le_ne_top (EReal.coe_ne_top ty) hy) i (Finset.mem_univ i)
  have hx_real : (∑ i : Fin m, (r i (x i)).toReal) ≤ tx := by
    rw [sum_ereal_coe_toReal Finset.univ (fun i ↦ r i (x i))
      (fun i _ ↦ hbot i (x i)) (fun i _ ↦ hx_i i), EReal.coe_le_coe_iff] at hx
    exact hx
  have hy_real : (∑ i : Fin m, (r i (y i)).toReal) ≤ ty := by
    rw [sum_ereal_coe_toReal Finset.univ (fun i ↦ r i (y i))
      (fun i _ ↦ hbot i (y i)) (fun i _ ↦ hy_i i), EReal.coe_le_coe_iff] at hy
    exact hy
  have hterm : ∀ i : Fin m, r i ((a • x + b • y) i) ≤
      ((a * (r i (x i)).toReal + b * (r i (y i)).toReal : ℝ) : EReal) := fun i ↦ by
    have hxi : (x i, (r i (x i)).toReal) ∈ {p : B i × ℝ | r i p.1 ≤ p.2} :=
      EReal.le_coe_toReal (hx_i i)
    have hyi : (y i, (r i (y i)).toReal) ∈ {p : B i × ℝ | r i p.1 ≤ p.2} :=
      EReal.le_coe_toReal (hy_i i)
    have hc := (hconv i) hxi hyi ha hb hab
    simpa only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] using hc
  calc ∑ i : Fin m, r i ((a • x + b • y) i)
      ≤ ∑ i : Fin m, ((a * (r i (x i)).toReal + b * (r i (y i)).toReal : ℝ) : EReal) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ((∑ i : Fin m, (a * (r i (x i)).toReal + b * (r i (y i)).toReal) : ℝ) : EReal) := by
        rw [sum_ereal_coe_toReal Finset.univ _
          (fun _ _ ↦ EReal.coe_ne_bot _) (fun _ _ ↦ EReal.coe_ne_top _)]
        simp_rw [EReal.toReal_coe]
    _ = ((a * (∑ i : Fin m, (r i (x i)).toReal) +
          b * (∑ i : Fin m, (r i (y i)).toReal) : ℝ) : EReal) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ((a * tx + b * ty : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]
        nlinarith

/-- Separable proximal decomposition: for `R(x) = ∑ i, r i (x i)` with each `r i` proper, lower
semicontinuous, and epigraph-convex on a Hilbert space `B i`, the `i`-th coordinate of
`prox_{α R}(y)` equals `prox_{α r_i}(y_i)`. -/
theorem proximalMap_sum_piLp_apply [∀ i, NormedAddCommGroup (B i)]
    [∀ i, InnerProductSpace ℝ (B i)] [∀ i, CompleteSpace (B i)]
    {r : (i : Fin m) → B i → EReal} (hr_proper : ∀ i, TauCeti.IsProper (r i))
    (hr_lsc : ∀ i, LowerSemicontinuous (r i))
    (hr_conv : ∀ i, Convex ℝ {p : B i × ℝ | r i p.1 ≤ p.2})
    {α : ℝ≥0} (hα : 0 < α) (y : PiLp 2 B) (i : Fin m) :
    TauCeti.proximalMap (fun x : PiLp 2 B ↦ ∑ j : Fin m, r j (x j)) α y i =
      TauCeti.proximalMap (r i) α (y i) := by
  let R : PiLp 2 B → EReal := fun x ↦ ∑ j : Fin m, r j (x j)
  let p : PiLp 2 B := WithLp.toLp 2 (fun j ↦ TauCeti.proximalMap (r j) α (y j))
  have hR_proper : TauCeti.IsProper R := isProper_sum_piLp hr_proper
  have hR_lsc : LowerSemicontinuous R :=
    lowerSemicontinuous_sum_piLp (fun j v ↦ (hr_proper j).ne_bot v) hr_lsc
  have hR_conv : Convex ℝ {q : PiLp 2 B × ℝ | R q.1 ≤ q.2} :=
    convex_epigraph_sum_piLp (fun j v ↦ (hr_proper j).ne_bot v) hr_conv
  have hp_mem : p ∈ TauCeti.moreauYosidaResolvent R α y := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα, dist_eq_norm, dist_eq_norm]
    have hnorm_eq : ∀ w : PiLp 2 B, ((‖y - w‖ ^ 2 / (2 * (α : ℝ)) : ℝ) : EReal) =
        ∑ j : Fin m, ((‖y j - w j‖ ^ 2 / (2 * (α : ℝ)) : ℝ) : EReal) := fun w ↦ by
      rw [sum_ereal_coe_toReal Finset.univ _
        (fun _ _ ↦ EReal.coe_ne_bot _) (fun _ _ ↦ EReal.coe_ne_top _)]
      simp only [EReal.toReal_coe, PiLp.norm_sq_eq_of_L2, Finset.sum_div, PiLp.sub_apply]
    rw [hnorm_eq p, hnorm_eq z]
    dsimp only [R]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hpj := TauCeti.proximalMap_mem_moreauYosidaResolvent (hr_proper j) (hr_conv j)
      (hr_lsc j) hα (y j)
    simpa only [p, dist_eq_norm] using
      TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hα hpj (z j)
  rw [← (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hR_proper hR_conv hR_lsc hα).mpr
    hp_mem]

end SeparableRegularizer

section ProxGradContraction

/-- Proximal-gradient contraction for strongly convex composite objectives: if `F : H → ℝ` is
`μsc`-strongly convex and `L`-smooth with gradient `gradF` (`0 < μsc`, `0 < L`), `R : H → EReal` is
proper, lower semicontinuous, and epigraph-convex, and `xStar` globally minimizes
`TauCeti.erealCompositeObj F R`, then `TauCeti.proxGradStep gradF R ⟨2 / (μsc + L), _⟩` is a
Euclidean pseudo-contraction at `xStar` with contraction modulus `c = (Q - 1) / (Q + 1)` where
`Q = L / μsc`. -/
theorem isEuclidPseudoContraction_proxGradStep {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] {μsc L : ℝ}
    (hμ : 0 < μsc) (hL : 0 < L) {F : H → ℝ} {gradF : H → H} {R : H → EReal} {xStar : H}
    (hF_conv : StrongConvexOn Set.univ μsc F)
    (hF_smooth : TauCeti.HasLipschitzGrad L F gradF)
    (hR_proper : TauCeti.IsProper R) (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2})
    (hxStar : ∀ z : H, TauCeti.erealCompositeObj F R xStar ≤ TauCeti.erealCompositeObj F R z) :
    IsEuclidPseudoContraction
      (TauCeti.proxGradStep gradF R ⟨2 / (μsc + L), by positivity⟩)
      xStar ((L / μsc - 1) / (L / μsc + 1)) := by
  let α : ℝ≥0 := ⟨2 / (μsc + L), by positivity⟩
  let Q : ℝ := L / μsc
  have hα_pos : 0 < α := by
    change (0 : ℝ) < 2 / (μsc + L)
    positivity
  have hQ_ge_one : 1 ≤ Q := (one_le_div hμ).mpr (hF_conv.le_of_hasLipschitzGrad hF_smooth)
  have hc_lt_one : (Q - 1) / (Q + 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hfix : TauCeti.proxGradStep gradF R α xStar = xStar :=
    (TauCeti.proxGradStep_eq_self_iff_forall_erealCompositeObj_le hR_proper hR_lsc hR_conv hα_pos
      (hF_conv.convexOn fun _ ↦ by positivity) hF_smooth.hasFDerivAt xStar).mpr hxStar
  have hlip := TauCeti.lipschitzWith_proximalMap hR_proper hR_conv hR_lsc hα_pos
  rw [isEuclidPseudoContraction_iff]
  refine ⟨by positivity, hc_lt_one, hfix, fun x ↦ ?_⟩
  have hprox_le :
      ‖TauCeti.proxGradStep gradF R α x - TauCeti.proxGradStep gradF R α xStar‖ ≤
        ‖(x - (α : ℝ) • gradF x) - (xStar - (α : ℝ) • gradF xStar)‖ := by
    rw [TauCeti.proxGradStep_def, TauCeti.proxGradStep_def]
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      hlip.dist_le_mul (x - (α : ℝ) • gradF x) (xStar - (α : ℝ) • gradF xStar)
  have hgrad_le := TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad_of_nontrivial
    hμ hL hF_conv hF_smooth (show (0 : ℝ) ≤ (α : ℝ) from α.2)
    (show (α : ℝ) ≤ 2 / (μsc + L) from le_rfl) x xStar
  have hcoef_eq : 1 - μsc * (α : ℝ) = (Q - 1) / (Q + 1) := by
    change 1 - μsc * (2 / (μsc + L)) = (L / μsc - 1) / (L / μsc + 1)
    have hμ_ne : μsc ≠ 0 := hμ.ne'
    have hsum_ne : μsc + L ≠ 0 := (add_pos hμ hL).ne'
    field_simp
    ring
  rw [hfix] at hprox_le
  rw [hcoef_eq] at hgrad_le
  exact hprox_le.trans hgrad_le

/-- Active-block coordinate update of ARock for composite proximal-gradient splitting with a
coordinatewise separable regularizer `x ↦ ∑ j, r j (x j)`: at step `k`, the updated coordinate
`idx k ω` evaluates only the single-block proximal map `TauCeti.proximalMap (r (idx k ω)) α`. -/
theorem arockIter_succ_proxGradStep_sum_piLp {m : ℕ} {B : Fin m → Type*}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)] [∀ i, CompleteSpace (B i)]
    {Ω : Type*} (gradF : PiLp 2 B → PiLp 2 B) {r : (i : Fin m) → B i → EReal}
    (hr_proper : ∀ i, TauCeti.IsProper (r i)) (hr_lsc : ∀ i, LowerSemicontinuous (r i))
    (hr_conv : ∀ i, Convex ℝ {p : B i × ℝ | r i p.1 ≤ p.2})
    {α : ℝ≥0} (hα : 0 < α) (J : ℕ → Finset ℕ) (γ : ℝ) (x₀ : PiLp 2 B)
    (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) :
    let S : PiLp 2 B → PiLp 2 B :=
      fun x ↦ x - TauCeti.proxGradStep gradF (fun z : PiLp 2 B ↦ ∑ j : Fin m, r j (z j)) α x
    let xHat : PiLp 2 B := arockRead S J γ x₀ idx k ω
    arockIter S J γ x₀ idx (k + 1) ω (idx k ω) =
      arockIter S J γ x₀ idx k ω (idx k ω) -
        γ • (xHat (idx k ω) -
          TauCeti.proximalMap (r (idx k ω)) α
            (xHat (idx k ω) - (α : ℝ) • gradF xHat (idx k ω))) := by
  intro S xHat
  have hS : S xHat (idx k ω) =
      xHat (idx k ω) -
        TauCeti.proximalMap (r (idx k ω)) α
          (xHat (idx k ω) - (α : ℝ) • gradF xHat (idx k ω)) := by
    change (xHat - TauCeti.proxGradStep gradF (fun z : PiLp 2 B ↦ ∑ j : Fin m, r j (z j)) α xHat)
        (idx k ω) = _
    rw [PiLp.sub_apply, TauCeti.proxGradStep_def,
      proximalMap_sum_piLp_apply hr_proper hr_lsc hr_conv hα, PiLp.sub_apply, PiLp.smul_apply]
  rw [arockIter_succ_apply_self]
  change arockIter S J γ x₀ idx k ω (idx k ω) - γ • S xHat (idx k ω) = _
  rw [hS]

/-- Algebraic identity `1 - 4 * Q / (Q + 1) ^ 2 = ((Q - 1) / (Q + 1)) ^ 2` for `Q + 1 ≠ 0`,
reducing the single-block synchronous (`m = 1`, `τ = 0`, `h = 1`) proximal coordinate descent rate
factor to the squared proximal-gradient contraction modulus. -/
theorem one_sub_four_div_sq_eq {Q : ℝ} (hQ : Q + 1 ≠ 0) :
    1 - 4 * Q / (Q + 1) ^ 2 = ((Q - 1) / (Q + 1)) ^ 2 := by
  field_simp [hQ]
  ring

/-- Linear convergence rate of asynchronous proximal coordinate descent: under `μsc`-strong
convexity and `L`-smoothness of `F`, proper lower semicontinuous epigraph-convex `R`, global
minimizer `xStar` of `erealCompositeObj F R`, bounded delays `IsARockDelaySet τ J`, and mutually
independent uniformly distributed block choices `idx`, running ARock on
`S x = x - proxGradStep gradF R ⟨2 / (μsc + L), _⟩ x` with step size `γ = 1 / (1 + 5 * Γ)` yields
`𝔼[‖x k - xStar‖ ^ 2] ≤ (1 - 4 * Q / (m * (1 + 6 * Γ) * (Q + 1) ^ 2)) ^ k * ‖x₀ - xStar‖ ^ 2`,
where `Q = L / μsc` and `Γ = τ / m + √(τ / m)`. -/
theorem arock_coordDescent_rate {m τ : ℕ} [NeZero m] {B : Fin m → Type*}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)] [∀ i, CompleteSpace (B i)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {μsc L : ℝ} (hμ : 0 < μsc) (hL : 0 < L)
    {F : PiLp 2 B → ℝ} {gradF : PiLp 2 B → PiLp 2 B} {R : PiLp 2 B → EReal}
    {x₀ xStar : PiLp 2 B} (hF_conv : StrongConvexOn Set.univ μsc F)
    (hF_smooth : TauCeti.HasLipschitzGrad L F gradF)
    (hR_proper : TauCeti.IsProper R) (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {p : PiLp 2 B × ℝ | R p.1 ≤ p.2})
    (hxStar : ∀ z : PiLp 2 B,
      TauCeti.erealCompositeObj F R xStar ≤ TauCeti.erealCompositeObj F R z)
    {J : ℕ → Finset ℕ} (hJ : IsARockDelaySet τ J) {idx : ℕ → Ω → Fin m}
    (hind : iIndepFun idx μ) (hmeas : ∀ j, Measurable (idx j))
    (hmap : ∀ j, μ.map (idx j) = ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) (k : ℕ) :
    ∫ ω, ‖arockIter
          (fun x ↦ x - TauCeti.proxGradStep gradF R ⟨2 / (μsc + L), by positivity⟩ x)
          J (1 / (1 + 5 * ((τ : ℝ) / m + Real.sqrt ((τ : ℝ) / m)))) x₀ idx k ω -
        xStar‖ ^ 2 ∂μ ≤
      (1 - 4 * (L / μsc) /
          ((m : ℝ) * (1 + 6 * ((τ : ℝ) / m + Real.sqrt ((τ : ℝ) / m))) *
            (L / μsc + 1) ^ 2)) ^ k *
        ‖x₀ - xStar‖ ^ 2 := by
  let S : PiLp 2 B → PiLp 2 B :=
    fun x ↦ x - TauCeti.proxGradStep gradF R ⟨2 / (μsc + L), by positivity⟩ x
  let Γ : ℝ := (τ : ℝ) / m + Real.sqrt ((τ : ℝ) / m)
  let γ : ℝ := 1 / (1 + 5 * Γ)
  let Q : ℝ := L / μsc
  by_cases hsub : Subsingleton (PiLp 2 B)
  · have hx_eq : ∀ ω, arockIter S J γ x₀ idx k ω = xStar := fun _ ↦ Subsingleton.elim _ _
    have hx₀_eq : x₀ = xStar := Subsingleton.elim _ _
    change ∫ ω, ‖arockIter S J γ x₀ idx k ω - xStar‖ ^ 2 ∂μ ≤ _
    simp_rw [hx_eq]
    rw [hx₀_eq]
    simp
  · have hnt : Nontrivial (PiLp 2 B) := not_subsingleton_iff_nontrivial.mp hsub
    have hT := isEuclidPseudoContraction_proxGradStep hμ hL hF_conv hF_smooth hR_proper hR_lsc
      hR_conv hxStar
    have hrate := arock_linear_rate hT hJ zero_lt_one le_rfl x₀ hind hmeas hmap k
    have hQ_ge_one : 1 ≤ Q := (one_le_div hμ).mpr (hF_conv.le_of_hasLipschitzGrad hF_smooth)
    have hQ_pos : 0 < Q + 1 := by linarith
    have hc_sq : 1 * (1 - ((Q - 1) / (Q + 1)) ^ 2) / ((m : ℝ) * (1 + 6 * Γ)) =
        4 * Q / ((m : ℝ) * (1 + 6 * Γ) * (Q + 1) ^ 2) := by
      rw [← one_sub_four_div_sq_eq hQ_pos.ne', one_mul, sub_sub_cancel, div_div,
        mul_comm ((Q + 1) ^ 2)]
    rwa [hc_sq] at hrate

end ProxGradContraction

end AsynchronousCoordinateDescent

section Witness

/-- Concrete intended-domain non-vacuity witness on `PiLp 2 (fun _ : Fin 2 ↦ ℝ)` with
`Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2)))` and delay
`τ = 1`, instantiating both `arock_linear_rate` (at `T x = (1 / 2 : ℝ) • x`, `c = 1 / 2`,
`xStar = 0`) and `arock_coordDescent_rate` (at `Q = 1`, `F x = ‖x‖ ^ 2 / 2`, separable quadratic
`R`). -/
theorem arock_nonvacuity_witness :
    let B : Fin 2 → Type := fun _ ↦ ℝ
    let T : PiLp 2 B → PiLp 2 B := fun x ↦ (1 / 2 : ℝ) • x
    let R : PiLp 2 B → EReal := fun x ↦ ∑ i : Fin 2, ((‖x i‖ ^ 2 / 2 : ℝ) : EReal)
    let T_prox : PiLp 2 B → PiLp 2 B := TauCeti.proxGradStep id R ⟨2 / (1 + 1), by positivity⟩
    let J : ℕ → Finset ℕ := fun k ↦ if 0 < k then {k - 1} else ∅
    let Ω := ℕ → Fin 2
    let μ : Measure Ω :=
      Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2)))
    let idx : ℕ → Ω → Fin 2 := fun k ω ↦ ω k
    let x₀ : PiLp 2 B := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
    let Γ : ℝ := (1 : ℝ) / 2 + Real.sqrt ((1 : ℝ) / 2)
    let γ : ℝ := 1 / (1 + 5 * Γ)
    IsEuclidPseudoContraction T 0 (1 / 2) ∧
      IsARockDelaySet 1 J ∧
      iIndepFun idx μ ∧
      0 < ‖x₀ - 0‖ ^ 2 ∧
      (∀ k : ℕ,
        ∫ ω, ‖arockIter (fun x ↦ x - T x) J γ x₀ idx k ω - 0‖ ^ 2 ∂μ ≤
          (1 - 1 * (1 - (1 / 2 : ℝ) ^ 2) / ((2 : ℝ) * (1 + 6 * Γ))) ^ k * ‖x₀ - 0‖ ^ 2) ∧
      (∀ k : ℕ,
        ∫ ω, ‖arockIter (fun x ↦ x - T_prox x) J γ x₀ idx k ω - 0‖ ^ 2 ∂μ ≤
          (1 - 4 * (1 : ℝ) / ((2 : ℝ) * (1 + 6 * Γ) * (1 + 1) ^ 2)) ^ k * ‖x₀ - 0‖ ^ 2) := by
  intro B T R T_prox J Ω μ idx x₀ Γ γ
  let F : PiLp 2 B → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  have hT : IsEuclidPseudoContraction T 0 (1 / 2) := by
    rw [isEuclidPseudoContraction_iff]
    exact ⟨by norm_num, by norm_num, by simp [T], fun x ↦ by
      simp only [T, sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact le_rfl⟩
  have hJ : IsARockDelaySet 1 J := by
    rw [isARockDelaySet_iff]
    intro k j hj
    dsimp only [J] at hj
    split_ifs at hj with hk
    · rw [Finset.mem_singleton] at hj
      subst hj
      omega
    · simp at hj
  have hind : iIndepFun idx μ :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ) (a : Fin 2) ↦ a) fun _ ↦ measurable_id
  have hmeas : ∀ j, Measurable (idx j) := fun j ↦ measurable_pi_apply j
  have hmap : ∀ j, μ.map (idx j) = ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2)) :=
    fun j ↦ Measure.infinitePi_map_eval
      (fun _ : ℕ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))) j
  have hx₀ : 0 < ‖x₀ - 0‖ ^ 2 := by
    rw [sub_zero, PiLp.norm_sq_eq_of_L2]
    simp [x₀]
  have hF_conv : StrongConvexOn Set.univ 1 F := by
    have h1 := TauCeti.strongConvexOn_half_mul_norm_sq (E := PiLp 2 B) 1
    rwa [show (fun x : PiLp 2 B ↦ (1 : ℝ) / 2 * ‖x‖ ^ 2) = F by
      ext x; simp [F, div_eq_inv_mul, mul_comm]] at h1
  let r : (i : Fin 2) → B i → EReal := fun _ y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
  have hR_proper : TauCeti.IsProper R :=
    isProper_sum_piLp (r := r) fun _ ↦ TauCeti.isProper_half_norm_sq
  have hR_lsc : LowerSemicontinuous R := lowerSemicontinuous_sum_piLp (r := r)
    (fun _ v ↦ TauCeti.isProper_half_norm_sq.ne_bot v)
    fun _ ↦ TauCeti.lowerSemicontinuous_half_norm_sq
  have hR_conv : Convex ℝ {p : PiLp 2 B × ℝ | R p.1 ≤ p.2} := convex_epigraph_sum_piLp (r := r)
    (fun _ v ↦ TauCeti.isProper_half_norm_sq.ne_bot v)
    fun _ ↦ TauCeti.convex_epigraph_half_norm_sq
  have hxStar : ∀ z : PiLp 2 B,
      TauCeti.erealCompositeObj F R 0 ≤ TauCeti.erealCompositeObj F R z := fun z ↦ by
    rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def,
      show F 0 = 0 by simp [F], show R 0 = 0 by simp [R], EReal.coe_zero, zero_add]
    have h1 : (0 : EReal) ≤ (F z : EReal) := by
      rw [EReal.coe_nonneg]
      dsimp only [F]
      positivity
    have h2 : (0 : EReal) ≤ R z :=
      Finset.sum_nonneg fun _ _ ↦ by rw [EReal.coe_nonneg]; positivity
    simpa only [zero_add] using add_le_add h1 h2
  refine ⟨hT, hJ, hind, hx₀, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hlin := arock_linear_rate hT hJ zero_lt_one le_rfl x₀ hind hmeas hmap k
    simpa only [Nat.cast_one, Nat.cast_ofNat] using hlin
  · have hcd := arock_coordDescent_rate (μsc := 1) (L := 1) zero_lt_one zero_lt_one
      (F := F) (gradF := id) (R := R) (x₀ := x₀) (xStar := 0) hF_conv
      TauCeti.hasLipschitzGrad_half_norm_sq hR_proper hR_lsc hR_conv hxStar hJ hind hmeas hmap k
    simpa only [Nat.cast_one, Nat.cast_ofNat, div_one] using hcd

end Witness

end Papers.arxiv_2109_04522
