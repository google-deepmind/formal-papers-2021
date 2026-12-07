/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Dubois-Taine, Sharan Vaswani, Reza
   Babanezhad, Mark Schmidt, Simon Lacoste-Julien, "SVRG Meets AdaGrad: Painless Variance
   Reduction", arXiv:2102.09645 (v2), https://arxiv.org/abs/2102.09645. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09645.HelperLemmas

/-!
# Phase Transition in AdaGrad and AdaSVRG Inner-Loop Dynamics

Formalization of the two-phase gradient-norm dynamics of constant-step-size AdaGrad
(`thm:phase_trns`, `thm:phase_trns-general`) and its variance-reduced analogue for the inner loop
of AdaSVRG (`cor:phase_trns`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), from Section 4 (`Adaptive-Termination.tex`) and Appendix I
(`Proofs-Adaptive-termination.tex`) of *SVRG Meets AdaGrad: Painless Variance Reduction*
(`arXiv:2102.09645v2`).

## Main declarations

* `Papers.arxiv_2102_09645.thm_phase_trns_scalar_master`,
  `Papers.arxiv_2102_09645.thm_phase_trns_matrix_master`: anytime expected gradient-norm
  bounds for scalar, full-matrix, and diagonal constant-step-size AdaGrad valid for all `t ≤ T`
  and `0 ≤ σ`.
* `Papers.arxiv_2102_09645.thm_phase_trns_scalar`,
  `Papers.arxiv_2102_09645.thm_phase_trns_matrix`: phase-transition bounds at
  `adaPhaseT0Scalar` and `adaPhaseT0Mat`, covering deterministic (`σ = 0`), early (`t ≤ T₀`),
  and late (`T₀ ≤ t`) regimes with the repaired `O(1 + √(t - T₀))` and `O(√t)` bounds.
* `Papers.arxiv_2102_09645.cor_phase_trns_scalar_master`,
  `Papers.arxiv_2102_09645.cor_phase_trns_scalar`,
  `Papers.arxiv_2102_09645.cor_phase_trns_matrix_master`,
  `Papers.arxiv_2102_09645.cor_phase_trns_matrix`: anytime and two-phase gradient-norm bounds
  for the inner loop of scalar, full-matrix, and diagonal AdaSVRG derived directly from
  `svrgGrad_expected_norm_sq_le`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2102_09645

/-! ### Uniform Measure, Convexity, Variance Decomposition, and Algebraic Helpers -/

private lemma integral_unif_finset_sum {α ι : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset ι) (φ : ι → α → ℝ) :
    ∫ ω, (∑ k ∈ s, φ k ω) ∂(unifMeasure α) =
      ∑ k ∈ s, ∫ ω, φ k ω ∂(unifMeasure α) := by
  simp_rw [integral_unifMeasure_eq_avg]
  rw [Finset.sum_comm, Finset.mul_sum]

private lemma integral_unif_mono {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {φ ψ : α → ℝ} (h : ∀ ω, φ ω ≤ ψ ω) :
    ∫ ω, φ ω ∂(unifMeasure α) ≤ ∫ ω, ψ ω ∂(unifMeasure α) := by
  rw [integral_unifMeasure_eq_avg, integral_unifMeasure_eq_avg]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ h ω) (by positivity)

private lemma integral_unif_const_mul {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (c : ℝ) (φ : α → ℝ) :
    ∫ ω, (c * φ ω) ∂(unifMeasure α) = c * ∫ ω, φ ω ∂(unifMeasure α) := by
  rw [integral_unifMeasure_eq_avg, integral_unifMeasure_eq_avg, ← Finset.mul_sum]
  ring

private lemma integral_unif_add_const {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (φ : α → ℝ) (c : ℝ) :
    ∫ ω, (φ ω + c) ∂(unifMeasure α) = ∫ ω, φ ω ∂(unifMeasure α) + c := by
  rw [integral_unifMeasure_eq_avg, integral_unifMeasure_eq_avg, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

private lemma finiteSumObj_sub_le_inner_finiteSumGrad {d n : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hconv : ConvexOn ℝ univ (TauCeti.finiteSumObj f))
    (hFsmooth : TauCeti.HasLipschitzGrad Lmax (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (x wStar : EuclideanSpace ℝ (Fin d)) :
    TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f wStar ≤
      ⟪TauCeti.finiteSumGrad g x, x - wStar⟫ := by
  have htan := hconv.add_inner_le_of_hasFDerivAt (hFsmooth.hasFDerivAt x) wStar
  rw [show wStar - x = -(x - wStar) by abel, inner_neg_right] at htan
  linarith

private lemma avg_norm_sq_eq_var_add_norm_sq {d n : ℕ} (hn : 0 < n)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - TauCeti.finiteSumGrad g x‖ ^ 2 +
        ‖TauCeti.finiteSumGrad g x‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set gbar : EuclideanSpace ℝ (Fin d) := TauCeti.finiteSumGrad g x
  have hsum_zero : ∑ i : Fin n, (g i x - gbar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hsmul : (n : ℝ) • gbar = ∑ i : Fin n, g i x := by
      dsimp only [gbar]
      rw [TauCeti.finiteSumGrad_def, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
    rw [← Nat.cast_smul_eq_nsmul ℝ n gbar, hsmul, sub_self]
  have hsum_inner : ∑ i : Fin n, ⟪g i x - gbar, gbar⟫ = 0 := by
    rw [← sum_inner, hsum_zero, inner_zero_left]
  have hexp : ∑ i : Fin n, ‖g i x‖ ^ 2 =
      ∑ i : Fin n, ‖g i x - gbar‖ ^ 2 + (n : ℝ) * ‖gbar‖ ^ 2 := by
    have hpt : ∀ i : Fin n,
        ‖g i x‖ ^ 2 = ‖g i x - gbar‖ ^ 2 + 2 * ⟪g i x - gbar, gbar⟫ + ‖gbar‖ ^ 2 := by
      intro i
      simpa only [sub_add_cancel] using norm_add_sq_real (g i x - gbar) gbar
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_inner, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hexp, mul_add, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]

private lemma stochastic_grad_second_moment_le {d n : ℕ} (hn : 0 < n)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax σ : ℝ} (hFsmooth : TauCeti.HasLipschitzGrad Lmax (TauCeti.finiteSumObj f)
      (TauCeti.finiteSumGrad g))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hvar : ∀ x ∈ X, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - TauCeti.finiteSumGrad g x‖ ^ 2 ≤ σ ^ 2)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤
      σ ^ 2 + 2 * Lmax * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f wStar) := by
  rw [avg_norm_sq_eq_var_add_norm_sq hn g x]
  have h1 := hvar x hx
  have h2 := hFsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin x
  linarith

private lemma svrgGrad_avg_inner_eq {d n : ℕ} (hn : 0 < n)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w x wStar : EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪svrgGrad g w x i, x - wStar⟫ =
      ⟪TauCeti.finiteSumGrad g x, x - wStar⟫ := by
  rw [← sum_inner, ← real_inner_smul_left]
  congr 1
  simp only [svrgGrad_def]
  exact TauCeti.katyushaGradEst_avg_eq hn g w x

private lemma finiteSumGrad_inner_eq {d n : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x wStar : EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪g i x, x - wStar⟫ =
      ⟪TauCeti.finiteSumGrad g x, x - wStar⟫ := by
  rw [← sum_inner, ← real_inner_smul_left, ← TauCeti.finiteSumGrad_def]

private lemma unif_adaGrad_subopt_le_inner {d n T : ℕ} (hn : 0 < n)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hconv : ConvexOn ℝ univ (TauCeti.finiteSumObj f))
    (hFsmooth : TauCeti.HasLipschitzGrad Lmax (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (wStar : EuclideanSpace ℝ (Fin d)) (xPt : (Fin T → Fin n) → EuclideanSpace ℝ (Fin d))
    (j : Fin T) (hupd : ∀ ω i, xPt (Function.update ω j i) = xPt ω) :
    ∫ ω, (TauCeti.finiteSumObj f (xPt ω) - TauCeti.finiteSumObj f wStar)
        ∂(unifMeasure (Fin T → Fin n)) ≤
      ∫ ω, ⟪g (ω j) (xPt ω), xPt ω - wStar⟫ ∂(unifMeasure (Fin T → Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hstep :
      ∫ ω, ⟪g (ω j) (xPt ω), xPt ω - wStar⟫ ∂(unifMeasure (Fin T → Fin n)) =
        ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪g i (xPt ω), xPt ω - wStar⟫)
          ∂(unifMeasure (Fin T → Fin n)) := by
    simpa only [Fintype.card_fin] using
      integral_unifMeasure_step_eq xPt j hupd (fun x i ↦ ⟪g i x, x - wStar⟫)
  rw [hstep]
  refine integral_unif_mono fun ω ↦ ?_
  rw [finiteSumGrad_inner_eq]
  exact finiteSumObj_sub_le_inner_finiteSumGrad hconv hFsmooth (xPt ω) wStar

private lemma unif_adaGrad_norm_sq_le {d n T : ℕ} (hn : 0 < n)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax σ : ℝ}
    (hFsmooth : TauCeti.HasLipschitzGrad Lmax (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hvar : ∀ x ∈ X, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - TauCeti.finiteSumGrad g x‖ ^ 2 ≤ σ ^ 2)
    (xPt : (Fin T → Fin n) → EuclideanSpace ℝ (Fin d)) (hxPt : ∀ ω, xPt ω ∈ X)
    (j : Fin T) (hupd : ∀ ω i, xPt (Function.update ω j i) = xPt ω) :
    ∫ ω, ‖g (ω j) (xPt ω)‖ ^ 2 ∂(unifMeasure (Fin T → Fin n)) ≤
      σ ^ 2 + 2 * Lmax *
        ∫ ω, (TauCeti.finiteSumObj f (xPt ω) - TauCeti.finiteSumObj f wStar)
          ∂(unifMeasure (Fin T → Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hstep :
      ∫ ω, ‖g (ω j) (xPt ω)‖ ^ 2 ∂(unifMeasure (Fin T → Fin n)) =
        ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i (xPt ω)‖ ^ 2)
          ∂(unifMeasure (Fin T → Fin n)) := by
    simpa only [Fintype.card_fin] using
      integral_unifMeasure_step_eq xPt j hupd (fun x i ↦ ‖g i x‖ ^ 2)
  have hmono :
      ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i (xPt ω)‖ ^ 2)
          ∂(unifMeasure (Fin T → Fin n)) ≤
        ∫ ω, (2 * Lmax * (TauCeti.finiteSumObj f (xPt ω) - TauCeti.finiteSumObj f wStar) +
          σ ^ 2) ∂(unifMeasure (Fin T → Fin n)) := by
    refine integral_unif_mono fun ω ↦ ?_
    linarith [stochastic_grad_second_moment_le hn hFsmooth hmin hvar (hxPt ω)]
  conv_rhs at hmono => rw [integral_unif_add_const, integral_unif_const_mul]
  linarith

private lemma unif_svrgGrad_subopt_le_inner {d n m : ℕ} (hn : 0 < n)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hFconv : ConvexOn ℝ univ (TauCeti.finiteSumObj f))
    (hFsmooth : TauCeti.HasLipschitzGrad Lmax (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (w wStar : EuclideanSpace ℝ (Fin d)) (xPt : (Fin m → Fin n) → EuclideanSpace ℝ (Fin d))
    (j : Fin m) (hupd : ∀ ω i, xPt (Function.update ω j i) = xPt ω) :
    ∫ ω, (TauCeti.finiteSumObj f (xPt ω) - TauCeti.finiteSumObj f wStar)
        ∂(unifMeasure (Fin m → Fin n)) ≤
      ∫ ω, ⟪svrgGrad g w (xPt ω) (ω j), xPt ω - wStar⟫ ∂(unifMeasure (Fin m → Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hstep :
      ∫ ω, ⟪svrgGrad g w (xPt ω) (ω j), xPt ω - wStar⟫ ∂(unifMeasure (Fin m → Fin n)) =
        ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪svrgGrad g w (xPt ω) i, xPt ω - wStar⟫)
          ∂(unifMeasure (Fin m → Fin n)) := by
    simpa only [Fintype.card_fin] using
      integral_unifMeasure_step_eq xPt j hupd (fun x i ↦ ⟪svrgGrad g w x i, x - wStar⟫)
  rw [hstep]
  refine integral_unif_mono fun ω ↦ ?_
  rw [svrgGrad_avg_inner_eq hn g w (xPt ω) wStar]
  exact finiteSumObj_sub_le_inner_finiteSumGrad hFconv hFsmooth (xPt ω) wStar

private lemma unif_svrgGrad_norm_sq_le {d n m : ℕ} (hn : 0 < n)
    {Lmax : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (w : EuclideanSpace ℝ (Fin d)) (xPt : (Fin m → Fin n) → EuclideanSpace ℝ (Fin d))
    (j : Fin m) (hupd : ∀ ω i, xPt (Function.update ω j i) = xPt ω) :
    ∫ ω, ‖svrgGrad g w (xPt ω) (ω j)‖ ^ 2 ∂(unifMeasure (Fin m → Fin n)) ≤
      4 * Lmax * (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f wStar) +
        4 * Lmax *
          ∫ ω, (TauCeti.finiteSumObj f (xPt ω) - TauCeti.finiteSumObj f wStar)
            ∂(unifMeasure (Fin m → Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hstep :
      ∫ ω, ‖svrgGrad g w (xPt ω) (ω j)‖ ^ 2 ∂(unifMeasure (Fin m → Fin n)) =
        ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖svrgGrad g w (xPt ω) i‖ ^ 2)
          ∂(unifMeasure (Fin m → Fin n)) := by
    simpa only [Fintype.card_fin] using
      integral_unifMeasure_step_eq xPt j hupd (fun x i ↦ ‖svrgGrad g w x i‖ ^ 2)
  have hmono :
      ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖svrgGrad g w (xPt ω) i‖ ^ 2)
          ∂(unifMeasure (Fin m → Fin n)) ≤
        ∫ ω, (4 * Lmax * (TauCeti.finiteSumObj f (xPt ω) - TauCeti.finiteSumObj f wStar) +
          4 * Lmax * (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f wStar))
            ∂(unifMeasure (Fin m → Fin n)) := by
    refine integral_unif_mono fun ω ↦ ?_
    linarith [svrgGrad_expected_norm_sq_le hn hconv hsmooth hmin w (xPt ω)]
  conv_rhs at hmono => rw [integral_unif_add_const, integral_unif_const_mul]
  linarith

private lemma sqrt_add_le_sqrt_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  have hprod : 0 ≤ 2 * Real.sqrt x * Real.sqrt y := by positivity
  linarith

private lemma phase_trns_algebra {S E α κ : ℝ} (A b : ℝ)
    (hS : 0 ≤ S) (hα : 0 ≤ α) (hκ : 0 < κ) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hS_le : S ≤ α * Real.sqrt (A + 2 * κ * S + b))
    (hE_le : E ≤ A + 2 * κ * S + b) :
    Real.sqrt E ≤ Real.sqrt A + 2 * α * κ + Real.sqrt (2 * κ * α * Real.sqrt b + b) := by
  have hS_sq : S ^ 2 ≤ (2 * α ^ 2 * κ) * (S + (A + b) / (2 * κ)) := by
    have hsq1 : S ^ 2 ≤ (α * Real.sqrt (A + 2 * κ * S + b)) ^ 2 :=
      pow_le_pow_left₀ hS hS_le 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq1
    refine hsq1.trans_eq ?_
    field_simp [hκ.ne']
    ring
  have hquad := lem_quad_ineq_le (by positivity) (by positivity) hS_sq
  have hprod_eq : (2 * α ^ 2 * κ) * ((A + b) / (2 * κ)) = α ^ 2 * (A + b) := by
    field_simp [hκ.ne']
  rw [hprod_eq, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα] at hquad
  have hS_split : S ≤ 2 * α ^ 2 * κ + α * Real.sqrt A + α * Real.sqrt b := by
    have h1 := sqrt_add_le_sqrt_add_sqrt hA hb
    nlinarith
  have hE_sq : E ≤ (Real.sqrt A + 2 * α * κ) ^ 2 + (2 * κ * α * Real.sqrt b + b) := by
    have hE1 : E ≤ A + 2 * κ * (2 * α ^ 2 * κ + α * Real.sqrt A + α * Real.sqrt b) + b := by
      nlinarith
    have hsq_A : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
    have hcross : 0 ≤ 2 * α * κ * Real.sqrt A := by positivity
    calc
      E ≤ A + 2 * κ * (2 * α ^ 2 * κ + α * Real.sqrt A + α * Real.sqrt b) + b := hE1
      _ = Real.sqrt A ^ 2 + 2 * α * κ * Real.sqrt A + 4 * α ^ 2 * κ ^ 2 +
            (2 * κ * α * Real.sqrt b + b) := by
          rw [hsq_A]; ring
      _ ≤ Real.sqrt A ^ 2 + 4 * α * κ * Real.sqrt A + 4 * α ^ 2 * κ ^ 2 +
            (2 * κ * α * Real.sqrt b + b) := by linarith
      _ = (Real.sqrt A + 2 * α * κ) ^ 2 + (2 * κ * α * Real.sqrt b + b) := by ring
  have hE_sqrt : Real.sqrt E ≤
      Real.sqrt ((Real.sqrt A + 2 * α * κ) ^ 2) + Real.sqrt (2 * κ * α * Real.sqrt b + b) :=
    (Real.sqrt_le_sqrt hE_sq).trans (sqrt_add_le_sqrt_add_sqrt (sq_nonneg _) (by positivity))
  rwa [Real.sqrt_sq (by positivity)] at hE_sqrt

private lemma unif_phase_trns_core {d n M t : ℕ} (hn : 0 < n)
    {fObj : EuclideanSpace ℝ (Fin d) → ℝ} {wStar : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn fObj univ wStar)
    (xPt gVec : (Fin M → Fin n) → ℕ → EuclideanSpace ℝ (Fin d))
    (acc : (Fin M → Fin n) → ℝ) (α κ c b : ℝ)
    (hα : 0 ≤ α) (hκ : 0 < κ) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hacc_nn : ∀ ω, 0 ≤ acc ω)
    (hacc_eq : ∀ ω, acc ω = ∑ s ∈ Finset.range t, ‖gVec ω s‖ ^ 2 + b)
    (hinner_le : ∀ ω, ∑ s ∈ Finset.range t, ⟪gVec ω s, xPt ω s - wStar⟫ ≤
      α * Real.sqrt (∑ s ∈ Finset.range t, ‖gVec ω s‖ ^ 2 + b))
    (hS_step : ∀ s ∈ Finset.range t,
      ∫ ω, (fObj (xPt ω s) - fObj wStar) ∂(unifMeasure (Fin M → Fin n)) ≤
        ∫ ω, ⟪gVec ω s, xPt ω s - wStar⟫ ∂(unifMeasure (Fin M → Fin n)))
    (hG_step : ∀ s ∈ Finset.range t,
      ∫ ω, ‖gVec ω s‖ ^ 2 ∂(unifMeasure (Fin M → Fin n)) ≤
        c + 2 * κ * ∫ ω, (fObj (xPt ω s) - fObj wStar) ∂(unifMeasure (Fin M → Fin n))) :
    ∫ ω, Real.sqrt (acc ω) ∂(unifMeasure (Fin M → Fin n)) ≤
      Real.sqrt ((t : ℝ) * c) + 2 * α * κ + Real.sqrt (2 * κ * α * Real.sqrt b + b) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let μ := unifMeasure (Fin M → Fin n)
  let S : ℝ := ∑ s ∈ Finset.range t, ∫ ω, (fObj (xPt ω s) - fObj wStar) ∂μ
  have hS_nn : 0 ≤ S := by
    refine Finset.sum_nonneg fun s _ ↦ ?_
    rw [integral_unifMeasure_eq_avg]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun ω _ ↦ sub_nonneg.2 (hmin (mem_univ (xPt ω s))))
  let E : ℝ := ∫ ω, acc ω ∂μ
  have hE_eq : E = ∫ ω, (∑ s ∈ Finset.range t, ‖gVec ω s‖ ^ 2) ∂μ + b := by
    have hpt : acc = fun ω ↦ (∑ s ∈ Finset.range t, ‖gVec ω s‖ ^ 2) + b := funext hacc_eq
    dsimp only [E]
    rw [hpt, integral_unif_add_const]
  have hE_le : E ≤ (t : ℝ) * c + 2 * κ * S + b := by
    rw [hE_eq, integral_unif_finset_sum]
    have hsum : ∑ s ∈ Finset.range t, ∫ ω, ‖gVec ω s‖ ^ 2 ∂μ ≤ (t : ℝ) * c + 2 * κ * S := by
      calc
        ∑ s ∈ Finset.range t, ∫ ω, ‖gVec ω s‖ ^ 2 ∂μ
            ≤ ∑ s ∈ Finset.range t, (c + 2 * κ * ∫ ω, (fObj (xPt ω s) - fObj wStar) ∂μ) :=
              Finset.sum_le_sum hG_step
        _ = (t : ℝ) * c + 2 * κ * S := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum]
    linarith
  have hS_le : S ≤ α * Real.sqrt ((t : ℝ) * c + 2 * κ * S + b) := by
    have hsum_inner : S ≤ ∫ ω, (∑ s ∈ Finset.range t, ⟪gVec ω s, xPt ω s - wStar⟫) ∂μ := by
      rw [integral_unif_finset_sum]
      exact Finset.sum_le_sum hS_step
    have h1 : ∫ ω, (∑ s ∈ Finset.range t, ⟪gVec ω s, xPt ω s - wStar⟫) ∂μ ≤
        ∫ ω, (α * Real.sqrt (∑ s ∈ Finset.range t, ‖gVec ω s‖ ^ 2 + b)) ∂μ :=
      integral_unif_mono hinner_le
    rw [integral_unif_const_mul] at h1
    have hjen := integral_sqrt_le_sqrt_integral
      (Z := fun ω ↦ ∑ s ∈ Finset.range t, ‖gVec ω s‖ ^ 2 + b)
      (fun ω ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hb)
    have hint_eq : ∫ ω, (∑ s ∈ Finset.range t, ‖gVec ω s‖ ^ 2 + b) ∂μ = E := by
      rw [integral_unif_add_const, hE_eq]
    rw [hint_eq] at hjen
    exact (hsum_inner.trans h1).trans
      (mul_le_mul_of_nonneg_left (hjen.trans (Real.sqrt_le_sqrt hE_le)) hα)
  have halg := phase_trns_algebra ((t : ℝ) * c) b hS_nn hα hκ
    (mul_nonneg (Nat.cast_nonneg t) hc) hb hS_le hE_le
  exact (integral_sqrt_le_sqrt_integral hacc_nn).trans halg

private lemma unif_adaGrad_phase_trns_core {d n T t : ℕ} (hn : 0 < n) (ht : t ≤ T)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax σ : ℝ} (hconv : ConvexOn ℝ univ (TauCeti.finiteSumObj f))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hL : 0 < Lmax) (hσ : 0 ≤ σ)
    (hvar : ∀ x ∈ X, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - TauCeti.finiteSumGrad g x‖ ^ 2 ≤ σ ^ 2)
    (xPt : (Fin T → Fin n) → ℕ → EuclideanSpace ℝ (Fin d))
    (acc : (Fin T → Fin n) → ℝ) (α b : ℝ) (hα : 0 ≤ α) (hb : 0 ≤ b)
    (hxmem : ∀ ω s, s ≤ t → xPt ω s ∈ X)
    (hupd : ∀ ω (j : Fin T) i s, s ≤ j.1 → xPt (Function.update ω j i) s = xPt ω s)
    (hacc_nn : ∀ ω, 0 ≤ acc ω)
    (hacc_eq : ∀ ω, acc ω =
      ∑ s ∈ Finset.range t, ‖if hs : s < T then g (ω ⟨s, hs⟩) (xPt ω s) else 0‖ ^ 2 + b)
    (hinner_le : ∀ ω, ∑ s ∈ Finset.range t,
        ⟪if hs : s < T then g (ω ⟨s, hs⟩) (xPt ω s) else 0, xPt ω s - wStar⟫ ≤
      α * Real.sqrt (∑ s ∈ Finset.range t,
        ‖if hs : s < T then g (ω ⟨s, hs⟩) (xPt ω s) else 0‖ ^ 2 + b)) :
    ∫ ω, Real.sqrt (acc ω) ∂(unifMeasure (Fin T → Fin n)) ≤
      σ * Real.sqrt t + 2 * α * Lmax + Real.sqrt (2 * Lmax * α * Real.sqrt b + b) := by
  have hFsmooth :
      TauCeti.HasLipschitzGrad Lmax (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) :=
    TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth
  let gVec : (Fin T → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) :=
    fun ω s ↦ if hs : s < T then g (ω ⟨s, hs⟩) (xPt ω s) else 0
  have hcore := unif_phase_trns_core hn hmin xPt gVec acc α Lmax (σ ^ 2) b hα hL
    (sq_nonneg _) hb hacc_nn hacc_eq hinner_le
    (fun s hs ↦ by
      have hsT : s < T := lt_of_lt_of_le (Finset.mem_range.mp hs) ht
      have hlhs : (fun ω ↦ ⟪gVec ω s, xPt ω s - wStar⟫) =
          fun ω ↦ ⟪g (ω ⟨s, hsT⟩) (xPt ω s), xPt ω s - wStar⟫ := by
        ext ω; dsimp only [gVec]; rw [dite_eq_left hsT]
      rw [hlhs]
      exact unif_adaGrad_subopt_le_inner hn hconv hFsmooth wStar (fun ω ↦ xPt ω s) ⟨s, hsT⟩
        fun ω i ↦ hupd ω ⟨s, hsT⟩ i s le_rfl)
    (fun s hs ↦ by
      have hst : s < t := Finset.mem_range.mp hs
      have hsT : s < T := lt_of_lt_of_le hst ht
      have hlhs : (fun ω ↦ ‖gVec ω s‖ ^ 2) = fun ω ↦ ‖g (ω ⟨s, hsT⟩) (xPt ω s)‖ ^ 2 := by
        ext ω; dsimp only [gVec]; rw [dite_eq_left hsT]
      rw [hlhs]
      exact unif_adaGrad_norm_sq_le hn hFsmooth hmin hvar (fun ω ↦ xPt ω s)
        (fun ω ↦ hxmem ω s hst.le) ⟨s, hsT⟩ fun ω i ↦ hupd ω ⟨s, hsT⟩ i s le_rfl)
  rwa [Real.sqrt_mul (Nat.cast_nonneg t), Real.sqrt_sq hσ, mul_comm (Real.sqrt t) σ] at hcore

private lemma unif_svrgGrad_phase_trns_core {d n m t : ℕ} (hn : 0 < n) (ht : t ≤ m)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (w : EuclideanSpace ℝ (Fin d)) (hL : 0 < Lmax)
    (xPt : (Fin m → Fin n) → ℕ → EuclideanSpace ℝ (Fin d))
    (acc : (Fin m → Fin n) → ℝ) (α b : ℝ) (hα : 0 ≤ α) (hb : 0 ≤ b)
    (hupd : ∀ ω (j : Fin m) i s, s ≤ j.1 → xPt (Function.update ω j i) s = xPt ω s)
    (hacc_nn : ∀ ω, 0 ≤ acc ω)
    (hacc_eq : ∀ ω, acc ω =
      ∑ s ∈ Finset.range t, ‖if hs : s < m then svrgGrad g w (xPt ω s) (ω ⟨s, hs⟩) else 0‖ ^ 2 +
        b)
    (hinner_le : ∀ ω, ∑ s ∈ Finset.range t,
        ⟪if hs : s < m then svrgGrad g w (xPt ω s) (ω ⟨s, hs⟩) else 0, xPt ω s - wStar⟫ ≤
      α * Real.sqrt (∑ s ∈ Finset.range t,
        ‖if hs : s < m then svrgGrad g w (xPt ω s) (ω ⟨s, hs⟩) else 0‖ ^ 2 + b)) :
    ∫ ω, Real.sqrt (acc ω) ∂(unifMeasure (Fin m → Fin n)) ≤
      2 * Real.sqrt (Lmax * (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f wStar) * t) +
        2 * α * (2 * Lmax) + Real.sqrt (2 * (2 * Lmax) * α * Real.sqrt b + b) := by
  have hFconv : ConvexOn ℝ univ (TauCeti.finiteSumObj f) := TauCeti.convexOn_finiteSumObj hconv
  have hFsmooth :
      TauCeti.HasLipschitzGrad Lmax (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) :=
    TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth
  let Δ : ℝ := TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f wStar
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.2 (hmin (mem_univ w))
  let gVec : (Fin m → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) :=
    fun ω s ↦ if hs : s < m then svrgGrad g w (xPt ω s) (ω ⟨s, hs⟩) else 0
  have hcore := unif_phase_trns_core hn hmin xPt gVec acc α (2 * Lmax) (4 * Lmax * Δ) b hα
    (by positivity) (by positivity) hb hacc_nn hacc_eq hinner_le
    (fun s hs ↦ by
      have hsm : s < m := lt_of_lt_of_le (Finset.mem_range.mp hs) ht
      have hlhs : (fun ω ↦ ⟪gVec ω s, xPt ω s - wStar⟫) =
          fun ω ↦ ⟪svrgGrad g w (xPt ω s) (ω ⟨s, hsm⟩), xPt ω s - wStar⟫ := by
        ext ω; dsimp only [gVec]; rw [dite_eq_left hsm]
      rw [hlhs]
      exact unif_svrgGrad_subopt_le_inner hn hFconv hFsmooth w wStar (fun ω ↦ xPt ω s) ⟨s, hsm⟩
        fun ω i ↦ hupd ω ⟨s, hsm⟩ i s le_rfl)
    (fun s hs ↦ by
      have hsm : s < m := lt_of_lt_of_le (Finset.mem_range.mp hs) ht
      have hlhs : (fun ω ↦ ‖gVec ω s‖ ^ 2) =
          fun ω ↦ ‖svrgGrad g w (xPt ω s) (ω ⟨s, hsm⟩)‖ ^ 2 := by
        ext ω; dsimp only [gVec]; rw [dite_eq_left hsm]
      rw [hlhs]
      refine (unif_svrgGrad_norm_sq_le hn hconv hsmooth hmin w (fun ω ↦ xPt ω s) ⟨s, hsm⟩
        fun ω i ↦ hupd ω ⟨s, hsm⟩ i s le_rfl).trans_eq ?_
      ring)
  have hA_eq : Real.sqrt ((t : ℝ) * (4 * Lmax * Δ)) = 2 * Real.sqrt (Lmax * Δ * t) := by
    rw [show (t : ℝ) * (4 * Lmax * Δ) = 2 ^ 2 * (Lmax * Δ * t) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rwa [hA_eq] at hcore

private lemma phase_trns_regime_bounds {E r B₁ B₂ t : ℝ}
    (hr : 0 ≤ r) (hB₁ : 0 ≤ B₁) (hB₁₂ : B₁ ≤ B₂)
    (hE : E ≤ r * Real.sqrt t + B₁) :
    (r = 0 → E ≤ B₁) ∧
    (0 < r → t ≤ B₂ ^ 2 / r ^ 2 → E ≤ 2 * B₂) ∧
    (0 < r → B₂ ^ 2 / r ^ 2 ≤ t →
      E ≤ 2 * B₂ + r * Real.sqrt (t - B₂ ^ 2 / r ^ 2) ∧ E ≤ 2 * r * Real.sqrt t) := by
  have hB₂ : 0 ≤ B₂ := hB₁.trans hB₁₂
  refine ⟨fun hr0 ↦ by simp only [hr0, zero_mul, zero_add] at hE; exact hE, ?_, ?_⟩
  · intro hr_pos hle
    have hmul : r ^ 2 * t ≤ B₂ ^ 2 := by
      rwa [le_div_iff₀ (sq_pos_of_pos hr_pos), mul_comm] at hle
    have hrt : r * Real.sqrt t ≤ B₂ := by
      have h1 := Real.sqrt_le_sqrt hmul
      rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr, Real.sqrt_sq hB₂] at h1
      exact h1
    linarith
  · intro hr_pos hge
    set T₀ : ℝ := B₂ ^ 2 / r ^ 2
    have hT₀_nn : 0 ≤ T₀ := by positivity
    have hsub_nn : 0 ≤ t - T₀ := sub_nonneg.2 hge
    have hT₀_mul : r * Real.sqrt T₀ = B₂ := by
      have hsq : r ^ 2 * T₀ = B₂ ^ 2 := by
        dsimp only [T₀]; field_simp [hr_pos.ne']
      rw [← Real.sqrt_sq hr, ← Real.sqrt_mul (sq_nonneg r), hsq, Real.sqrt_sq hB₂]
    have hsplit : r * Real.sqrt t ≤ B₂ + r * Real.sqrt (t - T₀) := by
      have h1 : Real.sqrt t ≤ Real.sqrt T₀ + Real.sqrt (t - T₀) := by
        conv_lhs => rw [show t = T₀ + (t - T₀) by ring]
        exact sqrt_add_le_sqrt_add_sqrt hT₀_nn hsub_nn
      calc
        r * Real.sqrt t ≤ r * (Real.sqrt T₀ + Real.sqrt (t - T₀)) :=
          mul_le_mul_of_nonneg_left h1 hr
        _ = B₂ + r * Real.sqrt (t - T₀) := by rw [mul_add, hT₀_mul]
    have hle_sqrt : B₂ ≤ r * Real.sqrt t := by
      have h1 : Real.sqrt T₀ ≤ Real.sqrt t := Real.sqrt_le_sqrt hge
      calc
        B₂ = r * Real.sqrt T₀ := hT₀_mul.symm
        _ ≤ r * Real.sqrt t := mul_le_mul_of_nonneg_left h1 hr
    exact ⟨by linarith, by linarith⟩

private lemma cor_phase_trns_regime {E Lmax Δ B : ℝ} {t : ℕ}
    (hL : 0 < Lmax) (hΔ_nn : 0 ≤ Δ) (hB : 0 ≤ B)
    (hmaster : E ≤ 2 * Real.sqrt (Lmax * Δ * t) + B) :
    let T₀ := B ^ 2 / (4 * Lmax) / Δ
    (Δ = 0 → E ≤ B) ∧
    (0 < Δ → (t : ℝ) ≤ T₀ → E ≤ 2 * B) ∧
    (0 < Δ → T₀ ≤ (t : ℝ) →
      E ≤ 2 * B + 2 * Real.sqrt (Lmax * Δ) * Real.sqrt ((t : ℝ) - T₀) ∧
        E ≤ 4 * Real.sqrt (Lmax * Δ * t)) := by
  intro T₀
  set r : ℝ := 2 * Real.sqrt (Lmax * Δ)
  have hr_nn : 0 ≤ r := by positivity
  have hmaster' : E ≤ r * Real.sqrt t + B := by
    refine hmaster.trans_eq ?_
    dsimp only [r]
    rw [Real.sqrt_mul (mul_nonneg hL.le hΔ_nn)]
    ring
  have hreg := phase_trns_regime_bounds hr_nn hB le_rfl hmaster'
  have hT₀_eq : B ^ 2 / r ^ 2 = T₀ := by
    dsimp only [r, T₀]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hL.le hΔ_nn)]
    by_cases hΔ0 : Δ = 0
    · simp [hΔ0]
    · field_simp [hL.ne', hΔ0]; ring
  refine ⟨fun heq ↦ hreg.1 (by simp [r, heq]), fun hΔ_pos hle ↦ ?_, fun hΔ_pos hge ↦ ?_⟩
  · exact hreg.2.1 (by dsimp only [r]; positivity) (by rwa [hT₀_eq])
  · have h2 := hreg.2.2 (by dsimp only [r]; positivity) (by rwa [hT₀_eq])
    rw [hT₀_eq] at h2
    refine ⟨h2.1, ?_⟩
    have hrt_eq : 2 * r * Real.sqrt t = 4 * Real.sqrt (Lmax * Δ * t) := by
      dsimp only [r]
      rw [show 2 * (2 * Real.sqrt (Lmax * Δ)) * Real.sqrt t =
        4 * (Real.sqrt (Lmax * Δ) * Real.sqrt t) by ring,
        ← Real.sqrt_mul (mul_nonneg hL.le hΔ_nn)]
    linarith [h2.2]

/-! ### Phase Transition in Pure AdaGrad (`thm:phase_trns`, `thm:phase_trns-general`) -/

/-- **Theorem `thm:phase_trns` (scalar master anytime inequality)**: for constant-step-size
scalar AdaGrad on a closed convex set `X` of diameter `D` containing an unconstrained global
minimizer `wStar` of `F = finiteSumObj f` (`ConvexOn` sum, `Lmax`-smooth components, and uniform
stochastic gradient variance bound `σ^2`), for all `t ≤ T` and `0 ≤ σ`,
`E[‖G_t‖_*] ≤ σ √t + ρ √Lmax`. -/
theorem thm_phase_trns_scalar_master {d n T t : ℕ} (hn : 0 < n) (ht : t ≤ T)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hconv : ConvexOn ℝ univ (TauCeti.finiteSumObj f))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar x₀ : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) (hx₀ : x₀ ∈ X)
    {η σ : ℝ} (hη : 0 < η) (hL : 0 < Lmax) (hσ : 0 ≤ σ)
    (hvar : ∀ x ∈ X,
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - TauCeti.finiteSumGrad g x‖ ^ 2 ≤ σ ^ 2) :
    ∫ ω, Real.sqrt (adaGradInnerScalar X g η x₀ ω t).2 ∂(unifMeasure (Fin T → Fin n)) ≤
      σ * Real.sqrt t + adaRho D η Lmax * Real.sqrt Lmax := by
  let xSeq : (Fin T → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun ω ↦ adaGradInnerScalar X g η x₀ ω
  let gVec : (Fin T → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) :=
    fun ω s ↦ if hs : s < T then g (ω ⟨s, hs⟩) (xSeq ω s).1 else 0
  have htraj : ∀ ω : Fin T → Fin n,
      (∀ s ≤ t, (xSeq ω s).1 ∈ X) ∧ 0 ≤ (xSeq ω t).2 ∧
        (xSeq ω t).2 = ∑ s ∈ Finset.range t, ‖gVec ω s‖ ^ 2 ∧
        ∑ s ∈ Finset.range t, ⟪gVec ω s, (xSeq ω s).1 - wStar⟫ ≤
          (1 / 2 : ℝ) * (D ^ 2 / η + 2 * η) *
            Real.sqrt (∑ s ∈ Finset.range t, ‖gVec ω s‖ ^ 2) := by
    intro ω
    refine scalarAdaTrajectory_inner_sum_le hXcl hXconv hdiam hwStar hη (gVec ω) (xSeq ω)
      (by simp [xSeq, hx₀]) (by simp [xSeq]) fun s hs ↦ ?_
    have hsT : s < T := lt_of_lt_of_le hs ht
    dsimp only [xSeq, gVec]
    rw [dite_eq_left hsT, adaGradInnerScalar_succ_of_lt _ _ _ _ _ hsT]
  let α : ℝ := (1 / 2 : ℝ) * (D ^ 2 / η + 2 * η)
  have hcore := unif_adaGrad_phase_trns_core hn ht hconv hsmooth hmin hL hσ hvar
    (fun ω s ↦ (xSeq ω s).1) (fun ω ↦ (xSeq ω t).2) α 0 (by positivity) le_rfl
    (fun ω s hs ↦ (htraj ω).1 s hs)
    (fun ω j i s hs ↦ congrArg Prod.fst (adaGradInnerScalar_update_of_le X g η x₀ ω j i s hs))
    (fun ω ↦ (htraj ω).2.1) (fun ω ↦ by simpa only [add_zero] using (htraj ω).2.2.1)
    (fun ω ↦ by simpa only [add_zero] using (htraj ω).2.2.2)
  have hρ_eq : 2 * α * Lmax = adaRho D η Lmax * Real.sqrt Lmax := by
    dsimp only [α]
    rw [adaRho_def, mul_assoc (D ^ 2 / η + 2 * η), Real.mul_self_sqrt hL.le]
    ring
  simp only [Real.sqrt_zero, mul_zero, add_zero] at hcore
  rwa [hρ_eq] at hcore

/-- **Theorem `thm:phase_trns` (scalar phase transition)**: for constant-step-size scalar AdaGrad,
letting `ρ = adaRho D η Lmax` and `T₀ = adaPhaseT0Scalar ρ Lmax (σ ^ 2)`:
* if `σ = 0`, `E[‖G_t‖_*] ≤ ρ √Lmax` for all `t ≤ T`;
* if `0 < σ` and `t ≤ T₀`, `E[‖G_t‖_*] ≤ 2 ρ √Lmax`;
* if `0 < σ` and `T₀ ≤ t`, `E[‖G_t‖_*] ≤ 2 ρ √Lmax + σ √(t - T₀)` and `E[‖G_t‖_*] ≤ 2 σ √t`. -/
theorem thm_phase_trns_scalar {d n T t : ℕ} (hn : 0 < n) (ht : t ≤ T)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hconv : ConvexOn ℝ univ (TauCeti.finiteSumObj f))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar x₀ : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) (hx₀ : x₀ ∈ X)
    {η σ : ℝ} (hη : 0 < η) (hL : 0 < Lmax) (hσ : 0 ≤ σ)
    (hvar : ∀ x ∈ X,
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - TauCeti.finiteSumGrad g x‖ ^ 2 ≤ σ ^ 2) :
    let ρ := adaRho D η Lmax
    let T₀ := adaPhaseT0Scalar ρ Lmax (σ ^ 2)
    let E := ∫ ω, Real.sqrt (adaGradInnerScalar X g η x₀ ω t).2 ∂(unifMeasure (Fin T → Fin n))
    (σ = 0 → E ≤ ρ * Real.sqrt Lmax) ∧
    (0 < σ → (t : ℝ) ≤ T₀ → E ≤ 2 * ρ * Real.sqrt Lmax) ∧
    (0 < σ → T₀ ≤ (t : ℝ) →
      E ≤ 2 * ρ * Real.sqrt Lmax + σ * Real.sqrt ((t : ℝ) - T₀) ∧
      E ≤ 2 * σ * Real.sqrt t) := by
  intro ρ T₀ E
  have hmaster := thm_phase_trns_scalar_master hn ht hXcl hXconv hdiam hconv hsmooth hmin hwStar
    hx₀ hη hL hσ hvar
  have hB : 0 ≤ ρ * Real.sqrt Lmax :=
    mul_nonneg (adaRho_nonneg (D := D) (Lmax := Lmax) hη) (Real.sqrt_nonneg _)
  have hreg := phase_trns_regime_bounds hσ hB le_rfl hmaster
  have hT₀_eq : (ρ * Real.sqrt Lmax) ^ 2 / σ ^ 2 = T₀ := by
    dsimp only [T₀]
    rw [adaPhaseT0Scalar_def, mul_pow, Real.sq_sqrt hL.le]
  simpa only [hT₀_eq, mul_assoc] using hreg

/-- **Theorem `thm:phase_trns-general` (full-matrix and diagonal master anytime inequality)**:
for constant-step-size full-matrix (`full = true`) or diagonal (`full = false`) AdaGrad with
initializer `δ • 1` (`0 < δ`), for all `t ≤ T` and `0 ≤ σ`,
`E[‖G_t‖_*] ≤ σ √t + ρ' √Lmax + √(ρ' √(d δ Lmax) + d δ)`. -/
theorem thm_phase_trns_matrix_master {d n T t : ℕ} (full : Bool) (hn : 0 < n) (ht : t ≤ T)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hconv : ConvexOn ℝ univ (TauCeti.finiteSumObj f))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar x₀ : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) (hx₀ : x₀ ∈ X)
    {η δ σ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hL : 0 < Lmax) (hσ : 0 ≤ σ)
    (hvar : ∀ x ∈ X,
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - TauCeti.finiteSumGrad g x‖ ^ 2 ≤ σ ^ 2) :
    ∫ ω, Real.sqrt (adaGradInnerMatrix full X g η δ x₀ ω t).2.trace
        ∂(unifMeasure (Fin T → Fin n)) ≤
      σ * Real.sqrt t + adaRhoPrime D η d Lmax * Real.sqrt Lmax +
        Real.sqrt (adaRhoPrime D η d Lmax * Real.sqrt ((d : ℝ) * δ * Lmax) + (d : ℝ) * δ) := by
  let xSeq : (Fin T → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ :=
    fun ω ↦ adaGradInnerMatrix full X g η δ x₀ ω
  let gVec : (Fin T → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) :=
    fun ω s ↦ if hs : s < T then g (ω ⟨s, hs⟩) (xSeq ω s).1 else 0
  have htraj : ∀ ω : Fin T → Fin n,
      (∀ s ≤ t, (xSeq ω s).1 ∈ X) ∧ (xSeq ω t).2.PosDef ∧
        (xSeq ω t).2.trace = ∑ s ∈ Finset.range t, ‖gVec ω s‖ ^ 2 + (d : ℝ) * δ ∧
        ∑ s ∈ Finset.range t, ⟪gVec ω s, (xSeq ω s).1 - wStar⟫ ≤
          (1 / 2 : ℝ) * (D ^ 2 / η + 2 * η) * Real.sqrt (d : ℝ) *
            Real.sqrt (∑ s ∈ Finset.range t, ‖gVec ω s‖ ^ 2 + (d : ℝ) * δ) := by
    intro ω
    refine matrixAdaTrajectory_inner_sum_le full hXcl hXconv hdiam hwStar hη hδ (gVec ω)
      (xSeq ω) (by simp [xSeq, hx₀]) (by simp [xSeq]) fun s hs ↦ ?_
    have hsT : s < T := lt_of_lt_of_le hs ht
    dsimp only [xSeq, gVec]
    rw [dite_eq_left hsT, adaGradInnerMatrix_succ_of_lt _ _ _ _ _ _ _ hsT]
  let α : ℝ := (1 / 2 : ℝ) * (D ^ 2 / η + 2 * η) * Real.sqrt (d : ℝ)
  have hcore := unif_adaGrad_phase_trns_core hn ht hconv hsmooth hmin hL hσ hvar
    (fun ω s ↦ (xSeq ω s).1) (fun ω ↦ (xSeq ω t).2.trace) α ((d : ℝ) * δ)
    (by positivity) (by positivity) (fun ω s hs ↦ (htraj ω).1 s hs)
    (fun ω j i s hs ↦
      congrArg Prod.fst (adaGradInnerMatrix_update_of_le full X g η δ x₀ ω j i s hs))
    (fun ω ↦ by
      rw [(htraj ω).2.2.1]
      exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    (fun ω ↦ (htraj ω).2.2.1) (fun ω ↦ (htraj ω).2.2.2)
  have hρ'_eq : 2 * α * Lmax = adaRhoPrime D η d Lmax * Real.sqrt Lmax := by
    dsimp only [α]
    rw [adaRhoPrime_def, Real.sqrt_mul (Nat.cast_nonneg d),
      mul_assoc (D ^ 2 / η + 2 * η), mul_assoc (Real.sqrt (d : ℝ)), Real.mul_self_sqrt hL.le]
    ring
  have hb_eq : 2 * Lmax * α * Real.sqrt ((d : ℝ) * δ) + (d : ℝ) * δ =
      adaRhoPrime D η d Lmax * Real.sqrt ((d : ℝ) * δ * Lmax) + (d : ℝ) * δ := by
    have h2 : 2 * Lmax * α = adaRhoPrime D η d Lmax * Real.sqrt Lmax := by linarith [hρ'_eq]
    rw [h2, mul_assoc, ← Real.sqrt_mul hL.le, mul_comm Lmax ((d : ℝ) * δ)]
  rwa [hρ'_eq, hb_eq] at hcore

/-- **Theorem `thm:phase_trns-general` (full-matrix and diagonal phase transition)**: letting
`ρ' = adaRhoPrime D η d Lmax` and `T₀ = adaPhaseT0Mat ρ' d δ Lmax (σ ^ 2)`:
* if `σ = 0`, `E[‖G_t‖_*] ≤ ρ' √Lmax + √(ρ' √(d δ Lmax) + d δ)` for all `t ≤ T`;
* if `0 < σ` and `t ≤ T₀`, `E[‖G_t‖_*] ≤ 2 (ρ' √Lmax + √(2 ρ' √(d δ Lmax) + d δ))`;
* if `0 < σ` and `T₀ ≤ t`, `E[‖G_t‖_*] ≤ 2 (ρ' √Lmax + √(2 ρ' √(d δ Lmax) + d δ)) + σ √(t - T₀)`
  and `E[‖G_t‖_*] ≤ 2 σ √t`. -/
theorem thm_phase_trns_matrix {d n T t : ℕ} (full : Bool) (hn : 0 < n) (ht : t ≤ T)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hconv : ConvexOn ℝ univ (TauCeti.finiteSumObj f))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar x₀ : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) (hx₀ : x₀ ∈ X)
    {η δ σ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hL : 0 < Lmax) (hσ : 0 ≤ σ)
    (hvar : ∀ x ∈ X,
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - TauCeti.finiteSumGrad g x‖ ^ 2 ≤ σ ^ 2) :
    let ρ' := adaRhoPrime D η d Lmax
    let B₁ := ρ' * Real.sqrt Lmax + Real.sqrt (ρ' * Real.sqrt ((d : ℝ) * δ * Lmax) + (d : ℝ) * δ)
    let B₂ :=
      ρ' * Real.sqrt Lmax + Real.sqrt (2 * ρ' * Real.sqrt ((d : ℝ) * δ * Lmax) + (d : ℝ) * δ)
    let T₀ := adaPhaseT0Mat ρ' d δ Lmax (σ ^ 2)
    let E := ∫ ω, Real.sqrt (adaGradInnerMatrix full X g η δ x₀ ω t).2.trace
      ∂(unifMeasure (Fin T → Fin n))
    (σ = 0 → E ≤ B₁) ∧
    (0 < σ → (t : ℝ) ≤ T₀ → E ≤ 2 * B₂) ∧
    (0 < σ → T₀ ≤ (t : ℝ) →
      E ≤ 2 * B₂ + σ * Real.sqrt ((t : ℝ) - T₀) ∧ E ≤ 2 * σ * Real.sqrt t) := by
  intro ρ' B₁ B₂ T₀ E
  have hmaster := thm_phase_trns_matrix_master full hn ht hXcl hXconv hdiam hconv hsmooth hmin
    hwStar hx₀ hη hδ hL hσ hvar
  have hB₁_nn : 0 ≤ B₁ := by
    have : 0 ≤ ρ' := adaRhoPrime_nonneg (D := D) hη d Lmax
    positivity
  have hB₁₂ : B₁ ≤ B₂ := by
    dsimp only [B₁, B₂]
    have hnn : 0 ≤ ρ' * Real.sqrt ((d : ℝ) * δ * Lmax) :=
      mul_nonneg (adaRhoPrime_nonneg (D := D) hη d Lmax) (Real.sqrt_nonneg _)
    refine add_le_add le_rfl (Real.sqrt_le_sqrt (by linarith))
  have hreg := phase_trns_regime_bounds hσ hB₁_nn hB₁₂ (by simpa only [add_assoc] using hmaster)
  have hT₀_eq : B₂ ^ 2 / σ ^ 2 = T₀ := by
    dsimp only [B₂, T₀]; rw [adaPhaseT0Mat_def]
  simpa only [hT₀_eq] using hreg

/-! ### Phase Transition in AdaSVRG Inner Loop (`cor:phase_trns`) -/

/-- **Corollary `cor:phase_trns` (scalar master anytime inequality)**: for the scalar AdaSVRG
inner loop started at `w ∈ X` (assuming convex `Lmax`-smooth components `f i` and an
unconstrained global minimizer `wStar ∈ X`), for all `t ≤ m`,
`E[‖G_t‖_*] ≤ 2 √(Lmax (f(w) - f*) t) + 2 ρ √Lmax`. -/
theorem cor_phase_trns_scalar_master {d n m t : ℕ} (hn : 0 < n) (ht : t ≤ m)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar w : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) (hw : w ∈ X)
    {η : ℝ} (hη : 0 < η) (hL : 0 < Lmax) :
    ∫ ω, Real.sqrt (adaSVRGInnerScalar X g η w ω t).2 ∂(unifMeasure (Fin m → Fin n)) ≤
      2 * Real.sqrt (Lmax * (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f wStar) * t) +
        2 * adaRho D η Lmax * Real.sqrt Lmax := by
  let xSeq : (Fin m → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun ω ↦ adaSVRGInnerScalar X g η w ω
  let gVec : (Fin m → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) :=
    fun ω s ↦ if hs : s < m then svrgGrad g w (xSeq ω s).1 (ω ⟨s, hs⟩) else 0
  have htraj : ∀ ω : Fin m → Fin n,
      (∀ s ≤ t, (xSeq ω s).1 ∈ X) ∧ 0 ≤ (xSeq ω t).2 ∧
        (xSeq ω t).2 = ∑ s ∈ Finset.range t, ‖gVec ω s‖ ^ 2 ∧
        ∑ s ∈ Finset.range t, ⟪gVec ω s, (xSeq ω s).1 - wStar⟫ ≤
          (1 / 2 : ℝ) * (D ^ 2 / η + 2 * η) *
            Real.sqrt (∑ s ∈ Finset.range t, ‖gVec ω s‖ ^ 2) := by
    intro ω
    refine scalarAdaTrajectory_inner_sum_le hXcl hXconv hdiam hwStar hη (gVec ω) (xSeq ω)
      (by simp [xSeq, hw]) (by simp [xSeq]) fun s hs ↦ ?_
    have hsm : s < m := lt_of_lt_of_le hs ht
    dsimp only [xSeq, gVec]
    rw [dite_eq_left hsm, adaSVRGInnerScalar_succ_of_lt _ _ _ _ _ hsm]
  let α : ℝ := (1 / 2 : ℝ) * (D ^ 2 / η + 2 * η)
  have hcore := unif_svrgGrad_phase_trns_core hn ht hconv hsmooth hmin w hL
    (fun ω s ↦ (xSeq ω s).1) (fun ω ↦ (xSeq ω t).2) α 0 (by positivity) le_rfl
    (fun ω j i s hs ↦ congrArg Prod.fst (adaSVRGInnerScalar_update_of_le X g η w ω j i s hs))
    (fun ω ↦ (htraj ω).2.1) (fun ω ↦ by simpa only [add_zero] using (htraj ω).2.2.1)
    (fun ω ↦ by simpa only [add_zero] using (htraj ω).2.2.2)
  have hρ_eq : 2 * α * (2 * Lmax) = 2 * adaRho D η Lmax * Real.sqrt Lmax := by
    dsimp only [α]
    rw [adaRho_def]
    have hsq : Real.sqrt Lmax * Real.sqrt Lmax = Lmax := Real.mul_self_sqrt hL.le
    calc
      2 * ((1 / 2 : ℝ) * (D ^ 2 / η + 2 * η)) * (2 * Lmax)
          = 2 * (D ^ 2 / η + 2 * η) * (Real.sqrt Lmax * Real.sqrt Lmax) := by rw [hsq]; ring
      _ = 2 * ((D ^ 2 / η + 2 * η) * Real.sqrt Lmax) * Real.sqrt Lmax := by ring
  simp only [Real.sqrt_zero, mul_zero, add_zero] at hcore
  rwa [hρ_eq] at hcore

/-- **Corollary `cor:phase_trns` (scalar AdaSVRG phase transition)**: letting `ρ = adaRho D η Lmax`
and `T₀ = ρ^2 / (f(w) - f*)`:
* if `f(w) = f*`, `E[‖G_t‖_*] ≤ 2 ρ √Lmax` for all `t ≤ m`;
* if `f* < f(w)` and `t ≤ T₀`, `E[‖G_t‖_*] ≤ 4 ρ √Lmax`;
* if `f* < f(w)` and `T₀ ≤ t`, `E[‖G_t‖_*] ≤ 4 ρ √Lmax + 2 √(Lmax (f(w) - f*)) √(t - T₀)` and
  `E[‖G_t‖_*] ≤ 4 √(Lmax (f(w) - f*) t)`. -/
theorem cor_phase_trns_scalar {d n m t : ℕ} (hn : 0 < n) (ht : t ≤ m)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar w : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) (hw : w ∈ X)
    {η : ℝ} (hη : 0 < η) (hL : 0 < Lmax) :
    let ρ := adaRho D η Lmax
    let T₀ := ρ ^ 2 / (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f wStar)
    let E := ∫ ω, Real.sqrt (adaSVRGInnerScalar X g η w ω t).2 ∂(unifMeasure (Fin m → Fin n))
    (TauCeti.finiteSumObj f w = TauCeti.finiteSumObj f wStar → E ≤ 2 * ρ * Real.sqrt Lmax) ∧
    (TauCeti.finiteSumObj f wStar < TauCeti.finiteSumObj f w → (t : ℝ) ≤ T₀ →
      E ≤ 4 * ρ * Real.sqrt Lmax) ∧
    (TauCeti.finiteSumObj f wStar < TauCeti.finiteSumObj f w → T₀ ≤ (t : ℝ) →
      E ≤ 4 * ρ * Real.sqrt Lmax +
          2 * Real.sqrt (Lmax * (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f wStar)) *
            Real.sqrt ((t : ℝ) - T₀) ∧
        E ≤ 4 * Real.sqrt
          (Lmax * (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f wStar) * t)) := by
  intro ρ T₀ E
  have hmaster := cor_phase_trns_scalar_master hn ht hXcl hXconv hdiam hconv hsmooth hmin hwStar hw
    hη hL
  have hB : 0 ≤ 2 * ρ * Real.sqrt Lmax := by
    have := adaRho_nonneg (D := D) (Lmax := Lmax) hη; positivity
  have hreg := cor_phase_trns_regime hL (sub_nonneg.2 (hmin (mem_univ w))) hB hmaster
  have hT₀_eq : (2 * ρ * Real.sqrt Lmax) ^ 2 / (4 * Lmax) /
      (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f wStar) = T₀ := by
    dsimp only [T₀]
    rw [mul_pow, mul_pow, Real.sq_sqrt hL.le]
    field_simp [hL.ne']
    ring
  rw [hT₀_eq] at hreg
  refine ⟨fun heq ↦ hreg.1 (sub_eq_zero.2 heq), fun hlt hle ↦ ?_, fun hlt hge ↦ ?_⟩
  · linarith [hreg.2.1 (sub_pos.2 hlt) hle]
  · have h2 := hreg.2.2 (sub_pos.2 hlt) hge
    exact ⟨by linarith [h2.1], h2.2⟩

/-- **Corollary `cor:phase_trns` (full-matrix and diagonal master anytime inequality)**: for the
full-matrix (`full = true`) or diagonal (`full = false`) AdaSVRG inner loop started at `w ∈ X`
with initializer `δ • 1` (`0 < δ`), for all `t ≤ m`,
`E[‖G_t‖_*] ≤ 2 √(Lmax (f(w) - f*) t) + 2 ρ' √Lmax + √(2 ρ' √(d δ Lmax) + d δ)`. -/
theorem cor_phase_trns_matrix_master {d n m t : ℕ} (full : Bool) (hn : 0 < n) (ht : t ≤ m)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar w : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) (hw : w ∈ X)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hL : 0 < Lmax) :
    ∫ ω, Real.sqrt (adaSVRGInnerMatrix full X g η δ w ω t).2.trace
        ∂(unifMeasure (Fin m → Fin n)) ≤
      2 * Real.sqrt (Lmax * (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f wStar) * t) +
        2 * adaRhoPrime D η d Lmax * Real.sqrt Lmax +
        Real.sqrt (2 * adaRhoPrime D η d Lmax * Real.sqrt ((d : ℝ) * δ * Lmax) + (d : ℝ) * δ) := by
  let xSeq : (Fin m → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ :=
    fun ω ↦ adaSVRGInnerMatrix full X g η δ w ω
  let gVec : (Fin m → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) :=
    fun ω s ↦ if hs : s < m then svrgGrad g w (xSeq ω s).1 (ω ⟨s, hs⟩) else 0
  have htraj : ∀ ω : Fin m → Fin n,
      (∀ s ≤ t, (xSeq ω s).1 ∈ X) ∧ (xSeq ω t).2.PosDef ∧
        (xSeq ω t).2.trace = ∑ s ∈ Finset.range t, ‖gVec ω s‖ ^ 2 + (d : ℝ) * δ ∧
        ∑ s ∈ Finset.range t, ⟪gVec ω s, (xSeq ω s).1 - wStar⟫ ≤
          (1 / 2 : ℝ) * (D ^ 2 / η + 2 * η) * Real.sqrt (d : ℝ) *
            Real.sqrt (∑ s ∈ Finset.range t, ‖gVec ω s‖ ^ 2 + (d : ℝ) * δ) := by
    intro ω
    refine matrixAdaTrajectory_inner_sum_le full hXcl hXconv hdiam hwStar hη hδ (gVec ω)
      (xSeq ω) (by simp [xSeq, hw]) (by simp [xSeq]) fun s hs ↦ ?_
    have hsm : s < m := lt_of_lt_of_le hs ht
    dsimp only [xSeq, gVec]
    rw [dite_eq_left hsm, adaSVRGInnerMatrix_succ_of_lt _ _ _ _ _ _ _ hsm]
  let α : ℝ := (1 / 2 : ℝ) * (D ^ 2 / η + 2 * η) * Real.sqrt (d : ℝ)
  have hcore := unif_svrgGrad_phase_trns_core hn ht hconv hsmooth hmin w hL
    (fun ω s ↦ (xSeq ω s).1) (fun ω ↦ (xSeq ω t).2.trace) α ((d : ℝ) * δ)
    (by positivity) (by positivity)
    (fun ω j i s hs ↦
      congrArg Prod.fst (adaSVRGInnerMatrix_update_of_le full X g η δ w ω j i s hs))
    (fun ω ↦ by
      rw [(htraj ω).2.2.1]
      exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    (fun ω ↦ (htraj ω).2.2.1) (fun ω ↦ (htraj ω).2.2.2)
  have hρ'_eq : 2 * α * (2 * Lmax) = 2 * adaRhoPrime D η d Lmax * Real.sqrt Lmax := by
    dsimp only [α]
    rw [adaRhoPrime_def, Real.sqrt_mul (Nat.cast_nonneg d)]
    have hsq : Real.sqrt Lmax * Real.sqrt Lmax = Lmax := Real.mul_self_sqrt hL.le
    calc
      2 * ((1 / 2 : ℝ) * (D ^ 2 / η + 2 * η) * Real.sqrt (d : ℝ)) * (2 * Lmax)
          = 2 * (D ^ 2 / η + 2 * η) * Real.sqrt (d : ℝ) *
              (Real.sqrt Lmax * Real.sqrt Lmax) := by rw [hsq]; ring
      _ = 2 * ((D ^ 2 / η + 2 * η) * (Real.sqrt (d : ℝ) * Real.sqrt Lmax)) *
              Real.sqrt Lmax := by ring
  have hb_eq : 2 * (2 * Lmax) * α * Real.sqrt ((d : ℝ) * δ) + (d : ℝ) * δ =
      2 * adaRhoPrime D η d Lmax * Real.sqrt ((d : ℝ) * δ * Lmax) + (d : ℝ) * δ := by
    have h2 : 2 * (2 * Lmax) * α = 2 * adaRhoPrime D η d Lmax * Real.sqrt Lmax := by
      linarith [hρ'_eq]
    rw [h2, mul_assoc (2 * adaRhoPrime D η d Lmax), ← Real.sqrt_mul hL.le,
      mul_comm Lmax ((d : ℝ) * δ)]
  rwa [hρ'_eq, hb_eq] at hcore

/-- **Corollary `cor:phase_trns` (full-matrix and diagonal AdaSVRG phase transition)**: letting
`ρ' = adaRhoPrime D η d Lmax`, `B = 2 ρ' √Lmax + √(2 ρ' √(d δ Lmax) + d δ)`, `C = B^2 / (4 Lmax)`,
and `T₀ = C / (f(w) - f*)`:
* if `f(w) = f*`, `E[‖G_t‖_*] ≤ B` for all `t ≤ m`;
* if `f* < f(w)` and `t ≤ T₀`, `E[‖G_t‖_*] ≤ 2 B`;
* if `f* < f(w)` and `T₀ ≤ t`, `E[‖G_t‖_*] ≤ 2 B + 2 √(Lmax (f(w) - f*)) √(t - T₀)` and
  `E[‖G_t‖_*] ≤ 4 √(Lmax (f(w) - f*) t)`. -/
theorem cor_phase_trns_matrix {d n m t : ℕ} (full : Bool) (hn : 0 < n) (ht : t ≤ m)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar w : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) (hw : w ∈ X)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hL : 0 < Lmax) :
    let ρ' := adaRhoPrime D η d Lmax
    let B :=
      2 * ρ' * Real.sqrt Lmax + Real.sqrt (2 * ρ' * Real.sqrt ((d : ℝ) * δ * Lmax) + (d : ℝ) * δ)
    let C := B ^ 2 / (4 * Lmax)
    let T₀ := C / (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f wStar)
    let E := ∫ ω, Real.sqrt (adaSVRGInnerMatrix full X g η δ w ω t).2.trace
      ∂(unifMeasure (Fin m → Fin n))
    (TauCeti.finiteSumObj f w = TauCeti.finiteSumObj f wStar → E ≤ B) ∧
    (TauCeti.finiteSumObj f wStar < TauCeti.finiteSumObj f w → (t : ℝ) ≤ T₀ → E ≤ 2 * B) ∧
    (TauCeti.finiteSumObj f wStar < TauCeti.finiteSumObj f w → T₀ ≤ (t : ℝ) →
      E ≤ 2 * B +
          2 * Real.sqrt (Lmax * (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f wStar)) *
            Real.sqrt ((t : ℝ) - T₀) ∧
        E ≤ 4 * Real.sqrt
          (Lmax * (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f wStar) * t)) := by
  intro ρ' B C T₀ E
  have hmaster := cor_phase_trns_matrix_master full hn ht hXcl hXconv hdiam hconv hsmooth hmin
    hwStar hw hη hδ hL
  have hB : 0 ≤ B := by
    have := adaRhoPrime_nonneg (D := D) hη d Lmax
    positivity
  have hreg := cor_phase_trns_regime hL (sub_nonneg.2 (hmin (mem_univ w))) hB
    (by simpa only [add_assoc] using hmaster)
  refine ⟨fun heq ↦ hreg.1 (sub_eq_zero.2 heq), fun hlt hle ↦ hreg.2.1 (sub_pos.2 hlt) hle,
    fun hlt hge ↦ hreg.2.2 (sub_pos.2 hlt) hge⟩

end Papers.arxiv_2102_09645
