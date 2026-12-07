module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Hamza, Hatem Zaag, "The Blow-Up
   Rate for a Non-Scaling Invariant Semilinear Heat Equation", arXiv:2102.00768v2,
   https://arxiv.org/abs/2102.00768, DOI: https://doi.org/10.1007/s00205-022-01760-w. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_00768.LocalEnergyDeriv

/-!
# Damped Decreasing Functional and Universal Lower Bound

Constructs the damped decreasing Lyapunov functional $N_{m_0}(w(s), s)$ (Proposition 2.4,
`\label{proplyap}`) from `exists_deriv_naturalEnergy_le` and
`exists_deriv_quadraticFunctional_le`, proves its unit-slab dissipation inequality
(`\eqref{DEC101}`), and establishes its universal `-1` lower bound (`\eqref{posi1}`) via comparison
with a superlinear blow-up ODE.

## Main declarations

- `exists_dampedFunctional_lyapunov`: Proposition 2.4 (`\label{proplyap}`, `\eqref{DEC101}`,
  `\eqref{posi1}`).

## Source correspondence

Formalizes Section 2.2 (`\label{proplyap}`, `\eqref{DEC101}`, `\eqref{defb}`, `\eqref{posi1}`) in
`main.tex` (`arXiv:2102.00768v2`).

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2102_00768

private lemma log_two_add_sq_pos'' (u : ℝ) : 0 < Real.log (2 + u ^ 2) :=
  Real.log_pos (by nlinarith [sq_nonneg u])

private lemma rpow_neg_ge_of_Icc_one {s τ r : ℝ} (hs1 : 1 ≤ s) (hτ : τ ∈ Icc s (s + 1)) :
    (2 : ℝ) ^ (-|r|) * s ^ (-r) ≤ τ ^ (-r) := by
  have hs0 : 0 < s := by linarith
  have hτ_le : τ ≤ 2 * s := by linarith [hτ.2]
  rcases le_or_gt 0 r with hr | hr
  · have h1 : (2 * s) ^ (-r) ≤ τ ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hτ.1]) hτ_le (by linarith)
    rw [Real.mul_rpow zero_le_two hs0.le] at h1
    rw [abs_of_nonneg hr]
    exact h1
  · have h1 : s ^ (-r) ≤ τ ^ (-r) := Real.rpow_le_rpow hs0.le hτ.1 (by linarith)
    have h2 : (2 : ℝ) ^ (-|r|) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (abs_nonneg r))
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hs0.le (-r)) h2).trans h1

private lemma perturbedEnergy_split {N : ℕ} {p a m₀ T τ : ℝ} (hp : 1 < p)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (x₀ : EuclideanSpace ℝ (Fin N)) (hτ0 : 0 < τ) (hτT : -Real.log T < τ) :
    let w := similarityTransform p a T x₀ u
    let W := Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1))
    perturbedEnergy p a m₀ τ (w τ) =
      1 / 2 * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
      (1 / (2 * (p - 1)) - m₀ / (2 * τ)) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) -
      1 / (p + 1) * τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) -
      W * ∫ y, (potential p a (scalingPhi p a τ * w τ y) -
        scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
        gaussianWeight y := by
  intro w W
  have hp1 : 0 < p + 1 := by linarith
  have hint_gw2 := integrable_grad_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
  have hint_w2 := integrable_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
  have hint_nl := integrable_scaled_log_nonlinearity_gaussianWeight hp x₀ hu hτ0 hτT
  have hint_rem := integrable_potential_sub_nonlinearity_gaussianWeight hp x₀ hu hτ0 hτT
  let t1 : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ 1 / 2 * (‖∇ (w τ) y‖ ^ 2 * gaussianWeight y)
  let t2 : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ 1 / (2 * (p - 1)) * ((w τ y) ^ 2 * gaussianWeight y)
  let t3 : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ (1 / (p + 1) * τ ^ (-a)) * (|w τ y| ^ (p + 1) *
      (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)
  let t4 : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ W * ((potential p a (scalingPhi p a τ * w τ y) -
      scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
      gaussianWeight y)
  have ht1 : Integrable t1 := hint_gw2.const_mul _
  have ht2 : Integrable t2 := hint_w2.const_mul _
  have ht3 : Integrable t3 := hint_nl.const_mul _
  have ht4 : Integrable t4 := hint_rem.const_mul _
  have hpt : ∀ y, (1 / 2 * ‖∇ (w τ) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w τ y) ^ 2 -
      W * potential p a (scalingPhi p a τ * w τ y)) * gaussianWeight y =
      t1 y + t2 y - t3 y - t4 y := fun y ↦ by
    have hsc := scaling_nonlinearity_identity hp a hτ0 (w τ y)
    dsimp only [t1, t2, t3, t4, W] at hsc ⊢
    calc (1 / 2 * ‖∇ (w τ) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w τ y) ^ 2 -
          (Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1))) *
            potential p a (scalingPhi p a τ * w τ y)) * gaussianWeight y
        = (1 / 2 * (‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
            1 / (2 * (p - 1)) * ((w τ y) ^ 2 * gaussianWeight y)) -
            1 / (p + 1) * ((Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1))) *
              (scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y))) *
              gaussianWeight y -
            (Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1))) *
              ((potential p a (scalingPhi p a τ * w τ y) -
                scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) /
                  (p + 1)) * gaussianWeight y) := by field_simp [hp1.ne']; ring
      _ = _ := by rw [hsc]; ring
  rw [perturbedEnergy_def, naturalEnergy_def, quadraticFunctional_def]
  have h12 : Integrable (fun y ↦ t1 y + t2 y) := ht1.add ht2
  have h123 : Integrable (fun y ↦ t1 y + t2 y - t3 y) := h12.sub ht3
  have hE_eq : (∫ y, (1 / 2 * ‖∇ (w τ) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w τ y) ^ 2 -
        W * potential p a (scalingPhi p a τ * w τ y)) * gaussianWeight y) =
      (∫ y, t1 y) + (∫ y, t2 y) - (∫ y, t3 y) - (∫ y, t4 y) := by
    calc (∫ y, (1 / 2 * ‖∇ (w τ) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w τ y) ^ 2 -
          W * potential p a (scalingPhi p a τ * w τ y)) * gaussianWeight y)
        = ∫ y, (t1 y + t2 y - t3 y - t4 y) := integral_congr_ae (ae_of_all _ hpt)
      _ = (∫ y, (t1 y + t2 y - t3 y)) - ∫ y, t4 y := integral_sub h123 ht4
      _ = ((∫ y, (t1 y + t2 y)) - ∫ y, t3 y) - ∫ y, t4 y := by rw [integral_sub h12 ht3]
      _ = (∫ y, t1 y) + (∫ y, t2 y) - (∫ y, t3 y) - ∫ y, t4 y := by rw [integral_add ht1 ht2]
  dsimp only [W] at hE_eq ⊢
  rw [hE_eq]
  dsimp only [t1, t2, t3, t4]
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  ring

private lemma dampedFunctional_I_deriv_alg {p a m₀ b A₀ τ W tb ta G_gw G_w2 G_nl G_rem : ℝ}
    (hp1 : p + 1 ≠ 0) (hpm : p - 1 ≠ 0) (hτ0 : τ ≠ 0) (hb : b = m₀ * (p + 3) / 2) :
    -b * (tb / τ) * G_w2 +
        2 * tb * (-G_gw - 1 / (p - 1) * (1 - a / τ) * G_w2 + ta * G_nl) =
      -(p + 3) * (tb * (1 / 2 * G_gw + (1 / (2 * (p - 1)) - m₀ / (2 * τ)) * G_w2 -
          1 / (p + 1) * ta * G_nl - W * G_rem) + A₀ * Real.exp (-τ)) +
        (p - 1) / 2 * tb * G_gw +
        (1 / 2 - (2 * b - 2 * a / (p - 1)) / τ) * tb * G_w2 +
        (p - 1) / (p + 1) * tb * (ta * G_nl) -
        (p + 3) * tb * W * G_rem +
        (p + 3) * A₀ * Real.exp (-τ) := by
  subst hb
  field_simp [hp1, hpm, hτ0]
  ring

private lemma dampedFunctional_w2_coef_nonneg {a b p τ : ℝ} (hpm : 0 < p - 1) (hb : 0 < b)
    (hτ0 : 0 < τ) (hbd : 4 * |a| / (p - 1) + 4 * b + 1 ≤ τ) :
    0 ≤ 1 / 2 - (2 * b - 2 * a / (p - 1)) / τ := by
  have habs : |2 * b - 2 * a / (p - 1)| ≤ 2 * b + 2 * |a| / (p - 1) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (by positivity : 0 < 2 * b), abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpm]
  have hdiv : (2 * b - 2 * a / (p - 1)) / τ ≤ 1 / 2 := by
    rw [div_le_iff₀ hτ0]
    have h1 : 2 * b - 2 * a / (p - 1) ≤ |2 * b - 2 * a / (p - 1)| := le_abs_self _
    have h_half : 2 * b + 2 * |a| / (p - 1) ≤ 1 / 2 * τ := by
      have h_alg : 1 / 2 * (4 * |a| / (p - 1) + 4 * b + 1) =
          2 * b + 2 * |a| / (p - 1) + 1 / 2 := by ring
      linarith only [hbd, h_alg]
    linarith only [habs, h1, h_half]
  linarith only [hdiv]

private lemma dampedFunctional_ode_combine
    {p I' N_val T_gw T_w2 T_nl T_nl_half T_rem T_exp T_jen T_const c_ode Iq I_c : ℝ}
    (hp3 : 0 < p + 3) (hN_le : N_val ≤ -1)
    (hI' : I' = -(p + 3) * N_val + T_gw + T_w2 + T_nl - T_rem + T_exp)
    (hgw : 0 ≤ T_gw) (hw2 : 0 ≤ T_w2)
    (hnl_half : T_nl = T_nl_half + T_nl_half)
    (hrem : T_rem ≤ T_nl_half + T_exp)
    (hnl_part : T_jen - T_const ≤ T_nl_half)
    (hconst : T_const ≤ p + 2)
    (hjen : c_ode * I_c ≤ T_jen)
    (hiq : c_ode * Iq ≤ c_ode * I_c) :
    1 + c_ode * Iq ≤ I' := by
  have hN_low : p + 3 ≤ -(p + 3) * N_val := by nlinarith only [hp3, hN_le]
  linarith only [hI', hN_low, hgw, hw2, hnl_half, hrem, hnl_part, hconst, hjen, hiq]

private lemma dampedFunctional_lower_bound_aux {N : ℕ} {p a T : ℝ}
    (hp : 1 < p) (hpm : 0 < p - 1) (hp1 : 0 < p + 1)
    {m₀ b A₀ S₁ S₂ lam₀ C_sub C_lh Mρ Mwt q c_ode T_star : ℝ}
    (hb_def : b = m₀ * (p + 3) / 2) (hb_pos : 0 < b) (hA₀ : 0 < A₀)
    (hS₂_ge : S₁ ≤ S₂) (hS₂_ge1 : 1 ≤ S₂)
    (hlam₀ : 0 < lam₀) (hC_sub : 0 < C_sub) (hC_lh : 0 < C_lh)
    (hMρ_bd : ∫ z : EuclideanSpace ℝ (Fin N), gaussianWeight z ≤ Mρ)
    (hMwt : Mwt = ∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y)
    (hMwt_pos : 0 < Mwt) (hq_def : q = (p + 3) / 4) (hq : 1 < q)
    (hc_ode_def : c_ode = (p - 1) / (2 * (p + 1)) * C_lh * Mwt ^ (1 - q))
    (hc_ode : 0 < c_ode)
    (hs_a_bd : 4 * |a| / (p - 1) + 4 * b + 1 ≤ S₂)
    (hs_c1_bd : 2 * (p + 1) * (p + 3) * C_sub / (p - 1) ≤ S₂)
    (hs_c2_bd : ((p + 3) * C_sub * Mρ / A₀ + 1) ^ (1 / b) ≤ S₂)
    (hs_c3_bd : ((p - 1) / (2 * (p + 1)) * C_lh * Mρ / (p + 2) + 1) ^ (1 / b) ≤ S₂)
    (hsub_bd : ∀ s ≥ 1, ∀ z : ℝ,
      Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
        |potential p a (scalingPhi p a s * z) -
          scalingPhi p a s * z * nonlinearity p a (scalingPhi p a s * z) / (p + 1)| ≤
        C_sub * Real.exp (-s) + C_sub / s ^ (a + 1) * |z| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a)
    (hlh_bd : ∀ s ≥ 1, ∀ z : ℝ,
      C_lh * |z| ^ ((p + 3) / 2) - C_lh ≤
        s ^ (-a) * |z| ^ (p + 1) * (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a)
    (hblow : ∀ {s₀ : ℝ} {I I' : ℝ → ℝ},
      (∀ s ∈ Icc s₀ (s₀ + T_star), 0 ≤ I s) →
      (∀ s ∈ Icc s₀ (s₀ + T_star), HasDerivAt I (I' s) s) →
      ¬ ∀ s ∈ Icc s₀ (s₀ + T_star), 1 + c_ode * (I s) ^ q ≤ I' s)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (x₀ : EuclideanSpace ℝ (Fin N))
    (hN_pt : ∀ {s : ℝ}, S₁ ≤ s → -Real.log T < s →
      let w := similarityTransform p a T x₀ u
      DifferentiableAt ℝ (fun τ ↦ dampedFunctional p a m₀ A₀ τ (w τ)) s ∧
      deriv (fun τ ↦ dampedFunctional p a m₀ A₀ τ (w τ)) s ≤
        -(lam₀ / s ^ b) * (∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) -
        (lam₀ / s ^ (b + 1)) * (∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y) -
        (lam₀ / s ^ (a + b + 1)) * (∫ y, |w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) -
        (lam₀ / s ^ (b + 1)) * (∫ y, (w s y) ^ 2 * gaussianWeight y))
    {s₀ : ℝ} (hs₀S₂ : S₂ ≤ s₀) (hs₀T : -Real.log T < s₀) :
    -1 ≤ dampedFunctional p a m₀ A₀ s₀ (similarityTransform p a T x₀ u s₀) := by
  let w := similarityTransform p a T x₀ u
  by_contra hlt
  push Not at hlt
  let I : ℝ → ℝ := fun τ ↦ τ ^ (-b) * ∫ y, (w τ y) ^ 2 * gaussianWeight y
  let I' : ℝ → ℝ := fun τ ↦
    -b * τ ^ (-b - 1) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) +
      2 * τ ^ (-b) * ∫ y, w τ y * deriv (fun r ↦ w r y) τ * gaussianWeight y
  have hI_der : ∀ τ ∈ Icc s₀ (s₀ + T_star), HasDerivAt I (I' τ) τ := fun τ hτ ↦ by
    have hτ1 : 1 ≤ τ := (hS₂_ge1.trans hs₀S₂).trans hτ.1
    have hτ0 : 0 < τ := by linarith only [hτ1]
    have hτT : -Real.log T < τ := hs₀T.trans_le hτ.1
    have hd1 : HasDerivAt (fun r : ℝ ↦ r ^ (-b)) (-b * τ ^ (-b - 1)) τ := by
      simpa using (hasDerivAt_id τ).rpow_const (p := -b) (Or.inl hτ0.ne')
    have hd2 := hasDerivAt_integral_sq_mul_gaussianWeight hp x₀ hu hτ0 hτT
    refine (hd1.fun_mul hd2).congr_deriv ?_
    dsimp only [I']; ring
  have hI_nn : ∀ τ ∈ Icc s₀ (s₀ + T_star), 0 ≤ I τ := fun τ hτ ↦ by
    have hτ0 : 0 < τ := by linarith only [hS₂_ge1, hs₀S₂, hτ.1]
    dsimp only [I]
    exact mul_nonneg (Real.rpow_nonneg hτ0.le _)
      (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le)
  have hode : ∀ τ ∈ Icc s₀ (s₀ + T_star), 1 + c_ode * (I τ) ^ q ≤ I' τ := fun τ hτ ↦ by
    have hτS₂ : S₂ ≤ τ := hs₀S₂.trans hτ.1
    have hτ1 : 1 ≤ τ := hS₂_ge1.trans hτS₂
    have hτ0 : 0 < τ := by linarith only [hτ1]
    have hτT : -Real.log T < τ := hs₀T.trans_le hτ.1
    have hN_le : dampedFunctional p a m₀ A₀ τ (w τ) ≤ -1 := by
      have hmono : ∀ r ∈ Icc s₀ τ,
          HasDerivAt (fun x ↦ -dampedFunctional p a m₀ A₀ x (w x))
            (-deriv (fun x ↦ dampedFunctional p a m₀ A₀ x (w x)) r) r := fun r hr ↦
        ((hN_pt (hS₂_ge.trans (hs₀S₂.trans hr.1)) (hs₀T.trans_le hr.1)).1.hasDerivAt).neg
      have hcont : ContinuousOn (fun x ↦ -dampedFunctional p a m₀ A₀ x (w x)) (Icc s₀ τ) :=
        fun r hr ↦ (hmono r hr).continuousAt.continuousWithinAt
      have hdiff := monotoneOn_of_deriv_nonneg (convex_Icc s₀ τ) hcont
        (fun r hr ↦ (hmono r (interior_subset hr)).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by
          have hr0 : 0 < r := by linarith only [hS₂_ge1, hs₀S₂, (interior_subset hr).1]
          have hder_r := (hN_pt (hS₂_ge.trans (hs₀S₂.trans (interior_subset hr).1))
            (hs₀T.trans_le (interior_subset hr).1)).2
          rw [(hmono r (interior_subset hr)).deriv]
          have h1 : 0 ≤ lam₀ / r ^ b *
              (∫ y, (deriv (fun x ↦ w x y) r) ^ 2 * gaussianWeight y) :=
            mul_nonneg (by positivity)
              (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le)
          have h2 : 0 ≤ lam₀ / r ^ (b + 1) * (∫ y, ‖∇ (w r) y‖ ^ 2 * gaussianWeight y) :=
            mul_nonneg (by positivity)
              (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le)
          have h3 : 0 ≤ lam₀ / r ^ (a + b + 1) * (∫ y, |w r y| ^ (p + 1) *
              (Real.log (2 + (scalingPhi p a r) ^ 2 * (w r y) ^ 2)) ^ a * gaussianWeight y) :=
            mul_nonneg (by positivity) (integral_nonneg fun y ↦ by
              have : 0 ≤ Real.log (2 + (scalingPhi p a r) ^ 2 * (w r y) ^ 2) := by
                rw [← mul_pow]; exact (log_two_add_sq_pos'' _).le
              have := gaussianWeight_pos y; positivity)
          have h4 : 0 ≤ lam₀ / r ^ (b + 1) * (∫ y, (w r y) ^ 2 * gaussianWeight y) :=
            mul_nonneg (by positivity)
              (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le)
          linarith only [hder_r, h1, h2, h3, h4])
      have hds := hdiff ⟨le_rfl, hτ.1⟩ ⟨hτ.1, le_rfl⟩ hτ.1
      linarith only [hds, hlt]
    let W : ℝ := Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1))
    have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
    have h_ibp : (∫ y, w τ y * deriv (fun r ↦ w r y) τ * gaussianWeight y) =
        -(∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) -
        1 / (p - 1) * (1 - a / τ) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) +
        τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) :=
      integral_mul_deriv_similarityTransform_gaussianWeight_eq hp x₀ hu hτ0 hτT
    have hint_w2 := integrable_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
    have hint_nl := integrable_scaled_log_nonlinearity_gaussianWeight hp x₀ hu hτ0 hτT
    have hint_rem := integrable_potential_sub_nonlinearity_gaussianWeight hp x₀ hu hτ0 hτT
    have hH_split : perturbedEnergy p a m₀ τ (w τ) =
        1 / 2 * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
        (1 / (2 * (p - 1)) - m₀ / (2 * τ)) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) -
        1 / (p + 1) * τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) -
        W * ∫ y, (potential p a (scalingPhi p a τ * w τ y) -
          scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
          gaussianWeight y :=
      perturbedEnergy_split (m₀ := m₀) hp hu x₀ hτ0 hτT
    have hI'_eq : I' τ =
        -(p + 3) * dampedFunctional p a m₀ A₀ τ (w τ) +
        (p - 1) / 2 * τ ^ (-b) * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
        (1 / 2 - (2 * b - 2 * a / (p - 1)) / τ) * τ ^ (-b) *
          (∫ y, (w τ y) ^ 2 * gaussianWeight y) +
        (p - 1) / (p + 1) * τ ^ (-b) * (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) -
        (p + 3) * τ ^ (-b) * W * (∫ y, (potential p a (scalingPhi p a τ * w τ y) -
          scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
          gaussianWeight y) +
        (p + 3) * A₀ * Real.exp (-τ) := by
      rw [dampedFunctional_def, ← hb_def, hH_split]
      dsimp only [I']
      rw [h_ibp, Real.rpow_sub_one hτ0.ne']
      exact dampedFunctional_I_deriv_alg hp1.ne' hpm.ne' hτ0.ne' hb_def
    have hw2_coef : 0 ≤ 1 / 2 - (2 * b - 2 * a / (p - 1)) / τ :=
      dampedFunctional_w2_coef_nonneg hpm hb_pos hτ0 (hs_a_bd.trans hτS₂)
    have hrem_bd : (p + 3) * τ ^ (-b) * W *
        (∫ y, (potential p a (scalingPhi p a τ * w τ y) -
          scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
          gaussianWeight y) ≤
        (p - 1) / (2 * (p + 1)) * τ ^ (-b) * (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) +
        (p + 3) * A₀ * Real.exp (-τ) := by
      have hMρ_nn : 0 ≤ Mρ := integral_gaussianWeight_pos.le.trans hMρ_bd
      have hs_c2 : ((p + 3) * C_sub * Mρ / A₀ + 1) ^ (1 / b) ≤ τ := hs_c2_bd.trans hτS₂
      have hexp_c : (p + 3) * τ ^ (-b) * (C_sub * Mρ) ≤ (p + 3) * A₀ := by
        have hbase_nn : 0 ≤ (p + 3) * C_sub * Mρ / A₀ + 1 := by positivity
        have hr1 : (p + 3) * C_sub * Mρ / A₀ + 1 ≤ τ ^ b := by
          have hr_pow :=
            Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn (1 / b)) hs_c2 hb_pos.le
          rwa [← Real.rpow_mul hbase_nn, one_div_mul_cancel hb_pos.ne', Real.rpow_one]
            at hr_pow
        have hr1' : (p + 3) * C_sub * Mρ / A₀ ≤ τ ^ b := by linarith only [hr1]
        rw [div_le_iff₀ hA₀] at hr1'
        rw [Real.rpow_neg hτ0.le, show (p + 3) * (τ ^ b)⁻¹ * (C_sub * Mρ) =
          ((p + 3) * C_sub * Mρ) * (τ ^ b)⁻¹ by ring]
        refine (mul_le_mul_of_nonneg_right hr1'
          (inv_nonneg.mpr (Real.rpow_nonneg hτ0.le b))).trans ?_
        calc (τ ^ b * A₀) * (τ ^ b)⁻¹
            = A₀ * (τ ^ b * (τ ^ b)⁻¹) := by ring
          _ = A₀ := by rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hτ0 b).ne', mul_one]
          _ ≤ (p + 3) * A₀ := le_mul_of_one_le_left hA₀.le (by linarith only [hp1])
      have h_const_c : ((p + 3) * τ ^ (-b) * C_sub) * Real.exp (-τ) *
          (∫ z : EuclideanSpace ℝ (Fin N), gaussianWeight z) ≤
          (p + 3) * A₀ * Real.exp (-τ) := by
        have h1 : (p + 3) * τ ^ (-b) * C_sub *
            (∫ z : EuclideanSpace ℝ (Fin N), gaussianWeight z) ≤
            (p + 3) * τ ^ (-b) * (C_sub * Mρ) :=
          (mul_le_mul_of_nonneg_left hMρ_bd (by positivity)).trans_eq (by ring)
        nlinarith only [h1, hexp_c, Real.exp_pos (-τ)]
      have hmono : ∫ y, (p + 3) * τ ^ (-b) * W *
          ((potential p a (scalingPhi p a τ * w τ y) -
            scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
            gaussianWeight y) ≤
          (p - 1) / (2 * (p + 1)) * τ ^ (-b) * (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) +
          ((p + 3) * τ ^ (-b) * C_sub) * Real.exp (-τ) *
            (∫ z : EuclideanSpace ℝ (Fin N), gaussianWeight z) := by
        rw [← mul_assoc ((p - 1) / (2 * (p + 1)) * τ ^ (-b)) (τ ^ (-a)),
          ← integral_const_mul (μ := volume)
            ((p - 1) / (2 * (p + 1)) * τ ^ (-b) * τ ^ (-a)),
          ← integral_const_mul (μ := volume) (((p + 3) * τ ^ (-b) * C_sub) * Real.exp (-τ)),
          ← integral_add (hint_nl.const_mul _) (integrable_gaussianWeight.const_mul _)]
        refine integral_mono (hint_rem.const_mul _)
          ((hint_nl.const_mul _).add (integrable_gaussianWeight.const_mul _)) fun y ↦ ?_
        have h1 := mul_le_mul_of_nonneg_left
          (le_abs_self (potential p a (scalingPhi p a τ * w τ y) -
            scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)))
          hW_nn
        have h1' := h1.trans (hsub_bd τ hτ1 (w τ y))
        have hs_c1 : 2 * (p + 1) * (p + 3) * C_sub / (p - 1) ≤ τ := hs_c1_bd.trans hτS₂
        rw [div_le_iff₀ hpm] at hs_c1
        have hnl_c : (p + 3) * C_sub / τ ^ (a + 1) ≤ (p - 1) / (2 * (p + 1)) * τ ^ (-a) := by
          rw [Real.rpow_add hτ0, Real.rpow_one, Real.rpow_neg hτ0.le, div_eq_mul_inv, mul_inv,
            show (p + 3) * C_sub * ((τ ^ a)⁻¹ * τ⁻¹) =
              ((p + 3) * C_sub / τ) * (τ ^ a)⁻¹ by ring,
            show (p - 1) / (2 * (p + 1)) * (τ ^ a)⁻¹ =
              ((p - 1) / (2 * (p + 1))) * (τ ^ a)⁻¹ by ring]
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.rpow_nonneg hτ0.le a))
          rw [div_le_iff₀ hτ0,
            show (p - 1) / (2 * (p + 1)) * τ = (τ * (p - 1)) / (2 * (p + 1)) by ring,
            le_div_iff₀ (by positivity : 0 < 2 * (p + 1))]
          linarith only [hs_c1]
        have hnl_y : 0 ≤ |w τ y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a := by
          have : 0 ≤ Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2) := by
            rw [← mul_pow]; exact (log_two_add_sq_pos'' _).le
          positivity
        have hmul1 := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ (p + 3) * τ ^ (-b))
        have h_rhs : (p + 3) * τ ^ (-b) * (C_sub * Real.exp (-τ) + C_sub / τ ^ (a + 1) *
            |w τ y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a) ≤
            (p - 1) / (2 * (p + 1)) * τ ^ (-b) * τ ^ (-a) * (|w τ y| ^ (p + 1) *
              (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a) +
            ((p + 3) * τ ^ (-b) * C_sub) * Real.exp (-τ) := by
          have hnl_m := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnl_c (Real.rpow_nonneg hτ0.le (-b))) hnl_y
          have heq1 : (p + 3) * τ ^ (-b) * (C_sub * Real.exp (-τ) + C_sub / τ ^ (a + 1) *
                |w τ y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a) =
              ((p + 3) * τ ^ (-b) * C_sub) * Real.exp (-τ) +
              τ ^ (-b) * ((p + 3) * C_sub / τ ^ (a + 1)) * (|w τ y| ^ (p + 1) *
                (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a) := by ring
          have heq2 : (p - 1) / (2 * (p + 1)) * τ ^ (-b) * τ ^ (-a) * (|w τ y| ^ (p + 1) *
                (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a) =
              τ ^ (-b) * ((p - 1) / (2 * (p + 1)) * τ ^ (-a)) * (|w τ y| ^ (p + 1) *
                (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a) := by ring
          linarith only [hnl_m, heq1, heq2]
        have hmul2 := mul_le_mul_of_nonneg_right (hmul1.trans h_rhs) (gaussianWeight_pos y).le
        have heq3 : (p + 3) * τ ^ (-b) * W * ((potential p a (scalingPhi p a τ * w τ y) -
            scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
            gaussianWeight y) =
          (p + 3) * τ ^ (-b) * (W * (potential p a (scalingPhi p a τ * w τ y) -
            scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1))) *
            gaussianWeight y := by ring
        linarith only [hmul2, heq3]
      rw [← integral_const_mul (μ := volume) ((p + 3) * τ ^ (-b) * W)]
      rw [← mul_assoc ((p - 1) / (2 * (p + 1)) * τ ^ (-b))] at hmono
      linarith only [hmono, h_const_c]
    have hint_half : Integrable (fun y ↦ |w τ y| ^ ((p + 3) / 2) * gaussianWeight y) := by
      obtain ⟨B, hB, hsub⟩ := exists_subslab_bounds_similarityTransform hp hu hτ0 hτT le_rfl
      obtain ⟨hB_pt, _, _, _, _⟩ := hsub x₀
      exact integrable_mul_gaussianWeight_of_bound (C := B ^ ((p + 3) / 2)) (k := 0)
        ((contDiff_three_similarityTransform hp x₀ hu hτT).continuous.abs.rpow_const
          fun y ↦ Or.inr (by positivity)).aestronglyMeasurable fun y ↦ by
          rw [abs_of_nonneg (by positivity), pow_zero]
          exact (Real.rpow_le_rpow (abs_nonneg _) (hB_pt τ ⟨le_rfl, le_rfl⟩ y).1
            (by positivity)).trans (le_mul_of_one_le_right
            (Real.rpow_nonneg hB.le ((p + 3) / 2)) (by norm_num))
    have hnl_lh : C_lh * (∫ y, |w τ y| ^ ((p + 3) / 2) * gaussianWeight y) - C_lh * Mρ ≤
        τ ^ (-a) * ∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y := by
      have h_const_lh : C_lh * (∫ z : EuclideanSpace ℝ (Fin N), gaussianWeight z) ≤ C_lh * Mρ :=
        mul_le_mul_of_nonneg_left hMρ_bd hC_lh.le
      have hmono_lh : C_lh * (∫ y, |w τ y| ^ ((p + 3) / 2) * gaussianWeight y) -
          C_lh * (∫ z : EuclideanSpace ℝ (Fin N), gaussianWeight z) ≤
          τ ^ (-a) * ∫ y, |w τ y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y := by
        rw [← integral_const_mul (μ := volume) C_lh, ← integral_const_mul (μ := volume) C_lh,
          ← integral_const_mul (μ := volume) (τ ^ (-a)),
          ← integral_sub (hint_half.const_mul C_lh) (integrable_gaussianWeight.const_mul C_lh)]
        refine integral_mono
          ((hint_half.const_mul C_lh).sub (integrable_gaussianWeight.const_mul C_lh))
          (hint_nl.const_mul _) fun y ↦ ?_
        have h1 := mul_le_mul_of_nonneg_right (hlh_bd τ hτ1 (w τ y)) (gaussianWeight_pos y).le
        nlinarith only [h1, gaussianWeight_pos y, hC_lh]
      linarith only [h_const_lh, hmono_lh]
    have hjensen : Mwt ^ (1 - q) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) ^ q ≤
        ∫ y, |w τ y| ^ ((p + 3) / 2) * gaussianWeight y := by
      have hjen := rpow_integral_mul_le_integral_rpow_mul hq
        (wt := gaussianWeight) (f := fun y ↦ (w τ y) ^ 2)
        (fun y ↦ (gaussianWeight_pos y).le) (fun y ↦ sq_nonneg _)
        (hMwt ▸ hMwt_pos) integrable_gaussianWeight hint_w2
        (by convert hint_half using 2 with y
            rw [← sq_abs, ← Real.rpow_natCast |w τ y| 2, ← Real.rpow_mul (abs_nonneg _)]
            congr 1; rw [hq_def]; ring)
      have hrhs : (∫ y, ((w τ y) ^ 2) ^ q * gaussianWeight y) =
          ∫ y, |w τ y| ^ ((p + 3) / 2) * gaussianWeight y :=
        integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only
          rw [← sq_abs, ← Real.rpow_natCast |w τ y| 2, ← Real.rpow_mul (abs_nonneg _), hq_def]
          congr 2; ring)
      rwa [← hMwt, hrhs] at hjen
    have hIq : (I τ) ^ q ≤ τ ^ (-b) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) ^ q := by
      dsimp only [I]
      rw [Real.mul_rpow (Real.rpow_nonneg hτ0.le (-b))
        (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le),
        ← Real.rpow_mul hτ0.le]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hτ1 (by nlinarith only [hb_pos, hq] : -b * q ≤ -b))
        (Real.rpow_nonneg
          (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le) q)
    have hMρ_nn : 0 ≤ Mρ := integral_gaussianWeight_pos.le.trans hMρ_bd
    have hs_c3 : ((p - 1) / (2 * (p + 1)) * C_lh * Mρ / (p + 2) + 1) ^ (1 / b) ≤ τ :=
      hs_c3_bd.trans hτS₂
    have hconst_le : (p - 1) / (2 * (p + 1)) * τ ^ (-b) * (C_lh * Mρ) ≤ p + 2 := by
      have hbase_nn : 0 ≤ (p - 1) / (2 * (p + 1)) * C_lh * Mρ / (p + 2) + 1 := by positivity
      have hr1 : (p - 1) / (2 * (p + 1)) * C_lh * Mρ / (p + 2) + 1 ≤ τ ^ b := by
        have hr_pow :=
          Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn (1 / b)) hs_c3 hb_pos.le
        rwa [← Real.rpow_mul hbase_nn, one_div_mul_cancel hb_pos.ne', Real.rpow_one]
          at hr_pow
      have hr1' : (p - 1) / (2 * (p + 1)) * C_lh * Mρ / (p + 2) ≤ τ ^ b := by linarith only [hr1]
      rw [div_le_iff₀ (by positivity : 0 < p + 2)] at hr1'
      rw [Real.rpow_neg hτ0.le, show (p - 1) / (2 * (p + 1)) * (τ ^ b)⁻¹ * (C_lh * Mρ) =
        ((p - 1) / (2 * (p + 1)) * C_lh * Mρ) * (τ ^ b)⁻¹ by ring]
      refine (mul_le_mul_of_nonneg_right hr1'
        (inv_nonneg.mpr (Real.rpow_nonneg hτ0.le b))).trans_eq ?_
      calc (τ ^ b * (p + 2)) * (τ ^ b)⁻¹
          = (p + 2) * (τ ^ b * (τ ^ b)⁻¹) := by ring
        _ = p + 2 := by
          rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hτ0 b).ne', mul_one]
    have hgw2_nn : 0 ≤ (p - 1) / 2 * τ ^ (-b) * ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y :=
      mul_nonneg (by positivity)
        (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le)
    have hw2_nn : 0 ≤ (1 / 2 - (2 * b - 2 * a / (p - 1)) / τ) * τ ^ (-b) *
        ∫ y, (w τ y) ^ 2 * gaussianWeight y :=
      mul_nonneg (mul_nonneg hw2_coef (Real.rpow_nonneg hτ0.le (-b)))
        (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le)
    have h_nl_part : (p - 1) / (2 * (p + 1)) * τ ^ (-b) *
          (C_lh * (∫ y, |w τ y| ^ ((p + 3) / 2) * gaussianWeight y)) -
          (p - 1) / (2 * (p + 1)) * τ ^ (-b) * (C_lh * Mρ) ≤
        (p - 1) / (2 * (p + 1)) * τ ^ (-b) * (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) := by
      have hm := mul_le_mul_of_nonneg_left hnl_lh
        (by positivity : 0 ≤ (p - 1) / (2 * (p + 1)) * τ ^ (-b))
      linarith only [hm]
    have h_jen_part : c_ode * (τ ^ (-b) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) ^ q) ≤
        (p - 1) / (2 * (p + 1)) * τ ^ (-b) *
          (C_lh * (∫ y, |w τ y| ^ ((p + 3) / 2) * gaussianWeight y)) := by
      have hm := mul_le_mul_of_nonneg_left hjensen
        (by positivity : 0 ≤ (p - 1) / (2 * (p + 1)) * τ ^ (-b) * C_lh)
      have hc_eq : c_ode * (τ ^ (-b) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) ^ q) =
          (p - 1) / (2 * (p + 1)) * τ ^ (-b) * C_lh *
            (Mwt ^ (1 - q) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) ^ q) := by
        rw [hc_ode_def]; ring
      have hrhs : (p - 1) / (2 * (p + 1)) * τ ^ (-b) * C_lh *
            (∫ y, |w τ y| ^ ((p + 3) / 2) * gaussianWeight y) =
          (p - 1) / (2 * (p + 1)) * τ ^ (-b) *
            (C_lh * (∫ y, |w τ y| ^ ((p + 3) / 2) * gaussianWeight y)) := by ring
      linarith only [hm, hc_eq, hrhs]
    have h_nl_half : (p - 1) / (p + 1) * τ ^ (-b) * (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) =
        (p - 1) / (2 * (p + 1)) * τ ^ (-b) * (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) +
        (p - 1) / (2 * (p + 1)) * τ ^ (-b) * (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) := by
      field_simp [hp1.ne']; ring
    exact dampedFunctional_ode_combine (by linarith only [hp1]) hN_le hI'_eq hgw2_nn hw2_nn
      h_nl_half hrem_bd h_nl_part hconst_le h_jen_part (mul_le_mul_of_nonneg_left hIq hc_ode.le)
  exact hblow hI_nn hI_der hode

private lemma dampedFunctional_pointwise_deriv_le {N : ℕ} {p a T m₀ b A₀ S₁ lam₀ CE CJ C₀ : ℝ}
    (hp : 1 < p) (hb_def : b = m₀ * (p + 3) / 2) (hm₀_pos : 0 < m₀) (hS₁_ge1 : 1 ≤ S₁)
    (hC_CE : CE ≤ C₀) (hC_CJ : CJ ≤ C₀) (hCE : 0 < CE)
    (hm_bd : 4 * (p + 1) * C₀ / (p - 1) ≤ m₀)
    (hs1_a : 8 * (p + 1) * C₀ / (p - 1) ≤ S₁)
    (hs1_b : 8 * (C₀ * m₀ + C₀ + m₀ ^ 2 * (p + 3) / 4) / m₀ ≤ S₁)
    (hlam₀_1 : lam₀ ≤ 1 / 2) (hlam₀_2 : lam₀ ≤ m₀ / 8)
    (hlam₀_3 : lam₀ ≤ m₀ * (p - 1) / (8 * (p + 1)))
    (hA₀_bd : C₀ * (m₀ + 1) * S₁ ^ (-b) ≤ A₀)
    (hE_der : ∀ {T' : ℝ} {u' : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      IsSemilinearHeatBlowUpSol N p a T' u' →
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, 1 ≤ s → -Real.log T' < s →
        let w := similarityTransform p a T' x₀ u'
        DifferentiableAt ℝ (fun τ ↦ naturalEnergy p a τ (w τ)) s ∧
        deriv (fun τ ↦ naturalEnergy p a τ (w τ)) s ≤
          -(1 / 2) * (∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) +
          (CE / s ^ (a + 1)) * (∫ y, |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
          (CE / s ^ 2) * (∫ y, (w s y) ^ 2 * gaussianWeight y) + CE * Real.exp (-s))
    (hJ_der : ∀ {T' : ℝ} {u' : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      IsSemilinearHeatBlowUpSol N p a T' u' →
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, 1 ≤ s → -Real.log T' < s →
        let w := similarityTransform p a T' x₀ u'
        DifferentiableAt ℝ (fun τ ↦ quadraticFunctional τ (w τ)) s ∧
        deriv (fun τ ↦ quadraticFunctional τ (w τ)) s ≤
          ((p + 3) / (2 * s)) * naturalEnergy p a s (w s) -
          ((p - 1) / (4 * s)) * (∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y) -
          (1 / (4 * s)) * (∫ y, (w s y) ^ 2 * gaussianWeight y) -
          ((p - 1) / (2 * (p + 1) * s ^ (a + 1))) * (∫ y, |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
          (CJ / s ^ (a + 2)) * (∫ y, |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
          (CJ / s ^ 2) * (∫ y, (w s y) ^ 2 * gaussianWeight y) + CJ * Real.exp (-s))
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ} (hsS₁ : S₁ ≤ s) (hsT : -Real.log T < s) :
    let w := similarityTransform p a T x₀ u
    DifferentiableAt ℝ (fun τ ↦ dampedFunctional p a m₀ A₀ τ (w τ)) s ∧
    deriv (fun τ ↦ dampedFunctional p a m₀ A₀ τ (w τ)) s ≤
      -(lam₀ / s ^ b) * (∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) -
      (lam₀ / s ^ (b + 1)) * (∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y) -
      (lam₀ / s ^ (a + b + 1)) * (∫ y, |w s y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) -
      (lam₀ / s ^ (b + 1)) * (∫ y, (w s y) ^ 2 * gaussianWeight y) := by
  intro w
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have hp1 : 0 < p + 1 := by linarith only [hp]
  have hs1 : 1 ≤ s := hS₁_ge1.trans hsS₁
  have hs0 : 0 < s := by linarith only [hs1]
  have hS₁_pos : 0 < S₁ := by linarith only [hS₁_ge1]
  obtain ⟨hdE, hleE⟩ := hE_der hu x₀ hs1 hsT
  obtain ⟨hdJ, hleJ⟩ := hJ_der hu x₀ hs1 hsT
  have hdH : DifferentiableAt ℝ (fun τ ↦ perturbedEnergy p a m₀ τ (w τ)) s := by
    have heq : (fun τ ↦ perturbedEnergy p a m₀ τ (w τ)) =
        fun τ ↦ naturalEnergy p a τ (w τ) + m₀ * quadraticFunctional τ (w τ) :=
      funext fun τ ↦ perturbedEnergy_def p a m₀ τ (w τ)
    rw [heq]; exact hdE.add (hdJ.const_mul m₀)
  have hsb_der : HasDerivAt (fun τ : ℝ ↦ τ ^ (-b)) (-b * s ^ (-b - 1)) s := by
    simpa using (hasDerivAt_id s).rpow_const (p := -b) (Or.inl hs0.ne')
  have hexp_der : HasDerivAt (fun τ ↦ A₀ * Real.exp (-τ)) (-A₀ * Real.exp (-s)) s := by
    refine (((hasDerivAt_neg s).exp).const_mul A₀).congr_deriv ?_; ring
  have hdN : DifferentiableAt ℝ (fun τ ↦ dampedFunctional p a m₀ A₀ τ (w τ)) s := by
    have heq : (fun τ ↦ dampedFunctional p a m₀ A₀ τ (w τ)) =
        fun τ ↦ τ ^ (-b) * perturbedEnergy p a m₀ τ (w τ) + A₀ * Real.exp (-τ) :=
      funext fun τ ↦ by rw [dampedFunctional_def, ← hb_def]
    rw [heq]; exact (hsb_der.differentiableAt.mul hdH).add hexp_der.differentiableAt
  refine ⟨hdN, ?_⟩
  have hderivN : deriv (fun τ ↦ dampedFunctional p a m₀ A₀ τ (w τ)) s =
      -b * s ^ (-b - 1) * perturbedEnergy p a m₀ s (w s) +
        s ^ (-b) * deriv (fun τ ↦ perturbedEnergy p a m₀ τ (w τ)) s - A₀ * Real.exp (-s) := by
    have heq : (fun τ ↦ dampedFunctional p a m₀ A₀ τ (w τ)) =
        fun τ ↦ τ ^ (-b) * perturbedEnergy p a m₀ τ (w τ) + A₀ * Real.exp (-τ) :=
      funext fun τ ↦ by rw [dampedFunctional_def, ← hb_def]
    rw [heq, ((hsb_der.fun_mul hdH.hasDerivAt).fun_add hexp_der).deriv]
    ring
  have hderivH : deriv (fun τ ↦ perturbedEnergy p a m₀ τ (w τ)) s =
      deriv (fun τ ↦ naturalEnergy p a τ (w τ)) s +
        m₀ * deriv (fun τ ↦ quadraticFunctional τ (w τ)) s := by
    have heq : (fun τ ↦ perturbedEnergy p a m₀ τ (w τ)) =
        fun τ ↦ naturalEnergy p a τ (w τ) + m₀ * quadraticFunctional τ (w τ) :=
      funext fun τ ↦ perturbedEnergy_def p a m₀ τ (w τ)
    rw [heq, (hdE.hasDerivAt.fun_add (hdJ.hasDerivAt.const_mul m₀)).deriv]
  have hE_eq_H : naturalEnergy p a s (w s) =
      perturbedEnergy p a m₀ s (w s) + m₀ / (2 * s) * (∫ y, (w s y) ^ 2 * gaussianWeight y) := by
    rw [perturbedEnergy_def, quadraticFunctional_def]; ring
  have hnl_nn : 0 ≤ ∫ y, |w s y| ^ (p + 1) *
      (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y :=
    integral_nonneg fun y ↦ by
      have : 0 ≤ Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2) := by
        rw [← mul_pow]; exact (log_two_add_sq_pos'' _).le
      have := gaussianWeight_pos y; positivity
  have hw2_nn : 0 ≤ ∫ y, (w s y) ^ 2 * gaussianWeight y :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
  have hgw2_nn : 0 ≤ ∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
  have hdt2_nn : 0 ≤ ∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
  have h1 : m₀ * (p - 1) / (2 * (p + 1)) - CE - m₀ * CJ / s ≥
      m₀ * (p - 1) / (8 * (p + 1)) := by
    have hm_c : C₀ ≤ m₀ * (p - 1) / (4 * (p + 1)) := by
      have hbd := hm_bd
      rw [div_le_iff₀ hpm] at hbd
      rw [le_div_iff₀ (by positivity : 0 < 4 * (p + 1))]; linarith only [hbd]
    have hs_c : 8 * (p + 1) * C₀ / (p - 1) ≤ s := hs1_a.trans hsS₁
    rw [div_le_iff₀ hpm] at hs_c
    have hc_div : m₀ * CJ / s ≤ m₀ * (p - 1) / (8 * (p + 1)) := by
      rw [div_le_div_iff₀ hs0 (by positivity)]
      calc m₀ * CJ * (8 * (p + 1))
          ≤ m₀ * C₀ * (8 * (p + 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_CJ hm₀_pos.le) (by positivity)
        _ = m₀ * (8 * (p + 1) * C₀) := by ring
        _ ≤ m₀ * (s * (p - 1)) := mul_le_mul_of_nonneg_left hs_c hm₀_pos.le
        _ = m₀ * (p - 1) * s := by ring
    have hsplit : m₀ * (p - 1) / (2 * (p + 1)) =
        m₀ * (p - 1) / (4 * (p + 1)) + m₀ * (p - 1) / (8 * (p + 1)) +
          m₀ * (p - 1) / (8 * (p + 1)) := by field_simp [hp1.ne']; ring
    linarith only [hC_CE, hm_c, hc_div, hsplit]
  have h2 : m₀ / (4 * s) - CE / s ^ 2 - m₀ * CJ / s ^ 2 -
      m₀ * (p + 3) / (2 * s) * (m₀ / (2 * s)) ≥ m₀ / (8 * s) := by
    have hs_c : 8 * (C₀ * m₀ + C₀ + m₀ ^ 2 * (p + 3) / 4) / m₀ ≤ s := hs1_b.trans hsS₁
    rw [div_le_iff₀ hm₀_pos] at hs_c
    have hcomb : CE / s ^ 2 + m₀ * CJ / s ^ 2 + m₀ * (p + 3) / (2 * s) * (m₀ / (2 * s)) ≤
        m₀ / (8 * s) := by
      rw [show CE / s ^ 2 + m₀ * CJ / s ^ 2 + m₀ * (p + 3) / (2 * s) * (m₀ / (2 * s)) =
          (CE + m₀ * CJ + m₀ ^ 2 * (p + 3) / 4) / s ^ 2 by ring,
        div_le_div_iff₀ (sq_pos_of_pos hs0) (by positivity)]
      calc (CE + m₀ * CJ + m₀ ^ 2 * (p + 3) / 4) * (8 * s)
          ≤ (C₀ + m₀ * C₀ + m₀ ^ 2 * (p + 3) / 4) * (8 * s) :=
            mul_le_mul_of_nonneg_right
              (by linarith only [hC_CE, mul_le_mul_of_nonneg_left hC_CJ hm₀_pos.le]) (by positivity)
        _ = (8 * (C₀ * m₀ + C₀ + m₀ ^ 2 * (p + 3) / 4)) * s := by ring
        _ ≤ (s * m₀) * s := mul_le_mul_of_nonneg_right hs_c hs0.le
        _ = m₀ * s ^ 2 := by ring
    have hsplit : m₀ / (4 * s) = m₀ / (8 * s) + m₀ / (8 * s) := by ring
    linarith only [hcomb, hsplit]
  have h3 : (CE + m₀ * CJ) * s ^ (-b) ≤ A₀ := by
    have hb_nn : 0 ≤ b := by rw [hb_def]; positivity
    have hsb_le : s ^ (-b) ≤ S₁ ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos hS₁_pos hsS₁ (by linarith only [hb_nn])
    have hC0_nn : 0 ≤ C₀ := hCE.le.trans hC_CE
    calc (CE + m₀ * CJ) * s ^ (-b)
        ≤ (C₀ + m₀ * C₀) * s ^ (-b) :=
          mul_le_mul_of_nonneg_right
            (by linarith only [hC_CE, mul_le_mul_of_nonneg_left hC_CJ hm₀_pos.le])
            (Real.rpow_nonneg hs0.le (-b))
      _ = C₀ * (m₀ + 1) * s ^ (-b) := by ring
      _ ≤ C₀ * (m₀ + 1) * S₁ ^ (-b) :=
          mul_le_mul_of_nonneg_left hsb_le (by positivity)
      _ ≤ A₀ := hA₀_bd
  set I_dt := ∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y
  set I_gw := ∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y
  set I_nl := ∫ y, |w s y| ^ (p + 1) *
    (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y
  set I_w2 := ∫ y, (w s y) ^ 2 * gaussianWeight y
  have hH_le : deriv (fun τ ↦ perturbedEnergy p a m₀ τ (w τ)) s ≤
      b / s * perturbedEnergy p a m₀ s (w s) -
      1 / 2 * I_dt - (m₀ * (p - 1) / (4 * s)) * I_gw -
      (m₀ * (p - 1) / (8 * (p + 1))) / s ^ (a + 1) * I_nl -
      (m₀ / (8 * s)) * I_w2 + (CE + m₀ * CJ) * Real.exp (-s) := by
    rw [hderivH]
    have hmulJ := mul_le_mul_of_nonneg_left hleJ hm₀_pos.le
    rw [hE_eq_H] at hmulJ
    have hs_a2 : s ^ (a + 2) = s * s ^ (a + 1) := by
      rw [show a + 2 = (a + 1) + 1 by ring, Real.rpow_add hs0, Real.rpow_one]; ring
    have hdiv_nl : (m₀ * (p - 1) / (8 * (p + 1))) / s ^ (a + 1) ≤
        (m₀ * (p - 1) / (2 * (p + 1)) - CE - m₀ * CJ / s) / s ^ (a + 1) :=
      div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hs0.le _)
    have hnl_term := mul_le_mul_of_nonneg_right hdiv_nl hnl_nn
    have hw2_term := mul_le_mul_of_nonneg_right h2 hw2_nn
    have hlin : (m₀ * (p - 1) / (2 * (p + 1)) - CE - m₀ * CJ / s) / s ^ (a + 1) =
        m₀ * (p - 1) / (2 * (p + 1) * s ^ (a + 1)) - CE / s ^ (a + 1) -
          m₀ * (CJ / s ^ (a + 2)) := by
      rw [hs_a2]; field_simp [hp1.ne', hs0.ne', (Real.rpow_pos_of_pos hs0 (a + 1)).ne']
    have h_alg :
        ((-(1 / 2) * I_dt + CE / s ^ (a + 1) * I_nl + CE / s ^ 2 * I_w2 +
            CE * Real.exp (-s)) +
          m₀ * (((p + 3) / (2 * s) * (perturbedEnergy p a m₀ s (w s) + m₀ / (2 * s) * I_w2) -
            (p - 1) / (4 * s) * I_gw - 1 / (4 * s) * I_w2 -
            (p - 1) / (2 * (p + 1) * s ^ (a + 1)) * I_nl + CJ / s ^ (a + 2) * I_nl +
            CJ / s ^ 2 * I_w2 + CJ * Real.exp (-s)))) =
        (b / s * perturbedEnergy p a m₀ s (w s) - 1 / 2 * I_dt -
          m₀ * (p - 1) / (4 * s) * I_gw -
          ((m₀ * (p - 1) / (2 * (p + 1)) - CE - m₀ * CJ / s) / s ^ (a + 1)) * I_nl -
          (m₀ / (4 * s) - CE / s ^ 2 - m₀ * CJ / s ^ 2 -
            m₀ * (p + 3) / (2 * s) * (m₀ / (2 * s))) * I_w2 +
          (CE + m₀ * CJ) * Real.exp (-s)) := by
      rw [hlin, hb_def]; ring
    have hcomb := add_le_add hleE hmulJ
    change deriv (fun τ ↦ naturalEnergy p a τ (w τ)) s +
        m₀ * deriv (fun τ ↦ quadraticFunctional τ (w τ)) s ≤ _ at hcomb
    have hgoal_alg :
        deriv (fun τ ↦ naturalEnergy p a τ (w τ)) s +
          m₀ * deriv (fun τ ↦ quadraticFunctional τ (w τ)) s ≤
        (b / s * perturbedEnergy p a m₀ s (w s) - 1 / 2 * I_dt -
          m₀ * (p - 1) / (4 * s) * I_gw -
          ((m₀ * (p - 1) / (2 * (p + 1)) - CE - m₀ * CJ / s) / s ^ (a + 1)) * I_nl -
          (m₀ / (4 * s) - CE / s ^ 2 - m₀ * CJ / s ^ 2 -
            m₀ * (p + 3) / (2 * s) * (m₀ / (2 * s))) * I_w2 +
          (CE + m₀ * CJ) * Real.exp (-s)) := h_alg ▸ hcomb
    linarith only [hgoal_alg, hnl_term, hw2_term]
  rw [hderivN]
  have hsb_mul : s ^ (-b) * (b / s) = b * s ^ (-b - 1) := by
    rw [Real.rpow_sub_one hs0.ne']; ring
  have hN_mul := mul_le_mul_of_nonneg_left hH_le (Real.rpow_nonneg hs0.le (-b))
  have hs_b1 : s ^ (-b) / s = 1 / s ^ (b + 1) := by
    rw [Real.rpow_add hs0, Real.rpow_one, Real.rpow_neg hs0.le]; field_simp [hs0.ne']
  have hs_ab1 : s ^ (-b) / s ^ (a + 1) = 1 / s ^ (a + b + 1) := by
    rw [show a + b + 1 = b + (a + 1) by ring, Real.rpow_add hs0 (y := b) (z := a + 1),
      Real.rpow_neg hs0.le]
    field_simp [(Real.rpow_pos_of_pos hs0 b).ne', (Real.rpow_pos_of_pos hs0 (a + 1)).ne']
  have h_p1 : lam₀ / s ^ b ≤ s ^ (-b) * (1 / 2) := by
    rw [Real.rpow_neg hs0.le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hlam₀_1 (inv_nonneg.mpr (Real.rpow_nonneg hs0.le b))
  have h_p2 : lam₀ / s ^ (b + 1) ≤ s ^ (-b) * (m₀ * (p - 1) / (4 * s)) := by
    have hm_le : lam₀ ≤ m₀ * (p - 1) / 4 := by
      have h4 : (4 : ℝ) ≤ 8 * (p + 1) := by linarith only [hp]
      exact hlam₀_3.trans
        (div_le_div_of_nonneg_left (mul_nonneg hm₀_pos.le hpm.le) (by norm_num) h4)
    rw [show s ^ (-b) * (m₀ * (p - 1) / (4 * s)) =
      (s ^ (-b) / s) * (m₀ * (p - 1) / 4) by ring, hs_b1, div_eq_inv_mul,
      show (1 : ℝ) / s ^ (b + 1) * (m₀ * (p - 1) / 4) =
        (s ^ (b + 1))⁻¹ * (m₀ * (p - 1) / 4) by ring]
    exact mul_le_mul_of_nonneg_left hm_le (inv_nonneg.mpr (Real.rpow_nonneg hs0.le (b + 1)))
  have h_p3 :
      lam₀ / s ^ (a + b + 1) ≤ s ^ (-b) * ((m₀ * (p - 1) / (8 * (p + 1))) / s ^ (a + 1)) := by
    rw [show s ^ (-b) * ((m₀ * (p - 1) / (8 * (p + 1))) / s ^ (a + 1)) =
      (s ^ (-b) / s ^ (a + 1)) * (m₀ * (p - 1) / (8 * (p + 1))) by ring, hs_ab1, div_eq_inv_mul,
      show (1 : ℝ) / s ^ (a + b + 1) * (m₀ * (p - 1) / (8 * (p + 1))) =
        (s ^ (a + b + 1))⁻¹ * (m₀ * (p - 1) / (8 * (p + 1))) by ring]
    exact mul_le_mul_of_nonneg_left hlam₀_3 (inv_nonneg.mpr (Real.rpow_nonneg hs0.le (a + b + 1)))
  have h_p4 : lam₀ / s ^ (b + 1) ≤ s ^ (-b) * (m₀ / (8 * s)) := by
    rw [show s ^ (-b) * (m₀ / (8 * s)) = (s ^ (-b) / s) * (m₀ / 8) by ring, hs_b1, div_eq_inv_mul,
      show (1 : ℝ) / s ^ (b + 1) * (m₀ / 8) = (s ^ (b + 1))⁻¹ * (m₀ / 8) by ring]
    exact mul_le_mul_of_nonneg_left hlam₀_2 (inv_nonneg.mpr (Real.rpow_nonneg hs0.le (b + 1)))
  have hexp_le_A : s ^ (-b) * ((CE + m₀ * CJ) * Real.exp (-s)) ≤ A₀ * Real.exp (-s) := by
    rw [show s ^ (-b) * ((CE + m₀ * CJ) * Real.exp (-s)) =
      ((CE + m₀ * CJ) * s ^ (-b)) * Real.exp (-s) by ring]
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-s)).le
  have h_t1 := mul_le_mul_of_nonneg_right h_p1 hdt2_nn
  have h_t2 := mul_le_mul_of_nonneg_right h_p2 hgw2_nn
  have h_t3 := mul_le_mul_of_nonneg_right h_p3 hnl_nn
  have h_t4 := mul_le_mul_of_nonneg_right h_p4 hw2_nn
  have hN_exp :
      s ^ (-b) * (b / s * perturbedEnergy p a m₀ s (w s) - 1 / 2 * I_dt -
        (m₀ * (p - 1) / (4 * s)) * I_gw -
        (m₀ * (p - 1) / (8 * (p + 1))) / s ^ (a + 1) * I_nl -
        (m₀ / (8 * s)) * I_w2 + (CE + m₀ * CJ) * Real.exp (-s)) =
      b * s ^ (-b - 1) * perturbedEnergy p a m₀ s (w s) - (s ^ (-b) * (1 / 2)) * I_dt -
        (s ^ (-b) * (m₀ * (p - 1) / (4 * s))) * I_gw -
        (s ^ (-b) * ((m₀ * (p - 1) / (8 * (p + 1))) / s ^ (a + 1))) * I_nl -
        (s ^ (-b) * (m₀ / (8 * s))) * I_w2 + s ^ (-b) * ((CE + m₀ * CJ) * Real.exp (-s)) := by
    linear_combination (perturbedEnergy p a m₀ s (w s)) * hsb_mul
  rw [hN_exp] at hN_mul
  change _ ≤ -(lam₀ / s ^ b) * I_dt - (lam₀ / s ^ (b + 1)) * I_gw -
    (lam₀ / s ^ (a + b + 1)) * I_nl - (lam₀ / s ^ (b + 1)) * I_w2
  linarith only [hN_mul, hexp_le_A, h_t1, h_t2, h_t3, h_t4]

private lemma dampedFunctional_slab_dissip_of_pt {N : ℕ} {p a T m₀ b A₀ S₁ lam₀ lam₁ : ℝ}
    (hp : 1 < p) (hS₁_ge1 : 1 ≤ S₁) (hlam₀ : 0 < lam₀)
    (hlam₁_1 : lam₁ ≤ lam₀ * (2 : ℝ) ^ (-|b|))
    (hlam₁_2 : lam₁ ≤ lam₀ * (2 : ℝ) ^ (-|b + 1|))
    (hlam₁_3 : lam₁ ≤ lam₀ * (2 : ℝ) ^ (-|a + b + 1|))
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (x₀ : EuclideanSpace ℝ (Fin N))
    (hN_pt : ∀ {s : ℝ}, S₁ ≤ s → -Real.log T < s →
      let w := similarityTransform p a T x₀ u
      DifferentiableAt ℝ (fun τ ↦ dampedFunctional p a m₀ A₀ τ (w τ)) s ∧
      deriv (fun τ ↦ dampedFunctional p a m₀ A₀ τ (w τ)) s ≤
        -(lam₀ / s ^ b) * (∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) -
        (lam₀ / s ^ (b + 1)) * (∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y) -
        (lam₀ / s ^ (a + b + 1)) * (∫ y, |w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) -
        (lam₀ / s ^ (b + 1)) * (∫ y, (w s y) ^ 2 * gaussianWeight y))
    {s : ℝ} (hsS₁ : S₁ ≤ s) (hsT : -Real.log T < s) :
    let w := similarityTransform p a T x₀ u
    DifferentiableAt ℝ (fun τ ↦ dampedFunctional p a m₀ A₀ τ (w τ)) s ∧
    deriv (fun τ ↦ dampedFunctional p a m₀ A₀ τ (w τ)) s ≤ 0 ∧
    dampedFunctional p a m₀ A₀ (s + 1) (w (s + 1)) -
      dampedFunctional p a m₀ A₀ s (w s) ≤
      -(lam₁ / s ^ b) * (∫ τ in Icc s (s + 1),
        (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) -
      (lam₁ / s ^ (b + 1)) * (∫ τ in Icc s (s + 1),
        (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y)) -
      (lam₁ / s ^ (a + b + 1)) * (∫ τ in Icc s (s + 1),
        (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) -
      (lam₁ / s ^ (b + 1)) * (∫ τ in Icc s (s + 1),
        (∫ y, (w τ y) ^ 2 * gaussianWeight y)) := by
  intro w
  obtain ⟨hdN, hleN⟩ := hN_pt hsS₁ hsT
  have hs1 : 1 ≤ s := hS₁_ge1.trans hsS₁
  have hs0 : 0 < s := by linarith only [hs1]
  have hnonpos : deriv (fun τ ↦ dampedFunctional p a m₀ A₀ τ (w τ)) s ≤ 0 := by
    have h1 : 0 ≤ lam₀ / s ^ b * (∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) :=
      mul_nonneg (by positivity)
        (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le)
    have h2 : 0 ≤ lam₀ / s ^ (b + 1) * (∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y) :=
      mul_nonneg (by positivity)
        (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le)
    have h3 : 0 ≤ lam₀ / s ^ (a + b + 1) * (∫ y, |w s y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) :=
      mul_nonneg (by positivity) (integral_nonneg fun y ↦ by
        have : 0 ≤ Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2) := by
          rw [← mul_pow]; exact (log_two_add_sq_pos'' _).le
        have := gaussianWeight_pos y; positivity)
    have h4 : 0 ≤ lam₀ / s ^ (b + 1) * (∫ y, (w s y) ^ 2 * gaussianWeight y) :=
      mul_nonneg (by positivity)
        (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le)
    linarith only [hleN, h1, h2, h3, h4]
  refine ⟨hdN, hnonpos, ?_⟩
  let D₁ : ℝ → ℝ := fun τ ↦
    (lam₁ / s ^ b) * (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)
  let D₂ : ℝ → ℝ := fun τ ↦
    (lam₁ / s ^ (b + 1)) * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y)
  let D₃ : ℝ → ℝ := fun τ ↦
    (lam₁ / s ^ (a + b + 1)) * (∫ y, |w τ y| ^ (p + 1) *
      (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)
  let D₄ : ℝ → ℝ := fun τ ↦
    (lam₁ / s ^ (b + 1)) * (∫ y, (w τ y) ^ 2 * gaussianWeight y)
  let D : ℝ → ℝ := fun τ ↦ D₁ τ + D₂ τ + D₃ τ + D₄ τ
  have hD_le : ∀ τ ∈ Icc s (s + 1),
      D τ ≤ -deriv (fun r ↦ dampedFunctional p a m₀ A₀ r (w r)) τ := fun τ hτ ↦ by
    have hτS₁ : S₁ ≤ τ := hsS₁.trans hτ.1
    have hτT : -Real.log T < τ := hsT.trans_le hτ.1
    have hτ_pt := (hN_pt hτS₁ hτT).2
    have hb_le : lam₁ / s ^ b ≤ lam₀ / τ ^ b := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hs0.le,
        ← Real.rpow_neg (by linarith only [hs0, hτ.1])]
      refine (mul_le_mul_of_nonneg_right hlam₁_1 (Real.rpow_nonneg hs0.le (-b))).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (rpow_neg_ge_of_Icc_one hs1 hτ) hlam₀.le
    have hb1_le : lam₁ / s ^ (b + 1) ≤ lam₀ / τ ^ (b + 1) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hs0.le,
        ← Real.rpow_neg (by linarith only [hs0, hτ.1])]
      refine (mul_le_mul_of_nonneg_right hlam₁_2 (Real.rpow_nonneg hs0.le _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (rpow_neg_ge_of_Icc_one hs1 hτ) hlam₀.le
    have hab1_le : lam₁ / s ^ (a + b + 1) ≤ lam₀ / τ ^ (a + b + 1) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hs0.le,
        ← Real.rpow_neg (by linarith only [hs0, hτ.1])]
      refine (mul_le_mul_of_nonneg_right hlam₁_3 (Real.rpow_nonneg hs0.le _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (rpow_neg_ge_of_Icc_one hs1 hτ) hlam₀.le
    have hi1 : 0 ≤ ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y :=
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
    have hi2 : 0 ≤ ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y :=
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
    have hi3 : 0 ≤ ∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y :=
      integral_nonneg fun y ↦ by
        have : 0 ≤ Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2) := by
          rw [← mul_pow]; exact (log_two_add_sq_pos'' _).le
        have := gaussianWeight_pos y; positivity
    have hi4 : 0 ≤ ∫ y, (w τ y) ^ 2 * gaussianWeight y :=
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
    have hm1 := mul_le_mul_of_nonneg_right hb_le hi1
    have hm2 := mul_le_mul_of_nonneg_right hb1_le hi2
    have hm3 := mul_le_mul_of_nonneg_right hab1_le hi3
    have hm4 := mul_le_mul_of_nonneg_right hb1_le hi4
    dsimp only [D, D₁, D₂, D₃, D₄]
    linarith only [hτ_pt, hm1, hm2, hm3, hm4]
  have hs_le : s ≤ s + 1 := le_add_of_nonneg_right zero_le_one
  have hc1 := continuousOn_integral_deriv_w_sq_gaussianWeight hp x₀ hu hs0 hsT hs_le
  have hc2 := continuousOn_integral_grad_w_sq_gaussianWeight hp x₀ hu hs0 hsT hs_le
  have hc3 := continuousOn_integral_scaled_log_nonlinearity_gaussianWeight hp x₀ hu hs0 hsT hs_le
  have hc4 := continuousOn_integral_w_sq_gaussianWeight hp x₀ hu hs0 hsT hs_le
  have hD₁_cont : ContinuousOn D₁ (Icc s (s + 1)) := hc1.const_mul _
  have hD₂_cont : ContinuousOn D₂ (Icc s (s + 1)) := hc2.const_mul _
  have hD₃_cont : ContinuousOn D₃ (Icc s (s + 1)) := hc3.const_mul _
  have hD₄_cont : ContinuousOn D₄ (Icc s (s + 1)) := hc4.const_mul _
  have hD_cont : ContinuousOn D (Icc s (s + 1)) :=
    ((hD₁_cont.add hD₂_cont).add hD₃_cont).add hD₄_cont
  have hD_int : IntegrableOn D (Icc s (s + 1)) := hD_cont.integrableOn_Icc
  have hset_le : ∫ τ in Icc s (s + 1), D τ ≤
      dampedFunctional p a m₀ A₀ s (w s) - dampedFunctional p a m₀ A₀ (s + 1) (w (s + 1)) := by
    let F : ℝ → ℝ := fun τ ↦ -dampedFunctional p a m₀ A₀ τ (w τ) - ∫ r in s..τ, D r
    have hN_cont : ContinuousOn (fun τ ↦ -dampedFunctional p a m₀ A₀ τ (w τ)) (Icc s (s + 1)) :=
      fun τ hτ ↦
        (hN_pt (hsS₁.trans hτ.1) (hsT.trans_le hτ.1)).1.neg.continuousAt.continuousWithinAt
    have hP_cont : ContinuousOn (fun τ ↦ ∫ r in s..τ, D r) (Icc s (s + 1)) := by
      simpa [uIcc_of_le hs_le] using intervalIntegral.continuousOn_primitive_interval
        (a := s) (b := s + 1) (by simpa [uIcc_of_le hs_le] using hD_int)
    have hF_mono : MonotoneOn F (Icc s (s + 1)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s (s + 1)) (hN_cont.sub hP_cont) ?_ ?_
      · intro τ hτ
        rw [interior_Icc] at hτ
        have hN_d : DifferentiableAt ℝ (fun r ↦ -dampedFunctional p a m₀ A₀ r (w r)) τ :=
          (hN_pt (hsS₁.trans hτ.1.le) (hsT.trans_le hτ.1.le)).1.neg
        have hDc : ContinuousAt D τ := hD_cont.continuousAt (Icc_mem_nhds hτ.1 hτ.2)
        have hsm : StronglyMeasurableAtFilter D (𝓝 τ) volume :=
          (hD_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ
        have hP_d : DifferentiableAt ℝ (fun r ↦ ∫ q in s..r, D q) τ :=
          (intervalIntegral.integral_hasDerivAt_right
            ((hD_cont.mono (by rw [uIcc_of_le hτ.1.le]; exact Icc_subset_Icc_right hτ.2.le)
              ).intervalIntegrable) hsm hDc).differentiableAt
        exact (hN_d.fun_sub hP_d).differentiableWithinAt
      · intro τ hτ
        rw [interior_Icc] at hτ
        have hN_ha : HasDerivAt (fun r ↦ -dampedFunctional p a m₀ A₀ r (w r))
            (-deriv (fun r ↦ dampedFunctional p a m₀ A₀ r (w r)) τ) τ :=
          (hN_pt (hsS₁.trans hτ.1.le) (hsT.trans_le hτ.1.le)).1.hasDerivAt.neg
        have hDc : ContinuousAt D τ := hD_cont.continuousAt (Icc_mem_nhds hτ.1 hτ.2)
        have hsm : StronglyMeasurableAtFilter D (𝓝 τ) volume :=
          (hD_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ
        have hP_ha : HasDerivAt (fun r ↦ ∫ q in s..r, D q) (D τ) τ :=
          intervalIntegral.integral_hasDerivAt_right
            ((hD_cont.mono (by rw [uIcc_of_le hτ.1.le]; exact Icc_subset_Icc_right hτ.2.le)
              ).intervalIntegrable) hsm hDc
        rw [(hN_ha.fun_sub hP_ha).deriv]
        linarith only [hD_le τ ⟨hτ.1.le, hτ.2.le⟩]
    have hFs := hF_mono (left_mem_Icc.mpr hs_le) (right_mem_Icc.mpr hs_le) hs_le
    have h1 : ∫ τ in Icc s (s + 1), D τ = ∫ r in s..(s + 1), D r := by
      rw [intervalIntegral.integral_of_le hs_le, MeasureTheory.integral_Icc_eq_integral_Ioc]
    dsimp only [F] at hFs
    rw [intervalIntegral.integral_same, sub_zero] at hFs
    linarith only [hFs, h1]
  have hi1 : IntegrableOn D₁ (Icc s (s + 1)) := hD₁_cont.integrableOn_Icc
  have hi2 : IntegrableOn D₂ (Icc s (s + 1)) := hD₂_cont.integrableOn_Icc
  have hi3 : IntegrableOn D₃ (Icc s (s + 1)) := hD₃_cont.integrableOn_Icc
  have hi4 : IntegrableOn D₄ (Icc s (s + 1)) := hD₄_cont.integrableOn_Icc
  have hD_split : ∫ τ in Icc s (s + 1), D τ =
      (lam₁ / s ^ b) * (∫ τ in Icc s (s + 1),
        (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) +
      (lam₁ / s ^ (b + 1)) * (∫ τ in Icc s (s + 1),
        (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y)) +
      (lam₁ / s ^ (a + b + 1)) * (∫ τ in Icc s (s + 1),
        (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) +
      (lam₁ / s ^ (b + 1)) * (∫ τ in Icc s (s + 1),
        (∫ y, (w τ y) ^ 2 * gaussianWeight y)) := by
    have ha12 : ∫ τ in Icc s (s + 1), (D₁ τ + D₂ τ) =
        (∫ τ in Icc s (s + 1), D₁ τ) + ∫ τ in Icc s (s + 1), D₂ τ := integral_add hi1 hi2
    have ha123 : ∫ τ in Icc s (s + 1), (D₁ τ + D₂ τ + D₃ τ) =
        (∫ τ in Icc s (s + 1), (D₁ τ + D₂ τ)) + ∫ τ in Icc s (s + 1), D₃ τ :=
      integral_add (hi1.add hi2) hi3
    have ha1234 : ∫ τ in Icc s (s + 1), D τ =
        (∫ τ in Icc s (s + 1), (D₁ τ + D₂ τ + D₃ τ)) + ∫ τ in Icc s (s + 1), D₄ τ :=
      integral_add ((hi1.add hi2).add hi3) hi4
    have hD1 : ∫ τ in Icc s (s + 1), D₁ τ =
        (lam₁ / s ^ b) * ∫ τ in Icc s (s + 1),
          (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) :=
      integral_const_mul (lam₁ / s ^ b) _
    have hD2 : ∫ τ in Icc s (s + 1), D₂ τ =
        (lam₁ / s ^ (b + 1)) * ∫ τ in Icc s (s + 1),
          (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) :=
      integral_const_mul (lam₁ / s ^ (b + 1)) _
    have hD3 : ∫ τ in Icc s (s + 1), D₃ τ =
        (lam₁ / s ^ (a + b + 1)) * ∫ τ in Icc s (s + 1),
          (∫ y, |w τ y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) :=
      integral_const_mul (lam₁ / s ^ (a + b + 1)) _
    have hD4 : ∫ τ in Icc s (s + 1), D₄ τ =
        (lam₁ / s ^ (b + 1)) * ∫ τ in Icc s (s + 1),
          (∫ y, (w τ y) ^ 2 * gaussianWeight y) :=
      integral_const_mul (lam₁ / s ^ (b + 1)) _
    linarith only [ha12, ha123, ha1234, hD1, hD2, hD3, hD4]
  rw [neg_mul]
  linarith only [hset_le, hD_split]

/-- Construction of the damped decreasing functional $N_{m_0}(w(s), s)$, its unit-slab
dissipation inequality (`\eqref{DEC101}`), and its universal `-1` lower bound (`\eqref{posi1}`). -/
theorem exists_dampedFunctional_lyapunov {N : ℕ} {p a : ℝ} (hp : 1 < p) :
    ∃ m₀ > (1 : ℝ), ∃ A₀ > (0 : ℝ), ∃ S₁ ≥ (1 : ℝ), ∃ lam₁ > (0 : ℝ), ∃ S₂ ≥ S₁,
      let b := m₀ * (p + 3) / 2
      ∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
        IsSemilinearHeatBlowUpSol N p a T u →
        ∀ (x₀ : EuclideanSpace ℝ (Fin N)),
          let w := similarityTransform p a T x₀ u
          (∀ {s : ℝ}, S₁ ≤ s → -Real.log T < s →
            DifferentiableAt ℝ (fun τ ↦ dampedFunctional p a m₀ A₀ τ (w τ)) s ∧
            deriv (fun τ ↦ dampedFunctional p a m₀ A₀ τ (w τ)) s ≤ 0 ∧
            dampedFunctional p a m₀ A₀ (s + 1) (w (s + 1)) -
              dampedFunctional p a m₀ A₀ s (w s) ≤
              -(lam₁ / s ^ b) * (∫ τ in Icc s (s + 1),
                (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) -
              (lam₁ / s ^ (b + 1)) * (∫ τ in Icc s (s + 1),
                (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y)) -
              (lam₁ / s ^ (a + b + 1)) * (∫ τ in Icc s (s + 1),
                (∫ y, |w τ y| ^ (p + 1) *
                  (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) -
              (lam₁ / s ^ (b + 1)) * (∫ τ in Icc s (s + 1),
                (∫ y, (w τ y) ^ 2 * gaussianWeight y))) ∧
          (∀ {s : ℝ}, S₂ ≤ s → -Real.log T < s →
            -1 ≤ dampedFunctional p a m₀ A₀ s (w s)) := by
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have hp1 : 0 < p + 1 := by linarith only [hp]
  obtain ⟨CE, hCE, hE_der⟩ := exists_deriv_naturalEnergy_le (N := N) hp (a := a)
  obtain ⟨CJ, _, hJ_der⟩ := exists_deriv_quadraticFunctional_le (N := N) hp (a := a)
  obtain ⟨C_sub, hC_sub, hsub_bd⟩ := exists_scaled_potential_sub_main_bound hp a
  obtain ⟨C_lh, hC_lh, hlh_bd⟩ := exists_scaled_log_nonlinearity_lower_half hp a
  let Mρ : ℝ := max 1 (∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y)
  let C₀ : ℝ := max CE CJ
  let m₀ : ℝ := max 2 (4 * (p + 1) * C₀ / (p - 1))
  have hm₀_gt1 : 1 < m₀ := by
    dsimp only [m₀]; linarith only [le_max_left (2 : ℝ) (4 * (p + 1) * C₀ / (p - 1))]
  have hm₀_pos : 0 < m₀ := by linarith only [hm₀_gt1]
  let b : ℝ := m₀ * (p + 3) / 2
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  let S₁ : ℝ := max 1 (max (8 * (p + 1) * C₀ / (p - 1))
    (8 * (C₀ * m₀ + C₀ + m₀ ^ 2 * (p + 3) / 4) / m₀))
  have hS₁_ge1 : 1 ≤ S₁ := le_max_left _ _
  let lam₀ : ℝ := min (1 / 2) (min (m₀ / 8) (m₀ * (p - 1) / (8 * (p + 1))))
  have hlam₀ : 0 < lam₀ := by dsimp only [lam₀]; positivity
  let A₀ : ℝ := C₀ * (m₀ + 1) * S₁ ^ (-b)
  have hC₀ : 0 < C₀ := lt_max_of_lt_left hCE
  have hA₀ : 0 < A₀ := by dsimp only [A₀]; positivity
  let lam₁ : ℝ :=
    lam₀ * min ((2 : ℝ) ^ (-|b|)) (min ((2 : ℝ) ^ (-|b + 1|)) ((2 : ℝ) ^ (-|a + b + 1|)))
  have hlam₁ : 0 < lam₁ := by dsimp only [lam₁]; positivity
  let q : ℝ := (p + 3) / 4
  have hq : 1 < q := by dsimp only [q]; linarith only [hp]
  let Mwt : ℝ := ∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y
  have hMwt_pos : 0 < Mwt := integral_gaussianWeight_pos
  let c_ode : ℝ := (p - 1) / (2 * (p + 1)) * C_lh * Mwt ^ (1 - q)
  have hc_ode : 0 < c_ode := by dsimp only [c_ode]; positivity
  obtain ⟨T_star, _, hblow⟩ := exists_blowUp_horizon_of_superlinear_ode hc_ode hq
  let S₂ : ℝ := max S₁ (max (4 * |a| / (p - 1) + 4 * b + 1)
    (max (2 * (p + 1) * (p + 3) * C_sub / (p - 1))
      (max (((p + 3) * C_sub * Mρ / A₀ + 1) ^ (1 / b))
        (((p - 1) / (2 * (p + 1)) * C_lh * Mρ / (p + 2) + 1) ^ (1 / b)))))
  have hS₂_ge : S₁ ≤ S₂ := le_max_left _ _
  have hS₂_ge1 : 1 ≤ S₂ := hS₁_ge1.trans hS₂_ge
  refine ⟨m₀, hm₀_gt1, A₀, hA₀, S₁, hS₁_ge1, lam₁, hlam₁, S₂, hS₂_ge, fun {T u} hu x₀ ↦ ?_⟩
  have hN_pt : ∀ {s : ℝ}, S₁ ≤ s → -Real.log T < s →
      let w := similarityTransform p a T x₀ u
      DifferentiableAt ℝ (fun τ ↦ dampedFunctional p a m₀ A₀ τ (w τ)) s ∧
      deriv (fun τ ↦ dampedFunctional p a m₀ A₀ τ (w τ)) s ≤
        -(lam₀ / s ^ b) * (∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) -
        (lam₀ / s ^ (b + 1)) * (∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y) -
        (lam₀ / s ^ (a + b + 1)) * (∫ y, |w s y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) -
        (lam₀ / s ^ (b + 1)) * (∫ y, (w s y) ^ 2 * gaussianWeight y) :=
    fun {s} hsS₁ hsT ↦ dampedFunctional_pointwise_deriv_le hp (b := b) rfl hm₀_pos hS₁_ge1
      (le_max_left _ _) (le_max_right _ _) hCE (le_max_right _ _)
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
      (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) le_rfl hE_der hJ_der hu x₀ hsS₁ hsT
  refine ⟨fun {s} hsS₁ hsT ↦
    dampedFunctional_slab_dissip_of_pt hp hS₁_ge1 hlam₀
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hlam₀.le)
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hlam₀.le)
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hlam₀.le)
      hu x₀ hN_pt hsS₁ hsT, fun {s₀} hs₀S₂ hs₀T ↦
    dampedFunctional_lower_bound_aux hp hpm hp1 (m₀ := m₀) (b := b) (A₀ := A₀)
      (S₁ := S₁) (S₂ := S₂) (lam₀ := lam₀) (C_sub := C_sub) (C_lh := C_lh)
      (Mρ := Mρ) (Mwt := Mwt) (q := q) (c_ode := c_ode) (T_star := T_star)
      rfl hb_pos hA₀ hS₂_ge hS₂_ge1 hlam₀ hC_sub hC_lh (le_max_right 1 _)
      rfl hMwt_pos rfl hq rfl hc_ode
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _))))
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _))))
      hsub_bd hlh_bd hblow hu x₀ hN_pt hs₀S₂ hs₀T⟩

end Papers.arxiv_2102_00768

end
