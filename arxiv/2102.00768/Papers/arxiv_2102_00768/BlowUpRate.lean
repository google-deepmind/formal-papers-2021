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

public import Papers.arxiv_2102_00768.LyapunovFunctional
public import Papers.arxiv_2102_00768.ODEBlowUp
import PaperLib.Analysis.NonlinearParabolicRegularity.InteriorDeGiorgi.LocalBoundedness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lyapunov Functional, Similarity `L^∞` Bounds, and Type I Blow-Up Rate

Combines the monotonicity and universal lower bound of the similarity-variable Lyapunov functional
with the Giga–Matsui–Sasayama bootstrap and interior parabolic De Giorgi `L^∞` regularity to
establish the main theorems of Hamza–Zaag (`arXiv:2102.00768v2`) under standard Lean axioms.

## Main declarations

- `exists_lyapunovFunctional_t1`: verbatim Theorem 1 (`\label{t1}`, `\eqref{t1lyap}`), yielding
  $t_1 \in [0, T)$ and $\theta > 0$ such that the Lyapunov functional decreases over every unit
  similarity slab $[s, s + 1]$ for all $s \ge -\log(T - t_1)$ and $x_0 \in \mathbb{R}^N$.
- `exists_lyapunov_global_similarity_bounds`: Corollary 4 (`\label{4dec1}`), giving uniform
  $\gamma = 0$ global similarity energy bounds, `|L(w(s), s)| ≤ K`, and structural inequalities.
- `exists_similarity_lp_slab_unif_bounds`: Proposition 3.5 (`\label{19dec3bis}`) and the uniform
  pointwise $L^{p + 1 - \varepsilon}(\mathbf{B}_R)$ estimate (`\eqref{k2}`).
- `exists_similarity_linfty_bound`: uniform $L^\infty$ bound on similarity variables
  $|w_{x_0, T}(y, s)| \le M_{25}$ across all centers $x_0$ and spatial points $y$.
- `exists_blowUp_rate_upper_bound`: Theorem 2 (`\label{t2}`, `\eqref{Heatest}`), upper blow-up
  rate $\|u(t)\|_{L^\infty(\mathbb{R}^N)} \le K \psi_T(t)$ on $[t_2, T)$ with $t_2 \in [t_1, T)$.
- `isTypeIBlowUp_of_isSemilinearHeatBlowUpSol`,
  `not_isTypeIIBlowUp_of_isSemilinearHeatBlowUpSol`: Type I blow-up classification and absence of
  Type II blow-up (`\eqref{BlowupIII}`).
- `exists_lyapunovFunctional_and_blowUp_rate`: combined headline theorem pairing Theorem 1,
  Theorem 2, and the sharp ODE comparison lower bound.

## Source correspondence

Formalizes Theorem 1 (`\label{t1}`), Theorem 2 (`\label{t2}`), Corollary 4 (`\label{4dec1}`),
Proposition 3.5 (`\label{19dec3bis}`), and Section 3.3 of
`main.tex` (`arXiv:2102.00768v2`).

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2102_00768

/-! ### Part 1: Verbatim Theorem 1 (`\label{t1}`) -/

/-- Theorem 1 (`\label{t1}`, `\eqref{t1lyap}`): for every Sobolev-subcritical finite-time blow-up
solution `u` with blow-up time `T > 0`, there exist `t₁ ∈ [0, T)` and `θ > 0` such that the
similarity-variable Lyapunov functional satisfies the unit-slab dissipation inequality for all
`x₀ ∈ ℝ^N` and all `s ≥ -log(T - t₁)`. -/
theorem exists_lyapunovFunctional_t1 {N : ℕ} {p a T : ℝ} (hp : IsSubcritical N p)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u) :
    ∃ t₁ ∈ Ico 0 T, ∃ θ > (0 : ℝ),
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, -Real.log (T - t₁) ≤ s →
        let w := similarityTransform p a T x₀ u
        lyapunovFunctional p a θ (s + 1) (w (s + 1)) - lyapunovFunctional p a θ s (w s) ≤
          -(1 / 2) * ∫ τ in Icc s (s + 1),
            ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y := by
  obtain ⟨c₀, hc₀, _, _, h_deriv⟩ := exists_lyapunovFunctional_deriv_le (N := N) (a := a) hp
  obtain ⟨S₃, _, θ, hθ, h_pt⟩ := h_deriv hu
  let s_init : ℝ := max (c₀ - Real.log T) S₃
  let t₁ : ℝ := T - Real.exp (-s_init)
  have hs_gt : -Real.log T < s_init := by
    have : c₀ - Real.log T ≤ s_init := le_max_left _ _
    linarith only [hc₀, this]
  have hexp_lt : Real.exp (-s_init) < T := by
    rw [← Real.exp_log hu.blowUpTime_pos]
    exact Real.exp_lt_exp.mpr (by linarith only [hs_gt])
  have ht₁_mem : t₁ ∈ Ico 0 T :=
    ⟨by dsimp only [t₁]; linarith only [hexp_lt],
     by dsimp only [t₁]; linarith only [Real.exp_pos (-s_init)]⟩
  have hlog_eq : -Real.log (T - t₁) = s_init := by
    have hsub : T - t₁ = Real.exp (-s_init) := by dsimp only [t₁]; ring
    rw [hsub, Real.log_exp, neg_neg]
  refine ⟨t₁, ht₁_mem, θ, hθ, fun x₀ {s} hs ↦ ?_⟩
  rw [hlog_eq] at hs
  exact (h_pt x₀ hs).2.2

/-! ### Part 2: Corollary 4 (`\label{4dec1}`) -/

private lemma lyapunovFunctional_upper_at_slice {N : ℕ} {p a T θ s₀ : ℝ} (hp : 1 < p)
    (hθ : 0 < θ) (hs₀1 : 1 ≤ s₀) (hs₀T : -Real.log T < s₀)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u) :
    ∃ M_up > (0 : ℝ), ∀ x₀ : EuclideanSpace ℝ (Fin N),
      lyapunovFunctional p a θ s₀ (similarityTransform p a T x₀ u s₀) ≤ M_up := by
  have hs₀0 : 0 < s₀ := by linarith only [hs₀1]
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨B₀, hB₀, hsub₀⟩ := exists_subslab_bounds_similarityTransform hp hu hs₀0 hs₀T le_rfl
  let Mρ : ℝ := ∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y
  have hMρ_pos : 0 < Mρ := integral_gaussianWeight_pos
  let C_en : ℝ := 1 / 2 * B₀ ^ 2 + 1 / (2 * (p - 1)) * B₀ ^ 2
  have hC_en_nn : 0 ≤ C_en := by dsimp only [C_en]; positivity
  let E_up : ℝ := C_en * Mρ
  have hE_up_nn : 0 ≤ E_up := mul_nonneg hC_en_nn hMρ_pos.le
  let M_up : ℝ := Real.exp (p + 3) * E_up + θ + 1
  refine ⟨M_up, by dsimp only [M_up]; positivity, fun x₀ ↦ ?_⟩
  let w := similarityTransform p a T x₀ u
  obtain ⟨hB_pt, _, _, _, _⟩ := hsub₀ x₀
  have hE_le : naturalEnergy p a s₀ (w s₀) ≤ E_up := by
    let W₀ : ℝ := Real.exp (-(p + 1) * s₀ / (p - 1)) * s₀ ^ (2 * a / (p - 1))
    have hW₀_nn : 0 ≤ W₀ := by dsimp only [W₀]; positivity
    have h1 := (integrable_grad_w_sq_gaussianWeight hp x₀ hu hs₀0 hs₀T).const_mul (1 / 2 : ℝ)
    have h2 := (integrable_w_sq_gaussianWeight hp x₀ hu hs₀0 hs₀T).const_mul (1 / (2 * (p - 1)))
    have h3 := (integrable_potential_gaussianWeight hp x₀ hu hs₀0 hs₀T).const_mul W₀
    have hint_nat : Integrable (fun y ↦
        (1 / 2 * ‖∇ (w s₀) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w s₀ y) ^ 2 -
          W₀ * potential p a (scalingPhi p a s₀ * w s₀ y)) * gaussianWeight y) :=
      ((h1.add h2).sub h3).congr (ae_of_all _ fun y ↦ by
        dsimp only [Pi.sub_apply, Pi.add_apply]; ring)
    rw [naturalEnergy_def]
    calc ∫ y, (1 / 2 * ‖∇ (w s₀) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w s₀ y) ^ 2 -
            W₀ * potential p a (scalingPhi p a s₀ * w s₀ y)) * gaussianWeight y
        ≤ ∫ y, C_en * gaussianWeight y := by
          refine integral_mono hint_nat (integrable_gaussianWeight.const_mul C_en) fun y ↦ ?_
          have hw_le := (hB_pt s₀ ⟨le_rfl, le_rfl⟩ y).1
          have hgw_le := (hB_pt s₀ ⟨le_rfl, le_rfl⟩ y).2.1
          have hw_sq : (w s₀ y) ^ 2 ≤ B₀ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw_le 2
          have hgw_sq : ‖∇ (w s₀) y‖ ^ 2 ≤ B₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgw_le 2
          have hF_nn : 0 ≤ W₀ * potential p a (scalingPhi p a s₀ * w s₀ y) :=
            mul_nonneg hW₀_nn (potential_nonneg p a _)
          have hpt : 1 / 2 * ‖∇ (w s₀) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w s₀ y) ^ 2 -
              W₀ * potential p a (scalingPhi p a s₀ * w s₀ y) ≤ C_en := by
            dsimp only [C_en]
            have hm1 := mul_le_mul_of_nonneg_left hgw_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
            have hm2 := mul_le_mul_of_nonneg_left hw_sq (by positivity : 0 ≤ 1 / (2 * (p - 1)))
            linarith only [hm1, hm2, hF_nn]
          exact mul_le_mul_of_nonneg_right hpt (gaussianWeight_pos y).le
      _ = E_up := by rw [integral_const_mul]
  have hL0_le : lyapunovBase p a s₀ (w s₀) ≤ E_up := by
    rw [lyapunovBase_def]
    have hq_nn : 0 ≤ 1 / (s₀ * Real.sqrt s₀) * ∫ y, (w s₀ y) ^ 2 * gaussianWeight y :=
      mul_nonneg (by positivity)
        (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le)
    linarith only [hE_le, hq_nn]
  have hexp_le : Real.exp ((p + 3) / Real.sqrt s₀) ≤ Real.exp (p + 3) :=
    Real.exp_le_exp.mpr (div_le_self (by linarith only [hp]) (Real.one_le_sqrt.mpr hs₀1))
  have hθ_le : θ / s₀ ^ (3 / 4 : ℝ) ≤ θ :=
    div_le_self hθ.le (Real.one_le_rpow hs₀1 (by norm_num))
  rw [lyapunovFunctional_def]
  have hm1 := mul_le_mul_of_nonneg_left hL0_le (Real.exp_pos ((p + 3) / Real.sqrt s₀)).le
  have hm2 := mul_le_mul_of_nonneg_right hexp_le hE_up_nn
  dsimp only [M_up]; linarith only [hm1, hm2, hθ_le]

private lemma lyapunovFunctional_antitone_from {N : ℕ} {p a T θ s₀ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (x₀ : EuclideanSpace ℝ (Fin N))
    (h_mon : ∀ {r : ℝ}, s₀ ≤ r →
      DifferentiableAt ℝ (fun τ ↦ lyapunovFunctional p a θ τ (similarityTransform p a T x₀ u τ)) r ∧
      deriv (fun τ ↦ lyapunovFunctional p a θ τ (similarityTransform p a T x₀ u τ)) r ≤ 0)
    {s : ℝ} (hs : s₀ ≤ s) :
    lyapunovFunctional p a θ s (similarityTransform p a T x₀ u s) ≤
      lyapunovFunctional p a θ s₀ (similarityTransform p a T x₀ u s₀) := by
  let f : ℝ → ℝ := fun τ ↦ -lyapunovFunctional p a θ τ (similarityTransform p a T x₀ u τ)
  have hcont : ContinuousOn f (Icc s₀ s) := fun r hr ↦
    (h_mon hr.1).1.neg.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc s₀ s)) := fun r hr ↦
    (h_mon (interior_subset hr).1).1.neg.differentiableWithinAt
  have hder : ∀ r ∈ interior (Icc s₀ s), 0 ≤ deriv f r := fun r hr ↦ by
    have hpt := h_mon (interior_subset hr).1
    have hneg : HasDerivAt f (-deriv (fun τ ↦
        lyapunovFunctional p a θ τ (similarityTransform p a T x₀ u τ)) r) r :=
      hpt.1.hasDerivAt.neg
    rw [hneg.deriv]; linarith only [hpt.2]
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc s₀ s) hcont hdiff hder
  have hle := hmono (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  dsimp only [f] at hle; linarith only [hle]

/-- Corollary 4 (`\label{4dec1}`, `\eqref{3dec0}`–`\eqref{3dec25}`): uniform $\gamma = 0$ global
similarity energy bounds, boundedness of the Lyapunov functional `|L(w(s), s)| ≤ K`, and uniform
structural inequalities relating the weighted gradient, nonlinearity, and time derivative. -/
theorem exists_lyapunov_global_similarity_bounds {N : ℕ} {p a T : ℝ} (hp : IsSubcritical N p)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u) :
    ∃ S₄ ≥ (1 : ℝ), ∃ θ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ K > (0 : ℝ),
      HasGlobalSimilarityBounds N p a T 0 S₄ K u ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, max (1 - Real.log T) S₄ ≤ s →
        let w := similarityTransform p a T x₀ u
        |lyapunovFunctional p a θ s (w s)| ≤ K ∧
        s ^ (-a) * (∫ y, |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) ≤
          C * (∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y) + K ∧
        ∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y ≤
          C * s ^ (-a) * (∫ y, |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) + K ∧
        ∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y ≤
          C * Real.sqrt (∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) + K := by
  have hp1 : 1 < p := (isSubcritical_iff N p).mp hp |>.1
  obtain ⟨c₀, hc₀, S₂, hS₂, M₁₀, hM₁₀, h_low⟩ :=
    exists_lyapunovFunctional_lower_bound (N := N) (a := a) hp
  obtain ⟨S_low, hS_low, θ, hθ, h_pt⟩ := h_low hu
  have hS_low_ge1 : 1 ≤ S_low := hS₂.trans hS_low
  let s₀ : ℝ := max (c₀ - Real.log T) S_low
  have hs₀1 : 1 ≤ s₀ := hS_low_ge1.trans (le_max_right _ _)
  have hs₀T : -Real.log T < s₀ := by linarith only [hc₀, le_max_left (c₀ - Real.log T) S_low]
  obtain ⟨M_up, hM_up, hL_up₀⟩ := lyapunovFunctional_upper_at_slice hp1 hθ hs₀1 hs₀T hu
  let M₁₁ : ℝ := max M₁₀ M_up
  have hM₁₁_pos : 0 < M₁₁ := lt_of_lt_of_le hM₁₀ (le_max_left _ _)
  have hL_abs : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, s₀ ≤ s →
      |lyapunovFunctional p a θ s (similarityTransform p a T x₀ u s)| ≤ M₁₁ := fun x₀ {s} hs ↦ by
    have hmon : ∀ {r : ℝ}, s₀ ≤ r →
        DifferentiableAt ℝ
          (fun τ ↦ lyapunovFunctional p a θ τ (similarityTransform p a T x₀ u τ)) r ∧
        deriv (fun τ ↦ lyapunovFunctional p a θ τ (similarityTransform p a T x₀ u τ)) r ≤ 0 := by
      intro r hr
      obtain ⟨hdiff, hder, _, _⟩ := h_pt x₀ hr
      have hint_nn : 0 ≤ (1 / 2 : ℝ) *
          ∫ y, (deriv (fun τ ↦ similarityTransform p a T x₀ u τ y) r) ^ 2 * gaussianWeight y :=
        mul_nonneg (by norm_num) (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _)
          (gaussianWeight_pos y).le)
      exact ⟨hdiff, by linarith only [hder, hint_nn]⟩
    have h_le := (lyapunovFunctional_antitone_from x₀ hmon hs).trans (hL_up₀ x₀)
    have h_ge := (h_pt x₀ hs).2.2.2
    exact abs_le.mpr ⟨by linarith only [h_ge, le_max_left M₁₀ M_up],
      h_le.trans (le_max_right M₁₀ M_up)⟩
  let S₀ : ℝ := max S_low (c₀ - Real.log T)
  have hS₀_ge1 : 1 ≤ S₀ := hS_low_ge1.trans (le_max_left _ _)
  have hs₀_of_S₀ : ∀ {s : ℝ}, max (1 - Real.log T) S₀ ≤ s → s₀ ≤ s := fun {s} hs ↦ by
    have hS₀_s : S₀ ≤ s := (le_max_right _ _).trans hs
    exact max_le ((le_max_right _ _).trans hS₀_s) ((le_max_left _ _).trans hS₀_s)
  let c_J : ℝ → ℝ := fun s ↦ -(1 / (s * Real.sqrt s))
  have hcJ : ∀ {s : ℝ}, S₀ ≤ s → |c_J s| ≤ 1 / s := fun {s} hs ↦ by
    have hs1 : 1 ≤ s := hS₀_ge1.trans hs
    have hs0 : 0 < s := by linarith only [hs1]
    dsimp only [c_J]
    rw [abs_neg, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le hs0 (le_mul_of_one_le_right hs0.le (Real.one_le_sqrt.mpr hs1))
  let E₀ : ℝ := max (2 * (M_up + M₁₀)) (M₁₁ + θ) + 1
  have hE₀_pos : 0 < E₀ := by dsimp only [E₀]; positivity
  have hdiss : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, max (1 - Real.log T) S₀ ≤ s →
      let w := similarityTransform p a T x₀ u
      |naturalEnergy p a s (w s) + c_J s * (∫ y, (w s y) ^ 2 * gaussianWeight y)| ≤ E₀ ∧
      ∫ τ in Icc s (s + 1), (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) ≤ E₀ := by
    intro x₀ s hs w
    have hs_s₀ : s₀ ≤ s := hs₀_of_S₀ hs
    have hs1 : 1 ≤ s := hs₀1.trans hs_s₀
    have hs0 : 0 < s := by linarith only [hs1]
    have hL_s := hL_abs x₀ hs_s₀
    have hslab := (h_pt x₀ hs_s₀).2.2.1
    have hL0_eq : naturalEnergy p a s (w s) + c_J s * (∫ y, (w s y) ^ 2 * gaussianWeight y) =
        lyapunovBase p a s (w s) := by
      rw [lyapunovBase_def]; dsimp only [c_J]; ring
    have hL0_bd : |lyapunovBase p a s (w s)| ≤ M₁₁ + θ := by
      have hθ_nn : 0 ≤ θ / s ^ (3 / 4 : ℝ) := div_nonneg hθ.le (Real.rpow_nonneg hs0.le _)
      have hθ_le : θ / s ^ (3 / 4 : ℝ) ≤ θ :=
        div_le_self hθ.le (Real.one_le_rpow hs1 (by norm_num))
      have hexp_ge1 : 1 ≤ Real.exp ((p + 3) / Real.sqrt s) :=
        Real.one_le_exp (div_nonneg (by linarith only [hp1]) (Real.sqrt_nonneg s))
      have hexp_abs : Real.exp ((p + 3) / Real.sqrt s) * |lyapunovBase p a s (w s)| ≤ M₁₁ + θ := by
        rw [← abs_of_pos (Real.exp_pos ((p + 3) / Real.sqrt s)), ← abs_mul]
        rw [lyapunovFunctional_def] at hL_s
        refine abs_le.mpr ⟨?_, ?_⟩ <;>
          linarith only [(abs_le.mp hL_s).1, (abs_le.mp hL_s).2, hθ_nn, hθ_le]
      exact (le_mul_of_one_le_left (abs_nonneg _) hexp_ge1).trans hexp_abs
    have hdt_bd : ∫ τ in Icc s (s + 1),
        (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) ≤ 2 * (M_up + M₁₀) := by
      have h_low1 := (h_pt x₀ (hs_s₀.trans (le_add_of_nonneg_right zero_le_one))).2.2.2
      have h_up_s : lyapunovFunctional p a θ s (w s) ≤ M_up := by
        have hmon : ∀ {r : ℝ}, s₀ ≤ r →
            DifferentiableAt ℝ
              (fun τ ↦ lyapunovFunctional p a θ τ (similarityTransform p a T x₀ u τ)) r ∧
            deriv (fun τ ↦ lyapunovFunctional p a θ τ
              (similarityTransform p a T x₀ u τ)) r ≤ 0 := by
          intro r hr
          obtain ⟨hdiff, hder, _, _⟩ := h_pt x₀ hr
          have hint_nn : 0 ≤ (1 / 2 : ℝ) *
              ∫ y, (deriv (fun τ ↦ similarityTransform p a T x₀ u τ y) r) ^ 2 *
                gaussianWeight y :=
            mul_nonneg (by norm_num) (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _)
              (gaussianWeight_pos y).le)
          exact ⟨hdiff, by linarith only [hder, hint_nn]⟩
        exact (lyapunovFunctional_antitone_from x₀ hmon hs_s₀).trans (hL_up₀ x₀)
      dsimp only [w] at hslab h_low1 h_up_s ⊢
      linarith only [hslab, h_up_s, h_low1]
    refine ⟨?_, ?_⟩
    · rw [hL0_eq]
      exact hL0_bd.trans
        (by dsimp only [E₀]; linarith only [le_max_right (2 * (M_up + M₁₀)) (M₁₁ + θ)])
    · exact hdt_bd.trans
        (by dsimp only [E₀]; linarith only [le_max_left (2 * (M_up + M₁₀)) (M₁₁ + θ)])
  obtain ⟨S₁, C, K_raw, hS₀_S₁, hS₁_ge1, hC_pos, hK_raw, hgb_raw, hstr⟩ :=
    exists_globalSimilarityBounds_of_derivSq_dissipation
      hp1 hu hS₀_ge1 hE₀_pos zero_le_one hcJ hdiss
  let K : ℝ := max K_raw M₁₁
  have hK_pos : 0 < K := lt_of_lt_of_le hK_raw (le_max_left _ _)
  have hK_raw_le : K_raw ≤ K := le_max_left _ _
  have hM₁₁_le : M₁₁ ≤ K := le_max_right _ _
  have hgb : HasGlobalSimilarityBounds N p a T 0 S₁ K u := by
    rw [hasGlobalSimilarityBounds_iff] at hgb_raw ⊢
    obtain ⟨h1, _, hfn⟩ := hgb_raw
    refine ⟨h1, hK_pos, fun x₀ {s} hs ↦ ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hfn x₀ hs
    simp only [Real.rpow_zero, mul_one, mul_zero] at a1 a2 a3 a4 a5 a6 ⊢
    exact ⟨a1.trans hK_raw_le, a2.trans hK_raw_le, a3.trans hK_raw_le, a4.trans hK_raw_le,
      a5.trans hK_raw_le, a6.trans hK_raw_le⟩
  refine ⟨S₁, hS₁_ge1, θ, hθ, C, hC_pos, K, hK_pos, hgb, fun x₀ {s} hs ↦ ?_⟩
  obtain ⟨hs1, hs2, hs3⟩ := hstr x₀ hs
  have hs_s₀ : s₀ ≤ s := hs₀_of_S₀ ((max_le_max_left _ hS₀_S₁).trans hs)
  exact ⟨(hL_abs x₀ hs_s₀).trans hM₁₁_le, by linarith only [hs1, hK_raw_le],
    by linarith only [hs2, hK_raw_le], by linarith only [hs3, hK_raw_le]⟩

/-! ### Part 3: Proposition 3.5 (`\label{19dec3bis}`) and uniform `L^{p+1-ε}` bound -/

/-- Proposition 3.5 (`\label{19dec3bis}`, `(E_{q, R, \varepsilon})`) and the uniform pointwise
$L^{p + 1 - \varepsilon}(\mathbf{B}_R)$ estimate (`\eqref{k2}`). -/
theorem exists_similarity_lp_slab_unif_bounds {N : ℕ} {p a q R ε : ℝ} (hp : IsSubcritical N p)
    (hq : 2 ≤ q) (hR : 0 < R) (hε : ε ∈ Ioo 0 (p - 1)) {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u) :
    ∃ S₅ ≥ (1 : ℝ), ∃ M₂₀ > (0 : ℝ), ∃ M₂₂ > (0 : ℝ),
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, max (1 - Real.log T) S₅ ≤ s →
        let w := similarityTransform p a T x₀ u
        ∫ τ in Icc s (s + 1), (∫ y in Metric.ball 0 R, |w τ y| ^ (p - ε + 1)) ^ q ≤ M₂₀ ∧
        ∫ y in Metric.ball 0 R, |w s y| ^ (p + 1 - ε) ≤ M₂₂ := by
  have hp1 : 1 < p := (isSubcritical_iff N p).mp hp |>.1
  obtain ⟨S₄, hS₄, _, _, _, _, _, _, hgb, _⟩ := exists_lyapunov_global_similarity_bounds hp hu
  obtain ⟨c₀, _, S, hS, μ, _, hμ0, hres⟩ :=
    exists_lp_slab_and_pointwise_of_globalBounds (N := N) (p := p) (a := a) (γ := 0) (S₀ := S₄)
      (q := q) (R := R) (ε := ε) hp1 le_rfl hS₄ hq hR hε
  have hμ : μ = 0 := hμ0 rfl
  subst hμ
  obtain ⟨M₂₀, hM₂₀, M₂₂, hM₂₂, hbd⟩ := hres hu hgb
  let S₅ : ℝ := max S (c₀ - Real.log T)
  have hS₅_ge1 : 1 ≤ S₅ := (hS₄.trans hS).trans (le_max_left _ _)
  refine ⟨S₅, hS₅_ge1, M₂₀, hM₂₀, M₂₂, hM₂₂, fun x₀ {s} hs ↦ ?_⟩
  have hS₅_s : S₅ ≤ s := (le_max_right _ _).trans hs
  have hs_c : max (c₀ - Real.log T) S ≤ s :=
    max_le ((le_max_right _ _).trans hS₅_s) ((le_max_left _ _).trans hS₅_s)
  obtain ⟨h1, h2⟩ := hbd x₀ hs_c
  simp only [Real.rpow_zero, mul_one] at h1 h2
  exact ⟨h1, h2⟩

/-! ### Part 4: Uniform `L^∞` bound on similarity variables -/

private lemma subcritical_parabolic_gap {N : ℕ} {p : ℝ} (hp : IsSubcritical N p) :
    (N : ℝ) * (p - 1) < 2 * (p + 1) := by
  obtain ⟨hp1, hN3⟩ := (isSubcritical_iff N p).mp hp
  by_cases h3 : 3 ≤ N
  · have hNm : (0 : ℝ) < (N : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3
      linarith only [this]
    have hlt := (lt_div_iff₀ hNm).mp (hN3 h3)
    linarith only [hlt]
  · have hN2 : (N : ℝ) ≤ 2 := by
      have : N ≤ 2 := by omega
      exact_mod_cast this
    have hpm : 0 < p - 1 := sub_pos.mpr hp1
    nlinarith only [hN2, hpm, hp1]

private lemma continuousOn_Ioi_prod_of_Icc {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {s₀ : ℝ} {U : Set α} {f : ℝ × α → β}
    (h : ∀ s₁ s₂ : ℝ, s₀ < s₁ → s₁ ≤ s₂ → ContinuousOn f (Icc s₁ s₂ ×ˢ univ)) :
    ContinuousOn f (Ioi s₀ ×ˢ U) := by
  intro ⟨t, x⟩ ⟨ht, _⟩
  let s₁ : ℝ := (s₀ + t) / 2
  let s₂ : ℝ := t + 1
  have hcont := h s₁ s₂ (by dsimp only [s₁]; linarith only [mem_Ioi.mp ht])
    (by dsimp only [s₁, s₂]; linarith only [mem_Ioi.mp ht])
  have hnhds : Icc s₁ s₂ ×ˢ (univ : Set α) ∈ 𝓝 (t, x) :=
    Filter.mem_of_superset (prod_mem_nhds
      (Ioo_mem_nhds (by dsimp only [s₁]; linarith only [mem_Ioi.mp ht]) (lt_add_one t)) univ_mem)
      (prod_mono Ioo_subset_Icc_self (subset_univ _))
  exact (hcont.continuousAt hnhds).continuousWithinAt

private lemma isClassicalParabolicDriftSolOnIoi_similarityTransform {N : ℕ} {p a T s_init R : ℝ}
    (hp : 1 < p) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (hs_pos : 0 < s_init) (hs_T : -Real.log T < s_init) (x₀ : EuclideanSpace ℝ (Fin N)) :
    let w := similarityTransform p a T x₀ u
    let b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun _ y ↦ (1 / 2 : ℝ) • y
    let H : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun s y ↦
      -(1 / (p - 1)) * (1 - a / s) * w s y +
        Real.exp (-p * s / (p - 1)) * s ^ (a / (p - 1)) *
          nonlinearity p a (scalingPhi p a s * w s y)
    PDE.IsClassicalParabolicDriftSolOnIoi s_init R b H w := by
  intro w b H
  rw [PDE.isClassicalParabolicDriftSolOnIoi_def]
  have hsub : ∀ s₁ s₂ : ℝ, s_init < s₁ → s₁ ≤ s₂ →
      ContinuousOn (Function.uncurry w) (Icc s₁ s₂ ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ ∇ (w q.1) q.2) (Icc s₁ s₂ ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ Δ (w q.1) q.2) (Icc s₁ s₂ ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ deriv (fun τ ↦ w τ q.2) q.1)
        (Icc s₁ s₂ ×ˢ univ) := fun s₁ s₂ hs₁ hs₁₂ ↦ by
    obtain ⟨_, _, hbd⟩ := exists_subslab_bounds_similarityTransform hp hu (hs_pos.trans hs₁)
      (hs_T.trans hs₁) hs₁₂
    exact (hbd x₀).2
  refine ⟨continuousOn_Ioi_prod_of_Icc fun s₁ s₂ h1 h2 ↦ (hsub s₁ s₂ h1 h2).1,
    fun t ht ↦ ((contDiff_three_similarityTransform hp x₀ hu (hs_T.trans ht)).of_le
      (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffOn,
    continuousOn_Ioi_prod_of_Icc fun s₁ s₂ h1 h2 ↦ (hsub s₁ s₂ h1 h2).2.1,
    continuousOn_Ioi_prod_of_Icc fun s₁ s₂ h1 h2 ↦ (hsub s₁ s₂ h1 h2).2.2.1,
    fun t x ↦ deriv (fun τ ↦ w τ x) t,
    continuousOn_Ioi_prod_of_Icc fun s₁ s₂ h1 h2 ↦ (hsub s₁ s₂ h1 h2).2.2.2,
    fun t ht x _ ↦
      (hasDerivAt_similarityTransform hp x₀ hu (hs_pos.trans ht)
        (hs_T.trans ht) x).differentiableAt.hasDerivAt,
    fun t ht x _ ↦ ?_⟩
  dsimp only [b, H]
  rw [deriv_similarityTransform_eq hp x₀ hu (hs_pos.trans ht) (hs_T.trans ht) x,
    inner_smul_left]
  simp only [RCLike.conj_to_real]; ring

/-- Uniform $L^\infty$ bound on similarity variables
(`\eqref{equ:tmp2key1}`–`\eqref{equ:tmp2key221}`): for every Sobolev-subcritical finite-time
blow-up solution `u`, there exist `S_inf ≥ 1` and `M₂₅ > 0` such that `|w_{x₀, T}(y, s)| ≤ M₂₅`
for all centers `x₀`, all `s ≥ max(1 - log T, S_inf)`, and all `y ∈ ℝ^N`. -/
theorem exists_similarity_linfty_bound {N : ℕ} {p a T : ℝ} (hp : IsSubcritical N p)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u) :
    ∃ S_inf ≥ (1 : ℝ), ∃ M₂₅ > (0 : ℝ),
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, max (1 - Real.log T) S_inf ≤ s →
        ∀ y : EuclideanSpace ℝ (Fin N), |similarityTransform p a T x₀ u s y| ≤ M₂₅ := by
  have hp1 : 1 < p := (isSubcritical_iff N p).mp hp |>.1
  have hpm : 0 < p - 1 := sub_pos.mpr hp1
  obtain ⟨S₄, hS₄, _, _, _, _, K, hK, hgb, _⟩ := exists_lyapunov_global_similarity_bounds hp hu
  obtain ⟨_, _, hgb_fn⟩ := (hasGlobalSimilarityBounds_iff N p a T 0 S₄ K u).mp hgb
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · let Mwt : ℝ := ∫ y : EuclideanSpace ℝ (Fin 0), gaussianWeight y
    have hMwt_pos : 0 < Mwt := integral_gaussianWeight_pos
    let M₂₅ : ℝ := Real.sqrt (K / Mwt)
    refine ⟨S₄, hS₄, M₂₅, Real.sqrt_pos.mpr (div_pos hK hMwt_pos), fun x₀ {s} hs y ↦ ?_⟩
    obtain ⟨_, hw2_le, _, _, _, _⟩ := hgb_fn x₀ hs
    simp only [Real.rpow_zero, mul_one] at hw2_le
    let w := similarityTransform p a T x₀ u
    have hconst : ∫ z : EuclideanSpace ℝ (Fin 0), (w s z) ^ 2 * gaussianWeight z =
        (w s y) ^ 2 * Mwt := by
      have heq : (fun z : EuclideanSpace ℝ (Fin 0) ↦ (w s z) ^ 2 * gaussianWeight z) =
          fun z ↦ (w s y) ^ 2 * gaussianWeight z := funext fun z ↦ by
        rw [Subsingleton.elim z y]
      rw [heq, integral_const_mul]
    rw [hconst] at hw2_le
    have hsq : (w s y) ^ 2 ≤ K / Mwt := (le_div_iff₀ hMwt_pos).mpr hw2_le
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  · let E := EuclideanSpace ℝ (Fin N)
    let δ : ℝ := 2 * (p + 1) - (N : ℝ) * (p - 1)
    have hδ_pos : 0 < δ := sub_pos.mpr (subcritical_parabolic_gap hp)
    let ε : ℝ := min ((p - 1) / 2) (min (1 / 2) (δ / (2 * ((N : ℝ) + 2))))
    have hε_pos : 0 < ε := lt_min (half_pos hpm) (lt_min (by norm_num) (by positivity))
    have hε_lt_pm : ε < p - 1 := (min_le_left _ _).trans_lt (half_lt_self hpm)
    have hε_le_half : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hε_mem : ε ∈ Ioo 0 (p - 1) := ⟨hε_pos, hε_lt_pm⟩
    let lam₁ : ℝ := p + 1 - ε
    let d₁ : ℝ := p - 1 + ε
    have hd₁_pos : 0 < d₁ := by dsimp only [d₁]; linarith only [hpm, hε_pos]
    have hlam₁_pos : 0 < lam₁ := by dsimp only [lam₁]; linarith only [hp1, hε_lt_pm]
    let α' : ℝ := lam₁ / d₁
    have hα'_ge1 : 1 ≤ α' := by
      dsimp only [α', lam₁, d₁]
      rw [one_le_div hd₁_pos]; linarith only [hε_le_half]
    have hα'_pos : 0 < α' := lt_of_lt_of_le one_pos hα'_ge1
    have hNα_lt1 : (N : ℝ) / (2 * α') < 1 := by
      have hε_δ : ε ≤ δ / (2 * ((N : ℝ) + 2)) := (min_le_right _ _).trans (min_le_right _ _)
      have hmul_ε : ε * (2 * ((N : ℝ) + 2)) ≤ δ :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((N : ℝ) + 2))).mp hε_δ
      have hnum : (N : ℝ) * d₁ < 2 * lam₁ := by
        dsimp only [d₁, lam₁, δ] at hmul_ε ⊢
        nlinarith only [hmul_ε, hδ_pos, hε_pos]
      rw [div_lt_one (by positivity : 0 < 2 * α')]
      dsimp only [α']
      rw [show 2 * (lam₁ / d₁) = (2 * lam₁) / d₁ by ring, lt_div_iff₀ hd₁_pos]
      exact hnum
    let gap : ℝ := 1 - (N : ℝ) / (2 * α')
    have hgap_pos : 0 < gap := sub_pos.mpr hNα_lt1
    let β' : ℝ := 2 / gap + 1
    have hβ'_ge1 : 1 ≤ β' := by dsimp only [β']; linarith only [div_pos two_pos hgap_pos]
    have hβ'_pos : 0 < β' := lt_of_lt_of_le one_pos hβ'_ge1
    have hsub_exp : 1 / β' + (N : ℝ) / (2 * α') < 1 := by
      have h1 : 1 / β' < gap := by
        rw [div_lt_iff₀ hβ'_pos]
        have : 2 / gap * gap = 2 := div_mul_cancel₀ 2 hgap_pos.ne'
        dsimp only [β']; nlinarith only [this, hgap_pos]
      dsimp only [gap] at h1; linarith only [h1]
    obtain ⟨S₅, hS₅, _, _, M₂₂, hM₂₂, hlp_bd⟩ :=
      exists_similarity_lp_slab_unif_bounds (N := N) (p := p) (a := a) (q := 2) (R := 4) (ε := ε)
        hp le_rfl (by norm_num) hε_mem hu
    obtain ⟨C_nl, hC_nl, hnl_all⟩ := exists_scaled_nonlinearity_upper hp1 a
    obtain ⟨Cε, hCε, hnl_up⟩ := hnl_all ε hε_mem
    let C_g : ℝ := (1 + |a|) / (p - 1) + Cε + C_nl
    have hC_g_pos : 0 < C_g := by dsimp only [C_g]; positivity
    let V4 : ℝ := volume.real (ball (0 : E) 4)
    have hV4_nn : 0 ≤ V4 := ENNReal.toReal_nonneg
    let M_sp : ℝ := C_g * M₂₂ ^ (1 / α') + C_g * V4 ^ (1 / α')
    have hM_sp_pos : 0 < M_sp := by dsimp only [M_sp]; positivity
    let μ₂ : ℝ := M_sp ^ β'
    have hμ₂_nn : 0 ≤ μ₂ := Real.rpow_nonneg hM_sp_pos.le _
    let μ₃ : ℝ := Real.exp 4 * K
    have hμ₃_nn : 0 ≤ μ₃ := by dsimp only [μ₃]; positivity
    obtain ⟨M₂₅, hM₂₅_pos, hDG⟩ := PDE.exists_interior_parabolic_linfty_bound_Ioi
      (N := N) (R := 4) (τ := 1 / 2) (α' := α') (β' := β') (μ₁ := 2) (μ₂ := μ₂) (μ₃ := μ₃)
      hN (by norm_num) (by norm_num) hα'_ge1 hβ'_pos hsub_exp (by norm_num) hμ₂_nn hμ₃_nn
    let s_init : ℝ := max (max (1 - Real.log T) S₄) (max (1 - Real.log T) S₅)
    have hs_init_ge1 : 1 ≤ s_init := (hS₄.trans (le_max_right _ _)).trans (le_max_left _ _)
    have hs_init_pos : 0 < s_init := by linarith only [hs_init_ge1]
    have hs_init_T : -Real.log T < s_init := by
      have : 1 - Real.log T ≤ s_init := (le_max_left _ _).trans (le_max_left _ _)
      linarith only [this]
    have hbd_zero : ∀ (x₀ : E) {s : ℝ}, s_init + 1 / 2 < s →
        |similarityTransform p a T x₀ u s 0| ≤ M₂₅ := fun x₀ {s} hs ↦ by
      let w := similarityTransform p a T x₀ u
      let b : ℝ → E → E := fun _ y ↦ (1 / 2 : ℝ) • y
      let H : ℝ → E → ℝ := fun τ y ↦
        -(1 / (p - 1)) * (1 - a / τ) * w τ y +
          Real.exp (-p * τ / (p - 1)) * τ ^ (a / (p - 1)) *
            nonlinearity p a (scalingPhi p a τ * w τ y)
      let g : ℝ → E → ℝ := fun τ y ↦ C_g * (|w τ y| ^ d₁ + 1)
      have hsol := isClassicalParabolicDriftSolOnIoi_similarityTransform (R := 4) hp1 hu
        hs_init_pos hs_init_T x₀
      have hb_bd : ∀ t > s_init, ∀ x ∈ ball (0 : E) 4, ‖b t x‖ ≤ 2 := fun _ _ x hx ↦ by
        dsimp only [b]
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hx4 : ‖x‖ < 4 := mem_ball_zero_iff.mp hx
        linarith only [hx4]
      have hH_bd : ∀ t > s_init, ∀ x ∈ ball (0 : E) 4, |H t x| ≤ g t x * (|w t x| + 1) := by
        intro t ht x _
        have ht1 : 1 ≤ t := hs_init_ge1.trans ht.le
        have ht0 : 0 < t := by linarith only [ht1]
        have h1_term : |-(1 / (p - 1)) * (1 - a / t) * w t x| ≤
            ((1 + |a|) / (p - 1)) * (|w t x| + 1) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hpm)]
          have ha_le : |1 - a / t| ≤ 1 + |a| := by
            have h1 := abs_sub (1 : ℝ) (a / t)
            rw [abs_one, abs_div, abs_of_pos ht0] at h1
            linarith only [h1, div_le_self (abs_nonneg a) ht1]
          have hm := mul_le_mul_of_nonneg_left ha_le (one_div_pos.mpr hpm).le
          have hmul : 1 / (p - 1) * |1 - a / t| * |w t x| ≤
              (1 + |a|) / (p - 1) * |w t x| := by
            have h1 : 1 / (p - 1) * |1 - a / t| ≤ (1 + |a|) / (p - 1) :=
              hm.trans_eq (one_div_mul_eq_div (p - 1) (1 + |a|))
            exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          have hle1 : |w t x| ≤ |w t x| + 1 := le_add_of_nonneg_right zero_le_one
          exact hmul.trans (mul_le_mul_of_nonneg_left hle1 (by positivity))
        have h2_term : |Real.exp (-p * t / (p - 1)) * t ^ (a / (p - 1)) *
              nonlinearity p a (scalingPhi p a t * w t x)| ≤
            (Cε + C_nl * |w t x| ^ d₁) * (|w t x| + 1) := by
          have hW_nn : 0 ≤ Real.exp (-p * t / (p - 1)) * t ^ (a / (p - 1)) := by positivity
          rw [abs_mul, abs_of_nonneg hW_nn]
          have hup := hnl_up t ht1 (w t x)
          have hrpow_split : |w t x| ^ (p + ε) = |w t x| ^ d₁ * |w t x| := by
            rcases eq_or_ne (w t x) 0 with h0 | hne
            · simp [h0, Real.zero_rpow (by linarith only [hp1, hε_pos] : p + ε ≠ 0)]
            · have ha_pos : 0 < |w t x| := abs_pos.mpr hne
              rw [show p + ε = d₁ + 1 by dsimp only [d₁]; ring, Real.rpow_add ha_pos, Real.rpow_one]
          rw [hrpow_split] at hup
          have h1 : Cε ≤ Cε * (|w t x| + 1) :=
            le_mul_of_one_le_right hCε.le (by linarith only [abs_nonneg (w t x)])
          have h2 : C_nl * (|w t x| ^ d₁ * |w t x|) ≤ C_nl * |w t x| ^ d₁ * (|w t x| + 1) := by
            have hle_w : |w t x| ≤ |w t x| + 1 := le_add_of_nonneg_right zero_le_one
            have hnn_c : 0 ≤ C_nl * |w t x| ^ d₁ :=
              mul_nonneg hC_nl.le (Real.rpow_nonneg (abs_nonneg (w t x)) d₁)
            have := mul_le_mul_of_nonneg_left hle_w hnn_c
            linarith only [this]
          linarith only [hup, h1, h2]
        have htri := abs_add_le (-(1 / (p - 1)) * (1 - a / t) * w t x)
          (Real.exp (-p * t / (p - 1)) * t ^ (a / (p - 1)) *
            nonlinearity p a (scalingPhi p a t * w t x))
        have hcoef : (1 + |a|) / (p - 1) + (Cε + C_nl * |w t x| ^ d₁) ≤
            C_g * (|w t x| ^ d₁ + 1) := by
          have hd_nn : 0 ≤ |w t x| ^ d₁ := Real.rpow_nonneg (abs_nonneg _) _
          have h0_nn : 0 ≤ (1 + |a|) / (p - 1) := by positivity
          dsimp only [C_g]; nlinarith only [hd_nn, h0_nn, hC_nl, hCε]
        have hfin := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ |w t x| + 1)
        dsimp only [H, g]
        linarith only [htri, h1_term, h2_term, hfin]
      have hg_nn : ∀ t > s_init, ∀ x ∈ ball (0 : E) 4, 0 ≤ g t x := fun _ _ _ _ ↦ by
        dsimp only [g]; positivity
      have hg_cont : ContinuousOn (Function.uncurry g) (Ioi s_init ×ˢ ball (0 : E) 4) := by
        have hw_cont : ContinuousOn (Function.uncurry w) (Ioi s_init ×ˢ ball (0 : E) 4) := hsol.1
        exact continuousOn_const.mul
          ((hw_cont.abs.rpow_const fun _ _ ↦ Or.inr hd₁_pos.le).add continuousOn_const)
      have hg_meas : AEStronglyMeasurable (Function.uncurry g)
          ((volume.restrict (Ioi s_init)).prod (volume.restrict (ball (0 : E) 4))) := by
        rw [Measure.prod_restrict]
        exact hg_cont.aestronglyMeasurable (isOpen_Ioi.prod isOpen_ball).measurableSet
      have hg_mixed : ∀ t > s_init, eMixedLpNorm (fun z : E × ℝ ↦ g z.2 z.1)
          (ENNReal.ofReal α') (ENNReal.ofReal β')
          (volume.restrict (ball (0 : E) 4)) (volume.restrict (Ioo t (t + 1))) ≤
          ENNReal.ofReal (μ₂ ^ (1 / β')) := by
        intro t ht
        let μx : Measure E := volume.restrict (ball (0 : E) 4)
        let μt : Measure ℝ := volume.restrict (Ioo t (t + 1))
        have hμx_ne0 : μx ≠ 0 := fun h ↦
          (Metric.measure_ball_pos (volume : Measure E) 0 (by norm_num : (0 : ℝ) < 4)).ne'
            (by simpa [μx] using congrArg (fun m : Measure E ↦ m univ) h)
        have hμt_one : μt univ = 1 := by
          dsimp only [μt]
          rw [Measure.restrict_apply_univ, Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_one]
        have hμt_ne0 : μt ≠ 0 := fun h ↦ by
          have := congrArg (fun m : Measure ℝ ↦ m univ) h
          rw [hμt_one] at this; exact one_ne_zero this
        have hqα_ge1 : 1 ≤ ENNReal.ofReal α' := by
          simpa using ENNReal.ofReal_le_ofReal hα'_ge1
        have hqα_ne0 : ENNReal.ofReal α' ≠ 0 := (ENNReal.ofReal_pos.mpr hα'_pos).ne'
        have hqα_netop : ENNReal.ofReal α' ≠ ⊤ := ENNReal.ofReal_ne_top
        have hslice : ∀ τ ∈ Ioo t (t + 1),
            eLpNorm (fun y ↦ g τ y) (ENNReal.ofReal α') μx ≤ ENNReal.ofReal M_sp := fun τ hτ ↦ by
          have hτ_s : s_init < τ := ht.trans hτ.1
          have hτ_S₅ : max (1 - Real.log T) S₅ ≤ τ := (le_max_right _ _).trans hτ_s.le
          have hτ_T : -Real.log T < τ := hs_init_T.trans hτ_s
          have hw_cont : Continuous (w τ) :=
            (contDiff_three_similarityTransform hp1 x₀ hu hτ_T).continuous
          have hwd_cont : Continuous (fun y ↦ |w τ y| ^ d₁) :=
            hw_cont.abs.rpow_const fun _ ↦ Or.inr hd₁_pos.le
          have h_eq_g : (fun y ↦ g τ y) =
              (fun y ↦ C_g • |w τ y| ^ d₁) + (fun _ ↦ C_g) := by
            ext y; dsimp only [g, Pi.add_apply]; simp only [smul_eq_mul]; ring
          rw [h_eq_g]
          have htri := eLpNorm_add_le
            (f := fun y ↦ C_g • |w τ y| ^ d₁) (g := fun _ ↦ C_g) (μ := μx) hqα_ge1
          have hsmul : eLpNorm (fun y ↦ C_g • |w τ y| ^ d₁) (ENNReal.ofReal α') μx ≤
              ENNReal.ofReal (C_g * M₂₂ ^ (1 / α')) := by
            change eLpNorm (C_g • fun y ↦ |w τ y| ^ d₁) (ENNReal.ofReal α') μx ≤ _
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hC_g_pos.le]
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqα_ne0 hqα_netop
              hwd_cont.aestronglyMeasurable, ENNReal.toReal_ofReal hα'_pos.le]
            have hpt_enorm : ∀ y : E,
                ‖|w τ y| ^ d₁‖ₑ ^ α' = ENNReal.ofReal (|w τ y| ^ lam₁) := fun y ↦ by
              rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
                ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hα'_pos.le,
                ← Real.rpow_mul (abs_nonneg _),
                show d₁ * α' = lam₁ by dsimp only [α']; exact mul_div_cancel₀ lam₁ hd₁_pos.ne']
            simp_rw [hpt_enorm]
            have hlam_cont : Continuous (fun y ↦ |w τ y| ^ lam₁) :=
              hw_cont.abs.rpow_const fun _ ↦ Or.inr hlam₁_pos.le
            have hlam_int : Integrable (fun y ↦ |w τ y| ^ lam₁) μx :=
              hlam_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 4) |>.mono_set
                ball_subset_closedBall
            rw [← ofReal_integral_eq_lintegral_ofReal hlam_int
              (ae_of_all _ fun y ↦ Real.rpow_nonneg (abs_nonneg _) _)]
            have hM22_le : ∫ y in ball (0 : E) 4, |w τ y| ^ lam₁ ≤ M₂₂ := (hlp_bd x₀ hτ_S₅).2
            calc ENNReal.ofReal C_g * (ENNReal.ofReal (∫ y, |w τ y| ^ lam₁ ∂μx)) ^ (1 / α')
                ≤ ENNReal.ofReal C_g * (ENNReal.ofReal M₂₂) ^ (1 / α') := by
                  gcongr
              _ = ENNReal.ofReal (C_g * M₂₂ ^ (1 / α')) := by
                  rw [ENNReal.ofReal_rpow_of_nonneg hM₂₂.le (by positivity),
                    ← ENNReal.ofReal_mul hC_g_pos.le]
          have hconst : eLpNorm (fun _ : E ↦ C_g) (ENNReal.ofReal α') μx =
              ENNReal.ofReal (C_g * V4 ^ (1 / α')) := by
            rw [eLpNorm_const C_g hqα_ne0 hμx_ne0, Real.eNorm_eq_ofReal hC_g_pos.le,
              ENNReal.toReal_ofReal hα'_pos.le]
            have hmeas : μx univ = ENNReal.ofReal V4 := by
              dsimp only [μx, V4]
              rw [Measure.restrict_apply_univ, Measure.real,
                ENNReal.ofReal_toReal
                  (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := 4)).ne]
            rw [hmeas, ENNReal.ofReal_rpow_of_nonneg hV4_nn (by positivity),
              ← ENNReal.ofReal_mul hC_g_pos.le]
          refine htri.trans ?_
          dsimp only [M_sp]
          rw [hconst, ENNReal.ofReal_add (by positivity) (by positivity)]
          exact add_le_add_left hsmul _
        rw [eMixedLpNorm_def]
        have hμ₂_eq : μ₂ ^ (1 / β') = M_sp := by
          dsimp only [μ₂]
          rw [← Real.rpow_mul hM_sp_pos.le, mul_one_div_cancel hβ'_pos.ne', Real.rpow_one]
        rw [hμ₂_eq]
        have hqβ_ne0 : ENNReal.ofReal β' ≠ 0 := (ENNReal.ofReal_pos.mpr hβ'_pos).ne'
        have hswap_aesm : AEStronglyMeasurable (fun z : E × ℝ ↦ g z.2 z.1) (μx.prod μt) := by
          rw [Measure.prod_restrict]
          have hswap_cont : ContinuousOn (fun z : E × ℝ ↦ g z.2 z.1)
              (ball (0 : E) 4 ×ˢ Ioo t (t + 1)) :=
            hg_cont.comp continuous_swap.continuousOn fun z hz ↦ ⟨ht.trans hz.2.1, hz.1⟩
          exact hswap_cont.aestronglyMeasurable (isOpen_ball.prod isOpen_Ioo).measurableSet
        have hmono : eLpNorm (fun τ ↦ eLpNorm (fun y ↦ g τ y) (ENNReal.ofReal α') μx)
              (ENNReal.ofReal β') μt ≤
            eLpNorm (fun _ : ℝ ↦ ENNReal.ofReal M_sp) (ENNReal.ofReal β') μt := by
          refine eLpNorm_mono_eNorm_ae (hswap_aesm.eLpNorm_prod_left (q := ENNReal.ofReal α')) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          simpa only [eNorm_eq_self] using hslice τ hτ
        refine hmono.trans ?_
        rw [eLpNorm_const (ENNReal.ofReal M_sp) hqβ_ne0 hμt_ne0, eNorm_eq_self, hμt_one,
          ENNReal.one_rpow, mul_one]
      have hw_L2 : ∀ t > s_init, eLpNorm (Function.uncurry w) 2
          ((volume.restrict (Ioo t (t + 1))).prod (volume.restrict (ball (0 : E) 4))) ≤
          ENNReal.ofReal (Real.sqrt μ₃) := by
        intro t ht
        let μt : Measure ℝ := volume.restrict (Ioo t (t + 1))
        let μx : Measure E := volume.restrict (ball (0 : E) 4)
        have h_aesm : AEStronglyMeasurable (Function.uncurry w) (μt.prod μx) := by
          have hsub_open : Ioo t (t + 1) ×ˢ ball (0 : E) 4 ⊆ Ioi s_init ×ˢ ball (0 : E) 4 :=
            prod_mono (fun τ hτ ↦ ht.trans hτ.1) Subset.rfl
          rw [Measure.prod_restrict]
          exact (hsol.1.mono hsub_open).aestronglyMeasurable
            (isOpen_Ioo.prod isOpen_ball).measurableSet
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) h_aesm]
        simp only [ENNReal.toReal_ofNat]
        have hprod_le : ∫⁻ z, ‖Function.uncurry w z‖ₑ ^ (2 : ℝ) ∂(μt.prod μx) ≤
            ENNReal.ofReal μ₃ := by
          rw [lintegral_prod _ (h_aesm.aemeasurable.eNorm.pow_const 2)]
          have hinner : ∀ τ ∈ Ioo t (t + 1),
              ∫⁻ y, ‖w τ y‖ₑ ^ (2 : ℝ) ∂μx ≤ ENNReal.ofReal μ₃ := fun τ hτ ↦ by
            have hτ_s : s_init < τ := ht.trans hτ.1
            have hτ_S₄ : max (1 - Real.log T) S₄ ≤ τ := (le_max_left _ _).trans hτ_s.le
            have hτ0 : 0 < τ := hs_init_pos.trans hτ_s
            have hτT : -Real.log T < τ := hs_init_T.trans hτ_s
            have hi_w2 := (integrable_w_sq_gaussianWeight hp1 x₀ hu hτ0 hτT).const_mul (Real.exp 4)
            have hle_pt : ∀ y ∈ ball (0 : E) 4,
                ‖w τ y‖ₑ ^ (2 : ℝ) ≤
                  ENNReal.ofReal (Real.exp 4 * ((w τ y) ^ 2 * gaussianWeight y)) := fun y hy ↦ by
              rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
                (by norm_num), Real.rpow_two, sq_abs]
              refine ENNReal.ofReal_le_ofReal ?_
              have hyn : ‖y‖ ^ 2 ≤ 16 := by
                have := (mem_ball_zero_iff.mp hy).le
                nlinarith only [this, norm_nonneg y]
              have hgw : 1 ≤ Real.exp 4 * gaussianWeight y := by
                rw [gaussianWeight_def, ← Real.exp_add, Real.one_le_exp_iff]
                linarith only [hyn]
              have hm := mul_le_mul_of_nonneg_left hgw (sq_nonneg (w τ y))
              linarith only [hm]
            calc ∫⁻ y, ‖w τ y‖ₑ ^ (2 : ℝ) ∂μx
                ≤ ∫⁻ y, ENNReal.ofReal (Real.exp 4 * ((w τ y) ^ 2 * gaussianWeight y)) ∂μx := by
                  refine lintegral_mono_ae ?_
                  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
                  exact hle_pt y hy
              _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp 4 * ((w τ y) ^ 2 * gaussianWeight y)) :=
                  lintegral_mono' Measure.restrict_le_self le_rfl
              _ = ENNReal.ofReal (∫ y, Real.exp 4 * ((w τ y) ^ 2 * gaussianWeight y)) := by
                  rw [ofReal_integral_eq_lintegral_ofReal hi_w2
                    (ae_of_all _ fun y ↦ mul_nonneg (Real.exp_pos 4).le
                      (mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le))]
              _ = ENNReal.ofReal (Real.exp 4 * ∫ y, (w τ y) ^ 2 * gaussianWeight y) := by
                  rw [integral_const_mul]
              _ ≤ ENNReal.ofReal μ₃ := by
                  obtain ⟨_, hw2_bd, _, _, _, _⟩ := hgb_fn x₀ hτ_S₄
                  simp only [Real.rpow_zero, mul_one] at hw2_bd
                  exact ENNReal.ofReal_le_ofReal
                    (mul_le_mul_of_nonneg_left hw2_bd (Real.exp_pos 4).le)
          calc ∫⁻ τ, ∫⁻ y, ‖w τ y‖ₑ ^ (2 : ℝ) ∂μx ∂μt
              ≤ ∫⁻ _τ, ENNReal.ofReal μ₃ ∂μt := by
                refine lintegral_mono_ae ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
                exact hinner τ hτ
            _ = ENNReal.ofReal μ₃ := by
                rw [lintegral_const]
                have hμt_one : μt univ = 1 := by
                  dsimp only [μt]
                  rw [Measure.restrict_apply_univ, Real.volume_Ioo, add_sub_cancel_left,
                    ENNReal.ofReal_one]
                rw [hμt_one, mul_one]
        calc (∫⁻ z, ‖Function.uncurry w z‖ₑ ^ (2 : ℝ) ∂(μt.prod μx)) ^ (1 / (2 : ℝ))
            ≤ (ENNReal.ofReal μ₃) ^ (1 / (2 : ℝ)) := by gcongr
          _ = ENNReal.ofReal (Real.sqrt μ₃) := by
              rw [ENNReal.ofReal_rpow_of_nonneg hμ₃_nn (by norm_num), Real.sqrt_eq_rpow]
      exact hDG s_init b H g w hsol hb_bd hH_bd hg_nn hg_meas hg_mixed hw_L2 s hs 0
        (Metric.mem_ball_self (by norm_num))
    let S_inf : ℝ := s_init + 1
    have hS_inf_ge1 : 1 ≤ S_inf := by dsimp only [S_inf]; linarith only [hs_init_ge1]
    refine ⟨S_inf, hS_inf_ge1, M₂₅, hM₂₅_pos, fun x₀ {s} hs y ↦ ?_⟩
    have hs_gt : s_init + 1 / 2 < s := by
      have : S_inf ≤ s := (le_max_right _ _).trans hs
      dsimp only [S_inf] at this; linarith only [this]
    have hshift : similarityTransform p a T x₀ u s y =
        similarityTransform p a T (x₀ + Real.exp (-s / 2) • y) u s 0 := by
      simpa only [zero_add] using similarityTransform_add_right p a T x₀ u s 0 y
    rw [hshift]
    exact hbd_zero (x₀ + Real.exp (-s / 2) • y) hs_gt

/-! ### Part 5: Theorem 2 (`\label{t2}`), Type I / Not Type II, and Headline Theorem -/

/-- Theorem 2 (`\label{t2}`, `\eqref{Heatest}`): for every Sobolev-subcritical finite-time blow-up
solution `u` and any `t₁ ∈ [0, T)`, there exist `t₂ ∈ [t₁, T)` with `T - t₂ < 1` and `K > 0`
such that both the pointwise and `L^∞` upper blow-up rate bounds hold on `[t₂, T)`. -/
theorem exists_blowUp_rate_upper_bound {N : ℕ} {p a T : ℝ} (hp : IsSubcritical N p)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ico 0 T) :
    ∃ t₂ ∈ Ico t₁ T, T - t₂ < 1 ∧ ∃ K > (0 : ℝ), ∀ t ∈ Ico t₂ T,
      (∀ x : EuclideanSpace ℝ (Fin N), |u t x| ≤ K * odeRatePsi p a T t) ∧
      eLpNorm (u t) ⊤ volume ≤ ENNReal.ofReal (K * odeRatePsi p a T t) := by
  obtain ⟨S_inf, hS_inf, M₂₅, hM₂₅, hbd⟩ := exists_similarity_linfty_bound hp hu
  let s_cut : ℝ := max (max (1 - Real.log T) S_inf) (-Real.log (T - t₁))
  let t₂ : ℝ := T - Real.exp (-s_cut)
  have hs_cut_ge1 : 1 ≤ s_cut := (hS_inf.trans (le_max_right _ _)).trans (le_max_left _ _)
  have hexp_lt1 : Real.exp (-s_cut) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith only [hs_cut_ge1])
  have hexp_le_sub : Real.exp (-s_cut) ≤ T - t₁ := by
    rw [← Real.exp_log (sub_pos.mpr ht₁.2)]
    have hle : -Real.log (T - t₁) ≤ s_cut := le_max_right _ _
    exact Real.exp_le_exp.mpr (by linarith only [hle])
  have hexp_lt_T : Real.exp (-s_cut) < T := by
    rw [← Real.exp_log hu.blowUpTime_pos]
    have : 1 - Real.log T ≤ s_cut := (le_max_left _ _).trans (le_max_left _ _)
    exact Real.exp_lt_exp.mpr (by linarith only [this])
  have ht₂_pos : 0 < t₂ := by dsimp only [t₂]; linarith only [hexp_lt_T]
  refine ⟨t₂, ⟨by dsimp only [t₂]; linarith only [hexp_le_sub],
      by dsimp only [t₂]; linarith only [Real.exp_pos (-s_cut)]⟩,
    by dsimp only [t₂]; linarith only [hexp_lt1], M₂₅, hM₂₅, fun t ht ↦ ?_⟩
  have hsub_pos : 0 < T - t := sub_pos.mpr ht.2
  have hsub_lt1 : T - t < 1 := by dsimp only [t₂] at ht; linarith only [ht.1, hexp_lt1]
  have hs_ge : max (1 - Real.log T) S_inf ≤ -Real.log (T - t) := by
    have hlog_le : Real.log (T - t) ≤ -s_cut := by
      rw [← Real.log_exp (-s_cut)]
      exact Real.log_le_log hsub_pos (by dsimp only [t₂] at ht; linarith only [ht.1])
    linarith only [hlog_le, le_max_left (max (1 - Real.log T) S_inf) (-Real.log (T - t₁))]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin N), |u t x| ≤ M₂₅ * odeRatePsi p a T t := fun x ↦ by
    rw [eq_odeRatePsi_mul_similarityTransform p a T 0 u ht.2 hsub_lt1 x, abs_mul,
      abs_of_pos (odeRatePsi_pos p a ht.2 hsub_lt1), mul_comm]
    exact mul_le_mul_of_nonneg_right (hbd 0 hs_ge _) (odeRatePsi_pos p a ht.2 hsub_lt1).le
  refine ⟨hpt, ?_⟩
  have hcont : Continuous (u t) := (hu.contDiff_two t ⟨ht₂_pos.trans_le ht.1, ht.2⟩).continuous
  rw [eLpNorm_exponent_top hcont.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hpt x

/-- Every Sobolev-subcritical finite-time blow-up solution exhibits Type I blow-up
(`\eqref{BlowupIII}`). -/
theorem isTypeIBlowUp_of_isSemilinearHeatBlowUpSol {N : ℕ} {p a T : ℝ} (hp : IsSubcritical N p)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u) :
    IsTypeIBlowUp N p a T u := by
  rw [isTypeIBlowUp_iff_exists_eLpNorm_le_odeRatePsi]
  obtain ⟨t₂, ht₂, ht₂_1, K, hK, hbd⟩ :=
    exists_blowUp_rate_upper_bound hp hu ⟨le_rfl, hu.blowUpTime_pos⟩
  exact ⟨t₂, ht₂, ht₂_1, K, hK, fun t ht ↦ (hbd t ht).2⟩

/-- Absence of Type II blow-up (`\eqref{BlowupIII}`): no Sobolev-subcritical finite-time blow-up
solution can exhibit Type II blow-up. -/
theorem not_isTypeIIBlowUp_of_isSemilinearHeatBlowUpSol {N : ℕ} {p a T : ℝ}
    (hp : IsSubcritical N p) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u) :
    ¬ IsTypeIIBlowUp N p a T u :=
  (isTypeIBlowUp_of_isSemilinearHeatBlowUpSol hp hu).not_isTypeIIBlowUp

/-- Combined headline theorem pairing Theorem 1, Theorem 2 (Eq. (1.20)), and the
sharp ODE comparison lower bound (Remark 1.2) for Sobolev-subcritical blow-up solutions. -/
theorem exists_lyapunovFunctional_and_blowUp_rate {N : ℕ} {p a T : ℝ} (hp : IsSubcritical N p)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u) :
    ∃ t₁ ∈ Ico 0 T, ∃ θ > (0 : ℝ),
      (∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, -Real.log (T - t₁) ≤ s →
        let w := similarityTransform p a T x₀ u
        lyapunovFunctional p a θ (s + 1) (w (s + 1)) - lyapunovFunctional p a θ s (w s) ≤
          -(1 / 2) * ∫ τ in Icc s (s + 1),
            ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) ∧
      ∃ t₂ ∈ Ico t₁ T, T - t₂ < 1 ∧ ∃ K > (0 : ℝ), ∀ t ∈ Ico t₂ T,
        ENNReal.ofReal (odeBlowUpSol p a T t) ≤ eLpNorm (u t) ⊤ volume ∧
        eLpNorm (u t) ⊤ volume ≤ ENNReal.ofReal (K * odeRatePsi p a T t) ∧
        (∀ x : EuclideanSpace ℝ (Fin N), |u t x| ≤ K * odeRatePsi p a T t) := by
  have hp1 : 1 < p := (isSubcritical_iff N p).mp hp |>.1
  obtain ⟨t₁, ht₁, θ, hθ, h1⟩ := exists_lyapunovFunctional_t1 hp hu
  obtain ⟨t₂, ht₂, ht₂_1, K, hK, h2⟩ := exists_blowUp_rate_upper_bound hp hu ht₁
  refine ⟨t₁, ht₁, θ, hθ, h1, t₂, ht₂, ht₂_1, K, hK, fun t ht ↦ ?_⟩
  have ht0 : t ∈ Ico 0 T := ⟨ht₁.1.trans (ht₂.1.trans ht.1), ht.2⟩
  exact ⟨odeBlowUpSol_le_eLpNorm_of_isSemilinearHeatBlowUpSol hp1 hu ht0,
    (h2 t ht).2, (h2 t ht).1⟩

end Papers.arxiv_2102_00768

end
