module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Gopalan, Venkatesh Saligrama,
   Braghadeesh Lakshminarayanan, "Bandit Quickest Changepoint Detection", arXiv:2107.10492 (v3),
   https://arxiv.org/abs/2107.10492. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2107_10492.DetectionDelay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Bandit Quickest Changepoint Detection: Queue Stability, Gap Scaling, and Asymptotic Optimality

This module formalizes the polynomial gap-and-exploration scaling of the parameter-learning term,
uniform-in-changepoint pre-change exploration queue stability under $\mathbb{P}^{(\infty)}$,
concrete admissible window scaling $m(\alpha) = \max(1, \lceil (\log(1/\alpha))^2 \rceil)$, and the
asymptotic upper bound $\limsup_{\alpha \to 0^+} \mathbb{E}^{(\nu, \theta^*)}[(\tau - \nu)^+] /
\log(1/\alpha) \le 8 / ((1 - \epsilon) \max_{a \in \mathcal{A}} D(\theta^*(a) \| \theta_0(a)))$
for Gopalan, Saligrama, and Lakshminarayanan, *Bandit Quickest Changepoint Detection*
(`arXiv:2107.10492v3`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_10492.one_sub_exp_neg_ge_half_min`,
  `inv_one_sub_exp_neg_le`, `paramLearningTerm_le_polynomial`: elementary exponential bounds and
  explicit $O(\epsilon^{-4} \Delta_\theta^{-4})$ polynomial upper bound on the parameter-learning
  term.
- `Papers.arxiv_2107_10492.avgExploreKL_noChange_pos_of_fullSupport`: strict positivity of the
  pre-change average exploration divergence $\bar{D}_{\theta_0, \theta}$ under full-support
  exploration and `IsSeparableChangeSet`.
- `Papers.arxiv_2107_10492.integral_exploreQueue_noChangeMeasure_le`,
  `integral_exploreQueue_noChangeMeasure_le_of_fullSupport`: uniform-in-`ν` expectation upper
  bound for pre-change exploration queues $Q_\nu^{(1)}(\theta)$ under $\mathbb{P}^{(\infty)}$.
- `Papers.arxiv_2107_10492.logSqWindow`, `tendsto_logSqWindow_div_log_atTop`,
  `tendsto_log_logSqWindow_div_log_zero`: concrete window growth $m(\alpha) = \max(1,
  \lceil (\log(1/\alpha))^2 \rceil)$ satisfying $m(\alpha) / \log(1/\alpha) \to \infty$ and
  $\log m(\alpha) / \log(1/\alpha) \to 0$ as $\alpha \to 0^+$.
- `Papers.arxiv_2107_10492.epsGreedy_isFalseAlarmAdmissible_eventually`,
  `epsGreedy_delay_div_log_eventually_le`, `epsGreedy_limsup_delay_div_log_le`,
  `epsGreedy_limsup_toReal_lintegral_delay_div_log_le`,
  `epsGreedy_asymptotic_delay`, `epsGreedy_asymptotic_delay_of_fullSupport`:
  asymptotic false-alarm admissibility and detection delay upper bounds as $\alpha \to 0^+$.

## Source correspondence

- `bqcd_arxiv.tex:222-225`: informal asymptotic upper bound Theorem 1 for $\epsilon$-GCD.
- `bqcd_arxiv.tex:251`: concrete window choice $m = \log^2(1 / \alpha) = \omega(\log(1 / \alpha))$.
- `bqcd_arxiv.tex:637`: explicit $O(\epsilon^{-4} \Delta_\theta^{-4})$ scaling of the learning term.
- `bqcd_arxiv.tex:639-645`: uniform-in-$\nu$ pre-change queue stability
  $\mathbb{E}^{(\infty)}[Q_\nu^{(1)}(\theta)] < \infty$ and asymptotic low-false-alarm optimality
  $\alpha \to 0^+$, $m = \omega(\log(1/\alpha))$, $\log m = o(\log(1/\alpha))$.
-/

namespace Papers.arxiv_2107_10492

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal Topology
universe u v

public section

/-! ### Elementary exponential inequalities and explicit O(ε⁻⁴ Δ_θ⁻⁴) polynomial bound -/

section PolynomialScaling

/-- For every `0 ≤ x`, `min x 1 / 2 ≤ 1 - Real.exp (-x)`. -/
theorem one_sub_exp_neg_ge_half_min {x : ℝ} (hx : 0 ≤ x) :
    min x 1 / 2 ≤ 1 - Real.exp (-x) := by
  have h1x : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hinv : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by linarith) h1x
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [min_eq_left hx1]
    have hdiv : x / 2 ≤ 1 - (1 + x)⁻¹ := by
      rw [le_sub_iff_add_le, inv_eq_one_div, add_div_eq_mul_add_div _ _ (by linarith)]
      have hmul : (x / 2) * (1 + x) ≤ x := by nlinarith
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  · rw [min_eq_right hx1.le]
    have he1 : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hneg1 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
    linarith

/-- For every `0 < x`, `(1 - Real.exp (-x))⁻¹ ≤ 2 * (1 / x + 1)`. -/
theorem inv_one_sub_exp_neg_le {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-x))⁻¹ ≤ 2 * (1 / x + 1) := by
  have hm : 0 < min x 1 / 2 := half_pos (lt_min hx zero_lt_one)
  have hinv := inv_anti₀ hm (one_sub_exp_neg_ge_half_min hx.le)
  refine hinv.trans ?_
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [min_eq_left hx1, show (x / 2)⁻¹ = 2 * (1 / x) by field_simp]; linarith
  · rw [min_eq_right hx1.le, show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num]
    have hpos : 0 < 1 / x := by positivity
    linarith

/-- Explicit polynomial upper bound on the per-parameter learning term:
`4 / (1 - Real.exp (-ε ^ 2 * Δ ^ 2 / (8 * γ))) ^ 2 ≤ 16 * (16 * γ / (ε ^ 2 * Δ ^ 2) + 1) ^ 2`
making its $O(\epsilon^{-4} \Delta_\theta^{-4})$ scaling explicit. -/
theorem paramLearningTerm_le_polynomial {ε Δ γ : ℝ} (hε : 0 < ε) (hΔ : 0 < Δ) (hγ : 0 < γ) :
    4 / (1 - Real.exp (-ε ^ 2 * Δ ^ 2 / (8 * γ))) ^ 2 ≤
      16 * (16 * γ / (ε ^ 2 * Δ ^ 2) + 1) ^ 2 := by
  let x : ℝ := ε ^ 2 * Δ ^ 2 / (8 * γ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hneg : -ε ^ 2 * Δ ^ 2 / (8 * γ) = -x := by dsimp [x]; ring
  rw [hneg, div_eq_mul_inv, ← inv_pow]
  have hinv : (1 - Real.exp (-x))⁻¹ ≤ 2 * (8 * γ / (ε ^ 2 * Δ ^ 2) + 1) := by
    refine (inv_one_sub_exp_neg_le hx).trans_eq ?_
    dsimp [x]; field_simp
  have hpos_inv : 0 ≤ (1 - Real.exp (-x))⁻¹ :=
    inv_nonneg.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).le
  have hq : 0 ≤ γ / (ε ^ 2 * Δ ^ 2) := by positivity
  have hle2 : 2 * (8 * γ / (ε ^ 2 * Δ ^ 2) + 1) ≤ 2 * (16 * γ / (ε ^ 2 * Δ ^ 2) + 1) := by
    have h1 : 8 * γ / (ε ^ 2 * Δ ^ 2) = 8 * (γ / (ε ^ 2 * Δ ^ 2)) := by ring
    have h2 : 16 * γ / (ε ^ 2 * Δ ^ 2) = 16 * (γ / (ε ^ 2 * Δ ^ 2)) := by ring
    linarith
  have hinv2 : (1 - Real.exp (-x))⁻¹ ≤ 2 * (16 * γ / (ε ^ 2 * Δ ^ 2) + 1) := hinv.trans hle2
  have hsq := pow_le_pow_left₀ hpos_inv hinv2 2
  calc 4 * ((1 - Real.exp (-x))⁻¹ ^ 2)
      ≤ 4 * (2 * (16 * γ / (ε ^ 2 * Δ ^ 2) + 1)) ^ 2 := by gcongr
    _ = 16 * (16 * γ / (ε ^ 2 * Δ ^ 2) + 1) ^ 2 := by ring

end PolynomialScaling

/-! ### Uniform-in-`ν` pre-change exploration queue stability -/

section QueueStability

private lemma integrable_llr_noChange {Θ : Type v} {A X : Type u} [MeasurableSpace X]
    {Pobs : Θ → A → Measure X} [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    {θ₀ θ : Θ} {Θ₁ : Finset Θ} {r : ℝ}
    (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r) (hθ : θ ∈ Θ₁) (a : A) :
    Integrable (llr (Pobs θ a) (Pobs θ₀ a)) (Pobs θ₀ a) := by
  have h0_mem : θ₀ ∈ insert θ₀ (Θ₁ : Set Θ) := Set.mem_insert θ₀ _
  have hθ_mem : θ ∈ insert θ₀ (Θ₁ : Set Θ) := Set.mem_insert_of_mem _ hθ
  exact hLLR.integrable_llr h0_mem hθ_mem h0_mem a

private lemma integral_llr_noChange {Θ : Type v} {A X : Type u} [MeasurableSpace X]
    {Pobs : Θ → A → Measure X} [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    {θ₀ θ : Θ} {Θ₁ : Finset Θ} {r : ℝ}
    (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r) (hθ : θ ∈ Θ₁) (a : A) :
    ∫ x, llr (Pobs θ a) (Pobs θ₀ a) x ∂Pobs θ₀ a = -marginalKLReal Pobs θ₀ θ a := by
  have h0_mem : θ₀ ∈ insert θ₀ (Θ₁ : Set Θ) := Set.mem_insert θ₀ _
  have hθ_mem : θ ∈ insert θ₀ (Θ₁ : Set Θ) := Set.mem_insert_of_mem _ hθ
  simpa [marginalKLReal_self] using
    hLLR.integral_llr_base_eq_sub_marginalKLReal h0_mem hθ_mem a

private lemma hasSubgaussianMGF_exploreIncrement_noChange {Θ : Type v} {A X : Type u}
    [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] [MeasurableSpace X]
    {Pobs : Θ → A → Measure X} [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (G : EpsGreedyDetector Θ A X) {θ₀ θ : Θ} {Θ₁ : Finset Θ} {Dmax r : ℝ}
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax) (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    (hθ : θ ∈ Θ₁) (hobs : ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x) (l : ℕ) :
    HasSubgaussianMGF
      (fun ω ↦ exploreIncrement G θ l ω + G.ε * avgExploreKL Pobs G.π θ₀ θ)
      (Real.toNNReal (r + Dmax ^ 2)) (noChangeMeasure Pobs θ₀ G.toDetector) := by
  have hD0 : 0 ≤ Dmax := (hasBoundedMarginalKL_iff.mp hKL).1
  obtain ⟨hr, _, hsub_llr⟩ := hasSubgaussianLLR_iff.mp hLLR
  have h0_mem : θ₀ ∈ insert θ₀ (Θ₁ : Set Θ) := Set.mem_insert θ₀ _
  have hθ_mem : θ ∈ insert θ₀ (Θ₁ : Set Θ) := Set.mem_insert_of_mem _ hθ
  let δ : ℝ := G.ε * avgExploreKL Pobs G.π θ₀ θ
  let K : Bool × A → ℝ := fun p ↦ if p.1 then -marginalKLReal Pobs θ₀ θ p.2 else 0
  have hK_mean : ∫ p, K p ∂(G.coinLaw.prod G.π.toMeasure) = -δ := by
    rw [integral_prod K Integrable.of_finite, EpsGreedyDetector.coinLaw_def,
      integral_bernoulliMeasure]
    simp only [PMF.integral_eq_sum, smul_eq_mul, K, ↓reduceIte, Bool.false_eq_true, mul_zero,
      Finset.sum_const_zero, add_zero]
    simp_rw [mul_neg, Finset.sum_neg_distrib, ← avgExploreKL_def]
    dsimp [δ]; ring
  have hK_Icc : ∀ p : Bool × A, K p ∈ Set.Icc (-Dmax) Dmax := by
    rintro ⟨(_ | _), a⟩
    · dsimp [K]; exact ⟨by linarith, hD0⟩
    · dsimp [K]
      have h0 : 0 ≤ marginalKLReal Pobs θ₀ θ a := marginalKLReal_nonneg Pobs θ₀ θ a
      have hd := marginalKLReal_le_of_hasBoundedMarginalKL hKL h0_mem hθ_mem a
      exact ⟨by linarith, by linarith⟩
  have hK_subG := hasSubgaussianMGF_of_mem_Icc (μ := G.coinLaw.prod G.π.toMeasure)
    (a := -Dmax) (b := Dmax) (Measurable.of_discrete (f := K)).aemeasurable (ae_of_all _ hK_Icc)
  have hK_mgf : ∀ t : ℝ, ∫ p, Real.exp (t * (K p + δ)) ∂(G.coinLaw.prod G.π.toMeasure) ≤
      Real.exp (Dmax ^ 2 * t ^ 2 / 2) := fun t ↦ by
    have hm := hK_subG.mgf_le t
    rw [mgf, hK_mean] at hm
    simp only [sub_neg_eq_add] at hm
    refine hm.trans (Real.exp_le_exp.mpr ?_)
    have hnorm : (((‖Dmax - -Dmax‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = Dmax ^ 2 := by
      push_cast; rw [Real.norm_eq_abs, sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
    rw [sub_neg_eq_add] at hnorm; rw [hnorm]
  let g : ℝ → Bool → A → X → ℝ := fun t e a x ↦
    Real.exp (t * ((if e then llr (Pobs θ a) (Pobs θ₀ a) x else 0) + δ))
  have hg_meas : ∀ t e a, Measurable (g t e a) := fun t e a ↦ by
    cases e
    · dsimp [g]; exact measurable_const
    · dsimp [g]; exact Real.measurable_exp.comp
        (measurable_const.mul ((measurable_llr _ _).add measurable_const))
  have htrue_eq : ∀ t a, g t true a = fun x ↦ Real.exp (t * (K (true, a) + δ)) *
      Real.exp (t * (llr (Pobs θ a) (Pobs θ₀ a) x -
        ∫ y, llr (Pobs θ a) (Pobs θ₀ a) y ∂Pobs θ₀ a)) := fun t a ↦ by
    ext x; dsimp [g, K]
    rw [integral_llr_noChange hLLR hθ a, ← Real.exp_add]; congr 1; ring
  have hg_int : ∀ t e a, Integrable (g t e a) (Pobs θ₀ a) := fun t e a ↦ by
    cases e
    · dsimp [g]; exact integrable_const _
    · rw [htrue_eq t a]
      exact ((hsub_llr θ₀ h0_mem θ hθ_mem θ₀ h0_mem a).integrable_exp_mul t).const_mul _
  have hfun : ∀ t : ℝ, (fun ω ↦ Real.exp (t * (exploreIncrement G θ l ω + δ))) =
      fun ω ↦ g t (exploreCoin l ω) (exploreAction l ω) (armObsAt l ω (exploreAction l ω)) :=
    fun t ↦ by
      ext ω; rw [exploreIncrement_def]; cases exploreCoin l ω <;> simp [g, hobs]
  have step_pair_int : ∀ t : ℝ, Integrable (fun ω ↦ g t (exploreCoin l ω) (exploreAction l ω)
      (armObsAt l ω (exploreAction l ω))) (noChangeMeasure Pobs θ₀ G.toDetector) ∧
      ∫ ω, g t (exploreCoin l ω) (exploreAction l ω) (armObsAt l ω (exploreAction l ω))
        ∂(noChangeMeasure Pobs θ₀ G.toDetector) =
      G.ε * (∑ a : A, (G.π a).toReal * ∫ x, g t true a x ∂Pobs θ₀ a) +
        (1 - G.ε) * (∑ a : A, (G.π a).toReal * ∫ x, g t false a x ∂Pobs θ₀ a) := by
    intro t
    let μ := noChangeMeasure Pobs θ₀ G.toDetector
    let νea := G.coinLaw.prod G.π.toMeasure
    let νy := Measure.pi fun a : A ↦ Pobs θ₀ a
    let F : (Bool × A) × (A → X) → ℝ := fun z ↦ g t z.1.1 z.1.2 (z.2 z.1.2)
    have hF_meas : Measurable F := by
      have he : Measurable (fun z : (Bool × A) × (A → X) ↦ z.1.1) :=
        measurable_fst.comp measurable_fst
      have ha : Measurable (fun z : (Bool × A) × (A → X) ↦ z.1.2) :=
        measurable_snd.comp measurable_fst
      have ht : Measurable (fun (z : (Bool × A) × (A → X)) (a : A) ↦ g t true a (z.2 a)) :=
        measurable_pi_iff.mpr fun a ↦
          (hg_meas t true a).comp ((measurable_pi_apply a).comp measurable_snd)
      have hf : Measurable (fun (z : (Bool × A) × (A → X)) (a : A) ↦ g t false a (z.2 a)) :=
        measurable_pi_iff.mpr fun a ↦
          (hg_meas t false a).comp ((measurable_pi_apply a).comp measurable_snd)
      rw [show F = fun z ↦ if z.1.1 then g t true z.1.2 (z.2 z.1.2)
          else g t false z.1.2 (z.2 z.1.2) by ext ⟨⟨e, a⟩, y⟩; cases e <;> rfl]
      exact Measurable.ite (he (measurableSet_singleton true))
        (measurable_eval_action (A := A) (Y := ℝ) ht ha)
        (measurable_eval_action (A := A) (Y := ℝ) hf ha)
    have hmap_pair : μ.map (fun ω ↦ (randAt l ω, armObsAt l ω)) = νea.prod νy := by
      have hind : IndepFun (randAt l) (armObsAt l) μ := by
        rw [funext (randAt_def l), funext (armObsAt_def l)]
        dsimp only [μ]; rw [noChangeMeasure_def]
        exact (iIndepFun_coord_infinitePi Pobs G.toDetector _).indepFun (by simp)
      rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_randAt l).aemeasurable
        (measurable_armObsAt l).aemeasurable).mp hind]
      dsimp only [μ, νea, νy]; rw [noChangeMeasure_def, map_randAt_infinitePi,
        map_armObsAt_infinitePi, EpsGreedyDetector.toDetector_randLaw]
    have hy_eval : ∀ (e : Bool) (a : A),
        Integrable (fun y : A → X ↦ g t e a (y a)) νy ∧
          ∫ y, g t e a (y a) ∂νy = ∫ x, g t e a x ∂Pobs θ₀ a := fun e a ↦ by
      have hm : νy.map (fun y : A → X ↦ y a) = Pobs θ₀ a := by
        simpa [νy] using (MeasureTheory.measurePreserving_eval (fun b : A ↦ Pobs θ₀ b) a).map_eq
      refine ⟨?_, by rw [← hm, integral_map (measurable_pi_apply a).aemeasurable
        (hg_meas t e a).aestronglyMeasurable]⟩
      have hi := hg_int t e a
      rwa [← hm, integrable_map_measure (hg_meas t e a).aestronglyMeasurable
        (measurable_pi_apply a).aemeasurable] at hi
    have hF_int : Integrable F (νea.prod νy) :=
      (integrable_prod_iff hF_meas.aestronglyMeasurable).mpr
        ⟨ae_of_all _ fun p ↦ (hy_eval p.1 p.2).1, Integrable.of_finite⟩
    have hp_meas : Measurable (fun ω : TrajSpace (Bool × A) A X ↦ (randAt l ω, armObsAt l ω)) :=
      (measurable_randAt l).prodMk (measurable_armObsAt l)
    refine ⟨?_, ?_⟩
    · rw [show (fun ω : TrajSpace (Bool × A) A X ↦
          g t (exploreCoin l ω) (exploreAction l ω) (armObsAt l ω (exploreAction l ω))) =
          F ∘ fun ω ↦ (randAt l ω, armObsAt l ω) by
            ext ω; simp [F, exploreCoin_def, exploreAction_def],
        ← integrable_map_measure hF_meas.aestronglyMeasurable hp_meas.aemeasurable, hmap_pair]
      exact hF_int
    · change ∫ ω, g t (exploreCoin l ω) (exploreAction l ω)
          (armObsAt l ω (exploreAction l ω)) ∂μ = _
      simp_rw [show ∀ ω : TrajSpace (Bool × A) A X,
        g t (exploreCoin l ω) (exploreAction l ω) (armObsAt l ω (exploreAction l ω)) =
          F (randAt l ω, armObsAt l ω) from fun _ ↦ by simp [F, exploreCoin_def, exploreAction_def]]
      rw [← integral_map hp_meas.aemeasurable hF_meas.aestronglyMeasurable, hmap_pair,
        integral_prod F hF_int, integral_prod _ Integrable.of_finite,
        EpsGreedyDetector.coinLaw_def, integral_bernoulliMeasure]
      simp only [PMF.integral_eq_sum, smul_eq_mul, Finset.mul_sum, F]
      simp_rw [(hy_eval _ _).2]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [hfun t]; exact (step_pair_int t).1
  · rw [mgf, hfun t, (step_pair_int t).2]
    have htrue_le : ∀ a : A, ∫ x, g t true a x ∂Pobs θ₀ a ≤
        Real.exp (t * (K (true, a) + δ)) * Real.exp (r * t ^ 2 / 2) := fun a ↦ by
      rw [htrue_eq t a, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (by simpa [mgf, Real.coe_toNNReal r hr.le] using
        (hsub_llr θ₀ h0_mem θ hθ_mem θ₀ h0_mem a).mgf_le t) (Real.exp_pos _).le
    have hfalse_le : ∀ a : A, ∫ x, g t false a x ∂Pobs θ₀ a ≤
        Real.exp (t * (K (false, a) + δ)) * Real.exp (r * t ^ 2 / 2) := fun a ↦ by
      rw [show ∫ x, g t false a x ∂Pobs θ₀ a = Real.exp (t * (K (false, a) + δ)) by
        dsimp [g, K]; simp]
      exact le_mul_of_one_le_right (Real.exp_pos _).le
        (Real.one_le_exp (div_nonneg (mul_nonneg hr.le (sq_nonneg t)) (by norm_num)))
    have hsum_le :
        G.ε * (∑ a : A, (G.π a).toReal * ∫ x, g t true a x ∂Pobs θ₀ a) +
          (1 - G.ε) * (∑ a : A, (G.π a).toReal * ∫ x, g t false a x ∂Pobs θ₀ a) ≤
        (∫ p, Real.exp (t * (K p + δ)) ∂(G.coinLaw.prod G.π.toMeasure)) *
          Real.exp (r * t ^ 2 / 2) := by
      rw [integral_prod _ Integrable.of_finite, EpsGreedyDetector.coinLaw_def,
        integral_bernoulliMeasure]
      simp only [PMF.integral_eq_sum, smul_eq_mul, Finset.mul_sum, add_mul, Finset.sum_mul]
      refine add_le_add (Finset.sum_le_sum fun a _ ↦ ?_) (Finset.sum_le_sum fun a _ ↦ ?_)
      · rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (htrue_le a) ENNReal.toReal_nonneg) G.hε0
      · rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hfalse_le a) ENNReal.toReal_nonneg) (sub_nonneg.mpr G.hε1)
    refine (hsum_le.trans (mul_le_mul_of_nonneg_right (hK_mgf t) (Real.exp_pos _).le)).trans ?_
    rw [← Real.exp_add, Real.coe_toNNReal (r + Dmax ^ 2) (by positivity)]
    exact Real.exp_le_exp.mpr (by linarith)

/-- Under full-support exploration (`∀ a : A, π a ≠ 0`) and `IsSeparableChangeSet`, the pre-change
average exploration divergence `avgExploreKL Pobs π θ₀ θ` is strictly positive for every `θ ∈ Θ₁`.
-/
theorem avgExploreKL_noChange_pos_of_fullSupport {Θ : Type v} {A X : Type u} [MeasurableSpace X]
    [Fintype A] {Pobs : Θ → A → Measure X} [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    {θ₀ θ : Θ} {Θ₁ : Finset Θ} {Dmax : ℝ} (hSep : IsSeparableChangeSet Pobs θ₀ Θ₁)
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax) {π : PMF A} (hπ : ∀ a : A, π a ≠ 0)
    (hθ : θ ∈ Θ₁) :
    0 < avgExploreKL Pobs π θ₀ θ := by
  obtain ⟨a, ha⟩ := (isSeparableChangeSet_iff.mp hSep).1 θ hθ
  have hθ₀ : θ₀ ∈ insert θ₀ (Θ₁ : Set Θ) := Set.mem_insert θ₀ _
  have hθ_mem : θ ∈ insert θ₀ (Θ₁ : Set Θ) := Set.mem_insert_of_mem _ hθ
  have hne : Pobs θ a ≠ Pobs θ₀ a := fun heq ↦ by
    rw [marginalKL_def, heq, klDiv_self] at ha; exact lt_irrefl 0 ha
  have hpos_rev : 0 < marginalKL Pobs θ₀ θ a := by
    rw [marginalKL_def, pos_iff_ne_zero]
    intro hzero
    exact hne (klDiv_eq_zero_iff.mp hzero).symm
  have hfin_rev := marginalKL_ne_top_of_hasBoundedMarginalKL hKL hθ₀ hθ_mem a
  have hkl_pos : 0 < marginalKLReal Pobs θ₀ θ a := by
    rw [marginalKLReal_def, ← marginalKL_def]; exact ENNReal.toReal_pos hpos_rev.ne' hfin_rev
  rw [avgExploreKL_def]
  exact lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos (hπ a) (π.apply_ne_top a)) hkl_pos)
    (Finset.single_le_sum (fun b _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (marginalKLReal_nonneg Pobs θ₀ θ b)) (Finset.mem_univ a))

/-- Uniform-in-`ν` expectation upper bound for pre-change exploration queues under
`noChangeMeasure`: whenever `0 < G.ε` and `0 < avgExploreKL Pobs G.π θ₀ θ`, for every `n : ℕ`,
$\mathbb{E}^{(\infty)}[Q_{n+1}^{(1)}(\theta)] \le
\frac{r + D_{\max}^2}{\epsilon \bar{D}_{\theta_0, \theta}} \cdot
\frac{1}{1 - \exp(- \epsilon^2 \bar{D}_{\theta_0, \theta}^2 / (2(r + D_{\max}^2)))}$. -/
theorem integral_exploreQueue_noChangeMeasure_le {Θ : Type v} {A X : Type u} [MeasurableSpace A]
    [Fintype A] [MeasurableSingletonClass A] [MeasurableSpace X] {Pobs : Θ → A → Measure X}
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (G : EpsGreedyDetector Θ A X) {θ₀ θ : Θ}
    {Dmax r : ℝ} (hKL : HasBoundedMarginalKL Pobs θ₀ G.Θ₁ Dmax)
    (hLLR : HasSubgaussianLLR Pobs θ₀ G.Θ₁ r) (hθ : θ ∈ G.Θ₁)
    (hobs : ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x)
    (hε0 : 0 < G.ε) (havg_pos : 0 < avgExploreKL Pobs G.π θ₀ θ) (n : ℕ) :
    ∫ ω, exploreQueue G θ n ω ∂(noChangeMeasure Pobs θ₀ G.toDetector) ≤
      ((r + Dmax ^ 2) / (G.ε * avgExploreKL Pobs G.π θ₀ θ)) /
        (1 - Real.exp (-(G.ε * avgExploreKL Pobs G.π θ₀ θ) ^ 2 / (2 * (r + Dmax ^ 2)))) := by
  let μ0 := noChangeMeasure Pobs θ₀ G.toDetector
  let γ₀ : ℝ := r + Dmax ^ 2
  let δ : ℝ := G.ε * avgExploreKL Pobs G.π θ₀ θ
  have hr : 0 < r := (hasSubgaussianLLR_iff.mp hLLR).1
  have hγ₀ : 0 < γ₀ := by dsimp [γ₀]; positivity
  have hδ : 0 < δ := mul_pos hε0 havg_pos
  have hint_q : Integrable (exploreQueue G θ n) μ0 :=
    integrable_exploreQueue_noChangeMeasure G hLLR hθ hobs n
  have hlayer : ∫ ω, exploreQueue G θ n ω ∂μ0 =
      ∫ u in Set.Ioi (0 : ℝ), μ0.real {ω | u ≤ exploreQueue G θ n ω} :=
    hint_q.integral_eq_integral_meas_le (ae_of_all _ (exploreQueue_nonneg G θ n))
  let W : ℕ → TrajSpace (Bool × A) A X → ℝ := fun l ω ↦ exploreIncrement G θ l ω + δ
  have hW_indep : iIndepFun W μ0 := by
    dsimp only [μ0]; rw [noChangeMeasure_def]
    exact (iIndepFun_exploreIncrement Pobs G hθ _).comp (fun _ x ↦ x + δ)
      (fun _ ↦ measurable_id.add measurable_const)
  have hW_subG : ∀ l, HasSubgaussianMGF (W l) (Real.toNNReal γ₀) μ0 := fun l ↦
    hasSubgaussianMGF_exploreIncrement_noChange G hKL hLLR hθ hobs l
  let g_m : ℕ → ℝ → ℝ := fun m u ↦
    Real.exp (-u * δ / γ₀) * Real.exp (-((m : ℝ) * δ ^ 2) / (2 * γ₀))
  have htail_le : ∀ {u : ℝ}, 0 < u →
      μ0.real {ω | u ≤ exploreQueue G θ n ω} ≤ ∑ m ∈ Finset.Icc 1 n, g_m m u := by
    intro u hu
    have hsub : {ω | u ≤ exploreQueue G θ n ω} ⊆ ⋃ m ∈ Finset.Icc 1 n,
        {ω | u + (m : ℝ) * δ ≤ ∑ l ∈ Finset.Ico (n - m) n, W l ω} := by
      intro ω hω; rw [Set.mem_ofPred_eq, exploreQueue_eq_sup'_sum_Ico] at hω
      obtain ⟨k, hk_mem, hk_ge⟩ := (Finset.le_sup'_iff Finset.nonempty_range_add_one).mp hω
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
      rcases eq_or_ne k n with rfl | hne
      · rw [Finset.Ico_self, Finset.sum_empty] at hk_ge
        exact absurd (hu.trans_le hk_ge) (lt_irrefl _)
      · have hkn : 1 ≤ n - k := Nat.sub_pos_of_lt (lt_of_le_of_ne hk_le hne)
        refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hkn, Nat.sub_le n k⟩) ?_
        rw [Set.mem_ofPred_eq, Nat.sub_sub_self hk_le]
        have hsum_eq : ∑ l ∈ Finset.Ico k n, W l ω =
            (∑ l ∈ Finset.Ico k n, exploreIncrement G θ l ω) + ((n - k : ℕ) : ℝ) * δ := by
          simp only [W, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        rw [hsum_eq]; linarith
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_))
    obtain ⟨_, hmn⟩ := Finset.mem_Icc.mp hm
    have hsum_eq : ∀ ω, (∑ l ∈ Finset.Ico (n - m) n, W l ω) =
        ∑ j ∈ Finset.range m, W (n - m + j) ω := fun ω ↦ by
      symm; refine Finset.sum_bij (fun j _ ↦ n - m + j) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
      · intro j₁ _ j₂ _ h; omega
      · intro l hl
        have := Finset.mem_Ico.mp hl
        exact ⟨l - (n - m), Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
    have hshift_ind : iIndepFun (fun j ↦ W (n - m + j)) μ0 :=
      hW_indep.precomp fun j₁ j₂ h ↦ by omega
    have hu_nn : 0 ≤ u + (m : ℝ) * δ := by positivity
    simp_rw [hsum_eq]
    refine (HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hshift_ind
      (fun j _ ↦ hW_subG (n - m + j)) hu_nn).trans ?_
    rw [Real.coe_toNNReal γ₀ hγ₀.le]
    dsimp only [g_m]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h_ineq : 2 * u * ((m : ℝ) * δ) + (m : ℝ) ^ 2 * δ ^ 2 ≤ (u + (m : ℝ) * δ) ^ 2 := by
      nlinarith [sq_nonneg u]
    have hdiv := div_le_div_of_nonneg_right h_ineq (by positivity : 0 ≤ 2 * (m : ℝ) * γ₀)
    have hid : -u * δ / γ₀ + -((m : ℝ) * δ ^ 2) / (2 * γ₀) =
        -(2 * u * ((m : ℝ) * δ) + (m : ℝ) ^ 2 * δ ^ 2) / (2 * (m : ℝ) * γ₀) := by
      field_simp; ring
    rw [hid, neg_div, neg_div, neg_le_neg_iff]
    exact hdiv
  have htail_anti : Antitone (fun u : ℝ ↦ μ0.real {ω | u ≤ exploreQueue G θ n ω}) :=
    fun u v huv ↦ measureReal_mono (fun _ hω ↦ huv.trans hω) (measure_ne_top _ _)
  have hgm_int : ∀ m : ℕ, IntegrableOn (fun u : ℝ ↦ g_m m u) (Set.Ioi 0) volume := fun m ↦ by
    have heq : (fun u : ℝ ↦ g_m m u) =
        fun u ↦ Real.exp (-((m : ℝ) * δ ^ 2) / (2 * γ₀)) * Real.exp ((-δ / γ₀) * u) := by
      ext u; dsimp [g_m]; rw [mul_comm]; congr 2; ring
    rw [heq]
    exact (integrableOn_exp_mul_Ioi (a := -δ / γ₀) (div_neg_of_neg_of_pos (by linarith) hγ₀)
      0).const_mul _
  have hsum_int : IntegrableOn (fun u : ℝ ↦ ∑ m ∈ Finset.Icc 1 n, g_m m u) (Set.Ioi 0) volume :=
    MeasureTheory.integrable_finsetSum (Finset.Icc 1 n) fun m _ ↦ hgm_int m
  have htail_int : IntegrableOn (fun u : ℝ ↦ μ0.real {ω | u ≤ exploreQueue G θ n ω})
      (Set.Ioi 0) volume :=
    hsum_int.mono' htail_anti.measurable.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact htail_le hu))
  have hmono_int : (∫ u in Set.Ioi (0 : ℝ), μ0.real {ω | u ≤ exploreQueue G θ n ω}) ≤
      ∫ u in Set.Ioi (0 : ℝ), ∑ m ∈ Finset.Icc 1 n, g_m m u :=
    setIntegral_mono_on htail_int hsum_int measurableSet_Ioi fun u hu ↦ htail_le hu
  have hsum_eq : (∫ u in Set.Ioi (0 : ℝ), ∑ m ∈ Finset.Icc 1 n, g_m m u) =
      ∑ m ∈ Finset.Icc 1 n, (γ₀ / δ) * Real.exp (-((m : ℝ) * δ ^ 2) / (2 * γ₀)) := by
    rw [MeasureTheory.integral_finsetSum (Finset.Icc 1 n) fun m _ ↦ hgm_int m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have heq : (fun u : ℝ ↦ g_m m u) =
        fun u ↦ Real.exp (-((m : ℝ) * δ ^ 2) / (2 * γ₀)) * Real.exp ((-δ / γ₀) * u) := by
      ext u; dsimp [g_m]; rw [mul_comm]; congr 2; ring
    rw [heq, integral_const_mul,
      integral_exp_mul_Ioi (a := -δ / γ₀) (div_neg_of_neg_of_pos (by linarith) hγ₀) 0,
      mul_zero, Real.exp_zero]
    field_simp
  have hgeom : (∑ m ∈ Finset.Icc 1 n, Real.exp (-((m : ℝ) * δ ^ 2) / (2 * γ₀))) ≤
      1 / (1 - Real.exp (-δ ^ 2 / (2 * γ₀))) := by
    let c : ℝ := δ ^ 2 / (2 * γ₀)
    have hc : 0 < c := by dsimp [c]; positivity
    have hlt1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hbij : (∑ m ∈ Finset.Icc 1 n, Real.exp (-((m : ℝ) * δ ^ 2) / (2 * γ₀))) ≤
        ∑ j ∈ Finset.range n, (Real.exp (-c)) ^ j := by
      have hle : (∑ m ∈ Finset.Icc 1 n, Real.exp (-((m : ℝ) * δ ^ 2) / (2 * γ₀))) ≤
          ∑ m ∈ Finset.Icc 1 n, (Real.exp (-c)) ^ (m - 1) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have h1 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
        have h2 : -((m : ℝ) * δ ^ 2) / (2 * γ₀) = -(m : ℝ) * c := by dsimp [c]; ring
        rw [h2]; nlinarith
      refine hle.trans_eq ?_
      refine Finset.sum_bij (fun m _ ↦ m - 1)
        (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun m₁ hm₁ m₂ hm₂ h ↦ by
          have := Finset.mem_Icc.mp hm₁; have := Finset.mem_Icc.mp hm₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr
          ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
    refine hbij.trans ?_
    rw [show 1 / (1 - Real.exp (-δ ^ 2 / (2 * γ₀))) = (1 - Real.exp (-c))⁻¹ by
        dsimp [c]; rw [one_div, neg_div],
      ← tsum_geometric_of_lt_one (Real.exp_pos _).le hlt1]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le hlt1).sum_le_tsum _
      fun _ _ ↦ pow_nonneg (Real.exp_pos _).le _
  rw [hlayer]
  refine hmono_int.trans (le_trans (le_of_eq hsum_eq) ?_)
  rw [← Finset.mul_sum, div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left (hgeom.trans_eq ?_) (by positivity)
  ring

/-- Full-support uniform-in-`ν` expectation upper bound for pre-change exploration queues under
`noChangeMeasure`. -/
theorem integral_exploreQueue_noChangeMeasure_le_of_fullSupport {Θ : Type v} {A X : Type u}
    [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] [MeasurableSpace X]
    {Pobs : Θ → A → Measure X} [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (G : EpsGreedyDetector Θ A X) {θ₀ θ : Θ} {Dmax r : ℝ}
    (hSep : IsSeparableChangeSet Pobs θ₀ G.Θ₁) (hKL : HasBoundedMarginalKL Pobs θ₀ G.Θ₁ Dmax)
    (hLLR : HasSubgaussianLLR Pobs θ₀ G.Θ₁ r) (hπ : ∀ a : A, G.π a ≠ 0) (hθ : θ ∈ G.Θ₁)
    (hobs : ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x) (hε0 : 0 < G.ε) (n : ℕ) :
    ∫ ω, exploreQueue G θ n ω ∂(noChangeMeasure Pobs θ₀ G.toDetector) ≤
      ((r + Dmax ^ 2) / (G.ε * avgExploreKL Pobs G.π θ₀ θ)) /
        (1 - Real.exp (-(G.ε * avgExploreKL Pobs G.π θ₀ θ) ^ 2 / (2 * (r + Dmax ^ 2)))) :=
  integral_exploreQueue_noChangeMeasure_le G hKL hLLR hθ hobs hε0
    (avgExploreKL_noChange_pos_of_fullSupport hSep hKL hπ hθ) n

end QueueStability

/-! ### Concrete admissible window scaling $m(\alpha) = \max(1, \lceil(\log(1/\alpha))^2\rceil)$ -/

section ConcreteWindow

/-- Concrete false-alarm window $m(\alpha) = \max(1, \lceil (\log(1/\alpha))^2 \rceil)$. -/
noncomputable def logSqWindow (α : ℝ) : ℕ :=
  max 1 ⌈(Real.log (1 / α)) ^ 2⌉₊

theorem logSqWindow_def (α : ℝ) :
    logSqWindow α = max 1 ⌈(Real.log (1 / α)) ^ 2⌉₊ := by
  rw [logSqWindow]

theorem one_le_logSqWindow (α : ℝ) : 1 ≤ logSqWindow α :=
  le_max_left _ _

/-- The concrete window `logSqWindow` satisfies `m(α) / log(1 / α) → ∞` as `α → 0⁺`. -/
theorem tendsto_logSqWindow_div_log_atTop :
    Tendsto (fun α : ℝ ↦ (logSqWindow α : ℝ) / Real.log (1 / α)) (𝓝[>] 0) atTop := by
  have hlog_top : Tendsto (fun α : ℝ ↦ Real.log (1 / α)) (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, one_div] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  refine Filter.tendsto_atTop_mono' _ ?_ hlog_top
  filter_upwards [hlog_top.eventually_gt_atTop 0] with α hlog_pos
  have hm_ge : (Real.log (1 / α)) ^ 2 ≤ (logSqWindow α : ℝ) := by
    rw [logSqWindow]
    have h1 : ⌈(Real.log (1 / α)) ^ 2⌉₊ ≤ max 1 ⌈(Real.log (1 / α)) ^ 2⌉₊ := le_max_right _ _
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  calc Real.log (1 / α)
      = (Real.log (1 / α)) ^ 2 / Real.log (1 / α) := by field_simp
    _ ≤ (logSqWindow α : ℝ) / Real.log (1 / α) :=
        div_le_div_of_nonneg_right hm_ge hlog_pos.le

/-- The concrete window `logSqWindow` satisfies `log(m(α)) / log(1 / α) → 0` as `α → 0⁺`. -/
theorem tendsto_log_logSqWindow_div_log_zero :
    Tendsto (fun α : ℝ ↦ Real.log (logSqWindow α : ℝ) / Real.log (1 / α)) (𝓝[>] 0) (𝓝 0) := by
  have hlog_top : Tendsto (fun α : ℝ ↦ Real.log (1 / α)) (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, one_div] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have h_log_div : Tendsto (fun L : ℝ ↦ Real.log (2 * L ^ 2) / L) atTop (𝓝 0) := by
    have h2 : Tendsto (fun L : ℝ ↦ (Real.log 2 / L + 2 * (Real.log L / L)))
        atTop (𝓝 (0 + 2 * 0)) := by
      have h0 := (tendsto_const_nhds (x := Real.log 2)).div_atTop tendsto_id
      have h1 : Tendsto (fun L : ℝ ↦ Real.log L ^ 1 / (1 * L + 0)) atTop (𝓝 0) :=
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h1' : Tendsto (fun L : ℝ ↦ Real.log L / L) atTop (𝓝 0) := by
        simpa using h1
      exact h0.add (h1'.const_mul 2)
    simp only [mul_zero, add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    have hL0 : 0 < L := by linarith
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hL0.ne'), Real.log_pow]; ring
  have h_comp := h_log_div.comp hlog_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_comp ?_ ?_
  · filter_upwards [hlog_top.eventually_ge_atTop 1] with α hlog1
    have hm1 : (1 : ℝ) ≤ (logSqWindow α : ℝ) := by exact_mod_cast one_le_logSqWindow α
    exact div_nonneg (Real.log_nonneg hm1) (by linarith)
  · filter_upwards [hlog_top.eventually_ge_atTop 1] with α hlog1
    have hL2 : 1 ≤ (Real.log (1 / α)) ^ 2 := by nlinarith
    have hm_le : (logSqWindow α : ℝ) ≤ 2 * (Real.log (1 / α)) ^ 2 := by
      rw [logSqWindow, Nat.cast_max, Nat.cast_one]
      refine max_le (by linarith) ?_
      have hceil := (Nat.ceil_lt_add_one (sq_nonneg (Real.log (1 / α)))).le
      linarith
    have hm_pos : (0 : ℝ) < (logSqWindow α : ℝ) := by exact_mod_cast one_le_logSqWindow α
    exact div_le_div_of_nonneg_right (Real.log_le_log hm_pos hm_le) (by linarith)

end ConcreteWindow

/-! ### Asymptotic detection delay upper bounds as α → 0⁺ -/

section AsymptoticOptimality

/-- Eventual false-alarm admissibility of `mkEpsGreedyLLR` with threshold
`β(α) = max 1 ((m(α) * |Θ₁|) / α)` as `α → 0⁺`. -/
theorem epsGreedy_isFalseAlarmAdmissible_eventually {Θ : Type v} {A X : Type u} [MeasurableSpace A]
    [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace X]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (θ₀ : Θ) (Θ₁ : Finset Θ) (hΘ₁ : Θ₁.Nonempty) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (π : PMF A) {r : ℝ} (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r) (m : ℝ → ℕ) :
    ∀ᶠ α : ℝ in 𝓝[>] 0,
      IsFalseAlarmAdmissible Pobs θ₀
        (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0 hε1
          (max 1 (((m α : ℝ) * (Θ₁.card : ℝ)) / α)) (le_max_left _ _) π).toDetector
        (m α) α := by
  filter_upwards [self_mem_nhdsWithin] with α hα
  let G := mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0 hε1
    (max 1 (((m α : ℝ) * (Θ₁.card : ℝ)) / α)) (le_max_left _ _) π
  have hLLRG : HasSubgaussianLLR Pobs θ₀ G.Θ₁ r := by rw [mkEpsGreedyLLR_Θ₁]; exact hLLR
  refine G.isFalseAlarmAdmissible hLLRG
    (fun θ _ x a ↦ mkEpsGreedyLLR_obsFun Pobs θ₀ Θ₁ hΘ₁ ε hε0 hε1 _ _ π θ x a) hα ?_
  rw [mkEpsGreedyLLR_Θ₁, mkEpsGreedyLLR_β]
  exact le_max_right _ _

/-- Eventual asymptotic detection delay upper bound in `𝓝[>] 0`: for every `η > 0`, eventually
as `α → 0⁺` with `log m(α) / log(1 / α) → 0`, the normalized expected excess delay
$\mathbb{E}^{(\nu, \theta^*)}[(\tau - \nu)^+] / \log(1 / \alpha)$ is at most
$8 / ((1 - \epsilon) \max_{a \in \mathcal{A}} D(\theta^*(a) \| \theta_0(a))) + \eta$. -/
theorem epsGreedy_delay_div_log_eventually_le {Θ : Type v} {A X : Type u} [MeasurableSpace A]
    [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace X]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    {θ₀ θStar : Θ} {Θ₁ : Finset Θ} (hΘ₁ : Θ₁.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (π : PMF A) {Dmax r : ℝ} (hSep : IsSeparableChangeSet Pobs θ₀ Θ₁)
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax) (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    (hStar : θStar ∈ Θ₁)
    (hπStar :
      π ((mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le 1 le_rfl π).optAction θStar) ≠ 0)
    (hExp : ∀ θ ∈ Θ₁,
      (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le 1 le_rfl π).optAction θ ≠
        (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le 1 le_rfl π).optAction θStar →
      0 < avgExploreKL Pobs π θStar θ)
    {ν : ℕ} (hν : 1 ≤ ν)
    {m : ℝ → ℕ} (hm1 : ∀ᶠ α : ℝ in 𝓝[>] 0, 1 ≤ m α)
    (hmlog : Tendsto (fun α : ℝ ↦ Real.log (m α : ℝ) / Real.log (1 / α)) (𝓝[>] 0) (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ α : ℝ in 𝓝[>] 0,
      let β := max 1 (((m α : ℝ) * (Θ₁.card : ℝ)) / α)
      let D := (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β (le_max_left _ _) π).toDetector
      (∫ ω, ((excessDelay D ν ω).untopA : ℝ) ∂(changeMeasure Pobs θ₀ D ν θStar)) /
          Real.log (1 / α) ≤
        8 / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) + η := by
  classical
  let μStar := maxMarginalKLReal Pobs θStar θ₀
  have hfin_max := hLLR.maxMarginalKL_ne_top (Set.mem_insert_of_mem _ hStar) (Set.mem_insert θ₀ _)
  have hμ_pos : 0 < μStar := maxMarginalKLReal_pos_of_isSeparableChangeSet hSep hfin_max hStar
  let G₁ := mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le 1 le_rfl π
  let Q₀ : Θ → ℝ := fun θ ↦
    ∫ ω, exploreQueue G₁ θ (ν - 1) ω ∂noChangeMeasure Pobs θ₀ G₁.toDetector
  let optA : Θ → A := fun θ ↦ (exists_eq_maxMarginalKL Pobs θ θ₀).choose
  let C : ℝ := 2 + 1 / (1 - Real.exp (-(1 - ε) ^ 2 / 4)) +
    1 / (1 - Real.exp (-(1 - ε) * μStar ^ 2 / (32 * r))) +
    ∑ θ ∈ Θ₁ with optA θ ≠ optA θStar,
      (4 * Q₀ θ / (ε * paramGap Pobs π θ₀ θStar θ) + 1 +
        4 / (1 - Real.exp (-ε ^ 2 * (paramGap Pobs π θ₀ θStar θ) ^ 2 /
          (8 * (r + 2 * Dmax ^ 2)))) ^ 2)
  have hlog_top : Tendsto (fun α : ℝ ↦ Real.log (1 / α)) (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, one_div] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hC_zero : Tendsto (fun α : ℝ ↦ C / Real.log (1 / α)) (𝓝[>] 0) (𝓝 0) :=
    hlog_top.const_div_atTop C
  have hcard_zero : Tendsto (fun α : ℝ ↦ Real.log (Θ₁.card : ℝ) / Real.log (1 / α))
      (𝓝[>] 0) (𝓝 0) :=
    hlog_top.const_div_atTop (Real.log (Θ₁.card : ℝ))
  let Kcoeff : ℝ := 8 / ((1 - ε) * μStar)
  have h_err_tend : Tendsto (fun α : ℝ ↦
      Kcoeff * (Real.log (m α : ℝ) / Real.log (1 / α) +
        Real.log (Θ₁.card : ℝ) / Real.log (1 / α)) + C / Real.log (1 / α))
      (𝓝[>] 0) (𝓝 (Kcoeff * (0 + 0) + 0)) :=
    ((hmlog.add hcard_zero).const_mul Kcoeff).add hC_zero
  simp only [add_zero, mul_zero] at h_err_tend
  have h_err_lt : ∀ᶠ α : ℝ in 𝓝[>] 0,
      Kcoeff * (Real.log (m α : ℝ) / Real.log (1 / α) +
        Real.log (Θ₁.card : ℝ) / Real.log (1 / α)) + C / Real.log (1 / α) < η :=
    h_err_tend.eventually (gt_mem_nhds hη)
  filter_upwards [hm1, hlog_top.eventually_ge_atTop 1, h_err_lt, self_mem_nhdsWithin]
    with α hmα hlog1 herr hα
  have hm_pos : (0 : ℝ) < (m α : ℝ) := by exact_mod_cast hmα
  have hcard_pos : (0 : ℝ) < (Θ₁.card : ℝ) := by exact_mod_cast hΘ₁.card_pos
  have hlog_pos : 0 < Real.log (1 / α) := by linarith
  let β := max 1 (((m α : ℝ) * (Θ₁.card : ℝ)) / α)
  let G := mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β (le_max_left _ _) π
  have hGopt : ∀ θ, G.optAction θ = optA θ := fun θ ↦
    mkEpsGreedyLLR_optAction Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β (le_max_left _ _) π θ
  have hπStar' : π (G.optAction θStar) ≠ 0 := by
    rw [hGopt]; simpa only [mkEpsGreedyLLR_optAction] using hπStar
  have hExp' : ∀ θ ∈ Θ₁, G.optAction θ ≠ G.optAction θStar →
      0 < avgExploreKL Pobs π θStar θ := fun θ hθ hne ↦ by
    refine hExp θ hθ ?_
    rw [mkEpsGreedyLLR_optAction, mkEpsGreedyLLR_optAction]
    rwa [hGopt, hGopt] at hne
  have hbound := (epsGreedy_false_alarm_and_detection_delay Pobs hΘ₁ hε0 hε1
    (le_max_left 1 (((m α : ℝ) * (Θ₁.card : ℝ)) / α)) π hSep hKL hLLR hStar hπStar' hExp').2 hν
  have hnc_eq : noChangeMeasure Pobs θ₀ G.toDetector = noChangeMeasure Pobs θ₀ G₁.toDetector := by
    have coord_inl : ∀ (D : BanditChangeDetector (Bool × A) A X) (k : ℕ),
        coordMeasureFamily Pobs D (fun _ ↦ θ₀) (Sum.inl k) = D.randLaw := fun D k ↦ by
      rw [← Measure.infinitePi_map_eval (coordMeasureFamily Pobs D fun _ ↦ θ₀) (Sum.inl k),
        ← funext (randAt_def k)]
      exact map_randAt_infinitePi Pobs D _ k
    have coord_inr : ∀ (D : BanditChangeDetector (Bool × A) A X) (k : ℕ),
        coordMeasureFamily Pobs D (fun _ ↦ θ₀) (Sum.inr k) =
          Measure.pi fun a : A ↦ Pobs θ₀ a := fun D k ↦ by
      rw [← Measure.infinitePi_map_eval (coordMeasureFamily Pobs D fun _ ↦ θ₀) (Sum.inr k),
        ← funext (armObsAt_def k)]
      exact map_armObsAt_infinitePi Pobs D _ k
    rw [noChangeMeasure_def, noChangeMeasure_def]
    congr 1; funext p; rcases p with k | k
    · refine (coord_inl G.toDetector k).trans (Eq.trans ?_ (coord_inl G₁.toDetector k).symm)
      rw [EpsGreedyDetector.toDetector_randLaw, EpsGreedyDetector.toDetector_randLaw,
        mkEpsGreedyLLR_π, mkEpsGreedyLLR_π]
      congr 1
      rw [EpsGreedyDetector.coinLaw_def, EpsGreedyDetector.coinLaw_def]
      exact congrArg (bernoulliMeasure true false)
        (Subtype.ext (by dsimp only; rw [mkEpsGreedyLLR_ε, mkEpsGreedyLLR_ε]))
    · exact (coord_inr G.toDetector k).trans (coord_inr G₁.toDetector k).symm
  have hsum_le : (∑ θ ∈ Θ₁ with G.optAction θ ≠ G.optAction θStar,
      (4 * (∫ ω, exploreQueue G θ (ν - 1) ω ∂noChangeMeasure Pobs θ₀ G.toDetector) /
          (ε * paramGap Pobs π θ₀ θStar θ) +
        (noChangeMeasure Pobs θ₀ G.toDetector).real
          {ω | 0 < exploreQueue G θ (ν - 1) ω} +
        4 / (1 - Real.exp (-ε ^ 2 * (paramGap Pobs π θ₀ θStar θ) ^ 2 /
          (8 * (r + 2 * Dmax ^ 2)))) ^ 2)) ≤
      ∑ θ ∈ Θ₁ with optA θ ≠ optA θStar,
        (4 * Q₀ θ / (ε * paramGap Pobs π θ₀ θStar θ) + 1 +
          4 / (1 - Real.exp (-ε ^ 2 * (paramGap Pobs π θ₀ θStar θ) ^ 2 /
            (8 * (r + 2 * Dmax ^ 2)))) ^ 2) := by
    simp_rw [hGopt]
    refine Finset.sum_le_sum fun θ _ ↦ ?_
    have hp1 : (noChangeMeasure Pobs θ₀ G.toDetector).real
        {ω | 0 < exploreQueue G θ (ν - 1) ω} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
    have hq_eq : exploreQueue G θ (ν - 1) = exploreQueue G₁ θ (ν - 1) := by
      have hinc : exploreIncrement G θ = exploreIncrement G₁ θ := by
        ext l ω
        rw [exploreIncrement_def, exploreIncrement_def, mkEpsGreedyLLR_obsFun,
          mkEpsGreedyLLR_obsFun]
      ext ω; rw [exploreQueue_def, exploreQueue_def, hinc]
    have hq' : ∫ ω, exploreQueue G θ (ν - 1) ω ∂noChangeMeasure Pobs θ₀ G.toDetector = Q₀ θ := by
      rw [hq_eq, hnc_eq]
    rw [hq']
    linarith
  have hdelay_C : (∫ ω, ((excessDelay G.toDetector ν ω).untopA : ℝ)
      ∂(changeMeasure Pobs θ₀ G.toDetector ν θStar)) ≤
      8 * Real.log β / ((1 - ε) * μStar) + C := by
    dsimp [C, μStar]; linarith
  have hlog_prod : Real.log (((m α : ℝ) * (Θ₁.card : ℝ)) / α) =
      Real.log (1 / α) + Real.log (m α : ℝ) + Real.log (Θ₁.card : ℝ) := by
    rw [show ((m α : ℝ) * (Θ₁.card : ℝ)) / α = (1 / α) * ((m α : ℝ) * (Θ₁.card : ℝ)) by ring,
      Real.log_mul (one_div_ne_zero (Set.mem_Ioi.mp hα).ne') (mul_pos hm_pos hcard_pos).ne',
      Real.log_mul hm_pos.ne' hcard_pos.ne']; ring
  have hrhs_nn : 0 ≤ Real.log (1 / α) + Real.log (m α : ℝ) + Real.log (Θ₁.card : ℝ) := by
    have hm1' : (1 : ℝ) ≤ (m α : ℝ) := by exact_mod_cast hmα
    have hc1' : (1 : ℝ) ≤ (Θ₁.card : ℝ) := by exact_mod_cast hΘ₁.card_pos
    linarith [Real.log_nonneg hm1', Real.log_nonneg hc1']
  have hlogβ_le : Real.log β ≤ Real.log (1 / α) + Real.log (m α : ℝ) + Real.log (Θ₁.card : ℝ) := by
    dsimp [β]; rcases le_total 1 (((m α : ℝ) * (Θ₁.card : ℝ)) / α) with h | h
    · rw [max_eq_right h, hlog_prod]
    · rw [max_eq_left h, Real.log_one]; exact hrhs_nn
  change (∫ ω, ((excessDelay G.toDetector ν ω).untopA : ℝ)
      ∂(changeMeasure Pobs θ₀ G.toDetector ν θStar)) / Real.log (1 / α) ≤ _
  calc (∫ ω, ((excessDelay G.toDetector ν ω).untopA : ℝ)
        ∂(changeMeasure Pobs θ₀ G.toDetector ν θStar)) / Real.log (1 / α)
      ≤ (8 * Real.log β / ((1 - ε) * μStar) + C) / Real.log (1 / α) :=
        div_le_div_of_nonneg_right hdelay_C hlog_pos.le
    _ = Kcoeff * (Real.log β / Real.log (1 / α)) + C / Real.log (1 / α) := by
        dsimp [Kcoeff]; ring
    _ ≤ Kcoeff * ((Real.log (1 / α) + Real.log (m α : ℝ) + Real.log (Θ₁.card : ℝ)) /
          Real.log (1 / α)) + C / Real.log (1 / α) := by
        gcongr
    _ = Kcoeff + (Kcoeff * (Real.log (m α : ℝ) / Real.log (1 / α) +
          Real.log (Θ₁.card : ℝ) / Real.log (1 / α)) + C / Real.log (1 / α)) := by
        field_simp; ring
    _ ≤ 8 / ((1 - ε) * μStar) + η := by dsimp [Kcoeff]; linarith

/-- `Filter.limsup` asymptotic detection delay upper bound for `mkEpsGreedyLLR` as `α → 0⁺`
under `1 ≤ᶠ m` and `log m(α) / log(1 / α) → 0`. -/
theorem epsGreedy_limsup_delay_div_log_le {Θ : Type v} {A X : Type u} [MeasurableSpace A]
    [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace X]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    {θ₀ θStar : Θ} {Θ₁ : Finset Θ} (hΘ₁ : Θ₁.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (π : PMF A) {Dmax r : ℝ} (hSep : IsSeparableChangeSet Pobs θ₀ Θ₁)
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax) (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    (hStar : θStar ∈ Θ₁)
    (hπStar :
      π ((mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le 1 le_rfl π).optAction θStar) ≠ 0)
    (hExp : ∀ θ ∈ Θ₁,
      (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le 1 le_rfl π).optAction θ ≠
        (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le 1 le_rfl π).optAction θStar →
      0 < avgExploreKL Pobs π θStar θ)
    {ν : ℕ} (hν : 1 ≤ ν)
    {m : ℝ → ℕ} (hm1 : ∀ᶠ α : ℝ in 𝓝[>] 0, 1 ≤ m α)
    (hmlog : Tendsto (fun α : ℝ ↦ Real.log (m α : ℝ) / Real.log (1 / α)) (𝓝[>] 0) (𝓝 0)) :
    Filter.limsup (fun α : ℝ ↦
      let β := max 1 (((m α : ℝ) * (Θ₁.card : ℝ)) / α)
      let D := (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β (le_max_left _ _) π).toDetector
      (∫ ω, ((excessDelay D ν ω).untopA : ℝ) ∂(changeMeasure Pobs θ₀ D ν θStar)) /
        Real.log (1 / α)) (𝓝[>] 0) ≤
      8 / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) := by
  have hlog_top : Tendsto (fun α : ℝ ↦ Real.log (1 / α)) (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, one_div] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) (𝓝[>] 0) (fun α : ℝ ↦
      let β := max 1 (((m α : ℝ) * (Θ₁.card : ℝ)) / α)
      let D := (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β (le_max_left _ _) π).toDetector
      (∫ ω, ((excessDelay D ν ω).untopA : ℝ) ∂(changeMeasure Pobs θ₀ D ν θStar)) /
        Real.log (1 / α)) := by
    refine Filter.isCoboundedUnder_le_of_eventually_le (𝓝[>] 0) (x := (0 : ℝ)) ?_
    filter_upwards [hlog_top.eventually_ge_atTop 1] with α hlog1
    exact div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (by linarith)
  have hstep : ∀ n : ℕ, Filter.limsup (fun α : ℝ ↦
      let β := max 1 (((m α : ℝ) * (Θ₁.card : ℝ)) / α)
      let D := (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β (le_max_left _ _) π).toDetector
      (∫ ω, ((excessDelay D ν ω).untopA : ℝ) ∂(changeMeasure Pobs θ₀ D ν θStar)) /
        Real.log (1 / α)) (𝓝[>] 0) ≤
      8 / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) + 1 / ((n : ℝ) + 1) := fun n ↦
    Filter.limsup_le_of_le hcobdd
      (epsGreedy_delay_div_log_eventually_le Pobs hΘ₁ hε0 hε1 π hSep hKL hLLR hStar hπStar hExp
        hν hm1 hmlog (by positivity))
  have hlim : Tendsto (fun n : ℕ ↦
      8 / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) + 1 / ((n : ℝ) + 1)) atTop
      (𝓝 (8 / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [add_zero] using ge_of_tendsto hlim (Filter.Eventually.of_forall hstep)

/-- `Filter.limsup` upper bound on the real-valued Lebesgue integral representation
`(∫⁻ ω, ENat.toENNReal (excessDelay D ν ω) ∂changeMeasure ...).toReal / Real.log (1 / α)` as
`α → 0⁺`, matching the lower-bound representation via
`toReal_lintegral_toENNReal_excessDelay_eq_integral`. -/
theorem epsGreedy_limsup_toReal_lintegral_delay_div_log_le {Θ : Type v} {A X : Type u}
    [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace X]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    {θ₀ θStar : Θ} {Θ₁ : Finset Θ} (hΘ₁ : Θ₁.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (π : PMF A) {Dmax r : ℝ} (hSep : IsSeparableChangeSet Pobs θ₀ Θ₁)
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax) (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    (hStar : θStar ∈ Θ₁)
    (hπStar :
      π ((mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le 1 le_rfl π).optAction θStar) ≠ 0)
    (hExp : ∀ θ ∈ Θ₁,
      (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le 1 le_rfl π).optAction θ ≠
        (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le 1 le_rfl π).optAction θStar →
      0 < avgExploreKL Pobs π θStar θ)
    {ν : ℕ} (hν : 1 ≤ ν)
    {m : ℝ → ℕ} (hm1 : ∀ᶠ α : ℝ in 𝓝[>] 0, 1 ≤ m α)
    (hmlog : Tendsto (fun α : ℝ ↦ Real.log (m α : ℝ) / Real.log (1 / α)) (𝓝[>] 0) (𝓝 0)) :
    Filter.limsup (fun α : ℝ ↦
      let β := max 1 (((m α : ℝ) * (Θ₁.card : ℝ)) / α)
      let D := (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β (le_max_left _ _) π).toDetector
      (∫⁻ ω, ENat.toENNReal (excessDelay D ν ω) ∂(changeMeasure Pobs θ₀ D ν θStar)).toReal /
        Real.log (1 / α)) (𝓝[>] 0) ≤
      8 / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) := by
  have heq : (fun α : ℝ ↦
      let β := max 1 (((m α : ℝ) * (Θ₁.card : ℝ)) / α)
      let D := (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β (le_max_left _ _) π).toDetector
      (∫⁻ ω, ENat.toENNReal (excessDelay D ν ω) ∂(changeMeasure Pobs θ₀ D ν θStar)).toReal /
        Real.log (1 / α)) = fun α : ℝ ↦
      let β := max 1 (((m α : ℝ) * (Θ₁.card : ℝ)) / α)
      let D := (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β (le_max_left _ _) π).toDetector
      (∫ ω, ((excessDelay D ν ω).untopA : ℝ) ∂(changeMeasure Pobs θ₀ D ν θStar)) /
        Real.log (1 / α) := by
    ext α
    let β := max 1 (((m α : ℝ) * (Θ₁.card : ℝ)) / α)
    let hβ : 1 ≤ β := le_max_left _ _
    have hπStar' :
        π ((mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π).optAction θStar) ≠ 0 := by
      simpa only [mkEpsGreedyLLR_optAction] using hπStar
    have hExp' : ∀ θ ∈ Θ₁,
        (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π).optAction θ ≠
          (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π).optAction θStar →
        0 < avgExploreKL Pobs π θStar θ := fun θ hθ hne ↦ by
      refine hExp θ hθ ?_
      simpa only [mkEpsGreedyLLR_optAction] using hne
    have hfi := mkEpsGreedyLLR_stoppingTime_eq_top_and_integrable Pobs hΘ₁ hε0 hε1
      hβ π hSep hKL hLLR hStar hπStar' hExp' hν
    dsimp only; rw [toReal_lintegral_toENNReal_excessDelay_eq_integral hfi.1 hfi.2]
  rw [heq]
  exact epsGreedy_limsup_delay_div_log_le Pobs hΘ₁ hε0 hε1 π hSep hKL hLLR hStar hπStar hExp
    hν hm1 hmlog

/-- Concrete-window asymptotic optimality summary for `mkEpsGreedyLLR` using `logSqWindow`:
eventual `(logSqWindow α, α)` false-alarm admissibility, almost-sure finiteness and
integrability, `m(α) / log(1 / α) → ∞`, `log m(α) / log(1 / α) → 0`, boundedness/coboundedness
of normalized delay, and the `limsup ≤ 8 / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀)` upper
bound (in both Bochner `untopA` and Lebesgue `toReal` representations). -/
theorem epsGreedy_asymptotic_delay {Θ : Type v} {A X : Type u} [MeasurableSpace A]
    [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace X]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    {θ₀ θStar : Θ} {Θ₁ : Finset Θ} (hΘ₁ : Θ₁.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (π : PMF A) {Dmax r : ℝ} (hSep : IsSeparableChangeSet Pobs θ₀ Θ₁)
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax) (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    (hStar : θStar ∈ Θ₁)
    (hπStar :
      π ((mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le 1 le_rfl π).optAction θStar) ≠ 0)
    (hExp : ∀ θ ∈ Θ₁,
      (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le 1 le_rfl π).optAction θ ≠
        (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le 1 le_rfl π).optAction θStar →
      0 < avgExploreKL Pobs π θStar θ)
    {ν : ℕ} (hν : 1 ≤ ν) :
    let m := logSqWindow
    let D : ℝ → BanditChangeDetector (Bool × A) A X := fun α ↦
      (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le
        (max 1 (((m α : ℝ) * (Θ₁.card : ℝ)) / α)) (le_max_left _ _) π).toDetector
    (∀ᶠ α : ℝ in 𝓝[>] 0, IsFalseAlarmAdmissible Pobs θ₀ (D α) (m α) α) ∧
    (∀ α : ℝ,
      changeMeasure Pobs θ₀ (D α) ν θStar {ω | stoppingTime (D α) ω = ⊤} = 0 ∧
      Integrable (fun ω ↦ ((excessDelay (D α) ν ω).untopA : ℝ))
        (changeMeasure Pobs θ₀ (D α) ν θStar)) ∧
    Tendsto (fun α : ℝ ↦ (m α : ℝ) / Real.log (1 / α)) (𝓝[>] 0) atTop ∧
    Tendsto (fun α : ℝ ↦ Real.log (m α : ℝ) / Real.log (1 / α)) (𝓝[>] 0) (𝓝 0) ∧
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun α : ℝ ↦
      (∫ ω, ((excessDelay (D α) ν ω).untopA : ℝ) ∂(changeMeasure Pobs θ₀ (D α) ν θStar)) /
        Real.log (1 / α)) ∧
    Filter.IsCoboundedUnder (· ≥ ·) (𝓝[>] 0) (fun α : ℝ ↦
      (∫ ω, ((excessDelay (D α) ν ω).untopA : ℝ) ∂(changeMeasure Pobs θ₀ (D α) ν θStar)) /
        Real.log (1 / α)) ∧
    Filter.limsup (fun α : ℝ ↦
      (∫ ω, ((excessDelay (D α) ν ω).untopA : ℝ) ∂(changeMeasure Pobs θ₀ (D α) ν θStar)) /
        Real.log (1 / α)) (𝓝[>] 0) ≤
      8 / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) ∧
    Filter.limsup (fun α : ℝ ↦
      (∫⁻ ω, ENat.toENNReal (excessDelay (D α) ν ω)
        ∂(changeMeasure Pobs θ₀ (D α) ν θStar)).toReal / Real.log (1 / α)) (𝓝[>] 0) ≤
      8 / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) := by
  have hm1 : ∀ᶠ α : ℝ in 𝓝[>] 0, 1 ≤ logSqWindow α :=
    Filter.Eventually.of_forall one_le_logSqWindow
  have hev1 := epsGreedy_delay_div_log_eventually_le Pobs hΘ₁ hε0 hε1 π hSep hKL hLLR hStar hπStar
    hExp hν hm1 tendsto_log_logSqWindow_div_log_zero zero_lt_one
  have hev_bdd : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun α : ℝ ↦
      let β := max 1 (((logSqWindow α : ℝ) * (Θ₁.card : ℝ)) / α)
      let D := (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β (le_max_left _ _) π).toDetector
      (∫ ω, ((excessDelay D ν ω).untopA : ℝ) ∂(changeMeasure Pobs θ₀ D ν θStar)) /
        Real.log (1 / α)) := Filter.isBoundedUnder_of_eventually_le hev1
  refine ⟨epsGreedy_isFalseAlarmAdmissible_eventually Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le π hLLR
      logSqWindow,
    fun α ↦ ?_, tendsto_logSqWindow_div_log_atTop, tendsto_log_logSqWindow_div_log_zero,
    hev_bdd, hev_bdd.isCoboundedUnder_ge,
    epsGreedy_limsup_delay_div_log_le Pobs hΘ₁ hε0 hε1 π hSep hKL hLLR hStar hπStar hExp hν hm1
      tendsto_log_logSqWindow_div_log_zero,
    epsGreedy_limsup_toReal_lintegral_delay_div_log_le Pobs hΘ₁ hε0 hε1 π hSep hKL hLLR hStar
      hπStar hExp hν hm1 tendsto_log_logSqWindow_div_log_zero⟩
  · let β := max 1 (((logSqWindow α : ℝ) * (Θ₁.card : ℝ)) / α)
    let hβ : 1 ≤ β := le_max_left _ _
    have hπStar' :
        π ((mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π).optAction θStar) ≠ 0 := by
      simpa only [mkEpsGreedyLLR_optAction] using hπStar
    have hExp' : ∀ θ ∈ Θ₁,
        (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π).optAction θ ≠
          (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le β hβ π).optAction θStar →
        0 < avgExploreKL Pobs π θStar θ := fun θ hθ hne ↦ by
      refine hExp θ hθ ?_
      simpa only [mkEpsGreedyLLR_optAction] using hne
    exact mkEpsGreedyLLR_stoppingTime_eq_top_and_integrable Pobs hΘ₁ hε0 hε1
      hβ π hSep hKL hLLR hStar hπStar' hExp' hν

/-- Full-support exploration specialization of `epsGreedy_asymptotic_delay`. -/
theorem epsGreedy_asymptotic_delay_of_fullSupport {Θ : Type v} {A X : Type u} [MeasurableSpace A]
    [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace X]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    {θ₀ θStar : Θ} {Θ₁ : Finset Θ} (hΘ₁ : Θ₁.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (π : PMF A) {Dmax r : ℝ} (hSep : IsSeparableChangeSet Pobs θ₀ Θ₁)
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax) (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    (hStar : θStar ∈ Θ₁) (hπ : ∀ a : A, π a ≠ 0) {ν : ℕ} (hν : 1 ≤ ν) :
    let m := logSqWindow
    let D : ℝ → BanditChangeDetector (Bool × A) A X := fun α ↦
      (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0.le hε1.le
        (max 1 (((m α : ℝ) * (Θ₁.card : ℝ)) / α)) (le_max_left _ _) π).toDetector
    (∀ᶠ α : ℝ in 𝓝[>] 0, IsFalseAlarmAdmissible Pobs θ₀ (D α) (m α) α) ∧
    (∀ α : ℝ,
      changeMeasure Pobs θ₀ (D α) ν θStar {ω | stoppingTime (D α) ω = ⊤} = 0 ∧
      Integrable (fun ω ↦ ((excessDelay (D α) ν ω).untopA : ℝ))
        (changeMeasure Pobs θ₀ (D α) ν θStar)) ∧
    Tendsto (fun α : ℝ ↦ (m α : ℝ) / Real.log (1 / α)) (𝓝[>] 0) atTop ∧
    Tendsto (fun α : ℝ ↦ Real.log (m α : ℝ) / Real.log (1 / α)) (𝓝[>] 0) (𝓝 0) ∧
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun α : ℝ ↦
      (∫ ω, ((excessDelay (D α) ν ω).untopA : ℝ) ∂(changeMeasure Pobs θ₀ (D α) ν θStar)) /
        Real.log (1 / α)) ∧
    Filter.IsCoboundedUnder (· ≥ ·) (𝓝[>] 0) (fun α : ℝ ↦
      (∫ ω, ((excessDelay (D α) ν ω).untopA : ℝ) ∂(changeMeasure Pobs θ₀ (D α) ν θStar)) /
        Real.log (1 / α)) ∧
    Filter.limsup (fun α : ℝ ↦
      (∫ ω, ((excessDelay (D α) ν ω).untopA : ℝ) ∂(changeMeasure Pobs θ₀ (D α) ν θStar)) /
        Real.log (1 / α)) (𝓝[>] 0) ≤
      8 / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) ∧
    Filter.limsup (fun α : ℝ ↦
      (∫⁻ ω, ENat.toENNReal (excessDelay (D α) ν ω)
        ∂(changeMeasure Pobs θ₀ (D α) ν θStar)).toReal / Real.log (1 / α)) (𝓝[>] 0) ≤
      8 / ((1 - ε) * maxMarginalKLReal Pobs θStar θ₀) := by
  refine epsGreedy_asymptotic_delay Pobs hΘ₁ hε0 hε1 π hSep hKL hLLR hStar (hπ _)
    (fun θ hθ hne ↦ ?_) hν
  have hgap := paramGap_pos_of_fullSupport hSep hKL hπ hStar hθ (fun heq ↦ hne (heq ▸ rfl))
  rw [paramGap_eq_half_min] at hgap
  exact lt_of_lt_of_le (by linarith) (min_le_right _ _)

end AsymptoticOptimality

end

end Papers.arxiv_2107_10492
