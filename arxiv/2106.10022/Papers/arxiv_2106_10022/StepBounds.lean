module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luofeng Liao, Li Shen, Jia Duan, Mladen
   Kolar, Dacheng Tao, "Local AdaGrad-Type Algorithm for Stochastic Convex-Concave
   Optimization", arXiv:2106.10022 (v2), https://arxiv.org/abs/2106.10022. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10022.SequenceBounds
public import Papers.arxiv_2106_10022.SaddleProblem
public import Papers.arxiv_2106_10022.Algorithm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Deterministic Pathwise Step Bounds for LocalAdaSEG

Formalizes deterministic pathwise step-size, telescoping, proxy-gradient, nonsmooth, and smooth
head/tail convergence bounds for `LocalAdaSEG` from Luofeng Liao, Li Shen, Jia Duan, Mladen Kolar,
and Dacheng Tao, *"Local AdaGrad-Type Algorithm for Stochastic Convex-Concave Optimization"*
(`arXiv:2106.10022v2`), under standard Lean axioms.

## Main declarations
`norm_midIter_sub_syncAnchor_le`, `norm_endIter_sub_syncAnchor_le`, `norm_endIter_sub_midIter_le`,
`gradProxySq_le_weighted_norm_sq`, `gradProxySq_le_sq`, `termII`, `termIII`, `termIV`,
`not_norm_endIter_sub_midIter_div_stepSize_le`, `one_step_extragradient_bound`,
`sum_inner_gradOp_le_step1`, `termII_le`, `termII_le_of_diam`, `termIV_nonsmooth_le`, `termA`,
`termAHead`, `termATail`, `termBTail`, `termCHead`, `termCTail`, `smoothDualNoiseDiff`,
`repairedSmoothNoiseTerm`, `termIV_smooth_le`, `not_termIV_le_smoothNoiseTerm`, `termCHead_le`,
`not_termCHead_le_paper_formula`, `termAHead_le`, `termCTail_sub_termBTail_nonpos`,
`dualGap_localAdaSEGHorizon_le_of_step1`, `dualGap_localAdaSEGHorizon_nonsmooth_pathwise`,
`dualGap_localAdaSEGHorizon_smooth_pathwise`, `dualGap_localAdaSEGHorizon_smooth_noV_pathwise`.

## Source correspondence
`sn-article.tex` (`arXiv:2106.10022v2`): Appendix C, Steps 1 & 3-5,
`\eqref{eq:defV}`, `\eqref{eq:endofcChead}`, `\label{thm:smooth_noV}`.

## Formalization Notes
Witnesses: (1) Lemma 3 factor `2` (`not_norm_endIter_sub_midIter_div_stepSize_le`);
(2) `\eqref{eq:defV}` `+` vs `-` (`not_termIV_le_smoothNoiseTerm`);
(3) `\eqref{eq:endofcChead}` `log` formula (`not_termCHead_le_paper_formula`).
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal

namespace Papers.arxiv_2106_10022

section StepBounds

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]

private lemma le_guessRatio_mul_self {G G₀ : ℝ} (hG : 0 < G) :
    G₀ ≤ guessRatio G G₀ * G := by
  calc G₀ = (G₀ / G) * G := by field_simp
    _ ≤ guessRatio G G₀ * G := mul_le_mul_of_nonneg_right (div_symm_le_guessRatio G G₀) hG.le

private lemma four_div_sq_le_guessRatio_sq {G G₀ : ℝ} (hG : 0 < G) (hG₀ : 0 < G₀) :
    4 * G ^ 2 / G₀ ^ 2 ≤ 4 * guessRatio G G₀ ^ 2 := by
  have hratio : G ^ 2 / G₀ ^ 2 ≤ guessRatio G G₀ ^ 2 := by
    rw [← div_pow]; exact pow_le_pow_left₀ (div_nonneg hG.le hG₀.le) (div_le_guessRatio G G₀) 2
  rw [show 4 * G ^ 2 / G₀ ^ 2 = 4 * (G ^ 2 / G₀ ^ 2) by ring]; gcongr

private lemma two_sq_div_le_guessRatio_mul {G : ℝ} (hG : 0 ≤ G) (G₀ : ℝ) :
    2 * G ^ 2 / G₀ ≤ 2 * guessRatio G G₀ * G := by
  rw [show 2 * G ^ 2 / G₀ = 2 * (G / G₀) * G by ring]; have := div_le_guessRatio G G₀; gcongr

section ProxyAndLemma3
variable {P : ConvexConcaveProblem X Y} {Ξ : Type*} [MeasurableSpace Ξ]
  {O : StochasticGradientOracle P Ξ} {G₀ α : ℝ} {K R M : ℕ} {ξ : ℕ × Fin M × Bool → Ξ}

/-- Displacement bound between the midpoint iterate and the synchronization anchor in terms of the
step size and first-stage stochastic gradient norm. -/
theorem norm_midIter_sub_syncAnchor_le (hG₀ : 0 < G₀) (hα : 0 < α) (t : ℕ) (m : Fin M) :
    ‖midIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖ ≤
      stepSize P O G₀ α K R ξ t m * ‖midGrad P O G₀ α K R ξ t m‖ := by
  have hη := stepSize_pos P O hG₀ hα K R ξ t m; rw [midIter_def]
  simpa [ConvexConcaveProblem.projZ_def, abs_of_pos hη] using
    hilbertProjection_sub_smul_norm_le P.domZ P.domZ_nonempty P.domZ_complete P.domZ_convex
      (syncAnchor_mem_domZ P O hG₀ hα K R ξ t m) (stepSize P O G₀ α K R ξ t m)
      (midGrad P O G₀ α K R ξ t m)

/-- Displacement bound between the midpoint iterate and the synchronization anchor under a
pathwise gradient norm bound `G`. -/
theorem norm_midIter_sub_syncAnchor_le_mul (hG₀ : 0 < G₀) (hα : 0 < α) {G : ℝ} {t : ℕ}
    {m : Fin M} (hM : ‖midGrad P O G₀ α K R ξ t m‖ ≤ G) :
    ‖midIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖ ≤
      stepSize P O G₀ α K R ξ t m * G :=
  (norm_midIter_sub_syncAnchor_le hG₀ hα t m).trans
    (mul_le_mul_of_nonneg_left hM (stepSize_pos P O hG₀ hα K R ξ t m).le)

/-- Displacement bound between the end-of-step iterate and the synchronization anchor in terms of
the step size and second-stage stochastic gradient norm. -/
theorem norm_endIter_sub_syncAnchor_le (hG₀ : 0 < G₀) (hα : 0 < α) (t : ℕ) (m : Fin M) :
    ‖endIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖ ≤
      stepSize P O G₀ α K R ξ t m * ‖extGrad P O G₀ α K R ξ t m‖ := by
  have hη := stepSize_pos P O hG₀ hα K R ξ t m; rw [endIter_def]
  simpa [ConvexConcaveProblem.projZ_def, abs_of_pos hη] using
    hilbertProjection_sub_smul_norm_le P.domZ P.domZ_nonempty P.domZ_complete P.domZ_convex
      (syncAnchor_mem_domZ P O hG₀ hα K R ξ t m) (stepSize P O G₀ α K R ξ t m)
      (extGrad P O G₀ α K R ξ t m)

/-- Displacement bound between the end-of-step iterate and the synchronization anchor under a
pathwise gradient norm bound `G`. -/
theorem norm_endIter_sub_syncAnchor_le_mul (hG₀ : 0 < G₀) (hα : 0 < α) {G : ℝ} {t : ℕ}
    {m : Fin M} (hE : ‖extGrad P O G₀ α K R ξ t m‖ ≤ G) :
    ‖endIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖ ≤
      stepSize P O G₀ α K R ξ t m * G :=
  (norm_endIter_sub_syncAnchor_le hG₀ hα t m).trans
    (mul_le_mul_of_nonneg_left hE (stepSize_pos P O hG₀ hα K R ξ t m).le)

/-- Displacement bound between the end-of-step iterate and the midpoint iterate in terms of the
step size and both stochastic gradient norms. -/
theorem norm_endIter_sub_midIter_le (hG₀ : 0 < G₀) (hα : 0 < α) (t : ℕ) (m : Fin M) :
    ‖endIter P O G₀ α K R ξ t m - midIter P O G₀ α K R ξ t m‖ ≤
      stepSize P O G₀ α K R ξ t m *
        (‖midGrad P O G₀ α K R ξ t m‖ + ‖extGrad P O G₀ α K R ξ t m‖) := by
  have h1 := norm_midIter_sub_syncAnchor_le
    (P := P) (O := O) (K := K) (R := R) (ξ := ξ) hG₀ hα t m
  have h2 := norm_endIter_sub_syncAnchor_le
    (P := P) (O := O) (K := K) (R := R) (ξ := ξ) hG₀ hα t m
  have htri : ‖endIter P O G₀ α K R ξ t m - midIter P O G₀ α K R ξ t m‖ ≤
      ‖endIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖ +
        ‖midIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖ := by
    rw [show endIter P O G₀ α K R ξ t m - midIter P O G₀ α K R ξ t m =
      (endIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m) -
        (midIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m) by abel]
    exact norm_sub_le _ _
  linarith

/-- Two-times-gradient displacement bound between the end-of-step iterate and the midpoint iterate
under a pathwise gradient norm bound `G`. -/
theorem norm_endIter_sub_midIter_le_two_mul (hG₀ : 0 < G₀) (hα : 0 < α) {G : ℝ} {t : ℕ}
    {m : Fin M} (hM : ‖midGrad P O G₀ α K R ξ t m‖ ≤ G)
    (hE : ‖extGrad P O G₀ α K R ξ t m‖ ≤ G) :
    ‖endIter P O G₀ α K R ξ t m - midIter P O G₀ α K R ξ t m‖ ≤
      2 * stepSize P O G₀ α K R ξ t m * G := by
  have hη := (stepSize_pos P O hG₀ hα K R ξ t m).le
  have h1 := norm_endIter_sub_midIter_le (P := P) (O := O) (K := K) (R := R) (ξ := ξ) hG₀ hα t m
  have h2 := mul_le_mul_of_nonneg_left (add_le_add hM hE) hη; linarith

/-- Weighted squared-norm bound on `gradProxySq`:
`gradProxySq ... t m ≤ (3 / 5) * ‖midGrad ...‖^2 + (2 / 5) * ‖extGrad ...‖^2`. -/
theorem gradProxySq_le_weighted_norm_sq (hG₀ : 0 < G₀) (hα : 0 < α) (t : ℕ) (m : Fin M) :
    gradProxySq P O G₀ α K R ξ t m ≤ (3 / 5 : ℝ) * ‖midGrad P O G₀ α K R ξ t m‖ ^ 2 +
      (2 / 5 : ℝ) * ‖extGrad P O G₀ α K R ξ t m‖ ^ 2 := by
  have hη := stepSize_pos P O hG₀ hα K R ξ t m
  set a := ‖midIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖
  set b := ‖endIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖
  have hm : ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ≤ a + b := by
    rw [show midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m =
      (midIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m) -
        (endIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m) by abel]
    exact norm_sub_le _ _
  have hm_sq : ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2 ≤
      2 * a ^ 2 + 2 * b ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hm 2; nlinarith [sq_nonneg (a - b)]
  have ha_sq := pow_le_pow_left₀ (norm_nonneg _)
    (norm_midIter_sub_syncAnchor_le (P := P) (O := O) (K := K) (R := R) (ξ := ξ) hG₀ hα t m) 2
  have hb_sq := pow_le_pow_left₀ (norm_nonneg _)
    (norm_endIter_sub_syncAnchor_le (P := P) (O := O) (K := K) (R := R) (ξ := ξ) hG₀ hα t m) 2
  rw [gradProxySq_def, div_le_iff₀ (by positivity)]; nlinarith

/-- Uniform squared bound `gradProxySq ... t m ≤ G ^ 2` under pathwise gradient norm bounds. -/
theorem gradProxySq_le_sq (hG₀ : 0 < G₀) (hα : 0 < α) {G : ℝ} {t : ℕ} {m : Fin M}
    (hM : ‖midGrad P O G₀ α K R ξ t m‖ ≤ G) (hE : ‖extGrad P O G₀ α K R ξ t m‖ ≤ G) :
    gradProxySq P O G₀ α K R ξ t m ≤ G ^ 2 := by
  have hM2 := pow_le_pow_left₀ (norm_nonneg _) hM 2
  have hE2 := pow_le_pow_left₀ (norm_nonneg _) hE 2
  refine (gradProxySq_le_weighted_norm_sq hG₀ hα t m).trans ?_
  linarith

/-- Sum-of-squares bound `gradProxySq ... t m ≤ ‖extGrad ...‖^2 + ‖midGrad ...‖^2`. -/
theorem gradProxySq_le_add_norm_sq (hG₀ : 0 < G₀) (hα : 0 < α) (t : ℕ) (m : Fin M) :
    gradProxySq P O G₀ α K R ξ t m ≤
      ‖extGrad P O G₀ α K R ξ t m‖ ^ 2 + ‖midGrad P O G₀ α K R ξ t m‖ ^ 2 := by
  refine (gradProxySq_le_weighted_norm_sq hG₀ hα t m).trans ?_
  linarith [sq_nonneg ‖midGrad P O G₀ α K R ξ t m‖, sq_nonneg ‖extGrad P O G₀ α K R ξ t m‖]
end ProxyAndLemma3

section ErrataWitness
private lemma lp_pair_ext {u v : WithLp 2 (ℝ × ℝ)}
    (h1 : (WithLp.ofLp u).1 = (WithLp.ofLp v).1)
    (h2 : (WithLp.ofLp u).2 = (WithLp.ofLp v).2) : u = v := by
  rcases u with ⟨⟨u1, u2⟩⟩; rcases v with ⟨⟨v1, v2⟩⟩; dsimp at h1 h2; subst h1 h2; rfl

private lemma norm_toLp_fst (a : ℝ) : ‖WithLp.toLp 2 (a, (0 : ℝ))‖ = |a| := by
  have hsq : ‖WithLp.toLp 2 (a, (0 : ℝ))‖ ^ 2 = |a| ^ 2 := by simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (a, (0 : ℝ))), abs_nonneg a]

private noncomputable def erratumBoxProblem : ConvexConcaveProblem ℝ ℝ where
  domX := Set.Icc (-1 : ℝ) 1; domY := Set.Icc (-1 : ℝ) 1
  domX_nonempty := ⟨0, by norm_num, by norm_num⟩; domX_compact := isCompact_Icc
  domX_convex := convex_Icc (-1 : ℝ) 1; domY_nonempty := ⟨0, by norm_num, by norm_num⟩
  domY_compact := isCompact_Icc; domY_convex := convex_Icc (-1 : ℝ) 1
  zero_mem_domX := ⟨by norm_num, by norm_num⟩; zero_mem_domY := ⟨by norm_num, by norm_num⟩
  obj _ _ := 0; obj_convex _ _ := convexOn_const 0 (convex_Icc (-1 : ℝ) 1)
  obj_concave _ _ := concaveOn_const 0 (convex_Icc (-1 : ℝ) 1)
  obj_continuous := continuousOn_const
  gradOp _ := 0; gradOp_subgrad _ _ _ _ := by constructor <;> intro _ _ <;> simp
  domRadius := 1; domRadius_pos := by norm_num
  half_norm_sq_le x hx y hy := by
    simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
      Real.norm_eq_abs, sq_abs]
    rcases hx with ⟨_, _⟩; rcases hy with ⟨_, _⟩; nlinarith

private theorem erratumBoxProblem_isSmooth (L : ℝ) (hL : 0 ≤ L) :
    erratumBoxProblem.IsSmooth L := by
  rw [ConvexConcaveProblem.isSmooth_iff]; refine ⟨hL, fun z _ z' _ ↦ ?_⟩
  change ‖(0 : WithLp 2 (ℝ × ℝ)) - 0‖ ≤ L * ‖z - z'‖
  rw [sub_self, norm_zero]; exact mul_nonneg hL (norm_nonneg _)

private noncomputable def erratumBoolOracle (c : ℝ) :
    StochasticGradientOracle erratumBoxProblem Bool where
  law := ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) + ((2⁻¹ : ℝ≥0∞) • Measure.dirac false)
  isProb := ⟨by
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, mul_one]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
  eval _ b := if b then WithLp.toLp 2 (c, 0) else WithLp.toLp 2 (-c, 0)
  eval_measurable := by
    change Measurable ((fun b : Bool ↦
      if b then WithLp.toLp 2 (c, (0 : ℝ)) else WithLp.toLp 2 (-c, 0)) ∘ Prod.snd)
    exact measurable_from_top.comp measurable_snd
  eval_integrable _ _ := by
    have : IsFiniteMeasure (((2⁻¹ : ℝ≥0∞) • Measure.dirac true) +
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac false)) := ⟨by simp⟩
    exact Integrable.of_finite
  eval_unbiased _ _ := by
    let l1 : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true
    let l2 : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    have : IsFiniteMeasure l1 := ⟨by simp [l1]⟩; have : IsFiniteMeasure l2 := ⟨by simp [l2]⟩
    change ∫ b : Bool, (if b then WithLp.toLp 2 (c, (0 : ℝ))
      else WithLp.toLp 2 (-c, 0)) ∂(l1 + l2) = 0
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite]; dsimp [l1, l2]
    rw [integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ↓reduceIte, Bool.false_eq_true]
    rw [← smul_add]; apply lp_pair_ext <;> simp

private theorem erratumBoolOracle_eval_norm_le {c : ℝ} (hc : 0 < c)
    (z : WithLp 2 (ℝ × ℝ)) (b : Bool) : ‖(erratumBoolOracle c).eval z b‖ ≤ c := by
  cases b <;> dsimp [erratumBoolOracle] <;> rw [norm_toLp_fst] <;> simp [abs_of_pos hc]

private theorem erratumBoolOracle_isBounded {c : ℝ} (hc : 0 < c) :
    (erratumBoolOracle c).IsBounded c := by
  rw [StochasticGradientOracle.isBounded_iff]
  exact ⟨hc, Filter.Eventually.of_forall fun b z _ ↦ erratumBoolOracle_eval_norm_le hc z b⟩

private theorem erratumUnitStep_iterates :
    let P := erratumBoxProblem; let O := erratumBoolOracle 1
    let ξ : ℕ × Fin 1 × Bool → Bool := fun q ↦ q.2.2
    stepSize P O 1 1 1 1 ξ 0 0 = 1 ∧ midIter P O 1 1 1 1 ξ 0 0 = WithLp.toLp 2 (1, 0) ∧
      endIter P O 1 1 1 1 ξ 0 0 = WithLp.toLp 2 (-1, 0) := by
  intro P O ξ
  have hstep : stepSize P O 1 1 1 1 ξ 0 0 = 1 := by
    rw [stepSize_zero P O 1 1 1 1 ξ one_pos]; simp [P, erratumBoxProblem]
  have hsync := syncAnchor_zero P O 1 1 1 1 ξ 0
  have hmidG : midGrad P O 1 1 1 1 ξ 0 0 = WithLp.toLp 2 (-1, 0) := by
    simp [midGrad_def, O, erratumBoolOracle, ξ]
  have hextG : extGrad P O 1 1 1 1 ξ 0 0 = WithLp.toLp 2 (1, 0) := by
    simp [extGrad_def, O, erratumBoolOracle, ξ]
  have hmidI : midIter P O 1 1 1 1 ξ 0 0 = WithLp.toLp 2 (1, 0) := by
    rw [midIter_def, hsync, hstep, hmidG, one_smul, zero_sub,
      show -(WithLp.toLp 2 ((-1 : ℝ), (0 : ℝ))) = WithLp.toLp 2 (1, 0) by
        apply lp_pair_ext <;> simp,
      P.projZ_eq_self (by simp [P, erratumBoxProblem])]
  have hendI : endIter P O 1 1 1 1 ξ 0 0 = WithLp.toLp 2 (-1, 0) := by
    rw [endIter_def, hsync, hstep, hextG, one_smul, zero_sub,
      show -(WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) = WithLp.toLp 2 (-1, 0) by
        apply lp_pair_ext <;> simp,
      P.projZ_eq_self (by simp [P, erratumBoxProblem])]
  exact ⟨hstep, hmidI, hendI⟩

/-- Concrete witness for the factor-of-`2` displacement between `endIter` and `midIter` at
`t = 0` with `O.IsBounded 1`, `G₀ = 1`, `α = 1`, `K = 1`, `R = 1`, `M = 1`. -/
theorem exists_norm_endIter_sub_midIter_div_stepSize_eq_two :
    ∃ (P : ConvexConcaveProblem ℝ ℝ) (O : StochasticGradientOracle P Bool)
      (ξ : ℕ × Fin 1 × Bool → Bool), O.IsBounded 1 ∧ P.IsSmooth 0 ∧
        ‖endIter P O 1 1 1 1 ξ 0 0 - midIter P O 1 1 1 1 ξ 0 0‖ /
          stepSize P O 1 1 1 1 ξ 0 0 = 2 := by
  let ξ : ℕ × Fin 1 × Bool → Bool := fun q ↦ q.2.2
  refine ⟨erratumBoxProblem, erratumBoolOracle 1, ξ,
    erratumBoolOracle_isBounded one_pos, erratumBoxProblem_isSmooth 0 le_rfl, ?_⟩
  obtain ⟨hstep, hmidI, hendI⟩ := erratumUnitStep_iterates
  have hdiff : endIter erratumBoxProblem (erratumBoolOracle 1) 1 1 1 1 ξ 0 0 -
      midIter erratumBoxProblem (erratumBoolOracle 1) 1 1 1 1 ξ 0 0 =
      WithLp.toLp 2 (-2, 0) := by
    rw [hendI, hmidI]; apply lp_pair_ext <;> simp; norm_num
  rw [hdiff, hstep, norm_toLp_fst]; norm_num

/-- Refutation of the un-repaired `‖endIter - midIter‖ / stepSize ≤ G` bound: opposite
first- and second-stage stochastic gradients yield `‖endIter - midIter‖ / stepSize = 2 * G`. -/
theorem not_norm_endIter_sub_midIter_div_stepSize_le :
    ¬ ∀ (P : ConvexConcaveProblem ℝ ℝ) (O : StochasticGradientOracle P Bool)
        (G₀ α G : ℝ) (K R M : ℕ) (ξ : ℕ × Fin M × Bool → Bool) (t : ℕ) (m : Fin M),
        0 < G₀ → 0 < α → 0 < K → 0 < R → O.IsBounded G → P.IsSmooth 0 → t < K * R →
          ‖endIter P O G₀ α K R ξ t m - midIter P O G₀ α K R ξ t m‖ /
            stepSize P O G₀ α K R ξ t m ≤ G := by
  intro h; obtain ⟨P, O, ξ, hG, hsm, heq⟩ := exists_norm_endIter_sub_midIter_div_stepSize_eq_two
  have hle := h P O 1 1 1 1 1 1 ξ 0 0 one_pos one_pos one_pos one_pos hG hsm (by norm_num)
  linarith
end ErrataWitness

section Step1Terms
variable (P : ConvexConcaveProblem X Y) {Ξ : Type*} [MeasurableSpace Ξ]
  (O : StochasticGradientOracle P Ξ) (G₀ α : ℝ) (K R T : ℕ) {M : ℕ}
  (ξ : ℕ × Fin M × Bool → Ξ)

/-- Telescoping anchor-vs-end distance discrepancy sum `II(z)` in the regret decomposition. -/
noncomputable def termII (z : WithLp 2 (X × Y)) : ℝ :=
  ∑ t ∈ Finset.range T, ∑ m : Fin M, (1 / stepSize P O G₀ α K R ξ t m) *
    ((1 / 2 : ℝ) * ‖z - syncAnchor P O G₀ α K R ξ t m‖ ^ 2 -
      (1 / 2 : ℝ) * ‖z - endIter P O G₀ α K R ξ t m‖ ^ 2)
/-- Definitional unfolding of `termII`. -/
theorem termII_def (z : WithLp 2 (X × Y)) : termII P O G₀ α K R T ξ z =
    ∑ t ∈ Finset.range T, ∑ m : Fin M, (1 / stepSize P O G₀ α K R ξ t m) *
      ((1 / 2 : ℝ) * ‖z - syncAnchor P O G₀ α K R ξ t m‖ ^ 2 -
        (1 / 2 : ℝ) * ‖z - endIter P O G₀ α K R ξ t m‖ ^ 2) := by rfl
/-- At horizon `0`, `termII` vanishes. -/
@[simp] theorem termII_zero (z : WithLp 2 (X × Y)) :
    termII P O G₀ α K R 0 ξ z = 0 := by simp [termII_def]

/-- Negative proximal-improvement sum `III` in the regret decomposition. -/
noncomputable def termIII : ℝ :=
  - ∑ t ∈ Finset.range T, ∑ m : Fin M, (1 / stepSize P O G₀ α K R ξ t m) *
    ((1 / 2 : ℝ) * ‖midIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖ ^ 2 +
      (1 / 2 : ℝ) * ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2)
/-- Definitional unfolding of `termIII`. -/
theorem termIII_def : termIII P O G₀ α K R T ξ =
    - ∑ t ∈ Finset.range T, ∑ m : Fin M, (1 / stepSize P O G₀ α K R ξ t m) *
      ((1 / 2 : ℝ) * ‖midIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖ ^ 2 +
        (1 / 2 : ℝ) * ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2) := by rfl
/-- At horizon `0`, `termIII` vanishes. -/
@[simp] theorem termIII_zero : termIII P O G₀ α K R 0 ξ = 0 := by simp [termIII_def]

/-- Gradient-difference vs midpoint-to-end displacement sum `IV` in the regret decomposition. -/
noncomputable def termIV : ℝ :=
  ∑ t ∈ Finset.range T, ∑ m : Fin M,
    ‖extGrad P O G₀ α K R ξ t m - midGrad P O G₀ α K R ξ t m‖ *
      ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖
/-- Definitional unfolding of `termIV`. -/
theorem termIV_def : termIV P O G₀ α K R T ξ =
    ∑ t ∈ Finset.range T, ∑ m : Fin M,
      ‖extGrad P O G₀ α K R ξ t m - midGrad P O G₀ α K R ξ t m‖ *
        ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ := by rfl
/-- At horizon `0`, `termIV` vanishes. -/
@[simp] theorem termIV_zero : termIV P O G₀ α K R 0 ξ = 0 := by simp [termIV_def]
end Step1Terms

section Step1To5
variable {P : ConvexConcaveProblem X Y} {Ξ : Type*} [MeasurableSpace Ξ]
  {O : StochasticGradientOracle P Ξ} {G₀ α : ℝ} {K R T M : ℕ} {ξ : ℕ × Fin M × Bool → Ξ}

/-- Deterministic one-step extragradient descent inequality for worker `m` at iteration `t`. -/
theorem one_step_extragradient_bound (hG₀ : 0 < G₀) (hα : 0 < α)
    {z : WithLp 2 (X × Y)} (hz : z ∈ P.domZ) (t : ℕ) (m : Fin M) :
    inner ℝ (midIter P O G₀ α K R ξ t m - z) (extGrad P O G₀ α K R ξ t m) ≤
      (1 / stepSize P O G₀ α K R ξ t m) *
        ((1 / 2 : ℝ) * ‖z - syncAnchor P O G₀ α K R ξ t m‖ ^ 2 -
          (1 / 2 : ℝ) * ‖z - endIter P O G₀ α K R ξ t m‖ ^ 2) -
        (1 / stepSize P O G₀ α K R ξ t m) *
          ((1 / 2 : ℝ) * ‖midIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖ ^ 2 +
            (1 / 2 : ℝ) * ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2) +
        ‖extGrad P O G₀ α K R ξ t m - midGrad P O G₀ α K R ξ t m‖ *
          ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ := by
  simpa [midIter_def, endIter_def, ConvexConcaveProblem.projZ_def] using
    extragradient_one_step_le P.domZ P.domZ_nonempty P.domZ_complete P.domZ_convex
      (syncAnchor P O G₀ α K R ξ t m) (midGrad P O G₀ α K R ξ t m)
      (extGrad P O G₀ α K R ξ t m) hz (stepSize_pos P O hG₀ hα K R ξ t m)

/-- Pathwise regret decomposition of the deterministic saddle operator sum into
`termI + termII + termIII + termIV`. -/
theorem sum_inner_gradOp_le_step1 (hG₀ : 0 < G₀) (hα : 0 < α)
    {z : WithLp 2 (X × Y)} (hz : z ∈ P.domZ) :
    ∑ t ∈ Finset.range T, ∑ m : Fin M,
      inner ℝ (midIter P O G₀ α K R ξ t m - z) (P.gradOp (midIter P O G₀ α K R ξ t m)) ≤
      termI P O G₀ α K R T ξ z + termII P O G₀ α K R T ξ z +
        termIII P O G₀ α K R T ξ + termIV P O G₀ α K R T ξ := by
  have hsplit : ∀ t m,
      inner ℝ (midIter P O G₀ α K R ξ t m - z) (P.gradOp (midIter P O G₀ α K R ξ t m)) =
        inner ℝ (midIter P O G₀ α K R ξ t m - z) (gradNoise P O G₀ α K R ξ t m) +
          inner ℝ (midIter P O G₀ α K R ξ t m - z) (extGrad P O G₀ α K R ξ t m) := fun t m ↦ by
    rw [show P.gradOp (midIter P O G₀ α K R ξ t m) =
        gradNoise P O G₀ α K R ξ t m + extGrad P O G₀ α K R ξ t m by
      rw [gradNoise_def, sub_add_cancel], inner_add_right]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hpt : ∑ t ∈ Finset.range T, ∑ m : Fin M,
        inner ℝ (midIter P O G₀ α K R ξ t m - z) (extGrad P O G₀ α K R ξ t m) ≤
      termII P O G₀ α K R T ξ z + termIII P O G₀ α K R T ξ + termIV P O G₀ α K R T ξ :=
    (Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun m _ ↦
      one_step_extragradient_bound hG₀ hα hz t m).trans_eq (by
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, termII_def, termIII_def,
        termIV_def, sub_eq_add_neg])
  rw [← termI_def]; linarith

/-- Convexity of squared distance under inverse-step-size weighted server averaging. -/
private theorem sum_inv_stepSize_mul_half_norm_sq_serverAvg_le_pos (hG₀ : 0 < G₀) (hα : 0 < α)
    (hM : 0 < M) (t : ℕ) (z : WithLp 2 (X × Y)) :
    ∑ m : Fin M, (1 / stepSize P O G₀ α K R ξ t m) *
        ((1 / 2 : ℝ) * ‖z - serverAvg P O G₀ α K R ξ t‖ ^ 2) ≤
      ∑ m : Fin M, (1 / stepSize P O G₀ α K R ξ t m) *
        ((1 / 2 : ℝ) * ‖z - prevEndIter P O G₀ α K R ξ t m‖ ^ 2) := by
  let w := fun m : Fin M ↦ serverWeight P O G₀ α K R ξ t m
  have hw_nn : ∀ m, 0 ≤ w m := fun m ↦ serverWeight_nonneg P O hG₀ hα K R ξ t m
  have hw_sum : ∑ m : Fin M, w m = 1 := sum_serverWeight P O hG₀ hα K R hM ξ t
  have hz_avg : z - serverAvg P O G₀ α K R ξ t =
      ∑ m : Fin M, w m • (z - prevEndIter P O G₀ α K R ξ t m) := by
    rw [serverAvg_def]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]; rfl
  have hnorm_le : ‖z - serverAvg P O G₀ α K R ξ t‖ ≤ ∑ m : Fin M, Real.sqrt (w m) *
      (Real.sqrt (w m) * ‖z - prevEndIter P O G₀ α K R ξ t m‖) := by
    rw [hz_avg]; exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hw_nn m), ← mul_assoc, Real.mul_self_sqrt (hw_nn m)])
  have hsq_le : ‖z - serverAvg P O G₀ α K R ξ t‖ ^ 2 ≤
      ∑ m : Fin M, w m * ‖z - prevEndIter P O G₀ α K R ξ t m‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
      (fun m ↦ Real.sqrt (w m)) (fun m ↦ Real.sqrt (w m) * ‖z - prevEndIter P O G₀ α K R ξ t m‖)
    rw [show ∑ m : Fin M, Real.sqrt (w m) ^ 2 = 1 by simpa [Real.sq_sqrt (hw_nn _)] using hw_sum,
      one_mul, show ∑ m : Fin M, (Real.sqrt (w m) * ‖z - prevEndIter P O G₀ α K R ξ t m‖) ^ 2 =
        ∑ m : Fin M, w m * ‖z - prevEndIter P O G₀ α K R ξ t m‖ ^ 2 from
        Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_nn m)]] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs
  set S := ∑ m : Fin M, (stepSize P O G₀ α K R ξ t m)⁻¹
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun m _ ↦
    inv_nonneg.mpr (stepSize_pos P O hG₀ hα K R ξ t m).le
  calc ∑ m : Fin M, (1 / stepSize P O G₀ α K R ξ t m) *
        ((1 / 2 : ℝ) * ‖z - serverAvg P O G₀ α K R ξ t‖ ^ 2)
      = (S * (1 / 2 : ℝ)) * ‖z - serverAvg P O G₀ α K R ξ t‖ ^ 2 := by
        simp only [S, one_div, Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ ≤ (S * (1 / 2 : ℝ)) * ∑ m : Fin M, w m * ‖z - prevEndIter P O G₀ α K R ξ t m‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hS_nn (by norm_num))
    _ = ∑ m : Fin M, (1 / stepSize P O G₀ α K R ξ t m) *
          ((1 / 2 : ℝ) * ‖z - prevEndIter P O G₀ α K R ξ t m‖ ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hw := sum_inv_stepSize_mul_serverWeight P O hG₀ hα K R ξ t m
        rw [show S * (1 / 2 : ℝ) * (w m * ‖z - prevEndIter P O G₀ α K R ξ t m‖ ^ 2) =
            (S * w m) * ((1 / 2 : ℝ) * ‖z - prevEndIter P O G₀ α K R ξ t m‖ ^ 2) by ring,
          hw, ← one_div]

/-- Convexity of squared distance under inverse-step-size weighted server averaging. -/
theorem sum_inv_stepSize_mul_half_norm_sq_serverAvg_le (hG₀ : 0 < G₀) (hα : 0 < α)
    (t : ℕ) (z : WithLp 2 (X × Y)) :
    ∑ m : Fin M, (1 / stepSize P O G₀ α K R ξ t m) *
        ((1 / 2 : ℝ) * ‖z - serverAvg P O G₀ α K R ξ t‖ ^ 2) ≤
      ∑ m : Fin M, (1 / stepSize P O G₀ α K R ξ t m) *
        ((1 / 2 : ℝ) * ‖z - prevEndIter P O G₀ α K R ξ t m‖ ^ 2) :=
  if hM : M = 0 then by subst hM; simp
  else sum_inv_stepSize_mul_half_norm_sq_serverAvg_le_pos hG₀ hα (Nat.pos_of_ne_zero hM) t z

private lemma sum_range_mul_sub_succ_eq (a d : ℕ → ℝ) (k : ℕ) :
    ∑ t ∈ Finset.range (k + 1), a t * (d t - d (t + 1)) =
      a 0 * d 0 - a k * d (k + 1) + ∑ t ∈ Finset.range k, (a (t + 1) - a t) * d (t + 1) := by
  induction k with
  | zero => simp; ring
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun t ↦ (a (t + 1) - a t) * d (t + 1))]
    ring

private theorem sum_range_mul_sub_succ_le (a d : ℕ → ℝ) (ha_nn : ∀ t, 0 ≤ a t)
    (ha_mono : Monotone a) (hd_nn : ∀ t, 0 ≤ d t) (D₀ D₁ : ℝ) (hd₀ : d 0 ≤ D₀)
    (hd_pos : ∀ t, 1 ≤ t → d t ≤ D₁) (hD₁ : 0 ≤ D₁) (k : ℕ) :
    ∑ t ∈ Finset.range (k + 1), a t * (d t - d (t + 1)) ≤ a 0 * D₀ + a (k + 1) * D₁ := by
  rw [sum_range_mul_sub_succ_eq]
  have h0 := mul_le_mul_of_nonneg_left hd₀ (ha_nn 0)
  have hlast := mul_nonneg (ha_nn k) (hd_nn (k + 1))
  have hmid : ∑ t ∈ Finset.range k, (a (t + 1) - a t) * d (t + 1) ≤ (a k - a 0) * D₁ :=
    (Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
      (hd_pos (t + 1) (Nat.succ_le_succ (Nat.zero_le t)))
      (sub_nonneg.mpr (ha_mono (Nat.le_succ t)))).trans_eq
      (by rw [← Finset.sum_mul, Finset.sum_range_sub a k])
  have hk := ha_mono (Nat.le_succ k); have ha0D1 := mul_nonneg (ha_nn 0) hD₁; nlinarith

private theorem termII_le_of_bound (hG₀ : 0 < G₀) (hα : 0 < α) (hM : 0 < M) (hT : 0 < T)
    {z : WithLp 2 (X × Y)} (hz : z ∈ P.domZ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ w ∈ P.domZ, (1 / 2 : ℝ) * ‖z - w‖ ^ 2 ≤ B) :
    termII P O G₀ α K R T ξ z ≤ ∑ m : Fin M,
      (P.domRadius ^ 2 / stepSize P O G₀ α K R ξ 0 m + B / stepSize P O G₀ α K R ξ T m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  rw [termII_def]
  have hper_t : ∀ t ∈ Finset.range (k + 1),
      ∑ m : Fin M, (1 / stepSize P O G₀ α K R ξ t m) *
        ((1 / 2 : ℝ) * ‖z - syncAnchor P O G₀ α K R ξ t m‖ ^ 2 -
          (1 / 2 : ℝ) * ‖z - endIter P O G₀ α K R ξ t m‖ ^ 2) ≤
      ∑ m : Fin M, (1 / stepSize P O G₀ α K R ξ t m) *
        ((1 / 2 : ℝ) * ‖z - prevEndIter P O G₀ α K R ξ t m‖ ^ 2 -
          (1 / 2 : ℝ) * ‖z - endIter P O G₀ α K R ξ t m‖ ^ 2) := fun t _ ↦ by
    simp only [mul_sub, Finset.sum_sub_distrib]; refine sub_le_sub_right ?_ _
    by_cases ht : t ∈ commTimes K R
    · simp only [syncAnchor_def, ht, ↓reduceIte]
      exact sum_inv_stepSize_mul_half_norm_sq_serverAvg_le_pos hG₀ hα hM t z
    · simp only [syncAnchor_def, ht, ↓reduceIte, le_rfl]
  refine (Finset.sum_le_sum hper_t).trans ?_
  rw [Finset.sum_comm]; simp_rw [← prevEndIter_succ]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  let a : ℕ → ℝ := fun t ↦ 1 / stepSize P O G₀ α K R ξ t m
  let d : ℕ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖z - prevEndIter P O G₀ α K R ξ t m‖ ^ 2
  exact (sum_range_mul_sub_succ_le a d
    (fun t ↦ div_nonneg zero_le_one (stepSize_pos P O hG₀ hα K R ξ t m).le)
    (fun t₁ t₂ ht ↦ one_div_le_one_div_of_le
      (stepSize_pos P O hG₀ hα K R ξ t₂ m) (antitone_stepSize P O hG₀ hα K R ξ m ht))
    (fun t ↦ by dsimp [d]; positivity) (P.domRadius ^ 2) B
    (by dsimp [d]; rw [prevEndIter_zero, sub_zero]; exact P.half_norm_sq_le_domZ hz)
    (fun t _ ↦ hB _ (prevEndIter_mem_domZ P O G₀ α K R ξ t m)) hB_nn k).trans_eq
    (by dsimp [a]; ring)

/-- Telescoping upper bound on `termII` over the domain `P.domZ`. -/
theorem termII_le (hG₀ : 0 < G₀) (hα : 0 < α) (hM : 0 < M) (hT : 0 < T)
    {z : WithLp 2 (X × Y)} (hz : z ∈ P.domZ) :
    termII P O G₀ α K R T ξ z ≤ ∑ m : Fin M, (P.domRadius ^ 2 / stepSize P O G₀ α K R ξ 0 m +
      4 * P.domRadius ^ 2 / stepSize P O G₀ α K R ξ T m) :=
  termII_le_of_bound hG₀ hα hM hT hz (by positivity) fun _ hw ↦ P.half_norm_sub_sq_le hz hw

/-- Tighter telescoping upper bound on `termII` when the half-squared diameter of `P.domZ` is
bounded by `P.domRadius ^ 2`. -/
theorem termII_le_of_diam (hG₀ : 0 < G₀) (hα : 0 < α) (hM : 0 < M) (hT : 0 < T)
    (hdiam : ∀ z ∈ P.domZ, ∀ w ∈ P.domZ, (1 / 2 : ℝ) * ‖z - w‖ ^ 2 ≤ P.domRadius ^ 2)
    {z : WithLp 2 (X × Y)} (hz : z ∈ P.domZ) :
    termII P O G₀ α K R T ξ z ≤ ∑ m : Fin M, (P.domRadius ^ 2 / stepSize P O G₀ α K R ξ 0 m +
      P.domRadius ^ 2 / stepSize P O G₀ α K R ξ T m) :=
  termII_le_of_bound hG₀ hα hM hT hz (by positivity) fun w hw ↦ hdiam z hz w hw

/-- Exact rewrite of `termIII` in terms of `stepSize` and `gradProxySq`. -/
theorem termIII_eq (hG₀ : 0 < G₀) (hα : 0 < α) :
    termIII P O G₀ α K R T ξ = - ∑ t ∈ Finset.range T, ∑ m : Fin M,
      (5 / 2 : ℝ) * stepSize P O G₀ α K R ξ t m * gradProxySq P O G₀ α K R ξ t m := by
  rw [termIII_def]; congr 1
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hη := (stepSize_pos P O hG₀ hα K R ξ t m).ne'; rw [gradProxySq_def]; field_simp

/-- Nonpositivity of `termIII` whenever `0 < G₀` and `0 < α`. -/
theorem termIII_nonpos (hG₀ : 0 < G₀) (hα : 0 < α) : termIII P O G₀ α K R T ξ ≤ 0 := by
  rw [termIII_eq hG₀ hα, neg_nonpos]
  exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun m _ ↦
    mul_nonneg (mul_nonneg (by positivity) (stepSize_pos P O hG₀ hα K R ξ t m).le)
      (gradProxySq_nonneg P O G₀ α K R ξ t m)

/-- Nonsmooth pathwise upper bound on `termIV` for `α = 1`. -/
theorem termIV_nonsmooth_le (hG₀ : 0 < G₀) {G : ℝ} (hG : 0 < G)
    (hGrad : ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ 1 K R ξ t m‖ ≤ G ∧ ‖extGrad P O G₀ 1 K R ξ t m‖ ≤ G) :
    termIV P O G₀ 1 K R T ξ ≤
      2 * Real.sqrt 5 * G * P.domRadius * (M : ℝ) * Real.sqrt T *
        Real.sqrt (2 + 4 * guessRatio G G₀ ^ 2 + 2 * Real.log (1 + guessRatio G G₀ ^ 2 * T)) := by
  rw [termIV_def]; have hrad := P.domRadius_pos.le
  set B := 2 + 4 * guessRatio G G₀ ^ 2 + 2 * Real.log (1 + guessRatio G G₀ ^ 2 * T)
  have hlog_nn : 0 ≤ B := add_nonneg (by positivity) (mul_nonneg zero_le_two
    (Real.log_nonneg (le_add_of_nonneg_right (by positivity))))
  have hstep1 : ∑ t ∈ Finset.range T, ∑ m : Fin M,
      ‖extGrad P O G₀ 1 K R ξ t m - midGrad P O G₀ 1 K R ξ t m‖ *
        ‖midIter P O G₀ 1 K R ξ t m - endIter P O G₀ 1 K R ξ t m‖ ≤
      2 * G * ∑ m : Fin M, ∑ t ∈ Finset.range T,
        ‖midIter P O G₀ 1 K R ξ t m - endIter P O G₀ 1 K R ξ t m‖ := by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
    have htm := hGrad t (Finset.mem_range.mp ht) m
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _)
  have hper_m : ∀ m : Fin M,
      ∑ t ∈ Finset.range T, ‖midIter P O G₀ 1 K R ξ t m - endIter P O G₀ 1 K R ξ t m‖ ≤
        Real.sqrt 5 * P.domRadius * Real.sqrt T * Real.sqrt B := fun m ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T) (fun _ ↦ (1 : ℝ))
      (fun t ↦ ‖midIter P O G₀ 1 K R ξ t m - endIter P O G₀ 1 K R ξ t m‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at hcs
    have h1 : ∀ t ∈ Finset.range T,
        ‖midIter P O G₀ 1 K R ξ t m - endIter P O G₀ 1 K R ξ t m‖ ^ 2 ≤
          5 * P.domRadius ^ 2 * (gradProxySq P O G₀ 1 K R ξ t m /
            (G₀ ^ 2 + ∑ τ ∈ Finset.range t, gradProxySq P O G₀ 1 K R ξ τ m)) := fun t _ ↦ by
      have hsum_nn : 0 ≤ ∑ τ ∈ Finset.range t, gradProxySq P O G₀ 1 K R ξ τ m :=
        Finset.sum_nonneg fun τ _ ↦ gradProxySq_nonneg P O G₀ 1 K R ξ τ m
      have hη_pos := stepSize_pos P O hG₀ one_pos K R ξ t m
      have hprox : ‖midIter P O G₀ 1 K R ξ t m - endIter P O G₀ 1 K R ξ t m‖ ^ 2 ≤
          5 * stepSize P O G₀ 1 K R ξ t m ^ 2 * gradProxySq P O G₀ 1 K R ξ t m := by
        rw [gradProxySq_def, mul_div_cancel₀ _ (by positivity)]
        linarith [sq_nonneg ‖midIter P O G₀ 1 K R ξ t m - syncAnchor P O G₀ 1 K R ξ t m‖]
      rw [stepSize_eq_div_sqrt_sum, mul_one, div_pow, Real.sq_sqrt (by positivity)] at hprox
      exact hprox.trans_eq (by ring)
    have hsum_log := sum_div_add_lagged_partialSum_le_log_mul T (G₀ ^ 2) (G ^ 2) (by positivity)
      (by positivity) (fun t ↦ gradProxySq P O G₀ 1 K R ξ t m)
      (fun t _ ↦ gradProxySq_nonneg P O G₀ 1 K R ξ t m)
      (fun t ht ↦ gradProxySq_le_sq hG₀ one_pos (hGrad t ht m).1 (hGrad t ht m).2)
    have h4 := four_div_sq_le_guessRatio_sq hG hG₀
    have hratio : G ^ 2 / G₀ ^ 2 ≤ guessRatio G G₀ ^ 2 := by
      rw [← div_pow]; exact pow_le_pow_left₀ (div_nonneg hG.le hG₀.le) (div_le_guessRatio G G₀) 2
    have hlog_le := Real.log_le_log (by positivity : 0 < 1 + (T : ℝ) * G ^ 2 / G₀ ^ 2)
      (show 1 + (T : ℝ) * G ^ 2 / G₀ ^ 2 ≤ 1 + guessRatio G G₀ ^ 2 * T by
        rw [show (T : ℝ) * G ^ 2 / G₀ ^ 2 = (T : ℝ) * (G ^ 2 / G₀ ^ 2) by ring]
        nlinarith [show (0 : ℝ) ≤ T from Nat.cast_nonneg T])
    have hsq_sum : ∑ t ∈ Finset.range T,
        ‖midIter P O G₀ 1 K R ξ t m - endIter P O G₀ 1 K R ξ t m‖ ^ 2 ≤
        5 * P.domRadius ^ 2 * B :=
      (Finset.sum_le_sum h1).trans (by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (by dsimp [B]; linarith) (by positivity))
    have hprod_sq := (hcs.trans (mul_le_mul_of_nonneg_left hsq_sum (Nat.cast_nonneg T))).trans_eq
      (show (T : ℝ) * (5 * P.domRadius ^ 2 * B) =
        (Real.sqrt 5 * P.domRadius * Real.sqrt T * Real.sqrt B) ^ 2 by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (Nat.cast_nonneg T), Real.sq_sqrt hlog_nn]; ring)
    exact (abs_le_of_sq_le_sq' hprod_sq (by positivity)).2
  exact (hstep1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hper_m m)
    (by positivity))).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

private theorem termI_le_pathwise {z : WithLp 2 (X × Y)} (hz : z ∈ P.domZ) :
    termI P O G₀ α K R T ξ z ≤
      (∑ t ∈ Finset.range T, ∑ m : Fin M,
        inner ℝ (midIter P O G₀ α K R ξ t m) (gradNoise P O G₀ α K R ξ t m)) +
        Real.sqrt 2 * P.domRadius *
          ‖∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R ξ t m‖ := by
  rw [termI_def]; simp_rw [inner_sub_left, Finset.sum_sub_distrib, ← inner_sum]
  have h1 := real_inner_le_norm (-z)
    (∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R ξ t m)
  rw [inner_neg_left, norm_neg] at h1
  linarith [h1.trans (mul_le_mul_of_nonneg_right (P.norm_le_sqrt_two_mul_domRadius hz)
    (norm_nonneg _))]

/-- Step-1 regret decomposition bound for `dualGap (localAdaSEGHorizon ...)` under a uniform
upper bound `B` on `termII z + termIII + termIV` over `z ∈ P.domZ`. -/
theorem dualGap_localAdaSEGHorizon_le_of_step1 (hG₀ : 0 < G₀) (hα : 0 < α)
    (hT : 0 < T) (hM : 0 < M) (B : ℝ)
    (hB : ∀ z ∈ P.domZ,
      termII P O G₀ α K R T ξ z + termIII P O G₀ α K R T ξ + termIV P O G₀ α K R T ξ ≤ B) :
    (T * M : ℝ) * P.dualGap (localAdaSEGHorizon P O G₀ α K R T ξ) ≤
      (∑ t ∈ Finset.range T, ∑ m : Fin M,
        inner ℝ (midIter P O G₀ α K R ξ t m) (gradNoise P O G₀ α K R ξ t m)) +
        Real.sqrt 2 * P.domRadius *
          ‖∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R ξ t m‖ + B := by
  let s : Finset (ℕ × Fin M) := Finset.range T ×ˢ (Finset.univ : Finset (Fin M))
  have hs_ne : s.Nonempty :=
    ⟨(0, ⟨0, hM⟩), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hT, Finset.mem_univ _⟩⟩
  have hcard : (s.card : ℝ) = (T * M : ℝ) := by
    simp [s, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
  have havg : ((s.card : ℝ)⁻¹) • ∑ i ∈ s, midIter P O G₀ α K R ξ i.1 i.2 =
      localAdaSEGHorizon P O G₀ α K R T ξ := by
    rw [localAdaSEGHorizon_def, hcard, Finset.sum_product']; simp
  have hmean := P.dualGap_mean_le_of_forall hs_ne
    (fun i _ ↦ midIter_mem_domZ P O G₀ α K R ξ i.1 i.2) (B :=
      (∑ t ∈ Finset.range T, ∑ m : Fin M,
        inner ℝ (midIter P O G₀ α K R ξ t m) (gradNoise P O G₀ α K R ξ t m)) +
        Real.sqrt 2 * P.domRadius *
          ‖∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R ξ t m‖ + B)
    (fun z hz ↦ by
      dsimp only [s]; rw [Finset.sum_product' (f := fun t m ↦
        inner ℝ (midIter P O G₀ α K R ξ t m - z) (P.gradOp (midIter P O G₀ α K R ξ t m)))]
      have h1 := sum_inner_gradOp_le_step1 (P := P) (O := O) (G₀ := G₀) (α := α)
        (K := K) (R := R) (T := T) (ξ := ξ) hG₀ hα hz
      have hI := termI_le_pathwise (P := P) (O := O) (G₀ := G₀) (α := α)
        (K := K) (R := R) (T := T) (ξ := ξ) hz
      have hrest := hB z hz; linarith)
  rwa [havg, hcard] at hmean

/-- Deterministic pathwise convergence bound for `LocalAdaSEG` in the nonsmooth setting
(`α = 1`). -/
theorem dualGap_localAdaSEGHorizon_nonsmooth_pathwise (hG₀ : 0 < G₀) {G : ℝ} (hG : 0 < G)
    (hT : 0 < T) (hM : 0 < M)
    (hGrad : ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ 1 K R ξ t m‖ ≤ G ∧ ‖extGrad P O G₀ 1 K R ξ t m‖ ≤ G) :
    (T * M : ℝ) * P.dualGap (localAdaSEGHorizon P O G₀ 1 K R T ξ) ≤
      (∑ t ∈ Finset.range T, ∑ m : Fin M,
        inner ℝ (midIter P O G₀ 1 K R ξ t m) (gradNoise P O G₀ 1 K R ξ t m)) +
        Real.sqrt 2 * P.domRadius *
          ‖∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ 1 K R ξ t m‖ +
        (M : ℝ) * P.domRadius *
          (5 * guessRatio G G₀ * G + 4 * guessRatio G G₀ * G * Real.sqrt T) +
        2 * Real.sqrt 5 * guessRatio G G₀ * G * P.domRadius * (M : ℝ) * Real.sqrt T *
          Real.sqrt
            (2 + 4 * guessRatio G G₀ ^ 2 + 2 * Real.log (1 + guessRatio G G₀ ^ 2 * T)) := by
  have hG₀_le := le_guessRatio_mul_self (G := G) (G₀ := G₀) hG
  have hG_le := self_le_guessRatio_mul hG hG₀; have hD_nn := P.domRadius_pos.le
  set Lr := Real.sqrt (2 + 4 * guessRatio G G₀ ^ 2 + 2 * Real.log (1 + guessRatio G G₀ ^ 2 * T))
  refine (dualGap_localAdaSEGHorizon_le_of_step1 (P := P) (O := O) (G₀ := G₀) (α := 1)
    (K := K) (R := R) (T := T) (M := M) (ξ := ξ) hG₀ one_pos hT hM
    ((M : ℝ) * P.domRadius * (5 * guessRatio G G₀ * G + 4 * guessRatio G G₀ * G * Real.sqrt T) +
      2 * Real.sqrt 5 * guessRatio G G₀ * G * P.domRadius * (M : ℝ) * Real.sqrt T * Lr)
    ?_).trans_eq (by ring)
  intro z hz
  have hII := termII_le (P := P) (O := O) (G₀ := G₀) (α := 1) (K := K) (R := R)
    (T := T) (M := M) (ξ := ξ) hG₀ one_pos hM hT hz
  have hII_m : ∀ m : Fin M, P.domRadius ^ 2 / stepSize P O G₀ 1 K R ξ 0 m +
      4 * P.domRadius ^ 2 / stepSize P O G₀ 1 K R ξ T m ≤
      P.domRadius * (5 * guessRatio G G₀ * G + 4 * guessRatio G G₀ * G * Real.sqrt T) :=
    fun m ↦ by
    have h0 : P.domRadius ^ 2 / stepSize P O G₀ 1 K R ξ 0 m = P.domRadius * G₀ := by
      rw [stepSize_zero P O G₀ 1 K R ξ hG₀, mul_one]; have hD := P.domRadius_pos.ne'; field_simp
    have hsum_nn : 0 ≤ ∑ τ ∈ Finset.range T, gradProxySq P O G₀ 1 K R ξ τ m :=
      Finset.sum_nonneg fun τ _ ↦ gradProxySq_nonneg P O G₀ 1 K R ξ τ m
    have hsum_le : ∑ τ ∈ Finset.range T, gradProxySq P O G₀ 1 K R ξ τ m ≤ G ^ 2 * T :=
      (Finset.sum_le_sum fun τ hτ ↦ gradProxySq_le_sq hG₀ one_pos
        (hGrad τ (Finset.mem_range.mp hτ) m).1 (hGrad τ (Finset.mem_range.mp hτ) m).2).trans_eq
        (by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm])
    have hT_sqrt : Real.sqrt (G₀ ^ 2 + ∑ τ ∈ Finset.range T, gradProxySq P O G₀ 1 K R ξ τ m) ≤
        G₀ + G * Real.sqrt T := Real.sqrt_le_iff.mpr ⟨by positivity, by
      rw [add_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
      nlinarith [mul_nonneg hG₀.le (mul_nonneg hG.le (Real.sqrt_nonneg T))]⟩
    have hT_term : 4 * P.domRadius ^ 2 / stepSize P O G₀ 1 K R ξ T m ≤
        4 * P.domRadius * (G₀ + G * Real.sqrt T) := by
      rw [stepSize_eq_div_sqrt_sum, mul_one]; have hD := P.domRadius_pos.ne'
      have hsqrt_pos : 0 < Real.sqrt (G₀ ^ 2 +
          ∑ τ ∈ Finset.range T, gradProxySq P O G₀ 1 K R ξ τ m) :=
        Real.sqrt_pos.mpr (by positivity)
      exact (mul_le_mul_of_nonneg_left hT_sqrt (by positivity)).trans_eq' (by field_simp)
    have hsqrtT_nn := Real.sqrt_nonneg T
    have h0_le : P.domRadius ^ 2 / stepSize P O G₀ 1 K R ξ 0 m +
          4 * P.domRadius ^ 2 / stepSize P O G₀ 1 K R ξ T m ≤
        P.domRadius * (5 * G₀ + 4 * G * Real.sqrt T) := by linarith
    refine h0_le.trans ?_
    rw [show 5 * guessRatio G G₀ * G + 4 * guessRatio G G₀ * G * Real.sqrt T =
      5 * (guessRatio G G₀ * G) + 4 * (guessRatio G G₀ * G) * Real.sqrt T by ring]; gcongr
  have hII_all : termII P O G₀ 1 K R T ξ z ≤ (M : ℝ) * P.domRadius *
      (5 * guessRatio G G₀ * G + 4 * guessRatio G G₀ * G * Real.sqrt T) :=
    hII.trans ((Finset.sum_le_sum fun m _ ↦ hII_m m).trans_eq (by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
  have hIII := termIII_nonpos (P := P) (O := O) (G₀ := G₀) (α := 1)
    (K := K) (R := R) (T := T) (ξ := ξ) hG₀ one_pos
  have hIV : termIV P O G₀ 1 K R T ξ ≤
      2 * Real.sqrt 5 * guessRatio G G₀ * G * P.domRadius * (M : ℝ) * Real.sqrt T * Lr := by
    have hIV_pos : 0 ≤ 2 * Real.sqrt 5 * P.domRadius * (M : ℝ) * Real.sqrt T * Lr := by positivity
    calc termIV P O G₀ 1 K R T ξ
        ≤ G * (2 * Real.sqrt 5 * P.domRadius * (M : ℝ) * Real.sqrt T * Lr) :=
          (termIV_nonsmooth_le hG₀ hG hGrad).trans_eq (by dsimp [Lr]; ring)
      _ ≤ (guessRatio G G₀ * G) * _ := mul_le_mul_of_nonneg_right hG_le hIV_pos
      _ = _ := by ring
  linarith
end Step1To5

section SmoothTerms
variable (P : ConvexConcaveProblem X Y) {Ξ : Type*} [MeasurableSpace Ξ]
  (O : StochasticGradientOracle P Ξ) (G₀ α : ℝ) (K R : ℕ) (L : ℝ) (T : ℕ) {M : ℕ}
  (ξ : ℕ × Fin M × Bool → Ξ)

/-- Adaptive learning-rate residual sum `𝒜 = ∑_{t < T} ∑_m (1 / α²) η_t^m (Z_t^m)²`. -/
noncomputable def termA (T : ℕ) (ξ : ℕ × Fin M × Bool → Ξ) : ℝ :=
  ∑ t ∈ Finset.range T, ∑ m : Fin M,
    (1 / α ^ 2) * stepSize P O G₀ α K R ξ t m * gradProxySq P O G₀ α K R ξ t m
/-- Definitional unfolding of `termA`. -/
theorem termA_def (T : ℕ) (ξ : ℕ × Fin M × Bool → Ξ) : termA P O G₀ α K R T ξ =
    ∑ t ∈ Finset.range T, ∑ m : Fin M,
      (1 / α ^ 2) * stepSize P O G₀ α K R ξ t m * gradProxySq P O G₀ α K R ξ t m := by rfl
/-- At horizon `0`, `termA` vanishes. -/
@[simp] theorem termA_zero (ξ : ℕ × Fin M × Bool → Ξ) :
    termA P O G₀ α K R 0 ξ = 0 := by simp [termA_def]

/-- Head part `𝒜_head` of `termA` restricted to steps `t < stopTime (stepSize · m) L T`. -/
noncomputable def termAHead : ℝ :=
  ∑ m : Fin M, ∑ t ∈ Finset.range (stopTime (fun t ↦ stepSize P O G₀ α K R ξ t m) L T),
    (1 / α ^ 2) * stepSize P O G₀ α K R ξ t m * gradProxySq P O G₀ α K R ξ t m
/-- Definitional unfolding of `termAHead`. -/
theorem termAHead_def : termAHead P O G₀ α K R L T ξ =
    ∑ m : Fin M, ∑ t ∈ Finset.range (stopTime (fun t ↦ stepSize P O G₀ α K R ξ t m) L T),
      (1 / α ^ 2) * stepSize P O G₀ α K R ξ t m * gradProxySq P O G₀ α K R ξ t m := by rfl
/-- At horizon `0`, `termAHead` vanishes. -/
@[simp] theorem termAHead_zero :
    termAHead P O G₀ α K R L 0 ξ = 0 := by simp [termAHead_def, stopTime_def]

/-- Tail part `𝒜_tail` of `termA` over steps `stopTime (stepSize · m) L T ≤ t < T`. -/
noncomputable def termATail : ℝ :=
  ∑ m : Fin M, ∑ t ∈ Finset.Ico (stopTime (fun t ↦ stepSize P O G₀ α K R ξ t m) L T) T,
    (1 / α ^ 2) * stepSize P O G₀ α K R ξ t m * gradProxySq P O G₀ α K R ξ t m
/-- Definitional unfolding of `termATail`. -/
theorem termATail_def : termATail P O G₀ α K R L T ξ =
    ∑ m : Fin M, ∑ t ∈ Finset.Ico (stopTime (fun t ↦ stepSize P O G₀ α K R ξ t m) L T) T,
      (1 / α ^ 2) * stepSize P O G₀ α K R ξ t m * gradProxySq P O G₀ α K R ξ t m := by rfl
/-- At horizon `0`, `termATail` vanishes. -/
@[simp] theorem termATail_zero :
    termATail P O G₀ α K R L 0 ξ = 0 := by simp [termATail_def, stopTime_def]

/-- Tail part `ℬ_tail` of `-termIII` over steps `stopTime (stepSize · m) L T ≤ t < T`. -/
noncomputable def termBTail : ℝ :=
  ∑ m : Fin M, ∑ t ∈ Finset.Ico (stopTime (fun t ↦ stepSize P O G₀ α K R ξ t m) L T) T,
    (5 / 2 : ℝ) * stepSize P O G₀ α K R ξ t m * gradProxySq P O G₀ α K R ξ t m
/-- Definitional unfolding of `termBTail`. -/
theorem termBTail_def : termBTail P O G₀ α K R L T ξ =
    ∑ m : Fin M, ∑ t ∈ Finset.Ico (stopTime (fun t ↦ stepSize P O G₀ α K R ξ t m) L T) T,
      (5 / 2 : ℝ) * stepSize P O G₀ α K R ξ t m * gradProxySq P O G₀ α K R ξ t m := by rfl
/-- At horizon `0`, `termBTail` vanishes. -/
@[simp] theorem termBTail_zero :
    termBTail P O G₀ α K R L 0 ξ = 0 := by simp [termBTail_def, stopTime_def]

/-- Head part `𝒞_head` of the smooth drift sum for steps `t < stopTime (stepSize · m) L T`. -/
noncomputable def termCHead : ℝ :=
  ∑ m : Fin M, ∑ t ∈ Finset.range (stopTime (fun t ↦ stepSize P O G₀ α K R ξ t m) L T),
    (5 * L / 2) * stepSize P O G₀ α K R ξ t m ^ 2 * gradProxySq P O G₀ α K R ξ t m
/-- Definitional unfolding of `termCHead`. -/
theorem termCHead_def : termCHead P O G₀ α K R L T ξ =
    ∑ m : Fin M, ∑ t ∈ Finset.range (stopTime (fun t ↦ stepSize P O G₀ α K R ξ t m) L T),
      (5 * L / 2) * stepSize P O G₀ α K R ξ t m ^ 2 * gradProxySq P O G₀ α K R ξ t m := by rfl
/-- At horizon `0`, `termCHead` vanishes. -/
@[simp] theorem termCHead_zero :
    termCHead P O G₀ α K R L 0 ξ = 0 := by simp [termCHead_def, stopTime_def]

/-- Tail part `𝒞_tail` of the smooth drift sum over steps
`stopTime (stepSize · m) L T ≤ t < T`. -/
noncomputable def termCTail : ℝ :=
  ∑ m : Fin M, ∑ t ∈ Finset.Ico (stopTime (fun t ↦ stepSize P O G₀ α K R ξ t m) L T) T,
    (5 * L / 2) * stepSize P O G₀ α K R ξ t m ^ 2 * gradProxySq P O G₀ α K R ξ t m
/-- Definitional unfolding of `termCTail`. -/
theorem termCTail_def : termCTail P O G₀ α K R L T ξ =
    ∑ m : Fin M, ∑ t ∈ Finset.Ico (stopTime (fun t ↦ stepSize P O G₀ α K R ξ t m) L T) T,
      (5 * L / 2) * stepSize P O G₀ α K R ξ t m ^ 2 * gradProxySq P O G₀ α K R ξ t m := by rfl
/-- At horizon `0`, `termCTail` vanishes. -/
@[simp] theorem termCTail_zero :
    termCTail P O G₀ α K R L 0 ξ = 0 := by simp [termCTail_def, stopTime_def]

/-- Sign-repaired combined dual stochastic gradient noise
`(extGrad - gradOp midIter) - (midGrad - gradOp syncAnchor)`. -/
noncomputable def smoothDualNoiseDiff (t : ℕ) (m : Fin M) : WithLp 2 (X × Y) :=
  (extGrad P O G₀ α K R ξ t m - P.gradOp (midIter P O G₀ α K R ξ t m)) -
    (midGrad P O G₀ α K R ξ t m - P.gradOp (syncAnchor P O G₀ α K R ξ t m))
/-- Definitional unfolding of `smoothDualNoiseDiff`. -/
theorem smoothDualNoiseDiff_def (t : ℕ) (m : Fin M) :
    smoothDualNoiseDiff P O G₀ α K R ξ t m =
      (extGrad P O G₀ α K R ξ t m - P.gradOp (midIter P O G₀ α K R ξ t m)) -
        (midGrad P O G₀ α K R ξ t m - P.gradOp (syncAnchor P O G₀ α K R ξ t m)) := by rfl
/-- At step `0`, `smoothDualNoiseDiff` simplifies using `syncAnchor_zero`. -/
@[simp] theorem smoothDualNoiseDiff_zero (m : Fin M) :
    smoothDualNoiseDiff P O G₀ α K R ξ 0 m =
      (extGrad P O G₀ α K R ξ 0 m - P.gradOp (midIter P O G₀ α K R ξ 0 m)) -
        (midGrad P O G₀ α K R ξ 0 m - P.gradOp 0) := by simp [smoothDualNoiseDiff_def]

/-- Sign-repaired cumulative smooth noise-displacement sum using `smoothDualNoiseDiff`. -/
noncomputable def repairedSmoothNoiseTerm : ℝ :=
  ∑ t ∈ Finset.range T, ∑ m : Fin M,
    ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ *
      ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖
/-- Definitional unfolding of `repairedSmoothNoiseTerm`. -/
theorem repairedSmoothNoiseTerm_def : repairedSmoothNoiseTerm P O G₀ α K R T ξ =
    ∑ t ∈ Finset.range T, ∑ m : Fin M, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ *
      ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ := by rfl
/-- At horizon `0`, `repairedSmoothNoiseTerm` vanishes. -/
@[simp] theorem repairedSmoothNoiseTerm_zero :
    repairedSmoothNoiseTerm P O G₀ α K R 0 ξ = 0 := by simp [repairedSmoothNoiseTerm_def]
end SmoothTerms

section SmoothBounds
variable {P : ConvexConcaveProblem X Y} {Ξ : Type*} [MeasurableSpace Ξ]
  {O : StochasticGradientOracle P Ξ} {G₀ α L : ℝ} {K R T M : ℕ} {ξ : ℕ × Fin M × Bool → Ξ}

private lemma inv_alpha_sq_mul_stepSize_mul_gradProxySq (hG₀ : 0 < G₀) (hα : 0 < α)
    (t : ℕ) (m : Fin M) :
    (1 / α ^ 2) * stepSize P O G₀ α K R ξ t m * gradProxySq P O G₀ α K R ξ t m =
      (P.domRadius / α) * (gradProxySq P O G₀ α K R ξ t m /
        Real.sqrt (G₀ ^ 2 + ∑ j ∈ Finset.range t, gradProxySq P O G₀ α K R ξ j m)) := by
  rw [stepSize_eq_div_sqrt_sum]; have hα_ne := hα.ne'
  have hj_nn : 0 ≤ ∑ j ∈ Finset.range t, gradProxySq P O G₀ α K R ξ j m :=
    Finset.sum_nonneg fun j _ ↦ gradProxySq_nonneg P O G₀ α K R ξ j m
  have hsqrt_ne : Real.sqrt (G₀ ^ 2 + ∑ j ∈ Finset.range t,
      gradProxySq P O G₀ α K R ξ j m) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

private lemma sum_inv_alpha_sq_stepSize_gradProxySq (hG₀ : 0 < G₀) (hα : 0 < α)
    (n : ℕ) (m : Fin M) :
    ∑ t ∈ Finset.range n,
        (1 / α ^ 2) * stepSize P O G₀ α K R ξ t m * gradProxySq P O G₀ α K R ξ t m =
      (P.domRadius / α) * ∑ t ∈ Finset.range n, gradProxySq P O G₀ α K R ξ t m /
        Real.sqrt (G₀ ^ 2 + ∑ j ∈ Finset.range t, gradProxySq P O G₀ α K R ξ j m) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ inv_alpha_sq_mul_stepSize_mul_gradProxySq hG₀ hα t m

private lemma sqrt_add_sum_gradProxySq_eq (hG₀ : 0 < G₀) (hα : 0 < α) (k : ℕ) (m : Fin M) :
    Real.sqrt (G₀ ^ 2 + ∑ j ∈ Finset.range k, gradProxySq P O G₀ α K R ξ j m) =
      P.domRadius * α / stepSize P O G₀ α K R ξ k m := by
  rw [stepSize_eq_div_sqrt_sum]
  have hk_nn : 0 ≤ ∑ j ∈ Finset.range k, gradProxySq P O G₀ α K R ξ j m :=
    Finset.sum_nonneg fun j _ ↦ gradProxySq_nonneg P O G₀ α K R ξ j m
  have hsqrt_ne : Real.sqrt (G₀ ^ 2 + ∑ j ∈ Finset.range k,
      gradProxySq P O G₀ α K R ξ j m) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hD_ne := P.domRadius_pos.ne'; have hα_ne := hα.ne'; field_simp

private lemma sum_div_stepSize_zero (hG₀ : 0 < G₀) (hα : 0 < α) :
    ∑ m : Fin M, P.domRadius ^ 2 / stepSize P O G₀ α K R ξ 0 m =
      (M : ℝ) * P.domRadius * G₀ / α := by
  simp_rw [stepSize_zero P O G₀ α K R ξ hG₀]
  have hD := P.domRadius_pos.ne'; have hα_ne := hα.ne'; simp; field_simp

/-- Splitting identity `termAHead + termATail = termA`. -/
theorem termAHead_add_termATail :
    termAHead P O G₀ α K R L T ξ + termATail P O G₀ α K R L T ξ = termA P O G₀ α K R T ξ := by
  rw [termAHead_def, termATail_def, termA_def, ← Finset.sum_add_distrib, Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦
    Finset.sum_range_add_sum_Ico _ (stopTime_le (fun t ↦ stepSize P O G₀ α K R ξ t m) L T)

/-- Upper bound `termIII ≤ -termBTail` obtained by dropping the nonnegative head contribution. -/
theorem termIII_le_neg_termBTail (hG₀ : 0 < G₀) (hα : 0 < α) :
    termIII P O G₀ α K R T ξ ≤ -termBTail P O G₀ α K R L T ξ := by
  rw [termIII_eq hG₀ hα, termBTail_def, neg_le_neg_iff, Finset.sum_comm]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [← Finset.sum_range_add_sum_Ico
    (fun t ↦ (5 / 2 : ℝ) * stepSize P O G₀ α K R ξ t m * gradProxySq P O G₀ α K R ξ t m)
    (stopTime_le (fun t ↦ stepSize P O G₀ α K R ξ t m) L T)]
  have hhead_nn : 0 ≤ ∑ t ∈ Finset.range (stopTime (fun t ↦ stepSize P O G₀ α K R ξ t m) L T),
      (5 / 2 : ℝ) * stepSize P O G₀ α K R ξ t m * gradProxySq P O G₀ α K R ξ t m :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (mul_nonneg (by positivity)
      (stepSize_pos P O hG₀ hα K R ξ t m).le) (gradProxySq_nonneg P O G₀ α K R ξ t m)
  linarith

private theorem sqrt_add_partialSum_sub_le (n : ℕ) (a₀ : ℝ) (ha₀ : 0 < a₀) (f : ℕ → ℝ)
    (hf : ∀ i < n, 0 ≤ f i) :
    Real.sqrt (a₀ + ∑ i ∈ Finset.range n, f i) - Real.sqrt a₀ ≤
      ∑ i ∈ Finset.range n, f i / Real.sqrt (a₀ + ∑ j ∈ Finset.range i, f j) := by
  let g : ℕ → ℝ := fun k ↦ a₀ + ∑ j ∈ Finset.range k, f j
  have hg_pos : ∀ k ≤ n, 0 < g k := fun k hk ↦ by
    have hsum : 0 ≤ ∑ j ∈ Finset.range k, f j :=
      Finset.sum_nonneg fun j hj ↦ hf j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)
    dsimp [g]; linarith
  have htele : Real.sqrt (g n) - Real.sqrt a₀ =
      ∑ i ∈ Finset.range n, (Real.sqrt (g (i + 1)) - Real.sqrt (g i)) := by
    rw [show a₀ = g 0 by simp [g], ← Finset.sum_range_sub (fun k ↦ Real.sqrt (g k)) n]
  rw [htele]; refine Finset.sum_le_sum fun i hi ↦ ?_; rw [Finset.mem_range] at hi
  have hgi_pos := hg_pos i hi.le
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hgi_pos), show g (i + 1) = g i + f i by
    dsimp [g]; rw [Finset.sum_range_succ]; ring]
  have hmul : (Real.sqrt (g i + f i) - Real.sqrt (g i)) * Real.sqrt (g i) =
      Real.sqrt (g i * (g i + f i)) - g i := by
    rw [sub_mul, Real.mul_self_sqrt hgi_pos.le, Real.sqrt_mul hgi_pos.le, mul_comm]
  have hsq : Real.sqrt (g i * (g i + f i)) ≤ g i + f i :=
    (Real.sqrt_le_sqrt (by have hfi := hf i hi; nlinarith)).trans_eq
      (Real.sqrt_mul_self (by have hfi := hf i hi; linarith))
  linarith

private theorem sum_div_stepSize_le_termA (hG₀ : 0 < G₀) (hα : 0 < α) :
    ∑ m : Fin M, P.domRadius ^ 2 / stepSize P O G₀ α K R ξ T m ≤
      (M : ℝ) * P.domRadius * G₀ / α + termA P O G₀ α K R T ξ := by
  have hper_m : ∀ m : Fin M, P.domRadius ^ 2 / stepSize P O G₀ α K R ξ T m ≤
      P.domRadius * G₀ / α + ∑ t ∈ Finset.range T,
        (1 / α ^ 2) * stepSize P O G₀ α K R ξ t m * gradProxySq P O G₀ α K R ξ t m := fun m ↦ by
    have hsqrt := sqrt_add_partialSum_sub_le T (G₀ ^ 2) (by positivity)
      (fun t ↦ gradProxySq P O G₀ α K R ξ t m) (fun t _ ↦ gradProxySq_nonneg P O G₀ α K R ξ t m)
    rw [Real.sqrt_sq hG₀.le] at hsqrt
    have hmul := mul_le_mul_of_nonneg_left hsqrt (div_nonneg P.domRadius_pos.le hα.le)
    have hlhs : (P.domRadius / α) * (P.domRadius * α / stepSize P O G₀ α K R ξ T m - G₀) =
        P.domRadius ^ 2 / stepSize P O G₀ α K R ξ T m - P.domRadius * G₀ / α := by
      have hα_ne := hα.ne'; field_simp
    rw [sqrt_add_sum_gradProxySq_eq hG₀ hα T m] at hmul
    rw [hlhs, ← sum_inv_alpha_sq_stepSize_gradProxySq hG₀ hα T m] at hmul; linarith
  exact (Finset.sum_le_sum fun m _ ↦ hper_m m).trans_eq (by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, termA_def, Finset.sum_comm]; ring)

/-- Bound `termII ≤ 5 M D G₀ / α + 4 termA` without extra diameter assumptions. -/
theorem termII_le_termA (hG₀ : 0 < G₀) (hα : 0 < α) (hM : 0 < M) (hT : 0 < T)
    {z : WithLp 2 (X × Y)} (hz : z ∈ P.domZ) :
    termII P O G₀ α K R T ξ z ≤
      5 * (M : ℝ) * P.domRadius * G₀ / α + 4 * termA P O G₀ α K R T ξ := by
  have hII := termII_le (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
    (T := T) (M := M) (ξ := ξ) hG₀ hα hM hT hz
  have h0 := sum_div_stepSize_zero (P := P) (O := O) (K := K) (R := R) (ξ := ξ) (M := M) hG₀ hα
  have hT_le := sum_div_stepSize_le_termA (P := P) (O := O) (G₀ := G₀) (α := α)
    (K := K) (R := R) (T := T) (M := M) (ξ := ξ) hG₀ hα
  have hsum : ∑ m : Fin M, (P.domRadius ^ 2 / stepSize P O G₀ α K R ξ 0 m +
      4 * P.domRadius ^ 2 / stepSize P O G₀ α K R ξ T m) =
      ∑ m : Fin M, P.domRadius ^ 2 / stepSize P O G₀ α K R ξ 0 m +
        4 * ∑ m : Fin M, P.domRadius ^ 2 / stepSize P O G₀ α K R ξ T m := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun m _ ↦ by ring)
  have h5 : (M : ℝ) * P.domRadius * G₀ / α +
      4 * ((M : ℝ) * P.domRadius * G₀ / α + termA P O G₀ α K R T ξ) =
      5 * (M : ℝ) * P.domRadius * G₀ / α + 4 * termA P O G₀ α K R T ξ := by ring
  linarith

/-- Diameter-bound variant `termII ≤ 2 M D G₀ / α + termA`. -/
theorem termII_le_termA_of_diam (hG₀ : 0 < G₀) (hα : 0 < α) (hM : 0 < M) (hT : 0 < T)
    (hdiam : ∀ z ∈ P.domZ, ∀ w ∈ P.domZ, (1 / 2 : ℝ) * ‖z - w‖ ^ 2 ≤ P.domRadius ^ 2)
    {z : WithLp 2 (X × Y)} (hz : z ∈ P.domZ) :
    termII P O G₀ α K R T ξ z ≤
      2 * (M : ℝ) * P.domRadius * G₀ / α + termA P O G₀ α K R T ξ := by
  have hII := termII_le_of_diam (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
    (T := T) (M := M) (ξ := ξ) hG₀ hα hM hT hdiam hz
  have h0 := sum_div_stepSize_zero (P := P) (O := O) (K := K) (R := R) (ξ := ξ) (M := M) hG₀ hα
  have hT_le := sum_div_stepSize_le_termA (P := P) (O := O) (G₀ := G₀) (α := α)
    (K := K) (R := R) (T := T) (M := M) (ξ := ξ) hG₀ hα
  rw [Finset.sum_add_distrib, h0] at hII
  have h2 : (M : ℝ) * P.domRadius * G₀ / α +
      ((M : ℝ) * P.domRadius * G₀ / α + termA P O G₀ α K R T ξ) =
      2 * (M : ℝ) * P.domRadius * G₀ / α + termA P O G₀ α K R T ξ := by ring
  linarith

/-- Pathwise cumulative-gradient bound on `termA`. -/
theorem termA_le (hG₀ : 0 < G₀) (hα : 0 < α) {G : ℝ} (hG : 0 < G)
    (hGrad : ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R ξ t m‖ ≤ G ∧ ‖extGrad P O G₀ α K R ξ t m‖ ≤ G) :
    termA P O G₀ α K R T ξ ≤
      8 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α +
        (3 * P.domRadius / α) * ∑ m : Fin M, Real.sqrt (∑ t ∈ Finset.range T,
          (‖extGrad P O G₀ α K R ξ t m‖ ^ 2 + ‖midGrad P O G₀ α K R ξ t m‖ ^ 2)) := by
  have hG₀_le := le_guessRatio_mul_self (G := G) (G₀ := G₀) hG
  have hG_le := self_le_guessRatio_mul hG hG₀
  have hper_m : ∀ m : Fin M, ∑ t ∈ Finset.range T,
        (1 / α ^ 2) * stepSize P O G₀ α K R ξ t m * gradProxySq P O G₀ α K R ξ t m ≤
      8 * guessRatio G G₀ * G * P.domRadius / α +
        (3 * P.domRadius / α) * Real.sqrt (∑ t ∈ Finset.range T,
          (‖extGrad P O G₀ α K R ξ t m‖ ^ 2 + ‖midGrad P O G₀ α K R ξ t m‖ ^ 2)) := fun m ↦ by
    have hsqrt_sum := sum_div_sqrt_add_lagged_partialSum_le T (G₀ ^ 2) (G ^ 2) (by positivity)
      (by positivity) (fun t ↦ gradProxySq P O G₀ α K R ξ t m)
      (fun t _ ↦ gradProxySq_nonneg P O G₀ α K R ξ t m)
      (fun t ht ↦ gradProxySq_le_sq hG₀ hα (hGrad t ht m).1 (hGrad t ht m).2)
    rw [Real.sqrt_sq hG₀.le, Real.sqrt_sq hG.le] at hsqrt_sum
    have h2G := two_sq_div_le_guessRatio_mul hG.le G₀
    have hsum_sub : ∑ t ∈ Finset.range (T - 1), gradProxySq P O G₀ α K R ξ t m ≤
        ∑ t ∈ Finset.range T,
          (‖extGrad P O G₀ α K R ξ t m‖ ^ 2 + ‖midGrad P O G₀ α K R ξ t m‖ ^ 2) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le T 1))
        fun t _ _ ↦ gradProxySq_nonneg P O G₀ α K R ξ t m).trans
        (Finset.sum_le_sum fun t _ ↦ gradProxySq_le_add_norm_sq hG₀ hα t m)
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T,
        (‖extGrad P O G₀ α K R ξ t m‖ ^ 2 + ‖midGrad P O G₀ α K R ξ t m‖ ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hsqrt_tail : Real.sqrt (G₀ ^ 2 +
        ∑ t ∈ Finset.range (T - 1), gradProxySq P O G₀ α K R ξ t m) ≤ G₀ + Real.sqrt
        (∑ t ∈ Finset.range T, (‖extGrad P O G₀ α K R ξ t m‖ ^ 2 +
          ‖midGrad P O G₀ α K R ξ t m‖ ^ 2)) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        rw [add_sq, Real.sq_sqrt hsum_nn]
        nlinarith [mul_nonneg hG₀.le (Real.sqrt_nonneg (∑ t ∈ Finset.range T,
          (‖extGrad P O G₀ α K R ξ t m‖ ^ 2 + ‖midGrad P O G₀ α K R ξ t m‖ ^ 2)))]⟩
    have hLsum : ∑ t ∈ Finset.range T, gradProxySq P O G₀ α K R ξ t m /
          Real.sqrt (G₀ ^ 2 + ∑ j ∈ Finset.range t, gradProxySq P O G₀ α K R ξ j m) ≤
        8 * guessRatio G G₀ * G + 3 * Real.sqrt (∑ t ∈ Finset.range T,
          (‖extGrad P O G₀ α K R ξ t m‖ ^ 2 + ‖midGrad P O G₀ α K R ξ t m‖ ^ 2)) := by linarith
    rw [sum_inv_alpha_sq_stepSize_gradProxySq hG₀ hα T m]
    exact (mul_le_mul_of_nonneg_left hLsum
      (div_nonneg P.domRadius_pos.le hα.le)).trans_eq (by ring)
  rw [termA_def, Finset.sum_comm]
  exact (Finset.sum_le_sum fun m _ ↦ hper_m m).trans_eq (by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]; ring)

/-- Smooth pathwise upper bound on `termIV` valid for every `L ≥ 0` under `P.IsSmooth L`, using
the sign-repaired noise sum `repairedSmoothNoiseTerm`. -/
theorem termIV_smooth_le (hG₀ : 0 < G₀) (hα : 0 < α) (hsm : P.IsSmooth L) :
    termIV P O G₀ α K R T ξ ≤
      repairedSmoothNoiseTerm P O G₀ α K R T ξ +
        termCHead P O G₀ α K R L T ξ + termCTail P O G₀ α K R L T ξ := by
  rw [ConvexConcaveProblem.isSmooth_iff] at hsm; have hL := hsm.1
  have hpt : ∀ t m,
      ‖extGrad P O G₀ α K R ξ t m - midGrad P O G₀ α K R ξ t m‖ *
        ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ≤
      ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ *
        ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ +
      (5 * L / 2) * stepSize P O G₀ α K R ξ t m ^ 2 * gradProxySq P O G₀ α K R ξ t m := by
    intro t m
    have hgrad_diff : extGrad P O G₀ α K R ξ t m - midGrad P O G₀ α K R ξ t m =
        smoothDualNoiseDiff P O G₀ α K R ξ t m +
          (P.gradOp (midIter P O G₀ α K R ξ t m) - P.gradOp (syncAnchor P O G₀ α K R ξ t m)) := by
      rw [smoothDualNoiseDiff_def]; abel
    have htri := norm_add_le (smoothDualNoiseDiff P O G₀ α K R ξ t m)
      (P.gradOp (midIter P O G₀ α K R ξ t m) - P.gradOp (syncAnchor P O G₀ α K R ξ t m))
    have hlip := hsm.2 _ (midIter_mem_domZ P O G₀ α K R ξ t m) _
      (syncAnchor_mem_domZ P O hG₀ hα K R ξ t m)
    set d₁ := ‖midIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖
    set d₂ := ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖
    set nz := ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖
    have hnorm : ‖extGrad P O G₀ α K R ξ t m - midGrad P O G₀ α K R ξ t m‖ ≤ nz + L * d₁ := by
      rw [hgrad_diff]; linarith
    have hmul : ‖extGrad P O G₀ α K R ξ t m - midGrad P O G₀ α K R ξ t m‖ * d₂ ≤
        nz * d₂ + L * d₁ * d₂ :=
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans_eq (by ring)
    have ham : L * d₁ * d₂ ≤ (L / 2) * (d₁ ^ 2 + d₂ ^ 2) := by
      have hsq : 0 ≤ (L / 2) * (d₁ - d₂) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      linarith
    have hprox : (L / 2) * (d₁ ^ 2 + d₂ ^ 2) =
        (5 * L / 2) * stepSize P O G₀ α K R ξ t m ^ 2 * gradProxySq P O G₀ α K R ξ t m := by
      have hη_ne := (stepSize_pos P O hG₀ hα K R ξ t m).ne'
      dsimp [d₁, d₂]; rw [gradProxySq_def]; field_simp
    linarith
  have hsum : termIV P O G₀ α K R T ξ ≤ repairedSmoothNoiseTerm P O G₀ α K R T ξ +
      ∑ t ∈ Finset.range T, ∑ m : Fin M,
        (5 * L / 2) * stepSize P O G₀ α K R ξ t m ^ 2 * gradProxySq P O G₀ α K R ξ t m := by
    rw [termIV_def, repairedSmoothNoiseTerm_def, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ ↦
      (Finset.sum_le_sum fun m _ ↦ hpt t m).trans_eq Finset.sum_add_distrib
  refine hsum.trans_eq ?_
  rw [add_assoc, termCHead_def, termCTail_def, ← Finset.sum_add_distrib, Finset.sum_comm]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun m _ ↦
    (Finset.sum_range_add_sum_Ico _ (stopTime_le (fun t ↦ stepSize P O G₀ α K R ξ t m) L T)).symm)

/-- Counterexample showing that the un-repaired `smoothNoiseTerm` (with `+` instead of `-` in
`smoothDualNoise`) fails the smooth `termIV` upper bound even when `P.IsSmooth 0`. -/
theorem not_termIV_le_smoothNoiseTerm :
    ¬ ∀ (P : ConvexConcaveProblem ℝ ℝ) (O : StochasticGradientOracle P Bool)
        (G₀ α L : ℝ) (K R M T : ℕ) (ξ : ℕ × Fin M × Bool → Bool),
        0 < G₀ → 0 < α → P.IsSmooth L →
          termIV P O G₀ α K R T ξ ≤
            smoothNoiseTerm P O G₀ α K R T ξ +
              termCHead P O G₀ α K R L T ξ + termCTail P O G₀ α K R L T ξ := by
  intro h; let P := erratumBoxProblem; let O := erratumBoolOracle 1
  let ξ : ℕ × Fin 1 × Bool → Bool := fun q ↦ q.2.2
  have hle := h P O 1 1 0 1 1 1 1 ξ one_pos one_pos (erratumBoxProblem_isSmooth 0 le_rfl)
  obtain ⟨_, hmidI, hendI⟩ := erratumUnitStep_iterates
  have hIV : termIV P O 1 1 1 1 1 ξ = 4 := by
    rw [termIV_def, Finset.sum_range_one, Fin.sum_univ_one]
    have hdiff_g : extGrad P O 1 1 1 1 ξ 0 0 - midGrad P O 1 1 1 1 ξ 0 0 =
        WithLp.toLp 2 (2, 0) := by
      simp only [extGrad_def, midGrad_def, O, erratumBoolOracle, ξ]
      apply lp_pair_ext <;> simp; norm_num
    have hdiff_i : midIter P O 1 1 1 1 ξ 0 0 - endIter P O 1 1 1 1 ξ 0 0 =
        WithLp.toLp 2 (2, 0) := by rw [hmidI, hendI]; apply lp_pair_ext <;> simp; norm_num
    rw [hdiff_g, hdiff_i, norm_toLp_fst]; norm_num
  have hV : smoothNoiseTerm P O 1 1 1 1 1 ξ = 0 := by
    rw [smoothNoiseTerm_def, Finset.sum_range_one, Fin.sum_univ_one]
    have hdz : smoothDualNoise P O 1 1 1 1 ξ 0 0 = 0 := by
      simp only [smoothDualNoise_def, extGrad_def, midGrad_def, P, O, erratumBoxProblem,
        erratumBoolOracle, ξ, sub_zero]; apply lp_pair_ext <;> simp
    rw [hdz, norm_zero, zero_mul]
  have hC0 : termCHead P O 1 1 1 1 0 1 ξ = 0 ∧ termCTail P O 1 1 1 1 0 1 ξ = 0 := by
    simp [termCHead_def, termCTail_def]
  linarith

/-- Repaired head-term logarithmic bound for `termCHead` when `0 < L`. -/
theorem termCHead_le (hG₀ : 0 < G₀) (hα : 0 < α) {G : ℝ} (hG : 0 < G) (hL : 0 < L)
    (hGrad : ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R ξ t m‖ ≤ G ∧ ‖extGrad P O G₀ α K R ξ t m‖ ≤ G) :
    termCHead P O G₀ α K R L T ξ ≤
      (5 * α ^ 2 * P.domRadius ^ 2 * L * (M : ℝ) / 2) *
        (6 * guessRatio G G₀ ^ 2 +
          4 * Real.log (max 1 (2 * α * P.domRadius * L / G₀))) := by
  have h1γ := one_le_guessRatio hG hG₀
  have hmax_ge : 1 ≤ max 1 (2 * α * P.domRadius * L / G₀) := le_max_left _ _
  have hper_m : ∀ m : Fin M,
      ∑ t ∈ Finset.range (stopTime (fun t ↦ stepSize P O G₀ α K R ξ t m) L T),
          (5 * L / 2) * stepSize P O G₀ α K R ξ t m ^ 2 * gradProxySq P O G₀ α K R ξ t m ≤
        (5 * α ^ 2 * P.domRadius ^ 2 * L / 2) *
          (6 * guessRatio G G₀ ^ 2 +
            4 * Real.log (max 1 (2 * α * P.domRadius * L / G₀))) := fun m ↦ by
    set τ := stopTime (fun t ↦ stepSize P O G₀ α K R ξ t m) L T
    have hτ_le := stopTime_le (fun t ↦ stepSize P O G₀ α K R ξ t m) L T
    have hstep_eq : ∑ t ∈ Finset.range τ,
          (5 * L / 2) * stepSize P O G₀ α K R ξ t m ^ 2 * gradProxySq P O G₀ α K R ξ t m =
        (5 * α ^ 2 * P.domRadius ^ 2 * L / 2) * ∑ t ∈ Finset.range τ,
          gradProxySq P O G₀ α K R ξ t m /
            (G₀ ^ 2 + ∑ j ∈ Finset.range t, gradProxySq P O G₀ α K R ξ j m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hj_nn : 0 ≤ ∑ j ∈ Finset.range t, gradProxySq P O G₀ α K R ξ j m :=
        Finset.sum_nonneg fun j _ ↦ gradProxySq_nonneg P O G₀ α K R ξ j m
      rw [stepSize_eq_div_sqrt_sum, div_pow, Real.sq_sqrt (by positivity)]; ring
    have hlog_sum := sum_div_add_lagged_partialSum_le_log τ (G₀ ^ 2) (G ^ 2) (by positivity)
      (by positivity) (fun t ↦ gradProxySq P O G₀ α K R ξ t m)
      (fun t _ ↦ gradProxySq_nonneg P O G₀ α K R ξ t m)
      (fun t ht ↦ gradProxySq_le_sq hG₀ hα (hGrad t (lt_of_lt_of_le ht hτ_le) m).1
        (hGrad t (lt_of_lt_of_le ht hτ_le) m).2)
    have h4 := four_div_sq_le_guessRatio_sq hG hG₀
    have h1 : (1 : ℝ) ≤ guessRatio G G₀ ^ 2 := by nlinarith
    have hlog_tail : Real.log (1 + (∑ t ∈ Finset.range (τ - 1),
          gradProxySq P O G₀ α K R ξ t m) / G₀ ^ 2) ≤
        2 * Real.log (max 1 (2 * α * P.domRadius * L / G₀)) := by
      rcases Nat.eq_zero_or_pos τ with hτ0 | hτ_pos
      · simp [hτ0, Real.log_nonneg hmax_ge]
      · have hstep_lb := le_apply_of_lt_stopTime
          (antitone_stepSize P O hG₀ hα K R ξ m) L (Nat.sub_lt hτ_pos one_pos)
        have hη_pos := stepSize_pos P O hG₀ hα K R ξ (τ - 1) m
        have hsum_nn : 0 ≤ ∑ t ∈ Finset.range (τ - 1), gradProxySq P O G₀ α K R ξ t m :=
          Finset.sum_nonneg fun t _ ↦ gradProxySq_nonneg P O G₀ α K R ξ t m
        have heq_sq : 1 + (∑ t ∈ Finset.range (τ - 1), gradProxySq P O G₀ α K R ξ t m) / G₀ ^ 2 =
            (P.domRadius * α / (G₀ * stepSize P O G₀ α K R ξ (τ - 1) m)) ^ 2 := by
          have hss := sqrt_add_sum_gradProxySq_eq (P := P) (O := O) (K := K) (R := R) (ξ := ξ)
            hG₀ hα (τ - 1) m
          rw [show P.domRadius * α / (G₀ * stepSize P O G₀ α K R ξ (τ - 1) m) =
              (P.domRadius * α / stepSize P O G₀ α K R ξ (τ - 1) m) / G₀ by ring, ← hss,
            div_pow, Real.sq_sqrt (by positivity), add_div, div_self (pow_ne_zero 2 hG₀.ne'),
            add_comm]
        have hquot_le : P.domRadius * α / (G₀ * stepSize P O G₀ α K R ξ (τ - 1) m) ≤
            max 1 (2 * α * P.domRadius * L / G₀) :=
          (div_le_div_of_nonneg_left (mul_nonneg P.domRadius_pos.le hα.le)
            (mul_pos hG₀ (by positivity : 0 < 1 / (2 * L)))
            (mul_le_mul_of_nonneg_left hstep_lb hG₀.le)).trans
            (le_max_right _ _ |>.trans_eq' (by field_simp))
        exact (Real.log_le_log (by positivity) (heq_sq ▸ pow_le_pow_left₀
          (div_nonneg (mul_nonneg P.domRadius_pos.le hα.le) (mul_pos hG₀ hη_pos).le)
          hquot_le 2)).trans_eq (by rw [Real.log_pow, Nat.cast_ofNat])
    rw [hstep_eq]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [termCHead_def]; exact (Finset.sum_le_sum fun m _ ↦ hper_m m).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

private lemma log_400_gt_five : (5 : ℝ) < Real.log 400 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  calc Real.exp 5 = Real.exp ((5 : ℕ) * (1 : ℝ)) := by norm_num
    _ = Real.exp 1 ^ 5 := Real.exp_nat_mul 1 5
    _ < 3 ^ 5 := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    _ < 400 := by norm_num

/-- Refutation of the un-repaired `termCHead` logarithmic formula with `α * D / (2 * G₀ * L)`:
for `D = 1`, `α = 1`, `L = 10`, `G₀ = 20`, `G = 20`, `K = 1`, `R = 1`, `M = 1`, the true
`termCHead` is nonnegative whereas `6 * γ^2 + 4 * log (1 / 400) < 0`. -/
theorem not_termCHead_le_paper_formula :
    ¬ ∀ (P : ConvexConcaveProblem ℝ ℝ) (O : StochasticGradientOracle P Bool)
        (G₀ α G L : ℝ) (K R M : ℕ) (ξ : ℕ × Fin M × Bool → Bool),
        0 < G₀ → 0 < α → 0 < G → 0 < L → 0 < K → 0 < R → 0 < M →
          P.IsSmooth L → O.IsBounded G →
            (∀ t < K * R, ∀ m : Fin M,
              ‖midGrad P O G₀ α K R ξ t m‖ ≤ G ∧ ‖extGrad P O G₀ α K R ξ t m‖ ≤ G) →
            termCHead P O G₀ α K R L (K * R) ξ ≤
              (5 * α ^ 2 * P.domRadius ^ 2 * L * (M : ℝ) / 2) *
                (6 * guessRatio G G₀ ^ 2 +
                  4 * Real.log (α * P.domRadius / (2 * G₀ * L))) := by
  intro h; let ξ : ℕ × Fin 1 × Bool → Bool := fun q ↦ q.2.2
  have hGrad : ∀ t < 1 * 1, ∀ m : Fin 1,
      ‖midGrad erratumBoxProblem (erratumBoolOracle 20) 20 1 1 1 ξ t m‖ ≤ 20 ∧
      ‖extGrad erratumBoxProblem (erratumBoolOracle 20) 20 1 1 1 ξ t m‖ ≤ 20 := fun _ _ _ ↦
    ⟨by rw [midGrad_def]; exact erratumBoolOracle_eval_norm_le (by norm_num) _ _,
      by rw [extGrad_def]; exact erratumBoolOracle_eval_norm_le (by norm_num) _ _⟩
  have hle := h erratumBoxProblem (erratumBoolOracle 20) 20 1 20 10 1 1 1 ξ
    (by norm_num) one_pos (by norm_num) (by norm_num) one_pos one_pos one_pos
    (erratumBoxProblem_isSmooth 10 (by norm_num))
    (erratumBoolOracle_isBounded (by norm_num)) hGrad
  have hlhs_nn :
      0 ≤ termCHead erratumBoxProblem (erratumBoolOracle 20) 20 1 1 1 10 (1 * 1) ξ := by
    rw [termCHead_def]; exact Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun t _ ↦
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
        (gradProxySq_nonneg erratumBoxProblem (erratumBoolOracle 20) 20 1 1 1 ξ t m)
  have hrhs_lt : (5 * (1 : ℝ) ^ 2 * erratumBoxProblem.domRadius ^ 2 * 10 * ((1 : ℕ) : ℝ) / 2) *
      (6 * guessRatio (20 : ℝ) 20 ^ 2 +
        4 * Real.log (1 * erratumBoxProblem.domRadius / (2 * 20 * 10))) < 0 := by
    have hD : erratumBoxProblem.domRadius = 1 := rfl
    have hγ : guessRatio (20 : ℝ) 20 = 1 := by simp [guessRatio_def]
    have hlog_inv : Real.log ((1 : ℝ) * 1 / (2 * 20 * 10)) = -Real.log 400 := by
      rw [show (1 : ℝ) * 1 / (2 * 20 * 10) = (400 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hD, hγ, hlog_inv]; linarith [log_400_gt_five]
  exact absurd (hlhs_nn.trans hle) (not_le_of_gt hrhs_lt)

/-- Head bound `termAHead ≤ M * (5 γ G D / α + 6 L D²)` for `0 < L`. -/
theorem termAHead_le (hG₀ : 0 < G₀) (hα : 0 < α) {G : ℝ} (hG : 0 < G) (hL : 0 < L)
    (hGrad : ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R ξ t m‖ ≤ G ∧ ‖extGrad P O G₀ α K R ξ t m‖ ≤ G) :
    termAHead P O G₀ α K R L T ξ ≤
      (M : ℝ) * (5 * guessRatio G G₀ * G * P.domRadius / α + 6 * L * P.domRadius ^ 2) := by
  have hγ_nn : 0 ≤ guessRatio G G₀ := (one_le_guessRatio hG hG₀).trans' zero_le_one
  have hG_le := self_le_guessRatio_mul hG hG₀; have hD_nn := P.domRadius_pos.le
  have hper_m : ∀ m : Fin M,
      ∑ t ∈ Finset.range (stopTime (fun t ↦ stepSize P O G₀ α K R ξ t m) L T),
          (1 / α ^ 2) * stepSize P O G₀ α K R ξ t m * gradProxySq P O G₀ α K R ξ t m ≤
        5 * guessRatio G G₀ * G * P.domRadius / α + 6 * L * P.domRadius ^ 2 := fun m ↦ by
    set τ := stopTime (fun t ↦ stepSize P O G₀ α K R ξ t m) L T
    have hτ_le := stopTime_le (fun t ↦ stepSize P O G₀ α K R ξ t m) L T
    rcases Nat.eq_zero_or_pos τ with hτ0 | hτ_pos
    · simp only [hτ0, Finset.range_zero, Finset.sum_empty]; positivity
    · have hsqrt_sum := sum_div_sqrt_add_lagged_partialSum_le τ (G₀ ^ 2) (G ^ 2) (by positivity)
        (by positivity) (fun t ↦ gradProxySq P O G₀ α K R ξ t m)
        (fun t _ ↦ gradProxySq_nonneg P O G₀ α K R ξ t m)
        (fun t ht ↦ gradProxySq_le_sq hG₀ hα (hGrad t (lt_of_lt_of_le ht hτ_le) m).1
          (hGrad t (lt_of_lt_of_le ht hτ_le) m).2)
      rw [Real.sqrt_sq hG₀.le, Real.sqrt_sq hG.le] at hsqrt_sum
      have h2G := two_sq_div_le_guessRatio_mul hG.le G₀
      have hstep_lb := le_apply_of_lt_stopTime
        (antitone_stepSize P O hG₀ hα K R ξ m) L (Nat.sub_lt hτ_pos one_pos)
      have hsqrt_le : Real.sqrt (G₀ ^ 2 +
          ∑ t ∈ Finset.range (τ - 1), gradProxySq P O G₀ α K R ξ t m) ≤
          2 * α * L * P.domRadius := by
        rw [sqrt_add_sum_gradProxySq_eq hG₀ hα (τ - 1) m]
        have hL_ne := hL.ne'
        exact (div_le_div_of_nonneg_left (mul_nonneg hD_nn hα.le)
          (by positivity : 0 < 1 / (2 * L)) hstep_lb).trans_eq (by field_simp)
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith : ∑ t ∈ Finset.range τ, gradProxySq P O G₀ α K R ξ t m /
            Real.sqrt (G₀ ^ 2 + ∑ j ∈ Finset.range t, gradProxySq P O G₀ α K R ξ j m) ≤
          5 * guessRatio G G₀ * G + 6 * α * L * P.domRadius) (div_nonneg hD_nn hα.le)
      rw [sum_inv_alpha_sq_stepSize_gradProxySq hG₀ hα τ m]
      have hα_ne := hα.ne'; exact hmul.trans_eq (by field_simp)
  rw [termAHead_def]; exact (Finset.sum_le_sum fun m _ ↦ hper_m m).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

/-- General tail cancellation `c * termATail + termCTail - termBTail ≤ 0` when `0 < L`, `0 < α`,
and `c / α ^ 2 ≤ 5 / 4`. -/
theorem mul_termATail_add_termCTail_sub_termBTail_nonpos (hG₀ : 0 < G₀) (hα : 0 < α)
    (hL : 0 < L) {c : ℝ} (hc : c / α ^ 2 ≤ 5 / 4) :
    c * termATail P O G₀ α K R L T ξ + termCTail P O G₀ α K R L T ξ -
      termBTail P O G₀ α K R L T ξ ≤ 0 := by
  rw [termATail_def, termCTail_def, termBTail_def, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_nonpos fun m _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonpos fun t ht ↦ ?_; rw [Finset.mem_Ico] at ht
  have hη_lt := apply_lt_of_stopTime_le (antitone_stepSize P O hG₀ hα K R ξ m) L ht.1 ht.2
  have h5L : (5 * L / 2) * stepSize P O G₀ α K R ξ t m ≤ 5 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hη_lt.le (by positivity : 0 ≤ 5 * L / 2)
    have hL_ne := hL.ne'; exact h1.trans_eq (by field_simp; ring)
  have hcoeff : c * (1 / α ^ 2) + (5 * L / 2) * stepSize P O G₀ α K R ξ t m - 5 / 2 ≤ 0 := by
    rw [show c * (1 / α ^ 2) = c / α ^ 2 by ring]; linarith
  exact (mul_nonpos_of_nonpos_of_nonneg hcoeff (mul_nonneg
    (stepSize_pos P O hG₀ hα K R ξ t m).le (gradProxySq_nonneg P O G₀ α K R ξ t m))).trans_eq'
    (by ring)

/-- Nonpositivity of `termCTail - termBTail` whenever `0 < L`, `0 < G₀`, `0 < α`. -/
theorem termCTail_sub_termBTail_nonpos (hG₀ : 0 < G₀) (hα : 0 < α) (hL : 0 < L) :
    termCTail P O G₀ α K R L T ξ - termBTail P O G₀ α K R L T ξ ≤ 0 := by
  simpa using mul_termATail_add_termCTail_sub_termBTail_nonpos (P := P) (O := O) (ξ := ξ)
    hG₀ hα hL (c := 0) (by norm_num)

/-- Tail cancellation `termATail + termCTail - termBTail ≤ 0` for `0 < L` and `1 ≤ α`. -/
theorem termATail_add_termCTail_sub_termBTail_nonpos (hG₀ : 0 < G₀) (hα : 1 ≤ α)
    (hL : 0 < L) :
    termATail P O G₀ α K R L T ξ + termCTail P O G₀ α K R L T ξ -
      termBTail P O G₀ α K R L T ξ ≤ 0 := by
  have hα_pos : 0 < α := lt_of_lt_of_le one_pos hα; have hsq : 1 ≤ α ^ 2 := by nlinarith
  simpa using mul_termATail_add_termCTail_sub_termBTail_nonpos (P := P) (O := O) (ξ := ξ)
    hG₀ hα_pos hL (c := 1) (((div_le_one (by positivity)).mpr hsq).trans (by norm_num))

/-- Tail cancellation `4 * termATail + termCTail - termBTail ≤ 0` for `0 < L` and `2 ≤ α`. -/
theorem four_mul_termATail_add_termCTail_sub_termBTail_nonpos (hG₀ : 0 < G₀) (hα : 2 ≤ α)
    (hL : 0 < L) :
    4 * termATail P O G₀ α K R L T ξ + termCTail P O G₀ α K R L T ξ -
      termBTail P O G₀ α K R L T ξ ≤ 0 := by
  have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) hα; have hsq : 4 ≤ α ^ 2 := by nlinarith
  exact mul_termATail_add_termCTail_sub_termBTail_nonpos hG₀ hα_pos hL
    (((div_le_one (by positivity)).mpr hsq).trans (by norm_num))

private theorem termIII_add_termIV_smooth_pos_le (hG₀ : 0 < G₀) (hα : 0 < α) {G : ℝ}
    (hG : 0 < G) (hL : 0 < L) (hsm : P.IsSmooth L)
    (hGrad : ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R ξ t m‖ ≤ G ∧ ‖extGrad P O G₀ α K R ξ t m‖ ≤ G) :
    termIII P O G₀ α K R T ξ + termIV P O G₀ α K R T ξ ≤
      (5 * α ^ 2 * P.domRadius ^ 2 * L * (M : ℝ) / 2) *
        (6 * guessRatio G G₀ ^ 2 + 4 * Real.log (max 1 (2 * α * P.domRadius * L / G₀))) +
        repairedSmoothNoiseTerm P O G₀ α K R T ξ +
        (termCTail P O G₀ α K R L T ξ - termBTail P O G₀ α K R L T ξ) := by
  have hIII := termIII_le_neg_termBTail (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
    (L := L) (T := T) (M := M) (ξ := ξ) hG₀ hα
  have hIV := termIV_smooth_le (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
    (L := L) (T := T) (M := M) (ξ := ξ) hG₀ hα hsm
  have hC := termCHead_le hG₀ hα hG hL hGrad
  linarith

/-- Deterministic pathwise convergence bound for `LocalAdaSEG` in the smooth setting, valid for
every smoothness constant `L ≥ 0`. -/
theorem dualGap_localAdaSEGHorizon_smooth_pathwise (hG₀ : 0 < G₀) (hα : 0 < α) {G : ℝ}
    (hG : 0 < G) (hT : 0 < T) (hM : 0 < M) (hsm : P.IsSmooth L)
    (hGrad : ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R ξ t m‖ ≤ G ∧ ‖extGrad P O G₀ α K R ξ t m‖ ≤ G) :
    (T * M : ℝ) * P.dualGap (localAdaSEGHorizon P O G₀ α K R T ξ) ≤
      (∑ t ∈ Finset.range T, ∑ m : Fin M,
        inner ℝ (midIter P O G₀ α K R ξ t m) (gradNoise P O G₀ α K R ξ t m)) +
        Real.sqrt 2 * P.domRadius *
          ‖∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R ξ t m‖ +
        37 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α +
        (12 * P.domRadius / α) * ∑ m : Fin M, Real.sqrt (∑ t ∈ Finset.range T,
          (‖extGrad P O G₀ α K R ξ t m‖ ^ 2 + ‖midGrad P O G₀ α K R ξ t m‖ ^ 2)) +
        (5 * α ^ 2 * P.domRadius ^ 2 * L * (M : ℝ) / 2) *
          (6 * guessRatio G G₀ ^ 2 + 4 * Real.log (max 1 (2 * α * P.domRadius * L / G₀))) +
        repairedSmoothNoiseTerm P O G₀ α K R T ξ := by
  have hG₀_le := le_guessRatio_mul_self (G := G) (G₀ := G₀) hG
  set V := ∑ m : Fin M, Real.sqrt (∑ t ∈ Finset.range T,
    (‖extGrad P O G₀ α K R ξ t m‖ ^ 2 + ‖midGrad P O G₀ α K R ξ t m‖ ^ 2))
  set C := (5 * α ^ 2 * P.domRadius ^ 2 * L * (M : ℝ) / 2) *
    (6 * guessRatio G G₀ ^ 2 + 4 * Real.log (max 1 (2 * α * P.domRadius * L / G₀))) +
    repairedSmoothNoiseTerm P O G₀ α K R T ξ
  refine (dualGap_localAdaSEGHorizon_le_of_step1 (P := P) (O := O) (G₀ := G₀) (α := α)
    (K := K) (R := R) (T := T) (M := M) (ξ := ξ) hG₀ hα hT hM
    (37 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α +
      (12 * P.domRadius / α) * V + C) ?_).trans_eq (by ring)
  intro z hz
  have hII := termII_le_termA (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
    (T := T) (M := M) (ξ := ξ) hG₀ hα hM hT hz
  have hA' : termA P O G₀ α K R T ξ ≤
      8 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α + (3 * P.domRadius / α) * V :=
    termA_le hG₀ hα hG hGrad
  have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M; have hD_nn := P.domRadius_pos.le
  have h0_le : 5 * (M : ℝ) * P.domRadius * G₀ / α ≤
      5 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α := by
    rw [show 5 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α =
      5 * (M : ℝ) * P.domRadius * (guessRatio G G₀ * G) / α by ring]; gcongr
  have harith : 5 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α +
      4 * (8 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α + (3 * P.domRadius / α) * V) =
      37 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α + (12 * P.domRadius / α) * V := by ring
  have hsm_nn : 0 ≤ L := ((ConvexConcaveProblem.isSmooth_iff P L).mp hsm).1
  have hIII_IV : termIII P O G₀ α K R T ξ + termIV P O G₀ α K R T ξ ≤ C := by
    rcases eq_or_lt_of_le hsm_nn with hL0 | hL_pos
    · have hIII := termIII_nonpos (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
        (T := T) (M := M) (ξ := ξ) hG₀ hα
      have hIV := termIV_smooth_le (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
        (L := L) (T := T) (M := M) (ξ := ξ) hG₀ hα hsm
      subst hL0; simp only [termCHead_def, termCTail_def, mul_zero, zero_div, zero_mul,
        Finset.sum_const_zero, add_zero] at hIV
      dsimp [C]; linarith
    · have hbase := termIII_add_termIV_smooth_pos_le hG₀ hα hG hL_pos hsm hGrad
      have htail := termCTail_sub_termBTail_nonpos (P := P) (O := O) (G₀ := G₀) (α := α)
        (K := K) (R := R) (L := L) (T := T) (M := M) (ξ := ξ) hG₀ hα hL_pos
      dsimp [C]; linarith
  linarith

private theorem dualGap_smooth_noV_core (hG₀ : 0 < G₀) (hα : 0 < α) {G : ℝ} (hG : 0 < G)
    (hL : 0 < L) (hT : 0 < T) (hM : 0 < M) (hsm : P.IsSmooth L)
    (hGrad : ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R ξ t m‖ ≤ G ∧ ‖extGrad P O G₀ α K R ξ t m‖ ≤ G)
    {c₀ c₁ : ℝ} (hII_A : ∀ z ∈ P.domZ, termII P O G₀ α K R T ξ z ≤
      c₀ * (M : ℝ) * P.domRadius * G₀ / α + c₁ * termA P O G₀ α K R T ξ)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (htail : c₁ * termATail P O G₀ α K R L T ξ + termCTail P O G₀ α K R L T ξ -
      termBTail P O G₀ α K R L T ξ ≤ 0) :
    (T * M : ℝ) * P.dualGap (localAdaSEGHorizon P O G₀ α K R T ξ) ≤
      (∑ t ∈ Finset.range T, ∑ m : Fin M,
        inner ℝ (midIter P O G₀ α K R ξ t m) (gradNoise P O G₀ α K R ξ t m)) +
        Real.sqrt 2 * P.domRadius *
          ‖∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R ξ t m‖ +
        (c₀ + 5 * c₁) * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α +
        (6 * c₁) * L * P.domRadius ^ 2 * (M : ℝ) +
        (5 * α ^ 2 * P.domRadius ^ 2 * L * (M : ℝ) / 2) *
          (6 * guessRatio G G₀ ^ 2 + 4 * Real.log (max 1 (2 * α * P.domRadius * L / G₀))) +
        repairedSmoothNoiseTerm P O G₀ α K R T ξ := by
  have hG₀_le := le_guessRatio_mul_self (G := G) (G₀ := G₀) hG
  set C := (5 * α ^ 2 * P.domRadius ^ 2 * L * (M : ℝ) / 2) *
    (6 * guessRatio G G₀ ^ 2 + 4 * Real.log (max 1 (2 * α * P.domRadius * L / G₀))) +
    repairedSmoothNoiseTerm P O G₀ α K R T ξ
  refine (dualGap_localAdaSEGHorizon_le_of_step1 (P := P) (O := O) (G₀ := G₀) (α := α)
    (K := K) (R := R) (T := T) (M := M) (ξ := ξ) hG₀ hα hT hM
    ((c₀ + 5 * c₁) * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α +
      (6 * c₁) * L * P.domRadius ^ 2 * (M : ℝ) + C) ?_).trans_eq (by ring)
  intro z hz
  have hII := hII_A z hz
  have hsplitA : c₁ * termA P O G₀ α K R T ξ =
      c₁ * termAHead P O G₀ α K R L T ξ + c₁ * termATail P O G₀ α K R L T ξ := by
    rw [← termAHead_add_termATail (L := L), mul_add]
  have hAHead := mul_le_mul_of_nonneg_left (termAHead_le hG₀ hα hG hL hGrad) hc₁
  have hbase := termIII_add_termIV_smooth_pos_le hG₀ hα hG hL hsm hGrad
  have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M; have hD_nn := P.domRadius_pos.le
  have h0_le : c₀ * (M : ℝ) * P.domRadius * G₀ / α ≤
      c₀ * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α := by
    rw [show c₀ * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α =
      c₀ * (M : ℝ) * P.domRadius * (guessRatio G G₀ * G) / α by ring]; gcongr
  have harith : c₀ * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α +
      c₁ * ((M : ℝ) * (5 * guessRatio G G₀ * G * P.domRadius / α + 6 * L * P.domRadius ^ 2)) =
      (c₀ + 5 * c₁) * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α +
        (6 * c₁) * L * P.domRadius ^ 2 * (M : ℝ) := by ring
  dsimp [C]; linarith

/-- Deterministic pathwise convergence bound for `LocalAdaSEG` in the smooth regime without
cumulative-gradient dependence, valid for `0 < L` and `2 ≤ α`. -/
theorem dualGap_localAdaSEGHorizon_smooth_noV_pathwise (hG₀ : 0 < G₀) (hα : 2 ≤ α) {G : ℝ}
    (hG : 0 < G) (hL : 0 < L) (hT : 0 < T) (hM : 0 < M) (hsm : P.IsSmooth L)
    (hGrad : ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R ξ t m‖ ≤ G ∧ ‖extGrad P O G₀ α K R ξ t m‖ ≤ G) :
    (T * M : ℝ) * P.dualGap (localAdaSEGHorizon P O G₀ α K R T ξ) ≤
      (∑ t ∈ Finset.range T, ∑ m : Fin M,
        inner ℝ (midIter P O G₀ α K R ξ t m) (gradNoise P O G₀ α K R ξ t m)) +
        Real.sqrt 2 * P.domRadius *
          ‖∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R ξ t m‖ +
        25 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α +
        24 * L * P.domRadius ^ 2 * (M : ℝ) +
        (5 * α ^ 2 * P.domRadius ^ 2 * L * (M : ℝ) / 2) *
          (6 * guessRatio G G₀ ^ 2 + 4 * Real.log (max 1 (2 * α * P.domRadius * L / G₀))) +
        repairedSmoothNoiseTerm P O G₀ α K R T ξ := by
  have h := dualGap_smooth_noV_core (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
    (L := L) (T := T) (M := M) (ξ := ξ) hG₀ (lt_of_lt_of_le (by norm_num) hα) hG hL hT hM hsm
    hGrad (c₀ := 5) (c₁ := 4)
    (fun z hz ↦ termII_le_termA hG₀ (lt_of_lt_of_le (by norm_num) hα) hM hT hz)
    (by norm_num) (by norm_num) (four_mul_termATail_add_termCTail_sub_termBTail_nonpos hG₀ hα hL)
  norm_num at h; exact h

/-- Diameter-bound variant of `dualGap_localAdaSEGHorizon_smooth_noV_pathwise` valid for `0 < L`
and `1 ≤ α`. -/
theorem dualGap_localAdaSEGHorizon_smooth_noV_pathwise_of_diam (hG₀ : 0 < G₀) (hα : 1 ≤ α)
    {G : ℝ} (hG : 0 < G) (hL : 0 < L) (hT : 0 < T) (hM : 0 < M) (hsm : P.IsSmooth L)
    (hdiam : ∀ z ∈ P.domZ, ∀ w ∈ P.domZ, (1 / 2 : ℝ) * ‖z - w‖ ^ 2 ≤ P.domRadius ^ 2)
    (hGrad : ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R ξ t m‖ ≤ G ∧ ‖extGrad P O G₀ α K R ξ t m‖ ≤ G) :
    (T * M : ℝ) * P.dualGap (localAdaSEGHorizon P O G₀ α K R T ξ) ≤
      (∑ t ∈ Finset.range T, ∑ m : Fin M,
        inner ℝ (midIter P O G₀ α K R ξ t m) (gradNoise P O G₀ α K R ξ t m)) +
        Real.sqrt 2 * P.domRadius *
          ‖∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R ξ t m‖ +
        7 * (M : ℝ) * guessRatio G G₀ * G * P.domRadius / α +
        6 * L * P.domRadius ^ 2 * (M : ℝ) +
        (5 * α ^ 2 * P.domRadius ^ 2 * L * (M : ℝ) / 2) *
          (6 * guessRatio G G₀ ^ 2 + 4 * Real.log (max 1 (2 * α * P.domRadius * L / G₀))) +
        repairedSmoothNoiseTerm P O G₀ α K R T ξ := by
  have h := dualGap_smooth_noV_core (P := P) (O := O) (G₀ := G₀) (α := α) (K := K) (R := R)
    (L := L) (T := T) (M := M) (ξ := ξ) hG₀ (lt_of_lt_of_le one_pos hα) hG hL hT hM hsm
    hGrad (c₀ := 2) (c₁ := 1)
    (fun z hz ↦ (termII_le_termA_of_diam hG₀ (lt_of_lt_of_le one_pos hα) hM hT hdiam hz).trans_eq
      (by ring))
    (by norm_num) (by norm_num)
    ((termATail_add_termCTail_sub_termBTail_nonpos hG₀ hα hL).trans_eq' (by ring))
  norm_num at h; exact h

end SmoothBounds
end StepBounds
end Papers.arxiv_2106_10022
