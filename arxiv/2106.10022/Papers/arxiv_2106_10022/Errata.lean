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
public import Papers.arxiv_2106_10022.BilinearGame
public import Papers.arxiv_2106_10022.StepBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Counterexamples for Source Discrepancies

Constructs compiling counterexamples on genuine `ConvexConcaveProblem` and
`StochasticGradientOracle` instances satisfying all standing paper assumptions, witnessing the
remaining compiled source discrepancies in Luofeng Liao, Li Shen, Jia Duan, Mladen Kolar, and
Dacheng Tao, *"Local AdaGrad-Type Algorithm for Stochastic Convex-Concave Optimization"*
(`arXiv:2106.10022v2`), under standard Lean axioms.

## Main declarations
- `not_termII_le_paper_step3`: refutes Step 3 `termII(z) ≤ ∑_m (D² / η₁^m + D² / η_T^m)` under
  Assumption 1 alone, due to `‖z - w‖² / 2 ≤ 4 D²` vs `D²`.
- `not_termCTail_sub_termBTail_nonpos_of_inverted_stopTime`: refutes `termCTail - termBTail ≤ 0`
  under the inverted stopping-time condition `1 / η_t^m ≤ 1 / (2 L)`.
- `not_sup_norm_sub_zero_le_domRadius`: refutes the Step 2 bound `‖z - 0‖ ≤ D` under Assumption 1.
- `exists_bilinearSymmKKTResidual_eq_zero_not_isSaddlePointOn`: witnesses that the Section 4.1
  symmetric-form KKT residual can vanish at a non-saddle point when `A` is not symmetric.
- `not_termAHead_sq_stepSize_le`: refutes the `(η_t^m)^2` variant of `𝒜_head` against the Step a
  upper bound `5 γ G D M / α + 6 L D² M`.

## Source correspondence
Anchored to `sn-article.tex` (`arXiv:2106.10022v2`):
- Section 4.1 (`\eqref{spp-bilinear}` lines 892-897): `bilinearSymmKKTResidual`.
- Appendix C.1 Step 2 (line 1186), Step 3 (lines 1208-1215).
- Appendix C.2 stopping time (line 1286) and Step c (lines 1406-1410).
- Remark `\label{thm:smooth_noV}` proof (`\eqref{eq:defcA}` lines 1484-1520).

## Formalization Notes
All five items above are concrete compiling refutations of literal inequalities/identities in
`arXiv:2106.10022v2`; the repaired versions (`4 D²` in `termII_le`, `1 / (2 L) ≤ η` in
`stopTime`, `√2 * D` in `integral_sSup_termI_le`, `Aᵀ` in `bilinearKKTResidual`, and `η_t^m` in
`termAHead`) are proved in `StepBounds.lean`, `StochasticAnalysis.lean`, and `BilinearGame.lean`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal

namespace Papers.arxiv_2106_10022

section WitnessProblems

private lemma lp_pair_ext {u v : WithLp 2 (ℝ × ℝ)}
    (h1 : (WithLp.ofLp u).1 = (WithLp.ofLp v).1)
    (h2 : (WithLp.ofLp u).2 = (WithLp.ofLp v).2) : u = v := by
  rcases u with ⟨⟨u1, u2⟩⟩; rcases v with ⟨⟨v1, v2⟩⟩; dsimp at h1 h2; subst h1 h2; rfl

private lemma norm_toLp_pair (a b : ℝ) :
    ‖WithLp.toLp 2 (a, b)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [WithLp.prod_norm_eq_of_L2]; simp [Real.norm_eq_abs]

private noncomputable def scaledBoxProblem (r : ℝ) (hr : 0 < r) : ConvexConcaveProblem ℝ ℝ where
  domX := Set.Icc (-r) r
  domY := Set.Icc (-r) r
  domX_nonempty := ⟨0, by linarith, by linarith⟩
  domX_compact := isCompact_Icc
  domX_convex := convex_Icc (-r) r
  domY_nonempty := ⟨0, by linarith, by linarith⟩
  domY_compact := isCompact_Icc
  domY_convex := convex_Icc (-r) r
  zero_mem_domX := ⟨by linarith, by linarith⟩
  zero_mem_domY := ⟨by linarith, by linarith⟩
  obj _ _ := 0
  obj_convex _ _ := convexOn_const 0 (convex_Icc (-r) r)
  obj_concave _ _ := concaveOn_const 0 (convex_Icc (-r) r)
  obj_continuous := continuousOn_const
  gradOp _ := 0
  gradOp_subgrad _ _ _ _ := by constructor <;> intro _ _ <;> simp
  domRadius := r
  domRadius_pos := hr
  half_norm_sq_le x hx y hy := by
    simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
      Real.norm_eq_abs, sq_abs]
    rcases hx with ⟨_, _⟩; rcases hy with ⟨_, _⟩
    have hx2 : x ^ 2 ≤ r ^ 2 := by nlinarith
    have hy2 : y ^ 2 ≤ r ^ 2 := by nlinarith
    linarith

private lemma scaledBoxProblem_isSmooth {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L) :
    (scaledBoxProblem r hr).IsSmooth L := by
  rw [ConvexConcaveProblem.isSmooth_iff]; refine ⟨hL, fun z _ z' _ ↦ ?_⟩
  change ‖(0 : WithLp 2 (ℝ × ℝ)) - 0‖ ≤ L * ‖z - z'‖
  rw [sub_self, norm_zero]; exact mul_nonneg hL (norm_nonneg _)

private lemma scaledBoxProblem_projZ_eq {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    (scaledBoxProblem r hr).projZ (WithLp.toLp 2 (a, b)) =
      WithLp.toLp 2 (max (-r) (min r a), max (-r) (min r b)) := by
  let P := scaledBoxProblem r hr
  let p : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (max (-r) (min r a), max (-r) (min r b))
  have hp_mem : p ∈ P.domZ := by
    rw [ConvexConcaveProblem.mem_domZ_iff]
    exact ⟨⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩
  symm
  refine (GameTheory.eq_hilbertProjection_iff
    P.domZ_nonempty P.domZ_complete P.domZ_convex).mpr ⟨hp_mem, fun w hw ↦ ?_⟩
  rw [ConvexConcaveProblem.mem_domZ_iff] at hw
  rw [WithLp.prod_inner_apply]
  have h1d : ∀ t u : ℝ, u ∈ Set.Icc (-r) r →
      (t - max (-r) (min r t)) * (u - max (-r) (min r t)) ≤ 0 := by
    intro t u ⟨hlo, hhi⟩
    rcases lt_or_ge t (-r) with hlt | hge
    · rw [min_eq_right (by linarith), max_eq_left hlt.le]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · rcases le_or_gt t r with hle | hgt
      · rw [min_eq_right hle, max_eq_right hge]; simp
      · have hmax : max (-r) r = r := max_eq_right (by linarith)
        rw [min_eq_left hgt.le, hmax]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hfst := h1d a (WithLp.ofLp w).1 hw.1
  have hsnd := h1d b (WithLp.ofLp w).2 hw.2
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, RCLike.inner_apply, conj_trivial]
  linarith

private noncomputable def erratumPairBoolOracle {r : ℝ} (hr : 0 < r) (c₁ c₂ : ℝ) :
    StochasticGradientOracle (scaledBoxProblem r hr) Bool where
  law := ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) + ((2⁻¹ : ℝ≥0∞) • Measure.dirac false)
  isProb := ⟨by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
  eval _ b := if b then WithLp.toLp 2 (c₁, c₂) else WithLp.toLp 2 (-c₁, -c₂)
  eval_measurable := by
    change Measurable ((fun b : Bool ↦
      if b then WithLp.toLp 2 (c₁, c₂) else WithLp.toLp 2 (-c₁, -c₂)) ∘ Prod.snd)
    exact measurable_from_top.comp measurable_snd
  eval_integrable _ _ := by
    have : IsFiniteMeasure (((2⁻¹ : ℝ≥0∞) • Measure.dirac true) +
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac false)) := ⟨by simp⟩
    exact Integrable.of_finite
  eval_unbiased _ _ := by
    let l1 : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true
    let l2 : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    have : IsFiniteMeasure l1 := ⟨by simp [l1]⟩
    have : IsFiniteMeasure l2 := ⟨by simp [l2]⟩
    change ∫ b : Bool, (if b then WithLp.toLp 2 (c₁, c₂)
      else WithLp.toLp 2 (-c₁, -c₂)) ∂(l1 + l2) = 0
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite]; dsimp [l1, l2]
    rw [integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ↓reduceIte, Bool.false_eq_true]
    rw [← smul_add]; apply lp_pair_ext <;> simp

private lemma erratumPairBoolOracle_isBounded {r : ℝ} (hr : 0 < r) {c₁ c₂ G : ℝ} (hG : 0 < G)
    (hnorm : Real.sqrt (c₁ ^ 2 + c₂ ^ 2) ≤ G) :
    (erratumPairBoolOracle hr c₁ c₂).IsBounded G := by
  rw [StochasticGradientOracle.isBounded_iff]
  refine ⟨hG, Filter.Eventually.of_forall fun b _ _ ↦ ?_⟩
  cases b <;> dsimp [erratumPairBoolOracle] <;> rw [norm_toLp_pair] <;> simpa using hnorm

private lemma erratumPairBoolOracle_hasBoundedVariance {r : ℝ} (hr : 0 < r) (c₁ c₂ : ℝ) :
    (erratumPairBoolOracle hr c₁ c₂).HasBoundedVariance (Real.sqrt (c₁ ^ 2 + c₂ ^ 2)) := by
  rw [StochasticGradientOracle.hasBoundedVariance_iff]
  refine ⟨Real.sqrt_nonneg _, fun z _ ↦ ?_⟩
  have : IsProbabilityMeasure (erratumPairBoolOracle hr c₁ c₂).law :=
    (erratumPairBoolOracle hr c₁ c₂).isProb
  refine ⟨Integrable.of_finite, ?_⟩
  have hconst : ∀ b : Bool, ‖(scaledBoxProblem r hr).gradOp z -
      (erratumPairBoolOracle hr c₁ c₂).eval z b‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 := fun b ↦ by
    cases b <;> dsimp [scaledBoxProblem, erratumPairBoolOracle] <;>
      simp [WithLp.prod_norm_sq_eq_of_L2]
  simp_rw [hconst]
  rw [integral_const, probReal_univ, one_smul, Real.sq_sqrt (by positivity : 0 ≤ c₁ ^ 2 + c₂ ^ 2)]

end WitnessProblems

section Step3AndStopTimeErrata

/-- Refutation of Step 3's claimed inequality
`termII P O G₀ α K R T ξ z ≤ ∑ m, (D² / η₀ + D² / η_T)` under Assumption 1 (`(1/2) * ‖z‖² ≤ D²`)
alone. For `D = 1`, `G₀ = 1`, `α = 1`, `K = 1`, `R = 3`, `M = 1`, `T = 3`, and `z = (1, 1)`, a
bounded unbiased oracle gives `termII > 6.6` while both `1 / η₀ + 1 / η₂ < 3.6` and
`1 / η₀ + 1 / η₃ < 5`. -/
theorem not_termII_le_paper_step3 :
    ¬ ∀ (P : ConvexConcaveProblem ℝ ℝ) (O : StochasticGradientOracle P Bool)
        (G₀ α G σ L : ℝ) (K R M T : ℕ) (ξ : ℕ × Fin M × Bool → Bool) (z : WithLp 2 (ℝ × ℝ)),
        0 < G₀ → 0 < α → 0 < K → 0 < R → 0 < M → 0 < T →
          O.IsBounded G → O.HasBoundedVariance σ → P.IsSmooth L → z ∈ P.domZ →
            termII P O G₀ α K R T ξ z ≤
              ∑ m : Fin M, (P.domRadius ^ 2 / stepSize P O G₀ α K R ξ 0 m +
                P.domRadius ^ 2 / stepSize P O G₀ α K R ξ T m) := by
  intro h
  let P := scaledBoxProblem 1 one_pos
  let O := erratumPairBoolOracle one_pos 100 100
  let ξ : ℕ × Fin 1 × Bool → Bool := fun
    | (0, _, false) => true
    | (0, _, true) => true
    | (1, _, false) => false
    | (1, _, true) => true
    | (_, _, false) => false
    | (_, _, true) => false
  let z : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 1)
  have hz : z ∈ P.domZ := by
    rw [ConvexConcaveProblem.mem_domZ_iff]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hG : O.IsBounded 150 := erratumPairBoolOracle_isBounded one_pos (by norm_num) (by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, by norm_num⟩)
  have hσ := erratumPairBoolOracle_hasBoundedVariance one_pos 100 100
  have hsm := scaledBoxProblem_isSmooth one_pos le_rfl (L := 0)
  have hle := h P O 1 1 150 (Real.sqrt (100 ^ 2 + 100 ^ 2)) 0 1 3 1 3 ξ z
    one_pos one_pos one_pos (by norm_num) one_pos (by norm_num) hG hσ hsm hz
  have hstep0 : stepSize P O 1 1 1 3 ξ 0 0 = 1 := by
    rw [stepSize_zero P O 1 1 1 3 ξ one_pos]; simp [P, scaledBoxProblem]
  have hsync0 : syncAnchor P O 1 1 1 3 ξ 0 0 = 0 := syncAnchor_zero P O 1 1 1 3 ξ 0
  have hmid0 : midIter P O 1 1 1 3 ξ 0 0 = WithLp.toLp 2 (-1, -1) := by
    rw [midIter_def, hsync0, hstep0, midGrad_def, one_smul, zero_sub]
    change P.projZ (WithLp.toLp 2 (-100, -100)) = WithLp.toLp 2 (-1, -1)
    rw [scaledBoxProblem_projZ_eq]; apply lp_pair_ext <;> simp
  have hend0 : endIter P O 1 1 1 3 ξ 0 0 = WithLp.toLp 2 (-1, -1) := by
    rw [endIter_def, hsync0, hstep0, extGrad_def, one_smul, zero_sub]
    change P.projZ (WithLp.toLp 2 (-100, -100)) = WithLp.toLp 2 (-1, -1)
    rw [scaledBoxProblem_projZ_eq]; apply lp_pair_ext <;> simp
  have hgp0 : gradProxySq P O 1 1 1 3 ξ 0 0 = 2 / 5 := by
    rw [gradProxySq_def, hmid0, hsync0, hend0, hstep0, sub_zero, sub_self, norm_zero,
      norm_toLp_pair]
    simp only [one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (-1) ^ 2 + (-1) ^ 2)]
    norm_num
  have hacc1 : accumSq P O 1 1 1 3 ξ 1 0 = 2 / 5 := by
    rw [accumSq_succ, accumSq_zero, zero_add, hgp0]
  have hstep1_sq : stepSize P O 1 1 1 3 ξ 1 0 ^ 2 = 5 / 7 := by
    rw [stepSize_def, hacc1, show P.domRadius = 1 from rfl, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hstep1_pos : 0 < stepSize P O 1 1 1 3 ξ 1 0 := stepSize_pos P O one_pos one_pos 1 3 ξ 1 0
  have hstep1_ge : 1 / 2 ≤ stepSize P O 1 1 1 3 ξ 1 0 := by
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ stepSize P O 1 1 1 3 ξ 1 0 ^ 2 := by rw [hstep1_sq]; norm_num
    nlinarith
  have hsync1 : syncAnchor P O 1 1 1 3 ξ 1 0 = WithLp.toLp 2 (-1, -1) := by
    have hmem : 1 ∈ commTimes 1 3 := (mem_commTimes_iff 1 3 1).mpr ⟨1, by omega, by omega⟩
    have hw1 : serverWeight P O 1 1 1 3 ξ 1 0 = 1 := by
      have hw := sum_serverWeight P O one_pos one_pos 1 3 one_pos ξ 1
      rwa [Fin.sum_univ_one] at hw
    rw [syncAnchor_def, ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), serverAvg_def,
      Fin.sum_univ_one, hw1, one_smul, prevEndIter_succ, hend0]
  have hmid1 : midIter P O 1 1 1 3 ξ 1 0 = WithLp.toLp 2 (1, 1) := by
    rw [midIter_def, midGrad_def, hsync1]
    have hmg : O.eval (WithLp.toLp 2 (-1, -1)) (ξ (1, 0, false)) =
        WithLp.toLp 2 (-100, -100) := rfl
    rw [hmg]
    have harg : WithLp.toLp 2 (-1, -1) - stepSize P O 1 1 1 3 ξ 1 0 •
        WithLp.toLp 2 (-100, -100) = WithLp.toLp 2 (-1 + 100 * stepSize P O 1 1 1 3 ξ 1 0,
        -1 + 100 * stepSize P O 1 1 1 3 ξ 1 0) := by
      apply lp_pair_ext <;> simp <;> ring
    rw [harg, scaledBoxProblem_projZ_eq]
    have hbig : 1 ≤ -1 + 100 * stepSize P O 1 1 1 3 ξ 1 0 := by linarith
    apply lp_pair_ext <;> simp [min_eq_left hbig]
  have hend1 : endIter P O 1 1 1 3 ξ 1 0 = WithLp.toLp 2 (-1, -1) := by
    rw [endIter_def, hsync1, extGrad_def]
    have heg : O.eval (midIter P O 1 1 1 3 ξ 1 0) (ξ (1, 0, true)) =
        WithLp.toLp 2 (100, 100) := rfl
    rw [heg]
    have harg : WithLp.toLp 2 (-1, -1) - stepSize P O 1 1 1 3 ξ 1 0 •
        WithLp.toLp 2 (100, 100) = WithLp.toLp 2 (-1 - 100 * stepSize P O 1 1 1 3 ξ 1 0,
        -1 - 100 * stepSize P O 1 1 1 3 ξ 1 0) := by
      apply lp_pair_ext <;> simp <;> ring
    rw [harg, scaledBoxProblem_projZ_eq]
    have hsm1 : -1 - 100 * stepSize P O 1 1 1 3 ξ 1 0 ≤ -1 := by linarith
    apply lp_pair_ext <;> simp [min_eq_right (by linarith : -1 - 100 *
      stepSize P O 1 1 1 3 ξ 1 0 ≤ 1), max_eq_left hsm1]
  have hgp1 : gradProxySq P O 1 1 1 3 ξ 1 0 = 112 / 25 := by
    rw [gradProxySq_def, hmid1, hsync1, hend1]
    have hdiff : (WithLp.toLp 2 (1, 1) : WithLp 2 (ℝ × ℝ)) - WithLp.toLp 2 (-1, -1) =
        WithLp.toLp 2 (2, 2) := by
      apply lp_pair_ext <;> norm_num
    rw [hdiff, norm_toLp_pair, Real.sq_sqrt (by norm_num), hstep1_sq]; norm_num
  have hacc2 : accumSq P O 1 1 1 3 ξ 2 0 = 122 / 25 := by
    rw [accumSq_succ, hacc1, hgp1]; norm_num
  have hstep2_sq : stepSize P O 1 1 1 3 ξ 2 0 ^ 2 = 25 / 147 := by
    rw [stepSize_def, hacc2, show P.domRadius = 1 from rfl, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hstep2_pos : 0 < stepSize P O 1 1 1 3 ξ 2 0 := stepSize_pos P O one_pos one_pos 1 3 ξ 2 0
  have hstep2_ge : 2 / 5 ≤ stepSize P O 1 1 1 3 ξ 2 0 := by
    have hsq : (2 / 5 : ℝ) ^ 2 ≤ stepSize P O 1 1 1 3 ξ 2 0 ^ 2 := by rw [hstep2_sq]; norm_num
    nlinarith
  have hsync2 : syncAnchor P O 1 1 1 3 ξ 2 0 = WithLp.toLp 2 (-1, -1) := by
    have hmem : 2 ∈ commTimes 1 3 := (mem_commTimes_iff 1 3 2).mpr ⟨2, by omega, by omega⟩
    have hw2 : serverWeight P O 1 1 1 3 ξ 2 0 = 1 := by
      have hw := sum_serverWeight P O one_pos one_pos 1 3 one_pos ξ 2
      rwa [Fin.sum_univ_one] at hw
    rw [syncAnchor_def, ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), serverAvg_def,
      Fin.sum_univ_one, hw2, one_smul, prevEndIter_succ, hend1]
  have hmid2 : midIter P O 1 1 1 3 ξ 2 0 = WithLp.toLp 2 (1, 1) := by
    rw [midIter_def, midGrad_def, hsync2]
    have hmg : O.eval (WithLp.toLp 2 (-1, -1)) (ξ (2, 0, false)) =
        WithLp.toLp 2 (-100, -100) := rfl
    rw [hmg]
    have harg : WithLp.toLp 2 (-1, -1) - stepSize P O 1 1 1 3 ξ 2 0 •
        WithLp.toLp 2 (-100, -100) = WithLp.toLp 2 (-1 + 100 * stepSize P O 1 1 1 3 ξ 2 0,
        -1 + 100 * stepSize P O 1 1 1 3 ξ 2 0) := by
      apply lp_pair_ext <;> simp <;> ring
    rw [harg, scaledBoxProblem_projZ_eq]
    have hbig : 1 ≤ -1 + 100 * stepSize P O 1 1 1 3 ξ 2 0 := by linarith
    apply lp_pair_ext <;> simp [min_eq_left hbig]
  have hend2 : endIter P O 1 1 1 3 ξ 2 0 = WithLp.toLp 2 (1, 1) := by
    rw [endIter_def, hsync2, extGrad_def]
    have heg : O.eval (midIter P O 1 1 1 3 ξ 2 0) (ξ (2, 0, true)) =
        WithLp.toLp 2 (-100, -100) := rfl
    rw [heg]
    have harg : WithLp.toLp 2 (-1, -1) - stepSize P O 1 1 1 3 ξ 2 0 •
        WithLp.toLp 2 (-100, -100) = WithLp.toLp 2 (-1 + 100 * stepSize P O 1 1 1 3 ξ 2 0,
        -1 + 100 * stepSize P O 1 1 1 3 ξ 2 0) := by
      apply lp_pair_ext <;> simp <;> ring
    rw [harg, scaledBoxProblem_projZ_eq]
    have hbig : 1 ≤ -1 + 100 * stepSize P O 1 1 1 3 ξ 2 0 := by linarith
    apply lp_pair_ext <;> simp [min_eq_left hbig]
  have hgp2 : gradProxySq P O 1 1 1 3 ξ 2 0 = 1176 / 125 := by
    rw [gradProxySq_def, hmid2, hsync2, hend2, sub_self, norm_zero]
    have hdiff : (WithLp.toLp 2 (1, 1) : WithLp 2 (ℝ × ℝ)) - WithLp.toLp 2 (-1, -1) =
        WithLp.toLp 2 (2, 2) := by
      apply lp_pair_ext <;> norm_num
    rw [hdiff, norm_toLp_pair, Real.sq_sqrt (by norm_num), hstep2_sq]; norm_num
  have hacc3 : accumSq P O 1 1 1 3 ξ 3 0 = 1786 / 125 := by
    rw [accumSq_succ, hacc2, hgp2]; norm_num
  have hstep3_sq : stepSize P O 1 1 1 3 ξ 3 0 ^ 2 = 125 / 1911 := by
    rw [stepSize_def, hacc3, show P.domRadius = 1 from rfl, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hinv_step2_gt : 12 / 5 < 1 / stepSize P O 1 1 1 3 ξ 2 0 := by
    have hsq : (12 / 5 : ℝ) ^ 2 < (1 / stepSize P O 1 1 1 3 ξ 2 0) ^ 2 := by
      rw [one_div, inv_pow, hstep2_sq]; norm_num
    nlinarith [div_pos one_pos hstep2_pos]
  have hinv_step3_lt : 1 / stepSize P O 1 1 1 3 ξ 3 0 < 4 := by
    have hstep3_pos : 0 < stepSize P O 1 1 1 3 ξ 3 0 := stepSize_pos P O one_pos one_pos 1 3 ξ 3 0
    have hsq : (1 / stepSize P O 1 1 1 3 ξ 3 0) ^ 2 < 4 ^ 2 := by
      rw [div_pow, one_pow, hstep3_sq]; norm_num
    nlinarith [div_pos one_pos hstep3_pos]
  have hd0 : (1 / 2 : ℝ) * ‖z - WithLp.toLp 2 (0, 0)‖ ^ 2 = 1 := by
    have hsub : z - WithLp.toLp 2 (0, 0) = WithLp.toLp 2 (1, 1) := by
      apply lp_pair_ext <;> simp [z]
    rw [hsub, norm_toLp_pair, Real.sq_sqrt (by norm_num)]; norm_num
  have hd1 : (1 / 2 : ℝ) * ‖z - WithLp.toLp 2 (-1, -1)‖ ^ 2 = 4 := by
    have hsub : z - WithLp.toLp 2 (-1, -1) = WithLp.toLp 2 (2, 2) := by
      apply lp_pair_ext <;> simp [z] <;> norm_num
    rw [hsub, norm_toLp_pair, Real.sq_sqrt (by norm_num)]; norm_num
  have hII : termII P O 1 1 1 3 3 ξ z = -3 + 4 / stepSize P O 1 1 1 3 ξ 2 0 := by
    rw [termII_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Fin.sum_univ_one]
    have h0eq : z - syncAnchor P O 1 1 1 3 ξ 0 0 = z - WithLp.toLp 2 (0, 0) := by
      rw [hsync0]; rfl
    rw [h0eq, hend0, hsync1, hend1, hsync2, hend2, hstep0]
    rw [show (1 / 2 : ℝ) * ‖z - WithLp.toLp 2 (0, 0)‖ ^ 2 = 1 from hd0,
      show (1 / 2 : ℝ) * ‖z - WithLp.toLp 2 (-1, -1)‖ ^ 2 = 4 from hd1,
      show z - WithLp.toLp 2 (1, 1) = 0 from sub_self _]
    simp; ring
  have hRHS : ∑ m : Fin 1, (P.domRadius ^ 2 / stepSize P O 1 1 1 3 ξ 0 m +
      P.domRadius ^ 2 / stepSize P O 1 1 1 3 ξ 3 m) < 5 := by
    rw [Fin.sum_univ_one, hstep0]
    have hdom : P.domRadius = 1 := rfl
    rw [hdom, one_pow, div_one]
    linarith
  have h4div : 4 / stepSize P O 1 1 1 3 ξ 2 0 = 4 * (1 / stepSize P O 1 1 1 3 ξ 2 0) := by ring
  linarith

/-- Non-standard stopping time matching the inverted condition `1 / η_t^m ≤ 1 / (2 L)` printed in
Appendix C.2 (line 1286) of `arXiv:2106.10022v2`. -/
noncomputable def invertedStopTime (η : ℕ → ℝ) (L : ℝ) (T : ℕ) : ℕ :=
  ((Finset.range T).filter (fun t ↦ 1 / η t ≤ 1 / (2 * L))).card

/-- Refutation of Step c (`termCTail - termBTail ≤ 0`) under `invertedStopTime`
(`1 / η ≤ 1 / (2 L)` instead of `1 / η ≤ 2 L`). -/
theorem not_termCTail_sub_termBTail_nonpos_of_inverted_stopTime :
    ∃ (P : ConvexConcaveProblem ℝ ℝ) (O : StochasticGradientOracle P Bool)
      (ξ : ℕ × Fin 1 × Bool → Bool), P.IsSmooth 10 ∧ O.IsBounded 10 ∧
      0 < ∑ t ∈ Finset.Ico (invertedStopTime (fun t ↦ stepSize P O 1 1 1 1 ξ t 0) 10 1) 1,
        ((5 * (10 : ℝ) / 2) * stepSize P O 1 1 1 1 ξ t 0 - 5 / 2) *
          stepSize P O 1 1 1 1 ξ t 0 * gradProxySq P O 1 1 1 1 ξ t 0 := by
  let P := scaledBoxProblem 1 one_pos
  let O := erratumPairBoolOracle one_pos 1 0
  let ξ : ℕ × Fin 1 × Bool → Bool := fun _ ↦ true
  refine ⟨P, O, ξ, scaledBoxProblem_isSmooth one_pos (by norm_num),
    erratumPairBoolOracle_isBounded one_pos (by norm_num) (by
      rw [Real.sqrt_le_iff]; refine ⟨by norm_num, by norm_num⟩), ?_⟩
  have hstep0 : stepSize P O 1 1 1 1 ξ 0 0 = 1 := by
    rw [stepSize_zero P O 1 1 1 1 ξ one_pos]; simp [P, scaledBoxProblem]
  have hstop : invertedStopTime (fun t ↦ stepSize P O 1 1 1 1 ξ t 0) 10 1 = 0 := by
    rw [invertedStopTime, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht; rw [Finset.mem_range, Nat.lt_one_iff] at ht; subst ht; rw [hstep0]; norm_num
  have hsync0 := syncAnchor_zero P O 1 1 1 1 ξ 0
  have hmid0 : midIter P O 1 1 1 1 ξ 0 0 = WithLp.toLp 2 (-1, 0) := by
    rw [midIter_def, hsync0, hstep0, midGrad_def]
    change P.projZ (0 - (1 : ℝ) • WithLp.toLp 2 (1, 0)) = WithLp.toLp 2 (-1, 0)
    have harg : (0 : WithLp 2 (ℝ × ℝ)) - (1 : ℝ) • WithLp.toLp 2 (1, 0) =
        WithLp.toLp 2 (-1, 0) := by
      apply lp_pair_ext <;> simp
    rw [harg, scaledBoxProblem_projZ_eq]; apply lp_pair_ext <;> simp
  have hend0 : endIter P O 1 1 1 1 ξ 0 0 = WithLp.toLp 2 (-1, 0) := by
    rw [endIter_def, hsync0, hstep0, extGrad_def]
    change P.projZ (0 - (1 : ℝ) • WithLp.toLp 2 (1, 0)) = WithLp.toLp 2 (-1, 0)
    have harg : (0 : WithLp 2 (ℝ × ℝ)) - (1 : ℝ) • WithLp.toLp 2 (1, 0) =
        WithLp.toLp 2 (-1, 0) := by
      apply lp_pair_ext <;> simp
    rw [harg, scaledBoxProblem_projZ_eq]; apply lp_pair_ext <;> simp
  have hgp0 : gradProxySq P O 1 1 1 1 ξ 0 0 = 1 / 5 := by
    rw [gradProxySq_def, hmid0, hsync0, hend0, hstep0, sub_zero, sub_self, norm_zero,
      norm_toLp_pair]
    simp only [one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (-1) ^ 2 + 0 ^ 2)]; norm_num
  rw [hstop]; simp [hstep0, hgp0]; norm_num

/-- Refutation of Step 2's claimed diameter bound `‖z - 0‖ ≤ P.domRadius` (line 1186) under
Assumption 1 (`(1/2) * ‖z‖² ≤ D²`). -/
theorem not_sup_norm_sub_zero_le_domRadius :
    ∃ (P : ConvexConcaveProblem ℝ ℝ) (z : WithLp 2 (ℝ × ℝ)),
      z ∈ P.domZ ∧ P.domRadius < ‖z - 0‖ := by
  let P := scaledBoxProblem 1 one_pos
  let z : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 1)
  refine ⟨P, z, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
  rw [sub_zero, norm_toLp_pair]
  change (1 : ℝ) < Real.sqrt (1 ^ 2 + 1 ^ 2)
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Counterexample showing that Section 4.1's symmetric-form KKT residual
(`bilinearSymmKKTResidual`, using `A` instead of `Aᵀ`) can vanish at a point `(x, y)` that is not
a saddle point when `A` is skew-symmetric (`Aᵀ ≠ A`). -/
theorem exists_bilinearSymmKKTResidual_eq_zero_not_isSaddlePointOn :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, (1 : ℝ)], ![-1, 0]]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    bilinearSymmKKTResidual A 0 0 x y = 0 ∧
      ¬ IsSaddlePointOn (unitBox 2) (unitBox 2) (bilinearObj A 0 0) x y := by
  intro A x y
  have hAy : Matrix.toEuclideanLin A y = WithLp.toLp 2 ![-1, -1] := by
    ext i; fin_cases i <;> simp [A, y, Matrix.toLpLin_apply]
  have hAx : Matrix.toEuclideanLin A x = WithLp.toLp 2 ![1, -1] := by
    ext i; fin_cases i <;> simp [A, x, Matrix.toLpLin_apply]
  have hpx : projUnitBox 2 (x - (Matrix.toEuclideanLin A y + 0)) = x := by
    rw [add_zero, hAy]; ext i; fin_cases i <;> simp [x, projUnitBox_apply]
  have hpy : projUnitBox 2 (y + (Matrix.toEuclideanLin A x + 0)) = y := by
    rw [add_zero, hAx]; ext i; fin_cases i <;> simp [y, projUnitBox_apply]
  refine ⟨?_, fun hs ↦ ?_⟩
  · rw [bilinearSymmKKTResidual_def, bilinearSymmKKTResidualSq_def, hpx, hpy, sub_self, sub_self,
      norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_zero]
  · let y' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
    have hx_mem : x ∈ unitBox 2 := (mem_unitBox_iff).mpr fun i ↦ by
      fin_cases i <;> simp [x]
    have hy'_mem : y' ∈ unitBox 2 := (mem_unitBox_iff).mpr fun i ↦ by
      fin_cases i <;> simp [y']
    have hle := hs x hx_mem y' hy'_mem
    have hobj1 : bilinearObj A 0 0 x y' = 2 := by
      simp only [bilinearObj_apply, inner_zero_left, add_zero,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Matrix.toLpLin_apply, Matrix.mulVec, Fin.sum_univ_two]
      simp [A, x, y']; norm_num
    have hobj2 : bilinearObj A 0 0 x y = -2 := by
      simp only [bilinearObj_apply, inner_zero_left, add_zero,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Matrix.toLpLin_apply, Matrix.mulVec, Fin.sum_univ_two]
      simp [A, x, y]; norm_num
    linarith

/-- Refutation of the `(η_t^m)^2` exponent in Eq. `\eqref{eq:defcA}` (lines 1484-1520 of
`arXiv:2106.10022v2`): replacing `η_t^m` by `(η_t^m)^2` falsifies both the defining identity
`(D/α) (Z_t^m)² / √(G₀² + ∑ Z²) = (1/α²) (η_t^m)² (Z_t^m)²` and the Step a head bound
`5 γ G D M / α + 6 L D² M`. -/
theorem not_termAHead_sq_stepSize_le :
    ∃ (P : ConvexConcaveProblem ℝ ℝ) (O : StochasticGradientOracle P Bool)
      (ξ : ℕ × Fin 1 × Bool → Bool),
      P.IsSmooth (1 / 1000) ∧ O.IsBounded 1 ∧
        let D := P.domRadius; let L : ℝ := 1 / 1000; let G₀ : ℝ := 1; let G : ℝ := 1
        let α : ℝ := 1; let η := stepSize P O G₀ α 1 1 ξ 0 0
        let Zsq := gradProxySq P O G₀ α 1 1 ξ 0 0
        (1 / α ^ 2) * η ^ 2 * Zsq ≠
          (D / α) * Zsq / Real.sqrt (G₀ ^ 2 + ∑ τ ∈ Finset.range 0,
            gradProxySq P O G₀ α 1 1 ξ τ 0) ∧
        5 * guessRatio G G₀ * G * D * 1 / α + 6 * L * D ^ 2 * 1 <
          (1 / α ^ 2) * η ^ 2 * Zsq := by
  let P := scaledBoxProblem 100 (by norm_num)
  let O := erratumPairBoolOracle (r := 100) (by norm_num) 1 0
  let ξ : ℕ × Fin 1 × Bool → Bool := fun _ ↦ true
  refine ⟨P, O, ξ, scaledBoxProblem_isSmooth (by norm_num) (by norm_num),
    erratumPairBoolOracle_isBounded (r := 100) (by norm_num) one_pos (by
      rw [Real.sqrt_le_iff]; refine ⟨by norm_num, by norm_num⟩), ?_⟩
  have hstep0 : stepSize P O 1 1 1 1 ξ 0 0 = 100 := by
    rw [stepSize_zero P O 1 1 1 1 ξ one_pos]; simp [P, scaledBoxProblem]
  have hsync0 := syncAnchor_zero P O 1 1 1 1 ξ 0
  have hmid0 : midIter P O 1 1 1 1 ξ 0 0 = WithLp.toLp 2 (-100, 0) := by
    rw [midIter_def, hsync0, hstep0, midGrad_def]
    change P.projZ (0 - (100 : ℝ) • WithLp.toLp 2 (1, 0)) = WithLp.toLp 2 (-100, 0)
    have harg : (0 : WithLp 2 (ℝ × ℝ)) - (100 : ℝ) • WithLp.toLp 2 (1, 0) =
        WithLp.toLp 2 (-100, 0) := by
      apply lp_pair_ext <;> simp
    rw [harg, scaledBoxProblem_projZ_eq]; apply lp_pair_ext <;> simp
  have hend0 : endIter P O 1 1 1 1 ξ 0 0 = WithLp.toLp 2 (-100, 0) := by
    rw [endIter_def, hsync0, hstep0, extGrad_def]
    change P.projZ (0 - (100 : ℝ) • WithLp.toLp 2 (1, 0)) = WithLp.toLp 2 (-100, 0)
    have harg : (0 : WithLp 2 (ℝ × ℝ)) - (100 : ℝ) • WithLp.toLp 2 (1, 0) =
        WithLp.toLp 2 (-100, 0) := by
      apply lp_pair_ext <;> simp
    rw [harg, scaledBoxProblem_projZ_eq]; apply lp_pair_ext <;> simp
  have hgp0 : gradProxySq P O 1 1 1 1 ξ 0 0 = 1 / 5 := by
    rw [gradProxySq_def, hmid0, hsync0, hend0, hstep0, sub_zero, sub_self, norm_zero,
      norm_toLp_pair]
    simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (-100) ^ 2 + 0 ^ 2)]; norm_num
  have hD : P.domRadius = 100 := rfl
  have hγ : guessRatio (1 : ℝ) 1 = 1 := by simp [guessRatio_def]
  dsimp only
  rw [hD, hstep0, hgp0, hγ]
  simp only [Finset.sum_range_zero, add_zero, one_pow, Real.sqrt_one]
  norm_num

end Step3AndStopTimeErrata

end Papers.arxiv_2106_10022
