module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Cameron, Jason Hartford, Taylor
   Lundy, Kevin Leyton-Brown, "The Perils of Learning Before Optimizing", arXiv:2106.10349 (v2),
   https://arxiv.org/abs/2106.10349. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.StochasticProgramming.PriceOfCorrelation
public import Mathlib.Geometry.Convex.ConvexSpace.AffineSpace
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Papers.arxiv_2106_10349.Defs

import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Topology.Order.IntermediateValue

/-!
# Multi-Target Objectives, Unbounded Bilinear Gaps, and Non-Affine Two-Stage Suboptimality

Multi-target parameterization results under standard Lean axioms for Cameron, Hartford, Lundy, and
Leyton-Brown (*The Perils of Learning Before Optimizing*, `arXiv:2106.10349v2`).

## Main declarations

- `thm_unbounded_tendsto`, `thm_unbounded_parametric`, `thm_unbounded`: unbounded $\Theta(d N^2)$
  two-stage-to-end-to-end multiplicative gap for the bilinear kernel $\gamma(a, b) = a \cdot b$.
- `lemma_linear_e2e_mem_range`, `lemma_linear_e2e_mul`, `lemma_linear_e2e_mul_pmf`,
  `lemma_linear_e2e_continuous`, `lemma_linear_e2e_continuous_pmf`: end-to-end optimality for
  elementwise bivariate objectives on general probability measures and summable `PMF`s.
- `isAffineMap_iff_exists_mul`, `isAffineMap_iff_exists_affineMap`, `lemma_lin`,
  `lemma_lin_homogeneous`: affine bivariate characterization via expectation commutation.
- `thm_two_stage_gap`: universal strict two-stage suboptimality for every non-affine bivariate
  kernel $\gamma : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ in dimension $d \ge 2$.

## Source correspondence

Corresponds to `main.tex` (`\ref{eqn:element_wise}`,
`\ref{thm:unbounded}`, `\ref{thm:linear-e2e}`, `\ref{lemma:lin}`, `\ref{thm:two_stage_gap}`) and
`appendix.tex` (proofs of `\ref{thm:unbounded}`,
`\ref{thm:linear-e2e}`, `\ref{lemma:lin}`, and `\ref{thm:two_stage_gap}` in `arXiv:2106.10349v2`).

## Formalization Notes

Lemma 3.5 (`\ref{thm:linear-e2e}`, `main.tex:243-245` in `arXiv:2106.10349v2`) omits a continuity
or range-attainment condition on $\gamma$, which fails for discontinuous kernels with disconnected
range (`erratum_lemma_linear_e2e_discontinuous_counterexample` in `TwoStageOptimality.lean`); the
sharp repaired statements are `lemma_linear_e2e_mul`, `lemma_linear_e2e_continuous`, and
`lemma_linear_e2e_mem_range` (see `README.md#formalization-notes`).
-/

public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Affine BigOperators ENNReal
namespace Papers.arxiv_2106_10349
open Convexity Optimization

/-! ### 1. Unbounded Multiplicative Gap for Bilinear Coupling -/
private noncomputable def twoPointPMF {α : Type*} (y₁ y₀ : α) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : PMF α := (bernoulliPMF t ht0 ht1).map (fun b : Bool ↦ if b then y₁ else y₀)
private lemma support_twoPointPMF_finite {α : Type*} (y₁ y₀ : α) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : (twoPointPMF y₁ y₀ t ht0 ht1).support.Finite :=
  PMF.support_map _ (bernoulliPMF t ht0 ht1) ▸ (Set.toFinite _).image _
private lemma pmfExpect_twoPointPMF {α : Type*} (y₁ y₀ : α) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (φ : α → ℝ) : pmfExpect (twoPointPMF y₁ y₀ t ht0 ht1) φ = (1 - t) * φ y₀ + t * φ y₁ := by
  rw [twoPointPMF, pmfExpect_map_of_finite_support (Set.toFinite _), pmfExpect_eq_sum,
    Fintype.sum_bool, bernoulliPMF_apply, bernoulliPMF_apply]
  simp only [↓reduceIte, Bool.false_eq_true]; ring
private def indIco (n a m : ℕ) (j : Fin n) : ℝ := if a ≤ j.val ∧ j.val < a + m then 1 else 0
private lemma card_filter_Ico {n a m : ℕ} (ham : a + m ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < a + m)).card = m :=
  (Finset.card_bij (s := Finset.range m)
    (fun k hk ↦ (⟨a + k, by rw [Finset.mem_range] at hk; omega⟩ : Fin n))
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [Finset.mem_range] at hk; dsimp; omega⟩)
    (fun _ _ _ _ h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    (fun j hj ↦ ⟨j.val - a, Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega),
      Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)).symm.trans
    (Finset.card_range m)
private lemma sum_indIco_mul {n a m : ℕ} (ham : a + m ≤ n) (f : Fin n → ℝ) {c : ℝ}
    (hf : ∀ j : Fin n, a ≤ j.val → j.val < a + m → f j = c) :
    (∑ j : Fin n, f j * indIco n a m j) = (m : ℝ) * c := by
  rw [show (∑ j : Fin n, f j * indIco n a m j) =
      ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < a + m), c from by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [indIco]; split_ifs with h; exacts [by rw [mul_one, hf j h.1 h.2], mul_zero _],
    Finset.sum_const, card_filter_Ico ham, nsmul_eq_mul]
private noncomputable def bilinearPMF (N ε : ℝ) (n m : ℕ) : PMF ((Fin n → ℝ) × (Fin n → ℝ)) :=
  twoPointPMF
    (fun j ↦ if j.val < m then 0 else N / 2 - ε, fun j ↦ if j.val < m then N else N / 2 - ε)
    (fun j ↦ if j.val < m then N else N / 2 - ε, fun j ↦ if j.val < m then 0 else N / 2 - ε)
    (1 / 2) (by norm_num) (by norm_num)
private def bilinearSet (n m : ℕ) : Set (Fin n → ℝ) :=
  {z : Fin n → ℝ | (∀ j, z j ∈ Set.Icc 0 1) ∧ (m : ℝ) ≤ ∑ j, z j}
private lemma bilinear_lp_core {C N ε : ℝ} (hε0 : 0 < ε) (hεN : ε < N / 2) {n m : ℕ}
    (h2m : 2 * m ≤ n) :
    let obj := elementwiseObjective (fun u ↦ u.1 * u.2) (fun (j : Fin n) (z : Fin n → ℝ) ↦ z j) C
    let μ := bilinearPMF N ε n m; let G := bilinearSet n m
    let yM := (pmfVecExpect μ Prod.fst, pmfVecExpect μ Prod.snd)
    μ.support.Finite ∧ indIco n 0 m ∈ G ∧ indIco n m m ∈ G ∧
    (∀ j : Fin n, yM.1 j = (if j.val < m then N / 2 else N / 2 - ε) ∧
      yM.2 j = (if j.val < m then N / 2 else N / 2 - ε)) ∧
    taskLoss μ obj (indIco n 0 m) = C ∧ IsStochasticOptimal μ obj G (indIco n 0 m) ∧
    IsEndToEndOptimal μ obj G (indIco n 0 m) ∧ IsTwoStageOptimal obj yM G (indIco n m m) ∧
    taskLoss μ obj (indIco n m m) = C + (m : ℝ) * (N / 2 - ε) ^ 2 ∧
    (∀ z' ∈ G, IsTwoStageOptimal obj yM G z' →
      taskLoss μ obj z' = C + (m : ℝ) * (N / 2 - ε) ^ 2 ∧ (n = 2 * m → z' = indIco n m m)) := by
  intro obj μ G yM; set z₀ := indIco n 0 m; set z₁ := indIco n m m
  have hS : μ.support.Finite := support_twoPointPMF_finite _ _ (1 / 2) _ _
  set α : ℝ := (N / 2) ^ 2; set β : ℝ := (N / 2 - ε) ^ 2
  have hβ : 0 < β := sq_pos_of_pos (sub_pos.mpr hεN)
  have hαβ : 0 < α - β := sub_pos.mpr (sq_lt_sq' (by linarith) (by linarith))
  have hP : ∀ j : Fin n, (if j.val < m then 0 else N / 2 - ε) *
      (if j.val < m then N else N / 2 - ε) = if j.val < m then 0 else β := fun _ ↦ by
    split_ifs <;> ring
  have hL : ∀ z : Fin n → ℝ, taskLoss μ obj z = ∑ j, (if j.val < m then 0 else β) * z j + C :=
    fun z ↦ by rw [taskLoss_apply, stochasticLoss_apply]; dsimp only [μ, bilinearPMF]
               rw [pmfExpect_twoPointPMF]; simp only [obj, elementwiseObjective_apply]
               simp_rw [mul_comm (if (_ : Fin n).val < m then N else N / 2 - ε), hP]; ring
  have hMem : ∀ a : ℕ, a + m ≤ n → indIco n a m ∈ G ∧ (∑ j, indIco n a m j) = (m : ℝ) :=
    fun a ha ↦ by have hs : (∑ j, indIco n a m j) = (m : ℝ) := by
                    simpa using sum_indIco_mul ha (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
                  exact ⟨⟨fun _ ↦ by dsimp only [indIco]; split_ifs <;> norm_num, hs.ge⟩, hs⟩
  obtain ⟨hz₀, _⟩ := hMem 0 (by omega); obtain ⟨hz₁, hs₁⟩ := hMem m (by omega)
  have hMean : ∀ j : Fin n, yM.1 j = (if j.val < m then N / 2 else N / 2 - ε) ∧
      yM.2 j = (if j.val < m then N / 2 else N / 2 - ε) := fun j ↦ by
    simp only [yM, pmfVecExpect_pi_apply_of_finite_support hS]; dsimp only [μ, bilinearPMF]
    rw [pmfExpect_twoPointPMF, pmfExpect_twoPointPMF]
    dsimp only; split_ifs <;> constructor <;> ring
  have hL₀ : taskLoss μ obj z₀ = C := by
    rw [hL, sum_indIco_mul (a := 0) (by omega) _ (fun _ _ hj ↦ by split_ifs <;> [rfl; omega]),
      mul_zero, zero_add]
  have hSt₀ : IsStochasticOptimal μ obj G z₀ := by
    rw [isStochasticOptimal_iff]; refine ⟨hz₀, fun z hz ↦ ?_⟩; rw [hL₀, hL z]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ show 0 ≤
      (if j.val < m then 0 else β) * z j by
        split_ifs; exacts [by rw [zero_mul], mul_nonneg hβ.le (hz.1 j).1]]
  have hE2E₀ : IsEndToEndOptimal μ obj G z₀ := isEndToEndOptimal_of_isStochasticOptimal_of_eq
    (yHat := (fun j ↦ if j.val < m then 0 else β, fun _ ↦ 1)) hz₀ hSt₀
    fun z ↦ by rw [hL z]; simp [obj]
  have hL₁ : taskLoss μ obj z₁ = C + (m : ℝ) * β := by
    rw [hL, sum_indIco_mul (a := m) (by omega) _ (fun _ h1 _ ↦ by split_ifs <;> [omega; rfl]),
      add_comm]
  have hMObj : ∀ z : Fin n → ℝ, obj yM z =
      (∑ j, (if j.val < m then α - β else 0) * z j) + β * (∑ j, z j) + C := fun z ↦ by
    simp only [obj, elementwiseObjective_apply, show ∀ j : Fin n, yM.1 j * yM.2 j =
      if j.val < m then α else β from fun j ↦ by
        rw [(hMean j).1, (hMean j).2]; dsimp only [α, β]; split_ifs <;> ring]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hM₁ : obj yM z₁ = β * (m : ℝ) + C := by
    rw [hMObj, sum_indIco_mul (a := m) (by omega) _ (fun _ h1 _ ↦ by split_ifs <;> [omega; rfl]),
      mul_zero, zero_add, hs₁]
  have hT1 : ∀ z : Fin n → ℝ, (∀ j, z j ∈ Set.Icc 0 1) →
      0 ≤ ∑ j, (if j.val < m then α - β else 0) * z j := fun z hz ↦ Finset.sum_nonneg
    fun j _ ↦ by split_ifs; exacts [mul_nonneg hαβ.le (hz j).1, by rw [zero_mul]]
  have hPr₁ : IsTwoStageOptimal obj yM G z₁ := by
    rw [isTwoStageOptimal_iff]; refine ⟨hz₁, fun z hz ↦ ?_⟩; rw [hM₁, hMObj z]
    linarith [hT1 z hz.1, mul_le_mul_of_nonneg_left hz.2 hβ.le]
  refine ⟨hS, hz₀, hz₁, hMean, hL₀, hSt₀, hE2E₀, hPr₁, hL₁, fun z' hz' hOpt' ↦ ?_⟩
  have hle := (isTwoStageOptimal_iff.mp hOpt').2 z₁ hz₁; rw [hMObj z', hM₁] at hle
  have h1_nn := hT1 z' hz'.1; have h2_ge := mul_le_mul_of_nonneg_left hz'.2 hβ.le
  have h1_z : (∑ j : Fin n, (if j.val < m then α - β else 0) * z' j) = 0 := by linarith
  have hz_lt : ∀ j : Fin n, j.val < m → z' j = 0 := fun j hj ↦ by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun k : Fin n ↦ (if k.val < m then α - β else 0) * z' k)
      (fun k _ ↦ by split_ifs; exacts [mul_nonneg hαβ.le (hz'.1 k).1, by rw [zero_mul]])).mp
      h1_z j (Finset.mem_univ j)
    simp only [hj, ↓reduceIte] at hall; exact (mul_eq_zero.mp hall).resolve_left hαβ.ne'
  have hs_eq : (∑ j : Fin n, z' j) = (m : ℝ) := mul_left_cancel₀ hβ.ne' (by linarith)
  have hS_z' : (∑ j : Fin n, (if j.val < m then 0 else β) * z' j) = β * ∑ j, z' j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.val < m <;> simp [hj, hz_lt]
  refine ⟨by rw [hL z', hS_z', hs_eq]; ring, fun hnEq ↦ ?_⟩
  have hD_nn : ∀ k : Fin n, 0 ≤ z₁ k - z' k := fun k ↦ by
    dsimp only [z₁, indIco]; by_cases hk : k.val < m
    · simp [show ¬(m ≤ k.val ∧ k.val < m + m) by omega, hz_lt k hk]
    · simp [show m ≤ k.val ∧ k.val < m + m by omega, sub_nonneg.mpr (hz'.1 k).2]
  have hD_s : (∑ k : Fin n, (z₁ k - z' k)) = 0 := by
    rw [Finset.sum_sub_distrib, hs₁, hs_eq, sub_self]
  ext j; linarith [(Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hD_nn k)).mp hD_s j
    (Finset.mem_univ j)]
/-- Growth rate of the bilinear multiplicative gap as $d \to \infty$. -/
theorem thm_unbounded_tendsto {C N ε : ℝ} (hC : 0 < C) (hεN : ε < N / 2) :
    Filter.Tendsto (fun d : ℕ ↦ (C + (d : ℝ) * (N / 2 - ε) ^ 2) / C)
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun d : ℕ ↦ ?_) (tendsto_natCast_atTop_atTop.atTop_mul_const
    (div_pos (sq_pos_of_pos (sub_pos.mpr hεN)) hC)); rw [le_div_iff₀ hC]
  have : (d : ℝ) * ((N / 2 - ε) ^ 2 / C) * C = (d : ℝ) * (N / 2 - ε) ^ 2 := by field_simp [hC.ne']
  linarith
/-- Parametric bilinear multi-target gap on `Fin (2 * d)`. -/
theorem thm_unbounded_parametric {C N ε : ℝ} (hC : 0 < C) (hε0 : 0 < ε)
    (hεN : ε < N / 2) (d : ℕ) (hd : 1 ≤ d) :
    let obj := elementwiseObjective (fun u ↦ u.1 * u.2) (fun (j : Fin (2 * d)) z ↦ z j) C
    let G : Set (Fin (2 * d) → ℝ) := {z | (∀ j, z j ∈ Set.Icc 0 1) ∧ (d : ℝ) ≤ ∑ j, z j}
    ∃ (μ : PMF ((Fin (2 * d) → ℝ) × (Fin (2 * d) → ℝ))) (zStar zTwoStage : Fin (2 * d) → ℝ),
      μ.support.Finite ∧ zStar ∈ G ∧ zTwoStage ∈ G ∧
      (∀ j : Fin (2 * d), j.val < d → pmfVecExpect μ Prod.fst j = N / 2 ∧
        N / 2 - ε < pmfVecExpect μ Prod.fst j ∧ pmfVecExpect μ Prod.snd j = N / 2 ∧
        N / 2 - ε < pmfVecExpect μ Prod.snd j) ∧
      IsStochasticOptimal μ obj G zStar ∧ IsEndToEndOptimal μ obj G zStar ∧
      taskLoss μ obj zStar = C ∧
      IsTwoStageOptimal obj (pmfVecExpect μ Prod.fst, pmfVecExpect μ Prod.snd) G zTwoStage ∧
      (∀ z ∈ G, z ≠ zTwoStage →
        twoStageProxyLoss obj (pmfVecExpect μ Prod.fst, pmfVecExpect μ Prod.snd) zTwoStage <
        twoStageProxyLoss obj (pmfVecExpect μ Prod.fst, pmfVecExpect μ Prod.snd) z) ∧
      taskLoss μ obj zTwoStage = C + (d : ℝ) * (N / 2 - ε) ^ 2 ∧
      taskLoss μ obj zStar < taskLoss μ obj zTwoStage ∧
      taskLoss μ obj zTwoStage / taskLoss μ obj zStar = 1 + (d : ℝ) * (N / 2 - ε) ^ 2 / C := by
  intro obj G; have hCore := bilinear_lp_core (C := C) hε0 hεN (n := 2 * d) (m := d) le_rfl
  dsimp only at hCore; rcases hCore with ⟨hS, hz₀, hz₁, hMean, hL₀, hSt, hE2E, hPr, hL₁, hMinEq⟩
  refine ⟨bilinearPMF N ε (2 * d) d, indIco (2 * d) 0 d, indIco (2 * d) d d, hS, hz₀, hz₁,
    fun j hj ↦ ?_, hSt, hE2E, hL₀, hPr, fun z hz hne ↦ ?_, hL₁, ?_,
    by rw [hL₁, hL₀, add_div, div_self hC.ne']⟩
  · have h1 := (hMean j).1; have h2 := (hMean j).2; simp only [hj, ↓reduceIte] at h1 h2
    exact ⟨h1, by linarith, h2, by linarith⟩
  · rw [twoStageProxyLoss_apply, twoStageProxyLoss_apply]
    refine lt_of_le_of_ne ((isTwoStageOptimal_iff.mp hPr).2 z hz) fun hEq ↦ hne ?_
    dsimp only [obj] at hEq; exact (hMinEq z hz (isTwoStageOptimal_iff.mpr ⟨hz, fun w hw ↦
      hEq ▸ (isTwoStageOptimal_iff.mp hPr).2 w hw⟩)).2 rfl
  · rw [hL₀, hL₁]; linarith [mul_pos (show (0 : ℝ) < d by exact_mod_cast (by omega : 0 < d))
      (sq_pos_of_pos (sub_pos.mpr hεN))]
/-- Unbounded worst-case multiplicative gap on `Fin d` for $\gamma(a, b) = a \cdot b$. -/
theorem thm_unbounded :
    ∃ (C : ℝ) (f : ∀ d : ℕ, Fin d → (Fin d → ℝ) → ℝ) (G : ∀ d : ℕ, Set (Fin d → ℝ))
      (μ : ∀ d : ℕ, PMF ((Fin d → ℝ) × (Fin d → ℝ))) (zE2E zTwoStage : ∀ d : ℕ, Fin d → ℝ),
      0 < C ∧
      (∀ d : ℕ, 2 ≤ d → let obj := elementwiseObjective (fun u ↦ u.1 * u.2) (f d) C
        (μ d).support.Finite ∧ 0 < taskLoss (μ d) obj (zE2E d) ∧
        IsStochasticOptimal (μ d) obj (G d) (zE2E d) ∧
        IsEndToEndOptimal (μ d) obj (G d) (zE2E d) ∧
        IsTwoStageOptimal obj (Optimization.pmfVecExpect (μ d) Prod.fst,
          Optimization.pmfVecExpect (μ d) Prod.snd) (G d) (zTwoStage d) ∧
        (∀ z' ∈ G d, IsTwoStageOptimal obj (Optimization.pmfVecExpect (μ d) Prod.fst,
            Optimization.pmfVecExpect (μ d) Prod.snd) (G d) z' →
          taskLoss (μ d) obj (zTwoStage d) ≤ taskLoss (μ d) obj z')) ∧
      Filter.Tendsto (fun d : ℕ ↦ let obj := elementwiseObjective (fun u ↦ u.1 * u.2) (f d) C
        taskLoss (μ d) obj (zTwoStage d) / taskLoss (μ d) obj (zE2E d))
        Filter.atTop Filter.atTop := by
  refine ⟨1, fun _ j z ↦ z j, fun d ↦ bilinearSet d (d / 2), fun d ↦ bilinearPMF 4 1 d (d / 2),
    fun d ↦ indIco d 0 (d / 2), fun d ↦ indIco d (d / 2) (d / 2), zero_lt_one, fun d _ ↦ ?_, ?_⟩
  · rcases bilinear_lp_core (C := 1) (N := 4) (ε := 1) (by norm_num) (by norm_num)
      (n := d) (m := d / 2) (Nat.mul_div_le d 2) with ⟨hS, _, _, _, hL₀, hSt, hE2E, hPr, hL₁, hM⟩
    exact ⟨hS, by dsimp only at hL₀ ⊢; linarith, hSt, hE2E, hPr,
      fun z' hz' hOpt' ↦ by rw [hL₁, (hM z' hz' hOpt').1]⟩
  · refine Filter.tendsto_atTop_mono (fun d : ℕ ↦ ?_)
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))
    rcases bilinear_lp_core (C := 1) (N := 4) (ε := 1) (by norm_num) (by norm_num)
      (n := d) (m := d / 2) (Nat.mul_div_le d 2) with ⟨_, _, _, _, hL₀, _, _, _, hL₁, _⟩
    dsimp only; rw [hL₁, hL₀]; have hcast : (d : ℝ) ≤ 1 + 2 * ((d / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : d ≤ 1 + 2 * (d / 2))
    linarith
/-! ### 2. End-to-End Optimality for Elementwise Objectives -/
private lemma measureTaskLoss_elementwiseObjective {d : ℕ} {Z : Type*}
    (μ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) [IsProbabilityMeasure μ] (γ : ℝ × ℝ → ℝ)
    (g : Fin d → Z → ℝ) (C : ℝ) (hInt : ∀ i : Fin d, Integrable (fun y ↦ γ (y.1 i, y.2 i)) μ)
    (z : Z) : measureTaskLoss μ (elementwiseObjective γ g C) z =
      ∑ i : Fin d, (∫ y, γ (y.1 i, y.2 i) ∂μ) * g i z + C := by
  rw [measureTaskLoss_apply]; simp only [elementwiseObjective_apply]
  rw [integral_add (integrable_finsetSum Finset.univ fun i _ ↦ (hInt i).mul_const (g i z))
    (integrable_const C),
    integral_finsetSum Finset.univ fun i _ ↦ (hInt i).mul_const (g i z), integral_const]
  simp only [probReal_univ, one_smul, integral_mul_const]
private lemma exists_le_integral_of_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {ψ : α → ℝ} (hψ : Integrable ψ μ) : ∃ y : α, ψ y ≤ ∫ u, ψ u ∂μ := by
  set m : ℝ := ∫ u, ψ u ∂μ; by_contra! hGt; let δ : α → ℝ := fun y ↦ ψ y - m
  have hsupp : Function.support δ = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ (sub_pos.mpr (hGt y)).ne'
  have hpos : 0 < ∫ y, δ y ∂μ := (integral_pos_iff_support_of_nonneg
    (fun y ↦ sub_nonneg.mpr (hGt y).le) (hψ.sub (integrable_const m))).mpr
    (by rw [hsupp, measure_univ]; exact zero_lt_one)
  have hzero : ∫ y, δ y ∂μ = 0 := by
    dsimp only [δ]; rw [integral_sub hψ (integrable_const m), integral_const]; simp [m]
  exact hpos.ne' hzero
private lemma taskLoss_elementwiseObjective_of_summable {d : ℕ} {Z : Type*}
    (μ : PMF ((Fin d → ℝ) × (Fin d → ℝ))) (γ : ℝ × ℝ → ℝ) (g : Fin d → Z → ℝ) (C : ℝ)
    (hSum : ∀ i : Fin d, Summable fun y ↦ (μ y).toReal * γ (y.1 i, y.2 i)) (z : Z) :
    taskLoss μ (elementwiseObjective γ g C) z =
      ∑ i : Fin d, pmfExpect μ (fun y ↦ γ (y.1 i, y.2 i)) * g i z + C := by
  have hT : ∀ i : Fin d, Summable fun y ↦ (μ y).toReal * (γ (y.1 i, y.2 i) * g i z) :=
    fun i ↦ by simp_rw [← mul_assoc]; exact (hSum i).mul_right (g i z)
  have hFS : Summable fun y ↦ (μ y).toReal * ∑ i : Fin d, γ (y.1 i, y.2 i) * g i z := by
    simp_rw [Finset.mul_sum]; exact summable_sum fun i _ ↦ hT i
  rw [taskLoss_apply, stochasticLoss_apply]; simp only [elementwiseObjective_apply]
  rw [pmfExpect_add μ hFS ((ENNReal.summable_toReal μ.tsum_coe_ne_top).mul_right C),
    pmfExpect_finset_sum Finset.univ μ _ (fun i _ ↦ hT i), pmfExpect_const]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ pmfExpect_mul_const μ _ (g i z)
private lemma exists_le_pmfExpect_of_summable {α : Type*} (μ : PMF α) {ψ : α → ℝ}
    (hψ : Summable fun y ↦ (μ y).toReal * ψ y) : ∃ y : α, ψ y ≤ pmfExpect μ ψ := by
  set m : ℝ := pmfExpect μ ψ; by_contra! hGt; obtain ⟨y₀, hy₀⟩ := PMF.support_nonempty μ
  have hC := (ENNReal.summable_toReal μ.tsum_coe_ne_top).mul_right m
  have hle := (hψ.sub hC).le_tsum y₀ fun y _ ↦ by
    change 0 ≤ (μ y).toReal * ψ y - (μ y).toReal * m; rw [← mul_sub]
    exact mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hGt y).le)
  have hpos : 0 < (μ y₀).toReal * ψ y₀ - (μ y₀).toReal * m := by
    rw [← mul_sub]; exact mul_pos
      (ENNReal.toReal_pos ((PMF.mem_support_iff μ y₀).mp hy₀) (μ.apply_ne_top y₀))
      (sub_pos.mpr (hGt y₀))
  have hz : (∑' y, ((μ y).toReal * ψ y - (μ y).toReal * m)) = 0 := by
    rw [hψ.tsum_sub hC, ← pmfExpect_apply, ← pmfExpect_apply, pmfExpect_const, sub_self]
  linarith
private lemma measure_loss_eq_of_e2e_match {Y Z : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {obj : Y → Z → ℝ} {G : Set Z} {yHat : Y}
    (hEq : ∀ z : Z, twoStageProxyLoss obj yHat z = measureTaskLoss μ obj z) :
    ∀ zStar ∈ G, ∀ zE2E ∈ G, IsMeasureStochasticOptimal μ obj G zStar →
      IsMeasureEndToEndOptimal μ obj G zE2E →
      measureTaskLoss μ obj zStar = measureTaskLoss μ obj zE2E :=
  fun zStar hzStarG zE2E hzE2EG hStoch hE2E ↦ le_antisymm
    ((isMeasureStochasticOptimal_iff.1 hStoch).2 zE2E hzE2EG)
    ((isMeasureEndToEndOptimal_iff.1 hE2E).2.2 yHat zStar hzStarG
      ((isTwoStageOptimal_iff_isMeasureStochasticOptimal_of_eqOn
        fun w _ ↦ (twoStageProxyLoss_apply _ _ w).symm.trans (hEq w)).2 hStoch))
private lemma pmf_loss_eq_of_e2e_match {Y Z : Type*} {μ : PMF Y} {obj : Y → Z → ℝ} {G : Set Z}
    {yHat : Y} (hEq : ∀ z : Z, twoStageProxyLoss obj yHat z = taskLoss μ obj z) :
    ∀ zStar ∈ G, ∀ zE2E ∈ G, IsStochasticOptimal μ obj G zStar →
      IsEndToEndOptimal μ obj G zE2E → taskLoss μ obj zStar = taskLoss μ obj zE2E :=
  fun zStar hzStarG zE2E hzE2EG hStoch hE2E ↦ le_antisymm
    ((isStochasticOptimal_iff.1 hStoch).2 zE2E hzE2EG)
    ((isEndToEndOptimal_iff.1 hE2E).2.2 yHat zStar hzStarG
      ((isTwoStageOptimal_iff_isStochasticOptimal_of_eqOn
        fun w _ ↦ (twoStageProxyLoss_apply _ _ w).symm.trans (hEq w)).2 hStoch))
/-- End-to-end optimality under range attainment on general probability measures. -/
theorem lemma_linear_e2e_mem_range {d : ℕ} {Z : Type*}
    (μ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) [IsProbabilityMeasure μ] (γ : ℝ × ℝ → ℝ)
    (g : Fin d → Z → ℝ) (C : ℝ) (G : Set Z)
    (hInt : ∀ i : Fin d, Integrable (fun y ↦ γ (y.1 i, y.2 i)) μ)
    (hRange : ∀ i : Fin d, (∫ y, γ (y.1 i, y.2 i) ∂μ) ∈ Set.range γ) :
    (∃ yHat, ∀ z : Z, twoStageProxyLoss (elementwiseObjective γ g C) yHat z =
      measureTaskLoss μ (elementwiseObjective γ g C) z) ∧
    (∀ zStar ∈ G, IsMeasureStochasticOptimal μ (elementwiseObjective γ g C) G zStar →
      IsMeasureEndToEndOptimal μ (elementwiseObjective γ g C) G zStar) ∧
    ∀ zStar ∈ G, ∀ zE2E ∈ G, IsMeasureStochasticOptimal μ (elementwiseObjective γ g C) G zStar →
      IsMeasureEndToEndOptimal μ (elementwiseObjective γ g C) G zE2E →
      measureTaskLoss μ (elementwiseObjective γ g C) zStar =
        measureTaskLoss μ (elementwiseObjective γ g C) zE2E := by
  choose u hu using hRange; have hEq : ∀ z : Z, twoStageProxyLoss (elementwiseObjective γ g C)
      (fun i ↦ (u i).1, fun i ↦ (u i).2) z = measureTaskLoss μ (elementwiseObjective γ g C) z :=
    fun z ↦ by rw [twoStageProxyLoss_apply, elementwiseObjective_apply,
      measureTaskLoss_elementwiseObjective μ γ g C hInt z]; congr 1
               exact Finset.sum_congr rfl fun i _ ↦ by
                 rw [show ((u i).1, (u i).2) = u i from rfl, hu i]
  exact ⟨⟨_, hEq⟩, fun _ hzG hzOpt ↦ isMeasureEndToEndOptimal_of_isMeasureStochasticOptimal_of_eq
    hzG hzOpt fun z ↦ (twoStageProxyLoss_apply _ _ z).symm.trans (hEq z),
    measure_loss_eq_of_e2e_match hEq⟩
/-- End-to-end optimality for multiplicative coupling $\gamma(u_1, u_2) = u_1 u_2$. -/
theorem lemma_linear_e2e_mul {d : ℕ} {Z : Type*}
    (μ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) [IsProbabilityMeasure μ] (g : Fin d → Z → ℝ)
    (C : ℝ) (G : Set Z) (hInt : ∀ i : Fin d, Integrable (fun y ↦ y.1 i * y.2 i) μ) :
    let obj := elementwiseObjective (fun u ↦ u.1 * u.2) g C
    let yHat : (Fin d → ℝ) × (Fin d → ℝ) := (fun i ↦ ∫ y, y.1 i * y.2 i ∂μ, fun _ ↦ 1)
    (∀ z : Z, twoStageProxyLoss obj yHat z = measureTaskLoss μ obj z) ∧
    (∀ zStar ∈ G, IsMeasureStochasticOptimal μ obj G zStar →
      IsMeasureEndToEndOptimal μ obj G zStar) ∧
    ∀ zStar ∈ G, ∀ zE2E ∈ G, IsMeasureStochasticOptimal μ obj G zStar →
      IsMeasureEndToEndOptimal μ obj G zE2E →
      measureTaskLoss μ obj zStar = measureTaskLoss μ obj zE2E := by
  intro obj yHat; have hEq : ∀ z : Z, twoStageProxyLoss obj yHat z = measureTaskLoss μ obj z :=
    fun z ↦ by rw [twoStageProxyLoss_apply, measureTaskLoss_elementwiseObjective μ _ g C hInt z]
               simp [obj, yHat]
  exact ⟨hEq, fun _ hzG hzOpt ↦ isMeasureEndToEndOptimal_of_isMeasureStochasticOptimal_of_eq
    hzG hzOpt fun z ↦ (twoStageProxyLoss_apply _ _ z).symm.trans (hEq z),
    measure_loss_eq_of_e2e_match hEq⟩
/-- Discrete `PMF` counterpart of `lemma_linear_e2e_mul` under summability. -/
theorem lemma_linear_e2e_mul_pmf {d : ℕ} {Z : Type*} (μ : PMF ((Fin d → ℝ) × (Fin d → ℝ)))
    (g : Fin d → Z → ℝ) (C : ℝ) (G : Set Z)
    (hSum : ∀ i : Fin d, Summable fun y ↦ (μ y).toReal * (y.1 i * y.2 i)) :
    let obj := elementwiseObjective (fun u ↦ u.1 * u.2) g C
    let yHat : (Fin d → ℝ) × (Fin d → ℝ) :=
      (fun i ↦ pmfExpect μ (fun y ↦ y.1 i * y.2 i), fun _ ↦ 1)
    (∀ z : Z, twoStageProxyLoss obj yHat z = taskLoss μ obj z) ∧
    (∀ zStar ∈ G, IsStochasticOptimal μ obj G zStar → IsEndToEndOptimal μ obj G zStar) ∧
    ∀ zStar ∈ G, ∀ zE2E ∈ G, IsStochasticOptimal μ obj G zStar →
      IsEndToEndOptimal μ obj G zE2E → taskLoss μ obj zStar = taskLoss μ obj zE2E := by
  intro obj yHat; have hEq : ∀ z : Z, twoStageProxyLoss obj yHat z = taskLoss μ obj z :=
    fun z ↦ by rw [twoStageProxyLoss_apply,
      taskLoss_elementwiseObjective_of_summable μ _ g C hSum z]; simp [obj, yHat]
  exact ⟨hEq, fun _ hzG hzOpt ↦ isEndToEndOptimal_of_isStochasticOptimal_of_eq hzG hzOpt
    fun z ↦ (twoStageProxyLoss_apply _ _ z).symm.trans (hEq z), pmf_loss_eq_of_e2e_match hEq⟩
/-- End-to-end optimality for continuous $\gamma$ on general probability measures. -/
theorem lemma_linear_e2e_continuous {d : ℕ} {Z : Type*}
    (μ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) [IsProbabilityMeasure μ] {γ : ℝ × ℝ → ℝ}
    (hγ : Continuous γ) (g : Fin d → Z → ℝ) (C : ℝ) (G : Set Z)
    (hInt : ∀ i : Fin d, Integrable (fun y ↦ γ (y.1 i, y.2 i)) μ) :
    (∀ i : Fin d, (∫ y, γ (y.1 i, y.2 i) ∂μ) ∈ Set.range γ) ∧
    (∃ yHat, ∀ z : Z, twoStageProxyLoss (elementwiseObjective γ g C) yHat z =
      measureTaskLoss μ (elementwiseObjective γ g C) z) ∧
    (∀ zStar ∈ G, IsMeasureStochasticOptimal μ (elementwiseObjective γ g C) G zStar →
      IsMeasureEndToEndOptimal μ (elementwiseObjective γ g C) G zStar) ∧
    ∀ zStar ∈ G, ∀ zE2E ∈ G, IsMeasureStochasticOptimal μ (elementwiseObjective γ g C) G zStar →
      IsMeasureEndToEndOptimal μ (elementwiseObjective γ g C) G zE2E →
      measureTaskLoss μ (elementwiseObjective γ g C) zStar =
        measureTaskLoss μ (elementwiseObjective γ g C) zE2E := by
  have hRange : ∀ i : Fin d, (∫ y, γ (y.1 i, y.2 i) ∂μ) ∈ Set.range γ := fun i ↦ by
    obtain ⟨yMin, hyMin⟩ := exists_le_integral_of_integrable μ (hInt i); obtain ⟨yMax, hyMax⟩ :=
      exists_le_integral_of_integrable μ (ψ := fun y ↦ -γ (y.1 i, y.2 i)) (hInt i).neg
    rw [integral_neg] at hyMax
    exact intermediate_value_univ₂ (a := (yMin.1 i, yMin.2 i)) (b := (yMax.1 i, yMax.2 i))
      hγ continuous_const hyMin (by linarith)
  exact ⟨hRange, lemma_linear_e2e_mem_range μ γ g C G hInt hRange⟩
/-- Discrete `PMF` counterpart of `lemma_linear_e2e_continuous` under summability. -/
theorem lemma_linear_e2e_continuous_pmf {d : ℕ} {Z : Type*} (μ : PMF ((Fin d → ℝ) × (Fin d → ℝ)))
    {γ : ℝ × ℝ → ℝ} (hγ : Continuous γ) (g : Fin d → Z → ℝ) (C : ℝ) (G : Set Z)
    (hSum : ∀ i : Fin d, Summable fun y ↦ (μ y).toReal * γ (y.1 i, y.2 i)) :
    (∀ i : Fin d, pmfExpect μ (fun y ↦ γ (y.1 i, y.2 i)) ∈ Set.range γ) ∧
    (∃ yHat, ∀ z : Z, twoStageProxyLoss (elementwiseObjective γ g C) yHat z =
      taskLoss μ (elementwiseObjective γ g C) z) ∧
    (∀ zStar ∈ G, IsStochasticOptimal μ (elementwiseObjective γ g C) G zStar →
      IsEndToEndOptimal μ (elementwiseObjective γ g C) G zStar) ∧
    ∀ zStar ∈ G, ∀ zE2E ∈ G, IsStochasticOptimal μ (elementwiseObjective γ g C) G zStar →
      IsEndToEndOptimal μ (elementwiseObjective γ g C) G zE2E →
      taskLoss μ (elementwiseObjective γ g C) zStar =
        taskLoss μ (elementwiseObjective γ g C) zE2E := by
  have hRange : ∀ i : Fin d, pmfExpect μ (fun y ↦ γ (y.1 i, y.2 i)) ∈ Set.range γ := fun i ↦ by
    obtain ⟨yMin, hyMin⟩ := exists_le_pmfExpect_of_summable μ (hSum i)
    obtain ⟨yMax, hyMax⟩ := exists_le_pmfExpect_of_summable μ
      (show Summable fun y ↦ (μ y).toReal * (-γ (y.1 i, y.2 i)) by
        simp_rw [mul_neg]; exact (hSum i).neg)
    simp only [pmfExpect_apply, mul_neg, tsum_neg] at hyMax
    exact intermediate_value_univ₂ (a := (yMin.1 i, yMin.2 i)) (b := (yMax.1 i, yMax.2 i))
      hγ continuous_const hyMin (by rw [pmfExpect_apply]; linarith)
  obtain ⟨u, hu⟩ := Classical.axiomOfChoice hRange
  have hEq : ∀ z : Z, twoStageProxyLoss (elementwiseObjective γ g C)
      (fun i ↦ (u i).1, fun i ↦ (u i).2) z = taskLoss μ (elementwiseObjective γ g C) z :=
    fun z ↦ by rw [twoStageProxyLoss_apply, elementwiseObjective_apply,
      taskLoss_elementwiseObjective_of_summable μ γ g C hSum z]; congr 1
               exact Finset.sum_congr rfl fun i _ ↦ by
                 rw [show ((u i).1, (u i).2) = u i from rfl, hu i]
  exact ⟨hRange, ⟨_, hEq⟩, fun _ hzG hzOpt ↦ isEndToEndOptimal_of_isStochasticOptimal_of_eq
    hzG hzOpt fun z ↦ (twoStageProxyLoss_apply _ _ z).symm.trans (hEq z),
    pmf_loss_eq_of_e2e_match hEq⟩
/-! ### 3. Affine Bivariate Characterization by Expectation Commutation -/
private def mkBivAff (a b c : ℝ) : (ℝ × ℝ) →ᵃ[ℝ] ℝ := ⟨fun u ↦ a * u.1 + b * u.2 + c,
  ⟨⟨fun u ↦ a * u.1 + b * u.2, fun _ _ ↦ by simp; ring⟩, fun _ _ ↦ by simp; ring⟩,
  fun _ _ ↦ by dsimp; ring⟩
private lemma exists_mul_of_midpoint_and_unit_smul (γ : ℝ × ℝ → ℝ) (hMid : ∀ u v : ℝ × ℝ,
      γ ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) = (1 / 2 : ℝ) * γ u + (1 / 2 : ℝ) * γ v)
    (hUnit : ∀ (u : ℝ × ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 → γ (t • u) = (1 - t) * γ 0 + t * γ u) :
    ∃ a b c : ℝ, ∀ u : ℝ × ℝ, γ u = a * u.1 + b * u.2 + c := by
  let φ : ℝ × ℝ → ℝ := fun u ↦ γ u - γ 0
  have hφAdd : ∀ u v : ℝ × ℝ, φ (u + v) = φ u + φ v := fun u v ↦ by
    have h1 := hUnit (u + v) (1 / 2) (by norm_num) (by norm_num); have h2 := hMid u v
    rw [smul_add] at h1; simp only [φ] at h1 ⊢; linarith
  let φHom : (ℝ × ℝ) →+ ℝ := ⟨⟨φ, sub_self (γ 0)⟩, hφAdd⟩
  have hφPos : ∀ (r : ℝ) (u : ℝ × ℝ), 0 < r → φ (r • u) = r * φ u := fun r u hr ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge r; have hnPos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    let t : ℝ := r / ((n + 1 : ℕ) : ℝ)
    have hNat : φ ((n + 1 : ℕ) • (t • u)) = ((n + 1 : ℕ) : ℝ) * φ (t • u) := by
      have h := φHom.map_nsmul (n + 1) (t • u); (conv_rhs at h => rw [nsmul_eq_mul]); exact h
    have hRew : ((n + 1 : ℕ) • (t • u)) = r • u := by
      rw [← Nat.cast_smul_eq_nsmul ℝ (n + 1), smul_smul, mul_div_cancel₀ _ hnPos.ne']
    have hUnitT : φ (t • u) = t * φ u := by
      have h := hUnit u t (div_nonneg hr.le hnPos.le) ((div_le_one hnPos).2
        (by linarith [hn, show (n : ℝ) ≤ (n + 1 : ℕ) by exact_mod_cast Nat.le_succ n]))
      simp only [φ]; linarith
    rw [← hRew, hNat, hUnitT]; simp only [t]; field_simp [hnPos.ne']
  have hφSmul : ∀ (r : ℝ) (u : ℝ × ℝ), φ (r • u) = r * φ u := fun r u ↦ by
    rcases lt_trichotomy r 0 with hrNeg | rfl | hrPos
    · have hNeg : φ (r • u) = -φ ((-r) • u) := by
        have h := φHom.map_neg ((-r) • u); (conv_lhs at h => rw [neg_smul, neg_neg]); exact h
      rw [hNeg, hφPos (-r) u (neg_pos.mpr hrNeg)]; ring
    · simp [φ]
    · exact hφPos r u hrPos
  refine ⟨φ (1, 0), φ (0, 1), γ 0, fun u ↦ ?_⟩
  have hu : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hDecomp := hφAdd (u.1 • (1, 0)) (u.2 • (0, 1))
  rw [← hu, hφSmul, hφSmul] at hDecomp; dsimp only [φ] at hDecomp; linarith
/-- Coordinate characterization of `Convexity.IsAffineMap ℝ γ` as $a u_1 + b u_2 + c$. -/
theorem isAffineMap_iff_exists_mul {γ : ℝ × ℝ → ℝ} :
    IsAffineMap ℝ γ ↔ ∃ a b c : ℝ, ∀ u : ℝ × ℝ, γ u = a * u.1 + b * u.2 + c := by
  refine ⟨fun hγ ↦ exists_mul_of_midpoint_and_unit_smul γ (fun u v ↦ ?_)
    (fun u t ht0 ht1 ↦ ?_), fun ⟨a, b, c, h⟩ ↦ (funext h) ▸ (mkBivAff a b c).isAffineMap⟩
  · simpa [smul_eq_mul] using hγ.map_smul_add_smul (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) u v
  · simpa [smul_eq_mul] using hγ.map_smul_add_smul (a := 1 - t) (b := t)
      (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t) 0 u
/-- Equivalence between `Convexity.IsAffineMap ℝ γ` and realization by `(ℝ × ℝ) →ᵃ[ℝ] ℝ`. -/
theorem isAffineMap_iff_exists_affineMap {γ : ℝ × ℝ → ℝ} :
    IsAffineMap ℝ γ ↔ ∃ L : (ℝ × ℝ) →ᵃ[ℝ] ℝ, ⇑L = γ :=
  ⟨fun hγ ↦ let ⟨a, b, c, h⟩ := isAffineMap_iff_exists_mul.mp hγ
            ⟨mkBivAff a b c, (funext h).symm⟩, fun ⟨L, hL⟩ ↦ hL ▸ L.isAffineMap⟩
/-- Expectation-commutation characterization of affine bivariate kernels. -/
theorem lemma_lin {γ : ℝ × ℝ → ℝ} : IsAffineMap ℝ γ ↔ ∀ (μ : PMF (ℝ × ℝ)), μ.support.Finite →
    pmfExpect μ γ = γ (pmfExpect μ Prod.fst, pmfExpect μ Prod.snd) := by
  rw [isAffineMap_iff_exists_mul]; constructor
  · rintro ⟨a, b, c, h⟩ μ hμ; have hs := summable_pmfExpect_of_finite_support hμ
    rw [show γ = fun u : ℝ × ℝ ↦ (a * u.1 + b * u.2) + c from funext h,
      pmfExpect_add μ (hs _) (hs _), pmfExpect_add μ (hs _) (hs _),
      pmfExpect_const_mul, pmfExpect_const_mul, pmfExpect_const]
  · intro hExpect; refine exists_mul_of_midpoint_and_unit_smul γ (fun u v ↦ ?_)
      (fun u t ht0 ht1 ↦ ?_)
    · have hEq := hExpect (twoPointPMF v u (1 / 2) (by norm_num) (by norm_num))
        (support_twoPointPMF_finite v u (1 / 2) (by norm_num) (by norm_num))
      rw [pmfExpect_twoPointPMF, pmfExpect_twoPointPMF, pmfExpect_twoPointPMF,
        show ((1 - (1 / 2 : ℝ)) * u.1 + (1 / 2 : ℝ) * v.1,
              (1 - (1 / 2 : ℝ)) * u.2 + (1 / 2 : ℝ) * v.2) =
          (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v from by ext <;> dsimp <;> ring] at hEq; linarith
    · have hEq := hExpect (twoPointPMF u (0 : ℝ × ℝ) t ht0 ht1)
        (support_twoPointPMF_finite u (0 : ℝ × ℝ) t ht0 ht1)
      rw [pmfExpect_twoPointPMF, pmfExpect_twoPointPMF, pmfExpect_twoPointPMF,
        show ((1 - t) * (0 : ℝ × ℝ).1 + t * u.1, (1 - t) * (0 : ℝ × ℝ).2 + t * u.2) =
          t • u from by ext <;> dsimp <;> ring] at hEq; exact hEq.symm
/-- Homogeneous linear specialization of `lemma_lin` when $\gamma(0, 0) = 0$. -/
theorem lemma_lin_homogeneous {γ : ℝ × ℝ → ℝ} (h0 : γ 0 = 0) :
    (∃ L : (ℝ × ℝ) →ₗ[ℝ] ℝ, ⇑L = γ) ↔ ∀ (μ : PMF (ℝ × ℝ)), μ.support.Finite →
      pmfExpect μ γ = γ (pmfExpect μ Prod.fst, pmfExpect μ Prod.snd) := by
  rw [← lemma_lin, isAffineMap_iff_exists_mul]; constructor
  · rintro ⟨L, rfl⟩; refine ⟨L (1, 0), L (0, 1), 0, fun u ↦ ?_⟩
    have hu : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    (conv_lhs => rw [hu, map_add, map_smul, map_smul]); simp only [smul_eq_mul, add_zero]; ring
  · rintro ⟨a, b, c, h⟩; have hc : c = 0 := by simpa [h0] using (h 0).symm
    exact ⟨(mkBivAff a b 0).linear, funext fun u ↦ by dsimp [mkBivAff]; rw [h u, hc, add_zero]⟩
/-! ### 4. Universal Strict Two-Stage Suboptimality for Non-Affine Kernels -/
private lemma exists_line_nonaffine_of_not_isAffineMap {γ : ℝ × ℝ → ℝ}
    (hNotAff : ¬ IsAffineMap ℝ γ) : ∃ (a b : ℝ × ℝ) (t₀ : ℝ), 0 < t₀ ∧ t₀ < 1 ∧
      γ ((1 - t₀) • a + t₀ • b) ≠ (1 - t₀) * γ a + t₀ * γ b := by
  by_contra! hAll; apply hNotAff; rw [isAffineMap_iff_exists_mul]
  refine exists_mul_of_midpoint_and_unit_smul γ (fun u v ↦ ?_) (fun u t ht0 ht1 ↦ ?_)
  · have h := hAll u v (1 / 2) (by norm_num) (by norm_num); norm_num at h; exact h
  · rcases eq_or_lt_of_le ht0 with rfl | ht0Pos; · simp
    rcases eq_or_lt_of_le ht1 with rfl | ht1Lt; · simp
    simpa using hAll 0 u t ht0Pos ht1Lt
private lemma pmfExpect_affine_1d {μ : PMF ℝ} (hμ : μ.support.Finite) (c d : ℝ) :
    pmfExpect μ (fun t ↦ (1 - t) * c + t * d) =
      (1 - pmfExpect μ id) * c + pmfExpect μ id * d := by
  have hs := summable_pmfExpect_of_finite_support hμ
  rw [show (fun t : ℝ ↦ (1 - t) * c + t * d) = fun t ↦ c + (d - c) * t from
    funext fun _ ↦ by ring, pmfExpect_add μ (hs _) (hs _), pmfExpect_const, pmfExpect_const_mul]
  change c + (d - c) * pmfExpect μ id = _; ring
private lemma exists_1d_gap_of_lt (ψ : ℝ → ℝ) {t₀ : ℝ} (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1)
    (hψ0 : ψ 0 ≤ (1 - t₀) * ψ 0 + t₀ * ψ 1) (hLt : (1 - t₀) * ψ 0 + t₀ * ψ 1 < ψ t₀) :
    ∃ μ₀ μ₁ : PMF ℝ, μ₀.support.Finite ∧ μ₁.support.Finite ∧
      pmfExpect μ₀ ψ < pmfExpect μ₁ ψ ∧ ψ (pmfExpect μ₁ id) < ψ (pmfExpect μ₀ id) := by
  let E : ℝ := (1 - t₀) * ψ 0 + t₀ * ψ 1; let M : ℝ := ψ t₀
  let μ₀ : PMF ℝ := twoPointPMF 1 0 t₀ ht₀0.le ht₀1.le
  have hOS : μ₀.support.Finite := support_twoPointPMF_finite 1 0 t₀ ht₀0.le ht₀1.le
  have hOE : pmfExpect μ₀ ψ = E := pmfExpect_twoPointPMF 1 0 t₀ ht₀0.le ht₀1.le ψ
  have hOM : pmfExpect μ₀ id = t₀ := by rw [pmfExpect_twoPointPMF]; simp
  by_cases hBet : ∃ s : ℝ, E < ψ s ∧ ψ s < M
  · obtain ⟨s, hs1, hs2⟩ := hBet; exact ⟨μ₀, PMF.pure s, hOS, by simp,
      by rw [hOE, pmfExpect_pure]; exact hs1, by rw [hOM, pmfExpect_pure]; exact hs2⟩
  · have hGap : ∀ s : ℝ, ψ s ≤ E ∨ M ≤ ψ s :=
      fun s ↦ by by_contra! hNot; exact hBet ⟨s, hNot.1, hNot.2⟩
    by_cases hNeg : ∃ tN : ℝ, tN < 0 ∧ M ≤ ψ tN
    · obtain ⟨tN, htN, hψN⟩ := hNeg; have hD : 0 < t₀ - tN := by linarith
      let θ : ℝ := (-tN) / (t₀ - tN); have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hD.le
      have hθ1 : θ ≤ 1 := (div_le_one hD).2 (by linarith)
      have hNM := mul_le_mul_of_nonneg_left hψN (sub_nonneg.2 hθ1)
      refine ⟨μ₀, twoPointPMF t₀ tN θ hθ0 hθ1, hOS, support_twoPointPMF_finite t₀ tN θ hθ0 hθ1,
        by rw [hOE, pmfExpect_twoPointPMF]; nlinarith, ?_⟩
      rw [hOM, pmfExpect_twoPointPMF, show (1 - θ) * id tN + θ * id t₀ = 0 by
        simp only [id_eq, θ]; field_simp [hD.ne']; ring]; exact lt_of_le_of_lt hψ0 hLt
    · have hNegLe : ∀ tN : ℝ, tN < 0 → ψ tN ≤ E :=
        fun tN htN ↦ (hGap tN).resolve_right fun h ↦ hNeg ⟨tN, htN, h⟩
      let S₀ : Set ℝ := {t ∈ Set.Icc (0 : ℝ) t₀ | M ≤ ψ t}
      have hBdd : BddBelow S₀ := ⟨0, fun _ ht ↦ ht.1.1⟩
      have hNe : S₀.Nonempty := ⟨t₀, ⟨⟨ht₀0.le, le_rfl⟩, le_rfl⟩⟩; let tS := sInf S₀
      have htSL : tS ≤ t₀ := csInf_le hBdd ⟨⟨ht₀0.le, le_rfl⟩, le_rfl⟩
      have hLtS : ∀ t : ℝ, 0 ≤ t → t < tS → ψ t ≤ E := fun t ht0 htLt ↦
        (hGap t).resolve_right fun h ↦ notMem_of_lt_csInf htLt hBdd ⟨⟨ht0, htLt.le.trans htSL⟩, h⟩
      have hN1 := hNegLe (-1) (by norm_num); have hD0 : 0 < M - ψ (-1) := by linarith
      let θ : ℝ := 1 - (M - E) / (2 * (M - ψ (-1)))
      have hθ0 : 0 < θ := sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))
      have hθ1 : θ < 1 := sub_lt_self 1 (div_pos (by linarith) (by linarith))
      have hConv : E < (1 - θ) * ψ (-1) + θ * M := by
        have : (1 - θ) * ψ (-1) + θ * M = (E + M) / 2 := by dsimp [θ]; field_simp [hD0.ne']; ring
        linarith
      have hS0 : 0 ≤ tS := le_csInf hNe fun _ ht ↦ ht.1.1
      obtain ⟨tR, htRM, htRL⟩ := exists_lt_of_csInf_lt hNe
        (lt_add_of_pos_right tS (by positivity : (0 : ℝ) < ((1 - θ) / θ) * (tS + 1)))
      refine ⟨μ₀, twoPointPMF tR (-1) θ hθ0.le hθ1.le, hOS,
        support_twoPointPMF_finite tR (-1) θ hθ0.le hθ1.le,
        by rw [hOE, pmfExpect_twoPointPMF]; nlinarith [htRM.2, hConv], ?_⟩
      rw [hOM, pmfExpect_twoPointPMF]; have hMul : θ * (tR - tS) < (1 - θ) * (tS + 1) := calc
        θ * (tR - tS) < θ * (((1 - θ) / θ) * (tS + 1)) :=
          mul_lt_mul_of_pos_left (by linarith) hθ0
        _ = (1 - θ) * (tS + 1) := by field_simp [hθ0.ne']
      have hMLt : (1 - θ) * id (-1) + θ * id tR < tS := by simp only [id_eq]; linarith
      exact lt_of_le_of_lt (if hSg : (1 - θ) * id (-1) + θ * id tR < 0 then hNegLe _ hSg
        else hLtS _ (not_lt.1 hSg) hMLt) hLt
private lemma exists_1d_gap_of_gt (φ : ℝ → ℝ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (hLt : (1 - s₀) * φ 0 + s₀ * φ 1 < φ s₀) :
    ∃ μ₀ μ₁ : PMF ℝ, μ₀.support.Finite ∧ μ₁.support.Finite ∧
      pmfExpect μ₀ φ < pmfExpect μ₁ φ ∧ φ (pmfExpect μ₁ id) < φ (pmfExpect μ₀ id) := by
  by_cases hφ0 : φ 0 ≤ (1 - s₀) * φ 0 + s₀ * φ 1; · exact exists_1d_gap_of_lt φ hs₀0 hs₀1 hφ0 hLt
  have hφ1 : φ 1 ≤ (1 - s₀) * φ 0 + s₀ * φ 1 := by
    have hNot := not_le.1 hφ0; by_contra! hGt; exact lt_irrefl _ <| calc
      (1 - s₀) * φ 0 + s₀ * φ 1 = (1 - s₀) * ((1 - s₀) * φ 0 + s₀ * φ 1) +
          s₀ * ((1 - s₀) * φ 0 + s₀ * φ 1) := by ring
      _ < (1 - s₀) * φ 0 + s₀ * φ 1 :=
        add_lt_add (mul_lt_mul_of_pos_left hNot (by linarith)) (mul_lt_mul_of_pos_left hGt hs₀0)
  obtain ⟨μ₀, μ₁, hS₀, hS₁, hE, hM⟩ :=
    exists_1d_gap_of_lt (fun t ↦ φ (1 - t)) (sub_pos.2 hs₀1) (sub_lt_self 1 hs₀0)
      (by simp only [sub_zero, sub_self, sub_sub_cancel]; linarith)
      (by simp only [sub_zero, sub_self, sub_sub_cancel]; linarith)
  refine ⟨μ₀.map (fun t ↦ 1 - t), μ₁.map (fun t ↦ 1 - t), PMF.support_map _ μ₀ ▸ hS₀.image _,
    PMF.support_map _ μ₁ ▸ hS₁.image _,
    by rwa [pmfExpect_map_of_finite_support hS₀, pmfExpect_map_of_finite_support hS₁], ?_⟩
  rw [pmfExpect_map_of_finite_support hS₀, pmfExpect_map_of_finite_support hS₁]
  have hR0 := pmfExpect_affine_1d hS₀ 1 0; have hR1 := pmfExpect_affine_1d hS₁ 1 0
  simp only [id_eq, mul_one, mul_zero, add_zero] at hR0 hR1 ⊢; rwa [hR0, hR1]
private lemma exists_1d_gap_of_ne (ψ : ℝ → ℝ) {t₀ : ℝ} (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1)
    (hNe : ψ t₀ ≠ (1 - t₀) * ψ 0 + t₀ * ψ 1) :
    ∃ μ₀ μ₁ : PMF ℝ, μ₀.support.Finite ∧ μ₁.support.Finite ∧
      pmfExpect μ₀ ψ < pmfExpect μ₁ ψ ∧ ψ (pmfExpect μ₁ id) < ψ (pmfExpect μ₀ id) := by
  rcases lt_or_gt_of_ne hNe with hLt | hGt
  · obtain ⟨μ₀, μ₁, hS₀, hS₁, hE, hM⟩ :=
      exists_1d_gap_of_gt (fun t ↦ -ψ t) ht₀0 ht₀1 (by linarith)
    refine ⟨μ₁, μ₀, hS₁, hS₀, ?_, by linarith⟩
    simp only [pmfExpect_apply, mul_neg, tsum_neg] at hE ⊢; linarith
  · exact exists_1d_gap_of_gt ψ ht₀0 ht₀1 hGt
private def embedPair (d : ℕ) (u v : ℝ × ℝ) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (fun i ↦ if (i : ℕ) = 0 then u.1 else v.1, fun i ↦ if (i : ℕ) = 0 then u.2 else v.2)
/-- Universal strict two-stage suboptimality for non-affine $\gamma$ when $d \ge 2$. -/
theorem thm_two_stage_gap (γ : ℝ × ℝ → ℝ) (hNotAff : ¬ IsAffineMap ℝ γ) (d : ℕ) (hd : 2 ≤ d) :
    ∃ (μ : PMF ((Fin d → ℝ) × (Fin d → ℝ))) (g : Fin d → (Fin d → ℝ) → ℝ)
      (G : Set (Fin d → ℝ)) (zStar zTwoStage : Fin d → ℝ),
      μ.support.Finite ∧ G.Nonempty ∧ zStar ∈ G ∧ zTwoStage ∈ G ∧
      IsStochasticOptimal μ (elementwiseObjective γ g 0) G zStar ∧
      IsTwoStageOptimal (elementwiseObjective γ g 0)
        (pmfVecExpect μ Prod.fst, pmfVecExpect μ Prod.snd) G zTwoStage ∧
      ∀ z' ∈ G, IsTwoStageOptimal (elementwiseObjective γ g 0)
        (pmfVecExpect μ Prod.fst, pmfVecExpect μ Prod.snd) G z' →
        taskLoss μ (elementwiseObjective γ g 0) zStar <
          taskLoss μ (elementwiseObjective γ g 0) z' := by
  obtain ⟨a, b, t₀, ht₀0, ht₀1, hLine⟩ := exists_line_nonaffine_of_not_isAffineMap hNotAff
  let L : ℝ → ℝ × ℝ := fun t ↦ (1 - t) • a + t • b; obtain ⟨μ₀, μ₁, hS₀, hS₁, hE, hM⟩ :=
    exists_1d_gap_of_ne (fun t ↦ γ (L t)) ht₀0 ht₀1 (by simpa [L] using hLine)
  have hMeanL : ∀ μ : PMF ℝ, μ.support.Finite →
      (pmfExpect (μ.map L) Prod.fst, pmfExpect (μ.map L) Prod.snd) = L (pmfExpect μ id) :=
    fun μ hμ ↦ by rw [pmfExpect_map_of_finite_support hμ, pmfExpect_map_of_finite_support hμ]
                  exact Prod.ext (pmfExpect_affine_1d hμ a.1 b.1) (pmfExpect_affine_1d hμ a.2 b.2)
  let μ := (μ₀.map L).bind fun u ↦ (μ₁.map L).map fun v ↦ embedPair d u v
  have hSupp : μ.support.Finite := PMF.support_bind (μ₀.map L) _ ▸
    (PMF.support_map L μ₀ ▸ hS₀.image L).biUnion fun _ _ ↦
      PMF.support_map _ (μ₁.map L) ▸ (PMF.support_map L μ₁ ▸ hS₁.image L).image _
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have hBind : ∀ (i : Fin d) (κ : ℝ × ℝ → PMF (ℝ × ℝ)),
      (∀ u, ((μ₁.map L).map fun v ↦ embedPair d u v).map (fun y ↦ (y.1 i, y.2 i)) = κ u) →
      μ.map (fun y ↦ (y.1 i, y.2 i)) = (μ₀.map L).bind κ := fun i κ hκ ↦ by
    dsimp only [μ]; rw [PMF.map_bind]; simp_rw [hκ]
  have hMap₀ : μ.map (fun y ↦ (y.1 i₀, y.2 i₀)) = μ₀.map L := (hBind i₀ PMF.pure fun u ↦ by
    rw [PMF.map_comp, show ((fun y : (Fin d → ℝ) × (Fin d → ℝ) ↦ (y.1 i₀, y.2 i₀)) ∘
      fun v ↦ embedPair d u v) = Function.const (ℝ × ℝ) u from
        funext fun _ ↦ by ext <;> simp [embedPair, i₀], PMF.map_const]).trans (PMF.bind_pure _)
  have hMap₁ : μ.map (fun y ↦ (y.1 i₁, y.2 i₁)) = μ₁.map L :=
    (hBind i₁ (fun _ ↦ μ₁.map L) fun u ↦ by
      rw [PMF.map_comp, show ((fun y : (Fin d → ℝ) × (Fin d → ℝ) ↦ (y.1 i₁, y.2 i₁)) ∘
        fun v ↦ embedPair d u v) = id from
          funext fun _ ↦ by ext <;> simp [embedPair, i₁], PMF.map_id]).trans (PMF.bind_const _ _)
  let g : Fin d → (Fin d → ℝ) → ℝ := fun i z ↦ z i; let obj := elementwiseObjective γ g 0
  let z₀ : Fin d → ℝ := Pi.single i₀ 1; let z₁ : Fin d → ℝ := Pi.single i₁ 1
  let G : Set _ := {z₀, z₁}; let yM := (pmfVecExpect μ Prod.fst, pmfVecExpect μ Prod.snd)
  have hfPi : ∀ (y : (Fin d → ℝ) × (Fin d → ℝ)) (i : Fin d),
      obj y (Pi.single i 1) = γ (y.1 i, y.2 i) := fun y i ↦ by
    simp only [obj, elementwiseObjective_apply, g, add_zero]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
  have hCoord : ∀ (i : Fin d) (μ_i : PMF ℝ), μ_i.support.Finite →
      μ.map (fun y ↦ (y.1 i, y.2 i)) = μ_i.map L →
      taskLoss μ obj (Pi.single i 1) = pmfExpect μ_i (fun t ↦ γ (L t)) ∧
      obj yM (Pi.single i 1) = γ (L (pmfExpect μ_i id)) := fun i μ_i hSi hMi ↦
    ⟨by rw [taskLoss_apply, stochasticLoss_apply]; simp_rw [hfPi _ i]
        rw [← pmfExpect_map_of_finite_support hSupp (fun y ↦ (y.1 i, y.2 i)) γ, hMi,
          pmfExpect_map_of_finite_support hSi],
     by rw [hfPi yM i]; congr 1; simp only [yM, pmfVecExpect_pi_apply_of_finite_support hSupp]
        rw [← hMeanL μ_i hSi, ← hMi, pmfExpect_map_of_finite_support hSupp,
          pmfExpect_map_of_finite_support hSupp]⟩
  obtain ⟨hL₀, hP₀⟩ := hCoord i₀ μ₀ hS₀ hMap₀; obtain ⟨hL₁, hP₁⟩ := hCoord i₁ μ₁ hS₁ hMap₁
  refine ⟨μ, g, G, z₀, z₁, hSupp, ⟨z₀, by simp [G]⟩, by simp [G], by simp [G],
    isStochasticOptimal_iff.mpr ⟨by simp [G], fun _ hw ↦ ?_⟩,
    isTwoStageOptimal_iff.mpr ⟨by simp [G], fun _ hw ↦ ?_⟩,
    fun z' hz' hOpt' ↦ ?_⟩
  · rcases hw with rfl | rfl; exacts [le_rfl, by rw [hL₀, hL₁]; exact hE.le]
  · rcases hw with rfl | rfl
    · change obj yM (Pi.single i₁ 1) ≤ obj yM (Pi.single i₀ 1); rw [hP₁, hP₀]; exact hM.le
    · exact le_rfl
  · rcases hz' with rfl | rfl
    · have hle : obj yM (Pi.single i₀ 1) ≤ obj yM (Pi.single i₁ 1) :=
        (isTwoStageOptimal_iff.mp hOpt').2 z₁ (by simp [G])
      rw [hP₀, hP₁] at hle; exact absurd hM (not_lt_of_ge hle)
    · change taskLoss μ obj (Pi.single i₀ 1) < taskLoss μ obj (Pi.single i₁ 1)
      rw [hL₀, hL₁]; exact hE
end Papers.arxiv_2106_10349
