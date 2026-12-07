module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Farkas, Béla Nagy, Szilárd Gy.
   Révész, "A homeomorphism theorem for sums of translates", arXiv:2112.11029,
   https://arxiv.org/abs/2112.11029. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
public import Papers.arxiv_2112_11029.BasicProps
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Lipschitz Continuity and Derivative Estimates for `m_j` and `Φ`

This module formalizes Section 5 of Bálint Farkas, Béla Nagy, and Szilárd Gy. Révész,
*A homeomorphism theorem for sums of translates* (`arXiv:2112.11029v3`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2112_11029.exists_lipschitzOnWith_intervalMax_nhds`,
  `Papers.arxiv_2112_11029.locallyLipschitzAt_intervalMax`,
  `Papers.arxiv_2112_11029.locallyLipschitzOn_intervalMax`,
  `Papers.arxiv_2112_11029.locallyLipschitzAt_diffFun`,
  `Papers.arxiv_2112_11029.locallyLipschitzOn_diffFun`: Proposition 5.1 (`prop:Lipschitz`).
* `Papers.arxiv_2112_11029.lowerRightPartialDini`,
  `Papers.arxiv_2112_11029.upperRightPartialDini`,
  `Papers.arxiv_2112_11029.lowerLeftPartialDini`,
  `Papers.arxiv_2112_11029.upperLeftPartialDini`,
  `Papers.arxiv_2112_11029.hasDerivAt_of_partialDini_eq`: one-sided partial Dini derivatives.
* `Papers.arxiv_2112_11029.demyanov_rightPartialDini_bounds`,
  `Papers.arxiv_2112_11029.demyanov_leftPartialDini_bounds`: Lemma 5.2 (`lem:Demyanov-formula`).
* `Papers.arxiv_2112_11029.tendsto_sInf_zqSet`, `Papers.arxiv_2112_11029.tendsto_sSup_zqSet`,
  `Papers.arxiv_2112_11029.corollary_partialDini_bounds_zLimitSet`,
  `Papers.arxiv_2112_11029.corollary_partialDini_bounds_singleton`,
  `Papers.arxiv_2112_11029.hasPartialDerivAt_intervalMax_of_singleton`,
  `Papers.arxiv_2112_11029.hasFDerivAt_intervalMax_of_singleton`: Corollary 5.3
  (`cor:derivative`).
* `Papers.arxiv_2112_11029.counterexample_corollary_derivative_index_typo`,
  `Papers.arxiv_2112_11029.counterexample_corollary_derivative_not_fderiv`: counterexamples for
  `## Source discrepancies`.
* `Papers.arxiv_2112_11029.zLimitSet_eq_singleton_of_concave_strictConcave`: Remark 5.4
  (`rem:demyanov`).

## Source correspondence

* `homeo-arxiv-revision-final.tex`, `sec:Lipschitz`
  (`prop:Lipschitz`, `lem:Demyanov-formula`, `cor:derivative`, `rem:demyanov`).

## Formalization Notes

* In `arXiv:2112.11029v3`, Corollary 5.3 (`cor:derivative`), three displayed inequalities and the
  final inline formula write `K_j` for `K_i` (the second displayed inequality and the proof write
  `K_i`; for `j = 0` there is no `K_0`). Repaired statements use `K i`; see
  `counterexample_corollary_derivative_index_typo`.
* In `arXiv:2112.11029v3`, Corollary 5.3 (`cor:derivative`, final sentence), when `Z_j(y) = {z_j}`,
  differentiability of `K_i` at `z_j - y_i` yields the `i`-th partial derivative
  (`hasPartialDerivAt_intervalMax_of_singleton`), whereas Fréchet differentiability of `m_j` at `y`
  requires every `K_r` (`r = 1, ..., n`) to be differentiable at `z_j - y_r`
  (`hasFDerivAt_intervalMax_of_singleton`); see `counterexample_corollary_derivative_not_fderiv`.
-/

public section

namespace Papers.arxiv_2112_11029

open Set Filter Topology
open scoped NNReal

/-! ### Proposition 5.1: Local Lipschitz continuity of `m_j`, `m`, and `Φ` -/

private lemma exists_pos_margin_Ioo :
    ∀ {n : ℕ} {y : Fin n → ℝ}, (∀ i : Fin n, y i ∈ Set.Ioo (0 : ℝ) 1) →
      ∃ δ > (0 : ℝ), δ ≤ 1 / 4 ∧ ∀ i : Fin n, 2 * δ ≤ y i ∧ 2 * δ ≤ 1 - y i
  | 0, _, _ => ⟨1 / 4, by norm_num, le_rfl, fun i ↦ Fin.elim0 i⟩
  | n + 1, y, hy => by
    obtain ⟨δ', hδ', hδ'4, hrec⟩ :=
      exists_pos_margin_Ioo (y := fun i : Fin n ↦ y i.succ) (fun i ↦ hy i.succ)
    have hy0 := hy 0; let δ : ℝ := min δ' (min (y 0 / 3) ((1 - y 0) / 3))
    have h1 : δ ≤ y 0 / 3 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ ≤ (1 - y 0) / 3 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨δ, lt_min hδ' (lt_min (by linarith [hy0.1]) (by linarith [hy0.2])),
      (min_le_left _ _).trans hδ'4, Fin.forall_fin_succ.mpr
        ⟨⟨by linarith [hy0.1], by linarith [hy0.2]⟩, fun k ↦ ?_⟩⟩
    have hk := hrec k; have hle : δ ≤ δ' := min_le_left _ _
    exact ⟨by linarith [hk.1], by linarith [hk.2]⟩

private lemma exists_zqSet_ball_eval {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ closedSimplex n) (hy01 : ∀ i : Fin n, y i ∈ Set.Ioo (0 : ℝ) 1)
    {j : Fin (n + 1)} (hm : intervalMaxEReal K J y j ≠ ⊥) {q : ℝ} (hq : 0 < q) :
    (zqSet K J y j q).Nonempty ∧ ∃ η > (0 : ℝ), η ≤ 1 / 4 ∧
      ∀ x ∈ closedSimplex n, ‖x - y‖ ≤ η →
        intervalMax K J x j =
          sSup ((fun t ↦ (sumTranslates K J x t).toReal) '' zqSet K J y j q) ∧
        (∀ t ∈ zqSet K J y j q, (sumTranslates K J x t).toReal ≤ intervalMax K J x j) ∧
        (∀ t ∈ zqSet K J y j q,
          (sumTranslates K J x t).toReal = (J t).toReal + ∑ i : Fin n, K i (t - x i)) ∧
        ∀ i : Fin n, ∀ t ∈ zqSet K J y j q,
          (i.1 < j.1 → t - x i ∈ Set.Icc η (1 - η)) ∧
            (j.1 ≤ i.1 → t - x i ∈ Set.Icc (-(1 - η)) (-η)) := by
  have hKker : ∀ k, IsKernelFunction (K k) := fun k ↦ (hK k).isKernelFunction
  obtain ⟨hzq_sub_y, hne_zq, η₀, hη₀, hspec⟩ := zqSet_spec hK hJ hy hm hq
  obtain ⟨δ, hδ, hδ4, hmarg⟩ := exists_pos_margin_Ioo hy01
  let η : ℝ := min η₀ δ; have hη_pos : 0 < η := lt_min hη₀ hδ
  have hη_le0 : η ≤ η₀ := min_le_left _ _; have hη_leδ : η ≤ δ := min_le_right _ _
  refine ⟨hne_zq, η, hη_pos, hη_leδ.trans hδ4, fun x hx hxy ↦ ?_⟩
  obtain ⟨_, hzq_sub_x, hsep, hmax_eq, hreal_eq, _, hlow⟩ := hspec x hx (hxy.trans hη_le0)
  have hle_max : ∀ t ∈ zqSet K J y j q, (sumTranslates K J x t).toReal ≤ intervalMax K J x j :=
    fun t ht ↦ by
      rw [intervalMax_apply]
      exact EReal.toReal_le_toReal (by rw [hmax_eq]; exact le_sSup ⟨t, ht, rfl⟩)
        (ne_of_gt ((EReal.bot_lt_coe _).trans_le (hlow t ht)))
        (intervalMaxEReal_ne_top hKker hJ hx j)
  have hsub_mem : ∀ i : Fin n, ∀ t ∈ zqSet K J y j q,
      (i.1 < j.1 → t - x i ∈ Set.Icc η (1 - η)) ∧
        (j.1 ≤ i.1 → t - x i ∈ Set.Icc (-(1 - η)) (-η)) := fun i t ht ↦ by
    have ht_node := mem_nodeInterval_iff.mp (hzq_sub_x ht)
    have ht01 := nodeInterval_subset_Icc hx j (hzq_sub_x ht)
    have habs_coord := abs_le.mp ((norm_le_pi_norm (x - y) i).trans hxy)
    simp only [Pi.sub_apply] at habs_coord
    have hsep_it : η ≤ |t - x i| := hη_le0.trans (hsep i t ht); have hm_i := hmarg i
    refine ⟨fun hij ↦ ?_, fun hij ↦ ?_⟩
    · have hxi_le_t : x i ≤ t := (extNode_succ_castSucc x i).symm.trans_le
        ((monotone_extNode hx (Fin.mk_le_mk.mpr (by omega))).trans ht_node.1)
      rw [abs_of_nonneg (sub_nonneg.mpr hxi_le_t)] at hsep_it
      exact ⟨hsep_it, by linarith [ht01.2, habs_coord.1, hm_i.1, hη_leδ]⟩
    · have ht_le_xi : t ≤ x i := ht_node.2.trans ((monotone_extNode hx
        (Fin.mk_le_mk.mpr (by omega))).trans_eq (extNode_succ_castSucc x i))
      rw [abs_of_nonpos (sub_nonpos.mpr ht_le_xi)] at hsep_it
      exact ⟨by linarith [ht01.1, habs_coord.2, hm_i.2, hη_leδ], by linarith⟩
  refine ⟨hreal_eq, hle_max, fun t ht ↦ ?_, hsub_mem⟩
  have ht01_y : t ∈ Set.Icc (0 : ℝ) 1 := nodeInterval_subset_Icc hy j (hzq_sub_y ht)
  have hJt_ne_bot : J t ≠ ⊥ := fun hbot ↦ by
    have hge := (mem_zqSet_iff.mp ht).2
    rw [sumTranslates_apply, hbot, EReal.bot_add] at hge; exact (EReal.bot_lt_coe _).not_ge hge
  set jr : ℝ := (J t).toReal
  have hJt_coe : (jr : EReal) = J t := EReal.coe_toReal (hJ.ne_top_of_mem_Icc ht01_y) hJt_ne_bot
  have hIoo : ∀ i : Fin n, t - x i ∈ Set.Ioo (-1 : ℝ) 1 := fun i ↦ by
    by_cases hij : i.1 < j.1
    · have hm_it := (hsub_mem i t ht).1 hij; exact ⟨by linarith [hm_it.1], by linarith [hm_it.2]⟩
    · have hm_it := (hsub_mem i t ht).2 (Nat.le_of_not_lt hij)
      exact ⟨by linarith [hm_it.1], by linarith [hm_it.2]⟩
  have hne_xi : ∀ i : Fin n, t ≠ x i := fun i heq ↦ by
    have h := hη_le0.trans (hsep i t ht); rw [heq, sub_self, abs_zero] at h; linarith
  rw [sumTranslates_apply, pureSumTranslates_eq_coe_of_sub_mem_Ioo hIoo hne_xi, ← hJt_coe,
    ← EReal.coe_add, EReal.toReal_coe]

/-- Proposition 5.1 (`prop:Lipschitz`, relative ball form): `intervalMax K J · j` is Lipschitz on a
relative ball around `y` in `closedSimplex n` when `∀ i, y i ∈ (0, 1)` and `m_j(y) ≠ -∞`. -/
theorem exists_lipschitzOnWith_intervalMax_nhds {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ closedSimplex n) (hy01 : ∀ i : Fin n, y i ∈ Set.Ioo (0 : ℝ) 1)
    {j : Fin (n + 1)} (hm : intervalMaxEReal K J y j ≠ ⊥) :
    ∃ η > (0 : ℝ), ∃ L : ℝ≥0,
      LipschitzOnWith L (fun x ↦ intervalMax K J x j) {x ∈ closedSimplex n | ‖x - y‖ ≤ η} := by
  obtain ⟨hne_zq, η, hη, hη4, heval⟩ := exists_zqSet_ball_eval hK hJ hy hy01 hm zero_lt_one
  let Li : Fin n → ℝ := fun i ↦
    max (max |rightDeriv (K i) η| |leftDeriv (K i) (1 - η)|)
      (max |rightDeriv (K i) (-(1 - η))| |leftDeriv (K i) (-η)|)
  have hLi_nonneg : ∀ i : Fin n, 0 ≤ Li i := fun i ↦
    (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  let C : ℝ := ∑ i : Fin n, Li i; let B : Set (Fin n → ℝ) := {x ∈ closedSimplex n | ‖x - y‖ ≤ η}
  let L_nn : ℝ≥0 := ⟨C, Finset.sum_nonneg fun i _ ↦ hLi_nonneg i⟩
  have upper : ∀ x ∈ B, ∀ z ∈ B, intervalMax K J z j - intervalMax K J x j ≤ C * ‖x - z‖ := by
    rintro x ⟨hx_cs, hx_n⟩ z ⟨hz_cs, hz_n⟩
    obtain ⟨_, hx_le, hx_ev, hx_mem⟩ := heval x hx_cs hx_n
    obtain ⟨hz_sup, _, hz_ev, hz_mem⟩ := heval z hz_cs hz_n
    suffices intervalMax K J z j ≤ intervalMax K J x j + C * ‖x - z‖ by linarith
    rw [hz_sup]; refine csSup_le (hne_zq.image _) ?_; rintro _ ⟨t, ht, rfl⟩
    have hdiff_le : (sumTranslates K J z t).toReal - (sumTranslates K J x t).toReal ≤
        C * ‖x - z‖ := by
      rw [hz_ev t ht, hx_ev t ht, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      calc (∑ i : Fin n, (K i (t - z i) - K i (t - x i)))
          ≤ ∑ i : Fin n, |K i (t - z i) - K i (t - x i)| :=
            Finset.sum_le_sum fun i _ ↦ le_abs_self _
        _ ≤ ∑ i : Fin n, Li i * ‖x - z‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hcoord : |(t - z i) - (t - x i)| ≤ ‖x - z‖ := by
              rw [show (t - z i) - (t - x i) = (x - z) i by simp]; exact norm_le_pi_norm (x - z) i
            by_cases hij : i.1 < j.1
            · exact (abs_sub_le_max_deriv_of_concaveOn
                (hK i).isKernelFunction.concaveOn_Ioo_pos hη (by linarith) (by linarith)
                ((hz_mem i t ht).1 hij) ((hx_mem i t ht).1 hij)).trans
                (mul_le_mul (le_max_left _ _) hcoord (abs_nonneg _) (hLi_nonneg i))
            · have hij' := Nat.le_of_not_lt hij
              exact (abs_sub_le_max_deriv_of_concaveOn
                (hK i).isKernelFunction.concaveOn_Ioo_neg (by linarith) (by linarith)
                (by linarith) ((hz_mem i t ht).2 hij') ((hx_mem i t ht).2 hij')).trans
                (mul_le_mul (le_max_right _ _) hcoord (abs_nonneg _) (hLi_nonneg i))
        _ = C * ‖x - z‖ := (Finset.sum_mul _ _ _).symm
    linarith [hx_le t ht]
  refine ⟨η, hη, L_nn, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx z hz ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm]; change |intervalMax K J x j - intervalMax K J z j| ≤ C * ‖x - z‖
  rw [abs_le]; exact ⟨by linarith [upper x hx z hz], by rw [norm_sub_rev]; exact upper z hz x hx⟩

private lemma locallyLipschitzAt_pi {ι E : Type*} [Fintype ι] [PseudoMetricSpace E]
    {f : E → ι → ℝ} {y : E}
    (hf : ∀ i : ι, VariationalAnalysis.LocallyLipschitzAt (fun x ↦ f x i) y) :
    VariationalAnalysis.LocallyLipschitzAt f y := by
  choose L U hU hlip using fun i ↦ (VariationalAnalysis.locallyLipschitzAt_iff).mp (hf i)
  refine VariationalAnalysis.locallyLipschitzAt_iff.mpr
    ⟨Finset.univ.sup L, ⋂ i : ι, U i, Filter.iInter_mem.mpr hU, fun x hx z hz ↦ ?_⟩
  rw [edist_pi_def]
  refine Finset.sup_le fun i _ ↦ (hlip i (Set.mem_iInter.mp hx i) (Set.mem_iInter.mp hz i)).trans ?_
  exact mul_le_mul_of_nonneg_right (ENNReal.coe_mono (Finset.le_sup (Finset.mem_univ i))) zero_le

private lemma locallyLipschitzOn_of_forall {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {s : Set E} {f : E → F}
    (h : ∀ y ∈ s, VariationalAnalysis.LocallyLipschitzAt f y) : LocallyLipschitzOn s f :=
  fun _ hy ↦
    let ⟨K, U, hU, hl⟩ := VariationalAnalysis.locallyLipschitzAt_iff.mp (h _ hy)
    ⟨K, U, nhdsWithin_le_nhds hU, hl⟩

/-- Proposition 5.1 (`prop:Lipschitz`): `intervalMax K J · j` is locally Lipschitz at `y ∈ Y`. -/
theorem locallyLipschitzAt_intervalMax_apply {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ regularitySet K J) (j : Fin (n + 1)) :
    VariationalAnalysis.LocallyLipschitzAt (fun x ↦ intervalMax K J x j) y := by
  obtain ⟨hy_os, hy_nb⟩ := mem_regularitySet_iff.mp hy
  obtain ⟨η, hη, L, hlip⟩ := exists_lipschitzOnWith_intervalMax_nhds hK hJ
    (openSimplex_subset_closedSimplex n hy_os) (mem_openSimplex_iff.mp hy_os).1 (hy_nb j)
  have hU : openSimplex n ∩ Metric.closedBall y η ∈ 𝓝 y :=
    Filter.inter_mem ((isOpen_openSimplex n).mem_nhds hy_os) (Metric.closedBall_mem_nhds y hη)
  have hsub : openSimplex n ∩ Metric.closedBall y η ⊆ {x ∈ closedSimplex n | ‖x - y‖ ≤ η} :=
    fun x ⟨hx_os, hx_cb⟩ ↦ ⟨openSimplex_subset_closedSimplex n hx_os,
      by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx_cb⟩
  exact (hlip.mono hsub).locallyLipschitzAt hU

/-- Proposition 5.1 (`prop:Lipschitz`): `intervalMax K J` is locally Lipschitz at `y ∈ Y`. -/
theorem locallyLipschitzAt_intervalMax {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ regularitySet K J) :
    VariationalAnalysis.LocallyLipschitzAt (intervalMax K J) y :=
  locallyLipschitzAt_pi (locallyLipschitzAt_intervalMax_apply hK hJ hy)

/-- Proposition 5.1 (`prop:Lipschitz`): `intervalMax K J · j` is locally Lipschitz on `Y`. -/
theorem locallyLipschitzOn_intervalMax_apply {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (j : Fin (n + 1)) : LocallyLipschitzOn (regularitySet K J) (fun x ↦ intervalMax K J x j) :=
  locallyLipschitzOn_of_forall fun _ hy ↦ locallyLipschitzAt_intervalMax_apply hK hJ hy j

/-- Proposition 5.1 (`prop:Lipschitz`): `intervalMax K J` is locally Lipschitz on `Y`. -/
theorem locallyLipschitzOn_intervalMax {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J) :
    LocallyLipschitzOn (regularitySet K J) (intervalMax K J) :=
  locallyLipschitzOn_of_forall fun _ hy ↦ locallyLipschitzAt_intervalMax hK hJ hy

/-- Proposition 5.1 (`prop:Lipschitz`): `diffFun K J` is locally Lipschitz at `y ∈ Y`. -/
theorem locallyLipschitzAt_diffFun {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ regularitySet K J) :
    VariationalAnalysis.LocallyLipschitzAt (diffFun K J) y := by
  refine locallyLipschitzAt_pi fun i ↦ ?_
  refine ((locallyLipschitzAt_intervalMax_apply hK hJ hy i.succ).add
    (locallyLipschitzAt_intervalMax_apply hK hJ hy i.castSucc).neg).congr
    (Filter.Eventually.of_forall fun x ↦ by simp [diffFun_apply, sub_eq_add_neg])

/-- Proposition 5.1 (`prop:Lipschitz`): `diffFun K J` is locally Lipschitz on `Y`. -/
theorem locallyLipschitzOn_diffFun {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J) :
    LocallyLipschitzOn (regularitySet K J) (diffFun K J) :=
  locallyLipschitzOn_of_forall fun _ hy ↦ locallyLipschitzAt_diffFun hK hJ hy

/-! ### One-sided partial Dini derivatives -/

/-- Right lower partial Dini derivative `liminf_{h ↓ 0} (f(y + h e_i) - f(y)) / h` in `EReal`. -/
noncomputable def lowerRightPartialDini {n : ℕ} (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ)
    (i : Fin n) : EReal :=
  Filter.liminf (fun h : ℝ ↦ (((f (y + h • Pi.single i 1) - f y) / h : ℝ) : EReal)) (𝓝[>] 0)

/-- Unapplied unfolding equation for `lowerRightPartialDini`. -/
theorem lowerRightPartialDini_def {n : ℕ} : lowerRightPartialDini (n := n) = fun f y i ↦
    Filter.liminf (fun h : ℝ ↦ (((f (y + h • Pi.single i 1) - f y) / h : ℝ) : EReal)) (𝓝[>] 0) := by
  rfl

@[simp, grind =]
theorem lowerRightPartialDini_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    lowerRightPartialDini f y i = Filter.liminf
      (fun h : ℝ ↦ (((f (y + h • Pi.single i 1) - f y) / h : ℝ) : EReal)) (𝓝[>] 0) := by rfl

/-- Right upper partial Dini derivative `limsup_{h ↓ 0} (f(y + h e_i) - f(y)) / h` in `EReal`. -/
noncomputable def upperRightPartialDini {n : ℕ} (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ)
    (i : Fin n) : EReal :=
  Filter.limsup (fun h : ℝ ↦ (((f (y + h • Pi.single i 1) - f y) / h : ℝ) : EReal)) (𝓝[>] 0)

/-- Unapplied unfolding equation for `upperRightPartialDini`. -/
theorem upperRightPartialDini_def {n : ℕ} : upperRightPartialDini (n := n) = fun f y i ↦
    Filter.limsup (fun h : ℝ ↦ (((f (y + h • Pi.single i 1) - f y) / h : ℝ) : EReal)) (𝓝[>] 0) := by
  rfl

@[simp, grind =]
theorem upperRightPartialDini_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    upperRightPartialDini f y i = Filter.limsup
      (fun h : ℝ ↦ (((f (y + h • Pi.single i 1) - f y) / h : ℝ) : EReal)) (𝓝[>] 0) := by rfl

/-- Left lower partial Dini derivative `liminf_{h ↓ 0} (f(y - h e_i) - f(y)) / (-h)` in `EReal`. -/
noncomputable def lowerLeftPartialDini {n : ℕ} (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ)
    (i : Fin n) : EReal :=
  Filter.liminf (fun h : ℝ ↦ (((f (y - h • Pi.single i 1) - f y) / (-h) : ℝ) : EReal)) (𝓝[>] 0)

/-- Unapplied unfolding equation for `lowerLeftPartialDini`. -/
theorem lowerLeftPartialDini_def {n : ℕ} : lowerLeftPartialDini (n := n) = fun f y i ↦
    Filter.liminf
      (fun h : ℝ ↦ (((f (y - h • Pi.single i 1) - f y) / (-h) : ℝ) : EReal)) (𝓝[>] 0) := by rfl

@[simp, grind =]
theorem lowerLeftPartialDini_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    lowerLeftPartialDini f y i = Filter.liminf
      (fun h : ℝ ↦ (((f (y - h • Pi.single i 1) - f y) / (-h) : ℝ) : EReal)) (𝓝[>] 0) := by rfl

/-- Left upper partial Dini derivative `limsup_{h ↓ 0} (f(y - h e_i) - f(y)) / (-h)` in `EReal`. -/
noncomputable def upperLeftPartialDini {n : ℕ} (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ)
    (i : Fin n) : EReal :=
  Filter.limsup (fun h : ℝ ↦ (((f (y - h • Pi.single i 1) - f y) / (-h) : ℝ) : EReal)) (𝓝[>] 0)

/-- Unapplied unfolding equation for `upperLeftPartialDini`. -/
theorem upperLeftPartialDini_def {n : ℕ} : upperLeftPartialDini (n := n) = fun f y i ↦
    Filter.limsup
      (fun h : ℝ ↦ (((f (y - h • Pi.single i 1) - f y) / (-h) : ℝ) : EReal)) (𝓝[>] 0) := by rfl

@[simp, grind =]
theorem upperLeftPartialDini_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    upperLeftPartialDini f y i = Filter.limsup
      (fun h : ℝ ↦ (((f (y - h • Pi.single i 1) - f y) / (-h) : ℝ) : EReal)) (𝓝[>] 0) := by rfl

/-- Ordering between the right lower and right upper partial Dini derivatives. -/
theorem lowerRightPartialDini_le_upperRightPartialDini {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (y : Fin n → ℝ) (i : Fin n) : lowerRightPartialDini f y i ≤ upperRightPartialDini f y i :=
  Filter.liminf_le_limsup

/-- Ordering between the left lower and left upper partial Dini derivatives. -/
theorem lowerLeftPartialDini_le_upperLeftPartialDini {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (y : Fin n → ℝ) (i : Fin n) : lowerLeftPartialDini f y i ≤ upperLeftPartialDini f y i :=
  Filter.liminf_le_limsup

/-- Equality of all four partial Dini derivatives with `d : ℝ` yields `HasDerivAt` along `e_i`. -/
theorem hasDerivAt_of_partialDini_eq {n : ℕ} {f : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ} {i : Fin n}
    {d : ℝ} (hrl : lowerRightPartialDini f y i = (d : EReal))
    (hru : upperRightPartialDini f y i = (d : EReal))
    (hll : lowerLeftPartialDini f y i = (d : EReal))
    (hlu : upperLeftPartialDini f y i = (d : EReal)) :
    HasDerivAt (fun t : ℝ ↦ f (y + t • Pi.single i 1)) d 0 := by
  have hr : Filter.Tendsto (fun h : ℝ ↦ (f (y + h • Pi.single i 1) - f y) / h) (𝓝[>] 0) (𝓝 d) :=
    EReal.tendsto_coe.mp (tendsto_of_liminf_eq_limsup hrl hru)
  have hl_pos :
      Filter.Tendsto (fun h : ℝ ↦ (f (y - h • Pi.single i 1) - f y) / (-h)) (𝓝[>] 0) (𝓝 d) :=
    EReal.tendsto_coe.mp (tendsto_of_liminf_eq_limsup hll hlu)
  have hneg_map : Filter.Tendsto (fun t : ℝ ↦ -t) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((by simpa using continuous_neg.tendsto (0 : ℝ) :
        Filter.Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t ht using neg_pos.mpr ht)
  have hl : Filter.Tendsto (fun t : ℝ ↦ (f (y + t • Pi.single i 1) - f y) / t) (𝓝[<] 0) (𝓝 d) :=
    (hl_pos.comp hneg_map).congr fun t ↦ by simp [sub_eq_add_neg]
  rw [hasDerivAt_iff_tendsto_slope_zero, show ({0}ᶜ : Set ℝ) = Set.Iio 0 ∪ Set.Ioi 0 from
    Set.ext fun _ ↦ ne_iff_lt_or_gt, nhdsWithin_union, tendsto_sup]
  have hcongr : ∀ t : ℝ,
      t⁻¹ • (f (y + (0 + t) • Pi.single i 1) - f (y + (0 : ℝ) • Pi.single i 1)) =
      (f (y + t • Pi.single i 1) - f y) / t := fun t ↦ by simp [smul_eq_mul, div_eq_inv_mul]
  exact ⟨hl.congr fun t ↦ (hcongr t).symm, hr.congr fun t ↦ (hcongr t).symm⟩

/-! ### Lemma 5.2: Demyanov-type partial Dini derivative bounds on `Z_j(y, q)` -/

private lemma norm_smul_single_one_le {n : ℕ} (s : ℝ) (i : Fin n) :
    ‖s • Pi.single i (1 : ℝ)‖ ≤ |s| :=
  (pi_norm_le_iff_of_nonneg (abs_nonneg s)).mpr fun r ↦ by
    by_cases hri : r = i; · subst hri; simp
    · simp [Pi.single_eq_of_ne hri]

private lemma zqSet_bddBelow {n : ℕ} {K : Fin n → ℝ → ℝ} (hK : ∀ r, IsSingularKernel (K r))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n)
    {j : Fin (n + 1)} (hm : intervalMaxEReal K J y j ≠ ⊥) (q : ℝ) :
    BddBelow (zqSet K J y j q) :=
  ⟨0, fun _ ht ↦ (zqWindow_subset_Icc hK hJ hy hm (zqSet_subset_zqWindow K J y j q ht)).1⟩

private lemma zqSet_bddAbove {n : ℕ} {K : Fin n → ℝ → ℝ} (hK : ∀ r, IsSingularKernel (K r))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n)
    {j : Fin (n + 1)} (hm : intervalMaxEReal K J y j ≠ ⊥) (q : ℝ) :
    BddAbove (zqSet K J y j q) :=
  ⟨1, fun _ ht ↦ (zqWindow_subset_Icc hK hJ hy hm (zqSet_subset_zqWindow K J y j q ht)).2⟩

private lemma exists_concavity_interval_zqSet {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ r, IsSingularKernel (K r)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ openSimplex n) {j : Fin (n + 1)}
    (hm : intervalMaxEReal K J y j ≠ ⊥) {q : ℝ} (hq : 0 < q) (i : Fin n) :
    ∃ (a b η δ₀ : ℝ), 0 < η ∧ 0 < δ₀ ∧ δ₀ ≤ η / 2 ∧ ConcaveOn ℝ (Set.Ioo a b) (K i) ∧
      a + η ≤ sInf (zqSet K J y j q) - y i ∧ sSup (zqSet K J y j q) - y i ≤ b - η ∧
      (∀ t ∈ zqSet K J y j q, sInf (zqSet K J y j q) ≤ t ∧ t ≤ sSup (zqSet K J y j q)) ∧
      (zqSet K J y j q).Nonempty ∧
      ∀ s : ℝ, |s| < δ₀ →
        y + s • Pi.single i (1 : ℝ) ∈ closedSimplex n ∧
        intervalMax K J (y + s • Pi.single i 1) j =
          sSup ((fun t ↦ (sumTranslates K J (y + s • Pi.single i 1) t).toReal) ''
            zqSet K J y j q) ∧
        (∀ t ∈ zqSet K J y j q,
          (sumTranslates K J (y + s • Pi.single i 1) t).toReal ≤
            intervalMax K J (y + s • Pi.single i 1) j) ∧
        ∀ t ∈ zqSet K J y j q,
          (sumTranslates K J (y + s • Pi.single i 1) t).toReal -
            (sumTranslates K J y t).toReal = K i (t - (y i + s)) - K i (t - y i) := by
  have hyc := openSimplex_subset_closedSimplex n hy
  obtain ⟨hne_zq, η, hη, _, heval⟩ :=
    exists_zqSet_ball_eval hK hJ hyc (mem_openSimplex_iff.mp hy).1 hm hq
  obtain ⟨_, _, hy_ev, hy_mem⟩ := heval y hyc (by simp [hη.le])
  obtain ⟨r₀, hr₀, hball_os⟩ := Metric.mem_nhds_iff.mp ((isOpen_openSimplex n).mem_nhds hy)
  let δ₀ : ℝ := min (η / 2) r₀; have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hη) hr₀
  have hinf_sup : ∀ t ∈ zqSet K J y j q,
      sInf (zqSet K J y j q) ≤ t ∧ t ≤ sSup (zqSet K J y j q) := fun t ht ↦
    ⟨csInf_le (zqSet_bddBelow hK hJ hyc hm q) ht, le_csSup (zqSet_bddAbove hK hJ hyc hm q) ht⟩
  have hpert : ∀ s : ℝ, |s| < δ₀ →
      y + s • Pi.single i (1 : ℝ) ∈ closedSimplex n ∧
      intervalMax K J (y + s • Pi.single i 1) j =
        sSup ((fun t ↦ (sumTranslates K J (y + s • Pi.single i 1) t).toReal) ''
          zqSet K J y j q) ∧
      (∀ t ∈ zqSet K J y j q,
        (sumTranslates K J (y + s • Pi.single i 1) t).toReal ≤
          intervalMax K J (y + s • Pi.single i 1) j) ∧
      ∀ t ∈ zqSet K J y j q,
        (sumTranslates K J (y + s • Pi.single i 1) t).toReal -
          (sumTranslates K J y t).toReal = K i (t - (y i + s)) - K i (t - y i) := fun s hs ↦ by
    have hnorm : ‖(y + s • Pi.single i (1 : ℝ)) - y‖ ≤ |s| := by
      simpa using norm_smul_single_one_le s i
    have hx_os : y + s • Pi.single i (1 : ℝ) ∈ openSimplex n := hball_os (by
      rw [Metric.mem_ball, dist_eq_norm]; exact hnorm.trans_lt (hs.trans_le (min_le_right _ _)))
    have hx_cs := openSimplex_subset_closedSimplex n hx_os
    have hx_η : ‖(y + s • Pi.single i (1 : ℝ)) - y‖ ≤ η :=
      hnorm.trans (hs.le.trans ((min_le_left _ _).trans (half_le_self hη.le)))
    obtain ⟨hx_sup, hx_le, hx_ev, _⟩ := heval _ hx_cs hx_η
    refine ⟨hx_cs, hx_sup, hx_le, fun t ht ↦ ?_⟩
    rw [hx_ev t ht, hy_ev t ht, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i]
    · simp
    · intro r _ hri; simp [Pi.single_eq_of_ne hri]
    · intro hi_abs; exact absurd (Finset.mem_univ i) hi_abs
  by_cases hij : i.1 < j.1
  · refine ⟨0, 1, η, δ₀, hη, hδ₀_pos, min_le_left _ _,
      (hK i).isKernelFunction.concaveOn_Ioo_pos, ?_, ?_, hinf_sup, hne_zq, hpert⟩
    · linarith [le_csInf hne_zq fun t ht ↦ show y i + η ≤ t by linarith [((hy_mem i t ht).1 hij).1]]
    · linarith [csSup_le hne_zq fun t ht ↦
        show t ≤ y i + (1 - η) by linarith [((hy_mem i t ht).1 hij).2]]
  · have hij' := Nat.le_of_not_lt hij
    refine ⟨-1, 0, η, δ₀, hη, hδ₀_pos, min_le_left _ _,
      (hK i).isKernelFunction.concaveOn_Ioo_neg, ?_, ?_, hinf_sup, hne_zq, hpert⟩
    · linarith [le_csInf hne_zq fun t ht ↦
        show y i - (1 - η) ≤ t by linarith [((hy_mem i t ht).2 hij').1]]
    · linarith [csSup_le hne_zq fun t ht ↦
        show t ≤ y i - η by linarith [((hy_mem i t ht).2 hij').2]]

/-- Lemma 5.2 (`lem:Demyanov-formula`, right partial Dini derivatives): right partial Dini
bounds on `m_j` in `[-D_- K_i(inf Z_j(y, q) - y_i), -D_- K_i(sup Z_j(y, q) - y_i)]`. -/
theorem demyanov_rightPartialDini_bounds {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ r, IsSingularKernel (K r)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ openSimplex n) {j : Fin (n + 1)}
    (hm : intervalMaxEReal K J y j ≠ ⊥) {q : ℝ} (hq : 0 < q) (i : Fin n) :
    let z_inf := sInf (zqSet K J y j q); let z_sup := sSup (zqSet K J y j q)
    ((-leftDeriv (K i) (z_inf - y i) : ℝ) : EReal) ≤
        lowerRightPartialDini (fun x ↦ intervalMax K J x j) y i ∧
      lowerRightPartialDini (fun x ↦ intervalMax K J x j) y i ≤
        upperRightPartialDini (fun x ↦ intervalMax K J x j) y i ∧
      upperRightPartialDini (fun x ↦ intervalMax K J x j) y i ≤
        ((-leftDeriv (K i) (z_sup - y i) : ℝ) : EReal) := by
  intro z_inf z_sup
  obtain ⟨a, b, η, δ₀, hη, hδ₀, hδ₀_η, hconc, hlo_inf, hhi_sup, hinf_sup, hne_zq, hpert⟩ :=
    exists_concavity_interval_zqSet hK hJ hy hm hq i
  obtain ⟨_, hy_sup, hy_le, _⟩ := hpert 0 (by simpa using hδ₀)
  simp only [zero_smul, add_zero] at hy_sup hy_le
  have hle_is : z_inf ≤ z_sup :=
    let ⟨t₀, ht₀⟩ := hne_zq; (hinf_sup t₀ ht₀).1.trans (hinf_sup t₀ ht₀).2
  have hz_inf_Ioo : z_inf - y i ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hz_sup_Ioo : z_sup - y i ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hpointwise : ∀ h ∈ Set.Ioo (0 : ℝ) δ₀,
      -leftDeriv (K i) (z_inf - y i - h) ≤
        (intervalMax K J (y + h • Pi.single i 1) j - intervalMax K J y j) / h ∧
      (intervalMax K J (y + h • Pi.single i 1) j - intervalMax K J y j) / h ≤
        -leftDeriv (K i) (z_sup - y i) := fun h ⟨hh_pos, hh_lt⟩ ↦ by
    obtain ⟨_, hx_sup, hx_le, hdiff⟩ := hpert h (by rwa [abs_of_pos hh_pos])
    refine ⟨(le_div_iff₀ hh_pos).mpr ?_, (div_le_iff₀ hh_pos).mpr ?_⟩
    · suffices intervalMax K J y j ≤
          intervalMax K J (y + h • Pi.single i 1) j + leftDeriv (K i) (z_inf - y i - h) * h by
        linarith
      rw [hy_sup]; refine csSup_le (hne_zq.image _) ?_; rintro _ ⟨t, ht, rfl⟩
      obtain ⟨ht_ge, ht_le⟩ := hinf_sup t ht
      have ht_sh : t - (y i + h) ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      have ht_0 : t - y i ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      have hz_sh : z_inf - y i - h ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      linarith [hdiff t ht, hx_le t ht,
        ((sub_le_leftDeriv_mul_of_concaveOn hconc ht_sh ht_0).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right
            (antitoneOn_leftDeriv_of_concaveOn hconc hz_sh ht_sh (by linarith)) hh_pos.le)]
    · suffices intervalMax K J (y + h • Pi.single i 1) j ≤
          intervalMax K J y j + (-leftDeriv (K i) (z_sup - y i)) * h by linarith
      rw [hx_sup]; refine csSup_le (hne_zq.image _) ?_; rintro _ ⟨t, ht, rfl⟩
      obtain ⟨ht_ge, ht_le⟩ := hinf_sup t ht
      have ht_0 : t - y i ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      have ht_sh : t - (y i + h) ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      linarith [hdiff t ht, hy_le t ht,
        ((sub_le_leftDeriv_mul_of_concaveOn hconc ht_0 ht_sh).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right
            (neg_le_neg (antitoneOn_leftDeriv_of_concaveOn hconc ht_0 hz_sup_Ioo (by linarith)))
            hh_pos.le)]
  have hev_lo : ∀ᶠ h : ℝ in 𝓝[>] 0, ((-leftDeriv (K i) (z_inf - y i - h) : ℝ) : EReal) ≤
      (((intervalMax K J (y + h • Pi.single i 1) j - intervalMax K J y j) / h : ℝ) : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with h hh using EReal.coe_le_coe_iff.mpr (hpointwise h hh).1
  have hev_hi : ∀ᶠ h : ℝ in 𝓝[>] 0,
      (((intervalMax K J (y + h • Pi.single i 1) j - intervalMax K J y j) / h : ℝ) : EReal) ≤
        ((-leftDeriv (K i) (z_sup - y i) : ℝ) : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with h hh using EReal.coe_le_coe_iff.mpr (hpointwise h hh).2
  refine ⟨?_, lowerRightPartialDini_le_upperRightPartialDini _ _ _, ?_⟩
  · have hsub_nhds : Filter.Tendsto (fun h : ℝ ↦ z_inf - y i - h) (𝓝 0) (𝓝 (z_inf - y i - 0)) :=
      tendsto_const_nhds.sub tendsto_id; rw [sub_zero] at hsub_nhds
    have hsub_map : Filter.Tendsto (fun h : ℝ ↦ z_inf - y i - h) (𝓝[>] 0) (𝓝[<] (z_inf - y i)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hsub_nhds.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with h hh
            exact Set.mem_Iio.mpr (by linarith [Set.mem_Ioi.mp hh]))
    have hlim : Filter.Tendsto
        (fun h : ℝ ↦ ((-leftDeriv (K i) (z_inf - y i - h) : ℝ) : EReal)) (𝓝[>] 0)
        (𝓝 ((-leftDeriv (K i) (z_inf - y i) : ℝ) : EReal)) :=
      EReal.tendsto_coe.mpr (((tendsto_leftDeriv_nhdsWithin_Iio hconc hz_inf_Ioo).comp
        hsub_map).neg)
    rw [← hlim.liminf_eq, lowerRightPartialDini_apply]; exact Filter.liminf_le_liminf hev_lo
  · rw [upperRightPartialDini_apply]; exact Filter.limsup_le_of_le (h := hev_hi)

/-- Lemma 5.2 (`lem:Demyanov-formula`, left partial Dini derivatives): left partial Dini
bounds on `m_j` in `[-D_+ K_i(inf Z_j(y, q) - y_i), -D_+ K_i(sup Z_j(y, q) - y_i)]`. -/
theorem demyanov_leftPartialDini_bounds {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ r, IsSingularKernel (K r)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ openSimplex n) {j : Fin (n + 1)}
    (hm : intervalMaxEReal K J y j ≠ ⊥) {q : ℝ} (hq : 0 < q) (i : Fin n) :
    let z_inf := sInf (zqSet K J y j q); let z_sup := sSup (zqSet K J y j q)
    ((-rightDeriv (K i) (z_inf - y i) : ℝ) : EReal) ≤
        lowerLeftPartialDini (fun x ↦ intervalMax K J x j) y i ∧
      lowerLeftPartialDini (fun x ↦ intervalMax K J x j) y i ≤
        upperLeftPartialDini (fun x ↦ intervalMax K J x j) y i ∧
      upperLeftPartialDini (fun x ↦ intervalMax K J x j) y i ≤
        ((-rightDeriv (K i) (z_sup - y i) : ℝ) : EReal) := by
  intro z_inf z_sup
  obtain ⟨a, b, η, δ₀, hη, hδ₀, hδ₀_η, hconc, hlo_inf, hhi_sup, hinf_sup, hne_zq, hpert⟩ :=
    exists_concavity_interval_zqSet hK hJ hy hm hq i
  obtain ⟨_, hy_sup, hy_le, _⟩ := hpert 0 (by simpa using hδ₀)
  simp only [zero_smul, add_zero] at hy_sup hy_le
  have hle_is : z_inf ≤ z_sup :=
    let ⟨t₀, ht₀⟩ := hne_zq; (hinf_sup t₀ ht₀).1.trans (hinf_sup t₀ ht₀).2
  have hz_inf_Ioo : z_inf - y i ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hz_sup_Ioo : z_sup - y i ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hpointwise : ∀ h ∈ Set.Ioo (0 : ℝ) δ₀,
      -rightDeriv (K i) (z_inf - y i) ≤
        (intervalMax K J (y - h • Pi.single i 1) j - intervalMax K J y j) / (-h) ∧
      (intervalMax K J (y - h • Pi.single i 1) j - intervalMax K J y j) / (-h) ≤
        -rightDeriv (K i) (z_sup - y i + h) := fun h ⟨hh_pos, hh_lt⟩ ↦ by
    obtain ⟨_, hx_sup, hx_le, hdiff⟩ := hpert (-h) (by rwa [abs_neg, abs_of_pos hh_pos])
    rw [show y + (-h) • Pi.single i (1 : ℝ) = y - h • Pi.single i 1 by simp [sub_eq_add_neg]]
      at hx_sup hx_le hdiff
    rw [show (intervalMax K J (y - h • Pi.single i 1) j - intervalMax K J y j) / (-h) =
      (intervalMax K J y j - intervalMax K J (y - h • Pi.single i 1) j) / h by ring]
    refine ⟨(le_div_iff₀ hh_pos).mpr ?_, (div_le_iff₀ hh_pos).mpr ?_⟩
    · suffices intervalMax K J (y - h • Pi.single i 1) j ≤
          intervalMax K J y j + rightDeriv (K i) (z_inf - y i) * h by linarith
      rw [hx_sup]; refine csSup_le (hne_zq.image _) ?_; rintro _ ⟨t, ht, rfl⟩
      obtain ⟨ht_ge, ht_le⟩ := hinf_sup t ht
      have ht_0 : t - y i ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      have ht_sh : t - (y i + -h) ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      linarith [hdiff t ht, hy_le t ht,
        ((sub_le_rightDeriv_mul_of_concaveOn hconc ht_0 ht_sh).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right
            (antitoneOn_rightDeriv_of_concaveOn hconc hz_inf_Ioo ht_0 (by linarith)) hh_pos.le)]
    · suffices intervalMax K J y j ≤
          intervalMax K J (y - h • Pi.single i 1) j + (-rightDeriv (K i) (z_sup - y i + h)) * h by
        linarith
      rw [hy_sup]; refine csSup_le (hne_zq.image _) ?_; rintro _ ⟨t, ht, rfl⟩
      obtain ⟨ht_ge, ht_le⟩ := hinf_sup t ht
      have ht_0 : t - y i ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      have ht_sh : t - (y i + -h) ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      have hz_sh : z_sup - y i + h ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      linarith [hdiff t ht, hx_le t ht,
        ((sub_le_rightDeriv_mul_of_concaveOn hconc ht_sh ht_0).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right
            (neg_le_neg (antitoneOn_rightDeriv_of_concaveOn hconc ht_sh hz_sh (by linarith)))
            hh_pos.le)]
  have hev_lo : ∀ᶠ h : ℝ in 𝓝[>] 0, ((-rightDeriv (K i) (z_inf - y i) : ℝ) : EReal) ≤
      (((intervalMax K J (y - h • Pi.single i 1) j - intervalMax K J y j) / (-h) : ℝ) : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with h hh using EReal.coe_le_coe_iff.mpr (hpointwise h hh).1
  have hev_hi : ∀ᶠ h : ℝ in 𝓝[>] 0,
      (((intervalMax K J (y - h • Pi.single i 1) j - intervalMax K J y j) / (-h) : ℝ) : EReal) ≤
        ((-rightDeriv (K i) (z_sup - y i + h) : ℝ) : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with h hh using EReal.coe_le_coe_iff.mpr (hpointwise h hh).2
  refine ⟨?_, lowerLeftPartialDini_le_upperLeftPartialDini _ _ _, ?_⟩
  · rw [lowerLeftPartialDini_apply]; exact Filter.le_liminf_of_le (h := hev_lo)
  · have hadd_nhds : Filter.Tendsto (fun h : ℝ ↦ z_sup - y i + h) (𝓝 0) (𝓝 (z_sup - y i + 0)) :=
      tendsto_const_nhds.add tendsto_id; rw [add_zero] at hadd_nhds
    have hadd_map : Filter.Tendsto (fun h : ℝ ↦ z_sup - y i + h) (𝓝[>] 0) (𝓝[>] (z_sup - y i)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hadd_nhds.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with h hh
            exact Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hh]))
    have hlim : Filter.Tendsto
        (fun h : ℝ ↦ ((-rightDeriv (K i) (z_sup - y i + h) : ℝ) : EReal)) (𝓝[>] 0)
        (𝓝 ((-rightDeriv (K i) (z_sup - y i) : ℝ) : EReal)) :=
      EReal.tendsto_coe.mpr (((tendsto_rightDeriv_nhdsWithin_Ioi hconc hz_sup_Ioo).comp
        hadd_map).neg)
    rw [← hlim.limsup_eq, upperLeftPartialDini_apply]; exact Filter.limsup_le_limsup hev_hi

/-! ### Corollary 5.3: Limit partial Dini bounds on `Z_j(y)`, differentiability, and errata -/

/-- The minimum `sInf (zLimitSet K J y j)` belongs to `zLimitSet K J y j`. -/
theorem sInf_mem_zLimitSet {n : ℕ} {K : Fin n → ℝ → ℝ} (hK : ∀ r, IsSingularKernel (K r))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n)
    {j : Fin (n + 1)} (hm : intervalMaxEReal K J y j ≠ ⊥) :
    sInf (zLimitSet K J y j) ∈ zLimitSet K J y j :=
  (isCompact_zLimitSet K J y j).sInf_mem (zLimitSet_nonempty hK hJ hy hm)

/-- The maximum `sSup (zLimitSet K J y j)` belongs to `zLimitSet K J y j`. -/
theorem sSup_mem_zLimitSet {n : ℕ} {K : Fin n → ℝ → ℝ} (hK : ∀ r, IsSingularKernel (K r))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n)
    {j : Fin (n + 1)} (hm : intervalMaxEReal K J y j ≠ ⊥) :
    sSup (zLimitSet K J y j) ∈ zLimitSet K J y j :=
  (isCompact_zLimitSet K J y j).sSup_mem (zLimitSet_nonempty hK hJ hy hm)

private lemma zLimitSet_subset_Icc_sInf_sSup_zqSet {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ r, IsSingularKernel (K r)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ closedSimplex n) {j : Fin (n + 1)}
    (hm : intervalMaxEReal K J y j ≠ ⊥) {q : ℝ} (hq : 0 < q) :
    zLimitSet K J y j ⊆ Set.Icc (sInf (zqSet K J y j q)) (sSup (zqSet K J y j q)) := by
  have hsub : zqSet K J y j q ⊆ Set.Icc (sInf (zqSet K J y j q)) (sSup (zqSet K J y j q)) :=
    fun s hs ↦ ⟨csInf_le (zqSet_bddBelow hK hJ hy hm q) hs,
      le_csSup (zqSet_bddAbove hK hJ hy hm q) hs⟩
  exact fun _ ht ↦ closure_minimal hsub isClosed_Icc ((mem_zLimitSet_iff.mp ht) q hq)

private lemma fold_min_pos_le {α : Type*} (F : Finset α) (g : α → ℝ) (hg : ∀ a ∈ F, 0 < g a) :
    0 < F.fold min 1 g ∧ ∀ a ∈ F, F.fold min 1 g ≤ g a := by
  induction F using Finset.cons_induction with
  | empty => exact ⟨zero_lt_one, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | cons b s hb ih =>
    rw [Finset.fold_cons]; obtain ⟨hpos, hle⟩ := ih fun a ha ↦ hg a (Finset.mem_cons_of_mem ha)
    refine ⟨lt_min (hg b (Finset.mem_cons_self b s)) hpos, fun a ha ↦ ?_⟩
    rcases Finset.mem_cons.mp ha with rfl | has
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle a has)

private lemma exists_q_zqSet_disjoint_compact {n : ℕ} {K : Fin n → ℝ → ℝ}
    {J : ℝ → EReal} {y : Fin n → ℝ} {j : Fin (n + 1)} {S : Set ℝ} (hS : IsCompact S)
    (hdisj : ∀ t ∈ S, t ∉ zLimitSet K J y j) :
    ∃ q₀ > (0 : ℝ), ∀ q ∈ Set.Ioo 0 q₀, Disjoint (zqSet K J y j q) S := by
  have hcov : S ⊆ ⋃ q : {q : ℝ // 0 < q}, (closure (zqSet K J y j q.1))ᶜ := fun t htS ↦ by
    have ht_not := hdisj t htS; rw [mem_zLimitSet_iff] at ht_not; push Not at ht_not
    obtain ⟨q, hq, hnot_cl⟩ := ht_not; exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hnot_cl⟩
  obtain ⟨F, hF⟩ := hS.elim_finite_subcover
    (fun q : {q : ℝ // 0 < q} ↦ (closure (zqSet K J y j q.1))ᶜ)
    (fun _ ↦ isClosed_closure.isOpen_compl) hcov
  obtain ⟨hq_pos, hq_le⟩ := fold_min_pos_le F (fun q ↦ q.1) (fun q _ ↦ q.2)
  refine ⟨F.fold min 1 (fun q ↦ q.1), hq_pos, fun q ⟨_, hq_lt⟩ ↦ Set.disjoint_left.mpr ?_⟩
  intro t ht htS; have ht_un := hF htS; simp only [Set.mem_iUnion, Set.mem_compl_iff] at ht_un
  obtain ⟨q_i, hq_iF, hnot_cl⟩ := ht_un
  exact hnot_cl (closure_mono (zqSet_mono K J y j (hq_lt.le.trans (hq_le q_i hq_iF)))
    (subset_closure ht))

/-- As `q ↓ 0`, `sInf (zqSet K J y j q)` converges to `sInf (zLimitSet K J y j)`. -/
theorem tendsto_sInf_zqSet {n : ℕ} {K : Fin n → ℝ → ℝ} (hK : ∀ r, IsSingularKernel (K r))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n)
    {j : Fin (n + 1)} (hm : intervalMaxEReal K J y j ≠ ⊥) :
    Filter.Tendsto (fun q : ℝ ↦ sInf (zqSet K J y j q)) (𝓝[>] 0)
      (𝓝 (sInf (zLimitSet K J y j))) := by
  set z_min : ℝ := sInf (zLimitSet K J y j); have hz_min_mem := sInf_mem_zLimitSet hK hJ hy hm
  rw [tendsto_order]; refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · let mid : ℝ := (c + z_min) / 2
    obtain ⟨q₀, hq₀, hdisj⟩ := exists_q_zqSet_disjoint_compact (K := K) (J := J) (y := y) (j := j)
      ((isCompact_zqWindow K J y j).inter_right (isClosed_Iic (a := mid)))
      (fun t ⟨_, htle⟩ htZ ↦ by
        have hle := csInf_le (isCompact_zLimitSet K J y j).bddBelow htZ
        have htle' : t ≤ mid := htle; dsimp [mid] at htle'; linarith)
    filter_upwards [Ioo_mem_nhdsGT hq₀] with q hq
    have hmid_le : mid ≤ sInf (zqSet K J y j q) :=
      le_csInf (zqSet_spec hK hJ hy hm hq.1).2.1 fun t ht ↦ by
        by_contra hlt_mid; exact Set.disjoint_left.mp (hdisj q hq) ht
          ⟨zqSet_subset_zqWindow K J y j q ht, (not_le.mp hlt_mid).le⟩
    dsimp [mid] at hmid_le; linarith
  · filter_upwards [self_mem_nhdsWithin] with q hq_pos
    exact (zLimitSet_subset_Icc_sInf_sSup_zqSet hK hJ hy hm hq_pos hz_min_mem).1.trans_lt hc

/-- As `q ↓ 0`, `sSup (zqSet K J y j q)` converges to `sSup (zLimitSet K J y j)`. -/
theorem tendsto_sSup_zqSet {n : ℕ} {K : Fin n → ℝ → ℝ} (hK : ∀ r, IsSingularKernel (K r))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n)
    {j : Fin (n + 1)} (hm : intervalMaxEReal K J y j ≠ ⊥) :
    Filter.Tendsto (fun q : ℝ ↦ sSup (zqSet K J y j q)) (𝓝[>] 0)
      (𝓝 (sSup (zLimitSet K J y j))) := by
  set z_max : ℝ := sSup (zLimitSet K J y j); have hz_max_mem := sSup_mem_zLimitSet hK hJ hy hm
  rw [tendsto_order]; refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with q hq_pos
    exact hc.trans_le (zLimitSet_subset_Icc_sInf_sSup_zqSet hK hJ hy hm hq_pos hz_max_mem).2
  · let mid : ℝ := (z_max + c) / 2
    obtain ⟨q₀, hq₀, hdisj⟩ := exists_q_zqSet_disjoint_compact (K := K) (J := J) (y := y) (j := j)
      ((isCompact_zqWindow K J y j).inter_right (isClosed_Ici (a := mid)))
      (fun t ⟨_, htge⟩ htZ ↦ by
        have hle := le_csSup (isCompact_zLimitSet K J y j).bddAbove htZ
        have htge' : mid ≤ t := htge; dsimp [mid] at htge'; linarith)
    filter_upwards [Ioo_mem_nhdsGT hq₀] with q hq
    have hle_mid : sSup (zqSet K J y j q) ≤ mid :=
      csSup_le (zqSet_spec hK hJ hy hm hq.1).2.1 fun t ht ↦ by
        by_contra hgt_mid; exact Set.disjoint_left.mp (hdisj q hq) ht
          ⟨zqSet_subset_zqWindow K J y j q ht, (not_le.mp hgt_mid).le⟩
    dsimp [mid] at hle_mid; linarith

private lemma ereal_coe_le_of_forall_pos_sub_le {a : ℝ} {x : EReal}
    (h : ∀ ε > (0 : ℝ), ((a - ε : ℝ) : EReal) ≤ x) : (a : EReal) ≤ x := by
  by_contra hlt; replace hlt := lt_of_not_ge hlt
  rcases eq_or_ne x ⊥ with rfl | hx_bot
  · exact (EReal.bot_lt_coe (a - 1)).not_ge (h 1 zero_lt_one)
  · set r : ℝ := x.toReal
    have hx_coe : (r : EReal) = x :=
      EReal.coe_toReal (ne_of_lt (hlt.trans (EReal.coe_lt_top a))) hx_bot
    have hr_lt : r < a := EReal.coe_lt_coe_iff.mp (hx_coe.symm ▸ hlt)
    have hle := h ((a - r) / 2) (by linarith)
    rw [← hx_coe] at hle; linarith [EReal.coe_le_coe_iff.mp hle]

private lemma ereal_le_coe_of_forall_pos_le_add {a : ℝ} {x : EReal}
    (h : ∀ ε > (0 : ℝ), x ≤ ((a + ε : ℝ) : EReal)) : x ≤ (a : EReal) := by
  by_contra hlt; replace hlt := lt_of_not_ge hlt; set r : ℝ := x.toReal
  have hx_top : x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top (a + 1)) (h 1 zero_lt_one)
  have hx_coe : (r : EReal) = x :=
    EReal.coe_toReal hx_top (ne_of_gt ((EReal.bot_lt_coe a).trans hlt))
  have ha_lt : a < r := EReal.coe_lt_coe_iff.mp (hx_coe.symm ▸ hlt)
  have hle := h ((r - a) / 2) (by linarith)
  rw [← hx_coe] at hle; linarith [EReal.coe_le_coe_iff.mp hle]

/-- Corollary 5.3 (`cor:derivative`, general limit-set form): all four partial Dini derivatives of
`m_j` at `y` in coordinate `i` lie in `[-D_- K_i(min Z_j(y) - y_i), -D_+ K_i(max Z_j(y) - y_i)]`. -/
theorem corollary_partialDini_bounds_zLimitSet {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ r, IsSingularKernel (K r)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ openSimplex n) {j : Fin (n + 1)}
    (hm : intervalMaxEReal K J y j ≠ ⊥) (i : Fin n) :
    let z_min := sInf (zLimitSet K J y j); let z_max := sSup (zLimitSet K J y j)
    ((-leftDeriv (K i) (z_min - y i) : ℝ) : EReal) ≤
        lowerRightPartialDini (fun x ↦ intervalMax K J x j) y i ∧
      lowerRightPartialDini (fun x ↦ intervalMax K J x j) y i ≤
        upperRightPartialDini (fun x ↦ intervalMax K J x j) y i ∧
      upperRightPartialDini (fun x ↦ intervalMax K J x j) y i ≤
        ((-rightDeriv (K i) (z_max - y i) : ℝ) : EReal) ∧
      ((-leftDeriv (K i) (z_min - y i) : ℝ) : EReal) ≤
        lowerLeftPartialDini (fun x ↦ intervalMax K J x j) y i ∧
      lowerLeftPartialDini (fun x ↦ intervalMax K J x j) y i ≤
        upperLeftPartialDini (fun x ↦ intervalMax K J x j) y i ∧
      upperLeftPartialDini (fun x ↦ intervalMax K J x j) y i ≤
        ((-rightDeriv (K i) (z_max - y i) : ℝ) : EReal) := by
  intro z_min z_max; have hyc := openSimplex_subset_closedSimplex n hy
  obtain ⟨a, b, η, _, hη, _, _, hconc, hlo1, hhi1, _, _, _⟩ :=
    exists_concavity_interval_zqSet hK hJ hy hm zero_lt_one i
  have hmin_bds := zLimitSet_subset_Icc_sInf_sSup_zqSet hK hJ hyc hm zero_lt_one
    (sInf_mem_zLimitSet hK hJ hyc hm)
  have hmax_bds := zLimitSet_subset_Icc_sInf_sSup_zqSet hK hJ hyc hm zero_lt_one
    (sSup_mem_zLimitSet hK hJ hyc hm)
  have hz_min_Ioo : z_min - y i ∈ Set.Ioo a b :=
    ⟨by linarith [hmin_bds.1], by linarith [hmin_bds.2]⟩
  have hz_max_Ioo : z_max - y i ∈ Set.Ioo a b :=
    ⟨by linarith [hmax_bds.1], by linarith [hmax_bds.2]⟩
  have hlim_inf : Filter.Tendsto (fun q : ℝ ↦ sInf (zqSet K J y j q) - y i) (𝓝[>] 0)
      (𝓝[Set.Ioo a b] (z_min - y i)) := by
    have ht := (tendsto_sInf_zqSet hK hJ hyc hm).sub (tendsto_const_nhds (x := y i))
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
      (ht.eventually (Ioo_mem_nhds hz_min_Ioo.1 hz_min_Ioo.2))
  have hlim_sup : Filter.Tendsto (fun q : ℝ ↦ sSup (zqSet K J y j q) - y i) (𝓝[>] 0)
      (𝓝[Set.Ioo a b] (z_max - y i)) := by
    have ht := (tendsto_sSup_zqSet hK hJ hyc hm).sub (tendsto_const_nhds (x := y i))
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
      (ht.eventually (Ioo_mem_nhds hz_max_Ioo.1 hz_max_Ioo.2))
  have hlo_all : ∀ ε > (0 : ℝ), ∃ q > (0 : ℝ),
      sInf (zqSet K J y j q) - y i ∈ Set.Ioo a b ∧
      leftDeriv (K i) (sInf (zqSet K J y j q) - y i) < leftDeriv (K i) (z_min - y i) + ε :=
    fun ε hε ↦ by
      have hev := (hlim_inf.eventually (upperSemicontinuousOn_leftDeriv_of_concaveOn hconc
        (z_min - y i) hz_min_Ioo (leftDeriv (K i) (z_min - y i) + ε) (by linarith))).and
        ((hlim_inf.eventually self_mem_nhdsWithin).and (eventually_mem_set.mpr self_mem_nhdsWithin))
      obtain ⟨q, hlt_q, hIoo_q, hq_pos⟩ := hev.exists; exact ⟨q, hq_pos, hIoo_q, hlt_q⟩
  have hhi_all : ∀ ε > (0 : ℝ), ∃ q > (0 : ℝ),
      sSup (zqSet K J y j q) - y i ∈ Set.Ioo a b ∧
      rightDeriv (K i) (z_max - y i) - ε < rightDeriv (K i) (sSup (zqSet K J y j q) - y i) :=
    fun ε hε ↦ by
      have hev := (hlim_sup.eventually (lowerSemicontinuousOn_rightDeriv_of_concaveOn hconc
        (z_max - y i) hz_max_Ioo (rightDeriv (K i) (z_max - y i) - ε) (by linarith))).and
        ((hlim_sup.eventually self_mem_nhdsWithin).and (eventually_mem_set.mpr self_mem_nhdsWithin))
      obtain ⟨q, hgt_q, hIoo_q, hq_pos⟩ := hev.exists; exact ⟨q, hq_pos, hIoo_q, hgt_q⟩
  refine ⟨ereal_coe_le_of_forall_pos_sub_le fun ε hε ↦ ?_,
    lowerRightPartialDini_le_upperRightPartialDini _ _ _,
    ereal_le_coe_of_forall_pos_le_add fun ε hε ↦ ?_,
    ereal_coe_le_of_forall_pos_sub_le fun ε hε ↦ ?_,
    lowerLeftPartialDini_le_upperLeftPartialDini _ _ _,
    ereal_le_coe_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  · obtain ⟨q, hq, _, hlt_q⟩ := hlo_all ε hε
    exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans
      (demyanov_rightPartialDini_bounds hK hJ hy hm hq i).1
  · obtain ⟨q, hq, hIoo_q, hgt_q⟩ := hhi_all ε hε
    have hrl := rightDeriv_le_leftDeriv_of_concaveOn hconc hIoo_q
    exact (demyanov_rightPartialDini_bounds hK hJ hy hm hq i).2.2.trans
      (EReal.coe_le_coe_iff.mpr (by linarith))
  · obtain ⟨q, hq, hIoo_q, hlt_q⟩ := hlo_all ε hε
    have hrl := rightDeriv_le_leftDeriv_of_concaveOn hconc hIoo_q
    exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans
      (demyanov_leftPartialDini_bounds hK hJ hy hm hq i).1
  · obtain ⟨q, hq, _, hgt_q⟩ := hhi_all ε hε
    exact (demyanov_leftPartialDini_bounds hK hJ hy hm hq i).2.2.trans
      (EReal.coe_le_coe_iff.mpr (by linarith))

/-- Corollary 5.3 (`cor:derivative`, singleton `Z_j(y) = {z₀}` form): when
`zLimitSet K J y j = {z₀}`, all four partial Dini derivatives of `m_j` at `y` in coordinate `i`
lie in `[-D_- K_i(z₀ - y_i), -D_+ K_i(z₀ - y_i)]`. -/
theorem corollary_partialDini_bounds_singleton {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ r, IsSingularKernel (K r)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ openSimplex n) {j : Fin (n + 1)}
    (hm : intervalMaxEReal K J y j ≠ ⊥) {z₀ : ℝ} (hz : zLimitSet K J y j = {z₀}) (i : Fin n) :
    ((-leftDeriv (K i) (z₀ - y i) : ℝ) : EReal) ≤
        lowerRightPartialDini (fun x ↦ intervalMax K J x j) y i ∧
      lowerRightPartialDini (fun x ↦ intervalMax K J x j) y i ≤
        upperRightPartialDini (fun x ↦ intervalMax K J x j) y i ∧
      upperRightPartialDini (fun x ↦ intervalMax K J x j) y i ≤
        ((-rightDeriv (K i) (z₀ - y i) : ℝ) : EReal) ∧
      ((-leftDeriv (K i) (z₀ - y i) : ℝ) : EReal) ≤
        lowerLeftPartialDini (fun x ↦ intervalMax K J x j) y i ∧
      lowerLeftPartialDini (fun x ↦ intervalMax K J x j) y i ≤
        upperLeftPartialDini (fun x ↦ intervalMax K J x j) y i ∧
      upperLeftPartialDini (fun x ↦ intervalMax K J x j) y i ≤
        ((-rightDeriv (K i) (z₀ - y i) : ℝ) : EReal) := by
  simpa only [hz, csInf_singleton, csSup_singleton] using
    corollary_partialDini_bounds_zLimitSet hK hJ hy hm i

/-- Corollary 5.3 (`cor:derivative`, partial differentiability): if `zLimitSet K J y j = {z₀}` and
`K i` is differentiable at `z₀ - y i`, then `intervalMax K J · j` has `i`-th partial derivative
`-deriv (K i) (z₀ - y i)` at `y`. -/
theorem hasPartialDerivAt_intervalMax_of_singleton {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ r, IsSingularKernel (K r)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ openSimplex n) {j : Fin (n + 1)}
    (hm : intervalMaxEReal K J y j ≠ ⊥) {z₀ : ℝ} (hz : zLimitSet K J y j = {z₀})
    {i : Fin n} (hd : DifferentiableAt ℝ (K i) (z₀ - y i)) :
    HasDerivAt (fun t : ℝ ↦ intervalMax K J (y + t • Pi.single i 1) j)
      (-deriv (K i) (z₀ - y i)) 0 := by
  obtain ⟨hr1, hr2, hr3, hl1, hl2, hl3⟩ := corollary_partialDini_bounds_singleton hK hJ hy hm hz i
  simp only [leftDeriv_eq_deriv_of_differentiableAt hd,
    rightDeriv_eq_deriv_of_differentiableAt hd] at hr1 hr3 hl1 hl3
  exact hasDerivAt_of_partialDini_eq
    (le_antisymm (hr2.trans hr3) hr1) (le_antisymm hr3 (hr1.trans hr2))
    (le_antisymm (hl2.trans hl3) hl1) (le_antisymm hl3 (hl1.trans hl2))

private lemma exists_radius_concave_linear_approx {a b u₀ ε : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) (hu₀ : u₀ ∈ Set.Ioo a b)
    (hd : DifferentiableAt ℝ K u₀) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ u₁ ∈ Set.Icc (u₀ - δ) (u₀ + δ), ∀ u₂ ∈ Set.Icc (u₀ - δ) (u₀ + δ),
      |(K u₂ - K u₁) - deriv K u₀ * (u₂ - u₁)| ≤ ε * |u₂ - u₁| := by
  have hl_eq := leftDeriv_eq_deriv_of_differentiableAt hd
  have hr_eq := rightDeriv_eq_deriv_of_differentiableAt hd
  obtain ⟨δ₁, hδ₁, hb_l⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (upperSemicontinuousOn_leftDeriv_of_concaveOn hK u₀ hu₀ (deriv K u₀ + ε) (by linarith)))
  obtain ⟨δ₂, hδ₂, hb_r⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (lowerSemicontinuousOn_rightDeriv_of_concaveOn hK u₀ hu₀ (deriv K u₀ - ε) (by linarith)))
  let δ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (min ((u₀ - a) / 2) ((b - u₀) / 2))
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂))
    (lt_min (by linarith [hu₀.1]) (by linarith [hu₀.2]))
  have hsub_Ioo : Set.Icc (u₀ - δ) (u₀ + δ) ⊆ Set.Ioo a b := fun u hu ↦ by
    have hd_ua : δ ≤ (u₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hd_bu : δ ≤ (b - u₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hu.1, hu₀.1], by linarith [hu.2, hu₀.2]⟩
  have hderiv_near : ∀ u ∈ Set.Icc (u₀ - δ) (u₀ + δ),
      deriv K u₀ - ε ≤ rightDeriv K u ∧ leftDeriv K u ≤ deriv K u₀ + ε := fun u hu ↦ by
    have hdu : dist u u₀ ≤ δ :=
      (Real.dist_eq u u₀).trans_le (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    exact ⟨(hb_r ((hdu.trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt
        (by linarith)) (hsub_Ioo hu)).le,
      (hb_l ((hdu.trans ((min_le_left _ _).trans (min_le_left _ _))).trans_lt
        (by linarith)) (hsub_Ioo hu)).le⟩
  have ord : ∀ p ∈ Set.Icc (u₀ - δ) (u₀ + δ), ∀ q ∈ Set.Icc (u₀ - δ) (u₀ + δ), p < q →
      |(K q - K p) - deriv K u₀ * (q - p)| ≤ ε * (q - p) := fun p hp q hq hpq ↦ by
    have hlow := (hderiv_near q hq).1.trans
      ((rightDeriv_le_leftDeriv_of_concaveOn hK (hsub_Ioo hq)).trans
        (leftDeriv_le_slope_of_concaveOn hK (hsub_Ioo hp) (hsub_Ioo hq) hpq))
    have hhigh := (slope_le_rightDeriv_of_concaveOn hK (hsub_Ioo hp) (hsub_Ioo hq) hpq).trans
      ((rightDeriv_le_leftDeriv_of_concaveOn hK (hsub_Ioo hp)).trans (hderiv_near p hp).2)
    rw [slope_def_field] at hlow hhigh; have hpos : 0 < q - p := sub_pos.mpr hpq; rw [abs_le]
    exact ⟨by linarith [(le_div_iff₀ hpos).mp hlow], by linarith [(div_le_iff₀ hpos).mp hhigh]⟩
  refine ⟨δ, hδ_pos, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · rw [abs_of_pos (sub_pos.mpr hlt)]; exact ord u₁ hu₁ u₂ hu₂ hlt
  · simp
  · rw [show (K u₂ - K u₁) - deriv K u₀ * (u₂ - u₁) =
        -((K u₁ - K u₂) - deriv K u₀ * (u₁ - u₂)) by ring,
      abs_neg, abs_sub_comm u₂ u₁, abs_of_pos (sub_pos.mpr hgt)]; exact ord u₂ hu₂ u₁ hu₁ hgt

/-- Corollary 5.3 (`cor:derivative`, total Fréchet differentiability): if `Z_j(y) = {z₀}` and
every `K r` is differentiable at `z₀ - y r`, then `intervalMax K J · j` has Fréchet derivative
`∑ r, (-deriv (K r) (z₀ - y r)) • proj r` at `y`. -/
theorem hasFDerivAt_intervalMax_of_singleton {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ r, IsSingularKernel (K r)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ openSimplex n) {j : Fin (n + 1)}
    (hm : intervalMaxEReal K J y j ≠ ⊥) {z₀ : ℝ} (hz : zLimitSet K J y j = {z₀})
    (hd : ∀ r : Fin n, DifferentiableAt ℝ (K r) (z₀ - y r)) :
    HasFDerivAt (fun x ↦ intervalMax K J x j)
      (∑ r : Fin n, (-deriv (K r) (z₀ - y r)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r) y := by
  let L : (Fin n → ℝ) →L[ℝ] ℝ := ∑ r : Fin n, (-deriv (K r) (z₀ - y r)) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r
  have hL_apply : ∀ v : Fin n → ℝ, L v = ∑ r : Fin n, (-deriv (K r) (z₀ - y r)) * v r :=
    fun v ↦ by simp [L]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  have hyc := openSimplex_subset_closedSimplex n hy
  let ε' : ℝ := ε / ((n : ℝ) + 1); have hε' : 0 < ε' := by positivity
  have hex_r : ∀ r : Fin n, ∃ δ > (0 : ℝ),
      ∀ u₁ ∈ Set.Icc ((z₀ - y r) - δ) ((z₀ - y r) + δ),
      ∀ u₂ ∈ Set.Icc ((z₀ - y r) - δ) ((z₀ - y r) + δ),
        |(K r u₂ - K r u₁) - deriv (K r) (z₀ - y r) * (u₂ - u₁)| ≤ ε' * |u₂ - u₁| := fun r ↦ by
    obtain ⟨a, b, _, _, _, _, _, hconc, hlo1, hhi1, _, _, _⟩ :=
      exists_concavity_interval_zqSet hK hJ hy hm zero_lt_one r
    have hbds := zLimitSet_subset_Icc_sInf_sSup_zqSet hK hJ hyc hm zero_lt_one
      (hz ▸ Set.mem_singleton z₀)
    exact exists_radius_concave_linear_approx hconc ⟨by linarith [hbds.1], by linarith [hbds.2]⟩
      (hd r) hε'
  choose δ_r hδ_r hlin_r using hex_r
  obtain ⟨hδ_pos, hδ_le_mem⟩ := fold_min_pos_le (Finset.univ : Finset (Fin n)) δ_r
    (fun r _ ↦ hδ_r r)
  let δ : ℝ := (Finset.univ : Finset (Fin n)).fold min 1 δ_r
  have hδ_le : ∀ r : Fin n, δ ≤ δ_r r := fun r ↦ hδ_le_mem r (Finset.mem_univ r)
  have ht_inf := tendsto_sInf_zqSet hK hJ hyc hm; rw [hz, csInf_singleton] at ht_inf
  have ht_sup := tendsto_sSup_zqSet hK hJ hyc hm; rw [hz, csSup_singleton] at ht_sup
  have hev_q := (ht_inf.eventually (Ioo_mem_nhds (by linarith : z₀ - δ / 2 < z₀)
    (by linarith : z₀ < z₀ + δ / 2))).and ((ht_sup.eventually (Ioo_mem_nhds
      (by linarith : z₀ - δ / 2 < z₀) (by linarith : z₀ < z₀ + δ / 2))).and
      (eventually_mem_set.mpr self_mem_nhdsWithin))
  obtain ⟨q, hinf_q, hsup_q, hq_pos⟩ := hev_q.exists
  obtain ⟨hne_zq, η, hη, _, heval⟩ :=
    exists_zqSet_ball_eval hK hJ hyc (mem_openSimplex_iff.mp hy).1 hm hq_pos
  obtain ⟨r_os, hr_os, hball_os⟩ := Metric.mem_nhds_iff.mp ((isOpen_openSimplex n).mem_nhds hy)
  let ρ : ℝ := min (min η (δ / 2)) (r_os / 2)
  have hρ_pos : 0 < ρ := lt_min (lt_min hη (half_pos hδ_pos)) (half_pos hr_os)
  filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℝ) hρ_pos] with v hv
  rw [Metric.mem_ball, dist_zero_right] at hv; have hv_ros : ‖v‖ ≤ r_os / 2 :=
    hv.le.trans (min_le_right _ _)
  have hy_add_os : y + v ∈ openSimplex n :=
    hball_os (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith)
  have hy_add_cs := openSimplex_subset_closedSimplex n hy_add_os
  have hv_η : ‖(y + v) - y‖ ≤ η := by
    rw [add_sub_cancel_left]; exact hv.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hv_δ2 : ‖v‖ ≤ δ / 2 := hv.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨hy_sup, hy_le, hy_ev, _⟩ := heval y hyc (by simp [hη.le])
  obtain ⟨hx_sup, hx_le, hx_ev, _⟩ := heval (y + v) hy_add_cs hv_η
  have hterm_err : ∀ t ∈ zqSet K J y j q,
      |(sumTranslates K J (y + v) t).toReal - (sumTranslates K J y t).toReal - L v| ≤
        ε * ‖v‖ := fun t ht ↦ by
    have ht_inf_le := csInf_le (zqSet_bddBelow hK hJ hyc hm q) ht
    have ht_le_sup := le_csSup (zqSet_bddAbove hK hJ hyc hm q) ht
    have htz_abs := abs_le.mp (show |t - z₀| ≤ δ / 2 from
      abs_le.mpr ⟨by linarith [hinf_q.1], by linarith [hsup_q.2]⟩)
    rw [hx_ev t ht, hy_ev t ht, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, hL_apply,
      ← Finset.sum_sub_distrib]
    have hle_ε : (n : ℝ) * ε' ≤ ε := by
      rw [show ε' = ε / ((n : ℝ) + 1) from rfl, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    calc |∑ r : Fin n, ((K r (t - (y + v) r) - K r (t - y r)) - (-deriv (K r) (z₀ - y r)) * v r)|
        ≤ ∑ r : Fin n, |(K r (t - (y + v) r) - K r (t - y r)) - (-deriv (K r) (z₀ - y r)) * v r| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin n, ε' * ‖v‖ := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hvr : |v r| ≤ ‖v‖ := norm_le_pi_norm v r; have hδr := hδ_le r
          have hvr_abs := abs_le.mp (hvr.trans hv_δ2)
          have hu₁ : t - y r ∈ Set.Icc ((z₀ - y r) - δ_r r) ((z₀ - y r) + δ_r r) :=
            ⟨by linarith, by linarith⟩
          have hu₂ : t - (y + v) r ∈ Set.Icc ((z₀ - y r) - δ_r r) ((z₀ - y r) + δ_r r) := by
            simp only [Pi.add_apply]; exact ⟨by linarith, by linarith⟩
          have hlin := hlin_r r (t - y r) hu₁ (t - (y + v) r) hu₂
          have heq2 : (K r (t - (y + v) r) - K r (t - y r)) - (-deriv (K r) (z₀ - y r)) * v r =
              (K r (t - (y + v) r) - K r (t - y r)) -
                deriv (K r) (z₀ - y r) * ((t - (y + v) r) - (t - y r)) := by simp [Pi.add_apply]
          rw [heq2]; refine hlin.trans ?_
          rw [show (t - (y + v) r) - (t - y r) = -v r by simp, abs_neg]
          exact mul_le_mul_of_nonneg_left hvr hε'.le
      _ = ((n : ℝ) * ε') * ‖v‖ := by simp [mul_assoc]
      _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right hle_ε (norm_nonneg v)
  rw [Real.norm_eq_abs, abs_le]; refine ⟨?_, ?_⟩
  · suffices intervalMax K J y j ≤ intervalMax K J (y + v) j - L v + ε * ‖v‖ by linarith
    rw [hy_sup]; refine csSup_le (hne_zq.image _) ?_; rintro _ ⟨t, ht, rfl⟩
    linarith [(abs_le.mp (hterm_err t ht)).1, hx_le t ht]
  · suffices intervalMax K J (y + v) j ≤ intervalMax K J y j + L v + ε * ‖v‖ by linarith
    rw [hx_sup]; refine csSup_le (hne_zq.image _) ?_; rintro _ ⟨t, ht, rfl⟩
    linarith [(abs_le.mp (hterm_err t ht)).2, hy_le t ht]

/-- Corollary 5.3 (`cor:derivative`): when `Z_j(y) = {z₀}` and all `K r` are differentiable at
`z₀ - y r`, `intervalMax K J · j` is differentiable at `y`. -/
theorem differentiableAt_intervalMax_of_singleton {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ r, IsSingularKernel (K r)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ openSimplex n) {j : Fin (n + 1)}
    (hm : intervalMaxEReal K J y j ≠ ⊥) {z₀ : ℝ} (hz : zLimitSet K J y j = {z₀})
    (hd : ∀ r : Fin n, DifferentiableAt ℝ (K r) (z₀ - y r)) :
    DifferentiableAt ℝ (fun x ↦ intervalMax K J x j) y :=
  (hasFDerivAt_intervalMax_of_singleton hK hJ hy hm hz hd).differentiableAt

/-! ### Genuine-carrier counterexamples for Corollary 5.3 source discrepancies -/

private noncomputable def logAbsKernel (s : ℝ) : ℝ := Real.log |s|

private lemma logAbsKernel_eq_log (s : ℝ) : logAbsKernel s = Real.log s := Real.log_abs s

private lemma isSingularKernel_logAbsKernel : IsSingularKernel logAbsKernel := by
  have hfun : logAbsKernel = Real.log := funext logAbsKernel_eq_log
  rw [isSingularKernel_iff_tendsto_atBot, isKernelFunction_iff, hfun]
  refine ⟨⟨(strictConcaveOn_log_Iio.concaveOn).subset (fun _ hs ↦ hs.2) (convex_Ioo (-1) 0),
    (strictConcaveOn_log_Ioi.concaveOn).subset (fun _ hs ↦ hs.1) (convex_Ioo 0 1), ⊥,
    EReal.tendsto_coe_nhds_bot_iff.mpr Real.tendsto_log_nhdsGT_zero,
    EReal.tendsto_coe_nhds_bot_iff.mpr Real.tendsto_log_nhdsLT_zero⟩,
    Real.tendsto_log_nhdsGT_zero, Real.tendsto_log_nhdsLT_zero⟩

private lemma hasDerivAt_logAbsKernel {s : ℝ} (hs : s ≠ 0) : HasDerivAt logAbsKernel s⁻¹ s := by
  rw [show logAbsKernel = Real.log from funext logAbsKernel_eq_log]; exact Real.hasDerivAt_log hs

private noncomputable def threePointField (t : ℝ) : EReal :=
  if t = 1 / 8 ∨ t = 1 / 2 ∨ t = 7 / 8 then 0 else ⊥

private lemma isFieldFunction_threePointField : IsFieldFunction 2 threePointField := by
  rw [isFieldFunction_iff]
  refine ⟨⟨0, fun t _ ↦ by dsimp [threePointField]; split_ifs <;> simp⟩,
    Or.inl ⟨{1 / 8, 1 / 2, 7 / 8}, fun t ht ↦ ?_, ?_⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;>
      exact ⟨by norm_num, by dsimp [threePointField]; rw [ite_eq_left_iff.mpr (by norm_num)]; simp⟩
  · rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_singleton]

private noncomputable def baseNodesTwo : Fin 2 → ℝ := ![1 / 4, 3 / 4]

private lemma baseNodesTwo_mem_openSimplex : baseNodesTwo ∈ openSimplex 2 := by
  rw [mem_openSimplex_iff]; refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> simp [baseNodesTwo] <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp [baseNodesTwo] at hij ⊢; norm_num

private lemma threePointField_intervalMax_nhds {K : Fin 2 → ℝ → ℝ}
    (hK : ∀ r, IsSingularKernel (K r)) :
    baseNodesTwo ∈ regularitySet K threePointField ∧
      zLimitSet K threePointField baseNodesTwo 1 = {1 / 2} ∧
      ∀ x : Fin 2 → ℝ, ‖x - baseNodesTwo‖ < 1 / 16 →
        intervalMax K threePointField x 1 = K 0 (1 / 2 - x 0) + K 1 (1 / 2 - x 1) := by
  have hy_os := baseNodesTwo_mem_openSimplex; have hy_cs := openSimplex_subset_closedSimplex 2 hy_os
  have hball_eval : ∀ x : Fin 2 → ℝ, ‖x - baseNodesTwo‖ < 1 / 16 →
      intervalMaxEReal K threePointField x 1 =
        ((K 0 (1 / 2 - x 0) + K 1 (1 / 2 - x 1) : ℝ) : EReal) := fun x hx ↦ by
    have hx0 : |x 0 - 1 / 4| < 1 / 16 := by
      simpa [baseNodesTwo] using (norm_le_pi_norm (x - baseNodesTwo) 0).trans_lt hx
    have hx1 : |x 1 - 3 / 4| < 1 / 16 := by
      simpa [baseNodesTwo] using (norm_le_pi_norm (x - baseNodesTwo) 1).trans_lt hx
    have hx0_bds := abs_lt.mp hx0; have hx1_bds := abs_lt.mp hx1
    have hcs1 : extNode x (1 : Fin 3).castSucc = x 0 := extNode_succ_castSucc x 0
    have hsc1 : extNode x (1 : Fin 3).succ = x 1 := extNode_succ_castSucc x 1
    have hhalf_mem : (1 / 2 : ℝ) ∈ nodeInterval x 1 := by
      rw [mem_nodeInterval_iff, hcs1, hsc1]; exact ⟨by linarith, by linarith⟩
    have hval_half : sumTranslates K threePointField x (1 / 2) =
        ((K 0 (1 / 2 - x 0) + K 1 (1 / 2 - x 1) : ℝ) : EReal) := by
      have hJhalf : threePointField (1 / 2) = 0 := by
        dsimp [threePointField]; rw [ite_eq_left_iff.mpr (by norm_num)]
      have hIoo : ∀ r : Fin 2, (1 / 2 : ℝ) - x r ∈ Set.Ioo (-1 : ℝ) 1 :=
        Fin.forall_fin_two.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hne_r : ∀ r : Fin 2, (1 / 2 : ℝ) ≠ x r :=
        Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩
      rw [sumTranslates_apply, hJhalf, zero_add, pureSumTranslates_eq_coe_of_sub_mem_Ioo hIoo hne_r,
        Fin.sum_univ_two]
    rw [intervalMaxEReal_apply]
    refine le_antisymm (sSup_le ?_) (hval_half ▸ le_sSup ⟨1 / 2, hhalf_mem, rfl⟩)
    rintro _ ⟨t, ht, rfl⟩; rw [mem_nodeInterval_iff, hcs1, hsc1] at ht
    by_cases hth : t = 1 / 2
    · rw [hth, hval_half]
    · have hJt : threePointField t = ⊥ := by
        dsimp [threePointField]; split_ifs with hor
        · rcases hor with rfl | rfl | rfl <;> [linarith; exact absurd rfl hth; linarith]
        · rfl
      rw [sumTranslates_apply, hJt, EReal.bot_add]; exact bot_le
  have hne_bot_pt : ∀ (j : Fin 3) (t : ℝ), t ∈ nodeInterval baseNodesTwo j → t ∈ Set.Ioo 0 1 →
      threePointField t = 0 → (∀ r : Fin 2, t ≠ baseNodesTwo r) →
      intervalMaxEReal K threePointField baseNodesTwo j ≠ ⊥ := fun j t hmem ht01 hJt hne_r hbot ↦ by
    rw [intervalMaxEReal_apply, sSup_eq_bot] at hbot
    have ht_bot := hbot _ ⟨t, hmem, rfl⟩; rw [sumTranslates_apply, hJt, zero_add] at ht_bot
    exact pureSumTranslates_ne_bot_of_ne_nodes hy_cs ht01 hne_r ht_bot
  have hy_reg : baseNodesTwo ∈ regularitySet K threePointField := by
    rw [mem_regularitySet_iff]; refine ⟨hy_os, Fin.forall_fin_succ.mpr ⟨?_,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩⟩
    · refine hne_bot_pt 0 (1 / 8) ?_ (by norm_num)
        (by dsimp [threePointField]; rw [ite_eq_left_iff.mpr (by norm_num)])
        (Fin.forall_fin_two.mpr ⟨by norm_num [baseNodesTwo], by norm_num [baseNodesTwo]⟩)
      rw [mem_nodeInterval_iff, show (0 : Fin 3).castSucc = 0 from rfl, extNode_zero,
        show (0 : Fin 3).succ = (0 : Fin 2).castSucc.succ from rfl, extNode_succ_castSucc]
      norm_num [baseNodesTwo]
    · change intervalMaxEReal K threePointField baseNodesTwo 1 ≠ ⊥
      rw [hball_eval baseNodesTwo (by simp)]; exact EReal.coe_ne_bot _
    · refine hne_bot_pt 2 (7 / 8) ?_ (by norm_num)
        (by dsimp [threePointField]; rw [ite_eq_left_iff.mpr (by norm_num)])
        (Fin.forall_fin_two.mpr ⟨by norm_num [baseNodesTwo], by norm_num [baseNodesTwo]⟩)
      rw [mem_nodeInterval_iff,
        show (2 : Fin 3).castSucc = (1 : Fin 2).castSucc.succ from rfl, extNode_succ_castSucc,
        show (2 : Fin 3).succ = Fin.last 3 from rfl, extNode_last]
      norm_num [baseNodesTwo]
  have hm1 := (mem_regularitySet_iff.mp hy_reg).2 1
  have hz_eq : zLimitSet K threePointField baseNodesTwo 1 = {1 / 2} := by
    have hsub_zq : zqSet K threePointField baseNodesTwo 1 1 ⊆ {1 / 2} := fun t ht ↦ by
      have ht_node := (zqSet_spec hK isFieldFunction_threePointField hy_cs hm1 zero_lt_one).1 ht
      rw [mem_nodeInterval_iff,
        show (1 : Fin 3).castSucc = (0 : Fin 2).castSucc.succ from rfl, extNode_succ_castSucc,
        show (1 : Fin 3).succ = (1 : Fin 2).castSucc.succ from rfl,
        extNode_succ_castSucc] at ht_node
      simp only [baseNodesTwo, Matrix.cons_val_zero, Matrix.cons_val_one] at ht_node
      by_contra hne
      have hJt : threePointField t = ⊥ := by
        dsimp [threePointField]; split_ifs with hor
        · rcases hor with rfl | rfl | rfl <;> [linarith; exact absurd rfl hne; linarith]
        · rfl
      have hge := (mem_zqSet_iff.mp ht).2
      rw [sumTranslates_apply, hJt, EReal.bot_add] at hge; exact (EReal.bot_lt_coe _).not_ge hge
    have hsub_lim : zLimitSet K threePointField baseNodesTwo 1 ⊆ {1 / 2} := fun t ht ↦
      closure_minimal hsub_zq isClosed_singleton ((mem_zLimitSet_iff.mp ht) 1 zero_lt_one)
    obtain ⟨w, hw⟩ := zLimitSet_nonempty hK isFieldFunction_threePointField hy_cs hm1
    exact Set.Subset.antisymm hsub_lim
      (Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp (hsub_lim hw)) ▸ hw))
  refine ⟨hy_reg, hz_eq, fun x hx ↦ ?_⟩
  rw [intervalMax_apply, hball_eval x hx, EReal.toReal_coe]

/-- Counterexample for the kernel-subscript typo in `arXiv:2112.11029v3`, Corollary 5.3
(`cor:derivative`): for `K_1(s) = log |s|` (`K 0`), `K_2(s) = 2 log |s|` (`K 1`), and
`y = (1/4, 3/4) ∈ Y`, `Z_1(y) = {1/2}` while `∂_2 m_1(y) = -K_2'(-1/4) = 8 ≠ -K_1'(-1/4) = 4`. -/
theorem counterexample_corollary_derivative_index_typo :
    ∃ (K : Fin 2 → ℝ → ℝ) (J : ℝ → EReal) (y : Fin 2 → ℝ),
      (∀ r : Fin 2, IsSingularKernel (K r)) ∧
      (∀ r : Fin 2, ∀ s ≠ (0 : ℝ), DifferentiableAt ℝ (K r) s) ∧
      IsFieldFunction 2 J ∧ y ∈ regularitySet K J ∧ zLimitSet K J y 1 = {1 / 2} ∧
      HasDerivAt (fun t : ℝ ↦ intervalMax K J (y + t • Pi.single 1 1) 1)
        (-deriv (K 1) (1 / 2 - y 1)) 0 ∧
      ¬ HasDerivAt (fun t : ℝ ↦ intervalMax K J (y + t • Pi.single 1 1) 1)
        (-deriv (K 0) (1 / 2 - y 1)) 0 := by
  let K : Fin 2 → ℝ → ℝ := ![logAbsKernel, fun s ↦ 2 * logAbsKernel s]
  have hK : ∀ r : Fin 2, IsSingularKernel (K r) := by
    refine Fin.forall_fin_two.mpr ⟨isSingularKernel_logAbsKernel, ?_⟩
    change IsSingularKernel (fun s ↦ 2 * logAbsKernel s)
    obtain ⟨hker, hgt, hlt⟩ := isSingularKernel_iff_tendsto_atBot.mp isSingularKernel_logAbsKernel
    rw [isSingularKernel_iff_tendsto_atBot, isKernelFunction_iff]
    have hgt2 := (Filter.tendsto_const_mul_atBot_of_pos (by norm_num : (0 : ℝ) < 2)).mpr hgt
    have hlt2 := (Filter.tendsto_const_mul_atBot_of_pos (by norm_num : (0 : ℝ) < 2)).mpr hlt
    exact ⟨⟨hker.concaveOn_Ioo_neg.smul (by norm_num : (0 : ℝ) ≤ 2),
      hker.concaveOn_Ioo_pos.smul (by norm_num : (0 : ℝ) ≤ 2), ⊥,
      EReal.tendsto_coe_nhds_bot_iff.mpr hgt2, EReal.tendsto_coe_nhds_bot_iff.mpr hlt2⟩,
      hgt2, hlt2⟩
  have hdiff : ∀ r : Fin 2, ∀ s ≠ (0 : ℝ), DifferentiableAt ℝ (K r) s :=
    Fin.forall_fin_two.mpr ⟨fun _ hs ↦ (hasDerivAt_logAbsKernel hs).differentiableAt,
      fun _ hs ↦ ((hasDerivAt_logAbsKernel hs).const_mul 2).differentiableAt⟩
  obtain ⟨hy_reg, hz_eq, _⟩ := threePointField_intervalMax_nhds hK
  have hy1 : (1 / 2 : ℝ) - baseNodesTwo 1 = -1 / 4 := by norm_num [baseNodesTwo]
  have hd_true := hasPartialDerivAt_intervalMax_of_singleton hK isFieldFunction_threePointField
    baseNodesTwo_mem_openSimplex ((mem_regularitySet_iff.mp hy_reg).2 1) hz_eq
    (hdiff 1 _ (by rw [hy1]; norm_num))
  have hd0_val : -deriv (K 0) (1 / 2 - baseNodesTwo 1) = 4 := by
    rw [hy1]; change -deriv logAbsKernel (-1 / 4) = 4
    rw [(hasDerivAt_logAbsKernel (by norm_num : (-1 / 4 : ℝ) ≠ 0)).deriv]; norm_num
  have hd1_val : -deriv (K 1) (1 / 2 - baseNodesTwo 1) = 8 := by
    rw [hy1]; change -deriv (fun s ↦ 2 * logAbsKernel s) (-1 / 4) = 8
    rw [((hasDerivAt_logAbsKernel (by norm_num : (-1 / 4 : ℝ) ≠ 0)).const_mul 2).deriv]; norm_num
  exact ⟨K, threePointField, baseNodesTwo, hK, hdiff, isFieldFunction_threePointField,
    hy_reg, hz_eq, hd_true, fun hd_false ↦ by linarith [hd_true.unique hd_false]⟩

private lemma concaveOn_affine (c d : ℝ) {s : Set ℝ} (hs : Convex ℝ s) :
    ConcaveOn ℝ s (fun x ↦ c * x + d) :=
  ⟨hs, fun _ _ _ _ a b _ _ hab ↦ by dsimp [smul_eq_mul]; linear_combination d * hab⟩

private noncomputable def kinkKernel (s : ℝ) : ℝ := Real.log |s| + min 0 (-4 * |s| + 1)

private lemma isSingularKernel_kinkKernel : IsSingularKernel kinkKernel := by
  obtain ⟨hker, hgt, hlt⟩ := isSingularKernel_iff_tendsto_atBot.mp isSingularKernel_logAbsKernel
  have hconc_neg : ConcaveOn ℝ (Set.Ioo (-1) 0) kinkKernel := by
    have hmin_neg : ConcaveOn ℝ (Set.Ioo (-1) 0) (fun s : ℝ ↦ min 0 (-4 * |s| + 1)) :=
      ((concaveOn_const (0 : ℝ) (convex_Ioo (-1) 0)).inf
        (concaveOn_affine 4 1 (convex_Ioo (-1) 0))).congr fun s hs ↦ by
          change min (0 : ℝ) (4 * s + 1) = min 0 (-4 * |s| + 1); rw [abs_of_neg hs.2]; ring_nf
    exact (hker.concaveOn_Ioo_neg.add hmin_neg).congr fun _ _ ↦ rfl
  have hconc_pos : ConcaveOn ℝ (Set.Ioo 0 1) kinkKernel := by
    have hmin_pos : ConcaveOn ℝ (Set.Ioo 0 1) (fun s : ℝ ↦ min 0 (-4 * |s| + 1)) :=
      ((concaveOn_const (0 : ℝ) (convex_Ioo 0 1)).inf
        (concaveOn_affine (-4) 1 (convex_Ioo 0 1))).congr fun s hs ↦ by
          change min (0 : ℝ) (-4 * s + 1) = min 0 (-4 * |s| + 1); rw [abs_of_pos hs.1]
    exact (hker.concaveOn_Ioo_pos.add hmin_pos).congr fun _ _ ↦ rfl
  have heq_near0 : ∀ s : ℝ, |s| < 1 / 4 → kinkKernel s = logAbsKernel s := fun s hs ↦ by
    dsimp [kinkKernel, logAbsKernel]; rw [min_eq_left (by linarith), add_zero]
  have hev_gt : logAbsKernel =ᶠ[𝓝[>] (0 : ℝ)] kinkKernel := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
    exact (heq_near0 s (by rw [abs_of_pos hs.1]; exact hs.2)).symm
  have hev_lt : logAbsKernel =ᶠ[𝓝[<] (0 : ℝ)] kinkKernel := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 / 4 : ℝ) < 0)] with s hs
    exact (heq_near0 s (by rw [abs_of_neg hs.2]; linarith [hs.1])).symm
  have hgt_k := hgt.congr' hev_gt; have hlt_k := hlt.congr' hev_lt
  rw [isSingularKernel_iff_tendsto_atBot, isKernelFunction_iff]
  exact ⟨⟨hconc_neg, hconc_pos, ⊥, EReal.tendsto_coe_nhds_bot_iff.mpr hgt_k,
    EReal.tendsto_coe_nhds_bot_iff.mpr hlt_k⟩, hgt_k, hlt_k⟩

private lemma not_differentiableAt_kinkKernel : ¬ DifferentiableAt ℝ kinkKernel (-1 / 4) := by
  intro hd
  have hd_left : HasDerivWithinAt kinkKernel 0 (Set.Iio (-1 / 4)) (-1 / 4) := by
    have h1 := Real.hasDerivAt_log (by norm_num : (-1 / 4 : ℝ) ≠ 0)
    have h2 : HasDerivAt (fun s : ℝ ↦ 4 * s + 1) 4 (-1 / 4 : ℝ) := by
      simpa using ((hasDerivAt_id (-1 / 4 : ℝ)).const_mul (4 : ℝ)).add_const (1 : ℝ)
    have hbase : HasDerivAt (fun s : ℝ ↦ Real.log s + (4 * s + 1)) 0 (-1 / 4 : ℝ) := by
      convert h1.add h2 using 1; norm_num
    refine hbase.hasDerivWithinAt.congr (fun s hs ↦ ?_)
      (by dsimp [kinkKernel]; rw [Real.log_abs]; norm_num)
    dsimp [kinkKernel]; rw [Real.log_abs, abs_of_neg (hs.trans (by norm_num)),
      min_eq_right (by linarith [Set.mem_Iio.mp hs])]; ring
  have hd_right : HasDerivWithinAt kinkKernel (-4) (Set.Ioi (-1 / 4)) (-1 / 4) := by
    have hbase : HasDerivAt Real.log (-4) (-1 / 4 : ℝ) := by
      simpa [show (-1 / 4 : ℝ)⁻¹ = -4 by norm_num] using
        Real.hasDerivAt_log (by norm_num : (-1 / 4 : ℝ) ≠ 0)
    have hIoo : HasDerivWithinAt kinkKernel (-4) (Set.Ioo (-1 / 4) 0) (-1 / 4) := by
      refine (hbase.hasDerivWithinAt.mono Set.Ioo_subset_Ioi_self).congr (fun s hs ↦ ?_)
        (by dsimp [kinkKernel]; rw [Real.log_abs]; norm_num)
      dsimp [kinkKernel]; rw [Real.log_abs, abs_of_neg hs.2, min_eq_left (by linarith [hs.1]),
        add_zero]
    have hd1 : Set.Ioo (-1 / 4 : ℝ) 0 \ {-1 / 4} = Set.Ioo (-1 / 4) 0 := by
      ext x; simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff, and_iff_left_iff_imp]
      exact fun h ↦ h.1.ne'
    have hd2 : Set.Ioi (-1 / 4 : ℝ) \ {-1 / 4} = Set.Ioi (-1 / 4) := by
      ext x; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff, and_iff_left_iff_imp]
      exact ne_of_gt
    rwa [hasDerivWithinAt_iff_tendsto_slope, hd2,
      ← nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (-1 / 4 : ℝ) < 0), ← hd1,
      ← hasDerivWithinAt_iff_tendsto_slope]
  have hl : deriv kinkKernel (-1 / 4) = 0 :=
    (leftDeriv_eq_deriv_of_differentiableAt hd).symm.trans
      ((leftDeriv_apply kinkKernel (-1 / 4)).trans
        (hd_left.derivWithin (uniqueDiffWithinAt_Iio (-1 / 4))))
  have hr : deriv kinkKernel (-1 / 4) = -4 :=
    (rightDeriv_eq_deriv_of_differentiableAt hd).symm.trans
      ((rightDeriv_apply kinkKernel (-1 / 4)).trans
        (hd_right.derivWithin (uniqueDiffWithinAt_Ioi (-1 / 4))))
  linarith

/-- Counterexample showing that in `arXiv:2112.11029v3`, Corollary 5.3 (`cor:derivative`),
differentiability of `K_j` alone when `Z_j(y) = {z_j}` does not yield Fréchet differentiability of
`m_j` at `y`: for `K_1(s) = log |s|`, singular `K_2` with a concave corner at `-1/4`, and
`y = (1/4, 3/4)`, `Z_1(y) = {1/2}` yet `m_1` is not differentiable at `y`. -/
theorem counterexample_corollary_derivative_not_fderiv :
    ∃ (K : Fin 2 → ℝ → ℝ) (J : ℝ → EReal) (y : Fin 2 → ℝ),
      (∀ r : Fin 2, IsSingularKernel (K r)) ∧ (∀ s ≠ (0 : ℝ), DifferentiableAt ℝ (K 0) s) ∧
      IsFieldFunction 2 J ∧ y ∈ regularitySet K J ∧ zLimitSet K J y 1 = {1 / 2} ∧
      ¬ DifferentiableAt ℝ (fun x ↦ intervalMax K J x 1) y := by
  let K : Fin 2 → ℝ → ℝ := ![logAbsKernel, kinkKernel]
  have hK : ∀ r : Fin 2, IsSingularKernel (K r) :=
    Fin.forall_fin_two.mpr ⟨isSingularKernel_logAbsKernel, isSingularKernel_kinkKernel⟩
  obtain ⟨hy_reg, hz_eq, hball⟩ := threePointField_intervalMax_nhds hK
  refine ⟨K, threePointField, baseNodesTwo, hK,
    fun _ hs ↦ (hasDerivAt_logAbsKernel hs).differentiableAt,
    isFieldFunction_threePointField, hy_reg, hz_eq, fun hd_m ↦ ?_⟩
  let φ : ℝ → Fin 2 → ℝ := fun s ↦ ![1 / 4, 1 / 2 - s]
  have hφ_diff : DifferentiableAt ℝ φ (-1 / 4 : ℝ) :=
    differentiableAt_pi.mpr (Fin.forall_fin_two.mpr ⟨differentiableAt_const (1 / 4 : ℝ),
      (differentiableAt_const (1 / 2 : ℝ)).sub differentiableAt_id⟩)
  have hφ_at : φ (-1 / 4) = baseNodesTwo := by
    ext r; revert r; exact Fin.forall_fin_two.mpr ⟨rfl, by simp [φ, baseNodesTwo]; norm_num⟩
  have hcomp_diff := (hφ_at ▸ hd_m).comp (-1 / 4) hφ_diff
  have heq_nhds : (fun s ↦ intervalMax K threePointField (φ s) 1 - K 0 (1 / 4)) =ᶠ[𝓝 (-1 / 4)]
      kinkKernel := by
    filter_upwards [Metric.ball_mem_nhds (-1 / 4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 16)] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hle : ‖φ s - baseNodesTwo‖ ≤ |s - (-1 / 4)| :=
      (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr (Fin.forall_fin_two.mpr
        ⟨by simp [φ, baseNodesTwo],
         by simp only [Pi.sub_apply, φ, baseNodesTwo, Matrix.cons_val_one, Matrix.cons_val_zero,
              Real.norm_eq_abs]; rw [← abs_neg]; ring_nf; exact le_rfl⟩)
    rw [hball (φ s) (hle.trans_lt hs)]
    change K 0 (1 / 2 - 1 / 4) + kinkKernel (1 / 2 - (1 / 2 - s)) - K 0 (1 / 4) = kinkKernel s
    ring_nf
  exact not_differentiableAt_kinkKernel
    ((hcomp_diff.sub (differentiableAt_const _)).congr_of_eventuallyEq heq_nhds.symm)

/-! ### Remark 5.4: Singleton `Z_j(y) = {z_j}` under concavity and strict concavity -/

private lemma convex_relIntIcc_nodeInterval {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    (j : Fin (n + 1)) : Convex ℝ (relIntIcc (nodeInterval y j)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [relIntIcc_nodeInterval_zero]; exact convex_Icc 0 1
  · by_cases hj0 : j.1 = 0
    · rw [relIntIcc_nodeInterval_of_val_eq_zero hy hn hj0]; exact convex_Ico _ _
    · by_cases hjn : j.1 = n
      · rw [relIntIcc_nodeInterval_of_val_eq_n hy hn hjn]; exact convex_Ioc _ _
      · rw [relIntIcc_nodeInterval_of_pos_of_lt hy (Nat.pos_of_ne_zero hj0) (by omega)]
        exact convex_Ioo _ _

private lemma relIntIcc_sub_mem_concavity_Ioo {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    (j : Fin (n + 1)) (i : Fin n) :
    (i.1 < j.1 → ∀ t ∈ relIntIcc (nodeInterval y j), t - y i ∈ Set.Ioo (0 : ℝ) 1) ∧
      (j.1 ≤ i.1 → ∀ t ∈ relIntIcc (nodeInterval y j), t - y i ∈ Set.Ioo (-1 : ℝ) 0) := by
  obtain ⟨hy_Ioo, hy_sm⟩ := mem_openSimplex_iff.mp hy
  have hyc := openSimplex_subset_closedSimplex n hy
  refine ⟨fun hij t ht ↦ ?_, fun hij t ht ↦ ?_⟩
  · have ht01 := nodeInterval_subset_Icc hyc j (relIntIcc_subset _ ht)
    rw [relIntIcc_nodeInterval_eq hy j, Set.mem_ofPred_eq] at ht
    let i₀ : Fin n := ⟨j.1 - 1, by omega⟩; have h1 := ht.2.1
    rw [show j.castSucc = i₀.castSucc.succ from Fin.ext (by simp [i₀]; omega),
      extNode_succ_castSucc] at h1
    have hlt_i₀ := h1 (hy_Ioo i₀).1; have hle_i : y i ≤ y i₀ :=
      hy_sm.monotone (Fin.mk_le_mk.mpr (by omega))
    exact ⟨by linarith, by linarith [(hy_Ioo i).1, ht01.2]⟩
  · have ht01 := nodeInterval_subset_Icc hyc j (relIntIcc_subset _ ht)
    rw [relIntIcc_nodeInterval_eq hy j, Set.mem_ofPred_eq] at ht
    let i₁ : Fin n := ⟨j.1, by omega⟩; have h2 := ht.2.2
    rw [show j.succ = i₁.castSucc.succ from Fin.ext (by simp [i₁]), extNode_succ_castSucc] at h2
    have hlt_i₁ := h2 (hy_Ioo i₁).2; have hle_i : y i₁ ≤ y i :=
      hy_sm.monotone (Fin.mk_le_mk.mpr hij)
    exact ⟨by linarith [(hy_Ioo i).2, ht01.1], by linarith⟩

private lemma mem_relIntIcc_of_sumTranslates_ne_bot {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ r, IsSingularKernel (K r)) {J : ℝ → EReal} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    {j : Fin (n + 1)} {t : ℝ} (ht : t ∈ nodeInterval y j)
    (hne : sumTranslates K J y t ≠ ⊥) : t ∈ relIntIcc (nodeInterval y j) := by
  by_contra hnot; rw [relIntIcc_nodeInterval_eq hy j, Set.mem_ofPred_eq, not_and] at hnot
  have hnot2 := hnot ht; rw [not_and_or, Classical.not_imp, Classical.not_imp] at hnot2
  have ht_bds := mem_nodeInterval_iff.mp ht
  have hex_node : ∃ r : Fin n, y r = t := by
    rcases hnot2 with ⟨ha_pos, hle_a⟩ | ⟨hb_lt1, hge_b⟩
    · have heq_a : t = extNode y j.castSucc := le_antisymm (not_lt.mp hle_a) ht_bds.1
      have hj0 : j.1 ≠ 0 := fun h ↦ by
        rw [show j.castSucc = 0 from Fin.ext h, extNode_zero] at ha_pos; exact lt_irrefl 0 ha_pos
      let r : Fin n := ⟨j.1 - 1, by omega⟩
      exact ⟨r, by rw [heq_a, show j.castSucc = r.castSucc.succ from Fin.ext (by simp [r]; omega),
        extNode_succ_castSucc]⟩
    · have heq_b : t = extNode y j.succ := le_antisymm ht_bds.2 (not_lt.mp hge_b)
      have hj_lt : j.1 < n := by
        by_contra hc; have hjn : j.1 = n := by omega
        rw [show j.succ = Fin.last (n + 1) from Fin.ext (by simp [hjn]), extNode_last] at hb_lt1
        exact lt_irrefl 1 hb_lt1
      let r : Fin n := ⟨j.1, hj_lt⟩
      exact ⟨r, by rw [heq_b, show j.succ = r.castSucc.succ from Fin.ext (by simp [r]),
        extNode_succ_castSucc]⟩
  obtain ⟨r, hrt⟩ := hex_node; apply hne
  rw [sumTranslates_apply, EReal.add_eq_bot_iff]; right; rw [pureSumTranslates_apply]
  have hbot_term : kernelExt (K r) (t - y r) = ⊥ := by
    rw [hrt, sub_self]; exact (hK r).kernelExt_zero
  rw [(Finset.add_sum_erase Finset.univ (fun i ↦ kernelExt (K i) (t - y i))
    (Finset.mem_univ r)).symm, hbot_term, EReal.bot_add]

private lemma concaveOn_finset_sum {ι : Type*} (s : Finset ι) {D : Set ℝ} (hD : Convex ℝ D)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ConcaveOn ℝ D (f i)) :
    ConcaveOn ℝ D (fun t ↦ ∑ i ∈ s, f i t) := by
  induction s using Finset.cons_induction with
  | empty => simpa using concaveOn_const (0 : ℝ) hD
  | cons a s ha ih =>
    exact ((hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))).congr fun t _ ↦
        (Finset.sum_cons (f := fun i ↦ f i t) ha).symm

/-- Remark 5.4 (`rem:demyanov`): when `J` is upper semicontinuous on `[0, 1]` and concave on its
effective domain in `nodeInterval y j`, and either some `K r` or `J` is strictly concave, `F(y, ·)`
has a unique maximizer `z₀ ∈ relIntIcc (nodeInterval y j)` and `zLimitSet K J y j = {z₀}`. -/
theorem zLimitSet_eq_singleton_of_concave_strictConcave {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ r, IsSingularKernel (K r)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJ_usc : UpperSemicontinuousOn J (Set.Icc 0 1)) {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    {j : Fin (n + 1)} (hm : intervalMaxEReal K J y j ≠ ⊥)
    (hD_conv : Convex ℝ {t ∈ nodeInterval y j | J t ≠ ⊥})
    (hJ_conc : ConcaveOn ℝ {t ∈ nodeInterval y j | J t ≠ ⊥} (fun t ↦ (J t).toReal))
    (hstrict : (∃ r : Fin n, IsStrictConcaveKernel (K r)) ∨
      StrictConcaveOn ℝ {t ∈ nodeInterval y j | J t ≠ ⊥} (fun t ↦ (J t).toReal)) :
    ∃ z₀ ∈ relIntIcc (nodeInterval y j), sumTranslates K J y z₀ = intervalMaxEReal K J y j ∧
      (∀ t ∈ nodeInterval y j, sumTranslates K J y t = intervalMaxEReal K J y j → t = z₀) ∧
      zLimitSet K J y j = {z₀} := by
  have hyc := openSimplex_subset_closedSimplex n hy
  have hKker : ∀ r, IsKernelFunction (K r) := fun r ↦ (hK r).isKernelFunction
  obtain ⟨z₀, hz₀⟩ := zLimitSet_nonempty hK hJ hyc hm
  obtain ⟨δ_w, hδ_w, _, _, _, _, hwin⟩ := zqWindow_spec hK hJ hyc hm
  have hy_win := hwin y hyc (by simp [hδ_w.le])
  have hz₀_rel := hy_win.1 (zLimitSet_subset_zqWindow K J y j hz₀)
  have hz₀_max := sumTranslates_eq_intervalMaxEReal_of_mem_zLimitSet hK hJ hJ_usc hyc hm hz₀
  let D' : Set ℝ := relIntIcc (nodeInterval y j) ∩ {t ∈ nodeInterval y j | J t ≠ ⊥}
  have hD'_conv : Convex ℝ D' := (convex_relIntIcc_nodeInterval hy j).inter hD_conv
  have hterm_conc : ∀ r : Fin n, ConcaveOn ℝ D' (fun t ↦ K r (t - y r)) := fun r ↦ by
    let aff : ℝ →ᵃ[ℝ] ℝ := AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (y r)
    by_cases hrj : r.1 < j.1
    · exact ((hKker r).concaveOn_Ioo_pos.comp_affineMap aff).subset
        (fun t ht ↦ (relIntIcc_sub_mem_concavity_Ioo hy j r).1 hrj t ht.1) hD'_conv
    · exact ((hKker r).concaveOn_Ioo_neg.comp_affineMap aff).subset
        (fun t ht ↦ (relIntIcc_sub_mem_concavity_Ioo hy j r).2 (Nat.le_of_not_lt hrj) t ht.1)
        hD'_conv
  have hg_strict : StrictConcaveOn ℝ D' (fun t ↦ (J t).toReal + ∑ r : Fin n, K r (t - y r)) := by
    have hJ_D' := hJ_conc.subset Set.inter_subset_right hD'_conv
    rcases hstrict with ⟨r₀, hr₀⟩ | hJ_sc
    · have hr₀_sc : StrictConcaveOn ℝ D' (fun t ↦ K r₀ (t - y r₀)) := by
        refine ⟨hD'_conv, fun u hu v hv huv a b ha hb hab ↦ ?_⟩; dsimp only
        have hsub_ne : u - y r₀ ≠ v - y r₀ := fun h ↦ huv (by linarith)
        rw [show a • u + b • v - y r₀ = a • (u - y r₀) + b • (v - y r₀) by
          simp only [smul_eq_mul]; linear_combination y r₀ * hab]
        by_cases hrj : r₀.1 < j.1
        · exact hr₀.strictConcaveOn_Ioo_pos.2
            ((relIntIcc_sub_mem_concavity_Ioo hy j r₀).1 hrj u hu.1)
            ((relIntIcc_sub_mem_concavity_Ioo hy j r₀).1 hrj v hv.1) hsub_ne ha hb hab
        · have hrj' := Nat.le_of_not_lt hrj
          exact hr₀.strictConcaveOn_Ioo_neg.2
            ((relIntIcc_sub_mem_concavity_Ioo hy j r₀).2 hrj' u hu.1)
            ((relIntIcc_sub_mem_concavity_Ioo hy j r₀).2 hrj' v hv.1) hsub_ne ha hb hab
      have herase := concaveOn_finset_sum (Finset.univ.erase r₀) hD'_conv fun r _ ↦ hterm_conc r
      have hpure_sc : StrictConcaveOn ℝ D' (fun t ↦ ∑ r : Fin n, K r (t - y r)) :=
        (hr₀_sc.add_concaveOn herase).congr fun t _ ↦
          Finset.add_sum_erase Finset.univ (fun r ↦ K r (t - y r)) (Finset.mem_univ r₀)
      exact (hpure_sc.add_concaveOn hJ_D').congr fun _ _ ↦ add_comm _ _
    · exact ((hJ_sc.subset Set.inter_subset_right hD'_conv).add_concaveOn
        (concaveOn_finset_sum Finset.univ hD'_conv fun r _ ↦ hterm_conc r)).congr fun _ _ ↦ rfl
  have heval_D' : ∀ t ∈ D',
      sumTranslates K J y t = (((J t).toReal + ∑ r : Fin n, K r (t - y r) : ℝ) : EReal) := by
    rintro t ⟨ht_rel, ht_node, ht_J⟩; set jr : ℝ := (J t).toReal
    have hJt_coe : (jr : EReal) = J t :=
      EReal.coe_toReal (hJ.ne_top_of_mem_Icc (nodeInterval_subset_Icc hyc j ht_node)) ht_J
    have hIoo : ∀ r : Fin n, t - y r ∈ Set.Ioo (-1 : ℝ) 1 ∧ t ≠ y r := fun r ↦ by
      by_cases hrj : r.1 < j.1
      · have hm_r := (relIntIcc_sub_mem_concavity_Ioo hy j r).1 hrj t ht_rel
        exact ⟨⟨by linarith [hm_r.1], hm_r.2⟩, by linarith [hm_r.1]⟩
      · have hm_r := (relIntIcc_sub_mem_concavity_Ioo hy j r).2 (Nat.le_of_not_lt hrj) t ht_rel
        exact ⟨⟨hm_r.1, by linarith [hm_r.2]⟩, by linarith [hm_r.2]⟩
    rw [sumTranslates_apply, pureSumTranslates_eq_coe_of_sub_mem_Ioo
      (fun r ↦ (hIoo r).1) (fun r ↦ (hIoo r).2), ← hJt_coe, ← EReal.coe_add]
  have huniq : ∀ t ∈ nodeInterval y j,
      sumTranslates K J y t = intervalMaxEReal K J y j → t = z₀ := by
    intro t ht_node ht_max; by_contra hne_t
    have ht_rel := mem_relIntIcc_of_sumTranslates_ne_bot hK hy ht_node (ht_max.symm ▸ hm)
    have ht_J : J t ≠ ⊥ := fun hb ↦ hm (by rw [← ht_max, sumTranslates_apply, hb, EReal.bot_add])
    have hz₀_J : J z₀ ≠ ⊥ := fun hb ↦ hm (by rw [← hz₀_max, sumTranslates_apply, hb, EReal.bot_add])
    have ht_D' : t ∈ D' := ⟨ht_rel, ht_node, ht_J⟩
    have hz₀_D' : z₀ ∈ D' := ⟨hz₀_rel, relIntIcc_subset _ hz₀_rel, hz₀_J⟩
    let mid : ℝ := (1 / 2 : ℝ) * t + (1 / 2 : ℝ) * z₀
    have hmid_D' : mid ∈ D' := by
      simpa only [mid, smul_eq_mul] using
        hD'_conv ht_D' hz₀_D' (by norm_num) (by norm_num) (by norm_num)
    have hstrict_mid := hg_strict.2 ht_D' hz₀_D' hne_t
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hstrict_mid
    have hcoe_m := coe_intervalMax hm (intervalMaxEReal_ne_top hKker hJ hyc j)
    have hgt_val : (J t).toReal + ∑ r : Fin n, K r (t - y r) = intervalMax K J y j :=
      EReal.coe_eq_coe_iff.mp (by rw [← heval_D' t ht_D', ht_max, ← hcoe_m])
    have hgz_val : (J z₀).toReal + ∑ r : Fin n, K r (z₀ - y r) = intervalMax K J y j :=
      EReal.coe_eq_coe_iff.mp (by rw [← heval_D' z₀ hz₀_D', hz₀_max, ← hcoe_m])
    have hmid_le : sumTranslates K J y mid ≤ intervalMaxEReal K J y j := by
      rw [intervalMaxEReal_apply]; exact le_sSup ⟨mid, hmid_D'.2.1, rfl⟩
    rw [heval_D' mid hmid_D', ← hcoe_m] at hmid_le
    have hmid_le' := EReal.coe_le_coe_iff.mp hmid_le; dsimp only [mid] at hmid_le'; linarith
  refine ⟨z₀, hz₀_rel, hz₀_max, huniq, Set.Subset.antisymm (fun t ht ↦ ?_)
    (Set.singleton_subset_iff.mpr hz₀)⟩
  exact Set.mem_singleton_iff.mpr (huniq t (hy_win.2.1 (zLimitSet_subset_zqWindow K J y j ht))
    (sumTranslates_eq_intervalMaxEReal_of_mem_zLimitSet hK hJ hJ_usc hyc hm ht))

end Papers.arxiv_2112_11029
