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

public import Papers.arxiv_2112_11029.Homeomorphism

/-!
# Extensions to the Periodic Case under Condition `(PM_0)`

This module formalizes Section 7 of Bálint Farkas, Béla Nagy, and Szilárd Gy. Révész,
*A homeomorphism theorem for sums of translates* (`arXiv:2112.11029v3`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2112_11029.SatisfiesFieldZeroBot`,
  `Papers.arxiv_2112_11029.SatisfiesFieldOneBot`: endpoint singularity conditions `(∞_+)`
  (`eq:J0`) and `(∞_-)` (`eq:J1`).
* `Papers.arxiv_2112_11029.zqSet_zero_separated_of_zeroBot`,
  `Papers.arxiv_2112_11029.zqSet_last_separated_of_oneBot`: Lemma 7.3 (`lem:ZqwithJcond2`).
* `Papers.arxiv_2112_11029.exists_ball_hasMaximalRank_of_zqSet_separated`,
  `Papers.arxiv_2112_11029.exists_ball_hasMaximalRankClarkeJacobian_of_PM0`,
  `Papers.arxiv_2112_11029.hasMaximalRankClarkeJacobian_of_PM0`,
  `Papers.arxiv_2112_11029.isLocalHomeomorph_diffFun_of_PM0`: Lemma 7.4 (`lem:PM0local`).
* `Papers.arxiv_2112_11029.periodicDiffFunHomeomorph`,
  `Papers.arxiv_2112_11029.locallyLipschitz_periodicDiffFunHomeomorph`,
  `Papers.arxiv_2112_11029.locallyLipschitz_periodicDiffFunHomeomorph_symm`: Theorem 7.1
  (`thm:periodic`).
* `Papers.arxiv_2112_11029.fieldOfKernel`,
  `Papers.arxiv_2112_11029.isFieldFunction_fieldOfKernel`,
  `Papers.arxiv_2112_11029.satisfiesFieldZeroBot_fieldOfKernel`,
  `Papers.arxiv_2112_11029.kernelFieldDiffFunHomeomorph`: Remark 7.2 (external field given by a
  singular kernel `K_0`).
* `Papers.arxiv_2112_11029.SatisfiesFieldCuspZero`,
  `Papers.arxiv_2112_11029.SatisfiesFieldCuspOne`,
  `Papers.arxiv_2112_11029.exists_q_zqSet_zero_separated_of_cuspZero`,
  `Papers.arxiv_2112_11029.exists_q_zqSet_last_separated_of_cuspOne`: Fenton cusp conditions
  `(∞'_+)` (`eq:Jinftyprime+`) and `(∞'_-)` (`eq:Jinftyprime-`) and Lemma 7.6
  (`lem:ZqwithJinftyprime`).
* `Papers.arxiv_2112_11029.cuspDiffFunHomeomorph`,
  `Papers.arxiv_2112_11029.locallyLipschitz_cuspDiffFunHomeomorph`,
  `Papers.arxiv_2112_11029.locallyLipschitz_cuspDiffFunHomeomorph_symm`: Theorem 7.5
  (`thm:Jinftyprime`).

## Source correspondence

* `homeo-arxiv-revision-final.tex`, `sec:periodic`
  (`eq:J0`, `eq:J1`, `thm:periodic`, Remark 7.2, `lem:ZqwithJcond2`, `lem:PM0local`, `eq:rowsum2`,
  `eq:Jinftyprime+`, `eq:Jinftyprime-`, `thm:Jinftyprime`, `lem:ZqwithJinftyprime`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_11029

open Set Filter Topology
open scoped NNReal

/-! ### Endpoint singularity conditions `(∞_+)` (`eq:J0`) and `(∞_-)` (`eq:J1`) -/

/-- Condition `(∞_+)` (`eq:J0`): `J(0) = lim_{t ↓ 0} J(t) = -∞`. -/
def SatisfiesFieldZeroBot (J : ℝ → EReal) : Prop :=
  J 0 = ⊥ ∧ Filter.Tendsto J (𝓝[>] (0 : ℝ)) (𝓝 ⊥)

/-- Unapplied unfolding equation for `SatisfiesFieldZeroBot`. -/
theorem satisfiesFieldZeroBot_def :
    SatisfiesFieldZeroBot =
      fun J : ℝ → EReal ↦ J 0 = ⊥ ∧ Filter.Tendsto J (𝓝[>] (0 : ℝ)) (𝓝 ⊥) := by rfl

@[simp, grind =]
theorem satisfiesFieldZeroBot_iff (J : ℝ → EReal) :
    SatisfiesFieldZeroBot J ↔ J 0 = ⊥ ∧ Filter.Tendsto J (𝓝[>] (0 : ℝ)) (𝓝 ⊥) := by rfl

/-- Condition `(∞_-)` (`eq:J1`): `J(1) = lim_{t ↑ 1} J(t) = -∞`. -/
def SatisfiesFieldOneBot (J : ℝ → EReal) : Prop :=
  J 1 = ⊥ ∧ Filter.Tendsto J (𝓝[<] (1 : ℝ)) (𝓝 ⊥)

/-- Unapplied unfolding equation for `SatisfiesFieldOneBot`. -/
theorem satisfiesFieldOneBot_def :
    SatisfiesFieldOneBot =
      fun J : ℝ → EReal ↦ J 1 = ⊥ ∧ Filter.Tendsto J (𝓝[<] (1 : ℝ)) (𝓝 ⊥) := by rfl

@[simp, grind =]
theorem satisfiesFieldOneBot_iff (J : ℝ → EReal) :
    SatisfiesFieldOneBot J ↔ J 1 = ⊥ ∧ Filter.Tendsto J (𝓝[<] (1 : ℝ)) (𝓝 ⊥) := by rfl

private lemma exists_Icc_zero_lt_coe_of_zeroBot {J : ℝ → EReal} (hJ0 : SatisfiesFieldZeroBot J)
    (R : ℝ) : ∃ δ > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) δ, J t < (R : EReal) := by
  obtain ⟨h0, hlim⟩ := (satisfiesFieldZeroBot_iff J).mp hJ0
  have hev := eventually_nhdsWithin_iff.mp (hlim.eventually (Iio_mem_nhds (EReal.bot_lt_coe R)))
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ₀ / 2, half_pos hδ₀, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · rw [h0]; exact EReal.bot_lt_coe R
  · refine hball ?_ hpos
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; linarith [ht.2]

private lemma exists_Icc_one_lt_coe_of_oneBot {J : ℝ → EReal} (hJ1 : SatisfiesFieldOneBot J)
    (R : ℝ) : ∃ δ > (0 : ℝ), ∀ t ∈ Set.Icc (1 - δ) 1, J t < (R : EReal) := by
  obtain ⟨h1, hlim⟩ := (satisfiesFieldOneBot_iff J).mp hJ1
  have hev := eventually_nhdsWithin_iff.mp (hlim.eventually (Iio_mem_nhds (EReal.bot_lt_coe R)))
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ₀ / 2, half_pos hδ₀, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [h1]; exact EReal.bot_lt_coe R
  · refine hball ?_ hlt
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]; linarith [ht.1]

private lemma ereal_coe_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  induction s using Finset.cons_induction <;> simp [*]

private lemma ereal_add_coe_lt_of_lt_sub_coe {u : EReal} {R S : ℝ}
    (h : u < ((R - S : ℝ) : EReal)) : u + (S : EReal) < (R : EReal) := by
  by_cases hub : u = ⊥
  · rw [hub, EReal.bot_add]; exact EReal.bot_lt_coe R
  · have hut : u ≠ ⊤ := ne_of_lt (h.trans (EReal.coe_lt_top _))
    have hcoe := EReal.coe_toReal hut hub
    rw [← hcoe] at h ⊢
    rw [← EReal.coe_add]
    exact EReal.coe_lt_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp h])

/-! ### Lemma 7.3 (`lem:ZqwithJcond2`): Endpoint separation of `Z_0(y, q)` and `Z_n(y, q)` -/

/-- Lemma 7.3 (`lem:ZqwithJcond2`, condition `(∞_+)`): if all `K_i` are singular and `J` satisfies
`SatisfiesFieldZeroBot J`, then for any `y ∈ closedSimplex n` with `m_0(y) ≠ -∞` and any `q > 0`,
`zqSet K J y 0 q` has positive distance `η'` from `0` as well as from the nodes `x_i` for
`‖x - y‖ ≤ η'`. -/
theorem zqSet_zero_separated_of_zeroBot {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJ0 : SatisfiesFieldZeroBot J) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n)
    (hm : intervalMaxEReal K J y 0 ≠ ⊥) {q : ℝ} (hq : 0 < q) :
    ∃ η' > (0 : ℝ), ∀ x ∈ closedSimplex n, ‖x - y‖ ≤ η' →
      zqSet K J y 0 q ⊆ relIntIcc (nodeInterval x 0) ∧
      zqSet K J y 0 q ⊆ nodeInterval x 0 ∧
      (∀ t ∈ zqSet K J y 0 q, η' ≤ t) ∧
      (∀ i : Fin n, ∀ t ∈ zqSet K J y 0 q, η' ≤ |t - x i|) ∧
      (0 < n → zqSet K J y 0 q ⊆ interior (nodeInterval x 0)) := by
  obtain ⟨hzq_y, _, η, hη, hspec⟩ := zqSet_spec hK hJ hy hm hq
  have hy_low := (hspec y hy (by simp [hη.le])).2.2.2.2.2.2
  choose MK hMK using fun i : Fin n ↦ (hK i).isKernelFunction.exists_upperBound_kernelExt
  let SK : ℝ := ∑ i : Fin n, MK i
  obtain ⟨δ₁, hδ₁, hJ_lt⟩ :=
    exists_Icc_zero_lt_coe_of_zeroBot hJ0 (intervalMax K J y 0 - q - SK)
  let η' : ℝ := min (η / 2) δ₁
  have hη'_pos : 0 < η' := lt_min (half_pos hη) hδ₁
  have hη'_lt_η : η' < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hη'_δ₁ : η' ≤ δ₁ := min_le_right _ _
  have hsep0 : ∀ t ∈ zqSet K J y 0 q, η' ≤ t := fun t ht ↦ by
    have ht01 := nodeInterval_subset_Icc hy 0 (hzq_y ht)
    by_contra hlt; push Not at hlt
    have ht_δ₁ : t ∈ Set.Icc (0 : ℝ) δ₁ := ⟨ht01.1, hlt.le.trans hη'_δ₁⟩
    have hpure_le : pureSumTranslates K y t ≤ (SK : EReal) := by
      rw [pureSumTranslates_apply, ereal_coe_sum']
      exact Finset.sum_le_sum fun i _ ↦ hMK i (t - y i)
        ⟨by linarith [((mem_closedSimplex_iff.mp hy).1 i).2, ht01.1],
          by linarith [((mem_closedSimplex_iff.mp hy).1 i).1, ht01.2]⟩
    have hsum_lt : sumTranslates K J y t < ((intervalMax K J y 0 - q : ℝ) : EReal) := by
      rw [sumTranslates_apply]
      exact (add_le_add le_rfl hpure_le).trans_lt
        (ereal_add_coe_lt_of_lt_sub_coe (hJ_lt t ht_δ₁))
    exact hsum_lt.not_ge (hy_low t ht)
  refine ⟨η', hη'_pos, fun x hx hxy ↦ ?_⟩
  obtain ⟨hrel_x, hnode_x, hsep_x, _⟩ := hspec x hx (hxy.trans hη'_lt_η.le)
  refine ⟨hrel_x, hnode_x, hsep0,
    fun i t ht ↦ hη'_lt_η.le.trans (hsep_x i t ht), fun hn t ht ↦ ?_⟩
  let i₀ : Fin n := ⟨0, hn⟩
  have hni_eq : nodeInterval x 0 = Set.Icc 0 (x i₀) := by
    rw [nodeInterval_def]; dsimp only
    rw [show (0 : Fin (n + 1)).castSucc = 0 from rfl, extNode_zero,
      show (0 : Fin (n + 1)).succ = i₀.castSucc.succ from Fin.ext (by simp [i₀]),
      extNode_succ_castSucc]
  rw [hni_eq, interior_Icc, Set.mem_Ioo]
  have ht_le : t ≤ x i₀ := (Set.mem_Icc.mp (hni_eq ▸ hnode_x ht)).2
  have hsep_i₀ := hsep_x i₀ t ht
  rw [abs_of_nonpos (sub_nonpos.mpr ht_le)] at hsep_i₀
  exact ⟨hη'_pos.trans_le (hsep0 t ht), by linarith⟩

/-- Lemma 7.3 (`lem:ZqwithJcond2`, condition `(∞_-)`): if all `K_i` are singular and `J` satisfies
`SatisfiesFieldOneBot J`, then for any `y ∈ closedSimplex n` with `m_n(y) ≠ -∞` and any `q > 0`,
`zqSet K J y (Fin.last n) q` has positive distance `η'` from `1` as well as from `x_i` for
`‖x - y‖ ≤ η'`. -/
theorem zqSet_last_separated_of_oneBot {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJ1 : SatisfiesFieldOneBot J) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n)
    (hm : intervalMaxEReal K J y (Fin.last n) ≠ ⊥) {q : ℝ} (hq : 0 < q) :
    ∃ η' > (0 : ℝ), ∀ x ∈ closedSimplex n, ‖x - y‖ ≤ η' →
      zqSet K J y (Fin.last n) q ⊆ relIntIcc (nodeInterval x (Fin.last n)) ∧
      zqSet K J y (Fin.last n) q ⊆ nodeInterval x (Fin.last n) ∧
      (∀ t ∈ zqSet K J y (Fin.last n) q, t ≤ 1 - η') ∧
      (∀ i : Fin n, ∀ t ∈ zqSet K J y (Fin.last n) q, η' ≤ |t - x i|) ∧
      (0 < n → zqSet K J y (Fin.last n) q ⊆ interior (nodeInterval x (Fin.last n))) := by
  obtain ⟨hzq_y, _, η, hη, hspec⟩ := zqSet_spec hK hJ hy hm hq
  have hy_low := (hspec y hy (by simp [hη.le])).2.2.2.2.2.2
  choose MK hMK using fun i : Fin n ↦ (hK i).isKernelFunction.exists_upperBound_kernelExt
  let SK : ℝ := ∑ i : Fin n, MK i
  obtain ⟨δ₁, hδ₁, hJ_lt⟩ :=
    exists_Icc_one_lt_coe_of_oneBot hJ1 (intervalMax K J y (Fin.last n) - q - SK)
  let η' : ℝ := min (η / 2) δ₁
  have hη'_pos : 0 < η' := lt_min (half_pos hη) hδ₁
  have hη'_lt_η : η' < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hη'_δ₁ : η' ≤ δ₁ := min_le_right _ _
  have hsep1 : ∀ t ∈ zqSet K J y (Fin.last n) q, t ≤ 1 - η' := fun t ht ↦ by
    have ht01 := nodeInterval_subset_Icc hy (Fin.last n) (hzq_y ht)
    by_contra hgt; push Not at hgt
    have ht_δ₁ : t ∈ Set.Icc (1 - δ₁) 1 := ⟨by linarith, ht01.2⟩
    have hpure_le : pureSumTranslates K y t ≤ (SK : EReal) := by
      rw [pureSumTranslates_apply, ereal_coe_sum']
      exact Finset.sum_le_sum fun i _ ↦ hMK i (t - y i)
        ⟨by linarith [((mem_closedSimplex_iff.mp hy).1 i).2, ht01.1],
          by linarith [((mem_closedSimplex_iff.mp hy).1 i).1, ht01.2]⟩
    have hsum_lt :
        sumTranslates K J y t < ((intervalMax K J y (Fin.last n) - q : ℝ) : EReal) := by
      rw [sumTranslates_apply]
      exact (add_le_add le_rfl hpure_le).trans_lt
        (ereal_add_coe_lt_of_lt_sub_coe (hJ_lt t ht_δ₁))
    exact hsum_lt.not_ge (hy_low t ht)
  refine ⟨η', hη'_pos, fun x hx hxy ↦ ?_⟩
  obtain ⟨hrel_x, hnode_x, hsep_x, _⟩ := hspec x hx (hxy.trans hη'_lt_η.le)
  refine ⟨hrel_x, hnode_x, hsep1,
    fun i t ht ↦ hη'_lt_η.le.trans (hsep_x i t ht), fun hn t ht ↦ ?_⟩
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  have hni_eq : nodeInterval x (Fin.last n) = Set.Icc (x i₁) 1 := by
    rw [nodeInterval_def]; dsimp only
    rw [show (Fin.last n).castSucc = i₁.castSucc.succ from Fin.ext (by simp [i₁]; omega),
      extNode_succ_castSucc, Fin.succ_last, extNode_last]
  rw [hni_eq, interior_Icc, Set.mem_Ioo]
  have ht_ge : x i₁ ≤ t := (Set.mem_Icc.mp (hni_eq ▸ hnode_x ht)).1
  have hsep_i₁ := hsep_x i₁ t ht
  rw [abs_of_nonneg (sub_nonneg.mpr ht_ge)] at hsep_i₁
  exact ⟨by linarith, by linarith [hsep1 t ht]⟩

/-! ### Lemma 7.4 (`lem:PM0local`) and Theorem 7.1 (`thm:periodic`) -/

/-- Uniform positive lower bound on `D_+ K(u - s) - D_- K(u)` over any compact subinterval
`[p, q]` when `K` is strictly concave on `(a, b)`, `s > 0`, `a < p - s`, and `q < b`. -/
private lemma exists_pos_lowerBound_rightDeriv_sub_leftDeriv {a b p q s : ℝ} {K : ℝ → ℝ}
    (hK : StrictConcaveOn ℝ (Set.Ioo a b) K) (hs : 0 < s) (hap : a < p - s) (hpq : p ≤ q)
    (hqb : q < b) :
    ∃ c > (0 : ℝ), ∀ u ∈ Set.Icc p q, c ≤ rightDeriv K (u - s) - leftDeriv K u := by
  obtain ⟨F, hcover⟩ := isCompact_Icc.elim_nhds_subcover'
    (fun w _ ↦ Metric.ball (w : ℝ) (s / 4))
    (fun w _ ↦ Metric.ball_mem_nhds (w : ℝ) (by positivity))
  obtain ⟨w₀, hw₀F, _⟩ := Set.mem_iUnion₂.mp (hcover ⟨le_rfl, hpq⟩)
  have hF_ne : F.Nonempty := ⟨w₀, hw₀F⟩
  let g : Set.Icc p q → ℝ :=
    fun w ↦ rightDeriv K (w.1 - 3 * s / 4) - leftDeriv K (w.1 - s / 4)
  have hg_pos : ∀ w : Set.Icc p q, 0 < g w := fun w ↦ by
    have h1 : w.1 - 3 * s / 4 ∈ Set.Ioo a b := ⟨by linarith [w.2.1], by linarith [w.2.2]⟩
    have h2 : w.1 - s / 4 ∈ Set.Ioo a b := ⟨by linarith [w.2.1], by linarith [w.2.2]⟩
    exact sub_pos.mpr (leftDeriv_lt_rightDeriv_of_lt_of_strictConcaveOn hK h1 h2 (by linarith))
  let c : ℝ := F.inf' hF_ne g
  refine ⟨c, (Finset.lt_inf'_iff _).mpr fun w _ ↦ hg_pos w, fun u hu ↦ ?_⟩
  obtain ⟨w, hwF, hu_ball⟩ := Set.mem_iUnion₂.mp (hcover hu)
  have hdist := abs_lt.mp (Real.dist_eq u w.1 ▸ Metric.mem_ball.mp hu_ball)
  have hus_ab : u - s ∈ Set.Ioo a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hw1_ab : w.1 - 3 * s / 4 ∈ Set.Ioo a b := ⟨by linarith [w.2.1], by linarith [w.2.2]⟩
  have hw2_ab : w.1 - s / 4 ∈ Set.Ioo a b := ⟨by linarith [w.2.1], by linarith [w.2.2]⟩
  have hu_ab : u ∈ Set.Ioo a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hr_ge := antitoneOn_rightDeriv_of_concaveOn hK.concaveOn hus_ab hw1_ab (by linarith)
  have hl_le := antitoneOn_leftDeriv_of_concaveOn hK.concaveOn hw2_ab hu_ab (by linarith)
  have hcw : c ≤ g w := Finset.inf'_le g hwF
  dsimp only [g] at hcw
  linarith

private lemma exists_pos_margin_three :
    ∀ {n : ℕ} {y : Fin n → ℝ}, (∀ i : Fin n, y i ∈ Set.Ioo (0 : ℝ) 1) →
      ∃ δ > (0 : ℝ), ∀ i : Fin n, 3 * δ ≤ y i ∧ 3 * δ ≤ 1 - y i
  | 0, _, _ => ⟨1 / 6, by norm_num, fun i ↦ Fin.elim0 i⟩
  | n + 1, y, hy => by
    obtain ⟨δ', hδ', hrec⟩ :=
      exists_pos_margin_three (y := fun i : Fin n ↦ y i.succ) (fun i ↦ hy i.succ)
    have hy0 := hy 0
    let δ : ℝ := min δ' (min (y 0 / 4) ((1 - y 0) / 4))
    have hle0 : δ ≤ δ' := min_le_left _ _
    have hle1 : δ ≤ y 0 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hle2 : δ ≤ (1 - y 0) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨δ, lt_min hδ' (lt_min (by linarith [hy0.1]) (by linarith [hy0.2])),
      Fin.forall_fin_succ.mpr ⟨⟨by linarith [hle1, hy0.1], by linarith [hle2, hy0.2]⟩, fun k ↦ ?_⟩⟩
    exact ⟨by linarith [(hrec k).1, hle0, hδ'], by linarith [(hrec k).2, hle0, hδ']⟩

private lemma relIntIcc_sub_mem_Ioo' {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ openSimplex n)
    (j : Fin (n + 1)) (r : Fin n) :
    (r.1 < j.1 → ∀ t ∈ relIntIcc (nodeInterval x j), t - x r ∈ Set.Ioo (0 : ℝ) 1) ∧
      (j.1 ≤ r.1 → ∀ t ∈ relIntIcc (nodeInterval x j), t - x r ∈ Set.Ioo (-1 : ℝ) 0) := by
  obtain ⟨hx_Ioo, hx_sm⟩ := mem_openSimplex_iff.mp hx
  have hxc := openSimplex_subset_closedSimplex n hx
  refine ⟨fun hrj t ht ↦ ?_, fun hjr t ht ↦ ?_⟩
  · have ht01 := nodeInterval_subset_Icc hxc j (relIntIcc_subset _ ht)
    rw [relIntIcc_nodeInterval_eq hx j, Set.mem_ofPred_eq] at ht
    let i₀ : Fin n := ⟨j.1 - 1, by omega⟩; have h1 := ht.2.1
    rw [show j.castSucc = i₀.castSucc.succ from Fin.ext (by simp [i₀]; omega),
      extNode_succ_castSucc] at h1
    have hlt_i₀ := h1 (hx_Ioo i₀).1
    have hle_r : x r ≤ x i₀ := hx_sm.monotone (Fin.mk_le_mk.mpr (by omega))
    exact ⟨by linarith, by linarith [(hx_Ioo r).1, ht01.2]⟩
  · have ht01 := nodeInterval_subset_Icc hxc j (relIntIcc_subset _ ht)
    rw [relIntIcc_nodeInterval_eq hx j, Set.mem_ofPred_eq] at ht
    let i₁ : Fin n := ⟨j.1, by omega⟩; have h2 := ht.2.2
    rw [show j.succ = i₁.castSucc.succ from Fin.ext (by simp [i₁]), extNode_succ_castSucc] at h2
    have hlt_i₁ := h2 (hx_Ioo i₁).2
    have hle_r : x i₁ ≤ x r := hx_sm.monotone (Fin.mk_le_mk.mpr hjr)
    exact ⟨by linarith [(hx_Ioo r).2, ht01.1], by linarith⟩

/-- Core local maximal-rank lemma under `(PM_0)` and strict concavity whenever either
`zqSet K J y 0 q` is separated from `0` or `zqSet K J y (Fin.last n) q` is separated from `1`. -/
theorem exists_ball_hasMaximalRank_of_zqSet_separated {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ regularitySet K J) {q η' : ℝ} (hq : 0 < q) (hη' : 0 < η')
    (hsep : (∀ t ∈ zqSet K J y 0 q, η' ≤ t) ∨
      (∀ t ∈ zqSet K J y (Fin.last n) q, t ≤ 1 - η')) :
    ∃ δ > (0 : ℝ), ∃ c > (0 : ℝ), Metric.ball y δ ⊆ regularitySet K J ∧
      ∀ x ∈ Metric.ball y δ,
        (∀ M ∈ VariationalAnalysis.clarkeJacobian (diffFun K J) x,
          -LinearMap.toMatrix' M.toLinearMap ∈ diagDomSet c n) ∧
        VariationalAnalysis.HasMaximalRankClarkeJacobian (diffFun K J) x := by
  have hKker : ∀ i, IsKernelFunction (K i) := fun i ↦ (hK i).isKernelFunction
  obtain ⟨hy_os, hy_nb⟩ := mem_regularitySet_iff.mp hy
  have hy_cs := openSimplex_subset_closedSimplex n hy_os
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨r_reg, hr_reg, hball_reg⟩ :=
      Metric.isOpen_iff.mp (isOpen_regularitySet hK J) y hy
    refine ⟨r_reg, hr_reg, 1, zero_lt_one, hball_reg, fun x hx ↦ ?_⟩
    exact hasMaximalRankClarkeJacobian_of_eventually_diagDomSet zero_lt_one
      (Filter.Eventually.of_forall fun _ _ ↦ mem_diagDomSet_iff.mpr fun r ↦ Fin.elim0 r)
  · obtain ⟨δ₀, hδ₀, hball_reg₀, hball_fderiv⟩ :=
      exists_ball_leftDeriv_bounds_fderiv_diffFun hK hJ hy hq
    let t_low : Fin (n + 1) → ℝ := fun j ↦ sInf (zqSet K J y j q)
    let t_high : Fin (n + 1) → ℝ := fun j ↦ sSup (zqSet K J y j q)
    have hy_bds := (hball_fderiv y (Metric.mem_ball_self hδ₀)).1
    obtain ⟨hzq0_y, hzq0_ne, _⟩ := zqSet_spec hK hJ hy_cs (hy_nb 0) hq
    obtain ⟨hzqn_y, hzqn_ne, _⟩ := zqSet_spec hK hJ hy_cs (hy_nb (Fin.last n)) hq
    obtain ⟨δ_m, hδ_m, hmarg⟩ := exists_pos_margin_three (mem_openSimplex_iff.mp hy_os).1
    have h_univ_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    rcases hsep with hsep0 | hsep1
    · have ht0_lt_y0 : t_low 0 < y ⟨0, hn⟩ := by
        have hmem := (hy_bds 0).1
        rw [relIntIcc_nodeInterval_of_val_eq_zero hy_os hn rfl] at hmem
        exact hmem.2
      let δ : ℝ := min (min δ₀ η') (min δ_m ((y ⟨0, hn⟩ - t_low 0) / 2))
      have hδ : 0 < δ := lt_min (lt_min hδ₀ hη') (lt_min hδ_m (by linarith))
      have hδ_δ₀ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
      have hδ_η' : δ ≤ η' := (min_le_left _ _).trans (min_le_right _ _)
      have hδ_m_le : δ ≤ δ_m := (min_le_right _ _).trans (min_le_left _ _)
      have hδ_gap : 2 * δ ≤ y ⟨0, hn⟩ - t_low 0 := by
        linarith [(min_le_right (min δ₀ η') _).trans
          (min_le_right δ_m ((y ⟨0, hn⟩ - t_low 0) / 2))]
      have h6δ : 6 * δ ≤ 1 := by
        have hm0 := hmarg ⟨0, hn⟩; linarith
      have ht0_ge : δ ≤ t_low 0 := le_csInf hzq0_ne fun t ht ↦ hδ_η'.trans (hsep0 t ht)
      have htn_le : t_high (Fin.last n) ≤ 1 :=
        csSup_le hzqn_ne fun t ht ↦ (nodeInterval_subset_Icc hy_cs (Fin.last n) (hzqn_y ht)).2
      choose cf hcf_pos hcf_bound using fun r : Fin n ↦
        exists_pos_lowerBound_rightDeriv_sub_leftDeriv (hSC r).strictConcaveOn_Ioo_pos hδ
          (p := 2 * δ) (q := 1 - δ) (by linarith) (by linarith) (by linarith)
      let c : ℝ := Finset.univ.inf' h_univ_ne cf
      have hc_pos : 0 < c := (Finset.lt_inf'_iff _).mpr fun r _ ↦ hcf_pos r
      have hball_sub : Metric.ball y δ ⊆ Metric.ball y δ₀ := Metric.ball_subset_ball hδ_δ₀
      have hdom_at : ∀ z ∈ Metric.ball y δ, DifferentiableAt ℝ (diffFun K J) z →
          -LinearMap.toMatrix' (fderiv ℝ (diffFun K J) z).toLinearMap ∈ diagDomSet c n := by
        intro z hz hd
        have hz_os := (mem_regularitySet_iff.mp (hball_reg₀ (hball_sub hz))).1
        obtain ⟨ht_z, hdiff_z⟩ := hball_fderiv z (hball_sub hz)
        obtain ⟨μ, hμ, hfderiv⟩ := hdiff_z hd
        have hmat_eq : -LinearMap.toMatrix' (fderiv ℝ (diffFun K J) z).toLinearMap =
            Matrix.of (fun j r : Fin n ↦ μ j.succ r - μ j.castSucc r) := by
          ext j r
          simp only [Matrix.neg_apply, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe,
            Matrix.of_apply, hfderiv j r, neg_neg]
        rw [hmat_eq, mem_diagDomSet_iff]; intro r; simp only [Matrix.of_apply]
        rw [telescoping_diagDom_margin μ r
          (fun j hjr ↦ offDiag_nonpos_of_leftDeriv_bounds hKker hz_os ht_z hμ hjr)]
        have hzy : ‖z - y‖ < δ := dist_eq_norm z y ▸ Metric.mem_ball.mp hz
        have habs_r := abs_le.mp ((norm_le_pi_norm (z - y) r).trans hzy.le)
        simp only [Pi.sub_apply] at habs_r
        have hm_r := hmarg r
        have hy0_le_yr : y ⟨0, hn⟩ ≤ y r :=
          (mem_openSimplex_iff.mp hy_os).2.monotone (Fin.mk_le_mk.mpr (Nat.zero_le r.1))
        let u : ℝ := t_low 0 - z r + 1
        have hu_mem : u ∈ Set.Icc (2 * δ) (1 - δ) := ⟨by linarith, by linarith⟩
        have hu_Ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩
        have hud_Ioo : u - δ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩
        have htn_Ioo : t_high (Fin.last n) - z r ∈ Set.Ioo (0 : ℝ) 1 :=
          (relIntIcc_sub_mem_Ioo' hz_os (Fin.last n) r).1 r.2 _ (ht_z (Fin.last n)).2.1
        have htn_le_ud : t_high (Fin.last n) - z r ≤ u - δ := by
          dsimp only [u]; linarith
        have hld_ge_rd : rightDeriv (K r) (u - δ) ≤
            leftDeriv (K r) (t_high (Fin.last n) - z r) :=
          (rightDeriv_le_leftDeriv_of_concaveOn (hKker r).concaveOn_Ioo_pos hud_Ioo).trans
            (antitoneOn_leftDeriv_of_concaveOn (hKker r).concaveOn_Ioo_pos
              htn_Ioo hud_Ioo htn_le_ud)
        have hpm_r := (satisfiesPM_iff_leftDeriv.mp (hPM0 r)).2 u hu_Ioo
        have hu_m1 : u - 1 = t_low 0 - z r := by dsimp only [u]; ring
        rw [hu_m1] at hpm_r
        have hc_le : c ≤ rightDeriv (K r) (u - δ) - leftDeriv (K r) u :=
          (Finset.inf'_le cf (Finset.mem_univ r)).trans (hcf_bound r u hu_mem)
        linarith [(hμ (Fin.last n) r).1, (hμ 0 r).2]
      refine ⟨δ, hδ, c, hc_pos, hball_sub.trans hball_reg₀, fun x hx ↦ ?_⟩
      refine hasMaximalRankClarkeJacobian_of_eventually_diagDomSet hc_pos ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz hd using hdom_at z hz hd
    · let ilast : Fin n := ⟨n - 1, by omega⟩
      have htn_gt_yn : y ilast < t_high (Fin.last n) := by
        have hmem := (hy_bds (Fin.last n)).2.1
        rw [relIntIcc_nodeInterval_of_val_eq_n hy_os hn (by simp)] at hmem
        exact hmem.1
      let δ : ℝ := min (min δ₀ η') (min δ_m ((t_high (Fin.last n) - y ilast) / 2))
      have hδ : 0 < δ := lt_min (lt_min hδ₀ hη') (lt_min hδ_m (by linarith))
      have hδ_δ₀ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
      have hδ_η' : δ ≤ η' := (min_le_left _ _).trans (min_le_right _ _)
      have hδ_m_le : δ ≤ δ_m := (min_le_right _ _).trans (min_le_left _ _)
      have hδ_gap : 2 * δ ≤ t_high (Fin.last n) - y ilast := by
        linarith [(min_le_right (min δ₀ η') _).trans
          (min_le_right δ_m ((t_high (Fin.last n) - y ilast) / 2))]
      have h6δ : 6 * δ ≤ 1 := by
        have hm0 := hmarg ⟨0, hn⟩; linarith
      have ht0_ge0 : 0 ≤ t_low 0 :=
        le_csInf hzq0_ne fun t ht ↦ (nodeInterval_subset_Icc hy_cs 0 (hzq0_y ht)).1
      have htn_le : t_high (Fin.last n) ≤ 1 - δ :=
        csSup_le hzqn_ne fun t ht ↦ by linarith [hsep1 t ht]
      choose cf hcf_pos hcf_bound using fun r : Fin n ↦
        exists_pos_lowerBound_rightDeriv_sub_leftDeriv (hSC r).strictConcaveOn_Ioo_pos hδ
          (p := 2 * δ) (q := 1 - 2 * δ) (by linarith) (by linarith) (by linarith)
      let c : ℝ := Finset.univ.inf' h_univ_ne cf
      have hc_pos : 0 < c := (Finset.lt_inf'_iff _).mpr fun r _ ↦ hcf_pos r
      have hball_sub : Metric.ball y δ ⊆ Metric.ball y δ₀ := Metric.ball_subset_ball hδ_δ₀
      have hdom_at : ∀ z ∈ Metric.ball y δ, DifferentiableAt ℝ (diffFun K J) z →
          -LinearMap.toMatrix' (fderiv ℝ (diffFun K J) z).toLinearMap ∈ diagDomSet c n := by
        intro z hz hd
        have hz_os := (mem_regularitySet_iff.mp (hball_reg₀ (hball_sub hz))).1
        obtain ⟨ht_z, hdiff_z⟩ := hball_fderiv z (hball_sub hz)
        obtain ⟨μ, hμ, hfderiv⟩ := hdiff_z hd
        have hmat_eq : -LinearMap.toMatrix' (fderiv ℝ (diffFun K J) z).toLinearMap =
            Matrix.of (fun j r : Fin n ↦ μ j.succ r - μ j.castSucc r) := by
          ext j r
          simp only [Matrix.neg_apply, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe,
            Matrix.of_apply, hfderiv j r, neg_neg]
        rw [hmat_eq, mem_diagDomSet_iff]; intro r; simp only [Matrix.of_apply]
        rw [telescoping_diagDom_margin μ r
          (fun j hjr ↦ offDiag_nonpos_of_leftDeriv_bounds hKker hz_os ht_z hμ hjr)]
        have hzy : ‖z - y‖ < δ := dist_eq_norm z y ▸ Metric.mem_ball.mp hz
        have habs_r := abs_le.mp ((norm_le_pi_norm (z - y) r).trans hzy.le)
        simp only [Pi.sub_apply] at habs_r
        have hm_r := hmarg r
        have hyr_le_ylast : y r ≤ y ilast :=
          (mem_openSimplex_iff.mp hy_os).2.monotone
            (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt r.2))
        let u : ℝ := t_high (Fin.last n) - z r + δ
        have hu_mem : u ∈ Set.Icc (2 * δ) (1 - 2 * δ) := ⟨by linarith, by linarith⟩
        have hu_Ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩
        have hud_eq : u - δ = t_high (Fin.last n) - z r := by dsimp only [u]; ring
        have hud_Ioo : u - δ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩
        have ht0_Ioo : t_low 0 - z r ∈ Set.Ioo (-1 : ℝ) 0 :=
          (relIntIcc_sub_mem_Ioo' hz_os 0 r).2 (Nat.zero_le r.1) _ (ht_z 0).1
        have hum1_Ioo : u - 1 ∈ Set.Ioo (-1 : ℝ) 0 :=
          ⟨by linarith [hu_Ioo.1], by linarith [hu_Ioo.2]⟩
        have hum1_le : u - 1 ≤ t_low 0 - z r := by dsimp only [u]; linarith
        have hld_t0_le : leftDeriv (K r) (t_low 0 - z r) ≤ leftDeriv (K r) (u - 1) :=
          antitoneOn_leftDeriv_of_concaveOn (hKker r).concaveOn_Ioo_neg hum1_Ioo ht0_Ioo hum1_le
        have hrd_le_ld : rightDeriv (K r) (u - δ) ≤
            leftDeriv (K r) (t_high (Fin.last n) - z r) := by
          rw [← hud_eq]
          exact rightDeriv_le_leftDeriv_of_concaveOn (hKker r).concaveOn_Ioo_pos hud_Ioo
        have hpm_r := (satisfiesPM_iff_leftDeriv.mp (hPM0 r)).2 u hu_Ioo
        have hc_le : c ≤ rightDeriv (K r) (u - δ) - leftDeriv (K r) u :=
          (Finset.inf'_le cf (Finset.mem_univ r)).trans (hcf_bound r u hu_mem)
        linarith [(hμ (Fin.last n) r).1, (hμ 0 r).2]
      refine ⟨δ, hδ, c, hc_pos, hball_sub.trans hball_reg₀, fun x hx ↦ ?_⟩
      refine hasMaximalRankClarkeJacobian_of_eventually_diagDomSet hc_pos ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz hd using hdom_at z hz hd

/-- Lemma 7.4 (`lem:PM0local`, ball maximal-rank statement): if `K_1, ..., K_n` are singular,
strictly concave, and satisfy `(PM_0)`, and `J` is an `n`-field function satisfying either `(∞_+)`
or `(∞_-)`, then around every `y ∈ regularitySet K J` there is an open ball `Metric.ball y δ` on
which `clarkeJacobian (diffFun K J)` has maximal rank. -/
theorem exists_ball_hasMaximalRankClarkeJacobian_of_PM0 {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJend : SatisfiesFieldZeroBot J ∨ SatisfiesFieldOneBot J)
    {y : Fin n → ℝ} (hy : y ∈ regularitySet K J) :
    ∃ δ > (0 : ℝ), Metric.ball y δ ⊆ regularitySet K J ∧
      ∀ x ∈ Metric.ball y δ, VariationalAnalysis.HasMaximalRankClarkeJacobian (diffFun K J) x := by
  obtain ⟨hy_os, hy_nb⟩ := mem_regularitySet_iff.mp hy
  have hy_cs := openSimplex_subset_closedSimplex n hy_os
  rcases hJend with hJ0 | hJ1
  · obtain ⟨η', hη', hspec⟩ :=
      zqSet_zero_separated_of_zeroBot hK hJ hJ0 hy_cs (hy_nb 0) zero_lt_one
    obtain ⟨δ, hδ, _, _, hsub, hmax⟩ := exists_ball_hasMaximalRank_of_zqSet_separated
      hK hSC hPM0 hJ hy zero_lt_one hη' (Or.inl (hspec y hy_cs (by simp [hη'.le])).2.2.1)
    exact ⟨δ, hδ, hsub, fun x hx ↦ (hmax x hx).2⟩
  · obtain ⟨η', hη', hspec⟩ :=
      zqSet_last_separated_of_oneBot hK hJ hJ1 hy_cs (hy_nb (Fin.last n)) zero_lt_one
    obtain ⟨δ, hδ, _, _, hsub, hmax⟩ := exists_ball_hasMaximalRank_of_zqSet_separated
      hK hSC hPM0 hJ hy zero_lt_one hη' (Or.inr (hspec y hy_cs (by simp [hη'.le])).2.2.1)
    exact ⟨δ, hδ, hsub, fun x hx ↦ (hmax x hx).2⟩

/-- Pointwise maximal-rank Clarke Jacobian at every `y ∈ regularitySet K J` under the hypotheses
of Lemma 7.4 (`lem:PM0local`). -/
theorem hasMaximalRankClarkeJacobian_of_PM0 {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJend : SatisfiesFieldZeroBot J ∨ SatisfiesFieldOneBot J)
    {y : Fin n → ℝ} (hy : y ∈ regularitySet K J) :
    VariationalAnalysis.HasMaximalRankClarkeJacobian (diffFun K J) y := by
  obtain ⟨δ, hδ, _, hmax⟩ :=
    exists_ball_hasMaximalRankClarkeJacobian_of_PM0 hK hSC hPM0 hJ hJend hy
  exact hmax y (Metric.mem_ball_self hδ)

/-- Lemma 7.4 (`lem:PM0local`, local homeomorphism consequence): under strict concavity, `(PM_0)`,
and `SatisfiesFieldZeroBot J ∨ SatisfiesFieldOneBot J`,
`(regularitySet K J).domRestrict (diffFun K J)` is a local homeomorphism. -/
theorem isLocalHomeomorph_diffFun_of_PM0 {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJend : SatisfiesFieldZeroBot J ∨ SatisfiesFieldOneBot J) :
    IsLocalHomeomorph ((regularitySet K J).domRestrict (diffFun K J)) :=
  isLocalHomeomorph_diffFun_of_maximalRank hK hJ
    fun _ hy ↦ hasMaximalRankClarkeJacobian_of_PM0 hK hSC hPM0 hJ hJend hy

/-- Theorem 7.1 (`thm:periodic`): if `K_1, ..., K_n` are singular, strictly concave kernel
functions satisfying `(PM_0)` and `J` is an `n`-field function satisfying either `(∞_+)` or
`(∞_-)`, then `diffFun K J` induces a global homeomorphism `regularitySet K J ≃ₜ (Fin n → ℝ)`. -/
noncomputable def periodicDiffFunHomeomorph {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJend : SatisfiesFieldZeroBot J ∨ SatisfiesFieldOneBot J) :
    regularitySet K J ≃ₜ (Fin n → ℝ) :=
  diffFunHomeomorphOfMaximalRank hK hJ
    fun _ hy ↦ hasMaximalRankClarkeJacobian_of_PM0 hK hSC hPM0 hJ hJend hy

/-- Unapplied unfolding equation for `periodicDiffFunHomeomorph`. -/
theorem periodicDiffFunHomeomorph_def {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJend : SatisfiesFieldZeroBot J ∨ SatisfiesFieldOneBot J) :
    periodicDiffFunHomeomorph hK hSC hPM0 hJ hJend =
      diffFunHomeomorphOfMaximalRank hK hJ
        (fun _ hy ↦ hasMaximalRankClarkeJacobian_of_PM0 hK hSC hPM0 hJ hJend hy) := by rfl

@[simp, grind =]
theorem periodicDiffFunHomeomorph_apply {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJend : SatisfiesFieldZeroBot J ∨ SatisfiesFieldOneBot J) (x : regularitySet K J) :
    periodicDiffFunHomeomorph hK hSC hPM0 hJ hJend x = diffFun K J x.1 := by
  rw [periodicDiffFunHomeomorph_def, diffFunHomeomorphOfMaximalRank_apply]

/-- Theorem 7.1 (`thm:periodic`, forward local Lipschitz continuity). -/
theorem locallyLipschitz_periodicDiffFunHomeomorph {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJend : SatisfiesFieldZeroBot J ∨ SatisfiesFieldOneBot J) :
    LocallyLipschitz (periodicDiffFunHomeomorph hK hSC hPM0 hJ hJend) :=
  locallyLipschitz_diffFunHomeomorphOfMaximalRank hK hJ _

/-- Theorem 7.1 (`thm:periodic`, inverse local Lipschitz continuity). -/
theorem locallyLipschitz_periodicDiffFunHomeomorph_symm {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJend : SatisfiesFieldZeroBot J ∨ SatisfiesFieldOneBot J) :
    LocallyLipschitz (periodicDiffFunHomeomorph hK hSC hPM0 hJ hJend).symm :=
  locallyLipschitz_diffFunHomeomorphOfMaximalRank_symm hK hJ _

/-! ### Remark 7.2: External field induced by an additional singular kernel `K_0` -/

/-- External field on `[0, 1]` induced by restricting `kernelExt K₀` to `[0, 1]` (Remark 7.2). -/
noncomputable def fieldOfKernel (K₀ : ℝ → ℝ) (t : ℝ) : EReal :=
  if t ∈ Set.Icc (0 : ℝ) 1 then kernelExt K₀ t else ⊥

/-- Unapplied unfolding equation for `fieldOfKernel`. -/
theorem fieldOfKernel_def :
    fieldOfKernel = fun K₀ t ↦ if t ∈ Set.Icc (0 : ℝ) 1 then kernelExt K₀ t else ⊥ := by rfl

@[simp, grind =]
theorem fieldOfKernel_apply (K₀ : ℝ → ℝ) (t : ℝ) :
    fieldOfKernel K₀ t = if t ∈ Set.Icc (0 : ℝ) 1 then kernelExt K₀ t else ⊥ := by rfl

/-- Remark 7.2: for any kernel function `K₀`, `fieldOfKernel K₀` is an external `n`-field function
for every `n : ℕ`. -/
theorem isFieldFunction_fieldOfKernel {K₀ : ℝ → ℝ} (hK₀ : IsKernelFunction K₀) (n : ℕ) :
    IsFieldFunction n (fieldOfKernel K₀) := by
  obtain ⟨M, hM⟩ := hK₀.exists_upperBound_kernelExt
  refine isFieldFunction_iff_weighted.mpr ⟨⟨M, fun t ht ↦ ?_⟩, Or.inl ?_⟩
  · rw [fieldOfKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    exact hM t ⟨by linarith [ht.1], ht.2⟩
  · refine (Set.Ioo_infinite zero_lt_one).mono fun t ht ↦ ⟨ht, ?_⟩
    rw [fieldOfKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Set.Ioo_subset_Icc_self ht) h,
      kernelExt_of_mem_Ioo_pos ht]
    exact EReal.coe_ne_bot _

/-- Remark 7.2: if `K₀` is a singular kernel function, then `fieldOfKernel K₀` satisfies `(∞_+)`. -/
theorem satisfiesFieldZeroBot_fieldOfKernel {K₀ : ℝ → ℝ} (hK₀ : IsSingularKernel K₀) :
    SatisfiesFieldZeroBot (fieldOfKernel K₀) := by
  rw [satisfiesFieldZeroBot_iff]
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨?_, ?_⟩
  · rw [fieldOfKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    exact hK₀.kernelExt_zero
  · have hlim := hK₀.kernelExt_zero ▸ hK₀.isKernelFunction.tendsto_kernelExt_zero_right
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [fieldOfKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Set.Ioo_subset_Icc_self ht) h]

/-- Remark 7.2 (periodic boundary): if `K₀` is a singular kernel with `K₀(t - 1) = K₀(t)` on
`(0, 1)`, then `fieldOfKernel K₀` also satisfies `(∞_-)`. -/
theorem satisfiesFieldOneBot_fieldOfKernel_of_periodic {K₀ : ℝ → ℝ} (hK₀ : IsSingularKernel K₀)
    (hper : ∀ t ∈ Set.Ioo (0 : ℝ) 1, K₀ (t - 1) = K₀ t) :
    SatisfiesFieldOneBot (fieldOfKernel K₀) := by
  have hsub_tendsto : Filter.Tendsto (fun t : ℝ ↦ t - 1) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t - 1) 1 :=
      (continuous_id.sub continuous_const).continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hsub_map : Filter.Tendsto (fun t : ℝ ↦ t - 1) (𝓝[<] (1 : ℝ)) (𝓝[<] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_tendsto
      (by filter_upwards [self_mem_nhdsWithin] with t ht using sub_neg.mpr ht)
  have hlim_left :=
    (hK₀.kernelExt_zero ▸ hK₀.isKernelFunction.tendsto_kernelExt_zero_left).comp hsub_map
  have hlim_coe : Filter.Tendsto (fun t : ℝ ↦ (K₀ t : EReal)) (𝓝[<] 1) (𝓝 ⊥) := by
    refine hlim_left.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    change kernelExt K₀ (t - 1) = (K₀ t : EReal)
    rw [kernelExt_of_mem_Ioo_neg ⟨by linarith [ht.1], by linarith [ht.2]⟩, hper t ht]
  rw [satisfiesFieldOneBot_iff]
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, ?_⟩
  · rw [fieldOfKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd h1 h, kernelExt_one]
    exact hlim_coe.limUnder_eq
  · refine hlim_coe.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    rw [fieldOfKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Set.Ioo_subset_Icc_self ht) h,
      kernelExt_of_mem_Ioo_pos ht]

/-- Remark 7.2: specialization of Theorem 7.1 (`thm:periodic`) when the external field is
`fieldOfKernel K₀` for a singular kernel `K₀` (recovering and generalizing Corollary 9.3 of
Farkas–Nagy–Révész 2018). -/
noncomputable def kernelFieldDiffFunHomeomorph {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {K₀ : ℝ → ℝ} (hK₀ : IsSingularKernel K₀) :
    regularitySet K (fieldOfKernel K₀) ≃ₜ (Fin n → ℝ) :=
  periodicDiffFunHomeomorph hK hSC hPM0 (isFieldFunction_fieldOfKernel hK₀.isKernelFunction n)
    (Or.inl (satisfiesFieldZeroBot_fieldOfKernel hK₀))

/-- Unapplied unfolding equation for `kernelFieldDiffFunHomeomorph`. -/
theorem kernelFieldDiffFunHomeomorph_def {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {K₀ : ℝ → ℝ} (hK₀ : IsSingularKernel K₀) :
    kernelFieldDiffFunHomeomorph hK hSC hPM0 hK₀ =
      periodicDiffFunHomeomorph hK hSC hPM0
        (isFieldFunction_fieldOfKernel hK₀.isKernelFunction n)
        (Or.inl (satisfiesFieldZeroBot_fieldOfKernel hK₀)) := by rfl

@[simp, grind =]
theorem kernelFieldDiffFunHomeomorph_apply {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {K₀ : ℝ → ℝ} (hK₀ : IsSingularKernel K₀)
    (x : regularitySet K (fieldOfKernel K₀)) :
    kernelFieldDiffFunHomeomorph hK hSC hPM0 hK₀ x = diffFun K (fieldOfKernel K₀) x.1 := by
  rw [kernelFieldDiffFunHomeomorph_def, periodicDiffFunHomeomorph_apply]

/-- Forward local Lipschitz continuity for Remark 7.2. -/
theorem locallyLipschitz_kernelFieldDiffFunHomeomorph {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {K₀ : ℝ → ℝ} (hK₀ : IsSingularKernel K₀) :
    LocallyLipschitz (kernelFieldDiffFunHomeomorph hK hSC hPM0 hK₀) :=
  locallyLipschitz_periodicDiffFunHomeomorph hK hSC hPM0 _ _

/-- Inverse local Lipschitz continuity for Remark 7.2. -/
theorem locallyLipschitz_kernelFieldDiffFunHomeomorph_symm {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {K₀ : ℝ → ℝ} (hK₀ : IsSingularKernel K₀) :
    LocallyLipschitz (kernelFieldDiffFunHomeomorph hK hSC hPM0 hK₀).symm :=
  locallyLipschitz_periodicDiffFunHomeomorph_symm hK hSC hPM0 _ _

/-! ### Fenton cusp conditions `(∞'_+)`, `(∞'_-)` (`eq:Jinftyprime+`, `eq:Jinftyprime-`),
    Lemma 7.6 (`lem:ZqwithJinftyprime`), and Theorem 7.5 (`thm:Jinftyprime`) -/

/-- Fenton cusp condition `(∞'_+)` (`eq:Jinftyprime+` with the explicit degenerate `[0, δ₀]`
clause of Section 7): either `J` is identically `⊥` on `[0, δ₀]` for some `δ₀ > 0`, or `0` is a
right limit point of `{t ∈ (0, 1) | J t ≠ ⊥}` along which
`inf_{0 ≤ s < t, J s ≠ ⊥} (J(t) - J(s)) / (t - s) → +∞`. -/
def SatisfiesFieldCuspZero (J : ℝ → EReal) : Prop :=
  (∃ δ₀ > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) δ₀, J t = ⊥) ∨
    ((𝓝[{t ∈ Set.Ioo (0 : ℝ) 1 | J t ≠ ⊥}] (0 : ℝ)).NeBot ∧
      Filter.Tendsto
        (fun t : ℝ ↦ ⨅ (s : ℝ) (_ : 0 ≤ s ∧ s < t ∧ J s ≠ ⊥),
          ((((J t).toReal - (J s).toReal) / (t - s) : ℝ) : EReal))
        (𝓝[{t ∈ Set.Ioo (0 : ℝ) 1 | J t ≠ ⊥}] 0) (𝓝 ⊤))

/-- Unapplied unfolding equation for `SatisfiesFieldCuspZero`. -/
theorem satisfiesFieldCuspZero_def :
    SatisfiesFieldCuspZero = fun J : ℝ → EReal ↦
      (∃ δ₀ > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) δ₀, J t = ⊥) ∨
        ((𝓝[{t ∈ Set.Ioo (0 : ℝ) 1 | J t ≠ ⊥}] (0 : ℝ)).NeBot ∧
          Filter.Tendsto
            (fun t : ℝ ↦ ⨅ (s : ℝ) (_ : 0 ≤ s ∧ s < t ∧ J s ≠ ⊥),
              ((((J t).toReal - (J s).toReal) / (t - s) : ℝ) : EReal))
            (𝓝[{t ∈ Set.Ioo (0 : ℝ) 1 | J t ≠ ⊥}] 0) (𝓝 ⊤)) := by rfl

@[simp, grind =]
theorem satisfiesFieldCuspZero_iff (J : ℝ → EReal) :
    SatisfiesFieldCuspZero J ↔
      (∃ δ₀ > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) δ₀, J t = ⊥) ∨
        ((𝓝[{t ∈ Set.Ioo (0 : ℝ) 1 | J t ≠ ⊥}] (0 : ℝ)).NeBot ∧
          Filter.Tendsto
            (fun t : ℝ ↦ ⨅ (s : ℝ) (_ : 0 ≤ s ∧ s < t ∧ J s ≠ ⊥),
              ((((J t).toReal - (J s).toReal) / (t - s) : ℝ) : EReal))
            (𝓝[{t ∈ Set.Ioo (0 : ℝ) 1 | J t ≠ ⊥}] 0) (𝓝 ⊤)) := by rfl

/-- If `J` is identically `⊥` on `[0, δ₀]` for some `δ₀ > 0`, then `SatisfiesFieldCuspZero J`
holds. -/
theorem satisfiesFieldCuspZero_of_eq_bot_Icc {J : ℝ → EReal} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hbot : ∀ t ∈ Set.Icc (0 : ℝ) δ₀, J t = ⊥) : SatisfiesFieldCuspZero J :=
  Or.inl ⟨δ₀, hδ₀, hbot⟩

/-- Explicit quantifier characterization of `SatisfiesFieldCuspZero J`. -/
theorem satisfiesFieldCuspZero_iff_forall (J : ℝ → EReal) :
    SatisfiesFieldCuspZero J ↔
      (∃ δ₀ > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) δ₀, J t = ⊥) ∨
        ((∀ δ > (0 : ℝ), ∃ t ∈ Set.Ioo (0 : ℝ) (min δ 1), J t ≠ ⊥) ∧
          ∀ R : ℝ, ∃ δ > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) δ, J t ≠ ⊥ →
            ∀ s : ℝ, 0 ≤ s → s < t → J s ≠ ⊥ →
              R < ((J t).toReal - (J s).toReal) / (t - s)) := by
  let A : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 | J t ≠ ⊥}
  have hnb_iff : (𝓝[A] (0 : ℝ)).NeBot ↔
      ∀ δ > (0 : ℝ), ∃ t ∈ Set.Ioo (0 : ℝ) (min δ 1), J t ≠ ⊥ := by
    rw [mem_closure_iff_nhdsWithin_neBot.symm, Metric.mem_closure_iff]
    constructor
    · intro h δ hδ
      obtain ⟨t, htA, hdist⟩ := h δ hδ
      rw [Real.dist_eq, abs_sub_comm, sub_zero, abs_of_pos htA.1.1] at hdist
      exact ⟨t, ⟨htA.1.1, lt_min hdist htA.1.2⟩, htA.2⟩
    · intro h ε hε
      obtain ⟨t, ht, hJt⟩ := h ε hε
      exact ⟨t, ⟨⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩, hJt⟩, by
        rw [Real.dist_eq, abs_sub_comm, sub_zero, abs_of_pos ht.1]
        exact ht.2.trans_le (min_le_left _ _)⟩
  rw [satisfiesFieldCuspZero_iff]
  refine or_congr Iff.rfl ⟨fun ⟨hnb, hlim⟩ ↦ ⟨hnb_iff.mp hnb, fun R ↦ ?_⟩,
    fun ⟨hex, hall⟩ ↦ ⟨hnb_iff.mpr hex, EReal.tendsto_nhds_top_iff_real.mpr fun R ↦ ?_⟩⟩
  · have hev := eventually_nhdsWithin_iff.mp (hlim.eventually (Ioi_mem_nhds (EReal.coe_lt_top R)))
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun t ht hJt s hs0 hst hJs ↦ ?_⟩
    have ht_dist : dist t 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans_le (min_le_left _ _)
    have htA : t ∈ A := ⟨⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩, hJt⟩
    have hgt := (hball ht_dist htA).trans_le (iInf₂_le s ⟨hs0, hst, hJs⟩)
    exact EReal.coe_lt_coe_iff.mp hgt
  · obtain ⟨δ, hδ, hR⟩ := hall (R + 1)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun t hdist htA ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos htA.1.1] at hdist
    refine (EReal.coe_lt_coe_iff.mpr (lt_add_one R)).trans_le (le_iInf₂ fun s hs ↦ ?_)
    exact EReal.coe_le_coe_iff.mpr (hR t ⟨htA.1.1, hdist⟩ htA.2 s hs.1 hs.2.1 hs.2.2).le

/-- Fenton cusp condition `(∞'_-)` (`eq:Jinftyprime-` with the explicit degenerate `[1 - δ₀, 1]`
clause of Section 7): either `J` is identically `⊥` on `[1 - δ₀, 1]` for some `δ₀ > 0`, or `1` is
a left limit point of `{t ∈ (0, 1) | J t ≠ ⊥}` along which
`sup_{t < s ≤ 1, J s ≠ ⊥} (J(t) - J(s)) / (t - s) → -∞`. -/
def SatisfiesFieldCuspOne (J : ℝ → EReal) : Prop :=
  (∃ δ₀ > (0 : ℝ), ∀ t ∈ Set.Icc (1 - δ₀) 1, J t = ⊥) ∨
    ((𝓝[{t ∈ Set.Ioo (0 : ℝ) 1 | J t ≠ ⊥}] (1 : ℝ)).NeBot ∧
      Filter.Tendsto
        (fun t : ℝ ↦ ⨆ (s : ℝ) (_ : t < s ∧ s ≤ 1 ∧ J s ≠ ⊥),
          ((((J t).toReal - (J s).toReal) / (t - s) : ℝ) : EReal))
        (𝓝[{t ∈ Set.Ioo (0 : ℝ) 1 | J t ≠ ⊥}] 1) (𝓝 ⊥))

/-- Unapplied unfolding equation for `SatisfiesFieldCuspOne`. -/
theorem satisfiesFieldCuspOne_def :
    SatisfiesFieldCuspOne = fun J : ℝ → EReal ↦
      (∃ δ₀ > (0 : ℝ), ∀ t ∈ Set.Icc (1 - δ₀) 1, J t = ⊥) ∨
        ((𝓝[{t ∈ Set.Ioo (0 : ℝ) 1 | J t ≠ ⊥}] (1 : ℝ)).NeBot ∧
          Filter.Tendsto
            (fun t : ℝ ↦ ⨆ (s : ℝ) (_ : t < s ∧ s ≤ 1 ∧ J s ≠ ⊥),
              ((((J t).toReal - (J s).toReal) / (t - s) : ℝ) : EReal))
            (𝓝[{t ∈ Set.Ioo (0 : ℝ) 1 | J t ≠ ⊥}] 1) (𝓝 ⊥)) := by rfl

@[simp, grind =]
theorem satisfiesFieldCuspOne_iff (J : ℝ → EReal) :
    SatisfiesFieldCuspOne J ↔
      (∃ δ₀ > (0 : ℝ), ∀ t ∈ Set.Icc (1 - δ₀) 1, J t = ⊥) ∨
        ((𝓝[{t ∈ Set.Ioo (0 : ℝ) 1 | J t ≠ ⊥}] (1 : ℝ)).NeBot ∧
          Filter.Tendsto
            (fun t : ℝ ↦ ⨆ (s : ℝ) (_ : t < s ∧ s ≤ 1 ∧ J s ≠ ⊥),
              ((((J t).toReal - (J s).toReal) / (t - s) : ℝ) : EReal))
            (𝓝[{t ∈ Set.Ioo (0 : ℝ) 1 | J t ≠ ⊥}] 1) (𝓝 ⊥)) := by rfl

/-- If `J` is identically `⊥` on `[1 - δ₀, 1]` for some `δ₀ > 0`, then `SatisfiesFieldCuspOne J`
holds. -/
theorem satisfiesFieldCuspOne_of_eq_bot_Icc {J : ℝ → EReal} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hbot : ∀ t ∈ Set.Icc (1 - δ₀) 1, J t = ⊥) : SatisfiesFieldCuspOne J :=
  Or.inl ⟨δ₀, hδ₀, hbot⟩

/-- Explicit quantifier characterization of `SatisfiesFieldCuspOne J`. -/
theorem satisfiesFieldCuspOne_iff_forall (J : ℝ → EReal) :
    SatisfiesFieldCuspOne J ↔
      (∃ δ₀ > (0 : ℝ), ∀ t ∈ Set.Icc (1 - δ₀) 1, J t = ⊥) ∨
        ((∀ δ > (0 : ℝ), ∃ t ∈ Set.Ioo (max 0 (1 - δ)) 1, J t ≠ ⊥) ∧
          ∀ R : ℝ, ∃ δ > (0 : ℝ), ∀ t ∈ Set.Ioo (1 - δ) 1, J t ≠ ⊥ →
            ∀ s : ℝ, t < s → s ≤ 1 → J s ≠ ⊥ →
              ((J t).toReal - (J s).toReal) / (t - s) < R) := by
  let A : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 | J t ≠ ⊥}
  have hnb_iff : (𝓝[A] (1 : ℝ)).NeBot ↔
      ∀ δ > (0 : ℝ), ∃ t ∈ Set.Ioo (max 0 (1 - δ)) 1, J t ≠ ⊥ := by
    rw [mem_closure_iff_nhdsWithin_neBot.symm, Metric.mem_closure_iff]
    constructor
    · intro h δ hδ
      obtain ⟨t, htA, hdist⟩ := h δ hδ
      rw [Real.dist_eq, abs_sub_comm, abs_of_neg (sub_neg.mpr htA.1.2)] at hdist
      exact ⟨t, ⟨max_lt htA.1.1 (by linarith), htA.1.2⟩, htA.2⟩
    · intro h ε hε
      obtain ⟨t, ht, hJt⟩ := h ε hε
      have ht0 : 0 < t := (le_max_left 0 (1 - ε)).trans_lt ht.1
      have ht1 : 1 - ε < t := (le_max_right 0 (1 - ε)).trans_lt ht.1
      exact ⟨t, ⟨⟨ht0, ht.2⟩, hJt⟩, by
        rw [Real.dist_eq, abs_sub_comm, abs_of_neg (sub_neg.mpr ht.2)]
        linarith⟩
  rw [satisfiesFieldCuspOne_iff]
  refine or_congr Iff.rfl ⟨fun ⟨hnb, hlim⟩ ↦ ⟨hnb_iff.mp hnb, fun R ↦ ?_⟩,
    fun ⟨hex, hall⟩ ↦ ⟨hnb_iff.mpr hex, EReal.tendsto_nhds_bot_iff_real.mpr fun R ↦ ?_⟩⟩
  · have hev := eventually_nhdsWithin_iff.mp (hlim.eventually (Iio_mem_nhds (EReal.bot_lt_coe R)))
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun t ht hJt s hts hs1 hJs ↦ ?_⟩
    have ht_dist : dist t 1 < δ₀ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
      linarith [ht.1, min_le_left δ₀ 1]
    have ht0 : 0 < t := by linarith [ht.1, min_le_right δ₀ 1]
    have htA : t ∈ A := ⟨⟨ht0, ht.2⟩, hJt⟩
    have hlt := (le_iSup₂ (f := fun (s : ℝ) (_ : t < s ∧ s ≤ 1 ∧ J s ≠ ⊥) ↦
      ((((J t).toReal - (J s).toReal) / (t - s) : ℝ) : EReal)) s ⟨hts, hs1, hJs⟩).trans_lt
      (hball ht_dist htA)
    exact EReal.coe_lt_coe_iff.mp hlt
  · obtain ⟨δ, hδ, hR⟩ := hall (R - 1)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun t hdist htA ↦ ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr htA.1.2)] at hdist
    refine (iSup₂_le fun s hs ↦ ?_).trans_lt (EReal.coe_lt_coe_iff.mpr (sub_one_lt R))
    exact EReal.coe_le_coe_iff.mpr (hR t ⟨by linarith, htA.1.2⟩ htA.2 s hs.1 hs.2.1 hs.2.2).le

private lemma kernelExt_sub_ge_leftDeriv_neg {K : ℝ → ℝ} (hK : IsKernelFunction K)
    {δ a b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ -δ)
    (ha_bot : kernelExt K a ≠ ⊥) :
    leftDeriv K (-δ) * (b - a) ≤ (kernelExt K b).toReal - (kernelExt K a).toReal := by
  have hb_Ioo : b ∈ Set.Ioo (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
  have hmδ_Ioo : -δ ∈ Set.Ioo (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
  have hb_val : (kernelExt K b).toReal = K b := by
    rw [kernelExt_of_mem_Ioo_neg hb_Ioo, EReal.toReal_coe]
  rw [hb_val]
  rcases eq_or_lt_of_le ha with rfl | ha_gt
  · have hbound : ∀ w ∈ Set.Ioo (-1 : ℝ) b,
        (K w : EReal) ≤ ((K b - leftDeriv K (-δ) * (b - (-1)) : ℝ) : EReal) +
          ((leftDeriv K (-δ) * (w - (-1)) : ℝ) : EReal) := fun w hw ↦ by
      have hw_Ioo : w ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hw.1, hw.2.trans hb_Ioo.2⟩
      have hsl := (antitoneOn_leftDeriv_of_concaveOn hK.concaveOn_Ioo_neg hb_Ioo hmδ_Ioo hb).trans
        (leftDeriv_le_slope_of_concaveOn hK.concaveOn_Ioo_neg hw_Ioo hb_Ioo hw.2)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hw.2)] at hsl
      rw [← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    have hlin : Filter.Tendsto (fun w : ℝ ↦ ((leftDeriv K (-δ) * (w - (-1)) : ℝ) : EReal))
        (𝓝[>] (-1 : ℝ)) (𝓝 ((0 : ℝ) : EReal)) := by
      have hc : Continuous fun w : ℝ ↦ ((leftDeriv K (-δ) * (w - (-1)) : ℝ) : EReal) :=
        continuous_coe_real_ereal.comp (continuous_const.mul (continuous_id.sub continuous_const))
      have h0 : ((leftDeriv K (-δ) * ((-1 : ℝ) - (-1)) : ℝ) : EReal) = ((0 : ℝ) : EReal) := by
        simp
      exact h0 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hrhs_lim : Filter.Tendsto
        (fun w : ℝ ↦ ((K b - leftDeriv K (-δ) * (b - (-1)) : ℝ) : EReal) +
          ((leftDeriv K (-δ) * (w - (-1)) : ℝ) : EReal))
        (𝓝[>] (-1 : ℝ)) (𝓝 ((K b - leftDeriv K (-δ) * (b - (-1)) : ℝ) : EReal)) := by
      have hadd := EReal.continuousAt_add
        (p := (((K b - leftDeriv K (-δ) * (b - (-1)) : ℝ) : EReal), ((0 : ℝ) : EReal)))
        (Or.inl (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_top _))
      have hcomp := hadd.tendsto.comp (tendsto_const_nhds.prodMk_nhds hlin)
      simpa [Function.comp_def] using hcomp
    have hlhs_lim : Filter.Tendsto (fun w : ℝ ↦ (K w : EReal))
        (𝓝[>] (-1 : ℝ)) (𝓝 (kernelExt K (-1))) :=
      hK.tendsto_kernelExt_neg_one.congr'
        (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0)] with w hw
            using kernelExt_of_mem_Ioo_neg hw)
    have hle_lim := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
      (by filter_upwards [Ioo_mem_nhdsGT hab] with w hw using hbound w hw)
    have hcoe_a := EReal.coe_toReal (hK.kernelExt_ne_top (-1)) ha_bot
    rw [← hcoe_a] at hle_lim
    linarith [EReal.coe_le_coe_iff.mp hle_lim]
  · have ha_Ioo : a ∈ Set.Ioo (-1 : ℝ) 0 := ⟨ha_gt, hab.trans hb_Ioo.2⟩
    rw [kernelExt_of_mem_Ioo_neg ha_Ioo, EReal.toReal_coe]
    have hsl := (antitoneOn_leftDeriv_of_concaveOn hK.concaveOn_Ioo_neg hb_Ioo hmδ_Ioo hb).trans
      (leftDeriv_le_slope_of_concaveOn hK.concaveOn_Ioo_neg ha_Ioo hb_Ioo hab)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hab)] at hsl
    linarith

private lemma kernelExt_sub_le_rightDeriv_pos {K : ℝ → ℝ} (hK : IsKernelFunction K)
    {δ a b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (ha : δ ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hb_bot : kernelExt K b ≠ ⊥) :
    (kernelExt K b).toReal - (kernelExt K a).toReal ≤ rightDeriv K δ * (b - a) := by
  have ha_Ioo : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hδ_Ioo : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ0, hδ1⟩
  have ha_val : (kernelExt K a).toReal = K a := by
    rw [kernelExt_of_mem_Ioo_pos ha_Ioo, EReal.toReal_coe]
  rw [ha_val]
  rcases eq_or_lt_of_le hb with rfl | hb_lt
  · have hbound : ∀ w ∈ Set.Ioo a 1,
        (K w : EReal) ≤ ((K a + rightDeriv K δ * (1 - a) : ℝ) : EReal) +
          ((rightDeriv K δ * (w - 1) : ℝ) : EReal) := fun w hw ↦ by
      have hw_Ioo : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha_Ioo.1.trans hw.1, hw.2⟩
      have hsl := (slope_le_rightDeriv_of_concaveOn hK.concaveOn_Ioo_pos ha_Ioo hw_Ioo hw.1).trans
        (antitoneOn_rightDeriv_of_concaveOn hK.concaveOn_Ioo_pos hδ_Ioo ha_Ioo ha)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hw.1)] at hsl
      rw [← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    have hlin : Filter.Tendsto (fun w : ℝ ↦ ((rightDeriv K δ * (w - 1) : ℝ) : EReal))
        (𝓝[<] (1 : ℝ)) (𝓝 ((0 : ℝ) : EReal)) := by
      have hc : Continuous fun w : ℝ ↦ ((rightDeriv K δ * (w - 1) : ℝ) : EReal) :=
        continuous_coe_real_ereal.comp (continuous_const.mul (continuous_id.sub continuous_const))
      have h0 : ((rightDeriv K δ * ((1 : ℝ) - 1) : ℝ) : EReal) = ((0 : ℝ) : EReal) := by simp
      exact h0 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hrhs_lim : Filter.Tendsto
        (fun w : ℝ ↦ ((K a + rightDeriv K δ * (1 - a) : ℝ) : EReal) +
          ((rightDeriv K δ * (w - 1) : ℝ) : EReal))
        (𝓝[<] (1 : ℝ)) (𝓝 ((K a + rightDeriv K δ * (1 - a) : ℝ) : EReal)) := by
      have hadd := EReal.continuousAt_add
        (p := (((K a + rightDeriv K δ * (1 - a) : ℝ) : EReal), ((0 : ℝ) : EReal)))
        (Or.inl (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_top _))
      have hcomp := hadd.tendsto.comp (tendsto_const_nhds.prodMk_nhds hlin)
      simpa [Function.comp_def] using hcomp
    have hlhs_lim : Filter.Tendsto (fun w : ℝ ↦ (K w : EReal))
        (𝓝[<] (1 : ℝ)) (𝓝 (kernelExt K 1)) :=
      hK.tendsto_kernelExt_one.congr'
        (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with w hw
            using kernelExt_of_mem_Ioo_pos hw)
    have hle_lim := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
      (by filter_upwards [Ioo_mem_nhdsLT hab] with w hw using hbound w hw)
    have hcoe_b := EReal.coe_toReal (hK.kernelExt_ne_top 1) hb_bot
    rw [← hcoe_b] at hle_lim
    linarith [EReal.coe_le_coe_iff.mp hle_lim]
  · have hb_Ioo : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha_Ioo.1.trans hab, hb_lt⟩
    rw [kernelExt_of_mem_Ioo_pos hb_Ioo, EReal.toReal_coe]
    have hsl := (slope_le_rightDeriv_of_concaveOn hK.concaveOn_Ioo_pos ha_Ioo hb_Ioo hab).trans
      (antitoneOn_rightDeriv_of_concaveOn hK.concaveOn_Ioo_pos hδ_Ioo ha_Ioo ha)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hab)] at hsl
    linarith

private lemma ereal_sum_ne_bot_iff {ι : Type*} (s : Finset ι) (f : ι → EReal) :
    (∑ i ∈ s, f i) ≠ ⊥ ↔ ∀ i ∈ s, f i ≠ ⊥ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, ne_eq, EReal.add_eq_bot_iff, not_or]
    simp [ne_eq, ih]

private lemma toReal_sum_ereal_of_finite {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hbot : ∀ i ∈ s, f i ≠ ⊥) (htop : ∀ i ∈ s, f i ≠ ⊤) :
    (∑ i ∈ s, f i).toReal = ∑ i ∈ s, (f i).toReal := by
  have hcoe : (∑ i ∈ s, f i) = ((∑ i ∈ s, (f i).toReal : ℝ) : EReal) := by
    rw [ereal_coe_sum']
    exact Finset.sum_congr rfl fun i hi ↦ (EReal.coe_toReal (htop i hi) (hbot i hi)).symm
  rw [hcoe, EReal.toReal_coe]

/-- Lemma 7.6 (`lem:ZqwithJinftyprime`, condition `(∞'_+)`): if all `K_i` are singular and `J`
is an `n`-field function satisfying `SatisfiesFieldCuspZero J`, then for every
`y ∈ closedSimplex n` with `m_0(y) ≠ -∞` there exist `q > 0` and `η' > 0` such that
`zqSet K J y 0 q` has distance at least `η'` from `0` and from `x_i` for `‖x - y‖ ≤ η'`. -/
theorem exists_q_zqSet_zero_separated_of_cuspZero {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJc : SatisfiesFieldCuspZero J) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n)
    (hm : intervalMaxEReal K J y 0 ≠ ⊥) :
    ∃ q > (0 : ℝ), ∃ η' > (0 : ℝ), ∀ x ∈ closedSimplex n, ‖x - y‖ ≤ η' →
      zqSet K J y 0 q ⊆ relIntIcc (nodeInterval x 0) ∧
      zqSet K J y 0 q ⊆ nodeInterval x 0 ∧
      (∀ t ∈ zqSet K J y 0 q, η' ≤ t) ∧
      (∀ i : Fin n, ∀ t ∈ zqSet K J y 0 q, η' ≤ |t - x i|) := by
  have hKker : ∀ i, IsKernelFunction (K i) := fun i ↦ (hK i).isKernelFunction
  rcases (satisfiesFieldCuspZero_iff_forall J).mp hJc with ⟨δ₀, hδ₀, hbot_Icc⟩ | ⟨hex_pt, hcusp⟩
  · obtain ⟨hzq_y, _, η, hη, hspec⟩ := zqSet_spec hK hJ hy hm zero_lt_one
    have hy_low := (hspec y hy (by simp [hη.le])).2.2.2.2.2.2
    let η' : ℝ := min (η / 2) (δ₀ / 2)
    have hη'_pos : 0 < η' := lt_min (half_pos hη) (half_pos hδ₀)
    have hη'_η : η' ≤ η := (min_le_left _ _).trans (half_le_self hη.le)
    have hsep0 : ∀ t ∈ zqSet K J y 0 1, η' ≤ t := fun t ht ↦ by
      have ht01 := nodeInterval_subset_Icc hy 0 (hzq_y ht)
      by_contra hlt; push Not at hlt
      have hJt : J t = ⊥ := hbot_Icc t ⟨ht01.1,
        hlt.le.trans ((min_le_right _ _).trans (half_le_self hδ₀.le))⟩
      have hge := hy_low t ht
      rw [sumTranslates_apply, hJt, EReal.bot_add] at hge
      exact (EReal.bot_lt_coe _).not_ge hge
    refine ⟨1, zero_lt_one, η', hη'_pos, fun x hx hxy ↦ ?_⟩
    obtain ⟨hrel_x, hnode_x, hsep_x, _⟩ := hspec x hx (hxy.trans hη'_η)
    exact ⟨hrel_x, hnode_x, hsep0, fun i t ht ↦ hη'_η.trans (hsep_x i t ht)⟩
  · have hy0_pos : ∀ hn : 0 < n, 0 < y ⟨0, hn⟩ := fun hn ↦ by
      have hy0_nn := ((mem_closedSimplex_iff.mp hy).1 ⟨0, hn⟩).1
      rcases eq_or_lt_of_le hy0_nn with heq | hpos
      · exfalso; apply hm
        rw [intervalMaxEReal_apply, sSup_eq_bot]; rintro _ ⟨t, ht, rfl⟩
        rw [mem_nodeInterval_iff, Fin.castSucc_zero, extNode_zero,
          show (0 : Fin (n + 1)).succ = (⟨0, hn⟩ : Fin n).castSucc.succ from Fin.ext (by simp),
          extNode_succ_castSucc, ← heq] at ht
        have ht0 : t = 0 := le_antisymm ht.2 ht.1
        rw [ht0, sumTranslates_apply, EReal.add_eq_bot_iff]; right
        rw [pureSumTranslates_apply, ← not_ne_iff, ereal_sum_ne_bot_iff]; push Not
        exact ⟨⟨0, hn⟩, Finset.mem_univ _, by
          rw [← heq, sub_zero]; exact (hK ⟨0, hn⟩).kernelExt_zero⟩
      · exact hpos
    let δ : ℝ := if hn : 0 < n then min (y ⟨0, hn⟩ / 4) (1 / 4) else 1 / 4
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; split_ifs with hn
      · exact lt_min (by linarith [hy0_pos hn]) (by norm_num)
      · norm_num
    have hδ_lt1 : δ < 1 := by
      dsimp only [δ]; split_ifs with hn
      · exact (min_le_right _ _).trans_lt (by norm_num)
      · norm_num
    have h4δ_le : ∀ i : Fin n, 4 * δ ≤ y i := fun i ↦ by
      have hn : 0 < n := i.pos
      have hd : δ = min (y ⟨0, hn⟩ / 4) (1 / 4) := by simp [δ, hn]
      have hle_y : y ⟨0, hn⟩ ≤ y i :=
        (mem_closedSimplex_iff.mp hy).2 (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
      linarith [min_le_left (y ⟨0, hn⟩ / 4) (1 / 4)]
    let M : ℝ := ∑ i : Fin n, leftDeriv (K i) (-δ)
    obtain ⟨δ₁, hδ₁, hslope_J⟩ := hcusp (2 - M)
    let δ' : ℝ := min δ δ₁
    have hδ'_pos : 0 < δ' := lt_min hδ_pos hδ₁
    obtain ⟨u, hu_Ioo, hJu⟩ := hex_pt δ' hδ'_pos
    have hu_pos : 0 < u := hu_Ioo.1
    have hu_lt_δ : u < δ := hu_Ioo.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hu_lt_δ₁ : u < δ₁ := hu_Ioo.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hu_node : u ∈ nodeInterval y 0 := by
      rw [mem_nodeInterval_iff, Fin.castSucc_zero, extNode_zero]
      refine ⟨hu_pos.le, ?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, extNode_last]
        exact hu_Ioo.2.le.trans (min_le_right _ _)
      · rw [show (0 : Fin (n + 1)).succ = (⟨0, hn⟩ : Fin n).castSucc.succ from Fin.ext (by simp),
          extNode_succ_castSucc]
        linarith [h4δ_le ⟨0, hn⟩]
    have hu_01 : u ∈ Set.Icc (0 : ℝ) 1 := nodeInterval_subset_Icc hy 0 hu_node
    let q : ℝ := u
    obtain ⟨hzq_y, _, η, hη, hspec⟩ := zqSet_spec hK hJ hy hm hu_pos
    have hy_low := (hspec y hy (by simp [hη.le])).2.2.2.2.2.2
    let η' : ℝ := min (η / 2) (u / 2)
    have hη'_pos : 0 < η' := lt_min (half_pos hη) (half_pos hu_pos)
    have hη'_η : η' ≤ η := (min_le_left _ _).trans (half_le_self hη.le)
    have hsep0 : ∀ s ∈ zqSet K J y 0 q, η' ≤ s := fun s hs ↦ by
      have hs01 := nodeInterval_subset_Icc hy 0 (hzq_y hs)
      by_contra hlt; push Not at hlt
      have hs_u2 : s ≤ u / 2 := hlt.le.trans (min_le_right _ _)
      have hsu : s < u := by linarith
      have hlow_s : ((intervalMax K J y 0 - u : ℝ) : EReal) ≤ sumTranslates K J y s :=
        hy_low s hs
      have hJs : J s ≠ ⊥ := fun hb ↦ by
        rw [sumTranslates_apply, hb, EReal.bot_add] at hlow_s
        exact (EReal.bot_lt_coe _).not_ge hlow_s
      have hps_ne_bot : pureSumTranslates K y s ≠ ⊥ := fun hb ↦ by
        rw [sumTranslates_apply, hb, EReal.add_bot] at hlow_s
        exact (EReal.bot_lt_coe _).not_ge hlow_s
      have hterm_s_bot : ∀ i : Fin n, kernelExt (K i) (s - y i) ≠ ⊥ := fun i ↦ by
        rw [pureSumTranslates_apply] at hps_ne_bot
        exact (ereal_sum_ne_bot_iff Finset.univ _).mp hps_ne_bot i (Finset.mem_univ i)
      have hterm_u_Ioo : ∀ i : Fin n, u - y i ∈ Set.Ioo (-1 : ℝ) 0 := fun i ↦
        ⟨by linarith [((mem_closedSimplex_iff.mp hy).1 i).2], by linarith [h4δ_le i]⟩
      have hterm_u_bot : ∀ i : Fin n, kernelExt (K i) (u - y i) ≠ ⊥ := fun i ↦ by
        rw [kernelExt_of_mem_Ioo_neg (hterm_u_Ioo i)]; exact EReal.coe_ne_bot _
      have hpure_diff : M * (u - s) ≤
          (pureSumTranslates K y u).toReal - (pureSumTranslates K y s).toReal := by
        rw [pureSumTranslates_apply, pureSumTranslates_apply,
          toReal_sum_ereal_of_finite Finset.univ (fun i _ ↦ hterm_u_bot i)
            (fun i _ ↦ (hKker i).kernelExt_ne_top _),
          toReal_sum_ereal_of_finite Finset.univ (fun i _ ↦ hterm_s_bot i)
            (fun i _ ↦ (hKker i).kernelExt_ne_top _),
          ← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 := kernelExt_sub_ge_leftDeriv_neg (hKker i) hδ_pos hδ_lt1
          (a := s - y i) (b := u - y i)
          (by linarith [((mem_closedSimplex_iff.mp hy).1 i).2, hs01.1])
          (by linarith [hsu]) (by linarith [h4δ_le i, hu_lt_δ, hδ_pos]) (hterm_s_bot i)
        simpa [sub_sub_sub_cancel_right] using h1
      have hJ_diff : (2 - M) * (u - s) < (J u).toReal - (J s).toReal :=
        (lt_div_iff₀ (sub_pos.mpr hsu)).mp (hslope_J u ⟨hu_pos, hu_lt_δ₁⟩ hJu s hs01.1 hsu hJs)
      have hJu_coe := EReal.coe_toReal (hJ.ne_top_of_mem_Icc hu_01) hJu
      have hJs_coe := EReal.coe_toReal (hJ.ne_top_of_mem_Icc hs01) hJs
      have hpu_ne_bot : pureSumTranslates K y u ≠ ⊥ := by
        rw [pureSumTranslates_apply]
        exact (ereal_sum_ne_bot_iff _ _).mpr fun i _ ↦ hterm_u_bot i
      have hpu_coe := EReal.coe_toReal (pureSumTranslates_ne_top hKker y u) hpu_ne_bot
      have hps_coe := EReal.coe_toReal (pureSumTranslates_ne_top hKker y s) hps_ne_bot
      have hFu_le : (J u).toReal + (pureSumTranslates K y u).toReal ≤ intervalMax K J y 0 := by
        have hle_m : sumTranslates K J y u ≤ intervalMaxEReal K J y 0 := by
          rw [intervalMaxEReal_apply]; exact le_sSup ⟨u, hu_node, rfl⟩
        rw [sumTranslates_apply, ← hJu_coe, ← hpu_coe, ← EReal.coe_add,
          ← coe_intervalMax hm (intervalMaxEReal_ne_top hKker hJ hy 0)] at hle_m
        exact EReal.coe_le_coe_iff.mp hle_m
      rw [sumTranslates_apply, ← hJs_coe, ← hps_coe, ← EReal.coe_add] at hlow_s
      have hFs_ge : intervalMax K J y 0 - u ≤
          (J s).toReal + (pureSumTranslates K y s).toReal :=
        EReal.coe_le_coe_iff.mp hlow_s
      have h2us : u ≤ 2 * (u - s) := by linarith
      linarith
    refine ⟨q, hu_pos, η', hη'_pos, fun x hx hxy ↦ ?_⟩
    obtain ⟨hrel_x, hnode_x, hsep_x, _⟩ := hspec x hx (hxy.trans hη'_η)
    exact ⟨hrel_x, hnode_x, hsep0, fun i t ht ↦ hη'_η.trans (hsep_x i t ht)⟩

/-- Lemma 7.6 (`lem:ZqwithJinftyprime`, condition `(∞'_-)`): if all `K_i` are singular and `J`
is an `n`-field function satisfying `SatisfiesFieldCuspOne J`, then for every
`y ∈ closedSimplex n` with `m_n(y) ≠ -∞` there exist `q > 0` and `η' > 0` such that
`zqSet K J y (Fin.last n) q` has distance at least `η'` from `1` and from `x_1, ..., x_n` for
`‖x - y‖ ≤ η'`. -/
theorem exists_q_zqSet_last_separated_of_cuspOne {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJc : SatisfiesFieldCuspOne J) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n)
    (hm : intervalMaxEReal K J y (Fin.last n) ≠ ⊥) :
    ∃ q > (0 : ℝ), ∃ η' > (0 : ℝ), ∀ x ∈ closedSimplex n, ‖x - y‖ ≤ η' →
      zqSet K J y (Fin.last n) q ⊆ relIntIcc (nodeInterval x (Fin.last n)) ∧
      zqSet K J y (Fin.last n) q ⊆ nodeInterval x (Fin.last n) ∧
      (∀ t ∈ zqSet K J y (Fin.last n) q, t ≤ 1 - η') ∧
      (∀ i : Fin n, ∀ t ∈ zqSet K J y (Fin.last n) q, η' ≤ |t - x i|) := by
  have hKker : ∀ i, IsKernelFunction (K i) := fun i ↦ (hK i).isKernelFunction
  rcases (satisfiesFieldCuspOne_iff_forall J).mp hJc with ⟨δ₀, hδ₀, hbot_Icc⟩ | ⟨hex_pt, hcusp⟩
  · obtain ⟨hzq_y, _, η, hη, hspec⟩ := zqSet_spec hK hJ hy hm zero_lt_one
    have hy_low := (hspec y hy (by simp [hη.le])).2.2.2.2.2.2
    let η' : ℝ := min (η / 2) (δ₀ / 2)
    have hη'_pos : 0 < η' := lt_min (half_pos hη) (half_pos hδ₀)
    have hη'_η : η' ≤ η := (min_le_left _ _).trans (half_le_self hη.le)
    have hsep1 : ∀ t ∈ zqSet K J y (Fin.last n) 1, t ≤ 1 - η' := fun t ht ↦ by
      have ht01 := nodeInterval_subset_Icc hy (Fin.last n) (hzq_y ht)
      by_contra hgt; push Not at hgt
      have hJt : J t = ⊥ := hbot_Icc t
        ⟨by linarith [min_le_right (η / 2) (δ₀ / 2)], ht01.2⟩
      have hge := hy_low t ht
      rw [sumTranslates_apply, hJt, EReal.bot_add] at hge
      exact (EReal.bot_lt_coe _).not_ge hge
    refine ⟨1, zero_lt_one, η', hη'_pos, fun x hx hxy ↦ ?_⟩
    obtain ⟨hrel_x, hnode_x, hsep_x, _⟩ := hspec x hx (hxy.trans hη'_η)
    exact ⟨hrel_x, hnode_x, hsep1, fun i t ht ↦ hη'_η.trans (hsep_x i t ht)⟩
  · have hyn_lt1 : ∀ hn : 0 < n, y ⟨n - 1, by omega⟩ < 1 := fun hn ↦ by
      let il : Fin n := ⟨n - 1, by omega⟩
      have hyn_le := ((mem_closedSimplex_iff.mp hy).1 il).2
      rcases eq_or_lt_of_le hyn_le with heq | hlt
      · exfalso; apply hm
        rw [intervalMaxEReal_apply, sSup_eq_bot]; rintro _ ⟨t, ht, rfl⟩
        rw [mem_nodeInterval_iff,
          show (Fin.last n).castSucc = il.castSucc.succ from Fin.ext (by simp [il]; omega),
          extNode_succ_castSucc, Fin.succ_last, extNode_last, heq] at ht
        have ht1 : t = 1 := le_antisymm ht.2 ht.1
        rw [ht1, sumTranslates_apply, EReal.add_eq_bot_iff]; right
        rw [pureSumTranslates_apply, ← not_ne_iff, ereal_sum_ne_bot_iff]; push Not
        exact ⟨il, Finset.mem_univ _, by rw [heq, sub_self]; exact (hK il).kernelExt_zero⟩
      · exact hlt
    let δ : ℝ := if hn : 0 < n then min ((1 - y ⟨n - 1, by omega⟩) / 4) (1 / 4) else 1 / 4
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; split_ifs with hn
      · exact lt_min (by linarith [hyn_lt1 hn]) (by norm_num)
      · norm_num
    have hδ_lt1 : δ < 1 := by
      dsimp only [δ]; split_ifs with hn
      · exact (min_le_right _ _).trans_lt (by norm_num)
      · norm_num
    have h4δ_le : ∀ i : Fin n, y i ≤ 1 - 4 * δ := fun i ↦ by
      have hn : 0 < n := i.pos
      have hd : δ = min ((1 - y ⟨n - 1, by omega⟩) / 4) (1 / 4) := by simp [δ, hn]
      have hle_y : y i ≤ y ⟨n - 1, by omega⟩ :=
        (mem_closedSimplex_iff.mp hy).2 (Fin.mk_le_mk.mpr (by omega))
      linarith [min_le_left ((1 - y ⟨n - 1, by omega⟩) / 4) (1 / 4)]
    let M : ℝ := ∑ i : Fin n, rightDeriv (K i) δ
    obtain ⟨δ₁, hδ₁, hslope_J⟩ := hcusp (-(M + 2))
    let δ' : ℝ := min δ δ₁
    have hδ'_pos : 0 < δ' := lt_min hδ_pos hδ₁
    obtain ⟨u, hu_Ioo, hJu⟩ := hex_pt δ' hδ'_pos
    have hu_lt1 : u < 1 := hu_Ioo.2
    have hu_gt0 : 0 < u := (le_max_left 0 (1 - δ')).trans_lt hu_Ioo.1
    have hu_gt_δ' : 1 - δ' < u := (le_max_right 0 (1 - δ')).trans_lt hu_Ioo.1
    have hu_gt_δ : 1 - δ < u := by linarith [min_le_left δ δ₁]
    have hu_gt_δ₁ : 1 - δ₁ < u := by linarith [min_le_right δ δ₁]
    have hu_node : u ∈ nodeInterval y (Fin.last n) := by
      rw [mem_nodeInterval_iff, Fin.succ_last, extNode_last]
      refine ⟨?_, hu_lt1.le⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [show (Fin.last 0).castSucc = 0 from rfl, extNode_zero]; exact hu_gt0.le
      · rw [show (Fin.last n).castSucc = (⟨n - 1, by omega⟩ : Fin n).castSucc.succ from
          Fin.ext (by simp; omega), extNode_succ_castSucc]
        linarith [h4δ_le ⟨n - 1, by omega⟩]
    have hu_01 : u ∈ Set.Icc (0 : ℝ) 1 := nodeInterval_subset_Icc hy (Fin.last n) hu_node
    let q : ℝ := 1 - u
    have hq_pos : 0 < q := sub_pos.mpr hu_lt1
    obtain ⟨hzq_y, _, η, hη, hspec⟩ := zqSet_spec hK hJ hy hm hq_pos
    have hy_low := (hspec y hy (by simp [hη.le])).2.2.2.2.2.2
    let η' : ℝ := min (η / 2) (q / 2)
    have hη'_pos : 0 < η' := lt_min (half_pos hη) (half_pos hq_pos)
    have hη'_η : η' ≤ η := (min_le_left _ _).trans (half_le_self hη.le)
    have hsep1 : ∀ s ∈ zqSet K J y (Fin.last n) q, s ≤ 1 - η' := fun s hs ↦ by
      have hs01 := nodeInterval_subset_Icc hy (Fin.last n) (hzq_y hs)
      by_contra hgt; push Not at hgt
      have hs_q2 : 1 - q / 2 ≤ s := by linarith [min_le_right (η / 2) (q / 2)]
      have hus : u < s := by dsimp only [q] at hs_q2; linarith
      have hlow_s :
          ((intervalMax K J y (Fin.last n) - q : ℝ) : EReal) ≤ sumTranslates K J y s :=
        hy_low s hs
      have hJs : J s ≠ ⊥ := fun hb ↦ by
        rw [sumTranslates_apply, hb, EReal.bot_add] at hlow_s
        exact (EReal.bot_lt_coe _).not_ge hlow_s
      have hps_ne_bot : pureSumTranslates K y s ≠ ⊥ := fun hb ↦ by
        rw [sumTranslates_apply, hb, EReal.add_bot] at hlow_s
        exact (EReal.bot_lt_coe _).not_ge hlow_s
      have hterm_s_bot : ∀ i : Fin n, kernelExt (K i) (s - y i) ≠ ⊥ := fun i ↦ by
        rw [pureSumTranslates_apply] at hps_ne_bot
        exact (ereal_sum_ne_bot_iff Finset.univ _).mp hps_ne_bot i (Finset.mem_univ i)
      have hterm_u_Ioo : ∀ i : Fin n, u - y i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦
        ⟨by linarith [h4δ_le i], by linarith [((mem_closedSimplex_iff.mp hy).1 i).1]⟩
      have hterm_u_bot : ∀ i : Fin n, kernelExt (K i) (u - y i) ≠ ⊥ := fun i ↦ by
        rw [kernelExt_of_mem_Ioo_pos (hterm_u_Ioo i)]; exact EReal.coe_ne_bot _
      have hpure_diff :
          (pureSumTranslates K y s).toReal - (pureSumTranslates K y u).toReal ≤ M * (s - u) := by
        rw [pureSumTranslates_apply, pureSumTranslates_apply,
          toReal_sum_ereal_of_finite Finset.univ (fun i _ ↦ hterm_s_bot i)
            (fun i _ ↦ (hKker i).kernelExt_ne_top _),
          toReal_sum_ereal_of_finite Finset.univ (fun i _ ↦ hterm_u_bot i)
            (fun i _ ↦ (hKker i).kernelExt_ne_top _),
          ← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 := kernelExt_sub_le_rightDeriv_pos (hKker i) hδ_pos hδ_lt1
          (a := u - y i) (b := s - y i)
          (by linarith [h4δ_le i, hu_gt_δ, hδ_pos]) (by linarith [hus])
          (by linarith [((mem_closedSimplex_iff.mp hy).1 i).1, hs01.2]) (hterm_s_bot i)
        simpa [sub_sub_sub_cancel_right] using h1
      have hJ_quot := hslope_J u ⟨hu_gt_δ₁, hu_lt1⟩ hJu s hus hs01.2 hJs
      have hJ_diff : (J s).toReal - (J u).toReal < -(M + 2) * (s - u) := by
        have hneg_eq : ((J u).toReal - (J s).toReal) / (u - s) =
            ((J s).toReal - (J u).toReal) / (s - u) := by
          rw [show (J u).toReal - (J s).toReal = -((J s).toReal - (J u).toReal) by ring,
            show u - s = -(s - u) by ring, neg_div_neg_eq]
        rw [hneg_eq, div_lt_iff₀ (sub_pos.mpr hus)] at hJ_quot
        exact hJ_quot
      have hJu_coe := EReal.coe_toReal (hJ.ne_top_of_mem_Icc hu_01) hJu
      have hJs_coe := EReal.coe_toReal (hJ.ne_top_of_mem_Icc hs01) hJs
      have hpu_ne_bot : pureSumTranslates K y u ≠ ⊥ := by
        rw [pureSumTranslates_apply]
        exact (ereal_sum_ne_bot_iff _ _).mpr fun i _ ↦ hterm_u_bot i
      have hpu_coe := EReal.coe_toReal (pureSumTranslates_ne_top hKker y u) hpu_ne_bot
      have hps_coe := EReal.coe_toReal (pureSumTranslates_ne_top hKker y s) hps_ne_bot
      have hFu_le :
          (J u).toReal + (pureSumTranslates K y u).toReal ≤ intervalMax K J y (Fin.last n) := by
        have hle_m : sumTranslates K J y u ≤ intervalMaxEReal K J y (Fin.last n) := by
          rw [intervalMaxEReal_apply]; exact le_sSup ⟨u, hu_node, rfl⟩
        rw [sumTranslates_apply, ← hJu_coe, ← hpu_coe, ← EReal.coe_add,
          ← coe_intervalMax hm (intervalMaxEReal_ne_top hKker hJ hy (Fin.last n))] at hle_m
        exact EReal.coe_le_coe_iff.mp hle_m
      rw [sumTranslates_apply, ← hJs_coe, ← hps_coe, ← EReal.coe_add] at hlow_s
      have hFs_ge : intervalMax K J y (Fin.last n) - q ≤
          (J s).toReal + (pureSumTranslates K y s).toReal :=
        EReal.coe_le_coe_iff.mp hlow_s
      have h2su : q ≤ 2 * (s - u) := by dsimp only [q] at hs_q2 ⊢; linarith
      linarith
    refine ⟨q, hq_pos, η', hη'_pos, fun x hx hxy ↦ ?_⟩
    obtain ⟨hrel_x, hnode_x, hsep_x, _⟩ := hspec x hx (hxy.trans hη'_η)
    exact ⟨hrel_x, hnode_x, hsep1, fun i t ht ↦ hη'_η.trans (hsep_x i t ht)⟩

/-- Local maximal-rank Clarke Jacobian property around every `y ∈ regularitySet K J` under the
Fenton cusp condition `SatisfiesFieldCuspZero J ∨ SatisfiesFieldCuspOne J`. -/
theorem exists_ball_hasMaximalRankClarkeJacobian_of_cusp {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJcusp : SatisfiesFieldCuspZero J ∨ SatisfiesFieldCuspOne J)
    {y : Fin n → ℝ} (hy : y ∈ regularitySet K J) :
    ∃ δ > (0 : ℝ), Metric.ball y δ ⊆ regularitySet K J ∧
      ∀ x ∈ Metric.ball y δ, VariationalAnalysis.HasMaximalRankClarkeJacobian (diffFun K J) x := by
  obtain ⟨hy_os, hy_nb⟩ := mem_regularitySet_iff.mp hy
  have hy_cs := openSimplex_subset_closedSimplex n hy_os
  rcases hJcusp with hJc0 | hJc1
  · obtain ⟨q, hq, η', hη', hspec⟩ :=
      exists_q_zqSet_zero_separated_of_cuspZero hK hJ hJc0 hy_cs (hy_nb 0)
    obtain ⟨δ, hδ, _, _, hsub, hmax⟩ := exists_ball_hasMaximalRank_of_zqSet_separated
      hK hSC hPM0 hJ hy hq hη' (Or.inl (hspec y hy_cs (by simp [hη'.le])).2.2.1)
    exact ⟨δ, hδ, hsub, fun x hx ↦ (hmax x hx).2⟩
  · obtain ⟨q, hq, η', hη', hspec⟩ :=
      exists_q_zqSet_last_separated_of_cuspOne hK hJ hJc1 hy_cs (hy_nb (Fin.last n))
    obtain ⟨δ, hδ, _, _, hsub, hmax⟩ := exists_ball_hasMaximalRank_of_zqSet_separated
      hK hSC hPM0 hJ hy hq hη' (Or.inr (hspec y hy_cs (by simp [hη'.le])).2.2.1)
    exact ⟨δ, hδ, hsub, fun x hx ↦ (hmax x hx).2⟩

/-- Pointwise maximal-rank Clarke Jacobian on `regularitySet K J` under the Fenton cusp
hypotheses of Theorem 7.5 (`thm:Jinftyprime`). -/
theorem hasMaximalRankClarkeJacobian_of_cusp {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJcusp : SatisfiesFieldCuspZero J ∨ SatisfiesFieldCuspOne J)
    {y : Fin n → ℝ} (hy : y ∈ regularitySet K J) :
    VariationalAnalysis.HasMaximalRankClarkeJacobian (diffFun K J) y := by
  obtain ⟨δ, hδ, _, hmax⟩ :=
    exists_ball_hasMaximalRankClarkeJacobian_of_cusp hK hSC hPM0 hJ hJcusp hy
  exact hmax y (Metric.mem_ball_self hδ)

/-- Local homeomorphism property of `(regularitySet K J).domRestrict (diffFun K J)` under the
Fenton cusp hypotheses of Theorem 7.5 (`thm:Jinftyprime`). -/
theorem isLocalHomeomorph_diffFun_of_cusp {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJcusp : SatisfiesFieldCuspZero J ∨ SatisfiesFieldCuspOne J) :
    IsLocalHomeomorph ((regularitySet K J).domRestrict (diffFun K J)) :=
  isLocalHomeomorph_diffFun_of_maximalRank hK hJ
    fun _ hy ↦ hasMaximalRankClarkeJacobian_of_cusp hK hSC hPM0 hJ hJcusp hy

/-- Theorem 7.5 (`thm:Jinftyprime`): if `K_1, ..., K_n` are singular, strictly concave kernel
functions satisfying `(PM_0)` and `J` is an `n`-field function satisfying either `(∞'_+)` or
`(∞'_-)`, then `diffFun K J` induces a global homeomorphism `regularitySet K J ≃ₜ (Fin n → ℝ)`. -/
noncomputable def cuspDiffFunHomeomorph {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJcusp : SatisfiesFieldCuspZero J ∨ SatisfiesFieldCuspOne J) :
    regularitySet K J ≃ₜ (Fin n → ℝ) :=
  diffFunHomeomorphOfMaximalRank hK hJ
    fun _ hy ↦ hasMaximalRankClarkeJacobian_of_cusp hK hSC hPM0 hJ hJcusp hy

/-- Unapplied unfolding equation for `cuspDiffFunHomeomorph`. -/
theorem cuspDiffFunHomeomorph_def {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJcusp : SatisfiesFieldCuspZero J ∨ SatisfiesFieldCuspOne J) :
    cuspDiffFunHomeomorph hK hSC hPM0 hJ hJcusp =
      diffFunHomeomorphOfMaximalRank hK hJ
        (fun _ hy ↦ hasMaximalRankClarkeJacobian_of_cusp hK hSC hPM0 hJ hJcusp hy) := by rfl

@[simp, grind =]
theorem cuspDiffFunHomeomorph_apply {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJcusp : SatisfiesFieldCuspZero J ∨ SatisfiesFieldCuspOne J) (x : regularitySet K J) :
    cuspDiffFunHomeomorph hK hSC hPM0 hJ hJcusp x = diffFun K J x.1 := by
  rw [cuspDiffFunHomeomorph_def, diffFunHomeomorphOfMaximalRank_apply]

/-- Theorem 7.5 (`thm:Jinftyprime`, forward local Lipschitz continuity). -/
theorem locallyLipschitz_cuspDiffFunHomeomorph {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJcusp : SatisfiesFieldCuspZero J ∨ SatisfiesFieldCuspOne J) :
    LocallyLipschitz (cuspDiffFunHomeomorph hK hSC hPM0 hJ hJcusp) :=
  locallyLipschitz_diffFunHomeomorphOfMaximalRank hK hJ _

/-- Theorem 7.5 (`thm:Jinftyprime`, inverse local Lipschitz continuity). -/
theorem locallyLipschitz_cuspDiffFunHomeomorph_symm {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) (hSC : ∀ i, IsStrictConcaveKernel (K i))
    (hPM0 : ∀ i, SatisfiesPM 0 (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJcusp : SatisfiesFieldCuspZero J ∨ SatisfiesFieldCuspOne J) :
    LocallyLipschitz (cuspDiffFunHomeomorph hK hSC hPM0 hJ hJcusp).symm :=
  locallyLipschitz_diffFunHomeomorphOfMaximalRank_symm hK hJ _

end Papers.arxiv_2112_11029
