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

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Maps.Proper.Basic
public import Papers.arxiv_2112_11029.Defs
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Basic Continuity Properties, Connectedness of `Y`, and Properness of `Φ`

This module formalizes Sections 3 and 4 of Bálint Farkas, Béla Nagy, and Szilárd Gy. Révész,
*A homeomorphism theorem for sums of translates* (`arXiv:2112.11029v3`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2112_11029.exists_delta_sumTranslates_le_near_node`,
  `Papers.arxiv_2112_11029.tendsto_sumTranslates_bot_at_node`: Lemma 3.1 (`lem:preZ0`),
  uniform `-∞` divergence of `F(x, t)` as `(x, t) → (y, y_i)`.
* `Papers.arxiv_2112_11029.exists_window_intervalMax`, `Papers.arxiv_2112_11029.zqWindow`,
  `Papers.arxiv_2112_11029.zqWindow_spec`: Lemma 3.2 (`lem:preZ`), uniform node-avoiding
  closed interval `W_j(y) ⊆ I_j(x)` capturing `m_j(x)`.
* `Papers.arxiv_2112_11029.continuousOn_intervalMaxEReal`,
  `Papers.arxiv_2112_11029.continuousOn_diffFunEReal`,
  `Papers.arxiv_2112_11029.continuousOn_diffFun`: Lemma 3.3 (`lem:mjcont2`), extended
  continuity of `m_j` on `S̄_n` and continuity of `Φ` on `Y`.
* `Papers.arxiv_2112_11029.zqSet`, `Papers.arxiv_2112_11029.zqSet_spec`: Lemma 3.4
  (`lem:Zq`, the `Z-q` lemma).
* `Papers.arxiv_2112_11029.zLimitSet`,
  `Papers.arxiv_2112_11029.isClosed_zqSet_of_upperSemicontinuousOn`,
  `Papers.arxiv_2112_11029.zLimitSet_nonempty`,
  `Papers.arxiv_2112_11029.sumTranslates_eq_intervalMaxEReal_of_mem_zLimitSet`: Remark 3.5
  (`rem:usc`).
* `Papers.arxiv_2112_11029.IsExtendedSingularKernel`,
  `Papers.arxiv_2112_11029.continuousOn_extIntervalMaxEReal`: Remark 3.6 concavity-free
  generalization of Section 3.
* `Papers.arxiv_2112_11029.isOpen_regularitySetOfSet`,
  `Papers.arxiv_2112_11029.joinedIn_regularitySetOfSet`,
  `Papers.arxiv_2112_11029.isOpen_regularitySet`,
  `Papers.arxiv_2112_11029.isPathConnected_regularitySet`: Proposition 4.1 (`prop:Yconn`).
* `Papers.arxiv_2112_11029.tendsto_norm_diffFun_frontier`,
  `Papers.arxiv_2112_11029.isProperMap_diffFun`: Proposition 4.2 (`prop:proper`).

## Source correspondence

* `homeo-arxiv-revision-final.tex`, `sec:Basics` (`lem:preZ0`,
  `lem:preZ`, `lem:mjcont2`, `lem:Zq`, `rem:usc`) and `sec:connectedness` (`prop:Yconn`,
  `prop:proper`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_11029

open Set Filter Topology

/-! ### Sup-norm, finite minimum, and `EReal` helpers -/

private lemma abs_apply_sub_le_norm {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) :
    |x i - y i| ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) i

private lemma mem_Icc_of_closedSimplex {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ closedSimplex n)
    (i : Fin n) : x i ∈ Set.Icc (0 : ℝ) 1 := (mem_closedSimplex_iff.mp hx).1 i
private lemma monotone_of_closedSimplex {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ closedSimplex n) :
    Monotone x := (mem_closedSimplex_iff.mp hx).2

private lemma exists_pos_forall_le {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ δ > (0 : ℝ), ∀ i, δ ≤ f i := by
  classical cases nonempty_fintype ι
  let S : Finset ℝ := insert 1 (Finset.univ.image f)
  refine ⟨S.min' (Finset.insert_nonempty _ _), ?_, fun i ↦ Finset.min'_le S _
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))⟩
  change 0 < _; rw [Finset.lt_min'_iff]; intro r hr
  rcases Finset.mem_insert.mp hr with rfl | hr_img; · norm_num
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr_img; exact hf i

private lemma ereal_coe_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  induction s using Finset.cons_induction <;> simp [*]

private lemma ereal_sum_eq_bot_iff' {ι : Type*} (s : Finset ι) (f : ι → EReal) :
    (∑ i ∈ s, f i) = ⊥ ↔ ∃ i ∈ s, f i = ⊥ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, EReal.add_eq_bot_iff, ih]; simp

private lemma ereal_sum_ne_top' {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊤) : (∑ i ∈ s, f i) ≠ ⊤ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons]; exact EReal.add_ne_top (hf a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma ereal_sub_coe_le_of_le_add_coe {z : EReal} {a b : ℝ} (htop : z ≠ ⊤)
    (h : (a : EReal) ≤ z + (b : EReal)) : ((a - b : ℝ) : EReal) ≤ z := by
  by_cases hbot : z = ⊥
  · rw [hbot, EReal.bot_add] at h; exact absurd h (not_le_of_gt (EReal.bot_lt_coe a))
  · rw [← EReal.coe_toReal htop hbot] at h ⊢; rw [← EReal.coe_add] at h
    exact EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_le_coe_iff.mp h])

/-! ### Section 3: Concavity-free extended kernels (Remark 3.6) and Lemma 3.1 (`lem:preZ0`) -/

/-- Concavity-free extended singular kernel on `[-1, 1]` (Remark 3.6): extended-continuous on
`[-1, 1]` with `Ke 0 = ⊥`, finite real values on `(-1, 0) ∪ (0, 1)`, and `Ke (±1) ≠ ⊤`. -/
def IsExtendedSingularKernel (Ke : ℝ → EReal) : Prop :=
  ContinuousOn Ke (Set.Icc (-1) 1) ∧ Ke 0 = ⊥ ∧
    (∀ t ∈ Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1, Ke t ≠ ⊥ ∧ Ke t ≠ ⊤) ∧ Ke (-1) ≠ ⊤ ∧ Ke 1 ≠ ⊤

/-- Unapplied unfolding equation for `IsExtendedSingularKernel`. -/
theorem isExtendedSingularKernel_def : IsExtendedSingularKernel = fun (Ke : ℝ → EReal) ↦
    ContinuousOn Ke (Set.Icc (-1) 1) ∧ Ke 0 = ⊥ ∧
      (∀ t ∈ Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1, Ke t ≠ ⊥ ∧ Ke t ≠ ⊤) ∧
      Ke (-1) ≠ ⊤ ∧ Ke 1 ≠ ⊤ := by rfl

@[simp, grind =]
theorem isExtendedSingularKernel_iff {Ke : ℝ → EReal} : IsExtendedSingularKernel Ke ↔
    ContinuousOn Ke (Set.Icc (-1) 1) ∧ Ke 0 = ⊥ ∧
      (∀ t ∈ Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1, Ke t ≠ ⊥ ∧ Ke t ≠ ⊤) ∧
      Ke (-1) ≠ ⊤ ∧ Ke 1 ≠ ⊤ := by rfl

/-- Every singular kernel `K` induces an `IsExtendedSingularKernel` via `kernelExt K`. -/
theorem IsSingularKernel.isExtendedSingularKernel {K : ℝ → ℝ} (hK : IsSingularKernel K) :
    IsExtendedSingularKernel (kernelExt K) := by
  rw [isExtendedSingularKernel_iff]
  refine ⟨hK.isKernelFunction.continuousOn_kernelExt, hK.kernelExt_zero, ?_,
    hK.isKernelFunction.kernelExt_ne_top (-1), hK.isKernelFunction.kernelExt_ne_top 1⟩
  rintro t (ht | ht)
  · rw [kernelExt_of_mem_Ioo_neg ht]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · rw [kernelExt_of_mem_Ioo_pos ht]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

/-- Extended pure sum of translates `∑ i, Ke_i(t - y_i)` for extended kernels `Ke_i`. -/
noncomputable def extPureSumTranslates {n : ℕ} (Ke : Fin n → ℝ → EReal) (y : Fin n → ℝ)
    (t : ℝ) : EReal := ∑ i : Fin n, Ke i (t - y i)

/-- Unapplied unfolding equation for `extPureSumTranslates`. -/
theorem extPureSumTranslates_def {n : ℕ} :
    extPureSumTranslates (n := n) = fun Ke y t ↦ ∑ i : Fin n, Ke i (t - y i) := by rfl

@[simp, grind =]
theorem extPureSumTranslates_apply {n : ℕ} (Ke : Fin n → ℝ → EReal) (y : Fin n → ℝ) (t : ℝ) :
    extPureSumTranslates Ke y t = ∑ i : Fin n, Ke i (t - y i) := by rfl

/-- Extended weighted sum of translates `J(t) + ∑ i, Ke_i(t - y_i)`. -/
noncomputable def extSumTranslates {n : ℕ} (Ke : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (y : Fin n → ℝ) (t : ℝ) : EReal := J t + extPureSumTranslates Ke y t

/-- Unapplied unfolding equation for `extSumTranslates`. -/
theorem extSumTranslates_def {n : ℕ} :
    extSumTranslates (n := n) = fun Ke J y t ↦ J t + extPureSumTranslates Ke y t := by rfl

@[simp, grind =]
theorem extSumTranslates_apply {n : ℕ} (Ke : Fin n → ℝ → EReal) (J : ℝ → EReal) (y : Fin n → ℝ)
    (t : ℝ) : extSumTranslates Ke J y t = J t + extPureSumTranslates Ke y t := by rfl

/-- Extended interval maximum `sup_{t ∈ I_j(y)} extSumTranslates Ke J y t`. -/
noncomputable def extIntervalMaxEReal {n : ℕ} (Ke : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (y : Fin n → ℝ) (j : Fin (n + 1)) : EReal := sSup (extSumTranslates Ke J y '' nodeInterval y j)

/-- Unapplied unfolding equation for `extIntervalMaxEReal`. -/
theorem extIntervalMaxEReal_def {n : ℕ} : extIntervalMaxEReal (n := n) =
    fun Ke J y j ↦ sSup (extSumTranslates Ke J y '' nodeInterval y j) := by rfl

@[simp, grind =]
theorem extIntervalMaxEReal_apply {n : ℕ} (Ke : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (y : Fin n → ℝ) (j : Fin (n + 1)) :
    extIntervalMaxEReal Ke J y j = sSup (extSumTranslates Ke J y '' nodeInterval y j) := by rfl

private lemma extPureSumTranslates_kernelExt {n : ℕ} (K : Fin n → ℝ → ℝ) :
    extPureSumTranslates (fun i ↦ kernelExt (K i)) = pureSumTranslates K := by
  ext y t; rw [extPureSumTranslates_apply, pureSumTranslates_apply]
private lemma extSumTranslates_kernelExt {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) :
    extSumTranslates (fun i ↦ kernelExt (K i)) J = sumTranslates K J := by
  ext y t; rw [extSumTranslates_apply, sumTranslates_apply, extPureSumTranslates_kernelExt]
private lemma extIntervalMaxEReal_kernelExt {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) :
    extIntervalMaxEReal (fun i ↦ kernelExt (K i)) J = intervalMaxEReal K J := by
  ext y j; rw [extIntervalMaxEReal_apply, intervalMaxEReal_apply, extSumTranslates_kernelExt]

private lemma exists_upperBound_of_continuousOn_Icc {Ke : ℝ → EReal}
    (hcont : ContinuousOn Ke (Set.Icc (-1) 1)) (htop : ∀ t ∈ Set.Icc (-1 : ℝ) 1, Ke t ≠ ⊤) :
    ∃ M : ℝ, ∀ t ∈ Set.Icc (-1 : ℝ) 1, Ke t ≤ (M : EReal) := by
  obtain ⟨t₀, ht₀, hsSup⟩ :=
    (isCompact_Icc.image_of_continuousOn hcont).sSup_mem ⟨Ke 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hle : ∀ t ∈ Set.Icc (-1 : ℝ) 1, Ke t ≤ Ke t₀ := fun t ht ↦ hsSup ▸ le_sSup ⟨t, ht, rfl⟩
  by_cases hbot : Ke t₀ = ⊥
  · exact ⟨0, fun t ht ↦ (hle t ht).trans (hbot ▸ bot_le)⟩
  · exact ⟨(Ke t₀).toReal, fun t ht ↦ (EReal.coe_toReal (htop t₀ ht₀) hbot).symm ▸ hle t ht⟩

private lemma isExtendedSingularKernel_ne_top {Ke : ℝ → EReal}
    (hKe : IsExtendedSingularKernel Ke) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : Ke t ≠ ⊤ := by
  obtain ⟨_, h0, hIoo, hm1, hp1⟩ := isExtendedSingularKernel_iff.mp hKe
  rcases eq_or_lt_of_le ht.1 with rfl | hgt; · exact hm1
  rcases eq_or_lt_of_le ht.2 with rfl | hlt; · exact hp1
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · exact (hIoo t (Or.inl ⟨hgt, hneg⟩)).2
  · rw [h0]; exact bot_ne_top
  · exact (hIoo t (Or.inr ⟨hpos, hlt⟩)).2

private lemma exists_delta_extSumTranslates_le_near_node {n : ℕ} {Ke : Fin n → ℝ → EReal}
    (hcont : ∀ k, ContinuousOn (Ke k) (Set.Icc (-1) 1))
    (htop : ∀ k, ∀ t ∈ Set.Icc (-1 : ℝ) 1, Ke k t ≠ ⊤) (i : Fin n) (h0 : Ke i 0 = ⊥)
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) (y : Fin n → ℝ) (L : ℝ) :
    ∃ δ > (0 : ℝ), ∀ x ∈ closedSimplex n, ‖x - y‖ ≤ δ →
      ∀ t ∈ Set.Icc (y i - δ) (y i + δ) ∩ Set.Icc 0 1,
        extSumTranslates Ke J x t ≤ (L : EReal) := by
  classical
  obtain ⟨MJ, hMJ⟩ := hJ.exists_upperBound
  choose MK hMK using fun k ↦ exists_upperBound_of_continuousOn_Icc (hcont k) (htop k)
  let R : ℝ := MJ + ∑ k ∈ Finset.univ.erase i, MK k
  have hlim : Filter.Tendsto (Ke i) (𝓝[Set.Icc (-1 : ℝ) 1] 0) (𝓝 ⊥) := h0 ▸ hcont i 0 (by norm_num)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hlim.eventually (Iio_mem_nhds (EReal.bot_lt_coe (L - R)))))
  let δ : ℝ := min (1 / 4) (δ₀ / 3)
  refine ⟨δ, lt_min (by norm_num) (by positivity), fun x hx hxy t ⟨ht_near, ht01⟩ ↦ ?_⟩
  have hxi_diff := abs_le.mp ((abs_apply_sub_le_norm x y i).trans hxy)
  have htx_abs : |t - x i| ≤ 2 * δ :=
    abs_le.mpr ⟨by linarith [ht_near.1, hxi_diff.2], by linarith [ht_near.2, hxi_diff.1]⟩
  have hx_i := mem_Icc_of_closedSimplex hx i
  have htx_dist : dist (t - x i) 0 < δ₀ := by
    rw [Real.dist_eq, sub_zero]
    linarith [htx_abs, mul_le_mul_of_nonneg_left (min_le_right (1 / 4) (δ₀ / 3))
      (by norm_num : (0 : ℝ) ≤ 2)]
  have hother_le : ∑ k ∈ Finset.univ.erase i, Ke k (t - x k) ≤
      ((∑ k ∈ Finset.univ.erase i, MK k : ℝ) : EReal) := by
    rw [ereal_coe_sum']; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hx_k := mem_Icc_of_closedSimplex hx k
    exact hMK k (t - x k) ⟨by linarith [hx_k.2, ht01.1], by linarith [hx_k.1, ht01.2]⟩
  have hpure : extPureSumTranslates Ke x t ≤
      ((L - R : ℝ) : EReal) + ((∑ k ∈ Finset.univ.erase i, MK k : ℝ) : EReal) := by
    rw [extPureSumTranslates_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact add_le_add (hball htx_dist
      ⟨by linarith [hx_i.2, ht01.1], by linarith [hx_i.1, ht01.2]⟩).le hother_le
  refine (add_le_add (hMJ t ht01) hpure).trans ?_
  rw [← EReal.coe_add, ← EReal.coe_add]; dsimp [R]; exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- Lemma 3.1 (`lem:preZ0`, quantitative `δ`-form): if `K_i` is singular while all `K_k` are
kernel functions and `J` is an `n`-field function, then for every `y ∈ closedSimplex n` and
`L : ℝ` there exists `δ > 0` such that `F(x, t) ≤ L` whenever `x ∈ closedSimplex n`,
`‖x - y‖ ≤ δ`, and `t ∈ [y_i - δ, y_i + δ] ∩ [0, 1]`. -/
theorem exists_delta_sumTranslates_le_near_node {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ k, IsKernelFunction (K k)) {i : Fin n} (hKi : IsSingularKernel (K i))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) {y : Fin n → ℝ} (_hy : y ∈ closedSimplex n)
    (L : ℝ) : ∃ δ > (0 : ℝ), ∀ x ∈ closedSimplex n, ‖x - y‖ ≤ δ →
      ∀ t ∈ Set.Icc (y i - δ) (y i + δ) ∩ Set.Icc 0 1, sumTranslates K J x t ≤ (L : EReal) := by
  simpa only [extSumTranslates_kernelExt] using
    exists_delta_extSumTranslates_le_near_node (fun k ↦ (hK k).continuousOn_kernelExt)
      (fun k t _ ↦ (hK k).kernelExt_ne_top t) i hKi.kernelExt_zero hJ y L

/-- Lemma 3.1 (`lem:preZ0`, topological limit form): as `(x, t) → (y, y_i)` within
`closedSimplex n × [0, 1]`, `sumTranslates K J x t → ⊥` (`-∞`). -/
theorem tendsto_sumTranslates_bot_at_node {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ k, IsKernelFunction (K k)) {i : Fin n} (hKi : IsSingularKernel (K i))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n) :
    Filter.Tendsto (fun p : (Fin n → ℝ) × ℝ ↦ sumTranslates K J p.1 p.2)
      (𝓝[closedSimplex n ×ˢ Set.Icc 0 1] (y, y i)) (𝓝 ⊥) := by
  rw [EReal.tendsto_nhds_bot_iff_real]; intro L
  obtain ⟨δ, hδ, hbound⟩ := exists_delta_sumTranslates_le_near_node hK hKi hJ hy (L - 1)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun p hp ⟨hx, ht01⟩ ↦ ?_⟩; rw [Prod.dist_eq] at hp
  have hty : |p.2 - y i| ≤ δ := by simpa [Real.dist_eq] using (le_max_right _ _).trans hp.le
  exact (hbound p.1 hx ((le_max_left _ _).trans hp.le) p.2
    ⟨⟨by linarith [(abs_le.mp hty).1], by linarith [(abs_le.mp hty).2]⟩, ht01⟩).trans_lt
    (EReal.coe_lt_coe_iff.mpr (by linarith))

private lemma extIntervalMaxEReal_ne_top {n : ℕ} {Ke : Fin n → ℝ → EReal}
    (hKe : ∀ i, IsExtendedSingularKernel (Ke i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ closedSimplex n) (j : Fin (n + 1)) :
    extIntervalMaxEReal Ke J y j ≠ ⊤ := by
  obtain ⟨MJ, hMJ⟩ := hJ.exists_upperBound
  choose MK hMK using fun i ↦ exists_upperBound_of_continuousOn_Icc
    (isExtendedSingularKernel_iff.mp (hKe i)).1
    (fun _ ht ↦ isExtendedSingularKernel_ne_top (hKe i) ht)
  refine ne_top_of_le_ne_top (EReal.coe_ne_top (MJ + ∑ i : Fin n, MK i)) ?_
  rw [extIntervalMaxEReal_apply]; refine sSup_le ?_; rintro _ ⟨t, ht_node, rfl⟩
  have ht01 := nodeInterval_subset_Icc hy j ht_node
  have hpure : extPureSumTranslates Ke y t ≤ ((∑ i : Fin n, MK i : ℝ) : EReal) := by
    rw [extPureSumTranslates_apply, ereal_coe_sum']; refine Finset.sum_le_sum fun i _ ↦ ?_
    exact hMK i (t - y i) ⟨by linarith [(mem_Icc_of_closedSimplex hy i).2, ht01.1],
      by linarith [(mem_Icc_of_closedSimplex hy i).1, ht01.2]⟩
  exact (add_le_add (hMJ t ht01) hpure).trans (by rw [← EReal.coe_add])

private lemma continuousOn_extPureSumTranslates {n : ℕ} {Ke : Fin n → ℝ → EReal}
    (hKe : ∀ i, IsExtendedSingularKernel (Ke i)) :
    ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ extPureSumTranslates Ke p.1 p.2)
      (closedSimplex n ×ˢ Set.Icc 0 1) := by
  suffices ∀ s : Finset (Fin n),
      ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ ∑ i ∈ s, Ke i (p.2 - p.1 i))
        (closedSimplex n ×ˢ Set.Icc 0 1) by
    simpa [extPureSumTranslates_apply] using this Finset.univ
  intro s; induction s using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    have hsub_cont : Continuous fun p : (Fin n → ℝ) × ℝ ↦ p.2 - p.1 i :=
      continuous_snd.sub ((continuous_apply i).comp continuous_fst)
    have hmaps : Set.MapsTo (fun p : (Fin n → ℝ) × ℝ ↦ p.2 - p.1 i)
        (closedSimplex n ×ˢ Set.Icc 0 1) (Set.Icc (-1) 1) := fun p ⟨hp1, hp2⟩ ↦ by
      have hpi := mem_Icc_of_closedSimplex hp1 i
      exact ⟨by linarith [hpi.2, hp2.1], by linarith [hpi.1, hp2.2]⟩
    have hterm := (isExtendedSingularKernel_iff.mp (hKe i)).1.comp hsub_cont.continuousOn hmaps
    intro p hp
    have h2_top : (∑ j ∈ s, Ke j (p.2 - p.1 j)) ≠ ⊤ := ereal_sum_ne_top' s fun k _ ↦ by
      have hpk := mem_Icc_of_closedSimplex hp.1 k
      exact isExtendedSingularKernel_ne_top (hKe k)
        ⟨by linarith [hpk.2, hp.2.1], by linarith [hpk.1, hp.2.2]⟩
    exact (EReal.continuousAt_add (Or.inl (isExtendedSingularKernel_ne_top (hKe i) (hmaps hp)))
      (Or.inr h2_top)).tendsto.comp ((hterm p hp).prodMk_nhds (ih p hp))

private lemma exists_window_extIntervalMax {n : ℕ} {Ke : Fin n → ℝ → EReal}
    (hKe : ∀ i, IsExtendedSingularKernel (Ke i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ closedSimplex n) {j : Fin (n + 1)}
    (hm : extIntervalMaxEReal Ke J y j ≠ ⊥) :
    ∃ δ > (0 : ℝ), ∃ a b : ℝ, a ≤ b ∧ ∀ x ∈ closedSimplex n, ‖x - y‖ ≤ δ →
      Set.Icc a b ⊆ relIntIcc (nodeInterval x j) ∧ Set.Icc a b ⊆ nodeInterval x j ∧
        (∀ i : Fin n, ∀ t ∈ Set.Icc a b, δ ≤ |t - x i|) ∧
        extIntervalMaxEReal Ke J x j = sSup (extSumTranslates Ke J x '' Set.Icc a b) ∧
        extIntervalMaxEReal Ke J x j ≠ ⊥ := by
  classical
  have hex_u : ∃ u ∈ nodeInterval y j, extSumTranslates Ke J y u ≠ ⊥ := by
    by_contra hall; push Not at hall; refine hm ?_
    rw [extIntervalMaxEReal_apply, sSup_eq_bot]; rintro _ ⟨u, hu, rfl⟩; exact hall u hu
  obtain ⟨u, hu_mem, hu_ne_bot⟩ := hex_u; have hu01 := nodeInterval_subset_Icc hy j hu_mem
  have hJu_bot : J u ≠ ⊥ := fun hb ↦ hu_ne_bot (by rw [extSumTranslates_apply, hb, EReal.bot_add])
  have hpure_bot : extPureSumTranslates Ke y u ≠ ⊥ :=
    fun hb ↦ hu_ne_bot (by rw [extSumTranslates_apply, hb, EReal.add_bot])
  have hpure_top : extPureSumTranslates Ke y u ≠ ⊤ := ereal_sum_ne_top' Finset.univ fun i _ ↦ by
    have hy_i := mem_Icc_of_closedSimplex hy i
    exact isExtendedSingularKernel_ne_top (hKe i)
      ⟨by linarith [hy_i.2, hu01.1], by linarith [hy_i.1, hu01.2]⟩
  have hu_ne_node : ∀ i : Fin n, u ≠ y i := fun i heq ↦ hpure_bot <| by
    rw [extPureSumTranslates_apply, ereal_sum_eq_bot_iff']
    exact ⟨i, Finset.mem_univ i, by simpa [heq] using (isExtendedSingularKernel_iff.mp (hKe i)).2.1⟩
  set ju : ℝ := (J u).toReal; set pu : ℝ := (extPureSumTranslates Ke y u).toReal
  have hJu_coe : (ju : EReal) = J u := EReal.coe_toReal (hJ.ne_top_of_mem_Icc hu01) hJu_bot
  have hpu_coe : (pu : EReal) = extPureSumTranslates Ke y u := EReal.coe_toReal hpure_top hpure_bot
  have hcont_u : ContinuousOn (fun x : Fin n → ℝ ↦ extPureSumTranslates Ke x u) (closedSimplex n) :=
    (continuousOn_extPureSumTranslates hKe).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun x hx ↦ ⟨hx, hu01⟩)
  obtain ⟨η₁, hη₁, hball_u⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((hcont_u y hy).eventually (Ioi_mem_nhds (by
      change ((pu - 1 : ℝ) : EReal) < extPureSumTranslates Ke y u
      rw [← hpu_coe]; exact EReal.coe_lt_coe_iff.mpr (sub_one_lt pu)))))
  let L₀ : ℝ := ju + pu - 2
  choose δ_node hδ_node_pos hδ_node using fun i : Fin n ↦
    exists_delta_extSumTranslates_le_near_node
      (fun k ↦ (hKe k).1) (fun k _ ht ↦ isExtendedSingularKernel_ne_top (hKe k) ht)
      i (hKe i).2.1 hJ y L₀
  obtain ⟨η₂, hη₂_pos, hη₂_le⟩ :=
    exists_pos_forall_le fun i : Fin n ↦ abs_pos.mpr (sub_ne_zero.mpr (hu_ne_node i))
  obtain ⟨δ₃, hδ₃_pos, hδ₃_le⟩ := exists_pos_forall_le hδ_node_pos
  let δ : ℝ := min (min (1 / 8) (η₁ / 3)) (min (η₂ / 3) (δ₃ / 3))
  have hδ : 0 < δ :=
    lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity) (by positivity))
  have hδ_lt_η₁ : δ < η₁ := by
    have : δ ≤ η₁ / 3 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have h2δ_lt_u : ∀ i : Fin n, 2 * δ < |u - y i| := fun i ↦ by
    have : δ ≤ η₂ / 3 := (min_le_right _ _).trans (min_le_left _ _); linarith [hη₂_le i]
  have h2δ_le_node : ∀ i : Fin n, 2 * δ ≤ δ_node i := fun i ↦ by
    have : δ ≤ δ₃ / 3 := (min_le_right _ _).trans (min_le_right _ _); linarith [hδ₃_le i]
  let a : ℝ := if j.1 = 0 then 0 else extNode y j.castSucc + 2 * δ
  let b : ℝ := if j.1 = n then 1 else extNode y j.succ - 2 * δ
  have hu_ab : u ∈ Set.Icc a b := by
    rw [mem_nodeInterval_iff] at hu_mem; refine ⟨?_, ?_⟩
    · dsimp only [a]; split_ifs with hj0; · exact hu01.1
      let i₀ : Fin n := ⟨j.1 - 1, by omega⟩; have hlt := h2δ_lt_u i₀
      rw [show j.castSucc = i₀.castSucc.succ from Fin.ext (by simp [i₀]; omega),
        extNode_succ_castSucc] at hu_mem ⊢
      rw [abs_of_nonneg (sub_nonneg.mpr hu_mem.1)] at hlt; linarith
    · dsimp only [b]; split_ifs with hjn; · exact hu01.2
      let i₁ : Fin n := ⟨j.1, by omega⟩; have hlt := h2δ_lt_u i₁
      rw [show j.succ = i₁.castSucc.succ from Fin.ext (by simp [i₁]),
        extNode_succ_castSucc] at hu_mem ⊢
      rw [abs_of_nonpos (sub_nonpos.mpr hu_mem.2)] at hlt; linarith
  refine ⟨δ, hδ, a, b, hu_ab.1.trans hu_ab.2, fun x hx hxy ↦ ?_⟩
  have ha_ge : (j.1 = 0 ∧ a = 0 ∧ extNode x j.castSucc = 0) ∨ extNode x j.castSucc + δ ≤ a := by
    dsimp only [a]; split_ifs with hj0
    · exact Or.inl ⟨hj0, rfl, by rw [show j.castSucc = 0 from Fin.ext hj0, extNode_zero]⟩
    · right; let i₀ : Fin n := ⟨j.1 - 1, by omega⟩
      rw [show j.castSucc = i₀.castSucc.succ from Fin.ext (by simp [i₀]; omega),
        extNode_succ_castSucc, extNode_succ_castSucc]
      linarith [(abs_le.mp ((abs_apply_sub_le_norm x y i₀).trans hxy)).2]
  have hb_le : (j.1 = n ∧ b = 1 ∧ extNode x j.succ = 1) ∨ b ≤ extNode x j.succ - δ := by
    dsimp only [b]; split_ifs with hjn
    · exact Or.inl ⟨hjn, rfl,
        by rw [show j.succ = Fin.last (n + 1) from Fin.ext (by simp [hjn]), extNode_last]⟩
    · right; let i₁ : Fin n := ⟨j.1, by omega⟩
      rw [show j.succ = i₁.castSucc.succ from Fin.ext (by simp [i₁]),
        extNode_succ_castSucc, extNode_succ_castSucc]
      linarith [(abs_le.mp ((abs_apply_sub_le_norm x y i₁).trans hxy)).1]
  have hsub_node : Set.Icc a b ⊆ nodeInterval x j := fun t ht ↦ mem_nodeInterval_iff.mpr
    ⟨by rcases ha_ge with ⟨_, ha0, hx0⟩ | hle <;> linarith [ht.1],
      by rcases hb_le with ⟨_, hb1, hx1⟩ | hle <;> linarith [ht.2]⟩
  have hsub_rel : Set.Icc a b ⊆ relIntIcc (nodeInterval x j) := fun t ht ↦
    mem_relIntIcc_iff.mpr ⟨nodeInterval_subset_Icc hx j (hsub_node ht),
      Set.Ioo (a - δ / 2) (b + δ / 2), isOpen_Ioo, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      fun s ⟨hsU, hs01⟩ ↦ mem_nodeInterval_iff.mpr
        ⟨by rcases ha_ge with ⟨_, ha0, hx0⟩ | hle <;> linarith [hsU.1, hs01.1],
          by rcases hb_le with ⟨_, hb1, hx1⟩ | hle <;> linarith [hsU.2, hs01.2]⟩⟩
  have hdist_nodes : ∀ i : Fin n, ∀ t ∈ Set.Icc a b, δ ≤ |t - x i| := fun i t ht ↦ by
    by_cases hij : i.1 < j.1
    · let i₀ : Fin n := ⟨j.1 - 1, by omega⟩
      have hx_le : x i ≤ extNode x j.castSucc := by
        rw [show j.castSucc = i₀.castSucc.succ from Fin.ext (by simp [i₀]; omega),
          extNode_succ_castSucc]
        exact monotone_of_closedSimplex hx (Fin.mk_le_mk.mpr (by omega))
      rcases ha_ge with ⟨h0, _, _⟩ | hle; · omega
      exact (by linarith [ht.1] : δ ≤ t - x i).trans (le_abs_self _)
    · let i₁ : Fin n := ⟨j.1, by omega⟩
      have hx_ge : extNode x j.succ ≤ x i := by
        rw [show j.succ = i₁.castSucc.succ from Fin.ext (by simp [i₁]), extNode_succ_castSucc]
        exact monotone_of_closedSimplex hx (Fin.mk_le_mk.mpr (Nat.le_of_not_lt hij))
      rcases hb_le with ⟨hn', _, _⟩ | hle; · omega
      rw [abs_sub_comm]; exact (by linarith [ht.2] : δ ≤ x i - t).trans (le_abs_self _)
  have hu_val : ((ju + pu - 1 : ℝ) : EReal) ≤ extSumTranslates Ke J x u := by
    have hpure_gt := (hball_u (by rw [dist_eq_norm]; exact hxy.trans_lt hδ_lt_η₁) hx).le
    rw [extSumTranslates_apply, ← hJu_coe,
      show ((ju + pu - 1 : ℝ) : EReal) = (ju : EReal) + ((pu - 1 : ℝ) : EReal) by
        rw [← EReal.coe_add]; congr 1; ring]
    exact add_le_add le_rfl hpure_gt
  have hsup_ge : ((ju + pu - 1 : ℝ) : EReal) ≤ sSup (extSumTranslates Ke J x '' Set.Icc a b) :=
    hu_val.trans (le_sSup ⟨u, hu_ab, rfl⟩)
  have hmax_eq : extIntervalMaxEReal Ke J x j = sSup (extSumTranslates Ke J x '' Set.Icc a b) := by
    rw [extIntervalMaxEReal_apply]
    refine le_antisymm (sSup_le ?_) (sSup_le_sSup (Set.image_mono hsub_node))
    rintro _ ⟨t, ht_node, rfl⟩
    by_cases htab : t ∈ Set.Icc a b; · exact le_sSup ⟨t, htab, rfl⟩
    have ht01 := nodeInterval_subset_Icc hx j ht_node; rw [mem_nodeInterval_iff] at ht_node
    have hle_L₀ : extSumTranslates Ke J x t ≤ (L₀ : EReal) := by
      rcases (not_and_or.mp htab).imp lt_of_not_ge lt_of_not_ge with hta | hbt
      · have hj0 : j.1 ≠ 0 := fun hj0 ↦ by
          have ha0 : a = 0 := by dsimp [a]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj0 h]
          linarith [ht01.1]
        let i₀ : Fin n := ⟨j.1 - 1, by omega⟩
        have hcs : j.castSucc = i₀.castSucc.succ := Fin.ext (by simp [i₀]; omega)
        have ha_eq : a = y i₀ + 2 * δ := by
          dsimp [a]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0, hcs, extNode_succ_castSucc]
        have hxi_eq : extNode x j.castSucc = x i₀ := by rw [hcs, extNode_succ_castSucc]
        have hdiff := (abs_apply_sub_le_norm x y i₀).trans hxy
        exact hδ_node i₀ x hx (hxy.trans (by linarith [hδ, h2δ_le_node i₀])) t
          ⟨⟨by linarith [(abs_le.mp hdiff).1, ht_node.1, hxi_eq, hδ, h2δ_le_node i₀],
            by linarith [hta, ha_eq, h2δ_le_node i₀]⟩, ht01⟩
      · have hjn : j.1 ≠ n := fun hjn ↦ by
          have hb1 : b = 1 := by dsimp [b]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hjn h]
          linarith [ht01.2]
        let i₁ : Fin n := ⟨j.1, by omega⟩
        have hsc : j.succ = i₁.castSucc.succ := Fin.ext (by simp [i₁])
        have hb_eq : b = y i₁ - 2 * δ := by
          dsimp [b]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjn, hsc, extNode_succ_castSucc]
        have hxi_eq : extNode x j.succ = x i₁ := by rw [hsc, extNode_succ_castSucc]
        have hdiff := (abs_apply_sub_le_norm x y i₁).trans hxy
        exact hδ_node i₁ x hx (hxy.trans (by linarith [hδ, h2δ_le_node i₁])) t
          ⟨⟨by linarith [hbt, hb_eq, h2δ_le_node i₁],
            by linarith [(abs_le.mp hdiff).2, ht_node.2, hxi_eq, hδ, h2δ_le_node i₁]⟩, ht01⟩
    exact (hle_L₀.trans (EReal.coe_le_coe_iff.mpr (by dsimp [L₀]; linarith))).trans hsup_ge
  exact ⟨hsub_rel, hsub_node, hdist_nodes, hmax_eq,
    hmax_eq ▸ ne_of_gt ((EReal.bot_lt_coe _).trans_le hsup_ge)⟩

private lemma exists_radius_extSumTranslates_bounds {n : ℕ} {Ke : Fin n → ℝ → EReal}
    (hKe : ∀ i, IsExtendedSingularKernel (Ke i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ closedSimplex n) {W : Set ℝ} (hWcpt : IsCompact W)
    (hW01 : W ⊆ Set.Icc (0 : ℝ) 1) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ x ∈ closedSimplex n, ‖x - y‖ ≤ r → ∀ s ∈ W,
      extSumTranslates Ke J x s ≤ max (B : EReal) (extSumTranslates Ke J y s + (ε : EReal)) ∧
        ((B : EReal) ≤ extSumTranslates Ke J y s →
          extSumTranslates Ke J y s ≤ extSumTranslates Ke J x s + (ε : EReal)) := by
  classical
  obtain ⟨MJ, hMJ⟩ := hJ.exists_upperBound
  have hcont := continuousOn_extPureSumTranslates hKe
  have hlocal : ∀ t : W, ∃ ρ > (0 : ℝ), ∀ x ∈ closedSimplex n, dist x y < ρ →
      ∀ s ∈ W, dist s t.1 < ρ →
        extSumTranslates Ke J x s ≤ max (B : EReal) (extSumTranslates Ke J y s + (ε : EReal)) ∧
          ((B : EReal) ≤ extSumTranslates Ke J y s →
            extSumTranslates Ke J y s ≤ extSumTranslates Ke J x s + (ε : EReal)) := by
    rintro ⟨t, htW⟩; have ht01 := hW01 htW
    by_cases hpbot : extPureSumTranslates Ke y t = ⊥
    · have hev := (hcont (y, t) ⟨hy, ht01⟩).eventually (Iio_mem_nhds (by
        change extPureSumTranslates Ke y t < _; rw [hpbot]; exact EReal.bot_lt_coe (B - MJ - 1)))
      obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
      refine ⟨ρ, hρ, fun x hx hdx s hsW hds ↦ ?_⟩
      change dist s t < ρ at hds; have hs01 := hW01 hsW
      have hsum_le : ∀ {z : Fin n → ℝ}, z ∈ closedSimplex n → dist z y < ρ →
          extSumTranslates Ke J z s ≤ ((B - 1 : ℝ) : EReal) := fun {z} hz hdz ↦ by
        have hlt := @hball (z, s) (by rw [Prod.dist_eq]; exact max_lt hdz hds) ⟨hz, hs01⟩
        exact (add_le_add (hMJ s hs01) hlt.le).trans
          (by rw [← EReal.coe_add]; exact EReal.coe_le_coe_iff.mpr (by linarith))
      exact ⟨((hsum_le hx hdx).trans (EReal.coe_le_coe_iff.mpr (by linarith))).trans
          (le_max_left _ _), fun hge ↦ absurd hge
          ((hsum_le hy (by simp [hρ])).trans_lt (EReal.coe_lt_coe_iff.mpr (sub_one_lt B))).not_ge⟩
    · have hptop : extPureSumTranslates Ke y t ≠ ⊤ := ereal_sum_ne_top' Finset.univ fun i _ ↦ by
        have hy_i := mem_Icc_of_closedSimplex hy i
        exact isExtendedSingularKernel_ne_top (hKe i)
          ⟨by linarith [hy_i.2, ht01.1], by linarith [hy_i.1, ht01.2]⟩
      set pt : ℝ := (extPureSumTranslates Ke y t).toReal
      have hpt_coe : (pt : EReal) = extPureSumTranslates Ke y t := EReal.coe_toReal hptop hpbot
      have hev1 := (hcont (y, t) ⟨hy, ht01⟩).eventually (Ioo_mem_nhds
        (by change _ < extPureSumTranslates Ke y t; rw [← hpt_coe]
            exact EReal.coe_lt_coe_iff.mpr (by linarith : pt - ε / 2 < pt))
        (by change extPureSumTranslates Ke y t < _; rw [← hpt_coe]
            exact EReal.coe_lt_coe_iff.mpr (by linarith : pt < pt + ε / 2)))
      obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev1)
      refine ⟨ρ, hρ, fun x hx hdx s hsW hds ↦ ?_⟩
      change dist s t < ρ at hds; have hs01 := hW01 hsW
      have hx_mem := @hball (x, s) (by rw [Prod.dist_eq]; exact max_lt hdx hds) ⟨hx, hs01⟩
      have hy_mem := @hball (y, s)
        (by rw [Prod.dist_eq]; exact max_lt (by simp [hρ]) hds) ⟨hy, hs01⟩
      by_cases hJs : J s = ⊥; · simp [extSumTranslates_apply, hJs]
      have hjs_c := EReal.coe_toReal (hJ.ne_top_of_mem_Icc hs01) hJs
      have hpxs_c := EReal.coe_toReal (ne_of_lt (hx_mem.2.trans (EReal.coe_lt_top _)))
        (ne_of_gt ((EReal.bot_lt_coe _).trans hx_mem.1))
      have hpys_c := EReal.coe_toReal (ne_of_lt (hy_mem.2.trans (EReal.coe_lt_top _)))
        (ne_of_gt ((EReal.bot_lt_coe _).trans hy_mem.1))
      have hpxs := And.intro (EReal.coe_lt_coe_iff.mp (hpxs_c ▸ hx_mem.1))
        (EReal.coe_lt_coe_iff.mp (hpxs_c ▸ hx_mem.2))
      have hpys := And.intro (EReal.coe_lt_coe_iff.mp (hpys_c ▸ hy_mem.1))
        (EReal.coe_lt_coe_iff.mp (hpys_c ▸ hy_mem.2))
      refine ⟨( ?_ : extSumTranslates Ke J x s ≤ _).trans (le_max_right _ _), fun _ ↦ ?_⟩ <;>
        (rw [extSumTranslates_apply, extSumTranslates_apply, ← hjs_c, ← hpxs_c, ← hpys_c,
            ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
         exact EReal.coe_le_coe_iff.mpr (by linarith))
  choose ρ hρ_pos hρ_spec using hlocal
  obtain ⟨F, hcover⟩ := hWcpt.elim_nhds_subcover' (fun t ht ↦ Metric.ball t (ρ ⟨t, ht⟩))
    (fun t ht ↦ Metric.ball_mem_nhds t (hρ_pos ⟨t, ht⟩))
  obtain ⟨r, hr_pos, hr_le⟩ := exists_pos_forall_le fun t : F ↦ half_pos (hρ_pos t.1)
  refine ⟨r, hr_pos, fun x hx hxy s hsW ↦ ?_⟩
  obtain ⟨t, htF, hst⟩ := Set.mem_iUnion₂.mp (hcover hsW)
  have hdx : dist x y < ρ t := by rw [dist_eq_norm]; linarith [hr_le ⟨t, htF⟩, hρ_pos t]
  exact hρ_spec t x hx hdx s hsW (Metric.mem_ball.mp hst)

/-- Remark 3.6: extended continuity of `extIntervalMaxEReal Ke J · j` on `closedSimplex n` for
concavity-free extended singular kernels `Ke_i` and any `n`-field function `J`. -/
theorem continuousOn_extIntervalMaxEReal {n : ℕ} {Ke : Fin n → ℝ → EReal}
    (hKe : ∀ i, IsExtendedSingularKernel (Ke i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (j : Fin (n + 1)) : ContinuousOn (fun y ↦ extIntervalMaxEReal Ke J y j) (closedSimplex n) := by
  classical
  intro y hy
  by_cases hm : extIntervalMaxEReal Ke J y j = ⊥
  · rw [ContinuousWithinAt, hm, EReal.tendsto_nhds_bot_iff_real]; intro L
    have hbot_on : ∀ s ∈ nodeInterval y j, extSumTranslates Ke J y s = ⊥ := fun s hs ↦ by
      have hsup := hm; rw [extIntervalMaxEReal_apply, sSup_eq_bot] at hsup
      exact hsup _ ⟨s, hs, rfl⟩
    choose δ_node hδ_pos hδ_spec using fun i : Fin n ↦
      exists_delta_extSumTranslates_le_near_node
        (fun k ↦ (hKe k).1) (fun k _ ht ↦ isExtendedSingularKernel_ne_top (hKe k) ht)
        i (hKe i).2.1 hJ y (L - 1)
    obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ := exists_pos_forall_le hδ_pos
    obtain ⟨r₀, hr₀_pos, hr₀_spec⟩ := exists_radius_extSumTranslates_bounds hKe hJ hy
      isCompact_Icc Subset.rfl (L - 1) zero_lt_one
    let δ : ℝ := min (δ₀ / 2) r₀
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, lt_min (half_pos hδ₀_pos) hr₀_pos, fun x hdx hx ↦ ?_⟩
    have hxy : ‖x - y‖ ≤ δ := by rw [dist_eq_norm] at hdx; exact hdx.le
    refine ( ?_ : extIntervalMaxEReal Ke J x j ≤ ((L - 1 : ℝ) : EReal)).trans_lt
      (EReal.coe_lt_coe_iff.mpr (by linarith))
    rw [extIntervalMaxEReal_apply]; refine sSup_le ?_; rintro _ ⟨s, hs_node, rfl⟩
    have hs01 := nodeInterval_subset_Icc hx j hs_node
    by_cases hsy : s ∈ nodeInterval y j
    · have hup := (hr₀_spec x hx (hxy.trans (min_le_right _ _)) s hs01).1
      rw [hbot_on s hsy, EReal.bot_add] at hup; exact hup.trans (max_le le_rfl bot_le)
    · rw [mem_nodeInterval_iff] at hs_node hsy
      rcases not_and_or.mp hsy with hsl | hsr
      · have hj0 : j.1 ≠ 0 := fun hj0 ↦ hsl <| by
          rw [show j.castSucc = 0 from Fin.ext hj0, extNode_zero]; exact hs01.1
        let i₀ : Fin n := ⟨j.1 - 1, by omega⟩
        rw [show j.castSucc = i₀.castSucc.succ from Fin.ext (by simp [i₀]; omega),
          extNode_succ_castSucc] at hs_node hsl
        have hδ_le : δ ≤ δ_node i₀ :=
          (min_le_left _ _).trans ((half_le_self hδ₀_pos.le).trans (hδ₀_le i₀))
        have hxi_diff := (abs_le.mp ((abs_apply_sub_le_norm x y i₀).trans hxy)).1
        exact hδ_spec i₀ x hx (hxy.trans hδ_le) s
          ⟨⟨by linarith [hxi_diff, hs_node.1], by linarith [not_le.mp hsl, hδ_pos i₀]⟩, hs01⟩
      · have hjn : j.1 ≠ n := fun hjn ↦ hsr <| by
          rw [show j.succ = Fin.last (n + 1) from Fin.ext (by simp [hjn]), extNode_last]
          exact hs01.2
        let i₁ : Fin n := ⟨j.1, by omega⟩
        rw [show j.succ = i₁.castSucc.succ from Fin.ext (by simp [i₁]),
          extNode_succ_castSucc] at hs_node hsr
        have hδ_le : δ ≤ δ_node i₁ :=
          (min_le_left _ _).trans ((half_le_self hδ₀_pos.le).trans (hδ₀_le i₁))
        have hxi_diff := (abs_le.mp ((abs_apply_sub_le_norm x y i₁).trans hxy)).2
        exact hδ_spec i₁ x hx (hxy.trans hδ_le) s
          ⟨⟨by linarith [not_le.mp hsr, hδ_pos i₁], by linarith [hxi_diff, hs_node.2]⟩, hs01⟩
  · set c : ℝ := (extIntervalMaxEReal Ke J y j).toReal
    have hc_coe : (c : EReal) = extIntervalMaxEReal Ke J y j :=
      EReal.coe_toReal (extIntervalMaxEReal_ne_top hKe hJ hy j) hm
    obtain ⟨δ, hδ, a, b, _, hwin⟩ := exists_window_extIntervalMax hKe hJ hy hm
    have hy_win := hwin y hy (by simp [hδ.le])
    have hW01 : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := hy_win.2.1.trans (nodeInterval_subset_Icc hy j)
    have hnear : ∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝[closedSimplex n] y,
        ((c - ε : ℝ) : EReal) < extIntervalMaxEReal Ke J x j ∧
          extIntervalMaxEReal Ke J x j < ((c + ε : ℝ) : EReal) := fun ε hε ↦ by
      obtain ⟨_, ⟨t₀, ht₀, rfl⟩, ht₀_gt⟩ := lt_sSup_iff.mp (by
        rw [← hy_win.2.2.2.1, ← hc_coe]
        exact EReal.coe_lt_coe_iff.mpr (by linarith : c - ε / 4 < c))
      obtain ⟨r, hr_pos, hr_spec⟩ := exists_radius_extSumTranslates_bounds hKe hJ hy
        isCompact_Icc hW01 (c - ε / 4) (by positivity : 0 < ε / 4)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨min δ r, lt_min hδ hr_pos, fun x hdx hx ↦ ?_⟩; rw [dist_eq_norm] at hdx
      have hxy_δ : ‖x - y‖ ≤ δ := hdx.le.trans (min_le_left _ _)
      have hxy_r : ‖x - y‖ ≤ r := hdx.le.trans (min_le_right _ _)
      refine ⟨?_, ?_⟩
      · have hle_max : extSumTranslates Ke J x t₀ ≤ extIntervalMaxEReal Ke J x j := by
          rw [(hwin x hx hxy_δ).2.2.2.1]; exact le_sSup ⟨t₀, ht₀, rfl⟩
        have hx_top := ne_top_of_le_ne_top (extIntervalMaxEReal_ne_top hKe hJ hx j) hle_max
        exact (EReal.coe_lt_coe_iff.mpr (by linarith : c - ε < c - ε / 4 - ε / 4)).trans_le
          ((ereal_sub_coe_le_of_le_add_coe hx_top
            (ht₀_gt.le.trans ((hr_spec x hx hxy_r t₀ ht₀).2 ht₀_gt.le))).trans hle_max)
      · refine ( ?_ : extIntervalMaxEReal Ke J x j ≤ ((c + ε / 4 : ℝ) : EReal)).trans_lt
          (EReal.coe_lt_coe_iff.mpr (by linarith))
        rw [(hwin x hx hxy_δ).2.2.2.1]; refine sSup_le ?_; rintro _ ⟨s, hs, rfl⟩
        have hys_le : extSumTranslates Ke J y s ≤ (c : EReal) := by
          rw [hc_coe, hy_win.2.2.2.1]; exact le_sSup ⟨s, hs, rfl⟩
        exact (hr_spec x hx hxy_r s hs).1.trans (max_le (EReal.coe_le_coe_iff.mpr (by linarith))
          ((add_le_add hys_le le_rfl).trans (by rw [← EReal.coe_add])))
    rw [ContinuousWithinAt, ← hc_coe, tendsto_order]; refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · by_cases hubot : u = ⊥
      · exact (hnear 1 zero_lt_one).mono fun _ hx ↦ (hubot ▸ EReal.bot_lt_coe _).trans hx.1
      · have hur := EReal.coe_toReal (ne_of_lt (hu.trans (EReal.coe_lt_top c))) hubot
        have hlt := EReal.coe_lt_coe_iff.mp (hur.symm ▸ hu)
        refine (hnear ((c - u.toReal) / 2) (by linarith)).mono fun _ hx ↦ ?_
        rw [← hur]; exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans hx.1
    · by_cases hvtop : v = ⊤
      · exact (hnear 1 zero_lt_one).mono fun _ hx ↦ hx.2.trans (hvtop ▸ EReal.coe_lt_top _)
      · have hvr := EReal.coe_toReal hvtop (ne_of_gt ((EReal.bot_lt_coe c).trans hv))
        have hlt := EReal.coe_lt_coe_iff.mp (hvr.symm ▸ hv)
        refine (hnear ((v.toReal - c) / 2) (by linarith)).mono fun _ hx ↦ ?_
        rw [← hvr]; exact hx.2.trans (EReal.coe_lt_coe_iff.mpr (by linarith))

/-! ### Lemma 3.2 (`lem:preZ`), Lemma 3.3 (`lem:mjcont2`), Lemma 3.4 (`lem:Zq`), Remark 3.5 -/

/-- Lemma 3.2 (`lem:preZ`): if all `K_i` are singular, `J` is an `n`-field function,
`y ∈ closedSimplex n`, and `m_j(y) ≠ -∞`, there exist `δ > 0` and `a ≤ b` such that for all
`x ∈ closedSimplex n` with `‖x - y‖ ≤ δ`, `W = [a, b] ⊆ relIntIcc (nodeInterval x j)`, `W` has
distance at least `δ` to `{x_1, ..., x_n}`, and `m_j(x) = sup_{t ∈ W} F(x, t) ≠ -∞`. -/
theorem exists_window_intervalMax {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ closedSimplex n) {j : Fin (n + 1)}
    (hm : intervalMaxEReal K J y j ≠ ⊥) :
    ∃ δ > (0 : ℝ), ∃ a b : ℝ, a ≤ b ∧
      ∀ x ∈ closedSimplex n, ‖x - y‖ ≤ δ →
        Set.Icc a b ⊆ relIntIcc (nodeInterval x j) ∧
          Set.Icc a b ⊆ nodeInterval x j ∧
          (∀ i : Fin n, ∀ t ∈ Set.Icc a b, δ ≤ |t - x i|) ∧
          intervalMaxEReal K J x j = sSup (sumTranslates K J x '' Set.Icc a b) ∧
          intervalMaxEReal K J x j ≠ ⊥ := by
  have hm' : extIntervalMaxEReal (fun i ↦ kernelExt (K i)) J y j ≠ ⊥ := by
    rwa [extIntervalMaxEReal_kernelExt]
  obtain ⟨δ, hδ, a, b, hab, hspec⟩ :=
    exists_window_extIntervalMax (fun i ↦ (hK i).isExtendedSingularKernel) hJ hy hm'
  refine ⟨δ, hδ, a, b, hab, fun x hx hxy ↦ ?_⟩
  have hs := hspec x hx hxy
  rwa [extIntervalMaxEReal_kernelExt, extSumTranslates_kernelExt] at hs

/-- Canonical closed window `W_j(y) = [a, b]` from Lemma 3.2 (`lem:preZ`), independent of `q`. -/
noncomputable def zqWindow {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (y : Fin n → ℝ)
    (j : Fin (n + 1)) : Set ℝ := by
  classical
  exact if h : (∀ i, IsSingularKernel (K i)) ∧ IsFieldFunction n J ∧ y ∈ closedSimplex n ∧
      intervalMaxEReal K J y j ≠ ⊥ then
    let h2 := Classical.choose_spec (exists_window_intervalMax h.1 h.2.1 h.2.2.1 h.2.2.2)
    Set.Icc (Classical.choose h2.2) (Classical.choose (Classical.choose_spec h2.2))
  else nodeInterval y j

/-- Unapplied unfolding equation for `zqWindow`. -/
theorem zqWindow_def {n : ℕ} :
    zqWindow (n := n) = fun K J y j ↦ by
      classical
      exact if h : (∀ i, IsSingularKernel (K i)) ∧ IsFieldFunction n J ∧ y ∈ closedSimplex n ∧
          intervalMaxEReal K J y j ≠ ⊥ then
        let h2 := Classical.choose_spec (exists_window_intervalMax h.1 h.2.1 h.2.2.1 h.2.2.2)
        Set.Icc (Classical.choose h2.2) (Classical.choose (Classical.choose_spec h2.2))
      else nodeInterval y j := by rfl

/-- `zqWindow K J y j` is always closed in `ℝ`. -/
theorem isClosed_zqWindow {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (y : Fin n → ℝ)
    (j : Fin (n + 1)) : IsClosed (zqWindow K J y j) := by
  classical
  rw [zqWindow_def]; dsimp only
  split_ifs <;> [exact isClosed_Icc; exact nodeInterval_def ▸ isClosed_Icc]

/-- `zqWindow K J y j` is always compact in `ℝ`. -/
theorem isCompact_zqWindow {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (y : Fin n → ℝ)
    (j : Fin (n + 1)) : IsCompact (zqWindow K J y j) := by
  classical
  rw [zqWindow_def]; dsimp only
  split_ifs <;> [exact isCompact_Icc; exact isCompact_nodeInterval y j]

/-- Specification of `zqWindow K J y j` from Lemma 3.2 (`lem:preZ`). -/
theorem zqWindow_spec {n : ℕ} {K : Fin n → ℝ → ℝ} (hK : ∀ i, IsSingularKernel (K i))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n)
    {j : Fin (n + 1)} (hm : intervalMaxEReal K J y j ≠ ⊥) :
    ∃ δ > (0 : ℝ), ∃ a b : ℝ, a ≤ b ∧ zqWindow K J y j = Set.Icc a b ∧
      ∀ x ∈ closedSimplex n, ‖x - y‖ ≤ δ →
        zqWindow K J y j ⊆ relIntIcc (nodeInterval x j) ∧
          zqWindow K J y j ⊆ nodeInterval x j ∧
          (∀ i : Fin n, ∀ t ∈ zqWindow K J y j, δ ≤ |t - x i|) ∧
          intervalMaxEReal K J x j = sSup (sumTranslates K J x '' zqWindow K J y j) ∧
          intervalMaxEReal K J x j ≠ ⊥ := by
  classical
  have hc : (∀ i, IsSingularKernel (K i)) ∧ IsFieldFunction n J ∧ y ∈ closedSimplex n ∧
      intervalMaxEReal K J y j ≠ ⊥ := ⟨hK, hJ, hy, hm⟩
  let h1 := exists_window_intervalMax hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  let h2 := Classical.choose_spec h1; let h3 := Classical.choose_spec h2.2
  let h4 := Classical.choose_spec h3
  have hw : zqWindow K J y j = Set.Icc (Classical.choose h2.2) (Classical.choose h3) := by
    rw [zqWindow_def]; dsimp only; split_ifs; rfl
  exact ⟨Classical.choose h1, h2.1, _, _, h4.1, hw, fun x hx hxy ↦ hw ▸ h4.2 x hx hxy⟩

/-- For `y ∈ closedSimplex n` with `m_j(y) ≠ -∞`, `zqWindow K J y j` is nonempty. -/
theorem zqWindow_nonempty {n : ℕ} {K : Fin n → ℝ → ℝ} (hK : ∀ i, IsSingularKernel (K i))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n)
    {j : Fin (n + 1)} (hm : intervalMaxEReal K J y j ≠ ⊥) : (zqWindow K J y j).Nonempty := by
  obtain ⟨_, _, a, b, hab, hw, _⟩ := zqWindow_spec hK hJ hy hm; exact hw ▸ Set.nonempty_Icc.mpr hab

/-- For `y ∈ closedSimplex n` with `m_j(y) ≠ -∞`, `zqWindow K J y j ⊆ [0, 1]`. -/
theorem zqWindow_subset_Icc {n : ℕ} {K : Fin n → ℝ → ℝ} (hK : ∀ i, IsSingularKernel (K i))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n)
    {j : Fin (n + 1)} (hm : intervalMaxEReal K J y j ≠ ⊥) : zqWindow K J y j ⊆ Set.Icc 0 1 := by
  obtain ⟨_, hδ, _, _, _, _, hspec⟩ := zqWindow_spec hK hJ hy hm
  exact ((hspec y hy (by simp [hδ.le])).2.1).trans (nodeInterval_subset_Icc hy j)

/-- Lemma 3.3 (`lem:mjcont2`): for singular kernels `K_1, ..., K_n` and any `n`-field function `J`,
each subinterval maximum `m_j : closedSimplex n → EReal` is continuous in the extended sense. -/
theorem continuousOn_intervalMaxEReal {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (j : Fin (n + 1)) : ContinuousOn (fun y ↦ intervalMaxEReal K J y j) (closedSimplex n) := by
  simpa [extIntervalMaxEReal_kernelExt] using
    continuousOn_extIntervalMaxEReal (fun i ↦ (hK i).isExtendedSingularKernel) hJ j

/-- Extended continuity of `diffFunEReal K J` on `diffDomain K J`. -/
theorem continuousOn_diffFunEReal {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J) (i : Fin n) :
    ContinuousOn (fun w ↦ diffFunEReal K J w i) (diffDomain K J) := by
  have hKker : ∀ k, IsKernelFunction (K k) := fun k ↦ (hK k).isKernelFunction
  have hsub : diffDomain K J ⊆ closedSimplex n := fun z hz ↦ (mem_diffDomain_iff.mp hz).1
  intro w hw; obtain ⟨hw_cs, hw_or⟩ := mem_diffDomain_iff.mp hw
  have hc1 := (continuousOn_intervalMaxEReal hK hJ i.succ).mono hsub w hw
  have hc2 := (continuousOn_intervalMaxEReal hK hJ i.castSucc).mono hsub w hw
  have ht1 := intervalMaxEReal_ne_top hKker hJ hw_cs i.succ
  have hneg2 : ContinuousWithinAt (fun z ↦ -intervalMaxEReal K J z i.castSucc)
      (diffDomain K J) w := continuous_neg.continuousAt.tendsto.comp hc2
  have hadd : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
      (intervalMaxEReal K J w i.succ, -intervalMaxEReal K J w i.castSucc) := by
    rcases hw_or i with hb1 | hb2; · exact EReal.continuousAt_add (Or.inl ht1) (Or.inl hb1)
    refine EReal.continuousAt_add (Or.inl ht1) (Or.inr fun htop ↦ hb2 ?_)
    change -intervalMaxEReal K J w i.castSucc = ⊤ at htop
    rw [← neg_neg (intervalMaxEReal K J w i.castSucc), htop, EReal.neg_top]
  rw [ContinuousWithinAt, diffFunEReal_apply, sub_eq_add_neg]
  refine (hadd.tendsto.comp (hc1.prodMk_nhds hneg2)).congr fun z ↦ ?_
  simp [diffFunEReal_apply, sub_eq_add_neg]

private lemma continuousAt_ereal_toReal (r : ℝ) : ContinuousAt EReal.toReal (r : EReal) := by
  rw [ContinuousAt, EReal.toReal_coe, tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhds (EReal.coe_lt_coe_iff.mpr ha)
      (EReal.coe_lt_coe_iff.mpr (lt_add_one r))] with x hx
    have h1 := hx.1; rw [← EReal.coe_toReal (ne_of_lt (hx.2.trans (EReal.coe_lt_top _)))
      (ne_of_gt ((EReal.bot_lt_coe a).trans hx.1))] at h1; exact EReal.coe_lt_coe_iff.mp h1
  · filter_upwards [Ioo_mem_nhds (EReal.coe_lt_coe_iff.mpr (sub_one_lt r))
      (EReal.coe_lt_coe_iff.mpr hb)] with x hx
    have h2 := hx.2; rw [← EReal.coe_toReal (ne_of_lt (hx.2.trans (EReal.coe_lt_top _)))
      (ne_of_gt ((EReal.bot_lt_coe _).trans hx.1))] at h2; exact EReal.coe_lt_coe_iff.mp h2

/-- Continuity of the real interval maximum `intervalMax K J · j` on `regularitySet K J`. -/
theorem continuousOn_intervalMax_regularitySet {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (j : Fin (n + 1)) : ContinuousOn (fun x ↦ intervalMax K J x j) (regularitySet K J) := by
  have hKker : ∀ k, IsKernelFunction (K k) := fun k ↦ (hK k).isKernelFunction
  have hsub : regularitySet K J ⊆ closedSimplex n :=
    fun z hz ↦ openSimplex_subset_closedSimplex n (mem_regularitySet_iff.mp hz).1
  intro x hx; obtain ⟨hx_os, hx_nb⟩ := mem_regularitySet_iff.mp hx
  have hc := (continuousOn_intervalMaxEReal hK hJ j).mono hsub x hx
  have hcoe := coe_intervalMax (hx_nb j)
    (intervalMaxEReal_ne_top hKker hJ (openSimplex_subset_closedSimplex n hx_os) j)
  have htr : ContinuousAt EReal.toReal (intervalMaxEReal K J x j) :=
    hcoe ▸ continuousAt_ereal_toReal _
  rw [ContinuousWithinAt, intervalMax_apply]
  exact (htr.tendsto.comp hc).congr fun z ↦ (intervalMax_apply K J z j).symm

/-- Continuity of the real difference map `diffFun K J` on `regularitySet K J`. -/
theorem continuousOn_diffFun {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J) :
    ContinuousOn (diffFun K J) (regularitySet K J) := by
  rw [continuousOn_pi]; intro i
  exact ((continuousOn_intervalMax_regularitySet hK hJ i.succ).sub
    (continuousOn_intervalMax_regularitySet hK hJ i.castSucc)).congr fun x _ ↦ diffFun_apply K J x i

/-- Near-maximizer set `Z_j(y, q) = {t ∈ W_j(y) | F(y, t) ≥ m_j(y) - 3q/4}` from Lemma 3.4. -/
noncomputable def zqSet {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (y : Fin n → ℝ)
    (j : Fin (n + 1)) (q : ℝ) : Set ℝ :=
  {t ∈ zqWindow K J y j | ((intervalMax K J y j - 3 * q / 4 : ℝ) : EReal) ≤ sumTranslates K J y t}

/-- Unapplied unfolding equation for `zqSet`. -/
theorem zqSet_def {n : ℕ} : zqSet (n := n) = fun K J y j q ↦
    {t ∈ zqWindow K J y j |
      ((intervalMax K J y j - 3 * q / 4 : ℝ) : EReal) ≤ sumTranslates K J y t} := by rfl

@[simp, grind =]
theorem mem_zqSet_iff {n : ℕ} {K : Fin n → ℝ → ℝ} {J : ℝ → EReal} {y : Fin n → ℝ}
    {j : Fin (n + 1)} {q t : ℝ} : t ∈ zqSet K J y j q ↔ t ∈ zqWindow K J y j ∧
      ((intervalMax K J y j - 3 * q / 4 : ℝ) : EReal) ≤ sumTranslates K J y t := by rfl

/-- `zqSet K J y j q` is contained in `zqWindow K J y j`. -/
theorem zqSet_subset_zqWindow {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (y : Fin n → ℝ)
    (j : Fin (n + 1)) (q : ℝ) : zqSet K J y j q ⊆ zqWindow K J y j :=
  fun _ ht ↦ (mem_zqSet_iff.mp ht).1

/-- Monotonicity of `zqSet K J y j q` in `q` (Remark 3.5(b)). -/
theorem zqSet_mono {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (y : Fin n → ℝ)
    (j : Fin (n + 1)) {q' q : ℝ} (hle : q' ≤ q) : zqSet K J y j q' ⊆ zqSet K J y j q :=
  fun _ ht ↦ ⟨(mem_zqSet_iff.mp ht).1,
    (EReal.coe_le_coe_iff.mpr (by linarith)).trans (mem_zqSet_iff.mp ht).2⟩

/-- Lemma 3.4 (`lem:Zq`, the `Z-q` lemma): for singular kernels `K_i`, an `n`-field function `J`,
`y ∈ closedSimplex n` with `m_j(y) ≠ -∞`, and `q > 0`, `zqSet K J y j q` is a nonempty subset of
`nodeInterval y j` and there exists `η > 0` satisfying assertions (i)–(iii) of `lem:Zq` for all
`x ∈ closedSimplex n` with `‖x - y‖ ≤ η`. -/
theorem zqSet_spec {n : ℕ} {K : Fin n → ℝ → ℝ} (hK : ∀ i, IsSingularKernel (K i))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n)
    {j : Fin (n + 1)} (hm : intervalMaxEReal K J y j ≠ ⊥) {q : ℝ} (hq : 0 < q) :
    zqSet K J y j q ⊆ nodeInterval y j ∧ (zqSet K J y j q).Nonempty ∧
      ∃ η > (0 : ℝ), ∀ x ∈ closedSimplex n, ‖x - y‖ ≤ η →
        zqSet K J y j q ⊆ relIntIcc (nodeInterval x j) ∧
          zqSet K J y j q ⊆ nodeInterval x j ∧
          (∀ i : Fin n, ∀ t ∈ zqSet K J y j q, η ≤ |t - x i|) ∧
          intervalMaxEReal K J x j = sSup (sumTranslates K J x '' zqSet K J y j q) ∧
          intervalMax K J x j =
            sSup ((fun t ↦ (sumTranslates K J x t).toReal) '' zqSet K J y j q) ∧
          intervalMaxEReal K J x j ≠ ⊥ ∧
          ∀ t ∈ zqSet K J y j q,
            ((intervalMax K J x j - q : ℝ) : EReal) ≤ sumTranslates K J x t := by
  have hKker : ∀ i, IsKernelFunction (K i) := fun i ↦ (hK i).isKernelFunction
  obtain ⟨δ, hδ, _, _, _, _, hwin⟩ := zqWindow_spec hK hJ hy hm
  have hy_win := hwin y hy (by simp [hδ.le])
  set c : ℝ := intervalMax K J y j
  have hc_coe : (c : EReal) = intervalMaxEReal K J y j :=
    coe_intervalMax hm (intervalMaxEReal_ne_top hKker hJ hy j)
  have hne_zq : (zqSet K J y j q).Nonempty := by
    have hlt : ((c - 3 * q / 4 : ℝ) : EReal) < sSup (sumTranslates K J y '' zqWindow K J y j) := by
      rw [← hy_win.2.2.2.1, ← hc_coe]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hgt⟩ := lt_sSup_iff.mp hlt
    exact ⟨t₀, mem_zqSet_iff.mpr ⟨ht₀, hgt.le⟩⟩
  have hev_m := (continuousOn_intervalMaxEReal hK hJ j y hy).eventually (Ioo_mem_nhds
    (by change _ < intervalMaxEReal K J y j; rw [← hc_coe]
        exact EReal.coe_lt_coe_iff.mpr (by linarith : c - q / 8 < c))
    (by change intervalMaxEReal K J y j < _; rw [← hc_coe]
        exact EReal.coe_lt_coe_iff.mpr (by linarith : c < c + q / 8)))
  obtain ⟨η₁, hη₁, hball_m⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_m)
  have hW01 := zqWindow_subset_Icc hK hJ hy hm
  obtain ⟨η₂, hη₂, hbnd⟩ := exists_radius_extSumTranslates_bounds
    (fun i ↦ (hK i).isExtendedSingularKernel) hJ hy (isCompact_zqWindow K J y j) hW01
    (c - 3 * q / 4) (by positivity : 0 < q / 8)
  let η : ℝ := min (min (δ / 2) (η₁ / 2)) η₂
  refine ⟨(zqSet_subset_zqWindow K J y j q).trans hy_win.2.1, hne_zq, η,
    lt_min (lt_min (half_pos hδ) (half_pos hη₁)) hη₂, fun x hx hxy ↦ ?_⟩
  have hle_δ : η ≤ δ := ((min_le_left _ _).trans (min_le_left _ _)).trans (half_le_self hδ.le)
  have hx_win := hwin x hx (hxy.trans hle_δ)
  have hdx_η₁ : dist x y < η₁ := by
    rw [dist_eq_norm]
    exact (hxy.trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt (by linarith)
  have hxy_η₂ : ‖x - y‖ ≤ η₂ := hxy.trans (min_le_right _ _)
  have hm_Ioo := hball_m hdx_η₁ hx; set mx : ℝ := intervalMax K J x j
  have hmx_coe : (mx : EReal) = intervalMaxEReal K J x j :=
    coe_intervalMax hx_win.2.2.2.2 (intervalMaxEReal_ne_top hKker hJ hx j)
  have hmx_near : c - q / 8 < mx ∧ mx < c + q / 8 :=
    ⟨EReal.coe_lt_coe_iff.mp (hmx_coe ▸ hm_Ioo.1), EReal.coe_lt_coe_iff.mp (hmx_coe ▸ hm_Ioo.2)⟩
  have hx_top_of : ∀ s ∈ zqWindow K J y j, sumTranslates K J x s ≠ ⊤ := fun s hsW ↦ by
    rw [sumTranslates_apply]
    exact EReal.add_ne_top (hJ.ne_top_of_mem_Icc (hW01 hsW)) (pureSumTranslates_ne_top hKker x s)
  have hlow_zq : ∀ t ∈ zqSet K J y j q, ((mx - q : ℝ) : EReal) ≤ sumTranslates K J x t := by
    intro t ht; obtain ⟨htW, ht_ge⟩ := mem_zqSet_iff.mp ht
    have hge2 := (hbnd x hx hxy_η₂ t htW).2; rw [extSumTranslates_kernelExt] at hge2
    exact (EReal.coe_le_coe_iff.mpr (by linarith [hmx_near.2])).trans
      (ereal_sub_coe_le_of_le_add_coe (hx_top_of t htW) (ht_ge.trans (hge2 ht_ge)))
  have hout_le : ∀ s ∈ zqWindow K J y j, s ∉ zqSet K J y j q →
      sumTranslates K J x s ≤ ((c - 5 * q / 8 : ℝ) : EReal) := fun s hsW hsz ↦ by
    have hlt_y : sumTranslates K J y s < ((c - 3 * q / 4 : ℝ) : EReal) := by
      rw [mem_zqSet_iff, not_and] at hsz; exact lt_of_not_ge (hsz hsW)
    have hup := (hbnd x hx hxy_η₂ s hsW).1; rw [extSumTranslates_kernelExt] at hup
    refine hup.trans (max_le (EReal.coe_le_coe_iff.mpr (by linarith)) ?_)
    exact (add_le_add hlt_y.le le_rfl).trans
      (by rw [← EReal.coe_add]; exact EReal.coe_le_coe_iff.mpr (by linarith))
  have hsup_zq_gt : ((c - q / 2 : ℝ) : EReal) < sSup (sumTranslates K J x '' zqSet K J y j q) := by
    have hlt_W : ((c - q / 2 : ℝ) : EReal) < sSup (sumTranslates K J x '' zqWindow K J y j) := by
      rw [← hx_win.2.2.2.1, ← hmx_coe]; exact EReal.coe_lt_coe_iff.mpr (by linarith [hmx_near.1])
    obtain ⟨_, ⟨t₁, ht₁W, rfl⟩, ht₁_gt⟩ := lt_sSup_iff.mp hlt_W
    refine ht₁_gt.trans_le (le_sSup ⟨t₁, ?_, rfl⟩); by_contra hnot
    exact (ht₁_gt.trans_le (hout_le t₁ ht₁W hnot)).not_gt (EReal.coe_lt_coe_iff.mpr (by linarith))
  have hmax_eq : intervalMaxEReal K J x j = sSup (sumTranslates K J x '' zqSet K J y j q) := by
    rw [hx_win.2.2.2.1]
    refine le_antisymm (sSup_le ?_)
      (sSup_le_sSup (Set.image_mono (zqSet_subset_zqWindow _ _ _ _ _)))
    rintro _ ⟨s, hsW, rfl⟩; by_cases hsz : s ∈ zqSet K J y j q
    · exact le_sSup ⟨s, hsz, rfl⟩
    · exact (hout_le s hsW hsz).trans ((EReal.coe_le_coe_iff.mpr (by linarith)).trans hsup_zq_gt.le)
  have hreal_eq : intervalMax K J x j =
      sSup ((fun t ↦ (sumTranslates K J x t).toReal) '' zqSet K J y j q) := by
    let R : Set ℝ := (fun t ↦ (sumTranslates K J x t).toReal) '' zqSet K J y j q
    have hR_le : ∀ r ∈ R, r ≤ mx := by
      rintro _ ⟨t, ht, rfl⟩
      exact EReal.toReal_le_toReal (by rw [hmx_coe, hmax_eq]; exact le_sSup ⟨t, ht, rfl⟩)
        (ne_of_gt ((EReal.bot_lt_coe _).trans_le (hlow_zq t ht))) (EReal.coe_ne_top mx)
    refine le_antisymm (EReal.coe_le_coe_iff.mp ?_) (csSup_le (hne_zq.image _) hR_le)
    rw [hmx_coe, hmax_eq]; refine sSup_le ?_; rintro _ ⟨t, ht, rfl⟩
    rw [← EReal.coe_toReal (hx_top_of t (zqSet_subset_zqWindow _ _ _ _ _ ht))
      (ne_of_gt ((EReal.bot_lt_coe _).trans_le (hlow_zq t ht)))]
    exact EReal.coe_le_coe_iff.mpr (le_csSup ⟨mx, hR_le⟩ ⟨t, ht, rfl⟩)
  exact ⟨(zqSet_subset_zqWindow _ _ _ _ _).trans hx_win.1,
    (zqSet_subset_zqWindow _ _ _ _ _).trans hx_win.2.1,
    fun i t ht ↦ hle_δ.trans (hx_win.2.2.1 i t (zqSet_subset_zqWindow _ _ _ _ _ ht)),
    hmax_eq, hreal_eq, hx_win.2.2.2.2, hlow_zq⟩

/-- Limit maximizer set `Z_j(y) = ⋂_{q > 0} closure (Z_j(y, q))` from Remark 3.5(b) (`rem:usc`). -/
noncomputable def zLimitSet {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (y : Fin n → ℝ)
    (j : Fin (n + 1)) : Set ℝ := ⋂ (q : ℝ) (_ : 0 < q), closure (zqSet K J y j q)

/-- Unapplied unfolding equation for `zLimitSet`. -/
theorem zLimitSet_def {n : ℕ} :
    zLimitSet (n := n) = fun K J y j ↦ ⋂ (q : ℝ) (_ : 0 < q), closure (zqSet K J y j q) := by rfl

@[simp, grind =]
theorem mem_zLimitSet_iff {n : ℕ} {K : Fin n → ℝ → ℝ} {J : ℝ → EReal} {y : Fin n → ℝ}
    {j : Fin (n + 1)} {t : ℝ} :
    t ∈ zLimitSet K J y j ↔ ∀ q > (0 : ℝ), t ∈ closure (zqSet K J y j q) := by
  rw [zLimitSet_def]; simp

/-- `zLimitSet K J y j` is contained in `zqWindow K J y j`. -/
theorem zLimitSet_subset_zqWindow {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (y : Fin n → ℝ)
    (j : Fin (n + 1)) : zLimitSet K J y j ⊆ zqWindow K J y j := fun _ ht ↦
  closure_minimal (zqSet_subset_zqWindow K J y j 1) (isClosed_zqWindow K J y j)
    ((mem_zLimitSet_iff.mp ht) 1 zero_lt_one)

/-- `zLimitSet K J y j` is closed in `ℝ`. -/
theorem isClosed_zLimitSet {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (y : Fin n → ℝ)
    (j : Fin (n + 1)) : IsClosed (zLimitSet K J y j) := by
  rw [zLimitSet_def]; exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure

/-- `zLimitSet K J y j` is compact in `ℝ` (Remark 3.5(b)). -/
theorem isCompact_zLimitSet {n : ℕ} (K : Fin n → ℝ → ℝ) (J : ℝ → EReal) (y : Fin n → ℝ)
    (j : Fin (n + 1)) : IsCompact (zLimitSet K J y j) :=
  (isCompact_zqWindow K J y j).of_isClosed_subset (isClosed_zLimitSet K J y j)
    (zLimitSet_subset_zqWindow K J y j)

/-- For `y ∈ closedSimplex n` with `m_j(y) ≠ -∞`, `zLimitSet K J y j` is nonempty (Remark 3.5). -/
theorem zLimitSet_nonempty {n : ℕ} {K : Fin n → ℝ → ℝ} (hK : ∀ i, IsSingularKernel (K i))
    {J : ℝ → EReal} (hJ : IsFieldFunction n J) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n)
    {j : Fin (n + 1)} (hm : intervalMaxEReal K J y j ≠ ⊥) : (zLimitSet K J y j).Nonempty := by
  let ι := {q : ℝ // 0 < q}
  have : Nonempty ι := ⟨⟨1, zero_lt_one⟩⟩
  let C : ι → Set ℝ := fun q ↦ closure (zqSet K J y j q.1)
  have hdir : Directed (· ⊇ ·) C := fun q₁ q₂ ↦ ⟨⟨min q₁.1 q₂.1, lt_min q₁.2 q₂.2⟩,
    closure_mono (zqSet_mono K J y j (min_le_left _ _)),
    closure_mono (zqSet_mono K J y j (min_le_right _ _))⟩
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir
    (fun q ↦ (zqSet_spec hK hJ hy hm q.2).2.1.closure)
    (fun q ↦ (isCompact_zqWindow K J y j).of_isClosed_subset isClosed_closure
      (closure_minimal (zqSet_subset_zqWindow K J y j q.1) (isClosed_zqWindow K J y j)))
    (fun _ ↦ isClosed_closure)
  exact ⟨t, mem_zLimitSet_iff.mpr fun q hq ↦ Set.mem_iInter.mp ht ⟨q, hq⟩⟩

private lemma upperSemicontinuousOn_sumTranslates {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsKernelFunction (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJ_usc : UpperSemicontinuousOn J (Set.Icc 0 1)) {y : Fin n → ℝ}
    (hy : y ∈ closedSimplex n) : UpperSemicontinuousOn (sumTranslates K J y) (Set.Icc 0 1) := by
  rw [upperSemicontinuousOn_iff]; intro t ht01 b hb
  obtain ⟨MJ, hMJ⟩ := hJ.exists_upperBound
  have hcont : ContinuousOn (fun s ↦ pureSumTranslates K y s) (Set.Icc 0 1) :=
    (continuousOn_pureSumTranslates hK).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun s hs ↦ ⟨hy, hs⟩)
  by_cases hb_top : b = ⊤
  · subst hb_top; filter_upwards [self_mem_nhdsWithin] with s hs01
    rw [sumTranslates_apply, lt_top_iff_ne_top]
    exact EReal.add_ne_top (hJ.ne_top_of_mem_Icc hs01) (pureSumTranslates_ne_top hK y s)
  · set β : ℝ := b.toReal
    have hβ_coe : (β : EReal) = b := EReal.coe_toReal hb_top (ne_of_gt (bot_le.trans_lt hb))
    have add_lt : ∀ {s u v : ℝ}, J s ≤ (u : EReal) → pureSumTranslates K y s ≤ (v : EReal) →
        u + v < β → sumTranslates K J y s < b := fun hx hz hlt ↦ by
      rw [sumTranslates_apply, ← hβ_coe]
      exact (add_le_add hx hz).trans_lt
        (by rw [← EReal.coe_add]; exact EReal.coe_lt_coe_iff.mpr hlt)
    by_cases hp_bot : pureSumTranslates K y t = ⊥
    · have hev := (hcont t ht01).eventually (Iio_mem_nhds
        (by change pureSumTranslates K y t < _; rw [hp_bot]; exact EReal.bot_lt_coe (β - MJ - 1)))
      filter_upwards [hev, self_mem_nhdsWithin] with s hs_lt hs01
      exact add_lt (hMJ s hs01) hs_lt.le (by linarith)
    · set pt : ℝ := (pureSumTranslates K y t).toReal
      have hpt_coe := EReal.coe_toReal (pureSumTranslates_ne_top hK y t) hp_bot
      by_cases hJt_bot : J t = ⊥
      · have hevJ := hJ_usc t ht01 ((β - pt - 1 : ℝ) : EReal)
          (by change J t < _; rw [hJt_bot]; exact EReal.bot_lt_coe _)
        have hevp := (hcont t ht01).eventually (Iio_mem_nhds (by
          change pureSumTranslates K y t < _; rw [← hpt_coe]
          exact EReal.coe_lt_coe_iff.mpr (by linarith : pt < pt + 1 / 2)))
        filter_upwards [hevJ, hevp] with s hsJ hsp; exact add_lt hsJ.le hsp.le (by linarith)
      · set jt : ℝ := (J t).toReal
        have hjt_coe : (jt : EReal) = J t := EReal.coe_toReal (hJ.ne_top_of_mem_Icc ht01) hJt_bot
        have hsum_lt : jt + pt < β := EReal.coe_lt_coe_iff.mp
          (by rwa [sumTranslates_apply, ← hjt_coe, ← hpt_coe, ← hβ_coe, ← EReal.coe_add] at hb)
        let d : ℝ := (β - (jt + pt)) / 3
        have hevJ := hJ_usc t ht01 ((jt + d : ℝ) : EReal) (by
          change J t < _; rw [← hjt_coe]; exact EReal.coe_lt_coe_iff.mpr (by dsimp [d]; linarith))
        have hevp := (hcont t ht01).eventually (Iio_mem_nhds (by
          change pureSumTranslates K y t < _; rw [← hpt_coe]
          exact EReal.coe_lt_coe_iff.mpr (by dsimp [d]; linarith : pt < pt + d)))
        filter_upwards [hevJ, hevp] with s hsJ hsp
        exact add_lt hsJ.le hsp.le (by dsimp [d]; linarith)

/-- Remark 3.5(a) (`rem:usc`): if `J` is upper semicontinuous on `[0, 1]`, then `zqSet K J y j q`
is closed (and hence compact). -/
theorem isClosed_zqSet_of_upperSemicontinuousOn {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJ_usc : UpperSemicontinuousOn J (Set.Icc 0 1)) {y : Fin n → ℝ}
    (hy : y ∈ closedSimplex n) {j : Fin (n + 1)} (hm : intervalMaxEReal K J y j ≠ ⊥)
    (q : ℝ) : IsClosed (zqSet K J y j q) := by
  have husc := (upperSemicontinuousOn_sumTranslates (fun i ↦ (hK i).isKernelFunction)
    hJ hJ_usc hy).mono (zqWindow_subset_Icc hK hJ hy hm)
  rw [← closure_subset_iff_isClosed]; intro t ht
  have htW := closure_minimal (zqSet_subset_zqWindow K J y j q) (isClosed_zqWindow K J y j) ht
  refine mem_zqSet_iff.mpr ⟨htW, by_contra fun hlt ↦ ?_⟩
  obtain ⟨U, hU_mem, hU_sub⟩ :=
    eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (husc t htW _ (lt_of_not_ge hlt)))
  obtain ⟨s, hsU, hszq⟩ := mem_closure_iff.mp ht U hU_sub.1 hU_sub.2
  exact (hU_mem s hsU (mem_zqSet_iff.mp hszq).1).not_ge (mem_zqSet_iff.mp hszq).2

/-- Remark 3.5(b) (`rem:usc`): when `J` is upper semicontinuous on `[0, 1]`,
`zLimitSet K J y j = ⋂_{q > 0} zqSet K J y j q`. -/
theorem zLimitSet_eq_iInter_of_upperSemicontinuousOn {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJ_usc : UpperSemicontinuousOn J (Set.Icc 0 1)) {y : Fin n → ℝ}
    (hy : y ∈ closedSimplex n) {j : Fin (n + 1)} (hm : intervalMaxEReal K J y j ≠ ⊥) :
    zLimitSet K J y j = ⋂ (q : ℝ) (_ : 0 < q), zqSet K J y j q := by
  rw [zLimitSet_def]; exact Set.iInter_congr fun q ↦ Set.iInter_congr fun _ ↦
    (isClosed_zqSet_of_upperSemicontinuousOn hK hJ hJ_usc hy hm q).closure_eq

/-- Remark 3.5(c) (`rem:usc`): when `J` is upper semicontinuous on `[0, 1]`, every
`t ∈ zLimitSet K J y j` attains `sumTranslates K J y t = intervalMaxEReal K J y j`. -/
theorem sumTranslates_eq_intervalMaxEReal_of_mem_zLimitSet {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    (hJ_usc : UpperSemicontinuousOn J (Set.Icc 0 1)) {y : Fin n → ℝ}
    (hy : y ∈ closedSimplex n) {j : Fin (n + 1)} (hm : intervalMaxEReal K J y j ≠ ⊥)
    {t : ℝ} (ht : t ∈ zLimitSet K J y j) : sumTranslates K J y t = intervalMaxEReal K J y j := by
  have hKker : ∀ i, IsKernelFunction (K i) := fun i ↦ (hK i).isKernelFunction
  rw [zLimitSet_eq_iInter_of_upperSemicontinuousOn hK hJ hJ_usc hy hm] at ht
  have hmem_all : ∀ q > (0 : ℝ), t ∈ zqSet K J y j q := fun q hq ↦
    Set.mem_iInter.mp (Set.mem_iInter.mp ht q) hq
  have ht_node := (zqSet_spec hK hJ hy hm zero_lt_one).1 (hmem_all 1 zero_lt_one)
  have hle : sumTranslates K J y t ≤ intervalMaxEReal K J y j := by
    rw [intervalMaxEReal_apply]; exact le_sSup ⟨t, ht_node, rfl⟩
  refine le_antisymm hle ?_; rw [← coe_intervalMax hm (intervalMaxEReal_ne_top hKker hJ hy j)]
  by_contra hlt; set st : ℝ := (sumTranslates K J y t).toReal
  have hst_coe : (st : EReal) = sumTranslates K J y t := EReal.coe_toReal
    (ne_top_of_le_ne_top (intervalMaxEReal_ne_top hKker hJ hy j) hle)
    (ne_of_gt ((EReal.bot_lt_coe _).trans_le (mem_zqSet_iff.mp (hmem_all 1 zero_lt_one)).2))
  have hst_lt : st < intervalMax K J y j := EReal.coe_lt_coe_iff.mp (hst_coe ▸ lt_of_not_ge hlt)
  let q : ℝ := (intervalMax K J y j - st) / 2
  have hge := (mem_zqSet_iff.mp (hmem_all q (by dsimp [q]; linarith))).2; rw [← hst_coe] at hge
  have hge_real := EReal.coe_le_coe_iff.mp hge; dsimp only [q] at hge_real; linarith

/-! ### Section 4: Openness and path-connectedness of `Y` and properness of `Φ` -/

private lemma mem_relIntIcc_nodeInterval_iff_lt {n : ℕ} {y : Fin n → ℝ}
    (hy : y ∈ openSimplex n) {j : Fin (n + 1)} {t : ℝ} :
    t ∈ relIntIcc (nodeInterval y j) ↔ t ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ i : Fin n, i.1 < j.1 → y i < t) ∧ (∀ i : Fin n, j.1 ≤ i.1 → t < y i) := by
  obtain ⟨hy_Ioo, hy_sm⟩ := mem_openSimplex_iff.mp hy
  have hyc := openSimplex_subset_closedSimplex n hy
  rw [relIntIcc_nodeInterval_eq hy j, Set.mem_ofPred_eq, mem_nodeInterval_iff]; constructor
  · rintro ⟨⟨hge, hle⟩, hleft, hright⟩
    refine ⟨nodeInterval_subset_Icc hyc j (mem_nodeInterval_iff.mpr ⟨hge, hle⟩),
      fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · let i₀ : Fin n := ⟨j.1 - 1, by omega⟩
      rw [show j.castSucc = i₀.castSucc.succ from Fin.ext (by simp [i₀]; omega),
        extNode_succ_castSucc] at hleft
      exact (hy_sm.monotone (Fin.mk_le_mk.mpr (by omega))).trans_lt (hleft (hy_Ioo i₀).1)
    · let i₁ : Fin n := ⟨j.1, by omega⟩
      rw [show j.succ = i₁.castSucc.succ from Fin.ext (by simp [i₁]),
        extNode_succ_castSucc] at hright
      exact (hright (hy_Ioo i₁).2).trans_le (hy_sm.monotone (Fin.mk_le_mk.mpr hi))
  · rintro ⟨ht01, hlt_left, hlt_right⟩
    have hcs : extNode y j.castSucc ≤ t ∧
        (0 < extNode y j.castSucc → extNode y j.castSucc < t) := by
      by_cases hj0 : j.1 = 0
      · rw [show j.castSucc = 0 from Fin.ext hj0, extNode_zero]
        exact ⟨ht01.1, fun h ↦ absurd h (lt_irrefl 0)⟩
      · let i₀ : Fin n := ⟨j.1 - 1, by omega⟩
        rw [show j.castSucc = i₀.castSucc.succ from Fin.ext (by simp [i₀]; omega),
          extNode_succ_castSucc]
        have h := hlt_left i₀ (by dsimp [i₀]; omega); exact ⟨h.le, fun _ ↦ h⟩
    have hsc : t ≤ extNode y j.succ ∧ (extNode y j.succ < 1 → t < extNode y j.succ) := by
      by_cases hjn : j.1 = n
      · rw [show j.succ = Fin.last (n + 1) from Fin.ext (by simp [hjn]), extNode_last]
        exact ⟨ht01.2, fun h ↦ absurd h (lt_irrefl 1)⟩
      · let i₁ : Fin n := ⟨j.1, by omega⟩
        rw [show j.succ = i₁.castSucc.succ from Fin.ext (by simp [i₁]), extNode_succ_castSucc]
        have h := hlt_right i₁ (le_refl j.1); exact ⟨h.le, fun _ ↦ h⟩
    exact ⟨⟨hcs.1, hsc.1⟩, hcs.2, hsc.2⟩

/-- Proposition 4.1 (`prop:Yconn`, openness): for any `X ⊆ ℝ`, `regularitySetOfSet n X` is open
in `Fin n → ℝ`. -/
theorem isOpen_regularitySetOfSet (n : ℕ) (X : Set ℝ) : IsOpen (regularitySetOfSet n X) := by
  have heq : regularitySetOfSet n X = openSimplex n ∩
      ⋂ j : Fin (n + 1), ⋃ (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1 \ X),
        (⋂ (i : Fin n) (_ : i.1 < j.1), {y : Fin n → ℝ | y i < t}) ∩
          ⋂ (i : Fin n) (_ : j.1 ≤ i.1), {y : Fin n → ℝ | t < y i} := by
    ext y; simp only [mem_regularitySetOfSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_iUnion, Set.mem_sdiff, Set.mem_ofPred_eq]
    refine and_congr_right fun hy ↦ forall_congr' fun j ↦ ?_
    rw [Set.not_subset]
    exact ⟨fun ⟨t, ht_rel, htX⟩ ↦
        let ⟨ht01, hl, hr⟩ := (mem_relIntIcc_nodeInterval_iff_lt hy).mp ht_rel
        ⟨t, ⟨ht01, htX⟩, hl, hr⟩,
      fun ⟨t, ⟨ht01, htX⟩, hl, hr⟩ ↦
        ⟨t, (mem_relIntIcc_nodeInterval_iff_lt hy).mpr ⟨ht01, hl, hr⟩, htX⟩⟩
  rw [heq]
  refine (isOpen_openSimplex n).inter (isOpen_iInter_of_finite fun j ↦ isOpen_biUnion fun t _ ↦ ?_)
  exact (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (continuous_apply i) continuous_const).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt continuous_const (continuous_apply i))

private lemma joinedIn_regularitySetOfSet_eq_zero {n : ℕ} {X : Set ℝ}
    (ih : ∀ (X' : Set ℝ), ∀ u ∈ regularitySetOfSet n X', ∀ v ∈ regularitySetOfSet n X',
      JoinedIn (regularitySetOfSet n X') u v)
    {x y : Fin (n + 1) → ℝ} (hx : x ∈ regularitySetOfSet (n + 1) X)
    (hy : y ∈ regularitySetOfSet (n + 1) X) (hxy0 : x 0 = y 0) :
    JoinedIn (regularitySetOfSet (n + 1) X) x y := by
  set a : ℝ := x 0
  have hx_os := (mem_regularitySetOfSet_iff.mp hx).1
  have ha_Ioo : a ∈ Set.Ioo (0 : ℝ) 1 := (mem_openSimplex_iff.mp hx_os).1 0
  have h1a : 0 < 1 - a := sub_pos.mpr ha_Ioo.2
  let α : ℝ → ℝ := fun s ↦ a + (1 - a) * s
  let lift : (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun w ↦ Fin.cons a (fun i ↦ α (w i))
  let X' : Set ℝ := insert 0 (α ⁻¹' X)
  have hlift_cont : Continuous lift := by
    rw [continuous_pi_iff]; intro r; rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩
    · change Continuous fun _ : Fin n → ℝ ↦ a; exact continuous_const
    · change Continuous fun w : Fin n → ℝ ↦ a + (1 - a) * w i
      exact continuous_const.add (continuous_const.mul (continuous_apply i))
  have hlift_os : ∀ {w : Fin n → ℝ}, w ∈ openSimplex n → lift w ∈ openSimplex (n + 1) := by
    intro w hw; obtain ⟨hw_Ioo, hw_sm⟩ := mem_openSimplex_iff.mp hw
    refine mem_openSimplex_iff.mpr ⟨fun r ↦ ?_, fun r₁ r₂ hr ↦ ?_⟩
    · rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩
      · simpa [lift] using ha_Ioo
      · simp only [lift, Fin.cons_succ, α]
        exact ⟨by nlinarith [ha_Ioo.1, h1a, (hw_Ioo i).1], by nlinarith [h1a, (hw_Ioo i).2]⟩
    · rcases Fin.eq_zero_or_eq_succ r₁ with rfl | ⟨i₁, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ r₂ with rfl | ⟨i₂, rfl⟩
      · exact absurd hr (lt_irrefl 0)
      · simp only [lift, Fin.cons_zero, Fin.cons_succ, α]; nlinarith [h1a, (hw_Ioo i₂).1]
      · exact absurd hr (Nat.not_lt_zero _)
      · simp only [lift, Fin.cons_succ, α]; nlinarith [h1a, hw_sm (Fin.succ_lt_succ_iff.mp hr)]
  have hsub_iff : ∀ {w : Fin n → ℝ} (hw : w ∈ openSimplex n) (k : Fin (n + 1)),
      relIntIcc (nodeInterval w k) ⊆ X' ↔ relIntIcc (nodeInterval (lift w) k.succ) ⊆ X := by
    intro w hw k; constructor
    · intro hsub t ht
      obtain ⟨ht01, hl, hr⟩ := (mem_relIntIcc_nodeInterval_iff_lt (hlift_os hw)).mp ht
      let s : ℝ := (t - a) / (1 - a)
      have hs_pos : 0 < s := div_pos (sub_pos.mpr (hl 0 (by simp))) h1a
      have hs_le1 : s ≤ 1 := (div_le_one h1a).mpr (by linarith [ht01.2])
      have hαs : α s = t := by dsimp [α, s]; rw [mul_div_cancel₀ _ h1a.ne']; ring
      have hs_rel : s ∈ relIntIcc (nodeInterval w k) :=
        (mem_relIntIcc_nodeInterval_iff_lt hw).mpr ⟨⟨hs_pos.le, hs_le1⟩,
          fun i hi ↦ by
            have := hl i.succ (by simp [hi])
            simp only [lift, Fin.cons_succ, ← hαs, α] at this; nlinarith,
          fun i hi ↦ by
            have := hr i.succ (by simp [hi])
            simp only [lift, Fin.cons_succ, ← hαs, α] at this; nlinarith⟩
      rcases Set.mem_insert_iff.mp (hsub hs_rel) with hs0 | hsX
      · exact absurd hs0 hs_pos.ne'
      · simpa [hαs] using hsX
    · intro hsub s hs
      obtain ⟨hs01, hl, hr⟩ := (mem_relIntIcc_nodeInterval_iff_lt hw).mp hs
      by_cases hs0 : s = 0; · exact Set.mem_insert_iff.mpr (Or.inl hs0)
      have hs_pos : 0 < s := lt_of_le_of_ne hs01.1 (Ne.symm hs0)
      refine Set.mem_insert_iff.mpr (Or.inr (hsub ?_))
      refine (mem_relIntIcc_nodeInterval_iff_lt (hlift_os hw)).mpr
        ⟨⟨by dsimp [α]; nlinarith [ha_Ioo.1], by dsimp [α]; nlinarith [hs01.2]⟩,
          fun r hrk ↦ ?_, fun r hrk ↦ ?_⟩
      · rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩
        · simp only [lift, Fin.cons_zero, α]; nlinarith
        · simp only [lift, Fin.cons_succ, α]; nlinarith [hl i (by simpa using hrk)]
      · rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩
        · simp at hrk
        · simp only [lift, Fin.cons_succ, α]; nlinarith [hr i (by simpa using hrk)]
  have hlift_mem : ∀ {w : Fin n → ℝ}, w ∈ regularitySetOfSet n X' →
      lift w ∈ regularitySetOfSet (n + 1) X := fun {w} hw ↦ by
    obtain ⟨hw_os, hw_ns⟩ := mem_regularitySetOfSet_iff.mp hw
    refine mem_regularitySetOfSet_iff.mpr ⟨hlift_os hw_os, fun j ↦ ?_⟩
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · intro hsub; refine (mem_regularitySetOfSet_iff.mp hx).2 0 fun t ht ↦ hsub ?_
      obtain ⟨ht01, _, hr⟩ := (mem_relIntIcc_nodeInterval_iff_lt hx_os).mp ht
      refine (mem_relIntIcc_nodeInterval_iff_lt (hlift_os hw_os)).mpr
        ⟨ht01, fun _ h ↦ by simp at h, fun r _ ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩
      · simpa [lift] using hr 0 (by simp)
      · simp only [lift, Fin.cons_succ, α]
        nlinarith [hr 0 (by simp), ((mem_openSimplex_iff.mp hw_os).1 i).1]
    · exact mt (hsub_iff hw_os k).mpr (hw_ns k)
  let proj : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := fun z i ↦ (z i.succ - a) / (1 - a)
  have hproj_mem : ∀ {z : Fin (n + 1) → ℝ}, z ∈ regularitySetOfSet (n + 1) X → z 0 = a →
      proj z ∈ regularitySetOfSet n X' ∧ lift (proj z) = z := fun {z} hz hz0 ↦ by
    obtain ⟨hz_os, hz_ns⟩ := mem_regularitySetOfSet_iff.mp hz
    obtain ⟨hz_Ioo, hz_sm⟩ := mem_openSimplex_iff.mp hz_os
    have hlp : lift (proj z) = z := by
      ext r; rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩; · exact hz0.symm
      simp only [lift, Fin.cons_succ, α, proj]; rw [mul_div_cancel₀ _ h1a.ne']; ring
    have hp_os : proj z ∈ openSimplex n := mem_openSimplex_iff.mpr
      ⟨fun i ↦ ⟨div_pos (sub_pos.mpr (hz0 ▸ hz_sm (Fin.succ_pos i))) h1a,
          (div_lt_one h1a).mpr (by linarith [(hz_Ioo i.succ).2])⟩,
        fun i₁ i₂ hi ↦ div_lt_div_of_pos_right
          (sub_lt_sub_right (hz_sm (Fin.succ_lt_succ_iff.mpr hi)) a) h1a⟩
    exact ⟨mem_regularitySetOfSet_iff.mpr ⟨hp_os, fun k hk ↦
      hz_ns k.succ (hlp ▸ (hsub_iff hp_os k).mp hk)⟩, hlp⟩
  obtain ⟨hx_p, hxl⟩ := hproj_mem hx rfl; obtain ⟨hy_p, hyl⟩ := hproj_mem hy hxy0.symm
  have hj := ((ih X' (proj x) hx_p (proj y) hy_p).map hlift_cont.continuousOn).mono
    (by rintro _ ⟨w, hw, rfl⟩; exact hlift_mem hw)
  rwa [hxl, hyl] at hj

/-- Proposition 4.1 (`prop:Yconn`, pathwise connectedness): for any `X ⊆ ℝ`, any two points of
`regularitySetOfSet n X` can be joined by a continuous path inside `regularitySetOfSet n X`. -/
theorem joinedIn_regularitySetOfSet (n : ℕ) (X : Set ℝ) :
    ∀ x ∈ regularitySetOfSet n X, ∀ y ∈ regularitySetOfSet n X,
      JoinedIn (regularitySetOfSet n X) x y := by
  induction n generalizing X with
  | zero => intro x hx y _; exact Subsingleton.elim x y ▸ JoinedIn.refl hx
  | succ n ih =>
    have step_le : ∀ {u v : Fin (n + 1) → ℝ}, u ∈ regularitySetOfSet (n + 1) X →
        v ∈ regularitySetOfSet (n + 1) X → u 0 ≤ v 0 →
        JoinedIn (regularitySetOfSet (n + 1) X) u v := fun {u v} hu hv huv ↦ by
      obtain ⟨hu_os, hu_ns⟩ := mem_regularitySetOfSet_iff.mp hu
      obtain ⟨hv_os, hv_ns⟩ := mem_regularitySetOfSet_iff.mp hv
      obtain ⟨hu_Ioo, _⟩ := mem_openSimplex_iff.mp hu_os
      obtain ⟨hv_Ioo, hv_sm⟩ := mem_openSimplex_iff.mp hv_os
      let γ : ℝ → Fin (n + 1) → ℝ := fun s ↦ Fin.cons ((1 - s) * u 0 + s * v 0) (fun i ↦ v i.succ)
      have hγ_cont : Continuous γ := by
        rw [continuous_pi_iff]; intro r; rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩
        · change Continuous fun s : ℝ ↦ (1 - s) * u 0 + s * v 0
          exact ((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const)
        · change Continuous fun _ : ℝ ↦ v i.succ; exact continuous_const
      have hγ_mem : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → γ s ∈ regularitySetOfSet (n + 1) X := by
        intro s hs
        have hs_val : u 0 ≤ γ s 0 ∧ γ s 0 ≤ v 0 := by
          simp only [γ, Fin.cons_zero]; exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
        have hγ_os : γ s ∈ openSimplex (n + 1) := by
          refine mem_openSimplex_iff.mpr ⟨fun r ↦ ?_, fun r₁ r₂ hr ↦ ?_⟩
          · rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩
            · exact ⟨(hu_Ioo 0).1.trans_le hs_val.1, hs_val.2.trans_lt (hv_Ioo 0).2⟩
            · exact hv_Ioo i.succ
          · rcases Fin.eq_zero_or_eq_succ r₁ with rfl | ⟨i₁, rfl⟩ <;>
              rcases Fin.eq_zero_or_eq_succ r₂ with rfl | ⟨i₂, rfl⟩
            · exact absurd hr (lt_irrefl 0)
            · exact hs_val.2.trans_lt (hv_sm (Fin.succ_pos i₂))
            · exact absurd hr (Nat.not_lt_zero _)
            · exact hv_sm hr
        refine mem_regularitySetOfSet_iff.mpr ⟨hγ_os, fun j ↦ ?_⟩
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
        · intro hsub; refine hu_ns 0 fun t ht ↦ hsub ?_
          obtain ⟨ht01, _, hr⟩ := (mem_relIntIcc_nodeInterval_iff_lt hu_os).mp ht
          refine (mem_relIntIcc_nodeInterval_iff_lt hγ_os).mpr
            ⟨ht01, fun _ h ↦ by simp at h, fun r _ ↦ ?_⟩
          have htu : t < u 0 := hr 0 (by simp)
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩
          · exact htu.trans_le hs_val.1
          · exact lt_trans ((htu.trans_le hs_val.1).trans_le hs_val.2) (hv_sm (Fin.succ_pos i))
        · intro hsub; refine hv_ns k.succ fun t ht ↦ hsub ?_
          obtain ⟨ht01, hl, hr⟩ := (mem_relIntIcc_nodeInterval_iff_lt hv_os).mp ht
          refine (mem_relIntIcc_nodeInterval_iff_lt hγ_os).mpr
            ⟨ht01, fun r hrk ↦ ?_, fun r hrk ↦ ?_⟩
          · rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩
            · exact hs_val.2.trans_lt (hl 0 (by simp))
            · exact hl i.succ hrk
          · rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩
            · simp at hrk
            · exact hr i.succ hrk
      have hγ1 : γ 1 = v := by
        ext r; rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩ <;> simp [γ]
      have h1 := joinedIn_regularitySetOfSet_eq_zero ih hu (hγ_mem ⟨le_rfl, zero_le_one⟩)
        (by simp [γ])
      exact h1.trans (JoinedIn.ofLine hγ_cont.continuousOn rfl hγ1
        (by rintro _ ⟨s, hs, rfl⟩; exact hγ_mem hs))
    intro x hx y hy; rcases le_total (x 0) (y 0) with hle | hge
    · exact step_le hx hy hle
    · exact (step_le hy hx hge).symm

/-- Proposition 4.1 (`prop:Yconn`): when nonempty, `regularitySetOfSet n X` is path-connected. -/
theorem isPathConnected_regularitySetOfSet {n : ℕ} {X : Set ℝ}
    (hne : (regularitySetOfSet n X).Nonempty) : IsPathConnected (regularitySetOfSet n X) :=
  isPathConnected_iff.mpr ⟨hne, joinedIn_regularitySetOfSet n X⟩

/-- Proposition 4.1 (`prop:Yconn`): for singular kernels `K_i` and any `J`, `regularitySet K J` is
open in `Fin n → ℝ`. -/
theorem isOpen_regularitySet {n : ℕ} {K : Fin n → ℝ → ℝ} (hK : ∀ i, IsSingularKernel (K i))
    (J : ℝ → EReal) : IsOpen (regularitySet K J) := by
  rw [regularitySet_eq_regularitySetOfSet hK J]; exact isOpen_regularitySetOfSet n _

/-- Proposition 4.1 (`prop:Yconn`): for singular kernels `K_i` and any `n`-field function `J`,
`regularitySet K J` is path-connected (and nonempty). -/
theorem isPathConnected_regularitySet {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J) :
    IsPathConnected (regularitySet K J) := by
  have hne := regularitySet_nonempty (K := K) hJ
  rw [regularitySet_eq_regularitySetOfSet hK J] at hne ⊢
  exact isPathConnected_regularitySetOfSet hne

private lemma exists_intervalMaxEReal_eq_bot_of_notMem_regularitySet {n : ℕ}
    {K : Fin n → ℝ → ℝ} (hK : ∀ i, IsSingularKernel (K i)) (J : ℝ → EReal)
    {y : Fin n → ℝ} (hy_cs : y ∈ closedSimplex n) (hy_not : y ∉ regularitySet K J) :
    ∃ i : Fin (n + 1), intervalMaxEReal K J y i = ⊥ := by
  by_cases hy_os : y ∈ openSimplex n
  · rw [mem_regularitySet_iff, not_and] at hy_not
    have hnot := hy_not hy_os; push Not at hnot; exact hnot
  · have hnsm : ¬ StrictMono (extNode y) := fun hsm ↦ hy_os <| mem_openSimplex_iff.mpr
      ⟨fun r ↦ ⟨by simpa using hsm (Fin.succ_pos r.castSucc),
          by simpa using hsm (Fin.castSucc_lt_last r.succ)⟩,
        fun r₁ r₂ hr ↦ by
          simpa using hsm (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hr))⟩
    rw [Fin.strictMono_iff_lt_succ] at hnsm; push Not at hnsm; obtain ⟨j, hle⟩ := hnsm
    have heq : extNode y j.castSucc = extNode y j.succ :=
      le_antisymm (monotone_extNode hy_cs (Fin.castSucc_le_succ j)) hle
    have hex_node : ∃ r : Fin n, extNode y j.castSucc = y r := by
      by_cases hj0 : j.1 = 0
      · have hn0 : 0 < n := by
          by_contra hc
          rw [show j.castSucc = 0 from Fin.ext hj0,
            show j.succ = Fin.last (n + 1) from Fin.ext (by simp [hj0]; omega),
            extNode_zero, extNode_last] at heq; norm_num at heq
        refine ⟨⟨0, hn0⟩, heq.trans ?_⟩
        rw [show j.succ = (⟨0, hn0⟩ : Fin n).castSucc.succ from Fin.ext (by simp [hj0]),
          extNode_succ_castSucc]
      · refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
        rw [show j.castSucc = (⟨j.1 - 1, by omega⟩ : Fin n).castSucc.succ from
          Fin.ext (by simp; omega), extNode_succ_castSucc]
    obtain ⟨r, hr⟩ := hex_node; refine ⟨j, ?_⟩
    rw [intervalMaxEReal_apply, sSup_eq_bot]; rintro _ ⟨t, ht, rfl⟩
    rw [mem_nodeInterval_iff, hr, ← heq, hr] at ht
    rw [le_antisymm ht.2 ht.1, sumTranslates_apply, EReal.add_eq_bot_iff]; right
    rw [pureSumTranslates_apply, ereal_sum_eq_bot_iff']
    exact ⟨r, Finset.mem_univ r, by simpa using (hK r).kernelExt_zero⟩

/-- Proposition 4.2 (`prop:proper`, boundary blow-up): for singular kernels `K_i` and any
`n`-field function `J`, `‖diffFun K J x‖ → ∞` as `x → y` within `regularitySet K J` for every
boundary point `y ∈ frontier (regularitySet K J)`. -/
theorem tendsto_norm_diffFun_frontier {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J)
    {y : Fin n → ℝ} (hy : y ∈ frontier (regularitySet K J)) :
    Filter.Tendsto (fun x ↦ ‖diffFun K J x‖) (𝓝[regularitySet K J] y) Filter.atTop := by
  have hKker : ∀ k, IsKernelFunction (K k) := fun k ↦ (hK k).isKernelFunction
  have hsub_cs : regularitySet K J ⊆ closedSimplex n :=
    fun z hz ↦ openSimplex_subset_closedSimplex n (mem_regularitySet_iff.mp hz).1
  have hy_cs : y ∈ closedSimplex n := closure_minimal hsub_cs (isClosed_closedSimplex n) hy.1
  have hy_not : y ∉ regularitySet K J := by
    have hint := hy.2; rwa [(isOpen_regularitySet hK J).interior_eq] at hint
  obtain ⟨i₀, hi₀⟩ := exists_intervalMaxEReal_eq_bot_of_notMem_regularitySet hK J hy_cs hy_not
  obtain ⟨j₀, hj₀⟩ := exists_intervalMaxEReal_ne_bot K hJ hy_cs
  have hex_adj : ∃ ℓ : Fin n,
      (intervalMaxEReal K J y ℓ.castSucc = ⊥ ∧ intervalMaxEReal K J y ℓ.succ ≠ ⊥) ∨
        (intervalMaxEReal K J y ℓ.succ = ⊥ ∧ intervalMaxEReal K J y ℓ.castSucc ≠ ⊥) := by
    by_contra hno
    have hiff : ∀ ℓ : Fin n,
        (intervalMaxEReal K J y ℓ.castSucc = ⊥) ↔ (intervalMaxEReal K J y ℓ.succ = ⊥) := by
      intro ℓ; constructor <;> intro h1 <;> by_contra h2
      · exact hno ⟨ℓ, Or.inl ⟨h1, h2⟩⟩
      · exact hno ⟨ℓ, Or.inr ⟨h1, h2⟩⟩
    have hall : ∀ k : ℕ, ∀ hk : k < n + 1,
        (intervalMaxEReal K J y ⟨k, hk⟩ = ⊥) ↔ (intervalMaxEReal K J y 0 = ⊥) := by
      intro k; induction k with
      | zero => intro _; exact Iff.rfl
      | succ k ih =>
        intro hk; let ℓ : Fin n := ⟨k, by omega⟩
        rw [show (⟨k + 1, hk⟩ : Fin (n + 1)) = ℓ.succ from rfl, ← hiff ℓ,
          ← show (⟨k, by omega⟩ : Fin (n + 1)) = ℓ.castSucc from rfl, ih (by omega)]
    exact hj₀ ((hall j₀.1 j₀.2).mpr ((hall i₀.1 i₀.2).mp hi₀))
  have adj_blowup : ∀ (p q : Fin (n + 1)), intervalMaxEReal K J y p = ⊥ →
      intervalMaxEReal K J y q ≠ ⊥ → ∀ R : ℝ, ∀ᶠ x in 𝓝[regularitySet K J] y,
        R ≤ intervalMax K J x q - intervalMax K J x p := fun p q hp hq R ↦ by
    set c : ℝ := intervalMax K J y q
    have hc : (c : EReal) = intervalMaxEReal K J y q :=
      coe_intervalMax hq (intervalMaxEReal_ne_top hKker hJ hy_cs q)
    have hcq := (continuousOn_intervalMaxEReal hK hJ q y hy_cs).mono hsub_cs
    have hcp : Filter.Tendsto (fun x ↦ intervalMaxEReal K J x p)
        (𝓝[regularitySet K J] y) (𝓝 ⊥) := by
      simpa only [hp] using ((continuousOn_intervalMaxEReal hK hJ p y hy_cs).mono hsub_cs).tendsto
    have hev1 := hcq.eventually (Ioi_mem_nhds (by
      change ((c - 1 : ℝ) : EReal) < intervalMaxEReal K J y q
      rw [← hc]; exact EReal.coe_lt_coe_iff.mpr (sub_one_lt c)))
    have hev2 := hcp.eventually (Iio_mem_nhds (EReal.bot_lt_coe (c - 2 - max R 0)))
    filter_upwards [hev1, hev2, self_mem_nhdsWithin] with x hx1 hx2 hx_reg
    have hxc := hsub_cs hx_reg; have hx_nb := (mem_regularitySet_iff.mp hx_reg).2
    rw [← coe_intervalMax (hx_nb q) (intervalMaxEReal_ne_top hKker hJ hxc q)] at hx1
    rw [← coe_intervalMax (hx_nb p) (intervalMaxEReal_ne_top hKker hJ hxc p)] at hx2
    linarith [EReal.coe_lt_coe_iff.mp hx1, EReal.coe_lt_coe_iff.mp hx2, le_max_left R 0]
  obtain ⟨ℓ, hcase1 | hcase2⟩ := hex_adj <;> rw [Filter.tendsto_atTop] <;> intro R
  · filter_upwards [adj_blowup ℓ.castSucc ℓ.succ hcase1.1 hcase1.2 R] with x hx
    exact (by rw [diffFun_apply]; exact hx.trans (le_abs_self _) : R ≤ |diffFun K J x ℓ|).trans
      (by simpa using abs_apply_sub_le_norm (diffFun K J x) 0 ℓ)
  · filter_upwards [adj_blowup ℓ.succ ℓ.castSucc hcase2.1 hcase2.2 R] with x hx
    exact (by rw [diffFun_apply, abs_sub_comm]; exact hx.trans (le_abs_self _) :
      R ≤ |diffFun K J x ℓ|).trans (by simpa using abs_apply_sub_le_norm (diffFun K J x) 0 ℓ)

/-- Proposition 4.2 (`prop:proper`): for singular kernels `K_i` and any `n`-field function `J`,
the restricted difference map `(regularitySet K J).domRestrict (diffFun K J)` is proper. -/
theorem isProperMap_diffFun {n : ℕ} {K : Fin n → ℝ → ℝ}
    (hK : ∀ i, IsSingularKernel (K i)) {J : ℝ → EReal} (hJ : IsFieldFunction n J) :
    IsProperMap ((regularitySet K J).domRestrict (diffFun K J)) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨(continuousOn_diffFun hK hJ).comp_continuous continuous_subtype_val Subtype.prop,
    fun Q hQ ↦ ?_⟩
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  let R : Set (Fin n → ℝ) := {x ∈ regularitySet K J | diffFun K J x ∈ Q}
  have himg : Subtype.val '' ((regularitySet K J).domRestrict (diffFun K J) ⁻¹' Q) = R := by
    ext x; simp [R, Set.domRestrict, and_comm]
  rw [himg]
  refine (isCompact_closedSimplex n).of_isClosed_subset ?_ fun x hx ↦
    openSimplex_subset_closedSimplex n (mem_regularitySet_iff.mp hx.1).1
  rw [← closure_subset_iff_isClosed]; intro y hyR
  have hy_cl : y ∈ closure (regularitySet K J) := closure_mono (fun _ (hx : _ ∈ R) ↦ hx.1) hyR
  by_cases hy_reg : y ∈ regularitySet K J
  · refine ⟨hy_reg, by_contra fun hyQ ↦ ?_⟩
    have hev := (continuousOn_diffFun hK hJ y hy_reg).eventually
      (hQ.isClosed.isOpen_compl.mem_nhds hyQ)
    obtain ⟨U, hU_mem, hU_open, hyU⟩ := eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    obtain ⟨x, hxU, hxR⟩ := mem_closure_iff.mp hyR U hU_open hyU
    exact hU_mem x hxU hxR.1 hxR.2
  · let M : ℝ := sSup (norm '' Q)
    have hy_fr : y ∈ frontier (regularitySet K J) :=
      ⟨hy_cl, by rwa [(isOpen_regularitySet hK J).interior_eq]⟩
    have hev := (tendsto_norm_diffFun_frontier hK hJ hy_fr).eventually (Filter.mem_atTop (M + 1))
    obtain ⟨U, hU_mem, hU_open, hyU⟩ := eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    obtain ⟨x, hxU, hxR⟩ := mem_closure_iff.mp hyR U hU_open hyU
    linarith [hU_mem x hxU hxR.1,
      le_csSup (hQ.image continuous_norm).bddAbove ⟨diffFun K J x, hxR.2, rfl⟩]

end Papers.arxiv_2112_11029
