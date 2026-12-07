module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pertti Mattila, "Parabolic rectifiability,
   tangent planes and tangent measures", arXiv:2103.16401 (v4), https://arxiv.org/abs/2103.16401.
   Original paper copyright (c) 2021 Pertti Mattila, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16401.Space

import PaperLib.MeasureTheory.Geometric.KirchheimRectifiable
import TauCeti.MeasureTheory.Covering.HausdorffDensity

/-!
# Parabolic vs Euclidean Hausdorff Measures, AD-Regularity, and Parabolic Densities

This module compares Euclidean and parabolic Hausdorff measures on
$\mathbb{P}^n = \mathbb{R}^n \times \mathbb{R}$ (`ParabolicSpace n`), formalizes Ahlfors–David
$m$-regularity (`IsADRegular`), and establishes the upper and lower parabolic $s$-density bounds
almost everywhere inside and outside $\mathcal{H}^s$-measurable sets of finite measure.

## Main declarations

* `ParabolicSpace.euclideanDist`, `ParabolicSpace.euclideanHausdorff`,
  `ParabolicSpace.euclideanDimH`, `ParabolicSpace.euclideanHausdorff_le_hausdorffMeasure`,
  `ParabolicSpace.exists_pos_mul_hausdorffMeasure_succ_le_euclideanHausdorff`,
  `ParabolicSpace.exists_hausdorffMeasure_comparison`: two-sided comparison
  $c(n, s)\,\mathcal{H}^{s+1}(A) \le \mathcal{H}^s_E(A) \le \mathcal{H}^s(A)$ and null-set transfer.
* `ParabolicSpace.IsADRegular`, `ParabolicSpace.upperDensity`, `ParabolicSpace.lowerDensity`,
  `ParabolicSpace.HasParabolicDensity`, `ParabolicSpace.density`,
  `ParabolicSpace.ae_upperDensity_bounds_and_eq_zero_of_nullMeasurableSet`,
  `ParabolicSpace.ae_upperDensity_bounds_and_eq_zero`: AD-$m$-regularity and parabolic $s$-density
  bounds $2^{-s} \le \Theta^{*s}(A, p) \le 1$ almost everywhere on $A$ and $\Theta^{*s}(A, p) = 0$
  almost everywhere outside $A$.

## Source correspondence

* `main.tex` (`arXiv:2103.16401v4`):
  * Section 2 `\label{Preli}`, Lemma 2.1 `\label{Hs}` (lines 174–189):
    `ParabolicSpace.euclideanHausdorff_le_hausdorffMeasure`,
    `ParabolicSpace.exists_pos_mul_hausdorffMeasure_succ_le_euclideanHausdorff`,
    `ParabolicSpace.exists_hausdorffMeasure_comparison`.
  * Section 2 `\label{Preli}`, AD-regularity and Theorem 2.2 `\label{dens}` (lines 191–205):
    `ParabolicSpace.IsADRegular`, `ParabolicSpace.upperDensity`, `ParabolicSpace.lowerDensity`,
    `ParabolicSpace.density`,
    `ParabolicSpace.ae_upperDensity_bounds_of_nullMeasurableSet`,
    `ParabolicSpace.ae_upperDensity_eq_zero_compl_of_nullMeasurableSet`,
    `ParabolicSpace.ae_upperDensity_bounds_and_eq_zero_of_nullMeasurableSet`,
    `ParabolicSpace.ae_upperDensity_bounds_and_eq_zero`.

-/

@[expose] public section

namespace Papers.arxiv_2103_16401

open Bornology Filter Function MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology Uniformity

namespace ParabolicSpace

/-! ### 4. Euclidean vs Parabolic Hausdorff Measures (`\label{Hs}`) -/

section EuclideanComparison
variable {n : ℕ}

/-- The Euclidean distance $d_E(p, q) = \sqrt{\|p_x - q_x\|^2 + (p_t - q_t)^2}$ on
`ParabolicSpace n`. -/
noncomputable def euclideanDist (p q : ParabolicSpace n) : ℝ :=
  dist (toEuclidean p) (toEuclidean q)
/-- Explicit unfolding formula for `ParabolicSpace.euclideanDist`. -/
theorem euclideanDist_def (p q : ParabolicSpace n) :
    euclideanDist p q = dist (toEuclidean p) (toEuclidean q) := rfl
/-- Squared Euclidean distance on `ParabolicSpace n`. -/
theorem euclideanDist_sq (p q : ParabolicSpace n) :
    euclideanDist p q ^ 2 = ‖p.x - q.x‖ ^ 2 + (p.t - q.t) ^ 2 := by
  rw [euclideanDist_def, dist_eq_norm, ← map_sub, norm_toEuclidean_sq, sub_x, sub_t]
/-- At parabolic scales $d(p, q) \le 1$, the Euclidean distance is at most the parabolic
distance. -/
theorem euclideanDist_le_dist_of_dist_le_one {p q : ParabolicSpace n} (hd : dist p q ≤ 1) :
    euclideanDist p q ≤ dist p q := by
  have heuc_nonneg : 0 ≤ euclideanDist p q := by rw [euclideanDist_def]; exact dist_nonneg
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq heuc_nonneg]
  refine Real.sqrt_le_sqrt ?_
  rw [euclideanDist_sq, dist_eq, homNorm_sq, sub_x, sub_t]
  have ht1 : |p.t - q.t| ≤ 1 :=
    (abs_t_le_homNorm_sq (p - q)).trans ((pow_le_pow_left₀ (homNorm_nonneg _) hd 2).trans_eq
      (one_pow 2))
  have htsq : (p.t - q.t) ^ 2 ≤ |p.t - q.t| := by
    rw [← sq_abs, sq]; exact mul_le_of_le_one_right (abs_nonneg _) ht1
  linarith
/-- The $s$-dimensional Euclidean Hausdorff measure $\mathcal{H}^s_E(A)$ of $A \subseteq
\mathbb{P}^n$. -/
noncomputable def euclideanHausdorff (s : ℝ) (A : Set (ParabolicSpace n)) : ℝ≥0∞ :=
  μH[s] (toEuclidean '' A)
/-- Explicit unfolding formula for `ParabolicSpace.euclideanHausdorff`. -/
theorem euclideanHausdorff_def (s : ℝ) (A : Set (ParabolicSpace n)) :
    euclideanHausdorff s A = μH[s] (toEuclidean '' A) := rfl
@[simp] theorem euclideanHausdorff_empty (s : ℝ) :
    euclideanHausdorff s (∅ : Set (ParabolicSpace n)) = 0 := by simp [euclideanHausdorff_def]
/-- Monotonicity of `euclideanHausdorff s` with respect to set inclusion. -/
theorem euclideanHausdorff_mono (s : ℝ) {A B : Set (ParabolicSpace n)} (hAB : A ⊆ B) :
    euclideanHausdorff s A ≤ euclideanHausdorff s B := measure_mono (image_mono hAB)
/-- The Euclidean Hausdorff dimension $\dim_{\mathrm{H}, E}(A)$ of $A \subseteq \mathbb{P}^n$. -/
noncomputable def euclideanDimH (A : Set (ParabolicSpace n)) : ℝ≥0∞ := dimH (toEuclidean '' A)
/-- Explicit unfolding formula for `ParabolicSpace.euclideanDimH`. -/
theorem euclideanDimH_def (A : Set (ParabolicSpace n)) :
    euclideanDimH A = dimH (toEuclidean '' A) := rfl

/-- Right-hand inequality comparing Euclidean and parabolic Hausdorff measures:
$\mathcal{H}^s_E(A) \le \mathcal{H}^s(A)$ for all $s \ge 0$ and $A \subseteq \mathbb{P}^n$. -/
theorem euclideanHausdorff_le_hausdorffMeasure {s : ℝ} (hs : 0 ≤ s)
    (A : Set (ParabolicSpace n)) :
    euclideanHausdorff s A ≤ μH[s] A := by
  obtain ⟨p, hp⟩ := TopologicalSpace.exists_dense_seq (ParabolicSpace n)
  let U : ℕ → Set (ParabolicSpace n) := fun k ↦ ball (p k) (1 / 2)
  let D : ℕ → Set (ParabolicSpace n) := disjointed U
  have hDm : ∀ k, MeasurableSet (D k) :=
    MeasurableSet.disjointed fun k ↦ isOpen_ball.measurableSet
  have hD_univ : ⋃ k, D k = univ := (iUnion_disjointed).trans <| eq_univ_of_forall fun q ↦ by
    obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.1 (hp q) (1 / 2) (by positivity)
    exact mem_iUnion.2 ⟨k, mem_ball.2 hk⟩
  have hlip : ∀ k, LipschitzOnWith 1 (toEuclidean : ParabolicSpace n → ParabolicEuclidean n)
      (A ∩ D k) := fun k ↦ LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
    have hd1 : dist u v ≤ 1 := by
      linarith [dist_triangle u (p k) v, mem_ball.1 (disjointed_subset U k hu.2),
        mem_ball'.1 (disjointed_subset U k hv.2)]
    simpa [euclideanDist_def] using euclideanDist_le_dist_of_dist_le_one hd1
  let H : Set (ParabolicSpace n) := toMeasurable μH[s] A
  have hHD_disj : Pairwise (Disjoint on fun k ↦ H ∩ D k) := fun i j hij ↦
    (disjoint_disjointed U hij).mono inter_subset_right inter_subset_right
  calc euclideanHausdorff s A
      = μH[s] (⋃ k, toEuclidean '' (A ∩ D k)) := by
          rw [euclideanHausdorff_def, ← image_iUnion, ← inter_iUnion, hD_univ, inter_univ]
    _ ≤ ∑' k, μH[s] (toEuclidean '' (A ∩ D k)) := measure_iUnion_le _
    _ ≤ ∑' k, μH[s] (A ∩ D k) :=
          tsum_le_tsum fun k ↦ by simpa using (hlip k).hausdorffMeasure_image_le hs
    _ ≤ ∑' k, μH[s] (H ∩ D k) :=
          tsum_le_tsum fun k ↦ measure_mono (inter_subset_inter_left _ (subset_toMeasurable _ A))
    _ = μH[s] H := (measure_iUnion hHD_disj fun k ↦
          (measurableSet_toMeasurable _ A).inter (hDm k)).symm.trans
          (by rw [← inter_iUnion, hD_univ, inter_univ])
    _ = μH[s] A := measure_toMeasurable A

private lemma cover_preimage_of_ediam_pos {s : ℝ} (hs : 0 ≤ s)
    {E : Set (ParabolicEuclidean n)} (z₀ : ParabolicEuclidean n) (hz₀ : z₀ ∈ E)
    {d : ℝ} (hd_eq : d = (ediam E).toReal) (hd_pos : 0 < d) (hd_le : d ≤ 1) :
    ∃ (N : ℕ) (q : ℕ → ParabolicSpace n), 1 ≤ N ∧
      toEuclidean ⁻¹' E ⊆ ⋃ j ∈ Finset.range N, closedBall (q j) (2 * d) ∧
      (∀ j, ediam (closedBall (q j) (2 * d)) ≤ ENNReal.ofReal (4 * d)) ∧
      (∑ j ∈ Finset.range N, ediam (closedBall (q j) (2 * d)) ^ (s + 1)) ≤
        ENNReal.ofReal (2 * 4 ^ (s + 1)) * ediam E ^ s := by
  let N : ℕ := ⌈1 / d⌉₊
  have hN_pos : 1 ≤ N := Nat.ceil_pos.2 (by positivity)
  have hN_ge : 1 / d ≤ (N : ℝ) := Nat.le_ceil (1 / d)
  have hN_le : (N : ℝ) ≤ 2 / d :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / d)).le.trans <| by
      rw [div_add_one hd_pos.ne']; exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
  let p₀ : ParabolicSpace n := toEuclidean.symm z₀
  let q : ℕ → ParabolicSpace n := fun j ↦ ⟨p₀.x, (p₀.t - d) + (2 * (j : ℝ) + 1) * d / (N : ℝ)⟩
  have hdiam_ball : ∀ j, ediam (closedBall (q j) (2 * d)) ≤ ENNReal.ofReal (4 * d) := fun j ↦
    ediam_le_of_forall_dist_le fun u hu v hv ↦ by
      linarith [dist_triangle u (q j) v, mem_closedBall.1 hu, mem_closedBall'.1 hv]
  refine ⟨N, q, hN_pos, fun p hp ↦ ?_, hdiam_ball, ?_⟩
  · have htop : ediam E ≠ ⊤ := fun htop ↦ by simp [htop] at hd_eq; linarith
    have hdist : dist (toEuclidean p) z₀ ≤ d := by
      rw [hd_eq, dist_edist]; exact ENNReal.toReal_mono htop (edist_le_ediam_of_mem hp hz₀)
    have hsq : ‖p.x - p₀.x‖ ^ 2 + (p.t - p₀.t) ^ 2 ≤ d ^ 2 := by
      have heuc : euclideanDist p p₀ = dist (toEuclidean p) z₀ := by simp [euclideanDist_def, p₀]
      rw [← euclideanDist_sq, heuc]; exact pow_le_pow_left₀ dist_nonneg hdist 2
    have hx_le : ‖p.x - p₀.x‖ ^ 2 ≤ d ^ 2 := by linarith [sq_nonneg (p.t - p₀.t)]
    have ht_abs : |p.t - p₀.t| ≤ d := by
      have htsq : (p.t - p₀.t) ^ 2 ≤ d ^ 2 := by linarith [sq_nonneg ‖p.x - p₀.x‖]
      simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hd_pos.le] using Real.sqrt_le_sqrt htsq
    have hN_real_pos : (0 : ℝ) < N := by exact_mod_cast hN_pos
    let u : ℝ := (p.t - (p₀.t - d)) * (N : ℝ) / (2 * d)
    have hu_nonneg : 0 ≤ u :=
      div_nonneg (mul_nonneg (by linarith [(abs_le.1 ht_abs).1]) hN_real_pos.le) (by positivity)
    have hu_le : u ≤ N := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * d)]; nlinarith [(abs_le.1 ht_abs).2]
    let j : ℕ := min (N - 1) ⌊u⌋₊
    have hj_lt : j < N := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN_pos zero_lt_one)
    have hu_diff : |u - ((j : ℝ) + 1 / 2)| ≤ 1 / 2 := by
      by_cases hfl : ⌊u⌋₊ ≤ N - 1
      · rw [show j = ⌊u⌋₊ from min_eq_right hfl, abs_le]
        exact ⟨by linarith [Nat.floor_le hu_nonneg], by linarith [Nat.lt_floor_add_one u]⟩
      · push Not at hfl
        have hu_eq : u = N := le_antisymm hu_le
          ((Nat.cast_le.2 (by omega : N ≤ ⌊u⌋₊)).trans (Nat.floor_le hu_nonneg))
        have hj_cast : (j : ℝ) = (N : ℝ) - 1 := by
          rw [show j = N - 1 from min_eq_left hfl.le, Nat.cast_sub hN_pos, Nat.cast_one]
        rw [hu_eq, hj_cast, abs_le]; exact ⟨by linarith, by linarith⟩
    have ht_qj : |p.t - (q j).t| ≤ d ^ 2 := by
      have hrewrite : p.t - (q j).t = (2 * d / (N : ℝ)) * (u - ((j : ℝ) + 1 / 2)) := by
        dsimp [q, u]; have := hN_real_pos.ne'; have : (2 * d : ℝ) ≠ 0 := by positivity
        field_simp; ring
      have hdN : d / (N : ℝ) ≤ d ^ 2 := by
        rw [div_le_iff₀ hN_real_pos]
        have h1 : 1 ≤ d * (N : ℝ) := ((div_le_iff₀ hd_pos).1 hN_ge).trans_eq (mul_comm _ _)
        nlinarith
      calc |p.t - (q j).t|
          = (2 * d / (N : ℝ)) * |u - ((j : ℝ) + 1 / 2)| := by
              rw [hrewrite, abs_mul, abs_of_pos (by positivity)]
        _ ≤ (2 * d / (N : ℝ)) * (1 / 2) := mul_le_mul_of_nonneg_left hu_diff (by positivity)
        _ = d / (N : ℝ) := by ring
        _ ≤ d ^ 2 := hdN
    refine mem_biUnion (Finset.mem_range.2 hj_lt) ?_
    rw [mem_closedBall, dist_eq, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * d), homNorm_def]
    exact Real.sqrt_le_sqrt (by change ‖p.x - p₀.x‖ ^ 2 + |p.t - (q j).t| ≤ _; nlinarith)
  · have hs1 : 0 ≤ s + 1 := by linarith
    have htop : ediam E ≠ ⊤ := fun htop ↦ by simp [htop] at hd_eq; linarith
    have hediam_eq : ENNReal.ofReal d = ediam E := by rw [hd_eq, ENNReal.ofReal_toReal htop]
    calc (∑ j ∈ Finset.range N, ediam (closedBall (q j) (2 * d)) ^ (s + 1))
        ≤ ∑ _j ∈ Finset.range N, ENNReal.ofReal (4 * d) ^ (s + 1) :=
          Finset.sum_le_sum fun j _ ↦ ENNReal.rpow_le_rpow (hdiam_ball j) hs1
      _ = ENNReal.ofReal ((N : ℝ) * (4 * d) ^ (s + 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      _ ≤ ENNReal.ofReal ((2 / d) * (4 * d) ^ (s + 1)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hN_le (by positivity))
      _ = ENNReal.ofReal (2 * 4 ^ (s + 1)) * ediam E ^ s := by
          have halg : (2 / d) * (4 * d) ^ (s + 1) = (2 * 4 ^ (s + 1)) * d ^ s := by
            rw [Real.mul_rpow zero_le_four hd_pos.le, Real.rpow_add_one hd_pos.ne']
            field_simp [hd_pos.ne']
          rw [halg, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos hd_pos,
            hediam_eq]

/-- Left-hand inequality comparing parabolic and Euclidean Hausdorff measures: for every $s \ge 0$,
there exists $c > 0$ such that $c \, \mathcal{H}^{s+1}(A) \le \mathcal{H}^s_E(A)$ for all
$A \subseteq \mathbb{P}^n$. -/
theorem exists_pos_mul_hausdorffMeasure_succ_le_euclideanHausdorff {s : ℝ} (hs : 0 ≤ s) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Set (ParabolicSpace n),
      ENNReal.ofReal c * μH[s + 1] A ≤ euclideanHausdorff s A := by
  classical
  let K : ℝ := 2 * (4 : ℝ) ^ (s + 1)
  have hK_pos : 0 < K := by positivity
  refine ⟨K⁻¹, inv_pos.2 hK_pos, fun A ↦ ?_⟩
  have hK0 : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.2 hK_pos).ne'
  have hKtop : ENNReal.ofReal K ≠ ⊤ := ENNReal.ofReal_ne_top
  suffices hmain : μH[s + 1] A ≤ ENNReal.ofReal K * euclideanHausdorff s A by
    calc ENNReal.ofReal K⁻¹ * μH[s + 1] A
        ≤ ENNReal.ofReal K⁻¹ * (ENNReal.ofReal K * euclideanHausdorff s A) := by gcongr
      _ = ENNReal.ofReal (K⁻¹ * K) * euclideanHausdorff s A := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hK_pos.le)]
      _ = euclideanHausdorff s A := by rw [inv_mul_cancel₀ hK_pos.ne', ENNReal.ofReal_one, one_mul]
  rw [euclideanHausdorff_def, hausdorffMeasure_apply (s + 1) A,
    hausdorffMeasure_apply s (toEuclidean '' A)]
  simp only [ENNReal.mul_iSup]
  refine iSup₂_le fun R hR ↦ ?_
  let δ : ℝ≥0∞ := min 1 (R / 4)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (ENNReal.div_pos hR.ne' (by simp))
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have h4δ_le_R : 4 * δ ≤ R := by
    calc 4 * δ ≤ 4 * (R / 4) := by gcongr; exact min_le_right _ _
      _ = R := ENNReal.mul_div_cancel (by simp) (by simp)
  refine le_trans ?_ (le_iSup₂ δ hδ_pos)
  rw [ENNReal.mul_iInf_of_ne hK0 hKtop]; refine le_iInf fun t ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hK0 hKtop]; refine le_iInf fun hst ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hK0 hKtop, ← ENNReal.tsum_mul_left]; refine le_iInf fun htδ ↦ ?_
  have hpiece : ∀ i : ℕ, ∃ B : ℕ → Set (ParabolicSpace n),
      toEuclidean ⁻¹' (t i) ⊆ ⋃ j, B j ∧ (∀ j, ediam (B j) ≤ R) ∧
      (∑' j, ⨆ (_ : (B j).Nonempty), ediam (B j) ^ (s + 1)) ≤
        ENNReal.ofReal K * ⨆ (_ : (t i).Nonempty), ediam (t i) ^ s := fun i ↦ by
    rcases (t i).eq_empty_or_nonempty with hemp | ⟨z₀, hz₀⟩
    · refine ⟨fun _ ↦ ∅, by simp [hemp], fun _ ↦ by simp, by simp⟩
    · have hti_one : ediam (t i) ≤ 1 := (htδ i).trans hδ_le_one
      have hti_top : ediam (t i) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hti_one
      let d : ℝ := (ediam (t i)).toReal
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ d) with hd0 | hd_pos
      · have hed0 : ediam (t i) = 0 :=
          (ENNReal.toReal_eq_zero_iff (ediam (t i))).1 hd0.symm |>.resolve_right hti_top
        have hsub : toEuclidean ⁻¹' (t i) ⊆ {toEuclidean.symm z₀} := fun p hp ↦ by
          have heq : toEuclidean p = z₀ := edist_le_zero.1 (hed0 ▸ edist_le_ediam_of_mem hp hz₀)
          simp [← heq]
        let B : ℕ → Set (ParabolicSpace n) := fun j ↦ if j = 0 then {toEuclidean.symm z₀} else ∅
        refine ⟨B, hsub.trans (subset_iUnion B 0), fun j ↦ ?_, ?_⟩
        · by_cases hj : j = 0 <;> simp [B, hj]
        · have hs1_pos : 0 < s + 1 := by linarith
          have hterm0 : ∀ j, (⨆ (_ : (B j).Nonempty), ediam (B j) ^ (s + 1)) = 0 := fun j ↦ by
            by_cases hj : j = 0 <;> simp [B, hj, ENNReal.zero_rpow_of_pos hs1_pos]
          simp [hterm0]
      · have hd_le : d ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hti_one
        obtain ⟨N, q, _, hcov, hdiam, hsum⟩ :=
          cover_preimage_of_ediam_pos hs z₀ hz₀ rfl hd_pos hd_le
        let B : ℕ → Set (ParabolicSpace n) :=
          fun j ↦ if j < N then closedBall (q j) (2 * d) else ∅
        refine ⟨B, hcov.trans fun p hp ↦ ?_, fun j ↦ ?_, ?_⟩
        · obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 hp
          exact mem_iUnion.2 ⟨j, by simpa [B, Finset.mem_range.1 hj] using hpj⟩
        · by_cases hj : j < N
          · simp only [B, hj, ↓reduceIte]
            calc ediam (closedBall (q j) (2 * d)) ≤ ENNReal.ofReal (4 * d) := hdiam j
              _ = 4 * ediam (t i) := by
                  rw [ENNReal.ofReal_mul zero_le_four, ENNReal.ofReal_ofNat,
                    ENNReal.ofReal_toReal hti_top]
              _ ≤ 4 * δ := by gcongr; exact htδ i
              _ ≤ R := h4δ_le_R
          · simp [B, hj]
        · have hterm_le : (∑' j, ⨆ (_ : (B j).Nonempty), ediam (B j) ^ (s + 1)) ≤
              ∑ j ∈ Finset.range N, ediam (closedBall (q j) (2 * d)) ^ (s + 1) := by
            rw [tsum_eq_sum (s := Finset.range N) fun j hj ↦ by
              rw [Finset.mem_range, not_lt] at hj; simp [B, not_lt.2 hj]]
            refine Finset.sum_le_sum fun j hj ↦ ?_
            simp only [B, Finset.mem_range.1 hj, ↓reduceIte, iSup_le_iff]; exact fun _ ↦ le_rfl
          have hne_ti : (t i).Nonempty := ⟨z₀, hz₀⟩
          simpa [K, hne_ti] using hterm_le.trans hsum
  choose B hB_cov hB_diam hB_sum using hpiece
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let C : ℕ → Set (ParabolicSpace n) := fun m ↦ B (e m).1 (e m).2
  have hA_cov : A ⊆ ⋃ m, C m := fun p hp ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hst (mem_image_of_mem toEuclidean hp))
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hB_cov i hi)
    exact mem_iUnion.2 ⟨e.symm (i, j), by simpa [C] using hj⟩
  refine iInf_le_of_le C <| iInf_le_of_le hA_cov <|
    iInf_le_of_le (fun m ↦ hB_diam (e m).1 (e m).2) ?_
  calc (∑' m, ⨆ (_ : (C m).Nonempty), ediam (C m) ^ (s + 1))
      = ∑' p : ℕ × ℕ, ⨆ (_ : (B p.1 p.2).Nonempty), ediam (B p.1 p.2) ^ (s + 1) :=
        e.tsum_eq fun p ↦ ⨆ (_ : (B p.1 p.2).Nonempty), ediam (B p.1 p.2) ^ (s + 1)
    _ = ∑' i, ∑' j, ⨆ (_ : (B i j).Nonempty), ediam (B i j) ^ (s + 1) :=
        tsum_prod (f := fun i j ↦ ⨆ (_ : (B i j).Nonempty), ediam (B i j) ^ (s + 1))
    _ ≤ ∑' i, ENNReal.ofReal K * ⨆ (_ : (t i).Nonempty), ediam (t i) ^ s :=
        tsum_le_tsum hB_sum

/-- Combined two-sided comparison between Euclidean and parabolic Hausdorff measures: for every
$s \ge 0$, there exists $c > 0$ such that
$c \, \mathcal{H}^{s+1}(A) \le \mathcal{H}^s_E(A) \le \mathcal{H}^s(A)$ for all
$A \subseteq \mathbb{P}^n$. -/
theorem exists_hausdorffMeasure_comparison {s : ℝ} (hs : 0 ≤ s) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Set (ParabolicSpace n),
      ENNReal.ofReal c * μH[s + 1] A ≤ euclideanHausdorff s A ∧
        euclideanHausdorff s A ≤ μH[s] A := by
  obtain ⟨c, hc, hleft⟩ := exists_pos_mul_hausdorffMeasure_succ_le_euclideanHausdorff (n := n) hs
  exact ⟨c, hc, fun A ↦ ⟨hleft A, euclideanHausdorff_le_hausdorffMeasure hs A⟩⟩
/-- Null-set transfer from parabolic $\mathcal{H}^s$ to Euclidean $\mathcal{H}^s_E$ ($s \ge 0$). -/
theorem euclideanHausdorff_eq_zero_of_hausdorffMeasure_eq_zero {s : ℝ} (hs : 0 ≤ s)
    {A : Set (ParabolicSpace n)} (hA : μH[s] A = 0) : euclideanHausdorff s A = 0 :=
  nonpos_iff_eq_zero.1 ((euclideanHausdorff_le_hausdorffMeasure hs A).trans_eq hA)
/-- Null-set transfer from Euclidean $\mathcal{H}^s_E$ to parabolic $\mathcal{H}^{s+1}$
($s \ge 0$). -/
theorem hausdorffMeasure_succ_eq_zero_of_euclideanHausdorff_eq_zero {s : ℝ} (hs : 0 ≤ s)
    {A : Set (ParabolicSpace n)} (hA : euclideanHausdorff s A = 0) : μH[s + 1] A = 0 := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_hausdorffMeasure_succ_le_euclideanHausdorff (n := n) hs
  have hmul : ENNReal.ofReal c * μH[s + 1] A = 0 := nonpos_iff_eq_zero.1 ((hle A).trans_eq hA)
  exact (mul_eq_zero.1 hmul).resolve_left (ENNReal.ofReal_pos.2 hc).ne'
/-- The Euclidean Hausdorff dimension of any subset of $\mathbb{P}^n$ is at most its parabolic
Hausdorff dimension. -/
theorem euclideanDimH_le_dimH (A : Set (ParabolicSpace n)) : euclideanDimH A ≤ dimH A := by
  rw [euclideanDimH_def]
  refine dimH_le fun d' hd' ↦ le_dimH_of_hausdorffMeasure_eq_top (top_unique ?_)
  rw [← hd']; exact euclideanHausdorff_le_hausdorffMeasure d'.coe_nonneg A
/-- The parabolic Hausdorff dimension of any subset of $\mathbb{P}^n$ is at most its Euclidean
Hausdorff dimension plus $1$. -/
theorem dimH_le_euclideanDimH_add_one (A : Set (ParabolicSpace n)) :
    dimH A ≤ euclideanDimH A + 1 := by
  refine dimH_le fun d' hd' ↦ ?_
  rcases lt_or_ge d' 1 with hd1 | hd1
  · exact (ENNReal.coe_le_coe.2 hd1.le).trans le_add_self
  · let s₀ : ℝ≥0 := d' - 1
    have hs₀_add : (s₀ : ℝ) + 1 = (d' : ℝ) := by
      rw [NNReal.coe_sub hd1, NNReal.coe_one, sub_add_cancel]
    obtain ⟨c, hc, hle⟩ :=
      exists_pos_mul_hausdorffMeasure_succ_le_euclideanHausdorff (n := n) s₀.coe_nonneg
    have htop : μH[(s₀ : ℝ)] (toEuclidean '' A) = ⊤ := top_unique <| by
      have h1 := hle A
      rwa [hs₀_add, hd', ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne', euclideanHausdorff_def]
        at h1
    have hs₀_le : (s₀ : ℝ≥0∞) ≤ euclideanDimH A :=
      euclideanDimH_def A ▸ le_dimH_of_hausdorffMeasure_eq_top htop
    rw [show (d' : ℝ≥0∞) = (s₀ : ℝ≥0∞) + 1 by
      rw [← ENNReal.coe_one, ← ENNReal.coe_add, tsub_add_cancel_of_le hd1]]
    exact add_le_add_left hs₀_le 1
end EuclideanComparison

/-! ### 5. AD-Regularity and Parabolic $s$-Densities (`\label{dens}`) -/

section Densities
variable {n : ℕ}

/-- A subset $A \subseteq \mathbb{P}^n$ is AD-$m$-regular if there exist $0 < c < C < \infty$ such
that $c r^m \le \mathcal{H}^m(A \cap B(p, r)) \le C r^m$ for all $p \in A$ and $0 < r <
\mathrm{diam}(A)$. -/
def IsADRegular (m : ℝ) (A : Set (ParabolicSpace n)) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ p ∈ A, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < ediam A →
    ENNReal.ofReal (c * r ^ m) ≤ μH[m] (A ∩ closedBall p r) ∧
      μH[m] (A ∩ closedBall p r) ≤ ENNReal.ofReal (C * r ^ m)
/-- Explicit unfolding formula for `ParabolicSpace.IsADRegular`. -/
theorem isADRegular_def (m : ℝ) (A : Set (ParabolicSpace n)) :
    IsADRegular m A = (∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ p ∈ A, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < ediam A →
        ENNReal.ofReal (c * r ^ m) ≤ μH[m] (A ∩ closedBall p r) ∧
          μH[m] (A ∩ closedBall p r) ≤ ENNReal.ofReal (C * r ^ m)) := rfl
@[simp, grind =] theorem isADRegular_iff {m : ℝ} {A : Set (ParabolicSpace n)} :
    IsADRegular m A ↔ ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ p ∈ A, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < ediam A →
        ENNReal.ofReal (c * r ^ m) ≤ μH[m] (A ∩ closedBall p r) ∧
          μH[m] (A ∩ closedBall p r) ≤ ENNReal.ofReal (C * r ^ m) := Iff.rfl
/-- The ambient parabolic space $\mathbb{P}^n$ is AD-$(n + 2)$-regular. -/
theorem isADRegular_univ (n : ℕ) : IsADRegular (n + 2 : ℝ) (univ : Set (ParabolicSpace n)) := by
  let v₀ : ℝ := (μH[(n + 2 : ℝ)] (closedBall (0 : ParabolicSpace n) 1)).toReal
  have hv₀_pos : 0 < v₀ := ENNReal.toReal_pos (hausdorffMeasure_closedBall_pos n).ne'
    (hausdorffMeasure_closedBall_lt_top n).ne
  have hv₀_eq : ENNReal.ofReal v₀ = μH[(n + 2 : ℝ)] (closedBall (0 : ParabolicSpace n) 1) :=
    ENNReal.ofReal_toReal (hausdorffMeasure_closedBall_lt_top n).ne
  refine ⟨v₀ / 2, 2 * v₀, half_pos hv₀_pos, by linarith, fun p _ r hr _ ↦ ?_⟩
  rw [univ_inter, hausdorffMeasure_closedBall_eq (by positivity) p hr, ← hv₀_eq,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  have hrpow_pos : 0 < r ^ (n + 2 : ℝ) := Real.rpow_pos_of_pos hr _
  exact ⟨ENNReal.ofReal_le_ofReal (by nlinarith), ENNReal.ofReal_le_ofReal (by nlinarith)⟩
/-- The parabolic upper $s$-density
$\Theta^{*s}(A, p) = \limsup_{r \to 0^+} (2 r)^{-s} \mathcal{H}^s(A \cap B(p, r))$. -/
noncomputable def upperDensity (s : ℝ) (A : Set (ParabolicSpace n)) (p : ParabolicSpace n) :
    ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ μH[s] (A ∩ closedBall p r) / ENNReal.ofReal (2 * r) ^ s) (𝓝[>] 0)
/-- Explicit unfolding formula for `ParabolicSpace.upperDensity`. -/
theorem upperDensity_def (s : ℝ) (A : Set (ParabolicSpace n)) (p : ParabolicSpace n) :
    upperDensity s A p =
      limsup (fun r : ℝ ↦ μH[s] (A ∩ closedBall p r) / ENNReal.ofReal (2 * r) ^ s) (𝓝[>] 0) :=
  rfl
/-- The parabolic lower $s$-density
$\Theta_*^s(A, p) = \liminf_{r \to 0^+} (2 r)^{-s} \mathcal{H}^s(A \cap B(p, r))$. -/
noncomputable def lowerDensity (s : ℝ) (A : Set (ParabolicSpace n)) (p : ParabolicSpace n) :
    ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ μH[s] (A ∩ closedBall p r) / ENNReal.ofReal (2 * r) ^ s) (𝓝[>] 0)
/-- Explicit unfolding formula for `ParabolicSpace.lowerDensity`. -/
theorem lowerDensity_def (s : ℝ) (A : Set (ParabolicSpace n)) (p : ParabolicSpace n) :
    lowerDensity s A p =
      liminf (fun r : ℝ ↦ μH[s] (A ∩ closedBall p r) / ENNReal.ofReal (2 * r) ^ s) (𝓝[>] 0) :=
  rfl
/-- Predicate asserting that $A$ has parabolic $s$-density $d$ at $p$, i.e.
$\lim_{r \to 0^+} (2 r)^{-s} \mathcal{H}^s(A \cap B(p, r)) = d$. -/
def HasParabolicDensity (s : ℝ) (A : Set (ParabolicSpace n)) (p : ParabolicSpace n)
    (d : ℝ≥0∞) : Prop :=
  Tendsto (fun r : ℝ ↦ μH[s] (A ∩ closedBall p r) / ENNReal.ofReal (2 * r) ^ s) (𝓝[>] 0) (𝓝 d)
/-- Explicit unfolding formula for `ParabolicSpace.HasParabolicDensity`. -/
theorem hasParabolicDensity_def (s : ℝ) (A : Set (ParabolicSpace n)) (p : ParabolicSpace n)
    (d : ℝ≥0∞) :
    HasParabolicDensity s A p d =
      Tendsto (fun r : ℝ ↦ μH[s] (A ∩ closedBall p r) / ENNReal.ofReal (2 * r) ^ s)
        (𝓝[>] 0) (𝓝 d) := rfl
@[simp, grind =] theorem hasParabolicDensity_iff {s : ℝ} {A : Set (ParabolicSpace n)}
    {p : ParabolicSpace n} {d : ℝ≥0∞} :
    HasParabolicDensity s A p d ↔
      Tendsto (fun r : ℝ ↦ μH[s] (A ∩ closedBall p r) / ENNReal.ofReal (2 * r) ^ s)
        (𝓝[>] 0) (𝓝 d) := Iff.rfl
/-- The parabolic $s$-density $\Theta^s(A, p)$, coinciding with the common value of
$\Theta^{*s}(A, p)$ and $\Theta_*^s(A, p)$ whenever they agree. -/
noncomputable def density (s : ℝ) (A : Set (ParabolicSpace n)) (p : ParabolicSpace n) : ℝ≥0∞ :=
  upperDensity s A p
/-- Explicit unfolding formula for `ParabolicSpace.density`. -/
theorem density_def (s : ℝ) (A : Set (ParabolicSpace n)) (p : ParabolicSpace n) :
    density s A p = upperDensity s A p := rfl
@[simp] theorem upperDensity_empty (s : ℝ) (p : ParabolicSpace n) :
    upperDensity s (∅ : Set (ParabolicSpace n)) p = 0 := by simp [upperDensity_def]
@[simp] theorem lowerDensity_empty (s : ℝ) (p : ParabolicSpace n) :
    lowerDensity s (∅ : Set (ParabolicSpace n)) p = 0 := by simp [lowerDensity_def]
/-- Lower parabolic $s$-density is always at most upper parabolic $s$-density. -/
theorem lowerDensity_le_upperDensity (s : ℝ) (A : Set (ParabolicSpace n)) (p : ParabolicSpace n) :
    lowerDensity s A p ≤ upperDensity s A p := liminf_le_limsup
/-- Monotonicity of `upperDensity s` in the set argument. -/
theorem upperDensity_mono (s : ℝ) {A B : Set (ParabolicSpace n)} (hAB : A ⊆ B)
    (p : ParabolicSpace n) : upperDensity s A p ≤ upperDensity s B p :=
  limsup_le_limsup (Eventually.of_forall fun _ ↦
    ENNReal.div_le_div_right (measure_mono (inter_subset_inter_left _ hAB)) _)
/-- Monotonicity of `lowerDensity s` in the set argument. -/
theorem lowerDensity_mono (s : ℝ) {A B : Set (ParabolicSpace n)} (hAB : A ⊆ B)
    (p : ParabolicSpace n) : lowerDensity s A p ≤ lowerDensity s B p :=
  liminf_le_liminf (Eventually.of_forall fun _ ↦
    ENNReal.div_le_div_right (measure_mono (inter_subset_inter_left _ hAB)) _)
/-- If `HasParabolicDensity s A p d`, then `upperDensity s A p = d`. -/
theorem HasParabolicDensity.upperDensity_eq {s : ℝ} {A : Set (ParabolicSpace n)}
    {p : ParabolicSpace n} {d : ℝ≥0∞} (h : HasParabolicDensity s A p d) :
    upperDensity s A p = d := Tendsto.limsup_eq h
/-- If `HasParabolicDensity s A p d`, then `lowerDensity s A p = d`. -/
theorem HasParabolicDensity.lowerDensity_eq {s : ℝ} {A : Set (ParabolicSpace n)}
    {p : ParabolicSpace n} {d : ℝ≥0∞} (h : HasParabolicDensity s A p d) :
    lowerDensity s A p = d := Tendsto.liminf_eq h
/-- If `HasParabolicDensity s A p d`, then `density s A p = d`. -/
theorem HasParabolicDensity.density_eq {s : ℝ} {A : Set (ParabolicSpace n)}
    {p : ParabolicSpace n} {d : ℝ≥0∞} (h : HasParabolicDensity s A p d) :
    density s A p = d := h.upperDensity_eq
/-- Characterization of `HasParabolicDensity`: $(2r)^{-s} \mathcal{H}^s(A \cap B(p, r)) \to d$ if
and only if $\Theta_*^s(A, p) = d$ and $\Theta^{*s}(A, p) = d$. -/
theorem hasParabolicDensity_iff_lowerDensity_eq_and_upperDensity_eq {s : ℝ}
    {A : Set (ParabolicSpace n)} {p : ParabolicSpace n} {d : ℝ≥0∞} :
    HasParabolicDensity s A p d ↔ lowerDensity s A p = d ∧ upperDensity s A p = d :=
  ⟨fun h ↦ ⟨h.lowerDensity_eq, h.upperDensity_eq⟩,
    fun ⟨hlo, hhi⟩ ↦ tendsto_of_le_liminf_of_limsup_le hlo.symm.le hhi.le⟩
/-- Whenever the upper and lower $s$-densities agree, $A$ has parabolic $s$-density equal to
`density s A p`. -/
theorem hasParabolicDensity_density_of_upperDensity_eq_lowerDensity {s : ℝ}
    {A : Set (ParabolicSpace n)} {p : ParabolicSpace n}
    (heq : upperDensity s A p = lowerDensity s A p) :
    HasParabolicDensity s A p (density s A p) :=
  hasParabolicDensity_iff_lowerDensity_eq_and_upperDensity_eq.2 ⟨heq.symm, rfl⟩

/-- Lower bound $2^{-s} \le \Theta^{*s}(A, p)$ at $\mathcal{H}^s$-almost every $p \in A$ for any
$\mathcal{H}^s$-null-measurable set $A \subseteq \mathbb{P}^n$ with $\mathcal{H}^s(A) < \infty$. -/
theorem ae_le_upperDensity_of_nullMeasurableSet {s : ℝ} {A : Set (ParabolicSpace n)}
    (hA : NullMeasurableSet A μH[s]) (hAfin : μH[s] A ≠ ⊤) :
    ∀ᵐ p ∂μH[s], p ∈ A → ENNReal.ofReal ((2 : ℝ) ^ (-s)) ≤ upperDensity s A p := by
  let μ : Measure (ParabolicSpace n) := μH[s].restrict A
  let c : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) * (2 : ℝ) ^ (-s))
  let B : ℕ → Set (ParabolicSpace n) := fun k ↦ {p | p ∈ A ∧ upperDensity s A p < c k}
  have hB_null : ∀ k : ℕ, μH[s] (B k) = 0 := fun k ↦ by
    have hk_pos : 0 < (k : ℝ) + 2 := by positivity
    have hk_inv_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
    have hk_sub_pos : 0 < 1 - 1 / ((k : ℝ) + 2) := by
      linarith [(div_lt_one hk_pos).2 (by linarith [Nat.cast_nonneg (α := ℝ) k] : 1 < (k : ℝ) + 2)]
    have hc_pos : 0 < c k := ENNReal.ofReal_pos.2 (mul_pos hk_sub_pos (by positivity))
    have hev : ∀ p ∈ B k, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        μ (closedBall p r) ≤ c k * ENNReal.ofReal (2 * r) ^ s := fun p hp ↦ by
      filter_upwards [self_mem_nhdsWithin, eventually_lt_of_limsup_lt hp.2] with r (hr : 0 < r) hlt
      have hbase0 : ENNReal.ofReal (2 * r) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
      have hden0 : ENNReal.ofReal (2 * r) ^ s ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (by positivity)) ENNReal.ofReal_ne_top).ne'
      have hdentop : ENNReal.ofReal (2 * r) ^ s ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_ne_zero hbase0 ENNReal.ofReal_ne_top
      rw [Measure.restrict_apply measurableSet_closedBall, inter_comm]
      exact ((ENNReal.div_lt_iff (Or.inl hden0) (Or.inl hdentop)).1 hlt).le
    have hle := Measure.measure_le_mul_hausdorffMeasure μ hc_pos.ne' ENNReal.ofReal_ne_top hev
    have hsub : B k ⊆ A := fun _ hp ↦ hp.1
    rw [Measure.restrict_apply₀' hA, inter_eq_left.2 hsub] at hle
    have hB_fin : μH[s] (B k) ≠ ⊤ := ne_top_of_le_ne_top hAfin (measure_mono hsub)
    have hfac_lt : (2 : ℝ≥0∞) ^ s * c k < 1 := by
      rw [show (2 : ℝ≥0∞) ^ s = ENNReal.ofReal ((2 : ℝ) ^ s) by
        rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos two_pos],
        ← ENNReal.ofReal_mul (by positivity)]
      have halg : (2 : ℝ) ^ s * ((1 - 1 / ((k : ℝ) + 2)) * (2 : ℝ) ^ (-s)) =
          1 - 1 / ((k : ℝ) + 2) := by
        calc (2 : ℝ) ^ s * ((1 - 1 / ((k : ℝ) + 2)) * (2 : ℝ) ^ (-s))
            = (1 - 1 / ((k : ℝ) + 2)) * ((2 : ℝ) ^ s * (2 : ℝ) ^ (-s)) := by ring
          _ = 1 - 1 / ((k : ℝ) + 2) := by
                rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      rw [halg, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by linarith)
    by_contra hne
    have hstrict := ENNReal.mul_lt_mul_right hne hB_fin hfac_lt
    rw [mul_one, mul_comm] at hstrict; exact hstrict.not_ge hle
  have hc_tend : Tendsto c atTop (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (-s)))) := by
    have hreal : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * (2 : ℝ) ^ (-s))
        atTop (𝓝 ((1 - 0) * (2 : ℝ) ^ (-s))) := by
      refine (tendsto_const_nhds.sub ?_).mul tendsto_const_nhds
      exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun k ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    rw [sub_zero, one_mul] at hreal
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  filter_upwards [ae_all_iff.2 fun k ↦ measure_eq_zero_iff_ae_notMem.1 (hB_null k)]
    with p hpB hpA
  refine le_of_tendsto hc_tend (Eventually.of_forall fun k ↦ ?_)
  have hk := hpB k; simp only [B, mem_ofPred_eq, hpA, true_and, not_lt] at hk; exact hk

/-- Upper bound $\Theta^{*s}(A, p) \le 1$ at $\mathcal{H}^s$-almost every $p \in A$ ($s \ge 0$) for
any $\mathcal{H}^s$-null-measurable set $A \subseteq \mathbb{P}^n$ with
$\mathcal{H}^s(A) < \infty$. -/
theorem ae_upperDensity_le_one_of_nullMeasurableSet {s : ℝ} (hs : 0 ≤ s)
    {A : Set (ParabolicSpace n)} (hA : NullMeasurableSet A μH[s]) (hAfin : μH[s] A ≠ ⊤) :
    ∀ᵐ p ∂μH[s], p ∈ A → upperDensity s A p ≤ 1 := by
  filter_upwards [MeasureTheory.ae_limsup_hausdorffMeasure_inter_closedBall_div_le_one hs hA hAfin]
    with p hp hpA
  refine (?_ : upperDensity s A p = _).trans_le (hp hpA)
  refine Filter.limsup_congr ?_
  filter_upwards [self_mem_nhdsWithin] with r (_ : 0 < r)
  rw [inter_comm, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
/-- Two-sided upper $s$-density bounds $2^{-s} \le \Theta^{*s}(A, p) \le 1$ at
$\mathcal{H}^s$-almost every $p \in A$ ($s \ge 0$) for any $\mathcal{H}^s$-null-measurable set
$A \subseteq \mathbb{P}^n$ with $\mathcal{H}^s(A) < \infty$. -/
theorem ae_upperDensity_bounds_of_nullMeasurableSet {s : ℝ} (hs : 0 ≤ s)
    {A : Set (ParabolicSpace n)} (hA : NullMeasurableSet A μH[s]) (hAfin : μH[s] A ≠ ⊤) :
    ∀ᵐ p ∂μH[s], p ∈ A →
      ENNReal.ofReal ((2 : ℝ) ^ (-s)) ≤ upperDensity s A p ∧ upperDensity s A p ≤ 1 := by
  filter_upwards [ae_le_upperDensity_of_nullMeasurableSet hA hAfin,
    ae_upperDensity_le_one_of_nullMeasurableSet hs hA hAfin] with p hlo hhi hpA
  exact ⟨hlo hpA, hhi hpA⟩
/-- Zero parabolic $s$-density $\Theta^s(A, p) = 0$ at $\mathcal{H}^s$-almost every
$p \in \mathbb{P}^n \setminus A$ ($s \ge 0$) for any $\mathcal{H}^s$-null-measurable set
$A \subseteq \mathbb{P}^n$ with $\mathcal{H}^s(A) < \infty$. -/
theorem ae_hasParabolicDensity_zero_compl_of_nullMeasurableSet {s : ℝ} (hs : 0 ≤ s)
    {A : Set (ParabolicSpace n)} (hA : NullMeasurableSet A μH[s]) (hAfin : μH[s] A ≠ ⊤) :
    ∀ᵐ p ∂μH[s], p ∉ A → HasParabolicDensity s A p 0 :=
  TauCeti.ae_tendsto_hausdorffMeasure_inter_closedBall_div hs hA hAfin
/-- Vanishing upper $s$-density $\Theta^{*s}(A, p) = 0$ at $\mathcal{H}^s$-almost every
$p \in \mathbb{P}^n \setminus A$ ($s \ge 0$) for any $\mathcal{H}^s$-null-measurable set
$A \subseteq \mathbb{P}^n$ with $\mathcal{H}^s(A) < \infty$. -/
theorem ae_upperDensity_eq_zero_compl_of_nullMeasurableSet {s : ℝ} (hs : 0 ≤ s)
    {A : Set (ParabolicSpace n)} (hA : NullMeasurableSet A μH[s]) (hAfin : μH[s] A ≠ ⊤) :
    ∀ᵐ p ∂μH[s], p ∉ A → upperDensity s A p = 0 := by
  filter_upwards [ae_hasParabolicDensity_zero_compl_of_nullMeasurableSet hs hA hAfin]
    with p hp hpA
  exact (hp hpA).upperDensity_eq
/-- Parabolic $s$-density theorem for $\mathcal{H}^s$-null-measurable sets of finite
$\mathcal{H}^s$ measure ($s \ge 0$):
(1) $2^{-s} \le \Theta^{*s}(A, p) \le 1$ for $\mathcal{H}^s$-almost all $p \in A$;
(2) $\Theta^{*s}(A, p) = 0$ for $\mathcal{H}^s$-almost all $p \notin A$. -/
theorem ae_upperDensity_bounds_and_eq_zero_of_nullMeasurableSet {s : ℝ} (hs : 0 ≤ s)
    {A : Set (ParabolicSpace n)} (hA : NullMeasurableSet A μH[s]) (hAfin : μH[s] A ≠ ⊤) :
    (∀ᵐ p ∂μH[s], p ∈ A →
      ENNReal.ofReal ((2 : ℝ) ^ (-s)) ≤ upperDensity s A p ∧ upperDensity s A p ≤ 1) ∧
    (∀ᵐ p ∂μH[s], p ∉ A → upperDensity s A p = 0) :=
  ⟨ae_upperDensity_bounds_of_nullMeasurableSet hs hA hAfin,
    ae_upperDensity_eq_zero_compl_of_nullMeasurableSet hs hA hAfin⟩
/-- Borel-measurable specialization of the two-sided upper $s$-density bounds on $A$ ($s \ge 0$). -/
theorem ae_upperDensity_bounds {s : ℝ} (hs : 0 ≤ s) {A : Set (ParabolicSpace n)}
    (hA : MeasurableSet A) (hAfin : μH[s] A ≠ ⊤) :
    ∀ᵐ p ∂μH[s], p ∈ A →
      ENNReal.ofReal ((2 : ℝ) ^ (-s)) ≤ upperDensity s A p ∧ upperDensity s A p ≤ 1 :=
  ae_upperDensity_bounds_of_nullMeasurableSet hs hA.nullMeasurableSet hAfin
/-- Borel-measurable specialization of vanishing upper $s$-density outside $A$ ($s \ge 0$). -/
theorem ae_upperDensity_eq_zero_compl {s : ℝ} (hs : 0 ≤ s) {A : Set (ParabolicSpace n)}
    (hA : MeasurableSet A) (hAfin : μH[s] A ≠ ⊤) :
    ∀ᵐ p ∂μH[s], p ∉ A → upperDensity s A p = 0 :=
  ae_upperDensity_eq_zero_compl_of_nullMeasurableSet hs hA.nullMeasurableSet hAfin
/-- Borel-measurable specialization of the parabolic $s$-density theorem ($s \ge 0$):
(1) $2^{-s} \le \Theta^{*s}(A, p) \le 1$ for $\mathcal{H}^s$-almost all $p \in A$;
(2) $\Theta^{*s}(A, p) = 0$ for $\mathcal{H}^s$-almost all $p \notin A$. -/
theorem ae_upperDensity_bounds_and_eq_zero {s : ℝ} (hs : 0 ≤ s) {A : Set (ParabolicSpace n)}
    (hA : MeasurableSet A) (hAfin : μH[s] A ≠ ⊤) :
    (∀ᵐ p ∂μH[s], p ∈ A →
      ENNReal.ofReal ((2 : ℝ) ^ (-s)) ≤ upperDensity s A p ∧ upperDensity s A p ≤ 1) ∧
    (∀ᵐ p ∂μH[s], p ∉ A → upperDensity s A p = 0) :=
  ae_upperDensity_bounds_and_eq_zero_of_nullMeasurableSet hs hA.nullMeasurableSet hAfin
end Densities

end ParabolicSpace

end Papers.arxiv_2103_16401
