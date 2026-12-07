module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James V. Burke, Qiuying Lin, "Convergence
   of the Gradient Sampling Algorithm on Directionally Lipschitz Functions", arXiv:2107.04918,
   https://arxiv.org/abs/2107.04918. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2107_04918.GradientHullLimits

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Local Pointedness, Regular Subgradient Inclusion, and Subdifferential Approximation

Formalizes the remainder of Section 2.4 (`lem:loc pointedness` through `lem:basic proj hyp1`,
lines 988–1266) of Burke and Lin (`arXiv:2107.04918`):

1. **Metric projection onto closed convex sets**: `projConvex` and its variational inequality.
2. **Local pointedness (`lem:loc pointedness`)**: `exists_local_isPointedCone` showing that
   pointedness of `∂^∞ f(x)` and `G_δ(x)^∞` persists on a neighborhood of `x̄` and small radii.
3. **Regular subgradients and subdifferential approximation (`lem:grad and rsg`,
   `thm:grad approx`)**: `IsACOnSegmentsOn`, `innerFrechetSubdiff_subset_gradHull`,
   `innerErealClarkeSubdiff_eq_iInter_gradHull`, and
   `innerErealClarkeHorizonSubdiff_eq_iInter_horizonCone_gradHull`.
4. **Approximate directions of steepest descent (`lem:basic proj hyp1`)**:
   `exists_gradHull_inner_gt_mul_norm_sq` establishing `⟪v, u⟫ > β ‖u‖²` for near-minimal-norm
   elements `u, v ∈ G_η(x̄)` whenever `0 ∉ ∂̄ f(x̄) ≠ ∅` and
   `-proj_{∂̄ f(x̄)}(0) ∈ int(∂̄^∞ f(x̄))^*`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2107_04918

/-! ### Metric Projection onto Closed Convex Sets -/

section ConvexProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Metric projection `proj_C(z)` of `z : H` onto a nonempty closed convex subset `C : Set H`. -/
@[expose]
noncomputable def projConvex [FiniteDimensional ℝ H] (C : Set H) (z : H) : H := by
  classical
  exact if h : C.Nonempty ∧ IsClosed C ∧ Convex ℝ C then
    Classical.choose (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1.isComplete h.2.2 z)
  else z

lemma projConvex_mem [FiniteDimensional ℝ H] {C : Set H}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (hne : C.Nonempty) (z : H) :
    projConvex C z ∈ C := by
  classical
  have h : C.Nonempty ∧ IsClosed C ∧ Convex ℝ C := ⟨hne, hclosed, hconv⟩
  have hp : projConvex C z = Classical.choose
      (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1.isComplete h.2.2 z) := by
    unfold projConvex
    exact dite_eq_left h
  rw [hp]
  exact (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1.isComplete h.2.2 z)).1

lemma inner_sub_projConvex_le_zero [FiniteDimensional ℝ H] {C : Set H}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (hne : C.Nonempty) (z : H)
    {y : H} (hy : y ∈ C) :
    ⟪z - projConvex C z, y - projConvex C z⟫_ℝ ≤ 0 := by
  classical
  have h : C.Nonempty ∧ IsClosed C ∧ Convex ℝ C := ⟨hne, hclosed, hconv⟩
  have hspec := Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1.isComplete h.2.2 z)
  have hp : projConvex C z = Classical.choose
      (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1.isComplete h.2.2 z) := by
    unfold projConvex
    exact dite_eq_left h
  rw [hp]
  exact (norm_eq_iInf_iff_real_inner_le_zero hconv hspec.1).1 hspec.2 y hy

lemma dist_projConvex_eq_infDist [FiniteDimensional ℝ H] {C : Set H}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (hne : C.Nonempty) (z : H) :
    dist z (projConvex C z) = Metric.infDist z C := by
  refine le_antisymm ?_ (Metric.infDist_le_dist_of_mem (projConvex_mem hclosed hconv hne z))
  rw [Metric.le_infDist hne]
  intro y hy
  rw [dist_eq_norm, dist_eq_norm]
  have hpy := inner_sub_projConvex_le_zero hclosed hconv hne z hy
  have hsq : ‖z - projConvex C z‖ ^ 2 ≤ ‖z - y‖ ^ 2 := by
    have hdecomp : z - y = (z - projConvex C z) - (y - projConvex C z) := by abel
    have hnorm_sub : ‖(z - projConvex C z) - (y - projConvex C z)‖ ^ 2 =
        ‖z - projConvex C z‖ ^ 2 - 2 * ⟪z - projConvex C z, y - projConvex C z⟫_ℝ +
          ‖y - projConvex C z‖ ^ 2 :=
      norm_sub_sq_real _ _
    rw [hdecomp, hnorm_sub]
    have hnn : 0 ≤ ‖y - projConvex C z‖ ^ 2 := sq_nonneg _
    nlinarith
  nlinarith [norm_nonneg (z - projConvex C z), norm_nonneg (z - y)]

lemma eq_projConvex_of_norm_le_infDist [FiniteDimensional ℝ H] {C : Set H}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) {u : H} (hu : u ∈ C)
    (hle : ‖u‖ ≤ Metric.infDist 0 C) :
    u = projConvex C 0 := by
  have hne : C.Nonempty := ⟨u, hu⟩
  let p := projConvex C 0
  have hp_norm : ‖p‖ = Metric.infDist 0 C := by
    simpa [p, dist_zero_left] using dist_projConvex_eq_infDist hclosed hconv hne 0
  have hinner : ‖p‖ ^ 2 ≤ ⟪u, p⟫_ℝ := by
    have h1 := inner_sub_projConvex_le_zero hclosed hconv hne 0 hu
    simp only [zero_sub] at h1
    rw [inner_neg_left, neg_nonpos, inner_sub_right] at h1
    rw [real_inner_comm u (projConvex C 0), real_inner_self_eq_norm_sq, sub_nonneg] at h1
    exact h1
  have hsq : ‖u - p‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real]
    nlinarith [norm_nonneg u, norm_nonneg p]
  have hnorm0 : ‖u - p‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (u - p)]) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)

end ConvexProjection

/-! ### Absolute Continuity on Line Segments -/

section ACOnSegments

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A function `f : E → ℝ` is *absolutely continuous on line segments* in `U : Set E` if for
every `x y : E` with `segment ℝ x y ⊆ U`, the restriction `s ↦ f (x + s • (y - x))` is
absolutely continuous on `[0, 1]`. -/
@[expose]
def IsACOnSegmentsOn (f : E → ℝ) (U : Set E) : Prop :=
  ∀ ⦃x y : E⦄, segment ℝ x y ⊆ U →
    AbsolutelyContinuousOnInterval (fun s : ℝ ↦ f (x + s • (y - x))) 0 1

end ACOnSegments

/-! ### Local Pointedness (`lem:loc pointedness`), Subgradient Inclusion (`lem:grad and rsg`),
and Subdifferential Approximation (`thm:grad approx`, `lem:basic proj hyp1`) -/

section SubdifferentialApproximation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma innerHorizonSubdiff_outerSemicontinuousAt {f : H → ℝ} {V : Set H} {xbar ubar : H}
    (hV_open : IsOpen V) (hxbar_V : xbar ∈ V) (hf_cont : ContinuousOn f V)
    {x u : ℕ → H} (hx_lim : Tendsto x atTop (𝓝 xbar)) (hu_lim : Tendsto u atTop (𝓝 ubar))
    (hu_mem : ∀ k, u k ∈ VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (f z : EReal)) (x k)) :
    ubar ∈ VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (f z : EReal)) xbar := by
  let F : H → EReal := fun z ↦ (f z : EReal)
  have hf_at : ContinuousAt f xbar := hf_cont.continuousAt (hV_open.mem_nhds hxbar_V)
  have hdiag : ∀ k : ℕ, ∃ (z g : H) (t : ℝ),
      0 < t ∧ t < 1 / ((k : ℝ) + 1) ∧
      g ∈ VariationalAnalysis.innerFrechetSubdiff F z ∧
      ‖z - x k‖ < 1 / ((k : ℝ) + 1) ∧
      ‖t • g - u k‖ < 1 / ((k : ℝ) + 1) := by
    intro k
    have hk_pos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hk := hu_mem k
    rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff,
      VariationalAnalysis.mem_horizonSubdiff_iff] at hk
    obtain ⟨_, _, zk, gk, tk, htk_pos, htk_lim, hgk_reg, hzk_lim, _, htg_lim⟩ := hk
    have hev : ∀ᶠ m in atTop, tk m < 1 / ((k : ℝ) + 1) ∧
        dist (zk m) (x k) < 1 / ((k : ℝ) + 1) ∧
        dist (tk m • gk m) (innerSL ℝ (u k)) < 1 / ((k : ℝ) + 1) :=
      (htk_lim.eventually (Iio_mem_nhds hk_pos)).and
        ((hzk_lim.eventually (Metric.ball_mem_nhds (x k) hk_pos)).and
          (htg_lim.eventually (Metric.ball_mem_nhds (innerSL ℝ (u k)) hk_pos)))
    obtain ⟨m, htm_lt, hzm_dist, htgm_dist⟩ := hev.exists
    rw [dist_eq_norm] at hzm_dist htgm_dist
    let g_vec : H := (InnerProductSpace.toDual ℝ H).symm (gk m)
    have hgk_eq : innerSL ℝ g_vec = gk m := (InnerProductSpace.toDual ℝ H).apply_symm_apply (gk m)
    have htg_eq : ‖tk m • g_vec - u k‖ = ‖tk m • gk m - innerSL ℝ (u k)‖ := by
      have hlin : innerSL ℝ (tk m • g_vec - u k) = tk m • gk m - innerSL ℝ (u k) := by
        rw [map_sub, map_smul, hgk_eq]
      rw [← hlin]
      exact ((InnerProductSpace.toDual ℝ H).norm_map _).symm
    refine ⟨zk m, g_vec, tk m, htk_pos m, htm_lt, ?_, hzm_dist, htg_eq ▸ htgm_dist⟩
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, hgk_eq]
    exact hgk_reg m
  choose z g t ht_pos ht_lt hg_reg hz_dist htg_dist using hdiag
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (g := fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
      (fun k ↦ (ht_pos k).le) (fun k ↦ (ht_lt k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hz_lim : Tendsto z atTop (𝓝 xbar) := by
    have hdiff : Tendsto (fun k ↦ z k - x k) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (g := fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
          (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa using (hz_dist k).le)
          tendsto_one_div_add_atTop_nhds_zero_nat)
    have heq : z = fun k ↦ (z k - x k) + x k := by ext k; abel
    rw [heq]; simpa using hdiff.add hx_lim
  have htg_lim : Tendsto (fun k ↦ t k • innerSL ℝ (g k)) atTop (𝓝 (innerSL ℝ ubar)) := by
    have hvec_lim : Tendsto (fun k ↦ t k • g k) atTop (𝓝 ubar) := by
      have hdiff : Tendsto (fun k ↦ t k • g k - u k) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.2
          (squeeze_zero (g := fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
            (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa using (htg_dist k).le)
            tendsto_one_div_add_atTop_nhds_zero_nat)
      have heq : (fun k ↦ t k • g k) = fun k ↦ (t k • g k - u k) + u k := by ext k; abel
      rw [heq]; simpa using hdiff.add hu_lim
    have heq : (fun k ↦ t k • innerSL ℝ (g k)) = fun k ↦ innerSL ℝ (t k • g k) := by
      ext k w; simp [innerSL_apply_apply]
    rw [heq]
    exact ((innerSL ℝ).continuous.tendsto ubar).comp hvec_lim
  rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff, VariationalAnalysis.mem_horizonSubdiff_iff]
  exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, z, fun k ↦ innerSL ℝ (g k), t, ht_pos, ht_lim,
    fun k ↦ VariationalAnalysis.mem_innerFrechetSubdiff_iff.1 (hg_reg k), hz_lim,
    by simpa [F, Function.comp_def] using hf_at.tendsto.comp hz_lim, htg_lim⟩

omit [CompleteSpace H] in
private lemma exists_caratheodory_null_of_not_isPointedCone [FiniteDimensional ℝ H]
    {K : Set H} (hcone : IsCone K) (hnot : ¬ IsPointedCone K) :
    ∃ (α : Fin (Module.finrank ℝ H + 1) → ℝ) (u : Fin (Module.finrank ℝ H + 1) → H),
      (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧
      (∀ i, u i ∈ K ∩ Metric.sphere (0 : H) 1) ∧ ∑ i, α i • u i = 0 := by
  classical
  rw [isPointedCone_iff] at hnot
  push Not at hnot
  obtain ⟨m, w, hm, hwK, hiff⟩ := hnot hcone
  have hex_sum : ∑ i, w i = 0 ∧ ∃ i : Fin m, w i ≠ 0 := by
    rcases hiff with ⟨hsum0, hex⟩ | ⟨hsum_ne, hall0⟩
    · exact ⟨hsum0, hex⟩
    · exfalso; exact hsum_ne (Finset.sum_eq_zero fun i _ ↦ hall0 i)
  obtain ⟨hsum0, i₀, hi₀⟩ := hex_sum
  let S : Finset (Fin m) := Finset.univ.filter (fun i ↦ w i ≠ 0)
  let N : ℝ := ∑ i ∈ S, ‖w i‖
  have hN_pos : 0 < N := by
    have hi₀_mem : i₀ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀⟩
    exact lt_of_lt_of_le (norm_pos_iff.2 hi₀)
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (w j)) hi₀_mem)
  have h0_mem : (0 : H) ∈ convexHull ℝ (K ∩ Metric.sphere (0 : H) 1) := by
    rw [mem_convexHull_iff_exists_fintype]
    refine ⟨S, inferInstance, fun s ↦ ‖w s.1‖ / N, fun s ↦ ‖w s.1‖⁻¹ • w s.1,
      fun s ↦ div_nonneg (norm_nonneg _) hN_pos.le, ?_, fun s ↦ ?_, ?_⟩
    · rw [← Finset.sum_div, Finset.sum_coe_sort S (fun i ↦ ‖w i‖), div_self hN_pos.ne']
    · have hs_ne : w s.1 ≠ 0 := (Finset.mem_filter.1 s.2).2
      refine ⟨hcone.2 _ (hwK s.1) _ (inv_nonneg.2 (norm_nonneg _)), ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hs_ne)]
    · rw [Finset.sum_coe_sort S (fun i ↦ (‖w i‖ / N) • (‖w i‖⁻¹ • w i))]
      have hterm : ∑ i ∈ S, (‖w i‖ / N) • (‖w i‖⁻¹ • w i) = ∑ i ∈ S, N⁻¹ • w i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_ne : w i ≠ 0 := (Finset.mem_filter.1 hi).2
        rw [div_eq_mul_inv, mul_comm, ← mul_smul, mul_assoc,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hi_ne), mul_one]
      rw [hterm, ← Finset.smul_sum]
      have hS_sum : ∑ i ∈ S, w i = ∑ i, w i := by
        refine Finset.sum_subset
          (Finset.filter_subset (fun i ↦ w i ≠ 0) Finset.univ) fun i _ hi ↦ ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        exact hi
      rw [hS_sum, hsum0, smul_zero]
  exact exists_caratheodory_combo h0_mem

private lemma gradHull_nonempty_of_ball_subset [MeasureSpace H]
    [(volume : Measure H).IsAddHaarMeasure]
    {f : H → ℝ} {V Q : Set H} (hQ_full : volume (V \ Q) = 0)
    {x : H} {δ : ℝ} (hδ : 0 < δ) (hsub : Metric.ball x δ ⊆ V) :
    (gradHull f Q δ x).Nonempty := by
  have hne : (Metric.ball x δ ∩ Q).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hdiff_sub : Metric.ball x δ ⊆ V \ Q := fun w hw ↦
      ⟨hsub hw, fun hwQ ↦ by
        have : w ∈ (∅ : Set H) := hemp ▸ ⟨hw, hwQ⟩
        exact this⟩
    exact (Metric.measure_ball_pos volume x hδ).ne' (measure_mono_null hdiff_sub hQ_full)
  obtain ⟨y₀, hy₀_ball, hy₀_Q⟩ := hne
  exact ⟨gradient f y₀, gradient_mem_gradHull f Q hy₀_ball hy₀_Q⟩

/-- **Lemma `lem:loc pointedness`** (Pointedness of `∂^∞ f(x)` is a local property):
if `f : H → ℝ` is continuous near `x̄`, differentiable on a full-measure subset `Q` of a
neighborhood `V` of `x̄`, and `∂^∞ f(x̄)` is pointed, then:
(i) `∂^∞ f(x)` is pointed for all `x` in a closed ball around `x̄`;
(ii) `G_δ(x̄)^∞` is pointed for all `δ ∈ (0, δ̄]`;
(iii) both `∂^∞ f(x)` and `G_δ(x)^∞` are pointed for all `x ∈ closedBall x̄ ε` and `δ ∈ (0, δ̄)`. -/
theorem exists_local_isPointedCone [FiniteDimensional ℝ H] [MeasureSpace H]
    [(volume : Measure H).IsAddHaarMeasure]
    {f : H → ℝ} {V Q : Set H} {xbar : H}
    (hV_open : IsOpen V) (hxbar_V : xbar ∈ V) (hf_cont : ContinuousOn f V)
    (hQ_full : volume (V \ Q) = 0)
    (hQ_diff : ∀ y ∈ Q, DifferentiableAt ℝ f y)
    (hpt : IsPointedCone (VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (f z : EReal)) xbar)) :
    (∃ ε > 0, ∀ x ∈ Metric.closedBall xbar ε,
      IsPointedCone (VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (f z : EReal)) x)) ∧
    (∃ δbar > 0, ∀ δ ∈ Ioc 0 δbar,
      IsPointedCone (horizonCone (gradHull f Q δ xbar))) ∧
    (∃ ε > 0, ∃ δbar > 0, ∀ x ∈ Metric.closedBall xbar ε, ∀ δ ∈ Ioo 0 δbar,
      IsPointedCone (VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (f z : EReal)) x) ∧
      IsPointedCone (horizonCone (gradHull f Q δ x))) := by
  let d := Module.finrank ℝ H
  let F : H → EReal := fun z ↦ (f z : EReal)
  have hF_lsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt F xbar :=
    isLocallyLowerSemicontinuousAt_coe_of_continuousOn hV_open hxbar_V hf_cont
  obtain ⟨rV, hrV, hrV_sub⟩ := Metric.isOpen_iff.1 hV_open xbar hxbar_V
  have hpart1 : ∃ ε > 0, ∀ x ∈ Metric.closedBall xbar ε,
      IsPointedCone (VariationalAnalysis.innerHorizonSubdiff F x) := by
    by_contra hnot
    push Not at hnot
    choose x hx_mem hx_not using fun k : ℕ ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
    have hx_lim : Tendsto x atTop (𝓝 xbar) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (g := fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
          (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
      have hb := Metric.mem_closedBall.1 (hx_mem k)
      rwa [dist_eq_norm] at hb
    have hF_ev : ∀ᶠ k in atTop, VariationalAnalysis.IsLocallyLowerSemicontinuousAt F (x k) := by
      filter_upwards [hx_lim.eventually (Metric.ball_mem_nhds xbar hrV)] with k hk
      exact isLocallyLowerSemicontinuousAt_coe_of_continuousOn hV_open (hrV_sub hk) hf_cont
    obtain ⟨N, hN⟩ := eventually_atTop.1 hF_ev
    have hcara (k : ℕ) :=
      exists_caratheodory_null_of_not_isPointedCone
        (isCone_innerHorizonSubdiff_of_lsc (hN (k + N) (by omega)))
        (hx_not (k + N))
    choose α u hα_nn hα_sum hu_mem hsum0 using hcara
    have hα_mem_Icc (k : ℕ) : α k ∈ Set.pi univ (fun _ : Fin (d + 1) ↦ Icc (0 : ℝ) 1) := by
      intro i _
      refine ⟨hα_nn k i, ?_⟩
      rw [← hα_sum k]
      exact Finset.single_le_sum (fun j _ ↦ hα_nn k j) (Finset.mem_univ i)
    obtain ⟨αbar, _, φ, hφ, hα_lim⟩ :=
      (isCompact_univ_pi fun _ : Fin (d + 1) ↦ isCompact_Icc).tendsto_subseq hα_mem_Icc
    have hu_sph (k : ℕ) : u (φ k) ∈ Set.pi univ (fun _ : Fin (d + 1) ↦ Metric.sphere (0 : H) 1) :=
      fun i _ ↦ (hu_mem (φ k) i).2
    obtain ⟨ubar, hubar_sph, ψ, hψ, hu_lim⟩ :=
      (isCompact_univ_pi fun _ : Fin (d + 1) ↦ isCompact_sphere (0 : H) 1).tendsto_subseq hu_sph
    let ns : ℕ → ℕ := fun k ↦ φ (ψ k) + N
    have hns_top : Tendsto ns atTop atTop :=
      (tendsto_add_atTop_nat N).comp
        ((StrictMono.tendsto_atTop hφ).comp (StrictMono.tendsto_atTop hψ))
    have hubar_hzn (i : Fin (d + 1)) : ubar i ∈ VariationalAnalysis.innerHorizonSubdiff F xbar :=
      innerHorizonSubdiff_outerSemicontinuousAt hV_open hxbar_V hf_cont
        (hx_lim.comp hns_top) (((continuous_apply i).tendsto ubar).comp hu_lim)
        fun k ↦ (hu_mem (φ (ψ k)) i).1
    have hαbar_nn (i : Fin (d + 1)) : 0 ≤ αbar i :=
      ge_of_tendsto' (((continuous_apply i).tendsto αbar).comp hα_lim) fun k ↦ hα_nn (φ k) i
    have hαbar_sum : ∑ i, αbar i = 1 := by
      have h1 : Tendsto (fun k ↦ ∑ i, α (φ k) i) atTop (𝓝 (∑ i, αbar i)) :=
        tendsto_finset_sum_nhds_local Finset.univ fun i _ ↦
          ((continuous_apply i).tendsto αbar).comp hα_lim
      have hcongr : (fun k ↦ ∑ i, α (φ k) i) = fun _ ↦ (1 : ℝ) := funext fun k ↦ hα_sum (φ k)
      rw [hcongr] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hcomb_lim : ∑ i, αbar i • ubar i = 0 := by
      have h1 : Tendsto (fun k ↦ ∑ i, α (φ (ψ k)) i • u (φ (ψ k)) i) atTop
          (𝓝 (∑ i, αbar i • ubar i)) :=
        tendsto_finset_sum_nhds_local Finset.univ fun i _ ↦
          (((continuous_apply i).tendsto αbar).comp
            (hα_lim.comp (StrictMono.tendsto_atTop hψ))).smul
            (((continuous_apply i).tendsto ubar).comp hu_lim)
      have hcongr : (fun k ↦ ∑ i, α (φ (ψ k)) i • u (φ (ψ k)) i) = fun _ ↦ (0 : H) :=
        funext fun k ↦ hsum0 (φ (ψ k))
      rw [hcongr] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    let pad : Fin (d + 2) → H := Fin.snoc (fun i ↦ αbar i • ubar i) (0 : H)
    have hpad_mem (j : Fin (d + 2)) : pad j ∈ VariationalAnalysis.innerHorizonSubdiff F xbar :=
      Fin.lastCases (by dsimp [pad]; simp [(isCone_innerHorizonSubdiff_of_lsc hF_lsc).1])
        (fun i ↦ by
          dsimp [pad]; simp only [Fin.snoc_castSucc]
          exact (isCone_innerHorizonSubdiff_of_lsc hF_lsc).2 _ (hubar_hzn i) _ (hαbar_nn i)) j
    have hpad_sum : ∑ j, pad j = 0 := by
      rw [Fin.sum_univ_castSucc]; simpa [pad] using hcomb_lim
    have hpad0 := (hpt.2 (d + 2) pad (by omega) hpad_mem).1 hpad_sum
    obtain ⟨i₀, _, hi₀_pos⟩ : ∃ i ∈ Finset.univ, 0 < αbar i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i, αbar i = 0 := Finset.sum_eq_zero fun i _ ↦
        le_antisymm (hall i (Finset.mem_univ i)) (hαbar_nn i)
      linarith
    have h1 := hpad0 i₀.castSucc; simp only [pad, Fin.snoc_castSucc] at h1
    have hu0 : ubar i₀ = 0 := (smul_eq_zero.1 h1).resolve_left hi₀_pos.ne'
    have hsph := hubar_sph i₀ (mem_univ i₀)
    rw [hu0, Metric.mem_sphere, dist_self] at hsph
    norm_num at hsph
  have hclarke_pt : IsPointedCone (innerErealClarkeHorizonSubdiff F xbar) := by
    rw [innerErealClarkeHorizonSubdiff_eq_convexHull_of_isPointedCone hF_lsc hpt]
    refine ⟨isCone_convexHull_of_isCone (isCone_innerHorizonSubdiff_of_lsc hF_lsc),
      fun k w hk hw ↦ ⟨fun hsum ↦ ?_, fun hall ↦ Finset.sum_eq_zero fun i _ ↦ hall i⟩⟩
    choose ι _ c_i z_i hc_nn hc_sum hz_K hw_eq using
      fun i : Fin k ↦ mem_convexHull_iff_exists_fintype.1 (hw i)
    let P := Σ i : Fin k, ι i
    have hP_card : 2 ≤ Fintype.card P := by
      have hle_card : Fintype.card (Fin k) ≤ Fintype.card P :=
        Fintype.card_le_of_injective
          (fun i ↦ ⟨i, Classical.choice (by
            by_contra hemp
            have : IsEmpty (ι i) := ⟨fun j ↦ hemp ⟨j⟩⟩
            have hs := hc_sum i; simp at hs)⟩)
          (fun _ _ h ↦ (Sigma.mk.inj_iff.1 h).1)
      rw [Fintype.card_fin] at hle_card
      exact hk.trans hle_card
    let e := Fintype.equivFin P
    let terms : Fin (Fintype.card P) → H :=
      fun m ↦ c_i (e.symm m).1 (e.symm m).2 • z_i (e.symm m).1 (e.symm m).2
    have hterms_mem : ∀ m, terms m ∈ VariationalAnalysis.innerHorizonSubdiff F xbar := fun m ↦
      (isCone_innerHorizonSubdiff_of_lsc hF_lsc).2 _ (hz_K _ _) _ (hc_nn _ _)
    have hterms_sum : ∑ m : Fin (Fintype.card P), terms m = 0 := by
      rw [Equiv.sum_comp e.symm (fun p : P ↦ c_i p.1 p.2 • z_i p.1 p.2), Fintype.sum_sigma]
      simp_rw [hw_eq]; exact hsum
    have hall_zero := (hpt.2 (Fintype.card P) terms hP_card hterms_mem).1 hterms_sum
    intro i
    rw [← hw_eq i]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hz0 := hall_zero (e ⟨i, j⟩)
    dsimp [terms] at hz0
    rw [Equiv.symm_apply_apply] at hz0
    exact hz0
  have hinter_clarke := (isPointedCone_iff_inter_neg_eq_singleton_zero
    (convex_innerErealClarkeHorizonSubdiff F xbar)
    (isCone_innerErealClarkeHorizonSubdiff_of_nonempty
      ⟨0, innerHorizonSubdiff_subset_innerErealClarkeHorizonSubdiff hF_lsc
        (isCone_innerHorizonSubdiff_of_lsc hF_lsc).1⟩)).1 hclarke_pt
  have hpart2 : ∃ δbar > 0, ∀ δ ∈ Ioc 0 δbar,
      IsPointedCone (horizonCone (gradHull f Q δ xbar)) := by
    by_contra hnot
    push Not at hnot
    choose δ hδ_mem hδ_not using fun k : ℕ ↦ hnot (min (rV / 2) (1 / ((k : ℝ) + 1))) (by positivity)
    have hδ_lim : Tendsto δ atTop (𝓝 0) :=
      squeeze_zero (g := fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
        (fun k ↦ (hδ_mem k).1.le)
        (fun k ↦ (hδ_mem k).2.trans (min_le_right _ _))
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hex_u (k : ℕ) : ∃ u ∈ Metric.sphere (0 : H) 1,
        u ∈ horizonCone (gradHull f Q (δ k) xbar) ∧ -u ∈ horizonCone (gradHull f Q (δ k) xbar) := by
      have hne_G : (gradHull f Q (δ k) xbar).Nonempty :=
        gradHull_nonempty_of_ball_subset hQ_full (hδ_mem k).1
          ((Metric.ball_subset_ball ((hδ_mem k).2.trans
            ((min_le_left _ _).trans (by linarith)))).trans hrV_sub)
      have hcv := convex_horizonCone (convex_gradHull f Q (δ k) xbar)
      have hcn := isCone_horizonCone_of_nonempty hne_G
      have hiff := isPointedCone_iff_inter_neg_eq_singleton_zero hcv hcn
      have hinter_ne : horizonCone (gradHull f Q (δ k) xbar) ∩
          -horizonCone (gradHull f Q (δ k) xbar) ≠ {0} := fun h ↦ hδ_not k (hiff.2 h)
      obtain ⟨v, hv_inter, hv_ne⟩ : ∃ v ∈ horizonCone (gradHull f Q (δ k) xbar) ∩
          -horizonCone (gradHull f Q (δ k) xbar), v ≠ 0 := by
        by_contra hall; push Not at hall
        apply hinter_ne
        ext w
        refine ⟨fun hw ↦ mem_singleton_iff.2 (hall w hw), ?_⟩
        rintro rfl
        exact ⟨hcn.1, by simpa using hcn.1⟩
      refine ⟨‖v‖⁻¹ • v, ?_, hcn.2 v hv_inter.1 _ (inv_nonneg.2 (norm_nonneg _)), ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hv_ne)]
      · rw [← smul_neg]
        exact hcn.2 (-v) hv_inter.2 _ (inv_nonneg.2 (norm_nonneg _))
    choose u hu_sph hu_pos hu_neg using hex_u
    obtain ⟨ubar, hubar_sph, φ, hφ, hu_lim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq hu_sph
    have hubar_mem := tendsto_mem_innerErealClarkeHorizonSubdiff_of_horizonCone_gradHull
      hV_open hxbar_V hf_cont hQ_diff hpt tendsto_const_nhds
      (hδ_lim.comp (StrictMono.tendsto_atTop hφ)) (fun k ↦ hu_pos (φ k)) hu_lim
    have hneg_mem := tendsto_mem_innerErealClarkeHorizonSubdiff_of_horizonCone_gradHull
      hV_open hxbar_V hf_cont hQ_diff hpt tendsto_const_nhds
      (hδ_lim.comp (StrictMono.tendsto_atTop hφ)) (fun k ↦ hu_neg (φ k)) hu_lim.neg
    have hubar0 : ubar = 0 := by
      have hm : ubar ∈ innerErealClarkeHorizonSubdiff F xbar ∩
          -innerErealClarkeHorizonSubdiff F xbar := by
        change ubar ∈ innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar ∩
          -innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar
        exact ⟨hubar_mem, by simpa using hneg_mem⟩
      rw [hinter_clarke, mem_singleton_iff] at hm; exact hm
    rw [hubar0, Metric.mem_sphere, dist_self] at hubar_sph
    norm_num at hubar_sph
  obtain ⟨ε₁, hε₁, hpt₁⟩ := hpart1
  obtain ⟨δ₁, hδ₁, hpt₂⟩ := hpart2
  have hpart3 : ∃ ε > 0, ∃ δbar > 0, ∀ x ∈ Metric.closedBall xbar ε, ∀ δ ∈ Ioo 0 δbar,
      IsPointedCone (VariationalAnalysis.innerHorizonSubdiff F x) ∧
      IsPointedCone (horizonCone (gradHull f Q δ x)) := by
    suffices hG : ∃ ε > 0, ∃ δbar > 0, ∀ x ∈ Metric.closedBall xbar ε, ∀ δ ∈ Ioo 0 δbar,
        IsPointedCone (horizonCone (gradHull f Q δ x)) by
      obtain ⟨ε₂, hε₂, δbar, hδbar, hG_pt⟩ := hG
      refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, δbar, hδbar, fun x hx δ hδ ↦ ?_⟩
      have hx₁ : x ∈ Metric.closedBall xbar ε₁ :=
        Metric.closedBall_subset_closedBall (min_le_left _ _) hx
      have hx₂ : x ∈ Metric.closedBall xbar ε₂ :=
        Metric.closedBall_subset_closedBall (min_le_right _ _) hx
      exact ⟨hpt₁ x hx₁, hG_pt x hx₂ δ hδ⟩
    by_contra hnot
    push Not at hnot
    have hex_seq : ∀ k : ℕ, ∃ x ∈ Metric.closedBall xbar (min (rV / 4) (1 / ((k : ℝ) + 1))),
        ∃ δ ∈ Ioo (0 : ℝ) (min (rV / 4) (1 / ((k : ℝ) + 1))),
        ¬ IsPointedCone (horizonCone (gradHull f Q δ x)) := fun k ↦
      hnot (min (rV / 4) (1 / ((k : ℝ) + 1))) (by positivity)
        (min (rV / 4) (1 / ((k : ℝ) + 1))) (by positivity)
    choose x hx_mem δ hδ_mem hG_not using hex_seq
    have hx_lim : Tendsto x atTop (𝓝 xbar) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (g := fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
          (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
      have hb := Metric.mem_closedBall.1 (hx_mem k)
      rw [dist_eq_norm] at hb
      exact hb.trans (min_le_right _ _)
    have hδ_lim : Tendsto δ atTop (𝓝 0) :=
      squeeze_zero (g := fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
        (fun k ↦ (hδ_mem k).1.le)
        (fun k ↦ (hδ_mem k).2.le.trans (min_le_right _ _))
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hex_u (k : ℕ) : ∃ u ∈ Metric.sphere (0 : H) 1,
        u ∈ horizonCone (gradHull f Q (δ k) (x k)) ∧
        -u ∈ horizonCone (gradHull f Q (δ k) (x k)) := by
      have hball_V : Metric.ball (x k) (δ k) ⊆ V := by
        refine Subset.trans (fun z hz ↦ ?_) hrV_sub
        rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
        have hx_le : ‖x k - xbar‖ ≤ rV / 4 := by
          have hb := Metric.mem_closedBall.1 (hx_mem k)
          rw [dist_eq_norm] at hb
          exact hb.trans (min_le_left _ _)
        have hδ_lt : δ k < rV / 4 := (hδ_mem k).2.trans_le (min_le_left _ _)
        have hz_lt : ‖z - x k‖ < rV / 4 := hz.trans hδ_lt
        calc ‖z - xbar‖ ≤ ‖z - x k‖ + ‖x k - xbar‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (z - x k) (x k - xbar)
          _ < rV / 4 + rV / 4 := add_lt_add_of_lt_of_le hz_lt hx_le
          _ < rV := by linarith
      have hne_G : (gradHull f Q (δ k) (x k)).Nonempty :=
        gradHull_nonempty_of_ball_subset hQ_full (hδ_mem k).1 hball_V
      have hcv := convex_horizonCone (convex_gradHull f Q (δ k) (x k))
      have hcn := isCone_horizonCone_of_nonempty hne_G
      have hiff := isPointedCone_iff_inter_neg_eq_singleton_zero hcv hcn
      have hinter_ne : horizonCone (gradHull f Q (δ k) (x k)) ∩
          -horizonCone (gradHull f Q (δ k) (x k)) ≠ {0} := fun h ↦ hG_not k (hiff.2 h)
      obtain ⟨v, hv_inter, hv_ne⟩ : ∃ v ∈ horizonCone (gradHull f Q (δ k) (x k)) ∩
          -horizonCone (gradHull f Q (δ k) (x k)), v ≠ 0 := by
        by_contra hall; push Not at hall
        apply hinter_ne; ext w
        refine ⟨fun hw ↦ mem_singleton_iff.2 (hall w hw), ?_⟩
        rintro rfl; exact ⟨hcn.1, by simpa using hcn.1⟩
      refine ⟨‖v‖⁻¹ • v, ?_, hcn.2 v hv_inter.1 _ (inv_nonneg.2 (norm_nonneg _)), ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hv_ne)]
      · rw [← smul_neg]
        exact hcn.2 (-v) hv_inter.2 _ (inv_nonneg.2 (norm_nonneg _))
    choose u hu_sph hu_pos hu_neg using hex_u
    obtain ⟨ubar, hubar_sph, φ, hφ, hu_lim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq hu_sph
    have hubar_mem := tendsto_mem_innerErealClarkeHorizonSubdiff_of_horizonCone_gradHull
      hV_open hxbar_V hf_cont hQ_diff hpt (hx_lim.comp (StrictMono.tendsto_atTop hφ))
      (hδ_lim.comp (StrictMono.tendsto_atTop hφ)) (fun k ↦ hu_pos (φ k)) hu_lim
    have hneg_mem := tendsto_mem_innerErealClarkeHorizonSubdiff_of_horizonCone_gradHull
      hV_open hxbar_V hf_cont hQ_diff hpt (hx_lim.comp (StrictMono.tendsto_atTop hφ))
      (hδ_lim.comp (StrictMono.tendsto_atTop hφ)) (fun k ↦ hu_neg (φ k)) hu_lim.neg
    have hubar0 : ubar = 0 := by
      have hm : ubar ∈ innerErealClarkeHorizonSubdiff F xbar ∩
          -innerErealClarkeHorizonSubdiff F xbar := by
        change ubar ∈ innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar ∩
          -innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar
        exact ⟨hubar_mem, by simpa using hneg_mem⟩
      rw [hinter_clarke, mem_singleton_iff] at hm; exact hm
    rw [hubar0, Metric.mem_sphere, dist_self] at hubar_sph
    norm_num at hubar_sph
  exact ⟨⟨ε₁, hε₁, hpt₁⟩, ⟨δ₁, hδ₁, hpt₂⟩, hpart3⟩

/-- **Lemma `lem:grad and rsg`** (Gradients and Regular Subgradients): if `f : H → ℝ` is
continuous and absolutely continuous on line segments in `B_δ(x̄)` (`δ > 0`) and `Q` has full
Lebesgue measure in `B_δ(x̄)` consisting of points where `f` is differentiable, then
`∂̂ f(x̄) ⊆ G_δ(x̄)`. -/
theorem innerFrechetSubdiff_subset_gradHull [FiniteDimensional ℝ H] [MeasureSpace H]
    [BorelSpace H] [(volume : Measure H).IsAddHaarMeasure]
    {f : H → ℝ} {Q : Set H} {xbar : H} {δ : ℝ} (hδ : 0 < δ)
    (hf_cont : ContinuousOn f (Metric.ball xbar δ))
    (hf_ac : IsACOnSegmentsOn f (Metric.ball xbar δ))
    (hQ_full : volume (Metric.ball xbar δ \ Q) = 0)
    (hQ_diff : ∀ y ∈ Q, DifferentiableAt ℝ f y) :
    VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) xbar ⊆
      gradHull f Q δ xbar := by
  intro y hy
  by_contra hy_not
  obtain ⟨L, u, hLu, hLs⟩ := geometric_hahn_banach_point_closed
    (convex_gradHull f Q δ xbar) (isClosed_gradHull f Q δ xbar) hy_not
  let z : H := -((InnerProductSpace.toDual ℝ H).symm L)
  let k : ℝ := -u
  have hyz_gt : k < ⟪y, z⟫_ℝ := by
    have hL_eq : L y = -⟪y, z⟫_ℝ := by
      dsimp [z]; rw [inner_neg_right, real_inner_comm]
      change L y = - -((InnerProductSpace.toDual ℝ H) ((InnerProductSpace.toDual ℝ H).symm L) y)
      rw [(InnerProductSpace.toDual ℝ H).apply_symm_apply L, neg_neg]
    dsimp [k]; linarith
  have hGz_lt : ∀ g ∈ gradHull f Q δ xbar, ⟪g, z⟫_ℝ < k := by
    intro g hg
    have hL_eq : L g = -⟪g, z⟫_ℝ := by
      dsimp [z]; rw [inner_neg_right, real_inner_comm]
      change L g = - -((InnerProductSpace.toDual ℝ H) ((InnerProductSpace.toDual ℝ H).symm L) g)
      rw [(InnerProductSpace.toDual ℝ H).apply_symm_apply L, neg_neg]
    have h1 := hLs g hg
    dsimp [k]; linarith
  have hz_ne : z ≠ 0 := by
    have hball_pos : 0 < volume (Metric.ball xbar δ) := Metric.measure_ball_pos volume xbar hδ
    have hne : (Metric.ball xbar δ ∩ Q).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have hsub : Metric.ball xbar δ ⊆ Metric.ball xbar δ \ Q := fun w hw ↦
        ⟨hw, fun hwQ ↦ by
          have : w ∈ (∅ : Set H) := hemp ▸ ⟨hw, hwQ⟩
          exact this⟩
      exact hball_pos.ne' (measure_mono_null hsub hQ_full)
    obtain ⟨q₀, hq₀_ball, hq₀_Q⟩ := hne
    have hq₀_lt := hGz_lt _ (gradient_mem_gradHull f Q hq₀_ball hq₀_Q)
    intro hz0
    rw [hz0, inner_zero_right] at hyz_gt hq₀_lt
    linarith
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.2 hz_ne
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, VariationalAnalysis.mem_frechetSubdiff_iff]
    at hy
  obtain ⟨_, _, hlim⟩ := hy
  let η : ℝ := (⟪y, z⟫_ℝ - k) / (2 * ‖z‖)
  have hη_pos : 0 < η := by positivity
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.mem_nhds_iff.1 (hlim η hη_pos)
  let t₀ : ℝ := min (r₁ / (2 * ‖z‖)) (δ / (4 * ‖z‖))
  have ht₀_pos : 0 < t₀ := by positivity
  have ht₀_z_lt_r₁ : t₀ * ‖z‖ < r₁ := by
    calc t₀ * ‖z‖ ≤ (r₁ / (2 * ‖z‖)) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg z)
      _ = r₁ / 2 := by field_simp
      _ < r₁ := half_lt_self hr₁_pos
  have ht₀_z_le_δ4 : t₀ * ‖z‖ ≤ δ / 4 := by
    calc t₀ * ‖z‖ ≤ (δ / (4 * ‖z‖)) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg z)
      _ = δ / 4 := by field_simp
  have hxbar_step_gt : k * t₀ < f (xbar + t₀ • z) - f xbar := by
    have hmem_r₁ : xbar + t₀ • z ∈ Metric.ball xbar r₁ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht₀_pos.le]
      exact ht₀_z_lt_r₁
    have h1 := EReal.coe_le_coe_iff.1 (hr₁_ball hmem_r₁)
    simp only [EReal.toReal_coe, innerSL_apply_apply, add_sub_cancel_left] at h1
    rw [norm_smul, Real.norm_of_nonneg ht₀_pos.le, real_inner_smul_right] at h1
    have hη_mul : η * (t₀ * ‖z‖) = (⟪y, z⟫_ℝ * t₀ - k * t₀) / 2 := by dsimp [η]; field_simp
    have hpos_prod : 0 < t₀ * (⟪y, z⟫_ℝ - k) := mul_pos ht₀_pos (by linarith)
    linarith
  have hxbar_in_ball : xbar ∈ Metric.ball xbar δ := Metric.mem_ball_self hδ
  have hxbar_step_in_ball : xbar + t₀ • z ∈ Metric.ball xbar δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht₀_pos.le]
    linarith
  have hcont_shift : ContinuousAt (fun w : H ↦ f (w + t₀ • z)) xbar :=
    ContinuousAt.comp (g := f) (f := fun w : H ↦ w + t₀ • z)
      (hf_cont.continuousAt (Metric.isOpen_ball.mem_nhds hxbar_step_in_ball))
      (continuous_id.add continuous_const).continuousAt
  have hcont_diff : ContinuousAt (fun w : H ↦ f (w + t₀ • z) - f w) xbar :=
    hcont_shift.sub (hf_cont.continuousAt (Metric.isOpen_ball.mem_nhds hxbar_in_ball))
  obtain ⟨r₂, hr₂_pos, hr₂_gt⟩ := Metric.mem_nhds_iff.1
    (hcont_diff.eventually (Ioi_mem_nhds (by simpa using hxbar_step_gt)))
  let r : ℝ := min r₂ (δ / 4)
  have hr_pos : 0 < r := lt_min hr₂_pos (by positivity)
  obtain ⟨E₀, hN_sub_E₀, hE₀_meas, hE₀_null⟩ := exists_measurable_superset_of_null hQ_full
  let Φ : ℝ × H → H := fun p ↦ p.2 + p.1 • z
  have hΦ_meas : Measurable Φ :=
    (continuous_snd.add (continuous_fst.smul continuous_const)).measurable
  have hpre_null : ((volume : Measure ℝ).prod volume) (Φ ⁻¹' E₀) = 0 := by
    rw [Measure.measure_prod_null (hΦ_meas hE₀_meas)]
    refine Eventually.of_forall fun s ↦ ?_
    dsimp only
    have hslice : Prod.mk s ⁻¹' (Φ ⁻¹' E₀) = (fun w ↦ w + s • z) ⁻¹' E₀ := rfl
    rw [hslice,
      (measurePreserving_add_right volume (s • z)).measure_preimage hE₀_meas.nullMeasurableSet]
    exact hE₀_null
  have hae_w : ∀ᵐ w ∂(volume : Measure H), ∀ᵐ s ∂(volume : Measure ℝ), w + s • z ∉ E₀ := by
    have hae_prod : ∀ᵐ p ∂((volume : Measure ℝ).prod volume), p ∉ Φ ⁻¹' E₀ := by
      rw [ae_iff]; simpa [Set.preimage] using hpre_null
    exact (Measure.ae_ae_comm (hΦ_meas hE₀_meas).compl).1 (Measure.ae_ae_of_ae_prod hae_prod)
  have hex_w : ∃ w ∈ Metric.ball xbar r, ∀ᵐ s ∂(volume : Measure ℝ), w + s • z ∉ E₀ := by
    by_contra hall
    push Not at hall
    have hsub : Metric.ball xbar r ⊆ {w : H | ¬ ∀ᵐ s ∂(volume : Measure ℝ), w + s • z ∉ E₀} :=
      fun w hw ↦ hall w hw
    exact (Metric.measure_ball_pos volume xbar hr_pos).ne' (measure_mono_null hsub hae_w)
  obtain ⟨w, hw_ball, hw_ae⟩ := hex_w
  have hw_dist : ‖w - xbar‖ < δ / 4 := by
    have hb := Metric.mem_ball.1 hw_ball
    rw [dist_eq_norm] at hb
    exact hb.trans_le (min_le_right _ _)
  have hseg_sub : segment ℝ w (w + t₀ • z) ⊆ Metric.ball xbar δ := by
    rintro p ⟨a, b, ha, hb, hab, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : a • w + b • (w + t₀ • z) - xbar = (w - xbar) + (b * t₀) • z := by
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]; module
    rw [heq]
    calc ‖(w - xbar) + (b * t₀) • z‖ ≤ ‖w - xbar‖ + ‖(b * t₀) • z‖ := norm_add_le _ _
      _ = ‖w - xbar‖ + (b * t₀) * ‖z‖ := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hb ht₀_pos.le)]
      _ ≤ ‖w - xbar‖ + (1 * t₀) * ‖z‖ := by gcongr; linarith
      _ < δ / 4 + δ / 4 := by linarith
      _ < δ := by linarith
  have hac_01 : AbsolutelyContinuousOnInterval (fun u : ℝ ↦ f (w + u • (t₀ • z))) 0 1 := by
    simpa [add_sub_cancel_left] using hf_ac hseg_sub
  let g : ℝ → ℝ := fun s ↦ f (w + s • z)
  have hg_ac : AbsolutelyContinuousOnInterval g 0 t₀ := by
    rw [absolutelyContinuousOnInterval_iff] at hac_01 ⊢
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hac_01 ε hε
    refine ⟨δ₁ * t₀, by positivity, fun E hE hsum_raw ↦ ?_⟩
    let E' : ℕ × (ℕ → ℝ × ℝ) := (E.1, fun i ↦ ((E.2 i).1 / t₀, (E.2 i).2 / t₀))
    have hsub' : ∀ i ∈ Finset.range E'.1, (E'.2 i).1 ∈ uIcc 0 1 ∧ (E'.2 i).2 ∈ uIcc 0 1 := by
      intro i hi
      have h1 := hE.1 i hi
      rw [uIcc_of_le ht₀_pos.le] at h1
      rw [uIcc_of_le zero_le_one]
      exact ⟨⟨div_nonneg h1.1.1 ht₀_pos.le, (div_le_one ht₀_pos).2 h1.1.2⟩,
        ⟨div_nonneg h1.2.1 ht₀_pos.le, (div_le_one ht₀_pos).2 h1.2.2⟩⟩
    have hpair' : (Finset.range E'.1 : Set ℕ).PairwiseDisjoint
        fun i ↦ uIoc (E'.2 i).1 (E'.2 i).2 := by
      intro i hi j hj hij
      rw [Function.onFun, Set.disjoint_left]
      intro s hs1 hs2
      have hmem_scale : ∀ k, s ∈ uIoc ((E.2 k).1 / t₀) ((E.2 k).2 / t₀) →
          s * t₀ ∈ uIoc (E.2 k).1 (E.2 k).2 := by
        intro k hk
        rw [Set.mem_uIoc] at hk ⊢
        rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(div_lt_iff₀ ht₀_pos).1 h1, (le_div_iff₀ ht₀_pos).1 h2⟩
        · exact Or.inr ⟨(div_lt_iff₀ ht₀_pos).1 h1, (le_div_iff₀ ht₀_pos).1 h2⟩
      exact Set.disjoint_left.1 (hE.2 hi hj hij) (hmem_scale i hs1) (hmem_scale j hs2)
    have hsum_lt : ∑ i ∈ Finset.range E'.1, dist (E'.2 i).1 (E'.2 i).2 < δ₁ := by
      have heq : ∑ i ∈ Finset.range E'.1, dist (E'.2 i).1 (E'.2 i).2 =
          (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) / t₀ := by
        dsimp [E']; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos ht₀_pos]
      rw [heq, div_lt_iff₀ ht₀_pos]
      exact hsum_raw
    have hres := hδ₁ E' ⟨hsub', hpair'⟩ hsum_lt
    refine lt_of_eq_of_lt ?_ hres
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [g, E']
    have h1 : ((E.2 i).1 / t₀) • (t₀ • z) = (E.2 i).1 • z := by
      rw [smul_smul, div_mul_cancel₀ _ ht₀_pos.ne']
    have h2 : ((E.2 i).2 / t₀) • (t₀ • z) = (E.2 i).2 • z := by
      rw [smul_smul, div_mul_cancel₀ _ ht₀_pos.ne']
    rw [h1, h2]
  have hae_deriv : ∀ᵐ s ∂(volume.restrict (Icc 0 t₀)), deriv g s ≤ k := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hw_ae] with s hs_not_E₀ hs_mem
    have hs_in_ball : w + s • z ∈ Metric.ball xbar δ := by
      refine hseg_sub ⟨1 - s / t₀, s / t₀, sub_nonneg.2 ((div_le_one ht₀_pos).2 hs_mem.2),
        div_nonneg hs_mem.1 ht₀_pos.le, sub_add_cancel _ _, ?_⟩
      have hst : (s / t₀) • (t₀ • z) = s • z := by
        rw [smul_smul, div_mul_cancel₀ _ ht₀_pos.ne']
      calc (1 - s / t₀) • w + (s / t₀) • (w + t₀ • z)
          = (1 - s / t₀) • w + ((s / t₀) • w + (s / t₀) • (t₀ • z)) := by rw [smul_add]
        _ = ((1 - s / t₀) + s / t₀) • w + s • z := by rw [hst, add_smul, add_assoc]
        _ = w + s • z := by rw [sub_add_cancel, one_smul]
    have hs_in_Q : w + s • z ∈ Q := by
      by_contra hnotQ
      exact hs_not_E₀ (hN_sub_E₀ ⟨hs_in_ball, hnotQ⟩)
    have hline : HasDerivAt (fun u : ℝ ↦ w + u • z) z s := by
      simpa using ((hasDerivAt_id s).smul_const z).const_add w
    have hd : HasDerivAt g (⟪gradient f (w + s • z), z⟫_ℝ) s := by
      change HasDerivAt (f ∘ fun u : ℝ ↦ w + u • z) _ s
      rw [gradient]
      exact (hQ_diff _ hs_in_Q).hasGradientAt.hasFDerivAt.comp_hasDerivAt s hline
    rw [hd.deriv]
    exact (hGz_lt _ (gradient_mem_gradHull f Q hs_in_ball hs_in_Q)).le
  have hint_le : ∫ s in (0 : ℝ)..t₀, deriv g s ≤ ∫ _ in (0 : ℝ)..t₀, k :=
    intervalIntegral.integral_mono_ae_restrict ht₀_pos.le hg_ac.intervalIntegrable_deriv
      intervalIntegrable_const hae_deriv
  rw [hg_ac.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    mul_comm] at hint_le
  have hw_step_gt : k * t₀ < f (w + t₀ • z) - f w :=
    hr₂_gt (Metric.ball_subset_ball (min_le_left _ _) hw_ball)
  dsimp [g] at hint_le
  simp only [zero_smul, add_zero] at hint_le
  linarith

/-- **Theorem `thm:grad approx` (a)** (Subdifferential Approximation): if `f : H → ℝ` is continuous
and absolutely continuous on line segments near `x̄`, `∂^∞ f(x̄)` is pointed, and `Q` has full
Lebesgue measure in a neighborhood of `x̄` consisting of differentiability points of `f`, then
`∂̄ f(x̄) = ⋂_{δ > 0} G_δ(x̄)`. -/
theorem innerErealClarkeSubdiff_eq_iInter_gradHull [FiniteDimensional ℝ H] [MeasureSpace H]
    [BorelSpace H] [(volume : Measure H).IsAddHaarMeasure]
    {f : H → ℝ} {V Q : Set H} {xbar : H}
    (hV_open : IsOpen V) (hxbar_V : xbar ∈ V) (hf_cont : ContinuousOn f V)
    (hf_ac : IsACOnSegmentsOn f V)
    (hQ_full : volume (V \ Q) = 0)
    (hQ_diff : ∀ y ∈ Q, DifferentiableAt ℝ f y)
    (hpt : IsPointedCone (VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (f z : EReal)) xbar)) :
    VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar =
      ⋂ (δ : ℝ) (_ : 0 < δ), gradHull f Q δ xbar := by
  let F : H → EReal := fun z ↦ (f z : EReal)
  have hF_lsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt F xbar :=
    isLocallyLowerSemicontinuousAt_coe_of_continuousOn hV_open hxbar_V hf_cont
  obtain ⟨rV, hrV, hrV_sub⟩ := Metric.isOpen_iff.1 hV_open xbar hxbar_V
  ext v
  simp only [mem_iInter]
  refine ⟨fun hv δ hδ ↦ ?_, fun hv ↦ ?_⟩
  · suffices hsmall : ∀ δ' ∈ Ioo (0 : ℝ) (rV / 2), v ∈ gradHull f Q δ' xbar by
      by_cases hlt : δ < rV / 2
      · exact hsmall δ ⟨hδ, hlt⟩
      · exact gradHull_mono_radius f Q xbar (by linarith)
          (hsmall (rV / 4) ⟨by positivity, by linarith⟩)
    intro δ' hδ'
    have hδ'_half : 0 < δ' / 2 := half_pos hδ'.1
    have hball_V : Metric.ball xbar δ' ⊆ V :=
      (Metric.ball_subset_ball (by linarith [hδ'.2])).trans hrV_sub
    have hlim_sub : VariationalAnalysis.innerLimitingSubdiff F xbar ⊆ gradHull f Q δ' xbar := by
      intro w hw
      rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
        VariationalAnalysis.mem_limitingSubdiff_iff] at hw
      obtain ⟨_, _, xk, gk, hgk_reg, hxk_lim, _, hgk_lim⟩ := hw
      have hev : ∀ᶠ k in atTop, Metric.ball (xk k) (δ' / 2) ⊆ Metric.ball xbar δ' := by
        filter_upwards [hxk_lim.eventually (Metric.ball_mem_nhds xbar hδ'_half)]
          with k hk z hz
        rw [dist_eq_norm] at hk
        rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
        calc ‖z - xbar‖ ≤ ‖z - xk k‖ + ‖xk k - xbar‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (z - xk k) (xk k - xbar)
          _ < δ' / 2 + δ' / 2 := add_lt_add hz hk
          _ = δ' := add_halves δ'
      have hmem_ev : ∀ᶠ k in atTop,
          (InnerProductSpace.toDual ℝ H).symm (gk k) ∈ gradHull f Q δ' xbar := by
        filter_upwards [hev] with k hk
        have hb_V : Metric.ball (xk k) (δ' / 2) ⊆ V := hk.trans hball_V
        have hreg_vec : (InnerProductSpace.toDual ℝ H).symm (gk k) ∈
            VariationalAnalysis.innerFrechetSubdiff F (xk k) := by
          rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff]
          change (InnerProductSpace.toDual ℝ H)
            ((InnerProductSpace.toDual ℝ H).symm (gk k)) ∈ _
          rw [(InnerProductSpace.toDual ℝ H).apply_symm_apply]
          exact hgk_reg k
        exact gradHull_subset_of_ball_subset f Q hk
          (innerFrechetSubdiff_subset_gradHull hδ'_half
            (hf_cont.mono hb_V) (fun _ _ hseg ↦ hf_ac (hseg.trans hb_V))
            (measure_mono_null (Set.sdiff_subset_sdiff_left hb_V) hQ_full) hQ_diff hreg_vec)
      have hvec_lim : Tendsto (fun k ↦ (InnerProductSpace.toDual ℝ H).symm (gk k)) atTop (𝓝 w) := by
        have h1 :=
          ((InnerProductSpace.toDual ℝ H).symm.continuous.tendsto (innerSL ℝ w)).comp hgk_lim
        have h2 : (InnerProductSpace.toDual ℝ H).symm (innerSL ℝ w) = w :=
          (InnerProductSpace.toDual ℝ H).symm_apply_eq.2 (by ext v; simp [innerSL_apply_apply])
        rwa [h2] at h1
      exact (isClosed_gradHull f Q δ' xbar).mem_of_tendsto hvec_lim hmem_ev
    have hhzn_sub : VariationalAnalysis.innerHorizonSubdiff F xbar ⊆
        horizonCone (gradHull f Q δ' xbar) := by
      intro u hu
      rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff,
        VariationalAnalysis.mem_horizonSubdiff_iff] at hu
      obtain ⟨_, _, xk, gk, tk, htk_pos, htk_lim, hgk_reg, hxk_lim, _, htg_lim⟩ := hu
      have hev : ∀ᶠ k in atTop, Metric.ball (xk k) (δ' / 2) ⊆ Metric.ball xbar δ' := by
        filter_upwards [hxk_lim.eventually (Metric.ball_mem_nhds xbar hδ'_half)]
          with k hk z hz
        rw [dist_eq_norm] at hk
        rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
        calc ‖z - xbar‖ ≤ ‖z - xk k‖ + ‖xk k - xbar‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (z - xk k) (xk k - xbar)
          _ < δ' / 2 + δ' / 2 := add_lt_add hz hk
          _ = δ' := add_halves δ'
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      rw [mem_horizonCone_iff_exists_seq]
      refine ⟨fun k ↦ (InnerProductSpace.toDual ℝ H).symm (gk (k + N)),
        fun k ↦ tk (k + N), fun k ↦ ?_, fun k ↦ htk_pos (k + N),
        htk_lim.comp (tendsto_add_atTop_nat N), ?_⟩
      · have hk := hN (k + N) (by omega)
        have hb_V : Metric.ball (xk (k + N)) (δ' / 2) ⊆ V := hk.trans hball_V
        have hreg_vec : (InnerProductSpace.toDual ℝ H).symm (gk (k + N)) ∈
            VariationalAnalysis.innerFrechetSubdiff F (xk (k + N)) := by
          rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff]
          change (InnerProductSpace.toDual ℝ H)
            ((InnerProductSpace.toDual ℝ H).symm (gk (k + N))) ∈ _
          rw [(InnerProductSpace.toDual ℝ H).apply_symm_apply]
          exact hgk_reg (k + N)
        exact gradHull_subset_of_ball_subset f Q hk
          (innerFrechetSubdiff_subset_gradHull hδ'_half
            (hf_cont.mono hb_V) (fun _ _ hseg ↦ hf_ac (hseg.trans hb_V))
            (measure_mono_null (Set.sdiff_subset_sdiff_left hb_V) hQ_full) hQ_diff hreg_vec)
      · have h1 := ((InnerProductSpace.toDual ℝ H).symm.continuous.tendsto (innerSL ℝ u)).comp
          (htg_lim.comp (tendsto_add_atTop_nat N))
        have h2 : (InnerProductSpace.toDual ℝ H).symm (innerSL ℝ u) = u :=
          (InnerProductSpace.toDual ℝ H).symm_apply_eq.2 (by ext v; simp [innerSL_apply_apply])
        rw [h2] at h1
        simpa [Function.comp_def] using h1
    rw [innerErealClarkeSubdiff_eq_convexHull_add_of_isPointedCone hF_lsc hpt] at hv
    obtain ⟨g, hg_conv, h, hh_conv, rfl⟩ := hv
    have hg_G : g ∈ gradHull f Q δ' xbar :=
      (convex_gradHull f Q δ' xbar).convexHull_subset_iff.2 hlim_sub hg_conv
    have hh_hzn : h ∈ horizonCone (gradHull f Q δ' xbar) :=
      (convex_horizonCone (convex_gradHull f Q δ' xbar)).convexHull_subset_iff.2 hhzn_sub hh_conv
    have hrec := Eq.le (horizonCone_eq_recessionCone (convex_gradHull f Q δ' xbar)
      (isClosed_gradHull f Q δ' xbar) ⟨g, hg_G⟩) hh_hzn
    simpa using (Set.mem_recessionCone.mp hrec) g hg_G (1 : ℝ) (by norm_num : (0 : ℝ) ≤ 1)
  · exact tendsto_mem_innerErealClarkeSubdiff_of_gradHull hV_open hxbar_V hf_cont hQ_diff hpt
      tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      (fun k ↦ hv (1 / ((k : ℝ) + 1)) (by positivity)) tendsto_const_nhds

/-- **Theorem `thm:grad approx` (b)** (Horizon Subdifferential Approximation): under the same
hypotheses as `innerErealClarkeSubdiff_eq_iInter_gradHull`,
`∂̄^∞ f(x̄) = ⋂_{δ > 0} G_δ(x̄)^∞`. -/
theorem innerErealClarkeHorizonSubdiff_eq_iInter_horizonCone_gradHull
    [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
    [(volume : Measure H).IsAddHaarMeasure]
    {f : H → ℝ} {V Q : Set H} {xbar : H}
    (hV_open : IsOpen V) (hxbar_V : xbar ∈ V) (hf_cont : ContinuousOn f V)
    (hf_ac : IsACOnSegmentsOn f V)
    (hQ_full : volume (V \ Q) = 0)
    (hQ_diff : ∀ y ∈ Q, DifferentiableAt ℝ f y)
    (hpt : IsPointedCone (VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (f z : EReal)) xbar)) :
    innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar =
      ⋂ (δ : ℝ) (_ : 0 < δ), horizonCone (gradHull f Q δ xbar) := by
  let F : H → EReal := fun z ↦ (f z : EReal)
  have hF_lsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt F xbar :=
    isLocallyLowerSemicontinuousAt_coe_of_continuousOn hV_open hxbar_V hf_cont
  obtain ⟨rV, hrV, hrV_sub⟩ := Metric.isOpen_iff.1 hV_open xbar hxbar_V
  ext v
  simp only [mem_iInter]
  refine ⟨fun hv δ hδ ↦ ?_, fun hv ↦ ?_⟩
  · suffices hsmall : ∀ δ' ∈ Ioo (0 : ℝ) (rV / 2), v ∈ horizonCone (gradHull f Q δ' xbar) by
      by_cases hlt : δ < rV / 2
      · exact hsmall δ ⟨hδ, hlt⟩
      · have hsub : horizonCone (gradHull f Q (rV / 4) xbar) ⊆ horizonCone (gradHull f Q δ xbar) :=
          fun u hu ↦ by
            rw [mem_horizonCone_iff_exists_seq] at hu ⊢
            obtain ⟨x, t, hx, ht, ht0, htx⟩ := hu
            exact ⟨x, t, fun k ↦ gradHull_mono_radius f Q xbar (by linarith) (hx k), ht, ht0, htx⟩
        exact hsub (hsmall (rV / 4) ⟨by positivity, by linarith⟩)
    intro δ' hδ'
    have hδ'_half : 0 < δ' / 2 := half_pos hδ'.1
    have hball_V : Metric.ball xbar δ' ⊆ V :=
      (Metric.ball_subset_ball (by linarith [hδ'.2])).trans hrV_sub
    have hhzn_sub : VariationalAnalysis.innerHorizonSubdiff F xbar ⊆
        horizonCone (gradHull f Q δ' xbar) := by
      intro u hu
      rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff,
        VariationalAnalysis.mem_horizonSubdiff_iff] at hu
      obtain ⟨_, _, xk, gk, tk, htk_pos, htk_lim, hgk_reg, hxk_lim, _, htg_lim⟩ := hu
      have hev : ∀ᶠ k in atTop, Metric.ball (xk k) (δ' / 2) ⊆ Metric.ball xbar δ' := by
        filter_upwards [hxk_lim.eventually (Metric.ball_mem_nhds xbar hδ'_half)]
          with k hk z hz
        rw [dist_eq_norm] at hk
        rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
        calc ‖z - xbar‖ ≤ ‖z - xk k‖ + ‖xk k - xbar‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (z - xk k) (xk k - xbar)
          _ < δ' / 2 + δ' / 2 := add_lt_add hz hk
          _ = δ' := add_halves δ'
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      rw [mem_horizonCone_iff_exists_seq]
      refine ⟨fun k ↦ (InnerProductSpace.toDual ℝ H).symm (gk (k + N)),
        fun k ↦ tk (k + N), fun k ↦ ?_, fun k ↦ htk_pos (k + N),
        htk_lim.comp (tendsto_add_atTop_nat N), ?_⟩
      · have hk := hN (k + N) (by omega)
        have hb_V : Metric.ball (xk (k + N)) (δ' / 2) ⊆ V := hk.trans hball_V
        have hreg_vec : (InnerProductSpace.toDual ℝ H).symm (gk (k + N)) ∈
            VariationalAnalysis.innerFrechetSubdiff F (xk (k + N)) := by
          rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff]
          change (InnerProductSpace.toDual ℝ H)
            ((InnerProductSpace.toDual ℝ H).symm (gk (k + N))) ∈ _
          rw [(InnerProductSpace.toDual ℝ H).apply_symm_apply]
          exact hgk_reg (k + N)
        exact gradHull_subset_of_ball_subset f Q hk
          (innerFrechetSubdiff_subset_gradHull hδ'_half
            (hf_cont.mono hb_V) (fun _ _ hseg ↦ hf_ac (hseg.trans hb_V))
            (measure_mono_null (Set.sdiff_subset_sdiff_left hb_V) hQ_full) hQ_diff hreg_vec)
      · have h1 := ((InnerProductSpace.toDual ℝ H).symm.continuous.tendsto (innerSL ℝ u)).comp
          (htg_lim.comp (tendsto_add_atTop_nat N))
        have h2 : (InnerProductSpace.toDual ℝ H).symm (innerSL ℝ u) = u :=
          (InnerProductSpace.toDual ℝ H).symm_apply_eq.2 (by ext v; simp [innerSL_apply_apply])
        rw [h2] at h1
        simpa [Function.comp_def] using h1
    rw [innerErealClarkeHorizonSubdiff_eq_convexHull_of_isPointedCone hF_lsc hpt] at hv
    exact (convex_horizonCone (convex_gradHull f Q δ' xbar)).convexHull_subset_iff.2 hhzn_sub hv
  · exact tendsto_mem_innerErealClarkeHorizonSubdiff_of_horizonCone_gradHull hV_open hxbar_V
      hf_cont hQ_diff hpt tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      (fun k ↦ hv (1 / ((k : ℝ) + 1)) (by positivity)) tendsto_const_nhds

/-- **Lemma `lem:basic proj hyp1`** (Approximate Directions of Steepest Descent):
under the regularity hypotheses of Theorem `thm:grad approx`, if
`0 ∉ ∂̄ f(x̄)`, `∂̄ f(x̄) ≠ ∅`, and `-proj_{∂̄ f(x̄)}(0) ∈ int((∂̄^∞ f(x̄))^*)`, then for every
`β ∈ (0, 1)` there exist `δ > 0` and `η > 0` such that `0 ∉ G_η(x̄)` and for all
`u, v ∈ G_η(x̄)` with `‖u‖ ≤ dist(0 | G_η(x̄)) + δ`, we have `⟪v, u⟫ > β ‖u‖²`. -/
theorem exists_gradHull_inner_gt_mul_norm_sq [FiniteDimensional ℝ H] [MeasureSpace H]
    [BorelSpace H] [(volume : Measure H).IsAddHaarMeasure]
    {f : H → ℝ} {V Q : Set H} {xbar : H}
    (hV_open : IsOpen V) (hxbar_V : xbar ∈ V) (hf_cont : ContinuousOn f V)
    (hf_ac : IsACOnSegmentsOn f V)
    (hQ_full : volume (V \ Q) = 0)
    (hQ_diff : ∀ y ∈ Q, DifferentiableAt ℝ f y)
    (hzero_not : (0 : H) ∉ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar)
    (hne : (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar).Nonempty)
    (hint :
      -projConvex (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar) 0 ∈
        interior (polarSet (innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar)))
    {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) :
    ∃ δ > 0, ∃ η > 0, (0 : H) ∉ gradHull f Q η xbar ∧
      ∀ u ∈ gradHull f Q η xbar, ∀ v ∈ gradHull f Q η xbar,
        ‖u‖ ≤ Metric.infDist 0 (gradHull f Q η xbar) + δ → β * ‖u‖ ^ 2 < ⟪v, u⟫_ℝ := by
  let d := Module.finrank ℝ H
  let F : H → EReal := fun z ↦ (f z : EReal)
  have hF_lsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt F xbar :=
    isLocallyLowerSemicontinuousAt_coe_of_continuousOn hV_open hxbar_V hf_cont
  have hclarke_cl := VariationalAnalysis.isClosed_innerErealClarkeSubdiff F xbar
  have hclarke_cv := VariationalAnalysis.convex_innerErealClarkeSubdiff F xbar
  have hclarke_hzn_eq := horizonCone_innerErealClarkeSubdiff_eq hne
  have hclarke_hzn_pt : IsPointedCone (innerErealClarkeHorizonSubdiff F xbar) := by
    change IsPointedCone (innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar)
    rw [← hclarke_hzn_eq]
    exact (isPointedCone_iff_nonempty_interior_polarSet
      (isClosed_horizonCone _) (convex_horizonCone hclarke_cv)
      (isCone_horizonCone_of_nonempty hne)).2 ⟨_, hclarke_hzn_eq ▸ hint⟩
  have hpt : IsPointedCone (VariationalAnalysis.innerHorizonSubdiff F xbar) :=
    ⟨isCone_innerHorizonSubdiff_of_lsc hF_lsc, fun k x hk hx ↦ hclarke_hzn_pt.2 k x hk fun i ↦
      innerHorizonSubdiff_subset_innerErealClarkeHorizonSubdiff hF_lsc (hx i)⟩
  have happrox_eq := innerErealClarkeSubdiff_eq_iInter_gradHull
    hV_open hxbar_V hf_cont hf_ac hQ_full hQ_diff hpt
  have hex_etabar : ∃ etabar > 0, ∀ η ∈ Ioc 0 etabar, (0 : H) ∉ gradHull f Q η xbar := by
    by_contra hnot; push Not at hnot
    choose η hη_mem hzero_mem using fun k : ℕ ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
    have hη_lim : Tendsto η atTop (𝓝 0) :=
      squeeze_zero (g := fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
        (fun k ↦ (hη_mem k).1.le) (fun k ↦ (hη_mem k).2) tendsto_one_div_add_atTop_nhds_zero_nat
    exact hzero_not (tendsto_mem_innerErealClarkeSubdiff_of_gradHull hV_open hxbar_V hf_cont hQ_diff
      hpt tendsto_const_nhds hη_lim hzero_mem tendsto_const_nhds)
  obtain ⟨etabar, hetabar_pos, hzero_not_G⟩ := hex_etabar
  have hclarke_sub_G (η : ℝ) (hη : 0 < η) :
      VariationalAnalysis.innerErealClarkeSubdiff F xbar ⊆ gradHull f Q η xbar := by
    rw [happrox_eq]; exact iInter₂_subset η hη
  have hdist_le (η : ℝ) (hη : 0 < η) :
      Metric.infDist 0 (gradHull f Q η xbar) ≤
        Metric.infDist 0 (VariationalAnalysis.innerErealClarkeSubdiff F xbar) :=
    Metric.infDist_le_infDist_of_subset (hclarke_sub_G η hη) hne
  by_contra hfalse
  push Not at hfalse
  have hex_contra : ∀ i : ℕ, ∃ (u v : H),
      u ∈ gradHull f Q (min etabar (1 / ((i : ℝ) + 1))) xbar ∧
      v ∈ gradHull f Q (min etabar (1 / ((i : ℝ) + 1))) xbar ∧
      ‖u‖ ≤ Metric.infDist 0 (gradHull f Q (min etabar (1 / ((i : ℝ) + 1))) xbar) +
        1 / ((i : ℝ) + 1) ∧
      ⟪v, u⟫_ℝ ≤ β * ‖u‖ ^ 2 := by
    intro i
    have hηi_pos : 0 < min etabar (1 / ((i : ℝ) + 1)) := lt_min hetabar_pos (by positivity)
    obtain ⟨u, hu, v, hv, hu_bd, hinner⟩ :=
      hfalse (1 / ((i : ℝ) + 1)) (by positivity) (min etabar (1 / ((i : ℝ) + 1))) hηi_pos
        (hzero_not_G _ ⟨hηi_pos, min_le_left _ _⟩)
    exact ⟨u, v, hu, hv, hu_bd, hinner⟩
  choose u v hu_mem hv_mem hu_bd hinner_le using hex_contra
  let ηseq : ℕ → ℝ := fun i ↦ min etabar (1 / ((i : ℝ) + 1))
  have hηseq_pos (i : ℕ) : 0 < ηseq i := lt_min hetabar_pos (by positivity)
  have hηseq_lim : Tendsto ηseq atTop (𝓝 0) :=
    squeeze_zero (g := fun i : ℕ ↦ 1 / ((i : ℝ) + 1))
      (fun i ↦ (hηseq_pos i).le) (fun _ ↦ min_le_right _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_bdd : Bornology.IsBounded (range u) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Metric.infDist 0 (VariationalAnalysis.innerErealClarkeSubdiff F xbar) + 1, ?_⟩
    rintro _ ⟨i, rfl⟩
    have h1 := hu_bd i
    have h2 := hdist_le (ηseq i) (hηseq_pos i)
    have h3 : 1 / ((i : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by positivity)
    linarith
  obtain ⟨ubar, _, φ, hφ, hu_lim⟩ :=
    (hu_bdd.isCompact_closure.tendsto_subseq fun i ↦ subset_closure (mem_range_self i))
  have hubar_mem : ubar ∈ VariationalAnalysis.innerErealClarkeSubdiff F xbar :=
    tendsto_mem_innerErealClarkeSubdiff_of_gradHull hV_open hxbar_V hf_cont hQ_diff hpt
      tendsto_const_nhds (hηseq_lim.comp (StrictMono.tendsto_atTop hφ))
      (fun k ↦ hu_mem (φ k)) hu_lim
  have hubar_norm_le : ‖ubar‖ ≤
      Metric.infDist 0 (VariationalAnalysis.innerErealClarkeSubdiff F xbar) := by
    have h1 : Tendsto (fun k ↦ ‖u (φ k)‖) atTop (𝓝 ‖ubar‖) :=
      (continuous_norm.tendsto ubar).comp hu_lim
    have h2 : Tendsto
        (fun k : ℕ ↦ Metric.infDist 0 (VariationalAnalysis.innerErealClarkeSubdiff F xbar) +
          1 / ((φ k : ℝ) + 1)) atTop
        (𝓝 (Metric.infDist 0 (VariationalAnalysis.innerErealClarkeSubdiff F xbar))) := by
      have h2' : Tendsto
          (fun k : ℕ ↦ Metric.infDist 0 (VariationalAnalysis.innerErealClarkeSubdiff F xbar) +
            1 / ((φ k : ℝ) + 1)) atTop
          (𝓝 (Metric.infDist 0 (VariationalAnalysis.innerErealClarkeSubdiff F xbar) + 0)) :=
        tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (StrictMono.tendsto_atTop hφ))
      simpa using h2'
    refine le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k ↦ ?_)
    have h3 := hu_bd (φ k)
    have h4 := hdist_le (ηseq (φ k)) (hηseq_pos (φ k))
    dsimp [ηseq] at h4
    linarith
  have hubar_eq_proj : ubar = projConvex (VariationalAnalysis.innerErealClarkeSubdiff F xbar) 0 :=
    eq_projConvex_of_norm_le_infDist hclarke_cl hclarke_cv hubar_mem hubar_norm_le
  have hubar_ne : ubar ≠ 0 := fun h ↦ hzero_not (h ▸ hubar_mem)
  let vsub : ℕ → H := fun k ↦ v (φ k)
  by_cases hv_bdd : Bornology.IsBounded (range vsub)
  · obtain ⟨vbar, _, ψ, hψ, hv_lim⟩ :=
      (hv_bdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure (mem_range_self k))
    have hvbar_mem : vbar ∈ VariationalAnalysis.innerErealClarkeSubdiff F xbar :=
      tendsto_mem_innerErealClarkeSubdiff_of_gradHull hV_open hxbar_V hf_cont hQ_diff hpt
        tendsto_const_nhds
        (hηseq_lim.comp ((StrictMono.tendsto_atTop hφ).comp (StrictMono.tendsto_atTop hψ)))
        (fun m ↦ hv_mem (φ (ψ m))) hv_lim
    have hproj_ineq : ‖ubar‖ ^ 2 ≤ ⟪vbar, ubar⟫_ℝ := by
      have h1 := inner_sub_projConvex_le_zero hclarke_cl hclarke_cv hne (0 : H) hvbar_mem
      rw [← hubar_eq_proj, zero_sub, inner_neg_left, neg_nonpos, inner_sub_right,
        real_inner_comm vbar ubar, real_inner_self_eq_norm_sq, sub_nonneg] at h1
      exact h1
    have hlim_ineq : ⟪vbar, ubar⟫_ℝ ≤ β * ‖ubar‖ ^ 2 := by
      have h1 : Tendsto (fun m ↦ ⟪vsub (ψ m), u (φ (ψ m))⟫_ℝ) atTop (𝓝 ⟪vbar, ubar⟫_ℝ) :=
        hv_lim.inner (hu_lim.comp (StrictMono.tendsto_atTop hψ))
      have h2 : Tendsto (fun m ↦ β * ‖u (φ (ψ m))‖ ^ 2) atTop (𝓝 (β * ‖ubar‖ ^ 2)) :=
        tendsto_const_nhds.mul
          (((continuous_norm.tendsto ubar).comp (hu_lim.comp (StrictMono.tendsto_atTop hψ))).pow 2)
      exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun m ↦ hinner_le (φ (ψ m)))
    have hnorm_sq_pos : 0 < ‖ubar‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hubar_ne)
    nlinarith [hβ.2]
  · obtain ⟨ψ, hψ, hnorm_pos, hnorm_top⟩ := exists_unbounded_subseq vsub hv_bdd
    let ns : ℕ → ℕ := fun m ↦ φ (ψ m)
    have hns_top : Tendsto ns atTop atTop :=
      (StrictMono.tendsto_atTop hφ).comp (StrictMono.tendsto_atTop hψ)
    let vunit : ℕ → H := fun m ↦ ‖v (ns m)‖⁻¹ • v (ns m)
    have hvunit_sph : ∀ m, vunit m ∈ Metric.sphere (0 : H) 1 := by
      intro m
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (hnorm_pos m).le), inv_mul_cancel₀ (hnorm_pos m).ne']
    obtain ⟨vtilde, hvtilde_sph, χ, hχ, hvunit_lim⟩ :=
      (isCompact_sphere (0 : H) 1).tendsto_subseq hvunit_sph
    let ms : ℕ → ℕ := fun r ↦ ns (χ r)
    have hms_top : Tendsto ms atTop atTop := hns_top.comp (StrictMono.tendsto_atTop hχ)
    have hinv_r_lim : Tendsto (fun r ↦ ‖v (ms r)‖⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hnorm_top.comp (StrictMono.tendsto_atTop hχ))
    have happrox_v : ∀ r : ℕ, ∃ (α' : Fin (d + 1) → ℝ) (y' : Fin (d + 1) → H),
        (∀ j, 0 ≤ α' j) ∧ (∑ j, α' j = 1) ∧
        (∀ j, y' j ∈ Metric.ball xbar (ηseq (ms r)) ∩ Q) ∧
        ‖vunit (χ r) - ‖v (ms r)‖⁻¹ • ∑ j, α' j • gradient f (y' j)‖ ≤ ‖v (ms r)‖⁻¹ := by
      intro r
      obtain ⟨w', hw'_conv, hw'_dist⟩ := Metric.mem_closure_iff.1 (hv_mem (ms r)) 1 zero_lt_one
      rw [dist_eq_norm] at hw'_dist
      obtain ⟨α', g', hα'_nn, hα'_sum, hg'_img, hcomb⟩ := exists_caratheodory_combo hw'_conv
      choose y' hy'_mem hg'_eq using hg'_img
      refine ⟨α', y', hα'_nn, hα'_sum, hy'_mem, ?_⟩
      have hsum_eq : ∑ j, α' j • gradient f (y' j) = w' := by simpa [hg'_eq] using hcomb
      rw [hsum_eq]
      dsimp [vunit, ms]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
      exact mul_le_of_le_one_right (inv_nonneg.2 (norm_nonneg _)) hw'_dist.le
    choose α' y' hα'_nn hα'_sum hy'_mem hvunit_approx using happrox_v
    have hy'_lim (j : Fin (d + 1)) : Tendsto (fun r ↦ y' r j) atTop (𝓝 xbar) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (g := fun r ↦ ηseq (ms r)) (fun _ ↦ norm_nonneg _)
          (fun r ↦ ?_) (hηseq_lim.comp hms_top))
      have hb := Metric.mem_ball.1 (hy'_mem r j).1
      rw [dist_eq_norm] at hb
      simpa using hb.le
    have hvtilde_hzn : vtilde ∈ innerErealClarkeHorizonSubdiff F xbar :=
      tendsto_horizonSubdiff_of_scaled_caratheodory hV_open hxbar_V hf_cont hQ_diff hpt
        (fun r ↦ inv_pos.2 (hnorm_pos (χ r))) hinv_r_lim
        hα'_nn hα'_sum (fun r j ↦ (hy'_mem r j).2) hy'_lim
        hinv_r_lim hvunit_approx hvunit_lim
    have hint_neg : -ubar ∈ interior (polarSet (innerErealClarkeHorizonSubdiff F xbar)) := by
      rwa [hubar_eq_proj]
    obtain ⟨c, hc_pos, hc_le⟩ :=
      (mem_interior_polarSet_iff_exists_pos
        (isCone_innerErealClarkeHorizonSubdiff_of_nonempty
          ⟨0, innerHorizonSubdiff_subset_innerErealClarkeHorizonSubdiff hF_lsc
            (isCone_innerHorizonSubdiff_of_lsc hF_lsc).1⟩)).1 hint_neg
    have hinner_pos : 0 < ⟪vtilde, ubar⟫_ℝ := by
      have h1 := hc_le vtilde hvtilde_hzn
      rw [Metric.mem_sphere, dist_zero_right] at hvtilde_sph
      rw [hvtilde_sph, mul_one, inner_neg_left, real_inner_comm] at h1
      linarith
    have hinner_nonpos : ⟪vtilde, ubar⟫_ℝ ≤ 0 := by
      have hsub_top : Tendsto (fun r ↦ ψ (χ r)) atTop atTop :=
        (StrictMono.tendsto_atTop hψ).comp (StrictMono.tendsto_atTop hχ)
      have h1 : Tendsto (fun r ↦ ⟪vunit (χ r), u (ms r)⟫_ℝ) atTop (𝓝 ⟪vtilde, ubar⟫_ℝ) :=
        hvunit_lim.inner (hu_lim.comp hsub_top)
      have h2 : Tendsto (fun r ↦ ‖v (ms r)‖⁻¹ * (β * ‖u (ms r)‖ ^ 2)) atTop (𝓝 0) := by
        simpa using hinv_r_lim.mul (tendsto_const_nhds.mul
          (((continuous_norm.tendsto ubar).comp (hu_lim.comp hsub_top)).pow 2))
      refine le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun r ↦ ?_)
      dsimp [vunit, ms]
      rw [real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (hinner_le (ms r)) (inv_nonneg.2 (norm_nonneg _))
    linarith

end SubdifferentialApproximation

end Papers.arxiv_2107_04918
