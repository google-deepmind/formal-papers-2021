module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Bërdëllima, Gabriele Steidl, "On
   α-Firmly Nonexpansive Operators in r-Uniformly Convex Spaces", arXiv:2104.05304v3,
   https://arxiv.org/abs/2104.05304, DOI: https://doi.org/10.1007/s00025-021-01481-8. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.BrowderDemiclosed
public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import PaperLib.Analysis.NormedSpace.LpPowerConvexity
public import PaperLib.Analysis.NormedSpace.Opial
public import PaperLib.Analysis.NormedSpace.PowerUniformConvexity
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2104_05304.AlphaAveragedOperators
public import Papers.arxiv_2104_05304.Defs

import PaperLib.Analysis.NormedSpace.Smoothness
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.l2Space
import Papers.arxiv_2104_05304.QuasiAlphaFirmly

/-!
# Fixed-Point Convergence of Quasi $\alpha$-Firmly Nonexpansive Operators (`arXiv:2104.05304v3`)

This module formalizes Section 5 (`\label{s:fixedpoint}`, lines 708–996) of Arian Bërdëllima and
Gabriele Steidl, *On $\alpha$-Firmly Nonexpansive Operators in $r$-Uniformly Convex Spaces*
(`arXiv:2104.05304v3`), proved under standard Lean axioms:

1. **Asymptotic regularity (Lemma 5.1)**: equivalence between
   `IsAsymptoticallyRegular T` and `IsAsymptoticallyRegularOn Set.univ T`, and proof that every
   quasi $\alpha$-firmly nonexpansive operator on an $r$-uniformly convex space is asymptotically
   regular (`IsQuasiAlphaFirmlyNonexpansive.isAsymptoticallyRegular`).
2. **Opial-space weak and metric-projection convergence (Lemma 5.3, Theorem 5.4, Corollary 5.5)**:
   - Strict `limsup` Opial inequality (`\eqref{eq:equiv-Opial}`, `limsup_norm_sub_lt_of_hasOpial`).
   - Lemma 5.3: weak convergence of Fejér monotone sequences whose weak
     cluster points lie in a nonempty target set `S`.
   - Theorem 5.4: Opial's weak convergence theorem for asymptotically regular
     nonexpansive operators.
   - Corollary 5.5: weak convergence of `T^[n] x₀` to a unique fixed point
     `x_star ∈ Function.fixedPoints T` together with strong (norm) convergence of the metric
     projections `metricProj (Function.fixedPoints T) (T^[n] x₀) → x_star`.
3. **Smooth Banach spaces and Browder demiclosedness (Theorems 5.6–5.7, Corollary 5.8)**:
   - Uniform Gâteaux characterization of `HasFrechetDiffNorm X` on the unit sphere
     (`hasFrechetDiffNorm_iff_tendstoUniformlyOn_sphere`, lines 912–918).
   - Theorem 5.6: Browder's demiclosedness principle for `id - T`.
   - Theorem 5.7 and Corollary 5.8: weak
     cluster-point inclusion in `Function.fixedPoints T` on uniformly convex / $r$-uniformly convex
     Banach spaces, and weak convergence of the full Picard iteration under
     `[HasFrechetDiffNorm X]`, instantiated on infinite-dimensional `lp (fun _ : ℕ ↦ ℝ) p`
     (`1 < p < ∞`).

## Main declarations

* `Papers.arxiv_2104_05304.isAsymptoticallyRegular_iff_isAsymptoticallyRegularOn_univ`,
  `Papers.arxiv_2104_05304.IsQuasiAlphaFirmlyNonexpansive.isAsymptoticallyRegularAt`,
  `Papers.arxiv_2104_05304.IsQuasiAlphaFirmlyNonexpansive.isAsymptoticallyRegular`.
* `Papers.arxiv_2104_05304.limsup_norm_sub_lt_of_hasOpial`,
  `Papers.arxiv_2104_05304.existsUnique_mem_and_tendsto_toWeakSpace_of_fejer_opial`,
  `Papers.arxiv_2104_05304.existsUnique_fixedPoint_tendsto_toWeakSpace_opial`,
  `Papers.arxiv_2104_05304.existsUnique_fixedPoint_weak_and_metricProj_tendsto`.
* `Papers.arxiv_2104_05304.hasFrechetDiffNorm_iff_tendstoUniformlyOn_sphere`,
  `Papers.arxiv_2104_05304.browder_demiclosedOn_id_sub`,
  `Papers.arxiv_2104_05304.browder_demiclosedOn_and_fixedPoint_cluster_of_isBounded`,
  `exists_isWeakSeqClusterPt_and_mem_fixedPoints_of_isAsymptoticallyRegular`,
  `existsUnique_fixedPoint_tendsto_toWeakSpace_of_hasFrechetDiffNorm`,
  `IsQuasiAlphaFirmlyNonexpansive.exists_isWeakSeqClusterPt_and_mem_fixedPoints`,
  `IsQuasiAlphaFirmlyNonexpansive.existsUnique_fixedPoint_tendsto_toWeakSpace`,
  `Papers.arxiv_2104_05304.lp_weak_convergence_averaged_firstCoordProj`,
  `Papers.arxiv_2104_05304.lp_two_weak_and_metricProj_convergence_averaged_firstCoordProj`.

## Source correspondence

* `fne_Berdellima--Steidl.tex`:
  - Section 5, Lemma 5.1 (`\label{l:quasi-asym}`, lines 720–745), `\eqref{eq:equiv-Opial}`
    (lines 763–770), Lemma 5.3 (`\label{l:weakcluster}`, lines 789–834), Theorem 5.4
    (`\label{thm:opial}`, lines 839–870), Corollary 5.5 (`\label{th:fixedpoint}`, lines 874–909),
    Fréchet-differentiable norm characterization (lines 912–918), Theorem 5.6
    (`\label{th:browder}`, lines 927–930), Theorem 5.7 (`\label{th:separable}`, lines 935–980),
    and Corollary 5.8 (`\label{th:separable-p}`, lines 985–995).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_05304

open Bornology Filter Metric NormedSpace Real Set
open scoped ENNReal Topology

/-! ### Lemma 5.1: Asymptotic regularity of quasi $\alpha$-firmly nonexpansive operators -/

section AsymptoticRegularityQuasi

/-- `IsAsymptoticallyRegular T` coincides with `IsAsymptoticallyRegularOn Set.univ T`. -/
theorem isAsymptoticallyRegular_iff_isAsymptoticallyRegularOn_univ {X : Type*}
    [NormedAddCommGroup X] {T : X → X} :
    IsAsymptoticallyRegular T ↔ IsAsymptoticallyRegularOn Set.univ T := by
  simp [isAsymptoticallyRegular_iff_tendsto, isAsymptoticallyRegularOn_iff]

/-- Pointwise form of Lemma 5.1: every quasi $\alpha$-firmly nonexpansive operator on an
$r$-uniformly convex real seminormed space is asymptotically regular at every `x : X`. -/
theorem IsQuasiAlphaFirmlyNonexpansive.isAsymptoticallyRegularAt {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {r c α : ℝ}
    (hX : IsRUniformConvexWith X r c) {T : X → X}
    (hT : IsQuasiAlphaFirmlyNonexpansive r c α T) (x : X) :
    IsAsymptoticallyRegularAt T x := by
  obtain ⟨hr, hc, _⟩ := isRUniformConvexWith_iff.mp hX
  have hr0 : 0 < r := by linarith
  obtain ⟨hα, ⟨y, hy⟩, hineq⟩ := isQuasiAlphaFirmlyNonexpansive_iff_sub_fixedPt.mp hT
  have hqne := isQuasiNonexpansiveWithFix_iff.mp (hT.isQuasiNonexpansiveWithFix hr0 hc.le)
  let a : ℕ → ℝ := fun n ↦ ‖T^[n] x - y‖
  have hanti : Antitone a := antitone_nat_of_succ_le fun n ↦ by
    change ‖T^[n + 1] x - y‖ ≤ ‖T^[n] x - y‖
    rw [Function.iterate_succ_apply']
    exact hqne.2 (T^[n] x) y hy
  have hbdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩
  have ha_lim : Tendsto a atTop (𝓝 (⨅ n, a n)) := tendsto_atTop_ciInf hanti hbdd
  have har_lim : Tendsto (fun n ↦ (a n) ^ r) atTop (𝓝 ((⨅ n, a n) ^ r)) :=
    (Real.continuous_rpow_const hr0.le).continuousAt.tendsto.comp ha_lim
  have hdiff_lim : Tendsto (fun n ↦ (a n) ^ r - (a (n + 1)) ^ r) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n ↦ (a (n + 1)) ^ r) atTop (𝓝 ((⨅ n, a n) ^ r)) :=
      har_lim.comp (tendsto_add_atTop_nat 1)
    simpa only [sub_self] using har_lim.sub hshift
  let κ : ℝ := c / 2 * ((1 - α) / α)
  have hκ : 0 < κ := mul_pos (half_pos hc) (div_pos (sub_pos.mpr hα.2) hα.1)
  have hstep_bound : ∀ n : ℕ,
      ‖T^[n + 1] x - T^[n] x‖ ^ r ≤ κ⁻¹ * ((a n) ^ r - (a (n + 1)) ^ r) := fun n ↦ by
    have hstep := hineq (T^[n] x) y hy
    rw [← Function.iterate_succ_apply' T n x] at hstep
    have hmul : κ * ‖T^[n + 1] x - T^[n] x‖ ^ r ≤ (a n) ^ r - (a (n + 1)) ^ r := by
      dsimp [a, κ] at hstep ⊢
      linarith
    have hinv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hκ.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at hinv
  have hrpow_zero : Tendsto (fun n ↦ ‖T^[n + 1] x - T^[n] x‖ ^ r) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n ↦ κ⁻¹ * ((a n) ^ r - (a (n + 1)) ^ r)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hdiff_lim.const_mul κ⁻¹
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r) hstep_bound
  rw [isAsymptoticallyRegularAt_iff]
  have hinv_cont :=
    (Real.continuous_rpow_const (inv_nonneg.mpr hr0.le)).continuousAt.tendsto.comp hrpow_zero
  rw [Real.zero_rpow (inv_pos.mpr hr0).ne'] at hinv_cont
  refine hinv_cont.congr fun n ↦ ?_
  exact Real.rpow_rpow_inv (norm_nonneg _) hr0.ne'

/-- Lemma 5.1: every quasi $\alpha$-firmly nonexpansive operator on an
$r$-uniformly convex real seminormed space is asymptotically regular on `X`. -/
theorem IsQuasiAlphaFirmlyNonexpansive.isAsymptoticallyRegular {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {r c α : ℝ}
    (hX : IsRUniformConvexWith X r c) {T : X → X}
    (hT : IsQuasiAlphaFirmlyNonexpansive r c α T) :
    IsAsymptoticallyRegular T :=
  isAsymptoticallyRegular_iff.mpr fun x ↦ hT.isAsymptoticallyRegularAt hX x

end AsymptoticRegularityQuasi

/-! ### Opial's property, Lemma 5.3, Theorem 5.4, and Corollary 5.5 -/

section OpialAndMetricProjectionConvergence

private lemma isFejerMonotone_iterate_of_lipschitzWith_one {X : Type*} [PseudoMetricSpace X]
    {T : X → X} (hT : LipschitzWith 1 T) (x₀ : X) :
    Metric.IsFejerMonotone (Function.fixedPoints T) (fun n ↦ T^[n] x₀) :=
  Metric.isFejerMonotone_iff.mpr fun z hz n ↦ by
    rw [Function.iterate_succ_apply']
    nth_rw 1 [← hz.eq]
    simpa only [NNReal.coe_one, one_mul] using hT.dist_le_mul (T^[n] x₀) z

/-- Strict `limsup` Opial inequality (`\eqref{eq:equiv-Opial}`): in a real normed space satisfying
Opial's property, if `u n` converges weakly to `x` and `y ≠ x`, then
`limsup (fun n ↦ ‖u n - x‖) atTop < limsup (fun n ↦ ‖u n - y‖) atTop`. -/
theorem limsup_norm_sub_lt_of_hasOpial {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [HasOpial ℝ X] {u : ℕ → X} {x y : X}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x))) (hy : y ≠ x) :
    limsup (fun n ↦ ‖u n - x‖) atTop < limsup (fun n ↦ ‖u n - y‖) atTop :=
  NormedSpace.limsup_norm_sub_lt_of_tendsto_toWeakSpace hu hy

/-- Lemma 5.3: in a uniformly convex Banach space satisfying Opial's
property, if `u : ℕ → X` is Fejér monotone with respect to a nonempty set `S ⊆ X` and every
sequential weak cluster point of `u` belongs to `S`, then `u` converges weakly to a unique element
`x ∈ S`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_of_fejer_opial {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [UniformConvexSpace X]
    [HasOpial ℝ X] {S : Set X} (hS : S.Nonempty) {u : ℕ → X}
    (hu : Metric.IsFejerMonotone S u) (hcluster : ∀ z, IsWeakSeqClusterPt u z → z ∈ S) :
    ∃! x : X, x ∈ S ∧ Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) :=
  NormedSpace.existsUnique_mem_and_tendsto_toWeakSpace_of_isFejerMonotone_of_hasOpial
    hS hu hcluster

/-- Theorem 5.4 (`\label{thm:opial}`, Opial's theorem): in a uniformly convex Banach space
satisfying Opial's property, if `T : X → X` is nonexpansive (`LipschitzWith 1 T`), has nonempty
fixed-point set, and is asymptotically regular, then for every `x₀ : X` the iterates `T^[n] x₀`
converge weakly to a unique fixed point `x_star ∈ Function.fixedPoints T`. -/
theorem existsUnique_fixedPoint_tendsto_toWeakSpace_opial {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [UniformConvexSpace X]
    [HasOpial ℝ X] {T : X → X} (hT : LipschitzWith 1 T)
    (hFix : (Function.fixedPoints T).Nonempty) (hreg : IsAsymptoticallyRegular T) (x₀ : X) :
    ∃! x_star : X, x_star ∈ Function.fixedPoints T ∧
      Tendsto (fun n ↦ toWeakSpace ℝ X (T^[n] x₀)) atTop (𝓝 (toWeakSpace ℝ X x_star)) :=
  NormedSpace.existsUnique_fixedPoint_tendsto_toWeakSpace_of_hasOpial hT hFix
    (isAsymptoticallyRegular_iff_tendsto.mp hreg x₀)

/-- Corollary 5.5: in an $r$-uniformly convex Banach space satisfying
Opial's property, if `T : X → X` is nonexpansive (`LipschitzWith 1 T`) and quasi $\alpha$-firmly
nonexpansive, then for every `x₀ : X` there exists a unique `x_star ∈ Function.fixedPoints T` such
that `T^[n] x₀` converges weakly to `x_star` and the metric projections
`metricProj (Function.fixedPoints T) (T^[n] x₀)` converge strongly (in norm) to `x_star`. -/
theorem existsUnique_fixedPoint_weak_and_metricProj_tendsto {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {r c α : ℝ}
    (hX : IsRUniformConvexWith X r c) [HasOpial ℝ X] {T : X → X}
    (hT_lip : LipschitzWith 1 T) (hT : IsQuasiAlphaFirmlyNonexpansive r c α T) (x₀ : X) :
    ∃! x_star : X, x_star ∈ Function.fixedPoints T ∧
      Tendsto (fun n ↦ toWeakSpace ℝ X (T^[n] x₀)) atTop (𝓝 (toWeakSpace ℝ X x_star)) ∧
      Tendsto (fun n ↦ metricProj (Function.fixedPoints T) (T^[n] x₀)) atTop (𝓝 x_star) := by
  have : UniformConvexSpace X := hX.uniformConvexSpace
  obtain ⟨hr, hc, _⟩ := isRUniformConvexWith_iff.mp hX
  have hr0 : 0 < r := by linarith
  obtain ⟨hF_ne, hF_cl, hF_conv⟩ := hT.nonempty_isClosed_convex_fixedPoints hX
  have hreg : IsAsymptoticallyRegular T := hT.isAsymptoticallyRegular hX
  obtain ⟨x_star, ⟨hx_fix, hx_weak⟩, hx_uniq⟩ :=
    existsUnique_fixedPoint_tendsto_toWeakSpace_opial hT_lip hF_ne hreg x₀
  let F : Set X := Function.fixedPoints T
  let x : ℕ → X := fun n ↦ T^[n] x₀
  let p : ℕ → X := fun n ↦ metricProj F (x n)
  have hfejer : Metric.IsFejerMonotone F x := isFejerMonotone_iterate_of_lipschitzWith_one hT_lip x₀
  have hp_mem : ∀ n, p n ∈ F := fun n ↦ metricProj_mem hX hF_ne hF_cl hF_conv (x n)
  let d : ℕ → ℝ := fun n ↦ ‖x n - p n‖
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun n ↦ by
    have h1 : ‖x (n + 1) - p (n + 1)‖ ≤ ‖x (n + 1) - p n‖ :=
      norm_sub_metricProj_le hX hF_ne hF_cl hF_conv (x (n + 1)) (hp_mem n)
    have h2 : ‖x (n + 1) - p n‖ ≤ ‖x n - p n‖ := by
      simpa only [dist_eq_norm] using hfejer.dist_le_of_le (hp_mem n) (Nat.le_succ n)
    exact h1.trans h2
  have hd_lim : Tendsto d atTop (𝓝 (⨅ n, d n)) :=
    tendsto_atTop_ciInf hd_anti ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩
  have hdr_lim : Tendsto (fun n ↦ (d n) ^ r) atTop (𝓝 ((⨅ n, d n) ^ r)) :=
    (Real.continuous_rpow_const hr0.le).continuousAt.tendsto.comp hd_lim
  have hp_step : ∀ {m n : ℕ}, m ≤ n → c / 2 * ‖p n - p m‖ ^ r ≤ (d m) ^ r - (d n) ^ r := by
    intro m n hmn
    have hproj := norm_sub_metricProj_rpow_add_le hX hF_ne hF_cl hF_conv (x n) (hp_mem m)
    have hfej_mn : ‖x n - p m‖ ≤ d m := by
      simpa only [dist_eq_norm] using hfejer.dist_le_of_le (hp_mem m) hmn
    have hfej_rpow : ‖x n - p m‖ ^ r ≤ (d m) ^ r :=
      Real.rpow_le_rpow (norm_nonneg _) hfej_mn hr0.le
    dsimp [d, p] at hproj ⊢
    linarith
  have hp_cauchy : CauchySeq p := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hδ : 0 < c / 2 * (ε / 2) ^ r := mul_pos (half_pos hc) (Real.rpow_pos_of_pos hε2 r)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hdr_lim.cauchySeq (c / 2 * (ε / 2) ^ r) hδ
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have haux : ∀ {a b : ℕ}, a ≤ b → N ≤ a → N ≤ b → dist (p a) (p b) < ε := by
      intro a b hab ha hb
      have hdist_dr : |(d a) ^ r - (d b) ^ r| < c / 2 * (ε / 2) ^ r := by
        simpa only [Real.dist_eq] using hN a ha b hb
      have hcr : c / 2 * ‖p b - p a‖ ^ r < c / 2 * (ε / 2) ^ r :=
        (hp_step hab).trans_lt ((le_abs_self _).trans_lt hdist_dr)
      have hrpow_lt : ‖p b - p a‖ ^ r < (ε / 2) ^ r := lt_of_mul_lt_mul_left hcr (half_pos hc).le
      have hnorm_lt : ‖p b - p a‖ < ε / 2 := by
        by_contra! hge
        exact (Real.rpow_le_rpow hε2.le hge hr0.le).not_gt hrpow_lt
      rw [dist_comm, dist_eq_norm]
      linarith
    rcases le_total m n with hmn | hnm
    · exact haux hmn hm hn
    · rw [dist_comm]
      exact haux hnm hn hm
  obtain ⟨p_star, hp_lim⟩ := cauchySeq_tendsto_of_complete hp_cauchy
  have hp_star_mem : p_star ∈ F := hF_cl.mem_of_tendsto hp_lim (Eventually.of_forall hp_mem)
  have hxp_star_lim : Tendsto (fun n ↦ ‖x n - p_star‖) atTop (𝓝 (⨅ n, d n)) := by
    have hupper : Tendsto (fun n ↦ d n + ‖p n - p_star‖) atTop (𝓝 (⨅ n, d n)) := by
      simpa only [add_zero] using hd_lim.add (tendsto_iff_norm_sub_tendsto_zero.mp hp_lim)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hd_lim hupper
      (fun n ↦ norm_sub_metricProj_le hX hF_ne hF_cl hF_conv (x n) hp_star_mem)
      (fun n ↦ ?_)
    calc ‖x n - p_star‖
        = ‖(x n - p n) + (p n - p_star)‖ := by abel_nf
      _ ≤ d n + ‖p n - p_star‖ := norm_add_le _ _
  obtain ⟨L_star, hL_star0, hx_star_dist⟩ := hfejer.exists_tendsto_dist hx_fix
  have hx_star_lim : Tendsto (fun n ↦ ‖x n - x_star‖) atTop (𝓝 L_star) := by
    simpa only [dist_eq_norm] using hx_star_dist
  have hd_le_L : ⨅ n, d n ≤ L_star := by
    have hx_star_rpow : Tendsto (fun n ↦ ‖x n - x_star‖ ^ r) atTop (𝓝 (L_star ^ r)) :=
      (Real.continuous_rpow_const hr0.le).continuousAt.tendsto.comp hx_star_lim
    have hdr_le : ∀ n, (d n) ^ r ≤ ‖x n - x_star‖ ^ r := fun n ↦ by
      have hproj := norm_sub_metricProj_rpow_add_le hX hF_ne hF_cl hF_conv (x n) hx_fix
      have hnn : 0 ≤ c / 2 * ‖p n - x_star‖ ^ r :=
        mul_nonneg (half_pos hc).le (Real.rpow_nonneg (norm_nonneg _) r)
      dsimp [d, p] at hproj ⊢
      linarith
    have hrpow_le : (⨅ n, d n) ^ r ≤ L_star ^ r :=
      le_of_tendsto_of_tendsto hdr_lim hx_star_rpow (Eventually.of_forall hdr_le)
    by_contra! hgt
    exact (Real.rpow_lt_rpow hL_star0 hgt hr0).not_ge hrpow_le
  have hp_eq : p_star = x_star := by
    by_contra hp_ne
    have hopial := (hasOpialShifted_iff.mp (inferInstance : HasOpialShifted ℝ X)) hx_weak hp_ne
    rw [hx_star_lim.liminf_eq, hxp_star_lim.liminf_eq] at hopial
    exact hopial.not_ge hd_le_L
  rw [hp_eq] at hp_lim
  exact ⟨x_star, ⟨hx_fix, hx_weak, hp_lim⟩,
    fun y ⟨hy_fix, hy_weak, _⟩ ↦ hx_uniq y ⟨hy_fix, hy_weak⟩⟩

end OpialAndMetricProjectionConvergence

/-! ### Uniform Gâteaux characterization of Fréchet-differentiable norm, Theorems 5.6–5.7, and
Corollary 5.8 -/

section SmoothAndDemiclosedConvergence

/-- Characterization of a Fréchet-differentiable norm via uniform Gâteaux convergence on the unit
sphere (`fne_Berdellima--Steidl.tex:912-918`): `HasFrechetDiffNorm X` holds if and only if for
every `x ∈ Metric.sphere (0 : X) 1`, `(‖x + t • y‖ - ‖x‖) / t` converges uniformly in
`y ∈ Metric.sphere (0 : X) 1` as `t → 0` (`t ≠ 0`). -/
theorem hasFrechetDiffNorm_iff_tendstoUniformlyOn_sphere {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    HasFrechetDiffNorm X ↔
      ∀ x ∈ Metric.sphere (0 : X) 1, ∃ g : X → ℝ,
        TendstoUniformlyOn (fun (t : ℝ) (y : X) ↦ (‖x + t • y‖ - ‖x‖) / t) g
          (𝓝[≠] (0 : ℝ)) (Metric.sphere (0 : X) 1) := by
  rw [hasFrechetDiffNorm_iff]
  constructor
  · intro hdiff x hx_sph
    have hx_norm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx_sph
    have hx_ne : x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hx_norm; norm_num at hx_norm
    let L : X →L[ℝ] ℝ := fderiv ℝ (fun z : X ↦ ‖z‖) x
    have hfd : HasFDerivAt (fun z : X ↦ ‖z‖) L x := (hdiff hx_ne).hasFDerivAt
    refine ⟨fun y ↦ L y, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
    have hlo := (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hfd))
      (half_pos hε)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hlo
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ),
      self_mem_nhdsWithin] with t ht_ball ht_ne y hy_sph
    have ht0 : t ≠ 0 := ht_ne
    have ht_abs_pos : 0 < |t| := abs_pos.mpr ht0
    have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy_sph
    have hty_norm : ‖t • y‖ = |t| := by rw [norm_smul, Real.norm_eq_abs, hy_norm, mul_one]
    have hty_ball : t • y ∈ Metric.ball (0 : X) δ := by
      rw [Metric.mem_ball, dist_zero_right, hty_norm]
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht_ball
    have hbound := hball (t • y) hty_ball
    rw [L.map_smul, smul_eq_mul, Real.norm_eq_abs, hty_norm] at hbound
    rw [Real.dist_eq, abs_sub_comm]
    have hquot : |(‖x + t • y‖ - ‖x‖) / t - L y| = |‖x + t • y‖ - ‖x‖ - t * L y| / |t| := by
      have h1 : (‖x + t • y‖ - ‖x‖) / t - L y = (‖x + t • y‖ - ‖x‖ - t * L y) / t := by
        field_simp [ht0]
      rw [h1, abs_div]
    rw [hquot, div_lt_iff₀ ht_abs_pos]
    linarith [mul_lt_mul_of_pos_right (half_lt_self hε) ht_abs_pos]
  · intro hunif x hx_ne
    have hsphere_fd : ∀ u ∈ Metric.sphere (0 : X) 1,
        DifferentiableAt ℝ (fun z : X ↦ ‖z‖) u := by
      intro u hu_sph
      have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
      obtain ⟨g, hg_unif⟩ := hunif u hu_sph
      obtain ⟨L, hL_mem⟩ := TauCeti.dualitySet_nonempty ℝ u
      obtain ⟨hLu, hLn⟩ := TauCeti.mem_dualitySet_iff.mp hL_mem
      have hLn_le : ‖L‖ ≤ 1 := by rw [hLn, hu_norm]
      have hLu_eq : L u = ‖u‖ := by rw [hLu, hu_norm]; norm_num
      have hg_eq_L : ∀ y ∈ Metric.sphere (0 : X) 1, g y = L y := fun y hy_sph ↦ by
        have h_at : Tendsto (fun t : ℝ ↦ (‖u + t • y‖ - ‖u‖) / t) (𝓝[≠] 0) (𝓝 (g y)) :=
          hg_unif.tendsto_at hy_sph
        have h_pos : Tendsto (fun t : ℝ ↦ (‖u + t • y‖ - ‖u‖) / t) (𝓝[>] 0) (𝓝 (g y)) :=
          h_at.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
        have h_neg : Tendsto (fun t : ℝ ↦ (‖u + t • y‖ - ‖u‖) / t) (𝓝[<] 0) (𝓝 (g y)) :=
          h_at.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)
        have h1 : g y = normTangentPos u y :=
          tendsto_nhds_unique h_pos (NormedSpace.tendsto_norm_sub_div_nhdsGT_zero u y)
        have h2 : g y = normTangentNeg u y :=
          tendsto_nhds_unique h_neg (NormedSpace.tendsto_norm_sub_div_nhdsLT_zero u y)
        have hle := NormedSpace.normTangentNeg_le_apply_of_norm_le_one hLn_le hLu_eq y
        have hge := NormedSpace.apply_le_normTangentPos_of_norm_le_one hLn_le hLu_eq y
        linarith
      refine HasFDerivAt.differentiableAt (f' := L) ?_
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hev := (Metric.tendstoUniformlyOn_iff.mp hg_unif) c hc
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
      filter_upwards [Metric.ball_mem_nhds (0 : X) hδ] with h hh
      rcases eq_or_ne h 0 with rfl | hh_ne
      · simp
      · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
        let y : X := ‖h‖⁻¹ • h
        have hy_sph : y ∈ Metric.sphere (0 : X) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le), inv_mul_cancel₀ hh_pos.ne']
        have ht_ball : ‖h‖ ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hh_pos.le]
          simpa [Metric.mem_ball, dist_zero_right] using hh
        have hquot := hball ‖h‖ ht_ball hh_pos.ne' y hy_sph
        rw [hg_eq_L y hy_sph, Real.dist_eq, abs_sub_comm] at hquot
        have hsmul_y : ‖h‖ • y = h := smul_inv_smul₀ hh_pos.ne' h
        have hLy : ‖h‖ * L y = L h := by
          rw [← smul_eq_mul, ← L.map_smul, hsmul_y]
        have hmul := mul_lt_mul_of_pos_right hquot hh_pos
        have hsub_eq : ((‖u + ‖h‖ • y‖ - ‖u‖) / ‖h‖ - L y) * ‖h‖ =
            ‖u + h‖ - ‖u‖ - L h := by
          rw [sub_mul, div_mul_cancel₀ _ hh_pos.ne', hsmul_y, mul_comm (L y) ‖h‖, hLy]
        have hlhs : |(‖u + ‖h‖ • y‖ - ‖u‖) / ‖h‖ - L y| * ‖h‖ =
            ‖‖u + h‖ - ‖u‖ - L h‖ := by
          rw [Real.norm_eq_abs, ← hsub_eq, abs_mul, abs_of_pos hh_pos]
        linarith
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    let u : X := ‖x‖⁻¹ • x
    have hu_sph : u ∈ Metric.sphere (0 : X) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    let S : X →L[ℝ] X := ‖x‖⁻¹ • ContinuousLinearMap.id ℝ X
    have hdiff_comp : DifferentiableAt ℝ (fun z : X ↦ ‖x‖ * ‖S z‖) x :=
      ((hsphere_fd u hu_sph).comp x S.differentiableAt).const_mul ‖x‖
    have hfun_eq : (fun z : X ↦ ‖x‖ * ‖S z‖) = (fun z : X ↦ ‖z‖) := by
      ext z
      dsimp [S]
      rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), mul_inv_cancel_left₀ hx_pos.ne']
    rwa [hfun_eq] at hdiff_comp

/-- Theorem 5.6 (`\label{th:browder}`, Browder's demiclosedness principle): in a uniformly convex
real normed space, if `C ⊆ X` is convex and `T : X → X` is nonexpansive on `C`, then `id - T` is
sequentially weakly demiclosed on `C`. -/
theorem browder_demiclosedOn_id_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [UniformConvexSpace X] {C : Set X} (hCconv : Convex ℝ C) {T : X → X}
    (hT : IsNonexpansiveOn C T) :
    IsDemiclosedOn C (fun z ↦ z - T z) :=
  NormedSpace.isDemiclosedOn_id_sub_of_isNonexpansiveOn hCconv hT

/-- Theorem 5.6 on a bounded closed convex subset `C` of a uniformly convex Banach space: `id - T`
is demiclosed on `C`, weak limits of sequences in `C` belong to `C`, and every sequence `(u n)` in
`C` with `u n - T (u n) → 0` has a weak sequential cluster point in `fixedPointsOn C T`. -/
theorem browder_demiclosedOn_and_fixedPoint_cluster_of_isBounded {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [UniformConvexSpace X]
    {C : Set X} (hCbdd : IsBounded C) (hCcl : IsClosed C) (hCconv : Convex ℝ C) {T : X → X}
    (hT : IsNonexpansiveOn C T) :
    IsDemiclosedOn C (fun z ↦ z - T z) ∧
      ∀ u : ℕ → X, (∀ n, u n ∈ C) → Tendsto (fun n ↦ u n - T (u n)) atTop (𝓝 0) →
        ∃ x_star ∈ fixedPointsOn C T, IsWeakSeqClusterPt u x_star :=
  ⟨NormedSpace.isDemiclosedOn_id_sub_of_isNonexpansiveOn hCconv hT, fun _ huC hres ↦
    NormedSpace.exists_mem_fixedPointsOn_isWeakSeqClusterPt_of_isBounded
      hCbdd hCcl hCconv hT huC hres⟩

/-- Theorem 5.7 (part 1): in a uniformly convex Banach space, if `T : X → X`
is nonexpansive (`LipschitzWith 1 T`), has nonempty fixed-point set, and is asymptotically regular,
then for every `x₀ : X` the iterate sequence `T^[n] x₀` admits a weak sequential cluster point in
`Function.fixedPoints T`, and every weak sequential cluster point of `T^[n] x₀` belongs to
`Function.fixedPoints T`. -/
theorem exists_isWeakSeqClusterPt_and_mem_fixedPoints_of_isAsymptoticallyRegular {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [UniformConvexSpace X]
    {T : X → X} (hT : LipschitzWith 1 T) (hFix : (Function.fixedPoints T).Nonempty)
    (hreg : IsAsymptoticallyRegular T) (x₀ : X) :
    (∃ x_star ∈ Function.fixedPoints T, IsWeakSeqClusterPt (fun n ↦ T^[n] x₀) x_star) ∧
      ∀ z, IsWeakSeqClusterPt (fun n ↦ T^[n] x₀) z → z ∈ Function.fixedPoints T := by
  obtain ⟨⟨x_star, hx_cl⟩, hall⟩ :=
    NormedSpace.exists_isWeakSeqClusterPt_and_forall_mem_fixedPoints hT hFix
      (isAsymptoticallyRegular_iff_tendsto.mp hreg x₀)
  exact ⟨⟨x_star, hall x_star hx_cl, hx_cl⟩, hall⟩

/-- Theorem 5.7 (part 2): in a uniformly convex Banach space with a Fréchet
differentiable norm, if `T : X → X` is nonexpansive (`LipschitzWith 1 T`), has nonempty fixed-point
set, and is asymptotically regular, then for every `x₀ : X` the iterates `T^[n] x₀` converge weakly
to a unique fixed point `x_star ∈ Function.fixedPoints T`. -/
theorem existsUnique_fixedPoint_tendsto_toWeakSpace_of_hasFrechetDiffNorm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [UniformConvexSpace X]
    [HasFrechetDiffNorm X] {T : X → X} (hT : LipschitzWith 1 T)
    (hFix : (Function.fixedPoints T).Nonempty) (hreg : IsAsymptoticallyRegular T) (x₀ : X) :
    ∃! x_star : X, x_star ∈ Function.fixedPoints T ∧
      Tendsto (fun n ↦ toWeakSpace ℝ X (T^[n] x₀)) atTop (𝓝 (toWeakSpace ℝ X x_star)) :=
  NormedSpace.existsUnique_fixedPoint_tendsto_toWeakSpace_of_differentiableAt_norm
    (fun _ hz ↦ HasFrechetDiffNorm.differentiableAt_norm hz) hT hFix
    (isAsymptoticallyRegular_iff_tendsto.mp hreg x₀)

/-- Corollary 5.8 (part 1): in an $r$-uniformly convex Banach space, if
`T : X → X` is nonexpansive (`LipschitzWith 1 T`) and quasi $\alpha$-firmly nonexpansive, then for
every `x₀ : X` the iterates `T^[n] x₀` admit a weak sequential cluster point in
`Function.fixedPoints T` and every weak sequential cluster point lies in
`Function.fixedPoints T`. -/
theorem IsQuasiAlphaFirmlyNonexpansive.exists_isWeakSeqClusterPt_and_mem_fixedPoints {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {r c α : ℝ}
    (hX : IsRUniformConvexWith X r c) {T : X → X} (hT_lip : LipschitzWith 1 T)
    (hT : IsQuasiAlphaFirmlyNonexpansive r c α T) (x₀ : X) :
    (∃ x_star ∈ Function.fixedPoints T, IsWeakSeqClusterPt (fun n ↦ T^[n] x₀) x_star) ∧
      ∀ z, IsWeakSeqClusterPt (fun n ↦ T^[n] x₀) z → z ∈ Function.fixedPoints T := by
  have : UniformConvexSpace X := hX.uniformConvexSpace
  exact exists_isWeakSeqClusterPt_and_mem_fixedPoints_of_isAsymptoticallyRegular hT_lip
    (isQuasiAlphaFirmlyNonexpansive_iff.mp hT).2.1 (hT.isAsymptoticallyRegular hX) x₀

/-- Corollary 5.8 (part 2): in an $r$-uniformly convex Banach space with a
Fréchet differentiable norm, if `T : X → X` is nonexpansive (`LipschitzWith 1 T`) and quasi
$\alpha$-firmly nonexpansive, then for every `x₀ : X` the iterates `T^[n] x₀` converge weakly to a
unique fixed point `x_star ∈ Function.fixedPoints T`. -/
theorem IsQuasiAlphaFirmlyNonexpansive.existsUnique_fixedPoint_tendsto_toWeakSpace {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [HasFrechetDiffNorm X] {r c α : ℝ}
    (hX : IsRUniformConvexWith X r c) {T : X → X} (hT_lip : LipschitzWith 1 T)
    (hT : IsQuasiAlphaFirmlyNonexpansive r c α T) (x₀ : X) :
    ∃! x_star : X, x_star ∈ Function.fixedPoints T ∧
      Tendsto (fun n ↦ toWeakSpace ℝ X (T^[n] x₀)) atTop (𝓝 (toWeakSpace ℝ X x_star)) := by
  have : UniformConvexSpace X := hX.uniformConvexSpace
  exact existsUnique_fixedPoint_tendsto_toWeakSpace_of_hasFrechetDiffNorm hT_lip
    (isQuasiAlphaFirmlyNonexpansive_iff.mp hT).2.1 (hT.isAsymptoticallyRegular hX) x₀

end SmoothAndDemiclosedConvergence

/-! ### Infinite-dimensional $\ell^p(\mathbb{N})$ (`1 < p < ∞`) instantiations of Corollaries 5.5
and 5.8 -/

section LpConvergenceWitnesses

private lemma lipschitzWith_one_lpFirstCoordProj {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    LipschitzWith 1 (lpFirstCoordProj p) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hsub : lpFirstCoordProj p x - lpFirstCoordProj p y =
      lp.single (E := fun _ : ℕ ↦ ℝ) p 0 ((x - y) 0) := by
    rw [lpFirstCoordProj_def, lpFirstCoordProj_def]
    ext i
    by_cases hi : i = 0
    · subst hi; simp
    · simp
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  rw [hsub, lp.norm_single hp0]
  exact lp.norm_apply_le_norm hp0.ne' (x - y) 0

private lemma isAlphaAveraged_half_lpFirstCoordProj {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    IsAlphaAveraged (1 / 2)
      (fun x : lp (fun _ : ℕ ↦ ℝ) p ↦ (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • lpFirstCoordProj p x) := by
  rw [isAlphaAveraged_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, lpFirstCoordProj p, lipschitzWith_one_lpFirstCoordProj,
    fun x ↦ ?_⟩
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]

/-- Non-vacuity instantiation of Corollary 5.8 on infinite-dimensional `lp (fun _ : ℕ ↦ ℝ) p` for
every `1 < p < ∞`: the damped coordinate projection
`T x = (1 / 2) • x + (1 / 2) • lpFirstCoordProj p x` is $1$-Lipschitz, nontrivial
(`T (e₁) ≠ e₁`), and quasi $(1 / 2)$-firmly nonexpansive with $1$-dimensional fixed-point subspace,
and for every `x₀ : lp (fun _ : ℕ ↦ ℝ) p` its iterates converge weakly to a unique fixed point. -/
theorem lp_weak_convergence_averaged_firstCoordProj {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (x₀ : lp (fun _ : ℕ ↦ ℝ) p) :
    let T : lp (fun _ : ℕ ↦ ℝ) p → lp (fun _ : ℕ ↦ ℝ) p :=
      fun x ↦ (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • lpFirstCoordProj p x
    T (lp.single (E := fun _ : ℕ ↦ ℝ) p 1 1) ≠ lp.single (E := fun _ : ℕ ↦ ℝ) p 1 1 ∧
      LipschitzWith 1 T ∧
      (∃ c > 0, IsQuasiAlphaFirmlyNonexpansive (max 2 p.toReal) c (1 / 2) T) ∧
      ∃! x_star : lp (fun _ : ℕ ↦ ℝ) p, x_star ∈ Function.fixedPoints T ∧
        Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) p) (T^[n] x₀))
          atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) p) x_star)) := by
  intro T
  have : HasFrechetDiffNorm (lp (fun _ : ℕ ↦ ℝ) p) := lp.hasFrechetDiffNorm hp1 hp_top
  have havg : IsAlphaAveraged (1 / 2) T := isAlphaAveraged_half_lpFirstCoordProj
  have hlip : LipschitzWith 1 T := havg.lipschitzWith_one
  obtain ⟨c, hX⟩ := isRUniformConvex_iff.mp (lp.exists_isRUniformConvex (ι := ℕ) hp1 hp_top)
  have hc : 0 < c := (isRUniformConvexWith_iff.mp hX).2.1
  have hfirm : IsAlphaFirmlyNonexpansive (max 2 p.toReal) c (1 / 2) T :=
    havg.isAlphaFirmlyNonexpansive hX
  have h0_fix : (0 : lp (fun _ : ℕ ↦ ℝ) p) ∈ Function.fixedPoints T := by
    change (1 / 2 : ℝ) • (0 : lp (fun _ : ℕ ↦ ℝ) p) +
      (1 / 2 : ℝ) • lpFirstCoordProj p 0 = 0
    rw [lpFirstCoordProj_def]
    simp
  have hquasi : IsQuasiAlphaFirmlyNonexpansive (max 2 p.toReal) c (1 / 2) T :=
    hfirm.isQuasiAlphaFirmlyNonexpansive ⟨0, h0_fix⟩
  have hne_id : T (lp.single (E := fun _ : ℕ ↦ ℝ) p 1 1) ≠
      lp.single (E := fun _ : ℕ ↦ ℝ) p 1 1 := by
    intro heq
    have h1 := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) p ↦ f 1) heq
    change (1 / 2 : ℝ) * lp.single (E := fun _ : ℕ ↦ ℝ) p 1 (1 : ℝ) 1 +
        (1 / 2 : ℝ) * lpFirstCoordProj p (lp.single (E := fun _ : ℕ ↦ ℝ) p 1 1) 1 =
      lp.single (E := fun _ : ℕ ↦ ℝ) p 1 (1 : ℝ) 1 at h1
    rw [lpFirstCoordProj_apply_ne_zero _ _ one_ne_zero, lp.single_apply_self] at h1
    norm_num at h1
  exact ⟨hne_id, hlip, ⟨c, hc, hquasi⟩,
    hquasi.existsUnique_fixedPoint_tendsto_toWeakSpace hX hlip x₀⟩

/-- Non-vacuity instantiation of Corollary 5.5 on infinite-dimensional `lp (fun _ : ℕ ↦ ℝ) 2`:
for `T x = (1 / 2) • x + (1 / 2) • lpFirstCoordProj 2 x`, every hypothesis (`IsRUniformConvexWith`,
`HasOpial`, `LipschitzWith 1`, `IsQuasiAlphaFirmlyNonexpansive`) holds jointly and both `T^[n] x₀`
(weakly) and `metricProj (Function.fixedPoints T) (T^[n] x₀)` (in norm) converge to a unique fixed
point. -/
theorem lp_two_weak_and_metricProj_convergence_averaged_firstCoordProj
    (x₀ : lp (fun _ : ℕ ↦ ℝ) 2) :
    let T : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 :=
      fun x ↦ (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • lpFirstCoordProj 2 x
    ∃! x_star : lp (fun _ : ℕ ↦ ℝ) 2, x_star ∈ Function.fixedPoints T ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (T^[n] x₀))
        atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x_star)) ∧
      Tendsto (fun n ↦ metricProj (Function.fixedPoints T) (T^[n] x₀)) atTop (𝓝 x_star) := by
  intro T
  have hX : IsRUniformConvexWith (lp (fun _ : ℕ ↦ ℝ) 2) 2 2 :=
    InnerProductSpace.isRUniformConvexWith_two_two
  have havg : IsAlphaAveraged (1 / 2) T := isAlphaAveraged_half_lpFirstCoordProj
  have hlip : LipschitzWith 1 T := havg.lipschitzWith_one
  have h0_fix : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ Function.fixedPoints T := by
    change (1 / 2 : ℝ) • (0 : lp (fun _ : ℕ ↦ ℝ) 2) +
      (1 / 2 : ℝ) • lpFirstCoordProj 2 0 = 0
    rw [lpFirstCoordProj_def]
    simp
  have hquasi : IsQuasiAlphaFirmlyNonexpansive 2 2 (1 / 2) T :=
    (havg.isAlphaFirmlyNonexpansive hX).isQuasiAlphaFirmlyNonexpansive ⟨0, h0_fix⟩
  exact existsUnique_fixedPoint_weak_and_metricProj_tendsto hX hlip hquasi x₀

end LpConvergenceWitnesses

end Papers.arxiv_2104_05304
