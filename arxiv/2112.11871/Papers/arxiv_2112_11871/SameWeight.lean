module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richárd Grünwald, Zsolt Páles, "Local and
   global comparison of generalized Bajraktarević means", arXiv:2112.11871 (v2),
   https://arxiv.org/abs/2112.11871. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2112_11871.Defs
public import Papers.arxiv_2112_11871.GlobalComparison

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Same-Weight Equivalence for Global and Local Comparison

This module formalizes the same-weight characterization (`p = q`) of global and local comparison
for `n`-variable generalized Bajraktarević means (`2 ≤ n`) from Richárd Grünwald and Zsolt Páles,
*"Local and global comparison of generalized Bajraktarević means"* (`arXiv:2112.11871v2`,
Section 3, Theorem 3), under standard Lean axioms:

1. **Same-weight `List.TFAE` equivalence (`thm3_tfae`)** linking global comparison, local
   comparison, monotonicity of `|deriv g| / |deriv f|`, log-derivative comparison,
   convexity/concavity of `g ∘ intervalInv I f`, and the global slope inequality.
2. **Pairwise characterizations** (`thm3_unconditional`, `thm3_globally_iff_locally`,
   `thm3_locally_iff_monotone`, `thm3_globally_iff_monotone`, `thm3_monotone_iff_logDeriv_le`,
   `thm3_logDeriv_le_iff_convex_concave`, `thm3_globally_iff_convex_concave`,
   `thm3_locally_iff_convex_concave`, `thm3_globally_iff_gsc`, `thm3_locally_iff_gsc`,
   `thm3_monotone_iff_gsc`).
3. **Sharpness counterexample at `n = 1` (`thm3_n_eq_one_counterexample`)**.

## Main declarations

* `Papers.arxiv_2112_11871.thm3_tfae`, `Papers.arxiv_2112_11871.thm3_unconditional`
* `Papers.arxiv_2112_11871.thm3_globally_iff_locally`
* `Papers.arxiv_2112_11871.thm3_locally_iff_monotone`
* `Papers.arxiv_2112_11871.thm3_globally_iff_monotone`
* `Papers.arxiv_2112_11871.thm3_monotone_iff_logDeriv_le`
* `Papers.arxiv_2112_11871.thm3_logDeriv_le_iff_convex_concave`
* `Papers.arxiv_2112_11871.thm3_globally_iff_convex_concave`
* `Papers.arxiv_2112_11871.thm3_locally_iff_convex_concave`
* `Papers.arxiv_2112_11871.thm3_globally_iff_gsc`
* `Papers.arxiv_2112_11871.thm3_locally_iff_gsc`
* `Papers.arxiv_2112_11871.thm3_monotone_iff_gsc`
* `Papers.arxiv_2112_11871.thm3_n_eq_one_counterexample`

## Source correspondence

* `main.tex` (`arXiv:2112.11871v2`, Section 3):
  * `\Thm{3}`: `thm3_tfae`, `thm3_unconditional`, `thm3_*`,
    `thm3_n_eq_one_counterexample`.

## Formalization Notes

* **Omitted `2 ≤ n` arity hypothesis in `\Thm{3}` (`arXiv:2112.11871v2`, Section 3)**:
  When `n = 1`, every generalized Bajraktarević mean collapses to the projection
  `A_{f,p}(x₁) = x₁` (`Real.bajraktarevicMean_finOne`), so global and local comparison hold
  unconditionally, whereas necessity of monotonicity of `|g' / f'|` fails
  (`thm3_n_eq_one_counterexample`). The characterizations incorporate the repaired `2 ≤ n`
  hypothesis.
-/

@[expose] public section

open Filter Function PaperLib Set
open scoped Topology

namespace Papers.arxiv_2112_11871

/-! ### 1. Same-Weight Equivalence (`thm3`) and `n = 1` Counterexample -/

private lemma differentiableAt_deriv_of_contDiffOn {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) {y : ℝ} (hy : y ∈ I) :
    DifferentiableAt ℝ (deriv f) y :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp y
    (((hf.contDiffAt (hI.mem_nhds hy)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero)

private lemma deriv_nonneg_of_monotoneOn {I : Set ℝ} (hI : IsOpen I) {ψ : ℝ → ℝ}
    (hmono : MonotoneOn ψ I) {y ψ' : ℝ} (hy : y ∈ I) (hψ : HasDerivAt ψ ψ' y) :
    0 ≤ ψ' := by
  have htend : Tendsto (slope ψ y) (𝓝[>] y) (𝓝 ψ') :=
    (hasDerivAt_iff_tendsto_slope.mp hψ).mono_left (nhdsWithin_mono y fun _ h ↦ ne_of_gt h)
  have hev : ∀ᶠ x in 𝓝[>] y, 0 ≤ slope ψ y x := by
    filter_upwards [nhdsWithin_le_nhds (hI.mem_nhds hy), self_mem_nhdsWithin] with x hx hxy
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmono hy hx hxy.le)) (sub_pos.mpr hxy).le
  exact ge_of_tendsto htend hev

private lemma comp_intervalInv_deriv_formulas {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hg : ContDiffOn ℝ 2 g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0) :
    let h : ℝ → ℝ := g ∘ Real.intervalInv I f
    (∀ u ∈ f '' I, HasDerivAt h
      (deriv g (Real.intervalInv I f u) / deriv f (Real.intervalInv I f u)) u) ∧
      (∀ y ∈ I, HasDerivAt (deriv h)
        ((deriv g y / deriv f y ^ 2) *
          (deriv (deriv g) y / deriv g y - deriv (deriv f) y / deriv f y)) (f y)) := by
  intro h
  have hf_diff : DifferentiableOn ℝ f I := hf.differentiableOn (by norm_num)
  have hg_diff : DifferentiableOn ℝ g I := hg.differentiableOn (by norm_num)
  have hf_mono := hI.strictMonoOn_or_strictAntiOn hf_diff hf'
  have hf_inj := Real.injOn_of_strictMono_or_strictAnti hf_mono
  have hJ_open : IsOpen (f '' I) := hI.isOpen_image hf.continuousOn hf_mono
  have hfirst : ∀ u ∈ f '' I, HasDerivAt h
      (deriv g (Real.intervalInv I f u) / deriv f (Real.intervalInv I f u)) u := by
    intro u hu
    set z : ℝ := Real.intervalInv I f u
    have hz : z ∈ I := Real.intervalInv_mem hu
    have h1 : HasDerivAt (Real.intervalInv I f) (deriv f z)⁻¹ u :=
      (Real.apply_intervalInv_eq hu) ▸ Real.hasDerivAt_intervalInv hI hf_diff hf' hz
    have h2 : HasDerivAt g (deriv g z) z :=
      (hg_diff.differentiableAt (hI.isOpen.mem_nhds hz)).hasDerivAt
    simpa only [h, Function.comp_def, div_eq_mul_inv] using h2.comp u h1
  refine ⟨hfirst, fun y hy ↦ ?_⟩
  set u₀ : ℝ := f y
  have hu₀ : u₀ ∈ f '' I := Set.mem_image_of_mem f hy
  have hinv_y : Real.intervalInv I f u₀ = y := Real.intervalInv_apply_eq hf_inj hy
  have hev : deriv h =ᶠ[𝓝 u₀]
      fun u ↦ deriv g (Real.intervalInv I f u) / deriv f (Real.intervalInv I f u) :=
    eventuallyEq_of_mem (hJ_open.mem_nhds hu₀) fun u hu ↦ (hfirst u hu).deriv
  have hf2 := differentiableAt_deriv_of_contDiffOn hI.isOpen hf hy
  have hg2 := differentiableAt_deriv_of_contDiffOn hI.isOpen hg hy
  have h_inv : HasDerivAt (Real.intervalInv I f) (deriv f y)⁻¹ u₀ :=
    Real.hasDerivAt_intervalInv hI hf_diff hf' hy
  have h_dg := hg2.hasDerivAt.comp_of_eq u₀ h_inv hinv_y.symm
  have h_df := hf2.hasDerivAt.comp_of_eq u₀ h_inv hinv_y.symm
  have hne_f : deriv f (Real.intervalInv I f u₀) ≠ 0 := by simpa only [hinv_y] using hf' y hy
  have h_div := (h_dg.div h_df hne_f).congr_of_eventuallyEq hev
  dsimp only [Function.comp_def] at h_div
  rw [hinv_y] at h_div
  have h_alg : ((deriv (deriv g) y * (deriv f y)⁻¹) * deriv f y -
      deriv g y * (deriv (deriv f) y * (deriv f y)⁻¹)) / deriv f y ^ 2 =
      (deriv g y / deriv f y ^ 2) *
        (deriv (deriv g) y / deriv g y - deriv (deriv f) y / deriv f y) := by
    have hfy0 : deriv f y ≠ 0 := hf' y hy
    have hgy0 : deriv g y ≠ 0 := hg' y hy
    field_simp [hfy0, hgy0]
  exact h_alg ▸ h_div

private lemma taylor2_peano_bound_1d {h : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {u₀ : ℝ}
    (hu₀ : u₀ ∈ U) (hh1 : ∀ u ∈ U, DifferentiableAt ℝ h u)
    (hh2 : DifferentiableAt ℝ (deriv h) u₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, Metric.ball u₀ δ ⊆ U ∧ ∀ u : ℝ, |u - u₀| < δ →
      |h u - h u₀ - deriv h u₀ * (u - u₀) - (1 / 2) * deriv (deriv h) u₀ * (u - u₀) ^ 2| ≤
        ε * (u - u₀) ^ 2 := by
  have hslope : Tendsto (slope (deriv h) u₀) (𝓝[≠] u₀) (𝓝 (deriv (deriv h) u₀)) :=
    hasDerivAt_iff_tendsto_slope.mp hh2.hasDerivAt
  obtain ⟨δ₁, hδ₁, hslope_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope (2 * ε) (by positivity)
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hu₀)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂,
    (Metric.ball_subset_ball (min_le_right δ₁ δ₂)).trans hball, fun u hu_dist ↦ ?_⟩
  by_cases hu0 : u = u₀
  · subst hu0; simp
  · let R : ℝ → ℝ := fun w ↦
      h w - h u₀ - deriv h u₀ * (w - u₀) - (1 / 2) * deriv (deriv h) u₀ * (w - u₀) ^ 2
    let R' : ℝ → ℝ := fun w ↦ deriv h w - deriv h u₀ - deriv (deriv h) u₀ * (w - u₀)
    let Q : ℝ → ℝ := fun w ↦ (w - u₀) ^ 2
    let Q' : ℝ → ℝ := fun w ↦ 2 * (w - u₀)
    have hQ_deriv : ∀ w : ℝ, HasDerivAt Q (Q' w) w := fun w ↦ by
      convert ((hasDerivAt_id w).sub_const u₀).pow 2 using 1
      · funext x; simp [Q]
      · simp [Q']
    have hR_deriv : ∀ w ∈ U, HasDerivAt R (R' w) w := fun w hw ↦ by
      have hd1 : HasDerivAt (fun x ↦ h x - h u₀ - deriv h u₀ * (x - u₀))
          (deriv h w - deriv h u₀) w := by
        convert ((hh1 w hw).hasDerivAt.sub_const (h u₀)).sub
          (((hasDerivAt_id w).sub_const u₀).const_mul (deriv h u₀)) using 1
        · funext x; simp
        · simp
      have hd2 : HasDerivAt (fun x ↦ (1 / 2) * deriv (deriv h) u₀ * (x - u₀) ^ 2)
          (deriv (deriv h) u₀ * (w - u₀)) w := by
        convert (hQ_deriv w).const_mul ((1 / 2) * deriv (deriv h) u₀) using 1
        ring
      exact hd1.sub hd2
    let a : ℝ := min u u₀
    let b : ℝ := max u u₀
    have hab : a < b := min_lt_max.mpr hu0
    have hIcc : Set.Icc a b ⊆ U := fun w hw ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : u₀ - min δ₁ δ₂ < a :=
        lt_min (by linarith [(abs_lt.mp hu_dist).1]) (by linarith [lt_min hδ₁ hδ₂])
      have h2 : b < u₀ + min δ₁ δ₂ :=
        max_lt (by linarith [(abs_lt.mp hu_dist).2]) (by linarith [lt_min hδ₁ hδ₂])
      constructor <;> linarith [hw.1, hw.2, min_le_right δ₁ δ₂])
    obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope R R' hab
      (fun w hw ↦ (hR_deriv w (hIcc hw)).continuousAt.continuousWithinAt)
      (fun w hw ↦ hR_deriv w (hIcc (Set.Ioo_subset_Icc_self hw)))
      Q Q' (fun w _ ↦ (hQ_deriv w).continuousAt.continuousWithinAt) (fun w _ ↦ hQ_deriv w)
    dsimp only [a, b] at hc hratio
    have hcu_ne : c ≠ u₀ := by
      rcases lt_or_gt_of_ne hu0 with hlt | hgt
      · exact ((max_eq_right hlt.le) ▸ hc.2).ne
      · exact ((min_eq_right hgt.le) ▸ hc.1).ne'
    have hc_lt : |c - u₀| < |u - u₀| := by
      rcases lt_or_gt_of_ne hu0 with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hc
        rw [abs_of_neg (sub_neg.mpr hc.2), abs_of_neg (sub_neg.mpr hlt)]; linarith [hc.1]
      · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hc
        rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (sub_pos.mpr hgt)]; linarith [hc.2]
    have heq : R u * Q' c = Q u * R' c := by
      have hRu0 : R u₀ = 0 := by simp [R]
      have hQu0 : Q u₀ = 0 := by simp [Q]
      rcases lt_or_gt_of_ne hu0 with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le, hRu0, hQu0, zero_sub, zero_sub] at hratio
        linarith [hratio]
      · rw [min_eq_right hgt.le, max_eq_left hgt.le, hRu0, hQu0, sub_zero, sub_zero] at hratio
        exact hratio.symm
    have hsl := hslope_bound hcu_ne (by
      rw [Real.dist_eq]; exact hc_lt.trans (hu_dist.trans_le (min_le_left δ₁ δ₂)))
    rw [Real.dist_eq, slope_def_field] at hsl
    have hcu_sub : c - u₀ ≠ 0 := sub_ne_zero.mpr hcu_ne
    have hR_eq : R u =
        (1 / 2) * ((deriv h c - deriv h u₀) / (c - u₀) - deriv (deriv h) u₀) * (u - u₀) ^ 2 := by
      apply mul_right_cancel₀ (mul_ne_zero two_ne_zero hcu_sub)
      calc R u * (2 * (c - u₀))
          = (u - u₀) ^ 2 * (deriv h c - deriv h u₀ - deriv (deriv h) u₀ * (c - u₀)) := heq
        _ = ((1 / 2) * ((deriv h c - deriv h u₀) / (c - u₀) - deriv (deriv h) u₀) *
              (u - u₀) ^ 2) * (2 * (c - u₀)) := by field_simp [hcu_sub]
    change |R u| ≤ ε * (u - u₀) ^ 2
    rw [hR_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (sq_nonneg (u - u₀))]
    calc (1 / 2 : ℝ) * |(deriv h c - deriv h u₀) / (c - u₀) - deriv (deriv h) u₀| *
          (u - u₀) ^ 2
        ≤ (1 / 2 : ℝ) * (2 * ε) * (u - u₀) ^ 2 := by gcongr
      _ = ε * (u - u₀) ^ 2 := by ring

private lemma thm3_perturbation_bound {h : ℝ → ℝ} {u₀ D₂ dh₀ θ Δ ε : ℝ} (s : ℝ)
    (hθ_nn : 0 ≤ θ) (hθ_le1 : θ ≤ 1) (hε : 0 < ε)
    (hrem1 : |h (u₀ + θ * Δ) - h u₀ - dh₀ * (θ * Δ) - (1 / 2) * D₂ * (θ * Δ) ^ 2| ≤
      ε * (θ * Δ) ^ 2)
    (hrem2 : |h (u₀ + Δ) - h u₀ - dh₀ * Δ - (1 / 2) * D₂ * Δ ^ 2| ≤ ε * Δ ^ 2)
    (hconv_or_conc : (h (u₀ + θ * Δ) ≤ θ * h (u₀ + Δ) + (1 - θ) * h u₀ ∧ s = 1) ∨
      (θ * h (u₀ + Δ) + (1 - θ) * h u₀ ≤ h (u₀ + θ * Δ) ∧ s = -1)) :
    0 ≤ (1 / 2) * (s * D₂) * (θ * (1 - θ)) * Δ ^ 2 + 2 * ε * Δ ^ 2 := by
  have hΔ_sq : 0 ≤ Δ ^ 2 := sq_nonneg Δ
  have hθ_sq : (θ * Δ) ^ 2 ≤ Δ ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_left hΔ_sq (by nlinarith [hθ_nn, hθ_le1])
  have heps_sq : ε * (θ * Δ) ^ 2 ≤ ε * Δ ^ 2 := mul_le_mul_of_nonneg_left hθ_sq hε.le
  have heps_θ : ε * (θ * Δ ^ 2) ≤ ε * Δ ^ 2 :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hΔ_sq hθ_le1) hε.le
  rcases hconv_or_conc with ⟨hle_g, rfl⟩ | ⟨hge_g, rfl⟩
  · have h_lo_mid : h u₀ + dh₀ * (θ * Δ) + (1 / 2) * D₂ * (θ * Δ) ^ 2 - ε * Δ ^ 2 ≤
        h (u₀ + θ * Δ) := by linarith only [(abs_le.mp hrem1).1, heps_sq]
    have h_hi_end : h (u₀ + Δ) ≤ h u₀ + dh₀ * Δ + (1 / 2) * D₂ * Δ ^ 2 + ε * Δ ^ 2 := by
      linarith only [(abs_le.mp hrem2).2]
    have hmul_comb := add_le_add (mul_le_mul_of_nonneg_left h_hi_end hθ_nn)
      (le_refl ((1 - θ) * h u₀))
    have halg : θ * (h u₀ + dh₀ * Δ + (1 / 2) * D₂ * Δ ^ 2 + ε * Δ ^ 2) + (1 - θ) * h u₀ =
        (h u₀ + dh₀ * (θ * Δ) + (1 / 2) * D₂ * (θ * Δ) ^ 2 - ε * Δ ^ 2) +
          ((1 / 2) * (1 * D₂) * (θ * (1 - θ)) * Δ ^ 2 + ε * (θ * Δ ^ 2) + ε * Δ ^ 2) := by ring
    linarith only [h_lo_mid, hle_g, hmul_comb, halg, heps_θ]
  · have h_hi_mid : h (u₀ + θ * Δ) ≤
        h u₀ + dh₀ * (θ * Δ) + (1 / 2) * D₂ * (θ * Δ) ^ 2 + ε * Δ ^ 2 := by
      linarith only [(abs_le.mp hrem1).2, heps_sq]
    have h_lo_end : h u₀ + dh₀ * Δ + (1 / 2) * D₂ * Δ ^ 2 - ε * Δ ^ 2 ≤ h (u₀ + Δ) := by
      linarith only [(abs_le.mp hrem2).1]
    have hmul_comb := add_le_add (mul_le_mul_of_nonneg_left h_lo_end hθ_nn)
      (le_refl ((1 - θ) * h u₀))
    have halg : θ * (h u₀ + dh₀ * Δ + (1 / 2) * D₂ * Δ ^ 2 - ε * Δ ^ 2) + (1 - θ) * h u₀ =
        (h u₀ + dh₀ * (θ * Δ) + (1 / 2) * D₂ * (θ * Δ) ^ 2 + ε * Δ ^ 2) -
          ((1 / 2) * (-1 * D₂) * (θ * (1 - θ)) * Δ ^ 2 + ε * (θ * Δ ^ 2) + ε * Δ ^ 2) := by ring
    linarith only [h_hi_mid, hge_g, hmul_comb, halg, heps_θ]

private lemma thm3_eval_mean_ineq {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf_cont : ContinuousOn f I) (hg_diff : DifferentiableOn ℝ g I)
    (hg' : ∀ x ∈ I, deriv g x ≠ 0) (hf_inj : Set.InjOn f I)
    {n : ℕ} {p : Fin n → ℝ → ℝ} (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x)
    {y t S_other u₀ Δ : ℝ} (hy : y ∈ I) (hyt_mem : y + t ∈ I)
    (hu₀_eq : u₀ = f y) (hΔ_eq : Δ = f (y + t) - u₀)
    {i₀ : Fin n} (hS_eq : S_other = ∑ j ∈ Finset.univ.erase i₀, p j y)
    (hmean_le : genBajraktarevicMean I f p (Function.update (fun _ ↦ y) i₀ (y + t)) ≤
      genBajraktarevicMean I g p (Function.update (fun _ ↦ y) i₀ (y + t))) :
    ((g ∘ Real.intervalInv I f) (u₀ + (p i₀ (y + t) / (p i₀ (y + t) + S_other)) * Δ) ≤
        (p i₀ (y + t) / (p i₀ (y + t) + S_other)) * (g ∘ Real.intervalInv I f) (u₀ + Δ) +
          (1 - p i₀ (y + t) / (p i₀ (y + t) + S_other)) * (g ∘ Real.intervalInv I f) u₀ ∧
      (if 0 < deriv g y then (1 : ℝ) else -1) = 1) ∨
    ((p i₀ (y + t) / (p i₀ (y + t) + S_other)) * (g ∘ Real.intervalInv I f) (u₀ + Δ) +
          (1 - p i₀ (y + t) / (p i₀ (y + t) + S_other)) * (g ∘ Real.intervalInv I f) u₀ ≤
        (g ∘ Real.intervalInv I f) (u₀ + (p i₀ (y + t) / (p i₀ (y + t) + S_other)) * Δ) ∧
      (if 0 < deriv g y then (1 : ℝ) else -1) = -1) := by
  set w₀ : ℝ := p i₀ (y + t)
  set θ : ℝ := w₀ / (w₀ + S_other)
  set h : ℝ → ℝ := g ∘ Real.intervalInv I f
  set y_vec : Fin n → ℝ := fun _ ↦ y
  set xt : Fin n → ℝ := Function.update y_vec i₀ (y + t)
  have hx_mem : ∀ i, xt i ∈ I := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simpa [xt] using hyt_mem
    · simpa [xt, y_vec, hi] using hy
  have hp_nn_xt : ∀ i, 0 ≤ p i (xt i) := fun i ↦ (hp_pos i (xt i) (hx_mem i)).le
  have hp_sum_xt : 0 < ∑ i : Fin n, p i (xt i) :=
    Finset.sum_pos (fun i _ ↦ hp_pos i (xt i) (hx_mem i)) ⟨i₀, Finset.mem_univ _⟩
  have hm_f_mem : genBajraktarevicMean I f p xt ∈ I :=
    Real.bajraktarevicMean_mem hI hf_cont hx_mem hp_nn_xt hp_sum_xt
  have hm_g_mem : genBajraktarevicMean I g p xt ∈ I :=
    Real.bajraktarevicMean_mem hI hg_diff.continuousOn hx_mem hp_nn_xt hp_sum_xt
  have hsum_prod_split : ∀ (φ : ℝ → ℝ),
      (∑ i : Fin n, p i (xt i) * φ (xt i)) = w₀ * φ (y + t) + S_other * φ y := by
    intro φ
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ p i (xt i) * φ (xt i)) (Finset.mem_univ i₀)]
    simp only [xt, Function.update_self, w₀]
    congr 1; rw [hS_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hsum_split : (∑ i : Fin n, p i (xt i)) = w₀ + S_other := by
    simpa only [mul_one] using hsum_prod_split (fun _ ↦ 1)
  have hS_nn : 0 ≤ S_other := by
    rw [hS_eq]; exact Finset.sum_nonneg fun j _ ↦ (hp_pos j y hy).le
  have hW_pos : 0 < w₀ + S_other := add_pos_of_pos_of_nonneg (hp_pos i₀ (y + t) hyt_mem) hS_nn
  have hfm_eq : f (genBajraktarevicMean I f p xt) = u₀ + θ * Δ := by
    rw [genBajraktarevicMean_apply,
      Real.apply_bajraktarevicMean hI hf_cont hx_mem hp_nn_xt hp_sum_xt,
      hsum_prod_split f, hsum_split]
    have hfyt : f (y + t) = u₀ + Δ := by linarith
    rw [hfyt, ← hu₀_eq]
    have hWne : w₀ + S_other ≠ 0 := hW_pos.ne'
    dsimp only [θ]; field_simp [hWne]; ring
  have hgm_eq : g (genBajraktarevicMean I g p xt) = θ * h (u₀ + Δ) + (1 - θ) * h u₀ := by
    rw [genBajraktarevicMean_apply,
      Real.apply_bajraktarevicMean hI hg_diff.continuousOn hx_mem hp_nn_xt hp_sum_xt,
      hsum_prod_split g, hsum_split]
    have hgu : h (u₀ + Δ) = g (y + t) := by
      have hu_eq : u₀ + Δ = f (y + t) := by linarith
      simp only [h, Function.comp_def, hu_eq]
      exact congrArg g (Real.intervalInv_apply_eq hf_inj hyt_mem)
    have hgu0 : h u₀ = g y := by
      simp only [h, Function.comp_def, hu₀_eq]
      exact congrArg g (Real.intervalInv_apply_eq hf_inj hy)
    have h1subθ : 1 - θ = S_other / (w₀ + S_other) := by
      dsimp only [θ]; rw [one_sub_div hW_pos.ne']; ring
    rw [hgu, hgu0, h1subθ]; dsimp only [θ]; ring
  have hgmf_eq : g (genBajraktarevicMean I f p xt) = h (u₀ + θ * Δ) := by
    simp only [h, Function.comp_def, ← hfm_eq]
    exact congrArg g (Real.intervalInv_apply_eq hf_inj hm_f_mem).symm
  rcases hI.deriv_pos_or_neg hg_diff hg' with hg_pos | hg_neg
  · refine Or.inl ⟨?_, ite_eq_left_iff.mpr fun hnot ↦ absurd (hg_pos y hy) hnot⟩
    rw [← hgmf_eq, ← hgm_eq]
    exact (hI.strictMonoOn_of_deriv_pos hg_diff hg_pos).le_iff_le hm_f_mem hm_g_mem |>.mpr hmean_le
  · refine Or.inr ⟨?_, ite_eq_right_iff.mpr fun hpos ↦ absurd hpos (not_lt.mpr (hg_neg y hy).le)⟩
    rw [← hgmf_eq, ← hgm_eq]
    exact (hI.strictAntiOn_of_deriv_neg hg_diff hg_neg).le_iff_ge hm_g_mem hm_f_mem |>.mpr hmean_le

private lemma thm3_two_imp_four {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hg : ContDiffOn ℝ 2 g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℝ → ℝ}
    (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x) (hp_cont : ∀ i, ContinuousOn (p i) I)
    (hloc : IsLocallySmaller I f p g p) :
    ∀ y ∈ I, deriv (deriv f) y / deriv f y ≤ deriv (deriv g) y / deriv g y := by
  intro y hy
  have hf_diff : DifferentiableOn ℝ f I := hf.differentiableOn (by norm_num)
  have hg_diff : DifferentiableOn ℝ g I := hg.differentiableOn (by norm_num)
  have hf_mono := hI.strictMonoOn_or_strictAntiOn hf_diff hf'
  have hf_inj := Real.injOn_of_strictMono_or_strictAnti hf_mono
  have hJ_open : IsOpen (f '' I) := hI.isOpen_image hf.continuousOn hf_mono
  set h : ℝ → ℝ := g ∘ Real.intervalInv I f
  obtain ⟨hh1, hh2⟩ := comp_intervalInv_deriv_formulas hI hf hf' hg hg'
  obtain ⟨u₀, hu₀_eq⟩ : ∃ u₀, u₀ = f y := ⟨f y, rfl⟩
  have hu₀ : u₀ ∈ f '' I := hu₀_eq ▸ Set.mem_image_of_mem f hy
  have hh_diff_on : ∀ u ∈ f '' I, DifferentiableAt ℝ h u := fun u hu ↦ (hh1 u hu).differentiableAt
  have hh2_at : DifferentiableAt ℝ (deriv h) u₀ := hu₀_eq ▸ (hh2 y hy).differentiableAt
  obtain ⟨D₂, hD₂_def⟩ : ∃ D₂, D₂ = deriv (deriv h) u₀ := ⟨_, rfl⟩
  have hD₂_eq : D₂ = (deriv g y / deriv f y ^ 2) *
      (deriv (deriv g) y / deriv g y - deriv (deriv f) y / deriv f y) := by
    rw [hD₂_def, hu₀_eq, (hh2 y hy).deriv]
  let sg : ℝ := if 0 < deriv g y then 1 else -1
  have hsg_D₂_nn : 0 ≤ sg * D₂ := by
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by simp [Fin.ext_iff, i₀, i₁]
    let y_vec : Fin n → ℝ := fun _ ↦ y
    let S_other : ℝ := ∑ j ∈ Finset.univ.erase i₀, p j y
    have hS_pos : 0 < S_other := lt_of_lt_of_le (hp_pos i₁ y hy)
      (Finset.single_le_sum (fun j _ ↦ (hp_pos j y hy).le)
        (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ _⟩))
    have hp0_pos : 0 < p i₀ y := hp_pos i₀ y hy
    let θ₀ : ℝ := p i₀ y / (p i₀ y + S_other)
    have hθ₀_pos : 0 < θ₀ := div_pos hp0_pos (add_pos hp0_pos hS_pos)
    have hθ₀_lt : θ₀ < 1 := (div_lt_one (add_pos hp0_pos hS_pos)).mpr (lt_add_of_pos_right _ hS_pos)
    let c₀ : ℝ := (1 / 4) * θ₀ * (1 - θ₀)
    have hc₀_pos : 0 < c₀ := by positivity
    rw [isLocallySmaller_iff, Real.locallySmallerOn_iff] at hloc
    obtain ⟨U, hU_open, hU_mem, hU_diag, hU_le⟩ := hloc
    have hcont_upd : Continuous (fun t : ℝ ↦ Function.update y_vec i₀ (y + t)) :=
      continuous_pi fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; simp only [Function.update_self]; exact continuous_const.add continuous_id
        · simp only [Function.update_of_ne hi]; exact continuous_const
    obtain ⟨δ₃, hδ₃, hball_U⟩ := Metric.mem_nhds_iff.mp
      ((hcont_upd.continuousAt (x := 0)).eventually
        (hU_open.mem_nhds (by simpa [y_vec] using hU_diag y hy)))
    have hp0_cont : ContinuousAt (p i₀) y := (hp_cont i₀).continuousAt (hI.isOpen.mem_nhds hy)
    have hθ_cont : ContinuousAt
        (fun t : ℝ ↦ (p i₀ (y + t) / (p i₀ (y + t) + S_other)) *
          (1 - p i₀ (y + t) / (p i₀ (y + t) + S_other))) 0 := by
      have hadd : ContinuousAt (fun t : ℝ ↦ p i₀ (y + t)) 0 :=
        hp0_cont.comp_of_eq (continuousAt_const.add continuousAt_id) (add_zero y)
      have hq_cont := hadd.div (hadd.add continuousAt_const)
        (by simpa using (add_pos hp0_pos hS_pos).ne')
      exact hq_cont.mul (continuousAt_const.sub hq_cont)
    have hθ_at0 : (p i₀ (y + 0) / (p i₀ (y + 0) + S_other)) *
        (1 - p i₀ (y + 0) / (p i₀ (y + 0) + S_other)) = 4 * c₀ := by
      simp only [add_zero, θ₀, c₀]; ring
    have hlt_c₀ : 2 * c₀ < (p i₀ (y + 0) / (p i₀ (y + 0) + S_other)) *
        (1 - p i₀ (y + 0) / (p i₀ (y + 0) + S_other)) := by rw [hθ_at0]; linarith
    obtain ⟨δ₄, hδ₄, hball_θ⟩ := Metric.mem_nhds_iff.mp
      ((hθ_cont.eventually (Ioi_mem_nhds hlt_c₀)).mono fun _ ht ↦ ht.le)
    have hf_cont_y : ContinuousAt f y :=
      (hf_diff.differentiableAt (hI.isOpen.mem_nhds hy)).continuousAt
    by_contra! hsD₂_neg
    set ε : ℝ := -(sg * D₂) * c₀ / 4
    have hε_pos : 0 < ε := div_pos (mul_pos (neg_pos.mpr hsD₂_neg) hc₀_pos) (by norm_num)
    obtain ⟨δ₁, hδ₁, _, hpeano⟩ := taylor2_peano_bound_1d hJ_open hu₀ hh_diff_on hh2_at hε_pos
    obtain ⟨δ₂, hδ₂, hball_f⟩ := Metric.tendsto_nhds_nhds.mp hf_cont_y δ₁ hδ₁
    let m : ℝ := min δ₂ (min δ₃ δ₄)
    have hm_pos : 0 < m := lt_min hδ₂ (lt_min hδ₃ hδ₄)
    let t : ℝ := min δ₂ (min δ₃ δ₄) / 2
    have ht_pos : 0 < t := half_pos (lt_min hδ₂ (lt_min hδ₃ hδ₄))
    have ht_abs : |t| < min δ₂ (min δ₃ δ₄) := by
      rw [abs_of_pos ht_pos]; exact half_lt_self (lt_min hδ₂ (lt_min hδ₃ hδ₄))
    have ht2 : dist (y + t) y < δ₂ := by
      rw [Real.dist_eq, add_sub_cancel_left]; exact ht_abs.trans_le (min_le_left _ _)
    have ht3 : dist t 0 < δ₃ := by
      rw [Real.dist_eq, sub_zero]
      exact ht_abs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have ht4 : dist t 0 < δ₄ := by
      rw [Real.dist_eq, sub_zero]
      exact ht_abs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hxU : Function.update y_vec i₀ (y + t) ∈ U := hball_U ht3
    have hyt_mem : y + t ∈ I := by simpa using hU_mem _ hxU i₀
    have hp0_t : 0 < p i₀ (y + t) := hp_pos i₀ (y + t) hyt_mem
    let w₀ : ℝ := p i₀ (y + t)
    have hW_pos : 0 < w₀ + S_other := add_pos hp0_t hS_pos
    let θ : ℝ := w₀ / (w₀ + S_other)
    have hθ_nn : 0 ≤ θ := div_nonneg hp0_t.le hW_pos.le
    have hθ_le1 : θ ≤ 1 := (div_le_one hW_pos).mpr (le_add_of_nonneg_right hS_pos.le)
    have hθ_prod_ge : 2 * c₀ ≤ θ * (1 - θ) := by simpa [θ, w₀] using hball_θ ht4
    obtain ⟨Δ, hΔ_eq⟩ : ∃ Δ, Δ = f (y + t) - u₀ := ⟨_, rfl⟩
    have hu_dist : |u₀ + Δ - u₀| < δ₁ := by
      have h1 := hball_f ht2; rw [Real.dist_eq, ← hu₀_eq] at h1; simpa [hΔ_eq] using h1
    have hum_dist : |u₀ + θ * Δ - u₀| < δ₁ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hθ_nn]
      calc θ * |Δ| ≤ 1 * |Δ| := mul_le_mul_of_nonneg_right hθ_le1 (abs_nonneg Δ)
        _ < δ₁ := by simpa using hu_dist
    have hrem1 := hpeano (u₀ + θ * Δ) hum_dist
    have hrem2 := hpeano (u₀ + Δ) hu_dist
    rw [add_sub_cancel_left, ← hD₂_def] at hrem1 hrem2
    have hineq_θ := thm3_perturbation_bound sg hθ_nn hθ_le1 hε_pos hrem1 hrem2
      (thm3_eval_mean_ineq hI hf.continuousOn hg_diff hg' hf_inj hp_pos
        hy hyt_mem hu₀_eq hΔ_eq rfl (hU_le _ hxU))
    have hsgD₂_neg_mul : (1 / 2) * (sg * D₂) * Δ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hsD₂_neg.le) (sq_nonneg Δ)
    have hineq_c : 0 ≤ (sg * D₂ * c₀ / 2) * Δ ^ 2 := by
      have h1 : 0 ≤ (sg * D₂ * c₀ + 2 * ε) * Δ ^ 2 := by
        linarith only [hineq_θ, mul_le_mul_of_nonpos_left hθ_prod_ge hsgD₂_neg_mul]
      rwa [show sg * D₂ * c₀ + 2 * ε = sg * D₂ * c₀ / 2 by dsimp [ε]; ring] at h1
    have hΔ_ne : Δ ≠ 0 := by
      rw [hΔ_eq, hu₀_eq]; exact sub_ne_zero.mpr (hf_inj.ne hyt_mem hy (by linarith))
    have hprod_neg : (sg * D₂ * c₀ / 2) * Δ ^ 2 < 0 :=
      mul_neg_of_neg_of_pos
        (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hsD₂_neg hc₀_pos) two_pos)
        (sq_pos_of_ne_zero hΔ_ne)
    linarith only [hineq_c, hprod_neg]
  have hfy_sq : 0 < deriv f y ^ 2 := sq_pos_of_ne_zero (hf' y hy)
  have hsg_gy : 0 < sg * deriv g y := by
    dsimp only [sg]
    split_ifs with h
    · simpa using h
    · exact mul_pos_of_neg_of_neg (by norm_num) ((lt_or_gt_of_ne (hg' y hy)).resolve_right h)
  have hprod_eq : sg * D₂ = (sg * deriv g y / deriv f y ^ 2) *
      (deriv (deriv g) y / deriv g y - deriv (deriv f) y / deriv f y) := by rw [hD₂_eq]; ring
  rw [hprod_eq] at hsg_D₂_nn
  have hdiff_nn := nonneg_of_mul_nonneg_right hsg_D₂_nn (div_pos hsg_gy hfy_sq)
  linarith

private lemma thm3_four_iff_three {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hg : ContDiffOn ℝ 2 g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0) :
    (∀ y ∈ I, deriv (deriv f) y / deriv f y ≤ deriv (deriv g) y / deriv g y) ↔
      MonotoneOn (fun x ↦ |deriv g x| / |deriv f x|) I := by
  have hf_diff : DifferentiableOn ℝ f I := hf.differentiableOn (by norm_num)
  have hg_diff : DifferentiableOn ℝ g I := hg.differentiableOn (by norm_num)
  have hs_exists : ∃ s : ℝ, s ≠ 0 ∧ ∀ x ∈ I,
      |deriv g x| / |deriv f x| = s * (deriv g x / deriv f x) := by
    rcases hI.deriv_pos_or_neg hf_diff hf' with hp | hn <;>
      rcases hI.deriv_pos_or_neg hg_diff hg' with gp | gn
    · exact ⟨1, one_ne_zero, fun x hx ↦ by
        rw [abs_of_pos (gp x hx), abs_of_pos (hp x hx), one_mul]⟩
    · exact ⟨-1, by norm_num, fun x hx ↦ by
        rw [abs_of_neg (gn x hx), abs_of_pos (hp x hx)]; ring⟩
    · exact ⟨-1, by norm_num, fun x hx ↦ by
        rw [abs_of_pos (gp x hx), abs_of_neg (hn x hx)]; ring⟩
    · exact ⟨1, one_ne_zero, fun x hx ↦ by
        rw [abs_of_neg (gn x hx), abs_of_neg (hn x hx), neg_div_neg_eq, one_mul]⟩
  obtain ⟨s, _, hs_eq⟩ := hs_exists
  let ψ : ℝ → ℝ := fun x ↦ s * (deriv g x / deriv f x)
  have hψ_deriv : ∀ y ∈ I, HasDerivAt ψ
      ((|deriv g y| / |deriv f y|) *
        (deriv (deriv g) y / deriv g y - deriv (deriv f) y / deriv f y)) y := fun y hy ↦ by
    have hd := ((differentiableAt_deriv_of_contDiffOn hI.isOpen hg hy).hasDerivAt.div
      (differentiableAt_deriv_of_contDiffOn hI.isOpen hf hy).hasDerivAt (hf' y hy)).const_mul s
    have hfy0 : deriv f y ≠ 0 := hf' y hy
    have hgy0 : deriv g y ≠ 0 := hg' y hy
    have halg : s * ((deriv (deriv g) y * deriv f y - deriv g y * deriv (deriv f) y) /
        deriv f y ^ 2) = (|deriv g y| / |deriv f y|) *
          (deriv (deriv g) y / deriv g y - deriv (deriv f) y / deriv f y) := by
      rw [hs_eq y hy]; field_simp [hfy0, hgy0]
    exact halg ▸ hd
  constructor
  · intro hiv
    have hψ_diff : DifferentiableOn ℝ ψ I :=
      fun y hy ↦ (hψ_deriv y hy).differentiableAt.differentiableWithinAt
    refine (monotoneOn_of_deriv_nonneg hI.convex hψ_diff.continuousOn
      (hψ_diff.mono interior_subset) fun y hy ↦ ?_).congr fun x hx ↦ (hs_eq x hx).symm
    have hyI : y ∈ I := interior_subset hy
    rw [(hψ_deriv y hyI).deriv]
    exact mul_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _)) (sub_nonneg.mpr (hiv y hyI))
  · intro hφ_mono y hy
    have hnn := deriv_nonneg_of_monotoneOn hI.isOpen (hφ_mono.congr hs_eq) hy (hψ_deriv y hy)
    have hdiff_nn := nonneg_of_mul_nonneg_right hnn
      (div_pos (abs_pos.mpr (hg' y hy)) (abs_pos.mpr (hf' y hy)))
    linarith

private lemma convexOn_deriv_mul_sub_le {J : Set ℝ} {h : ℝ → ℝ}
    (hconv : ConvexOn ℝ J h) {v u : ℝ} (hv : v ∈ J) (hu : u ∈ J)
    (hhv : HasDerivAt h (deriv h v) v) :
    deriv h v * (u - v) ≤ h u - h v := by
  let φ : ℝ → ℝ := fun t ↦ h (v + t * (u - v))
  have hline : HasDerivAt (fun t : ℝ ↦ v + t * (u - v)) (u - v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u - v)).const_add v
  have hφ : HasDerivAt φ (deriv h v * (u - v)) 0 := hhv.comp_of_eq 0 hline (by simp)
  have htend : Tendsto (slope φ 0) (𝓝[>] (0 : ℝ)) (𝓝 (deriv h v * (u - v))) :=
    (hasDerivAt_iff_tendsto_slope.mp hφ).mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope φ 0 t ≤ h u - h v := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hsec := hconv.2 hv hu (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hsec
    have hcomb : (1 - t) * v + t * u = v + t * (u - v) := by ring
    have hcomb_val : (1 - t) * h v + t * h u = h v + t * (h u - h v) := by ring
    rw [hcomb, hcomb_val] at hsec
    have hφ0 : φ 0 = h v := by simp [φ]
    rw [slope_def_field, sub_zero, hφ0]
    exact (div_le_iff₀ ht.1).mpr (by linarith)
  exact le_of_tendsto htend hev

private lemma concaveOn_deriv_mul_sub_le {J : Set ℝ} {h : ℝ → ℝ}
    (hconc : ConcaveOn ℝ J h) {v u : ℝ} (hv : v ∈ J) (hu : u ∈ J)
    (hhv : HasDerivAt h (deriv h v) v) :
    h u - h v ≤ deriv h v * (u - v) := by
  have hneg : deriv (-h) v = -deriv h v := deriv.neg
  have h1 := convexOn_deriv_mul_sub_le hconc.neg hv hu (by simpa [hneg] using hhv.neg)
  rw [hneg] at h1; simp only [Pi.neg_apply] at h1; linarith

private lemma monotoneOn_deriv_of_convexOn {J : Set ℝ} {h : ℝ → ℝ}
    (hconv : ConvexOn ℝ J h) (hh : ∀ u ∈ J, HasDerivAt h (deriv h u) u) :
    MonotoneOn (deriv h) J := by
  intro w₁ hw₁ w₂ hw₂ hw
  rcases hw.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have h1 := convexOn_deriv_mul_sub_le hconv hw₁ hw₂ (hh w₁ hw₁)
    have h2 := convexOn_deriv_mul_sub_le hconv hw₂ hw₁ (hh w₂ hw₂)
    exact le_of_mul_le_mul_right (by linarith : deriv h w₁ * (w₂ - w₁) ≤ deriv h w₂ * (w₂ - w₁))
      (sub_pos.mpr hlt)

private lemma thm3_four_iff_five {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hg : ContDiffOn ℝ 2 g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0) :
    (∀ y ∈ I, deriv (deriv f) y / deriv f y ≤ deriv (deriv g) y / deriv g y) ↔
      (StrictMonoOn g I → ConvexOn ℝ (f '' I) (g ∘ Real.intervalInv I f)) ∧
        (StrictAntiOn g I → ConcaveOn ℝ (f '' I) (g ∘ Real.intervalInv I f)) := by
  have hf_diff : DifferentiableOn ℝ f I := hf.differentiableOn (by norm_num)
  have hg_diff : DifferentiableOn ℝ g I := hg.differentiableOn (by norm_num)
  have hf_mono := hI.strictMonoOn_or_strictAntiOn hf_diff hf'
  have hJ : Real.IsOpenInterval (f '' I) := hI.image hf.continuousOn hf_mono
  set h : ℝ → ℝ := g ∘ Real.intervalInv I f
  obtain ⟨hh1, hh2⟩ := comp_intervalInv_deriv_formulas hI hf hf' hg hg'
  have hh_diff : DifferentiableOn ℝ h (f '' I) :=
    fun u hu ↦ (hh1 u hu).differentiableAt.differentiableWithinAt
  have hh'_diff : DifferentiableOn ℝ (deriv h) (f '' I) := fun u hu ↦
    ((Real.apply_intervalInv_eq hu) ▸
      (hh2 _ (Real.intervalInv_mem hu)).differentiableAt).differentiableWithinAt
  constructor
  · intro hiv
    refine ⟨fun hg_mono ↦ ?_, fun hg_anti ↦ ?_⟩
    · refine convexOn_of_deriv2_nonneg hJ.convex hh_diff.continuousOn
        (hh_diff.mono interior_subset) (hh'_diff.mono interior_subset) fun u hu ↦ ?_
      have hy : Real.intervalInv I f u ∈ I := Real.intervalInv_mem (interior_subset hu)
      have hgy_nn : 0 ≤ deriv g (Real.intervalInv I f u) :=
        deriv_nonneg_of_monotoneOn hI.isOpen hg_mono.monotoneOn hy
          (hg_diff.differentiableAt (hI.isOpen.mem_nhds hy)).hasDerivAt
      change 0 ≤ deriv (deriv h) u
      rw [← Real.apply_intervalInv_eq (interior_subset hu), (hh2 _ hy).deriv]
      exact mul_nonneg (div_nonneg hgy_nn (sq_nonneg _)) (sub_nonneg.mpr (hiv _ hy))
    · refine concaveOn_of_deriv2_nonpos hJ.convex hh_diff.continuousOn
        (hh_diff.mono interior_subset) (hh'_diff.mono interior_subset) fun u hu ↦ ?_
      have hy : Real.intervalInv I f u ∈ I := Real.intervalInv_mem (interior_subset hu)
      have hneg_g_nn : 0 ≤ -deriv g (Real.intervalInv I f u) :=
        deriv_nonneg_of_monotoneOn hI.isOpen hg_anti.neg.monotoneOn hy
          (hg_diff.differentiableAt (hI.isOpen.mem_nhds hy)).hasDerivAt.neg
      change deriv (deriv h) u ≤ 0
      rw [← Real.apply_intervalInv_eq (interior_subset hu), (hh2 _ hy).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (sub_nonneg.mpr (hiv _ hy))
  · intro hv y hy
    have huJ : f y ∈ f '' I := Set.mem_image_of_mem f hy
    have hh_has : ∀ u ∈ f '' I, HasDerivAt h (deriv h u) u := fun u hu ↦
      (hh1 u hu).differentiableAt.hasDerivAt
    have hfy_sq : 0 < deriv f y ^ 2 := sq_pos_of_ne_zero (hf' y hy)
    rcases hI.deriv_pos_or_neg hg_diff hg' with hg_pos | hg_neg
    · have hmono_dh := monotoneOn_deriv_of_convexOn
        (hv.1 (hI.strictMonoOn_of_deriv_pos hg_diff hg_pos)) hh_has
      have hdiff_nn := nonneg_of_mul_nonneg_right
        (deriv_nonneg_of_monotoneOn hJ.isOpen hmono_dh huJ (hh2 y hy))
        (div_pos (hg_pos y hy) hfy_sq)
      linarith
    · have hconc : ConcaveOn ℝ (f '' I) h := hv.2 (hI.strictAntiOn_of_deriv_neg hg_diff hg_neg)
      have hmono_neg_dh := monotoneOn_deriv_of_convexOn hconc.neg fun u hu ↦ by
        rw [show deriv (-h) u = -deriv h u from deriv.neg]; exact (hh_has u hu).neg
      have hmono_neg_dh' : MonotoneOn (-deriv h) (f '' I) := fun w₁ hw₁ w₂ hw₂ hw ↦ by
        simpa only [Pi.neg_apply, show deriv (-h) w₁ = -deriv h w₁ from deriv.neg,
          show deriv (-h) w₂ = -deriv h w₂ from deriv.neg] using hmono_neg_dh hw₁ hw₂ hw
      have h2nn := deriv_nonneg_of_monotoneOn hJ.isOpen hmono_neg_dh' huJ (hh2 y hy).neg
      have hcoeff_neg : deriv g y / deriv f y ^ 2 < 0 := div_neg_of_neg_of_pos (hg_neg y hy) hfy_sq
      have hdiff_nn : 0 ≤ deriv (deriv g) y / deriv g y - deriv (deriv f) y / deriv f y := by
        nlinarith
      linarith

private lemma thm3_five_imp_six {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hg : ContDiffOn ℝ 2 g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    (hv : (StrictMonoOn g I → ConvexOn ℝ (f '' I) (g ∘ Real.intervalInv I f)) ∧
      (StrictAntiOn g I → ConcaveOn ℝ (f '' I) (g ∘ Real.intervalInv I f))) :
    ∀ x ∈ I, ∀ y ∈ I, (f x - f y) / deriv f y ≤ (g x - g y) / deriv g y := by
  have hf_diff : DifferentiableOn ℝ f I := hf.differentiableOn (by norm_num)
  have hg_diff : DifferentiableOn ℝ g I := hg.differentiableOn (by norm_num)
  have hf_inj := Real.injOn_of_strictMono_or_strictAnti
    (hI.strictMonoOn_or_strictAntiOn hf_diff hf')
  set h : ℝ → ℝ := g ∘ Real.intervalInv I f
  obtain ⟨hh1, _⟩ := comp_intervalInv_deriv_formulas hI hf hf' hg hg'
  intro x hx y hy
  have hu : f x ∈ f '' I := Set.mem_image_of_mem f hx
  have hv_mem : f y ∈ f '' I := Set.mem_image_of_mem f hy
  have hhu : h (f x) = g x := congrArg g (Real.intervalInv_apply_eq hf_inj hx)
  have hhv : h (f y) = g y := congrArg g (Real.intervalInv_apply_eq hf_inj hy)
  have hderiv_v : HasDerivAt h (deriv g y / deriv f y) (f y) := by
    have h1 := hh1 (f y) hv_mem; rwa [Real.intervalInv_apply_eq hf_inj hy] at h1
  have hderiv_v' : HasDerivAt h (deriv h (f y)) (f y) := hderiv_v.deriv ▸ hderiv_v
  rcases hI.deriv_pos_or_neg hg_diff hg' with hg_pos | hg_neg
  · have hineq := convexOn_deriv_mul_sub_le
      (hv.1 (hI.strictMonoOn_of_deriv_pos hg_diff hg_pos)) hv_mem hu hderiv_v'
    rw [hhu, hhv, hderiv_v.deriv] at hineq
    have hgy_pos : 0 < deriv g y := hg_pos y hy
    have hmul := mul_le_mul_of_nonneg_right hineq (inv_nonneg.mpr hgy_pos.le)
    rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hmul
    rwa [show (deriv g y / deriv f y * (f x - f y)) / deriv g y =
      (f x - f y) / deriv f y by field_simp [hf' y hy, hgy_pos.ne']] at hmul
  · have hineq := concaveOn_deriv_mul_sub_le
      (hv.2 (hI.strictAntiOn_of_deriv_neg hg_diff hg_neg)) hv_mem hu hderiv_v'
    rw [hhu, hhv, hderiv_v.deriv] at hineq
    have hgy_neg : deriv g y < 0 := hg_neg y hy
    have hmul := mul_le_mul_of_nonpos_right hineq (inv_nonpos.mpr hgy_neg.le)
    rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hmul
    rwa [show (deriv g y / deriv f y * (f x - f y)) / deriv g y =
      (f x - f y) / deriv f y by field_simp [hf' y hy, hgy_neg.ne]] at hmul

private lemma thm3_six_imp_one {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hg : DifferentiableOn ℝ g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ} (hp : ∀ i, ∀ x ∈ I, 0 < p i x)
    (hvi : ∀ x ∈ I, ∀ y ∈ I, (f x - f y) / deriv f y ≤ (g x - g y) / deriv g y) :
    IsGloballySmaller I f p g p := by
  refine thm2 hI hf hf' hg hg' hn hp hp (fun _ _ _ ↦ rfl) fun x hx y hy ↦ ?_
  have hPx : 0 < weightSum p x := weightSum_pos hn fun i ↦ hp i x hx
  have hPy : 0 < weightSum p y := weightSum_pos hn fun i ↦ hp i y hy
  have hmul := mul_le_mul_of_nonneg_left (hvi x hx y hy) (div_nonneg hPx.le hPy.le)
  rwa [← div_mul_div_comm, ← div_mul_div_comm]

/-- Equivalence (`List.TFAE`) of the six same-weight comparison conditions for `n`-variable
generalized Bajraktarević means (`2 ≤ n`) with `C²` generators `f, g` having nonvanishing first
derivatives and positive continuous weights `p` on a nonempty open interval `I`. -/
theorem thm3_tfae {I : Set ℝ} (hI : Real.IsOpenInterval I) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hg : ContDiffOn ℝ 2 g I)
    (hg' : ∀ x ∈ I, deriv g x ≠ 0) {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℝ → ℝ}
    (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x) (hp_cont : ∀ i, ContinuousOn (p i) I) :
    List.TFAE
      [IsGloballySmaller I f p g p,
       IsLocallySmaller I f p g p,
       MonotoneOn (fun x ↦ |deriv g x| / |deriv f x|) I,
       ∀ y ∈ I, deriv (deriv f) y / deriv f y ≤ deriv (deriv g) y / deriv g y,
       (StrictMonoOn g I → ConvexOn ℝ (f '' I) (g ∘ Real.intervalInv I f)) ∧
         (StrictAntiOn g I → ConcaveOn ℝ (f '' I) (g ∘ Real.intervalInv I f)),
       ∀ x ∈ I, ∀ y ∈ I, (f x - f y) / deriv f y ≤ (g x - g y) / deriv g y] := by
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  tfae_have 1 → 2 := isLocallySmaller_of_isGloballySmaller hI
  tfae_have 2 → 4 := thm3_two_imp_four hI hf hf' hg hg' hn hp_pos hp_cont
  tfae_have 4 ↔ 3 := thm3_four_iff_three hI hf hf' hg hg'
  tfae_have 4 ↔ 5 := thm3_four_iff_five hI hf hf' hg hg'
  tfae_have 5 → 6 := thm3_five_imp_six hI hf hf' hg hg'
  tfae_have 6 → 1 := thm3_six_imp_one hI (hf.differentiableOn (by norm_num)) hf'
    (hg.differentiableOn (by norm_num)) hg' hn_pos hp_pos
  tfae_finish

/-- Conjunction of pairwise equivalences for same-weight means (`2 ≤ n`). -/
theorem thm3_unconditional {I : Set ℝ} (hI : Real.IsOpenInterval I) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hg : ContDiffOn ℝ 2 g I)
    (hg' : ∀ x ∈ I, deriv g x ≠ 0) {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℝ → ℝ}
    (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x) (hp_cont : ∀ i, ContinuousOn (p i) I) :
    (IsGloballySmaller I f p g p ↔ IsLocallySmaller I f p g p) ∧
      (IsLocallySmaller I f p g p ↔ MonotoneOn (fun x ↦ |deriv g x| / |deriv f x|) I) ∧
      (MonotoneOn (fun x ↦ |deriv g x| / |deriv f x|) I ↔
        ∀ y ∈ I, deriv (deriv f) y / deriv f y ≤ deriv (deriv g) y / deriv g y) ∧
      ((∀ y ∈ I, deriv (deriv f) y / deriv f y ≤ deriv (deriv g) y / deriv g y) ↔
        (StrictMonoOn g I → ConvexOn ℝ (f '' I) (g ∘ Real.intervalInv I f)) ∧
        (StrictAntiOn g I → ConcaveOn ℝ (f '' I) (g ∘ Real.intervalInv I f))) ∧
      (((StrictMonoOn g I → ConvexOn ℝ (f '' I) (g ∘ Real.intervalInv I f)) ∧
        (StrictAntiOn g I → ConcaveOn ℝ (f '' I) (g ∘ Real.intervalInv I f))) ↔
        ∀ x ∈ I, ∀ y ∈ I, (f x - f y) / deriv f y ≤ (g x - g y) / deriv g y) := by
  have ht := thm3_tfae hI hf hf' hg hg' hn hp_pos hp_cont
  exact ⟨ht.out 1 2, ht.out 2 3, ht.out 3 4, ht.out 4 5, ht.out 5 6⟩

/-- Equivalence of global and local comparison for same-weight means (`2 ≤ n`). -/
theorem thm3_globally_iff_locally {I : Set ℝ} (hI : Real.IsOpenInterval I) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hg : ContDiffOn ℝ 2 g I)
    (hg' : ∀ x ∈ I, deriv g x ≠ 0) {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℝ → ℝ}
    (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x) (hp_cont : ∀ i, ContinuousOn (p i) I) :
    IsGloballySmaller I f p g p ↔ IsLocallySmaller I f p g p :=
  (thm3_tfae hI hf hf' hg hg' hn hp_pos hp_cont).out 1 2

/-- Equivalence of local comparison and monotonicity of `|deriv g| / |deriv f|` (`2 ≤ n`). -/
theorem thm3_locally_iff_monotone {I : Set ℝ} (hI : Real.IsOpenInterval I) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hg : ContDiffOn ℝ 2 g I)
    (hg' : ∀ x ∈ I, deriv g x ≠ 0) {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℝ → ℝ}
    (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x) (hp_cont : ∀ i, ContinuousOn (p i) I) :
    IsLocallySmaller I f p g p ↔ MonotoneOn (fun x ↦ |deriv g x| / |deriv f x|) I :=
  (thm3_tfae hI hf hf' hg hg' hn hp_pos hp_cont).out 2 3

/-- Equivalence of global comparison and monotonicity of `|deriv g| / |deriv f|` (`2 ≤ n`). -/
theorem thm3_globally_iff_monotone {I : Set ℝ} (hI : Real.IsOpenInterval I) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hg : ContDiffOn ℝ 2 g I)
    (hg' : ∀ x ∈ I, deriv g x ≠ 0) {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℝ → ℝ}
    (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x) (hp_cont : ∀ i, ContinuousOn (p i) I) :
    IsGloballySmaller I f p g p ↔ MonotoneOn (fun x ↦ |deriv g x| / |deriv f x|) I :=
  (thm3_tfae hI hf hf' hg hg' hn hp_pos hp_cont).out 1 3

/-- Equivalence of monotonicity of `|deriv g| / |deriv f|` and log-derivative comparison. -/
theorem thm3_monotone_iff_logDeriv_le {I : Set ℝ} (hI : Real.IsOpenInterval I) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hg : ContDiffOn ℝ 2 g I)
    (hg' : ∀ x ∈ I, deriv g x ≠ 0) :
    MonotoneOn (fun x ↦ |deriv g x| / |deriv f x|) I ↔
      ∀ y ∈ I, deriv (deriv f) y / deriv f y ≤ deriv (deriv g) y / deriv g y :=
  (thm3_four_iff_three hI hf hf' hg hg').symm

/-- Equivalence of log-derivative comparison and convexity/concavity of
`g ∘ Real.intervalInv I f`. -/
theorem thm3_logDeriv_le_iff_convex_concave {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hg : ContDiffOn ℝ 2 g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0) :
    (∀ y ∈ I, deriv (deriv f) y / deriv f y ≤ deriv (deriv g) y / deriv g y) ↔
      (StrictMonoOn g I → ConvexOn ℝ (f '' I) (g ∘ Real.intervalInv I f)) ∧
        (StrictAntiOn g I → ConcaveOn ℝ (f '' I) (g ∘ Real.intervalInv I f)) :=
  thm3_four_iff_five hI hf hf' hg hg'

/-- Equivalence of global comparison and convexity/concavity of
`g ∘ Real.intervalInv I f` (`2 ≤ n`). -/
theorem thm3_globally_iff_convex_concave {I : Set ℝ} (hI : Real.IsOpenInterval I) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hg : ContDiffOn ℝ 2 g I)
    (hg' : ∀ x ∈ I, deriv g x ≠ 0) {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℝ → ℝ}
    (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x) (hp_cont : ∀ i, ContinuousOn (p i) I) :
    IsGloballySmaller I f p g p ↔
      (StrictMonoOn g I → ConvexOn ℝ (f '' I) (g ∘ Real.intervalInv I f)) ∧
        (StrictAntiOn g I → ConcaveOn ℝ (f '' I) (g ∘ Real.intervalInv I f)) :=
  (thm3_tfae hI hf hf' hg hg' hn hp_pos hp_cont).out 1 5

/-- Equivalence of local comparison and convexity/concavity of
`g ∘ Real.intervalInv I f` (`2 ≤ n`). -/
theorem thm3_locally_iff_convex_concave {I : Set ℝ} (hI : Real.IsOpenInterval I) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hg : ContDiffOn ℝ 2 g I)
    (hg' : ∀ x ∈ I, deriv g x ≠ 0) {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℝ → ℝ}
    (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x) (hp_cont : ∀ i, ContinuousOn (p i) I) :
    IsLocallySmaller I f p g p ↔
      (StrictMonoOn g I → ConvexOn ℝ (f '' I) (g ∘ Real.intervalInv I f)) ∧
        (StrictAntiOn g I → ConcaveOn ℝ (f '' I) (g ∘ Real.intervalInv I f)) :=
  (thm3_tfae hI hf hf' hg hg' hn hp_pos hp_cont).out 2 5

/-- Equivalence of global comparison and the same-weight global slope inequality (`2 ≤ n`). -/
theorem thm3_globally_iff_gsc {I : Set ℝ} (hI : Real.IsOpenInterval I) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hg : ContDiffOn ℝ 2 g I)
    (hg' : ∀ x ∈ I, deriv g x ≠ 0) {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℝ → ℝ}
    (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x) (hp_cont : ∀ i, ContinuousOn (p i) I) :
    IsGloballySmaller I f p g p ↔
      ∀ x ∈ I, ∀ y ∈ I, (f x - f y) / deriv f y ≤ (g x - g y) / deriv g y :=
  (thm3_tfae hI hf hf' hg hg' hn hp_pos hp_cont).out 1 6

/-- Equivalence of local comparison and the same-weight global slope inequality (`2 ≤ n`). -/
theorem thm3_locally_iff_gsc {I : Set ℝ} (hI : Real.IsOpenInterval I) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hg : ContDiffOn ℝ 2 g I)
    (hg' : ∀ x ∈ I, deriv g x ≠ 0) {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℝ → ℝ}
    (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x) (hp_cont : ∀ i, ContinuousOn (p i) I) :
    IsLocallySmaller I f p g p ↔
      ∀ x ∈ I, ∀ y ∈ I, (f x - f y) / deriv f y ≤ (g x - g y) / deriv g y :=
  (thm3_tfae hI hf hf' hg hg' hn hp_pos hp_cont).out 2 6

/-- Equivalence of monotonicity of `|deriv g| / |deriv f|` and the global slope inequality
(`2 ≤ n`). -/
theorem thm3_monotone_iff_gsc {I : Set ℝ} (hI : Real.IsOpenInterval I) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hg : ContDiffOn ℝ 2 g I)
    (hg' : ∀ x ∈ I, deriv g x ≠ 0) {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℝ → ℝ}
    (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x) (hp_cont : ∀ i, ContinuousOn (p i) I) :
    MonotoneOn (fun x ↦ |deriv g x| / |deriv f x|) I ↔
      ∀ x ∈ I, ∀ y ∈ I, (f x - f y) / deriv f y ≤ (g x - g y) / deriv g y :=
  (thm3_tfae hI hf hf' hg hg' hn hp_pos hp_cont).out 3 6

private lemma sq_injOn_Ioo_zero_one : Set.InjOn (fun x : ℝ ↦ x ^ 2) (Set.Ioo 0 1) := by
  intro a ha b hb hab
  rcases mul_eq_zero.mp (by linarith : (a - b) * (a + b) = 0) with _ | _ <;> linarith [ha.1, hb.1]

/-- Counterexample showing that the `2 ≤ n` hypothesis in the same-weight characterization cannot
be weakened to `0 < n`: at `n = 1`, `I = Set.Ioo 0 1`, `f x = x ^ 2`, `g x = x`, and `p _ _ = 1`,
`IsGloballySmaller I f p g p` holds (since unary Bajraktarević means collapse to projections),
whereas `|deriv g x| / |deriv f x| = 1 / (2 * x)` is not monotone increasing on `I`. -/
theorem thm3_n_eq_one_counterexample :
    ¬ (∀ {I : Set ℝ} (_ : Real.IsOpenInterval I) {f g : ℝ → ℝ}
      (_ : ContDiffOn ℝ 2 f I) (_ : ∀ x ∈ I, deriv f x ≠ 0)
      (_ : ContDiffOn ℝ 2 g I) (_ : ∀ x ∈ I, deriv g x ≠ 0)
      {n : ℕ} (_ : 0 < n) {p : Fin n → ℝ → ℝ}
      (_ : ∀ i, ∀ x ∈ I, 0 < p i x) (_ : ∀ i, ContinuousOn (p i) I),
      IsGloballySmaller I f p g p →
        MonotoneOn (fun x ↦ |deriv g x| / |deriv f x|) I) := by
  intro hfor
  let I : Set ℝ := Set.Ioo (0 : ℝ) 1
  let f : ℝ → ℝ := fun x ↦ x ^ 2
  let g : ℝ → ℝ := fun x ↦ x
  let p : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
  have hI : Real.IsOpenInterval I := Real.isOpenInterval_Ioo zero_lt_one
  have hf : ContDiffOn ℝ 2 f I := (contDiff_id.pow 2).contDiffOn
  have hf_deriv : ∀ x : ℝ, deriv f x = 2 * x := fun x ↦ by simp [f]
  have hf' : ∀ x ∈ I, deriv f x ≠ 0 := fun x hx ↦ by
    rw [hf_deriv x]; exact mul_ne_zero two_ne_zero hx.1.ne'
  have hg : ContDiffOn ℝ 2 g I := contDiff_id.contDiffOn
  have hg_deriv : ∀ x : ℝ, deriv g x = 1 := fun x ↦ by simp [g]
  have hg' : ∀ x ∈ I, deriv g x ≠ 0 := fun x _ ↦ by rw [hg_deriv x]; exact one_ne_zero
  have hglob : IsGloballySmaller I f p g p := by
    rw [isGloballySmaller_iff, Real.globallySmallerOn_iff]
    intro x hx
    rw [genBajraktarevicMean_apply, genBajraktarevicMean_apply,
      Real.bajraktarevicMean_finOne sq_injOn_Ioo_zero_one p x (hx 0) one_ne_zero,
      Real.bajraktarevicMean_finOne (fun _ _ _ _ h ↦ h) p x (hx 0) one_ne_zero]
  have hmono := hfor hI hf hf' hg hg' zero_lt_one (fun _ _ _ ↦ zero_lt_one)
    (fun _ ↦ continuousOn_const) hglob
  have hle := hmono (show (1 / 4 : ℝ) ∈ I from ⟨by norm_num, by norm_num⟩)
    (show (1 / 2 : ℝ) ∈ I from ⟨by norm_num, by norm_num⟩) (by norm_num)
  dsimp only at hle
  rw [hg_deriv (1 / 4), hg_deriv (1 / 2), hf_deriv (1 / 4), hf_deriv (1 / 2)] at hle
  norm_num at hle

end Papers.arxiv_2112_11871
