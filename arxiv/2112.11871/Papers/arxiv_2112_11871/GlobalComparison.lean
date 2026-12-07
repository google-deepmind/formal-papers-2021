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

public import Papers.arxiv_2112_11871.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Global Comparison of Generalized Bajraktarević Means

This module formalizes the general global comparison theorem, monotonicity remark,
monotonicity-based sufficient condition, and power-weight / power-logarithmic global comparison
corollaries from Richárd Grünwald and Zsolt Páles, *"Local and global comparison of generalized
Bajraktarević means"* (`arXiv:2112.11871v2`, Section 3), under standard Lean axioms:

1. **General global comparison criterion (`thm2`), monotonicity remark (`rem1`), and
   monotonicity-based sufficient condition (`thm2_plus`)**.
2. **Power-weight and power-logarithmic global comparison (`cor2_of_params`, `cor2`,
   `cor3_of_params`, `cor3`)** and the concrete `n = 3` witness
   `powerLogGen_globalComparison_witness` on `(0, ∞)`.

## Main declarations

* `Papers.arxiv_2112_11871.thm2`
* `Papers.arxiv_2112_11871.rem1`
* `Papers.arxiv_2112_11871.thm2_plus`
* `Papers.arxiv_2112_11871.cor2_of_params`
* `Papers.arxiv_2112_11871.cor2`
* `Papers.arxiv_2112_11871.cor3_of_params`
* `Papers.arxiv_2112_11871.cor3`
* `Papers.arxiv_2112_11871.powerLogGen_globalComparison_witness`

## Source correspondence

* `main.tex` (`arXiv:2112.11871v2`, Section 3):
  * `\Thm{2}`: `thm2`.
  * `\Rem{1}`: `rem1`.
  * `\Thm{2+}`: `thm2_plus`.
  * `\Cor{2}`: `cor2_of_params`, `cor2`.
  * `\Cor{3}`: `cor3_of_params`, `cor3`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function PaperLib Set
open scoped Topology

namespace Papers.arxiv_2112_11871

/-! ### 1. General Global Comparison Criterion, Monotonicity Remark, and `thm2_plus` -/

/-- Global comparison of two `n`-variable generalized Bajraktarević means on a nonempty open
interval `I`: if `f` and `g` are differentiable on `I` with nonvanishing derivatives, all weights
`p i` and `q i` are strictly positive on `I`, the normalized weights `p i x / weightSum p x` and
`q i x / weightSum q x` agree on `I`, and `(GSC)` holds on `I`, then
`IsGloballySmaller I f p g q`. -/
theorem thm2 {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hg : DifferentiableOn ℝ g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    {n : ℕ} (hn : 0 < n) {p q : Fin n → ℝ → ℝ}
    (hp : ∀ i, ∀ x ∈ I, 0 < p i x) (hq : ∀ i, ∀ x ∈ I, 0 < q i x)
    (h1NC : ∀ i, ∀ x ∈ I, p i x / weightSum p x = q i x / weightSum q x)
    (hGSC : ∀ x ∈ I, ∀ y ∈ I,
      weightSum p x * (f x - f y) / (weightSum p y * deriv f y) ≤
        weightSum q x * (g x - g y) / (weightSum q y * deriv g y)) :
    IsGloballySmaller I f p g q := by
  rw [isGloballySmaller_iff, Real.globallySmallerOn_iff]
  intro x hx
  set y : ℝ := genBajraktarevicMean I f p x
  have hp_nn : ∀ i, 0 ≤ p i (x i) := fun i ↦ (hp i (x i) (hx i)).le
  have hp_pos_x : 0 < ∑ i : Fin n, p i (x i) :=
    Finset.sum_pos (fun i _ ↦ hp i (x i) (hx i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hy : y ∈ I := Real.bajraktarevicMean_mem hI hf.continuousOn hx hp_nn hp_pos_x
  have hPy : 0 < weightSum p y := weightSum_pos hn fun i ↦ hp i y hy
  have hQy : 0 < weightSum q y := weightSum_pos hn fun i ↦ hq i y hy
  have hden_f : weightSum p y * deriv f y ≠ 0 := mul_ne_zero hPy.ne' (hf' y hy)
  have hterm : ∀ i : Fin n,
      (p i (x i) * (f (x i) - f y)) / (weightSum p y * deriv f y) ≤
        (q i (x i) * (g (x i) - g y)) / (weightSum q y * deriv g y) := by
    intro i
    have hPx_i : 0 < weightSum p (x i) := weightSum_pos hn fun k ↦ hp k (x i) (hx i)
    have hQx_i : 0 < weightSum q (x i) := weightSum_pos hn fun k ↦ hq k (x i) (hx i)
    have hmul := mul_le_mul_of_nonneg_left (hGSC (x i) (hx i) y hy)
      (div_nonneg (hp i (x i) (hx i)).le hPx_i.le)
    have hlhs : (p i (x i) / weightSum p (x i)) *
        (weightSum p (x i) * (f (x i) - f y) / (weightSum p y * deriv f y)) =
        (p i (x i) * (f (x i) - f y)) / (weightSum p y * deriv f y) := by field_simp [hPx_i.ne']
    have hrhs : (p i (x i) / weightSum p (x i)) *
        (weightSum q (x i) * (g (x i) - g y) / (weightSum q y * deriv g y)) =
        (q i (x i) * (g (x i) - g y)) / (weightSum q y * deriv g y) := by
      rw [h1NC i (x i) (hx i)]; field_simp [hQx_i.ne']
    rwa [hlhs, hrhs] at hmul
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hf_eq := Real.apply_bajraktarevicMean hI hf.continuousOn hx hp_nn hp_pos_x
  change f y = (∑ i : Fin n, p i (x i) * f (x i)) / ∑ i : Fin n, p i (x i) at hf_eq
  have hlhs_zero : (∑ i : Fin n, (p i (x i) * (f (x i) - f y)) /
      (weightSum p y * deriv f y)) = 0 := by
    rw [← Finset.sum_div, div_eq_zero_iff]
    refine Or.inl ?_
    have hsub : (∑ i : Fin n, p i (x i) * (f (x i) - f y)) =
        (∑ i : Fin n, p i (x i) * f (x i)) - f y * ∑ i : Fin n, p i (x i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsub, hf_eq, div_mul_cancel₀ _ hp_pos_x.ne', sub_self]
  rw [hlhs_zero, ← Finset.sum_div] at hsum
  have hq_nn : ∀ i, 0 ≤ q i (x i) := fun i ↦ (hq i (x i) (hx i)).le
  have hq_pos_x : 0 < ∑ i : Fin n, q i (x i) :=
    Finset.sum_pos (fun i _ ↦ hq i (x i) (hx i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [genBajraktarevicMean_apply]
  rcases hI.deriv_pos_or_neg hg hg' with hg_pos | hg_neg
  · have hden_pos : 0 < weightSum q y * deriv g y := mul_pos hQy (hg_pos y hy)
    exact (Real.le_bajraktarevicMean_iff hI hg.continuousOn
      (hI.strictMonoOn_of_deriv_pos hg hg_pos) hx hq_nn hq_pos_x hy).mpr
      (by have hm := mul_nonneg hsum hden_pos.le; rwa [div_mul_cancel₀ _ hden_pos.ne'] at hm)
  · have hden_neg : weightSum q y * deriv g y < 0 := mul_neg_of_pos_of_neg hQy (hg_neg y hy)
    exact (Real.le_bajraktarevicMean_iff_of_strictAnti hI hg.continuousOn
      (hI.strictAntiOn_of_deriv_neg hg hg_neg) hx hq_nn hq_pos_x hy).mpr
      (by have hm := mul_nonpos_of_nonneg_of_nonpos hsum hden_neg.le
          rwa [div_mul_cancel₀ _ hden_neg.ne] at hm)

private lemma sub_div_deriv_of_lt {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y) :
    (f x - f y) / deriv f y = -(|f x - f y| / |deriv f y|) ∧
      (f y - f x) / deriv f x = |f x - f y| / |deriv f x| ∧ 0 < |f x - f y| := by
  rcases hI.deriv_pos_or_neg hf hf' with hpos | hneg
  · have hfxy : f x < f y := hI.strictMonoOn_of_deriv_pos hf hpos hx hy hxy
    refine ⟨?_, ?_, abs_pos.mpr (sub_ne_zero.mpr hfxy.ne)⟩
    · rw [abs_of_neg (sub_neg.mpr hfxy), abs_of_pos (hpos y hy)]; ring
    · rw [abs_of_neg (sub_neg.mpr hfxy), abs_of_pos (hpos x hx)]; ring
  · have hfyx : f y < f x := hI.strictAntiOn_of_deriv_neg hf hneg hx hy hxy
    refine ⟨?_, ?_, abs_pos.mpr (sub_ne_zero.mpr hfyx.ne')⟩
    · rw [abs_of_pos (sub_pos.mpr hfyx), abs_of_neg (hneg y hy)]; ring
    · rw [abs_of_pos (sub_pos.mpr hfyx), abs_of_neg (hneg x hx)]; ring

/-- Necessity of monotonicity of
`weightSum q x ^ 2 * |deriv g x| / (weightSum p x ^ 2 * |deriv f x|)` on `I` under `(GSC)`. -/
theorem rem1 {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hg : DifferentiableOn ℝ g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    {n : ℕ} (hn : 0 < n) {p q : Fin n → ℝ → ℝ}
    (hp : ∀ i, ∀ x ∈ I, 0 < p i x) (hq : ∀ i, ∀ x ∈ I, 0 < q i x)
    (hGSC : ∀ x ∈ I, ∀ y ∈ I,
      weightSum p x * (f x - f y) / (weightSum p y * deriv f y) ≤
        weightSum q x * (g x - g y) / (weightSum q y * deriv g y)) :
    MonotoneOn
      (fun x ↦ weightSum q x ^ 2 * |deriv g x| / (weightSum p x ^ 2 * |deriv f x|)) I := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨hfx_y, hfy_x, hA⟩ := sub_div_deriv_of_lt hI hf hf' hx hy hlt
    obtain ⟨hgx_y, hgy_x, hB⟩ := sub_div_deriv_of_lt hI hg hg' hx hy hlt
    have hPx : 0 < weightSum p x := weightSum_pos hn fun i ↦ hp i x hx
    have hPy : 0 < weightSum p y := weightSum_pos hn fun i ↦ hp i y hy
    have hQx : 0 < weightSum q x := weightSum_pos hn fun i ↦ hq i x hx
    have hQy : 0 < weightSum q y := weightSum_pos hn fun i ↦ hq i y hy
    have hFx : 0 < |deriv f x| := abs_pos.mpr (hf' x hx)
    have hFy : 0 < |deriv f y| := abs_pos.mpr (hf' y hy)
    have hGx : 0 < |deriv g x| := abs_pos.mpr (hg' x hx)
    have hGy : 0 < |deriv g y| := abs_pos.mpr (hg' y hy)
    have h1' : weightSum q x * |g x - g y| / (weightSum q y * |deriv g y|) ≤
        weightSum p x * |f x - f y| / (weightSum p y * |deriv f y|) := by
      have h1 := hGSC x hx y hy
      rw [← div_mul_div_comm, hfx_y, ← div_mul_div_comm, hgx_y] at h1
      rw [← div_mul_div_comm, ← div_mul_div_comm]; linarith
    have h2' : weightSum p y * |f x - f y| / (weightSum p x * |deriv f x|) ≤
        weightSum q y * |g x - g y| / (weightSum q x * |deriv g x|) := by
      have h2 := hGSC y hy x hx
      rw [← div_mul_div_comm, hfy_x, ← div_mul_div_comm, hgy_x] at h2
      rwa [← div_mul_div_comm, ← div_mul_div_comm]
    rw [div_le_div_iff₀ (mul_pos hQy hGy) (mul_pos hPy hFy)] at h1'
    rw [div_le_div_iff₀ (mul_pos hPx hFx) (mul_pos hQx hGx)] at h2'
    have hm1 : |g x - g y| * (weightSum p y * weightSum q x * |deriv f y|) ≤
        |f x - f y| * (weightSum p x * weightSum q y * |deriv g y|) := by linarith
    have hm2 : |f x - f y| * (weightSum p y * weightSum q x * |deriv g x|) ≤
        |g x - g y| * (weightSum p x * weightSum q y * |deriv f x|) := by linarith
    have hprod := mul_le_mul hm2 hm1 (by positivity) (by positivity)
    have hmid := le_of_mul_le_mul_left (show (|f x - f y| * |g x - g y|) *
        ((weightSum p y * weightSum q x * |deriv g x|) *
          (weightSum p y * weightSum q x * |deriv f y|)) ≤
        (|f x - f y| * |g x - g y|) *
          ((weightSum p x * weightSum q y * |deriv g y|) *
            (weightSum p x * weightSum q y * |deriv f x|)) by linarith) (mul_pos hA hB)
    dsimp only
    rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hPx) hFx) (mul_pos (sq_pos_of_pos hPy) hFy)]
    linarith

private lemma ratio_sign_eq_of_isOpenInterval {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    deriv f x / deriv f y = |deriv f x| / |deriv f y| := by
  rcases hI.deriv_pos_or_neg hf hf' with hpos | hneg
  · rw [abs_of_pos (hpos x hx), abs_of_pos (hpos y hy)]
  · rw [abs_of_neg (hneg x hx), abs_of_neg (hneg y hy), neg_div_neg_eq]

private lemma exists_cmv_between {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hg : DifferentiableOn ℝ g I)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    ∃ z ∈ Set.Ioo a b, z ∈ I ∧ (g b - g a) * deriv f z = (f b - f a) * deriv g z := by
  have hIcc : Set.Icc a b ⊆ I := hI.ordConnected.out ha hb
  have hIoo : Set.Ioo a b ⊆ I := Set.Ioo_subset_Icc_self.trans hIcc
  obtain ⟨z, hz, hcmv⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g (deriv g) hab
    (hg.continuousOn.mono hIcc)
    (fun u hu ↦ (hg.differentiableAt (hI.isOpen.mem_nhds (hIoo hu))).hasDerivAt)
    f (deriv f) (hf.continuousOn.mono hIcc)
    (fun u hu ↦ (hf.differentiableAt (hI.isOpen.mem_nhds (hIoo hu))).hasDerivAt)
  exact ⟨z, hz, hIoo hz, hcmv.symm⟩

private lemma cmv_abs_deriv_eq {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hg : DifferentiableOn ℝ g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    {x y z : ℝ} (hy : y ∈ I) (hz : z ∈ I)
    (hcmv : (g x - g y) * deriv f z = (f x - f y) * deriv g z) :
    (g x - g y) / deriv g y =
      ((f x - f y) / deriv f y) *
        ((|deriv g z| / |deriv f z|) * (|deriv f y| / |deriv g y|)) := by
  have hFz : deriv f z ≠ 0 := hf' z hz
  have hFy : deriv f y ≠ 0 := hf' y hy
  have hGy : deriv g y ≠ 0 := hg' y hy
  calc (g x - g y) / deriv g y
      = ((f x - f y) / deriv f y) * ((deriv g z / deriv g y) * (deriv f y / deriv f z)) := by
        field_simp [hFz, hFy, hGy]; exact hcmv
    _ = ((f x - f y) / deriv f y) *
          ((|deriv g z| / |deriv f z|) * (|deriv f y| / |deriv g y|)) := by
        rw [ratio_sign_eq_of_isOpenInterval hI hf hf' hy hz,
          ratio_sign_eq_of_isOpenInterval hI hg hg' hz hy]; ring

private lemma gsc_of_monotone_ratios {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hg : DifferentiableOn ℝ g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    {n : ℕ} (hn : 0 < n) {p q : Fin n → ℝ → ℝ}
    (hp : ∀ i, ∀ x ∈ I, 0 < p i x) (hq : ∀ i, ∀ x ∈ I, 0 < q i x)
    (hqp : MonotoneOn (fun x ↦ weightSum q x / weightSum p x) I)
    (hgf : MonotoneOn (fun x ↦ |deriv g x| / |deriv f x|) I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    weightSum p x * (f x - f y) / (weightSum p y * deriv f y) ≤
      weightSum q x * (g x - g y) / (weightSum q y * deriv g y) := by
  have hPx : 0 < weightSum p x := weightSum_pos hn fun i ↦ hp i x hx
  have hPy : 0 < weightSum p y := weightSum_pos hn fun i ↦ hp i y hy
  have hQx : 0 < weightSum q x := weightSum_pos hn fun i ↦ hq i x hx
  have hQy : 0 < weightSum q y := weightSum_pos hn fun i ↦ hq i y hy
  have hFy_pos : 0 < |deriv f y| := abs_pos.mpr (hf' y hy)
  have hGy_pos : 0 < |deriv g y| := abs_pos.mpr (hg' y hy)
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨z, hz_oo, hz, hcmv⟩ := exists_cmv_between hI hf hg hx hy hxy
    have hgx_y := cmv_abs_deriv_eq hI hf hf' hg hg' hy hz (by linarith)
    obtain ⟨hfx_y, _, hA⟩ := sub_div_deriv_of_lt hI hf hf' hx hy hxy
    have hqp_le : weightSum q x / weightSum q y ≤ weightSum p x / weightSum p y := by
      have h1 := hqp hx hy hxy.le
      rw [div_le_div_iff₀ hPx hPy] at h1; rw [div_le_div_iff₀ hQy hPy]; linarith
    have hgf_le : (|deriv g z| / |deriv f z|) * (|deriv f y| / |deriv g y|) ≤ 1 := by
      calc (|deriv g z| / |deriv f z|) * (|deriv f y| / |deriv g y|)
          ≤ (|deriv g y| / |deriv f y|) * (|deriv f y| / |deriv g y|) :=
            mul_le_mul_of_nonneg_right (hgf hz hy hz_oo.2.le) (by positivity)
        _ = 1 := by field_simp [hGy_pos.ne', hFy_pos.ne']
    have hprod := mul_le_mul hqp_le
      (mul_le_of_le_one_right (div_nonneg hA.le hFy_pos.le) hgf_le) (by positivity) (by positivity)
    rw [← div_mul_div_comm, hfx_y, ← div_mul_div_comm, hgx_y, hfx_y]; linarith
  · simp
  · obtain ⟨z, hz_oo, hz, hcmv⟩ := exists_cmv_between hI hf hg hy hx hyx
    have hgx_y := cmv_abs_deriv_eq hI hf hf' hg hg' hy hz hcmv
    obtain ⟨_, hfx_y, _⟩ := sub_div_deriv_of_lt hI hf hf' hy hx hyx
    have hfx_y' : (f x - f y) / deriv f y = |f x - f y| / |deriv f y| := by
      rw [hfx_y, abs_sub_comm]
    have hqp_le : weightSum p x / weightSum p y ≤ weightSum q x / weightSum q y := by
      have h1 := hqp hy hx hyx.le
      rw [div_le_div_iff₀ hPy hPx] at h1; rw [div_le_div_iff₀ hPy hQy]; linarith
    have hgf_le : 1 ≤ (|deriv g z| / |deriv f z|) * (|deriv f y| / |deriv g y|) := by
      calc 1 = (|deriv g y| / |deriv f y|) * (|deriv f y| / |deriv g y|) := by
            field_simp [hGy_pos.ne', hFy_pos.ne']
        _ ≤ (|deriv g z| / |deriv f z|) * (|deriv f y| / |deriv g y|) :=
            mul_le_mul_of_nonneg_right (hgf hy hz hz_oo.1.le) (by positivity)
    have hprod := mul_le_mul hqp_le
      (le_mul_of_one_le_right (div_nonneg (abs_nonneg (f x - f y)) hFy_pos.le) hgf_le)
      (by positivity) (by positivity)
    rwa [← div_mul_div_comm, hfx_y', ← div_mul_div_comm, hgx_y, hfx_y']

/-- Global comparison of two `n`-variable generalized Bajraktarević means from separate
monotonicity conditions: if `f` and `g` are differentiable on `I` with nonvanishing derivatives,
all weights `p i` and `q i` are positive on `I`, `p i x / weightSum p x = q i x / weightSum q x` on
`I`, and both `weightSum q / weightSum p` and `|deriv g| / |deriv f|` are monotone increasing on
`I`, then `IsGloballySmaller I f p g q`. -/
theorem thm2_plus {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hg : DifferentiableOn ℝ g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    {n : ℕ} (hn : 0 < n) {p q : Fin n → ℝ → ℝ}
    (hp : ∀ i, ∀ x ∈ I, 0 < p i x) (hq : ∀ i, ∀ x ∈ I, 0 < q i x)
    (h1NC : ∀ i, ∀ x ∈ I, p i x / weightSum p x = q i x / weightSum q x)
    (hqp : MonotoneOn (fun x ↦ weightSum q x / weightSum p x) I)
    (hgf : MonotoneOn (fun x ↦ |deriv g x| / |deriv f x|) I) :
    IsGloballySmaller I f p g q :=
  thm2 hI hf hf' hg hg' hn hp hq h1NC
    (fun _ hx _ hy ↦ gsc_of_monotone_ratios hI hf hf' hg hg' hn hp hq hqp hgf hx hy)

/-! ### 2. Power Weights, Power-Logarithmic Generators, and Intended-Domain Witness -/

/-- Global comparison of generalized Bajraktarević means with power weights `powerWeight lam alpha`
and `powerWeight mu beta` on an open interval `I ⊆ Set.Ioi 0`, given explicit scaling parameters
`gamma > 0` and `delta : ℝ` with `mu i = gamma * lam i`, `beta i = alpha i + delta`, and
`(f x - f y) / deriv f y ≤ x ^ delta * (g x - g y) / (y ^ delta * deriv g y)` for all
`x, y ∈ I`. -/
theorem cor2_of_params {I : Set ℝ} (hI : Real.IsOpenInterval I) (hI_pos : I ⊆ Set.Ioi 0)
    {f g : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hg : DifferentiableOn ℝ g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {lam mu alpha beta : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (hmu_pos : ∀ i, 0 < mu i)
    (gamma : ℝ) (hgamma : 0 < gamma) (delta : ℝ)
    (hmu : ∀ i, mu i = gamma * lam i) (hbeta : ∀ i, beta i = alpha i + delta)
    (hGSCp : ∀ x ∈ I, ∀ y ∈ I,
      (f x - f y) / deriv f y ≤ x ^ delta * (g x - g y) / (y ^ delta * deriv g y)) :
    IsGloballySmaller I f (powerWeight lam alpha) g (powerWeight mu beta) := by
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hp : ∀ i, ∀ x ∈ I, 0 < powerWeight lam alpha i x :=
    fun i x hx ↦ powerWeight_pos lam alpha i (hlam i) (hI_pos hx)
  have hq : ∀ i, ∀ x ∈ I, 0 < powerWeight mu beta i x :=
    fun i x hx ↦ powerWeight_pos mu beta i (hmu_pos i) (hI_pos hx)
  have hq_eq : ∀ i, ∀ x ∈ I,
      powerWeight mu beta i x = (gamma * x ^ delta) * powerWeight lam alpha i x := by
    intro i x hx; simp only [powerWeight_apply, hmu i, hbeta i, Real.rpow_add (hI_pos hx)]; ring
  have hQ_eq : ∀ x ∈ I,
      weightSum (powerWeight mu beta) x =
        (gamma * x ^ delta) * weightSum (powerWeight lam alpha) x := by
    intro x hx; simp only [weightSum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hq_eq i x hx
  have h1NC : ∀ i, ∀ x ∈ I,
      powerWeight lam alpha i x / weightSum (powerWeight lam alpha) x =
        powerWeight mu beta i x / weightSum (powerWeight mu beta) x := by
    intro i x hx
    have hc : gamma * x ^ delta ≠ 0 :=
      (mul_pos hgamma (Real.rpow_pos_of_pos (hI_pos hx) delta)).ne'
    rw [hq_eq i x hx, hQ_eq x hx, mul_div_mul_left _ _ hc]
  refine thm2 hI hf hf' hg hg' hn_pos hp hq h1NC fun x hx y hy ↦ ?_
  have hPx : 0 < weightSum (powerWeight lam alpha) x := weightSum_pos hn_pos fun i ↦ hp i x hx
  have hPy : 0 < weightSum (powerWeight lam alpha) y := weightSum_pos hn_pos fun i ↦ hp i y hy
  have hmul := mul_le_mul_of_nonneg_left (hGSCp x hx y hy) (div_nonneg hPx.le hPy.le)
  have hrhs : (weightSum (powerWeight lam alpha) x / weightSum (powerWeight lam alpha) y) *
      (x ^ delta * (g x - g y) / (y ^ delta * deriv g y)) =
      weightSum (powerWeight mu beta) x * (g x - g y) /
        (weightSum (powerWeight mu beta) y * deriv g y) := by
    rw [hQ_eq x hx, hQ_eq y hy]; field_simp [hgamma.ne']
  rwa [div_mul_div_comm, hrhs] at hmul

/-- Global comparison of generalized Bajraktarević means with power weights `powerWeight lam alpha`
and `powerWeight mu beta` on an open interval `I ⊆ Set.Ioi 0`, assuming existence of scaling
parameters `gamma > 0` and `delta : ℝ` satisfying the power-weight proportionality and slope
conditions. -/
theorem cor2 {I : Set ℝ} (hI : Real.IsOpenInterval I) (hI_pos : I ⊆ Set.Ioi 0)
    {f g : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hg : DifferentiableOn ℝ g I) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {lam mu alpha beta : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (hmu_pos : ∀ i, 0 < mu i)
    (hcond : ∃ gamma > 0, ∃ delta : ℝ,
      (∀ i, mu i = gamma * lam i) ∧ (∀ i, beta i = alpha i + delta) ∧
        ∀ x ∈ I, ∀ y ∈ I,
          (f x - f y) / deriv f y ≤ x ^ delta * (g x - g y) / (y ^ delta * deriv g y)) :
    IsGloballySmaller I f (powerWeight lam alpha) g (powerWeight mu beta) := by
  obtain ⟨gamma, hgamma, delta, hmu, hbeta, hGSCp⟩ := hcond
  exact cor2_of_params hI hI_pos hf hf' hg hg' hn hlam hmu_pos gamma hgamma delta hmu hbeta hGSCp

/-- Global comparison of power-logarithmic Bajraktarević means (`powerLogGen a` and
`powerLogGen b`) with power weights (`powerWeight lam alpha` and `powerWeight mu beta`) on an open
interval `I ⊆ Set.Ioi 0` for explicit scaling parameters `gamma > 0` and `delta : ℝ` satisfying
`mu i = gamma * lam i`, `beta i = alpha i + delta`, `min a 0 ≤ delta + min b 0`, and
`max a 0 ≤ delta + max b 0`. -/
theorem cor3_of_params {I : Set ℝ} (hI : Real.IsOpenInterval I) (hI_pos : I ⊆ Set.Ioi 0)
    {n : ℕ} (hn : 2 ≤ n) {lam mu alpha beta : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (hmu_pos : ∀ i, 0 < mu i) (a b : ℝ)
    (gamma : ℝ) (hgamma : 0 < gamma) (delta : ℝ)
    (hmu : ∀ i, mu i = gamma * lam i) (hbeta : ∀ i, beta i = alpha i + delta)
    (hmin : min a 0 ≤ delta + min b 0) (hmax : max a 0 ≤ delta + max b 0) :
    IsGloballySmaller I (powerLogGen a) (powerWeight lam alpha)
      (powerLogGen b) (powerWeight mu beta) := by
  have hf : DifferentiableOn ℝ (powerLogGen a) I :=
    (contDiffOn_powerLogGen a hI_pos).differentiableOn one_ne_zero
  have hf' : ∀ x ∈ I, deriv (powerLogGen a) x ≠ 0 :=
    fun x hx ↦ deriv_powerLogGen_ne_zero a (hI_pos hx)
  have hg : DifferentiableOn ℝ (powerLogGen b) I :=
    (contDiffOn_powerLogGen b hI_pos).differentiableOn one_ne_zero
  have hg' : ∀ x ∈ I, deriv (powerLogGen b) x ≠ 0 :=
    fun x hx ↦ deriv_powerLogGen_ne_zero b (hI_pos hx)
  refine cor2_of_params hI hI_pos hf hf' hg hg' hn hlam hmu_pos gamma hgamma delta hmu hbeta ?_
  intro x hx y hy
  have hx0 : 0 < x := hI_pos hx
  have hy0 : 0 < y := hI_pos hy
  have ht : 0 < x / y := div_pos hx0 hy0
  have hmin' : min a 0 ≤ min (b + delta) delta := by
    rw [add_min, add_zero, add_comm delta b] at hmin; exact hmin
  have hmax' : max a 0 ≤ max (b + delta) delta := by
    rw [add_max, add_zero, add_comm delta b] at hmax; exact hmax
  have hstol := stolarskyDiffQuot_le_of_min_max ht hmin' hmax'
  rw [stolarskyDiffQuot_add_const b delta ht] at hstol
  have hmul := mul_le_mul_of_nonneg_left hstol hy0.le
  rw [← powerLogGen_sub_div_deriv a hx0 hy0] at hmul
  have hrhs : y * ((x / y) ^ delta * stolarskyDiffQuot b 0 (x / y)) =
      x ^ delta * (powerLogGen b x - powerLogGen b y) / (y ^ delta * deriv (powerLogGen b) y) := by
    rw [Real.div_rpow hx0.le hy0.le delta]
    calc y * (x ^ delta / y ^ delta * stolarskyDiffQuot b 0 (x / y))
        = (x ^ delta / y ^ delta) * (y * stolarskyDiffQuot b 0 (x / y)) := by ring
      _ = x ^ delta * (powerLogGen b x - powerLogGen b y) /
            (y ^ delta * deriv (powerLogGen b) y) := by
          rw [← powerLogGen_sub_div_deriv b hx0 hy0]; ring
  rwa [hrhs] at hmul

/-- Global comparison of power-logarithmic Bajraktarević means (`powerLogGen a` and
`powerLogGen b`) with power weights (`powerWeight lam alpha` and `powerWeight mu beta`) on an open
interval `I ⊆ Set.Ioi 0`, assuming existence of `gamma > 0` and `delta : ℝ` satisfying the
power-weight proportionality and exponent inequalities. -/
theorem cor3 {I : Set ℝ} (hI : Real.IsOpenInterval I) (hI_pos : I ⊆ Set.Ioi 0)
    {n : ℕ} (hn : 2 ≤ n) {lam mu alpha beta : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (hmu_pos : ∀ i, 0 < mu i) (a b : ℝ)
    (hcond : ∃ gamma > 0, ∃ delta : ℝ,
      (∀ i, mu i = gamma * lam i) ∧ (∀ i, beta i = alpha i + delta) ∧
        min a 0 ≤ delta + min b 0 ∧ max a 0 ≤ delta + max b 0) :
    IsGloballySmaller I (powerLogGen a) (powerWeight lam alpha)
      (powerLogGen b) (powerWeight mu beta) := by
  obtain ⟨gamma, hgamma, delta, hmu, hbeta, hmin, hmax⟩ := hcond
  exact cor3_of_params hI hI_pos hn hlam hmu_pos a b gamma hgamma delta hmu hbeta hmin hmax

/-- Concrete non-degenerate `n = 3` intended-domain witness on `Set.Ioi 0` with state-dependent
power weights (`lam = ![1, 2, 3]`, `mu = ![2, 4, 6]`, `alpha = ![-1, 0, 1]`, `beta = ![0, 1, 2]`,
`a = 1`, `b = 2`), verifying both `IsGloballySmaller` and `IsLocallySmaller`. -/
theorem powerLogGen_globalComparison_witness :
    let I : Set ℝ := Set.Ioi 0
    let lam : Fin 3 → ℝ := ![1, 2, 3]
    let mu : Fin 3 → ℝ := ![2, 4, 6]
    let alpha : Fin 3 → ℝ := ![-1, 0, 1]
    let beta : Fin 3 → ℝ := ![0, 1, 2]
    IsGloballySmaller I (powerLogGen 1) (powerWeight lam alpha)
      (powerLogGen 2) (powerWeight mu beta) ∧
      IsLocallySmaller I (powerLogGen 1) (powerWeight lam alpha)
        (powerLogGen 2) (powerWeight mu beta) := by
  intro I lam mu alpha beta
  have hI : Real.IsOpenInterval I := Real.isOpenInterval_Ioi 0
  have hglob : IsGloballySmaller I (powerLogGen 1) (powerWeight lam alpha)
      (powerLogGen 2) (powerWeight mu beta) := by
    refine cor3_of_params hI Set.Subset.rfl (by decide : 2 ≤ 3)
      (fun i ↦ by fin_cases i <;> norm_num [lam])
      (fun i ↦ by fin_cases i <;> norm_num [mu])
      1 2 2 (by norm_num) 1
      (fun i ↦ by fin_cases i <;> norm_num [lam, mu])
      (fun i ↦ by fin_cases i <;> norm_num [alpha, beta])
      (by norm_num) (by norm_num)
  exact ⟨hglob, isLocallySmaller_of_isGloballySmaller hI hglob⟩

end Papers.arxiv_2112_11871
