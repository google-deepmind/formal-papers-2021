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

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2112_11871.Defs
public import Papers.arxiv_2112_11871.GlobalComparison

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Same-Generator Equivalence for Global and Local Comparison

This module formalizes the same-generator characterization (`f = g`) of global and local comparison
for `n`-variable generalized Bajraktarević means (`2 ≤ n`) from Richárd Grünwald and Zsolt Páles,
*"Local and global comparison of generalized Bajraktarević means"* (`arXiv:2112.11871v2`,
Section 3, Theorem 4), under standard Lean axioms, generalizing `C²` regularity on `f` to
`DifferentiableOn ℝ f I` with nonvanishing derivative:

1. **Same-generator `List.TFAE` equivalence (`thm4_tfae`)** linking global comparison, local
   comparison, and normalized weight proportionality together with monotonicity of
   `weightSum q / weightSum p`.
2. **Pairwise characterizations** (`thm4_unconditional`, `thm4_globally_iff_locally`,
   `thm4_locally_iff_weights_monotone`, `thm4_globally_iff_weights_monotone`).
3. **Sharpness counterexample at `n = 1` (`thm4_n_eq_one_counterexample`)**.

## Main declarations

* `Papers.arxiv_2112_11871.thm4_tfae`
* `Papers.arxiv_2112_11871.thm4_unconditional`
* `Papers.arxiv_2112_11871.thm4_globally_iff_locally`
* `Papers.arxiv_2112_11871.thm4_locally_iff_weights_monotone`
* `Papers.arxiv_2112_11871.thm4_globally_iff_weights_monotone`
* `Papers.arxiv_2112_11871.thm4_n_eq_one_counterexample`

## Source correspondence

* `main.tex` (`arXiv:2112.11871v2`, Section 3):
  * `\Thm{4}`: `thm4_tfae`, `thm4_unconditional`, `thm4_*`, `thm4_n_eq_one_counterexample`.

## Formalization Notes

* **Omitted `2 ≤ n` arity hypothesis in `\Thm{4}` (`arXiv:2112.11871v2`, Section 3)**:
  When `n = 1`, every generalized Bajraktarević mean collapses to the projection
  `A_{f,p}(x₁) = x₁` (`Real.bajraktarevicMean_finOne`), so global and local comparison hold
  unconditionally, whereas necessity of weight-ratio equality and monotonicity of `q₀ / p₀` fails
  (`thm4_n_eq_one_counterexample`). The characterizations incorporate the repaired `2 ≤ n`
  hypothesis.
-/

@[expose] public section

open Filter Function PaperLib Set
open scoped Topology

namespace Papers.arxiv_2112_11871

/-! ### 1. Same-Generator Equivalence (`thm4`) and `n = 1` Counterexample -/

private lemma monotoneOn_of_locally_monotoneOn {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {r : ℝ → ℝ}
    (hloc : ∀ y ∈ I, ∃ δ > 0,
      (∀ x, y - δ < x → x ≤ y → r x ≤ r y) ∧ (∀ x, y ≤ x → x < y + δ → r y ≤ r x)) :
    MonotoneOn r I := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · let S : Set ℝ := {t ∈ Set.Icc a b | r a ≤ r t}
    have haS : a ∈ S := ⟨⟨le_rfl, hlt.le⟩, le_rfl⟩
    have hbdd : BddAbove S := ⟨b, fun _ ht ↦ ht.1.2⟩
    let c : ℝ := sSup S
    have hac : a ≤ c := le_csSup hbdd haS
    have hcb : c ≤ b := csSup_le ⟨a, haS⟩ fun _ ht ↦ ht.1.2
    have hcI : c ∈ I := hI.ordConnected.out ha hb ⟨hac, hcb⟩
    obtain ⟨δ, hδ, hleft, hright⟩ := hloc c hcI
    have hrc : r a ≤ r c := by
      rcases hac.eq_or_lt with hac_eq | hac_lt
      · rw [hac_eq]
      · obtain ⟨t, htS, _⟩ :=
          exists_lt_of_lt_csSup ⟨a, haS⟩ (max_lt hac_lt (by linarith : c - δ / 2 < c))
        exact htS.2.trans (hleft t (by linarith [le_max_right a (c - δ / 2)]) (le_csSup hbdd htS))
    have hcb_eq : c = b := by
      refine le_antisymm hcb ?_
      by_contra! hcb_lt
      let x : ℝ := min b (c + δ / 2)
      have hcx_lt : c < x := lt_min hcb_lt (by linarith)
      have hxS : x ∈ S := ⟨⟨hac.trans hcx_lt.le, min_le_left _ _⟩,
        hrc.trans (hright x hcx_lt.le (by linarith [min_le_right b (c + δ / 2)]))⟩
      linarith [le_csSup hbdd hxS]
    rwa [← hcb_eq]

private lemma local_mono_of_prod_sign {I : Set ℝ} {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f I ∨ StrictAntiOn f I) {r : ℝ → ℝ} {y x : ℝ}
    (hy : y ∈ I) (hx : x ∈ I)
    (hinc : StrictMonoOn f I → 0 ≤ (r x - r y) * (f x - f y))
    (hdec : StrictAntiOn f I → (r x - r y) * (f x - f y) ≤ 0) :
    (x ≤ y → r x ≤ r y) ∧ (y ≤ x → r y ≤ r x) := by
  rcases hf_mono with hf_inc | hf_dec
  · have hprod := hinc hf_inc
    refine ⟨fun hxy ↦ ?_, fun hyx ↦ ?_⟩
    · rcases hxy.eq_or_lt with rfl | hlt
      · exact le_rfl
      · have hf_neg : f x - f y < 0 := sub_neg.mpr (hf_inc hx hy hlt)
        have hr_np : r x - r y ≤ 0 := by nlinarith
        linarith
    · rcases hyx.eq_or_lt with rfl | hlt
      · exact le_rfl
      · have hf_pos : 0 < f x - f y := sub_pos.mpr (hf_inc hy hx hlt)
        have hr_nn : 0 ≤ r x - r y := by nlinarith
        linarith
  · have hprod := hdec hf_dec
    refine ⟨fun hxy ↦ ?_, fun hyx ↦ ?_⟩
    · rcases hxy.eq_or_lt with rfl | hlt
      · exact le_rfl
      · have hf_pos : 0 < f x - f y := sub_pos.mpr (hf_dec hx hy hlt)
        have hr_np : r x - r y ≤ 0 := by nlinarith
        linarith
    · rcases hyx.eq_or_lt with rfl | hlt
      · exact le_rfl
      · have hf_neg : f x - f y < 0 := sub_neg.mpr (hf_dec hy hx hlt)
        have hr_nn : 0 ≤ r x - r y := by nlinarith
        linarith

private lemma thm4_two_imp_three {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ → ℝ}
    (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x) (hp_cont : ∀ i, ContinuousOn (p i) I)
    (hq_pos : ∀ i, ∀ x ∈ I, 0 < q i x) (hq_cont : ∀ i, ContinuousOn (q i) I)
    (hloc : IsLocallySmaller I f p f q) :
    (∀ i, ∀ x ∈ I, p i x / weightSum p x = q i x / weightSum q x) ∧
      MonotoneOn (fun x ↦ weightSum q x / weightSum p x) I := by
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hf_mono := hI.strictMonoOn_or_strictAntiOn hf hf'
  have hMp : Real.IsMeanOn I n (genBajraktarevicMean I f p) :=
    (genBajraktarevicMean_strictMean hI hf.continuousOn hf_mono hn_pos hp_pos).isMeanOn
  have hMq : Real.IsMeanOn I n (genBajraktarevicMean I f q) :=
    (genBajraktarevicMean_strictMean hI hf.continuousOn hf_mono hn_pos hq_pos).isMeanOn
  have h1NC : ∀ i, ∀ z ∈ I, p i z / weightSum p z = q i z / weightSum q z := by
    intro i z hz
    have hMd : ∀ k : Fin n, ∀ y ∈ I, DifferentiableAt ℝ
        (fun t ↦ genBajraktarevicMean I f p (Function.update (fun _ ↦ y) k t)) y :=
      fun k y hy ↦ (lemDB_part1 hI hf hf' hp_pos k (hp_cont k) hy).differentiableAt
    have hNd : ∀ k : Fin n, ∀ y ∈ I, DifferentiableAt ℝ
        (fun t ↦ genBajraktarevicMean I f q (Function.update (fun _ ↦ y) k t)) y :=
      fun k y hy ↦ (lemDB_part1 hI hf hf' hq_pos k (hq_cont k) hy).differentiableAt
    have heq := thmPZ17_firstOrder hMp hMq (isLocallySmaller_iff.mp hloc) hMd hNd i hz
    rw [(lemDB_part1 hI hf hf' hp_pos i (hp_cont i) hz).deriv,
      (lemDB_part1 hI hf hf' hq_pos i (hq_cont i) hz).deriv] at heq
    exact heq
  refine ⟨h1NC, ?_⟩
  let r : ℝ → ℝ := fun z ↦ weightSum q z / weightSum p z
  have hqr : ∀ i, ∀ z ∈ I, q i z = r z * p i z := by
    intro i z hz
    have hPz : 0 < weightSum p z := weightSum_pos hn_pos fun k ↦ hp_pos k z hz
    have hQz : 0 < weightSum q z := weightSum_pos hn_pos fun k ↦ hq_pos k z hz
    have h1 := h1NC i z hz
    dsimp [r]; rw [div_eq_div_iff hPz.ne' hQz.ne'] at h1
    change q i z = (weightSum q z / weightSum p z) * p i z
    field_simp [hPz.ne']; linarith
  rw [isLocallySmaller_iff, Real.locallySmallerOn_iff] at hloc
  obtain ⟨U, hU_open, hU_mem, hU_diag, hU_le⟩ := hloc
  refine monotoneOn_of_locally_monotoneOn hI fun y hy ↦ ?_
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [Fin.ext_iff, i₀, i₁]
  let y_vec : Fin n → ℝ := fun _ ↦ y
  let S_p : ℝ := ∑ j ∈ Finset.univ.erase i₀, p j y
  have hS_pos : 0 < S_p := lt_of_lt_of_le (hp_pos i₁ y hy)
    (Finset.single_le_sum (fun j _ ↦ (hp_pos j y hy).le)
      (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ _⟩))
  have hcont_upd : Continuous (fun x : ℝ ↦ Function.update y_vec i₀ x) :=
    continuous_pi fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simp only [Function.update_self]; exact continuous_id
      · simp only [Function.update_of_ne hi]; exact continuous_const
  obtain ⟨δ, hδ, hball_U⟩ := Metric.mem_nhds_iff.mp
    ((hcont_upd.continuousAt (x := y)).eventually
      (hU_open.mem_nhds (by simpa [y_vec] using hU_diag y hy)))
  have hsign : ∀ x : ℝ, y - δ < x → x < y + δ →
      (x ≤ y → r x ≤ r y) ∧ (y ≤ x → r y ≤ r x) := by
    intro x hx_lo hx_hi
    set xt : Fin n → ℝ := Function.update y_vec i₀ x
    have hxt_U : xt ∈ U := hball_U
      (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩))
    have hxt_mem : ∀ i, xt i ∈ I := hU_mem xt hxt_U
    have hxI : x ∈ I := by simpa [xt] using hxt_mem i₀
    have hp0_x : 0 < p i₀ x := hp_pos i₀ x hxI
    have hrx_pos : 0 < r x := div_pos (weightSum_pos hn_pos fun k ↦ hq_pos k x hxI)
      (weightSum_pos hn_pos fun k ↦ hp_pos k x hxI)
    have hry_pos : 0 < r y := div_pos (weightSum_pos hn_pos fun k ↦ hq_pos k y hy)
      (weightSum_pos hn_pos fun k ↦ hp_pos k y hy)
    have hp_nn : ∀ i, 0 ≤ p i (xt i) := fun i ↦ (hp_pos i (xt i) (hxt_mem i)).le
    have hq_nn : ∀ i, 0 ≤ q i (xt i) := fun i ↦ (hq_pos i (xt i) (hxt_mem i)).le
    have hsum_upd : ∀ (w : Fin n → ℝ → ℝ) (φ : ℝ → ℝ),
        (∑ i : Fin n, w i (xt i) * φ (xt i)) =
          w i₀ x * φ x + (∑ j ∈ Finset.univ.erase i₀, w j y) * φ y := by
      intro w φ
      rw [← Finset.add_sum_erase Finset.univ
        (fun i ↦ w i (xt i) * φ (xt i)) (Finset.mem_univ i₀)]
      simp only [xt, Function.update_self]
      congr 1; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hSq_eq : (∑ j ∈ Finset.univ.erase i₀, q j y) = r y * S_p := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hqr j y hy
    have hNp_eq : (∑ i : Fin n, p i (xt i) * f (xt i)) = p i₀ x * f x + S_p * f y :=
      hsum_upd p f
    have hDp_eq : (∑ i : Fin n, p i (xt i)) = p i₀ x + S_p := by
      simpa only [mul_one] using hsum_upd p (fun _ ↦ 1)
    have hNq_eq : (∑ i : Fin n, q i (xt i) * f (xt i)) =
        r x * p i₀ x * f x + r y * S_p * f y := by rw [hsum_upd q f, hqr i₀ x hxI, hSq_eq]
    have hDq_eq : (∑ i : Fin n, q i (xt i)) = r x * p i₀ x + r y * S_p := by
      have h1 := hsum_upd q (fun _ ↦ 1); simp only [mul_one] at h1
      rw [h1, hqr i₀ x hxI, hSq_eq]
    have hDp_pos : 0 < p i₀ x + S_p := add_pos hp0_x hS_pos
    have hDq_pos : 0 < r x * p i₀ x + r y * S_p :=
      add_pos (mul_pos hrx_pos hp0_x) (mul_pos hry_pos hS_pos)
    have hmean_le : Real.bajraktarevicMean I f p xt ≤ Real.bajraktarevicMean I f q xt := by
      simpa [genBajraktarevicMean_apply] using hU_le xt hxt_U
    have hcross_id : (r x * p i₀ x * f x + r y * S_p * f y) * (p i₀ x + S_p) -
        (p i₀ x * f x + S_p * f y) * (r x * p i₀ x + r y * S_p) =
        (p i₀ x * S_p) * ((r x - r y) * (f x - f y)) := by ring
    have hpS_pos : 0 < p i₀ x * S_p := mul_pos hp0_x hS_pos
    refine local_mono_of_prod_sign hf_mono hy hxI (fun hf_inc ↦ ?_) (fun hf_dec ↦ ?_)
    · have havg_le := (Real.bajraktarevicMean_le_bajraktarevicMean_iff hI hf.continuousOn hf_inc
        hxt_mem hp_nn (hDp_eq ▸ hDp_pos) hq_nn (hDq_eq ▸ hDq_pos)).mp hmean_le
      rw [hNp_eq, hDp_eq, hNq_eq, hDq_eq, div_le_div_iff₀ hDp_pos hDq_pos] at havg_le
      exact nonneg_of_mul_nonneg_right (by linarith) hpS_pos
    · have havg_le : (∑ i : Fin n, q i (xt i) * f (xt i)) / (∑ i : Fin n, q i (xt i)) ≤
          (∑ i : Fin n, p i (xt i) * f (xt i)) / (∑ i : Fin n, p i (xt i)) := by
        simpa only [Real.bajraktarevicMean_apply] using
          (Real.intervalInv_le_intervalInv_iff_of_strictAnti hf_dec
            (Real.weightedAvg_mem_image hI hf.continuousOn hxt_mem hp_nn (hDp_eq ▸ hDp_pos))
            (Real.weightedAvg_mem_image hI hf.continuousOn hxt_mem hq_nn
              (hDq_eq ▸ hDq_pos))).mp hmean_le
      rw [hNp_eq, hDp_eq, hNq_eq, hDq_eq, div_le_div_iff₀ hDq_pos hDp_pos] at havg_le
      exact nonpos_of_mul_nonpos_right (by linarith) hpS_pos
  exact ⟨δ, hδ, fun x hx_lo hx_le ↦ (hsign x hx_lo (by linarith)).1 hx_le,
    fun x hx_ge hx_hi ↦ (hsign x (by linarith) hx_hi).2 hx_ge⟩

/-- Equivalence (`List.TFAE`) of global comparison, local comparison, and weight-ratio
proportionality with monotone total weight ratio for `n`-variable generalized Bajraktarević means
(`2 ≤ n`) with the same differentiable generator `f` having nonvanishing first derivative and
positive continuous weights `p, q` on a nonempty open interval `I`. -/
theorem thm4_tfae {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ → ℝ}
    (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x) (hp_cont : ∀ i, ContinuousOn (p i) I)
    (hq_pos : ∀ i, ∀ x ∈ I, 0 < q i x) (hq_cont : ∀ i, ContinuousOn (q i) I) :
    List.TFAE
      [IsGloballySmaller I f p f q,
       IsLocallySmaller I f p f q,
       (∀ i, ∀ x ∈ I, p i x / weightSum p x = q i x / weightSum q x) ∧
         MonotoneOn (fun x ↦ weightSum q x / weightSum p x) I] := by
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  tfae_have 1 → 2 := isLocallySmaller_of_isGloballySmaller hI
  tfae_have 2 → 3 := thm4_two_imp_three hI hf hf' hn hp_pos hp_cont hq_pos hq_cont
  tfae_have 3 → 1 := by
    rintro ⟨h1NC, hmono⟩
    refine thm2_plus hI hf hf' hf hf' hn_pos hp_pos hq_pos h1NC hmono ?_
    intro x hx y hy _; dsimp only
    rw [div_self (abs_ne_zero.mpr (hf' x hx)), div_self (abs_ne_zero.mpr (hf' y hy))]
  tfae_finish

/-- Conjunction of pairwise equivalences for same-generator means (`2 ≤ n`). -/
theorem thm4_unconditional {I : Set ℝ} (hI : Real.IsOpenInterval I) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    {p q : Fin n → ℝ → ℝ} (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x)
    (hp_cont : ∀ i, ContinuousOn (p i) I) (hq_pos : ∀ i, ∀ x ∈ I, 0 < q i x)
    (hq_cont : ∀ i, ContinuousOn (q i) I) :
    (IsGloballySmaller I f p f q ↔ IsLocallySmaller I f p f q) ∧
      (IsLocallySmaller I f p f q ↔
        (∀ i, ∀ x ∈ I, p i x / weightSum p x = q i x / weightSum q x) ∧
          MonotoneOn (fun x ↦ weightSum q x / weightSum p x) I) := by
  have ht := thm4_tfae hI hf hf' hn hp_pos hp_cont hq_pos hq_cont
  exact ⟨ht.out 1 2, ht.out 2 3⟩

/-- Equivalence of global and local comparison for same-generator means (`2 ≤ n`). -/
theorem thm4_globally_iff_locally {I : Set ℝ} (hI : Real.IsOpenInterval I) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    {p q : Fin n → ℝ → ℝ} (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x)
    (hp_cont : ∀ i, ContinuousOn (p i) I) (hq_pos : ∀ i, ∀ x ∈ I, 0 < q i x)
    (hq_cont : ∀ i, ContinuousOn (q i) I) :
    IsGloballySmaller I f p f q ↔ IsLocallySmaller I f p f q :=
  (thm4_tfae hI hf hf' hn hp_pos hp_cont hq_pos hq_cont).out 1 2

/-- Equivalence of local comparison and weight-ratio proportionality with monotone total weight
ratio for same-generator means (`2 ≤ n`). -/
theorem thm4_locally_iff_weights_monotone {I : Set ℝ} (hI : Real.IsOpenInterval I) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    {p q : Fin n → ℝ → ℝ} (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x)
    (hp_cont : ∀ i, ContinuousOn (p i) I) (hq_pos : ∀ i, ∀ x ∈ I, 0 < q i x)
    (hq_cont : ∀ i, ContinuousOn (q i) I) :
    IsLocallySmaller I f p f q ↔
      (∀ i, ∀ x ∈ I, p i x / weightSum p x = q i x / weightSum q x) ∧
        MonotoneOn (fun x ↦ weightSum q x / weightSum p x) I :=
  (thm4_tfae hI hf hf' hn hp_pos hp_cont hq_pos hq_cont).out 2 3

/-- Equivalence of global comparison and weight-ratio proportionality with monotone total weight
ratio for same-generator means (`2 ≤ n`). -/
theorem thm4_globally_iff_weights_monotone {I : Set ℝ} (hI : Real.IsOpenInterval I) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    {p q : Fin n → ℝ → ℝ} (hp_pos : ∀ i, ∀ x ∈ I, 0 < p i x)
    (hp_cont : ∀ i, ContinuousOn (p i) I) (hq_pos : ∀ i, ∀ x ∈ I, 0 < q i x)
    (hq_cont : ∀ i, ContinuousOn (q i) I) :
    IsGloballySmaller I f p f q ↔
      (∀ i, ∀ x ∈ I, p i x / weightSum p x = q i x / weightSum q x) ∧
        MonotoneOn (fun x ↦ weightSum q x / weightSum p x) I :=
  (thm4_tfae hI hf hf' hn hp_pos hp_cont hq_pos hq_cont).out 1 3

/-- Counterexample showing that the `2 ≤ n` hypothesis in the same-generator characterization cannot
be weakened to `0 < n`: at `n = 1`, `I = Set.Ioo 0 1`, `f x = x`, `p _ x = x`, and `q _ _ = 1`,
`IsGloballySmaller I f p f q` holds (since unary Bajraktarević means collapse to projections),
whereas `weightSum q x / weightSum p x = 1 / x` is not monotone increasing on `I`. -/
theorem thm4_n_eq_one_counterexample :
    ¬ (∀ {I : Set ℝ} (_ : Real.IsOpenInterval I) {f : ℝ → ℝ}
      (_ : ContDiffOn ℝ 2 f I) (_ : ∀ x ∈ I, deriv f x ≠ 0)
      {n : ℕ} (_ : 0 < n) {p q : Fin n → ℝ → ℝ}
      (_ : ∀ i, ∀ x ∈ I, 0 < p i x) (_ : ∀ i, ContinuousOn (p i) I)
      (_ : ∀ i, ∀ x ∈ I, 0 < q i x) (_ : ∀ i, ContinuousOn (q i) I),
      IsGloballySmaller I f p f q →
        (∀ i, ∀ x ∈ I, p i x / weightSum p x = q i x / weightSum q x) ∧
          MonotoneOn (fun x ↦ weightSum q x / weightSum p x) I) := by
  intro hfor
  let I : Set ℝ := Set.Ioo (0 : ℝ) 1
  let f : ℝ → ℝ := fun x ↦ x
  let p : Fin 1 → ℝ → ℝ := fun _ x ↦ x
  let q : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
  have hI : Real.IsOpenInterval I := Real.isOpenInterval_Ioo zero_lt_one
  have hf : ContDiffOn ℝ 2 f I := contDiff_id.contDiffOn
  have hf' : ∀ x ∈ I, deriv f x ≠ 0 := fun x _ ↦ by simp [f]
  have hglob : IsGloballySmaller I f p f q := by
    rw [isGloballySmaller_iff, Real.globallySmallerOn_iff]
    intro x hx
    rw [genBajraktarevicMean_apply, genBajraktarevicMean_apply,
      Real.bajraktarevicMean_finOne (fun _ _ _ _ h ↦ h) p x (hx 0) (hx 0).1.ne',
      Real.bajraktarevicMean_finOne (fun _ _ _ _ h ↦ h) q x (hx 0) one_ne_zero]
  obtain ⟨_, hmono⟩ := hfor hI hf hf' zero_lt_one (fun _ _ hx ↦ hx.1) (fun _ ↦ continuousOn_id)
    (fun _ _ _ ↦ zero_lt_one) (fun _ ↦ continuousOn_const) hglob
  have hle := hmono (show (1 / 4 : ℝ) ∈ I from ⟨by norm_num, by norm_num⟩)
    (show (1 / 2 : ℝ) ∈ I from ⟨by norm_num, by norm_num⟩) (by norm_num)
  dsimp only at hle
  simp only [weightSum_apply, Fin.sum_univ_one] at hle
  norm_num at hle
end Papers.arxiv_2112_11871
