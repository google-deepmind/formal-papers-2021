module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphane Fischler, "Linear independence of
   odd zeta values using Siegel's lemma", arXiv:2109.10136 (v3), https://arxiv.org/abs/2109.10136,
   DOI: https://doi.org/10.1112/jlms.70535. Original paper copyright (c) 2026 Stéphane Fischler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2109_10136.LinearFormBounds
public import Papers.arxiv_2109_10136.MultiplicityApplication
public import Papers.arxiv_2109_10136.SiegelRowZeroCriterion

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Linear Independence and Irrationality Lower Bounds for Odd Zeta Values

This module completes the proof of the odd zeta value linear independence lower bound, the
irrationality counting corollary, and the parameter asymptotics of Section 4.6 under standard Lean
axioms (`[propext, Classical.choice, Quot.sound]`).

## Main declarations

- `Papers.arxiv_2109_10136.oddZetaSet`, `Papers.arxiv_2109_10136.oddZetaRealSet`,
  `Papers.arxiv_2109_10136.finrank_span_oddZetaSet_eq_real`:
  complex and real carriers for the `ℚ`-span of `{1, ζ(3), ζ(5), ..., ζ(s)}` and equality of
  their `ℚ`-dimensions.
- `Papers.arxiv_2109_10136.oddZetaOmega`, `Papers.arxiv_2109_10136.oddZetaAlpha`,
  `Papers.arxiv_2109_10136.oddZetaBeta`: parameter sequences for `a = 100 * m`, `h = 36 * m`.
- `Papers.arxiv_2109_10136.dim_oddZeta_ge_of_multiple_of_100`:
  lower bound `1 + 0.212 * √((136 * m) / log (136 * m)) ≤ dim_ℚ Span_ℚ(1, ζ(3), ..., ζ(136m))`
  for sufficiently large `m`.
- `Papers.arxiv_2109_10136.theorem_one_odd_zeta_real`,
  `Papers.arxiv_2109_10136.theorem_one_odd_zeta`:
  main odd-zeta lower bound `0.21 * √s / √(log s) ≤ dim_ℚ Span_ℚ(1, ζ(3), ..., ζ(s))` for all
  sufficiently large odd integers `s`.
- `Papers.arxiv_2109_10136.irratOddZetaFinset`,
  `Papers.arxiv_2109_10136.corollary_irrational_odd_zeta_count`:
  lower bound `0.21 * √s / √(log s)` on the number of irrational odd zeta values up to `s`.
- `Papers.arxiv_2109_10136.remark_two_log_alpha_beta_asymptotics`:
  asymptotic limits and numerical enclosures for `log α` and `log β` (Remark 3 in
  `siegel_arxiv_v3.tex`).

## Source correspondence

- `siegel_arxiv_v3.tex` (`arXiv:2109.10136v3`):
  - Section 1, Theorem 1 (lines 358–360) and irrationality corollary (line 366):
    `theorem_one_odd_zeta`, `theorem_one_odd_zeta_real`, `corollary_irrational_odd_zeta_count`.
  - Section 4.6 (lines 1739–1786):
    `dim_oddZeta_ge_of_multiple_of_100`.
  - Section 4.6, Remark 3 (lines 1790–1795): `remark_two_log_alpha_beta_asymptotics`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_10136

open Filter Set
open scoped Topology

/-! ### Part 1: Odd Zeta Carriers, Realness, and Irrationality Counting Set -/

section OddZetaCarriers

/-- The complex set `{1} ∪ {ζ(2k + 1) | 1 ≤ k, 2k + 1 ≤ s}` of `1` and odd zeta values up to
index `s`. -/
noncomputable def oddZetaSet (s : ℕ) : Set ℂ :=
  insert 1 ((fun k : ℕ ↦ riemannZeta (2 * (k : ℂ) + 1)) '' {k : ℕ | 1 ≤ k ∧ 2 * k + 1 ≤ s})

/-- Unfolding identity for `Papers.arxiv_2109_10136.oddZetaSet`. -/
theorem oddZetaSet_def (s : ℕ) :
    oddZetaSet s =
      insert 1 ((fun k : ℕ ↦ riemannZeta (2 * (k : ℂ) + 1)) ''
        {k : ℕ | 1 ≤ k ∧ 2 * k + 1 ≤ s}) := by rfl

/-- The real set `{1} ∪ {Re(ζ(2k + 1)) | 1 ≤ k, 2k + 1 ≤ s}` of `1` and real parts of odd
zeta values up to index `s`. -/
noncomputable def oddZetaRealSet (s : ℕ) : Set ℝ :=
  insert 1
    ((fun k : ℕ ↦ (riemannZeta (2 * (k : ℂ) + 1)).re) '' {k : ℕ | 1 ≤ k ∧ 2 * k + 1 ≤ s})

/-- Unfolding identity for `Papers.arxiv_2109_10136.oddZetaRealSet`. -/
theorem oddZetaRealSet_def (s : ℕ) :
    oddZetaRealSet s =
      insert 1 ((fun k : ℕ ↦ (riemannZeta (2 * (k : ℂ) + 1)).re) ''
        {k : ℕ | 1 ≤ k ∧ 2 * k + 1 ≤ s}) := by rfl

/-- Monotonicity of `oddZetaSet` with respect to the index bound `s`. -/
theorem oddZetaSet_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) : oddZetaSet s₁ ⊆ oddZetaSet s₂ :=
  Set.insert_subset_insert (Set.image_mono fun _ hk ↦ ⟨hk.1, hk.2.trans h⟩)

/-- Monotonicity of `oddZetaRealSet` with respect to the index bound `s`. -/
theorem oddZetaRealSet_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    oddZetaRealSet s₁ ⊆ oddZetaRealSet s₂ :=
  Set.insert_subset_insert (Set.image_mono fun _ hk ↦ ⟨hk.1, hk.2.trans h⟩)

private lemma finite_oddZetaRealSet (s : ℕ) : (oddZetaRealSet s).Finite := by
  rw [oddZetaRealSet_def]
  have hsub : {k : ℕ | 1 ≤ k ∧ 2 * k + 1 ≤ s} ⊆ {i : ℕ | i ≤ s} := fun k hk ↦ by
    have : 2 * k + 1 ≤ s := hk.2; change k ≤ s; omega
  exact ((Set.finite_le_nat s).subset hsub).image _ |>.insert 1

/-- Monotonicity of `Module.finrank ℚ (Submodule.span ℚ (oddZetaRealSet s))` in `s`. -/
theorem finrank_span_oddZetaRealSet_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    Module.finrank ℚ (Submodule.span ℚ (oddZetaRealSet s₁)) ≤
      Module.finrank ℚ (Submodule.span ℚ (oddZetaRealSet s₂)) := by
  have hfin : Module.Finite ℚ (Submodule.span ℚ (oddZetaRealSet s₂)) :=
    FiniteDimensional.span_of_finite ℚ (finite_oddZetaRealSet s₂)
  exact Submodule.finrank_mono (Submodule.span_mono (oddZetaRealSet_mono h))

private lemma riemannZeta_odd_im_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    (riemannZeta (2 * (k : ℂ) + 1)).im = 0 := by
  rw [show (2 * (k : ℂ) + 1) = ((2 * k + 1 : ℕ) : ℂ) by push_cast; rfl]
  exact riemannZeta_nat_im_eq_zero (by omega)

/-- Equality of `ℚ`-vector space dimensions spanned by `oddZetaSet s` and `oddZetaRealSet s`. -/
theorem finrank_span_oddZetaSet_eq_real (s : ℕ) :
    Module.finrank ℚ (Submodule.span ℚ (oddZetaSet s)) =
      Module.finrank ℚ (Submodule.span ℚ (oddZetaRealSet s)) := by
  let f : ℝ →ₗ[ℚ] ℂ := (Algebra.linearMap ℝ ℂ).restrictScalars ℚ
  have hf1 : f 1 = 1 := by simp [f]
  have himg : f '' oddZetaRealSet s = oddZetaSet s := by
    rw [oddZetaRealSet_def, oddZetaSet_def, Set.image_insert_eq, hf1, ← Set.image_comp]
    congr 1; exact Set.image_congr fun k hk ↦
      Complex.ext rfl (by simpa [f] using (riemannZeta_odd_im_eq_zero hk.1).symm)
  have hmap : Submodule.span ℚ (oddZetaSet s) =
      Submodule.map f (Submodule.span ℚ (oddZetaRealSet s)) := by rw [Submodule.map_span, himg]
  rw [hmap, ← (Submodule.equivMapOfInjective f Complex.ofReal_injective _).finrank_eq]

/-- The finset of indices `k ∈ {1, ..., (s - 1) / 2}` for which `Re(ζ(2k + 1))` is irrational. -/
noncomputable def irratOddZetaFinset (s : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 ((s - 1) / 2)).filter
    (fun k ↦ Irrational (riemannZeta (2 * (k : ℂ) + 1)).re)

/-- Unfolding identity for `Papers.arxiv_2109_10136.irratOddZetaFinset`. -/
theorem irratOddZetaFinset_def (s : ℕ) :
    irratOddZetaFinset s = by
      classical
      exact (Finset.Icc 1 ((s - 1) / 2)).filter
        (fun k ↦ Irrational (riemannZeta (2 * (k : ℂ) + 1)).re) := by rfl

/-- Membership characterization for `Papers.arxiv_2109_10136.irratOddZetaFinset`. -/
theorem mem_irratOddZetaFinset {s k : ℕ} :
    k ∈ irratOddZetaFinset s ↔
      1 ≤ k ∧ 2 * k + 1 ≤ s ∧ Irrational (riemannZeta (2 * (k : ℂ) + 1)).re := by
  classical
  rw [irratOddZetaFinset_def, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨hk1, _⟩, hi⟩ ↦ ⟨hk1, by omega, hi⟩, fun ⟨hk1, _, hi⟩ ↦ ⟨⟨hk1, by omega⟩, hi⟩⟩

private lemma finrank_span_oddZetaRealSet_le_one_add_card (s : ℕ) :
    Module.finrank ℚ (Submodule.span ℚ (oddZetaRealSet s)) ≤
      1 + (irratOddZetaFinset s).card := by
  classical
  let g : ℕ → ℝ := fun k ↦ (riemannZeta (2 * (k : ℂ) + 1)).re
  let F : Finset ℝ := insert 1 ((irratOddZetaFinset s).image g)
  have h1 : (1 : ℝ) ∈ Submodule.span ℚ (F : Set ℝ) :=
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self 1 _))
  have hsub : oddZetaRealSet s ⊆ Submodule.span ℚ (F : Set ℝ) := by
    intro x hx; rw [oddZetaRealSet_def] at hx
    rcases hx with rfl | ⟨k, hk, rfl⟩
    · exact h1
    · by_cases hirr : Irrational (g k)
      · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem g (mem_irratOddZetaFinset.mpr ⟨hk.1, hk.2, hirr⟩))))
      · rw [irrational_iff_ne_rational] at hirr; push Not at hirr
        rcases hirr with ⟨a, b, _, hq⟩
        have hsmul : ((a : ℚ) / (b : ℚ)) • (1 : ℝ) = g k := by
          rw [Rat.smul_def, mul_one, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
          exact hq.symm
        change g k ∈ Submodule.span ℚ (F : Set ℝ)
        rw [← hsmul]; exact Submodule.smul_mem _ _ h1
  have hfin : Module.Finite ℚ (Submodule.span ℚ (F : Set ℝ)) :=
    FiniteDimensional.span_of_finite ℚ F.finite_toSet
  have hle1 := Submodule.finrank_mono (Submodule.span_le.mpr hsub)
  have hle2 : Module.finrank ℚ (Submodule.span ℚ (F : Set ℝ)) ≤ F.card :=
    (finrank_span_le_card (R := ℚ) (F : Set ℝ)).trans_eq (by rw [Finset.toFinset_coe])
  have hc1 : F.card ≤ (irratOddZetaFinset s).card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  exact hle1.trans (hle2.trans (by omega))

end OddZetaCarriers

/-! ### Part 2: Parameter Sequences, Numerical Log Bounds, and Asymptotics -/

section AsymptoticsAndNumericalBounds

/-- Rational parameter `Ω(m) = ⌊(39 / 10) * √((100 * m) * log (100 * m))⌋` for `a = 100 * m`. -/
noncomputable def oddZetaOmega (m : ℕ) : ℚ :=
  (⌊(39 / 10 : ℝ) * Real.sqrt ((100 * m : ℝ) * Real.log (100 * m : ℝ))⌋₊ : ℚ)

/-- Unfolding identity for `Papers.arxiv_2109_10136.oddZetaOmega`. -/
theorem oddZetaOmega_def (m : ℕ) :
    oddZetaOmega m =
      (⌊(39 / 10 : ℝ) * Real.sqrt ((100 * m : ℝ) * Real.log (100 * m : ℝ))⌋₊ : ℚ) := by rfl

/-- Exponential decay base `α(m)` at `z₀ = -1` for `a = 100 * m`, `r = 39 / 10`,
`κ = 1058 / 100`, and `ω = 1158 / 100`. -/
noncomputable def oddZetaAlpha (m : ℕ) : ℝ :=
  let a := 100 * m; let Ω := oddZetaOmega m
  let χ := chiConst a (1158 / 100 : ℝ) (Ω : ℝ) (39 / 10 : ℝ)
  alphaNegOneConst a χ (39 / 10 : ℝ) (Ω : ℝ) (1058 / 100 : ℝ)

/-- Unfolding identity for `Papers.arxiv_2109_10136.oddZetaAlpha`. -/
theorem oddZetaAlpha_def (m : ℕ) :
    oddZetaAlpha m =
      alphaNegOneConst (100 * m)
        (chiConst (100 * m) (1158 / 100 : ℝ) (oddZetaOmega m : ℝ) (39 / 10 : ℝ))
        (39 / 10 : ℝ) (oddZetaOmega m : ℝ) (1058 / 100 : ℝ) := by rfl

/-- Coefficient growth base `β(m)` at `z₀ = -1`, `q = 1` for `a = 100 * m`, `r = 39 / 10`,
`κ = 1058 / 100`, and `ω = 1158 / 100`. -/
noncomputable def oddZetaBeta (m : ℕ) : ℝ :=
  let a := 100 * m; let Ω := oddZetaOmega m
  let χ := chiConst a (1158 / 100 : ℝ) (Ω : ℝ) (39 / 10 : ℝ)
  betaConst a χ (39 / 10 : ℝ) (1058 / 100 : ℝ) 1 (-1)

/-- Unfolding identity for `Papers.arxiv_2109_10136.oddZetaBeta`. -/
theorem oddZetaBeta_def (m : ℕ) :
    oddZetaBeta m =
      betaConst (100 * m)
        (chiConst (100 * m) (1158 / 100 : ℝ) (oddZetaOmega m : ℝ) (39 / 10 : ℝ))
        (39 / 10 : ℝ) (1058 / 100 : ℝ) 1 (-1) := by rfl

private lemma log_39_div_10_gt_four_thirds : (4 / 3 : ℝ) < Real.log (39 / 10) := by
  have hexp4 : Real.exp 4 < (39 / 10 : ℝ) ^ 3 := by
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have hp := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)
    linarith [h4, hp, (by norm_num : (2.7182818286 : ℝ) ^ 4 < (39 / 10 : ℝ) ^ 3)]
  have hlog := Real.log_lt_log (Real.exp_pos 4) hexp4
  rw [Real.log_exp, Real.log_pow] at hlog; linarith

private lemma log_39_div_10_tight_bounds :
    (1360961 / 1000000 : ℝ) < Real.log (39 / 10) ∧
      Real.log (39 / 10) < (1361295 / 1000000 : ℝ) := by
  have heq : Real.log (39 / 10 : ℝ) = 2 * Real.log 2 - Real.log (40 / 39) := by
    rw [show (39 / 10 : ℝ) = (2 : ℝ) ^ 2 / (40 / 39 : ℝ) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h40_ge : (1 / 40 : ℝ) ≤ Real.log (40 / 39) := by
    have hle := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 39 / 40)
    rw [show Real.log (39 / 40 : ℝ) = -Real.log (40 / 39) by
      rw [← Real.log_inv]; norm_num] at hle; linarith
  have h40_lt : Real.log (40 / 39) < (19 / 750 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 750) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
    have hnum : (40 / 39 : ℝ) < ((19 / 750 : ℝ) ^ 0 / Nat.factorial 0 +
        (19 / 750 : ℝ) ^ 1 / Nat.factorial 1) + (19 / 750 : ℝ) ^ 2 / Nat.factorial 2 := by
      norm_num [Nat.factorial]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (hnum.trans_le hsum)
  rw [heq]; exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

private lemma tendsto_mul_atTop {f g : ℕ → ℝ}
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop) :
    Tendsto (fun n ↦ f n * g n) atTop atTop := by
  rw [tendsto_atTop_atTop] at hf hg ⊢
  intro b; obtain ⟨N₁, hN₁⟩ := hf (max b 1); obtain ⟨N₂, hN₂⟩ := hg 1
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 : max b 1 ≤ f n := hN₁ n ((le_max_left _ _).trans hn)
  exact (le_max_left b 1).trans (h1.trans (le_mul_of_one_le_right
    (zero_le_one.trans ((le_max_right b 1).trans h1)) (hN₂ n ((le_max_right _ _).trans hn))))

private lemma tendsto_nat_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ ↦ c * (m : ℝ)) atTop atTop :=
  (tendsto_const_nhds (x := c)).pos_mul_atTop hc tendsto_natCast_atTop_atTop

private lemma tendsto_sqrt_log_div_id_atTop :
    Tendsto (fun x : ℝ ↦ Real.sqrt (Real.log x / x)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hlog

private lemma tendsto_log_affine_div_log {c : ℝ} (hc : 0 < c) (d : ℝ) {u : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) :
    Tendsto (fun m : ℕ ↦ Real.log (c * u m + d) / Real.log (u m)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log (c + d / x)) atTop (𝓝 (Real.log c)) := by
    have hdiv : Tendsto (fun x : ℝ ↦ d / x) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := d)).div_atTop (tendsto_id : Tendsto (fun x ↦ x) atTop atTop)
    refine (Real.continuousAt_log hc.ne').tendsto.comp ?_
    simpa only [add_zero] using (tendsto_const_nhds (x := c)).add hdiv
  have hratio : Tendsto (fun m : ℕ ↦ Real.log (c + d / u m) / Real.log (u m)) atTop (𝓝 0) :=
    (h1.comp hu).div_atTop (Real.tendsto_log_atTop.comp hu)
  have heq : (fun m : ℕ ↦ Real.log (c * u m + d) / Real.log (u m)) =ᶠ[atTop]
      fun m : ℕ ↦ 1 + Real.log (c + d / u m) / Real.log (u m) := by
    filter_upwards [hu.eventually_gt_atTop (max 1 ((|d| + 1) / c))] with m hm
    have hx1 : 1 < u m := (le_max_left _ _).trans_lt hm
    have hx0 : 0 < u m := zero_lt_one.trans hx1
    have hmul : |d| + 1 < c * u m := by
      simpa only [mul_comm] using (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hm)
    have hcx : 0 < c + d / u m := by
      have : -c < d / u m := (lt_div_iff₀ hx0).mpr (by linarith [neg_abs_le d]); linarith
    rw [show c * u m + d = u m * (c + d / u m) by field_simp [hx0.ne'],
      Real.log_mul hx0.ne' hcx.ne', add_div, div_self (Real.log_pos hx1).ne']
  simpa only [add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).add hratio).congr' heq.symm

private lemma tendsto_log_const_mul_two_add_one {K : ℝ} (hK : 0 < K) {u : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) :
    Tendsto (fun m : ℕ ↦ Real.log (K * (2 * u m + 1)) / Real.log (u m)) atTop (𝓝 1) := by
  have h0 := (tendsto_const_nhds (x := Real.log K)).div_atTop (Real.tendsto_log_atTop.comp hu)
  have h2 := tendsto_log_affine_div_log (by norm_num : (0 : ℝ) < 2) 1 hu
  have heq : (fun m : ℕ ↦ Real.log (K * (2 * u m + 1)) / Real.log (u m)) =ᶠ[atTop]
      fun m : ℕ ↦ Real.log K / Real.log (u m) + Real.log (2 * u m + 1) / Real.log (u m) := by
    filter_upwards [hu.eventually_gt_atTop 1] with m hm
    have hu0 : 0 < u m := zero_lt_one.trans hm; rw [Real.log_mul hK.ne' (by positivity), add_div]
  simpa only [zero_add] using (h0.add h2).congr' heq.symm

private lemma tendsto_sqrt_a_mul_log_a :
    Tendsto (fun m : ℕ ↦ Real.sqrt ((100 * m : ℝ) * Real.log (100 * m : ℝ))) atTop atTop := by
  have h100 := tendsto_nat_mul_atTop (by norm_num : (0 : ℝ) < 100)
  exact Real.tendsto_sqrt_atTop.comp (tendsto_mul_atTop h100 (Real.tendsto_log_atTop.comp h100))

private lemma tendsto_omega_div_sqrt :
    Tendsto (fun m : ℕ ↦
        (oddZetaOmega m : ℝ) / Real.sqrt ((100 * m : ℝ) * Real.log (100 * m : ℝ)))
      atTop (𝓝 (39 / 10 : ℝ)) := by
  let S : ℕ → ℝ := fun m ↦ Real.sqrt ((100 * m : ℝ) * Real.log (100 * m : ℝ))
  have hS : Tendsto S atTop atTop := tendsto_sqrt_a_mul_log_a
  have hlow : Tendsto (fun m : ℕ ↦ (39 / 10 : ℝ) - 1 / S m) atTop (𝓝 (39 / 10 : ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (39 / 10 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hS)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow (tendsto_const_nhds (x := (39 / 10 : ℝ)))
    ?_ ?_
  · filter_upwards [hS.eventually_gt_atTop 0] with m hmS
    rw [oddZetaOmega_def, Rat.cast_natCast]
    have hsub : (39 / 10 : ℝ) * S m - 1 < (⌊(39 / 10 : ℝ) * S m⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((39 / 10 : ℝ) * S m)]
    exact ((div_lt_div_iff_of_pos_right hmS).mpr hsub).le.trans_eq' (by field_simp [hmS.ne'])
  · filter_upwards [hS.eventually_gt_atTop 0] with m hmS
    rw [oddZetaOmega_def, Rat.cast_natCast]; dsimp only [S] at hmS ⊢
    exact (div_le_iff₀ hmS).mpr (Nat.floor_le (by positivity))

private lemma tendsto_log_chiConst_div_log :
    Tendsto (fun m : ℕ ↦
        Real.log (chiConst (100 * m) (1158 / 100 : ℝ) (oddZetaOmega m : ℝ) (39 / 10 : ℝ)) /
          Real.log (100 * m : ℝ))
      atTop (𝓝 ((7605 / 1000 : ℝ) * Real.log (39 / 10))) := by
  let a : ℕ → ℝ := fun m ↦ (100 * m : ℝ); let ωR : ℝ := 1158 / 100; let rR : ℝ := 39 / 10
  have ha : Tendsto a atTop atTop := tendsto_nat_mul_atTop (by norm_num)
  have hlog_a : Tendsto (fun m ↦ Real.log (a m)) atTop atTop := Real.tendsto_log_atTop.comp ha
  have hden : Tendsto (fun m ↦ a m / (a m - ωR)) atTop (𝓝 1) := by
    have heq : (fun m ↦ a m / (a m - ωR)) =ᶠ[atTop] fun m ↦ 1 / (1 - ωR / a m) := by
      filter_upwards [ha.eventually_gt_atTop ωR] with m hm
      field_simp [(by dsimp only [ωR] at hm; linarith : a m ≠ 0)]
    simpa only [div_one, sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := ωR)).div_atTop ha))
      (by norm_num : (1 : ℝ) - 0 ≠ 0)).congr' heq.symm
  have ht1 : Tendsto
      (fun m ↦ (ωR * Real.log 2 + 3 * ωR ^ 2) / (a m * Real.log (a m))) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := ωR * Real.log 2 + 3 * ωR ^ 2)).div_atTop
      (tendsto_mul_atTop ha hlog_a)
  have ht2 : Tendsto (fun m ↦ ωR ^ 2 * (Real.log (a m + 1) / Real.log (a m)) / a m) atTop (𝓝 0) :=
    by simpa only [mul_one] using ((tendsto_const_nhds (x := ωR ^ 2)).mul
      (by simpa only [one_mul] using tendsto_log_affine_div_log zero_lt_one 1 ha)).div_atTop ha
  have ht3 : Tendsto
      (fun m ↦ (1 / 2 : ℝ) * ((oddZetaOmega m : ℝ) ^ 2 / (a m * Real.log (a m))) * Real.log rR)
      atTop (𝓝 ((7605 / 1000 : ℝ) * Real.log rR)) := by
    have heq : (fun m ↦ (oddZetaOmega m : ℝ) ^ 2 / (a m * Real.log (a m))) =ᶠ[atTop]
        fun m ↦ ((oddZetaOmega m : ℝ) / Real.sqrt (a m * Real.log (a m))) ^ 2 := by
      filter_upwards [ha.eventually_gt_atTop 1] with m hm
      rw [div_pow, Real.sq_sqrt (mul_nonneg (zero_lt_one.trans hm).le (Real.log_pos hm).le)]
    have hlim := (((tendsto_omega_div_sqrt.pow 2).congr' heq.symm).const_mul (1 / 2)).mul_const
      (Real.log rR)
    rwa [show (1 / 2 : ℝ) * (39 / 10 : ℝ) ^ 2 * Real.log rR =
      (7605 / 1000 : ℝ) * Real.log rR by norm_num] at hlim
  have heq : (fun m ↦ Real.log (chiConst (100 * m) ωR (oddZetaOmega m : ℝ) rR) / Real.log (a m))
      =ᶠ[atTop] fun m ↦ (a m / (a m - ωR)) *
        ((ωR * Real.log 2 + 3 * ωR ^ 2) / (a m * Real.log (a m)) +
          ωR ^ 2 * (Real.log (a m + 1) / Real.log (a m)) / a m +
          (1 / 2 : ℝ) * ((oddZetaOmega m : ℝ) ^ 2 / (a m * Real.log (a m))) * Real.log rR) := by
    filter_upwards [ha.eventually_gt_atTop (max 1 ωR)] with m hm
    rw [log_chiConst, show ((100 * m : ℕ) : ℝ) = a m by dsimp only [a]; push_cast; rfl]
    field_simp [(zero_lt_one.trans ((le_max_left _ _).trans_lt hm)).ne',
      (Real.log_pos ((le_max_left _ _).trans_lt hm)).ne',
      (sub_pos.mpr ((le_max_right _ _).trans_lt hm)).ne']
  simpa only [one_mul, zero_add] using (hden.mul ((ht1.add ht2).add ht3)).congr' heq.symm

private lemma tendsto_log_oddZetaBeta_div_log_a :
    Tendsto (fun m : ℕ ↦ Real.log (oddZetaBeta m) / Real.log (100 * m : ℝ))
      atTop (𝓝 ((7605 / 1000 : ℝ) * Real.log (39 / 10) + 1058 / 100)) := by
  let a : ℕ → ℝ := fun m ↦ (100 * m : ℝ)
  have ha : Tendsto a atTop atTop := tendsto_nat_mul_atTop (by norm_num)
  have hlog_a : Tendsto (fun m ↦ Real.log (a m)) atTop atTop := Real.tendsto_log_atTop.comp ha
  have hh1 : TauCeti.house (-1 : ℂ) = 1 := by simpa using TauCeti.house_intCast (F := ℂ) (-1)
  have hh2 : TauCeti.house (1 - (-1 : ℂ)) = 2 := by
    rw [show (1 - (-1 : ℂ)) = ((2 : ℤ) : ℂ) by norm_num, TauCeti.house_intCast]; norm_num
  have hlog_beta : ∀ m : ℕ, Real.log (oddZetaBeta m) =
      Real.log (chiConst (100 * m) (1158 / 100 : ℝ) (oddZetaOmega m : ℝ) (39 / 10 : ℝ)) +
        (1058 / 100 : ℝ) * Real.log (8 * Real.exp 3 * (2 * a m + 1)) +
        ((1058 / 100 : ℝ) + (39 / 10 : ℝ) + 1) * Real.log 2 := fun m ↦ by
    rw [oddZetaBeta_def, betaConst_def, hh1, hh2, show max (1 : ℝ) (max 1 2) = 2 by norm_num,
      Nat.cast_one, one_mul, Nat.cast_mul, Nat.cast_ofNat]
    have hchi := chiConst_pos (100 * m) (1158 / 100 : ℝ) (oddZetaOmega m : ℝ) (39 / 10 : ℝ)
    have hmid : 0 < 8 * Real.exp 3 * (2 * a m + 1) := by positivity
    rw [Real.log_mul (mul_pos hchi (Real.rpow_pos_of_pos hmid _)).ne'
        (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_mul hchi.ne' (Real.rpow_pos_of_pos hmid _).ne',
      Real.log_rpow hmid, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have ht2 : Tendsto
      (fun m ↦ (1058 / 100 : ℝ) * Real.log (8 * Real.exp 3 * (2 * a m + 1)) / Real.log (a m))
      atTop (𝓝 (1058 / 100 : ℝ)) := by
    simpa only [mul_one, mul_div_assoc] using (tendsto_const_nhds (x := (1058 / 100 : ℝ))).mul
      (tendsto_log_const_mul_two_add_one (by positivity) ha)
  simpa only [add_zero] using ((tendsto_log_chiConst_div_log.add ht2).add
    ((tendsto_const_nhds (x := ((1058 / 100 : ℝ) + (39 / 10 : ℝ) + 1) * Real.log 2)).div_atTop
      hlog_a)).congr fun m ↦ by rw [hlog_beta m, add_div, add_div]

private lemma tendsto_log_oddZetaAlpha_div_sqrt_a :
    Tendsto (fun m : ℕ ↦
        Real.log (oddZetaAlpha m) / Real.sqrt ((100 * m : ℝ) * Real.log (100 * m : ℝ)))
      atTop (𝓝 (-((39 / 10 : ℝ) * Real.log (39 / 10)))) := by
  let a : ℕ → ℝ := fun m ↦ (100 * m : ℝ)
  let S : ℕ → ℝ := fun m ↦ Real.sqrt (a m * Real.log (a m))
  have ha : Tendsto a atTop atTop := tendsto_nat_mul_atTop (by norm_num)
  have hsqrt_ratio : Tendsto (fun m ↦ Real.log (a m) / S m) atTop (𝓝 0) := by
    have heq : (fun m ↦ Real.log (a m) / S m) =ᶠ[atTop]
        fun m ↦ Real.sqrt (Real.log (a m) / a m) := by
      filter_upwards [ha.eventually_gt_atTop 1] with m hm
      have ha0 : 0 < a m := zero_lt_one.trans hm; have hl0 : 0 < Real.log (a m) := Real.log_pos hm
      dsimp only [S]
      rw [Real.sqrt_div hl0.le, Real.sqrt_mul ha0.le,
        div_eq_div_iff (mul_ne_zero (Real.sqrt_pos.mpr ha0).ne' (Real.sqrt_pos.mpr hl0).ne')
          (Real.sqrt_pos.mpr ha0).ne']
      (conv_lhs => rw [← Real.mul_self_sqrt hl0.le]); ring
    exact ((tendsto_sqrt_log_div_id_atTop.comp ha).congr fun _ ↦ rfl).congr' heq.symm
  have hlog_alpha : ∀ m : ℕ, Real.log (oddZetaAlpha m) =
      Real.log (chiConst (100 * m) (1158 / 100 : ℝ) (oddZetaOmega m : ℝ) (39 / 10 : ℝ)) -
        (oddZetaOmega m : ℝ) * Real.log (39 / 10 : ℝ) +
        (1058 / 100 : ℝ) * Real.log (2 * Real.exp 4 * (2 * a m + 1)) := fun m ↦ by
    rw [oddZetaAlpha_def, alphaNegOneConst_def, Nat.cast_mul, Nat.cast_ofNat]
    have hchi := chiConst_pos (100 * m) (1158 / 100 : ℝ) (oddZetaOmega m : ℝ) (39 / 10 : ℝ)
    have hmid : 0 < 2 * Real.exp 4 * (2 * a m + 1) := by positivity
    rw [Real.log_mul (mul_pos hchi (Real.rpow_pos_of_pos (by norm_num) _)).ne'
        (Real.rpow_pos_of_pos hmid _).ne',
      Real.log_mul hchi.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_rpow (by norm_num), Real.log_rpow hmid]; ring
  have ht1 : Tendsto (fun m ↦ Real.log (chiConst (100 * m) (1158 / 100 : ℝ)
      (oddZetaOmega m : ℝ) (39 / 10 : ℝ)) / S m) atTop (𝓝 0) := by
    have heq : (fun m ↦ Real.log (chiConst (100 * m) (1158 / 100 : ℝ) (oddZetaOmega m : ℝ)
        (39 / 10 : ℝ)) / S m) =ᶠ[atTop] fun m ↦ (Real.log (chiConst (100 * m) (1158 / 100 : ℝ)
          (oddZetaOmega m : ℝ) (39 / 10 : ℝ)) / Real.log (a m)) * (Real.log (a m) / S m) := by
      filter_upwards [ha.eventually_gt_atTop 1] with m hm
      rw [div_mul_div_cancel₀ (Real.log_pos hm).ne']
    simpa only [mul_zero] using (tendsto_log_chiConst_div_log.mul hsqrt_ratio).congr' heq.symm
  have ht2 : Tendsto (fun m ↦ ((oddZetaOmega m : ℝ) * Real.log (39 / 10 : ℝ)) / S m)
      atTop (𝓝 ((39 / 10 : ℝ) * Real.log (39 / 10))) := by
    simpa only [mul_div_right_comm] using tendsto_omega_div_sqrt.mul_const (Real.log (39 / 10))
  have ht3 : Tendsto (fun m ↦ (1058 / 100 : ℝ) * Real.log (2 * Real.exp 4 * (2 * a m + 1)) / S m)
      atTop (𝓝 0) := by
    have hlog2 := tendsto_log_const_mul_two_add_one (by positivity : 0 < 2 * Real.exp 4) ha
    have heq : (fun m ↦ (1058 / 100 : ℝ) * Real.log (2 * Real.exp 4 * (2 * a m + 1)) / S m)
        =ᶠ[atTop] fun m ↦ (1058 / 100 : ℝ) * (Real.log (2 * Real.exp 4 * (2 * a m + 1)) /
          Real.log (a m)) * (Real.log (a m) / S m) := by
      filter_upwards [ha.eventually_gt_atTop 1] with m hm; field_simp [(Real.log_pos hm).ne']
    simpa only [mul_one, mul_zero] using
      (((tendsto_const_nhds (x := (1058 / 100 : ℝ))).mul hlog2).mul hsqrt_ratio).congr' heq.symm
  simpa only [zero_sub, add_zero] using ((ht1.sub ht2).add ht3).congr fun m ↦ by
    rw [hlog_alpha m, add_div, sub_div]

/-- Asymptotic limits and sharp numerical enclosures for `log (oddZetaAlpha m)` and
`log (oddZetaBeta m)` with `s(m) = 136 * m`. -/
theorem remark_two_log_alpha_beta_asymptotics :
    let cα : ℝ := -((39 / 10 : ℝ) * Real.log (39 / 10) / Real.sqrt (136 / 100))
    let cβ : ℝ := (7605 / 1000 : ℝ) * Real.log (39 / 10) + 1058 / 100
    Tendsto
        (fun m : ℕ ↦
          Real.log (oddZetaAlpha m) / Real.sqrt ((136 * m : ℝ) * Real.log (136 * m : ℝ)))
        atTop (𝓝 cα) ∧
      Tendsto (fun m : ℕ ↦ Real.log (oddZetaBeta m) / Real.log (136 * m : ℝ)) atTop (𝓝 cβ) ∧
      (-456 / 100 : ℝ) < cα ∧ cα < (-455 / 100 : ℝ) ∧
      (2093 / 100 : ℝ) < cβ ∧ cβ < (2094 / 100 : ℝ) := by
  let a : ℕ → ℝ := fun m ↦ (100 * m : ℝ); let s : ℕ → ℝ := fun m ↦ (136 * m : ℝ)
  let Sa : ℕ → ℝ := fun m ↦ Real.sqrt (a m * Real.log (a m))
  let Ss : ℕ → ℝ := fun m ↦ Real.sqrt (s m * Real.log (s m))
  have ha : Tendsto a atTop atTop := tendsto_nat_mul_atTop (by norm_num)
  have hlog_ratio : Tendsto (fun m ↦ Real.log (a m) / Real.log (s m)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun m ↦ Real.log (s m) / Real.log (a m)) atTop (𝓝 1) := by
      simpa only [add_zero, zero_mul] using
        tendsto_log_affine_div_log (by norm_num : (0 : ℝ) < 136 / 100) 0 ha
          |>.congr fun m ↦ by congr 2; dsimp only [a, s]; ring
    simpa only [inv_one] using (hinv.inv₀ one_ne_zero).congr
      fun m ↦ inv_div (Real.log (s m)) (Real.log (a m))
  have hsqrt_ratio : Tendsto (fun m ↦ Sa m / Ss m) atTop (𝓝 (1 / Real.sqrt (136 / 100))) := by
    have hlim : Tendsto (fun m ↦ Real.sqrt ((100 / 136 : ℝ) * (Real.log (a m) / Real.log (s m))))
        atTop (𝓝 (1 / Real.sqrt (136 / 100))) := by
      have h0 := (Real.continuous_sqrt.tendsto _).comp (hlog_ratio.const_mul (100 / 136 : ℝ))
      simpa only [mul_one, Function.comp_def, show Real.sqrt (100 / 136 : ℝ) =
        1 / Real.sqrt (136 / 100) by
          rw [show (100 / 136 : ℝ) = 1 / (136 / 100) by norm_num, Real.sqrt_div zero_le_one,
            Real.sqrt_one]] using h0
    have heq : (fun m ↦ Sa m / Ss m) =ᶠ[atTop]
        fun m ↦ Real.sqrt ((100 / 136 : ℝ) * (Real.log (a m) / Real.log (s m))) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
      dsimp only [Sa, Ss, a, s]
      rw [← Real.sqrt_div (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))]
      congr 1; field_simp [(by linarith : (0 : ℝ) < 100 * m).ne',
        (by linarith : (0 : ℝ) < 136 * m).ne',
        (Real.log_pos (by linarith : (1 : ℝ) < 136 * m)).ne']
    exact hlim.congr' heq.symm
  have halpha_lim : Tendsto (fun m ↦ Real.log (oddZetaAlpha m) / Ss m)
      atTop (𝓝 (-((39 / 10 : ℝ) * Real.log (39 / 10) / Real.sqrt (136 / 100)))) := by
    have heq : (fun m ↦ Real.log (oddZetaAlpha m) / Ss m) =ᶠ[atTop]
        fun m ↦ (Real.log (oddZetaAlpha m) / Sa m) * (Sa m / Ss m) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rw [div_mul_div_cancel₀
        (Real.sqrt_pos.mpr (mul_pos (by linarith) (Real.log_pos (by linarith)))).ne']
    have hmul := tendsto_log_oddZetaAlpha_div_sqrt_a.mul hsqrt_ratio
    rw [show -((39 / 10 : ℝ) * Real.log (39 / 10)) * (1 / Real.sqrt (136 / 100)) =
      -((39 / 10 : ℝ) * Real.log (39 / 10) / Real.sqrt (136 / 100)) by ring] at hmul
    exact hmul.congr' heq.symm
  have hbeta_lim : Tendsto (fun m ↦ Real.log (oddZetaBeta m) / Real.log (s m))
      atTop (𝓝 ((7605 / 1000 : ℝ) * Real.log (39 / 10) + 1058 / 100)) := by
    have heq : (fun m ↦ Real.log (oddZetaBeta m) / Real.log (s m)) =ᶠ[atTop] fun m ↦
        (Real.log (oddZetaBeta m) / Real.log (a m)) * (Real.log (a m) / Real.log (s m)) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rw [div_mul_div_cancel₀ (Real.log_pos (by linarith : (1 : ℝ) < 100 * m)).ne']
    simpa only [mul_one] using (tendsto_log_oddZetaBeta_div_log_a.mul hlog_ratio).congr' heq.symm
  obtain ⟨hL_gt, hL_lt⟩ := log_39_div_10_tight_bounds
  have hsq_pos : 0 < Real.sqrt (136 / 100 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsq_sq : Real.sqrt (136 / 100 : ℝ) ^ 2 = 136 / 100 := Real.sq_sqrt (by norm_num)
  have hcα_lt :
      -((39 / 10 : ℝ) * Real.log (39 / 10) / Real.sqrt (136 / 100)) < (-455 / 100 : ℝ) := by
    linarith [(lt_div_iff₀ hsq_pos).mpr (by nlinarith [hsq_pos, hsq_sq, hL_gt] :
      (455 / 100 : ℝ) * Real.sqrt (136 / 100) < (39 / 10 : ℝ) * Real.log (39 / 10))]
  have hcα_gt :
      (-456 / 100 : ℝ) < -((39 / 10 : ℝ) * Real.log (39 / 10) / Real.sqrt (136 / 100)) := by
    linarith [(div_lt_iff₀ hsq_pos).mpr (by nlinarith [hsq_pos, hsq_sq, hL_lt, hL_gt] :
      (39 / 10 : ℝ) * Real.log (39 / 10) < (456 / 100 : ℝ) * Real.sqrt (136 / 100))]
  exact ⟨halpha_lim, hbeta_lim, hcα_gt, hcα_lt, by linarith, by linarith⟩

end AsymptoticsAndNumericalBounds

/-! ### Part 3: Lower Bound for Multiples of 100 -/

section FixedMultipleOf100

private lemma mul_natCast_den_eq_one_of_dvd (q : ℚ) {m : ℕ} (hdvd : q.den ∣ m) :
    (q * (m : ℚ)).den = 1 := by
  rcases hdvd with ⟨k, rfl⟩
  rw [show q * ((q.den * k : ℕ) : ℚ) = ((q.num * (k : ℤ) : ℤ) : ℚ) by
    rw [Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]]
  rfl

private lemma polyQ_eq_evalShiftedQ (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ) (k i : ℕ)
    (z : ℂ) : polyQ a h n rn p α₀ α₁ c k i z = evalShiftedQ a h n rn p α₀ α₁ c k i z := by
  rw [polyQ_def, evalShiftedQ_def,
    show shiftedCoeff a n rn p c = multShiftedCoeff a n rn p c from by
      funext i' j'; rw [shiftedCoeff_def, multShiftedCoeff_def]]

private lemma polylogSym_neg_one_im_eq_zero (m : ℕ) : (polylogSym m (-1)).im = 0 := by
  rcases Nat.even_or_odd m with hm | hm
  · rw [polylogSym_neg_one_even hm, Complex.zero_im]
  · by_cases hm1 : m = 1
    · subst hm1; rw [polylogSym_neg_one_one]
      simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
        Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, mul_zero]; ring
    · have hm3 : 3 ≤ m := by obtain ⟨k, rfl⟩ := hm; omega
      rw [polylogSym_neg_one_odd hm3 hm]
      have hzeta : ((riemannZeta (m : ℂ)).re : ℂ) = riemannZeta (m : ℂ) :=
        Complex.ext rfl (by simpa using (riemannZeta_nat_im_eq_zero (by omega)).symm)
      have hpow : (2 : ℂ) ^ (1 - (m : ℂ)) = (((2 : ℝ) ^ (1 - (m : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_ofNat 2, Complex.ofReal_cpow (by norm_num)]; push_cast; rfl
      rw [← hzeta, hpow]; norm_cast

private lemma polylogSym_neg_one_mem_span (a h : ℕ) :
    ∀ i : Fin (a + h + 1),
      (if i.val = 0 then (1 : ℝ) else (polylogSym i.val (-1)).re) ∈
        Submodule.span ℚ (insert (Real.log 2) (oddZetaRealSet (a + h))) := by
  intro i
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert 1 _))
  · simp only [hi0, ↓reduceIte]
    rcases Nat.even_or_odd i.val with hev | hodd
    · rw [polylogSym_neg_one_even hev, Complex.zero_re]; exact Submodule.zero_mem _
    · by_cases hi1 : i.val = 1
      · rw [hi1, polylogSym_neg_one_one]
        have hre : (-(2 : ℂ) * (Real.log 2 : ℂ)).re = (-2 : ℚ) • Real.log 2 := by
          rw [Rat.smul_def, Rat.cast_neg, Rat.cast_ofNat, Complex.mul_re, Complex.neg_re,
            Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
            Complex.ofReal_im]; ring
        rw [hre]; exact Submodule.smul_mem _ (-2 : ℚ) (Submodule.subset_span (Set.mem_insert _ _))
      · obtain ⟨k, hk_eq⟩ := hodd
        have ⟨hk1, hki⟩ : 1 ≤ k ∧ 2 * k + 1 ≤ a + h := ⟨by omega, by omega⟩
        rw [polylogSym_neg_one_odd (by omega) ⟨k, hk_eq⟩]
        let q : ℚ := -2 * (1 - (2 : ℚ) ^ (-(2 * k : ℤ)))
        have hpowC : (2 : ℂ) ^ (1 - (i.val : ℂ)) = (((2 : ℚ) ^ (-(2 * k : ℤ)) : ℚ) : ℂ) := by
          rw [show (1 - (i.val : ℂ)) = ((-(2 * k : ℤ) : ℤ) : ℂ) by
            push_cast; rw [hk_eq]; push_cast; ring, Complex.cpow_intCast]; push_cast; rfl
        have hval_eq :
            (-2 * (1 - (2 : ℂ) ^ (1 - (i.val : ℂ))) * riemannZeta (i.val : ℂ)).re =
              q • (riemannZeta (2 * (k : ℂ) + 1)).re := by
          rw [hpowC]
          have hcast : ((q : ℝ) : ℂ) = -2 * (1 - (((2 : ℚ) ^ (-(2 * k : ℤ)) : ℚ) : ℂ)) := by
            simp only [q]; push_cast; rfl
          have hkC : (i.val : ℂ) = 2 * (k : ℂ) + 1 := by rw [hk_eq]; push_cast; ring
          rw [← hcast, hkC, Complex.re_ofReal_mul, Rat.smul_def]
        rw [hval_eq]
        refine Submodule.smul_mem _ q (Submodule.subset_span (Set.mem_insert_of_mem _ ?_))
        rw [oddZetaRealSet_def]; exact Set.mem_insert_of_mem _ ⟨k, ⟨hk1, hki⟩, rfl⟩

private lemma finrank_span_theta_le (a h : ℕ) :
    let θ : Fin (a + h + 1) → ℝ := fun i ↦ if i.val = 0 then 1 else (polylogSym i.val (-1)).re
    Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) ≤
      1 + Module.finrank ℚ (Submodule.span ℚ (oddZetaRealSet (a + h))) := by
  intro θ
  let L : Submodule ℚ ℝ := Submodule.span ℚ ({Real.log 2} : Set ℝ)
  let W : Submodule ℚ ℝ := Submodule.span ℚ (oddZetaRealSet (a + h))
  have hsup_eq : L ⊔ W = Submodule.span ℚ (insert (Real.log 2) (oddZetaRealSet (a + h))) :=
    (Submodule.span_insert (Real.log 2) (oddZetaRealSet (a + h))).symm
  have hsub : Submodule.span ℚ (Set.range θ) ≤ L ⊔ W := by
    rw [hsup_eq, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact polylogSym_neg_one_mem_span a h i
  have hfinL : Module.Finite ℚ L := FiniteDimensional.span_of_finite ℚ (Set.finite_singleton _)
  have hfinW : Module.Finite ℚ W := FiniteDimensional.span_of_finite ℚ (finite_oddZetaRealSet _)
  have hfin_sup : Module.Finite ℚ ↥(L ⊔ W) := by
    rw [hsup_eq]; exact FiniteDimensional.span_of_finite ℚ ((finite_oddZetaRealSet _).insert _)
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq L W
  have hle := Submodule.finrank_mono hsub
  have hL1 : Module.finrank ℚ L ≤ 1 :=
    (finrank_span_le_card (R := ℚ) ({Real.log 2} : Set ℝ)).trans_eq (by simp)
  dsimp only [W] at hadd hle; omega

private lemma fixed_m_oddZeta_lower_bound {m : ℕ} (hm1 : 1 ≤ m)
    (hωΩ : (1158 / 100 : ℚ) ≤ oddZetaOmega m) (hΩa : oddZetaOmega m < 100 * m)
    (hα1 : oddZetaAlpha m < 1) :
    1 - Real.log (oddZetaAlpha m) / Real.log (oddZetaBeta m) ≤
      1 + (Module.finrank ℚ (Submodule.span ℚ (oddZetaRealSet (136 * m))) : ℝ) := by
  let a : ℕ := 100 * m; let h : ℕ := 36 * m
  have ⟨ha1, hha, hah⟩ : 1 ≤ a ∧ h ≤ a ∧ a + h = 136 * m := ⟨by omega, by omega, by omega⟩
  let r : ℚ := 39 / 10; let κ : ℚ := 1058 / 100; let ω : ℚ := 1158 / 100
  let Ω : ℚ := oddZetaOmega m; let χ : ℝ := chiConst a (ω : ℝ) (Ω : ℝ) (r : ℝ)
  have hχ_eq : χ = chiConst (100 * m) (1158 / 100 : ℝ) (oddZetaOmega m : ℝ) (39 / 10 : ℝ) := by
    dsimp only [χ, a, Ω, ω, r]; push_cast; rfl
  have hα_eq : oddZetaAlpha m = alphaNegOneConst a χ (r : ℝ) (Ω : ℝ) (κ : ℝ) := by
    rw [oddZetaAlpha_def, hχ_eq]; dsimp only [r, κ]; push_cast; rfl
  have hβ_eq : oddZetaBeta m = betaConst a χ (r : ℝ) (κ : ℝ) 1 (-1) := by
    rw [oddZetaBeta_def, hχ_eq]; dsimp only [r, κ]; push_cast; rfl
  have hΩa' : Ω < (a : ℚ) := by dsimp only [Ω, a]; push_cast; exact hΩa
  have ⟨hr1, hω1⟩ : 1 ≤ r ∧ 1 ≤ ω := ⟨by norm_num [r], by norm_num [ω]⟩
  have ⟨hωΩ_R, hΩa_R⟩ : (ω : ℝ) ≤ Ω ∧ (Ω : ℝ) < a :=
    ⟨by exact_mod_cast hωΩ, by exact_mod_cast hΩa'⟩
  have hχ1 : 1 < χ := one_lt_chiConst (by norm_num [ω]) (hωΩ_R.trans_lt hΩa_R) (by norm_num [r])
  have hα_pos : 0 < oddZetaAlpha m :=
    hα_eq ▸ alphaNegOneConst_pos a (zero_lt_one.trans hχ1) (by norm_num [r]) _ _
  have hβ1 : 1 < oddZetaBeta m :=
    hβ_eq ▸ one_lt_betaConst a hχ1.le (by norm_num [κ]) (by norm_num [κ, r]) (le_rfl : 1 ≤ 1) (-1)
  let Nset : Set ℕ := {n : ℕ | IsAdmissibleStep ω Ω r n ∧ (κ * (n : ℚ)).den = 1}
  let FN : Filter ℕ := Filter.atTop ⊓ Filter.principal Nset
  have hNinf : Nset.Infinite := by
    rw [Set.infinite_iff_exists_gt]; intro N
    let D : ℕ := Nat.lcm (Nat.lcm (Nat.lcm r.den ω.den) Ω.den) κ.den
    have hD_pos : 0 < D :=
      Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos r.den_pos ω.den_pos) Ω.den_pos) κ.den_pos
    refine ⟨D * (N + 1), ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨q, hq⟩ := (Nat.dvd_lcm_left (Nat.lcm (Nat.lcm r.den ω.den) Ω.den) κ.den : _ ∣ D)
      dsimp only [D]; rw [hq, mul_assoc]; exact isAdmissibleStep_lcm_mul ω Ω r (q * (N + 1))
    · exact mul_natCast_den_eq_one_of_dvd κ
        ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_mul_right D (N + 1)))
    · exact (by omega : N < 1 * (N + 1)).trans_le (Nat.mul_le_mul_right (N + 1) hD_pos)
  let I : ℕ → Type := fun n ↦ Fin (h + 1) × Fin (ratScaleNat κ n + 1)
  let c : ℕ → ℕ → ℕ → ℤ := siegelCoeff a ω Ω r
  let L : ∀ n, I n → Fin (a + h + 1) → ℤ := fun n u i ↦
    if 2 * ratScaleNat r n + 2 ≤ u.2.val then
      ellIntCoeff a h n (ratScaleNat r n) u.1.val 1 1 (c n) u.2.val i.val
    else 0
  let θ : Fin (a + h + 1) → ℝ := fun i ↦ if i.val = 0 then 1 else (polylogSym i.val (-1)).re
  have hθ0 : θ 0 ≠ 0 := by simp [θ]
  have hκr : 2 * r < κ := by norm_num [κ, r]
  let gap : ℚ := ((h : ℚ) + 1) * (κ - 2 * r) + ω - (a : ℚ)
  have hgap : 0 < gap := sub_pos.mpr (by dsimp only [a, h, κ, r, ω]; push_cast; linarith)
  let C : ℕ := (h + 1) + 1 + 3 * ((a + h + 1) * (a + h) / 2)
  obtain ⟨K, hK⟩ := exists_nat_gt ((C : ℚ) / gap)
  have hK_lt : (C : ℚ) < gap * (K : ℚ) := by rw [mul_comm]; exact (div_lt_iff₀ hgap).mp hK
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 : ℚ) / (κ - 2 * r))
  have hN₁_lt : (2 : ℚ) < (κ - 2 * r) * (N₁ : ℚ) := by
    rw [mul_comm]; exact (div_lt_iff₀ (sub_pos.mpr hκr)).mp hN₁
  let N₀ : ℕ := max (max 1 N₁) K
  have hmem : ∀ᶠ n in FN, n ∈ Nset := Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have hcol0 : ∀ᶠ n in FN, ∀ x : Fin (a + h + 1) → ℂ,
      (∀ u : I n, ∑ i : Fin (a + h + 1), (L n u i : ℂ) * x i = 0) → x 0 = 0 := by
    filter_upwards [Filter.mem_inf_of_left (Filter.eventually_ge_atTop N₀), hmem] with
      n hnN ⟨hadm, hdenκ⟩ x hx
    by_contra hx0
    let rn := ratScaleNat r n
    have hrn_q : (rn : ℚ) = r * (n : ℚ) :=
      cast_ratScaleNat_rat (by norm_num [r]) (isAdmissibleStep_iff.mp hadm).1
    have hκn_q : (ratScaleNat κ n : ℚ) = κ * (n : ℚ) :=
      cast_ratScaleNat_rat (by norm_num [κ]) hdenκ
    have hωn_q : (ratScaleNat ω n : ℚ) = ω * (n : ℚ) :=
      cast_ratScaleNat_rat (by norm_num [ω]) (isAdmissibleStep_iff.mp hadm).2.1
    have hn_rn : n ≤ rn := Nat.cast_le (α := ℚ).mp <| by
      rw [hrn_q]; exact le_mul_of_one_le_left (Nat.cast_nonneg n) hr1
    have hk_κ : 2 * rn + 2 ≤ ratScaleNat κ n := by
      have hnN₁ : (N₁ : ℚ) ≤ (n : ℚ) :=
        Nat.cast_le.mpr ((le_max_right 1 N₁).trans ((le_max_left _ K).trans hnN))
      have : (2 : ℚ) < (κ - 2 * r) * (n : ℚ) :=
        hN₁_lt.trans_le (mul_le_mul_of_nonneg_left hnN₁ (sub_pos.mpr hκr).le)
      exact Nat.cast_le (α := ℚ).mp <| by push_cast; rw [hrn_q, hκn_q]; linarith
    have hmult : (h + 1) * (2 * rn) + a * n + 1 + 3 * ((a + h + 1) * (a + h) / 2) <
        (h + 1) * ratScaleNat κ n + ratScaleNat ω n := by
      have hnK : (K : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr ((le_max_right _ K).trans hnN)
      have hKn : (C : ℚ) < gap * (n : ℚ) := hK_lt.trans_le (mul_le_mul_of_nonneg_left hnK hgap.le)
      exact Nat.cast_lt (α := ℚ).mp <| by
        push_cast; rw [hrn_q, hκn_q, hωn_q]; dsimp only [C, gap] at hKn; push_cast at hKn
        linarith
    have hc := siegelCoeff_not_all_zero hω1 hωΩ hΩa' hr1 hadm
    have hlaur := siegelCoeff_laurentCoeff_eq_zero hω1 hωΩ hΩa' hr1 hadm
    let b := maxActiveRow a n (c n); have hba : b ≤ a := maxActiveRow_le a n (c n)
    let xVec : Fin (b + h + 1) → ℂ := fun i ↦ x ⟨i.val, by omega⟩
    obtain ⟨p, hp, k, hk, hne⟩ := exists_nonzero_shiftedQ_form_of_ne_zero
      (rn := rn) (δ_deg := 2 * rn) (α₀ := 1) (α₁ := 1) (z₀ := -1) one_ne_zero (by norm_num)
      (by norm_num) (by omega) hk_κ le_rfl (by omega) hmult hc hlaur xVec hx0
    rw [Finset.mem_Icc] at hp hk; dsimp only [rn] at hk
    let u : I n := (⟨p, by omega⟩, ⟨k, by omega⟩); have hxu := hx u
    let sSub : Finset (Fin (a + h + 1)) :=
      Finset.univ.map ⟨fun i : Fin (b + h + 1) ↦ ⟨i.val, by omega⟩,
        fun _ _ hij ↦ Fin.ext (Fin.mk.inj hij)⟩
    have hsub_eq : ∑ i : Fin (a + h + 1), (L n u i : ℂ) * x i =
        ∑ i ∈ sSub, (L n u i : ℂ) * x i := by
      symm; refine Finset.sum_subset (Finset.subset_univ sSub) fun i _ hnot ↦ ?_
      have hi_gt : b + h < i.val := by
        by_contra hle; push Not at hle
        exact hnot (Finset.mem_map.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hzero : L n u i = 0 := by
        dsimp only [L]; split_ifs
        · exact ellIntCoeff_eq_zero_of_gt_add a h b n (ratScaleNat r n) u.1.val 1 1 (c n)
            (fun _ hb hi_le _ hj_le ↦ coeff_eq_zero_of_maxActiveRow_lt hb hi_le hj_le)
            u.2.val (by change b + p < i.val; omega)
        · rfl
      rw [hzero, Int.cast_zero, zero_mul]
    rw [hsub_eq, Finset.sum_map] at hxu
    let S : ℂ := (-2 : ℂ) ^ (k - 1) *
      ((deltaDenom (a + h) (rn + n) k : ℂ) / ((k - 1).factorial : ℂ))
    have hS_ne : S ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num))
      (div_ne_zero (Nat.cast_ne_zero.mpr (deltaDenom_pos _ _ _).ne')
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    have hxu_eq : (∑ i : Fin (b + h + 1), (L n u ⟨i.val, by omega⟩ : ℂ) * x ⟨i.val, by omega⟩) =
        S * ∑ i : Fin (b + h + 1), evalShiftedQ a h n rn p 1 1 (c n) k i.val (-1) * xVec i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [L, u, S]
      simp only [hk.1, ↓reduceIte, cast_ellIntCoeff, ellCoeff_one_neg_one, polyQ_eq_evalShiftedQ]
      ring
    change (∑ i : Fin (b + h + 1),
      (L n u ⟨i.val, by omega⟩ : ℂ) * x ⟨i.val, by omega⟩) = 0 at hxu
    rw [hxu_eq] at hxu; exact hne ((mul_eq_zero.mp hxu).resolve_left hS_ne)
  have hfilter_le : FN ≤ Filter.atTop ⊓ Filter.principal {n : ℕ | IsAdmissibleStep ω Ω r n} :=
    inf_le_inf_left _ (Filter.principal_mono.mpr fun _ hn ↦ hn.1)
  have h_c_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in FN,
      ∀ i₀ ∈ Finset.Icc 1 a, ∀ j₀ ∈ Finset.range (n + 1),
        |(c n i₀ j₀ : ℝ)| ≤ χ ^ ((1 + ε') * (n : ℝ)) := fun ε' hε' ↦
    (siegelCoeff_abs_eventually_le hω1 hωΩ hΩa' hr1 hε').filter_mono hfilter_le
  have h_A_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in FN,
      ∀ d < ratScaleNat Ω n, |(laurentCoeff a n (c n) d : ℝ)| ≤
        (r : ℝ) ^ ((d : ℤ) - (ratScaleNat Ω n : ℤ)) * (n : ℝ) ^ d * (d : ℝ) ^ a *
          χ ^ ((1 + ε') * (n : ℝ)) := fun ε' hε' ↦
    (siegelCoeff_laurentCoeff_eventually_le hω1 hωΩ hΩa' hr1 hε').filter_mono hfilter_le
  have hrn : ∀ n ∈ Nset, (ratScaleNat r n : ℝ) = (r : ℝ) * (n : ℝ) := fun n hn ↦
    cast_ratScaleNat_real (by norm_num [r]) (isAdmissibleStep_iff.mp hn.1).1
  have hωn : ∀ n ∈ Nset, (ratScaleNat ω n : ℝ) = (ω : ℝ) * (n : ℝ) := fun n hn ↦
    cast_ratScaleNat_real (by norm_num [ω]) (isAdmissibleStep_iff.mp hn.1).2.1
  have hΩn : ∀ n ∈ Nset, (ratScaleNat Ω n : ℝ) = (Ω : ℝ) * (n : ℝ) := fun n hn ↦
    cast_ratScaleNat_real (by linarith [(by norm_num [ω] : (0 : ℝ) ≤ ω), hωΩ_R])
      (isAdmissibleStep_iff.mp hn.1).2.2
  have hhouse : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in FN,
      ∀ u : I n, ∀ i : Fin (a + h + 1), |(L n u i : ℝ)| ≤ (oddZetaBeta m) ^ ((1 + ε) * n) := by
    intro ε hε
    have h_ell := abs_ellIntCoeff_eventually_le ha1 hha (α₀ := 1) (α₁ := 1) (r := (r : ℝ))
      (κ := (κ : ℝ)) (by norm_num) hχ1.le (by norm_num [r]) (by norm_num [κ, r]) hrn h_c_bound
      ε hε
    filter_upwards [h_ell, hmem] with n hn_ell hnN u i
    dsimp only [L]; split_ifs with hu2
    · have hk_κ : (u.2.val : ℝ) ≤ (κ : ℝ) * (n : ℝ) := by
        rw [← cast_ratScaleNat_real (by norm_num [κ]) hnN.2]
        exact_mod_cast Nat.lt_succ_iff.mp u.2.isLt
      exact (hn_ell u.1.val (Nat.lt_succ_iff.mp u.1.isLt) i.val (Nat.lt_succ_iff.mp i.isLt)
        u.2.val (by omega) hk_κ).trans_eq (congrArg (· ^ ((1 + ε) * n)) hβ_eq.symm)
    · rw [Int.cast_zero, abs_zero]; exact (Real.rpow_pos_of_pos (zero_lt_one.trans hβ1) _).le
  have hform : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in FN,
      ∀ u : I n, |∑ i : Fin (a + h + 1), (L n u i : ℝ) * θ i| ≤
        (oddZetaAlpha m) ^ ((1 - ε) * n) := by
    intro ε hε
    have h_neg1 := neg_one_linear_form_eventually_le ha1 hha (r := (r : ℝ)) (κ := (κ : ℝ))
      (ω := (ω : ℝ)) (Ω := (Ω : ℝ)) hχ1.le (by norm_num [r]) (by norm_num [κ, r])
      (by norm_num [κ, ω]) hωΩ_R hΩa_R (hα_eq ▸ hα1) hrn hωn hΩn
      (fun n hn ↦ siegelCoeff_laurentCoeff_eq_zero hω1 hωΩ hΩa' hr1 hn.1) h_c_bound h_A_bound ε hε
    filter_upwards [h_neg1, hmem] with n hn_neg1 hnN u
    dsimp only [L]; by_cases hu2 : 2 * ratScaleNat r n + 2 ≤ u.2.val
    · simp only [hu2, ↓reduceIte]; let rn := ratScaleNat r n
      have hk_κ : (u.2.val : ℝ) ≤ (κ : ℝ) * (n : ℝ) := by
        rw [← cast_ratScaleNat_real (by norm_num [κ]) hnN.2]
        exact_mod_cast Nat.lt_succ_iff.mp u.2.isLt
      have hn_rn : n ≤ rn := Nat.cast_le.mp <| by
        rw [hrn n hnN]; nlinarith [Nat.cast_nonneg (α := ℝ) n, (by norm_num [r] : (1 : ℝ) ≤ r)]
      have hcomplex_eq :
          ((∑ i : Fin (a + h + 1),
              (ellIntCoeff a h n rn u.1.val 1 1 (c n) u.2.val i.val : ℝ) * θ i : ℝ) : ℂ) =
            (ellIntCoeff a h n rn u.1.val 1 1 (c n) u.2.val 0 : ℂ) +
              ∑ i ∈ Finset.Icc 1 (a + h),
                (ellIntCoeff a h n rn u.1.val 1 1 (c n) u.2.val i : ℂ) *
                  ((1 - (-1 : ℂ) ^ i) * TauCeti.Polylog.polylog (i : ℤ) (-1)) := by
        push_cast; rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, ↓reduceIte, θ, Complex.ofReal_one, mul_one]; congr 1
        refine Finset.sum_bij (fun (i : Fin (a + h)) _ ↦ i.val + 1)
          (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
          (fun m hm ↦ ⟨⟨m - 1, by rw [Finset.mem_Icc] at hm; omega⟩, Finset.mem_univ _,
            by dsimp only; rw [Finset.mem_Icc] at hm; omega⟩) fun i _ ↦ ?_
        simp only [Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte]
        have hre_eq : ((polylogSym (i.val + 1) (-1)).re : ℂ) = polylogSym (i.val + 1) (-1) :=
          Complex.ext rfl (by simpa using (polylogSym_neg_one_im_eq_zero (i.val + 1)).symm)
        rw [hre_eq, polylogSym_def, show (-1 : ℂ)⁻¹ = -1 by norm_num]; ring
      have hnorm : |∑ i : Fin (a + h + 1),
          (ellIntCoeff a h n rn u.1.val 1 1 (c n) u.2.val i.val : ℝ) * θ i| =
          ‖(-2 : ℂ) ^ (u.2.val - 1) *
            ((deltaDenom (a + h) (rn + n) u.2.val : ℂ) / ((u.2.val - 1).factorial : ℂ)) *
            iteratedDeriv (u.2.val - 1) (seriesSymClosed a n rn u.1.val (c n)) (-1)‖ := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, hcomplex_eq,
          ← linear_form_neg_one_eq a h n rn u.1.val (c n) hn_rn (Nat.lt_succ_iff.mp u.1.isLt) hu2]
      rw [hnorm]
      exact (hn_neg1 u.1.val (Nat.lt_succ_iff.mp u.1.isLt) u.2.val hu2 hk_κ).trans_eq
        (congrArg (· ^ ((1 - ε) * n)) hα_eq.symm)
    · simp only [hu2, ↓reduceIte, Int.cast_zero, zero_mul, Finset.sum_const_zero, abs_zero]
      exact (Real.rpow_pos_of_pos hα_pos _).le
  have hfin_le : Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) ≤
      1 + Module.finrank ℚ (Submodule.span ℚ (oddZetaRealSet (a + h))) :=
    finrank_span_theta_le a h
  exact (siegel_linear_independence_criterion_of_row_zero_indep_rat hθ0 hα_pos hα1 hβ1
    hNinf hcol0 hhouse hform).trans (by rw [← hah]; exact_mod_cast hfin_le)

/-- Linear-independence dimension lower bound for `s = 136 * m` with `m` sufficiently large. -/
theorem dim_oddZeta_ge_of_multiple_of_100 :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      1 + (212 / 1000 : ℝ) * Real.sqrt ((136 * m : ℝ) / Real.log (136 * m : ℝ)) ≤
        (Module.finrank ℚ (Submodule.span ℚ (oddZetaRealSet (136 * m))) : ℝ) := by
  let a : ℕ → ℝ := fun m ↦ (100 * m : ℝ); let s : ℕ → ℝ := fun m ↦ (136 * m : ℝ)
  let Q : ℕ → ℝ := fun m ↦ Real.sqrt (s m / Real.log (s m))
  have ha : Tendsto a atTop atTop := tendsto_nat_mul_atTop (by norm_num)
  have hωΩ : ∀ᶠ m : ℕ in atTop, (1158 / 100 : ℚ) ≤ oddZetaOmega m := by
    filter_upwards [tendsto_sqrt_a_mul_log_a.eventually_ge_atTop (10 : ℝ)] with m hmS
    rw [oddZetaOmega_def]
    exact (by norm_num : (1158 / 100 : ℚ) ≤ (12 : ℕ)).trans
      (Nat.cast_le.mpr (Nat.le_floor (by linarith)))
  have hΩa : ∀ᶠ m : ℕ in atTop, oddZetaOmega m < 100 * m := by
    have hsqrt_div : Tendsto
        (fun m : ℕ ↦ (39 / 10 : ℝ) * Real.sqrt (Real.log (a m) / a m)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        ((tendsto_sqrt_log_div_id_atTop.comp ha).const_mul (39 / 10 : ℝ))
    filter_upwards [hsqrt_div.eventually_lt (tendsto_const_nhds (x := (1 / 2 : ℝ))) (by norm_num),
      eventually_ge_atTop 1] with m hm hm1
    have ha1 : 1 ≤ a m := by dsimp only [a]; linarith [Nat.one_le_cast (α := ℝ).mpr hm1]
    have ha_pos : 0 < a m := zero_lt_one.trans_le ha1
    have hle : (oddZetaOmega m : ℝ) ≤ (39 / 10 : ℝ) * Real.sqrt (a m * Real.log (a m)) := by
      rw [oddZetaOmega_def, Rat.cast_natCast]
      exact Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 39 / 10) (Real.sqrt_nonneg _))
    have hid : Real.sqrt (a m * Real.log (a m)) = a m * Real.sqrt (Real.log (a m) / a m) := by
      rw [Real.sqrt_div (Real.log_nonneg ha1), Real.sqrt_mul ha_pos.le]
      field_simp [(Real.sqrt_pos.mpr ha_pos).ne']; rw [Real.sq_sqrt ha_pos.le]; ring
    have hrat : (39 / 10 : ℝ) * Real.sqrt (a m * Real.log (a m)) < a m := by
      rw [hid, ← mul_assoc, mul_comm (39 / 10 : ℝ) (a m), mul_assoc]
      exact mul_lt_of_lt_one_right ha_pos (by linarith)
    dsimp only [a] at hle hrat; exact_mod_cast hle.trans_lt hrat
  obtain ⟨hα_lim, hβ_lim, _, hcα_lt, _, _⟩ := remark_two_log_alpha_beta_asymptotics
  have hα1 : ∀ᶠ m : ℕ in atTop, oddZetaAlpha m < 1 := by
    filter_upwards [hα_lim.eventually_lt (tendsto_const_nhds (x := (0 : ℝ)))
      (by linarith [hcα_lt]), eventually_ge_atTop 1] with m hm hm1
    have hS_pos : 0 < Real.sqrt (s m * Real.log (s m)) := Real.sqrt_pos.mpr (mul_pos
      (by dsimp only [s]; linarith [Nat.one_le_cast (α := ℝ).mpr hm1])
      (Real.log_pos (by dsimp only [s]; linarith [Nat.one_le_cast (α := ℝ).mpr hm1])))
    have hα_pos : 0 < oddZetaAlpha m := by
      rw [oddZetaAlpha_def]; exact alphaNegOneConst_pos _ (chiConst_pos _ _ _ _) (by norm_num) _ _
    exact (Real.log_neg_iff hα_pos).mp ((div_lt_iff₀ hS_pos).mp hm |>.trans_eq (zero_mul _))
  let L : ℝ := Real.log (39 / 10); let cα : ℝ := -((39 / 10 : ℝ) * L / Real.sqrt (136 / 100))
  let cβ : ℝ := (7605 / 1000 : ℝ) * L + 1058 / 100
  have hL : (4 / 3 : ℝ) < L := log_39_div_10_gt_four_thirds
  have hcβ_pos : 0 < cβ := by dsimp only [cβ]; linarith
  have hc_ratio_gt : (214 / 1000 : ℝ) < -cα / cβ := by
    have hsq136 : Real.sqrt (136 / 100 : ℝ) < 117 / 100 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hfrac_gt : (65 / 259 : ℝ) < ((39 / 10 : ℝ) * L) / cβ := by
      rw [lt_div_iff₀ hcβ_pos]; dsimp only [cβ]; nlinarith
    rw [show -cα / cβ = (((39 / 10 : ℝ) * L) / cβ) / Real.sqrt (136 / 100) by
      dsimp only [cα]; ring, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith [hsq136, hfrac_gt]
  have hratio_lim : Tendsto
      (fun m : ℕ ↦ (-Real.log (oddZetaAlpha m) / Real.log (oddZetaBeta m)) / Q m)
      atTop (𝓝 (-cα / cβ)) := by
    refine (hα_lim.neg.div hβ_lim hcβ_pos.ne').congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm1
    have hs_pos : 0 < s m := by dsimp only [s]; linarith [Nat.one_le_cast (α := ℝ).mpr hm1]
    have hls_pos : 0 < Real.log (s m) :=
      Real.log_pos (by dsimp only [s]; linarith [Nat.one_le_cast (α := ℝ).mpr hm1])
    dsimp only [Q, s]
    rw [Pi.div_apply, Real.sqrt_div hs_pos.le, Real.sqrt_mul hs_pos.le, neg_div]
    field_simp [hs_pos.ne', hls_pos.ne', (Real.sqrt_pos.mpr hs_pos).ne',
      (Real.sqrt_pos.mpr hls_pos).ne']
    rw [mul_div_assoc, show Real.log (136 * m : ℝ) /
        (Real.sqrt (Real.log (136 * m : ℝ)) * Real.log (oddZetaBeta m)) =
        Real.sqrt (Real.log (136 * m : ℝ)) / Real.log (oddZetaBeta m) by
      rw [← div_div, (div_eq_iff (Real.sqrt_pos.mpr hls_pos).ne').mpr
        (Real.mul_self_sqrt hls_pos.le).symm], ← mul_div_assoc]
  have hQ_atTop : Tendsto Q atTop atTop := by
    have hinv : Tendsto (fun m : ℕ ↦ Real.sqrt (Real.log (s m) / s m)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(tendsto_sqrt_log_div_id_atTop.comp (tendsto_nat_mul_atTop (by norm_num))).congr
          fun _ ↦ rfl, eventually_atTop.mpr ⟨1, fun m hm1 ↦ Real.sqrt_pos.mpr (div_pos
            (Real.log_pos (by dsimp only [s]; linarith [Nat.one_le_cast (α := ℝ).mpr hm1]))
            (by dsimp only [s]; linarith [Nat.one_le_cast (α := ℝ).mpr hm1]))⟩⟩
    exact hinv.inv_tendsto_nhdsGT_zero.congr' (eventually_atTop.mpr ⟨1, fun m _ ↦ by
      dsimp only [Q]; rw [Pi.inv_apply, ← Real.sqrt_inv, inv_div]⟩)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop 1).and <| hωΩ.and <| hΩa.and <| hα1.and <|
      (hQ_atTop.eventually_ge_atTop 1000).and
        ((tendsto_const_nhds (x := (213 / 1000 : ℝ))).eventually_lt hratio_lim (by linarith))
  refine ⟨m₀, fun m hm ↦ ?_⟩
  obtain ⟨hm1, hm_ωΩ, hm_Ωa, hm_α1, hm_sq, hm_rat⟩ := hm₀ m hm
  have hfixed := fixed_m_oddZeta_lower_bound hm1 hm_ωΩ hm_Ωa hm_α1
  rw [sub_eq_add_neg, ← neg_div] at hfixed
  have hrat_mul :
      (213 / 1000 : ℝ) * Q m ≤ -Real.log (oddZetaAlpha m) / Real.log (oddZetaBeta m) :=
    ((lt_div_iff₀ (by linarith : 0 < Q m)).mp hm_rat).le
  dsimp only [Q, s] at hm_sq hrat_mul; linarith

end FixedMultipleOf100

/-! ### Part 4: Main Odd-Zeta Lower Bound and Irrationality Corollary -/

section MainResults

/-- Real-span dimension lower bound with `+ 1` offset for all sufficiently large `s : ℕ`. -/
theorem theorem_one_odd_zeta_real_add_one :
    ∃ s₀ : ℕ, ∀ s ≥ s₀,
      1 + (21 / 100 : ℝ) * (Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) ≤
        (Module.finrank ℚ (Submodule.span ℚ (oddZetaRealSet s)) : ℝ) := by
  obtain ⟨m₀, hm₀⟩ := dim_oddZeta_ge_of_multiple_of_100
  let sm : ℕ → ℝ := fun s ↦ ((136 * (s / 136) : ℕ) : ℝ)
  have hm_tend : Tendsto (fun s : ℕ ↦ s / 136) atTop atTop := tendsto_atTop_atTop.mpr
    fun b ↦ ⟨136 * b, fun s hs ↦ (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)⟩
  have hdiv_lim : Tendsto (fun s : ℕ ↦ sm s / (s : ℝ)) atTop (𝓝 1) := by
    have hlow : Tendsto (fun s : ℕ ↦ (1 : ℝ) - 136 / (s : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (136 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow
      (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with s hs
      have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
      have hlt : (s : ℝ) - 136 < sm s := by
        have := Nat.cast_lt (α := ℝ).mpr (by omega : s < 136 * (s / 136) + 136)
        dsimp only [sm]; push_cast at this ⊢; linarith
      simpa only [sub_div, div_self hs0.ne'] using ((div_lt_div_iff_of_pos_right hs0).mpr hlt).le
    · filter_upwards [eventually_ge_atTop 1] with s hs
      exact (div_le_one (by exact_mod_cast hs : (0 : ℝ) < s)).mpr
        (Nat.cast_le.mpr (Nat.mul_div_le s 136))
  have hlog_lim : Tendsto (fun s : ℕ ↦ Real.log (s : ℝ) / Real.log (sm s)) atTop (𝓝 1) := by
    have hmR : Tendsto sm atTop atTop := by
      simpa only [sm, Nat.cast_mul, Nat.cast_ofNat, Function.comp_def] using
        (tendsto_const_nhds (x := (136 : ℝ))).pos_mul_atTop (by norm_num)
          (tendsto_natCast_atTop_atTop.comp hm_tend)
    have hm_gt1 : ∀ s ≥ 136, (1 : ℝ) < sm s := fun s hs ↦ Nat.one_lt_cast.mpr
      (by nlinarith [(Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega : 1 * 136 ≤ s)])
    have hup : Tendsto (fun s : ℕ ↦ 1 + Real.log 2 / Real.log (sm s)) atTop (𝓝 1) := by
      simpa only [add_zero, Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := Real.log 2)).div_atTop (Real.tendsto_log_atTop.comp hmR))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (1 : ℝ)))
      hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 136] with s hs
      exact (one_le_div (Real.log_pos (hm_gt1 s hs))).mpr
        (Real.log_le_log (by linarith [hm_gt1 s hs]) (Nat.cast_le.mpr (Nat.mul_div_le s 136)))
    · filter_upwards [eventually_ge_atTop 136] with s hs
      have hlm : 0 < Real.log (sm s) := Real.log_pos (hm_gt1 s hs)
      have hs_le : (s : ℝ) ≤ 2 * sm s := by
        simpa only [sm, Nat.cast_mul, Nat.cast_ofNat] using
          (Nat.cast_le (α := ℝ).mpr (by omega : s ≤ 2 * (136 * (s / 136))))
      have hlog_le : Real.log (s : ℝ) ≤ Real.log (sm s) + Real.log 2 :=
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < s)) hs_le).trans_eq
          (by rw [Real.log_mul (by norm_num) (by linarith [hm_gt1 s hs]), add_comm])
      simpa only [div_self hlm.ne', add_div] using div_le_div_of_nonneg_right hlog_le hlm.le
  have hratio_lim : Tendsto
      (fun s : ℕ ↦ Real.sqrt (sm s / (s : ℝ) * (Real.log (s : ℝ) / Real.log (sm s))))
      atTop (𝓝 1) := by
    simpa only [mul_one, Real.sqrt_one, Function.comp_def] using
      (Real.continuous_sqrt.tendsto (1 * 1)).comp (hdiv_lim.mul hlog_lim)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop 136).and <| (hm_tend.eventually_ge_atTop m₀).and
      ((tendsto_const_nhds (x := (210 / 212 : ℝ))).eventually_lt hratio_lim (by norm_num))
  refine ⟨s₀, fun s hs ↦ ?_⟩
  obtain ⟨hs136, hm_ge, hrat⟩ := hs₀ s hs
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hlm_pos : 0 < Real.log (sm s) := Real.log_pos (Nat.one_lt_cast.mpr (by
    nlinarith [(Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega : 1 * 136 ≤ s)]))
  have hls_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s))
  have hsqrt_rel : Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ)) *
      Real.sqrt (sm s / (s : ℝ) * (Real.log (s : ℝ) / Real.log (sm s))) =
      Real.sqrt (sm s / Real.log (sm s)) := by
    rw [← Real.sqrt_div hs_pos.le, ← Real.sqrt_mul (div_nonneg hs_pos.le hls_pos.le)]
    congr 1; field_simp [hs_pos.ne', hls_pos.ne', hlm_pos.ne']
  have h21_le : (21 / 100 : ℝ) * (Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) ≤
      (212 / 1000 : ℝ) * Real.sqrt (sm s / Real.log (sm s)) := by
    rw [← hsqrt_rel]
    nlinarith [(by positivity : 0 ≤ Real.sqrt (s : ℝ) / Real.sqrt (Real.log s)), hrat]
  have hmono : (Module.finrank ℚ (Submodule.span ℚ (oddZetaRealSet (136 * (s / 136)))) : ℝ) ≤
      (Module.finrank ℚ (Submodule.span ℚ (oddZetaRealSet s)) : ℝ) :=
    Nat.cast_le.mpr (finrank_span_oddZetaRealSet_mono (Nat.mul_div_le s 136))
  have hm_bound := hm₀ (s / 136) hm_ge
  dsimp only [sm] at h21_le; push_cast at hm_bound h21_le; linarith

/-- Real-valued linear independence lower bound for `{1} ∪ {Re(ζ(2k + 1)) | 1 ≤ k, 2k + 1 ≤ s}`
for all sufficiently large odd integers `s`. -/
theorem theorem_one_odd_zeta_real :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, Odd s →
      (21 / 100 : ℝ) * (Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) ≤
        (Module.finrank ℚ (Submodule.span ℚ (oddZetaRealSet s)) : ℝ) :=
  theorem_one_odd_zeta_real_add_one.elim fun s₀ hs₀ ↦ ⟨s₀, fun s hs _ ↦ by linarith [hs₀ s hs]⟩

/-- Linear independence lower bound for `1, ζ(3), ζ(5), ..., ζ(s)` over `ℚ`: for all
sufficiently large odd integers `s`, `0.21 * √s / √(log s) ≤ dim_ℚ Span_ℚ(oddZetaSet s)`. -/
theorem theorem_one_odd_zeta :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, Odd s →
      (21 / 100 : ℝ) * (Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) ≤
        (Module.finrank ℚ (Submodule.span ℚ (oddZetaSet s)) : ℝ) :=
  theorem_one_odd_zeta_real.elim fun s₀ hs₀ ↦
    ⟨s₀, fun s hs hodd ↦ (finrank_span_oddZetaSet_eq_real s).symm ▸ hs₀ s hs hodd⟩

/-- Irrationality counting corollary: for all sufficiently large odd integers `s`, at least
`0.21 * √s / √(log s)` of the odd zeta values `ζ(3), ζ(5), ..., ζ(s)` are irrational. -/
theorem corollary_irrational_odd_zeta_count :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, Odd s →
      (21 / 100 : ℝ) * (Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) ≤
        ((irratOddZetaFinset s).card : ℝ) := by
  obtain ⟨s₀, hs₀⟩ := theorem_one_odd_zeta_real_add_one
  exact ⟨s₀, fun s hs _ ↦ by
    have hle : (Module.finrank ℚ (Submodule.span ℚ (oddZetaRealSet s)) : ℝ) ≤
        1 + ((irratOddZetaFinset s).card : ℝ) :=
      by exact_mod_cast finrank_span_oddZetaRealSet_le_one_add_card s
    linarith [hs₀ s hs]⟩

end MainResults

end Papers.arxiv_2109_10136
