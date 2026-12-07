module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Liu, "Estimating the Arc Length of the
   Optimal ROC Curve and Lower Bounding the Maximal AUC", arXiv:2110.09651v3,
   https://arxiv.org/abs/2110.09651. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.NeymanPearson
public import Papers.arxiv_2110_09651.RocArcLength

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Density

/-!
# Variational Arc-Length Objective and Total Variation Bounds

Formalization of Section 4.1 (Fenchel conjugate, Eq. (5) variational representation, and
Proposition 3) and Appendix C of Song Liu, *Estimating the Arc Length of the Optimal ROC Curve and
Lower Bounding the Maximal AUC* (`arXiv:2110.09651v3`,
`neurips_2022.tex`):

* **Convex conjugate of `rocDivGenerator`**:
  `rocDivConjugate z' = -√(1 - z'^2) + √2` on `[0, 1]`, Fenchel inequality, supremum attainment,
  and verification that the sign in Section 4.1 (`-√(1 - z'^2) - √2`) differs from the true
  Fenchel conjugate (`+ √2` vs `- √2`).
* **Variational representation of `dataRocArcLength` (Eq. (5), `\label{eq.roc.length}`)**:
  both the `[0, 1]` primal dual `u` form and the reparameterized `[0, π/2]` angle form `v`, with
  exact attainment at `optArctanRatio pPos pNeg`.
* **Total variation bounds (Proposition 3, `\label{thm:prop.TVbound}`, Appendix C)**:
  IPM representation of `tvDist PPos PNeg / 2` over `[0, π/2]` functions, upper bound
  `tvDist PPos PNeg / 2 ≤ dataRocArcLength ν pPos pNeg - 1`, and parameterized lower bound over
  `a ∈ Set.Ioc 0 1` (plus `sSup` over `Set.Ioc 0 1`, avoiding division by zero at `a = 0`).
* **Concrete witnesses**: identical and disjoint uniform laws on `(0, 1]` vs `(1, 2]` (tight upper
  bound `1 = 2 - 1`).

## Main declarations

* `rocDivConjugate`,
  `mul_sub_rocDivGenerator_le_rocDivConjugate`,
  `rocDivConjugate_eq_sSup`, `rocDivConjugate_witness_ne_paper`:
  convex conjugate of `rocDivGenerator`, Fenchel attainment, and sign-discrepancy witness.
* `variationalArcObjU`, `variationalArcObj`,
  `optArctanRatio`,
  `dataRocArcLength_eq_sSup_variationalArcObj`,
  `dataRocArcLength_eq_sSup_variationalArcObjU`:
  variational objectives and Eq. (5) attainment.
* `pi_div_two_mul_half_tvDist_eq_sSup`,
  `half_tvDist_le_dataRocArcLength_sub_one`,
  `lower_bound_le_half_tvDist_of_mem_Ioc`,
  `sSup_lower_bound_le_half_tvDist`:
  IPM representation of total variation and Proposition 3 upper/lower bounds.

## Source correspondence

Anchored to `neurips_2022.tex` (`arXiv:2110.09651v3`):
* Section 4.1 (`\label{sec.fench}`): `rocDivConjugate`,
  `rocDivConjugate_eq_sSup`, `variationalArcObjU`.
* Section 4.1 (`\label{eq.roc.length}`): `variationalArcObj`,
  `optArctanRatio`,
  `dataRocArcLength_eq_sSup_variationalArcObj`.
* Section 4.1 & Appendix C (`\label{thm:prop.TVbound}`, `\label{sec:proof.prop.TVBound}`):
  `pi_div_two_mul_half_tvDist_eq_sSup`,
  `half_tvDist_le_dataRocArcLength_sub_one`,
  `lower_bound_le_half_tvDist_of_mem_Ioc`,
  `sSup_lower_bound_le_half_tvDist`.

## Formalization notes

* Section 4.1 (`arXiv:2110.09651v3`, p. 4, line 449 of `neurips_2022.tex`): the Fenchel conjugate
  of `g(z) = √(z ^ 2 + 1) - √2` on `[0, ∞)` is stated as `-√(1 - z' ^ 2) - √2`; the exact
  conjugate is `-√(1 - z' ^ 2) + √2` (witnessed by `rocDivConjugate_witness_ne_paper`).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_09651

/-! ### Convex conjugate of the ROC divergence generator -/

section Conjugate

/-- Exact Fenchel conjugate of `rocDivGenerator` on `[0, 1]`:
`z' ↦ -√(1 - z'^2) + √2`. -/
noncomputable def rocDivConjugate (z' : ℝ) : ℝ := -Real.sqrt (1 - z' ^ 2) + Real.sqrt 2

/-- Function-level unfolding of `rocDivConjugate`. -/
theorem rocDivConjugate_def :
    rocDivConjugate = fun z' ↦ -Real.sqrt (1 - z' ^ 2) + Real.sqrt 2 := by rfl

/-- Pointwise evaluation of `rocDivConjugate`. -/
@[simp, grind =]
theorem rocDivConjugate_apply (z' : ℝ) :
    rocDivConjugate z' = -Real.sqrt (1 - z' ^ 2) + Real.sqrt 2 := by rfl

/-- Value of `rocDivConjugate` at `1`. -/
theorem rocDivConjugate_one : rocDivConjugate 1 = Real.sqrt 2 := by simp

/-- Value of `rocDivConjugate` at `0`. -/
theorem rocDivConjugate_zero : rocDivConjugate 0 = Real.sqrt 2 - 1 := by
  rw [rocDivConjugate_apply]; norm_num; ring

/-- Fenchel-Young inequality for `rocDivGenerator`:
`z' * z - rocDivGenerator z ≤ rocDivConjugate z'` for all `z' ∈ [0, 1]` and `z : ℝ`. -/
theorem mul_sub_rocDivGenerator_le_rocDivConjugate {z' : ℝ} (hz' : z' ∈ Set.Icc (0 : ℝ) 1)
    (z : ℝ) : z' * z - rocDivGenerator z ≤ rocDivConjugate z' := by
  rw [rocDivGenerator_apply, rocDivConjugate_apply]
  have h1 : 0 ≤ 1 - z' ^ 2 := sub_nonneg.mpr (by nlinarith [hz'.1, hz'.2])
  suffices h : z' * z + Real.sqrt (1 - z' ^ 2) ≤ Real.sqrt (z ^ 2 + 1) by linarith
  rcases le_or_gt (z' * z + Real.sqrt (1 - z' ^ 2)) 0 with hle | hpos
  · exact hle.trans (Real.sqrt_nonneg _)
  · refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity), add_sq, mul_pow, Real.sq_sqrt h1]
    nlinarith [sq_nonneg (z * Real.sqrt (1 - z' ^ 2) - z'), Real.sq_sqrt h1]

/-- Exact Fenchel conjugate of `rocDivGenerator` over `Set.Ici 0`:
`sSup ((fun z ↦ z' * z - rocDivGenerator z) '' Set.Ici 0) = rocDivConjugate z'` for
`z' ∈ [0, 1]`. -/
theorem rocDivConjugate_eq_sSup {z' : ℝ} (hz' : z' ∈ Set.Icc (0 : ℝ) 1) :
    sSup ((fun z : ℝ ↦ z' * z - rocDivGenerator z) '' Set.Ici 0) = rocDivConjugate z' := by
  have hne : ((fun z : ℝ ↦ z' * z - rocDivGenerator z) '' Set.Ici 0).Nonempty :=
    ⟨_, 0, le_rfl, rfl⟩
  have hbdd : ∀ y ∈ (fun z : ℝ ↦ z' * z - rocDivGenerator z) '' Set.Ici 0, y ≤ rocDivConjugate z' :=
    fun _ ⟨z, _, hz⟩ ↦ hz ▸ mul_sub_rocDivGenerator_le_rocDivConjugate hz' z
  refine le_antisymm (csSup_le hne hbdd) ?_
  rcases eq_or_lt_of_le hz'.2 with rfl | hlt
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n : ℕ, hn⟩ := exists_nat_gt ε⁻¹
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (inv_pos.mpr hε) hn
    have hmem : (1 : ℝ) * (n : ℝ) - rocDivGenerator (n : ℝ) ∈
        (fun z : ℝ ↦ (1 : ℝ) * z - rocDivGenerator z) '' Set.Ici 0 :=
      ⟨(n : ℝ), hn_pos.le, rfl⟩
    have hsup := le_csSup ⟨rocDivConjugate 1, hbdd⟩ hmem
    rw [one_mul, rocDivGenerator_apply] at hsup
    have hdiff : Real.sqrt ((n : ℝ) ^ 2 + 1) - (n : ℝ) ≤ ε := by
      have hsum_ge : (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2 + 1) + (n : ℝ) := by
        have := Real.sqrt_nonneg ((n : ℝ) ^ 2 + 1); linarith
      have hsum_pos : 0 < Real.sqrt ((n : ℝ) ^ 2 + 1) + (n : ℝ) := lt_of_lt_of_le hn_pos hsum_ge
      have hprod : (Real.sqrt ((n : ℝ) ^ 2 + 1) - (n : ℝ)) *
          (Real.sqrt ((n : ℝ) ^ 2 + 1) + (n : ℝ)) = 1 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) ^ 2 + 1 by positivity)]
      have hdiv : Real.sqrt ((n : ℝ) ^ 2 + 1) - (n : ℝ) =
          1 / (Real.sqrt ((n : ℝ) ^ 2 + 1) + (n : ℝ)) := eq_div_of_mul_eq hsum_pos.ne' hprod
      rw [hdiv]
      exact (div_le_div_of_nonneg_left zero_le_one hn_pos hsum_ge).trans
        (by rw [one_div]; exact inv_le_of_inv_le₀ hε hn.le)
    rw [rocDivConjugate_one]; linarith
  · have h1mz_pos : 0 < 1 - z' ^ 2 := sub_pos.mpr (by nlinarith [hz'.1, hlt])
    have hs_pos : 0 < Real.sqrt (1 - z' ^ 2) := Real.sqrt_pos.mpr h1mz_pos
    let z₀ : ℝ := z' / Real.sqrt (1 - z' ^ 2)
    have hz₀_nn : 0 ≤ z₀ := div_nonneg hz'.1 hs_pos.le
    have hval : z' * z₀ - rocDivGenerator z₀ = rocDivConjugate z' := by
      have hsq : z₀ ^ 2 + 1 = (1 / Real.sqrt (1 - z' ^ 2)) ^ 2 := by
        dsimp [z₀]
        rw [div_pow, Real.sq_sqrt h1mz_pos.le, one_div, inv_pow, Real.sq_sqrt h1mz_pos.le]
        field_simp [h1mz_pos.ne']
        ring
      have hrt : Real.sqrt (z₀ ^ 2 + 1) = 1 / Real.sqrt (1 - z' ^ 2) := by
        rw [hsq, Real.sqrt_sq (by positivity)]
      rw [rocDivGenerator_apply, rocDivConjugate_apply, hrt]
      have hid : z' * z₀ - 1 / Real.sqrt (1 - z' ^ 2) = -Real.sqrt (1 - z' ^ 2) := by
        dsimp [z₀]
        field_simp [hs_pos.ne']
        rw [Real.sq_sqrt h1mz_pos.le]
        ring
      linarith
    exact hval ▸ le_csSup ⟨rocDivConjugate z', hbdd⟩ ⟨z₀, hz₀_nn, rfl⟩

/-- **Witness to the Section 4.1 sign discrepancy (`neurips_2022.tex` line 449)**:
at `z' = 1 / √2 ∈ [0, 1]`, the true Fenchel conjugate `sSup_{z ≥ 0} (z' * z - rocDivGenerator z)`
equals `1 / √2`, whereas `-√(1 - z' ^ 2) - √2` evaluates to `-3 / √2 < 1 / √2`. -/
theorem rocDivConjugate_witness_ne_paper :
    let z' : ℝ := 1 / Real.sqrt 2
    z' ∈ Set.Icc (0 : ℝ) 1 ∧
      sSup ((fun z : ℝ ↦ z' * z - rocDivGenerator z) '' Set.Ici 0) = z' ∧
      -Real.sqrt (1 - z' ^ 2) - Real.sqrt 2 <
        sSup ((fun z : ℝ ↦ z' * z - rocDivGenerator z) '' Set.Ici 0) := by
  let z' : ℝ := 1 / Real.sqrt 2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hle1 : z' ≤ 1 := by
    dsimp [z']; rw [div_le_one hsqrt2_pos]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hz' : z' ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, hle1⟩
  have h1mz : 1 - z' ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
    dsimp [z']; rw [div_pow, hsq2]; norm_num
  have hconj : rocDivConjugate z' = z' := by
    rw [rocDivConjugate_apply, h1mz, Real.sqrt_sq (by positivity)]
    dsimp [z']; field_simp; rw [hsq2]; ring
  have hs : sSup ((fun z : ℝ ↦ z' * z - rocDivGenerator z) '' Set.Ici 0) = z' :=
    (rocDivConjugate_eq_sSup hz').trans hconj
  refine ⟨hz', hs, ?_⟩
  change -Real.sqrt (1 - z' ^ 2) - Real.sqrt 2 <
    sSup ((fun z : ℝ ↦ z' * z - rocDivGenerator z) '' Set.Ici 0)
  rw [hs, h1mz, Real.sqrt_sq (by positivity)]
  dsimp [z']; linarith [hsqrt2_pos, div_pos one_pos hsqrt2_pos]

end Conjugate

/-! ### Variational objective for `dataRocArcLength` (Eq. (5)) -/

section OptArctanRatio

variable {𝒳 : Type*}

/-- Optimal arctangent likelihood-ratio angle `v*(x) = arctan (pPos x / pNeg x)` (with `π / 2` on
`pNeg x = 0`). -/
noncomputable def optArctanRatio (pPos pNeg : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  if pNeg x = 0 then Real.pi / 2 else Real.arctan (pPos x / pNeg x)

/-- Function-level unfolding of `optArctanRatio`. -/
theorem optArctanRatio_def (pPos pNeg : 𝒳 → ℝ) :
    optArctanRatio pPos pNeg =
      fun x ↦ if pNeg x = 0 then Real.pi / 2 else Real.arctan (pPos x / pNeg x) := by rfl

/-- Pointwise evaluation of `optArctanRatio`. -/
@[simp, grind =]
theorem optArctanRatio_apply (pPos pNeg : 𝒳 → ℝ) (x : 𝒳) :
    optArctanRatio pPos pNeg x =
      if pNeg x = 0 then Real.pi / 2 else Real.arctan (pPos x / pNeg x) := by rfl

/-- When `pNeg x ≠ 0`, `optArctanRatio pPos pNeg x = Real.arctan (pPos x / pNeg x)`. -/
theorem optArctanRatio_of_ne_zero {pPos pNeg : 𝒳 → ℝ} {x : 𝒳} (hx : pNeg x ≠ 0) :
    optArctanRatio pPos pNeg x = Real.arctan (pPos x / pNeg x) := by
  rw [optArctanRatio_apply, ite_eq_right (fun h ↦ hx h)]

/-- When `0 ≤ pPos x` and `0 ≤ pNeg x`, `optArctanRatio pPos pNeg x ∈ [0, π / 2]`. -/
theorem optArctanRatio_mem_Icc {pPos pNeg : 𝒳 → ℝ} {x : 𝒳} (hp : 0 ≤ pPos x) (hq : 0 ≤ pNeg x) :
    optArctanRatio pPos pNeg x ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
  rw [optArctanRatio_apply]
  split_ifs
  · exact ⟨Real.pi_div_two_pos.le, le_rfl⟩
  · exact ⟨Real.arctan_nonneg.mpr (div_nonneg hp hq), (Real.arctan_lt_pi_div_two _).le⟩

/-- Borel measurability of `optArctanRatio`. -/
@[fun_prop]
theorem measurable_optArctanRatio [MeasurableSpace 𝒳] {pPos pNeg : 𝒳 → ℝ} (hp : Measurable pPos)
    (hq : Measurable pNeg) : Measurable (optArctanRatio pPos pNeg) := by
  rw [optArctanRatio_def]
  exact Measurable.ite (measurableSet_eq_fun hq measurable_const) measurable_const
    (Real.continuous_arctan.measurable.comp (hp.div hq))

end OptArctanRatio

section VariationalArcLength

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Primal Fenchel dual objective in `u : 𝒳 → [0, 1]`:
`(∫ x, u x ∂PPos) + ∫ x, √(1 - u x ^ 2) ∂PNeg`. -/
noncomputable def variationalArcObjU (PPos PNeg : Measure 𝒳) (u : 𝒳 → ℝ) : ℝ :=
  (∫ x, u x ∂PPos) + ∫ x, Real.sqrt (1 - u x ^ 2) ∂PNeg

/-- Function-level unfolding of `variationalArcObjU`. -/
theorem variationalArcObjU_def (PPos PNeg : Measure 𝒳) :
    variationalArcObjU PPos PNeg =
      fun u ↦ (∫ x, u x ∂PPos) + ∫ x, Real.sqrt (1 - u x ^ 2) ∂PNeg := by rfl

/-- Pointwise evaluation of `variationalArcObjU`. -/
@[simp, grind =]
theorem variationalArcObjU_apply (PPos PNeg : Measure 𝒳) (u : 𝒳 → ℝ) :
    variationalArcObjU PPos PNeg u = (∫ x, u x ∂PPos) + ∫ x, Real.sqrt (1 - u x ^ 2) ∂PNeg := by rfl

/-- Reparameterized variational arc-length objective (**Eq. (5)**):
`(∫ x, sin (v x) ∂PPos) + ∫ x, cos (v x) ∂PNeg`. -/
noncomputable def variationalArcObj (PPos PNeg : Measure 𝒳) (v : 𝒳 → ℝ) : ℝ :=
  (∫ x, Real.sin (v x) ∂PPos) + ∫ x, Real.cos (v x) ∂PNeg

/-- Function-level unfolding of `variationalArcObj`. -/
theorem variationalArcObj_def (PPos PNeg : Measure 𝒳) :
    variationalArcObj PPos PNeg =
      fun v ↦ (∫ x, Real.sin (v x) ∂PPos) + ∫ x, Real.cos (v x) ∂PNeg := by rfl

/-- Pointwise evaluation of `variationalArcObj`. -/
@[simp, grind =]
theorem variationalArcObj_apply (PPos PNeg : Measure 𝒳) (v : 𝒳 → ℝ) :
    variationalArcObj PPos PNeg v =
      (∫ x, Real.sin (v x) ∂PPos) + ∫ x, Real.cos (v x) ∂PNeg := by rfl

/-- Reparameterization bridge: for `v x ∈ [0, π / 2]`, `variationalArcObjU PPos PNeg (sin ∘ v) =
variationalArcObj PPos PNeg v`. -/
theorem variationalArcObjU_sin_eq {PPos PNeg : Measure 𝒳} {v : 𝒳 → ℝ}
    (hv : ∀ x, v x ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    variationalArcObjU PPos PNeg (fun x ↦ Real.sin (v x)) = variationalArcObj PPos PNeg v := by
  rw [variationalArcObjU_apply, variationalArcObj_apply]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hcos_nn : 0 ≤ Real.cos (v x) := Real.cos_nonneg_of_mem_Icc
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans (hv x).1, (hv x).2⟩
  rw [← Real.cos_sq', Real.sqrt_sq hcos_nn]

private lemma mul_sin_add_mul_cos_le_sqrt_sq_add_sq (a b θ : ℝ) :
    a * Real.sin θ + b * Real.cos θ ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  rcases le_or_gt (a * Real.sin θ + b * Real.cos θ) 0 with hle | _
  · exact hle.trans (Real.sqrt_nonneg _)
  · refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    have hid : (a ^ 2 + b ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) -
        (a * Real.sin θ + b * Real.cos θ) ^ 2 = (a * Real.cos θ - b * Real.sin θ) ^ 2 := by ring
    rw [Real.sin_sq_add_cos_sq, mul_one] at hid
    linarith [sq_nonneg (a * Real.cos θ - b * Real.sin θ)]

private lemma mul_u_add_mul_sqrt_le_sqrt_sq_add_sq {a b u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    a * u + b * Real.sqrt (1 - u ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  have h1mu : 0 ≤ 1 - u ^ 2 := sub_nonneg.mpr (by nlinarith [hu.1, hu.2])
  rcases le_or_gt (a * u + b * Real.sqrt (1 - u ^ 2)) 0 with hle | _
  · exact hle.trans (Real.sqrt_nonneg _)
  · refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity), add_sq, mul_pow, mul_pow, Real.sq_sqrt h1mu]
    nlinarith [sq_nonneg (a * Real.sqrt (1 - u ^ 2) - b * u), Real.sq_sqrt h1mu]

private lemma mul_sin_add_mul_cos_optArctanRatio_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.sin (optArctanRatio (fun _ : Unit ↦ a) (fun _ ↦ b) ()) +
      b * Real.cos (optArctanRatio (fun _ : Unit ↦ a) (fun _ ↦ b) ()) =
      Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [optArctanRatio_apply]
  split_ifs with hb0
  · rw [hb0, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp [Real.sqrt_sq ha]
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    rw [Real.sin_arctan, Real.cos_arctan]
    have h1 : 1 + (a / b) ^ 2 = (Real.sqrt (a ^ 2 + b ^ 2) / b) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]; field_simp [hb_pos.ne']; ring
    have hrt : Real.sqrt (1 + (a / b) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) / b := by
      rw [h1, Real.sqrt_sq (by positivity)]
    rw [hrt]
    field_simp [hb_pos.ne']
    rw [Real.sq_sqrt (by positivity)]

/-- **Variational upper bound (angle form)**: for any probability densities `pPos, pNeg` wrt `ν`
and any measurable `v : 𝒳 → ℝ`, `variationalArcObj PPos PNeg v ≤ dataRocArcLength ν pPos pNeg`. -/
theorem variationalArcObj_le_dataRocArcLength {ν : Measure 𝒳}
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {pPos pNeg : 𝒳 → ℝ}
    (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg)
    {v : 𝒳 → ℝ} (hv_m : Measurable v) :
    variationalArcObj PPos PNeg v ≤ dataRocArcLength ν pPos pNeg := by
  have hpPos_int := TauCeti.Probability.integrable_of_eq_withDensity hPPos hpPos_m hpPos_nn
  have hpNeg_int := TauCeti.Probability.integrable_of_eq_withDensity hPNeg hpNeg_m hpNeg_nn
  have hsin_int : Integrable (fun x ↦ Real.sin (v x) * pPos x) ν := by
    refine hpPos_int.norm.mono'
      ((Real.continuous_sin.measurable.comp hv_m).aestronglyMeasurable.mul
        hpPos_int.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  have hcos_int : Integrable (fun x ↦ Real.cos (v x) * pNeg x) ν := by
    refine hpNeg_int.norm.mono'
      ((Real.continuous_cos.measurable.comp hv_m).aestronglyMeasurable.mul
        hpNeg_int.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  rw [variationalArcObj_apply, hPPos, hPNeg,
    TauCeti.Probability.integral_withDensity_ofReal hpPos_m hpPos_nn,
    TauCeti.Probability.integral_withDensity_ofReal hpNeg_m hpNeg_nn]
  simp_rw [smul_eq_mul, mul_comm (pPos _) (Real.sin _), mul_comm (pNeg _) (Real.cos _)]
  rw [← integral_add hsin_int hcos_int, dataRocArcLength_apply]
  refine integral_mono (hsin_int.add hcos_int) (integrable_sqrt_sq_add_sq hpPos_int hpNeg_int)
    fun x ↦ ?_
  dsimp only
  simpa only [mul_comm] using mul_sin_add_mul_cos_le_sqrt_sq_add_sq (pPos x) (pNeg x) (v x)

/-- **Variational upper bound (`u` form)**: for any probability densities `pPos, pNeg` wrt `ν` and
measurable `u : 𝒳 → [0, 1]`, `variationalArcObjU PPos PNeg u ≤ dataRocArcLength ν pPos pNeg`. -/
theorem variationalArcObjU_le_dataRocArcLength {ν : Measure 𝒳}
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {pPos pNeg : 𝒳 → ℝ}
    (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg)
    {u : 𝒳 → ℝ} (hu_m : Measurable u) (hu_mem : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) :
    variationalArcObjU PPos PNeg u ≤ dataRocArcLength ν pPos pNeg := by
  have hpPos_int := TauCeti.Probability.integrable_of_eq_withDensity hPPos hpPos_m hpPos_nn
  have hpNeg_int := TauCeti.Probability.integrable_of_eq_withDensity hPNeg hpNeg_m hpNeg_nn
  have hu_int : Integrable (fun x ↦ pPos x * u x) ν := by
    refine hpPos_int.norm.mono'
      (hpPos_int.aestronglyMeasurable.mul hu_m.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hu_mem x).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu_mem x).2
  have hrt_m : Measurable (fun x ↦ Real.sqrt (1 - u x ^ 2)) :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).measurable.comp hu_m
  have hrt_int : Integrable (fun x ↦ pNeg x * Real.sqrt (1 - u x ^ 2)) ν := by
    refine hpNeg_int.norm.mono'
      (hpNeg_int.aestronglyMeasurable.mul hrt_m.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hrt_le : Real.sqrt (1 - u x ^ 2) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg (u x)]⟩
    exact mul_le_of_le_one_right (norm_nonneg _) hrt_le
  rw [variationalArcObjU_apply, hPPos, hPNeg,
    TauCeti.Probability.integral_withDensity_ofReal hpPos_m hpPos_nn,
    TauCeti.Probability.integral_withDensity_ofReal hpNeg_m hpNeg_nn]
  simp_rw [smul_eq_mul]
  rw [← integral_add hu_int hrt_int, dataRocArcLength_apply]
  refine integral_mono (hu_int.add hrt_int) (integrable_sqrt_sq_add_sq hpPos_int hpNeg_int)
    fun x ↦ ?_
  dsimp only
  exact mul_u_add_mul_sqrt_le_sqrt_sq_add_sq (hu_mem x)

/-- **Exact attainment at `optArctanRatio`**: for `ν`-densities `pPos, pNeg ≥ 0` a.e.,
`variationalArcObj PPos PNeg (optArctanRatio pPos pNeg) = dataRocArcLength ν pPos pNeg`. -/
theorem variationalArcObj_optArctanRatio_eq {ν : Measure 𝒳}
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {pPos pNeg : 𝒳 → ℝ}
    (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg) :
    variationalArcObj PPos PNeg (optArctanRatio pPos pNeg) = dataRocArcLength ν pPos pNeg := by
  let pPosM : 𝒳 → ℝ := fun x ↦ max (hpPos_m.mk pPos x) 0
  let pNegM : 𝒳 → ℝ := fun x ↦ max (hpNeg_m.mk pNeg x) 0
  have hpPosM_m : Measurable pPosM := (hpPos_m.measurable_mk).max measurable_const
  have hpNegM_m : Measurable pNegM := (hpNeg_m.measurable_mk).max measurable_const
  have hpPos_ae : pPos =ᵐ[ν] pPosM := by
    filter_upwards [hpPos_m.ae_eq_mk, hpPos_nn] with x hmk hnn
    dsimp only [Pi.zero_apply] at hnn
    dsimp only [pPosM]; rw [← hmk, max_eq_left hnn]
  have hpNeg_ae : pNeg =ᵐ[ν] pNegM := by
    filter_upwards [hpNeg_m.ae_eq_mk, hpNeg_nn] with x hmk hnn
    dsimp only [Pi.zero_apply] at hnn
    dsimp only [pNegM]; rw [← hmk, max_eq_left hnn]
  have hv_m : Measurable (optArctanRatio pPosM pNegM) :=
    measurable_optArctanRatio hpPosM_m hpNegM_m
  have hPPos_ac : PPos ≪ ν := hPPos ▸ withDensity_absolutelyContinuous ν _
  have hPNeg_ac : PNeg ≪ ν := hPNeg ▸ withDensity_absolutelyContinuous ν _
  have hv_aePos : (fun x ↦ Real.sin (optArctanRatio pPos pNeg x)) =ᵐ[PPos]
      fun x ↦ Real.sin (optArctanRatio pPosM pNegM x) := by
    filter_upwards [hPPos_ac.ae_le hpPos_ae, hPPos_ac.ae_le hpNeg_ae] with x h1 h2
    simp [optArctanRatio_apply, h1, h2]
  have hv_aeNeg : (fun x ↦ Real.cos (optArctanRatio pPos pNeg x)) =ᵐ[PNeg]
      fun x ↦ Real.cos (optArctanRatio pPosM pNegM x) := by
    filter_upwards [hPNeg_ac.ae_le hpPos_ae, hPNeg_ac.ae_le hpNeg_ae] with x h1 h2
    simp [optArctanRatio_apply, h1, h2]
  have hpPos_int := TauCeti.Probability.integrable_of_eq_withDensity hPPos hpPos_m hpPos_nn
  have hpNeg_int := TauCeti.Probability.integrable_of_eq_withDensity hPNeg hpNeg_m hpNeg_nn
  have hsin_int : Integrable (fun x ↦ Real.sin (optArctanRatio pPosM pNegM x) * pPos x) ν := by
    refine hpPos_int.norm.mono'
      ((Real.continuous_sin.measurable.comp hv_m).aestronglyMeasurable.mul
        hpPos_int.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  have hcos_int : Integrable (fun x ↦ Real.cos (optArctanRatio pPosM pNegM x) * pNeg x) ν := by
    refine hpNeg_int.norm.mono'
      ((Real.continuous_cos.measurable.comp hv_m).aestronglyMeasurable.mul
        hpNeg_int.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  rw [variationalArcObj_apply, integral_congr_ae hv_aePos, integral_congr_ae hv_aeNeg,
    hPPos, hPNeg, TauCeti.Probability.integral_withDensity_ofReal hpPos_m hpPos_nn,
    TauCeti.Probability.integral_withDensity_ofReal hpNeg_m hpNeg_nn]
  simp_rw [smul_eq_mul, mul_comm (pPos _) (Real.sin _), mul_comm (pNeg _) (Real.cos _)]
  rw [← integral_add hsin_int hcos_int, dataRocArcLength_apply]
  refine integral_congr_ae ?_
  filter_upwards [hpPos_ae, hpNeg_ae, hpPos_nn, hpNeg_nn] with x h1 h2 hnn1 hnn2
  dsimp only [Pi.zero_apply] at hnn1 hnn2
  have hopt_eq : optArctanRatio pPosM pNegM x =
      optArctanRatio (fun _ : Unit ↦ pPos x) (fun _ ↦ pNeg x) () := by
    simp [optArctanRatio_apply, h1, h2]
  rw [hopt_eq, mul_comm (Real.sin _) (pPos x), mul_comm (Real.cos _) (pNeg x)]
  exact mul_sin_add_mul_cos_optArctanRatio_eq hnn1 hnn2

/-- **Eq. (5), angle variational representation (`\label{eq.roc.length}`)**:
`dataRocArcLength ν pPos pNeg` equals the supremum of `variationalArcObj PPos PNeg v` over all
measurable `v : 𝒳 → [0, π / 2]`. -/
theorem dataRocArcLength_eq_sSup_variationalArcObj {ν : Measure 𝒳}
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {pPos pNeg : 𝒳 → ℝ}
    (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg) :
    dataRocArcLength ν pPos pNeg =
      sSup (variationalArcObj PPos PNeg ''
        {v : 𝒳 → ℝ | Measurable v ∧ ∀ x, v x ∈ Set.Icc (0 : ℝ) (Real.pi / 2)}) := by
  let ℱ : Set (𝒳 → ℝ) := {v : 𝒳 → ℝ | Measurable v ∧ ∀ x, v x ∈ Set.Icc (0 : ℝ) (Real.pi / 2)}
  have hbdd : ∀ y ∈ variationalArcObj PPos PNeg '' ℱ, y ≤ dataRocArcLength ν pPos pNeg := by
    rintro _ ⟨v, hv, rfl⟩
    exact variationalArcObj_le_dataRocArcLength hPPos hPNeg hpPos_m hpNeg_m hpPos_nn hpNeg_nn hv.1
  have hne : (variationalArcObj PPos PNeg '' ℱ).Nonempty :=
    ⟨_, fun _ ↦ 0, ⟨measurable_const, fun _ ↦ ⟨le_rfl, Real.pi_div_two_pos.le⟩⟩, rfl⟩
  refine le_antisymm ?_ (csSup_le hne hbdd)
  let pPosM : 𝒳 → ℝ := fun x ↦ max (hpPos_m.mk pPos x) 0
  let pNegM : 𝒳 → ℝ := fun x ↦ max (hpNeg_m.mk pNeg x) 0
  let vStar : 𝒳 → ℝ := optArctanRatio pPosM pNegM
  have hpPos_ae : pPos =ᵐ[ν] pPosM := hpPos_nn.mp (hpPos_m.ae_eq_mk.mono fun x hmk hnn ↦ by
    dsimp only [Pi.zero_apply] at hnn
    dsimp only [pPosM]; rw [← hmk, max_eq_left hnn])
  have hpNeg_ae : pNeg =ᵐ[ν] pNegM := hpNeg_nn.mp (hpNeg_m.ae_eq_mk.mono fun x hmk hnn ↦ by
    dsimp only [Pi.zero_apply] at hnn
    dsimp only [pNegM]; rw [← hmk, max_eq_left hnn])
  have hpPosM_m : Measurable pPosM := (hpPos_m.measurable_mk).max measurable_const
  have hpNegM_m : Measurable pNegM := (hpNeg_m.measurable_mk).max measurable_const
  have hvStar_mem : vStar ∈ ℱ :=
    ⟨measurable_optArctanRatio hpPosM_m hpNegM_m,
      fun x ↦ optArctanRatio_mem_Icc (le_max_right _ _) (le_max_right _ _)⟩
  have hPPosM : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPosM x) := by
    rw [hPPos]
    exact withDensity_congr_ae (hpPos_ae.mono fun _ h ↦ by dsimp only; rw [h])
  have hPNegM : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNegM x) := by
    rw [hPNeg]
    exact withDensity_congr_ae (hpNeg_ae.mono fun _ h ↦ by dsimp only; rw [h])
  have heq_len : dataRocArcLength ν pPos pNeg = dataRocArcLength ν pPosM pNegM := by
    rw [dataRocArcLength_apply, dataRocArcLength_apply]
    refine integral_congr_ae ?_
    filter_upwards [hpPos_ae, hpNeg_ae] with x h1 h2; simp [h1, h2]
  have hatt := variationalArcObj_optArctanRatio_eq hPPosM hPNegM hpPosM_m.aemeasurable
    hpNegM_m.aemeasurable (ae_of_all _ fun _ ↦ le_max_right _ _)
    (ae_of_all _ fun _ ↦ le_max_right _ _)
  rw [heq_len, ← hatt]
  exact le_csSup ⟨dataRocArcLength ν pPos pNeg, hbdd⟩ ⟨vStar, hvStar_mem, rfl⟩

/-- **Eq. (5), `u ∈ [0, 1]` primal dual representation**:
`dataRocArcLength ν pPos pNeg` equals the supremum of `variationalArcObjU PPos PNeg u` over all
measurable `u : 𝒳 → [0, 1]`. -/
theorem dataRocArcLength_eq_sSup_variationalArcObjU {ν : Measure 𝒳}
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {pPos pNeg : 𝒳 → ℝ}
    (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg) :
    dataRocArcLength ν pPos pNeg =
      sSup (variationalArcObjU PPos PNeg ''
        {u : 𝒳 → ℝ | Measurable u ∧ ∀ x, u x ∈ Set.Icc (0 : ℝ) 1}) := by
  let 𝒰 : Set (𝒳 → ℝ) := {u : 𝒳 → ℝ | Measurable u ∧ ∀ x, u x ∈ Set.Icc (0 : ℝ) 1}
  have hbdd : ∀ y ∈ variationalArcObjU PPos PNeg '' 𝒰, y ≤ dataRocArcLength ν pPos pNeg := by
    rintro _ ⟨u, hu, rfl⟩
    exact variationalArcObjU_le_dataRocArcLength hPPos hPNeg hpPos_m hpNeg_m hpPos_nn hpNeg_nn
      hu.1 hu.2
  have hne : (variationalArcObjU PPos PNeg '' 𝒰).Nonempty :=
    ⟨_, fun _ ↦ 0, ⟨measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩, rfl⟩
  refine le_antisymm ?_ (csSup_le hne hbdd)
  rw [dataRocArcLength_eq_sSup_variationalArcObj hPPos hPNeg hpPos_m hpNeg_m hpPos_nn hpNeg_nn]
  refine csSup_le ⟨_, fun _ ↦ 0, ⟨measurable_const, fun _ ↦ ⟨le_rfl, Real.pi_div_two_pos.le⟩⟩,
      rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  rw [← variationalArcObjU_sin_eq hv.2]
  have hsin_mem : (fun x ↦ Real.sin (v x)) ∈ 𝒰 :=
    ⟨Real.continuous_sin.measurable.comp hv.1, fun x ↦
      ⟨Real.sin_nonneg_of_nonneg_of_le_pi (hv.2 x).1
        ((hv.2 x).2.trans (half_le_self Real.pi_pos.le)), Real.sin_le_one _⟩⟩
  exact le_csSup ⟨dataRocArcLength ν pPos pNeg, hbdd⟩ ⟨_, hsin_mem, rfl⟩

end VariationalArcLength

/-! ### Total variation bounds (Proposition 3, Appendix C) -/

section TotalVariationBounds

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma sin_div_add_arccos_sub_le {a z : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    Real.sin z / a + Real.arccos a - Real.sqrt (1 - a ^ 2) / a ≤ z := by
  let h : ℝ → ℝ := fun t ↦ a * t - Real.sin t
  have hderiv (t : ℝ) : HasDerivAt h (a - Real.cos t) t := by
    simpa [h] using ((hasDerivAt_id t).const_mul a).fun_sub (Real.hasDerivAt_sin t)
  have hcont : Continuous h := by dsimp [h]; fun_prop
  let c : ℝ := Real.arccos a
  have hc_mem : c ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
    refine ⟨Real.arccos_nonneg a, ?_⟩
    rw [Real.arccos_le_pi_div_two]; exact ha.1.le
  have hcos_c : Real.cos c = a := Real.cos_arccos (by linarith [ha.1]) ha.2
  have hsin_c : Real.sin c = Real.sqrt (1 - a ^ 2) := Real.sin_arccos a
  have hmin : h c ≤ h z := by
    rcases le_total z c with hle | hle
    · have hanti : AntitoneOn h (Set.Icc 0 c) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 c) hcont.continuousOn
          (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
            rw [interior_Icc] at ht
            rw [(hderiv t).deriv, sub_nonpos, ← hcos_c]
            exact Real.cos_le_cos_of_nonneg_of_le_pi ht.1.le
              (hc_mem.2.trans (half_le_self Real.pi_pos.le)) ht.2.le
      exact hanti ⟨hz.1, hle⟩ ⟨hc_mem.1, le_rfl⟩ hle
    · have hmono : MonotoneOn h (Set.Icc c (Real.pi / 2)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc c (Real.pi / 2)) hcont.continuousOn
          (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
            rw [interior_Icc] at ht
            rw [(hderiv t).deriv, sub_nonneg, ← hcos_c]
            exact Real.cos_le_cos_of_nonneg_of_le_pi hc_mem.1
              (ht.2.le.trans (half_le_self Real.pi_pos.le)) ht.1.le
      exact hmono ⟨le_rfl, hc_mem.2⟩ ⟨hle, hz.2⟩ hle
  have hscaled : Real.sin z + a * c - Real.sqrt (1 - a ^ 2) ≤ a * z := by
    dsimp [h] at hmin; rw [hsin_c] at hmin; linarith
  calc Real.sin z / a + Real.arccos a - Real.sqrt (1 - a ^ 2) / a
      = (Real.sin z + a * c - Real.sqrt (1 - a ^ 2)) / a := by
        dsimp [c]; field_simp [ha.1.ne']
    _ ≤ (a * z) / a := div_le_div_of_nonneg_right hscaled ha.1.le
    _ = z := mul_div_cancel_left₀ z ha.1.ne'

private lemma cos_div_sub_arcsin_sub_le {a z : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    Real.cos z / a - Real.arcsin a - Real.sqrt (1 - a ^ 2) / a ≤ -z := by
  let h : ℝ → ℝ := fun t ↦ a * t + Real.cos t
  have hderiv (t : ℝ) : HasDerivAt h (a - Real.sin t) t := by
    simpa [h, sub_eq_add_neg] using
      ((hasDerivAt_id t).const_mul a).fun_add (Real.hasDerivAt_cos t)
  have hcont : Continuous h := by dsimp [h]; fun_prop
  let c : ℝ := Real.arcsin a
  have hc_mem : c ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨Real.arcsin_nonneg.mpr ha.1.le, Real.arcsin_le_pi_div_two a⟩
  have hsin_c : Real.sin c = a := Real.sin_arcsin (by linarith [ha.1]) ha.2
  have hcos_c : Real.cos c = Real.sqrt (1 - a ^ 2) := Real.cos_arcsin a
  have hmax : h z ≤ h c := by
    rcases le_total z c with hle | hle
    · have hmono : MonotoneOn h (Set.Icc 0 c) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 c) hcont.continuousOn
          (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
            rw [interior_Icc] at ht
            rw [(hderiv t).deriv, sub_nonneg, ← hsin_c]
            exact Real.strictMonoOn_sin.monotoneOn
              ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans ht.1.le,
                ht.2.le.trans hc_mem.2⟩
              ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hc_mem.1, hc_mem.2⟩ ht.2.le
      exact hmono ⟨hz.1, hle⟩ ⟨hc_mem.1, le_rfl⟩ hle
    · have hanti : AntitoneOn h (Set.Icc c (Real.pi / 2)) :=
        antitoneOn_of_deriv_nonpos (convex_Icc c (Real.pi / 2)) hcont.continuousOn
          (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
            rw [interior_Icc] at ht
            rw [(hderiv t).deriv, sub_nonpos, ← hsin_c]
            exact Real.strictMonoOn_sin.monotoneOn
              ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hc_mem.1, hc_mem.2⟩
              ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans (hc_mem.1.trans ht.1.le), ht.2.le⟩
              ht.1.le
      exact hanti ⟨le_rfl, hc_mem.2⟩ ⟨hle, hz.2⟩ hle
  have hscaled : Real.cos z - a * c - Real.sqrt (1 - a ^ 2) ≤ -a * z := by
    dsimp [h] at hmax; rw [hcos_c] at hmax; linarith
  calc Real.cos z / a - Real.arcsin a - Real.sqrt (1 - a ^ 2) / a
      = (Real.cos z - a * c - Real.sqrt (1 - a ^ 2)) / a := by
        dsimp [c]; field_simp [ha.1.ne']
    _ ≤ (-a * z) / a := div_le_div_of_nonneg_right hscaled ha.1.le
    _ = -z := by rw [neg_mul, neg_div, mul_div_cancel_left₀ z ha.1.ne']

private lemma neg_two_div_pi_mul_le_cos_sub_one {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    -(2 / Real.pi * z) ≤ Real.cos z - 1 := by
  have hsin := Real.mul_le_sin (sub_nonneg.mpr hz.2) (sub_le_self (Real.pi / 2) hz.1)
  rw [Real.sin_pi_div_two_sub] at hsin
  have hid : 2 / Real.pi * (Real.pi / 2 - z) = 1 - 2 / Real.pi * z := by
    field_simp [Real.pi_ne_zero]
  linarith

/-- **IPM representation of total variation (`Appendix C`)**:
`(Real.pi / 2) * (tvDist PPos PNeg / 2)` equals the supremum of
`(∫ x, v' x ∂PPos) + ∫ x, -v' x ∂PNeg` over all measurable `v' : 𝒳 → [0, π / 2]`. -/
theorem pi_div_two_mul_half_tvDist_eq_sSup (PPos PNeg : Measure 𝒳)
    [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg] :
    (Real.pi / 2) * (tvDist PPos PNeg / 2) =
      sSup ((fun v' : 𝒳 → ℝ ↦ (∫ x, v' x ∂PPos) + ∫ x, -v' x ∂PNeg) ''
        {v' : 𝒳 → ℝ | Measurable v' ∧ ∀ x, v' x ∈ Set.Icc (0 : ℝ) (Real.pi / 2)}) := by
  let ℱ : Set (𝒳 → ℝ) := {v' : 𝒳 → ℝ | Measurable v' ∧ ∀ x, v' x ∈ Set.Icc (0 : ℝ) (Real.pi / 2)}
  let np := npTest PNeg PPos 1 0
  have hnp_rand : IsRandomizedTest np :=
    isRandomizedTest_npTest PNeg PPos 1 (left_mem_Icc.mpr zero_le_one)
  have hnp_tv := errorSum_npTest_one_zero_eq_one_sub_half_tvDist PNeg PPos
  have hnp_gap : testPower np PPos - testPower np PNeg = tvDist PPos PNeg / 2 := by
    rw [tvDist_comm]
    change testPower np PNeg + (1 - testPower np PPos) = 1 - 1 / 2 * tvDist PNeg PPos at hnp_tv
    linarith
  have hbdd : ∀ y ∈ (fun v' : 𝒳 → ℝ ↦ (∫ x, v' x ∂PPos) + ∫ x, -v' x ∂PNeg) '' ℱ,
      y ≤ (Real.pi / 2) * (tvDist PPos PNeg / 2) := by
    rintro _ ⟨v', hv', rfl⟩
    let φ : 𝒳 → ℝ := fun x ↦ (2 / Real.pi) * v' x
    have hφ_rand : IsRandomizedTest φ := isRandomizedTest_iff.mpr
      ⟨measurable_const.mul hv'.1, fun x ↦
        ⟨mul_nonneg (by positivity) (hv'.2 x).1,
         calc (2 / Real.pi) * v' x ≤ (2 / Real.pi) * (Real.pi / 2) :=
               mul_le_mul_of_nonneg_left (hv'.2 x).2 (by positivity)
           _ = 1 := by field_simp [Real.pi_ne_zero]⟩⟩
    have hpi_v : ∀ x, v' x = (Real.pi / 2) * φ x := fun x ↦ by
      dsimp [φ]; field_simp [Real.pi_ne_zero]
    have hex := npTest_excess_power_le PNeg PPos 1 (left_mem_Icc.mpr zero_le_one) hφ_rand
    rw [one_mul] at hex
    have hφ_le : testPower φ PPos - testPower φ PNeg ≤ tvDist PPos PNeg / 2 := by
      rw [← hnp_gap]; linarith
    have hint_neg : (∫ x, -v' x ∂PNeg) = -(∫ x, v' x ∂PNeg) := integral_neg v'
    have hscale : (∫ x, v' x ∂PPos) + ∫ x, -v' x ∂PNeg =
        (Real.pi / 2) * (testPower φ PPos - testPower φ PNeg) := by
      rw [hint_neg, testPower_def, testPower_def]
      simp_rw [hpi_v, integral_const_mul]; ring
    change (∫ x, v' x ∂PPos) + ∫ x, -v' x ∂PNeg ≤ (Real.pi / 2) * (tvDist PPos PNeg / 2)
    rw [hscale]
    exact mul_le_mul_of_nonneg_left hφ_le Real.pi_div_two_pos.le
  have hne : ((fun v' : 𝒳 → ℝ ↦ (∫ x, v' x ∂PPos) + ∫ x, -v' x ∂PNeg) '' ℱ).Nonempty :=
    ⟨_, fun _ ↦ 0, ⟨measurable_const, fun _ ↦ ⟨le_rfl, Real.pi_div_two_pos.le⟩⟩, rfl⟩
  refine le_antisymm ?_ (csSup_le hne hbdd)
  let vStar' : 𝒳 → ℝ := fun x ↦ (Real.pi / 2) * np x
  have hvStar'_mem : vStar' ∈ ℱ :=
    ⟨measurable_const.mul hnp_rand.measurable, fun x ↦
      ⟨mul_nonneg Real.pi_div_two_pos.le (hnp_rand.nonneg x),
        mul_le_of_le_one_right Real.pi_div_two_pos.le (hnp_rand.le_one x)⟩⟩
  have heq_val : (∫ x, vStar' x ∂PPos) + ∫ x, -vStar' x ∂PNeg =
      (Real.pi / 2) * (tvDist PPos PNeg / 2) := by
    rw [integral_neg]
    change (∫ x, (Real.pi / 2) * np x ∂PPos) + -(∫ x, (Real.pi / 2) * np x ∂PNeg) = _
    rw [← sub_eq_add_neg, integral_const_mul, integral_const_mul, ← mul_sub]
    rw [← testPower_def np PPos, ← testPower_def np PNeg, hnp_gap]
  rw [← heq_val]
  exact le_csSup ⟨(Real.pi / 2) * (tvDist PPos PNeg / 2), hbdd⟩ ⟨vStar', hvStar'_mem, rfl⟩

/-- **Proposition 3, upper bound (`\label{thm:prop.TVbound}`)**:
`tvDist PPos PNeg / 2 ≤ dataRocArcLength ν pPos pNeg - 1`. -/
theorem half_tvDist_le_dataRocArcLength_sub_one {ν : Measure 𝒳}
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {pPos pNeg : 𝒳 → ℝ}
    (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg) :
    tvDist PPos PNeg / 2 ≤ dataRocArcLength ν pPos pNeg - 1 := by
  have hipm := pi_div_two_mul_half_tvDist_eq_sSup PPos PNeg
  let ℱ : Set (𝒳 → ℝ) := {v' : 𝒳 → ℝ | Measurable v' ∧ ∀ x, v' x ∈ Set.Icc (0 : ℝ) (Real.pi / 2)}
  have hpi_pos : 0 < Real.pi / 2 := Real.pi_div_two_pos
  have hscaled : tvDist PPos PNeg / 2 =
      (2 / Real.pi) * sSup ((fun v' : 𝒳 → ℝ ↦ (∫ x, v' x ∂PPos) + ∫ x, -v' x ∂PNeg) '' ℱ) := by
    rw [← hipm]; field_simp [Real.pi_ne_zero]
  have hne : ((fun v' : 𝒳 → ℝ ↦ (∫ x, v' x ∂PPos) + ∫ x, -v' x ∂PNeg) '' ℱ).Nonempty :=
    ⟨_, fun _ ↦ 0, ⟨measurable_const, fun _ ↦ ⟨le_rfl, Real.pi_div_two_pos.le⟩⟩, rfl⟩
  rw [hscaled]
  rw [show (2 / Real.pi) * sSup ((fun v' ↦ (∫ x, v' x ∂PPos) + ∫ x, -v' x ∂PNeg) '' ℱ) ≤
      dataRocArcLength ν pPos pNeg - 1 ↔
      sSup ((fun v' ↦ (∫ x, v' x ∂PPos) + ∫ x, -v' x ∂PNeg) '' ℱ) ≤
        (Real.pi / 2) * (dataRocArcLength ν pPos pNeg - 1) by
    constructor <;> intro h
    · calc sSup ((fun v' ↦ (∫ x, v' x ∂PPos) + ∫ x, -v' x ∂PNeg) '' ℱ)
          = (Real.pi / 2) * ((2 / Real.pi) *
              sSup ((fun v' ↦ (∫ x, v' x ∂PPos) + ∫ x, -v' x ∂PNeg) '' ℱ)) := by
              field_simp [Real.pi_ne_zero]
        _ ≤ (Real.pi / 2) * (dataRocArcLength ν pPos pNeg - 1) :=
              mul_le_mul_of_nonneg_left h hpi_pos.le
    · calc (2 / Real.pi) * sSup ((fun v' ↦ (∫ x, v' x ∂PPos) + ∫ x, -v' x ∂PNeg) '' ℱ)
          ≤ (2 / Real.pi) * ((Real.pi / 2) * (dataRocArcLength ν pPos pNeg - 1)) :=
              mul_le_mul_of_nonneg_left h (by positivity)
        _ = dataRocArcLength ν pPos pNeg - 1 := by field_simp [Real.pi_ne_zero]]
  refine csSup_le hne ?_
  rintro _ ⟨v', hv', rfl⟩
  have hv'_intPos : Integrable v' PPos :=
    Integrable.of_mem_Icc 0 (Real.pi / 2) hv'.1.aemeasurable (ae_of_all _ hv'.2)
  have hv'_intNeg : Integrable v' PNeg :=
    Integrable.of_mem_Icc 0 (Real.pi / 2) hv'.1.aemeasurable (ae_of_all _ hv'.2)
  have hsin_int : Integrable (fun x ↦ Real.sin (v' x)) PPos :=
    Integrable.of_mem_Icc (-1) 1 (Real.continuous_sin.measurable.comp hv'.1).aemeasurable
      (ae_of_all _ fun x ↦ ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
  have hcos1_int : Integrable (fun x ↦ Real.cos (v' x)) PNeg :=
    Integrable.of_mem_Icc (-1) 1 (Real.continuous_cos.measurable.comp hv'.1).aemeasurable
      (ae_of_all _ fun x ↦ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  have hcos_int : Integrable (fun x ↦ Real.cos (v' x) - 1) PNeg :=
    hcos1_int.sub (integrable_const 1)
  have h1 : (2 / Real.pi) * (∫ x, v' x ∂PPos) ≤ ∫ x, Real.sin (v' x) ∂PPos := by
    rw [← integral_const_mul]
    exact integral_mono (hv'_intPos.const_mul (2 / Real.pi)) hsin_int fun x ↦
      Real.mul_le_sin (hv'.2 x).1 (hv'.2 x).2
  have h2 : (2 / Real.pi) * (∫ x, -v' x ∂PNeg) ≤ (∫ x, Real.cos (v' x) ∂PNeg) - 1 := by
    rw [← integral_const_mul]
    have hmono := integral_mono (hv'_intNeg.neg.const_mul (2 / Real.pi)) hcos_int fun x ↦ by
      simpa [mul_neg] using neg_two_div_pi_mul_le_cos_sub_one (hv'.2 x)
    have hrhs : ∫ x, Real.cos (v' x) - 1 ∂PNeg = (∫ x, Real.cos (v' x) ∂PNeg) - 1 := by
      rw [integral_sub hcos1_int (integrable_const 1), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    exact hmono.trans_eq hrhs
  have hvar := variationalArcObj_le_dataRocArcLength hPPos hPNeg hpPos_m hpNeg_m hpPos_nn hpNeg_nn
    hv'.1
  rw [variationalArcObj_apply] at hvar
  calc (∫ x, v' x ∂PPos) + ∫ x, -v' x ∂PNeg
      = (Real.pi / 2) * ((2 / Real.pi) * (∫ x, v' x ∂PPos) +
          (2 / Real.pi) * (∫ x, -v' x ∂PNeg)) := by field_simp [Real.pi_ne_zero]
    _ ≤ (Real.pi / 2) * ((∫ x, Real.sin (v' x) ∂PPos) + ((∫ x, Real.cos (v' x) ∂PNeg) - 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hpi_pos.le
    _ ≤ (Real.pi / 2) * (dataRocArcLength ν pPos pNeg - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hpi_pos.le

/-- **Proposition 3, parameterized lower bound (`\label{thm:prop.TVbound}`)**: for every
`a ∈ Set.Ioc 0 1`,
`(2 / π) * ((dataRocArcLength ν pPos pNeg - 2 * √(1 - a ^ 2)) / a + arccos a - arcsin a) ≤
  tvDist PPos PNeg / 2`. -/
theorem lower_bound_le_half_tvDist_of_mem_Ioc {ν : Measure 𝒳}
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {pPos pNeg : 𝒳 → ℝ}
    (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg)
    {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    (2 / Real.pi) * ((dataRocArcLength ν pPos pNeg - 2 * Real.sqrt (1 - a ^ 2)) / a +
        Real.arccos a - Real.arcsin a) ≤
      tvDist PPos PNeg / 2 := by
  let ℱ : Set (𝒳 → ℝ) := {v' : 𝒳 → ℝ | Measurable v' ∧ ∀ x, v' x ∈ Set.Icc (0 : ℝ) (Real.pi / 2)}
  have hipm := pi_div_two_mul_half_tvDist_eq_sSup PPos PNeg
  have hbdd_top : ∀ y ∈ (fun v' : 𝒳 → ℝ ↦ (∫ x, v' x ∂PPos) + ∫ x, -v' x ∂PNeg) '' ℱ,
      y ≤ Real.pi / 2 := by
    rintro _ ⟨v', hv', rfl⟩
    have h1 : Integrable v' PPos :=
      Integrable.of_mem_Icc 0 (Real.pi / 2) hv'.1.aemeasurable (ae_of_all _ hv'.2)
    have h2 : Integrable (fun x ↦ -v' x) PNeg :=
      (Integrable.of_mem_Icc 0 (Real.pi / 2) hv'.1.aemeasurable (ae_of_all _ hv'.2)).neg
    calc (∫ x, v' x ∂PPos) + ∫ x, -v' x ∂PNeg
        ≤ (∫ _x, Real.pi / 2 ∂PPos) + ∫ _x, (0 : ℝ) ∂PNeg :=
          add_le_add (integral_mono h1 (integrable_const _) fun x ↦ (hv'.2 x).2)
            (integral_mono h2 (integrable_const _) fun x ↦ neg_nonpos.mpr (hv'.2 x).1)
      _ = Real.pi / 2 := by simp
  have hbdd : ∀ y ∈ (fun v' : 𝒳 → ℝ ↦ (∫ x, v' x ∂PPos) + ∫ x, -v' x ∂PNeg) '' ℱ,
      y ≤ (Real.pi / 2) * (tvDist PPos PNeg / 2) := fun y hy ↦
    (le_csSup ⟨Real.pi / 2, hbdd_top⟩ hy).trans_eq hipm.symm
  let c : ℝ := Real.arccos a - Real.arcsin a - 2 * Real.sqrt (1 - a ^ 2) / a
  have hstep : ∀ v' ∈ ℱ,
      variationalArcObj PPos PNeg v' / a + c ≤ (Real.pi / 2) * (tvDist PPos PNeg / 2) := by
    intro v' hv'
    have hsin_int : Integrable (fun x ↦ Real.sin (v' x)) PPos :=
      Integrable.of_mem_Icc (-1) 1 (Real.continuous_sin.measurable.comp hv'.1).aemeasurable
        (ae_of_all _ fun x ↦ ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
    have hcos_int : Integrable (fun x ↦ Real.cos (v' x)) PNeg :=
      Integrable.of_mem_Icc (-1) 1 (Real.continuous_cos.measurable.comp hv'.1).aemeasurable
        (ae_of_all _ fun x ↦ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
    have hv'_intPos : Integrable v' PPos :=
      Integrable.of_mem_Icc 0 (Real.pi / 2) hv'.1.aemeasurable (ae_of_all _ hv'.2)
    have hv'_intNeg : Integrable (fun x ↦ -v' x) PNeg :=
      (Integrable.of_mem_Icc 0 (Real.pi / 2) hv'.1.aemeasurable (ae_of_all _ hv'.2)).neg
    have h1 : (∫ x, Real.sin (v' x) ∂PPos) / a + (Real.arccos a - Real.sqrt (1 - a ^ 2) / a) ≤
        ∫ x, v' x ∂PPos := by
      have hm := integral_mono ((hsin_int.div_const a).add
        (integrable_const (Real.arccos a - Real.sqrt (1 - a ^ 2) / a))) hv'_intPos
        fun x ↦ by dsimp only [Pi.add_apply]; linarith [sin_div_add_arccos_sub_le ha (hv'.2 x)]
      have hl : ∫ x, (fun x ↦ Real.sin (v' x) / a +
          (Real.arccos a - Real.sqrt (1 - a ^ 2) / a)) x ∂PPos =
          (∫ x, Real.sin (v' x) ∂PPos) / a + (Real.arccos a - Real.sqrt (1 - a ^ 2) / a) := by
        rw [integral_add (hsin_int.div_const a) (integrable_const _), integral_div, integral_const,
          probReal_univ, smul_eq_mul, one_mul]
      exact hl ▸ hm
    have h2 : (∫ x, Real.cos (v' x) ∂PNeg) / a - (Real.arcsin a + Real.sqrt (1 - a ^ 2) / a) ≤
        ∫ x, -v' x ∂PNeg := by
      have hm := integral_mono ((hcos_int.div_const a).sub
        (integrable_const (Real.arcsin a + Real.sqrt (1 - a ^ 2) / a))) hv'_intNeg
        fun x ↦ by dsimp only [Pi.sub_apply]; linarith [cos_div_sub_arcsin_sub_le ha (hv'.2 x)]
      have hl : ∫ x, (fun x ↦ Real.cos (v' x) / a -
          (Real.arcsin a + Real.sqrt (1 - a ^ 2) / a)) x ∂PNeg =
          (∫ x, Real.cos (v' x) ∂PNeg) / a - (Real.arcsin a + Real.sqrt (1 - a ^ 2) / a) := by
        rw [integral_sub (hcos_int.div_const a) (integrable_const _), integral_div, integral_const,
          probReal_univ, smul_eq_mul, one_mul]
      exact hl ▸ hm
    have hsup : (∫ x, v' x ∂PPos) + ∫ x, -v' x ∂PNeg ≤ (Real.pi / 2) * (tvDist PPos PNeg / 2) :=
      hbdd _ ⟨v', hv', rfl⟩
    have hc_eq : variationalArcObj PPos PNeg v' / a + c =
        ((∫ x, Real.sin (v' x) ∂PPos) / a + (Real.arccos a - Real.sqrt (1 - a ^ 2) / a)) +
          ((∫ x, Real.cos (v' x) ∂PNeg) / a - (Real.arcsin a + Real.sqrt (1 - a ^ 2) / a)) := by
      rw [variationalArcObj_apply]; dsimp [c]; ring
    linarith
  have harc_bd :
      dataRocArcLength ν pPos pNeg / a + c ≤ (Real.pi / 2) * (tvDist PPos PNeg / 2) := by
    rw [dataRocArcLength_eq_sSup_variationalArcObj hPPos hPNeg hpPos_m hpNeg_m hpPos_nn hpNeg_nn]
    have hne_arc : (variationalArcObj PPos PNeg '' ℱ).Nonempty :=
      ⟨_, fun _ ↦ 0, ⟨measurable_const, fun _ ↦ ⟨le_rfl, Real.pi_div_two_pos.le⟩⟩, rfl⟩
    have hsup_le : sSup (variationalArcObj PPos PNeg '' ℱ) ≤
        ((Real.pi / 2) * (tvDist PPos PNeg / 2) - c) * a := by
      refine csSup_le hne_arc ?_
      rintro _ ⟨v', hv', rfl⟩
      exact (div_le_iff₀ ha.1).mp (by linarith [hstep v' hv'])
    have hdiv_le := (div_le_iff₀ ha.1).mpr hsup_le
    linarith
  have hrew : (2 / Real.pi) * ((dataRocArcLength ν pPos pNeg - 2 * Real.sqrt (1 - a ^ 2)) / a +
      Real.arccos a - Real.arcsin a) =
      (2 / Real.pi) * (dataRocArcLength ν pPos pNeg / a + c) := by
    dsimp [c]; ring
  rw [hrew]
  calc (2 / Real.pi) * (dataRocArcLength ν pPos pNeg / a + c)
      ≤ (2 / Real.pi) * ((Real.pi / 2) * (tvDist PPos PNeg / 2)) :=
        mul_le_mul_of_nonneg_left harc_bd (by positivity)
    _ = tvDist PPos PNeg / 2 := by field_simp [Real.pi_ne_zero]

/-- **Proposition 3, `sSup` lower bound (`\label{thm:prop.TVbound}`)**:
the supremum over `a ∈ Set.Ioc 0 1` of the lower bound in `lower_bound_le_half_tvDist_of_mem_Ioc`
is at most `tvDist PPos PNeg / 2`. -/
theorem sSup_lower_bound_le_half_tvDist {ν : Measure 𝒳}
    {PPos PNeg : Measure 𝒳} [IsProbabilityMeasure PPos] [IsProbabilityMeasure PNeg]
    {pPos pNeg : 𝒳 → ℝ}
    (hPPos : PPos = ν.withDensity fun x ↦ ENNReal.ofReal (pPos x))
    (hPNeg : PNeg = ν.withDensity fun x ↦ ENNReal.ofReal (pNeg x))
    (hpPos_m : AEMeasurable pPos ν) (hpNeg_m : AEMeasurable pNeg ν)
    (hpPos_nn : 0 ≤ᵐ[ν] pPos) (hpNeg_nn : 0 ≤ᵐ[ν] pNeg) :
    sSup ((fun a : ℝ ↦ (2 / Real.pi) *
        ((dataRocArcLength ν pPos pNeg - 2 * Real.sqrt (1 - a ^ 2)) / a +
          Real.arccos a - Real.arcsin a)) '' Set.Ioc (0 : ℝ) 1) ≤
      tvDist PPos PNeg / 2 := by
  refine csSup_le ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  exact lower_bound_le_half_tvDist_of_mem_Ioc hPPos hPNeg hpPos_m hpNeg_m hpPos_nn hpNeg_nn ha

end TotalVariationBounds

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

private lemma withDensity_uniformDensity_eq {a b : ℝ} :
    volume.withDensity (fun x ↦ ENNReal.ofReal (Set.indicator (Set.Ioc a b) (fun _ ↦ 1) x)) =
      volume.restrict (Set.Ioc a b) := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.restrict_apply hs]
  have heq : (fun x ↦ ENNReal.ofReal (Set.indicator (Set.Ioc a b) (fun _ ↦ 1) x)) =
      Set.indicator (Set.Ioc a b) (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x; by_cases hx : x ∈ Set.Ioc a b <;> simp [hx]
  rw [heq, setLIntegral_indicator measurableSet_Ioc, setLIntegral_one, Set.inter_comm]

/-- **Tight TV upper bound witness (`1 = 2 - 1`)**: for disjoint uniform densities on `(0, 1]` and
`(1, 2]`, `tvDist / 2 = 1`, `dataRocArcLength = 2`, Eq. (5) equals `2`, and Proposition 3's upper
bound is attained with equality (`1 = 2 - 1`). -/
theorem uniform_disjoint_variational_tvBound :
    let PPos : Measure ℝ := volume.restrict (Set.Ioc 0 1)
    let PNeg : Measure ℝ := volume.restrict (Set.Ioc 1 2)
    let u₀ : ℝ → ℝ := Set.indicator (Set.Ioc 0 1) (fun _ ↦ 1)
    let u₁ : ℝ → ℝ := Set.indicator (Set.Ioc 1 2) (fun _ ↦ 1)
    IsProbabilityMeasure PPos ∧ IsProbabilityMeasure PNeg ∧
      tvDist PPos PNeg / 2 = 1 ∧
      dataRocArcLength volume u₀ u₁ = 2 ∧
      sSup (variationalArcObj PPos PNeg ''
        {v : ℝ → ℝ | Measurable v ∧ ∀ x, v x ∈ Set.Icc (0 : ℝ) (Real.pi / 2)}) = 2 ∧
      tvDist PPos PNeg / 2 = dataRocArcLength volume u₀ u₁ - 1 ∧
      (2 / Real.pi) * ((2 - 2 * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) / (1 / 2) +
        Real.arccos (1 / 2) - Real.arcsin (1 / 2)) ≤ tvDist PPos PNeg / 2 := by
  let PPos : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let PNeg : Measure ℝ := volume.restrict (Set.Ioc 1 2)
  let u₀ : ℝ → ℝ := Set.indicator (Set.Ioc 0 1) (fun _ ↦ 1)
  let u₁ : ℝ → ℝ := Set.indicator (Set.Ioc 1 2) (fun _ ↦ 1)
  have hPPos_prob : IsProbabilityMeasure PPos := ⟨by simp [PPos]⟩
  have hPNeg_prob : IsProbabilityMeasure PNeg := ⟨by
    simp only [PNeg, Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num⟩
  have hPPos_wd : PPos = volume.withDensity fun x ↦ ENNReal.ofReal (u₀ x) :=
    withDensity_uniformDensity_eq.symm
  have hPNeg_wd : PNeg = volume.withDensity fun x ↦ ENNReal.ofReal (u₁ x) :=
    withDensity_uniformDensity_eq.symm
  have hu₀_int : Integrable u₀ :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc
  have hu₁_int : Integrable u₁ :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc
  have hu₀_val : ∫ x, u₀ x = 1 := by
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le zero_le_one, sub_zero]
  have hu₁_val : ∫ x, u₁ x = 1 := by
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 2)]; norm_num
  have hlen : dataRocArcLength volume u₀ u₁ = 2 := by
    refine dataRocArcLength_eq_two_of_ae_mul_eq_zero hu₀_int hu₁_int
      (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      hu₀_val hu₁_val (ae_of_all _ fun x ↦ ?_)
    by_cases h1 : x ∈ Set.Ioc (0 : ℝ) 1
    · have h2 : x ∉ Set.Ioc (1 : ℝ) 2 := fun h ↦ not_lt_of_ge h1.2 h.1
      simp [u₀, u₁, h1, h2]
    · simp [u₀, h1]
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioc 1 2) := Set.disjoint_left.mpr fun x h1 h2 ↦
    not_lt_of_ge h1.2 h2.1
  have hetv : etvDist PPos PNeg = 2 := by
    rw [etvDist_eq_two_mul_iSup_sub (by simp)]
    have hsup : ⨆ (A : Set ℝ) (_ : MeasurableSet A), PPos A - PNeg A = 1 := by
      refine le_antisymm (iSup₂_le fun A _ ↦ tsub_le_self.trans (prob_le_one)) ?_
      refine (le_iSup₂ (f := fun (A : Set ℝ) (_ : MeasurableSet A) ↦ PPos A - PNeg A)
        (Set.Ioc 0 1) measurableSet_Ioc).trans' ?_
      have h1 : PPos (Set.Ioc 0 1) = 1 := by simp [PPos]
      have h2 : PNeg (Set.Ioc 0 1) = 0 := by
        simp [PNeg, Measure.restrict_apply measurableSet_Ioc, hdisj.inter_eq]
      rw [h1, h2, tsub_zero]
    rw [hsup, mul_one]
  have htv : tvDist PPos PNeg / 2 = 1 := by
    rw [tvDist, hetv, ENNReal.toReal_ofNat]; norm_num
  have hvar := dataRocArcLength_eq_sSup_variationalArcObj hPPos_wd hPNeg_wd
    (measurable_const.indicator measurableSet_Ioc).aemeasurable
    (measurable_const.indicator measurableSet_Ioc).aemeasurable
    (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hlo := lower_bound_le_half_tvDist_of_mem_Ioc hPPos_wd hPNeg_wd
    (measurable_const.indicator measurableSet_Ioc).aemeasurable
    (measurable_const.indicator measurableSet_Ioc).aemeasurable
    (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (a := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hlen] at hlo hvar
  exact ⟨hPPos_prob, hPNeg_prob, htv, hlen, hvar.symm, by rw [htv, hlen]; norm_num, hlo⟩

/-- **Identical-distribution TV witness (`0 ≤ √2 - 1`)**: for identical uniform laws on `(0, 1]`,
`tvDist = 0`, `dataRocArcLength = √2`, and the Proposition 3 lower bound at `a = 1 / √2` equals `0`
(tight against `tvDist / 2 = 0`). -/
theorem uniform_self_variational_tvBound :
    let P : Measure ℝ := volume.restrict (Set.Ioc 0 1)
    let u₀ : ℝ → ℝ := Set.indicator (Set.Ioc 0 1) (fun _ ↦ 1)
    IsProbabilityMeasure P ∧
      tvDist P P / 2 = 0 ∧
      dataRocArcLength volume u₀ u₀ = Real.sqrt 2 ∧
      (2 / Real.pi) * ((Real.sqrt 2 - 2 * Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2)) /
        (1 / Real.sqrt 2) + Real.arccos (1 / Real.sqrt 2) - Real.arcsin (1 / Real.sqrt 2)) = 0 ∧
      0 ≤ Real.sqrt 2 - 1 := by
  let P : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let u₀ : ℝ → ℝ := Set.indicator (Set.Ioc 0 1) (fun _ ↦ 1)
  have hP_prob : IsProbabilityMeasure P := ⟨by simp [P]⟩
  have htv : tvDist P P / 2 = 0 := by simp [tvDist_self]
  have hu₀_val : ∫ x, u₀ x = 1 := by
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le zero_le_one, sub_zero]
  have hlen : dataRocArcLength volume u₀ u₀ = Real.sqrt 2 :=
    dataRocArcLength_eq_sqrt_two_of_ae_eq EventuallyEq.rfl
      (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x) hu₀_val
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have h1mz : 1 - (1 / Real.sqrt 2) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
    rw [div_pow, hsq2]; norm_num
  have hnum : Real.sqrt 2 - 2 * Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2) = 0 := by
    rw [h1mz, Real.sqrt_sq (by positivity)]
    field_simp [hsqrt2_pos.ne']; linarith [hsq2]
  have harc_eq : Real.arccos (1 / Real.sqrt 2) - Real.arcsin (1 / Real.sqrt 2) = 0 := by
    have hcos_pi4 : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
      rw [Real.cos_pi_div_four]; field_simp [hsqrt2_pos.ne']; rw [hsq2]
    have hsin_pi4 : Real.sin (Real.pi / 4) = 1 / Real.sqrt 2 := by
      rw [Real.sin_pi_div_four]; field_simp [hsqrt2_pos.ne']; rw [hsq2]
    have hacos : Real.arccos (1 / Real.sqrt 2) = Real.pi / 4 := by
      rw [← hcos_pi4, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    have hasin : Real.arcsin (1 / Real.sqrt 2) = Real.pi / 4 := by
      rw [← hsin_pi4, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [hacos, hasin, sub_self]
  have hzero : (2 / Real.pi) * ((Real.sqrt 2 - 2 * Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2)) /
      (1 / Real.sqrt 2) + Real.arccos (1 / Real.sqrt 2) - Real.arcsin (1 / Real.sqrt 2)) = 0 := by
    rw [hnum, zero_div, zero_add, harc_eq, mul_zero]
  have hsub : 0 ≤ Real.sqrt 2 - 1 := by
    have : (1 : ℝ) ≤ Real.sqrt 2 := by simp
    linarith
  exact ⟨hP_prob, htv, hlen, hzero, hsub⟩

end Witnesses

end Papers.arxiv_2110_09651
