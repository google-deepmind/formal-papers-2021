module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masanari Kimura, Hideitsu Hino,
   "$\alpha$-Geodesical Skew Divergence", arXiv:2103.17060 (v4),
   https://arxiv.org/abs/2103.17060, DOI: https://doi.org/10.3390/e23050528. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_17060.Interpolation

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Properties, Limits, Bounds, and Errata of $\alpha$-Geodesical Skew Divergence

Formalization of Section 3 (`preprint.tex` lines 525–723) and the $\alpha = 3$ formula erratum
(`preprint.tex` line 496) of Kimura and Hino, *$\alpha$-Geodesical Skew Divergence*,
`arXiv:2103.17060v4`, under standard Lean axioms.

## Source correspondence & errata

- Prop. 3.1 (`preprint.tex` L528–550): non-negativity (`skewIntegral_nonneg` at $\alpha = -1$,
  `alphaGeodesicSkewDiv_nonneg`) for $\alpha \ge -1, \lambda \in [0, 1]$, indiscernibles for
  $\lambda \in (0, 1]$, and negative witness at $\alpha = -3 < -1$.
- Props. 3.2–3.4 (`preprint.tex` L552–606): asymmetry, non-centrosymmetry, and
  $\alpha$-monotonicity.
- Prop. 3.5 & line 496 errata: subadditivity in $\alpha$ (`preprint.tex` L610–620) fails at
  $\alpha = \beta = 1, \lambda = 1/10$, and `preprint.tex` line 496 fails at $\lambda = 1/2$;
  conditional subadditivity holds for $-1 \le \beta \le 0$.
- Prop. 3.6, Lemmas 3.1–3.2, Props. 3.7–3.8 (`preprint.tex` L622–722): continuity, repaired
  $\alpha \to \pm\infty$ limits on $\lambda \in (0, 1)$ with endpoint counterexamples at
  $\lambda \in \{0, 1\}$ (fixing L673's typo), and global sandwich bounds.
-/

public section

open MeasureTheory InformationTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_17060

section Helpers

private theorem mul_log_div_max_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    -b ≤ a * Real.log (a / max a b) ∧ a * Real.log (a / max a b) ≤ 0 := by
  have hM : 0 < max a b := lt_max_iff.mpr (Or.inl ha)
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos ha.le
    (Real.log_nonpos (div_pos ha hM).le ((div_le_one hM).mpr (le_max_left a b)))
  have hneg : -(a * Real.log (a / max a b)) = a * Real.log (max a b / a) := by
    rw [← mul_neg, ← Real.log_inv, inv_div]
  have hprod : a * (max a b / a - 1) ≤ b := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ ha.ne']
    linarith [show max a b ≤ a + b from max_le (by linarith) (by linarith)]
  have hlower : -(a * Real.log (a / max a b)) ≤ b :=
    hneg ▸ (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hM ha)) ha.le).trans
      hprod
  exact ⟨by linarith, hnonpos⟩

private theorem alphaGeodesicSkewIntegrand_mono_alpha {X : Type*} {lam α α' : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1) (hα : α' ≤ α) {p q : X → ℝ} (hp : ∀ x, 0 < p x)
    (hq : ∀ x, 0 < q x) (x : X) :
    alphaGeodesicSkewIntegrand α' lam p q x ≤ alphaGeodesicSkewIntegrand α lam p q x := by
  have hf_pos := fInterp_pos hlam α (hp x) (hq x)
  rw [alphaGeodesicSkewIntegrand_apply, alphaGeodesicSkewIntegrand_apply]
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos (hp x) (fInterp_pos hlam α' (hp x) (hq x)))
      (div_le_div_of_nonneg_left (hp x).le hf_pos (fInterp_anti_alpha hlam hα (hp x) (hq x))))
    (hp x).le

private theorem alphaGeodesicSkewDiv_mono_kl {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) {α α' : ℝ} (hα : α' ≤ α) {p q : PosProbDensity μ}
    (hfin : klDivergence p.toNonneg q ≠ ∞) :
    alphaGeodesicSkewDiv α' lam p q ≤ alphaGeodesicSkewDiv α lam p q := by
  rw [alphaGeodesicSkewDiv_eq_integral_integrand, alphaGeodesicSkewDiv_eq_integral_integrand]
  exact integral_mono (integrable_alphaGeodesicSkewIntegrand_of_kl_ne_top α' hlam hfin)
    (integrable_alphaGeodesicSkewIntegrand_of_kl_ne_top α hlam hfin)
    (alphaGeodesicSkewIntegrand_mono_alpha hlam hα p.pos q.pos)

private theorem alphaGeodesicSkewDiv_mono_lt_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {lam : ℝ} (hlam : lam ∈ Ico (0 : ℝ) 1) {α α' : ℝ} (hα : α' ≤ α)
    (hα1 : α < 1) (p q : PosProbDensity μ) :
    alphaGeodesicSkewDiv α' lam p q ≤ alphaGeodesicSkewDiv α lam p q := by
  rw [alphaGeodesicSkewDiv_eq_integral_integrand, alphaGeodesicSkewDiv_eq_integral_integrand]
  exact integral_mono
    (integrable_alphaGeodesicSkewIntegrand_of_lt_one (hα.trans_lt hα1) hlam p q)
    (integrable_alphaGeodesicSkewIntegrand_of_lt_one hα1 hlam p q)
    (alphaGeodesicSkewIntegrand_mono_alpha ⟨hlam.1, hlam.2.le⟩ hα p.pos q.pos)

private theorem abs_alphaGeodesicSkewIntegrand_le_of_lt_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {α₁ lam₁ : ℝ} (hα₁ : α₁ < 1) (hlam₁_lt : lam₁ < 1) {α lam : ℝ}
    (hα : α ≤ α₁) (hlam_nn : 0 ≤ lam) (hlam_le : lam ≤ lam₁) (p q : PosProbDensity μ)
    (x : X) :
    |alphaGeodesicSkewIntegrand α lam p q x| ≤
      q x + Real.log (((1 - lam₁) ^ (2 / (1 - α₁)))⁻¹) * p x := by
  have hlam_icc : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam_nn, hlam_le.trans hlam₁_lt.le⟩
  have h1lam₁ : 0 < 1 - lam₁ := sub_pos.mpr hlam₁_lt
  let u₁ : ℝ := (1 - α₁) / 2; let r₁ : ℝ := 2 / (1 - α₁); let c₁ : ℝ := (1 - lam₁) ^ r₁
  have hr₁ : 0 < r₁ := div_pos two_pos (sub_pos.mpr hα₁)
  have hur₁ : u₁ * r₁ = 1 := by dsimp [u₁, r₁]; field_simp [sub_ne_zero.mpr hα₁.ne']
  have hc₁ : 0 < c₁ := Real.rpow_pos_of_pos h1lam₁ r₁
  have hC₁ : 0 ≤ Real.log c₁⁻¹ := Real.log_nonneg ((one_le_inv₀ hc₁).mpr
    (Real.rpow_le_one h1lam₁.le (by linarith) hr₁.le))
  have hlow : -q x ≤ alphaGeodesicSkewIntegrand α lam p q x := by
    linarith [(alphaGeodesicSkewIntegrand_bounds hlam_icc (α := α) p.pos q.pos x).1,
      (mul_log_div_max_bounds (p.pos x) (q.nonneg x)).1]
  have hf_lower : c₁ * p x ≤ fInterp lam α (p x) (q x) := by
    have hpow := Real.rpow_le_rpow
      (mul_nonneg h1lam₁.le (Real.rpow_pos_of_pos (p.pos x) u₁).le)
      ((mul_le_mul_of_nonneg_right (show 1 - lam₁ ≤ 1 - lam by linarith)
          (Real.rpow_pos_of_pos (p.pos x) u₁).le).trans
        (le_add_of_nonneg_right (mul_nonneg hlam_nn (Real.rpow_pos_of_pos (q.pos x) u₁).le)))
      hr₁.le
    rw [Real.mul_rpow h1lam₁.le (Real.rpow_pos_of_pos (p.pos x) u₁).le,
      ← Real.rpow_mul (p.pos x).le, hur₁, Real.rpow_one,
      show ((1 - lam) * (p x) ^ u₁ + lam * (q x) ^ u₁) ^ r₁ = fInterp lam α₁ (p x) (q x) by
        rw [fInterp_def, fMeanGen_of_ne_one hα₁.ne, fMeanGen_of_ne_one hα₁.ne,
          fMeanGenInv_of_ne_one hα₁.ne]] at hpow
    exact hpow.trans (fInterp_anti_alpha hlam_icc hα (p.pos x) (q.pos x))
  have hdiv : p x / fInterp lam α (p x) (q x) ≤ c₁⁻¹ :=
    (div_le_div_of_nonneg_left (p.nonneg x) (mul_pos hc₁ (p.pos x)) hf_lower).trans_eq
      (by rw [mul_comm c₁ (p x), div_mul_eq_div_div, div_self (p.ne_zero x), one_div])
  have hup : alphaGeodesicSkewIntegrand α lam p q x ≤ Real.log c₁⁻¹ * p x := by
    rw [alphaGeodesicSkewIntegrand_apply]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log
      (div_pos (p.pos x) (fInterp_pos hlam_icc α (p.pos x) (q.pos x))) hdiv)
      (p.nonneg x)).trans_eq (mul_comm _ _)
  change _ ≤ q x + Real.log c₁⁻¹ * p x; rw [abs_le]
  exact ⟨by linarith [mul_nonneg hC₁ (p.nonneg x)], by linarith [q.nonneg x]⟩

private theorem integral_count_bool (f : Bool → ℝ) :
    ∫ x, f x ∂(Measure.count : Measure Bool) = f true + f false := by
  rw [integral_fintype Integrable.of_finite]; simp

private theorem klIntegral_bool {w₁ w₂ : ℝ} (hw₁0 : 0 < w₁) (hw₁1 : w₁ < 1)
    (hw₂0 : 0 < w₂) (hw₂1 : w₂ < 1) :
    klIntegral (Measure.count : Measure Bool)
        (boolPosDensity w₁ hw₁0 hw₁1) (boolPosDensity w₂ hw₂0 hw₂1) =
      w₁ * Real.log (w₁ / w₂) + (1 - w₁) * Real.log ((1 - w₁) / (1 - w₂)) := by
  rw [klIntegral_def, integral_count_bool]; simp

private theorem klIntegral_bool_quarter_half :
    klIntegral (Measure.count : Measure Bool)
        (boolPosDensity (4⁻¹ : ℝ) (by norm_num) (by norm_num))
        (boolPosDensity (2⁻¹ : ℝ) (by norm_num) (by norm_num)) =
      4⁻¹ * Real.log (27 / 16) := by
  rw [klIntegral_bool (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hpow := Real.log_pow (3 / 2 : ℝ) 3
  have hmul := Real.log_mul (show (2⁻¹ : ℝ) ≠ 0 by norm_num)
    (show ((3 / 2 : ℝ) ^ 3) ≠ 0 by norm_num)
  norm_num at hpow hmul ⊢; linarith

private theorem integral_strict_lt_of_le_of_ne_ae {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : ∀ x, f x ≤ g x) (hne : ¬ (f =ᵐ[μ] g)) : ∫ x, f x ∂μ < ∫ x, g x ∂μ := by
  have h_pos : 0 < ∫ x, (g x - f x) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ sub_nonneg.mpr (hle x)) (hg.sub hf)]
    by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0; apply hne
    filter_upwards [ae_iff.mpr (by simpa [Function.support] using h0)] with x hx
    exact (sub_eq_zero.mp hx).symm
  linarith [integral_sub hg hf]

end Helpers

section NonnegativityAndIndiscernibles

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Two strictly positive densities induce the same measure iff they agree $\mu$-a.e. -/
theorem PosProbDensity.toMeasure_eq_iff_ae_eq (p q : PosProbDensity μ) :
    p.toMeasure = q.toMeasure ↔ (p : X → ℝ) =ᵐ[μ] q := by
  constructor
  · intro h
    have hrn_self : q.toMeasure.rnDeriv q.toMeasure =ᵐ[q.toMeasure] 1 :=
      q.toMeasure.rnDeriv_self
    have hrn_pq := p.toNonneg.rnDeriv_toMeasure_ae_eq q
    simp only [PosProbDensity.toNonneg_apply, PosProbDensity.toNonneg_toMeasure] at hrn_pq
    have hae_q : (fun _ : X ↦ (1 : ℝ)) =ᵐ[q.toMeasure] fun x ↦ p x / q x := by
      filter_upwards [hrn_self, hrn_pq] with x hx1 hx2
      rw [← hx2, h, hx1, Pi.one_apply, ENNReal.toReal_one]
    filter_upwards [q.absolutelyContinuous_of_pos.ae_le hae_q] with x hx
    exact ((eq_div_iff (q.ne_zero x)).mp hx).symm.trans (one_mul (q x))
  · intro h
    rw [PosProbDensity.toMeasure_def, PosProbDensity.toMeasure_def]
    refine withDensity_congr_ae ?_; filter_upwards [h] with x hx; rw [hx]

/-- On `Measure.count`, two strictly positive densities induce the same measure iff equal. -/
theorem PosProbDensity.toMeasure_eq_iff_eq_of_count
    (p q : PosProbDensity (Measure.count : Measure X)) : p.toMeasure = q.toMeasure ↔ p = q := by
  rw [PosProbDensity.toMeasure_eq_iff_ae_eq]
  change (∀ᵐ x ∂Measure.count, p x = q x) ↔ p = q
  rw [Measure.ae_count_iff]
  exact ⟨fun h ↦ PosProbDensity.ext (funext h), fun h x ↦ by subst h; rfl⟩

/-- Nonnegativity of `skewIntegral` for $\lambda \in [0, 1)$. -/
theorem skewIntegral_nonneg {lam : ℝ} (hlam : lam ∈ Ico (0 : ℝ) 1)
    (p q : PosProbDensity μ) : 0 ≤ skewIntegral μ lam p q := by
  rw [← toReal_skewDivergence hlam p q]; exact ENNReal.toReal_nonneg

private theorem alphaGeodesicSkewDiv_neg_one_nonneg {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (p q : PosProbDensity μ) (hfin : klDivergence p.toNonneg q ≠ ∞) :
    0 ≤ alphaGeodesicSkewDiv (-1) lam p q := by
  rcases eq_or_lt_of_le hlam.2 with rfl | hlt
  · rw [alphaGeodesicSkewDiv_one_right]
    simpa [PosProbDensity.coe_toNonneg] using klIntegral_nonneg p.toNonneg q hfin
  · rw [alphaGeodesicSkewDiv_neg_one_left hlam p q]; exact skewIntegral_nonneg ⟨hlam.1, hlt⟩ p q

/-- **Proposition 3.1** (`preprint.tex` lines 528–550): non-negativity for $\alpha \ge -1$ and
$\lambda \in [0, 1]$ when $D_{\mathrm{KL}}[p \Vert q] < \infty$. -/
theorem alphaGeodesicSkewDiv_nonneg {α : ℝ} (hα : -1 ≤ α) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (p q : PosProbDensity μ) (hfin : klDivergence p.toNonneg q ≠ ∞) :
    0 ≤ alphaGeodesicSkewDiv α lam p q :=
  (alphaGeodesicSkewDiv_neg_one_nonneg hlam p q hfin).trans
    (alphaGeodesicSkewDiv_mono_kl hlam hα hfin)

/-- Unconditional **Proposition 3.1** for $-1 \le \alpha < 1$ and $\lambda \in [0, 1)$. -/
theorem alphaGeodesicSkewDiv_nonneg_of_Ico {α : ℝ} (hα_lo : -1 ≤ α) (hα_hi : α < 1)
    {lam : ℝ} (hlam : lam ∈ Ico (0 : ℝ) 1) (p q : PosProbDensity μ) :
    0 ≤ alphaGeodesicSkewDiv α lam p q := by
  have hle := alphaGeodesicSkewDiv_mono_lt_one hlam hα_lo hα_hi p q
  rw [alphaGeodesicSkewDiv_neg_one_left ⟨hlam.1, hlam.2.le⟩ p q] at hle
  exact (skewIntegral_nonneg hlam p q).trans hle

private theorem alphaGeodesicSkewDiv_eq_zero_of_toMeasure_eq (α lam : ℝ)
    {p q : PosProbDensity μ} (h : p.toMeasure = q.toMeasure) :
    alphaGeodesicSkewDiv α lam p q = 0 := by
  have hae := (PosProbDensity.toMeasure_eq_iff_ae_eq p q).mp h
  rw [alphaGeodesicSkewDiv_def]
  have h0 : (fun x ↦ p x * Real.log (p x / fInterp lam α (p x) (q x))) =ᵐ[μ] fun _ ↦ 0 := by
    filter_upwards [hae] with x hx
    rw [hx, fInterp_self lam α (q.pos x), div_self (q.ne_zero x), Real.log_one, mul_zero]
  rw [integral_congr_ae h0, integral_zero]

private theorem toMeasure_eq_of_skewIntegral_eq_zero {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    {p q : PosProbDensity μ} (h0 : skewIntegral μ lam p q = 0) : p.toMeasure = q.toMeasure := by
  have hlam_ico : lam ∈ Ico (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2⟩
  have hlam_icc : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2.le⟩
  have htoReal : (skewDivergence lam hlam_icc p q).toReal = 0 := by
    rw [toReal_skewDivergence hlam_ico p q, h0]
  rw [ENNReal.toReal_eq_zero_iff] at htoReal
  have hdiv := htoReal.resolve_right (skewDivergence_ne_top hlam_ico p q)
  rw [skewDivergence_def, klDivergence_def, PosProbDensity.toNonneg_toMeasure,
    klDiv_eq_zero_iff] at hdiv
  refine (PosProbDensity.toMeasure_eq_iff_ae_eq p q).mpr ?_
  filter_upwards [(PosProbDensity.toMeasure_eq_iff_ae_eq p (p.mix lam hlam_icc q)).mp hdiv] with
    x hx
  rw [PosProbDensity.mix_apply] at hx; exact mul_left_cancel₀ hlam.1.ne' (by linarith)

/-- Identity of indiscernibles for $\alpha \ge -1, \lambda \in (0, 1]$, and
$D_{\mathrm{KL}}[p \Vert q] < \infty$. -/
theorem alphaGeodesicSkewDiv_eq_zero_iff {α : ℝ} (hα : -1 ≤ α) {lam : ℝ}
    (hlam : lam ∈ Ioc (0 : ℝ) 1) (p q : PosProbDensity μ)
    (hfin : klDivergence p.toNonneg q ≠ ∞) :
    alphaGeodesicSkewDiv α lam p q = 0 ↔ p.toMeasure = q.toMeasure := by
  refine ⟨fun h0 ↦ ?_, alphaGeodesicSkewDiv_eq_zero_of_toMeasure_eq α lam⟩
  rcases eq_or_lt_of_le hlam.2 with rfl | hlt
  · rw [alphaGeodesicSkewDiv_one_right, ← PosProbDensity.coe_toNonneg p, klIntegral_def,
      ← densityKLDiv_def, ← toReal_klDivergence p.toNonneg q hfin,
      ENNReal.toReal_eq_zero_iff] at h0
    have hkl : klDivergence p.toNonneg q = 0 := h0.resolve_right hfin
    rwa [klDivergence_def, PosProbDensity.toNonneg_toMeasure, klDiv_eq_zero_iff] at hkl
  · have hlam_icc : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2⟩
    have hle := alphaGeodesicSkewDiv_mono_kl hlam_icc hα hfin
    rw [alphaGeodesicSkewDiv_neg_one_left hlam_icc p q] at hle
    exact toMeasure_eq_of_skewIntegral_eq_zero ⟨hlam.1, hlt⟩
      (le_antisymm (h0 ▸ hle) (skewIntegral_nonneg ⟨hlam.1.le, hlt⟩ p q))

/-- Unconditional identity of indiscernibles for $-1 \le \alpha < 1$ and
$\lambda \in (0, 1)$. -/
theorem alphaGeodesicSkewDiv_eq_zero_iff_of_Ico {α : ℝ} (hα_lo : -1 ≤ α) (hα_hi : α < 1)
    {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (p q : PosProbDensity μ) :
    alphaGeodesicSkewDiv α lam p q = 0 ↔ p.toMeasure = q.toMeasure := by
  refine ⟨fun h0 ↦ ?_, alphaGeodesicSkewDiv_eq_zero_of_toMeasure_eq α lam⟩
  have hlam_ico : lam ∈ Ico (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2⟩
  have hle := alphaGeodesicSkewDiv_mono_lt_one hlam_ico hα_lo hα_hi p q
  rw [alphaGeodesicSkewDiv_neg_one_left ⟨hlam.1.le, hlam.2.le⟩ p q] at hle
  exact toMeasure_eq_of_skewIntegral_eq_zero hlam
    (le_antisymm (h0 ▸ hle) (skewIntegral_nonneg hlam_ico p q))

/-- Pointwise identity of indiscernibles on counting measure for $\alpha \ge -1,
\lambda \in (0, 1]$, and $D_{\mathrm{KL}}[p \Vert q] < \infty$. -/
theorem alphaGeodesicSkewDiv_eq_zero_iff_eq_of_count
    {α : ℝ} (hα : -1 ≤ α) {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1)
    (p q : PosProbDensity (Measure.count : Measure X))
    (hfin : klDivergence p.toNonneg q ≠ ∞) : alphaGeodesicSkewDiv α lam p q = 0 ↔ p = q :=
  (alphaGeodesicSkewDiv_eq_zero_iff hα hlam p q hfin).trans
    (PosProbDensity.toMeasure_eq_iff_eq_of_count p q)

/-- Sharpness counterexample for Proposition 3.1 when $\alpha < -1$
($\alpha = -3, \lambda = 1/2$). -/
theorem exists_alphaGeodesicSkewDiv_neg_of_lt_neg_one :
    ∃ (α lam : ℝ) (p q : PosProbDensity (Measure.count : Measure Bool)),
      α < -1 ∧ lam ∈ Icc (0 : ℝ) 1 ∧ alphaGeodesicSkewDiv α lam p q < 0 := by
  let p := boolPosDensity (2⁻¹ : ℝ) (by norm_num) (by norm_num)
  let q := boolPosDensity (5⁻¹ : ℝ) (by norm_num) (by norm_num)
  refine ⟨-3, 2⁻¹, p, q, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hf {a b : ℝ} : fInterp (2⁻¹ : ℝ) (-3 : ℝ) a b = √((a ^ 2 + b ^ 2) / 2) := by
    rw [fInterp_def, fMeanGen_of_ne_one (by norm_num), fMeanGen_of_ne_one (by norm_num),
      fMeanGenInv_of_ne_one (by norm_num), show (1 - (-3 : ℝ)) / 2 = (2 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast, show (2 : ℝ) / (1 - (-3 : ℝ)) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
    congr 1; ring
  have hlog {a b : ℝ} (ha : 0 < a) :
      Real.log (a / √((a ^ 2 + b ^ 2) / 2)) = 2⁻¹ * Real.log (2 * a ^ 2 / (a ^ 2 + b ^ 2)) := by
    have hsum : 0 < a ^ 2 + b ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg b)
    have hsq : (a / √((a ^ 2 + b ^ 2) / 2)) ^ 2 = 2 * a ^ 2 / (a ^ 2 + b ^ 2) := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hsum.ne']
    rw [← hsq, Real.log_pow, Nat.cast_ofNat]; ring
  rw [alphaGeodesicSkewDiv_def, integral_count_bool]
  simp only [p, q, boolPosDensity_apply, ↓reduceIte, Bool.false_eq_true]
  rw [hf, hf, hlog (by norm_num), hlog (by norm_num)]
  have hm := Real.log_mul (show (50 / 29 : ℝ) ≠ 0 by norm_num)
    (show (50 / 89 : ℝ) ≠ 0 by norm_num)
  have hneg := mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 4⁻¹)
    (Real.log_neg (by norm_num : (0 : ℝ) < 2500 / 2581) (by norm_num : (2500 / 2581 : ℝ) < 1))
  norm_num at hm hneg ⊢; linarith

end NonnegativityAndIndiscernibles

section AsymmetryAndNonCentrosymmetry

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Proposition 3.2** reduction (`preprint.tex` line 564). -/
theorem alphaGeodesicSkewDiv_one_right_sub_swap (α : ℝ) (p q : PosProbDensity μ) :
    alphaGeodesicSkewDiv α 1 p q - alphaGeodesicSkewDiv α 1 q p =
      klIntegral μ p q - klIntegral μ q p := by
  rw [alphaGeodesicSkewDiv_one_right, alphaGeodesicSkewDiv_one_right]

/-- **Proposition 3.2** (`preprint.tex` lines 552–568): asymmetry for every
$\alpha \in \mathbb{R}$. -/
theorem exists_alphaGeodesicSkewDiv_ne_swap (α : ℝ) :
    ∃ (lam : ℝ) (p q : PosProbDensity (Measure.count : Measure Bool)),
      lam ∈ Icc (0 : ℝ) 1 ∧
        alphaGeodesicSkewDiv α lam p q ≠ alphaGeodesicSkewDiv α lam q p := by
  let p := boolPosDensity (4⁻¹ : ℝ) (by norm_num) (by norm_num)
  let q := boolPosDensity (2⁻¹ : ℝ) (by norm_num) (by norm_num)
  refine ⟨1, p, q, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [alphaGeodesicSkewDiv_one_right, alphaGeodesicSkewDiv_one_right,
    klIntegral_bool_quarter_half,
    klIntegral_bool (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hp1 := Real.log_pow (2 : ℝ) 2; have hp2 := Real.log_pow (2 / 3 : ℝ) 2
  have hm := Real.log_mul (show (2 : ℝ) ^ 2 ≠ 0 by norm_num)
    (show (2 / 3 : ℝ) ^ 2 ≠ 0 by norm_num)
  have hlt := mul_lt_mul_of_pos_left
    (Real.log_lt_log (by norm_num) (by norm_num : (27 / 16 : ℝ) < 16 / 9))
    (by norm_num : (0 : ℝ) < 4⁻¹)
  norm_num at hp1 hp2 hm hlt ⊢; exact ne_of_lt (by linarith)

/-- **Proposition 3.3** (`preprint.tex` lines 571–587): non-centrosymmetry in $\lambda$ for
every $\alpha \in \mathbb{R}$. -/
theorem exists_alphaGeodesicSkewDiv_ne_one_sub (α : ℝ) :
    ∃ (lam : ℝ) (p q : PosProbDensity (Measure.count : Measure Bool)),
      lam ∈ Icc (0 : ℝ) 1 ∧
        alphaGeodesicSkewDiv α lam p q ≠ alphaGeodesicSkewDiv α (1 - lam) p q := by
  let p := boolPosDensity (4⁻¹ : ℝ) (by norm_num) (by norm_num)
  let q := boolPosDensity (2⁻¹ : ℝ) (by norm_num) (by norm_num)
  refine ⟨1, p, q, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [sub_self, alphaGeodesicSkewDiv_zero_right, alphaGeodesicSkewDiv_one_right,
    klIntegral_bool_quarter_half]
  exact ne_of_gt (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

end AsymmetryAndNonCentrosymmetry

section MonotonicityInAlpha

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Proposition 3.4** (`preprint.tex` lines 596–606): monotonicity in $\alpha$ when
$D_{\mathrm{KL}}[p \Vert q] < \infty$. -/
theorem alphaGeodesicSkewDiv_mono_alpha {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) {α α' : ℝ}
    (hα : α' ≤ α) {p q : PosProbDensity μ} (hfin : klDivergence p.toNonneg q ≠ ∞) :
    alphaGeodesicSkewDiv α' lam p q ≤ alphaGeodesicSkewDiv α lam p q :=
  alphaGeodesicSkewDiv_mono_kl hlam hα hfin

/-- Unconditional **Proposition 3.4** for $\alpha' \le \alpha < 1$ and $\lambda \in [0, 1)$. -/
theorem alphaGeodesicSkewDiv_mono_alpha_of_lt_one {lam : ℝ} (hlam : lam ∈ Ico (0 : ℝ) 1)
    {α α' : ℝ} (hα : α' ≤ α) (hα1 : α < 1) (p q : PosProbDensity μ) :
    alphaGeodesicSkewDiv α' lam p q ≤ alphaGeodesicSkewDiv α lam p q :=
  alphaGeodesicSkewDiv_mono_lt_one hlam hα hα1 p q

private theorem not_ae_eq_alphaGeodesicSkewIntegrand {lam α α' : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) (hα : α' < α) {p q : PosProbDensity μ}
    (hne : p.toMeasure ≠ q.toMeasure) :
    ¬ (alphaGeodesicSkewIntegrand α' lam p q =ᵐ[μ] alphaGeodesicSkewIntegrand α lam p q) := by
  intro hae; apply hne
  refine (PosProbDensity.toMeasure_eq_iff_ae_eq p q).mpr ?_
  filter_upwards [hae] with x hx; by_contra hpq
  have hlt_f := fInterp_strictAnti_alpha hlam hα (p.pos x) (q.pos x) hpq
  have hlt_i : alphaGeodesicSkewIntegrand α' lam p q x <
      alphaGeodesicSkewIntegrand α lam p q x := by
    rw [alphaGeodesicSkewIntegrand_apply, alphaGeodesicSkewIntegrand_apply]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log
      (div_pos (p.pos x) (fInterp_pos ⟨hlam.1.le, hlam.2.le⟩ α' (p.pos x) (q.pos x)))
      (div_lt_div_of_pos_left (p.pos x)
        (fInterp_pos ⟨hlam.1.le, hlam.2.le⟩ α (p.pos x) (q.pos x)) hlt_f)) (p.pos x)
  exact hlt_i.ne hx

/-- Strict monotonicity in $\alpha$ for $\lambda \in (0, 1)$, $p \neq q$, and
$D_{\mathrm{KL}}[p \Vert q] < \infty$. -/
theorem alphaGeodesicSkewDiv_strictMono_alpha {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    {α α' : ℝ} (hα : α' < α) {p q : PosProbDensity μ} (hfin : klDivergence p.toNonneg q ≠ ∞)
    (hne : p.toMeasure ≠ q.toMeasure) :
    alphaGeodesicSkewDiv α' lam p q < alphaGeodesicSkewDiv α lam p q := by
  have hlam' : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2.le⟩
  rw [alphaGeodesicSkewDiv_eq_integral_integrand, alphaGeodesicSkewDiv_eq_integral_integrand]
  exact integral_strict_lt_of_le_of_ne_ae
    (integrable_alphaGeodesicSkewIntegrand_of_kl_ne_top α' hlam' hfin)
    (integrable_alphaGeodesicSkewIntegrand_of_kl_ne_top α hlam' hfin)
    (alphaGeodesicSkewIntegrand_mono_alpha hlam' hα.le p.pos q.pos)
    (not_ae_eq_alphaGeodesicSkewIntegrand hlam hα hne)

/-- Unconditional strict monotonicity in $\alpha$ for $\alpha' < \alpha < 1$,
$\lambda \in (0, 1)$, and $p \neq q$. -/
theorem alphaGeodesicSkewDiv_strictMono_alpha_of_lt_one {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    {α α' : ℝ} (hα : α' < α) (hα1 : α < 1) {p q : PosProbDensity μ}
    (hne : p.toMeasure ≠ q.toMeasure) :
    alphaGeodesicSkewDiv α' lam p q < alphaGeodesicSkewDiv α lam p q := by
  have hlam_ico : lam ∈ Ico (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2⟩
  rw [alphaGeodesicSkewDiv_eq_integral_integrand, alphaGeodesicSkewDiv_eq_integral_integrand]
  exact integral_strict_lt_of_le_of_ne_ae
    (integrable_alphaGeodesicSkewIntegrand_of_lt_one (hα.trans hα1) hlam_ico p q)
    (integrable_alphaGeodesicSkewIntegrand_of_lt_one hα1 hlam_ico p q)
    (alphaGeodesicSkewIntegrand_mono_alpha ⟨hlam.1.le, hlam.2.le⟩ hα.le p.pos q.pos)
    (not_ae_eq_alphaGeodesicSkewIntegrand hlam hα hne)

end MonotonicityInAlpha

section SubadditivityErrata

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Explicit counterexample refuting Proposition 3.5 (`preprint.tex` lines 610–620) at
$\alpha = \beta = 1, \lambda = 1/10$. -/
theorem exists_alphaGeodesicSkewDiv_add_gt :
    ∃ (α β lam : ℝ) (p q : PosProbDensity (Measure.count : Measure Bool)),
      lam ∈ Icc (0 : ℝ) 1 ∧
        alphaGeodesicSkewDiv α lam p q + alphaGeodesicSkewDiv β lam p q <
          alphaGeodesicSkewDiv (α + β) lam p q := by
  let p := boolPosDensity (2⁻¹ : ℝ) (by norm_num) (by norm_num)
  let q := boolPosDensity (100⁻¹ : ℝ) (by norm_num) (by norm_num)
  refine ⟨1, 1, 10⁻¹, p, q, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hrhs_eq : alphaGeodesicSkewDiv 1 (10⁻¹ : ℝ) p q + alphaGeodesicSkewDiv 1 (10⁻¹ : ℝ) p q =
      10⁻¹ * Real.log (2500 / 99) := by
    rw [alphaGeodesicSkewDiv_one_left,
      klIntegral_bool (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    have hm := Real.log_mul (show (50 : ℝ) ≠ 0 by norm_num) (show (50 / 99 : ℝ) ≠ 0 by norm_num)
    norm_num at hm ⊢; linarith
  have hf2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      a / fInterp (10⁻¹ : ℝ) 2 a b = a * ((9 / 10 : ℝ) * (√a)⁻¹ + 10⁻¹ * (√b)⁻¹) ^ 2 := by
    have hsum : 0 < (1 - (10⁻¹ : ℝ)) * (√a)⁻¹ + 10⁻¹ * (√b)⁻¹ := by positivity
    rw [fInterp_def, fMeanGen_of_ne_one (by norm_num), fMeanGen_of_ne_one (by norm_num),
      fMeanGenInv_of_ne_one (by norm_num), show (1 - (2 : ℝ)) / 2 = -(1 / 2) by norm_num,
      Real.rpow_neg ha.le, Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      show (2 : ℝ) / (1 - 2) = -(2 : ℕ) by norm_num, Real.rpow_neg hsum.le,
      Real.rpow_natCast, div_inv_eq_mul, show (1 - (10⁻¹ : ℝ)) = 9 / 10 by norm_num]
  have hsqrt_half : (7 / 5 : ℝ) < (√(2⁻¹ : ℝ))⁻¹ :=
    (lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))).mpr
      (by rw [Real.sqrt_lt' (by norm_num)]; norm_num)
  have hsqrt_100 : (√(100⁻¹ : ℝ))⁻¹ = (10 : ℝ) := by
    rw [show (100⁻¹ : ℝ) = (10⁻¹ : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num), inv_inv]
  have hsqrt_99 : (1 : ℝ) < (√(1 - (100⁻¹ : ℝ)))⁻¹ :=
    (one_lt_inv₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
      (by rw [Real.sqrt_lt' (by norm_num)]; norm_num)
  have ht1 : (5 / 2 : ℝ) < 2⁻¹ / fInterp (10⁻¹ : ℝ) 2 (2⁻¹ : ℝ) (100⁻¹ : ℝ) := by
    rw [hf2 (by norm_num) (by norm_num), hsqrt_100]
    exact (by norm_num : (5 / 2 : ℝ) < 2⁻¹ * (113 / 50 : ℝ) ^ 2).trans
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) (by norm_num) two_ne_zero)
        (by norm_num))
  have ht2 : (9 / 10 : ℝ) < (1 - 2⁻¹ : ℝ) / fInterp (10⁻¹ : ℝ) 2 (1 - 2⁻¹ : ℝ) (1 - 100⁻¹) := by
    rw [hf2 (by norm_num) (by norm_num)]
    have hbase : (34 / 25 : ℝ) < (9 / 10 : ℝ) * (√(1 - (2⁻¹ : ℝ)))⁻¹ +
        10⁻¹ * (√(1 - (100⁻¹ : ℝ)))⁻¹ := by
      rw [show (1 - (2⁻¹ : ℝ)) = 2⁻¹ by norm_num]; linarith
    exact (by norm_num : (9 / 10 : ℝ) < (1 - 2⁻¹ : ℝ) * (34 / 25 : ℝ) ^ 2).trans
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hbase (by norm_num) two_ne_zero) (by norm_num))
  have hlhs_gt : Real.log (3 / 2) < alphaGeodesicSkewDiv (1 + 1) (10⁻¹ : ℝ) p q := by
    rw [show (1 + 1 : ℝ) = 2 by norm_num, alphaGeodesicSkewDiv_def, integral_count_bool]
    simp only [p, q, boolPosDensity_apply, ↓reduceIte, Bool.false_eq_true]
    have hsq := Real.log_pow (3 / 2 : ℝ) 2
    have hmul := Real.log_mul (show (5 / 2 : ℝ) ≠ 0 by norm_num)
      (show (9 / 10 : ℝ) ≠ 0 by norm_num)
    have h1 := Real.log_lt_log (by norm_num) ht1; have h2 := Real.log_lt_log (by norm_num) ht2
    norm_num at hsq hmul ⊢; linarith
  have hpow := Real.log_lt_log (show (0 : ℝ) < 2500 / 99 by norm_num)
    (show (2500 / 99 : ℝ) < (3 / 2 : ℝ) ^ 10 by norm_num)
  rw [Real.log_pow, Nat.cast_ofNat] at hpow; rw [hrhs_eq]; linarith

/-- Erratum disproof of Proposition 3.5 (`preprint.tex` lines 610–620). -/
theorem not_subadditive_alphaGeodesicSkewDiv :
    ¬ (∀ (α β lam : ℝ), lam ∈ Icc (0 : ℝ) 1 →
        ∀ (p q : PosProbDensity (Measure.count : Measure Bool)),
          alphaGeodesicSkewDiv (α + β) lam p q ≤
            alphaGeodesicSkewDiv α lam p q + alphaGeodesicSkewDiv β lam p q) := by
  intro hall
  obtain ⟨α, β, lam, p, q, hlam, hgt⟩ := exists_alphaGeodesicSkewDiv_add_gt
  exact hgt.not_ge (hall α β lam hlam p q)

/-- Valid conditional subadditivity in $\alpha$ when $-1 \le \beta \le 0$ and
$D_{\mathrm{KL}}[p \Vert q] < \infty$. -/
theorem alphaGeodesicSkewDiv_add_le_of_nonpos {α β lam : ℝ} (hβ_lo : -1 ≤ β) (hβ_hi : β ≤ 0)
    (hlam : lam ∈ Icc (0 : ℝ) 1) (p q : PosProbDensity μ)
    (hfin : klDivergence p.toNonneg q ≠ ∞) :
    alphaGeodesicSkewDiv (α + β) lam p q ≤
      alphaGeodesicSkewDiv α lam p q + alphaGeodesicSkewDiv β lam p q :=
  by linarith [alphaGeodesicSkewDiv_mono_alpha hlam (show α + β ≤ α by linarith) hfin,
    alphaGeodesicSkewDiv_nonneg hβ_lo hlam p q hfin]

/-- Erratum counterexample refuting `preprint.tex` line 496 ($\alpha = 3$ display formula). -/
theorem not_alphaGeodesicSkewDiv_three_eq_skew_add_entropy :
    ∃ (lam : ℝ) (p q : PosProbDensity (Measure.count : Measure Bool)),
      lam ∈ Icc (0 : ℝ) 1 ∧
        alphaGeodesicSkewDiv 3 lam p q ≠
          skewIntegral (Measure.count : Measure Bool) lam p q +
            (-∫ x, p x * Real.log (p x) ∂Measure.count) +
            (-∫ x, q x * Real.log (q x) ∂Measure.count) := by
  let p := boolPosDensity (3⁻¹ : ℝ) (by norm_num) (by norm_num)
  let q := boolPosDensity (4⁻¹ : ℝ) (by norm_num) (by norm_num)
  refine ⟨2⁻¹, p, q, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hlhs : alphaGeodesicSkewDiv 3 (2⁻¹ : ℝ) p q = 3⁻¹ * Real.log (2023 / 1944) := by
    rw [alphaGeodesicSkewDiv_three_left, integral_count_bool]
    simp only [p, q, boolPosDensity_apply, ↓reduceIte, Bool.false_eq_true]
    have hp := Real.log_pow (17 / 18 : ℝ) 2
    have hm := Real.log_mul (show (7 / 6 : ℝ) ≠ 0 by norm_num)
      (show ((17 / 18 : ℝ) ^ 2) ≠ 0 by norm_num)
    norm_num at hp hm ⊢; linarith
  have hHp : -∫ x, p x * Real.log (p x) ∂(Measure.count : Measure Bool) =
      3⁻¹ * Real.log (27 / 4) := by
    rw [integral_count_bool]
    simp only [p, boolPosDensity_apply, ↓reduceIte, Bool.false_eq_true]
    have hinv := Real.log_inv (3 : ℝ); have hinv2 := Real.log_inv (2 / 3 : ℝ)
    have hp := Real.log_pow (3 / 2 : ℝ) 2
    have hm := Real.log_mul (show (3 : ℝ) ≠ 0 by norm_num)
      (show (3 / 2 : ℝ) ^ 2 ≠ 0 by norm_num)
    norm_num at hinv hinv2 hp hm ⊢; linarith
  have hHq_nn : 0 ≤ -∫ x, q x * Real.log (q x) ∂(Measure.count : Measure Bool) := by
    rw [integral_count_bool]
    simp only [q, boolPosDensity_apply, ↓reduceIte, Bool.false_eq_true]
    linarith [mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 4⁻¹)
        (Real.log_nonpos (by norm_num) (by norm_num : (4⁻¹ : ℝ) ≤ 1)),
      mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 1 - 4⁻¹)
        (Real.log_nonpos (by norm_num) (by norm_num : (1 - 4⁻¹ : ℝ) ≤ 1))]
  have hskew_nn := skewIntegral_nonneg (lam := (2⁻¹ : ℝ)) ⟨by norm_num, by norm_num⟩ p q
  have hlt := mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num : (0 : ℝ) < 2023 / 1944)
    (by norm_num : (2023 / 1944 : ℝ) < 27 / 4)) (by norm_num : (0 : ℝ) < 3⁻¹)
  rw [hlhs, hHp]; linarith

end SubadditivityErrata

section JointContinuity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem continuousOn_alphaGeodesicSkewIntegrand {p q : PosProbDensity μ}
    {S : Set (ℝ × ℝ)} (hS : S ⊆ univ ×ˢ Icc (0 : ℝ) 1) (x : X) :
    ContinuousOn (fun param : ℝ × ℝ ↦ alphaGeodesicSkewIntegrand param.1 param.2 p q x) S := by
  have hf := (continuousOn_fInterp (p.pos x) (q.pos x)).mono hS
  have hdiv : ContinuousOn (fun param : ℝ × ℝ ↦ p x / fInterp param.2 param.1 (p x) (q x)) S :=
    continuousOn_const.div hf fun _ hp ↦
      (fInterp_pos (hS hp).2 _ (p.pos x) (q.pos x)).ne'
  have hlog : ContinuousOn
      (fun param : ℝ × ℝ ↦ Real.log (p x / fInterp param.2 param.1 (p x) (q x))) S :=
    hdiv.log fun _ hp ↦
      (div_pos (p.pos x) (fInterp_pos (hS hp).2 _ (p.pos x) (q.pos x))).ne'
  exact ((continuousOn_const (c := p x)).mul hlog).congr fun _ _ ↦ by
    rw [Pi.mul_apply, alphaGeodesicSkewIntegrand_apply]

/-- **Proposition 3.6** (`preprint.tex` lines 622–627): joint continuity on
$\mathbb{R} \times [0, 1]$ whenever $D_{\mathrm{KL}}[p \Vert q] < \infty$. -/
theorem continuousOn_alphaGeodesicSkewDiv {p q : PosProbDensity μ}
    (hfin : klDivergence p.toNonneg q ≠ ∞) :
    ContinuousOn (fun param : ℝ × ℝ ↦ alphaGeodesicSkewDiv param.1 param.2 p q)
      (univ ×ˢ Icc (0 : ℝ) 1) := by
  simp_rw [alphaGeodesicSkewDiv_eq_integral_integrand]
  refine continuousOn_of_dominated
    (bound := fun x ↦ q x + p x * Real.log (p x / min (p x) (q x))) ?_ ?_
    (q.integrable.add ((integrable_mul_log_div_min_iff p q).mpr hfin)) ?_
  · intro param hp
    exact (integrable_alphaGeodesicSkewIntegrand_of_kl_ne_top param.1 hp.2
      hfin).aestronglyMeasurable
  · intro param hp; refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs]; exact abs_alphaGeodesicSkewIntegrand_le hp.2 p.pos q.pos x
  · exact Filter.Eventually.of_forall (continuousOn_alphaGeodesicSkewIntegrand subset_rfl)

/-- Unconditional **Proposition 3.6** on $(-\infty, 1) \times [0, 1)$. -/
theorem continuousOn_alphaGeodesicSkewDiv_of_lt_one (p q : PosProbDensity μ) :
    ContinuousOn (fun param : ℝ × ℝ ↦ alphaGeodesicSkewDiv param.1 param.2 p q)
      (Iio (1 : ℝ) ×ˢ Ico (0 : ℝ) 1) := by
  intro param₀ ⟨hα₀, hlam₀_nn, hlam₀_lt⟩
  rw [mem_Iio] at hα₀
  let α₁ : ℝ := (param₀.1 + 1) / 2; let lam₁ : ℝ := (param₀.2 + 1) / 2
  have hα₁_lt : α₁ < 1 := by dsimp [α₁]; linarith
  have hlam₁_lt : lam₁ < 1 := by dsimp [lam₁]; linarith
  let S₁ : Set (ℝ × ℝ) := Iio α₁ ×ˢ Ico (0 : ℝ) lam₁
  let C₁ : ℝ := Real.log (((1 - lam₁) ^ (2 / (1 - α₁)))⁻¹)
  have hcont_S₁ : ContinuousOn (fun param : ℝ × ℝ ↦ alphaGeodesicSkewDiv param.1 param.2 p q)
      S₁ := by
    simp_rw [alphaGeodesicSkewDiv_eq_integral_integrand]
    refine continuousOn_of_dominated (bound := fun x ↦ q x + C₁ * p x)
      (fun param hp ↦ (integrable_alphaGeodesicSkewIntegrand_of_lt_one (hp.1.trans hα₁_lt)
        ⟨hp.2.1, hp.2.2.trans hlam₁_lt⟩ p q).aestronglyMeasurable)
      (fun param hp ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_alphaGeodesicSkewIntegrand_le_of_lt_one hα₁_lt hlam₁_lt hp.1.le hp.2.1
          hp.2.2.le p q x)
      (q.integrable.add (p.integrable.const_mul C₁))
      (Filter.Eventually.of_forall (continuousOn_alphaGeodesicSkewIntegrand fun _ hp ↦
        ⟨mem_univ _, ⟨hp.2.1, (hp.2.2.trans hlam₁_lt).le⟩⟩))
  have hp₀U : param₀ ∈ Iio α₁ ×ˢ Iio lam₁ :=
    ⟨show param₀.1 < α₁ by dsimp [α₁]; linarith,
      show param₀.2 < lam₁ by dsimp [lam₁]; linarith⟩
  exact (hcont_S₁ param₀ ⟨hp₀U.1, ⟨hlam₀_nn, hp₀U.2⟩⟩).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (inter_mem_nhdsWithin _
      ((isOpen_Iio.prod isOpen_Iio).mem_nhds hp₀U)) fun _ ⟨hS, hU⟩ ↦ ⟨hU.1, ⟨hS.2.1, hU.2⟩⟩)

end JointContinuity

section LimitsAndGlobalBounds

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem tendsto_integrand_of_tendsto_fInterp {l : Filter ℝ} {lam : ℝ}
    {p q : PosProbDensity μ} {M : X → ℝ} (hM_pos : ∀ x, 0 < M x)
    (hf : ∀ x, Filter.Tendsto (fun α ↦ fInterp lam α (p x) (q x)) l (nhds (M x))) (x : X) :
    Filter.Tendsto (fun α ↦ alphaGeodesicSkewIntegrand α lam p q x) l
      (nhds (p x * Real.log (p x / M x))) := by
  have hdiv : Filter.Tendsto (fun α ↦ p x / fInterp lam α (p x) (q x)) l (nhds (p x / M x)) :=
    (tendsto_const_nhds (x := p x)).div (hf x) (hM_pos x).ne'
  have hlog := (Real.continuousAt_log (div_pos (p.pos x) (hM_pos x)).ne').tendsto.comp hdiv
  simpa [alphaGeodesicSkewIntegrand_apply] using (tendsto_const_nhds (x := p x)).mul hlog

/-- **Lemma 3.1** (repaired for $\lambda \in (0, 1)$, `preprint.tex` lines 638–666). -/
theorem tendsto_alphaGeodesicSkewDiv_atTop {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    {p q : PosProbDensity μ} (hfin : klDivergence p.toNonneg q ≠ ∞) :
    Filter.Tendsto (fun α ↦ alphaGeodesicSkewDiv α lam p q) Filter.atTop
      (nhds (∫ x, p x * Real.log (p x / min (p x) (q x)) ∂μ)) := by
  have hlam' : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2.le⟩
  simp_rw [alphaGeodesicSkewDiv_eq_integral_integrand]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ q x + p x * Real.log (p x / min (p x) (q x))) ?_ ?_
    (q.integrable.add ((integrable_mul_log_div_min_iff p q).mpr hfin)) ?_
  · exact Filter.Eventually.of_forall fun α ↦
      (integrable_alphaGeodesicSkewIntegrand_of_kl_ne_top α hlam' hfin).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun α ↦ Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_alphaGeodesicSkewIntegrand_le hlam' p.pos q.pos x
  · exact Filter.Eventually.of_forall (tendsto_integrand_of_tendsto_fInterp
      (fun x ↦ lt_min (p.pos x) (q.pos x))
      (fun x ↦ tendsto_fInterp_atTop hlam (p.pos x) (q.pos x)))

private noncomputable def pHalf : PosProbDensity (Measure.count : Measure Bool) :=
  boolPosDensity (2⁻¹ : ℝ) (by norm_num) (by norm_num)

private noncomputable def qQuarter : PosProbDensity (Measure.count : Measure Bool) :=
  boolPosDensity (4⁻¹ : ℝ) (by norm_num) (by norm_num)

private theorem pHalf_qQuarter_min :
    ∫ x, pHalf x * Real.log (pHalf x / min (pHalf x) (qQuarter x))
      ∂(Measure.count : Measure Bool) = 2⁻¹ * Real.log 2 := by
  rw [integral_count_bool]; simp only [pHalf, qQuarter, boolPosDensity_apply, ↓reduceIte,
    Bool.false_eq_true, show min (2⁻¹ : ℝ) (4⁻¹ : ℝ) = 4⁻¹ by norm_num,
    show min (1 - (2⁻¹ : ℝ)) (1 - 4⁻¹) = 1 - 2⁻¹ by norm_num,
    show (2⁻¹ : ℝ) / 4⁻¹ = 2 by norm_num, div_self (by norm_num : (1 - (2⁻¹ : ℝ)) ≠ 0),
    Real.log_one, mul_zero, add_zero]

private theorem pHalf_qQuarter_max :
    ∫ x, pHalf x * Real.log (pHalf x / max (pHalf x) (qQuarter x))
      ∂(Measure.count : Measure Bool) = (1 - 2⁻¹) * Real.log (2 / 3) := by
  rw [integral_count_bool]; simp only [pHalf, qQuarter, boolPosDensity_apply, ↓reduceIte,
    Bool.false_eq_true, show max (2⁻¹ : ℝ) (4⁻¹ : ℝ) = 2⁻¹ by norm_num,
    show max (1 - (2⁻¹ : ℝ)) (1 - 4⁻¹) = 1 - 4⁻¹ by norm_num,
    div_self (by norm_num : (2⁻¹ : ℝ) ≠ 0), Real.log_one, mul_zero, zero_add,
    show (1 - (2⁻¹ : ℝ)) / (1 - 4⁻¹) = 2 / 3 by norm_num]

private theorem pHalf_qQuarter_kl :
    klIntegral (Measure.count : Measure Bool) pHalf qQuarter =
      2⁻¹ * Real.log 2 + (1 - 2⁻¹) * Real.log (2 / 3) := by
  rw [pHalf, qQuarter, klIntegral_bool (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    show (2⁻¹ : ℝ) / 4⁻¹ = 2 by norm_num, show (1 - (2⁻¹ : ℝ)) / (1 - 4⁻¹) = 2 / 3 by norm_num]

private theorem ne_of_tendsto_const {l : Filter ℝ} [l.NeBot] {f : ℝ → ℝ} {c L : ℝ}
    (hf : ∀ α, f α = c) (ht : Filter.Tendsto f l (nhds L)) (hne : c ≠ L) : False :=
  hne (tendsto_nhds_unique (tendsto_const_nhds.congr fun α ↦ (hf α).symm) ht)

/-- Endpoint erratum at $\lambda = 0$ for Lemma 3.1 (`preprint.tex` line 646). -/
theorem not_tendsto_alphaGeodesicSkewDiv_atTop_zero :
    ∃ (p q : PosProbDensity (Measure.count : Measure Bool)),
      ¬ Filter.Tendsto (fun α ↦ alphaGeodesicSkewDiv α 0 p q) Filter.atTop
        (nhds (∫ x, p x * Real.log (p x / min (p x) (q x)) ∂Measure.count)) := by
  refine ⟨pHalf, qQuarter, fun h ↦ ne_of_tendsto_const (alphaGeodesicSkewDiv_zero_right · _ _) h
    ?_⟩
  rw [pHalf_qQuarter_min]; exact ne_of_lt (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

/-- Endpoint erratum at $\lambda = 1$ for Lemma 3.1 (`preprint.tex` line 646). -/
theorem not_tendsto_alphaGeodesicSkewDiv_atTop_one :
    ∃ (p q : PosProbDensity (Measure.count : Measure Bool)),
      ¬ Filter.Tendsto (fun α ↦ alphaGeodesicSkewDiv α 1 p q) Filter.atTop
        (nhds (∫ x, p x * Real.log (p x / min (p x) (q x)) ∂Measure.count)) := by
  refine ⟨pHalf, qQuarter, fun h ↦ ne_of_tendsto_const (alphaGeodesicSkewDiv_one_right · _ _) h
    ?_⟩
  rw [pHalf_qQuarter_kl, pHalf_qQuarter_min]
  linarith [mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 1 - 2⁻¹)
    (Real.log_neg (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1))]

/-- **Lemma 3.2** (repaired for $\lambda \in (0, 1)$, `preprint.tex` lines 668–696; fixes
line 673's $\alpha \to \infty$ typo), unconditional without assuming
$D_{\mathrm{KL}}[p \Vert q] < \infty$. -/
theorem tendsto_alphaGeodesicSkewDiv_atBot {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (p q : PosProbDensity μ) :
    Filter.Tendsto (fun α ↦ alphaGeodesicSkewDiv α lam p q) Filter.atBot
      (nhds (∫ x, p x * Real.log (p x / max (p x) (q x)) ∂μ)) := by
  have hlam_ico : lam ∈ Ico (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2⟩
  let C : ℝ := Real.log (((1 - lam) ^ (2 / (1 - (0 : ℝ))))⁻¹)
  simp_rw [alphaGeodesicSkewDiv_eq_integral_integrand]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ q x + C * p x)
    ((Filter.eventually_le_atBot (0 : ℝ)).mono fun α hα ↦
      (integrable_alphaGeodesicSkewIntegrand_of_lt_one (by linarith) hlam_ico p
        q).aestronglyMeasurable)
    ((Filter.eventually_le_atBot (0 : ℝ)).mono fun α hα ↦ Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_alphaGeodesicSkewIntegrand_le_of_lt_one (by norm_num) hlam.2 hα hlam.1.le
        le_rfl p q x)
    (q.integrable.add (p.integrable.const_mul C))
    (Filter.Eventually.of_forall (tendsto_integrand_of_tendsto_fInterp
      (fun x ↦ lt_max_iff.mpr (Or.inl (p.pos x)))
      (fun x ↦ tendsto_fInterp_atBot hlam (p.pos x) (q.pos x))))

/-- Endpoint erratum at $\lambda = 0$ for Lemma 3.2 (`preprint.tex` line 676). -/
theorem not_tendsto_alphaGeodesicSkewDiv_atBot_zero :
    ∃ (p q : PosProbDensity (Measure.count : Measure Bool)),
      ¬ Filter.Tendsto (fun α ↦ alphaGeodesicSkewDiv α 0 p q) Filter.atBot
        (nhds (∫ x, p x * Real.log (p x / max (p x) (q x)) ∂Measure.count)) := by
  refine ⟨pHalf, qQuarter, fun h ↦ ne_of_tendsto_const (alphaGeodesicSkewDiv_zero_right · _ _) h
    ?_⟩
  rw [pHalf_qQuarter_max]
  exact ne_of_gt (mul_neg_of_pos_of_neg (by norm_num)
    (Real.log_neg (by norm_num) (by norm_num)))

/-- Endpoint erratum at $\lambda = 1$ for Lemma 3.2 (`preprint.tex` line 676). -/
theorem not_tendsto_alphaGeodesicSkewDiv_atBot_one :
    ∃ (p q : PosProbDensity (Measure.count : Measure Bool)),
      ¬ Filter.Tendsto (fun α ↦ alphaGeodesicSkewDiv α 1 p q) Filter.atBot
        (nhds (∫ x, p x * Real.log (p x / max (p x) (q x)) ∂Measure.count)) := by
  refine ⟨pHalf, qQuarter, fun h ↦ ne_of_tendsto_const (alphaGeodesicSkewDiv_one_right · _ _) h
    ?_⟩
  rw [pHalf_qQuarter_kl, pHalf_qQuarter_max]
  linarith [mul_pos (by norm_num : (0 : ℝ) < 2⁻¹) (Real.log_pos (by norm_num : (1 : ℝ) < 2))]

/-- **Proposition 3.7** (`preprint.tex` lines 698–709): global lower bound when
$D_{\mathrm{KL}}[p \Vert q] < \infty$. -/
theorem alphaGeodesicSkewDiv_ge_integral_max (α : ℝ) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    {p q : PosProbDensity μ} (hfin : klDivergence p.toNonneg q ≠ ∞) :
    ∫ x, p x * Real.log (p x / max (p x) (q x)) ∂μ ≤ alphaGeodesicSkewDiv α lam p q := by
  rw [alphaGeodesicSkewDiv_eq_integral_integrand]
  exact integral_mono (integrable_mul_log_div_max p q)
    (integrable_alphaGeodesicSkewIntegrand_of_kl_ne_top α hlam hfin)
    fun x ↦ (alphaGeodesicSkewIntegrand_bounds hlam p.pos q.pos x).1

/-- Unconditional **Proposition 3.7** for $\alpha < 1$ and $\lambda \in [0, 1)$. -/
theorem alphaGeodesicSkewDiv_ge_integral_max_of_lt_one {α : ℝ} (hα : α < 1)
    {lam : ℝ} (hlam : lam ∈ Ico (0 : ℝ) 1) (p q : PosProbDensity μ) :
    ∫ x, p x * Real.log (p x / max (p x) (q x)) ∂μ ≤ alphaGeodesicSkewDiv α lam p q := by
  rw [alphaGeodesicSkewDiv_eq_integral_integrand]
  exact integral_mono (integrable_mul_log_div_max p q)
    (integrable_alphaGeodesicSkewIntegrand_of_lt_one hα hlam p q)
    fun x ↦ (alphaGeodesicSkewIntegrand_bounds ⟨hlam.1, hlam.2.le⟩ p.pos q.pos x).1

/-- **Proposition 3.8** (`preprint.tex` lines 711–722): global upper bound when
$D_{\mathrm{KL}}[p \Vert q] < \infty$. -/
theorem alphaGeodesicSkewDiv_le_integral_min (α : ℝ) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    {p q : PosProbDensity μ} (hfin : klDivergence p.toNonneg q ≠ ∞) :
    alphaGeodesicSkewDiv α lam p q ≤ ∫ x, p x * Real.log (p x / min (p x) (q x)) ∂μ := by
  rw [alphaGeodesicSkewDiv_eq_integral_integrand]
  exact integral_mono (integrable_alphaGeodesicSkewIntegrand_of_kl_ne_top α hlam hfin)
    ((integrable_mul_log_div_min_iff p q).mpr hfin)
    fun x ↦ (alphaGeodesicSkewIntegrand_bounds hlam p.pos q.pos x).2

end LimitsAndGlobalBounds

end Papers.arxiv_2103_17060
