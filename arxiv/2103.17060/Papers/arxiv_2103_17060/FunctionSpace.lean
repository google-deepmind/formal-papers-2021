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

public import Papers.arxiv_2103_17060.Properties
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Function Spaces Associated with $\alpha$-Geodesical Skew Divergence

Formalization of Section 5 (`preprint.tex` lines 846–973, Theorem 5.1 and Corollary 5.1) of
Kimura and Hino, *$\alpha$-Geodesical Skew Divergence*, `arXiv:2103.17060v4`, under standard
Lean axioms.

## Source correspondence & errata

- **Erratum 5A** (`preprint.tex` L864–869, 878, 957): $\mathcal{F}_q, \mathcal{F}_+$ fail
  vector closure (`not_neg_mem_genFamilyRef`, `not_two_smul_mem_genFamilyRef`,
  `not_add_self_mem_genFamilyRef`, `not_zero_mem_genFamilyPos`, `not_neg_mem_genFamilyPos`).
- **Erratum 5B** (`preprint.tex` L882–883): boundedness and continuity fail $L^r(\nu)$ on
  infinite measures (`not_memLp_gsdProfile_of_infinite_measure`), repaired via finite-measure
  KL moments (`memLp_gsdProfile_of_memLp_klIntegral`).
- **Erratum 5C** (`preprint.tex` L960): $D_{\mathrm{GS}}^{(\alpha,\lambda)}[u \Vert q] = 0
  \iff u = q$ fails for $\alpha < -1$ (`exists_alphaGeodesicSkewDiv_eq_zero_ne_of_neg_three`).
- **Repaired Theorem 5.1 & Corollary 5.1**: closed spans `gsdBanachSpace` and
  `gsdPosBanachSpace` in `MeasureTheory.Lp ℝ r ν` ($1 \le r \le \infty$) with `CompleteSpace`
  via our Riesz–Fischer proof (`isComplete_closedSubmodule_via_riesz_fischer`) and `Bool`
  $L^2(\mathrm{count})$ instantiation.
-/

public section

open MeasureTheory InformationTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_17060

section GeneratingFamilies

variable {X : Type*} [MeasurableSpace X]

/-- Skew-divergence profile $f_q^{(\alpha,\lambda)}(p) =
D_{\mathrm{GS}}^{(\alpha,\lambda)}[p \Vert q]$ (`preprint.tex` line 850). -/
@[nolint defsWithUnderscore]
noncomputable def gsdProfile {μ : Measure X} (q : PosProbDensity μ) (α lam : ℝ) :
    PosProbDensity μ → ℝ := fun p ↦ alphaGeodesicSkewDiv α lam p q
theorem gsdProfile_def {μ : Measure X} (q : PosProbDensity μ) (α lam : ℝ) :
    gsdProfile q α lam = fun p ↦ alphaGeodesicSkewDiv α lam p q := by rfl
@[simp] theorem gsdProfile_apply {μ : Measure X} (q : PosProbDensity μ) (α lam : ℝ)
    (p : PosProbDensity μ) : gsdProfile q α lam p = alphaGeodesicSkewDiv α lam p q := by rfl

/-- Generating family $\mathcal{F}_q = \{f_q^{(\alpha,\lambda)} \mid \alpha \in \mathbb{R},
\lambda \in [0, 1]\}$ (`preprint.tex` line 853). -/
@[nolint defsWithUnderscore]
def genFamilyRef {μ : Measure X} (q : PosProbDensity μ) : Set (PosProbDensity μ → ℝ) :=
  {f | ∃ α : ℝ, ∃ lam ∈ Icc (0 : ℝ) 1, f = gsdProfile q α lam}
theorem genFamilyRef_def {μ : Measure X} (q : PosProbDensity μ) :
    genFamilyRef q = {f | ∃ α : ℝ, ∃ lam ∈ Icc (0 : ℝ) 1, f = gsdProfile q α lam} := by rfl
@[simp] theorem mem_genFamilyRef_iff {μ : Measure X} (q : PosProbDensity μ)
    (f : PosProbDensity μ → ℝ) :
    f ∈ genFamilyRef q ↔ ∃ α : ℝ, ∃ lam ∈ Icc (0 : ℝ) 1, f = gsdProfile q α lam := by rfl

/-- Positive-skew generating family $\mathcal{F}_+ = \{f_q^{(\alpha,\lambda)} \mid
\alpha \in \mathbb{R}, \lambda \in (0, 1], q \in \mathcal{P}\}$ (`preprint.tex` line 954). -/
@[nolint defsWithUnderscore]
def genFamilyPos (μ : Measure X) : Set (PosProbDensity μ → ℝ) :=
  {f | ∃ (α : ℝ) (lam : ℝ) (_ : lam ∈ Ioc (0 : ℝ) 1) (q : PosProbDensity μ),
    f = gsdProfile q α lam}
theorem genFamilyPos_def (μ : Measure X) :
    genFamilyPos μ = {f | ∃ (α : ℝ) (lam : ℝ) (_ : lam ∈ Ioc (0 : ℝ) 1)
      (q : PosProbDensity μ), f = gsdProfile q α lam} := by rfl
@[simp] theorem mem_genFamilyPos_iff (μ : Measure X) (f : PosProbDensity μ → ℝ) :
    f ∈ genFamilyPos μ ↔ ∃ (α : ℝ) (lam : ℝ) (_ : lam ∈ Ioc (0 : ℝ) 1)
      (q : PosProbDensity μ), f = gsdProfile q α lam := by rfl

/-- Every profile in $\mathcal{F}_+$ belongs to $\mathcal{F}_q$ for some reference $q$. -/
theorem genFamilyPos_subset_iUnion_genFamilyRef (μ : Measure X) :
    genFamilyPos μ ⊆ ⋃ q : PosProbDensity μ, genFamilyRef q := by
  rintro f ⟨α, lam, hlam, q, rfl⟩; exact mem_iUnion.mpr ⟨q, α, lam, ⟨hlam.1.le, hlam.2⟩, rfl⟩

end GeneratingFamilies

section GlobalBoundsAndErratum5A

private theorem neg_le_mul_log_div_max {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -b ≤ a * Real.log (a / max a b) := by
  have hneg : -(a * Real.log (a / max a b)) = a * Real.log (max a b / a) := by
    rw [← mul_neg, ← Real.log_inv, inv_div]
  have hprod : a * (max a b / a - 1) ≤ b := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ ha.ne']
    linarith [show max a b ≤ a + b from max_le (by linarith) (by linarith)]
  linarith [hneg ▸ (mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (lt_max_iff.mpr (Or.inl ha)) ha)) ha.le).trans hprod]

private theorem neg_one_le_integral_mul_log_div_max {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (p q : PosProbDensity μ) :
    -1 ≤ ∫ x, p x * Real.log (p x / max (p x) (q x)) ∂μ := by
  have h := integral_mono (show Integrable (fun x ↦ -q x) μ from q.integrable.neg)
    (integrable_mul_log_div_max p q) fun x ↦ neg_le_mul_log_div_max (p.pos x) (q.pos x)
  rw [integral_neg, q.integral_eq_one] at h; exact h

private theorem mul_log_div_min_add_max {X : Type*} {p q : X → ℝ} (hp : ∀ x, p x ≠ 0) (x : X) :
    p x * Real.log (p x / min (p x) (q x)) + p x * Real.log (p x / max (p x) (q x)) =
      p x * Real.log (p x / q x) := by
  rcases le_total (p x) (q x) with h | h
  · rw [min_eq_left h, max_eq_right h, div_self (hp x), Real.log_one, mul_zero, zero_add]
  · rw [min_eq_right h, max_eq_left h, div_self (hp x), Real.log_one, mul_zero, add_zero]

/-- Sharp universal lower bound $-1 \le D_{\mathrm{GS}}^{(\alpha,\lambda)}[p \Vert q]$ for all
$\alpha \in \mathbb{R}$, $\lambda \in [0, 1]$, and $p, q \in \mathcal{P}(\mu)$ with
$D_{\mathrm{KL}}[p \Vert q] < \infty$. -/
theorem neg_one_le_alphaGeodesicSkewDiv {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (α : ℝ) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) {p q : PosProbDensity μ}
    (hfin : klDivergence p.toNonneg q ≠ ∞) : -1 ≤ alphaGeodesicSkewDiv α lam p q :=
  (neg_one_le_integral_mul_log_div_max p q).trans
    (alphaGeodesicSkewDiv_ge_integral_max α hlam hfin)

/-- Sharp universal upper bound $D_{\mathrm{GS}}^{(\alpha,\lambda)}[p \Vert q] \le
D_{\mathrm{KL}}[p \Vert q] + 1$ when $D_{\mathrm{KL}}[p \Vert q] < \infty$. -/
theorem alphaGeodesicSkewDiv_le_klIntegral_add_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (α : ℝ) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) {p q : PosProbDensity μ}
    (hfin : klDivergence p.toNonneg q ≠ ∞) :
    alphaGeodesicSkewDiv α lam p q ≤ klIntegral μ p q + 1 := by
  have hsum : ∫ x, p x * Real.log (p x / min (p x) (q x)) ∂μ +
        ∫ x, p x * Real.log (p x / max (p x) (q x)) ∂μ = klIntegral μ p q := by
    rw [← integral_add ((integrable_mul_log_div_min_iff p q).mpr hfin)
      (integrable_mul_log_div_max p q), klIntegral_def]
    exact integral_congr_ae (Filter.Eventually.of_forall (mul_log_div_min_add_max p.ne_zero))
  linarith [neg_one_le_integral_mul_log_div_max p q,
    alphaGeodesicSkewDiv_le_integral_min α hlam hfin]

/-- Absolute sandwich bound $|D_{\mathrm{GS}}^{(\alpha,\lambda)}[p \Vert q]| \le
D_{\mathrm{KL}}[p \Vert q] + 1$ when $D_{\mathrm{KL}}[p \Vert q] < \infty$. -/
theorem abs_alphaGeodesicSkewDiv_le_klIntegral_add_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (α : ℝ) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) {p q : PosProbDensity μ}
    (hfin : klDivergence p.toNonneg q ≠ ∞) :
    |alphaGeodesicSkewDiv α lam p q| ≤ klIntegral μ p q + 1 := by
  have hkl_nn := klIntegral_nonneg p.toNonneg q hfin
  rw [PosProbDensity.coe_toNonneg] at hkl_nn
  exact abs_le.mpr ⟨by linarith [neg_one_le_alphaGeodesicSkewDiv α hlam hfin, hkl_nn],
    alphaGeodesicSkewDiv_le_klIntegral_add_one α hlam hfin⟩

private theorem integral_count_bool (f : Bool → ℝ) :
    ∫ x, f x ∂(Measure.count : Measure Bool) = f true + f false := by
  rw [integral_fintype Integrable.of_finite]; simp

private theorem klDivergence_bool_ne_top (p q : PosProbDensity (Measure.count : Measure Bool)) :
    klDivergence p.toNonneg q ≠ ∞ :=
  (klDivergence_ne_top_iff p.toNonneg q).mpr Integrable.of_finite

private noncomputable def pTest99 : PosProbDensity (Measure.count : Measure Bool) :=
  boolPosDensity (99 / 100 : ℝ) (by norm_num) (by norm_num)

private theorem one_lt_klIntegral_pTest99 (hw0 : (0 : ℝ) < 100⁻¹) (hw1 : (100⁻¹ : ℝ) < 1) :
    1 < klIntegral (Measure.count : Measure Bool) pTest99
      (boolPosDensity (100⁻¹ : ℝ) hw0 hw1) := by
  rw [klIntegral_def, integral_count_bool]
  simp only [pTest99, boolPosDensity_apply, ↓reduceIte, Bool.false_eq_true]
  have hlog_inv : Real.log ((1 - 99 / 100 : ℝ) / (1 - 100⁻¹)) = -Real.log 99 := by
    rw [show (1 - 99 / 100 : ℝ) / (1 - 100⁻¹) = (99 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hexp_half : Real.exp (2⁻¹ : ℝ) ≤ 2 := by
    have h := Real.add_one_le_exp (-2⁻¹ : ℝ); rw [Real.exp_neg] at h
    nlinarith [Real.exp_pos (2⁻¹ : ℝ), mul_inv_cancel₀ (Real.exp_pos (2⁻¹ : ℝ)).ne']
  have hexp2 : Real.exp (2 : ℝ) < 99 := by
    rw [show (2 : ℝ) = ((4 : ℕ) : ℝ) * (2⁻¹ : ℝ) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 4).trans_lt (by norm_num)
  have hlog99 : (2 : ℝ) < Real.log 99 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp2
  rw [show (99 / 100 : ℝ) / 100⁻¹ = 99 by norm_num, hlog_inv]; linarith

/-- **Erratum 5A** (`preprint.tex` lines 864–869): $\mathcal{F}_q$ is not closed under
negation. -/
theorem not_neg_mem_genFamilyRef :
    let q := boolPosDensity (100⁻¹ : ℝ) (by norm_num) (by norm_num)
    (-gsdProfile q 1 1) ∉ genFamilyRef q := by
  intro q ⟨α, lam, hlam, hEq⟩; have hval := congrFun hEq pTest99
  simp only [Pi.neg_apply, gsdProfile_apply, alphaGeodesicSkewDiv_one_right] at hval
  have hlow := neg_one_le_alphaGeodesicSkewDiv α hlam (klDivergence_bool_ne_top pTest99 q)
  have hkl := one_lt_klIntegral_pTest99 (by norm_num) (by norm_num)
  change 1 < klIntegral (Measure.count : Measure Bool) pTest99 q at hkl; linarith

/-- **Erratum 5A** (`preprint.tex` lines 864–869): $\mathcal{F}_q$ is not closed under scalar
multiplication. -/
theorem not_two_smul_mem_genFamilyRef :
    let q := boolPosDensity (100⁻¹ : ℝ) (by norm_num) (by norm_num)
    ((2 : ℝ) • gsdProfile q 1 1) ∉ genFamilyRef q := by
  intro q ⟨α, lam, hlam, hEq⟩; have hval := congrFun hEq pTest99
  simp only [Pi.smul_apply, smul_eq_mul, gsdProfile_apply,
    alphaGeodesicSkewDiv_one_right] at hval
  have hup := alphaGeodesicSkewDiv_le_klIntegral_add_one α hlam
    (klDivergence_bool_ne_top pTest99 q)
  have hkl := one_lt_klIntegral_pTest99 (by norm_num) (by norm_num)
  change 1 < klIntegral (Measure.count : Measure Bool) pTest99 q at hkl; linarith

/-- **Erratum 5A** (`preprint.tex` lines 864–869): $\mathcal{F}_q$ is not closed under
addition. -/
theorem not_add_self_mem_genFamilyRef :
    let q := boolPosDensity (100⁻¹ : ℝ) (by norm_num) (by norm_num)
    (gsdProfile q 1 1 + gsdProfile q 1 1) ∉ genFamilyRef q := by
  intro q; rw [← two_smul ℝ]; exact not_two_smul_mem_genFamilyRef

/-- **Erratum 5A** (`preprint.tex` line 957): $\mathcal{F}_+$ is not closed under negation. -/
theorem not_neg_mem_genFamilyPos :
    let q := boolPosDensity (100⁻¹ : ℝ) (by norm_num) (by norm_num)
    (-gsdProfile q 1 1) ∉ genFamilyPos (Measure.count : Measure Bool) := by
  intro q ⟨α, lam, hlam, q', hEq⟩; have hval := congrFun hEq pTest99
  simp only [Pi.neg_apply, gsdProfile_apply, alphaGeodesicSkewDiv_one_right] at hval
  have hlow := neg_one_le_alphaGeodesicSkewDiv α ⟨hlam.1.le, hlam.2⟩
    (klDivergence_bool_ne_top pTest99 q')
  have hkl := one_lt_klIntegral_pTest99 (by norm_num) (by norm_num)
  change 1 < klIntegral (Measure.count : Measure Bool) pTest99 q at hkl; linarith

private theorem gsdProfile_ne_zero_of_count_bool (α : ℝ) {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1)
    (q : PosProbDensity (Measure.count : Measure Bool)) : gsdProfile q α lam ≠ 0 := by
  have hlam_cc : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2⟩
  by_cases hcond : (-1 ≤ α ∨ lam = 1)
  · let p := boolPosDensity (if q true = 2⁻¹ then (3⁻¹ : ℝ) else 2⁻¹)
      (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    intro h0; have hp0 := congrFun h0 p; simp only [gsdProfile_apply, Pi.zero_apply] at hp0
    have hpq : p = q := by
      rcases hcond with hα | rfl
      · exact (alphaGeodesicSkewDiv_eq_zero_iff_eq_of_count hα hlam p q
          (klDivergence_bool_ne_top p q)).mp hp0
      · rw [alphaGeodesicSkewDiv_one_right, ← alphaGeodesicSkewDiv_one_right (α := 1)] at hp0
        exact (alphaGeodesicSkewDiv_eq_zero_iff_eq_of_count (by norm_num)
          ⟨by norm_num, le_rfl⟩ p q (klDivergence_bool_ne_top p q)).mp hp0
    have htrue := congrArg (fun d ↦ d true) hpq
    simp only [p, boolPosDensity_apply, ↓reduceIte] at htrue
    split_ifs at htrue with hq <;>
      [exact absurd (htrue.trans hq) (by norm_num); exact hq htrue.symm]
  · push Not at hcond
    have hα_ne : α ≠ 1 := by linarith
    have hlam_oo : lam ∈ Ioo (0 : ℝ) 1 := ⟨hlam.1, lt_of_le_of_ne hlam.2 hcond.2⟩
    let w : ℝ := q true; have hw0 : 0 < w := q.pos true
    have hq_false : q false = 1 - w := by
      have h := q.integral_eq_one; rw [integral_count_bool] at h; dsimp [w]; linarith
    have hw1 : w < 1 := by linarith [q.pos false]
    let g₁ : ℝ → ℝ := fun t ↦ t * Real.log (t / fInterp lam α t w)
    let g₂ : ℝ → ℝ := fun t ↦ (1 - t) * Real.log ((1 - t) / fInterp lam α (1 - t) (1 - w))
    have hf1_pos := fInterp_pos hlam_cc α zero_lt_one hw0
    have hf1_lt : fInterp lam α 1 w < 1 := by
      simpa [max_eq_left hw1.le] using fInterp_lt_max_of_ne hlam_oo α zero_lt_one hw0 hw1.ne'
    have hf_cont : ContinuousAt (fun t ↦ fInterp lam α t w) 1 := by
      have hbase_pos : 0 < (1 - lam) * (1 : ℝ) ^ ((1 - α) / 2) + lam * w ^ ((1 - α) / 2) :=
        add_pos (mul_pos (sub_pos.mpr hlam_oo.2) (Real.rpow_pos_of_pos zero_lt_one _))
          (mul_pos hlam_oo.1 (Real.rpow_pos_of_pos hw0 _))
      exact (((continuousAt_const.mul (continuousAt_id.rpow_const (p := (1 - α) / 2)
        (Or.inl one_ne_zero))).add continuousAt_const).rpow_const (p := 2 / (1 - α))
        (Or.inl hbase_pos.ne')).congr (Filter.Eventually.of_forall fun t ↦ by
          change ((1 - lam) * t ^ ((1 - α) / 2) + lam * w ^ ((1 - α) / 2)) ^ (2 / (1 - α)) = _
          dsimp only; rw [fInterp_def, fMeanGen_of_ne_one hα_ne, fMeanGen_of_ne_one hα_ne,
            fMeanGenInv_of_ne_one hα_ne])
    have hg₁_tend : Filter.Tendsto g₁ (𝓝[<] 1) (nhds (g₁ 1)) :=
      (continuousAt_id.mul ((continuousAt_id.div hf_cont hf1_pos.ne').log
        (div_pos zero_lt_one hf1_pos).ne')).tendsto.mono_left nhdsWithin_le_nhds
    have hg₁_pos : 0 < g₁ 1 := by
      dsimp [g₁]; rw [one_mul]; exact Real.log_pos ((one_lt_div hf1_pos).mpr hf1_lt)
    have hg₂_tend : Filter.Tendsto g₂ (𝓝[<] 1) (nhds 0) := by
      have hsub : Continuous (fun t : ℝ ↦ 1 - t) := continuous_const.sub continuous_id
      have hlow : Filter.Tendsto (fun t : ℝ ↦
          (1 - t) * Real.log (1 - t) - (1 - t) * Real.log (1 - w)) (𝓝[<] 1) (nhds 0) :=
        (show (1 - (1 : ℝ)) * Real.log (1 - 1) - (1 - 1) * Real.log (1 - w) = 0 by simp) ▸
          ((Real.continuous_mul_log.comp hsub).sub
            (hsub.mul continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_ <;>
        filter_upwards [Ioo_mem_nhdsLT hw1] with t ht
      · have h1t := sub_pos.mpr ht.2; have h1w := sub_pos.mpr hw1
        rw [← mul_sub, ← Real.log_div h1t.ne' h1w.ne']
        have hf_pos := fInterp_pos hlam_cc α h1t h1w
        have hf_le : fInterp lam α (1 - t) (1 - w) ≤ 1 - w := by
          simpa [max_eq_right (sub_lt_sub_left ht.1 1).le] using
            fInterp_le_max hlam_cc α h1t h1w
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos h1t h1w)
          (div_le_div_of_nonneg_left h1t.le hf_pos hf_le)) h1t.le
      · have h1t := sub_pos.mpr ht.2
        have hf_pos := fInterp_pos hlam_cc α h1t (sub_pos.mpr hw1)
        have hf_ge : 1 - t ≤ fInterp lam α (1 - t) (1 - w) := by
          simpa [min_eq_left (sub_lt_sub_left ht.1 1).le] using
            min_le_fInterp hlam_cc α h1t (sub_pos.mpr hw1)
        exact mul_nonpos_of_nonneg_of_nonpos h1t.le
          (Real.log_nonpos (div_pos h1t hf_pos).le ((div_le_one hf_pos).mpr hf_ge))
    have hg_tend : Filter.Tendsto (fun t ↦ g₁ t + g₂ t) (𝓝[<] 1) (nhds (g₁ 1)) := by
      simpa using hg₁_tend.add hg₂_tend
    obtain ⟨t, ht_oo, ht_pos⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hw1)
      (hg_tend.eventually (Ioi_mem_nhds hg₁_pos))).exists
    let p := boolPosDensity t (hw0.trans ht_oo.1) ht_oo.2; intro h0
    have hp0 := congrFun h0 p
    rw [gsdProfile_apply, alphaGeodesicSkewDiv_def, integral_count_bool] at hp0
    simp only [p, boolPosDensity_apply, ↓reduceIte, Bool.false_eq_true, hq_false] at hp0
    change g₁ t + g₂ t = 0 at hp0; linarith

/-- **Erratum 5A** (`preprint.tex` line 957): $0 \notin \mathcal{F}_+$ on `Bool` counting
measure. -/
theorem not_zero_mem_genFamilyPos :
    (0 : PosProbDensity (Measure.count : Measure Bool) → ℝ) ∉
      genFamilyPos (Measure.count : Measure Bool) := by
  rintro ⟨α, lam, hlam, q, hEq⟩; exact gsdProfile_ne_zero_of_count_bool α hlam q hEq.symm

end GlobalBoundsAndErratum5A

section Erratum5C

/-- **Erratum 5C** (`preprint.tex` line 960): for $\alpha = -3 < -1$ and $\lambda = 1/2$,
there exist distinct densities $p \neq q$ on `Bool` with
$D_{\mathrm{GS}}^{(-3, 1/2)}[p \Vert q] = 0$. -/
theorem exists_alphaGeodesicSkewDiv_eq_zero_ne_of_neg_three :
    let q := boolPosDensity (5⁻¹ : ℝ) (by norm_num) (by norm_num)
    ∃ p : PosProbDensity (Measure.count : Measure Bool),
      p ≠ q ∧ alphaGeodesicSkewDiv (-3) (2⁻¹) p q = 0 := by
  let q := boolPosDensity (5⁻¹ : ℝ) (by norm_num) (by norm_num)
  let g : ℝ → ℝ := fun t ↦
    t * Real.log (t / √((t ^ 2 + (5⁻¹ : ℝ) ^ 2) / 2)) +
      (1 - t) * Real.log ((1 - t) / √(((1 - t) ^ 2 + (4 / 5 : ℝ) ^ 2) / 2))
  have hf3 {a b : ℝ} : fInterp (2⁻¹ : ℝ) (-3 : ℝ) a b = √((a ^ 2 + b ^ 2) / 2) := by
    rw [fInterp_def, fMeanGen_of_ne_one (by norm_num), fMeanGen_of_ne_one (by norm_num),
      fMeanGenInv_of_ne_one (by norm_num), show (1 - (-3 : ℝ)) / 2 = (2 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast, show (2 : ℝ) / (1 - (-3 : ℝ)) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
    congr 1; ring
  have hlog_sq {a b : ℝ} (ha : 0 < a) :
      Real.log (a / √((a ^ 2 + b ^ 2) / 2)) = 2⁻¹ * Real.log (2 * a ^ 2 / (a ^ 2 + b ^ 2)) := by
    have hsum : 0 < a ^ 2 + b ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg b)
    have hsq : (a / √((a ^ 2 + b ^ 2) / 2)) ^ 2 = 2 * a ^ 2 / (a ^ 2 + b ^ 2) := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hsum.ne']
    rw [← hsq, Real.log_pow, Nat.cast_ofNat]; ring
  have hg_cont : ContinuousOn g (Icc (2⁻¹ : ℝ) (9 / 10 : ℝ)) :=
    (continuousOn_id.mul ((continuousOn_id.div
      ((((continuous_pow 2).add continuous_const).div_const 2).sqrt).continuousOn
        fun _ _ ↦ by dsimp; exact (Real.sqrt_pos.mpr (by positivity)).ne').log
      fun t ht ↦ by dsimp; exact (div_pos (by linarith [ht.1])
        (Real.sqrt_pos.mpr (by positivity))).ne')).add
      ((continuousOn_const.sub continuousOn_id).mul (((continuousOn_const.sub
        continuousOn_id).div (((((continuous_const.sub continuous_id).pow 2).add
          continuous_const).div_const 2).sqrt).continuousOn
        fun _ _ ↦ by dsimp; exact (Real.sqrt_pos.mpr (by positivity)).ne').log fun t ht ↦ by
        dsimp; exact (div_pos (by linarith [ht.2]) (Real.sqrt_pos.mpr (by positivity))).ne'))
  have hg_half_neg : g (2⁻¹ : ℝ) < 0 := by
    dsimp [g]; rw [hlog_sq (by norm_num), hlog_sq (by norm_num)]
    have hm := Real.log_mul (show (50 / 29 : ℝ) ≠ 0 by norm_num)
      (show (50 / 89 : ℝ) ≠ 0 by norm_num)
    have hneg := mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 4⁻¹)
      (Real.log_neg (by norm_num : (0 : ℝ) < 2500 / 2581) (by norm_num : (2500 / 2581 : ℝ) < 1))
    norm_num at hm hneg ⊢; linarith
  have hg_nine_tenths_pos : 0 < g (9 / 10 : ℝ) := by
    dsimp [g]; rw [hlog_sq (by norm_num), hlog_sq (by norm_num)]
    have hp := Real.log_pow (162 / 85 : ℝ) 9
    have hm := Real.log_mul (show ((162 / 85 : ℝ) ^ 9) ≠ 0 by norm_num)
      (show (2 / 65 : ℝ) ≠ 0 by norm_num)
    have hpos := mul_pos (by norm_num : (0 : ℝ) < 20⁻¹)
      (Real.log_pos (by norm_num : (1 : ℝ) < (162 / 85 : ℝ) ^ 9 * (2 / 65)))
    norm_num at hp hm hpos ⊢; linarith
  obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := intermediate_value_Icc (by norm_num : (2⁻¹ : ℝ) ≤ 9 / 10)
    hg_cont ⟨hg_half_neg.le, hg_nine_tenths_pos.le⟩
  let p := boolPosDensity t₀ (by linarith [ht₀_mem.1]) (by linarith [ht₀_mem.2])
  refine ⟨p, ?_, ?_⟩
  · intro hpq; have htrue : p true = q true := congrArg (fun d ↦ d true) hpq
    simp only [p, q, boolPosDensity_apply, ↓reduceIte] at htrue; linarith [ht₀_mem.1]
  · rw [alphaGeodesicSkewDiv_def, integral_count_bool]
    simp only [p, boolPosDensity_apply, ↓reduceIte, Bool.false_eq_true]
    rw [hf3, hf3, show (1 - (5⁻¹ : ℝ)) = 4 / 5 by norm_num]; exact ht₀_zero

/-- **Erratum 5C** (`preprint.tex` line 960): the identity of indiscernibles fails across
arbitrary $\alpha \in \mathbb{R}$ when $\lambda \in (0, 1]$. -/
theorem not_alphaGeodesicSkewDiv_eq_zero_iff_of_lt_neg_one :
    ¬ (∀ (α lam : ℝ), lam ∈ Ioc (0 : ℝ) 1 →
        ∀ (p q : PosProbDensity (Measure.count : Measure Bool)),
          alphaGeodesicSkewDiv α lam p q = 0 ↔ p = q) := by
  intro hall
  obtain ⟨p, hne, hzero⟩ := exists_alphaGeodesicSkewDiv_eq_zero_ne_of_neg_three
  exact hne ((hall (-3) (2⁻¹) ⟨by norm_num, by norm_num⟩ p _).mp hzero)

end Erratum5C

section Erratum5BAndLpIntegrability

/-- **Erratum 5B** (`preprint.tex` lines 882–883): boundedness and continuity of
$f_q^{(\alpha,\lambda)}$ do not imply $L^r(\nu)$-integrability on infinite-measure spaces. -/
theorem not_memLp_gsdProfile_of_infinite_measure {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr_top : r ≠ ∞) :
    let q := boolPosDensity (4⁻¹ : ℝ) (by norm_num) (by norm_num)
    let P : ℕ → PosProbDensity (Measure.count : Measure Bool) :=
      fun _ ↦ boolPosDensity (2⁻¹ : ℝ) (by norm_num) (by norm_num)
    (∀ n, 0 < gsdProfile q 1 1 (P n)) ∧
      ¬ MemLp (fun n ↦ gsdProfile q 1 1 (P n)) r (Measure.count : Measure ℕ) := by
  let q := boolPosDensity (4⁻¹ : ℝ) (by norm_num) (by norm_num)
  let p := boolPosDensity (2⁻¹ : ℝ) (by norm_num) (by norm_num)
  let c : ℝ := gsdProfile q 1 1 p
  have hc_pos : 0 < c := by
    dsimp [c]; rw [gsdProfile_apply, alphaGeodesicSkewDiv_one_right, klIntegral_def,
      integral_count_bool]
    simp only [p, q, boolPosDensity_apply, ↓reduceIte, Bool.false_eq_true]
    have hm := Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) (show (2 / 3 : ℝ) ≠ 0 by norm_num)
    have hp := Real.log_pos (show (1 : ℝ) < 4 / 3 by norm_num)
    norm_num at hm hp ⊢; linarith
  refine ⟨fun _ ↦ hc_pos, ?_⟩
  rw [memLp_const_iff hr0 hr_top]
  rintro (hc0 | hfin)
  · exact hc_pos.ne' hc0
  · rw [Measure.count_univ, ENat.card_eq_top_of_infinite] at hfin; simp at hfin

/-- **Repaired $L^r$ integrability** (`preprint.tex` lines 881–883): on a finite measure space
$(\Omega, \nu)$, $L^r(\nu)$-integrability of $\omega \mapsto D_{\mathrm{KL}}[P(\omega) \Vert q]$
with measurability implies $L^r(\nu)$-integrability of
$\omega \mapsto f_q^{(\alpha,\lambda)}(P(\omega))$. -/
theorem memLp_gsdProfile_of_memLp_klIntegral {X Ω : Type*} [MeasurableSpace X] {μ : Measure X}
    [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {r : ℝ≥0∞}
    {q : PosProbDensity μ} {P : Ω → PosProbDensity μ} {α lam : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hmeas : AEStronglyMeasurable (fun ω ↦ gsdProfile q α lam (P ω)) ν)
    (hfin : ∀ ω, klDivergence (P ω).toNonneg q ≠ ∞)
    (hkl : MemLp (fun ω ↦ klIntegral μ (P ω) q) r ν) :
    MemLp (fun ω ↦ gsdProfile q α lam (P ω)) r ν := by
  refine (hkl.add (memLp_const (1 : ℝ))).mono hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hkl_nn := klIntegral_nonneg (P ω).toNonneg q (hfin ω)
  rw [PosProbDensity.coe_toNonneg] at hkl_nn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, gsdProfile_apply, Pi.add_apply,
    abs_of_nonneg (show 0 ≤ klIntegral μ (P ω) q + 1 by linarith)]
  exact abs_alphaGeodesicSkewDiv_le_klIntegral_add_one α hlam (hfin ω)

/-- On any finite discrete sample space $(\Omega, \nu)$ with finite measure $\nu$, every profile
$\omega \mapsto f_q^{(\alpha,\lambda)}(P(\omega))$ lies in $L^r(\nu)$. -/
theorem memLp_gsdProfile_of_finite {X Ω : Type*} [MeasurableSpace X] {μ : Measure X}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Finite Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] (q : PosProbDensity μ) (P : Ω → PosProbDensity μ)
    (α lam : ℝ) (r : ℝ≥0∞) : MemLp (fun ω ↦ gsdProfile q α lam (P ω)) r ν :=
  MemLp.of_discrete

end Erratum5BAndLpIntegrability

section RieszFischerCompleteness

/-- Rapidly converging subsequence extraction (`preprint.tex` lines 891–901). -/
theorem exists_subseq_norm_sub_lt {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E}
    (hf : CauchySeq f) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      (∀ k m, n k ≤ m → ‖f m - f (n k)‖ < (2 : ℝ)⁻¹ ^ k) ∧
      (∀ k, ‖f (n (k + 1)) - f (n k)‖ < (2 : ℝ)⁻¹ ^ k) := by
  have hN : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N, ‖f m - f l‖ < (2 : ℝ)⁻¹ ^ k := fun k ↦ by
    simpa [dist_eq_norm] using Metric.cauchySeq_iff.mp hf ((2 : ℝ)⁻¹ ^ k) (by positivity)
  choose N hN using hN
  let n : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
  have hn_mono : StrictMono n := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hn_ge : ∀ k, N k ≤ n k := fun k ↦ by cases k <;> [exact le_rfl; exact le_max_right _ _]
  have htail : ∀ k m, n k ≤ m → ‖f m - f (n k)‖ < (2 : ℝ)⁻¹ ^ k := fun k m hm ↦
    hN k m ((hn_ge k).trans hm) (n k) (hn_ge k)
  exact ⟨n, hn_mono, htail, fun k ↦ htail k (n (k + 1)) (hn_mono.monotone (Nat.le_succ k))⟩

private theorem sum_range_half_pow_le (N : ℕ) : ∑ j ∈ Finset.range N, (2 : ℝ)⁻¹ ^ j ≤ 2 := by
  simp_rw [← one_div]
  exact (summable_geometric_two.sum_le_tsum (Finset.range N)
    fun _ _ ↦ by positivity).trans_eq tsum_geometric_two

private theorem eLpNorm_sub_step_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {r : ℝ≥0∞} (u : ℕ → Lp ℝ r ν) (hu : ∀ k, ‖u (k + 1) - u k‖ < (2 : ℝ)⁻¹ ^ k) (j : ℕ) :
    eLpNorm (fun ω ↦ u (j + 1) ω - u j ω) r ν ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) :=
  ((eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm).trans
    (by rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)])).trans_le
    (ENNReal.ofReal_le_ofReal (hu j).le)

private theorem eLpNorm_partial_abs_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (u : ℕ → Lp ℝ r ν)
    (hu : ∀ k, ‖u (k + 1) - u k‖ < (2 : ℝ)⁻¹ ^ k) (N : ℕ) :
    eLpNorm (fun ω ↦ |u 0 ω| + ∑ j ∈ Finset.range N, |u (j + 1) ω - u j ω|) r ν ≤
      ‖u 0‖ₑ + ENNReal.ofReal 2 := by
  let d : ℕ → Ω → ℝ := fun j ω ↦ u (j + 1) ω - u j ω
  have hd_meas : ∀ j, Measurable (d j) := fun j ↦
    (Lp.stronglyMeasurable (u (j + 1))).measurable.sub (Lp.stronglyMeasurable (u j)).measurable
  have h0 : eLpNorm (fun ω ↦ |u 0 ω|) r ν = ‖u 0‖ₑ := by
    rw [Lp.eNorm_def]
    simpa [Real.norm_eq_abs] using eLpNorm_norm (u 0) (Lp.aestronglyMeasurable _)
  have h2 : eLpNorm (fun ω ↦ ∑ j ∈ Finset.range N, |d j ω|) r ν ≤ ENNReal.ofReal 2 := by
    rw [show (fun ω ↦ ∑ j ∈ Finset.range N, |d j ω|) =
        ∑ j ∈ Finset.range N, fun ω ↦ |d j ω| from
      funext fun ω ↦ (Finset.sum_apply ω (Finset.range N) fun j ω' ↦ |d j ω'|).symm]
    have hsum_eq : ∑ j ∈ Finset.range N, eLpNorm (fun ω ↦ |d j ω|) r ν =
        ∑ j ∈ Finset.range N, eLpNorm (d j) r ν := Finset.sum_congr rfl fun j _ ↦ by
      simpa [Real.norm_eq_abs] using eLpNorm_norm (d j) (hd_meas j).aestronglyMeasurable
    refine (eLpNorm_sum_le Fact.out).trans (hsum_eq.symm ▸ ?_)
    exact (Finset.sum_le_sum fun j _ ↦ eLpNorm_sub_step_le u hu j).trans
      ((ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm.trans_le
        (ENNReal.ofReal_le_ofReal (sum_range_half_pow_le N)))
  exact (eLpNorm_add_le Fact.out).trans (add_le_add h0.le h2)

private theorem summable_ae_of_eLpNorm_sub_lt {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (u : ℕ → Lp ℝ r ν)
    (hu : ∀ k, ‖u (k + 1) - u k‖ < (2 : ℝ)⁻¹ ^ k) :
    (∀ᵐ ω ∂ν, Summable fun j ↦ |u (j + 1) ω - u j ω|) ∧
      MemLp (fun ω ↦ |u 0 ω| + ∑' j, |u (j + 1) ω - u j ω|) r ν := by
  let d : ℕ → Ω → ℝ := fun j ω ↦ u (j + 1) ω - u j ω
  have hd_meas : ∀ j, Measurable (d j) := fun j ↦
    (Lp.stronglyMeasurable (u (j + 1))).measurable.sub (Lp.stronglyMeasurable (u j)).measurable
  have hu0_meas : Measurable (u 0 : Ω → ℝ) := (Lp.stronglyMeasurable (u 0)).measurable
  have hg_part_aem : ∀ N,
      AEStronglyMeasurable (fun ω ↦ |u 0 ω| + ∑ j ∈ Finset.range N, |d j ω|) ν := fun N ↦
    (hu0_meas.norm.add (Finset.measurable_fun_sum _ fun j _ ↦
      (hd_meas j).norm)).aestronglyMeasurable
  have hsum_ae : ∀ᵐ ω ∂ν, Summable fun j ↦ |d j ω| := by
    by_cases hr_top : r = ∞
    · subst hr_top
      have hbd : ∀ j, ∀ᵐ ω ∂ν, |d j ω| ≤ (2 : ℝ)⁻¹ ^ j := fun j ↦ by
        filter_upwards [(eLpNorm_exponent_top (hd_meas j).aestronglyMeasurable) ▸
          eNorm_ae_le_eLpNormEssSup (d j) ν] with ω hω
        have hle := hω.trans (eLpNorm_sub_step_le u hu j)
        rwa [← ofReal_norm, Real.norm_eq_abs,
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
      filter_upwards [ae_all_iff.mpr hbd] with ω hω
      exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
        (fun j ↦ (hω j).trans_eq (by rw [← one_div])) summable_geometric_two
    · have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
      let p : ℝ := r.toReal; have hp_pos : 0 < p := ENNReal.toReal_pos hr0 hr_top
      let G : ℕ → Ω → ℝ≥0∞ := fun N ω ↦ (‖u 0 ω‖ₑ + ∑ j ∈ Finset.range N, ‖d j ω‖ₑ) ^ p
      let GSup : Ω → ℝ≥0∞ := fun ω ↦ (‖u 0 ω‖ₑ + ∑' j, ‖d j ω‖ₑ) ^ p
      have hG_sup : ∀ ω, GSup ω = ⨆ N, G N ω := fun ω ↦ by
        dsimp [G, GSup]; rw [ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
        exact OrderIso.map_iSup (ENNReal.orderIsoRpow p hp_pos) _
      have hG_bd : ∀ N, ∫⁻ ω, G N ω ∂ν ≤ (‖u 0‖ₑ + ENNReal.ofReal 2) ^ p := fun N ↦ by
        have hG_eq : ∀ ω, G N ω = ‖|u 0 ω| + ∑ j ∈ Finset.range N, |d j ω|‖ₑ ^ p := fun ω ↦ by
          have hnn : 0 ≤ |u 0 ω| + ∑ j ∈ Finset.range N, |d j ω| :=
            add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          dsimp [G]; simp only [← ofReal_norm, Real.norm_eq_abs]
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _,
            ← ENNReal.ofReal_add (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
          conv_rhs => rw [abs_of_nonneg hnn]
        have heLp_le := eLpNorm_partial_abs_le u hu N
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top (hg_part_aem N),
          one_div] at heLp_le
        have hpow := ENNReal.rpow_le_rpow heLp_le hp_pos.le
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one] at hpow
        simpa only [hG_eq] using hpow
      have hint_lt : ∫⁻ ω, GSup ω ∂ν < ∞ :=
        (lintegral_congr hG_sup).trans_lt ((lintegral_iSup
          (fun N ↦ (hu0_meas.eNorm.add
            (Finset.measurable_fun_sum _ fun j _ ↦ (hd_meas j).eNorm)).pow_const p)
          (fun _ _ hNM ω ↦ by dsimp [G]; exact ENNReal.rpow_le_rpow (add_le_add le_rfl
            (Finset.sum_le_sum_of_subset (Finset.range_mono hNM))) hp_pos.le)).trans_lt
          ((iSup_le hG_bd).trans_lt (ENNReal.rpow_lt_top_of_nonneg hp_pos.le
            (ENNReal.add_ne_top.mpr ⟨eNorm_ne_top, ENNReal.ofReal_ne_top⟩))))
      have hae_lt : ∀ᵐ ω ∂ν, GSup ω < ∞ := ae_lt_top'
        (((Lp.aestronglyMeasurable (u 0)).eNorm.add
          (AEMeasurable.tsum fun j ↦ (hd_meas j).aestronglyMeasurable.eNorm)).pow_const p)
        hint_lt.ne
      filter_upwards [hae_lt] with ω hω
      have hbase_lt : ‖u 0 ω‖ₑ + ∑' j, ‖d j ω‖ₑ < ∞ := by
        by_contra htop; rw [not_lt, top_le_iff] at htop; dsimp [GSup] at hω
        rw [htop, ENNReal.top_rpow_of_pos hp_pos] at hω; exact lt_irrefl _ hω
      simpa only [Real.norm_eq_abs] using
        tsum_eNorm_ne_top_iff_summable_norm.mp (lt_of_le_of_lt le_add_self hbase_lt).ne
  have hg_tend : ∀ᵐ ω ∂ν, Filter.Tendsto (fun N ↦ |u 0 ω| + ∑ j ∈ Finset.range N, |d j ω|)
      Filter.atTop (nhds (|u 0 ω| + ∑' j, |d j ω|)) := by
    filter_upwards [hsum_ae] with ω hω; exact tendsto_const_nhds.add hω.hasSum.tendsto_sum_nat
  refine ⟨hsum_ae, ?_⟩; rw [memLp_iff]
  exact (Lp.eLpNorm_le_of_ae_tendsto (Filter.Eventually.of_forall (eLpNorm_partial_abs_le u hu))
    hg_part_aem (aestronglyMeasurable_of_tendsto_ae Filter.atTop hg_part_aem hg_tend)
    hg_tend).trans_lt (ENNReal.add_lt_top.mpr ⟨eNorm_lt_top, ENNReal.ofReal_lt_top⟩)

/-- **Riesz–Fischer convergence** (`preprint.tex` lines 903–930): if $\|u_{k+1} - u_k\|_r <
2^{-k}$, then $u_k$ converges $\nu$-a.e. and in `MeasureTheory.Lp ℝ r ν` to $f_{\lim}(\omega)
= u_0(\omega) + \sum_{j=0}^\infty (u_{j+1}(\omega) - u_j(\omega))$, dominated by
$|u_0(\omega)| + \sum_{j=0}^\infty |u_{j+1}(\omega) - u_j(\omega)| \in L^r(\nu)$. -/
theorem exists_ae_tendsto_of_summable_norm_sub {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (u : ℕ → Lp ℝ r ν)
    (hu : ∀ k, ‖u (k + 1) - u k‖ < (2 : ℝ)⁻¹ ^ k) :
    ∃ (fLim : Ω → ℝ) (hfLim : MemLp fLim r ν),
      (∀ᵐ ω ∂ν, Summable fun k ↦ |u (k + 1) ω - u k ω|) ∧
      (∀ᵐ ω ∂ν, Filter.Tendsto (fun k ↦ u k ω) Filter.atTop (nhds (fLim ω))) ∧
      (∀ᵐ ω ∂ν, ∀ k, |fLim ω - u k ω| ≤ |u 0 ω| + ∑' j, |u (j + 1) ω - u j ω|) ∧
      Filter.Tendsto u Filter.atTop (nhds (hfLim.toLp fLim)) := by
  obtain ⟨hsum_ae, hg_mem⟩ := summable_ae_of_eLpNorm_sub_lt u hu
  let d : ℕ → Ω → ℝ := fun j ω ↦ u (j + 1) ω - u j ω
  let fLim : Ω → ℝ := fun ω ↦ u 0 ω + ∑' j, d j ω
  have htele : ∀ k ω, u 0 ω + ∑ j ∈ Finset.range k, d j ω = u k ω := fun k ω ↦ by
    dsimp [d]; rw [Finset.sum_range_sub (fun m ↦ u m ω) k]; ring
  have hae_tend : ∀ᵐ ω ∂ν, Filter.Tendsto (fun k ↦ u k ω) Filter.atTop (nhds (fLim ω)) := by
    filter_upwards [hsum_ae] with ω hω
    rw [show (fun k ↦ u k ω) = fun k ↦ u 0 ω + ∑ j ∈ Finset.range k, d j ω from
      funext fun k ↦ (htele k ω).symm]
    exact tendsto_const_nhds.add (Summable.of_abs hω).hasSum.tendsto_sum_nat
  have hae_dom : ∀ᵐ ω ∂ν, ∀ k, |fLim ω - u k ω| ≤ |u 0 ω| + ∑' j, |d j ω| := by
    filter_upwards [hsum_ae] with ω hω k
    have hsub : fLim ω - u k ω = ∑' j, d (j + k) ω := by
      dsimp [fLim]
      rw [← htele k ω, ← Summable.sum_add_tsum_nat_add k (Summable.of_abs hω)]; ring
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, |d j ω| :=
      Finset.sum_nonneg fun j _ ↦ abs_nonneg (d j ω)
    have hnt := norm_tsum_le_tsum_norm (f := fun j ↦ d (j + k) ω)
      (by simpa [Real.norm_eq_abs] using (summable_nat_add_iff k).mpr hω)
    simp only [Real.norm_eq_abs] at hnt
    rw [hsub]; linarith [(Summable.sum_add_tsum_nat_add k hω).symm, abs_nonneg (u 0 ω)]
  have hf_aem := aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (fun k ↦ Lp.aestronglyMeasurable (u k)) hae_tend
  have hf_mem : MemLp fLim r ν := by
    refine hg_mem.mono hf_aem ?_; filter_upwards [hsum_ae] with ω hω
    have hnt := norm_tsum_le_tsum_norm (f := fun j ↦ d j ω)
      (by simpa [Real.norm_eq_abs] using hω)
    simp only [Real.norm_eq_abs] at hnt
    have hnn : 0 ≤ |u 0 ω| + ∑' j, |d j ω| :=
      add_nonneg (abs_nonneg _) (tsum_nonneg fun _ ↦ abs_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; conv_rhs => rw [abs_of_nonneg hnn]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hnt)
  have heLp_tend : Filter.Tendsto (fun k ↦ eLpNorm (⇑(u k) - fLim) r ν)
      Filter.atTop (nhds 0) := by
    have heLp_le : ∀ k, eLpNorm (⇑(u k) - fLim) r ν ≤ ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ k) := by
      intro k
      have hlim_k : ∀ᵐ ω ∂ν, Filter.Tendsto (fun m ↦ (⇑(u k) - ⇑(u m)) ω) Filter.atTop
          (nhds ((⇑(u k) - fLim) ω)) := by
        filter_upwards [hae_tend] with ω hω; exact tendsto_const_nhds.sub hω
      refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := r)
        (fun m ↦ (Lp.aestronglyMeasurable (u k)).sub (Lp.aestronglyMeasurable (u m)))
        (⇑(u k) - fLim) ((Lp.aestronglyMeasurable (u k)).sub hf_aem) hlim_k).trans
        (Filter.liminf_le_of_frequently_le' (Filter.frequently_atTop.mpr fun M ↦ ?_))
      refine ⟨max k M, le_max_right _ _, ?_⟩
      have hsub : eLpNorm (⇑(u k) - ⇑(u (max k M))) r ν =
          ENNReal.ofReal ‖u k - u (max k M)‖ :=
        (eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm).trans
          (by rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)])
      rw [hsub, norm_sub_rev, (Finset.sum_Ico_sub u (le_max_left k M)).symm]
      have hnorm_sum := (norm_sum_le (Finset.Ico k (max k M)) fun j ↦ u (j + 1) - u j).trans
        (Finset.sum_le_sum fun j _ ↦ (hu j).le)
      have hsub_sum : ∑ j ∈ Finset.Ico k (max k M), (2 : ℝ)⁻¹ ^ j =
          (2 : ℝ)⁻¹ ^ k * ∑ j ∈ Finset.range (max k M - k), (2 : ℝ)⁻¹ ^ j := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ pow_add _ _ _
      exact ENNReal.ofReal_le_ofReal (hnorm_sum.trans (hsub_sum ▸ by
        nlinarith [sum_range_half_pow_le (max k M - k),
          pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) k]))
    have hupper_tend : Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ k))
        Filter.atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
      (Filter.Eventually.of_forall fun _ ↦ bot_le) (Filter.Eventually.of_forall heLp_le)
  exact ⟨fLim, hf_mem, hsum_ae, hae_tend, hae_dom,
    Lp.tendsto_Lp_of_tendsto_eLpNorm fLim hf_mem heLp_tend⟩

/-- **Riesz–Fischer completeness** (`preprint.tex` lines 885–932): every closed linear
subspace `V` of `MeasureTheory.Lp ℝ r ν` ($1 \le r \le \infty$) is a `CompleteSpace`. -/
theorem isComplete_closedSubmodule_via_riesz_fischer {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {r : ℝ≥0∞} [Fact (1 ≤ r)] (V : Submodule ℝ (Lp ℝ r ν))
    (hV : IsClosed (V : Set (Lp ℝ r ν))) : CompleteSpace V := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  let fAmb : ℕ → Lp ℝ r ν := fun m ↦ (f m : Lp ℝ r ν)
  have hfAmb : CauchySeq fAmb := uniformContinuous_subtype_val.comp_cauchySeq hf
  obtain ⟨n, hn_mono, _, hn_step⟩ := exists_subseq_norm_sub_lt hfAmb
  obtain ⟨fLim, hfLim, _, _, _, hu_tend⟩ :=
    exists_ae_tendsto_of_summable_norm_sub (fun k ↦ fAmb (n k)) hn_step
  have hf_tend : Filter.Tendsto fAmb Filter.atTop (nhds (hfLim.toLp fLim)) :=
    tendsto_nhds_of_cauchySeq_of_subseq hfAmb hn_mono.tendsto_atTop hu_tend
  exact ⟨⟨hfLim.toLp fLim, hV.mem_of_tendsto hf_tend
    (Filter.Eventually.of_forall fun m ↦ (f m).2)⟩, tendsto_subtype_rng.mpr hf_tend⟩

end RieszFischerCompleteness

section BanachSpacesAndInstantiation

variable {X Ω : Type*} [MeasurableSpace X] {μ : Measure X} [MeasurableSpace Ω]

/-- Canonical $L^r(\nu)$ element for $\omega \mapsto f_q^{(\alpha,\lambda)}(P(\omega))$. -/
@[nolint defsWithUnderscore]
noncomputable def gsdLp {ν : Measure Ω} {r : ℝ≥0∞} (q : PosProbDensity μ)
    (P : Ω → PosProbDensity μ) (α lam : ℝ)
    (hmem : MemLp (fun ω ↦ gsdProfile q α lam (P ω)) r ν) : Lp ℝ r ν :=
  hmem.toLp (fun ω ↦ gsdProfile q α lam (P ω))
theorem gsdLp_def {ν : Measure Ω} {r : ℝ≥0∞} (q : PosProbDensity μ) (P : Ω → PosProbDensity μ)
    (α lam : ℝ) (hmem : MemLp (fun ω ↦ gsdProfile q α lam (P ω)) r ν) :
    gsdLp q P α lam hmem = hmem.toLp (fun ω ↦ gsdProfile q α lam (P ω)) := by rfl
theorem gsdLp_ae_eq {ν : Measure Ω} {r : ℝ≥0∞} (q : PosProbDensity μ) (P : Ω → PosProbDensity μ)
    (α lam : ℝ) (hmem : MemLp (fun ω ↦ gsdProfile q α lam (P ω)) r ν) :
    (gsdLp q P α lam hmem : Ω → ℝ) =ᵐ[ν] fun ω ↦ gsdProfile q α lam (P ω) := hmem.coeFn_toLp

/-- Linear span in `MeasureTheory.Lp ℝ r ν` of the generating family $\mathcal{F}_q$. -/
@[nolint defsWithUnderscore]
noncomputable def gsdSubmodule (q : PosProbDensity μ) (P : Ω → PosProbDensity μ)
    (ν : Measure Ω) (r : ℝ≥0∞) : Submodule ℝ (Lp ℝ r ν) :=
  Submodule.span ℝ {f : Lp ℝ r ν | ∃ α lam : ℝ, lam ∈ Icc (0 : ℝ) 1 ∧
    ∃ hmem : MemLp (fun ω ↦ gsdProfile q α lam (P ω)) r ν, f = gsdLp q P α lam hmem}
theorem gsdSubmodule_def (q : PosProbDensity μ) (P : Ω → PosProbDensity μ) (ν : Measure Ω)
    (r : ℝ≥0∞) : gsdSubmodule q P ν r = Submodule.span ℝ {f : Lp ℝ r ν | ∃ α lam : ℝ,
      lam ∈ Icc (0 : ℝ) 1 ∧ ∃ hmem : MemLp (fun ω ↦ gsdProfile q α lam (P ω)) r ν,
      f = gsdLp q P α lam hmem} := by rfl
theorem gsdLp_mem_gsdSubmodule {ν : Measure Ω} {r : ℝ≥0∞} (q : PosProbDensity μ)
    (P : Ω → PosProbDensity μ) (α : ℝ) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hmem : MemLp (fun ω ↦ gsdProfile q α lam (P ω)) r ν) :
    gsdLp q P α lam hmem ∈ gsdSubmodule q P ν r :=
  Submodule.subset_span ⟨α, lam, hlam, hmem, rfl⟩

/-- **Repaired Theorem 5.1** (`preprint.tex` line 878): closed linear span in
`MeasureTheory.Lp ℝ r ν` generated by $\mathcal{F}_q$ along
$P : \Omega \to \mathcal{P}(\mu)$. -/
@[nolint defsWithUnderscore]
noncomputable def gsdBanachSpace (q : PosProbDensity μ) (P : Ω → PosProbDensity μ)
    (ν : Measure Ω) (r : ℝ≥0∞) [Fact (1 ≤ r)] : Submodule ℝ (Lp ℝ r ν) :=
  (gsdSubmodule q P ν r).topologicalClosure
theorem gsdBanachSpace_def (q : PosProbDensity μ) (P : Ω → PosProbDensity μ) (ν : Measure Ω)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    gsdBanachSpace q P ν r = (gsdSubmodule q P ν r).topologicalClosure := by rfl
theorem gsdSubmodule_le_gsdBanachSpace (q : PosProbDensity μ) (P : Ω → PosProbDensity μ)
    (ν : Measure Ω) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    gsdSubmodule q P ν r ≤ gsdBanachSpace q P ν r :=
  (gsdSubmodule q P ν r).le_topologicalClosure
theorem gsdLp_mem_gsdBanachSpace {ν : Measure Ω} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (q : PosProbDensity μ) (P : Ω → PosProbDensity μ) (α : ℝ) {lam : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1) (hmem : MemLp (fun ω ↦ gsdProfile q α lam (P ω)) r ν) :
    gsdLp q P α lam hmem ∈ gsdBanachSpace q P ν r :=
  gsdSubmodule_le_gsdBanachSpace q P ν r (gsdLp_mem_gsdSubmodule q P α hlam hmem)
theorem isClosed_gsdBanachSpace (q : PosProbDensity μ) (P : Ω → PosProbDensity μ)
    (ν : Measure Ω) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    IsClosed (gsdBanachSpace q P ν r : Set (Lp ℝ r ν)) :=
  (gsdSubmodule q P ν r).isClosed_topologicalClosure

/-- Completeness (**Repaired Theorem 5.1**, `preprint.tex` lines 871–932) of `gsdBanachSpace`
for $1 \le r \le \infty$, proved via `isComplete_closedSubmodule_via_riesz_fischer`. -/
instance instCompleteSpace_gsdBanachSpace (q : PosProbDensity μ) (P : Ω → PosProbDensity μ)
    (ν : Measure Ω) (r : ℝ≥0∞) [Fact (1 ≤ r)] : CompleteSpace (gsdBanachSpace q P ν r) :=
  isComplete_closedSubmodule_via_riesz_fischer _ (isClosed_gsdBanachSpace q P ν r)

/-- Linear span in `MeasureTheory.Lp ℝ r ν` of $\mathcal{F}_+$. -/
@[nolint defsWithUnderscore]
noncomputable def gsdPosSubmodule (P : Ω → PosProbDensity μ) (ν : Measure Ω) (r : ℝ≥0∞) :
    Submodule ℝ (Lp ℝ r ν) :=
  Submodule.span ℝ {f : Lp ℝ r ν | ∃ (α : ℝ) (lam : ℝ) (_ : lam ∈ Ioc (0 : ℝ) 1)
    (q : PosProbDensity μ) (hmem : MemLp (fun ω ↦ gsdProfile q α lam (P ω)) r ν),
    f = gsdLp q P α lam hmem}
theorem gsdPosSubmodule_def (P : Ω → PosProbDensity μ) (ν : Measure Ω) (r : ℝ≥0∞) :
    gsdPosSubmodule P ν r = Submodule.span ℝ {f : Lp ℝ r ν | ∃ (α : ℝ) (lam : ℝ)
      (_ : lam ∈ Ioc (0 : ℝ) 1) (q : PosProbDensity μ)
      (hmem : MemLp (fun ω ↦ gsdProfile q α lam (P ω)) r ν),
      f = gsdLp q P α lam hmem} := by rfl
theorem gsdLp_mem_gsdPosSubmodule {ν : Measure Ω} {r : ℝ≥0∞} (q : PosProbDensity μ)
    (P : Ω → PosProbDensity μ) (α : ℝ) {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1)
    (hmem : MemLp (fun ω ↦ gsdProfile q α lam (P ω)) r ν) :
    gsdLp q P α lam hmem ∈ gsdPosSubmodule P ν r :=
  Submodule.subset_span ⟨α, lam, hlam, q, hmem, rfl⟩

/-- **Repaired Corollary 5.1** (`preprint.tex` line 957): closed linear span in
`MeasureTheory.Lp ℝ r ν` generated by $\mathcal{F}_+$ along
$P : \Omega \to \mathcal{P}(\mu)$. -/
@[nolint defsWithUnderscore]
noncomputable def gsdPosBanachSpace (P : Ω → PosProbDensity μ) (ν : Measure Ω) (r : ℝ≥0∞)
    [Fact (1 ≤ r)] : Submodule ℝ (Lp ℝ r ν) := (gsdPosSubmodule P ν r).topologicalClosure
theorem gsdPosBanachSpace_def (P : Ω → PosProbDensity μ) (ν : Measure Ω) (r : ℝ≥0∞)
    [Fact (1 ≤ r)] :
    gsdPosBanachSpace P ν r = (gsdPosSubmodule P ν r).topologicalClosure := by rfl
theorem gsdPosSubmodule_le_gsdPosBanachSpace (P : Ω → PosProbDensity μ) (ν : Measure Ω)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] : gsdPosSubmodule P ν r ≤ gsdPosBanachSpace P ν r :=
  (gsdPosSubmodule P ν r).le_topologicalClosure
theorem gsdLp_mem_gsdPosBanachSpace {ν : Measure Ω} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (q : PosProbDensity μ) (P : Ω → PosProbDensity μ) (α : ℝ) {lam : ℝ}
    (hlam : lam ∈ Ioc (0 : ℝ) 1) (hmem : MemLp (fun ω ↦ gsdProfile q α lam (P ω)) r ν) :
    gsdLp q P α lam hmem ∈ gsdPosBanachSpace P ν r :=
  gsdPosSubmodule_le_gsdPosBanachSpace P ν r (gsdLp_mem_gsdPosSubmodule q P α hlam hmem)
theorem isClosed_gsdPosBanachSpace (P : Ω → PosProbDensity μ) (ν : Measure Ω) (r : ℝ≥0∞)
    [Fact (1 ≤ r)] : IsClosed (gsdPosBanachSpace P ν r : Set (Lp ℝ r ν)) :=
  (gsdPosSubmodule P ν r).isClosed_topologicalClosure

/-- Completeness (**Repaired Corollary 5.1**) of `gsdPosBanachSpace` for $1 \le r \le \infty$,
proved via `isComplete_closedSubmodule_via_riesz_fischer`. -/
instance instCompleteSpace_gsdPosBanachSpace (P : Ω → PosProbDensity μ) (ν : Measure Ω)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] : CompleteSpace (gsdPosBanachSpace P ν r) :=
  isComplete_closedSubmodule_via_riesz_fischer _ (isClosed_gsdPosBanachSpace P ν r)

/-- Non-degenerate family on `Bool`: $P(\mathrm{true})=(1/2,1/2)$ and
$P(\mathrm{false})=(1/4,3/4)$. -/
@[nolint defsWithUnderscore]
noncomputable def boolSampleFamily (b : Bool) : PosProbDensity (Measure.count : Measure Bool) :=
  if b then boolPosDensity (2⁻¹ : ℝ) (by norm_num) (by norm_num)
  else boolPosDensity (4⁻¹ : ℝ) (by norm_num) (by norm_num)

/-- Reference density $q = (1/3, 2/3)$ on `Bool` under counting measure. -/
@[nolint defsWithUnderscore]
noncomputable def boolRefDensity : PosProbDensity (Measure.count : Measure Bool) :=
  boolPosDensity (3⁻¹ : ℝ) (by norm_num) (by norm_num)

/-- Every divergence profile on `boolSampleFamily` lies in $L^r(\mathrm{count})$. -/
theorem memLp_gsdProfile_boolSampleFamily (α lam : ℝ) (r : ℝ≥0∞) :
    MemLp (fun b ↦ gsdProfile boolRefDensity α lam (boolSampleFamily b)) r
      (Measure.count : Measure Bool) :=
  memLp_gsdProfile_of_finite boolRefDensity boolSampleFamily α lam r

/-- Concrete $L^2(\mathrm{count})$ non-degenerate membership in `gsdBanachSpace`. -/
theorem boolSample_gsdLp_mem_banachSpace :
    gsdLp boolRefDensity boolSampleFamily 1 1 (memLp_gsdProfile_boolSampleFamily 1 1 2) ∈
      gsdBanachSpace boolRefDensity boolSampleFamily (Measure.count : Measure Bool) 2 :=
  gsdLp_mem_gsdBanachSpace boolRefDensity boolSampleFamily 1 ⟨by norm_num, by norm_num⟩ _

/-- Concrete $L^2(\mathrm{count})$ non-degeneracy: the canonical `gsdLp` element is nonzero. -/
theorem boolSample_gsdLp_ne_zero :
    gsdLp boolRefDensity boolSampleFamily 1 1
      (memLp_gsdProfile_boolSampleFamily 1 1 2) ≠ 0 := by
  intro h0
  have hae : (fun b ↦ gsdProfile boolRefDensity 1 1 (boolSampleFamily b)) =ᵐ[Measure.count] 0 :=
    (gsdLp_ae_eq _ _ _ _ _).symm.trans ((Lp.eq_zero_iff_ae_eq_zero).mp h0)
  change (∀ᵐ b ∂Measure.count, gsdProfile boolRefDensity 1 1 (boolSampleFamily b) = 0) at hae
  rw [Measure.ae_count_iff] at hae; have htrue := hae true
  simp only [gsdProfile_apply, boolSampleFamily, ↓reduceIte] at htrue
  have hval := congrArg (fun d ↦ d true) ((alphaGeodesicSkewDiv_eq_zero_iff_eq_of_count
    (by norm_num : (-1 : ℝ) ≤ 1) ⟨by norm_num, le_rfl⟩ _ _
    (klDivergence_bool_ne_top _ _)).mp htrue)
  simp only [boolRefDensity, boolPosDensity_apply, ↓reduceIte] at hval; norm_num at hval

/-- Concrete $L^2(\mathrm{count})$ non-degenerate membership in `gsdPosBanachSpace`. -/
theorem boolSample_gsdLp_mem_posBanachSpace :
    gsdLp boolRefDensity boolSampleFamily 1 1 (memLp_gsdProfile_boolSampleFamily 1 1 2) ∈
      gsdPosBanachSpace boolSampleFamily (Measure.count : Measure Bool) 2 :=
  gsdLp_mem_gsdPosBanachSpace boolRefDensity boolSampleFamily 1 ⟨by norm_num, by norm_num⟩ _

end BanachSpacesAndInstantiation

end Papers.arxiv_2103_17060
