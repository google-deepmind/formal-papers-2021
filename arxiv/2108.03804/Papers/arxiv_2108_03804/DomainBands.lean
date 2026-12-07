module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, "Binomial Line Processes:
   Distance Distributions", arXiv:2108.03804 (v2), https://arxiv.org/abs/2108.03804. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03804.DiskChords

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Clipped and Unclipped Domain-Band Areas (`arXiv:2108.03804v2`)

Exact Lebesgue area formulas for unclipped Poisson line process (PLP) domain bands and clipped
binomial line process (BLP) domain bands in $\mathcal{D}_R = [0, \pi) \times [-R, R]$, together
with genuine-carrier counterexamples documenting the two statement discrepancies in the printed
piecewise display of the BLP domain-band area under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_03804.cylinderDomain`,
  `Papers.arxiv_2108_03804.plpDomainBand`,
  `Papers.arxiv_2108_03804.blpDomainBand`,
  `Papers.arxiv_2108_03804.volume_real_plpDomainBand`: unclipped and clipped domain bands and
  translation-invariant PLP domain-band area $2\pi t$.
- `Papers.arxiv_2108_03804.theta11`,
  `Papers.arxiv_2108_03804.theta12`,
  `Papers.arxiv_2108_03804.theta21`,
  `Papers.arxiv_2108_03804.theta22`,
  `Papers.arxiv_2108_03804.blpDomainArea`,
  `Papers.arxiv_2108_03804.volume_real_blpDomainBand`,
  `Papers.arxiv_2108_03804.volume_real_blpDomainBand_of_nonneg`: critical clipping angles and
  exact closed-form Lebesgue area $\mathcal{A}_D(R, x_t, t)$ across all four geometric regimes.
- `Papers.arxiv_2108_03804.printedBlpDomainAreaRaw`,
  `Papers.arxiv_2108_03804.volume_real_blpDomainBand_ne_printed_of_neg_xt`,
  `Papers.arxiv_2108_03804.volume_real_blpDomainBand_ne_printed_of_large_t`: genuine-carrier
  counterexamples for negative $x_t$ and for full-cylinder saturation $t - |x_t| > R$.

## Source correspondence

- `main.tex` (`\label{eq:domain}`, unlabelled Corollary 1 at
  L281–283, and unlabelled Theorem 1 at L304–326).

## Formalization notes

In `arXiv:2108.03804v2`, the printed piecewise display for $\mathcal{A}_D(x_t, t)$ (L307–325)
checks $|x_t|$ in its case guards while writing un-absoluted $x_t$ inside $\sqrt{1 -
((R \mp t)/x_t)^2}$ and $\arccos((R \mp t)/x_t)$, and omits the full-cylinder saturation regime
$t - |x_t| > R$ (where $\mathcal{B}((x_t, 0), t)$ contains $\mathcal{B}((0, 0), R)$ and the band
area saturates at $2\pi R$ rather than Case 2's formula). Both discrepancies are documented with
concrete counterexamples in `README.md#formalization-notes` and repaired in `blpDomainArea`.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_03804

open MeasureTheory Set
open scoped ENNReal

/-! ### 1. Unclipped and clipped domain bands -/

section Bands

/-- Generating cylinder $\mathcal{D}_R = [0, \pi) \times [-R, R]$ of a BLP with radius $R$. -/
def cylinderDomain (R : ℝ) : Set (ℝ × ℝ) :=
  Set.Ico (0 : ℝ) Real.pi ×ˢ Set.Icc (-R) R

/-- Defining equation for `cylinderDomain`. -/
theorem cylinderDomain_def (R : ℝ) :
    cylinderDomain R = Set.Ico (0 : ℝ) Real.pi ×ˢ Set.Icc (-R) R :=
  (rfl)

/-- `cylinderDomain R` is Borel measurable. -/
theorem measurableSet_cylinderDomain (R : ℝ) : MeasurableSet (cylinderDomain R) :=
  measurableSet_Ico.prod measurableSet_Icc

/-- Real-valued Lebesgue area of `cylinderDomain R` equals $2\pi R$ for $R \ge 0$. -/
theorem volume_real_cylinderDomain {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure (ℝ × ℝ)).real (cylinderDomain R) = 2 * Real.pi * R := by
  rw [cylinderDomain_def, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ico, sub_zero, Real.volume_Icc, show R - -R = 2 * R by ring,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal Real.pi_pos.le, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Unclipped PLP domain band $\{(\theta, r) \in [0, \pi) \times \mathbb{R} :
L(\theta, r) \cap \mathcal{B}((x_t, 0), t) \neq \emptyset\}$. -/
def plpDomainBand (x_t t : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Set.Ico 0 Real.pi ∧
    ((hesseLine p.1 p.2 : Set (EuclideanSpace ℝ (Fin 2))) ∩ testDisk x_t t).Nonempty}

/-- Defining equation for `plpDomainBand`. -/
theorem plpDomainBand_def (x_t t : ℝ) :
    plpDomainBand x_t t =
      {p : ℝ × ℝ | p.1 ∈ Set.Ico 0 Real.pi ∧
        ((hesseLine p.1 p.2 : Set (EuclideanSpace ℝ (Fin 2))) ∩ testDisk x_t t).Nonempty} :=
  (rfl)

@[simp, grind =]
theorem mem_plpDomainBand_iff {x_t t : ℝ} (ht : 0 ≤ t) {p : ℝ × ℝ} :
    p ∈ plpDomainBand x_t t ↔
      p.1 ∈ Set.Ico 0 Real.pi ∧
        p.2 ∈ Set.Icc (x_t * Real.cos p.1 - t) (x_t * Real.cos p.1 + t) := by
  rw [plpDomainBand_def, Set.mem_ofPred_eq, hesseLine_inter_testDisk_nonempty_iff ht,
    Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨h1, hlo, hhi⟩; exact ⟨h1, by linarith, by linarith⟩
  · rintro ⟨h1, hlo, hhi⟩; exact ⟨h1, by linarith, by linarith⟩

/-- `plpDomainBand x_t t` is Borel measurable for $t \ge 0$. -/
theorem measurableSet_plpDomainBand {x_t t : ℝ} (ht : 0 ≤ t) :
    MeasurableSet (plpDomainBand x_t t) := by
  have heq : plpDomainBand x_t t =
      {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | p.1 < Real.pi} ∩
        {p : ℝ × ℝ | x_t * Real.cos p.1 - t ≤ p.2} ∩
        {p : ℝ × ℝ | p.2 ≤ x_t * Real.cos p.1 + t} := by
    ext p
    simp only [mem_plpDomainBand_iff ht, Set.mem_Ico, Set.mem_Icc, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    tauto
  have hcos : Measurable fun p : ℝ × ℝ ↦ x_t * Real.cos p.1 :=
    measurable_const.mul (Real.continuous_cos.measurable.comp measurable_fst)
  rw [heq]
  exact (((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_const)).inter
    (measurableSet_le (hcos.sub measurable_const) measurable_snd)).inter
    (measurableSet_le measurable_snd (hcos.add measurable_const))

/-- For every test abscissa $x_t \in \mathbb{R}$ and disk radius $t \ge 0$, the Lebesgue area of
the unclipped PLP domain band in $[0, \pi) \times \mathbb{R}$ equals $2\pi t$, independently of
$x_t$. -/
theorem volume_real_plpDomainBand (x_t : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (volume : Measure (ℝ × ℝ)).real (plpDomainBand x_t t) = 2 * Real.pi * t := by
  rw [measureReal_def, Measure.volume_eq_prod,
    Measure.prod_apply (measurableSet_plpDomainBand ht)]
  have hfiber : ∀ θ : ℝ, (volume : Measure ℝ) (Prod.mk θ ⁻¹' plpDomainBand x_t t) =
      (Set.Ico (0 : ℝ) Real.pi).indicator (fun _ ↦ ENNReal.ofReal (2 * t)) θ := fun θ ↦ by
    by_cases hθ : θ ∈ Set.Ico 0 Real.pi
    · rw [Set.indicator_of_mem hθ]
      have hpre : Prod.mk θ ⁻¹' plpDomainBand x_t t =
          Set.Icc (x_t * Real.cos θ - t) (x_t * Real.cos θ + t) := by
        ext r; simp [mem_plpDomainBand_iff ht, hθ]
      rw [hpre, Real.volume_Icc]
      congr 1; ring
    · rw [Set.indicator_of_notMem hθ]
      have hemp : Prod.mk θ ⁻¹' plpDomainBand x_t t = ∅ := by
        ext r; simp [mem_plpDomainBand_iff ht, hθ]
      rw [hemp, measure_empty]
  rw [lintegral_congr hfiber, lintegral_indicator_const measurableSet_Ico, Real.volume_Ico,
    sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

/-- Clipped BLP domain band in $\mathcal{D}_R = [0, \pi) \times [-R, R]$. -/
def blpDomainBand (R x_t t : ℝ) : Set (ℝ × ℝ) :=
  plpDomainBand x_t t ∩ cylinderDomain R

/-- Defining equation for `blpDomainBand`. -/
theorem blpDomainBand_def (R x_t t : ℝ) :
    blpDomainBand R x_t t = plpDomainBand x_t t ∩ cylinderDomain R :=
  (rfl)

/-- `blpDomainBand R x_t t` is Borel measurable for $t \ge 0$. -/
theorem measurableSet_blpDomainBand (R x_t : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    MeasurableSet (blpDomainBand R x_t t) :=
  (measurableSet_plpDomainBand ht).inter (measurableSet_cylinderDomain R)

@[simp, grind =]
theorem mem_blpDomainBand_iff {R x_t t : ℝ} (ht : 0 ≤ t) {p : ℝ × ℝ} :
    p ∈ blpDomainBand R x_t t ↔
      p.1 ∈ Set.Ico 0 Real.pi ∧
        p.2 ∈ Set.Icc (max (-R) (x_t * Real.cos p.1 - t)) (min R (x_t * Real.cos p.1 + t)) := by
  rw [blpDomainBand_def, Set.mem_inter_iff, mem_plpDomainBand_iff ht, cylinderDomain_def,
    Set.mem_prod, Set.mem_Icc, Set.mem_Icc, Set.mem_Icc, max_le_iff, le_min_iff]
  tauto

/-- Reflection symmetry: negating $x_t$ reflects `blpDomainBand` in $\theta \mapsto \pi - \theta$
up to the null boundary $\{\theta = 0\}$ and preserves its Lebesgue area. -/
theorem blpDomainBand_eq_cylinderDomain_of_sub_ge {R x_t t : ℝ} (ht : 0 ≤ t)
    (hge : R ≤ t - |x_t|) : blpDomainBand R x_t t = cylinderDomain R := by
  ext ⟨θ, r⟩
  simp only [mem_blpDomainBand_iff ht, cylinderDomain_def, Set.mem_prod, Set.mem_Icc]
  have hcos : |x_t * Real.cos θ| ≤ |x_t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
  have h1 : x_t * Real.cos θ - t ≤ -R := by linarith [(abs_le.mp hcos).2]
  have h2 : R ≤ x_t * Real.cos θ + t := by linarith [(abs_le.mp hcos).1]
  rw [max_eq_left h1, min_eq_left h2]

/-- When $|x_t| + t \le R$, the BLP and PLP domain bands coincide. -/
theorem blpDomainBand_eq_plpDomainBand_of_add_le {R x_t t : ℝ} (ht : 0 ≤ t)
    (hle : |x_t| + t ≤ R) : blpDomainBand R x_t t = plpDomainBand x_t t := by
  ext ⟨θ, r⟩
  simp only [mem_blpDomainBand_iff ht, mem_plpDomainBand_iff ht]
  have hcos : |x_t * Real.cos θ| ≤ |x_t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
  have h1 : -R ≤ x_t * Real.cos θ - t := by linarith [(abs_le.mp hcos).1]
  have h2 : x_t * Real.cos θ + t ≤ R := by linarith [(abs_le.mp hcos).2]
  rw [max_eq_right h1, min_eq_right h2]

end Bands

/-! ### 2. Exact closed-form BLP domain-band area -/

section AreaFormula

/-- Critical clipping angle
$\theta_{11}(R, x_t, t) = \arccos\!\left(\frac{R - t}{|x_t|}\right)$. -/
def theta11 (R x_t t : ℝ) : ℝ :=
  Real.arccos ((R - t) / |x_t|)

/-- Defining equation for `theta11`. -/
theorem theta11_def (R x_t t : ℝ) :
    theta11 R x_t t = Real.arccos ((R - t) / |x_t|) :=
  (rfl)

/-- Critical clipping angle
$\theta_{12}(R, x_t, t) = \arccos\!\left(-\frac{R + t}{|x_t|}\right)$. -/
def theta12 (R x_t t : ℝ) : ℝ :=
  Real.arccos (-((R + t) / |x_t|))

/-- Defining equation for `theta12`. -/
theorem theta12_def (R x_t t : ℝ) :
    theta12 R x_t t = Real.arccos (-((R + t) / |x_t|)) :=
  (rfl)

/-- Critical clipping angle
$\theta_{21}(R, x_t, t) = \arccos\!\left(\frac{R + t}{|x_t|}\right)$. -/
def theta21 (R x_t t : ℝ) : ℝ :=
  Real.arccos ((R + t) / |x_t|)

/-- Defining equation for `theta21`. -/
theorem theta21_def (R x_t t : ℝ) :
    theta21 R x_t t = Real.arccos ((R + t) / |x_t|) :=
  (rfl)

/-- Critical clipping angle
$\theta_{22}(R, x_t, t) = \arccos\!\left(-\frac{R - t}{|x_t|}\right)$. -/
def theta22 (R x_t t : ℝ) : ℝ :=
  Real.arccos (-((R - t) / |x_t|))

/-- Defining equation for `theta22`. -/
theorem theta22_def (R x_t t : ℝ) :
    theta22 R x_t t = Real.arccos (-((R - t) / |x_t|)) :=
  (rfl)

/-- Closed-form Lebesgue area $\mathcal{A}_D(R, x_t, t)$ of the clipped BLP domain band across
all four exhaustive geometric regimes: unclipped ($|x_t| + t \le R$), full-cylinder saturation
($t - |x_t| > R$), single-sided clipping ($|x_t| + t > R$, $t - |x_t| \le R$, $|x_t| - t \le R$),
and double-sided clipping ($|x_t| - t > R$). -/
def blpDomainArea (R x_t t : ℝ) : ℝ :=
  if |x_t| + t ≤ R then
    2 * Real.pi * t
  else if t - |x_t| > R then
    2 * Real.pi * R
  else if |x_t| - t ≤ R then
    2 * (Real.pi * t - |x_t| * Real.sqrt (1 - ((R - t) / |x_t|) ^ 2) +
      (R - t) * theta11 R x_t t)
  else
    2 * (Real.pi * t -
      |x_t| * (Real.sqrt (1 - ((R - t) / |x_t|) ^ 2) - Real.sqrt (1 - ((R + t) / |x_t|) ^ 2)) +
      (R - t) * theta11 R x_t t - (R + t) * theta21 R x_t t)

/-- Defining equation for `blpDomainArea`. -/
theorem blpDomainArea_def (R x_t t : ℝ) :
    blpDomainArea R x_t t =
      if |x_t| + t ≤ R then
        2 * Real.pi * t
      else if t - |x_t| > R then
        2 * Real.pi * R
      else if |x_t| - t ≤ R then
        2 * (Real.pi * t - |x_t| * Real.sqrt (1 - ((R - t) / |x_t|) ^ 2) +
          (R - t) * theta11 R x_t t)
      else
        2 * (Real.pi * t -
          |x_t| * (Real.sqrt (1 - ((R - t) / |x_t|) ^ 2) - Real.sqrt (1 - ((R + t) / |x_t|) ^ 2)) +
          (R - t) * theta11 R x_t t - (R + t) * theta21 R x_t t) :=
  (rfl)

private lemma sliceLength_eq_sub_clipped {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) (u : ℝ) :
    max (0 : ℝ) (min R (u + t) - max (-R) (u - t)) =
      2 * t - min (2 * t) (max 0 (u + t - R)) - min (2 * t) (max 0 (t - R - u)) := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

private lemma continuousOn_clippedIntegrand (R a t : ℝ) :
    ContinuousOn (fun θ : ℝ ↦ min (2 * t) (max 0 (a * Real.cos θ + t - R)))
      (Set.Icc 0 Real.pi) :=
  (continuous_const.min (continuous_const.max
    (((continuous_const.mul Real.continuous_cos).add continuous_const).sub
      continuous_const))).continuousOn

private lemma integral_linear_cos {a b θ₁ θ₂ : ℝ} :
    ∫ θ in θ₁..θ₂, (a * Real.cos θ + b) =
      a * (Real.sin θ₂ - Real.sin θ₁) + b * (θ₂ - θ₁) := by
  have hd : ∀ θ ∈ Set.uIcc θ₁ θ₂,
      HasDerivAt (fun x : ℝ ↦ a * Real.sin x + b * id x) (a * Real.cos θ + b) θ := fun θ _ ↦ by
    simpa only [mul_one] using ((Real.hasDerivAt_sin θ).const_mul a).fun_add
      ((hasDerivAt_id θ).const_mul b)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.mul Real.continuous_cos).add continuous_const).intervalIntegrable _ _)]
  simp only [id_eq]
  ring

private lemma volume_real_blpDomainBand_integral {R x_t t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) :
    (volume : Measure (ℝ × ℝ)).real (blpDomainBand R x_t t) =
      2 * Real.pi * t -
        2 * ∫ θ in 0..Real.pi, min (2 * t) (max 0 (|x_t| * Real.cos θ + t - R)) := by
  let S := blpDomainBand R x_t t
  have hS_meas : MeasurableSet S := measurableSet_blpDomainBand R x_t ht
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_apply hS_meas]
  let g : ℝ → ℝ := fun θ ↦
    max 0 (min R (x_t * Real.cos θ + t) - max (-R) (x_t * Real.cos θ - t))
  have hg_nonneg : ∀ θ, 0 ≤ g θ := fun _ ↦ le_max_left _ _
  have hg_le : ∀ θ, g θ ≤ 2 * R := fun θ ↦ by
    dsimp [g]
    have h1 : min R (x_t * Real.cos θ + t) ≤ R := min_le_left _ _
    have h2 : -R ≤ max (-R) (x_t * Real.cos θ - t) := le_max_left _ _
    exact max_le (by linarith) (by linarith)
  have hcos : Measurable fun θ : ℝ ↦ x_t * Real.cos θ :=
    measurable_const.mul Real.continuous_cos.measurable
  have hg_meas : Measurable g :=
    measurable_const.max ((measurable_const.min (hcos.add measurable_const)).sub
      (measurable_const.max (hcos.sub measurable_const)))
  have hfiber (θ : ℝ) : (volume : Measure ℝ) (Prod.mk θ ⁻¹' S) =
      (Set.Ico (0 : ℝ) Real.pi).indicator (fun x ↦ ENNReal.ofReal (g x)) θ := by
    by_cases hθ : θ ∈ Set.Ico 0 Real.pi
    · rw [Set.indicator_of_mem hθ]
      have hpre : Prod.mk θ ⁻¹' S =
          Set.Icc (max (-R) (x_t * Real.cos θ - t)) (min R (x_t * Real.cos θ + t)) := by
        ext r; simp [S, mem_blpDomainBand_iff ht, hθ]
      rw [hpre, Real.volume_Icc]
      dsimp [g]
      by_cases hdiff : 0 ≤ min R (x_t * Real.cos θ + t) - max (-R) (x_t * Real.cos θ - t)
      · rw [max_eq_right hdiff]
      · have hle : min R (x_t * Real.cos θ + t) - max (-R) (x_t * Real.cos θ - t) ≤ 0 :=
          le_of_not_ge hdiff
        rw [max_eq_left hle, ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_zero]
    · rw [Set.indicator_of_notMem hθ]
      have hemp : Prod.mk θ ⁻¹' S = ∅ := by
        ext r; simp [S, mem_blpDomainBand_iff ht, hθ]
      rw [hemp, measure_empty]
  simp_rw [hfiber, lintegral_indicator measurableSet_Ico]
  have hint_g : IntegrableOn g (Set.Ico 0 Real.pi) volume :=
    Integrable.mono' (integrableOn_const (C := 2 * R)
      (hs := (Real.volume_Ico ▸ ENNReal.ofReal_lt_top).ne))
      hg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (hg_nonneg θ)]; exact hg_le θ)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g (Filter.Eventually.of_forall hg_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg hg_nonneg),
    Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  let a := |x_t|
  let fPos : ℝ → ℝ := fun θ ↦ min (2 * t) (max 0 (x_t * Real.cos θ + t - R))
  let fNeg : ℝ → ℝ := fun θ ↦ min (2 * t) (max 0 (t - R - x_t * Real.cos θ))
  have hf_eq : ∀ θ, g θ = 2 * t - fPos θ - fNeg θ := fun θ ↦
    sliceLength_eq_sub_clipped hR ht (x_t * Real.cos θ)
  have hint_pos : IntervalIntegrable fPos volume 0 Real.pi :=
    (continuousOn_clippedIntegrand R x_t t).intervalIntegrable_of_Icc Real.pi_pos.le
  have hint_neg : IntervalIntegrable fNeg volume 0 Real.pi := by
    have hcont : Continuous fNeg :=
      continuous_const.min (continuous_const.max
        ((continuous_const.sub continuous_const).sub
          (continuous_const.mul Real.continuous_cos)))
    exact hcont.intervalIntegrable 0 Real.pi
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ 2 * t) volume 0 Real.pi :=
    intervalIntegrable_const
  simp_rw [hf_eq]
  rw [intervalIntegral.integral_sub (hint_c.sub hint_pos) hint_neg,
    intervalIntegral.integral_sub hint_c hint_pos, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]
  have hrefl : ∫ θ in 0..Real.pi, fNeg θ = ∫ θ in 0..Real.pi, fPos (Real.pi - θ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [fPos, fNeg, Real.cos_pi_sub]
    ring_nf
  rw [hrefl, intervalIntegral.integral_comp_sub_left fPos Real.pi, sub_zero, sub_self]
  rcases le_or_gt 0 x_t with hx0 | hx0
  · have ha : a = x_t := abs_of_nonneg hx0
    simp only [a, ha, fPos]
    ring
  · have ha : a = -x_t := abs_of_neg hx0
    have hswap : ∫ θ in 0..Real.pi, fPos θ =
        ∫ θ in 0..Real.pi, min (2 * t) (max 0 (a * Real.cos θ + t - R)) := by
      have hrefl2 : ∫ θ in 0..Real.pi, fPos θ =
          ∫ θ in 0..Real.pi, min (2 * t) (max 0 (a * Real.cos (Real.pi - θ) + t - R)) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        have hmul : a * Real.cos (Real.pi - θ) = x_t * Real.cos θ := by
          rw [ha, Real.cos_pi_sub]; ring
        simp only [fPos, hmul]
      rw [hrefl2, intervalIntegral.integral_comp_sub_left
        (fun θ ↦ min (2 * t) (max 0 (a * Real.cos θ + t - R))) Real.pi, sub_zero, sub_self]
    rw [hswap]
    ring

/-- For every $R > 0$, $x_t \in \mathbb{R}$, and $t \ge 0$, the exact Lebesgue area of the clipped
BLP domain band in $[0, \pi) \times [-R, R]$ equals `blpDomainArea R x_t t`. -/
theorem volume_real_blpDomainBand {R : ℝ} (hR : 0 < R) (x_t : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (volume : Measure (ℝ × ℝ)).real (blpDomainBand R x_t t) = blpDomainArea R x_t t := by
  rw [volume_real_blpDomainBand_integral hR ht, blpDomainArea_def]
  set a := |x_t|
  have ha0 : 0 ≤ a := abs_nonneg x_t
  let φ : ℝ → ℝ := fun θ ↦ min (2 * t) (max 0 (a * Real.cos θ + t - R))
  change 2 * Real.pi * t - 2 * ∫ θ in 0..Real.pi, φ θ = _
  split_ifs with h1 h2 h3
  · have hzero : ∫ θ in 0..Real.pi, φ θ = 0 := by
      rw [intervalIntegral.integral_congr (fun θ _ ↦ ?_), intervalIntegral.integral_zero]
      have hcos : a * Real.cos θ ≤ a := mul_le_of_le_one_right ha0 (Real.cos_le_one θ)
      have hle : a * Real.cos θ + t - R ≤ 0 := by linarith
      simp [φ, max_eq_left hle, ht]
    rw [hzero]; ring
  · have hfull : ∫ θ in 0..Real.pi, φ θ = Real.pi * (t - R) := by
      have hcongr : ∫ θ in 0..Real.pi, φ θ = ∫ θ in 0..Real.pi, (a * Real.cos θ + (t - R)) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        have hcos1 : -a ≤ a * Real.cos θ := by nlinarith [Real.neg_one_le_cos θ]
        have hcos2 : a * Real.cos θ ≤ a := mul_le_of_le_one_right ha0 (Real.cos_le_one θ)
        have hge0 : 0 ≤ a * Real.cos θ + t - R := by linarith
        have hle2t : a * Real.cos θ + t - R ≤ 2 * t := by linarith
        simp only [φ, max_eq_right hge0, min_eq_right hle2t]
        ring
      rw [hcongr, integral_linear_cos, Real.sin_pi, Real.sin_zero]
      ring
    rw [hfull]; ring
  · have ha_pos : 0 < a := by
      by_contra hale
      push Not at hale
      have ha_eq : a = 0 := le_antisymm hale ha0
      linarith
    set c := (R - t) / a
    set α := Real.arccos c
    have hc1 : -1 ≤ c := by rw [le_div_iff₀ ha_pos]; linarith
    have hc2 : c ≤ 1 := by rw [div_le_one ha_pos]; linarith
    have hα0 : 0 ≤ α := Real.arccos_nonneg c
    have hαpi : α ≤ Real.pi := Real.arccos_le_pi c
    have hcosα : Real.cos α = c := Real.cos_arccos hc1 hc2
    have hca : c * a = R - t := div_mul_cancel₀ _ ha_pos.ne'
    have hint : IntervalIntegrable φ volume 0 Real.pi :=
      (continuousOn_clippedIntegrand R a t).intervalIntegrable_of_Icc Real.pi_pos.le
    have hu1 : Set.uIcc 0 α ⊆ Set.uIcc 0 Real.pi := by
      rw [Set.uIcc_of_le hα0, Set.uIcc_of_le Real.pi_pos.le]
      exact Set.Icc_subset_Icc_right hαpi
    have hu2 : Set.uIcc α Real.pi ⊆ Set.uIcc 0 Real.pi := by
      rw [Set.uIcc_of_le hαpi, Set.uIcc_of_le Real.pi_pos.le]
      exact Set.Icc_subset_Icc_left hα0
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set hu1) (hint.mono_set hu2)]
    have hpart1 : ∫ θ in 0..α, φ θ = ∫ θ in 0..α, (a * Real.cos θ + (t - R)) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le hα0, Set.mem_Icc] at hθ
      have hcos_ge : c ≤ Real.cos θ := hcosα ▸ Real.strictAntiOn_cos.antitoneOn
        ⟨hθ.1, hθ.2.trans hαpi⟩ ⟨hα0, hαpi⟩ hθ.2
      have hcos_le : a * Real.cos θ ≤ a := mul_le_of_le_one_right ha0 (Real.cos_le_one θ)
      have hm : c * a ≤ Real.cos θ * a := mul_le_mul_of_nonneg_right hcos_ge ha0
      have hge0 : 0 ≤ a * Real.cos θ + t - R := by linarith
      have hle2t : a * Real.cos θ + t - R ≤ 2 * t := by linarith
      simp only [φ, max_eq_right hge0, min_eq_right hle2t]
      ring
    have hpart2 : ∫ θ in α..Real.pi, φ θ = 0 := by
      rw [intervalIntegral.integral_congr (fun θ hθ ↦ ?_), intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le hαpi, Set.mem_Icc] at hθ
      have hcos_le : Real.cos θ ≤ c := hcosα ▸ Real.strictAntiOn_cos.antitoneOn
        ⟨hα0, hαpi⟩ ⟨hα0.trans hθ.1, hθ.2⟩ hθ.1
      have hm : Real.cos θ * a ≤ c * a := mul_le_mul_of_nonneg_right hcos_le ha0
      have hle0 : a * Real.cos θ + t - R ≤ 0 := by linarith
      simp [φ, max_eq_left hle0, ht]
    rw [hpart1, hpart2, add_zero, integral_linear_cos, Real.sin_zero, sub_zero, sub_zero,
      Real.sin_arccos, theta11_def]
    change 2 * Real.pi * t - 2 * (a * Real.sqrt (1 - c ^ 2) + (t - R) * α) =
      2 * (Real.pi * t - a * Real.sqrt (1 - c ^ 2) + (R - t) * α)
    ring
  · push Not at h3
    have ha_pos : 0 < a := by
      by_contra hale
      push Not at hale
      have ha_eq : a = 0 := le_antisymm hale ha0
      linarith
    set c := (R - t) / a
    set d := (R + t) / a
    set α := Real.arccos c
    set β := Real.arccos d
    have hc1 : -1 ≤ c := by rw [le_div_iff₀ ha_pos]; linarith
    have hc2 : c ≤ 1 := by rw [div_le_one ha_pos]; linarith
    have hd1 : -1 ≤ d := by rw [le_div_iff₀ ha_pos]; linarith
    have hd2 : d ≤ 1 := by rw [div_le_one ha_pos]; linarith
    have hcd : c ≤ d := div_le_div_of_nonneg_right (by linarith) ha0
    have hβ0 : 0 ≤ β := Real.arccos_nonneg d
    have hβα : β ≤ α := Real.arccos_le_arccos hcd
    have hα0 : 0 ≤ α := hβ0.trans hβα
    have hαpi : α ≤ Real.pi := Real.arccos_le_pi c
    have hcosα : Real.cos α = c := Real.cos_arccos hc1 hc2
    have hcosβ : Real.cos β = d := Real.cos_arccos hd1 hd2
    have hca : c * a = R - t := div_mul_cancel₀ _ ha_pos.ne'
    have hda : d * a = R + t := div_mul_cancel₀ _ ha_pos.ne'
    have hint : IntervalIntegrable φ volume 0 Real.pi :=
      (continuousOn_clippedIntegrand R a t).intervalIntegrable_of_Icc Real.pi_pos.le
    have hu0α : Set.uIcc 0 α ⊆ Set.uIcc 0 Real.pi := by
      rw [Set.uIcc_of_le hα0, Set.uIcc_of_le Real.pi_pos.le]
      exact Set.Icc_subset_Icc_right hαpi
    have huαpi : Set.uIcc α Real.pi ⊆ Set.uIcc 0 Real.pi := by
      rw [Set.uIcc_of_le hαpi, Set.uIcc_of_le Real.pi_pos.le]
      exact Set.Icc_subset_Icc_left hα0
    have hu0β : Set.uIcc 0 β ⊆ Set.uIcc 0 α := by
      rw [Set.uIcc_of_le hβ0, Set.uIcc_of_le hα0]
      exact Set.Icc_subset_Icc_right hβα
    have huβα : Set.uIcc β α ⊆ Set.uIcc 0 α := by
      rw [Set.uIcc_of_le hβα, Set.uIcc_of_le hα0]
      exact Set.Icc_subset_Icc_left hβ0
    have hint0α : IntervalIntegrable φ volume 0 α := hint.mono_set hu0α
    rw [← intervalIntegral.integral_add_adjacent_intervals hint0α (hint.mono_set huαpi),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hint0α.mono_set hu0β) (hint0α.mono_set huβα)]
    have hpart1 : ∫ θ in 0..β, φ θ = 2 * t * β := by
      have hcongr : ∫ θ in 0..β, φ θ = ∫ _ in 0..β, (2 * t) := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [Set.uIcc_of_le hβ0, Set.mem_Icc] at hθ
        have hcos_ge : d ≤ Real.cos θ := hcosβ ▸ Real.strictAntiOn_cos.antitoneOn
          ⟨hθ.1, hθ.2.trans (hβα.trans hαpi)⟩ ⟨hβ0, hβα.trans hαpi⟩ hθ.2
        have hm : d * a ≤ Real.cos θ * a := mul_le_mul_of_nonneg_right hcos_ge ha0
        have hge2t : 2 * t ≤ a * Real.cos θ + t - R := by linarith
        simp only [φ, max_eq_right (by linarith : (0 : ℝ) ≤ a * Real.cos θ + t - R),
          min_eq_left hge2t]
      rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    have hpart2 : ∫ θ in β..α, φ θ = ∫ θ in β..α, (a * Real.cos θ + (t - R)) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le hβα, Set.mem_Icc] at hθ
      have hcos_ge : c ≤ Real.cos θ := hcosα ▸ Real.strictAntiOn_cos.antitoneOn
        ⟨hβ0.trans hθ.1, hθ.2.trans hαpi⟩ ⟨hβ0.trans hβα, hαpi⟩ hθ.2
      have hcos_le : Real.cos θ ≤ d := hcosβ ▸ Real.strictAntiOn_cos.antitoneOn
        ⟨hβ0, hβα.trans hαpi⟩ ⟨hβ0.trans hθ.1, hθ.2.trans hαpi⟩ hθ.1
      have hm1 : c * a ≤ Real.cos θ * a := mul_le_mul_of_nonneg_right hcos_ge ha0
      have hm2 : Real.cos θ * a ≤ d * a := mul_le_mul_of_nonneg_right hcos_le ha0
      have hge0 : 0 ≤ a * Real.cos θ + t - R := by linarith
      have hle2t : a * Real.cos θ + t - R ≤ 2 * t := by linarith
      simp only [φ, max_eq_right hge0, min_eq_right hle2t]
      ring
    have hpart3 : ∫ θ in α..Real.pi, φ θ = 0 := by
      rw [intervalIntegral.integral_congr (fun θ hθ ↦ ?_), intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le hαpi, Set.mem_Icc] at hθ
      have hcos_le : Real.cos θ ≤ c := hcosα ▸ Real.strictAntiOn_cos.antitoneOn
        ⟨hβ0.trans hβα, hαpi⟩ ⟨(hβ0.trans hβα).trans hθ.1, hθ.2⟩ hθ.1
      have hm : Real.cos θ * a ≤ c * a := mul_le_mul_of_nonneg_right hcos_le ha0
      have hle0 : a * Real.cos θ + t - R ≤ 0 := by linarith
      simp [φ, max_eq_left hle0, ht]
    rw [hpart1, hpart2, hpart3, add_zero, integral_linear_cos, Real.sin_arccos,
      Real.sin_arccos, theta11_def, theta21_def]
    change 2 * Real.pi * t -
        2 * (2 * t * β + (a * (Real.sqrt (1 - c ^ 2) - Real.sqrt (1 - d ^ 2)) +
          (t - R) * (α - β))) =
      2 * (Real.pi * t - a * (Real.sqrt (1 - c ^ 2) - Real.sqrt (1 - d ^ 2)) +
        (R - t) * α - (R + t) * β)
    ring

/-- Boundedness of `blpDomainArea R x_t t`: $0 \le \mathcal{A}_D(R, x_t, t) \le 2\pi R$ for
$R > 0$ and $t \ge 0$. -/
theorem blpDomainArea_mem_Icc {R : ℝ} (hR : 0 < R) (x_t : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    blpDomainArea R x_t t ∈ Set.Icc 0 (2 * Real.pi * R) := by
  rw [← volume_real_blpDomainBand hR x_t ht, Set.mem_Icc]
  refine ⟨measureReal_nonneg, ?_⟩
  rw [← volume_real_cylinderDomain hR.le]
  refine measureReal_mono Set.inter_subset_right ?_
  rw [cylinderDomain_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
    Real.volume_Icc]
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne

/-- Nonnegative-$x_t$ specialization: when $0 \le x_t$ and $t - x_t \le R$, the formula reduces to
the un-absoluted expressions in $x_t$. -/
theorem volume_real_blpDomainBand_of_nonneg {R x_t t : ℝ} (hR : 0 < R) (hx : 0 ≤ x_t)
    (ht : 0 ≤ t) (htsub : t - x_t ≤ R) :
    (volume : Measure (ℝ × ℝ)).real (blpDomainBand R x_t t) =
      if x_t + t ≤ R then
        2 * Real.pi * t
      else if x_t - t ≤ R then
        2 * (Real.pi * t - x_t * Real.sqrt (1 - ((R - t) / x_t) ^ 2) +
          (R - t) * Real.arccos ((R - t) / x_t))
      else
        2 * (Real.pi * t -
          x_t * (Real.sqrt (1 - ((R - t) / x_t) ^ 2) - Real.sqrt (1 - ((R + t) / x_t) ^ 2)) +
          (R - t) * Real.arccos ((R - t) / x_t) - (R + t) * Real.arccos ((R + t) / x_t)) := by
  have hnotsat : ¬ t - x_t > R := by linarith
  rw [volume_real_blpDomainBand hR x_t ht, blpDomainArea_def, theta11_def, theta21_def,
    abs_of_nonneg hx, ite_eq_right_iff.mpr fun h ↦ absurd h hnotsat]

/-! ### 3. Counterexamples to the un-repaired printed display -/

/-- Literal transcription of the three-branch display printed in `arXiv:2108.03804v2` (L307–325),
using $|x_t|$ in the guards and un-absoluted $x_t$ in the branch bodies without a saturation
branch for $t - |x_t| > R$. -/
def printedBlpDomainAreaRaw (R x_t t : ℝ) : ℝ :=
  if |x_t| + t ≤ R then
    2 * Real.pi * t
  else if |x_t| - t ≤ R then
    2 * (Real.pi * t - x_t * Real.sqrt (1 - ((R - t) / x_t) ^ 2) +
      (R - t) * Real.arccos ((R - t) / x_t))
  else
    2 * (Real.pi * t -
      x_t * (Real.sqrt (1 - ((R - t) / x_t) ^ 2) - Real.sqrt (1 - ((R + t) / x_t) ^ 2)) +
      (R - t) * Real.arccos ((R - t) / x_t) - (R + t) * Real.arccos ((R + t) / x_t))

/-- **Counterexample 1 (negative $x_t$):** At $R = 1$, $x_t = -1$, $t = 1$ (standing assumptions
$R > 0$, $t \ge 0$, and $t - |x_t| = 0 \le R$), the true Lebesgue area of `blpDomainBand 1 (-1) 1`
is $2(\pi - 1) > 0$, whereas `printedBlpDomainAreaRaw 1 (-1) 1` evaluates to $2(\pi + 1) > 2\pi$,
exceeding the total area $2\pi$ of $\mathcal{D}_1$. -/
theorem volume_real_blpDomainBand_ne_printed_of_neg_xt :
    (volume : Measure (ℝ × ℝ)).real (blpDomainBand 1 (-1) 1) = 2 * (Real.pi - 1) ∧
      printedBlpDomainAreaRaw 1 (-1) 1 = 2 * (Real.pi + 1) ∧
      (volume : Measure (ℝ × ℝ)).real (blpDomainBand 1 (-1) 1) ≠
        printedBlpDomainAreaRaw 1 (-1) 1 := by
  have hvol : (volume : Measure (ℝ × ℝ)).real (blpDomainBand 1 (-1) 1) = 2 * (Real.pi - 1) := by
    rw [volume_real_blpDomainBand zero_lt_one (-1) zero_le_one, blpDomainArea_def, theta11_def]
    norm_num
  have hraw : printedBlpDomainAreaRaw 1 (-1) 1 = 2 * (Real.pi + 1) := by
    simp only [printedBlpDomainAreaRaw]
    norm_num
  refine ⟨hvol, hraw, ?_⟩
  rw [hvol, hraw]
  linarith

/-- **Counterexample 2 (full-cylinder saturation $t - |x_t| > R$):** When $t - |x_t| > R$, the disk
$\mathcal{B}((x_t, 0), t)$ contains the entire origin disk $\mathcal{B}((0, 0), R)$, so every line
in $\mathcal{D}_R$ intersects the disk and the true band area saturates at $2\pi R$. At $R = 1$,
$x_t = 0$, $t = 2$, the printed Case 2 formula evaluates to $3\pi \ne 2\pi$ (under `0 / 0 = 0`,
$\arccos 0 = \pi/2$), while for $x_t > 0$ with $t - x_t > R$ (e.g. $R = 1$, $x_t = 1$, $t = 3$),
the ratio $(R - t)/x_t = -2$ exits the real domain $[-1, 1]$ of $\arccos$ and $\sqrt{1 - u^2}$. -/
theorem volume_real_blpDomainBand_ne_printed_of_large_t :
    (volume : Measure (ℝ × ℝ)).real (blpDomainBand 1 0 2) = 2 * Real.pi ∧
      ((1 : ℝ) - 3) / (1 : ℝ) ∉ Set.Icc (-1 : ℝ) 1 ∧
      (volume : Measure (ℝ × ℝ)).real (blpDomainBand 1 1 3) = 2 * Real.pi ∧
      (volume : Measure (ℝ × ℝ)).real (blpDomainBand 1 0 2) ≠
        printedBlpDomainAreaRaw 1 0 2 := by
  have hvol0 : (volume : Measure (ℝ × ℝ)).real (blpDomainBand 1 0 2) = 2 * Real.pi := by
    rw [volume_real_blpDomainBand zero_lt_one 0 (by norm_num), blpDomainArea_def]
    norm_num
  have hvol1 : (volume : Measure (ℝ × ℝ)).real (blpDomainBand 1 1 3) = 2 * Real.pi := by
    rw [volume_real_blpDomainBand zero_lt_one 1 (by norm_num), blpDomainArea_def]
    norm_num
  have hraw0 : printedBlpDomainAreaRaw 1 0 2 = 3 * Real.pi := by
    simp only [printedBlpDomainAreaRaw]
    norm_num
    ring
  refine ⟨hvol0, by norm_num, hvol1, ?_⟩
  rw [hvol0, hraw0]
  linarith [Real.pi_pos]

end AreaFormula

end Papers.arxiv_2108_03804
