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

public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
public import Mathlib.Probability.CDF
public import Papers.arxiv_2108_03804.DomainBands

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Poisson and Binomial Line Processes, Void Probabilities, and Nearest-Line CDF
(`arXiv:2108.03804v2`)

Stationary Poisson line process (PLP) hitting-count distributions and void probabilities,
Binomial Line Process (BLP) definition via Hesse normal coordinates on $[0, \pi) \times [-R, R]$,
canonical i.i.d. realization with almost-surely distinct lines, isotropic BLP void probabilities,
and nearest-line distance cumulative distribution function (CDF) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_03804.hittingLines`,
  `Papers.arxiv_2108_03804.measurableSet_hittingLines`: Borel measurable locus of planar lines
  intersecting a closed Euclidean disk $\mathcal{B}(c, t)$.
- `Papers.arxiv_2108_03804.plpLineIntensity`,
  `Papers.arxiv_2108_03804.plpLineIntensity_hittingLines`,
  `Papers.arxiv_2108_03804.plp_hittingCount_hasLaw_poisson`,
  `Papers.arxiv_2108_03804.plp_hittingCount_hasLaw_poisson_unit`,
  `Papers.arxiv_2108_03804.plp_hittingCount_not_hasLaw_two_pi_t_of_lam_two`,
  `Papers.arxiv_2108_03804.plp_voidProb_closedBall_center`,
  `Papers.arxiv_2108_03804.plp_voidProb_closedBall`: PLP intensity measure, Corollary 2 Poisson
  count law (for general intensity $\lambda \ge 0$ and unit intensity $\lambda = 1$, together with
  a discrepancy witness at $\lambda = 2$), and void probability $\exp(-2\pi\lambda t)$.
- `Papers.arxiv_2108_03804.uniformCylinderMeasure`,
  `Papers.arxiv_2108_03804.IsBinomialPointProcess`,
  `Papers.arxiv_2108_03804.IsBinomialLineProcess`,
  `Papers.arxiv_2108_03804.isBinomialLineProcess_iff_isBinomialPointProcess`,
  `Papers.arxiv_2108_03804.canonicalBlpMeasure`,
  `Papers.arxiv_2108_03804.canonicalBlp`,
  `Papers.arxiv_2108_03804.isBinomialLineProcess_canonicalBlp`,
  `Papers.arxiv_2108_03804.ae_pairwise_hesseLine_ne_canonicalBlp`: Definition 1, canonical BLP
  probability space, and almost-sure simplicity.
- `Papers.arxiv_2108_03804.blp_voidProb_closedBall_norm`,
  `Papers.arxiv_2108_03804.blp_voidProb_closedBall`,
  `Papers.arxiv_2108_03804.blp_voidProb_closedBall_canonical`: Corollary 3 (exact BLP void
  probability for arbitrary center $c \in \mathbb{R}^2$ and test center $(x_t, 0)$).
- `Papers.arxiv_2108_03804.nearestLineDist`,
  `Papers.arxiv_2108_03804.measurable_nearestLineDist`,
  `Papers.arxiv_2108_03804.probReal_nearestLineDist_le`,
  `Papers.arxiv_2108_03804.cdf_nearestLineDist_eq`,
  `Papers.arxiv_2108_03804.cdf_nearestLineDist_of_neg`: Lemma 1 (exact nearest-line distance
  CDF from $(x_t, 0)$).

## Source correspondence

- `main.tex` (`\label{sec:Cons}`, Definition 1 at L226–229,
  isotropy reduction at L237, Corollary 2 at L290–292, Corollary 3 at L385–390, and Lemma 1 at
  L392–397).

## Formalization notes

In `arXiv:2108.03804v2`, Corollary 2 (L290–292) writes the Poisson hitting-count parameter as
$2\pi t$ in its first sentence while writing the void probability $\exp(-2\pi\lambda t)$ with line
intensity $\lambda$ in its second sentence. For general $\lambda \ge 0$, the Poisson parameter is
$2\pi\lambda t$ (`plp_hittingCount_hasLaw_poisson`), coinciding with $2\pi t$ at $\lambda = 1$
(`plp_hittingCount_hasLaw_poisson_unit`) and differing for $\lambda \ne 1$ with $t > 0$
(`plp_hittingCount_not_hasLaw_two_pi_t_of_lam_two`); see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_03804

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Hitting loci of closed Euclidean disks in `PlanarLine` -/

section HittingLines

/-- The set of planar lines intersecting the closed Euclidean disk
$\mathcal{B}(c, t) \subset \mathbb{R}^2$. -/
def hittingLines (c : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Set PlanarLine :=
  {L : PlanarLine | ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall c t).Nonempty}

/-- Defining equation for `hittingLines`. -/
theorem hittingLines_def (c : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    hittingLines c t =
      {L : PlanarLine |
        ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall c t).Nonempty} :=
  (rfl)

@[simp, grind =]
theorem mem_hittingLines_iff {c : EuclideanSpace ℝ (Fin 2)} {t : ℝ} {L : PlanarLine} :
    L ∈ hittingLines c t ↔
      ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall c t).Nonempty :=
  Iff.rfl

@[simp, grind =]
theorem hittingLines_testDisk (x_t t : ℝ) :
    hittingLines !₂[x_t, 0] t =
      {L : PlanarLine | ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩ testDisk x_t t).Nonempty} := by
  rw [hittingLines_def, testDisk_def]

private lemma hesseLine_inter_closedBall_nonempty_iff (c : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : 0 ≤ t) (θ r : ℝ) :
    ((hesseLine θ r : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall c t).Nonempty ↔
      |r - (c 0 * Real.cos θ + c 1 * Real.sin θ)| ≤ t := by
  rw [← range_lineParam θ r, Set.inter_comm, Set.inter_nonempty_iff_exists_right]
  have hid : ∀ s : ℝ, dist (lineParam θ r s) c ^ 2 =
      (r - (c 0 * Real.cos θ + c 1 * Real.sin θ)) ^ 2 +
        (s - (c 1 * Real.cos θ - c 0 * Real.sin θ)) ^ 2 := fun s ↦ by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, lineParam_apply_zero, lineParam_apply_one,
      sq_abs, sq_abs]
    linear_combination (r ^ 2 + s ^ 2 - c 0 ^ 2 - c 1 ^ 2) * Real.cos_sq_add_sin_sq θ
  constructor
  · rintro ⟨p, ⟨s, rfl⟩, hpB⟩
    rw [Metric.mem_closedBall] at hpB
    have hsq : dist (lineParam θ r s) c ^ 2 ≤ t ^ 2 :=
      sq_le_sq' (by linarith [dist_nonneg (x := lineParam θ r s) (y := c)]) hpB
    rw [hid] at hsq
    have hsq' : (r - (c 0 * Real.cos θ + c 1 * Real.sin θ)) ^ 2 ≤ t ^ 2 := by
      nlinarith [sq_nonneg (s - (c 1 * Real.cos θ - c 0 * Real.sin θ))]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq' ht)
  · intro habs
    set s₀ := c 1 * Real.cos θ - c 0 * Real.sin θ
    refine ⟨lineParam θ r s₀, ⟨s₀, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, ← Real.sqrt_sq dist_nonneg, hid s₀]
    have hsq : (r - (c 0 * Real.cos θ + c 1 * Real.sin θ)) ^ 2 ≤ t ^ 2 :=
      sq_le_sq' (abs_le.mp habs).1 (abs_le.mp habs).2
    have hle : (r - (c 0 * Real.cos θ + c 1 * Real.sin θ)) ^ 2 + (s₀ - s₀) ^ 2 ≤ t ^ 2 := by
      linarith
    exact (Real.sqrt_le_sqrt hle).trans (by rw [Real.sqrt_sq ht])

/-- Coordinate characterization of `hesseLine θ r ∈ hittingLines c t` for $t \ge 0$. -/
theorem hesseLine_mem_hittingLines_iff {c : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ht : 0 ≤ t)
    (θ r : ℝ) :
    hesseLine θ r ∈ hittingLines c t ↔
      |r - (c 0 * Real.cos θ + c 1 * Real.sin θ)| ≤ t := by
  rw [mem_hittingLines_iff]
  exact hesseLine_inter_closedBall_nonempty_iff c ht θ r

private lemma preimage_hesseLine_hittingLines_inter_halfCylinder (c : EuclideanSpace ℝ (Fin 2))
    {t : ℝ} (ht : 0 ≤ t) :
    (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2) ⁻¹' hittingLines c t ∩
        (Set.Ico (0 : ℝ) Real.pi ×ˢ (Set.univ : Set ℝ)) =
      {p : ℝ × ℝ | p.1 ∈ Set.Ico 0 Real.pi ∧
        p.2 ∈ Set.Icc (c 0 * Real.cos p.1 + c 1 * Real.sin p.1 - t)
          (c 0 * Real.cos p.1 + c 1 * Real.sin p.1 + t)} := by
  ext ⟨θ, r⟩
  rw [Set.mem_inter_iff, Set.mem_preimage, hesseLine_mem_hittingLines_iff ht]
  simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hθ⟩; exact ⟨hθ, by linarith, by linarith⟩
  · rintro ⟨hθ, hlo, hhi⟩; exact ⟨⟨by linarith, by linarith⟩, hθ⟩

/-- `hittingLines c t` is Borel measurable in `PlanarLine` for every $c \in \mathbb{R}^2$ and
$t \ge 0$. -/
theorem measurableSet_hittingLines (c : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    MeasurableSet (hittingLines c t) := by
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ Set.Ico 0 Real.pi ∧
      p.2 ∈ Set.Icc (c 0 * Real.cos p.1 + c 1 * Real.sin p.1 - t)
        (c 0 * Real.cos p.1 + c 1 * Real.sin p.1 + t)}
  have hS_meas : MeasurableSet S := by
    have heq : S = {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | p.1 < Real.pi} ∩
        {p : ℝ × ℝ | c 0 * Real.cos p.1 + c 1 * Real.sin p.1 - t ≤ p.2} ∩
        {p : ℝ × ℝ | p.2 ≤ c 0 * Real.cos p.1 + c 1 * Real.sin p.1 + t} := by
      ext p
      simp only [S, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Icc, Set.mem_inter_iff]
      tauto
    have hproj : Measurable fun p : ℝ × ℝ ↦ c 0 * Real.cos p.1 + c 1 * Real.sin p.1 :=
      (measurable_const.mul (Real.continuous_cos.measurable.comp measurable_fst)).add
        (measurable_const.mul (Real.continuous_sin.measurable.comp measurable_fst))
    rw [heq]
    exact (((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)).inter
      (measurableSet_le (hproj.sub measurable_const) measurable_snd)).inter
      (measurableSet_le measurable_snd (hproj.add measurable_const))
  have himg : planarLineToCylinder '' hittingLines c t = S := by
    ext ⟨θ, r⟩
    constructor
    · rintro ⟨L, hL, hcyl⟩
      have hmem : (θ, r) ∈ Set.Ico (0 : ℝ) Real.pi ×ˢ (Set.univ : Set ℝ) := by
        rw [← range_planarLineToCylinder]
        exact ⟨L, hcyl⟩
      have hL_eq : L = hesseLine θ r := by
        simpa [hcyl] using (hesseLine_planarLineToCylinder L).symm
      rw [hL_eq] at hL
      have hmem2 : (θ, r) ∈ (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2) ⁻¹' hittingLines c t ∩
          (Set.Ico 0 Real.pi ×ˢ Set.univ) := ⟨hL, hmem⟩
      rwa [preimage_hesseLine_hittingLines_inter_halfCylinder c ht] at hmem2
    · intro hmem
      dsimp only [S] at hmem
      rw [← preimage_hesseLine_hittingLines_inter_halfCylinder c ht] at hmem
      refine ⟨hesseLine θ r, hmem.1, ?_⟩
      exact planarLineToCylinder_hesseLine hmem.2.1.1 hmem.2.1.2
  rw [← measurableEmbedding_planarLineToCylinder.measurableSet_image, himg]
  exact hS_meas

private lemma volume_preimage_hesseLine_hittingLines (c : EuclideanSpace ℝ (Fin 2))
    {t : ℝ} (ht : 0 ≤ t) :
    ((volume : Measure (ℝ × ℝ)).restrict (Set.Ico (0 : ℝ) Real.pi ×ˢ (Set.univ : Set ℝ)))
        ((fun p : ℝ × ℝ ↦ hesseLine p.1 p.2) ⁻¹' hittingLines c t) =
      ENNReal.ofReal (2 * Real.pi * t) := by
  have hS : MeasurableSet ((fun p : ℝ × ℝ ↦ hesseLine p.1 p.2) ⁻¹' hittingLines c t) :=
    (measurableSet_hittingLines c ht).preimage measurable_hesseLine
  rw [Measure.restrict_apply hS, preimage_hesseLine_hittingLines_inter_halfCylinder c ht,
    Measure.volume_eq_prod]
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ Set.Ico 0 Real.pi ∧
      p.2 ∈ Set.Icc (c 0 * Real.cos p.1 + c 1 * Real.sin p.1 - t)
        (c 0 * Real.cos p.1 + c 1 * Real.sin p.1 + t)}
  have hSm : MeasurableSet S := by
    dsimp only [S]
    rw [← preimage_hesseLine_hittingLines_inter_halfCylinder c ht]
    exact hS.inter (measurableSet_Ico.prod MeasurableSet.univ)
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) S = ENNReal.ofReal (2 * Real.pi * t)
  rw [Measure.prod_apply hSm]
  have hfiber (θ : ℝ) : (volume : Measure ℝ) (Prod.mk θ ⁻¹' S) =
      (Set.Ico (0 : ℝ) Real.pi).indicator (fun _ ↦ ENNReal.ofReal (2 * t)) θ := by
    by_cases hθ : θ ∈ Set.Ico (0 : ℝ) Real.pi
    · rw [Set.indicator_of_mem hθ]
      have hpre : Prod.mk θ ⁻¹' S =
          Set.Icc (c 0 * Real.cos θ + c 1 * Real.sin θ - t)
            (c 0 * Real.cos θ + c 1 * Real.sin θ + t) := by
        ext r
        simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc, hθ, true_and]
      rw [hpre, Real.volume_Icc]
      congr 1; ring
    · rw [Set.indicator_of_notMem hθ]
      have hemp : Prod.mk θ ⁻¹' S = ∅ := by
        ext r
        simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        exact fun h ↦ absurd h hθ
      rw [hemp, measure_empty]
  rw [lintegral_congr hfiber, lintegral_indicator_const measurableSet_Ico, Real.volume_Ico,
    sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

end HittingLines

/-! ### 2. Stationary Poisson line process (PLP) count law and void probability (Corollary 2) -/

section PLP

/-- Intensity measure of a stationary planar Poisson line process (PLP) with line density
$\lambda \ge 0$ on $[0, \pi) \times \mathbb{R}$. -/
def plpLineIntensity (lam : ℝ) : Measure PlanarLine :=
  ((ENNReal.ofReal lam • (volume : Measure (ℝ × ℝ))).restrict
      (Set.Ico (0 : ℝ) Real.pi ×ˢ (Set.univ : Set ℝ))).map
    (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2)

/-- Defining equation for `plpLineIntensity`. -/
theorem plpLineIntensity_def (lam : ℝ) :
    plpLineIntensity lam =
      ((ENNReal.ofReal lam • (volume : Measure (ℝ × ℝ))).restrict
          (Set.Ico (0 : ℝ) Real.pi ×ˢ (Set.univ : Set ℝ))).map
        (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2) :=
  (rfl)

/-- For $\lambda \le 0$, `plpLineIntensity lam` vanishes. -/
theorem plpLineIntensity_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) :
    plpLineIntensity lam = 0 := by
  rw [plpLineIntensity_def, ENNReal.ofReal_eq_zero.mpr hlam, zero_smul, Measure.restrict_zero,
    Measure.map_zero]

instance instSigmaFinitePlpLineIntensity (lam : ℝ) : SigmaFinite (plpLineIntensity lam) := by
  let strip : ℕ → Set PlanarLine := fun n ↦
    planarLineToCylinder ⁻¹' (Set.Ico (0 : ℝ) Real.pi ×ˢ Set.Icc (-(n : ℝ)) (n : ℝ))
  have hmeas : ∀ n, MeasurableSet (strip n) := fun n ↦
    (measurableSet_Ico.prod measurableSet_Icc).preimage measurable_planarLineToCylinder
  have hlt : ∀ n, plpLineIntensity lam (strip n) < ∞ := fun n ↦ by
    rw [plpLineIntensity_def, Measure.map_apply measurable_hesseLine (hmeas n),
      Measure.restrict_apply ((hmeas n).preimage measurable_hesseLine)]
    have hsub : ((fun p : ℝ × ℝ ↦ hesseLine p.1 p.2) ⁻¹' strip n ∩
          (Set.Ico (0 : ℝ) Real.pi ×ˢ (Set.univ : Set ℝ))) ⊆
        Set.Ico (0 : ℝ) Real.pi ×ˢ Set.Icc (-(n : ℝ)) (n : ℝ) := by
      rintro ⟨θ, r⟩ ⟨hmem, hcyl⟩
      change planarLineToCylinder (hesseLine θ r) ∈
        Set.Ico (0 : ℝ) Real.pi ×ˢ Set.Icc (-(n : ℝ)) (n : ℝ) at hmem
      rwa [planarLineToCylinder_hesseLine hcyl.1.1 hcyl.1.2] at hmem
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    rw [smul_apply, smul_eq_mul, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ico, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have huniv : ⋃₀ Set.range strip = Set.univ := by
    rw [Set.sUnion_range]
    ext L
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, strip, Set.mem_preimage]
    have hcyl := range_planarLineToCylinder ▸ Set.mem_range_self L
    obtain ⟨n, hn⟩ := exists_nat_ge |(planarLineToCylinder L).2|
    exact ⟨n, hcyl.1, abs_le.mp hn⟩
  exact Measure.sigmaFinite_of_countable (Set.countable_range strip)
    (by rintro _ ⟨n, rfl⟩; exact hlt n) huniv

/-- Exact intensity measure of the hitting locus `hittingLines c t` under `plpLineIntensity lam`:
$\Lambda_{\mathrm{PLP}}(\mathcal{H}(\mathcal{B}(c, t))) = 2\pi\lambda t$. -/
theorem plpLineIntensity_hittingLines {lam : ℝ} (hlam : 0 ≤ lam)
    (c : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    plpLineIntensity lam (hittingLines c t) = ENNReal.ofReal (2 * Real.pi * lam * t) := by
  have hm := measurableSet_hittingLines c ht
  rw [plpLineIntensity_def, Measure.map_apply measurable_hesseLine hm,
    Measure.restrict_smul, smul_apply, smul_eq_mul,
    volume_preimage_hesseLine_hittingLines c ht,
    ← ENNReal.ofReal_mul hlam]
  congr 1; ring

/-- **Corollary 2 (`arXiv:2108.03804v2`, Section II-B, arbitrary-center count law):** For a PLP
with intensity $\lambda \ge 0$ on `PlanarLine`, the number of lines intersecting
$\mathcal{B}(c, t)$ ($t \ge 0$) is Poisson-distributed with parameter $2\pi\lambda t$. -/
theorem plp_hittingCount_hasLaw_poisson_center {lam : ℝ} (hlam : 0 ≤ lam)
    (c : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun N : Measure PlanarLine ↦ ⌊(N (hittingLines c t)).toNNReal⌋₊)
      (ProbabilityTheory.poissonMeasure (2 * Real.pi * lam * t).toNNReal)
      (plpLineIntensity lam).poissonLaw := by
  have hprm := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (plpLineIntensity lam)
  have hm := measurableSet_hittingLines c ht
  have hint := plpLineIntensity_hittingLines hlam c ht
  have hfin : plpLineIntensity lam (hittingLines c t) < ∞ := by
    rw [hint]; exact ENNReal.ofReal_lt_top
  have heq_param : (2 * Real.pi * lam * t).toNNReal =
      ((plpLineIntensity lam) (hittingLines c t)).toNNReal := by
    rw [hint]; rfl
  simpa only [id_eq, heq_param] using hprm.hasLaw_natFloor hm hfin

/-- **Corollary 2 (`arXiv:2108.03804v2`, Section II-B, repaired count law):** For a PLP with
intensity $\lambda \ge 0$ on `PlanarLine`, the number of lines intersecting
$\mathcal{B}((0, x_t), t)$ ($t \ge 0$) is Poisson-distributed with parameter $2\pi\lambda t$. -/
theorem plp_hittingCount_hasLaw_poisson {lam : ℝ} (hlam : 0 ≤ lam) (x_t : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    HasLaw (fun N : Measure PlanarLine ↦ ⌊(N (hittingLines !₂[0, x_t] t)).toNNReal⌋₊)
      (ProbabilityTheory.poissonMeasure (2 * Real.pi * lam * t).toNNReal)
      (plpLineIntensity lam).poissonLaw :=
  plp_hittingCount_hasLaw_poisson_center hlam !₂[0, x_t] ht

/-- **Corollary 2 (`arXiv:2108.03804v2`, Section II-B, unit-intensity specialization):** At
$\lambda = 1$, the number of lines of `(plpLineIntensity 1).poissonLaw` intersecting
$\mathcal{B}((0, x_t), t)$ ($t \ge 0$) is Poisson-distributed with parameter $2\pi t$. -/
theorem plp_hittingCount_hasLaw_poisson_unit (x_t : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun N : Measure PlanarLine ↦ ⌊(N (hittingLines !₂[0, x_t] t)).toNNReal⌋₊)
      (ProbabilityTheory.poissonMeasure (2 * Real.pi * t).toNNReal)
      (plpLineIntensity 1).poissonLaw := by
  simpa [mul_one] using plp_hittingCount_hasLaw_poisson zero_le_one x_t ht

/-- **Counterexample to un-scaled parameter in Corollary 2:** At $\lambda = 2$, $x_t = 0$, $t = 1$,
the hitting count under `(plpLineIntensity 2).poissonLaw` has law $\mathrm{Po}(4\pi)$ rather than
the un-scaled $\mathrm{Po}(2\pi \cdot 1)$ printed in the first sentence of Corollary 2. -/
theorem plp_hittingCount_not_hasLaw_two_pi_t_of_lam_two :
    ¬ HasLaw
      (fun N : Measure PlanarLine ↦ ⌊(N (hittingLines !₂[0, (0 : ℝ)] 1)).toNNReal⌋₊)
      (ProbabilityTheory.poissonMeasure (2 * Real.pi * 1).toNNReal)
      (plpLineIntensity 2).poissonLaw := by
  intro hbad
  have htrue := plp_hittingCount_hasLaw_poisson (by norm_num : (0 : ℝ) ≤ 2) 0 zero_le_one
  have heq : ProbabilityTheory.poissonMeasure (2 * Real.pi * 1).toNNReal =
      ProbabilityTheory.poissonMeasure (2 * Real.pi * 2 * 1).toNNReal :=
    hbad.map_eq.symm.trans htrue.map_eq
  have h0 := congrArg (fun μ : Measure ℕ ↦ μ.real {0}) heq
  simp only [ProbabilityTheory.poissonMeasure_real_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, mul_one, div_one] at h0
  have hexp := Real.exp_injective h0
  rw [neg_inj, NNReal.coe_inj,
    Real.toNNReal_eq_toNNReal_iff (by positivity) (by positivity)] at hexp
  linarith [Real.pi_pos]

/-- **Corollary 2 (`arXiv:2108.03804v2`, Section II-B, arbitrary-center void probability):** For a
PLP with intensity $\lambda \ge 0$, the void probability that no line intersects
$\mathcal{B}(c, t)$ ($t \ge 0$) equals $\exp(-2\pi\lambda t)$. -/
theorem plp_voidProb_closedBall_center {lam : ℝ} (hlam : 0 ≤ lam)
    (c : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    (plpLineIntensity lam).poissonLaw.voidProb id (hittingLines c t) =
      ENNReal.ofReal (Real.exp (-2 * Real.pi * lam * t)) := by
  have hprm := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (plpLineIntensity lam)
  have hm := measurableSet_hittingLines c ht
  rw [hprm.voidProb_eq hm, plpLineIntensity_hittingLines hlam c ht]
  have hnn : 0 ≤ 2 * Real.pi * lam * t := by positivity
  rw [← Real.coe_toNNReal _ hnn, ← ENNReal.coe_nnreal_eq, ENNReal.expNeg_coe]
  congr 1
  ext
  simp [Real.coe_toNNReal _ hnn]

/-- **Corollary 2 (`arXiv:2108.03804v2`, Section II-B, void probability):** For a PLP with
intensity $\lambda \ge 0$, the void probability that no line intersects $\mathcal{B}((0, x_t), t)$
($t \ge 0$) equals $\exp(-2\pi\lambda t)$. -/
theorem plp_voidProb_closedBall {lam : ℝ} (hlam : 0 ≤ lam) (x_t : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (plpLineIntensity lam).poissonLaw.voidProb id (hittingLines !₂[0, x_t] t) =
      ENNReal.ofReal (Real.exp (-2 * Real.pi * lam * t)) :=
  plp_voidProb_closedBall_center hlam !₂[0, x_t] ht

end PLP

/-! ### 3. Binomial Line Process (BLP): Definition 1 and canonical realization -/

section BLPDefinition

/-- Uniform probability measure on the finite half-cylinder $\mathcal{D}_R = [0, \pi) \times
[-R, R]$ for $R > 0$. -/
def uniformCylinderMeasure (R : ℝ) : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal (2 * Real.pi * R))⁻¹ •
    (volume : Measure (ℝ × ℝ)).restrict (cylinderDomain R)

/-- Defining equation for `uniformCylinderMeasure`. -/
theorem uniformCylinderMeasure_def (R : ℝ) :
    uniformCylinderMeasure R =
      (ENNReal.ofReal (2 * Real.pi * R))⁻¹ •
        (volume : Measure (ℝ × ℝ)).restrict (cylinderDomain R) :=
  (rfl)

/-- Degenerate-radius guard: for $R \le 0$, `uniformCylinderMeasure R` vanishes. -/
theorem uniformCylinderMeasure_of_nonpos {R : ℝ} (hR : R ≤ 0) :
    uniformCylinderMeasure R = 0 := by
  have hvol : (volume : Measure (ℝ × ℝ)) (cylinderDomain R) = 0 := by
    have hle : R - -R ≤ 0 := by linarith
    rw [cylinderDomain_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
      Real.volume_Icc, ENNReal.ofReal_eq_zero.mpr hle]
    simp
  have hrest : (volume : Measure (ℝ × ℝ)).restrict (cylinderDomain R) = 0 :=
    Measure.restrict_eq_zero.mpr hvol
  rw [uniformCylinderMeasure_def, hrest, smul_zero]

/-- For $R > 0$, `uniformCylinderMeasure R` is a probability measure. -/
theorem isProbabilityMeasure_uniformCylinderMeasure {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (uniformCylinderMeasure R) := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [uniformCylinderMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    cylinderDomain_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero,
    Real.volume_Icc, show R - -R = 2 * R by ring, ← ENNReal.ofReal_mul Real.pi_pos.le,
    show Real.pi * (2 * R) = 2 * Real.pi * R by ring]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

/-- Exact real-valued measure of a measurable subset $A \subseteq \mathbb{R} \times \mathbb{R}$
under `uniformCylinderMeasure R` ($R > 0$). -/
theorem uniformCylinderMeasure_real_apply {R : ℝ} (hR : 0 < R) {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) :
    (uniformCylinderMeasure R).real A =
      (volume : Measure (ℝ × ℝ)).real (A ∩ cylinderDomain R) / (2 * Real.pi * R) := by
  rw [measureReal_def, uniformCylinderMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), measureReal_def, ← div_eq_inv_mul]

/-- A finite tuple of $n$ points in $\mathbb{R} \times \mathbb{R}$ is a Binomial Point Process
(BPP) on $\mathcal{D}_R = [0, \pi) \times [-R, R]$ if the points are independent and uniformly
distributed on $\mathcal{D}_R$. -/
def IsBinomialPointProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (Φ : Ω → Fin n → ℝ × ℝ) (R : ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ i : Fin n, Measurable fun ω ↦ Φ ω i) ∧
    iIndepFun (fun (i : Fin n) ω ↦ Φ ω i) P ∧
    ∀ i : Fin n, HasLaw (fun ω ↦ Φ ω i) (uniformCylinderMeasure R) P

/-- Defining equation for `IsBinomialPointProcess`. -/
theorem isBinomialPointProcess_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (Φ : Ω → Fin n → ℝ × ℝ) (R : ℝ) :
    IsBinomialPointProcess P Φ R =
      (IsProbabilityMeasure P ∧
        (∀ i : Fin n, Measurable fun ω ↦ Φ ω i) ∧
        iIndepFun (fun (i : Fin n) ω ↦ Φ ω i) P ∧
        ∀ i : Fin n, HasLaw (fun ω ↦ Φ ω i) (uniformCylinderMeasure R) P) :=
  (rfl)

/-- A finite collection of $n$ planar lines is a Binomial Line Process (BLP) on $\mathcal{D}_R$
if the lines are independent and distributed as the pushforward of `uniformCylinderMeasure R`
under $(\theta, r) \mapsto L(\theta, r)$. -/
def IsBinomialLineProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (Ψ : Ω → Fin n → PlanarLine) (R : ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ i : Fin n, Measurable fun ω ↦ Ψ ω i) ∧
    iIndepFun (fun (i : Fin n) ω ↦ Ψ ω i) P ∧
    ∀ i : Fin n, HasLaw (fun ω ↦ Ψ ω i)
      ((uniformCylinderMeasure R).map (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2)) P

/-- Defining equation for `IsBinomialLineProcess`. -/
theorem isBinomialLineProcess_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (Ψ : Ω → Fin n → PlanarLine) (R : ℝ) :
    IsBinomialLineProcess P Ψ R =
      (IsProbabilityMeasure P ∧
        (∀ i : Fin n, Measurable fun ω ↦ Ψ ω i) ∧
        iIndepFun (fun (i : Fin n) ω ↦ Ψ ω i) P ∧
        ∀ i : Fin n, HasLaw (fun ω ↦ Ψ ω i)
          ((uniformCylinderMeasure R).map (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2)) P) :=
  (rfl)

/-- **Definition 1 (`arXiv:2108.03804v2`, Section II):** For $R > 0$, a collection of $n$ planar
lines is a BLP on $\mathcal{D}_R$ if and only if their generating coordinates in $\mathcal{D}_R$
form a Binomial Point Process (BPP) on $\mathcal{D}_R$. -/
theorem isBinomialLineProcess_iff_isBinomialPointProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {Ψ : Ω → Fin n → PlanarLine} {R : ℝ} (hR : 0 < R) :
    IsBinomialLineProcess P Ψ R ↔
      IsBinomialPointProcess P (fun ω i ↦ planarLineToCylinder (Ψ ω i)) R := by
  have : IsProbabilityMeasure (uniformCylinderMeasure R) :=
    isProbabilityMeasure_uniformCylinderMeasure hR
  have hcomp_id : ((uniformCylinderMeasure R).map (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2)).map
      planarLineToCylinder = uniformCylinderMeasure R := by
    rw [Measure.map_map measurable_planarLineToCylinder measurable_hesseLine]
    ext s hs
    rw [Measure.map_apply (measurable_planarLineToCylinder.comp measurable_hesseLine) hs,
      uniformCylinderMeasure_def, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.restrict_apply (hs.preimage
        (measurable_planarLineToCylinder.comp measurable_hesseLine)),
      Measure.restrict_apply hs]
    congr 2
    ext ⟨θ, r⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply]
    constructor
    · rintro ⟨h1, h2⟩
      have hcyl : θ ∈ Set.Ico 0 Real.pi := (Set.mem_prod.mp (cylinderDomain_def R ▸ h2)).1
      rw [planarLineToCylinder_hesseLine hcyl.1 hcyl.2] at h1
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have hcyl : θ ∈ Set.Ico 0 Real.pi := (Set.mem_prod.mp (cylinderDomain_def R ▸ h2)).1
      rw [planarLineToCylinder_hesseLine hcyl.1 hcyl.2]
      exact ⟨h1, h2⟩
  constructor
  · rintro ⟨hP, hm, hind, hlaw⟩
    refine ⟨hP, fun i ↦ measurable_planarLineToCylinder.comp (hm i), ?_, ?_⟩
    · exact hind.comp (fun _ ↦ planarLineToCylinder) (fun _ ↦ measurable_planarLineToCylinder)
    · intro i
      have hmap := (hasLaw_map measurable_planarLineToCylinder.aemeasurable).comp (hlaw i)
      simpa only [Function.comp_def, hcomp_id] using hmap
  · rintro ⟨hP, hm, hind, hlaw⟩
    have hmΨ : ∀ i : Fin n, Measurable fun ω ↦ Ψ ω i := fun i ↦ by
      have heq : (fun ω ↦ Ψ ω i) =
          (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2) ∘ fun ω ↦ planarLineToCylinder (Ψ ω i) := by
        ext ω : 1
        exact (hesseLine_planarLineToCylinder (Ψ ω i)).symm
      rw [heq]
      exact measurable_hesseLine.comp (hm i)
    refine ⟨hP, hmΨ, ?_, ?_⟩
    · have hind' := hind.comp (fun (_ : Fin n) (p : ℝ × ℝ) ↦ hesseLine p.1 p.2)
        (fun _ ↦ measurable_hesseLine)
      simpa only [Function.comp_def, hesseLine_planarLineToCylinder] using hind'
    · intro i
      have hmap := (hasLaw_map measurable_hesseLine.aemeasurable).comp (hlaw i)
      simpa only [Function.comp_def, hesseLine_planarLineToCylinder] using hmap

private lemma hasLaw_uniformSample_of_iIndepFun {Ω X : Type*} {ι : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
    {μ : Measure X} [IsProbabilityMeasure μ] {f : Ω → ι → X}
    (hf : ∀ i, Measurable fun ω ↦ f ω i)
    (hind : iIndepFun (fun i ω ↦ f ω i) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ f ω i) μ P) :
    HasLaw f (uniformSampleMeasure ι μ) P := by
  have hm : Measurable f := measurable_pi_iff.mpr hf
  refine ⟨hm.aemeasurable, ?_⟩
  rw [uniformSampleMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hpre : f ⁻¹' Set.univ.pi s = ⋂ i : ι, (fun ω ↦ f ω i) ⁻¹' s i := by
    ext ω; simp
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre,
    iIndepFun.meas_iInter hind (fun i ↦ ⟨s i, hs i, rfl⟩)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Measure.map_apply (hf i) (hs i), (hlaw i).map_eq]

/-- Joint product law of a Binomial Point Process `Φ` on $\mathcal{D}_R$ ($R > 0$). -/
theorem hasLaw_uniformSample_of_isBinomialPointProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {Φ : Ω → Fin n → ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hbpp : IsBinomialPointProcess P Φ R) :
    HasLaw Φ (uniformSampleMeasure (Fin n) (uniformCylinderMeasure R)) P := by
  rcases hbpp with ⟨hP, hm, hind, hlaw⟩
  have : IsProbabilityMeasure (uniformCylinderMeasure R) :=
    isProbabilityMeasure_uniformCylinderMeasure hR
  exact hasLaw_uniformSample_of_iIndepFun hm hind hlaw

/-- Joint product law of a Binomial Line Process `Ψ` on $\mathcal{D}_R$ ($R > 0$). -/
theorem hasLaw_uniformSample_of_isBinomialLineProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {Ψ : Ω → Fin n → PlanarLine} {R : ℝ} (hR : 0 < R)
    (hblp : IsBinomialLineProcess P Ψ R) :
    HasLaw Ψ
      (uniformSampleMeasure (Fin n)
        ((uniformCylinderMeasure R).map (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2))) P := by
  rcases hblp with ⟨hP, hm, hind, hlaw⟩
  have : IsProbabilityMeasure (uniformCylinderMeasure R) :=
    isProbabilityMeasure_uniformCylinderMeasure hR
  have : AEMeasurable (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2) (uniformCylinderMeasure R) :=
    measurable_hesseLine.aemeasurable
  have : IsProbabilityMeasure
      ((uniformCylinderMeasure R).map (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2)) :=
    inferInstance
  exact hasLaw_uniformSample_of_iIndepFun hm hind hlaw

/-- Canonical product probability measure `canonicalBlpMeasure n R` on `Fin n → ℝ × ℝ` for a BLP
of $n$ lines with radius $R > 0$. -/
def canonicalBlpMeasure (n : ℕ) (R : ℝ) : Measure (Fin n → ℝ × ℝ) :=
  uniformSampleMeasure (Fin n) (uniformCylinderMeasure R)

/-- Defining equation for `canonicalBlpMeasure`. -/
theorem canonicalBlpMeasure_def (n : ℕ) (R : ℝ) :
    canonicalBlpMeasure n R = uniformSampleMeasure (Fin n) (uniformCylinderMeasure R) :=
  (rfl)

/-- Canonical BLP line map associating to $(\theta_i, r_i)_{i < n}$ the lines
$L(\theta_i, r_i)$. -/
def canonicalBlp (n : ℕ) (ω : Fin n → ℝ × ℝ) (i : Fin n) : PlanarLine :=
  hesseLine (ω i).1 (ω i).2

/-- Defining equation for `canonicalBlp`. -/
theorem canonicalBlp_def (n : ℕ) (ω : Fin n → ℝ × ℝ) (i : Fin n) :
    canonicalBlp n ω i = hesseLine (ω i).1 (ω i).2 :=
  (rfl)

/-- For $R > 0$, `canonicalBlpMeasure n R` is a probability measure. -/
theorem isProbabilityMeasure_canonicalBlpMeasure (n : ℕ) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (canonicalBlpMeasure n R) := by
  have : IsProbabilityMeasure (uniformCylinderMeasure R) :=
    isProbabilityMeasure_uniformCylinderMeasure hR
  rw [canonicalBlpMeasure_def]
  infer_instance

/-- For $R > 0$, `(canonicalBlpMeasure n R, id)` is a Binomial Point Process on $\mathcal{D}_R$. -/
theorem isBinomialPointProcess_canonicalBlp (n : ℕ) {R : ℝ} (hR : 0 < R) :
    IsBinomialPointProcess (canonicalBlpMeasure n R) id R := by
  have : IsProbabilityMeasure (uniformCylinderMeasure R) :=
    isProbabilityMeasure_uniformCylinderMeasure hR
  refine ⟨isProbabilityMeasure_canonicalBlpMeasure n hR,
    fun i ↦ measurable_pi_apply i,
    iIndepFun_eval_uniformSampleMeasure (uniformCylinderMeasure R),
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval_uniformSampleMeasure (uniformCylinderMeasure R) i).map_eq⟩⟩

/-- For $R > 0$, `(canonicalBlpMeasure n R, canonicalBlp n)` is a genuine Binomial Line Process. -/
theorem isBinomialLineProcess_canonicalBlp (n : ℕ) {R : ℝ} (hR : 0 < R) :
    IsBinomialLineProcess (canonicalBlpMeasure n R) (canonicalBlp n) R := by
  have : IsProbabilityMeasure (uniformCylinderMeasure R) :=
    isProbabilityMeasure_uniformCylinderMeasure hR
  refine ⟨isProbabilityMeasure_canonicalBlpMeasure n hR,
    fun i ↦ measurable_hesseLine.comp (measurable_pi_apply i),
    (iIndepFun_eval_uniformSampleMeasure (uniformCylinderMeasure R)).comp
      (fun (_ : Fin n) (p : ℝ × ℝ) ↦ hesseLine p.1 p.2) (fun _ ↦ measurable_hesseLine),
    fun i ↦ ?_⟩
  have hm : Measurable fun ω : Fin n → ℝ × ℝ ↦ canonicalBlp n ω i :=
    measurable_hesseLine.comp (measurable_pi_apply i)
  refine ⟨hm.aemeasurable, ?_⟩
  change (canonicalBlpMeasure n R).map
      ((fun p : ℝ × ℝ ↦ hesseLine p.1 p.2) ∘ fun ω ↦ ω i) = _
  rw [canonicalBlpMeasure_def, ← Measure.map_map measurable_hesseLine (measurable_pi_apply i),
    (measurePreserving_eval_uniformSampleMeasure (uniformCylinderMeasure R) i).map_eq]

private lemma ae_mem_cylinderDomain_uniformCylinderMeasure {R : ℝ} (hR : 0 < R) :
    ∀ᵐ p ∂uniformCylinderMeasure R, p ∈ cylinderDomain R := by
  have : IsProbabilityMeasure (uniformCylinderMeasure R) :=
    isProbabilityMeasure_uniformCylinderMeasure hR
  rw [ae_iff]
  change uniformCylinderMeasure R ((cylinderDomain R)ᶜ) = 0
  rw [uniformCylinderMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_cylinderDomain R).compl, Set.compl_inter_self]
  simp

/-- **Almost-sure simplicity of a BLP:** under `canonicalBlpMeasure n R` ($R > 0$), the $n$ lines
$L_0, \dots, L_{n-1}$ are pairwise distinct almost surely. -/
theorem ae_pairwise_hesseLine_ne_canonicalBlp (n : ℕ) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ ω ∂canonicalBlpMeasure n R,
      Pairwise fun i j : Fin n ↦ canonicalBlp n ω i ≠ canonicalBlp n ω j := by
  have : IsProbabilityMeasure (uniformCylinderMeasure R) :=
    isProbabilityMeasure_uniformCylinderMeasure hR
  have : IsProbabilityMeasure (canonicalBlpMeasure n R) :=
    isProbabilityMeasure_canonicalBlpMeasure n hR
  have : NullSingletonClass (uniformCylinderMeasure R) := ⟨fun x ↦ by
    rw [uniformCylinderMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_singleton x),
      Measure.volume_eq_prod]
    have hsub : {x} ∩ cylinderDomain R ⊆ {x.1} ×ˢ {x.2} := by
      rintro ⟨a, b⟩ ⟨hab, _⟩
      cases hab
      exact ⟨rfl, rfl⟩
    rw [measure_mono_null hsub (by simp), mul_zero]⟩
  have hall : ∀ i j : Fin n, i ≠ j →
      ∀ᵐ ω ∂canonicalBlpMeasure n R, canonicalBlp n ω i ≠ canonicalBlp n ω j := by
    intro i j hij
    have hae_i : ∀ᵐ ω ∂canonicalBlpMeasure n R, ω i ∈ cylinderDomain R :=
      (measurePreserving_eval_uniformSampleMeasure (uniformCylinderMeasure R) i
        ).quasiMeasurePreserving.ae (ae_mem_cylinderDomain_uniformCylinderMeasure hR)
    have hae_j : ∀ᵐ ω ∂canonicalBlpMeasure n R, ω j ∈ cylinderDomain R :=
      (measurePreserving_eval_uniformSampleMeasure (uniformCylinderMeasure R) j
        ).quasiMeasurePreserving.ae (ae_mem_cylinderDomain_uniformCylinderMeasure hR)
    have hae_ne : ∀ᵐ ω ∂canonicalBlpMeasure n R, ω i ≠ ω j := by
      have hind : IndepFun (fun ω : Fin n → ℝ × ℝ ↦ ω i) (fun ω ↦ ω j)
          (canonicalBlpMeasure n R) :=
        (iIndepFun_eval_uniformSampleMeasure (uniformCylinderMeasure R)).indepFun hij
      have hm : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 = p.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      rw [ae_iff]
      have hpre : {ω : Fin n → ℝ × ℝ | ¬ ω i ≠ ω j} =
          (fun ω ↦ (ω i, ω j)) ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 = p.2} := by
        ext ω; simp
      rw [hpre,
        ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hm,
        hind.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
          (measurable_pi_apply j).aemeasurable,
        canonicalBlpMeasure_def,
        (measurePreserving_eval_uniformSampleMeasure (uniformCylinderMeasure R) i).map_eq,
        (measurePreserving_eval_uniformSampleMeasure (uniformCylinderMeasure R) j).map_eq,
        Measure.prod_apply hm]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y ↦ ?_)
      have hslice : Prod.mk y ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 = p.2} = {y} := by
        ext x; simp [eq_comm]
      dsimp only
      rw [hslice, measure_singleton]
      rfl
    filter_upwards [hae_i, hae_j, hae_ne] with ω hi hj hne heq
    have hi' : ω i ∈ cylinderDomain R := hi
    have hj' : ω j ∈ cylinderDomain R := hj
    rw [cylinderDomain_def] at hi' hj'
    apply hne
    exact hesseLine_injOn_halfCylinder ⟨hi'.1, Set.mem_univ _⟩ ⟨hj'.1, Set.mem_univ _⟩ heq
  have hall' : ∀ᵐ ω ∂canonicalBlpMeasure n R,
      ∀ i j : Fin n, i ≠ j → canonicalBlp n ω i ≠ canonicalBlp n ω j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact ae_of_all _ fun _ h ↦ absurd hij h
    · exact (hall i j hij).mono fun ω hω _ ↦ hω
  filter_upwards [hall'] with ω hω i j hij
  exact hω i j hij

end BLPDefinition

/-! ### 4. Isotropic BLP void probability (Corollary 3) and nearest-line distance CDF (Lemma 1) -/

section BLPVoidAndCDF

private lemma exists_polar_eq (c : EuclideanSpace ℝ (Fin 2)) :
    ∃ φ : ℝ, c 0 = ‖c‖ * Real.cos φ ∧ c 1 = ‖c‖ * Real.sin φ := by
  by_cases hc : ‖c‖ = 0
  · have hc0 : c = 0 := norm_eq_zero.mp hc
    exact ⟨0, by simp [hc0]⟩
  · set ρ := ‖c‖
    have hρ : 0 < ρ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc)
    have hsq_sum : c 0 ^ 2 + c 1 ^ 2 = ρ ^ 2 := by
      have hn := EuclideanSpace.norm_eq c
      have hsq := congrArg (· ^ 2) hn
      dsimp only at hsq
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
      exact hsq.symm
    have hunit : (c 0 / ρ) ^ 2 + (c 1 / ρ) ^ 2 = 1 := by
      field_simp
      linarith
    have hlo : -1 ≤ c 0 / ρ := by nlinarith [sq_nonneg (c 0 / ρ + 1), sq_nonneg (c 1 / ρ)]
    have hhi : c 0 / ρ ≤ 1 := by nlinarith [sq_nonneg (c 0 / ρ - 1), sq_nonneg (c 1 / ρ)]
    set α := Real.arccos (c 0 / ρ)
    have hcos : ρ * Real.cos α = c 0 := by
      rw [Real.cos_arccos hlo hhi, mul_div_cancel₀ _ hρ.ne']
    have hsin_abs : Real.sin α = |c 1 / ρ| := by
      rw [Real.sin_arccos, show 1 - (c 0 / ρ) ^ 2 = (c 1 / ρ) ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    by_cases hc1 : 0 ≤ c 1
    · refine ⟨α, hcos.symm, ?_⟩
      rw [hsin_abs, abs_of_nonneg (div_nonneg hc1 hρ.le), mul_div_cancel₀ _ hρ.ne']
    · refine ⟨-α, ?_, ?_⟩
      · rw [Real.cos_neg, hcos]
      · rw [Real.sin_neg, hsin_abs,
          abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc1) hρ.le), neg_neg,
          mul_div_cancel₀ _ hρ.ne']

private def clippedSliceLen (R t u : ℝ) : ℝ :=
  max 0 (min R (u + t) - max (-R) (u - t))

private lemma clippedSliceLen_neg (R t u : ℝ) :
    clippedSliceLen R t (-u) = clippedSliceLen R t u := by
  simp only [clippedSliceLen, max_def, min_def]
  split_ifs <;> linarith

private lemma continuous_clippedSliceLen (R t : ℝ) : Continuous (clippedSliceLen R t) :=
  continuous_const.max ((continuous_const.min (continuous_id.add continuous_const)).sub
    (continuous_const.max (continuous_id.sub continuous_const)))

private lemma volume_real_preimage_hittingLines_eq_integral (R : ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    (volume : Measure (ℝ × ℝ)).real
        ((fun p : ℝ × ℝ ↦ hesseLine p.1 p.2) ⁻¹' hittingLines c t ∩ cylinderDomain R) =
      ∫ θ in (0 : ℝ)..Real.pi,
        clippedSliceLen R t (c 0 * Real.cos θ + c 1 * Real.sin θ) := by
  let B : Set (ℝ × ℝ) :=
    (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2) ⁻¹' hittingLines c t ∩ cylinderDomain R
  have hBm : MeasurableSet B :=
    ((measurableSet_hittingLines c ht).preimage measurable_hesseLine).inter
      (measurableSet_cylinderDomain R)
  let g : ℝ → ℝ := fun θ ↦ clippedSliceLen R t (c 0 * Real.cos θ + c 1 * Real.sin θ)
  have hg_cont : Continuous g :=
    (continuous_clippedSliceLen R t).comp
      ((continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin))
  have hg_nn : 0 ≤ g := fun _ ↦ le_max_left 0 _
  have hfiber : ∀ θ : ℝ, (volume : Measure ℝ) (Prod.mk θ ⁻¹' B) =
      (Set.Ico (0 : ℝ) Real.pi).indicator (fun θ ↦ ENNReal.ofReal (g θ)) θ := fun θ ↦ by
    by_cases hθ : θ ∈ Set.Ico (0 : ℝ) Real.pi
    · rw [Set.indicator_of_mem hθ]
      have hpre : Prod.mk θ ⁻¹' B =
          Set.Icc (max (-R) (c 0 * Real.cos θ + c 1 * Real.sin θ - t))
            (min R (c 0 * Real.cos θ + c 1 * Real.sin θ + t)) := by
        ext r
        simp only [B, Set.mem_preimage, Set.mem_inter_iff, hesseLine_mem_hittingLines_iff ht,
          cylinderDomain_def, Set.mem_prod, hθ, true_and, Set.mem_Icc, abs_le, max_le_iff,
          le_min_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h3, by linarith⟩, h4, by linarith⟩
        · rintro ⟨⟨h3, h1⟩, h4, h2⟩; exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
      rw [hpre, Real.volume_Icc]
      dsimp only [g, clippedSliceLen]
      by_cases hle : 0 ≤ min R (c 0 * Real.cos θ + c 1 * Real.sin θ + t) -
          max (-R) (c 0 * Real.cos θ + c 1 * Real.sin θ - t)
      · rw [max_eq_right hle]
      · rw [max_eq_left (le_of_not_ge hle), ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hle),
          ENNReal.ofReal_zero]
    · rw [Set.indicator_of_notMem hθ]
      have hemp : Prod.mk θ ⁻¹' B = ∅ := by
        ext r; simp [B, cylinderDomain_def, hθ]
      rw [hemp, measure_empty]
  have hof := ofReal_integral_eq_lintegral_ofReal
    ((hg_cont.integrableOn_Icc (μ := volume) (a := 0) (b := Real.pi)).mono_set
      Set.Ico_subset_Icc_self)
    (ae_of_all _ fun θ ↦ hg_nn θ)
  have hvol : (volume : Measure (ℝ × ℝ)) B =
      ENNReal.ofReal (∫ θ in Set.Ico (0 : ℝ) Real.pi, g θ) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hBm, lintegral_congr hfiber,
      lintegral_indicator measurableSet_Ico, ← hof]
  rw [measureReal_def, hvol,
    ENNReal.toReal_ofReal (integral_nonneg fun θ ↦ hg_nn θ),
    Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]

private lemma volume_real_preimage_hittingLines_inter_cylinderDomain {R : ℝ} (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    (volume : Measure (ℝ × ℝ)).real
        ((fun p : ℝ × ℝ ↦ hesseLine p.1 p.2) ⁻¹' hittingLines c t ∩ cylinderDomain R) =
      blpDomainArea R ‖c‖ t := by
  obtain ⟨φ, hc0, hc1⟩ := exists_polar_eq c
  rw [volume_real_preimage_hittingLines_eq_integral R c ht]
  have hproj : ∀ θ : ℝ, c 0 * Real.cos θ + c 1 * Real.sin θ = ‖c‖ * Real.cos (θ - φ) := fun θ ↦ by
    rw [hc0, hc1, Real.cos_sub]
    ring
  simp_rw [hproj]
  let f : ℝ → ℝ := fun θ ↦ clippedSliceLen R t (‖c‖ * Real.cos (θ - φ))
  have hper : Function.Periodic f Real.pi := fun θ ↦ by
    dsimp only [f]
    rw [show θ + Real.pi - φ = (θ - φ) + Real.pi by ring, Real.cos_add_pi, mul_neg,
      clippedSliceLen_neg]
  have hshift : ∫ θ in (0 : ℝ)..Real.pi, f θ =
      ∫ θ in (0 : ℝ)..Real.pi, clippedSliceLen R t (‖c‖ * Real.cos θ) := by
    calc ∫ θ in (0 : ℝ)..Real.pi, f θ
        = ∫ θ in (0 : ℝ)..(0 + Real.pi), f θ := by rw [zero_add]
      _ = ∫ θ in φ..(φ + Real.pi), f θ := hper.intervalIntegral_add_eq 0 φ
      _ = ∫ θ in (φ - φ)..(φ + Real.pi - φ),
            clippedSliceLen R t (‖c‖ * Real.cos θ) :=
          intervalIntegral.integral_comp_sub_right
            (f := fun u ↦ clippedSliceLen R t (‖c‖ * Real.cos u)) φ
      _ = ∫ θ in (0 : ℝ)..Real.pi, clippedSliceLen R t (‖c‖ * Real.cos θ) := by
          rw [sub_self, add_sub_cancel_left]
  change ∫ θ in (0 : ℝ)..Real.pi, f θ = blpDomainArea R ‖c‖ t
  rw [hshift]
  have hnorm_pt : ∀ θ : ℝ,
      !₂[‖c‖, (0 : ℝ)] 0 * Real.cos θ + !₂[‖c‖, (0 : ℝ)] 1 * Real.sin θ = ‖c‖ * Real.cos θ := by
    intro θ; simp
  simp_rw [← hnorm_pt, ← volume_real_preimage_hittingLines_eq_integral R !₂[‖c‖, 0] ht]
  have hband : (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2) ⁻¹' hittingLines !₂[‖c‖, 0] t ∩
      cylinderDomain R = blpDomainBand R ‖c‖ t := by
    ext ⟨θ, r⟩
    rw [Set.mem_inter_iff, Set.mem_preimage, hittingLines_testDisk, Set.mem_ofPred_eq,
      hesseLine_inter_testDisk_nonempty_iff ht, mem_blpDomainBand_iff ht, cylinderDomain_def,
      Set.mem_prod, Set.mem_Icc, Set.mem_Icc, abs_le, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, hθ, h3, h4⟩; exact ⟨hθ, ⟨h3, by linarith⟩, h4, by linarith⟩
    · rintro ⟨hθ, ⟨h3, h1⟩, h4, h2⟩; exact ⟨⟨by linarith, by linarith⟩, hθ, h3, h4⟩
  rw [hband, volume_real_blpDomainBand hR ‖c‖ ht]

/-- **Corollary 3 (`arXiv:2108.03804v2`, Section II-B, isotropic arbitrary-center form):** For any
BLP of $n_B$ lines on $\mathcal{D}_R$ ($R > 0$) and any disk center $c \in \mathbb{R}^2$, the
probability that no line of the BLP intersects $\mathcal{B}(c, t)$ ($t \ge 0$) depends on $c$ only
through its Euclidean norm $\|c\|$ and equals
$\left(\frac{2\pi R - \mathcal{A}_D(R, \|c\|, t)}{2\pi R}\right)^{n_B}$. -/
theorem blp_voidProb_closedBall_norm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n_B : ℕ} {Ψ : Ω → Fin n_B → PlanarLine} {R : ℝ} (hR : 0 < R)
    (hblp : IsBinomialLineProcess P Ψ R) (c : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∀ i : Fin n_B, Ψ ω i ∉ hittingLines c t} =
      ((2 * Real.pi * R - blpDomainArea R ‖c‖ t) / (2 * Real.pi * R)) ^ n_B := by
  have hlaw_pi := hasLaw_uniformSample_of_isBinomialLineProcess hR hblp
  rcases hblp with ⟨hP, hmΨ, _, _⟩
  let μ : Measure PlanarLine :=
    (uniformCylinderMeasure R).map (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2)
  have : IsProbabilityMeasure (uniformCylinderMeasure R) :=
    isProbabilityMeasure_uniformCylinderMeasure hR
  have : AEMeasurable (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2) (uniformCylinderMeasure R) :=
    measurable_hesseLine.aemeasurable
  have : IsProbabilityMeasure μ := inferInstance
  let A : Set PlanarLine := hittingLines c t
  have hA : MeasurableSet A := measurableSet_hittingLines c ht
  have hset : {ω | ∀ i : Fin n_B, Ψ ω i ∉ A} =
      Ψ ⁻¹' (Set.univ.pi fun _ ↦ Aᶜ) := by
    ext ω; simp
  have huniv_pi : (Set.univ.pi fun _ : Fin n_B ↦ Aᶜ) =
      {L : Fin n_B → PlanarLine | ∀ i : Fin n_B, L i ∉ A} := by
    ext L; simp
  rw [hset, measureReal_def,
    ← Measure.map_apply (measurable_pi_iff.mpr hmΨ) (MeasurableSet.univ_pi fun _ ↦ hA.compl),
    hlaw_pi.map_eq, ← measureReal_def, huniv_pi,
    measureReal_forall_not_mem_uniformSample μ hA, Fintype.card_fin]
  have hμA : μ.real A = blpDomainArea R ‖c‖ t / (2 * Real.pi * R) := by
    rw [measureReal_def, Measure.map_apply measurable_hesseLine hA, ← measureReal_def,
      uniformCylinderMeasure_real_apply hR (hA.preimage measurable_hesseLine),
      volume_real_preimage_hittingLines_inter_cylinderDomain hR c ht]
  rw [hμA]
  have h2piR : 2 * Real.pi * R ≠ 0 := by positivity
  congr 1
  field_simp

/-- **Corollary 3 (`arXiv:2108.03804v2`, Section II-B):** For any BLP of $n_B$ lines on
$\mathcal{D}_R$ ($R > 0$), the probability that no line of the BLP intersects
$\mathcal{B}((x_t, 0), t)$ ($t \ge 0$) equals
$\left(\frac{2\pi R - \mathcal{A}_D(R, x_t, t)}{2\pi R}\right)^{n_B}$. -/
theorem blp_voidProb_closedBall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n_B : ℕ} {Ψ : Ω → Fin n_B → PlanarLine} {R : ℝ} (hR : 0 < R)
    (hblp : IsBinomialLineProcess P Ψ R) (x_t : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∀ i : Fin n_B, Ψ ω i ∉ hittingLines !₂[x_t, 0] t} =
      ((2 * Real.pi * R - blpDomainArea R x_t t) / (2 * Real.pi * R)) ^ n_B := by
  rw [blp_voidProb_closedBall_norm hR hblp !₂[x_t, 0] ht]
  have hnorm : ‖(!₂[x_t, 0] : EuclideanSpace ℝ (Fin 2))‖ = |x_t| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sqrt_sq_eq_abs]
  have harea : blpDomainArea R |x_t| t = blpDomainArea R x_t t := by
    simp only [blpDomainArea_def, theta11_def, theta21_def, abs_abs]
  rw [hnorm, harea]

/-- Canonical-space specialization of Corollary 3 under `canonicalBlpMeasure n_B R`. -/
theorem blp_voidProb_closedBall_canonical (n_B : ℕ) {R : ℝ} (hR : 0 < R)
    (x_t : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (canonicalBlpMeasure n_B R).real
        {ω | ∀ i : Fin n_B, canonicalBlp n_B ω i ∉ hittingLines !₂[x_t, 0] t} =
      ((2 * Real.pi * R - blpDomainArea R x_t t) / (2 * Real.pi * R)) ^ n_B :=
  blp_voidProb_closedBall hR (isBinomialLineProcess_canonicalBlp n_B hR) x_t ht

/-- Euclidean distance from $(x_t, 0)$ to the nearest line in a finite tuple
$L : \mathrm{Fin}\, n_B \to \mathrm{PlanarLine}$ ($n_B > 0$). -/
def nearestLineDist (x_t : ℝ) {n_B : ℕ} [NeZero n_B] (L : Fin n_B → PlanarLine) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦
    Metric.infDist !₂[x_t, 0] (L i : Set (EuclideanSpace ℝ (Fin 2)))

/-- Defining equation for `nearestLineDist`. -/
theorem nearestLineDist_def (x_t : ℝ) {n_B : ℕ} [NeZero n_B] (L : Fin n_B → PlanarLine) :
    nearestLineDist x_t L =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Metric.infDist !₂[x_t, 0] (L i : Set (EuclideanSpace ℝ (Fin 2))) :=
  (rfl)

/-- `nearestLineDist` is everywhere nonnegative. -/
theorem nearestLineDist_nonneg (x_t : ℝ) {n_B : ℕ} [NeZero n_B] (L : Fin n_B → PlanarLine) :
    0 ≤ nearestLineDist x_t L :=
  (Finset.le_inf'_iff Finset.univ_nonempty _).2 fun _ _ ↦ Metric.infDist_nonneg

/-- Strict lower bound characterization of `nearestLineDist`. -/
theorem lt_nearestLineDist_iff {x_t t : ℝ} {n_B : ℕ} [NeZero n_B] (L : Fin n_B → PlanarLine) :
    t < nearestLineDist x_t L ↔
      ∀ i : Fin n_B, t < Metric.infDist !₂[x_t, 0] (L i : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [nearestLineDist_def, Finset.lt_inf'_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- Non-strict upper bound characterization of `nearestLineDist` for $t \ge 0$ in terms of
`hittingLines !₂[x_t, 0] t`. -/
theorem nearestLineDist_le_iff_exists_hittingLines {x_t t : ℝ} (ht : 0 ≤ t) {n_B : ℕ}
    [NeZero n_B] (L : Fin n_B → PlanarLine) :
    nearestLineDist x_t L ≤ t ↔ ∃ i : Fin n_B, L i ∈ hittingLines !₂[x_t, 0] t := by
  rw [nearestLineDist_def, Finset.inf'_le_iff]
  constructor
  · rintro ⟨i, _, hle⟩
    refine ⟨i, ?_⟩
    rw [hittingLines_testDisk, Set.mem_ofPred_eq, ← hesseLine_planarLineToCylinder (L i),
      hesseLine_inter_testDisk_nonempty_iff ht, ← infDist_hesseLine,
      hesseLine_planarLineToCylinder]
    exact hle
  · rintro ⟨i, hi⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [hittingLines_testDisk, Set.mem_ofPred_eq, ← hesseLine_planarLineToCylinder (L i),
      hesseLine_inter_testDisk_nonempty_iff ht, ← infDist_hesseLine,
      hesseLine_planarLineToCylinder] at hi
    exact hi

/-- `nearestLineDist x_t` is Borel measurable on `Fin n_B → PlanarLine` ($n_B > 0$). -/
theorem measurable_nearestLineDist (x_t : ℝ) {n_B : ℕ} [NeZero n_B] :
    Measurable (nearestLineDist x_t (n_B := n_B)) := by
  refine measurable_of_Iic fun t ↦ ?_
  by_cases ht : t < 0
  · have hemp : {L : Fin n_B → PlanarLine | nearestLineDist x_t L ≤ t} = ∅ := by
      ext L
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact ht.trans_le (nearestLineDist_nonneg x_t L)
    change MeasurableSet {L : Fin n_B → PlanarLine | nearestLineDist x_t L ≤ t}
    rw [hemp]
    exact MeasurableSet.empty
  · push Not at ht
    have hcompl : {L : Fin n_B → PlanarLine | nearestLineDist x_t L ≤ t} =
        (⋂ i : Fin n_B, (fun L : Fin n_B → PlanarLine ↦ L i) ⁻¹'
          (hittingLines !₂[x_t, 0] t)ᶜ)ᶜ := by
      ext L
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter, Set.mem_preimage,
        not_forall, not_not, nearestLineDist_le_iff_exists_hittingLines ht]
    change MeasurableSet {L : Fin n_B → PlanarLine | nearestLineDist x_t L ≤ t}
    rw [hcompl]
    exact (MeasurableSet.iInter fun i ↦
      (measurableSet_hittingLines !₂[x_t, 0] ht).compl.preimage (measurable_pi_apply i)).compl

/-- **Lemma 1 (`arXiv:2108.03804v2`, Section II-B):** For any BLP of $n_B > 0$ lines on
$\mathcal{D}_R$ ($R > 0$) and any test point $(x_t, 0)$, the probability that the nearest-line
distance is at most $t \ge 0$ equals
$F_d(t) = 1 - \left(\frac{2\pi R - \mathcal{A}_D(R, x_t, t)}{2\pi R}\right)^{n_B}$. -/
theorem probReal_nearestLineDist_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n_B : ℕ} [NeZero n_B] {Ψ : Ω → Fin n_B → PlanarLine} {R : ℝ} (hR : 0 < R)
    (hblp : IsBinomialLineProcess P Ψ R) (x_t : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | nearestLineDist x_t (Ψ ω) ≤ t} =
      1 - ((2 * Real.pi * R - blpDomainArea R x_t t) / (2 * Real.pi * R)) ^ n_B := by
  have : IsProbabilityMeasure P := hblp.1
  have hA : MeasurableSet (hittingLines !₂[x_t, 0] t) :=
    measurableSet_hittingLines !₂[x_t, 0] ht
  have hvoid_meas : MeasurableSet {ω | ∀ i : Fin n_B, Ψ ω i ∉ hittingLines !₂[x_t, 0] t} := by
    have heq : {ω | ∀ i : Fin n_B, Ψ ω i ∉ hittingLines !₂[x_t, 0] t} =
        ⋂ i : Fin n_B, (fun ω ↦ Ψ ω i) ⁻¹' (hittingLines !₂[x_t, 0] t)ᶜ := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ hA.compl.preimage (hblp.2.1 i)
  have hcompl : {ω | nearestLineDist x_t (Ψ ω) ≤ t} =
      {ω | ∀ i : Fin n_B, Ψ ω i ∉ hittingLines !₂[x_t, 0] t}ᶜ := by
    ext ω
    simp [nearestLineDist_le_iff_exists_hittingLines ht]
  rw [hcompl, probReal_compl_eq_one_sub hvoid_meas, blp_voidProb_closedBall hR hblp x_t ht]

/-- **Lemma 1 (`arXiv:2108.03804v2`, Section II-B, CDF form):** For every $t \ge 0$, the
cumulative distribution function `ProbabilityTheory.cdf` of the nearest-line distance from
$(x_t, 0)$ in a BLP of $n_B > 0$ lines on $\mathcal{D}_R$ ($R > 0$) equals
$1 - \left(\frac{2\pi R - \mathcal{A}_D(R, x_t, t)}{2\pi R}\right)^{n_B}$. -/
theorem cdf_nearestLineDist_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n_B : ℕ} [NeZero n_B] {Ψ : Ω → Fin n_B → PlanarLine} {R : ℝ} (hR : 0 < R)
    (hblp : IsBinomialLineProcess P Ψ R) (x_t : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.cdf (P.map fun ω ↦ nearestLineDist x_t (Ψ ω)) t =
      1 - ((2 * Real.pi * R - blpDomainArea R x_t t) / (2 * Real.pi * R)) ^ n_B := by
  have : IsProbabilityMeasure P := hblp.1
  have hm : Measurable (fun ω ↦ nearestLineDist x_t (Ψ ω)) :=
    (measurable_nearestLineDist x_t).comp (measurable_pi_iff.mpr hblp.2.1)
  have : AEMeasurable (fun ω ↦ nearestLineDist x_t (Ψ ω)) P := hm.aemeasurable
  have : IsProbabilityMeasure (P.map fun ω ↦ nearestLineDist x_t (Ψ ω)) := inferInstance
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, Measure.map_apply hm measurableSet_Iic,
    ← measureReal_def]
  exact probReal_nearestLineDist_le hR hblp x_t ht

/-- For $t < 0$, the CDF of the nearest-line distance from $(x_t, 0)$ in a BLP vanishes. -/
theorem cdf_nearestLineDist_of_neg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n_B : ℕ} [NeZero n_B] {Ψ : Ω → Fin n_B → PlanarLine} {R : ℝ}
    (hblp : IsBinomialLineProcess P Ψ R) (x_t : ℝ) {t : ℝ} (ht : t < 0) :
    ProbabilityTheory.cdf (P.map fun ω ↦ nearestLineDist x_t (Ψ ω)) t = 0 := by
  have : IsProbabilityMeasure P := hblp.1
  have hm : Measurable (fun ω ↦ nearestLineDist x_t (Ψ ω)) :=
    (measurable_nearestLineDist x_t).comp (measurable_pi_iff.mpr hblp.2.1)
  have : AEMeasurable (fun ω ↦ nearestLineDist x_t (Ψ ω)) P := hm.aemeasurable
  have : IsProbabilityMeasure (P.map fun ω ↦ nearestLineDist x_t (Ψ ω)) := inferInstance
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, Measure.map_apply hm measurableSet_Iic,
    ← measureReal_def]
  have hemp : (fun ω ↦ nearestLineDist x_t (Ψ ω)) ⁻¹' Set.Iic t = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
    exact ht.trans_le (nearestLineDist_nonneg x_t (Ψ ω))
  rw [hemp, measureReal_empty]

/-- Canonical-space specialization of Lemma 1 under `canonicalBlpMeasure n_B R`. -/
theorem cdf_nearestLineDist_canonical (n_B : ℕ) [NeZero n_B] {R : ℝ} (hR : 0 < R)
    (x_t : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.cdf
        ((canonicalBlpMeasure n_B R).map fun ω ↦ nearestLineDist x_t (canonicalBlp n_B ω)) t =
      1 - ((2 * Real.pi * R - blpDomainArea R x_t t) / (2 * Real.pi * R)) ^ n_B :=
  cdf_nearestLineDist_eq hR (isBinomialLineProcess_canonicalBlp n_B hR) x_t ht

end BLPVoidAndCDF

end Papers.arxiv_2108_03804
