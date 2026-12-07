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

public import PaperLib.Probability.RandomMeasure.CoxProcess
public import PaperLib.Probability.StochasticGeometry.ContactDistribution.Basic
public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
public import Mathlib.Probability.CDF
public import Papers.arxiv_2108_03804.DomainBands

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.RandomMeasure.Superposition

/-!
# Binomial Line Cox Processes, Chord Laplace Integrals, and Binomial Conditioning
(`arXiv:2108.03804v2`)

1D line intensity measures, directed binomial line Cox process (BLCP) characterizations and
canonical product-space realizations, repaired clipped domain-band limits on $[-R, R]$, chord
Laplace integrals, and binomial band-count conditioning under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_03804.lineIntensityMeasure`,
  `Papers.arxiv_2108_03804.planarLineIntensity`,
  `Papers.arxiv_2108_03804.blcpDirectingMeasure`,
  `Papers.arxiv_2108_03804.IsBinomialLineCoxProcess`: 1D Lebesgue line intensity measures on
  `EuclideanSpace ℝ (Fin 2)` and the directed Cox process characterization of a BLCP.
- `Papers.arxiv_2108_03804.canonicalBlcpMeasure`,
  `Papers.arxiv_2108_03804.canonicalBlcpLines`,
  `Papers.arxiv_2108_03804.canonicalBlcpProcess`,
  `Papers.arxiv_2108_03804.isBinomialLineCoxProcess_canonicalBlcp`: canonical realization from
  $n_B$ independent 1D Poisson point processes pushed forward along `lineParam` and summed.
- `Papers.arxiv_2108_03804.clippedLowerR`,
  `Papers.arxiv_2108_03804.clippedUpperR`,
  `Papers.arxiv_2108_03804.blcpBandChordIntegral`,
  `Papers.arxiv_2108_03804.blcpBandChordIntegral_eq_iteratedIntegral`,
  `Papers.arxiv_2108_03804.blcp_binomial_conditioning_sum`: clipped domain-band limits on
  $[-R, R]$, chord Laplace integral $\mathcal{T}(R, \lambda, x_t, t)$, and binomial conditioning.

## Source correspondence

- `main.tex` (Section III: On Binomial Line Cox Processes,
  L409–481, including unlabelled Theorem 2 at L423–452 and its proof at L453–472).

## Formalization notes

In Section III of `arXiv:2108.03804v2`, (i) L417–418 write $\max(0, \min(R, r_k(\theta)))$ rather
than $\max(-R, \min(R, r_k(\theta)))$ on $[-R, R]$; (ii) L432, L466, and L469 write $\lambda_B$
for the 1D Cox intensity $\lambda$; (iii) L468 omits the binomial coefficient $\binom{n_B - 1}{n}$
when conditioning on the number $n$ of lines in the domain band, producing the geometric-series
ratio in L427; and (iv) L426–428 and L436–438 multiply by a boundary-chord factor $\mathcal{P}_C$
that can exceed $1$ and make the printed CDF expression strictly negative. All discrepancies are
documented with concrete counterexamples in `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_03804

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. 1D line intensity, directing random measure, and canonical BLCP realization -/

section LineIntensityAndCanonical

/-- 1D Lebesgue intensity measure of rate $\lambda \ge 0$ along the planar line $L(\theta, r)$,
pushed forward into `EuclideanSpace ℝ (Fin 2)` via `lineParam θ r`. -/
def lineIntensityMeasure (lam θ r : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (ENNReal.ofReal lam • (volume : Measure ℝ)).map (lineParam θ r)

/-- Defining equation for `lineIntensityMeasure`. -/
theorem lineIntensityMeasure_def (lam θ r : ℝ) :
    lineIntensityMeasure lam θ r =
      (ENNReal.ofReal lam • (volume : Measure ℝ)).map (lineParam θ r) :=
  (rfl)

/-- Joint Borel measurability of `(θ, r) ↦ lineIntensityMeasure lam θ r`. -/
@[fun_prop]
theorem measurable_lineIntensityMeasure (lam : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ lineIntensityMeasure lam p.1 p.2) := by
  simp only [lineIntensityMeasure_def]
  exact TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry measurable_lineParam

/-- Mass assigned by `lineIntensityMeasure lam θ r` to `testDisk x_t t` ($\lambda, t \ge 0$). -/
theorem lineIntensityMeasure_testDisk {lam : ℝ} (hlam : 0 ≤ lam) {x_t t : ℝ} (ht : 0 ≤ t)
    (θ r : ℝ) :
    lineIntensityMeasure lam θ r (testDisk x_t t) =
      ENNReal.ofReal (lam * chordLength x_t t r θ) := by
  rw [lineIntensityMeasure_def,
    Measure.map_apply (measurableEmbedding_lineParam θ r).measurable (measurableSet_testDisk x_t t),
    smul_apply, smul_eq_mul, volume_preimage_lineParam_testDisk ht θ r,
    ENNReal.ofReal_mul hlam]

/-- Every closed ball in `EuclideanSpace ℝ (Fin 2)` has finite `lineIntensityMeasure`. -/
theorem lineIntensityMeasure_closedBall_lt_top (lam θ r : ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    lineIntensityMeasure lam θ r (Metric.closedBall c t) < ∞ := by
  rw [lineIntensityMeasure_def,
    Measure.map_apply (measurableEmbedding_lineParam θ r).measurable measurableSet_closedBall,
    smul_apply, smul_eq_mul]
  set R₀ := |t| + dist c (lineParam θ r 0)
  have hsub : lineParam θ r ⁻¹' Metric.closedBall c t ⊆ Set.Icc (-R₀) R₀ := fun s hs ↦ by
    rw [Set.mem_preimage, Metric.mem_closedBall] at hs
    have hd : |s| ≤ R₀ := by
      have h1 : dist (lineParam θ r s) (lineParam θ r 0) = |s| := by
        rw [(isometry_lineParam θ r).dist_eq, Real.dist_eq, sub_zero]
      linarith [dist_triangle (lineParam θ r s) c (lineParam θ r 0), le_abs_self t]
    exact abs_le.mp hd
  have hvol : (volume : Measure ℝ) (lineParam θ r ⁻¹' Metric.closedBall c t) < ∞ :=
    (measure_mono hsub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol

/-- For positive 1D rate $\lambda > 0$, `lineIntensityMeasure lam θ r` has infinite total mass. -/
theorem lineIntensityMeasure_univ_eq_top {lam : ℝ} (hlam : 0 < lam) (θ r : ℝ) :
    lineIntensityMeasure lam θ r Set.univ = ∞ := by
  rw [lineIntensityMeasure_def,
    Measure.map_apply (measurableEmbedding_lineParam θ r).measurable MeasurableSet.univ,
    Set.preimage_univ, smul_apply, smul_eq_mul, Real.volume_univ,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hlam).ne']

/-- 1D Lebesgue intensity measure of rate $\lambda \ge 0$ supported on a `PlanarLine`. -/
def planarLineIntensity (lam : ℝ) (L : PlanarLine) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  lineIntensityMeasure lam (planarLineToCylinder L).1 (planarLineToCylinder L).2

/-- Defining equation for `planarLineIntensity`. -/
theorem planarLineIntensity_def (lam : ℝ) (L : PlanarLine) :
    planarLineIntensity lam L =
      lineIntensityMeasure lam (planarLineToCylinder L).1 (planarLineToCylinder L).2 :=
  (rfl)

/-- `planarLineIntensity lam` is Borel measurable from `PlanarLine` into measures on
$\mathbb{R}^2$. -/
@[fun_prop]
theorem measurable_planarLineIntensity (lam : ℝ) : Measurable (planarLineIntensity lam) :=
  (measurable_lineIntensityMeasure lam).comp measurable_planarLineToCylinder

/-- On canonical Hesse coordinates $\theta \in [0, \pi)$, `planarLineIntensity` agrees with
`lineIntensityMeasure`. -/
@[simp]
theorem planarLineIntensity_hesseLine (lam : ℝ) {θ r : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi) :
    planarLineIntensity lam (hesseLine θ r) = lineIntensityMeasure lam θ r := by
  rw [planarLineIntensity_def, planarLineToCylinder_hesseLine hθ0 hθpi]

/-- Directing random measure $\Lambda = \sum_{i=1}^{n_B} \lambda \, \mathcal{H}^1|_{L_i}$ of a
binomial line Cox process generated by $n_B$ planar lines. -/
def blcpDirectingMeasure (lam : ℝ) {n_B : ℕ} (L : Fin n_B → PlanarLine) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  ∑ i : Fin n_B, planarLineIntensity lam (L i)

/-- Defining equation for `blcpDirectingMeasure`. -/
theorem blcpDirectingMeasure_def (lam : ℝ) {n_B : ℕ} (L : Fin n_B → PlanarLine) :
    blcpDirectingMeasure lam L = ∑ i : Fin n_B, planarLineIntensity lam (L i) :=
  (rfl)

/-- `blcpDirectingMeasure lam` is Borel measurable on `(Fin n_B → PlanarLine)`. -/
@[fun_prop]
theorem measurable_blcpDirectingMeasure (lam : ℝ) (n_B : ℕ) :
    Measurable (blcpDirectingMeasure lam (n_B := n_B)) := by
  have heq : (blcpDirectingMeasure lam (n_B := n_B)) =
      fun L : Fin n_B → PlanarLine ↦
        Measure.sum (fun i : Fin n_B ↦ planarLineIntensity lam (L i)) := by
    ext1 L; rw [blcpDirectingMeasure_def, Measure.sum_fintype]
  rw [heq]
  exact Measure.measurable_sum.comp (measurable_pi_iff.mpr fun i ↦
    (measurable_planarLineIntensity lam).comp (measurable_pi_apply i))

/-- Every bounded closed ball has finite `blcpDirectingMeasure`. -/
theorem blcpDirectingMeasure_closedBall_lt_top (lam : ℝ) {n_B : ℕ} (L : Fin n_B → PlanarLine)
    (c : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    blcpDirectingMeasure lam L (Metric.closedBall c t) < ∞ := by
  rw [blcpDirectingMeasure_def, ← Measure.sum_fintype,
    Measure.sum_apply _ measurableSet_closedBall, tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun i _ ↦ by
    rw [planarLineIntensity_def]
    exact lineIntensityMeasure_closedBall_lt_top lam _ _ c t

/-- When $n_B \ge 1$ and $\lambda > 0$, `blcpDirectingMeasure lam L` has infinite total mass. -/
theorem blcpDirectingMeasure_univ_eq_top {lam : ℝ} (hlam : 0 < lam) {n_B : ℕ} [NeZero n_B]
    (L : Fin n_B → PlanarLine) :
    blcpDirectingMeasure lam L Set.univ = ∞ := by
  rw [blcpDirectingMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ,
    tsum_fintype, eq_top_iff]
  have h0 : (0 : Fin n_B) ∈ Finset.univ := Finset.mem_univ 0
  calc ∞ = planarLineIntensity lam (L 0) Set.univ := by
          rw [planarLineIntensity_def, lineIntensityMeasure_univ_eq_top hlam]
    _ ≤ ∑ i : Fin n_B, planarLineIntensity lam (L i) Set.univ :=
          Finset.single_le_sum
            (f := fun i : Fin n_B ↦ planarLineIntensity lam (L i) Set.univ)
            (fun _ _ ↦ bot_le) h0

/-- Normalized uniform probability measure on the generating cylinder
$\mathcal{D}_R = [0, \pi) \times [-R, R]$. -/
def blcpCylinderLaw (R : ℝ) : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal (2 * Real.pi * R))⁻¹ • (volume : Measure (ℝ × ℝ)).restrict (cylinderDomain R)

/-- Defining equation for `blcpCylinderLaw`. -/
theorem blcpCylinderLaw_def (R : ℝ) :
    blcpCylinderLaw R =
      (ENNReal.ofReal (2 * Real.pi * R))⁻¹ •
        (volume : Measure (ℝ × ℝ)).restrict (cylinderDomain R) :=
  (rfl)

/-- For $R > 0$, `blcpCylinderLaw R` is a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_blcpCylinderLaw {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (blcpCylinderLaw R) := by
  refine ⟨?_⟩
  rw [blcpCylinderLaw_def, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  have hvol : (volume : Measure (ℝ × ℝ)) (cylinderDomain R) = ENNReal.ofReal (2 * Real.pi * R) := by
    rw [cylinderDomain_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero,
      Real.volume_Icc, show R - -R = 2 * R by ring, ← ENNReal.ofReal_mul Real.pi_pos.le]
    ring_nf
  have hpos : ENNReal.ofReal (2 * Real.pi * R) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [hvol, ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top]

/-- Single-line probability law on `PlanarLine` induced by `blcpCylinderLaw R` via `hesseLine`. -/
def blcpLineLaw (R : ℝ) : Measure PlanarLine :=
  (blcpCylinderLaw R).map (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2)

/-- Defining equation for `blcpLineLaw`. -/
theorem blcpLineLaw_def (R : ℝ) :
    blcpLineLaw R = (blcpCylinderLaw R).map (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2) :=
  (rfl)

/-- For $R > 0$, `blcpLineLaw R` is a probability measure on `PlanarLine`. -/
theorem isProbabilityMeasure_blcpLineLaw {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (blcpLineLaw R) := by
  let := isProbabilityMeasure_blcpCylinderLaw hR
  refine ⟨?_⟩
  rw [blcpLineLaw_def, Measure.map_apply measurable_hesseLine MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- A pair $(\Psi, \Xi)$ on $(\Omega, P)$ is a **binomial line Cox process** (BLCP) with generating
radius $R$ and 1D Cox rate $\lambda$ if $P$ is a probability measure, $\Psi$ is an i.i.d. tuple of
$n_B$ planar lines with marginal law `blcpLineLaw R`, and $(\Xi, \Lambda_\Psi)$ is a directed Cox
process (`ProbabilityTheory.IsCoxProcess`) with directing measure `blcpDirectingMeasure lam ∘ Ψ`. -/
def IsBinomialLineCoxProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n_B : ℕ} (Ψ : Ω → Fin n_B → PlanarLine)
    (Ξ : Ω → Measure (EuclideanSpace ℝ (Fin 2))) (R lam : ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    ProbabilityTheory.iIndepFun (fun i ω ↦ Ψ ω i) P ∧
    (∀ i : Fin n_B, ProbabilityTheory.HasLaw (fun ω ↦ Ψ ω i) (blcpLineLaw R) P) ∧
    ProbabilityTheory.IsCoxProcess P Ξ (fun ω ↦ blcpDirectingMeasure lam (Ψ ω))

/-- Defining equation for `IsBinomialLineCoxProcess`. -/
theorem isBinomialLineCoxProcess_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n_B : ℕ} (Ψ : Ω → Fin n_B → PlanarLine)
    (Ξ : Ω → Measure (EuclideanSpace ℝ (Fin 2))) (R lam : ℝ) :
    IsBinomialLineCoxProcess P Ψ Ξ R lam =
      (IsProbabilityMeasure P ∧
        ProbabilityTheory.iIndepFun (fun i ω ↦ Ψ ω i) P ∧
        (∀ i : Fin n_B, ProbabilityTheory.HasLaw (fun ω ↦ Ψ ω i) (blcpLineLaw R) P) ∧
        ProbabilityTheory.IsCoxProcess P Ξ (fun ω ↦ blcpDirectingMeasure lam (Ψ ω))) :=
  (rfl)

/-- Logical characterization of `IsBinomialLineCoxProcess`. -/
@[simp, grind =]
theorem isBinomialLineCoxProcess_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n_B : ℕ} {Ψ : Ω → Fin n_B → PlanarLine}
    {Ξ : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {R lam : ℝ} :
    IsBinomialLineCoxProcess P Ψ Ξ R lam ↔
      IsProbabilityMeasure P ∧
        ProbabilityTheory.iIndepFun (fun i ω ↦ Ψ ω i) P ∧
        (∀ i : Fin n_B, ProbabilityTheory.HasLaw (fun ω ↦ Ψ ω i) (blcpLineLaw R) P) ∧
        ProbabilityTheory.IsCoxProcess P Ξ (fun ω ↦ blcpDirectingMeasure lam (Ψ ω)) :=
  Iff.rfl

/-- Measurable pushforward of a locally finite 1D measure $\mu$ on $\mathbb{R}$ along
`lineParam θ r` (evaluating to `0` off locally finite measures so that the joint map is Borel
measurable on `(ℝ × ℝ) × Measure ℝ`). -/
def pushLineProcess (θ r : ℝ) (μ : Measure ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  @ite _ (IsLocallyFiniteMeasure μ) (Classical.propDecidable _) (μ.map (lineParam θ r)) 0

/-- Defining equation for `pushLineProcess`. -/
theorem pushLineProcess_def (θ r : ℝ) (μ : Measure ℝ) :
    pushLineProcess θ r μ =
      @ite _ (IsLocallyFiniteMeasure μ) (Classical.propDecidable _) (μ.map (lineParam θ r)) 0 :=
  (rfl)

/-- On every locally finite 1D measure $\mu$, `pushLineProcess θ r μ` equals
`μ.map (lineParam θ r)`. -/
@[simp]
theorem pushLineProcess_of_isLocallyFiniteMeasure (θ r : ℝ) (μ : Measure ℝ)
    [hμ : IsLocallyFiniteMeasure μ] :
    pushLineProcess θ r μ = μ.map (lineParam θ r) := by
  simp [pushLineProcess_def, hμ]

private def intervalPiece (k : ℤ) (μ : Measure ℝ) : FiniteMeasure ℝ :=
  @dite _ (IsLocallyFiniteMeasure μ) (Classical.propDecidable _)
    (fun h ↦ ⟨μ.restrict (Set.Ioc (k : ℝ) ((k : ℝ) + 1)),
      ⟨by
        have : IsLocallyFiniteMeasure μ := h
        rw [Measure.restrict_apply_univ]
        exact (measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩⟩)
    (fun _ ↦ 0)

private lemma coe_intervalPiece_of_isLocallyFinite (k : ℤ) {μ : Measure ℝ}
    (h : IsLocallyFiniteMeasure μ) :
    (intervalPiece k μ : Measure ℝ) = μ.restrict (Set.Ioc (k : ℝ) ((k : ℝ) + 1)) := by
  simp only [intervalPiece, h, ↓reduceDIte]
  rfl

private lemma coe_intervalPiece_of_not_isLocallyFinite (k : ℤ) {μ : Measure ℝ}
    (h : ¬ IsLocallyFiniteMeasure μ) :
    (intervalPiece k μ : Measure ℝ) = 0 := by
  simp only [intervalPiece, h, ↓reduceDIte]
  rfl

/-- Joint Borel measurability of `((θ, r), μ) ↦ pushLineProcess θ r μ`. -/
@[fun_prop]
theorem measurable_pushLineProcess :
    Measurable (fun p : (ℝ × ℝ) × Measure ℝ ↦ pushLineProcess p.1.1 p.1.2 p.2) := by
  have hpiece_meas (k : ℤ) : Measurable (intervalPiece k) := by
    have heq : (fun μ : Measure ℝ ↦ (intervalPiece k μ : Measure ℝ)) =
        fun μ : Measure ℝ ↦
          @ite _ (IsLocallyFiniteMeasure μ) (Classical.propDecidable _)
            (μ.restrict (Set.Ioc (k : ℝ) ((k : ℝ) + 1))) 0 := by
      ext1 μ
      split_ifs with h
      · exact coe_intervalPiece_of_isLocallyFinite k h
      · exact coe_intervalPiece_of_not_isLocallyFinite k h
    have hcoe : Measurable (fun μ : Measure ℝ ↦ (intervalPiece k μ : Measure ℝ)) := by
      rw [heq]
      let : DecidablePred (fun μ : Measure ℝ ↦ IsLocallyFiniteMeasure μ) :=
        fun _ ↦ Classical.propDecidable _
      exact Measurable.ite MeasureTheory.measurableSet_isLocallyFiniteMeasure
        (Measure.measurable_restrict_const measurableSet_Ioc) measurable_const
    exact Measurable.subtype_mk hcoe
  have hmap_k (k : ℤ) : Measurable (fun p : (ℝ × ℝ) × Measure ℝ ↦
      (intervalPiece k p.2 : Measure ℝ).map (lineParam p.1.1 p.1.2)) := by
    have h1 := TauCeti.MeasureTheory.measurable_map_finiteMeasure_of_measurable_uncurry
      (f := fun q : ℝ × ℝ ↦ lineParam q.1 q.2) measurable_lineParam
    exact h1.comp (((hpiece_meas k).comp measurable_snd).prodMk measurable_fst)
  have hsum_eq : (fun p : (ℝ × ℝ) × Measure ℝ ↦ pushLineProcess p.1.1 p.1.2 p.2) =
      fun p ↦ Measure.sum (fun k : ℤ ↦
        (intervalPiece k p.2 : Measure ℝ).map (lineParam p.1.1 p.1.2)) := by
    ext1 ⟨⟨θ, r⟩, μ⟩
    dsimp only
    rw [pushLineProcess_def]
    split_ifs with hlf
    · have hcov : (⋃ k : ℤ, Set.Ioc (k : ℝ) ((k : ℝ) + 1)) = Set.univ := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
        refine ⟨⌊x⌋ - (if (⌊x⌋ : ℝ) = x then 1 else 0), ?_, ?_⟩
        · split_ifs with hx <;> push_cast
          · linarith
          · simp only [sub_zero]
            exact lt_of_le_of_ne (Int.floor_le x) hx
        · split_ifs with hx <;> push_cast
          · linarith
          · simp only [sub_zero]
            exact (Int.lt_floor_add_one x).le
      have hdisj : Pairwise (fun i j : ℤ ↦
          Disjoint (Set.Ioc (i : ℝ) ((i : ℝ) + 1)) (Set.Ioc (j : ℝ) ((j : ℝ) + 1))) := by
        intro i j hij
        rw [Set.disjoint_iff]
        rintro x ⟨hxi, hxj⟩
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
          linarith [hxi.2, hxj.1]
        · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
          linarith [hxj.2, hxi.1]
      have hmu_sum : Measure.sum (fun k : ℤ ↦ μ.restrict (Set.Ioc (k : ℝ) ((k : ℝ) + 1))) = μ := by
        ext s hs
        rw [Measure.sum_apply _ hs]
        simp_rw [Measure.restrict_apply hs]
        rw [← measure_iUnion
          (hdisj.mono fun i j hd ↦ hd.mono inter_subset_right inter_subset_right)
          (fun _ ↦ hs.inter measurableSet_Ioc), ← inter_iUnion, hcov, inter_univ]
      ext s hs
      simp_rw [coe_intervalPiece_of_isLocallyFinite _ hlf]
      rw [Measure.map_apply (measurableEmbedding_lineParam θ r).measurable hs,
        Measure.sum_apply _ hs]
      conv_lhs => rw [← hmu_sum]
      rw [Measure.sum_apply _ ((measurableEmbedding_lineParam θ r).measurable hs)]
      refine tsum_congr fun k ↦ ?_
      rw [Measure.map_apply (measurableEmbedding_lineParam θ r).measurable hs]
    · ext s hs
      rw [Measure.sum_apply _ hs]
      have h0 (k : ℤ) : ((intervalPiece k μ : Measure ℝ).map (lineParam θ r)) s = 0 := by
        rw [coe_intervalPiece_of_not_isLocallyFinite k hlf, Measure.map_zero]
        rfl
      simp [h0]
  rw [hsum_eq]
  exact Measure.measurable_sum.comp (measurable_pi_iff.mpr hmap_k)

/-- 1D homogeneous Poisson intensity measure $\lambda\,\mathrm{d}s$ on $\mathbb{R}$. -/
def blcpRateMeasure (lam : ℝ) : Measure ℝ :=
  ENNReal.ofReal lam • (volume : Measure ℝ)

/-- Defining equation for `blcpRateMeasure`. -/
theorem blcpRateMeasure_def (lam : ℝ) :
    blcpRateMeasure lam = ENNReal.ofReal lam • (volume : Measure ℝ) :=
  (rfl)

instance instSigmaFiniteBlcpRateMeasure (lam : ℝ) :
    SigmaFinite (blcpRateMeasure lam) := by
  refine ⟨⟨fun n : ℕ ↦ Set.Icc (-(n : ℝ)) (n : ℝ), fun _ ↦ Set.mem_univ _, fun n ↦ ?_, ?_⟩⟩
  · rw [blcpRateMeasure_def, smul_apply, smul_eq_mul, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · ext x
    simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, (abs_le.mp hn).1, (abs_le.mp hn).2⟩

/-- Canonical product probability measure for a BLCP on
`(Fin n_B → ℝ × ℝ) × (Fin n_B → Measure ℝ)`, pairing $n_B$ i.i.d. uniform points in
`cylinderDomain R` with $n_B$ independent 1D Poisson point processes of rate $\lambda$ on
$\mathbb{R}$. -/
def canonicalBlcpMeasure (n_B : ℕ) (R lam : ℝ) :
    Measure ((Fin n_B → ℝ × ℝ) × (Fin n_B → Measure ℝ)) :=
  (ProbabilityTheory.uniformSampleMeasure (Fin n_B) (blcpCylinderLaw R)).prod
    (Measure.pi fun _ : Fin n_B ↦ (blcpRateMeasure lam).poissonLaw)

/-- Defining equation for `canonicalBlcpMeasure`. -/
theorem canonicalBlcpMeasure_def (n_B : ℕ) (R lam : ℝ) :
    canonicalBlcpMeasure n_B R lam =
      (ProbabilityTheory.uniformSampleMeasure (Fin n_B) (blcpCylinderLaw R)).prod
        (Measure.pi fun _ : Fin n_B ↦ (blcpRateMeasure lam).poissonLaw) :=
  (rfl)

/-- For $R > 0$, `canonicalBlcpMeasure n_B R lam` is a probability measure. -/
theorem isProbabilityMeasure_canonicalBlcpMeasure (n_B : ℕ) {R : ℝ} (hR : 0 < R) (lam : ℝ) :
    IsProbabilityMeasure (canonicalBlcpMeasure n_B R lam) := by
  let := isProbabilityMeasure_blcpCylinderLaw hR
  rw [canonicalBlcpMeasure_def]
  infer_instance

/-- Canonical tuple of $n_B$ planar lines on the canonical BLCP product space. -/
def canonicalBlcpLines (n_B : ℕ)
    (ω : (Fin n_B → ℝ × ℝ) × (Fin n_B → Measure ℝ)) : Fin n_B → PlanarLine :=
  fun i ↦ hesseLine (ω.1 i).1 (ω.1 i).2

/-- Defining equation for `canonicalBlcpLines`. -/
theorem canonicalBlcpLines_def (n_B : ℕ)
    (ω : (Fin n_B → ℝ × ℝ) × (Fin n_B → Measure ℝ)) :
    canonicalBlcpLines n_B ω = fun i ↦ hesseLine (ω.1 i).1 (ω.1 i).2 :=
  (rfl)

/-- Canonical BLCP point-process random measure built by pushing each 1D PPP $\Phi_i$ forward along
`lineParam (θ_i, r_i)` and summing over $i \in \{0, \dots, n_B - 1\}$. -/
def canonicalBlcpProcess (n_B : ℕ)
    (ω : (Fin n_B → ℝ × ℝ) × (Fin n_B → Measure ℝ)) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ∑ i : Fin n_B, pushLineProcess (ω.1 i).1 (ω.1 i).2 (ω.2 i)

/-- Defining equation for `canonicalBlcpProcess`. -/
theorem canonicalBlcpProcess_def (n_B : ℕ)
    (ω : (Fin n_B → ℝ × ℝ) × (Fin n_B → Measure ℝ)) :
    canonicalBlcpProcess n_B ω = ∑ i : Fin n_B, pushLineProcess (ω.1 i).1 (ω.1 i).2 (ω.2 i) :=
  (rfl)

/-- Whenever all $n_B$ 1D component measures are locally finite, `canonicalBlcpProcess` equals the
literal sum of pushforwards `(ω.2 i).map (lineParam (ω.1 i).1 (ω.1 i).2)`. -/
theorem canonicalBlcpProcess_eq_sum_map {n_B : ℕ}
    {ω : (Fin n_B → ℝ × ℝ) × (Fin n_B → Measure ℝ)}
    (hlf : ∀ i : Fin n_B, IsLocallyFiniteMeasure (ω.2 i)) :
    canonicalBlcpProcess n_B ω =
      ∑ i : Fin n_B, (ω.2 i).map (lineParam (ω.1 i).1 (ω.1 i).2) := by
  rw [canonicalBlcpProcess_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let := hlf i
  exact pushLineProcess_of_isLocallyFiniteMeasure _ _ _

private lemma ae_isLocallyFiniteMeasure_poissonLaw_pi (n_B : ℕ) (lam : ℝ) :
    ∀ᵐ μs ∂(Measure.pi fun _ : Fin n_B ↦ (blcpRateMeasure lam).poissonLaw),
      ∀ i : Fin n_B, IsLocallyFiniteMeasure (μs i) := by
  let ν : Measure ℝ := blcpRateMeasure lam
  let Q₂ : Measure (Fin n_B → Measure ℝ) := Measure.pi fun _ : Fin n_B ↦ ν.poissonLaw
  have hfin_int : ∀ (i : Fin n_B) (k : ℤ),
      ∀ᵐ μs ∂Q₂, μs i (Set.Icc (k : ℝ) ((k : ℝ) + 1)) < ∞ := by
    intro i k
    have hmp : MeasurePreserving (Function.eval i) Q₂ ν.poissonLaw := measurePreserving_eval _ i
    have hpois : TauCeti.Probability.IsPoissonRandomMeasure Q₂ (fun μs ↦ μs i) ν :=
      (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw ν).of_identDistrib
        (measurable_pi_apply i)
        ⟨measurable_id.aemeasurable, (measurable_pi_apply i).aemeasurable, by simp [hmp.map_eq]⟩
    refine hpois.ae_lt_top measurableSet_Icc ?_
    dsimp [ν]
    rw [blcpRateMeasure_def, smul_apply, smul_eq_mul, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hall : ∀ᵐ μs ∂Q₂, ∀ (i : Fin n_B) (k : ℤ), μs i (Set.Icc (k : ℝ) ((k : ℝ) + 1)) < ∞ := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact hfin_int i
  filter_upwards [hall] with μs hμs i
  refine ⟨fun x ↦ ⟨Set.Ioo ((⌊x⌋ : ℝ) - 1) ((⌊x⌋ : ℝ) + 2),
    Ioo_mem_nhds (by linarith [Int.floor_le x]) (by linarith [Int.lt_floor_add_one x]), ?_⟩⟩
  have hcov : Set.Ioo ((⌊x⌋ : ℝ) - 1) ((⌊x⌋ : ℝ) + 2) ⊆
      Set.Icc ((⌊x⌋ - 1 : ℤ) : ℝ) (((⌊x⌋ - 1 : ℤ) : ℝ) + 1) ∪
        (Set.Icc (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) ∪
          Set.Icc ((⌊x⌋ + 1 : ℤ) : ℝ) (((⌊x⌋ + 1 : ℤ) : ℝ) + 1)) := by
    intro y hy
    simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Icc] at hy ⊢
    push_cast
    rcases le_or_gt y (⌊x⌋ : ℝ) with h1 | h1
    · left; exact ⟨by linarith [hy.1], by linarith⟩
    · rcases le_or_gt y ((⌊x⌋ : ℝ) + 1) with h2 | h2
      · right; left; exact ⟨h1.le, h2⟩
      · right; right; exact ⟨h2.le, by linarith [hy.2]⟩
  refine (measure_mono hcov).trans_lt ?_
  exact measure_union_lt_top (hμs i (⌊x⌋ - 1))
    (measure_union_lt_top (hμs i ⌊x⌋) (hμs i (⌊x⌋ + 1)))

/-- Almost surely under `canonicalBlcpMeasure n_B R lam` ($R > 0$), `canonicalBlcpProcess` equals
the literal sum of 1D PPP pushforwards along `lineParam`. -/
theorem ae_canonicalBlcpProcess_eq_sum_map (n_B : ℕ) {R : ℝ} (hR : 0 < R) (lam : ℝ) :
    ∀ᵐ ω ∂canonicalBlcpMeasure n_B R lam,
      canonicalBlcpProcess n_B ω =
        ∑ i : Fin n_B, (ω.2 i).map (lineParam (ω.1 i).1 (ω.1 i).2) := by
  let := isProbabilityMeasure_blcpCylinderLaw hR
  let Q₂ : Measure (Fin n_B → Measure ℝ) :=
    Measure.pi fun _ : Fin n_B ↦ (blcpRateMeasure lam).poissonLaw
  have hsnd : MeasurePreserving Prod.snd (canonicalBlcpMeasure n_B R lam) Q₂ := by
    rw [canonicalBlcpMeasure_def]
    exact measurePreserving_snd
      (μ := ProbabilityTheory.uniformSampleMeasure (Fin n_B) (blcpCylinderLaw R)) (ν := Q₂)
  filter_upwards [hsnd.quasiMeasurePreserving.ae (ae_isLocallyFiniteMeasure_poissonLaw_pi n_B lam)]
    with ω hω
  exact canonicalBlcpProcess_eq_sum_map hω

/-- For every $R > 0$ and $\lambda \ge 0$, the canonical product-space construction from $n_B$
independent 1D Poisson point processes satisfies `IsBinomialLineCoxProcess`. -/
theorem isBinomialLineCoxProcess_canonicalBlcp (n_B : ℕ) {R lam : ℝ} (hR : 0 < R) :
    IsBinomialLineCoxProcess (canonicalBlcpMeasure n_B R lam)
      (canonicalBlcpLines n_B) (canonicalBlcpProcess n_B) R lam := by
  let := isProbabilityMeasure_blcpCylinderLaw hR
  let := isProbabilityMeasure_canonicalBlcpMeasure n_B hR lam
  let Q₁ := ProbabilityTheory.uniformSampleMeasure (Fin n_B) (blcpCylinderLaw R)
  let ν : Measure ℝ := blcpRateMeasure lam
  let Q₂ : Measure (Fin n_B → Measure ℝ) := Measure.pi fun _ : Fin n_B ↦ ν.poissonLaw
  have hfst : MeasurePreserving Prod.fst (canonicalBlcpMeasure n_B R lam) Q₁ := by
    rw [canonicalBlcpMeasure_def]; exact measurePreserving_fst (μ := Q₁) (ν := Q₂)
  have hind_cyl : ProbabilityTheory.iIndepFun (fun i (u : Fin n_B → ℝ × ℝ) ↦ u i) Q₁ :=
    ProbabilityTheory.iIndepFun_eval_uniformSampleMeasure (blcpCylinderLaw R)
  have hind_fst : ProbabilityTheory.iIndepFun
      (fun i (ω : (Fin n_B → ℝ × ℝ) × (Fin n_B → Measure ℝ)) ↦ ω.1 i)
      (canonicalBlcpMeasure n_B R lam) := by
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul] at hind_cyl ⊢
    intro s sets hsets
    have hpre2 (i : Fin n_B) :
        ((fun ω : (Fin n_B → ℝ × ℝ) × (Fin n_B → Measure ℝ) ↦ ω.1 i) ⁻¹' sets i) =
          ((fun u : Fin n_B → ℝ × ℝ ↦ u i) ⁻¹' sets i) ×ˢ
            (Set.univ : Set (Fin n_B → Measure ℝ)) := by
      ext ⟨u, μs⟩; simp
    have hpre1 :
        (⋂ i ∈ s, ((fun u : Fin n_B → ℝ × ℝ ↦ u i) ⁻¹' sets i) ×ˢ
            (Set.univ : Set (Fin n_B → Measure ℝ))) =
          (⋂ i ∈ s, (fun u : Fin n_B → ℝ × ℝ ↦ u i) ⁻¹' sets i) ×ˢ
            (Set.univ : Set (Fin n_B → Measure ℝ)) := by
      ext ⟨u, μs⟩; simp
    simp_rw [hpre2]
    rw [hpre1, canonicalBlcpMeasure_def, Measure.prod_prod, measure_univ, mul_one,
      hind_cyl s hsets]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Measure.prod_prod, measure_univ, mul_one]
  have hind_lines : ProbabilityTheory.iIndepFun (fun i ω ↦ canonicalBlcpLines n_B ω i)
      (canonicalBlcpMeasure n_B R lam) :=
    hind_fst.comp (fun _ ↦ fun p : ℝ × ℝ ↦ hesseLine p.1 p.2) (fun _ ↦ measurable_hesseLine)
  have hlaw_lines : ∀ i : Fin n_B, ProbabilityTheory.HasLaw
      (fun ω ↦ canonicalBlcpLines n_B ω i) (blcpLineLaw R) (canonicalBlcpMeasure n_B R lam) := by
    intro i
    have hev := ProbabilityTheory.measurePreserving_eval_uniformSampleMeasure (blcpCylinderLaw R) i
    have hm : Measurable (fun ω : (Fin n_B → ℝ × ℝ) × (Fin n_B → Measure ℝ) ↦
        canonicalBlcpLines n_B ω i) :=
      measurable_hesseLine.comp ((measurable_pi_apply i).comp measurable_fst)
    refine ⟨hm.aemeasurable, ?_⟩
    have hcomp : (fun ω : (Fin n_B → ℝ × ℝ) × (Fin n_B → Measure ℝ) ↦ canonicalBlcpLines n_B ω i) =
        (fun p : ℝ × ℝ ↦ hesseLine p.1 p.2) ∘ (fun u : Fin n_B → ℝ × ℝ ↦ u i) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map measurable_hesseLine ((measurable_pi_apply i).comp measurable_fst),
      ← Measure.map_map (measurable_pi_apply i) measurable_fst, hfst.map_eq, hev.map_eq,
      blcpLineLaw_def]
  have hm_proc : Measurable (canonicalBlcpProcess n_B) := by
    have heq : canonicalBlcpProcess n_B = fun ω ↦
        Measure.sum (fun i : Fin n_B ↦ pushLineProcess (ω.1 i).1 (ω.1 i).2 (ω.2 i)) := by
      ext1 ω; rw [canonicalBlcpProcess_def, Measure.sum_fintype]
    rw [heq]
    exact Measure.measurable_sum.comp (measurable_pi_iff.mpr fun i ↦
      measurable_pushLineProcess.comp
        (Measurable.prodMk
          ((measurable_pi_apply i).comp measurable_fst)
          ((measurable_pi_apply i).comp measurable_snd)))
  have hm_lines : Measurable (canonicalBlcpLines n_B) :=
    measurable_pi_iff.mpr fun i ↦
      measurable_hesseLine.comp ((measurable_pi_apply i).comp measurable_fst)
  have hm_dir : Measurable (fun ω ↦ blcpDirectingMeasure lam (canonicalBlcpLines n_B ω)) :=
    (measurable_blcpDirectingMeasure lam n_B).comp hm_lines
  refine ⟨inferInstance, hind_lines, hlaw_lines,
    ProbabilityTheory.isCoxProcess_iff.mpr ⟨inferInstance, hm_proc, hm_dir, ?_⟩⟩
  intro h hh f hf
  let Λ₁ (u : Fin n_B → ℝ × ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
    blcpDirectingMeasure lam (fun i ↦ hesseLine (u i).1 (u i).2)
  have hΛ₁ : Measurable Λ₁ :=
    (measurable_blcpDirectingMeasure lam n_B).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_hesseLine.comp (measurable_pi_apply i))
  have hmL : Measurable (fun ω : (Fin n_B → ℝ × ℝ) × (Fin n_B → Measure ℝ) ↦
      h (Λ₁ ω.1) * (ENNReal.expNeg (∫⁻ x, f x ∂canonicalBlcpProcess n_B ω) : ℝ≥0∞)) := by
    fun_prop
  have hmR : Measurable (fun ω : (Fin n_B → ℝ × ℝ) × (Fin n_B → Measure ℝ) ↦
      h (Λ₁ ω.1) *
        (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ₁ ω.1) : ℝ≥0∞)) := by
    fun_prop
  simp_rw [canonicalBlcpLines_def]
  rw [canonicalBlcpMeasure_def, lintegral_prod _ hmL.aemeasurable,
    lintegral_prod _ hmR.aemeasurable]
  have hae_cyl : ∀ᵐ u ∂Q₁, ∀ i : Fin n_B, u i ∈ cylinderDomain R := by
    rw [ae_all_iff]
    intro i
    have hev := ProbabilityTheory.measurePreserving_eval_uniformSampleMeasure (blcpCylinderLaw R) i
    have hc : ∀ᵐ p ∂blcpCylinderLaw R, p ∈ cylinderDomain R := by
      rw [ae_iff, blcpCylinderLaw_def, smul_apply]
      change (ENNReal.ofReal (2 * Real.pi * R))⁻¹ •
        ((volume : Measure (ℝ × ℝ)).restrict (cylinderDomain R)) (cylinderDomain R)ᶜ = 0
      rw [Measure.restrict_apply (measurableSet_cylinderDomain R).compl, compl_inter_self,
        measure_empty, smul_zero]
    exact hev.quasiMeasurePreserving.ae hc
  have hQ₂_lf : ∀ᵐ μs ∂Q₂, ∀ i : Fin n_B, IsLocallyFiniteMeasure (μs i) :=
    ae_isLocallyFiniteMeasure_poissonLaw_pi n_B lam
  refine lintegral_congr_ae (hae_cyl.mono fun u hu ↦ ?_)
  dsimp only
  have hm_inner : Measurable (fun μs : Fin n_B → Measure ℝ ↦
      (ENNReal.expNeg (∫⁻ x, f x ∂canonicalBlcpProcess n_B (u, μs)) : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).measurable.comp
      ((Measure.measurable_lintegral hf).comp
        (hm_proc.comp (measurable_const.prodMk measurable_id)))
  rw [lintegral_const_mul _ hm_inner, lintegral_const, measure_univ, mul_one]
  congr 1
  let N (i : Fin n_B) (μs : Fin n_B → Measure ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (μs i).map (lineParam (u i).1 (u i).2)
  have hN_meas (i : Fin n_B) : Measurable (N i) :=
    (Measure.measurable_map _ (measurableEmbedding_lineParam _ _).measurable).comp
      (measurable_pi_apply i)
  have hind_N : ProbabilityTheory.iIndepFun N Q₂ :=
    (ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
      (fun (i : Fin n_B) (μ : Measure ℝ) ↦ μ.map (lineParam (u i).1 (u i).2))
      (fun i ↦ Measure.measurable_map _ (measurableEmbedding_lineParam _ _).measurable)
  have hae_sum : (fun μs ↦ canonicalBlcpProcess n_B (u, μs)) =ᵐ[Q₂]
      fun μs ↦ ∑ i : Fin n_B, N i μs :=
    hQ₂_lf.mono fun μs hμs ↦ canonicalBlcpProcess_eq_sum_map hμs
  rw [← Measure.laplaceFunctional_def, Measure.laplaceFunctional_congr_ae hae_sum,
    hind_N.laplaceFunctional_finset_sum hN_meas hf Finset.univ]
  have hN_lap (i : Fin n_B) : Q₂.laplaceFunctional (N i) f =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)
        ∂planarLineIntensity lam (hesseLine (u i).1 (u i).2)) : ℝ≥0∞) := by
    have hmp : MeasurePreserving (Function.eval i) Q₂ ν.poissonLaw := measurePreserving_eval _ i
    have hpois : TauCeti.Probability.IsPoissonRandomMeasure Q₂ (fun μs ↦ μs i) ν :=
      (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw ν).of_identDistrib
        (measurable_pi_apply i)
        ⟨measurable_id.aemeasurable, (measurable_pi_apply i).aemeasurable, by simp [hmp.map_eq]⟩
    have hpois_map := hpois.map (measurableEmbedding_lineParam (u i).1 (u i).2).measurable
    have hmem := (Set.mem_prod.mp (cylinderDomain_def R ▸ hu i)).1
    rw [hpois_map.laplaceFunctional_eq_expNeg hf,
      planarLineIntensity_hesseLine lam hmem.1 hmem.2, lineIntensityMeasure_def]
    rfl
  simp_rw [hN_lap]
  have hcoe_prod (g : Fin n_B → ℝ≥0) :
      (∏ i : Fin n_B, (g i : ℝ≥0∞)) = ((∏ i : Fin n_B, g i : ℝ≥0) : ℝ≥0∞) := by
    induction (Finset.univ : Finset (Fin n_B)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp only [Finset.prod_insert ha, ENNReal.coe_mul, ih]
  rw [hcoe_prod, ← ENNReal.expNeg_sum]
  congr 2
  dsimp [Λ₁]
  conv_rhs =>
    rw [blcpDirectingMeasure_def, ← Measure.sum_fintype,
      lintegral_sum_measure (fun x ↦ 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)), tsum_fintype]

end LineIntensityAndCanonical

/-! ### 2. Clipped integration limits, band chord Laplace integral, and binomial conditioning -/

section ChordIntegralAndConditioning

/-- Repaired lower integration limit
$r'_2(R, x_t, t, \theta) = \max(-R, \min(R, x_t\cos\theta - t))$ on $[-R, R]$. -/
def clippedLowerR (R x_t t θ : ℝ) : ℝ :=
  max (-R) (min R (x_t * Real.cos θ - t))

/-- Defining equation for `clippedLowerR`. -/
theorem clippedLowerR_def (R x_t t θ : ℝ) :
    clippedLowerR R x_t t θ = max (-R) (min R (x_t * Real.cos θ - t)) :=
  (rfl)

/-- Repaired upper integration limit
$r'_1(R, x_t, t, \theta) = \max(-R, \min(R, x_t\cos\theta + t))$ on $[-R, R]$. -/
def clippedUpperR (R x_t t θ : ℝ) : ℝ :=
  max (-R) (min R (x_t * Real.cos θ + t))

/-- Defining equation for `clippedUpperR`. -/
theorem clippedUpperR_def (R x_t t θ : ℝ) :
    clippedUpperR R x_t t θ = max (-R) (min R (x_t * Real.cos θ + t)) :=
  (rfl)

/-- Ordering `clippedLowerR R x_t t θ ≤ clippedUpperR R x_t t θ` for $t \ge 0$. -/
theorem clippedLowerR_le_clippedUpperR (R x_t : ℝ) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    clippedLowerR R x_t t θ ≤ clippedUpperR R x_t t θ := by
  rw [clippedLowerR_def, clippedUpperR_def]
  exact max_le_max le_rfl (min_le_min le_rfl (by linarith))

private lemma clipped_eq_of_nonempty {R x_t t θ : ℝ}
    (hle : max (-R) (x_t * Real.cos θ - t) ≤ min R (x_t * Real.cos θ + t)) :
    clippedLowerR R x_t t θ = max (-R) (x_t * Real.cos θ - t) ∧
      clippedUpperR R x_t t θ = min R (x_t * Real.cos θ + t) := by
  rw [clippedLowerR_def, clippedUpperR_def]
  have h1 : x_t * Real.cos θ - t ≤ R :=
    (le_max_right (-R) _).trans (hle.trans (min_le_left R _))
  have h2 : -R ≤ min R (x_t * Real.cos θ + t) := (le_max_left (-R) _).trans hle
  exact ⟨by rw [min_eq_right h1], max_eq_right h2⟩

private lemma clipped_eq_of_empty {R x_t t θ : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t)
    (hlt : min R (x_t * Real.cos θ + t) < max (-R) (x_t * Real.cos θ - t)) :
    clippedLowerR R x_t t θ = clippedUpperR R x_t t θ := by
  have hRR : -R ≤ R := by linarith
  set u := x_t * Real.cos θ - t
  set v := x_t * Real.cos θ + t
  have huv : u ≤ v := by dsimp [u, v]; linarith
  rw [clippedLowerR_def, clippedUpperR_def]
  rcases le_total u (-R) with hu | hu
  · rw [max_eq_left hu] at hlt
    have hv : v < -R := by
      rcases le_total R v with hRv | hRv
      · rw [min_eq_left hRv] at hlt; linarith
      · rwa [min_eq_right hRv] at hlt
    have hmin_u : min R u = u := min_eq_right (hu.trans hRR)
    have hmin_v : min R v = v := min_eq_right (hv.le.trans hRR)
    rw [hmin_u, hmin_v, max_eq_left hu, max_eq_left hv.le]
  · rw [max_eq_right hu] at hlt
    have hRv : R < v := by
      rcases le_total R v with hRv | hRv
      · rw [min_eq_left hRv] at hlt; linarith
      · rw [min_eq_right hRv] at hlt; linarith
    have hRu : R < u := by
      rw [min_eq_left hRv.le] at hlt; exact hlt
    rw [min_eq_left hRu.le, min_eq_left hRv.le]

/-- Domain-band chord Laplace integral
$\mathcal{T}(R, \lambda, x_t, t) = \iint_{\mathrm{blpDomainBand}(R, x_t, t)}
\exp(-\lambda C(x_t, t, r, \theta)) \, \mathrm{d}\theta \, \mathrm{d}r$. -/
def blcpBandChordIntegral (R lam x_t t : ℝ) : ℝ :=
  ∫ p in blpDomainBand R x_t t, Real.exp (-lam * chordLength x_t t p.2 p.1)

/-- Defining equation for `blcpBandChordIntegral`. -/
theorem blcpBandChordIntegral_def (R lam x_t t : ℝ) :
    blcpBandChordIntegral R lam x_t t =
      ∫ p in blpDomainBand R x_t t, Real.exp (-lam * chordLength x_t t p.2 p.1) :=
  (rfl)

private lemma continuous_exp_neg_chordLength (lam x_t t : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ Real.exp (-lam * chordLength x_t t p.2 p.1)) := by
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  simp only [chordLength_def]
  exact continuous_const.mul (Real.continuous_sqrt.comp
    (continuous_const.sub ((continuous_snd.sub
      (continuous_const.mul (Real.continuous_cos.comp continuous_fst))).pow 2)))

private lemma integrableOn_exp_neg_chordLength {S : Set (ℝ × ℝ)} {R : ℝ}
    (hsub : S ⊆ cylinderDomain R) (lam x_t t : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ Real.exp (-lam * chordLength x_t t p.2 p.1)) S volume := by
  have hsub_compact : cylinderDomain R ⊆ Set.Icc 0 Real.pi ×ˢ Set.Icc (-R) R := by
    rw [cylinderDomain_def]
    exact Set.prod_mono Set.Ico_subset_Icc_self Subset.rfl
  exact (continuous_exp_neg_chordLength lam x_t t).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc) |>.mono_set (hsub.trans hsub_compact)

/-- Iterated interval-integral formula
$\mathcal{T}(R, \lambda, x_t, t) = \int_0^\pi \int_{r'_2(\theta)}^{r'_1(\theta)}
\exp(-\lambda C(x_t, t, r, \theta)) \, \mathrm{d}r \, \mathrm{d}\theta$ for $R, t \ge 0$. -/
theorem blcpBandChordIntegral_eq_iteratedIntegral {R : ℝ} (hR : 0 ≤ R) (lam x_t : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    blcpBandChordIntegral R lam x_t t =
      ∫ θ in (0 : ℝ)..Real.pi,
        ∫ r in clippedLowerR R x_t t θ..clippedUpperR R x_t t θ,
          Real.exp (-lam * chordLength x_t t r θ) := by
  let S := blpDomainBand R x_t t
  let g : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-lam * chordLength x_t t p.2 p.1)
  have hS : MeasurableSet S := measurableSet_blpDomainBand R x_t ht
  have hS_sub : S ⊆ cylinderDomain R := by
    dsimp only [S]
    rw [blpDomainBand_def]
    exact inter_subset_right
  have hint : Integrable (S.indicator g) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod, integrable_indicator_iff hS]
    exact integrableOn_exp_neg_chordLength hS_sub lam x_t t
  rw [blcpBandChordIntegral_def, ← integral_indicator hS, Measure.volume_eq_prod,
    integral_prod _ hint]
  have hfiber (θ : ℝ) : (∫ r, S.indicator g (θ, r)) =
      (Set.Ico (0 : ℝ) Real.pi).indicator (fun θ' ↦
        ∫ r in clippedLowerR R x_t t θ'..clippedUpperR R x_t t θ', g (θ', r)) θ := by
    by_cases hθ : θ ∈ Set.Ico (0 : ℝ) Real.pi
    · rw [Set.indicator_of_mem hθ]
      set a := max (-R) (x_t * Real.cos θ - t)
      set b := min R (x_t * Real.cos θ + t)
      have hind_eq : (fun r : ℝ ↦ S.indicator g (θ, r)) =
          (Set.Icc a b).indicator (fun r ↦ g (θ, r)) := by
        ext r
        by_cases hr : r ∈ Set.Icc a b
        · have hm : (θ, r) ∈ S := (mem_blpDomainBand_iff ht).mpr ⟨hθ, hr⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hr]
        · have hm : (θ, r) ∉ S := fun h ↦ hr ((mem_blpDomainBand_iff ht).mp h).2
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hr]
      rw [hind_eq, integral_indicator measurableSet_Icc]
      by_cases hab : a ≤ b
      · obtain ⟨ha, hb⟩ := clipped_eq_of_nonempty hab
        rw [ha, hb, intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      · push Not at hab
        rw [Set.Icc_eq_empty hab.not_ge, Measure.restrict_empty, integral_zero_measure,
          clipped_eq_of_empty hR ht hab, intervalIntegral.integral_same]
    · rw [Set.indicator_of_notMem hθ]
      have hemp : (fun r : ℝ ↦ S.indicator g (θ, r)) = 0 := by
        ext r
        have hm : (θ, r) ∉ S := fun h ↦ hθ ((mem_blpDomainBand_iff ht).mp h).1
        exact Set.indicator_of_notMem hm _
      rw [hemp, Pi.zero_def, integral_zero]
  simp_rw [hfiber]
  rw [integral_indicator measurableSet_Ico, Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]

/-- `blcpBandChordIntegral` is everywhere nonnegative. -/
theorem blcpBandChordIntegral_nonneg (R lam x_t t : ℝ) :
    0 ≤ blcpBandChordIntegral R lam x_t t := by
  rw [blcpBandChordIntegral_def]
  exact integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- At $\lambda = 0$, `blcpBandChordIntegral R 0 x_t t` reduces to `blpDomainArea R x_t t`. -/
theorem blcpBandChordIntegral_zero_lam {R : ℝ} (hR : 0 < R) (x_t : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    blcpBandChordIntegral R 0 x_t t = blpDomainArea R x_t t := by
  rw [blcpBandChordIntegral_def]
  simp only [neg_zero, zero_mul, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one]
  exact volume_real_blpDomainBand hR x_t ht

/-- Upper bound `blcpBandChordIntegral R lam x_t t ≤ blpDomainArea R x_t t` for $R > 0$ and
$\lambda, t \ge 0$. -/
theorem blcpBandChordIntegral_le_area {R : ℝ} (hR : 0 < R) {lam : ℝ} (hlam : 0 ≤ lam) (x_t : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    blcpBandChordIntegral R lam x_t t ≤ blpDomainArea R x_t t := by
  have hsub : blpDomainBand R x_t t ⊆ cylinderDomain R := by
    rw [blpDomainBand_def]; exact inter_subset_right
  rw [← blcpBandChordIntegral_zero_lam hR x_t ht, blcpBandChordIntegral_def,
    blcpBandChordIntegral_def]
  refine setIntegral_mono_on
    (integrableOn_exp_neg_chordLength hsub lam x_t t)
    (integrableOn_exp_neg_chordLength hsub 0 x_t t)
    (measurableSet_blpDomainBand R x_t ht) fun p _ ↦ ?_
  simp only [neg_zero, zero_mul]
  exact Real.exp_le_exp.mpr (by nlinarith [chordLength_nonneg x_t t p.2 p.1])

/-- Integral of $\exp(-\lambda C(x_t, t, r, \theta))$ over the entire generating cylinder
$\mathcal{D}_R$ equals $\mathcal{T}(R, \lambda, x_t, t) + 2\pi R - \mathcal{A}_D(R, x_t, t)$. -/
theorem integral_cylinderDomain_exp_neg_chordLength {R : ℝ} (hR : 0 < R) (lam x_t : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ p in cylinderDomain R, Real.exp (-lam * chordLength x_t t p.2 p.1)) =
      blcpBandChordIntegral R lam x_t t + 2 * Real.pi * R - blpDomainArea R x_t t := by
  let S := blpDomainBand R x_t t
  let D := cylinderDomain R
  let g : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-lam * chordLength x_t t p.2 p.1)
  have hS_sub : S ⊆ D := by
    dsimp only [S, D]; rw [blpDomainBand_def]; exact inter_subset_right
  have hS_meas : MeasurableSet S := measurableSet_blpDomainBand R x_t ht
  have hD_meas : MeasurableSet D := measurableSet_cylinderDomain R
  have hintD : IntegrableOn g D volume := integrableOn_exp_neg_chordLength Subset.rfl lam x_t t
  have hunion : S ∪ (D \ S) = D := Set.union_sdiff_cancel hS_sub
  change ∫ p in D, g p = _
  rw [← hunion, setIntegral_union disjoint_sdiff_right (hD_meas.diff hS_meas)
    (hintD.mono_set hS_sub) (hintD.mono_set Set.sdiff_subset), ← blcpBandChordIntegral_def]
  have hdiff_one : ∫ p in D \ S, g p = ∫ _ in D \ S, (1 : ℝ) := by
    refine setIntegral_congr_fun (hD_meas.diff hS_meas) fun p hp ↦ ?_
    have hnot : p ∉ plpDomainBand x_t t := fun hpB ↦
      hp.2 (by dsimp only [S]; rw [blpDomainBand_def]; exact ⟨hpB, hp.1⟩)
    have hpD : p ∈ cylinderDomain R := hp.1
    have hθ : p.1 ∈ Set.Ico 0 Real.pi := (Set.mem_prod.mp (cylinderDomain_def R ▸ hpD)).1
    have hmiss : ¬ |p.2 - x_t * Real.cos p.1| ≤ t := fun habs ↦
      hnot ((plpDomainBand_def x_t t ▸ Set.mem_ofPred_eq).mpr
        ⟨hθ, (hesseLine_inter_testDisk_nonempty_iff ht p.1 p.2).mpr habs⟩)
    dsimp only [g]
    rw [chordLength_eq_zero_of_ge ht (le_of_not_ge hmiss), mul_zero, Real.exp_zero]
  have hD_fin : (volume : Measure (ℝ × ℝ)) D ≠ ∞ := by
    dsimp only [D]
    rw [cylinderDomain_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
      Real.volume_Icc]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  rw [hdiff_one, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_sdiff hS_sub hS_meas hD_fin, volume_real_cylinderDomain hR.le,
    volume_real_blpDomainBand hR x_t ht]
  ring

/-- Repaired binomial band-count conditioning identity (`main.tex` L466–471): conditioning on the
binomial number $n \in \{0, \dots, m\}$ of lines falling inside `blpDomainBand R x_t t` among $m$
independent BLP lines evaluates to
$\left(\frac{\mathcal{T}(R, \lambda, x_t, t) + 2\pi R - \mathcal{A}_D(R, x_t, t)}{2\pi R}\right)^m$.
-/
theorem blcp_binomial_conditioning_sum (m : ℕ) {R : ℝ} (hR : 0 < R) {lam : ℝ} (hlam : 0 ≤ lam)
    (x_t : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∑ n ∈ Finset.range (m + 1),
      (m.choose n : ℝ) *
        (blpDomainArea R x_t t / (2 * Real.pi * R)) ^ n *
        (1 - blpDomainArea R x_t t / (2 * Real.pi * R)) ^ (m - n) *
        (blcpBandChordIntegral R lam x_t t / blpDomainArea R x_t t) ^ n) =
      ((blcpBandChordIntegral R lam x_t t + 2 * Real.pi * R - blpDomainArea R x_t t) /
        (2 * Real.pi * R)) ^ m := by
  set A := blpDomainArea R x_t t
  set T := blcpBandChordIntegral R lam x_t t
  set Z := 2 * Real.pi * R
  have hZ : Z ≠ 0 := by positivity
  have hterm (n : ℕ) : (A / Z) ^ n * (T / A) ^ n = (T / Z) ^ n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · by_cases hA : A = 0
      · have hT0 : T = 0 := le_antisymm
          (hA ▸ blcpBandChordIntegral_le_area hR hlam x_t ht)
          (blcpBandChordIntegral_nonneg R lam x_t t)
        simp [hA, hT0, zero_pow hn]
      · rw [← mul_pow]
        congr 1
        field_simp [hA, hZ]
  have hsum_eq : (∑ n ∈ Finset.range (m + 1),
      (m.choose n : ℝ) * (A / Z) ^ n * (1 - A / Z) ^ (m - n) * (T / A) ^ n) =
      ∑ n ∈ Finset.range (m + 1),
        (T / Z) ^ n * (1 - A / Z) ^ (m - n) * (m.choose n : ℝ) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    calc (m.choose n : ℝ) * (A / Z) ^ n * (1 - A / Z) ^ (m - n) * (T / A) ^ n
        = ((A / Z) ^ n * (T / A) ^ n) * (1 - A / Z) ^ (m - n) * (m.choose n : ℝ) := by ring
      _ = (T / Z) ^ n * (1 - A / Z) ^ (m - n) * (m.choose n : ℝ) := by rw [hterm n]
  rw [hsum_eq, ← add_pow (T / Z) (1 - A / Z) m]
  congr 1
  field_simp [hZ]
  ring

end ChordIntegralAndConditioning

end Papers.arxiv_2108_03804
