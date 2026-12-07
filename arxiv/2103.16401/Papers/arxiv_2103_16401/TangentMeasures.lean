module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pertti Mattila, "Parabolic rectifiability,
   tangent planes and tangent measures", arXiv:2103.16401 (v4), https://arxiv.org/abs/2103.16401.
   Original paper copyright (c) 2021 Pertti Mattila, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16401.Space
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import PaperLib.MeasureTheory.Measure.VagueCompactness
import PaperLib.Probability.RandomMeasure.VagueConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2103_16401.ParabolicBesicovitch
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Vague

/-!
# Parabolic Tangent Measures, Locality, and Radon–Nikodym Invariance

This module develops vague convergence of Radon measures and Preiss's tangent measure cones on the
parabolic space $\mathbb{P}^n = \mathbb{R}^n \times \mathbb{R}$ (`ParabolicSpace n`), and proves
the density-one restriction and Radon–Nikodym invariance properties of tangent measures (Lemma 4.5
`\label{tanlemma}`), proved in Lean with standard axioms.

## Main declarations

* `ParabolicSpace.TendstoVague`, `ParabolicSpace.tendstoVague_def`,
  `ParabolicSpace.tendstoVague_iff`, `ParabolicSpace.TendstoVague.unique`,
  `ParabolicSpace.TendstoVague.measure_isOpen_le_liminf`,
  `ParabolicSpace.TendstoVague.limsup_measure_isCompact_le`,
  `ParabolicSpace.TendstoVague.tendsto_measure_of_null_frontier`,
  `ParabolicSpace.exists_subseq_tendstoVague_of_closedBall_le`: vague convergence, Portmanteau
  bounds, uniqueness of locally finite limits, and sequential vague compactness on $\mathbb{P}^n$.
* `ParabolicSpace.tangentMeasures`, `ParabolicSpace.HasUniqueTangentMeasure`,
  `ParabolicSpace.zero_notMem_tangentMeasures`, `ParabolicSpace.smul_mem_tangentMeasures`,
  `ParabolicSpace.map_dilate_inv_mem_tangentMeasures`,
  `ParabolicSpace.mem_tangentMeasures_of_tendstoVague`,
  `ParabolicSpace.zero_mem_support_of_hasUniqueTangentMeasure`: tangent measure cones
  $\mathrm{Tan}(\mu, a)$, unique tangent measures, scaling/dilation invariance, sequential vague
  closedness, and origin support.
* `ParabolicSpace.tangentMeasures_restrict_eq`,
  `ParabolicSpace.tangentMeasures_restrict_eq_of_measurableSet`,
  `ParabolicSpace.tangentMeasures_restrict_eq_of_parabolicBox`,
  `ParabolicSpace.ae_tangentMeasures_eq_of_absolutelyContinuous`: restriction invariance at points
  of complementary density zero and $\nu$-a.e. invariance under absolute continuity $\nu \ll \mu$.

## Source correspondence

* Section 4, Definition 4.3 (lines 454–462 of `arXiv:2103.16401v4`): `ParabolicSpace.TendstoVague`,
  `ParabolicSpace.tangentMeasures`, `ParabolicSpace.HasUniqueTangentMeasure`.
* Section 4, Lemma 4.5 (`\label{tanlemma}`, lines 476–486):
  `ParabolicSpace.tangentMeasures_restrict_eq`,
  `ParabolicSpace.ae_tangentMeasures_eq_of_absolutelyContinuous`.

## Formalization notes

None (Theorem 4.4 `\label{M2}` is formalized in
`Papers/arxiv-2103.16401/TangentRectifiability.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2103_16401

open Filter Function MeasureTheory Measure Metric Set TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

namespace ParabolicSpace

noncomputable section

/-! ### 1. Vague Convergence, Portmanteau Bounds, and Sequential Compactness -/

section Vague

variable {n : ℕ}

/-- Vague (weak-$*$ against $C_c(\mathbb{P}^n, \mathbb{R})$) convergence of measures on
`ParabolicSpace n` along a filter `l`. -/
def TendstoVague {ι : Type*} (l : Filter ι) (μs : ι → Measure (ParabolicSpace n))
    (ν : Measure (ParabolicSpace n)) : Prop :=
  ∀ f : C_c(ParabolicSpace n, ℝ), Tendsto (fun i ↦ ∫ p, f p ∂μs i) l (𝓝 (∫ p, f p ∂ν))

/-- Explicit unfolding formula for `ParabolicSpace.TendstoVague`. -/
theorem tendstoVague_def {ι : Type*} (l : Filter ι) (μs : ι → Measure (ParabolicSpace n))
    (ν : Measure (ParabolicSpace n)) :
    TendstoVague l μs ν =
      ∀ f : C_c(ParabolicSpace n, ℝ), Tendsto (fun i ↦ ∫ p, f p ∂μs i) l (𝓝 (∫ p, f p ∂ν)) := rfl

@[simp, grind =]
theorem tendstoVague_iff {ι : Type*} {l : Filter ι} {μs : ι → Measure (ParabolicSpace n)}
    {ν : Measure (ParabolicSpace n)} :
    TendstoVague l μs ν ↔
      ∀ f : C_c(ParabolicSpace n, ℝ), Tendsto (fun i ↦ ∫ p, f p ∂μs i) l (𝓝 (∫ p, f p ∂ν)) :=
  Iff.rfl

/-- Constant families converge vaguely to themselves. -/
theorem tendstoVague_const {ι : Type*} (l : Filter ι) (ν : Measure (ParabolicSpace n)) :
    TendstoVague l (fun _ ↦ ν) ν := fun _ ↦ tendsto_const_nhds

/-- Precomposition of `TendstoVague` with a filter-convergent map. -/
theorem TendstoVague.comp {ι κ : Type*} {l : Filter ι} {m : Filter κ}
    {μs : ι → Measure (ParabolicSpace n)} {ν : Measure (ParabolicSpace n)}
    (h : TendstoVague l μs ν) {φ : κ → ι} (hφ : Tendsto φ m l) :
    TendstoVague m (fun k ↦ μs (φ k)) ν := fun f ↦ (h f).comp hφ

/-- Nonnegative scalar multiplication preserves `TendstoVague`. -/
theorem TendstoVague.const_smul {ι : Type*} {l : Filter ι} {μs : ι → Measure (ParabolicSpace n)}
    {ν : Measure (ParabolicSpace n)} (h : TendstoVague l μs ν) (c : ℝ≥0) :
    TendstoVague l (fun i ↦ c • μs i) (c • ν) := fun f ↦ by
  simpa only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] using
    tendsto_const_nhds.mul (h f)

/-- Joint convergence of scalar weights `cs → c` and measures `μs → ν` implies vague convergence
`cs i • μs i → c • ν`. -/
theorem TendstoVague.smul {ι : Type*} {l : Filter ι} {cs : ι → ℝ≥0} {c : ℝ≥0}
    {μs : ι → Measure (ParabolicSpace n)} {ν : Measure (ParabolicSpace n)}
    (hc : Tendsto cs l (𝓝 c)) (h : TendstoVague l μs ν) :
    TendstoVague l (fun i ↦ cs i • μs i) (c • ν) := fun f ↦ by
  have hc' : Tendsto (fun i ↦ (cs i : ℝ)) l (𝓝 (c : ℝ)) :=
    (NNReal.continuous_coe.tendsto c).comp hc
  simpa only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] using hc'.mul (h f)

/-- Pushforward along any homeomorphism of `ParabolicSpace n` preserves `TendstoVague`. -/
theorem TendstoVague.map_homeomorph {ι : Type*} {l : Filter ι}
    {μs : ι → Measure (ParabolicSpace n)} {ν : Measure (ParabolicSpace n)}
    (h : TendstoVague l μs ν) (e : ParabolicSpace n ≃ₜ ParabolicSpace n) :
    TendstoVague l (fun i ↦ Measure.map e (μs i)) (Measure.map e ν) := fun f ↦ by
  let g : C_c(ParabolicSpace n, ℝ) := f.comp e.toCocompactMap
  have hint : ∀ ρ : Measure (ParabolicSpace n), ∫ p, f p ∂Measure.map e ρ = ∫ p, g p ∂ρ :=
    fun ρ ↦ integral_map e.continuous.aemeasurable f.continuous.aestronglyMeasurable
  simpa only [hint] using h g

private lemma tendsto_locallyFiniteMeasure_iff_tendstoVague {ι : Type*} {l : Filter ι}
    {μs : ι → LocallyFiniteMeasure (ParabolicSpace n)}
    {ν : LocallyFiniteMeasure (ParabolicSpace n)} :
    Tendsto μs l (𝓝 ν) ↔ TendstoVague l (fun i ↦ (μs i : Measure (ParabolicSpace n))) ν :=
  LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto

/-- Uniqueness of vague limits among locally finite Borel measures on `ParabolicSpace n` along any
nontrivial filter. -/
theorem TendstoVague.unique {ι : Type*} {l : Filter ι} [NeBot l]
    {μs : ι → Measure (ParabolicSpace n)} {ν₁ ν₂ : Measure (ParabolicSpace n)}
    [IsLocallyFiniteMeasure ν₁] [IsLocallyFiniteMeasure ν₂]
    (h₁ : TendstoVague l μs ν₁) (h₂ : TendstoVague l μs ν₂) : ν₁ = ν₂ :=
  Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ tendsto_nhds_unique (h₁ f) (h₂ f)

/-- Portmanteau lower semicontinuity on open sets under `TendstoVague`. -/
theorem TendstoVague.measure_isOpen_le_liminf {ι : Type*} {l : Filter ι} [NeBot l]
    {μs : ι → Measure (ParabolicSpace n)} {ν : Measure (ParabolicSpace n)}
    [IsLocallyFiniteMeasure ν] (h : TendstoVague l μs ν) {U : Set (ParabolicSpace n)}
    (hU : IsOpen U) :
    ν U ≤ liminf (fun i ↦ μs i U) l := by
  rw [hU.measure_eq_iSup_isCompact]
  refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_
  obtain ⟨χ, hχK, hχc, hχU, hχr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
  let φ : C_c(ParabolicSpace n, ℝ) := ⟨χ, hχc⟩
  have hK_le : ν K ≤ ENNReal.ofReal (∫ p, φ p ∂ν) :=
    φ.integrable.measure_le_integral (ae_of_all _ fun p ↦ (hχr p).1) fun p hp ↦ (hχK hp).ge
  have hU_ge : ∀ i, ENNReal.ofReal (∫ p, φ p ∂μs i) ≤ μs i U := fun i ↦
    integral_le_measure (fun p _ ↦ (hχr p).2) fun p hp ↦
      le_of_eq (image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hχU hm))
  have htend : Tendsto (fun i ↦ ENNReal.ofReal (∫ p, φ p ∂μs i)) l
      (𝓝 (ENNReal.ofReal (∫ p, φ p ∂ν))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (h φ)
  exact hK_le.trans (htend.liminf_eq.symm.trans_le (liminf_le_liminf (Eventually.of_forall hU_ge)))

/-- Portmanteau upper semicontinuity on compact sets under `TendstoVague`. -/
theorem TendstoVague.limsup_measure_isCompact_le {ι : Type*} {l : Filter ι} [NeBot l]
    {μs : ι → Measure (ParabolicSpace n)} {ν : Measure (ParabolicSpace n)}
    [∀ i, IsLocallyFiniteMeasure (μs i)] [IsLocallyFiniteMeasure ν]
    (h : TendstoVague l μs ν) {K : Set (ParabolicSpace n)} (hK : IsCompact K) :
    limsup (fun i ↦ μs i K) l ≤ ν K := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hνK ↦ ?_
  obtain ⟨U, hKU, hUo, hU_le⟩ := exists_isOpen_le_add K ν (ENNReal.coe_pos.2 hε).ne'
  obtain ⟨χ, hχK, hχc, hχU, hχr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hUo hKU
  let φ : C_c(ParabolicSpace n, ℝ) := ⟨χ, hχc⟩
  have hK_le : ∀ i, μs i K ≤ ENNReal.ofReal (∫ p, φ p ∂μs i) := fun i ↦
    φ.integrable.measure_le_integral (ae_of_all _ fun p ↦ (hχr p).1) fun p hp ↦ (hχK hp).ge
  have hU_ge : ENNReal.ofReal (∫ p, φ p ∂ν) ≤ ν U :=
    integral_le_measure (fun p _ ↦ (hχr p).2) fun p hp ↦
      le_of_eq (image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hχU hm))
  have htend : Tendsto (fun i ↦ ENNReal.ofReal (∫ p, φ p ∂μs i)) l
      (𝓝 (ENNReal.ofReal (∫ p, φ p ∂ν))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (h φ)
  exact (limsup_le_limsup (Eventually.of_forall hK_le)).trans
    (htend.limsup_eq.le.trans (hU_ge.trans hU_le))

/-- Vague convergence implies mass convergence on relatively compact measurable sets whose boundary
has zero limit measure. -/
theorem TendstoVague.tendsto_measure_of_null_frontier {ι : Type*} {l : Filter ι}
    {μs : ι → Measure (ParabolicSpace n)} {ν : Measure (ParabolicSpace n)}
    [∀ i, IsLocallyFiniteMeasure (μs i)] [IsLocallyFiniteMeasure ν]
    (h : TendstoVague l μs ν) {s : Set (ParabolicSpace n)} (hs : MeasurableSet s)
    (hsc : IsCompact (closure s)) (hfr : ν (frontier s) = 0) :
    Tendsto (fun i ↦ μs i s) l (𝓝 (ν s)) :=
  Measure.tendsto_measure_of_null_frontier_of_tendsto_integral_compactlySupported h hs hsc hfr

/-- **Sequential vague compactness on `ParabolicSpace n`**: every sequence of Borel measures that is
uniformly bounded on every closed ball centered at `0` admits a subsequence converging vaguely to a
locally finite Borel measure satisfying the same closed-ball bounds. -/
theorem exists_subseq_tendstoVague_of_closedBall_le (μs : ℕ → Measure (ParabolicSpace n))
    (hbdd : ∀ R : ℝ, 0 < R → ∃ M < (⊤ : ℝ≥0∞), ∀ i, μs i (closedBall 0 R) ≤ M) :
    ∃ (ν : Measure (ParabolicSpace n)) (φ : ℕ → ℕ),
      IsLocallyFiniteMeasure ν ∧ StrictMono φ ∧ TendstoVague atTop (fun k ↦ μs (φ k)) ν ∧
      ∀ R : ℝ, 0 < R → ν (closedBall 0 R) ≤ liminf (fun k ↦ μs (φ k) (ball 0 (R + 1))) atTop := by
  have hloc : ∀ i, IsLocallyFiniteMeasure (μs i) := fun i ↦ by
    have : IsFiniteMeasureOnCompacts (μs i) := ⟨fun K hK ↦ by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ParabolicSpace n)
      obtain ⟨M, hM, hMi⟩ := hbdd (max R 1) (lt_max_of_lt_right zero_lt_one)
      exact ((measure_mono (hR.trans (closedBall_subset_closedBall (le_max_left _ _)))).trans
        (hMi i)).trans_lt hM⟩
    infer_instance
  let K : CompactExhaustion (ParabolicSpace n) := CompactExhaustion.choice (ParabolicSpace n)
  have hKm : ∀ m : ℕ, ∃ M : ℝ≥0, ∀ i, μs i (K m) ≤ M := fun m ↦ by
    obtain ⟨R, hR⟩ := (K.isCompact m).isBounded.subset_closedBall (0 : ParabolicSpace n)
    obtain ⟨M, hM, hMi⟩ := hbdd (max R 1) (lt_max_of_lt_right zero_lt_one)
    refine ⟨M.toNNReal, fun i ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hM.ne]
    exact (measure_mono (hR.trans (closedBall_subset_closedBall (le_max_left _ _)))).trans (hMi i)
  choose M hM using hKm
  let S : Set (LocallyFiniteMeasure (ParabolicSpace n)) :=
    closure {σ | ∀ m, (σ : Measure (ParabolicSpace n)) (K m) ≤ M m}
  have hS_comp : IsCompact S := LocallyFiniteMeasure.isCompact_closure_setOf_forall_measure_le K M
  let σs : ℕ → LocallyFiniteMeasure (ParabolicSpace n) := fun i ↦ ⟨μs i, hloc i⟩
  obtain ⟨νL, -, φ, hφ_mono, hφ_lim⟩ :=
    hS_comp.isSeqCompact (x := σs) fun i ↦ subset_closure fun m ↦ hM m i
  have hvague : TendstoVague atTop (fun k ↦ μs (φ k)) (νL : Measure (ParabolicSpace n)) :=
    tendsto_locallyFiniteMeasure_iff_tendstoVague.mp hφ_lim
  refine ⟨(νL : Measure (ParabolicSpace n)), φ, νL.prop, hφ_mono, hvague, fun R hR ↦ ?_⟩
  have : IsLocallyFiniteMeasure (νL : Measure (ParabolicSpace n)) := νL.prop
  have : ∀ k, IsLocallyFiniteMeasure (μs (φ k)) := fun k ↦ hloc (φ k)
  exact (measure_mono (closedBall_subset_ball (lt_add_one R))).trans
    (hvague.measure_isOpen_le_liminf isOpen_ball)

end Vague

/-! ### 2. Blow-Up Pushforwards, Tangent Measures, and Cone Properties -/

section TangentCone

variable {n : ℕ}

/-- For `r ≠ 0`, `blowUp a r` as a homeomorphism of `ParabolicSpace n`. -/
def blowUpHomeomorph (a : ParabolicSpace n) {r : ℝ} (hr : r ≠ 0) :
    ParabolicSpace n ≃ₜ ParabolicSpace n where
  toFun := blowUp a r
  invFun q := a + dilate r q
  left_inv := add_dilate_blowUp hr a
  right_inv := blowUp_add_dilate hr a
  continuous_toFun := continuous_blowUp a r
  continuous_invFun := continuous_const.add (continuous_dilate r)

@[simp] theorem blowUpHomeomorph_apply (a : ParabolicSpace n) {r : ℝ} (hr : r ≠ 0)
    (p : ParabolicSpace n) : blowUpHomeomorph a hr p = blowUp a r p := rfl

@[simp] theorem blowUpHomeomorph_symm_apply (a : ParabolicSpace n) {r : ℝ} (hr : r ≠ 0)
    (q : ParabolicSpace n) : (blowUpHomeomorph a hr).symm q = a + dilate r q := rfl

/-- Semigroup composition law for parabolic blow-up maps (`r ≠ 0`):
`blowUp b s ∘ blowUp a r = blowUp (a + dilate r b) (r * s)`. -/
theorem blowUp_comp_blowUp (a b : ParabolicSpace n) {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    blowUp b s ∘ blowUp a r = blowUp (a + dilate r b) (r * s) := by
  ext p : 1
  simp only [Function.comp_apply, blowUp_def]
  have hb : b = dilate r⁻¹ (dilate r b) := (dilate_inv_cancel_left hr b).symm
  conv_lhs => rw [hb, ← dilate_sub, ← dilate_mul]
  rw [mul_comm s⁻¹ r⁻¹, ← mul_inv, sub_add_eq_sub_sub]

/-- Dilation composition law (`r ≠ 0`): `dilate s⁻¹ ∘ blowUp a r = blowUp a (r * s)`. -/
theorem dilate_inv_comp_blowUp (a : ParabolicSpace n) {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    dilate s⁻¹ ∘ blowUp a r = blowUp a (r * s) := by
  ext p : 1
  simpa [blowUp_def] using congr_fun (blowUp_comp_blowUp a 0 hr s) p

/-- Translation composition law: `(· - b) ∘ blowUp a r = blowUp (a + dilate r b) r` for `r ≠ 0`. -/
theorem sub_comp_blowUp (a b : ParabolicSpace n) {r : ℝ} (hr : r ≠ 0) :
    (fun p ↦ p - b) ∘ blowUp a r = blowUp (a + dilate r b) r := by
  ext p : 1
  simpa [blowUp_def] using congr_fun (blowUp_comp_blowUp a b hr 1) p

/-- Pushing forward a locally finite measure along a homeomorphism yields a locally finite
measure. -/
theorem isLocallyFiniteMeasure_map_homeomorph (μ : Measure (ParabolicSpace n))
    [IsLocallyFiniteMeasure μ] (e : ParabolicSpace n ≃ₜ ParabolicSpace n) :
    IsLocallyFiniteMeasure (Measure.map e μ) := by
  refine ⟨fun q ↦ ?_⟩
  obtain ⟨U, hU, hfin⟩ := μ.finiteAt_nhds (e.symm q)
  refine ⟨e.symm ⁻¹' U, e.symm.continuous.continuousAt.preimage_mem_nhds hU, ?_⟩
  change Measure.map e.toMeasurableEquiv μ (e.symm ⁻¹' U) < ⊤
  rw [MeasurableEquiv.map_apply]
  convert hfin using 2
  ext p; simp

/-- Pushing forward a locally finite measure along `blowUp a r` (`r ≠ 0`) preserves
`IsLocallyFiniteMeasure`. -/
theorem isLocallyFiniteMeasure_map_blowUp (μ : Measure (ParabolicSpace n))
    [IsLocallyFiniteMeasure μ] (a : ParabolicSpace n) {r : ℝ} (hr : r ≠ 0) :
    IsLocallyFiniteMeasure (Measure.map (blowUp a r) μ) :=
  isLocallyFiniteMeasure_map_homeomorph μ (blowUpHomeomorph a hr)

/-- Pushing forward a locally finite measure along `dilate r` (`r ≠ 0`) preserves
`IsLocallyFiniteMeasure`. -/
theorem isLocallyFiniteMeasure_map_dilate (μ : Measure (ParabolicSpace n))
    [IsLocallyFiniteMeasure μ] {r : ℝ} (hr : r ≠ 0) :
    IsLocallyFiniteMeasure (Measure.map (dilate r) μ) :=
  isLocallyFiniteMeasure_map_homeomorph μ (dilateHomeomorph hr)

/-- Pushing forward a locally finite measure along right-subtraction `(· - b)` preserves
`IsLocallyFiniteMeasure`. -/
theorem isLocallyFiniteMeasure_map_sub (μ : Measure (ParabolicSpace n))
    [IsLocallyFiniteMeasure μ] (b : ParabolicSpace n) :
    IsLocallyFiniteMeasure (Measure.map (fun p ↦ p - b) μ) := by
  have heq : (fun p : ParabolicSpace n ↦ p - b) = blowUp b 1 := by ext p : 1; simp [blowUp_def]
  rw [heq]; exact isLocallyFiniteMeasure_map_blowUp μ b one_ne_zero

/-- Preimage of an open ball `ball q ρ` under `blowUp a r` (`r > 0`). -/
theorem preimage_blowUp_ball (a : ParabolicSpace n) {r : ℝ} (hr : 0 < r)
    (q : ParabolicSpace n) (ρ : ℝ) :
    blowUp a r ⁻¹' ball q ρ = ball (a + dilate r q) (r * ρ) := by
  ext p
  rw [mem_preimage, mem_ball, mem_ball, ← blowUp_add_dilate hr.ne' a q,
    dist_blowUp a hr, blowUp_add_dilate hr.ne', inv_mul_lt_iff₀ hr]

/-- Exact evaluation of `(blowUp a r)_# μ` on `closedBall 0 R` for `r > 0`. -/
theorem map_blowUp_closedBall_zero (μ : Measure (ParabolicSpace n)) (a : ParabolicSpace n)
    {r : ℝ} (hr : 0 < r) (R : ℝ) :
    Measure.map (blowUp a r) μ (closedBall 0 R) = μ (closedBall a (r * R)) := by
  rw [Measure.map_apply (continuous_blowUp a r).measurable measurableSet_closedBall,
    preimage_blowUp_closedBall a hr 0 R, dilate_zero_right, add_zero]

/-- Exact evaluation of `(blowUp a r)_# μ` on `ball 0 R` for `r > 0`. -/
theorem map_blowUp_ball_zero (μ : Measure (ParabolicSpace n)) (a : ParabolicSpace n)
    {r : ℝ} (hr : 0 < r) (R : ℝ) :
    Measure.map (blowUp a r) μ (ball 0 R) = μ (ball a (r * R)) := by
  rw [Measure.map_apply (continuous_blowUp a r).measurable measurableSet_ball,
    preimage_blowUp_ball a hr 0 R, dilate_zero_right, add_zero]

/-- The set `Tan(μ, a)` of **parabolic tangent measures** of `μ` at `a ∈ ParabolicSpace n`: all
nonzero locally finite Borel measures `ν` obtained as vague limits of `c_i • (blowUp a r_i)_# μ`
for positive sequences `c_i > 0` and `r_i → 0` with `r_i > 0`. -/
def tangentMeasures (μ : Measure (ParabolicSpace n)) (a : ParabolicSpace n) :
    Set (Measure (ParabolicSpace n)) :=
  {ν | ν ≠ 0 ∧ IsLocallyFiniteMeasure ν ∧
    ∃ (c : ℕ → ℝ≥0) (r : ℕ → ℝ), (∀ i, 0 < c i) ∧ (∀ i, 0 < r i) ∧
      Tendsto r atTop (𝓝 0) ∧
      TendstoVague atTop (fun i ↦ c i • Measure.map (blowUp a (r i)) μ) ν}

/-- Explicit unfolding formula for `ParabolicSpace.tangentMeasures`. -/
theorem tangentMeasures_def (μ : Measure (ParabolicSpace n)) (a : ParabolicSpace n) :
    tangentMeasures μ a = {ν | ν ≠ 0 ∧ IsLocallyFiniteMeasure ν ∧
      ∃ (c : ℕ → ℝ≥0) (r : ℕ → ℝ), (∀ i, 0 < c i) ∧ (∀ i, 0 < r i) ∧
        Tendsto r atTop (𝓝 0) ∧
        TendstoVague atTop (fun i ↦ c i • Measure.map (blowUp a (r i)) μ) ν} := rfl

@[simp, grind =]
theorem mem_tangentMeasures_iff {μ : Measure (ParabolicSpace n)} {a : ParabolicSpace n}
    {ν : Measure (ParabolicSpace n)} :
    ν ∈ tangentMeasures μ a ↔ ν ≠ 0 ∧ IsLocallyFiniteMeasure ν ∧
      ∃ (c : ℕ → ℝ≥0) (r : ℕ → ℝ), (∀ i, 0 < c i) ∧ (∀ i, 0 < r i) ∧
        Tendsto r atTop (𝓝 0) ∧
        TendstoVague atTop (fun i ↦ c i • Measure.map (blowUp a (r i)) μ) ν := Iff.rfl

/-- Characterization of `tangentMeasures μ a` using real positive scaling sequences `c : ℕ → ℝ` via
`Real.toNNReal`. -/
theorem mem_tangentMeasures_iff_real {μ : Measure (ParabolicSpace n)} {a : ParabolicSpace n}
    {ν : Measure (ParabolicSpace n)} :
    ν ∈ tangentMeasures μ a ↔ ν ≠ 0 ∧ IsLocallyFiniteMeasure ν ∧
      ∃ (c r : ℕ → ℝ), (∀ i, 0 < c i) ∧ (∀ i, 0 < r i) ∧
        Tendsto r atTop (𝓝 0) ∧
        TendstoVague atTop (fun i ↦ (c i).toNNReal • Measure.map (blowUp a (r i)) μ) ν := by
  rw [mem_tangentMeasures_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨c, r, hc, hr, hr0, hv⟩
    exact ⟨fun i ↦ (c i : ℝ), r, fun i ↦ NNReal.coe_pos.2 (hc i), hr, hr0, by simpa using hv⟩
  · rintro ⟨c, r, hc, hr, hr0, hv⟩
    exact ⟨fun i ↦ (c i).toNNReal, r, fun i ↦ Real.toNNReal_pos.2 (hc i), hr, hr0, hv⟩

/-- A measure `μ` has a **unique tangent measure** (up to positive scalar multiples) at `a` if
`tangentMeasures μ a` equals a single open ray `{c • ν | 0 < c}` generated by a nonzero locally
finite measure `ν`. -/
def HasUniqueTangentMeasure (μ : Measure (ParabolicSpace n)) (a : ParabolicSpace n) : Prop :=
  ∃ ν : Measure (ParabolicSpace n), ν ≠ 0 ∧ IsLocallyFiniteMeasure ν ∧
    tangentMeasures μ a = {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν}

/-- Explicit unfolding formula for `ParabolicSpace.HasUniqueTangentMeasure`. -/
theorem hasUniqueTangentMeasure_def (μ : Measure (ParabolicSpace n)) (a : ParabolicSpace n) :
    HasUniqueTangentMeasure μ a =
      ∃ ν : Measure (ParabolicSpace n), ν ≠ 0 ∧ IsLocallyFiniteMeasure ν ∧
        tangentMeasures μ a = {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν} := rfl

@[simp, grind =]
theorem hasUniqueTangentMeasure_iff {μ : Measure (ParabolicSpace n)} {a : ParabolicSpace n} :
    HasUniqueTangentMeasure μ a ↔
      ∃ ν : Measure (ParabolicSpace n), ν ≠ 0 ∧ IsLocallyFiniteMeasure ν ∧
        tangentMeasures μ a = {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν} := Iff.rfl

private lemma smul_measure_ne_zero {α : Type*} [MeasurableSpace α] {c : ℝ≥0} (hc : 0 < c)
    {ν : Measure α} (hν : ν ≠ 0) : c • ν ≠ 0 := fun h0 ↦
  hν <| Measure.ext fun s _ ↦ by
    have hs := congr_arg (fun m : Measure α ↦ m s) h0
    change (c : ℝ≥0∞) * ν s = 0 at hs
    simpa using (mul_eq_zero.1 hs).resolve_left (ENNReal.coe_ne_zero.2 hc.ne')

/-- The zero measure never belongs to `tangentMeasures μ a`. -/
theorem zero_notMem_tangentMeasures (μ : Measure (ParabolicSpace n)) (a : ParabolicSpace n) :
    (0 : Measure (ParabolicSpace n)) ∉ tangentMeasures μ a := fun h ↦ h.1 rfl

/-- Positive `ℝ≥0` scaling invariance of `tangentMeasures μ a`. -/
theorem smul_mem_tangentMeasures {μ : Measure (ParabolicSpace n)} {a : ParabolicSpace n}
    {ν : Measure (ParabolicSpace n)} (hν : ν ∈ tangentMeasures μ a) {c : ℝ≥0} (hc : 0 < c) :
    c • ν ∈ tangentMeasures μ a := by
  rcases hν with ⟨hν0, hνloc, cs, rs, hcs, hrs, hrs0, hv⟩
  have : IsLocallyFiniteMeasure ν := hνloc
  refine ⟨smul_measure_ne_zero hc hν0, inferInstance, fun i ↦ c * cs i, rs,
    fun i ↦ mul_pos hc (hcs i), hrs, hrs0, ?_⟩
  simpa only [mul_smul] using hv.const_smul c

/-- Dilation invariance of `tangentMeasures μ a`: if `ν ∈ tangentMeasures μ a` and `0 < s`, then
`Measure.map (dilate s⁻¹) ν ∈ tangentMeasures μ a`. -/
theorem map_dilate_inv_mem_tangentMeasures {μ : Measure (ParabolicSpace n)} {a : ParabolicSpace n}
    {ν : Measure (ParabolicSpace n)} (hν : ν ∈ tangentMeasures μ a) {s : ℝ} (hs : 0 < s) :
    Measure.map (dilate s⁻¹) ν ∈ tangentMeasures μ a := by
  rcases hν with ⟨hν0, hνloc, cs, rs, hcs, hrs, hrs0, hv⟩
  have : IsLocallyFiniteMeasure ν := hνloc
  have hs_inv : s⁻¹ ≠ 0 := inv_ne_zero hs.ne'
  have hmap_ne : Measure.map (dilate s⁻¹) ν ≠ 0 := fun h0 ↦ hν0 <| by
    have h1 := congr_arg (Measure.map (dilate s)) h0
    rw [Measure.map_zero, Measure.map_map (continuous_dilate s).measurable
      (continuous_dilate s⁻¹).measurable] at h1
    simpa [Function.comp_def, dilate_inv_cancel_right hs.ne'] using h1
  refine ⟨hmap_ne, isLocallyFiniteMeasure_map_dilate ν hs_inv, cs, fun i ↦ rs i * s, hcs,
    fun i ↦ mul_pos (hrs i) hs, by simpa using hrs0.mul_const s, ?_⟩
  have hv' := hv.map_homeomorph (dilateHomeomorph hs_inv)
  refine fun f ↦ (hv' f).congr fun i ↦ ?_
  dsimp only
  have hmeas_eq : Measure.map (dilateHomeomorph hs_inv) (cs i • Measure.map (blowUp a (rs i)) μ) =
      cs i • Measure.map (blowUp a (rs i * s)) μ := by
    change Measure.map (dilate s⁻¹) (cs i • Measure.map (blowUp a (rs i)) μ) = _
    rw [Measure.map_smul _ (continuous_dilate s⁻¹).measurable.aemeasurable,
      Measure.map_map (continuous_dilate s⁻¹).measurable
        (continuous_blowUp a (rs i)).measurable,
      dilate_inv_comp_blowUp a (hrs i).ne' s]
  rw [hmeas_eq]

/-- **Sequential closedness of `tangentMeasures μ a`**: for a locally finite measure `μ`, if
`νs k ∈ tangentMeasures μ a` converges vaguely to a nonzero locally finite measure `ν`, then
`ν ∈ tangentMeasures μ a`. -/
theorem mem_tangentMeasures_of_tendstoVague {μ : Measure (ParabolicSpace n)}
    [IsLocallyFiniteMeasure μ] {a : ParabolicSpace n}
    {νs : ℕ → Measure (ParabolicSpace n)} {ν : Measure (ParabolicSpace n)}
    (hνs : ∀ k, νs k ∈ tangentMeasures μ a) [IsLocallyFiniteMeasure ν] (hν0 : ν ≠ 0)
    (hlim : TendstoVague atTop νs ν) : ν ∈ tangentMeasures μ a := by
  classical
  obtain ⟨G, hG_emb⟩ := LocallyFiniteMeasure.exists_isEmbedding_pi_nat_prod (X := ParabolicSpace n)
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  have hex : ∀ k : ℕ, ∃ (c : ℝ≥0) (r : ℝ), 0 < c ∧ 0 < r ∧ r < ((k : ℝ) + 1)⁻¹ ∧
      ∀ m ≤ k, |∫ p, G (e m).1 (e m).2 p ∂(c • Measure.map (blowUp a r) μ) -
        ∫ p, G (e m).1 (e m).2 p ∂νs k| < ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    obtain ⟨-, -, cs, rs, hcs, hrs, hrs0, hv⟩ := hνs k
    have hk_pos : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
    have hev_r : ∀ᶠ j in atTop, rs j < ((k : ℝ) + 1)⁻¹ := hrs0.eventually (gt_mem_nhds hk_pos)
    have hev_m : ∀ m ∈ Finset.range (k + 1), ∀ᶠ j in atTop,
        |∫ p, G (e m).1 (e m).2 p ∂(cs j • Measure.map (blowUp a (rs j)) μ) -
          ∫ p, G (e m).1 (e m).2 p ∂νs k| < ((k : ℝ) + 1)⁻¹ := fun m _ ↦ by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.1 (hv (G (e m).1 (e m).2)) _ hk_pos
    obtain ⟨j, hjr, hjm⟩ := (hev_r.and ((Filter.eventually_all_finset _).2 hev_m)).exists
    exact ⟨cs j, rs j, hcs j, hrs j, hjr,
      fun m hmk ↦ hjm m (Finset.mem_range.2 (Nat.lt_succ_of_le hmk))⟩
  choose cs rs hcs hrs hrs_lt hclose using hex
  have hrs0 : Tendsto rs atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall fun k ↦ (hrs k).le) (Eventually.of_forall fun k ↦ (hrs_lt k).le)
  have hloc_k : ∀ k, IsLocallyFiniteMeasure (cs k • Measure.map (blowUp a (rs k)) μ) := fun k ↦ by
    have := isLocallyFiniteMeasure_map_blowUp μ a (hrs k).ne'
    infer_instance
  let σs : ℕ → LocallyFiniteMeasure (ParabolicSpace n) :=
    fun k ↦ ⟨cs k • Measure.map (blowUp a (rs k)) μ, hloc_k k⟩
  let νL : LocallyFiniteMeasure (ParabolicSpace n) := ⟨ν, inferInstance⟩
  have hσs_lim : Tendsto σs atTop (𝓝 νL) := by
    rw [hG_emb.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
    intro p
    let m := e.symm p
    have hep : e m = p := e.apply_symm_apply p
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hinv_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop m, hinv_lim.eventually (gt_mem_nhds (half_pos hε)),
      Metric.tendsto_nhds.1 (hlim (G p.1 p.2)) (ε / 2) (half_pos hε)] with k hmk hkε hνk
    rw [Real.dist_eq] at hνk ⊢
    change |∫ x, G p.1 p.2 x ∂(cs k • Measure.map (blowUp a (rs k)) μ) -
      ∫ x, G p.1 p.2 x ∂ν| < ε
    have h1 : |∫ x, G p.1 p.2 x ∂(cs k • Measure.map (blowUp a (rs k)) μ) -
        ∫ x, G p.1 p.2 x ∂νs k| < ((k : ℝ) + 1)⁻¹ := by simpa only [hep] using hclose k m hmk
    linarith [abs_sub_le (∫ x, G p.1 p.2 x ∂(cs k • Measure.map (blowUp a (rs k)) μ))
      (∫ x, G p.1 p.2 x ∂νs k) (∫ x, G p.1 p.2 x ∂ν)]
  exact ⟨hν0, inferInstance, cs, rs, hcs, hrs, hrs0,
    tendsto_locallyFiniteMeasure_iff_tendstoVague.mp hσs_lim⟩

/-- Whenever `tangentMeasures μ a = {c • ν | 0 < c}` for a nonzero measure `ν`,
the origin belongs to `ν.support`. -/
theorem zero_mem_support_of_tangentMeasures_eq_ray {μ : Measure (ParabolicSpace n)}
    {a : ParabolicSpace n} {ν : Measure (ParabolicSpace n)} (hν0 : ν ≠ 0)
    (hray : tangentMeasures μ a = {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν}) :
    (0 : ParabolicSpace n) ∈ ν.support := by
  rw [(nhds_basis_ball (x := (0 : ParabolicSpace n))).mem_measureSupport]
  intro ε hε
  obtain ⟨p₀, hp₀⟩ := Measure.nonempty_support hν0
  let R : ℝ := dist p₀ 0 + 1
  have hR : 0 < R := by linarith [dist_nonneg (x := p₀) (y := 0)]
  have hp₀_ball : ball 0 R ∈ 𝓝 p₀ := isOpen_ball.mem_nhds (mem_ball.2 (lt_add_one _))
  have hνR : 0 < ν (ball 0 R) := (Measure.mem_support_iff_forall p₀).1 hp₀ _ hp₀_ball
  have hν_mem : ν ∈ tangentMeasures μ a := by
    rw [hray]; exact ⟨1, zero_lt_one, (one_smul _ _).symm⟩
  have hmap_mem := map_dilate_inv_mem_tangentMeasures hν_mem (div_pos hR hε)
  rw [hray] at hmap_mem
  obtain ⟨c, hc_pos, hc_eq⟩ := hmap_mem
  have heval := congr_arg (fun m : Measure (ParabolicSpace n) ↦ m (ball 0 ε)) hc_eq
  rw [Measure.map_apply (continuous_dilate (R / ε)⁻¹).measurable measurableSet_ball,
    smul_apply, ENNReal.smul_def, smul_eq_mul] at heval
  have hpre : dilate (R / ε)⁻¹ ⁻¹' ball (0 : ParabolicSpace n) ε = ball 0 R := by
    have hpos : 0 < (R / ε)⁻¹ := inv_pos.2 (div_pos hR hε)
    ext q
    rw [mem_preimage, mem_ball, mem_ball, dist_zero_right, dist_zero_right,
      homNorm_dilate hpos.le, inv_div, div_mul_eq_mul_div, div_lt_iff₀ hR, mul_lt_mul_iff_right₀ hε]
  rw [hpre] at heval
  by_contra hle
  have hzero : ν (ball 0 ε) = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hle)
  rw [hzero, mul_zero] at heval
  exact hνR.ne' heval

/-- If `μ` has a unique tangent measure `ν` at `a` (`tangentMeasures μ a = {c • ν | 0 < c}`), then
`0 ∈ ν.support`. -/
theorem zero_mem_support_of_hasUniqueTangentMeasure {μ : Measure (ParabolicSpace n)}
    {a : ParabolicSpace n} (h : HasUniqueTangentMeasure μ a) :
    ∃ ν : Measure (ParabolicSpace n), ν ≠ 0 ∧ IsLocallyFiniteMeasure ν ∧
      tangentMeasures μ a = {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν} ∧
      (0 : ParabolicSpace n) ∈ ν.support := by
  obtain ⟨ν, hν0, hνloc, hray⟩ := h
  have : IsLocallyFiniteMeasure ν := hνloc
  exact ⟨ν, hν0, hνloc, hray, zero_mem_support_of_tangentMeasures_eq_ray hν0 hray⟩

end TangentCone

/-! ### 3. Density-One Restriction and Radon–Nikodym Invariance (`\label{tanlemma}`) -/

section LocalityAndRN

variable {n : ℕ}

private lemma parabolicBox_preimage_subset_closedBall (p : ParabolicSpace n) {r : ℝ} (hr : 0 ≤ r) :
    toProd ⁻¹' parabolicBox p.toProd r ⊆ closedBall p (√2 * r) := fun q hq ↦ by
  obtain ⟨hx, ht⟩ := mem_parabolicBox_iff_dist_and_abs.1 hq
  rw [toProd_fst, toProd_fst, dist_eq_norm, ← sub_x] at hx
  rw [toProd_snd, toProd_snd, ← sub_t] at ht
  rw [mem_closedBall, dist_eq, ← Real.sqrt_sq (by positivity : 0 ≤ √2 * r), homNorm_def]
  refine Real.sqrt_le_sqrt ?_
  have hx2 : ‖(q - p).x‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h2r : (√2 * r) ^ 2 = 2 * r ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
  linarith

private lemma closedBall_subset_parabolicBox_preimage (p : ParabolicSpace n) (r : ℝ) :
    closedBall p r ⊆ toProd ⁻¹' parabolicBox p.toProd r := fun q hq ↦ by
  obtain ⟨hx, ht⟩ := closedBall_subset_prod p r hq
  exact mem_parabolicBox_iff_dist_and_abs.2 ⟨mem_closedBall.1 hx,
    by simpa [Real.dist_eq] using mem_closedBall.1 ht⟩

private lemma preimage_blowUp_parabolicBox_zero (a : ParabolicSpace n) {r : ℝ} (hr : 0 < r)
    (R : ℝ) :
    blowUp a r ⁻¹' (toProd ⁻¹' parabolicBox 0 R) =
      toProd ⁻¹' parabolicBox a.toProd (r * R) := by
  ext p
  simp only [mem_preimage, mem_parabolicBox_iff_dist_and_abs,
    Prod.fst_zero, Prod.snd_zero, sub_zero, toProd_fst, toProd_snd, blowUp_x, blowUp_t]
  rw [dist_eq_norm, sub_zero, dist_eq_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
    inv_mul_le_iff₀ hr, abs_mul, abs_pow, abs_inv, abs_of_pos hr, inv_pow,
    inv_mul_le_iff₀ (sq_pos_of_pos hr), mul_pow]

private lemma limsup_smul_closedBall_lt_top_of_tendstoVague
    {μ ν : Measure (ParabolicSpace n)} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    {a : ParabolicSpace n} {cs : ℕ → ℝ≥0} {rs : ℕ → ℝ} (hrs : ∀ i, 0 < rs i)
    (hv : TendstoVague atTop (fun i ↦ cs i • Measure.map (blowUp a (rs i)) μ) ν)
    (R : ℝ) :
    limsup (fun i ↦ (cs i : ℝ≥0∞) * μ (closedBall a (rs i * R))) atTop < ⊤ := by
  have : ∀ i, IsLocallyFiniteMeasure (cs i • Measure.map (blowUp a (rs i)) μ) := fun i ↦ by
    have := isLocallyFiniteMeasure_map_blowUp μ a (hrs i).ne'
    infer_instance
  have hle := hv.limsup_measure_isCompact_le (isCompact_closedBall (0 : ParabolicSpace n) R)
  have heq : (fun i ↦ (cs i • Measure.map (blowUp a (rs i)) μ) (closedBall 0 R)) =
      fun i ↦ (cs i : ℝ≥0∞) * μ (closedBall a (rs i * R)) := funext fun i ↦ by
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul, map_blowUp_closedBall_zero μ a (hrs i) R]
  rw [heq] at hle
  exact hle.trans_lt (isCompact_closedBall (0 : ParabolicSpace n) R).measure_lt_top

private lemma tangentMeasures_restrict_eq_of_scaleFamily
    {μ : Measure (ParabolicSpace n)} [IsLocallyFiniteMeasure μ]
    {B : Set (ParabolicSpace n)} (hB : NullMeasurableSet B μ)
    {a : ParabolicSpace n} (ha : a ∈ μ.support)
    (Q₀ Q : ℝ → Set (ParabolicSpace n)) (κ : ℝ)
    (hQ_meas : ∀ ρ > 0, MeasurableSet (Q ρ))
    (hQ_in : ∀ ρ > 0, ball a ρ ⊆ Q ρ)
    (hQ_out : ∀ ρ > 0, Q ρ ⊆ closedBall a (κ * ρ))
    (hQ₀_in : ∀ R > 0, closedBall (0 : ParabolicSpace n) R ⊆ Q₀ R)
    (hQ_pre : ∀ {r R : ℝ}, 0 < r → 0 < R → blowUp a r ⁻¹' Q₀ R = Q (r * R))
    (hdens : Tendsto (fun r ↦ μ (Q r \ B) / μ (Q r)) (𝓝[>] 0) (𝓝 0)) :
    tangentMeasures (μ.restrict B) a = tangentMeasures μ a := by
  have hQ_fin : ∀ ρ > 0, μ (Q ρ) < ⊤ := fun ρ hρ ↦
    (measure_mono (hQ_out ρ hρ)).trans_lt (isCompact_closedBall a (κ * ρ)).measure_lt_top
  have hdiff_vague : ∀ {cs : ℕ → ℝ≥0} {rs : ℕ → ℝ}, (∀ i, 0 < rs i) → Tendsto rs atTop (𝓝 0) →
      (∀ R > 0, limsup (fun i ↦ (cs i : ℝ≥0∞) * μ (Q (rs i * R))) atTop < ⊤) →
      ∀ f : C_c(ParabolicSpace n, ℝ),
        Tendsto (fun i ↦ ∫ p, f p ∂(cs i • Measure.map (blowUp a (rs i)) μ) -
          ∫ p, f p ∂(cs i • Measure.map (blowUp a (rs i)) (μ.restrict B))) atTop (𝓝 0) := by
    intro cs rs hrs hrs0 hbdd f
    obtain ⟨R₀, hR₀⟩ := f.hasCompactSupport.isBounded.subset_closedBall (0 : ParabolicSpace n)
    let R : ℝ := max R₀ 1
    have hR : 0 < R := lt_max_of_lt_right zero_lt_one
    have hf_sub : tsupport f ⊆ Q₀ R :=
      (hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))).trans (hQ₀_in R hR)
    let Mf : ℝ := ‖f.toBoundedContinuousFunction‖
    let M : ℝ≥0∞ := limsup (fun i ↦ (cs i : ℝ≥0∞) * μ (Q (rs i * R))) atTop + 1
    have hM_lt : M < ⊤ := ENNReal.add_lt_top.2 ⟨hbdd R hR, ENNReal.one_lt_top⟩
    have hev_bdd : ∀ᶠ i in atTop, (cs i : ℝ≥0∞) * μ (Q (rs i * R)) < M :=
      eventually_lt_of_limsup_lt (ENNReal.lt_add_right (hbdd R hR).ne one_ne_zero)
    have hrsR : Tendsto (fun i ↦ rs i * R) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using hrs0.mul_const R,
        Eventually.of_forall fun i ↦ mul_pos (hrs i) hR⟩
    have hprod_lim : Tendsto (fun i ↦ M * (μ (Q (rs i * R) \ B) / μ (Q (rs i * R)))) atTop (𝓝 0) :=
      by simpa using ENNReal.Tendsto.const_mul (hdens.comp hrsR) (Or.inr hM_lt.ne)
    have hprod_le : ∀ᶠ i in atTop, (cs i : ℝ≥0∞) * μ (Q (rs i * R) \ B) ≤
        M * (μ (Q (rs i * R) \ B) / μ (Q (rs i * R))) := by
      filter_upwards [hev_bdd] with i hi
      have hfin : μ (Q (rs i * R)) ≠ ⊤ := (hQ_fin _ (mul_pos (hrs i) hR)).ne
      rcases eq_or_ne (μ (Q (rs i * R))) 0 with h0 | hpos
      · simp [measure_mono_null sdiff_subset h0]
      · calc (cs i : ℝ≥0∞) * μ (Q (rs i * R) \ B)
            = ((cs i : ℝ≥0∞) * μ (Q (rs i * R))) * (μ (Q (rs i * R) \ B) / μ (Q (rs i * R))) := by
              rw [mul_assoc, ENNReal.mul_div_cancel hpos hfin]
          _ ≤ M * (μ (Q (rs i * R) \ B) / μ (Q (rs i * R))) :=
              mul_le_mul_of_nonneg_right hi.le bot_le
    have henn_lim : Tendsto (fun i ↦ (cs i : ℝ≥0∞) * μ (Q (rs i * R) \ B)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod_lim
        (Eventually.of_forall fun _ ↦ bot_le) hprod_le
    have hzero : Tendsto (fun i ↦ Mf * ((cs i : ℝ) * (μ (Q (rs i * R) \ B)).toReal)) atTop
        (𝓝 0) := by
      have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp henn_lim).const_mul Mf
      rw [ENNReal.toReal_zero, mul_zero] at h1
      refine h1.congr fun i ↦ ?_
      dsimp only [Function.comp_apply]; rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
    refine squeeze_zero_norm (fun i ↦ ?_) hzero
    have hrR : 0 < rs i * R := mul_pos (hrs i) hR
    let g : ParabolicSpace n → ℝ := fun p ↦ f (blowUp a (rs i) p)
    have hg_supp : support g ⊆ Q (rs i * R) := fun p hp ↦ by
      have hmem : p ∈ blowUp a (rs i) ⁻¹' Q₀ R :=
        hf_sub (subset_tsupport f (mem_support.2 hp))
      rwa [hQ_pre (hrs i) hR] at hmem
    have hint_map_μ : ∫ p, f p ∂Measure.map (blowUp a (rs i)) μ = ∫ p, g p ∂μ :=
      integral_map (continuous_blowUp a (rs i)).measurable.aemeasurable
        f.continuous.aestronglyMeasurable
    have hint_map_B : ∫ p, f p ∂Measure.map (blowUp a (rs i)) (μ.restrict B) =
        ∫ p, g p ∂μ.restrict B :=
      integral_map (continuous_blowUp a (rs i)).measurable.aemeasurable
        f.continuous.aestronglyMeasurable
    rw [Real.norm_eq_abs, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
      abs_of_nonneg (NNReal.coe_nonneg _), hint_map_μ, hint_map_B]
    have hg_int : Integrable g μ := by
      have hdom : Integrable ((Q (rs i * R)).indicator fun _ ↦ Mf) μ :=
        (integrableOn_const (hs := (hQ_fin _ hrR).ne)).integrable_indicator (hQ_meas _ hrR)
      refine hdom.mono' (f.continuous.comp (continuous_blowUp a (rs i))).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      by_cases hp : p ∈ Q (rs i * R)
      · simp only [hp, indicator_of_mem]
        exact BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction _
      · simp [hp, notMem_support.1 fun h ↦ hp (hg_supp h)]
    have hsplit : ∫ p, g p ∂μ - ∫ p, g p ∂μ.restrict B = ∫ p, g p ∂μ.restrict Bᶜ := by
      linarith [integral_add_compl₀ hB hg_int]
    rw [hsplit]
    have hbound_int : |∫ p, g p ∂μ.restrict Bᶜ| ≤ Mf * (μ (Q (rs i * R) \ B)).toReal := by
      calc |∫ p, g p ∂μ.restrict Bᶜ|
          ≤ ∫ p, |g p| ∂μ.restrict Bᶜ := abs_integral_le_integral_abs
        _ ≤ ∫ p, (Q (rs i * R)).indicator (fun _ ↦ Mf) p ∂μ.restrict Bᶜ := by
            refine integral_mono hg_int.restrict.abs ?_ fun p ↦ ?_
            · have hdom_Q : Integrable ((Q (rs i * R)).indicator fun _ ↦ Mf) μ :=
                (integrableOn_const (C := Mf) (hs := (hQ_fin _ hrR).ne)).integrable_indicator
                  (hQ_meas _ hrR)
              exact hdom_Q.restrict
            · by_cases hp : p ∈ Q (rs i * R)
              · simp only [hp, indicator_of_mem, ← Real.norm_eq_abs]
                exact BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction _
              · simp [hp, notMem_support.1 fun h ↦ hp (hg_supp h)]
        _ = Mf * (μ (Q (rs i * R) \ B)).toReal := by
            rw [integral_indicator (hQ_meas _ hrR), setIntegral_const, smul_eq_mul,
              Measure.real_def, Measure.restrict_apply (hQ_meas _ hrR), Set.sdiff_eq, mul_comm]
    calc (cs i : ℝ) * |∫ p, g p ∂μ.restrict Bᶜ|
        ≤ (cs i : ℝ) * (Mf * (μ (Q (rs i * R) \ B)).toReal) :=
          mul_le_mul_of_nonneg_left hbound_int (NNReal.coe_nonneg _)
      _ = Mf * ((cs i : ℝ) * (μ (Q (rs i * R) \ B)).toReal) := by ring
  ext ν
  simp only [mem_tangentMeasures_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hνloc ↦ exists_congr fun cs ↦
    exists_congr fun rs ↦ and_congr_right fun _ ↦ and_congr_right fun hrs ↦
      and_congr_right fun hrs0 ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have : IsLocallyFiniteMeasure ν := hνloc
    have hbdd : ∀ R > 0,
        limsup (fun i ↦ (cs i : ℝ≥0∞) * μ (Q (rs i * R))) atTop < ⊤ := fun R hR ↦ by
      have hlim_ball := limsup_smul_closedBall_lt_top_of_tendstoVague hrs hv (κ * R)
      have hlim_B : limsup (fun i ↦ (cs i : ℝ≥0∞) * (μ.restrict B) (Q (rs i * R))) atTop < ⊤ := by
        refine (limsup_le_limsup (Eventually.of_forall fun i ↦ ?_)).trans_lt hlim_ball
        gcongr
        exact (hQ_out _ (mul_pos (hrs i) hR)).trans_eq (by ring_nf)
      have hhalf : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (Q r \ B) / μ (Q r) < (1 / 2 : ℝ≥0∞) :=
        hdens.eventually (gt_mem_nhds (by norm_num))
      have hrsR : Tendsto (fun i ↦ rs i * R) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨by simpa using hrs0.mul_const R,
          Eventually.of_forall fun i ↦ mul_pos (hrs i) hR⟩
      have hev_le : ∀ᶠ i in atTop, (cs i : ℝ≥0∞) * μ (Q (rs i * R)) ≤
          2 * ((cs i : ℝ≥0∞) * (μ.restrict B) (Q (rs i * R))) := by
        filter_upwards [hrsR.eventually hhalf] with i hi
        have hrR : 0 < rs i * R := mul_pos (hrs i) hR
        have hpos : 0 < μ (Q (rs i * R)) :=
          ((Measure.mem_support_iff_forall a).1 ha _ (ball_mem_nhds a hrR)).trans_le
            (measure_mono (hQ_in _ hrR))
        have hfin : μ (Q (rs i * R)) ≠ ⊤ := (hQ_fin _ hrR).ne
        have hdiff_le : μ (Q (rs i * R) \ B) ≤ (1 / 2) * μ (Q (rs i * R)) :=
          ((ENNReal.div_lt_iff (Or.inl hpos.ne') (Or.inl hfin)).1 hi).le
        have hpart : μ (Q (rs i * R)) =
            (μ.restrict B) (Q (rs i * R)) + μ (Q (rs i * R) \ B) := by
          rw [Measure.restrict_apply (hQ_meas _ hrR)]
          exact (measure_inter_add_sdiff₀ (Q (rs i * R)) hB).symm
        have hfin1 : (μ.restrict B) (Q (rs i * R)) ≠ ⊤ :=
          ne_top_of_le_ne_top hfin (Measure.restrict_le_self _)
        have hfin2 : μ (Q (rs i * R) \ B) ≠ ⊤ :=
          ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)
        have h2 : μ (Q (rs i * R)) ≤ 2 * (μ.restrict B) (Q (rs i * R)) := by
          have hreal := congr_arg ENNReal.toReal hpart
          rw [ENNReal.toReal_add hfin1 hfin2] at hreal
          have hdiff_real :
              (μ (Q (rs i * R) \ B)).toReal ≤ (1 / 2) * (μ (Q (rs i * R))).toReal := by
            simpa [ENNReal.toReal_mul] using
              ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfin) hdiff_le
          rw [← ENNReal.toReal_le_toReal hfin (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin1),
            ENNReal.toReal_mul, ENNReal.toReal_ofNat]
          linarith
        calc (cs i : ℝ≥0∞) * μ (Q (rs i * R))
            ≤ (cs i : ℝ≥0∞) * (2 * (μ.restrict B) (Q (rs i * R))) := by gcongr
          _ = 2 * ((cs i : ℝ≥0∞) * (μ.restrict B) (Q (rs i * R))) := by ring
      refine (limsup_le_limsup hev_le).trans_lt ?_
      have htop_bound : limsup (fun i ↦ 2 * ((cs i : ℝ≥0∞) * (μ.restrict B) (Q (rs i * R)))) atTop ≤
          2 * (limsup (fun i ↦ (cs i : ℝ≥0∞) * (μ.restrict B) (Q (rs i * R))) atTop + 1) := by
        refine limsup_le_of_le ⟨0, fun _ _ ↦ bot_le⟩ ?_
        filter_upwards [eventually_lt_of_limsup_lt
          (ENNReal.lt_add_right hlim_B.ne one_ne_zero)] with i hi
        exact mul_le_mul_of_nonneg_left hi.le bot_le
      exact htop_bound.trans_lt
        (ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨hlim_B, ENNReal.one_lt_top⟩))
    exact fun f ↦ by
      simpa only [add_sub_cancel, add_zero] using (hv f).add (hdiff_vague hrs hrs0 hbdd f)
  · have : IsLocallyFiniteMeasure ν := hνloc
    have hbdd : ∀ R > 0,
        limsup (fun i ↦ (cs i : ℝ≥0∞) * μ (Q (rs i * R))) atTop < ⊤ := fun R hR ↦ by
      have hlim_ball := limsup_smul_closedBall_lt_top_of_tendstoVague hrs hv (κ * R)
      refine (limsup_le_limsup (Eventually.of_forall fun i ↦ ?_)).trans_lt hlim_ball
      gcongr
      exact (hQ_out _ (mul_pos (hrs i) hR)).trans_eq (by ring_nf)
    exact fun f ↦ by
      simpa only [sub_sub_cancel, sub_zero] using (hv f).sub (hdiff_vague hrs hrs0 hbdd f)

/-- **Restriction invariance of parabolic tangent measures**: if `μ` is a locally finite Borel
measure on `ParabolicSpace n`, `B` is `μ`-null-measurable, `a ∈ μ.support`, and
`μ (closedBall a r \ B) / μ (closedBall a r) → 0` as `r → 0⁺`, then
`tangentMeasures (μ.restrict B) a = tangentMeasures μ a`. -/
theorem tangentMeasures_restrict_eq {μ : Measure (ParabolicSpace n)} [IsLocallyFiniteMeasure μ]
    {B : Set (ParabolicSpace n)} (hB : NullMeasurableSet B μ) {a : ParabolicSpace n}
    (ha : a ∈ μ.support)
    (hdens : Tendsto (fun r ↦ μ (closedBall a r \ B) / μ (closedBall a r)) (𝓝[>] 0) (𝓝 0)) :
    tangentMeasures (μ.restrict B) a = tangentMeasures μ a :=
  tangentMeasures_restrict_eq_of_scaleFamily hB ha (closedBall 0) (closedBall a) 1
    (fun _ _ ↦ measurableSet_closedBall) (fun _ _ ↦ ball_subset_closedBall)
    (fun ρ _ ↦ by simp) (fun _ _ ↦ Subset.rfl)
    (fun {r R} hr _ ↦ by rw [preimage_blowUp_closedBall a hr 0 R, dilate_zero_right, add_zero])
    hdens

/-- Measurable-set specialization of `tangentMeasures_restrict_eq`. -/
theorem tangentMeasures_restrict_eq_of_measurableSet {μ : Measure (ParabolicSpace n)}
    [IsLocallyFiniteMeasure μ] {B : Set (ParabolicSpace n)} (hB : MeasurableSet B)
    {a : ParabolicSpace n} (ha : a ∈ μ.support)
    (hdens : Tendsto (fun r ↦ μ (closedBall a r \ B) / μ (closedBall a r)) (𝓝[>] 0) (𝓝 0)) :
    tangentMeasures (μ.restrict B) a = tangentMeasures μ a :=
  tangentMeasures_restrict_eq hB.nullMeasurableSet ha hdens

/-- Parabolic-box variant of `tangentMeasures_restrict_eq`: if the complementary density vanishes
along closed parabolic boxes `toProd ⁻¹' (closedBall a.x r ×ˢ Icc (a.t - r ^ 2) (a.t + r ^ 2))`,
then `tangentMeasures (μ.restrict B) a = tangentMeasures μ a`. -/
theorem tangentMeasures_restrict_eq_of_parabolicBox {μ : Measure (ParabolicSpace n)}
    [IsLocallyFiniteMeasure μ] {B : Set (ParabolicSpace n)} (hB : NullMeasurableSet B μ)
    {a : ParabolicSpace n} (ha : a ∈ μ.support)
    (hdens : Tendsto (fun r ↦
      μ ((toProd ⁻¹' (closedBall a.x r ×ˢ Icc (a.t - r ^ 2) (a.t + r ^ 2))) \ B) /
        μ (toProd ⁻¹' (closedBall a.x r ×ˢ Icc (a.t - r ^ 2) (a.t + r ^ 2)))) (𝓝[>] 0) (𝓝 0)) :
    tangentMeasures (μ.restrict B) a = tangentMeasures μ a := by
  have hdens' : Tendsto (fun r ↦
      μ ((toProd ⁻¹' parabolicBox a.toProd r) \ B) /
        μ (toProd ⁻¹' parabolicBox a.toProd r)) (𝓝[>] 0) (𝓝 0) :=
    hdens.congr fun r ↦ by rw [parabolicBox_def, toProd_fst, toProd_snd]
  exact tangentMeasures_restrict_eq_of_scaleFamily hB ha
    (fun R ↦ toProd ⁻¹' parabolicBox 0 R)
    (fun ρ ↦ toProd ⁻¹' parabolicBox a.toProd ρ) √2
    (fun ρ _ ↦ measurable_toProd (measurableSet_parabolicBox a.toProd ρ))
    (fun ρ _ ↦ ball_subset_closedBall.trans (closedBall_subset_parabolicBox_preimage a ρ))
    (fun ρ hρ ↦ parabolicBox_preimage_subset_closedBall a hρ.le)
    (fun R _ ↦ by
      have h0 : (0 : ParabolicSpace n).toProd = 0 := rfl
      exact h0 ▸ closedBall_subset_parabolicBox_preimage (0 : ParabolicSpace n) R)
    (fun {r R} hr _ ↦ preimage_blowUp_parabolicBox_zero a hr R) hdens'

private lemma ennreal_edist_eq_ofReal_abs_sub {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    edist a b = ENNReal.ofReal |a.toReal - b.toReal| := by
  lift a to ℝ≥0 using ha; lift b to ℝ≥0 using hb
  rw [ENNReal.edist_coe, ENNReal.coe_toReal, ENNReal.coe_toReal, ← Real.dist_eq]
  exact edist_dist (a : ℝ) (b : ℝ)

/-- **Radon–Nikodym invariance of parabolic tangent measures**: if `μ` and `ν` are locally finite
Borel measures on `ParabolicSpace n` with `ν ≪ μ`, then
`tangentMeasures ν a = tangentMeasures μ a` for `ν`-almost every `a ∈ ParabolicSpace n`. -/
theorem ae_tangentMeasures_eq_of_absolutelyContinuous
    {μ ν : Measure (ParabolicSpace n)} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (hνμ : ν ≪ μ) :
    ∀ᵐ a ∂ν, tangentMeasures ν a = tangentMeasures μ a := by
  let μP : Measure (ParabolicProd n) := Measure.map measurableEquivProd μ
  let νP : Measure (ParabolicProd n) := Measure.map measurableEquivProd ν
  have hμP_loc : IsLocallyFiniteMeasure μP := ⟨fun q ↦ by
    obtain ⟨U, hU, hfin⟩ := μ.finiteAt_nhds (ofProd q)
    refine ⟨ofProd ⁻¹' U, continuous_ofProd.continuousAt.preimage_mem_nhds hU, ?_⟩
    rw [MeasurableEquiv.map_apply]; convert hfin using 2; ext p; simp⟩
  have hνP_loc : IsLocallyFiniteMeasure νP := ⟨fun q ↦ by
    obtain ⟨U, hU, hfin⟩ := ν.finiteAt_nhds (ofProd q)
    refine ⟨ofProd ⁻¹' U, continuous_ofProd.continuousAt.preimage_mem_nhds hU, ?_⟩
    rw [MeasurableEquiv.map_apply]; convert hfin using 2; ext p; simp⟩
  have hν_eq : ν = μ.withDensity (ν.rnDeriv μ) := (Measure.withDensity_rnDeriv_eq ν μ hνμ).symm
  have hpos_ae : ∀ᵐ a ∂ν, 0 < ν.rnDeriv μ a := by
    let S : Set (ParabolicSpace n) := {a | ¬ 0 < ν.rnDeriv μ a}
    have hm : MeasurableSet S := (measurableSet_lt measurable_const (ν.measurable_rnDeriv μ)).compl
    change ν S = 0
    have heval := congr_arg (fun m : Measure (ParabolicSpace n) ↦ m S) hν_eq
    rw [heval, withDensity_apply _ hm]
    exact setLIntegral_eq_zero hm fun a ha ↦ nonpos_iff_eq_zero.1 (not_lt.1 ha)
  have hlt_top_μ : ∀ᵐ a ∂μ, ν.rnDeriv μ a < ⊤ := Measure.rnDeriv_lt_top ν μ
  have hrn_eq : νP.rnDeriv μP ∘ measurableEquivProd =ᵐ[μ] ν.rnDeriv μ := by
    have hwd : ν = μ.withDensity (νP.rnDeriv μP ∘ measurableEquivProd) := by
      have hνP_ac : νP ≪ μP := Measure.AbsolutelyContinuous.map hνμ measurableEquivProd.measurable
      have h1 := (Measure.withDensity_rnDeriv_eq νP μP hνP_ac).symm
      ext s hs
      have h2 := congr_arg (fun m : Measure (ParabolicProd n) ↦
        m (measurableEquivProd.symm ⁻¹' s)) h1
      have hpre : measurableEquivProd ⁻¹' (measurableEquivProd.symm ⁻¹' s) = s := by ext p; simp
      rw [MeasurableEquiv.map_apply, hpre,
        withDensity_apply _ (measurableEquivProd.symm.measurable hs)] at h2
      rw [h2, withDensity_apply _ hs]
      have hchg := setLIntegral_map (measurableEquivProd.symm.measurable hs)
        (νP.measurable_rnDeriv μP) measurableEquivProd.measurable (μ := μ)
      simpa [hpre, Function.comp_def] using hchg
    exact (Measure.rnDeriv_withDensity μ ((νP.measurable_rnDeriv μP).comp
      measurableEquivProd.measurable)).symm.trans (hwd ▸ Filter.EventuallyEq.rfl)
  have hosc_μ : ∀ᵐ a ∂μ, Tendsto (fun r ↦
      (∫⁻ p in toProd ⁻¹' parabolicBox a.toProd r,
        edist (ν.rnDeriv μ p) (ν.rnDeriv μ a) ∂μ) /
        μ (toProd ⁻¹' parabolicBox a.toProd r)) (𝓝[>] 0) (𝓝 0) := by
    have hosc_P := ae_tendsto_lintegral_edist_rnDeriv_parabolicBox νP μP
    have hpull_P : ∀ᵐ a ∂μ, Tendsto (fun r ↦
        (∫⁻ y in parabolicBox (measurableEquivProd a) r,
          edist (νP.rnDeriv μP y) (νP.rnDeriv μP (measurableEquivProd a)) ∂μP) /
          μP (parabolicBox (measurableEquivProd a) r)) (𝓝[>] 0) (𝓝 0) := by
      rw [ae_iff] at hosc_P ⊢
      have hmap0 : μ (measurableEquivProd ⁻¹' {q | ¬ Tendsto (fun r ↦
          (∫⁻ y in parabolicBox q r, edist (νP.rnDeriv μP y) (νP.rnDeriv μP q) ∂μP) /
            μP (parabolicBox q r)) (𝓝[>] 0) (𝓝 0)}) = 0 := by
        rw [← MeasurableEquiv.map_apply]; exact hosc_P
      exact hmap0
    filter_upwards [hpull_P, hrn_eq] with a ha hfa
    refine ha.congr fun r ↦ ?_
    have hbox_meas := measurableSet_parabolicBox (measurableEquivProd a) r
    have hμ_eq : μP (parabolicBox (measurableEquivProd a) r) =
        μ (toProd ⁻¹' parabolicBox a.toProd r) := by
      rw [MeasurableEquiv.map_apply]; rfl
    have hlint_eq : (∫⁻ y in parabolicBox (measurableEquivProd a) r,
        edist (νP.rnDeriv μP y) (νP.rnDeriv μP (measurableEquivProd a)) ∂μP) =
        ∫⁻ p in toProd ⁻¹' parabolicBox a.toProd r,
          edist (ν.rnDeriv μ p) (ν.rnDeriv μ a) ∂μ := by
      have hm : Measurable (fun y ↦
          edist (νP.rnDeriv μP y) (νP.rnDeriv μP (measurableEquivProd a))) := by
        let c₀ := νP.rnDeriv μP (measurableEquivProd a)
        have h_eq : (fun y ↦ edist (νP.rnDeriv μP y) c₀) =
            fun y ↦ max (νP.rnDeriv μP y - c₀) (c₀ - νP.rnDeriv μP y) :=
          funext fun y ↦ ENNReal.edist_eq_max _ _
        rw [h_eq]
        exact ((νP.measurable_rnDeriv μP).sub measurable_const).max
          (measurable_const.sub (νP.measurable_rnDeriv μP))
      rw [setLIntegral_map hbox_meas hm measurableEquivProd.measurable]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hrn_eq] with p hfp
      dsimp only [Function.comp_apply] at hfp hfa
      rw [hfp, hfa]
    rw [hμ_eq, hlint_eq]
  filter_upwards [hpos_ae, hνμ.ae_le hlt_top_μ, hνμ.ae_le hosc_μ, ν.support_mem_ae]
    with a ha_pos ha_lt ha_osc ha_supp
  have ha_μ_supp : a ∈ μ.support := hνμ.support_mono ha_supp
  let w : ℝ≥0 := (ν.rnDeriv μ a).toNNReal
  have hw_pos : 0 < w := ENNReal.toNNReal_pos ha_pos.ne' ha_lt.ne
  have hw_real : (w : ℝ) = (ν.rnDeriv μ a).toReal := rfl
  let Q : ℝ → Set (ParabolicSpace n) := fun ρ ↦ toProd ⁻¹' parabolicBox a.toProd ρ
  have hQ_meas : ∀ ρ, MeasurableSet (Q ρ) :=
    fun ρ ↦ measurable_toProd (measurableSet_parabolicBox a.toProd ρ)
  have hQ_fin : ∀ ρ ≥ 0, μ (Q ρ) < ⊤ := fun ρ hρ ↦
    (measure_mono (parabolicBox_preimage_subset_closedBall a hρ)).trans_lt
      (isCompact_closedBall a (√2 * ρ)).measure_lt_top
  have hg_loc : LocallyIntegrable (fun p ↦ (ν.rnDeriv μ p).toReal) μ := fun x ↦
    let ⟨U, hU, hνU⟩ := ν.finiteAt_nhds x
    ⟨U, hU, Measure.integrableOn_toReal_rnDeriv hνU.ne⟩
  have hdiff_vague : ∀ {cs : ℕ → ℝ≥0} {rs : ℕ → ℝ}, (∀ i, 0 < rs i) → Tendsto rs atTop (𝓝 0) →
      (∀ R > 0, limsup (fun i ↦ (cs i : ℝ≥0∞) * μ (Q (rs i * R))) atTop < ⊤) →
      ∀ f : C_c(ParabolicSpace n, ℝ),
        Tendsto (fun i ↦ ∫ p, f p ∂(cs i • Measure.map (blowUp a (rs i)) ν) -
          ∫ p, f p ∂((cs i * w) • Measure.map (blowUp a (rs i)) μ)) atTop (𝓝 0) := by
    intro cs rs hrs hrs0 hbdd f
    obtain ⟨R₀, hR₀⟩ := f.hasCompactSupport.isBounded.subset_closedBall (0 : ParabolicSpace n)
    let R : ℝ := max R₀ 1
    have hR : 0 < R := lt_max_of_lt_right zero_lt_one
    have hf_sub : tsupport f ⊆ toProd ⁻¹' parabolicBox 0 R := by
      have h0 : (0 : ParabolicSpace n).toProd = 0 := rfl
      exact (hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))).trans
        (h0 ▸ closedBall_subset_parabolicBox_preimage (0 : ParabolicSpace n) R)
    let Mf : ℝ := ‖f.toBoundedContinuousFunction‖
    let M : ℝ≥0∞ := limsup (fun i ↦ (cs i : ℝ≥0∞) * μ (Q (rs i * R))) atTop + 1
    have hM_lt : M < ⊤ := ENNReal.add_lt_top.2 ⟨hbdd R hR, ENNReal.one_lt_top⟩
    have hev_bdd : ∀ᶠ i in atTop, (cs i : ℝ≥0∞) * μ (Q (rs i * R)) < M :=
      eventually_lt_of_limsup_lt (ENNReal.lt_add_right (hbdd R hR).ne one_ne_zero)
    have hrsR : Tendsto (fun i ↦ rs i * R) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using hrs0.mul_const R,
        Eventually.of_forall fun i ↦ mul_pos (hrs i) hR⟩
    let E : ℝ → ℝ≥0∞ := fun ρ ↦ ∫⁻ p in Q ρ, edist (ν.rnDeriv μ p) (ν.rnDeriv μ a) ∂μ
    have hprod_lim : Tendsto (fun i ↦ M * (E (rs i * R) / μ (Q (rs i * R)))) atTop (𝓝 0) :=
      by simpa using ENNReal.Tendsto.const_mul (ha_osc.comp hrsR) (Or.inr hM_lt.ne)
    have hprod_le : ∀ᶠ i in atTop, (cs i : ℝ≥0∞) * E (rs i * R) ≤
        M * (E (rs i * R) / μ (Q (rs i * R))) := by
      filter_upwards [hev_bdd] with i hi
      have hfin : μ (Q (rs i * R)) ≠ ⊤ := (hQ_fin _ (mul_pos (hrs i) hR).le).ne
      rcases eq_or_ne (μ (Q (rs i * R))) 0 with h0 | hpos
      · have hE0 : E (rs i * R) = 0 := by simp [E, Measure.restrict_eq_zero.2 h0]
        simp [hE0]
      · calc (cs i : ℝ≥0∞) * E (rs i * R)
            = ((cs i : ℝ≥0∞) * μ (Q (rs i * R))) * (E (rs i * R) / μ (Q (rs i * R))) := by
              rw [mul_assoc, ENNReal.mul_div_cancel hpos hfin]
          _ ≤ M * (E (rs i * R) / μ (Q (rs i * R))) :=
              mul_le_mul_of_nonneg_right hi.le bot_le
    have henn_lim : Tendsto (fun i ↦ (cs i : ℝ≥0∞) * E (rs i * R)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod_lim
        (Eventually.of_forall fun _ ↦ bot_le) hprod_le
    have hzero : Tendsto (fun i ↦ Mf * ((cs i : ℝ) * (E (rs i * R)).toReal)) atTop (𝓝 0) := by
      have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp henn_lim).const_mul Mf
      rw [ENNReal.toReal_zero, mul_zero] at h1
      refine h1.congr fun i ↦ ?_
      dsimp only [Function.comp_apply]; rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
    refine squeeze_zero_norm (fun i ↦ ?_) hzero
    have hrR : 0 < rs i * R := mul_pos (hrs i) hR
    let g : ParabolicSpace n → ℝ := fun p ↦ f (blowUp a (rs i) p)
    have hg_supp : support g ⊆ Q (rs i * R) := fun p hp ↦ by
      have hmem : p ∈ blowUp a (rs i) ⁻¹' (toProd ⁻¹' parabolicBox 0 R) :=
        hf_sub (subset_tsupport f (mem_support.2 hp))
      rwa [preimage_blowUp_parabolicBox_zero a (hrs i) R] at hmem
    have hQ_comp_sub : Q (rs i * R) ⊆ closedBall a (√2 * (rs i * R)) :=
      parabolicBox_preimage_subset_closedBall a hrR.le
    have hrn_int_Q : IntegrableOn (fun p ↦ (ν.rnDeriv μ p).toReal) (Q (rs i * R)) μ :=
      (hg_loc.integrableOn_isCompact (isCompact_closedBall a _)).mono_set hQ_comp_sub
    have hE_eq : E (rs i * R) =
        ENNReal.ofReal (∫ p in Q (rs i * R), |(ν.rnDeriv μ p).toReal - w| ∂μ) := by
      have hdiff_int : IntegrableOn (fun p ↦ |(ν.rnDeriv μ p).toReal - w|) (Q (rs i * R)) μ :=
        (hrn_int_Q.sub (integrableOn_const (hs := (hQ_fin _ hrR.le).ne))).abs
      rw [ofReal_integral_eq_lintegral_ofReal hdiff_int (ae_of_all _ fun _ ↦ abs_nonneg _)]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hlt_top_μ] with p hp_lt
      exact ennreal_edist_eq_ofReal_abs_sub hp_lt.ne ha_lt.ne
    have hE_toReal : (E (rs i * R)).toReal =
        ∫ p in Q (rs i * R), |(ν.rnDeriv μ p).toReal - w| ∂μ := by
      rw [hE_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
    have hint_map_ν : ∫ p, f p ∂Measure.map (blowUp a (rs i)) ν = ∫ p, g p ∂ν :=
      integral_map (continuous_blowUp a (rs i)).measurable.aemeasurable
        f.continuous.aestronglyMeasurable
    have hint_map_μ : ∫ p, f p ∂Measure.map (blowUp a (rs i)) μ = ∫ p, g p ∂μ :=
      integral_map (continuous_blowUp a (rs i)).measurable.aemeasurable
        f.continuous.aestronglyMeasurable
    rw [Real.norm_eq_abs, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul, NNReal.coe_mul,
      hint_map_ν, hint_map_μ]
    have hint_ν : ∫ p, g p ∂ν = ∫ p in Q (rs i * R), (ν.rnDeriv μ p).toReal * g p ∂μ := by
      conv_lhs => rw [hν_eq]
      rw [integral_withDensity_eq_integral_toReal_smul (ν.measurable_rnDeriv μ) hlt_top_μ]
      simp only [smul_eq_mul]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_
      simp [notMem_support.1 fun h ↦ hp (hg_supp h)]
    have hint_μ : (w : ℝ) * ∫ p, g p ∂μ = ∫ p in Q (rs i * R), (w : ℝ) * g p ∂μ := by
      rw [← integral_const_mul]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_
      simp [notMem_support.1 fun h ↦ hp (hg_supp h)]
    have hg_meas : AEStronglyMeasurable g (μ.restrict (Q (rs i * R))) :=
      (f.continuous.comp (continuous_blowUp a (rs i))).aestronglyMeasurable.restrict
    have hg_le : ∀ p, ‖g p‖ ≤ Mf := fun p ↦
      BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction _
    have h1 : IntegrableOn (fun p ↦ (ν.rnDeriv μ p).toReal * g p) (Q (rs i * R)) μ := by
      refine (hrn_int_Q.const_mul Mf).mono' (hrn_int_Q.aestronglyMeasurable.mul hg_meas)
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]
      exact mul_le_mul_of_nonneg_right (hg_le p) ENNReal.toReal_nonneg
    have h2 : IntegrableOn (fun p ↦ (w : ℝ) * g p) (Q (rs i * R)) μ := by
      refine (integrableOn_const (C := (w : ℝ) * Mf) (hs := (hQ_fin _ hrR.le).ne)).mono'
        (aestronglyMeasurable_const.mul hg_meas) (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NNReal.coe_nonneg w)]
      exact mul_le_mul_of_nonneg_left (hg_le p) (NNReal.coe_nonneg w)
    have hrw_sub : (cs i : ℝ) * ∫ p, g p ∂ν - ((cs i : ℝ) * (w : ℝ)) * ∫ p, g p ∂μ =
        (cs i : ℝ) * (∫ p in Q (rs i * R), ((ν.rnDeriv μ p).toReal - w) * g p ∂μ) := by
      rw [mul_assoc, hint_ν, hint_μ, ← mul_sub, ← integral_sub h1 h2]
      congr 1; refine setIntegral_congr_fun (hQ_meas _) fun p _ ↦ by ring
    rw [hrw_sub, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _), hE_toReal]
    have hbound : |∫ p in Q (rs i * R), ((ν.rnDeriv μ p).toReal - w) * g p ∂μ| ≤
        Mf * ∫ p in Q (rs i * R), |(ν.rnDeriv μ p).toReal - w| ∂μ := by
      have hdiff_int : IntegrableOn (fun p ↦ |(ν.rnDeriv μ p).toReal - w|) (Q (rs i * R)) μ :=
        (hrn_int_Q.sub (integrableOn_const (hs := (hQ_fin _ hrR.le).ne))).abs
      calc |∫ p in Q (rs i * R), ((ν.rnDeriv μ p).toReal - w) * g p ∂μ|
          ≤ ∫ p in Q (rs i * R), |((ν.rnDeriv μ p).toReal - w) * g p| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ p in Q (rs i * R), Mf * |(ν.rnDeriv μ p).toReal - w| ∂μ := by
            have hsub_abs : Integrable (fun p ↦ |((ν.rnDeriv μ p).toReal - w) * g p|)
                (μ.restrict (Q (rs i * R))) := by
              refine Integrable.congr (h1.sub h2).abs (ae_of_all _ fun p ↦ ?_)
              dsimp only [Pi.sub_apply]; ring_nf
            refine integral_mono hsub_abs (hdiff_int.const_mul Mf) fun p ↦ ?_
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hg_le p) (abs_nonneg _)
        _ = Mf * ∫ p in Q (rs i * R), |(ν.rnDeriv μ p).toReal - w| ∂μ := integral_const_mul _ _
    calc (cs i : ℝ) * |∫ p in Q (rs i * R), ((ν.rnDeriv μ p).toReal - w) * g p ∂μ|
        ≤ (cs i : ℝ) * (Mf * ∫ p in Q (rs i * R), |(ν.rnDeriv μ p).toReal - w| ∂μ) :=
          mul_le_mul_of_nonneg_left hbound (NNReal.coe_nonneg _)
      _ = Mf * ((cs i : ℝ) * ∫ p in Q (rs i * R), |(ν.rnDeriv μ p).toReal - w| ∂μ) := by ring
  ext σ
  simp only [mem_tangentMeasures_iff]
  refine and_congr_right fun hσ0 ↦ and_congr_right fun hσloc ↦ ⟨?_, ?_⟩
  · rintro ⟨cs, rs, hcs, hrs, hrs0, hv⟩
    have : IsLocallyFiniteMeasure σ := hσloc
    have hbdd : ∀ R > 0, limsup (fun i ↦ (cs i : ℝ≥0∞) * μ (Q (rs i * R))) atTop < ⊤ := by
      intro R hR
      have hlim_ball := limsup_smul_closedBall_lt_top_of_tendstoVague hrs hv (√2 * R)
      have hlim_ν : limsup (fun i ↦ (cs i : ℝ≥0∞) * ν (Q (rs i * R))) atTop < ⊤ := by
        refine (limsup_le_limsup (Eventually.of_forall fun i ↦ ?_)).trans_lt hlim_ball
        gcongr
        exact (parabolicBox_preimage_subset_closedBall a (mul_pos (hrs i) hR).le).trans_eq
          (by rw [← mul_assoc, mul_comm √2 (rs i), mul_assoc])
      let E : ℝ → ℝ≥0∞ := fun ρ ↦ ∫⁻ p in Q ρ, edist (ν.rnDeriv μ p) (ν.rnDeriv μ a) ∂μ
      have hhalf : ∀ᶠ r in 𝓝[>] (0 : ℝ), E r / μ (Q r) < (w : ℝ≥0∞) / 2 :=
        ha_osc.eventually (gt_mem_nhds (ENNReal.div_pos (ENNReal.coe_pos.2 hw_pos).ne' (by simp)))
      have hrsR : Tendsto (fun i ↦ rs i * R) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨by simpa using hrs0.mul_const R,
          Eventually.of_forall fun i ↦ mul_pos (hrs i) hR⟩
      have hev_le : ∀ᶠ i in atTop,
          ((w : ℝ≥0∞) / 2) * ((cs i : ℝ≥0∞) * μ (Q (rs i * R))) ≤
            (cs i : ℝ≥0∞) * ν (Q (rs i * R)) := by
        filter_upwards [hrsR.eventually hhalf] with i hi
        have hrR : 0 < rs i * R := mul_pos (hrs i) hR
        have hpos : 0 < μ (Q (rs i * R)) :=
          (((Measure.mem_support_iff_forall a).1 ha_μ_supp _ (ball_mem_nhds a hrR)).trans_le
            (measure_mono ball_subset_closedBall)).trans_le
            (measure_mono (closedBall_subset_parabolicBox_preimage a _))
        have hfin : μ (Q (rs i * R)) ≠ ⊤ := (hQ_fin _ hrR.le).ne
        have hE_le : E (rs i * R) ≤ ((w : ℝ≥0∞) / 2) * μ (Q (rs i * R)) :=
          ((ENNReal.div_lt_iff (Or.inl hpos.ne') (Or.inl hfin)).1 hi).le
        have hν_Q : ν (Q (rs i * R)) = ∫⁻ p in Q (rs i * R), ν.rnDeriv μ p ∂μ := by
          conv_lhs => rw [hν_eq]
          exact withDensity_apply _ (hQ_meas _)
        have hw_Q : (w : ℝ≥0∞) * μ (Q (rs i * R)) ≤ ν (Q (rs i * R)) + E (rs i * R) := by
          have hw_coe : (w : ℝ≥0∞) = ν.rnDeriv μ a := ENNReal.coe_toNNReal ha_lt.ne
          rw [hw_coe, ← setLIntegral_const, hν_Q,
            ← lintegral_add_left (ν.measurable_rnDeriv μ)]
          exact lintegral_mono fun p ↦
            (ENNReal.le_add_edist _ _).trans_eq (by rw [edist_comm, add_comm])
        have hw_half : ((w : ℝ≥0∞) / 2) * μ (Q (rs i * R)) ≤ ν (Q (rs i * R)) := by
          have hsum_le : (w : ℝ≥0∞) * μ (Q (rs i * R)) ≤
              ν (Q (rs i * R)) + ((w : ℝ≥0∞) / 2) * μ (Q (rs i * R)) :=
            hw_Q.trans (add_le_add le_rfl hE_le)
          have htwo : (w : ℝ≥0∞) * μ (Q (rs i * R)) =
              ((w : ℝ≥0∞) / 2) * μ (Q (rs i * R)) + ((w : ℝ≥0∞) / 2) * μ (Q (rs i * R)) := by
            rw [← add_mul, ENNReal.add_halves]
          rw [htwo] at hsum_le
          exact (ENNReal.add_le_add_iff_right
            (ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.coe_ne_top (by simp)) hfin)).1 hsum_le
        calc ((w : ℝ≥0∞) / 2) * ((cs i : ℝ≥0∞) * μ (Q (rs i * R)))
            = (cs i : ℝ≥0∞) * (((w : ℝ≥0∞) / 2) * μ (Q (rs i * R))) := by ring
          _ ≤ (cs i : ℝ≥0∞) * ν (Q (rs i * R)) := by gcongr
      let c₀ : ℝ≥0∞ := (w : ℝ≥0∞) / 2
      have hc₀_pos : c₀ ≠ 0 := ENNReal.div_ne_zero.2 ⟨ENNReal.coe_ne_zero.2 hw_pos.ne', by simp⟩
      have hc₀_top : c₀ ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top (by simp)
      have hev_div : ∀ᶠ i in atTop, (cs i : ℝ≥0∞) * μ (Q (rs i * R)) ≤
          c₀⁻¹ * (limsup (fun j ↦ (cs j : ℝ≥0∞) * ν (Q (rs j * R))) atTop + 1) := by
        filter_upwards [hev_le, eventually_lt_of_limsup_lt
          (ENNReal.lt_add_right hlim_ν.ne one_ne_zero)] with i hi1 hi2
        calc (cs i : ℝ≥0∞) * μ (Q (rs i * R))
            = c₀⁻¹ * (c₀ * ((cs i : ℝ≥0∞) * μ (Q (rs i * R)))) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hc₀_pos hc₀_top, one_mul]
          _ ≤ c₀⁻¹ * ((cs i : ℝ≥0∞) * ν (Q (rs i * R))) := by gcongr
          _ ≤ c₀⁻¹ * (limsup (fun j ↦ (cs j : ℝ≥0∞) * ν (Q (rs j * R))) atTop + 1) :=
              mul_le_mul_of_nonneg_left hi2.le bot_le
      refine (limsup_le_of_le ⟨0, fun _ _ ↦ bot_le⟩ hev_div).trans_lt ?_
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hc₀_pos))
        (ENNReal.add_lt_top.2 ⟨hlim_ν, ENNReal.one_lt_top⟩)
    refine ⟨fun i ↦ cs i * w, rs, fun i ↦ mul_pos (hcs i) hw_pos, hrs, hrs0, fun f ↦ ?_⟩
    simpa only [sub_sub_cancel, sub_zero] using (hv f).sub (hdiff_vague hrs hrs0 hbdd f)
  · rintro ⟨cs, rs, hcs, hrs, hrs0, hv⟩
    have : IsLocallyFiniteMeasure σ := hσloc
    let ds : ℕ → ℝ≥0 := fun i ↦ cs i * w⁻¹
    have hds : ∀ i, 0 < ds i := fun i ↦ mul_pos (hcs i) (inv_pos.2 hw_pos)
    have hdsw : ∀ i, ds i * w = cs i := fun i ↦ by
      dsimp [ds]; rw [mul_assoc, inv_mul_cancel₀ hw_pos.ne', mul_one]
    have hbdd : ∀ R > 0, limsup (fun i ↦ (ds i : ℝ≥0∞) * μ (Q (rs i * R))) atTop < ⊤ :=
      fun R hR ↦ by
        have hlim_ball := limsup_smul_closedBall_lt_top_of_tendstoVague hrs hv (√2 * R)
        have hlim_cs : limsup (fun i ↦ (cs i : ℝ≥0∞) * μ (Q (rs i * R))) atTop < ⊤ := by
          refine (limsup_le_limsup (Eventually.of_forall fun i ↦ ?_)).trans_lt hlim_ball
          gcongr
          exact (parabolicBox_preimage_subset_closedBall a (mul_pos (hrs i) hR).le).trans_eq
            (by rw [← mul_assoc, mul_comm √2 (rs i), mul_assoc])
        have hev_ds : ∀ᶠ i in atTop, (ds i : ℝ≥0∞) * μ (Q (rs i * R)) ≤
            ((w⁻¹ : ℝ≥0) : ℝ≥0∞) *
              (limsup (fun j ↦ (cs j : ℝ≥0∞) * μ (Q (rs j * R))) atTop + 1) := by
          filter_upwards [eventually_lt_of_limsup_lt
            (ENNReal.lt_add_right hlim_cs.ne one_ne_zero)] with i hi
          have heq_ds : (ds i : ℝ≥0∞) * μ (Q (rs i * R)) =
              ((w⁻¹ : ℝ≥0) : ℝ≥0∞) * ((cs i : ℝ≥0∞) * μ (Q (rs i * R))) := by
            change ((cs i * w⁻¹ : ℝ≥0) : ℝ≥0∞) * μ (Q (rs i * R)) = _
            rw [ENNReal.coe_mul]; ring
          rw [heq_ds]; exact mul_le_mul_of_nonneg_left hi.le bot_le
        exact (limsup_le_of_le ⟨0, fun _ _ ↦ bot_le⟩ hev_ds).trans_lt
          (ENNReal.mul_lt_top ENNReal.coe_lt_top
            (ENNReal.add_lt_top.2 ⟨hlim_cs, ENNReal.one_lt_top⟩))
    refine ⟨ds, rs, hds, hrs, hrs0, fun f ↦ ?_⟩
    have h1 := (hv f).add (hdiff_vague (cs := ds) hrs hrs0 hbdd f)
    rw [add_zero] at h1
    exact h1.congr fun i ↦ by dsimp only; rw [hdsw i]; ring

end LocalityAndRN

end

end ParabolicSpace

end Papers.arxiv_2103_16401
