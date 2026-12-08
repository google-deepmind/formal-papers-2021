module

public import Mathlib.MeasureTheory.Measure.Tight
public import Papers.arxiv_2112_12806.PathSpace
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# 1-Wasserstein Spaces on Represented Paths

`BorelWT s T d` and `WT s T d` over the full complete bounded $C^1$ path space
`RepPathSpace s T d` (`Papers/arxiv_2112_12806/PathSpace.lean`):

1. `BorelWT s T d`: the space of **all** finite-first-moment Borel probability measures on
   `RepPathSpace s T d` (no tightness, separability, or asymptotic-decay restriction), equipped
   with the 1-Wasserstein distance `BorelWT.wDist`, coupling bounds, pushforward functoriality,
   and Lemma 13 (`BorelWT.wDist_map_le_sup`, `BorelWT.wDist_map_le_iSup`).
2. `HasSeparableSupport` and `WT s T d`: tight/Radon finite-first-moment probability measures on
   `RepPathSpace s T d` (proved equivalent to `IsTightMeasureSet {μ}` in
   `hasSeparableSupport_iff_isTightMeasureSet`), equipped with `MetricSpace`, `CompleteSpace`,
   optimal couplings (`WT.exists_isOptimalCoupling`), and the closed complete initial-datum fiber
   `ICFiber`.

## Main declarations

* `BorelWT`: all finite-first-moment Borel probability laws on `RepPathSpace s T d`, with
  `BorelWT.wEDist`, `BorelWT.wDist`, `BorelWT.wDist_le_integral`,
  `BorelWT.exists_isCoupling_integral_lt`, `BorelWT.map`, `BorelWT.mapMeas`,
  `BorelWT.wassersteinEDist_map_le_ofReal_sup`, `BorelWT.wDist_map_le_sup`,
  `BorelWT.wDist_map_le_iSup`, `BorelWT.restrPush`, `BorelWT.dirac`, `BorelWT.empirical`, and
  `BorelICFiber`.
* `HasSeparableSupport`, `hasSeparableSupport_iff_isTightMeasureSet`: characterization of tight
  (Radon) finite Borel measures on complete metric spaces via closed separable supports.
* `WT`: complete metric 1-Wasserstein space of tight/separably-supported finite-first-moment
  probability laws on `RepPathSpace s T d`, with `WT.exists_isOptimalCoupling`,
  `WT.dist_eq_integral_optimal`, `WT.dist_le_integral`, `WT.map`, `WT.mapMeas`,
  `WT.dist_map_le_sup`, `WT.dist_map_le_iSup`, `WT.dist_map_le_sup_of_lipschitz`, `WT.restrPush`,
  `WT.dirac`, `WT.empirical`, and `ICFiber`.

## Source correspondence (`arXiv:2112.12806`, compiled `main.tex`)

* Section 5: Monge–Kantorovich–Rubinstein 1-Wasserstein space (`BorelWT`, `WT`), Lemma 13
  (`BorelWT.wDist_map_le_sup`, `WT.dist_map_le_sup`), and initial-datum fiber (`BorelICFiber`,
  `ICFiber`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2112_12806

section BorelWasserstein

/-- Joint measurability of `dist` on `RepPathSpace s T d × RepPathSpace s T d` for the product
Borel σ-algebra (without requiring separability of `RepPathSpace s T d`). -/
lemma measurable_dist_repPathSpace (s T : ℝ) (d : ℕ) :
    Measurable (fun z : RepPathSpace s T d × RepPathSpace s T d ↦ dist z.1 z.2) := by
  have heq : (fun z : RepPathSpace s T d × RepPathSpace s T d ↦ dist z.1 z.2) =
      fun z ↦ (edist z.1 z.2).toReal := by
    ext ⟨γ, ξ⟩; exact dist_edist γ ξ
  rw [heq]
  exact ENNReal.measurable_toReal.comp (measurable_edist_repPathSpace s T d)

/-- The space of **all** Borel probability measures with finite first moment on
`RepPathSpace s T d`, with no tightness, separable-support, or asymptotic-decay restriction. -/
@[expose] def BorelWT (s T : ℝ) (d : ℕ) : Type :=
  TauCeti.WassersteinSpace 1 (RepPathSpace s T d)

namespace BorelWT

/-- Giry measurable space structure on `BorelWT s T d`. -/
noncomputable instance instMeasurableSpace (s T : ℝ) (d : ℕ) :
    MeasurableSpace (BorelWT s T d) :=
  inferInstanceAs (MeasurableSpace (TauCeti.WassersteinSpace 1 (RepPathSpace s T d)))

/-- Construct an element of `BorelWT s T d` from a Borel probability measure with finite first
moment. -/
noncomputable def mk {s T : ℝ} {d : ℕ} (μ : ProbabilityMeasure (RepPathSpace s T d))
    (hμ : TauCeti.HasFiniteMoment 1 (μ : Measure (RepPathSpace s T d))) : BorelWT s T d :=
  TauCeti.WassersteinSpace.mk μ hμ

/-- Underlying bundled probability measure of an element of `BorelWT s T d`. -/
@[expose, coe]
noncomputable def toProbabilityMeasure {s T : ℝ} {d : ℕ} (ρ : BorelWT s T d) :
    ProbabilityMeasure (RepPathSpace s T d) :=
  TauCeti.WassersteinSpace.toProbabilityMeasure ρ

noncomputable instance (s T : ℝ) (d : ℕ) :
    CoeOut (BorelWT s T d) (ProbabilityMeasure (RepPathSpace s T d)) :=
  ⟨toProbabilityMeasure⟩

/-- Underlying raw measure of an element of `BorelWT s T d`. -/
@[expose] noncomputable def toMeasure {s T : ℝ} {d : ℕ} (ρ : BorelWT s T d) :
    Measure (RepPathSpace s T d) :=
  ((ρ : ProbabilityMeasure (RepPathSpace s T d)) : Measure (RepPathSpace s T d))

instance instIsProbabilityMeasureToMeasure {s T : ℝ} {d : ℕ} (ρ : BorelWT s T d) :
    IsProbabilityMeasure ρ.toMeasure :=
  (ρ : ProbabilityMeasure (RepPathSpace s T d)).2

/-- Two Borel 1-Wasserstein laws are equal when their underlying probability measures coincide. -/
@[ext]
lemma ext {s T : ℝ} {d : ℕ} {ρ ν : BorelWT s T d}
    (h : (ρ : ProbabilityMeasure (RepPathSpace s T d)) =
      (ν : ProbabilityMeasure (RepPathSpace s T d))) : ρ = ν :=
  TauCeti.WassersteinSpace.ext h

@[simp]
lemma coe_mk {s T : ℝ} {d : ℕ} (μ : ProbabilityMeasure (RepPathSpace s T d))
    (hμ : TauCeti.HasFiniteMoment 1 (μ : Measure (RepPathSpace s T d))) :
    (mk μ hμ : ProbabilityMeasure (RepPathSpace s T d)) = μ :=
  TauCeti.WassersteinSpace.coe_mk μ hμ

@[simp]
lemma toMeasure_mk {s T : ℝ} {d : ℕ} (μ : ProbabilityMeasure (RepPathSpace s T d))
    (hμ : TauCeti.HasFiniteMoment 1 (μ : Measure (RepPathSpace s T d))) :
    (mk μ hμ).toMeasure = (μ : Measure (RepPathSpace s T d)) := by
  rw [toMeasure, coe_mk]

lemma hasFiniteMoment {s T : ℝ} {d : ℕ} (ρ : BorelWT s T d) :
    TauCeti.HasFiniteMoment 1 ρ.toMeasure :=
  TauCeti.WassersteinSpace.hasFiniteMoment ρ

/-- Extended 1-Wasserstein distance between arbitrary finite-first-moment Borel laws on
`RepPathSpace s T d`. -/
noncomputable def wEDist {s T : ℝ} {d : ℕ} (ρ ν : BorelWT s T d) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist 1 ρ.toMeasure ν.toMeasure

/-- Real-valued 1-Wasserstein distance between arbitrary finite-first-moment Borel laws on
`RepPathSpace s T d`. -/
noncomputable def wDist {s T : ℝ} {d : ℕ} (ρ ν : BorelWT s T d) : ℝ :=
  (wEDist ρ ν).toReal

lemma wEDist_def {s T : ℝ} {d : ℕ} (ρ ν : BorelWT s T d) :
    wEDist ρ ν = TauCeti.wassersteinEDist 1 ρ.toMeasure ν.toMeasure := by rfl

lemma wDist_def {s T : ℝ} {d : ℕ} (ρ ν : BorelWT s T d) :
    wDist ρ ν = (TauCeti.wassersteinEDist 1 ρ.toMeasure ν.toMeasure).toReal := by rfl

lemma wEDist_ne_top {s T : ℝ} {d : ℕ} (ρ ν : BorelWT s T d) : wEDist ρ ν ≠ ⊤ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    (measurable_edist_repPathSpace s T d) ρ.hasFiniteMoment).mp ν.hasFiniteMoment

lemma wEDist_lt_top {s T : ℝ} {d : ℕ} (ρ ν : BorelWT s T d) : wEDist ρ ν < ⊤ :=
  (wEDist_ne_top ρ ν).lt_top

lemma ofReal_wDist {s T : ℝ} {d : ℕ} (ρ ν : BorelWT s T d) :
    ENNReal.ofReal (wDist ρ ν) = wEDist ρ ν :=
  ENNReal.ofReal_toReal (wEDist_ne_top ρ ν)

lemma wDist_nonneg {s T : ℝ} {d : ℕ} (ρ ν : BorelWT s T d) : 0 ≤ wDist ρ ν :=
  ENNReal.toReal_nonneg

@[simp]
lemma wEDist_self {s T : ℝ} {d : ℕ} (ρ : BorelWT s T d) : wEDist ρ ρ = 0 :=
  TauCeti.wassersteinEDist_self_of_measurable_edist (measurable_edist_repPathSpace s T d) 1 _

@[simp]
lemma wDist_self {s T : ℝ} {d : ℕ} (ρ : BorelWT s T d) : wDist ρ ρ = 0 := by
  rw [wDist, wEDist_self, ENNReal.toReal_zero]

lemma wEDist_comm {s T : ℝ} {d : ℕ} (ρ ν : BorelWT s T d) : wEDist ρ ν = wEDist ν ρ :=
  TauCeti.wassersteinEDist_comm (measurable_edist_repPathSpace s T d) 1 _ _

lemma wDist_comm {s T : ℝ} {d : ℕ} (ρ ν : BorelWT s T d) : wDist ρ ν = wDist ν ρ := by
  rw [wDist, wEDist_comm, wDist]

lemma wEDist_eq_transportCost {s T : ℝ} {d : ℕ} (ρ ν : BorelWT s T d) :
    wEDist ρ ν = TauCeti.transportCost
      (fun z : RepPathSpace s T d × RepPathSpace s T d ↦ edist z.1 z.2)
      ρ.toMeasure ν.toMeasure :=
  TauCeti.wassersteinEDist_one_eq_transportCost (measurable_edist_repPathSpace s T d) _ _

lemma integrable_dist_of_isCoupling {s T : ℝ} {d : ℕ} {ρ ν : BorelWT s T d}
    {π : Measure (RepPathSpace s T d × RepPathSpace s T d)}
    (hπ : TauCeti.IsCoupling π ρ.toMeasure ν.toMeasure) :
    Integrable (fun z : RepPathSpace s T d × RepPathSpace s T d ↦ dist z.1 z.2) π := by
  obtain ⟨γ₀⟩ : Nonempty (RepPathSpace s T d) := Measure.nonempty_of_neZero ρ.toMeasure
  have hi1 : Integrable (fun γ : RepPathSpace s T d ↦ dist γ γ₀) ρ.toMeasure :=
    ρ.hasFiniteMoment.integrable_of_lipschitzWith
      (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq]
        exact abs_dist_sub_le a b γ₀)
  have hi2 : Integrable (fun γ : RepPathSpace s T d ↦ dist γ₀ γ) ν.toMeasure :=
    ν.hasFiniteMoment.integrable_of_lipschitzWith
      (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm γ₀ a, dist_comm γ₀ b]
        exact abs_dist_sub_le a b γ₀)
  refine ((hπ.integrable_comp_fst hi1).add (hπ.integrable_comp_snd hi2)).mono'
    (measurable_dist_repPathSpace s T d).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  exact dist_triangle z.1 γ₀ z.2

lemma wDist_le_integral {s T : ℝ} {d : ℕ} {ρ ν : BorelWT s T d}
    {π : Measure (RepPathSpace s T d × RepPathSpace s T d)}
    (hπ : TauCeti.IsCoupling π ρ.toMeasure ν.toMeasure) :
    wDist ρ ν ≤ ∫ z, dist z.1 z.2 ∂π := by
  have hprob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hint := integrable_dist_of_isCoupling hπ
  have hof : ∫⁻ z, edist z.1 z.2 ∂π = ENNReal.ofReal (∫ z, dist z.1 z.2 ∂π) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ dist_nonneg)]
    exact lintegral_congr fun z ↦ edist_dist z.1 z.2
  have hle : ENNReal.ofReal (wDist ρ ν) ≤ ENNReal.ofReal (∫ z, dist z.1 z.2 ∂π) := by
    rw [ofReal_wDist, wEDist_eq_transportCost, ← hof]
    exact TauCeti.transportCost_le_lintegral hπ _
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ dist_nonneg)).mp hle

/-- For any `ε > 0`, there exists a Borel coupling of `ρ, ν : BorelWT s T d` whose transport
integral is strictly below `wDist ρ ν + ε` (requiring neither separability nor optimality). -/
lemma exists_isCoupling_integral_lt {s T : ℝ} {d : ℕ} (ρ ν : BorelWT s T d) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ π : Measure (RepPathSpace s T d × RepPathSpace s T d),
      TauCeti.IsCoupling π ρ.toMeasure ν.toMeasure ∧ ∫ z, dist z.1 z.2 ∂π < wDist ρ ν + ε := by
  have hlt : wEDist ρ ν < wEDist ρ ν + ENNReal.ofReal ε :=
    ENNReal.lt_add_right (wEDist_ne_top ρ ν) (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp hlt
  have hprob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hint := integrable_dist_of_isCoupling hπ
  have heq_lp : eLpNorm (fun z : RepPathSpace s T d × RepPathSpace s T d ↦ edist z.1 z.2) 1 π =
      ENNReal.ofReal (∫ z, dist z.1 z.2 ∂π) := by
    rw [eLpNorm_one_eq_lintegral_eNorm, ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun _ ↦ dist_nonneg)]
    · exact lintegral_congr fun z ↦ by rw [eNorm_eq_self, edist_dist]
    · exact (measurable_edist_repPathSpace s T d).aestronglyMeasurable
  rw [heq_lp, ← ofReal_wDist, ← ENNReal.ofReal_add (wDist_nonneg ρ ν) hε.le] at hπ_lt
  exact ⟨π, hπ, (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos (wDist_nonneg ρ ν) hε)).mp
    hπ_lt⟩

/-- Pushforward of a Borel Wasserstein law along a measurable Lipschitz map. -/
noncomputable def map {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) (ρ : BorelWT s₁ T₁ d₁) : BorelWT s₂ T₂ d₂ :=
  TauCeti.WassersteinSpace.map f (fun γ ↦ measurable_edist_left_repPathSpace γ) hf hLip ρ

@[simp]
lemma coe_map {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) (ρ : BorelWT s₁ T₁ d₁) :
    (map f hf hLip ρ : ProbabilityMeasure (RepPathSpace s₂ T₂ d₂)) =
      (ρ : ProbabilityMeasure (RepPathSpace s₁ T₁ d₁)).map f :=
  TauCeti.WassersteinSpace.coe_map f (fun γ ↦ measurable_edist_left_repPathSpace γ) hf hLip ρ

@[simp]
lemma toMeasure_map {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) (ρ : BorelWT s₁ T₁ d₁) :
    (map f hf hLip ρ).toMeasure = ρ.toMeasure.map f := by
  rw [toMeasure, coe_map, ProbabilityMeasure.toMeasure_map]; rfl

lemma wEDist_map_le {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) (ρ ν : BorelWT s₁ T₁ d₁) :
    wEDist (map f hf hLip ρ) (map f hf hLip ν) ≤ K * wEDist ρ ν := by
  rw [wEDist_def, wEDist_def, toMeasure_map, toMeasure_map]
  exact TauCeti.wassersteinEDist_map_le_mul (measurable_edist_repPathSpace s₂ T₂ d₂) hf hLip
    ρ.toMeasure ν.toMeasure

lemma wDist_map_le {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) (ρ ν : BorelWT s₁ T₁ d₁) :
    wDist (map f hf hLip ρ) (map f hf hLip ν) ≤ K * wDist ρ ν := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (wEDist_ne_top ρ ν))
    (wEDist_map_le f hf hLip ρ ν)
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at h

/-- Pushforward of a Borel Wasserstein law along a Borel-measurable map whose pushforward has
finite first moment. -/
noncomputable def mapMeas {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (ρ : BorelWT s₁ T₁ d₁)
    (hfin : TauCeti.HasFiniteMoment 1 (ρ.toMeasure.map f)) : BorelWT s₂ T₂ d₂ :=
  mk ⟨ρ.toMeasure.map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance⟩
    hfin

@[simp]
lemma coe_mapMeas {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (ρ : BorelWT s₁ T₁ d₁)
    (hfin : TauCeti.HasFiniteMoment 1 (ρ.toMeasure.map f)) :
    (mapMeas f hf ρ hfin : ProbabilityMeasure (RepPathSpace s₂ T₂ d₂)) =
      (ρ : ProbabilityMeasure (RepPathSpace s₁ T₁ d₁)).map f :=
  coe_mk _ _

@[simp]
lemma toMeasure_mapMeas {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (ρ : BorelWT s₁ T₁ d₁)
    (hfin : TauCeti.HasFiniteMoment 1 (ρ.toMeasure.map f)) :
    (mapMeas f hf ρ hfin).toMeasure = ρ.toMeasure.map f := by
  rw [toMeasure, coe_mapMeas, ProbabilityMeasure.toMeasure_map]; rfl

lemma map_eq_mapMeas {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) (ρ : BorelWT s₁ T₁ d₁) :
    map f hf hLip ρ =
      mapMeas f hf ρ
        (ρ.hasFiniteMoment.map (fun γ ↦ measurable_edist_left_repPathSpace γ) hf hLip) := by
  refine ext ?_
  rw [coe_map, coe_mapMeas]

/-- Unconditional extended 1-Wasserstein displacement bound for Borel-measurable maps
(Lemma 13 in `main.tex`), holding for all `ρ₀ : BorelWT s₀ T₀ d₀` without separability,
tightness, or Lipschitz continuity. -/
theorem wassersteinEDist_map_le_ofReal_sup {s₀ s₁ T₀ T₁ : ℝ} {d₀ d₁ : ℕ}
    {f₁ f₂ : RepPathSpace s₀ T₀ d₀ → RepPathSpace s₁ T₁ d₁}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (ρ₀ : BorelWT s₀ T₀ d₀) {M : ℝ}
    (hbound : ∀ γ : RepPathSpace s₀ T₀ d₀, dist (f₁ γ) (f₂ γ) ≤ M) :
    TauCeti.wassersteinEDist 1 (ρ₀.toMeasure.map f₁) (ρ₀.toMeasure.map f₂) ≤
      ENNReal.ofReal M := by
  have hd : Measurable (fun z : RepPathSpace s₁ T₁ d₁ × RepPathSpace s₁ T₁ d₁ ↦ edist z.1 z.2) :=
    measurable_edist_repPathSpace s₁ T₁ d₁
  calc
    TauCeti.wassersteinEDist 1 (ρ₀.toMeasure.map f₁) (ρ₀.toMeasure.map f₂)
        ≤ eLpNorm (fun z ↦ edist (f₁ z.1) (f₂ z.2)) 1 ρ₀.toMeasure.diagonalCoupling :=
          TauCeti.wassersteinEDist_map_le_eLpNorm_of_measurable_edist
            (Measure.isCoupling_diagonalCoupling _) hd hf₁.aemeasurable hf₂.aemeasurable
    _ = eLpNorm (fun γ ↦ edist (f₁ γ) (f₂ γ)) 1 ρ₀.toMeasure :=
          (eLpNorm_comp_measurePreserving
            ((hd.comp (hf₁.prodMap hf₂)).aestronglyMeasurable)
            (Measure.measurePreserving_diagonal ρ₀.toMeasure)).symm
    _ ≤ eLpNorm (fun _ : RepPathSpace s₀ T₀ d₀ ↦ ENNReal.ofReal M) 1 ρ₀.toMeasure := by
          refine eLpNorm_mono_eNorm ((hd.comp (hf₁.prodMk hf₂)).aestronglyMeasurable) fun γ ↦ ?_
          simp only [eNorm_eq_self, edist_dist]
          exact ENNReal.ofReal_le_ofReal (hbound γ)
    _ = ENNReal.ofReal M := by
          rw [eLpNorm_const (ENNReal.ofReal M) one_ne_zero (IsProbabilityMeasure.ne_zero _),
            measure_univ, ENNReal.one_rpow, mul_one, eNorm_eq_self]

/-- Unconditional 1-Wasserstein displacement bound for Borel-measurable maps
(Lemma 13 in `main.tex`). -/
theorem wassersteinDist_map_le_sup {s₀ s₁ T₀ T₁ : ℝ} {d₀ d₁ : ℕ}
    {f₁ f₂ : RepPathSpace s₀ T₀ d₀ → RepPathSpace s₁ T₁ d₁}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (ρ₀ : BorelWT s₀ T₀ d₀) {M : ℝ}
    (hbound : ∀ γ : RepPathSpace s₀ T₀ d₀, dist (f₁ γ) (f₂ γ) ≤ M) :
    (TauCeti.wassersteinEDist 1 (ρ₀.toMeasure.map f₁) (ρ₀.toMeasure.map f₂)).toReal ≤ M := by
  obtain ⟨γ₀⟩ : Nonempty (RepPathSpace s₀ T₀ d₀) := Measure.nonempty_of_neZero ρ₀.toMeasure
  have hM : 0 ≤ M := dist_nonneg.trans (hbound γ₀)
  exact ENNReal.toReal_le_of_le_ofReal hM (wassersteinEDist_map_le_ofReal_sup hf₁ hf₂ ρ₀ hbound)

/-- Supremum-form unconditional 1-Wasserstein displacement bound for Borel-measurable maps
(Lemma 13 in `main.tex`). -/
theorem wassersteinDist_map_le_iSup {s₀ s₁ T₀ T₁ : ℝ} {d₀ d₁ : ℕ}
    {f₁ f₂ : RepPathSpace s₀ T₀ d₀ → RepPathSpace s₁ T₁ d₁}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (ρ₀ : BorelWT s₀ T₀ d₀)
    (hbdd : BddAbove (Set.range fun γ : RepPathSpace s₀ T₀ d₀ ↦ dist (f₁ γ) (f₂ γ))) :
    (TauCeti.wassersteinEDist 1 (ρ₀.toMeasure.map f₁) (ρ₀.toMeasure.map f₂)).toReal ≤
      ⨆ γ : RepPathSpace s₀ T₀ d₀, dist (f₁ γ) (f₂ γ) :=
  wassersteinDist_map_le_sup hf₁ hf₂ ρ₀ fun γ ↦ le_ciSup hbdd γ

/-- Finite first moment transfers across uniformly bounded perturbations of Borel-measurable
maps on `BorelWT`. -/
lemma hasFiniteMoment_map_of_dist_le {s₀ s₁ T₀ T₁ : ℝ} {d₀ d₁ : ℕ}
    {f₁ f₂ : RepPathSpace s₀ T₀ d₀ → RepPathSpace s₁ T₁ d₁}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (ρ₀ : BorelWT s₀ T₀ d₀)
    (hfin₁ : TauCeti.HasFiniteMoment 1 (ρ₀.toMeasure.map f₁)) {M : ℝ}
    (hbound : ∀ γ : RepPathSpace s₀ T₀ d₀, dist (f₁ γ) (f₂ γ) ≤ M) :
    TauCeti.HasFiniteMoment 1 (ρ₀.toMeasure.map f₂) := by
  have : IsProbabilityMeasure (ρ₀.toMeasure.map f₁) :=
    (Measure.isProbabilityMeasure_map_iff hf₁.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ρ₀.toMeasure.map f₂) :=
    (Measure.isProbabilityMeasure_map_iff hf₂.aemeasurable).mpr inferInstance
  refine (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    (measurable_edist_repPathSpace s₁ T₁ d₁) hfin₁).mpr ?_
  exact ((wassersteinEDist_map_le_ofReal_sup hf₁ hf₂ ρ₀ hbound).trans_lt
    ENNReal.ofReal_lt_top).ne

/-- Pointwise displacement bound for 1-Wasserstein pushforwards along Borel-measurable maps
on `BorelWT` (Lemma 13 in `main.tex`). -/
theorem wDist_map_le_sup {s₀ s₁ T₀ T₁ : ℝ} {d₀ d₁ : ℕ}
    {f₁ f₂ : RepPathSpace s₀ T₀ d₀ → RepPathSpace s₁ T₁ d₁}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (ρ₀ : BorelWT s₀ T₀ d₀)
    (hfin₁ : TauCeti.HasFiniteMoment 1 (ρ₀.toMeasure.map f₁))
    (hfin₂ : TauCeti.HasFiniteMoment 1 (ρ₀.toMeasure.map f₂)) {M : ℝ}
    (hbound : ∀ γ : RepPathSpace s₀ T₀ d₀, dist (f₁ γ) (f₂ γ) ≤ M) :
    wDist (mapMeas f₁ hf₁ ρ₀ hfin₁) (mapMeas f₂ hf₂ ρ₀ hfin₂) ≤ M := by
  rw [wDist_def, toMeasure_mapMeas, toMeasure_mapMeas]
  exact wassersteinDist_map_le_sup hf₁ hf₂ ρ₀ hbound

/-- Supremum-form 1-Wasserstein displacement bound for Borel-measurable maps on `BorelWT`
(Lemma 13 in `main.tex`). -/
theorem wDist_map_le_iSup {s₀ s₁ T₀ T₁ : ℝ} {d₀ d₁ : ℕ}
    {f₁ f₂ : RepPathSpace s₀ T₀ d₀ → RepPathSpace s₁ T₁ d₁}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (ρ₀ : BorelWT s₀ T₀ d₀)
    (hfin₁ : TauCeti.HasFiniteMoment 1 (ρ₀.toMeasure.map f₁))
    (hfin₂ : TauCeti.HasFiniteMoment 1 (ρ₀.toMeasure.map f₂))
    (hbdd : BddAbove (Set.range fun γ : RepPathSpace s₀ T₀ d₀ ↦ dist (f₁ γ) (f₂ γ))) :
    wDist (mapMeas f₁ hf₁ ρ₀ hfin₁) (mapMeas f₂ hf₂ ρ₀ hfin₂) ≤
      ⨆ γ : RepPathSpace s₀ T₀ d₀, dist (f₁ γ) (f₂ γ) :=
  wDist_map_le_sup hf₁ hf₂ ρ₀ hfin₁ hfin₂ fun γ ↦ le_ciSup hbdd γ

/-- Specialization of `BorelWT.wDist_map_le_sup` to Lipschitz maps via `BorelWT.map`. -/
theorem wDist_map_le_sup_of_lipschitz {s₀ s₁ T₀ T₁ : ℝ} {d₀ d₁ : ℕ} {K₁ K₂ : ℝ≥0}
    {f₁ f₂ : RepPathSpace s₀ T₀ d₀ → RepPathSpace s₁ T₁ d₁}
    (hf₁ : Measurable f₁) (hLip₁ : LipschitzWith K₁ f₁)
    (hf₂ : Measurable f₂) (hLip₂ : LipschitzWith K₂ f₂)
    (ρ₀ : BorelWT s₀ T₀ d₀) {M : ℝ}
    (hbound : ∀ γ : RepPathSpace s₀ T₀ d₀, dist (f₁ γ) (f₂ γ) ≤ M) :
    wDist (map f₁ hf₁ hLip₁ ρ₀) (map f₂ hf₂ hLip₂ ρ₀) ≤ M := by
  rw [map_eq_mapMeas, map_eq_mapMeas]
  exact wDist_map_le_sup hf₁ hf₂ ρ₀ _ _ hbound

/-- Time-restriction pushforward `BorelWT s T₂ d → BorelWT s T₁ d` for `T₁ ≤ T₂`. -/
@[expose] noncomputable def restrPush {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂)
    (ρ : BorelWT s T₂ d) : BorelWT s T₁ d :=
  map (RepPathSpace.restr hT) (RepPathSpace.measurable_restr hT)
    (RepPathSpace.lipschitzWith_restr hT) ρ

lemma wDist_restrPush_le {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) (ρ ν : BorelWT s T₂ d) :
    wDist (restrPush hT ρ) (restrPush hT ν) ≤ wDist ρ ν := by
  simpa [restrPush] using wDist_map_le (RepPathSpace.restr hT)
    (RepPathSpace.measurable_restr hT) (RepPathSpace.lipschitzWith_restr hT) ρ ν

@[simp]
lemma restrPush_refl {s T : ℝ} {d : ℕ} (ρ : BorelWT s T d) :
    restrPush (s := s) (d := d) le_rfl ρ = ρ := by
  refine ext (ProbabilityMeasure.toMeasure_injective ?_)
  change (restrPush (s := s) (d := d) le_rfl ρ).toMeasure = ρ.toMeasure
  rw [restrPush, toMeasure_map,
    show RepPathSpace.restr (s := s) (d := d) le_rfl = id from funext RepPathSpace.restr_refl,
    Measure.map_id]

@[simp]
lemma restrPush_comp {s T₁ T₂ T₃ : ℝ} {d : ℕ} (h₁₂ : T₁ ≤ T₂) (h₂₃ : T₂ ≤ T₃)
    (ρ : BorelWT s T₃ d) :
    restrPush h₁₂ (restrPush h₂₃ ρ) = restrPush (h₁₂.trans h₂₃) ρ := by
  refine ext (ProbabilityMeasure.toMeasure_injective ?_)
  change (restrPush h₁₂ (restrPush h₂₃ ρ)).toMeasure = (restrPush (h₁₂.trans h₂₃) ρ).toMeasure
  rw [restrPush, restrPush, restrPush, toMeasure_map, toMeasure_map, toMeasure_map,
    Measure.map_map (RepPathSpace.measurable_restr h₁₂) (RepPathSpace.measurable_restr h₂₃),
    show RepPathSpace.restr h₁₂ ∘ RepPathSpace.restr h₂₃ =
      RepPathSpace.restr (h₁₂.trans h₂₃) from funext (RepPathSpace.restr_comp h₁₂ h₂₃)]

lemma restrPush_map_eq {s T : ℝ} {d : ℕ} {K : ℝ≥0} (hT : 0 ≤ T)
    {f : RepPathSpace s 0 d → RepPathSpace s T d}
    (hf : Measurable f) (hLip : LipschitzWith K f)
    (hinit : ∀ γ₀ : RepPathSpace s 0 d, (f γ₀).initRestr hT = γ₀) (ρ₀ : BorelWT s 0 d) :
    restrPush hT (map f hf hLip ρ₀) = ρ₀ := by
  refine ext (ProbabilityMeasure.toMeasure_injective ?_)
  change (restrPush hT (map f hf hLip ρ₀)).toMeasure = ρ₀.toMeasure
  rw [restrPush, toMeasure_map, toMeasure_map,
    Measure.map_map (RepPathSpace.measurable_restr hT) hf]
  have hid : RepPathSpace.restr hT ∘ f = id := funext hinit
  rw [hid, Measure.map_id]

/-- Dirac measure at a represented path `γ`, viewed in `BorelWT s T d`. -/
noncomputable def dirac {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) : BorelWT s T d :=
  mk (diracProba γ) (TauCeti.hasFiniteMoment_dirac 1 γ)

@[simp]
lemma toProbabilityMeasure_dirac {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) :
    (dirac γ : ProbabilityMeasure (RepPathSpace s T d)) = diracProba γ :=
  coe_mk _ _

@[simp]
lemma toMeasure_dirac {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) :
    (dirac γ).toMeasure = Measure.dirac γ :=
  toMeasure_mk _ _

lemma wDist_dirac_dirac {s T : ℝ} {d : ℕ} (γ ξ : RepPathSpace s T d) :
    wDist (dirac γ) (dirac ξ) = dist γ ξ := by
  rw [wDist_def, toMeasure_dirac, toMeasure_dirac,
    TauCeti.wassersteinEDist_dirac_dirac one_ne_zero γ ξ, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]

/-- Empirical measure `(1 / N) ∑ i, δ_{γ i}` of `N > 0` paths in `BorelWT s T d`. -/
noncomputable def empirical {s T : ℝ} {d N : ℕ} (hN : 0 < N)
    (γ : Fin N → RepPathSpace s T d) : BorelWT s T d :=
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  mk (TauCeti.Probability.empiricalMeasureOfFintype γ) <| by
    obtain ⟨S, hS⟩ := TauCeti.Probability.exists_finset_ae_mem_empiricalMeasureOfFintype γ
    exact TauCeti.hasFiniteMoment_of_ae_mem_finset (γ ⟨0, hN⟩) hS

@[simp]
lemma toMeasure_empirical {s T : ℝ} {d N : ℕ} (hN : 0 < N)
    (γ : Fin N → RepPathSpace s T d) :
    (empirical hN γ).toMeasure = ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹ • Measure.dirac (γ i)) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [empirical, toMeasure_mk, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    Fintype.card_fin]

lemma nonempty_of_nonneg {s T : ℝ} {d : ℕ} (hs : 0 ≤ s) : Nonempty (BorelWT s T d) :=
  ⟨dirac (RepPathSpace.const hs 0)⟩

end BorelWT

/-- Initial-datum fiber in `BorelWT s T d`: all finite-first-moment Borel laws whose restriction
to `(-∞, 0]` equals `ρ₀`. -/
@[expose] def BorelICFiber {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (ρ₀ : BorelWT s 0 d) :
    Set (BorelWT s T d) :=
  { ρ | BorelWT.restrPush hT ρ = ρ₀ }

end BorelWasserstein

section SeparableSupportAndWT

/-- A Borel measure `μ` has separable support if it is concentrated on a closed separable subset
of its ambient space. On a complete metric space, finite measures satisfy `HasSeparableSupport`
if and only if they are tight/Radon (`hasSeparableSupport_iff_isTightMeasureSet`). -/
def HasSeparableSupport {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) : Prop :=
  ∃ S : Set X, IsClosed S ∧ TopologicalSpace.SeparableSpace S ∧ μ Sᶜ = 0

private lemma isSeparable_of_separableSpace {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : TopologicalSpace.SeparableSpace S) : TopologicalSpace.IsSeparable S := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense S
  refine ⟨Subtype.val '' D, hD_cnt.image _, fun x hx ↦ ?_⟩
  have hmem : (⟨x, hx⟩ : S) ∈ closure D := hD_dense.closure_eq ▸ mem_univ _
  exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨x, hx⟩, hmem, rfl⟩

/-- On a complete metric space with its Borel σ-algebra, a finite measure has separable support
if and only if the singleton `{μ}` is tight (`IsTightMeasureSet {μ}`). -/
theorem hasSeparableSupport_iff_isTightMeasureSet {X : Type*} [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    HasSeparableSupport μ ↔ IsTightMeasureSet {μ} := by
  constructor
  · rintro ⟨S, hS_cl, hS_sep, hS_null⟩
    have : CompleteSpace S := hS_cl.completeSpace_coe
    have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
    have hmap : (μ.comap (Subtype.val : S → X)).map (Subtype.val : S → X) = μ := by
      rw [(MeasurableEmbedding.subtype_coe hS_cl.measurableSet).map_comap _, Subtype.range_coe]
      exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hS_null)
    have : IsFiniteMeasure (μ.comap (Subtype.val : S → X)) := by
      constructor
      have h1 : (μ.comap (Subtype.val : S → X)) univ = μ univ := by
        conv_rhs => rw [← hmap]
        rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ, preimage_univ]
      rw [h1]
      exact measure_lt_top μ univ
    have htight : IsTightMeasureSet ({μ.comap (Subtype.val : S → X)} : Set (Measure S)) :=
      MeasureTheory.isTightMeasureSet_singleton
    have himg := htight.map continuous_subtype_val
    simpa only [Set.image_singleton, hmap] using himg
  · intro htight
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
    have hK : ∀ n : ℕ, ∃ K : Set X, IsCompact K ∧ μ Kᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹ := fun n ↦ by
      obtain ⟨K, hKc, hKle⟩ := htight (((n : ℝ≥0∞) + 1)⁻¹)
        (ENNReal.inv_pos.mpr (by simp))
      exact ⟨K, hKc, hKle μ rfl⟩
    choose K hK_comp hK_le using hK
    let S : Set X := closure (⋃ n : ℕ, K n)
    have hS_sep_set : TopologicalSpace.IsSeparable S :=
      (TopologicalSpace.IsSeparable.iUnion fun n ↦ (hK_comp n).isSeparable).closure
    refine ⟨S, isClosed_closure, hS_sep_set.separableSpace, ?_⟩
    have hle : ∀ n : ℕ, μ Sᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹ := fun n ↦
      (measure_mono (compl_subset_compl.mpr ((subset_iUnion K n).trans subset_closure))).trans
        (hK_le n)
    refine le_antisymm ?_ bot_le
    have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    exact ge_of_tendsto htend (Eventually.of_forall hle)

lemma hasSeparableSupport_dirac {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (x : X) : HasSeparableSupport (Measure.dirac x) :=
  ⟨{x}, isClosed_singleton, inferInstance, by simp⟩

lemma hasSeparableSupport_empirical {s T : ℝ} {d N : ℕ} (hN : 0 < N)
    (γ : Fin N → RepPathSpace s T d) :
    HasSeparableSupport (BorelWT.empirical hN γ).toMeasure := by
  let S : Set (RepPathSpace s T d) := Set.range γ
  have hfin : S.Finite := Set.finite_range γ
  have : Countable S := hfin.countable.to_subtype
  refine ⟨S, hfin.isClosed, inferInstance, ?_⟩
  rw [BorelWT.toMeasure_empirical]
  have hsum : ∀ s : Finset (Fin N), (∑ i ∈ s, ((N : ℝ≥0∞)⁻¹ • Measure.dirac (γ i))) Sᶜ = 0 := by
    intro s
    refine Finset.induction_on s (by simp) fun i s hi ih ↦ ?_
    rw [Finset.sum_insert hi, add_apply, ih, add_zero, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hfin.isClosed.measurableSet.compl]
    have hmem : γ i ∉ Sᶜ := fun hc ↦ hc ⟨i, rfl⟩
    simp [Set.indicator_of_notMem hmem]
  exact hsum Finset.univ

lemma HasSeparableSupport.map_of_continuous {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} (hμ : HasSeparableSupport μ) {f : X → Y} (hf : Continuous f) :
    HasSeparableSupport (μ.map f) := by
  obtain ⟨S, _, hS_sep, hS_null⟩ := hμ
  have hS_set : TopologicalSpace.IsSeparable S := isSeparable_of_separableSpace hS_sep
  refine ⟨closure (f '' S), isClosed_closure, (hS_set.image hf).closure.separableSpace, ?_⟩
  rw [Measure.map_apply hf.measurable isClosed_closure.measurableSet.compl]
  refine le_antisymm ?_ bot_le
  calc
    μ (f ⁻¹' (closure (f '' S))ᶜ) ≤ μ Sᶜ :=
      measure_mono fun x hx hxS ↦ hx (subset_closure ⟨x, hxS, rfl⟩)
    _ = 0 := hS_null

private lemma exists_common_separable_support {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ι : Type*} [Countable ι] (μ : ι → Measure X) (hμ : ∀ i, HasSeparableSupport (μ i)) :
    ∃ S : Set X, IsClosed S ∧ TopologicalSpace.SeparableSpace S ∧ ∀ i, μ i Sᶜ = 0 := by
  choose S hS_cl hS_sep hS_null using hμ
  let U : Set X := closure (⋃ i, S i)
  have hU_sep : TopologicalSpace.IsSeparable U :=
    (TopologicalSpace.IsSeparable.iUnion fun i ↦
      isSeparable_of_separableSpace (hS_sep i)).closure
  refine ⟨U, isClosed_closure, hU_sep.separableSpace, fun i ↦ ?_⟩
  refine le_antisymm ?_ bot_le
  calc
    μ i Uᶜ ≤ μ i (S i)ᶜ :=
      measure_mono (compl_subset_compl.mpr ((subset_iUnion S i).trans subset_closure))
    _ = 0 := hS_null i

private lemma exists_common_separable_support_pair {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ₁ μ₂ : Measure X} (h₁ : HasSeparableSupport μ₁) (h₂ : HasSeparableSupport μ₂) :
    ∃ S : Set X, IsClosed S ∧ TopologicalSpace.SeparableSpace S ∧ μ₁ Sᶜ = 0 ∧ μ₂ Sᶜ = 0 := by
  obtain ⟨S, hS_cl, hS_sep, hS_null⟩ := exists_common_separable_support
    (fun b : Bool ↦ cond b μ₁ μ₂) (fun b ↦ by cases b <;> assumption)
  exact ⟨S, hS_cl, hS_sep, hS_null true, hS_null false⟩

private lemma exists_common_separable_support_triple {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ₁ μ₂ μ₃ : Measure X} (h₁ : HasSeparableSupport μ₁) (h₂ : HasSeparableSupport μ₂)
    (h₃ : HasSeparableSupport μ₃) :
    ∃ S : Set X, IsClosed S ∧ TopologicalSpace.SeparableSpace S ∧
      μ₁ Sᶜ = 0 ∧ μ₂ Sᶜ = 0 ∧ μ₃ Sᶜ = 0 := by
  obtain ⟨S, hS_cl, hS_sep, hS_null⟩ := exists_common_separable_support
    (fun i : Fin 3 ↦ if i = 0 then μ₁ else if i = 1 then μ₂ else μ₃)
    (fun i ↦ by fin_cases i <;> assumption)
  exact ⟨S, hS_cl, hS_sep, hS_null 0, hS_null 1, hS_null 2⟩

private noncomputable def liftToSubspace {s T : ℝ} {d : ℕ} {S : Set (RepPathSpace s T d)}
    (hS_cl : IsClosed S) (ρ : BorelWT s T d) (hρ : ρ.toMeasure Sᶜ = 0) :
    TauCeti.WassersteinSpace 1 S :=
  let ν : Measure S := ρ.toMeasure.comap (Subtype.val : S → RepPathSpace s T d)
  have hmap : ν.map (Subtype.val : S → RepPathSpace s T d) = ρ.toMeasure := by
    rw [(MeasurableEmbedding.subtype_coe hS_cl.measurableSet).map_comap _, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hρ)
  have hprob : IsProbabilityMeasure ν := by
    constructor
    have h1 : ν univ = ρ.toMeasure univ := by
      conv_rhs => rw [← hmap]
      rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ, preimage_univ]
    rw [h1, measure_univ]
  have hfin : TauCeti.HasFiniteMoment 1 ν := by
    obtain ⟨x₀⟩ : Nonempty S := Measure.nonempty_of_neZero ν
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top x₀ ν]
    simp only [ENNReal.toReal_one, ENNReal.rpow_one]
    have hme : Measurable (fun x : RepPathSpace s T d ↦ edist (x₀ : RepPathSpace s T d) x) :=
      measurable_edist_left_repPathSpace (x₀ : RepPathSpace s T d)
    have heq : ∫⁻ y : S, edist x₀ y ∂ν =
        ∫⁻ x : RepPathSpace s T d, edist (x₀ : RepPathSpace s T d) x ∂ρ.toMeasure := by
      rw [← hmap, lintegral_map hme continuous_subtype_val.measurable]
      rfl
    rw [heq]
    have hfinX := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
      one_ne_zero ENNReal.one_ne_top (x₀ : RepPathSpace s T d) ρ.toMeasure).mp ρ.hasFiniteMoment
    simpa only [ENNReal.toReal_one, ENNReal.rpow_one] using hfinX
  TauCeti.WassersteinSpace.mk (⟨ν, hprob⟩ : ProbabilityMeasure S) hfin

private lemma map_liftToSubspace {s T : ℝ} {d : ℕ} {S : Set (RepPathSpace s T d)}
    (hS_cl : IsClosed S) (ρ : BorelWT s T d) (hρ : ρ.toMeasure Sᶜ = 0) :
    (((liftToSubspace hS_cl ρ hρ : ProbabilityMeasure S) : Measure S)).map
      (Subtype.val : S → RepPathSpace s T d) = ρ.toMeasure := by
  have hcoe : (liftToSubspace hS_cl ρ hρ : ProbabilityMeasure S) =
      ⟨ρ.toMeasure.comap (Subtype.val : S → RepPathSpace s T d), _⟩ :=
    TauCeti.WassersteinSpace.coe_mk _ _
  rw [hcoe, ProbabilityMeasure.coe_mk,
    (MeasurableEmbedding.subtype_coe hS_cl.measurableSet).map_comap _, Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hρ)

private lemma wassersteinEDist_liftToSubspace {s T : ℝ} {d : ℕ} {S : Set (RepPathSpace s T d)}
    (hS_cl : IsClosed S) (ρ ν : BorelWT s T d)
    (hρ : ρ.toMeasure Sᶜ = 0) (hν : ν.toMeasure Sᶜ = 0) :
    TauCeti.wassersteinEDist 1
      ((liftToSubspace hS_cl ρ hρ : ProbabilityMeasure S) : Measure S)
      ((liftToSubspace hS_cl ν hν : ProbabilityMeasure S) : Measure S) =
      BorelWT.wEDist ρ ν := by
  rw [BorelWT.wEDist_def, ← map_liftToSubspace hS_cl ρ hρ, ← map_liftToSubspace hS_cl ν hν]
  exact (TauCeti.wassersteinEDist_map_eq (MeasurableEmbedding.subtype_coe hS_cl.measurableSet)
    isometry_subtype_coe _ _).symm

/-- 1-Wasserstein space `P₁(RepPathSpace s T d)` of tight (separably-supported) finite-first-moment
Borel probability measures on the full complete bounded $C^1$ path space `RepPathSpace s T d`. -/
@[expose] def WT (s T : ℝ) (d : ℕ) : Type :=
  { ρ : BorelWT s T d // HasSeparableSupport ρ.toMeasure }

namespace WT

/-- Underlying Borel 1-Wasserstein law of an element of `WT s T d`. -/
@[expose, coe]
noncomputable def toBorelWT {s T : ℝ} {d : ℕ} (ρ : WT s T d) : BorelWT s T d :=
  ρ.1

noncomputable instance (s T : ℝ) (d : ℕ) : CoeOut (WT s T d) (BorelWT s T d) :=
  ⟨toBorelWT⟩

/-- Every element of `WT s T d` has separable support (equivalently is tight/Radon). -/
lemma hasSeparableSupport {s T : ℝ} {d : ℕ} (ρ : WT s T d) :
    HasSeparableSupport (ρ : BorelWT s T d).toMeasure :=
  ρ.2

/-- Construct an element of `WT s T d` from a tight/separably-supported probability measure with
finite first moment. -/
noncomputable def mk {s T : ℝ} {d : ℕ} (μ : ProbabilityMeasure (RepPathSpace s T d))
    (hμ : TauCeti.HasFiniteMoment 1 (μ : Measure (RepPathSpace s T d)))
    (hsupp : HasSeparableSupport (μ : Measure (RepPathSpace s T d))) : WT s T d :=
  ⟨BorelWT.mk μ hμ, by simpa only [BorelWT.toMeasure_mk] using hsupp⟩

/-- Underlying bundled probability measure of an element of `WT s T d`. -/
@[expose, coe]
noncomputable def toProbabilityMeasure {s T : ℝ} {d : ℕ} (ρ : WT s T d) :
    ProbabilityMeasure (RepPathSpace s T d) :=
  (ρ.1 : ProbabilityMeasure (RepPathSpace s T d))

noncomputable instance (s T : ℝ) (d : ℕ) :
    CoeOut (WT s T d) (ProbabilityMeasure (RepPathSpace s T d)) :=
  ⟨toProbabilityMeasure⟩

/-- Underlying raw measure of an element of `WT s T d`. -/
@[expose] noncomputable def toMeasure {s T : ℝ} {d : ℕ} (ρ : WT s T d) :
    Measure (RepPathSpace s T d) :=
  ρ.1.toMeasure

instance instIsProbabilityMeasureToMeasure {s T : ℝ} {d : ℕ} (ρ : WT s T d) :
    IsProbabilityMeasure ρ.toMeasure :=
  ρ.1.instIsProbabilityMeasureToMeasure

/-- Two tight 1-Wasserstein laws are equal when their underlying probability measures coincide. -/
@[ext]
lemma ext {s T : ℝ} {d : ℕ} {ρ ν : WT s T d}
    (h : (ρ : ProbabilityMeasure (RepPathSpace s T d)) =
      (ν : ProbabilityMeasure (RepPathSpace s T d))) : ρ = ν :=
  Subtype.ext (BorelWT.ext h)

@[simp]
lemma coe_mk {s T : ℝ} {d : ℕ} (μ : ProbabilityMeasure (RepPathSpace s T d))
    (hμ : TauCeti.HasFiniteMoment 1 (μ : Measure (RepPathSpace s T d)))
    (hsupp : HasSeparableSupport (μ : Measure (RepPathSpace s T d))) :
    (mk μ hμ hsupp : ProbabilityMeasure (RepPathSpace s T d)) = μ :=
  BorelWT.coe_mk μ hμ

@[simp]
lemma toMeasure_mk {s T : ℝ} {d : ℕ} (μ : ProbabilityMeasure (RepPathSpace s T d))
    (hμ : TauCeti.HasFiniteMoment 1 (μ : Measure (RepPathSpace s T d)))
    (hsupp : HasSeparableSupport (μ : Measure (RepPathSpace s T d))) :
    (mk μ hμ hsupp).toMeasure = (μ : Measure (RepPathSpace s T d)) :=
  BorelWT.toMeasure_mk μ hμ

@[simp]
lemma toMeasure_toBorelWT {s T : ℝ} {d : ℕ} (ρ : WT s T d) :
    (ρ : BorelWT s T d).toMeasure = ρ.toMeasure := by rfl

lemma hasFiniteMoment {s T : ℝ} {d : ℕ} (ρ : WT s T d) :
    TauCeti.HasFiniteMoment 1 ρ.toMeasure :=
  ρ.1.hasFiniteMoment

lemma wEDist_triangle {s T : ℝ} {d : ℕ} (ρ σ ν : WT s T d) :
    BorelWT.wEDist ρ.1 ν.1 ≤ BorelWT.wEDist ρ.1 σ.1 + BorelWT.wEDist σ.1 ν.1 := by
  obtain ⟨S, hS_cl, hS_sep, hρ, hσ, hν⟩ :=
    exists_common_separable_support_triple ρ.2 σ.2 ν.2
  have : CompleteSpace S := hS_cl.completeSpace_coe
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  have : PolishSpace S := ⟨⟩
  rw [← wassersteinEDist_liftToSubspace hS_cl ρ.1 ν.1 hρ hν,
    ← wassersteinEDist_liftToSubspace hS_cl ρ.1 σ.1 hρ hσ,
    ← wassersteinEDist_liftToSubspace hS_cl σ.1 ν.1 hσ hν]
  exact TauCeti.wassersteinEDist_triangle measurable_edist le_rfl _ _ _

lemma eq_of_wEDist_eq_zero {s T : ℝ} {d : ℕ} {ρ ν : WT s T d}
    (h : BorelWT.wEDist ρ.1 ν.1 = 0) : ρ = ν := by
  obtain ⟨S, hS_cl, hS_sep, hρ, hν⟩ := exists_common_separable_support_pair ρ.2 ν.2
  have : CompleteSpace S := hS_cl.completeSpace_coe
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  have : PolishSpace S := ⟨⟩
  rw [← wassersteinEDist_liftToSubspace hS_cl ρ.1 ν.1 hρ hν] at h
  have heq := TauCeti.eq_of_wassersteinEDist_eq_zero one_ne_zero _ _ h
  refine ext (ProbabilityMeasure.toMeasure_injective ?_)
  change ρ.1.toMeasure = ν.1.toMeasure
  rw [← map_liftToSubspace hS_cl ρ.1 hρ, ← map_liftToSubspace hS_cl ν.1 hν, heq]

/-- 1-Wasserstein metric space structure on `WT s T d`. -/
noncomputable instance instMetricSpace (s T : ℝ) (d : ℕ) : MetricSpace (WT s T d) :=
  let : PseudoEMetricSpace (WT s T d) :=
    PseudoEMetricSpace.ofEDist (fun ρ ν ↦ BorelWT.wEDist ρ.1 ν.1)
      (fun ρ ↦ BorelWT.wEDist_self ρ.1)
      (fun ρ ν ↦ BorelWT.wEDist_comm ρ.1 ν.1)
      (fun ρ σ ν ↦ wEDist_triangle ρ σ ν)
  let : EMetricSpace (WT s T d) :=
    { eq_of_edist_eq_zero := fun h ↦ eq_of_wEDist_eq_zero h }
  EMetricSpace.toMetricSpace fun ρ ν ↦ BorelWT.wEDist_ne_top ρ.1 ν.1

@[simp]
lemma edist_def {s T : ℝ} {d : ℕ} (ρ ν : WT s T d) :
    edist ρ ν = TauCeti.wassersteinEDist 1 ρ.toMeasure ν.toMeasure :=
  BorelWT.wEDist_def ρ.1 ν.1

@[simp]
lemma dist_def {s T : ℝ} {d : ℕ} (ρ ν : WT s T d) :
    dist ρ ν = (TauCeti.wassersteinEDist 1 ρ.toMeasure ν.toMeasure).toReal :=
  BorelWT.wDist_def ρ.1 ν.1

lemma dist_eq_wDist {s T : ℝ} {d : ℕ} (ρ ν : WT s T d) :
    dist ρ ν = BorelWT.wDist (ρ : BorelWT s T d) (ν : BorelWT s T d) := by
  rw [dist_def, BorelWT.wDist_def, toMeasure_toBorelWT, toMeasure_toBorelWT]

lemma edist_lt_top {s T : ℝ} {d : ℕ} (ρ ν : WT s T d) : edist ρ ν < ⊤ :=
  (edist_ne_top ρ ν).lt_top

lemma edist_eq_transportCost {s T : ℝ} {d : ℕ} (ρ ν : WT s T d) :
    edist ρ ν = TauCeti.transportCost
      (fun z : RepPathSpace s T d × RepPathSpace s T d ↦ edist z.1 z.2)
      ρ.toMeasure ν.toMeasure :=
  BorelWT.wEDist_eq_transportCost ρ.1 ν.1

/-- `WT s T d` is complete under the 1-Wasserstein metric. -/
instance instCompleteSpace (s T : ℝ) (d : ℕ) : CompleteSpace (WT s T d) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨S, hS_cl, hS_sep, hS_null⟩ :=
    exists_common_separable_support (fun n ↦ (u n).toMeasure) (fun n ↦ (u n).2)
  have : CompleteSpace S := hS_cl.completeSpace_coe
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  have : PolishSpace S := ⟨⟩
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  let v : ℕ → TauCeti.WassersteinSpace 1 S :=
    fun n ↦ liftToSubspace hS_cl (u n).1 (hS_null n)
  have hv_dist : ∀ m n, dist (v m) (v n) = dist (u m) (u n) := fun m n ↦ by
    rw [TauCeti.WassersteinSpace.dist_def, dist_def]
    congr 1
    exact wassersteinEDist_liftToSubspace hS_cl (u m).1 (u n).1 (hS_null m) (hS_null n)
  have hv_cauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦ by rw [hv_dist m n]; exact hN m hm n hn⟩
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  let μlim : Measure (RepPathSpace s T d) :=
    ((w : ProbabilityMeasure S) : Measure S).map (Subtype.val : S → RepPathSpace s T d)
  have hprob : IsProbabilityMeasure μlim :=
    (Measure.isProbabilityMeasure_map_iff continuous_subtype_val.measurable.aemeasurable).mpr
      inferInstance
  have hfin : TauCeti.HasFiniteMoment 1 μlim :=
    (TauCeti.WassersteinSpace.hasFiniteMoment w).map (fun γ ↦ measurable_edist_left_repPathSpace γ)
      continuous_subtype_val.measurable isometry_subtype_coe.lipschitzWith
  have hsupp : HasSeparableSupport μlim := by
    refine ⟨S, hS_cl, hS_sep, ?_⟩
    rw [Measure.map_apply continuous_subtype_val.measurable hS_cl.measurableSet.compl]
    have hempty : (Subtype.val : S → RepPathSpace s T d) ⁻¹' Sᶜ = ∅ := by
      ext x; simp
    rw [hempty, measure_empty]
  let ρlim : WT s T d := mk ⟨μlim, hprob⟩ hfin hsupp
  refine ⟨ρlim, ?_⟩
  rw [Metric.tendsto_atTop] at hw ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hw ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have heq : dist (u n) ρlim = dist (v n) w := by
    rw [dist_def, TauCeti.WassersteinSpace.dist_def]
    congr 1
    have hme : MeasurableEmbedding (Subtype.val : S → RepPathSpace s T d) :=
      MeasurableEmbedding.subtype_coe hS_cl.measurableSet
    change TauCeti.wassersteinEDist 1 (u n).1.toMeasure ρlim.toMeasure = _
    have hlim : ρlim.toMeasure =
        ((w : ProbabilityMeasure S) : Measure S).map (Subtype.val : S → RepPathSpace s T d) :=
      WT.toMeasure_mk _ _ _
    rw [← map_liftToSubspace hS_cl (u n).1 (hS_null n), hlim]
    exact TauCeti.wassersteinEDist_map_eq hme isometry_subtype_coe _ _
  rw [heq]
  exact hN n hn

lemma exists_isOptimalCoupling {s T : ℝ} {d : ℕ} (ρ ν : WT s T d) :
    ∃ π : Measure (RepPathSpace s T d × RepPathSpace s T d),
      TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2) π ρ.toMeasure ν.toMeasure := by
  obtain ⟨S, hS_cl, hS_sep, hρ, hν⟩ := exists_common_separable_support_pair ρ.2 ν.2
  have : CompleteSpace S := hS_cl.completeSpace_coe
  have : SecondCountableTopology S := UniformSpace.secondCountable_of_separable S
  have : PolishSpace S := ⟨⟩
  let ρS : Measure S := (liftToSubspace hS_cl ρ.1 hρ : ProbabilityMeasure S)
  let νS : Measure S := (liftToSubspace hS_cl ν.1 hν : ProbabilityMeasure S)
  obtain ⟨πS, hπS⟩ := TauCeti.exists_isOptimalCoupling_edist ρS νS
  let f : S × S → RepPathSpace s T d × RepPathSpace s T d := Prod.map Subtype.val Subtype.val
  have hf : Measurable f :=
    continuous_subtype_val.measurable.prodMap continuous_subtype_val.measurable
  refine ⟨πS.map f, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hf,
        show Prod.fst ∘ f = Subtype.val ∘ Prod.fst from rfl,
        ← Measure.map_map continuous_subtype_val.measurable measurable_fst,
        ← Measure.fst, hπS.toIsCoupling.fst_eq]
      exact map_liftToSubspace hS_cl ρ.1 hρ
    · rw [Measure.snd, Measure.map_map measurable_snd hf,
        show Prod.snd ∘ f = Subtype.val ∘ Prod.snd from rfl,
        ← Measure.map_map continuous_subtype_val.measurable measurable_snd,
        ← Measure.snd, hπS.toIsCoupling.snd_eq]
      exact map_liftToSubspace hS_cl ν.1 hν
  · rw [lintegral_map (measurable_edist_repPathSpace s T d) hf]
    have hcost : ∫⁻ z : S × S, edist (f z).1 (f z).2 ∂πS = ∫⁻ z : S × S, edist z.1 z.2 ∂πS :=
      lintegral_congr fun _ ↦ rfl
    rw [hcost, hπS.lintegral_eq, ← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist,
      ← edist_eq_transportCost, edist_def]
    exact wassersteinEDist_liftToSubspace hS_cl ρ.1 ν.1 hρ hν

lemma dist_eq_integral_optimal {s T : ℝ} {d : ℕ} {ρ ν : WT s T d}
    {π : Measure (RepPathSpace s T d × RepPathSpace s T d)}
    (hπ : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2) π ρ.toMeasure ν.toMeasure) :
    dist ρ ν = ∫ z, dist z.1 z.2 ∂π := by
  have hprob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hint := BorelWT.integrable_dist_of_isCoupling hπ.toIsCoupling
  have hof : ∫⁻ z, edist z.1 z.2 ∂π = ENNReal.ofReal (∫ z, dist z.1 z.2 ∂π) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ dist_nonneg)]
    exact lintegral_congr fun z ↦ edist_dist z.1 z.2
  have heq : ENNReal.ofReal (dist ρ ν) = ENNReal.ofReal (∫ z, dist z.1 z.2 ∂π) := by
    rw [← edist_dist, edist_eq_transportCost, ← hπ.lintegral_eq, hof]
  exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (integral_nonneg fun _ ↦ dist_nonneg)).mp heq

lemma dist_le_integral {s T : ℝ} {d : ℕ} {ρ ν : WT s T d}
    {π : Measure (RepPathSpace s T d × RepPathSpace s T d)}
    (hπ : TauCeti.IsCoupling π ρ.toMeasure ν.toMeasure) :
    dist ρ ν ≤ ∫ z, dist z.1 z.2 ∂π :=
  BorelWT.wDist_le_integral hπ

/-- Pushforward of a tight Wasserstein law along a measurable Lipschitz map. -/
noncomputable def map {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) (ρ : WT s₁ T₁ d₁) : WT s₂ T₂ d₂ :=
  ⟨BorelWT.map f hf hLip ρ.1, by
    rw [BorelWT.toMeasure_map]
    exact ρ.2.map_of_continuous hLip.continuous⟩

@[simp]
lemma toBorelWT_map {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) (ρ : WT s₁ T₁ d₁) :
    (map f hf hLip ρ : BorelWT s₂ T₂ d₂) = BorelWT.map f hf hLip (ρ : BorelWT s₁ T₁ d₁) := by rfl

@[simp]
lemma coe_map {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) (ρ : WT s₁ T₁ d₁) :
    (map f hf hLip ρ : ProbabilityMeasure (RepPathSpace s₂ T₂ d₂)) =
      (ρ : ProbabilityMeasure (RepPathSpace s₁ T₁ d₁)).map f :=
  BorelWT.coe_map f hf hLip ρ.1

@[simp]
lemma toMeasure_map {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) (ρ : WT s₁ T₁ d₁) :
    (map f hf hLip ρ).toMeasure = ρ.toMeasure.map f :=
  BorelWT.toMeasure_map f hf hLip ρ.1

lemma lipschitzWith_map {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) :
    LipschitzWith K (map f hf hLip) :=
  LipschitzWith.of_dist_le_mul fun ρ ν ↦ BorelWT.wDist_map_le f hf hLip ρ.1 ν.1

lemma edist_map_le {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) (ρ ν : WT s₁ T₁ d₁) :
    edist (map f hf hLip ρ) (map f hf hLip ν) ≤ K * edist ρ ν :=
  (lipschitzWith_map f hf hLip).edist_le_mul ρ ν

lemma dist_map_le {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) (ρ ν : WT s₁ T₁ d₁) :
    dist (map f hf hLip ρ) (map f hf hLip ν) ≤ K * dist ρ ν :=
  (lipschitzWith_map f hf hLip).dist_le_mul ρ ν

/-- Pushforward of a tight Wasserstein law along a Borel-measurable map whose pushforward has
finite first moment and separable support. -/
noncomputable def mapMeas {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (ρ : WT s₁ T₁ d₁)
    (hfin : TauCeti.HasFiniteMoment 1 (ρ.toMeasure.map f))
    (hsupp : HasSeparableSupport (ρ.toMeasure.map f)) : WT s₂ T₂ d₂ :=
  ⟨BorelWT.mapMeas f hf ρ.1 hfin,
    (BorelWT.toMeasure_mapMeas f hf ρ.1 hfin).symm ▸ hsupp⟩

@[simp]
lemma coe_mapMeas {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (ρ : WT s₁ T₁ d₁)
    (hfin : TauCeti.HasFiniteMoment 1 (ρ.toMeasure.map f))
    (hsupp : HasSeparableSupport (ρ.toMeasure.map f)) :
    (mapMeas f hf ρ hfin hsupp : ProbabilityMeasure (RepPathSpace s₂ T₂ d₂)) =
      (ρ : ProbabilityMeasure (RepPathSpace s₁ T₁ d₁)).map f :=
  BorelWT.coe_mapMeas f hf ρ.1 hfin

@[simp]
lemma toMeasure_mapMeas {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (ρ : WT s₁ T₁ d₁)
    (hfin : TauCeti.HasFiniteMoment 1 (ρ.toMeasure.map f))
    (hsupp : HasSeparableSupport (ρ.toMeasure.map f)) :
    (mapMeas f hf ρ hfin hsupp).toMeasure = ρ.toMeasure.map f :=
  BorelWT.toMeasure_mapMeas f hf ρ.1 hfin

lemma map_eq_mapMeas {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) (ρ : WT s₁ T₁ d₁) :
    map f hf hLip ρ =
      mapMeas f hf ρ
        (ρ.hasFiniteMoment.map (fun γ ↦ measurable_edist_left_repPathSpace γ) hf hLip)
        (ρ.2.map_of_continuous hLip.continuous) :=
  ext (ProbabilityMeasure.toMeasure_injective
    ((toMeasure_map f hf hLip ρ).trans (toMeasure_mapMeas f hf ρ _ _).symm))

/-- Extended 1-Wasserstein displacement bound for Borel-measurable maps on `WT`. -/
theorem wassersteinEDist_map_le_ofReal_sup {s₀ s₁ T₀ T₁ : ℝ} {d₀ d₁ : ℕ}
    {f₁ f₂ : RepPathSpace s₀ T₀ d₀ → RepPathSpace s₁ T₁ d₁}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (ρ₀ : WT s₀ T₀ d₀) {M : ℝ}
    (hbound : ∀ γ : RepPathSpace s₀ T₀ d₀, dist (f₁ γ) (f₂ γ) ≤ M) :
    TauCeti.wassersteinEDist 1 (ρ₀.toMeasure.map f₁) (ρ₀.toMeasure.map f₂) ≤
      ENNReal.ofReal M :=
  BorelWT.wassersteinEDist_map_le_ofReal_sup hf₁ hf₂ ρ₀.1 hbound

/-- 1-Wasserstein displacement bound for Borel-measurable maps on `WT`. -/
theorem wassersteinDist_map_le_sup {s₀ s₁ T₀ T₁ : ℝ} {d₀ d₁ : ℕ}
    {f₁ f₂ : RepPathSpace s₀ T₀ d₀ → RepPathSpace s₁ T₁ d₁}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (ρ₀ : WT s₀ T₀ d₀) {M : ℝ}
    (hbound : ∀ γ : RepPathSpace s₀ T₀ d₀, dist (f₁ γ) (f₂ γ) ≤ M) :
    (TauCeti.wassersteinEDist 1 (ρ₀.toMeasure.map f₁) (ρ₀.toMeasure.map f₂)).toReal ≤ M :=
  BorelWT.wassersteinDist_map_le_sup hf₁ hf₂ ρ₀.1 hbound

/-- Supremum-form 1-Wasserstein displacement bound for Borel-measurable maps on `WT`. -/
theorem wassersteinDist_map_le_iSup {s₀ s₁ T₀ T₁ : ℝ} {d₀ d₁ : ℕ}
    {f₁ f₂ : RepPathSpace s₀ T₀ d₀ → RepPathSpace s₁ T₁ d₁}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (ρ₀ : WT s₀ T₀ d₀)
    (hbdd : BddAbove (Set.range fun γ : RepPathSpace s₀ T₀ d₀ ↦ dist (f₁ γ) (f₂ γ))) :
    (TauCeti.wassersteinEDist 1 (ρ₀.toMeasure.map f₁) (ρ₀.toMeasure.map f₂)).toReal ≤
      ⨆ γ : RepPathSpace s₀ T₀ d₀, dist (f₁ γ) (f₂ γ) :=
  BorelWT.wassersteinDist_map_le_iSup hf₁ hf₂ ρ₀.1 hbdd

lemma hasFiniteMoment_map_of_dist_le {s₀ s₁ T₀ T₁ : ℝ} {d₀ d₁ : ℕ}
    {f₁ f₂ : RepPathSpace s₀ T₀ d₀ → RepPathSpace s₁ T₁ d₁}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (ρ₀ : WT s₀ T₀ d₀)
    (hfin₁ : TauCeti.HasFiniteMoment 1 (ρ₀.toMeasure.map f₁)) {M : ℝ}
    (hbound : ∀ γ : RepPathSpace s₀ T₀ d₀, dist (f₁ γ) (f₂ γ) ≤ M) :
    TauCeti.HasFiniteMoment 1 (ρ₀.toMeasure.map f₂) :=
  BorelWT.hasFiniteMoment_map_of_dist_le hf₁ hf₂ ρ₀.1 hfin₁ hbound

/-- Pointwise displacement bound for 1-Wasserstein pushforwards along Borel-measurable maps
on `WT`. -/
theorem dist_map_le_sup {s₀ s₁ T₀ T₁ : ℝ} {d₀ d₁ : ℕ}
    {f₁ f₂ : RepPathSpace s₀ T₀ d₀ → RepPathSpace s₁ T₁ d₁}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (ρ₀ : WT s₀ T₀ d₀)
    (hfin₁ : TauCeti.HasFiniteMoment 1 (ρ₀.toMeasure.map f₁))
    (hsupp₁ : HasSeparableSupport (ρ₀.toMeasure.map f₁))
    (hfin₂ : TauCeti.HasFiniteMoment 1 (ρ₀.toMeasure.map f₂))
    (hsupp₂ : HasSeparableSupport (ρ₀.toMeasure.map f₂)) {M : ℝ}
    (hbound : ∀ γ : RepPathSpace s₀ T₀ d₀, dist (f₁ γ) (f₂ γ) ≤ M) :
    dist (mapMeas f₁ hf₁ ρ₀ hfin₁ hsupp₁) (mapMeas f₂ hf₂ ρ₀ hfin₂ hsupp₂) ≤ M :=
  BorelWT.wDist_map_le_sup hf₁ hf₂ ρ₀.1 hfin₁ hfin₂ hbound

/-- Supremum-form 1-Wasserstein displacement bound for Borel-measurable maps on `WT`. -/
theorem dist_map_le_iSup {s₀ s₁ T₀ T₁ : ℝ} {d₀ d₁ : ℕ}
    {f₁ f₂ : RepPathSpace s₀ T₀ d₀ → RepPathSpace s₁ T₁ d₁}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (ρ₀ : WT s₀ T₀ d₀)
    (hfin₁ : TauCeti.HasFiniteMoment 1 (ρ₀.toMeasure.map f₁))
    (hsupp₁ : HasSeparableSupport (ρ₀.toMeasure.map f₁))
    (hfin₂ : TauCeti.HasFiniteMoment 1 (ρ₀.toMeasure.map f₂))
    (hsupp₂ : HasSeparableSupport (ρ₀.toMeasure.map f₂))
    (hbdd : BddAbove (Set.range fun γ : RepPathSpace s₀ T₀ d₀ ↦ dist (f₁ γ) (f₂ γ))) :
    dist (mapMeas f₁ hf₁ ρ₀ hfin₁ hsupp₁) (mapMeas f₂ hf₂ ρ₀ hfin₂ hsupp₂) ≤
      ⨆ γ : RepPathSpace s₀ T₀ d₀, dist (f₁ γ) (f₂ γ) :=
  BorelWT.wDist_map_le_iSup hf₁ hf₂ ρ₀.1 hfin₁ hfin₂ hbdd

/-- Specialization of `WT.dist_map_le_sup` to Lipschitz maps via `WT.map`. -/
theorem dist_map_le_sup_of_lipschitz {s₀ s₁ T₀ T₁ : ℝ} {d₀ d₁ : ℕ} {K₁ K₂ : ℝ≥0}
    {f₁ f₂ : RepPathSpace s₀ T₀ d₀ → RepPathSpace s₁ T₁ d₁}
    (hf₁ : Measurable f₁) (hLip₁ : LipschitzWith K₁ f₁)
    (hf₂ : Measurable f₂) (hLip₂ : LipschitzWith K₂ f₂)
    (ρ₀ : WT s₀ T₀ d₀) {M : ℝ}
    (hbound : ∀ γ : RepPathSpace s₀ T₀ d₀, dist (f₁ γ) (f₂ γ) ≤ M) :
    dist (map f₁ hf₁ hLip₁ ρ₀) (map f₂ hf₂ hLip₂ ρ₀) ≤ M :=
  BorelWT.wDist_map_le_sup_of_lipschitz hf₁ hLip₁ hf₂ hLip₂ ρ₀.1 hbound

/-- Time-restriction pushforward `WT s T₂ d → WT s T₁ d` for `T₁ ≤ T₂`. -/
@[expose] noncomputable def restrPush {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) (ρ : WT s T₂ d) :
    WT s T₁ d :=
  map (RepPathSpace.restr hT) (RepPathSpace.measurable_restr hT)
    (RepPathSpace.lipschitzWith_restr hT) ρ

@[simp]
lemma toBorelWT_restrPush {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) (ρ : WT s T₂ d) :
    (restrPush hT ρ : BorelWT s T₁ d) = BorelWT.restrPush hT (ρ : BorelWT s T₂ d) := by rfl

lemma lipschitzWith_restrPush {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) :
    LipschitzWith 1 (restrPush (s := s) (d := d) hT) :=
  lipschitzWith_map _ _ _

lemma dist_restrPush_le {s T₁ T₂ : ℝ} {d : ℕ} (hT : T₁ ≤ T₂) (ρ ν : WT s T₂ d) :
    dist (restrPush hT ρ) (restrPush hT ν) ≤ dist ρ ν :=
  BorelWT.wDist_restrPush_le hT ρ.1 ν.1

@[simp]
lemma restrPush_refl {s T : ℝ} {d : ℕ} (ρ : WT s T d) :
    restrPush (s := s) (d := d) le_rfl ρ = ρ :=
  Subtype.ext (BorelWT.restrPush_refl ρ.1)

@[simp]
lemma restrPush_comp {s T₁ T₂ T₃ : ℝ} {d : ℕ} (h₁₂ : T₁ ≤ T₂) (h₂₃ : T₂ ≤ T₃)
    (ρ : WT s T₃ d) :
    restrPush h₁₂ (restrPush h₂₃ ρ) = restrPush (h₁₂.trans h₂₃) ρ :=
  Subtype.ext (BorelWT.restrPush_comp h₁₂ h₂₃ ρ.1)

lemma restrPush_map_eq {s T : ℝ} {d : ℕ} {K : ℝ≥0} (hT : 0 ≤ T)
    {f : RepPathSpace s 0 d → RepPathSpace s T d}
    (hf : Measurable f) (hLip : LipschitzWith K f)
    (hinit : ∀ γ₀ : RepPathSpace s 0 d, (f γ₀).initRestr hT = γ₀) (ρ₀ : WT s 0 d) :
    restrPush hT (map f hf hLip ρ₀) = ρ₀ :=
  Subtype.ext (BorelWT.restrPush_map_eq hT hf hLip hinit ρ₀.1)

/-- Dirac measure at a represented path `γ`, viewed in `WT s T d`. -/
noncomputable def dirac {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) : WT s T d :=
  ⟨BorelWT.dirac γ, by rw [BorelWT.toMeasure_dirac]; exact hasSeparableSupport_dirac γ⟩

@[simp]
lemma toBorelWT_dirac {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) :
    (dirac γ : BorelWT s T d) = BorelWT.dirac γ := by rfl

@[simp]
lemma toProbabilityMeasure_dirac {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) :
    (dirac γ : ProbabilityMeasure (RepPathSpace s T d)) = diracProba γ :=
  BorelWT.toProbabilityMeasure_dirac γ

@[simp]
lemma toMeasure_dirac {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) :
    (dirac γ).toMeasure = Measure.dirac γ :=
  BorelWT.toMeasure_dirac γ

lemma dist_dirac_dirac {s T : ℝ} {d : ℕ} (γ ξ : RepPathSpace s T d) :
    dist (dirac γ) (dirac ξ) = dist γ ξ :=
  BorelWT.wDist_dirac_dirac γ ξ

/-- Empirical measure `(1 / N) ∑ i, δ_{γ i}` of `N > 0` paths in `WT s T d`. -/
noncomputable def empirical {s T : ℝ} {d N : ℕ} (hN : 0 < N)
    (γ : Fin N → RepPathSpace s T d) : WT s T d :=
  ⟨BorelWT.empirical hN γ, hasSeparableSupport_empirical hN γ⟩

@[simp]
lemma toBorelWT_empirical {s T : ℝ} {d N : ℕ} (hN : 0 < N)
    (γ : Fin N → RepPathSpace s T d) :
    (empirical hN γ : BorelWT s T d) = BorelWT.empirical hN γ := by rfl

@[simp]
lemma toMeasure_empirical {s T : ℝ} {d N : ℕ} (hN : 0 < N)
    (γ : Fin N → RepPathSpace s T d) :
    (empirical hN γ).toMeasure = ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹ • Measure.dirac (γ i)) :=
  BorelWT.toMeasure_empirical hN γ

/-- `WT s T d` is nonempty whenever the speed bound `s ≥ 0`. -/
lemma nonempty_of_nonneg {s T : ℝ} {d : ℕ} (hs : 0 ≤ s) : Nonempty (WT s T d) :=
  ⟨dirac (RepPathSpace.const hs 0)⟩

end WT

/-- Initial-datum fiber `\mathcal{P}_I(\Omega_s^T)` in `WT s T d`: tight probability laws on
`RepPathSpace s T d` whose time restriction to `(-∞, 0]` equals `ρ₀`. -/
@[expose] def ICFiber {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (ρ₀ : WT s 0 d) : Set (WT s T d) :=
  { ρ | WT.restrPush hT ρ = ρ₀ }

lemma icFiber_def {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (ρ₀ : WT s 0 d) :
    ICFiber hT ρ₀ = { ρ | WT.restrPush hT ρ = ρ₀ } := by rfl

@[simp, grind =]
lemma mem_icFiber_iff {s T : ℝ} {d : ℕ} {hT : 0 ≤ T} {ρ₀ : WT s 0 d} {ρ : WT s T d} :
    ρ ∈ ICFiber hT ρ₀ ↔ WT.restrPush hT ρ = ρ₀ :=
  Iff.rfl

/-- The initial-datum fiber `ICFiber hT ρ₀` is a closed subset of `WT s T d`. -/
lemma isClosed_icFiber {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (ρ₀ : WT s 0 d) :
    IsClosed (ICFiber hT ρ₀) :=
  isClosed_singleton.preimage (WT.lipschitzWith_restrPush hT).continuous

/-- The initial-datum fiber `ICFiber hT ρ₀` is nonempty via constant-velocity extension. -/
lemma nonempty_icFiber {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (ρ₀ : WT s 0 d) :
    (ICFiber hT ρ₀).Nonempty :=
  ⟨WT.map (RepPathSpace.extendConstVel hT) (RepPathSpace.measurable_extendConstVel hT)
    (RepPathSpace.lipschitzWith_extendConstVel hT) ρ₀,
    WT.restrPush_map_eq hT (RepPathSpace.measurable_extendConstVel hT)
      (RepPathSpace.lipschitzWith_extendConstVel hT) (RepPathSpace.initRestr_extendConstVel hT) ρ₀⟩

/-- `ICFiber hT ρ₀` is a complete metric space as a closed subset of `WT s T d`. -/
instance completeSpace_icFiber {s T : ℝ} {d : ℕ} (hT : 0 ≤ T) (ρ₀ : WT s 0 d) :
    CompleteSpace (ICFiber hT ρ₀) :=
  (isClosed_icFiber hT ρ₀).completeSpace_coe

end SeparableSupportAndWT

end Papers.arxiv_2112_12806
