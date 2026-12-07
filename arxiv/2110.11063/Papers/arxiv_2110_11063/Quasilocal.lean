module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Covi, "Uniqueness for the
   Fractional Calderón Problem with Quasilocal Perturbations", arXiv:2110.11063v1 (submitted
   2021-10-21), https://arxiv.org/abs/2110.11063 (subsequently published in SIAM J. Math. Anal.,
   DOI: https://doi.org/10.1137/22m1478641). Original preprint copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalSobolev.DomainDuality
public import PaperLib.Analysis.FractionalSobolev.ExteriorDirichlet
public import PaperLib.Analysis.FractionalSobolev.RealSpace
public import PaperLib.Analysis.FractionalSobolev.SchrodingerRunge
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

/-!
# Quasilocal Operators, Finite Propagation, and Fractional Sobolev Preliminaries

This module formalizes the geometric definitions of Section 1 and the fractional Sobolev and
quasilocal operator preliminaries of Sections 2.1--2.2 of Giovanni Covi, *Uniqueness for the
Fractional Calderón Problem with Quasilocal Perturbations* (`arXiv:2110.11063v1`), proved under
standard Lean axioms on canonical fractional Sobolev and negative-order dual spaces.

## Main declarations

* **Exteriors and closed neighborhoods**: `exterior`, `closedNeighborhood`,
  `isCompact_closedNeighborhood_of_isCompact`, `subset_exterior_closedNeighborhood_of_isCompact`,
  `subset_exterior_closedNeighborhood_of_isClosed`,
  `subset_exterior_closedNeighborhood_of_isOpen_of_forall_dist_gt`.
* **Supports, global density, and compact-complement cutoffs**: `l2Support`, `hsSupport`,
  `hsSupport_eq_l2Support`, `hsSupport_subset_iff_mem_zeroOutsideSubmodule`,
  `l2Support_subset_iff_ae_eq_zero_compl`, `tildeSubmodule_univ_eq_top`,
  `mem_tildeSubmodule_of_isCompact_compl_disjoint_hsSupport`.
* **Fractional Laplacian UCP and Poincaré inequality**: `ucp_fracLaplacian`, `ucp_realFracSobolev`,
  `ucp_realFracSobolev_of_disjoint_support`, `poincare_fracLaplacian`, `poincare_fracLaplacian_sq`,
  `poincare_fracLaplacian_norm_sq`.
* **Operator spaces, finite propagation, and quasilocality**: `B0Submodule`, `mem_B0Submodule_iff`,
  `IsLocalOp`, `HasPropagationBound`, `HasFinitePropagation`, `propagation`,
  `hasPropagationBound_propagation`, `HasL2PropagationBound`, `HasL2FinitePropagation`,
  `l2Propagation`, `IsQuasilocal`, `IsL2Quasilocal`, `hasFinitePropagation_of_isLocalOp`,
  `propagation_eq_zero_of_isLocalOp`, `isQuasilocal_of_hasFinitePropagation`,
  `isQuasilocal_l2OpToHsNegCLM`, `isQuasilocal_opAdjoint`, `hasPropagationBound_opAdjoint`,
  `propagation_opAdjoint_eq`, `isL2Quasilocal_adjoint`, `opAdjoint_mem_B0Submodule`,
  `pairing_eq_zero_of_hasPropagationBound`,
  `pairing_eq_zero_of_hasPropagationBound_of_forall_dist_gt`.

## Source correspondence

* `MAIN.tex` (`arXiv:2110.11063v1`):
  * Section 1: exterior `Ω_e = ℝⁿ \ closure Ω` and closed neighborhood
    `N(A, r) = {x : dist(x, A) ≤ r}` (`exterior`, `closedNeighborhood`).
  * Section 2.1: Lemma 2.1 (`ucp_fracLaplacian`, `ucp_realFracSobolev`)
    and Lemma 2.2 (`poincare_fracLaplacian`, `poincare_fracLaplacian_sq`,
    `poincare_fracLaplacian_norm_sq`).
  * Section 2.2: `B_0(H^s, H^{-s})` (`B0Submodule`), Definitions 2.3--2.4 (`HasPropagationBound`,
    `HasFinitePropagation`, `propagation`, `IsQuasilocal`), and Lemma 2.5
    (`hasFinitePropagation_of_isLocalOp`, `isQuasilocal_of_hasFinitePropagation`,
    `isQuasilocal_l2OpToHsNegCLM`, `isQuasilocal_opAdjoint`, `opAdjoint_mem_B0Submodule`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_11063

open Filter FourierTransform FractionalSobolev MeasureTheory Metric PaperLib
  PaperLib.FractionalSobolev PaperLib.RealFracSobolev ProbabilityTheory Set TauCeti
  TauCeti.RealFracSobolev TopologicalSpace
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform
  InnerProductSpace NNReal Real SchwartzMap Topology

/-! ### Part 1: Exteriors and Closed Neighborhoods -/

section ExteriorAndNeighborhood

section Exterior

variable {E : Type*} [TopologicalSpace E]

/-- The exterior `A_e := (closure A)ᶜ` of a subset `A` of a topological space. -/
def exterior (A : Set E) : Set E := (closure A)ᶜ
theorem exterior_def (A : Set E) : exterior A = (closure A)ᶜ := by rfl
@[simp, grind =] theorem mem_exterior_iff {A : Set E} {x : E} : x ∈ exterior A ↔ x ∉ closure A :=
  Iff.rfl
theorem isOpen_exterior {A : Set E} : IsOpen (exterior A) := isClosed_closure.isOpen_compl
theorem exterior_anti {A B : Set E} (h : A ⊆ B) : exterior B ⊆ exterior A :=
  compl_subset_compl.mpr (closure_mono h)
@[simp] theorem exterior_empty : exterior (∅ : Set E) = Set.univ := by simp [exterior_def]
@[simp] theorem exterior_univ : exterior (Set.univ : Set E) = ∅ := by simp [exterior_def]
theorem disjoint_exterior (A : Set E) : Disjoint A (exterior A) :=
  disjoint_compl_right.mono_left subset_closure
theorem disjoint_closure_exterior (A : Set E) : Disjoint (closure A) (exterior A) :=
  disjoint_compl_right
theorem exterior_eq_compl_of_isClosed {A : Set E} (hA : IsClosed A) : exterior A = Aᶜ := by
  rw [exterior_def, hA.closure_eq]
@[simp] theorem exterior_closure (A : Set E) : exterior (closure A) = exterior A := by
  rw [exterior_def, closure_closure, exterior_def]

end Exterior

section ClosedNeighborhoodEMetric

variable {E : Type*} [PseudoEMetricSpace E]

/-- The closed `r`-neighborhood `N(A, r) := {x : Metric.infEDist x A ≤ ENNReal.ofReal r}` of `A`,
defined via `Metric.infEDist` so that `closedNeighborhood ∅ r = ∅`. -/
def closedNeighborhood (A : Set E) (r : ℝ) : Set E := Metric.cthickening r A

theorem closedNeighborhood_def (A : Set E) (r : ℝ) :
    closedNeighborhood A r = {x : E | Metric.infEDist x A ≤ ENNReal.ofReal r} := by rfl
theorem closedNeighborhood_eq_cthickening (A : Set E) (r : ℝ) :
    closedNeighborhood A r = Metric.cthickening r A := by rfl
@[simp, grind =] theorem mem_closedNeighborhood_iff {A : Set E} {r : ℝ} {x : E} :
    x ∈ closedNeighborhood A r ↔ Metric.infEDist x A ≤ ENNReal.ofReal r := Iff.rfl
theorem isClosed_closedNeighborhood {A : Set E} {r : ℝ} : IsClosed (closedNeighborhood A r) :=
  Metric.isClosed_cthickening
@[simp] theorem closedNeighborhood_empty (r : ℝ) : closedNeighborhood (∅ : Set E) r = ∅ :=
  Metric.cthickening_empty r
theorem subset_closedNeighborhood (A : Set E) (r : ℝ) : A ⊆ closedNeighborhood A r :=
  Metric.self_subset_cthickening (δ := r) A
theorem closedNeighborhood_mono_set {A B : Set E} (h : A ⊆ B) (r : ℝ) :
    closedNeighborhood A r ⊆ closedNeighborhood B r := Metric.cthickening_subset_of_subset r h
theorem closedNeighborhood_mono_radius (A : Set E) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    closedNeighborhood A r₁ ⊆ closedNeighborhood A r₂ := Metric.cthickening_mono hr A
@[simp] theorem closedNeighborhood_zero (A : Set E) : closedNeighborhood A 0 = closure A :=
  Metric.cthickening_zero A
@[simp] theorem closedNeighborhood_closure (A : Set E) (r : ℝ) :
    closedNeighborhood (closure A) r = closedNeighborhood A r := Metric.cthickening_closure
theorem exterior_closedNeighborhood_eq_compl (A : Set E) (r : ℝ) :
    exterior (closedNeighborhood A r) = (closedNeighborhood A r)ᶜ :=
  exterior_eq_compl_of_isClosed isClosed_closedNeighborhood
theorem mem_exterior_closedNeighborhood_iff {A : Set E} {r : ℝ} {x : E} :
    x ∈ exterior (closedNeighborhood A r) ↔ ENNReal.ofReal r < Metric.infEDist x A := by
  rw [exterior_closedNeighborhood_eq_compl, mem_compl_iff, mem_closedNeighborhood_iff, not_le]

/-- Triangle inclusion for iterated closed neighborhoods with nonnegative radii. -/
theorem closedNeighborhood_closedNeighborhood_subset (A : Set E) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    closedNeighborhood (closedNeighborhood A r₁) r₂ ⊆ closedNeighborhood A (r₁ + r₂) := by
  intro x hx; rw [mem_closedNeighborhood_iff] at hx ⊢
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt : Metric.infEDist x (closedNeighborhood A r₁) < ENNReal.ofReal r₂ + (ε : ℝ≥0∞) :=
    hx.trans_lt (ENNReal.lt_add_right ENNReal.ofReal_ne_top (ENNReal.coe_pos.mpr hε).ne')
  obtain ⟨y, hy, hxy⟩ := Metric.infEDist_lt_iff.mp hlt
  calc Metric.infEDist x A
      ≤ edist x y + Metric.infEDist y A := Metric.infEDist_le_edist_add_infEDist
    _ ≤ (ENNReal.ofReal r₂ + (ε : ℝ≥0∞)) + ENNReal.ofReal r₁ :=
        add_le_add hxy.le (mem_closedNeighborhood_iff.mp hy)
    _ = ENNReal.ofReal (r₁ + r₂) + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add hr₁ hr₂]; ac_rfl

/-- If `A ⊆ closedNeighborhood B r₁` (`0 ≤ r₁`, `0 ≤ r₂`), then
`closedNeighborhood A r₂ ⊆ closedNeighborhood B (r₁ + r₂)`. -/
theorem closedNeighborhood_subset_of_subset {A B : Set E} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hAB : A ⊆ closedNeighborhood B r₁) :
    closedNeighborhood A r₂ ⊆ closedNeighborhood B (r₁ + r₂) :=
  (closedNeighborhood_mono_set hAB r₂).trans
    (closedNeighborhood_closedNeighborhood_subset B hr₁ hr₂)

/-- Singleton symmetry: if `y ∈ exterior (closedNeighborhood A r)`, then
`A ⊆ exterior (closedNeighborhood {y} r)`. -/
theorem subset_exterior_closedNeighborhood_singleton {A : Set E} {r : ℝ} {y : E}
    (hy : y ∈ exterior (closedNeighborhood A r)) :
    A ⊆ exterior (closedNeighborhood {y} r) := fun x hx ↦ by
  rw [mem_exterior_closedNeighborhood_iff] at hy ⊢
  rw [Metric.infEDist_singleton, edist_comm]
  exact hy.trans_le (Metric.infEDist_le_edist_of_mem hx)

/-- Compact symmetry: if `K` is compact and `K ⊆ exterior (closedNeighborhood A r)`, then
`A ⊆ exterior (closedNeighborhood K r)`. -/
theorem subset_exterior_closedNeighborhood_of_isCompact {A K : Set E} {r : ℝ}
    (hK : IsCompact K) (hKA : K ⊆ exterior (closedNeighborhood A r)) :
    A ⊆ exterior (closedNeighborhood K r) := fun x hx ↦ by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  · rw [mem_exterior_closedNeighborhood_iff]
    obtain ⟨y, hyK, hy_eq⟩ := hK.exists_infEDist_eq_edist hKne x
    rw [hy_eq, edist_comm]
    exact (mem_exterior_closedNeighborhood_iff.mp (hKA hyK)).trans_le
      (Metric.infEDist_le_edist_of_mem hx)

end ClosedNeighborhoodEMetric

section ClosedNeighborhoodMetric

variable {E : Type*} [PseudoMetricSpace E]

/-- Any point in `exterior (closedNeighborhood A r)` has distance strictly greater than `r` from
every point of `A`. -/
theorem dist_gt_of_mem_exterior_closedNeighborhood {A : Set E} {r : ℝ} {x y : E}
    (hx : x ∈ exterior (closedNeighborhood A r)) (hy : y ∈ A) : r < dist x y := by
  have hlt : ENNReal.ofReal r < edist x y :=
    (mem_exterior_closedNeighborhood_iff.mp hx).trans_le (Metric.infEDist_le_edist_of_mem hy)
  rw [edist_dist] at hlt
  by_contra hle; push Not at hle; exact hlt.not_ge (ENNReal.ofReal_le_ofReal hle)

/-- In a proper metric space, every closed neighborhood of a compact set is compact. -/
theorem isCompact_closedNeighborhood_of_isCompact [ProperSpace E] {K : Set E}
    (hK : IsCompact K) (r : ℝ) : IsCompact (closedNeighborhood K r) := hK.cthickening

private theorem exists_infEDist_eq_edist_of_isClosed [ProperSpace E] {B : Set E}
    (hB : IsClosed B) (hBne : B.Nonempty) (x : E) :
    ∃ y ∈ B, Metric.infEDist x B = edist x y := by
  obtain ⟨y₁, hy₁⟩ := hBne
  have hy₁_mem : y₁ ∈ closedBall x (dist x y₁) := by rw [mem_closedBall, dist_comm]
  have hK_cpt : IsCompact (B ∩ closedBall x (dist x y₁)) :=
    (isCompact_closedBall x (dist x y₁)).inter_left hB
  obtain ⟨y₀, hy₀K, hy₀_eq⟩ := hK_cpt.exists_infEDist_eq_edist ⟨y₁, hy₁, hy₁_mem⟩ x
  refine ⟨y₀, hy₀K.1, le_antisymm (Metric.infEDist_le_edist_of_mem hy₀K.1)
    (Metric.le_infEDist.mpr fun y hyB ↦ ?_)⟩
  by_cases hyball : y ∈ closedBall x (dist x y₁)
  · rw [← hy₀_eq]; exact Metric.infEDist_le_edist_of_mem ⟨hyB, hyball⟩
  · have hlt : dist x y₁ < dist x y := by simpa [mem_closedBall, dist_comm, not_le] using hyball
    have hy₀_le : edist x y₀ ≤ edist x y₁ := by
      rw [← hy₀_eq]; exact Metric.infEDist_le_edist_of_mem ⟨hy₁, hy₁_mem⟩
    exact hy₀_le.trans (by rw [edist_dist, edist_dist]; exact ENNReal.ofReal_le_ofReal hlt.le)

/-- Closed symmetry in a proper metric space: if `B` is closed and
`B ⊆ exterior (closedNeighborhood A r)`, then `A ⊆ exterior (closedNeighborhood B r)`. -/
theorem subset_exterior_closedNeighborhood_of_isClosed [ProperSpace E] {A B : Set E} {r : ℝ}
    (hB : IsClosed B) (hBA : B ⊆ exterior (closedNeighborhood A r)) :
    A ⊆ exterior (closedNeighborhood B r) := fun x hx ↦ by
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · simp
  · rw [mem_exterior_closedNeighborhood_iff]
    obtain ⟨y, hyB, hy_eq⟩ := exists_infEDist_eq_edist_of_isClosed hB hBne x
    rw [hy_eq, edist_comm]
    exact (mem_exterior_closedNeighborhood_iff.mp (hBA hyB)).trans_le
      (Metric.infEDist_le_edist_of_mem hx)

end ClosedNeighborhoodMetric

section ClosedNeighborhoodNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space, if `0 ≤ r`, `V` is open, and every `x ∈ U`, `y ∈ V` satisfy
`r < dist x y`, then `V ⊆ exterior (closedNeighborhood U r)`. -/
theorem subset_exterior_closedNeighborhood_of_isOpen_of_forall_dist_gt {U V : Set E} {r : ℝ}
    (hr : 0 ≤ r) (hV : IsOpen V) (hsep : ∀ x ∈ U, ∀ y ∈ V, r < dist x y) :
    V ⊆ exterior (closedNeighborhood U r) := fun y hyV ↦ by
  rw [mem_exterior_closedNeighborhood_iff]
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV y hyV
  have hlt : ENNReal.ofReal r < ENNReal.ofReal (r + δ / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  refine hlt.trans_le (Metric.le_infEDist.mpr fun x hxU ↦ ?_)
  rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
  have hxy_gt : r < ‖x - y‖ := by simpa [dist_eq_norm] using hsep x hxU y hyV
  have hxy_pos : 0 < ‖x - y‖ := hr.trans_lt hxy_gt
  have hhalf_lt : δ / 2 < ‖x - y‖ := by
    by_contra hle; push Not at hle
    have hself := hsep x hxU x (hball (by rw [mem_ball, dist_eq_norm]; linarith))
    rw [dist_self] at hself; linarith
  set t : ℝ := (δ / 2) / ‖x - y‖
  have ht_pos : 0 < t := div_pos (half_pos hδ_pos) hxy_pos
  have ht_lt : t < 1 := (div_lt_one hxy_pos).mpr hhalf_lt
  set z : E := y + t • (x - y)
  have hz_ball : z ∈ ball y δ := by
    rw [mem_ball, dist_eq_norm, show z - y = t • (x - y) by simp [z], norm_smul,
      Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ (δ / 2) hxy_pos.ne']
    linarith
  have hxz_gt : r < dist x z := hsep x hxU z (hball hz_ball)
  have hxz_eq : dist x z = dist y x - δ / 2 := by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev y x,
      show x - z = (1 - t) • (x - y) by dsimp only [z]; rw [sub_smul, one_smul]; abel,
      norm_smul, Real.norm_of_nonneg (by linarith), sub_mul, one_mul,
      div_mul_cancel₀ (δ / 2) hxy_pos.ne']
  linarith

end ClosedNeighborhoodNormed

end ExteriorAndNeighborhood

/-! ### Part 2: Supports of `H^s` and `L²` Functions, Global Density, and Cutoffs -/

section SupportsAndDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Distributional support of an `L²(E)` function `u`, defined via `negSupport` at order `0`. -/
def l2Support (u : Lp ℝ 2 (volume : Measure E)) : Set E :=
  negSupport (le_refl 0) (lpToNegCLM E 0 u)

theorem l2Support_def (u : Lp ℝ 2 (volume : Measure E)) :
    l2Support u = negSupport (le_refl 0) (lpToNegCLM E 0 u) := by rfl

/-- Distributional support of `u : RealFracSobolev E s` (`0 ≤ s`). -/
def hsSupport {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev E s) : Set E :=
  negSupport hs (lpToNegCLM E s u.toLp)

theorem hsSupport_def {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    hsSupport hs u = negSupport hs (lpToNegCLM E s u.toLp) := by rfl

/-- `negSupport hs (lpToNegCLM E s f)` is independent of `s ≥ 0` and equals `l2Support f`. -/
theorem negSupport_lpToNegCLM_eq_l2Support {s : ℝ} (hs : 0 ≤ s)
    (f : Lp ℝ 2 (volume : Measure E)) :
    negSupport hs (lpToNegCLM E s f) = l2Support f := by
  rw [l2Support_def, negSupport_def, negSupport_def]; congr 1; ext φ
  simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    lpToNegCLM_apply_apply]
  rw [coe_testToTildeCLM, coe_testToTildeCLM]; congr 1
  refine Lp.ext ?_
  filter_upwards [ofCompactSupport_toLp_ae (s := s) φ.contDiff φ.hasCompactSupport,
    ofCompactSupport_toLp_ae (s := 0) φ.contDiff φ.hasCompactSupport] with x h1 h2
  exact h1.trans h2.symm

/-- For every `0 ≤ s` and `u : RealFracSobolev E s`, `hsSupport hs u = l2Support u.toLp`. -/
theorem hsSupport_eq_l2Support {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    hsSupport hs u = l2Support u.toLp := negSupport_lpToNegCLM_eq_l2Support hs u.toLp

theorem isClosed_l2Support (u : Lp ℝ 2 (volume : Measure E)) : IsClosed (l2Support u) :=
  isClosed_negSupport (le_refl 0) _
theorem isClosed_hsSupport {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    IsClosed (hsSupport hs u) := isClosed_negSupport hs _
@[simp] theorem l2Support_zero : l2Support (0 : Lp ℝ 2 (volume : Measure E)) = ∅ := by
  rw [l2Support_def, map_zero, negSupport_zero]
@[simp] theorem hsSupport_zero {s : ℝ} (hs : 0 ≤ s) :
    hsSupport hs (0 : RealFracSobolev E s) = ∅ := by
  rw [hsSupport_def, toLp_zero, map_zero, negSupport_zero]
theorem l2Support_add_subset (u v : Lp ℝ 2 (volume : Measure E)) :
    l2Support (u + v) ⊆ l2Support u ∪ l2Support v := by
  rw [l2Support_def, map_add]; exact negSupport_add_subset (le_refl 0) _ _
theorem l2Support_smul_subset (c : ℝ) (u : Lp ℝ 2 (volume : Measure E)) :
    l2Support (c • u) ⊆ l2Support u := by
  rw [l2Support_def, map_smul]; exact negSupport_smul_subset (le_refl 0) c _
@[simp] theorem l2Support_neg (u : Lp ℝ 2 (volume : Measure E)) : l2Support (-u) = l2Support u := by
  rw [l2Support_def, map_neg, negSupport_neg, l2Support_def]
theorem hsSupport_add_subset {s : ℝ} (hs : 0 ≤ s) (u v : RealFracSobolev E s) :
    hsSupport hs (u + v) ⊆ hsSupport hs u ∪ hsSupport hs v := by
  rw [hsSupport_eq_l2Support, hsSupport_eq_l2Support, hsSupport_eq_l2Support, toLp_add]
  exact l2Support_add_subset u.toLp v.toLp
theorem hsSupport_smul_subset {s : ℝ} (hs : 0 ≤ s) (c : ℝ) (u : RealFracSobolev E s) :
    hsSupport hs (c • u) ⊆ hsSupport hs u := by
  rw [hsSupport_eq_l2Support, hsSupport_eq_l2Support, toLp_smul]
  exact l2Support_smul_subset c u.toLp
@[simp] theorem hsSupport_neg {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    hsSupport hs (-u) = hsSupport hs u := by
  rw [hsSupport_eq_l2Support, hsSupport_eq_l2Support, toLp_neg, l2Support_neg]

/-- Domain `L²` restriction vanishes iff the function vanishes almost everywhere on `U`. -/
theorem restrictToDomainLp_eq_zero_iff_ae {U : Set E} (hU : MeasurableSet U)
    (u : Lp ℝ 2 (volume : Measure E)) :
    restrictToDomainLp U u = 0 ↔ ∀ᵐ x ∂volume, x ∈ U → u x = 0 := by
  rw [Lp.ext_iff, ← ae_restrict_iff' hU]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, coeFn_restrictToDomainLp U u,
      Lp.coeFn_zero ℝ 2 (volume.restrict U)] with x h1 h2 h3
    rw [← h2, h1, h3, Pi.zero_apply]
  · filter_upwards [h, coeFn_restrictToDomainLp U u,
      Lp.coeFn_zero ℝ 2 (volume.restrict U)] with x h1 h2 h3
    rw [h2, h1, h3, Pi.zero_apply]

/-- For closed `F`, `l2Support u ⊆ F` iff `u` vanishes almost everywhere outside `F`. -/
theorem l2Support_subset_iff_ae_eq_zero_compl {F : Set E} (hF : IsClosed F)
    (u : Lp ℝ 2 (volume : Measure E)) :
    l2Support u ⊆ F ↔ ∀ᵐ x ∂volume, x ∉ F → u x = 0 := by
  rw [l2Support_def, negSupport_subset_iff_restrictNegCLM_compl_eq_zero (le_refl 0) hF,
    restrictNegCLM_lpToNegCLM_eq_zero_iff hF.isOpen_compl u,
    restrictToDomainLp_eq_zero_iff_ae hF.isOpen_compl.measurableSet u]
  rfl

/-- An `L²` function has empty support iff it is zero. -/
theorem l2Support_eq_empty_iff (u : Lp ℝ 2 (volume : Measure E)) : l2Support u = ∅ ↔ u = 0 := by
  rw [← subset_empty_iff, l2Support_subset_iff_ae_eq_zero_compl isClosed_empty u]
  refine ⟨fun h ↦ Lp.ext ?_, ?_⟩
  · filter_upwards [h, Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x h1 h2
    rw [h1 (notMem_empty x), h2, Pi.zero_apply]
  · rintro rfl
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx _
    rw [hx, Pi.zero_apply]

/-- For closed `F`, `hsSupport hs u ⊆ F` iff `u ∈ zeroOutsideSubmodule E s F`. -/
theorem hsSupport_subset_iff_mem_zeroOutsideSubmodule {s : ℝ} (hs : 0 ≤ s) {F : Set E}
    (hF : IsClosed F) (u : RealFracSobolev E s) :
    hsSupport hs u ⊆ F ↔ u ∈ zeroOutsideSubmodule E s F := by
  rw [hsSupport_eq_l2Support hs u, l2Support_subset_iff_ae_eq_zero_compl hF u.toLp,
    mem_zeroOutsideSubmodule_iff]

/-- An `H^s` function (`0 ≤ s`) has empty support iff it is zero. -/
theorem hsSupport_eq_empty_iff {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    hsSupport hs u = ∅ ↔ u = 0 := by
  rw [hsSupport_eq_l2Support hs u, l2Support_eq_empty_iff]
  exact ⟨fun h ↦ toLp_injective (h.trans toLp_zero.symm), fun h ↦ by rw [h, toLp_zero]⟩

/-- Every element of `tildeSubmodule E s Ω` has support contained in `closure Ω`. -/
theorem hsSupport_subset_closure_of_mem_tildeSubmodule {s : ℝ} (hs : 0 ≤ s) {Ω : Set E}
    {u : RealFracSobolev E s} (hu : u ∈ tildeSubmodule E s Ω) :
    hsSupport hs u ⊆ closure Ω :=
  (hsSupport_subset_iff_mem_zeroOutsideSubmodule hs isClosed_closure u).mpr
    (tildeSubmodule_le_zeroOutsideSubmodule_closure s Ω hu)

/-- The `H^s`-support of a smooth compactly supported function lies in its topological support. -/
theorem hsSupport_ofCompactSupport_subset {s : ℝ} (hs : 0 ≤ s) {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    hsSupport hs (ofCompactSupport hf hc) ⊆ tsupport f := by
  rw [hsSupport_subset_iff_mem_zeroOutsideSubmodule hs (isClosed_tsupport f),
    mem_zeroOutsideSubmodule_iff]
  filter_upwards [ofCompactSupport_toLp_ae (s := s) hf hc] with x hx hnot
  rw [hx, image_eq_zero_of_notMem_tsupport hnot]

/-! #### Global Density of `C_c^∞(E)` in `H^s(E)` and Compact-Complement Cutoffs -/

private theorem conj_fourierChar_smul (a : ℝ) (z : ℂ) :
    (starRingEnd ℂ) (𝐞 a • z) = 𝐞 (-a) • (starRingEnd ℂ) z := by
  change (starRingEnd ℂ) ((𝐞 a : ℂ) * z) = (𝐞 (-a) : ℂ) * (starRingEnd ℂ) z
  rw [map_mul, ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]

private theorem star_fourier_of_im_eq_zero (φ : 𝓢(E, ℂ)) (hreal : ∀ x : E, (φ x).im = 0)
    (ξ : E) : star ((𝓕 φ) ξ) = (𝓕 φ) (-ξ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [conj_fourierChar_smul, Complex.conj_eq_iff_im.mpr (hreal x), inner_neg_right, neg_neg]

private theorem fourier_im_eq_zero_of_conj_even (G : 𝓢(E, ℂ))
    (heven : ∀ ξ : E, star (G ξ) = G (-ξ)) (x : E) : ((𝓕 G) x).im = 0 := by
  rw [← Complex.conj_eq_iff_im]; change star ((𝓕 G) x) = (𝓕 G) x
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, Complex.star_def, ← integral_conj]
  have hcongr : (∫ v : E, (starRingEnd ℂ) (𝐞 (-⟪v, x⟫_ℝ) • G v)) =
      ∫ v : E, 𝐞 (-⟪-v, x⟫_ℝ) • G (-v) := by
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only
    rw [conj_fourierChar_smul, ← Complex.star_def, heven v, inner_neg_left, neg_neg]
  rw [hcongr]; exact integral_neg_eq_self (fun v : E ↦ 𝐞 (-⟪v, x⟫_ℝ) • G v) volume

private theorem fourierMultiplier_japaneseBracket_im_eq_zero (t : ℝ) (φ : 𝓢(E, ℂ))
    (hreal : ∀ x : E, (φ x).im = 0) (x : E) :
    (SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)) φ x).im = 0 := by
  rw [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_apply_eq_fourier_neg]
  set m : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)
  have hm : m.HasTemperateGrowth := by fun_prop
  refine fourier_im_eq_zero_of_conj_even (SchwartzMap.smulLeftCLM ℂ m (𝓕 φ)) (fun ξ ↦ ?_) (-x)
  rw [SchwartzMap.smulLeftCLM_apply_apply hm, SchwartzMap.smulLeftCLM_apply_apply hm,
    smul_eq_mul, smul_eq_mul, star_mul', star_fourier_of_im_eq_zero φ hreal ξ]
  simp [m]

private theorem exists_ofReal_compLp_eq_toBessel_toLp {s : ℝ} (u : RealFracSobolev E s) :
    ∃ g : Lp ℝ 2 (volume : Measure E), Complex.ofRealCLM.compLp g = u.toBessel.toLp := by
  refine ⟨Complex.reCLM.compLp u.toBessel.toLp, Lp.ext ?_⟩
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp u.toBessel.toLp),
    Complex.reCLM.coeFn_compLp u.toBessel.toLp,
    (isRealBesselPotential_iff u.toBessel).mp (isRealBesselPotential_toBessel u)] with x h1 h2 him
  rw [h1, Complex.ofRealCLM_apply, h2, Complex.reCLM_apply]
  exact Complex.ext rfl (by simpa using him.symm)

private theorem toBessel_ofCompactSupport_eq_schwartz_real {s : ℝ} (χ : 𝓢(E, ℝ))
    (hcs : HasCompactSupport (χ : E → ℝ)) :
    (ofCompactSupport (s := s) (χ.smooth ⊤) hcs).toBessel =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (χ.postcompCLM Complex.ofRealCLM) := by
  refine BesselPotentialSpace.ext ?_
  rw [toDistr_toBessel, SchwartzMap.toDistr_toBesselPotentialSpaceCLM]; ext θ
  rw [Lp.toTemperedDistribution_apply,
    SchwartzMap.toTemperedDistributionCLM_apply_apply (μ := (volume : Measure E))]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp
      (ofCompactSupport (s := s) (χ.smooth ⊤) hcs).toLp,
    ofCompactSupport_toLp_ae (s := s) (χ.smooth ⊤) hcs] with x h1 h2
  rw [h1, h2, Complex.ofRealCLM_apply]; rfl

/-- **Global density of smooth compactly supported functions in `H^s(E)`**: for every `0 ≤ s`,
`tildeSubmodule E s Set.univ = ⊤`. -/
theorem tildeSubmodule_univ_eq_top {s : ℝ} (hs : 0 ≤ s) : tildeSubmodule E s Set.univ = ⊤ := by
  rw [eq_top_iff]; intro u _; rw [tildeSubmodule_def]
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  set C : ℝ := Real.sqrt (1 + (2 * π) ^ (2 * s))
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity)
  set δ : ℝ := ε / (2 * C)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨g, hg⟩ := exists_ofReal_compLp_eq_toBessel_toLp u
  obtain ⟨_, ⟨ψ, rfl⟩, hψ_dist⟩ := Metric.mem_closure_iff.mp
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℝ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top g)
    δ hδ_pos
  set ψℂ : 𝓢(E, ℂ) := ψ.postcompCLM Complex.ofRealCLM
  have hψℂ_lp : ψℂ.toLp 2 volume = Complex.ofRealCLM.compLp (ψ.toLp 2 volume) := by
    refine Lp.ext ?_
    filter_upwards [ψℂ.coeFn_toLp 2 volume,
      Complex.ofRealCLM.coeFn_compLp (ψ.toLp 2 volume), ψ.coeFn_toLp 2 volume] with x h1 h2 h3
    rw [h1, h2, h3]; rfl
  set φℂ : 𝓢(E, ℂ) := SchwartzMap.fourierMultiplierCLM ℂ
    (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) ψℂ
  have hφℂ_im : ∀ x : E, (φℂ x).im = 0 :=
    fourierMultiplier_japaneseBracket_im_eq_zero (-s) ψℂ
      (fun x ↦ by simp [ψℂ, Complex.ofRealCLM_apply])
  set φ : 𝓢(E, ℝ) := φℂ.postcompCLM Complex.reCLM
  have hφ_ofReal : φ.postcompCLM Complex.ofRealCLM = φℂ := by
    ext x; exact Complex.ext rfl (by simp [φ, Complex.ofRealCLM_apply, hφℂ_im x])
  have hφℂ_bessel_lp : (SchwartzMap.toBesselPotentialSpaceCLM s 2 φℂ).toLp = ψℂ.toLp 2 volume := by
    rw [SchwartzMap.toLp_toBesselPotentialSpaceCLM]
    congr 1
    exact SchwartzMap.fourierMultiplierCLM_one_add_norm_sq_rpow_fourierMultiplierCLM_neg s ψℂ
  have hnorm_ofReal : ∀ f : Lp ℝ 2 (volume : Measure E), ‖Complex.ofRealCLM.compLp f‖ = ‖f‖ := by
    intro f; rw [Lp.norm_def, Lp.norm_def]; congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx; simp [hx]
  have hdist1 : ‖u.toBessel - SchwartzMap.toBesselPotentialSpaceCLM s 2 φℂ‖ < δ := by
    rw [← BesselPotentialSpace.norm_toLp_eq, BesselPotentialSpace.toLp_sub, hφℂ_bessel_lp,
      hψℂ_lp, ← hg]
    have hsub : Complex.ofRealCLM.compLp g - Complex.ofRealCLM.compLp (ψ.toLp 2 volume) =
        Complex.ofRealCLM.compLp (g - ψ.toLp 2 volume) :=
      (map_sub (Complex.ofRealCLM.compLpL 2 (volume : Measure E)) g (ψ.toLp 2 volume)).symm
    rw [hsub, hnorm_ofReal, ← dist_eq_norm]; exact hψ_dist
  set T : 𝓢(E, ℝ) →L[ℝ] H^{s}(E) :=
    ((SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := ℂ) s 2).restrictScalars ℝ).comp
      (SchwartzMap.postcompCLM Complex.ofRealCLM)
  have hpre : T ⁻¹' Metric.ball (T φ) δ ∈ 𝓝 φ :=
    T.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (T φ) hδ_pos)
  obtain ⟨χ, hχ_cs, hχ_ball⟩ :=
    (SchwartzMap.dense_hasCompactSupport (E := E) (F := ℝ)).inter_nhds_nonempty hpre
  set w : RealFracSobolev E s := ofCompactSupport (s := s) (χ.smooth ⊤) hχ_cs
  refine ⟨w, ofCompactSupport_mem_smoothCompactSubmodule (χ.smooth ⊤) hχ_cs (subset_univ _), ?_⟩
  rw [dist_eq_norm]
  have hw_bessel : w.toBessel = T χ := toBessel_ofCompactSupport_eq_schwartz_real χ hχ_cs
  have hφ_T : T φ = SchwartzMap.toBesselPotentialSpaceCLM s 2 φℂ := by
    change SchwartzMap.toBesselPotentialSpaceCLM s 2 (φ.postcompCLM Complex.ofRealCLM) = _
    rw [hφ_ofReal]
  have hdist2 : ‖T φ - w.toBessel‖ < δ := by
    rw [hw_bessel, ← dist_eq_norm, dist_comm]; exact hχ_ball
  have htot : ‖u.toBessel - w.toBessel‖ < ε / C := by
    calc ‖u.toBessel - w.toBessel‖
        = ‖(u.toBessel - T φ) + (T φ - w.toBessel)‖ := by congr 1; abel
      _ ≤ ‖u.toBessel - T φ‖ + ‖T φ - w.toBessel‖ := norm_add_le _ _
      _ < δ + δ := add_lt_add (hφ_T ▸ hdist1) hdist2
      _ = ε / C := by dsimp only [δ]; field_simp [hC_pos.ne']; ring
  calc ‖u - w‖ ≤ C * ‖(u - w).toBessel‖ := norm_le_norm_toBessel hs (u - w)
    _ = C * ‖u.toBessel - w.toBessel‖ := by rw [toBessel_sub]
    _ < C * (ε / C) := mul_lt_mul_of_pos_left htot hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

private theorem memLp_mul_compactSmooth {η : E → ℝ} (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_cs : HasCompactSupport η) (f : Lp ℝ 2 (volume : Measure E)) :
    MemLp (fun x : E ↦ η x * f x) 2 volume := by
  obtain ⟨M₀, hM₀⟩ := hη_cd.continuous.norm.bddAbove_range_of_hasCompactSupport hη_cs.norm
  set M : ℝ := max M₀ 0
  refine ((Lp.memLp f).norm.const_mul M).mono
    (hη_cd.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ M * ‖f x‖ := mul_nonneg (le_max_right _ _) (norm_nonneg _)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_right
    (by rw [← Real.norm_eq_abs]; exact (hM₀ ⟨x, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)

private def compactRealToSchwartz {η : E → ℝ} (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_cs : HasCompactSupport η) : 𝓢(E, ℂ) :=
  (hη_cs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hη_cd)

private theorem toDistr_mul_compactSmooth {s : ℝ} {η : E → ℝ} (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_cs : HasCompactSupport η) (u : RealFracSobolev E s) :
    Lp.toTemperedDistribution
        (Complex.ofRealCLM.compLp ((memLp_mul_compactSmooth hη_cd hη_cs u.toLp).toLp _)) =
      (BesselPotentialSpace.smulLeftCLM s (compactRealToSchwartz hη_cd hη_cs)
        u.toBessel).toDistr := by
  rw [BesselPotentialSpace.toDistr_smulLeftCLM, toDistr_toBessel]; ext θ
  rw [Lp.toTemperedDistribution_apply, Lp.smulLeftCLM_toTemperedDistribution_apply
    (compactRealToSchwartz hη_cd hη_cs).hasTemperateGrowth]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp
      ((memLp_mul_compactSmooth hη_cd hη_cs u.toLp).toLp _),
    (memLp_mul_compactSmooth hη_cd hη_cs u.toLp).coeFn_toLp,
    Complex.ofRealCLM.coeFn_compLp u.toLp] with x h1 h2 h3
  rw [h1, h2, h3, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply]
  change θ x • ((η x * u.toLp x : ℝ) : ℂ) = θ x • (η x : ℂ) • (u.toLp x : ℂ)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]

private def mulCompactSmoothFun {s : ℝ} {η : E → ℝ} (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_cs : HasCompactSupport η) (u : RealFracSobolev E s) : RealFracSobolev E s where
  toLp := (memLp_mul_compactSmooth hη_cd hη_cs u.toLp).toLp _
  mem_sobolev := toDistr_mul_compactSmooth hη_cd hη_cs u ▸
    (BesselPotentialSpace.smulLeftCLM s (compactRealToSchwartz hη_cd hη_cs)
      u.toBessel).memSobolev_toDistr

private def mulCompactSmoothCLM {s : ℝ} (hs : 0 ≤ s) {η : E → ℝ}
    (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η) (hη_cs : HasCompactSupport η) :
    RealFracSobolev E s →L[ℝ] RealFracSobolev E s :=
  LinearMap.mkContinuous
    { toFun := mulCompactSmoothFun hη_cd hη_cs
      map_add' := fun u v ↦ by
        refine RealFracSobolev.ext (Lp.ext ?_)
        filter_upwards [(memLp_mul_compactSmooth hη_cd hη_cs (u + v).toLp).coeFn_toLp,
          (memLp_mul_compactSmooth hη_cd hη_cs u.toLp).coeFn_toLp,
          (memLp_mul_compactSmooth hη_cd hη_cs v.toLp).coeFn_toLp,
          Lp.coeFn_add (mulCompactSmoothFun (s := s) hη_cd hη_cs u).toLp
            (mulCompactSmoothFun (s := s) hη_cd hη_cs v).toLp,
          Lp.coeFn_add u.toLp v.toLp] with x h1 h2 h3 h4 h5
        change ((memLp_mul_compactSmooth hη_cd hη_cs (u + v).toLp).toLp _) x =
          ((mulCompactSmoothFun (s := s) hη_cd hη_cs u).toLp +
            (mulCompactSmoothFun (s := s) hη_cd hη_cs v).toLp) x
        rw [h1, h4, Pi.add_apply]; simp only [mulCompactSmoothFun]
        rw [h2, h3, toLp_add, h5, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        refine RealFracSobolev.ext (Lp.ext ?_)
        filter_upwards [(memLp_mul_compactSmooth hη_cd hη_cs (c • u).toLp).coeFn_toLp,
          (memLp_mul_compactSmooth hη_cd hη_cs u.toLp).coeFn_toLp,
          Lp.coeFn_smul c (mulCompactSmoothFun (s := s) hη_cd hη_cs u).toLp,
          Lp.coeFn_smul c u.toLp] with x h1 h2 h3 h4
        change ((memLp_mul_compactSmooth hη_cd hη_cs (c • u).toLp).toLp _) x =
          (c • (mulCompactSmoothFun (s := s) hη_cd hη_cs u).toLp) x
        rw [h1, h3, Pi.smul_apply]; simp only [mulCompactSmoothFun]
        rw [h2, toLp_smul, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
    (Real.sqrt (1 + (2 * π) ^ (2 * s)) *
      ‖BesselPotentialSpace.smulLeftCLM s (compactRealToSchwartz hη_cd hη_cs)‖ * 2 ^ (s / 2))
    (fun u ↦ by
      set ηℂ := compactRealToSchwartz hη_cd hη_cs
      have htoBessel : (mulCompactSmoothFun hη_cd hη_cs u).toBessel =
          BesselPotentialSpace.smulLeftCLM s ηℂ u.toBessel :=
        BesselPotentialSpace.ext
          ((toDistr_toBessel _).trans (toDistr_mul_compactSmooth hη_cd hη_cs u))
      have hu_bessel : ‖u.toBessel‖ ≤ 2 ^ (s / 2) * ‖u‖ := by
        have h2pow : (2 ^ (s / 2) : ℝ) * 2 ^ (-s / 2) = 1 := by
          rw [← Real.rpow_add two_pos, show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
        calc ‖u.toBessel‖ = 2 ^ (s / 2) * (2 ^ (-s / 2) * ‖u.toBessel‖) := by
              rw [← mul_assoc, h2pow, one_mul]
          _ ≤ 2 ^ (s / 2) * ‖u‖ := mul_le_mul_of_nonneg_left (norm_toBessel_le hs u) (by positivity)
      calc ‖mulCompactSmoothFun hη_cd hη_cs u‖
          ≤ Real.sqrt (1 + (2 * π) ^ (2 * s)) * ‖(mulCompactSmoothFun hη_cd hη_cs u).toBessel‖ :=
            norm_le_norm_toBessel hs _
        _ ≤ Real.sqrt (1 + (2 * π) ^ (2 * s)) *
              (‖BesselPotentialSpace.smulLeftCLM s ηℂ‖ * (2 ^ (s / 2) * ‖u‖)) := by
            rw [htoBessel]
            exact mul_le_mul_of_nonneg_left
              (((BesselPotentialSpace.smulLeftCLM s ηℂ).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left hu_bessel (norm_nonneg _))) (Real.sqrt_nonneg _)
        _ = Real.sqrt (1 + (2 * π) ^ (2 * s)) * ‖BesselPotentialSpace.smulLeftCLM s ηℂ‖ *
              2 ^ (s / 2) * ‖u‖ := by ring)

private theorem mulCompactSmoothCLM_toLp_ae {s : ℝ} (hs : 0 ≤ s) {η : E → ℝ}
    (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η) (hη_cs : HasCompactSupport η) (u : RealFracSobolev E s) :
    ((mulCompactSmoothCLM hs hη_cd hη_cs u).toLp : E → ℝ) =ᵐ[volume]
      fun x : E ↦ η x * u.toLp x :=
  (memLp_mul_compactSmooth hη_cd hη_cs u.toLp).coeFn_toLp

/-- **Compact-complement cutoff membership**: if `0 ≤ s`, `U` has compact complement `Uᶜ`, and
`Disjoint Uᶜ (hsSupport hs u)`, then `u ∈ tildeSubmodule E s U`. -/
theorem mem_tildeSubmodule_of_isCompact_compl_disjoint_hsSupport {s : ℝ} (hs : 0 ≤ s)
    {U : Set E} (hUc : IsCompact Uᶜ) {u : RealFracSobolev E s}
    (hdisj : Disjoint Uᶜ (hsSupport hs u)) :
    u ∈ tildeSubmodule E s U := by
  obtain ⟨η, hη_cd, _, hη_one, hη_cs, hη_supp⟩ :=
    hUc.exists_contDiff_cutoff (isClosed_hsSupport hs u).isOpen_compl hdisj.subset_compl_right
  let M : RealFracSobolev E s →L[ℝ] RealFracSobolev E s := mulCompactSmoothCLM hs hη_cd hη_cs
  have hMu : M u = 0 := by
    have hu_out : ∀ᵐ x ∂volume, x ∉ hsSupport hs u → u.toLp x = 0 :=
      mem_zeroOutsideSubmodule_iff.mp
        ((hsSupport_subset_iff_mem_zeroOutsideSubmodule hs (isClosed_hsSupport hs u) u).mp
          Subset.rfl)
    refine RealFracSobolev.ext (Lp.ext ?_)
    filter_upwards [mulCompactSmoothCLM_toLp_ae hs hη_cd hη_cs u, hu_out,
      Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x h1 h2 h3
    rw [toLp_zero, h1, h3, Pi.zero_apply]
    by_cases hx : x ∈ tsupport η
    · rw [h2 (hη_supp hx), mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  let P : RealFracSobolev E s →L[ℝ] RealFracSobolev E s := ContinuousLinearMap.id ℝ _ - M
  have hPu : P u = u := by simp [P, hMu]
  have hP_maps : ∀ w ∈ smoothCompactSubmodule E s Set.univ,
      P w ∈ smoothCompactSubmodule E s U := fun w hw ↦ by
    obtain ⟨f, hf, hcf, _, rfl⟩ := mem_smoothCompactSubmodule_iff.mp hw
    let g : E → ℝ := fun x ↦ (1 - η x) * f x
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := (contDiff_const.sub hη_cd).mul hf
    have hg_cs : HasCompactSupport g := hcf.mul_left
    have hg_supp : tsupport g ⊆ U := by
      have hsub : Function.support g ⊆ (interior (η ⁻¹' {1}))ᶜ := fun x hx hmem ↦
        hx (by simp [g, show η x = 1 from interior_subset hmem])
      exact (closure_minimal hsub isOpen_interior.isClosed_compl).trans
        (compl_subset_comm.mp hη_one)
    have hPw : P (ofCompactSupport (s := s) hf hcf) = ofCompactSupport hg_cd hg_cs := by
      refine RealFracSobolev.ext (Lp.ext ?_)
      filter_upwards [Lp.coeFn_sub (ofCompactSupport (s := s) hf hcf).toLp
          (M (ofCompactSupport (s := s) hf hcf)).toLp,
        mulCompactSmoothCLM_toLp_ae hs hη_cd hη_cs (ofCompactSupport (s := s) hf hcf),
        ofCompactSupport_toLp_ae (s := s) hf hcf,
        ofCompactSupport_toLp_ae (s := s) hg_cd hg_cs] with x h1 h2 h3 h4
      change (ofCompactSupport (s := s) hf hcf - M (ofCompactSupport (s := s) hf hcf)).toLp x = _
      rw [toLp_sub, h1, Pi.sub_apply, h2, h3, h4]; dsimp only [g]; ring
    rw [hPw]
    exact ofCompactSupport_mem_smoothCompactSubmodule hg_cd hg_cs hg_supp
  have hu_univ : u ∈ closure (smoothCompactSubmodule E s Set.univ : Set (RealFracSobolev E s)) := by
    have hu_mem : u ∈ tildeSubmodule E s Set.univ := by rw [tildeSubmodule_univ_eq_top hs]; trivial
    rwa [tildeSubmodule_def] at hu_mem
  have himg : P u ∈ closure (P '' (smoothCompactSubmodule E s Set.univ :
      Set (RealFracSobolev E s))) :=
    image_closure_subset_closure_image P.continuous ⟨u, hu_univ, rfl⟩
  rw [hPu] at himg; rw [tildeSubmodule_def]
  refine closure_mono ?_ himg
  rintro _ ⟨w, hw, rfl⟩; exact hP_maps w hw

end SupportsAndDensity

/-! ### Part 3: Fractional Laplacian UCP and Poincaré Inequality (Sec. 2.1) -/

section UcpAndPoincare

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Unique continuation principle for the fractional Laplacian on `H^r(E)`**: for
`[Nontrivial E]`, `0 < s < 1`, `r : ℝ`, `u : ProbabilityTheory.RealBesselSpace E r`, and nonempty
open `V ⊆ E`, if `u` and `(-Δ)^s u` vanish distributionally on `V`, then `u = 0`. -/
theorem ucp_fracLaplacian [Nontrivial E] {s r : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {V : Set E} (hV_open : IsOpen V) (hV_ne : V.Nonempty) {u : RealBesselSpace E r}
    (hu_V : IsBesselZeroOn u.1 V)
    (hΔu_V : IsBesselFracLaplacianZeroOn s u.1 V) : u = 0 :=
  realBesselSpace_eq_zero_of_ucp hs₀ hs₁ hV_open hV_ne hu_V hΔu_V

/-- **Unique continuation principle in `RealFracSobolev E s`**: for `[Nontrivial E]`, `0 < s < 1`,
and nonempty open `V ⊆ E`, if `u ∈ H^s(E)` vanishes a.e. on `V` and its fractional Dirichlet form
vanishes against all `C_c^∞(V)` test functions, then `u = 0`. -/
theorem ucp_realFracSobolev [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {V : Set E} (hV_open : IsOpen V) (hV_ne : V.Nonempty) {u : RealFracSobolev E s}
    (hu_V : ∀ᵐ x ∂volume, x ∈ V → u.toLp x = 0)
    (hΔu : ∀ (φ : E → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
      tsupport φ ⊆ V → u.fracDirichletForm (ofCompactSupport hφ hc) = 0) : u = 0 :=
  RealFracSobolev.eq_zero_of_ucp hs₀ hs₁ hV_open hV_ne hu_V hΔu

/-- Support-and-restriction form of unique continuation in `RealFracSobolev E s`. -/
theorem ucp_realFracSobolev_of_disjoint_support [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {V : Set E} (hV_open : IsOpen V) (hV_ne : V.Nonempty) {u : RealFracSobolev E s}
    (hsupp : Disjoint (hsSupport hs₀.le u) V)
    (hΔu : restrictNegCLM E s V (fracDirichletFormCLM E s u) = 0) : u = 0 := by
  have hu_V : ∀ᵐ x ∂volume, x ∈ V → u.toLp x = 0 := by
    have hmem : u ∈ zeroOutsideSubmodule E s Vᶜ :=
      (hsSupport_subset_iff_mem_zeroOutsideSubmodule hs₀.le hV_open.isClosed_compl u).mp
        hsupp.subset_compl_right
    exact (mem_zeroOutsideSubmodule_iff.mp hmem).mono fun x hx hxV ↦ hx (not_not.mpr hxV)
  refine ucp_realFracSobolev hs₀ hs₁ hV_open hV_ne hu_V fun φ hφ hc hφV ↦ ?_
  let w : tildeSubmodule E s V :=
    ⟨ofCompactSupport hφ hc, ofCompactSupport_mem_tildeSubmodule hφ hc hφV⟩
  have h0 : restrictNegCLM E s V (fracDirichletFormCLM E s u) w = 0 := by rw [hΔu]; rfl
  simpa [restrictNegCLM_apply_coe, fracDirichletFormCLM_apply, w] using h0

/-- **Fractional Poincaré inequality (`L²`-norm form)** for compactly supported `H^s` functions. -/
theorem poincare_fracLaplacian [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {K : Set E} (hK : IsCompact K) :
    ∃ c > 0, ∀ u ∈ zeroOutsideSubmodule E s K, ‖u.toLp‖ ≤ c * Real.sqrt u.fracSeminormSq := by
  obtain ⟨C, hC_pos, hC⟩ := exists_toLp_norm_sq_le_fracSeminormSq_of_isBounded hs₀ hs₁ hK.isBounded
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC_pos, fun u hu ↦ ?_⟩
  have hsq : ‖u.toLp‖ ^ 2 ≤ (Real.sqrt C * Real.sqrt u.fracSeminormSq) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC_pos.le, Real.sq_sqrt (fracSeminormSq_nonneg u)]; exact hC u hu
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- **Fractional Poincaré inequality (squared `L²`-norm form)** on compact sets. -/
theorem poincare_fracLaplacian_sq [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {K : Set E} (hK : IsCompact K) :
    ∃ c > 0, ∀ u ∈ zeroOutsideSubmodule E s K, ‖u.toLp‖ ^ 2 ≤ c * u.fracSeminormSq :=
  exists_toLp_norm_sq_le_fracSeminormSq_of_isBounded hs₀ hs₁ hK.isBounded

/-- **Fractional Poincaré inequality (full `H^s`-norm form)** on compact sets. -/
theorem poincare_fracLaplacian_norm_sq [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {K : Set E} (hK : IsCompact K) :
    ∃ c > 0, ∀ u ∈ zeroOutsideSubmodule E s K, ‖u‖ ^ 2 ≤ c * u.fracSeminormSq :=
  exists_norm_sq_le_fracSeminormSq_of_isBounded hs₀ hs₁ hK.isBounded

end UcpAndPoincare

/-! ### Part 4: Operator Spaces `B₀(H^s, H^{-s})`, Finite Propagation, and Quasilocality -/

section QuasilocalOperators

private theorem infEDist_le_sInf_of_forall_bound {E : Type*} [PseudoEMetricSpace E]
    {A : Set E} {x : E} {S : Set ℝ} (hSne : S.Nonempty) (hSnn : ∀ R ∈ S, 0 ≤ R)
    (hSx : ∀ R ∈ S, Metric.infEDist x A ≤ ENNReal.ofReal R) :
    Metric.infEDist x A ≤ ENNReal.ofReal (sInf S) := by
  obtain ⟨R₀, hR₀⟩ := hSne
  have hfin : Metric.infEDist x A ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hSx R₀ hR₀)
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨R, hR, hR_lt⟩ := exists_lt_of_csInf_lt ⟨R₀, hR₀⟩ (lt_add_of_pos_right (sInf S) hε)
  exact (ENNReal.toReal_le_of_le_ofReal (hSnn R hR) (hSx R hR)).trans hR_lt.le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- The closed operator subspace `B₀(H^s, H^{-s})`, defined as the norm-closure of
`B(L²(E), L²(E))` inside `B(H^s(E), H^{-s}(E))`. -/
def B0Submodule (s : ℝ) : Submodule ℝ (RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :=
  (LinearMap.range (l2OpToHsNegCLM E s).toLinearMap).topologicalClosure
theorem B0Submodule_def (s : ℝ) :
    B0Submodule E s = (LinearMap.range (l2OpToHsNegCLM E s).toLinearMap).topologicalClosure := by
  rfl
theorem isClosed_B0Submodule (s : ℝ) :
    IsClosed (B0Submodule E s : Set (RealFracSobolev E s →L[ℝ] NegFracSobolev E s)) :=
  Submodule.isClosed_topologicalClosure _
theorem l2OpToHsNegCLM_mem_B0Submodule {s : ℝ}
    (A : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)) :
    l2OpToHsNegCLM E s A ∈ B0Submodule E s := Submodule.le_topologicalClosure _ ⟨A, rfl⟩

/-- Splitting characterization of `B0Submodule E s`: `Ψ ∈ B₀(H^s, H^{-s})` iff for every `ε > 0`,
`Ψ = Ψ₁ + Ψ₂` with `Ψ₁ ∈ B(L², L²)` and `‖Ψ₂‖ < ε`. -/
theorem mem_B0Submodule_iff {s : ℝ} {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} :
    Ψ ∈ B0Submodule E s ↔
      ∀ ε > 0, ∃ (Ψ₁ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E))
        (Ψ₂ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s),
          Ψ = l2OpToHsNegCLM E s Ψ₁ + Ψ₂ ∧ ‖Ψ₂‖ < ε := by
  rw [B0Submodule_def]
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨_, ⟨Ψ₁, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp h ε hε
    exact ⟨Ψ₁, Ψ - l2OpToHsNegCLM E s Ψ₁, by abel, by simpa [dist_eq_norm] using hdist⟩
  · obtain ⟨Ψ₁, Ψ₂, rfl, hΨ₂⟩ := h ε hε
    exact ⟨l2OpToHsNegCLM E s Ψ₁, ⟨Ψ₁, rfl⟩, by simpa [dist_eq_norm] using hΨ₂⟩

/-- Local operator predicate: `negSupport hs (Ψ u) ⊆ hsSupport hs u` for all `u`. -/
def IsLocalOp {s : ℝ} (hs : 0 ≤ s) (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) : Prop :=
  ∀ u : RealFracSobolev E s, negSupport hs (Ψ u) ⊆ hsSupport hs u
theorem isLocalOp_def {s : ℝ} (hs : 0 ≤ s) (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :
    IsLocalOp hs Ψ = ∀ u : RealFracSobolev E s, negSupport hs (Ψ u) ⊆ hsSupport hs u := by rfl
@[simp, grind =] theorem isLocalOp_iff {s : ℝ} (hs : 0 ≤ s)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :
    IsLocalOp hs Ψ ↔ ∀ u : RealFracSobolev E s, negSupport hs (Ψ u) ⊆ hsSupport hs u := Iff.rfl

/-- Propagation bound `R ≥ 0`: `negSupport hs (Ψ u) ⊆ closedNeighborhood (hsSupport hs u) R`. -/
def HasPropagationBound {s : ℝ} (hs : 0 ≤ s)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ u, negSupport hs (Ψ u) ⊆ closedNeighborhood (hsSupport hs u) R
theorem hasPropagationBound_def {s : ℝ} (hs : 0 ≤ s)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) (R : ℝ) : HasPropagationBound hs Ψ R =
      (0 ≤ R ∧ ∀ u, negSupport hs (Ψ u) ⊆ closedNeighborhood (hsSupport hs u) R) := by rfl
@[simp, grind =] theorem hasPropagationBound_iff {s : ℝ} (hs : 0 ≤ s)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) (R : ℝ) : HasPropagationBound hs Ψ R ↔
      0 ≤ R ∧ ∀ u, negSupport hs (Ψ u) ⊆ closedNeighborhood (hsSupport hs u) R := Iff.rfl
theorem HasPropagationBound.nonneg {s : ℝ} {hs : 0 ≤ s}
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} {R : ℝ}
    (h : HasPropagationBound hs Ψ R) : 0 ≤ R := h.1
theorem HasPropagationBound.mono {s : ℝ} {hs : 0 ≤ s}
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} {R₁ R₂ : ℝ}
    (h : HasPropagationBound hs Ψ R₁) (hle : R₁ ≤ R₂) : HasPropagationBound hs Ψ R₂ :=
  ⟨h.1.trans hle, fun u ↦ (h.2 u).trans (closedNeighborhood_mono_radius _ hle)⟩

/-- Finite propagation predicate: existence of some nonnegative propagation bound `R`. -/
def HasFinitePropagation {s : ℝ} (hs : 0 ≤ s)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) : Prop :=
  ∃ R : ℝ, HasPropagationBound hs Ψ R
theorem hasFinitePropagation_def {s : ℝ} (hs : 0 ≤ s)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :
    HasFinitePropagation hs Ψ = ∃ R : ℝ, HasPropagationBound hs Ψ R := by rfl
@[simp, grind =] theorem hasFinitePropagation_iff {s : ℝ} (hs : 0 ≤ s)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :
    HasFinitePropagation hs Ψ ↔ ∃ R : ℝ, HasPropagationBound hs Ψ R := Iff.rfl

/-- Propagation `p(Ψ) := inf {R ≥ 0 | HasPropagationBound hs Ψ R}`. -/
def propagation {s : ℝ} (hs : 0 ≤ s) (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) : ℝ :=
  sInf {R : ℝ | HasPropagationBound hs Ψ R}
theorem propagation_def {s : ℝ} (hs : 0 ≤ s) (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :
    propagation hs Ψ = sInf {R : ℝ | HasPropagationBound hs Ψ R} := by rfl
theorem propagation_nonneg {s : ℝ} (hs : 0 ≤ s)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) : 0 ≤ propagation hs Ψ :=
  Real.sInf_nonneg fun _ hR ↦ hR.1
theorem propagation_le_of_hasPropagationBound {s : ℝ} {hs : 0 ≤ s}
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} {R : ℝ}
    (hR : HasPropagationBound hs Ψ R) : propagation hs Ψ ≤ R := csInf_le ⟨0, fun _ h ↦ h.1⟩ hR
/-- **Attainment of the propagation infimum**: if `Ψ` has finite propagation, then
`propagation hs Ψ` is itself a propagation bound for `Ψ`. -/
theorem hasPropagationBound_propagation {s : ℝ} {hs : 0 ≤ s}
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hfin : HasFinitePropagation hs Ψ) : HasPropagationBound hs Ψ (propagation hs Ψ) :=
  ⟨propagation_nonneg hs Ψ, fun u _ hx ↦
    infEDist_le_sInf_of_forall_bound hfin (fun _ hR ↦ hR.1) (fun _ hR ↦ hR.2 u hx)⟩

/-- `L²` propagation bound `R ≥ 0` on `B(L²(E), L²(E))`. -/
def HasL2PropagationBound
    (Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ u, l2Support (Ψ u) ⊆ closedNeighborhood (l2Support u) R
theorem hasL2PropagationBound_def
    (Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)) (R : ℝ) :
    HasL2PropagationBound Ψ R =
      (0 ≤ R ∧ ∀ u, l2Support (Ψ u) ⊆ closedNeighborhood (l2Support u) R) := by rfl
@[simp, grind =] theorem hasL2PropagationBound_iff
    (Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)) (R : ℝ) :
    HasL2PropagationBound Ψ R ↔
      0 ≤ R ∧ ∀ u, l2Support (Ψ u) ⊆ closedNeighborhood (l2Support u) R := Iff.rfl
theorem HasL2PropagationBound.nonneg
    {Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)} {R : ℝ}
    (h : HasL2PropagationBound Ψ R) : 0 ≤ R := h.1
theorem HasL2PropagationBound.mono
    {Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)} {R₁ R₂ : ℝ}
    (h : HasL2PropagationBound Ψ R₁) (hle : R₁ ≤ R₂) : HasL2PropagationBound Ψ R₂ :=
  ⟨h.1.trans hle, fun u ↦ (h.2 u).trans (closedNeighborhood_mono_radius _ hle)⟩

/-- Finite `L²` propagation predicate on `B(L²(E), L²(E))`. -/
def HasL2FinitePropagation
    (Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)) : Prop :=
  ∃ R : ℝ, HasL2PropagationBound Ψ R
theorem hasL2FinitePropagation_def
    (Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)) :
    HasL2FinitePropagation Ψ = ∃ R : ℝ, HasL2PropagationBound Ψ R := by rfl
@[simp, grind =] theorem hasL2FinitePropagation_iff
    (Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)) :
    HasL2FinitePropagation Ψ ↔ ∃ R : ℝ, HasL2PropagationBound Ψ R := Iff.rfl

/-- The `L²` propagation infimum of `Ψ : L²(E) →L[ℝ] L²(E)`. -/
def l2Propagation
    (Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)) : ℝ :=
  sInf {R : ℝ | HasL2PropagationBound Ψ R}
theorem l2Propagation_def (Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)) :
    l2Propagation Ψ = sInf {R : ℝ | HasL2PropagationBound Ψ R} := by rfl
theorem l2Propagation_nonneg (Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)) :
    0 ≤ l2Propagation Ψ := Real.sInf_nonneg fun _ hR ↦ hR.1
theorem l2Propagation_le_of_hasL2PropagationBound
    {Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)} {R : ℝ}
    (hR : HasL2PropagationBound Ψ R) : l2Propagation Ψ ≤ R := csInf_le ⟨0, fun _ h ↦ h.1⟩ hR
/-- Attainment of `l2Propagation` when `Ψ` has finite `L²` propagation. -/
theorem hasL2PropagationBound_l2Propagation
    {Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)}
    (hfin : HasL2FinitePropagation Ψ) : HasL2PropagationBound Ψ (l2Propagation Ψ) :=
  ⟨l2Propagation_nonneg Ψ, fun u _ hx ↦
    infEDist_le_sInf_of_forall_bound hfin (fun _ hR ↦ hR.1) (fun _ hR ↦ hR.2 u hx)⟩

/-- **Quasilocality of `Ψ : H^s(E) →L[ℝ] H^{-s}(E)`** with decay function `μ : ℝ → ℝ`. -/
def IsQuasilocal {s : ℝ} (hs : 0 ≤ s)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) (μ : ℝ → ℝ) : Prop :=
  (∀ r > 0, 0 ≤ μ r) ∧ Tendsto μ atTop (𝓝 0) ∧ ∀ u, ∀ r > 0,
    ‖restrictNegCLM E s (exterior (closedNeighborhood (hsSupport hs u) r)) (Ψ u)‖ ≤ μ r * ‖u‖
theorem isQuasilocal_def {s : ℝ} (hs : 0 ≤ s) (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s)
    (μ : ℝ → ℝ) : IsQuasilocal hs Ψ μ = ((∀ r > 0, 0 ≤ μ r) ∧ Tendsto μ atTop (𝓝 0) ∧
      ∀ u, ∀ r > 0, ‖restrictNegCLM E s (exterior (closedNeighborhood (hsSupport hs u) r))
        (Ψ u)‖ ≤ μ r * ‖u‖) := by rfl
@[simp, grind =] theorem isQuasilocal_iff {s : ℝ} (hs : 0 ≤ s)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) (μ : ℝ → ℝ) :
    IsQuasilocal hs Ψ μ ↔ (∀ r > 0, 0 ≤ μ r) ∧ Tendsto μ atTop (𝓝 0) ∧ ∀ u, ∀ r > 0,
      ‖restrictNegCLM E s (exterior (closedNeighborhood (hsSupport hs u) r)) (Ψ u)‖ ≤ μ r * ‖u‖ :=
  Iff.rfl

/-- **Quasilocality of `Ψ : L²(E) →L[ℝ] L²(E)`** with decay function `μ : ℝ → ℝ`. -/
def IsL2Quasilocal
    (Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)) (μ : ℝ → ℝ) : Prop :=
  (∀ r > 0, 0 ≤ μ r) ∧ Tendsto μ atTop (𝓝 0) ∧ ∀ u, ∀ r > 0,
    ‖restrictToDomainLp (exterior (closedNeighborhood (l2Support u) r)) (Ψ u)‖ ≤ μ r * ‖u‖
theorem isL2Quasilocal_def (Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (μ : ℝ → ℝ) : IsL2Quasilocal Ψ μ = ((∀ r > 0, 0 ≤ μ r) ∧ Tendsto μ atTop (𝓝 0) ∧
      ∀ u, ∀ r > 0, ‖restrictToDomainLp (exterior (closedNeighborhood (l2Support u) r))
        (Ψ u)‖ ≤ μ r * ‖u‖) := by rfl
@[simp, grind =] theorem isL2Quasilocal_iff
    (Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)) (μ : ℝ → ℝ) :
    IsL2Quasilocal Ψ μ ↔ (∀ r > 0, 0 ≤ μ r) ∧ Tendsto μ atTop (𝓝 0) ∧ ∀ u, ∀ r > 0,
      ‖restrictToDomainLp (exterior (closedNeighborhood (l2Support u) r)) (Ψ u)‖ ≤ μ r * ‖u‖ :=
  Iff.rfl

/-! #### Properties of Quasilocal Operators -/

theorem hasPropagationBound_zero_of_isLocalOp {s : ℝ} {hs : 0 ≤ s}
    {P : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} (hP : IsLocalOp hs P) :
    HasPropagationBound hs P 0 :=
  ⟨le_rfl, fun u ↦ by
    rw [closedNeighborhood_zero, (isClosed_hsSupport hs u).closure_eq]; exact hP u⟩
theorem hasFinitePropagation_of_isLocalOp {s : ℝ} {hs : 0 ≤ s}
    {P : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} (hP : IsLocalOp hs P) :
    HasFinitePropagation hs P := ⟨0, hasPropagationBound_zero_of_isLocalOp hP⟩
theorem propagation_eq_zero_of_isLocalOp {s : ℝ} {hs : 0 ≤ s}
    {P : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} (hP : IsLocalOp hs P) :
    propagation hs P = 0 :=
  le_antisymm (propagation_le_of_hasPropagationBound (hasPropagationBound_zero_of_isLocalOp hP))
    (propagation_nonneg hs P)

/-- Any operator with propagation bound `R` is quasilocal with step decay
`r ↦ if r ≤ R then ‖Ψ‖ else 0`. -/
theorem isQuasilocal_of_hasPropagationBound {s : ℝ} {hs : 0 ≤ s}
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} {R : ℝ}
    (hR : HasPropagationBound hs Ψ R) :
    IsQuasilocal hs Ψ (fun r ↦ if r ≤ R then ‖Ψ‖ else 0) := by
  refine ⟨fun r _ ↦ by dsimp only; split_ifs <;> positivity, ?_, fun u r _ ↦ ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R] with r hr
    rw [ite_eq_right_iff.mpr fun hle ↦ (hr.not_ge hle).elim]
  · dsimp only; split_ifs with hr
    · exact (norm_restrictNegCLM_apply_le (Ψ u)).trans (Ψ.le_opNorm u)
    · have hsupp : negSupport hs (Ψ u) ⊆ closedNeighborhood (hsSupport hs u) r :=
        (hR.2 u).trans (closedNeighborhood_mono_radius _ (lt_of_not_ge hr).le)
      have hzero : restrictNegCLM E s (exterior (closedNeighborhood (hsSupport hs u) r)) (Ψ u) =
          0 := by
        rw [exterior_closedNeighborhood_eq_compl]
        exact (negSupport_subset_iff_restrictNegCLM_compl_eq_zero hs
          isClosed_closedNeighborhood (Ψ u)).mp hsupp
      rw [hzero, norm_zero, zero_mul]

/-- Every finite-propagation operator `Ψ` is quasilocal with explicit decay
`r ↦ if r ≤ propagation hs Ψ then ‖Ψ‖ else 0`. -/
theorem isQuasilocal_of_hasFinitePropagation {s : ℝ} {hs : 0 ≤ s}
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s}
    (hfin : HasFinitePropagation hs Ψ) :
    IsQuasilocal hs Ψ (fun r ↦ if r ≤ propagation hs Ψ then ‖Ψ‖ else 0) :=
  isQuasilocal_of_hasPropagationBound (hasPropagationBound_propagation hfin)

/-- Embedding an `L²` quasilocal operator into `B(H^s(E), H^{-s}(E))` (`0 ≤ s`) preserves
quasilocality with the exact same decay function `μ`. -/
theorem isQuasilocal_l2OpToHsNegCLM {s : ℝ} (hs : 0 ≤ s)
    {Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)} {μ : ℝ → ℝ}
    (hΨ : IsL2Quasilocal Ψ μ) : IsQuasilocal hs (l2OpToHsNegCLM E s Ψ) μ := by
  refine ⟨hΨ.1, hΨ.2.1, fun u r hr ↦ ?_⟩
  rw [l2OpToHsNegCLM_apply, hsSupport_eq_l2Support hs u]
  calc ‖restrictNegCLM E s (exterior (closedNeighborhood (l2Support u.toLp) r))
          (lpToNegCLM E s (Ψ u.toLp))‖
      ≤ ‖restrictToDomainLp (exterior (closedNeighborhood (l2Support u.toLp) r)) (Ψ u.toLp)‖ :=
        norm_restrictNegCLM_lpToNegCLM_le isOpen_exterior (Ψ u.toLp)
    _ ≤ μ r * ‖u.toLp‖ := hΨ.2.2 u.toLp r hr
    _ ≤ μ r * ‖u‖ := mul_le_mul_of_nonneg_left (norm_toLp_le u) (hΨ.1 r hr)

theorem hasPropagationBound_l2OpToHsNegCLM {s : ℝ} (hs : 0 ≤ s)
    {Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)} {R : ℝ}
    (hR : HasL2PropagationBound Ψ R) : HasPropagationBound hs (l2OpToHsNegCLM E s Ψ) R :=
  ⟨hR.1, fun u ↦ by
    rw [l2OpToHsNegCLM_apply, negSupport_lpToNegCLM_eq_l2Support hs (Ψ u.toLp),
      hsSupport_eq_l2Support hs u]
    exact hR.2 u.toLp⟩

theorem hasFinitePropagation_l2OpToHsNegCLM {s : ℝ} (hs : 0 ≤ s)
    {Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)}
    (hfin : HasL2FinitePropagation Ψ) : HasFinitePropagation hs (l2OpToHsNegCLM E s Ψ) :=
  hfin.imp fun _ hR ↦ hasPropagationBound_l2OpToHsNegCLM hs hR

private theorem mem_tildeSubmodule_exterior_of_mem_smoothCompactSubmodule {s : ℝ} (hs : 0 ≤ s)
    {u w : RealFracSobolev E s} {r : ℝ}
    (hw : w ∈ smoothCompactSubmodule E s (exterior (closedNeighborhood (hsSupport hs u) r))) :
    u ∈ tildeSubmodule E s (exterior (closedNeighborhood (hsSupport hs w) r)) := by
  obtain ⟨f, hf, hcf, hsupp, rfl⟩ := mem_smoothCompactSubmodule_iff.mp hw
  have hu_in : hsSupport hs u ⊆ exterior (closedNeighborhood (tsupport f) r) :=
    subset_exterior_closedNeighborhood_of_isCompact hcf hsupp
  have hdisj : Disjoint (exterior (closedNeighborhood (tsupport f) r))ᶜ (hsSupport hs u) := by
    rw [exterior_closedNeighborhood_eq_compl, compl_compl]
    exact disjoint_compl_right.mono_right
      (exterior_closedNeighborhood_eq_compl (tsupport f) r ▸ hu_in)
  have hUc : IsCompact (exterior (closedNeighborhood (tsupport f) r))ᶜ := by
    rw [exterior_closedNeighborhood_eq_compl, compl_compl]
    exact isCompact_closedNeighborhood_of_isCompact hcf r
  have hu_K : u ∈ tildeSubmodule E s (exterior (closedNeighborhood (tsupport f) r)) :=
    mem_tildeSubmodule_of_isCompact_compl_disjoint_hsSupport hs hUc hdisj
  have hsub : exterior (closedNeighborhood (tsupport f) r) ⊆
      exterior (closedNeighborhood (hsSupport hs (ofCompactSupport (s := s) hf hcf)) r) :=
    exterior_anti (closedNeighborhood_mono_set (hsSupport_ofCompactSupport_subset hs hf hcf) r)
  exact tildeSubmodule_mono hsub hu_K

/-- **Quasilocality of the Banach adjoint**: if `Ψ : H^s(E) →L[ℝ] H^{-s}(E)` (`0 ≤ s`) is
quasilocal with decay function `μ`, then `opAdjoint Ψ` is quasilocal with the same decay `μ`. -/
theorem isQuasilocal_opAdjoint {s : ℝ} (hs : 0 ≤ s)
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} {μ : ℝ → ℝ}
    (hΨ : IsQuasilocal hs Ψ μ) : IsQuasilocal hs (opAdjoint Ψ) μ := by
  refine ⟨hΨ.1, hΨ.2.1, fun u r hr ↦ ?_⟩
  set U : Set E := exterior (closedNeighborhood (hsSupport hs u) r)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (hΨ.1 r hr) (norm_nonneg u)) fun v ↦ ?_
  rw [restrictNegCLM_apply_coe, Real.norm_eq_abs, show ‖v‖ = ‖v.1‖ from rfl]
  have hclosed : IsClosed {w : RealFracSobolev E s | |opAdjoint Ψ u w| ≤ μ r * ‖u‖ * ‖w‖} :=
    isClosed_le (continuous_abs.comp (opAdjoint Ψ u).continuous)
      (continuous_const.mul continuous_norm)
  have hsub : (smoothCompactSubmodule E s U : Set (RealFracSobolev E s)) ⊆
      {w : RealFracSobolev E s | |opAdjoint Ψ u w| ≤ μ r * ‖u‖ * ‖w‖} := fun w hw ↦ by
    have hu_mem : u ∈ tildeSubmodule E s (exterior (closedNeighborhood (hsSupport hs w) r)) :=
      mem_tildeSubmodule_exterior_of_mem_smoothCompactSubmodule hs hw
    let u' : tildeSubmodule E s (exterior (closedNeighborhood (hsSupport hs w) r)) := ⟨u, hu_mem⟩
    have hstep : |Ψ w u| ≤
        ‖restrictNegCLM E s (exterior (closedNeighborhood (hsSupport hs w) r)) (Ψ w)‖ * ‖u‖ := by
      simpa [restrictNegCLM_apply_coe, Real.norm_eq_abs, u'] using
        (restrictNegCLM E s (exterior (closedNeighborhood (hsSupport hs w) r)) (Ψ w)).le_opNorm u'
    calc |opAdjoint Ψ u w| = |Ψ w u| := by rw [opAdjoint_apply]
      _ ≤ ‖restrictNegCLM E s (exterior (closedNeighborhood (hsSupport hs w) r)) (Ψ w)‖ * ‖u‖ :=
          hstep
      _ ≤ (μ r * ‖w‖) * ‖u‖ := mul_le_mul_of_nonneg_right (hΨ.2.2 w r hr) (norm_nonneg u)
      _ = μ r * ‖u‖ * ‖w‖ := by ring
  let v₀ : RealFracSobolev E s := v.1
  have hv_cl : v₀ ∈ closure (smoothCompactSubmodule E s U : Set (RealFracSobolev E s)) := by
    have hv : v₀ ∈ tildeSubmodule E s U := v.2; rwa [tildeSubmodule_def] at hv
  exact closure_minimal hsub hclosed hv_cl

/-- The Banach adjoint preserves every propagation bound `R`. -/
theorem hasPropagationBound_opAdjoint {s : ℝ} {hs : 0 ≤ s}
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} {R : ℝ}
    (hR : HasPropagationBound hs Ψ R) : HasPropagationBound hs (opAdjoint Ψ) R := by
  refine ⟨hR.1, fun u ↦ ?_⟩
  rw [negSupport_subset_iff_restrictNegCLM_compl_eq_zero hs isClosed_closedNeighborhood,
    ← exterior_closedNeighborhood_eq_compl]
  set U : Set E := exterior (closedNeighborhood (hsSupport hs u) R)
  ext v; rw [restrictNegCLM_apply_coe, zero_apply]
  have hclosed : IsClosed {w : RealFracSobolev E s | opAdjoint Ψ u w = 0} :=
    isClosed_eq (opAdjoint Ψ u).continuous continuous_const
  have hsub : (smoothCompactSubmodule E s U : Set (RealFracSobolev E s)) ⊆
      {w : RealFracSobolev E s | opAdjoint Ψ u w = 0} := fun w hw ↦ by
    have hu_mem : u ∈ tildeSubmodule E s (exterior (closedNeighborhood (hsSupport hs w) R)) :=
      mem_tildeSubmodule_exterior_of_mem_smoothCompactSubmodule hs hw
    have hres0 : restrictNegCLM E s (exterior (closedNeighborhood (hsSupport hs w) R)) (Ψ w) =
        0 := by
      rw [exterior_closedNeighborhood_eq_compl]
      exact (negSupport_subset_iff_restrictNegCLM_compl_eq_zero hs
        isClosed_closedNeighborhood (Ψ w)).mp (hR.2 w)
    have h0 : restrictNegCLM E s (exterior (closedNeighborhood (hsSupport hs w) R)) (Ψ w)
        ⟨u, hu_mem⟩ = 0 := by rw [hres0]; rfl
    simpa [opAdjoint_apply, restrictNegCLM_apply_coe] using h0
  let v₀ : RealFracSobolev E s := v.1
  have hv_cl : v₀ ∈ closure (smoothCompactSubmodule E s U : Set (RealFracSobolev E s)) := by
    have hv : v₀ ∈ tildeSubmodule E s U := v.2; rwa [tildeSubmodule_def] at hv
  exact closure_minimal hsub hclosed hv_cl

theorem hasPropagationBound_opAdjoint_iff {s : ℝ} {hs : 0 ≤ s}
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} {R : ℝ} :
    HasPropagationBound hs (opAdjoint Ψ) R ↔ HasPropagationBound hs Ψ R :=
  ⟨fun h ↦ by simpa only [opAdjoint_opAdjoint] using hasPropagationBound_opAdjoint h,
    hasPropagationBound_opAdjoint⟩

theorem hasFinitePropagation_opAdjoint {s : ℝ} {hs : 0 ≤ s}
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} (hfin : HasFinitePropagation hs Ψ) :
    HasFinitePropagation hs (opAdjoint Ψ) := hfin.imp fun _ hR ↦ hasPropagationBound_opAdjoint hR

theorem propagation_opAdjoint_eq {s : ℝ} (hs : 0 ≤ s)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :
    propagation hs (opAdjoint Ψ) = propagation hs Ψ := by
  have hset : {R : ℝ | HasPropagationBound hs (opAdjoint Ψ) R} =
      {R : ℝ | HasPropagationBound hs Ψ R} := Set.ext fun _ ↦ hasPropagationBound_opAdjoint_iff
  rw [propagation_def, propagation_def, hset]

theorem propagation_opAdjoint_le {s : ℝ} (hs : 0 ≤ s)
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :
    propagation hs (opAdjoint Ψ) ≤ propagation hs Ψ := (propagation_opAdjoint_eq hs Ψ).le

private theorem norm_restrictToDomainLp_sq_eq (U : Set E) (f : Lp ℝ 2 (volume : Measure E)) :
    ‖restrictToDomainLp U f‖ ^ 2 = ∫ x in U, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_restrictToDomainLp U f] with x hx
  change inner ℝ ((restrictToDomainLp U f) x) ((restrictToDomainLp U f) x) = (f x) ^ 2
  rw [RCLike.inner_apply, conj_trivial, hx, sq]

private theorem norm_indicatorLp_eq {U : Set E} (hU : MeasurableSet U)
    (f : Lp ℝ 2 (volume : Measure E)) :
    ‖((Lp.memLp f).indicator hU.nullMeasurableSet).toLp (U.indicator f)‖ =
      ‖restrictToDomainLp U f‖ := by
  set v : Lp ℝ 2 (volume : Measure E) :=
    ((Lp.memLp f).indicator hU.nullMeasurableSet).toLp (U.indicator f)
  have hv_sq : ‖v‖ ^ 2 = ‖restrictToDomainLp U f‖ ^ 2 := by
    rw [norm_restrictToDomainLp_sq_eq, ← real_inner_self_eq_norm_sq, L2.inner_def,
      ← integral_indicator hU]
    refine integral_congr_ae ?_
    filter_upwards [((Lp.memLp f).indicator hU.nullMeasurableSet).coeFn_toLp] with x hx
    change inner ℝ (v x) (v x) = U.indicator (fun y ↦ (f y) ^ 2) x
    rw [RCLike.inner_apply, conj_trivial, hx]; by_cases hxU : x ∈ U <;> simp [hxU, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hv_sq

private theorem tendsto_norm_restrictToDomainLp_sq_exterior_add_one_div (A : Set E) (r : ℝ)
    (f : Lp ℝ 2 (volume : Measure E)) :
    Tendsto
      (fun n : ℕ ↦
        ‖restrictToDomainLp (exterior (closedNeighborhood A (r + 1 / ((n : ℝ) + 1)))) f‖ ^ 2)
      atTop (𝓝 (‖restrictToDomainLp (exterior (closedNeighborhood A r)) f‖ ^ 2)) := by
  let U : Set E := exterior (closedNeighborhood A r)
  let V : ℕ → Set E := fun n ↦ exterior (closedNeighborhood A (r + 1 / ((n : ℝ) + 1)))
  have hV_eq : ∀ n : ℕ, ‖restrictToDomainLp (V n) f‖ ^ 2 =
      ∫ x : E, (V n).indicator (fun y ↦ (f y) ^ 2) x := fun n ↦ by
    rw [norm_restrictToDomainLp_sq_eq, integral_indicator isOpen_exterior.measurableSet]
  have hU_eq : ‖restrictToDomainLp U f‖ ^ 2 = ∫ x : E, U.indicator (fun y ↦ (f y) ^ 2) x := by
    rw [norm_restrictToDomainLp_sq_eq, integral_indicator isOpen_exterior.measurableSet]
  change Tendsto (fun n : ℕ ↦ ‖restrictToDomainLp (V n) f‖ ^ 2) atTop
    (𝓝 (‖restrictToDomainLp U f‖ ^ 2))
  simp_rw [hV_eq, hU_eq]
  refine tendsto_integral_of_dominated_convergence (fun x : E ↦ (f x) ^ 2)
    (fun n ↦ (((Lp.aestronglyMeasurable f).pow 2).indicator isOpen_exterior.measurableSet))
    (Lp.memLp f).integrable_sq (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
  · by_cases hx : x ∈ V n
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
    · rw [indicator_of_notMem hx, norm_zero]; exact sq_nonneg _
  · by_cases hxU : x ∈ U
    · have hxU' := mem_exterior_closedNeighborhood_iff.mp hxU
      have hev : ∀ᶠ n : ℕ in atTop, x ∈ V n := by
        have ht : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (r + 1 / ((n : ℝ) + 1))) atTop
            (𝓝 (ENNReal.ofReal r)) := by
          have h1 : Tendsto (fun n : ℕ ↦ r + 1 / ((n : ℝ) + 1)) atTop (𝓝 (r + 0)) :=
            tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
          rw [add_zero] at h1; exact (ENNReal.continuous_ofReal.tendsto r).comp h1
        filter_upwards [ht.eventually (gt_mem_nhds hxU')] with n hn
        exact mem_exterior_closedNeighborhood_iff.mpr hn
      refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
      dsimp only
      rw [indicator_of_mem hxU, indicator_of_mem hn]
    · have hnot : ∀ n : ℕ, x ∉ V n := fun n hn ↦ by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact hxU (exterior_anti (closedNeighborhood_mono_radius _ (by linarith)) hn)
      rw [indicator_of_notMem hxU]
      exact tendsto_const_nhds.congr fun n ↦ (indicator_of_notMem (hnot n) _).symm

/-- **Quasilocality of the Hilbert adjoint on `L²(E)`**: if `Ψ : L²(E) →L[ℝ] L²(E)` is
`L²`-quasilocal with decay `μ`, then `ContinuousLinearMap.adjoint Ψ` is `L²`-quasilocal with the
same decay `μ`. -/
theorem isL2Quasilocal_adjoint
    {Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)} {μ : ℝ → ℝ}
    (hΨ : IsL2Quasilocal Ψ μ) : IsL2Quasilocal (ContinuousLinearMap.adjoint Ψ) μ := by
  refine ⟨hΨ.1, hΨ.2.1, fun u r hr ↦ ?_⟩
  set f : Lp ℝ 2 (volume : Measure E) := ContinuousLinearMap.adjoint Ψ u
  set U : Set E := exterior (closedNeighborhood (l2Support u) r)
  let V : ℕ → Set E := fun n ↦ exterior (closedNeighborhood (l2Support u) (r + 1 / ((n : ℝ) + 1)))
  have hV_bound : ∀ n, ‖restrictToDomainLp (V n) f‖ ≤ μ r * ‖u‖ := fun n ↦ by
    have hV_meas : MeasurableSet (V n) := isOpen_exterior.measurableSet
    set v : Lp ℝ 2 (volume : Measure E) :=
      ((Lp.memLp f).indicator hV_meas.nullMeasurableSet).toLp ((V n).indicator f)
    have hv_ae : (v : E → ℝ) =ᵐ[volume] (V n).indicator f :=
      ((Lp.memLp f).indicator hV_meas.nullMeasurableSet).coeFn_toLp
    have hclos_sub : closure (V n) ⊆ U := fun x hx ↦ by
      rw [mem_exterior_closedNeighborhood_iff]
      have hle_on : V n ⊆ {y : E |
          ENNReal.ofReal (r + 1 / ((n : ℝ) + 1)) ≤ Metric.infEDist y (l2Support u)} :=
        fun y hy ↦ (mem_exterior_closedNeighborhood_iff.mp hy).le
      have hx_ge : ENNReal.ofReal (r + 1 / ((n : ℝ) + 1)) ≤ Metric.infEDist x (l2Support u) :=
        closure_minimal hle_on (isClosed_le continuous_const Metric.continuous_infEDist) hx
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)).trans_le hx_ge
    have hv_supp : l2Support v ⊆ closure (V n) := by
      rw [l2Support_subset_iff_ae_eq_zero_compl isClosed_closure v]
      filter_upwards [hv_ae] with x hx hnot
      rw [hx, indicator_of_notMem fun hmem ↦ hnot (subset_closure hmem)]
    have hu_in_W : l2Support u ⊆ exterior (closedNeighborhood (l2Support v) r) :=
      subset_exterior_closedNeighborhood_of_isClosed
        (isClosed_l2Support v) (hv_supp.trans hclos_sub)
    set W : Set E := exterior (closedNeighborhood (l2Support v) r)
    have hW_meas : MeasurableSet W := isOpen_exterior.measurableSet
    have hu_out_W : ∀ᵐ x ∂volume, x ∉ W → u x = 0 :=
      ((l2Support_subset_iff_ae_eq_zero_compl (isClosed_l2Support u) u).mp Subset.rfl).mono
        fun x hx hxW ↦ hx fun hmem ↦ hxW (hu_in_W hmem)
    have hnorm_sq : ‖restrictToDomainLp (V n) f‖ ^ 2 = ⟪f, v⟫_ℝ := by
      rw [norm_restrictToDomainLp_sq_eq, L2.inner_def, ← integral_indicator hV_meas]
      refine integral_congr_ae ?_
      filter_upwards [hv_ae] with x hx
      change (V n).indicator (fun y ↦ (f y) ^ 2) x = inner ℝ (f x) (v x)
      rw [RCLike.inner_apply, conj_trivial, hx]; by_cases hxV : x ∈ V n <;> simp [hxV, sq]
    have hinner_W : ⟪u, Ψ v⟫_ℝ = ⟪restrictToDomainLp W u, restrictToDomainLp W (Ψ v)⟫_ℝ := by
      rw [L2.inner_def, L2.inner_def]
      have hcompl : ∫ x in Wᶜ, inner ℝ (u x) ((Ψ v) x) = 0 :=
        setIntegral_eq_zero_of_ae_eq_zero <| hu_out_W.mono fun x hx hxW ↦ by simp [hx hxW]
      rw [← integral_add_compl hW_meas (L2.integrable_inner (𝕜 := ℝ) u (Ψ v)), hcompl, add_zero]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_restrictToDomainLp W u, coeFn_restrictToDomainLp W (Ψ v)] with x h1 h2
      rw [h1, h2]
    have hcs : ‖restrictToDomainLp (V n) f‖ ^ 2 ≤ μ r * ‖u‖ * ‖restrictToDomainLp (V n) f‖ := by
      have hadj : ⟪f, v⟫_ℝ = ⟪u, Ψ v⟫_ℝ := ContinuousLinearMap.adjoint_inner_left Ψ v u
      calc ‖restrictToDomainLp (V n) f‖ ^ 2 = ⟪u, Ψ v⟫_ℝ := hnorm_sq.trans hadj
        _ ≤ |⟪u, Ψ v⟫_ℝ| := le_abs_self _
        _ = |⟪restrictToDomainLp W u, restrictToDomainLp W (Ψ v)⟫_ℝ| := by rw [hinner_W]
        _ ≤ ‖restrictToDomainLp W u‖ * ‖restrictToDomainLp W (Ψ v)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u‖ * (μ r * ‖v‖) :=
            mul_le_mul (norm_restrictToDomainLp_le W u) (hΨ.2.2 v r hr) (norm_nonneg _)
              (norm_nonneg u)
        _ = μ r * ‖u‖ * ‖restrictToDomainLp (V n) f‖ := by
            rw [norm_indicatorLp_eq hV_meas f]; ring
    by_cases h0 : ‖restrictToDomainLp (V n) f‖ = 0
    · rw [h0]; exact mul_nonneg (hΨ.1 r hr) (norm_nonneg u)
    · have hpos : 0 < ‖restrictToDomainLp (V n) f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hsq_le : ‖restrictToDomainLp U f‖ ^ 2 ≤ (μ r * ‖u‖) ^ 2 :=
    le_of_tendsto (tendsto_norm_restrictToDomainLp_sq_exterior_add_one_div (l2Support u) r f)
      (.of_forall fun n ↦ pow_le_pow_left₀ (norm_nonneg _) (hV_bound n) 2)
  exact le_of_sq_le_sq hsq_le (mul_nonneg (hΨ.1 r hr) (norm_nonneg u))

/-- The Hilbert adjoint on `L²(E)` preserves every `L²` propagation bound `R`. -/
theorem hasL2PropagationBound_adjoint
    {Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)} {R : ℝ}
    (hR : HasL2PropagationBound Ψ R) :
    HasL2PropagationBound (ContinuousLinearMap.adjoint Ψ) R := by
  refine ⟨hR.1, fun u ↦ ?_⟩
  rw [l2Support_subset_iff_ae_eq_zero_compl isClosed_closedNeighborhood]
  change ∀ᵐ x ∂volume, x ∈ (closedNeighborhood (l2Support u) R)ᶜ →
    (ContinuousLinearMap.adjoint Ψ u) x = 0
  rw [← restrictToDomainLp_eq_zero_iff_ae isClosed_closedNeighborhood.isOpen_compl.measurableSet,
    ← exterior_closedNeighborhood_eq_compl]
  have hql : IsL2Quasilocal Ψ (fun r ↦ if r ≤ R then ‖Ψ‖ else 0) := by
    refine ⟨fun r _ ↦ by dsimp only; split_ifs <;> positivity, ?_, fun v r _ ↦ ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop R] with r hr
      rw [ite_eq_right_iff.mpr fun hle ↦ (hr.not_ge hle).elim]
    · dsimp only; split_ifs with hr
      · exact (norm_restrictToDomainLp_le _ _).trans (Ψ.le_opNorm v)
      · have hsupp : l2Support (Ψ v) ⊆ closedNeighborhood (l2Support v) r :=
          (hR.2 v).trans (closedNeighborhood_mono_radius _ (lt_of_not_ge hr).le)
        have hz : restrictToDomainLp (exterior (closedNeighborhood (l2Support v) r)) (Ψ v) = 0 := by
          rw [exterior_closedNeighborhood_eq_compl,
            restrictToDomainLp_eq_zero_iff_ae
              isClosed_closedNeighborhood.isOpen_compl.measurableSet]
          exact (l2Support_subset_iff_ae_eq_zero_compl isClosed_closedNeighborhood (Ψ v)).mp hsupp
        rw [hz, norm_zero, zero_mul]
  have hadj := isL2Quasilocal_adjoint hql
  set f : Lp ℝ 2 (volume : Measure E) := ContinuousLinearMap.adjoint Ψ u
  have hV_zero : ∀ n : ℕ,
      ‖restrictToDomainLp (exterior (closedNeighborhood (l2Support u) (R + 1 / ((n : ℝ) + 1))))
        f‖ ^ 2 = 0 := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hr_pos : 0 < R + 1 / ((n : ℝ) + 1) := by linarith [hR.1]
    have hnot : ¬ R + 1 / ((n : ℝ) + 1) ≤ R := by linarith
    have hb := hadj.2.2 u (R + 1 / ((n : ℝ) + 1)) hr_pos
    dsimp only at hb
    rw [ite_eq_right_iff.mpr fun hle ↦ (hnot hle).elim, zero_mul] at hb
    rw [le_antisymm hb (norm_nonneg _), zero_pow two_ne_zero]
  have hsq0 : ‖restrictToDomainLp (exterior (closedNeighborhood (l2Support u) R)) f‖ ^ 2 = 0 :=
    tendsto_nhds_unique (tendsto_norm_restrictToDomainLp_sq_exterior_add_one_div (l2Support u) R f)
      (by simpa only [hV_zero] using tendsto_const_nhds)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

theorem hasL2FinitePropagation_adjoint
    {Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)}
    (hfin : HasL2FinitePropagation Ψ) :
    HasL2FinitePropagation (ContinuousLinearMap.adjoint Ψ) :=
  hfin.imp fun _ hR ↦ hasL2PropagationBound_adjoint hR

/-- `B0Submodule E s` is closed under the Banach adjoint `opAdjoint`. -/
theorem opAdjoint_mem_B0Submodule {s : ℝ}
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} (hΨ : Ψ ∈ B0Submodule E s) :
    opAdjoint Ψ ∈ B0Submodule E s := by
  rw [mem_B0Submodule_iff] at hΨ ⊢
  intro ε hε
  obtain ⟨Ψ₁, Ψ₂, rfl, hΨ₂⟩ := hΨ ε hε
  exact ⟨ContinuousLinearMap.adjoint Ψ₁, opAdjoint Ψ₂,
    by rw [map_add, opAdjoint_l2OpToHsNegCLM], by rwa [norm_opAdjoint]⟩

/-! #### Finite-Propagation Pairing Vanishing -/

/-- **Pairing vanishing under finite propagation (exterior-neighborhood form)**: if `Ψ` has
propagation bound `R`, `u ∈ tildeSubmodule E s U`, `v ∈ tildeSubmodule E s V`, and
`V ⊆ exterior (closedNeighborhood U R)`, then `Ψ u v = 0`. -/
theorem pairing_eq_zero_of_hasPropagationBound {s : ℝ} {hs : 0 ≤ s}
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} {R : ℝ}
    (hR : HasPropagationBound hs Ψ R) {U V : Set E}
    {u v : RealFracSobolev E s} (hu : u ∈ tildeSubmodule E s U) (hv : v ∈ tildeSubmodule E s V)
    (hV_ext : V ⊆ exterior (closedNeighborhood U R)) : Ψ u v = 0 := by
  have hu_supp : hsSupport hs u ⊆ closure U := hsSupport_subset_closure_of_mem_tildeSubmodule hs hu
  have hnbhd : closedNeighborhood (hsSupport hs u) R ⊆ closedNeighborhood U R := by
    rw [← closedNeighborhood_closure U R]; exact closedNeighborhood_mono_set hu_supp R
  have hres0 : restrictNegCLM E s (exterior (closedNeighborhood (hsSupport hs u) R)) (Ψ u) = 0 := by
    rw [exterior_closedNeighborhood_eq_compl]
    exact (negSupport_subset_iff_restrictNegCLM_compl_eq_zero hs
      isClosed_closedNeighborhood (Ψ u)).mp (hR.2 u)
  have hv' : v ∈ tildeSubmodule E s (exterior (closedNeighborhood (hsSupport hs u) R)) :=
    tildeSubmodule_mono (hV_ext.trans (exterior_anti hnbhd)) hv
  have h0 : restrictNegCLM E s (exterior (closedNeighborhood (hsSupport hs u) R)) (Ψ u)
      ⟨v, hv'⟩ = 0 := by rw [hres0]; rfl
  simpa [restrictNegCLM_apply_coe] using h0

/-- **Pairing vanishing under finite propagation (strict distance separation form)**: if `Ψ` has
propagation bound `R`, `V` is open, `u ∈ tildeSubmodule E s U`, `v ∈ tildeSubmodule E s V`, and
`∀ x ∈ U, ∀ y ∈ V, R < dist x y`, then `Ψ u v = 0`. -/
theorem pairing_eq_zero_of_hasPropagationBound_of_forall_dist_gt {s : ℝ} {hs : 0 ≤ s}
    {Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s} {R : ℝ}
    (hR : HasPropagationBound hs Ψ R) {U V : Set E} (hV : IsOpen V)
    {u v : RealFracSobolev E s} (hu : u ∈ tildeSubmodule E s U) (hv : v ∈ tildeSubmodule E s V)
    (hsep : ∀ x ∈ U, ∀ y ∈ V, R < dist x y) : Ψ u v = 0 :=
  pairing_eq_zero_of_hasPropagationBound hR hu hv
    (subset_exterior_closedNeighborhood_of_isOpen_of_forall_dist_gt hR.1 hV hsep)

end QuasilocalOperators

end Papers.arxiv_2110_11063
