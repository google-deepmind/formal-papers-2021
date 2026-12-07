module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Đ. Khuê Lê-Huu, Karteek Alahari,
   "Regularized Frank-Wolfe for Dense CRFs: Generalizing Mean Field and Beyond",
   arXiv:2110.14759 (v2), https://arxiv.org/abs/2110.14759. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Optimization.ADMM.Basic
public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.EntropicMirror
public import Papers.arxiv_2110_14759.SpecialCases

import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
import PaperLib.Optimization.FirstOrder.SemismoothSimplex
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Peer MAP Inference Methods and Joint Intended-Domain Non-Vacuity

Formalization of Appendix D.3 (PGD, `eq:pgd`), Appendix D.4 (PGM & FISTA, `eq:pgm`), Appendix D.5
(EMD & Numerically stable EMD, `eq:md`–`eq:emd-stable`), and Appendix D.6 (Nonconvex ADMM,
`eq:admm-x`–`eq:admm-z`, `lines 1356–1425`) of Lê-Huu and Alahari (`arXiv:2110.14759v2`), bridging
all baseline continuous CRF MAP inference algorithms directly onto canonical `PaperLib` carriers,
together with a joint non-vacuity witness on a genuine non-convex two-node Potts CRF. All results
hold under standard Lean axioms.

## Main declarations

- **Projection bridges**: `nearestPointProj_crfSimplex_eq_projCrfSimplex`,
  `nearestPointProj_crfSimplex_mem`, `proximalMap_charIndicator_eq_nearestPointProj`,
  `proxGradStep_crfSimplex_eq_nearestPointProj`.
- **Projected gradient descent (Appendix D.3, PGD, `eq:pgd`, `lines 1356–1362`)**: `pgdTarget`,
  `pgdStep`, `pgdTarget_eq_projCrfSimplex`, `pgdStep_mem_crfSimplex`,
  `pgdTarget_iff_isGFWSubproblemSol`.
- **Proximal gradient & FISTA (Appendix D.4, `eq:pgm`, `lines 1363–1379`)**: `pgmStep`,
  `pgmStep_eq_nearestPointProj`, `pgmStep_iff_isMinOn`, `fistaCRFX`, `fistaCRFY`,
  `fistaCRF_isAcceleratedProxGradSeq`, `fistaCRF_step_eq`, `fistaCRF_mem_crfSimplex`.
- **Entropic mirror descent & numerically stable EMD (Appendix D.5, `eq:md`–`eq:emd-stable`,
  `lines 1380–1414`)**: `crfBregmanKL`, `crfBregmanKL_nonneg`, `crfBregmanKL_eq_zero_iff`,
  `crfBregmanKL_eq_bregman_entropy`, `emdStep`, `emdStep_eq_crfSoftmax`,
  `emdStep_mem_crfSimplex`, `emdStep_iff_isMinOn`, `emdStableStep`, `emdStableStep_zero_eps`,
  `emdStableStep_mem_crfSimplex`.
- **Nonconvex ADMM (Appendix D.6, `eq:admm-x`–`eq:admm-z`, `lines 1415–1424`)**: `admmXStep`,
  `admmZStep`, `admmDualStep`, `admmDualStep_apply`, `admmStep_mem_crfSimplex`,
  `admmXStep_iff_isAdmmZMin`, `admmZStep_iff_isAdmmZMin`, `admm_fixedPoint_isStationary`.
- **Joint intended-domain non-vacuity witness**: `pottsWitnessU`,
  `exists_nonvacuous_nonconvex_potts_crf_witness`.

## Source correspondence

- Appendix D.3 (`lines 1356–1362`, `eq:pgd`): `pgdTarget`, `pgdStep`,
  `pgdTarget_eq_projCrfSimplex`, `pgdStep_mem_crfSimplex`, `pgdTarget_iff_isGFWSubproblemSol`.
- Appendix D.4 (`lines 1363–1379`, `eq:pgm`): `pgmStep`, `pgmStep_eq_nearestPointProj`,
  `pgmStep_iff_isMinOn`, `fistaCRFX`, `fistaCRFY`, `fistaCRF_isAcceleratedProxGradSeq`,
  `fistaCRF_step_eq`, `fistaCRF_mem_crfSimplex`.
- Appendix D.5 (`lines 1380–1414`, `eq:md`, `eq:bregman`, `eq:kullback-leibler`,
  `eq:emd-unstable`, `eq:emd-stable`): `crfBregmanKL`, `crfBregmanKL_eq_bregman_entropy`,
  `emdStep`, `emdStep_eq_crfSoftmax`, `emdStep_mem_crfSimplex`, `emdStep_iff_isMinOn`,
  `emdStableStep`, `emdStableStep_zero_eps`, `emdStableStep_mem_crfSimplex`.
- Appendix D.6 (`lines 1415–1424`, `eq:admm-x`, `eq:admm-z`): `admmXStep`, `admmZStep`,
  `admmDualStep`, `admmStep_mem_crfSimplex`, `admmXStep_iff_isAdmmZMin`,
  `admmZStep_iff_isAdmmZMin`, `admm_fixedPoint_isStationary`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2110_14759

/-! ### 1. Projection and Proximal Bridges (`Metric.nearestPointProj`, `TauCeti.proximalMap`) -/

section ProjectionBridges

/-- The canonical metric projection `Metric.nearestPointProj (crfSimplex V S)` coincides with
the nodewise simplex projection `projCrfSimplex` whenever `[Nonempty S]`. -/
theorem nearestPointProj_crfSimplex_eq_projCrfSimplex {V S : Type*} [Fintype V] [Fintype S]
    [Nonempty S] (x : EuclideanSpace ℝ (V × S)) :
    Metric.nearestPointProj (crfSimplex V S) x = projCrfSimplex x := by
  have hne_fn : Nonempty (V → S) := ⟨fun _ ↦ Classical.arbitrary S⟩
  have hx_unp : x ∈ Metric.unpSet (crfSimplex V S) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex crfSimplex_nonempty isCompact_crfSimplex.isClosed
      convex_crfSimplex]
    exact Set.mem_univ x
  have hmem : projCrfSimplex x ∈ Metric.metricProjSet (crfSimplex V S) x := by
    rw [Metric.mem_metricProjSet_iff_inner_le_zero convex_crfSimplex]
    exact (eq_projCrfSimplex_iff (x := x) (p := projCrfSimplex x)).1 rfl
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hx_unp hmem).symm

/-- `Metric.nearestPointProj (crfSimplex V S) x` belongs to `crfSimplex V S`. -/
theorem nearestPointProj_crfSimplex_mem {V S : Type*} [Fintype V] [Fintype S]
    [Nonempty (V → S)] (x : EuclideanSpace ℝ (V × S)) :
    Metric.nearestPointProj (crfSimplex V S) x ∈ crfSimplex V S := by
  have hx_unp : x ∈ Metric.unpSet (crfSimplex V S) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex crfSimplex_nonempty isCompact_crfSimplex.isClosed
      convex_crfSimplex]
    exact Set.mem_univ x
  exact Metric.nearestPointProj_mem_of_mem_unpSet hx_unp

/-- For any nonempty closed convex set `C` in a Hilbert space `H` and positive step `0 < γ`,
`TauCeti.proximalMap (VariationalAnalysis.charIndicator C) γ y = Metric.nearestPointProj C y`. -/
theorem proximalMap_charIndicator_eq_nearestPointProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {γ : ℝ≥0} (hγ : 0 < γ) (y : H) :
    TauCeti.proximalMap (VariationalAnalysis.charIndicator C) γ y =
      Metric.nearestPointProj C y := by
  let p₀ := Metric.nearestPointProj C y
  have hy_unp : y ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]
    exact Set.mem_univ y
  have hp₀_proj : p₀ ∈ Metric.metricProjSet C y :=
    Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hy_unp
  rw [Metric.mem_metricProjSet_iff] at hp₀_proj
  have hp₀_res : p₀ ∈ TauCeti.moreauYosidaResolvent (VariationalAnalysis.charIndicator C) γ y := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro z
    by_cases hz : z ∈ C
    · rw [VariationalAnalysis.charIndicator_of_mem hp₀_proj.1,
        VariationalAnalysis.charIndicator_of_mem hz, zero_add, zero_add,
        EReal.coe_ennreal_le_coe_ennreal_iff]
      have hed : edist y p₀ ≤ edist y z := by
        simpa only [edist_dist] using ENNReal.ofReal_le_ofReal (hp₀_proj.2 z hz)
      gcongr
    · rw [VariationalAnalysis.charIndicator_of_notMem hz,
        EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
      exact le_top
  have hne : (TauCeti.moreauYosidaResolvent
      (VariationalAnalysis.charIndicator C) γ y).Nonempty := ⟨p₀, hp₀_res⟩
  set q := TauCeti.proximalMap (VariationalAnalysis.charIndicator C) γ y
  have hq_res := TauCeti.proximalMap_mem_of_nonempty hne
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff] at hq_res
  have hden_pos : (2 : ℝ≥0∞) * γ ≠ 0 := mul_ne_zero two_ne_zero (ENNReal.coe_ne_zero.2 hγ.ne')
  have hden_top : (2 : ℝ≥0∞) * γ ≠ ⊤ := by finiteness
  have hq_mem : q ∈ C := by
    by_contra hq_nmem
    have hle := hq_res p₀
    rw [VariationalAnalysis.charIndicator_of_notMem hq_nmem,
      VariationalAnalysis.charIndicator_of_mem hp₀_proj.1,
      EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _), zero_add, top_le_iff,
      EReal.coe_ennreal_eq_top_iff] at hle
    have hed : edist y p₀ ≠ ⊤ := edist_ne_top y p₀
    exact (by finiteness : edist y p₀ ^ 2 / ((2 : ℝ≥0∞) * γ) ≠ ⊤) hle
  have hq_le : ∀ z ∈ C, dist y q ≤ dist y z := by
    intro z hz
    have hle := hq_res z
    rw [VariationalAnalysis.charIndicator_of_mem hq_mem,
      VariationalAnalysis.charIndicator_of_mem hz, zero_add, zero_add,
      EReal.coe_ennreal_le_coe_ennreal_iff] at hle
    have hsq : edist y q ^ 2 ≤ edist y z ^ 2 := by
      calc edist y q ^ 2 = (edist y q ^ 2 / ((2 : ℝ≥0∞) * γ)) * ((2 : ℝ≥0∞) * γ) :=
            (ENNReal.div_mul_cancel hden_pos hden_top).symm
        _ ≤ (edist y z ^ 2 / ((2 : ℝ≥0∞) * γ)) * ((2 : ℝ≥0∞) * γ) := by gcongr
        _ = edist y z ^ 2 := ENNReal.div_mul_cancel hden_pos hden_top
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_pow dist_nonneg,
      ← ENNReal.ofReal_pow dist_nonneg, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hsq
    nlinarith [dist_nonneg (x := y) (y := q), dist_nonneg (x := y) (y := z)]
  exact Metric.eq_nearestPointProj_of_mem_unpSet hy_unp
    (Metric.mem_metricProjSet_iff.2 ⟨hq_mem, hq_le⟩)

/-- `TauCeti.proxGradStep` with `charIndicator (crfSimplex V S)` and `0 < γ` equals
`Metric.nearestPointProj (crfSimplex V S) (x - γ • g x)`. -/
theorem proxGradStep_crfSimplex_eq_nearestPointProj {V S : Type*} [Fintype V] [Fintype S]
    [Nonempty (V → S)] (g : EuclideanSpace ℝ (V × S) → EuclideanSpace ℝ (V × S))
    {γ : ℝ≥0} (hγ : 0 < γ) (x : EuclideanSpace ℝ (V × S)) :
    TauCeti.proxGradStep g (VariationalAnalysis.charIndicator (crfSimplex V S)) γ x =
      Metric.nearestPointProj (crfSimplex V S) (x - (γ : ℝ) • g x) := by
  rw [TauCeti.proxGradStep_def]
  exact proximalMap_charIndicator_eq_nearestPointProj crfSimplex_nonempty
    isCompact_crfSimplex.isClosed convex_crfSimplex hγ _

private lemma isMinOn_norm_sq_crfSimplex_iff {V S : Type*} [Fintype V] [Fintype S] [Nonempty S]
    (v p : EuclideanSpace ℝ (V × S)) :
    p = Metric.nearestPointProj (crfSimplex V S) v ↔
      p ∈ crfSimplex V S ∧ ∀ q ∈ crfSimplex V S, ‖p - v‖ ^ 2 ≤ ‖q - v‖ ^ 2 := by
  rw [nearestPointProj_crfSimplex_eq_projCrfSimplex, eq_projCrfSimplex_iff]
  constructor
  · rintro ⟨hp, hvi⟩
    refine ⟨hp, fun q hq ↦ ?_⟩
    have hdiff : q - v = (q - p) - (v - p) := by abel
    have hsq : ‖q - v‖ ^ 2 =
        ‖q - p‖ ^ 2 - 2 * ⟪v - p, q - p⟫ + ‖p - v‖ ^ 2 := by
      rw [hdiff, norm_sub_sq_real, norm_sub_rev v p, real_inner_comm]
    linarith [sq_nonneg ‖q - p‖, hvi q hq]
  · rintro ⟨hp, hmin⟩
    refine ⟨hp, fun q hq ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ⟪v - p, q - p⟫ := hlt
    rcases eq_or_ne q p with rfl | hne
    · simp at hpos
    · have hnorm_pos : 0 < ‖q - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
      let t : ℝ := min 1 (⟪v - p, q - p⟫ / (2 * ‖q - p‖ ^ 2))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos (by positivity))
      have ht_le : t ≤ 1 := min_le_left _ _
      let w : EuclideanSpace ℝ (V × S) := p + t • (q - p)
      have hw_mem : w ∈ crfSimplex V S := by
        have hw_eq : w = (1 - t) • p + t • q := by simp only [w]; module
        rw [hw_eq]
        exact convex_crfSimplex hp hq (sub_nonneg.2 ht_le) ht_pos.le (sub_add_cancel 1 t)
      have hdist : ‖w - v‖ ^ 2 < ‖p - v‖ ^ 2 := by
        have hwv : w - v = (p - v) + t • (q - p) := by simp only [w]; abel
        rw [hwv, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow,
          real_inner_smul_right, show p - v = -(v - p) by abel, norm_neg, inner_neg_left]
        have hbd : t * ‖q - p‖ ^ 2 ≤ (1 / 2 : ℝ) * ⟪v - p, q - p⟫ := by
          have hdiv : t ≤ ⟪v - p, q - p⟫ / (2 * ‖q - p‖ ^ 2) := min_le_right _ _
          have hmul := mul_le_mul_of_nonneg_right hdiv (le_of_lt hnorm_pos)
          have hnp : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne)
          have hid : (⟪v - p, q - p⟫ / (2 * ‖q - p‖ ^ 2)) * ‖q - p‖ ^ 2 =
              (1 / 2 : ℝ) * ⟪v - p, q - p⟫ := by
            field_simp [hnp]
          linarith
        nlinarith
      linarith [hmin w hw_mem]

end ProjectionBridges

/-! ### 2. Projected Gradient Descent (Appendix D.3, PGD, `eq:pgd`, `lines 1356–1362`) -/

section PGD

variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]

/-- Projected-gradient target `Metric.nearestPointProj (crfSimplex V S) (x - energyGrad P u x)`. -/
@[expose]
def pgdTarget (P : Matrix (V × S) (V × S) ℝ) (u x : EuclideanSpace ℝ (V × S)) :
    EuclideanSpace ℝ (V × S) :=
  Metric.nearestPointProj (crfSimplex V S) (x - energyGrad P u x)

/-- Definitional unfolding of `pgdTarget`. -/
theorem pgdTarget_def (P : Matrix (V × S) (V × S) ℝ) (u x : EuclideanSpace ℝ (V × S)) :
    pgdTarget P u x = Metric.nearestPointProj (crfSimplex V S) (x - energyGrad P u x) := rfl

/-- Projected-gradient update `x + α • (pgdTarget P u x - x)` with stepsize `α`. -/
@[expose]
def pgdStep (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S)) (α : ℝ)
    (x : EuclideanSpace ℝ (V × S)) : EuclideanSpace ℝ (V × S) :=
  x + α • (pgdTarget P u x - x)

/-- Definitional unfolding of `pgdStep`. -/
theorem pgdStep_def (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S)) (α : ℝ)
    (x : EuclideanSpace ℝ (V × S)) :
    pgdStep P u α x = x + α • (pgdTarget P u x - x) := rfl

/-- `pgdTarget` matches the nodewise projection `projCrfSimplex (x - energyGrad P u x)`. -/
theorem pgdTarget_eq_projCrfSimplex [Nonempty S] (P : Matrix (V × S) (V × S) ℝ)
    (u x : EuclideanSpace ℝ (V × S)) :
    pgdTarget P u x = projCrfSimplex (x - energyGrad P u x) :=
  nearestPointProj_crfSimplex_eq_projCrfSimplex _

/-- Every projected-gradient step with `α ∈ [0, 1]` preserves feasibility in `crfSimplex V S`. -/
theorem pgdStep_mem_crfSimplex [Nonempty (V → S)] (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (V × S)} (hx : x ∈ crfSimplex V S) :
    pgdStep P u α x ∈ crfSimplex V S :=
  convex_crfSimplex.add_smul_sub_mem hx (nearestPointProj_crfSimplex_mem _) hα

/-- Variational characterization: `p = pgdTarget P u x` if and only if `p` solves
`IsGFWSubproblemSol` for `energyGrad P u` and the anchored quadratic regularizer
`z ↦ (1 / 2) * ‖z - x‖ ^ 2` on `crfSimplex V S`. -/
theorem pgdTarget_iff_isGFWSubproblemSol [Nonempty S] (P : Matrix (V × S) (V × S) ℝ)
    (u x p : EuclideanSpace ℝ (V × S)) :
    p = pgdTarget P u x ↔
      IsGFWSubproblemSol (energyGrad P u)
        (TauCeti.domainErealRegularizer (fun z ↦ (1 / 2 : ℝ) * ‖z - x‖ ^ 2)
          (crfSimplex V S)) x p := by
  have hquad : ∀ q : EuclideanSpace ℝ (V × S),
      ⟪energyGrad P u x, q⟫ + (1 / 2 : ℝ) * ‖q - x‖ ^ 2 =
        (1 / 2 : ℝ) * ‖q - (x - energyGrad P u x)‖ ^ 2 +
          ⟪energyGrad P u x, x⟫ - (1 / 2 : ℝ) * ‖energyGrad P u x‖ ^ 2 := fun q ↦ by
    have hdiff : q - (x - energyGrad P u x) = (q - x) + energyGrad P u x := by abel
    rw [hdiff, norm_add_sq_real, inner_sub_left, real_inner_comm q, real_inner_comm x]
    ring
  rw [pgdTarget_def, isMinOn_norm_sq_crfSimplex_iff, isGFWSubproblemSol_def]
  constructor
  · rintro ⟨hp, hmin⟩
    refine ⟨by rw [TauCeti.domainErealRegularizer_of_mem hp]; exact EReal.coe_ne_top _,
      fun q hq ↦ ?_⟩
    have hq_mem : q ∈ crfSimplex V S :=
      not_not.1 (TauCeti.domainErealRegularizer_eq_top_iff.not.1 hq)
    rw [TauCeti.domainErealRegularizer_of_mem hp, TauCeti.domainErealRegularizer_of_mem hq_mem,
      EReal.toReal_coe, EReal.toReal_coe, hquad p, hquad q]
    linarith [hmin q hq_mem]
  · rintro ⟨hp_top, hmin⟩
    have hp : p ∈ crfSimplex V S :=
      not_not.1 (TauCeti.domainErealRegularizer_eq_top_iff.not.1 hp_top)
    refine ⟨hp, fun q hq ↦ ?_⟩
    have hq_top : TauCeti.domainErealRegularizer (fun z ↦ (1 / 2 : ℝ) * ‖z - x‖ ^ 2)
        (crfSimplex V S) q ≠ ⊤ := by
      rw [TauCeti.domainErealRegularizer_of_mem hq]; exact EReal.coe_ne_top _
    have hle := hmin q hq_top
    rw [TauCeti.domainErealRegularizer_of_mem hp, TauCeti.domainErealRegularizer_of_mem hq,
      EReal.toReal_coe, EReal.toReal_coe, hquad p, hquad q] at hle
    linarith

end PGD

/-! ### 3. Proximal Gradient Method and FISTA (Appendix D.4, `eq:pgm`, `lines 1363–1379`) -/

section PGMAndFISTA

variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]

/-- Proximal-gradient step on `crfSimplex V S` for `energyGrad P u` with stepsize `γ` via
`TauCeti.proxGradStep`. -/
@[expose]
def pgmStep (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S)) (γ : ℝ≥0)
    (x : EuclideanSpace ℝ (V × S)) : EuclideanSpace ℝ (V × S) :=
  TauCeti.proxGradStep (energyGrad P u) (VariationalAnalysis.charIndicator (crfSimplex V S)) γ x

/-- Definitional unfolding of `pgmStep`. -/
theorem pgmStep_def (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S)) (γ : ℝ≥0)
    (x : EuclideanSpace ℝ (V × S)) :
    pgmStep P u γ x =
      TauCeti.proxGradStep (energyGrad P u)
        (VariationalAnalysis.charIndicator (crfSimplex V S)) γ x := rfl

/-- For `0 < γ`, `pgmStep P u γ x` equals the metric projection
`Metric.nearestPointProj (crfSimplex V S) (x - (γ : ℝ) • energyGrad P u x)`. -/
theorem pgmStep_eq_nearestPointProj [Nonempty (V → S)] (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) {γ : ℝ≥0} (hγ : 0 < γ) (x : EuclideanSpace ℝ (V × S)) :
    pgmStep P u γ x =
      Metric.nearestPointProj (crfSimplex V S) (x - (γ : ℝ) • energyGrad P u x) :=
  proxGradStep_crfSimplex_eq_nearestPointProj (energyGrad P u) hγ x

/-- Variational characterization of `pgmStep`: for `0 < γ`, `z = pgmStep P u γ x` if and only if
`z ∈ crfSimplex V S` minimizes `w ↦ ⟪energyGrad P u x, w⟫ + (1 / (2 * γ)) * ‖w - x‖ ^ 2` over
`crfSimplex V S`. -/
theorem pgmStep_iff_isMinOn [Nonempty S] (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) {γ : ℝ≥0} (hγ : 0 < γ)
    (x z : EuclideanSpace ℝ (V × S)) :
    z = pgmStep P u γ x ↔
      z ∈ crfSimplex V S ∧ ∀ w ∈ crfSimplex V S,
        ⟪energyGrad P u x, z⟫ + (1 / (2 * (γ : ℝ))) * ‖z - x‖ ^ 2 ≤
          ⟪energyGrad P u x, w⟫ + (1 / (2 * (γ : ℝ))) * ‖w - x‖ ^ 2 := by
  have hne_fn : Nonempty (V → S) := ⟨fun _ ↦ Classical.arbitrary S⟩
  have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hfac : 0 < (1 / (2 * (γ : ℝ))) := by positivity
  rw [pgmStep_eq_nearestPointProj P u hγ, isMinOn_norm_sq_crfSimplex_iff]
  have hquad : ∀ w : EuclideanSpace ℝ (V × S),
      ⟪energyGrad P u x, w⟫ + (1 / (2 * (γ : ℝ))) * ‖w - x‖ ^ 2 =
        (1 / (2 * (γ : ℝ))) * ‖w - (x - (γ : ℝ) • energyGrad P u x)‖ ^ 2 +
          ⟪energyGrad P u x, x⟫ - ((γ : ℝ) / 2) * ‖energyGrad P u x‖ ^ 2 := fun w ↦ by
    have hdiff : w - (x - (γ : ℝ) • energyGrad P u x) = (w - x) + (γ : ℝ) • energyGrad P u x := by
      abel
    rw [hdiff, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow,
      real_inner_smul_right, inner_sub_left, real_inner_comm w, real_inner_comm x]
    field_simp [hγ_pos.ne']
    ring
  refine and_congr_right fun _ ↦ forall₂_congr fun w _ ↦ ?_
  rw [hquad z, hquad w]
  constructor <;> intro h
  · linarith [mul_le_mul_of_nonneg_left h hfac.le]
  · exact (mul_le_mul_iff_right₀ hfac).1 (by linarith)

/-- Accelerated proximal-gradient primal iterate sequence on `crfSimplex V S` initialized at
`crfSoftmax (-u)` via `TauCeti.fistaX` and `TauCeti.nesterovWeight`. -/
@[expose]
def fistaCRFX (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S)) (α : ℝ≥0) :
    ℕ → EuclideanSpace ℝ (V × S) :=
  TauCeti.fistaX (energyGrad P u) (VariationalAnalysis.charIndicator (crfSimplex V S)) α
    TauCeti.nesterovWeight (crfSoftmax (-u))

/-- Definitional unfolding of `fistaCRFX`. -/
theorem fistaCRFX_def (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S)) (α : ℝ≥0) :
    fistaCRFX P u α =
      TauCeti.fistaX (energyGrad P u) (VariationalAnalysis.charIndicator (crfSimplex V S)) α
        TauCeti.nesterovWeight (crfSoftmax (-u)) := rfl

/-- Accelerated proximal-gradient extrapolated momentum sequence on `crfSimplex V S` initialized at
`crfSoftmax (-u)` via `TauCeti.fistaY` and `TauCeti.nesterovWeight`. -/
@[expose]
def fistaCRFY (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S)) (α : ℝ≥0) :
    ℕ → EuclideanSpace ℝ (V × S) :=
  TauCeti.fistaY (energyGrad P u) (VariationalAnalysis.charIndicator (crfSimplex V S)) α
    TauCeti.nesterovWeight (crfSoftmax (-u))

/-- Definitional unfolding of `fistaCRFY`. -/
theorem fistaCRFY_def (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S)) (α : ℝ≥0) :
    fistaCRFY P u α =
      TauCeti.fistaY (energyGrad P u) (VariationalAnalysis.charIndicator (crfSimplex V S)) α
        TauCeti.nesterovWeight (crfSoftmax (-u)) := rfl

/-- `(fistaCRFX P u α, fistaCRFY P u α, TauCeti.nesterovWeight)` is an accelerated
proximal-gradient (`TauCeti.IsAcceleratedProxGradSeq`) trajectory. -/
theorem fistaCRF_isAcceleratedProxGradSeq (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) (α : ℝ≥0) :
    TauCeti.IsAcceleratedProxGradSeq (energyGrad P u)
      (VariationalAnalysis.charIndicator (crfSimplex V S)) α
      (fistaCRFX P u α) (fistaCRFY P u α) TauCeti.nesterovWeight :=
  TauCeti.isAcceleratedProxGradSeq_fista _ _ α TauCeti.isNesterovWeightSeq_nesterovWeight _

/-- Explicit initial conditions and recurrence equations for `fistaCRFX P u α`,
`fistaCRFY P u α`, and `TauCeti.nesterovWeight` when `0 < α`. -/
theorem fistaCRF_step_eq [Nonempty (V → S)] (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) {α : ℝ≥0} (hα : 0 < α) (k : ℕ) :
    fistaCRFX P u α 0 = crfSoftmax (-u) ∧
      fistaCRFY P u α 0 = crfSoftmax (-u) ∧
      TauCeti.nesterovWeight 0 = 1 ∧
      fistaCRFX P u α (k + 1) = Metric.nearestPointProj (crfSimplex V S)
        (fistaCRFY P u α k - (α : ℝ) • energyGrad P u (fistaCRFY P u α k)) ∧
      TauCeti.nesterovWeight (k + 1) =
        (1 + Real.sqrt (1 + 4 * TauCeti.nesterovWeight k ^ 2)) / 2 ∧
      fistaCRFY P u α (k + 1) = fistaCRFX P u α (k + 1) +
        ((TauCeti.nesterovWeight k - 1) / TauCeti.nesterovWeight (k + 1)) •
          (fistaCRFX P u α (k + 1) - fistaCRFX P u α k) := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩
  rw [fistaCRFX_def, TauCeti.fistaX_succ]
  exact proxGradStep_crfSimplex_eq_nearestPointProj (energyGrad P u) hα _

/-- Every primal iterate `fistaCRFX P u α k` lies in `crfSimplex V S` when `[Nonempty S]` and
`0 < α`. -/
theorem fistaCRF_mem_crfSimplex [Nonempty S] (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) {α : ℝ≥0} (hα : 0 < α) (k : ℕ) :
    fistaCRFX P u α k ∈ crfSimplex V S := by
  have hne_fn : Nonempty (V → S) := ⟨fun _ ↦ Classical.arbitrary S⟩
  cases k with
  | zero => exact crfSoftmax_mem (-u)
  | succ m =>
    rw [(fistaCRF_step_eq P u hα m).2.2.2.1]
    exact nearestPointProj_crfSimplex_mem _

end PGMAndFISTA

/-! ### 4. Entropic Mirror Descent and Numerically Stable EMD (Appendix D.5,
`eq:md`–`eq:emd-stable`, `lines 1380–1414`) -/

section EntropicMirrorDescent

variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]

omit [DecidableEq V] [DecidableEq S] in
/-- Coordinatewise Kullback–Leibler divergence on `EuclideanSpace ℝ (V × S)` summed from
`Optimization.klDivergenceScalar`. -/
@[expose]
def crfBregmanKL (x y : EuclideanSpace ℝ (V × S)) : ℝ :=
  ∑ p : V × S, Optimization.klDivergenceScalar (x p) (y p)

omit [DecidableEq V] [DecidableEq S] in
/-- Definitional unfolding of `crfBregmanKL`. -/
theorem crfBregmanKL_def (x y : EuclideanSpace ℝ (V × S)) :
    crfBregmanKL x y = ∑ p : V × S, Optimization.klDivergenceScalar (x p) (y p) := rfl

omit [DecidableEq V] [DecidableEq S] in
/-- Nonnegativity of `crfBregmanKL x y` whenever `0 ≤ x p` and `0 < y p` coordinatewise. -/
theorem crfBregmanKL_nonneg {x y : EuclideanSpace ℝ (V × S)}
    (hx : ∀ p, 0 ≤ x p) (hy : ∀ p, 0 < y p) :
    0 ≤ crfBregmanKL x y :=
  Finset.sum_nonneg fun p _ ↦ Optimization.klDivergenceScalar_nonneg (hx p) (hy p)

omit [DecidableEq V] [DecidableEq S] in
/-- Definiteness of `crfBregmanKL`: for `0 ≤ x p` and `0 < y p`, `crfBregmanKL x y = 0 ↔ y = x`.
-/
theorem crfBregmanKL_eq_zero_iff {x y : EuclideanSpace ℝ (V × S)}
    (hx : ∀ p, 0 ≤ x p) (hy : ∀ p, 0 < y p) :
    crfBregmanKL x y = 0 ↔ y = x := by
  rw [crfBregmanKL_def, Finset.sum_eq_zero_iff_of_nonneg
    fun p _ ↦ Optimization.klDivergenceScalar_nonneg (hx p) (hy p)]
  constructor
  · intro h
    ext p
    exact (Optimization.klDivergenceScalar_eq_zero_iff (hx p) (hy p)).1 (h p (Finset.mem_univ p))
  · rintro rfl p _
    exact Optimization.klDivergenceScalar_self (y p)

omit [DecidableEq V] [DecidableEq S] in
/-- Bregman divergence identities for unit negative entropy `entropyRegPotential 1`: for
`x, y ∈ crfSimplex V S` with `∀ p, 0 < y p`, `crfBregmanKL x y` equals
`entropyRegPotential 1 x - entropyRegPotential 1 y - ∑ p, (1 + Real.log (y p)) * (x p - y p)`,
`∑ p, x p * Real.log (x p / y p)`, and `(∑ p, x p * Real.log (x p)) - ∑ p, x p * Real.log (y p)`.
-/
theorem crfBregmanKL_eq_bregman_entropy {x y : EuclideanSpace ℝ (V × S)}
    (hx : x ∈ crfSimplex V S) (hy : y ∈ crfSimplex V S) (hy_pos : ∀ p, 0 < y p) :
    crfBregmanKL x y =
        entropyRegPotential 1 x - entropyRegPotential 1 y -
          ∑ p : V × S, (1 + Real.log (y p)) * (x p - y p) ∧
      crfBregmanKL x y = ∑ p : V × S, x p * Real.log (x p / y p) ∧
      crfBregmanKL x y =
        (∑ p : V × S, x p * Real.log (x p)) - ∑ p : V × S, x p * Real.log (y p) := by
  have hsum_eq : ∑ p : V × S, y p = ∑ p : V × S, x p := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [show ∀ z : EuclideanSpace ℝ (V × S), ∀ i : V,
      ∑ s : S, z (i, s) = ∑ s : S, nodeSlice z i s from fun _ _ ↦ rfl]
    simp_rw [(hx _).2, (hy _).2]
  have hkl_ratio : crfBregmanKL x y = ∑ p : V × S, x p * Real.log (x p / y p) := by
    rw [crfBregmanKL_def]
    simp only [Optimization.klDivergenceScalar_def, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith [hsum_eq]
  have hkl_diff : crfBregmanKL x y =
      (∑ p : V × S, x p * Real.log (x p)) - ∑ p : V × S, x p * Real.log (y p) := by
    rw [hkl_ratio, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases eq_or_lt_of_le ((hx p.1).1 p.2) with hxp0 | hxp_pos
    · have hp0 : x p = 0 := hxp0.symm
      simp [hp0]
    · have hp_pos : 0 < x p := hxp_pos
      rw [Real.log_div hp_pos.ne' (hy_pos p).ne']
      ring
  have hsum_zero : ∑ p : V × S, (x p - y p) = 0 := by
    rw [Finset.sum_sub_distrib]
    linarith [hsum_eq]
  have hbreg :
      entropyRegPotential 1 x - entropyRegPotential 1 y -
          ∑ p : V × S, (1 + Real.log (y p)) * (x p - y p) =
        (∑ p : V × S, x p * Real.log (x p)) - ∑ p : V × S, x p * Real.log (y p) := by
    have hsplit : ∑ p : V × S, (1 + Real.log (y p)) * (x p - y p) =
        ∑ p : V × S, (x p - y p) +
          (∑ p : V × S, x p * Real.log (y p) - ∑ p : V × S, y p * Real.log (y p)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [entropyRegPotential_apply, entropyRegPotential_apply, one_mul, one_mul, hsplit, hsum_zero,
      zero_add]
    ring
  exact ⟨hkl_diff.trans hbreg.symm, hkl_ratio, hkl_diff⟩

/-- Nodewise multiplicative entropic mirror-descent update normalizing
`t ↦ x (p.1, t) * Real.exp (-α * energyGrad P u x (p.1, t))` over each node slice. -/
@[expose]
def emdStep (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S)) (α : ℝ)
    (x : EuclideanSpace ℝ (V × S)) : EuclideanSpace ℝ (V × S) :=
  WithLp.toLp 2 (fun p ↦ x p * Real.exp (-α * energyGrad P u x p) /
    ∑ t : S, x (p.1, t) * Real.exp (-α * energyGrad P u x (p.1, t)))

/-- Definitional unfolding of `emdStep`. -/
theorem emdStep_def (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S)) (α : ℝ)
    (x : EuclideanSpace ℝ (V × S)) :
    emdStep P u α x =
      WithLp.toLp 2 (fun p ↦ x p * Real.exp (-α * energyGrad P u x p) /
        ∑ t : S, x (p.1, t) * Real.exp (-α * energyGrad P u x (p.1, t))) := rfl

/-- When `∀ p, 0 < x p`, `emdStep P u α x` equals `crfSoftmax` applied to
`p ↦ Real.log (x p) - α * energyGrad P u x p`. -/
theorem emdStep_eq_crfSoftmax (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S))
    (α : ℝ) {x : EuclideanSpace ℝ (V × S)} (hx : ∀ p, 0 < x p) :
    emdStep P u α x =
      crfSoftmax (WithLp.toLp 2 (fun p ↦ Real.log (x p) - α * energyGrad P u x p)) := by
  ext ⟨i, s⟩
  change x (i, s) * Real.exp (-α * energyGrad P u x (i, s)) /
      ∑ t : S, x (i, t) * Real.exp (-α * energyGrad P u x (i, t)) =
    Real.exp (Real.log (x (i, s)) - α * energyGrad P u x (i, s)) /
      ∑ t : S, Real.exp (Real.log (x (i, t)) - α * energyGrad P u x (i, t))
  have hterm : ∀ t : S,
      Real.exp (Real.log (x (i, t)) - α * energyGrad P u x (i, t)) =
        x (i, t) * Real.exp (-α * energyGrad P u x (i, t)) := fun t ↦ by
    rw [sub_eq_add_neg, ← neg_mul, Real.exp_add, Real.exp_log (hx (i, t))]
  simp_rw [hterm]

/-- `emdStep P u α x` stays in `crfSimplex V S` and is strictly positive coordinatewise whenever
`∀ p, 0 < x p` and `[Nonempty S]`. -/
theorem emdStep_mem_crfSimplex [Nonempty S] (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) (α : ℝ) {x : EuclideanSpace ℝ (V × S)} (hx : ∀ p, 0 < x p) :
    emdStep P u α x ∈ crfSimplex V S ∧ ∀ p, 0 < emdStep P u α x p := by
  rw [emdStep_eq_crfSoftmax P u α hx]
  exact ⟨crfSoftmax_mem _, crfSoftmax_pos _⟩

/-- Mirror-descent variational optimality: for `0 < α`, `x ∈ crfSimplex V S` with `∀ p, 0 < x p`,
and `z ∈ crfSimplex V S`, `z = emdStep P u α x` if and only if `z` minimizes
`w ↦ ⟪energyGrad P u x, w⟫ + α⁻¹ * crfBregmanKL w x` over `crfSimplex V S`. -/
theorem emdStep_iff_isMinOn [Nonempty S] (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) {α : ℝ} (hα : 0 < α) {x z : EuclideanSpace ℝ (V × S)}
    (hx_mem : x ∈ crfSimplex V S) (hx_pos : ∀ p, 0 < x p) (hz_mem : z ∈ crfSimplex V S) :
    z = emdStep P u α x ↔
      ∀ w ∈ crfSimplex V S,
        ⟪energyGrad P u x, z⟫ + α⁻¹ * crfBregmanKL z x ≤
          ⟪energyGrad P u x, w⟫ + α⁻¹ * crfBregmanKL w x := by
  let c : EuclideanSpace ℝ (V × S) :=
    WithLp.toLp 2 (fun p ↦ α * energyGrad P u x p - Real.log (x p))
  have hc_neg : -c = WithLp.toLp 2 (fun p ↦ Real.log (x p) - α * energyGrad P u x p) := by
    ext p
    simp [c]
  have hobj_eq : ∀ w ∈ crfSimplex V S,
      ⟪energyGrad P u x, w⟫ + α⁻¹ * crfBregmanKL w x =
        α⁻¹ * ∑ i : V,
          (⟪nodeSlice c i, nodeSlice w i⟫ +
            ∑ s : S, nodeSlice w i s * Real.log (nodeSlice w i s)) := fun w hw ↦ by
    have hbreg := (crfBregmanKL_eq_bregman_entropy hw hx_mem hx_pos).2.2
    rw [hbreg, inner_eq_sum_nodeSlice, Fintype.sum_prod_type, Fintype.sum_prod_type,
      ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    have hsum_i : ∀ i : V,
        ⟪nodeSlice (energyGrad P u x) i, nodeSlice w i⟫ +
          α⁻¹ * ((∑ s : S, nodeSlice w i s * Real.log (nodeSlice w i s)) -
            ∑ s : S, nodeSlice w i s * Real.log (x (i, s))) =
          α⁻¹ * (⟪nodeSlice c i, nodeSlice w i⟫ +
            ∑ s : S, nodeSlice w i s * Real.log (nodeSlice w i s)) := fun i ↦ by
      have hinn : ⟪nodeSlice c i, nodeSlice w i⟫ =
          α * ⟪nodeSlice (energyGrad P u x) i, nodeSlice w i⟫ -
            ∑ s : S, nodeSlice w i s * Real.log (x (i, s)) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, nodeSlice_apply, c,
          mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        refine congrArg (· - _) (Finset.sum_congr rfl fun s _ ↦ ?_)
        ring
      rw [hinn]
      field_simp [hα.ne']
      ring
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hsum_i i]
    rfl
  have hopt_i : ∀ (i : V) (w : EuclideanSpace ℝ S), w ∈ Optimization.stdSimplex S →
      ⟪nodeSlice c i, nodeSlice (emdStep P u α x) i⟫ +
          ∑ s : S, nodeSlice (emdStep P u α x) i s * Real.log (nodeSlice (emdStep P u α x) i s) ≤
        ⟪nodeSlice c i, w⟫ + ∑ s : S, w s * Real.log (w s) := fun i w hw ↦ by
    have hlem := (lem_entropy_conjugate (nodeSlice c i)).1 hw
    have hsoft : nodeSlice (emdStep P u α x) i =
        WithLp.toLp 2 (Finset.softmax Finset.univ (fun s ↦ -(nodeSlice c i s))) := by
      rw [emdStep_eq_crfSoftmax P u α hx_pos, ← hc_neg, nodeSlice_crfSoftmax]
      rfl
    simpa [hsoft] using hlem
  have hemd_mem := (emdStep_mem_crfSimplex P u α hx_pos).1
  constructor
  · rintro rfl w hw
    rw [hobj_eq _ hemd_mem, hobj_eq w hw, mul_le_mul_iff_right₀ (inv_pos.2 hα)]
    exact Finset.sum_le_sum fun i _ ↦ hopt_i i (nodeSlice w i) (hw i)
  · intro hmin
    have hle := hmin (emdStep P u α x) hemd_mem
    rw [hobj_eq z hz_mem, hobj_eq _ hemd_mem, mul_le_mul_iff_right₀ (inv_pos.2 hα)] at hle
    have hzero : ∀ i ∈ (Finset.univ : Finset V),
        (⟪nodeSlice c i, nodeSlice z i⟫ +
            ∑ s : S, nodeSlice z i s * Real.log (nodeSlice z i s)) -
          (⟪nodeSlice c i, nodeSlice (emdStep P u α x) i⟫ +
            ∑ s : S, nodeSlice (emdStep P u α x) i s *
              Real.log (nodeSlice (emdStep P u α x) i s)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        sub_nonneg.2 (hopt_i i (nodeSlice z i) (hz_mem i))).1
        (le_antisymm (by rw [Finset.sum_sub_distrib]; linarith)
          (Finset.sum_nonneg fun i _ ↦ sub_nonneg.2 (hopt_i i (nodeSlice z i) (hz_mem i))))
    ext ⟨i, s⟩
    have hi_le :
        ⟪nodeSlice c i, nodeSlice z i⟫ +
            ∑ t : S, nodeSlice z i t * Real.log (nodeSlice z i t) ≤
          ⟪nodeSlice c i, nodeSlice (emdStep P u α x) i⟫ +
            ∑ t : S, nodeSlice (emdStep P u α x) i t *
              Real.log (nodeSlice (emdStep P u α x) i t) := by
      linarith [hzero i (Finset.mem_univ i)]
    have hsoft : nodeSlice (emdStep P u α x) i =
        WithLp.toLp 2 (Finset.softmax Finset.univ (fun t ↦ -(nodeSlice c i t))) := by
      rw [emdStep_eq_crfSoftmax P u α hx_pos, ← hc_neg, nodeSlice_crfSoftmax]
      rfl
    have heq_i := ((lem_entropy_conjugate (nodeSlice c i)).2 (nodeSlice z i) (hz_mem i)).1
      (by simpa [hsoft] using hi_le)
    rw [← nodeSlice_apply z i s, heq_i, ← hsoft, nodeSlice_apply]

/-- Stabilized entropic mirror-descent update with additive coordinate shift `eps` and per-node
exponent shift `m_i = α * min_s energyGrad P u x (i, s)`. -/
@[expose]
def emdStableStep [Nonempty S] (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S))
    (α eps : ℝ) (x : EuclideanSpace ℝ (V × S)) : EuclideanSpace ℝ (V × S) :=
  let m : V → ℝ := fun i ↦
    α * Finset.univ.inf' Finset.univ_nonempty (fun s : S ↦ energyGrad P u x (i, s))
  WithLp.toLp 2 (fun p ↦ (x p + eps) * Real.exp (-α * energyGrad P u x p + m p.1) /
    ∑ t : S, (x (p.1, t) + eps) * Real.exp (-α * energyGrad P u x (p.1, t) + m p.1))

/-- Definitional unfolding of `emdStableStep`. -/
theorem emdStableStep_def [Nonempty S] (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) (α eps : ℝ) (x : EuclideanSpace ℝ (V × S)) :
    emdStableStep P u α eps x =
      let m : V → ℝ := fun i ↦
        α * Finset.univ.inf' Finset.univ_nonempty (fun s : S ↦ energyGrad P u x (i, s))
      WithLp.toLp 2 (fun p ↦ (x p + eps) * Real.exp (-α * energyGrad P u x p + m p.1) /
        ∑ t : S, (x (p.1, t) + eps) * Real.exp (-α * energyGrad P u x (p.1, t) + m p.1)) := rfl

private lemma emdStableStep_apply [Nonempty S] (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) (α eps : ℝ) (x : EuclideanSpace ℝ (V × S)) (p : V × S) :
    emdStableStep P u α eps x p =
      (x p + eps) * Real.exp (-α * energyGrad P u x p +
        α * Finset.univ.inf' Finset.univ_nonempty (fun s : S ↦ energyGrad P u x (p.1, s))) /
      ∑ t : S, (x (p.1, t) + eps) * Real.exp (-α * energyGrad P u x (p.1, t) +
        α * Finset.univ.inf' Finset.univ_nonempty (fun s : S ↦ energyGrad P u x (p.1, s))) := rfl

/-- With `eps = 0`, `emdStableStep P u α 0 x` coincides with `emdStep P u α x` because the
per-node exponential shift cancels. -/
theorem emdStableStep_zero_eps [Nonempty S] (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) (α : ℝ) (x : EuclideanSpace ℝ (V × S)) :
    emdStableStep P u α 0 x = emdStep P u α x := by
  ext ⟨i, s⟩
  let m : ℝ := α * Finset.univ.inf' Finset.univ_nonempty (fun t : S ↦ energyGrad P u x (i, t))
  have hexp : Real.exp m ≠ 0 := (Real.exp_pos m).ne'
  change (x (i, s) + 0) * Real.exp (-α * energyGrad P u x (i, s) + m) /
      ∑ t : S, (x (i, t) + 0) * Real.exp (-α * energyGrad P u x (i, t) + m) =
    x (i, s) * Real.exp (-α * energyGrad P u x (i, s)) /
      ∑ t : S, x (i, t) * Real.exp (-α * energyGrad P u x (i, t))
  simp_rw [add_zero, Real.exp_add, ← mul_assoc, ← Finset.sum_mul]
  rw [mul_div_mul_right _ _ hexp]

/-- For `0 ≤ x p` and `0 < eps`, `emdStableStep P u α eps x` always lies in `crfSimplex V S`
and has strictly positive coordinates. -/
theorem emdStableStep_mem_crfSimplex [Nonempty S] (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) (α : ℝ) {eps : ℝ} (heps : 0 < eps)
    {x : EuclideanSpace ℝ (V × S)} (hx : ∀ p, 0 ≤ x p) :
    emdStableStep P u α eps x ∈ crfSimplex V S ∧ ∀ p, 0 < emdStableStep P u α eps x p := by
  have hnum_pos : ∀ p : V × S,
      0 < (x p + eps) * Real.exp (-α * energyGrad P u x p +
        α * Finset.univ.inf' Finset.univ_nonempty (fun s : S ↦ energyGrad P u x (p.1, s))) :=
    fun p ↦ mul_pos (by linarith [hx p]) (Real.exp_pos _)
  have hden_pos : ∀ i : V,
      0 < ∑ t : S, (x (i, t) + eps) * Real.exp (-α * energyGrad P u x (i, t) +
        α * Finset.univ.inf' Finset.univ_nonempty (fun s : S ↦ energyGrad P u x (i, s))) :=
    fun i ↦ Finset.sum_pos (fun t _ ↦ hnum_pos (i, t)) Finset.univ_nonempty
  refine ⟨fun i ↦ ⟨fun s ↦ ?_, ?_⟩, fun ⟨i, s⟩ ↦ ?_⟩
  · rw [nodeSlice_apply, emdStableStep_apply]
    exact (div_pos (hnum_pos (i, s)) (hden_pos i)).le
  · simp only [nodeSlice_apply, emdStableStep_apply, ← Finset.sum_div]
    exact div_self (hden_pos i).ne'
  · rw [emdStableStep_apply]
    exact div_pos (hnum_pos (i, s)) (hden_pos i)

end EntropicMirrorDescent

/-! ### 5. Nonconvex ADMM (Appendix D.6, `eq:admm-x`–`eq:admm-z`, `lines 1415–1424`) -/

section NonconvexADMM

variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]

/-- Primal `x`-update
`Metric.nearestPointProj (crfSimplex V S) (z - ρ⁻¹ • (y + (1 / 2) • P z + u))` for split quadratic
MAP inference. -/
@[expose]
def admmXStep (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S)) (ρ : ℝ)
    (z y : EuclideanSpace ℝ (V × S)) : EuclideanSpace ℝ (V × S) :=
  Metric.nearestPointProj (crfSimplex V S)
    (z - ρ⁻¹ • (y + (1 / 2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) P z + u))

/-- Definitional unfolding of `admmXStep`. -/
theorem admmXStep_def (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S)) (ρ : ℝ)
    (z y : EuclideanSpace ℝ (V × S)) :
    admmXStep P u ρ z y =
      Metric.nearestPointProj (crfSimplex V S)
        (z - ρ⁻¹ • (y + (1 / 2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) P z + u)) := rfl

/-- Auxiliary `z`-update `Metric.nearestPointProj (crfSimplex V S) (x - ρ⁻¹ • (-y + (1 / 2) • P x))`
for split quadratic MAP inference. -/
@[expose]
def admmZStep (P : Matrix (V × S) (V × S) ℝ) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (V × S)) : EuclideanSpace ℝ (V × S) :=
  Metric.nearestPointProj (crfSimplex V S)
    (x - ρ⁻¹ • (-y + (1 / 2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) P x))

/-- Definitional unfolding of `admmZStep`. -/
theorem admmZStep_def (P : Matrix (V × S) (V × S) ℝ) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (V × S)) :
    admmZStep P ρ x y =
      Metric.nearestPointProj (crfSimplex V S)
        (x - ρ⁻¹ • (-y + (1 / 2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) P x)) := rfl

omit [DecidableEq V] [DecidableEq S] in
/-- Dual multiplier update instantiated from `ADMM.admmDualUpdate` with `A = id`, `B = -id`, and
`c = 0`. -/
@[expose]
def admmDualStep (ρ : ℝ) (x z y : EuclideanSpace ℝ (V × S)) : EuclideanSpace ℝ (V × S) :=
  ADMM.admmDualUpdate (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (V × S)))
    (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (V × S))) 0 ρ x z y

omit [DecidableEq V] [DecidableEq S] in
/-- Definitional unfolding of `admmDualStep`. -/
theorem admmDualStep_def (ρ : ℝ) (x z y : EuclideanSpace ℝ (V × S)) :
    admmDualStep ρ x z y =
      ADMM.admmDualUpdate (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (V × S)))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (V × S))) 0 ρ x z y := rfl

omit [DecidableEq V] [DecidableEq S] in
/-- Explicit formula `admmDualStep ρ x z y = y + ρ • (x - z)`. -/
@[simp, grind =]
theorem admmDualStep_apply (ρ : ℝ) (x z y : EuclideanSpace ℝ (V × S)) :
    admmDualStep ρ x z y = y + ρ • (x - z) := by
  simp [admmDualStep_def, ADMM.admmDualUpdate_def, sub_eq_add_neg]

/-- Both `admmXStep` and `admmZStep` produce feasible iterates in `crfSimplex V S`. -/
theorem admmStep_mem_crfSimplex [Nonempty (V → S)] (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) (ρ : ℝ) (x z y : EuclideanSpace ℝ (V × S)) :
    admmXStep P u ρ z y ∈ crfSimplex V S ∧ admmZStep P ρ x y ∈ crfSimplex V S :=
  ⟨nearestPointProj_crfSimplex_mem _, nearestPointProj_crfSimplex_mem _⟩

/-- Variational characterization of `admmXStep` via `ADMM.IsAdmmZMin` for `0 < ρ`. -/
theorem admmXStep_iff_isAdmmZMin [Nonempty (V → S)] (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) {ρ : ℝ} (hρ : 0 < ρ)
    (z y w : EuclideanSpace ℝ (V × S)) :
    ADMM.IsAdmmZMin (VariationalAnalysis.charIndicator (crfSimplex V S))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (V × S)))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (V × S))) 0 ρ z
        (-(y + (1 / 2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) P z + u)) w ↔
      w = admmXStep P u ρ z y := by
  rw [ADMM.isAdmmZMin_charIndicator_iff_nearestPointProj crfSimplex_nonempty
    isCompact_crfSimplex.isClosed convex_crfSimplex hρ, admmXStep_def,
    show ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (V × S)) z +
        ρ⁻¹ • (-(y + (1 / 2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) P z + u)) =
      z - ρ⁻¹ • (y + (1 / 2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) P z + u) by
      simp only [ContinuousLinearMap.id_apply]; module]

/-- Variational characterization of `admmZStep` via `ADMM.IsAdmmZMin` for `0 < ρ`. -/
theorem admmZStep_iff_isAdmmZMin [Nonempty (V → S)] (P : Matrix (V × S) (V × S) ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (x y w : EuclideanSpace ℝ (V × S)) :
    ADMM.IsAdmmZMin (VariationalAnalysis.charIndicator (crfSimplex V S))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (V × S)))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (V × S))) 0 ρ x
        (y - (1 / 2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) P x) w ↔
      w = admmZStep P ρ x y := by
  rw [ADMM.isAdmmZMin_charIndicator_iff_nearestPointProj crfSimplex_nonempty
    isCompact_crfSimplex.isClosed convex_crfSimplex hρ, admmZStep_def,
    show ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (V × S)) x +
        ρ⁻¹ • (y - (1 / 2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) P x) =
      x - ρ⁻¹ • (-y + (1 / 2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) P x) by
      simp only [ContinuousLinearMap.id_apply]; module]

/-- Any fixed point `(x, z, y)` of `(admmXStep, admmZStep, admmDualStep)` with `0 < ρ` satisfies
`z = x ∈ crfSimplex V S` and first-order stationarity
`-energyGrad P u x ∈ ∂(charIndicator (crfSimplex V S))(x)`. -/
theorem admm_fixedPoint_isStationary [Nonempty (V → S)] (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) {ρ : ℝ} (hρ : 0 < ρ)
    {x z y : EuclideanSpace ℝ (V × S)} (hx_eq : admmXStep P u ρ z y = x)
    (hz_eq : admmZStep P ρ x y = z) (hy_eq : admmDualStep ρ x z y = y) :
    x ∈ crfSimplex V S ∧ z = x ∧
      -energyGrad P u x ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (V × S)))
          (VariationalAnalysis.charIndicator (crfSimplex V S)) x := by
  have hzx : z = x := by
    rw [admmDualStep_apply, add_eq_left, smul_eq_zero, or_iff_right hρ.ne', sub_eq_zero] at hy_eq
    exact hy_eq.symm
  rw [hzx] at hx_eq hz_eq
  have hx_mem : x ∈ crfSimplex V S := hx_eq ▸ nearestPointProj_crfSimplex_mem _
  have hunp : ∀ v : EuclideanSpace ℝ (V × S), v ∈ Metric.unpSet (crfSimplex V S) := fun v ↦ by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex crfSimplex_nonempty isCompact_crfSimplex.isClosed
      convex_crfSimplex]
    exact Set.mem_univ v
  have hx_vi : ∀ q ∈ crfSimplex V S,
      ⟪(x - ρ⁻¹ • (y + (1 / 2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) P x + u)) - x,
        q - x⟫ ≤ 0 := by
    have hmem := Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet
      (hunp (x - ρ⁻¹ • (y + (1 / 2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) P x + u)))
    rw [← admmXStep_def, hx_eq, Metric.mem_metricProjSet_iff_inner_le_zero convex_crfSimplex]
      at hmem
    exact hmem.2
  have hz_vi : ∀ q ∈ crfSimplex V S,
      ⟪(x - ρ⁻¹ • (-y + (1 / 2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) P x)) - x,
        q - x⟫ ≤ 0 := by
    have hmem := Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet
      (hunp (x - ρ⁻¹ • (-y + (1 / 2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) P x)))
    rw [← admmZStep_def, hz_eq, Metric.mem_metricProjSet_iff_inner_le_zero convex_crfSimplex]
      at hmem
    exact hmem.2
  refine ⟨hx_mem, hzx, ?_⟩
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le
    (innerₗ (EuclideanSpace ℝ (V × S))) (VariationalAnalysis.charIndicator_ne_bot _)
    (by simp [VariationalAnalysis.charIndicator_of_mem hx_mem])]
  intro q hq
  have hq_mem : q ∈ crfSimplex V S :=
    not_not.1 (VariationalAnalysis.charIndicator_eq_top_iff.not.1 hq)
  have h1 := hx_vi q hq_mem
  have h2 := hz_vi q hq_mem
  simp only [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left,
    Left.neg_nonpos_iff] at h1 h2
  have h1' : 0 ≤ ⟪y + (1 / 2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) P x + u, q - x⟫ :=
    nonneg_of_mul_nonneg_right h1 (inv_pos.2 hρ)
  have h2' : 0 ≤ ⟪-y + (1 / 2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) P x, q - x⟫ :=
    nonneg_of_mul_nonneg_right h2 (inv_pos.2 hρ)
  have hsum : ⟪energyGrad P u x, q - x⟫ =
      ⟪y + (1 / 2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) P x + u, q - x⟫ +
        ⟪-y + (1 / 2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) P x, q - x⟫ := by
    rw [← inner_add_left, energyGrad_def]
    congr 1
    module
  rw [VariationalAnalysis.charIndicator_of_mem hx_mem,
    VariationalAnalysis.charIndicator_of_mem hq_mem, EReal.toReal_zero,
    innerₗ_apply_apply, inner_neg_right, real_inner_comm]
  linarith

end NonconvexADMM

/-! ### 6. Joint Intended-Domain Non-Vacuity Witness (2-Node Nonconvex Potts Dense CRF) -/

section NonVacuityWitness

/-- Nonzero asymmetric unary potential vector on `Fin 2 × Fin 2` taking value `1 / 4` at `(0, 0)`
and `0` elsewhere. -/
@[expose]
def pottsWitnessU : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 (fun p ↦ if p.1 = 0 ∧ p.2 = 0 then (1 / 4 : ℝ) else 0)

/-- Definitional unfolding of `pottsWitnessU`. -/
theorem pottsWitnessU_def :
    pottsWitnessU =
      WithLp.toLp 2 (fun (p : Fin 2 × Fin 2) ↦
        if p.1 = 0 ∧ p.2 = 0 then (1 / 4 : ℝ) else 0) := rfl

/-- Ferromagnetic two-node two-label Potts pairwise matrix on `Fin 2 × Fin 2` (equal to `cexP`). -/
private def pottsWitnessP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if p.1 ≠ q.1 ∧ p.2 = q.2 then (-1 : ℝ) else 0

private lemma pottsWitnessP_eq_cexP : pottsWitnessP = cexP := rfl

private lemma pottsWitnessP_apply (p q : Fin 2 × Fin 2) :
    pottsWitnessP p q = if p.1 ≠ q.1 ∧ p.2 = q.2 then (-1 : ℝ) else 0 := rfl

private noncomputable def adaptiveIter {E : Type*} (step : E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => step (adaptiveIter step x₀ k)

/-- Joint intended-domain non-vacuity witness on the two-node two-label ferromagnetic Potts model
`(cexP, pottsWitnessU)` with regularization weight `2`:
1. `cexP` is symmetric, has zero diagonal node blocks, is nonzero, and yields a strictly non-convex
   continuous energy on `crfSimplex (Fin 2) (Fin 2)` agreeing with `mrfEnergy` on discrete
   assignments.
2. Both quadratic and entropic regularizers at weight `2` satisfy `IsGFWAssumptions`, admit an
   adaptive generalized Frank-Wolfe trajectory from `crfSoftmax (-pottsWitnessU)` whose
   conditional-gradient norms converge to `0`, and satisfy the block-coordinate-descent rounding
   energy bound.
3. The absolute-row-sum diagonal shift `convexQPDiagAbs cexP` restores global convexity, and
   `fistaCRFX`, `emdStep`, and `admmXStep` remain feasible in `crfSimplex (Fin 2) (Fin 2)`. -/
theorem exists_nonvacuous_nonconvex_potts_crf_witness :
    cexP.IsSymm ∧ (∀ i s t : Fin 2, cexP (i, s) (i, t) = 0) ∧ cexP ≠ 0 ∧
      ¬ ConvexOn ℝ (crfSimplex (Fin 2) (Fin 2)) (continuousEnergy cexP pottsWitnessU) ∧
      (∀ σ : Fin 2 → Fin 2, continuousEnergy cexP pottsWitnessU (oneHotAssign σ) =
        mrfEnergy (fun i s ↦ pottsWitnessU (i, s))
          (fun i j s t ↦ if i ≠ j ∧ s = t then (-1 : ℝ) else 0) σ) ∧
      IsGFWAssumptions (Set.univ : Set (EuclideanSpace ℝ (Fin 2 × Fin 2)))
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) cexP‖ 2 (continuousEnergy cexP pottsWitnessU)
        (energyGrad cexP pottsWitnessU)
        (TauCeti.domainErealRegularizer (l2RegPotential 2) (crfSimplex (Fin 2) (Fin 2))) ∧
      IsGFWAssumptions (Set.univ : Set (EuclideanSpace ℝ (Fin 2 × Fin 2)))
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) cexP‖ 2 (continuousEnergy cexP pottsWitnessU)
        (energyGrad cexP pottsWitnessU)
        (TauCeti.domainErealRegularizer (entropyRegPotential 2) (crfSimplex (Fin 2) (Fin 2))) ∧
      (∃ (x p : ℕ → EuclideanSpace ℝ (Fin 2 × Fin 2)) (α : ℕ → ℝ) (Fstar : ℝ),
        IsGFWTrajectory (energyGrad cexP pottsWitnessU)
          (TauCeti.domainErealRegularizer (entropyRegPotential 2) (crfSimplex (Fin 2) (Fin 2)))
          x p α ∧
        (∀ k, Fstar ≤ TauCeti.compositeObj (continuousEnergy cexP pottsWitnessU)
          (TauCeti.domainErealRegularizer (entropyRegPotential 2) (crfSimplex (Fin 2) (Fin 2)))
          (x k)) ∧
        Tendsto (fun i ↦ condGradNorm (energyGrad cexP pottsWitnessU)
          (TauCeti.domainErealRegularizer (entropyRegPotential 2) (crfSimplex (Fin 2) (Fin 2)))
          (x i) (p i)) atTop (𝓝 0)) ∧
      (∃ (xr xBar xStar : EuclideanSpace ℝ (Fin 2 × Fin 2)),
        xr ∈ crfSimplex (Fin 2) (Fin 2) ∧ IsBCDRoundCRF cexP pottsWitnessU xr xBar ∧
        xStar ∈ discreteSimplex (Fin 2) (Fin 2) ∧
        continuousEnergy cexP pottsWitnessU xBar ≤
          continuousEnergy cexP pottsWitnessU xStar + 2 * 2 * Real.log 2) ∧
      ConvexOn ℝ Set.univ (convexQPEnergy cexP pottsWitnessU (convexQPDiagAbs cexP)) ∧
      fistaCRFX cexP pottsWitnessU 1 1 ∈ crfSimplex (Fin 2) (Fin 2) ∧
      emdStep cexP pottsWitnessU 1 (crfSoftmax (-pottsWitnessU)) ∈ crfSimplex (Fin 2) (Fin 2) ∧
      admmXStep cexP pottsWitnessU 1 (crfSoftmax (-pottsWitnessU)) 0 ∈
        crfSimplex (Fin 2) (Fin 2) := by
  rw [← pottsWitnessP_eq_cexP]
  have hsymm : pottsWitnessP.IsSymm := by
    ext ⟨i, s⟩ ⟨j, t⟩
    simp only [Matrix.transpose_apply, pottsWitnessP_apply, ne_comm, eq_comm]
  have hdiag : ∀ i s t : Fin 2, pottsWitnessP (i, s) (i, t) = 0 := fun i s t ↦ by
    simp [pottsWitnessP_apply]
  have hne0 : pottsWitnessP ≠ 0 := by
    intro h
    have hev := congrFun (congrFun h (0, 0)) (1, 0)
    simp [pottsWitnessP_apply] at hev
  have hnonconv : ¬ ConvexOn ℝ (crfSimplex (Fin 2) (Fin 2))
      (continuousEnergy pottsWitnessP pottsWitnessU) := by
    intro hconv
    let x0 : EuclideanSpace ℝ (Fin 2 × Fin 2) := oneHotAssign (fun _ : Fin 2 ↦ (0 : Fin 2))
    let x1 : EuclideanSpace ℝ (Fin 2 × Fin 2) := oneHotAssign (fun _ : Fin 2 ↦ (1 : Fin 2))
    let xm : EuclideanSpace ℝ (Fin 2 × Fin 2) := (1 / 2 : ℝ) • x0 + (1 / 2 : ℝ) • x1
    have hx0_mem : x0 ∈ crfSimplex (Fin 2) (Fin 2) := (oneHotAssign_mem_discreteSimplex _).1
    have hx1_mem : x1 ∈ crfSimplex (Fin 2) (Fin 2) := (oneHotAssign_mem_discreteSimplex _).1
    have heval : ∀ x : EuclideanSpace ℝ (Fin 2 × Fin 2),
        continuousEnergy pottsWitnessP pottsWitnessU x =
          (1 / 2 : ℝ) * ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
            x p * pottsWitnessP p q * x q + (1 / 4 : ℝ) * x (0, 0) := fun x ↦ by
      rw [continuousEnergy_def, Matrix.inner_toEuclideanCLM, dotProduct, PiLp.inner_apply]
      simp only [Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial, pottsWitnessU_def,
        PiLp.toLp_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
        and_self, true_and, false_and, ↓reduceIte]
      ring
    have hx0_val : continuousEnergy pottsWitnessP pottsWitnessU x0 = -3 / 4 := by
      rw [heval]
      simp [x0, Fintype.sum_prod_type, Fin.sum_univ_two, pottsWitnessP_apply, oneHotAssign_apply]
      norm_num
    have hx1_val : continuousEnergy pottsWitnessP pottsWitnessU x1 = -1 := by
      rw [heval]
      simp [x1, Fintype.sum_prod_type, Fin.sum_univ_two, pottsWitnessP_apply, oneHotAssign_apply]
      norm_num
    have hxm_val : continuousEnergy pottsWitnessP pottsWitnessU xm = -3 / 8 := by
      rw [heval]
      simp [xm, x0, x1, Fintype.sum_prod_type, Fin.sum_univ_two, pottsWitnessP_apply,
        oneHotAssign_apply]
      norm_num
    have hle := hconv.2 hx0_mem hx1_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hle
    change continuousEnergy pottsWitnessP pottsWitnessU xm ≤
      (1 / 2 : ℝ) * continuousEnergy pottsWitnessP pottsWitnessU x0 +
        (1 / 2 : ℝ) * continuousEnergy pottsWitnessP pottsWitnessU x1 at hle
    linarith [hx0_val, hx1_val, hxm_val]
  have hmrf : ∀ σ : Fin 2 → Fin 2, continuousEnergy pottsWitnessP pottsWitnessU (oneHotAssign σ) =
      mrfEnergy (fun i s ↦ pottsWitnessU (i, s))
        (fun i j s t ↦ if i ≠ j ∧ s = t then (-1 : ℝ) else 0) σ := fun σ ↦
    continuousEnergy_oneHotAssign_eq_mrfEnergy hdiag (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) σ
  have hasm_l2 := isGFWAssumptions_crf_l2 (V := Fin 2) (S := Fin 2) hsymm pottsWitnessU
    (by norm_num : (0 : ℝ) ≤ 2)
  have hasm_ent := isGFWAssumptions_crf_entropy (V := Fin 2) (S := Fin 2) hsymm pottsWitnessU
    (by norm_num : (0 : ℝ) ≤ 2)
  have htraj_witness :
      ∃ (x p : ℕ → EuclideanSpace ℝ (Fin 2 × Fin 2)) (α : ℕ → ℝ) (Fstar : ℝ),
        IsGFWTrajectory (energyGrad pottsWitnessP pottsWitnessU)
          (TauCeti.domainErealRegularizer (entropyRegPotential 2) (crfSimplex (Fin 2) (Fin 2)))
          x p α ∧
        (∀ k, Fstar ≤ TauCeti.compositeObj (continuousEnergy pottsWitnessP pottsWitnessU)
          (TauCeti.domainErealRegularizer (entropyRegPotential 2) (crfSimplex (Fin 2) (Fin 2)))
          (x k)) ∧
        Tendsto (fun i ↦ condGradNorm (energyGrad pottsWitnessP pottsWitnessU)
          (TauCeti.domainErealRegularizer (entropyRegPotential 2) (crfSimplex (Fin 2) (Fin 2)))
          (x i) (p i)) atTop (𝓝 0) := by
    let g := TauCeti.domainErealRegularizer (entropyRegPotential (V := Fin 2) (S := Fin 2) 2)
      (crfSimplex (Fin 2) (Fin 2))
    let gradf := energyGrad pottsWitnessP pottsWitnessU
    let Lf := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) pottsWitnessP‖
    let sol : EuclideanSpace ℝ (Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 2 × Fin 2) :=
      fun z ↦ crfSoftmax (-((2 : ℝ)⁻¹) • gradf z)
    let step : EuclideanSpace ℝ (Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 2 × Fin 2) :=
      fun z ↦ z + adaptiveStepSize Lf 2 gradf g z (sol z) • (sol z - z)
    let x := adaptiveIter step (crfSoftmax (-pottsWitnessU))
    let p := fun k ↦ sol (x k)
    let α := fun k ↦ adaptiveStepSize Lf 2 gradf g (x k) (p k)
    have hsol : ∀ z, IsGFWSubproblemSol gradf g z (sol z) := fun z ↦
      (isGFWSubproblemSol_entropy_iff_eq_crfSoftmax pottsWitnessP pottsWitnessU two_pos z _).2 rfl
    have hg_dom : ∀ z ∈ crfSimplex (Fin 2) (Fin 2), g z ≠ ⊤ := fun z hz ↦ by
      dsimp only [g]
      rw [TauCeti.domainErealRegularizer_of_mem hz]
      exact EReal.coe_ne_top _
    have hx_mem : ∀ k, x k ∈ crfSimplex (Fin 2) (Fin 2) := by
      intro k
      induction k with
      | zero => exact crfSoftmax_mem _
      | succ m ih =>
        have hα_mem := adaptiveStepSize_mem_Icc (Lf := Lf) (by norm_num : (0 : ℝ) ≤ 2)
          (hg_dom (x m) ih) (hsol (x m))
        exact convex_crfSimplex.add_smul_sub_mem ih (crfSoftmax_mem _) hα_mem
    have htraj : IsGFWTrajectory gradf g x p α := by
      refine ⟨hg_dom (x 0) (hx_mem 0), fun k ↦ ⟨hsol (x k), ?_, rfl⟩⟩
      exact adaptiveStepSize_mem_Icc (Lf := Lf) (by norm_num : (0 : ℝ) ≤ 2)
        (hg_dom (x k) (hx_mem k)) (hsol (x k))
    obtain ⟨xMin, _, hxMin⟩ :=
      exists_isMinOn_compositeObj hasm_ent.semiConcave hasm_ent.strongConvex
    have hFstar : ∀ k, TauCeti.compositeObj (continuousEnergy pottsWitnessP pottsWitnessU) g xMin ≤
        TauCeti.compositeObj (continuousEnergy pottsWitnessP pottsWitnessU) g (x k) := fun k ↦
      hxMin (x k) (hg_dom (x k) (hx_mem k))
    have hcont : ContinuousOn (entropyRegPotential (V := Fin 2) (S := Fin 2) 2)
        (crfSimplex (Fin 2) (Fin 2)) := by
      have heq : entropyRegPotential (V := Fin 2) (S := Fin 2) 2 =
          fun z ↦ (2 : ℝ) * ∑ q : Fin 2 × Fin 2, z q * Real.log (z q) :=
        funext fun z ↦ entropyRegPotential_apply 2 z
      have hc : Continuous (entropyRegPotential (V := Fin 2) (S := Fin 2) 2) := by
        rw [heq]
        exact continuous_const.mul (continuous_finsetSum Finset.univ fun q _ ↦
          Real.continuous_mul_log.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 × Fin 2 ↦ ℝ) q))
      exact hc.continuousOn
    have hconv := crf_adaptive_converges hsymm pottsWitnessU two_pos hcont
      (strongConvexOn_entropyRegPotential (by norm_num)) htraj (fun _ ↦ rfl) hFstar 0
    exact ⟨x, p, α, TauCeti.compositeObj (continuousEnergy pottsWitnessP pottsWitnessU) g xMin,
      htraj,
      hFstar, hconv.2⟩
  have htight_witness :
      ∃ (xr xBar xStar : EuclideanSpace ℝ (Fin 2 × Fin 2)),
        xr ∈ crfSimplex (Fin 2) (Fin 2) ∧ IsBCDRoundCRF pottsWitnessP pottsWitnessU xr xBar ∧
        xStar ∈ discreteSimplex (Fin 2) (Fin 2) ∧
        continuousEnergy pottsWitnessP pottsWitnessU xBar ≤
          continuousEnergy pottsWitnessP pottsWitnessU xStar + 2 * 2 * Real.log 2 := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦
        (2 : ℝ) * ∑ q : Fin 2 × Fin 2, z q * Real.log (z q)) :=
      continuous_const.mul (continuous_finsetSum Finset.univ fun q _ ↦
        Real.continuous_mul_log.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 × Fin 2 ↦ ℝ) q))
    obtain ⟨xr, hxr_mem, hxr_min⟩ :=
      exists_isMinOn_continuousEnergy_add pottsWitnessP pottsWitnessU hcont.continuousOn
    obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
      exists_isMinOn_continuousEnergy_discreteSimplex (V := Fin 2) (S := Fin 2) pottsWitnessP
        pottsWitnessU
    have hbound := continuousEnergy_bcd_le_entropy pottsWitnessP pottsWitnessU
      (by norm_num : (0 : ℝ) ≤ 2) hxr_mem hxr_min
      (isBCDRoundCRF_bcdRoundCRF hsymm hdiag pottsWitnessU hxr_mem) hxStar_mem hxStar_min
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
    rw [hcard] at hbound
    exact ⟨xr, bcdRoundCRF pottsWitnessP pottsWitnessU xr, xStar, hxr_mem,
      isBCDRoundCRF_bcdRoundCRF hsymm hdiag pottsWitnessU hxr_mem, hxStar_mem, hbound⟩
  have hqp_conv : ConvexOn ℝ Set.univ
      (convexQPEnergy pottsWitnessP pottsWitnessU (convexQPDiagAbs pottsWitnessP)) :=
    convexOn_convexQPEnergy_of_abs_le hsymm pottsWitnessU (fun _ ↦ le_rfl)
  exact ⟨hsymm, hdiag, hne0, hnonconv, hmrf, hasm_l2, hasm_ent, htraj_witness, htight_witness,
    hqp_conv, fistaCRF_mem_crfSimplex pottsWitnessP pottsWitnessU one_pos 1,
    (emdStep_mem_crfSimplex pottsWitnessP pottsWitnessU 1 (crfSoftmax_pos (-pottsWitnessU))).1,
    (admmStep_mem_crfSimplex pottsWitnessP pottsWitnessU 1 (crfSoftmax (-pottsWitnessU))
      (crfSoftmax (-pottsWitnessU)) 0).1⟩

end NonVacuityWitness

end Papers.arxiv_2110_14759

end
