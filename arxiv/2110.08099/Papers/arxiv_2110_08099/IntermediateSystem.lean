module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Benedetto, Emanuele Caglioti, Stefano
   Rossi, "Mean-field limit for particle systems with topological interactions",
   arXiv:2110.08099 (v1, 2021-10-15), https://arxiv.org/abs/2110.08099. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_08099.MeanFieldSupport

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map

/-!
# Intermediate Frozen-Rank Particle System (`\eqref{eq:flussoeffe}`)

This module formalizes the intermediate `N`-particle system `\eqref{eq:flussoeffe}` introduced at
the start of Section 5 (`main.tex:1120-1138`) of Benedetto–Caglioti–Rossi (`arXiv:2110.08099v2`),
where communication weights are evaluated using the spatial marginal $Sf_t$ of the PDE solution
while velocity alignment averages over the empirical measure
$\nu^N_t = \frac{1}{N} \sum_{k=1}^N \delta_{(X^f_k(t), V^f_k(t))}$:

1. **Definitions (`IsIntermediateAgentSol`, `isIntermediateAgentSol_iff`, `intermediateAgentDist`,
   `le_intermediateAgentDist`, `intermediateAgentDist_nonneg`)**: solution predicate for
   `\eqref{eq:flussoeffe}` and trajectory discrepancy $\delta(t)$ from Proposition 5.1(ii).
2. **Global existence, uniqueness, and phase-space support bounds
   (`norm_intermediateAgentSol_le`, `exists_unique_intermediateAgentSol`)**: well-posedness of
   $(X^f_i(t), V^f_i(t))_{i=1}^N$ on $[0, T]$ with $\|X^f_i(t)\| \le R_x + t R_v$ and
   $\|V^f_i(t)\| \le R_v$.

## Main declarations

* `IsIntermediateAgentSol`, `isIntermediateAgentSol_iff`
* `intermediateAgentDist`, `intermediateAgentDist_def`, `le_intermediateAgentDist`,
  `intermediateAgentDist_nonneg`
* `continuous_commWeight_clamped`
* `norm_intermediateAgentSol_le`
* `exists_unique_intermediateAgentSol`

## Source correspondence

* Section 5 (`main.tex:1120-1138`, ``):
  `Papers.arxiv_2110_08099.IsIntermediateAgentSol`,
  `Papers.arxiv_2110_08099.intermediateAgentDist`,
  `Papers.arxiv_2110_08099.norm_intermediateAgentSol_le`,
  `Papers.arxiv_2110_08099.exists_unique_intermediateAgentSol`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2110_08099

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev PhaseSpace (d : ℕ) := Space d × Space d
private abbrev AgentPos (N d : ℕ) := Fin N → Space d
private abbrev AgentState (N d : ℕ) := AgentPos N d × AgentPos N d

/-! ### 1. Intermediate System Definitions -/
section IntermediateSystemDefs

/-- Solution `(Xf, Vf)` on `[0, T]` of the intermediate `N`-particle system `\eqref{eq:flussoeffe}`
(`main.tex:1120-1134`), where communication weights are evaluated using the spatial marginal
`Sf_t` of the PDE solution while velocity alignment averages over the empirical measure
$\nu^N_t = \frac{1}{N} \sum_{k=1}^N \delta_{(X^f_k(t), V^f_k(t))}$. -/
def IsIntermediateAgentSol {N d : ℕ} [NeZero N] (K : ℝ → ℝ)
    (f : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (T : ℝ) (X₀ V₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (Xf Vf : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  Xf 0 = X₀ ∧ Vf 0 = V₀ ∧
  (∀ i, ContinuousOn (fun t ↦ Xf t i) (Set.Icc 0 T) ∧
    ContinuousOn (fun t ↦ Vf t i) (Set.Icc 0 T)) ∧
  ∀ i, ∀ t ∈ Set.Ioo 0 T,
    let νt := (TauCeti.Probability.empiricalMeasureOfFintype (fun k ↦ (Xf t k, Vf t k)) :
      Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    HasDerivAt (fun s ↦ Xf s i) (Vf t i) t ∧
    HasDerivAt (fun s ↦ Vf s i)
      (topCuckerSmaleField K
        (spatialMarginal (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
        νt (Xf t i) (Vf t i)) t

/-- Unfolding characterization of `IsIntermediateAgentSol`. -/
theorem isIntermediateAgentSol_iff {N d : ℕ} [NeZero N] (K : ℝ → ℝ)
    (f : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (T : ℝ) (X₀ V₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (Xf Vf : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsIntermediateAgentSol K f T X₀ V₀ Xf Vf ↔
      Xf 0 = X₀ ∧ Vf 0 = V₀ ∧
      (∀ i, ContinuousOn (fun t ↦ Xf t i) (Set.Icc 0 T) ∧
        ContinuousOn (fun t ↦ Vf t i) (Set.Icc 0 T)) ∧
      ∀ i, ∀ t ∈ Set.Ioo 0 T,
        let νt := (TauCeti.Probability.empiricalMeasureOfFintype (fun k ↦ (Xf t k, Vf t k)) :
          Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        HasDerivAt (fun s ↦ Xf s i) (Vf t i) t ∧
        HasDerivAt (fun s ↦ Vf s i)
          (topCuckerSmaleField K
            (spatialMarginal (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
            νt (Xf t i) (Vf t i)) t := Iff.rfl

/-- Maximum phase-space trajectory discrepancy
$\delta(t) := \max_{i=1,\dots,N} (\|X^f_i - X^N_i\| + \|V^f_i - V^N_i\|)$
from Proposition 5.1(ii) (`main.tex:1147-1150`). -/
def intermediateAgentDist {N d : ℕ} [NeZero N]
    (Xf Vf XN VN : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖Xf i - XN i‖ + ‖Vf i - VN i‖

theorem intermediateAgentDist_def {N d : ℕ} [NeZero N]
    (Xf Vf XN VN : Fin N → EuclideanSpace ℝ (Fin d)) :
    intermediateAgentDist Xf Vf XN VN =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖Xf i - XN i‖ + ‖Vf i - VN i‖ := rfl

theorem le_intermediateAgentDist {N d : ℕ} [NeZero N]
    (Xf Vf XN VN : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    ‖Xf i - XN i‖ + ‖Vf i - VN i‖ ≤ intermediateAgentDist Xf Vf XN VN :=
  Finset.le_sup' (fun j ↦ ‖Xf j - XN j‖ + ‖Vf j - VN j‖) (Finset.mem_univ i)

theorem intermediateAgentDist_nonneg {N d : ℕ} [NeZero N]
    (Xf Vf XN VN : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ intermediateAgentDist Xf Vf XN VN :=
  (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans
    (le_intermediateAgentDist Xf Vf XN VN ⟨0, NeZero.pos N⟩)

end IntermediateSystemDefs

/-! ### 2. Truncation, Rank-Mass Continuity, and Well-Posedness of `(X^f, V^f)` -/
section IntermediateWellPosedness

private def radialProj {E : Type*} [NormedAddCommGroup E] [Module ℝ E] (R : ℝ) (x : E) : E :=
  min 1 (R / ‖x‖) • x

private theorem norm_radialProj_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖radialProj R x‖ ≤ R := by
  rw [radialProj, norm_smul,
    Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hR (norm_nonneg x)))]
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · simp [← hx0, hR]
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hx_pos.le).trans_eq
      (div_mul_cancel₀ R hx_pos.ne')

private theorem radialProj_eq_self {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) : radialProj R x = x := by
  rw [radialProj]
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · simp [norm_eq_zero.mp hx0.symm]
  · rw [min_eq_left ((one_le_div hx_pos).mpr hx), one_smul]

private theorem radialProj_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (x z : E) (hz : ‖z‖ ≤ R) :
    inner ℝ (x - radialProj R x) (z - radialProj R x) ≤ 0 := by
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · rw [norm_eq_zero.mp hx0.symm]; simp [radialProj]
  · rw [radialProj]; set α := min 1 (R / ‖x‖); have hα1 : α ≤ 1 := min_le_left _ _
    rcases eq_or_lt_of_le hα1 with hα_eq | hα_lt
    · simp [hα_eq]
    · have hα_lt' : R / ‖x‖ < 1 := by simpa [α] using hα_lt
      have hαx : α * ‖x‖ = R := by
        dsimp only [α]; rw [min_eq_right hα_lt'.le, div_mul_cancel₀ R hx_pos.ne']
      rw [show x - α • x = (1 - α) • x by rw [sub_smul, one_smul], inner_smul_left,
        RCLike.conj_to_real]
      refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hα1) ?_
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hin : inner ℝ x z ≤ ‖x‖ * R :=
        (real_inner_le_norm x z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg x))
      nlinarith

private theorem lipschitzWith_radialProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) : LipschitzWith 1 (radialProj (E := E) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set px := radialProj R x; set py := radialProj R y
  have h1 := radialProj_orth x py (norm_radialProj_le hR y)
  have h2 := radialProj_orth y px (norm_radialProj_le hR x)
  have hsum : inner ℝ ((x - y) - (px - py)) (px - py) ≥ 0 := by
    have h_id : inner ℝ ((x - y) - (px - py)) (px - py) =
        -(inner ℝ (x - px) (py - px) + inner ℝ (y - py) (px - py)) := by
      have hsub1 : (x - y) - (px - py) = (x - px) - (y - py) := by abel
      rw [hsub1, inner_sub_left, show py - px = -(px - py) by abel, inner_neg_right]; ring
    linarith
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hsum
  have hsq : ‖px - py‖ ^ 2 ≤ ‖x - y‖ * ‖px - py‖ :=
    (sub_nonneg.mp hsum).trans (real_inner_le_norm _ _)
  rcases eq_or_lt_of_le (norm_nonneg (px - py)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · rw [sq] at hsq; exact le_of_mul_le_mul_right hsq hpos

private theorem volume_real_closedBall_euclidean (d : ℕ) (x : Space d) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Space d)).real (Metric.closedBall x r) =
      (volume : Measure (Space d)).real (Metric.closedBall 0 1) * r ^ d := by
  rw [Measure.real_def, Measure.addHaar_closedBall' volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr d), ← Measure.real_def, mul_comm]

private theorem pow_sub_pow_le_of_le {a b R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbR : b ≤ R) (d : ℕ) :
    b ^ d - a ^ d ≤ (d : ℝ) * R ^ (d - 1) * (b - a) := by
  have hb : 0 ≤ b := ha.trans hab
  have haR : a ≤ R := hab.trans hbR
  rw [← geom_sum₂_mul b a d]
  have hsum : (∑ i ∈ Finset.range d, b ^ i * a ^ (d - 1 - i)) ≤ (d : ℝ) * R ^ (d - 1) := by
    calc (∑ i ∈ Finset.range d, b ^ i * a ^ (d - 1 - i))
        ≤ ∑ _ ∈ Finset.range d, R ^ (d - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hid : i ≤ d - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hi)
          calc b ^ i * a ^ (d - 1 - i)
              ≤ R ^ i * R ^ (d - 1 - i) :=
                mul_le_mul (pow_le_pow_left₀ hb hbR i) (pow_le_pow_left₀ ha haR _)
                  (pow_nonneg ha _) (pow_nonneg (ha.trans haR) i)
            _ = R ^ (d - 1) := by rw [← pow_add, Nat.add_sub_of_le hid]
      _ = (d : ℝ) * R ^ (d - 1) := by simp
  exact mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hab)

private theorem abs_pow_sub_pow_le {a b R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haR : a ≤ R)
    (hbR : b ≤ R) (d : ℕ) : |a ^ d - b ^ d| ≤ (d : ℝ) * R ^ (d - 1) * |a - b| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ ha hab d)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact pow_sub_pow_le_of_le ha hab hbR d
  · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb hba d)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact pow_sub_pow_le_of_le hb hba haR d

private lemma tendsto_rankMass_pt {d : ℕ}
    {f_n : ℕ → ProbabilityMeasure (PhaseSpace d)} {f₀ : ProbabilityMeasure (PhaseSpace d)}
    (hf_lim : Tendsto f_n atTop (𝓝 f₀)) {M_ρ : ℝ} (hM : 0 ≤ M_ρ)
    (hρ_n : ∀ n, HasBoundedDensity (spatialMarginal (f_n n : Measure (PhaseSpace d))) M_ρ)
    (x : Space d) (r : ℝ) :
    Tendsto (fun n ↦ rankMass (spatialMarginal (f_n n : Measure (PhaseSpace d))) x r) atTop
      (𝓝 (rankMass (spatialMarginal (f₀ : Measure (PhaseSpace d))) x r)) := by
  set c_d := (volume : Measure (Space d)).real (Metric.closedBall 0 1)
  have hc_nn : 0 ≤ c_d := ENNReal.toReal_nonneg
  rcases lt_or_ge r 0 with hr_neg | hr_nn
  · simp [rankMass_def, Metric.closedBall_eq_empty.mpr hr_neg]
  · have hmarg_lim : Tendsto (fun n ↦ (f_n n).map Prod.fst) atTop (𝓝 (f₀.map Prod.fst)) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hf_lim ⊢; intro g
      let g' : PhaseSpace d →ᵇ ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup (fun p ↦ g p.1)
          (g.continuous.comp continuous_fst) ‖g‖ fun p ↦ g.norm_coe_le_norm p.1
      have heq (μ : ProbabilityMeasure (PhaseSpace d)) :
          ∫ y, g y ∂((μ.map Prod.fst : ProbabilityMeasure (Space d)) : Measure (Space d)) =
            ∫ p, g' p ∂(μ : Measure (PhaseSpace d)) := by
        rw [ProbabilityMeasure.toMeasure_map,
          integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable]; rfl
      simp_rw [heq]; exact hf_lim g'
    rw [Metric.tendsto_atTop]; intro ε hε
    have hupper : ∀ᶠ n in atTop, rankMass (spatialMarginal (f_n n : Measure (PhaseSpace d))) x r <
        rankMass (spatialMarginal (f₀ : Measure (PhaseSpace d))) x r + ε := by
      have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hmarg_lim
        (Metric.isClosed_closedBall (x := x) (ε := r))
      have h_lt : Filter.limsup
          (fun n ↦ ((f_n n).map Prod.fst : Measure (Space d)) (Metric.closedBall x r)) atTop <
          ENNReal.ofReal (rankMass (spatialMarginal (f₀ : Measure (PhaseSpace d))) x r + ε) := by
        refine hlimsup.trans_lt ?_
        rw [ProbabilityMeasure.toMeasure_map, ← spatialMarginal_def,
          ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← rankMass_def]
        exact (ENNReal.ofReal_lt_ofReal_iff
          (by linarith [rankMass_nonneg (spatialMarginal (f₀ : Measure (PhaseSpace d))) x r])).mpr
          (by linarith)
      filter_upwards [Filter.eventually_lt_of_limsup_lt h_lt] with n hn
      rw [ProbabilityMeasure.toMeasure_map, ← spatialMarginal_def] at hn
      exact ENNReal.toReal_lt_of_lt_ofReal hn
    have hcont_pow : Continuous fun δ : ℝ ↦ c_d * M_ρ * ((r + δ) ^ d - r ^ d) := by fun_prop
    obtain ⟨δ₀, hδ₀_pos, hδ₀_bound⟩ := Metric.tendsto_nhds_nhds.mp
      (by simpa using hcont_pow.tendsto 0 :
        Tendsto (fun δ : ℝ ↦ c_d * M_ρ * ((r + δ) ^ d - r ^ d)) (𝓝 0) (𝓝 0))
      (ε / 2) (half_pos hε)
    let δ : ℝ := δ₀ / 2
    have hδ_pos : 0 < δ := half_pos hδ₀_pos
    have hδ_bound : dist (c_d * M_ρ * ((r + δ) ^ d - r ^ d)) 0 < ε / 2 :=
      hδ₀_bound (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact half_lt_self hδ₀_pos)
    have hlower_open : ∀ᶠ n in atTop,
        rankMass (spatialMarginal (f₀ : Measure (PhaseSpace d))) x r - ε / 2 <
          rankMass (spatialMarginal (f_n n : Measure (PhaseSpace d))) x (r + δ) := by
      by_cases hneg : rankMass (spatialMarginal (f₀ : Measure (PhaseSpace d))) x r - ε / 2 < 0
      · exact .of_forall fun n ↦ hneg.trans_le (rankMass_nonneg _ x (r + δ))
      · push Not at hneg
        have hpos_rm : 0 < rankMass (spatialMarginal (f₀ : Measure (PhaseSpace d))) x r := by
          linarith
        have hliminf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hmarg_lim
          (Metric.isOpen_ball (x := x) (ε := r + δ))
        have h_gt : ENNReal.ofReal (rankMass (spatialMarginal (f₀ : Measure (PhaseSpace d))) x r -
            ε / 2) < Filter.liminf (fun n ↦ ((f_n n).map Prod.fst :
              Measure (Space d)) (Metric.ball x (r + δ))) atTop := by
          refine lt_of_lt_of_le ?_ hliminf
          rw [ProbabilityMeasure.toMeasure_map, ← spatialMarginal_def]
          refine lt_of_lt_of_le ?_
            (measure_mono (Metric.closedBall_subset_ball (by linarith : r < r + δ)))
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← rankMass_def]
          exact (ENNReal.ofReal_lt_ofReal_iff hpos_rm).mpr (by linarith)
        filter_upwards [Filter.eventually_lt_of_lt_liminf h_gt] with n hn
        rw [ProbabilityMeasure.toMeasure_map, ← spatialMarginal_def] at hn
        have hle_cb : ((spatialMarginal (f_n n : Measure (PhaseSpace d)))
            (Metric.ball x (r + δ))).toReal ≤
            rankMass (spatialMarginal (f_n n : Measure (PhaseSpace d))) x (r + δ) :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Metric.ball_subset_closedBall)
        linarith [(ENNReal.ofReal_lt_iff_lt_toReal hneg (measure_ne_top _ _)).mp hn]
    refine eventually_atTop.mp ?_
    filter_upwards [hupper, hlower_open] with n hn_up hn_lo
    have hlip_r := abs_rankMass_radius_sub_le (r₁ := r + δ) (r₂ := r)
      (hρ_n n) hM x (by linarith) hr_nn
    rw [abs_of_nonneg (sub_nonneg.mpr (rankMass_mono _ x (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hr_nn (by linarith) d))] at hlip_r
    have hd_lt : c_d * M_ρ * ((r + δ) ^ d - r ^ d) < ε / 2 := by
      have h1 : 0 ≤ c_d * M_ρ * ((r + δ) ^ d - r ^ d) :=
        mul_nonneg (mul_nonneg hc_nn hM)
          (sub_nonneg.mpr (pow_le_pow_left₀ hr_nn (by linarith) d))
      have hδ' := hδ_bound
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h1] at hδ'
      exact hδ'
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Joint continuity of the time-clamped topological communication weight
$(t, x, y) \mapsto K(M(Sf_{\mathrm{clamp}_{[0,T]}(t)}, x, \|x - y\|))$ whenever $t \mapsto f_t$ is
weakly continuous on $[0, T]$ with uniformly bounded spatial density. -/
theorem continuous_commWeight_clamped {d : ℕ} [NeZero d]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {T M_ρ : ℝ} (hT : 0 ≤ T) (hM_ρ : 0 ≤ M_ρ)
    {f : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hρ : ∀ t ∈ Set.Icc 0 T,
      HasBoundedDensity (spatialMarginal
        (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))) M_ρ) :
    Continuous fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      let tc := max 0 (min q.1 T)
      K (rankMass
        (spatialMarginal (f tc : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
        q.2.1 (dist q.2.1 q.2.2)) := by
  set c_d := (volume : Measure (Space d)).real (Metric.closedBall 0 1)
  have hc_nn : 0 ≤ c_d := ENNReal.toReal_nonneg
  let clampT (t : ℝ) : ℝ := max 0 (min t T)
  have hclamp_mem (t : ℝ) : clampT t ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hrm_cont : Continuous fun q : ℝ × (Space d × Space d) ↦
      rankMass (spatialMarginal (f (clampT q.1) : Measure (PhaseSpace d)))
        q.2.1 (dist q.2.1 q.2.2) := by
    rw [continuous_iff_seqContinuous]
    intro u q₀ hu
    have ht_lim : Tendsto (fun n ↦ clampT (u n).1) atTop (𝓝 (clampT q₀.1)) :=
      ((continuous_const.max (continuous_id.min continuous_const)).comp continuous_fst).tendsto q₀
        |>.comp hu
    have hx_lim : Tendsto (fun n ↦ (u n).2.1) atTop (𝓝 q₀.2.1) :=
      (continuous_fst.comp continuous_snd).tendsto q₀ |>.comp hu
    have hy_lim : Tendsto (fun n ↦ (u n).2.2) atTop (𝓝 q₀.2.2) :=
      (continuous_snd.comp continuous_snd).tendsto q₀ |>.comp hu
    have hf_lim : Tendsto (fun n ↦ f (clampT (u n).1)) atTop (𝓝 (f (clampT q₀.1))) :=
      (hf_cont (clampT q₀.1) (hclamp_mem q₀.1)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
          (.of_forall fun n ↦ hclamp_mem (u n).1))
    have hpt := tendsto_rankMass_pt hf_lim hM_ρ (fun n ↦ hρ _ (hclamp_mem (u n).1))
      q₀.2.1 (dist q₀.2.1 q₀.2.2)
    set R_loc : ℝ := ‖q₀.2.1‖ + ‖q₀.2.2‖ + 2
    have hR_loc : 0 ≤ R_loc := by positivity
    have hx0_cb : q₀.2.1 ∈ Metric.closedBall 0 R_loc := by
      rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [R_loc]; linarith [norm_nonneg q₀.2.2]
    have hx_ev : ∀ᶠ n in atTop, (u n).2.1 ∈ Metric.closedBall 0 R_loc := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx_lim 1 zero_lt_one
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hd := hN n hn; rw [Metric.mem_closedBall, dist_zero_right]; rw [dist_eq_norm] at hd
      dsimp only [R_loc]; linarith [norm_le_norm_add_norm_sub' (u n).2.1 q₀.2.1, norm_nonneg q₀.2.2]
    have hy_ev : ∀ᶠ n in atTop, (u n).2.2 ∈ Metric.closedBall 0 R_loc := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy_lim 1 zero_lt_one
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hd := hN n hn; rw [Metric.mem_closedBall, dist_zero_right]; rw [dist_eq_norm] at hd
      dsimp only [R_loc]; linarith [norm_le_norm_add_norm_sub' (u n).2.2 q₀.2.2, norm_nonneg q₀.2.1]
    have herr1 : Tendsto (fun n ↦
        2 * (d : ℝ) * c_d * M_ρ * (R_loc + R_loc) ^ (d - 1) * dist (u n).2.1 q₀.2.1)
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_iff_dist_tendsto_zero.mp hx_lim)
    have herr2 : Tendsto (fun n ↦
        c_d * M_ρ * |(dist q₀.2.1 (u n).2.2) ^ d - (dist q₀.2.1 q₀.2.2) ^ d|) atTop (𝓝 0) := by
      have hc : Continuous fun y : Space d ↦
          c_d * M_ρ * |(dist q₀.2.1 y) ^ d - (dist q₀.2.1 q₀.2.2) ^ d| :=
        continuous_const.mul (continuous_abs.comp
          (((continuous_const.dist continuous_id).pow d).sub continuous_const))
      have hc0 : c_d * M_ρ * |(dist q₀.2.1 q₀.2.2) ^ d - (dist q₀.2.1 q₀.2.2) ^ d| = 0 := by simp
      rw [← hc0]
      exact (hc.tendsto q₀.2.2).comp hy_lim
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hx_ev.and hy_ev)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hpt (ε / 3) (by linarith)
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp herr1 (ε / 3) (by linarith)
    obtain ⟨N₄, hN₄⟩ := Metric.tendsto_atTop.mp herr2 (ε / 3) (by linarith)
    refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
    have hn2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
    have hn3 : N₃ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hn4 : N₄ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hb1 := abs_rankMass_dist_sub_le (hρ _ (hclamp_mem (u n).1)) hM_ρ hR_loc hR_loc
      (hN₁ n hn1).1 hx0_cb (hN₁ n hn1).2
    have hb2 := abs_rankMass_radius_sub_le (hρ _ (hclamp_mem (u n).1)) hM_ρ q₀.2.1
      (dist_nonneg (x := q₀.2.1) (y := (u n).2.2)) (dist_nonneg (x := q₀.2.1) (y := q₀.2.2))
    have he1 : 2 * (d : ℝ) * c_d * M_ρ * (R_loc + R_loc) ^ (d - 1) * dist (u n).2.1 q₀.2.1 <
        ε / 3 := by
      have he1_nn : 0 ≤
          2 * (d : ℝ) * c_d * M_ρ * (R_loc + R_loc) ^ (d - 1) * dist (u n).2.1 q₀.2.1 := by
        positivity
      have h := hN₃ n hn3
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg he1_nn] at h
    have he2 : c_d * M_ρ * |(dist q₀.2.1 (u n).2.2) ^ d - (dist q₀.2.1 q₀.2.2) ^ d| < ε / 3 := by
      have he2_nn : 0 ≤
          c_d * M_ρ * |(dist q₀.2.1 (u n).2.2) ^ d - (dist q₀.2.1 q₀.2.2) ^ d| := by positivity
      have h := hN₄ n hn4
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg he2_nn] at h
    have he3 := hN₂ n hn2; rw [Real.dist_eq] at he3 ⊢
    calc |rankMass (spatialMarginal (f (clampT (u n).1) : Measure (PhaseSpace d)))
            (u n).2.1 (dist (u n).2.1 (u n).2.2) -
          rankMass (spatialMarginal (f (clampT q₀.1) : Measure (PhaseSpace d)))
            q₀.2.1 (dist q₀.2.1 q₀.2.2)|
        ≤ |rankMass (spatialMarginal (f (clampT (u n).1) : Measure (PhaseSpace d)))
              (u n).2.1 (dist (u n).2.1 (u n).2.2) -
            rankMass (spatialMarginal (f (clampT (u n).1) : Measure (PhaseSpace d)))
              q₀.2.1 (dist q₀.2.1 (u n).2.2)| +
          (|rankMass (spatialMarginal (f (clampT (u n).1) : Measure (PhaseSpace d)))
              q₀.2.1 (dist q₀.2.1 (u n).2.2) -
            rankMass (spatialMarginal (f (clampT (u n).1) : Measure (PhaseSpace d)))
              q₀.2.1 (dist q₀.2.1 q₀.2.2)| +
          |rankMass (spatialMarginal (f (clampT (u n).1) : Measure (PhaseSpace d)))
              q₀.2.1 (dist q₀.2.1 q₀.2.2) -
            rankMass (spatialMarginal (f (clampT q₀.1) : Measure (PhaseSpace d)))
              q₀.2.1 (dist q₀.2.1 q₀.2.2)|) :=
          (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_le _ _ _))
      _ < ε / 3 + (ε / 3 + ε / 3) :=
          add_lt_add (hb1.trans_lt he1) (add_lt_add (hb2.trans_lt he2) he3)
      _ = ε := by ring
  exact hK.2.2.1.continuousOn.comp_continuous hrm_cont fun q ↦
    rankMass_mem_Icc _ q.2.1 (dist q.2.1 q.2.2)

private theorem norm_le_max_of_hasDerivAt_norm_sq_nonpos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {V : ℝ → E} {V' : ℝ → E} {T B : ℝ} (hB : 0 ≤ B)
    (hV_cont : ContinuousOn V (Set.Icc 0 T))
    (hV_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt V (V' t) t)
    (h_diss : ∀ t ∈ Set.Ioo 0 T, B < ‖V t‖ → inner ℝ (V t) (V' t) ≤ 0) :
    ∀ t ∈ Set.Icc 0 T, ‖V t‖ ≤ max ‖V 0‖ B := by
  set M : ℝ := max ‖V 0‖ B; have hM : 0 ≤ M := le_max_of_le_right hB
  intro t ht; by_contra hlt; push Not at hlt
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 ↦ by
    subst h0; exact (le_max_left ‖V 0‖ B).not_gt hlt
  set φ : ℝ → ℝ := fun s ↦ ‖V s‖ ^ 2
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) := (continuous_norm.comp_continuousOn hV_cont).pow 2
  set S : Set ℝ := {s ∈ Set.Icc 0 t | φ s ≤ M ^ 2}
  have hS_ne : S.Nonempty :=
    ⟨0, ⟨le_rfl, ht.1⟩, pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  set s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S :=
    ((hφ_cont.mono (Set.Icc_subset_Icc le_rfl ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic).csSup_mem hS_ne hS_bdd
  have hlt2 : M ^ 2 < φ t := pow_lt_pow_left₀ hlt hM (by norm_num)
  have hs₀_lt_t : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by linarith [heq ▸ hs₀_mem.2]
  have hgt_on : ∀ u ∈ Set.Ioc s₀ t, M ^ 2 < φ u := fun u hu ↦ by
    by_contra hle; push Not at hle
    exact hu.1.not_ge (le_csSup hS_bdd ⟨⟨hs₀_mem.1.1.trans hu.1.le, hu.2⟩, hle⟩)
  have hφ_s₀ : φ s₀ = M ^ 2 := by
    refine le_antisymm hs₀_mem.2 ?_
    have hne : (𝓝[Set.Ioc s₀ t] s₀).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hs₀_lt_t]; infer_instance
    have hlim := (hφ_cont s₀ ⟨hs₀_mem.1.1, hs₀_mem.1.2.trans ht.2⟩).mono_left
      (nhdsWithin_mono s₀ fun u (hu : u ∈ Set.Ioc s₀ t) ↦
        ⟨hs₀_mem.1.1.trans hu.1.le, hu.2.trans ht.2⟩)
    exact ge_of_tendsto hlim
      (eventually_nhdsWithin_iff.mpr (.of_forall fun u hu ↦ (hgt_on u hu).le))
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ (fun s ↦ 2 * inner ℝ (V s) (V' s))
    hs₀_lt_t (hφ_cont.mono (Set.Icc_subset_Icc hs₀_mem.1.1 ht.2))
    fun u hu ↦ (hV_deriv u ⟨hs₀_mem.1.1.trans_lt hu.1, hu.2.trans_le ht.2⟩).norm_sq
  have hVc_gt : B < ‖V c‖ := (le_max_right ‖V 0‖ B).trans_lt
    (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (hgt_on c ⟨hc_mem.1, hc_mem.2.le⟩))
  have hd_le : 2 * inner ℝ (V c) (V' c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos zero_le_two
    (h_diss c ⟨hs₀_mem.1.1.trans_lt hc_mem.1, hc_mem.2.trans_le ht.2⟩ hVc_gt)
  have hpos_slope : 0 < (φ t - φ s₀) / (t - s₀) := div_pos (by linarith) (sub_pos.mpr hs₀_lt_t)
  linarith

private theorem norm_sub_le_integral_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {X V : ℝ → E} {T B : ℝ}
    (hX_cont : ContinuousOn X (Set.Icc 0 T)) (hV_cont : ContinuousOn V (Set.Icc 0 T))
    (hX_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt X (V t) t)
    (hV_bound : ∀ t ∈ Set.Icc 0 T, ‖V t‖ ≤ B) :
    ∀ t ∈ Set.Icc 0 T, ‖X t‖ ≤ ‖X 0‖ + t * B := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · have hint_V : IntervalIntegrable V volume 0 t :=
      (hV_cont.mono (Set.Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    have hX_eq : X t - X 0 = ∫ s in (0 : ℝ)..t, V s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht_pos
        (fun s hs ↦ hX_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩) hint_V
        ((hX_cont 0 ⟨le_rfl, ht_pos.le.trans ht.2⟩).mono_left
          (nhdsWithin_le_of_mem (by
            filter_upwards [Ioo_mem_nhdsGT ht_pos] with s hs
            exact ⟨hs.1.le, hs.2.le.trans ht.2⟩)))
        ((hX_cont t ht).mono_left
          (nhdsWithin_le_of_mem (by
            filter_upwards [Ioo_mem_nhdsLT ht_pos] with s hs
            exact ⟨hs.1.le, hs.2.le.trans ht.2⟩)))).symm
    have hnorm_diff : ‖X t - X 0‖ ≤ t * B := by
      rw [hX_eq]
      have hb : ∀ s ∈ Set.uIoc 0 t, ‖V s‖ ≤ B := fun s hs ↦ by
        rw [Set.uIoc_of_le ht.1] at hs; exact hV_bound s ⟨hs.1.le, hs.2.trans ht.2⟩
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
      rw [sub_zero, abs_of_nonneg ht.1, mul_comm]
    linarith [norm_le_norm_add_norm_sub' (X t) (X 0)]

/-- **A priori phase-space bounds** for any solution `(Xf, Vf)` of the intermediate particle system
`\eqref{eq:flussoeffe}` (`main.tex:1120-1134`): $\|X^f_i(t)\| \le R_x + t R_v$ and
$\|V^f_i(t)\| \le R_v$ for all $t \in [0, T]$. -/
theorem norm_intermediateAgentSol_le {N d : ℕ} [NeZero N]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {f : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {T : ℝ} {Rx Rv : ℝ} (hRv : 0 ≤ Rv)
    {X₀ V₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    (hX₀ : ∀ i, ‖X₀ i‖ ≤ Rx) (hV₀ : ∀ i, ‖V₀ i‖ ≤ Rv)
    {Xf Vf : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hsol : IsIntermediateAgentSol K f T X₀ V₀ Xf Vf) :
    ∀ t ∈ Set.Icc 0 T, ∀ i, ‖Xf t i‖ ≤ Rx + t * Rv ∧ ‖Vf t i‖ ≤ Rv := by
  have hV_Ioo : ∀ t ∈ Ioo 0 T, ∀ i : Fin N, ‖Vf t i‖ ≤ Rv := by
    intro t ht i
    by_contra hgt; push Not at hgt
    let δ : ℝ := (‖Vf t i‖ ^ 2 - Rv ^ 2) / (2 * t)
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr (by nlinarith)) (by linarith [ht.1])
    let g : ℝ → ℝ := fun s ↦ (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖Vf s j‖ ^ 2) - δ * s
    have hg_cont : ContinuousOn g (Icc 0 t) := by
      refine ContinuousOn.sub ?_ (continuous_const.mul continuous_id).continuousOn
      have hcont_j (j : Fin N) : ContinuousOn (fun s ↦ ‖Vf s j‖ ^ 2) (Icc 0 t) :=
        ((hsol.2.2.1 j).2.mono (Icc_subset_Icc_right ht.2.le)).norm.pow 2
      have hgen : ∀ S : Finset (Fin N), ∀ hS : S.Nonempty,
          ContinuousOn (fun s ↦ S.sup' hS fun j ↦ ‖Vf s j‖ ^ 2) (Icc 0 t) := by
        intro S; induction S using Finset.cons_induction_on with
        | empty => rintro ⟨_, h⟩; exact absurd h (Finset.notMem_empty _)
        | cons a S ha ih =>
            intro hS
            rcases S.eq_empty_or_nonempty with rfl | hSne
            · simpa using hcont_j a
            · have heq : (fun s ↦ (Finset.cons a S ha).sup' hS fun j ↦ ‖Vf s j‖ ^ 2) =
                  fun s ↦ ‖Vf s a‖ ^ 2 ⊔ S.sup' hSne fun j ↦ ‖Vf s j‖ ^ 2 :=
                funext fun _ ↦ Finset.sup'_cons hSne _
              rw [heq]; exact ContinuousOn.sup (hcont_j a) (ih hSne)
      exact hgen Finset.univ Finset.univ_nonempty
    obtain ⟨t_star, ht_star_mem, ht_star_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, ht.1.le⟩⟩ hg_cont
    have hgt_t : Rv ^ 2 < g t := by
      have hle_sup : ‖Vf t i‖ ^ 2 ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖Vf t j‖ ^ 2 :=
        Finset.le_sup' (fun j ↦ ‖Vf t j‖ ^ 2) (Finset.mem_univ i)
      dsimp only [g, δ]
      have ht_ne : t ≠ 0 := ht.1.ne'
      have hcalc : ‖Vf t i‖ ^ 2 - (‖Vf t i‖ ^ 2 - Rv ^ 2) / (2 * t) * t =
          (‖Vf t i‖ ^ 2 + Rv ^ 2) / 2 := by field_simp [ht_ne]; ring
      linarith [show Rv ^ 2 < (‖Vf t i‖ ^ 2 + Rv ^ 2) / 2 by nlinarith]
    have hg0 : g 0 ≤ Rv ^ 2 := by
      dsimp only [g]; rw [mul_zero, sub_zero, Finset.sup'_le_iff]
      intro j _; rw [hsol.2.1]; nlinarith [hV₀ j, norm_nonneg (V₀ j)]
    have ht_star_ne0 : t_star ≠ 0 := fun h0_eq ↦ by
      have hle : g t ≤ g t_star := ht_star_max ⟨ht.1.le, le_rfl⟩
      rw [h0_eq] at hle; linarith
    have ht_star_Ioo : t_star ∈ Ioo 0 T :=
      ⟨lt_of_le_of_ne ht_star_mem.1 (Ne.symm ht_star_ne0), lt_of_le_of_lt ht_star_mem.2 ht.2⟩
    obtain ⟨i_star, _, hi_star_eq⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ ‖Vf t_star j‖ ^ 2)
    have hmax_vel (j : Fin N) : ‖Vf t_star j‖ ≤ ‖Vf t_star i_star‖ := by
      have hsq : ‖Vf t_star j‖ ^ 2 ≤ ‖Vf t_star i_star‖ ^ 2 := by
        rw [← hi_star_eq]; exact Finset.le_sup' (fun k ↦ ‖Vf t_star k‖ ^ 2) (Finset.mem_univ j)
      nlinarith [norm_nonneg (Vf t_star j), norm_nonneg (Vf t_star i_star)]
    have hd_sq := ((hsol.2.2.2 i_star t_star ht_star_Ioo).2).norm_sq
    let F_star := topCuckerSmaleField K
      (spatialMarginal (f t_star : Measure (PhaseSpace d)))
      (TauCeti.Probability.empiricalMeasureOfFintype (fun k ↦ (Xf t_star k, Vf t_star k)))
      (Xf t_star i_star) (Vf t_star i_star)
    have hF_eq : F_star = (N : ℝ)⁻¹ • ∑ j : Fin N,
        K (rankMass (spatialMarginal (f t_star : Measure (PhaseSpace d)))
          (Xf t_star i_star) (dist (Xf t_star i_star) (Xf t_star j))) •
          (Vf t_star j - Vf t_star i_star) := by
      dsimp only [F_star]
      rw [topCuckerSmaleField_def, ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
        TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
        TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
      simp [Fintype.card_fin]
    have hd_nonpos : 2 * inner ℝ (Vf t_star i_star) F_star ≤ 0 := by
      rw [hF_eq, inner_smul_right, inner_sum]
      refine mul_nonpos_of_nonneg_of_nonpos zero_le_two
        (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg N))
          (Finset.sum_nonpos fun j _ ↦ ?_))
      rw [inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
      have hm := rankMass_mem_Icc (spatialMarginal (f t_star : Measure (PhaseSpace d)))
        (Xf t_star i_star) (dist (Xf t_star i_star) (Xf t_star j))
      have hcs : inner ℝ (Vf t_star i_star) (Vf t_star j) ≤ ‖Vf t_star i_star‖ ^ 2 := by
        rw [sq]
        exact (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hmax_vel j) (norm_nonneg _))
      exact mul_nonpos_of_nonneg_of_nonpos (hK.nonneg hm) (sub_nonpos.mpr hcs)
    have hleft := hd_sq.hasDerivWithinAt (s := Iic t_star)
    rw [hasDerivWithinAt_iff_tendsto_slope, Set.Iic_sdiff_right] at hleft
    have hnhds : Ioo 0 t_star ∈ 𝓝[<] t_star := Ioo_mem_nhdsLT ht_star_Ioo.1
    have hne_lt : (𝓝[<] t_star).NeBot := nhdsWithin_Iio_neBot le_rfl
    have hlim_ge : δ ≤ 2 * inner ℝ (Vf t_star i_star) F_star := by
      refine ge_of_tendsto hleft ?_
      filter_upwards [hnhds] with s hs
      have hgs : g s ≤ g t_star := ht_star_max ⟨hs.1.le, hs.2.le.trans ht_star_mem.2⟩
      have hsup_s : ‖Vf s i_star‖ ^ 2 ≤
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖Vf s j‖ ^ 2 :=
        Finset.le_sup' (fun j ↦ ‖Vf s j‖ ^ 2) (Finset.mem_univ i_star)
      have hdiff : ‖Vf s i_star‖ ^ 2 - ‖Vf t_star i_star‖ ^ 2 ≤ δ * (s - t_star) := by
        dsimp only [g] at hgs; rw [hi_star_eq] at hgs; linarith
      rw [slope_def_field, le_div_iff_of_neg (sub_neg.mpr hs.2)]; linarith
    linarith
  have hV_Icc : ∀ t ∈ Icc 0 T, ∀ i : Fin N, ‖Vf t i‖ ≤ Rv := fun t ht i ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [hsol.2.1]; exact hV₀ i
    · rcases eq_or_lt_of_le ht.2 with rfl | htT
      · have hcont : ContinuousWithinAt (fun s ↦ ‖Vf s i‖) (Ioo 0 t) t :=
          (hsol.2.2.1 i).2.norm.continuousWithinAt ⟨ht0.le, le_rfl⟩ |>.mono Ioo_subset_Icc_self
        have hne_ioo : (𝓝[Ioo 0 t] t).NeBot := by
          rw [nhdsWithin_Ioo_eq_nhdsLT ht0]; exact nhdsWithin_Iio_neBot le_rfl
        exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ hV_Ioo s hs i)
      · exact hV_Ioo t ⟨ht0, htT⟩ i
  intro t ht i
  have hX := norm_sub_le_integral_of_hasDerivAt (hsol.2.2.1 i).1 (hsol.2.2.1 i).2
    (fun s hs ↦ (hsol.2.2.2 i s hs).1) (fun s hs ↦ hV_Icc s hs i) t ht
  rw [hsol.1] at hX
  exact ⟨hX.trans (add_le_add (hX₀ i) le_rfl), hV_Icc t ht i⟩

/-- **Global existence, uniqueness, and phase-space support bounds** for the intermediate
`N`-particle system `\eqref{eq:flussoeffe}` (`main.tex:1120-1134`). -/
theorem exists_unique_intermediateAgentSol {N d : ℕ} [NeZero N] [NeZero d]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {f : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {T M_f Rx Rv : ℝ} (hT : 0 < T) (hMf : 0 ≤ M_f) (hRx : 0 ≤ Rx) (hRv : 0 ≤ Rv)
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hf_dens : ∀ t ∈ Set.Icc 0 T,
      HasBoundedDensity (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) M_f)
    (hf_supp : ∀ t ∈ Set.Icc 0 T,
      (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall 0 (Rx + t * Rv) ×ˢ Metric.closedBall 0 Rv)ᶜ = 0)
    {X₀ V₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    (hX₀ : ∀ i, ‖X₀ i‖ ≤ Rx) (hV₀ : ∀ i, ‖V₀ i‖ ≤ Rv) :
    ∃ Xf Vf : ℝ → Fin N → EuclideanSpace ℝ (Fin d),
      IsIntermediateAgentSol K f T X₀ V₀ Xf Vf ∧
      (∀ t ∈ Set.Icc 0 T, ∀ i, ‖Xf t i‖ ≤ Rx + t * Rv ∧ ‖Vf t i‖ ≤ Rv) ∧
      ∀ Xf' Vf', IsIntermediateAgentSol K f T X₀ V₀ Xf' Vf' →
        ∀ t ∈ Set.Icc 0 T, Xf' t = Xf t ∧ Vf' t = Vf t := by
  set RxT : ℝ := Rx + T * Rv; have hRxT : 0 ≤ RxT := by positivity
  set c_d := (volume : Measure (Space d)).real (Metric.closedBall 0 1)
  have hc_nn : 0 ≤ c_d := ENNReal.toReal_nonneg
  set M_ρ : ℝ := M_f * c_d * Rv ^ d; have hM_ρ : 0 ≤ M_ρ := by positivity
  have hρ_bound (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasBoundedDensity (spatialMarginal (f t : Measure (PhaseSpace d))) M_ρ := by
    have hsupp_v : (f t : Measure (PhaseSpace d)) (Set.univ ×ˢ Metric.closedBall 0 Rv)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (prod_mono_left (subset_univ _))) (hf_supp t ht)
    have h1 := hasBoundedDensity_spatialMarginal hsupp_v (hf_dens t ht)
    rwa [volume_real_closedBall_euclidean d 0 hRv, ← mul_assoc] at h1
  let clampT (t : ℝ) : ℝ := max 0 (min t T)
  have hclamp_mem (t : ℝ) : clampT t ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  have hclamp_eq {t : ℝ} (ht : t ∈ Icc 0 T) : clampT t = t := by
    simp [clampT, min_eq_left ht.2, max_eq_right ht.1]
  have hw_cont := continuous_commWeight_clamped hK hT.le hM_ρ hf_cont hρ_bound
  let W_inter (t : ℝ) (Z : AgentState N d) : AgentState N d :=
    (Z.2, fun i ↦ (N : ℝ)⁻¹ • ∑ j : Fin N,
      K (rankMass (spatialMarginal (f (clampT t) : Measure (PhaseSpace d)))
        (radialProj RxT (Z.1 i)) (dist (radialProj RxT (Z.1 i)) (radialProj RxT (Z.1 j)))) •
        (radialProj Rv (Z.2 j) - radialProj Rv (Z.2 i)))
  have hW_cont : Continuous (uncurry W_inter) := by
    have hfst : Continuous fun p : ℝ × AgentState N d ↦ p.2.2 := continuous_snd.comp continuous_snd
    have hterm_cont (i j : Fin N) : Continuous fun p : ℝ × AgentState N d ↦
        K (rankMass (spatialMarginal (f (clampT p.1) : Measure (PhaseSpace d)))
          (radialProj RxT (p.2.1 i))
          (dist (radialProj RxT (p.2.1 i)) (radialProj RxT (p.2.1 j)))) •
          (radialProj Rv (p.2.2 j) - radialProj Rv (p.2.2 i)) := by
      have hxi : Continuous fun p : ℝ × AgentState N d ↦ radialProj RxT (p.2.1 i) :=
        (lipschitzWith_radialProj hRxT).continuous.comp
          ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
      have hxj : Continuous fun p : ℝ × AgentState N d ↦ radialProj RxT (p.2.1 j) :=
        (lipschitzWith_radialProj hRxT).continuous.comp
          ((continuous_apply j).comp (continuous_fst.comp continuous_snd))
      have hvi : Continuous fun p : ℝ × AgentState N d ↦ radialProj Rv (p.2.2 i) :=
        (lipschitzWith_radialProj hRv).continuous.comp
          ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
      have hvj : Continuous fun p : ℝ × AgentState N d ↦ radialProj Rv (p.2.2 j) :=
        (lipschitzWith_radialProj hRv).continuous.comp
          ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
      exact (hw_cont.comp (continuous_fst.prodMk (hxi.prodMk hxj))).smul (hvj.sub hvi)
    have hsum_cont (i : Fin N) : ∀ S : Finset (Fin N), Continuous fun p : ℝ × AgentState N d ↦
        ∑ j ∈ S,
          K (rankMass (spatialMarginal (f (clampT p.1) : Measure (PhaseSpace d)))
            (radialProj RxT (p.2.1 i))
            (dist (radialProj RxT (p.2.1 i)) (radialProj RxT (p.2.1 j)))) •
            (radialProj Rv (p.2.2 j) - radialProj Rv (p.2.2 i)) := by
      classical
      intro S; induction S using Finset.cons_induction_on with
      | empty => simpa using continuous_const
      | cons a S ha ih =>
          simp_rw [Finset.sum_cons]
          exact (hterm_cont i a).add ih
    exact hfst.prodMk (continuous_pi fun i ↦
      (continuous_const (y := (N : ℝ)⁻¹)).smul (hsum_cont i Finset.univ))
  set L_rm : ℝ := 3 * (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1)
  have hL_rm_nn : 0 ≤ L_rm := by dsimp only [L_rm]; positivity
  set L_W : ℝ≥0 := ⟨max 1 ((L_K : ℝ) * L_rm * (2 * Rv) + 2 * K 0),
    le_max_of_le_left zero_le_one⟩
  have hW_lip (t : ℝ) : LipschitzWith L_W (W_inter t) := by
    refine LipschitzWith.of_dist_le_mul fun Z₁ Z₂ ↦ ?_
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · calc dist Z₁.2 Z₂.2 ≤ 1 * dist Z₁ Z₂ := by rw [one_mul]; exact le_max_right _ _
        _ ≤ (L_W : ℝ) * dist Z₁ Z₂ := by
            gcongr; exact le_max_left 1 _
    · rw [dist_pi_le_iff (mul_nonneg L_W.coe_nonneg dist_nonneg)]
      intro i
      rw [dist_eq_norm]
      dsimp only [W_inter]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)),
        ← Finset.sum_sub_distrib]
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
      have hterm (j : Fin N) :
          ‖K (rankMass (spatialMarginal (f (clampT t) : Measure (PhaseSpace d)))
              (radialProj RxT (Z₁.1 i))
              (dist (radialProj RxT (Z₁.1 i)) (radialProj RxT (Z₁.1 j)))) •
              (radialProj Rv (Z₁.2 j) - radialProj Rv (Z₁.2 i)) -
            K (rankMass (spatialMarginal (f (clampT t) : Measure (PhaseSpace d)))
              (radialProj RxT (Z₂.1 i))
              (dist (radialProj RxT (Z₂.1 i)) (radialProj RxT (Z₂.1 j)))) •
              (radialProj Rv (Z₂.2 j) - radialProj Rv (Z₂.2 i))‖ ≤
            ((L_K : ℝ) * L_rm * (2 * Rv) + 2 * K 0) * dist Z₁ Z₂ := by
        set ρ := spatialMarginal (f (clampT t) : Measure (PhaseSpace d))
        have hρ_t := hρ_bound (clampT t) (hclamp_mem t)
        set x₁ := radialProj RxT (Z₁.1 i); set y₁ := radialProj RxT (Z₁.1 j)
        set x₂ := radialProj RxT (Z₂.1 i); set y₂ := radialProj RxT (Z₂.1 j)
        set u₁ := radialProj Rv (Z₁.2 j) - radialProj Rv (Z₁.2 i)
        set u₂ := radialProj Rv (Z₂.2 j) - radialProj Rv (Z₂.2 i)
        have hx₁ : x₁ ∈ Metric.closedBall 0 RxT := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialProj_le hRxT _
        have hx₂ : x₂ ∈ Metric.closedBall 0 RxT := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialProj_le hRxT _
        have hy₁ : y₁ ∈ Metric.closedBall 0 RxT := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialProj_le hRxT _
        have hy₂ : y₂ ∈ Metric.closedBall 0 RxT := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialProj_le hRxT _
        have hdx : dist x₁ x₂ ≤ dist Z₁ Z₂ := by
          have h1 := (lipschitzWith_radialProj hRxT).dist_le_mul (Z₁.1 i) (Z₂.1 i)
          rw [NNReal.coe_one, one_mul] at h1
          exact h1.trans ((dist_le_pi_dist Z₁.1 Z₂.1 i).trans (le_max_left _ _))
        have hdy : dist y₁ y₂ ≤ dist Z₁ Z₂ := by
          have h1 := (lipschitzWith_radialProj hRxT).dist_le_mul (Z₁.1 j) (Z₂.1 j)
          rw [NNReal.coe_one, one_mul] at h1
          exact h1.trans ((dist_le_pi_dist Z₁.1 Z₂.1 j).trans (le_max_left _ _))
        have hrm1 := abs_rankMass_dist_sub_le hρ_t hM_ρ hRxT hRxT hx₁ hx₂ hy₁
        have hrm2 : |rankMass ρ x₂ (dist x₂ y₁) - rankMass ρ x₂ (dist x₂ y₂)| ≤
            (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) * dist y₁ y₂ := by
          have hr1 : dist x₂ y₁ ≤ 2 * RxT := (dist_le_norm_add_norm x₂ y₁).trans
            (by linarith [norm_radialProj_le hRxT (Z₂.1 i), norm_radialProj_le hRxT (Z₁.1 j)])
          have hr2 : dist x₂ y₂ ≤ 2 * RxT := (dist_le_norm_add_norm x₂ y₂).trans
            (by linarith [norm_radialProj_le hRxT (Z₂.1 i), norm_radialProj_le hRxT (Z₂.1 j)])
          calc |rankMass ρ x₂ (dist x₂ y₁) - rankMass ρ x₂ (dist x₂ y₂)|
              ≤ c_d * M_ρ * |(dist x₂ y₁) ^ d - (dist x₂ y₂) ^ d| :=
                abs_rankMass_radius_sub_le hρ_t hM_ρ x₂ dist_nonneg dist_nonneg
            _ ≤ c_d * M_ρ * ((d : ℝ) * (2 * RxT) ^ (d - 1) * |dist x₂ y₁ - dist x₂ y₂|) := by
                gcongr; exact abs_pow_sub_pow_le dist_nonneg dist_nonneg hr1 hr2 d
            _ ≤ c_d * M_ρ * ((d : ℝ) * (2 * RxT) ^ (d - 1) * dist y₁ y₂) := by
                gcongr; rw [dist_comm x₂ y₁, dist_comm x₂ y₂]; exact abs_dist_sub_le y₁ y₂ x₂
            _ = (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) * dist y₁ y₂ := by ring
        have hrm_tot : |rankMass ρ x₁ (dist x₁ y₁) - rankMass ρ x₂ (dist x₂ y₂)| ≤
            L_rm * dist Z₁ Z₂ := by
          have h2eq : RxT + RxT = 2 * RxT := by ring
          rw [h2eq] at hrm1
          calc |rankMass ρ x₁ (dist x₁ y₁) - rankMass ρ x₂ (dist x₂ y₂)|
              ≤ |rankMass ρ x₁ (dist x₁ y₁) - rankMass ρ x₂ (dist x₂ y₁)| +
                |rankMass ρ x₂ (dist x₂ y₁) - rankMass ρ x₂ (dist x₂ y₂)| := abs_sub_le _ _ _
            _ ≤ 2 * (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) * dist Z₁ Z₂ +
                (d : ℝ) * c_d * M_ρ * (2 * RxT) ^ (d - 1) * dist Z₁ Z₂ :=
                add_le_add (hrm1.trans (by gcongr)) (hrm2.trans (by gcongr))
            _ = L_rm * dist Z₁ Z₂ := by dsimp only [L_rm]; ring
        have hm1 := rankMass_mem_Icc ρ x₁ (dist x₁ y₁)
        have hm2 := rankMass_mem_Icc ρ x₂ (dist x₂ y₂)
        have hK_diff : |K (rankMass ρ x₁ (dist x₁ y₁)) - K (rankMass ρ x₂ (dist x₂ y₂))| ≤
            (L_K : ℝ) * (L_rm * dist Z₁ Z₂) := by
          rw [← Real.dist_eq]
          exact (hK.2.2.1.dist_le_mul _ hm1 _ hm2).trans
            (mul_le_mul_of_nonneg_left (Real.dist_eq _ _ ▸ hrm_tot) L_K.coe_nonneg)
        have hu1_norm : ‖u₁‖ ≤ 2 * Rv :=
          (norm_sub_le _ _).trans
            (by linarith [norm_radialProj_le hRv (Z₁.2 j), norm_radialProj_le hRv (Z₁.2 i)])
        have hu_diff : ‖u₁ - u₂‖ ≤ 2 * dist Z₁ Z₂ := by
          rw [show u₁ - u₂ = (radialProj Rv (Z₁.2 j) - radialProj Rv (Z₂.2 j)) -
            (radialProj Rv (Z₁.2 i) - radialProj Rv (Z₂.2 i)) by dsimp only [u₁, u₂]; abel]
          have hj : ‖radialProj Rv (Z₁.2 j) - radialProj Rv (Z₂.2 j)‖ ≤ dist Z₁ Z₂ := by
            have h1 := (lipschitzWith_radialProj hRv).dist_le_mul (Z₁.2 j) (Z₂.2 j)
            rw [NNReal.coe_one, one_mul, dist_eq_norm] at h1
            exact h1.trans ((dist_le_pi_dist Z₁.2 Z₂.2 j).trans (le_max_right _ _))
          have hi : ‖radialProj Rv (Z₁.2 i) - radialProj Rv (Z₂.2 i)‖ ≤ dist Z₁ Z₂ := by
            have h1 := (lipschitzWith_radialProj hRv).dist_le_mul (Z₁.2 i) (Z₂.2 i)
            rw [NNReal.coe_one, one_mul, dist_eq_norm] at h1
            exact h1.trans ((dist_le_pi_dist Z₁.2 Z₂.2 i).trans (le_max_right _ _))
          exact (norm_sub_le _ _).trans (by linarith)
        have hsplit_smul (a b : ℝ) (v w : Space d) :
            a • v - b • w = (a - b) • v + b • (v - w) := by rw [sub_smul, smul_sub]; abel
        rw [hsplit_smul]
        calc ‖(K (rankMass ρ x₁ (dist x₁ y₁)) - K (rankMass ρ x₂ (dist x₂ y₂))) • u₁ +
                K (rankMass ρ x₂ (dist x₂ y₂)) • (u₁ - u₂)‖
            ≤ |K (rankMass ρ x₁ (dist x₁ y₁)) - K (rankMass ρ x₂ (dist x₂ y₂))| * ‖u₁‖ +
                |K (rankMass ρ x₂ (dist x₂ y₂))| * ‖u₁ - u₂‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ ((L_K : ℝ) * (L_rm * dist Z₁ Z₂)) * (2 * Rv) + K 0 * (2 * dist Z₁ Z₂) := by
              refine add_le_add (mul_le_mul hK_diff hu1_norm (norm_nonneg _) (by positivity)) ?_
              rw [abs_of_nonneg (hK.nonneg hm2)]
              exact mul_le_mul (hK.le_zero hm2) hu_diff (norm_nonneg _)
                (hK.nonneg ⟨le_rfl, zero_le_one⟩)
          _ = ((L_K : ℝ) * L_rm * (2 * Rv) + 2 * K 0) * dist Z₁ Z₂ := by ring
      calc (N : ℝ)⁻¹ * ‖∑ j : Fin N, _‖
          ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖_‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
        _ ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, (((L_K : ℝ) * L_rm * (2 * Rv) + 2 * K 0) * dist Z₁ Z₂) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j)
              (inv_nonneg.mpr hN_pos.le)
        _ = ((L_K : ℝ) * L_rm * (2 * Rv) + 2 * K 0) * dist Z₁ Z₂ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hN_pos.ne']
        _ ≤ (L_W : ℝ) * dist Z₁ Z₂ := by
            gcongr; exact le_max_right 1 _
  have hW_bound : ∃ M, ∀ t, ‖W_inter t 0‖ ≤ M := ⟨0, fun t ↦ by
    have h0 : W_inter t 0 = 0 := by
      ext i <;> simp [W_inter, radialProj]
    rw [h0, norm_zero]⟩
  obtain ⟨Z_sol, hZ0, hZ_cont, hZ_deriv, hZ_eq⟩ :
      ∃ Z_sol : ℝ → AgentState N d,
        Z_sol 0 = (X₀, V₀) ∧
        Continuous Z_sol ∧
        (∀ s, HasDerivAt Z_sol (W_inter s (Z_sol s)) s) ∧
        Z_sol = fun t ↦ ODE.nonautonomousFlow W_inter hW_cont hW_lip hW_bound 0 t (X₀, V₀) :=
    ⟨fun t ↦ ODE.nonautonomousFlow W_inter hW_cont hW_lip hW_bound 0 t (X₀, V₀),
      by simp,
      ODE.continuous_nonautonomousFlow_right W_inter hW_cont hW_lip hW_bound 0 (X₀, V₀),
      fun s ↦ ODE.hasDerivAt_nonautonomousFlow W_inter hW_cont hW_lip hW_bound 0 s (X₀, V₀),
      rfl⟩
  let Xf : ℝ → AgentPos N d := fun t ↦ (Z_sol t).1
  let Vf : ℝ → AgentPos N d := fun t ↦ (Z_sol t).2
  have hXf_deriv (i : Fin N) (s : ℝ) : HasDerivAt (fun u ↦ Xf u i) (Vf s i) s := by
    let p_x : AgentState N d →L[ℝ] Space d :=
      (ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (AgentPos N d) (AgentPos N d))
    exact p_x.hasFDerivAt.comp_hasDerivAt s (hZ_deriv s)
  have hVf_deriv (i : Fin N) (s : ℝ) :
      HasDerivAt (fun u ↦ Vf u i) ((W_inter s (Z_sol s)).2 i) s := by
    let p_v : AgentState N d →L[ℝ] Space d :=
      (ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (AgentPos N d) (AgentPos N d))
    exact p_v.hasFDerivAt.comp_hasDerivAt s (hZ_deriv s)
  have hVf_bound : ∀ t ∈ Icc 0 T, ∀ i : Fin N, ‖Vf t i‖ ≤ Rv := by
    intro t ht i
    have hV_cont_i : ContinuousOn (fun s ↦ Vf s i) (Icc 0 T) :=
      ((continuous_apply i).comp (continuous_snd.comp hZ_cont)).continuousOn
    have hraw := norm_le_max_of_hasDerivAt_norm_sq_nonpos (V := fun s ↦ Vf s i) (T := T) hRv
      hV_cont_i (fun s _ ↦ hVf_deriv i s)
      fun s _ hVs ↦ ?_
    · have h0i : Vf 0 i = V₀ i := by dsimp only [Vf]; rw [hZ0]
      have h1 : ‖Vf t i‖ ≤ max ‖Vf 0 i‖ Rv := hraw t ht
      rw [h0i, max_eq_right (hV₀ i)] at h1; exact h1
    · dsimp only [W_inter]
      rw [inner_smul_right, inner_sum]
      refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg N))
        (Finset.sum_nonpos fun j _ ↦ ?_)
      rw [inner_smul_right, inner_sub_right]
      have hm := rankMass_mem_Icc (spatialMarginal (f (clampT s) : Measure (PhaseSpace d)))
        (radialProj RxT (Xf s i)) (dist (radialProj RxT (Xf s i)) (radialProj RxT (Xf s j)))
      have hv_pos : 0 < ‖Vf s i‖ := hRv.trans_lt hVs
      have hproj_self : radialProj Rv (Vf s i) = (Rv / ‖Vf s i‖) • Vf s i := by
        rw [radialProj, min_eq_right ((div_lt_one hv_pos).mpr hVs).le]
      have hin_self : inner ℝ (Vf s i) (radialProj Rv (Vf s i)) = Rv * ‖Vf s i‖ := by
        rw [hproj_self, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hv_pos.ne']
      have hin_j : inner ℝ (Vf s i) (radialProj Rv (Vf s j)) ≤ Rv * ‖Vf s i‖ := by
        calc inner ℝ (Vf s i) (radialProj Rv (Vf s j))
            ≤ ‖Vf s i‖ * ‖radialProj Rv (Vf s j)‖ := real_inner_le_norm _ _
          _ ≤ ‖Vf s i‖ * Rv :=
              mul_le_mul_of_nonneg_left (norm_radialProj_le hRv _) (norm_nonneg _)
          _ = Rv * ‖Vf s i‖ := mul_comm _ _
      change K _ * (inner ℝ (Vf s i) (radialProj Rv (Vf s j)) -
        inner ℝ (Vf s i) (radialProj Rv (Vf s i))) ≤ 0
      exact mul_nonpos_of_nonneg_of_nonpos (hK.nonneg hm) (by linarith)
  have hXf_bound : ∀ t ∈ Icc 0 T, ∀ i : Fin N, ‖Xf t i‖ ≤ Rx + t * Rv := by
    intro t ht i
    have hX_cont_i : ContinuousOn (fun s ↦ Xf s i) (Icc 0 T) :=
      ((continuous_apply i).comp (continuous_fst.comp hZ_cont)).continuousOn
    have hV_cont_i : ContinuousOn (fun s ↦ Vf s i) (Icc 0 T) :=
      ((continuous_apply i).comp (continuous_snd.comp hZ_cont)).continuousOn
    have hX := norm_sub_le_integral_of_hasDerivAt (X := fun s ↦ Xf s i) (V := fun s ↦ Vf s i)
      hX_cont_i hV_cont_i (fun s _ ↦ hXf_deriv i s) (fun s hs ↦ hVf_bound s hs i) t ht
    have h0i : Xf 0 i = X₀ i := by dsimp only [Xf]; rw [hZ0]
    rw [h0i] at hX
    exact hX.trans (add_le_add (hX₀ i) le_rfl)
  have hemp_int (g : PhaseSpace d → Space d) (P : Fin N → PhaseSpace d) :
      ∫ p, g p ∂(TauCeti.Probability.empiricalMeasureOfFintype P : Measure (PhaseSpace d)) =
        (N : ℝ)⁻¹ • ∑ j : Fin N, g (P j) := by
    rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
      TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
      TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
    simp [Fintype.card_fin]
  have hsol_inter : IsIntermediateAgentSol K f T X₀ V₀ Xf Vf := by
    refine ⟨by dsimp only [Xf]; rw [hZ0], by dsimp only [Vf]; rw [hZ0],
      fun i ↦ ⟨?_, ?_⟩, fun i t ht ↦ ?_⟩
    · exact ((continuous_apply i).comp (continuous_fst.comp hZ_cont)).continuousOn
    · exact ((continuous_apply i).comp (continuous_snd.comp hZ_cont)).continuousOn
    · have htIcc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
      refine ⟨hXf_deriv i t, (hVf_deriv i t).congr_deriv ?_⟩
      dsimp only [W_inter]
      rw [hclamp_eq htIcc, topCuckerSmaleField_def, hemp_int]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hxi : radialProj RxT (Xf t i) = Xf t i :=
        radialProj_eq_self ((hXf_bound t htIcc i).trans (by dsimp only [RxT]; nlinarith [htIcc.2]))
      have hxj : radialProj RxT (Xf t j) = Xf t j :=
        radialProj_eq_self ((hXf_bound t htIcc j).trans (by dsimp only [RxT]; nlinarith [htIcc.2]))
      have hvi : radialProj Rv (Vf t i) = Vf t i := radialProj_eq_self (hVf_bound t htIcc i)
      have hvj : radialProj Rv (Vf t j) = Vf t j := radialProj_eq_self (hVf_bound t htIcc j)
      change K (rankMass _ (radialProj RxT (Xf t i))
          (dist (radialProj RxT (Xf t i)) (radialProj RxT (Xf t j)))) •
          (radialProj Rv (Vf t j) - radialProj Rv (Vf t i)) = _
      rw [hxi, hxj, hvi, hvj]
  refine ⟨Xf, Vf, hsol_inter, fun t ht i ↦ ⟨hXf_bound t ht i, hVf_bound t ht i⟩, ?_⟩
  intro Xf' Vf' hsol' t ht
  have hb' := norm_intermediateAgentSol_le hK hRv hX₀ hV₀ hsol'
  let Z' : ℝ → AgentState N d := fun s ↦ (Xf' s, Vf' s)
  have hZ'_cont : ContinuousOn Z' (Icc 0 T) :=
    (continuousOn_pi.mpr fun i ↦ (hsol'.2.2.1 i).1).prodMk
      (continuousOn_pi.mpr fun i ↦ (hsol'.2.2.1 i).2)
  have hZ'_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt Z' (W_inter s (Z' s)) s := fun s hs ↦ by
    have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
    refine (hasDerivAt_pi.mpr fun i ↦ (hsol'.2.2.2 i s hs).1).prodMk
      (hasDerivAt_pi.mpr fun i ↦ ((hsol'.2.2.2 i s hs).2).congr_deriv ?_)
    dsimp only [W_inter, Z']
    rw [hclamp_eq hsIcc, topCuckerSmaleField_def, hemp_int]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [radialProj_eq_self ((hb' s hsIcc i).1.trans (by dsimp only [RxT]; nlinarith [hsIcc.2])),
      radialProj_eq_self ((hb' s hsIcc j).1.trans (by dsimp only [RxT]; nlinarith [hsIcc.2])),
      radialProj_eq_self (hb' s hsIcc j).2, radialProj_eq_self (hb' s hsIcc i).2]
  have heq := eq_nonautonomousFlow_of_hasDerivAt_Ioo W_inter hW_cont hW_lip hW_bound
    hZ'_cont hZ'_deriv t ht
  have hZ'0 : Z' 0 = (X₀, V₀) := Prod.ext hsol'.1 hsol'.2.1
  rw [hZ'0, ← congrFun hZ_eq t] at heq
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

end IntermediateWellPosedness

end Papers.arxiv_2110_08099
end
