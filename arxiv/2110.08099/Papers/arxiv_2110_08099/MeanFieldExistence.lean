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
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map

/-!
# Global Existence for the Mean-Field Equation via Picard Iteration

This module establishes the existence half of Theorem 4.1 (``,
`main.tex:1041-1088`) of Benedetto–Caglioti–Rossi (`arXiv:2110.08099v2`), constructing a global
weak solution $f \in C_w([0, T]; L^\infty(\mathbb{R}^d \times \mathbb{R}^d))$ to the topological
Cucker–Smale PDE via Lagrangian Picard iteration, together with the pushforward velocity-field
stability estimate `norm_topAvgVelocityField_map_sub_le`.

## Main declarations

* `norm_topAvgVelocityField_map_sub_le`
* `exists_weakTopCuckerSmaleSol`

## Source correspondence

* Section 4 (`main.tex:1041-1088`, ``, ``):
  `Papers.arxiv_2110_08099.exists_weakTopCuckerSmaleSol`.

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

section Helpers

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
        ≤ ∑ _i ∈ Finset.range d, R ^ (d - 1) := by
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

private theorem measurable_topCommWeight {d : ℕ}
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    (ρ : Measure (Space d)) [IsProbabilityMeasure ρ] (x : Space d) :
    Measurable fun p : PhaseSpace d ↦ K (rankMass ρ x (dist x p.1)) := by
  have hr : Measurable fun p : PhaseSpace d ↦ rankMass ρ x (dist x p.1) :=
    (Monotone.measurable fun _ _ h ↦ rankMass_mono ρ x h).comp
      (continuous_const.dist continuous_fst).measurable
  exact (continuousOn_iff_continuous_domRestrict.mp hK.2.2.1.continuousOn).measurable.comp
    (hr.subtype_mk (h := fun p ↦ rankMass_mem_Icc ρ x (dist x p.1)))

private theorem integrable_topCommWeight_smul_snd {d : ℕ}
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {ρ : Measure (Space d)} [IsProbabilityMeasure ρ] {f : Measure (PhaseSpace d)}
    [IsProbabilityMeasure f] {Rv : ℝ}
    (hsupp : f (Set.univ ×ˢ Metric.closedBall 0 Rv)ᶜ = 0) (x : Space d) :
    Integrable (fun p : PhaseSpace d ↦ K (rankMass ρ x (dist x p.1)) • p.2) f := by
  refine Integrable.of_bound
    ((measurable_topCommWeight hK ρ x).aestronglyMeasurable.smul
      continuous_snd.aestronglyMeasurable)
    (K 0 * max Rv 0) ?_
  filter_upwards [ae_iff.mpr hsupp] with p hp
  simp only [Set.mem_prod, Set.mem_univ, Metric.mem_closedBall, dist_zero_right, true_and] at hp
  have hm := rankMass_mem_Icc ρ x (dist x p.1)
  rw [norm_smul, Real.norm_of_nonneg (hK.nonneg hm)]
  exact mul_le_mul (hK.le_zero hm) (hp.trans (le_max_left _ _))
    (norm_nonneg p.2) (hK.nonneg ⟨le_rfl, zero_le_one⟩)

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

private lemma pos_of_prob_hasBoundedDensity_prod_closedBall {d : ℕ} [NeZero d]
    {f₀ : ProbabilityMeasure (PhaseSpace d)} {M₀ Rx Rv : ℝ}
    (hf₀_dens : HasBoundedDensity (f₀ : Measure (PhaseSpace d)) M₀)
    (hf₀_supp : (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0) :
    0 < M₀ ∧ 0 < Rx ∧ 0 < Rv := by
  have hnt : Nontrivial (Space d) := by
    have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
    infer_instance
  have hvol0 : (volume : Measure (Space d)) {0} = 0 := by simp
  have hM : 0 < M₀ := by
    by_contra hle
    have h0 : (f₀ : Measure (PhaseSpace d)) univ ≤ 0 := by
      simpa [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle)] using hf₀_dens.measure_le univ
    exact absurd (le_antisymm h0 bot_le) (by simp)
  have hRx : 0 < Rx := by
    by_contra hle
    have hsub : Metric.closedBall (0 : Space d) Rx ×ˢ Metric.closedBall (0 : Space d) Rv ⊆
        ({0} : Set (Space d)) ×ˢ univ := fun p hp ↦
      ⟨Set.mem_singleton_iff.mpr (norm_le_zero_iff.mp
        ((show ‖p.1‖ ≤ Rx by simpa [Metric.mem_closedBall] using hp.1).trans
          (not_lt.mp hle))), trivial⟩
    have hv_zero : (volume : Measure (PhaseSpace d)) (({0} : Set (Space d)) ×ˢ univ) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, hvol0, zero_mul]
    have hcb0 : (f₀ : Measure (PhaseSpace d))
        (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv) = 0 :=
      le_antisymm ((measure_mono hsub).trans ((hf₀_dens.measure_le _).trans_eq
        (by rw [hv_zero, mul_zero]))) bot_le
    have huniv : (f₀ : Measure (PhaseSpace d)) univ ≤
        (f₀ : Measure (PhaseSpace d)) (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv) +
          (f₀ : Measure (PhaseSpace d)) (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ :=
      (measure_mono (by simp)).trans (measure_union_le _ _)
    rw [hcb0, hf₀_supp, add_zero, measure_univ] at huniv
    exact absurd huniv (by simp)
  refine ⟨hM, hRx, ?_⟩
  by_contra hle
  have hsub : Metric.closedBall (0 : Space d) Rx ×ˢ Metric.closedBall (0 : Space d) Rv ⊆
      (univ : Set (Space d)) ×ˢ ({0} : Set (Space d)) := fun p hp ↦
    ⟨trivial, Set.mem_singleton_iff.mpr (norm_le_zero_iff.mp
      ((show ‖p.2‖ ≤ Rv by simpa [Metric.mem_closedBall] using hp.2).trans
        (not_lt.mp hle)))⟩
  have hv_zero : (volume : Measure (PhaseSpace d)) ((univ : Set (Space d)) ×ˢ {0}) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hvol0, mul_zero]
  have hcb0 : (f₀ : Measure (PhaseSpace d))
      (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv) = 0 :=
    le_antisymm ((measure_mono hsub).trans ((hf₀_dens.measure_le _).trans_eq
      (by rw [hv_zero, mul_zero]))) bot_le
  have huniv : (f₀ : Measure (PhaseSpace d)) univ ≤
      (f₀ : Measure (PhaseSpace d)) (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv) +
        (f₀ : Measure (PhaseSpace d)) (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ :=
    (measure_mono (by simp)).trans (measure_union_le _ _)
  rw [hcb0, hf₀_supp, add_zero, measure_univ] at huniv
  exact absurd huniv (by simp)

private lemma inner_topCuckerSmaleField_le_excess {d : ℕ}
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ] {B_v Rv : ℝ} (hBv : 0 ≤ B_v)
    (hsupp_v : μ (Set.univ ×ˢ Metric.closedBall 0 B_v)ᶜ = 0)
    (x v : Space d) (hv : Rv < ‖v‖) :
    inner ℝ v (topCuckerSmaleField K (spatialMarginal μ) μ x v) ≤
      K 0 * ‖v‖ * max 0 (B_v - Rv) := by
  rw [topCuckerSmaleField_def]
  have hint1 := integrable_topCommWeight_smul_snd (ρ := spatialMarginal μ) (f := μ) hK hsupp_v x
  have hint2 : Integrable (fun p : PhaseSpace d ↦
      K (rankMass (spatialMarginal μ) x (dist x p.1)) • v) μ :=
    (Integrable.of_bound (measurable_topCommWeight hK (spatialMarginal μ) x).aestronglyMeasurable
      (K 0) (.of_forall fun p ↦ by
        have hm := rankMass_mem_Icc (spatialMarginal μ) x (dist x p.1)
        rw [Real.norm_of_nonneg (hK.nonneg hm)]; exact hK.le_zero hm)).smul_const v
  have hint : Integrable (fun p : PhaseSpace d ↦
      K (rankMass (spatialMarginal μ) x (dist x p.1)) • (p.2 - v)) μ := by
    simp_rw [smul_sub]; exact hint1.sub hint2
  change (innerSL ℝ v) (∫ p, _ ∂μ) ≤ _
  rw [← (innerSL ℝ v).integral_comp_comm hint]
  have hae : ∀ᵐ p ∂μ,
      inner ℝ v (K (rankMass (spatialMarginal μ) x (dist x p.1)) • (p.2 - v)) ≤
        K 0 * ‖v‖ * max 0 (B_v - Rv) := by
    filter_upwards [ae_iff.mpr hsupp_v] with p hp
    simp only [Set.mem_prod, Set.mem_univ, Metric.mem_closedBall, dist_zero_right, true_and] at hp
    have hm := rankMass_mem_Icc (spatialMarginal μ) x (dist x p.1)
    rw [inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
    have hin : inner ℝ v p.2 ≤ ‖v‖ * B_v :=
      (real_inner_le_norm v p.2).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg v))
    have hK_nn := hK.nonneg hm
    have hK_le := hK.le_zero hm
    have hK0_nn := hK.nonneg ⟨le_rfl, zero_le_one⟩
    rcases le_or_gt B_v ‖v‖ with hle | hgt
    · calc K (rankMass (spatialMarginal μ) x (dist x p.1)) * (inner ℝ v p.2 - ‖v‖ ^ 2)
          ≤ K (rankMass (spatialMarginal μ) x (dist x p.1)) * (‖v‖ * B_v - ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hK_nn
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK_nn (by nlinarith [norm_nonneg v])
        _ ≤ K 0 * ‖v‖ * max 0 (B_v - Rv) :=
            mul_nonneg (mul_nonneg hK0_nn (norm_nonneg v)) (le_max_left _ _)
    · have hsub_le : B_v - ‖v‖ ≤ max 0 (B_v - Rv) :=
        (sub_le_sub_left hv.le B_v).trans (le_max_right 0 (B_v - Rv))
      calc K (rankMass (spatialMarginal μ) x (dist x p.1)) * (inner ℝ v p.2 - ‖v‖ ^ 2)
          ≤ K (rankMass (spatialMarginal μ) x (dist x p.1)) * (‖v‖ * (B_v - ‖v‖)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) hK_nn
        _ ≤ K 0 * (‖v‖ * (B_v - ‖v‖)) :=
            mul_le_mul_of_nonneg_right hK_le (mul_nonneg (norm_nonneg v) (by linarith))
        _ ≤ K 0 * (‖v‖ * max 0 (B_v - Rv)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsub_le (norm_nonneg v)) hK0_nn
        _ = K 0 * ‖v‖ * max 0 (B_v - Rv) := by ring
  exact (integral_mono_ae ((innerSL ℝ v).integrable_comp hint)
    (integrable_const _) hae).trans_eq (by simp)
end Helpers

/-! ### 3. Lagrangian Picard Contraction and Theorem 4.1 -/
section GlobalWellPosedness

private lemma abs_rankMass_map_sub_le {d : ℕ} [NeZero d]
    {f₀ : ProbabilityMeasure (PhaseSpace d)} {Rx Rv RxT M_ρ δ : ℝ}
    (hRxT : 0 ≤ RxT) (hM_ρ : 0 ≤ M_ρ) (hδ : 0 ≤ δ)
    (hf₀_supp : (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0)
    {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hΦ₁_meas : Measurable Φ₁) (hΦ₂_meas : Measurable Φ₂)
    (hΦ₁_ball : ∀ z ∈ Metric.closedBall (0 : Space d) Rx ×ˢ Metric.closedBall (0 : Space d) Rv,
      ‖(Φ₁ z).1‖ ≤ RxT)
    (hΦ₂_ball : ∀ z ∈ Metric.closedBall (0 : Space d) Rx ×ˢ Metric.closedBall (0 : Space d) Rv,
      ‖(Φ₂ z).1‖ ≤ RxT)
    (hdist : ∀ z ∈ Metric.closedBall (0 : Space d) Rx ×ˢ Metric.closedBall (0 : Space d) Rv,
      dist (Φ₁ z) (Φ₂ z) ≤ δ)
    (hρ₁ : HasBoundedDensity (spatialMarginal ((f₀ : Measure (PhaseSpace d)).map Φ₁)) M_ρ)
    {x : Space d} {r : ℝ} (hr0 : 0 ≤ r) (hr_le : r ≤ 2 * RxT) :
    let c_d := (volume : Measure (Space d)).real (Metric.closedBall 0 1)
    let ρ₁ := spatialMarginal ((f₀ : Measure (PhaseSpace d)).map Φ₁)
    let ρ₂ := spatialMarginal ((f₀ : Measure (PhaseSpace d)).map Φ₂)
    |rankMass ρ₁ x r - rankMass ρ₂ x r| ≤
      (d : ℝ) * c_d * M_ρ * (4 * RxT) ^ (d - 1) * δ := by
  intro c_d ρ₁ ρ₂
  have hc_nn : 0 ≤ c_d := ENNReal.toReal_nonneg
  have hprob₁ : IsProbabilityMeasure ((f₀ : Measure (PhaseSpace d)).map Φ₁) :=
    ⟨by
    rw [Measure.map_apply hΦ₁_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hprob₂ : IsProbabilityMeasure ((f₀ : Measure (PhaseSpace d)).map Φ₂) :=
    ⟨by
    rw [Measure.map_apply hΦ₂_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let K₀ : Set (PhaseSpace d) := Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv
  have hf₀_K₀ : (f₀ : Measure (PhaseSpace d)) K₀ᶜ = 0 := hf₀_supp
  set η : ℝ := min δ (2 * RxT)
  have hη0 : 0 ≤ η := le_min hδ (by positivity)
  have hη_le_δ : η ≤ δ := min_le_left _ _
  have hη_le_R : η ≤ 2 * RxT := min_le_right _ _
  have hdist_η : ∀ z ∈ K₀, dist (Φ₁ z).1 (Φ₂ z).1 ≤ η := fun z hz ↦ by
    refine le_min ((le_max_left _ _).trans (hdist z hz)) ?_
    calc dist (Φ₁ z).1 (Φ₂ z).1 ≤ ‖(Φ₁ z).1‖ + ‖(Φ₂ z).1‖ := dist_le_norm_add_norm _ _
      _ ≤ RxT + RxT := add_le_add (hΦ₁_ball z hz) (hΦ₂_ball z hz)
      _ = 2 * RxT := by ring
  have hrm_eq (Φ : PhaseSpace d → PhaseSpace d) (hΦm : Measurable Φ) (s : ℝ) :
      rankMass (spatialMarginal ((f₀ : Measure (PhaseSpace d)).map Φ)) x s =
        ((f₀ : Measure (PhaseSpace d)) (Φ ⁻¹' (Prod.fst ⁻¹' Metric.closedBall x s))).toReal := by
    rw [rankMass_def, spatialMarginal_apply _ isClosed_closedBall.measurableSet,
      Measure.map_apply hΦm (measurable_fst isClosed_closedBall.measurableSet)]
  have hmono_f₀ {S₁ S₂ : Set (PhaseSpace d)} (hsub : S₁ ∩ K₀ ⊆ S₂) :
      ((f₀ : Measure (PhaseSpace d)) S₁).toReal ≤ ((f₀ : Measure (PhaseSpace d)) S₂).toReal := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    calc (f₀ : Measure (PhaseSpace d)) S₁
        ≤ (f₀ : Measure (PhaseSpace d)) (S₂ ∪ K₀ᶜ) :=
          measure_mono fun z hz ↦ by_cases (fun hk : z ∈ K₀ ↦ Or.inl (hsub ⟨hz, hk⟩)) Or.inr
      _ ≤ (f₀ : Measure (PhaseSpace d)) S₂ + (f₀ : Measure (PhaseSpace d)) K₀ᶜ :=
          measure_union_le _ _
      _ = (f₀ : Measure (PhaseSpace d)) S₂ := by rw [hf₀_supp, add_zero]
  have h2_le_1 : rankMass ρ₂ x r ≤ rankMass ρ₁ x (r + η) := by
    dsimp only [ρ₁, ρ₂]; rw [hrm_eq Φ₂ hΦ₂_meas r, hrm_eq Φ₁ hΦ₁_meas (r + η)]
    refine hmono_f₀ fun z ⟨hzr, hzk⟩ ↦ ?_
    simp only [mem_preimage, Metric.mem_closedBall] at hzr ⊢
    calc dist (Φ₁ z).1 x ≤ dist (Φ₁ z).1 (Φ₂ z).1 + dist (Φ₂ z).1 x := dist_triangle _ _ _
      _ ≤ η + r := add_le_add (hdist_η z hzk) hzr
      _ = r + η := add_comm η r
  have hup : rankMass ρ₂ x r - rankMass ρ₁ x r ≤
      (d : ℝ) * c_d * M_ρ * (4 * RxT) ^ (d - 1) * δ := by
    calc rankMass ρ₂ x r - rankMass ρ₁ x r
        ≤ rankMass ρ₁ x (r + η) - rankMass ρ₁ x r := sub_le_sub_right h2_le_1 _
      _ ≤ |rankMass ρ₁ x (r + η) - rankMass ρ₁ x r| := le_abs_self _
      _ ≤ c_d * M_ρ * |(r + η) ^ d - r ^ d| :=
          abs_rankMass_radius_sub_le hρ₁ hM_ρ x (by linarith) hr0
      _ ≤ c_d * M_ρ * ((d : ℝ) * (4 * RxT) ^ (d - 1) * |(r + η) - r|) := by
          gcongr
          exact abs_pow_sub_pow_le (by linarith) hr0 (by linarith) (by linarith) d
      _ = (d : ℝ) * c_d * M_ρ * (4 * RxT) ^ (d - 1) * η := by
          rw [add_sub_cancel_left, abs_of_nonneg hη0]; ring
      _ ≤ (d : ℝ) * c_d * M_ρ * (4 * RxT) ^ (d - 1) * δ := by gcongr
  have hlo : rankMass ρ₁ x r - rankMass ρ₂ x r ≤
      (d : ℝ) * c_d * M_ρ * (4 * RxT) ^ (d - 1) * δ := by
    rcases le_or_gt η r with hηr | hrη
    · have h1_le_2 : rankMass ρ₁ x (r - η) ≤ rankMass ρ₂ x r := by
        dsimp only [ρ₁, ρ₂]; rw [hrm_eq Φ₁ hΦ₁_meas (r - η), hrm_eq Φ₂ hΦ₂_meas r]
        refine hmono_f₀ fun z ⟨hzr, hzk⟩ ↦ ?_
        simp only [mem_preimage, Metric.mem_closedBall] at hzr ⊢
        calc dist (Φ₂ z).1 x ≤ dist (Φ₂ z).1 (Φ₁ z).1 + dist (Φ₁ z).1 x := dist_triangle _ _ _
          _ ≤ η + (r - η) := add_le_add (dist_comm (Φ₂ z).1 (Φ₁ z).1 ▸ hdist_η z hzk) hzr
          _ = r := add_sub_cancel _ _
      calc rankMass ρ₁ x r - rankMass ρ₂ x r
          ≤ rankMass ρ₁ x r - rankMass ρ₁ x (r - η) := sub_le_sub_left h1_le_2 _
        _ ≤ |rankMass ρ₁ x r - rankMass ρ₁ x (r - η)| := le_abs_self _
        _ ≤ c_d * M_ρ * |r ^ d - (r - η) ^ d| :=
            abs_rankMass_radius_sub_le hρ₁ hM_ρ x hr0 (sub_nonneg.mpr hηr)
        _ ≤ c_d * M_ρ * ((d : ℝ) * (4 * RxT) ^ (d - 1) * |r - (r - η)|) := by
            gcongr
            exact abs_pow_sub_pow_le hr0 (sub_nonneg.mpr hηr) (by linarith) (by linarith) d
        _ = (d : ℝ) * c_d * M_ρ * (4 * RxT) ^ (d - 1) * η := by
            rw [sub_sub_cancel, abs_of_nonneg hη0]; ring
        _ ≤ (d : ℝ) * c_d * M_ρ * (4 * RxT) ^ (d - 1) * δ := by gcongr
    · have hnt : Nontrivial (Space d) := by
        have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
        infer_instance
      have hr0_zero : rankMass ρ₁ x 0 = 0 := by
        have hs := hρ₁.measure_sphere_eq_zero x 0
        rw [Metric.sphere_zero] at hs
        change ρ₁ {x} = 0 at hs
        rw [rankMass_def, Metric.closedBall_zero, hs]; simp
      calc rankMass ρ₁ x r - rankMass ρ₂ x r
          ≤ rankMass ρ₁ x r - 0 := sub_le_sub_left (rankMass_nonneg ρ₂ x r) _
        _ = |rankMass ρ₁ x r - rankMass ρ₁ x 0| := by
            rw [hr0_zero, sub_zero, abs_of_nonneg (rankMass_nonneg ρ₁ x r)]
        _ ≤ c_d * M_ρ * |r ^ d - (0 : ℝ) ^ d| :=
            abs_rankMass_radius_sub_le hρ₁ hM_ρ x hr0 le_rfl
        _ ≤ c_d * M_ρ * ((d : ℝ) * (4 * RxT) ^ (d - 1) * |r - 0|) := by
            gcongr
            exact abs_pow_sub_pow_le hr0 le_rfl (by linarith) (by positivity) d
        _ = (d : ℝ) * c_d * M_ρ * (4 * RxT) ^ (d - 1) * r := by
            rw [sub_zero, abs_of_nonneg hr0]; ring
        _ ≤ (d : ℝ) * c_d * M_ρ * (4 * RxT) ^ (d - 1) * δ := by
            gcongr; exact hrη.le.trans hη_le_δ
  exact abs_le.mpr ⟨by linarith, hlo⟩

/-- Pushforward stability bound for `topAvgVelocityField` under two measurable maps bounded
on the support of `f₀`. -/
theorem norm_topAvgVelocityField_map_sub_le {d : ℕ} [NeZero d]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {Rx Rv RxT M_ρ δ : ℝ}
    (hRxT : 0 ≤ RxT) (hM_ρ : 0 ≤ M_ρ) (hδ : 0 ≤ δ)
    (hf₀_supp : (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0)
    {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hΦ₁_meas : Measurable Φ₁) (hΦ₂_meas : Measurable Φ₂)
    (hΦ₁_ball : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rx ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rv,
      ‖(Φ₁ z).1‖ ≤ RxT ∧ ‖(Φ₁ z).2‖ ≤ Rv)
    (hΦ₂_ball : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rx ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rv,
      ‖(Φ₂ z).1‖ ≤ RxT ∧ ‖(Φ₂ z).2‖ ≤ Rv)
    (hdist : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rx ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rv,
      dist (Φ₁ z) (Φ₂ z) ≤ δ)
    (hρ₁ : HasBoundedDensity
      (spatialMarginal
        ((f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).map Φ₁)) M_ρ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall 0 RxT) :
    let c_d := (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 1)
    let C_A := (L_K : ℝ) * (2 * (d : ℝ) * c_d * M_ρ * (4 * RxT) ^ (d - 1)) * Rv + K 0
    let g₁ := (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).map Φ₁
    let g₂ := (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).map Φ₂
    ‖topAvgVelocityField K (spatialMarginal g₁) g₁ x -
      topAvgVelocityField K (spatialMarginal g₂) g₂ x‖ ≤ C_A * δ := by
  intro c_d C_A g₁ g₂
  have hc_nn : 0 ≤ c_d := ENNReal.toReal_nonneg
  have hprob_g₁ : IsProbabilityMeasure g₁ := ⟨by
    rw [Measure.map_apply hΦ₁_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hprob_g₂ : IsProbabilityMeasure g₂ := ⟨by
    rw [Measure.map_apply hΦ₂_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let K₀ : Set (PhaseSpace d) := Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv
  have hf₀_K₀ : (f₀ : Measure (PhaseSpace d)) K₀ᶜ = 0 := hf₀_supp
  have hsupp_v (Φ : PhaseSpace d → PhaseSpace d) (hΦm : Measurable Φ)
      (hb : ∀ z ∈ K₀, ‖(Φ z).1‖ ≤ RxT ∧ ‖(Φ z).2‖ ≤ Rv) :
      ((f₀ : Measure (PhaseSpace d)).map Φ) (Set.univ ×ˢ Metric.closedBall 0 Rv)ᶜ = 0 := by
    rw [Measure.map_apply hΦm (MeasurableSet.univ.prod isClosed_closedBall.measurableSet).compl]
    refine measure_mono_null (t := K₀ᶜ) (fun z hz hzk ↦ hz ⟨trivial, ?_⟩) hf₀_K₀
    rw [Metric.mem_closedBall, dist_zero_right]; exact (hb z hzk).2
  have hint_pull (Φ : PhaseSpace d → PhaseSpace d) (hΦm : Measurable Φ)
      (hb : ∀ z ∈ K₀, ‖(Φ z).1‖ ≤ RxT ∧ ‖(Φ z).2‖ ≤ Rv) :
      let g := (f₀ : Measure (PhaseSpace d)).map Φ
      topAvgVelocityField K (spatialMarginal g) g x =
        ∫ z, K (rankMass (spatialMarginal g) x (dist x (Φ z).1)) • (Φ z).2
          ∂(f₀ : Measure (PhaseSpace d)) ∧
      Integrable (fun z ↦ K (rankMass (spatialMarginal g) x (dist x (Φ z).1)) • (Φ z).2)
        (f₀ : Measure (PhaseSpace d)) := by
    intro g
    have hprob_g : IsProbabilityMeasure g := ⟨by
      rw [Measure.map_apply hΦm MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hg_int := integrable_topCommWeight_smul_snd (ρ := spatialMarginal g) (f := g)
      hK (hsupp_v Φ hΦm hb) x
    exact ⟨by rw [topAvgVelocityField_def]; exact integral_map hΦm.aemeasurable hg_int.1,
      (integrable_map_measure hg_int.1 hΦm.aemeasurable).mp hg_int⟩
  obtain ⟨heq₁, hint₁⟩ := hint_pull Φ₁ hΦ₁_meas hΦ₁_ball
  obtain ⟨heq₂, hint₂⟩ := hint_pull Φ₂ hΦ₂_meas hΦ₂_ball
  rw [heq₁, heq₂, ← integral_sub hint₁ hint₂]
  have hx_norm : ‖x‖ ≤ RxT := by simpa [Metric.mem_closedBall] using hx
  have hae : ∀ᵐ z ∂(f₀ : Measure (PhaseSpace d)),
      ‖K (rankMass (spatialMarginal g₁) x (dist x (Φ₁ z).1)) • (Φ₁ z).2 -
        K (rankMass (spatialMarginal g₂) x (dist x (Φ₂ z).1)) • (Φ₂ z).2‖ ≤ C_A * δ := by
    filter_upwards [ae_iff.mpr hf₀_supp] with z hz
    set k₁ := K (rankMass (spatialMarginal g₁) x (dist x (Φ₁ z).1))
    set k₂ := K (rankMass (spatialMarginal g₂) x (dist x (Φ₂ z).1))
    have hm₁ := rankMass_mem_Icc (spatialMarginal g₁) x (dist x (Φ₁ z).1)
    have hm₂ := rankMass_mem_Icc (spatialMarginal g₂) x (dist x (Φ₂ z).1)
    have hr₁_le : dist x (Φ₁ z).1 ≤ 2 * RxT :=
      (dist_le_norm_add_norm x (Φ₁ z).1).trans (by linarith [(hΦ₁_ball z hz).1])
    have hr₂_le : dist x (Φ₂ z).1 ≤ 2 * RxT :=
      (dist_le_norm_add_norm x (Φ₂ z).1).trans (by linarith [(hΦ₂_ball z hz).1])
    have hrm_rad : |rankMass (spatialMarginal g₁) x (dist x (Φ₁ z).1) -
        rankMass (spatialMarginal g₁) x (dist x (Φ₂ z).1)| ≤
        (d : ℝ) * c_d * M_ρ * (4 * RxT) ^ (d - 1) * δ := by
      calc |rankMass (spatialMarginal g₁) x (dist x (Φ₁ z).1) -
              rankMass (spatialMarginal g₁) x (dist x (Φ₂ z).1)|
          ≤ c_d * M_ρ * |(dist x (Φ₁ z).1) ^ d - (dist x (Φ₂ z).1) ^ d| :=
            abs_rankMass_radius_sub_le hρ₁ hM_ρ x dist_nonneg dist_nonneg
        _ ≤ c_d * M_ρ * ((d : ℝ) * (4 * RxT) ^ (d - 1) * |dist x (Φ₁ z).1 - dist x (Φ₂ z).1|) := by
            gcongr
            exact abs_pow_sub_pow_le dist_nonneg dist_nonneg
              (hr₁_le.trans (by linarith)) (hr₂_le.trans (by linarith)) d
        _ ≤ c_d * M_ρ * ((d : ℝ) * (4 * RxT) ^ (d - 1) * δ) := by
            gcongr
            rw [dist_comm x (Φ₁ z).1, dist_comm x (Φ₂ z).1]
            exact (abs_dist_sub_le (Φ₁ z).1 (Φ₂ z).1 x).trans
              ((le_max_left _ _).trans (hdist z hz))
        _ = (d : ℝ) * c_d * M_ρ * (4 * RxT) ^ (d - 1) * δ := by ring
    have hrm_meas := abs_rankMass_map_sub_le (x := x) (r := dist x (Φ₂ z).1)
      hRxT hM_ρ hδ hf₀_supp hΦ₁_meas hΦ₂_meas
      (fun w hw ↦ (hΦ₁_ball w hw).1) (fun w hw ↦ (hΦ₂_ball w hw).1) hdist hρ₁
      dist_nonneg hr₂_le
    have hk_diff : |k₁ - k₂| ≤
        (L_K : ℝ) * (2 * (d : ℝ) * c_d * M_ρ * (4 * RxT) ^ (d - 1) * δ) := by
      rw [← Real.dist_eq]
      refine (hK.2.2.1.dist_le_mul _ hm₁ _ hm₂).trans (mul_le_mul_of_nonneg_left ?_ L_K.coe_nonneg)
      rw [Real.dist_eq]
      exact (abs_sub_le _ (rankMass (spatialMarginal g₁) x (dist x (Φ₂ z).1)) _).trans
        (by linarith)
    rw [show k₁ • (Φ₁ z).2 - k₂ • (Φ₂ z).2 =
      (k₁ - k₂) • (Φ₁ z).2 + k₂ • ((Φ₁ z).2 - (Φ₂ z).2) by rw [sub_smul, smul_sub]; abel]
    calc ‖(k₁ - k₂) • (Φ₁ z).2 + k₂ • ((Φ₁ z).2 - (Φ₂ z).2)‖
        ≤ |k₁ - k₂| * ‖(Φ₁ z).2‖ + |k₂| * ‖(Φ₁ z).2 - (Φ₂ z).2‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ((L_K : ℝ) * (2 * (d : ℝ) * c_d * M_ρ * (4 * RxT) ^ (d - 1) * δ)) * Rv +
            K 0 * δ := by
          refine add_le_add (mul_le_mul hk_diff (hΦ₁_ball z hz).2 (norm_nonneg _) (by positivity))
            ?_
          rw [abs_of_nonneg (hK.nonneg hm₂), ← dist_eq_norm]
          exact mul_le_mul (hK.le_zero hm₂) ((le_max_right _ _).trans (hdist z hz))
            dist_nonneg (hK.nonneg ⟨le_rfl, zero_le_one⟩)
      _ = C_A * δ := by dsimp only [C_A]; ring
  exact (norm_integral_le_of_norm_le_const (C := C_A * δ) hae).trans_eq (by simp)

/-- Existence half of Theorem 4.1 (``): Picard construction of a bounded-density
weak solution with global characteristic flow. -/
theorem exists_weakTopCuckerSmaleSol {d : ℕ} [NeZero d]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    (f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    {M₀ Rx Rv T : ℝ} (hT : 0 < T)
    (hf₀_dens : HasBoundedDensity
      (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) M₀)
    (hf₀_supp : (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0) :
    ∃ f : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      IsWeakTopCuckerSmaleSol K f₀ f T ∧
      ContinuousOn f (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T,
        HasBoundedDensity (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
          (M₀ * Real.exp ((d : ℝ) * γ * t))) ∧
      (∀ t ∈ Set.Icc 0 T,
        (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
          (Metric.closedBall 0 (Rx + t * Rv) ×ˢ Metric.closedBall 0 Rv)ᶜ = 0) ∧
      (∃ Φ, IsTopFlowSolution K f T Φ ∧
        ∀ t ∈ Set.Icc 0 T,
          (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
            (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).map (Φ t)) := by
  classical
  obtain ⟨hM₀_pos, hRx_pos, hRv_pos⟩ :=
    pos_of_prob_hasBoundedDensity_prod_closedBall hf₀_dens hf₀_supp
  have hγ_pos : 0 < γ := hK.gamma_pos
  set RxT : ℝ := Rx + T * Rv; have hRxT_pos : 0 < RxT := by positivity
  set M_f : ℝ := M₀ * Real.exp ((d : ℝ) * γ * T); have hMf_pos : 0 < M_f := by positivity
  set c_d := (volume : Measure (Space d)).real (Metric.closedBall 0 1)
  have hc_nn : 0 ≤ c_d := ENNReal.toReal_nonneg
  set M_ρ : ℝ := M_f * c_d * Rv ^ d; have hM_ρ : 0 ≤ M_ρ := by positivity
  set L_A : ℝ≥0 := ⟨(L_K : ℝ) * (2 * (d : ℝ) * c_d * M_ρ * (RxT + RxT) ^ (d - 1)) * Rv,
    by positivity⟩
  set L_flow : ℝ≥0 := max 1 (L_A + ‖γ‖₊)
  set C_A : ℝ := (L_K : ℝ) * (2 * (d : ℝ) * c_d * M_ρ * (4 * RxT) ^ (d - 1)) * Rv + K 0
  have hCA_pos : 0 < C_A := by
    have := hK.pos ⟨le_rfl, zero_le_one⟩; dsimp only [C_A]; positivity
  set C_star : ℝ := C_A * Real.exp ((L_flow : ℝ) * T)
  have hCstar_pos : 0 < C_star := by positivity
  set M_0 : ℝ := 2 * max RxT Rv; have hM0_step_pos : 0 < M_0 := by positivity
  set clampT : ℝ → ℝ := fun t ↦ max 0 (min t T)
  have hclampT_mem (t : ℝ) : clampT t ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  have hclampT_eq {t : ℝ} (ht : t ∈ Icc 0 T) : clampT t = t := by
    simp [clampT, min_eq_left ht.2, max_eq_right ht.1]
  let K₀ : Set (PhaseSpace d) := Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv
  have hf₀_K₀ : (f₀ : Measure (PhaseSpace d)) K₀ᶜ = 0 := hf₀_supp
  -- Admissible curve structure for Picard iteration
  let Admissible (g : ℝ → ProbabilityMeasure (PhaseSpace d)) : Prop :=
    ContinuousOn g (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, HasBoundedDensity (g t : Measure (PhaseSpace d)) M_f) ∧
    (∀ t ∈ Icc 0 T,
      (g t : Measure (PhaseSpace d)) (Metric.closedBall 0 RxT ×ˢ Metric.closedBall 0 Rv)ᶜ = 0)
  let A_of (g : ℝ → ProbabilityMeasure (PhaseSpace d)) (t : ℝ) (x : Space d) : Space d :=
    topAvgVelocityField K (spatialMarginal (g (clampT t) : Measure (PhaseSpace d)))
      (g (clampT t) : Measure (PhaseSpace d)) (radialProj RxT x)
  have hA_props {g : ℝ → ProbabilityMeasure (PhaseSpace d)} (hg : Admissible g) :
      Continuous (uncurry (A_of g)) ∧ (∀ s, LipschitzWith L_A (A_of g s)) ∧
      (∃ B, ∀ s, ‖A_of g s 0‖ ≤ B) ∧
      (∀ t ∈ Icc 0 T, HasBoundedDensity (spatialMarginal (g t : Measure (PhaseSpace d))) M_ρ) := by
    have hsupp_v (t : ℝ) (ht : t ∈ Icc 0 T) :
        (g t : Measure (PhaseSpace d)) (Set.univ ×ˢ Metric.closedBall 0 Rv)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (prod_mono_left (subset_univ _))) (hg.2.2 t ht)
    have hρ_g (t : ℝ) (ht : t ∈ Icc 0 T) :
        HasBoundedDensity (spatialMarginal (g t : Measure (PhaseSpace d))) M_ρ := by
      have h1 := hasBoundedDensity_spatialMarginal (hsupp_v t ht) (hg.2.1 t ht)
      rwa [volume_real_closedBall_euclidean d 0 hRv_pos.le, ← mul_assoc] at h1
    have hcont : Continuous (uncurry (A_of g)) :=
      (continuousOn_topAvgVelocityField hK hg.1 hMf_pos.le hRxT_pos.le hRv_pos.le
        hg.2.1 hg.2.2).comp_continuous
        (((continuous_const.max (continuous_id.min continuous_const)).comp continuous_fst).prodMk
          ((lipschitzWith_radialProj hRxT_pos.le).continuous.comp continuous_snd))
        fun q ↦ ⟨hclampT_mem q.1, trivial⟩
    have hlip (s : ℝ) : LipschitzWith L_A (A_of g s) := by
      have hlip_on := lipschitzOnWith_topAvgVelocityField_closedBall hK hM_ρ hRxT_pos.le
        hRv_pos.le hRxT_pos.le (hρ_g _ (hclampT_mem s)) (hg.2.2 _ (hclampT_mem s))
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      have hx : radialProj RxT x ∈ Metric.closedBall 0 RxT := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialProj_le hRxT_pos.le x
      have hy : radialProj RxT y ∈ Metric.closedBall 0 RxT := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialProj_le hRxT_pos.le y
      exact (hlip_on.dist_le_mul _ hx _ hy).trans (mul_le_mul_of_nonneg_left
        (by simpa using (lipschitzWith_radialProj hRxT_pos.le).dist_le_mul x y) L_A.coe_nonneg)
    have hbnd : ∃ B, ∀ s, ‖A_of g s 0‖ ≤ B := ⟨K 0 * Rv, fun s ↦ by
      have h := norm_topCuckerSmaleField_le K
        (ρ := spatialMarginal (g (clampT s) : Measure (PhaseSpace d)))
        (hsupp_v _ (hclampT_mem s)) (fun z hz ↦ ⟨hK.nonneg hz, hK.le_zero hz⟩)
        (radialProj RxT 0) 0
      simpa [topCuckerSmaleField_def, topAvgVelocityField_def, A_of] using h⟩
    exact ⟨hcont, hlip, hbnd, hρ_g⟩
  let nextFlow (g : ℝ → ProbabilityMeasure (PhaseSpace d)) (hg : Admissible g) :
      ℝ → PhaseSpace d → PhaseSpace d := fun t z ↦
    ODE.nonautonomousFlow (shearDampedField (A_of g) γ)
      (continuous_uncurry_shearDampedField (hA_props hg).1 γ)
      (lipschitzWith_shearDampedField γ (hA_props hg).2.1)
      (exists_norm_zero_le_shearDampedField γ (hA_props hg).2.2.1) 0 t z
  have hnext_props {g : ℝ → ProbabilityMeasure (PhaseSpace d)} (hg : Admissible g) :
      let Ψ := nextFlow g hg
      let g' : ℝ → ProbabilityMeasure (PhaseSpace d) := fun t ↦ f₀.map (Ψ t)
      (∀ t, Measurable (Ψ t)) ∧
      Continuous (fun p : ℝ × PhaseSpace d ↦ Ψ p.1 p.2) ∧
      (∀ z ∈ K₀, ∀ t ∈ Icc 0 T, ‖(Ψ t z).1‖ ≤ Rx + t * Rv ∧ ‖(Ψ t z).2‖ ≤ Rv) ∧
      Admissible g' := by
    intro Ψ g'
    have hp := hA_props hg
    have hv_c := continuous_uncurry_shearDampedField hp.1 γ
    have hv_l := lipschitzWith_shearDampedField γ hp.2.1
    have hv_b := exists_norm_zero_le_shearDampedField γ hp.2.2.1
    have hΨ_meas (t : ℝ) : Measurable (Ψ t) :=
      (ODE.lipschitzWith_nonautonomousFlow _ hv_c hv_l hv_b 0 t).continuous.measurable
    have hΨ_cont : Continuous (fun p : ℝ × PhaseSpace d ↦ Ψ p.1 p.2) :=
      (ODE.continuous_nonautonomousFlow _ hv_c hv_l hv_b).comp
        (((continuous_const (y := (0 : ℝ))).prodMk continuous_fst).prodMk continuous_snd)
    have hsupp_v (t : ℝ) (ht : t ∈ Icc 0 T) :
        (g t : Measure (PhaseSpace d)) (Set.univ ×ˢ Metric.closedBall 0 Rv)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (prod_mono_left (subset_univ _))) (hg.2.2 t ht)
    have hΨ_ball : ∀ z ∈ K₀, ∀ t ∈ Icc 0 T, ‖(Ψ t z).1‖ ≤ Rx + t * Rv ∧ ‖(Ψ t z).2‖ ≤ Rv := by
      intro z hz t ht
      have hz_x : ‖z.1‖ ≤ Rx := by simpa [K₀, Metric.mem_closedBall] using hz.1
      have hz_v : ‖z.2‖ ≤ Rv := by simpa [K₀, Metric.mem_closedBall] using hz.2
      have hzc := ODE.continuous_nonautonomousFlow_right _ hv_c hv_l hv_b 0 z
      have hzd (s : ℝ) := ODE.hasDerivAt_nonautonomousFlow _ hv_c hv_l hv_b 0 s z
      have hV_le : ∀ s ∈ Icc 0 T, ‖(Ψ s z).2‖ ≤ Rv := by
        intro s hs; by_contra hgt; push Not at hgt
        have hs_pos : 0 < s := lt_of_le_of_ne hs.1 fun h0 ↦ by
          subst h0; simp [Ψ, nextFlow] at hgt; linarith
        set φ : ℝ → ℝ := fun u ↦ ‖(Ψ u z).2‖ ^ 2
        have hφ_cont : Continuous φ := (continuous_norm.comp (continuous_snd.comp hzc)).pow 2
        set S : Set ℝ := {u ∈ Icc 0 s | φ u ≤ Rv ^ 2}
        have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hs.1⟩, by
          dsimp only [φ]; simp only [Ψ, nextFlow, ODE.nonautonomousFlow_self]
          exact pow_le_pow_left₀ (norm_nonneg _) hz_v 2⟩
        have hS_bdd : BddAbove S := ⟨s, fun _ hu ↦ hu.1.2⟩
        set s₀ : ℝ := sSup S
        have hs₀_mem : s₀ ∈ S :=
          (isClosed_Icc.inter (isClosed_le hφ_cont continuous_const)).csSup_mem hS_ne hS_bdd
        have hlt2 : Rv ^ 2 < φ s := pow_lt_pow_left₀ hgt hRv_pos.le (by norm_num)
        have hs₀_lt : s₀ < s := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by linarith [heq ▸ hs₀_mem.2]
        have hgt_on : ∀ u ∈ Ioc s₀ s, Rv ^ 2 < φ u := fun u hu ↦ by
          by_contra hle; push Not at hle
          exact hu.1.not_ge (le_csSup hS_bdd ⟨⟨hs₀_mem.1.1.trans hu.1.le, hu.2⟩, hle⟩)
        have hne_s₀ : (𝓝[Ioc s₀ s] s₀).NeBot := by
          rw [nhdsWithin_Ioc_eq_nhdsGT hs₀_lt]; infer_instance
        have hφ_s₀ : φ s₀ = Rv ^ 2 := le_antisymm hs₀_mem.2 (ge_of_tendsto
          ((hφ_cont.continuousAt (x := s₀)).tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_iff.mpr (.of_forall fun u hu ↦ (hgt_on u hu).le)))
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ
          (fun u ↦ 2 * inner ℝ (Ψ u z).2 (shearDampedField (A_of g) γ u (Ψ u z)).2) hs₀_lt
          hφ_cont.continuousOn fun u _ ↦
            ((ContinuousLinearMap.snd ℝ (Space d) (Space d)).hasFDerivAt.comp_hasDerivAt u
              (hzd u)).norm_sq
        have hcIcc : c ∈ Icc 0 T := ⟨hs₀_mem.1.1.trans hc_mem.1.le, hc_mem.2.le.trans hs.2⟩
        have hVc_gt : Rv < ‖(Ψ c z).2‖ :=
          lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (hgt_on c ⟨hc_mem.1, hc_mem.2.le⟩)
        have hvel_int : Integrable Prod.snd (g c : Measure (PhaseSpace d)) :=
          Integrable.of_bound continuous_snd.aestronglyMeasurable Rv
            (by filter_upwards [ae_iff.mpr (hsupp_v c hcIcc)] with p hp; simpa using hp)
        have hderiv_eq : (shearDampedField (A_of g) γ c (Ψ c z)).2 =
            topCuckerSmaleField K (spatialMarginal (g c : Measure (PhaseSpace d)))
              (g c : Measure (PhaseSpace d)) (radialProj RxT (Ψ c z).1) (Ψ c z).2 := by
          rw [shearDampedField_def,
            topCuckerSmaleField_eq_topAvgVelocityField_sub_smul_of_continuousOn
              (hp.2.2.2 c hcIcc) hvel_int hK.2.2.1.continuousOn _ _, hK.2.2.2]
          dsimp only [A_of]; rw [hclampT_eq hcIcc]
        have hdiss := inner_topCuckerSmaleField_le_excess hK hRv_pos.le (hsupp_v c hcIcc)
          (radialProj RxT (Ψ c z).1) (Ψ c z).2 hVc_gt
        simp only [sub_self, max_self, mul_zero] at hdiss
        rw [hderiv_eq] at hc_eq
        have hpos_slope : 0 < (φ s - φ s₀) / (s - s₀) :=
          div_pos (by linarith) (sub_pos.mpr hs₀_lt)
        linarith
      have hX_le := norm_sub_le_integral_of_hasDerivAt
        (continuous_fst.comp hzc).continuousOn (continuous_snd.comp hzc).continuousOn
        (fun s _ ↦ (ContinuousLinearMap.fst ℝ (Space d) (Space d)).hasFDerivAt.comp_hasDerivAt s
          (hzd s)) hV_le t ht
      change ‖(Ψ t z).1‖ ≤ ‖(Ψ 0 z).1‖ + t * Rv at hX_le
      have h0 : (Ψ 0 z).1 = z.1 := by simp [Ψ, nextFlow]
      rw [h0] at hX_le
      exact ⟨hX_le.trans (by linarith), hV_le t ht⟩
    have hg'_cont : Continuous g' :=
      ProbabilityMeasure.continuous_map_of_ae_continuous f₀
        (fun t ↦ (hΨ_meas t).aemeasurable)
        (.of_forall fun z ↦ ODE.continuous_nonautonomousFlow_right _ hv_c hv_l hv_b 0 z)
    have hg'_dens : ∀ t ∈ Icc 0 T, HasBoundedDensity (g' t : Measure (PhaseSpace d)) M_f := by
      intro t ht; dsimp only [g']; rw [ProbabilityMeasure.toMeasure_map]
      refine hasBoundedDensity_mono ?_
        (hasBoundedDensity_map_shearDampedFlow hp.1 hp.2.1 hv_c hv_l hv_b hf₀_dens ht.1)
      dsimp only [M_f]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2
          (mul_nonneg (Nat.cast_nonneg d) hγ_pos.le))) hM₀_pos.le
    have hg'_supp : ∀ t ∈ Icc 0 T,
        (g' t : Measure (PhaseSpace d))
          (Metric.closedBall 0 RxT ×ˢ Metric.closedBall 0 Rv)ᶜ = 0 := by
      intro t ht; dsimp only [g']; rw [ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (hΨ_meas t)
          (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).measurableSet.compl]
      refine measure_mono_null (t := K₀ᶜ) (fun z hz hzk ↦ hz ?_) hf₀_K₀
      have hb := hΨ_ball z hzk t ht
      refine ⟨?_, by rw [Metric.mem_closedBall, dist_zero_right]; exact hb.2⟩
      rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [RxT]; nlinarith [ht.2, hRv_pos]
    exact ⟨hΨ_meas, hΨ_cont, hΨ_ball, hg'_cont.continuousOn, hg'_dens, hg'_supp⟩
  -- Recursive Picard sequence packaged as opaque FVars to prevent `Nat.rec` unfolding
  have hadm0 : Admissible (fun _ ↦ f₀) := ⟨continuousOn_const,
    fun _ _ ↦ hasBoundedDensity_mono
      (le_mul_of_one_le_right hM₀_pos.le (Real.one_le_exp (by positivity))) hf₀_dens,
    fun _ _ ↦ measure_mono_null (compl_subset_compl.mpr (prod_mono
      (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right (by positivity)))
      subset_rfl)) hf₀_supp⟩
  obtain ⟨Φ_n, g_n, hg_adm, hΦ0, hgn_succ, hΦ_meas, hΦ_cont, hΦ_ball, hg_map, hΦ_succ⟩ :
      ∃ (Φ_n : ℕ → ℝ → PhaseSpace d → PhaseSpace d)
        (g_n : ℕ → ℝ → ProbabilityMeasure (PhaseSpace d))
        (hg_adm : ∀ n, Admissible (g_n n)),
        (∀ t z, Φ_n 0 t z = z) ∧
        (∀ n t, g_n (n + 1) t = f₀.map (Φ_n (n + 1) t)) ∧
        (∀ n t, Measurable (Φ_n n t)) ∧
        (∀ n, Continuous fun q : ℝ × PhaseSpace d ↦ Φ_n n q.1 q.2) ∧
        (∀ n, ∀ z ∈ K₀, ∀ t ∈ Icc 0 T, ‖(Φ_n n t z).1‖ ≤ Rx + t * Rv ∧ ‖(Φ_n n t z).2‖ ≤ Rv) ∧
        (∀ n, ∀ t ∈ Icc 0 T,
          (g_n n t : Measure (PhaseSpace d)) = (f₀ : Measure (PhaseSpace d)).map (Φ_n n t)) ∧
        (∀ n, Φ_n (n + 1) = nextFlow (g_n n) (hg_adm n)) := by
    let picard : ℕ →
        { p : (ℝ → PhaseSpace d → PhaseSpace d) × (ℝ → ProbabilityMeasure (PhaseSpace d)) //
          (∀ t, Measurable (p.1 t)) ∧
          Continuous (fun q : ℝ × PhaseSpace d ↦ p.1 q.1 q.2) ∧
          (∀ z ∈ K₀, ∀ t ∈ Icc 0 T, ‖(p.1 t z).1‖ ≤ Rx + t * Rv ∧ ‖(p.1 t z).2‖ ≤ Rv) ∧
          (∀ t ∈ Icc 0 T,
            (p.2 t : Measure (PhaseSpace d)) = (f₀ : Measure (PhaseSpace d)).map (p.1 t)) ∧
          Admissible p.2 } :=
      Nat.rec
        ⟨(fun _ z ↦ z, fun _ ↦ f₀),
          fun _ ↦ measurable_id,
          continuous_snd,
          fun z hz t ht ↦ ⟨(by simpa [K₀, Metric.mem_closedBall] using hz.1 : ‖z.1‖ ≤ Rx).trans
            (by nlinarith [ht.1, hRv_pos]),
            by simpa [K₀, Metric.mem_closedBall] using hz.2⟩,
          fun _ _ ↦ Measure.map_id.symm,
          hadm0⟩
        (fun _ prev ↦
          let Ψ := nextFlow prev.1.2 prev.2.2.2.2.2
          let hp := hnext_props prev.2.2.2.2.2
          ⟨(Ψ, fun t ↦ f₀.map (Ψ t)), hp.1, hp.2.1, hp.2.2.1,
            fun _ _ ↦ ProbabilityMeasure.toMeasure_map f₀, hp.2.2.2⟩)
    exact ⟨fun n ↦ (picard n).1.1, fun n ↦ (picard n).1.2, fun n ↦ (picard n).2.2.2.2.2,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun n ↦ (picard n).2.1, fun n ↦ (picard n).2.2.1,
      fun n ↦ (picard n).2.2.2.1, fun n ↦ (picard n).2.2.2.2.1, fun _ ↦ rfl⟩
  have hstep_factorial : ∀ (n : ℕ), ∀ t ∈ Icc 0 T, ∀ z ∈ K₀,
      dist (Φ_n (n + 1) t z) (Φ_n n t z) ≤ M_0 * (C_star * t) ^ n / (n.factorial : ℝ) := by
    intro n; induction n with
    | zero =>
        intro t ht z hz
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
        have hb1 := hΦ_ball 1 z hz t ht
        have hb0 := hΦ_ball 0 z hz t ht
        have hx1 : ‖(Φ_n 1 t z).1‖ ≤ RxT :=
          hb1.1.trans (by dsimp only [RxT]; nlinarith [ht.2, hRv_pos])
        have hx0 : ‖(Φ_n 0 t z).1‖ ≤ RxT :=
          hb0.1.trans (by dsimp only [RxT]; nlinarith [ht.2, hRv_pos])
        rw [Prod.dist_eq]
        refine max_le ?_ ?_
        · calc dist (Φ_n 1 t z).1 (Φ_n 0 t z).1 ≤ ‖(Φ_n 1 t z).1‖ + ‖(Φ_n 0 t z).1‖ :=
                dist_le_norm_add_norm _ _
            _ ≤ RxT + RxT := add_le_add hx1 hx0
            _ ≤ M_0 := by dsimp only [M_0]; linarith [le_max_left RxT Rv]
        · calc dist (Φ_n 1 t z).2 (Φ_n 0 t z).2 ≤ ‖(Φ_n 1 t z).2‖ + ‖(Φ_n 0 t z).2‖ :=
                dist_le_norm_add_norm _ _
            _ ≤ Rv + Rv := add_le_add hb1.2 hb0.2
            _ ≤ M_0 := by dsimp only [M_0]; linarith [le_max_right RxT Rv]
    | succ n ih =>
        intro t ht z hz
        have hp1 := hA_props (hg_adm (n + 1))
        have hp0 := hA_props (hg_adm n)
        let B_fn : ℝ → ℝ := fun s ↦ C_A * (M_0 * (C_star * max 0 s) ^ n / (n.factorial : ℝ))
        have hB_cont : Continuous B_fn := by dsimp only [B_fn]; fun_prop
        have hB_nn : ∀ s ∈ Icc 0 T, 0 ≤ B_fn s := fun s _ ↦ by
          dsimp only [B_fn]; positivity
        have hdiff : ∀ s ∈ Icc 0 T,
            ‖shearDampedField (A_of (g_n (n + 1))) γ s (Φ_n (n + 1) s z) -
              shearDampedField (A_of (g_n n)) γ s (Φ_n (n + 1) s z)‖ ≤ B_fn s := by
          intro s hs
          have hs0 : 0 ≤ s := hs.1
          rw [shearDampedField_def, shearDampedField_def, Prod.mk_sub_mk,
            Prod.norm_mk, sub_self, norm_zero, max_eq_right_iff.mpr (norm_nonneg _),
            sub_sub_sub_cancel_right]
          dsimp only [A_of]; rw [hclampT_eq hs]
          rw [hg_map (n + 1) s hs, hg_map n s hs]
          have hrad_mem : radialProj RxT (Φ_n (n + 1) s z).1 ∈ Metric.closedBall 0 RxT := by
            rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialProj_le hRxT_pos.le _
          have hbound_s := norm_topAvgVelocityField_map_sub_le hK hRxT_pos.le hM_ρ
            (by positivity) hf₀_supp (hΦ_meas (n + 1) s) (hΦ_meas n s)
            (fun w hw ↦ ⟨(hΦ_ball (n + 1) w hw s hs).1.trans
              (by dsimp only [RxT]; nlinarith [hs.2, hRv_pos]),
              (hΦ_ball (n + 1) w hw s hs).2⟩)
            (fun w hw ↦ ⟨(hΦ_ball n w hw s hs).1.trans
              (by dsimp only [RxT]; nlinarith [hs.2, hRv_pos]),
              (hΦ_ball n w hw s hs).2⟩)
            (fun w hw ↦ ih s hs w hw) (by
              rw [← hg_map (n + 1) s hs]; exact hp1.2.2.2 s hs) hrad_mem
          simpa [B_fn, max_eq_right hs.1] using hbound_s
        have hpert := dist_nonautonomousFlow_perturbation_integral_le
          (shearDampedField (A_of (g_n (n + 1))) γ) (shearDampedField (A_of (g_n n)) γ)
          (continuous_uncurry_shearDampedField hp1.1 γ) (lipschitzWith_shearDampedField γ hp1.2.1)
          (exists_norm_zero_le_shearDampedField γ hp1.2.2.1)
          (continuous_uncurry_shearDampedField hp0.1 γ) (lipschitzWith_shearDampedField γ hp0.2.1)
          (exists_norm_zero_le_shearDampedField γ hp0.2.2.1)
          hB_cont hB_nn z (fun s hs ↦ by have h := hdiff s hs; rwa [hΦ_succ n] at h) t ht
        have hint_eq : (∫ s in (0 : ℝ)..t, B_fn s) =
            C_A * M_0 * C_star ^ n / (n.factorial : ℝ) * (t ^ (n + 1) / (n + 1 : ℝ)) := by
          have hcongr : ∫ s in (0 : ℝ)..t, B_fn s =
              ∫ s in (0 : ℝ)..t, (C_A * M_0 * C_star ^ n / (n.factorial : ℝ)) * s ^ n := by
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [Set.uIcc_of_le ht.1] at hs
            dsimp only [B_fn]; rw [max_eq_right hs.1, mul_pow]; ring
          rw [hcongr, intervalIntegral.integral_const_mul, integral_pow,
            zero_pow (Nat.succ_ne_zero n),
            sub_zero]
        have hpert' : dist (Φ_n (n + 2) t z) (Φ_n (n + 1) t z) ≤
            Real.exp ((L_flow : ℝ) * T) * ∫ s in (0 : ℝ)..t, B_fn s := by
          rw [hΦ_succ (n + 1), hΦ_succ n]; exact hpert
        have hcs : C_star ^ (n + 1) =
            (C_A * Real.exp ((L_flow : ℝ) * T)) * C_star ^ n := pow_succ' C_star n
        calc dist (Φ_n (n + 2) t z) (Φ_n (n + 1) t z)
            ≤ Real.exp ((L_flow : ℝ) * T) * ∫ s in (0 : ℝ)..t, B_fn s := hpert'
          _ = M_0 * (C_star * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
              rw [hint_eq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
                mul_pow C_star t (n + 1), hcs]
              simp only [div_eq_mul_inv, mul_inv]; ring
  -- Pointwise and uniform Cauchy convergence of Picard flows
  have hK₀_meas : MeasurableSet K₀ :=
    (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).measurableSet
  let Φ_ext (n : ℕ) (t : ℝ) (z : PhaseSpace d) : PhaseSpace d :=
    if z ∈ K₀ then Φ_n n t z else z
  have hΦ_ext_on {w : PhaseSpace d} (hw : w ∈ K₀) (k : ℕ) (u : ℝ) :
      Φ_ext k u w = Φ_n k u w := by
    dsimp only [Φ_ext]; simp only [hw, ↓reduceIte]
  have hΦ_ext_meas (n : ℕ) (t : ℝ) : Measurable (Φ_ext n t) :=
    Measurable.ite hK₀_meas (hΦ_meas n t) measurable_id
  let d_nn (n : ℕ) : ℝ≥0 := ⟨M_0 * ((C_star * T) ^ n / (n.factorial : ℝ)), by positivity⟩
  let d_step (n : ℕ) : ℝ := (d_nn n : ℝ)
  have hd_sum : Summable d_step :=
    (Real.summable_pow_div_factorial (C_star * T)).mul_left M_0
  have hstep_global (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (z : PhaseSpace d) :
      dist (Φ_ext n t z) (Φ_ext (n + 1) t z) ≤ d_step n := by
    rw [dist_comm]
    dsimp only [Φ_ext]
    split_ifs with hz
    · change dist (Φ_n (n + 1) t z) (Φ_n n t z) ≤ M_0 * ((C_star * T) ^ n / (n.factorial : ℝ))
      calc dist (Φ_n (n + 1) t z) (Φ_n n t z)
          ≤ M_0 * (C_star * t) ^ n / (n.factorial : ℝ) := hstep_factorial n t ht z hz
        _ ≤ M_0 * (C_star * T) ^ n / (n.factorial : ℝ) := by
            gcongr
            · exact mul_nonneg hCstar_pos.le ht.1
            · exact ht.2
        _ = M_0 * ((C_star * T) ^ n / (n.factorial : ℝ)) := mul_div_assoc _ _ _
    · rw [dist_self]; exact (d_nn n).coe_nonneg
  let E_tail (n : ℕ) : ℝ := ∑' m : ℕ, d_step (n + m)
  have hE_tendsto : Tendsto E_tail atTop (𝓝 0) := by
    have heq : E_tail = fun n : ℕ ↦ ((∑' m : ℕ, d_nn (m + n) : ℝ≥0) : ℝ) := by
      ext n; dsimp only [E_tail, d_step]
      rw [NNReal.coe_tsum]
      exact tsum_congr fun m ↦ by rw [add_comm]
    have h0_coe : ((0 : ℝ≥0) : ℝ) = 0 := NNReal.coe_zero
    rw [heq, ← h0_coe]
    exact (NNReal.continuous_coe.tendsto 0).comp (NNReal.tendsto_sum_nat_add d_nn)
  let Φ_lim (t : ℝ) (z : PhaseSpace d) : PhaseSpace d :=
    if t ∈ Icc 0 T then limUnder atTop (fun n ↦ Φ_ext n t z) else z
  have hlim_pt {t : ℝ} (ht : t ∈ Icc 0 T) (z : PhaseSpace d) :
      Tendsto (fun n ↦ Φ_ext n t z) atTop (𝓝 (Φ_lim t z)) := by
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_dist_le_of_summable d_step (fun n ↦ hstep_global n ht z) hd_sum)
    have hlim_eq : Φ_lim t z = y := by
      simp only [Φ_lim, ht, ↓reduceIte]; exact hy.limUnder_eq
    rwa [hlim_eq]
  have hdist_tail (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (z : PhaseSpace d) :
      dist (Φ_ext n t z) (Φ_lim t z) ≤ E_tail n :=
    dist_le_tsum_of_dist_le_of_tendsto d_step (fun k ↦ hstep_global k ht z) hd_sum
      (hlim_pt ht z) n
  have hΦ_lim_zero (z : PhaseSpace d) : Φ_lim 0 z = z := by
    have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have hconst : ∀ n : ℕ, Φ_ext n 0 z = z := fun n ↦ by
      dsimp only [Φ_ext]
      split_ifs with hz
      · rcases n with _ | k
        · exact hΦ0 0 z
        · rw [hΦ_succ k]; simp [nextFlow]
      · rfl
    exact tendsto_nhds_unique (hlim_pt h0_mem z) (by simp_rw [hconst]; exact tendsto_const_nhds)
  have hΦ_lim_meas {t : ℝ} (ht : t ∈ Icc 0 T) : Measurable (Φ_lim t) :=
    measurable_of_tendsto_metrizable (fun n ↦ hΦ_ext_meas n t)
      (tendsto_pi_nhds.mpr fun z ↦ hlim_pt ht z)
  have hΦ_lim_cont {z : PhaseSpace d} (hz : z ∈ K₀) :
      ContinuousOn (fun t ↦ Φ_lim t z) (Icc 0 T) := by
    have hunif : TendstoUniformlyOn (fun n t ↦ Φ_n n t z) (fun t ↦ Φ_lim t z) atTop (Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hE_tendsto ε hε
      refine eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
      have hEn_nn : 0 ≤ E_tail n := tsum_nonneg fun _ ↦ (d_nn _).coe_nonneg
      have hEn_lt : E_tail n < ε := by
        simpa [Real.dist_eq, abs_of_nonneg hEn_nn] using hN n hn
      calc dist (Φ_lim t z) (Φ_n n t z)
          = dist (Φ_ext n t z) (Φ_lim t z) := by
            rw [dist_comm]; simp only [Φ_ext, hz, ↓reduceIte]
        _ ≤ E_tail n := hdist_tail n ht z
        _ < ε := hEn_lt
    exact hunif.continuousOn (.of_forall fun n ↦
      ((hΦ_cont n).comp (continuous_id.prodMk continuous_const)).continuousOn)
  have hΦ_lim_ball {z : PhaseSpace d} (hz : z ∈ K₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
      ‖(Φ_lim t z).1‖ ≤ Rx + t * Rv ∧ ‖(Φ_lim t z).2‖ ≤ Rv := by
    have hclosed : IsClosed
        (Metric.closedBall (0 : Space d) (Rx + t * Rv) ×ˢ Metric.closedBall (0 : Space d) Rv) :=
      Metric.isClosed_closedBall.prod Metric.isClosed_closedBall
    have hmem := hclosed.mem_of_tendsto (hlim_pt ht z) (.of_forall fun n ↦ by
      simp only [Φ_ext, hz, ↓reduceIte, mem_prod, Metric.mem_closedBall, dist_zero_right]
      exact hΦ_ball n z hz t ht)
    simpa [Metric.mem_closedBall] using hmem
  -- Limit measure curve `f`
  let f : ℝ → ProbabilityMeasure (PhaseSpace d) := fun t ↦ f₀.map (Φ_lim (clampT t))
  have hf_map {t : ℝ} (ht : t ∈ Icc 0 T) :
      (f t : Measure (PhaseSpace d)) = (f₀ : Measure (PhaseSpace d)).map (Φ_lim t) := by
    dsimp only [f]; rw [hclampT_eq ht, ProbabilityMeasure.toMeasure_map]
  have hf0_eq : f 0 = f₀ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [hf_map ⟨le_rfl, hT.le⟩, show Φ_lim 0 = id from funext hΦ_lim_zero, Measure.map_id]
  have hf_cont_global : Continuous f :=
    ProbabilityMeasure.continuous_map_of_ae_continuous f₀
      (fun t ↦ (hΦ_lim_meas (hclampT_mem t)).aemeasurable)
      (by filter_upwards [ae_iff.mpr hf₀_supp] with z hz
          exact (hΦ_lim_cont hz).comp_continuous
            (continuous_const.max (continuous_id.min continuous_const)) hclampT_mem)
  have hf_dens_sharp : ∀ t ∈ Icc 0 T,
      HasBoundedDensity (f t : Measure (PhaseSpace d)) (M₀ * Real.exp ((d : ℝ) * γ * t)) := by
    intro t ht
    have hweak : Tendsto (fun k : ℕ ↦ g_n (k + 1) t) atTop (𝓝 (f t)) := by
      have heq_gn : (fun k : ℕ ↦ g_n (k + 1) t) = fun k : ℕ ↦ f₀.map (Φ_n (k + 1) t) :=
        funext fun k ↦ hgn_succ k t
      have hf_eq : f t = f₀.map (Φ_lim t) := by dsimp only [f]; rw [hclampT_eq ht]
      rw [heq_gn, hf_eq]
      refine tendsto_probabilityMeasure_map_of_tendsto_ae f₀
        (fun k ↦ (hΦ_meas (k + 1) t).aemeasurable) (hΦ_lim_meas ht).aemeasurable ?_
      filter_upwards [ae_iff.mpr hf₀_supp] with z hz
      exact ((hlim_pt ht z).comp (tendsto_add_atTop_nat 1)).congr fun k ↦
        hΦ_ext_on hz (k + 1) t
    refine hasBoundedDensity_tendsto hweak fun k ↦ ?_
    rw [hg_map (k + 1) t ht, hΦ_succ k]
    have hpk := hA_props (hg_adm k)
    exact hasBoundedDensity_map_shearDampedFlow hpk.1 hpk.2.1
      (continuous_uncurry_shearDampedField hpk.1 γ)
      (lipschitzWith_shearDampedField γ hpk.2.1)
      (exists_norm_zero_le_shearDampedField γ hpk.2.2.1) hf₀_dens ht.1
  have hf_supp_sharp : ∀ t ∈ Icc 0 T,
      (f t : Measure (PhaseSpace d))
        (Metric.closedBall 0 (Rx + t * Rv) ×ˢ Metric.closedBall 0 Rv)ᶜ = 0 := by
    intro t ht
    rw [hf_map ht, Measure.map_apply (hΦ_lim_meas ht)
      (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).measurableSet.compl]
    refine measure_mono_null (t := K₀ᶜ) (fun z hz hzk ↦ hz ?_) hf₀_K₀
    have hb := hΦ_lim_ball hzk ht
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hb.1,
      by rw [Metric.mem_closedBall, dist_zero_right]; exact hb.2⟩
  have hf_adm : Admissible f := ⟨hf_cont_global.continuousOn,
    fun t ht ↦ hasBoundedDensity_mono
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2
          (mul_nonneg (Nat.cast_nonneg d) hγ_pos.le))) hM₀_pos.le)
      (hf_dens_sharp t ht),
    fun t ht ↦ measure_mono_null (compl_subset_compl.mpr (prod_mono
      (Metric.closedBall_subset_closedBall (by dsimp only [RxT]; nlinarith [ht.2, hRv_pos]))
      subset_rfl)) (hf_supp_sharp t ht)⟩
  -- Fixed-point ODE identification `Φ_lim t z = nextFlow f hf_adm t z` on `K₀`
  have hpf := hA_props hf_adm
  have hΦ_lim_ode {z : PhaseSpace d} (hz : z ∈ K₀) :
      ∀ t ∈ Icc 0 T, Φ_lim t z = nextFlow f hf_adm t z := by
    let g_lim_int (s : ℝ) : PhaseSpace d :=
      shearDampedField (A_of f) γ s (Φ_lim (clampT s) z)
    have hg_lim_cont : Continuous g_lim_int :=
      (continuous_uncurry_shearDampedField hpf.1 γ).comp
        (continuous_id.prodMk ((hΦ_lim_cont hz).comp_continuous
          (continuous_const.max (continuous_id.min continuous_const)) hclampT_mem))
    have hint_id : ∀ t ∈ Icc 0 T, Φ_lim t z = z + ∫ s in (0 : ℝ)..t, g_lim_int s := by
      intro t ht
      have hseq_int (n : ℕ) : Φ_n (n + 1) t z = z +
          ∫ s in (0 : ℝ)..t, shearDampedField (A_of (g_n n)) γ s (Φ_n (n + 1) s z) := by
        rw [hΦ_succ n]
        exact ODE.nonautonomousFlow_eq_integral (shearDampedField (A_of (g_n n)) γ)
          (continuous_uncurry_shearDampedField (hA_props (hg_adm n)).1 γ)
          (lipschitzWith_shearDampedField γ (hA_props (hg_adm n)).2.1)
          (exists_norm_zero_le_shearDampedField γ (hA_props (hg_adm n)).2.2.1) 0 t z
      have hint_tendsto : Tendsto
          (fun n : ℕ ↦ ∫ s in (0 : ℝ)..t, shearDampedField (A_of (g_n n)) γ s (Φ_n (n + 1) s z))
          atTop (𝓝 (∫ s in (0 : ℝ)..t, g_lim_int s)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        let err_seq (n : ℕ) : ℝ := (C_A * E_tail n + (L_flow : ℝ) * E_tail (n + 1)) * T
        have herr_lim : Tendsto err_seq atTop (𝓝 0) := by
          have h1 := hE_tendsto.const_mul C_A
          have h2 := (hE_tendsto.comp (tendsto_add_atTop_nat 1)).const_mul (L_flow : ℝ)
          simpa [err_seq] using (h1.add h2).mul_const T
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp herr_lim ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have hEn0 : 0 ≤ E_tail n := tsum_nonneg fun _ ↦ (d_nn _).coe_nonneg
        have hEn1 : 0 ≤ E_tail (n + 1) := tsum_nonneg fun _ ↦ (d_nn _).coe_nonneg
        have herr_nn : 0 ≤ err_seq n := by dsimp only [err_seq]; positivity
        have herr_lt : err_seq n < ε := by
          simpa [Real.dist_eq, abs_of_nonneg herr_nn] using hN n hn
        have hpn := hA_props (hg_adm n)
        have hf_n_cont : Continuous (fun s ↦
            shearDampedField (A_of (g_n n)) γ s (Φ_n (n + 1) s z)) :=
          (continuous_uncurry_shearDampedField hpn.1 γ).comp
            (continuous_id.prodMk
              ((hΦ_cont (n + 1)).comp (continuous_id.prodMk continuous_const)))
        rw [dist_eq_norm, ← intervalIntegral.integral_sub (hf_n_cont.intervalIntegrable 0 t)
          (hg_lim_cont.intervalIntegrable 0 t)]
        have hpt_s : ∀ s ∈ Set.uIoc 0 t,
            ‖shearDampedField (A_of (g_n n)) γ s (Φ_n (n + 1) s z) - g_lim_int s‖ ≤
              C_A * E_tail n + (L_flow : ℝ) * E_tail (n + 1) := by
          intro s hs; rw [Set.uIoc_of_le ht.1] at hs
          have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
          dsimp only [g_lim_int]; rw [hclampT_eq hsIcc]
          have htri1 : ‖shearDampedField (A_of (g_n n)) γ s (Φ_n (n + 1) s z) -
              shearDampedField (A_of f) γ s (Φ_n (n + 1) s z)‖ ≤ C_A * E_tail n := by
            rw [shearDampedField_def, shearDampedField_def, Prod.mk_sub_mk, Prod.norm_mk,
              sub_self, norm_zero,
              max_eq_right_iff.mpr (norm_nonneg _), sub_sub_sub_cancel_right,
              norm_sub_rev]
            dsimp only [A_of]; rw [hclampT_eq hsIcc, hf_map hsIcc, hg_map n s hsIcc]
            have hrad_mem : radialProj RxT (Φ_n (n + 1) s z).1 ∈ Metric.closedBall 0 RxT := by
              rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialProj_le hRxT_pos.le _
            exact norm_topAvgVelocityField_map_sub_le hK hRxT_pos.le hM_ρ hEn0
              hf₀_supp (hΦ_lim_meas hsIcc) (hΦ_meas n s)
              (fun w hw ↦ ⟨(hΦ_lim_ball hw hsIcc).1.trans
                (by dsimp only [RxT]; nlinarith [hsIcc.2, hRv_pos]),
                (hΦ_lim_ball hw hsIcc).2⟩)
              (fun w hw ↦ ⟨(hΦ_ball n w hw s hsIcc).1.trans
                (by dsimp only [RxT]; nlinarith [hsIcc.2, hRv_pos]),
                (hΦ_ball n w hw s hsIcc).2⟩)
              (fun w hw ↦ by
                rw [dist_comm, ← hΦ_ext_on hw n s]; exact hdist_tail n hsIcc w)
              (by rw [← hf_map hsIcc]; exact hpf.2.2.2 s hsIcc) hrad_mem
          have htri2 : ‖shearDampedField (A_of f) γ s (Φ_n (n + 1) s z) -
              shearDampedField (A_of f) γ s (Φ_lim s z)‖ ≤ (L_flow : ℝ) * E_tail (n + 1) := by
            rw [← dist_eq_norm]
            refine ((lipschitzWith_shearDampedField γ hpf.2.1 s).dist_le_mul _ _).trans ?_
            rw [← hΦ_ext_on hz (n + 1) s]
            exact mul_le_mul_of_nonneg_left (hdist_tail (n + 1) hsIcc z) L_flow.coe_nonneg
          have htri_sum : ‖shearDampedField (A_of (g_n n)) γ s (Φ_n (n + 1) s z) -
              shearDampedField (A_of f) γ s (Φ_lim s z)‖ ≤
              ‖shearDampedField (A_of (g_n n)) γ s (Φ_n (n + 1) s z) -
                shearDampedField (A_of f) γ s (Φ_n (n + 1) s z)‖ +
              ‖shearDampedField (A_of f) γ s (Φ_n (n + 1) s z) -
                shearDampedField (A_of f) γ s (Φ_lim s z)‖ := by
            simpa only [sub_add_sub_cancel] using norm_add_le
              (shearDampedField (A_of (g_n n)) γ s (Φ_n (n + 1) s z) -
                shearDampedField (A_of f) γ s (Φ_n (n + 1) s z))
              (shearDampedField (A_of f) γ s (Φ_n (n + 1) s z) -
                shearDampedField (A_of f) γ s (Φ_lim s z))
          exact htri_sum.trans (add_le_add htri1 htri2)
        calc ‖∫ s in (0 : ℝ)..t,
                (shearDampedField (A_of (g_n n)) γ s (Φ_n (n + 1) s z) - g_lim_int s)‖
            ≤ (C_A * E_tail n + (L_flow : ℝ) * E_tail (n + 1)) * |t - 0| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hpt_s
          _ ≤ err_seq n := by
              rw [sub_zero, abs_of_nonneg ht.1]; dsimp only [err_seq]; gcongr; exact ht.2
          _ < ε := herr_lt
      have hlhs : Tendsto (fun n : ℕ ↦ Φ_n (n + 1) t z) atTop (𝓝 (Φ_lim t z)) :=
        ((hlim_pt ht z).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ hΦ_ext_on hz (n + 1) t
      have hrhs : Tendsto (fun n : ℕ ↦ z +
          ∫ s in (0 : ℝ)..t, shearDampedField (A_of (g_n n)) γ s (Φ_n (n + 1) s z))
          atTop (𝓝 (z + ∫ s in (0 : ℝ)..t, g_lim_int s)) :=
        tendsto_const_nhds.add hint_tendsto
      exact tendsto_nhds_unique hlhs (by simp_rw [hseq_int]; exact hrhs)
    have hderiv_Ioo : ∀ s ∈ Ioo 0 T,
        HasDerivAt (fun r ↦ Φ_lim r z)
          (shearDampedField (A_of f) γ s (Φ_lim s z)) s := fun s hs ↦ by
      have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
      have hd_rhs : HasDerivAt (fun r ↦ z + ∫ u in (0 : ℝ)..r, g_lim_int u) (g_lim_int s) s := by
        simpa using (intervalIntegral.integral_hasDerivAt_right (hg_lim_cont.intervalIntegrable 0 s)
          hg_lim_cont.stronglyMeasurable.stronglyMeasurableAtFilter
          hg_lim_cont.continuousAt).const_add z
      have hev : (fun r ↦ Φ_lim r z) =ᶠ[𝓝 s] fun r ↦ z + ∫ u in (0 : ℝ)..r, g_lim_int u := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
        exact hint_id r ⟨hr.1.le, hr.2.le⟩
      exact (hd_rhs.congr_of_eventuallyEq hev).congr_deriv (by
        dsimp only [g_lim_int]; rw [hclampT_eq hsIcc])
    have heq := eq_nonautonomousFlow_of_hasDerivAt_Ioo (shearDampedField (A_of f) γ)
      (continuous_uncurry_shearDampedField hpf.1 γ) (lipschitzWith_shearDampedField γ hpf.2.1)
      (exists_norm_zero_le_shearDampedField γ hpf.2.2.1) (hΦ_lim_cont hz) hderiv_Ioo
    intro t ht; simpa [nextFlow, hΦ_lim_zero z] using heq t ht
  -- Construct global flow `IsTopFlowSolution K f T Φ_glob` via Lemma 4.2
  have hf_eq_clamp (t : ℝ) : f t = f (clampT t) := by
    dsimp only [f]; rw [hclampT_eq (hclampT_mem t)]
  have hf_dens_Ici : ∀ t ≥ 0, HasBoundedDensity (f t : Measure (PhaseSpace d)) M_f := fun t _ ↦ by
    rw [hf_eq_clamp t]; exact hf_adm.2.1 (clampT t) (hclampT_mem t)
  have hf_supp_Ici : ∀ t ≥ 0,
      (f t : Measure (PhaseSpace d))
        (Metric.closedBall 0 RxT ×ˢ Metric.closedBall 0 Rv)ᶜ = 0 := fun t _ ↦ by
    rw [hf_eq_clamp t]; exact hf_adm.2.2 (clampT t) (hclampT_mem t)
  obtain ⟨Φ_glob, hΦ_glob, _⟩ := exists_unique_topFlowSolution hK hf_cont_global.continuousOn
    (r := fun _ ↦ M_f) (Rx := fun _ ↦ RxT) (Rv := fun _ ↦ Rv) continuousOn_const
    hRxT_pos.le hRv_pos.le (monotoneOn_const) (monotoneOn_const) hf_dens_Ici hf_supp_Ici hT
  have hΦ_glob_eq_lim {z : PhaseSpace d} (hz : z ∈ K₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
      Φ_glob t z = Φ_lim t z := by
    have hv_c := continuous_uncurry_shearDampedField hpf.1 γ
    have hv_l := lipschitzWith_shearDampedField γ hpf.2.1
    have hv_b := exists_norm_zero_le_shearDampedField γ hpf.2.2.1
    let ζ : ℝ → PhaseSpace d := fun s ↦ nextFlow f hf_adm s z
    have hζ_cont : Continuous ζ := ODE.continuous_nonautonomousFlow_right _ hv_c hv_l hv_b 0 z
    have hζ_deriv (s : ℝ) := ODE.hasDerivAt_nonautonomousFlow _ hv_c hv_l hv_b 0 s z
    have hsupp_vf (s : ℝ) (hs : s ∈ Icc 0 T) :
        (f s : Measure (PhaseSpace d)) (Set.univ ×ˢ Metric.closedBall 0 Rv)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (prod_mono_left (subset_univ _))) (hf_adm.2.2 s hs)
    have hζ_top : ∀ s ∈ Ioo 0 T,
        HasDerivAt (fun r ↦ (ζ r).1) (ζ s).2 s ∧
        HasDerivAt (fun r ↦ (ζ r).2)
          (topCuckerSmaleField K (spatialMarginal (f s : Measure (PhaseSpace d)))
            (f s : Measure (PhaseSpace d)) (ζ s).1 (ζ s).2) s := fun s hs ↦ by
      have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
      have hvel_int : Integrable Prod.snd (f s : Measure (PhaseSpace d)) :=
        Integrable.of_bound continuous_snd.aestronglyMeasurable Rv
          (by filter_upwards [ae_iff.mpr (hsupp_vf s hsIcc)] with p hp; simpa using hp)
      refine ⟨(ContinuousLinearMap.fst ℝ (Space d) (Space d)).hasFDerivAt.comp_hasDerivAt s
          (hζ_deriv s),
        ((ContinuousLinearMap.snd ℝ (Space d) (Space d)).hasFDerivAt.comp_hasDerivAt s
          (hζ_deriv s)).congr_deriv ?_⟩
      change (shearDampedField (A_of f) γ s (ζ s)).2 = _
      rw [shearDampedField_def, topCuckerSmaleField_eq_topAvgVelocityField_sub_smul_of_continuousOn
        (hpf.2.2.2 s hsIcc) hvel_int hK.2.2.1.continuousOn (ζ s).1 (ζ s).2, hK.2.2.2]
      have hnorm_x : ‖(ζ s).1‖ ≤ RxT := by
        dsimp only [ζ]; rw [← hΦ_lim_ode hz s hsIcc]
        exact (hΦ_lim_ball hz hsIcc).1.trans (by dsimp only [RxT]; nlinarith [hsIcc.2, hRv_pos])
      dsimp only [A_of]; rw [hclampT_eq hsIcc, radialProj_eq_self hnorm_x]
    have heq := eq_topFlowSolution_of_hasDerivAt_Ioo hK hf_adm.1 hT.le hMf_pos.le hRxT_pos.le
      hRv_pos.le hf_adm.2.1 hf_adm.2.2 hΦ_glob
      (continuous_fst.comp hζ_cont).continuousOn (continuous_snd.comp hζ_cont).continuousOn
      (fun s hs ↦ (hζ_top s hs).1) (fun s hs ↦ (hζ_top s hs).2) t ht
    have hζ0 : ζ 0 = z := by simp [ζ, nextFlow]
    simp only [Function.comp_apply, Prod.mk.eta, hζ0] at heq
    exact heq.symm.trans (hΦ_lim_ode hz t ht).symm
  have hf_map_glob : ∀ t ∈ Icc 0 T,
      (f t : Measure (PhaseSpace d)) = (f₀ : Measure (PhaseSpace d)).map (Φ_glob t) := by
    intro t ht; rw [hf_map ht]
    refine Measure.map_congr ?_
    filter_upwards [ae_iff.mpr hf₀_supp] with z hz using (hΦ_glob_eq_lim hz ht).symm
  have hf_weak : IsWeakTopCuckerSmaleSol K f₀ f T :=
    (isWeakTopCuckerSmaleSol_iff_map K f₀ f T).mpr
      ⟨hf0_eq, Φ_glob, hΦ_glob.isTopFlowSolutionAE, hf_map_glob⟩
  exact ⟨f, hf_weak, hf_cont_global.continuousOn, hf_dens_sharp, hf_supp_sharp,
    ⟨Φ_glob, hΦ_glob, hf_map_glob⟩⟩

end GlobalWellPosedness

end Papers.arxiv_2110_08099
end
