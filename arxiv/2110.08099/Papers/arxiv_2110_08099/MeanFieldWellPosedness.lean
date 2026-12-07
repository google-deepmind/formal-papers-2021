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

public import Papers.arxiv_2110_08099.AgentCounterexample
public import Papers.arxiv_2110_08099.MeanFieldExistence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Global Well-Posedness of the Mean-Field Equation in $L^\infty$ (Theorem 4.1)

This module completes Theorem 4.1 (``) of Benedetto–Caglioti–Rossi
(`arXiv:2110.08099v2`, `main.tex:1041-1088`), proving uniqueness of bounded-density weak solutions
$f \in C_w([0, T]; L^\infty(\mathbb{R}^d \times \mathbb{R}^d))$ to the topological Cucker–Smale
PDE, combining existence (`MeanFieldExistence`) and uniqueness into
`exists_unique_weakTopCuckerSmaleSol`, and providing a concrete joint non-vacuity witness in every
dimension $d \ge 1$.

## Main declarations

* Theorem 4.1 (``, ``):
  `exists_unique_weakTopCuckerSmaleSol`.
* Joint non-vacuity witness: `standingKernelAssumptions_erratumKernel`,
  `exists_weakTopCuckerSmaleSol_witness`.

## Source correspondence

* Section 4 (`main.tex:1041-1088`, ``, ``):
  `Papers.arxiv_2110_08099.exists_unique_weakTopCuckerSmaleSol`.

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
    (hf₀_supp : (f₀ : Measure (PhaseSpace d))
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

section GlobalWellPosedness

private lemma unique_weakTopCuckerSmaleSol {d : ℕ} [NeZero d]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    (f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    {M₀ Rx Rv T : ℝ} (hT : 0 < T)
    (hf₀_dens : HasBoundedDensity
      (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) M₀)
    (hf₀_supp : (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0)
    {f g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {M_f' R_f' M_g R_g : ℝ}
    (hf_sol : IsWeakTopCuckerSmaleSol K f₀ f T) (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hf_dens : ∀ t ∈ Set.Icc 0 T,
      HasBoundedDensity (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) M_f')
    (hf_supp : ∀ t ∈ Set.Icc 0 T,
      (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall 0 R_f' ×ˢ Metric.closedBall 0 R_f')ᶜ = 0)
    (hg_sol : IsWeakTopCuckerSmaleSol K f₀ g T) (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hg_dens : ∀ t ∈ Set.Icc 0 T,
      HasBoundedDensity (g t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) M_g)
    (hg_supp : ∀ t ∈ Set.Icc 0 T,
      (g t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall 0 R_g ×ˢ Metric.closedBall 0 R_g)ᶜ = 0) :
    ∀ t ∈ Set.Icc 0 T, g t = f t := by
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
  let Admissible (h : ℝ → ProbabilityMeasure (PhaseSpace d)) : Prop :=
    ContinuousOn h (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, HasBoundedDensity (h t : Measure (PhaseSpace d)) M_f) ∧
    (∀ t ∈ Icc 0 T,
      (h t : Measure (PhaseSpace d)) (Metric.closedBall 0 RxT ×ˢ Metric.closedBall 0 Rv)ᶜ = 0)
  let A_of (h : ℝ → ProbabilityMeasure (PhaseSpace d)) (t : ℝ) (x : Space d) : Space d :=
    topAvgVelocityField K (spatialMarginal (h (clampT t) : Measure (PhaseSpace d)))
      (h (clampT t) : Measure (PhaseSpace d)) (radialProj RxT x)
  have hflow_rep {h : ℝ → ProbabilityMeasure (PhaseSpace d)} {M_h R_h : ℝ}
      (hh_sol : IsWeakTopCuckerSmaleSol K f₀ h T) (hh_cont : ContinuousOn h (Icc 0 T))
      (hh_dens : ∀ t ∈ Icc 0 T, HasBoundedDensity (h t : Measure (PhaseSpace d)) M_h)
      (hh_supp : ∀ t ∈ Icc 0 T,
        (h t : Measure (PhaseSpace d)) (Metric.closedBall 0 R_h ×ˢ Metric.closedBall 0 R_h)ᶜ = 0) :
      ∃ (Ψ : ℝ → PhaseSpace d → PhaseSpace d)
        (hc : Continuous (uncurry (shearDampedField (A_of h) γ)))
        (hl : ∀ s, LipschitzWith L_flow (shearDampedField (A_of h) γ s))
        (hb : ∃ M, ∀ s, ‖shearDampedField (A_of h) γ s 0‖ ≤ M),
        (∀ s, Measurable (Ψ s)) ∧
        (∀ z ∈ K₀, ∀ t ∈ Icc 0 T, ‖(Ψ t z).1‖ ≤ RxT ∧ ‖(Ψ t z).2‖ ≤ Rv) ∧
        (∀ t ∈ Icc 0 T, HasBoundedDensity (spatialMarginal (h t : Measure (PhaseSpace d))) M_ρ) ∧
        (∀ t ∈ Icc 0 T,
          (h t : Measure (PhaseSpace d)) = (f₀ : Measure (PhaseSpace d)).map (Ψ t)) ∧
        Ψ = fun t z ↦ ODE.nonautonomousFlow (shearDampedField (A_of h) γ) hc hl hb 0 t z := by
    have hh_sharp := support_and_density_of_isWeakTopCuckerSmaleSol hK hT hf₀_dens hf₀_supp
      hh_sol hh_cont hh_dens hh_supp
    have hh_adm : Admissible h := ⟨hh_cont,
      fun t ht ↦ hasBoundedDensity_mono
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2
            (mul_nonneg (Nat.cast_nonneg d) hγ_pos.le))) hM₀_pos.le)
        (hh_sharp t ht).1,
      fun t ht ↦ measure_mono_null (compl_subset_compl.mpr (prod_mono
        (Metric.closedBall_subset_closedBall (by dsimp only [RxT]; nlinarith [ht.2, hRv_pos]))
        subset_rfl)) (hh_sharp t ht).2⟩
    have hsupp_v (t : ℝ) (ht : t ∈ Icc 0 T) :
        (h t : Measure (PhaseSpace d)) (Set.univ ×ˢ Metric.closedBall 0 Rv)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (prod_mono_left (subset_univ _))) (hh_adm.2.2 t ht)
    have hρ_h (t : ℝ) (ht : t ∈ Icc 0 T) :
        HasBoundedDensity (spatialMarginal (h t : Measure (PhaseSpace d))) M_ρ := by
      have h1 := hasBoundedDensity_spatialMarginal (hsupp_v t ht) (hh_adm.2.1 t ht)
      rwa [volume_real_closedBall_euclidean d 0 hRv_pos.le, ← mul_assoc] at h1
    have hA_cont : Continuous (uncurry (A_of h)) :=
      (continuousOn_topAvgVelocityField hK hh_adm.1 hMf_pos.le hRxT_pos.le hRv_pos.le
        hh_adm.2.1 hh_adm.2.2).comp_continuous
        (((continuous_const.max (continuous_id.min continuous_const)).comp continuous_fst).prodMk
          ((lipschitzWith_radialProj hRxT_pos.le).continuous.comp continuous_snd))
        fun q ↦ ⟨hclampT_mem q.1, trivial⟩
    have hA_lip (s : ℝ) : LipschitzWith L_A (A_of h s) := by
      have hlip_on := lipschitzOnWith_topAvgVelocityField_closedBall hK hM_ρ hRxT_pos.le
        hRv_pos.le hRxT_pos.le (hρ_h _ (hclampT_mem s)) (hh_adm.2.2 _ (hclampT_mem s))
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      have hx : radialProj RxT x ∈ Metric.closedBall 0 RxT := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialProj_le hRxT_pos.le x
      have hy : radialProj RxT y ∈ Metric.closedBall 0 RxT := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialProj_le hRxT_pos.le y
      exact (hlip_on.dist_le_mul _ hx _ hy).trans (mul_le_mul_of_nonneg_left
        (by simpa using (lipschitzWith_radialProj hRxT_pos.le).dist_le_mul x y) L_A.coe_nonneg)
    have hA_bnd : ∃ B, ∀ s, ‖A_of h s 0‖ ≤ B := ⟨K 0 * Rv, fun s ↦ by
      have hb0 := norm_topCuckerSmaleField_le K
        (ρ := spatialMarginal (h (clampT s) : Measure (PhaseSpace d)))
        (hsupp_v _ (hclampT_mem s)) (fun z hz ↦ ⟨hK.nonneg hz, hK.le_zero hz⟩)
        (radialProj RxT 0) 0
      simpa [topCuckerSmaleField_def, topAvgVelocityField_def, A_of] using hb0⟩
    have hc := continuous_uncurry_shearDampedField hA_cont γ
    have hl := lipschitzWith_shearDampedField γ hA_lip
    have hb := exists_norm_zero_le_shearDampedField γ hA_bnd
    obtain ⟨Ψ, hΨ_eq⟩ : ∃ Ψ : ℝ → PhaseSpace d → PhaseSpace d,
        Ψ = fun t z ↦ ODE.nonautonomousFlow (shearDampedField (A_of h) γ) hc hl hb 0 t z :=
      ⟨_, rfl⟩
    have hΨ_meas (s : ℝ) : Measurable (Ψ s) := by
      rw [hΨ_eq]
      exact (ODE.lipschitzWith_nonautonomousFlow _ hc hl hb 0 s).continuous.measurable
    obtain ⟨_, Φ_h, hΦh_ae, hmap_Φh⟩ := (isWeakTopCuckerSmaleSol_iff_map K f₀ h T).mp hh_sol
    have hae : ∀ᵐ z ∂(f₀ : Measure (PhaseSpace d)), ∀ t ∈ Icc 0 T, Φ_h t z = Ψ t z := by
      filter_upwards [ae_iff.mpr hf₀_supp, hΦh_ae.2] with z hz ⟨h0, hcont_z, hderiv_z⟩
      have hz_x : ‖z.1‖ ≤ Rx := by simpa [K₀, Metric.mem_closedBall] using hz.1
      have hz_v : ‖z.2‖ ≤ Rv := by simpa [K₀, Metric.mem_closedBall] using hz.2
      have hbnd_z := apriori_topTrajectory_bound hK hRv_pos.le hsupp_v
        (continuous_fst.comp_continuousOn hcont_z) (continuous_snd.comp_continuousOn hcont_z)
        (fun s hs ↦ (hderiv_z s hs).1) (fun s hs ↦ (hderiv_z s hs).2)
      have hode : ∀ s ∈ Ioo 0 T,
          HasDerivAt (fun r ↦ Φ_h r z) (shearDampedField (A_of h) γ s (Φ_h s z)) s :=
        fun s hs ↦ by
          have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
          have hvel_int : Integrable Prod.snd (h s : Measure (PhaseSpace d)) :=
            Integrable.of_bound continuous_snd.aestronglyMeasurable Rv
              (by filter_upwards [ae_iff.mpr (hsupp_v s hsIcc)] with p hp; simpa using hp)
          refine (hderiv_z s hs).1.prodMk ((hderiv_z s hs).2.congr_deriv ?_)
          rw [topCuckerSmaleField_eq_topAvgVelocityField_sub_smul_of_continuousOn
            (hρ_h s hsIcc) hvel_int hK.2.2.1.continuousOn (Φ_h s z).1 (Φ_h s z).2, hK.2.2.2]
          have hnx : ‖(Φ_h s z).1‖ ≤ RxT := by
            have hb2 := (hbnd_z s hsIcc).2
            change ‖(Φ_h s z).1‖ ≤ ‖(Φ_h 0 z).1‖ + T * max ‖(Φ_h 0 z).2‖ Rv at hb2
            rw [h0] at hb2
            exact hb2.trans (add_le_add hz_x
              (mul_le_mul_of_nonneg_left (max_le hz_v le_rfl) hT.le))
          dsimp only [A_of]; rw [hclampT_eq hsIcc, radialProj_eq_self hnx]
      have heq := eq_nonautonomousFlow_of_hasDerivAt_Ioo (shearDampedField (A_of h) γ)
        hc hl hb hcont_z hode
      intro t ht
      have ht_eq := heq t ht
      rw [h0] at ht_eq
      rwa [congrFun (congrFun hΨ_eq t) z]
    have hmap_Ψ : ∀ t ∈ Icc 0 T,
        (h t : Measure (PhaseSpace d)) = (f₀ : Measure (PhaseSpace d)).map (Ψ t) := by
      intro t ht; rw [hmap_Φh t ht]
      exact Measure.map_congr (hae.mono fun z hz ↦ hz t ht)
    have hΨ_ball : ∀ z ∈ K₀, ∀ t ∈ Icc 0 T, ‖(Ψ t z).1‖ ≤ RxT ∧ ‖(Ψ t z).2‖ ≤ Rv := by
      intro z hz t ht
      have hz_x : ‖z.1‖ ≤ Rx := by simpa [K₀, Metric.mem_closedBall] using hz.1
      have hz_v : ‖z.2‖ ≤ Rv := by simpa [K₀, Metric.mem_closedBall] using hz.2
      let ζ : ℝ → PhaseSpace d := fun s ↦ Ψ s z
      have hζ_cont : Continuous ζ := by
        dsimp only [ζ]; rw [hΨ_eq]
        exact ODE.continuous_nonautonomousFlow_right _ hc hl hb 0 z
      have hζ_deriv (s : ℝ) : HasDerivAt ζ (shearDampedField (A_of h) γ s (ζ s)) s := by
        dsimp only [ζ]; rw [hΨ_eq]
        exact ODE.hasDerivAt_nonautonomousFlow _ hc hl hb 0 s z
      have hV_le : ∀ s ∈ Icc 0 T, ‖(ζ s).2‖ ≤ Rv := by
        intro s hs; by_contra hgt; push Not at hgt
        have hs_pos : 0 < s := lt_of_le_of_ne hs.1 fun h0 ↦ by
          subst h0; dsimp only [ζ] at hgt; rw [hΨ_eq] at hgt; simp at hgt; linarith
        set φ : ℝ → ℝ := fun u ↦ ‖(ζ u).2‖ ^ 2
        have hφ_cont : Continuous φ := (continuous_norm.comp (continuous_snd.comp hζ_cont)).pow 2
        set S : Set ℝ := {u ∈ Icc 0 s | φ u ≤ Rv ^ 2}
        have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hs.1⟩, by
          dsimp only [φ, ζ]; rw [hΨ_eq]; simp only [ODE.nonautonomousFlow_self]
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
          (fun u ↦ 2 * inner ℝ (ζ u).2 (shearDampedField (A_of h) γ u (ζ u)).2) hs₀_lt
          hφ_cont.continuousOn fun u _ ↦
            ((ContinuousLinearMap.snd ℝ (Space d) (Space d)).hasFDerivAt.comp_hasDerivAt u
              (hζ_deriv u)).norm_sq
        have hcIcc : c ∈ Icc 0 T := ⟨hs₀_mem.1.1.trans hc_mem.1.le, hc_mem.2.le.trans hs.2⟩
        have hVc_gt : Rv < ‖(ζ c).2‖ :=
          lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (hgt_on c ⟨hc_mem.1, hc_mem.2.le⟩)
        have hvel_int : Integrable Prod.snd (h c : Measure (PhaseSpace d)) :=
          Integrable.of_bound continuous_snd.aestronglyMeasurable Rv
            (by filter_upwards [ae_iff.mpr (hsupp_v c hcIcc)] with p hp; simpa using hp)
        have hderiv_eq : (shearDampedField (A_of h) γ c (ζ c)).2 =
            topCuckerSmaleField K (spatialMarginal (h c : Measure (PhaseSpace d)))
              (h c : Measure (PhaseSpace d)) (radialProj RxT (ζ c).1) (ζ c).2 := by
          rw [shearDampedField_def,
            topCuckerSmaleField_eq_topAvgVelocityField_sub_smul_of_continuousOn
              (hρ_h c hcIcc) hvel_int hK.2.2.1.continuousOn _ _, hK.2.2.2]
          dsimp only [A_of]; rw [hclampT_eq hcIcc]
        have hdiss := inner_topCuckerSmaleField_le_excess hK hRv_pos.le (hsupp_v c hcIcc)
          (radialProj RxT (ζ c).1) (ζ c).2 hVc_gt
        simp only [sub_self, max_self, mul_zero] at hdiss
        rw [hderiv_eq] at hc_eq
        have hpos_slope : 0 < (φ s - φ s₀) / (s - s₀) :=
          div_pos (by linarith) (sub_pos.mpr hs₀_lt)
        linarith
      have hX_le := norm_sub_le_integral_of_hasDerivAt
        (continuous_fst.comp hζ_cont).continuousOn (continuous_snd.comp hζ_cont).continuousOn
        (fun s _ ↦ (ContinuousLinearMap.fst ℝ (Space d) (Space d)).hasFDerivAt.comp_hasDerivAt s
          (hζ_deriv s)) hV_le t ht
      change ‖(Ψ t z).1‖ ≤ ‖(Ψ 0 z).1‖ + t * Rv at hX_le
      have h0_z : (Ψ 0 z).1 = z.1 := by rw [hΨ_eq]; simp
      rw [h0_z] at hX_le
      exact ⟨hX_le.trans (by dsimp only [RxT]; nlinarith [ht.2, hRv_pos]), hV_le t ht⟩
    exact ⟨Ψ, hc, hl, hb, hΨ_meas, hΨ_ball, hρ_h, hmap_Ψ, hΨ_eq⟩
  obtain ⟨Ψ_g, hcg, hlg, hbg, hΨg_meas, hΨg_ball, hρ_g, hg_map, hΨg_eq⟩ :=
    hflow_rep hg_sol hg_cont hg_dens hg_supp
  obtain ⟨Ψ_f, hcf, hlf, hbf, hΨf_meas, hΨf_ball, _, hf_map, hΨf_eq⟩ :=
    hflow_rep hf_sol hf_cont hf_dens hf_supp
  have hdist_n : ∀ (n : ℕ), ∀ t ∈ Icc 0 T, ∀ z ∈ K₀,
      dist (Ψ_g t z) (Ψ_f t z) ≤ M_0 * (C_star * t) ^ n / (n.factorial : ℝ) := by
    intro n; induction n with
    | zero =>
        intro t ht z hz
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
        have hg_z := hΨg_ball z hz t ht
        have hf_z := hΨf_ball z hz t ht
        rw [Prod.dist_eq]
        refine max_le ?_ ?_
        · calc dist (Ψ_g t z).1 (Ψ_f t z).1 ≤ ‖(Ψ_g t z).1‖ + ‖(Ψ_f t z).1‖ :=
                dist_le_norm_add_norm _ _
            _ ≤ RxT + RxT := add_le_add hg_z.1 hf_z.1
            _ ≤ M_0 := by dsimp only [M_0]; linarith [le_max_left RxT Rv]
        · calc dist (Ψ_g t z).2 (Ψ_f t z).2 ≤ ‖(Ψ_g t z).2‖ + ‖(Ψ_f t z).2‖ :=
                dist_le_norm_add_norm _ _
            _ ≤ Rv + Rv := add_le_add hg_z.2 hf_z.2
            _ ≤ M_0 := by dsimp only [M_0]; linarith [le_max_right RxT Rv]
    | succ n ih =>
        intro t ht z hz
        let B_fn : ℝ → ℝ := fun s ↦ C_A * (M_0 * (C_star * max 0 s) ^ n / (n.factorial : ℝ))
        have hB_cont : Continuous B_fn := by dsimp only [B_fn]; fun_prop
        have hB_nn : ∀ s ∈ Icc 0 T, 0 ≤ B_fn s := fun s _ ↦ by dsimp only [B_fn]; positivity
        have hdiff : ∀ s ∈ Icc 0 T,
            ‖shearDampedField (A_of g) γ s (Ψ_f s z) -
              shearDampedField (A_of f) γ s (Ψ_f s z)‖ ≤ B_fn s := by
          intro s hs
          have hs0 : 0 ≤ s := hs.1
          rw [shearDampedField_def, shearDampedField_def, Prod.mk_sub_mk, Prod.norm_mk,
            sub_self, norm_zero, max_eq_right_iff.mpr (norm_nonneg _), sub_sub_sub_cancel_right]
          dsimp only [A_of]; rw [hclampT_eq hs, hg_map s hs, hf_map s hs]
          have hrad_mem : radialProj RxT (Ψ_f s z).1 ∈ Metric.closedBall 0 RxT := by
            rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialProj_le hRxT_pos.le _
          have hbound_s := norm_topAvgVelocityField_map_sub_le hK hRxT_pos.le hM_ρ
            (by positivity) hf₀_supp (hΨg_meas s) (hΨf_meas s)
            (fun w hw ↦ hΨg_ball w hw s hs) (fun w hw ↦ hΨf_ball w hw s hs)
            (fun w hw ↦ ih s hs w hw)
            (by rw [← hg_map s hs]; exact hρ_g s hs) hrad_mem
          simpa [B_fn, max_eq_right hs.1] using hbound_s
        have hpert := dist_nonautonomousFlow_perturbation_integral_le
          (shearDampedField (A_of g) γ) (shearDampedField (A_of f) γ)
          hcg hlg hbg hcf hlf hbf hB_cont hB_nn z
          (fun s hs ↦ by have h := hdiff s hs; rwa [hΨf_eq] at h) t ht
        have hint_eq : (∫ s in (0 : ℝ)..t, B_fn s) =
            C_A * M_0 * C_star ^ n / (n.factorial : ℝ) * (t ^ (n + 1) / (n + 1 : ℝ)) := by
          have hcongr : ∫ s in (0 : ℝ)..t, B_fn s =
              ∫ s in (0 : ℝ)..t, (C_A * M_0 * C_star ^ n / (n.factorial : ℝ)) * s ^ n := by
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [Set.uIcc_of_le ht.1] at hs
            dsimp only [B_fn]; rw [max_eq_right hs.1, mul_pow]; ring
          rw [hcongr, intervalIntegral.integral_const_mul, integral_pow,
            zero_pow (Nat.succ_ne_zero n), sub_zero]
        have hpert' : dist (Ψ_g t z) (Ψ_f t z) ≤
            Real.exp ((L_flow : ℝ) * T) * ∫ s in (0 : ℝ)..t, B_fn s := by
          rw [hΨg_eq, hΨf_eq]; exact hpert
        have hcs : C_star ^ (n + 1) =
            (C_A * Real.exp ((L_flow : ℝ) * T)) * C_star ^ n := pow_succ' C_star n
        calc dist (Ψ_g t z) (Ψ_f t z)
            ≤ Real.exp ((L_flow : ℝ) * T) * ∫ s in (0 : ℝ)..t, B_fn s := hpert'
          _ = M_0 * (C_star * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
              rw [hint_eq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
                mul_pow C_star t (n + 1), hcs]
              simp only [div_eq_mul_inv, mul_inv]; ring
  intro t ht
  apply ProbabilityMeasure.toMeasure_injective
  rw [hg_map t ht, hf_map t ht]
  refine Measure.map_congr ?_
  filter_upwards [ae_iff.mpr hf₀_supp] with z hz
  have hlim_zero : Tendsto (fun n : ℕ ↦ M_0 * ((C_star * t) ^ n / (n.factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (C_star * t)).const_mul M_0
  have hd0 : dist (Ψ_g t z) (Ψ_f t z) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim_zero
      (.of_forall fun n ↦ (hdist_n n t ht z hz).trans_eq (mul_div_assoc _ _ _))
  exact dist_le_zero.mp hd0

/-- **Theorem 4.1 (``, ``, `main.tex:1042-1055`)**:
for any initial probability measure $f_0 \in L^\infty(\mathbb{R}^d \times \mathbb{R}^d)$
supported in $\overline{B}_{R_x}(0) \times \overline{B}_{R_v}(0)$ and any time horizon $T > 0$,
there exists a unique weakly continuous bounded-density weak solution $f$ of the topological
Cucker–Smale equation on $[0, T]$, satisfying $\|f_t\|_\infty \le \|f_0\|_\infty e^{d \gamma t}$,
$\mathrm{supp}(f_t) \subseteq \overline{B}_{R_x + t R_v}(0) \times \overline{B}_{R_v}(0)$, and
admitting a global characteristic flow `IsTopFlowSolution K f T Φ`. -/
theorem exists_unique_weakTopCuckerSmaleSol {d : ℕ} [NeZero d]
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
            (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).map (Φ t)) ∧
      ∀ (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (M_g R_g : ℝ),
        IsWeakTopCuckerSmaleSol K f₀ g T →
        ContinuousOn g (Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T,
          HasBoundedDensity (g t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
            M_g) →
        (∀ t ∈ Set.Icc 0 T,
          (g t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
            (Metric.closedBall 0 R_g ×ˢ Metric.closedBall 0 R_g)ᶜ = 0) →
        ∀ t ∈ Set.Icc 0 T, g t = f t := by
  obtain ⟨f, hf_weak, hf_cont, hf_dens, hf_supp, hΦ⟩ :=
    exists_weakTopCuckerSmaleSol hK f₀ hT hf₀_dens hf₀_supp
  obtain ⟨hM₀_pos, hRx_pos, hRv_pos⟩ :=
    pos_of_prob_hasBoundedDensity_prod_closedBall hf₀_dens hf₀_supp
  have hγ_pos : 0 < γ := hK.gamma_pos
  set M_f : ℝ := M₀ * Real.exp ((d : ℝ) * γ * T)
  set R_f : ℝ := max (Rx + T * Rv) Rv
  have hf_dens_T : ∀ t ∈ Icc 0 T, HasBoundedDensity (f t : Measure (PhaseSpace d)) M_f :=
    fun t ht ↦ hasBoundedDensity_mono
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2
          (mul_nonneg (Nat.cast_nonneg d) hγ_pos.le))) hM₀_pos.le)
      (hf_dens t ht)
  have hf_supp_T : ∀ t ∈ Icc 0 T,
      (f t : Measure (PhaseSpace d)) (Metric.closedBall 0 R_f ×ˢ Metric.closedBall 0 R_f)ᶜ = 0 :=
    fun t ht ↦ measure_mono_null (compl_subset_compl.mpr (prod_mono
      (Metric.closedBall_subset_closedBall
        ((by nlinarith [ht.2, hRv_pos] : Rx + t * Rv ≤ Rx + T * Rv).trans (le_max_left _ _)))
      (Metric.closedBall_subset_closedBall (le_max_right _ _)))) (hf_supp t ht)
  exact ⟨f, hf_weak, hf_cont, hf_dens, hf_supp, hΦ, fun g M_g R_g hg_sol hg_c hg_d hg_s ↦
    unique_weakTopCuckerSmaleSol hK f₀ hT hf₀_dens hf₀_supp
      hf_weak hf_cont hf_dens_T hf_supp_T hg_sol hg_c hg_d hg_s⟩

end GlobalWellPosedness

/-! ### 4. Joint Non-Vacuity Witness for Theorem 4.1 -/
section NonVacuityWitness

/-- `erratumKernel` ($K(z) = 2 - z / 10$) satisfies `StandingKernelAssumptions` with
$L_K = 1$ and $\gamma = \frac{39}{20}$. -/
theorem standingKernelAssumptions_erratumKernel :
    StandingKernelAssumptions erratumKernel 1 (39 / 20) := by
  refine ⟨fun _ hz ↦ erratumKernel_pos_on_Icc hz,
    strictAnti_erratumKernel.antitone.antitoneOn _,
    lipschitzWith_erratumKernel.lipschitzOnWith, ?_⟩
  have hderiv : ∀ z ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ 2 * x - x ^ 2 / 20) (erratumKernel z) z := fun z _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 z := by simpa using (hasDerivAt_id z).const_mul 2
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 20) (z / 10) z := by
      refine ((hasDerivAt_pow 2 z).div_const 20).congr_deriv ?_; ring
    exact (h1.sub h2).congr_deriv (by rw [erratumKernel_def])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((lipschitzWith_erratumKernel.continuous).intervalIntegrable 0 1)]
  norm_num

/-- **Joint non-vacuity witness for Theorem 4.1 (`exists_unique_weakTopCuckerSmaleSol`)** in every
dimension $d \ge 1$ and every time horizon $T > 0$: normalized Lebesgue measure on
$\overline{B}_1(0) \times \overline{B}_1(0) \subseteq \mathbb{R}^d \times \mathbb{R}^d$ with kernel
$K(z) = 2 - z / 10$ instantiates all hypotheses of Theorem 4.1 simultaneously. -/
theorem exists_weakTopCuckerSmaleSol_witness (d : ℕ) [NeZero d] {T : ℝ} (hT : 0 < T) :
    ∃ (f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (M₀ : ℝ)
      (f : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))),
      0 < M₀ ∧
      HasBoundedDensity
        (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) M₀ ∧
      (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)ᶜ = 0 ∧
      IsWeakTopCuckerSmaleSol erratumKernel f₀ f T ∧
      ContinuousOn f (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T,
        HasBoundedDensity (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
          (M₀ * Real.exp ((d : ℝ) * (39 / 20) * t)) ∧
        (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
          (Metric.closedBall 0 (1 + t * 1) ×ˢ Metric.closedBall 0 1)ᶜ = 0 := by
  let B₁ : Set (PhaseSpace d) := Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1
  have hB₁_meas : MeasurableSet B₁ :=
    (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).measurableSet
  have hB₁_top : (volume : Measure (PhaseSpace d)) B₁ ≠ ∞ :=
    ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)).measure_lt_top.ne
  have hB₁_pos : 0 < (volume : Measure (PhaseSpace d)) B₁ :=
    ((Metric.isOpen_ball.prod Metric.isOpen_ball).measure_pos volume ⟨(0, 0), by simp⟩).trans_le
      (measure_mono (prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall))
  let μ₀ : Measure (PhaseSpace d) := ((volume : Measure (PhaseSpace d)) B₁)⁻¹ • volume.restrict B₁
  have hprob : IsProbabilityMeasure μ₀ := ⟨by
    dsimp only [μ₀]
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hB₁_pos.ne' hB₁_top]⟩
  let f₀ : ProbabilityMeasure (PhaseSpace d) := ⟨μ₀, hprob⟩
  let M₀ : ℝ := (((volume : Measure (PhaseSpace d)) B₁)⁻¹).toReal
  have hinv_top : ((volume : Measure (PhaseSpace d)) B₁)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr hB₁_pos.ne'
  have hM₀_pos : 0 < M₀ := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hB₁_top) hinv_top
  have hf₀_dens : HasBoundedDensity (f₀ : Measure (PhaseSpace d)) M₀ := by
    rw [hasBoundedDensity_iff_measure_le_of_isFiniteMeasure]
    intro s hs
    change μ₀ s ≤ ENNReal.ofReal M₀ * volume s
    dsimp only [μ₀, M₀]
    rw [ENNReal.ofReal_toReal hinv_top, smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    gcongr; exact inter_subset_left
  have hf₀_supp : (f₀ : Measure (PhaseSpace d)) B₁ᶜ = 0 := by
    change μ₀ B₁ᶜ = 0
    dsimp only [μ₀]
    rw [smul_apply, Measure.restrict_apply hB₁_meas.compl, compl_inter_self, measure_empty,
      smul_zero]
  obtain ⟨f, hf_weak, hf_cont, hf_dens, hf_supp, _, _⟩ :=
    exists_unique_weakTopCuckerSmaleSol standingKernelAssumptions_erratumKernel f₀ hT
      hf₀_dens hf₀_supp
  exact ⟨f₀, M₀, f, hM₀_pos, hf₀_dens, hf₀_supp, hf_weak, hf_cont,
    fun t ht ↦ ⟨hf_dens t ht, hf_supp t ht⟩⟩

end NonVacuityWitness

end Papers.arxiv_2110_08099
end
