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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2110_08099.DensityPreservation
public import Papers.arxiv_2110_08099.Model

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Rank-Mass Regularity and Characteristic Flows of the Mean-Field Equation

This module formalizes Lemmas 4.1 and 4.2 of Section 4 of Benedetto–Caglioti–Rossi
(`arXiv:2110.08099v2`, `main.tex:930-1088`):

1. **Rank-mass regularity estimates (`abs_rankMass_radius_sub_le`, `abs_rankMass_center_sub_le`,
   `abs_rankMass_dist_sub_le`)**: Lipschitz dependence of $M[\rho](x, r)$ on $r^d$ and on the
   center $x$ when $\rho \in L^\infty(\mathbb{R}^d)$ (``).
2. **Spatial and temporal regularity of the interaction field and global characteristic flow
   (`lipschitzOnWith_topCuckerSmaleField_closedBall`, `continuousOn_topCuckerSmaleField`,
   `exists_unique_topFlowSolution`)**: local spatial Lipschitz continuity, joint time-space
   continuity, a priori velocity/position support bounds, and global existence and uniqueness of
   characteristic flows (``).

Global existence and uniqueness of weak solutions to the nonlinear Vlasov-type PDE
(Theorem 4.1, `` and ``) are proved in
`Papers.arxiv_2110_08099.MeanFieldWellPosedness`.

## Main declarations

* Lemma 4.1 (``): `abs_rankMass_radius_sub_le`,
  `abs_rankMass_center_sub_le`, `abs_rankMass_dist_sub_le`.
* Regularity of $W[Sf_t, f_t]$ & Lemma 4.2 (``):
  `lipschitzOnWith_topAvgVelocityField_closedBall`,
  `lipschitzOnWith_topCuckerSmaleField_closedBall`, `continuousOn_topAvgVelocityField`,
  `continuousOn_topCuckerSmaleField`, `apriori_topTrajectory_bound`,
  `eq_topFlowSolution_of_hasDerivAt_Ioo`, `exists_unique_topFlowSolution`.

## Source correspondence

* Section 4 (``, ``, ``):
  `Papers.arxiv_2110_08099.abs_rankMass_radius_sub_le`,
  `Papers.arxiv_2110_08099.abs_rankMass_center_sub_le`,
  `Papers.arxiv_2110_08099.exists_unique_topFlowSolution`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2110_08099

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev PhaseSpace (d : ℕ) := Space d × Space d

/-! ### 1. Rank-Mass Radius and Center Lipschitz Estimates (Lemma 4.1) -/
section RankMassEstimates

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

private theorem volume_real_closedBall_euclidean (d : ℕ) (x : Space d) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Space d)).real (Metric.closedBall x r) =
      (volume : Measure (Space d)).real (Metric.closedBall 0 1) * r ^ d := by
  rw [Measure.real_def, Measure.addHaar_closedBall' volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr d), ← Measure.real_def, mul_comm]

private theorem volume_real_closedBall_sdiff {d : ℕ} (x : Space d) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    (volume : Measure (Space d)).real (Metric.closedBall x r₂ \ Metric.closedBall x r₁) =
      (volume : Measure (Space d)).real (Metric.closedBall 0 1) * (r₂ ^ d - r₁ ^ d) := by
  have hm1 : NullMeasurableSet (Metric.closedBall x r₁) (volume : Measure (Space d)) :=
    (Metric.isClosed_closedBall (x := x) (ε := r₁)).measurableSet.nullMeasurableSet
  have hvol_eq := measure_add_sdiff (μ := (volume : Measure (Space d))) hm1
    (Metric.closedBall x r₂)
  rw [Set.union_eq_right.mpr (Metric.closedBall_subset_closedBall hr)] at hvol_eq
  have htr := congrArg ENNReal.toReal hvol_eq.symm
  rw [ENNReal.toReal_add (isCompact_closedBall x r₁).measure_lt_top.ne
    ((isCompact_closedBall x r₂).measure_lt_top.trans_le' (measure_mono sdiff_subset)).ne] at htr
  change (volume : Measure (Space d)).real (Metric.closedBall x r₂) =
    (volume : Measure (Space d)).real (Metric.closedBall x r₁) +
      (volume : Measure (Space d)).real
        (Metric.closedBall x r₂ \ Metric.closedBall x r₁) at htr
  rw [volume_real_closedBall_euclidean d x (hr₁.trans hr),
    volume_real_closedBall_euclidean d x hr₁] at htr
  linarith

private theorem rankMass_sub_le_of_le {d : ℕ} {ρ : Measure (Space d)} [IsFiniteMeasure ρ]
    {M_ρ : ℝ} (hρ : HasBoundedDensity ρ M_ρ) (hM : 0 ≤ M_ρ) (x : Space d) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    rankMass ρ x r₂ - rankMass ρ x r₁ ≤
      (volume : Measure (Space d)).real (Metric.closedBall 0 1) * M_ρ * (r₂ ^ d - r₁ ^ d) := by
  have hm1 : NullMeasurableSet (Metric.closedBall x r₁) ρ :=
    (Metric.isClosed_closedBall (x := x) (ε := r₁)).measurableSet.nullMeasurableSet
  have hρ_eq := measure_add_sdiff (μ := ρ) hm1 (Metric.closedBall x r₂)
  rw [Set.union_eq_right.mpr (Metric.closedBall_subset_closedBall hr)] at hρ_eq
  have hdiff_ρ : rankMass ρ x r₂ - rankMass ρ x r₁ =
      (ρ (Metric.closedBall x r₂ \ Metric.closedBall x r₁)).toReal := by
    rw [rankMass_def, rankMass_def, ← hρ_eq,
      ENNReal.toReal_add (measure_ne_top ρ _) (measure_ne_top ρ _), add_sub_cancel_left]
  rw [hdiff_ρ]
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((isCompact_closedBall x r₂).measure_lt_top.trans_le' (measure_mono sdiff_subset)).ne)
    (hρ.measure_le (Metric.closedBall x r₂ \ Metric.closedBall x r₁))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at hle
  change (ρ (Metric.closedBall x r₂ \ Metric.closedBall x r₁)).toReal ≤
    M_ρ * (volume : Measure (Space d)).real (Metric.closedBall x r₂ \ Metric.closedBall x r₁) at hle
  rw [volume_real_closedBall_sdiff x hr₁ hr] at hle
  linarith

/-- **Lemma 4.1(i) (``): radius Lipschitz bound for `rankMass`.** -/
theorem abs_rankMass_radius_sub_le {d : ℕ} {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ρ] {M_ρ : ℝ} (hρ : HasBoundedDensity ρ M_ρ) (hM : 0 ≤ M_ρ)
    (x : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    |rankMass ρ x r₁ - rankMass ρ x r₂| ≤
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 1) * M_ρ *
        |r₁ ^ d - r₂ ^ d| := by
  rcases le_total r₁ r₂ with hr | hr
  · rw [abs_of_nonpos (sub_nonpos.mpr (rankMass_mono ρ x hr)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hr₁ hr d)), neg_sub]
    exact rankMass_sub_le_of_le hρ hM x hr₁ hr
  · rw [abs_of_nonneg (sub_nonneg.mpr (rankMass_mono ρ x hr)),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hr₂ hr d))]
    exact rankMass_sub_le_of_le hρ hM x hr₂ hr

private theorem rho_closedBall_diff_le {d : ℕ} [NeZero d] {ρ : Measure (Space d)}
    [IsFiniteMeasure ρ] {M_ρ : ℝ} (hρ : HasBoundedDensity ρ M_ρ) (hM : 0 ≤ M_ρ)
    {r : ℝ} (hr : 0 < r) (x₁ x₂ : Space d) :
    (ρ (Metric.closedBall x₁ r \ Metric.closedBall x₂ r)).toReal ≤
      (d : ℝ) * (volume : Measure (Space d)).real (Metric.closedBall 0 1) *
        M_ρ * r ^ (d - 1) * dist x₁ x₂ := by
  set c_d := (volume : Measure (Space d)).real (Metric.closedBall 0 1)
  have hc_nn : 0 ≤ c_d := ENNReal.toReal_nonneg
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  have hle_vol : (ρ (Metric.closedBall x₁ r \ Metric.closedBall x₂ r)).toReal ≤
      M_ρ * (volume : Measure (Space d)).real
        (Metric.closedBall x₁ r \ Metric.closedBall x₂ r) := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((isCompact_closedBall x₁ r).measure_lt_top.trans_le' (measure_mono sdiff_subset)).ne)
      (hρ.measure_le (Metric.closedBall x₁ r \ Metric.closedBall x₂ r))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at h1
  rcases le_or_gt r (dist x₁ x₂) with hfar | hnear
  · have hvol_le : (volume : Measure (Space d)).real
        (Metric.closedBall x₁ r \ Metric.closedBall x₂ r) ≤ c_d * r ^ d := by
      rw [← volume_real_closedBall_euclidean d x₁ hr.le, Measure.real_def, Measure.real_def]
      exact ENNReal.toReal_mono (isCompact_closedBall x₁ r).measure_lt_top.ne
        (measure_mono sdiff_subset)
    have hrd : r ^ d ≤ (d : ℝ) * r ^ (d - 1) * dist x₁ x₂ := by
      calc r ^ d = r ^ (d - 1) * r := by rw [← pow_succ, hd_sub]
        _ ≤ r ^ (d - 1) * dist x₁ x₂ := by gcongr
        _ ≤ (d : ℝ) * (r ^ (d - 1) * dist x₁ x₂) := le_mul_of_one_le_left (by positivity) hd1
        _ = (d : ℝ) * r ^ (d - 1) * dist x₁ x₂ := by ring
    calc (ρ (Metric.closedBall x₁ r \ Metric.closedBall x₂ r)).toReal
        ≤ M_ρ * (c_d * r ^ d) := hle_vol.trans (mul_le_mul_of_nonneg_left hvol_le hM)
      _ ≤ M_ρ * (c_d * ((d : ℝ) * r ^ (d - 1) * dist x₁ x₂)) := by gcongr
      _ = (d : ℝ) * c_d * M_ρ * r ^ (d - 1) * dist x₁ x₂ := by ring
  · set s := r - dist x₁ x₂
    have hs0 : 0 < s := sub_pos.mpr hnear
    have hsr : s ≤ r := sub_le_self r dist_nonneg
    have hsub : Metric.closedBall x₁ r \ Metric.closedBall x₂ r ⊆
        Metric.closedBall x₁ r \ Metric.closedBall x₁ s := fun y hy ↦ by
      rw [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_closedBall, not_le] at hy ⊢
      exact ⟨hy.1, by linarith [dist_triangle y x₁ x₂]⟩
    have hvol_sub : (volume : Measure (Space d)).real
        (Metric.closedBall x₁ r \ Metric.closedBall x₂ r) ≤ c_d * (r ^ d - s ^ d) := by
      rw [← volume_real_closedBall_sdiff x₁ hs0.le hsr, Measure.real_def, Measure.real_def]
      exact ENNReal.toReal_mono
        ((isCompact_closedBall x₁ r).measure_lt_top.trans_le' (measure_mono sdiff_subset)).ne
        (measure_mono hsub)
    have hpow := pow_sub_pow_le_of_le hs0.le hsr le_rfl d
    have hrs : r - s = dist x₁ x₂ := sub_sub_cancel r (dist x₁ x₂)
    calc (ρ (Metric.closedBall x₁ r \ Metric.closedBall x₂ r)).toReal
        ≤ M_ρ * (c_d * (r ^ d - s ^ d)) := hle_vol.trans (mul_le_mul_of_nonneg_left hvol_sub hM)
      _ ≤ M_ρ * (c_d * ((d : ℝ) * r ^ (d - 1) * (r - s))) := by gcongr
      _ = (d : ℝ) * c_d * M_ρ * r ^ (d - 1) * dist x₁ x₂ := by rw [hrs]; ring

/-- **Lemma 4.1(ii) (``): center Lipschitz bound for `rankMass`.** -/
theorem abs_rankMass_center_sub_le {d : ℕ} [NeZero d]
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ] {M_ρ : ℝ}
    (hρ : HasBoundedDensity ρ M_ρ) (hM : 0 ≤ M_ρ) {r : ℝ} (hr : 0 < r)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    |rankMass ρ x₁ r - rankMass ρ x₂ r| ≤
      (d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 1) *
        M_ρ * r ^ (d - 1) * dist x₁ x₂ := by
  have hsplit (y₁ y₂ : Space d) :
      ρ (Metric.closedBall y₁ r) =
        ρ (Metric.closedBall y₁ r ∩ Metric.closedBall y₂ r) +
          ρ (Metric.closedBall y₁ r \ Metric.closedBall y₂ r) :=
    (measure_inter_add_sdiff (μ := ρ) (Metric.closedBall y₁ r)
      (Metric.isClosed_closedBall (x := y₂) (ε := r)).measurableSet).symm
  have h1 := congrArg ENNReal.toReal (hsplit x₁ x₂)
  have h2 := congrArg ENNReal.toReal (hsplit x₂ x₁)
  rw [ENNReal.toReal_add (measure_ne_top ρ _) (measure_ne_top ρ _)] at h1 h2
  rw [inter_comm] at h2
  have hdiff : rankMass ρ x₁ r - rankMass ρ x₂ r =
      (ρ (Metric.closedBall x₁ r \ Metric.closedBall x₂ r)).toReal -
        (ρ (Metric.closedBall x₂ r \ Metric.closedBall x₁ r)).toReal := by
    rw [rankMass_def, rankMass_def]; linarith
  rw [hdiff, abs_le]
  have hb1 := rho_closedBall_diff_le hρ hM hr x₁ x₂
  have hb2 := rho_closedBall_diff_le hρ hM hr x₂ x₁
  rw [dist_comm x₂ x₁] at hb2
  have hnn1 : 0 ≤ (ρ (Metric.closedBall x₁ r \ Metric.closedBall x₂ r)).toReal :=
    ENNReal.toReal_nonneg
  have hnn2 : 0 ≤ (ρ (Metric.closedBall x₂ r \ Metric.closedBall x₁ r)).toReal :=
    ENNReal.toReal_nonneg
  constructor <;> linarith

/-- Combined radius-and-center Lipschitz bound for `rankMass ρ x (dist x y)` on bounded sets. -/
theorem abs_rankMass_dist_sub_le {d : ℕ} [NeZero d]
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ] {M_ρ : ℝ}
    (hρ : HasBoundedDensity ρ M_ρ) (hM : 0 ≤ M_ρ) {R_x0 Rx : ℝ} (hRx0 : 0 ≤ R_x0) (hRx : 0 ≤ Rx)
    {x₁ x₂ y : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ Metric.closedBall 0 R_x0)
    (hx₂ : x₂ ∈ Metric.closedBall 0 R_x0) (hy : y ∈ Metric.closedBall 0 Rx) :
    |rankMass ρ x₁ (dist x₁ y) - rankMass ρ x₂ (dist x₂ y)| ≤
      2 * (d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 1) *
        M_ρ * (R_x0 + Rx) ^ (d - 1) * dist x₁ x₂ := by
  set c_d := (volume : Measure (Space d)).real (Metric.closedBall 0 1)
  have hc_nn : 0 ≤ c_d := ENNReal.toReal_nonneg
  have hr₁_le : dist x₁ y ≤ R_x0 + Rx :=
    (dist_triangle x₁ 0 y).trans (add_le_add (by simpa using hx₁) (by simpa [dist_comm] using hy))
  have hr₂_le : dist x₂ y ≤ R_x0 + Rx :=
    (dist_triangle x₂ 0 y).trans (add_le_add (by simpa using hx₂) (by simpa [dist_comm] using hy))
  have hrad : |rankMass ρ x₁ (dist x₁ y) - rankMass ρ x₁ (dist x₂ y)| ≤
      (d : ℝ) * c_d * M_ρ * (R_x0 + Rx) ^ (d - 1) * dist x₁ x₂ := by
    calc |rankMass ρ x₁ (dist x₁ y) - rankMass ρ x₁ (dist x₂ y)|
        ≤ c_d * M_ρ * |(dist x₁ y) ^ d - (dist x₂ y) ^ d| :=
          abs_rankMass_radius_sub_le hρ hM x₁ dist_nonneg dist_nonneg
      _ ≤ c_d * M_ρ * ((d : ℝ) * (R_x0 + Rx) ^ (d - 1) * |dist x₁ y - dist x₂ y|) := by
          gcongr; exact abs_pow_sub_pow_le dist_nonneg dist_nonneg hr₁_le hr₂_le d
      _ ≤ c_d * M_ρ * ((d : ℝ) * (R_x0 + Rx) ^ (d - 1) * dist x₁ x₂) := by
          gcongr; exact abs_dist_sub_le x₁ x₂ y
      _ = (d : ℝ) * c_d * M_ρ * (R_x0 + Rx) ^ (d - 1) * dist x₁ x₂ := by ring
  have hcen : |rankMass ρ x₁ (dist x₂ y) - rankMass ρ x₂ (dist x₂ y)| ≤
      (d : ℝ) * c_d * M_ρ * (R_x0 + Rx) ^ (d - 1) * dist x₁ x₂ := by
    rcases eq_or_lt_of_le (dist_nonneg (x := x₂) (y := y)) with h0 | hpos
    · rw [← h0]
      have hnull (z : Space d) : rankMass ρ z 0 = 0 := by
        rw [rankMass_def, Metric.closedBall_zero]
        have hs : ρ {z} = 0 := by simpa [Metric.sphere_zero] using hρ.measure_sphere_eq_zero z 0
        simp [hs]
      rw [hnull x₁, hnull x₂, sub_self, abs_zero]; positivity
    · calc |rankMass ρ x₁ (dist x₂ y) - rankMass ρ x₂ (dist x₂ y)|
          ≤ (d : ℝ) * c_d * M_ρ * (dist x₂ y) ^ (d - 1) * dist x₁ x₂ :=
            abs_rankMass_center_sub_le hρ hM hpos x₁ x₂
        _ ≤ (d : ℝ) * c_d * M_ρ * (R_x0 + Rx) ^ (d - 1) * dist x₁ x₂ := by gcongr
  calc |rankMass ρ x₁ (dist x₁ y) - rankMass ρ x₂ (dist x₂ y)|
      ≤ |rankMass ρ x₁ (dist x₁ y) - rankMass ρ x₁ (dist x₂ y)| +
          |rankMass ρ x₁ (dist x₂ y) - rankMass ρ x₂ (dist x₂ y)| := abs_sub_le _ _ _
    _ ≤ (d : ℝ) * c_d * M_ρ * (R_x0 + Rx) ^ (d - 1) * dist x₁ x₂ +
          (d : ℝ) * c_d * M_ρ * (R_x0 + Rx) ^ (d - 1) * dist x₁ x₂ := add_le_add hrad hcen
    _ = 2 * (d : ℝ) * c_d * M_ρ * (R_x0 + Rx) ^ (d - 1) * dist x₁ x₂ := by ring

end RankMassEstimates

/-! ### 2. Interaction Field Regularity and Global Characteristic Flow (Lemma 4.2) -/
section FieldRegularityAndFlow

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

/-- **Spatial Lipschitz estimate for `topAvgVelocityField` on `closedBall 0 R_x0`.** -/
theorem lipschitzOnWith_topAvgVelocityField_closedBall {d : ℕ} [NeZero d]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {f : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure f]
    {M_ρ Rx Rv R_x0 : ℝ} (hM : 0 ≤ M_ρ) (hRx : 0 ≤ Rx) (hRv : 0 ≤ Rv) (hRx0 : 0 ≤ R_x0)
    (hρ : HasBoundedDensity (spatialMarginal f) M_ρ)
    (hsupp : f (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0) :
    let c_d := (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 1)
    let L_A : ℝ≥0 := ⟨(L_K : ℝ) * (2 * (d : ℝ) * c_d * M_ρ * (R_x0 + Rx) ^ (d - 1)) * Rv,
      by have : 0 ≤ c_d := ENNReal.toReal_nonneg; positivity⟩
    LipschitzOnWith L_A
      (topAvgVelocityField K (spatialMarginal f) f) (Metric.closedBall 0 R_x0) := by
  intro c_d L_A; have hc_nn : 0 ≤ c_d := ENNReal.toReal_nonneg
  have hsupp_v : f (Set.univ ×ˢ Metric.closedBall 0 Rv)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (prod_mono_left (subset_univ _))) hsupp
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
  rw [dist_eq_norm, topAvgVelocityField_def, topAvgVelocityField_def,
    ← integral_sub (integrable_topCommWeight_smul_snd hK hsupp_v x₁)
      (integrable_topCommWeight_smul_snd hK hsupp_v x₂)]
  have hae : ∀ᵐ p ∂f,
      ‖K (rankMass (spatialMarginal f) x₁ (dist x₁ p.1)) • p.2 -
        K (rankMass (spatialMarginal f) x₂ (dist x₂ p.1)) • p.2‖ ≤ (L_A : ℝ) * dist x₁ x₂ := by
    filter_upwards [ae_iff.mpr hsupp] with p hp
    simp only [Set.mem_prod, Metric.mem_closedBall, dist_zero_right] at hp
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hm1 := rankMass_mem_Icc (spatialMarginal f) x₁ (dist x₁ p.1)
    have hm2 := rankMass_mem_Icc (spatialMarginal f) x₂ (dist x₂ p.1)
    have hK_diff : |K (rankMass (spatialMarginal f) x₁ (dist x₁ p.1)) -
        K (rankMass (spatialMarginal f) x₂ (dist x₂ p.1))| ≤
        (L_K : ℝ) * (2 * (d : ℝ) * c_d * M_ρ * (R_x0 + Rx) ^ (d - 1) * dist x₁ x₂) := by
      rw [← Real.dist_eq]
      exact (hK.2.2.1.dist_le_mul _ hm1 _ hm2).trans (mul_le_mul_of_nonneg_left
        (abs_rankMass_dist_sub_le hρ hM hRx0 hRx hx₁ hx₂
          (by simpa [Metric.mem_closedBall] using hp.1))
        L_K.coe_nonneg)
    calc |K (rankMass (spatialMarginal f) x₁ (dist x₁ p.1)) -
            K (rankMass (spatialMarginal f) x₂ (dist x₂ p.1))| * ‖p.2‖
        ≤ ((L_K : ℝ) * (2 * (d : ℝ) * c_d * M_ρ * (R_x0 + Rx) ^ (d - 1) * dist x₁ x₂)) * Rv :=
          mul_le_mul hK_diff hp.2 (norm_nonneg p.2) (by positivity)
      _ = (L_A : ℝ) * dist x₁ x₂ := by
          change _ = ((L_K : ℝ) * (2 * (d : ℝ) * c_d * M_ρ * (R_x0 + Rx) ^ (d - 1)) * Rv) * _
          ring
  simpa using norm_integral_le_of_norm_le_const hae

/-- **Spatial and velocity Lipschitz estimate for `topCuckerSmaleField` on
`closedBall 0 R_x0 ×ˢ univ`.** -/
theorem lipschitzOnWith_topCuckerSmaleField_closedBall {d : ℕ} [NeZero d]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {f : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure f]
    {M_ρ Rx Rv R_x0 : ℝ} (hM : 0 ≤ M_ρ) (hRx : 0 ≤ Rx) (hRv : 0 ≤ Rv) (hRx0 : 0 ≤ R_x0)
    (hρ : HasBoundedDensity (spatialMarginal f) M_ρ)
    (hsupp : f (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0) :
    let c_d := (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 1)
    let L_A : ℝ≥0 := ⟨(L_K : ℝ) * (2 * (d : ℝ) * c_d * M_ρ * (R_x0 + Rx) ^ (d - 1)) * Rv,
      by have : 0 ≤ c_d := ENNReal.toReal_nonneg; positivity⟩
    LipschitzOnWith (max 1 (L_A + ‖γ‖₊))
      (Function.uncurry (topCuckerSmaleField K (spatialMarginal f) f))
      (Metric.closedBall 0 R_x0 ×ˢ Set.univ) := by
  intro c_d L_A
  have hsupp_v : f (Set.univ ×ˢ Metric.closedBall 0 Rv)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (prod_mono_left (subset_univ _))) hsupp
  have hvel_int : Integrable Prod.snd f :=
    Integrable.of_bound continuous_snd.aestronglyMeasurable Rv
      (by filter_upwards [ae_iff.mpr hsupp_v] with p hp; simpa using hp)
  have hA_lip := lipschitzOnWith_topAvgVelocityField_closedBall hK hM hRx hRv hRx0 hρ hsupp
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
  have heq (z : PhaseSpace d) :
      Function.uncurry (topCuckerSmaleField K (spatialMarginal f) f) z =
        topAvgVelocityField K (spatialMarginal f) f z.1 - γ • z.2 := by
    rcases z with ⟨x, v⟩; simp only [Function.uncurry_apply_pair]
    rw [topCuckerSmaleField_eq_topAvgVelocityField_sub_smul_of_continuousOn hρ hvel_int
      hK.2.2.1.continuousOn x v, hK.2.2.2]
  rw [heq p, heq q, dist_eq_norm,
    show (topAvgVelocityField K (spatialMarginal f) f p.1 - γ • p.2) -
      (topAvgVelocityField K (spatialMarginal f) f q.1 - γ • q.2) =
      (topAvgVelocityField K (spatialMarginal f) f p.1 -
        topAvgVelocityField K (spatialMarginal f) f q.1) - γ • (p.2 - q.2) by rw [smul_sub]; abel]
  calc ‖(topAvgVelocityField K (spatialMarginal f) f p.1 -
          topAvgVelocityField K (spatialMarginal f) f q.1) - γ • (p.2 - q.2)‖
      ≤ (L_A : ℝ) * dist p.1 q.1 + |γ| * dist p.2 q.2 := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [← dist_eq_norm]; exact hA_lip.dist_le_mul p.1 hp.1 q.1 hq.1
        · rw [norm_smul, Real.norm_eq_abs, dist_eq_norm]
    _ ≤ ((L_A + ‖γ‖₊ : ℝ≥0) : ℝ) * dist p q := by
        push_cast; rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) L_A.coe_nonneg)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg γ))
    _ ≤ (↑(max (1 : ℝ≥0) (L_A + ‖γ‖₊)) : ℝ) * dist p q := by
        gcongr; exact_mod_cast le_max_right 1 (L_A + ‖γ‖₊)

private theorem lipschitzOnWith_rankMass_dist {d : ℕ} {ρ : Measure (Space d)} [IsFiniteMeasure ρ]
    {M_ρ : ℝ} (hρ : HasBoundedDensity ρ M_ρ) (hM : 0 ≤ M_ρ) {R_x0 Rx : ℝ}
    (hRx0 : 0 ≤ R_x0) (hRx : 0 ≤ Rx) {x : Space d} (hx : x ∈ Metric.closedBall 0 R_x0) :
    let c_d := (volume : Measure (Space d)).real (Metric.closedBall 0 1)
    let L_rm : ℝ≥0 := ⟨2 * (d : ℝ) * c_d * M_ρ * (R_x0 + Rx) ^ (d - 1),
      by have : 0 ≤ c_d := ENNReal.toReal_nonneg; positivity⟩
    LipschitzOnWith L_rm (fun y ↦ rankMass ρ x (dist x y)) (Metric.closedBall 0 Rx) := by
  intro c_d L_rm; have hc_nn : 0 ≤ c_d := ENNReal.toReal_nonneg
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [Real.dist_eq]
  have hrd1 : dist x y₁ ≤ R_x0 + Rx :=
    (dist_triangle x 0 y₁).trans (add_le_add (by simpa using hx) (by simpa [dist_comm] using hy₁))
  have hrd2 : dist x y₂ ≤ R_x0 + Rx :=
    (dist_triangle x 0 y₂).trans (add_le_add (by simpa using hx) (by simpa [dist_comm] using hy₂))
  calc |rankMass ρ x (dist x y₁) - rankMass ρ x (dist x y₂)|
      ≤ c_d * M_ρ * |(dist x y₁) ^ d - (dist x y₂) ^ d| :=
        abs_rankMass_radius_sub_le hρ hM x dist_nonneg dist_nonneg
    _ ≤ c_d * M_ρ * ((d : ℝ) * (R_x0 + Rx) ^ (d - 1) * |dist x y₁ - dist x y₂|) := by
        gcongr; exact abs_pow_sub_pow_le dist_nonneg dist_nonneg hrd1 hrd2 d
    _ ≤ c_d * M_ρ * ((d : ℝ) * (R_x0 + Rx) ^ (d - 1) * dist y₁ y₂) := by
        gcongr; rw [dist_comm x y₁, dist_comm x y₂]; exact abs_dist_sub_le y₁ y₂ x
    _ ≤ (L_rm : ℝ) * dist y₁ y₂ := by
        have hle : c_d * M_ρ * ((d : ℝ) * (R_x0 + Rx) ^ (d - 1)) ≤ (L_rm : ℝ) := by
          change _ ≤ 2 * (d : ℝ) * c_d * M_ρ * (R_x0 + Rx) ^ (d - 1)
          nlinarith [show 0 ≤ c_d * M_ρ * ((d : ℝ) * (R_x0 + Rx) ^ (d - 1)) by positivity]
        calc c_d * M_ρ * ((d : ℝ) * (R_x0 + Rx) ^ (d - 1) * dist y₁ y₂)
            = c_d * M_ρ * ((d : ℝ) * (R_x0 + Rx) ^ (d - 1)) * dist y₁ y₂ := by ring
          _ ≤ (L_rm : ℝ) * dist y₁ y₂ := mul_le_mul_of_nonneg_right hle dist_nonneg

private theorem tendsto_uniformlyOn_of_equicontinuous {α : Type*} [PseudoMetricSpace α]
    {S : Set α} (hS : IsCompact S) {L : ℝ≥0} {g_n : ℕ → α → ℝ} {g : α → ℝ}
    (hg_n : ∀ n, LipschitzOnWith L (g_n n) S) (hg : LipschitzOnWith L g S)
    (hpt : ∀ z ∈ S, Tendsto (fun n ↦ g_n n z) atTop (𝓝 (g z))) :
    TendstoUniformlyOn g_n g atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  set L' : ℝ := (L : ℝ) + 1; have hL' : 0 < L' := by positivity
  set δ : ℝ := ε / (3 * L'); have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨F, hFS, hcov⟩ := hS.elim_nhds_subcover (fun z ↦ Metric.ball z δ)
    (fun z _ ↦ Metric.ball_mem_nhds z hδ)
  have hfin : ∀ᶠ n in atTop, ∀ z ∈ F, dist (g z) (g_n n z) < ε / 3 := by
    rw [eventually_all_finset]; intro z hz
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hpt z (hFS z hz)) (ε / 3) (by linarith)
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ by rw [dist_comm]; exact hN n hn⟩
  filter_upwards [hfin] with n hn y hy
  obtain ⟨z, hzF, hyz⟩ := mem_iUnion₂.mp (hcov hy); rw [Metric.mem_ball] at hyz
  have h1 : dist (g y) (g z) ≤ L' * δ := (hg.dist_le_mul y hy z (hFS z hzF)).trans
    (mul_le_mul (by dsimp only [L']; linarith) hyz.le dist_nonneg hL'.le)
  have h3 : dist (g_n n z) (g_n n y) ≤ L' * δ := ((hg_n n).dist_le_mul z (hFS z hzF) y hy).trans
    (by rw [dist_comm]; exact mul_le_mul (by dsimp only [L']; linarith) hyz.le dist_nonneg hL'.le)
  have hLδ : L' * δ = ε / 3 := by dsimp only [δ]; field_simp
  calc dist (g y) (g_n n y) ≤ dist (g y) (g z) + dist (g z) (g_n n y) := dist_triangle _ _ _
    _ ≤ dist (g y) (g z) + (dist (g z) (g_n n z) + dist (g_n n z) (g_n n y)) := by
        gcongr; exact dist_triangle _ _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith [hn z hzF]
    _ = ε := by ring

private theorem tendsto_rankMass_of_tendsto {d : ℕ}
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
  · have hmarg_lim : Tendsto
        (fun n ↦ (f_n n).map Prod.fst) atTop (𝓝 (f₀.map Prod.fst)) := by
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

/-- **Joint `(t, x)` continuity of `topAvgVelocityField`** along a weakly continuous curve of
uniformly bounded-density, uniformly compactly supported probability measures. -/
theorem continuousOn_topAvgVelocityField {d : ℕ} [NeZero d]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {s : Set ℝ} {f : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hf_cont : ContinuousOn f s) {M_f Rx Rv : ℝ} (hMf : 0 ≤ M_f) (hRx : 0 ≤ Rx) (hRv : 0 ≤ Rv)
    (hf_dens : ∀ t ∈ s,
      HasBoundedDensity (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) M_f)
    (hf_supp : ∀ t ∈ s,
      (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0) :
    ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        topAvgVelocityField K
          (spatialMarginal (f q.1 : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
          (f q.1 : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) q.2)
      (s ×ˢ Set.univ) := by
  set c_d := (volume : Measure (Space d)).real (Metric.closedBall 0 1)
  have hc_nn : 0 ≤ c_d := ENNReal.toReal_nonneg
  set M_ρ : ℝ := M_f * c_d * Rv ^ d; have hM_ρ : 0 ≤ M_ρ := by positivity
  have hρ_bound (t : ℝ) (ht : t ∈ s) :
      HasBoundedDensity (spatialMarginal (f t : Measure (PhaseSpace d))) M_ρ := by
    have h1 := hasBoundedDensity_spatialMarginal
      (measure_mono_null (compl_subset_compl.mpr (prod_mono_left (subset_univ _))) (hf_supp t ht))
      (hf_dens t ht)
    rwa [volume_real_closedBall_euclidean d 0 hRv, ← mul_assoc] at h1
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  rintro u ⟨⟨t₀, x₀⟩, ⟨ht₀, _⟩⟩ hu
  set q_n : ℕ → ℝ × Space d := fun n ↦ (u n).1
  have hq_lim : Tendsto q_n atTop (𝓝 (t₀, x₀)) :=
    (continuous_subtype_val.tendsto ⟨(t₀, x₀), ⟨ht₀, trivial⟩⟩).comp hu
  have ht_mem (n : ℕ) : (q_n n).1 ∈ s := (u n).2.1
  have ht_lim : Tendsto (fun n ↦ (q_n n).1) atTop (𝓝 t₀) := (continuous_fst.tendsto _).comp hq_lim
  have hx_lim : Tendsto (fun n ↦ (q_n n).2) atTop (𝓝 x₀) := (continuous_snd.tendsto _).comp hq_lim
  have hf_lim : Tendsto (fun n ↦ f (q_n n).1) atTop (𝓝 (f t₀)) :=
    (hf_cont t₀ ht₀).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim (.of_forall ht_mem))
  set R_x0 : ℝ := ‖x₀‖ + 1 + Rx; have hRx0 : 0 ≤ R_x0 := by positivity
  have hx0_cb : x₀ ∈ Metric.closedBall 0 R_x0 := by
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [R_x0]; linarith
  have hx_near : ∀ᶠ n in atTop, (q_n n).2 ∈ Metric.closedBall 0 R_x0 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx_lim 1 zero_lt_one
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [Metric.mem_closedBall, dist_zero_right]; rw [dist_eq_norm] at hdist
    dsimp only [R_x0]; linarith [norm_le_norm_add_norm_sub' (q_n n).2 x₀]
  have hK_unif (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ y ∈ Metric.closedBall (0 : Space d) Rx,
      |K (rankMass (spatialMarginal (f (q_n n).1 : Measure (PhaseSpace d)))
          (q_n n).2 (dist (q_n n).2 y)) -
        K (rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀ (dist x₀ y))| * Rv <
        ε / 2 := by
    set η : ℝ := (ε / 2) / (((L_K : ℝ) + 1) * (Rv + 1))
    have hη : 0 < η := div_pos (half_pos hε) (by positivity)
    set L_rm : ℝ≥0 := ⟨2 * (d : ℝ) * c_d * M_ρ * (R_x0 + Rx) ^ (d - 1), by positivity⟩
    have hunif_fixed := Metric.tendstoUniformlyOn_iff.mp
      (tendsto_uniformlyOn_of_equicontinuous (isCompact_closedBall 0 Rx)
        (fun n ↦ lipschitzOnWith_rankMass_dist (hρ_bound _ (ht_mem n)) hM_ρ hRx0 hRx hx0_cb)
        (lipschitzOnWith_rankMass_dist (hρ_bound t₀ ht₀) hM_ρ hRx0 hRx hx0_cb)
        fun y _ ↦ tendsto_rankMass_of_tendsto hf_lim hM_ρ (fun n ↦ hρ_bound _ (ht_mem n))
          x₀ (dist x₀ y)) (η / 2) (half_pos hη)
    have hx_close : ∀ᶠ n in atTop, (L_rm : ℝ) * dist (q_n n).2 x₀ < η / 2 := by
      have hmul : Tendsto (fun n ↦ (L_rm : ℝ) * dist (q_n n).2 x₀) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_iff_dist_tendsto_zero.mp hx_lim)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hmul (η / 2) (half_pos hη)
      exact eventually_atTop.mpr ⟨N, fun n hn ↦ by
        simpa [Real.dist_eq, abs_of_nonneg (mul_nonneg L_rm.coe_nonneg dist_nonneg)] using hN n hn⟩
    filter_upwards [hx_near, hunif_fixed, hx_close] with n hxn huf hxc y hy
    have hshift := abs_rankMass_dist_sub_le (hρ_bound _ (ht_mem n)) hM_ρ hRx0 hRx hxn hx0_cb hy
    have huf_y : |rankMass (spatialMarginal (f (q_n n).1 : Measure (PhaseSpace d))) x₀ (dist x₀ y) -
        rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀ (dist x₀ y)| < η / 2 := by
      rw [← Real.dist_eq, dist_comm]; exact huf y hy
    have hr_lt : |rankMass (spatialMarginal (f (q_n n).1 : Measure (PhaseSpace d)))
        (q_n n).2 (dist (q_n n).2 y) -
        rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀ (dist x₀ y)| < η := by
      calc _ ≤ |rankMass (spatialMarginal (f (q_n n).1 : Measure (PhaseSpace d)))
              (q_n n).2 (dist (q_n n).2 y) -
              rankMass (spatialMarginal (f (q_n n).1 : Measure (PhaseSpace d))) x₀ (dist x₀ y)| +
            |rankMass (spatialMarginal (f (q_n n).1 : Measure (PhaseSpace d))) x₀ (dist x₀ y) -
              rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀ (dist x₀ y)| :=
          abs_sub_le _ _ _
        _ < η / 2 + η / 2 := add_lt_add (hshift.trans_lt hxc) huf_y
        _ = η := add_halves η
    have hm1 := rankMass_mem_Icc (spatialMarginal (f (q_n n).1 : Measure (PhaseSpace d)))
      (q_n n).2 (dist (q_n n).2 y)
    have hm0 := rankMass_mem_Icc (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀ (dist x₀ y)
    have hKd : |K (rankMass (spatialMarginal (f (q_n n).1 : Measure (PhaseSpace d)))
        (q_n n).2 (dist (q_n n).2 y)) -
        K (rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀ (dist x₀ y))| ≤
        (L_K : ℝ) * η := by
      rw [← Real.dist_eq]
      exact (hK.2.2.1.dist_le_mul _ hm1 _ hm0).trans
        (mul_le_mul_of_nonneg_left (by rw [Real.dist_eq]; exact hr_lt.le) L_K.coe_nonneg)
    calc |K (rankMass (spatialMarginal (f (q_n n).1 : Measure (PhaseSpace d)))
            (q_n n).2 (dist (q_n n).2 y)) -
            K (rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀ (dist x₀ y))| * Rv
        ≤ ((L_K : ℝ) * η) * Rv := mul_le_mul_of_nonneg_right hKd hRv
      _ < ((L_K : ℝ) + 1) * (Rv + 1) * η := by
          have : 0 < ((L_K : ℝ) + 1) * (Rv + 1) - (L_K : ℝ) * Rv := by nlinarith [L_K.coe_nonneg]
          nlinarith
      _ = ε / 2 := by dsimp only [η]; field_simp
  set K_box : Set (PhaseSpace d) := Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv
  have hK_box_ne : K_box.Nonempty := ⟨(0, 0), by simp [K_box, hRx, hRv]⟩
  set χ : PhaseSpace d → ℝ := fun p ↦ max 0 (1 - Metric.infDist p K_box)
  have hχ_cont : Continuous χ :=
    continuous_const.max (continuous_const.sub (Metric.continuous_infDist_pt K_box))
  have hχ_one : ∀ p ∈ K_box, χ p = 1 := fun p hp ↦ by simp [χ, Metric.infDist_zero_of_mem hp]
  have hχ_supp : ∀ p : PhaseSpace d, Rv + 1 < ‖p.2‖ → χ p = 0 := fun p hp ↦ by
    have h1 : 1 ≤ Metric.infDist p K_box := by
      rw [Metric.le_infDist hK_box_ne]; intro q hq
      calc 1 ≤ ‖p.2‖ - ‖q.2‖ := by linarith [show ‖q.2‖ ≤ Rv by simpa [K_box] using hq.2]
        _ ≤ ‖p.2 - q.2‖ := norm_sub_norm_le p.2 q.2
        _ ≤ dist p q := by rw [← dist_eq_norm]; exact le_max_right _ _
    simp [χ, max_eq_left (sub_nonpos.mpr h1)]
  have hw0_cont : Continuous fun p : PhaseSpace d ↦
      K (rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀ (dist x₀ p.1)) := by
    have hr : Continuous fun p : PhaseSpace d ↦
        rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀ (dist x₀ p.1) := by
      rw [continuous_iff_seqContinuous]; intro v a hv
      have hdiff_cont : Continuous fun z : PhaseSpace d ↦
          c_d * M_ρ * |(dist x₀ z.1) ^ d - (dist x₀ a.1) ^ d| :=
        continuous_const.mul (continuous_abs.comp
          (((continuous_const.dist continuous_fst).pow d).sub continuous_const))
      have hlim_diff : Tendsto (fun k ↦
          c_d * M_ρ * |(dist x₀ (v k).1) ^ d - (dist x₀ a.1) ^ d|) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (hdiff_cont.tendsto a).comp hv
      have hlim_sub : Tendsto (fun k ↦
          rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀ (dist x₀ a.1) -
            c_d * M_ρ * |(dist x₀ (v k).1) ^ d - (dist x₀ a.1) ^ d|) atTop
          (𝓝 (rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀ (dist x₀ a.1))) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub hlim_diff
      have hlim_add : Tendsto (fun k ↦
          rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀ (dist x₀ a.1) +
            c_d * M_ρ * |(dist x₀ (v k).1) ^ d - (dist x₀ a.1) ^ d|) atTop
          (𝓝 (rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀ (dist x₀ a.1))) := by
        simpa only [add_zero] using tendsto_const_nhds.add hlim_diff
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_sub hlim_add
        (fun k ↦ by dsimp only [Function.comp_apply]; linarith [(abs_le.mp
          (abs_rankMass_radius_sub_le (hρ_bound t₀ ht₀) hM_ρ x₀ dist_nonneg dist_nonneg
            (r₁ := dist x₀ (v k).1) (r₂ := dist x₀ a.1))).1])
        (fun k ↦ by dsimp only [Function.comp_apply]; linarith [(abs_le.mp
          (abs_rankMass_radius_sub_le (hρ_bound t₀ ht₀) hM_ρ x₀ dist_nonneg dist_nonneg
            (r₁ := dist x₀ (v k).1) (r₂ := dist x₀ a.1))).2])
    exact hK.2.2.1.continuousOn.comp_continuous hr fun p ↦
      rankMass_mem_Icc (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀ (dist x₀ p.1)
  have hcut_bound (p : PhaseSpace d) :
      ‖χ p • (K (rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀
        (dist x₀ p.1)) • p.2)‖ ≤ K 0 * (Rv + 1) := by
    by_cases hpv : Rv + 1 < ‖p.2‖
    · simp only [hχ_supp p hpv, zero_smul, norm_zero]
      exact mul_nonneg (hK.nonneg ⟨le_rfl, zero_le_one⟩) (by positivity)
    · push Not at hpv
      have hχ0 : 0 ≤ χ p := le_max_left _ _
      have hχ1 : χ p ≤ 1 :=
        max_le zero_le_one (by linarith [Metric.infDist_nonneg (x := p) (s := K_box)])
      have hm0 := rankMass_mem_Icc
        (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀ (dist x₀ p.1)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hχ0, Real.norm_of_nonneg (hK.nonneg hm0)]
      calc χ p * (K (rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀
              (dist x₀ p.1)) * ‖p.2‖)
          ≤ 1 * (K 0 * (Rv + 1)) :=
            mul_le_mul hχ1
              (mul_le_mul (hK.le_zero hm0) hpv (norm_nonneg p.2) (hK.nonneg ⟨le_rfl, zero_le_one⟩))
              (mul_nonneg (hK.nonneg hm0) (norm_nonneg p.2)) zero_le_one
        _ = K 0 * (Rv + 1) := one_mul _
  have hweak_frozen : Tendsto
      (fun n ↦ ∫ p, K (rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀
        (dist x₀ p.1)) • p.2 ∂(f (q_n n).1 : Measure (PhaseSpace d)))
      atTop
      (𝓝 (∫ p, K (rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀
        (dist x₀ p.1)) • p.2 ∂(f t₀ : Measure (PhaseSpace d)))) := by
    have hint_eq (t : ℝ) (ht : t ∈ s) :
        ∫ p, K (rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀ (dist x₀ p.1)) • p.2
          ∂(f t : Measure (PhaseSpace d)) =
          ∫ p, χ p • (K (rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀
            (dist x₀ p.1)) • p.2) ∂(f t : Measure (PhaseSpace d)) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr (hf_supp t ht)] with p hp; rw [hχ_one p hp, one_smul]
    simp_rw [hint_eq _ (ht_mem _), hint_eq t₀ ht₀]
    refine ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).tendsto _).comp
      (tendsto_pi_nhds.mpr fun i ↦ ?_)
    let g_i : PhaseSpace d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p ↦ (χ p • (K (rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀
        (dist x₀ p.1)) • p.2)).ofLp i)
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        (hχ_cont.smul (hw0_cont.smul continuous_snd)))
      (K 0 * (Rv + 1)) fun p ↦ (PiLp.norm_apply_le _ i).trans (hcut_bound p)
    have hcoord_int (μ : ProbabilityMeasure (PhaseSpace d)) :
        (∫ p, χ p • (K (rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀
          (dist x₀ p.1)) • p.2) ∂(μ : Measure (PhaseSpace d))).ofLp i =
          ∫ p, g_i p ∂(μ : Measure (PhaseSpace d)) := by
      have hint : Integrable (fun p : PhaseSpace d ↦ χ p • (K (rankMass (spatialMarginal (f t₀ :
          Measure (PhaseSpace d))) x₀ (dist x₀ p.1)) • p.2)) (μ : Measure (PhaseSpace d)) :=
        Integrable.of_bound (hχ_cont.smul (hw0_cont.smul continuous_snd)).aestronglyMeasurable
          (K 0 * (Rv + 1)) (.of_forall hcut_bound)
      change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i)
        (∫ p, _ ∂(μ : Measure (PhaseSpace d))) = _
      rw [← (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).integral_comp_comm hint]; rfl
    simp_rw [hcoord_int]
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hf_lim) g_i
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hK_unif ε hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hweak_frozen (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hsupp_v (t : ℝ) (ht : t ∈ s) :
      (f t : Measure (PhaseSpace d)) (Set.univ ×ˢ Metric.closedBall (0 : Space d) Rv)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (prod_mono_left (subset_univ _))) (hf_supp t ht)
  have hint1 := integrable_topCommWeight_smul_snd
    (ρ := spatialMarginal (f (q_n n).1 : Measure (PhaseSpace d))) hK (hsupp_v _ (ht_mem n))
    (q_n n).2
  have hint2 := integrable_topCommWeight_smul_snd
    (ρ := spatialMarginal (f t₀ : Measure (PhaseSpace d))) hK (hsupp_v _ (ht_mem n)) x₀
  change dist
    (topAvgVelocityField K (spatialMarginal (f (q_n n).1 : Measure (PhaseSpace d)))
      (f (q_n n).1 : Measure (PhaseSpace d)) (q_n n).2)
    (topAvgVelocityField K (spatialMarginal (f t₀ : Measure (PhaseSpace d)))
      (f t₀ : Measure (PhaseSpace d)) x₀) < ε
  rw [topAvgVelocityField_def, topAvgVelocityField_def, dist_eq_norm]
  have hsplit :
      (∫ p, K (rankMass (spatialMarginal (f (q_n n).1 : Measure (PhaseSpace d)))
        (q_n n).2 (dist (q_n n).2 p.1)) • p.2 ∂(f (q_n n).1 : Measure (PhaseSpace d))) -
      (∫ p, K (rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀ (dist x₀ p.1)) • p.2
        ∂(f t₀ : Measure (PhaseSpace d))) =
      (∫ p, (K (rankMass (spatialMarginal (f (q_n n).1 : Measure (PhaseSpace d)))
        (q_n n).2 (dist (q_n n).2 p.1)) -
        K (rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀ (dist x₀ p.1))) • p.2
        ∂(f (q_n n).1 : Measure (PhaseSpace d))) +
      ((∫ p, K (rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀ (dist x₀ p.1)) • p.2
        ∂(f (q_n n).1 : Measure (PhaseSpace d))) -
        (∫ p, K (rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀ (dist x₀ p.1)) • p.2
          ∂(f t₀ : Measure (PhaseSpace d)))) := by
    simp_rw [sub_smul]; rw [integral_sub hint1 hint2, sub_add_sub_cancel]
  rw [hsplit]
  have hpiece1 :
      ‖∫ p, (K (rankMass (spatialMarginal (f (q_n n).1 : Measure (PhaseSpace d)))
        (q_n n).2 (dist (q_n n).2 p.1)) -
        K (rankMass (spatialMarginal (f t₀ : Measure (PhaseSpace d))) x₀ (dist x₀ p.1))) • p.2
        ∂(f (q_n n).1 : Measure (PhaseSpace d))‖ ≤ ε / 2 := by
    refine (norm_integral_le_of_norm_le_const (C := ε / 2) ?_).trans_eq (by simp)
    filter_upwards [ae_iff.mpr (hf_supp _ (ht_mem n))] with p hp
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (by simpa using hp.2) (abs_nonneg _)).trans
      (hN₁ n ((le_max_left N₁ N₂).trans hn) p.1 hp.1).le
  have hpiece2 := hN₂ n ((le_max_right N₁ N₂).trans hn)
  rw [dist_eq_norm] at hpiece2
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Joint `(t, x, v)` continuity of `topCuckerSmaleField`** along a weakly continuous curve of
uniformly bounded-density, uniformly compactly supported probability measures. -/
theorem continuousOn_topCuckerSmaleField {d : ℕ} [NeZero d]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {s : Set ℝ} {f : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hf_cont : ContinuousOn f s) {M_f Rx Rv : ℝ} (hMf : 0 ≤ M_f) (hRx : 0 ≤ Rx) (hRv : 0 ≤ Rv)
    (hf_dens : ∀ t ∈ s,
      HasBoundedDensity (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) M_f)
    (hf_supp : ∀ t ∈ s,
      (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0) :
    ContinuousOn
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        topCuckerSmaleField K
          (spatialMarginal (f q.1 : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
          (f q.1 : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) q.2.1 q.2.2)
      (s ×ˢ Set.univ) := by
  set c_d := (volume : Measure (Space d)).real (Metric.closedBall 0 1)
  set M_ρ : ℝ := M_f * c_d * Rv ^ d
  have hA_cont := continuousOn_topAvgVelocityField hK hf_cont hMf hRx hRv hf_dens hf_supp
  refine ((hA_cont.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
    (fun _ (hq : _ ∈ s ×ˢ Set.univ) ↦ ⟨hq.1, trivial⟩)).sub
    ((continuous_snd.comp continuous_snd).const_smul γ).continuousOn).congr fun q hq ↦ ?_
  have hsupp_v : (f q.1 : Measure (PhaseSpace d))
      (Set.univ ×ˢ Metric.closedBall (0 : Space d) Rv)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (prod_mono_left (subset_univ _))) (hf_supp q.1 hq.1)
  have hvel_int : Integrable Prod.snd (f q.1 : Measure (PhaseSpace d)) :=
    Integrable.of_bound continuous_snd.aestronglyMeasurable Rv
      (by filter_upwards [ae_iff.mpr hsupp_v] with p hp; simpa using hp)
  have hρ_q : HasBoundedDensity (spatialMarginal (f q.1 : Measure (PhaseSpace d))) M_ρ := by
    have h1 := hasBoundedDensity_spatialMarginal hsupp_v (hf_dens q.1 hq.1)
    rwa [volume_real_closedBall_euclidean d 0 hRv, ← mul_assoc] at h1
  dsimp only [Pi.sub_apply, Function.comp_apply, Pi.smul_apply]
  rw [topCuckerSmaleField_eq_topAvgVelocityField_sub_smul_of_continuousOn hρ_q hvel_int
    hK.2.2.1.continuousOn q.2.1 q.2.2, hK.2.2.2]

private theorem inner_topCuckerSmaleField_le_of_supp_v {d : ℕ}
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ] {Rv_max : ℝ} (hRv : 0 ≤ Rv_max)
    (hsupp_v : μ (Set.univ ×ˢ Metric.closedBall 0 Rv_max)ᶜ = 0)
    (x v : Space d) (hv : Rv_max < ‖v‖) :
    inner ℝ v (topCuckerSmaleField K (spatialMarginal μ) μ x v) ≤ 0 := by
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
    simp_rw [smul_sub]
    exact hint1.sub hint2
  change (innerSL ℝ v) (∫ p, _ ∂μ) ≤ 0
  rw [← (innerSL ℝ v).integral_comp_comm hint]
  refine integral_nonpos_of_ae ?_
  filter_upwards [ae_iff.mpr hsupp_v] with p hp
  simp only [Set.mem_prod, Set.mem_univ, Metric.mem_closedBall, dist_zero_right, true_and] at hp
  have hm := rankMass_mem_Icc (spatialMarginal μ) x (dist x p.1)
  change inner ℝ v (K (rankMass (spatialMarginal μ) x (dist x p.1)) • (p.2 - v)) ≤ 0
  rw [inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
  have hin : inner ℝ v p.2 ≤ ‖v‖ * Rv_max :=
    (real_inner_le_norm v p.2).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  refine mul_nonpos_of_nonneg_of_nonpos (hK.nonneg hm) ?_
  nlinarith [norm_nonneg v, hRv]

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

/-- **A priori velocity and position support bound** for any trajectory `(X, V)` of
`topCuckerSmaleField` on `[0, T]`. -/
theorem apriori_topTrajectory_bound {d : ℕ}
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {f : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {T Rv_max : ℝ} (hRv : 0 ≤ Rv_max)
    (hf_supp : ∀ t ∈ Set.Icc 0 T,
      (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (Set.univ ×ˢ Metric.closedBall 0 Rv_max)ᶜ = 0)
    {X V : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX_cont : ContinuousOn X (Set.Icc 0 T)) (hV_cont : ContinuousOn V (Set.Icc 0 T))
    (hX_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt X (V t) t)
    (hV_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt V
      (topCuckerSmaleField K
        (spatialMarginal (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
        (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (X t) (V t)) t) :
    ∀ t ∈ Set.Icc 0 T,
      ‖V t‖ ≤ max ‖V 0‖ Rv_max ∧ ‖X t‖ ≤ ‖X 0‖ + T * max ‖V 0‖ Rv_max := by
  have hV_bound : ∀ t ∈ Set.Icc 0 T, ‖V t‖ ≤ max ‖V 0‖ Rv_max :=
    norm_le_max_of_hasDerivAt_norm_sq_nonpos hRv hV_cont hV_deriv fun t ht hVt ↦
      inner_topCuckerSmaleField_le_of_supp_v hK hRv (hf_supp t ⟨ht.1.le, ht.2.le⟩) (X t) (V t) hVt
  have hX_bound := norm_sub_le_integral_of_hasDerivAt hX_cont hV_cont hX_deriv hV_bound
  intro t ht
  exact ⟨hV_bound t ht, (hX_bound t ht).trans (by gcongr; exact ht.2)⟩

/-- **Uniqueness of individual characteristic trajectories on `[0, T]`** (Lemma 4.2 uniqueness). -/
theorem eq_topFlowSolution_of_hasDerivAt_Ioo {d : ℕ} [NeZero d]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {f : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {T M_f Rx Rv : ℝ} (hf_cont : ContinuousOn f (Set.Icc 0 T)) (hT : 0 ≤ T)
    (hMf : 0 ≤ M_f) (hRx : 0 ≤ Rx) (hRv : 0 ≤ Rv)
    (hf_dens : ∀ t ∈ Set.Icc 0 T,
      HasBoundedDensity (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) M_f)
    (hf_supp : ∀ t ∈ Set.Icc 0 T,
      (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0)
    {Φ : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hΦ : IsTopFlowSolution K f T Φ)
    {X V : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX_cont : ContinuousOn X (Set.Icc 0 T)) (hV_cont : ContinuousOn V (Set.Icc 0 T))
    (hX_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt X (V t) t)
    (hV_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt V
      (topCuckerSmaleField K
        (spatialMarginal (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
        (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (X t) (V t)) t) :
    ∀ t ∈ Set.Icc 0 T, (X t, V t) = Φ t (X 0, V 0) := by
  set c_d := (volume : Measure (Space d)).real (Metric.closedBall 0 1)
  have hc_nn : 0 ≤ c_d := ENNReal.toReal_nonneg
  set M_ρ : ℝ := M_f * c_d * Rv ^ d; have hM_ρ : 0 ≤ M_ρ := by positivity
  have hsupp_v (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      (f t : Measure (PhaseSpace d)) (Set.univ ×ˢ Metric.closedBall (0 : Space d) Rv)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (prod_mono_left (subset_univ _))) (hf_supp t ht)
  have hρ_bound (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasBoundedDensity (spatialMarginal (f t : Measure (PhaseSpace d))) M_ρ := by
    have h1 := hasBoundedDensity_spatialMarginal (hsupp_v t ht) (hf_dens t ht)
    rwa [volume_real_closedBall_euclidean d 0 hRv, ← mul_assoc] at h1
  set z₀ : PhaseSpace d := (X 0, V 0)
  set R_x0 : ℝ := ‖X 0‖ + T * max ‖V 0‖ Rv; have hRx0 : 0 ≤ R_x0 := by positivity
  have hbound1 := apriori_topTrajectory_bound hK hRv hsupp_v hX_cont hV_cont hX_deriv hV_deriv
  have hbound2 := apriori_topTrajectory_bound hK hRv hsupp_v
    (continuous_fst.comp_continuousOn (hΦ.2.1 z₀))
    (continuous_snd.comp_continuousOn (hΦ.2.1 z₀))
    (fun t ht ↦ (hΦ.2.2.2 z₀ t ht).1) (fun t ht ↦ (hΦ.2.2.2 z₀ t ht).2)
  have hΦ0 : Φ 0 z₀ = z₀ := hΦ.1 z₀
  set clampT : ℝ → ℝ := fun t ↦ max 0 (min t T)
  have hclampT_mem (t : ℝ) : clampT t ∈ Set.Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hclampT_eq {t : ℝ} (ht : t ∈ Set.Icc 0 T) : clampT t = t := by
    simp [clampT, min_eq_left ht.2, max_eq_right ht.1]
  let A_trunc : ℝ → Space d → Space d := fun t x ↦
    topAvgVelocityField K (spatialMarginal (f (clampT t) : Measure (PhaseSpace d)))
      (f (clampT t) : Measure (PhaseSpace d)) (radialProj R_x0 x)
  have hA_cont : Continuous (Function.uncurry A_trunc) :=
    (continuousOn_topAvgVelocityField hK hf_cont hMf hRx hRv hf_dens hf_supp).comp_continuous
      (((continuous_const.max (continuous_id.min continuous_const)).comp continuous_fst).prodMk
        ((lipschitzWith_radialProj hRx0).continuous.comp continuous_snd))
      fun q ↦ ⟨hclampT_mem q.1, trivial⟩
  set L_A : ℝ≥0 := ⟨(L_K : ℝ) * (2 * (d : ℝ) * c_d * M_ρ * (R_x0 + Rx) ^ (d - 1)) * Rv,
    by positivity⟩
  have hA_lip (t : ℝ) : LipschitzWith L_A (A_trunc t) := by
    have hlip_on := lipschitzOnWith_topAvgVelocityField_closedBall hK hM_ρ hRx hRv hRx0
      (hρ_bound _ (hclampT_mem t)) (hf_supp _ (hclampT_mem t))
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hx : radialProj R_x0 x ∈ Metric.closedBall 0 R_x0 := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialProj_le hRx0 x
    have hy : radialProj R_x0 y ∈ Metric.closedBall 0 R_x0 := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialProj_le hRx0 y
    exact (hlip_on.dist_le_mul _ hx _ hy).trans (mul_le_mul_of_nonneg_left
      (by simpa using (lipschitzWith_radialProj hRx0).dist_le_mul x y) L_A.coe_nonneg)
  have hv_cont := continuous_uncurry_shearDampedField hA_cont γ
  have hv_lip := lipschitzWith_shearDampedField γ hA_lip
  have hv_bound := exists_norm_zero_le_shearDampedField (A := A_trunc) γ
    ⟨K 0 * Rv, fun t ↦ by
      have h := norm_topCuckerSmaleField_le K
        (ρ := spatialMarginal (f (clampT t) : Measure (PhaseSpace d)))
        (hsupp_v _ (hclampT_mem t)) (fun z hz ↦ ⟨hK.nonneg hz, hK.le_zero hz⟩)
        (radialProj R_x0 0) 0
      simpa [topCuckerSmaleField_def, topAvgVelocityField_def, A_trunc] using h⟩
  have hode1 : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s ↦ (X s, V s)) (shearDampedField A_trunc γ t (X t, V t)) t := fun t ht ↦ by
    have htIcc : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have hvel_int : Integrable Prod.snd (f t : Measure (PhaseSpace d)) :=
      Integrable.of_bound continuous_snd.aestronglyMeasurable Rv
        (by filter_upwards [ae_iff.mpr (hsupp_v t htIcc)] with p hp; simpa using hp)
    refine (hX_deriv t ht).prodMk ((hV_deriv t ht).congr_deriv ?_)
    rw [topCuckerSmaleField_eq_topAvgVelocityField_sub_smul_of_continuousOn
      (hρ_bound t htIcc) hvel_int hK.2.2.1.continuousOn (X t) (V t), hK.2.2.2]
    dsimp only [A_trunc]; rw [hclampT_eq htIcc, radialProj_eq_self (hbound1 t htIcc).2]
  have hode2 : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s ↦ Φ s z₀) (shearDampedField A_trunc γ t (Φ t z₀)) t := fun t ht ↦ by
    have htIcc : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have hvel_int : Integrable Prod.snd (f t : Measure (PhaseSpace d)) :=
      Integrable.of_bound continuous_snd.aestronglyMeasurable Rv
        (by filter_upwards [ae_iff.mpr (hsupp_v t htIcc)] with p hp; simpa using hp)
    refine (hΦ.2.2.2 z₀ t ht).1.prodMk ((hΦ.2.2.2 z₀ t ht).2.congr_deriv ?_)
    rw [topCuckerSmaleField_eq_topAvgVelocityField_sub_smul_of_continuousOn
      (hρ_bound t htIcc) hvel_int hK.2.2.1.continuousOn (Φ t z₀).1 (Φ t z₀).2, hK.2.2.2]
    dsimp only [A_trunc]
    have hΦ_norm : ‖(Φ t z₀).1‖ ≤ R_x0 := by
      have hb := (hbound2 t htIcc).2; simpa [hΦ0, z₀, R_x0] using hb
    rw [hclampT_eq htIcc, radialProj_eq_self hΦ_norm]
  have heq1 := eq_nonautonomousFlow_of_hasDerivAt_Ioo (shearDampedField A_trunc γ) hv_cont hv_lip
    hv_bound (hX_cont.prodMk hV_cont) hode1
  have heq2 := eq_nonautonomousFlow_of_hasDerivAt_Ioo (shearDampedField A_trunc γ) hv_cont hv_lip
    hv_bound (hΦ.2.1 z₀) hode2
  intro t ht; rw [heq1 t ht, heq2 t ht, hΦ0]

/-- **Lemma 4.2 (``): global existence and uniqueness of characteristic
flow.** -/
theorem exists_unique_topFlowSolution {d : ℕ} [NeZero d]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {f : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hf_cont : ContinuousOn f (Set.Ici 0)) {r Rx Rv : ℝ → ℝ}
    (hr_cont : ContinuousOn r (Set.Ici 0))
    (hRx0 : 0 ≤ Rx 0) (hRv0 : 0 ≤ Rv 0)
    (hRx_mono : MonotoneOn Rx (Set.Ici 0)) (hRv_mono : MonotoneOn Rv (Set.Ici 0))
    (hf_dens : ∀ t ≥ 0,
      HasBoundedDensity (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (r t))
    (hf_supp : ∀ t ≥ 0,
      (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall 0 (Rx t) ×ˢ Metric.closedBall 0 (Rv t))ᶜ = 0)
    {T : ℝ} (hT : 0 < T) :
    ∃ Φ : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      IsTopFlowSolution K f T Φ ∧
      ∀ Ψ, IsTopFlowSolution K f T Ψ → ∀ t ∈ Set.Icc 0 T, ∀ z, Ψ t z = Φ t z := by
  set c_d := (volume : Measure (Space d)).real (Metric.closedBall 0 1)
  have hc_nn : 0 ≤ c_d := ENNReal.toReal_nonneg
  obtain ⟨M_f, hM_f_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hr_cont.mono Set.Icc_subset_Ici_self)
  have hMf_nn : 0 ≤ M_f := (hf_dens 0 le_rfl).nonneg.trans
    ((le_abs_self (r 0)).trans (by simpa using hM_f_bound 0 ⟨le_rfl, hT.le⟩))
  have hRxT : 0 ≤ Rx T := hRx0.trans (hRx_mono (by simp) (by simp [hT.le]) hT.le)
  have hRvT : 0 ≤ Rv T := hRv0.trans (hRv_mono (by simp) (by simp [hT.le]) hT.le)
  have hf_dens_T : ∀ t ∈ Set.Icc 0 T, HasBoundedDensity (f t : Measure (PhaseSpace d)) M_f :=
    fun t ht ↦ hasBoundedDensity_mono
      ((le_abs_self (r t)).trans (by simpa using hM_f_bound t ht)) (hf_dens t ht.1)
  have hf_supp_T : ∀ t ∈ Set.Icc 0 T,
      (f t : Measure (PhaseSpace d))
        (Metric.closedBall 0 (Rx T) ×ˢ Metric.closedBall 0 (Rv T))ᶜ = 0 :=
    fun t ht ↦ measure_mono_null (compl_subset_compl.mpr
      (prod_mono (Metric.closedBall_subset_closedBall (hRx_mono ht.1 (by simp [hT.le]) ht.2))
        (Metric.closedBall_subset_closedBall (hRv_mono ht.1 (by simp [hT.le]) ht.2))))
      (hf_supp t ht.1)
  have hsupp_v (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      (f t : Measure (PhaseSpace d)) (Set.univ ×ˢ Metric.closedBall (0 : Space d) (Rv T))ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (prod_mono_left (subset_univ _))) (hf_supp_T t ht)
  set M_ρ : ℝ := M_f * c_d * (Rv T) ^ d; have hM_ρ : 0 ≤ M_ρ := by positivity
  have hρ_bound (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasBoundedDensity (spatialMarginal (f t : Measure (PhaseSpace d))) M_ρ := by
    have h1 := hasBoundedDensity_spatialMarginal (hsupp_v t ht) (hf_dens_T t ht)
    rwa [volume_real_closedBall_euclidean d 0 hRvT, ← mul_assoc] at h1
  set clampT : ℝ → ℝ := fun t ↦ max 0 (min t T)
  have hclampT_mem (t : ℝ) : clampT t ∈ Set.Icc 0 T :=
    ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  have hclampT_eq {t : ℝ} (ht : t ∈ Set.Icc 0 T) : clampT t = t := by
    simp [clampT, min_eq_left ht.2, max_eq_right ht.1]
  let R_box (n : ℕ) : ℝ := ((n : ℝ) + 1) + T * max ((n : ℝ) + 1) (Rv T)
  have hR_box_nn (n : ℕ) : 0 ≤ R_box n := by dsimp only [R_box]; positivity
  let A_n (n : ℕ) (t : ℝ) (x : Space d) : Space d :=
    topAvgVelocityField K (spatialMarginal (f (clampT t) : Measure (PhaseSpace d)))
      (f (clampT t) : Measure (PhaseSpace d)) (radialProj (R_box n) x)
  have hA_n_cont (n : ℕ) : Continuous (Function.uncurry (A_n n)) :=
    (continuousOn_topAvgVelocityField hK (hf_cont.mono Set.Icc_subset_Ici_self)
      hMf_nn hRxT hRvT hf_dens_T hf_supp_T).comp_continuous
      (((continuous_const.max (continuous_id.min continuous_const)).comp continuous_fst).prodMk
        ((lipschitzWith_radialProj (hR_box_nn n)).continuous.comp continuous_snd))
      fun q ↦ ⟨hclampT_mem q.1, trivial⟩
  let L_A_n (n : ℕ) : ℝ≥0 :=
    ⟨(L_K : ℝ) * (2 * (d : ℝ) * c_d * M_ρ * (R_box n + Rx T) ^ (d - 1)) * Rv T,
      by have := hR_box_nn n; positivity⟩
  have hA_n_lip (n : ℕ) (t : ℝ) : LipschitzWith (L_A_n n) (A_n n t) := by
    have hlip_on := lipschitzOnWith_topAvgVelocityField_closedBall hK hM_ρ hRxT hRvT (hR_box_nn n)
      (hρ_bound _ (hclampT_mem t)) (hf_supp_T _ (hclampT_mem t))
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hx : radialProj (R_box n) x ∈ Metric.closedBall 0 (R_box n) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialProj_le (hR_box_nn n) x
    have hy : radialProj (R_box n) y ∈ Metric.closedBall 0 (R_box n) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialProj_le (hR_box_nn n) y
    exact (hlip_on.dist_le_mul _ hx _ hy).trans (mul_le_mul_of_nonneg_left
      (by simpa using (lipschitzWith_radialProj (hR_box_nn n)).dist_le_mul x y)
      (L_A_n n).coe_nonneg)
  have hv_n_cont (n : ℕ) := continuous_uncurry_shearDampedField (hA_n_cont n) γ
  have hv_n_lip (n : ℕ) := lipschitzWith_shearDampedField γ (hA_n_lip n)
  have hv_n_bound (n : ℕ) := exists_norm_zero_le_shearDampedField (A := A_n n) γ
    ⟨K 0 * Rv T, fun t ↦ by
      have h := norm_topCuckerSmaleField_le K
        (ρ := spatialMarginal (f (clampT t) : Measure (PhaseSpace d)))
        (hsupp_v _ (hclampT_mem t)) (fun z hz ↦ ⟨hK.nonneg hz, hK.le_zero hz⟩)
        (radialProj (R_box n) 0) 0
      simpa [topCuckerSmaleField_def, topAvgVelocityField_def, A_n] using h⟩
  let Φ_n (n : ℕ) (t : ℝ) (z : PhaseSpace d) : PhaseSpace d :=
    ODE.nonautonomousFlow (shearDampedField (A_n n) γ) (hv_n_cont n) (hv_n_lip n)
      (hv_n_bound n) 0 t z
  have hΦ_n_ball (n : ℕ) {z : PhaseSpace d} (hz1 : ‖z.1‖ ≤ (n : ℝ) + 1) (hz2 : ‖z.2‖ ≤ (n : ℝ) + 1)
      {t : ℝ} (ht : t ∈ Set.Icc 0 T) : ‖(Φ_n n t z).1‖ ≤ R_box n := by
    have hΦ_cont := ODE.continuous_nonautonomousFlow_right (shearDampedField (A_n n) γ)
      (hv_n_cont n) (hv_n_lip n) (hv_n_bound n) 0 z
    have hΦ_deriv (s : ℝ) := ODE.hasDerivAt_nonautonomousFlow (shearDampedField (A_n n) γ)
      (hv_n_cont n) (hv_n_lip n) (hv_n_bound n) 0 s z
    have hV_le : ∀ s ∈ Set.Icc 0 T, ‖(Φ_n n s z).2‖ ≤ max ‖z.2‖ (Rv T) := by
      have hraw := norm_le_max_of_hasDerivAt_norm_sq_nonpos (T := T) hRvT
        (continuous_snd.comp hΦ_cont).continuousOn
        (fun s _ ↦ (ContinuousLinearMap.snd ℝ (Space d) (Space d)).hasFDerivAt.comp_hasDerivAt s
          (hΦ_deriv s))
        fun s hs hVs ↦ ?_
      · simpa [Φ_n] using hraw
      · have hsIcc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le⟩
        have hvel_int : Integrable Prod.snd (f s : Measure (PhaseSpace d)) :=
          Integrable.of_bound continuous_snd.aestronglyMeasurable (Rv T)
            (by filter_upwards [ae_iff.mpr (hsupp_v s hsIcc)] with p hp; simpa using hp)
        have hderiv_eq : (shearDampedField (A_n n) γ s (Φ_n n s z)).2 =
            topCuckerSmaleField K (spatialMarginal (f s : Measure (PhaseSpace d)))
              (f s : Measure (PhaseSpace d)) (radialProj (R_box n) (Φ_n n s z).1)
              (Φ_n n s z).2 := by
          rw [shearDampedField_def]
          rw [topCuckerSmaleField_eq_topAvgVelocityField_sub_smul_of_continuousOn
            (hρ_bound s hsIcc) hvel_int hK.2.2.1.continuousOn _ _, hK.2.2.2]
          dsimp only [A_n]; rw [hclampT_eq hsIcc]
        change inner ℝ (Φ_n n s z).2 (shearDampedField (A_n n) γ s (Φ_n n s z)).2 ≤ 0
        rw [hderiv_eq]
        exact inner_topCuckerSmaleField_le_of_supp_v hK hRvT (hsupp_v s hsIcc) _ _ hVs
    have hX_le := norm_sub_le_integral_of_hasDerivAt
      (continuous_fst.comp hΦ_cont).continuousOn (continuous_snd.comp hΦ_cont).continuousOn
      (fun s _ ↦ (ContinuousLinearMap.fst ℝ (Space d) (Space d)).hasFDerivAt.comp_hasDerivAt s
        (hΦ_deriv s)) hV_le t ht
    have h0 : (Φ_n n 0 z).1 = z.1 := by simp [Φ_n]
    change ‖(Φ_n n t z).1‖ ≤ ‖(Φ_n n 0 z).1‖ + t * max ‖z.2‖ (Rv T) at hX_le
    rw [h0] at hX_le
    calc ‖(Φ_n n t z).1‖ ≤ ‖z.1‖ + t * max ‖z.2‖ (Rv T) := hX_le
      _ ≤ ((n : ℝ) + 1) + T * max ((n : ℝ) + 1) (Rv T) := by gcongr; exact ht.2
      _ = R_box n := rfl
  let idx (z : PhaseSpace d) : ℕ := ⌈max ‖z.1‖ ‖z.2‖⌉₊
  let Φ : ℝ → PhaseSpace d → PhaseSpace d := fun t z ↦ Φ_n (idx z) t z
  have hΦ_sol_n (n : ℕ) {z : PhaseSpace d} (hz1 : ‖z.1‖ ≤ (n : ℝ) + 1)
      (hz2 : ‖z.2‖ ≤ (n : ℝ) + 1) :
      Φ_n n 0 z = z ∧ ContinuousOn (fun t ↦ Φ_n n t z) (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Ioo 0 T,
        HasDerivAt (fun s ↦ (Φ_n n s z).1) (Φ_n n t z).2 t ∧
        HasDerivAt (fun s ↦ (Φ_n n s z).2)
          (topCuckerSmaleField K (spatialMarginal (f t : Measure (PhaseSpace d)))
            (f t : Measure (PhaseSpace d)) (Φ_n n t z).1 (Φ_n n t z).2) t := by
    refine ⟨by simp [Φ_n], (ODE.continuous_nonautonomousFlow_right _ _ _ _ 0 z).continuousOn,
      fun t ht ↦ ?_⟩
    have htIcc : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have hderiv := ODE.hasDerivAt_nonautonomousFlow (shearDampedField (A_n n) γ)
      (hv_n_cont n) (hv_n_lip n) (hv_n_bound n) 0 t z
    have hvel_int : Integrable Prod.snd (f t : Measure (PhaseSpace d)) :=
      Integrable.of_bound continuous_snd.aestronglyMeasurable (Rv T)
        (by filter_upwards [ae_iff.mpr (hsupp_v t htIcc)] with p hp; simpa using hp)
    refine ⟨(ContinuousLinearMap.fst ℝ (Space d) (Space d)).hasFDerivAt.comp_hasDerivAt t hderiv,
      ((ContinuousLinearMap.snd ℝ (Space d) (Space d)).hasFDerivAt.comp_hasDerivAt t
        hderiv).congr_deriv ?_⟩
    change (shearDampedField (A_n n) γ t (Φ_n n t z)).2 = _
    rw [shearDampedField_def, topCuckerSmaleField_eq_topAvgVelocityField_sub_smul_of_continuousOn
      (hρ_bound t htIcc) hvel_int hK.2.2.1.continuousOn _ _, hK.2.2.2]
    dsimp only [A_n]; rw [hclampT_eq htIcc, radialProj_eq_self (hΦ_n_ball n hz1 hz2 htIcc)]
  have hidx_le (z : PhaseSpace d) : ‖z.1‖ ≤ (idx z : ℝ) + 1 ∧ ‖z.2‖ ≤ (idx z : ℝ) + 1 := by
    have hle : max ‖z.1‖ ‖z.2‖ ≤ (idx z : ℝ) := Nat.le_ceil _
    exact ⟨(le_max_left _ _).trans (by linarith), (le_max_right _ _).trans (by linarith)⟩
  have hΦ_meas : ∀ t ∈ Set.Icc 0 T, Measurable (Φ t) := fun t ht u hu ↦ by
    let B (n : ℕ) : Set (PhaseSpace d) :=
      Metric.closedBall (0 : Space d) ((n : ℝ) + 1) ×ˢ Metric.closedBall (0 : Space d) ((n : ℝ) + 1)
    have hpre : Φ t ⁻¹' u = ⋃ n : ℕ, B n ∩ Φ_n n t ⁻¹' u := by
      ext z; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hzu
        exact ⟨idx z, ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (hidx_le z).1,
          by rw [Metric.mem_closedBall, dist_zero_right]; exact (hidx_le z).2⟩, hzu⟩
      · rintro ⟨n, hz, hnu⟩
        simp only [B, Set.mem_prod, Metric.mem_closedBall, dist_zero_right] at hz
        have hsn := hΦ_sol_n n hz.1 hz.2
        have hsi := hΦ_sol_n (idx z) (hidx_le z).1 (hidx_le z).2
        have heq := eq_nonautonomousFlow_of_hasDerivAt_Ioo (shearDampedField (A_n n) γ)
          (hv_n_cont n) (hv_n_lip n) (hv_n_bound n) hsi.2.1 (fun s hs ↦ by
            have hsIcc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le⟩
            have hvel_int : Integrable Prod.snd (f s : Measure (PhaseSpace d)) :=
              Integrable.of_bound continuous_snd.aestronglyMeasurable (Rv T)
                (by filter_upwards [ae_iff.mpr (hsupp_v s hsIcc)] with p hp; simpa using hp)
            refine (hsi.2.2 s hs).1.prodMk ((hsi.2.2 s hs).2.congr_deriv ?_)
            rw [topCuckerSmaleField_eq_topAvgVelocityField_sub_smul_of_continuousOn
              (hρ_bound s hsIcc) hvel_int hK.2.2.1.continuousOn _ _, hK.2.2.2]
            have hbi := apriori_topTrajectory_bound hK hRvT hsupp_v
              (continuous_fst.comp_continuousOn hsi.2.1) (continuous_snd.comp_continuousOn hsi.2.1)
              (fun r hr ↦ (hsi.2.2 r hr).1) (fun r hr ↦ (hsi.2.2 r hr).2) s hsIcc
            have h_norm : ‖(Φ_n (idx z) s z).1‖ ≤ R_box n := by
              have h0i : (Φ_n (idx z) 0 z).1 = z.1 := by simp [Φ_n]
              have hb2 := hbi.2; change ‖(Φ_n (idx z) s z).1‖ ≤ ‖(Φ_n (idx z) 0 z).1‖ +
                T * max ‖(Φ_n (idx z) 0 z).2‖ (Rv T) at hb2
              have h0v : (Φ_n (idx z) 0 z).2 = z.2 := by simp [Φ_n]
              rw [h0i, h0v] at hb2
              calc ‖(Φ_n (idx z) s z).1‖ ≤ ‖z.1‖ + T * max ‖z.2‖ (Rv T) := hb2
                _ ≤ ((n : ℝ) + 1) + T * max ((n : ℝ) + 1) (Rv T) := by
                    gcongr; exacts [hz.1, hz.2]
                _ = R_box n := rfl
            dsimp only [A_n]; rw [hclampT_eq hsIcc, radialProj_eq_self h_norm]) t ht
        have hΦeq : Φ t z = Φ_n n t z := by
          dsimp only [Φ]; rw [heq]; simp [Φ_n]
        rwa [hΦeq]
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦
      (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).measurableSet.inter
        ((ODE.lipschitzWith_nonautonomousFlow _ _ _ _ 0 t).continuous.measurable hu)
  have hΦ_isSol : IsTopFlowSolution K f T Φ :=
    ⟨fun z ↦ (hΦ_sol_n (idx z) (hidx_le z).1 (hidx_le z).2).1,
     fun z ↦ (hΦ_sol_n (idx z) (hidx_le z).1 (hidx_le z).2).2.1,
     hΦ_meas,
     fun z t ht ↦ (hΦ_sol_n (idx z) (hidx_le z).1 (hidx_le z).2).2.2 t ht⟩
  refine ⟨Φ, hΦ_isSol, fun Ψ hΨ t ht z ↦ ?_⟩
  have heq := eq_topFlowSolution_of_hasDerivAt_Ioo hK (hf_cont.mono Set.Icc_subset_Ici_self)
    hT.le hMf_nn hRxT hRvT hf_dens_T hf_supp_T hΦ_isSol
    (continuous_fst.comp_continuousOn (hΨ.2.1 z))
    (continuous_snd.comp_continuousOn (hΨ.2.1 z))
    (fun s hs ↦ (hΨ.2.2.2 z s hs).1)
    (fun s hs ↦ (hΨ.2.2.2 z s hs).2) t ht
  simpa [hΨ.1 z] using heq

end FieldRegularityAndFlow

end Papers.arxiv_2110_08099
end
