module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pertti Mattila, "Parabolic rectifiability,
   tangent planes and tangent measures", arXiv:2103.16401, https://arxiv.org/abs/2103.16401.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16401.EuclideanRectifiability

import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Metric Space Rectifiability in Parabolic Space

This module formalizes Section 7 (`\label{Other}`, lines 836–892) of Pertti Mattila's
*Parabolic rectifiability, tangent planes and tangent measures* (`arXiv:2103.16401v4`):

1. **Nullity of codimension-$1$ Lipschitz images (Theorem 7.2 `\label{Lip0}`, lines 864–878)**:
   * `ParabolicSpace.hausdorffMeasure_image_eq_zero_of_lipschitzOnWith`: for every
     $A \subseteq \mathbb{R}^{n + 1}$ and Lipschitz $f : A \to \mathbb{P}^n$,
     $\mathcal{H}^{n + 1}(f(A)) = 0$.
   * `ParabolicSpace.hausdorffMeasure_eq_zero_of_isAmbrosioKirchheimRectifiable_succ`: every
     Ambrosio–Kirchheim $(n + 1)$-rectifiable set in $\mathbb{P}^n$ is $\mathcal{H}^{n + 1}$-null.
2. **Equivalence of horizontal parabolic and Ambrosio–Kirchheim rectifiability
   (Theorem 7.1 `\label{AKhor}`, lines 851–860 & 881–892)**:
   * `ParabolicSpace.isHorizontallyParabolicRectifiable_iff_isAmbrosioKirchheimRectifiable`: for
     $1 \le m \le n$, horizontal parabolic $m$-rectifiability and Ambrosio–Kirchheim
     $m$-rectifiability coincide in $\mathbb{P}^n$, proved directly via Rademacher's theorem and
     density-point quadratic $t$-decay without passing through Heisenberg groups.
   * `ParabolicSpace.IsHorizontalLipschitzGraph.isHorizontallyParabolicRectifiable`: every
     horizontal $m$-Lipschitz graph is horizontally parabolic $m$-rectifiable.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_16401

open Filter Function LinearMap MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParabolicSpace

noncomputable section

section Section7
variable {n m : ℕ}

private lemma exists_fin_grid_Icc' {K : ℕ} (hK : 1 ≤ K) {a w t : ℝ} (hw : 0 < w)
    (hat : a ≤ t) (htK : t ≤ a + (K : ℝ) * w) :
    ∃ j : Fin K, t ∈ Icc (a + (j : ℝ) * w) (a + ((j : ℝ) + 1) * w) := by
  let j : ℕ := min (K - 1) ⌊(t - a) / w⌋₊
  have hj_lt : j < K := by omega
  refine ⟨⟨j, hj_lt⟩, ?_, ?_⟩
  · have h1 : (j : ℝ) ≤ ⌊(t - a) / w⌋₊ := by exact_mod_cast min_le_right _ _
    linarith [(le_div_iff₀ hw).1 (h1.trans (Nat.floor_le (div_nonneg (sub_nonneg.2 hat) hw.le)))]
  · by_cases hmin : ⌊(t - a) / w⌋₊ < K
    · have hj_eq : j = ⌊(t - a) / w⌋₊ := min_eq_right (by omega)
      linarith [(div_lt_iff₀ hw).1 (hj_eq ▸ Nat.lt_floor_add_one ((t - a) / w))]
    · have hj_eq : j = K - 1 := min_eq_left (by omega)
      have hadd : (((⟨j, hj_lt⟩ : Fin K) : ℝ) + 1) * w = (K : ℝ) * w := by
        dsimp; rw [hj_eq, Nat.cast_sub hK]; ring
      linarith

private noncomputable def subspaceBasis' {U : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {d : ℕ} (hd : finrank ℝ U = d) : OrthonormalBasis (Fin d) ℝ U :=
  (stdOrthonormalBasis ℝ U).reindex (Fintype.equivFinOfCardEq (by simp [hd]))

private noncomputable def subspaceCoord' {U : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ U) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin d) : ℝ :=
  (b.repr (U.orthogonalProjectionOnto x)).ofLp i

private lemma abs_subspaceCoord_le' {U : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ U) (x : EuclideanSpace ℝ (Fin n)) (i : Fin d) :
    |subspaceCoord' b x i| ≤ ‖x‖ := by
  have h1 : |subspaceCoord' b x i| ≤ ‖b.repr (U.orthogonalProjectionOnto x)‖ := by
    simpa only [subspaceCoord', Real.norm_eq_abs] using
      PiLp.norm_apply_le (b.repr (U.orthogonalProjectionOnto x)) i
  rw [b.repr.norm_map] at h1
  exact h1.trans ((U.orthogonalProjectionOnto.le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg x) U.orthogonalProjectionOnto_norm_le))

private lemma norm_sq_sub_le_of_subspaceCoord_Icc' {U : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ U) {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U) {a : Fin d → ℝ} {w : ℝ}
    (h₁ : ∀ i, subspaceCoord' b x₁ i ∈ Icc (a i) (a i + w))
    (h₂ : ∀ i, subspaceCoord' b x₂ i ∈ Icc (a i) (a i + w)) :
    ‖x₁ - x₂‖ ^ 2 ≤ (d : ℝ) * w ^ 2 := by
  have hsub : x₁ - x₂ ∈ U := U.sub_mem hx₁ hx₂
  have hrepr : (⟨x₁ - x₂, hsub⟩ : U) =
      U.orthogonalProjectionOnto x₁ - U.orthogonalProjectionOnto x₂ := by
    ext1
    rw [AddSubgroupClass.coe_sub, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, ← map_sub,
      Submodule.starProjection_eq_self_iff.2 hsub]
  have hsum : ‖x₁ - x₂‖ ^ 2 =
      ∑ i : Fin d, (subspaceCoord' b x₁ i - subspaceCoord' b x₂ i) ^ 2 := by
    calc ‖x₁ - x₂‖ ^ 2
        = ‖(⟨x₁ - x₂, hsub⟩ : U)‖ ^ 2 := by rw [← Submodule.norm_coe]
      _ = ‖b.repr (U.orthogonalProjectionOnto x₁ - U.orthogonalProjectionOnto x₂)‖ ^ 2 := by
          rw [hrepr, b.repr.norm_map]
      _ = ∑ i : Fin d, (subspaceCoord' b x₁ i - subspaceCoord' b x₂ i) ^ 2 := by
          rw [map_sub, PiLp.norm_sq_eq_of_L2]
          simp [subspaceCoord', Real.norm_eq_abs, sq_abs]
  rw [hsum]
  calc ∑ i : Fin d, (subspaceCoord' b x₁ i - subspaceCoord' b x₂ i) ^ 2
      ≤ ∑ _i : Fin d, w ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_le.2 ⟨by linarith [(h₁ i).1, (h₂ i).2], by linarith [(h₁ i).2, (h₂ i).1]⟩) 2
    _ = (d : ℝ) * w ^ 2 := by simp

private lemma norm_orthProj_eq_infDist {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Submodule ℝ H) [CompleteSpace U] (v : H) :
    ‖v - U.starProjection v‖ = Metric.infDist v (U : Set H) := by
  refine le_antisymm ?_
    ((Metric.infDist_le_dist_of_mem (U.starProjection_apply_mem v)).trans_eq (dist_eq_norm v _))
  refine (Metric.le_infDist ⟨0, U.zero_mem⟩).2 fun w hw ↦ ?_
  rw [dist_eq_norm]
  have h_orth : v - U.starProjection v ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have h_mem : U.starProjection v - w ∈ U := U.sub_mem (U.starProjection_apply_mem v) hw
  have h_in : ⟪v - U.starProjection v, U.starProjection v - w⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal h_mem h_orth
  have hsq : ‖v - U.starProjection v‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by
    have heq : v - w = (v - U.starProjection v) + (U.starProjection v - w) := by abel
    rw [heq]
    conv_rhs => rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h_in, ← sq, ← sq]
    linarith [sq_nonneg ‖U.starProjection v - w‖]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- **Theorem 7.2 (`\label{Lip0}`, `main.tex` lines 864–878)**: for every subset
$A \subseteq \mathbb{R}^{n + 1}$ and Lipschitz map $f : A \to \mathbb{P}^n$,
$\mathcal{H}^{n + 1}(f(A)) = 0$. -/
theorem hausdorffMeasure_image_eq_zero_of_lipschitzOnWith
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ParabolicSpace n} {K : ℝ≥0}
    (hf : LipschitzOnWith K f A) :
    μH[((n + 1 : ℕ) : ℝ)] (f '' A) = 0 := by
  classical
  let L : ℝ := (K : ℝ) + 1
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hball_zero : ∀ R : ℕ,
      μH[((n + 1 : ℕ) : ℝ)] (f '' (A ∩ closedBall 0 ((R : ℝ) + 1))) = 0 := fun R ↦ by
    let B : Set (EuclideanSpace ℝ (Fin (n + 1))) := A ∩ closedBall 0 ((R : ℝ) + 1)
    have hfB : LipschitzOnWith K f B := hf.mono inter_subset_left
    have hft_quad : ∀ u ∈ B, ∀ v ∈ B, |(f u).t - (f v).t| ≤ L ^ 2 * ‖u - v‖ ^ 2 :=
      fun u hu v hv ↦ by
        have h1 : (f u - f v).homNorm ≤ L * ‖u - v‖ := by
          rw [← dist_eq, ← dist_eq_norm]
          exact (hfB.dist_le_mul u hu v hv).trans
            (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) dist_nonneg)
        exact (abs_t_le_homNorm_sq _).trans
          ((pow_le_pow_left₀ (homNorm_nonneg _) h1 2).trans_eq (by ring))
    let Good : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      {u₀ ∈ B | Tendsto (fun u ↦ |(f u).t - (f u₀).t| / ‖u - u₀‖ ^ 2) (𝓝[B \ {u₀}] u₀) (𝓝 0)}
    have hbad_vol : (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (B \ Good) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_tendsto_quadratic_chain hft_quad] with u₀ hu₀ ⟨hu₀B, hnot⟩
      exact hnot ⟨hu₀B, hu₀ hu₀B⟩
    have hbad_H : μH[((n + 1 : ℕ) : ℝ)] (f '' (B \ Good)) = 0 := by
      have hdom0 : μH[((n + 1 : ℕ) : ℝ)] (B \ Good) = 0 := by
        rw [← MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff,
          EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
        exact hbad_vol
      have himg :=
        (hfB.mono (sdiff_subset (s := B) (t := Good))).hausdorffMeasure_image_le
          (Nat.cast_nonneg (n + 1))
      rw [hdom0, mul_zero] at himg
      exact nonpos_iff_eq_zero.1 himg
    have hgood_H : μH[((n + 1 : ℕ) : ℝ)] (f '' Good) = 0 := by
      let ω : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      have hω0 : ω ≠ 0 := (isOpen_ball.measure_pos volume (nonempty_ball.2 zero_lt_one)).ne'
      let V_ball : ℝ≥0∞ :=
        ω⁻¹ * volume (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ((R : ℝ) + 1 + 1))
      have hV_top : V_ball ≠ ⊤ := ENNReal.mul_ne_top
        (ENNReal.inv_ne_top.2 hω0) measure_closedBall_lt_top.ne
      let C_fac : ℝ := (2 * L + 2) ^ n * (2 * √(25 * ((n : ℝ) + 1))) ^ (n + 1)
      have hC_pos : 0 < C_fac := by dsimp [C_fac]; positivity
      have hη_le : ∀ η : ℝ, 0 < η → η ≤ 1 →
          μH[((n + 1 : ℕ) : ℝ)] (f '' Good) ≤ ENNReal.ofReal (C_fac * η) * V_ball := by
        intro η hη hη1
        let Gk (k : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
          {u₀ ∈ Good | ∀ u ∈ B, ‖u - u₀‖ < 1 / ((k : ℝ) + 1) →
            |(f u).t - (f u₀).t| ≤ η ^ 2 * ‖u - u₀‖ ^ 2}
        have hGk_mono : Monotone Gk := fun k l hkl u₀ hu₀ ↦
          ⟨hu₀.1, fun u huB hlt ↦ hu₀.2 u huB (hlt.trans_le (one_div_le_one_div_of_le
            (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 1)))⟩
        have hG_cov : Good ⊆ ⋃ k : ℕ, Gk k := fun u₀ hu₀ ↦ by
          obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
            Metric.mem_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 hu₀.2 (η ^ 2) (sq_pos_of_pos hη))
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ₀_pos
          refine mem_iUnion.2 ⟨k, hu₀, fun u huB hlt ↦ ?_⟩
          by_cases hu0 : u = u₀
          · subst hu0; simp
          · have hlt_d : dist (|(f u).t - (f u₀).t| / ‖u - u₀‖ ^ 2) 0 < η ^ 2 :=
              hδ₀ ⟨mem_ball.2 ((dist_eq_norm u u₀).symm ▸ hlt.trans hk), huB, hu0⟩
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt_d
            exact ((div_le_iff₀ (sq_pos_of_pos (norm_sub_pos_iff.2 hu0))).1 hlt_d.le)
        have hGk_le : ∀ k : ℕ, μH[((n + 1 : ℕ) : ℝ)] (f '' Gk k) ≤
            ENNReal.ofReal (C_fac * η) * V_ball := fun k ↦ by
          have hr₀_pos : (0 : ℝ) < 1 / (6 * ((k : ℝ) + 1)) := by positivity
          refine hausdorffMeasure_image_le_of_vitali_cover
            (s := ((n + 1 : ℕ) : ℝ)) (R := (R : ℝ) + 1)
            (fun u (hu : u ∈ Gk k) ↦ hu.1.1.2)
            (C_diam := 2 * √(25 * ((n : ℝ) + 1))) (C_sum := C_fac * η)
            (by positivity) (by positivity) hr₀_pos fun rad hrad_pos hrad_r₀ u₀ hu₀G ↦ ?_
          have h5rad_lt : 5 * rad < 1 / ((k : ℝ) + 1) := by
            have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have h56 : 5 * (1 / (6 * ((k : ℝ) + 1))) < 1 / ((k : ℝ) + 1) := by
              rw [mul_one_div, div_lt_div_iff₀ (by positivity) hk_pos]; linarith
            linarith
          let M_grid : ℕ := ⌈2 * L / η⌉₊ + 1
          have hM1 : 1 ≤ M_grid := Nat.succ_pos _
          let w_step : ℝ := 5 * η * rad
          have hw_pos : 0 < w_step := by dsimp [w_step]; positivity
          let e_grid : (Fin n → Fin M_grid) ≃ Fin (M_grid ^ n) :=
            Fintype.equivFinOfCardEq (by simp)
          let ρ : ℝ := √(25 * ((n : ℝ) + 1)) * η * rad
          have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
          let cell (j : Fin (M_grid ^ n)) : Set (ParabolicSpace n) :=
            let α := e_grid.symm j
            let cx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦
              (f u₀).x.ofLp i - 5 * L * rad + ((α i : ℝ) + 1 / 2) * w_step
            closedBall ⟨cx, (f u₀).t⟩ ρ
          have hdiam_j : ∀ j, ediam (cell j) ≤ ENNReal.ofReal (2 * ρ) := fun j ↦ by
            refine ediam_le fun x hx y hy ↦ ?_
            rw [edist_dist]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := mem_closedBall.1 hx
            have h2 := mem_closedBall.1 hy
            rw [dist_comm] at h2
            linarith [dist_triangle x ⟨WithLp.toLp 2 fun i : Fin n ↦
              (f u₀).x.ofLp i - 5 * L * rad + ((e_grid.symm j i : ℝ) + 1 / 2) * w_step,
              (f u₀).t⟩ y]
          refine ⟨M_grid ^ n, cell, ?_, fun j ↦ (hdiam_j j).trans ?_, ?_⟩
          · rintro _ ⟨u, ⟨huG, huB⟩, rfl⟩
            have hu_norm : ‖u - u₀‖ ≤ 5 * rad := by
              simpa [dist_eq_norm] using mem_closedBall.1 huB
            have hx_le : ‖(f u).x - (f u₀).x‖ ≤ 5 * L * rad := by
              have h1 : ‖(f u).x - (f u₀).x‖ ≤ dist (f u) (f u₀) := by
                rw [dist_eq]; exact norm_x_le_homNorm (f u - f u₀)
              calc ‖(f u).x - (f u₀).x‖
                  ≤ (K : ℝ) * dist u u₀ := h1.trans (hfB.dist_le_mul u huG.1.1 u₀ hu₀G.1.1)
                _ ≤ L * (5 * rad) := by
                    rw [dist_eq_norm]
                    exact mul_le_mul (by dsimp [L]; linarith) hu_norm (norm_nonneg _) hL_pos.le
                _ = 5 * L * rad := by ring
            have ht_le : |(f u).t - (f u₀).t| ≤ 25 * η ^ 2 * rad ^ 2 := by
              have h1 := hu₀G.2 u huG.1.1 (hu_norm.trans_lt h5rad_lt)
              have h2 : ‖u - u₀‖ ^ 2 ≤ (5 * rad) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hu_norm 2
              exact h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg η)).trans_eq (by ring))
            have hcoord : ∀ i : Fin n, ∃ a : Fin M_grid,
                (f u).x.ofLp i ∈ Icc ((f u₀).x.ofLp i - 5 * L * rad + (a : ℝ) * w_step)
                  ((f u₀).x.ofLp i - 5 * L * rad + ((a : ℝ) + 1) * w_step) := fun i ↦ by
              have habs : |(f u).x.ofLp i - (f u₀).x.ofLp i| ≤ 5 * L * rad := by
                have h1 := PiLp.norm_apply_le ((f u).x - (f u₀).x) i
                rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
                exact h1.trans hx_le
              have hM_mul : 10 * L * rad ≤ (M_grid : ℝ) * w_step := by
                have hceil : 2 * L / η ≤ (M_grid : ℝ) :=
                  (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 1)
                have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).1 hceil)
                  (by positivity : 0 ≤ 5 * rad)
                dsimp [w_step]; linarith
              exact exists_fin_grid_Icc' hM1 hw_pos
                (by linarith [(abs_le.1 habs).1]) (by linarith [(abs_le.1 habs).2, hM_mul])
            choose α hα using hcoord
            refine mem_iUnion.2 ⟨e_grid α, ?_⟩
            dsimp [cell]
            rw [Equiv.symm_apply_apply, mem_closedBall, dist_eq, ← Real.sqrt_sq hρ_pos.le,
              homNorm_def]
            refine Real.sqrt_le_sqrt ?_
            rw [PiLp.norm_sq_eq_of_L2]
            have hx_sum : (∑ i : Fin n,
                ‖((f u).x - WithLp.toLp 2 (fun i : Fin n ↦
                  (f u₀).x.ofLp i - 5 * L * rad + ((α i : ℝ) + 1 / 2) * w_step)).ofLp i‖ ^ 2) ≤
                (n : ℝ) * w_step ^ 2 := by
              calc (∑ i : Fin n, _)
                  ≤ ∑ _i : Fin n, w_step ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
                    dsimp only [WithLp.ofLp_toLp]
                    have hi := hα i
                    exact sq_le_sq.2 (by
                      rw [abs_of_pos hw_pos]
                      exact abs_le.2 ⟨by linarith [hi.1, hw_pos], by linarith [hi.2, hw_pos]⟩)
                _ = (n : ℝ) * w_step ^ 2 := by simp
            have hρ_sq : ρ ^ 2 = (n : ℝ) * w_step ^ 2 + 25 * η ^ 2 * rad ^ 2 := by
              dsimp [ρ, w_step]
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
            rw [hρ_sq]; exact add_le_add hx_sum ht_le
          · refine ENNReal.ofReal_le_ofReal ?_
            dsimp [ρ]
            have : η * rad ≤ 1 * rad := mul_le_mul_of_nonneg_right hη1 hrad_pos.le
            nlinarith [Real.sqrt_pos.2 (by positivity : 0 < 25 * ((n : ℝ) + 1))]
          · have hterm : ∀ j, ediam (cell j) ^ ((n + 1 : ℕ) : ℝ) ≤
                ENNReal.ofReal ((2 * ρ) ^ (n + 1)) := fun j ↦ by
              rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (by positivity)]
              exact pow_le_pow_left' (hdiam_j j) (n + 1)
            refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow]
            refine ENNReal.ofReal_le_ofReal ?_
            have hMη : (M_grid : ℝ) * η ≤ 2 * L + 2 := by
              have hlt_c : (M_grid : ℝ) < 2 * L / η + 2 := by
                have := Nat.ceil_lt_add_one (div_nonneg (by positivity : 0 ≤ 2 * L) hη.le)
                dsimp [M_grid]; push_cast; linarith
              have hmul := mul_le_mul_of_nonneg_right hlt_c.le hη.le
              rw [add_mul, div_mul_cancel₀ (2 * L) hη.ne'] at hmul
              nlinarith
            calc (M_grid : ℝ) ^ n * (2 * ρ) ^ (n + 1)
                = ((M_grid : ℝ) * η) ^ n * (2 * √(25 * ((n : ℝ) + 1))) ^ (n + 1) *
                    η * rad ^ (n + 1) := by
                  dsimp [ρ]
                  rw [show 2 * (√(25 * ((n : ℝ) + 1)) * η * rad) =
                    (2 * √(25 * ((n : ℝ) + 1))) * η * rad by ring,
                    mul_pow, mul_pow, pow_succ η n, mul_pow]
                  ring
              _ ≤ (2 * L + 2) ^ n * (2 * √(25 * ((n : ℝ) + 1))) ^ (n + 1) *
                    η * rad ^ (n + 1) := by gcongr
              _ = C_fac * η * rad ^ (n + 1) := rfl
        have htend := MeasureTheory.tendsto_measure_iUnion_atTop
          (μ := μH[((n + 1 : ℕ) : ℝ)]) (s := fun k ↦ f '' Gk k)
          (fun k l hkl ↦ image_mono (hGk_mono hkl))
        exact (measure_mono (image_mono hG_cov)).trans
          ((measure_mono (by rw [image_iUnion])).trans
            (le_of_tendsto htend (Eventually.of_forall hGk_le)))
      have hlim0 : Tendsto (fun k : ℕ ↦
          ENNReal.ofReal (C_fac * (1 / ((k : ℝ) + 1))) * V_ball) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (C_fac * (1 / ((k : ℝ) + 1))))
            atTop (𝓝 0) := by
          simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (tendsto_const_nhds.mul h1)
        simpa using ENNReal.Tendsto.mul_const h2 (Or.inr hV_top)
      exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim0 fun k ↦
        hη_le (1 / ((k : ℝ) + 1)) (by positivity)
          (div_le_one_of_le₀ (by linarith) (by positivity))) zero_le
    have hsplit : B ⊆ Good ∪ (B \ Good) := fun u hu ↦ by
      by_cases huG : u ∈ Good <;> [exact Or.inl huG; exact Or.inr ⟨hu, huG⟩]
    refine measure_mono_null (image_mono hsplit) ?_
    rw [image_union]
    exact measure_union_null hgood_H hbad_H
  have hA_cov : A ⊆ ⋃ R : ℕ, A ∩ closedBall 0 ((R : ℝ) + 1) := fun u hu ↦ by
    obtain ⟨R, hR⟩ := exists_nat_gt ‖u‖
    exact mem_iUnion.2 ⟨R, hu, mem_closedBall.2 (by rw [dist_eq_norm, sub_zero]; linarith)⟩
  refine measure_mono_null (image_mono hA_cov) ?_
  rw [image_iUnion]
  exact measure_iUnion_null hball_zero

/-- Codimension-$1$ Ambrosio–Kirchheim $(n + 1)$-rectifiable sets in $\mathbb{P}^n$ are
$\mathcal{H}^{n + 1}$-null (`main.tex` line 862 & Theorem 7.2 `\label{Lip0}`). -/
theorem hausdorffMeasure_eq_zero_of_isAmbrosioKirchheimRectifiable_succ
    {E : Set (ParabolicSpace n)} (hE : IsAmbrosioKirchheimRectifiable n (n + 1) E) :
    μH[((n + 1 : ℕ) : ℝ)] E = 0 := by
  classical
  obtain ⟨A, f, hf, hcov⟩ := TauCeti.countablyRectifiable_iff.1
    (isAmbrosioKirchheimRectifiable_iff.1 hE)
  choose K hK using hf
  have hrem : μH[((n + 1 : ℕ) : ℝ)] (E \ ⋃ i, range (f i)) = 0 :=
    MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff.1 hcov
  have hrange : ∀ i, μH[((n + 1 : ℕ) : ℝ)] (range (f i)) = 0 := fun i ↦ by
    let g : EuclideanSpace ℝ (Fin (n + 1)) → ParabolicSpace n :=
      Function.extend Subtype.val (f i) fun _ ↦ 0
    have hg_eq : ∀ x : A i, g x = f i x := Subtype.val_injective.extend_apply _ _
    have hg_lip : LipschitzOnWith (K i) g (A i) := fun x hx y hy ↦ by
      simpa only [hg_eq ⟨x, hx⟩, hg_eq ⟨y, hy⟩, Subtype.edist_eq] using hK i ⟨x, hx⟩ ⟨y, hy⟩
    have himg : g '' A i = range (f i) := Set.ext fun _ ↦
      ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, (hg_eq ⟨x, hx⟩).symm⟩,
        by rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, hg_eq x⟩⟩
    rw [← himg]
    exact hausdorffMeasure_image_eq_zero_of_lipschitzOnWith hg_lip
  have hsub : E ⊆ (E \ ⋃ i, range (f i)) ∪ ⋃ i, range (f i) := fun p hp ↦ by
    by_cases hpr : p ∈ ⋃ i, range (f i) <;> [exact Or.inr hpr; exact Or.inl ⟨hp, hpr⟩]
  exact measure_mono_null hsub (measure_union_null hrem (measure_iUnion_null hrange))

private lemma isAmbrosioKirchheimRectifiable_of_isHorizontalLipschitzGraph
    {G : Set (ParabolicSpace n)} (hG : IsHorizontalLipschitzGraph n m G) :
    IsAmbrosioKirchheimRectifiable n m G := by
  obtain ⟨L, hGL⟩ := isHorizontalLipschitzGraph_iff.1 hG
  obtain ⟨hL, V, hV, A, g, hg, rfl⟩ := isHorizontalLipschitzGraphWith_iff.1 hGL
  have hsp_dim : finrank ℝ (spatialSubmodule V) = m :=
    (finrank_spatialSubmodule_of_le_horizontal hV.2.2.1).trans hV.2.2.2
  let bV : OrthonormalBasis (Fin m) ℝ (spatialSubmodule V) := subspaceBasis' hsp_dim
  let ι : EuclideanSpace ℝ (Fin m) → ParabolicSpace n :=
    fun u ↦ inlLM n (bV.repr.symm u).1
  have hι_iso : Isometry ι := Isometry.of_dist_eq fun u v ↦ by
    have hsub : ι u - ι v = inlLM n (bV.repr.symm (u - v)).1 := by
      dsimp [ι]; rw [map_sub, AddSubgroupClass.coe_sub, map_sub]
    rw [dist_eq, hsub, homNorm_def, inlLM_x, inlLM_t, abs_zero, add_zero,
      Real.sqrt_sq (norm_nonneg _), Submodule.norm_coe, bV.repr.symm.norm_map, dist_eq_norm]
  have hι_surj : ∀ p ∈ A, ∃ u : EuclideanSpace ℝ (Fin m), ι u = p := fun p hpA ↦ by
    have hpV := (isParabolicLipschitzGraphFun_iff.1 hg).1 hpA
    have hpt : p.t = 0 := mem_horizontalHyperplane.1 (hV.2.2.1 hpV)
    have hpx : p.x ∈ spatialSubmodule V := by
      rw [mem_spatialSubmodule]
      have hp_eq : inlLM n p.x = p := by ext <;> simp [hpt]
      rwa [hp_eq]
    refine ⟨bV.repr ⟨p.x, hpx⟩, ?_⟩
    dsimp [ι]; rw [bV.repr.symm_apply_apply]
    ext <;> simp [hpt]
  have himg : parabolicGraph A g = (fun u ↦ graphMap g (ι u)) '' (ι ⁻¹' A) := by
    ext q; simp only [mem_parabolicGraph, mem_image, mem_preimage, graphMap_apply]
    refine ⟨fun ⟨p, hpA, hpq⟩ ↦ ?_, fun ⟨u, huA, huq⟩ ↦ ⟨ι u, huA, huq⟩⟩
    obtain ⟨u, rfl⟩ := hι_surj p hpA
    exact ⟨u, hpA, hpq⟩
  rw [isAmbrosioKirchheimRectifiable_iff, himg]
  refine TauCeti.CountablyRectifiable.of_lipschitzOnWith (K := Real.toNNReal √(L ^ 2 + 1)) ?_
  refine LipschitzOnWith.of_dist_le' fun u hu v hv ↦ ?_
  rw [← hι_iso.dist_eq u v]
  exact dist_graphMap_le (Or.inl hV) hg hu hv

/-- Every horizontally parabolic $m$-rectifiable set is Ambrosio–Kirchheim $m$-rectifiable
(forward direction of Theorem 7.1 `\label{AKhor}`, `main.tex` line 860). -/
theorem IsHorizontallyParabolicRectifiable.isAmbrosioKirchheimRectifiable
    {E : Set (ParabolicSpace n)} (hE : IsHorizontallyParabolicRectifiable n m E) :
    IsAmbrosioKirchheimRectifiable n m E := by
  obtain ⟨S, hS_cnt, hS_G, hS_cov⟩ :=
    isHorizontallyLGRectifiable_iff.1 (isHorizontallyParabolicRectifiable_iff.1 hE) 1 zero_lt_one
  rw [isAmbrosioKirchheimRectifiable_iff]
  have hU : TauCeti.CountablyRectifiable m (⋃₀ S) :=
    TauCeti.CountablyRectifiable.sUnion hS_cnt fun G hGS ↦
      isAmbrosioKirchheimRectifiable_iff.1
        (isAmbrosioKirchheimRectifiable_of_isHorizontalLipschitzGraph
          (isHorizontalLipschitzGraph_iff.2 ⟨1, hS_G G hGS⟩))
  exact hU.mono_ae (ae_subset.2
    (MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff.2 hS_cov))

private lemma exists_pos_norm_lb_of_injective (hm1 : 1 ≤ m)
    {D : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hD : Injective D) :
    ∃ c₀ > (0 : ℝ), ∀ w : EuclideanSpace ℝ (Fin m), c₀ * ‖w‖ ≤ ‖D w‖ := by
  let S1 : Set (EuclideanSpace ℝ (Fin m)) := sphere 0 1
  have hS1_comp : IsCompact S1 := isCompact_sphere 0 1
  let e₀ : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i : Fin m ↦ if i.1 = 0 then (1 : ℝ) else 0
  have he₀_norm : ‖e₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [PiLp.norm_sq_eq_of_L2]
    have h0 : Fin.mk 0 hm1 ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
    rw [Finset.sum_eq_single (Fin.mk 0 hm1)
      (fun j _ hj ↦ by
        have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [e₀, hj0])
      (fun h ↦ False.elim (h h0))]
    simp [e₀]
  have hS1_ne : S1.Nonempty := ⟨e₀, mem_sphere_zero_iff_norm.2 he₀_norm⟩
  obtain ⟨v₀, hv₀S, hv₀_min⟩ :=
    hS1_comp.exists_isMinOn hS1_ne (continuous_norm.comp D.continuous).continuousOn
  have hv₀_norm : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.1 hv₀S
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv₀_norm; exact zero_ne_one hv₀_norm
  have hDv₀_ne : D v₀ ≠ 0 := fun h0 ↦ hv₀_ne (hD (by rw [h0, map_zero]))
  refine ⟨‖D v₀‖, norm_pos_iff.2 hDv₀_ne, fun w ↦ ?_⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hw_S : ‖w‖⁻¹ • w ∈ S1 :=
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hw0)
    have hle : ‖D v₀‖ ≤ ‖D (‖w‖⁻¹ • w)‖ := hv₀_min hw_S
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hw_pos)] at hle
    exact mul_comm ‖w‖ ‖D v₀‖ ▸ (le_inv_mul_iff₀ hw_pos).1 hle

private lemma hausdorffMeasure_image_singular_eq_zero
    (hm1 : 1 ≤ m) {R : ℝ} {B : Set (EuclideanSpace ℝ (Fin m))}
    (hB_bdd : B ⊆ closedBall 0 R)
    {f : EuclideanSpace ℝ (Fin m) → ParabolicSpace n} {K : ℝ≥0}
    (hf : LipschitzOnWith K f B)
    {B_sing : Set (EuclideanSpace ℝ (Fin m))} (hBs_sub : B_sing ⊆ B)
    (hdiff : ∀ u₀ ∈ B_sing,
      DifferentiableWithinAt ℝ (fun u ↦ (f u).x) B u₀ ∧
      ¬ Injective (fderivWithin ℝ (fun u ↦ (f u).x) B u₀) ∧
      Tendsto (fun u ↦ |(f u).t - (f u₀).t| / ‖u - u₀‖ ^ 2) (𝓝[B \ {u₀}] u₀) (𝓝 0)) :
    μH[(m : ℝ)] (f '' B_sing) = 0 := by
  classical
  let fx : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) := fun u ↦ (f u).x
  let L : ℝ := (K : ℝ) + 1
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hfx_lip : ∀ u ∈ B, ∀ v ∈ B, ‖fx u - fx v‖ ≤ L * ‖u - v‖ := fun u hu v hv ↦ by
    have h1 : ‖fx u - fx v‖ ≤ dist (f u) (f v) := by
      rw [dist_eq]; exact norm_x_le_homNorm (f u - f v)
    calc ‖fx u - fx v‖
        ≤ (K : ℝ) * dist u v := h1.trans (hf.dist_le_mul u hu v hv)
      _ ≤ L * ‖u - v‖ := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _)
  let ω : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1)
  have hω0 : ω ≠ 0 := (isOpen_ball.measure_pos volume (nonempty_ball.2 zero_lt_one)).ne'
  let V_ball : ℝ≥0∞ := ω⁻¹ * volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) (R + 1))
  have hV_top : V_ball ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.2 hω0) measure_closedBall_lt_top.ne
  let C_rad : ℝ := √(25 * ((m : ℝ) + 6))
  let C_fac : ℝ := (2 * L + 4) ^ (m - 1) * (2 * C_rad) ^ m
  have hC_pos : 0 < C_fac := by dsimp [C_fac, C_rad]; positivity
  have hη_le : ∀ η : ℝ, 0 < η → η ≤ 1 →
      μH[(m : ℝ)] (f '' B_sing) ≤ ENNReal.ofReal (C_fac * η) * V_ball := by
    intro η hη hη1
    let D_at (u₀ : EuclideanSpace ℝ (Fin m)) := fderivWithin ℝ fx B u₀
    let Gk (k : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
      {u₀ ∈ B_sing | ∀ u ∈ B, ‖u - u₀‖ < 1 / ((k : ℝ) + 1) →
        ‖fx u - fx u₀ - D_at u₀ (u - u₀)‖ ≤ η * ‖u - u₀‖ ∧
        |(f u).t - (f u₀).t| ≤ η ^ 2 * ‖u - u₀‖ ^ 2}
    have hGk_mono : Monotone Gk := fun k l hkl u₀ hu₀ ↦
      ⟨hu₀.1, fun u huB hlt ↦ hu₀.2 u huB (hlt.trans_le (one_div_le_one_div_of_le
        (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 1)))⟩
    have hBs_cov : B_sing ⊆ ⋃ k : ℕ, Gk k := fun u₀ hu₀ ↦ by
      obtain ⟨hd_u₀, _, ht_u₀⟩ := hdiff u₀ hu₀
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.1
        (hasFDerivWithinAt_iff_tendsto.1 hd_u₀.hasFDerivWithinAt) η hη
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.tendsto_nhdsWithin_nhds.1 ht_u₀ (η ^ 2) (sq_pos_of_pos hη)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hδ₁_pos hδ₂_pos)
      refine mem_iUnion.2 ⟨k, hu₀, fun u huB hlt ↦ ?_⟩
      by_cases hu0 : u = u₀
      · subst hu0; simp
      · have hd1 : dist u u₀ < δ₁ := by
          rw [dist_eq_norm]; exact (hlt.trans hk).trans_le (min_le_left _ _)
        have hd2 : dist u u₀ < δ₂ := by
          rw [dist_eq_norm]; exact (hlt.trans hk).trans_le (min_le_right _ _)
        have h1 := hδ₁ huB hd1
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
        have hu_pos : 0 < ‖u - u₀‖ := norm_sub_pos_iff.2 hu0
        have h1' : ‖fx u - fx u₀ - D_at u₀ (u - u₀)‖ ≤ η * ‖u - u₀‖ := by
          have hm_le := mul_le_mul_of_nonneg_left h1.le hu_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul, mul_comm] at hm_le
        have h2 := hδ₂ ⟨huB, hu0⟩ hd2
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
        exact ⟨h1', (div_le_iff₀ (sq_pos_of_pos hu_pos)).1 h2.le⟩
    have hGk_le : ∀ k : ℕ, μH[(m : ℝ)] (f '' Gk k) ≤
        ENNReal.ofReal (C_fac * η) * V_ball := fun k ↦ by
      have hr₀_pos : (0 : ℝ) < 1 / (6 * ((k : ℝ) + 1)) := by positivity
      refine hausdorffMeasure_image_le_of_vitali_cover
        (s := (m : ℝ)) (R := R)
        (fun u (hu : u ∈ Gk k) ↦ hB_bdd (hBs_sub hu.1))
        (C_diam := 2 * C_rad) (C_sum := C_fac * η)
        (by dsimp [C_rad]; positivity) (by positivity) hr₀_pos fun rad hrad_pos hrad_r₀ u₀ hu₀G ↦ ?_
      have h5rad_lt : 5 * rad < 1 / ((k : ℝ) + 1) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h56 : 5 * (1 / (6 * ((k : ℝ) + 1))) < 1 / ((k : ℝ) + 1) := by
          rw [mul_one_div, div_lt_div_iff₀ (by positivity) hk_pos]; linarith
        linarith
      let U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range (D_at u₀).toLinearMap
      let dU : ℕ := finrank ℝ U
      have hdU_le : dU ≤ m - 1 := by
        have hnot_inj : ¬ Injective (D_at u₀).toLinearMap := (hdiff u₀ hu₀G.1).2.1
        have hker_ne : LinearMap.ker (D_at u₀).toLinearMap ≠ ⊥ := fun hbot ↦
          hnot_inj (LinearMap.ker_eq_bot.1 hbot)
        obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        have hker_pos : 0 < finrank ℝ (LinearMap.ker (D_at u₀).toLinearMap) :=
          finrank_pos_iff_exists_ne_zero.2 ⟨⟨w, hw_mem⟩, Subtype.coe_ne_coe.1 hw_ne⟩
        have hsum := LinearMap.finrank_range_add_finrank_ker (D_at u₀).toLinearMap
        rw [finrank_euclideanSpace_fin] at hsum
        dsimp [dU, U]; omega
      let bU : OrthonormalBasis (Fin dU) ℝ U := subspaceBasis' rfl
      let A_num : ℝ := 2 * L + 2
      have hA_pos : 0 < A_num := by dsimp [A_num]; positivity
      let M_grid : ℕ := ⌈A_num / η⌉₊ + 1
      have hM1 : 1 ≤ M_grid := Nat.succ_pos _
      let w_step : ℝ := 5 * η * rad
      have hw_pos : 0 < w_step := by dsimp [w_step]; positivity
      let ρ : ℝ := C_rad * η * rad
      have hρ_pos : 0 < ρ := by dsimp [ρ, C_rad]; positivity
      let e_grid : (Fin dU → Fin M_grid) ≃ Fin (M_grid ^ dU) :=
        Fintype.equivFinOfCardEq (by simp)
      let cell (j : Fin (M_grid ^ dU)) : Set (ParabolicSpace n) :=
        let α := e_grid.symm j
        {p ∈ f '' (Gk k ∩ closedBall u₀ (5 * rad)) |
          ∀ i : Fin dU, subspaceCoord' bU (p.x - fx u₀) i ∈
            Icc (-5 * (L + 1) * rad + (α i : ℝ) * w_step)
              (-5 * (L + 1) * rad + ((α i : ℝ) + 1) * w_step)}
      have hdiam_j : ∀ j, ediam (cell j) ≤ ENNReal.ofReal (2 * ρ) := fun j ↦ by
        refine ediam_le ?_
        rintro _ ⟨⟨u₁, ⟨hu₁G, hu₁B⟩, rfl⟩, hα₁⟩ _ ⟨⟨u₂, ⟨hu₂G, hu₂B⟩, rfl⟩, hα₂⟩
        rw [edist_dist, dist_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        have hn1 : ‖u₁ - u₀‖ ≤ 5 * rad := by simpa [dist_eq_norm] using mem_closedBall.1 hu₁B
        have hn2 : ‖u₂ - u₀‖ ≤ 5 * rad := by simpa [dist_eq_norm] using mem_closedBall.1 hu₂B
        obtain ⟨herr₁, ht₁⟩ := hu₀G.2 u₁ (hBs_sub hu₁G.1) (hn1.trans_lt h5rad_lt)
        obtain ⟨herr₂, ht₂⟩ := hu₀G.2 u₂ (hBs_sub hu₂G.1) (hn2.trans_lt h5rad_lt)
        let pr₁ : EuclideanSpace ℝ (Fin n) := U.starProjection (fx u₁ - fx u₀)
        let pr₂ : EuclideanSpace ℝ (Fin n) := U.starProjection (fx u₂ - fx u₀)
        have hprU_diff : ‖pr₁ - pr₂‖ ^ 2 ≤ (dU : ℝ) * w_step ^ 2 := by
          have hpr₁ : U.orthogonalProjectionOnto pr₁ =
              U.orthogonalProjectionOnto (fx u₁ - fx u₀) := by
            ext1
            simp [pr₁, Submodule.coe_orthogonalProjectionOnto_apply,
              Submodule.starProjection_eq_self_iff.2 (U.starProjection_apply_mem _)]
          have hpr₂ : U.orthogonalProjectionOnto pr₂ =
              U.orthogonalProjectionOnto (fx u₂ - fx u₀) := by
            ext1
            simp [pr₂, Submodule.coe_orthogonalProjectionOnto_apply,
              Submodule.starProjection_eq_self_iff.2 (U.starProjection_apply_mem _)]
          have hc1 : ∀ i, subspaceCoord' bU pr₁ i = subspaceCoord' bU (fx u₁ - fx u₀) i :=
            fun i ↦ by simp only [subspaceCoord', hpr₁]
          have hc2 : ∀ i, subspaceCoord' bU pr₂ i = subspaceCoord' bU (fx u₂ - fx u₀) i :=
            fun i ↦ by simp only [subspaceCoord', hpr₂]
          exact norm_sq_sub_le_of_subspaceCoord_Icc' bU
            (U.starProjection_apply_mem _) (U.starProjection_apply_mem _)
            (a := fun i ↦ -5 * (L + 1) * rad + (e_grid.symm j i : ℝ) * w_step)
            (fun i ↦ by rw [hc1]; exact ⟨(hα₁ i).1, (hα₁ i).2.trans_eq (by ring)⟩)
            (fun i ↦ by rw [hc2]; exact ⟨(hα₂ i).1, (hα₂ i).2.trans_eq (by ring)⟩)
        have horth₁ : ‖(fx u₁ - fx u₀) - pr₁‖ ≤ 5 * η * rad := by
          have hmem : D_at u₀ (u₁ - u₀) ∈ U := ⟨u₁ - u₀, rfl⟩
          rw [norm_orthProj_eq_infDist U (fx u₁ - fx u₀)]
          exact (Metric.infDist_le_dist_of_mem hmem).trans
            ((dist_eq_norm (fx u₁ - fx u₀) (D_at u₀ (u₁ - u₀)) ▸ herr₁).trans
              (mul_le_mul_of_nonneg_left hn1 hη.le |>.trans_eq (by ring)))
        have horth₂ : ‖(fx u₂ - fx u₀) - pr₂‖ ≤ 5 * η * rad := by
          have hmem : D_at u₀ (u₂ - u₀) ∈ U := ⟨u₂ - u₀, rfl⟩
          rw [norm_orthProj_eq_infDist U (fx u₂ - fx u₀)]
          exact (Metric.infDist_le_dist_of_mem hmem).trans
            ((dist_eq_norm (fx u₂ - fx u₀) (D_at u₀ (u₂ - u₀)) ▸ herr₂).trans
              (mul_le_mul_of_nonneg_left hn2 hη.le |>.trans_eq (by ring)))
        have horth_diff : ‖((fx u₁ - fx u₀) - pr₁) - ((fx u₂ - fx u₀) - pr₂)‖ ^ 2 ≤
            100 * η ^ 2 * rad ^ 2 := by
          have h1 := (norm_sub_le ((fx u₁ - fx u₀) - pr₁) ((fx u₂ - fx u₀) - pr₂)).trans
            (add_le_add horth₁ horth₂)
          exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
        have hx_sq : ‖fx u₁ - fx u₂‖ ^ 2 ≤ (dU : ℝ) * w_step ^ 2 + 100 * η ^ 2 * rad ^ 2 := by
          have hsplit : fx u₁ - fx u₂ =
              (pr₁ - pr₂) + (((fx u₁ - fx u₀) - pr₁) - ((fx u₂ - fx u₀) - pr₂)) := by abel
          have h_in_U : pr₁ - pr₂ ∈ U :=
            U.sub_mem (U.starProjection_apply_mem _) (U.starProjection_apply_mem _)
          have h_in_orth : ((fx u₁ - fx u₀) - pr₁) - ((fx u₂ - fx u₀) - pr₂) ∈ Uᗮ :=
            Uᗮ.sub_mem (Submodule.sub_starProjection_mem_orthogonal _)
              (Submodule.sub_starProjection_mem_orthogonal _)
          have hinner0 : ⟪pr₁ - pr₂, ((fx u₁ - fx u₀) - pr₁) - ((fx u₂ - fx u₀) - pr₂)⟫ = 0 :=
            Submodule.inner_right_of_mem_orthogonal h_in_U h_in_orth
          rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner0,
            ← sq, ← sq]
          exact add_le_add hprU_diff horth_diff
        have ht_diff : |(f u₁).t - (f u₂).t| ≤ 50 * η ^ 2 * rad ^ 2 := by
          have h1 : |(f u₁).t - (f u₀).t| ≤ 25 * η ^ 2 * rad ^ 2 :=
            ht₁.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn1 2)
              (sq_nonneg η)).trans_eq (by ring))
          have h2 : |(f u₂).t - (f u₀).t| ≤ 25 * η ^ 2 * rad ^ 2 :=
            ht₂.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn2 2)
              (sq_nonneg η)).trans_eq (by ring))
          rw [show (f u₁).t - (f u₂).t = ((f u₁).t - (f u₀).t) - ((f u₂).t - (f u₀).t) by ring]
          exact (abs_sub _ _).trans (by linarith)
        have htot : (f u₁ - f u₂).homNorm ^ 2 ≤ (2 * ρ) ^ 2 := by
          rw [homNorm_sq, sub_x, sub_t]
          have hdU_m : (dU : ℝ) ≤ m := by exact_mod_cast (hdU_le.trans (Nat.sub_le m 1))
          have h2ρ : (2 * ρ) ^ 2 = (100 * (m : ℝ) + 600) * η ^ 2 * rad ^ 2 := by
            dsimp [ρ, C_rad]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
          have hw_eq : w_step ^ 2 = 25 * η ^ 2 * rad ^ 2 := by dsimp [w_step]; ring
          rw [hw_eq] at hx_sq
          rw [h2ρ]
          change ‖fx u₁ - fx u₂‖ ^ 2 + |(f u₁).t - (f u₂).t| ≤ _
          nlinarith [mul_nonneg (sq_nonneg η) (sq_nonneg rad)]
        rw [← Real.sqrt_sq (homNorm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ 2 * ρ)]
        exact Real.sqrt_le_sqrt htot
      refine ⟨M_grid ^ dU, cell, ?_, fun j ↦ (hdiam_j j).trans ?_, ?_⟩
      · rintro _ ⟨u, ⟨huG, huB⟩, rfl⟩
        have hu_norm : ‖u - u₀‖ ≤ 5 * rad := by simpa [dist_eq_norm] using mem_closedBall.1 huB
        have hx_le : ‖fx u - fx u₀‖ ≤ 5 * (L + 1) * rad := by
          have h1 := hfx_lip u (hBs_sub huG.1) u₀ (hBs_sub hu₀G.1)
          nlinarith [hL_pos, hrad_pos]
        have hcoord : ∀ i : Fin dU, ∃ a : Fin M_grid,
            subspaceCoord' bU (fx u - fx u₀) i ∈
              Icc (-5 * (L + 1) * rad + (a : ℝ) * w_step)
                (-5 * (L + 1) * rad + ((a : ℝ) + 1) * w_step) := fun i ↦ by
          have habs := (abs_subspaceCoord_le' bU (fx u - fx u₀) i).trans hx_le
          have hM_mul : 10 * (L + 1) * rad ≤ (M_grid : ℝ) * w_step := by
            have hceil : A_num / η ≤ (M_grid : ℝ) :=
              (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 1)
            have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).1 hceil)
              (by positivity : 0 ≤ 5 * rad)
            dsimp [w_step, A_num] at hmul ⊢; linarith
          exact exists_fin_grid_Icc' hM1 hw_pos
            (by linarith [(abs_le.1 habs).1]) (by linarith [(abs_le.1 habs).2, hM_mul])
        choose α hα using hcoord
        refine mem_iUnion.2 ⟨e_grid α, ?_⟩
        dsimp [cell]; rw [Equiv.symm_apply_apply]
        exact ⟨⟨u, ⟨huG, huB⟩, rfl⟩, hα⟩
      · refine ENNReal.ofReal_le_ofReal ?_
        dsimp [ρ]
        have : η * rad ≤ 1 * rad := mul_le_mul_of_nonneg_right hη1 hrad_pos.le
        have : 0 < C_rad := by dsimp [C_rad]; positivity
        nlinarith
      · have hterm : ∀ j, ediam (cell j) ^ (m : ℝ) ≤ ENNReal.ofReal ((2 * ρ) ^ m) := fun j ↦ by
          rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (by positivity)]
          exact pow_le_pow_left' (hdiam_j j) m
        refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow]
        refine ENNReal.ofReal_le_ofReal ?_
        have hM_pow : (M_grid : ℝ) ^ dU ≤ (M_grid : ℝ) ^ (m - 1) :=
          pow_le_pow_right₀ (by exact_mod_cast hM1) hdU_le
        have hMη : (M_grid : ℝ) * η ≤ 2 * L + 4 := by
          have hlt_c : (M_grid : ℝ) < A_num / η + 2 := by
            have := Nat.ceil_lt_add_one (div_nonneg hA_pos.le hη.le)
            dsimp [M_grid]; push_cast; linarith
          have hmul := mul_le_mul_of_nonneg_right hlt_c.le hη.le
          rw [add_mul, div_mul_cancel₀ A_num hη.ne'] at hmul
          dsimp [A_num] at hmul; nlinarith
        have hm_split : η ^ m = η ^ (m - 1) * η := by
          rw [← pow_succ, Nat.sub_add_cancel hm1]
        calc (M_grid : ℝ) ^ dU * (2 * ρ) ^ m
            ≤ (M_grid : ℝ) ^ (m - 1) * (2 * ρ) ^ m :=
              mul_le_mul_of_nonneg_right hM_pow (by positivity)
          _ = ((M_grid : ℝ) * η) ^ (m - 1) * (2 * C_rad) ^ m * η * rad ^ m := by
              dsimp [ρ]
              rw [show 2 * (C_rad * η * rad) = (2 * C_rad) * η * rad by ring,
                mul_pow, mul_pow, hm_split, mul_pow]
              ring
          _ ≤ (2 * L + 4) ^ (m - 1) * (2 * C_rad) ^ m * η * rad ^ m := by gcongr
          _ = C_fac * η * rad ^ m := rfl
    have htend := MeasureTheory.tendsto_measure_iUnion_atTop
      (μ := μH[(m : ℝ)]) (s := fun k ↦ f '' Gk k)
      (fun k l hkl ↦ image_mono (hGk_mono hkl))
    exact (measure_mono (image_mono hBs_cov)).trans
      ((measure_mono (by rw [image_iUnion])).trans
        (le_of_tendsto htend (Eventually.of_forall hGk_le)))
  have hlim0 : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal (C_fac * (1 / ((k : ℝ) + 1))) * V_ball) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (C_fac * (1 / ((k : ℝ) + 1))))
        atTop (𝓝 0) := by
      simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (tendsto_const_nhds.mul h1)
    simpa using ENNReal.Tendsto.mul_const h2 (Or.inr hV_top)
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim0 fun k ↦
    hη_le (1 / ((k : ℝ) + 1)) (by positivity)
      (div_le_one_of_le₀ (by linarith) (by positivity))) zero_le

private lemma isHorizontallyLGRectifiable_image_injective
    (hm1 : 1 ≤ m) (hmn : m ≤ n) {B : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → ParabolicSpace n}
    {B_inj : Set (EuclideanSpace ℝ (Fin m))} (hBi_sub : B_inj ⊆ B)
    (hdiff : ∀ u₀ ∈ B_inj,
      DifferentiableWithinAt ℝ (fun u ↦ (f u).x) B u₀ ∧
      Injective (fderivWithin ℝ (fun u ↦ (f u).x) B u₀) ∧
      Tendsto (fun u ↦ |(f u).t - (f u₀).t| / ‖u - u₀‖ ^ 2) (𝓝[B \ {u₀}] u₀) (𝓝 0)) :
    IsHorizontallyLGRectifiable n m (f '' B_inj) := by
  classical
  let fx : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) := fun u ↦ (f u).x
  let D_at (u₀ : EuclideanSpace ℝ (Fin m)) := fderivWithin ℝ fx B u₀
  obtain ⟨c, hc_dense⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin m))
  let Piece (idx : ℕ × ℕ × ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
    {u₀ ∈ B_inj | dist u₀ (c idx.2.2) < 1 / (4 * ((idx.2.1 : ℝ) + 1)) ∧
      (∀ w, (1 / ((idx.1 : ℝ) + 1)) * ‖w‖ ≤ ‖D_at u₀ w‖) ∧
      ∀ u ∈ B, ‖u - u₀‖ < 1 / ((idx.2.1 : ℝ) + 1) →
        ‖fx u - fx u₀ - D_at u₀ (u - u₀)‖ ≤ (1 / (4 * ((idx.1 : ℝ) + 1))) * ‖u - u₀‖}
  have hBi_cov : B_inj ⊆ ⋃ idx : ℕ × ℕ × ℕ, Piece idx := fun u₀ hu₀ ↦ by
    obtain ⟨hd_u₀, hinj_u₀, _⟩ := hdiff u₀ hu₀
    obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_pos_norm_lb_of_injective hm1 hinj_u₀
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hc₀_pos
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.1
      (hasFDerivWithinAt_iff_tendsto.1 hd_u₀.hasFDerivWithinAt)
      (1 / (4 * ((j : ℝ) + 1))) (by positivity)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ_pos
    obtain ⟨l, hl⟩ := Metric.mem_closure_range_iff.1 (hc_dense u₀)
      (1 / (4 * ((k : ℝ) + 1))) (by positivity)
    refine mem_iUnion.2 ⟨(j, k, l), hu₀, hl, fun w ↦
      (mul_le_mul_of_nonneg_right hj.le (norm_nonneg w)).trans (hc₀ w),
      fun u huB hlt ↦ ?_⟩
    by_cases hu0 : u = u₀
    · subst hu0; simp
    · have hd1 : dist u u₀ < δ := by rw [dist_eq_norm]; exact hlt.trans hk
      have h1 := hδ huB hd1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      have hu_pos : 0 < ‖u - u₀‖ := norm_sub_pos_iff.2 hu0
      have hm_le := mul_le_mul_of_nonneg_left h1.le hu_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul, mul_comm] at hm_le
  have hPiece_rect : ∀ idx : ℕ × ℕ × ℕ,
      IsHorizontallyLGRectifiable n m (f '' Piece idx) := fun idx ↦ by
    refine isHorizontallyLGRectifiable_of_pointwise_cone ?_
    rintro _ ⟨u₀, hu₀P, rfl⟩
    obtain ⟨hd_u₀, hinj_u₀, ht_u₀⟩ := hdiff u₀ hu₀P.1
    let U₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range (D_at u₀).toLinearMap
    let W₀ : Submodule ℝ (ParabolicSpace n) := U₀.map (inlLM n)
    have hW₀_H : W₀ ≤ horizontalHyperplane n := by
      rintro _ ⟨x, _, rfl⟩; exact inlLM_mem_horizontalHyperplane x
    have hspW₀ : spatialSubmodule W₀ = U₀ := by
      ext x; refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
      have hy_eq : y = x := congrArg ParabolicSpace.x hyx
      exact hy_eq ▸ hy
    have hdim_U₀ : finrank ℝ U₀ = m :=
      (LinearEquiv.ofInjective (D_at u₀).toLinearMap hinj_u₀).finrank_eq.symm.trans
        finrank_euclideanSpace_fin
    have hhW₀ : IsHorizontalPlane n m W₀ :=
      ⟨hm1, hmn, hW₀_H, (finrank_spatialSubmodule_of_le_horizontal hW₀_H).symm.trans
        (hspW₀.symm ▸ hdim_U₀)⟩
    refine ⟨W₀, hhW₀, fun s ⟨hs0, _⟩ ↦ ?_⟩
    let α_lb : ℝ := 3 / (4 * ((idx.1 : ℝ) + 1))
    have hα_pos : 0 < α_lb := by dsimp [α_lb]; positivity
    let η : ℝ := s * α_lb / 4
    have hη_pos : 0 < η := by dsimp [η]; positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.1
      (hasFDerivWithinAt_iff_tendsto.1 hd_u₀.hasFDerivWithinAt) η hη_pos
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
      Metric.tendsto_nhdsWithin_nhds.1 ht_u₀ (η ^ 2) (sq_pos_of_pos hη_pos)
    let r : ℝ := α_lb * min δ₁ δ₂
    refine ⟨r, mul_pos hα_pos (lt_min hδ₁_pos hδ₂_pos), ?_⟩
    rintro _ ⟨u, huP, rfl⟩ hfu_ne hfu_dist
    have hu_ne : u ≠ u₀ := fun h ↦ hfu_ne (congrArg f h)
    have huu₀_close : ‖u - u₀‖ < 1 / ((idx.2.1 : ℝ) + 1) := by
      rw [← dist_eq_norm]
      have h1 := huP.2.1; have h2 := hu₀P.2.1
      rw [dist_comm] at h2
      have hsum : 1 / (4 * ((idx.2.1 : ℝ) + 1)) + 1 / (4 * ((idx.2.1 : ℝ) + 1)) <
          1 / ((idx.2.1 : ℝ) + 1) := by
        have hk_pos : (0 : ℝ) < (idx.2.1 : ℝ) + 1 := by positivity
        rw [← add_div, div_lt_div_iff₀ (by positivity) hk_pos]; linarith
      linarith [dist_triangle u (c idx.2.2) u₀]
    have hanti : α_lb * ‖u - u₀‖ ≤ (f u - f u₀).homNorm := by
      have h1 := hu₀P.2.2.1 (u - u₀)
      have h2 := hu₀P.2.2.2 u (hBi_sub huP.1) huu₀_close
      have htri : ‖D_at u₀ (u - u₀)‖ ≤
          ‖fx u - fx u₀‖ + ‖fx u - fx u₀ - D_at u₀ (u - u₀)‖ := by
        have heq_d : D_at u₀ (u - u₀) =
            (fx u - fx u₀) - (fx u - fx u₀ - D_at u₀ (u - u₀)) := by abel
        conv_lhs => rw [heq_d]
        exact norm_sub_le _ _
      have hfx_lo : α_lb * ‖u - u₀‖ ≤ ‖fx u - fx u₀‖ := by
        dsimp [α_lb]
        have hdiff_c :
            (1 / ((idx.1 : ℝ) + 1)) * ‖u - u₀‖ - (1 / (4 * ((idx.1 : ℝ) + 1))) * ‖u - u₀‖ =
              (3 / (4 * ((idx.1 : ℝ) + 1))) * ‖u - u₀‖ := by field_simp; ring
        linarith
      exact hfx_lo.trans (norm_x_le_homNorm (f u - f u₀))
    have hu_lt_min : dist u u₀ < min δ₁ δ₂ := by
      rw [dist_eq_norm]
      exact lt_of_mul_lt_mul_left (hanti.trans_lt (dist_eq (f u) (f u₀) ▸ hfu_dist)) hα_pos.le
    have herr_x : ‖fx u - fx u₀ - D_at u₀ (u - u₀)‖ ≤ η * ‖u - u₀‖ := by
      have h1 := hδ₁ (hBi_sub huP.1) (hu_lt_min.trans_le (min_le_left _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      have hu_pos : 0 < ‖u - u₀‖ := norm_sub_pos_iff.2 hu_ne
      have hm_le := mul_le_mul_of_nonneg_left h1.le hu_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul, mul_comm] at hm_le
    have herr_t : |(f u).t - (f u₀).t| ≤ η ^ 2 * ‖u - u₀‖ ^ 2 := by
      have h2 := hδ₂ ⟨hBi_sub huP.1, hu_ne⟩ (hu_lt_min.trans_le (min_le_right _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      exact (div_le_iff₀ (sq_pos_of_pos (norm_sub_pos_iff.2 hu_ne))).1 h2.le
    have hprojO_sq : (proj (orthCompl W₀) (f u - f u₀)).homNorm ^ 2 ≤
        2 * η ^ 2 * ‖u - u₀‖ ^ 2 := by
      rw [proj_orthCompl_apply, proj_apply_of_le_horizontal hW₀_H, hspW₀]
      have horth_x : ‖(fx u - fx u₀) - U₀.starProjection (fx u - fx u₀)‖ ≤ η * ‖u - u₀‖ := by
        have hmem_D : D_at u₀ (u - u₀) ∈ U₀ := ⟨u - u₀, rfl⟩
        rw [norm_orthProj_eq_infDist U₀ (fx u - fx u₀)]
        exact (Metric.infDist_le_dist_of_mem hmem_D).trans
          (dist_eq_norm (fx u - fx u₀) (D_at u₀ (u - u₀)) ▸ herr_x)
      rw [homNorm_sq]
      change ‖(fx u - fx u₀) - U₀.starProjection (fx u - fx u₀)‖ ^ 2 +
        |(f u).t - (f u₀).t - 0| ≤ 2 * η ^ 2 * ‖u - u₀‖ ^ 2
      rw [sub_zero]
      have hsq_x : ‖(fx u - fx u₀) - U₀.starProjection (fx u - fx u₀)‖ ^ 2 ≤
          η ^ 2 * ‖u - u₀‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) horth_x 2).trans_eq (mul_pow η ‖u - u₀‖ 2)
      linarith
    have hprojO_le : (proj (orthCompl W₀) (f u - f u₀)).homNorm ≤ √2 * η * ‖u - u₀‖ := by
      have hrhs_nn : 0 ≤ √2 * η * ‖u - u₀‖ := by positivity
      rw [← Real.sqrt_sq (homNorm_nonneg _), ← Real.sqrt_sq hrhs_nn]
      refine Real.sqrt_le_sqrt (hprojO_sq.trans_eq ?_)
      rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    rw [mem_parabolicCone]
    have hpos_hom : 0 < (f u - f u₀).homNorm := dist_eq (f u) (f u₀) ▸ dist_pos.2 hfu_ne
    have hsqrt2 : √2 < 2 := by
      conv_rhs => rw [← Real.sqrt_sq zero_le_two]
      exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)
    calc (proj (orthCompl W₀) (f u - f u₀)).homNorm
        ≤ (√2 * (s / 4)) * (α_lb * ‖u - u₀‖) := by
          refine hprojO_le.trans_eq ?_; dsimp [η]; ring
      _ ≤ (√2 * (s / 4)) * (f u - f u₀).homNorm :=
          mul_le_mul_of_nonneg_left hanti (by positivity)
      _ < s * (f u - f u₀).homNorm := by
          refine mul_lt_mul_of_pos_right ?_ hpos_hom
          nlinarith
  refine isHorizontallyLGRectifiable_iff.2 fun L hL ↦ ?_
  choose S_i hS_cnt hS_G hS_cov using
    fun idx : ℕ × ℕ × ℕ ↦ isHorizontallyLGRectifiable_iff.1 (hPiece_rect idx) L hL
  refine ⟨⋃ idx, S_i idx, countable_iUnion hS_cnt, ?_, ?_⟩
  · rintro G hG
    obtain ⟨idx, hGi⟩ := mem_iUnion.1 hG
    exact hS_G idx G hGi
  · have hsub : f '' B_inj \ ⋃₀ (⋃ idx, S_i idx) ⊆
        ⋃ idx, (f '' Piece idx \ ⋃₀ S_i idx) := by
      rintro _ ⟨⟨u, huBi, rfl⟩, hpS⟩
      obtain ⟨idx, huP⟩ := mem_iUnion.1 (hBi_cov huBi)
      refine mem_iUnion.2 ⟨idx, ⟨u, huP, rfl⟩, fun hpSi ↦ hpS ?_⟩
      obtain ⟨G, hGS, hpG⟩ := mem_sUnion.1 hpSi
      exact mem_sUnion.2 ⟨G, mem_iUnion.2 ⟨idx, hGS⟩, hpG⟩
    exact measure_mono_null hsub (measure_iUnion_null hS_cov)

/-- Every Ambrosio–Kirchheim $m$-rectifiable set ($1 \le m \le n$) in $\mathbb{P}^n$ is
horizontally parabolic $m$-rectifiable (reverse direction of Theorem 7.1 `\label{AKhor}`). -/
theorem IsAmbrosioKirchheimRectifiable.isHorizontallyParabolicRectifiable
    (hm1 : 1 ≤ m) (hmn : m ≤ n) {E : Set (ParabolicSpace n)}
    (hE : IsAmbrosioKirchheimRectifiable n m E) :
    IsHorizontallyParabolicRectifiable n m E := by
  classical
  obtain ⟨A, f, hf, hcov⟩ := TauCeti.countablyRectifiable_iff.1
    (isAmbrosioKirchheimRectifiable_iff.1 hE)
  choose K hK using hf
  have hpatch : ∀ (i R : ℕ), IsHorizontallyLGRectifiable n m
      ((Function.extend Subtype.val (f i) fun _ ↦ 0) ''
        (A i ∩ closedBall 0 ((R : ℝ) + 1))) := fun i R ↦ by
    let g : EuclideanSpace ℝ (Fin m) → ParabolicSpace n :=
      Function.extend Subtype.val (f i) fun _ ↦ 0
    have hg_eq : ∀ x : A i, g x = f i x := Subtype.val_injective.extend_apply _ _
    let B : Set (EuclideanSpace ℝ (Fin m)) := A i ∩ closedBall 0 ((R : ℝ) + 1)
    have hg_lip : LipschitzOnWith (K i) g B := fun x hx y hy ↦ by
      simpa only [hg_eq ⟨x, hx.1⟩, hg_eq ⟨y, hy.1⟩, Subtype.edist_eq] using
        hK i ⟨x, hx.1⟩ ⟨y, hy.1⟩
    let fx : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) := fun u ↦ (g u).x
    have hfx_lip : LipschitzOnWith (K i) fx B :=
      LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
        have h1 : dist (fx u) (fx v) ≤ dist (g u) (g v) := by
          rw [dist_eq_norm, dist_eq]; exact norm_x_le_homNorm (g u - g v)
        exact h1.trans (hg_lip.dist_le_mul u hu v hv)
    have hft_quad : ∀ u ∈ B, ∀ v ∈ B,
        |(g u).t - (g v).t| ≤ ((K i : ℝ) + 1) ^ 2 * ‖u - v‖ ^ 2 := fun u hu v hv ↦ by
      have h1 : (g u - g v).homNorm ≤ ((K i : ℝ) + 1) * ‖u - v‖ := by
        rw [← dist_eq, ← dist_eq_norm]
        exact (hg_lip.dist_le_mul u hu v hv).trans
          (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
      exact (abs_t_le_homNorm_sq _).trans
        ((pow_le_pow_left₀ (homNorm_nonneg _) h1 2).trans_eq (by ring))
    let Good : Set (EuclideanSpace ℝ (Fin m)) :=
      {u₀ ∈ B | DifferentiableWithinAt ℝ fx B u₀ ∧
        Tendsto (fun u ↦ |(g u).t - (g u₀).t| / ‖u - u₀‖ ^ 2) (𝓝[B \ {u₀}] u₀) (𝓝 0)}
    have hbad_vol : (volume : Measure (EuclideanSpace ℝ (Fin m))) (B \ Good) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hfx_lip.ae_differentiableWithinAt_of_mem,
        ae_tendsto_quadratic_chain hft_quad] with u₀ hd ht ⟨hu₀B, hnot⟩
      exact hnot ⟨hu₀B, hd hu₀B, ht hu₀B⟩
    have hbad_H : μH[(m : ℝ)] (g '' (B \ Good)) = 0 := by
      have hdom0 : μH[(m : ℝ)] (B \ Good) = 0 := by
        rw [← MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff,
          EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
        exact hbad_vol
      have himg :=
        (hg_lip.mono (sdiff_subset (s := B) (t := Good))).hausdorffMeasure_image_le
          (Nat.cast_nonneg m)
      rw [hdom0, mul_zero] at himg
      exact nonpos_iff_eq_zero.1 himg
    let B_inj : Set (EuclideanSpace ℝ (Fin m)) :=
      {u₀ ∈ Good | Injective (fderivWithin ℝ fx B u₀)}
    let B_sing : Set (EuclideanSpace ℝ (Fin m)) :=
      {u₀ ∈ Good | ¬ Injective (fderivWithin ℝ fx B u₀)}
    have hsing_H : μH[(m : ℝ)] (g '' B_sing) = 0 :=
      hausdorffMeasure_image_singular_eq_zero hm1 inter_subset_right hg_lip
        (fun _ hu ↦ hu.1.1) fun u₀ hu₀ ↦ ⟨hu₀.1.2.1, hu₀.2, hu₀.1.2.2⟩
    have hinj_rect : IsHorizontallyLGRectifiable n m (g '' B_inj) :=
      isHorizontallyLGRectifiable_image_injective hm1 hmn (fun _ hu ↦ hu.1.1)
        fun u₀ hu₀ ↦ ⟨hu₀.1.2.1, hu₀.2, hu₀.1.2.2⟩
    refine isHorizontallyLGRectifiable_iff.2 fun L hL ↦ ?_
    obtain ⟨S, hS_cnt, hS_G, hS_cov⟩ := isHorizontallyLGRectifiable_iff.1 hinj_rect L hL
    refine ⟨S, hS_cnt, hS_G, ?_⟩
    have hsub : g '' B \ ⋃₀ S ⊆
        (g '' B_inj \ ⋃₀ S) ∪ g '' B_sing ∪ g '' (B \ Good) := by
      rintro _ ⟨⟨u, huB, rfl⟩, hpS⟩
      by_cases huG : u ∈ Good
      · by_cases hinj : Injective (fderivWithin ℝ fx B u)
        · exact Or.inl (Or.inl ⟨⟨u, ⟨huG, hinj⟩, rfl⟩, hpS⟩)
        · exact Or.inl (Or.inr ⟨u, ⟨huG, hinj⟩, rfl⟩)
      · exact Or.inr ⟨u, ⟨huB, huG⟩, rfl⟩
    exact measure_mono_null hsub
      (measure_union_null (measure_union_null hS_cov hsing_H) hbad_H)
  rw [isHorizontallyParabolicRectifiable_iff]
  refine isHorizontallyLGRectifiable_iff.2 fun L hL ↦ ?_
  choose S_ir hS_cnt hS_G hS_cov using
    fun p : ℕ × ℕ ↦ isHorizontallyLGRectifiable_iff.1 (hpatch p.1 p.2) L hL
  refine ⟨⋃ p : ℕ × ℕ, S_ir p, countable_iUnion hS_cnt, ?_, ?_⟩
  · rintro G hG
    obtain ⟨p, hGp⟩ := mem_iUnion.1 hG
    exact hS_G p G hGp
  · have hrem : μH[(m : ℝ)] (E \ ⋃ i, range (f i)) = 0 :=
      MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff.1 hcov
    have hsub : E \ ⋃₀ (⋃ p : ℕ × ℕ, S_ir p) ⊆
        (E \ ⋃ i, range (f i)) ∪
          ⋃ p : ℕ × ℕ,
            (((Function.extend Subtype.val (f p.1) fun _ ↦ 0) ''
                (A p.1 ∩ closedBall 0 ((p.2 : ℝ) + 1))) \ ⋃₀ S_ir p) := by
      rintro q ⟨hqE, hqS⟩
      by_cases hqr : q ∈ ⋃ i, range (f i)
      · obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hqr
        obtain ⟨R, hR⟩ := exists_nat_gt ‖x.1‖
        have hgx : (Function.extend Subtype.val (f i) fun _ ↦ (0 : ParabolicSpace n)) x.1 =
            f i x := Subtype.val_injective.extend_apply _ _ x
        refine Or.inr (mem_iUnion.2 ⟨(i, R), ⟨⟨x.1, ⟨x.2, mem_closedBall.2
          (by rw [dist_eq_norm, sub_zero]; linarith)⟩, hgx⟩, fun hqSi ↦ hqS ?_⟩⟩)
        obtain ⟨G, hGS, hqG⟩ := mem_sUnion.1 hqSi
        exact mem_sUnion.2 ⟨G, mem_iUnion.2 ⟨(i, R), hGS⟩, hqG⟩
      · exact Or.inl ⟨hqE, hqr⟩
    exact measure_mono_null hsub (measure_union_null hrem (measure_iUnion_null hS_cov))

/-- **Theorem 7.1 (`\label{AKhor}`, `main.tex` lines 856–858)**: for $1 \le m \le n$, a set
$E \subseteq \mathbb{P}^n$ is horizontally parabolic $m$-rectifiable if and only if it is
Ambrosio–Kirchheim $m$-rectifiable. -/
theorem isHorizontallyParabolicRectifiable_iff_isAmbrosioKirchheimRectifiable
    (hm1 : 1 ≤ m) (hmn : m ≤ n) {E : Set (ParabolicSpace n)} :
    IsHorizontallyParabolicRectifiable n m E ↔ IsAmbrosioKirchheimRectifiable n m E :=
  ⟨fun h ↦ h.isAmbrosioKirchheimRectifiable,
    fun h ↦ h.isHorizontallyParabolicRectifiable hm1 hmn⟩

/-- **Theorem 7.1 (`\label{AKhor}`, second sentence, `main.tex` lines 857–858)**: every horizontal
$m$-Lipschitz graph $G \subseteq \mathbb{P}^n$ is horizontally parabolic $m$-rectifiable. -/
theorem IsHorizontalLipschitzGraph.isHorizontallyParabolicRectifiable
    {G : Set (ParabolicSpace n)} (hG : IsHorizontalLipschitzGraph n m G) :
    IsHorizontallyParabolicRectifiable n m G := by
  obtain ⟨L, hGL⟩ := isHorizontalLipschitzGraph_iff.1 hG
  obtain ⟨_, V, hV, _⟩ := isHorizontalLipschitzGraphWith_iff.1 hGL
  exact (isAmbrosioKirchheimRectifiable_of_isHorizontalLipschitzGraph
    hG).isHorizontallyParabolicRectifiable hV.1 hV.2.1

end Section7

end

end ParabolicSpace

end Papers.arxiv_2103_16401
