module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas M. Mikhaeil, Zahra Monfared, Daniel
   Durstewitz, "On the difficulty of learning chaotic dynamics with RNNs", arXiv:2110.07238
   (v1), https://arxiv.org/abs/2110.07238. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07238.CyclesAndFixedPoints

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# PLRNN Region Locking, Non-Autonomous Lifting, and Quasi-Periodic Attractors

This module formalizes Theorem 1(iii), Remark 2, and
Theorem 3 from Sections 3.2, 3.4 and Appendices A.2.1, A.2.3 of Mikhaeil,
Monfared, and Durstewitz (`arXiv:2110.07238v3`) under standard Lean axioms:

- **Theorem 1(iii) PLRNN orthant locking (`neurips_2022.tex` lines 386--387, 1653--1769)**:
  `plrnn_basin_eventually_same_region`, `plrnn_cycle_region_jacobian_and_bptt_bounded`,
  `plrnn_cycle_fderiv_le_of_differentiableAt`, and `plrnn_cycle_jacobian_and_bptt_bounded`
  (plus the concrete connection `PLRNN.cycle_bptt_and_loss_bounded` to
  `PLRNN.withConnWeightEntry`, `paramOrbit`, and `L T`, and the unconditional 2D witness
  `witnessStablePLRNN_cycle_witness`), proving that on any `k`-cycle avoiding switching
  hyperplanes `{z_m = 0}`, every orbit in the basin eventually enters the exact cycle orthant
  sequence, yielding exponentially decaying Jacobians and uniformly bounded BPTT tangents and
  gradients.
- **Remark 2 (`neurips_2022.tex` lines 458--473)**:
  `liftNonAut_cycle_jacobian_and_bptt`, connecting autonomous lifting `liftNonAut` and `seqOrbit`
  Jacobian decay and BPTT bounds for externally forced systems.
- **Theorem 3 (lines 576--588, 1841--1905)**:
  `quasiPeriodic_clmProd_bounds`, `quasiPeriodic_matProd_bounds`,
  `quasiPeriodic_iterate_bounds`, and `quasiPeriodic_ergodic_ae_bounds`, proving
  `(1 - ε) ^ (T - 1) < ‖J_T ⋯ J_2‖ < (1 + ε) ^ (T - 1)` for all sufficiently large `T` when
  the top Lyapunov exponent is `0`.

## Main declarations

- `Papers.arxiv_2110_07238.plrnn_basin_eventually_same_region`,
  `Papers.arxiv_2110_07238.plrnn_cycle_region_jacobian_and_bptt_bounded`,
  `Papers.arxiv_2110_07238.plrnn_cycle_fderiv_le_of_differentiableAt`,
  `Papers.arxiv_2110_07238.plrnn_cycle_jacobian_and_bptt_bounded`,
  `Papers.arxiv_2110_07238.PLRNN.cycle_bptt_and_loss_bounded`,
  `Papers.arxiv_2110_07238.witnessStablePLRNN`,
  `Papers.arxiv_2110_07238.witnessStablePLRNN_cycle_witness`:
  Theorem 1(iii) PLRNN region locking, Jacobian decay, bounded BPTT gradients, and concrete
  `M = 2` basin witness.
- `Papers.arxiv_2110_07238.liftNonAut_cycle_jacobian_and_bptt`:
  Remark 2 non-autonomous lifting equivalence.
- `Papers.arxiv_2110_07238.quasiPeriodic_clmProd_bounds`,
  `Papers.arxiv_2110_07238.quasiPeriodic_matProd_bounds`,
  `Papers.arxiv_2110_07238.quasiPeriodic_iterate_bounds`,
  `Papers.arxiv_2110_07238.rnn_quasiPeriodic_iterate_bounds`,
  `Papers.arxiv_2110_07238.quasiPeriodic_ergodic_ae_bounds`:
  Theorem 3 subexponential Jacobian bounds for quasi-periodic orbits (`λ = 0`).

## Source correspondence

- `neurips_2022.tex` Section 3.2 Theorem 1(iii) (lines 386--387),
  Remark 2 (lines 458--473), and Appendix A.2.1 (lines 1653--1769).
- `neurips_2022.tex` Section 3.4 Theorem 3 (lines 576--594) and
  Appendix A.2.3 (lines 1841--1905).

## Formalization notes

Theorem 1(iii) requires the `k`-cycle to avoid switching hyperplanes `{z_m = 0}` (`hoff`), and
exact `HasFDerivAt` Jacobian certification along a basin orbit requires off-hyperplane states
along the initial transient (`hoff_z₁`); see `Papers/arxiv_2110_07238/README.md` and
`ErrataCycleHyperplane.lean`.
-/

public section

namespace Papers.arxiv_2110_07238

open Filter Matrix MeasureTheory Metric Topology
open scoped Matrix.Norms.L2Operator

/-! ### Theorem 1(iii): PLRNN Region Locking and Bounded BPTT Gradients -/

section Theorem1Part3PLRNN

private lemma abs_relu_sub_relu_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb]
    linarith [neg_le_abs (a - b)]
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]
    linarith [le_abs_self (a - b)]
  · simp [max_eq_left ha, max_eq_left hb]

private lemma plrnn_lipschitz_step {N M : ℕ} (p : PLRNN N M) (s : Fin N → ℝ)
    (x y : EuclideanSpace ℝ (Fin M)) :
    ‖p.step s x - p.step s y‖ ≤ (‖p.autoMatrix‖ + ‖p.connWeight‖) * ‖x - y‖ := by
  have hdiff : p.step s x - p.step s y =
      Matrix.toEuclideanCLM (𝕜 := ℝ) p.autoMatrix (x - y) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) p.connWeight
          (vecAct NeuralNetwork.relu x - vecAct NeuralNetwork.relu y) := by
    rw [p.step_def, p.step_def]
    simp only [map_sub]
    abel
  have hrelu_le : ‖vecAct NeuralNetwork.relu x - vecAct NeuralNetwork.relu y‖ ≤ ‖x - y‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |vecAct NeuralNetwork.relu x i - vecAct NeuralNetwork.relu y i| ≤ |x i - y i| := by
      simpa only [vecAct_apply, NeuralNetwork.relu_def] using abs_relu_sub_relu_le (x i) (y i)
    exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr h1
  rw [hdiff]
  have hauto : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) p.autoMatrix (x - y)‖ ≤
      ‖p.autoMatrix‖ * ‖x - y‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) p.autoMatrix).le_opNorm (x - y)
  have hconn : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) p.connWeight
      (vecAct NeuralNetwork.relu x - vecAct NeuralNetwork.relu y)‖ ≤
      ‖p.connWeight‖ * ‖x - y‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) p.connWeight).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hrelu_le (norm_nonneg _))
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) p.autoMatrix (x - y) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) p.connWeight
          (vecAct NeuralNetwork.relu x - vecAct NeuralNetwork.relu y)‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) p.autoMatrix (x - y)‖ +
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) p.connWeight
          (vecAct NeuralNetwork.relu x - vecAct NeuralNetwork.relu y)‖ := norm_add_le _ _
    _ ≤ ‖p.autoMatrix‖ * ‖x - y‖ + ‖p.connWeight‖ * ‖x - y‖ := add_le_add hauto hconn
    _ = (‖p.autoMatrix‖ + ‖p.connWeight‖) * ‖x - y‖ := by ring

private lemma plrnn_lipschitz_iterate {N M : ℕ} (p : PLRNN N M) (s : Fin N → ℝ) (t : ℕ)
    (x y : EuclideanSpace ℝ (Fin M)) :
    ‖(p.step s)^[t] x - (p.step s)^[t] y‖ ≤
      (‖p.autoMatrix‖ + ‖p.connWeight‖) ^ t * ‖x - y‖ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
    calc ‖p.step s ((p.step s)^[t] x) - p.step s ((p.step s)^[t] y)‖
        ≤ (‖p.autoMatrix‖ + ‖p.connWeight‖) * ‖(p.step s)^[t] x - (p.step s)^[t] y‖ :=
          plrnn_lipschitz_step p s _ _
      _ ≤ (‖p.autoMatrix‖ + ‖p.connWeight‖) *
          ((‖p.autoMatrix‖ + ‖p.connWeight‖) ^ t * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left ih (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖p.autoMatrix‖ + ‖p.connWeight‖) ^ t *
          (‖p.autoMatrix‖ + ‖p.connWeight‖) * ‖x - y‖ := by ring

/-- **Theorem 1(iii) orthant-locking lemma (`neurips_2022.tex` lines 1653--1764)**: if a `PLRNN`
`k`-cycle avoids the switching hyperplanes (`∀ i m, (p.step s)^[i] z₀ m ≠ 0`), then every orbit
in its basin of attraction eventually stays in the exact same open orthant sequence as the cycle,
so `p.regionMatrix ((p.step s)^[t] z₁) = p.regionMatrix ((p.step s)^[(t + r) % k] z₀)`. -/
theorem plrnn_basin_eventually_same_region {N M : ℕ} (p : PLRNN N M) (s : Fin N → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin M)) {k : ℕ} (hk : 0 < k)
    (hper : Function.minimalPeriod (p.step s) z₀ = k)
    (hoff : ∀ i : Fin k, ∀ m : Fin M, ((p.step s)^[i.1] z₀) m ≠ 0)
    (z₁ : EuclideanSpace ℝ (Fin M))
    (hbasin : Tendsto (fun t ↦ Metric.infDist ((p.step s)^[t] z₁)
      (Set.range fun i : Fin k ↦ (p.step s)^[i.1] z₀)) atTop (𝓝 0)) :
    ∃ r : Fin k, ∃ T₀ : ℕ, ∀ t ≥ T₀,
      (∀ m : Fin M, ((p.step s)^[t] z₁) m ≠ 0) ∧
      p.regionMatrix ((p.step s)^[t] z₁) =
        p.regionMatrix ((p.step s)^[(t + r.1) % k] z₀) := by
  obtain ⟨r, hr⟩ := cyclic_orbit_tendsto_phase (p.step s) z₀ hk hper
    (fun _ ↦ (p.continuous_step s).continuousAt) z₁ hbasin
  by_cases hM : Nonempty (Fin M)
  · obtain ⟨m₀⟩ := hM
    let S : Finset (Fin k × Fin M) := Finset.univ
    have hS : S.Nonempty := ⟨(⟨0, hk⟩, m₀), Finset.mem_univ _⟩
    let δ : ℝ := S.inf' hS fun q ↦ |((p.step s)^[q.1.1] z₀) q.2|
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun q _ ↦ abs_pos.mpr (hoff q.1 q.2)
    obtain ⟨T₀, hT₀⟩ := (hr.eventually (Iio_mem_nhds hδ_pos)).exists_forall_of_atTop
    refine ⟨r, T₀, fun t ht ↦ ?_⟩
    let idx : Fin k := ⟨(t + r.1) % k, Nat.mod_lt _ hk⟩
    have hdist_lt : dist ((p.step s)^[t] z₁) ((p.step s)^[idx.1] z₀) < δ := hT₀ t ht
    have hcoord : ∀ m : Fin M,
        |((p.step s)^[t] z₁) m - ((p.step s)^[idx.1] z₀) m| < |((p.step s)^[idx.1] z₀) m| := by
      intro m
      have h1 : |((p.step s)^[t] z₁) m - ((p.step s)^[idx.1] z₀) m| ≤
          ‖(p.step s)^[t] z₁ - (p.step s)^[idx.1] z₀‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le ((p.step s)^[t] z₁ - (p.step s)^[idx.1] z₀) m
      have h2 : δ ≤ |((p.step s)^[idx.1] z₀) m| :=
        Finset.inf'_le (fun q : Fin k × Fin M ↦ |((p.step s)^[q.1.1] z₀) q.2|)
          (Finset.mem_univ (idx, m))
      exact (h1.trans_lt (by simpa [dist_eq_norm] using hdist_lt)).trans_le h2
    have hne_all : ∀ m : Fin M, ((p.step s)^[t] z₁) m ≠ 0 := fun m h0 ↦ by
      have hm := hcoord m
      rw [h0, zero_sub, abs_neg] at hm
      exact lt_irrefl _ hm
    have hind : PLRNN.activeIndicator ((p.step s)^[t] z₁) =
        PLRNN.activeIndicator ((p.step s)^[idx.1] z₀) := by
      ext m
      rw [PLRNN.activeIndicator_apply, PLRNN.activeIndicator_apply]
      have hm := hcoord m
      rcases lt_or_gt_of_ne (hoff idx m) with hneg | hpos
      · rw [abs_of_neg hneg] at hm
        have hlt0 : ((p.step s)^[t] z₁) m < 0 := by linarith [(abs_lt.mp hm).2]
        simp [not_lt.mpr hneg.le, not_lt.mpr hlt0.le]
      · rw [abs_of_pos hpos] at hm
        have hgt0 : 0 < ((p.step s)^[t] z₁) m := by linarith [(abs_lt.mp hm).1]
        simp [hpos, hgt0]
    refine ⟨hne_all, ?_⟩
    rw [p.regionMatrix_def, p.regionMatrix_def, PLRNN.activeDiag_def, PLRNN.activeDiag_def, hind]
  · have : IsEmpty (Fin M) := not_nonempty_iff.mp hM
    exact ⟨r, 0, fun t _ ↦ ⟨fun m ↦ (IsEmpty.elim this m), Subsingleton.elim _ _⟩⟩

private lemma norm_fderiv_le_of_differentiableAt_lip {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {z : E}
    (hdiff : DifferentiableAt ℝ φ z) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hlip : ∀ᶠ x in 𝓝 z, ‖φ x - φ z‖ ≤ C₀ * ‖x - z‖) :
    ‖fderiv ℝ φ z‖ ≤ C₀ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC₀ fun v ↦ ?_
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hphi : HasFDerivAt φ (fderiv ℝ φ z) (z + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ ↦ φ (z + t • v)) (fderiv ℝ φ z v) 0 :=
    hphi.comp_hasDerivAt 0 hline
  have hslope : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (φ (z + t • v) - φ z)‖)
      (𝓝[>] 0) (𝓝 ‖fderiv ℝ φ z v‖) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ (Set.mem_Ioi.mp ht).ne')
    simpa [slope_def_module, sub_zero] using hs.norm
  have htend_z : Tendsto (fun t : ℝ ↦ z + t • v) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    simpa using (hline.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖t⁻¹ • (φ (z + t • v) - φ z)‖ ≤ C₀ * ‖v‖ := by
    filter_upwards [self_mem_nhdsWithin, htend_z.eventually hlip] with t (ht : 0 < t) hlip_t
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    have htv : ‖(z + t • v) - z‖ = t * ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    rw [htv] at hlip_t
    calc t⁻¹ * ‖φ (z + t • v) - φ z‖ ≤ t⁻¹ * (C₀ * (t * ‖v‖)) :=
          mul_le_mul_of_nonneg_left hlip_t (inv_nonneg.mpr ht.le)
      _ = C₀ * ‖v‖ := by field_simp [ht.ne']
  exact le_of_tendsto hslope hev

private lemma plrnn_cycle_region_setup {N M : ℕ} (p : PLRNN N M) (s : Fin N → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin M)) {k : ℕ} (hk : 0 < k)
    (hper : Function.minimalPeriod (p.step s) z₀ = k)
    (hoff : ∀ i : Fin k, ∀ m : Fin M, ((p.step s)^[i.1] z₀) m ≠ 0)
    (hρ : spectralRadius ℂ (matProd (fun i ↦
      p.regionMatrix ((p.step s)^[i] z₀)) k).toComplex < 1)
    (z₁ : EuclideanSpace ℝ (Fin M))
    (hbasin : Tendsto (fun t ↦ Metric.infDist ((p.step s)^[t] z₁)
      (Set.range fun i : Fin k ↦ (p.step s)^[i.1] z₀)) atTop (𝓝 0)) :
    ∃ (T₀ : ℕ) (Dz_per : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M))
      (C₁ η₀ Cm rm : ℝ),
      0 < C₁ ∧ η₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < Cm ∧ rm ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ t ≥ T₀, ∀ m : Fin M, ((p.step s)^[t] z₁) m ≠ 0) ∧
      (∀ n, Dz_per (n + k) = Dz_per n) ∧
      (∀ m : ℕ, ‖(clmProd Dz_per k) ^ m‖ ≤ C₁ * η₀ ^ m) ∧
      Tendsto (fun t ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (p.regionMatrix ((p.step s)^[t] z₁)) - Dz_per t‖) atTop (𝓝 0) ∧
      (∀ a b : ℕ, a ≤ b →
        ‖clmSubProd (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
          (p.regionMatrix ((p.step s)^[t] z₁))) a b‖ ≤ Cm * rm ^ (b - a)) := by
  obtain ⟨r₀, T₀, hreg⟩ := plrnn_basin_eventually_same_region p s z₀ hk hper hoff z₁ hbasin
  have hfk : (p.step s)^[k] z₀ = z₀ := by
    simpa [hper] using Function.iterate_minimalPeriod (f := p.step s) (x := z₀)
  let J₀ : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
    fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (p.regionMatrix ((p.step s)^[t] z₀))
  have hper_J₀ : ∀ n, J₀ (n + k) = J₀ n := fun n ↦ by
    dsimp only [J₀]
    rw [Function.iterate_add_apply, hfk]
  obtain ⟨C₀, hC₀, η₀, hη₀, hpow_mat⟩ := norm_pow_le_of_spectralRadius_lt_one hρ
  have hpow_J₀ : ∀ m : ℕ, ‖(clmProd J₀ k) ^ m‖ ≤ C₀ * η₀ ^ m := fun m ↦ by
    have hprod : clmProd J₀ k =
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          (matProd (fun i ↦ p.regionMatrix ((p.step s)^[i] z₀)) k) := by
      rw [toEuclideanCLM_matProd]
    rw [hprod, ← map_pow, Matrix.l2_opNorm_toEuclideanCLM]
    exact hpow_mat m
  obtain ⟨C₁, hC₁, hpow_rot⟩ := clmProd_cyclic_pow_decay J₀ hper_J₀ hC₀ hη₀ hpow_J₀ r₀
  let Dz_per : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
    fun t ↦ J₀ ((t + r₀.1) % k)
  have hper_Dz : ∀ n, Dz_per (n + k) = Dz_per n := fun n ↦ by
    dsimp only [Dz_per]
    rw [show n + k + r₀.1 = (n + r₀.1) + 1 * k by ring, Nat.add_mul_mod_self_right]
  let Dz : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
    fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (p.regionMatrix ((p.step s)^[t] z₁))
  have htend_Dz : Tendsto (fun t ↦ ‖Dz t - Dz_per t‖) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop T₀] with t ht
    dsimp only [Dz, Dz_per, J₀]
    rw [(hreg t ht).2, sub_self, norm_zero]
  obtain ⟨Cm, hCm, rm, hrm, hsub⟩ :=
    norm_clmSubProd_le_of_tendsto Dz Dz_per hk hper_Dz hC₁ hη₀ hpow_rot htend_Dz
  exact ⟨T₀, Dz_per, C₁, η₀, Cm, rm, hC₁, hη₀, hCm, hrm, fun t ht ↦ (hreg t ht).1,
    hper_Dz, hpow_rot, htend_Dz, hsub⟩

/-- **Theorem 1(i) & (iii) region-matrix & BPTT core for `PLRNN`**: for a `PLRNN` whose stable
`k`-cycle avoids switching hyperplanes, every orbit `z₁` in its basin of attraction has
exponentially vanishing region-matrix products `‖matProd (fun t ↦ p.regionMatrix ...) T‖`,
uniformly bounded orbit norms, and uniformly bounded BPTT tangents and loss gradients (without
requiring `z₁`'s initial transient to avoid switching hyperplanes). -/
theorem plrnn_cycle_region_jacobian_and_bptt_bounded {N M : ℕ} (p : PLRNN N M) (s : Fin N → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin M)) {k : ℕ} (hk : 0 < k)
    (hper : Function.minimalPeriod (p.step s) z₀ = k)
    (hoff : ∀ i : Fin k, ∀ m : Fin M, ((p.step s)^[i.1] z₀) m ≠ 0)
    (hρ : spectralRadius ℂ (matProd (fun i ↦
      p.regionMatrix ((p.step s)^[i] z₀)) k).toComplex < 1)
    (z₁ : EuclideanSpace ℝ (Fin M))
    (hbasin : Tendsto (fun t ↦ Metric.infDist ((p.step s)^[t] z₁)
      (Set.range fun i : Fin k ↦ (p.step s)^[i.1] z₀)) atTop (𝓝 0)) :
    (∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ T : ℕ,
      ‖matProd (fun t ↦ p.regionMatrix ((p.step s)^[t] z₁)) T‖ ≤ C * r ^ T) ∧
    (∃ q_bar ≥ 0, ∀ t : ℕ, ‖(p.step s)^[t] z₁‖ ≤ q_bar) ∧
    (∀ {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
      (Dθ : ℕ → Θ →L[ℝ] EuclideanSpace ℝ (Fin M))
      (DL : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)
      {ξ C_L : ℝ}, 0 ≤ ξ → 0 ≤ C_L → (∀ t, ‖Dθ t‖ ≤ ξ) → (∀ T, ‖DL T‖ ≤ C_L) →
      ∃ B_tan ≥ 0, ∀ T : ℕ,
        ‖bpttTangent Dθ (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
          (p.regionMatrix ((p.step s)^[t] z₁))) T‖ ≤ B_tan ∧
        ‖(DL T).comp (bpttTangent Dθ (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
          (p.regionMatrix ((p.step s)^[t] z₁))) T)‖ ≤ C_L * B_tan) := by
  obtain ⟨_, Dz_per, C₁, η₀, Cm, rm, hC₁, hη₀, hCm, hrm, _, hper_Dz, hpow_rot, htend_Dz, hsub⟩ :=
    plrnn_cycle_region_setup p s z₀ hk hper hoff hρ z₁ hbasin
  have hmat_le : ∀ T : ℕ,
      ‖matProd (fun t ↦ p.regionMatrix ((p.step s)^[t] z₁)) T‖ ≤ Cm * rm ^ T := fun T ↦ by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, toEuclideanCLM_matProd, ← clmSubProd_zero]
    simpa only [Nat.sub_zero] using hsub 0 T (Nat.zero_le T)
  have hpart2 : ∃ q_bar ≥ 0, ∀ t : ℕ, ‖(p.step s)^[t] z₁‖ ≤ q_bar := by
    obtain ⟨r_cyc, hr_cyc⟩ := cyclic_orbit_tendsto_phase (p.step s) z₀ hk hper
      (fun _ ↦ (p.continuous_step s).continuousAt) z₁ hbasin
    obtain ⟨T_bd, hT_bd⟩ := (hr_cyc.eventually (Iio_mem_nhds zero_lt_one)).exists_forall_of_atTop
    let q_cyc : ℝ := ∑ i ∈ Finset.range k, ‖(p.step s)^[i] z₀‖
    let q_pre : ℝ := ∑ t ∈ Finset.range T_bd, ‖(p.step s)^[t] z₁‖
    refine ⟨q_pre + q_cyc + 1, by positivity, fun t ↦ ?_⟩
    by_cases ht : T_bd ≤ t
    · let idx : ℕ := (t + r_cyc.1) % k
      have hidx_mem : idx ∈ Finset.range k := Finset.mem_range.mpr (Nat.mod_lt _ hk)
      have hcyc_le : ‖(p.step s)^[idx] z₀‖ ≤ q_cyc :=
        Finset.single_le_sum (f := fun i ↦ ‖(p.step s)^[i] z₀‖)
          (fun i _ ↦ norm_nonneg _) hidx_mem
      have hdist : ‖(p.step s)^[t] z₁ - (p.step s)^[idx] z₀‖ < 1 := by
        simpa [dist_eq_norm] using hT_bd t ht
      calc ‖(p.step s)^[t] z₁‖
          = ‖(p.step s)^[idx] z₀ + ((p.step s)^[t] z₁ - (p.step s)^[idx] z₀)‖ := by abel_nf
        _ ≤ ‖(p.step s)^[idx] z₀‖ + ‖(p.step s)^[t] z₁ - (p.step s)^[idx] z₀‖ := norm_add_le _ _
        _ ≤ q_cyc + 1 := add_le_add hcyc_le hdist.le
        _ ≤ q_pre + q_cyc + 1 := by
            linarith [Finset.sum_nonneg (s := Finset.range T_bd)
              (fun j _ ↦ norm_nonneg ((p.step s)^[j] z₁))]
    · have ht_lt : t < T_bd := not_le.mp ht
      have hpre_le : ‖(p.step s)^[t] z₁‖ ≤ q_pre :=
        Finset.single_le_sum (f := fun j ↦ ‖(p.step s)^[j] z₁‖)
          (fun j _ ↦ norm_nonneg _) (Finset.mem_range.mpr ht_lt)
      have hq_nn : 0 ≤ q_cyc := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
      linarith
  let Dz : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
    fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (p.regionMatrix ((p.step s)^[t] z₁))
  refine ⟨⟨Cm, hCm, rm, hrm, hmat_le⟩, hpart2, fun {Θ} _ _ Dθ DL {ξ C_L} hξ hCL hDθ hDL ↦ ?_⟩
  exact bpttTangent_bounded_of_tendsto_periodic Dθ Dz Dz_per DL hk hper_Dz hC₁ hη₀ hξ hCL
    hpow_rot htend_Dz hDθ hDL

/-- **Theorem 1(i) `DifferentiableAt`-guarded derivative bound for `PLRNN`**: along any basin
orbit `z₁` of a switching-hyperplane-avoiding stable `k`-cycle, at every horizon `T` where
`(p.step s)^[T]` is differentiable at `z₁`, `‖fderiv ℝ ((p.step s)^[T]) z₁‖` decays
exponentially. -/
theorem plrnn_cycle_fderiv_le_of_differentiableAt {N M : ℕ} (p : PLRNN N M) (s : Fin N → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin M)) {k : ℕ} (hk : 0 < k)
    (hper : Function.minimalPeriod (p.step s) z₀ = k)
    (hoff : ∀ i : Fin k, ∀ m : Fin M, ((p.step s)^[i.1] z₀) m ≠ 0)
    (hρ : spectralRadius ℂ (matProd (fun i ↦
      p.regionMatrix ((p.step s)^[i] z₀)) k).toComplex < 1)
    (z₁ : EuclideanSpace ℝ (Fin M))
    (hbasin : Tendsto (fun t ↦ Metric.infDist ((p.step s)^[t] z₁)
      (Set.range fun i : Fin k ↦ (p.step s)^[i.1] z₀)) atTop (𝓝 0)) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ T : ℕ,
      DifferentiableAt ℝ ((p.step s)^[T]) z₁ →
      ‖fderiv ℝ ((p.step s)^[T]) z₁‖ ≤ C * r ^ T := by
  obtain ⟨T₀, _, _, _, Cm, rm, _, _, hCm, hrm, hne_tail, _, _, _, hsub⟩ :=
    plrnn_cycle_region_setup p s z₀ hk hper hoff hρ z₁ hbasin
  let Dz : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
    fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (p.regionMatrix ((p.step s)^[t] z₁))
  let L₀ : ℝ := ‖p.autoMatrix‖ + ‖p.connWeight‖
  have hL₀_nn : 0 ≤ L₀ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hfd_tail : ∀ T ≥ T₀, DifferentiableAt ℝ ((p.step s)^[T]) z₁ →
      ‖fderiv ℝ ((p.step s)^[T]) z₁‖ ≤ (L₀ ^ T₀ * (Cm * (rm ^ T₀)⁻¹)) * rm ^ T := by
    intro T hT hdiff
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hT
    have hdiff_tail : ∀ d < m, HasFDerivAt (p.step s) (Dz (T₀ + d))
        ((p.step s)^[d] ((p.step s)^[T₀] z₁)) := fun d _ ↦ by
      rw [← Function.iterate_add_apply, add_comm d T₀]
      exact p.hasFDerivAt_step_of_ne_zero s (hne_tail (T₀ + d) (Nat.le_add_right _ _))
    have hfd_m :
        HasFDerivAt ((p.step s)^[m]) (clmSubProd Dz T₀ (T₀ + m)) ((p.step s)^[T₀] z₁) := by
      have h1 := hasFDerivAt_iterate (p.step s) (fun d ↦ Dz (T₀ + d))
        ((p.step s)^[T₀] z₁) m hdiff_tail
      have hsub_eq : clmSubProd Dz T₀ (T₀ + m) = clmProd (fun d ↦ Dz (T₀ + d)) m := by
        rw [clmSubProd_def, Nat.add_sub_cancel_left]
      rwa [← hsub_eq] at h1
    have hlip_T0 : ∀ x : EuclideanSpace ℝ (Fin M),
        ‖(p.step s)^[T₀] x - (p.step s)^[T₀] z₁‖ ≤ L₀ ^ T₀ * ‖x - z₁‖ :=
      fun x ↦ plrnn_lipschitz_iterate p s T₀ x z₁
    have hsub_norm : ‖clmSubProd Dz T₀ (T₀ + m)‖ ≤ Cm * rm ^ m := by
      simpa only [Nat.add_sub_cancel_left] using hsub T₀ (T₀ + m) (Nat.le_add_right _ _)
    have hlip_all : ∀ ε > 0, ∀ᶠ x in 𝓝 z₁,
        ‖(p.step s)^[T₀ + m] x - (p.step s)^[T₀ + m] z₁‖ ≤
          ((‖clmSubProd Dz T₀ (T₀ + m)‖ + ε) * L₀ ^ T₀) * ‖x - z₁‖ := by
      intro ε hε
      have hball := hfd_m.isLittleO.bound hε
      have hcont_T0 : ContinuousAt ((p.step s)^[T₀]) z₁ :=
        ((p.continuous_step s).iterate T₀).continuousAt
      filter_upwards [hcont_T0.tendsto.eventually hball] with x hx
      have hsplit_x : (p.step s)^[T₀ + m] x = (p.step s)^[m] ((p.step s)^[T₀] x) := by
        rw [add_comm T₀ m, Function.iterate_add_apply]
      have hsplit_z : (p.step s)^[T₀ + m] z₁ = (p.step s)^[m] ((p.step s)^[T₀] z₁) := by
        rw [add_comm T₀ m, Function.iterate_add_apply]
      rw [hsplit_x, hsplit_z]
      have hlin : ‖(p.step s)^[m] ((p.step s)^[T₀] x) - (p.step s)^[m] ((p.step s)^[T₀] z₁)‖ ≤
          (‖clmSubProd Dz T₀ (T₀ + m)‖ + ε) * ‖(p.step s)^[T₀] x - (p.step s)^[T₀] z₁‖ := by
        have htri : ‖(p.step s)^[m] ((p.step s)^[T₀] x) - (p.step s)^[m] ((p.step s)^[T₀] z₁)‖ ≤
            ‖(p.step s)^[m] ((p.step s)^[T₀] x) - (p.step s)^[m] ((p.step s)^[T₀] z₁) -
              clmSubProd Dz T₀ (T₀ + m) ((p.step s)^[T₀] x - (p.step s)^[T₀] z₁)‖ +
            ‖clmSubProd Dz T₀ (T₀ + m) ((p.step s)^[T₀] x - (p.step s)^[T₀] z₁)‖ := by
          have := norm_add_le
            ((p.step s)^[m] ((p.step s)^[T₀] x) - (p.step s)^[m] ((p.step s)^[T₀] z₁) -
              clmSubProd Dz T₀ (T₀ + m) ((p.step s)^[T₀] x - (p.step s)^[T₀] z₁))
            (clmSubProd Dz T₀ (T₀ + m) ((p.step s)^[T₀] x - (p.step s)^[T₀] z₁))
          simpa only [sub_add_cancel] using this
        have h1 : ‖(p.step s)^[m] ((p.step s)^[T₀] x) - (p.step s)^[m] ((p.step s)^[T₀] z₁) -
            clmSubProd Dz T₀ (T₀ + m) ((p.step s)^[T₀] x - (p.step s)^[T₀] z₁)‖ ≤
            ε * ‖(p.step s)^[T₀] x - (p.step s)^[T₀] z₁‖ := by
          simpa [Real.norm_eq_abs] using hx
        have h2 : ‖clmSubProd Dz T₀ (T₀ + m) ((p.step s)^[T₀] x - (p.step s)^[T₀] z₁)‖ ≤
            ‖clmSubProd Dz T₀ (T₀ + m)‖ * ‖(p.step s)^[T₀] x - (p.step s)^[T₀] z₁‖ :=
          (clmSubProd Dz T₀ (T₀ + m)).le_opNorm _
        linarith
      calc ‖(p.step s)^[m] ((p.step s)^[T₀] x) - (p.step s)^[m] ((p.step s)^[T₀] z₁)‖
          ≤ (‖clmSubProd Dz T₀ (T₀ + m)‖ + ε) * ‖(p.step s)^[T₀] x - (p.step s)^[T₀] z₁‖ :=
            hlin
        _ ≤ (‖clmSubProd Dz T₀ (T₀ + m)‖ + ε) * (L₀ ^ T₀ * ‖x - z₁‖) :=
            mul_le_mul_of_nonneg_left (hlip_T0 x) (by positivity)
        _ = ((‖clmSubProd Dz T₀ (T₀ + m)‖ + ε) * L₀ ^ T₀) * ‖x - z₁‖ := by ring
    have hfd_eps : ∀ ε > 0, ‖fderiv ℝ ((p.step s)^[T₀ + m]) z₁‖ ≤
        (‖clmSubProd Dz T₀ (T₀ + m)‖ + ε) * L₀ ^ T₀ := fun ε hε ↦
      norm_fderiv_le_of_differentiableAt_lip hdiff (by positivity) (hlip_all ε hε)
    have hfd_exact : ‖fderiv ℝ ((p.step s)^[T₀ + m]) z₁‖ ≤
        ‖clmSubProd Dz T₀ (T₀ + m)‖ * L₀ ^ T₀ := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rcases eq_or_lt_of_le (pow_nonneg hL₀_nn T₀) with hL0 | hLpos
      · have h1 := hfd_eps 1 zero_lt_one
        rw [← hL0, mul_zero] at h1
        rw [← hL0, mul_zero]
        linarith
      · have h1 := hfd_eps (δ / L₀ ^ T₀) (div_pos hδ hLpos)
        rwa [add_mul, div_mul_cancel₀ _ hLpos.ne'] at h1
    have hsplit_pow : rm ^ m = (rm ^ T₀)⁻¹ * rm ^ (T₀ + m) := by
      rw [pow_add, inv_mul_cancel_left₀ (pow_ne_zero _ hrm.1.ne')]
    calc ‖fderiv ℝ ((p.step s)^[T₀ + m]) z₁‖
        ≤ ‖clmSubProd Dz T₀ (T₀ + m)‖ * L₀ ^ T₀ := hfd_exact
      _ ≤ (Cm * rm ^ m) * L₀ ^ T₀ :=
          mul_le_mul_of_nonneg_right hsub_norm (pow_nonneg hL₀_nn T₀)
      _ = (L₀ ^ T₀ * (Cm * (rm ^ T₀)⁻¹)) * rm ^ (T₀ + m) := by rw [hsplit_pow]; ring
  have hfd_pre : ∀ T < T₀, DifferentiableAt ℝ ((p.step s)^[T]) z₁ →
      ‖fderiv ℝ ((p.step s)^[T]) z₁‖ ≤ L₀ ^ T := fun T _ hdiff ↦
    norm_fderiv_le_of_differentiableAt_lip hdiff (pow_nonneg hL₀_nn T)
      (Filter.Eventually.of_forall fun x ↦ plrnn_lipschitz_iterate p s T x z₁)
  let C_pre : ℝ := ∑ T ∈ Finset.range T₀, L₀ ^ T * (rm ^ T)⁻¹
  let C_all : ℝ := max (L₀ ^ T₀ * (Cm * (rm ^ T₀)⁻¹)) C_pre + 1
  have hC_pos : 0 < C_all := by
    have h1 : 0 ≤ C_pre := Finset.sum_nonneg fun T _ ↦
      mul_nonneg (pow_nonneg hL₀_nn T) (inv_nonneg.mpr (pow_nonneg hrm.1.le T))
    linarith [le_max_right (L₀ ^ T₀ * (Cm * (rm ^ T₀)⁻¹)) C_pre]
  refine ⟨C_all, hC_pos, rm, hrm, fun T hdiff ↦ ?_⟩
  by_cases hT : T₀ ≤ T
  · refine (hfd_tail T hT hdiff).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hrm.1.le T))
    exact (le_max_left _ C_pre).trans (le_add_of_nonneg_right zero_le_one)
  · have hTlt : T < T₀ := not_le.mp hT
    have hle_pre : L₀ ^ T * (rm ^ T)⁻¹ ≤ C_pre :=
      Finset.single_le_sum (fun t _ ↦ mul_nonneg (pow_nonneg hL₀_nn t)
        (inv_nonneg.mpr (pow_nonneg hrm.1.le t))) (Finset.mem_range.mpr hTlt)
    have hle_C : L₀ ^ T * (rm ^ T)⁻¹ ≤ C_all :=
      (hle_pre.trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
    calc ‖fderiv ℝ ((p.step s)^[T]) z₁‖ ≤ L₀ ^ T := hfd_pre T hTlt hdiff
      _ = (L₀ ^ T * (rm ^ T)⁻¹) * rm ^ T := by field_simp [(pow_pos hrm.1 T).ne']
      _ ≤ C_all * rm ^ T := mul_le_mul_of_nonneg_right hle_C (pow_nonneg hrm.1.le T)

/-- **Theorem 1(i) & (iii) for `PLRNN`** (`neurips_2022.tex` lines 384--387, 1629--1769):
for a `PLRNN` whose stable `k`-cycle avoids switching hyperplanes and any basin orbit `z₁`
staying off switching hyperplanes (`hoff_z₁`), `(p.step s)^[T]` is differentiable at `z₁` with
exact Jacobian `Matrix.toEuclideanCLM (matProd (fun t ↦ p.regionMatrix ((p.step s)^[t] z₁)) T)`,
exponentially vanishing state Jacobians, and uniformly bounded orbit norms, BPTT tangents, and
instantaneous loss gradients. -/
theorem plrnn_cycle_jacobian_and_bptt_bounded {N M : ℕ} (p : PLRNN N M) (s : Fin N → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin M)) {k : ℕ} (hk : 0 < k)
    (hper : Function.minimalPeriod (p.step s) z₀ = k)
    (hoff : ∀ i : Fin k, ∀ m : Fin M, ((p.step s)^[i.1] z₀) m ≠ 0)
    (hρ : spectralRadius ℂ (matProd (fun i ↦
      p.regionMatrix ((p.step s)^[i] z₀)) k).toComplex < 1)
    (z₁ : EuclideanSpace ℝ (Fin M))
    (hbasin : Tendsto (fun t ↦ Metric.infDist ((p.step s)^[t] z₁)
      (Set.range fun i : Fin k ↦ (p.step s)^[i.1] z₀)) atTop (𝓝 0))
    (hoff_z₁ : ∀ t : ℕ, ∀ m : Fin M, ((p.step s)^[t] z₁) m ≠ 0) :
    (∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ T : ℕ,
      HasFDerivAt ((p.step s)^[T])
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (matProd (fun t ↦ p.regionMatrix ((p.step s)^[t] z₁)) T)) z₁ ∧
      ‖fderiv ℝ ((p.step s)^[T]) z₁‖ ≤ C * r ^ T ∧
      ‖matProd (fun t ↦ p.regionMatrix ((p.step s)^[t] z₁)) T‖ ≤ C * r ^ T) ∧
    (∃ q_bar ≥ 0, ∀ t : ℕ, ‖(p.step s)^[t] z₁‖ ≤ q_bar) ∧
    (∀ {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
      (Dθ : ℕ → Θ →L[ℝ] EuclideanSpace ℝ (Fin M))
      (DL : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)
      {ξ C_L : ℝ}, 0 ≤ ξ → 0 ≤ C_L → (∀ t, ‖Dθ t‖ ≤ ξ) → (∀ T, ‖DL T‖ ≤ C_L) →
      ∃ B_tan ≥ 0, ∀ T : ℕ,
        ‖bpttTangent Dθ (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
          (p.regionMatrix ((p.step s)^[t] z₁))) T‖ ≤ B_tan ∧
        ‖(DL T).comp (bpttTangent Dθ (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
          (p.regionMatrix ((p.step s)^[t] z₁))) T)‖ ≤ C_L * B_tan) := by
  obtain ⟨⟨C, hC, r, hr, hmat⟩, hq, hbptt⟩ :=
    plrnn_cycle_region_jacobian_and_bptt_bounded p s z₀ hk hper hoff hρ z₁ hbasin
  refine ⟨⟨C, hC, r, hr, fun T ↦ ?_⟩, hq, hbptt⟩
  have hfd : HasFDerivAt ((p.step s)^[T])
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (matProd (fun t ↦ p.regionMatrix ((p.step s)^[t] z₁)) T)) z₁ := by
    rw [toEuclideanCLM_matProd]
    exact hasFDerivAt_iterate (p.step s)
      (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (p.regionMatrix ((p.step s)^[t] z₁)))
      z₁ T fun t _ ↦ p.hasFDerivAt_step_of_ne_zero s (hoff_z₁ t)
  refine ⟨hfd, ?_, hmat T⟩
  rw [hfd.fderiv, Matrix.l2_opNorm_toEuclideanCLM]
  exact hmat T

/-- **Theorem 1(iii) concrete `PLRNN` parameter-orbit & loss-gradient bound**: along a basin
orbit whose initial segment avoids switching hyperplanes (`hoff_z₁`), the exact BPTT tangent
vectors `bpttTangent` of `PLRNN.withConnWeightEntry` and instantaneous loss gradients remain
uniformly bounded (`‖dθ t‖ ≤ q_bar` automatically by orbit boundedness!). -/
theorem PLRNN.cycle_bptt_and_loss_bounded {N M : ℕ} (p : PLRNN N M) (m l : Fin M)
    (s : Fin N → ℝ) (z₀ : EuclideanSpace ℝ (Fin M)) {k : ℕ} (hk : 0 < k)
    (hper : Function.minimalPeriod (p.step s) z₀ = k)
    (hoff_cyc : ∀ i : Fin k, ∀ j : Fin M, ((p.step s)^[i.1] z₀) j ≠ 0)
    (hρ : spectralRadius ℂ (matProd (fun i ↦
      p.regionMatrix ((p.step s)^[i] z₀)) k).toComplex < 1)
    (z₁ : EuclideanSpace ℝ (Fin M))
    (hbasin : Tendsto (fun t ↦ Metric.infDist ((p.step s)^[t] z₁)
      (Set.range fun i : Fin k ↦ (p.step s)^[i.1] z₀)) atTop (𝓝 0))
    (hoff_z₁ : ∀ t : ℕ, ∀ j : Fin M, ((p.step s)^[t] z₁) j ≠ 0)
    (L : ℕ → EuclideanSpace ℝ (Fin M) → ℝ) (DL : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)
    {C_L : ℝ} (hCL : 0 ≤ C_L)
    (hL : ∀ T, HasFDerivAt (L T) (DL T) ((p.step s)^[T] z₁))
    (hDL : ∀ T : ℕ, ‖DL T‖ ≤ C_L) :
    let F : ℕ → ℝ → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) :=
      fun _ w z ↦ (p.withConnWeightEntry m l w).step s z
    ∃ B_tan ≥ 0, ∀ T : ℕ,
      (∃ tan : EuclideanSpace ℝ (Fin M),
        HasDerivAt (fun w ↦ paramOrbit F z₁ w T) tan (p.connWeight m l) ∧
        ‖tan‖ ≤ B_tan ∧
        HasDerivAt (fun w ↦ L T (paramOrbit F z₁ w T)) (DL T tan) (p.connWeight m l) ∧
        |deriv (fun w ↦ L T (paramOrbit F z₁ w T)) (p.connWeight m l)| ≤ C_L * B_tan) := by
  intro F
  obtain ⟨_, ⟨q_bar, hq_nn, hq⟩, hbptt⟩ :=
    plrnn_cycle_jacobian_and_bptt_bounded p s z₀ hk hper hoff_cyc hρ z₁ hbasin hoff_z₁
  let dθ : ℕ → EuclideanSpace ℝ (Fin M) := fun t ↦
    (PLRNN.activeIndicator ((p.step s)^[t] z₁) l * ((p.step s)^[t] z₁) l) •
      EuclideanSpace.single m (1 : ℝ)
  let Dθ : ℕ → ℝ →L[ℝ] EuclideanSpace ℝ (Fin M) :=
    fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (dθ t)
  let Dz : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
    fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (p.regionMatrix ((p.step s)^[t] z₁))
  have hDθ : ∀ t : ℕ, ‖Dθ t‖ ≤ q_bar := fun t ↦ by
    rw [ContinuousLinearMap.norm_toSpanSingleton]
    dsimp only [dθ]
    rw [norm_smul, Real.norm_eq_abs, (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 m,
      mul_one, abs_mul]
    have hind_le : |PLRNN.activeIndicator ((p.step s)^[t] z₁) l| ≤ 1 := by
      rw [PLRNN.activeIndicator_apply]
      split_ifs <;> norm_num
    have hcoord_le : |((p.step s)^[t] z₁) l| ≤ q_bar :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((p.step s)^[t] z₁) l :
        |((p.step s)^[t] z₁) l| ≤ ‖(p.step s)^[t] z₁‖).trans (hq t)
    calc |PLRNN.activeIndicator ((p.step s)^[t] z₁) l| * |((p.step s)^[t] z₁) l|
        ≤ 1 * q_bar := mul_le_mul hind_le hcoord_le (abs_nonneg _) zero_le_one
      _ = q_bar := one_mul _
  obtain ⟨B_tan, hB_nn, hbd⟩ := hbptt Dθ DL hq_nn hCL hDθ hDL
  have horb_eq : ∀ t, paramOrbit F z₁ (p.connWeight m l) t = (p.step s)^[t] z₁ := fun t ↦ by
    induction t with
    | zero => rfl
    | succ n ih =>
      simp only [paramOrbit_succ, F, PLRNN.withConnWeightEntry_self, ih,
        Function.iterate_succ_apply']
  have hspan : ∀ n, bpttTangent Dθ Dz n 1 = bpttVecTangent dθ Dz n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ u ih => simp [Dθ, bpttTangent_succ, bpttVecTangent_succ, ih]
  have hstep : ∀ T, HasDerivAt (fun w ↦ paramOrbit F z₁ w T)
      (bpttVecTangent dθ Dz T) (p.connWeight m l) := fun T ↦ by
    refine hasDerivAt_paramOrbit F z₁ (p.connWeight m l) dθ Dz T fun t _ ↦ ?_
    rw [horb_eq t]
    exact p.hasFDerivAt_withConnWeightEntry m l s (hoff_z₁ t)
  refine ⟨B_tan, hB_nn, fun T ↦ ⟨bpttVecTangent dθ Dz T, hstep T, ?_, ?_, ?_⟩⟩
  · calc ‖bpttVecTangent dθ Dz T‖ = ‖bpttTangent Dθ Dz T 1‖ := by rw [hspan]
      _ ≤ ‖bpttTangent Dθ Dz T‖ * ‖(1 : ℝ)‖ := (bpttTangent Dθ Dz T).le_opNorm 1
      _ ≤ B_tan := by simpa using (hbd T).1
  · exact ((horb_eq T).symm ▸ hL T).comp_hasDerivAt (p.connWeight m l) (hstep T)
  · have hloss : HasDerivAt (fun w ↦ L T (paramOrbit F z₁ w T))
        (DL T (bpttVecTangent dθ Dz T)) (p.connWeight m l) :=
      ((horb_eq T).symm ▸ hL T).comp_hasDerivAt (p.connWeight m l) (hstep T)
    rw [← Real.norm_eq_abs, hloss.deriv, ← hspan T, ← ContinuousLinearMap.comp_apply]
    calc ‖((DL T).comp (bpttTangent Dθ Dz T)) 1‖
        ≤ ‖(DL T).comp (bpttTangent Dθ Dz T)‖ * ‖(1 : ℝ)‖ :=
          ((DL T).comp (bpttTangent Dθ Dz T)).le_opNorm 1
      _ ≤ C_L * B_tan := by simpa using (hbd T).2

/-- Unconditional non-degenerate `M = 2` `PLRNN` witness with hyperbolic fixed point
`z₀ = (4, 4)` (`k = 1`, spectral radius `3 / 4 < 1`). -/
noncomputable def witnessStablePLRNN : PLRNN 1 2 where
  autoDiag := fun _ ↦ 1 / 2
  connWeight := Matrix.diagonal ![1 / 4, 1 / 4]
  inputWeight := 0
  bias := fun _ ↦ 1

private lemma witnessStablePLRNN_step_apply (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (witnessStablePLRNN.step 0 z) i = (1 / 2 : ℝ) * z i + (1 / 4 : ℝ) * max (z i) 0 + 1 := by
  rw [PLRNN.step_def, PLRNN.autoMatrix_def]
  simp only [PiLp.add_apply, toEuclideanCLM_eq_symm_mulVec, vecAct_def,
    NeuralNetwork.multidimAct_def]
  have hsymm : ∀ (v : Fin 2 → ℝ) (j : Fin 2),
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm v) j = v j := fun _ _ ↦ rfl
  rw [hsymm, hsymm, hsymm]
  simp only [witnessStablePLRNN, Matrix.mulVec_diagonal, Matrix.zero_mulVec,
    zero_add, NeuralNetwork.relu_def]
  fin_cases i <;> rfl

private lemma witnessStablePLRNN_iterate_nonneg {z : EuclideanSpace ℝ (Fin 2)}
    (hz : ∀ i : Fin 2, 0 ≤ z i) (t : ℕ) (i : Fin 2) :
    ((witnessStablePLRNN.step 0)^[t] z) i = 4 + (3 / 4 : ℝ) ^ t * (z i - 4) ∧
      0 ≤ ((witnessStablePLRNN.step 0)^[t] z) i := by
  induction t with
  | zero => simp [hz i]
  | succ t ih =>
    rw [Function.iterate_succ_apply', witnessStablePLRNN_step_apply, max_eq_left ih.2]
    refine ⟨by rw [ih.1, pow_succ']; ring, by linarith [ih.2]⟩

private lemma witnessStablePLRNN_basin (z₀ z : EuclideanSpace ℝ (Fin 2))
    (hlim : ∀ i : Fin 2, Tendsto (fun t ↦ ((witnessStablePLRNN.step 0)^[t] z) i)
      atTop (𝓝 (z₀ i))) :
    Tendsto (fun t ↦ Metric.infDist ((witnessStablePLRNN.step 0)^[t] z)
      (Set.range fun i : Fin 1 ↦ (witnessStablePLRNN.step 0)^[i.1] z₀)) atTop (𝓝 0) := by
  have hrange : (Set.range fun i : Fin 1 ↦ (witnessStablePLRNN.step 0)^[i.1] z₀) = {z₀} := by
    ext y; simp
  have hsum : Tendsto (fun t ↦ ‖((witnessStablePLRNN.step 0)^[t] z) 0 - z₀ 0‖ ^ 2 +
      ‖((witnessStablePLRNN.step 0)^[t] z) 1 - z₀ 1‖ ^ 2) atTop (𝓝 0) := by
    simpa using (((hlim 0).sub_const (z₀ 0)).norm.pow 2).add
      (((hlim 1).sub_const (z₀ 1)).norm.pow 2)
  rw [hrange]
  simpa [Metric.infDist_singleton, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    using hsum.sqrt

/-- Unconditional non-degenerate `M = 2` witness jointly verifying
`plrnn_cycle_jacobian_and_bptt_bounded` and `PLRNN.cycle_bptt_and_loss_bounded` (with nonzero
`DL`) at `z₁ = (2, 2)`, and `plrnn_cycle_region_jacobian_and_bptt_bounded` at `z₁' = (-2, -2)`
(which hits `{z_m = 0}` at `t = 1`). -/
theorem witnessStablePLRNN_cycle_witness :
    let s : Fin 1 → ℝ := 0
    let z₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![4, 4]
    let z₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 2]
    let z₁' : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-2, -2]
    let L : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ z ↦ z 0
    let DL : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let F : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ w z ↦ (witnessStablePLRNN.withConnWeightEntry 0 0 w).step s z
    Function.minimalPeriod (witnessStablePLRNN.step s) z₀ = 1 ∧
    (∀ i : Fin 1, ∀ m : Fin 2, ((witnessStablePLRNN.step s)^[i.1] z₀) m ≠ 0) ∧
    spectralRadius ℂ (matProd (fun i ↦
      witnessStablePLRNN.regionMatrix ((witnessStablePLRNN.step s)^[i] z₀)) 1).toComplex < 1 ∧
    (∀ t : ℕ, ∀ m : Fin 2, ((witnessStablePLRNN.step s)^[t] z₁) m ≠ 0) ∧
    (∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ T : ℕ,
      HasFDerivAt ((witnessStablePLRNN.step s)^[T]) (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (matProd (fun t ↦ witnessStablePLRNN.regionMatrix
          ((witnessStablePLRNN.step s)^[t] z₁)) T)) z₁ ∧
      ‖fderiv ℝ ((witnessStablePLRNN.step s)^[T]) z₁‖ ≤ C * r ^ T ∧
      ‖matProd (fun t ↦ witnessStablePLRNN.regionMatrix
        ((witnessStablePLRNN.step s)^[t] z₁)) T‖ ≤ C * r ^ T) ∧
    (∃ q_bar ≥ 0, ∀ t : ℕ, ‖(witnessStablePLRNN.step s)^[t] z₁‖ ≤ q_bar) ∧
    (DL 0 ≠ 0 ∧ ∃ B_tan ≥ 0, ∀ T : ℕ,
      ∃ tan : EuclideanSpace ℝ (Fin 2),
        HasDerivAt (fun w ↦ paramOrbit F z₁ w T) tan (witnessStablePLRNN.connWeight 0 0) ∧
        ‖tan‖ ≤ B_tan ∧
        HasDerivAt (fun w ↦ L T (paramOrbit F z₁ w T)) (DL T tan)
          (witnessStablePLRNN.connWeight 0 0) ∧
        |deriv (fun w ↦ L T (paramOrbit F z₁ w T)) (witnessStablePLRNN.connWeight 0 0)| ≤
          1 * B_tan) ∧
    ((witnessStablePLRNN.step s)^[1] z₁' = 0 ∧
      (∃ C' > 0, ∃ r' ∈ Set.Ioo (0 : ℝ) 1, ∀ T : ℕ,
        ‖matProd (fun t ↦ witnessStablePLRNN.regionMatrix
          ((witnessStablePLRNN.step s)^[t] z₁')) T‖ ≤ C' * r' ^ T) ∧
      (∃ q_bar' ≥ 0, ∀ t : ℕ, ‖(witnessStablePLRNN.step s)^[t] z₁'‖ ≤ q_bar')) := by
  intro s z₀ z₁ z₁' L DL F
  have hfix : witnessStablePLRNN.step s z₀ = z₀ := PiLp.ext (Fin.forall_fin_two.mpr
    ⟨by rw [witnessStablePLRNN_step_apply]; norm_num [z₀],
      by rw [witnessStablePLRNN_step_apply]; norm_num [z₀]⟩)
  have hper : Function.minimalPeriod (witnessStablePLRNN.step s) z₀ = 1 :=
    minimalPeriod_eq_of_iterate_eq_of_injective _ one_pos hfix
      (fun i j _ ↦ Subsingleton.elim i j)
  have hoff : ∀ i : Fin 1, ∀ m : Fin 2, ((witnessStablePLRNN.step s)^[i.1] z₀) m ≠ 0 :=
    fun i m ↦ by fin_cases i; fin_cases m <;> norm_num [z₀]
  have hz₀_pos : ∀ m : Fin 2, 0 < z₀ m :=
    Fin.forall_fin_two.mpr ⟨by norm_num [z₀], by norm_num [z₀]⟩
  have hmat1 : matProd (fun i ↦ witnessStablePLRNN.regionMatrix
      ((witnessStablePLRNN.step s)^[i] z₀)) 1 =
      (3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [matProd_one, Function.iterate_zero, id_eq, PLRNN.regionMatrix_def, PLRNN.autoMatrix_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessStablePLRNN, PLRNN.activeDiag_def, PLRNN.activeIndicator_apply, hz₀_pos] <;>
      norm_num
  have hρ : spectralRadius ℂ (matProd (fun i ↦
      witnessStablePLRNN.regionMatrix ((witnessStablePLRNN.step s)^[i] z₀)) 1).toComplex < 1 := by
    rw [hmat1]
    have hmap : ((3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toComplex =
        ((3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofRealHom := by
      rw [Matrix.toComplex_real]; ext i j; rfl
    rw [hmap, ← Matrix.isSchurStable_iff_spectralRadius_lt_one,
      Matrix.isSchurStable_iff_exists_mulVec_norm_bound]
    refine ⟨1, zero_lt_one, 3 / 4, ⟨by norm_num, by norm_num⟩, fun k x ↦ ?_⟩
    rw [smul_pow, one_pow, Matrix.smul_mulVec, Matrix.one_mulVec]
    change ‖((3 / 4 : ℝ) ^ k) • WithLp.toLp 2 x‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) k), one_mul]
  have hz₁_nn : ∀ i : Fin 2, 0 ≤ z₁ i := Fin.forall_fin_two.mpr ⟨by norm_num [z₁], by norm_num [z₁]⟩
  have horb1 : ∀ t i, ((witnessStablePLRNN.step s)^[t] z₁) i = 4 + (3 / 4 : ℝ) ^ t * (-2) :=
    fun t i ↦ by
      have h := (witnessStablePLRNN_iterate_nonneg hz₁_nn t i).1
      have hzi : z₁ i - 4 = -2 := by fin_cases i <;> norm_num [z₁]
      simpa [s, hzi] using h
  have hoff_z₁ : ∀ t : ℕ, ∀ m : Fin 2, ((witnessStablePLRNN.step s)^[t] z₁) m ≠ 0 :=
    fun t m ↦ by
      have hle : (3 / 4 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith [horb1 t m]
  have hpow34 : Tendsto (fun t : ℕ ↦ (3 / 4 : ℝ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hbasin : Tendsto (fun t ↦ Metric.infDist ((witnessStablePLRNN.step s)^[t] z₁)
      (Set.range fun i : Fin 1 ↦ (witnessStablePLRNN.step s)^[i.1] z₀)) atTop (𝓝 0) :=
    witnessStablePLRNN_basin z₀ z₁ fun i ↦ by
      have hz₀i : z₀ i = 4 := by fin_cases i <;> rfl
      have h1 : Tendsto (fun t : ℕ ↦ 4 + (3 / 4 : ℝ) ^ t * (-2 : ℝ)) atTop (𝓝 4) := by
        simpa using (tendsto_const_nhds (x := (4 : ℝ))).add (hpow34.mul_const (-2 : ℝ))
      rw [hz₀i]
      exact h1.congr fun t ↦ (horb1 t i).symm
  have hz₁'_1 : (witnessStablePLRNN.step s)^[1] z₁' = 0 := PiLp.ext (Fin.forall_fin_two.mpr
    ⟨by rw [Function.iterate_one, witnessStablePLRNN_step_apply]; norm_num [z₁'],
      by rw [Function.iterate_one, witnessStablePLRNN_step_apply]; norm_num [z₁']⟩)
  have hstep2_nn : ∀ i : Fin 2, 0 ≤ ((witnessStablePLRNN.step s)^[2] z₁') i := fun i ↦ by
    have h2eq : (witnessStablePLRNN.step s)^[2] z₁' =
        witnessStablePLRNN.step s ((witnessStablePLRNN.step s)^[1] z₁') := rfl
    rw [h2eq, hz₁'_1, witnessStablePLRNN_step_apply]
    norm_num
  have hbasin' : Tendsto (fun t ↦ Metric.infDist ((witnessStablePLRNN.step s)^[t] z₁')
      (Set.range fun i : Fin 1 ↦ (witnessStablePLRNN.step s)^[i.1] z₀)) atTop (𝓝 0) :=
    witnessStablePLRNN_basin z₀ z₁' fun i ↦ by
      rw [← tendsto_add_atTop_iff_nat 2]
      have hz₀i : z₀ i = 4 := by fin_cases i <;> rfl
      have h2 : Tendsto (fun m : ℕ ↦ 4 + (3 / 4 : ℝ) ^ m *
          (((witnessStablePLRNN.step s)^[2] z₁') i - 4)) atTop (𝓝 4) := by
        simpa using (tendsto_const_nhds (x := (4 : ℝ))).add
          (hpow34.mul_const (((witnessStablePLRNN.step s)^[2] z₁') i - 4))
      rw [hz₀i]
      refine h2.congr fun m ↦ ?_
      change _ = ((witnessStablePLRNN.step s)^[m + 2] z₁') i
      rw [Function.iterate_add_apply]
      exact (witnessStablePLRNN_iterate_nonneg hstep2_nn m i).1.symm
  have hL : ∀ T, HasFDerivAt (L T) (DL T) ((witnessStablePLRNN.step s)^[T] z₁) := fun _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hDL : ∀ T : ℕ, ‖DL T‖ ≤ 1 := fun _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun v ↦ by simpa [DL, Real.norm_eq_abs, one_mul] using PiLp.norm_apply_le v 0
  have hDL_ne : DL 0 ≠ 0 := fun h ↦ by
    have := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ f z₀) h
    norm_num [DL, z₀] at this
  obtain ⟨hmain1, hmain2, _⟩ :=
    plrnn_cycle_jacobian_and_bptt_bounded.{0} witnessStablePLRNN s z₀ one_pos hper
      hoff hρ z₁ hbasin hoff_z₁
  have hloss := witnessStablePLRNN.cycle_bptt_and_loss_bounded 0 0 s z₀ one_pos hper
    hoff hρ z₁ hbasin hoff_z₁ L DL zero_le_one hL hDL
  obtain ⟨hreg1', hreg2', _⟩ :=
    plrnn_cycle_region_jacobian_and_bptt_bounded.{0} witnessStablePLRNN s z₀ one_pos
      hper hoff hρ z₁' hbasin'
  exact ⟨hper, hoff, hρ, hoff_z₁, hmain1, hmain2, ⟨hDL_ne, hloss⟩, hz₁'_1, hreg1', hreg2'⟩

end Theorem1Part3PLRNN

/-! ### Remark `rm-forcing`: Non-Autonomous Lifting Equivalence (lines 458--473) -/

section NonAutonomousForcing

/-- **Remark 2**: A non-autonomous discrete-time system `F : E → ℕ → E`
lifted to `(liftNonAut F)` has state-component trajectory `(seqOrbit (fun t z ↦ F z t) z₁ T)`
with Fréchet derivative `clmProd J T`. Whenever `J` converges asymptotically to a `k`-periodic
contracting sequence `J_per`, both the lifted state Jacobian `fderiv ℝ (fun z ↦ ((liftNonAut
F)^[T] (z, 0)).1) z₁` vanishes exponentially and `bpttTangent Dθ J T` remains bounded. -/
theorem liftNonAut_cycle_jacobian_and_bptt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι)
    (J J_per : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (z₁ : EuclideanSpace ℝ ι) {k : ℕ} (hk : 0 < k) (hper : ∀ n, J_per (n + k) = J_per n)
    (hρ : spectralRadius ℂ ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (clmProd J_per k)).toComplex < 1)
    (hF : ∀ t : ℕ, HasFDerivAt (fun z ↦ F z t) (J t) ((liftNonAut F)^[t] (z₁, 0)).1)
    (htend : Tendsto (fun t ↦ ‖J t - J_per t‖) atTop (𝓝 0)) :
    (∀ T : ℕ, ((liftNonAut F)^[T] (z₁, 0)).1 = seqOrbit (fun t z ↦ F z t) z₁ T ∧
      HasFDerivAt (fun z ↦ ((liftNonAut F)^[T] (z, 0)).1) (clmProd J T) z₁) ∧
    (∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ T : ℕ,
      ‖fderiv ℝ (fun z ↦ ((liftNonAut F)^[T] (z, 0)).1) z₁‖ ≤ C * r ^ T) ∧
    (∀ {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
      (Dθ : ℕ → Θ →L[ℝ] EuclideanSpace ℝ ι) (DL : ℕ → EuclideanSpace ℝ ι →L[ℝ] ℝ)
      {ξ C_L : ℝ}, 0 ≤ ξ → 0 ≤ C_L → (∀ t, ‖Dθ t‖ ≤ ξ) → (∀ T, ‖DL T‖ ≤ C_L) →
      ∃ B_tan ≥ 0, ∀ T : ℕ,
        ‖bpttTangent Dθ J T‖ ≤ B_tan ∧ ‖(DL T).comp (bpttTangent Dθ J T)‖ ≤ C_L * B_tan) := by
  have horb : ∀ z T, ((liftNonAut F)^[T] (z, 0)).1 = seqOrbit (fun t w ↦ F w t) z T := by
    intro z T
    rw [liftNonAut_iterate, ← seqOrbit_eq_nonAutOrbit]
  have hfd : ∀ T : ℕ, HasFDerivAt (fun z ↦ ((liftNonAut F)^[T] (z, 0)).1) (clmProd J T) z₁ := by
    intro T
    have hfun : (fun z ↦ ((liftNonAut F)^[T] (z, 0)).1) =
        fun z ↦ seqOrbit (fun t w ↦ F w t) z T := by
      funext z
      exact horb z T
    rw [hfun]
    refine hasFDerivAt_seqOrbit (fun t w ↦ F w t) J z₁ T fun t _ ↦ ?_
    simpa only [horb z₁ t] using hF t
  obtain ⟨C₀, hC₀, η₀, hη₀, hpow_mat⟩ := norm_pow_le_of_spectralRadius_lt_one hρ
  have hpow : ∀ m : ℕ, ‖(clmProd J_per k) ^ m‖ ≤ C₀ * η₀ ^ m := fun m ↦ by
    have hA : Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (clmProd J_per k)) = clmProd J_per k :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply _
    rw [← hA, ← map_pow, Matrix.l2_opNorm_toEuclideanCLM]
    exact hpow_mat m
  obtain ⟨C, hC, r, hr, hsub⟩ :=
    norm_clmSubProd_le_of_tendsto J J_per hk hper hC₀ hη₀ hpow htend
  refine ⟨fun T ↦ ⟨horb z₁ T, hfd T⟩, ⟨C, hC, r, hr, fun T ↦ ?_⟩,
    fun {Θ} _ _ Dθ DL {ξ C_L} hξ hCL hDθ hDL ↦
      bpttTangent_bounded_of_tendsto_periodic Dθ J J_per DL hk hper hC₀ hη₀ hξ hCL
        hpow htend hDθ hDL⟩
  rw [(hfd T).fderiv, ← clmSubProd_zero]
  simpa only [Nat.sub_zero] using hsub 0 T (Nat.zero_le T)

end NonAutonomousForcing

/-! ### Theorem 3: Subexponential Bounds for Quasi-Periodic Attractors -/

section Theorem3QuasiPeriodic

/-- **Theorem 3 (operator cocycle level, `neurips_2022.tex` lines 576--588, 1841--1905)**:
if `HasTopLyapunovExpCLM J 0`, then for every `ε ∈ Set.Ioo 0 1`, there exists `T₀ > 1` such that
`(1 - ε) ^ (T - 1) < ‖clmProd J (T - 1)‖ < (1 + ε) ^ (T - 1)` for all `T ≥ T₀`. -/
theorem quasiPeriodic_clmProd_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : ℕ → E →L[ℝ] E) (hlyap : HasTopLyapunovExpCLM J 0) :
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ T₀ : ℕ, 1 < T₀ ∧ ∀ T ≥ T₀,
      (1 - ε) ^ (T - 1) < ‖clmProd J (T - 1)‖ ∧ ‖clmProd J (T - 1)‖ < (1 + ε) ^ (T - 1) := by
  rw [hasTopLyapunovExpCLM_iff] at hlyap
  intro ε hε
  have h1m : 0 < 1 - ε := sub_pos.mpr hε.2
  have h1m_lt : 1 - ε < 1 := sub_lt_self 1 hε.1
  have h1p : 1 < 1 + ε := lt_add_of_pos_right 1 hε.1
  have hlog_neg : Real.log (1 - ε) < 0 := Real.log_neg h1m h1m_lt
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos h1p
  let δ : ℝ := min (-Real.log (1 - ε)) (Real.log (1 + ε)) / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    exact half_pos (lt_min (neg_pos.mpr hlog_neg) hlog_pos)
  have hδ_left : Real.log (1 - ε) < -δ := by
    dsimp only [δ]
    have h1 : min (-Real.log (1 - ε)) (Real.log (1 + ε)) ≤ -Real.log (1 - ε) := min_le_left _ _
    linarith [neg_pos.mpr hlog_neg]
  have hδ_right : δ < Real.log (1 + ε) := by
    dsimp only [δ]
    have h1 : min (-Real.log (1 - ε)) (Real.log (1 + ε)) ≤ Real.log (1 + ε) := min_le_right _ _
    linarith
  obtain ⟨N₁, hN₁⟩ := hlyap.1.exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := (hlyap.2.eventually (Metric.ball_mem_nhds 0 hδ_pos)).exists_forall_of_atTop
  let N₀ : ℕ := max (max N₁ N₂) 1
  refine ⟨N₀ + 1, by dsimp only [N₀]; omega, fun T hT ↦ ?_⟩
  let n : ℕ := T - 1
  have hn_ge1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ 1).trans (by omega))
  have hn_ge2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ 1).trans (by omega))
  have hn_pos : 0 < n := (le_max_right (max N₁ N₂) 1).trans (by omega)
  have hnorm_pos : 0 < ‖clmProd J n‖ := hN₁ n hn_ge1
  have hball : |Real.log ‖clmProd J n‖ / (n : ℝ)| < δ := by
    have h := hN₂ n hn_ge2
    rwa [Real.dist_eq, sub_zero] at h
  have hbounds := abs_lt.mp hball
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hlow_div : Real.log (1 - ε) < Real.log ‖clmProd J n‖ / (n : ℝ) :=
    hδ_left.trans hbounds.1
  have hupp_div : Real.log ‖clmProd J n‖ / (n : ℝ) < Real.log (1 + ε) :=
    hbounds.2.trans hδ_right
  have hlow_log : Real.log ((1 - ε) ^ n) < Real.log ‖clmProd J n‖ := by
    rw [Real.log_pow, mul_comm (n : ℝ) (Real.log (1 - ε))]
    exact (lt_div_iff₀ hn_real).mp hlow_div
  have hupp_log : Real.log ‖clmProd J n‖ < Real.log ((1 + ε) ^ n) := by
    rw [Real.log_pow, mul_comm (n : ℝ) (Real.log (1 + ε))]
    exact (div_lt_iff₀ hn_real).mp hupp_div
  refine ⟨?_, ?_⟩
  · simpa only [Real.exp_log (pow_pos h1m n), Real.exp_log hnorm_pos] using
      Real.exp_lt_exp.mpr hlow_log
  · simpa only [Real.exp_log hnorm_pos, Real.exp_log (pow_pos (by linarith : 0 < 1 + ε) n)] using
      Real.exp_lt_exp.mpr hupp_log

/-- **Theorem 3 (matrix product level)**: if `HasTopLyapunovExp J 0`, then for every
`ε ∈ Set.Ioo 0 1`, eventually `(1 - ε) ^ (T - 1) < ‖matProd J (T - 1)‖ < (1 + ε) ^ (T - 1)`. -/
theorem quasiPeriodic_matProd_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) (hlyap : HasTopLyapunovExp J 0) :
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ T₀ : ℕ, 1 < T₀ ∧ ∀ T ≥ T₀,
      (1 - ε) ^ (T - 1) < ‖matProd J (T - 1)‖ ∧ ‖matProd J (T - 1)‖ < (1 + ε) ^ (T - 1) := by
  have hclm := hasTopLyapunovExp_iff_clm.mp hlyap
  intro ε hε
  obtain ⟨T₀, hT₀, hbounds⟩ :=
    quasiPeriodic_clmProd_bounds (fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J k)) hclm ε hε
  refine ⟨T₀, hT₀, fun T hT ↦ ?_⟩
  simpa only [← Matrix.l2_opNorm_toEuclideanCLM, toEuclideanCLM_matProd] using hbounds T hT

/-- **Theorem 3 (differentiable orbit & `RNN.step` level)**: for any differentiable orbit `f^[·]
z₁` (in particular any `r : RNN N M` with differentiable activation) having top Lyapunov
exponent `0`, `(1 - ε) ^ (T - 1) < ‖fderiv ℝ (f^[T - 1]) z₁‖ < (1 + ε) ^ (T - 1)` for all
sufficiently large `T`. -/
theorem quasiPeriodic_iterate_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (z₁ : E) (hdiff : ∀ k : ℕ, DifferentiableAt ℝ f (f^[k] z₁))
    (hlyap : HasTopLyapunovExpCLM (fun k ↦ fderiv ℝ f (f^[k] z₁)) 0) :
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ T₀ : ℕ, 1 < T₀ ∧ ∀ T ≥ T₀,
      (1 - ε) ^ (T - 1) < ‖fderiv ℝ (f^[T - 1]) z₁‖ ∧
      ‖fderiv ℝ (f^[T - 1]) z₁‖ < (1 + ε) ^ (T - 1) := by
  intro ε hε
  obtain ⟨T₀, hT₀, hbounds⟩ := quasiPeriodic_clmProd_bounds _ hlyap ε hε
  refine ⟨T₀, hT₀, fun T hT ↦ ?_⟩
  rw [fderiv_iterate_eq_clmProd f z₁ (T - 1) fun k _ ↦ hdiff k]
  exact hbounds T hT

/-- **Theorem 3 (lines 576--588) on `RNN N M`**: along any differentiable
orbit of `r : RNN N M` whose Jacobian sequence has top Lyapunov exponent `0`, for every
`ε ∈ Set.Ioo 0 1` there exists `T₀ > 1` such that `(1 - ε) ^ (T - 1) < ‖fderiv ℝ ((r.step s)^[T -
1]) z₁‖ < (1 + ε) ^ (T - 1)` for all `T ≥ T₀`. -/
theorem rnn_quasiPeriodic_iterate_bounds {N M : ℕ} (r : RNN N M) (s : Fin N → ℝ)
    (z₁ : EuclideanSpace ℝ r.stateIndex)
    (hdiff : ∀ k : ℕ, DifferentiableAt ℝ (r.step s) ((r.step s)^[k] z₁))
    (hlyap : HasTopLyapunovExpCLM
      (fun k ↦ fderiv ℝ (r.step s) ((r.step s)^[k] z₁)) 0) :
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ T₀ : ℕ, 1 < T₀ ∧ ∀ T ≥ T₀,
      (1 - ε) ^ (T - 1) < ‖fderiv ℝ ((r.step s)^[T - 1]) z₁‖ ∧
      ‖fderiv ℝ ((r.step s)^[T - 1]) z₁‖ < (1 + ε) ^ (T - 1) :=
  quasiPeriodic_iterate_bounds (r.step s) z₁ hdiff hlyap

/-- **Theorem 3 (ergodic $\mu$-a.e. cocycle level)**: for an ergodic `T`-invariant probability
measure `μ` and invertible Jacobian cocycle `A` with `L¹(μ)` log-norms whose top Lyapunov
exponent (`subadditiveConstant (logOperatorCocycle T A) μ`) is `0`, for `μ`-almost every `ω` and
every `ε ∈ Set.Ioo 0 1`, `(1 - ε) ^ (T - 1) < ‖operatorCocycle T A (T - 1) ω‖ < (1 + ε) ^ (T - 1)`
for all sufficiently large `T`. -/
theorem quasiPeriodic_ergodic_ae_bounds {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {T : Ω → Ω} (hT : Ergodic T μ) {A : Ω → E ≃L[ℝ] E}
    (hA : AEStronglyMeasurable (fun ω ↦ (A ω : E →L[ℝ] E)) μ)
    (hint_A : Integrable (fun ω ↦ Real.log ‖(A ω : E →L[ℝ] E)‖) μ)
    (hint_symm : Integrable (fun ω ↦ Real.log ‖((A ω).symm : E →L[ℝ] E)‖) μ)
    (hzero : subadditiveConstant (logOperatorCocycle T A) μ = 0) :
    ∀ᵐ ω ∂μ, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ T₀ : ℕ, 1 < T₀ ∧ ∀ t ≥ T₀,
      (1 - ε) ^ (t - 1) < ‖operatorCocycle T A (t - 1) ω‖ ∧
      ‖operatorCocycle T A (t - 1) ω‖ < (1 + ε) ^ (t - 1) := by
  have hae := ergodic_ae_hasTopLyapunovExpCLM hT hA hint_A hint_symm
  rw [hzero] at hae
  filter_upwards [hae] with ω hω ε hε
  obtain ⟨T₀, hT₀, hbounds⟩ :=
    quasiPeriodic_clmProd_bounds (fun k ↦ (A (T^[k] ω) : E →L[ℝ] E)) hω ε hε
  refine ⟨T₀, hT₀, fun t ht ↦ ?_⟩
  simpa only [clmProd_eq_operatorCocycle] using hbounds t ht

end Theorem3QuasiPeriodic

end Papers.arxiv_2110_07238
