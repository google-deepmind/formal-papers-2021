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

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2110_07238.PeriodicProductDecay

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Stable Cycles, Vanishing Jacobians, and Bounded BPTT Gradients

This module formalizes cyclic subsequence convergence, Theorem 1(i)--(ii),
and Remark 1 from Section 3.2 and Appendix A.2.1 of Mikhaeil, Monfared, and
Durstewitz (`arXiv:2110.07238v3`) under standard Lean axioms:

- **Cyclic subsequence convergence (`neurips_2022.tex` lines 1629--1651)**:
  `cyclic_orbit_tendsto_phase` and `cyclic_subsequence_convergence`, proving that every orbit in
  the basin of attraction of a continuous minimal-period `k`-cycle locks onto a phase offset `r`
  so `f^[m * k + s] z₁ → f^[(s + r) % k] z₀`.
- **Theorem 1(i) and Remark 1**:
  `general_map_cycle_jacobian_decay`, together with explicit specializations
  `standardRNN_cycle_jacobian_decay`, `gru_cycle_jacobian_decay`, `lstm_cycle_jacobian_decay`,
  and the unified wrapper `rnn_cycle_jacobian_decay`.
- **Theorem 1(ii)**:
  `bpttTangent_periodic_block_sum_bound` (reproducing the block geometric-series sum from lines
  1598--1625), `bpttTangent_bounded_of_tendsto_periodic`, `bpttTangent_cycle_bounded`,
  `smooth_cycle_bptt_and_loss_bounded`, and concrete trajectory/step-loss gradient boundedness
  for `StandardRNN`, `GRUCell`, and `NeuralNetwork.LstmCell`
  (`StandardRNN.cycle_bptt_and_loss_bounded`, `GRUCell.cycle_bptt_and_loss_bounded`, and
  `lstm_cycle_bptt_and_loss_bounded`) with orbit bounds derived internally.

## Main declarations

- `Papers.arxiv_2110_07238.cyclic_orbit_tendsto_phase`,
  `Papers.arxiv_2110_07238.cyclic_subsequence_convergence`:
  phase-locking and subsequence convergence on basins of stable `k`-cycles.
- `Papers.arxiv_2110_07238.general_map_cycle_jacobian_decay`,
  `Papers.arxiv_2110_07238.standardRNN_cycle_jacobian_decay`,
  `Papers.arxiv_2110_07238.gru_cycle_jacobian_decay`,
  `Papers.arxiv_2110_07238.lstm_cycle_jacobian_decay`,
  `Papers.arxiv_2110_07238.rnn_cycle_jacobian_decay`:
  Theorem 1(i) and Remark 1 exponential Jacobian vanishing.
- `Papers.arxiv_2110_07238.bpttTangent_periodic_block_sum_bound`,
  `Papers.arxiv_2110_07238.bpttTangent_bounded_of_tendsto_periodic`,
  `Papers.arxiv_2110_07238.bpttTangent_cycle_bounded`,
  `Papers.arxiv_2110_07238.smooth_cycle_bptt_and_loss_bounded`,
  `Papers.arxiv_2110_07238.StandardRNN.cycle_bptt_and_loss_bounded`,
  `Papers.arxiv_2110_07238.GRUCell.cycle_bptt_and_loss_bounded`,
  `Papers.arxiv_2110_07238.lstm_cycle_bptt_and_loss_bounded`:
  Theorem 1(ii) uniform BPTT tangent and step-loss gradient bounds.

## Source correspondence

- `neurips_2022.tex` Section 3.2 Theorem 1 (lines 379--387, 392--448) and
  Remark 1 (lines 452--456).
- `neurips_2022.tex` Appendix A.2.1 (lines 1426--1651).

## Formalization notes

Theorem 1(i) and (iii) for `PLRNN` require the cycle to avoid switching hyperplanes `{z_m = 0}`;
see `Papers/arxiv_2110_07238/README.md` and `ErrataCycleHyperplane.lean`.
-/

public section

namespace Papers.arxiv_2110_07238

open Filter Matrix MeasureTheory Metric Topology
open scoped Matrix.Norms.L2Operator

/-! ### Cyclic Subsequence Convergence Lemma (Appendix A.2.1, lines 1629--1651) -/

section CyclicSubsequenceConvergence

/-- A `k`-periodic point (`k > 0`) whose first `k` iterates `i ↦ f^[i] z` are pairwise distinct
has minimal period `k`. -/
theorem minimalPeriod_eq_of_iterate_eq_of_injective {α : Type*} (f : α → α) {z : α}
    {k : ℕ} (hk : 0 < k) (hfk : f^[k] z = z)
    (hinj : Function.Injective fun i : Fin k ↦ f^[i.1] z) :
    Function.minimalPeriod f z = k := by
  have hm_le : Function.minimalPeriod f z ≤ k := Function.IsPeriodicPt.minimalPeriod_le hk hfk
  have hm_pos : 0 < Function.minimalPeriod f z := Function.IsPeriodicPt.minimalPeriod_pos hk hfk
  by_contra hne
  have hm_lt : Function.minimalPeriod f z < k := lt_of_le_of_ne hm_le hne
  have heq : f^[Function.minimalPeriod f z] z = f^[0] z := by
    simp [Function.iterate_minimalPeriod (f := f) (x := z)]
  have hfin : (⟨Function.minimalPeriod f z, hm_lt⟩ : Fin k) = ⟨0, hk⟩ := hinj heq
  exact hm_pos.ne' (congrArg Fin.val hfin)

/-- Uniform phase-tracking lemma along the basin of attraction of a `k`-cycle: if `f` is
continuous at every cycle point `f^[i] z₀` and `infDist (f^[t] z₁) Γ_k → 0`, then there exists
a phase offset `r : Fin k` such that `dist (f^[t] z₁) (f^[(t + r) % k] z₀) → 0`. -/
theorem cyclic_orbit_tendsto_phase {E : Type*} [MetricSpace E] (f : E → E) (z₀ : E) {k : ℕ}
    (hk : 0 < k) (hper : Function.minimalPeriod f z₀ = k)
    (hcont : ∀ i : Fin k, ContinuousAt f (f^[i.1] z₀)) (z₁ : E)
    (hbasin : Tendsto (fun t ↦ Metric.infDist (f^[t] z₁)
      (Set.range fun i : Fin k ↦ f^[i.1] z₀)) atTop (𝓝 0)) :
    ∃ r : Fin k, Tendsto (fun t ↦ dist (f^[t] z₁) (f^[(t + r.1) % k] z₀)) atTop (𝓝 0) := by
  classical
  let c : Fin k → E := fun i ↦ f^[i.1] z₀
  let Γ : Set E := Set.range c
  have hΓ : Γ.Nonempty := ⟨c ⟨0, hk⟩, ⟨⟨0, hk⟩, rfl⟩⟩
  have hfk : f^[k] z₀ = z₀ := by
    simpa [hper] using Function.iterate_minimalPeriod (f := f) (x := z₀)
  have hinj : Function.Injective c := fun i j hij ↦ by
    have h1 := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := z₀)
      (hper ▸ i.2) (hper ▸ j.2) hij
    exact Fin.ext h1
  have hc_succ : ∀ i : Fin k, f (c i) = c ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩ := fun i ↦ by
    dsimp only [c]
    rw [← Function.iterate_succ_apply' f i.1 z₀]
    exact (Function.IsPeriodicPt.iterate_mod_apply hfk (i.1 + 1)).symm
  have hsep : ∃ δ > 0, ∀ i j : Fin k, i ≠ j → 2 * δ < dist (c i) (c j) := by
    let P : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    by_cases hP : P.Nonempty
    · let dmin : ℝ := P.inf' hP fun p ↦ dist (c p.1) (c p.2)
      have hdmin_pos : 0 < dmin := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        exact dist_pos.mpr fun h ↦ (Finset.mem_filter.mp hp).2 (hinj h)
      refine ⟨dmin / 3, by positivity, fun i j hij ↦ ?_⟩
      have hle : dmin ≤ dist (c i) (c j) :=
        Finset.inf'_le (f := fun p : Fin k × Fin k ↦ dist (c p.1) (c p.2))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
      linarith
    · refine ⟨1, zero_lt_one, fun i j hij ↦ ?_⟩
      exfalso
      exact hP ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := hsep
  have hη_each : ∀ i : Fin k, ∃ ηi > 0, ∀ y : E, dist y (c i) < ηi → dist (f y) (f (c i)) < δ :=
    fun i ↦ Metric.continuousAt_iff.mp (hcont i) δ hδ_pos
  let ηf : Fin k → ℝ := fun i ↦ Classical.choose (hη_each i)
  have hηf_pos : ∀ i : Fin k, 0 < ηf i := fun i ↦ (Classical.choose_spec (hη_each i)).1
  have hηf_spec : ∀ i : Fin k, ∀ y : E, dist y (c i) < ηf i → dist (f y) (f (c i)) < δ :=
    fun i ↦ (Classical.choose_spec (hη_each i)).2
  let η : ℝ :=
    min (δ / 2) ((Finset.univ : Finset (Fin k)).inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ ηf)
  have hη_pos : 0 < η := lt_min (by positivity) ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hηf_pos i)
  have hη_lt_δ : η < δ := (min_le_left _ _).trans_lt (by linarith)
  have hη_cont : ∀ i : Fin k, ∀ y : E, dist y (c i) < η → dist (f y) (f (c i)) < δ :=
    fun i y hy ↦ hηf_spec i y
      (hy.trans_le ((min_le_right _ _).trans (Finset.inf'_le ηf (Finset.mem_univ i))))
  obtain ⟨T₀, hT₀⟩ := (hbasin.eventually (Iio_mem_nhds hη_pos)).exists_forall_of_atTop
  obtain ⟨r₀, hr₀_mem, hr₀⟩ := (Metric.infDist_lt_iff hΓ).mp (hT₀ T₀ le_rfl)
  rcases hr₀_mem with ⟨r₀, rfl⟩
  have htrack : ∀ d : ℕ,
      dist (f^[T₀ + d] z₁) (c ⟨(r₀.1 + d) % k, Nat.mod_lt _ hk⟩) < η := by
    intro d
    induction d with
    | zero =>
      simpa only [add_zero, Nat.mod_eq_of_lt r₀.2, Fin.eta] using hr₀
    | succ d ih =>
      let i : Fin k := ⟨(r₀.1 + d) % k, Nat.mod_lt _ hk⟩
      let i' : Fin k := ⟨(r₀.1 + (d + 1)) % k, Nat.mod_lt _ hk⟩
      have hi'_eq : c i' = f (c i) := by
        rw [hc_succ i]
        congr 1
        ext
        dsimp only [i, i']
        rw [Nat.mod_add_mod, add_assoc]
      have hstep_dist : dist (f^[T₀ + (d + 1)] z₁) (c i') < δ := by
        rw [← add_assoc, Function.iterate_succ_apply', hi'_eq]
        exact hη_cont i (f^[T₀ + d] z₁) ih
      obtain ⟨y, hy_mem, hy_dist⟩ :=
        (Metric.infDist_lt_iff hΓ).mp (hT₀ (T₀ + (d + 1)) (by omega))
      rcases hy_mem with ⟨j, rfl⟩
      have hij : dist (c i') (c j) < 2 * δ :=
        (dist_triangle_left (c i') (c j) (f^[T₀ + (d + 1)] z₁)).trans_lt (by linarith)
      have heq : i' = j := by
        by_contra hne
        exact (hδ i' j hne).not_ge hij.le
      change dist (f^[T₀ + (d + 1)] z₁) (c i') < η
      rw [heq]
      exact hy_dist
  let r : Fin k := ⟨(r₀.1 + (k - T₀ % k)) % k, Nat.mod_lt _ hk⟩
  have hr_phase : ∀ t ≥ T₀, (t + r.1) % k = (r₀.1 + (t - T₀)) % k := fun t ht ↦ by
    have hdiv := Nat.div_add_mod T₀ k
    have hmod_lt : T₀ % k < k := Nat.mod_lt T₀ hk
    have hsum : T₀ + (k - T₀ % k) = (T₀ / k + 1) * k := by
      rw [Nat.add_mul, one_mul, mul_comm (T₀ / k) k]
      omega
    calc (t + r.1) % k
        = (t + (r₀.1 + (k - T₀ % k))) % k := by dsimp only [r]; simp [Nat.add_mod]
      _ = ((r₀.1 + (t - T₀)) + (T₀ / k + 1) * k) % k := by congr 1; omega
      _ = (r₀.1 + (t - T₀)) % k := Nat.add_mul_mod_self_right _ _ _
  refine ⟨r, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  let ε' : ℝ := min ε δ
  have hε'_pos : 0 < ε' := lt_min hε hδ_pos
  obtain ⟨T₁, hT₁⟩ := (hbasin.eventually (Iio_mem_nhds hε'_pos)).exists_forall_of_atTop
  refine ⟨max T₀ T₁, fun t ht ↦ ?_⟩
  have ht0 : T₀ ≤ t := (le_max_left _ _).trans ht
  have ht1 : T₁ ≤ t := (le_max_right _ _).trans ht
  have htr : dist (f^[t] z₁) (c ⟨(t + r.1) % k, Nat.mod_lt _ hk⟩) < δ := by
    have h1 := htrack (t - T₀)
    rw [Nat.add_sub_cancel' ht0] at h1
    have hfin : (⟨(r₀.1 + (t - T₀)) % k, Nat.mod_lt _ hk⟩ : Fin k) =
        ⟨(t + r.1) % k, Nat.mod_lt _ hk⟩ := Fin.ext (hr_phase t ht0).symm
    rw [hfin] at h1
    exact h1.trans hη_lt_δ
  obtain ⟨y, hy_mem, hy_dist⟩ := (Metric.infDist_lt_iff hΓ).mp (hT₁ t ht1)
  rcases hy_mem with ⟨j, rfl⟩
  have hij : dist (c j) (c ⟨(t + r.1) % k, Nat.mod_lt _ hk⟩) < 2 * δ :=
    (dist_triangle_left (c j) (c ⟨(t + r.1) % k, Nat.mod_lt _ hk⟩) (f^[t] z₁)).trans_lt
      (by linarith [min_le_right ε δ])
  have heq : j = ⟨(t + r.1) % k, Nat.mod_lt _ hk⟩ := by
    by_contra hne
    exact (hδ j _ hne).not_ge hij.le
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg]
  change dist (f^[t] z₁) (c ⟨(t + r.1) % k, Nat.mod_lt _ hk⟩) < ε
  rw [← heq]
  exact hy_dist.trans_le (min_le_left _ _)

/-- Cyclic subsequence convergence lemma (`neurips_2022.tex` lines 1629--1651): every orbit in
the basin of attraction of a continuous minimal-period `k`-cycle has a phase offset `r : Fin k`
such that each subsequence `m ↦ f^[m * k + s] z₁` converges to `f^[(s + r.1) % k] z₀`. -/
theorem cyclic_subsequence_convergence {E : Type*} [MetricSpace E] (f : E → E) (z₀ : E) {k : ℕ}
    (hk : 0 < k) (hper : Function.minimalPeriod f z₀ = k)
    (hcont : ∀ i : Fin k, ContinuousAt f (f^[i.1] z₀)) (z₁ : E)
    (hbasin : Tendsto (fun t ↦ Metric.infDist (f^[t] z₁)
      (Set.range fun i : Fin k ↦ f^[i.1] z₀)) atTop (𝓝 0)) :
    ∃ r : Fin k, ∀ s : ℕ,
      Tendsto (fun m : ℕ ↦ f^[m * k + s] z₁) atTop (𝓝 (f^[(s + r.1) % k] z₀)) := by
  obtain ⟨r, hr⟩ := cyclic_orbit_tendsto_phase f z₀ hk hper hcont z₁ hbasin
  refine ⟨r, fun s ↦ ?_⟩
  have hsub : Tendsto (fun m : ℕ ↦ m * k + s) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by
      have hmk : m ≤ m * k := Nat.le_mul_of_pos_right m hk
      omega⟩
  have hdist :
      Tendsto (fun m : ℕ ↦ dist (f^[m * k + s] z₁) (f^[(s + r.1) % k] z₀)) atTop (𝓝 0) :=
    (hr.comp hsub).congr fun m ↦ by
      rw [Function.comp_apply, show (m * k + s + r.1) % k = (s + r.1) % k by
        rw [add_assoc, mul_comm m k, Nat.mul_add_mod]]
  exact tendsto_iff_dist_tendsto_zero.mpr hdist

end CyclicSubsequenceConvergence

/-! ### Theorem 1(i) & Remark `rm-genmaps`: Vanishing State Jacobians Along Stable Cycles -/

section Theorem1Part1

/-- If `φ : E → F` is locally Lipschitz at `z` with constant `C₀ ≥ 0`, then `‖fderiv ℝ φ z‖ ≤ C₀`
(regardless of whether `φ` is differentiable at `z`). -/
lemma norm_fderiv_le_of_eventually_lip {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E → F) (z : E) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hlip : ∀ᶠ x in 𝓝 z, ‖φ x - φ z‖ ≤ C₀ * ‖x - z‖) :
    ‖fderiv ℝ φ z‖ ≤ C₀ := by
  rcases Classical.em (DifferentiableAt ℝ φ z) with hdiff | hdiff
  · refine ContinuousLinearMap.opNorm_le_bound _ hC₀ fun v ↦ ?_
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
    have htend_z : Tendsto (fun t : ℝ ↦ z + t • v) (𝓝[>] 0) (𝓝 z) := by
      simpa using (hline.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t⁻¹ • (φ (z + t • v) - φ z)‖ ≤ C₀ * ‖v‖ := by
      filter_upwards [self_mem_nhdsWithin, htend_z.eventually hlip] with t (ht : 0 < t) hlip_t
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
      have htv : ‖(z + t • v) - z‖ = t * ‖v‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      rw [htv] at hlip_t
      calc t⁻¹ * ‖φ (z + t • v) - φ z‖ ≤ t⁻¹ * (C₀ * (t * ‖v‖)) :=
            mul_le_mul_of_nonneg_left hlip_t (inv_nonneg.mpr ht.le)
        _ = C₀ * ‖v‖ := by field_simp [ht.ne']
    exact le_of_tendsto hslope hev
  · rw [fderiv_zero_of_not_differentiableAt hdiff, norm_zero]
    exact hC₀

/-- Cyclic phase-rotation invariance of period-`k` exponential power bounds. -/
lemma clmProd_cyclic_pow_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J₀ : ℕ → E →L[ℝ] E) {k : ℕ} (hper : ∀ n, J₀ (n + k) = J₀ n)
    {C₀ η₀ : ℝ} (hC₀ : 0 < C₀) (hη₀ : η₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hpow : ∀ m : ℕ, ‖(clmProd J₀ k) ^ m‖ ≤ C₀ * η₀ ^ m) (r : Fin k) :
    ∃ C₁ > 0, ∀ m : ℕ, ‖(clmProd (fun t ↦ J₀ ((t + r.1) % k)) k) ^ m‖ ≤ C₁ * η₀ ^ m := by
  let J_rot : ℕ → E →L[ℝ] E := fun t ↦ J₀ ((t + r.1) % k)
  have hJ_rot_eq : ∀ t : ℕ, J_rot t = J₀ (t + r.1) := fun t ↦ by
    dsimp only [J_rot]
    have hdiv := Nat.div_add_mod (t + r.1) k
    have h := periodic_add_mul J₀ hper ((t + r.1) % k) ((t + r.1) / k)
    rw [show (t + r.1) % k + (t + r.1) / k * k = t + r.1 by rw [mul_comm]; omega] at h
    exact h.symm
  have hrot_per : ∀ n, J_rot (n + k) = J_rot n := fun n ↦ by
    dsimp only [J_rot]
    rw [show n + k + r.1 = (n + r.1) + 1 * k by ring, Nat.add_mul_mod_self_right]
  have h_eq : ∀ m : ℕ, (clmProd J_rot k) ^ m = clmSubProd J₀ r.1 (r.1 + m * k) := fun m ↦ by
    rw [← clmSubProd_mul_period_eq_pow J_rot hrot_per 0 m, zero_mul, zero_add]
    rw [clmSubProd_def, clmSubProd_def, Nat.sub_zero, Nat.add_sub_cancel_left]
    congr 1
    funext t
    rw [zero_add, hJ_rot_eq t, add_comm r.1 t]
  have hK : 0 < ‖clmProd J₀ r.1‖ + 1 := by positivity
  let C₁ : ℝ := max 1 ((‖clmProd J₀ r.1‖ + 1) * C₀ * η₀⁻¹ * ‖clmSubProd J₀ r.1 k‖ + 1)
  refine ⟨C₁, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun m ↦ ?_⟩
  rw [h_eq m]
  cases m with
  | zero =>
    simp only [Nat.zero_mul, add_zero, clmSubProd_self, pow_zero, mul_one]
    exact ContinuousLinearMap.norm_id_le.trans (le_max_left _ _)
  | succ m =>
    have hle₁ : r.1 ≤ k := r.2.le
    have hle₂ : k ≤ (m + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos m)
    have hle₃ : (m + 1) * k ≤ r.1 + (m + 1) * k := Nat.le_add_left _ _
    have hcomp : clmSubProd J₀ r.1 (r.1 + (m + 1) * k) =
        (clmSubProd J₀ ((m + 1) * k) (r.1 + (m + 1) * k)).comp
          ((clmSubProd J₀ k ((m + 1) * k)).comp (clmSubProd J₀ r.1 k)) := by
      rw [clmSubProd_comp J₀ hle₁ (hle₂.trans hle₃), clmSubProd_comp J₀ hle₂ hle₃,
        ContinuousLinearMap.comp_assoc]
    have hleft_eq : clmSubProd J₀ ((m + 1) * k) (r.1 + (m + 1) * k) = clmProd J₀ r.1 := by
      simpa only [zero_add] using
        (clmSubProd_add_mul J₀ hper 0 r.1 (m + 1)).trans (clmSubProd_zero J₀ r.1)
    have hmid_eq : clmSubProd J₀ k ((m + 1) * k) = (clmProd J₀ k) ^ m := by
      rw [show (m + 1) * k = 1 * k + m * k by ring]
      simpa only [one_mul] using clmSubProd_mul_period_eq_pow J₀ hper 1 m
    have hnorm : ‖clmSubProd J₀ r.1 (r.1 + (m + 1) * k)‖ ≤
        ‖clmProd J₀ r.1‖ * (C₀ * η₀ ^ m * ‖clmSubProd J₀ r.1 k‖) := by
      rw [hcomp, hleft_eq, hmid_eq]
      exact ((clmProd J₀ r.1).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left
          (((clmProd J₀ k ^ m).opNorm_comp_le _).trans
            (mul_le_mul_of_nonneg_right (hpow m) (norm_nonneg _)))
          (norm_nonneg _))
    have hpow_eq : η₀ ^ (m + 1) = η₀ * η₀ ^ m := pow_succ' η₀ m
    have hC₁_ge : ((‖clmProd J₀ r.1‖ + 1) * C₀ * η₀⁻¹ * ‖clmSubProd J₀ r.1 k‖) ≤ C₁ :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    calc ‖clmSubProd J₀ r.1 (r.1 + (m + 1) * k)‖
        ≤ ‖clmProd J₀ r.1‖ * (C₀ * η₀ ^ m * ‖clmSubProd J₀ r.1 k‖) := hnorm
      _ ≤ (‖clmProd J₀ r.1‖ + 1) * C₀ * η₀⁻¹ * ‖clmSubProd J₀ r.1 k‖ * (η₀ * η₀ ^ m) := by
          have h1 : ‖clmProd J₀ r.1‖ * (C₀ * η₀ ^ m * ‖clmSubProd J₀ r.1 k‖) ≤
              (‖clmProd J₀ r.1‖ + 1) * C₀ * η₀ ^ m * ‖clmSubProd J₀ r.1 k‖ := by
            have hnn : 0 ≤ C₀ * η₀ ^ m * ‖clmSubProd J₀ r.1 k‖ :=
              mul_nonneg (mul_nonneg hC₀.le (pow_nonneg hη₀.1.le _)) (norm_nonneg _)
            calc ‖clmProd J₀ r.1‖ * (C₀ * η₀ ^ m * ‖clmSubProd J₀ r.1 k‖)
                ≤ (‖clmProd J₀ r.1‖ + 1) * (C₀ * η₀ ^ m * ‖clmSubProd J₀ r.1 k‖) :=
                  mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hnn
              _ = (‖clmProd J₀ r.1‖ + 1) * C₀ * η₀ ^ m * ‖clmSubProd J₀ r.1 k‖ := by ring
          refine h1.trans_eq ?_
          field_simp [hη₀.1.ne']
      _ ≤ C₁ * η₀ ^ (m + 1) := by
          rw [hpow_eq]
          exact mul_le_mul_of_nonneg_right hC₁_ge (mul_nonneg hη₀.1.le (pow_nonneg hη₀.1.le _))

/-- **Remark 1 & Theorem 1(i) for general maps**: if `f` has a `k`-cycle
`z₀` (`k ≥ 1`) with `ContinuousAt f`, `ContinuousAt (fderiv ℝ f)` at every cycle point, and
period-`k` Jacobian spectral radius `< 1`, then for any `z₁` in the basin of attraction along
which `f` is differentiable, `‖fderiv ℝ (f^[T]) z₁‖` vanishes exponentially as `T → ∞`. -/
theorem general_map_cycle_jacobian_decay {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z₀ : EuclideanSpace ℝ ι) {k : ℕ}
    (hk : 0 < k) (hper : Function.minimalPeriod f z₀ = k)
    (hcont : ∀ i : Fin k, ContinuousAt f (f^[i.1] z₀))
    (hcont_df : ∀ i : Fin k, ContinuousAt (fderiv ℝ f) (f^[i.1] z₀))
    (hρ : spectralRadius ℂ ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
      (clmProd (fun i ↦ fderiv ℝ f (f^[i] z₀)) k)).toComplex < 1)
    (z₁ : EuclideanSpace ℝ ι)
    (hbasin : Tendsto (fun t ↦ Metric.infDist (f^[t] z₁)
      (Set.range fun i : Fin k ↦ f^[i.1] z₀)) atTop (𝓝 0))
    (hdiff : ∀ t : ℕ, DifferentiableAt ℝ f (f^[t] z₁)) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      (∀ T : ℕ, ‖fderiv ℝ (f^[T]) z₁‖ ≤ C * r ^ T) ∧
      Tendsto (fun T : ℕ ↦ ‖fderiv ℝ (f^[T]) z₁‖) atTop (𝓝 0) := by
  classical
  let A : Matrix ι ι ℝ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (clmProd (fun i ↦ fderiv ℝ f (f^[i] z₀)) k)
  obtain ⟨C₀, hC₀, η₀, hη₀, hpow_mat⟩ := norm_pow_le_of_spectralRadius_lt_one hρ
  let J₀ : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    fun t ↦ fderiv ℝ f (f^[t] z₀)
  have hfk : f^[k] z₀ = z₀ := by
    simpa [hper] using Function.iterate_minimalPeriod (f := f) (x := z₀)
  have hper_J₀ : ∀ n, J₀ (n + k) = J₀ n := fun n ↦ by
    dsimp only [J₀]
    rw [Function.iterate_add_apply, hfk]
  have hpow_J₀ : ∀ m : ℕ, ‖(clmProd J₀ k) ^ m‖ ≤ C₀ * η₀ ^ m := fun m ↦ by
    have hA_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) A = clmProd J₀ k :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply _
    rw [← hA_eq, ← map_pow, Matrix.l2_opNorm_toEuclideanCLM]
    exact hpow_mat m
  obtain ⟨r₀, hr₀⟩ := cyclic_orbit_tendsto_phase f z₀ hk hper hcont z₁ hbasin
  obtain ⟨C₁, hC₁, hpow_rot⟩ := clmProd_cyclic_pow_decay J₀ hper_J₀ hC₀ hη₀ hpow_J₀ r₀
  let J_per : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    fun t ↦ J₀ ((t + r₀.1) % k)
  have hper_Jper : ∀ n, J_per (n + k) = J_per n := fun n ↦ by
    dsimp only [J_per]
    rw [show n + k + r₀.1 = (n + r₀.1) + 1 * k by ring, Nat.add_mul_mod_self_right]
  let J : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := fun t ↦ fderiv ℝ f (f^[t] z₁)
  have htend_J : Tendsto (fun t ↦ ‖J t - J_per t‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hδ_each : ∀ i : Fin k, ∃ δi > 0,
        ∀ y, dist y (f^[i.1] z₀) < δi → ‖fderiv ℝ f y - fderiv ℝ f (f^[i.1] z₀)‖ < ε :=
      fun i ↦ by simpa only [dist_eq_norm] using Metric.continuousAt_iff.mp (hcont_df i) ε hε
    let δf : Fin k → ℝ := fun i ↦ Classical.choose (hδ_each i)
    have hδf_pos : ∀ i : Fin k, 0 < δf i := fun i ↦ (Classical.choose_spec (hδ_each i)).1
    let δ : ℝ := (Finset.univ : Finset (Fin k)).inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ δf
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδf_pos i
    obtain ⟨T₀, hT₀⟩ := (hr₀.eventually (Iio_mem_nhds hδ_pos)).exists_forall_of_atTop
    refine ⟨T₀, fun t ht ↦ ?_⟩
    let idx : Fin k := ⟨(t + r₀.1) % k, Nat.mod_lt _ hk⟩
    have hdist : dist (f^[t] z₁) (f^[idx.1] z₀) < δf idx :=
      (hT₀ t ht).trans_le (Finset.inf'_le δf (Finset.mem_univ idx))
    have hnorm : ‖J t - J_per t‖ < ε :=
      (Classical.choose_spec (hδ_each idx)).2 (f^[t] z₁) hdist
    rwa [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  obtain ⟨C, hC, r, hr, hsub⟩ :=
    norm_clmSubProd_le_of_tendsto J J_per hk hper_Jper hC₁ hη₀ hpow_rot htend_J
  have hfd_le : ∀ T : ℕ, ‖fderiv ℝ (f^[T]) z₁‖ ≤ C * r ^ T := fun T ↦ by
    rw [fderiv_iterate_eq_clmProd f z₁ T fun t _ ↦ hdiff t, ← clmSubProd_zero]
    simpa only [Nat.sub_zero] using hsub 0 T (Nat.zero_le T)
  have hzero : Tendsto (fun T : ℕ ↦ ‖fderiv ℝ (f^[T]) z₁‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hfd_le
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).const_mul C)
  exact ⟨C, hC, r, hr, hfd_le, hzero⟩

/-- **Theorem 1(i) for `StandardRNN`** (`ContDiff ℝ 1 rnn.act`): state Jacobians
`‖fderiv ℝ ((rnn.step s)^[T]) z₁‖` vanish exponentially on the basin of a stable `k`-cycle. -/
theorem standardRNN_cycle_jacobian_decay {N M : ℕ} (rnn : StandardRNN N M)
    (hact : ContDiff ℝ 1 rnn.act) (s : Fin N → ℝ) (z₀ : EuclideanSpace ℝ (Fin M)) {k : ℕ}
    (hk : 0 < k) (hper : Function.minimalPeriod (rnn.step s) z₀ = k)
    (hρ : spectralRadius ℂ (matProd (fun i ↦
      rnn.jacobianMatrix (deriv rnn.act) s ((rnn.step s)^[i] z₀)) k).toComplex < 1)
    (z₁ : EuclideanSpace ℝ (Fin M))
    (hbasin : Tendsto (fun t ↦ Metric.infDist ((rnn.step s)^[t] z₁)
      (Set.range fun i : Fin k ↦ (rnn.step s)^[i.1] z₀)) atTop (𝓝 0)) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      (∀ T : ℕ, ‖fderiv ℝ ((rnn.step s)^[T]) z₁‖ ≤ C * r ^ T) ∧
      Tendsto (fun T : ℕ ↦ ‖fderiv ℝ ((rnn.step s)^[T]) z₁‖) atTop (𝓝 0) := by
  have hcd : ContDiff ℝ (1 : WithTop ℕ∞) (rnn.step s) := rnn.contDiff_step hact s
  have hdiff_all : Differentiable ℝ (rnn.step s) := hcd.differentiable (by simp)
  have hcont_all : Continuous (rnn.step s) := hdiff_all.continuous
  have hcont_df : Continuous (fderiv ℝ (rnn.step s)) := hcd.continuous_fderiv (by simp)
  have hprod_eq : (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
      (clmProd (fun i ↦ fderiv ℝ (rnn.step s) ((rnn.step s)^[i] z₀)) k) =
      matProd (fun i ↦ rnn.jacobianMatrix (deriv rnn.act) s ((rnn.step s)^[i] z₀)) k := by
    have hfun : (fun i ↦ fderiv ℝ (rnn.step s) ((rnn.step s)^[i] z₀)) =
        fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
          (rnn.jacobianMatrix (deriv rnn.act) s ((rnn.step s)^[i] z₀)) := by
      funext i
      exact rnn.fderiv_step_of_differentiable hact.differentiable_one s _
    rw [hfun, ← toEuclideanCLM_matProd]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply _
  refine general_map_cycle_jacobian_decay (rnn.step s) z₀ hk hper
    (fun i ↦ hcont_all.continuousAt) (fun i ↦ hcont_df.continuousAt) ?_ z₁ hbasin
    (fun t ↦ hdiff_all _)
  rwa [hprod_eq]

/-- **Theorem 1(i) for `GRUCell`**: state Jacobians `‖fderiv ℝ ((g.step s)^[T]) z₁‖` vanish
exponentially on the basin of a stable `k`-cycle. -/
theorem gru_cycle_jacobian_decay {N M : ℕ} (g : GRUCell N M) (s : Fin N → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin M)) {k : ℕ} (hk : 0 < k)
    (hper : Function.minimalPeriod (g.step s) z₀ = k)
    (hρ : spectralRadius ℂ ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
      (clmProd (fun i ↦ fderiv ℝ (g.step s) ((g.step s)^[i] z₀)) k)).toComplex < 1)
    (z₁ : EuclideanSpace ℝ (Fin M))
    (hbasin : Tendsto (fun t ↦ Metric.infDist ((g.step s)^[t] z₁)
      (Set.range fun i : Fin k ↦ (g.step s)^[i.1] z₀)) atTop (𝓝 0)) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      (∀ T : ℕ, ‖fderiv ℝ ((g.step s)^[T]) z₁‖ ≤ C * r ^ T) ∧
      Tendsto (fun T : ℕ ↦ ‖fderiv ℝ ((g.step s)^[T]) z₁‖) atTop (𝓝 0) := by
  have hcd : ContDiff ℝ (1 : WithTop ℕ∞) (g.step s) := g.contDiff_step s
  exact general_map_cycle_jacobian_decay (g.step s) z₀ hk hper
    (fun i ↦ (hcd.differentiable (by simp)).continuous.continuousAt)
    (fun i ↦ (hcd.continuous_fderiv (by simp)).continuousAt)
    hρ z₁ hbasin (fun t ↦ hcd.differentiable (by simp) _)

/-- **Theorem 1(i) for `NeuralNetwork.LstmCell` (`lstmVecStep`)**: state Jacobians
`‖fderiv ℝ ((lstmVecStep cell s)^[T]) z₁‖` vanish exponentially on the basin of a stable
`k`-cycle. -/
theorem lstm_cycle_jacobian_decay {N M : ℕ} (cell : NeuralNetwork.LstmCell N M) (s : Fin N → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin M ⊕ Fin M)) {k : ℕ} (hk : 0 < k)
    (hper : Function.minimalPeriod (lstmVecStep cell s) z₀ = k)
    (hρ : spectralRadius ℂ ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
      (clmProd (fun i ↦ fderiv ℝ (lstmVecStep cell s)
        ((lstmVecStep cell s)^[i] z₀)) k)).toComplex < 1)
    (z₁ : EuclideanSpace ℝ (Fin M ⊕ Fin M))
    (hbasin : Tendsto (fun t ↦ Metric.infDist ((lstmVecStep cell s)^[t] z₁)
      (Set.range fun i : Fin k ↦ (lstmVecStep cell s)^[i.1] z₀)) atTop (𝓝 0)) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      (∀ T : ℕ, ‖fderiv ℝ ((lstmVecStep cell s)^[T]) z₁‖ ≤ C * r ^ T) ∧
      Tendsto (fun T : ℕ ↦ ‖fderiv ℝ ((lstmVecStep cell s)^[T]) z₁‖) atTop (𝓝 0) := by
  have hcd : ContDiff ℝ (1 : WithTop ℕ∞) (lstmVecStep cell s) := contDiff_lstmVecStep cell s
  exact general_map_cycle_jacobian_decay (lstmVecStep cell s) z₀ hk hper
    (fun i ↦ (hcd.differentiable (by simp)).continuous.continuousAt)
    (fun i ↦ (hcd.continuous_fderiv (by simp)).continuousAt)
    hρ z₁ hbasin (fun t ↦ hcd.differentiable (by simp) _)

/-- **Theorem 1(i) unified over `r : RNN N M`**: state Jacobians
`‖fderiv ℝ ((r.step s)^[T]) z₁‖` vanish exponentially along any differentiable basin orbit of a
stable `k`-cycle where `r.step s` and its Fréchet derivative are continuous on the cycle. -/
theorem rnn_cycle_jacobian_decay {N M : ℕ} (r : RNN N M) (s : Fin N → ℝ)
    (z₀ : EuclideanSpace ℝ (r.stateIndex)) {k : ℕ} (hk : 0 < k)
    (hper : Function.minimalPeriod (r.step s) z₀ = k)
    (hcont : ∀ i : Fin k, ContinuousAt (r.step s) ((r.step s)^[i.1] z₀))
    (hcont_df : ∀ i : Fin k, ContinuousAt (fderiv ℝ (r.step s)) ((r.step s)^[i.1] z₀))
    (hρ : spectralRadius ℂ ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
      (clmProd (fun i ↦ fderiv ℝ (r.step s) ((r.step s)^[i] z₀)) k)).toComplex < 1)
    (z₁ : EuclideanSpace ℝ (r.stateIndex))
    (hbasin : Tendsto (fun t ↦ Metric.infDist ((r.step s)^[t] z₁)
      (Set.range fun i : Fin k ↦ (r.step s)^[i.1] z₀)) atTop (𝓝 0))
    (hdiff : ∀ t : ℕ, DifferentiableAt ℝ (r.step s) ((r.step s)^[t] z₁)) :
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ T : ℕ, ‖fderiv ℝ ((r.step s)^[T]) z₁‖ ≤ C * ρ ^ T) ∧
      Tendsto (fun T : ℕ ↦ ‖fderiv ℝ ((r.step s)^[T]) z₁‖) atTop (𝓝 0) :=
  general_map_cycle_jacobian_decay (r.step s) z₀ hk hper hcont hcont_df hρ z₁ hbasin hdiff

end Theorem1Part1

/-! ### Theorem 1(ii): Bounded BPTT Tangents and Loss Gradients on Stable Cycles -/

section Theorem1Part2

private lemma sum_Ico_mul_blocks {α : Type*} [AddCommMonoid α] (g : ℕ → α) (k : ℕ) :
    ∀ j : ℕ, 1 ≤ j →
      ∑ d ∈ Finset.Ico k (k * j), g d =
        ∑ i ∈ Finset.Ico 1 j, ∑ s ∈ Finset.range k, g (i * k + s) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hk1 : k ≤ k * j := Nat.le_mul_of_pos_right k (by omega)
    have hk2 : k * j ≤ k * (j + 1) := by
      rw [Nat.mul_succ]
      exact Nat.le_add_right _ _
    rw [← Finset.sum_Ico_consecutive g hk1 hk2, ih, Finset.sum_Ico_succ_top hj, Nat.mul_succ]
    congr 1
    have h1 := (Finset.sum_Ico_add' g 0 k (k * j)).symm
    rw [Nat.Ico_zero_eq_range, zero_add, add_comm k (k * j)] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun s _ ↦ by rw [mul_comm j k, add_comm s (k * j)]

/-- **Theorem 1(ii) exact geometric-series block-sum bound (`neurips_2022.tex` lines
1598--1625)**: along a `k`-cycle with period-`k` exponential contraction `‖(clmProd Dz k)^m‖ ≤
p_bar * r ^ m`, step norm bound `‖Dz t‖ ≤ m_bar`, and immediate derivative bound `‖Dθ t‖ ≤ ξ`,
the BPTT tangent at `T = k * j` (`j ≥ 1`) satisfies the exact block geometric-series bound. -/
theorem bpttTangent_periodic_block_sum_bound {Θ E : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Dθ : ℕ → Θ →L[ℝ] E) (Dz : ℕ → E →L[ℝ] E) {k : ℕ} (hk : 0 < k)
    (hper : ∀ n, Dz (n + k) = Dz n) {p_bar r m_bar ξ : ℝ} (hp : 0 ≤ p_bar)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hm : 0 ≤ m_bar) (hξ : 0 ≤ ξ)
    (hpow : ∀ m : ℕ, ‖(clmProd Dz k) ^ m‖ ≤ p_bar * r ^ m)
    (hDz : ∀ t : ℕ, ‖Dz t‖ ≤ m_bar) (hDθ : ∀ t : ℕ, ‖Dθ t‖ ≤ ξ)
    {j : ℕ} (hj : 1 ≤ j) :
    let M_blk : ℝ := ∑ d ∈ Finset.Ico 1 k, m_bar ^ d
    ‖bpttTangent Dθ Dz (k * j)‖ ≤
      ξ * (1 + M_blk + p_bar * r * (1 + M_blk) / (1 - r)) := by
  intro M_blk
  have hkj_pos : 0 < k * j := Nat.mul_pos hk (by omega)
  let n : ℕ := k * j - 1
  have hn_eq : k * j = n + 1 := (Nat.sub_add_cancel hkj_pos).symm
  rw [hn_eq, bpttTangent_eq_sum]
  have hsum_range_k : 1 + M_blk = ∑ s ∈ Finset.range k, m_bar ^ s := by
    dsimp only [M_blk]
    rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive (fun s ↦ m_bar ^ s)
      (Nat.zero_le 1) hk]
    simp
  have hnorm_sum : ‖Dθ n + ∑ t ∈ Finset.range n, (clmSubProd Dz (t + 1) (n + 1)).comp (Dθ t)‖ ≤
      ξ * (1 + ∑ t ∈ Finset.range n, ‖clmSubProd Dz (t + 1) (n + 1)‖) := by
    calc ‖Dθ n + ∑ t ∈ Finset.range n, (clmSubProd Dz (t + 1) (n + 1)).comp (Dθ t)‖
        ≤ ‖Dθ n‖ + ‖∑ t ∈ Finset.range n, (clmSubProd Dz (t + 1) (n + 1)).comp (Dθ t)‖ :=
          norm_add_le _ _
      _ ≤ ξ + ∑ t ∈ Finset.range n, ‖(clmSubProd Dz (t + 1) (n + 1)).comp (Dθ t)‖ :=
          add_le_add (hDθ n) (norm_sum_le _ _)
      _ ≤ ξ + ∑ t ∈ Finset.range n, ‖clmSubProd Dz (t + 1) (n + 1)‖ * ξ :=
          add_le_add le_rfl (Finset.sum_le_sum fun t _ ↦
            ((clmSubProd Dz (t + 1) (n + 1)).opNorm_comp_le _).trans
              (mul_le_mul_of_nonneg_left (hDθ t) (norm_nonneg _)))
      _ = ξ * (1 + ∑ t ∈ Finset.range n, ‖clmSubProd Dz (t + 1) (n + 1)‖) := by
          rw [← Finset.sum_mul]
          ring
  have hreindex : ∑ t ∈ Finset.range n, ‖clmSubProd Dz (t + 1) (n + 1)‖ =
      ∑ d ∈ Finset.Ico 1 (k * j), ‖clmSubProd Dz (k * j - d) (k * j)‖ := by
    rw [← hn_eq]
    refine Finset.sum_bij (fun t _ ↦ n - t) ?_ ?_ ?_ ?_
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro a ha b hb hab
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      omega
    · intro d hd
      have hd' := Finset.mem_Ico.mp hd
      refine ⟨n - d, Finset.mem_range.mpr (by omega), by omega⟩
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      rw [show k * j - (n - t) = t + 1 by omega]
  have hsub_pow : ∀ a b : ℕ, ‖clmSubProd Dz a b‖ ≤ m_bar ^ (b - a) := fun a b ↦ by
    rw [clmSubProd_def]
    induction (b - a) with
    | zero => simp [ContinuousLinearMap.norm_id_le]
    | succ d ih =>
      rw [clmProd_succ, pow_succ']
      exact ((Dz (a + d)).opNorm_comp_le _).trans (mul_le_mul (hDz _) ih (norm_nonneg _) hm)
  have hsplit_ico : ∑ d ∈ Finset.Ico 1 (k * j), ‖clmSubProd Dz (k * j - d) (k * j)‖ =
      ∑ d ∈ Finset.Ico 1 k, ‖clmSubProd Dz (k * j - d) (k * j)‖ +
        ∑ i ∈ Finset.Ico 1 j, ∑ s ∈ Finset.range k,
          ‖clmSubProd Dz (k * j - (i * k + s)) (k * j)‖ := by
    rw [← Finset.sum_Ico_consecutive (fun d ↦ ‖clmSubProd Dz (k * j - d) (k * j)‖)
      hk (Nat.le_mul_of_pos_right k (by omega)), sum_Ico_mul_blocks _ k j hj]
  have hhead : ∑ d ∈ Finset.Ico 1 k, ‖clmSubProd Dz (k * j - d) (k * j)‖ ≤ M_blk := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd' := Finset.mem_Ico.mp hd
    have hle : d ≤ k * j := hd'.2.le.trans (Nat.le_mul_of_pos_right k (by omega))
    simpa only [show k * j - (k * j - d) = d by omega] using hsub_pow (k * j - d) (k * j)
  have htail : ∑ i ∈ Finset.Ico 1 j, ∑ s ∈ Finset.range k,
      ‖clmSubProd Dz (k * j - (i * k + s)) (k * j)‖ ≤
      p_bar * r * (1 + M_blk) / (1 - r) := by
    have hblk : ∀ i ∈ Finset.Ico 1 j,
        ∑ s ∈ Finset.range k, ‖clmSubProd Dz (k * j - (i * k + s)) (k * j)‖ ≤
        p_bar * (1 + M_blk) * r ^ i := fun i hi ↦ by
      have hi' := Finset.mem_Ico.mp hi
      have hmid_le : (j - i) * k ≤ k * j := by
        rw [mul_comm k j]
        exact Nat.mul_le_mul_right k (Nat.sub_le j i)
      have hblk_s : ∀ s ∈ Finset.range k,
          ‖clmSubProd Dz (k * j - (i * k + s)) (k * j)‖ ≤ p_bar * r ^ i * m_bar ^ s := by
        intro s hs
        have hs' := Finset.mem_range.mp hs
        have hij_eq : k * j = (j - i) * k + i * k := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hi'.2.le, mul_comm]
        have his_le : i * k + s ≤ k * j := by
          have : i * k + s < i * k + k := Nat.add_lt_add_left hs' _
          have : i * k + k ≤ j * k := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right k hi'.2
          rw [mul_comm k j]
          omega
        have hstart_le : k * j - (i * k + s) ≤ (j - i) * k := by omega
        have hcomp : clmSubProd Dz (k * j - (i * k + s)) (k * j) =
            (clmSubProd Dz ((j - i) * k) (k * j)).comp
              (clmSubProd Dz (k * j - (i * k + s)) ((j - i) * k)) :=
          clmSubProd_comp Dz hstart_le hmid_le
        have hpow_i : clmSubProd Dz ((j - i) * k) (k * j) = (clmProd Dz k) ^ i := by
          rw [hij_eq]
          exact clmSubProd_mul_period_eq_pow Dz hper (j - i) i
        have hlen_s : (j - i) * k - (k * j - (i * k + s)) = s := by omega
        calc ‖clmSubProd Dz (k * j - (i * k + s)) (k * j)‖
            ≤ ‖clmSubProd Dz ((j - i) * k) (k * j)‖ *
              ‖clmSubProd Dz (k * j - (i * k + s)) ((j - i) * k)‖ :=
              hcomp ▸ (clmSubProd Dz ((j - i) * k) (k * j)).opNorm_comp_le _
          _ ≤ (p_bar * r ^ i) * m_bar ^ s := by
              rw [hpow_i]
              exact mul_le_mul (hpow i)
                ((hsub_pow (k * j - (i * k + s)) ((j - i) * k)).trans_eq (by rw [hlen_s]))
                (norm_nonneg _) (mul_nonneg hp (pow_nonneg hr.1.le _))
      calc ∑ s ∈ Finset.range k, ‖clmSubProd Dz (k * j - (i * k + s)) (k * j)‖
          ≤ ∑ s ∈ Finset.range k, p_bar * r ^ i * m_bar ^ s := Finset.sum_le_sum hblk_s
        _ = p_bar * r ^ i * ∑ s ∈ Finset.range k, m_bar ^ s := by rw [← Finset.mul_sum]
        _ = p_bar * (1 + M_blk) * r ^ i := by rw [← hsum_range_k]; ring
    have hsum_r : ∑ i ∈ Finset.Ico 1 j, r ^ i ≤ r / (1 - r) := by
      have hshift : ∑ i ∈ Finset.Ico 1 j, r ^ i =
          ∑ t ∈ Finset.range (j - 1), r ^ (t + 1) := by
        have h1 := (Finset.sum_Ico_add' (fun i ↦ r ^ i) 0 (j - 1) 1).symm
        rwa [zero_add, Nat.sub_add_cancel hj, Nat.Ico_zero_eq_range] at h1
      have hpos : 0 < 1 - r := sub_pos.mpr hr.2
      have hgeom : ∑ t ∈ Finset.range (j - 1), r ^ t ≤ (1 - r)⁻¹ := by
        rw [geom_sum_eq hr.2.ne,
          show (r ^ (j - 1) - 1) / (r - 1) = (1 - r ^ (j - 1)) / (1 - r) by
            field_simp [sub_ne_zero.mpr hr.2.ne, hpos.ne']; ring]
        exact (div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr.1.le _)) hpos.le).trans_eq
          (one_div (1 - r))
      calc ∑ i ∈ Finset.Ico 1 j, r ^ i
          = r * ∑ t ∈ Finset.range (j - 1), r ^ t := by
            rw [hshift, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ pow_succ' r t
        _ ≤ r * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hgeom hr.1.le
        _ = r / (1 - r) := (div_eq_mul_inv r (1 - r)).symm
    calc ∑ i ∈ Finset.Ico 1 j, ∑ s ∈ Finset.range k,
            ‖clmSubProd Dz (k * j - (i * k + s)) (k * j)‖
        ≤ ∑ i ∈ Finset.Ico 1 j, p_bar * (1 + M_blk) * r ^ i := Finset.sum_le_sum hblk
      _ = p_bar * (1 + M_blk) * ∑ i ∈ Finset.Ico 1 j, r ^ i := by rw [← Finset.mul_sum]
      _ ≤ p_bar * (1 + M_blk) * (r / (1 - r)) :=
          mul_le_mul_of_nonneg_left hsum_r
            (mul_nonneg hp (by dsimp only [M_blk]; positivity))
      _ = p_bar * r * (1 + M_blk) / (1 - r) := by ring
  calc ‖Dθ n + ∑ t ∈ Finset.range n, (clmSubProd Dz (t + 1) (n + 1)).comp (Dθ t)‖
      ≤ ξ * (1 + ∑ t ∈ Finset.range n, ‖clmSubProd Dz (t + 1) (n + 1)‖) := hnorm_sum
    _ = ξ * (1 + ∑ d ∈ Finset.Ico 1 (k * j), ‖clmSubProd Dz (k * j - d) (k * j)‖) := by
        rw [hreindex]
    _ = ξ * (1 + (∑ d ∈ Finset.Ico 1 k, ‖clmSubProd Dz (k * j - d) (k * j)‖ +
          ∑ i ∈ Finset.Ico 1 j, ∑ s ∈ Finset.range k,
            ‖clmSubProd Dz (k * j - (i * k + s)) (k * j)‖)) := by
        rw [hsplit_ico]
    _ ≤ ξ * (1 + (M_blk + p_bar * r * (1 + M_blk) / (1 - r))) := by
        gcongr
    _ = ξ * (1 + M_blk + p_bar * r * (1 + M_blk) / (1 - r)) := by ring

/-- Uniform boundedness of `bpttTangent Dθ Dz T` and `(DL T).comp (bpttTangent Dθ Dz T)` over
ALL `T : ℕ` whenever `Dz` asymptotically converges to a contracting `k`-periodic Jacobian
sequence `Dz_per`, `‖Dθ t‖ ≤ ξ`, and `‖DL T‖ ≤ C_L`. -/
theorem bpttTangent_bounded_of_tendsto_periodic {Θ E : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Dθ : ℕ → Θ →L[ℝ] E) (Dz Dz_per : ℕ → E →L[ℝ] E) (DL : ℕ → E →L[ℝ] ℝ)
    {k : ℕ} (hk : 0 < k) (hper : ∀ n, Dz_per (n + k) = Dz_per n)
    {C₀ η₀ ξ C_L : ℝ} (hC₀ : 0 < C₀) (hη₀ : η₀ ∈ Set.Ioo (0 : ℝ) 1) (hξ : 0 ≤ ξ)
    (hCL : 0 ≤ C_L) (hpow : ∀ m : ℕ, ‖(clmProd Dz_per k) ^ m‖ ≤ C₀ * η₀ ^ m)
    (htend : Tendsto (fun n ↦ ‖Dz n - Dz_per n‖) atTop (𝓝 0))
    (hDθ : ∀ t : ℕ, ‖Dθ t‖ ≤ ξ) (hDL : ∀ T : ℕ, ‖DL T‖ ≤ C_L) :
    ∃ B_tan ≥ 0, ∀ T : ℕ,
      ‖bpttTangent Dθ Dz T‖ ≤ B_tan ∧ ‖(DL T).comp (bpttTangent Dθ Dz T)‖ ≤ C_L * B_tan := by
  obtain ⟨C, hC, r, hr, hsub⟩ :=
    norm_clmSubProd_le_of_tendsto Dz Dz_per hk hper hC₀ hη₀ hpow htend
  let B_tan : ℝ := ξ * (1 + C / (1 - r))
  have hB_nn : 0 ≤ B_tan :=
    mul_nonneg hξ (add_nonneg zero_le_one (div_nonneg hC.le (sub_pos.mpr hr.2).le))
  refine ⟨B_tan, hB_nn, fun T ↦ ?_⟩
  have htan : ‖bpttTangent Dθ Dz T‖ ≤ B_tan := by
    cases T with
    | zero => simpa [bpttTangent_zero] using hB_nn
    | succ n =>
      rw [bpttTangent_eq_sum]
      have hsum_le : ∑ t ∈ Finset.range n, ‖clmSubProd Dz (t + 1) (n + 1)‖ ≤ C / (1 - r) := by
        have h1 : ∑ t ∈ Finset.range n, ‖clmSubProd Dz (t + 1) (n + 1)‖ ≤
            ∑ t ∈ Finset.range n, C * r ^ (n - t) :=
          Finset.sum_le_sum fun t ht ↦ by
            have ht' := Finset.mem_range.mp ht
            simpa only [show n + 1 - (t + 1) = n - t by omega] using
              hsub (t + 1) (n + 1) (by omega)
        have hrev : ∑ t ∈ Finset.range n, C * r ^ (n - t) =
            C * ∑ d ∈ Finset.range n, r ^ (d + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun t _ ↦ n - 1 - t) ?_ ?_ ?_ ?_
          · intro t ht
            have := Finset.mem_range.mp ht
            exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb hab
            have := Finset.mem_range.mp ha
            have := Finset.mem_range.mp hb
            omega
          · intro d hd
            have := Finset.mem_range.mp hd
            refine ⟨n - 1 - d, Finset.mem_range.mpr (by omega), by omega⟩
          · intro t ht
            have := Finset.mem_range.mp ht
            rw [show n - t = (n - 1 - t) + 1 by omega]
        have hgeom : ∑ d ∈ Finset.range n, r ^ (d + 1) ≤ 1 / (1 - r) := by
          have hr_le : ∑ d ∈ Finset.range n, r ^ (d + 1) ≤ ∑ d ∈ Finset.range n, r ^ d :=
            Finset.sum_le_sum fun d _ ↦ pow_le_pow_of_le_one hr.1.le hr.2.le (Nat.le_succ d)
          have hpos : 0 < 1 - r := sub_pos.mpr hr.2
          rw [geom_sum_eq hr.2.ne,
            show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
              field_simp [sub_ne_zero.mpr hr.2.ne, hpos.ne']; ring] at hr_le
          exact hr_le.trans (div_le_div_of_nonneg_right
            (sub_le_self 1 (pow_nonneg hr.1.le _)) hpos.le)
        calc ∑ t ∈ Finset.range n, ‖clmSubProd Dz (t + 1) (n + 1)‖
            ≤ C * ∑ d ∈ Finset.range n, r ^ (d + 1) := h1.trans_eq hrev
          _ ≤ C * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom hC.le
          _ = C / (1 - r) := mul_one_div C (1 - r)
      calc ‖Dθ n + ∑ t ∈ Finset.range n, (clmSubProd Dz (t + 1) (n + 1)).comp (Dθ t)‖
          ≤ ‖Dθ n‖ + ‖∑ t ∈ Finset.range n, (clmSubProd Dz (t + 1) (n + 1)).comp (Dθ t)‖ :=
            norm_add_le _ _
        _ ≤ ξ + ∑ t ∈ Finset.range n, ‖(clmSubProd Dz (t + 1) (n + 1)).comp (Dθ t)‖ :=
            add_le_add (hDθ n) (norm_sum_le _ _)
        _ ≤ ξ + ∑ t ∈ Finset.range n, ‖clmSubProd Dz (t + 1) (n + 1)‖ * ξ :=
            add_le_add le_rfl (Finset.sum_le_sum fun t _ ↦
              ((clmSubProd Dz (t + 1) (n + 1)).opNorm_comp_le _).trans
                (mul_le_mul_of_nonneg_left (hDθ t) (norm_nonneg _)))
        _ = ξ * (1 + ∑ t ∈ Finset.range n, ‖clmSubProd Dz (t + 1) (n + 1)‖) := by
            rw [← Finset.sum_mul]; ring
        _ ≤ ξ * (1 + C / (1 - r)) := by gcongr
  refine ⟨htan, ?_⟩
  exact ((DL T).opNorm_comp_le (bpttTangent Dθ Dz T)).trans
    (mul_le_mul (hDL T) htan (norm_nonneg _) hCL)

/-- **Theorem 1(ii)** (`neurips_2022.tex` lines 384--386): along a stable `k`-cycle with
`spectralRadius ℂ ((Matrix.toEuclideanCLM).symm (clmProd Dz k)).toComplex < 1`, bounded
immediate parameter derivatives `‖Dθ t‖ ≤ ξ`, and bounded loss gradients `‖DL T‖ ≤ C_L`,
both `‖bpttTangent Dθ Dz T‖` and `‖(DL T).comp (bpttTangent Dθ Dz T)‖` are uniformly bounded. -/
theorem bpttTangent_cycle_bounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (Dθ : ℕ → Θ →L[ℝ] EuclideanSpace ℝ ι)
    (Dz : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (DL : ℕ → EuclideanSpace ℝ ι →L[ℝ] ℝ) {k : ℕ} (hk : 0 < k)
    (hper : ∀ n, Dz (n + k) = Dz n)
    (hρ : spectralRadius ℂ ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (clmProd Dz k)).toComplex < 1)
    {ξ C_L : ℝ} (hξ : 0 ≤ ξ) (hCL : 0 ≤ C_L)
    (hDθ : ∀ t : ℕ, ‖Dθ t‖ ≤ ξ) (hDL : ∀ T : ℕ, ‖DL T‖ ≤ C_L) :
    ∃ B_tan ≥ 0, ∀ T : ℕ,
      ‖bpttTangent Dθ Dz T‖ ≤ B_tan ∧ ‖(DL T).comp (bpttTangent Dθ Dz T)‖ ≤ C_L * B_tan := by
  obtain ⟨C₀, hC₀, η₀, hη₀, hpow_mat⟩ := norm_pow_le_of_spectralRadius_lt_one hρ
  have hpow : ∀ m : ℕ, ‖(clmProd Dz k) ^ m‖ ≤ C₀ * η₀ ^ m := fun m ↦ by
    have hA : Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (clmProd Dz k)) = clmProd Dz k :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply _
    rw [← hA, ← map_pow, Matrix.l2_opNorm_toEuclideanCLM]
    exact hpow_mat m
  exact bpttTangent_bounded_of_tendsto_periodic Dθ Dz Dz DL hk hper hC₀ hη₀ hξ hCL hpow
    (by simp : Tendsto (fun n ↦ ‖Dz n - Dz n‖) atTop (𝓝 0)) hDθ hDL

/-- Every orbit converging to a continuous `k`-cycle (`k > 0`) stays uniformly bounded in norm. -/
theorem orbit_bounded_of_cyclic_basin {E : Type*} [NormedAddCommGroup E] (f : E → E) (z₀ : E)
    {k : ℕ} (hk : 0 < k) (hper : Function.minimalPeriod f z₀ = k)
    (hcont : ∀ i : Fin k, ContinuousAt f (f^[i.1] z₀)) (z₁ : E)
    (hbasin : Tendsto (fun t ↦ Metric.infDist (f^[t] z₁)
      (Set.range fun i : Fin k ↦ f^[i.1] z₀)) atTop (𝓝 0)) :
    ∃ R ≥ 0, ∀ t : ℕ, ‖f^[t] z₁‖ ≤ R := by
  obtain ⟨r_cyc, hr_cyc⟩ := cyclic_orbit_tendsto_phase f z₀ hk hper hcont z₁ hbasin
  obtain ⟨T_bd, hT_bd⟩ := (hr_cyc.eventually (Iio_mem_nhds zero_lt_one)).exists_forall_of_atTop
  let q_cyc : ℝ := ∑ i ∈ Finset.range k, ‖f^[i] z₀‖
  let q_pre : ℝ := ∑ t ∈ Finset.range T_bd, ‖f^[t] z₁‖
  refine ⟨q_pre + q_cyc + 1, by positivity, fun t ↦ ?_⟩
  by_cases ht : T_bd ≤ t
  · let idx : ℕ := (t + r_cyc.1) % k
    have hidx_mem : idx ∈ Finset.range k := Finset.mem_range.mpr (Nat.mod_lt _ hk)
    have hcyc_le : ‖f^[idx] z₀‖ ≤ q_cyc :=
      Finset.single_le_sum (f := fun i ↦ ‖f^[i] z₀‖) (fun _ _ ↦ norm_nonneg _) hidx_mem
    have hdist : ‖f^[t] z₁ - f^[idx] z₀‖ < 1 := by simpa [dist_eq_norm] using hT_bd t ht
    calc ‖f^[t] z₁‖ = ‖f^[idx] z₀ + (f^[t] z₁ - f^[idx] z₀)‖ := by abel_nf
      _ ≤ ‖f^[idx] z₀‖ + ‖f^[t] z₁ - f^[idx] z₀‖ := norm_add_le _ _
      _ ≤ q_cyc + 1 := add_le_add hcyc_le hdist.le
      _ ≤ q_pre + q_cyc + 1 := by
          linarith [Finset.sum_nonneg (s := Finset.range T_bd) (fun j _ ↦ norm_nonneg (f^[j] z₁))]
  · have ht_lt : t < T_bd := not_le.mp ht
    have hpre_le : ‖f^[t] z₁‖ ≤ q_pre :=
      Finset.single_le_sum (f := fun j ↦ ‖f^[j] z₁‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr ht_lt)
    have hq_nn : 0 ≤ q_cyc := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith

/-- Any continuous map `g : EuclideanSpace ℝ ι → G` is uniformly bounded along a basin orbit of a
continuous `k`-cycle (`k > 0`). -/
theorem bounded_along_cyclic_basin_of_continuous {ι : Type*} [Fintype ι]
    {G : Type*} [SeminormedAddCommGroup G] (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (z₀ : EuclideanSpace ℝ ι) {k : ℕ} (hk : 0 < k) (hper : Function.minimalPeriod f z₀ = k)
    (hcont : ∀ i : Fin k, ContinuousAt f (f^[i.1] z₀)) (z₁ : EuclideanSpace ℝ ι)
    (hbasin : Tendsto (fun t ↦ Metric.infDist (f^[t] z₁)
      (Set.range fun i : Fin k ↦ f^[i.1] z₀)) atTop (𝓝 0))
    {g : EuclideanSpace ℝ ι → G} (hg : Continuous g) :
    ∃ ξ ≥ 0, ∀ t : ℕ, ‖g (f^[t] z₁)‖ ≤ ξ := by
  obtain ⟨R, _, hR⟩ := orbit_bounded_of_cyclic_basin f z₀ hk hper hcont z₁ hbasin
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ↦ (hC _ ?_).trans (le_max_left _ _)⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hR t

/-- **Theorem 1(ii) general smooth family bound**: for any jointly `C¹` 1-parameter family
`F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` whose nominal map `F θ₀` has a stable
`k`-cycle (`spectralRadius < 1`) and basin orbit from `z₁`, both BPTT trajectory derivatives and
step-loss derivatives with respect to `θ` at `θ₀` stay uniformly bounded across all `T : ℕ`, with
immediate parameter derivative bounds derived internally via orbit compactness. -/
theorem smooth_cycle_bptt_and_loss_bounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ₀ : ℝ)
    (hF : ContDiff ℝ 1 (Function.uncurry F))
    (z₀ : EuclideanSpace ℝ ι) {k : ℕ} (hk : 0 < k)
    (hper : Function.minimalPeriod (F θ₀) z₀ = k)
    (hρ : spectralRadius ℂ ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
      (clmProd (fun i ↦ fderiv ℝ (F θ₀) ((F θ₀)^[i] z₀)) k)).toComplex < 1)
    (z₁ : EuclideanSpace ℝ ι)
    (hbasin : Tendsto (fun t ↦ Metric.infDist ((F θ₀)^[t] z₁)
      (Set.range fun i : Fin k ↦ (F θ₀)^[i.1] z₀)) atTop (𝓝 0))
    (L : ℕ → EuclideanSpace ℝ ι → ℝ) (DL : ℕ → EuclideanSpace ℝ ι →L[ℝ] ℝ)
    {C_L : ℝ} (hCL : 0 ≤ C_L)
    (hL : ∀ T, HasFDerivAt (L T) (DL T) ((F θ₀)^[T] z₁))
    (hDL : ∀ T : ℕ, ‖DL T‖ ≤ C_L) :
    let F_orb : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun _ θ z ↦ F θ z
    ∃ B_tan ≥ 0, ∀ T : ℕ,
      (∃ tan : EuclideanSpace ℝ ι,
        HasDerivAt (fun θ ↦ paramOrbit F_orb z₁ θ T) tan θ₀ ∧
        ‖tan‖ ≤ B_tan ∧
        HasDerivAt (fun θ ↦ L T (paramOrbit F_orb z₁ θ T)) (DL T tan) θ₀ ∧
        |deriv (fun θ ↦ L T (paramOrbit F_orb z₁ θ T)) θ₀| ≤ C_L * B_tan) := by
  classical
  intro F_orb
  have hfk : (F θ₀)^[k] z₀ = z₀ := by
    simpa [hper] using Function.iterate_minimalPeriod (f := F θ₀) (x := z₀)
  have hF_slice : ContDiff ℝ (1 : WithTop ℕ∞) (F θ₀) :=
    hF.comp (contDiff_const.prodMk contDiff_id)
  have hcont_all : Continuous (F θ₀) := (hF_slice.differentiable (by simp)).continuous
  have hcont_df : Continuous (fderiv ℝ (F θ₀)) := hF_slice.continuous_fderiv (by simp)
  have hdiff_uncurry : Differentiable ℝ (Function.uncurry F) := hF.differentiable (by simp)
  have hcont_df_full : Continuous (fderiv ℝ (Function.uncurry F)) := hF.continuous_fderiv (by simp)
  let J_joint : EuclideanSpace ℝ ι → ℝ × EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    fun z ↦ fderiv ℝ (Function.uncurry F) (θ₀, z)
  let dθ_fn : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦ J_joint z (1, 0)
  have hcont_dθ : Continuous dθ_fn :=
    (hcont_df_full.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hjoint_fd : ∀ z, HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ ι ↦ F p.1 p.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (dθ_fn z)).coprod (fderiv ℝ (F θ₀) z))
      (θ₀, z) := fun z ↦ by
    have hfd_u : HasFDerivAt (Function.uncurry F) (J_joint z) (θ₀, z) :=
      (hdiff_uncurry (θ₀, z)).hasFDerivAt
    have hfd_in : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ (θ₀, y))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ ι)) z :=
      ((hasFDerivAt_const θ₀ z).prodMk (hasFDerivAt_id z)).congr_fderiv (by ext <;> simp)
    have hDz : fderiv ℝ (F θ₀) z =
        (J_joint z).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ ι)) :=
      (hfd_u.comp z hfd_in).fderiv
    refine hfd_u.congr_fderiv (ContinuousLinearMap.ext fun ⟨dp, dz⟩ ↦ ?_)
    rw [hDz]
    calc J_joint z (dp, dz)
        = J_joint z (dp • ((1 : ℝ), (0 : EuclideanSpace ℝ ι)) + (0, dz)) := by
            congr 1; ext <;> simp
      _ = dp • J_joint z (1, 0) + J_joint z (0, dz) := by rw [map_add, map_smul]
      _ = ((ContinuousLinearMap.toSpanSingleton ℝ (dθ_fn z)).coprod
            ((J_joint z).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ ι)))) (dp, dz) := by
            simp [dθ_fn]
  obtain ⟨ξ, hξ, hξ_bd⟩ := bounded_along_cyclic_basin_of_continuous (F θ₀) z₀ hk hper
    (fun _ ↦ hcont_all.continuousAt) z₁ hbasin hcont_dθ
  let J₀ : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    fun t ↦ fderiv ℝ (F θ₀) ((F θ₀)^[t] z₀)
  have hper_J₀ : ∀ n, J₀ (n + k) = J₀ n := fun n ↦ by
    dsimp only [J₀]; rw [Function.iterate_add_apply, hfk]
  obtain ⟨C₀, hC₀, η₀, hη₀, hpow_mat⟩ := norm_pow_le_of_spectralRadius_lt_one hρ
  have hpow_J₀ : ∀ n : ℕ, ‖(clmProd J₀ k) ^ n‖ ≤ C₀ * η₀ ^ n := fun n ↦ by
    have hA_eq : Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (clmProd J₀ k)) = clmProd J₀ k :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply _
    rw [← hA_eq, ← map_pow, Matrix.l2_opNorm_toEuclideanCLM]
    exact hpow_mat n
  obtain ⟨r₀, hr₀⟩ := cyclic_orbit_tendsto_phase (F θ₀) z₀ hk hper
    (fun _ ↦ hcont_all.continuousAt) z₁ hbasin
  obtain ⟨C₁, hC₁, hpow_rot⟩ := clmProd_cyclic_pow_decay J₀ hper_J₀ hC₀ hη₀ hpow_J₀ r₀
  let Dz_per : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := fun t ↦ J₀ ((t + r₀.1) % k)
  have hper_Dz : ∀ n, Dz_per (n + k) = Dz_per n := fun n ↦ by
    dsimp only [Dz_per]
    rw [show n + k + r₀.1 = (n + r₀.1) + 1 * k by ring, Nat.add_mul_mod_self_right]
  let Dz : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    fun t ↦ fderiv ℝ (F θ₀) ((F θ₀)^[t] z₁)
  have htend_Dz : Tendsto (fun t ↦ ‖Dz t - Dz_per t‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hδ_each : ∀ i : Fin k, ∃ δi > 0, ∀ y, dist y ((F θ₀)^[i.1] z₀) < δi →
        ‖fderiv ℝ (F θ₀) y - fderiv ℝ (F θ₀) ((F θ₀)^[i.1] z₀)‖ < ε := fun i ↦ by
      simpa only [dist_eq_norm] using Metric.continuousAt_iff.mp hcont_df.continuousAt ε hε
    let δf : Fin k → ℝ := fun i ↦ Classical.choose (hδ_each i)
    have hδf_pos : ∀ i : Fin k, 0 < δf i := fun i ↦ (Classical.choose_spec (hδ_each i)).1
    let δ : ℝ := (Finset.univ : Finset (Fin k)).inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ δf
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδf_pos i
    obtain ⟨T₀, hT₀⟩ := (hr₀.eventually (Iio_mem_nhds hδ_pos)).exists_forall_of_atTop
    refine ⟨T₀, fun t ht ↦ ?_⟩
    let idx : Fin k := ⟨(t + r₀.1) % k, Nat.mod_lt _ hk⟩
    have hdist : dist ((F θ₀)^[t] z₁) ((F θ₀)^[idx.1] z₀) < δf idx :=
      (hT₀ t ht).trans_le (Finset.inf'_le δf (Finset.mem_univ idx))
    have hnorm := (Classical.choose_spec (hδ_each idx)).2 ((F θ₀)^[t] z₁) hdist
    rwa [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  let dθ : ℕ → EuclideanSpace ℝ ι := fun t ↦ dθ_fn ((F θ₀)^[t] z₁)
  let Dθ : ℕ → ℝ →L[ℝ] EuclideanSpace ℝ ι :=
    fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (dθ t)
  have hDθ : ∀ t, ‖Dθ t‖ ≤ ξ := fun t ↦ by
    dsimp only [Dθ, dθ]
    rw [ContinuousLinearMap.norm_toSpanSingleton]
    exact hξ_bd t
  obtain ⟨B_tan, hB_nn, hbd⟩ :=
    bpttTangent_bounded_of_tendsto_periodic Dθ Dz Dz_per DL hk hper_Dz hC₁ hη₀ hξ hCL
      hpow_rot htend_Dz hDθ hDL
  have horb_eq : ∀ t, paramOrbit F_orb z₁ θ₀ t = (F θ₀)^[t] z₁ := fun t ↦ by
    induction t with
    | zero => rfl
    | succ n ih => simp only [paramOrbit_succ, F_orb, ih, Function.iterate_succ_apply']
  have hstep : ∀ T, HasDerivAt (fun θ ↦ paramOrbit F_orb z₁ θ T)
      (bpttVecTangent dθ Dz T) θ₀ := fun T ↦ by
    refine hasDerivAt_paramOrbit F_orb z₁ θ₀ dθ Dz T fun t _ ↦ ?_
    rw [horb_eq t]
    exact hjoint_fd ((F θ₀)^[t] z₁)
  have hspan : ∀ n, bpttTangent Dθ Dz n 1 = bpttVecTangent dθ Dz n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ u ih => simp [Dθ, bpttTangent_succ, bpttVecTangent_succ, ih]
  refine ⟨B_tan, hB_nn, fun T ↦ ⟨bpttVecTangent dθ Dz T, hstep T, ?_, ?_, ?_⟩⟩
  · calc ‖bpttVecTangent dθ Dz T‖ = ‖bpttTangent Dθ Dz T 1‖ := by rw [hspan]
      _ ≤ ‖bpttTangent Dθ Dz T‖ * ‖(1 : ℝ)‖ := (bpttTangent Dθ Dz T).le_opNorm 1
      _ ≤ B_tan := by simpa using (hbd T).1
  · exact ((horb_eq T).symm ▸ hL T).comp_hasDerivAt θ₀ (hstep T)
  · have hloss : HasDerivAt (fun θ ↦ L T (paramOrbit F_orb z₁ θ T))
        (DL T (bpttVecTangent dθ Dz T)) θ₀ :=
      ((horb_eq T).symm ▸ hL T).comp_hasDerivAt θ₀ (hstep T)
    rw [← Real.norm_eq_abs, hloss.deriv, ← hspan T, ← ContinuousLinearMap.comp_apply]
    calc ‖((DL T).comp (bpttTangent Dθ Dz T)) 1‖
        ≤ ‖(DL T).comp (bpttTangent Dθ Dz T)‖ * ‖(1 : ℝ)‖ :=
          ((DL T).comp (bpttTangent Dθ Dz T)).le_opNorm 1
      _ ≤ C_L * B_tan := by simpa using (hbd T).2

/-- **Theorem 1(ii) concrete `StandardRNN` trajectory and loss-gradient boundedness**: on the
basin of a stable `k`-cycle of `rnn.step s`, if `rnn.act` is `ContDiff ℝ 1` and step-loss
derivatives satisfy `‖DL T‖ ≤ C_L`, then the BPTT trajectory derivatives and step-loss gradients
with respect to `rnn.weight m l` remain uniformly bounded for all `T : ℕ`. -/
theorem StandardRNN.cycle_bptt_and_loss_bounded {N M : ℕ} (rnn : StandardRNN N M)
    (m l : Fin M) (hact : ContDiff ℝ 1 rnn.act) (s : Fin N → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin M)) {k : ℕ} (hk : 0 < k)
    (hper : Function.minimalPeriod (rnn.step s) z₀ = k)
    (hρ : spectralRadius ℂ (matProd (fun i ↦
      rnn.jacobianMatrix (deriv rnn.act) s ((rnn.step s)^[i] z₀)) k).toComplex < 1)
    (z₁ : EuclideanSpace ℝ (Fin M))
    (hbasin : Tendsto (fun t ↦ Metric.infDist ((rnn.step s)^[t] z₁)
      (Set.range fun i : Fin k ↦ (rnn.step s)^[i.1] z₀)) atTop (𝓝 0))
    (L : ℕ → EuclideanSpace ℝ (Fin M) → ℝ) (DL : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)
    {C_L : ℝ} (hCL : 0 ≤ C_L)
    (hL : ∀ T, HasFDerivAt (L T) (DL T) ((rnn.step s)^[T] z₁))
    (hDL : ∀ T : ℕ, ‖DL T‖ ≤ C_L) :
    let F : ℕ → ℝ → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) :=
      fun _ w z ↦ (rnn.withWeightEntry m l w).step s z
    ∃ B_tan ≥ 0, ∀ T : ℕ,
      (∃ tan : EuclideanSpace ℝ (Fin M),
        HasDerivAt (fun w ↦ paramOrbit F z₁ w T) tan (rnn.weight m l) ∧
        ‖tan‖ ≤ B_tan ∧
        HasDerivAt (fun w ↦ L T (paramOrbit F z₁ w T)) (DL T tan) (rnn.weight m l) ∧
        |deriv (fun w ↦ L T (paramOrbit F z₁ w T)) (rnn.weight m l)| ≤ C_L * B_tan) := by
  let F_rnn : ℝ → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) :=
    fun w z ↦ (rnn.withWeightEntry m l w).step s z
  have hpre_cd : ContDiff ℝ (1 : WithTop ℕ∞)
      (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦ (rnn.withWeightEntry m l p.1).preact s p.2) := by
    have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦
        (rnn.withWeightEntry m l p.1).preact s p.2) = fun p ↦
        (EuclideanSpace.equiv (Fin M) ℝ).symm fun i ↦
          (∑ j : Fin M, (if i = m ∧ j = l then p.1 else rnn.weight i j) * p.2 j) +
            (rnn.inputWeight.mulVec s) i + rnn.bias i := by
      ext p i
      simp [StandardRNN.preact_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    refine (EuclideanSpace.equiv (Fin M) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    refine ((ContDiff.sum fun j _ ↦ ?_).add contDiff_const).add contDiff_const
    by_cases hij : i = m ∧ j = l
    · simp only [hij]
      exact contDiff_fst.mul ((contDiff_apply ℝ (fun _ : Fin M ↦ ℝ) l).comp
        ((EuclideanSpace.equiv (Fin M) ℝ).contDiff.comp contDiff_snd))
    · simp only [hij]
      exact contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin M ↦ ℝ) j).comp
        ((EuclideanSpace.equiv (Fin M) ℝ).contDiff.comp contDiff_snd))
  have hF_cd : ContDiff ℝ 1 (Function.uncurry F_rnn) := (contDiff_vecAct hact).comp hpre_cd
  have h0 : F_rnn (rnn.weight m l) = rnn.step s := by
    ext z i; simp [F_rnn, StandardRNN.withWeightEntry_self]
  have hprod_eq : (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
      (clmProd (fun i ↦ fderiv ℝ (F_rnn (rnn.weight m l))
        ((F_rnn (rnn.weight m l))^[i] z₀)) k) =
      matProd (fun i ↦ rnn.jacobianMatrix (deriv rnn.act) s ((rnn.step s)^[i] z₀)) k := by
    rw [h0]
    have hfun : (fun i ↦ fderiv ℝ (rnn.step s) ((rnn.step s)^[i] z₀)) =
        fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
          (rnn.jacobianMatrix (deriv rnn.act) s ((rnn.step s)^[i] z₀)) :=
      funext fun i ↦ rnn.fderiv_step_of_differentiable hact.differentiable_one s _
    rw [hfun, ← toEuclideanCLM_matProd]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply _
  refine smooth_cycle_bptt_and_loss_bounded F_rnn (rnn.weight m l) hF_cd z₀ hk
    (by simpa [h0] using hper) (by simpa [hprod_eq] using hρ) z₁ (by simpa [h0] using hbasin)
    L DL hCL (by simpa [h0] using hL) hDL

private lemma contDiff_perturb_mulVec_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M P : ℕ} {k : WithTop ℕ∞} (W ΔW : Matrix (Fin M) (Fin P) ℝ) (s : Fin P → ℝ) (i : Fin M) :
    ContDiff ℝ k (fun p : ℝ × E ↦ ((W + p.1 • ΔW).mulVec s) i) := by
  have heq : (fun p : ℝ × E ↦ ((W + p.1 • ΔW).mulVec s) i) =
      fun p ↦ ∑ j : Fin P, (W i j + p.1 * ΔW i j) * s j := by
    ext p; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact ContDiff.sum fun j _ ↦
    (contDiff_const.add (contDiff_fst.mul contDiff_const)).mul contDiff_const

private lemma contDiff_perturb_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M P : ℕ} {k : WithTop ℕ∞} (W ΔW : Matrix (Fin M) (Fin P) ℝ) {u : ℝ × E → Fin P → ℝ}
    (hu : ∀ j, ContDiff ℝ k (fun p ↦ u p j)) (i : Fin M) :
    ContDiff ℝ k (fun p : ℝ × E ↦ ((W + p.1 • ΔW).mulVec (u p)) i) := by
  have heq : (fun p : ℝ × E ↦ ((W + p.1 • ΔW).mulVec (u p)) i) =
      fun p ↦ ∑ j : Fin P, (W i j + p.1 * ΔW i j) * u p j := by
    ext p; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact ContDiff.sum fun j _ ↦
    (contDiff_const.add (contDiff_fst.mul contDiff_const)).mul (hu j)

private lemma contDiff_perturb_bias {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℕ} {k : WithTop ℕ∞} (b Δb : Fin M → ℝ) (i : Fin M) :
    ContDiff ℝ k (fun p : ℝ × E ↦ (b + p.1 • Δb) i) :=
  contDiff_const.add (contDiff_fst.mul contDiff_const)

/-- Perturb every weight and bias parameter of `g : GRUCell N M` along direction `Δg` with scalar
step `δ : ℝ` (`g.perturb Δg 0 = g`). -/
def GRUCell.perturb {N M : ℕ} (g Δg : GRUCell N M) (δ : ℝ) : GRUCell N M where
  updateIn := g.updateIn + δ • Δg.updateIn
  updateRec := g.updateRec + δ • Δg.updateRec
  updateBias := g.updateBias + δ • Δg.updateBias
  resetIn := g.resetIn + δ • Δg.resetIn
  resetRec := g.resetRec + δ • Δg.resetRec
  resetBias := g.resetBias + δ • Δg.resetBias
  candIn := g.candIn + δ • Δg.candIn
  candRec := g.candRec + δ • Δg.candRec
  candBias := g.candBias + δ • Δg.candBias

lemma GRUCell.perturb_def {N M : ℕ} (g Δg : GRUCell N M) (δ : ℝ) :
    g.perturb Δg δ =
      { updateIn := g.updateIn + δ • Δg.updateIn
        updateRec := g.updateRec + δ • Δg.updateRec
        updateBias := g.updateBias + δ • Δg.updateBias
        resetIn := g.resetIn + δ • Δg.resetIn
        resetRec := g.resetRec + δ • Δg.resetRec
        resetBias := g.resetBias + δ • Δg.resetBias
        candIn := g.candIn + δ • Δg.candIn
        candRec := g.candRec + δ • Δg.candRec
        candBias := g.candBias + δ • Δg.candBias } := by rfl

@[simp, grind =]
lemma GRUCell.perturb_zero {N M : ℕ} (g Δg : GRUCell N M) : g.perturb Δg 0 = g := by
  ext <;> simp [GRUCell.perturb]

/-- Joint `ContDiff ℝ k` regularity of `(δ, h) ↦ (g.perturb Δg δ).step s h` for `GRUCell`. -/
theorem GRUCell.contDiff_perturb {N M : ℕ} (g Δg : GRUCell N M) {k : WithTop ℕ∞} (s : Fin N → ℝ) :
    ContDiff ℝ k (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦ (g.perturb Δg p.1).step s p.2) := by
  have hcoord : ∀ i : Fin M,
      ContDiff ℝ k (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦ p.2 i) := fun i ↦
    (contDiff_apply ℝ (fun _ : Fin M ↦ ℝ) i).comp
      ((EuclideanSpace.equiv (Fin M) ℝ).contDiff.comp contDiff_snd)
  have hz : ∀ i, ContDiff ℝ k
      (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦ (g.perturb Δg p.1).updateGate s p.2 i) :=
    fun i ↦ (contDiff_sigmoid.of_le le_top).comp <|
      ((contDiff_perturb_mulVec_const g.updateIn Δg.updateIn s i).add
        (contDiff_perturb_mulVec g.updateRec Δg.updateRec hcoord i)).add
        (contDiff_perturb_bias g.updateBias Δg.updateBias i)
  have hr : ∀ j, ContDiff ℝ k (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦
      (g.perturb Δg p.1).resetGate s p.2 j * p.2 j) := fun j ↦
    ((contDiff_sigmoid.of_le le_top).comp <|
      ((contDiff_perturb_mulVec_const g.resetIn Δg.resetIn s j).add
        (contDiff_perturb_mulVec g.resetRec Δg.resetRec hcoord j)).add
        (contDiff_perturb_bias g.resetBias Δg.resetBias j)).mul (hcoord j)
  refine (EuclideanSpace.equiv (Fin M) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  have hcand : ContDiff ℝ k (fun p : ℝ × EuclideanSpace ℝ (Fin M) ↦
      Real.tanh (((g.perturb Δg p.1).candIn.mulVec s) i +
        ((g.perturb Δg p.1).candRec.mulVec
          fun j ↦ (g.perturb Δg p.1).resetGate s p.2 j * p.2 j) i +
        (g.perturb Δg p.1).candBias i)) :=
    Real.contDiff_tanh.comp <|
      ((contDiff_perturb_mulVec_const g.candIn Δg.candIn s i).add
        (contDiff_perturb_mulVec g.candRec Δg.candRec hr i)).add
        (contDiff_perturb_bias g.candBias Δg.candBias i)
  exact ((contDiff_const.sub (hz i)).mul hcand).add ((hz i).mul (hcoord i))

/-- **Theorem 1(ii) concrete `GRUCell` trajectory and loss-gradient boundedness**: on the basin
of a stable `k`-cycle of `g.step s`, BPTT trajectory derivatives and step-loss gradients along any
parameter perturbation direction `Δg : GRUCell N M` remain uniformly bounded for all `T : ℕ`. -/
theorem GRUCell.cycle_bptt_and_loss_bounded {N M : ℕ} (g Δg : GRUCell N M) (s : Fin N → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin M)) {k : ℕ} (hk : 0 < k)
    (hper : Function.minimalPeriod (g.step s) z₀ = k)
    (hρ : spectralRadius ℂ ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
      (clmProd (fun i ↦ fderiv ℝ (g.step s) ((g.step s)^[i] z₀)) k)).toComplex < 1)
    (z₁ : EuclideanSpace ℝ (Fin M))
    (hbasin : Tendsto (fun t ↦ Metric.infDist ((g.step s)^[t] z₁)
      (Set.range fun i : Fin k ↦ (g.step s)^[i.1] z₀)) atTop (𝓝 0))
    (L : ℕ → EuclideanSpace ℝ (Fin M) → ℝ) (DL : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)
    {C_L : ℝ} (hCL : 0 ≤ C_L)
    (hL : ∀ T, HasFDerivAt (L T) (DL T) ((g.step s)^[T] z₁))
    (hDL : ∀ T : ℕ, ‖DL T‖ ≤ C_L) :
    let F : ℕ → ℝ → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) :=
      fun _ δ z ↦ (g.perturb Δg δ).step s z
    ∃ B_tan ≥ 0, ∀ T : ℕ,
      (∃ tan : EuclideanSpace ℝ (Fin M),
        HasDerivAt (fun δ ↦ paramOrbit F z₁ δ T) tan 0 ∧
        ‖tan‖ ≤ B_tan ∧
        HasDerivAt (fun δ ↦ L T (paramOrbit F z₁ δ T)) (DL T tan) 0 ∧
        |deriv (fun δ ↦ L T (paramOrbit F z₁ δ T)) 0| ≤ C_L * B_tan) := by
  let F_gru : ℝ → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) :=
    fun δ z ↦ (g.perturb Δg δ).step s z
  have h0 : F_gru 0 = g.step s := by ext z i; simp [F_gru, GRUCell.perturb_zero]
  exact smooth_cycle_bptt_and_loss_bounded F_gru 0 (g.contDiff_perturb Δg s) z₀ hk
    (by simpa [h0] using hper) (by simpa [h0] using hρ) z₁ (by simpa [h0] using hbasin)
    L DL hCL (by simpa [h0] using hL) hDL

/-- Perturb a `NeuralNetwork.LstmGate` along parameter direction `Δg` with scalar step `δ`. -/
def lstmGatePerturb {N M : ℕ} (g Δg : NeuralNetwork.LstmGate N M) (δ : ℝ) :
    NeuralNetwork.LstmGate N M where
  inWeight := g.inWeight + δ • Δg.inWeight
  recWeight := g.recWeight + δ • Δg.recWeight
  bias := g.bias + δ • Δg.bias

lemma lstmGatePerturb_def {N M : ℕ} (g Δg : NeuralNetwork.LstmGate N M) (δ : ℝ) :
    lstmGatePerturb g Δg δ =
      { inWeight := g.inWeight + δ • Δg.inWeight
        recWeight := g.recWeight + δ • Δg.recWeight
        bias := g.bias + δ • Δg.bias } := by rfl

@[simp, grind =]
lemma lstmGatePerturb_zero {N M : ℕ} (g Δg : NeuralNetwork.LstmGate N M) :
    lstmGatePerturb g Δg 0 = g := by
  cases g; dsimp only [lstmGatePerturb]; congr 1 <;> simp

/-- Perturb a `NeuralNetwork.LstmCell` along parameter direction `Δcell` with scalar step `δ`
(`lstmCellPerturb cell Δcell 0 = cell`). -/
def lstmCellPerturb {N M : ℕ} (cell Δcell : NeuralNetwork.LstmCell N M) (δ : ℝ) :
    NeuralNetwork.LstmCell N M where
  inputGate := lstmGatePerturb cell.inputGate Δcell.inputGate δ
  forgetGate := lstmGatePerturb cell.forgetGate Δcell.forgetGate δ
  cellGate := lstmGatePerturb cell.cellGate Δcell.cellGate δ
  outputGate := lstmGatePerturb cell.outputGate Δcell.outputGate δ

lemma lstmCellPerturb_def {N M : ℕ} (cell Δcell : NeuralNetwork.LstmCell N M) (δ : ℝ) :
    lstmCellPerturb cell Δcell δ =
      { inputGate := lstmGatePerturb cell.inputGate Δcell.inputGate δ
        forgetGate := lstmGatePerturb cell.forgetGate Δcell.forgetGate δ
        cellGate := lstmGatePerturb cell.cellGate Δcell.cellGate δ
        outputGate := lstmGatePerturb cell.outputGate Δcell.outputGate δ } := by rfl

@[simp, grind =]
lemma lstmCellPerturb_zero {N M : ℕ} (cell Δcell : NeuralNetwork.LstmCell N M) :
    lstmCellPerturb cell Δcell 0 = cell := by
  cases cell; dsimp only [lstmCellPerturb]; congr 1 <;> exact lstmGatePerturb_zero _ _

private lemma contDiff_lstmGatePerturb_eval {N M : ℕ} (g Δg : NeuralNetwork.LstmGate N M)
    {k : WithTop ℕ∞} {act : ℝ → ℝ} (ha : ContDiff ℝ k act) (s : Fin N → ℝ) (j : Fin M) :
    ContDiff ℝ k (fun p : ℝ × EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦
      (lstmGatePerturb g Δg p.1).eval act s (fun i ↦ p.2 (Sum.inl i)) j) := by
  have hinl : ∀ i : Fin M,
      ContDiff ℝ k (fun p : ℝ × EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ p.2 (Sum.inl i)) := fun i ↦
    (contDiff_apply ℝ (fun _ : Fin M ⊕ Fin M ↦ ℝ) (Sum.inl i)).comp
      ((EuclideanSpace.equiv (Fin M ⊕ Fin M) ℝ).contDiff.comp contDiff_snd)
  exact ha.comp <|
    ((contDiff_perturb_mulVec_const g.inWeight Δg.inWeight s j).add
      (contDiff_perturb_mulVec g.recWeight Δg.recWeight hinl j)).add
      (contDiff_perturb_bias g.bias Δg.bias j)

/-- Joint `ContDiff ℝ k` regularity of
`(δ, z) ↦ lstmVecStep (lstmCellPerturb cell Δcell δ) s z`. -/
theorem contDiff_lstmCellPerturb {N M : ℕ} (cell Δcell : NeuralNetwork.LstmCell N M)
    {k : WithTop ℕ∞} (s : Fin N → ℝ) :
    ContDiff ℝ k (fun p : ℝ × EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦
      lstmVecStep (lstmCellPerturb cell Δcell p.1) s p.2) := by
  have hinr : ∀ j : Fin M,
      ContDiff ℝ k (fun p : ℝ × EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ p.2 (Sum.inr j)) := fun j ↦
    (contDiff_apply ℝ (fun _ : Fin M ⊕ Fin M ↦ ℝ) (Sum.inr j)).comp
      ((EuclideanSpace.equiv (Fin M ⊕ Fin M) ℝ).contDiff.comp contDiff_snd)
  have hcell : ∀ j : Fin M, ContDiff ℝ k (fun p : ℝ × EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦
      (lstmCellPerturb cell Δcell p.1).stepCell s (fun i ↦ p.2 (Sum.inl i))
        (fun i ↦ p.2 (Sum.inr i)) j) := fun j ↦
    ((contDiff_lstmGatePerturb_eval cell.forgetGate Δcell.forgetGate
        (contDiff_sigmoid.of_le le_top) s j).mul (hinr j)).add
      ((contDiff_lstmGatePerturb_eval cell.inputGate Δcell.inputGate
        (contDiff_sigmoid.of_le le_top) s j).mul
        (contDiff_lstmGatePerturb_eval cell.cellGate Δcell.cellGate Real.contDiff_tanh s j))
  have hhid : ∀ j : Fin M, ContDiff ℝ k (fun p : ℝ × EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦
      (lstmCellPerturb cell Δcell p.1).stepHidden s (fun i ↦ p.2 (Sum.inl i))
        (fun i ↦ p.2 (Sum.inr i)) j) := fun j ↦
    (contDiff_lstmGatePerturb_eval cell.outputGate Δcell.outputGate
      (contDiff_sigmoid.of_le le_top) s j).mul (Real.contDiff_tanh.comp (hcell j))
  have hfst : ∀ z : EuclideanSpace ℝ (Fin M ⊕ Fin M),
      (lstmPairEquiv M z).1 = fun i ↦ z (Sum.inl i) := fun _ ↦ rfl
  refine (EuclideanSpace.equiv (Fin M ⊕ Fin M) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun x ↦ ?_)
  cases x with
  | inl j => simpa [lstmVecStep_def, NeuralNetwork.LstmCell.step_def, hfst] using hhid j
  | inr j => simpa [lstmVecStep_def, NeuralNetwork.LstmCell.step_def, hfst] using hcell j

/-- **Theorem 1(ii) concrete `NeuralNetwork.LstmCell` trajectory and loss-gradient boundedness**:
on the basin of a stable `k`-cycle of `lstmVecStep cell s`, BPTT trajectory derivatives and
step-loss gradients along any parameter perturbation direction `Δcell : NeuralNetwork.LstmCell N M`
remain uniformly bounded for all `T : ℕ`. -/
theorem lstm_cycle_bptt_and_loss_bounded {N M : ℕ}
    (cell Δcell : NeuralNetwork.LstmCell N M) (s : Fin N → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin M ⊕ Fin M)) {k : ℕ} (hk : 0 < k)
    (hper : Function.minimalPeriod (lstmVecStep cell s) z₀ = k)
    (hρ : spectralRadius ℂ ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
      (clmProd (fun i ↦ fderiv ℝ (lstmVecStep cell s)
        ((lstmVecStep cell s)^[i] z₀)) k)).toComplex < 1)
    (z₁ : EuclideanSpace ℝ (Fin M ⊕ Fin M))
    (hbasin : Tendsto (fun t ↦ Metric.infDist ((lstmVecStep cell s)^[t] z₁)
      (Set.range fun i : Fin k ↦ (lstmVecStep cell s)^[i.1] z₀)) atTop (𝓝 0))
    (L : ℕ → EuclideanSpace ℝ (Fin M ⊕ Fin M) → ℝ)
    (DL : ℕ → EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] ℝ)
    {C_L : ℝ} (hCL : 0 ≤ C_L)
    (hL : ∀ T, HasFDerivAt (L T) (DL T) ((lstmVecStep cell s)^[T] z₁))
    (hDL : ∀ T : ℕ, ‖DL T‖ ≤ C_L) :
    let F : ℕ → ℝ → EuclideanSpace ℝ (Fin M ⊕ Fin M) → EuclideanSpace ℝ (Fin M ⊕ Fin M) :=
      fun _ δ z ↦ lstmVecStep (lstmCellPerturb cell Δcell δ) s z
    ∃ B_tan ≥ 0, ∀ T : ℕ,
      (∃ tan : EuclideanSpace ℝ (Fin M ⊕ Fin M),
        HasDerivAt (fun δ ↦ paramOrbit F z₁ δ T) tan 0 ∧
        ‖tan‖ ≤ B_tan ∧
        HasDerivAt (fun δ ↦ L T (paramOrbit F z₁ δ T)) (DL T tan) 0 ∧
        |deriv (fun δ ↦ L T (paramOrbit F z₁ δ T)) 0| ≤ C_L * B_tan) := by
  let F_lstm : ℝ → EuclideanSpace ℝ (Fin M ⊕ Fin M) → EuclideanSpace ℝ (Fin M ⊕ Fin M) :=
    fun δ z ↦ lstmVecStep (lstmCellPerturb cell Δcell δ) s z
  have h0 : F_lstm 0 = lstmVecStep cell s := by
    ext z x; simp [F_lstm, lstmCellPerturb_zero]
  exact smooth_cycle_bptt_and_loss_bounded F_lstm 0 (contDiff_lstmCellPerturb cell Δcell s) z₀ hk
    (by simpa [h0] using hper) (by simpa [h0] using hρ) z₁ (by simpa [h0] using hbasin)
    L DL hCL (by simpa [h0] using hL) hDL

end Theorem1Part2

end Papers.arxiv_2110_07238
