module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb Chaudhry, Don Estep, Trevor
   Giannini, Zachary Stevens, Simon Tavener, "Error estimation for the time to a threshold value
   in evolutionary partial differential equations", arXiv:2111.09834v3,
   https://arxiv.org/abs/2111.09834, DOI: https://doi.org/10.1007/s10543-023-00947-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09834.AdjointErrorEstimate
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

/-!
# Formalization Notes Counterexamples and Repairs

Formal counterexamples on canonical `Lp` and `W1p` spaces documenting the mathematical discrepancies
in `PDE_NSQOI_BIT.tex` (`arXiv:2111.09834v3`) and verifying the
repaired statements formalized in `ErrorRepresentation.lean` and `AdjointErrorEstimate.lean`.

## Main declarations

* `exists_missing_transversality_counterexample`: counterexample to the unguarded division in
  Eq. (15) and Eq. (21) (Section 3.1, lines 215–272) when the crossing
  transversality condition `(w, u_t(t_c)) ≠ 0` fails (`G(u; t) = (t - 1)^2`, `R = 1`, `t_t = 2`,
  `t_c = 1`, `e_Q = 1 ≠ 0`, while `(w, u_t(t_c)) = 0` and `D(U, t_c) = 0`).
* `exists_missing_adjoint_time_deriv_counterexample`: counterexample showing that the literal weak
  adjoint equation Eq. (29) in Remark 1 (Section 3.2, line 372), which writes
  `-(φ, v)` instead of `-(φ_t, v)`, admits no continuous solution satisfying the terminal
  condition `φ(tHat) = ψ ≠ 0` even when `L₁ = L₂ = 0` and `f = 0`.
* `exists_swe_error_outside_h01_witness`: witness showing that for the 1D linearized shallow water
  equations (Section 4.2, line 537), the weak solution space `W = H¹(0, 1) × H₀¹(0, 1)` contains
  error trajectories `e = u - U` whose surface-elevation component lies outside `H₀¹(0, 1)`, so
  testing Eq. (29) only against `v ∈ H₀¹(Ω)` does not cover `v = e(·, t)`.

## Source correspondence

`PDE_NSQOI_BIT.tex`: `\S 3.1`, `\S 3.2` Remark 1, `\S 4.2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_09834

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace

section ErrataCounterexamples

private theorem errataUnitOne_inner :
    ⟪Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) (1 : ℝ),
      Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) (1 : ℝ)⟫_ℝ = 1 := by
  have hconst : Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) (1 : ℝ) =
      indicatorConstLp 2 MeasurableSet.univ
        (measure_ne_top (volume.restrict (Set.Ioo (0 : ℝ) 1)) _) (1 : ℝ) :=
    (indicatorConstLp_univ (p := 2) (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (1 : ℝ)).symm
  rw [hconst, MeasureTheory.L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
    MeasurableSet.univ MeasurableSet.univ]
  simp only [Set.inter_self, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
    sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]

private theorem memLp_continuous_errata {H : Type*} [NormedAddCommGroup H]
    {a b : ℝ} {u : ℝ → H} (hc : ContinuousOn u (Set.Icc a b)) :
    MemLp u 2 (volume.restrict (Set.Ioo a b)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact MemLp.of_eNorm_bound ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    ENNReal.ofReal_ne_top ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC t (Ioo_subset_Icc_self ht)))

/-- **Erratum 1 counterexample (Section 3.1, Theorem 3.1 and Corollary 1)**:
For `G(u; t) = (t - 1)^2` and `G(U; t) = t` with threshold `R = 1` on `(0, 3]`, the exact and
computed crossing times are `t_t = 2` and `t_c = 1`, so `e_Q = t_t - t_c = 1 ≠ 0`. Yet
`(w, u_t(t_c)) = 0` and `D(U, t_c) = 0`, so the unguarded division in Eq. (15) and
Eq. (21) divides by zero (evaluating to `0 ≠ e_Q` in Lean). -/
theorem exists_missing_transversality_counterexample :
    let Ω : Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    let W := Lp ℝ 2 (volume.restrict (Ω : Set ℝ))
    let ι : W →L[ℝ] W := ContinuousLinearMap.id ℝ W
    let L₁ : W →L[ℝ] W := 0
    let L₂ : W →L[ℝ] W := 0
    let w : W := Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) (1 : ℝ)
    let u : ℝ → W := fun t ↦ ((t - 1) ^ 2) • w
    let u_t : ℝ → W := fun t ↦ (2 * (t - 1)) • w
    let U : ℝ → W := fun t ↦ t • w
    let f₀ : ℝ → W := fun t ↦ (2 * (t - 1)) • w
    let t_t := thresholdTime (wQoI volume Ω ι w) u 1 0 3
    let t_c := thresholdTime (wQoI volume Ω ι w) U 1 0 3
    HasWeakTimeEvoForm volume Ω ι L₁ L₂ 3 u u_t (fun _ t ↦ f₀ t) ∧
      t_t ∈ crossingSet (wQoI volume Ω ι w) u 1 0 3 ∧
      t_c ∈ crossingSet (wQoI volume Ω ι w) U 1 0 3 ∧
      t_t = 2 ∧ t_c = 1 ∧ qoiError t_t t_c = 1 ∧
      spatialInner volume Ω (ι w) (ι (u_t t_c)) = 0 ∧
      errorRepDenom volume Ω ι L₁ L₂ (fun _ x t ↦ f₀ t x) w u U t_c = 0 ∧
      (spatialInner volume Ω (ι w) (ι (u t_c - U t_c)) +
        spatialInner volume Ω (ι w) (temporalTaylorRem ι u u_t t_c t_t)) /
        errorRepDenom volume Ω ι L₁ L₂ (fun _ x t ↦ f₀ t x) w u U t_c ≠
        qoiError t_t t_c := by
  intro Ω W ι L₁ L₂ w u u_t U f₀ t_t t_c
  have hw_sq : ⟪w, w⟫_ℝ = 1 := errataUnitOne_inner
  have hwQoI_u : ∀ t : ℝ, wQoI volume Ω ι w u t = (t - 1) ^ 2 := fun t ↦ by
    rw [wQoI_eq_spatialInner, spatialInner_def]
    dsimp [ι, u]
    rw [inner_smul_right, hw_sq, mul_one]
  have hwQoI_U : ∀ t : ℝ, wQoI volume Ω ι w U t = t := fun t ↦ by
    rw [wQoI_eq_spatialInner, spatialInner_def]
    dsimp [ι, U]
    rw [inner_smul_right, hw_sq, mul_one]
  have htt_mem : (2 : ℝ) ∈ crossingSet (wQoI volume Ω ι w) u 1 0 3 :=
    (mem_crossingSet_iff _ _ _ _ _ _).mpr ⟨by norm_num, by norm_num, by rw [hwQoI_u]; norm_num⟩
  have htt : t_t = 2 := by
    refine le_antisymm (thresholdTime_le_of_mem htt_mem) ?_
    exact le_thresholdTime_of_nonempty ⟨2, htt_mem⟩ fun t ht ↦ by
      rcases (mem_crossingSet_iff _ _ _ _ _ _).mp ht with ⟨ht0, _, hGt⟩
      rw [hwQoI_u] at hGt
      nlinarith
  have htc_mem : (1 : ℝ) ∈ crossingSet (wQoI volume Ω ι w) U 1 0 3 :=
    (mem_crossingSet_iff _ _ _ _ _ _).mpr ⟨by norm_num, by norm_num, by rw [hwQoI_U]⟩
  have htc : t_c = 1 := by
    refine le_antisymm (thresholdTime_le_of_mem htc_mem) ?_
    exact le_thresholdTime_of_nonempty ⟨1, htc_mem⟩ fun t ht ↦ by
      rcases (mem_crossingSet_iff _ _ _ _ _ _).mp ht with ⟨_, _, hGt⟩
      rw [hwQoI_U] at hGt
      linarith
  have hu_weak : HasWeakTimeEvoForm volume Ω ι L₁ L₂ 3 u u_t (fun _ t ↦ f₀ t) :=
    (hasWeakTimeEvoForm_iff volume Ω ι L₁ L₂ 3 u u_t (fun _ t ↦ f₀ t)).mpr
      ⟨memLp_continuous_errata (((continuous_id.sub continuous_const).pow 2).smul
          continuous_const).continuousOn,
        fun t _ ↦ by
          have hd : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (t - 1)) t :=
            (((hasDerivAt_id t).sub_const 1).fun_pow 2).congr_deriv (by simp)
          simpa [u, u_t, one_smul] using (hd.smul_const w).hasDerivWithinAt,
        fun t _ v ↦ by simp [ι, L₁, L₂, u_t, f₀]⟩
  have hut_zero : spatialInner volume Ω (ι w) (ι (u_t t_c)) = 0 := by
    simp [ι, u_t, htc]
  have hdenom_zero : errorRepDenom volume Ω ι L₁ L₂ (fun _ x t ↦ f₀ t x) w u U t_c = 0 := by
    rw [errorRepDenom_def, jacobianAdjointLp_of_state_indep, reactionLp_of_state_indep]
    simp [L₁, L₂, f₀, htc]
  refine ⟨hu_weak, htt ▸ htt_mem, htc ▸ htc_mem, htt, htc,
    by rw [qoiError_def, htt, htc]; norm_num, hut_zero, hdenom_zero, ?_⟩
  rw [hdenom_zero, div_zero, qoiError_def, htt, htc]
  norm_num

/-- **Erratum 2a counterexample (Section 3.2, Remark 1, Eq. (29))**:
The literal weak adjoint equation in Eq. (29) writes `-(φ(·, t), v(·)) +
(L₂ φ(·, t), L₁ v(·)) = (φ(·, t), A_{u,U} v(·))` without the time derivative `φ_t`. For
`L₁ = L₂ = 0` and `f = 0`, any continuous `φ : ℝ → L²(0, 1)` satisfying this literal equation
for all `t ∈ (0, 1)` vanishes identically on `[0, 1]`, contradicting the terminal condition
`φ(1) = ψ` whenever `ψ ≠ 0`. -/
theorem exists_missing_adjoint_time_deriv_counterexample :
    let Ω : Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    let W := Lp ℝ 2 (volume.restrict (Ω : Set ℝ))
    let ι : W →L[ℝ] W := ContinuousLinearMap.id ℝ W
    let L₁ : W →L[ℝ] W := 0
    let L₂ : W →L[ℝ] W := 0
    let ψ : W := Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) (1 : ℝ)
    ψ ≠ 0 ∧ ∀ φ : ℝ → W, ContinuousOn φ (Set.Icc 0 1) →
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ v : W,
        -spatialInner volume Ω (ι (φ t)) (ι v) + spatialInner volume Ω (L₂ (φ t)) (L₁ v) = 0) →
      ι (φ 1) ≠ ψ := by
  intro Ω W ι L₁ L₂ ψ
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have := errataUnitOne_inner
    rw [show Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) (1 : ℝ) = ψ from rfl,
      h0, inner_zero_left] at this
    norm_num at this
  refine ⟨hψ_ne, fun φ hcont hlit heq1 ↦ ?_⟩
  have hφ_zero : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ t = 0 := fun t ht ↦ by
    have h := hlit t ht (φ t)
    simp only [L₁, L₂, zero_apply, spatialInner_zero_left, add_zero, neg_eq_zero,
      spatialInner_self_eq_zero] at h
    simpa [ι] using h
  have ht_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      convert h1 using 1
      ext n
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    simpa using tendsto_const_nhds.sub hinv
  have hmem_Ioo : ∀ n : ℕ, (1 : ℝ) - 1 / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    have hp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hp]; linarith
    exact ⟨by linarith, by linarith [div_pos zero_lt_one hp]⟩
  have hlim_zero : Tendsto (fun n : ℕ ↦ φ ((1 : ℝ) - 1 / ((n : ℝ) + 2))) atTop (nhds 0) := by
    have hconst : (fun n : ℕ ↦ φ ((1 : ℝ) - 1 / ((n : ℝ) + 2))) = fun _ ↦ 0 :=
      funext fun n ↦ hφ_zero _ (hmem_Ioo n)
    rw [hconst]
    exact tendsto_const_nhds
  have hlim_one : Tendsto (fun n : ℕ ↦ φ ((1 : ℝ) - 1 / ((n : ℝ) + 2))) atTop (nhds (φ 1)) :=
    (hcont.continuousWithinAt (right_mem_Icc.mpr zero_le_one)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
        (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hmem_Ioo n)))
  have hφ1 : φ 1 = 0 := tendsto_nhds_unique hlim_one hlim_zero
  apply hψ_ne
  rw [← heq1, hφ1, map_zero]

/-- **Erratum 2b witness (Section 3.2, Remark 1, Eq. (29) vs. Section 4.2 weak form display)**:
For the 1D linearized shallow water equations on `(0, 1)`, the weak solution and error space is
`W = H¹(0, 1) × H₀¹(0, 1)` (reflective/free boundary condition on surface elevation `η`, Dirichlet
condition on momentum `μ`). The affine elevation error `e = (x, 0) ∈ H¹(0, 1) × H₀¹(0, 1)`
satisfies `e₁ ∉ H₀¹(0, 1)` (its boundary trace is `(0, 1) ≠ (0, 0)`), so testing
Eq. (29) only against `v ∈ H₀¹(Ω)` fails to cover `v = e(·, t)`. -/
theorem exists_swe_error_outside_h01_witness :
    let e₁ : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := TauCeti.W1p.intervalCoord
    let e₂ : TauCeti.W1p0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := 0
    (e₁, e₂) ∈ (Set.univ :
        Set (TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ×
          TauCeti.W1p0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)) ∧
      e₁ ∉ TauCeti.w1p0Submodule volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := by
  intro e₁ e₂
  refine ⟨trivial, fun hmem ↦ ?_⟩
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one hmem
  dsimp only [e₁] at htr
  rw [TauCeti.W1p.intervalTraceL_intervalCoord] at htr
  have h2 := congrArg Prod.snd htr
  simp at h2

end ErrataCounterexamples

end Papers.arxiv_2111_09834

end
