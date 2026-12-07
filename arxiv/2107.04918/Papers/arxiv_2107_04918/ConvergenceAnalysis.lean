module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James V. Burke, Qiuying Lin, "Convergence
   of the Gradient Sampling Algorithm on Directionally Lipschitz Functions", arXiv:2107.04918,
   https://arxiv.org/abs/2107.04918. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04918.GradientSampling

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Convergence Analysis of the Gradient Sampling Algorithm

Formalizes the convergence theorems of Section 3 (`thm:convergence`, `cor:convergence1`, and
`cor:convergence2`, lines 1517–1780) of Burke and Lin (`arXiv:2107.04918`):

1. **Adapted GS sample processes & finite-prefix disintegration**: `StepSample`, `prefixMeasure`,
   `IsAdaptedGSRun`, `infinitePi_map_fin`, `prefixMeasure_succ_lintegral`, and
   `prefixMeasure_succ_apply`.
2. **Almost-sure non-termination in line `(ii)` and open-box visitation**:
   `ae_forall_active_sample_mem_D`, `exists_uniform_box_hit_prob`, and
   `ae_frequently_visit_ball_and_sample`.
3. **Main Convergence Theorem (`thm:convergence`)**: `gs_convergence_deterministic` and
   `gs_convergence_ae` (for `ε_opt = ν_opt = 0` and `θ_ε, θ_ν ∈ (0, 1)`), including exclusion
   of outcome `(c)` when `f` is locally Lipschitz.
4. **Positive-Tolerance and Fixed-Radius Corollaries (`cor:convergence1`, `cor:convergence2`)**:
   `gs_convergence_pos_tol_ae` (`0 < ε_opt, 0 < ν_opt`) and `gs_convergence_fixed_radius_ae`
   (`0 < ε_opt = ε_0, 0 = ν_opt = ν_0`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Pointwise ENNReal NNReal

namespace Papers.arxiv_2107_04918

/-! ### Adapted GS Runs and Finite-Prefix Product Measure Disintegration -/

section AdaptedRunsAndPrefixMeasure

/-- Single-iteration sample space `(Fin m → Metric.closedBall (0 : H) 1)` of unit-ball
directions. -/
abbrev StepSample (H : Type*) [NormedAddCommGroup H] (m : ℕ) :=
  Fin m → Metric.closedBall (0 : H) 1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Finite-horizon product probability measure on `Fin k → StepSample H m`. -/
@[expose]
noncomputable def prefixMeasure [MeasureSpace H] (m k : ℕ) :
    Measure (Fin k → StepSample H m) :=
  Measure.pi (fun _ : Fin k ↦ stepSampleMeasure m)

instance instIsProbabilityMeasurePrefix [MeasureSpace H] [BorelSpace H]
    [(volume : Measure H).IsAddHaarMeasure] (m k : ℕ) :
    IsProbabilityMeasure (prefixMeasure (H := H) m k) := by
  dsimp [prefixMeasure]; infer_instance

/-- Canonical zero-padded extension of a length-`k` sample prefix to `ℕ → StepSample H m`. -/
@[expose]
def extendPrefix (m k : ℕ) (u : Fin k → StepSample H m) : ℕ → StepSample H m :=
  fun n ↦ if h : n < k then u ⟨n, h⟩ else fun _ ↦ ⟨0, Metric.mem_closedBall_self zero_le_one⟩

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
lemma measurable_extendPrefix [MeasurableSpace H] (m k : ℕ) :
    Measurable (extendPrefix (H := H) m k) := by
  refine Measurable.of_eval fun n ↦ ?_
  dsimp [extendPrefix]
  split_ifs with h
  · exact measurable_pi_apply (⟨n, h⟩ : Fin k)
  · exact measurable_const

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
lemma extendPrefix_agree_of_restrict_eq {m k : ℕ} {u : Fin k → StepSample H m}
    {ω : ℕ → StepSample H m} (hu : (fun j : Fin k ↦ ω j.1) = u) :
    ∀ j < k, ω j = extendPrefix m k u j := by
  intro j hj
  simp [extendPrefix, hj, ← hu]

/-- An adapted random execution `ω ↦ R ω` of the Gradient Sampling Algorithm driven by the
i.i.d. sequence `ω : ℕ → StepSample H P.m`: each iteration's state `(active k, x k, eps k, nu k)`
is measurable and depends only on the first `k` sample tuples `ω 0, ..., ω (k - 1)`. -/
structure IsAdaptedGSRun [MeasurableSpace H] [BorelSpace H]
    {f : H → ℝ} {D : Set H} {P : GSParams H}
    (R : (ℕ → StepSample H P.m) → GSRun f D P) : Prop where
  driven : ∀ ω, (R ω).DrivenBy ω
  meas_x : ∀ k, Measurable (fun ω ↦ (R ω).x k)
  meas_eps : ∀ k, Measurable (fun ω ↦ (R ω).eps k)
  meas_nu : ∀ k, Measurable (fun ω ↦ (R ω).nu k)
  meas_active : ∀ k, MeasurableSet {ω | k ∈ (R ω).active}
  nonanticipating : ∀ k ω₁ ω₂, (∀ j < k, ω₁ j = ω₂ j) →
    (k ∈ (R ω₁).active ↔ k ∈ (R ω₂).active) ∧
    (R ω₁).x k = (R ω₂).x k ∧
    (R ω₁).eps k = (R ω₂).eps k ∧
    (R ω₁).nu k = (R ω₂).nu k

lemma IsAdaptedGSRun.prefix_congr [MeasurableSpace H] [BorelSpace H]
    {f : H → ℝ} {D : Set H} {P : GSParams H}
    {R : (ℕ → StepSample H P.m) → GSRun f D P} (hR : IsAdaptedGSRun R)
    {k : ℕ} {u : Fin k → StepSample H P.m} {ω : ℕ → StepSample H P.m}
    (hu : (fun j : Fin k ↦ ω j.1) = u) :
    (k ∈ (R ω).active ↔ k ∈ (R (extendPrefix P.m k u)).active) ∧
    (R ω).x k = (R (extendPrefix P.m k u)).x k ∧
    (R ω).eps k = (R (extendPrefix P.m k u)).eps k ∧
    (R ω).nu k = (R (extendPrefix P.m k u)).nu k :=
  hR.nonanticipating k ω (extendPrefix P.m k u) (extendPrefix_agree_of_restrict_eq hu)

lemma infinitePi_map_fin [MeasureSpace H] [BorelSpace H]
    [(volume : Measure H).IsAddHaarMeasure] (m k : ℕ) :
    (gsProductMeasure (H := H) m).map (fun ω (j : Fin k) ↦ ω j.1) = prefixMeasure m k := by
  let e : Finset.range k ≃ Fin k :=
    { toFun := fun i ↦ ⟨i.1, Finset.mem_range.1 i.2⟩
      invFun := fun j ↦ ⟨j.1, Finset.mem_range.2 j.2⟩
      left_inv := fun i ↦ by ext; rfl
      right_inv := fun j ↦ by ext; rfl }
  have hcomp : (fun (ω : ℕ → StepSample H m) (j : Fin k) ↦ ω j.1) =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ StepSample H m) e) ∘
        (Finset.range k).restrict := by
    ext ω j i
    dsimp [MeasurableEquiv.coe_piCongrLeft, e]
    rfl
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.piCongrLeft _ e).measurable
    (Finset.measurable_restrict _), gsProductMeasure_def]
  dsimp [prefixMeasure]
  rw [Measure.infinitePi_map_restrict]
  exact Measure.pi_map_piCongrLeft e (fun _ : Fin k ↦ stepSampleMeasure m)

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
lemma measurable_snoc [MeasurableSpace H] (m k : ℕ) :
    Measurable (fun p : (Fin k → StepSample H m) × StepSample H m ↦
      Fin.snoc (α := fun _ : Fin (k + 1) ↦ StepSample H m) p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.lastCases ?_ ?_ i
  · simpa using measurable_snd
  · intro j
    simpa [Function.comp_def] using
      (measurable_pi_apply (X := fun _ : Fin k ↦ StepSample H m) j).comp measurable_fst

lemma prefixMeasure_succ_lintegral [MeasureSpace H] [BorelSpace H]
    [(volume : Measure H).IsAddHaarMeasure] (m k : ℕ)
    {g : (Fin (k + 1) → StepSample H m) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ v, g v ∂(prefixMeasure (H := H) m (k + 1)) =
      ∫⁻ u : Fin k → StepSample H m,
        ∫⁻ z : StepSample H m, g (Fin.snoc u z) ∂(stepSampleMeasure (H := H) m)
        ∂(prefixMeasure (H := H) m k) := by
  let e := MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (k + 1) ↦ StepSample H m) (Fin.last k)
  have hmp : MeasurePreserving e (prefixMeasure m (k + 1))
      ((stepSampleMeasure m).prod (prefixMeasure m k)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ stepSampleMeasure m) (Fin.last k)
  have hsymm_eq : ∀ (z : StepSample H m) (u : Fin k → StepSample H m),
      e.symm (z, u) = Fin.snoc u z := by
    intro z u
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [e, MeasurableEquiv.piFinSuccAbove, Fin.snoc]
    · intro j
      simp [e, MeasurableEquiv.piFinSuccAbove, Fin.snoc]
  rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
  change ∫⁻ a, (g ∘ e.symm) a ∂((stepSampleMeasure m).prod (prefixMeasure m k)) = _
  rw [lintegral_prod_symm' _ (hg.comp e.symm.measurable)]
  refine lintegral_congr fun z ↦ lintegral_congr fun u ↦ ?_
  dsimp [Function.comp_def]
  rw [hsymm_eq]

lemma prefixMeasure_succ_apply [MeasureSpace H] [BorelSpace H]
    [(volume : Measure H).IsAddHaarMeasure] (m k : ℕ)
    {A : Set (Fin (k + 1) → StepSample H m)} (hA : MeasurableSet A) :
    prefixMeasure (H := H) m (k + 1) A =
      ∫⁻ u : Fin k → StepSample H m,
        stepSampleMeasure (H := H) m {z : StepSample H m | Fin.snoc u z ∈ A}
        ∂(prefixMeasure (H := H) m k) := by
  have h1 := prefixMeasure_succ_lintegral m k (measurable_one.indicator hA)
  rw [lintegral_indicator_one hA] at h1
  refine h1.trans (lintegral_congr fun u ↦ ?_)
  have hpre : (fun z ↦ A.indicator (1 : (Fin (k + 1) → StepSample H m) → ℝ≥0∞) (Fin.snoc u z)) =
      {z : StepSample H m | Fin.snoc u z ∈ A}.indicator 1 := by
    ext z; simp [Set.indicator]
  rw [hpre]
  exact lintegral_indicator_one
    (hA.preimage ((measurable_snoc m k).comp (measurable_const.prodMk measurable_id)))

end AdaptedRunsAndPrefixMeasure

/-! ### Almost-Sure Non-Termination in Line `(ii)` and Open-Box Visitation -/

section AlmostSureProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- With probability `1`, the GS Algorithm never terminates in line `(ii)` (i.e., at every
active iteration `k`, all `m` sampled points `x^{k,1}, ..., x^{k,m}` lie in `D`). -/
theorem ae_forall_active_sample_mem_D [MeasureSpace H] [BorelSpace H]
    [(volume : Measure H).IsAddHaarMeasure]
    {f : H → ℝ} {D : Set H} (hH : SatisfiesHypothesisH f D) {P : GSParams H}
    {R : (ℕ → StepSample H P.m) → GSRun f D P} (hR : IsAdaptedGSRun R) :
    ∀ᵐ ω ∂(gsProductMeasure (H := H) P.m), ∀ k i, k ∈ (R ω).active → (R ω).sample k i ∈ D := by
  rw [ae_all_iff]
  intro k
  rw [ae_all_iff]
  intro i
  let A : Set (Fin (k + 1) → StepSample H P.m) :=
    {v | let u : Fin k → StepSample H P.m := Fin.init v
      k ∈ (R (extendPrefix P.m k u)).active ∧
      (R (extendPrefix P.m k u)).x k +
        (R (extendPrefix P.m k u)).eps k • (v (Fin.last k) i).1 ∉ D}
  have hmeas_ext : Measurable (fun v : Fin (k + 1) → StepSample H P.m ↦
      extendPrefix P.m k (Fin.init v)) :=
    (measurable_extendPrefix P.m k).comp
      (Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc)
  have hmeas_act : MeasurableSet
      {v : Fin (k + 1) → StepSample H P.m | k ∈ (R (extendPrefix P.m k (Fin.init v))).active} :=
    hR.meas_active k |>.preimage hmeas_ext
  have hmeas_pt : Measurable (fun v : Fin (k + 1) → StepSample H P.m ↦
      (R (extendPrefix P.m k (Fin.init v))).x k +
        (R (extendPrefix P.m k (Fin.init v))).eps k • (v (Fin.last k) i).1) := by
    have hx := (hR.meas_x k).comp hmeas_ext
    have heps := (hR.meas_eps k).comp hmeas_ext
    have hz : Measurable (fun v : Fin (k + 1) → StepSample H P.m ↦ (v (Fin.last k) i).1) :=
      continuous_subtype_val.measurable.comp
        ((measurable_pi_apply i).comp (measurable_pi_apply (Fin.last k)))
    exact hx.add (heps.smul hz)
  have hA_meas : MeasurableSet A :=
    hmeas_act.inter (hH.isOpen_D.isClosed_compl.measurableSet.preimage hmeas_pt)
  have hsub : {ω : ℕ → StepSample H P.m | ¬ (k ∈ (R ω).active → (R ω).sample k i ∈ D)} ⊆
      (fun ω (j : Fin (k + 1)) ↦ ω j.1) ⁻¹' A := by
    intro ω hω
    push Not at hω
    obtain ⟨hact, hnotD⟩ := hω
    have hcongr := hR.prefix_congr (k := k) (u := Fin.init fun j : Fin (k + 1) ↦ ω j.1)
      (by ext j; rfl)
    refine ⟨hcongr.1.1 hact, ?_⟩
    rw [← hcongr.2.1, ← hcongr.2.2.1]
    have hsamp : (R ω).sample k i = (R ω).x k + (R ω).eps k • (ω k i).1 :=
      hR.driven ω k i hact
    simpa [hsamp] using hnotD
  rw [ae_iff]
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply (Measurable.of_eval fun j ↦ measurable_pi_apply j.1) hA_meas,
    infinitePi_map_fin, prefixMeasure_succ_apply P.m k hA_meas]
  have hzero_fiber : ∀ u : Fin k → StepSample H P.m,
      stepSampleMeasure (H := H) P.m {z : StepSample H P.m | Fin.snoc u z ∈ A} = 0 := by
    intro u
    dsimp [A]
    simp only [Fin.init_snoc, Fin.snoc_last]
    by_cases hact_u : k ∈ (R (extendPrefix P.m k u)).active
    · set Ru := R (extendPrefix P.m k u)
      have heps_ne : Ru.eps k ≠ 0 := (Ru.eps_pos k hact_u).ne'
      let S_bad : Set H := (Ru.eps k • ·) ⁻¹' ((-Ru.x k) +ᵥ Dᶜ)
      have hS_null : volume S_bad = 0 := by
        dsimp [S_bad]
        rw [Measure.addHaar_preimage_smul volume heps_ne, measure_vadd,
          hH.ae_mem_D, mul_zero]
      have hu_ball_null : unitBallUniformMeasure (H := H)
          {w : Metric.closedBall (0 : H) 1 | w.1 ∈ S_bad} = 0 := by
        rw [unitBallUniformMeasure_def]
        simp only [smul_apply, smul_eq_mul]
        have hemb : MeasurableEmbedding (Subtype.val : Metric.closedBall (0 : H) 1 → H) :=
          MeasurableEmbedding.subtype_coe measurableSet_closedBall
        rw [hemb.comap_apply]
        have hsub_S :
            Subtype.val '' {w : Metric.closedBall (0 : H) 1 | w.1 ∈ S_bad} ⊆ S_bad := by
          rintro _ ⟨w, hw, rfl⟩; exact hw
        rw [measure_mono_null hsub_S hS_null, mul_zero]
      let s_all : Fin P.m → Set (Metric.closedBall (0 : H) 1) :=
        fun j ↦ if j = i then {w | w.1 ∈ S_bad} else univ
      have hfiber_eq : {z : StepSample H P.m |
          k ∈ Ru.active ∧ Ru.x k + Ru.eps k • (z i).1 ∉ D} = Set.pi univ s_all := by
        ext z
        simp only [mem_ofPred_eq, hact_u, true_and, mem_univ_pi, s_all]
        refine ⟨fun hz j ↦ ?_, fun hall ↦ ?_⟩
        · by_cases hji : j = i
          · subst hji; simpa [S_bad, mem_vadd_set_iff_neg_vadd_mem] using hz
          · simp [hji]
        · have hi := hall i
          simpa [S_bad, mem_vadd_set_iff_neg_vadd_mem] using hi
      rw [hfiber_eq, stepSampleMeasure_def, Measure.pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [s_all, hu_ball_null])
    · have hemp : {z : StepSample H P.m |
          k ∈ (R (extendPrefix P.m k u)).active ∧
            (R (extendPrefix P.m k u)).x k +
              (R (extendPrefix P.m k u)).eps k • (z i).1 ∉ D} = ∅ := by
        ext z; simp [hact_u]
      rw [hemp, measure_empty]
  simp_rw [hzero_fiber]
  exact lintegral_zero

/-- Uniform positive lower bound on hitting a sample box `∏ i, Metric.ball (c i) r` when
`x ∈ Metric.ball cbar τ` and `epsMin ≤ ε ≤ epsMax`. -/
lemma exists_uniform_box_hit_prob [MeasureSpace H] [BorelSpace H]
    [(volume : Measure H).IsAddHaarMeasure] (m : ℕ)
    {epsMin epsMax : ℝ} (hepsMin : 0 < epsMin) (heps_le : epsMin ≤ epsMax)
    {cbar : H} {τ : ℝ} (_hτ : 0 < τ) (hτ_lt : τ < epsMin / 4)
    {c : Fin m → H} {r : ℝ} (hr : 0 < r)
    (hnear : ∀ i : Fin m, ∃ y₀ ∈ Metric.ball (c i) (r / 2), ‖y₀ - cbar‖ < epsMin / 2) :
    ∃ p₀ : ℝ≥0, 0 < p₀ ∧ p₀ < 1 ∧
      ∀ {x : H} {ε : ℝ}, x ∈ Metric.ball cbar τ → epsMin ≤ ε → ε ≤ epsMax →
        (p₀ : ℝ≥0∞) ≤ stepSampleMeasure (H := H) m
          {z : StepSample H m | ∀ i, x + ε • (z i).1 ∈ Metric.ball (c i) r} := by
  choose y₀ hy₀_ball hy₀_cbar using hnear
  let δw : ℝ := min (1 / 4) (r / (2 * epsMax))
  have hepsMax_pos : 0 < epsMax := lt_of_lt_of_le hepsMin heps_le
  have hδw_pos : 0 < δw := lt_min (by norm_num) (by positivity)
  have hδw_quarter : δw ≤ 1 / 4 := min_le_left _ _
  have hδw_r : δw ≤ r / (2 * epsMax) := min_le_right _ _
  let q₁ : ℝ≥0∞ :=
    (volume (Metric.closedBall (0 : H) 1))⁻¹ * volume (Metric.ball (0 : H) δw)
  have hq₁_pos : 0 < q₁ := by
    dsimp [q₁]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 measure_closedBall_lt_top.ne)
      (Metric.measure_ball_pos volume 0 hδw_pos).ne'
  have hq₁_le : q₁ ≤ 1 := by
    dsimp [q₁]
    have hsub : Metric.ball (0 : H) δw ⊆ Metric.closedBall (0 : H) 1 :=
      (Metric.ball_subset_ball (by linarith)).trans Metric.ball_subset_closedBall
    calc (volume (Metric.closedBall (0 : H) 1))⁻¹ * volume (Metric.ball (0 : H) δw)
          ≤ (volume (Metric.closedBall (0 : H) 1))⁻¹ * volume (Metric.closedBall (0 : H) 1) :=
            mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le
        _ ≤ 1 := ENNReal.inv_mul_le_one _
  let p₀ : ℝ≥0 := (q₁ ^ m / 2).toNNReal
  have hqm_pos : 0 < q₁ ^ m := pos_iff_ne_zero.2 (pow_ne_zero m hq₁_pos.ne')
  have hqm_le : q₁ ^ m ≤ 1 := pow_le_one' hq₁_le m
  have hp₀_eq : (p₀ : ℝ≥0∞) = q₁ ^ m / 2 :=
    ENNReal.coe_toNNReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.half_le_self.trans hqm_le))
  have hp₀_pos : 0 < p₀ := by
    rw [← ENNReal.coe_pos, hp₀_eq]
    exact ENNReal.div_pos hqm_pos.ne' (by norm_num)
  have hp₀_lt : p₀ < 1 := by
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_one, hp₀_eq]
    exact lt_of_le_of_lt (ENNReal.div_le_div_right hqm_le 2) (by norm_num)
  refine ⟨p₀, hp₀_pos, hp₀_lt, fun {x ε} hx heps_low heps_high ↦ ?_⟩
  have heps_pos : 0 < ε := lt_of_lt_of_le hepsMin heps_low
  let w₀ : Fin m → H := fun i ↦ ε⁻¹ • (y₀ i - x)
  have hw₀_norm (i : Fin m) : ‖w₀ i‖ ≤ 3 / 4 := by
    dsimp [w₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 heps_pos.le), ← div_eq_inv_mul,
      div_le_iff₀' heps_pos]
    have hx_dist : ‖cbar - x‖ < epsMin / 4 := by
      have hb := Metric.mem_ball.1 hx
      rw [dist_eq_norm, norm_sub_rev] at hb
      exact hb.trans hτ_lt
    have htri : ‖y₀ i - x‖ ≤ ‖y₀ i - cbar‖ + ‖cbar - x‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y₀ i - cbar) (cbar - x)
    nlinarith [hy₀_cbar i]
  let B_i (i : Fin m) : Set (Metric.closedBall (0 : H) 1) :=
    {w | w.1 ∈ Metric.ball (w₀ i) δw}
  have hB_meas (i : Fin m) : MeasurableSet (B_i i) :=
    measurableSet_ball.preimage continuous_subtype_val.measurable
  have hB_meas_val (i : Fin m) : unitBallUniformMeasure (H := H) (B_i i) = q₁ := by
    rw [unitBallUniformMeasure_def]
    simp only [smul_apply, smul_eq_mul, q₁]
    have hemb : MeasurableEmbedding (Subtype.val : Metric.closedBall (0 : H) 1 → H) :=
      MeasurableEmbedding.subtype_coe measurableSet_closedBall
    rw [hemb.comap_apply]
    have himg : Subtype.val '' B_i i = Metric.ball (w₀ i) δw := by
      ext z
      refine ⟨?_, fun hz ↦ ?_⟩
      · rintro ⟨w, hw, rfl⟩; exact hw
      · have hz_cb : z ∈ Metric.closedBall (0 : H) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right]
          rw [Metric.mem_ball, dist_eq_norm] at hz
          calc ‖z‖ = ‖(z - w₀ i) + w₀ i‖ := by abel_nf
            _ ≤ ‖z - w₀ i‖ + ‖w₀ i‖ := norm_add_le _ _
            _ ≤ δw + 3 / 4 := by linarith [hw₀_norm i]
            _ ≤ 1 := by linarith
        exact ⟨⟨z, hz_cb⟩, hz, rfl⟩
    rw [himg]
    congr 1
    simpa using measure_vadd volume (w₀ i) (Metric.ball (0 : H) δw)
  have hsub_box : Set.pi univ B_i ⊆
      {z : StepSample H m | ∀ i, x + ε • (z i).1 ∈ Metric.ball (c i) r} := by
    intro z hz i
    have hzi : (z i).1 ∈ Metric.ball (w₀ i) δw := hz i (mem_univ i)
    rw [Metric.mem_ball, dist_eq_norm] at hzi ⊢
    have hdecomp : (x + ε • (z i).1) - c i = ε • ((z i).1 - w₀ i) + (y₀ i - c i) := by
      dsimp [w₀]
      rw [smul_sub, smul_inv_smul₀ heps_pos.ne']
      abel
    have hy₀_dist : ‖y₀ i - c i‖ < r / 2 := by
      have hb := Metric.mem_ball.1 (hy₀_ball i)
      rwa [dist_eq_norm] at hb
    calc ‖(x + ε • (z i).1) - c i‖
          ≤ ‖ε • ((z i).1 - w₀ i)‖ + ‖y₀ i - c i‖ := by
              rw [hdecomp]; exact norm_add_le _ _
        _ = ε * ‖(z i).1 - w₀ i‖ + ‖y₀ i - c i‖ := by
              rw [norm_smul, Real.norm_of_nonneg heps_pos.le]
        _ ≤ epsMax * δw + ‖y₀ i - c i‖ := by
              gcongr
        _ ≤ epsMax * (r / (2 * epsMax)) + ‖y₀ i - c i‖ := by
              gcongr
        _ = r / 2 + ‖y₀ i - c i‖ := by field_simp [hepsMax_pos.ne']
        _ < r / 2 + r / 2 := add_lt_add_right hy₀_dist _
        _ = r := add_halves r
  calc (p₀ : ℝ≥0∞) ≤ q₁ ^ m := by
        rw [hp₀_eq]; exact ENNReal.half_le_self
    _ = stepSampleMeasure (H := H) m (Set.pi univ B_i) := by
        rw [stepSampleMeasure_def, Measure.pi_pi]
        simp [hB_meas_val]
    _ ≤ stepSampleMeasure (H := H) m
          {z : StepSample H m | ∀ i, x + ε • (z i).1 ∈ Metric.ball (c i) r} :=
        measure_mono hsub_box

private noncomputable def gsVisitCount {f : H → ℝ} {D : Set H} {P : GSParams H}
    (R : (ℕ → StepSample H P.m) → GSRun f D P) (K : ℕ)
    (cbar : H) (τ : ℝ) : (n : ℕ) → (Fin n → StepSample H P.m) → ℕ
  | 0, _ => 0
  | n + 1, v => gsVisitCount R K cbar τ n (Fin.init v) +
      @ite ℕ (K ≤ n ∧ (R (extendPrefix P.m n (Fin.init v))).x n ∈ Metric.ball cbar τ)
        (Classical.dec _) 1 0

private def gsMissPrefix {f : H → ℝ} {D : Set H} {P : GSParams H}
    (R : (ℕ → StepSample H P.m) → GSRun f D P) (K M : ℕ) (epsMin : ℝ)
    (cbar : H) (τ : ℝ) (c : Fin P.m → H) (r : ℝ) :
    (n : ℕ) → Set (Fin n → StepSample H P.m)
  | 0 => univ
  | n + 1 => {v | (fun j : Fin n ↦ v j.castSucc) ∈
        gsMissPrefix R K M epsMin cbar τ c r n ∧
      (M ≤ gsVisitCount R K cbar τ n (Fin.init v) ∨ n < K ∨
        let Rn := R (extendPrefix P.m n (Fin.init v))
        n ∈ Rn.active ∧ epsMin ≤ Rn.eps n ∧
        (Rn.x n ∈ Metric.ball cbar τ →
          ∃ i, Rn.x n + Rn.eps n • (v (Fin.last n) i).1 ∉ Metric.ball (c i) r))}

@[simp] private lemma gsVisitCount_zero {f : H → ℝ} {D : Set H} {P : GSParams H}
    (R : (ℕ → StepSample H P.m) → GSRun f D P) (K : ℕ)
    (cbar : H) (τ : ℝ) (v : Fin 0 → StepSample H P.m) :
    gsVisitCount R K cbar τ 0 v = 0 := rfl

@[simp] private lemma gsVisitCount_succ {f : H → ℝ} {D : Set H} {P : GSParams H}
    (R : (ℕ → StepSample H P.m) → GSRun f D P) (K : ℕ)
    (cbar : H) (τ : ℝ) (n : ℕ) (v : Fin (n + 1) → StepSample H P.m) :
    gsVisitCount R K cbar τ (n + 1) v = gsVisitCount R K cbar τ n (Fin.init v) +
      @ite ℕ (K ≤ n ∧ (R (extendPrefix P.m n (Fin.init v))).x n ∈ Metric.ball cbar τ)
        (Classical.dec _) 1 0 := rfl

@[simp] private lemma gsMissPrefix_zero {f : H → ℝ} {D : Set H} {P : GSParams H}
    (R : (ℕ → StepSample H P.m) → GSRun f D P) (K M : ℕ) (epsMin : ℝ)
    (cbar : H) (τ : ℝ) (c : Fin P.m → H) (r : ℝ) :
    gsMissPrefix R K M epsMin cbar τ c r 0 = univ := rfl

@[simp] private lemma gsMissPrefix_succ {f : H → ℝ} {D : Set H} {P : GSParams H}
    (R : (ℕ → StepSample H P.m) → GSRun f D P) (K M : ℕ) (epsMin : ℝ)
    (cbar : H) (τ : ℝ) (c : Fin P.m → H) (r : ℝ) (n : ℕ) :
    gsMissPrefix R K M epsMin cbar τ c r (n + 1) =
      {v | (fun j : Fin n ↦ v j.castSucc) ∈
          gsMissPrefix R K M epsMin cbar τ c r n ∧
        (M ≤ gsVisitCount R K cbar τ n (Fin.init v) ∨ n < K ∨
          let Rn := R (extendPrefix P.m n (Fin.init v))
          n ∈ Rn.active ∧ epsMin ≤ Rn.eps n ∧
          (Rn.x n ∈ Metric.ball cbar τ →
            ∃ i, Rn.x n + Rn.eps n • (v (Fin.last n) i).1 ∉ Metric.ball (c i) r))} := rfl

/-- For any rational parameters `(q_eps, cbar, q_τ, c, q_r)` satisfying the box-overlap condition,
almost surely if `R ω` remains active for all `k`, `(q_eps : ℝ) ≤ (R ω).eps k` eventually, and
`(R ω).x k ∈ Metric.ball cbar q_τ` infinitely often, then `(R ω).x k ∈ Metric.ball cbar q_τ` and
`∀ i, (R ω).sample k i ∈ Metric.ball (c i) q_r` infinitely often. -/
theorem ae_frequently_visit_ball_and_sample [MeasureSpace H] [BorelSpace H]
    [(volume : Measure H).IsAddHaarMeasure]
    {f : H → ℝ} {D : Set H} {P : GSParams H}
    {R : (ℕ → StepSample H P.m) → GSRun f D P} (hR : IsAdaptedGSRun R)
    {epsMin : ℝ} (hepsMin : 0 < epsMin) (heps_le : epsMin ≤ P.eps0)
    {cbar : H} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < epsMin / 4)
    {c : Fin P.m → H} {r : ℝ} (hr : 0 < r)
    (hnear : ∀ i : Fin P.m, ∃ y₀ ∈ Metric.ball (c i) (r / 2), ‖y₀ - cbar‖ < epsMin / 2) :
    ∀ᵐ ω ∂(gsProductMeasure (H := H) P.m),
      (∀ k, k ∈ (R ω).active) →
      (∃ K, ∀ k ≥ K, epsMin ≤ (R ω).eps k) →
      (∃ᶠ k in atTop, (R ω).x k ∈ Metric.ball cbar τ) →
      ∃ᶠ k in atTop,
        (R ω).x k ∈ Metric.ball cbar τ ∧ ∀ i, (R ω).sample k i ∈ Metric.ball (c i) r := by
  obtain ⟨p₀, hp₀_pos, hp₀_lt, hp₀_hit⟩ :=
    exists_uniform_box_hit_prob P.m hepsMin heps_le hτ hτ_lt hr hnear
  let α : ℝ≥0 := (1 - p₀)⁻¹
  have h1p_pos : (0 : ℝ≥0) < 1 - p₀ := tsub_pos_of_lt hp₀_lt
  have h1p_lt : 1 - p₀ < 1 := tsub_lt_self zero_lt_one hp₀_pos
  have hα_mul : (α : ℝ≥0∞) * ((1 - p₀ : ℝ≥0) : ℝ≥0∞) = 1 := by
    dsimp [α]
    rw [ENNReal.coe_inv h1p_pos.ne', ENNReal.inv_mul_cancel
      (ENNReal.coe_ne_zero.2 h1p_pos.ne') ENNReal.coe_ne_top]
  rw [eventually_iff_exists_mem]
  let BadK (K : ℕ) : Set (ℕ → StepSample H P.m) :=
    {ω | (∀ k ≥ K, k ∈ (R ω).active ∧ epsMin ≤ (R ω).eps k) ∧
      (∃ᶠ k in atTop, (R ω).x k ∈ Metric.ball cbar τ) ∧
      ∀ k ≥ K, (R ω).x k ∈ Metric.ball cbar τ →
        ∃ i, (R ω).sample k i ∉ Metric.ball (c i) r}
  have hBadK_null : ∀ K : ℕ, gsProductMeasure (H := H) P.m (BadK K) = 0 := by
    intro K
    let visitCount := gsVisitCount R K cbar τ
    have hvisit_meas : ∀ n : ℕ, Measurable (visitCount n) := by
      intro n
      induction n with
      | zero => exact measurable_const
      | succ n ih =>
        have hinit : Measurable (Fin.init : (Fin (n + 1) → StepSample H P.m) → _) :=
          Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc
        have hext : Measurable (fun v : Fin (n + 1) → StepSample H P.m ↦
            extendPrefix P.m n (Fin.init v)) :=
          (measurable_extendPrefix P.m n).comp hinit
        have hcond : MeasurableSet
            {v : Fin (n + 1) → StepSample H P.m |
              K ≤ n ∧ (R (extendPrefix P.m n (Fin.init v))).x n ∈ Metric.ball cbar τ} := by
          rw [Set.ofPred_and]
          exact (MeasurableSet.const _).inter
            (measurableSet_ball.preimage ((hR.meas_x n).comp hext))
        exact (ih.comp hinit).add (Measurable.ite hcond measurable_const measurable_const)
    have hA_bound_all : ∀ (M n : ℕ),
        gsProductMeasure (H := H) P.m
          ((fun ω (j : Fin n) ↦ ω j.1) ⁻¹'
            {u ∈ gsMissPrefix R K M epsMin cbar τ c r n | M ≤ visitCount n u}) ≤
          ((1 - p₀ : ℝ≥0) : ℝ≥0∞) ^ M := by
      intro M
      let MissPrefix := gsMissPrefix R K M epsMin cbar τ c r
      have hMiss_meas : ∀ n : ℕ, MeasurableSet (MissPrefix n) := by
        intro n
        induction n with
        | zero => exact MeasurableSet.univ
        | succ n ih =>
          have hinit : Measurable (Fin.init : (Fin (n + 1) → StepSample H P.m) → _) :=
            Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc
          have hext : Measurable (fun v : Fin (n + 1) → StepSample H P.m ↦
              extendPrefix P.m n (Fin.init v)) :=
            (measurable_extendPrefix P.m n).comp hinit
          have hM_m : MeasurableSet
              {v : Fin (n + 1) → StepSample H P.m | M ≤ visitCount n (Fin.init v)} :=
            measurableSet_Ici.preimage ((hvisit_meas n).comp hinit)
          have hact_m : MeasurableSet
              {v : Fin (n + 1) → StepSample H P.m |
                n ∈ (R (extendPrefix P.m n (Fin.init v))).active} :=
            (hR.meas_active n).preimage hext
          have heps_m : MeasurableSet
              {v : Fin (n + 1) → StepSample H P.m |
                epsMin ≤ (R (extendPrefix P.m n (Fin.init v))).eps n} :=
            measurableSet_Ici.preimage ((hR.meas_eps n).comp hext)
          have hx_ball_m : MeasurableSet
              {v : Fin (n + 1) → StepSample H P.m |
                (R (extendPrefix P.m n (Fin.init v))).x n ∈ Metric.ball cbar τ} :=
            measurableSet_ball.preimage ((hR.meas_x n).comp hext)
          have hbox_m : MeasurableSet
              {v : Fin (n + 1) → StepSample H P.m |
                ∃ i, (R (extendPrefix P.m n (Fin.init v))).x n +
                  (R (extendPrefix P.m n (Fin.init v))).eps n • (v (Fin.last n) i).1 ∉
                    Metric.ball (c i) r} := by
            rw [Set.ofPred_exists]
            refine MeasurableSet.iUnion fun i ↦ ?_
            have hpt_i : Measurable (fun v : Fin (n + 1) → StepSample H P.m ↦
                (R (extendPrefix P.m n (Fin.init v))).x n +
                  (R (extendPrefix P.m n (Fin.init v))).eps n • (v (Fin.last n) i).1) :=
              ((hR.meas_x n).comp hext).add (((hR.meas_eps n).comp hext).smul
                (continuous_subtype_val.measurable.comp
                  ((measurable_pi_apply i).comp (measurable_pi_apply (Fin.last n)))))
            exact measurableSet_ball.compl.preimage hpt_i
          have hstep_m : MeasurableSet
              {v : Fin (n + 1) → StepSample H P.m |
                let Rn := R (extendPrefix P.m n (Fin.init v))
                n ∈ Rn.active ∧ epsMin ≤ Rn.eps n ∧
                (Rn.x n ∈ Metric.ball cbar τ →
                  ∃ i, Rn.x n + Rn.eps n • (v (Fin.last n) i).1 ∉ Metric.ball (c i) r)} := by
            dsimp only
            simp only [imp_iff_not_or, Set.ofPred_and, Set.ofPred_or]
            exact hact_m.inter (heps_m.inter (hx_ball_m.compl.union hbox_m))
          dsimp [MissPrefix]
          rw [Set.ofPred_and, Set.ofPred_or]
          refine (ih.preimage hinit).inter (hM_m.union ?_)
          by_cases hnK : n < K
          · have huniv : {v : Fin (n + 1) → StepSample H P.m |
                n < K ∨
                let Rn := R (extendPrefix P.m n (Fin.init v))
                n ∈ Rn.active ∧ epsMin ≤ Rn.eps n ∧
                (Rn.x n ∈ Metric.ball cbar τ →
                  ∃ i, Rn.x n + Rn.eps n • (v (Fin.last n) i).1 ∉ Metric.ball (c i) r)} =
                univ := by
              ext v; simp [hnK]
            rw [huniv]; exact MeasurableSet.univ
          · have heq : {v : Fin (n + 1) → StepSample H P.m |
                n < K ∨
                let Rn := R (extendPrefix P.m n (Fin.init v))
                n ∈ Rn.active ∧ epsMin ≤ Rn.eps n ∧
                (Rn.x n ∈ Metric.ball cbar τ →
                  ∃ i, Rn.x n + Rn.eps n • (v (Fin.last n) i).1 ∉ Metric.ball (c i) r)} =
                {v |
                let Rn := R (extendPrefix P.m n (Fin.init v))
                n ∈ Rn.active ∧ epsMin ≤ Rn.eps n ∧
                (Rn.x n ∈ Metric.ball cbar τ →
                  ∃ i, Rn.x n + Rn.eps n • (v (Fin.last n) i).1 ∉ Metric.ball (c i) r)} := by
              ext v; simp [hnK]
            rw [heq]; exact hstep_m
      let Φ (n : ℕ) (u : Fin n → StepSample H P.m) : ℝ≥0∞ :=
        (MissPrefix n).indicator (fun w ↦ ((α : ℝ≥0∞) ^ min M (visitCount n w))) u
      have hΦ_meas (n : ℕ) : Measurable (Φ n) :=
        ((measurable_const.pow (measurable_const.min (hvisit_meas n)))).indicator (hMiss_meas n)
      have hΦ_bound : ∀ n : ℕ, ∫⁻ u, Φ n u ∂(prefixMeasure (H := H) P.m n) ≤ 1 := by
        intro n
        induction n with
        | zero =>
          dsimp [Φ, MissPrefix, visitCount]
          simp
        | succ n ih =>
          rw [prefixMeasure_succ_lintegral P.m n (hΦ_meas (n + 1))]
          refine (lintegral_mono fun u ↦ ?_).trans ih
          by_cases hu_miss : u ∈ MissPrefix n
          · by_cases hM_le : M ≤ visitCount n u
            · have hstep_eq : ∀ z : StepSample H P.m, Φ (n + 1) (Fin.snoc u z) = Φ n u := by
                intro z
                have hmem_s : Fin.snoc u z ∈ MissPrefix (n + 1) := by
                  dsimp [MissPrefix]
                  simp only [Fin.snoc_castSucc, Fin.init_snoc]
                  exact ⟨hu_miss, Or.inl hM_le⟩
                have hvc_ge : M ≤ visitCount (n + 1) (Fin.snoc u z) := by
                  dsimp [visitCount]
                  simp only [Fin.init_snoc]
                  exact hM_le.trans (Nat.le_add_right _ _)
                dsimp [Φ]
                rw [Set.indicator_of_mem hmem_s, Set.indicator_of_mem hu_miss,
                  Nat.min_eq_left hvc_ge, Nat.min_eq_left hM_le]
              simp_rw [hstep_eq]
              rw [lintegral_const, measure_univ, mul_one]
            · have hM_lt : visitCount n u < M := Nat.not_le.1 hM_le
              by_cases hnK : n < K
              · have hstep_eq : ∀ z : StepSample H P.m, Φ (n + 1) (Fin.snoc u z) = Φ n u := by
                  intro z
                  have hmem_s : Fin.snoc u z ∈ MissPrefix (n + 1) := by
                    dsimp [MissPrefix]
                    simp only [Fin.snoc_castSucc, Fin.init_snoc]
                    exact ⟨hu_miss, Or.inr (Or.inl hnK)⟩
                  have hvc_eq : visitCount (n + 1) (Fin.snoc u z) = visitCount n u := by
                    dsimp [visitCount]
                    simp [Nat.not_le.2 hnK]
                  dsimp [Φ]
                  rw [Set.indicator_of_mem hmem_s, Set.indicator_of_mem hu_miss, hvc_eq]
                simp_rw [hstep_eq]
                rw [lintegral_const, measure_univ, mul_one]
              · have hKn : K ≤ n := Nat.not_lt.1 hnK
                let Rn := R (extendPrefix P.m n u)
                by_cases hact_eps : n ∈ Rn.active ∧ epsMin ≤ Rn.eps n
                · by_cases hx_ball : Rn.x n ∈ Metric.ball cbar τ
                  · let Z_miss : Set (StepSample H P.m) :=
                      {z | ∃ i, Rn.x n + Rn.eps n • (z i).1 ∉ Metric.ball (c i) r}
                    have hZ_meas : MeasurableSet Z_miss := by
                      dsimp [Z_miss]
                      rw [Set.ofPred_exists]
                      refine MeasurableSet.iUnion fun i ↦ ?_
                      have hpt_i : Measurable (fun z : StepSample H P.m ↦
                          Rn.x n + Rn.eps n • (z i).1) :=
                        measurable_const.add (measurable_const.smul
                          (continuous_subtype_val.measurable.comp (measurable_pi_apply i)))
                      exact measurableSet_ball.compl.preimage hpt_i
                    have hZ_compl : Z_missᶜ =
                        {z : StepSample H P.m |
                          ∀ i, Rn.x n + Rn.eps n • (z i).1 ∈ Metric.ball (c i) r} := by
                      ext z; simp [Z_miss]
                    have hZ_le :
                        stepSampleMeasure (H := H) P.m Z_miss ≤ ((1 - p₀ : ℝ≥0) : ℝ≥0∞) := by
                      rw [← compl_compl Z_miss, prob_compl_eq_one_sub hZ_meas.compl,
                        ENNReal.coe_sub, ENNReal.coe_one, hZ_compl]
                      exact tsub_le_tsub_left
                        (hp₀_hit hx_ball hact_eps.2 (Rn.eps_le_eps0 n hact_eps.1)) 1
                    have hstep_eq : ∀ z : StepSample H P.m,
                        Φ (n + 1) (Fin.snoc u z) =
                          Z_miss.indicator (fun _ ↦ (α : ℝ≥0∞) ^ (visitCount n u + 1)) z := by
                      intro z
                      by_cases hz : ∃ i, Rn.x n + Rn.eps n • (z i).1 ∉ Metric.ball (c i) r
                      · have hmem_s : Fin.snoc u z ∈ MissPrefix (n + 1) := by
                          dsimp [MissPrefix]
                          simp only [Fin.snoc_castSucc, Fin.init_snoc, Fin.snoc_last]
                          exact ⟨hu_miss, Or.inr (Or.inr ⟨hact_eps.1, hact_eps.2, fun _ ↦ hz⟩)⟩
                        have hvc_s : visitCount (n + 1) (Fin.snoc u z) = visitCount n u + 1 := by
                          dsimp [visitCount]
                          have hx_b :
                              (R (extendPrefix P.m n u)).x n ∈ Metric.ball cbar τ := hx_ball
                          simp [hKn, hx_b]
                        dsimp [Φ]
                        rw [Set.indicator_of_mem hmem_s, Set.indicator_of_mem hz, hvc_s,
                          Nat.min_eq_right (Nat.succ_le_of_lt hM_lt)]
                      · have hnot_s : Fin.snoc u z ∉ MissPrefix (n + 1) := by
                          dsimp [MissPrefix]
                          simp only [Fin.snoc_castSucc, Fin.init_snoc, Fin.snoc_last]
                          rintro ⟨_, hM' | hnK' | ⟨_, _, h_imp⟩⟩
                          · exact hM_le hM'
                          · exact hnK hnK'
                          · exact hz (h_imp hx_ball)
                        dsimp [Φ]
                        rw [Set.indicator_of_notMem hnot_s, Set.indicator_of_notMem hz]
                    simp_rw [hstep_eq]
                    rw [lintegral_indicator_const hZ_meas, pow_succ',
                      mul_comm (α : ℝ≥0∞) ((α : ℝ≥0∞) ^ visitCount n u), mul_assoc]
                    calc (α : ℝ≥0∞) ^ visitCount n u *
                          ((α : ℝ≥0∞) * stepSampleMeasure (H := H) P.m Z_miss)
                          ≤ (α : ℝ≥0∞) ^ visitCount n u *
                              ((α : ℝ≥0∞) * ((1 - p₀ : ℝ≥0) : ℝ≥0∞)) :=
                            mul_le_mul_of_nonneg_left
                              (mul_le_mul_of_nonneg_left hZ_le bot_le) bot_le
                        _ = (α : ℝ≥0∞) ^ visitCount n u := by rw [hα_mul, mul_one]
                        _ = Φ n u := by
                            dsimp [Φ]
                            rw [Set.indicator_of_mem hu_miss, Nat.min_eq_right hM_lt.le]
                  · have hstep_le : ∀ z : StepSample H P.m, Φ (n + 1) (Fin.snoc u z) ≤ Φ n u := by
                      intro z
                      by_cases hmem_s : Fin.snoc u z ∈ MissPrefix (n + 1)
                      · have hvc_eq : visitCount (n + 1) (Fin.snoc u z) = visitCount n u := by
                          dsimp [visitCount]
                          have hx_nb :
                              (R (extendPrefix P.m n u)).x n ∉ Metric.ball cbar τ := hx_ball
                          simp [hx_nb]
                        dsimp [Φ]
                        rw [Set.indicator_of_mem hmem_s, Set.indicator_of_mem hu_miss, hvc_eq]
                      · dsimp [Φ]
                        rw [Set.indicator_of_notMem hmem_s]
                        exact bot_le
                    calc ∫⁻ z, Φ (n + 1) (Fin.snoc u z) ∂(stepSampleMeasure (H := H) P.m)
                          ≤ ∫⁻ _, Φ n u ∂(stepSampleMeasure (H := H) P.m) :=
                            lintegral_mono hstep_le
                        _ = Φ n u := by rw [lintegral_const, measure_univ, mul_one]
                · have hstep_zero : ∀ z : StepSample H P.m, Φ (n + 1) (Fin.snoc u z) = 0 := by
                    intro z
                    have hnot_s : Fin.snoc u z ∉ MissPrefix (n + 1) := by
                      dsimp [MissPrefix]
                      simp only [Fin.snoc_castSucc, Fin.init_snoc]
                      rintro ⟨_, hM' | hnK' | ⟨ha, he, _⟩⟩
                      · exact hM_le hM'
                      · exact hnK hnK'
                      · exact hact_eps ⟨ha, he⟩
                    dsimp [Φ]
                    rw [Set.indicator_of_notMem hnot_s]
                  simp_rw [hstep_zero]
                  rw [lintegral_zero]
                  exact bot_le
          · have hstep_zero : ∀ z : StepSample H P.m, Φ (n + 1) (Fin.snoc u z) = 0 := by
              intro z
              have hnot_s : Fin.snoc u z ∉ MissPrefix (n + 1) := by
                dsimp [MissPrefix]
                simp only [Fin.snoc_castSucc, Fin.init_snoc]
                exact fun h ↦ hu_miss h.1
              dsimp [Φ]
              rw [Set.indicator_of_notMem hnot_s]
            simp_rw [hstep_zero]
            rw [lintegral_zero]
            exact bot_le
      intro n
      have hset_meas : MeasurableSet {u ∈ MissPrefix n | M ≤ visitCount n u} :=
        (hMiss_meas n).inter (measurableSet_Ici.preimage (hvisit_meas n))
      have hproj_meas : Measurable (fun (ω : ℕ → StepSample H P.m) (j : Fin n) ↦ ω j.1) :=
        Measurable.of_eval fun j : Fin n ↦ measurable_pi_apply j.1
      rw [← Measure.map_apply hproj_meas hset_meas, infinitePi_map_fin]
      have hα_ge1 : (1 : ℝ≥0∞) ≤ (α : ℝ≥0∞) := by
        dsimp [α]; rw [ENNReal.coe_inv h1p_pos.ne', ENNReal.one_le_inv]
        exact ENNReal.coe_le_one_iff.2 h1p_lt.le
      have hsub_ge : {u ∈ MissPrefix n | M ≤ visitCount n u} ⊆
          {u | ((α : ℝ≥0∞) ^ M) ≤ Φ n u} := by
        intro u hu
        dsimp [Φ]
        rw [Set.indicator_of_mem hu.1, Nat.min_eq_left hu.2]
      have hmarkov :=
        mul_meas_ge_le_lintegral (μ := prefixMeasure (H := H) P.m n) (hΦ_meas n) ((α : ℝ≥0∞) ^ M)
      have hle1 : ((α : ℝ≥0∞) ^ M) * prefixMeasure (H := H) P.m n
          {u ∈ MissPrefix n | M ≤ visitCount n u} ≤ 1 :=
        (mul_le_mul_of_nonneg_left (measure_mono hsub_ge) bot_le).trans
          (hmarkov.trans (hΦ_bound n))
      have hpow_mul : (((1 - p₀ : ℝ≥0) : ℝ≥0∞) ^ M) * ((α : ℝ≥0∞) ^ M) = 1 := by
        rw [← mul_pow, mul_comm, hα_mul, one_pow]
      calc prefixMeasure (H := H) P.m n {u ∈ MissPrefix n | M ≤ visitCount n u}
            = (((1 - p₀ : ℝ≥0) : ℝ≥0∞) ^ M) *
                (((α : ℝ≥0∞) ^ M) *
                  prefixMeasure (H := H) P.m n {u ∈ MissPrefix n | M ≤ visitCount n u}) := by
                rw [← mul_assoc, hpow_mul, one_mul]
          _ ≤ (((1 - p₀ : ℝ≥0) : ℝ≥0∞) ^ M) * 1 :=
                mul_le_mul_of_nonneg_left hle1 bot_le
          _ = ((1 - p₀ : ℝ≥0) : ℝ≥0∞) ^ M := mul_one _
    let A_n (M n : ℕ) : Set (ℕ → StepSample H P.m) :=
      (fun ω (j : Fin n) ↦ ω j.1) ⁻¹'
        {u ∈ gsMissPrefix R K M epsMin cbar τ c r n | M ≤ visitCount n u}
    have hA_mono (M : ℕ) : Monotone (A_n M) := by
      refine monotone_nat_of_le_succ fun n ω hω ↦ ?_
      have hω1 : (fun j : Fin n ↦ ω j.1) ∈ gsMissPrefix R K M epsMin cbar τ c r n := hω.1
      have hω2 : M ≤ visitCount n (fun j : Fin n ↦ ω j.1) := hω.2
      refine ⟨?_, ?_⟩
      · simp only [gsMissPrefix_succ, mem_ofPred_eq]
        exact ⟨hω1, Or.inl hω2⟩
      · dsimp [visitCount]
        exact hω2.trans (Nat.le_add_right _ _)
    let E_M (M : ℕ) : Set (ℕ → StepSample H P.m) := ⋃ n : ℕ, A_n M n
    have hEM_bound (M : ℕ) :
        gsProductMeasure (H := H) P.m (E_M M) ≤ ((1 - p₀ : ℝ≥0) : ℝ≥0∞) ^ M := by
      dsimp [E_M]
      rw [(hA_mono M).measure_iUnion]
      exact iSup_le (hA_bound_all M)
    have hBadK_sub : BadK K ⊆ ⋂ M : ℕ, E_M M := by
      intro ω hω
      obtain ⟨hact_eps_all, hfreq, hmiss_all⟩ := hω
      rw [mem_iInter]
      intro M
      have hinf_visits : {k : ℕ | K ≤ k ∧ (R ω).x k ∈ Metric.ball cbar τ}.Infinite := by
        have h1 := hfreq.and_eventually (eventually_ge_atTop K)
        have h2 : {k : ℕ | (R ω).x k ∈ Metric.ball cbar τ ∧ K ≤ k}.Infinite :=
          Nat.frequently_atTop_iff_infinite.1 h1
        exact Set.Infinite.mono
          (fun k hk ↦ ⟨hk.2, hk.1⟩ :
            {k : ℕ | (R ω).x k ∈ Metric.ball cbar τ ∧ K ≤ k} ⊆
              {k : ℕ | K ≤ k ∧ (R ω).x k ∈ Metric.ball cbar τ}) h2
      obtain ⟨S, hS_sub, hS_card⟩ := hinf_visits.exists_subset_card_eq M
      let N₀ : ℕ := S.sup id + 1
      refine mem_iUnion.2 ⟨N₀, ?_, ?_⟩
      · have hmiss_all_n : ∀ n : ℕ,
            (fun j : Fin n ↦ ω j.1) ∈ gsMissPrefix R K M epsMin cbar τ c r n := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            simp only [gsMissPrefix_succ, mem_ofPred_eq]
            refine ⟨ih, Or.inr ?_⟩
            by_cases hnK : n < K
            · exact Or.inl hnK
            · right
              have hKn : K ≤ n := Nat.not_lt.1 hnK
              have hcongr := hR.prefix_congr (k := n)
                (u := Fin.init fun j : Fin (n + 1) ↦ ω j.1) (by ext j; rfl)
              obtain ⟨hact_n, heps_n⟩ := hact_eps_all n hKn
              refine ⟨hcongr.1.1 hact_n, ?_, fun hx_ball ↦ ?_⟩
              · rw [← hcongr.2.2.1]; exact heps_n
              · rw [← hcongr.2.1] at hx_ball
                obtain ⟨i, hnot_ball⟩ := hmiss_all n hKn hx_ball
                refine ⟨i, ?_⟩
                rw [← hcongr.2.1, ← hcongr.2.2.1]
                have hsamp : (R ω).sample n i = (R ω).x n + (R ω).eps n • (ω n i).1 :=
                  hR.driven ω n i hact_n
                simpa [hsamp] using hnot_ball
        exact hmiss_all_n N₀
      · have hS_le_N₀ : S.card ≤ visitCount N₀ (fun j : Fin N₀ ↦ ω j.1) := by
          have hgen : ∀ m ≤ N₀,
              (S.filter (fun k ↦ k < m)).card ≤ visitCount m (fun j : Fin m ↦ ω j.1) := by
            intro m hm
            induction m with
            | zero => dsimp [visitCount]; simp
            | succ m ih =>
              have hfilt : S.filter (fun k ↦ k < m + 1) =
                  if m ∈ S then insert m (S.filter (fun k ↦ k < m))
                  else S.filter (fun k ↦ k < m) := by
                ext k
                simp only [Finset.mem_filter, Nat.lt_succ_iff]
                by_cases hmS : m ∈ S
                · simp only [hmS, ↓reduceIte, Finset.mem_insert, Finset.mem_filter]
                  refine ⟨fun ⟨hkS, hle⟩ ↦ ?_, ?_⟩
                  · rcases eq_or_lt_of_le hle with rfl | hlt
                    · exact Or.inl rfl
                    · exact Or.inr ⟨hkS, hlt⟩
                  · rintro (rfl | ⟨hkS, hlt⟩)
                    · exact ⟨hmS, le_rfl⟩
                    · exact ⟨hkS, Nat.le_of_lt hlt⟩
                · simp only [hmS, ↓reduceIte, Finset.mem_filter, and_congr_right_iff]
                  intro hkS
                  refine ⟨fun hle ↦ lt_of_le_of_ne hle ?_, Nat.le_of_lt⟩
                  rintro rfl
                  exact hmS hkS
              have hcongr := hR.prefix_congr (k := m)
                (u := Fin.init fun j : Fin (m + 1) ↦ ω j.1) (by ext j; rfl)
              dsimp [visitCount]
              split_ifs at hfilt with hmS
              · have hm_mem := hS_sub hmS
                have hcond : K ≤ m ∧
                    (R (extendPrefix P.m m (Fin.init fun j : Fin (m + 1) ↦ ω j.1))).x m ∈
                      Metric.ball cbar τ :=
                  ⟨hm_mem.1, by rw [← hcongr.2.1]; exact hm_mem.2⟩
                rw [hfilt, Finset.card_insert_of_notMem (by simp)]
                simp only [hcond]
                exact Nat.add_le_add_right (ih (Nat.le_of_succ_le hm)) 1
              · rw [hfilt]
                exact (ih (Nat.le_of_succ_le hm)).trans (Nat.le_add_right _ _)
          have hfilt_all : S.filter (fun k ↦ k < N₀) = S := by
            ext k; simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro hkS
            exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hkS)
          simpa [hfilt_all] using hgen N₀ le_rfl
        rwa [← hS_card]
    have hEM_inter_null : gsProductMeasure (H := H) P.m (⋂ M : ℕ, E_M M) = 0 := by
      refine le_antisymm ?_ bot_le
      refine ge_of_tendsto'
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.coe_lt_one_iff.2 h1p_lt))
        fun M ↦ ?_
      exact (measure_mono (iInter_subset E_M M)).trans (hEM_bound M)
    exact measure_mono_null hBadK_sub hEM_inter_null
  have hUnion_null : gsProductMeasure (H := H) P.m (⋃ K : ℕ, BadK K) = 0 :=
    measure_iUnion_null hBadK_null
  refine ⟨(⋃ K : ℕ, BadK K)ᶜ, compl_mem_ae_iff.2 hUnion_null, ?_⟩
  intro ω hω hall_act ⟨K, hK⟩ hfreq
  rw [mem_compl_iff, mem_iUnion] at hω
  push Not at hω
  rw [Filter.frequently_atTop]
  intro N
  have hnot_bad := hω (max K N)
  dsimp [BadK] at hnot_bad
  push Not at hnot_bad
  obtain ⟨k, hk_max, hxk, hi⟩ :=
    hnot_bad (fun k hk ↦ ⟨hall_act k, hK k ((le_max_left K N).trans hk)⟩) hfreq
  exact ⟨k, (le_max_right K N).trans hk_max, hxk, hi⟩

end AlmostSureProperties

end Papers.arxiv_2107_04918
