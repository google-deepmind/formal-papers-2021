module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paul Dommel and Alois Pichler, "Foundations of Multistage Stochastic Programming",
arXiv:2102.07464 (v2), https://arxiv.org/abs/2102.07464. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2102_07464.ValueFunctions

import Papers.arxiv_2102_07464.ConditionalEssInf

/-!
# Value Process Substitution and Terminal Boundary Identities

This module proves the substitution theorems connecting the measurable intermediate value
functions `stageLittleV` and `stageBigV` with conditional essential infima when evaluated along
measurable or nonanticipative control processes, together with the terminal boundary identity
$v_T = v$ (Eq. (4.10)) from Section 4.3 of Paul Dommel and Alois Pichler,
*Foundations of Multistage Stochastic Programming* (`arXiv:2102.07464v2`).

## Main declarations

- **Substitution identities (Eq. (4.11))**: `stageCondExpFun_subst`,
  `stageLittleV_comp_eq_familyEssInf`, `valueProcessLittle_eq_familyEssInf`,
  `stageBigV_comp_eq_familyEssInf`, `valueProcessBig_eq_familyEssInf`.
- **Terminal identity (Eq. (4.10))**: `stageLittleV_terminal`,
  `valueProcessLittle_terminal`.

## Source correspondence

Source file: `dynamicEquations2021Feb.tex` (`arXiv:2102.07464v2`,
Sections 4.2–4.3):

- Eq. (4.10): `stageLittleV_terminal`, `valueProcessLittle_terminal`.
- Eq. (4.11): `stageBigV_comp_eq_familyEssInf`, `valueProcessBig_eq_familyEssInf`.
-/

public section

namespace Papers.arxiv_2102_07464

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

private lemma tendsto_two_mul_min_rpow {C α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) : Tendsto (fun k : ℕ
    ↦ 2 * C * (min δ (1 / ((k : ℝ) + 1))) ^ α) atTop (𝓝 0) := by
  have hmin : Tendsto (fun k : ℕ ↦ min δ (1 / ((k : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun _ ↦ le_min hδ.le (by positivity)) (fun _ ↦ min_le_right _ _)
  simpa only [Real.zero_rpow hα.ne', mul_zero] using
    tendsto_const_nhds.mul (hmin.rpow_const (Or.inr hα.le))

private lemma exists_countable_ball_cover {d : ℕ} {ε : ℝ} (hε : 0 < ε) : ∃ q : ℕ → (Fin d → ℝ), ∀
    w : Fin d → ℝ, ∃ n : ℕ, dist w (q n) ≤ ε := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Fin d → ℝ)
  obtain ⟨q, hq_range⟩ := hD_count.exists_eq_range hD_dense.nonempty; refine ⟨q, fun w ↦ ?_⟩
  obtain ⟨y, hy_ball, hyD⟩ := hD_dense.inter_open_nonempty (Metric.ball w ε) Metric.isOpen_ball
    (Metric.nonempty_ball.mpr hε)
  obtain ⟨n, rfl⟩ := hq_range ▸ hyD
  exact ⟨n, by rw [dist_comm]; exact (Metric.mem_ball.mp hy_ball).le⟩
private lemma measure_null_of_strict_pos_setIntegral_le_zero {Ω : Type*} [MeasurableSpace Ω] {P :
    Measure Ω} {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf_int : IntegrableOn f S P)
    (hf_pos : ∀ ω ∈ S, 0 < f ω) (hf_le : ∫ ω in S, f ω ∂P ≤ 0) : P S = 0 := by
  have hnn : 0 ≤ᵐ[P.restrict S] f :=
    (ae_restrict_iff' hS).mpr (ae_of_all _ fun ω hω ↦ (hf_pos ω hω).le)
  have hzero : ∫ ω in S, f ω ∂P = 0 :=
    le_antisymm hf_le (setIntegral_nonneg hS fun ω hω ↦ (hf_pos ω hω).le)
  have hae_imp : ∀ᵐ ω ∂P, ω ∈ S → f ω = 0 :=
    (ae_restrict_iff' hS).mp ((integral_eq_zero_iff_of_nonneg_ae hnn hf_int).mp hzero)
  have hsub : S ⊆ {ω | ¬ (ω ∈ S → f ω = 0)} := fun ω hωS h ↦ (hf_pos ω hωS).ne' (h hωS)
  exact measure_mono_null hsub (ae_iff.mp hae_imp)

/-- Substitution lemma for the continuous jointly measurable version of `stageCondExpFun`:
evaluating `h_u(X_{:t}, g(X_{:t}))` equals `𝔼[v(X, g(X_{:t}), u_{t+1:T}(X)) | X_{:t}]` a.s. -/
theorem stageCondExpFun_subst {Ω : Type*} [mΩ : MeasurableSpace Ω] {T : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Fin (T + 1) → ℝ} (hX : Measurable X) {v : (Fin (T + 1) → ℝ)
    → (Fin (T + 1) → ℝ) → ℝ} {C α δ : ℝ} (hv_meas : Measurable (Function.uncurry v)) (hv_hold :
    IsLocallyHolderInU v C α δ) {t : ℕ} (ht : t ≤ T) {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)}
    (hu_meas : Measurable u) (hInt0 : Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix ht 0
    (suffixVec t ht (u (X ω))))) P) {g : (Fin (t + 1) → ℝ) → (Fin (t + 1) → ℝ)} (hg_meas :
    Measurable g) (hInt_g : Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix ht (g (prefixVec t ht
    (X ω))) (suffixVec t ht (u (X ω))))) P) {h_u : (Fin (t + 1) → ℝ) → (Fin (t + 1) → ℝ) → ℝ}
    (hh_meas : Measurable (Function.uncurry h_u)) (hh_mod : ∀ w, (fun x ↦ h_u x w) =ᵐ[prefixLaw P
    X t ht] stageCondExpFun P X v ht w u) (hh_hold : ∀ᵐ x ∂prefixLaw P X t ht, ∀ w₁ w₂, dist w₁ w₂
    ≤ δ → |h_u x w₁ - h_u x w₂| ≤ C * dist w₁ w₂ ^ α) : (fun ω ↦ h_u (prefixVec t ht (X ω)) (g
    (prefixVec t ht (X ω)))) =ᵐ[P] P[fun ω ↦ v (X ω) (concatPrefixSuffix ht (g (prefixVec t ht (X
    ω))) (suffixVec t ht (u (X ω)))) | processSigma X t ht] := by
  have hm_le : processSigma X t ht ≤ mΩ := processSigma_le X t ht hX
  let L : Ω → ℝ := fun ω ↦ h_u (prefixVec t ht (X ω)) (g (prefixVec t ht (X ω)))
  let F : Ω → ℝ := fun ω ↦ v (X ω)
    (concatPrefixSuffix ht (g (prefixVec t ht (X ω))) (suffixVec t ht (u (X ω))))
  let R : Ω → ℝ := P[F | processSigma X t ht]
  have hL_meas : Measurable[processSigma X t ht] L := (hh_meas.comp
    (measurable_id.prodMk hg_meas)).comp ((isNonanticipative_self X).prefix_measurable t ht)
  have hR_meas : Measurable[processSigma X t ht] R := stronglyMeasurable_condExp.measurable
  have hae_hold_P := ae_comp_prefixVec_of_ae_prefixLaw hX ht hh_hold
  have hstep (k : ℕ) : ∀ᵐ ω ∂P, |R ω - L ω| ≤ 2 * C * (min δ (1 / ((k : ℝ) + 1))) ^ α := by
    let ε : ℝ := min δ (1 / ((k : ℝ) + 1))
    have hε_pos : 0 < ε := lt_min hv_hold.2.2.1 (by positivity)
    have hε_le : ε ≤ δ := min_le_left _ _
    obtain ⟨q, hq_cov⟩ := exists_countable_ball_cover (d := t + 1) hε_pos
    let A : ℕ → Set Ω := fun n ↦ {ω | dist (g (prefixVec t ht (X ω))) (q n) ≤ ε}
    have hA_meas (n : ℕ) : MeasurableSet[processSigma X t ht] (A n) :=
      (((continuous_id.dist continuous_const).measurable.comp hg_meas).comp
        ((isNonanticipative_self X).prefix_measurable t ht)) measurableSet_Iic
    have hA_cov : ⋃ n, A n = Set.univ := by
      ext ω; simp only [mem_iUnion, mem_univ, iff_true]; exact hq_cov (g (prefixVec t ht (X ω)))
    have hE_null (E : Set Ω) (hE_m : MeasurableSet[processSigma X t ht] E) (sgn : ℝ)
        (hsgn : |sgn| = 1) (hpos : ∀ ω ∈ E, 2 * C * ε ^ α < sgn * (R ω - L ω)) : P E = 0 := by
      rw [show E = ⋃ n, E ∩ A n by rw [← inter_iUnion, hA_cov, inter_univ]]
      refine measure_iUnion_null fun n ↦ ?_
      let S := E ∩ A n; have hS_m := hE_m.inter (hA_meas n)
      let Fq : Ω → ℝ := fun ω ↦ v (X ω) (concatPrefixSuffix ht (q n) (suffixVec t ht (u (X ω))))
      have hFq_int := integrable_concatPrefixSuffix_of_localHolder hX hv_meas hv_hold ht hu_meas
        hInt0 (q n)
      have hae_hq : (fun ω ↦ h_u (prefixVec t ht (X ω)) (q n)) =ᵐ[P]
          P[Fq | processSigma X t ht] :=
        (ae_comp_prefixVec_of_ae_prefixLaw hX ht (hh_mod (q n))).mono fun ω hω ↦ by
          rw [hω, stageCondExpFun_comp_prefixVec, stageCondExpRV_def]
      have hhq_int : Integrable (fun ω ↦ h_u (prefixVec t ht (X ω)) (q n)) P :=
        (integrable_condExp : Integrable P[Fq | processSigma X t ht] P).congr hae_hq.symm
      have hL_int : IntegrableOn L S P := by
        refine (hhq_int.abs.add (integrable_const (C * ε ^ α))).integrableOn.mono'
          (hL_meas.mono hm_le le_rfl).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_of_ae hae_hold_P,
          (ae_restrict_iff' (hm_le _ hS_m)).mpr (ae_of_all _ inter_subset_right)] with ω hhold hωA
        rw [Real.norm_eq_abs, Pi.add_apply]; have hbd := hhold _ _ (hωA.trans hε_le)
        have hpow : C * dist (g (prefixVec t ht (X ω))) (q n) ^ α ≤ C * ε ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hωA hv_hold.1.le) hv_hold.2.1
        linarith [abs_sub_abs_le_abs_sub (L ω) (h_u (prefixVec t ht (X ω)) (q n))]
      have hR_on : IntegrableOn R S P := integrable_condExp.integrableOn
      have hmul_on : IntegrableOn (fun ω ↦ sgn * (R ω - L ω)) S P :=
        IntegrableOn.congr_fun ((hR_on.sub hL_int).const_mul sgn) (fun _ _ ↦ rfl) (hm_le _ hS_m)
      have hsub_on : IntegrableOn (fun ω ↦ sgn * (R ω - L ω) - 2 * C * ε ^ α) S P :=
        IntegrableOn.congr_fun (hmul_on.sub (integrable_const (2 * C * ε ^ α)).integrableOn)
          (fun _ _ ↦ rfl) (hm_le _ hS_m)
      have hc_int : IntegrableOn (fun _ : Ω ↦ C * ε ^ α) S P := (integrable_const _).integrableOn
      have hc_eq : ∫ _ in S, (C * ε ^ α) ∂P = (C * ε ^ α) * P.real S := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      have h1 : sgn * (∫ ω in S, F ω ∂P - ∫ ω in S, Fq ω ∂P) ≤ (C * ε ^ α) * P.real S := by
        rw [← integral_sub hInt_g.integrableOn hFq_int.integrableOn, ← integral_const_mul, ← hc_eq]
        refine setIntegral_mono_on ((hInt_g.sub hFq_int).const_mul sgn).integrableOn
          hc_int (hm_le _ hS_m) fun ω hωS ↦ ?_
        have hωA : dist (g (prefixVec t ht (X ω))) (q n) ≤ ε := hωS.2
        have hd : dist (concatPrefixSuffix ht (g (prefixVec t ht (X ω))) (suffixVec t ht (u (X ω))))
            (concatPrefixSuffix ht (q n) (suffixVec t ht (u (X ω)))) ≤ δ := by
          rw [dist_concatPrefixSuffix_left]; exact hωA.trans hε_le
        have hbd := hv_hold.2.2.2 (X ω) _ _ hd; rw [dist_concatPrefixSuffix_left] at hbd
        have hle := (le_abs_self _).trans_eq (abs_mul sgn (F ω - Fq ω)); rw [hsgn, one_mul] at hle
        exact hle.trans (hbd.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg hωA hv_hold.1.le) hv_hold.2.1))
      have h2 : sgn * (∫ ω in S, h_u (prefixVec t ht (X ω)) (q n) ∂P - ∫ ω in S, L ω ∂P) ≤
          (C * ε ^ α) * P.real S := by
        rw [← integral_sub hhq_int.integrableOn hL_int, ← integral_const_mul, ← hc_eq]
        refine setIntegral_mono_ae_restrict ((hhq_int.integrableOn.sub hL_int).const_mul sgn)
          hc_int ?_
        filter_upwards [ae_restrict_of_ae hae_hold_P,
          (ae_restrict_iff' (hm_le _ hS_m)).mpr (ae_of_all _ inter_subset_right)] with ω hhold hωA
        have hle : sgn * (h_u (prefixVec t ht (X ω)) (q n) - L ω) ≤
            |L ω - h_u (prefixVec t ht (X ω)) (q n)| := by
          have h := (le_abs_self _).trans_eq (abs_mul sgn (h_u (prefixVec t ht (X ω)) (q n) - L ω))
          rwa [hsgn, one_mul, abs_sub_comm] at h
        exact hle.trans ((hhold _ _ (hωA.trans hε_le)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg hωA hv_hold.1.le) hv_hold.2.1))
      have hmul : sgn * (∫ ω in S, R ω ∂P - ∫ ω in S, L ω ∂P) =
          sgn * (∫ ω in S, F ω ∂P - ∫ ω in S, Fq ω ∂P) +
            sgn * (∫ ω in S, h_u (prefixVec t ht (X ω)) (q n) ∂P - ∫ ω in S, L ω ∂P) := by
        rw [setIntegral_condExp hm_le hInt_g hS_m, ← setIntegral_condExp hm_le hFq_int hS_m,
          setIntegral_congr_ae (hm_le _ hS_m) (hae_hq.symm.mono fun ω h _ ↦ h)]; ring
      have hint_le : ∫ ω in S, (sgn * (R ω - L ω) - 2 * C * ε ^ α) ∂P ≤ 0 := by
        rw [integral_sub hmul_on (integrable_const _).integrableOn, integral_const_mul,
          integral_sub hR_on hL_int, setIntegral_const, smul_eq_mul]; linarith
      exact measure_null_of_strict_pos_setIntegral_le_zero (hm_le _ hS_m) hsub_on
        (fun ω hωS ↦ sub_pos.mpr (hpos ω hωS.1)) hint_le
    let E_gt : Set Ω := {ω | L ω + 2 * C * ε ^ α < R ω}
    let E_lt : Set Ω := {ω | R ω < L ω - 2 * C * ε ^ α}
    have hE_gt_null : P E_gt = 0 := hE_null E_gt ((Measurable.prodMk (m := processSigma X t ht)
      (hL_meas.add measurable_const) hR_meas) measurableSet_lt') 1 abs_one
      fun ω hω ↦ by dsimp [E_gt] at hω; linarith
    have hE_lt_null : P E_lt = 0 := hE_null E_lt ((Measurable.prodMk (m := processSigma X t ht)
      hR_meas (hL_meas.sub measurable_const)) measurableSet_lt') (-1) (by norm_num)
      fun ω hω ↦ by dsimp [E_lt] at hω; linarith
    have hae_gt : ∀ᵐ ω ∂P, R ω ≤ L ω + 2 * C * ε ^ α := ae_iff.mpr (by
      rwa [show {ω | ¬ R ω ≤ L ω + 2 * C * ε ^ α} = E_gt by ext ω; simp [E_gt]])
    have hae_lt : ∀ᵐ ω ∂P, L ω - 2 * C * ε ^ α ≤ R ω := ae_iff.mpr (by
      rwa [show {ω | ¬ L ω - 2 * C * ε ^ α ≤ R ω} = E_lt by
        ext ω; dsimp [E_lt]; constructor <;> intro h <;> linarith])
    filter_upwards [hae_gt, hae_lt] with ω h1 h2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  filter_upwards [ae_all_iff.mpr hstep] with ω hω
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_two_mul_min_rpow hv_hold.1 hv_hold.2.2.1) (Eventually.of_forall hω)))).symm
private lemma continuous_essInf_comp_eq_familyEssInf {S : Type*} [MeasurableSpace S] (μ : Measure
    S) [IsProbabilityMeasure μ] {d : ℕ} {ι : Type*} [Nonempty ι] {C α δ : ℝ} (hα : 0 < α) (hC : 0
    ≤ C) (hδ : 0 < δ) {W : (Fin d → ℝ) → S → ℝ} (hW_meas : ∀ w, Measurable (W w)) {WHat : S → (Fin
    d → ℝ) → ℝ} (hWHat_meas : Measurable (Function.uncurry WHat)) (hWHat_mod : ∀ w, (fun x ↦ WHat
    x w) =ᵐ[μ] W w) (hWHat_cont : ∀ x, Continuous (WHat x)) (hWHat_hold : ∀ᵐ x ∂μ, ∀ w₁ w₂, dist
    w₁ w₂ ≤ δ → |WHat x w₁ - WHat x w₂| ≤ C * dist w₁ w₂ ^ α) {G : ι → S → (Fin d → ℝ) → ℝ}
    (hG_meas : ∀ i, Measurable (Function.uncurry (G i))) (hG_cont : ∀ i x, Continuous (G i x))
    (hG_hold : ∀ i, ∀ᵐ x ∂μ, ∀ w₁ w₂, dist w₁ w₂ ≤ δ → |G i x w₁ - G i x w₂| ≤ C * dist w₁ w₂ ^ α)
    (hW_le : ∀ i w, W w ≤ᵐ[μ] fun x ↦ G i x w) (hle_W : ∀ w (Z : S → ℝ), Measurable Z → (∀ i, Z
    ≤ᵐ[μ] fun x ↦ G i x w) → Z ≤ᵐ[μ] W w) {g : S → (Fin d → ℝ)} (hg_meas : Measurable g) : ((fun x
    ↦ WHat x (g x)) =ᵐ[μ] familyEssInf μ (Set.range fun i x ↦ G i x (g x))) ∧ (∀ i : ι, (fun x ↦
    WHat x (g x)) ≤ᵐ[μ] fun x ↦ G i x (g x)) := by
  let F : ι → S → ℝ := fun i x ↦ G i x (g x)
  have hF_meas (i : ι) : Measurable (F i) := (hG_meas i).comp (measurable_id.prodMk hg_meas)
  have h_le_F (i : ι) : (fun x ↦ WHat x (g x)) ≤ᵐ[μ] F i := by
    have hq_le := ae_all_iff.mpr fun q : Fin d → ℚ ↦ by
      filter_upwards [hWHat_mod (ratVec q), hW_le i (ratVec q)] with x h1 h2; exact h1.le.trans h2
    filter_upwards [hq_le] with x hx; obtain ⟨r, hr_lim⟩ := exists_seq_ratVec_tendsto (g x)
    exact le_of_tendsto_of_tendsto ((hWHat_cont x).tendsto (g x) |>.comp hr_lim)
      ((hG_cont i x).tendsto (g x) |>.comp hr_lim) (Eventually.of_forall fun k ↦ hx (r k))
  have hL_F : ∃ L : S → ℝ, AEMeasurable L μ ∧ ∀ Z ∈ Set.range F, L ≤ᵐ[μ] Z :=
    ⟨fun x ↦ WHat x (g x), (hWHat_meas.comp (measurable_id.prodMk hg_meas)).aemeasurable,
      by rintro _ ⟨i, rfl⟩; exact h_le_F i⟩
  let fHat := familyEssInf μ (Set.range F)
  have hf_le : (fun x ↦ WHat x (g x)) ≤ᵐ[μ] fHat :=
    ae_le_familyEssInf (Set.range_nonempty F) (by rintro _ ⟨i, rfl⟩; exact (hF_meas i).aemeasurable)
      hL_F (hWHat_meas.comp (measurable_id.prodMk hg_meas)).aemeasurable
      (by rintro _ ⟨i, rfl⟩; exact h_le_F i)
  have hf_ge : fHat ≤ᵐ[μ] fun x ↦ WHat x (g x) := by
    have hstep (k : ℕ) :
        ∀ᵐ x ∂μ, fHat x ≤ WHat x (g x) + 2 * C * (min δ (1 / ((k : ℝ) + 1))) ^ α := by
      let ε : ℝ := min δ (1 / ((k : ℝ) + 1))
      have hε_pos : 0 < ε := lt_min hδ (by positivity); have hε_le : ε ≤ δ := min_le_left _ _
      obtain ⟨q, hq_cov⟩ := exists_countable_ball_cover (d := d) hε_pos
      let A : ℕ → Set S := fun n ↦ {x | dist (g x) (q n) ≤ ε}
      have hA_meas (n : ℕ) : MeasurableSet (A n) :=
        ((continuous_id.dist continuous_const).measurable.comp hg_meas) measurableSet_Iic
      have hA_cov : ⋃ n, A n = Set.univ := by
        ext x; simp only [mem_iUnion, mem_univ, iff_true]; exact hq_cov (g x)
      have hn_ae (n : ℕ) : ∀ᵐ x ∂μ, x ∈ A n → fHat x ≤ WHat x (g x) + 2 * C * ε ^ α := by
        let Z_n : S → ℝ := fun x ↦ if x ∈ A n then fHat x - C * ε ^ α else W (q n) x
        have hZ_n_le : Z_n ≤ᵐ[μ] W (q n) := by
          refine hle_W (q n) Z_n (Measurable.ite (hA_meas n)
            ((measurable_familyEssInf _ _).sub measurable_const) (hW_meas (q n))) fun i ↦ ?_
          filter_upwards [familyEssInf_ae_le
              (by rintro _ ⟨j, rfl⟩; exact (hF_meas j).aemeasurable) hL_F ⟨i, rfl⟩,
            hG_hold i, hW_le i (q n)] with x hfx hhold hwle
          by_cases hxA : x ∈ A n
          · simp only [Z_n, ite_eq_left hxA]
            have hbd := hhold (g x) (q n) ((hxA : dist (g x) (q n) ≤ ε).trans hε_le)
            have hpow : C * dist (g x) (q n) ^ α ≤ C * ε ^ α :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hxA hα.le) hC
            linarith [(abs_sub_le_iff.mp hbd).1, (hfx : fHat x ≤ G i x (g x))]
          · simpa only [Z_n, ite_eq_right hxA] using hwle
        filter_upwards [hZ_n_le, hWHat_mod (q n), hWHat_hold] with x hxZn hmod hxhold hxA
        have hx1 : fHat x - C * ε ^ α ≤ WHat x (q n) := by
          simpa only [Z_n, ite_eq_left hxA, hmod] using hxZn
        have hdist_le : dist (q n) (g x) ≤ ε := by rw [dist_comm]; exact hxA
        have hbd := hxhold (q n) (g x) (hdist_le.trans hε_le)
        have hpow : C * dist (q n) (g x) ^ α ≤ C * ε ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist_le hα.le) hC
        linarith [(abs_sub_le_iff.mp hbd).1]
      filter_upwards [ae_all_iff.mpr hn_ae] with x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp (by rw [hA_cov]; trivial : x ∈ ⋃ n, A n); exact hx n hn
    filter_upwards [ae_all_iff.mpr hstep] with x hx
    exact ge_of_tendsto (by simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_two_mul_min_rpow hα hδ) :
      Tendsto (fun k : ℕ ↦ WHat x (g x) + 2 * C * (min δ (1 / ((k : ℝ) + 1))) ^ α) atTop
        (𝓝 (WHat x (g x)))) (Eventually.of_forall hx)
  exact ⟨EventuallyLE.antisymm hf_le hf_ge, h_le_F⟩
private lemma familyEssInf_trim_comp_prefixVec {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {P :
    Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin (T + 1) → ℝ} (hX : Measurable X) {t : ℕ} (ht
    : t ≤ T) {ι : Type*} [Nonempty ι] (F : ι → (Fin (t + 1) → ℝ) → ℝ) (hF_meas : ∀ i, Measurable
    (F i)) (hL : ∃ L : (Fin (t + 1) → ℝ) → ℝ, AEMeasurable L (prefixLaw P X t ht) ∧ ∀ i, L
    ≤ᵐ[prefixLaw P X t ht] F i) : (fun ω ↦ familyEssInf (prefixLaw P X t ht) (Set.range F)
    (prefixVec t ht (X ω))) =ᵐ[P] familyEssInf (P.trim (processSigma_le X t ht hX)) (Set.range fun
    i ω ↦ F i (prefixVec t ht (X ω))) := by
  have hm := processSigma_le X t ht hX; let μ_t := prefixLaw P X t ht
  obtain ⟨L, hL_meas, hL_le⟩ := hL; let L' := hL_meas.mk L
  have hL'_meas : Measurable L' := hL_meas.measurable_mk
  have hL'_le : ∀ i, L' ≤ᵐ[μ_t] F i := fun i ↦ hL_meas.ae_eq_mk.symm.le.trans (hL_le i)
  have hZ_spec := isFamilyEssInf_trim hm (Set.range_nonempty _)
    (by rintro _ ⟨i, rfl⟩; exact ((hF_meas i).comp
      ((isNonanticipative_self X).prefix_measurable t ht)).aemeasurable)
    ⟨fun ω ↦ L' (prefixVec t ht (X ω)), (hL'_meas.comp
      ((isNonanticipative_self X).prefix_measurable t ht)).aemeasurable,
      by rintro _ ⟨i, rfl⟩; exact ae_comp_prefixVec_of_ae_prefixLaw hX ht (hL'_le i)⟩
  have hL'_ex :
      ∃ L₀ : (Fin (t + 1) → ℝ) → ℝ, AEMeasurable L₀ μ_t ∧ ∀ Z ∈ Set.range F, L₀ ≤ᵐ[μ_t] Z :=
    ⟨L', hL'_meas.aemeasurable, by rintro _ ⟨i, rfl⟩; exact hL'_le i⟩
  have hf_le_Z : (fun ω ↦ familyEssInf μ_t (Set.range F) (prefixVec t ht (X ω))) ≤ᵐ[P]
      familyEssInf (P.trim hm) (Set.range fun i ω ↦ F i (prefixVec t ht (X ω))) := by
    refine hZ_spec.2.2 _ ((measurable_familyEssInf _ _).comp
      ((isNonanticipative_self X).prefix_measurable t ht)).aemeasurable ?_
    rintro _ ⟨i, rfl⟩; exact ae_comp_prefixVec_of_ae_prefixLaw hX ht
      (familyEssInf_ae_le (by rintro _ ⟨j, rfl⟩; exact (hF_meas j).aemeasurable) hL'_ex ⟨i, rfl⟩)
  obtain ⟨gHat, hgHat_meas, hgHat_eq⟩ := doobDynkin_exists_measurable_comp_real.mp hZ_spec.1
  have hg_le_f : gHat ≤ᵐ[μ_t] familyEssInf μ_t (Set.range F) := by
    refine ae_le_familyEssInf (Set.range_nonempty F)
      (by rintro _ ⟨i, rfl⟩; exact (hF_meas i).aemeasurable) hL'_ex hgHat_meas.aemeasurable ?_
    rintro _ ⟨i, rfl⟩
    refine (ae_prefixLaw_iff hX ht (measurableSet_le hgHat_meas (hF_meas i))).mpr ?_
    filter_upwards [hZ_spec.2.1 _ ⟨i, rfl⟩] with ω hω; have hEq := congrFun hgHat_eq ω
    change familyEssInf (P.trim hm) (Set.range fun i ↦ F i ∘ fun ω ↦ prefixVec t ht (X ω)) ω ≤ _
      at hω
    rwa [hEq] at hω
  refine EventuallyLE.antisymm hf_le_Z ?_
  filter_upwards [ae_comp_prefixVec_of_ae_prefixLaw hX ht hg_le_f] with ω hω
  have hEq := congrFun hgHat_eq ω
  change familyEssInf (P.trim hm) (Set.range fun i ↦ F i ∘ fun ω ↦ prefixVec t ht (X ω)) ω ≤ _
  rwa [hEq]

section SubstitutionAndTerminal
variable {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω →
  Fin (T + 1) → ℝ} (hX : Measurable X) {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} {C α δ : ℝ}
  (hv_meas : Measurable (Function.uncurry v)) (hv_hold : IsLocallyHolderInU v C α δ) {𝒰 : Set
  ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))} (h𝒰_ne : 𝒰.Nonempty)
include hX hv_meas hv_hold h𝒰_ne

section StageSub
variable {t : ℕ} (ht : t ≤ T) (hInt0 : ∀ u ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix ht
  0 (suffixVec t ht (u (X ω))))) P) (hL0 : ∃ L : (Fin (t + 1) → ℝ) → ℝ, AEMeasurable L (prefixLaw
  P X t ht) ∧ ∀ u ∈ 𝒰, L ≤ᵐ[prefixLaw P X t ht] stageCondExpFun P X v ht 0 u)
include ht hInt0 hL0

/-- Substitution of a measurable prefix-dependent control `g(X_{:t})` into `stageLittleV` equals
the conditional essential infimum over `u ∈ 𝒰` of `𝔼[v(X, g(X_{:t}), u_{t+1:T}(X)) | X_{:t}]`. -/
theorem stageLittleV_comp_eq_familyEssInf (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u) {g : (Fin (t + 1) → ℝ)
    → (Fin (t + 1) → ℝ)} (hg_meas : Measurable g) (hInt_g : ∀ u ∈ 𝒰, Integrable (fun ω ↦ v (X ω)
    (concatPrefixSuffix ht (g (prefixVec t ht (X ω))) (suffixVec t ht (u (X ω))))) P) : (fun ω ↦
    stageLittleV P X v 𝒰 ht (prefixVec t ht (X ω)) (g (prefixVec t ht (X ω)))) =ᵐ[P] familyEssInf
    (P.trim (processSigma_le X t ht hX)) {Z | ∃ u ∈ 𝒰, Z = P[fun ω ↦ v (X ω) (concatPrefixSuffix
    ht (g (prefixVec t ht (X ω))) (suffixVec t ht (u (X ω)))) | processSigma X t ht]} := by
  classical
  have hm := processSigma_le X t ht hX; let μ_t := prefixLaw P X t ht
  have hhu : ∀ u : 𝒰, ∃ h_u : (Fin (t + 1) → ℝ) → (Fin (t + 1) → ℝ) → ℝ,
      Measurable (Function.uncurry h_u) ∧
      (∀ w, (fun x ↦ h_u x w) =ᵐ[μ_t] stageCondExpFun P X v ht w u.1) ∧
      (∀ x, Continuous (h_u x)) ∧
      (∀ᵐ x ∂μ_t, ∀ w₁ w₂, dist w₁ w₂ ≤ δ → |h_u x w₁ - h_u x w₂| ≤ C * dist w₁ w₂ ^ α) := by
    intro u
    have hbd : ∀ w₁ w₂, dist w₁ w₂ ≤ δ → ∀ᵐ x ∂μ_t, |stageCondExpFun P X v ht w₁ u.1 x -
        stageCondExpFun P X v ht w₂ u.1 x| ≤ C * dist w₁ w₂ ^ α :=
      fun _ _ hw ↦ stageCondExpFun_local_bound_ae hX hv_meas hv_hold ht (h𝒰_meas u.1 u.2)
        (hInt0 u.1 u.2) hw
    obtain ⟨h_u, hm_hu, hmod_hu, hcont_hu, hprop_hu⟩ :=
      exists_measurable_locallyHolder_version_of_local_ae_bound μ_t
        hv_hold.1 hv_hold.2.1 hv_hold.2.2.1 (fun w ↦ measurable_stageCondExpFun P X v ht w u.1) hbd
    exact ⟨h_u, hm_hu, hmod_hu, hcont_hu,
      (hprop_hu C α δ hv_hold.1 hv_hold.2.1 hv_hold.2.2.1 hbd).2⟩
  choose h_u hh_meas hh_mod hh_cont hh_hold using hhu; have hne : Nonempty 𝒰 := h𝒰_ne.to_subtype
  obtain ⟨heq_map, hle_F⟩ := continuous_essInf_comp_eq_familyEssInf μ_t
    hv_hold.1 hv_hold.2.1 hv_hold.2.2.1 (measurable_rawStageLittleV P X v 𝒰 ht)
    (measurable_stageLittleV P X v 𝒰 ht)
    (stageLittleV_ae_eq_rawStageLittleV hX hv_meas hv_hold h𝒰_ne h𝒰_meas ht hInt0 hL0)
    (continuous_stageLittleV P X v 𝒰 ht)
    (ae_forall_localHolder_stageLittleV hX hv_meas hv_hold h𝒰_ne h𝒰_meas ht hInt0 hL0)
    hh_meas hh_cont hh_hold
    (fun u w ↦ ((isFamilyEssInf_rawStageLittleV h𝒰_ne ht w
      (exists_lowerBound_stageCondExpFun_at_uPre hX hv_meas hv_hold h𝒰_meas ht hInt0 hL0 w)).ae_le
        ⟨u.1, u.2, rfl⟩).trans (hh_mod u w).symm.le)
    (fun w Z hZ hZu ↦ (isFamilyEssInf_rawStageLittleV h𝒰_ne ht w
      (exists_lowerBound_stageCondExpFun_at_uPre hX hv_meas hv_hold h𝒰_meas ht hInt0 hL0 w)).le_ae
        hZ.aemeasurable fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ (hZu ⟨u, hu⟩).trans (hh_mod ⟨u, hu⟩ w).le)
    hg_meas
  have htrim := familyEssInf_trim_comp_prefixVec hX ht (fun u : 𝒰 ↦ fun x ↦ h_u u x (g x))
    (fun u ↦ (hh_meas u).comp (measurable_id.prodMk hg_meas))
    ⟨fun x ↦ stageLittleV P X v 𝒰 ht x (g x),
      ((measurable_stageLittleV P X v 𝒰 ht).comp (measurable_id.prodMk hg_meas)).aemeasurable,
      hle_F⟩
  have hcongr_trim : familyEssInf (P.trim hm) (Set.range fun u : 𝒰 ↦ fun ω ↦
        h_u u (prefixVec t ht (X ω)) (g (prefixVec t ht (X ω)))) =ᵐ[P.trim hm]
      familyEssInf (P.trim hm) {Z | ∃ u ∈ 𝒰, Z = P[fun ω ↦ v (X ω)
          (concatPrefixSuffix ht (g (prefixVec t ht (X ω))) (suffixVec t ht (u (X ω)))) |
          processSigma X t ht]} := by
    let L : Ω → ℝ :=
      fun ω ↦ stageLittleV P X v 𝒰 ht (prefixVec t ht (X ω)) (g (prefixVec t ht (X ω)))
    have hmL : Measurable[processSigma X t ht] L := ((measurable_stageLittleV P X v 𝒰 ht).comp
      (measurable_id.prodMk hg_meas)).comp ((isNonanticipative_self X).prefix_measurable t ht)
    have hmu (u : 𝒰) : Measurable[processSigma X t ht]
        (fun ω ↦ h_u u (prefixVec t ht (X ω)) (g (prefixVec t ht (X ω)))) :=
      ((hh_meas u).comp (measurable_id.prodMk hg_meas)).comp
        ((isNonanticipative_self X).prefix_measurable t ht)
    have hsubst (u : 𝒰) :
        (fun ω ↦ h_u u (prefixVec t ht (X ω)) (g (prefixVec t ht (X ω)))) =ᵐ[P.trim hm]
          P[fun ω ↦ v (X ω) (concatPrefixSuffix ht (g (prefixVec t ht (X ω)))
            (suffixVec t ht (u.1 (X ω)))) | processSigma X t ht] := by
      have hs := stageCondExpFun_subst hX hv_meas hv_hold ht (h𝒰_meas u.1 u.2) (hInt0 u.1 u.2)
        hg_meas (hInt_g u.1 u.2) (hh_meas u) (hh_mod u) (hh_hold u)
      have hm2 : Measurable[processSigma X t ht] (P[fun ω ↦ v (X ω) (concatPrefixSuffix ht
          (g (prefixVec t ht (X ω))) (suffixVec t ht (u.1 (X ω)))) | processSigma X t ht]) :=
        stronglyMeasurable_condExp.measurable
      exact (ae_le_trim_of_aemeasurable hm (hmu u).aemeasurable hm2.aemeasurable hs.le).antisymm
        (ae_le_trim_of_aemeasurable hm hm2.aemeasurable (hmu u).aemeasurable hs.symm.le)
    refine familyEssInf_congr_ae (Set.range_nonempty _) (let ⟨u₀, hu₀⟩ := h𝒰_ne; ⟨_, u₀, hu₀, rfl⟩)
      (fun _ ⟨u, hEq⟩ ↦ hEq ▸ (hmu u).aemeasurable)
      (fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ stronglyMeasurable_condExp.measurable.aemeasurable)
      ⟨L, hmL.aemeasurable, fun _ ⟨u, hEq⟩ ↦ hEq ▸ ae_le_trim_of_aemeasurable hm hmL.aemeasurable
        (hmu u).aemeasurable (ae_comp_prefixVec_of_ae_prefixLaw hX ht (hle_F u))⟩
      (fun _ ⟨u, hEq⟩ ↦ ⟨_, ⟨u.1, u.2, rfl⟩, hEq ▸ hsubst u⟩)
      (fun _ ⟨u, hu, hEq⟩ ↦ ⟨_, ⟨⟨u, hu⟩, rfl⟩, hEq ▸ (hsubst ⟨u, hu⟩).symm⟩)
  exact EventuallyEq.trans (ae_comp_prefixVec_of_ae_prefixLaw hX ht heq_map)
    (htrim.trans (ae_eq_of_ae_eq_trim hcongr_trim))

/-- Substitution of a nonanticipative control process `U ◁ X` into `valueProcessLittle`:
`valueProcessLittle P X v 𝒰 ht U` agrees `P`-almost everywhere with the conditional essential
infimum over `u ∈ 𝒰` of `𝔼[v(X, U_{:t}, u_{t+1:T}(X)) | X_{:t}]`. -/
theorem valueProcessLittle_eq_familyEssInf (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u) {U : Ω → Fin (T + 1)
    → ℝ} (hU : IsNonanticipative U X) (hInt_U : ∀ u ∈ 𝒰, Integrable (fun ω ↦ v (X ω)
    (concatPrefixSuffix ht (prefixVec t ht (U ω)) (suffixVec t ht (u (X ω))))) P) :
    valueProcessLittle P X v 𝒰 ht U =ᵐ[P] familyEssInf (P.trim (processSigma_le X t ht hX)) {Z | ∃
    u ∈ 𝒰, Z = P[fun ω ↦ v (X ω) (concatPrefixSuffix ht (prefixVec t ht (U ω)) (suffixVec t ht (u
    (X ω)))) | processSigma X t ht]} := by
  obtain ⟨u₀, hu₀_na, rfl⟩ := isNonanticipative_iff_exists_nonanticipativePolicy.mp hU
  let g : (Fin (t + 1) → ℝ) → (Fin (t + 1) → ℝ) :=
    fun xPre ↦ prefixVec t ht (u₀ (concatPrefixSuffix ht xPre 0))
  have hg_meas : Measurable g := (measurable_prefixVec t ht).comp
    (hu₀_na.measurable.comp (measurable_concatPrefixSuffix_left ht 0))
  have hg_eq (ω : Ω) : prefixVec t ht (u₀ (X ω)) = g (prefixVec t ht (X ω)) :=
    prefixVec_nonanticipative_eq hu₀_na t ht (X ω)
  have heq := stageLittleV_comp_eq_familyEssInf hX hv_meas hv_hold h𝒰_ne ht hInt0 hL0 h𝒰_meas
    hg_meas fun u hu ↦ by simpa only [← hg_eq, Function.comp_apply] using hInt_U u hu
  refine EventuallyEq.trans (Eventually.of_forall fun ω ↦ ?_)
    (heq.trans (Eventually.of_forall fun ω ↦ ?_))
  · simp only [valueProcessLittle_def, Function.comp_apply, hg_eq]
  · simp_rw [← hg_eq]; rfl

/-- Substitution of a measurable strict-prefix control `g(X_{:t})` into `stageBigV` equals the
conditional essential infimum over `u ∈ 𝒰` of `stageLittleV(X_{:t}, g(X_{:t}), u_t(X_{:t}))`. -/
theorem stageBigV_comp_eq_familyEssInf (h𝒰_na : ∀ u ∈ 𝒰, IsNonanticipativePolicy u) (hL1 : ∃ L :
    (Fin (t + 1) → ℝ) → ℝ, AEMeasurable L (prefixLaw P X t ht) ∧ ∀ u ∈ 𝒰, L ≤ᵐ[prefixLaw P X t ht]
    fun x ↦ stageLittleV P X v 𝒰 ht x (snocPrefix 0 (policyStageFun t ht u x))) {g : (Fin (t + 1)
    → ℝ) → (Fin t → ℝ)} (hg_meas : Measurable g) : (fun ω ↦ stageBigV P X v 𝒰 ht (prefixVec t ht
    (X ω)) (g (prefixVec t ht (X ω)))) =ᵐ[P] familyEssInf (P.trim (processSigma_le X t ht hX)) {Z
    | ∃ u ∈ 𝒰, Z = fun ω ↦ stageLittleV P X v 𝒰 ht (prefixVec t ht (X ω)) (snocPrefix (g
    (prefixVec t ht (X ω))) (u (X ω) ⟨t, Nat.lt_succ_of_le ht⟩))} := by
  classical
  let μ_t := prefixLaw P X t ht; have hne : Nonempty 𝒰 := h𝒰_ne.to_subtype
  have h𝒰_meas : ∀ u ∈ 𝒰, Measurable u := fun u hu ↦ (h𝒰_na u hu).measurable
  let G : 𝒰 → (Fin (t + 1) → ℝ) → (Fin t → ℝ) → ℝ :=
    fun u x w ↦ stageLittleV P X v 𝒰 ht x (snocPrefix w (policyStageFun t ht u.1 x))
  have hG_meas (u : 𝒰) : Measurable (Function.uncurry (G u)) :=
    (measurable_stageLittleV P X v 𝒰 ht).comp (measurable_fst.prodMk (measurable_snocPrefix.comp
      (measurable_snd.prodMk ((measurable_policyStageFun (h𝒰_na u.1 u.2) t ht).comp
        measurable_fst))))
  have hae_hold := ae_forall_localHolder_stageLittleV hX hv_meas hv_hold h𝒰_ne h𝒰_meas ht hInt0 hL0
  have hG_hold (u : 𝒰) :
      ∀ᵐ x ∂μ_t, ∀ w₁ w₂, dist w₁ w₂ ≤ δ → |G u x w₁ - G u x w₂| ≤ C * dist w₁ w₂ ^ α := by
    filter_upwards [hae_hold] with x hx w₁ w₂ hw
    have hw' : dist (snocPrefix w₁ (policyStageFun t ht u.1 x))
        (snocPrefix w₂ (policyStageFun t ht u.1 x)) ≤ δ := by rwa [dist_snocPrefix_left]
    simpa only [G, dist_snocPrefix_left] using hx _ _ hw'
  obtain ⟨heq_map, hle_F⟩ := continuous_essInf_comp_eq_familyEssInf μ_t
    hv_hold.1 hv_hold.2.1 hv_hold.2.2.1 (measurable_rawStageBigV P X v 𝒰 ht)
    (measurable_stageBigV P X v 𝒰 ht)
    (stageBigV_ae_eq_rawStageBigV hX hv_meas hv_hold h𝒰_ne h𝒰_na ht hInt0 hL0 hL1)
    (continuous_stageBigV P X v 𝒰 ht)
    (ae_forall_localHolder_stageBigV hX hv_meas hv_hold h𝒰_ne h𝒰_na ht hInt0 hL0 hL1)
    hG_meas (fun u x ↦ (continuous_stageLittleV P X v 𝒰 ht x).comp (continuous_snocPrefix_left _))
    hG_hold
    (fun u w ↦ (isFamilyEssInf_rawStageBigV h𝒰_ne h𝒰_na ht w
      (exists_lowerBound_stageLittleV_at_uPre hX hv_meas hv_hold h𝒰_ne h𝒰_na ht hInt0 hL0 hL1
        w)).ae_le ⟨u.1, u.2, rfl⟩)
    (fun w Z hZ hZu ↦ (isFamilyEssInf_rawStageBigV h𝒰_ne h𝒰_na ht w
      (exists_lowerBound_stageLittleV_at_uPre hX hv_meas hv_hold h𝒰_ne h𝒰_na ht hInt0 hL0 hL1
        w)).le_ae hZ.aemeasurable fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ hZu ⟨u, hu⟩)
    hg_meas
  have htrim := familyEssInf_trim_comp_prefixVec hX ht (fun u : 𝒰 ↦ fun x ↦ G u x (g x))
    (fun u ↦ (hG_meas u).comp (measurable_id.prodMk hg_meas))
    ⟨fun x ↦ stageBigV P X v 𝒰 ht x (g x),
      ((measurable_stageBigV P X v 𝒰 ht).comp (measurable_id.prodMk hg_meas)).aemeasurable, hle_F⟩
  have hrange_eq :
      (Set.range fun u : 𝒰 ↦ fun ω ↦ G u (prefixVec t ht (X ω)) (g (prefixVec t ht (X ω)))) =
      {Z | ∃ u ∈ 𝒰, Z = fun ω ↦ stageLittleV P X v 𝒰 ht (prefixVec t ht (X ω))
        (snocPrefix (g (prefixVec t ht (X ω))) (u (X ω) ⟨t, Nat.lt_succ_of_le ht⟩))} := by
    ext Z; constructor
    · rintro ⟨⟨u, hu⟩, rfl⟩; exact ⟨u, hu, funext fun ω ↦ by
        simp only [G, policyStageFun_comp_prefixVec (h𝒰_na u hu) t ht]⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, funext fun ω ↦ by
        simp only [G, policyStageFun_comp_prefixVec (h𝒰_na u hu) t ht]⟩
  rw [hrange_eq] at htrim
  exact EventuallyEq.trans (ae_comp_prefixVec_of_ae_prefixLaw hX ht heq_map) htrim

/-- Substitution of a nonanticipative control process `U ◁ X` into `valueProcessBig`:
`valueProcessBig P X v 𝒰 ht U` agrees `P`-almost everywhere with the conditional essential infimum
over `u ∈ 𝒰` of `v_t(X_{:t}, U_{:t-1}, u_t(X))` (first dynamic equation Eq. (4.11)). -/
theorem valueProcessBig_eq_familyEssInf (h𝒰_na : ∀ u ∈ 𝒰, IsNonanticipativePolicy u) (hL1 : ∃ L :
    (Fin (t + 1) → ℝ) → ℝ, AEMeasurable L (prefixLaw P X t ht) ∧ ∀ u ∈ 𝒰, L ≤ᵐ[prefixLaw P X t ht]
    fun x ↦ stageLittleV P X v 𝒰 ht x (snocPrefix 0 (policyStageFun t ht u x))) {U : Ω → Fin (T +
    1) → ℝ} (hU : IsNonanticipative U X) : valueProcessBig P X v 𝒰 ht U =ᵐ[P] familyEssInf (P.trim
    (processSigma_le X t ht hX)) {Z | ∃ u ∈ 𝒰, Z = fun ω ↦ stageLittleV P X v 𝒰 ht (prefixVec t ht
    (X ω)) (snocPrefix (strictPrefixVec t ht (U ω)) (u (X ω) ⟨t, Nat.lt_succ_of_le ht⟩))} := by
  obtain ⟨u₀, hu₀_na, rfl⟩ := isNonanticipative_iff_exists_nonanticipativePolicy.mp hU
  let g : (Fin (t + 1) → ℝ) → (Fin t → ℝ) :=
    fun xPre ↦ strictPrefixVec t ht (u₀ (concatPrefixSuffix ht xPre 0))
  have hg_meas : Measurable g := (measurable_strictPrefixVec t ht).comp
    (hu₀_na.measurable.comp (measurable_concatPrefixSuffix_left ht 0))
  have hg_eq (ω : Ω) : strictPrefixVec t ht (u₀ (X ω)) = g (prefixVec t ht (X ω)) := by
    ext i; exact congrFun (prefixVec_nonanticipative_eq hu₀_na t ht (X ω))
      ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  have heq := stageBigV_comp_eq_familyEssInf hX hv_meas hv_hold h𝒰_ne ht hInt0 hL0 h𝒰_na hL1 hg_meas
  refine EventuallyEq.trans (Eventually.of_forall fun ω ↦ ?_)
    (heq.trans (Eventually.of_forall fun ω ↦ ?_))
  · simp only [valueProcessBig_def, Function.comp_apply, hg_eq]
  · simp_rw [← hg_eq]; rfl
end StageSub

/-- Terminal boundary identity for $v_T$ (Eq. (4.10)): at $t = T$,
`stageLittleV P X v 𝒰 le_rfl` agrees with `v` simultaneously for all control vectors `u`,
`P.map X`-almost everywhere. -/
theorem stageLittleV_terminal (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u) (hInt0 : ∀ u ∈ 𝒰, Integrable (fun
    ω ↦ v (X ω) (concatPrefixSuffix le_rfl 0 (suffixVec T le_rfl (u (X ω))))) P) (hL0 : ∃ L : (Fin
    (T + 1) → ℝ) → ℝ, AEMeasurable L (prefixLaw P X T le_rfl) ∧ ∀ u ∈ 𝒰, L ≤ᵐ[prefixLaw P X T
    le_rfl] stageCondExpFun P X v le_rfl 0 u) : ∀ᵐ x ∂P.map X, ∀ u : Fin (T + 1) → ℝ, stageLittleV
    P X v 𝒰 le_rfl x u = v x u := by
  have hpre_id : (fun ω ↦ prefixVec T le_rfl (X ω)) = X := funext fun ω ↦ prefixVec_self (X ω)
  have hlaw_eq : prefixLaw P X T le_rfl = P.map X := by rw [prefixLaw_def, hpre_id]
  have hconcat (w : Fin (T + 1) → ℝ) (suf : Fin (T - T) → ℝ) :
      concatPrefixSuffix le_rfl w suf = w :=
    funext fun i ↦ concatPrefixSuffix_apply_le le_rfl w suf (Nat.lt_succ_iff.mp i.2)
  have h_rat : ∀ᵐ x ∂prefixLaw P X T le_rfl, ∀ q : Fin (T + 1) → ℚ,
      stageLittleV P X v 𝒰 le_rfl x (ratVec q) = v x (ratVec q) := by
    rw [ae_all_iff]; intro q
    have hvq_meas : Measurable (fun x : Fin (T + 1) → ℝ ↦ v x (ratVec q)) :=
      hv_meas.comp (measurable_id.prodMk measurable_const)
    have hvq_sm : StronglyMeasurable[processSigma X T le_rfl] (fun ω ↦ v (X ω) (ratVec q)) := by
      rw [show (fun ω ↦ v (X ω) (ratVec q)) =
          (fun x ↦ v x (ratVec q)) ∘ (fun ω ↦ prefixVec T le_rfl (X ω)) from
        funext fun ω ↦ by rw [Function.comp_apply, prefixVec_self]]
      exact (hvq_meas.comp
        ((isNonanticipative_self X).prefix_measurable T le_rfl)).stronglyMeasurable
    have hce_eq (u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)) (hu : u ∈ 𝒰) :
        stageCondExpFun P X v le_rfl (ratVec q) u =ᵐ[prefixLaw P X T le_rfl]
          fun x ↦ v x (ratVec q) := by
      have hIntq : Integrable (fun ω ↦ v (X ω) (ratVec q)) P := by
        simpa only [hconcat] using integrable_concatPrefixSuffix_of_localHolder hX hv_meas hv_hold
          le_rfl (h𝒰_meas u hu) (hInt0 u hu) (ratVec q)
      have hset :
          MeasurableSet {x | stageCondExpFun P X v le_rfl (ratVec q) u x = v x (ratVec q)} :=
        (measurable_stageCondExpFun P X v le_rfl (ratVec q) u).stronglyMeasurable
          |>.measurableSet_eq_fun hvq_meas.stronglyMeasurable
      refine (ae_prefixLaw_iff hX le_rfl hset).mpr ?_; filter_upwards with ω
      rw [stageCondExpFun_comp_prefixVec, stageCondExpRV_def]; simp_rw [hconcat]
      rw [condExp_of_stronglyMeasurable (processSigma_le X T le_rfl hX) hvq_sm hIntq,
        prefixVec_self]
    have hEssq := isFamilyEssInf_rawStageLittleV h𝒰_ne le_rfl (ratVec q)
      (exists_lowerBound_stageCondExpFun_at_uPre hX hv_meas hv_hold h𝒰_meas le_rfl hInt0 hL0
        (ratVec q))
    have hraw_eq : rawStageLittleV P X v 𝒰 le_rfl (ratVec q) =ᵐ[prefixLaw P X T le_rfl]
        fun x ↦ v x (ratVec q) := EventuallyLE.antisymm
      (let ⟨u₀, hu₀⟩ := h𝒰_ne; (hEssq.ae_le ⟨u₀, hu₀, rfl⟩).trans (hce_eq u₀ hu₀).le)
      (hEssq.le_ae hvq_meas.aemeasurable fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ (hce_eq u hu).symm.le)
    exact (stageLittleV_ae_eq_rawStageLittleV hX hv_meas hv_hold h𝒰_ne h𝒰_meas le_rfl
      hInt0 hL0 (ratVec q)).trans hraw_eq
  rw [hlaw_eq] at h_rat; filter_upwards [h_rat] with x hx u
  obtain ⟨r, hr_lim⟩ := exists_seq_ratVec_tendsto u
  exact tendsto_nhds_unique (((continuous_stageLittleV P X v 𝒰 le_rfl x).tendsto u |>.comp
    hr_lim).congr fun k ↦ hx (r k)) ((hv_hold.continuous_u x).tendsto u |>.comp hr_lim)

/-- Terminal boundary identity for the value process $\boldsymbol{v}_T^U$ (Eq. (4.10)):
$\boldsymbol{v}_T^U = v(X, U)$ $P$-almost surely for any process `U`. -/
theorem valueProcessLittle_terminal (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u) (hInt0 : ∀ u ∈ 𝒰, Integrable
    (fun ω ↦ v (X ω) (concatPrefixSuffix le_rfl 0 (suffixVec T le_rfl (u (X ω))))) P) (hL0 : ∃ L :
    (Fin (T + 1) → ℝ) → ℝ, AEMeasurable L (prefixLaw P X T le_rfl) ∧ ∀ u ∈ 𝒰, L ≤ᵐ[prefixLaw P X T
    le_rfl] stageCondExpFun P X v le_rfl 0 u) (U : Ω → Fin (T + 1) → ℝ) : valueProcessLittle P X v
    𝒰 le_rfl U =ᵐ[P] fun ω ↦ v (X ω) (U ω) := by
  filter_upwards [ae_of_ae_map hX.aemeasurable
    (stageLittleV_terminal hX hv_meas hv_hold h𝒰_ne h𝒰_meas hInt0 hL0)] with ω hω
  rw [valueProcessLittle_def, prefixVec_self, prefixVec_self]; exact hω (U ω)
end SubstitutionAndTerminal
end
end Papers.arxiv_2102_07464
