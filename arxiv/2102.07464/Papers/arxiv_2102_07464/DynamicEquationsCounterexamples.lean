module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paul Dommel and Alois Pichler, "Foundations of Multistage Stochastic Programming",
arXiv:2102.07464 (v2), https://arxiv.org/abs/2102.07464. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2102_07464.DynamicEquations

/-!
# Corollary 4.11 Sharpness Counterexamples and Intended-Domain Witness

This module provides the sharpness counterexamples and positive intended-domain witness for
Corollary 4.11 of Paul Dommel and Alois Pichler,
*Foundations of Multistage Stochastic Programming* (`arXiv:2102.07464v2`, Section 4.3).

## Main declarations

- **Sharpness counterexamples (Corollary 4.11)**:
  `not_corDynamic_bigV_le_of_not_isDecomposable` (a $T = 2$ deterministic counterexample
  showing $\boldsymbol{V}_1^u < \mathrm{ess\,inf}_{u' \in \mathcal{U},\,
  u'_{:0} = u_{:0}} \mathbb{E}[\boldsymbol{V}_2^{u'} \mid X_{:1}]$ without decomposability),
  `not_corDynamic_littleV_le_of_not_isDecomposable` (a $T = 1$ deterministic counterexample
  showing $\boldsymbol{v}_0^u < \mathbb{E}[\mathrm{ess\,inf}_{u' \in \mathcal{U},\,
  u'_{:0} = u_{:0}} \boldsymbol{v}_1^{u'} \mid X_0]$ without decomposability).
- **Intended-domain witness**: `corDynamic_witness_bernoulli` (unconditional non-degenerate
  $T = 1$ Bernoulli witness satisfying all hypotheses of `corDynamic_bigV_eq_of_isTailDecomposable`
  and `corDynamic_littleV_eq_of_isTailDecomposable` at stage $t = 0$).

## Source correspondence

Source file: `dynamicEquations2021Feb.tex` (`arXiv:2102.07464v2`,
Section 4.3, Corollary 4.11).
-/

public section

namespace Papers.arxiv_2102_07464

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

section PrivateHelpers

private lemma dirac_unit_ae_eq {f g : Unit → ℝ} (h : f =ᵐ[Measure.dirac ()] g) :
    f () = g () := by
  rw [Filter.EventuallyEq, ae_dirac_eq] at h
  exact h

private lemma measurable_absCoord1 {T : ℕ} (hT : 1 ≤ T) :
    Measurable (Function.uncurry
      (fun (_ : Fin (T + 1) → ℝ) (u : Fin (T + 1) → ℝ) ↦ |u ⟨1, Nat.lt_succ_of_le hT⟩|)) :=
  continuous_abs.measurable.comp
    ((measurable_pi_apply (⟨1, Nat.lt_succ_of_le hT⟩ : Fin (T + 1))).comp measurable_snd)

private lemma isLocallyHolderInU_absCoord1 {T : ℕ} (hT : 1 ≤ T) :
    IsLocallyHolderInU
      (fun (_ : Fin (T + 1) → ℝ) (u : Fin (T + 1) → ℝ) ↦ |u ⟨1, Nat.lt_succ_of_le hT⟩|)
      1 1 1 :=
  IsLocallyHolderInU.of_lipschitz zero_le_one fun _ u₁ u₂ ↦ by
    rw [one_mul]
    calc |(|u₁ ⟨1, Nat.lt_succ_of_le hT⟩| - |u₂ ⟨1, Nat.lt_succ_of_le hT⟩|)|
        ≤ |u₁ ⟨1, Nat.lt_succ_of_le hT⟩ - u₂ ⟨1, Nat.lt_succ_of_le hT⟩| :=
          abs_abs_sub_abs_le_abs_sub _ _
      _ ≤ dist u₁ u₂ := by
          simpa only [Real.dist_eq] using dist_le_pi_dist u₁ u₂ ⟨1, Nat.lt_succ_of_le hT⟩

private lemma const_isNonanticipativePolicy {T : ℕ} (c : Fin (T + 1) → ℝ) :
    IsNonanticipativePolicy (fun _ ↦ c) := fun t ht ↦
  ⟨fun _ ↦ c ⟨t, Nat.lt_succ_of_le ht⟩, measurable_const, fun _ ↦ rfl⟩

private lemma measurable_bernoulliProcess_aux :
    Measurable (fun b : Bool ↦ (![0, if b then 1 else 0] : Fin 2 → ℝ)) :=
  measurable_pi_iff.mpr fun i ↦ by
    fin_cases i
    · exact measurable_const
    · exact measurable_const.ite (measurableSet_singleton true) measurable_const

private lemma measurable_absRecourseCost_aux :
    Measurable (Function.uncurry (fun x u : Fin 2 → ℝ ↦ |x 1 - u 1|)) :=
  continuous_abs.measurable.comp
    (((measurable_pi_apply 1).comp measurable_fst).sub
      ((measurable_pi_apply 1).comp measurable_snd))

private lemma isLocallyHolderInU_absRecourseCost_aux :
    IsLocallyHolderInU (fun x u : Fin 2 → ℝ ↦ |x 1 - u 1|) 1 1 1 :=
  IsLocallyHolderInU.of_lipschitz zero_le_one fun x u₁ u₂ ↦ by
    rw [one_mul]
    calc |(|x 1 - u₁ 1| - |x 1 - u₂ 1|)|
        ≤ |(x 1 - u₁ 1) - (x 1 - u₂ 1)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |u₁ 1 - u₂ 1| := by
        rw [show (x 1 - u₁ 1) - (x 1 - u₂ 1) = u₂ 1 - u₁ 1 by ring, abs_sub_comm]
      _ ≤ dist u₁ u₂ := by
        simpa only [Real.dist_eq] using dist_le_pi_dist u₁ u₂ 1

end PrivateHelpers

section Counterexamples

/-- **Sharpness counterexample for Corollary 4.11 ( upper value `V_t^U`)**:
for $T = 2$, $t = 1$, $P = \delta_{()}$ on `Unit`, $X \equiv 0$, $v(x, u) = |u_1| \ge 0$, and the
non-decomposable two-policy set $\mathcal{U} = \{(0, 1, 0), (1, 0, 0)\}$ with $u_0 = (0, 1, 0)$,
$\boldsymbol{V}_1^{u_0}() = 0 < 1 = \mathrm{ess\,inf}_{u' \in \mathcal{U},\,
u'_{:0} = u_{0,:0}} \mathbb{E}[\boldsymbol{V}_2^{u'} \mid X_{:1}]()$. -/
theorem not_corDynamic_bigV_le_of_not_isDecomposable :
    let P : Measure Unit := Measure.dirac ()
    let X : Unit → Fin 3 → ℝ := fun _ _ ↦ 0
    let v : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun _ u ↦ |u 1|
    let u₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ ↦ ![0, 1, 0]
    let u₁ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ ↦ ![1, 0, 0]
    let 𝒰 : Set ((Fin 3 → ℝ) → (Fin 3 → ℝ)) := {u₀, u₁}
    let ℱ : Set (Unit → ℝ) := {Z | ∃ u' ∈ 𝒰,
      (∀ x, strictPrefixVec 1 (by omega) (u' x) = strictPrefixVec 1 (by omega) (u₀ x)) ∧
      Z = P[valueProcessBig P X v 𝒰 le_rfl (u' ∘ X) | processSigma X 1 (by omega)]}
    IsProbabilityMeasure P ∧
      Measurable X ∧
      Measurable (Function.uncurry v) ∧
      IsLocallyHolderInU v 1 1 1 ∧
      (∀ x u, (0 : ℝ) ≤ v x u) ∧
      𝒰.Nonempty ∧
      (∀ u ∈ 𝒰, IsNonanticipativePolicy u) ∧
      HasIntegrableStageGluing P X v 𝒰 ∧
      u₀ ∈ 𝒰 ∧
      valueProcessBig P X v 𝒰 (t := 1) (by omega) (u₀ ∘ X) () < familyEssInf P ℱ () := by
  intro P X v u₀ u₁ 𝒰 ℱ
  have hP : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hX : Measurable X := measurable_const
  have hv_meas : Measurable (Function.uncurry v) := measurable_absCoord1 (T := 2) (by omega)
  have hv_hold : IsLocallyHolderInU v 1 1 1 := isLocallyHolderInU_absCoord1 (T := 2) (by omega)
  have hB : ∀ x u, (0 : ℝ) ≤ v x u := fun _ _ ↦ abs_nonneg _
  have hu₀ : u₀ ∈ 𝒰 := Set.mem_insert u₀ {u₁}
  have hu₁ : u₁ ∈ 𝒰 := Set.mem_insert_of_mem u₀ (Set.mem_singleton u₁)
  have h𝒰_ne : 𝒰.Nonempty := ⟨u₀, hu₀⟩
  have h𝒰_na : ∀ u ∈ 𝒰, IsNonanticipativePolicy u := by
    rintro u (rfl | h)
    · exact const_isNonanticipativePolicy ![0, 1, 0]
    · rw [Set.mem_singleton_iff.mp h]
      exact const_isNonanticipativePolicy ![1, 0, 0]
  have hInt : HasIntegrableStageGluing P X v 𝒰 :=
    ⟨fun _ _ _ _ ↦ Integrable.of_finite, fun _ _ _ _ _ _ ↦ Integrable.of_finite,
      fun _ _ _ _ _ _ _ _ ↦ Integrable.of_finite⟩
  have ht1 : (1 : ℕ) ≤ 2 := by omega
  have hm1 : processSigma X 1 ht1 ≤ (inferInstance : MeasurableSpace Unit) :=
    processSigma_le X 1 ht1 hX
  have hV1_ge : (fun _ : Unit ↦ (0 : ℝ)) ≤ᵐ[P] valueProcessBig P X v 𝒰 ht1 (u₀ ∘ X) :=
    ae_valueProcessBig_ge hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1 (hInt.1 1 ht1) (u := u₀)
  have hV1_le : valueProcessBig P X v 𝒰 ht1 (u₀ ∘ X) ≤ᵐ[P] fun _ ↦ 0 := by
    have h1 := thm8_first_eq hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1 (hInt.1 1 ht1) hu₀
    have hg1 := measurable_strictPrefix_policy (X := X) h𝒰_na ht1 hu₀
    have hlower : ∀ u' ∈ 𝒰,
        (fun _ : Unit ↦ (0 : ℝ)) ≤ᵐ[P.trim hm1]
          fun ω ↦ stageLittleV P X v 𝒰 ht1 (prefixVec 1 ht1 (X ω))
            (snocPrefix (strictPrefixVec 1 ht1 ((u₀ ∘ X) ω))
              (u' (X ω) ⟨1, by omega⟩)) :=
      fun u' hu' ↦ ae_le_trim_stageLittleV_snoc hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht1
        (hInt.1 1 ht1) hg1 hu'
    have hfam_le := familyEssInf_ae_le (μ := P.trim hm1)
      (𝒰 := {Z | ∃ u' ∈ 𝒰, Z = fun ω ↦ stageLittleV P X v 𝒰 ht1 (prefixVec 1 ht1 (X ω))
        (snocPrefix (strictPrefixVec 1 ht1 ((u₀ ∘ X) ω)) (u' (X ω) ⟨1, by omega⟩))})
      (by rintro _ ⟨u', hu', rfl⟩
          exact (measurable_stageLittleV_snoc_trim h𝒰_na ht1 hg1 hu').aemeasurable)
      ⟨fun _ ↦ 0, aemeasurable_const, by rintro _ ⟨u', hu', rfl⟩; exact hlower u' hu'⟩
      ⟨u₁, hu₁, rfl⟩
    let g1 : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦
      snocPrefix (strictPrefixVec 1 ht1 (u₀ 0)) (u₁ 0 ⟨1, by omega⟩)
    have hsub := stageLittleV_comp_eq_familyEssInf hX hv_meas hv_hold h𝒰_ne ht1 (hInt.1 1 ht1)
      (exists_lowerBound_stageCondExpFun_of_bddBelow hX hB ht1 0 (hInt.1 1 ht1))
      (fun w hw ↦ (h𝒰_na w hw).measurable) measurable_const
      (fun _ _ ↦ Integrable.of_finite) (g := g1)
    have hce_zero : P[fun ω ↦ v (X ω) (concatPrefixSuffix ht1 (g1 (prefixVec 1 ht1 (X ω)))
        (suffixVec 1 ht1 (u₀ (X ω)))) | processSigma X 1 ht1] =ᵐ[P] fun _ ↦ 0 := by
      have harg_zero : (fun ω ↦ v (X ω) (concatPrefixSuffix ht1 (g1 (prefixVec 1 ht1 (X ω)))
          (suffixVec 1 ht1 (u₀ (X ω))))) = fun _ ↦ (0 : ℝ) := by
        ext ω
        dsimp only [v, g1]
        rw [concatPrefixSuffix_apply_le ht1 _ _ (by decide : (1 : Fin 3).1 ≤ 1)]
        change |snocPrefix (strictPrefixVec 1 ht1 (u₀ 0)) (u₁ 0 ⟨1, by omega⟩) (Fin.last 1)| = 0
        rw [snocPrefix_last]
        simp [u₁]
      rw [harg_zero, condExp_const hm1]
    have hfam_u0 := familyEssInf_ae_le (μ := P.trim hm1)
      (𝒰 := {Z | ∃ u ∈ 𝒰, Z = P[fun ω ↦ v (X ω) (concatPrefixSuffix ht1
        (g1 (prefixVec 1 ht1 (X ω))) (suffixVec 1 ht1 (u (X ω)))) | processSigma X 1 ht1]})
      (by rintro _ ⟨_, _, rfl⟩; exact stronglyMeasurable_condExp.measurable.aemeasurable)
      ⟨fun _ ↦ 0, aemeasurable_const, by
        rintro _ ⟨w, _, rfl⟩
        exact ae_le_trim_condExp_const hm1 Integrable.of_finite fun _ ↦ abs_nonneg _⟩
      ⟨u₀, hu₀, rfl⟩
    filter_upwards [h1, ae_le_of_ae_le_trim hfam_le, hsub, ae_le_of_ae_le_trim hfam_u0,
      hce_zero] with ω hω1 hω_le hω_sub hω_u0 hω_ce
    have hg_eq : snocPrefix (strictPrefixVec 1 ht1 ((u₀ ∘ X) ω)) (u₁ (X ω) ⟨1, by omega⟩) =
        g1 (prefixVec 1 ht1 (X ω)) := rfl
    rw [hω1]
    exact hω_le.trans (by rw [hg_eq, hω_sub]; exact hω_u0.trans hω_ce.le)
  have hV1_zero : valueProcessBig P X v 𝒰 ht1 (u₀ ∘ X) () = 0 :=
    dirac_unit_ae_eq (EventuallyLE.antisymm hV1_le hV1_ge)
  have hℱ_eq : ℱ = {P[valueProcessBig P X v 𝒰 le_rfl (u₀ ∘ X) | processSigma X 1 ht1]} := by
    ext Z
    constructor
    · rintro ⟨u', hu', hpre, rfl⟩
      rcases Set.mem_insert_iff.mp hu' with rfl | h'
      · exact Set.mem_singleton _
      · exfalso
        rw [Set.mem_singleton_iff.mp h'] at hpre
        have h0 := congrFun (hpre 0) ⟨0, by omega⟩
        simp [strictPrefixVec_apply, u₀, u₁] at h0
    · rintro rfl
      exact ⟨u₀, hu₀, fun _ ↦ rfl, rfl⟩
  have hm2 : processSigma X 2 le_rfl ≤ (inferInstance : MeasurableSpace Unit) :=
    processSigma_le X 2 le_rfl hX
  have hV2_one : valueProcessBig P X v 𝒰 le_rfl (u₀ ∘ X) =ᵐ[P] fun _ ↦ 1 := by
    have h2 := thm8_first_eq hX hv_meas hv_hold hB h𝒰_ne h𝒰_na le_rfl (hInt.1 2 le_rfl) hu₀
    have hg2 := measurable_strictPrefix_policy (X := X) h𝒰_na le_rfl hu₀
    have hterm := ae_of_ae_map hX.aemeasurable (stageLittleV_terminal hX hv_meas hv_hold h𝒰_ne
      (fun u hu ↦ (h𝒰_na u hu).measurable) (hInt.1 2 le_rfl)
      (exists_lowerBound_stageCondExpFun_of_bddBelow hX hB le_rfl 0 (hInt.1 2 le_rfl)))
    have hval_one : ∀ u' ∈ 𝒰,
        (fun ω ↦ stageLittleV P X v 𝒰 le_rfl (prefixVec 2 le_rfl (X ω))
          (snocPrefix (strictPrefixVec 2 le_rfl ((u₀ ∘ X) ω))
            (u' (X ω) ⟨2, by omega⟩))) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      intro u' _
      filter_upwards [hterm] with ω hω
      rw [prefixVec_self, hω]
      dsimp only [v]
      have hidx : (1 : Fin 3).1 < 2 := by omega
      have hcast : (⟨1, hidx⟩ : Fin 2).castSucc = (1 : Fin 3) := rfl
      rw [← hcast, snocPrefix_castSucc, strictPrefixVec_apply]
      simp [u₀]
    have hlower : ∀ u' ∈ 𝒰,
        (fun _ : Unit ↦ (0 : ℝ)) ≤ᵐ[P.trim hm2]
          fun ω ↦ stageLittleV P X v 𝒰 le_rfl (prefixVec 2 le_rfl (X ω))
            (snocPrefix (strictPrefixVec 2 le_rfl ((u₀ ∘ X) ω))
              (u' (X ω) ⟨2, by omega⟩)) :=
      fun u' hu' ↦ ae_le_trim_stageLittleV_snoc hX hv_meas hv_hold hB h𝒰_ne h𝒰_na le_rfl
        (hInt.1 2 le_rfl) hg2 hu'
    have hfam_le := familyEssInf_ae_le (μ := P.trim hm2)
      (𝒰 := {Z | ∃ u' ∈ 𝒰, Z = fun ω ↦ stageLittleV P X v 𝒰 le_rfl (prefixVec 2 le_rfl (X ω))
        (snocPrefix (strictPrefixVec 2 le_rfl ((u₀ ∘ X) ω)) (u' (X ω) ⟨2, by omega⟩))})
      (by rintro _ ⟨u', hu', rfl⟩
          exact (measurable_stageLittleV_snoc_trim h𝒰_na le_rfl hg2 hu').aemeasurable)
      ⟨fun _ ↦ 0, aemeasurable_const, by rintro _ ⟨u', hu', rfl⟩; exact hlower u' hu'⟩
      ⟨u₀, hu₀, rfl⟩
    have hfam_ge := ae_le_familyEssInf (μ := P.trim hm2)
      (⟨_, u₀, hu₀, rfl⟩ : {Z | ∃ u' ∈ 𝒰, Z = fun ω ↦ stageLittleV P X v 𝒰 le_rfl
        (prefixVec 2 le_rfl (X ω))
        (snocPrefix (strictPrefixVec 2 le_rfl ((u₀ ∘ X) ω))
          (u' (X ω) ⟨2, by omega⟩))}.Nonempty)
      (by rintro _ ⟨u', hu', rfl⟩
          exact (measurable_stageLittleV_snoc_trim h𝒰_na le_rfl hg2 hu').aemeasurable)
      ⟨fun _ ↦ 0, aemeasurable_const, by rintro _ ⟨u', hu', rfl⟩; exact hlower u' hu'⟩
      (aemeasurable_const (b := (1 : ℝ)))
      (by
        rintro _ ⟨u', hu', rfl⟩
        exact ae_le_trim_of_aemeasurable hm2 aemeasurable_const
          (measurable_stageLittleV_snoc_trim h𝒰_na le_rfl hg2 hu').aemeasurable
          (hval_one u' hu').symm.le)
    filter_upwards [h2, ae_le_of_ae_le_trim hfam_le, ae_le_of_ae_le_trim hfam_ge,
      hval_one u₀ hu₀] with ω hω2 hω_le hω_ge hω_one
    rw [hω2]
    exact le_antisymm (hω_le.trans hω_one.le) hω_ge
  have hce_one : P[valueProcessBig P X v 𝒰 le_rfl (u₀ ∘ X) | processSigma X 1 ht1] =ᵐ[P]
      fun _ ↦ 1 :=
    (condExp_congr_ae hV2_one).trans (ae_of_all P (congrFun (condExp_const hm1 (1 : ℝ))))
  have hℱ_one : familyEssInf P ℱ () = 1 := by
    rw [hℱ_eq]
    have hsing := familyEssInf_singleton (μ := P)
      (stronglyMeasurable_condExp.measurable.mono hm1 le_rfl).aemeasurable
      (U := P[valueProcessBig P X v 𝒰 le_rfl (u₀ ∘ X) | processSigma X 1 ht1])
    exact dirac_unit_ae_eq (hsing.trans hce_one)
  refine ⟨hP, hX, hv_meas, hv_hold, hB, h𝒰_ne, h𝒰_na, hInt, hu₀, ?_⟩
  rw [hV1_zero, hℱ_one]
  exact zero_lt_one

/-- **Sharpness counterexample for Corollary 4.11 ( lower value `v_t^U`)**:
for $T = 1$, $t = 0$, $P = \delta_{()}$ on `Unit`, $X \equiv 0$, $v(x, u) = |u_1| \ge 0$, and the
non-decomposable two-policy set $\mathcal{U} = \{(0, 1), (1, 0)\}$ with $u_0 = (0, 1)$,
$\boldsymbol{v}_0^{u_0}() = 0 < 1 = \mathbb{E}[\mathrm{ess\,inf}_{u' \in \mathcal{U},\,
u'_{:0} = u_{0,:0}} \boldsymbol{v}_1^{u'} \mid X_0]()$. -/
theorem not_corDynamic_littleV_le_of_not_isDecomposable :
    let P : Measure Unit := Measure.dirac ()
    let X : Unit → Fin 2 → ℝ := fun _ _ ↦ 0
    let v : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun _ u ↦ |u 1|
    let u₀ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ ![0, 1]
    let u₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ ![1, 0]
    let 𝒰 : Set ((Fin 2 → ℝ) → (Fin 2 → ℝ)) := {u₀, u₁}
    let ℱ : Set (Unit → ℝ) := {Z | ∃ u' ∈ 𝒰,
      (∀ x, prefixVec 0 (by omega) (u' x) = prefixVec 0 (by omega) (u₀ x)) ∧
      Z = valueProcessLittle P X v 𝒰 le_rfl (u' ∘ X)}
    IsProbabilityMeasure P ∧ Measurable X ∧
      Measurable (Function.uncurry v) ∧ IsLocallyHolderInU v 1 1 1 ∧
      (∀ x u, (0 : ℝ) ≤ v x u) ∧ 𝒰.Nonempty ∧
      (∀ u ∈ 𝒰, IsNonanticipativePolicy u) ∧ HasIntegrableStageGluing P X v 𝒰 ∧ u₀ ∈ 𝒰 ∧
      valueProcessLittle P X v 𝒰 (t := 0) (by omega) (u₀ ∘ X) () <
        P[familyEssInf P ℱ | processSigma X 0 (by omega)] () := by
  intro P X v u₀ u₁ 𝒰 ℱ
  have hP : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hX : Measurable X := measurable_const
  have hv_meas : Measurable (Function.uncurry v) := measurable_absCoord1 (T := 1) (by omega)
  have hv_hold : IsLocallyHolderInU v 1 1 1 := isLocallyHolderInU_absCoord1 (T := 1) (by omega)
  have hB : ∀ x u, (0 : ℝ) ≤ v x u := fun _ _ ↦ abs_nonneg _
  have hu₀ : u₀ ∈ 𝒰 := Set.mem_insert u₀ {u₁}
  have hu₁ : u₁ ∈ 𝒰 := Set.mem_insert_of_mem u₀ (Set.mem_singleton u₁)
  have h𝒰_ne : 𝒰.Nonempty := ⟨u₀, hu₀⟩
  have h𝒰_na : ∀ u ∈ 𝒰, IsNonanticipativePolicy u := by
    rintro u (rfl | h)
    · exact const_isNonanticipativePolicy ![0, 1]
    · rw [Set.mem_singleton_iff.mp h]
      exact const_isNonanticipativePolicy ![1, 0]
  have hInt : HasIntegrableStageGluing P X v 𝒰 :=
    ⟨fun _ _ _ _ ↦ Integrable.of_finite, fun _ _ _ _ _ _ ↦ Integrable.of_finite,
      fun _ _ _ _ _ _ _ _ ↦ Integrable.of_finite⟩
  have ht0 : (0 : ℕ) ≤ 1 := by omega
  have hm0 : processSigma X 0 ht0 ≤ (inferInstance : MeasurableSpace Unit) :=
    processSigma_le X 0 ht0 hX
  have hv0_ge : (fun _ : Unit ↦ (0 : ℝ)) ≤ᵐ[P] valueProcessLittle P X v 𝒰 ht0 (u₀ ∘ X) :=
    ae_valueProcessLittle_ge hX hv_meas hv_hold hB h𝒰_ne h𝒰_na ht0 (hInt.1 0 ht0) (u := u₀)
  have hv0_le : valueProcessLittle P X v 𝒰 ht0 (u₀ ∘ X) ≤ᵐ[P] fun _ ↦ 0 := by
    have heq := valueProcessLittle_eq_familyEssInf hX hv_meas hv_hold h𝒰_ne ht0 (hInt.1 0 ht0)
      (exists_lowerBound_stageCondExpFun_of_bddBelow hX hB ht0 0 (hInt.1 0 ht0))
      (fun u hu ↦ (h𝒰_na u hu).measurable) ((h𝒰_na u₀ hu₀).isNonanticipative_comp X)
      (fun u hu ↦ hInt.2.1 0 ht0 u₀ hu₀ u hu)
    have hfam_u1 := familyEssInf_ae_le (μ := P.trim hm0)
      (𝒰 := {Z | ∃ u ∈ 𝒰, Z = P[fun ω ↦ v (X ω) (concatPrefixSuffix ht0
        (prefixVec 0 ht0 ((u₀ ∘ X) ω)) (suffixVec 0 ht0 (u (X ω)))) | processSigma X 0 ht0]})
      (by rintro _ ⟨_, _, rfl⟩; exact stronglyMeasurable_condExp.measurable.aemeasurable)
      ⟨fun _ ↦ 0, aemeasurable_const, by
        rintro _ ⟨u, _, rfl⟩
        exact ae_le_trim_condExp_const hm0 Integrable.of_finite fun _ ↦ abs_nonneg _⟩
      ⟨u₁, hu₁, rfl⟩
    have hce_zero : P[fun ω ↦ v (X ω) (concatPrefixSuffix ht0 (prefixVec 0 ht0 ((u₀ ∘ X) ω))
        (suffixVec 0 ht0 (u₁ (X ω)))) | processSigma X 0 ht0] =ᵐ[P] fun _ ↦ 0 := by
      have harg_zero : (fun ω ↦ v (X ω) (concatPrefixSuffix ht0 (prefixVec 0 ht0 ((u₀ ∘ X) ω))
          (suffixVec 0 ht0 (u₁ (X ω))))) = fun _ ↦ (0 : ℝ) := by
        ext ω
        dsimp only [v]
        rw [concatPrefixSuffix_apply_gt ht0 _ _ (by decide : 0 < (1 : Fin 2).1), suffixVec_apply]
        simp [u₁]
      rw [harg_zero, condExp_const hm0]
    exact heq.le.trans ((ae_le_of_ae_le_trim hfam_u1).trans hce_zero.le)
  have hv0_zero : valueProcessLittle P X v 𝒰 ht0 (u₀ ∘ X) () = 0 :=
    dirac_unit_ae_eq (EventuallyLE.antisymm hv0_le hv0_ge)
  have hℱ_eq : ℱ = {valueProcessLittle P X v 𝒰 le_rfl (u₀ ∘ X)} := by
    ext Z
    constructor
    · rintro ⟨u', hu', hpre, rfl⟩
      rcases Set.mem_insert_iff.mp hu' with rfl | h'
      · exact Set.mem_singleton _
      · exfalso
        rw [Set.mem_singleton_iff.mp h'] at hpre
        have h0 := congrFun (hpre 0) ⟨0, by omega⟩
        simp [prefixVec_apply, u₀, u₁] at h0
    · rintro rfl
      exact ⟨u₀, hu₀, fun _ ↦ rfl, rfl⟩
  have hv1_one : valueProcessLittle P X v 𝒰 le_rfl (u₀ ∘ X) =ᵐ[P] fun _ ↦ 1 := by
    have hterm := valueProcessLittle_terminal hX hv_meas hv_hold h𝒰_ne
      (fun u hu ↦ (h𝒰_na u hu).measurable) (hInt.1 1 le_rfl)
      (exists_lowerBound_stageCondExpFun_of_bddBelow hX hB le_rfl 0 (hInt.1 1 le_rfl)) (u₀ ∘ X)
    filter_upwards [hterm] with ω hω
    rw [hω]
    simp [v, u₀]
  have hce_one : P[familyEssInf P ℱ | processSigma X 0 ht0] =ᵐ[P] fun _ ↦ 1 := by
    rw [hℱ_eq]
    have hsing := familyEssInf_singleton (μ := P)
      ((measurable_valueProcessLittle P X v 𝒰 le_rfl
        ((h𝒰_na u₀ hu₀).isNonanticipative_comp X)).mono
        (processSigma_le X 1 le_rfl hX) le_rfl).aemeasurable
      (U := valueProcessLittle P X v 𝒰 le_rfl (u₀ ∘ X))
    exact (condExp_congr_ae (hsing.trans hv1_one)).trans
      (ae_of_all P (congrFun (condExp_const hm0 (1 : ℝ))))
  refine ⟨hP, hX, hv_meas, hv_hold, hB, h𝒰_ne, h𝒰_na, hInt, hu₀, ?_⟩
  rw [hv0_zero, dirac_unit_ae_eq hce_one]
  exact zero_lt_one

end Counterexamples

section Witness

/-- **Unconditional non-degenerate joint-hypothesis witness for Corollary 4.11**:
for $T = 1$, $X_0 = 0$, $X_1 \sim \mathrm{Bernoulli}(1/2)$,
Lipschitz cost $v(x, u) = |x_1 - u_1| \ge 0$, tail-decomposable policy set
$\mathcal{U} = \{u \text{ nonanticipative} \mid u_t \in [-1, 1]\}$, and explicit feasible policy
$u^\ast(x) = (0, \mathrm{clip}_{[-1, 1]}(x_1))$, all standing hypotheses of Corollary 4.11 hold
jointly and both dynamic programming equalities `corDynamic_bigV_eq_of_isTailDecomposable` and
`corDynamic_littleV_eq_of_isTailDecomposable` hold for every $u \in \mathcal{U}$ at stage $t = 0$.
-/
theorem corDynamic_witness_bernoulli :
    let P : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let X : Bool → Fin 2 → ℝ := fun b ↦ ![0, if b then 1 else 0]
    let v : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x u ↦ |x 1 - u 1|
    let 𝒰 : Set ((Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
      stagewisePolicies (T := 1) fun _ _ ↦ Set.Icc (-1 : ℝ) 1
    let uStar : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![0, max (-1) (min 1 (x 1))]
    IsProbabilityMeasure P ∧
      Measurable X ∧
      X true ≠ X false ∧
      Measurable (Function.uncurry v) ∧
      IsLocallyHolderInU v 1 1 1 ∧
      (∀ x u, (0 : ℝ) ≤ v x u) ∧
      𝒰.Nonempty ∧
      (∀ u ∈ 𝒰, IsNonanticipativePolicy u) ∧
      IsTailDecomposablePolicySet 𝒰 ∧
      HasIntegrableStageGluing P X v 𝒰 ∧
      uStar ∈ 𝒰 ∧
      (∀ u ∈ 𝒰,
        valueProcessBig P X v 𝒰 (Nat.zero_le 1) (u ∘ X) =ᵐ[P]
          familyEssInf P {Z | ∃ u' ∈ 𝒰,
            (∀ x, strictPrefixVec 0 (Nat.zero_le 1) (u' x) =
              strictPrefixVec 0 (Nat.zero_le 1) (u x)) ∧
            Z = P[valueProcessBig P X v 𝒰 le_rfl (u' ∘ X) |
              processSigma X 0 (Nat.zero_le 1)]}) ∧
      (∀ u ∈ 𝒰,
        valueProcessLittle P X v 𝒰 (Nat.zero_le 1) (u ∘ X) =ᵐ[P]
          P[familyEssInf P {Z | ∃ u' ∈ 𝒰,
            (∀ x, prefixVec 0 (Nat.zero_le 1) (u' x) =
              prefixVec 0 (Nat.zero_le 1) (u x)) ∧
            Z = valueProcessLittle P X v 𝒰 le_rfl (u' ∘ X)} |
            processSigma X 0 (Nat.zero_le 1)]) := by
  intro P X v 𝒰 uStar
  have hP : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hX : Measurable X := measurable_bernoulliProcess_aux
  have hX_ne : X true ≠ X false := by
    intro h
    have h1 := congrFun h 1
    simp [X] at h1
  have hv_meas : Measurable (Function.uncurry v) := measurable_absRecourseCost_aux
  have hv_hold : IsLocallyHolderInU v 1 1 1 := isLocallyHolderInU_absRecourseCost_aux
  have hB : ∀ x u, (0 : ℝ) ≤ v x u := fun _ _ ↦ abs_nonneg _
  have huStar : uStar ∈ 𝒰 := by
    refine ⟨fun t ht ↦ ?_, fun t x ↦ ?_⟩
    · rcases show t = 0 ∨ t = 1 by omega with rfl | rfl
      · exact ⟨fun _ ↦ 0, measurable_const, fun _ ↦ rfl⟩
      · refine ⟨fun y ↦ max (-1) (min 1 (y 1)), ?_, fun x ↦ by rw [prefixVec_self]; rfl⟩
        exact (continuous_const.max
          (continuous_const.min (continuous_apply (1 : Fin 2)))).measurable
    · fin_cases t
      · change (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1
        exact ⟨by norm_num, zero_le_one⟩
      · change max (-1 : ℝ) (min 1 (x 1)) ∈ Set.Icc (-1 : ℝ) 1
        exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have h𝒰_ne : 𝒰.Nonempty := ⟨uStar, huStar⟩
  have h𝒰_na : ∀ u ∈ 𝒰, IsNonanticipativePolicy u := fun _ ⟨hna, _⟩ ↦ hna
  have h𝒰_decomp : IsTailDecomposablePolicySet 𝒰 :=
    isTailDecomposablePolicySet_stagewise (T := 1) fun _ _ ↦ Set.Icc (-1 : ℝ) 1
  have hInt : HasIntegrableStageGluing P X v 𝒰 :=
    ⟨fun _ _ _ _ ↦ Integrable.of_finite, fun _ _ _ _ _ _ ↦ Integrable.of_finite,
      fun _ _ _ _ _ _ _ _ ↦ Integrable.of_finite⟩
  have hBig : ∀ u ∈ 𝒰,
      valueProcessBig P X v 𝒰 (Nat.zero_le 1) (u ∘ X) =ᵐ[P]
        familyEssInf P {Z | ∃ u' ∈ 𝒰,
          (∀ x, strictPrefixVec 0 (Nat.zero_le 1) (u' x) =
            strictPrefixVec 0 (Nat.zero_le 1) (u x)) ∧
          Z = P[valueProcessBig P X v 𝒰 le_rfl (u' ∘ X) |
            processSigma X 0 (Nat.zero_le 1)]} := fun u hu ↦
    corDynamic_bigV_eq_of_isTailDecomposable hX hv_meas hv_hold hB h𝒰_ne h𝒰_na hInt.1
      (fun _ hu' ↦ hInt.integrable_eval hu') h𝒰_decomp le_rfl hu
  have hLittle : ∀ u ∈ 𝒰,
      valueProcessLittle P X v 𝒰 (Nat.zero_le 1) (u ∘ X) =ᵐ[P]
        P[familyEssInf P {Z | ∃ u' ∈ 𝒰,
          (∀ x, prefixVec 0 (Nat.zero_le 1) (u' x) =
            prefixVec 0 (Nat.zero_le 1) (u x)) ∧
          Z = valueProcessLittle P X v 𝒰 le_rfl (u' ∘ X)} |
          processSigma X 0 (Nat.zero_le 1)] := fun u hu ↦
    corDynamic_littleV_eq_of_isTailDecomposable hX hv_meas hv_hold hB h𝒰_ne h𝒰_na hInt.1
      (fun _ hu' ↦ hInt.integrable_eval hu') h𝒰_decomp le_rfl hu
  exact ⟨hP, hX, hX_ne, hv_meas, hv_hold, hB, h𝒰_ne, h𝒰_na, h𝒰_decomp, hInt, huStar,
    hBig, hLittle⟩

end Witness

end

end Papers.arxiv_2102_07464
