module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Emmanuel Frion,
   Jean-Pierre Gazeau, "Quantum Description of Angles in the Plane", arXiv:2111.11501 (v2),
   https://arxiv.org/abs/2111.11501, DOI: https://doi.org/10.14311/AP.2022.62.0008. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11501.OperatorHolevoForm

import PaperLib.Analysis.PositiveTrace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Hilbert-Space Holevo Bijection

This module completes the full one-to-one Holevo correspondence on arbitrary complete Hilbert spaces
`H` over `[RCLike 𝕜]` from Section 2.1 of Beneduci, Frion, and Gazeau, *Quantum Description of
Angles in the Plane* (`arXiv:2111.11501v2`), under standard Lean axioms, building on the
sesquilinear-form POVM reconstruction in `OperatorHolevoForm.lean`.

## Main declarations

- `holevoOperatorEquiv`, `holevoOperatorEquiv_apply_real`: explicit bijection between
  normalized operator-valued POVMs (vanishing on non-measurable sets) and `IsAffineOpStateMeasure`
  maps on `S(H)`, proved via spectral decomposition of positive trace-class operators and
  finite-rank convex approximation.
- `exists_holevoOperatorEquiv_witness`: joint non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`.

## Source correspondence

`QuantumAnglesPlane.tex` (`arXiv:2111.11501v2`), Section 2.1,
lines 258–259 (general Hilbert-space Holevo correspondence `F ↔ (ρ ↦ μ_ρ)` with
`μ_ρ(Δ) = Re Tr(ρ F(Δ))`).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2111_11501

section OperatorHolevoBijection

variable {Ω 𝕜 H : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma isDensityOperator_finset_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ r ∈ s, 0 ≤ w r) (hw1 : ∑ r ∈ s, w r = 1)
    (σ : ι → {ρ : H →L[𝕜] H // IsDensityOperator ρ}) :
    IsDensityOperator (∑ r ∈ s, (w r : 𝕜) • (σ r).1) := by
  classical
  refine isDensityOperator_iff.mpr
    ⟨Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _ (σ r).2.mem_traceClass,
     ContinuousLinearMap.isPositive_sum _ fun r hr ↦
      (σ r).2.isPositive.smul_of_nonneg (by simp [hw r hr]), ?_⟩
  let b₀ := (exists_hilbertBasis 𝕜 H).choose_spec.choose
  rw [ContinuousLinearMap.operatorTrace_finset_sum fun r _ ↦
    ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
      (Submodule.smul_mem _ _ (σ r).2.mem_traceClass) b₀]
  simp_rw [ContinuousLinearMap.operatorTrace_smul, fun r ↦ (σ r).2.operatorTrace, mul_one,
    ← RCLike.ofReal_sum, hw1, RCLike.ofReal_one]

private lemma affine_finset_convexCombo {ι : Type*}
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) (σ : ι → {ρ : H →L[𝕜] H // IsDensityOperator ρ}) :
    ∀ (s : Finset ι) (w : ι → ℝ) (hw : ∀ r ∈ s, 0 ≤ w r) (hw1 : ∑ r ∈ s, w r = 1),
      (Φ.1 ⟨∑ r ∈ s, (w r : 𝕜) • (σ r).1,
        isDensityOperator_finset_sum s w hw hw1 σ⟩).real Δ =
        ∑ r ∈ s, w r * (Φ.1 (σ r)).real Δ := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => intro w _ hw1; exfalso; norm_num at hw1
  | @insert a s ha ih =>
    intro w hw hw1
    let W : ℝ := ∑ r ∈ s, w r
    have hW_add : w a + W = 1 := by simpa [W, Finset.sum_insert ha] using hw1
    have hwa0 : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hW0 : 0 ≤ W := Finset.sum_nonneg fun r hr ↦ hw r (Finset.mem_insert_of_mem hr)
    have hwa1 : w a ≤ 1 := by linarith
    rcases eq_or_lt_of_le hW0 with hWz | hWpos
    · have hw_zero : ∀ r ∈ s, w r = 0 := fun r hr ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
          hw j (Finset.mem_insert_of_mem hj)).mp hWz.symm r hr
      have hwa_eq : w a = 1 := by linarith
      have hsub : (⟨∑ r ∈ insert a s, (w r : 𝕜) • (σ r).1,
          isDensityOperator_finset_sum (insert a s) w hw hw1 σ⟩ :
          {ρ : H →L[𝕜] H // IsDensityOperator ρ}) = σ a := by
        apply Subtype.ext
        change ∑ r ∈ insert a s, (w r : 𝕜) • (σ r).1 = (σ a).1
        rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun r hr ↦ by simp [hw_zero r hr]),
          add_zero, hwa_eq, RCLike.ofReal_one, one_smul]
      rw [hsub, Finset.sum_insert ha, Finset.sum_eq_zero (fun r hr ↦ by simp [hw_zero r hr]),
        add_zero, hwa_eq, one_mul]
    · let w' : ι → ℝ := fun r ↦ w r / W
      have hw' : ∀ r ∈ s, 0 ≤ w' r := fun r hr ↦
        div_nonneg (hw r (Finset.mem_insert_of_mem hr)) hW0
      have hw1' : ∑ r ∈ s, w' r = 1 := by simp_rw [w', ← Finset.sum_div]; exact div_self hWpos.ne'
      let ρs : {ρ : H →L[𝕜] H // IsDensityOperator ρ} :=
        ⟨∑ r ∈ s, (w' r : 𝕜) • (σ r).1, isDensityOperator_finset_sum s w' hw' hw1' σ⟩
      have h1wa : 1 - w a = W := by linarith
      have hsub : (⟨∑ r ∈ insert a s, (w r : 𝕜) • (σ r).1,
          isDensityOperator_finset_sum (insert a s) w hw hw1 σ⟩ :
          {ρ : H →L[𝕜] H // IsDensityOperator ρ}) =
          ⟨((1 - w a : ℝ) : 𝕜) • ρs.1 + (w a : 𝕜) • (σ a).1,
            isDensityOperator_convexCombo ρs.2 (σ a).2 (sub_nonneg.mpr hwa1) hwa0
              (sub_add_cancel 1 (w a))⟩ := by
        apply Subtype.ext
        change ∑ r ∈ insert a s, (w r : 𝕜) • (σ r).1 =
          ((1 - w a : ℝ) : 𝕜) • ρs.1 + (w a : 𝕜) • (σ a).1
        calc ∑ r ∈ insert a s, (w r : 𝕜) • (σ r).1
            = (w a : 𝕜) • (σ a).1 + ∑ r ∈ s, (w r : 𝕜) • (σ r).1 := Finset.sum_insert ha
          _ = (∑ r ∈ s, (w r : 𝕜) • (σ r).1) + (w a : 𝕜) • (σ a).1 := add_comm _ _
          _ = (W : 𝕜) • ρs.1 + (w a : 𝕜) • (σ a).1 := by
              congr 1; dsimp only [ρs]; rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              dsimp only [w']
              rw [smul_smul, ← RCLike.ofReal_mul, mul_div_cancel₀ _ hWpos.ne']
          _ = ((1 - w a : ℝ) : 𝕜) • ρs.1 + (w a : 𝕜) • (σ a).1 := by rw [h1wa]
      have haff := Φ.2.affine ρs (σ a) hwa0 hwa1 hΔ
      rw [← hsub] at haff
      rw [haff, ih w' hw' hw1', h1wa, Finset.mul_sum, Finset.sum_insert ha, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [w']
      rw [← mul_assoc, mul_div_cancel₀ _ hWpos.ne']

private lemma holevo_right_inv_real
    (Φ : {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ})
    (ρ : {ρ : H →L[𝕜] H // IsDensityOperator ρ}) {Δ : Set Ω} (hΔ : MeasurableSet Δ) :
    RCLike.re (ρ.1 ∘L holevoOp Φ Δ).operatorTrace = (Φ.1 ρ).real Δ := by
  classical
  let G := holevoOp Φ Δ
  by_contra hne
  let ε : ℝ := |RCLike.re (ρ.1 ∘L G).operatorTrace - (Φ.1 ρ).real Δ|
  have hε : 0 < ε := abs_sub_pos.mpr hne
  let δ : ℝ := min (1 / 2) (ε / (1 + ‖G‖ + 1))
  have hδ : 0 < δ := lt_min (by positivity) (div_pos hε (by positivity))
  have hρ0 : 0 ≤ ρ.1 := ContinuousLinearMap.nonneg_iff_isPositive.mpr ρ.2.isPositive
  have hρc : IsCompactOperator ρ.1 :=
    ContinuousLinearMap.isCompactOperator_of_nonneg_of_le_traceClass hρ0 le_rfl ρ.2.mem_traceClass
  obtain ⟨ι, u, ev, _, hu, hev_pos, _, _, _, hsum, _, _⟩ :=
    ContinuousLinearMap.exists_countable_orthonormal_hasSum_rankOne_of_isCompact_nonneg hρ0 hρc
  have hsumm : Summable ev :=
    ContinuousLinearMap.summable_eigenvalues_of_hasSum_rankOne hu hsum ρ.2.mem_traceClass
  have htr1 : (∑' r, ev r) = 1 := by
    have h := ContinuousLinearMap.tsum_eigenvalues_eq_re_operatorTrace_of_hasSum_rankOne
      hu hsum ρ.2.mem_traceClass
    rwa [ρ.2.operatorTrace, RCLike.one_re] at h
  have hlim : Tendsto (fun t : Finset ι ↦ ∑ r ∈ t, ev r) atTop (𝓝 1) := htr1 ▸ hsumm.hasSum
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hlim δ hδ
  have hs_self : |∑ r ∈ s, ev r - 1| < δ := by simpa [Real.dist_eq] using hs s le_rfl
  let S : ℝ := ∑ r ∈ s, ev r
  have hS_le : S ≤ 1 := htr1 ▸ hsumm.sum_le_tsum s fun r _ ↦ (hev_pos r).le
  have h1S_lt : 1 - S < δ := by linarith [(abs_lt.mp hs_self).1]
  have h1S_nn : 0 ≤ 1 - S := sub_nonneg.mpr hS_le
  have hS_pos : 0 < S := by
    linarith [(abs_lt.mp hs_self).1, min_le_left (1 / 2) (ε / (1 + ‖G‖ + 1))]
  let ρs : H →L[𝕜] H := ∑ r ∈ s, (ev r : 𝕜) • InnerProductSpace.rankOne 𝕜 (u r) (u r)
  let Rs : H →L[𝕜] H := ρ.1 - ρs
  have hρs_mem : ρs ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
    Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ _ (ContinuousLinearMap.rankOne_mem_traceClass _ _)
  have hRs_mem : Rs ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
    Submodule.sub_mem _ ρ.2.mem_traceClass hρs_mem
  have hρs_pos : ρs.IsPositive :=
    ContinuousLinearMap.isPositive_sum _ fun r _ ↦
      (InnerProductSpace.isPositive_rankOne_self (u r)).smul_of_nonneg (by simp [(hev_pos r).le])
  have hRs_pos : Rs.IsPositive := by
    refine ContinuousLinearMap.isPositive_def'.mpr
      ⟨ρ.2.isPositive.isSelfAdjoint.sub hρs_pos.isSelfAdjoint, fun x ↦ ?_⟩
    have hhs_x := (RCLike.reCLM (K := 𝕜)).hasSum
      ((innerSL 𝕜 x).hasSum ((ContinuousLinearMap.apply 𝕜 H x).hasSum hsum))
    simp only [RCLike.reCLM_apply, coe_innerSL_apply, ContinuousLinearMap.apply_apply] at hhs_x
    have hle := hhs_x.summable.sum_le_tsum s fun r _ ↦ by
      have hp : ((ev r : 𝕜) • InnerProductSpace.rankOne 𝕜 (u r) (u r)).IsPositive :=
        (InnerProductSpace.isPositive_rankOne_self (u r)).smul_of_nonneg (by simp [(hev_pos r).le])
      change 0 ≤ RCLike.re ⟪x, ((ev r : 𝕜) • InnerProductSpace.rankOne 𝕜 (u r) (u r)) x⟫_𝕜
      exact hp.re_inner_nonneg_right x
    have hlhs :
        (∑ r ∈ s, RCLike.re ⟪x, ((ev r : 𝕜) • InnerProductSpace.rankOne 𝕜 (u r) (u r)) x⟫_𝕜) =
          RCLike.re ⟪x, ρs x⟫_𝕜 := by
      simp [ρs, inner_sum, map_sum]
    have hsym := (ρ.2.isPositive.isSelfAdjoint.sub hρs_pos.isSelfAdjoint).isSymmetric
    change (Rs : H →ₗ[𝕜] H).IsSymmetric at hsym
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, show ⟪Rs x, x⟫_𝕜 = ⟪x, Rs x⟫_𝕜 from hsym x x]
    change 0 ≤ RCLike.re ⟪x, (ρ.1 - ρs) x⟫_𝕜
    rw [sub_apply, inner_sub_right, map_sub]
    rw [hlhs, hhs_x.tsum_eq] at hle
    linarith
  have hRs_tr : RCLike.re Rs.operatorTrace = 1 - S := by
    let b₀ := (exists_hilbertBasis 𝕜 H).choose_spec.choose
    have hadd := ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hRs_mem hρs_mem
    have hsum_eq : Rs + ρs = ρ.1 := by simp [Rs]
    rw [hsum_eq, ρ.2.operatorTrace] at hadd
    have hρs_tr : ρs.operatorTrace = (S : 𝕜) := by
      rw [ContinuousLinearMap.operatorTrace_finset_sum fun r _ ↦
        ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
          (Submodule.smul_mem _ _ (ContinuousLinearMap.rankOne_mem_traceClass _ _)) b₀]
      simp_rw [ContinuousLinearMap.operatorTrace_smul, ContinuousLinearMap.operatorTrace_rankOne,
        inner_self_eq_norm_sq_to_K, fun r ↦ hu.1 r, RCLike.ofReal_one, one_pow, mul_one,
        ← RCLike.ofReal_sum]
      rfl
    have hRs_eq : Rs.operatorTrace = 1 - (S : 𝕜) := by rw [hadd, hρs_tr]; ring
    rw [hRs_eq, map_sub, RCLike.one_re, RCLike.ofReal_re]
  have hRs_nucl_lt : Rs.nuclearENorm < ∞ :=
    (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top).mp
      ((TauCeti.mem_nuclearOperators_iff_mem_traceClass).mpr hRs_mem)
  have hRs_nucl_toReal : Rs.nuclearENorm.toReal = 1 - S := by
    rw [← hRs_pos.re_operatorTrace_eq_nuclearENorm_toReal hRs_mem, hRs_tr]
  have hRsG_bound : |RCLike.re (Rs ∘L G).operatorTrace| ≤ (1 - S) * ‖G‖ := by
    have hmem := ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hRs_nucl_lt G
    have h1 : |RCLike.re (Rs ∘L G).operatorTrace| ≤ ‖(Rs ∘L G).operatorTrace‖ :=
      RCLike.abs_re_le_norm _
    have h2 : ‖(Rs ∘L G).operatorTrace‖ ≤ (Rs ∘L G).nuclearENorm.toReal :=
      ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm hmem
    have h3 : (Rs ∘L G).nuclearENorm ≤ Rs.nuclearENorm * ‖G‖ₑ := by
      have hc := ContinuousLinearMap.nuclearENorm_comp_comp_le (ContinuousLinearMap.id 𝕜 H) Rs G
      have hid : ‖ContinuousLinearMap.id 𝕜 H‖ₑ ≤ 1 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.norm_id_le (𝕜 := 𝕜) (E := H))
      have hmul : ‖ContinuousLinearMap.id 𝕜 H‖ₑ * Rs.nuclearENorm * ‖G‖ₑ ≤
          1 * Rs.nuclearENorm * ‖G‖ₑ := by gcongr
      simpa using hc.trans hmul
    have h4 : (Rs ∘L G).nuclearENorm.toReal ≤ (1 - S) * ‖G‖ := by
      calc (Rs ∘L G).nuclearENorm.toReal
          ≤ (Rs.nuclearENorm * ‖G‖ₑ).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top hRs_nucl_lt.ne eNorm_lt_top.ne) h3
        _ = Rs.nuclearENorm.toReal * ‖G‖ := by rw [ENNReal.toReal_mul, toReal_eNorm]
        _ = (1 - S) * ‖G‖ := by rw [hRs_nucl_toReal]
    linarith
  have hG_sum : ∑ r ∈ s, ev r * qOp Φ Δ (u r) = RCLike.re (ρs ∘L G).operatorTrace := by
    let b₀ := (exists_hilbertBasis 𝕜 H).choose_spec.choose
    have hρsG : ρs ∘L G = ∑ r ∈ s, (ev r : 𝕜) •
        InnerProductSpace.rankOne 𝕜 (u r) (ContinuousLinearMap.adjoint G (u r)) := by
      ext x
      simp only [ρs, ContinuousLinearMap.comp_apply, sum_apply,
        smul_apply, InnerProductSpace.rankOne_apply,
        ContinuousLinearMap.adjoint_inner_left]
    have hmem_term : ∀ r ∈ s,
        (ev r : 𝕜) • InnerProductSpace.rankOne 𝕜 (u r) (ContinuousLinearMap.adjoint G (u r)) ∈
          ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
      fun r _ ↦ Submodule.smul_mem _ _ (ContinuousLinearMap.rankOne_mem_traceClass _ _)
    rw [hρsG, ContinuousLinearMap.operatorTrace_finset_sum fun r hr ↦
      ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass (hmem_term r hr) b₀,
      map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ContinuousLinearMap.operatorTrace_smul, ContinuousLinearMap.operatorTrace_rankOne,
      ContinuousLinearMap.adjoint_inner_left, RCLike.re_ofReal_mul,
      holevoOp_re_inner_self Φ hΔ (u r)]
  have htr_diff : RCLike.re (ρ.1 ∘L G).operatorTrace - ∑ r ∈ s, ev r * qOp Φ Δ (u r) =
      RCLike.re (Rs ∘L G).operatorTrace := by
    have hρ_nucl : ρ.1.nuclearENorm < ∞ :=
      (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top).mp
        ((TauCeti.mem_nuclearOperators_iff_mem_traceClass).mpr ρ.2.mem_traceClass)
    have hρs_nucl : ρs.nuclearENorm < ∞ :=
      (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top).mp
        ((TauCeti.mem_nuclearOperators_iff_mem_traceClass).mpr hρs_mem)
    have hcomp : ρ.1 ∘L G = Rs ∘L G + ρs ∘L G := by ext x; simp [Rs]
    rw [hcomp, ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
      (ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hRs_nucl_lt G)
      (ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hρs_nucl G),
      map_add, hG_sum]
    ring
  have hur : ∀ r, u r ≠ 0 := fun r h ↦ by have := hu.1 r; simp [h] at this
  let σ : ι → {ρ : H →L[𝕜] H // IsDensityOperator ρ} := fun r ↦ rankOneState (u r) (hur r)
  have hq_σ : ∀ r, (Φ.1 (σ r)).real Δ = qOp Φ Δ (u r) := fun r ↦ by
    rw [qOp_apply_ne_zero Φ Δ (hur r), hu.1 r, one_pow, one_mul]
  have haff_bound : |(Φ.1 ρ).real Δ - ∑ r ∈ s, ev r * qOp Φ Δ (u r)| ≤ 1 - S := by
    rcases eq_or_lt_of_le hS_le with hS1 | hS_lt
    · have hRs0 : Rs = 0 :=
        (hRs_pos.re_operatorTrace_eq_zero_iff hRs_mem).mp (by rw [hRs_tr, hS1, sub_self])
      have hρ_eq : ρ.1 = ∑ r ∈ s, (ev r : 𝕜) • (σ r).1 := by
        have h1 : ρ.1 = ρs := sub_eq_zero.mp hRs0
        rw [h1]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [rankOneState_of_norm_eq_one (hu.1 r) (hur r)]
      have hsub : ρ = ⟨∑ r ∈ s, (ev r : 𝕜) • (σ r).1,
          isDensityOperator_finset_sum s ev (fun r _ ↦ (hev_pos r).le) hS1 σ⟩ := Subtype.ext hρ_eq
      have hval := affine_finset_convexCombo Φ hΔ σ s ev (fun r _ ↦ (hev_pos r).le) hS1
      rw [← hsub] at hval
      simp_rw [hval, hq_σ, sub_self, abs_zero]
      exact h1S_nn
    · let wS : ι → ℝ := fun r ↦ ev r / S
      have hwS : ∀ r ∈ s, 0 ≤ wS r := fun r _ ↦ div_nonneg (hev_pos r).le hS_pos.le
      have hwS1 : ∑ r ∈ s, wS r = 1 := by simp_rw [wS, ← Finset.sum_div]; exact div_self hS_pos.ne'
      let ρsNorm : {ρ : H →L[𝕜] H // IsDensityOperator ρ} :=
        ⟨∑ r ∈ s, (wS r : 𝕜) • (σ r).1, isDensityOperator_finset_sum s wS hwS hwS1 σ⟩
      have hRem_den : IsDensityOperator ((((1 - S)⁻¹ : ℝ) : 𝕜) • Rs) := by
        refine isDensityOperator_iff.mpr ⟨Submodule.smul_mem _ _ hRs_mem,
          hRs_pos.smul_of_nonneg (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr h1S_nn)), ?_⟩
        rw [ContinuousLinearMap.operatorTrace_smul, hRs_pos.operatorTrace_eq_ofReal_re, hRs_tr,
          ← RCLike.ofReal_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hS_lt.ne'), RCLike.ofReal_one]
      let ρRem : {ρ : H →L[𝕜] H // IsDensityOperator ρ} :=
        ⟨(((1 - S)⁻¹ : ℝ) : 𝕜) • Rs, hRem_den⟩
      have hρ_comb : ρ = ⟨((1 - S : ℝ) : 𝕜) • ρRem.1 + (S : 𝕜) • ρsNorm.1,
          isDensityOperator_convexCombo ρRem.2 ρsNorm.2 h1S_nn hS_pos.le (sub_add_cancel 1 S)⟩ := by
        apply Subtype.ext
        have h1 : ((1 - S : ℝ) : 𝕜) • ρRem.1 = Rs := by
          dsimp only [ρRem]
          rw [smul_smul, ← RCLike.ofReal_mul,
            mul_inv_cancel₀ (sub_ne_zero.mpr hS_lt.ne'), RCLike.ofReal_one, one_smul]
        have h2 : (S : 𝕜) • ρsNorm.1 = ρs := by
          dsimp only [ρsNorm, ρs]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          dsimp only [wS]
          rw [smul_smul, ← RCLike.ofReal_mul, mul_div_cancel₀ _ hS_pos.ne',
            rankOneState_of_norm_eq_one (hu.1 r) (hur r)]
        change ρ.1 = ((1 - S : ℝ) : 𝕜) • ρRem.1 + (S : 𝕜) • ρsNorm.1
        rw [h1, h2]; simp [Rs]
      have haff := Φ.2.affine ρRem ρsNorm hS_pos.le hS_le hΔ
      rw [← hρ_comb] at haff
      have hnorm_val : (Φ.1 ρsNorm).real Δ = ∑ r ∈ s, wS r * qOp Φ Δ (u r) := by
        simpa only [hq_σ] using affine_finset_convexCombo Φ hΔ σ s wS hwS hwS1
      have hS_mul : S * (Φ.1 ρsNorm).real Δ = ∑ r ∈ s, ev r * qOp Φ Δ (u r) := by
        rw [hnorm_val, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [wS]
        rw [← mul_assoc, mul_div_cancel₀ _ hS_pos.ne']
      rw [haff, hS_mul, add_sub_cancel_right]
      have := Φ.2.isProbabilityMeasure ρRem
      have h0 : 0 ≤ (Φ.1 ρRem).real Δ := measureReal_nonneg
      have h1 : (Φ.1 ρRem).real Δ ≤ 1 := by
        simpa [measureReal_def] using measureReal_mono (μ := Φ.1 ρRem) (Set.subset_univ Δ)
      rw [abs_of_nonneg (mul_nonneg h1S_nn h0)]
      nlinarith
  have htri : |RCLike.re (ρ.1 ∘L G).operatorTrace - (Φ.1 ρ).real Δ| ≤
      (1 - S) * ‖G‖ + (1 - S) := by
    calc |RCLike.re (ρ.1 ∘L G).operatorTrace - (Φ.1 ρ).real Δ|
        = |(RCLike.re (ρ.1 ∘L G).operatorTrace - ∑ r ∈ s, ev r * qOp Φ Δ (u r)) -
            ((Φ.1 ρ).real Δ - ∑ r ∈ s, ev r * qOp Φ Δ (u r))| := by ring_nf
      _ ≤ |RCLike.re (ρ.1 ∘L G).operatorTrace - ∑ r ∈ s, ev r * qOp Φ Δ (u r)| +
            |(Φ.1 ρ).real Δ - ∑ r ∈ s, ev r * qOp Φ Δ (u r)| := abs_sub _ _
      _ = |RCLike.re (Rs ∘L G).operatorTrace| +
            |(Φ.1 ρ).real Δ - ∑ r ∈ s, ev r * qOp Φ Δ (u r)| := by rw [htr_diff]
      _ ≤ (1 - S) * ‖G‖ + (1 - S) := add_le_add hRsG_bound haff_bound
  have hlt : (1 - S) * (1 + ‖G‖) < ε := by
    calc (1 - S) * (1 + ‖G‖) < δ * (1 + ‖G‖) :=
          mul_lt_mul_of_pos_right h1S_lt (by positivity)
      _ ≤ (ε / (1 + ‖G‖ + 1)) * (1 + ‖G‖) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg G]
  have hε_eq : ε = |RCLike.re (ρ.1 ∘L G).operatorTrace - (Φ.1 ρ).real Δ| := rfl
  linarith

/-- Full general Hilbert-space Holevo bijection (Section 2.1): one-to-one correspondence between
normalized operator-valued POVMs (vanishing on non-measurable sets) and affine maps from
trace-class density operators `S(H)` to probability measures on `Ω`. -/
noncomputable def holevoOperatorEquiv :
    {G : Set Ω → (H →L[𝕜] H) // IsNormalizedPOVM G ∧ ∀ Δ, ¬ MeasurableSet Δ → G Δ = 0} ≃
      {Ψ : {ρ : H →L[𝕜] H // IsDensityOperator ρ} → Measure Ω // IsAffineOpStateMeasure Ψ} where
  toFun F := ⟨fun ρ ↦ holevoMeasure ρ.2 F.2.1, isAffineOpStateMeasure_holevoMeasure F.2.1⟩
  invFun Φ := ⟨holevoOp Φ, holevoOp_isNormalizedPOVM Φ, fun _ hΔ ↦ holevoOp_nonMeas Φ hΔ⟩
  left_inv F := by
    refine Subtype.ext (funext fun Δ ↦ ?_)
    change holevoOp _ Δ = F.1 Δ
    by_cases hΔ : MeasurableSet Δ
    · refine eq_of_isSymmetric_re_inner_eq (holevoOp_isPositive _ Δ).isSymmetric
        (F.2.1.isPositive hΔ).isSymmetric fun x ↦ ?_
      rw [holevoOp_re_inner_self _ hΔ x]
      by_cases hx : x = 0
      · simp [hx, qOp_zero]
      · rw [qOp_apply_ne_zero _ Δ hx, holevoMeasure_real_apply (rankOneState x hx).2 F.2.1 hΔ]
        let u : H := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
        have hcomp : (rankOneState x hx).1 ∘L F.1 Δ =
            InnerProductSpace.rankOne 𝕜 u ((F.1 Δ).adjoint u) := by
          ext y
          simp [rankOneState_val, u, InnerProductSpace.rankOne_apply,
            ContinuousLinearMap.adjoint_inner_left]
        rw [hcomp, ContinuousLinearMap.operatorTrace_rankOne,
          ContinuousLinearMap.adjoint_inner_left]
        have hxu : x = ((‖x‖ : ℝ) : 𝕜) • u := by
          simp only [u, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),
            RCLike.ofReal_one, one_smul]
        conv_rhs => rw [hxu]
        simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc,
          ← RCLike.ofReal_mul, RCLike.re_ofReal_mul]
        ring
    · rw [holevoOp_nonMeas _ hΔ, F.2.2 Δ hΔ]
  right_inv Φ := by
    refine Subtype.ext (funext fun ρ ↦ Measure.ext fun Δ hΔ ↦ ?_)
    change holevoMeasure ρ.2 (holevoOp_isNormalizedPOVM Φ) Δ = Φ.1 ρ Δ
    have := Φ.2.isProbabilityMeasure ρ
    rw [holevoMeasure_apply ρ.2 (holevoOp_isNormalizedPOVM Φ) hΔ,
      holevo_right_inv_real Φ ρ hΔ, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top (Φ.1 ρ) Δ)]

@[simp]
theorem holevoOperatorEquiv_apply_real
    (F : {G : Set Ω → (H →L[𝕜] H) // IsNormalizedPOVM G ∧ ∀ Δ, ¬ MeasurableSet Δ → G Δ = 0})
    (ρ : {ρ : H →L[𝕜] H // IsDensityOperator ρ}) {Δ : Set Ω} (hΔ : MeasurableSet Δ) :
    ((holevoOperatorEquiv F).1 ρ).real Δ = RCLike.re (ρ.1 ∘L F.1 Δ).operatorTrace :=
  holevoMeasure_real_apply ρ.2 F.2.1 hΔ

/-- Non-vacuity witness for `IsAffineOpStateMeasure` and `holevoOperatorEquiv`. -/
theorem exists_holevoOperatorEquiv_witness :
    ∃ (F : {G : Set Bool → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) //
        IsNormalizedPOVM G ∧ ∀ Δ, ¬ MeasurableSet Δ → G Δ = 0})
      (ρ : {ρ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) // IsDensityOperator ρ}),
      ((holevoOperatorEquiv F).1 ρ).real {true} = 1 ∧
        ((holevoOperatorEquiv F).1 ρ).real {false} = 0 ∧
        holevoOperatorEquiv.symm (holevoOperatorEquiv F) = F := by
  classical
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  let P₀ := InnerProductSpace.rankOne ℂ e₀ e₀
  let P₁ := InnerProductSpace.rankOne ℂ e₁ e₁
  let G : Set Bool → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun Δ ↦ (if true ∈ Δ then P₀ else 0) + (if false ∈ Δ then P₁ else 0)
  have hG : IsNormalizedPOVM G := by
    rw [isNormalizedPOVM_iff]
    refine ⟨fun Δ _ ↦ ?_, ?_, fun Δ _ hdisj ↦ wot_hasSum_iff_inner.mpr fun ψ ξ ↦ ?_⟩
    · refine ((by split_ifs <;> simp [P₀, InnerProductSpace.isPositive_rankOne_self,
        ContinuousLinearMap.isPositive_zero] : (if true ∈ Δ then P₀ else 0).IsPositive).add
        (by split_ifs <;> simp [P₁, InnerProductSpace.isPositive_rankOne_self,
          ContinuousLinearMap.isPositive_zero]))
    · ext x i
      fin_cases i <;>
        simp [G, P₀, P₁, e₀, e₁, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left]
    · have hsum_pt : ∀ (b : Bool) (P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
          HasSum (fun n ↦ ⟪ψ, (if b ∈ Δ n then P else 0) ξ⟫_ℂ)
            ⟪ψ, (if b ∈ ⋃ n, Δ n then P else 0) ξ⟫_ℂ := by
        intro b P; by_cases hb : b ∈ ⋃ n, Δ n
        · rcases Set.mem_iUnion.mp hb with ⟨k, hk⟩
          have hne : ∀ n ≠ k, ⟪ψ, (if b ∈ Δ n then P else 0) ξ⟫_ℂ = 0 := fun n hn ↦ by
            simp [ite_eq_right fun h ↦ Set.disjoint_left.mp (hdisj hn) h hk]
          simpa [hb, hk] using hasSum_single k hne
        · have hzero : ∀ n, ⟪ψ, (if b ∈ Δ n then P else 0) ξ⟫_ℂ = 0 := fun n ↦ by
            simp [ite_eq_right fun h ↦ hb (Set.mem_iUnion.mpr ⟨n, h⟩)]
          simp [hb, hzero]
      simpa [G, inner_add_right] using (hsum_pt true P₀).add (hsum_pt false P₁)
  have hρ : IsDensityOperator P₀ := isDensityOperator_iff.mpr
    ⟨ContinuousLinearMap.rankOne_mem_traceClass e₀ e₀,
     InnerProductSpace.isPositive_rankOne_self e₀,
     by rw [ContinuousLinearMap.operatorTrace_rankOne]; simp [e₀]⟩
  let F : {G : Set Bool → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) //
      IsNormalizedPOVM G ∧ ∀ Δ, ¬ MeasurableSet Δ → G Δ = 0} :=
    ⟨G, hG, fun Δ hΔ ↦ absurd MeasurableSet.of_discrete hΔ⟩
  refine ⟨F, ⟨P₀, hρ⟩, ?_, ?_, holevoOperatorEquiv.symm_apply_apply F⟩
  · rw [holevoOperatorEquiv_apply_real F ⟨P₀, hρ⟩ (MeasurableSet.singleton true)]
    have hc : P₀ ∘L G {true} = P₀ := by
      ext x i; fin_cases i <;>
        simp [G, P₀, P₁, e₀, e₁, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left]
    rw [hc, hρ.operatorTrace, RCLike.one_re]
  · rw [holevoOperatorEquiv_apply_real F ⟨P₀, hρ⟩ (MeasurableSet.singleton false)]
    have hc : P₀ ∘L G {false} = 0 := by
      ext x i; fin_cases i <;>
        simp [G, P₀, P₁, e₀, e₁, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left]
    rw [hc, ContinuousLinearMap.operatorTrace_zero, map_zero]

end OperatorHolevoBijection
end Papers.arxiv_2111_11501
end
