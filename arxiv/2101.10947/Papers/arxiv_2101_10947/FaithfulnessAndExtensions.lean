module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hampus Engsner, "Least Squares Monte Carlo
   applied to Dynamic Monetary Utility Functions", arXiv:2101.10947 (v2),
   https://arxiv.org/abs/2101.10947. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10947.AlgorithmAndModels
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Quantile

/-!
# Cash-Flow Risk/Utility, Law Invariance, Noise Smoothing, and Model Extensions

Extends `arXiv:2101.10947v2` with cash-flow dynamic utility and risk measures (Section 2,
Remark 1), conditional law invariance and dynamic risk/utility structure (Section 2 line 207 &
Section 3.2 line 396), continuous noise smoothing for quantile continuity (Section 3.2, Remark 4),
Section 3.2 Infimum-Lipschitz counterexamples (Corollary 1 and
Theorem 2), and Section 4 Algorithm 1 attainment and model/basis definitions.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2101_10947

/-! ### 1. Cash-Flow Dynamic Utility and Risk Measure (Section 2, Remark 1) -/

section CashFlowRiskAndUtility

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Cash-flow conditional monetary utility $\sum_{s=1}^t L_s + V_t(L, \phi)$ (Remark 1). -/
@[expose] noncomputable def cashFlowUtility {Ω : Type*} {T : ℕ}
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (t : Fin (T + 1)) (ω : Ω) : ℝ :=
  (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < t.val), L s ω) + timePhiValue φ L t ω

/-- Definitional equality for `cashFlowUtility`. -/
lemma cashFlowUtility_def {Ω : Type*} {T : ℕ}
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (t : Fin (T + 1)) :
    cashFlowUtility φ L t = fun ω ↦
      (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < t.val), L s ω) +
        timePhiValue φ L t ω := rfl

/-- Pointwise evaluation of `cashFlowUtility`. -/
lemma cashFlowUtility_apply {Ω : Type*} {T : ℕ}
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (t : Fin (T + 1)) (ω : Ω) :
    cashFlowUtility φ L t ω =
      (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < t.val), L s ω) +
        timePhiValue φ L t ω := rfl

/-- Cash-flow conditional monetary risk measure $\sum_{s=1}^t L_s - V_t(-L, -\rho)$
(Remark 1, using `-ρ`). -/
@[expose] noncomputable def cashFlowRiskMeasure {Ω : Type*} {T : ℕ}
    (ρ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (t : Fin (T + 1)) (ω : Ω) : ℝ :=
  -cashFlowUtility (fun s Y ↦ -ρ s Y) (fun s ↦ -L s) t ω

/-- Definitional equality for `cashFlowRiskMeasure`. -/
lemma cashFlowRiskMeasure_def {Ω : Type*} {T : ℕ}
    (ρ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (t : Fin (T + 1)) :
    cashFlowRiskMeasure ρ L t =
      fun ω ↦ -cashFlowUtility (fun s Y ↦ -ρ s Y) (fun s ↦ -L s) t ω := rfl

/-- Pointwise evaluation of `cashFlowRiskMeasure`. -/
lemma cashFlowRiskMeasure_apply {Ω : Type*} {T : ℕ}
    (ρ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (t : Fin (T + 1)) (ω : Ω) :
    cashFlowRiskMeasure ρ L t ω =
      -cashFlowUtility (fun s Y ↦ -ρ s Y) (fun s ↦ -L s) t ω := rfl

private lemma timePhiValue_inCondL2 {P : Measure Ω} {T : ℕ}
    {H : Fin (T + 1) → MeasurableSpace Ω} {φ : Fin T → (Ω → ℝ) → (Ω → ℝ)}
    (hφ : IsDynamicMonetaryUtility P H φ) {L : Fin T → Ω → ℝ}
    (hL : ∀ s : Fin T, InCondL2 P (H s.succ) (L s)) (t : Fin (T + 1)) :
    InCondL2 P (H t) (timePhiValue φ L t) := by
  induction t using Fin.reverseInduction with
  | last => rw [timePhiValue_terminal]; exact inCondL2_zero P (H (Fin.last T))
  | cast t ih => rw [timePhiValue_step]; exact hφ.mem_range t ((hL t).add ih)

private lemma timePhiValue_zero {P : Measure Ω} {T : ℕ}
    {H : Fin (T + 1) → MeasurableSpace Ω} {φ : Fin T → (Ω → ℝ) → (Ω → ℝ)}
    (hφ : IsDynamicMonetaryUtility P H φ) (t : Fin (T + 1)) :
    timePhiValue φ 0 t =ᵐ[P] 0 := by
  have hL0 : ∀ s : Fin T, InCondL2 P (H s.succ) ((0 : Fin T → Ω → ℝ) s) :=
    fun s ↦ inCondL2_zero P (H s.succ)
  induction t using Fin.reverseInduction with
  | last => rw [timePhiValue_terminal]
  | cast t ih =>
    rw [timePhiValue_step]
    have hsum : (0 : Fin T → Ω → ℝ) t + timePhiValue φ 0 t.succ =ᵐ[P] 0 :=
      ih.mono fun _ hω ↦ by simp [hω]
    have hmem : InCondL2 P (H t.succ) ((0 : Fin T → Ω → ℝ) t + timePhiValue φ 0 t.succ) :=
      (hL0 t).add (timePhiValue_inCondL2 hφ hL0 t.succ)
    have hle1 := hφ.monotone t hmem (inCondL2_zero P (H t.succ)) hsum.le
    have hle2 := hφ.monotone t (inCondL2_zero P (H t.succ)) hmem hsum.symm.le
    filter_upwards [hle1, hle2, hφ.map_zero t] with ω h1 h2 h0
    exact le_antisymm (h1.trans_eq h0) (h0.symm.trans_le h2)

private lemma timePhiValue_update_eq_of_lt {T : ℕ} (φ : Fin T → (Ω → ℝ) → (Ω → ℝ))
    (L : Fin T → Ω → ℝ) (t : Fin T) (L' : Ω → ℝ) {u : Fin (T + 1)} (hu : t.val < u.val) :
    timePhiValue φ (Function.update L t L') u = timePhiValue φ L u := by
  induction u using Fin.reverseInduction with
  | last => simp only [timePhiValue_terminal]
  | cast s ih =>
    have hts : t.val < s.val := hu
    have hs_ne : s ≠ t := fun h ↦ by subst h; exact Nat.lt_irrefl _ hts
    rw [timePhiValue_step, timePhiValue_step, Function.update_of_ne hs_ne,
      ih (Nat.lt_succ_of_lt hts)]

/-- Normalization of `cashFlowUtility` on the zero cash flow (Remark 1). -/
theorem cashFlowUtility_zero {P : Measure Ω} {T : ℕ}
    {H : Fin (T + 1) → MeasurableSpace Ω} {φ : Fin T → (Ω → ℝ) → (Ω → ℝ)}
    (hφ : IsDynamicMonetaryUtility P H φ) (t : Fin (T + 1)) :
    cashFlowUtility φ 0 t =ᵐ[P] 0 :=
  (timePhiValue_zero hφ t).mono fun _ hω ↦ by simp [cashFlowUtility_apply, hω]

/-- Almost-sure monotonicity of `cashFlowUtility` in the cash-flow process `L` (Remark 1). -/
theorem cashFlowUtility_mono_ae {P : Measure Ω} {T : ℕ}
    {H : Fin (T + 1) → MeasurableSpace Ω} {φ : Fin T → (Ω → ℝ) → (Ω → ℝ)}
    (hφ : IsDynamicMonetaryUtility P H φ) {L L' : Fin T → Ω → ℝ}
    (hL : ∀ s : Fin T, InCondL2 P (H s.succ) (L s))
    (hL' : ∀ s : Fin T, InCondL2 P (H s.succ) (L' s))
    (hle : ∀ s : Fin T, L s ≤ᵐ[P] L' s) (t : Fin (T + 1)) :
    cashFlowUtility φ L t ≤ᵐ[P] cashFlowUtility φ L' t := by
  have hval : ∀ u : Fin (T + 1), timePhiValue φ L u ≤ᵐ[P] timePhiValue φ L' u := by
    intro u; induction u using Fin.reverseInduction with
    | last => rw [timePhiValue_terminal, timePhiValue_terminal]
    | cast s ih =>
      rw [timePhiValue_step, timePhiValue_step]
      exact hφ.monotone s ((hL s).add (timePhiValue_inCondL2 hφ hL s.succ))
        ((hL' s).add (timePhiValue_inCondL2 hφ hL' s.succ))
        (by filter_upwards [hle s, ih] with ω h1 h2; exact add_le_add h1 h2)
  filter_upwards [ae_all_iff.mpr hle, hval t] with ω hs hv
  simp only [cashFlowUtility_apply]; exact add_le_add (Finset.sum_le_sum fun s _ ↦ hs s) hv

/-- Cash-translation equivariance of `cashFlowUtility` for a perturbation `lam` at step `t`
(Remark 1). -/
theorem cashFlowUtility_trans_equivariant_step {P : Measure Ω} {T : ℕ}
    {H : Fin (T + 1) → MeasurableSpace Ω} {φ : Fin T → (Ω → ℝ) → (Ω → ℝ)}
    (hφ : IsDynamicMonetaryUtility P H φ) {L : Fin T → Ω → ℝ}
    (hL : ∀ s : Fin T, InCondL2 P (H s.succ) (L s))
    (t : Fin T) {lam : Ω → ℝ} (hlam : InCondL2 P (H t.castSucc) lam) :
    cashFlowUtility φ (Function.update L t (L t + lam)) t.castSucc =ᵐ[P]
      fun ω ↦ cashFlowUtility φ L t.castSucc ω + lam ω := by
  have hmem : InCondL2 P (H t.succ) (L t + timePhiValue φ L t.succ) :=
    (hL t).add (timePhiValue_inCondL2 hφ hL t.succ)
  have hstep :
      timePhiValue φ (Function.update L t (L t + lam)) t.castSucc =ᵐ[P]
        fun ω ↦ timePhiValue φ L t.castSucc ω + lam ω := by
    rw [timePhiValue_step, timePhiValue_step, Function.update_self,
      timePhiValue_update_eq_of_lt φ L t (L t + lam) (Nat.lt_succ_self t.val), add_right_comm]
    exact hφ.trans_equivariant t hmem hlam
  have hsum : ∀ ω : Ω,
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < t.castSucc.val),
        Function.update L t (L t + lam) s ω =
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < t.castSucc.val), L s ω := by
    intro ω
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_lt : s.val < t.val := (Finset.mem_filter.mp hs).2
    have hs_ne : s ≠ t := fun h ↦ by subst h; exact Nat.lt_irrefl _ hs_lt
    rw [Function.update_of_ne hs_ne]
  filter_upwards [hstep] with ω hω
  simp only [cashFlowUtility_apply]
  rw [hsum ω, hω]
  ring

/-- Cash-translation equivariance of `cashFlowUtility` for a perturbation `lam` at any past
step `s < t` (Remark 1). -/
theorem cashFlowUtility_trans_equivariant_past {T : ℕ}
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ)
    {t : Fin (T + 1)} {s : Fin T} (hs : s.val < t.val) (lam : Ω → ℝ) :
    cashFlowUtility φ (Function.update L s (L s + lam)) t =
      fun ω ↦ cashFlowUtility φ L t ω + lam ω := by
  ext ω
  simp only [cashFlowUtility_apply]
  rw [timePhiValue_update_eq_of_lt φ L s (L s + lam) hs]
  let S : Finset (Fin T) := Finset.univ.filter (fun u : Fin T ↦ u.val < t.val)
  have hs_mem : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
  have hsum_upd :
      ∑ u ∈ S, Function.update L s (L s + lam) u ω = (∑ u ∈ S, L u ω) + lam ω := by
    rw [← Finset.add_sum_erase _ _ hs_mem, Function.update_self, Pi.add_apply]
    have hrest :
        ∑ u ∈ S.erase s, Function.update L s (L s + lam) u ω = ∑ u ∈ S.erase s, L u ω :=
      Finset.sum_congr rfl fun u hu ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
    rw [hrest, add_right_comm, Finset.add_sum_erase S (fun u ↦ L u ω) hs_mem]
  change (∑ u ∈ S, Function.update L s (L s + lam) u ω) + timePhiValue φ L t ω =
    ((∑ u ∈ S, L u ω) + timePhiValue φ L t ω) + lam ω
  rw [hsum_upd]
  ring

private lemma isDynamicMonetaryUtility_neg_riskMeasure {P : Measure Ω} {T : ℕ}
    {H : Fin (T + 1) → MeasurableSpace Ω} {ρ : Fin T → (Ω → ℝ) → (Ω → ℝ)}
    (hρ : IsDynamicMonetaryRiskMeasure P H ρ) :
    IsDynamicMonetaryUtility P H (fun s Y ↦ -ρ s Y) where
  mem_range t _ hY := (hρ.mem_range t hY).neg
  trans_equivariant t Y lam hY hlam := by
    filter_upwards [hρ.trans_invariant t hY hlam] with ω hω
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply] at hω ⊢
    linarith
  monotone t Y Y' hY hY' hle :=
    (hρ.antitone t hY hY' hle).mono fun _ hω ↦ neg_le_neg hω
  map_zero t := (hρ.map_zero t).mono fun _ hω ↦ by simp [hω]

/-- Normalization of `cashFlowRiskMeasure` on the zero cash flow (Remark 1). -/
theorem cashFlowRiskMeasure_zero {P : Measure Ω} {T : ℕ}
    {H : Fin (T + 1) → MeasurableSpace Ω} {ρ : Fin T → (Ω → ℝ) → (Ω → ℝ)}
    (hρ : IsDynamicMonetaryRiskMeasure P H ρ) (t : Fin (T + 1)) :
    cashFlowRiskMeasure ρ 0 t =ᵐ[P] 0 := by
  have h0 : (fun _ : Fin T ↦ -(0 : Ω → ℝ)) = 0 := by ext s ω; simp
  filter_upwards [cashFlowUtility_zero (isDynamicMonetaryUtility_neg_riskMeasure hρ) t] with ω hω
  simp only [cashFlowRiskMeasure_apply, Pi.zero_apply] at hω ⊢; rw [h0, hω, neg_zero]

/-- Almost-sure monotonicity of `cashFlowRiskMeasure` in the liability cash-flow process `L`
(Remark 1). -/
theorem cashFlowRiskMeasure_mono_ae {P : Measure Ω} {T : ℕ}
    {H : Fin (T + 1) → MeasurableSpace Ω} {ρ : Fin T → (Ω → ℝ) → (Ω → ℝ)}
    (hρ : IsDynamicMonetaryRiskMeasure P H ρ) {L L' : Fin T → Ω → ℝ}
    (hL : ∀ s : Fin T, InCondL2 P (H s.succ) (L s))
    (hL' : ∀ s : Fin T, InCondL2 P (H s.succ) (L' s))
    (hle : ∀ s : Fin T, L s ≤ᵐ[P] L' s) (t : Fin (T + 1)) :
    cashFlowRiskMeasure ρ L t ≤ᵐ[P] cashFlowRiskMeasure ρ L' t :=
  (cashFlowUtility_mono_ae (isDynamicMonetaryUtility_neg_riskMeasure hρ)
    (fun s ↦ (hL' s).neg) (fun s ↦ (hL s).neg)
    (fun s ↦ (hle s).mono fun _ h ↦ neg_le_neg h) t).mono fun _ hω ↦ neg_le_neg hω

/-- Cash-flow conditional monetary risk measure $-\sum_{s=1}^t L_s - V_t(L, \rho(-\cdot))$ on
an asset cash-flow process `L` (Remark 1). -/
@[expose] noncomputable def assetCashFlowRiskMeasure {Ω : Type*} {T : ℕ}
    (ρ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (t : Fin (T + 1)) (ω : Ω) : ℝ :=
  -cashFlowUtility (fun s Y ↦ ρ s (-Y)) L t ω

/-- Definitional equality for `assetCashFlowRiskMeasure`. -/
lemma assetCashFlowRiskMeasure_def {Ω : Type*} {T : ℕ}
    (ρ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (t : Fin (T + 1)) :
    assetCashFlowRiskMeasure ρ L t =
      fun ω ↦ -cashFlowUtility (fun s Y ↦ ρ s (-Y)) L t ω := rfl

/-- Pointwise evaluation of `assetCashFlowRiskMeasure`. -/
lemma assetCashFlowRiskMeasure_apply {Ω : Type*} {T : ℕ}
    (ρ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (t : Fin (T + 1)) (ω : Ω) :
    assetCashFlowRiskMeasure ρ L t ω =
      -cashFlowUtility (fun s Y ↦ ρ s (-Y)) L t ω := rfl

/-- Normalization of `assetCashFlowRiskMeasure` on the zero cash flow (Remark 1). -/
theorem assetCashFlowRiskMeasure_zero {P : Measure Ω} {T : ℕ}
    {H : Fin (T + 1) → MeasurableSpace Ω} {ρ : Fin T → (Ω → ℝ) → (Ω → ℝ)}
    (hρ : IsDynamicMonetaryRiskMeasure P H ρ) (t : Fin (T + 1)) :
    assetCashFlowRiskMeasure ρ 0 t =ᵐ[P] 0 := by
  filter_upwards [cashFlowUtility_zero (IsDynamicMonetaryUtility.of_riskMeasure hρ) t] with ω hω
  simp only [Pi.zero_apply] at hω
  simp only [assetCashFlowRiskMeasure_apply, Pi.zero_apply, hω, neg_zero]

/-- Almost-sure antitonicity of `assetCashFlowRiskMeasure` in the asset cash-flow process `L`
(Remark 1). -/
theorem assetCashFlowRiskMeasure_anti_ae {P : Measure Ω} {T : ℕ}
    {H : Fin (T + 1) → MeasurableSpace Ω} {ρ : Fin T → (Ω → ℝ) → (Ω → ℝ)}
    (hρ : IsDynamicMonetaryRiskMeasure P H ρ) {L L' : Fin T → Ω → ℝ}
    (hL : ∀ s : Fin T, InCondL2 P (H s.succ) (L s))
    (hL' : ∀ s : Fin T, InCondL2 P (H s.succ) (L' s))
    (hle : ∀ s : Fin T, L s ≤ᵐ[P] L' s) (t : Fin (T + 1)) :
    assetCashFlowRiskMeasure ρ L' t ≤ᵐ[P] assetCashFlowRiskMeasure ρ L t :=
  (cashFlowUtility_mono_ae (IsDynamicMonetaryUtility.of_riskMeasure hρ) hL hL' hle t).mono
    fun _ hω ↦ neg_le_neg hω

/-- Cash-translation invariance of `assetCashFlowRiskMeasure` for a perturbation `lam` at
step `t` (Remark 1). -/
theorem assetCashFlowRiskMeasure_trans_invariant_step {P : Measure Ω} {T : ℕ}
    {H : Fin (T + 1) → MeasurableSpace Ω} {ρ : Fin T → (Ω → ℝ) → (Ω → ℝ)}
    (hρ : IsDynamicMonetaryRiskMeasure P H ρ) {L : Fin T → Ω → ℝ}
    (hL : ∀ s : Fin T, InCondL2 P (H s.succ) (L s))
    (t : Fin T) {lam : Ω → ℝ} (hlam : InCondL2 P (H t.castSucc) lam) :
    assetCashFlowRiskMeasure ρ (Function.update L t (L t + lam)) t.castSucc =ᵐ[P]
      fun ω ↦ assetCashFlowRiskMeasure ρ L t.castSucc ω - lam ω := by
  filter_upwards [cashFlowUtility_trans_equivariant_step
    (IsDynamicMonetaryUtility.of_riskMeasure hρ) hL t hlam] with ω hω
  simp only [assetCashFlowRiskMeasure_apply]
  rw [hω]
  ring

end CashFlowRiskAndUtility

/-! ### 2. Conditional Law Invariance and Dynamic Risk/Utility Structure -/

section LawInvarianceAndVaRStructure

variable {Ω : Type*} {m0 : MeasurableSpace Ω} [@StandardBorelSpace Ω m0] [Nonempty Ω]

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
private lemma condLaw_ae_eq_of_condExp_indicator_eq (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0) {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (heq : ∀ s : Set ℝ, MeasurableSet s →
      P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mHt] =ᵐ[P]
        P[(Y ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mHt]) :
    ∀ᵐ ω ∂P, condLaw P mHt X ω = condLaw P mHt Y ω := by
  let X' : Ω → ℝ := hX.mk X; let Y' : Ω → ℝ := hY.mk Y
  have hce_mk : ∀ {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (q : ℚ),
      P[(Z ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) | mHt] =ᵐ[P]
        P[((hZ.mk Z) ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) | mHt] := by
    intro Z hZ q; refine condExp_congr_ae (hZ.ae_eq_mk.mono fun ω hω ↦ ?_)
    have hω' : Z ω = hZ.mk Z ω := hω
    by_cases hle : Z ω ≤ (q : ℝ)
    · have hle' : hZ.mk Z ω ≤ (q : ℝ) := hω' ▸ hle; simp [Set.indicator, hle, hle']
    · have hle' : ¬ hZ.mk Z ω ≤ (q : ℝ) := hω' ▸ hle; simp [Set.indicator, hle, hle']
  rw [condLaw_congr_ae P mHt hX.ae_eq_mk, condLaw_congr_ae P mHt hY.ae_eq_mk]
  have hrat : ∀ q : ℚ, ∀ᵐ ω ∂P,
      cdf (condLaw P mHt X' ω) (q : ℝ) = cdf (condLaw P mHt Y' ω) (q : ℝ) := fun q ↦ by
    have h1 := condDistrib_ae_eq_condExp (μ := P) (mβ := mHt) (id_measurable_of_le hm)
      hX.measurable_mk measurableSet_Iic (s := Set.Iic (q : ℝ))
    have h2 := condDistrib_ae_eq_condExp (μ := P) (mβ := mHt) (id_measurable_of_le hm)
      hY.measurable_mk measurableSet_Iic (s := Set.Iic (q : ℝ))
    filter_upwards [h1, h2, heq (Set.Iic (q : ℝ)) measurableSet_Iic,
      hce_mk hX q, hce_mk hY q] with ω hω1 hω2 hω3 hω4 hω5
    rw [condLaw_def, condLaw_def]; simp only [MeasurableSpace.comap_id, id_eq] at hω1 hω2
    rw [cdf_eq_real, cdf_eq_real, hω1, hω2, ← hω4, ← hω5, hω3]
  filter_upwards [ae_all_iff.mpr hrat] with ω hω
  refine (Measure.cdf_eq_iff _ _).mp ?_; ext x
  obtain ⟨u, hu⟩ := rat_seq_tendsto_nhdsWithin_Ioi x
  have hu' : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝[≥] x) :=
    hu.mono_right (nhdsWithin_mono x Set.Ioi_subset_Ici_self)
  exact tendsto_nhds_unique (((cdf (condLaw P mHt X' ω)).right_continuous x).tendsto.comp hu')
    ((((cdf (condLaw P mHt Y' ω)).right_continuous x).tendsto.comp hu').congr
      fun n ↦ (hω (u n)).symm)

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
private lemma condExp_indicator_neg_eq (P : Measure Ω) {mHt : MeasurableSpace Ω}
    {X Y : Ω → ℝ}
    (heq : ∀ s : Set ℝ, MeasurableSet s →
      P[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mHt] =ᵐ[P]
        P[(Y ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mHt])
    (s : Set ℝ) (hs : MeasurableSet s) :
    P[((-X) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mHt] =ᵐ[P]
      P[((-Y) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mHt] :=
  heq (Neg.neg ⁻¹' s) (measurable_neg hs)

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- **Conditional law invariance of `costOfCapitalUtility`** (Section 2, line 207). -/
theorem costOfCapitalUtility_isCondLawInvariant (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {ρt : (Ω → ℝ) → (Ω → ℝ)} (ηt : ℝ)
    (hρ_law : IsCondLawInvariant P mHt ρt)
    (hρ_meas : ∀ {Z : Ω → ℝ}, AEMeasurable Z P → AEStronglyMeasurable[mHt] (ρt Z) P) :
    IsCondLawInvariant P mHt (costOfCapitalUtility P mHt ρt ηt) := by
  intro X Y hX hY heq
  have hRX_eq_RY : ρt (-X) =ᵐ[P] ρt (-Y) := hρ_law hX.neg hY.neg (condExp_indicator_neg_eq P heq)
  let R : Ω → ℝ := (hρ_meas hX.neg).mk (ρt (-X))
  have hR_sm : StronglyMeasurable[mHt] R := (hρ_meas hX.neg).stronglyMeasurable_mk
  have hRX_R : ρt (-X) =ᵐ[P] R := (hρ_meas hX.neg).ae_eq_mk
  have hRY_R : ρt (-Y) =ᵐ[P] R := hRX_eq_RY.symm.trans hRX_R
  let X' : Ω → ℝ := hX.mk X; let Y' : Ω → ℝ := hY.mk Y
  have hlaw_ae : ∀ᵐ ω ∂P, condLaw P mHt X' ω = condLaw P mHt Y' ω := by
    rw [← condLaw_congr_ae P mHt hX.ae_eq_mk, ← condLaw_congr_ae P mHt hY.ae_eq_mk]
    exact condLaw_ae_eq_of_condExp_indicator_eq P hm hX hY heq
  let f : Ω × ℝ → ℝ := fun p ↦ max (R p.1 - p.2) 0
  have hf_meas_prod :
      @Measurable (Ω × ℝ) ℝ (mHt.prod Real.measurableSpace) Real.measurableSpace f :=
    ((hR_sm.measurable.comp measurable_fst).sub measurable_snd).sup measurable_const
  have hf_meas0 :
      @Measurable (Ω × ℝ) ℝ (m0.prod Real.measurableSpace) Real.measurableSpace f :=
    hf_meas_prod.mono (MeasurableSpace.prod_mono hm le_rfl) le_rfl
  have htrunc_meas : ∀ (n : ℕ) (Z' : Ω → ℝ), @Measurable Ω ℝ m0 Real.measurableSpace Z' →
      @Measurable Ω ℝ m0 Real.measurableSpace (fun ω ↦ min (f (ω, Z' ω)) (n : ℝ)) :=
    fun n _ hZ' ↦ (hf_meas0.comp (measurable_id.prodMk hZ')).min measurable_const
  have htrunc_int : ∀ (n : ℕ) (Z' : Ω → ℝ), @Measurable Ω ℝ m0 Real.measurableSpace Z' →
      Integrable (fun ω ↦ min (f (ω, Z' ω)) (n : ℝ)) P := fun n Z' hZ' ↦
    Integrable.of_bound (htrunc_meas n Z' hZ').aestronglyMeasurable (n : ℝ) (ae_of_all P fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg n))]
      exact min_le_right _ _)
  have htrunc_eq : ∀ n : ℕ,
      ∫ ω, min (f (ω, X' ω)) (n : ℝ) ∂P = ∫ ω, min (f (ω, Y' ω)) (n : ℝ) ∂P := fun n ↦ by
    let fn : Ω × ℝ → ℝ := fun p ↦ min (f p) (n : ℝ)
    have hfn_sm : @StronglyMeasurable (Ω × ℝ) ℝ _ (mHt.prod Real.measurableSpace) fn :=
      (hf_meas_prod.min measurable_const).stronglyMeasurable
    have hdisX := condExp_prod_ae_eq_integral_condDistrib (μ := P) (mβ := mHt)
      (id_measurable_of_le hm)
      hX.measurable_mk.aemeasurable hfn_sm (htrunc_int n X' hX.measurable_mk)
    have hdisY := condExp_prod_ae_eq_integral_condDistrib (μ := P) (mβ := mHt)
      (id_measurable_of_le hm)
      hY.measurable_mk.aemeasurable hfn_sm (htrunc_int n Y' hY.measurable_mk)
    simp only [MeasurableSpace.comap_id, id_eq] at hdisX hdisY
    rw [← integral_condExp (μ := P) hm (f := fun ω ↦ fn (ω, X' ω)),
      ← integral_condExp (μ := P) hm (f := fun ω ↦ fn (ω, Y' ω)),
      integral_congr_ae hdisX, integral_congr_ae hdisY]
    refine integral_congr_ae (hlaw_ae.mono fun ω hω ↦ ?_)
    dsimp only; rw [← condLaw_def, ← condLaw_def, hω]
  have hint_aux : ∀ {U V : Ω → ℝ}, @Measurable Ω ℝ m0 Real.measurableSpace U →
      @Measurable Ω ℝ m0 Real.measurableSpace V →
      (∀ n : ℕ, ∫ ω, min (f (ω, U ω)) (n : ℝ) ∂P = ∫ ω, min (f (ω, V ω)) (n : ℝ) ∂P) →
      Integrable (fun ω ↦ f (ω, U ω)) P → Integrable (fun ω ↦ f (ω, V ω)) P := by
    intro U V hU hV heq_n hU_int
    refine ⟨(hf_meas0.comp (measurable_id.prodMk hV)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    let g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (min (f (ω, V ω)) (n : ℝ))
    have hg_meas : ∀ n : ℕ, @Measurable Ω ℝ≥0∞ m0 _ (g n) :=
      fun n ↦ ENNReal.measurable_ofReal.comp (htrunc_meas n V hV)
    have hg_mono : Monotone g :=
      fun m n hmn ω ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn))
    have hsup_pt : ∀ ω, (⨆ n : ℕ, g n ω) = ‖f (ω, V ω)‖ₑ := fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_max_right _ _)]
      obtain ⟨N, hN⟩ := exists_nat_ge (f (ω, V ω))
      refine tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hg_mono hmn ω)
        (tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_)
      simp only [g, min_eq_left (hN.trans (Nat.cast_le.mpr hn))]
    simp_rw [← hsup_pt]; rw [@lintegral_iSup Ω m0 P g hg_meas hg_mono]
    refine (iSup_le fun n ↦ ?_).trans_lt hU_int.2
    rw [← ofReal_integral_eq_lintegral_ofReal (htrunc_int n V hV)
      (ae_of_all P fun _ ↦ le_min (le_max_right _ _) (Nat.cast_nonneg n)), ← heq_n n,
      ofReal_integral_eq_lintegral_ofReal (htrunc_int n U hU)
      (ae_of_all P fun _ ↦ le_min (le_max_right _ _) (Nat.cast_nonneg n))]
    refine lintegral_mono fun _ ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hint_iff : Integrable (fun ω ↦ f (ω, X' ω)) P ↔ Integrable (fun ω ↦ f (ω, Y' ω)) P :=
    ⟨hint_aux hX.measurable_mk hY.measurable_mk htrunc_eq,
     hint_aux hY.measurable_mk hX.measurable_mk (fun n ↦ (htrunc_eq n).symm)⟩
  have hceX_congr :
      P[fun ω ↦ max (ρt (-X) ω - X ω) 0 | mHt] =ᵐ[P] P[fun ω ↦ f (ω, X' ω) | mHt] :=
    condExp_congr_ae (by
      filter_upwards [hRX_R, hX.ae_eq_mk] with ω h1 h2; dsimp [f, X']; rw [h1, h2])
  have hceY_congr :
      P[fun ω ↦ max (ρt (-Y) ω - Y ω) 0 | mHt] =ᵐ[P] P[fun ω ↦ f (ω, Y' ω) | mHt] :=
    condExp_congr_ae (by
      filter_upwards [hRY_R, hY.ae_eq_mk] with ω h1 h2; dsimp [f, Y']; rw [h1, h2])
  have hce_fg : P[fun ω ↦ f (ω, X' ω) | mHt] =ᵐ[P] P[fun ω ↦ f (ω, Y' ω) | mHt] := by
    by_cases hintX : Integrable (fun ω ↦ f (ω, X' ω)) P
    · have hdisX := condExp_prod_ae_eq_integral_condDistrib (μ := P) (mβ := mHt)
        (id_measurable_of_le hm)
        hX.measurable_mk.aemeasurable hf_meas_prod.stronglyMeasurable hintX
      have hdisY := condExp_prod_ae_eq_integral_condDistrib (μ := P) (mβ := mHt)
        (id_measurable_of_le hm)
        hY.measurable_mk.aemeasurable hf_meas_prod.stronglyMeasurable (hint_iff.mp hintX)
      filter_upwards [hdisX, hdisY, hlaw_ae] with ω h1 h2 hlaw
      simp only [MeasurableSpace.comap_id, id_eq] at h1 h2
      rw [h1, h2, ← condLaw_def, ← condLaw_def, hlaw]
    · rw [condExp_of_not_integrable hintX, condExp_of_not_integrable (mt hint_iff.mpr hintX)]
  filter_upwards [hRX_eq_RY, hceX_congr, hceY_congr, hce_fg] with ω h1 h2 h3 h4
  simp only [costOfCapitalUtility_apply]; rw [h1, h2, h3, h4]

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- **Conditional law invariance of `condVaR`** (Section 3.2, line 396). -/
theorem condVaR_isCondLawInvariant (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0) (α : ℝ) :
    IsCondLawInvariant P mHt (fun Y ↦ condVaR P mHt Y α) := by
  intro X Y hX hY heq
  filter_upwards [condLaw_ae_eq_of_condExp_indicator_eq P hm hX.neg hY.neg
    (condExp_indicator_neg_eq P heq)] with ω hlaw
  simp only [condVaR_def, condQuantile_def, hlaw]

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
private lemma condQuantile_add_ae_eq (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {Z c : Ω → ℝ} (hZ : AEMeasurable Z P) (hc : AEStronglyMeasurable[mHt] c P)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    condQuantile P mHt (Z + c) u =ᵐ[P] fun ω ↦ condQuantile P mHt Z u ω + c ω := by
  let Z' : Ω → ℝ := hZ.mk Z; let c' : Ω → ℝ := hc.mk c
  have hc'_sm : StronglyMeasurable[mHt] c' := hc.stronglyMeasurable_mk
  have hlawZC : condLaw P mHt (Z + c) = condLaw P mHt (Z' + c') :=
    condLaw_congr_ae P mHt (hZ.ae_eq_mk.add hc.ae_eq_mk)
  have hlawZ : condLaw P mHt Z = condLaw P mHt Z' := condLaw_congr_ae P mHt hZ.ae_eq_mk
  have hrat : ∀ q : ℚ, ∀ᵐ ω ∂P,
      cdf (condLaw P mHt (Z' + c') ω) (q : ℝ) =
        cdf (condLaw P mHt Z' ω) ((q : ℝ) - c' ω) := fun q ↦ by
    have h1 := condDistrib_ae_eq_condExp (μ := P) (mβ := mHt) (id_measurable_of_le hm)
      (hZ.measurable_mk.add (hc'_sm.mono hm).measurable) measurableSet_Iic (s := Set.Iic (q : ℝ))
    let f : Ω × ℝ → ℝ := fun p ↦ if p.2 ≤ (q : ℝ) - c' p.1 then 1 else 0
    have hf_sm : @StronglyMeasurable (Ω × ℝ) ℝ _ (mHt.prod Real.measurableSpace) f :=
      stronglyMeasurable_const.ite (measurableSet_le measurable_snd
        (measurable_const.sub (@Measurable.comp (Ω × ℝ) Ω ℝ
          (mHt.prod Real.measurableSpace) mHt Real.measurableSpace
          c' Prod.fst hc'_sm.measurable measurable_fst))) stronglyMeasurable_const
    have hf_int : Integrable (fun ω ↦ f (ω, Z' ω)) P :=
      Integrable.of_bound ((hf_sm.mono (MeasurableSpace.prod_mono hm le_rfl)).comp_measurable
        (measurable_id.prodMk hZ.measurable_mk)).aestronglyMeasurable 1
        (ae_of_all P fun _ ↦ by dsimp [f]; split_ifs <;> norm_num)
    have h2 := condExp_prod_ae_eq_integral_condDistrib (μ := P) (mβ := mHt)
      (id_measurable_of_le hm) hZ.measurable_mk.aemeasurable hf_sm hf_int
    have hce_eq : P[((Z' + c') ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) | mHt] =
        P[fun ω ↦ f (ω, Z' ω) | mHt] := by
      congr 1; ext ω
      simp only [f, Set.indicator, Set.mem_preimage, Pi.add_apply, Set.mem_Iic, le_sub_iff_add_le]
    simp only [MeasurableSpace.comap_id, id_eq] at h1 h2; rw [hce_eq] at h1
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [cdf_eq_real, condLaw_def, hω1, hω2]
    have hset : ∀ y : ℝ, f (ω, y) = (Set.Iic ((q : ℝ) - c' ω)).indicator (fun _ ↦ (1 : ℝ)) y := by
      intro y; by_cases hle : y ≤ (q : ℝ) - c' ω <;> simp [f, Set.indicator, hle]
    simp_rw [hset]; rw [integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one,
      ← cdf_eq_real, ← condLaw_def]
  filter_upwards [ae_all_iff.mpr hrat, hc.ae_eq_mk] with ω hω hc_ω
  have hcdf_all : ∀ x : ℝ,
      cdf (condLaw P mHt (Z' + c') ω) x = cdf (condLaw P mHt Z' ω) (x - c' ω) := fun x ↦ by
    obtain ⟨s, hs⟩ := rat_seq_tendsto_nhdsWithin_Ioi x
    have hs_ici : Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝[≥] x) :=
      hs.mono_right (nhdsWithin_mono x Set.Ioi_subset_Ici_self)
    have hs_shift : Tendsto (fun n ↦ (s n : ℝ) - c' ω) atTop (𝓝[≥] (x - c' ω)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(tendsto_nhdsWithin_iff.mp hs_ici).1.sub tendsto_const_nhds,
        (tendsto_nhdsWithin_iff.mp hs_ici).2.mono fun n hn ↦ by
          simp only [Set.mem_Ici] at hn ⊢; linarith⟩
    exact tendsto_nhds_unique
      (((cdf (condLaw P mHt (Z' + c') ω)).right_continuous x).tendsto.comp hs_ici)
      ((((cdf (condLaw P mHt Z' ω)).right_continuous (x - c' ω)).tendsto.comp hs_shift).congr
        fun n ↦ (hω (s n)).symm)
  rw [condQuantile_def, condQuantile_def, hlawZC, hlawZ, hc_ω]
  refine le_antisymm ?_ ?_
  · rw [Measure.quantile_le_iff _ hu.1 hu.2, hcdf_all, add_sub_cancel_right]
    exact Measure.le_cdf_quantile _ hu.2
  · rw [← le_sub_iff_add_le, Measure.quantile_le_iff _ hu.1 hu.2, ← hcdf_all]
    exact Measure.le_cdf_quantile _ hu.2

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- **`condVaR` forms a dynamic monetary risk measure** (Section 3.2, line 396). -/
theorem condVaR_isDynamicMonetaryRiskMeasure (P : Measure Ω) [IsProbabilityMeasure P]
    {T : ℕ} {H : Fin (T + 1) → MeasurableSpace Ω} (hH : ∀ t : Fin (T + 1), H t ≤ m0)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsDynamicMonetaryRiskMeasure P H (fun t Y ↦ condVaR P (H t.castSucc) Y α) where
  mem_range t Y hY := by
    simpa only [neg_neg] using condVaR_neg_inCondL2 P (hH t.castSucc) hY.neg.2 hα
  trans_invariant t Y lam hY hlam := by
    have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
    have hneg : -(Y + lam) = -Y + -lam := neg_add Y lam
    filter_upwards [condQuantile_add_ae_eq P (hH t.castSucc)
      (hY.neg.1.mono (hH t.succ)).aemeasurable hlam.neg.1 h1α] with ω hω
    change condQuantile P (H t.castSucc) (-(Y + lam)) (1 - α) ω =
      condQuantile P (H t.castSucc) (-Y) (1 - α) ω - lam ω
    rw [hneg, hω, Pi.neg_apply]; linarith
  antitone t Y Y' hY hY' hle := by
    simpa only [neg_neg] using condVaR_neg_mono_ae P (hH t.castSucc)
      (hY'.neg.1.mono (hH t.succ)).aemeasurable (hY.neg.1.mono (hH t.succ)).aemeasurable
      (hle.mono fun _ hω ↦ neg_le_neg hω) hα
  map_zero t := by
    have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
    have hrat : ∀ q : ℚ, ∀ᵐ ω ∂P,
        cdf (condLaw P (H t.castSucc) 0 ω) (q : ℝ) = if 0 ≤ (q : ℝ) then 1 else 0 := fun q ↦ by
      have h1 := condDistrib_ae_eq_condExp (μ := P) (mβ := H t.castSucc)
        (Y := (0 : Ω → ℝ)) (id_measurable_of_le (hH t.castSucc))
        (measurable_const (a := (0 : ℝ))) measurableSet_Iic (s := Set.Iic (q : ℝ))
      have hpre : ((0 : Ω → ℝ) ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) =
          fun _ ↦ if 0 ≤ (q : ℝ) then 1 else 0 := by ext; simp [Set.indicator]
      simp only [MeasurableSpace.comap_id, id_eq] at h1
      rw [hpre, condExp_const (hH t.castSucc)] at h1
      filter_upwards [h1] with ω hω
      rw [cdf_eq_real, condLaw_def, hω]
    filter_upwards [ae_all_iff.mpr hrat] with ω hω
    have hcdf0 :
        ∀ r : ℝ, cdf (condLaw P (H t.castSucc) 0 ω) r = if 0 ≤ r then 1 else 0 := fun r ↦ by
      obtain ⟨s, hs⟩ := rat_seq_tendsto_nhdsWithin_Ioi r
      have hs_ici : Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝[≥] r) :=
        hs.mono_right (nhdsWithin_mono r Set.Ioi_subset_Ici_self)
      have hlim_rhs : Tendsto (fun n ↦ (if 0 ≤ (s n : ℝ) then (1 : ℝ) else 0)) atTop
          (𝓝 (if 0 ≤ r then 1 else 0)) := by
        by_cases hr : 0 ≤ r
        · have hev : ∀ᶠ n in atTop, (if 0 ≤ (s n : ℝ) then (1 : ℝ) else 0) = 1 :=
            (tendsto_nhdsWithin_iff.mp hs_ici).2.mono fun n hn ↦
              ite_eq_left_iff.mpr fun h ↦ (h (hr.trans (Set.mem_Ici.mp hn))).elim
          simp only [hr, ↓reduceIte]; exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
        · push Not at hr
          have hev : ∀ᶠ n in atTop, (if 0 ≤ (s n : ℝ) then (1 : ℝ) else 0) = 0 :=
            ((tendsto_nhdsWithin_iff.mp hs_ici).1.eventually (gt_mem_nhds hr)).mono fun n hn ↦
              ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hn h).elim
          simp only [not_le.mpr hr, ↓reduceIte]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      exact tendsto_nhds_unique
        (((cdf (condLaw P (H t.castSucc) 0 ω)).right_continuous r).tendsto.comp hs_ici)
        (hlim_rhs.congr fun n ↦ (hω (s n)).symm)
    rw [condVaR_def, neg_zero, condQuantile_def]
    refine le_antisymm ?_ ?_
    · rw [Measure.quantile_le_iff _ h1α.1 h1α.2, hcdf0]; simp [h1α.2.le]
    · refine le_of_not_gt fun hlt ↦ ?_
      have hlt' : (condLaw P (H t.castSucc) 0 ω).quantile (1 - α) < (0 : ℝ) := hlt
      have hle := Measure.le_cdf_quantile (condLaw P (H t.castSucc) 0 ω) h1α.2
      rw [hcdf0, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hlt' h).elim] at hle; linarith [h1α.1]

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- **`condCostOfCapitalVaR` forms a dynamic monetary utility function** (Section 3.2, line 396). -/
theorem condCostOfCapitalVaR_isDynamicMonetaryUtility (P : Measure Ω) [IsProbabilityMeasure P]
    {T : ℕ} {H : Fin (T + 1) → MeasurableSpace Ω} (hH : ∀ t : Fin (T + 1), H t ≤ m0)
    {η : Fin T → ℝ} (hη : ∀ t : Fin T, 0 ≤ η t)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsDynamicMonetaryUtility P H
      (fun t Y ↦ condCostOfCapitalVaR P (H t.castSucc) (η t) α Y) :=
  costOfCapitalUtility_isDynamicMonetaryUtility hH
    (condVaR_isDynamicMonetaryRiskMeasure P hH hα) hη

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- **`condCostOfCapitalVaR` is conditionally law invariant** (Section 2, line 207 &
Section 3.2, line 396). -/
theorem condCostOfCapitalVaR_isCondLawInvariant (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    (η : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsCondLawInvariant P mHt (condCostOfCapitalVaR P mHt η α) := by
  refine costOfCapitalUtility_isCondLawInvariant P hm η (condVaR_isCondLawInvariant P hm α) ?_
  intro Z _; have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  exact (condQuantile_stronglyMeasurable_of_mem_Ioo P mHt (-Z) h1α).aestronglyMeasurable

end LawInvarianceAndVaRStructure

/-! ### 3. Continuous Noise Smoothing and Quantile Continuity (Section 3.2, Remark 4) -/

section NoiseSmoothingContinuity

variable {Ω : Type*} {m0 : MeasurableSpace Ω} [@StandardBorelSpace Ω m0] [Nonempty Ω]

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
private lemma setIntegral_indep_add_Iic (P : Measure Ω) [IsProbabilityMeasure P]
    {mHW : MeasurableSpace Ω} (hmHW : mHW ≤ m0)
    {W ε : Ω → ℝ} (hW : Measurable[mHW] W) (hε : Measurable[m0] ε)
    (hindep : Indep mHW (MeasurableSpace.comap ε Real.measurableSpace) P)
    (y : ℝ) {A : Set Ω} (hA : MeasurableSet[mHW] A) :
    ∫ ω in A, ((W + ε) ⁻¹' Set.Iic y).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
      ∫ ω in A, cdf (@Measure.map Ω ℝ m0 Real.measurableSpace ε P) (y - W ω) ∂P := by
  let μA : @Measure Ω m0 := P.restrict A
  let νε : Measure ℝ := @Measure.map Ω ℝ m0 Real.measurableSpace ε P
  have hW0 : Measurable[m0] W := hW.mono hmHW le_rfl
  have hpair_meas : @Measurable Ω (ℝ × ℝ) m0 _ (fun ω ↦ (W ω, ε ω)) := hW0.prodMk hε
  have : IsFiniteMeasure (@Measure.map Ω ℝ m0 Real.measurableSpace W μA) := by
    dsimp [μA]; infer_instance
  have hprod_eq :
      @Measure.map Ω (ℝ × ℝ) m0 _ (fun ω ↦ (W ω, ε ω)) μA =
        (@Measure.map Ω ℝ m0 Real.measurableSpace W μA).prod νε := by
    refine (Measure.prod_eq fun {s t} hs ht ↦ ?_).symm
    rw [@Measure.map_apply Ω (ℝ × ℝ) m0 _ _ _ hpair_meas (s ×ˢ t) (MeasurableSet.prod hs ht),
      @Measure.map_apply Ω ℝ m0 Real.measurableSpace _ _ hW0 s hs,
      @Measure.map_apply Ω ℝ m0 Real.measurableSpace _ _ hε t ht]
    simp only [μA, Measure.restrict_apply (hW0 hs),
      Measure.restrict_apply (hpair_meas (MeasurableSet.prod hs ht))]
    have hpre : (fun ω ↦ (W ω, ε ω)) ⁻¹' (s ×ˢ t) ∩ A = (W ⁻¹' s ∩ A) ∩ ε ⁻¹' t := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]; tauto
    rw [hpre]; simpa using hindep ((W ⁻¹' s) ∩ A) (ε ⁻¹' t) ((hW hs).inter hA) ⟨t, ht, rfl⟩
  let g : ℝ × ℝ → ℝ := fun p ↦ (Set.Iic y).indicator (fun _ ↦ (1 : ℝ)) (p.1 + p.2)
  have hg_sm : StronglyMeasurable g :=
    (stronglyMeasurable_const.indicator measurableSet_Iic).comp_measurable
      (measurable_fst.add measurable_snd)
  have hg_int : Integrable g ((@Measure.map Ω ℝ m0 Real.measurableSpace W μA).prod νε) :=
    Integrable.of_bound hg_sm.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      dsimp [g]; simp [Set.indicator]; split_ifs <;> norm_num)
  have hlhs : ∫ ω in A, ((W + ε) ⁻¹' Set.Iic y).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
      ∫ p, g p ∂(@Measure.map Ω (ℝ × ℝ) m0 _ (fun ω ↦ (W ω, ε ω)) μA) := by
    rw [integral_map (μ := μA) hpair_meas.aemeasurable hg_sm.aestronglyMeasurable]
    simp only [μA, g, Set.indicator, Set.mem_preimage, Pi.add_apply]
  have hinner : ∀ w : ℝ, ∫ e, g (w, e) ∂νε = cdf νε (y - w) := fun w ↦ by
    have hset : ∀ e : ℝ, g (w, e) = (Set.Iic (y - w)).indicator (fun _ ↦ (1 : ℝ)) e := fun e ↦ by
      simp [g, Set.indicator, add_comm, le_sub_iff_add_le]
    simp_rw [hset]
    rw [integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one, cdf_eq_real]
  have hrhs : ∫ ω in A, cdf νε (y - W ω) ∂P =
      ∫ w, cdf νε (y - w) ∂(@Measure.map Ω ℝ m0 Real.measurableSpace W μA) := by
    have hcdf_sm : StronglyMeasurable (fun w ↦ cdf νε (y - w)) :=
      ((cdf νε).mono.measurable.comp (measurable_const.sub measurable_id)).stronglyMeasurable
    rw [integral_map (μ := μA) hW0.aemeasurable hcdf_sm.aestronglyMeasurable]
  rw [hlhs, hprod_eq, integral_prod g hg_int, hrhs]; simp_rw [hinner]

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- **Continuous noise smoothing guarantees quantile continuity (Section 3.2, Remark 4,
lines 441–443)**. -/
theorem continuousAt_condVaR_add_of_strictMono_continuous_cdf (P : Measure Ω)
    [IsProbabilityMeasure P] {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {W ε : Ω → ℝ} (hW : Measurable[m0] W) (hε : Measurable[m0] ε)
    (hindep : Indep (mHt ⊔ MeasurableSpace.comap W Real.measurableSpace)
      (MeasurableSpace.comap ε Real.measurableSpace) P)
    (hε_cont : Continuous (cdf (@Measure.map Ω ℝ m0 Real.measurableSpace ε P)))
    (hε_mono : StrictMono (cdf (@Measure.map Ω ℝ m0 Real.measurableSpace ε P)))
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, ContinuousAt (fun v ↦ condVaR P mHt (-(W + ε)) v ω) u := by
  let νε : Measure ℝ := @Measure.map Ω ℝ m0 Real.measurableSpace ε P
  let mHW := mHt ⊔ MeasurableSpace.comap W Real.measurableSpace
  have hmHW : mHW ≤ m0 := sup_le hm hW.comap_le
  have hW_mHW : Measurable[mHW] W := (comap_measurable W).mono le_sup_right le_rfl
  have hcdf_conv_rat : ∀ q : ℚ, ∀ᵐ ω ∂P,
      cdf (condLaw P mHt (W + ε) ω) (q : ℝ) =
        ∫ w, cdf νε ((q : ℝ) - w) ∂condLaw P mHt W ω := fun q ↦ by
    let g_q : Ω → ℝ := fun ω ↦ cdf νε ((q : ℝ) - W ω)
    have hg_sm : StronglyMeasurable[mHW] g_q :=
      ((cdf νε).mono.measurable.comp (measurable_const.sub hW_mHW)).stronglyMeasurable
    have hg_int : Integrable g_q P :=
      Integrable.of_bound (hg_sm.mono hmHW).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
    have hce_mHW :
        P[((W + ε) ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) | mHW] =ᵐ[P] g_q := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq hmHW
        (Integrable.of_bound (stronglyMeasurable_const.indicator
          ((hW.add hε) measurableSet_Iic)).aestronglyMeasurable 1
          (ae_of_all P fun _ ↦ by simp [Set.indicator]; split_ifs <;> norm_num))
        (fun A _ _ ↦ hg_int.integrableOn) ?_ hg_sm.aestronglyMeasurable).symm
      intro A hA _; exact (setIntegral_indep_add_Iic P hmHW hW_mHW hε hindep (q : ℝ) hA).symm
    have htower : P[((W + ε) ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) | mHt] =ᵐ[P]
        P[g_q | mHt] :=
      (condExp_condExp_of_le (le_sup_left : mHt ≤ mHW) hmHW
        (f := ((W + ε) ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)))).symm.trans
        (condExp_congr_ae hce_mHW)
    have h1 := condDistrib_ae_eq_condExp (μ := P) (mβ := mHt) (id_measurable_of_le hm)
      (hW.add hε) measurableSet_Iic (s := Set.Iic (q : ℝ))
    have hdis := condExp_ae_eq_integral_condDistrib (μ := P) (mβ := mHt)
      (id_measurable_of_le hm) hW.aemeasurable
      (hε_cont.comp (continuous_const.sub continuous_id)).stronglyMeasurable hg_int
    filter_upwards [h1, htower, hdis] with ω hω1 hω2 hω3
    simp only [MeasurableSpace.comap_id, id_eq] at hω1 hω3
    dsimp only [g_q, Function.comp_def, Pi.sub_apply] at hω3 ⊢; simp only [id_eq] at hω3
    rw [cdf_eq_real, condLaw_def, hω1, hω2, hω3]; rfl
  filter_upwards [ae_all_iff.mpr hcdf_conv_rat] with ω hω
  let μ := condLaw P mHt W ω
  have hcdf_all : ∀ y : ℝ, cdf (condLaw P mHt (W + ε) ω) y = ∫ w, cdf νε (y - w) ∂μ := fun y ↦ by
    obtain ⟨s, hs⟩ := rat_seq_tendsto_nhdsWithin_Ioi y
    have hs_ici : Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝[≥] y) :=
      hs.mono_right (nhdsWithin_mono y Set.Ioi_subset_Ici_self)
    have hlim_rhs : Tendsto (fun n ↦ ∫ w, cdf νε ((s n : ℝ) - w) ∂μ) atTop
        (𝓝 (∫ w, cdf νε (y - w) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (hε_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (integrable_const (1 : ℝ))
        (fun n ↦ ae_of_all μ fun w ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
        (ae_of_all μ fun w ↦ (hε_cont.continuousAt).tendsto.comp
          ((tendsto_nhdsWithin_iff.mp hs_ici).1.sub tendsto_const_nhds))
    exact tendsto_nhds_unique
      (((cdf (condLaw P mHt (W + ε) ω)).right_continuous y).tendsto.comp hs_ici)
      (hlim_rhs.congr fun n ↦ (hω (s n)).symm)
  have hstrict : StrictMono (cdf (condLaw P mHt (W + ε) ω)) := by
    intro y₁ y₂ hy; rw [hcdf_all y₁, hcdf_all y₂, ← sub_pos]
    have hint : ∀ z : ℝ, Integrable (fun w ↦ cdf νε (z - w)) μ := fun z ↦
      Integrable.of_bound
        (hε_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable 1
        (ae_of_all μ fun w ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
    rw [← integral_sub (hint y₂) (hint y₁)]
    have hpos_pt : ∀ w : ℝ, 0 < cdf νε (y₂ - w) - cdf νε (y₁ - w) :=
      fun w ↦ sub_pos.mpr (hε_mono (by linarith))
    rw [integral_pos_iff_support_of_nonneg (fun w ↦ (hpos_pt w).le) ((hint y₂).sub (hint y₁))]
    have hsupp : Function.support (fun w ↦ cdf νε (y₂ - w) - cdf νε (y₁ - w)) = Set.univ := by
      ext w; simp [(hpos_pt w).ne']
    rw [hsupp]; exact Measure.measure_univ_pos.mpr (NeZero.ne μ)
  have hcont_q : ContinuousOn ((condLaw P mHt (W + ε) ω).quantile) (Set.Ioo (0 : ℝ) 1) :=
    Measure.continuousOn_quantile _ (hstrict.strictMonoOn _)
  have h1u : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hcont_at : ContinuousAt ((condLaw P mHt (W + ε) ω).quantile) (1 - u) :=
    (hcont_q (1 - u) h1u).continuousAt (isOpen_Ioo.mem_nhds h1u)
  have hfun : (fun v ↦ condVaR P mHt (-(W + ε)) v ω) =
      fun v ↦ ((condLaw P mHt (W + ε) ω).quantile) (1 - v) := by
    ext v; rw [condVaR_neg, condQuantile_def]
  rw [hfun]; exact hcont_at.comp (continuous_const.sub continuous_id).continuousAt

/-- Product probability measure on `Bool × ℝ` pairing `fairCoinBoolMeasure` with the uniform
distribution on `[0, 1]`. -/
@[expose] noncomputable def remark4CounterMeasure : Measure (Bool × ℝ) :=
  fairCoinBoolMeasure.prod (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Definitional equality for `remark4CounterMeasure`. -/
lemma remark4CounterMeasure_def :
    remark4CounterMeasure = fairCoinBoolMeasure.prod (volume.restrict (Set.Icc (0 : ℝ) 1)) := rfl

/-- `remark4CounterMeasure` is a probability measure. -/
instance instIsProbabilityMeasure_remark4CounterMeasure :
    IsProbabilityMeasure remark4CounterMeasure := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  dsimp [remark4CounterMeasure]
  infer_instance

/-- **Counterexample to compiled Remark 4 (Section 3.2, lines 441–443)**:
on `Bool × ℝ` with `remark4CounterMeasure` (fair coin $\times$ $\mathrm{Unif}[0, 1]$) and
$\mathcal{H}_t = \bot$, taking $W(b, x) = 10 \cdot \mathbf{1}_{b = \mathrm{true}}$ and
$\varepsilon(b, x) = x$, all hypotheses of Remark 4 hold—$W$ and $\varepsilon$ are measurable and
square-integrable, $(\mathcal{H}_t \vee \sigma(W)) \perp \sigma(\varepsilon)$, and
$F_\varepsilon(y) = \max(0, \min(y, 1))$ is continuous—yet
$v \mapsto \mathrm{VaR}_{\bot, v}(-(W+\varepsilon))$ jumps from $> 10$ on $(1/4, 1/2)$ to $\le 1$
at $v = 1/2$ and is a.s. discontinuous at $v = 1/2$, showing that
`StrictMono (cdf (Measure.map ε P))` in
`continuousAt_condVaR_add_of_strictMono_continuous_cdf` is genuinely needed. -/
theorem erratum_remark4_counterexample :
    let W : Bool × ℝ → ℝ := fun p ↦ if p.1 then 10 else 0
    let ε : Bool × ℝ → ℝ := fun p ↦ p.2
    IsProbabilityMeasure remark4CounterMeasure ∧
    Measurable W ∧
    Measurable ε ∧
    MemLp W 2 remark4CounterMeasure ∧
    MemLp ε 2 remark4CounterMeasure ∧
    Indep (⊥ ⊔ MeasurableSpace.comap W Real.measurableSpace)
      (MeasurableSpace.comap ε Real.measurableSpace) remark4CounterMeasure ∧
    Continuous (cdf (Measure.map ε remark4CounterMeasure)) ∧
    ¬ (∀ᵐ ω ∂remark4CounterMeasure,
      ContinuousAt (fun v ↦ condVaR remark4CounterMeasure ⊥ (-(W + ε)) v ω) (1 / 2)) := by
  intro W ε
  have hν_prob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hW_meas : Measurable W :=
    (Measurable.of_discrete (f := fun b : Bool ↦ if b then (10 : ℝ) else 0)).comp measurable_fst
  have hε_meas : Measurable ε := measurable_snd
  have hmap_ε : Measure.map ε remark4CounterMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    change Measure.map Prod.snd (fairCoinBoolMeasure.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) =
      volume.restrict (Set.Icc (0 : ℝ) 1)
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hε_ae_Icc : ∀ᵐ ω ∂remark4CounterMeasure, ω.2 ∈ Set.Icc (0 : ℝ) 1 := by
    have hmem : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), x ∈ Set.Icc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    rw [← hmap_ε] at hmem
    exact ae_of_ae_map hε_meas.aemeasurable hmem
  have hW_lp : MemLp W 2 remark4CounterMeasure :=
    MemLp.of_bound hW_meas.aestronglyMeasurable 10 (ae_of_all _ fun p ↦ by
      dsimp [W]; split_ifs <;> norm_num)
  have hε_lp : MemLp ε 2 remark4CounterMeasure :=
    MemLp.of_bound hε_meas.aestronglyMeasurable 1 (hε_ae_Icc.mono fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg hp.1]; exact hp.2)
  have hindep : Indep (⊥ ⊔ MeasurableSpace.comap W Real.measurableSpace)
      (MeasurableSpace.comap ε Real.measurableSpace) remark4CounterMeasure := by
    rw [bot_sup_eq, ← IndepFun_iff_Indep]
    exact indepFun_prod (Measurable.of_discrete (f := fun b : Bool ↦ if b then (10 : ℝ) else 0))
      measurable_id
  have hν_real_Iic : ∀ z : ℝ,
      (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Iic z) = max (min z 1) 0 := by
    intro z
    rw [measureReal_def, Measure.restrict_apply measurableSet_Iic]
    have hinter : Set.Iic z ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (min z 1) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]; tauto
    rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal']
  have hcdf_ε_eq :
      cdf (Measure.map ε remark4CounterMeasure) = fun y : ℝ ↦ max (min y 1) 0 := by
    ext y; rw [hmap_ε, cdf_eq_real, hν_real_Iic y]
  have hcdf_ε_cont : Continuous (cdf (Measure.map ε remark4CounterMeasure)) := by
    rw [hcdf_ε_eq]
    exact (continuous_id.min continuous_const).max continuous_const
  refine ⟨inferInstance, hW_meas, hε_meas, hW_lp, hε_lp, hindep, hcdf_ε_cont, ?_⟩
  intro hcont
  have hcdf_bot : ∀ y : ℝ,
      ∀ᵐ ω ∂remark4CounterMeasure,
        cdf (condLaw remark4CounterMeasure ⊥ (W + ε) ω) y =
          (1 / 2 : ℝ) * (max (min y 1) 0 + max (min (y - 10) 1) 0) := by
    intro y
    let g : Bool × ℝ → ℝ := ((W + ε) ⁻¹' Set.Iic y).indicator (fun _ ↦ (1 : ℝ))
    have hg_meas : Measurable g :=
      measurable_const.indicator ((hW_meas.add hε_meas) measurableSet_Iic)
    have hg_int :
        Integrable g (fairCoinBoolMeasure.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
        dsimp [g]; simp [Set.indicator]; split_ifs <;> norm_num)
    have hg_prod :
        ∫ p, g p ∂remark4CounterMeasure =
          (1 / 2 : ℝ) * (max (min y 1) 0 + max (min (y - 10) 1) 0) := by
      rw [remark4CounterMeasure_def, integral_prod g hg_int, integral_fairCoinBool]
      have h_false : ∫ x, g (false, x) ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) =
          max (min y 1) 0 := by
        have hset : (fun x ↦ g (false, x)) = (Set.Iic y).indicator (fun _ ↦ (1 : ℝ)) := by
          ext x; simp [g, Set.indicator, W, ε]
        rw [hset, integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one,
          hν_real_Iic y]
      have h_true : ∫ x, g (true, x) ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) =
          max (min (y - 10) 1) 0 := by
        have hset :
            (fun x ↦ g (true, x)) = (Set.Iic (y - 10)).indicator (fun _ ↦ (1 : ℝ)) := by
          ext x
          simp only [g, Set.indicator, Set.mem_preimage, Pi.add_apply, Set.mem_Iic, W, ε]
          split_ifs with h1 h2 h2 <;> norm_num at * <;> linarith
        rw [hset, integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one,
          hν_real_Iic (y - 10)]
      rw [h_false, h_true]
    have h1 := condDistrib_ae_eq_condExp (μ := remark4CounterMeasure) (mβ := ⊥)
      (id_measurable_of_le bot_le) (hW_meas.add hε_meas) measurableSet_Iic (s := Set.Iic y)
    filter_upwards [h1] with ω hω
    simp only [MeasurableSpace.comap_id, id_eq] at hω
    rw [cdf_eq_real, condLaw_def, hω, condExp_bot]
    exact hg_prod
  have hcdf1 : ∀ᵐ ω ∂remark4CounterMeasure,
      cdf (condLaw remark4CounterMeasure ⊥ (W + ε) ω) 1 = 1 / 2 := by
    filter_upwards [hcdf_bot 1] with ω hω; rw [hω]; norm_num
  have hcdf10 : ∀ᵐ ω ∂remark4CounterMeasure,
      cdf (condLaw remark4CounterMeasure ⊥ (W + ε) ω) 10 = 1 / 2 := by
    filter_upwards [hcdf_bot 10] with ω hω; rw [hω]; norm_num
  obtain ⟨ω, hω_cont, hω_cdf1, hω_cdf10⟩ := (hcont.and (hcdf1.and hcdf10)).exists
  let μ := condLaw remark4CounterMeasure ⊥ (W + ε) ω
  have hle1 : condVaR remark4CounterMeasure ⊥ (-(W + ε)) (1 / 2) ω ≤ 1 := by
    rw [condVaR_neg, condQuantile_def]
    change μ.quantile (1 - 1 / 2) ≤ 1
    rw [Measure.quantile_le_iff μ (by norm_num) (by norm_num), hω_cdf1]
    norm_num
  have hge10 : ∀ n : ℕ, (10 : ℝ) ≤
      condVaR remark4CounterMeasure ⊥ (-(W + ε)) (1 / 2 - 1 / ((n : ℝ) + 5)) ω := by
    intro n
    have hv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 5) := by positivity
    have hv_lt : 1 / ((n : ℝ) + 5) < 1 / 4 := by
      rw [one_div, one_div]
      exact inv_strictAnti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    let v : ℝ := 1 / 2 - 1 / ((n : ℝ) + 5)
    have h1v_lt1 : 1 - v < 1 := by dsimp [v]; linarith
    have h1v_gt_half : (1 / 2 : ℝ) < 1 - v := by dsimp [v]; linarith
    rw [condVaR_neg, condQuantile_def]
    change (10 : ℝ) ≤ μ.quantile (1 - v)
    refine le_of_not_gt fun hlt ↦ ?_
    have h_cdf_q := Measure.le_cdf_quantile μ h1v_lt1
    have h_cdf_le : cdf μ (μ.quantile (1 - v)) ≤ cdf μ 10 := (monotone_cdf μ) hlt.le
    rw [hω_cdf10] at h_cdf_le
    linarith
  have hv_tend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / ((n : ℝ) + 5)) atTop (𝓝 (1 / 2)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 5)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (5 : ℝ))))
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0
  have h10_le : (10 : ℝ) ≤ condVaR remark4CounterMeasure ⊥ (-(W + ε)) (1 / 2) ω :=
    ge_of_tendsto (hω_cont.tendsto.comp hv_tend) (Eventually.of_forall hge10)
  linarith

end NoiseSmoothingContinuity

/-! ### 4. Section 3.2 Infimum-Lipschitz Counterexamples -/

section InfimumLipschitzCounterexamples

/-- Point-mass weights `(7/16, 1/16, 1/2)` on `Fin 3`. -/
@[expose] noncomputable def threePointWeight : Fin 3 → ℝ≥0∞ := ![7 / 16, 1 / 16, 1 / 2]

/-- Three-point probability measure on `Fin 3` with weights `7/16`, `1/16`, `1/2`. -/
noncomputable def threePointMeasure : Measure (Fin 3) :=
  Measure.sum fun i : Fin 3 ↦ threePointWeight i • Measure.dirac i

/-- `threePointMeasure` is a probability measure. -/
instance instIsProbabilityMeasure_threePointMeasure :
    IsProbabilityMeasure threePointMeasure where
  measure_univ := by
    rw [threePointMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype,
      Fin.sum_univ_three]
    have hw0 : threePointWeight 0 = 7 / 16 := rfl
    have hw1 : threePointWeight 1 = 1 / 16 := rfl
    have hw2 : threePointWeight 2 = 1 / 2 := rfl
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, smul_eq_mul, mul_one, hw0, hw1, hw2]
    have h2 : (1 : ℝ≥0∞) / 2 = 8 / 16 := by
      calc (1 : ℝ≥0∞) / 2 = (1 * 8) / (2 * 8) :=
            (ENNReal.mul_div_mul_right 1 2 (by norm_num) (by norm_num)).symm
        _ = 8 / 16 := by norm_num
    have h16 : (7 + 1 + 8 : ℝ≥0∞) = 16 := by norm_num
    rw [h2, ← ENNReal.add_div, ← ENNReal.add_div, h16, ENNReal.div_self (by norm_num) (by norm_num)]

private lemma threePointMeasure_apply_singleton (i : Fin 3) :
    threePointMeasure {i} = threePointWeight i := by
  rw [threePointMeasure, Measure.sum_apply _ (measurableSet_singleton i), tsum_fintype,
    Fin.sum_univ_three]
  fin_cases i <;> simp [Measure.dirac_apply' _ (measurableSet_singleton _), threePointWeight]

private lemma threePointMeasure_ae_all {P : Fin 3 → Prop}
    (h : ∀ᵐ i ∂threePointMeasure, P i) (i : Fin 3) : P i := by
  have hpos : threePointMeasure {i} ≠ 0 := by
    rw [threePointMeasure_apply_singleton]; fin_cases i <;> simp [threePointWeight]
  by_contra hi
  exact hpos (measure_mono_null (fun x hx ↦ by
    simp only [Set.mem_singleton_iff] at hx; subst hx; exact hi) (ae_iff.mp h))

private lemma integral_threePointMeasure (f : Fin 3 → ℝ) :
    ∫ i, f i ∂threePointMeasure =
      (7 / 16 : ℝ) * f 0 + (1 / 16 : ℝ) * f 1 + (1 / 2 : ℝ) * f 2 := by
  have : IsFiniteMeasure (Measure.sum fun i : Fin 3 ↦ threePointWeight i • Measure.dirac i) :=
    inferInstanceAs (IsFiniteMeasure threePointMeasure)
  rw [threePointMeasure, integral_sum_measure Integrable.of_finite, tsum_fintype,
    Fin.sum_univ_three]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, threePointWeight,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

private lemma threePointMeasure_condExp_bot_apply (f : Fin 3 → ℝ) (i : Fin 3) :
    threePointMeasure[f | ⊥] i =
      (7 / 16 : ℝ) * f 0 + (1 / 16 : ℝ) * f 1 + (1 / 2 : ℝ) * f 2 := by
  rw [condExp_bot, integral_threePointMeasure]

private lemma threePointMeasure_cdf_bot (Z : Fin 3 → ℝ) (i : Fin 3) (y : ℝ) :
    cdf (condLaw threePointMeasure ⊥ Z i) y =
      (7 / 16 : ℝ) * (if Z 0 ≤ y then 1 else 0) +
      (1 / 16 : ℝ) * (if Z 1 ≤ y then 1 else 0) +
      (1 / 2 : ℝ) * (if Z 2 ≤ y then 1 else 0) := by
  have h1 := threePointMeasure_ae_all (condDistrib_ae_eq_condExp (μ := threePointMeasure)
    (mβ := ⊥) (id_measurable_of_le bot_le) (Measurable.of_discrete (f := Z))
    measurableSet_Iic (s := Set.Iic y)) i
  simp only [MeasurableSpace.comap_id, id_eq] at h1
  rw [cdf_eq_real, condLaw_def, h1, threePointMeasure_condExp_bot_apply]; simp [Set.indicator]

private lemma threePointMeasure_quantile_mono_bot (Z : Fin 3 → ℝ)
    (h01 : Z 0 ≤ Z 1) (h12 : Z 1 ≤ Z 2) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (i : Fin 3) :
    condQuantile threePointMeasure ⊥ Z u i =
      if u ≤ 7 / 16 then Z 0 else if u ≤ 1 / 2 then Z 1 else Z 2 := by
  rw [condQuantile_def]
  have hle_iff : ∀ r : ℝ, ((condLaw threePointMeasure ⊥ Z i).quantile u) ≤ r ↔
      u ≤ cdf (condLaw threePointMeasure ⊥ Z i) r := fun r ↦ Measure.quantile_le_iff _ hu.1 hu.2
  have hcdf_q := Measure.le_cdf_quantile (condLaw threePointMeasure ⊥ Z i) hu.2
  rw [threePointMeasure_cdf_bot] at hcdf_q
  split_ifs with hu1 hu2
  · refine le_antisymm ?_ (le_of_not_gt fun hlt ↦ ?_)
    · rw [hle_iff (Z 0), threePointMeasure_cdf_bot]; simp only [le_rfl, ↓reduceIte]
      split_ifs <;> linarith
    · have h0 : ¬ Z 0 ≤ ((condLaw threePointMeasure ⊥ Z i).quantile u) := not_le.mpr hlt
      have h1 : ¬ Z 1 ≤ ((condLaw threePointMeasure ⊥ Z i).quantile u) :=
        not_le.mpr (hlt.trans_le h01)
      have h2 : ¬ Z 2 ≤ ((condLaw threePointMeasure ⊥ Z i).quantile u) :=
        not_le.mpr (hlt.trans_le (h01.trans h12))
      simp only [h0, h1, h2, ↓reduceIte] at hcdf_q; linarith [hu.1]
  · refine le_antisymm ?_ (le_of_not_gt fun hlt ↦ ?_)
    · rw [hle_iff (Z 1), threePointMeasure_cdf_bot]; simp only [h01, le_rfl, ↓reduceIte]
      split_ifs <;> linarith
    · have h1 : ¬ Z 1 ≤ ((condLaw threePointMeasure ⊥ Z i).quantile u) := not_le.mpr hlt
      have h2 : ¬ Z 2 ≤ ((condLaw threePointMeasure ⊥ Z i).quantile u) :=
        not_le.mpr (hlt.trans_le h12)
      simp only [h1, h2, ↓reduceIte] at hcdf_q; split_ifs at hcdf_q <;> linarith
  · refine le_antisymm ?_ (le_of_not_gt fun hlt ↦ ?_)
    · rw [hle_iff (Z 2), threePointMeasure_cdf_bot]
      simp only [h01.trans h12, h12, le_rfl, ↓reduceIte]; linarith [hu.2]
    · have h2 : ¬ Z 2 ≤ ((condLaw threePointMeasure ⊥ Z i).quantile u) := not_le.mpr hlt
      simp only [h2, ↓reduceIte] at hcdf_q; split_ifs at hcdf_q <;> linarith

private lemma threePointMeasure_L1_dist_XY :
    threePointMeasure[fun ω ↦ |![(0 : ℝ), 0, 100] ω - ![(0 : ℝ), 1, 100] ω| | ⊥] 0 = 1 / 16 := by
  rw [threePointMeasure_condExp_bot_apply]; norm_num

/-- **Counterexample to compiled Corollary 1 (line 413)**:
on `Fin 3` with `threePointMeasure` (`7/16, 1/16, 1/2`), `X = ![0, 0, 100]`, `Y = ![0, 1, 100]`,
`α = 1/2`, and `δ = 1/4`, the infimum over `|ε| < δ` equals `1`, whereas
`(1 / δ) * E[|X - Y|] = 4 * (1 / 16) = 1 / 4`. -/
theorem erratum_cor_VaR_Lipschitz_counterexample :
    let X : Fin 3 → ℝ := ![0, 0, 100]
    let Y : Fin 3 → ℝ := ![0, 1, 100]
    let α : ℝ := 1 / 2
    let δ : ℝ := 1 / 4
    ¬ (sInf ((fun ε ↦ |condVaR threePointMeasure ⊥ (-X) (α + ε) 0 -
        condVaR threePointMeasure ⊥ (-Y) α 0|) '' Set.Ioo (-δ) δ) ≤
      (1 / δ) * threePointMeasure[fun ω ↦ |X ω - Y ω| | ⊥] 0) := by
  intro X Y α δ
  have hX0 : X 0 = 0 := rfl; have hX1 : X 1 = 0 := rfl; have hX2 : X 2 = 100 := rfl
  have hY0 : Y 0 = 0 := rfl; have hY1 : Y 1 = 1 := rfl; have hY2 : Y 2 = 100 := rfl
  have hX_mono : X 0 ≤ X 1 ∧ X 1 ≤ X 2 := by rw [hX0, hX1, hX2]; norm_num
  have hY_mono : Y 0 ≤ Y 1 ∧ Y 1 ≤ Y 2 := by rw [hY0, hY1, hY2]; norm_num
  have hdist := threePointMeasure_L1_dist_XY
  have hrhs : (1 / δ) * threePointMeasure[fun ω ↦ |X ω - Y ω| | ⊥] 0 = 1 / 4 := by
    rw [hdist]; norm_num [δ]
  have hY_val : condVaR threePointMeasure ⊥ (-Y) α 0 = 1 := by
    rw [condVaR_neg, threePointMeasure_quantile_mono_bot Y hY_mono.1 hY_mono.2 (by norm_num [α]) 0,
      hY0, hY1, hY2]; norm_num [α]
  have hlower : (1 : ℝ) ≤ sInf ((fun ε ↦ |condVaR threePointMeasure ⊥ (-X) (α + ε) 0 -
      condVaR threePointMeasure ⊥ (-Y) α 0|) '' Set.Ioo (-δ) δ) := by
    refine le_csInf ⟨|condVaR threePointMeasure ⊥ (-X) (α + 0) 0 -
      condVaR threePointMeasure ⊥ (-Y) α 0|, ⟨0, by norm_num [δ], rfl⟩⟩ ?_
    rintro _ ⟨ε, hε, rfl⟩
    have hmem : 1 - (α + ε) ∈ Set.Ioo (0 : ℝ) 1 := by
      simp only [Set.mem_Ioo, α, δ] at hε ⊢; constructor <;> linarith
    dsimp only
    rw [condVaR_neg, threePointMeasure_quantile_mono_bot X hX_mono.1 hX_mono.2 hmem 0, hY_val,
      hX0, hX1, hX2]
    split_ifs <;> norm_num
  linarith

/-- **Literal positive-argument form of the counterexample to compiled Corollary 1
(Corollary 1, line 413)**: with `X = ![0, 0, -100]`, `Y = ![0, -1, -100]`,
`α = 1/2`, and `δ = 1/4` on `threePointMeasure`, the infimum over `|ε| < δ` still strictly
exceeds `(1 / δ) * E[|X - Y|]`. -/
theorem erratum_cor_VaR_Lipschitz_pos_counterexample :
    let X : Fin 3 → ℝ := ![0, 0, -100]
    let Y : Fin 3 → ℝ := ![0, -1, -100]
    let α : ℝ := 1 / 2
    let δ : ℝ := 1 / 4
    ¬ (sInf ((fun ε ↦ |condVaR threePointMeasure ⊥ X (α + ε) 0 -
        condVaR threePointMeasure ⊥ Y α 0|) '' Set.Ioo (-δ) δ) ≤
      (1 / δ) * threePointMeasure[fun ω ↦ |X ω - Y ω| | ⊥] 0) := by
  intro X Y α δ
  have hX : X = -(![(0 : ℝ), 0, 100]) := by ext i; fin_cases i <;> simp [X]
  have hY : Y = -(![(0 : ℝ), 1, 100]) := by ext i; fin_cases i <;> simp [Y]
  have hdist : (fun ω ↦ |X ω - Y ω|) =
      fun ω ↦ |![(0 : ℝ), 0, 100] ω - ![(0 : ℝ), 1, 100] ω| := by
    ext ω; rw [hX, hY]; simp only [Pi.neg_apply, neg_sub_neg, abs_sub_comm]
  rw [hdist, hX, hY]
  exact erratum_cor_VaR_Lipschitz_counterexample

/-- **Counterexample to compiled Theorem 2 (Eq. (24),
line 422)**: with `η = 0` and the same `X, Y, α, δ` on `threePointMeasure`, the infimum over
`|ε| < δ` equals `9/16`, whereas `(2 / δ) * E[|X - Y|] = 8 * (1 / 16) = 8/16`. -/
theorem erratum_thm_phi_Lipschitz_counterexample :
    let X : Fin 3 → ℝ := ![0, 0, 100]
    let Y : Fin 3 → ℝ := ![0, 1, 100]
    let η : ℝ := 0
    let α : ℝ := 1 / 2
    let δ : ℝ := 1 / 4
    ¬ (sInf ((fun ε ↦ |condCostOfCapitalVaR threePointMeasure ⊥ η (α + ε) X 0 -
        condCostOfCapitalVaR threePointMeasure ⊥ η α Y 0|) '' Set.Ioo (-δ) δ) ≤
      (2 / δ) * threePointMeasure[fun ω ↦ |X ω - Y ω| | ⊥] 0) := by
  intro X Y η α δ
  have hX0 : X 0 = 0 := rfl; have hX1 : X 1 = 0 := rfl; have hX2 : X 2 = 100 := rfl
  have hY0 : Y 0 = 0 := rfl; have hY1 : Y 1 = 1 := rfl; have hY2 : Y 2 = 100 := rfl
  have hX_mono : X 0 ≤ X 1 ∧ X 1 ≤ X 2 := by rw [hX0, hX1, hX2]; norm_num
  have hY_mono : Y 0 ≤ Y 1 ∧ Y 1 ≤ Y 2 := by rw [hY0, hY1, hY2]; norm_num
  have hdist := threePointMeasure_L1_dist_XY
  have hrhs : (2 / δ) * threePointMeasure[fun ω ↦ |X ω - Y ω| | ⊥] 0 = 1 / 2 := by
    rw [hdist]; norm_num [δ]
  have hY_val : condCostOfCapitalVaR threePointMeasure ⊥ η α Y 0 = 9 / 16 := by
    simp only [condCostOfCapitalVaR_def, condVaR_neg]
    have hq_fn : condQuantile threePointMeasure ⊥ Y (1 - α) = fun _ ↦ (1 : ℝ) := by
      ext i; rw [threePointMeasure_quantile_mono_bot Y hY_mono.1 hY_mono.2 (by norm_num [α]) i,
        hY0, hY1, hY2]; norm_num [α]
    rw [hq_fn, threePointMeasure_condExp_bot_apply, hY0, hY1, hY2]; norm_num [η]
  have hlower : (9 / 16 : ℝ) ≤
      sInf ((fun ε ↦ |condCostOfCapitalVaR threePointMeasure ⊥ η (α + ε) X 0 -
        condCostOfCapitalVaR threePointMeasure ⊥ η α Y 0|) '' Set.Ioo (-δ) δ) := by
    refine le_csInf ⟨|condCostOfCapitalVaR threePointMeasure ⊥ η (α + 0) X 0 -
      condCostOfCapitalVaR threePointMeasure ⊥ η α Y 0|, ⟨0, by norm_num [δ], rfl⟩⟩ ?_
    rintro _ ⟨ε, hε, rfl⟩
    have hmem : 1 - (α + ε) ∈ Set.Ioo (0 : ℝ) 1 := by
      simp only [Set.mem_Ioo, α, δ] at hε ⊢; constructor <;> linarith
    dsimp only
    have hX_val : condCostOfCapitalVaR threePointMeasure ⊥ η (α + ε) X 0 =
        if 1 - (α + ε) ≤ 1 / 2 then 0 else 50 := by
      simp only [condCostOfCapitalVaR_def, condVaR_neg]
      have hq_fn : condQuantile threePointMeasure ⊥ X (1 - (α + ε)) =
          fun _ ↦ if 1 - (α + ε) ≤ 1 / 2 then 0 else 100 := by
        ext i; rw [threePointMeasure_quantile_mono_bot X hX_mono.1 hX_mono.2 hmem i, hX0, hX1, hX2]
        split_ifs <;> linarith
      rw [hq_fn, threePointMeasure_condExp_bot_apply, hX0, hX1, hX2]; split_ifs <;> norm_num [η]
    rw [hX_val, hY_val]; split_ifs <;> norm_num
  linarith

end InfimumLipschitzCounterexamples

/-! ### 5. Section 4 Algorithm 1 Minimum Attainment and Model/Basis Definitions -/

section AlgorithmAndModelExtensions

/-- **Attainment of the empirical quantile infimum (Algorithm 1, line 509)**: for `n > 0`
and `α ≤ 1`, the empirical CDF at `empiricalQuantile Y α` is at least `α`. -/
theorem empiricalQuantile_mem_set {n : ℕ} (hn : 0 < n) (Y : Fin n → ℝ)
    {α : ℝ} (hα : α ≤ 1) :
    α ≤ empiricalCdf Y (empiricalQuantile Y α) := by
  rcases le_or_gt α 0 with hα0 | hα_pos
  · exact hα0.trans (empiricalCdf_nonneg Y _)
  · let S : Set ℝ := {y : ℝ | α ≤ empiricalCdf Y y}
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
    have hcdf_eq_one : ∀ z : ℝ, (∀ j : Fin n, Y j ≤ z) → empiricalCdf Y z = 1 := by
      intro z hz; simp only [empiricalCdf_apply]
      have h1 : ∀ j ∈ (Finset.univ : Finset (Fin n)), (if Y j ≤ z then (1 : ℝ) else 0) = 1 :=
        fun j _ ↦ by simp [hz j]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]
    have hS_ne : S.Nonempty := ⟨Finset.univ.sup' hne Y, by
      change α ≤ empiricalCdf Y _; rw [hcdf_eq_one _ fun j ↦ Finset.le_sup' Y (Finset.mem_univ j)]
      exact hα⟩
    have hS_bdd : BddBelow S := by
      refine ⟨Finset.univ.inf' hne Y, fun y hy ↦ le_of_not_gt fun hlt ↦ ?_⟩
      have hcdf_0 : empiricalCdf Y y = 0 := by
        simp only [empiricalCdf_apply]
        have h1 : ∀ j ∈ (Finset.univ : Finset (Fin n)), (if Y j ≤ y then (1 : ℝ) else 0) = 0 :=
          fun j _ ↦ by simp [not_le.mpr (hlt.trans_le (Finset.inf'_le Y (Finset.mem_univ j)))]
        rw [Finset.sum_congr rfl h1, Finset.sum_const_zero, mul_zero]
      have hy' : α ≤ empiricalCdf Y y := hy; linarith
    let q : ℝ := sInf S
    change α ≤ empiricalCdf Y q
    let F : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ q < Y j)
    by_cases hF : F.Nonempty
    · let δ : ℝ := F.inf' hF (fun j ↦ Y j - q)
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF).mpr fun j hj ↦
        sub_pos.mpr (Finset.mem_filter.mp hj).2
      have hq_lt : q < q + δ := by linarith
      obtain ⟨y, hyS, hy_lt⟩ := exists_lt_of_csInf_lt hS_ne hq_lt
      have hcdf_eq : empiricalCdf Y q = empiricalCdf Y y := by
        simp only [empiricalCdf_apply]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjq : Y j ≤ q
        · have hjy : Y j ≤ y := hjq.trans (csInf_le hS_bdd hyS); simp [hjq, hjy]
        · have hδ_le : δ ≤ Y j - q := Finset.inf'_le (s := F) (fun j ↦ Y j - q)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hjq⟩)
          have hjy : ¬ Y j ≤ y := not_le.mpr (by linarith); simp [hjq, hjy]
      rw [hcdf_eq]; exact hyS
    · rw [Finset.not_nonempty_iff_eq_empty] at hF
      rw [hcdf_eq_one q fun j ↦ le_of_not_gt fun hgt ↦ by
        have hjF : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩
        rw [hF] at hjF; exact Finset.notMem_empty j hjF]
      exact hα

/-- **Exact-regression lower bound for $\mathrm{ANDP}^{(i)}_t$ (Eq. (29), line 533)**. -/
theorem lsmAndp_ge_alpha_of_exact {d N n : ℕ} (hn : 0 < n)
    (Φt : ℕ → (Fin d → ℝ) → ℝ) (s_i : Fin d → ℝ) (Y_inner_i : Fin n → ℝ)
    (β_R : Fin (N + 1) → ℝ) {α : ℝ} (hα : α ≤ 1)
    (hexact : ∑ j : Fin (N + 1), β_R j * basisVec Φt N s_i j = empiricalQuantile Y_inner_i α) :
    α ≤ lsmAndp Φt s_i Y_inner_i β_R := by
  rw [lsmAndp_apply, hexact]; exact empiricalQuantile_mem_set hn Y_inner_i hα

/-- Correlated log-normal asset evolution $(Y_t, F_t)$ driven by standard normal increments
$(w_1, w_2)$ over step length $t$ (Section 4.1.2, lines 562–569). -/
@[expose] noncomputable def logNormalAssetStep (y₀ f₀ μ_Y μ_F σ_Y σ_F ρ t w₁ w₂ : ℝ) : ℝ × ℝ :=
  let wY := Real.sqrt t * w₁
  let wF := Real.sqrt t * (ρ * w₁ + Real.sqrt (1 - ρ ^ 2) * w₂)
  (y₀ * Real.exp ((μ_Y - (1 / 2) * σ_Y ^ 2) * t + σ_Y * wY),
   f₀ * Real.exp ((μ_F - (1 / 2) * σ_F ^ 2) * t + σ_F * wF))

/-- Definitional equality for `logNormalAssetStep`. -/
lemma logNormalAssetStep_def (y₀ f₀ μ_Y μ_F σ_Y σ_F ρ t w₁ w₂ : ℝ) :
    logNormalAssetStep y₀ f₀ μ_Y μ_F σ_Y σ_F ρ t w₁ w₂ =
      (y₀ * Real.exp ((μ_Y - (1 / 2) * σ_Y ^ 2) * t + σ_Y * (Real.sqrt t * w₁)),
       f₀ * Real.exp ((μ_F - (1 / 2) * σ_F ^ 2) * t +
         σ_F * (Real.sqrt t * (ρ * w₁ + Real.sqrt (1 - ρ ^ 2) * w₂)))) := rfl

/-- Positivity of both asset values in `logNormalAssetStep` when `y₀, f₀ > 0`. -/
lemma logNormalAssetStep_pos {y₀ f₀ : ℝ} (hy₀ : 0 < y₀) (hf₀ : 0 < f₀)
    (μ_Y μ_F σ_Y σ_F ρ t w₁ w₂ : ℝ) :
    0 < (logNormalAssetStep y₀ f₀ μ_Y μ_F σ_Y σ_F ρ t w₁ w₂).1 ∧
      0 < (logNormalAssetStep y₀ f₀ μ_Y μ_F σ_Y σ_F ρ t w₁ w₂).2 :=
  ⟨mul_pos hy₀ (Real.exp_pos _), mul_pos hf₀ (Real.exp_pos _)⟩

/-- Bridge between `logNormalAssetStep` and `TauCeti.Probability.geometricBrownianMotion`. -/
theorem logNormalAssetStep_eq_geometricBrownianMotion {Ω : Type*}
    (y₀ f₀ μ_Y μ_F σ_Y σ_F ρ : ℝ) {t : ℝ} (ht : 0 < t) (W₁ W₂ : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    logNormalAssetStep y₀ f₀ μ_Y μ_F σ_Y σ_F ρ t
        (W₁ ⟨t, ht.le⟩ ω / Real.sqrt t) (W₂ ⟨t, ht.le⟩ ω / Real.sqrt t) =
      (TauCeti.Probability.geometricBrownianMotion y₀ μ_Y σ_Y W₁ ⟨t, ht.le⟩ ω,
       TauCeti.Probability.geometricBrownianMotion f₀ μ_F σ_F
         (fun s ω' ↦ ρ * W₁ s ω' + Real.sqrt (1 - ρ ^ 2) * W₂ s ω') ⟨t, ht.le⟩ ω) := by
  let τ : ℝ≥0 := ⟨t, ht.le⟩
  change logNormalAssetStep y₀ f₀ μ_Y μ_F σ_Y σ_F ρ t
      (W₁ τ ω / Real.sqrt t) (W₂ τ ω / Real.sqrt t) =
    (TauCeti.Probability.geometricBrownianMotion y₀ μ_Y σ_Y W₁ τ ω,
     TauCeti.Probability.geometricBrownianMotion f₀ μ_F σ_F
       (fun s ω' ↦ ρ * W₁ s ω' + Real.sqrt (1 - ρ ^ 2) * W₂ s ω') τ ω)
  have hτ : (τ : ℝ) = t := rfl
  have hsq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [logNormalAssetStep_def, TauCeti.Probability.geometricBrownianMotion_def,
    TauCeti.Probability.geometricBrownianMotion_def, hτ]
  congr 1
  · rw [mul_div_cancel₀ _ hsq]; congr 2; ring
  · have hlin : Real.sqrt t * (ρ * (W₁ τ ω / Real.sqrt t) +
        Real.sqrt (1 - ρ ^ 2) * (W₂ τ ω / Real.sqrt t)) =
        ρ * W₁ τ ω + Real.sqrt (1 - ρ ^ 2) * W₂ τ ω := by
      field_simp [hsq]
    rw [hlin]; congr 2; ring

/-- The 5 non-constant monomial basis functions $L_t, \sigma_{t+1}, L_t^2, L_t \sigma_{t+1},
\sigma_{t+1}^2$ ($0 < i + j \le 2$) for the single AR(1)-GARCH(1,1) model (Section 4.2.1,
line 589). -/
@[expose] def singleGarchBasis : ℕ → (Fin 2 → ℝ) → ℝ
  | 0, s => s 0
  | 1, s => s 1
  | 2, s => (s 0) ^ 2
  | 3, s => s 0 * s 1
  | 4, s => (s 1) ^ 2
  | _ + 5, _ => 0

/-- First monomial $L_t$ of `singleGarchBasis`. -/
@[simp] lemma singleGarchBasis_zero (s : Fin 2 → ℝ) : singleGarchBasis 0 s = s 0 := rfl

/-- Second monomial $\sigma_{t+1}$ of `singleGarchBasis`. -/
@[simp] lemma singleGarchBasis_one (s : Fin 2 → ℝ) : singleGarchBasis 1 s = s 1 := rfl

/-- Third monomial $L_t^2$ of `singleGarchBasis`. -/
@[simp] lemma singleGarchBasis_two (s : Fin 2 → ℝ) : singleGarchBasis 2 s = (s 0) ^ 2 := rfl

/-- Fourth monomial $L_t \sigma_{t+1}$ of `singleGarchBasis`. -/
@[simp] lemma singleGarchBasis_three (s : Fin 2 → ℝ) : singleGarchBasis 3 s = s 0 * s 1 := rfl

/-- Fifth monomial $\sigma_{t+1}^2$ of `singleGarchBasis`. -/
@[simp] lemma singleGarchBasis_four (s : Fin 2 → ℝ) : singleGarchBasis 4 s = (s 1) ^ 2 := rfl

/-- Basis functions for the sum of `K` independent AR(1)-GARCH(1,1) models (Section 4.2.1,
line 590, where `K = 10`): the `2 * K` component state coordinates
$(L_{t,i}, \sigma_{t+1,i})_{i=1}^K$ followed by $\sigma_{t+1}, L_t^2, L_t \sigma_{t+1},
\sigma_{t+1}^2$ (omitting $L_t$ to avoid collinearity with $\sum_{i=1}^K L_{t,i}$). -/
noncomputable def multiGarchBasis (K : ℕ) (m : ℕ) (s : Fin (2 * K) → ℝ) : ℝ :=
  if h : m < 2 * K then s ⟨m, h⟩
  else
    let L_agg : ℝ := ∑ i : Fin K, s ⟨2 * i.val, by omega⟩
    let σ_agg : ℝ := Real.sqrt (∑ i : Fin K, (s ⟨2 * i.val + 1, by omega⟩) ^ 2)
    match m - 2 * K with
    | 0 => σ_agg
    | 1 => L_agg ^ 2
    | 2 => L_agg * σ_agg
    | 3 => σ_agg ^ 2
    | _ + 4 => 0

/-- Second-factor feature vector of length 13 in the life-insurance basis (Section 4.2.2,
lines 601–604), parameterized by the European call pricing kernel
`callPrice(F_t, strike, maturity, t)` and selected hockey-stick strike
`K_j ∈ {200, 162, 124, 103}`. -/
def lifeInsuranceSecondFactors (callPrice : ℝ → ℝ → ℕ → ℕ → ℝ)
    (S_star D_star K_j : ℝ) (T t : ℕ) (Y_t F_t : ℝ) : Fin 13 → ℝ :=
  ![Y_t, F_t, Y_t ^ 2, F_t ^ 2, F_t ^ 3, Y_t * F_t, Y_t * F_t ^ 2,
    max (F_t - K_j) 0, max (F_t - K_j) 0 * Y_t,
    callPrice F_t S_star T t, callPrice F_t D_star (t + 1) t,
    callPrice F_t S_star T t * Y_t, callPrice F_t D_star (t + 1) t * Y_t]

/-- Basis functions for the `k`-cohort life insurance model (Section 4.2.2, lines 600–604):
the `k + 2` state coordinates `(Y_t, F_t, N^1_t, ..., N^k_t)` followed by the `3 * 13 = 39`
pairwise products of `{\mu_{t+1}, \sigma_{t+1}, N_t}` with `lifeInsuranceSecondFactors`. -/
noncomputable def lifeInsuranceBasis {k : ℕ} (p_death : Fin k → ℝ)
    (callPrice : ℝ → ℝ → ℕ → ℕ → ℝ) (S_star D_star K_j : ℝ) (T t : ℕ)
    (m : ℕ) (s : Fin (k + 2) → ℝ) : ℝ :=
  if h : m < k + 2 then s ⟨m, h⟩
  else
    let idx := m - (k + 2)
    if hidx : idx < 39 then
      let Y_t := s ⟨0, by omega⟩
      let F_t := s ⟨1, by omega⟩
      let N_t : Fin k → ℕ := fun i ↦ Nat.floor (max (s ⟨i.val + 2, by omega⟩) 0)
      let feats := cohortMortalityFeatures N_t p_death
      let first : ℝ := match idx / 13 with
        | 0 => feats.1
        | 1 => feats.2.1
        | _ => feats.2.2
      first * lifeInsuranceSecondFactors callPrice S_star D_star K_j T t Y_t F_t
        ⟨idx % 13, Nat.mod_lt idx (by norm_num)⟩
    else 0

end AlgorithmAndModelExtensions

end Papers.arxiv_2101_10947
