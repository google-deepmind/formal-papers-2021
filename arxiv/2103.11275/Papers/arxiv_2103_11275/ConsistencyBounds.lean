module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao-Hung Hubert Tsai, Martin Q. Ma, Muqiao
   Yang, Han Zhao, Louis-Philippe Morency, Ruslan Salakhutdinov, "Self-supervised Representation
   Learning with Relative Predictive Coding", arXiv:2103.11275 (v3),
   https://arxiv.org/abs/2103.11275. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11275.UniformDiscrepancy

import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2103_11275.VariationalOptimum

/-!
# Consistency and High-Probability Error Bounds for Relative Predictive Coding

Heterogeneous McDiarmid concentration inequalities, high-probability estimation and excess-error
guarantees for empirical Relative Predictive Coding (`Ĵ^{m,n}_{RPC}`), realizable-regime
convergence rates, and a genuine non-atomic three-layer sigmoid `NeuralNetwork.ANN` counterexample
demonstrating the necessity of the approximation-bias term on fixed compact parameter sets.

## Main declarations

- `Papers.arxiv_2103_11275.measurable_jRPCEmpirical`: joint sample measurability of
  `jRPCEmpirical` on compact nonempty parameter domains.
- `Papers.arxiv_2103_11275.measureReal_rpcUniformDiscrepancy_le_ge`: heterogeneous McDiarmid
  high-probability upper concentration of `rpcUniformDiscrepancy` around its expectation.
- `Papers.arxiv_2103_11275.rpcConsistencyConst`,
  `Papers.arxiv_2103_11275.discrepancy_implies_excess_and_param_bounds`,
  `Papers.arxiv_2103_11275.jRPCEmpirical_consistency_bound_general`,
  `Papers.arxiv_2103_11275.jRPCEmpirical_consistency_bound`,
  `Papers.arxiv_2103_11275.jRPCEmpirical_consistency_bound_fin`,
  `Papers.arxiv_2103_11275.jRPCEmpirical_rate_of_zero_approxBias`: high-probability
  `O(√((d + log(1 / δ)) / min n m))` estimation and parameter-score bounds up to `rpcApproxBias`,
  together with pure `O(√((d + log(1 / δ)) / min n m))` convergence when `rpcApproxBias = 0`.
- `Papers.arxiv_2103_11275.exists_compact_sigmoid_family_not_vanishing_error`: concrete
  non-atomic correlated probability measure on `[-1, 1] × [-1, 1]` and compact non-singleton
  three-layer sigmoid `NeuralNetwork.ANN` family (`rpcSigmoidBox 1 1 1 (1 / 100) (-1) 1`) for
  which `rpcApproxBias ≥ 7 / 150 > 0` prevents `O(√((d + log(1 / δ)) / min n m))` convergence to
  `jRPC` without the approximation-bias term.

## Source correspondence

- `sections/2_method.tex` (``) and `sections/proofs/proof_prop1.tex`
  (``) in `arXiv:2103.11275v3`.

## Formalization Notes

In `sections/2_method.tex` (``) and `sections/proofs/proof_prop1.tex`
(``), a fixed compact parameter domain `Θ ⊆ ℝ^d` carries a non-vanishing
model-misspecification gap `rpcApproxBias α β γ P_XY Θ F` unless `J_{RPC}` is realizable on `Θ`
(or `Θ` grows with the target accuracy via universal approximation). Specifically,
`jRPCEmpirical_consistency_bound` establishes the sharp decomposition including `rpcApproxBias`,
`jRPCEmpirical_rate_of_zero_approxBias` recovers the pure `O(√((d + log(1 / δ)) / min n m))` rate
when `rpcApproxBias = 0`, and `exists_compact_sigmoid_family_not_vanishing_error` demonstrates on
a continuous non-atomic correlated distribution and canonical three-layer sigmoid
`NeuralNetwork.ANN` family that omitting `rpcApproxBias` fails for every constant `C > 0`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_11275

open MeasureTheory ProbabilityTheory NeuralNetwork
open scoped BigOperators ENNReal NNReal

/-! ### Sample Measurability of `jRPCEmpirical` and McDiarmid Concentration -/

section HighProbabilityConcentration

private lemma abs_csSup_image_sub_le {Θ_type : Type*} {Θ : Set Θ_type} (hΘ_ne : Θ.Nonempty)
    {g₁ g₂ : Θ_type → ℝ} (hb₁ : BddAbove (g₁ '' Θ)) (hb₂ : BddAbove (g₂ '' Θ))
    {B : ℝ} (_hB : 0 ≤ B) (hpt : ∀ θ ∈ Θ, |g₁ θ - g₂ θ| ≤ B) :
    |sSup (g₁ '' Θ) - sSup (g₂ '' Θ)| ≤ B := by
  have h12 : sSup (g₁ '' Θ) ≤ sSup (g₂ '' Θ) + B := by
    refine csSup_le (hΘ_ne.image g₁) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    linarith [(abs_le.mp (hpt θ hθ)).2, le_csSup hb₂ ⟨θ, hθ, rfl⟩]
  have h21 : sSup (g₂ '' Θ) ≤ sSup (g₁ '' Θ) + B := by
    refine csSup_le (hΘ_ne.image g₂) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    linarith [(abs_le.mp (hpt θ hθ)).1, le_csSup hb₁ ⟨θ, hθ, rfl⟩]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma measurable_finset_sup'_emp {ι Ω : Type*} [MeasurableSpace Ω]
    {s : Finset ι} (hs : s.Nonempty) {g : ι → Ω → ℝ} (hg : ∀ u, Measurable (g u)) :
    Measurable (fun ω ↦ s.sup' hs (fun u ↦ g u ω)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a
  | cons a T _ha hT ih => simp_rw [Finset.sup'_cons hT]; exact (hg a).max ih

private lemma exists_finset_nets_compact {Θ_type : Type*} [PseudoMetricSpace Θ_type]
    {Θ : Set Θ_type} (hΘ_comp : IsCompact Θ) (t₀ : Θ) (k : ℕ) :
    ∃ S : Finset Θ, t₀ ∈ S ∧ ∀ u : Θ, ∃ v ∈ S, dist u v ≤ 1 / ((k : ℝ) + 1) := by
  classical
  have _hcomp : CompactSpace Θ := isCompact_iff_compactSpace.mp hΘ_comp
  obtain ⟨C, hC⟩ := isCompact_univ.elim_finite_subcover
    (fun v : Θ ↦ Metric.ball v (1 / ((k : ℝ) + 1))) (fun _ ↦ Metric.isOpen_ball)
    (fun u _ ↦ Set.mem_iUnion.mpr ⟨u, Metric.mem_ball_self (by positivity)⟩)
  refine ⟨insert t₀ C, Finset.mem_insert_self t₀ C, fun u ↦ ?_⟩
  obtain ⟨v, hvC, huv⟩ := Set.mem_iUnion₂.mp (hC (Set.mem_univ u))
  exact ⟨v, Finset.mem_insert_of_mem hvC, (Metric.mem_ball.mp huv).le⟩

/-- Joint sample measurability of `jRPCEmpirical` on `(Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)` when
`Θ` is compact and nonempty and `{F θ : θ ∈ Θ}` is bounded and parameter-Lipschitz. -/
theorem measurable_jRPCEmpirical {𝒳 𝒴 Θ_type : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [PseudoMetricSpace Θ_type]
    {α β γ cL cU ρ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ)
    {Θ : Set Θ_type} (hΘ_comp : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    {F : Θ_type → 𝒳 × 𝒴 → ℝ}
    (hBound : IsBoundedCriticFamily Θ F cL cU) (hSmooth : IsSmoothCriticFamily Θ F ρ)
    (n m : ℕ) :
    Measurable (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
      jRPCEmpirical α β γ Θ F s.1 s.2) := by
  let t₀ : Θ := ⟨hΘ_ne.some, hΘ_ne.some_mem⟩
  choose S ht₀S hScov using fun k : ℕ ↦ exists_finset_nets_compact hΘ_comp t₀ k
  have hS_ne : ∀ k, (S k).Nonempty := fun k ↦ ⟨t₀, ht₀S k⟩
  have hg_meas : ∀ u : Θ, Measurable (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
      rpcEmpiricalScore α β γ s.1 s.2 (F u.1)) := fun u ↦ by
    have hf : Measurable (F u.1) := ((isBoundedCriticFamily_iff.mp hBound) u.1 u.2).1
    simp only [rpcEmpiricalScore_def]
    fun_prop
  refine measurable_of_tendsto_metrizable
    (fun k ↦ measurable_finset_sup'_emp (hS_ne k) hg_meas)
    (tendsto_pi_nhds.mpr fun s ↦ ?_)
  let g : Θ → ℝ := fun u ↦ rpcEmpiricalScore α β γ s.1 s.2 (F u.1)
  have hcont := continuousOn_rpcEmpiricalScore hα hβ hγ hBound hSmooth s.1 s.2
  have hbdd : BddAbove ((fun θ ↦ rpcEmpiricalScore α β γ s.1 s.2 (F θ)) '' Θ) :=
    hΘ_comp.bddAbove_image hcont
  have hlo : ∀ k, (S k).sup' (hS_ne k) g ≤ jRPCEmpirical α β γ Θ F s.1 s.2 := fun k ↦ by
    rw [jRPCEmpirical_def]
    exact Finset.sup'_le (hS_ne k) _ fun u _ ↦ le_csSup hbdd ⟨u.1, u.2, rfl⟩
  set L := rpcIncrementConst α β γ cL cU ρ
  have hL0 : 0 ≤ L := by
    simp only [L, rpcIncrementConst_def, criticSupBound_def]
    have : 0 ≤ max |cU| |cL| := le_max_of_le_left (abs_nonneg cU)
    positivity
  have hhi : ∀ k, jRPCEmpirical α β γ Θ F s.1 s.2 ≤
      (S k).sup' (hS_ne k) g + L * (1 / ((k : ℝ) + 1)) := fun k ↦ by
    rw [jRPCEmpirical_def]
    refine csSup_le (hΘ_ne.image _) fun _ ⟨θ, hθ, h_eq⟩ ↦ ?_
    rw [← h_eq]
    obtain ⟨v, hvS, hdv⟩ := hScov k ⟨θ, hθ⟩
    have hemp := abs_rpcEmpiricalScore_sub_le_lip hα hβ hγ hρ hBound hSmooth s.1 s.2 hθ v.2
    have hle_v : rpcEmpiricalScore α β γ s.1 s.2 (F θ) ≤ g v + L * dist (⟨θ, hθ⟩ : Θ) v := by
      dsimp only [g, L, Subtype.dist_eq]
      linarith [(abs_le.mp hemp).2]
    linarith [Finset.le_sup' g hvS, mul_le_mul_of_nonneg_left hdv hL0]
  have hzero : Filter.Tendsto (fun k : ℕ ↦ L * (1 / ((k : ℝ) + 1))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := L)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
    (Filter.Eventually.of_forall fun k ↦ sub_le_iff_le_add.mpr (hhi k))
    (Filter.Eventually.of_forall hlo)
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := jRPCEmpirical α β γ Θ F s.1 s.2)).sub hzero

/-- High-probability heterogeneous McDiarmid upper concentration of `rpcUniformDiscrepancy` around
its expectation under `rpcSampleMeasure n m P_XY`. -/
theorem measureReal_rpcUniformDiscrepancy_le_ge {𝒳 𝒴 Θ_type : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [PseudoMetricSpace Θ_type]
    {α β γ cL cU ρ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hc : cL < cU) (hρ : 0 < ρ)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {Θ : Set Θ_type} (hΘ_comp : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    {F : Θ_type → 𝒳 × 𝒴 → ℝ}
    (hBound : IsBoundedCriticFamily Θ F cL cU) (hSmooth : IsSmoothCriticFamily Θ F ρ)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (rpcSampleMeasure n m P_XY).real
      {s | rpcUniformDiscrepancy α β γ P_XY Θ F s.1 s.2 ≤
        (∫ s', rpcUniformDiscrepancy α β γ P_XY Θ F s'.1 s'.2 ∂rpcSampleMeasure n m P_XY) +
          rpcBoundedDiffConst α β γ cL cU * √(Real.log (1 / δ) / (min n m : ℝ))} ≥
      1 - δ := by
  let ν : Fin n ⊕ Fin m → Measure (𝒳 × 𝒴) :=
    Sum.elim (fun _ ↦ P_XY) (fun _ ↦ marginalProd P_XY)
  have _hν_prob : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦ by
    cases k <;> simp only [ν, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m ↦ 𝒳 × 𝒴)
  have mp : MeasurePreserving e (Measure.pi ν) (rpcSampleMeasure n m P_XY) := by
    rw [rpcSampleMeasure_def]
    exact measurePreserving_sumPiEquivProdPi ν
  let Z : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) → ℝ := fun s ↦
    rpcUniformDiscrepancy α β γ P_XY Θ F s.1 s.2
  have hZ_meas : Measurable Z :=
    measurable_rpcUniformDiscrepancy hα.le hβ.le hγ.le hρ.le P_XY hΘ_comp hΘ_ne
      hBound hSmooth hn hm
  let Z_pi : (Fin n ⊕ Fin m → 𝒳 × 𝒴) → ℝ := fun w ↦ Z (e w)
  have hZ_pi_meas : Measurable Z_pi := hZ_meas.comp e.measurable
  set c_pos := (criticRange cL cU + (β / 2) * criticSupBound cL cU ^ 2) / (n : ℝ)
  set c_neg := (α * criticRange cL cU + (γ / 2) * criticSupBound cL cU ^ 2) / (m : ℝ)
  let c : Fin n ⊕ Fin m → ℝ := Sum.elim (fun _ ↦ c_pos) (fun _ ↦ c_neg)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hM_pos : 0 < criticRange cL cU := by rw [criticRange_def]; linarith
  have hc_pos_gt : 0 < c_pos := by positivity
  have hc_neg_gt : 0 < c_neg := by positivity
  have hbd : HasBoundedDifferences Z_pi c := by
    rw [hasBoundedDifferences_iff]
    intro k w w' hww'
    have hbdd_s : ∀ s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴),
        BddAbove ((fun θ ↦ |rpcEmpiricalScore α β γ s.1 s.2 (F θ) -
          rpcPopulationScore α β γ P_XY (F θ)|) '' Θ) := fun s ↦
      ⟨rpcBoundedDiffConst α β γ cL cU, by
        rintro _ ⟨θ, hθ, rfl⟩
        exact abs_rpcEmpiricalScore_sub_rpcPopulationScore_le
          hα.le hβ.le hγ.le P_XY hBound hn hm s.1 s.2 hθ⟩
    cases k with
    | inl i₀ =>
      simp only [Z_pi, Z, rpcUniformDiscrepancy_def, c, Sum.elim_inl]
      refine abs_csSup_image_sub_le hΘ_ne (hbdd_s (e w)) (hbdd_s (e w'))
        hc_pos_gt.le fun θ hθ ↦ ?_
      have hbθ := ((isBoundedCriticFamily_iff.mp hBound) θ hθ).2
      have h1 := abs_abs_sub_abs_le_abs_sub
        (rpcEmpiricalScore α β γ (e w).1 (e w).2 (F θ) - rpcPopulationScore α β γ P_XY (F θ))
        (rpcEmpiricalScore α β γ (e w').1 (e w').2 (F θ) - rpcPopulationScore α β γ P_XY (F θ))
      have hneg_eq : (e w).2 = (e w').2 := funext fun j ↦ hww' (.inr j) (by simp)
      have hpos_off : ∀ i, i ≠ i₀ → (e w).1 i = (e w').1 i :=
        fun i hi ↦ hww' (.inl i) (fun h ↦ hi (Sum.inl.inj h))
      refine h1.trans ?_
      rw [sub_sub_sub_cancel_right, hneg_eq]
      exact abs_rpcEmpiricalScore_sub_of_posSamples_eq_off hβ.le hn (e w').2 hpos_off hbθ
    | inr j₀ =>
      simp only [Z_pi, Z, rpcUniformDiscrepancy_def, c, Sum.elim_inr]
      refine abs_csSup_image_sub_le hΘ_ne (hbdd_s (e w)) (hbdd_s (e w'))
        hc_neg_gt.le fun θ hθ ↦ ?_
      have hbθ := ((isBoundedCriticFamily_iff.mp hBound) θ hθ).2
      have h1 := abs_abs_sub_abs_le_abs_sub
        (rpcEmpiricalScore α β γ (e w).1 (e w).2 (F θ) - rpcPopulationScore α β γ P_XY (F θ))
        (rpcEmpiricalScore α β γ (e w').1 (e w').2 (F θ) - rpcPopulationScore α β γ P_XY (F θ))
      have hpos_eq : (e w).1 = (e w').1 := funext fun i ↦ hww' (.inl i) (by simp)
      have hneg_off : ∀ j, j ≠ j₀ → (e w).2 j = (e w').2 j :=
        fun j hj ↦ hww' (.inr j) (fun h ↦ hj (Sum.inr.inj h))
      refine h1.trans ?_
      rw [sub_sub_sub_cancel_right, hpos_eq]
      exact abs_rpcEmpiricalScore_sub_of_negSamples_eq_off hα.le hγ.le hm (e w').1 hneg_off hbθ
  have hmin_pos : (0 : ℝ) < (min n m : ℝ) := by exact_mod_cast lt_min hn hm
  have hsum_pos : 0 < ∑ k : Fin n ⊕ Fin m, c k ^ 2 := by
    rw [Fintype.sum_sum_type]
    have h1 : 0 < ∑ _i : Fin n, c (.inl _i) ^ 2 := by
      simp only [c, Sum.elim_inl, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      positivity
    have h2 : 0 ≤ ∑ j : Fin m, c (.inr j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hsum_le : (∑ k : Fin n ⊕ Fin m, c k ^ 2) ≤
      rpcBoundedDiffConst α β γ cL cU ^ 2 / (min n m : ℝ) := by
    rw [Fintype.sum_sum_type]
    simp only [c, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    set A := criticRange cL cU + (β / 2) * criticSupBound cL cU ^ 2
    set B := α * criticRange cL cU + (γ / 2) * criticSupBound cL cU ^ 2
    have hA_eq : (n : ℝ) * c_pos ^ 2 = A ^ 2 / (n : ℝ) := by
      simp only [c_pos, div_pow]; field_simp [hnR.ne']; simp only [A]; ring
    have hB_eq : (m : ℝ) * c_neg ^ 2 = B ^ 2 / (m : ℝ) := by
      simp only [c_neg, div_pow]; field_simp [hmR.ne']; simp only [B]; ring
    have hmin_n : (min n m : ℝ) ≤ (n : ℝ) := by exact_mod_cast min_le_left n m
    have hmin_m : (min n m : ℝ) ≤ (m : ℝ) := by exact_mod_cast min_le_right n m
    have hd1 : A ^ 2 / (n : ℝ) ≤ A ^ 2 / (min n m : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg A) hmin_pos hmin_n
    have hd2 : B ^ 2 / (m : ℝ) ≤ B ^ 2 / (min n m : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg B) hmin_pos hmin_m
    have hAB : A + B = rpcBoundedDiffConst α β γ cL cU := by
      simp only [A, B, rpcBoundedDiffConst_def]; ring
    have hsq_AB : A ^ 2 + B ^ 2 ≤ rpcBoundedDiffConst α β γ cL cU ^ 2 := by
      rw [← hAB]; nlinarith [show 0 ≤ A by positivity, show 0 ≤ B by positivity]
    rw [hA_eq, hB_eq]
    calc A ^ 2 / (n : ℝ) + B ^ 2 / (m : ℝ)
      _ ≤ A ^ 2 / (min n m : ℝ) + B ^ 2 / (min n m : ℝ) := add_le_add hd1 hd2
      _ = (A ^ 2 + B ^ 2) / (min n m : ℝ) := (add_div _ _ _).symm
      _ ≤ rpcBoundedDiffConst α β γ cL cU ^ 2 / (min n m : ℝ) :=
          div_le_div_of_nonneg_right hsq_AB hmin_pos.le
  set τ := rpcBoundedDiffConst α β γ cL cU * √(Real.log (1 / δ) / (min n m : ℝ))
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ.1 hδ.2)
  have hτ_nonneg : 0 ≤ τ :=
    mul_nonneg (rpcBoundedDiffConst_pos hα hβ hγ hc).le (Real.sqrt_nonneg _)
  have htail := hbd.measureReal_sub_integral_ge_le ν hZ_pi_meas hτ_nonneg
  have hexp_le : Real.exp (-2 * τ ^ 2 / ∑ k, c k ^ 2) ≤ δ := by
    have hτ2 : τ ^ 2 = rpcBoundedDiffConst α β γ cL cU ^ 2 *
        (Real.log (1 / δ) / (min n m : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hge_log : Real.log (1 / δ) ≤ 2 * τ ^ 2 / ∑ k, c k ^ 2 := by
      rw [le_div_iff₀ hsum_pos]
      have h1 : (∑ k, c k ^ 2) * Real.log (1 / δ) ≤
          (rpcBoundedDiffConst α β γ cL cU ^ 2 / (min n m : ℝ)) * Real.log (1 / δ) :=
        mul_le_mul_of_nonneg_right hsum_le hlog_pos.le
      have h2 : (rpcBoundedDiffConst α β γ cL cU ^ 2 / (min n m : ℝ)) * Real.log (1 / δ) =
          τ ^ 2 := by rw [hτ2]; ring
      linarith [sq_nonneg τ]
    have hneg : -2 * τ ^ 2 / ∑ k, c k ^ 2 ≤ Real.log δ := by
      rw [show -2 * τ ^ 2 / ∑ k, c k ^ 2 = -(2 * τ ^ 2 / ∑ k, c k ^ 2) by ring]
      have hlog_inv : -Real.log (1 / δ) = Real.log δ := by
        rw [one_div, Real.log_inv, neg_neg]
      linarith
    exact (Real.exp_le_exp.mpr hneg).trans_eq (Real.exp_log hδ.1)
  have hI_eq : (∫ w, Z_pi w ∂Measure.pi ν) = ∫ s, Z s ∂rpcSampleMeasure n m P_XY :=
    mp.integral_comp' Z
  set I := ∫ s, Z s ∂rpcSampleMeasure n m P_XY
  let bad : Set ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)) := {s | I + τ < Z s}
  have hbad_meas : MeasurableSet bad := measurableSet_lt measurable_const hZ_meas
  have hbad_sub : e ⁻¹' bad ⊆ {w | τ ≤ Z_pi w - ∫ w', Z_pi w' ∂Measure.pi ν} := by
    intro w hw
    change I + τ < Z (e w) at hw
    change τ ≤ Z_pi w - ∫ w', Z_pi w' ∂Measure.pi ν
    rw [hI_eq]
    linarith [show Z_pi w = Z (e w) from rfl]
  have hbad_le : (rpcSampleMeasure n m P_XY).real bad ≤ δ := by
    have hmp_real : (rpcSampleMeasure n m P_XY).real bad = (Measure.pi ν).real (e ⁻¹' bad) := by
      simp only [Measure.real, mp.measure_preimage hbad_meas.nullMeasurableSet]
    rw [hmp_real]
    exact ((measureReal_mono hbad_sub (measure_ne_top _ _)).trans htail).trans hexp_le
  have hcompl : badᶜ = {s | Z s ≤ I + τ} := by
    ext s; simp [bad, not_lt]
  have hprob_good : (rpcSampleMeasure n m P_XY).real {s | Z s ≤ I + τ} =
      1 - (rpcSampleMeasure n m P_XY).real bad := by
    rw [← hcompl, probReal_compl_eq_one_sub hbad_meas]
  linarith

end HighProbabilityConcentration

/-! ### High-Probability Consistency and Excess-Error Bounds -/

section HighProbabilityConsistency

/-- Explicit high-probability RPC consistency constant
`2 * rpcExpectationConst α β γ cL cU ρ R + rpcBoundedDiffConst α β γ cL cU`. -/
noncomputable def rpcConsistencyConst (α β γ cL cU ρ R : ℝ) : ℝ :=
  2 * rpcExpectationConst α β γ cL cU ρ R + rpcBoundedDiffConst α β γ cL cU

/-- Definitional expansion of `rpcConsistencyConst`. -/
lemma rpcConsistencyConst_def (α β γ cL cU ρ R : ℝ) :
    rpcConsistencyConst α β γ cL cU ρ R =
      2 * rpcExpectationConst α β γ cL cU ρ R + rpcBoundedDiffConst α β γ cL cU := by rfl

/-- Strict positivity of `rpcConsistencyConst` when `α, β, γ, ρ > 0`, `cL < cU`, and `0 ≤ R`. -/
theorem rpcConsistencyConst_pos {α β γ cL cU ρ R : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hc : cL < cU) (hρ : 0 < ρ) (hR : 0 ≤ R) :
    0 < rpcConsistencyConst α β γ cL cU ρ R := by
  rw [rpcConsistencyConst_def]
  have h1 := rpcExpectationConst_pos hα hβ hγ hc hρ hR
  have h2 := rpcBoundedDiffConst_pos hα hβ hγ hc
  positivity

/-- Deterministic bias-variance decomposition for `jRPCEmpirical`: on a compact nonempty parameter
set `Θ`, there exists a deterministic population-optimal parameter `θStar ∈ Θ` attaining
`rpcApproxBias α β γ P_XY Θ F` such that whenever `rpcUniformDiscrepancy ≤ τ`, both
`|jRPC - jRPCEmpirical|` and `|jRPC - rpcEmpiricalScore (F θStar)|` are bounded by
`rpcApproxBias + τ`. -/
theorem discrepancy_implies_excess_and_param_bounds {𝒳 𝒴 Θ_type : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [PseudoMetricSpace Θ_type]
    {α β γ cL cU ρ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {Θ : Set Θ_type} (hΘ_comp : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    {F : Θ_type → 𝒳 × 𝒴 → ℝ}
    (hBound : IsBoundedCriticFamily Θ F cL cU) (hSmooth : IsSmoothCriticFamily Θ F ρ) :
    ∃ θStar ∈ Θ,
      |rpcPopulationScore α β γ P_XY (F θStar) - jRPC α β γ P_XY| =
        rpcApproxBias α β γ P_XY Θ F ∧
      ∀ {n m : ℕ} (posSamples : Fin n → 𝒳 × 𝒴) (negSamples : Fin m → 𝒳 × 𝒴) {τ : ℝ},
        rpcUniformDiscrepancy α β γ P_XY Θ F posSamples negSamples ≤ τ →
          |jRPC α β γ P_XY - jRPCEmpirical α β γ Θ F posSamples negSamples| ≤
              rpcApproxBias α β γ P_XY Θ F + τ ∧
            |jRPC α β γ P_XY - rpcEmpiricalScore α β γ posSamples negSamples (F θStar)| ≤
              rpcApproxBias α β γ P_XY Θ F + τ := by
  have hcont_pop := continuousOn_rpcPopulationScore hα.le hβ.le hγ.le P_XY hBound hSmooth
  have hcont_gap :
      ContinuousOn (fun θ ↦ |rpcPopulationScore α β γ P_XY (F θ) - jRPC α β γ P_XY|) Θ :=
    (hcont_pop.sub continuousOn_const).abs
  obtain ⟨θStar, hθStar_mem, hθStar_min⟩ := hΘ_comp.exists_isMinOn hΘ_ne hcont_gap
  have hgap_eq : |rpcPopulationScore α β γ P_XY (F θStar) - jRPC α β γ P_XY| =
      rpcApproxBias α β γ P_XY Θ F := by
    rw [rpcApproxBias_def]
    refine le_antisymm ?_ ?_
    · refine le_csInf (hΘ_ne.image _) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      exact hθStar_min hθ
    · exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _⟩ ⟨θStar, hθStar_mem, rfl⟩
  have hbias_nonneg : 0 ≤ rpcApproxBias α β γ P_XY Θ F :=
    hgap_eq ▸ abs_nonneg _
  have hpop_le : ∀ θ ∈ Θ, rpcPopulationScore α β γ P_XY (F θ) ≤ jRPC α β γ P_XY := fun θ hθ ↦ by
    obtain ⟨hmθ, hbθ⟩ := (isBoundedCriticFamily_iff.mp hBound) θ hθ
    exact (rpcPopulationScore_le_jRPC_of_bounded (α := α) hβ hγ P_XY hmθ hbθ).2.2.1
  have hpop_star : rpcPopulationScore α β γ P_XY (F θStar) =
      jRPC α β γ P_XY - rpcApproxBias α β γ P_XY Θ F := by
    obtain ⟨hmS, hbS⟩ := (isBoundedCriticFamily_iff.mp hBound) θStar hθStar_mem
    have hEq := (rpcPopulationScore_le_jRPC_of_bounded (α := α) hβ hγ P_XY hmS hbS).2.2.2
    linarith
  refine ⟨θStar, hθStar_mem, hgap_eq, fun {n m} posSamples negSamples {τ} hdisc ↦ ?_⟩
  have hcont_emp :=
    continuousOn_rpcEmpiricalScore hα.le hβ.le hγ.le hBound hSmooth posSamples negSamples
  have hbdd_emp :
      BddAbove ((fun θ ↦ rpcEmpiricalScore α β γ posSamples negSamples (F θ)) '' Θ) :=
    hΘ_comp.bddAbove_image hcont_emp
  have hbdd_disc :
      BddAbove ((fun θ ↦ |rpcEmpiricalScore α β γ posSamples negSamples (F θ) -
        rpcPopulationScore α β γ P_XY (F θ)|) '' Θ) :=
    hΘ_comp.bddAbove_image (hcont_emp.sub hcont_pop).abs
  have hpt_disc : ∀ θ ∈ Θ,
      |rpcEmpiricalScore α β γ posSamples negSamples (F θ) -
        rpcPopulationScore α β γ P_XY (F θ)| ≤ τ := fun θ hθ ↦
    (le_csSup hbdd_disc ⟨θ, hθ, rfl⟩).trans (by rwa [← rpcUniformDiscrepancy_def])
  have hparam_bd :
      |jRPC α β γ P_XY - rpcEmpiricalScore α β γ posSamples negSamples (F θStar)| ≤
        rpcApproxBias α β γ P_XY Θ F + τ := by
    have hstar_disc := abs_le.mp (hpt_disc θStar hθStar_mem)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hemp_le : jRPCEmpirical α β γ Θ F posSamples negSamples ≤
      jRPC α β γ P_XY + rpcApproxBias α β γ P_XY Θ F + τ := by
    rw [jRPCEmpirical_def]
    refine csSup_le (hΘ_ne.image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    have hθ_disc := (abs_le.mp (hpt_disc θ hθ)).2
    have hθ_pop := hpop_le θ hθ
    linarith
  have hemp_ge : jRPC α β γ P_XY - rpcApproxBias α β γ P_XY Θ F - τ ≤
      jRPCEmpirical α β γ Θ F posSamples negSamples := by
    have hle_sup : rpcEmpiricalScore α β γ posSamples negSamples (F θStar) ≤
        jRPCEmpirical α β γ Θ F posSamples negSamples := by
      rw [jRPCEmpirical_def]
      exact le_csSup hbdd_emp ⟨θStar, hθStar_mem, rfl⟩
    have hstar_lo := (abs_le.mp (hpt_disc θStar hθStar_mem)).1
    linarith
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hparam_bd⟩

/-- General high-probability consistency and excess-score bound for Relative Predictive Coding on
any finite-dimensional normed space `E` (including `Module.finrank ℝ E = 0`): `0 ≤ J_{RPC} ≤
1 / (2 β) + α² / (2 γ)`, and there exists a deterministic `θStar ∈ Θ` attaining `rpcApproxBias`
such that with probability at least `1 - δ`, both `|J_{RPC} - Ĵ^{m,n}_{RPC}|` and
`|J_{RPC} - Ĵ^{m,n}_{RPC,θStar}|` are bounded by
`rpcApproxBias + rpcConsistencyConst * √(((finrank ℝ E) + 1 + log(1 / δ)) / min n m)`. -/
theorem jRPCEmpirical_consistency_bound_general {𝒳 𝒴 E : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {α β γ cL cU ρ R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hc : cL < cU)
    (hρ : 0 < ρ) (hR : 0 ≤ R)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {Θ : Set E} (hΘ_comp : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    {θ₀ : E} (hΘ_ball : Θ ⊆ Metric.closedBall θ₀ R)
    {F : E → 𝒳 × 𝒴 → ℝ}
    (hBound : IsBoundedCriticFamily Θ F cL cU) (hSmooth : IsSmoothCriticFamily Θ F ρ)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (0 ≤ jRPC α β γ P_XY ∧ jRPC α β γ P_XY ≤ 1 / (2 * β) + α ^ 2 / (2 * γ)) ∧
      ∃ θStar ∈ Θ,
        |rpcPopulationScore α β γ P_XY (F θStar) - jRPC α β γ P_XY| =
          rpcApproxBias α β γ P_XY Θ F ∧
        (rpcSampleMeasure n m P_XY).real
          {s | |jRPC α β γ P_XY - jRPCEmpirical α β γ Θ F s.1 s.2| ≤
                rpcApproxBias α β γ P_XY Θ F +
                  rpcConsistencyConst α β γ cL cU ρ R *
                    √(((Module.finrank ℝ E : ℝ) + 1 + Real.log (1 / δ)) / (min n m : ℝ)) ∧
              |jRPC α β γ P_XY - rpcEmpiricalScore α β γ s.1 s.2 (F θStar)| ≤
                rpcApproxBias α β γ P_XY Θ F +
                  rpcConsistencyConst α β γ cL cU ρ R *
                    √(((Module.finrank ℝ E : ℝ) + 1 + Real.log (1 / δ)) / (min n m : ℝ))} ≥
          1 - δ := by
  refine ⟨jRPC_nonneg_and_le α hβ hγ P_XY, ?_⟩
  obtain ⟨θStar, hθStar_mem, hgap_eq, hdet⟩ :=
    discrepancy_implies_excess_and_param_bounds hα hβ hγ P_XY hΘ_comp hΘ_ne hBound hSmooth
  refine ⟨θStar, hθStar_mem, hgap_eq, ?_⟩
  have hconc := measureReal_rpcUniformDiscrepancy_le_ge
    hα hβ hγ hc hρ P_XY hΘ_comp hΘ_ne hBound hSmooth hn hm hδ
  have hexp := integral_rpcUniformDiscrepancy_le
    hα hβ hγ hc hρ hR P_XY hΘ_comp hΘ_ne hΘ_ball hBound hSmooth hn hm
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set L : ℝ := Real.log (1 / δ)
  have hd_nonneg : 0 ≤ d := Nat.cast_nonneg _
  have hL_pos : 0 < L := Real.log_pos (one_lt_one_div hδ.1 hδ.2)
  have hsqrt_d : √d ≤ √(d + 1 + L) := Real.sqrt_le_sqrt (by linarith)
  have hsqrt_one : (1 : ℝ) ≤ √(d + 1 + L) := Real.one_le_sqrt.mpr (by linarith)
  have hsqrt_L : √L ≤ √(d + 1 + L) := Real.sqrt_le_sqrt (by linarith)
  have hC_exp_pos := rpcExpectationConst_pos hα hβ hγ hc hρ hR
  have hC_bd_pos := rpcBoundedDiffConst_pos hα hβ hγ hc
  set τ_gen := rpcConsistencyConst α β γ cL cU ρ R * √((d + 1 + L) / (min n m : ℝ))
  have hsum_tau :
      (∫ s', rpcUniformDiscrepancy α β γ P_XY Θ F s'.1 s'.2 ∂rpcSampleMeasure n m P_XY) +
        rpcBoundedDiffConst α β γ cL cU * √(L / (min n m : ℝ)) ≤ τ_gen := by
    have h1 : rpcExpectationConst α β γ cL cU ρ R * (√d + 1) / √(min n m : ℝ) ≤
        2 * rpcExpectationConst α β γ cL cU ρ R * √(d + 1 + L) / √(min n m : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      nlinarith
    have h2 : rpcBoundedDiffConst α β γ cL cU * √(L / (min n m : ℝ)) ≤
        rpcBoundedDiffConst α β γ cL cU * √(d + 1 + L) / √(min n m : ℝ) := by
      rw [Real.sqrt_div hL_pos.le, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_L hC_bd_pos.le)
        (Real.sqrt_nonneg _)
    have h3 : τ_gen =
        2 * rpcExpectationConst α β γ cL cU ρ R * √(d + 1 + L) / √(min n m : ℝ) +
          rpcBoundedDiffConst α β γ cL cU * √(d + 1 + L) / √(min n m : ℝ) := by
      simp only [τ_gen, rpcConsistencyConst_def]
      rw [Real.sqrt_div (by positivity)]
      ring
    linarith
  refine hconc.trans (measureReal_mono (fun s hs ↦ ?_) (measure_ne_top _ _))
  exact hdet s.1 s.2 (le_trans hs hsum_tau)

/-- High-probability consistency and excess-score bound for Relative Predictive Coding on any
positive-dimensional real normed space (`0 < Module.finrank ℝ E`), matching the exact
`O(√((d + log(1 / δ)) / min n m))` rate up to the model approximation bias `rpcApproxBias`. -/
theorem jRPCEmpirical_consistency_bound {𝒳 𝒴 E : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hd_pos : 0 < Module.finrank ℝ E)
    {α β γ cL cU ρ R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hc : cL < cU)
    (hρ : 0 < ρ) (hR : 0 ≤ R)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {Θ : Set E} (hΘ_comp : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    {θ₀ : E} (hΘ_ball : Θ ⊆ Metric.closedBall θ₀ R)
    {F : E → 𝒳 × 𝒴 → ℝ}
    (hBound : IsBoundedCriticFamily Θ F cL cU) (hSmooth : IsSmoothCriticFamily Θ F ρ)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (0 ≤ jRPC α β γ P_XY ∧ jRPC α β γ P_XY ≤ 1 / (2 * β) + α ^ 2 / (2 * γ)) ∧
      ∃ θStar ∈ Θ,
        |rpcPopulationScore α β γ P_XY (F θStar) - jRPC α β γ P_XY| =
          rpcApproxBias α β γ P_XY Θ F ∧
        (rpcSampleMeasure n m P_XY).real
          {s | |jRPC α β γ P_XY - jRPCEmpirical α β γ Θ F s.1 s.2| ≤
                rpcApproxBias α β γ P_XY Θ F +
                  rpcConsistencyConst α β γ cL cU ρ R *
                    √(((Module.finrank ℝ E : ℝ) + Real.log (1 / δ)) / (min n m : ℝ)) ∧
              |jRPC α β γ P_XY - rpcEmpiricalScore α β γ s.1 s.2 (F θStar)| ≤
                rpcApproxBias α β γ P_XY Θ F +
                  rpcConsistencyConst α β γ cL cU ρ R *
                    √(((Module.finrank ℝ E : ℝ) + Real.log (1 / δ)) / (min n m : ℝ))} ≥
          1 - δ := by
  refine ⟨jRPC_nonneg_and_le α hβ hγ P_XY, ?_⟩
  obtain ⟨θStar, hθStar_mem, hgap_eq, hdet⟩ :=
    discrepancy_implies_excess_and_param_bounds hα hβ hγ P_XY hΘ_comp hΘ_ne hBound hSmooth
  refine ⟨θStar, hθStar_mem, hgap_eq, ?_⟩
  have hconc := measureReal_rpcUniformDiscrepancy_le_ge
    hα hβ hγ hc hρ P_XY hΘ_comp hΘ_ne hBound hSmooth hn hm hδ
  have hexp := integral_rpcUniformDiscrepancy_le
    hα hβ hγ hc hρ hR P_XY hΘ_comp hΘ_ne hΘ_ball hBound hSmooth hn hm
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set L : ℝ := Real.log (1 / δ)
  have hd_one : (1 : ℝ) ≤ d := by
    dsimp only [d]
    exact Nat.one_le_cast.mpr hd_pos
  have hL_pos : 0 < L := Real.log_pos (one_lt_one_div hδ.1 hδ.2)
  have hsqrt_d : √d ≤ √(d + L) := Real.sqrt_le_sqrt (by linarith)
  have hsqrt_one : (1 : ℝ) ≤ √(d + L) := Real.one_le_sqrt.mpr (by linarith)
  have hsqrt_L : √L ≤ √(d + L) := Real.sqrt_le_sqrt (by linarith)
  have hC_exp_pos := rpcExpectationConst_pos hα hβ hγ hc hρ hR
  have hC_bd_pos := rpcBoundedDiffConst_pos hα hβ hγ hc
  set τ_d := rpcConsistencyConst α β γ cL cU ρ R * √((d + L) / (min n m : ℝ))
  have hsum_tau :
      (∫ s', rpcUniformDiscrepancy α β γ P_XY Θ F s'.1 s'.2 ∂rpcSampleMeasure n m P_XY) +
        rpcBoundedDiffConst α β γ cL cU * √(L / (min n m : ℝ)) ≤ τ_d := by
    have h1 : rpcExpectationConst α β γ cL cU ρ R * (√d + 1) / √(min n m : ℝ) ≤
        2 * rpcExpectationConst α β γ cL cU ρ R * √(d + L) / √(min n m : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      nlinarith
    have h2 : rpcBoundedDiffConst α β γ cL cU * √(L / (min n m : ℝ)) ≤
        rpcBoundedDiffConst α β γ cL cU * √(d + L) / √(min n m : ℝ) := by
      rw [Real.sqrt_div hL_pos.le, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_L hC_bd_pos.le)
        (Real.sqrt_nonneg _)
    have h3 : τ_d =
        2 * rpcExpectationConst α β γ cL cU ρ R * √(d + L) / √(min n m : ℝ) +
          rpcBoundedDiffConst α β γ cL cU * √(d + L) / √(min n m : ℝ) := by
      simp only [τ_d, rpcConsistencyConst_def]
      rw [Real.sqrt_div (by positivity)]
      ring
    linarith
  refine hconc.trans (measureReal_mono (fun s hs ↦ ?_) (measure_ne_top _ _))
  exact hdet s.1 s.2 (le_trans hs hsum_tau)

/-- Coordinate-space specialization of `jRPCEmpirical_consistency_bound` to compact parameter sets
`Θ ⊆ Fin d → ℝ` (`0 < d`). -/
theorem jRPCEmpirical_consistency_bound_fin {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {d : ℕ} (hd : 0 < d)
    {α β γ cL cU ρ R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hc : cL < cU)
    (hρ : 0 < ρ) (hR : 0 ≤ R)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {Θ : Set (Fin d → ℝ)} (hΘ_comp : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    {θ₀ : Fin d → ℝ} (hΘ_ball : Θ ⊆ Metric.closedBall θ₀ R)
    {F : (Fin d → ℝ) → 𝒳 × 𝒴 → ℝ}
    (hBound : IsBoundedCriticFamily Θ F cL cU) (hSmooth : IsSmoothCriticFamily Θ F ρ)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (0 ≤ jRPC α β γ P_XY ∧ jRPC α β γ P_XY ≤ 1 / (2 * β) + α ^ 2 / (2 * γ)) ∧
      ∃ θStar ∈ Θ,
        |rpcPopulationScore α β γ P_XY (F θStar) - jRPC α β γ P_XY| =
          rpcApproxBias α β γ P_XY Θ F ∧
        (rpcSampleMeasure n m P_XY).real
          {s | |jRPC α β γ P_XY - jRPCEmpirical α β γ Θ F s.1 s.2| ≤
                rpcApproxBias α β γ P_XY Θ F +
                  rpcConsistencyConst α β γ cL cU ρ R *
                    √(((d : ℝ) + Real.log (1 / δ)) / (min n m : ℝ)) ∧
              |jRPC α β γ P_XY - rpcEmpiricalScore α β γ s.1 s.2 (F θStar)| ≤
                rpcApproxBias α β γ P_XY Θ F +
                  rpcConsistencyConst α β γ cL cU ρ R *
                    √(((d : ℝ) + Real.log (1 / δ)) / (min n m : ℝ))} ≥
          1 - δ := by
  have hd_fin : 0 < Module.finrank ℝ (Fin d → ℝ) := by
    simpa only [Module.finrank_fin_fun] using hd
  simpa only [Module.finrank_fin_fun] using
    jRPCEmpirical_consistency_bound hd_fin hα hβ hγ hc hρ hR P_XY
      hΘ_comp hΘ_ne hΘ_ball hBound hSmooth hn hm hδ

/-- Realizable-regime (`rpcApproxBias = 0`) high-probability convergence rate: when the critic
family on `Θ` incurs zero population approximation bias and `0 < Module.finrank ℝ E`, both
`|J_{RPC} - Ĵ^{m,n}_{RPC}|` and `|J_{RPC} - Ĵ^{m,n}_{RPC,θStar}|` decay at the pure
`O(√((d + log(1 / δ)) / min n m))` rate with probability at least `1 - δ`. -/
theorem jRPCEmpirical_rate_of_zero_approxBias {𝒳 𝒴 E : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hd_pos : 0 < Module.finrank ℝ E)
    {α β γ cL cU ρ R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hc : cL < cU)
    (hρ : 0 < ρ) (hR : 0 ≤ R)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {Θ : Set E} (hΘ_comp : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    {θ₀ : E} (hΘ_ball : Θ ⊆ Metric.closedBall θ₀ R)
    {F : E → 𝒳 × 𝒴 → ℝ}
    (hBound : IsBoundedCriticFamily Θ F cL cU) (hSmooth : IsSmoothCriticFamily Θ F ρ)
    (hZeroBias : rpcApproxBias α β γ P_XY Θ F = 0)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ θStar ∈ Θ,
      rpcPopulationScore α β γ P_XY (F θStar) = jRPC α β γ P_XY ∧
      (rpcSampleMeasure n m P_XY).real
        {s | |jRPC α β γ P_XY - jRPCEmpirical α β γ Θ F s.1 s.2| ≤
              rpcConsistencyConst α β γ cL cU ρ R *
                √(((Module.finrank ℝ E : ℝ) + Real.log (1 / δ)) / (min n m : ℝ)) ∧
            |jRPC α β γ P_XY - rpcEmpiricalScore α β γ s.1 s.2 (F θStar)| ≤
              rpcConsistencyConst α β γ cL cU ρ R *
                √(((Module.finrank ℝ E : ℝ) + Real.log (1 / δ)) / (min n m : ℝ))} ≥
        1 - δ := by
  obtain ⟨_, θStar, hθStar_mem, hgap_eq, hprob⟩ :=
    jRPCEmpirical_consistency_bound hd_pos hα hβ hγ hc hρ hR P_XY
      hΘ_comp hΘ_ne hΘ_ball hBound hSmooth hn hm hδ
  rw [hZeroBias] at hgap_eq hprob
  simp only [zero_add] at hprob
  exact ⟨θStar, hθStar_mem, sub_eq_zero.mp (abs_eq_zero.mp hgap_eq), hprob⟩

end HighProbabilityConsistency

/-! ### Non-Atomic Three-Layer Sigmoid `NeuralNetwork.ANN` Approximation-Bias Counterexample -/

section SigmoidApproximationBiasCounterexample

private abbrev SymUnitInterval : Type := Set.Icc (-1 : ℝ) 1

private noncomputable def leftHalfMeas : Measure SymUnitInterval :=
  Measure.comap Subtype.val (volume.restrict (Set.Icc (-1 : ℝ) 0))

private noncomputable def rightHalfMeas : Measure SymUnitInterval :=
  Measure.comap Subtype.val (volume.restrict (Set.Ioc (0 : ℝ) 1))

private noncomputable def unifSymMeas : Measure SymUnitInterval :=
  (1 / 2 : ℝ≥0) • leftHalfMeas + (1 / 2 : ℝ≥0) • rightHalfMeas

private noncomputable def corrQuadMeas : Measure (SymUnitInterval × SymUnitInterval) :=
  (3 / 8 : ℝ≥0) • (leftHalfMeas.prod leftHalfMeas) +
    (3 / 8 : ℝ≥0) • (rightHalfMeas.prod rightHalfMeas) +
    (1 / 8 : ℝ≥0) • (leftHalfMeas.prod rightHalfMeas) +
    (1 / 8 : ℝ≥0) • (rightHalfMeas.prod leftHalfMeas)

private lemma measurableEmbedding_symCoe :
    MeasurableEmbedding (Subtype.val : SymUnitInterval → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc

private lemma image_univ_symCoe :
    (Subtype.val : SymUnitInterval → ℝ) '' Set.univ = Set.Icc (-1 : ℝ) 1 := by
  ext x; simp

private lemma leftHalfMeas_univ : leftHalfMeas Set.univ = 1 := by
  rw [leftHalfMeas, measurableEmbedding_symCoe.comap_apply, image_univ_symCoe,
    Measure.restrict_apply measurableSet_Icc]
  have hinter : Set.Icc (-1 : ℝ) 1 ∩ Set.Icc (-1 : ℝ) 0 = Set.Icc (-1 : ℝ) 0 :=
    Set.inter_eq_right.mpr (Set.Icc_subset_Icc_right zero_le_one)
  rw [hinter, Real.volume_Icc]
  norm_num

private lemma rightHalfMeas_univ : rightHalfMeas Set.univ = 1 := by
  rw [rightHalfMeas, measurableEmbedding_symCoe.comap_apply, image_univ_symCoe,
    Measure.restrict_apply measurableSet_Icc]
  have hinter : Set.Icc (-1 : ℝ) 1 ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) 1 :=
    Set.inter_eq_right.mpr (Set.Ioc_subset_Icc_self.trans
      (Set.Icc_subset_Icc_left (by norm_num)))
  rw [hinter, Real.volume_Ioc]
  norm_num

private instance instIsProbabilityMeasureLeftHalf : IsProbabilityMeasure leftHalfMeas :=
  ⟨leftHalfMeas_univ⟩

private instance instIsProbabilityMeasureRightHalf : IsProbabilityMeasure rightHalfMeas :=
  ⟨rightHalfMeas_univ⟩

private lemma nnreal_half_add_half :
    (((1 / 2 : ℝ≥0) : ℝ≥0∞) + ((1 / 2 : ℝ≥0) : ℝ≥0∞)) = 1 := by
  rw [← ENNReal.coe_add]; exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)

private lemma unifSymMeas_univ : unifSymMeas Set.univ = 1 := by
  simp only [unifSymMeas, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
    leftHalfMeas_univ, rightHalfMeas_univ, mul_one, nnreal_half_add_half]

private instance instIsProbabilityMeasureUnifSym : IsProbabilityMeasure unifSymMeas :=
  ⟨unifSymMeas_univ⟩

private lemma corrQuadMeas_univ : corrQuadMeas Set.univ = 1 := by
  simp only [corrQuadMeas, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
    measure_univ, mul_one, ← ENNReal.coe_add]
  exact_mod_cast (by norm_num : (3 / 8 : ℝ≥0) + 3 / 8 + 1 / 8 + 1 / 8 = 1)

private instance instIsProbabilityMeasureCorrQuad : IsProbabilityMeasure corrQuadMeas :=
  ⟨corrQuadMeas_univ⟩

private lemma leftHalfMeas_singleton (x : SymUnitInterval) : leftHalfMeas {x} = 0 := by
  rw [leftHalfMeas, measurableEmbedding_symCoe.comap_apply, Set.image_singleton,
    Measure.restrict_apply (measurableSet_singleton x.1)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton x.1)

private lemma rightHalfMeas_singleton (x : SymUnitInterval) : rightHalfMeas {x} = 0 := by
  rw [rightHalfMeas, measurableEmbedding_symCoe.comap_apply, Set.image_singleton,
    Measure.restrict_apply (measurableSet_singleton x.1)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton x.1)

private lemma prod_singleton_eq_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} (ν : Measure β) [SFinite ν] {x : α} (hx : μ {x} = 0) (y : β) :
    (μ.prod ν) {(x, y)} = 0 := by
  have hsing : ({(x, y)} : Set (α × β)) = {x} ×ˢ {y} := by ext w; simp [Prod.ext_iff]
  rw [hsing, Measure.prod_prod, hx, zero_mul]

private lemma nullSingletonClass_corrQuadMeas : NullSingletonClass corrQuadMeas := by
  refine ⟨fun ⟨x, y⟩ ↦ ?_⟩
  rw [corrQuadMeas, add_apply, add_apply, add_apply]
  simp only [smul_apply, prod_singleton_eq_zero _ (leftHalfMeas_singleton x),
    prod_singleton_eq_zero _ (rightHalfMeas_singleton x), smul_zero, add_zero]

private lemma fst_nnreal_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0) (μ : Measure (α × β)) : (c • μ).fst = c • μ.fst := by
  ext s hs
  rw [Measure.fst_apply hs, smul_apply, smul_apply, Measure.fst_apply hs]

private lemma snd_nnreal_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0) (μ : Measure (α × β)) : (c • μ).snd = c • μ.snd := by
  ext s hs
  rw [Measure.snd_apply hs, smul_apply, smul_apply, Measure.snd_apply hs]

private lemma corrQuadMeas_fst : corrQuadMeas.fst = unifSymMeas := by
  simp only [corrQuadMeas, unifSymMeas, Measure.fst_add, fst_nnreal_smul, Measure.fst_prod]
  ext s _hs
  simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hcoef : (((3 / 8 : ℝ≥0) : ℝ≥0∞) + ((1 / 8 : ℝ≥0) : ℝ≥0∞)) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add]; congr 1; norm_num
  calc ((3 / 8 : ℝ≥0) : ℝ≥0∞) * leftHalfMeas s + ((3 / 8 : ℝ≥0) : ℝ≥0∞) * rightHalfMeas s +
        ((1 / 8 : ℝ≥0) : ℝ≥0∞) * leftHalfMeas s + ((1 / 8 : ℝ≥0) : ℝ≥0∞) * rightHalfMeas s
    _ = (((3 / 8 : ℝ≥0) : ℝ≥0∞) + ((1 / 8 : ℝ≥0) : ℝ≥0∞)) * leftHalfMeas s +
          (((3 / 8 : ℝ≥0) : ℝ≥0∞) + ((1 / 8 : ℝ≥0) : ℝ≥0∞)) * rightHalfMeas s := by
          simp only [add_mul]; ac_rfl
    _ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) * leftHalfMeas s +
          ((1 / 2 : ℝ≥0) : ℝ≥0∞) * rightHalfMeas s := by rw [hcoef]

private lemma corrQuadMeas_snd : corrQuadMeas.snd = unifSymMeas := by
  simp only [corrQuadMeas, unifSymMeas, Measure.snd_add, snd_nnreal_smul, Measure.snd_prod]
  ext s _hs
  simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hcoef : (((3 / 8 : ℝ≥0) : ℝ≥0∞) + ((1 / 8 : ℝ≥0) : ℝ≥0∞)) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add]; congr 1; norm_num
  calc ((3 / 8 : ℝ≥0) : ℝ≥0∞) * leftHalfMeas s + ((3 / 8 : ℝ≥0) : ℝ≥0∞) * rightHalfMeas s +
        ((1 / 8 : ℝ≥0) : ℝ≥0∞) * rightHalfMeas s + ((1 / 8 : ℝ≥0) : ℝ≥0∞) * leftHalfMeas s
    _ = (((3 / 8 : ℝ≥0) : ℝ≥0∞) + ((1 / 8 : ℝ≥0) : ℝ≥0∞)) * leftHalfMeas s +
          (((3 / 8 : ℝ≥0) : ℝ≥0∞) + ((1 / 8 : ℝ≥0) : ℝ≥0∞)) * rightHalfMeas s := by
          simp only [add_mul]; ac_rfl
    _ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) * leftHalfMeas s +
          ((1 / 2 : ℝ≥0) : ℝ≥0∞) * rightHalfMeas s := by rw [hcoef]

private lemma marginalProd_corrQuadMeas :
    marginalProd corrQuadMeas =
      (1 / 4 : ℝ≥0) • (leftHalfMeas.prod leftHalfMeas) +
        (1 / 4 : ℝ≥0) • (rightHalfMeas.prod rightHalfMeas) +
        (1 / 4 : ℝ≥0) • (leftHalfMeas.prod rightHalfMeas) +
        (1 / 4 : ℝ≥0) • (rightHalfMeas.prod leftHalfMeas) := by
  rw [marginalProd_def, corrQuadMeas_fst, corrQuadMeas_snd]
  simp only [unifSymMeas, Measure.add_prod, Measure.prod_add,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_add, smul_smul]
  have hquarter : (1 / 2 : ℝ≥0) * (1 / 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by norm_num
  rw [hquarter]
  ac_rfl

private lemma nullSingletonClass_marginalProd_corrQuadMeas :
    NullSingletonClass (marginalProd corrQuadMeas) := by
  refine ⟨fun ⟨x, y⟩ ↦ ?_⟩
  rw [marginalProd_corrQuadMeas, add_apply, add_apply, add_apply]
  simp only [smul_apply, prod_singleton_eq_zero _ (leftHalfMeas_singleton x),
    prod_singleton_eq_zero _ (rightHalfMeas_singleton x), smul_zero, add_zero]

private lemma corrQuadMeas_ac_marginalProd :
    corrQuadMeas ≪ marginalProd corrQuadMeas := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hzero ↦ ?_
  rw [marginalProd_corrQuadMeas, add_apply, add_apply, add_apply] at hzero
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, add_eq_zero, mul_eq_zero] at hzero
  have hq : ((1 / 4 : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (by norm_num)
  have hLL : (leftHalfMeas.prod leftHalfMeas) s = 0 := hzero.1.1.1.resolve_left hq
  have hRR : (rightHalfMeas.prod rightHalfMeas) s = 0 := hzero.1.1.2.resolve_left hq
  have hLR : (leftHalfMeas.prod rightHalfMeas) s = 0 := hzero.1.2.resolve_left hq
  have hRL : (rightHalfMeas.prod leftHalfMeas) s = 0 := hzero.2.resolve_left hq
  rw [corrQuadMeas, add_apply, add_apply, add_apply]
  simp only [smul_apply, hLL, hRR, hLR, hRL, smul_zero, add_zero]

private lemma marginalProd_ac_corrQuadMeas :
    marginalProd corrQuadMeas ≪ corrQuadMeas := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hzero ↦ ?_
  rw [corrQuadMeas, add_apply, add_apply, add_apply] at hzero
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, add_eq_zero, mul_eq_zero] at hzero
  have h38 : ((3 / 8 : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (by norm_num)
  have h18 : ((1 / 8 : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (by norm_num)
  have hLL : (leftHalfMeas.prod leftHalfMeas) s = 0 := hzero.1.1.1.resolve_left h38
  have hRR : (rightHalfMeas.prod rightHalfMeas) s = 0 := hzero.1.1.2.resolve_left h38
  have hLR : (leftHalfMeas.prod rightHalfMeas) s = 0 := hzero.1.2.resolve_left h18
  have hRL : (rightHalfMeas.prod leftHalfMeas) s = 0 := hzero.2.resolve_left h18
  rw [marginalProd_corrQuadMeas, add_apply, add_apply, add_apply]
  simp only [smul_apply, hLL, hRR, hLR, hRL, smul_zero, add_zero]

private def leftSet : Set SymUnitInterval := {x | x.1 ≤ 0}

private def rightSet : Set SymUnitInterval := {x | 0 < x.1}

private lemma measurableSet_leftSet : MeasurableSet leftSet :=
  measurableSet_le measurable_subtype_coe measurable_const

private lemma measurableSet_rightSet : MeasurableSet rightSet :=
  measurableSet_lt measurable_const measurable_subtype_coe

private lemma rightSet_eq_compl : rightSet = leftSetᶜ := by
  ext x; simp [leftSet, rightSet]

private lemma leftHalfMeas_rightSet : leftHalfMeas rightSet = 0 := by
  rw [leftHalfMeas, measurableEmbedding_symCoe.comap_apply,
    Measure.restrict_apply (measurableEmbedding_symCoe.measurableSet_image.mpr
      measurableSet_rightSet)]
  have hempty : Subtype.val '' rightSet ∩ Set.Icc (-1 : ℝ) 0 = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_image, rightSet, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro ⟨x, hx, rfl⟩ _ hle0
    exact not_lt_of_ge hle0 hx
  simp [hempty]

private lemma leftHalfMeas_leftSet : leftHalfMeas leftSet = 1 := by
  have huniv : leftSet ∪ rightSet = Set.univ := by
    rw [rightSet_eq_compl, Set.union_compl_self]
  have hdisj : Disjoint leftSet rightSet := by
    rw [rightSet_eq_compl]; exact disjoint_compl_right
  have hsum := measure_union hdisj measurableSet_rightSet (μ := leftHalfMeas)
  rw [huniv, leftHalfMeas_univ, leftHalfMeas_rightSet, add_zero] at hsum
  exact hsum.symm

private lemma rightHalfMeas_leftSet : rightHalfMeas leftSet = 0 := by
  rw [rightHalfMeas, measurableEmbedding_symCoe.comap_apply,
    Measure.restrict_apply (measurableEmbedding_symCoe.measurableSet_image.mpr
      measurableSet_leftSet)]
  have hempty : Subtype.val '' leftSet ∩ Set.Ioc (0 : ℝ) 1 = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_image, leftSet, Set.mem_Ioc, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro ⟨x, hx, rfl⟩ hgt0 _
    exact not_lt_of_ge hx hgt0
  simp [hempty]

private lemma rightHalfMeas_rightSet : rightHalfMeas rightSet = 1 := by
  have huniv : leftSet ∪ rightSet = Set.univ := by
    rw [rightSet_eq_compl, Set.union_compl_self]
  have hdisj : Disjoint leftSet rightSet := by
    rw [rightSet_eq_compl]; exact disjoint_compl_right
  have hsum := measure_union hdisj measurableSet_rightSet (μ := rightHalfMeas)
  rw [huniv, rightHalfMeas_univ, rightHalfMeas_leftSet, zero_add] at hsum
  exact hsum.symm

private def sameSignSet : Set (SymUnitInterval × SymUnitInterval) :=
  (leftSet ×ˢ leftSet) ∪ (rightSet ×ˢ rightSet)

private lemma measurableSet_sameSignSet : MeasurableSet sameSignSet :=
  (measurableSet_leftSet.prod measurableSet_leftSet).union
    (measurableSet_rightSet.prod measurableSet_rightSet)

private lemma disjoint_sameSign_rects :
    Disjoint (leftSet ×ˢ leftSet) (rightSet ×ˢ rightSet) := by
  rw [Set.disjoint_left]
  rintro ⟨x, _⟩ ⟨hxL, _⟩ ⟨hxR, _⟩
  change x.1 ≤ 0 at hxL
  change 0 < x.1 at hxR
  exact not_lt_of_ge hxL hxR

private lemma prod_apply_sameSignSet (μ₁ μ₂ : Measure SymUnitInterval) [SFinite μ₂] :
    (μ₁.prod μ₂) sameSignSet = μ₁ leftSet * μ₂ leftSet + μ₁ rightSet * μ₂ rightSet := by
  rw [sameSignSet, measure_union disjoint_sameSign_rects
    (measurableSet_rightSet.prod measurableSet_rightSet), Measure.prod_prod, Measure.prod_prod]

private lemma corrQuadMeas_sameSignSet : corrQuadMeas.real sameSignSet = 3 / 4 := by
  have hm : corrQuadMeas sameSignSet = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [corrQuadMeas, add_apply, add_apply, add_apply]
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, prod_apply_sameSignSet,
      leftHalfMeas_leftSet, leftHalfMeas_rightSet, rightHalfMeas_leftSet, rightHalfMeas_rightSet,
      mul_one, mul_zero, add_zero, zero_add, ← ENNReal.coe_add]
    congr 1; norm_num
  rw [Measure.real, hm, ENNReal.coe_toReal]
  norm_num

private lemma corrQuadMeas_sameSignSet_compl : corrQuadMeas.real sameSignSetᶜ = 1 / 4 := by
  rw [probReal_compl_eq_one_sub measurableSet_sameSignSet, corrQuadMeas_sameSignSet]
  norm_num

private lemma marginalProd_sameSignSet :
    (marginalProd corrQuadMeas).real sameSignSet = 1 / 2 := by
  have hm : (marginalProd corrQuadMeas) sameSignSet = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [marginalProd_corrQuadMeas, add_apply, add_apply, add_apply]
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, prod_apply_sameSignSet,
      leftHalfMeas_leftSet, leftHalfMeas_rightSet, rightHalfMeas_leftSet, rightHalfMeas_rightSet,
      mul_one, mul_zero, add_zero, zero_add, ← ENNReal.coe_add]
    congr 1; norm_num
  rw [Measure.real, hm, ENNReal.coe_toReal]
  norm_num

private lemma marginalProd_sameSignSet_compl :
    (marginalProd corrQuadMeas).real sameSignSetᶜ = 1 / 2 := by
  rw [probReal_compl_eq_one_sub measurableSet_sameSignSet, marginalProd_sameSignSet]
  norm_num

private noncomputable def stepTestCritic : SymUnitInterval × SymUnitInterval → ℝ :=
  sameSignSet.indicator (fun _ ↦ (1 / 5 : ℝ)) + sameSignSetᶜ.indicator (fun _ ↦ (-1 / 3 : ℝ))

private lemma integral_two_indicators {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] {S : Set Ω} (hS : MeasurableSet S) (a b : ℝ) :
    (∫ z, (S.indicator (fun _ ↦ a) z + Sᶜ.indicator (fun _ ↦ b) z) ∂ν) =
      a * ν.real S + b * ν.real Sᶜ := by
  have hi1 : Integrable (S.indicator fun _ : Ω ↦ a) ν := (integrable_const a).indicator hS
  have hi2 : Integrable (Sᶜ.indicator fun _ : Ω ↦ b) ν :=
    (integrable_const b).indicator hS.compl
  rw [integral_add hi1 hi2, integral_indicator_const _ hS, integral_indicator_const _ hS.compl,
    smul_eq_mul, smul_eq_mul, mul_comm (ν.real S) a, mul_comm (ν.real Sᶜ) b]

private lemma stepTestCritic_sq_eq (z : SymUnitInterval × SymUnitInterval) :
    stepTestCritic z ^ 2 =
      sameSignSet.indicator (fun _ ↦ (1 / 25 : ℝ)) z +
        sameSignSetᶜ.indicator (fun _ ↦ (1 / 9 : ℝ)) z := by
  by_cases hz : z ∈ sameSignSet <;> simp [stepTestCritic, hz] <;> norm_num

private lemma one_fifteenth_le_jRPC_corrQuadMeas :
    (1 / 15 : ℝ) ≤ jRPC 1 1 1 corrQuadMeas := by
  have hf_meas : Measurable stepTestCritic :=
    (measurable_const.indicator measurableSet_sameSignSet).add
      (measurable_const.indicator measurableSet_sameSignSet.compl)
  have hf_bdd : ∀ z, (-1 : ℝ) ≤ stepTestCritic z ∧ stepTestCritic z ≤ 1 := fun z ↦ by
    by_cases hz : z ∈ sameSignSet <;> simp [stepTestCritic, hz] <;> norm_num
  have hle := (rpcPopulationScore_le_jRPC_of_bounded (α := 1) (cL := -1) (cU := 1)
    zero_lt_one zero_lt_one corrQuadMeas hf_meas hf_bdd).2.2.1
  refine le_trans ?_ hle
  rw [rpcPopulationScore_def]
  have h1 : (∫ z, stepTestCritic z ∂corrQuadMeas) =
      (1 / 5 : ℝ) * (3 / 4) + (-1 / 3 : ℝ) * (1 / 4) := by
    simpa only [stepTestCritic, Pi.add_apply, corrQuadMeas_sameSignSet,
      corrQuadMeas_sameSignSet_compl] using
      integral_two_indicators corrQuadMeas measurableSet_sameSignSet (1 / 5) (-1 / 3)
  have h2 : (∫ z, stepTestCritic z ∂marginalProd corrQuadMeas) =
      (1 / 5 : ℝ) * (1 / 2) + (-1 / 3 : ℝ) * (1 / 2) := by
    simpa only [stepTestCritic, Pi.add_apply, marginalProd_sameSignSet,
      marginalProd_sameSignSet_compl] using
      integral_two_indicators (marginalProd corrQuadMeas) measurableSet_sameSignSet
        (1 / 5) (-1 / 3)
  have h3 : (∫ z, stepTestCritic z ^ 2 ∂corrQuadMeas) =
      (1 / 25 : ℝ) * (3 / 4) + (1 / 9 : ℝ) * (1 / 4) := by
    simp_rw [stepTestCritic_sq_eq]
    simpa only [corrQuadMeas_sameSignSet, corrQuadMeas_sameSignSet_compl] using
      integral_two_indicators corrQuadMeas measurableSet_sameSignSet (1 / 25) (1 / 9)
  have h4 : (∫ z, stepTestCritic z ^ 2 ∂marginalProd corrQuadMeas) =
      (1 / 25 : ℝ) * (1 / 2) + (1 / 9 : ℝ) * (1 / 2) := by
    simp_rw [stepTestCritic_sq_eq]
    simpa only [marginalProd_sameSignSet, marginalProd_sameSignSet_compl] using
      integral_two_indicators (marginalProd corrQuadMeas) measurableSet_sameSignSet
        (1 / 25) (1 / 9)
  rw [h1, h2, h3, h4]
  norm_num

private lemma abs_sigmoid_sub_le_quarter (x y : ℝ) :
    |Real.sigmoid x - Real.sigmoid y| ≤ (1 / 4 : ℝ) * |x - y| := by
  have hdiff : Differentiable ℝ Real.sigmoid :=
    (NeuralNetwork.contDiff_sigmoid' (k := 1)).differentiable one_ne_zero
  have hderiv : ∀ t ∈ (Set.univ : Set ℝ), ‖deriv Real.sigmoid t‖ ≤ (1 / 4 : ℝ) := fun t _ ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.deriv_sigmoid_pos t)]
    exact Real.deriv_sigmoid_le_quarter t
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (fun t _ ↦ hdiff.differentiableAt)
      hderiv convex_univ (Set.mem_univ y) (Set.mem_univ x)

private def embedSymPair (z : SymUnitInterval × SymUnitInterval) :
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  (WithLp.toLp 2 (fun _ ↦ z.1.1), WithLp.toLp 2 (fun _ ↦ z.2.1))

private lemma continuous_embedSymPair : Continuous embedSymPair := by
  unfold embedSymPair
  fun_prop

private noncomputable def smallSigmoidCritic
    (θ : Fin (rpcSigmoidParamDim 1 1 1) → ℝ) (z : SymUnitInterval × SymUnitInterval) : ℝ :=
  rpcSigmoidEval θ (embedSymPair z)

private def constHiddenSigmoidParam (v : ℝ) : Fin (rpcSigmoidParamDim 1 1 1) → ℝ :=
  Fin.addCases (fun _ : Fin 5 ↦ v) ![2, -1]

private lemma constHiddenSigmoidParam_mem {v : ℝ} (hv : |v| ≤ 1 / 100) :
    constHiddenSigmoidParam v ∈ rpcSigmoidBox 1 1 1 (1 / 100) (-1) 1 := by
  rw [rpcSigmoidBox_def, Set.mem_pi]
  intro k _
  refine Fin.addCases (fun _ ↦ ?_) (fun i ↦ ?_) k
  · simpa only [constHiddenSigmoidParam, Fin.addCases_left, Set.mem_Icc, ← abs_le] using hv
  · simp only [constHiddenSigmoidParam, Fin.addCases_right]
    fin_cases i
    · simp; norm_num
    · simp

private lemma mem_rpcSigmoidBox_one_iff {B cL cU : ℝ}
    {θ : Fin (rpcSigmoidParamDim 1 1 1) → ℝ} (hθ : θ ∈ rpcSigmoidBox 1 1 1 B cL cU) :
    (∀ i : Fin 5, |θ (Fin.castAdd 2 i)| ≤ B) ∧
      θ (Fin.natAdd 5 0) = cU - cL ∧
      θ (Fin.natAdd 5 1) = cL := by
  rw [rpcSigmoidBox_def, Set.mem_pi] at hθ
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · have hi := hθ (Fin.castAdd 2 i) trivial
    simpa only [Fin.addCases_left, Set.mem_Icc, ← abs_le] using hi
  · have h0 := hθ (Fin.natAdd 5 0) trivial
    simpa only [Fin.addCases_right, Matrix.cons_val_zero, Set.mem_Icc, le_antisymm_iff,
      and_comm] using h0
  · have h1 := hθ (Fin.natAdd 5 1) trivial
    simpa only [Fin.addCases_right, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Icc,
      le_antisymm_iff, and_comm] using h1

private lemma abs_concatEuclid_embedSymPair_le (z : SymUnitInterval × SymUnitInterval)
    (j : Fin (1 + 1)) : |(concatEuclid (embedSymPair z)).ofLp j| ≤ 1 := by
  rw [concatEuclid_ofLp]
  exact Fin.addCases (fun _ ↦ by simpa [embedSymPair] using abs_le.mpr z.1.2)
    (fun _ ↦ by simpa [embedSymPair] using abs_le.mpr z.2.2) j

private lemma abs_smallSigmoidCritic_le_hundredth
    {θ : Fin (rpcSigmoidParamDim 1 1 1) → ℝ}
    (hθ : θ ∈ rpcSigmoidBox 1 1 1 (1 / 100) (-1) 1)
    (z : SymUnitInterval × SymUnitInterval) :
    |smallSigmoidCritic θ z| ≤ 1 / 100 := by
  obtain ⟨hhid, hsOut, hbOut⟩ := mem_rpcSigmoidBox_one_iff hθ
  rw [smallSigmoidCritic, rpcSigmoidEval_eq]
  set idx_w2 : Fin 5 := Fin.castAdd 1 (Fin.natAdd 3 (0 : Fin 1))
  set idx_b2 : Fin 5 := Fin.natAdd 4 (0 : Fin 1)
  set s₁ := Real.sigmoid ((∑ j : Fin 2, θ (Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd 1
      (Fin.castAdd 1 (finProdFinEquiv ((0 : Fin 1), j)))))) *
        (concatEuclid (embedSymPair z)).ofLp j) +
      θ (Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd 2 (0 : Fin 1))))))
  change |θ (Fin.natAdd 5 0) * Real.sigmoid
    ((∑ k : Fin 1, θ (Fin.castAdd 2 (Fin.castAdd 1 (Fin.natAdd 3 k))) *
      Real.sigmoid ((∑ j : Fin 2, θ (Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd 1
        (Fin.castAdd 1 (finProdFinEquiv (k, j)))))) * (concatEuclid (embedSymPair z)).ofLp j) +
        θ (Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd 2 k)))))) +
      θ (Fin.castAdd 2 idx_b2)) + θ (Fin.natAdd 5 1)| ≤ 1 / 100
  rw [hsOut, hbOut, show (1 : ℝ) - -1 = 2 by norm_num, Fin.sum_univ_one]
  change |2 * Real.sigmoid (θ (Fin.castAdd 2 idx_w2) * s₁ + θ (Fin.castAdd 2 idx_b2)) + -1| ≤
    1 / 100
  set u := θ (Fin.castAdd 2 idx_w2) * s₁ + θ (Fin.castAdd 2 idx_b2)
  have hs₁ : |s₁| ≤ 1 := abs_le.mpr
    ⟨by linarith [Real.sigmoid_nonneg ((∑ j : Fin 2, θ (Fin.castAdd 2 (Fin.castAdd 1
      (Fin.castAdd 1 (Fin.castAdd 1 (finProdFinEquiv ((0 : Fin 1), j)))))) *
        (concatEuclid (embedSymPair z)).ofLp j) +
      θ (Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd 2 (0 : Fin 1))))))],
     Real.sigmoid_le_one _⟩
  have hw2 := hhid idx_w2
  have hb2 := hhid idx_b2
  have hu_abs : |u| ≤ 1 / 50 := by
    have hmul : |θ (Fin.castAdd 2 idx_w2) * s₁| ≤ 1 / 100 := by
      rw [abs_mul]; nlinarith [abs_nonneg s₁]
    linarith [abs_add_le (θ (Fin.castAdd 2 idx_w2) * s₁) (θ (Fin.castAdd 2 idx_b2))]
  have hsig0 : 2 * Real.sigmoid u + -1 = 2 * (Real.sigmoid u - Real.sigmoid 0) := by
    rw [Real.sigmoid_zero]; ring
  rw [hsig0, abs_mul, abs_of_pos zero_lt_two]
  have hlip := abs_sigmoid_sub_le_quarter u 0
  rw [sub_zero] at hlip
  linarith

private lemma isBoundedCriticFamily_smallSigmoidBox :
    IsBoundedCriticFamily (rpcSigmoidBox 1 1 1 (1 / 100) (-1) 1) smallSigmoidCritic (-1) 1 := by
  rw [isBoundedCriticFamily_iff]
  intro θ hθ
  refine ⟨?_, fun z ↦ ?_⟩
  · have heq : smallSigmoidCritic θ = fun z ↦
        (rpcSigmoidANN θ).realizeEuclidScalar Real.sigmoid
          (inDim_rpcSigmoidANN θ) (outDim_rpcSigmoidANN θ) (concatEuclid (embedSymPair z)) :=
      funext fun z ↦ rpcSigmoidEval_def θ (embedSymPair z)
    rw [heq]
    exact (((ANN.contDiff_realizeEuclidScalar_sigmoid (rpcSigmoidANN θ) (k := 1)
      (inDim_rpcSigmoidANN θ) (outDim_rpcSigmoidANN θ)).continuous).comp
      (continuous_concatEuclid.comp continuous_embedSymPair)).measurable
  · have hb := abs_le.mp (abs_smallSigmoidCritic_le_hundredth hθ z)
    exact ⟨by linarith, by linarith⟩

private lemma isSmoothCriticFamily_smallSigmoidBox :
    IsSmoothCriticFamily (rpcSigmoidBox 1 1 1 (1 / 100) (-1) 1) smallSigmoidCritic 2 := by
  rw [isSmoothCriticFamily_iff]
  intro z θ₁ hθ₁ θ₂ hθ₂
  obtain ⟨_hhid₁, hsOut₁, hbOut₁⟩ := mem_rpcSigmoidBox_one_iff hθ₁
  obtain ⟨hhid₂, hsOut₂, hbOut₂⟩ := mem_rpcSigmoidBox_one_iff hθ₂
  have hcoord : ∀ idx : Fin 7, |θ₁ idx - θ₂ idx| ≤ dist θ₁ θ₂ :=
    fun idx ↦ Real.dist_eq (θ₁ idx) (θ₂ idx) ▸ dist_le_pi_dist θ₁ θ₂ idx
  rw [smallSigmoidCritic, smallSigmoidCritic, rpcSigmoidEval_eq, rpcSigmoidEval_eq]
  change |(θ₁ (Fin.natAdd 5 0) * Real.sigmoid _ + θ₁ (Fin.natAdd 5 1)) -
    (θ₂ (Fin.natAdd 5 0) * Real.sigmoid _ + θ₂ (Fin.natAdd 5 1))| ≤ 2 * dist θ₁ θ₂
  rw [hsOut₁, hbOut₁, hsOut₂, hbOut₂, show (1 : ℝ) - -1 = 2 by norm_num]
  set v₁ := (∑ j : Fin 2, θ₁ (Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd 1
      (Fin.castAdd 1 (finProdFinEquiv ((0 : Fin 1), j)))))) *
        (concatEuclid (embedSymPair z)).ofLp j) +
      θ₁ (Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd 2 (0 : Fin 1)))))
  set v₂ := (∑ j : Fin 2, θ₂ (Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd 1
      (Fin.castAdd 1 (finProdFinEquiv ((0 : Fin 1), j)))))) *
        (concatEuclid (embedSymPair z)).ofLp j) +
      θ₂ (Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd 2 (0 : Fin 1)))))
  have hv_diff : |v₁ - v₂| ≤ 3 * dist θ₁ θ₂ := by
    simp only [v₁, v₂, Fin.sum_univ_two]
    set i₀ := Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd 1
      (Fin.castAdd 1 (finProdFinEquiv ((0 : Fin 1), (0 : Fin 2))))))
    set i₁ := Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd 1
      (Fin.castAdd 1 (finProdFinEquiv ((0 : Fin 1), (1 : Fin 2))))))
    set ib := Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd 2 (0 : Fin 1))))
    set x₀ := (concatEuclid (embedSymPair z)).ofLp 0
    set x₁ := (concatEuclid (embedSymPair z)).ofLp 1
    have hx₀ : |x₀| ≤ 1 := abs_concatEuclid_embedSymPair_le z 0
    have hx₁ : |x₁| ≤ 1 := abs_concatEuclid_embedSymPair_le z 1
    have hd₀ : |(θ₁ i₀ - θ₂ i₀) * x₀| ≤ dist θ₁ θ₂ := by
      rw [abs_mul]; nlinarith [hcoord i₀, abs_nonneg (θ₁ i₀ - θ₂ i₀), abs_nonneg x₀]
    have hd₁ : |(θ₁ i₁ - θ₂ i₁) * x₁| ≤ dist θ₁ θ₂ := by
      rw [abs_mul]; nlinarith [hcoord i₁, abs_nonneg (θ₁ i₁ - θ₂ i₁), abs_nonneg x₁]
    have hrew : (θ₁ i₀ * x₀ + θ₁ i₁ * x₁ + θ₁ ib) - (θ₂ i₀ * x₀ + θ₂ i₁ * x₁ + θ₂ ib) =
        (θ₁ i₀ - θ₂ i₀) * x₀ + ((θ₁ i₁ - θ₂ i₁) * x₁ + (θ₁ ib - θ₂ ib)) := by ring
    rw [hrew]
    linarith [abs_add_le ((θ₁ i₀ - θ₂ i₀) * x₀) ((θ₁ i₁ - θ₂ i₁) * x₁ + (θ₁ ib - θ₂ ib)),
      abs_add_le ((θ₁ i₁ - θ₂ i₁) * x₁) (θ₁ ib - θ₂ ib), hcoord ib]
  set iw_inner : Fin 5 := Fin.castAdd 1 (Fin.natAdd 3 (0 : Fin 1))
  set ib2_inner : Fin 5 := Fin.natAdd 4 (0 : Fin 1)
  set iw := Fin.castAdd 2 iw_inner
  set ib2 := Fin.castAdd 2 ib2_inner
  set u₁ := θ₁ iw * Real.sigmoid v₁ + θ₁ ib2
  set u₂ := θ₂ iw * Real.sigmoid v₂ + θ₂ ib2
  have hu_diff : |u₁ - u₂| ≤ 2 * dist θ₁ θ₂ + (1 / 400) * |v₁ - v₂| := by
    have hrew : u₁ - u₂ = (θ₁ iw - θ₂ iw) * Real.sigmoid v₁ +
        (θ₂ iw * (Real.sigmoid v₁ - Real.sigmoid v₂) + (θ₁ ib2 - θ₂ ib2)) := by
      simp only [u₁, u₂]; ring
    have hs₁ : |Real.sigmoid v₁| ≤ 1 :=
      abs_le.mpr ⟨by linarith [Real.sigmoid_nonneg v₁], Real.sigmoid_le_one v₁⟩
    have ht1 : |(θ₁ iw - θ₂ iw) * Real.sigmoid v₁| ≤ dist θ₁ θ₂ := by
      rw [abs_mul]
      nlinarith [hcoord iw, abs_nonneg (θ₁ iw - θ₂ iw), abs_nonneg (Real.sigmoid v₁)]
    have ht2 : |θ₂ iw * (Real.sigmoid v₁ - Real.sigmoid v₂)| ≤ (1 / 400) * |v₁ - v₂| := by
      rw [abs_mul]
      have hw₂ : |θ₂ iw| ≤ 1 / 100 := hhid₂ iw_inner
      nlinarith [abs_sigmoid_sub_le_quarter v₁ v₂, abs_nonneg (Real.sigmoid v₁ - Real.sigmoid v₂)]
    rw [hrew]
    linarith [abs_add_le ((θ₁ iw - θ₂ iw) * Real.sigmoid v₁)
        (θ₂ iw * (Real.sigmoid v₁ - Real.sigmoid v₂) + (θ₁ ib2 - θ₂ ib2)),
      abs_add_le (θ₂ iw * (Real.sigmoid v₁ - Real.sigmoid v₂)) (θ₁ ib2 - θ₂ ib2), hcoord ib2]
  simp only [Fin.sum_univ_one]
  change |(2 * Real.sigmoid u₁ + -1) - (2 * Real.sigmoid u₂ + -1)| ≤ 2 * dist θ₁ θ₂
  have houter : (2 * Real.sigmoid u₁ + -1) - (2 * Real.sigmoid u₂ + -1) =
      2 * (Real.sigmoid u₁ - Real.sigmoid u₂) := by ring
  rw [houter, abs_mul, abs_of_pos zero_lt_two]
  linarith [abs_sigmoid_sub_le_quarter u₁ u₂, dist_nonneg (x := θ₁) (y := θ₂)]

/-- Genuine non-degenerate counterexample to omitting `rpcApproxBias` on a fixed compact parameter
domain: there exist a non-atomic correlated probability measure `P_XY` on
`Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1` (mutually absolutely continuous with
`marginalProd P_XY`) and a compact non-singleton three-layer sigmoid `NeuralNetwork.ANN`
parameter box `Θ = rpcSigmoidBox 1 1 1 (1 / 100) (-1) 1 ⊆ Fin 7 → ℝ` satisfying boundedness
(`[-1, 1]`) and parameter smoothness (`ρ = 2`) such that
`rpcApproxBias 1 1 1 P_XY Θ F ≥ 7 / 150 > 0`, and for `δ = 1 / 2` and every constant `C > 0`,
both `|J_{RPC} - Ĵ^{m,n}_{RPC}|` and `inf_{θ ∈ Θ} |J_{RPC} - Ĵ^{m,n}_{RPC,θ}|` fail to be
bounded by `C * √((d + log(1 / δ)) / min n m)` with probability `≥ 1 - δ` for all sufficiently
large `n, m`. -/
theorem exists_compact_sigmoid_family_not_vanishing_error :
    ∃ (P_XY : Measure (Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1))
      (_ : IsProbabilityMeasure P_XY),
      NullSingletonClass P_XY ∧
      NullSingletonClass (marginalProd P_XY) ∧
      P_XY ≪ marginalProd P_XY ∧
      marginalProd P_XY ≪ P_XY ∧
      ∃ (Θ : Set (Fin (rpcSigmoidParamDim 1 1 1) → ℝ))
        (F : (Fin (rpcSigmoidParamDim 1 1 1) → ℝ) →
          Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 → ℝ),
        Θ = rpcSigmoidBox 1 1 1 (1 / 100) (-1) 1 ∧
        (∀ θ z, F θ z =
          rpcSigmoidEval θ (WithLp.toLp 2 (fun _ ↦ z.1.1), WithLp.toLp 2 (fun _ ↦ z.2.1))) ∧
        IsCompact Θ ∧
        Θ.Nontrivial ∧
        (∃ θ₁ ∈ Θ, ∃ θ₂ ∈ Θ, F θ₁ ≠ F θ₂) ∧
        (∃ θ₀ ∈ Θ, Θ ⊆ Metric.closedBall θ₀ (1 / 100)) ∧
        IsBoundedCriticFamily Θ F (-1) 1 ∧
        IsSmoothCriticFamily Θ F 2 ∧
        7 / 150 ≤ rpcApproxBias 1 1 1 P_XY Θ F ∧
        ∀ C > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ ⦃n m : ℕ⦄, N₀ ≤ n → N₀ ≤ m →
          (rpcSampleMeasure n m P_XY).real
            {s | |jRPC 1 1 1 P_XY - jRPCEmpirical 1 1 1 Θ F s.1 s.2| ≤
              C * √(((rpcSigmoidParamDim 1 1 1 : ℝ) + Real.log (1 / (1 / 2 : ℝ))) /
                (min n m : ℝ))} < 1 - (1 / 2 : ℝ) ∧
          (rpcSampleMeasure n m P_XY).real
            {s | ∃ θ ∈ Θ, |jRPC 1 1 1 P_XY - rpcEmpiricalScore 1 1 1 s.1 s.2 (F θ)| ≤
              C * √(((rpcSigmoidParamDim 1 1 1 : ℝ) + Real.log (1 / (1 / 2 : ℝ))) /
                (min n m : ℝ))} < 1 - (1 / 2 : ℝ) := by
  have hθ₀ : constHiddenSigmoidParam 0 ∈ rpcSigmoidBox 1 1 1 (1 / 100) (-1) 1 :=
    constHiddenSigmoidParam_mem (by norm_num)
  have hθ₁ : constHiddenSigmoidParam (1 / 100) ∈ rpcSigmoidBox 1 1 1 (1 / 100) (-1) 1 :=
    constHiddenSigmoidParam_mem (by norm_num)
  have hΘ_ne : (rpcSigmoidBox 1 1 1 (1 / 100) (-1) 1).Nonempty := ⟨constHiddenSigmoidParam 0, hθ₀⟩
  refine ⟨corrQuadMeas, inferInstance, nullSingletonClass_corrQuadMeas,
    nullSingletonClass_marginalProd_corrQuadMeas,
    corrQuadMeas_ac_marginalProd, marginalProd_ac_corrQuadMeas,
    rpcSigmoidBox 1 1 1 (1 / 100) (-1) 1, smallSigmoidCritic, rfl, fun _ _ ↦ rfl,
    isCompact_rpcSigmoidBox 1 1 1 (1 / 100) (-1) 1, ?_, ?_, ?_,
    isBoundedCriticFamily_smallSigmoidBox, isSmoothCriticFamily_smallSigmoidBox, ?_, ?_⟩
  · refine ⟨constHiddenSigmoidParam 0, hθ₀, constHiddenSigmoidParam (1 / 100), hθ₁, fun heq ↦ ?_⟩
    have h0 := congr_fun heq (Fin.castAdd 2 (0 : Fin 5))
    simp only [constHiddenSigmoidParam, Fin.addCases_left] at h0
    norm_num at h0
  · refine ⟨constHiddenSigmoidParam 0, hθ₀, constHiddenSigmoidParam (1 / 100), hθ₁, fun heq ↦ ?_⟩
    let z₀ : SymUnitInterval × SymUnitInterval := (⟨0, by norm_num⟩, ⟨0, by norm_num⟩)
    have hz₀ := congr_fun heq z₀
    obtain ⟨hhid₀, hsOut₀, hbOut₀⟩ := mem_rpcSigmoidBox_one_iff hθ₀
    obtain ⟨_hhid₁, hsOut₁, hbOut₁⟩ := mem_rpcSigmoidBox_one_iff hθ₁
    have hv₀ : smallSigmoidCritic (constHiddenSigmoidParam 0) z₀ = 0 := by
      rw [smallSigmoidCritic, rpcSigmoidEval_eq]
      change constHiddenSigmoidParam 0 (Fin.natAdd 5 0) * Real.sigmoid
        ((∑ k : Fin 1,
          constHiddenSigmoidParam 0 (Fin.castAdd 2 (Fin.castAdd 1 (Fin.natAdd 3 k))) *
          Real.sigmoid ((∑ j : Fin 2, constHiddenSigmoidParam 0 (Fin.castAdd 2 (Fin.castAdd 1
            (Fin.castAdd 1 (Fin.castAdd 1 (finProdFinEquiv (k, j)))))) *
              (concatEuclid (embedSymPair z₀)).ofLp j) +
            constHiddenSigmoidParam 0 (Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd 1
              (Fin.natAdd 2 k)))))) +
          constHiddenSigmoidParam 0 (Fin.castAdd 2 (Fin.natAdd 4 (0 : Fin 1)))) +
        constHiddenSigmoidParam 0 (Fin.natAdd 5 1) = 0
      rw [hsOut₀, hbOut₀, Fin.sum_univ_one]
      simp only [constHiddenSigmoidParam, Fin.addCases_left,
        zero_mul, zero_add, Real.sigmoid_zero]
      norm_num
    have hv₁ : 0 < smallSigmoidCritic (constHiddenSigmoidParam (1 / 100)) z₀ := by
      rw [smallSigmoidCritic, rpcSigmoidEval_eq]
      change 0 < constHiddenSigmoidParam (1 / 100) (Fin.natAdd 5 0) * Real.sigmoid
        ((∑ k : Fin 1,
          constHiddenSigmoidParam (1 / 100) (Fin.castAdd 2 (Fin.castAdd 1 (Fin.natAdd 3 k))) *
          Real.sigmoid ((∑ j : Fin 2,
            constHiddenSigmoidParam (1 / 100) (Fin.castAdd 2 (Fin.castAdd 1
              (Fin.castAdd 1 (Fin.castAdd 1 (finProdFinEquiv (k, j)))))) *
              (concatEuclid (embedSymPair z₀)).ofLp j) +
            constHiddenSigmoidParam (1 / 100) (Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd 1
              (Fin.natAdd 2 k)))))) +
          constHiddenSigmoidParam (1 / 100) (Fin.castAdd 2 (Fin.natAdd 4 (0 : Fin 1)))) +
        constHiddenSigmoidParam (1 / 100) (Fin.natAdd 5 1)
      rw [hsOut₁, hbOut₁, Fin.sum_univ_one]
      simp only [constHiddenSigmoidParam, Fin.addCases_left]
      set arg := (1 / 100 : ℝ) * Real.sigmoid
          ((∑ j : Fin 2, (1 / 100 : ℝ) * (concatEuclid (embedSymPair z₀)).ofLp j) + 1 / 100) +
          1 / 100
      have harg_pos : 0 < arg := by
        have hs := Real.sigmoid_pos
          ((∑ j : Fin 2, (1 / 100 : ℝ) * (concatEuclid (embedSymPair z₀)).ofLp j) + 1 / 100)
        positivity
      have hsig_gt : (1 / 2 : ℝ) < Real.sigmoid arg := by
        rw [show (1 / 2 : ℝ) = Real.sigmoid 0 by rw [Real.sigmoid_zero]; norm_num]
        exact Real.sigmoid_lt harg_pos
      linarith
    linarith
  · refine ⟨constHiddenSigmoidParam 0, hθ₀, fun θ hθ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 100)]
    obtain ⟨hhid, hsOut, hbOut⟩ := mem_rpcSigmoidBox_one_iff hθ
    obtain ⟨_, hsOut₀, hbOut₀⟩ := mem_rpcSigmoidBox_one_iff hθ₀
    intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa only [constHiddenSigmoidParam, Fin.addCases_left, Real.dist_eq, sub_zero] using hhid i
    · fin_cases j
      · change dist (θ (Fin.natAdd 5 0)) (constHiddenSigmoidParam 0 (Fin.natAdd 5 0)) ≤ 1 / 100
        rw [hsOut, hsOut₀, dist_self]; norm_num
      · change dist (θ (Fin.natAdd 5 1)) (constHiddenSigmoidParam 0 (Fin.natAdd 5 1)) ≤ 1 / 100
        rw [hbOut, hbOut₀, dist_self]; norm_num
  · rw [rpcApproxBias_def]
    refine le_csInf (hΘ_ne.image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    obtain ⟨hmθ, _⟩ := (isBoundedCriticFamily_iff.mp isBoundedCriticFamily_smallSigmoidBox) θ hθ
    have hpt := abs_smallSigmoidCritic_le_hundredth hθ
    have hi_pos : Integrable (smallSigmoidCritic θ) corrQuadMeas :=
      Integrable.of_mem_Icc (-1 / 100) (1 / 100) hmθ.aemeasurable
        (ae_of_all _ fun z ↦ by
          have hb := abs_le.mp (hpt z)
          exact ⟨by linarith, by linarith⟩)
    have hi_neg : Integrable (smallSigmoidCritic θ) (marginalProd corrQuadMeas) :=
      Integrable.of_mem_Icc (-1 / 100) (1 / 100) hmθ.aemeasurable
        (ae_of_all _ fun z ↦ by
          have hb := abs_le.mp (hpt z)
          exact ⟨by linarith, by linarith⟩)
    have hint1 : (∫ z, smallSigmoidCritic θ z ∂corrQuadMeas) ≤ 1 / 100 := by
      simpa using integral_mono hi_pos (integrable_const (1 / 100 : ℝ))
        fun z ↦ (abs_le.mp (hpt z)).2
    have hint2 : -(1 / 100 : ℝ) ≤ ∫ z, smallSigmoidCritic θ z ∂marginalProd corrQuadMeas := by
      simpa using integral_mono (integrable_const (-(1 / 100 : ℝ))) hi_neg
        fun z ↦ (abs_le.mp (hpt z)).1
    have hsq1 : 0 ≤ ∫ z, smallSigmoidCritic θ z ^ 2 ∂corrQuadMeas :=
      integral_nonneg fun z ↦ sq_nonneg _
    have hsq2 : 0 ≤ ∫ z, smallSigmoidCritic θ z ^ 2 ∂marginalProd corrQuadMeas :=
      integral_nonneg fun z ↦ sq_nonneg _
    have hpop_le : rpcPopulationScore 1 1 1 corrQuadMeas (smallSigmoidCritic θ) ≤ 1 / 50 := by
      rw [rpcPopulationScore_def]
      linarith
    have hjRPC_ge := one_fifteenth_le_jRPC_corrQuadMeas
    have hneg_diff : rpcPopulationScore 1 1 1 corrQuadMeas (smallSigmoidCritic θ) -
        jRPC 1 1 1 corrQuadMeas ≤ -(7 / 150 : ℝ) := by linarith
    exact (le_neg_of_le_neg hneg_diff).trans (neg_le_abs _)
  · intro C hC
    set K := (rpcSigmoidParamDim 1 1 1 : ℝ) + Real.log (1 / (1 / 2 : ℝ))
    have hK_pos : 0 < K := by
      have hlog_pos : 0 < Real.log (1 / (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
      have hd_pos : (0 : ℝ) < (rpcSigmoidParamDim 1 1 1 : ℝ) :=
        Nat.cast_pos.mpr (by simp)
      positivity
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((150 * C / 7) ^ 2 * K)
    refine ⟨max 1 N₁, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {n m} hn hm ↦ ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hn
    have hm_pos : 0 < m := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hm
    have hmin_ge_N₁ : N₁ ≤ min n m :=
      le_min ((le_max_right 1 N₁).trans hn) ((le_max_right 1 N₁).trans hm)
    have hmin_gt : (150 * C / 7) ^ 2 * K < (min n m : ℝ) :=
      hN₁.trans_le (by exact_mod_cast hmin_ge_N₁)
    have hmin_pos : (0 : ℝ) < (min n m : ℝ) := by exact_mod_cast lt_min hn_pos hm_pos
    have hrad_lt : C * √(K / (min n m : ℝ)) < 7 / 150 := by
      have hdiv_lt : K / (min n m : ℝ) < (7 / (150 * C)) ^ 2 := by
        rw [div_lt_iff₀ hmin_pos]
        have hinv : (7 / (150 * C)) ^ 2 * ((150 * C / 7) ^ 2 * K) = K := by
          field_simp [hC.ne']
        nlinarith [mul_lt_mul_of_pos_left hmin_gt (show 0 < (7 / (150 * C)) ^ 2 by positivity)]
      have hsq_lt : √(K / (min n m : ℝ)) < 7 / (150 * C) :=
        (Real.sqrt_lt_sqrt (by positivity) hdiv_lt).trans_eq
          (Real.sqrt_sq (by positivity : 0 ≤ 7 / (150 * C)))
      calc C * √(K / (min n m : ℝ))
        _ < C * (7 / (150 * C)) := mul_lt_mul_of_pos_left hsq_lt hC
        _ = 7 / 150 := by field_simp [hC.ne']
    have hemp_le_fifty : ∀ (s : (Fin n → SymUnitInterval × SymUnitInterval) ×
        (Fin m → SymUnitInterval × SymUnitInterval))
        {θ : Fin (rpcSigmoidParamDim 1 1 1) → ℝ},
        θ ∈ rpcSigmoidBox 1 1 1 (1 / 100) (-1) 1 →
        rpcEmpiricalScore 1 1 1 s.1 s.2 (smallSigmoidCritic θ) ≤ 1 / 50 := by
      intro s θ hθ
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have hp1 : (n : ℝ)⁻¹ * (∑ i : Fin n, smallSigmoidCritic θ (s.1 i)) ≤ 1 / 100 := by
        rw [inv_mul_le_iff₀ hnR]
        refine (Finset.sum_le_sum fun i _ ↦
          (abs_le.mp (abs_smallSigmoidCritic_le_hundredth hθ (s.1 i))).2).trans_eq ?_
        simp
      have hm1 : -(1 / 100 : ℝ) ≤
          (m : ℝ)⁻¹ * (∑ j : Fin m, (1 : ℝ) * smallSigmoidCritic θ (s.2 j)) := by
        rw [le_inv_mul_iff₀ hmR]
        have hsum_lo : ∑ _j : Fin m, -(1 / 100 : ℝ) ≤
            ∑ j : Fin m, (1 : ℝ) * smallSigmoidCritic θ (s.2 j) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hb := (abs_le.mp (abs_smallSigmoidCritic_le_hundredth hθ (s.2 j))).1
            linarith
        exact (le_of_eq (by simp)).trans hsum_lo
      have hp2 : 0 ≤
          (n : ℝ)⁻¹ * (∑ i : Fin n, ((1 : ℝ) / 2) * smallSigmoidCritic θ (s.1 i) ^ 2) :=
        mul_nonneg (inv_nonneg.mpr hnR.le) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      have hm2 : 0 ≤
          (m : ℝ)⁻¹ * (∑ j : Fin m, ((1 : ℝ) / 2) * smallSigmoidCritic θ (s.2 j) ^ 2) :=
        mul_nonneg (inv_nonneg.mpr hmR.le) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      rw [rpcEmpiricalScore_def]
      linarith
    have hjRPC_ge := one_fifteenth_le_jRPC_corrQuadMeas
    have hempty1 : {s : (Fin n → SymUnitInterval × SymUnitInterval) ×
        (Fin m → SymUnitInterval × SymUnitInterval) |
        |jRPC 1 1 1 corrQuadMeas -
          jRPCEmpirical 1 1 1 (rpcSigmoidBox 1 1 1 (1 / 100) (-1) 1) smallSigmoidCritic s.1 s.2| ≤
          C * √(K / (min n m : ℝ))} = ∅ := by
      ext s
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hs
      change |jRPC 1 1 1 corrQuadMeas -
        jRPCEmpirical 1 1 1 (rpcSigmoidBox 1 1 1 (1 / 100) (-1) 1) smallSigmoidCritic s.1 s.2| ≤
        C * √(K / (min n m : ℝ)) at hs
      have hsup_le : jRPCEmpirical 1 1 1 (rpcSigmoidBox 1 1 1 (1 / 100) (-1) 1)
          smallSigmoidCritic s.1 s.2 ≤ 1 / 50 := by
        rw [jRPCEmpirical_def]
        refine csSup_le (hΘ_ne.image _) ?_
        rintro _ ⟨θ, hθ, rfl⟩
        exact hemp_le_fifty s hθ
      linarith [(abs_le.mp hs).2]
    have hempty2 : {s : (Fin n → SymUnitInterval × SymUnitInterval) ×
        (Fin m → SymUnitInterval × SymUnitInterval) |
        ∃ θ ∈ rpcSigmoidBox 1 1 1 (1 / 100) (-1) 1,
          |jRPC 1 1 1 corrQuadMeas -
            rpcEmpiricalScore 1 1 1 s.1 s.2 (smallSigmoidCritic θ)| ≤
            C * √(K / (min n m : ℝ))} = ∅ := by
      ext s
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨θ, hθ, hs⟩
      have hθ_le := hemp_le_fifty s hθ
      linarith [(abs_le.mp hs).2]
    rw [hempty1, hempty2, measureReal_empty]
    exact ⟨by norm_num, by norm_num⟩

end SigmoidApproximationBiasCounterexample

end Papers.arxiv_2103_11275
