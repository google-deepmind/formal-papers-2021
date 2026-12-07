module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viswanathan Ramachandran, Gabriele Liga,
   Astrid Barreiro, Alex Alvarado, "Capacity Region Bounds for the K user Dispersive Nonlinear
   Optical WDM Channel with Peak Power Constraints", arXiv:2110.09405 (v3),
   https://arxiv.org/abs/2110.09405. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Papers.arxiv_2110_09405.ChannelModel

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multi-User Channel Codes and Block Error Probability for the WDM Interference Channel

Formalization of the multi-user channel coding setup in Section II-B (`\label{sec:prelims}`,
Eq. (11) `\label{eq:errorprob}`, Remark 1) of Ramachandran, Liga, Barreiro, and Alvarado
(`arXiv:2110.09405v3`), in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2110_09405.WDMCode`:
  Peak-power-constrained `(n, M_1, ..., M_K)` code with independent encoders `E_k` and
  non-cooperating measurable decoders `D_k`.
- `Papers.arxiv_2110_09405.msgCount`,
  `Papers.arxiv_2110_09405.one_le_msgCount`,
  `Papers.arxiv_2110_09405.le_logb_msgCount_div`:
  Message cardinality `⌈2 ^ (n * R)⌉` and rate lower bound.
- `Papers.arxiv_2110_09405.uniformMsgMeasure`,
  `Papers.arxiv_2110_09405.iIndepFun_uniformMsgMeasure`,
  `Papers.arxiv_2110_09405.uniformMsgMeasure_map_eval`,
  `Papers.arxiv_2110_09405.uniformMsgMeasure_singleton`,
  `Papers.arxiv_2110_09405.uniformMsgMeasure_eval_eq`:
  Independent uniform prior over `(M_1, ..., M_K)`.
- `Papers.arxiv_2110_09405.wdmChannelKernelBlock`,
  `Papers.arxiv_2110_09405.wdmJointMeasure`,
  `Papers.arxiv_2110_09405.wdmCodeErrorProb`,
  `Papers.arxiv_2110_09405.wdmCodeErrorProb_eq_avg`,
  `Papers.arxiv_2110_09405.userErrorProb_le_wdmCodeErrorProb`,
  `Papers.arxiv_2110_09405.wdmCodeErrorProb_le_sum_userErrorProb`:
  Block channel Markov kernel, joint message-output law, average block error probability,
  single-user error inequality, and union bound.

## Source correspondence

From `arxiv.tex` (`arXiv:2110.09405v3`, Section II-B):
- Eq. (11), Remark 1 (no decoder cooperation):
  `WDMCode`, `uniformMsgMeasure`, `wdmChannelKernelBlock`, `wdmJointMeasure`,
  `wdmCodeErrorProb`, `wdmCodeErrorProb_eq_avg`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2110_09405

/-! ### Multi-user codes and joint operational probability space -/

section CodeAndErrorProb

/-- A peak-power-constrained `(n, M_1, ..., M_K)` channel code for the `K`-user WDM channel,
consisting of per-user encoders satisfying the peak power constraints and non-cooperating measurable
per-user decoders. -/
@[ext]
structure WDMCode (params : WDMChannelParams) (n : ℕ) (M : Fin params.numUsers → ℕ) where
  /-- Per-user encoder mapping each message `m ∈ Fin (M k)` to a length-`n` complex codeword. -/
  encoder : ∀ k : Fin params.numUsers, Fin (M k) → (Fin n → ℂ)
  /-- Every codeword satisfies user `k`'s per-symbol peak power constraint. -/
  peakPower_spec : ∀ k : Fin params.numUsers, ∀ m : Fin (M k),
    SatisfiesPeakPower (params.peakPower k) (encoder k m)
  /-- Per-user decoder mapping received length-`n` complex blocks to estimated messages. -/
  decoder : ∀ k : Fin params.numUsers, (Fin n → ℂ) → Fin (M k)
  /-- Measurability of each per-user decoder. -/
  measurable_decoder : ∀ k : Fin params.numUsers, Measurable (decoder k)

/-- Integer message alphabet size `⌈2 ^ (n * R)⌉` for blocklength `n` and rate `R`. -/
def msgCount (n : ℕ) (R : ℝ) : ℕ :=
  Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))

/-- Definitional unfolding of `msgCount`. -/
theorem msgCount_def (n : ℕ) (R : ℝ) :
    msgCount n R = Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) := by rfl

/-- `msgCount n R` is always at least `1`. -/
theorem one_le_msgCount (n : ℕ) (R : ℝ) : 1 ≤ msgCount n R :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)

/-- For `1 ≤ n`, the rate `(logb 2 (msgCount n R)) / n` is at least `R`. -/
theorem le_logb_msgCount_div {n : ℕ} (hn : 1 ≤ n) (R : ℝ) :
    R ≤ Real.logb 2 (msgCount n R) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_pos : (0 : ℝ) < (msgCount n R : ℝ) := Nat.cast_pos.mpr (one_le_msgCount n R)
  rw [le_div_iff₀ hn_pos, mul_comm R (n : ℝ)]
  exact (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hM_pos).mpr
    (Nat.le_ceil ((2 : ℝ) ^ ((n : ℝ) * R)))

private lemma measurableSet_pi_singleton {K : ℕ} {M : Fin K → ℕ}
    (m₀ : ∀ k : Fin K, Fin (M k)) :
    MeasurableSet ({m₀} : Set (∀ k : Fin K, Fin (M k))) := by
  rw [← Set.univ_pi_singleton]
  exact MeasurableSet.univ_pi fun k ↦ measurableSet_singleton (m₀ k)

private lemma measurable_of_pi_fin {K : ℕ} {M : Fin K → ℕ} {β : Type*} [MeasurableSpace β]
    (f : (∀ k : Fin K, Fin (M k)) → β) : Measurable f := by
  classical
  intro s _
  have hpre : f ⁻¹' s =
      ⋃ m₀ ∈ (Finset.univ.filter fun m₀ : ∀ k : Fin K, Fin (M k) ↦ f m₀ ∈ s), {m₀} := by
    ext m; simp
  rw [hpre]
  exact Finset.measurableSet_biUnion _ fun m₀ _ ↦ measurableSet_pi_singleton m₀

private lemma isProbabilityMeasure_uniformOfFinset_univ (m : ℕ) [NeZero m] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin m))) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr (NeZero.ne m)) (ENNReal.natCast_ne_top m)

/-- Independent uniform probability distribution over the multi-user message tuple
`(M_1, ..., M_K) ∈ ∏ k, Fin (M k)`. -/
def uniformMsgMeasure {K : ℕ} (M : Fin K → ℕ) :
    Measure (∀ k : Fin K, Fin (M k)) :=
  Measure.pi fun k ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin (M k)))

/-- Definitional unfolding of `uniformMsgMeasure`. -/
theorem uniformMsgMeasure_def {K : ℕ} (M : Fin K → ℕ) :
    uniformMsgMeasure M =
      Measure.pi fun k ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin (M k))) := by rfl

instance instIsProbabilityMeasureUniformMsgMeasure {K : ℕ} (M : Fin K → ℕ) [∀ k, NeZero (M k)] :
    IsProbabilityMeasure (uniformMsgMeasure M) := by
  rw [uniformMsgMeasure_def]
  let _ : ∀ k : Fin K,
      IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin (M k)))) :=
    fun k ↦ isProbabilityMeasure_uniformOfFinset_univ (M k)
  infer_instance

/-- Coordinate message projections are mutually independent under `uniformMsgMeasure M`. -/
theorem iIndepFun_uniformMsgMeasure {K : ℕ} (M : Fin K → ℕ) [∀ k, NeZero (M k)] :
    ProbabilityTheory.iIndepFun (fun k (m : ∀ j : Fin K, Fin (M j)) ↦ m k)
      (uniformMsgMeasure M) := by
  rw [uniformMsgMeasure_def]
  let _ : ∀ k : Fin K,
      IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin (M k)))) :=
    fun k ↦ isProbabilityMeasure_uniformOfFinset_univ (M k)
  exact ProbabilityTheory.iIndepFun_pi fun k ↦ measurable_id.aemeasurable

/-- Each coordinate marginal of `uniformMsgMeasure M` is the uniform distribution on `Fin (M k)`.
-/
theorem uniformMsgMeasure_map_eval {K : ℕ} (M : Fin K → ℕ) [∀ k, NeZero (M k)] (k : Fin K) :
    (uniformMsgMeasure M).map (fun m ↦ m k) =
      Measure.uniformOfFinset (Finset.univ : Finset (Fin (M k))) := by
  rw [uniformMsgMeasure_def]
  let _ : ∀ j : Fin K,
      IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin (M j)))) :=
    fun j ↦ isProbabilityMeasure_uniformOfFinset_univ (M j)
  exact (MeasureTheory.measurePreserving_eval
    (fun j : Fin K ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin (M j)))) k).map_eq

/-- Every message tuple `m` has probability `(∏ k, M k)⁻¹` under `uniformMsgMeasure M`. -/
theorem uniformMsgMeasure_singleton {K : ℕ} (M : Fin K → ℕ) [∀ k, NeZero (M k)]
    (m : ∀ k : Fin K, Fin (M k)) :
    uniformMsgMeasure M {m} = (∏ k : Fin K, (M k : ENNReal))⁻¹ := by
  let _ : ∀ k : Fin K,
      IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin (M k)))) :=
    fun k ↦ isProbabilityMeasure_uniformOfFinset_univ (M k)
  rw [uniformMsgMeasure_def, ← Set.univ_pi_singleton, Measure.pi_pi]
  have hcoord : ∀ k : Fin K,
      Measure.uniformOfFinset (Finset.univ : Finset (Fin (M k))) {m k} = (M k : ENNReal)⁻¹ :=
    fun k ↦ by rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ (m k)),
      Finset.card_univ, Fintype.card_fin]
  simp_rw [hcoord]
  refine Finset.induction_on (Finset.univ : Finset (Fin K)) (by simp) fun a s ha ih ↦ ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, ENNReal.mul_inv]
  · left; exact Nat.cast_ne_zero.mpr (NeZero.ne (M a))
  · left; exact ENNReal.natCast_ne_top (M a)

/-- For each user `k` and message value `a`, the event `m k = a` has measure `(M k)⁻¹`. -/
theorem uniformMsgMeasure_eval_eq {K : ℕ} (M : Fin K → ℕ) [∀ k, NeZero (M k)]
    (k : Fin K) (a : Fin (M k)) :
    uniformMsgMeasure M {m | m k = a} = (M k : ENNReal)⁻¹ := by
  change uniformMsgMeasure M ((fun m : ∀ j : Fin K, Fin (M j) ↦ m k) ⁻¹' {a}) = _
  rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton a),
    uniformMsgMeasure_map_eval M k,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin]

/-- Real-valued coordinate marginal probability
`(uniformMsgMeasure M).real {m | m k = a} = (M k)⁻¹`. -/
theorem uniformMsgMeasure_real_eval_eq {K : ℕ} (M : Fin K → ℕ) [∀ k, NeZero (M k)]
    (k : Fin K) (a : Fin (M k)) :
    (uniformMsgMeasure M).real {m | m k = a} = (M k : ℝ)⁻¹ := by
  rw [measureReal_def, uniformMsgMeasure_eval_eq, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Multi-user block channel Markov kernel mapping message tuples `m` to `wdmBlockOutputMeasure`.
-/
def wdmChannelKernelBlock (params : WDMChannelParams) {n : ℕ} {M : Fin params.numUsers → ℕ}
    (C : WDMCode params n M) :
    ProbabilityTheory.Kernel (∀ k, Fin (M k)) (Fin params.numUsers → Fin n → ℂ) where
  toFun m := wdmBlockOutputMeasure params (fun k ↦ C.encoder k (m k))
  measurable' := by
    classical
    intro s _
    have hpre :
        (fun m : ∀ k, Fin (M k) ↦ wdmBlockOutputMeasure params (fun k ↦ C.encoder k (m k))) ⁻¹' s =
          ⋃ m₀ ∈ (Finset.univ.filter fun m₀ : ∀ k, Fin (M k) ↦
            wdmBlockOutputMeasure params (fun k ↦ C.encoder k (m₀ k)) ∈ s), {m₀} := by
      ext m; simp
    rw [hpre]
    exact Finset.measurableSet_biUnion _ fun m₀ _ ↦ measurableSet_pi_singleton m₀

/-- Evaluation of `wdmChannelKernelBlock` on a message tuple `m`. -/
@[simp, grind =]
theorem wdmChannelKernelBlock_apply (params : WDMChannelParams) {n : ℕ}
    {M : Fin params.numUsers → ℕ} (C : WDMCode params n M) (m : ∀ k, Fin (M k)) :
    wdmChannelKernelBlock params C m =
      wdmBlockOutputMeasure params (fun k ↦ C.encoder k (m k)) := by rfl

instance instIsMarkovKernelWdmChannelKernelBlock (params : WDMChannelParams) {n : ℕ}
    {M : Fin params.numUsers → ℕ} (C : WDMCode params n M) :
    ProbabilityTheory.IsMarkovKernel (wdmChannelKernelBlock params C) :=
  ⟨fun m ↦ by rw [wdmChannelKernelBlock_apply]; infer_instance⟩

/-- Joint operational probability measure on message tuples and received channel output blocks for
a code `C`. -/
def wdmJointMeasure (params : WDMChannelParams) {n : ℕ} {M : Fin params.numUsers → ℕ}
    (C : WDMCode params n M) :
    Measure ((∀ k, Fin (M k)) × (Fin params.numUsers → Fin n → ℂ)) :=
  (uniformMsgMeasure M) ⊗ₘ (wdmChannelKernelBlock params C)

/-- Definitional unfolding of `wdmJointMeasure`. -/
theorem wdmJointMeasure_def (params : WDMChannelParams) {n : ℕ} {M : Fin params.numUsers → ℕ}
    (C : WDMCode params n M) :
    wdmJointMeasure params C = (uniformMsgMeasure M) ⊗ₘ (wdmChannelKernelBlock params C) := by rfl

instance instIsProbabilityMeasureWdmJointMeasure (params : WDMChannelParams) {n : ℕ}
    {M : Fin params.numUsers → ℕ} [∀ k, NeZero (M k)] (C : WDMCode params n M) :
    IsProbabilityMeasure (wdmJointMeasure params C) := by
  rw [wdmJointMeasure_def]
  infer_instance

/-- Finite-sum expansion of `wdmJointMeasure` on measurable product events. -/
theorem wdmJointMeasure_apply (params : WDMChannelParams) {n : ℕ} {M : Fin params.numUsers → ℕ}
    [∀ k, NeZero (M k)] (C : WDMCode params n M)
    {E : Set ((∀ k, Fin (M k)) × (Fin params.numUsers → Fin n → ℂ))} (hE : MeasurableSet E) :
    wdmJointMeasure params C E =
      (∑ m : ∀ k, Fin (M k),
        wdmBlockOutputMeasure params (fun k ↦ C.encoder k (m k)) (Prod.mk m ⁻¹' E)) *
        (∏ k : Fin params.numUsers, (M k : ENNReal))⁻¹ := by
  rw [wdmJointMeasure_def, Measure.compProd_apply hE]
  have hmeas : Measurable
      (fun m : ∀ k, Fin (M k) ↦ wdmChannelKernelBlock params C m (Prod.mk m ⁻¹' E)) :=
    measurable_of_pi_fin _
  have huniv : (Set.univ : Set (∀ k, Fin (M k))) =
      ⋃ m ∈ (Finset.univ : Finset (∀ k, Fin (M k))), {m} := by ext m; simp
  calc (∫⁻ m, wdmChannelKernelBlock params C m (Prod.mk m ⁻¹' E) ∂(uniformMsgMeasure M))
      = ∫⁻ m in Set.univ,
          wdmChannelKernelBlock params C m (Prod.mk m ⁻¹' E) ∂(uniformMsgMeasure M) := by
        rw [setLIntegral_univ]
    _ = ∑ m ∈ (Finset.univ : Finset (∀ k, Fin (M k))),
          ∫⁻ x in ({m} : Set (∀ k, Fin (M k))),
            wdmChannelKernelBlock params C x (Prod.mk x ⁻¹' E) ∂(uniformMsgMeasure M) := by
        rw [huniv, lintegral_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab)
          fun m _ ↦ measurableSet_pi_singleton m]
    _ = (∑ m : ∀ k, Fin (M k),
          wdmBlockOutputMeasure params (fun k ↦ C.encoder k (m k)) (Prod.mk m ⁻¹' E)) *
          (∏ k : Fin params.numUsers, (M k : ENNReal))⁻¹ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac' _ hmeas,
          uniformMsgMeasure_singleton, wdmChannelKernelBlock_apply, smul_eq_mul, mul_comm]

/-- Real-valued average expansion of `wdmJointMeasure` across all equally likely message tuples.
-/
theorem wdmJointMeasure_real_eq_avg (params : WDMChannelParams) {n : ℕ}
    {M : Fin params.numUsers → ℕ} [∀ k, NeZero (M k)] (C : WDMCode params n M)
    {E : Set ((∀ k, Fin (M k)) × (Fin params.numUsers → Fin n → ℂ))} (hE : MeasurableSet E) :
    (wdmJointMeasure params C).real E =
      (∑ m : ∀ k, Fin (M k),
        (wdmBlockOutputMeasure params (fun k ↦ C.encoder k (m k))).real (Prod.mk m ⁻¹' E)) /
        ∏ k : Fin params.numUsers, (M k : ℝ) := by
  rw [measureReal_def, wdmJointMeasure_apply params C hE, ENNReal.toReal_mul,
    ENNReal.toReal_sum (fun m _ ↦ measure_ne_top _ _), ENNReal.toReal_inv,
    ENNReal.toReal_prod, div_eq_mul_inv]
  simp_rw [measureReal_def, ENNReal.toReal_natCast]

/-- Measurability of user `k`'s decoding error event in the joint message-output space. -/
theorem measurableSet_userErrorEvent (params : WDMChannelParams) {n : ℕ}
    {M : Fin params.numUsers → ℕ} (C : WDMCode params n M) (k : Fin params.numUsers) :
    MeasurableSet {ω : (∀ j, Fin (M j)) × (Fin params.numUsers → Fin n → ℂ) |
      C.decoder k (ω.2 k) ≠ ω.1 k} := by
  have heq : {ω : (∀ j, Fin (M j)) × (Fin params.numUsers → Fin n → ℂ) |
      C.decoder k (ω.2 k) ≠ ω.1 k} =
      ⋃ a : Fin (M k),
        ((fun ω ↦ C.decoder k (ω.2 k)) ⁻¹' {a}) ∩ ((fun ω ↦ ω.1 k) ⁻¹' ({a}ᶜ)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_compl_iff]
    exact ⟨fun h ↦ ⟨C.decoder k (ω.2 k), rfl, h.symm⟩, fun ⟨a, ha₁, ha₂⟩ h ↦ ha₂ (ha₁ ▸ h.symm)⟩
  rw [heq]
  exact MeasurableSet.iUnion fun a ↦ MeasurableSet.inter
    (((C.measurable_decoder k).comp ((measurable_pi_apply k).comp measurable_snd))
      (measurableSet_singleton a))
    (((measurable_pi_apply k).comp measurable_fst) (measurableSet_singleton a).compl)

/-- Measurability of the joint multi-user block decoding error event. -/
theorem measurableSet_codeErrorEvent (params : WDMChannelParams) {n : ℕ}
    {M : Fin params.numUsers → ℕ} (C : WDMCode params n M) :
    MeasurableSet {ω : (∀ j, Fin (M j)) × (Fin params.numUsers → Fin n → ℂ) |
      ∃ k, C.decoder k (ω.2 k) ≠ ω.1 k} := by
  rw [show {ω : (∀ j, Fin (M j)) × (Fin params.numUsers → Fin n → ℂ) |
      ∃ k, C.decoder k (ω.2 k) ≠ ω.1 k} =
      ⋃ k : Fin params.numUsers, {ω | C.decoder k (ω.2 k) ≠ ω.1 k} by ext ω; simp]
  exact MeasurableSet.iUnion fun k ↦ measurableSet_userErrorEvent params C k

/-- Average block decoding error probability `P_e = Pr{(D_1(Y_1^n), ..., D_K(Y_K^n)) ≠ (M_1, ...,
M_K)}` of a multi-user code `C` (defaulting to `1` if any message alphabet is empty). -/
def wdmCodeErrorProb (params : WDMChannelParams) {n : ℕ} {M : Fin params.numUsers → ℕ}
    (C : WDMCode params n M) : ℝ :=
  if hM : ∀ k, 1 ≤ M k then
    have : ∀ k, NeZero (M k) := fun k ↦ ⟨Nat.pos_iff_ne_zero.mp (hM k)⟩
    (wdmJointMeasure params C).real {ω | ∃ k, C.decoder k (ω.2 k) ≠ ω.1 k}
  else 1

/-- Definitional unfolding of `wdmCodeErrorProb`. -/
theorem wdmCodeErrorProb_def (params : WDMChannelParams) {n : ℕ} {M : Fin params.numUsers → ℕ}
    (C : WDMCode params n M) :
    wdmCodeErrorProb params C =
      if hM : ∀ k, 1 ≤ M k then
        have : ∀ k, NeZero (M k) := fun k ↦ ⟨Nat.pos_iff_ne_zero.mp (hM k)⟩
        (wdmJointMeasure params C).real {ω | ∃ k, C.decoder k (ω.2 k) ≠ ω.1 k}
      else 1 := by rfl

/-- When every user has a nonempty message alphabet (`[∀ k, NeZero (M k)]`), `wdmCodeErrorProb`
equals the joint probability of the block error event. -/
theorem wdmCodeErrorProb_eq_of_neZero (params : WDMChannelParams) {n : ℕ}
    {M : Fin params.numUsers → ℕ} [∀ k, NeZero (M k)] (C : WDMCode params n M) :
    wdmCodeErrorProb params C =
      (wdmJointMeasure params C).real {ω | ∃ k, C.decoder k (ω.2 k) ≠ ω.1 k} := by
  have hM : ∀ k, 1 ≤ M k := fun k ↦ Nat.one_le_iff_ne_zero.mpr (NeZero.ne (M k))
  rw [wdmCodeErrorProb_def]; split_ifs; rfl

/-- Nonnegativity of `wdmCodeErrorProb`. -/
theorem wdmCodeErrorProb_nonneg (params : WDMChannelParams) {n : ℕ} {M : Fin params.numUsers → ℕ}
    (C : WDMCode params n M) :
    0 ≤ wdmCodeErrorProb params C := by
  rw [wdmCodeErrorProb_def]; split_ifs
  · exact measureReal_nonneg
  · exact zero_le_one

/-- Upper bound `wdmCodeErrorProb params C ≤ 1`. -/
theorem wdmCodeErrorProb_le_one (params : WDMChannelParams) {n : ℕ} {M : Fin params.numUsers → ℕ}
    (C : WDMCode params n M) :
    wdmCodeErrorProb params C ≤ 1 := by
  rw [wdmCodeErrorProb_def]; split_ifs with hM
  · have : ∀ k, NeZero (M k) := fun k ↦ ⟨Nat.pos_iff_ne_zero.mp (hM k)⟩
    exact measureReal_le_one
  · exact le_rfl

/-- Exact average-over-messages formula for `wdmCodeErrorProb`. -/
theorem wdmCodeErrorProb_eq_avg (params : WDMChannelParams) {n : ℕ}
    {M : Fin params.numUsers → ℕ} [∀ k, NeZero (M k)] (C : WDMCode params n M) :
    wdmCodeErrorProb params C =
      (∑ m : ∀ k, Fin (M k),
        (wdmBlockOutputMeasure params (fun k ↦ C.encoder k (m k))).real
          {y | ∃ k, C.decoder k (y k) ≠ m k}) /
        ∏ k : Fin params.numUsers, (M k : ℝ) := by
  rw [wdmCodeErrorProb_eq_of_neZero,
    wdmJointMeasure_real_eq_avg params C (measurableSet_codeErrorEvent params C)]
  rfl

/-- Each user's individual decoding error probability is bounded above by the joint block error
probability `wdmCodeErrorProb params C`. -/
theorem userErrorProb_le_wdmCodeErrorProb (params : WDMChannelParams) {n : ℕ}
    {M : Fin params.numUsers → ℕ} [∀ k, NeZero (M k)] (C : WDMCode params n M)
    (k : Fin params.numUsers) :
    (wdmJointMeasure params C).real {ω | C.decoder k (ω.2 k) ≠ ω.1 k} ≤
      wdmCodeErrorProb params C := by
  rw [wdmCodeErrorProb_eq_of_neZero]
  exact measureReal_mono (fun ω hω ↦ ⟨k, hω⟩)

/-- Union bound: `wdmCodeErrorProb params C` is bounded above by the sum of individual user error
probabilities. -/
theorem wdmCodeErrorProb_le_sum_userErrorProb (params : WDMChannelParams) {n : ℕ}
    {M : Fin params.numUsers → ℕ} [∀ k, NeZero (M k)] (C : WDMCode params n M) :
    wdmCodeErrorProb params C ≤
      ∑ k : Fin params.numUsers,
        (wdmJointMeasure params C).real {ω | C.decoder k (ω.2 k) ≠ ω.1 k} := by
  rw [wdmCodeErrorProb_eq_of_neZero]
  rw [show {ω : (∀ j, Fin (M j)) × (Fin params.numUsers → Fin n → ℂ) |
      ∃ k, C.decoder k (ω.2 k) ≠ ω.1 k} =
      ⋃ k ∈ (Finset.univ : Finset (Fin params.numUsers)),
        {ω | C.decoder k (ω.2 k) ≠ ω.1 k} by ext ω; simp]
  exact measureReal_biUnion_finset_le _ _

end CodeAndErrorProb

end Papers.arxiv_2110_09405

end
