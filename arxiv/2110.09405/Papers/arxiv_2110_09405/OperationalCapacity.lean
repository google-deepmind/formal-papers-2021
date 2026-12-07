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

public import Papers.arxiv_2110_09405.ChannelCodes

/-!
# Operational Capacity Region and Single-User Capacities

Formalization of the operational definitions in Section II-B (`\label{sec:prelims}`, Definitions 1–4
`\label{achievability}`, and Remarks 2–3) of
Ramachandran, Liga, Barreiro, and Alvarado (`arXiv:2110.09405v3`), in Lean with standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2110_09405.IsAchievableRateTuple`,
  `Papers.arxiv_2110_09405.achievableRateTuples`,
  `Papers.arxiv_2110_09405.isAchievableRateTuple_zero`,
  `Papers.arxiv_2110_09405.isAchievableRateTuple_mono`:
  Operational achievability (Definition 1) and downward monotonicity.
- `Papers.arxiv_2110_09405.capacityRegion`,
  `Papers.arxiv_2110_09405.nonneg_of_mem_capacityRegion`,
  `Papers.arxiv_2110_09405.downwardClosed_capacityRegion`,
  `Papers.arxiv_2110_09405.bddAbove_capacityRegion_coord`,
  `Papers.arxiv_2110_09405.isCompact_capacityRegion`:
  Operational capacity region $\mathcal{C}_K$ (Definition 2), nonnegativity, downward closure,
  coordinate boundedness, and compactness.
- `Papers.arxiv_2110_09405.singleUserCapacity`,
  `Papers.arxiv_2110_09405.le_singleUserCapacity_of_mem`,
  `Papers.arxiv_2110_09405.exists_mem_capacityRegion_eq_singleUserCapacity`:
  Single-user capacity $C_k$ (Definition 3) and attainment of the maximum over $\mathcal{C}_K$.
- `Papers.arxiv_2110_09405.IsInnerBound`,
  `Papers.arxiv_2110_09405.IsOuterBound`,
  `Papers.arxiv_2110_09405.subset_of_isInnerBound_of_isOuterBound`,
  `Papers.arxiv_2110_09405.isOuterBound_of_isClosed`:
  Capacity region inner and outer bounds (Definition 4 and Remark 3).

## Source correspondence

From `arxiv.tex` (`arXiv:2110.09405v3`, Section II-B):
- Definition 1: `IsAchievableRateTuple`, `isAchievableRateTuple_zero`,
  `isAchievableRateTuple_mono`.
- Definition 2 (`\label{CK}`, eq. (11), Remark 2): `capacityRegion`,
  `nonneg_of_mem_capacityRegion`, `downwardClosed_capacityRegion`, `isCompact_capacityRegion`.
- Definition 3 (`\label{Ck}`, eq. (12)): `singleUserCapacity`, `singleUserCapacity_nonneg`,
  `le_singleUserCapacity_of_mem`, `exists_mem_capacityRegion_eq_singleUserCapacity`.
- Definition 4 (`\label{Cinout}`, Remark 3): `IsInnerBound`, `IsOuterBound`,
  `subset_of_isInnerBound_of_isOuterBound`, `isOuterBound_of_isClosed`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2110_09405

/-! ### Achievability, capacity region, single-user capacity, and bounds -/

section CapacityDefs

/-- A nonnegative rate tuple `(R_1, ..., R_K)` is achievable if there exists a sequence of
peak-power-constrained codes `(C n)` with `1 ≤ M n k`, `R k ≤ (logb 2 (M n k)) / n` for all
`n ≥ 1`, and vanishing block error probability `wdmCodeErrorProb params (C n) → 0`. -/
def IsAchievableRateTuple (params : WDMChannelParams) (R : Fin params.numUsers → ℝ) : Prop :=
  (∀ k, 0 ≤ R k) ∧
    ∃ (M : ℕ → Fin params.numUsers → ℕ) (C : ∀ n, WDMCode params n (M n)),
      (∀ n, 1 ≤ n → ∀ k, 1 ≤ M n k ∧ R k ≤ Real.logb 2 (M n k) / (n : ℝ)) ∧
      Filter.Tendsto (fun n ↦ wdmCodeErrorProb params (C n)) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsAchievableRateTuple`. -/
theorem isAchievableRateTuple_def (params : WDMChannelParams) (R : Fin params.numUsers → ℝ) :
    IsAchievableRateTuple params R =
      ((∀ k, 0 ≤ R k) ∧
        ∃ (M : ℕ → Fin params.numUsers → ℕ) (C : ∀ n, WDMCode params n (M n)),
          (∀ n, 1 ≤ n → ∀ k, 1 ≤ M n k ∧ R k ≤ Real.logb 2 (M n k) / (n : ℝ)) ∧
          Filter.Tendsto (fun n ↦ wdmCodeErrorProb params (C n)) Filter.atTop (nhds 0)) := by rfl

/-- Equivalence characterization of `IsAchievableRateTuple`. -/
@[simp, grind =]
theorem isAchievableRateTuple_iff (params : WDMChannelParams) (R : Fin params.numUsers → ℝ) :
    IsAchievableRateTuple params R ↔
      ((∀ k, 0 ≤ R k) ∧
        ∃ (M : ℕ → Fin params.numUsers → ℕ) (C : ∀ n, WDMCode params n (M n)),
          (∀ n, 1 ≤ n → ∀ k, 1 ≤ M n k ∧ R k ≤ Real.logb 2 (M n k) / (n : ℝ)) ∧
          Filter.Tendsto (fun n ↦ wdmCodeErrorProb params (C n)) Filter.atTop (nhds 0)) := by
  exact Iff.rfl

/-- Trivial placeholder code sending all-zero symbols and decoding every output to message `0`,
used for small finite blocklengths or single-message fallback branches. -/
def trivialWDMCode (params : WDMChannelParams) (n : ℕ) (M : Fin params.numUsers → ℕ)
    (hM : ∀ k, 1 ≤ M k) : WDMCode params n M where
  encoder _ _ _ := 0
  peakPower_spec k _ := satisfiesPeakPower_zero (params.peakPower_nonneg k)
  decoder k _ := ⟨0, hM k⟩
  measurable_decoder _ := measurable_const

/-- The all-zero rate tuple `0` is achievable for every `WDMChannelParams`. -/
theorem isAchievableRateTuple_zero (params : WDMChannelParams) :
    IsAchievableRateTuple params 0 := by
  refine ⟨fun _ ↦ le_rfl, fun _ _ ↦ 1, fun n ↦ trivialWDMCode params n (fun _ ↦ 1)
    (fun _ ↦ le_rfl), fun _ _ _ ↦ ⟨le_rfl, by simp⟩, ?_⟩
  have herr : ∀ n, wdmCodeErrorProb params
      (trivialWDMCode params n (fun _ ↦ 1) (fun _ ↦ le_rfl)) = 0 := fun n ↦ by
    rw [wdmCodeErrorProb_eq_of_neZero,
      show {ω : (∀ j, Fin 1) × (Fin params.numUsers → Fin n → ℂ) |
        ∃ k, (trivialWDMCode params n (fun _ ↦ 1) (fun _ ↦ le_rfl)).decoder k (ω.2 k) ≠
          ω.1 k} = ∅ from Set.eq_empty_of_forall_notMem fun ω ⟨k, h⟩ ↦ h (Subsingleton.elim _ _),
      measureReal_empty]
  simp_rw [herr]
  exact tendsto_const_nhds

/-- Downward monotonicity of achievability: any nonnegative rate tuple componentwise bounded by an
achievable rate tuple is also achievable. -/
theorem isAchievableRateTuple_mono (params : WDMChannelParams)
    {R R' : Fin params.numUsers → ℝ} (hR : IsAchievableRateTuple params R)
    (hR'_nonneg : ∀ k, 0 ≤ R' k) (hle : ∀ k, R' k ≤ R k) :
    IsAchievableRateTuple params R' := by
  rcases hR with ⟨_, M, C, hrate, htend⟩
  exact ⟨hR'_nonneg, M, C, fun n hn k ↦ ⟨(hrate n hn k).1, (hle k).trans (hrate n hn k).2⟩, htend⟩

/-- Set of all achievable rate tuples for `params`. -/
def achievableRateTuples (params : WDMChannelParams) : Set (Fin params.numUsers → ℝ) :=
  {R | IsAchievableRateTuple params R}

/-- Definitional unfolding of `achievableRateTuples`. -/
theorem achievableRateTuples_def (params : WDMChannelParams) :
    achievableRateTuples params = {R | IsAchievableRateTuple params R} := by rfl

/-- Membership characterization for `achievableRateTuples`. -/
@[simp, grind =]
theorem mem_achievableRateTuples_iff (params : WDMChannelParams) (R : Fin params.numUsers → ℝ) :
    R ∈ achievableRateTuples params ↔ IsAchievableRateTuple params R := by
  exact Iff.rfl

/-- Operational capacity region `C_K`, defined as the topological closure of the set of all
achievable rate tuples. -/
def capacityRegion (params : WDMChannelParams) : Set (Fin params.numUsers → ℝ) :=
  closure (achievableRateTuples params)

/-- Definitional unfolding of `capacityRegion`. -/
theorem capacityRegion_def (params : WDMChannelParams) :
    capacityRegion params = closure (achievableRateTuples params) := by rfl

/-- `capacityRegion params` is closed. -/
theorem isClosed_capacityRegion (params : WDMChannelParams) :
    IsClosed (capacityRegion params) :=
  isClosed_closure

/-- Every achievable rate tuple belongs to `capacityRegion params`. -/
theorem achievableRateTuples_subset_capacityRegion (params : WDMChannelParams) :
    achievableRateTuples params ⊆ capacityRegion params :=
  subset_closure

/-- The zero rate tuple belongs to `capacityRegion params`. -/
theorem zero_mem_capacityRegion (params : WDMChannelParams) :
    (0 : Fin params.numUsers → ℝ) ∈ capacityRegion params :=
  subset_closure (isAchievableRateTuple_zero params)

/-- Every rate tuple in `capacityRegion params` has nonnegative coordinates. -/
theorem nonneg_of_mem_capacityRegion (params : WDMChannelParams)
    {R : Fin params.numUsers → ℝ} (hR : R ∈ capacityRegion params) (k : Fin params.numUsers) :
    0 ≤ R k :=
  closure_minimal (fun x hx ↦ ((mem_achievableRateTuples_iff params x).mp hx).1 k)
    (isClosed_Ici.preimage (continuous_apply k)) hR

/-- Downward closure of `capacityRegion params`: if `R ∈ capacityRegion params` and
`0 ≤ R' k ≤ R k` for all `k`, then `R' ∈ capacityRegion params`. -/
theorem downwardClosed_capacityRegion (params : WDMChannelParams)
    {R R' : Fin params.numUsers → ℝ} (hR : R ∈ capacityRegion params)
    (hR'_nonneg : ∀ k, 0 ≤ R' k) (hle : ∀ k, R' k ≤ R k) :
    R' ∈ capacityRegion params := by
  let f : (Fin params.numUsers → ℝ) → (Fin params.numUsers → ℝ) := fun x k ↦ min (x k) (R' k)
  have hf_cont : Continuous f :=
    continuous_pi fun k ↦ (continuous_apply k).min continuous_const
  have hmem : R ∈ f ⁻¹' capacityRegion params :=
    closure_minimal
      (fun x hx ↦ by
        rw [Set.mem_preimage]
        have hx' := (mem_achievableRateTuples_iff params x).mp hx
        exact subset_closure ((mem_achievableRateTuples_iff params (f x)).mpr
          (isAchievableRateTuple_mono params hx'
            (fun k ↦ le_min (hx'.1 k) (hR'_nonneg k)) (fun k ↦ min_le_left _ _))))
      ((isClosed_capacityRegion params).preimage hf_cont) hR
  have hfeq : f R = R' := funext fun k ↦ min_eq_right (hle k)
  rwa [Set.mem_preimage, hfeq] at hmem

private lemma gaussianReal_le_smul_double (μ : ℝ) {v : NNReal} (hv : 0 < (v : ℝ)) :
    ProbabilityTheory.gaussianReal μ v ≤
      ENNReal.ofReal (Real.sqrt 2 * Real.exp (μ ^ 2 / (2 * (v : ℝ)))) •
        ProbabilityTheory.gaussianReal 0 (2 * v) := by
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp hv.ne'
  have h2v_ne : 2 * v ≠ 0 :=
    NNReal.coe_ne_zero.mp (by exact_mod_cast (mul_pos two_pos hv).ne')
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero μ hv_ne,
    ProbabilityTheory.gaussianReal_of_var_ne_zero 0 h2v_ne,
    ← MeasureTheory.withDensity_smul _ (ProbabilityTheory.measurable_gaussianPDF 0 (2 * v))]
  refine MeasureTheory.withDensity_mono (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpdf_nonneg : 0 ≤ ProbabilityTheory.gaussianPDFReal 0 (2 * v) x :=
    ProbabilityTheory.gaussianPDFReal_nonneg 0 (2 * v) x
  simp only [Pi.smul_apply, smul_eq_mul, ProbabilityTheory.gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, sub_zero]
  have hsqrt : Real.sqrt (2 * Real.pi * (2 * (v : ℝ))) =
      Real.sqrt 2 * Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    rw [show 2 * Real.pi * (2 * (v : ℝ)) = 2 * (2 * Real.pi * (v : ℝ)) by ring,
      Real.sqrt_mul (by positivity)]
  have hexp : -(x - μ) ^ 2 / (2 * (v : ℝ)) ≤
      μ ^ 2 / (2 * (v : ℝ)) - x ^ 2 / (2 * (2 * (v : ℝ))) := by
    have hsq : 0 ≤ (x - 2 * μ) ^ 2 / (4 * (v : ℝ)) := by positivity
    linarith [show μ ^ 2 / (2 * (v : ℝ)) - x ^ 2 / (2 * (2 * (v : ℝ))) -
      (-(x - μ) ^ 2 / (2 * (v : ℝ))) = (x - 2 * μ) ^ 2 / (4 * (v : ℝ)) by ring]
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  calc (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * (v : ℝ)))
      ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (μ ^ 2 / (2 * (v : ℝ)) - x ^ 2 / (2 * (2 * (v : ℝ)))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = (Real.sqrt 2 * Real.exp (μ ^ 2 / (2 * (v : ℝ)))) *
          ((Real.sqrt (2 * Real.pi * (2 * (v : ℝ))))⁻¹ *
            Real.exp (-x ^ 2 / (2 * (2 * (v : ℝ))))) := by
        rw [sub_eq_add_neg, Real.exp_add, hsqrt, mul_inv]
        field_simp [hsq2]

private lemma wdmOutputMeasure_le_smul_double (params : WDMChannelParams)
    (k : Fin params.numUsers) {n : ℕ} (x : Fin params.numUsers → Fin n → ℂ)
    (hx : ∀ w, SatisfiesPeakPower (params.peakPower w) (x w)) (i : Fin n) (cReal : ℝ)
    (hcReal_eq : cReal = 2 * Real.exp (params.peakPower k * (1 +
      (∑ m ∈ memoryWindow params.memoryLength,
        ∑ w ∈ interfererSet params.numUsers k, params.coeff k w m * params.peakPower w) ^ 2) /
      (2 * params.noiseVar k))) :
    let v : NNReal := ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩
    wdmOutputMeasure params x k i ≤ ENNReal.ofReal cReal •
      (((gaussianReal 0 (2 * v)).prod (gaussianReal 0 (2 * v))).map
        Complex.measurableEquivRealProd.symm) := by
  intro v
  have hv_pos : (0 : ℝ) < (v : ℝ) := params.noiseVar_pos k
  set phi : ℝ := ∑ m ∈ memoryWindow params.memoryLength,
    ∑ w ∈ interfererSet params.numUsers k, params.coeff k w m * params.peakPower w
  set z := wdmSignalOutput params x k i
  have hz_normSq : Complex.normSq z ≤ params.peakPower k * (1 + phi ^ 2) := by
    rw [normSq_wdmSignalOutput]
    have hnli_le : nliPhaseShift params x k i ≤ phi := by
      rw [nliPhaseShift_def]
      refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun w _ ↦
        mul_le_mul_of_nonneg_left ?_ (params.coeff_nonneg k w m)
      rw [zeroPadSymbol_def]; split_ifs
      · exact hx w _
      · simpa using params.peakPower_nonneg w
    exact mul_le_mul (hx k i)
      (add_le_add_right (pow_le_pow_left₀ (nliPhaseShift_nonneg params x k i) hnli_le 2) 1)
      (by positivity) (params.peakPower_nonneg k)
  have hprod : ((gaussianReal z.re v).prod (gaussianReal z.im v)) ≤
      ENNReal.ofReal cReal • ((gaussianReal 0 (2 * v)).prod (gaussianReal 0 (2 * v))) := by
    calc ((gaussianReal z.re v).prod (gaussianReal z.im v))
        ≤ (ENNReal.ofReal (Real.sqrt 2 * Real.exp (z.re ^ 2 / (2 * (v : ℝ)))) •
            gaussianReal 0 (2 * v)).prod
          (ENNReal.ofReal (Real.sqrt 2 * Real.exp (z.im ^ 2 / (2 * (v : ℝ)))) •
            gaussianReal 0 (2 * v)) :=
          Measure.prod_mono (gaussianReal_le_smul_double z.re hv_pos)
            (gaussianReal_le_smul_double z.im hv_pos)
      _ = (ENNReal.ofReal (Real.sqrt 2 * Real.exp (z.re ^ 2 / (2 * (v : ℝ)))) *
            ENNReal.ofReal (Real.sqrt 2 * Real.exp (z.im ^ 2 / (2 * (v : ℝ))))) •
            ((gaussianReal 0 (2 * v)).prod (gaussianReal 0 (2 * v))) := by
          rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
      _ ≤ ENNReal.ofReal cReal • ((gaussianReal 0 (2 * v)).prod (gaussianReal 0 (2 * v))) := by
          refine Measure.le_iff.mpr fun s _ ↦ ?_
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hmul :
              (Real.sqrt 2 * Real.exp (z.re ^ 2 / (2 * (v : ℝ)))) *
                (Real.sqrt 2 * Real.exp (z.im ^ 2 / (2 * (v : ℝ)))) =
                2 * Real.exp (Complex.normSq z / (2 * (v : ℝ))) := by
            rw [show (Real.sqrt 2 * Real.exp (z.re ^ 2 / (2 * (v : ℝ)))) *
                (Real.sqrt 2 * Real.exp (z.im ^ 2 / (2 * (v : ℝ)))) =
                (Real.sqrt 2 * Real.sqrt 2) *
                  (Real.exp (z.re ^ 2 / (2 * (v : ℝ))) *
                    Real.exp (z.im ^ 2 / (2 * (v : ℝ)))) by ring,
              Real.mul_self_sqrt (by positivity), ← Real.exp_add, Complex.normSq_apply]
            ring_nf
          rw [hmul, hcReal_eq]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hz_normSq (by positivity)))
            (by positivity)
  rw [wdmOutputMeasure_def]
  calc (((gaussianReal z.re v).prod (gaussianReal z.im v)).map
          Complex.measurableEquivRealProd.symm)
      ≤ (ENNReal.ofReal cReal • ((gaussianReal 0 (2 * v)).prod (gaussianReal 0 (2 * v)))).map
          Complex.measurableEquivRealProd.symm :=
        Measure.map_mono hprod Complex.measurableEquivRealProd.symm.measurable
    _ = ENNReal.ofReal cReal • (((gaussianReal 0 (2 * v)).prod (gaussianReal 0 (2 * v))).map
          Complex.measurableEquivRealProd.symm) :=
        Measure.map_smul _ Complex.measurableEquivRealProd.symm.measurable.aemeasurable

private lemma measure_pi_le_pow_smul {n : ℕ} (μ : Fin n → Measure ℂ) (ν : Measure ℂ)
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure ν]
    {c : ENNReal} (hc : ∀ i, μ i ≤ c • ν) :
    Measure.pi μ ≤ c ^ n • Measure.pi (fun _ : Fin n ↦ ν) := by
  induction n with
  | zero =>
    rw [pow_zero, one_smul]
    refine Measure.le_iff.mpr fun s _ ↦ ?_
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have huniv : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
      rw [huniv, measure_univ, measure_univ]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0
    have hmp₁ := MeasureTheory.measurePreserving_piFinSuccAbove μ 0
    have hmp₂ := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0
    have hprod : (μ 0).prod (Measure.pi fun i : Fin n ↦ μ i.succ) ≤
        c ^ (n + 1) • (ν.prod (Measure.pi fun _ : Fin n ↦ ν)) := by
      calc (μ 0).prod (Measure.pi fun i : Fin n ↦ μ i.succ)
          ≤ (c • ν).prod (c ^ n • Measure.pi fun _ : Fin n ↦ ν) :=
            Measure.prod_mono (hc 0) (ih (fun i ↦ μ i.succ) (fun i ↦ hc i.succ))
        _ = (c * c ^ n) • (ν.prod (Measure.pi fun _ : Fin n ↦ ν)) := by
            rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
        _ = c ^ (n + 1) • (ν.prod (Measure.pi fun _ : Fin n ↦ ν)) := by rw [pow_succ']
    calc Measure.pi μ
        = ((μ 0).prod (Measure.pi fun i : Fin n ↦ μ i.succ)).map e.symm :=
          hmp₁.symm.map_eq.symm
      _ ≤ (c ^ (n + 1) • (ν.prod (Measure.pi fun _ : Fin n ↦ ν))).map e.symm :=
          Measure.map_mono hprod e.symm.measurable
      _ = c ^ (n + 1) • ((ν.prod (Measure.pi fun _ : Fin n ↦ ν)).map e.symm) :=
          Measure.map_smul _ e.symm.measurable.aemeasurable
      _ = c ^ (n + 1) • Measure.pi (fun _ : Fin (n + 1) ↦ ν) := by rw [hmp₂.symm.map_eq]

private lemma sum_measure_decoder_fiber_le {K n : ℕ} (M : Fin K → ℕ)
    (k : Fin K) (η : Measure (Fin n → ℂ)) [IsProbabilityMeasure η]
    (B : Fin (M k) → Set (Fin n → ℂ)) (hB_meas : ∀ a, MeasurableSet (B a))
    (hB_disj : Pairwise fun a b ↦ Disjoint (B a) (B b)) :
    (∑ m : ∀ j : Fin K, Fin (M j), η (B (m k))) * (M k : ENNReal) ≤
      ∏ j : Fin K, (M j : ENNReal) := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos k).ne'
  let e := (MeasurableEquiv.piFinSuccAbove (fun j : Fin (K' + 1) ↦ Fin (M j)) k).toEquiv
  have hdisj_sum : (∑ a : Fin (M k), η (B a)) ≤ 1 := by
    calc (∑ a : Fin (M k), η (B a))
        = η (⋃ a ∈ (Finset.univ : Finset (Fin (M k))), B a) :=
          (measure_biUnion_finset (fun _ _ _ _ hab ↦ hB_disj hab) (fun a _ ↦ hB_meas a)).symm
      _ ≤ η Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hequiv :
      (∑ m : ∀ j : Fin (K' + 1), Fin (M j), η (B (m k))) =
        ∑ p : Fin (M k) × (∀ j : Fin K', Fin (M (k.succAbove j))), η (B p.1) :=
    Fintype.sum_equiv e _ (fun p ↦ η (B p.1)) (fun _ ↦ rfl)
  have hle_prod : (∑ m : ∀ j : Fin (K' + 1), Fin (M j), η (B (m k))) ≤
      ∏ j : Fin K', (M (k.succAbove j) : ENNReal) := by
    rw [hequiv, Fintype.sum_prod_type_right]
    calc (∑ m' : ∀ j : Fin K', Fin (M (k.succAbove j)), ∑ a : Fin (M k), η (B a))
        ≤ ∑ _m' : ∀ j : Fin K', Fin (M (k.succAbove j)), (1 : ENNReal) :=
          Finset.sum_le_sum fun _ _ ↦ hdisj_sum
      _ = ∏ j : Fin K', (M (k.succAbove j) : ENNReal) := by simp [Fintype.card_pi, Nat.cast_prod]
  calc (∑ m : ∀ j : Fin (K' + 1), Fin (M j), η (B (m k))) * (M k : ENNReal)
      ≤ (∏ j : Fin K', (M (k.succAbove j) : ENNReal)) * (M k : ENNReal) :=
        mul_le_mul_of_nonneg_right hle_prod (by positivity)
    _ = ∏ j : Fin (K' + 1), (M j : ENNReal) := by
        rw [mul_comm, ← Fin.prod_univ_succAbove (fun j ↦ (M j : ENNReal)) k]

private lemma bddAbove_achievable_coord (params : WDMChannelParams) (k : Fin params.numUsers)
    (cReal : ℝ) (hcReal_pos : 0 < cReal)
    (hcReal_eq : cReal = 2 * Real.exp (params.peakPower k * (1 +
      (∑ m ∈ memoryWindow params.memoryLength,
        ∑ w ∈ interfererSet params.numUsers k, params.coeff k w m * params.peakPower w) ^ 2) /
      (2 * params.noiseVar k)))
    {x : Fin params.numUsers → ℝ} (hx : IsAchievableRateTuple params x) :
    x k ≤ 1 + Real.logb 2 cReal := by
  rcases hx with ⟨_, M, C, hrate, htend⟩
  obtain ⟨n, hn1, herr⟩ :=
    ((Filter.eventually_ge_atTop 1).and
      (htend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  have hMk_pos : (0 : ℝ) < (M n k : ℝ) := Nat.cast_pos.mpr (hrate n hn1 k).1
  have hM_neZero : ∀ j, NeZero (M n j) := fun j ↦ ⟨Nat.pos_iff_ne_zero.mp (hrate n hn1 j).1⟩
  let v : NNReal := ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩
  let ν₀ : Measure ℂ := ((gaussianReal 0 (2 * v)).prod (gaussianReal 0 (2 * v))).map
    Complex.measurableEquivRealProd.symm
  have hν₀_prob : IsProbabilityMeasure ν₀ := ⟨by
    change (((gaussianReal 0 (2 * v)).prod (gaussianReal 0 (2 * v))).map
      Complex.measurableEquivRealProd.symm) Set.univ = 1
    rw [Measure.map_apply Complex.measurableEquivRealProd.symm.measurable MeasurableSet.univ,
      Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, mul_one]⟩
  set c : ENNReal := ENNReal.ofReal cReal
  let νn : Measure (Fin n → ℂ) := Measure.pi (fun _ : Fin n ↦ ν₀)
  let Bk : Fin (M n k) → Set (Fin n → ℂ) := fun a ↦ {yk | (C n).decoder k yk = a}
  have hBk_meas : ∀ a, MeasurableSet (Bk a) :=
    fun a ↦ ((C n).measurable_decoder k) (measurableSet_singleton a)
  have hBk_disj : Pairwise fun a b ↦ Disjoint (Bk a) (Bk b) :=
    fun _ _ hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.symm.trans hb)
  have hterm : ∀ m : ∀ j, Fin (M n j),
      wdmBlockOutputMeasure params (fun j ↦ (C n).encoder j (m j))
        {y | (C n).decoder k (y k) = m k} ≤ c ^ n * νn (Bk (m k)) := fun m ↦ by
    let u := fun j ↦ (C n).encoder j (m j)
    have hmap : (wdmBlockOutputMeasure params u).map (fun y ↦ y k) =
        Measure.pi (fun i : Fin n ↦ wdmOutputMeasure params u k i) := by
      rw [wdmBlockOutputMeasure_def]
      exact (MeasureTheory.measurePreserving_eval
        (fun j ↦ Measure.pi fun i : Fin n ↦ wdmOutputMeasure params u j i) k).map_eq
    change wdmBlockOutputMeasure params u ((fun y ↦ y k) ⁻¹' Bk (m k)) ≤ _
    rw [← Measure.map_apply (measurable_pi_apply k) (hBk_meas (m k)), hmap]
    exact measure_pi_le_pow_smul (fun i ↦ wdmOutputMeasure params u k i) ν₀
      (fun i ↦ wdmOutputMeasure_le_smul_double params k u
        (fun w ↦ (C n).peakPower_spec w (m w)) i cReal hcReal_eq)
      (Bk (m k))
  have hsum1 :
      (∑ m : ∀ j, Fin (M n j),
        wdmBlockOutputMeasure params (fun j ↦ (C n).encoder j (m j))
          {y | (C n).decoder k (y k) = m k}) ≤
        c ^ n * ∑ m : ∀ j, Fin (M n j), νn (Bk (m k)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m _ ↦ hterm m
  have hgood_sum :
      (∑ m : ∀ j, Fin (M n j),
        wdmBlockOutputMeasure params (fun j ↦ (C n).encoder j (m j))
          {y | (C n).decoder k (y k) = m k}) * (M n k : ENNReal) ≤
        c ^ n * ∏ j : Fin params.numUsers, (M n j : ENNReal) := by
    refine le_trans (mul_le_mul_of_nonneg_right hsum1 (by positivity)) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (sum_measure_decoder_fiber_le (M n) k νn Bk hBk_meas hBk_disj) (by positivity)
  let E_good : Set ((∀ j, Fin (M n j)) × (Fin params.numUsers → Fin n → ℂ)) :=
    {ω | (C n).decoder k (ω.2 k) = ω.1 k}
  let E_bad : Set ((∀ j, Fin (M n j)) × (Fin params.numUsers → Fin n → ℂ)) :=
    {ω | (C n).decoder k (ω.2 k) ≠ ω.1 k}
  have hE_bad_meas : MeasurableSet E_bad := measurableSet_userErrorEvent params (C n) k
  have hE_good_meas : MeasurableSet E_good := by
    rw [show E_good = E_badᶜ by ext ω; simp [E_good, E_bad]]; exact hE_bad_meas.compl
  have hgood_real : (wdmJointMeasure params (C n)).real E_good * (M n k : ℝ) ≤ cReal ^ n := by
    have hprod_ne : (∏ j : Fin params.numUsers, (M n j : ENNReal)) ≠ ⊤ :=
      ENNReal.prod_ne_top fun j _ ↦ ENNReal.natCast_ne_top _
    have hprod_ne_zero : (∏ j : Fin params.numUsers, (M n j : ENNReal)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (NeZero.ne (M n j))
    have hjoint_le : wdmJointMeasure params (C n) E_good * (M n k : ENNReal) ≤ c ^ n := by
      rw [wdmJointMeasure_apply params (C n) hE_good_meas, mul_right_comm]
      refine le_trans (mul_le_mul_of_nonneg_right hgood_sum (by positivity)) ?_
      rw [mul_assoc, ENNReal.mul_inv_cancel hprod_ne_zero hprod_ne, mul_one]
    have htoReal := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hjoint_le
    rwa [ENNReal.toReal_mul, ← measureReal_def, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hcReal_pos.le] at htoReal
  have hunion_real :
      (wdmJointMeasure params (C n)).real (E_good ∪ E_bad) =
        (wdmJointMeasure params (C n)).real E_good + (wdmJointMeasure params (C n)).real E_bad :=
    measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1) hE_bad_meas
  have hcomp_add :
      (wdmJointMeasure params (C n)).real E_good +
        (wdmJointMeasure params (C n)).real E_bad = 1 := by
    rw [← hunion_real, show E_good ∪ E_bad = Set.univ by ext ω; simp [E_good, E_bad, em],
      measureReal_def, measure_univ, ENNReal.toReal_one]
  have hle_err := userErrorProb_le_wdmCodeErrorProb params (C n) k
  change (wdmJointMeasure params (C n)).real E_bad ≤ wdmCodeErrorProb params (C n) at hle_err
  have hMk_le : (M n k : ℝ) ≤ 2 * cReal ^ n := by nlinarith
  have hlog : Real.logb 2 (M n k : ℝ) ≤ 1 + (n : ℝ) * Real.logb 2 cReal := by
    have h1 : Real.logb 2 (M n k : ℝ) ≤ Real.logb 2 (2 * cReal ^ n) :=
      Real.logb_le_logb_of_le (by norm_num) hMk_pos hMk_le
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at h1
    exact h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  calc x k ≤ Real.logb 2 (M n k : ℝ) / (n : ℝ) := (hrate n hn1 k).2
    _ ≤ (1 + (n : ℝ) * Real.logb 2 cReal) / (n : ℝ) := div_le_div_of_nonneg_right hlog hn_pos.le
    _ = 1 / (n : ℝ) + Real.logb 2 cReal := by rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']
    _ ≤ 1 + Real.logb 2 cReal := by gcongr; exact div_le_self zero_le_one (Nat.one_le_cast.mpr hn1)

/-- Single-user capacity `C_k = sup {R_k | (R_1, ..., R_K) ∈ C_K}` for user `k`. -/
def singleUserCapacity (params : WDMChannelParams) (k : Fin params.numUsers) : ℝ :=
  sSup ((fun R : Fin params.numUsers → ℝ ↦ R k) '' capacityRegion params)

/-- Definitional unfolding of `singleUserCapacity`. -/
theorem singleUserCapacity_def (params : WDMChannelParams) (k : Fin params.numUsers) :
    singleUserCapacity params k =
      sSup ((fun R : Fin params.numUsers → ℝ ↦ R k) '' capacityRegion params) := by rfl

/-- Nonnegativity of `singleUserCapacity params k`. -/
theorem singleUserCapacity_nonneg (params : WDMChannelParams) (k : Fin params.numUsers) :
    0 ≤ singleUserCapacity params k :=
  Real.sSup_nonneg fun _ ⟨_, hR, h⟩ ↦ h ▸ nonneg_of_mem_capacityRegion params hR k

/-- Coordinate boundedness of `capacityRegion params` for every user `k`. -/
theorem bddAbove_capacityRegion_coord (params : WDMChannelParams) (k : Fin params.numUsers) :
    BddAbove ((fun R : Fin params.numUsers → ℝ ↦ R k) '' capacityRegion params) := by
  let cReal : ℝ := 2 * Real.exp (params.peakPower k * (1 +
    (∑ m ∈ memoryWindow params.memoryLength,
      ∑ w ∈ interfererSet params.numUsers k, params.coeff k w m * params.peakPower w) ^ 2) /
    (2 * params.noiseVar k))
  refine ⟨1 + Real.logb 2 cReal, fun _ ⟨R, hR, h⟩ ↦ h ▸ closure_minimal
    (fun x hx ↦ bddAbove_achievable_coord params k cReal (by positivity) rfl
      ((mem_achievableRateTuples_iff params x).mp hx))
    (isClosed_Iic.preimage (continuous_apply k)) hR⟩

/-- Every rate tuple `R ∈ capacityRegion params` satisfies `R k ≤ singleUserCapacity params k`. -/
theorem le_singleUserCapacity_of_mem (params : WDMChannelParams)
    {R : Fin params.numUsers → ℝ} (hR : R ∈ capacityRegion params) (k : Fin params.numUsers) :
    R k ≤ singleUserCapacity params k :=
  le_csSup (bddAbove_capacityRegion_coord params k) ⟨R, hR, rfl⟩

/-- Compactness of the operational capacity region `capacityRegion params`. -/
theorem isCompact_capacityRegion (params : WDMChannelParams) :
    IsCompact (capacityRegion params) := by
  choose U hU using bddAbove_capacityRegion_coord params
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun k ↦ (isCompact_Icc : IsCompact (Set.Icc 0 (U k))))
    (isClosed_capacityRegion params) ?_
  intro R hR k _
  exact ⟨nonneg_of_mem_capacityRegion params hR k, hU k ⟨R, hR, rfl⟩⟩

/-- Every `singleUserCapacity params k` is attained at some rate tuple in `capacityRegion params`,
justifying Definition 3's maximum over `C_K`. -/
theorem exists_mem_capacityRegion_eq_singleUserCapacity (params : WDMChannelParams)
    (k : Fin params.numUsers) :
    ∃ R ∈ capacityRegion params, R k = singleUserCapacity params k := by
  obtain ⟨R, hR_mem, hR_max⟩ := (isCompact_capacityRegion params).exists_isMaxOn
    ⟨0, zero_mem_capacityRegion params⟩ (continuous_apply k).continuousOn
  refine ⟨R, hR_mem, le_antisymm (le_singleUserCapacity_of_mem params hR_mem k) ?_⟩
  refine csSup_le ⟨R k, R, hR_mem, rfl⟩ ?_
  rintro _ ⟨R', hR', rfl⟩
  exact hR_max hR'

/-- A set `C_in` of rate tuples is an inner bound to `capacityRegion params` if
`C_in ⊆ capacityRegion params`. -/
def IsInnerBound (params : WDMChannelParams) (C_in : Set (Fin params.numUsers → ℝ)) : Prop :=
  C_in ⊆ capacityRegion params

/-- Definitional unfolding of `IsInnerBound`. -/
theorem isInnerBound_def (params : WDMChannelParams) (C_in : Set (Fin params.numUsers → ℝ)) :
    IsInnerBound params C_in = (C_in ⊆ capacityRegion params) := by rfl

/-- Equivalence characterization of `IsInnerBound`. -/
@[simp, grind =]
theorem isInnerBound_iff (params : WDMChannelParams) (C_in : Set (Fin params.numUsers → ℝ)) :
    IsInnerBound params C_in ↔ C_in ⊆ capacityRegion params := by exact Iff.rfl

/-- A set `C_out` of rate tuples is an outer bound to `capacityRegion params` if
`capacityRegion params ⊆ C_out`. -/
def IsOuterBound (params : WDMChannelParams) (C_out : Set (Fin params.numUsers → ℝ)) : Prop :=
  capacityRegion params ⊆ C_out

/-- Definitional unfolding of `IsOuterBound`. -/
theorem isOuterBound_def (params : WDMChannelParams) (C_out : Set (Fin params.numUsers → ℝ)) :
    IsOuterBound params C_out = (capacityRegion params ⊆ C_out) := by rfl

/-- Equivalence characterization of `IsOuterBound`. -/
@[simp, grind =]
theorem isOuterBound_iff (params : WDMChannelParams) (C_out : Set (Fin params.numUsers → ℝ)) :
    IsOuterBound params C_out ↔ capacityRegion params ⊆ C_out := by exact Iff.rfl

/-- Any inner bound is contained in any outer bound: `C_in ⊆ C_K ⊆ C_out`. -/
theorem subset_of_isInnerBound_of_isOuterBound (params : WDMChannelParams)
    {C_in C_out : Set (Fin params.numUsers → ℝ)}
    (h_in : IsInnerBound params C_in) (h_out : IsOuterBound params C_out) :
    C_in ⊆ C_out :=
  h_in.trans h_out

/-- A closed set containing all achievable rate tuples is an outer bound to `capacityRegion params`.
-/
theorem isOuterBound_of_isClosed (params : WDMChannelParams)
    {C_out : Set (Fin params.numUsers → ℝ)} (hclosed : IsClosed C_out)
    (hsub : ∀ R, IsAchievableRateTuple params R → R ∈ C_out) :
    IsOuterBound params C_out :=
  closure_minimal hsub hclosed

end CapacityDefs

end Papers.arxiv_2110_09405

end
