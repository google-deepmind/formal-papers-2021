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

public import Papers.arxiv_2110_09405.OuterBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Paper Remarks, TIN Baseline, Non-Energy Conservation, and PSK Interferers

Formalization of the structural remarks and analytical baseline comparisons of Ramachandran, Liga,
Barreiro, and Alvarado (`arXiv:2110.09405v3`), in Lean with standard axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Remark 3** (Section II-B, scalar collapse for $K = 1$): `interfererSet_numUsers_one`,
  `upperBoundRate_numUsers_one`, `lowerBoundRate_numUsers_one`,
  `mem_capacityRegion_iff_numUsers_one`.
- **Remark 5** (Section III-B, constant $\log_2 e$ gap): `upperBoundRate_sub_lowerBoundRate_nonneg`,
  `upperBoundRate_sub_lowerBoundRate_lt_logb_exp`,
  `upperBoundRate_sub_lowerBoundRate_tendsto_atTop`.
- **Perturbative model non-energy-conservation** (Sections II-A, IV; Fig. `\ref{fig:OBsnr}` black
  dotted curve; Fig. `\ref{fig:OBregionSSFM}` zero-interferer low-power baseline):
  `normSq_wdmSignalOutput_ge`, `normSq_wdmSignalOutput_gt`,
  `naiveLinearUpperBound_le_upperBoundRate`, `zeroInterfererLowerBound_le_lowerBoundRate`.
- **Treating interference as Gaussian noise (TIN)** (Section II-B, eqs. `\label{NLI.TIN}` and
  `\label{eq:lbTIN}`, Figs. `\ref{fig:OBsnr}`, `\ref{fig:OBregion}`): `nliTerm`,
  `wdmSignalOutput_eq_add_nliTerm`, `tinLowerBoundRate`, `tinLowerBoundRate_le_lowerBoundRate`,
  `tinLowerBoundRate_lt_lowerBoundRate`, `tinLowerBoundRate_le_singleUserCapacity`,
  `tinCorner_mem_timeSharingSimplex`, `tinInnerBoundRegion`,
  `tinInnerBoundRegion_subset_timeSharingSimplex_of_sum_le_one`.
- **Constant-amplitude $M$-PSK interferers with positive rate** (Section IV Footnote 5,
  $16$-PSK interferer signaling): `pskSymbol`, `normSq_pskSymbol`, `pskSymbol_injective`,
  `nliPhaseShift_eq_max_of_psk`.

## Source correspondence

From `arxiv.tex` (`arXiv:2110.09405v3`):
- Sec. II-A / Sec. IV non-energy-preserving property and Fig. 6/8 curves:
  `normSq_wdmSignalOutput_ge`, `normSq_wdmSignalOutput_gt`,
  `naiveLinearUpperBound_le_upperBoundRate`, `zeroInterfererLowerBound_le_lowerBoundRate`.
- Remark 3 (Sec. II-B): `upperBoundRate_numUsers_one`, `lowerBoundRate_numUsers_one`,
  `mem_capacityRegion_iff_numUsers_one`.
- Eq. (12)–(15): `nliTerm`, `tinLowerBoundRate`,
  `tinLowerBoundRate_le_lowerBoundRate`, `tinInnerBoundRegion`.
- Remark 5 (Sec. III-B): `upperBoundRate_sub_lowerBoundRate_lt_logb_exp`,
  `upperBoundRate_sub_lowerBoundRate_tendsto_atTop`.
- Sec. IV Footnote 5 ($16$-PSK interferer constellation): `pskSymbol`, `normSq_pskSymbol`,
  `pskSymbol_injective`, `nliPhaseShift_eq_max_of_psk`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators
open Filter Topology

namespace Papers.arxiv_2110_09405

/-! ### Remark 3: Scalar capacity collapse for K = 1 -/

section Remark3ScalarCase

/-- When `params.numUsers = 1`, `interfererSet params.numUsers k` is empty. -/
theorem interfererSet_numUsers_one (params : WDMChannelParams) (hK : params.numUsers = 1)
    (k : Fin params.numUsers) :
    interfererSet params.numUsers k = ∅ := by
  ext w; simp only [mem_interfererSet_iff, Finset.notMem_empty, iff_false, not_not]
  have : Subsingleton (Fin params.numUsers) := by rw [hK]; infer_instance
  exact Subsingleton.elim w k

/-- When `params.numUsers = 1`, Theorem 1's outer bound reduces to the interference-free complex
AWGN upper bound `log₂(1 + P_k / (2 * σ_k^2))`. -/
theorem upperBoundRate_numUsers_one (params : WDMChannelParams) (hK : params.numUsers = 1)
    (k : Fin params.numUsers) :
    upperBoundRate params k = Real.logb 2 (1 + params.peakPower k / (2 * params.noiseVar k)) := by
  rw [upperBoundRate_def, interfererSet_numUsers_one params hK k]
  simp

/-- When `params.numUsers = 1`, Theorem 2's inner bound reduces to the interference-free Shamai
lower bound `log₂(1 + P_k / (2 * σ_k^2 * e))`. -/
theorem lowerBoundRate_numUsers_one (params : WDMChannelParams) (hK : params.numUsers = 1)
    (k : Fin params.numUsers) :
    lowerBoundRate params k =
      Real.logb 2 (1 + params.peakPower k / (2 * params.noiseVar k * Real.exp 1)) := by
  rw [lowerBoundRate_def, interfererSet_numUsers_one params hK k]
  simp

/-- **Remark 3** (`K = 1` scalar capacity region characterization): when `params.numUsers = 1`, a
rate 1-tuple `R` belongs to `capacityRegion params` if and only if
`0 ≤ R k₀ ≤ singleUserCapacity params k₀`. -/
theorem mem_capacityRegion_iff_numUsers_one (params : WDMChannelParams) (hK : params.numUsers = 1)
    (R : Fin params.numUsers → ℝ) :
    let k₀ : Fin params.numUsers := ⟨0, hK ▸ zero_lt_one⟩
    R ∈ capacityRegion params ↔ 0 ≤ R k₀ ∧ R k₀ ≤ singleUserCapacity params k₀ := by
  intro k₀
  have : Subsingleton (Fin params.numUsers) := by rw [hK]; infer_instance
  constructor
  · intro hR
    exact ⟨nonneg_of_mem_capacityRegion params hR k₀, le_singleUserCapacity_of_mem params hR k₀⟩
  · rintro ⟨h0, hle⟩
    obtain ⟨Rmax, hRmax_mem, hRmax_eq⟩ := exists_mem_capacityRegion_eq_singleUserCapacity params k₀
    exact downwardClosed_capacityRegion params hRmax_mem
      (fun k ↦ by simpa [Subsingleton.elim k k₀] using h0)
      (fun k ↦ by simpa [Subsingleton.elim k k₀, hRmax_eq] using hle)

end Remark3ScalarCase

/-! ### Remark 5: Constant gap and high-SNR limit log₂(e) -/

section Remark5ConstantGap

private lemma one_lt_exp_one : (1 : ℝ) < Real.exp 1 := by
  have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  linarith

/-- Nonnegativity of `upperBoundRate params k - lowerBoundRate params k`. -/
theorem upperBoundRate_sub_lowerBoundRate_nonneg (params : WDMChannelParams)
    (k : Fin params.numUsers) :
    0 ≤ upperBoundRate params k - lowerBoundRate params k :=
  sub_nonneg.mpr (lowerBoundRate_le_upperBoundRate params k)

/-- **Remark 5 (Universal `< log₂(e)` gap)**: for every `WDMChannelParams` and every user `k`,
the gap `U_k - L_k` between Theorem 1 and Theorem 2 is strictly less than `log₂(e)`. -/
theorem upperBoundRate_sub_lowerBoundRate_lt_logb_exp (params : WDMChannelParams)
    (k : Fin params.numUsers) :
    upperBoundRate params k - lowerBoundRate params k < Real.logb 2 (Real.exp 1) := by
  let g : ℝ := 1 + (∑ w ∈ interfererSet params.numUsers k,
    params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m) ^ 2
  let S : ℝ := params.peakPower k / (2 * params.noiseVar k) * g
  have hPk := params.peakPower_nonneg k; have hσ := params.noiseVar_pos k
  have hg_pos : 0 < g := by dsimp [g]; positivity
  have hS_nn : 0 ≤ S := by dsimp [S]; positivity
  have he : 1 < Real.exp 1 := one_lt_exp_one
  have he_pos : 0 < Real.exp 1 := by positivity
  have h1S_pos : 0 < 1 + S := by linarith
  have h1Se_pos : 0 < 1 + S / Real.exp 1 := by positivity
  have hU_eq : upperBoundRate params k = Real.logb 2 (1 + S) := by
    rw [upperBoundRate_def]
  have hL_eq : lowerBoundRate params k = Real.logb 2 (1 + S / Real.exp 1) := by
    rw [lowerBoundRate_def]; congr 1
    dsimp only [S, g]; ring
  rw [hU_eq, hL_eq, ← Real.logb_div h1S_pos.ne' h1Se_pos.ne']
  refine Real.logb_lt_logb one_lt_two (div_pos h1S_pos h1Se_pos) ?_
  rw [div_lt_iff₀ h1Se_pos]
  calc 1 + S < Real.exp 1 + S := by linarith
    _ = Real.exp 1 * (1 + S / Real.exp 1) := by field_simp [he_pos.ne']

/-- Helper parameter family scaling only user `k`'s peak power to `P` while keeping all other
users' peak powers, noise variances, and XPM coupling coefficients unchanged. -/
@[expose, reducible]
def withUserPeakPower (params : WDMChannelParams) (k : Fin params.numUsers) (P : ℝ)
    (hP : 0 ≤ P) : WDMChannelParams where
  numUsers := params.numUsers
  memoryLength := params.memoryLength
  coeff := params.coeff
  coeff_nonneg := params.coeff_nonneg
  peakPower := Function.update params.peakPower k P
  peakPower_nonneg w := by
    by_cases hw : w = k
    · subst hw; simpa using hP
    · simpa [hw] using params.peakPower_nonneg w
  noiseVar := params.noiseVar
  noiseVar_pos := params.noiseVar_pos

/-- **Remark 5 (High-SNR asymptotic gap)**: fixing all interferer powers, noise variances, and
coupling coefficients while letting user `k`'s peak power `P → ∞`, the gap
`U_k(P) - L_k(P)` converges to `Real.logb 2 (Real.exp 1)`. -/
theorem upperBoundRate_sub_lowerBoundRate_tendsto_atTop (params : WDMChannelParams)
    (k : Fin params.numUsers) :
    Tendsto
      (fun P : ℝ ↦
        if hP : 0 ≤ P then
          upperBoundRate (withUserPeakPower params k P hP) k -
            lowerBoundRate (withUserPeakPower params k P hP) k
        else 0)
      atTop (𝓝 (Real.logb 2 (Real.exp 1))) := by
  let g : ℝ := 1 + (∑ w ∈ interfererSet params.numUsers k,
    params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m) ^ 2
  let c : ℝ := g / (2 * params.noiseVar k)
  have hσ := params.noiseVar_pos k
  have hc_pos : 0 < c := by dsimp [c, g]; positivity
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  let ratio : ℝ → ℝ := fun P ↦ (1 / P + c) / (1 / P + c / Real.exp 1)
  have hlim_inv : Tendsto (fun P : ℝ ↦ 1 / P) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim_ratio : Tendsto ratio atTop (𝓝 (Real.exp 1)) := by
    have hnum : Tendsto (fun P : ℝ ↦ 1 / P + c) atTop (𝓝 (0 + c)) :=
      hlim_inv.add tendsto_const_nhds
    have hden : Tendsto (fun P : ℝ ↦ 1 / P + c / Real.exp 1) atTop (𝓝 (0 + c / Real.exp 1)) :=
      hlim_inv.add tendsto_const_nhds
    have hden_ne : 0 + c / Real.exp 1 ≠ 0 := by positivity
    have hdiv := hnum.div hden hden_ne
    have heq : (0 + c) / (0 + c / Real.exp 1) = Real.exp 1 := by
      field_simp [hc_pos.ne', he_pos.ne']; ring
    rwa [heq] at hdiv
  have hlogb_cont : ContinuousAt (fun x : ℝ ↦ Real.logb 2 x) (Real.exp 1) := by
    change ContinuousAt (fun x : ℝ ↦ Real.log x / Real.log 2) (Real.exp 1)
    exact ((Real.continuousAt_log he_pos.ne').div_const (Real.log 2))
  refine (hlogb_cont.tendsto.comp hlim_ratio).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
  rw [dite_eq_left hP.le]
  have hinterf_eq :
      (∑ w ∈ interfererSet (withUserPeakPower params k P hP.le).numUsers k,
        (withUserPeakPower params k P hP.le).peakPower w *
          ∑ m ∈ memoryWindow (withUserPeakPower params k P hP.le).memoryLength,
            (withUserPeakPower params k P hP.le).coeff k w m) =
      ∑ w ∈ interfererSet params.numUsers k,
        params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwk : w ≠ k := (mem_interfererSet_iff _ _ _).mp hw
    simp [hwk]
  have hPk_eq : (withUserPeakPower params k P hP.le).peakPower k = P := by
    simp
  have hU_eq : upperBoundRate (withUserPeakPower params k P hP.le) k = Real.logb 2 (1 + c * P) := by
    rw [upperBoundRate_def, hinterf_eq, hPk_eq]
    congr 1; dsimp [c, g, withUserPeakPower]; ring
  have hL_eq : lowerBoundRate (withUserPeakPower params k P hP.le) k =
      Real.logb 2 (1 + c * P / Real.exp 1) := by
    rw [lowerBoundRate_def, hinterf_eq, hPk_eq]
    congr 1; dsimp [c, g, withUserPeakPower]; ring
  have h1cP : 0 < 1 + c * P := by positivity
  have h1cPe : 0 < 1 + c * P / Real.exp 1 := by positivity
  have hrat_eq : (1 + c * P) / (1 + c * P / Real.exp 1) = ratio P := by
    dsimp only [ratio]; field_simp [hP.ne']
  rw [hU_eq, hL_eq, ← Real.logb_div h1cP.ne' h1cPe.ne', hrat_eq]; rfl

end Remark5ConstantGap

/-! ### Non-energy-preserving perturbative gain, TIN baseline, and 16-PSK interferers -/

section NonEnergyAndTIN

/-- The first-order regular perturbative model is not energy-preserving (`arxiv.tex` Sec. II-A,
Sec. IV): noiseless output squared amplitude is always at least the input squared amplitude. -/
theorem normSq_wdmSignalOutput_ge (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) (k : Fin params.numUsers) (i : Fin n) :
    Complex.normSq (x k i) ≤ Complex.normSq (wdmSignalOutput params x k i) := by
  rw [normSq_wdmSignalOutput]
  exact le_mul_of_one_le_right (Complex.normSq_nonneg _)
    (by linarith [sq_nonneg (nliPhaseShift params x k i)])

/-- Strict noiseless power amplification whenever `x k i ≠ 0` and `0 < nliPhaseShift params x k i`.
-/
theorem normSq_wdmSignalOutput_gt (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) (k : Fin params.numUsers) (i : Fin n)
    (hx : x k i ≠ 0) (hφ : 0 < nliPhaseShift params x k i) :
    Complex.normSq (x k i) < Complex.normSq (wdmSignalOutput params x k i) := by
  rw [normSq_wdmSignalOutput]
  exact lt_mul_of_one_lt_right (Complex.normSq_pos.mpr hx) (by nlinarith)

/-- Comparison against the naive linear-AWGN curve `log₂(1 + P_k / (2 σ_k^2))` (Fig. 6 black
dotted curve `\label{fig:OBsnr}`): `log₂(1 + P_k / (2 σ_k^2)) ≤ upperBoundRate params k`. -/
theorem naiveLinearUpperBound_le_upperBoundRate (params : WDMChannelParams)
    (k : Fin params.numUsers) :
    Real.logb 2 (1 + params.peakPower k / (2 * params.noiseVar k)) ≤ upperBoundRate params k := by
  rw [upperBoundRate_def]
  have hPk := params.peakPower_nonneg k; have hσ := params.noiseVar_pos k
  refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
  have hmul : params.peakPower k / (2 * params.noiseVar k) ≤
      params.peakPower k / (2 * params.noiseVar k) *
        (1 + (∑ w ∈ interfererSet params.numUsers k,
          params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m) ^ 2) :=
    le_mul_of_one_le_right (by positivity) (by
      linarith [sq_nonneg (∑ w ∈ interfererSet params.numUsers k,
        params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m)])
  linarith

/-- Comparison against the zero-interferer lower bound `log₂(1 + P_k / (2 σ_k^2 e))` (Fig. 8
caption): under the perturbative channel model (6),
`log₂(1 + P_k / (2 σ_k^2 e)) ≤ lowerBoundRate params k`. -/
theorem zeroInterfererLowerBound_le_lowerBoundRate (params : WDMChannelParams)
    (k : Fin params.numUsers) :
    Real.logb 2 (1 + params.peakPower k / (2 * params.noiseVar k * Real.exp 1)) ≤
      lowerBoundRate params k := by
  rw [lowerBoundRate_def]
  have hPk := params.peakPower_nonneg k; have hσ := params.noiseVar_pos k
  refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
  have hmul : params.peakPower k / (2 * params.noiseVar k * Real.exp 1) ≤
      params.peakPower k / (2 * params.noiseVar k * Real.exp 1) *
        (1 + (∑ w ∈ interfererSet params.numUsers k,
          params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m) ^ 2) :=
    le_mul_of_one_le_right (by positivity) (by
      linarith [sq_nonneg (∑ w ∈ interfererSet params.numUsers k,
        params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m)])
  linarith

/-- Nonlinear interference (NLI) term treated as Gaussian noise in TIN:
`j * X_k[i] * ∑ m ∈ M, ∑ w ∈ W_k, c_{k,w}^m * |X_w[i-m]|^2`. -/
def nliTerm (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) (k : Fin params.numUsers) (i : Fin n) : ℂ :=
  Complex.I * x k i * ((nliPhaseShift params x k i : ℝ) : ℂ)

/-- Additive decomposition of `wdmSignalOutput` as direct signal plus `nliTerm`. -/
theorem wdmSignalOutput_eq_add_nliTerm (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) (k : Fin params.numUsers) (i : Fin n) :
    wdmSignalOutput params x k i = x k i + nliTerm params x k i := by
  rw [wdmSignalOutput_def, nliTerm]; ring

/-- Treating-interference-as-noise (TIN) achievable rate `L_k^{TIN}` (`\label{eq:lbTIN}`, eq. 15):
`log₂(1 + P_k / (2 * (σ_k^2 + σ_NLI^2) * e))`. -/
def tinLowerBoundRate (Pk σsq σsqNLI : ℝ) : ℝ :=
  Real.logb 2 (1 + Pk / (2 * (σsq + σsqNLI) * Real.exp 1))

/-- Definitional unfolding of `tinLowerBoundRate`. -/
theorem tinLowerBoundRate_def (Pk σsq σsqNLI : ℝ) :
    tinLowerBoundRate Pk σsq σsqNLI =
      Real.logb 2 (1 + Pk / (2 * (σsq + σsqNLI) * Real.exp 1)) := by rfl

/-- Nonnegativity of `tinLowerBoundRate` for `0 ≤ P_k`, `0 < σ_k^2`, `0 ≤ σ_NLI^2`. -/
theorem tinLowerBoundRate_nonneg {Pk σsq σsqNLI : ℝ} (hP : 0 ≤ Pk) (hσ : 0 < σsq)
    (hNLI : 0 ≤ σsqNLI) :
    0 ≤ tinLowerBoundRate Pk σsq σsqNLI := by
  rw [tinLowerBoundRate_def]
  exact Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (div_nonneg hP (by positivity)))

/-- Comparison between TIN and Theorem 2:
`tinLowerBoundRate P_k σ_k^2 σ_NLI^2 ≤ lowerBoundRate params k` whenever `0 ≤ σ_NLI^2`. -/
theorem tinLowerBoundRate_le_lowerBoundRate (params : WDMChannelParams) (k : Fin params.numUsers)
    {σsqNLI : ℝ} (hNLI : 0 ≤ σsqNLI) :
    tinLowerBoundRate (params.peakPower k) (params.noiseVar k) σsqNLI ≤
      lowerBoundRate params k := by
  have hPk := params.peakPower_nonneg k; have hσ := params.noiseVar_pos k
  have h1 : tinLowerBoundRate (params.peakPower k) (params.noiseVar k) σsqNLI ≤
      Real.logb 2 (1 + params.peakPower k / (2 * params.noiseVar k * Real.exp 1)) := by
    rw [tinLowerBoundRate_def]
    refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
    gcongr; linarith
  exact h1.trans (zeroInterfererLowerBound_le_lowerBoundRate params k)

/-- Strict improvement of Theorem 2 over TIN when `0 < P_k` and either `0 < σ_NLI^2` or
nonzero interferer XPM phase bound holds. -/
theorem tinLowerBoundRate_lt_lowerBoundRate (params : WDMChannelParams) (k : Fin params.numUsers)
    (hPk : 0 < params.peakPower k) {σsqNLI : ℝ} (hNLI : 0 ≤ σsqNLI)
    (hstrict : 0 < σsqNLI ∨
      0 < ∑ w ∈ interfererSet params.numUsers k,
        params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m) :
    tinLowerBoundRate (params.peakPower k) (params.noiseVar k) σsqNLI <
      lowerBoundRate params k := by
  have hσ := params.noiseVar_pos k
  let φ : ℝ := ∑ w ∈ interfererSet params.numUsers k,
    params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m
  have hφ_nn : 0 ≤ φ := Finset.sum_nonneg fun w _ ↦
    mul_nonneg (params.peakPower_nonneg w)
      (Finset.sum_nonneg fun m _ ↦ params.coeff_nonneg k w m)
  rw [tinLowerBoundRate_def, lowerBoundRate_def]
  refine Real.logb_lt_logb one_lt_two (by positivity) ?_
  rcases hstrict with hNLI_pos | hφ_pos
  · have hstep : params.peakPower k / (2 * (params.noiseVar k + σsqNLI) * Real.exp 1) <
        params.peakPower k / (2 * params.noiseVar k * Real.exp 1) :=
      div_lt_div_of_pos_left hPk (by positivity) (by nlinarith [Real.exp_pos 1])
    have hstep2 : params.peakPower k / (2 * params.noiseVar k * Real.exp 1) ≤
        params.peakPower k / (2 * params.noiseVar k * Real.exp 1) * (1 + φ ^ 2) :=
      le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg φ])
    change 1 + params.peakPower k / (2 * (params.noiseVar k + σsqNLI) * Real.exp 1) <
      1 + params.peakPower k / (2 * params.noiseVar k * Real.exp 1) * (1 + φ ^ 2)
    linarith
  · have hstep1 : params.peakPower k / (2 * (params.noiseVar k + σsqNLI) * Real.exp 1) ≤
        params.peakPower k / (2 * params.noiseVar k * Real.exp 1) :=
      div_le_div_of_nonneg_left hPk.le (by positivity) (by nlinarith [Real.exp_pos 1])
    have hstep2 : params.peakPower k / (2 * params.noiseVar k * Real.exp 1) <
        params.peakPower k / (2 * params.noiseVar k * Real.exp 1) * (1 + φ ^ 2) :=
      lt_mul_of_one_lt_right (by positivity) (by nlinarith [sq_pos_of_pos hφ_pos])
    change 1 + params.peakPower k / (2 * (params.noiseVar k + σsqNLI) * Real.exp 1) <
      1 + params.peakPower k / (2 * params.noiseVar k * Real.exp 1) * (1 + φ ^ 2)
    linarith

/-- Single-user capacity dominates `tinLowerBoundRate`: `L_k^{TIN} ≤ C_k`. -/
theorem tinLowerBoundRate_le_singleUserCapacity (params : WDMChannelParams)
    (k : Fin params.numUsers) {σsqNLI : ℝ} (hNLI : 0 ≤ σsqNLI) :
    tinLowerBoundRate (params.peakPower k) (params.noiseVar k) σsqNLI ≤
      singleUserCapacity params k :=
  (tinLowerBoundRate_le_lowerBoundRate params k hNLI).trans
    (lowerBoundRate_le_singleUserCapacity params k)

/-- Every single-user TIN axis rate tuple lies inside `timeSharingSimplex params`. -/
theorem tinCorner_mem_timeSharingSimplex (params : WDMChannelParams) (k : Fin params.numUsers)
    {σsqNLI : ℝ} (hNLI : 0 ≤ σsqNLI) :
    (fun w ↦ if w = k then tinLowerBoundRate (params.peakPower k) (params.noiseVar k) σsqNLI
      else 0) ∈ timeSharingSimplex params := by
  let R : Fin params.numUsers → ℝ := fun w ↦
    if w = k then tinLowerBoundRate (params.peakPower k) (params.noiseVar k) σsqNLI else 0
  have hL := lowerBoundRate_nonneg params k
  have htin_nn := tinLowerBoundRate_nonneg (params.peakPower_nonneg k) (params.noiseVar_pos k) hNLI
  have htin_le := tinLowerBoundRate_le_lowerBoundRate params k hNLI
  change R ∈ timeSharingSimplex params
  rcases eq_or_lt_of_le htin_nn with h0 | hpos
  · have hR0 : R = 0 := by ext w; simp [R, ← h0]
    rw [hR0, timeSharingSimplex_def]
    exact subset_convexHull ℝ _ (Set.mem_insert 0 _)
  · have hLk_pos : 0 < lowerBoundRate params k := lt_of_lt_of_le hpos htin_le
    let t : ℝ := tinLowerBoundRate (params.peakPower k) (params.noiseVar k) σsqNLI /
      lowerBoundRate params k
    have ht_nn : 0 ≤ t := div_nonneg htin_nn hLk_pos.le
    have ht_le : t ≤ 1 := (div_le_one hLk_pos).mpr htin_le
    have hcomb : (1 - t) • (0 : Fin params.numUsers → ℝ) + t • cornerRateTuple params k = R := by
      rw [smul_zero, zero_add]; ext w
      by_cases hwk : w = k
      · subst hwk; simp only [Pi.smul_apply, smul_eq_mul, cornerRateTuple_apply, ↓reduceIte, R, t]
        field_simp [hLk_pos.ne']
      · simp [hwk, R]
    rw [← hcomb, timeSharingSimplex_def]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Set.mem_insert 0 _))
      (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_range.mpr ⟨k, rfl⟩)))
      (sub_nonneg.mpr ht_le) ht_nn (by ring)

/-- Cuboidal TIN inner bound region `{R | ∀ k, 0 ≤ R k ∧ R k ≤ tinLowerBoundRate ...}`
(purple region in Figs. 2 and 7). -/
def tinInnerBoundRegion (params : WDMChannelParams)
    (σsqNLI : Fin params.numUsers → ℝ) : Set (Fin params.numUsers → ℝ) :=
  {R | ∀ k : Fin params.numUsers, 0 ≤ R k ∧
    R k ≤ tinLowerBoundRate (params.peakPower k) (params.noiseVar k) (σsqNLI k)}

/-- Whenever the normalized TIN sum satisfies `∑ k, L_k^{TIN} / L_k ≤ 1` (e.g., at moderate or
high launch powers), the entire cuboidal TIN region `tinInnerBoundRegion` is contained in
`timeSharingSimplex params`. -/
theorem tinInnerBoundRegion_subset_timeSharingSimplex_of_sum_le_one (params : WDMChannelParams)
    (σsqNLI : Fin params.numUsers → ℝ) (hL : ∀ k, 0 < lowerBoundRate params k)
    (hsum : ∑ k : Fin params.numUsers,
      tinLowerBoundRate (params.peakPower k) (params.noiseVar k) (σsqNLI k) /
        lowerBoundRate params k ≤ 1) :
    tinInnerBoundRegion params σsqNLI ⊆ timeSharingSimplex params := by
  intro R hR
  rw [mem_timeSharingSimplex_iff params hL]
  refine ⟨fun k ↦ (hR k).1, ?_⟩
  calc ∑ k : Fin params.numUsers, R k / lowerBoundRate params k
      ≤ ∑ k : Fin params.numUsers,
          tinLowerBoundRate (params.peakPower k) (params.noiseVar k) (σsqNLI k) /
            lowerBoundRate params k :=
        Finset.sum_le_sum fun k _ ↦ div_le_div_of_nonneg_right (hR k).2 (hL k).le
    _ ≤ 1 := hsum

/-- `M_psk`-PSK symbol map on the circle of squared radius `P` (Sec. IV Footnote 5, $16$-PSK
interferer signaling). -/
def pskSymbol (P : ℝ) (M_psk : ℕ) (a : Fin M_psk) : ℂ :=
  ((Real.sqrt P : ℝ) : ℂ) *
    Complex.exp (((2 * Real.pi * (a.1 : ℝ) / (M_psk : ℝ)) : ℝ) * Complex.I)

/-- Every `pskSymbol P M_psk a` has exact squared norm `P` whenever `0 ≤ P`. -/
theorem normSq_pskSymbol {P : ℝ} (hP : 0 ≤ P) (M_psk : ℕ) (a : Fin M_psk) :
    Complex.normSq (pskSymbol P M_psk a) = P := by
  rw [pskSymbol, Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hP,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]

/-- When `0 < P`, `pskSymbol P M_psk` is injective (`16`-PSK has `16` distinct constellation points
while keeping constant modulus `√P`). -/
theorem pskSymbol_injective {P : ℝ} (hP : 0 < P) (M_psk : ℕ) :
    Function.Injective (pskSymbol P M_psk) := by
  intro a b hab
  have hsqrt_ne : ((Real.sqrt P : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hP).ne'
  have hexp := mul_left_cancel₀ hsqrt_ne hab
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, mul_zero, Complex.intCast_re,
    Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re, sub_zero] at him
  have hM_pos : 0 < M_psk := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 a
  have h2pi : 2 * Real.pi ≠ 0 := by positivity
  have hM_ne : (M_psk : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hdiv : ((a.1 : ℝ) - (b.1 : ℝ)) / (M_psk : ℝ) = (k : ℝ) := by
    have hcalc : (2 * Real.pi) * (((a.1 : ℝ) - (b.1 : ℝ)) / (M_psk : ℝ)) =
        (2 * Real.pi) * (k : ℝ) := by
      calc (2 * Real.pi) * (((a.1 : ℝ) - (b.1 : ℝ)) / (M_psk : ℝ))
          = 2 * Real.pi * (a.1 : ℝ) / (M_psk : ℝ) -
              2 * Real.pi * (b.1 : ℝ) / (M_psk : ℝ) := by ring
        _ = (2 * Real.pi) * (k : ℝ) := by linarith
    exact mul_left_cancel₀ h2pi hcalc
  have hint : (a.1 : ℤ) - (b.1 : ℤ) = k * (M_psk : ℤ) := by
    have hreal : ((a.1 : ℝ) - (b.1 : ℝ)) = (k : ℝ) * (M_psk : ℝ) := (div_eq_iff hM_ne).mp hdiv
    exact_mod_cast hreal
  have hk0 : k = 0 := by
    have ha := a.isLt; have hb := b.isLt
    by_contra hk_ne
    rcases Int.lt_or_lt_of_ne hk_ne with hneg | hpos
    · have : k * (M_psk : ℤ) ≤ -(M_psk : ℤ) := by nlinarith
      omega
    · have : (M_psk : ℤ) ≤ k * (M_psk : ℤ) := by nlinarith
      omega
  subst hk0
  exact Fin.ext (by omega)

/-- Any interferer schedule choosing symbols from `pskSymbol (params.peakPower w) M_psk`
(`M_psk = 16`, Footnote 5) maximizes `nliPhaseShift` at every interior slot `M ≤ i` and
`i + M < n` while still allowing non-degenerate constellation signaling. -/
theorem nliPhaseShift_eq_max_of_psk (params : WDMChannelParams) (M_psk : ℕ) {n : ℕ}
    (msgs : Fin params.numUsers → Fin n → Fin M_psk) (x_k : Fin n → ℂ)
    (k : Fin params.numUsers) (i : Fin n) (hi₁ : params.memoryLength ≤ i.1)
    (hi₂ : i.1 + params.memoryLength < n) :
    let x : Fin params.numUsers → Fin n → ℂ := fun w j ↦
      if w = k then x_k j else pskSymbol (params.peakPower w) M_psk (msgs w j)
    nliPhaseShift params x k i =
      ∑ w ∈ interfererSet params.numUsers k,
        params.peakPower w * ∑ m ∈ memoryWindow params.memoryLength, params.coeff k w m := by
  intro x
  refine nliPhaseShift_eq_max_of_constAmp params i hi₁ hi₂ fun w hw j ↦ ?_
  have hwk : w ≠ k := (mem_interfererSet_iff _ _ _).mp hw
  dsimp only [x]; rw [ite_eq_right hwk]
  exact normSq_pskSymbol (params.peakPower_nonneg w) M_psk (msgs w j)

end NonEnergyAndTIN

end Papers.arxiv_2110_09405

end
