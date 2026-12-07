module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiancheng An, Chao Xu, Derrick Wing Kwan
   Ng, Chau Yuen, Lu Gan, Lajos Hanzo, "Reconfigurable Intelligent Surface-Enhanced OFDM
   Communications via Delay Adjustable Metasurface", arXiv:2110.09291 (v1),
   https://arxiv.org/abs/2110.09291. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09291.SystemModel
public import PaperLib.Optimization.Waterfilling
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Water-Filling Power Allocation and Semidefinite Relaxation Optimization

Formalization of Section IV (`Joint Transmit Power Allocation and Reflection Pattern
Optimization`, `bare_jrnl_comsoc.tex` lines 127–207, equations `(10a)`–`(18b)` and Algorithm 1)
of *Reconfigurable Intelligent Surface-Enhanced OFDM Communications via Delay Adjustable
Metasurface* (`arXiv:2110.09291v1`).

## Main declarations

- `subcarrierChannelGain`, `waterfillingPower`, `subcarrierWaterfillingAlloc`: effective per-
  subcarrier channel gain `g_n = |d_n|^2 / (Γ σ^2)` and closed-form water-filling power
  allocation `p_n^o = (c - Γ σ^2 / |d_n|^2)^+` `(11)`, together with equivalence to
  `Optimization.waterfillingAlloc` at water level `λ = c⁻¹`.
- `existsUnique_waterfillingThreshold`, `isMaxOn_problemP1Obj_waterfilling`,
  `eq_of_isMaxOn_problemP1Obj_waterfilling`, `isMaxOn_achievableRate_waterfilling`,
  `eq_of_isMaxOn_achievableRate_waterfilling`: existence and uniqueness of the positive cut-off
  threshold `c > 0` satisfying `∑ n, p_n^o = P` and global optimality and uniqueness of `p^o`
  for problem `(P2)` `(10a)`–`(10b)`.
- `jensenRateUpperBound`, `achievableRate_le_jensenUpperBound`, `weightedCFRObj`,
  `jensenRateUpperBound_le_iff_weightedCFRObj_le`,
  `isMaxOn_jensenRateUpperBound_iff_weightedCFRObj`: Jensen upper bound `(13)` on
  `achievableRate` via concavity of `Real.log` and equivalence of its maximization to `(P3-UB)`
  `(14a)`–`(14b)`.
- `reflectionVec`, `unvecReflection`, `sdrSystemMatrix`, `sdrSystemMatrix_posSemidef`,
  `weightedCFRObj_eq_quadForm`, `quadForm_eq_trace_vecMulVec`: matrix factorization
  `R = Tᴴ Fᴴ P F T` for `(P4-E)` `(16a)` and exact equality
  `∑ n, |d_n|^2 p_n = φᴴ R φ = tr(R (φ φᴴ))`.
- `SDRFeasible`, `sdrObj`, `vecMulVec_mem_sdrFeasible`, `sdrObj_nonneg`,
  `weightedCFRObj_le_sdrObj`, `weightedCFRObj_le_sSup_sdrObj`: semidefinite relaxation
  `(P4-SDR)` `(17a)`–`(17c)` and upper bound over `{Ψ | SDRFeasible Ψ}`.
- `rankOne_sdr_tight`: exactness of `(P4-SDR)` whenever `Ψ` is feasible and `Ψ.rank ≤ 1`.
- `gaussianCandidate`, `integrable_vecMulVec_gaussianCandidate`,
  `integrable_quadForm_gaussianCandidate`, `gaussianRandomization_entrywise_expectation`,
  `gaussianRandomization_quadForm_expectation`, `unitModulusNormalize`: Gaussian randomization
  covariance identity `𝔼[v vᴴ] = Ψ` and expected objective identity `𝔼[vᴴ R v] = tr(R Ψ)` under
  Bochner integration for `δ ~ 𝒞𝒩(0, I)` (`properComplexGaussianMeasure 0 1`), plus unit-modulus
  normalization restoring `(9d)`.
- `DelaySearchSpace`, `delaySearchFinset`, `delaySearchSpace_nonempty`,
  `delaySearchSpace_finite`, `exists_isMaxOn_delaySearchSpace`,
  `ao_step_feasible_and_monotone`: finiteness and nonemptiness of the delay search space
  `𝒜` `(18b)`, existence of an optimal delay vector `τ̄^o` for `(P5)` `(18a)`–`(18b)`, and
  monotone rate improvement of one alternating optimization step in Algorithm 1.

## Source correspondence

- `bare_jrnl_comsoc.tex` Section IV-A: problem `(P2)` `(10a)`–`(10b)` and
  water-filling formula `(11)`.
- `bare_jrnl_comsoc.tex` Section IV-B: problem `(P3)` `(12a)`–`(12b)`, Jensen bound `(13)`,
  `(P3-UB)` `(14a)`–`(14b)`, `(P4)` `(15a)`–`(15b)`, `(P4-E)` `(16a)`–`(16b)`, `(P4-SDR)`
  `(17a)`–`(17c)`, Gaussian randomization (`lines 194–198`), `(P5)` `(18a)`–`(18b)`, and
  Algorithm 1.

## Formalization Notes

- In `(10b)` (`bare_jrnl_comsoc.tex` line 132), the constraint cross-reference prints the raw
  source labels `(13a), (13b)` [compiled `(9a), (9b)`] instead of `(9b), (9c)` for the transmit
  power budget and nonnegativity constraints (`PowerFeasible P p`).
- In `bare_jrnl_comsoc.tex` line 196, the Gaussian randomization candidate is written
  `φ_q = U diag(Λ^{1/2}) δ` without explicitly dividing each coordinate by `|φ_{q,i}|`; unit-
  modulus normalization (`unitModulusNormalize`) is required to enforce `(9d)`.
-/

public section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace Papers.arxiv_2110_09291

/-! ### Section IV-A: Water-Filling Power Allocation `(P2)` -/

section WaterfillingP2

/-- Effective per-subcarrier channel-to-noise-and-gap gain `g_n = |d_n|^2 / (Γ σ^2)`
corresponding to the inverse water-filling step in `bare_jrnl_comsoc.tex` eq. `(11)`. -/
noncomputable def subcarrierChannelGain {K M N : ℕ} (Γ σSq : ℝ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) (n : Fin N) : ℝ :=
  ‖subcarrierCFR L h φ τ n‖ ^ 2 / (Γ * σSq)

theorem subcarrierChannelGain_def {K M N : ℕ} (Γ σSq : ℝ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) (n : Fin N) :
    subcarrierChannelGain Γ σSq L h φ τ n =
      ‖subcarrierCFR L h φ τ n‖ ^ 2 / (Γ * σSq) := by
  rfl

@[simp, grind =]
theorem subcarrierChannelGain_apply {K M N : ℕ} (Γ σSq : ℝ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) (n : Fin N) :
    subcarrierChannelGain Γ σSq L h φ τ n =
      ‖subcarrierCFR L h φ τ n‖ ^ 2 / (Γ * σSq) := by
  rfl

/-- Strict positivity of `subcarrierChannelGain` whenever `Γ > 0`, `σ^2 > 0`, and `d_n ≠ 0`. -/
theorem subcarrierChannelGain_pos {K M N : ℕ} {Γ σSq : ℝ} (hΓ : 0 < Γ) (hσ : 0 < σSq)
    (L : Fin K → ℕ) (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) {n : Fin N}
    (hd : subcarrierCFR L h φ τ n ≠ 0) :
    0 < subcarrierChannelGain Γ σSq L h φ τ n := by
  rw [subcarrierChannelGain_apply]
  exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hd)) (mul_pos hΓ hσ)

/-- Closed-form scalar water-filling power allocation `p_n^o = max 0 (c - Γ σ^2 / dSq)`
(`bare_jrnl_comsoc.tex` eq. `(11)`). -/
noncomputable def waterfillingPower (c Γ σSq dSq : ℝ) : ℝ :=
  max 0 (c - Γ * σSq / dSq)

theorem waterfillingPower_def (c Γ σSq dSq : ℝ) :
    waterfillingPower c Γ σSq dSq = max 0 (c - Γ * σSq / dSq) := by
  rfl

@[simp, grind =]
theorem waterfillingPower_apply (c Γ σSq dSq : ℝ) :
    waterfillingPower c Γ σSq dSq = max 0 (c - Γ * σSq / dSq) := by
  rfl

/-- Nonnegativity of `waterfillingPower`. -/
theorem waterfillingPower_nonneg (c Γ σSq dSq : ℝ) :
    0 ≤ waterfillingPower c Γ σSq dSq :=
  le_max_left _ _

/-- Per-subcarrier water-filling power allocation vector `p^o` at cut-off threshold `c`
(`bare_jrnl_comsoc.tex` eq. `(11)`). -/
noncomputable def subcarrierWaterfillingAlloc {K M N : ℕ} (c Γ σSq : ℝ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) (n : Fin N) : ℝ :=
  waterfillingPower c Γ σSq (‖subcarrierCFR L h φ τ n‖ ^ 2)

theorem subcarrierWaterfillingAlloc_def {K M N : ℕ} (c Γ σSq : ℝ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    subcarrierWaterfillingAlloc c Γ σSq L h φ τ =
      fun n : Fin N ↦ waterfillingPower c Γ σSq (‖subcarrierCFR L h φ τ n‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem subcarrierWaterfillingAlloc_apply {K M N : ℕ} (c Γ σSq : ℝ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) (n : Fin N) :
    subcarrierWaterfillingAlloc c Γ σSq L h φ τ n =
      waterfillingPower c Γ σSq (‖subcarrierCFR L h φ τ n‖ ^ 2) := by
  rfl

/-- Nonnegativity of `subcarrierWaterfillingAlloc` on every subcarrier. -/
theorem subcarrierWaterfillingAlloc_nonneg {K M N : ℕ} (c Γ σSq : ℝ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) (n : Fin N) :
    0 ≤ subcarrierWaterfillingAlloc c Γ σSq L h φ τ n :=
  waterfillingPower_nonneg _ _ _ _

/-- Algebraic equivalence between `waterfillingPower c Γ σSq dSq` and
`Optimization.waterfillingAlloc` with unit weights `1`, channel gain `dSq / (Γ * σSq)`, and
dual water level `c⁻¹`. -/
theorem waterfillingPower_eq_waterfillingAlloc (c Γ σSq dSq : ℝ) :
    waterfillingPower c Γ σSq dSq =
      Optimization.waterfillingAlloc (fun _ : Unit ↦ (1 : ℝ))
        (fun _ : Unit ↦ dSq / (Γ * σSq)) (c⁻¹) () := by
  rw [waterfillingPower_apply, Optimization.waterfillingAlloc_apply]
  congr 1
  have h1 : (1 : ℝ) / c⁻¹ = c := by rw [one_div, inv_inv]
  have h2 : (1 : ℝ) / (dSq / (Γ * σSq)) = Γ * σSq / dSq :=
    one_div_div dSq (Γ * σSq)
  rw [h1, h2]

/-- Vector equivalence between `subcarrierWaterfillingAlloc c Γ σSq L h φ τ` and
`Optimization.waterfillingAlloc (fun _ ↦ 1) (subcarrierChannelGain Γ σSq L h φ τ) (c⁻¹)`. -/
theorem subcarrierWaterfillingAlloc_eq_waterfillingAlloc {K M N : ℕ} (c Γ σSq : ℝ)
    (L : Fin K → ℕ) (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    subcarrierWaterfillingAlloc c Γ σSq L h φ τ =
      Optimization.waterfillingAlloc (fun _ : Fin N ↦ (1 : ℝ))
        (subcarrierChannelGain Γ σSq L h φ τ) (c⁻¹) := by
  ext n
  simp [subcarrierWaterfillingAlloc_apply, subcarrierChannelGain_apply,
    Optimization.waterfillingAlloc_apply]

/-- Existence and uniqueness of the positive water-filling cut-off threshold `c > 0`
satisfying `∑ n, waterfillingPower c Γ σSq ‖d_n‖^2 = P` (`bare_jrnl_comsoc.tex` line 136). -/
theorem existsUnique_waterfillingThreshold {K M N : ℕ} (hN : 1 ≤ N)
    {P Γ σSq : ℝ} (hP : 0 < P) (hΓ : 0 < Γ) (hσ : 0 < σSq)
    (L : Fin K → ℕ) (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ)
    (hd : ∀ n : Fin N, subcarrierCFR L h φ τ n ≠ 0) :
    ∃! c : ℝ, 0 < c ∧
      ∑ n : Fin N, subcarrierWaterfillingAlloc c Γ σSq L h φ τ n = P := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  let g : Fin N → ℝ := subcarrierChannelGain Γ σSq L h φ τ
  have hg : ∀ n ∈ (Finset.univ : Finset (Fin N)), 0 < g n :=
    fun n _ ↦ subcarrierChannelGain_pos hΓ hσ L h φ τ (hd n)
  obtain ⟨lam, ⟨hlam_pos, hlam_sum⟩, hlam_uniq⟩ :=
    Optimization.existsUnique_waterLevel (Finset.univ_nonempty (α := Fin N))
      (fun _ _ ↦ zero_lt_one) hg hP
  refine ⟨lam⁻¹, ⟨inv_pos.mpr hlam_pos, ?_⟩, fun c' ⟨hc'_pos, hc'_sum⟩ ↦ ?_⟩
  · rw [subcarrierWaterfillingAlloc_eq_waterfillingAlloc, inv_inv,
      Optimization.sum_waterfillingAlloc]
    exact hlam_sum
  · have htot' : Optimization.waterLevelTotal (fun _ : Fin N ↦ (1 : ℝ)) g
        Finset.univ (c'⁻¹) = P := by
      rw [← Optimization.sum_waterfillingAlloc,
        ← subcarrierWaterfillingAlloc_eq_waterfillingAlloc]
      exact hc'_sum
    have hinv_eq : c'⁻¹ = lam := hlam_uniq (c'⁻¹) ⟨inv_pos.mpr hc'_pos, htot'⟩
    calc c' = (c'⁻¹)⁻¹ := (inv_inv c').symm
      _ = lam⁻¹ := by rw [hinv_eq]

/-- Any water-filling allocation whose total power equals `P` satisfies `PowerFeasible P`. -/
theorem subcarrierWaterfillingAlloc_powerFeasible {K M N : ℕ} (c Γ σSq P : ℝ)
    (L : Fin K → ℕ) (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ)
    (hsum : ∑ n : Fin N, subcarrierWaterfillingAlloc c Γ σSq L h φ τ n = P) :
    PowerFeasible P (subcarrierWaterfillingAlloc (N := N) c Γ σSq L h φ τ) :=
  ⟨subcarrierWaterfillingAlloc_nonneg c Γ σSq L h φ τ, hsum.le⟩

private lemma problemP1Obj_eq_sum_logb_gain {K M N : ℕ} (Γ σSq : ℝ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (p : Fin N → ℝ) (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    problemP1Obj Γ σSq L h p φ τ =
      ∑ n ∈ (Finset.univ : Finset (Fin N)),
        (1 : ℝ) * Real.logb 2 (1 + subcarrierChannelGain Γ σSq L h φ τ n * p n) := by
  rw [problemP1Obj_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [one_mul, subcarrierChannelGain_apply, div_mul_eq_mul_div]

/-- Global optimality of the water-filling solution `p^o` `(11)` for the sum-rate objective
`(10a)` of problem `(P2)` over `{p | PowerFeasible P p}`. -/
theorem isMaxOn_problemP1Obj_waterfilling {K M N : ℕ} {c P Γ σSq : ℝ}
    (hc : 0 < c) (hΓ : 0 < Γ) (hσ : 0 < σSq)
    (L : Fin K → ℕ) (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ)
    (hd : ∀ n : Fin N, subcarrierCFR L h φ τ n ≠ 0)
    (hsum : ∑ n : Fin N, subcarrierWaterfillingAlloc c Γ σSq L h φ τ n = P) :
    IsMaxOn (fun p : Fin N → ℝ ↦ problemP1Obj Γ σSq L h p φ τ)
      {p : Fin N → ℝ | PowerFeasible P p}
      (subcarrierWaterfillingAlloc c Γ σSq L h φ τ) := by
  let g : Fin N → ℝ := subcarrierChannelGain Γ σSq L h φ τ
  have hg : ∀ n ∈ (Finset.univ : Finset (Fin N)), 0 < g n :=
    fun n _ ↦ subcarrierChannelGain_pos hΓ hσ L h φ τ (hd n)
  have hvec := subcarrierWaterfillingAlloc_eq_waterfillingAlloc (N := N) c Γ σSq L h φ τ
  have htot : Optimization.waterLevelTotal (fun _ : Fin N ↦ (1 : ℝ)) g
      Finset.univ (c⁻¹) = P := by
    rw [← Optimization.sum_waterfillingAlloc, ← hvec]
    exact hsum
  have hmax := Optimization.isMaxOn_waterfillingAlloc_logb
    (fun _ _ ↦ zero_lt_one) hg (inv_pos.mpr hc) htot
  intro p hp
  have hp' : p ∈ {q : Fin N → ℝ |
      (∀ n ∈ (Finset.univ : Finset (Fin N)), 0 ≤ q n) ∧
        ∑ n ∈ (Finset.univ : Finset (Fin N)), q n ≤ P} :=
    ⟨fun n _ ↦ hp.1 n, hp.2⟩
  have hle := hmax hp'
  change ∑ n ∈ (Finset.univ : Finset (Fin N)), (1 : ℝ) * Real.logb 2 (1 + g n * p n) ≤
      ∑ n ∈ (Finset.univ : Finset (Fin N)),
        (1 : ℝ) * Real.logb 2
          (1 + g n * Optimization.waterfillingAlloc (fun _ : Fin N ↦ (1 : ℝ)) g (c⁻¹) n) at hle
  rw [← hvec] at hle
  dsimp only [g] at hle
  change problemP1Obj Γ σSq L h p φ τ ≤
    problemP1Obj Γ σSq L h (subcarrierWaterfillingAlloc c Γ σSq L h φ τ) φ τ
  rw [problemP1Obj_eq_sum_logb_gain, problemP1Obj_eq_sum_logb_gain]
  exact hle

/-- Uniqueness of the global maximizer `p^o` `(11)` of `(10a)` over `{p | PowerFeasible P p}`. -/
theorem eq_of_isMaxOn_problemP1Obj_waterfilling {K M N : ℕ} {c P Γ σSq : ℝ}
    (hc : 0 < c) (hΓ : 0 < Γ) (hσ : 0 < σSq)
    (L : Fin K → ℕ) (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ)
    (hd : ∀ n : Fin N, subcarrierCFR L h φ τ n ≠ 0)
    (hsum : ∑ n : Fin N, subcarrierWaterfillingAlloc c Γ σSq L h φ τ n = P)
    {p : Fin N → ℝ} (hp : PowerFeasible P p)
    (hmax : IsMaxOn (fun q : Fin N → ℝ ↦ problemP1Obj Γ σSq L h q φ τ)
      {q : Fin N → ℝ | PowerFeasible P q} p) :
    p = subcarrierWaterfillingAlloc c Γ σSq L h φ τ := by
  let g : Fin N → ℝ := subcarrierChannelGain Γ σSq L h φ τ
  have hg : ∀ n ∈ (Finset.univ : Finset (Fin N)), 0 < g n :=
    fun n _ ↦ subcarrierChannelGain_pos hΓ hσ L h φ τ (hd n)
  have hvec := subcarrierWaterfillingAlloc_eq_waterfillingAlloc (N := N) c Γ σSq L h φ τ
  have htot : Optimization.waterLevelTotal (fun _ : Fin N ↦ (1 : ℝ)) g
      Finset.univ (c⁻¹) = P := by
    rw [← Optimization.sum_waterfillingAlloc, ← hvec]
    exact hsum
  have hp' : p ∈ {q : Fin N → ℝ |
      (∀ n ∈ (Finset.univ : Finset (Fin N)), 0 ≤ q n) ∧
        ∑ n ∈ (Finset.univ : Finset (Fin N)), q n ≤ P} :=
    ⟨fun n _ ↦ hp.1 n, hp.2⟩
  have heqOn := Optimization.eq_on_of_isMaxOn_waterfillingAlloc_logb
    (fun _ _ ↦ zero_lt_one) hg (inv_pos.mpr hc) htot hp' fun q hq ↦ by
      have hq' : PowerFeasible P q := ⟨fun n ↦ hq.1 n (Finset.mem_univ n), hq.2⟩
      have hle := hmax hq'
      simpa only [problemP1Obj_eq_sum_logb_gain] using hle
  rw [hvec]
  exact funext fun n ↦ heqOn (Finset.mem_univ n)

/-- Global optimality of `p^o` `(11)` for the OFDM achievable rate `achievableRate` `(8)`
over `{p | PowerFeasible P p}`. -/
theorem isMaxOn_achievableRate_waterfilling {K M N : ℕ} (Ncp : ℕ) {c P Γ σSq : ℝ}
    (hc : 0 < c) (hΓ : 0 < Γ) (hσ : 0 < σSq)
    (L : Fin K → ℕ) (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ)
    (hd : ∀ n : Fin N, subcarrierCFR L h φ τ n ≠ 0)
    (hsum : ∑ n : Fin N, subcarrierWaterfillingAlloc c Γ σSq L h φ τ n = P) :
    IsMaxOn (fun p : Fin N → ℝ ↦ achievableRate Ncp Γ σSq L h p φ τ)
      {p : Fin N → ℝ | PowerFeasible P p}
      (subcarrierWaterfillingAlloc c Γ σSq L h φ τ) := by
  intro p hp
  change achievableRate Ncp Γ σSq L h p φ τ ≤
    achievableRate Ncp Γ σSq L h (subcarrierWaterfillingAlloc c Γ σSq L h φ τ) φ τ
  rw [achievableRate_eq_inv_mul_problemP1Obj, achievableRate_eq_inv_mul_problemP1Obj]
  exact mul_le_mul_of_nonneg_left
    (isMaxOn_problemP1Obj_waterfilling hc hΓ hσ L h φ τ hd hsum hp)
    (inv_nonneg.mpr (by positivity))

/-- Uniqueness of the global maximizer `p^o` `(11)` of `achievableRate` over
`{p | PowerFeasible P p}` when `N ≥ 1`. -/
theorem eq_of_isMaxOn_achievableRate_waterfilling {K M N : ℕ} (hN : 1 ≤ N) (Ncp : ℕ)
    {c P Γ σSq : ℝ} (hc : 0 < c) (hΓ : 0 < Γ) (hσ : 0 < σSq)
    (L : Fin K → ℕ) (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ)
    (hd : ∀ n : Fin N, subcarrierCFR L h φ τ n ≠ 0)
    (hsum : ∑ n : Fin N, subcarrierWaterfillingAlloc c Γ σSq L h φ τ n = P)
    {p : Fin N → ℝ} (hp : PowerFeasible P p)
    (hmax : IsMaxOn (fun q : Fin N → ℝ ↦ achievableRate Ncp Γ σSq L h q φ τ)
      {q : Fin N → ℝ | PowerFeasible P q} p) :
    p = subcarrierWaterfillingAlloc c Γ σSq L h φ τ := by
  have hpos : (0 : ℝ) < (N + Ncp : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  refine eq_of_isMaxOn_problemP1Obj_waterfilling hc hΓ hσ L h φ τ hd hsum hp fun q hq ↦ ?_
  have hle : achievableRate Ncp Γ σSq L h q φ τ ≤ achievableRate Ncp Γ σSq L h p φ τ := hmax hq
  rw [achievableRate_eq_inv_mul_problemP1Obj, achievableRate_eq_inv_mul_problemP1Obj] at hle
  exact (mul_le_mul_iff_of_pos_left hpos).mp hle

end WaterfillingP2

/-! ### Section IV-B (Part 1): Jensen Upper Bound `(13)` and `(P3-UB)` -/

section JensenUpperBoundP3UB

/-- Weighted sum of squared subcarrier CFRs `∑_{n=0}^{N-1} |d_n|^2 p_n` appearing inside the
Jensen upper bound `(13)` and as the objective `(14a)` / `(15a)` of `(P3-UB)` and `(P4)`. -/
noncomputable def weightedCFRObj {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (p : Fin N → ℝ) (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) : ℝ :=
  ∑ n : Fin N, ‖subcarrierCFR L h φ τ n‖ ^ 2 * p n

theorem weightedCFRObj_def {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (p : Fin N → ℝ) (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    weightedCFRObj L h p φ τ = ∑ n : Fin N, ‖subcarrierCFR L h φ τ n‖ ^ 2 * p n := by
  rfl

/-- Nonnegativity of `weightedCFRObj` under nonnegative transmit powers. -/
theorem weightedCFRObj_nonneg {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    {p : Fin N → ℝ} (hp : ∀ n : Fin N, 0 ≤ p n)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    0 ≤ weightedCFRObj L h p φ τ :=
  Finset.sum_nonneg fun n _ ↦ mul_nonneg (sq_nonneg _) (hp n)

/-- Jensen upper bound `(N / (N + N_CP)) * log_2(1 + (∑ n, |d_n|^2 p_n) / (N Γ σ^2))`
on the achievable OFDM rate (`bare_jrnl_comsoc.tex` eq. `(13)`). -/
noncomputable def jensenRateUpperBound {K M N : ℕ} (Ncp : ℕ) (Γ σSq : ℝ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (p : Fin N → ℝ) (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) : ℝ :=
  ((N : ℝ) / (N + Ncp : ℝ)) *
    Real.logb 2 (1 + weightedCFRObj L h p φ τ / ((N : ℝ) * Γ * σSq))

theorem jensenRateUpperBound_def {K M N : ℕ} (Ncp : ℕ) (Γ σSq : ℝ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (p : Fin N → ℝ) (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    jensenRateUpperBound Ncp Γ σSq L h p φ τ =
      ((N : ℝ) / (N + Ncp : ℝ)) *
        Real.logb 2 (1 + weightedCFRObj L h p φ τ / ((N : ℝ) * Γ * σSq)) := by
  rfl

/-- Jensen's inequality upper bound `(13)`: for `N ≥ 1`, `Γ > 0`, `σ^2 > 0`, and `p_n ≥ 0`,
`achievableRate Ncp Γ σSq L h p φ τ ≤ jensenRateUpperBound Ncp Γ σSq L h p φ τ`. -/
theorem achievableRate_le_jensenUpperBound {K M N : ℕ} (hN : 1 ≤ N) (Ncp : ℕ)
    {Γ σSq : ℝ} (hΓ : 0 < Γ) (hσ : 0 < σSq) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    {p : Fin N → ℝ} (hp : ∀ n : Fin N, 0 ≤ p n)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    achievableRate Ncp Γ σSq L h p φ τ ≤ jensenRateUpperBound Ncp Γ σSq L h p φ τ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let w : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
  let z : Fin N → ℝ := fun n ↦ 1 + ‖subcarrierCFR L h φ τ n‖ ^ 2 * p n / (Γ * σSq)
  have hw_nonneg : ∀ n ∈ (Finset.univ : Finset (Fin N)), 0 ≤ w n :=
    fun _ _ ↦ inv_nonneg.mpr hN_pos.le
  have hw_sum : ∑ n ∈ (Finset.univ : Finset (Fin N)), w n = 1 := by
    simp [w, Finset.sum_const, Fintype.card_fin, mul_inv_cancel₀ hN_ne]
  have hz_mem : ∀ n ∈ (Finset.univ : Finset (Fin N)), z n ∈ Set.Ioi (0 : ℝ) := by
    intro n _
    change 0 < 1 + ‖subcarrierCFR L h φ τ n‖ ^ 2 * p n / (Γ * σSq)
    have hterm : 0 ≤ ‖subcarrierCFR L h φ τ n‖ ^ 2 * p n / (Γ * σSq) :=
      div_nonneg (mul_nonneg (sq_nonneg _) (hp n)) (mul_pos hΓ hσ).le
    linarith
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum hw_nonneg hw_sum hz_mem
  simp only [smul_eq_mul] at hjensen
  have havg_eq : ∑ n ∈ (Finset.univ : Finset (Fin N)), w n * z n =
      1 + weightedCFRObj L h p φ τ / ((N : ℝ) * Γ * σSq) := by
    simp only [w, z, mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hN_ne]
    congr 1
    rw [← Finset.mul_sum, ← Finset.sum_div, weightedCFRObj_def]
    field_simp [hN_ne, hΓ.ne', hσ.ne']
  rw [havg_eq] at hjensen
  have hsum_log_le : ∑ n : Fin N, Real.log (z n) ≤
      (N : ℝ) * Real.log (1 + weightedCFRObj L h p φ τ / ((N : ℝ) * Γ * σSq)) := by
    have hmul := mul_le_mul_of_nonneg_left hjensen hN_pos.le
    rw [Finset.mul_sum] at hmul
    have hsimp : ∑ n : Fin N, (N : ℝ) * (w n * Real.log (z n)) = ∑ n : Fin N, Real.log (z n) :=
      Finset.sum_congr rfl fun n _ ↦ by
        dsimp only [w]
        rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
    rwa [hsimp] at hmul
  rw [achievableRate_def, jensenRateUpperBound_def]
  simp only [Real.logb, ← Finset.sum_div]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden_nonneg : 0 ≤ (N + Ncp : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
  have hdiv_le : (∑ n : Fin N, Real.log (z n)) / Real.log 2 ≤
      ((N : ℝ) * Real.log (1 + weightedCFRObj L h p φ τ / ((N : ℝ) * Γ * σSq))) / Real.log 2 :=
    div_le_div_of_nonneg_right hsum_log_le hlog2_pos.le
  calc (N + Ncp : ℝ)⁻¹ * ((∑ n : Fin N, Real.log (z n)) / Real.log 2)
    _ ≤ (N + Ncp : ℝ)⁻¹ *
          (((N : ℝ) * Real.log (1 + weightedCFRObj L h p φ τ / ((N : ℝ) * Γ * σSq))) /
            Real.log 2) :=
        mul_le_mul_of_nonneg_left hdiv_le hden_nonneg
    _ = ((N : ℝ) / (N + Ncp : ℝ)) *
          (Real.log (1 + weightedCFRObj L h p φ τ / ((N : ℝ) * Γ * σSq)) / Real.log 2) := by
        ring

/-- Monotonicity of the Jensen rate upper bound scalar wrapper
`x ↦ (N / (N + N_CP)) * log_2(1 + x / (N Γ σ^2))` for `x ≥ 0`. -/
private lemma jensenRateUpperBound_mono {N : ℕ} (hN : 1 ≤ N) (Ncp : ℕ)
    {Γ σSq x y : ℝ} (hΓ : 0 < Γ) (hσ : 0 < σSq) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ((N : ℝ) / (N + Ncp : ℝ)) * Real.logb 2 (1 + x / ((N : ℝ) * Γ * σSq)) ≤
      ((N : ℝ) / (N + Ncp : ℝ)) * Real.logb 2 (1 + y / ((N : ℝ) * Γ * σSq)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < (N : ℝ) * Γ * σSq := mul_pos (mul_pos hN_pos hΓ) hσ
  have hx1 : 0 < 1 + x / ((N : ℝ) * Γ * σSq) := by
    have : 0 ≤ x / ((N : ℝ) * Γ * σSq) := div_nonneg hx hden_pos.le
    linarith
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hN_pos.le (by positivity))
  exact Real.logb_le_logb_of_le one_lt_two hx1
    (add_le_add_right (div_le_div_of_nonneg_right hxy hden_pos.le) 1)

/-- Order equivalence between `jensenRateUpperBound` and `weightedCFRObj`, showing that
maximizing the Jensen upper bound `(13)` subject to `(9d)`–`(9f)` is equivalent to `(P3-UB)`
`(14a)`–`(14b)`. -/
theorem jensenRateUpperBound_le_iff_weightedCFRObj_le {K M N : ℕ} (hN : 1 ≤ N) (Ncp : ℕ)
    {Γ σSq : ℝ} (hΓ : 0 < Γ) (hσ : 0 < σSq) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    {p : Fin N → ℝ} (hp : ∀ n : Fin N, 0 ≤ p n)
    (φ₁ φ₂ : Fin K → Fin M → ℂ) (τ₁ τ₂ : Fin K → Fin M → ℕ) :
    jensenRateUpperBound Ncp Γ σSq L h p φ₁ τ₁ ≤
        jensenRateUpperBound Ncp Γ σSq L h p φ₂ τ₂ ↔
      weightedCFRObj L h p φ₁ τ₁ ≤ weightedCFRObj L h p φ₂ τ₂ := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ jensenRateUpperBound_mono hN Ncp hΓ hσ
    (weightedCFRObj_nonneg L h hp φ₁ τ₁) hle⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpref_pos : 0 < (N : ℝ) / (N + Ncp : ℝ) := div_pos hN_pos (by positivity)
  have hden_pos : 0 < (N : ℝ) * Γ * σSq := mul_pos (mul_pos hN_pos hΓ) hσ
  have hx1 : 0 < 1 + weightedCFRObj L h p φ₁ τ₁ / ((N : ℝ) * Γ * σSq) := by
    have : 0 ≤ weightedCFRObj L h p φ₁ τ₁ / ((N : ℝ) * Γ * σSq) :=
      div_nonneg (weightedCFRObj_nonneg L h hp φ₁ τ₁) hden_pos.le
    linarith
  have hx2 : 0 < 1 + weightedCFRObj L h p φ₂ τ₂ / ((N : ℝ) * Γ * σSq) := by
    have : 0 ≤ weightedCFRObj L h p φ₂ τ₂ / ((N : ℝ) * Γ * σSq) :=
      div_nonneg (weightedCFRObj_nonneg L h hp φ₂ τ₂) hden_pos.le
    linarith
  rw [jensenRateUpperBound_def, jensenRateUpperBound_def] at hle
  have hlog_le := (mul_le_mul_iff_of_pos_left hpref_pos).mp hle
  have harg_le := (Real.logb_le_logb one_lt_two hx1 hx2).mp hlog_le
  exact (div_le_div_iff_of_pos_right hden_pos).mp (by linarith)

/-- Equivalence of global maximizers for `jensenRateUpperBound` and `(P3-UB)` `weightedCFRObj`
on any feasible set `S` of RIS reflection and delay patterns. -/
theorem isMaxOn_jensenRateUpperBound_iff_weightedCFRObj {K M N : ℕ} (hN : 1 ≤ N) (Ncp : ℕ)
    {Γ σSq : ℝ} (hΓ : 0 < Γ) (hσ : 0 < σSq) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    {p : Fin N → ℝ} (hp : ∀ n : Fin N, 0 ≤ p n)
    (S : Set ((Fin K → Fin M → ℂ) × (Fin K → Fin M → ℕ)))
    (x : (Fin K → Fin M → ℂ) × (Fin K → Fin M → ℕ)) :
    IsMaxOn (fun q ↦ jensenRateUpperBound Ncp Γ σSq L h p q.1 q.2) S x ↔
      IsMaxOn (fun q ↦ weightedCFRObj L h p q.1 q.2) S x := by
  constructor
  · intro hmax y hy
    exact (jensenRateUpperBound_le_iff_weightedCFRObj_le hN Ncp hΓ hσ L h hp
      y.1 x.1 y.2 x.2).mp (hmax hy)
  · intro hmax y hy
    exact (jensenRateUpperBound_le_iff_weightedCFRObj_le hN Ncp hΓ hσ L h hp
      y.1 x.1 y.2 x.2).mpr (hmax hy)

end JensenUpperBoundP3UB

/-! ### Section IV-B (Part 2): Quadratic Form `(P4-E)` and SDR `(P4-SDR)` -/

section MatrixSDRP4

/-- Flatten the RIS reflection coefficient matrix `φ : Fin K → Fin M → ℂ` into a column vector
`φ : Fin K × Fin M → ℂ` (`bare_jrnl_comsoc.tex` eq. `(16a)`). -/
def reflectionVec {K M : ℕ} (φ : Fin K → Fin M → ℂ) : Fin K × Fin M → ℂ :=
  fun km ↦ φ km.1 km.2

@[simp, grind =]
theorem reflectionVec_apply {K M : ℕ} (φ : Fin K → Fin M → ℂ) (km : Fin K × Fin M) :
    reflectionVec φ km = φ km.1 km.2 := by
  rfl

/-- Reshape a vector `v : Fin K × Fin M → ℂ` back into per-RIS reflection coefficients
`Fin K → Fin M → ℂ`. -/
def unvecReflection {K M : ℕ} (v : Fin K × Fin M → ℂ) : Fin K → Fin M → ℂ :=
  fun k m ↦ v (k, m)

@[simp, grind =]
theorem unvecReflection_apply {K M : ℕ} (v : Fin K × Fin M → ℂ) (k : Fin K) (m : Fin M) :
    unvecReflection v k m = v (k, m) := by
  rfl

@[simp, grind =]
theorem reflectionVec_unvecReflection {K M : ℕ} (v : Fin K × Fin M → ℂ) :
    reflectionVec (unvecReflection v) = v := by
  rfl

@[simp, grind =]
theorem unvecReflection_reflectionVec {K M : ℕ} (φ : Fin K → Fin M → ℂ) :
    unvecReflection (reflectionVec φ) = φ := by
  rfl

/-- Quadratic form kernel matrix `R = Tᴴ Fᴴ P F T` in `(P4-SDR)` (`bare_jrnl_comsoc.tex`
eq. `(17a)`), where `T = shiftedChannelMatrix L h τ`, `F = dftMatrix N`, and
`P = Matrix.diagonal (fun n ↦ (p n : ℂ))`. -/
noncomputable def sdrSystemMatrix {K M N : ℕ} (p : Fin N → ℝ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (τ : Fin K → Fin M → ℕ) :
    Matrix (Fin K × Fin M) (Fin K × Fin M) ℂ :=
  (shiftedChannelMatrix (N := N) L h τ)ᴴ * (dftMatrix N)ᴴ *
    Matrix.diagonal (fun n : Fin N ↦ (p n : ℂ)) *
    dftMatrix N * shiftedChannelMatrix (N := N) L h τ

theorem sdrSystemMatrix_def {K M N : ℕ} (p : Fin N → ℝ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (τ : Fin K → Fin M → ℕ) :
    sdrSystemMatrix p L h τ =
      (shiftedChannelMatrix (N := N) L h τ)ᴴ * (dftMatrix N)ᴴ *
        Matrix.diagonal (fun n : Fin N ↦ (p n : ℂ)) *
        dftMatrix N * shiftedChannelMatrix (N := N) L h τ := by
  rfl

/-- Factor `A = P^{1/2} F T` used in `(16a)` `‖P^{1/2} F T φ‖^2` and proving `R = Aᴴ A ⪰ 0`. -/
noncomputable def halfPowerChannelMatrix {K M N : ℕ} (p : Fin N → ℝ) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (τ : Fin K → Fin M → ℕ) :
    Matrix (Fin N) (Fin K × Fin M) ℂ :=
  Matrix.diagonal (fun n : Fin N ↦ (Real.sqrt (p n) : ℂ)) *
    (dftMatrix N * shiftedChannelMatrix (N := N) L h τ)

private theorem conjTranspose_halfPowerChannelMatrix_mul_self {K M N : ℕ}
    {p : Fin N → ℝ} (hp : ∀ n : Fin N, 0 ≤ p n) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (τ : Fin K → Fin M → ℕ) :
    (halfPowerChannelMatrix p L h τ)ᴴ * halfPowerChannelMatrix p L h τ =
      sdrSystemMatrix p L h τ := by
  let FT := dftMatrix N * shiftedChannelMatrix (N := N) L h τ
  let D := Matrix.diagonal (fun n : Fin N ↦ (Real.sqrt (p n) : ℂ))
  have hD_conj : Dᴴ = D := by
    ext i j
    simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := fun h ↦ hij h.symm
      simp [hij, hji]
  have hDD : D * D = Matrix.diagonal (fun n : Fin N ↦ (p n : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun n ↦ ?_)
    have hsq : Real.sqrt (p n) * Real.sqrt (p n) = p n := Real.mul_self_sqrt (hp n)
    exact_mod_cast hsq
  calc (halfPowerChannelMatrix p L h τ)ᴴ * halfPowerChannelMatrix p L h τ
    _ = (FTᴴ * Dᴴ) * (D * FT) := by
        dsimp only [halfPowerChannelMatrix, FT, D]
        rw [Matrix.conjTranspose_mul]
    _ = FTᴴ * ((D * D) * FT) := by
        rw [hD_conj]
        simp only [Matrix.mul_assoc]
    _ = FTᴴ * (Matrix.diagonal (fun n : Fin N ↦ (p n : ℂ)) * FT) := by
        rw [hDD]
    _ = sdrSystemMatrix p L h τ := by
        dsimp only [sdrSystemMatrix, FT]
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]

/-- Positive semidefiniteness `R = Tᴴ Fᴴ P F T ⪰ 0` whenever `p_n ≥ 0` for all `n`. -/
theorem sdrSystemMatrix_posSemidef {K M N : ℕ} {p : Fin N → ℝ} (hp : ∀ n : Fin N, 0 ≤ p n)
    (L : Fin K → ℕ) (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (τ : Fin K → Fin M → ℕ) :
    (sdrSystemMatrix p L h τ).PosSemidef := by
  rw [← conjTranspose_halfPowerChannelMatrix_mul_self hp L h τ]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Hermiticity `Rᴴ = R` of `sdrSystemMatrix` whenever `p_n ≥ 0` for all `n`. -/
theorem sdrSystemMatrix_isHermitian {K M N : ℕ} {p : Fin N → ℝ} (hp : ∀ n : Fin N, 0 ≤ p n)
    (L : Fin K → ℕ) (h : (k : Fin K) → Fin M → Fin (L k) → ℂ) (τ : Fin K → Fin M → ℕ) :
    (sdrSystemMatrix p L h τ).IsHermitian :=
  (sdrSystemMatrix_posSemidef hp L h τ).isHermitian

/-- Equivalence between `(15a)` `∑ n, |d_n|^2 p_n` and the squared Euclidean norm
`‖P^{1/2} F T φ‖^2` in `(P4-E)` (`bare_jrnl_comsoc.tex` eq. `(16a)`) for `p_n ≥ 0`. -/
theorem weightedCFRObj_eq_sum_norm_sq_halfPower {K M N : ℕ} {p : Fin N → ℝ}
    (hp : ∀ n : Fin N, 0 ≤ p n) (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    weightedCFRObj L h p φ τ =
      ∑ n : Fin N, ‖(halfPowerChannelMatrix p L h τ *ᵥ reflectionVec φ) n‖ ^ 2 := by
  rw [weightedCFRObj_def]
  have hd_vec : (dftMatrix N * shiftedChannelMatrix L h τ) *ᵥ reflectionVec φ =
      subcarrierCFR L h φ τ :=
    (subcarrierCFR_eq_dft_mul_shiftedChannelMatrix L h φ τ).symm
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hmul : (halfPowerChannelMatrix p L h τ *ᵥ reflectionVec φ) n =
      (Real.sqrt (p n) : ℂ) * subcarrierCFR L h φ τ n := by
    calc (halfPowerChannelMatrix p L h τ *ᵥ reflectionVec φ) n
      _ = ((Matrix.diagonal fun k : Fin N ↦ (Real.sqrt (p k) : ℂ)) *ᵥ
            ((dftMatrix N * shiftedChannelMatrix L h τ) *ᵥ reflectionVec φ)) n := by
          rw [halfPowerChannelMatrix, Matrix.mulVec_mulVec]
      _ = ((Matrix.diagonal fun k : Fin N ↦ (Real.sqrt (p k) : ℂ)) *ᵥ
            subcarrierCFR L h φ τ) n := by rw [hd_vec]
      _ = (Real.sqrt (p n) : ℂ) * subcarrierCFR L h φ τ n := by
          simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  rw [hmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (hp n), mul_comm]

/-- Exact quadratic-form identity `∑ n, |d_n|^2 p_n = (φᴴ R φ).re` (`bare_jrnl_comsoc.tex`
eqs. `(15a)`–`(17a)`). -/
theorem weightedCFRObj_eq_quadForm {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (p : Fin N → ℝ) (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    weightedCFRObj L h p φ τ =
      (star (reflectionVec φ) ⬝ᵥ
        (sdrSystemMatrix p L h τ *ᵥ reflectionVec φ)).re := by
  let FT := dftMatrix N * shiftedChannelMatrix (N := N) L h τ
  let P := Matrix.diagonal (fun n : Fin N ↦ (p n : ℂ))
  let v := reflectionVec φ
  have hR : sdrSystemMatrix p L h τ = FTᴴ * (P * FT) := by
    dsimp only [sdrSystemMatrix, FT, P]
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hd : FT *ᵥ v = subcarrierCFR L h φ τ :=
    (subcarrierCFR_eq_dft_mul_shiftedChannelMatrix L h φ τ).symm
  have hassoc : (P * FT) *ᵥ v = P *ᵥ (FT *ᵥ v) := (Matrix.mulVec_mulVec v P FT).symm
  have hdot : star v ⬝ᵥ (sdrSystemMatrix p L h τ *ᵥ v) =
      star (subcarrierCFR L h φ τ) ⬝ᵥ (P *ᵥ subcarrierCFR L h φ τ) := by
    calc star v ⬝ᵥ (sdrSystemMatrix p L h τ *ᵥ v)
      _ = star v ⬝ᵥ ((FTᴴ * (P * FT)) *ᵥ v) := by rw [hR]
      _ = star v ⬝ᵥ (FTᴴ *ᵥ ((P * FT) *ᵥ v)) := by rw [Matrix.mulVec_mulVec]
      _ = (star v ᵥ* FTᴴ) ⬝ᵥ ((P * FT) *ᵥ v) :=
          Matrix.dotProduct_mulVec (star v) FTᴴ ((P * FT) *ᵥ v)
      _ = star (FT *ᵥ v) ⬝ᵥ ((P * FT) *ᵥ v) := by rw [Matrix.star_mulVec]
      _ = star (FT *ᵥ v) ⬝ᵥ (P *ᵥ (FT *ᵥ v)) := by rw [hassoc]
      _ = star (subcarrierCFR L h φ τ) ⬝ᵥ (P *ᵥ subcarrierCFR L h φ τ) := by rw [hd]
  rw [hdot, weightedCFRObj_def, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hPn : (P *ᵥ subcarrierCFR L h φ τ) n = (p n : ℂ) * subcarrierCFR L h φ τ n := by
    simp [P, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  rw [Pi.star_apply, hPn]
  have hconj : star (subcarrierCFR L h φ τ n) * subcarrierCFR L h φ τ n =
      ((‖subcarrierCFR L h φ τ n‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hrearrange : star (subcarrierCFR L h φ τ n) * ((p n : ℂ) * subcarrierCFR L h φ τ n) =
      ((‖subcarrierCFR L h φ τ n‖ ^ 2 * p n : ℝ) : ℂ) := by
    calc star (subcarrierCFR L h φ τ n) * ((p n : ℂ) * subcarrierCFR L h φ τ n)
      _ = (star (subcarrierCFR L h φ τ n) * subcarrierCFR L h φ τ n) * (p n : ℂ) := by ring
      _ = ((‖subcarrierCFR L h φ τ n‖ ^ 2 : ℝ) : ℂ) * (p n : ℂ) := by rw [hconj]
      _ = ((‖subcarrierCFR L h φ τ n‖ ^ 2 * p n : ℝ) : ℂ) := by push_cast; ring
  rw [hrearrange, Complex.ofReal_re]

/-- General trace-quadratic identity `vᴴ R v = tr(R (v vᴴ))` over `ℂ`. -/
theorem dotProduct_mulVec_eq_trace_mul_vecMulVec {ι : Type*} [Fintype ι]
    (R : Matrix ι ι ℂ) (v : ι → ℂ) :
    star v ⬝ᵥ (R *ᵥ v) = (R * Matrix.vecMulVec v (star v)).trace := by
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Exact trace reformulation `∑ n, |d_n|^2 p_n = Re(tr(R (φ φᴴ)))` linking `(P4-E)` `(16a)`
and `(P4-SDR)` `(17a)`. -/
theorem quadForm_eq_trace_vecMulVec {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (p : Fin N → ℝ) (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    weightedCFRObj L h p φ τ =
      (sdrSystemMatrix p L h τ *
        Matrix.vecMulVec (reflectionVec φ) (star (reflectionVec φ))).trace.re := by
  rw [weightedCFRObj_eq_quadForm, dotProduct_mulVec_eq_trace_mul_vecMulVec]

/-- Semidefinite relaxation feasible set `(17b)`–`(17c)` of `(P4-SDR)`: positive semidefinite
Hermitian matrices `Ψ ⪰ 0` with unit diagonal entries `Ψ i i = 1`. -/
def SDRFeasible {ι : Type*} (Ψ : Matrix ι ι ℂ) : Prop :=
  Ψ.PosSemidef ∧ ∀ i : ι, Ψ i i = 1

@[grind =]
theorem sdrFeasible_iff {ι : Type*} (Ψ : Matrix ι ι ℂ) :
    SDRFeasible Ψ ↔ Ψ.PosSemidef ∧ ∀ i : ι, Ψ i i = 1 :=
  Iff.rfl

/-- Objective function `Re(tr(R Ψ))` of `(P4-SDR)` (`bare_jrnl_comsoc.tex` eq. `(17a)`). -/
noncomputable def sdrObj {ι : Type*} [Fintype ι] (R Ψ : Matrix ι ι ℂ) : ℝ :=
  (R * Ψ).trace.re

theorem sdrObj_def {ι : Type*} [Fintype ι] (R Ψ : Matrix ι ι ℂ) :
    sdrObj R Ψ = (R * Ψ).trace.re := by
  rfl

/-- Every rank-one outer product `v vᴴ` over `ℂ` is positive semidefinite. -/
theorem posSemidef_vecMulVec_self_star {ι : Type*} (v : ι → ℂ) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  let A : Matrix Unit ι ℂ := fun _ j ↦ star (v j)
  have hA : Aᴴ * A = Matrix.vecMulVec v (star v) := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_unique]
    change star (A () i) * A () j = v i * star (v j)
    simp [A]
  rw [← hA]
  exact Matrix.posSemidef_conjTranspose_mul_self A

/-- Lifting any unit-modulus RIS reflection vector `φ` (`ReflectionFeasible φ`) to
`Ψ = φ φᴴ` yields a feasible point of `(P4-SDR)`. -/
theorem vecMulVec_mem_sdrFeasible {K M : ℕ} {φ : Fin K → Fin M → ℂ}
    (hφ : ReflectionFeasible φ) :
    SDRFeasible (Matrix.vecMulVec (reflectionVec φ) (star (reflectionVec φ))) := by
  refine ⟨posSemidef_vecMulVec_self_star (reflectionVec φ), fun km ↦ ?_⟩
  simp only [Matrix.vecMulVec_apply, reflectionVec_apply, Pi.star_apply]
  have hconj : φ km.1 km.2 * star (φ km.1 km.2) = ((‖φ km.1 km.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [hconj, hφ km.1 km.2, one_pow, Complex.ofReal_one]

/-- Nonnegativity of the `(P4-SDR)` objective `tr(R Ψ)` whenever `R ⪰ 0` and `Ψ ⪰ 0`. -/
theorem sdrObj_nonneg {ι : Type*} [Fintype ι] {R Ψ : Matrix ι ι ℂ}
    (hR : R.PosSemidef) (hΨ : Ψ.PosSemidef) :
    0 ≤ sdrObj R Ψ := by
  classical
  let U : Matrix ι ι ℂ := hΨ.isHermitian.eigenvectorUnitary
  let lam : ι → ℝ := hΨ.isHermitian.eigenvalues
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun k ↦ (lam k : ℂ))
  have hspec : Ψ = U * D * Uᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    simpa [U, D, lam, Function.comp_def] using hΨ.isHermitian.spectral_theorem
  have hUU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self hΨ.isHermitian.eigenvectorUnitary
  have hquad : ∀ (A : Matrix ι ι ℂ) (k : ι),
      (Uᴴ * A * U) k k = star (fun i ↦ U i k) ⬝ᵥ (A *ᵥ (fun i ↦ U i k)) := by
    intro A k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
      Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hlam_nn : ∀ k : ι, 0 ≤ lam k := by
    intro k
    have hdiag : (Uᴴ * Ψ * U) k k = (lam k : ℂ) := by
      calc (Uᴴ * Ψ * U) k k
        _ = (Uᴴ * (U * D * Uᴴ) * U) k k := by rw [hspec]
        _ = ((Uᴴ * U) * D * (Uᴴ * U)) k k := by simp only [Matrix.mul_assoc]
        _ = D k k := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
        _ = (lam k : ℂ) := by simp [D]
    have hnn := hΨ.re_dotProduct_nonneg (fun i ↦ U i k)
    rw [← hquad Ψ k, hdiag] at hnn
    change 0 ≤ ((lam k : ℂ)).re at hnn
    rw [Complex.ofReal_re] at hnn
    exact hnn
  have hR_nn : ∀ k : ι, 0 ≤ ((Uᴴ * R * U) k k).re := by
    intro k
    rw [hquad R k]
    exact hR.re_dotProduct_nonneg (fun i ↦ U i k)
  have htr : (R * Ψ).trace = ∑ k : ι, (Uᴴ * R * U) k k * (lam k : ℂ) := by
    calc (R * Ψ).trace
      _ = (R * (U * D * Uᴴ)).trace := by rw [hspec]
      _ = ((R * U * D) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (R * U * D)).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * R * U) * D).trace := by simp only [Matrix.mul_assoc]
      _ = ∑ k : ι, ((Uᴴ * R * U) * D) k k := rfl
      _ = ∑ k : ι, (Uᴴ * R * U) k k * (lam k : ℂ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [D, Matrix.mul_diagonal]
  rw [sdrObj_def, htr, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  simpa [Complex.mul_re] using mul_nonneg (hR_nn k) (hlam_nn k)

/-- Exact lift equality `weightedCFRObj L h p φ τ = sdrObj R (φ φᴴ)` for any `φ`. -/
theorem weightedCFRObj_eq_sdrObj_vecMulVec {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (p : Fin N → ℝ) (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ) :
    weightedCFRObj L h p φ τ =
      sdrObj (sdrSystemMatrix p L h τ)
        (Matrix.vecMulVec (reflectionVec φ) (star (reflectionVec φ))) :=
  quadForm_eq_trace_vecMulVec L h p φ τ

/-- Any `(P4-SDR)` maximizer `Ψ^o` upper-bounds the `(P4-E)` objective of every
unit-modulus reflection vector `φ`. -/
theorem weightedCFRObj_le_sdrObj {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (p : Fin N → ℝ) (τ : Fin K → Fin M → ℕ)
    {ΨOpt : Matrix (Fin K × Fin M) (Fin K × Fin M) ℂ}
    (hmax : IsMaxOn (sdrObj (sdrSystemMatrix p L h τ))
      {Ψ | SDRFeasible Ψ} ΨOpt)
    {φ : Fin K → Fin M → ℂ} (hφ : ReflectionFeasible φ) :
    weightedCFRObj L h p φ τ ≤ sdrObj (sdrSystemMatrix p L h τ) ΨOpt := by
  rw [weightedCFRObj_eq_sdrObj_vecMulVec]
  exact hmax (vecMulVec_mem_sdrFeasible hφ)

/-- Off-diagonal entry bound `‖Ψ i j‖ ≤ 1` for any positive semidefinite matrix with unit
diagonal `Ψ i i = 1`, obtained from nonnegativity of the `2 × 2` quadratic form on
`e_i + u e_j`. -/
private lemma norm_entry_le_one_of_sdrFeasible {ι : Type*} [Finite ι]
    {Ψ : Matrix ι ι ℂ} (hΨ : SDRFeasible Ψ) (i j : ι) :
    ‖Ψ i j‖ ≤ 1 := by
  classical
  let _ := Fintype.ofFinite ι
  by_cases hij : i = j
  · subst hij; simp [hΨ.2 i]
  · by_cases hzero : Ψ i j = 0
    · simp [hzero]
    · let u : ℂ := -star (Ψ i j) / (‖Ψ i j‖ : ℂ)
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_div, norm_neg, norm_star, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hzero)]
      let x : ι → ℂ := fun k ↦ (if k = i then (1 : ℂ) else 0) + (if k = j then u else 0)
      have hquad := hΨ.1.re_dotProduct_nonneg x
      have hji : Ψ j i = star (Ψ i j) := by
        have h : Ψᴴ j i = Ψ j i := congrArg (fun M : Matrix ι ι ℂ ↦ M j i) hΨ.1.isHermitian.eq
        simpa [Matrix.conjTranspose_apply] using h.symm
      have hmulVec_x : ∀ r : ι, (Ψ *ᵥ x) r = Ψ r i + Ψ r j * u := by
        intro r
        simp only [Matrix.mulVec, dotProduct, x, mul_add, mul_ite, mul_one, mul_zero,
          Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hdot : star x ⬝ᵥ (Ψ *ᵥ x) = Ψ i i + Ψ i j * u + star u * Ψ j i + star u * Ψ j j * u := by
        simp only [dotProduct, Pi.star_apply, hmulVec_x, x, star_add]
        have hst_i : ∀ k : ι, star (if k = i then (1 : ℂ) else 0) = if k = i then 1 else 0 := by
          intro k; split_ifs <;> simp
        have hst_j : ∀ k : ι, star (if k = j then u else 0) = if k = j then star u else 0 := by
          intro k; split_ifs <;> simp
        simp only [hst_i, hst_j, add_mul, ite_mul, one_mul, zero_mul,
          Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have hterm1 : (Ψ i j * u).re = -‖Ψ i j‖ := by
        have hmul : Ψ i j * u = -((‖Ψ i j‖ : ℂ)) := by
          dsimp only [u]
          have hconj : Ψ i j * star (Ψ i j) = ((‖Ψ i j‖ ^ 2 : ℝ) : ℂ) := by
            rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
          calc Ψ i j * (-star (Ψ i j) / (‖Ψ i j‖ : ℂ))
            _ = -(Ψ i j * star (Ψ i j)) / (‖Ψ i j‖ : ℂ) := by ring
            _ = -((‖Ψ i j‖ ^ 2 : ℝ) : ℂ) / (‖Ψ i j‖ : ℂ) := by rw [hconj]
            _ = -((‖Ψ i j‖ : ℂ)) := by
                have hne : ((‖Ψ i j‖ : ℝ) : ℂ) ≠ 0 :=
                  Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzero)
                rw [sq, Complex.ofReal_mul]
                field_simp [hne]
        rw [hmul, Complex.neg_re, Complex.ofReal_re]
      have hterm2 : (star u * Ψ j i).re = -‖Ψ i j‖ := by
        have hst : star u * Ψ j i = star (Ψ i j * u) := by
          rw [star_mul, hji]
        rw [hst, Complex.star_def, Complex.conj_re, hterm1]
      have hterm3 : star u * Ψ j j * u = 1 := by
        rw [hΨ.2 j, mul_one, mul_comm (star u)]
        have hconj : u * star u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
        rw [hconj, hu_norm, one_pow, Complex.ofReal_one]
      rw [hdot, hΨ.2 i, hterm3] at hquad
      change ((1 : ℂ) + Ψ i j * u + star u * Ψ j i + 1).re ≥ 0 at hquad
      simp only [Complex.add_re, Complex.one_re, hterm1, hterm2] at hquad
      linarith

/-- Boundedness from above of `sdrObj R` on `{Ψ | SDRFeasible Ψ}`. -/
theorem bddAbove_sdrObj_image {ι : Type*} [Fintype ι] (R : Matrix ι ι ℂ) :
    BddAbove (sdrObj R '' {Ψ : Matrix ι ι ℂ | SDRFeasible Ψ}) := by
  refine ⟨∑ i : ι, ∑ j : ι, ‖R i j‖, ?_⟩
  rintro _ ⟨Ψ, hΨ, rfl⟩
  simp only [sdrObj_def, Matrix.trace, Matrix.diag, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc (R i j * Ψ j i).re
    _ ≤ ‖R i j * Ψ j i‖ := Complex.re_le_norm _
    _ = ‖R i j‖ * ‖Ψ j i‖ := norm_mul _ _
    _ ≤ ‖R i j‖ * 1 := mul_le_mul_of_nonneg_left (norm_entry_le_one_of_sdrFeasible hΨ j i)
        (norm_nonneg _)
    _ = ‖R i j‖ := mul_one _

/-- **SDR Upper Bound Theorem**: for every unit-modulus reflection pattern `φ`,
`weightedCFRObj L h p φ τ` is bounded above by the `(P4-SDR)` supremum over
`{Ψ | SDRFeasible Ψ}` (`bare_jrnl_comsoc.tex` line 196). -/
theorem weightedCFRObj_le_sSup_sdrObj {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (p : Fin N → ℝ) (φ : Fin K → Fin M → ℂ) (τ : Fin K → Fin M → ℕ)
    (hφ : ReflectionFeasible φ) :
    weightedCFRObj L h p φ τ ≤
      sSup (sdrObj (sdrSystemMatrix p L h τ) '' {Ψ | SDRFeasible Ψ}) := by
  rw [weightedCFRObj_eq_sdrObj_vecMulVec]
  exact le_csSup (bddAbove_sdrObj_image _) ⟨_, vecMulVec_mem_sdrFeasible hφ, rfl⟩

/-- Any positive semidefinite complex matrix `Ψ` with unit diagonal `Ψ i i = 1` and
`Ψ.rank ≤ 1` factors as `Matrix.vecMulVec v (star v)` for a vector `v` with `‖v i‖ = 1` for
all `i`. -/
theorem rankOne_posSemidef_unitDiag_exists_vecMulVec {ι : Type*} [Fintype ι]
    {Ψ : Matrix ι ι ℂ} (hΨ : SDRFeasible Ψ) (hrank : Ψ.rank ≤ 1) :
    ∃ v : ι → ℂ, (∀ i : ι, ‖v i‖ = 1) ∧ Matrix.vecMulVec v (star v) = Ψ := by
  obtain ⟨a, b, hab⟩ := Matrix.rank_le_one_iff_exists_vecMulVec.mp hrank
  rcases isEmpty_or_nonempty ι with hempty | ⟨⟨i₀⟩⟩
  · refine ⟨fun _ ↦ 1, fun i ↦ isEmptyElim i, ?_⟩
    ext i; exact isEmptyElim i
  · have ha_ne : ∀ i : ι, a i ≠ 0 := by
      intro i hai
      have h1 : Ψ i i = 1 := hΨ.2 i
      rw [hab, Matrix.vecMulVec_apply, hai, zero_mul] at h1
      exact zero_ne_one h1
    have hb_eq : ∀ i : ι, b i = (a i)⁻¹ := by
      intro i
      have h1 : a i * b i = 1 := by simpa [hab, Matrix.vecMulVec_apply] using hΨ.2 i
      exact eq_inv_of_mul_eq_one_right h1
    have hnorm_eq : ∀ i j : ι, ‖a i‖ = ‖a j‖ := by
      intro i j
      have hherm : star (Ψ j i) = Ψ i j := by
        have h : Ψᴴ i j = Ψ i j := congrArg (fun M : Matrix ι ι ℂ ↦ M i j) hΨ.1.isHermitian.eq
        simpa [Matrix.conjTranspose_apply] using h
      rw [hab, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, star_mul,
        hb_eq i, hb_eq j, star_inv₀] at hherm
      have hmul : star (a j) * a j = a i * star (a i) := by
        have h1 : ((star (a i))⁻¹ * star (a j)) * (star (a i) * a j) =
            (a i * (a j)⁻¹) * (star (a i) * a j) :=
          congrArg (· * (star (a i) * a j)) hherm
        have hsi : star (a i) ≠ 0 := star_ne_zero.mpr (ha_ne i)
        have haj : a j ≠ 0 := ha_ne j
        calc star (a j) * a j
          _ = ((star (a i))⁻¹ * star (a j)) * (star (a i) * a j) := by
              field_simp [hsi]
          _ = (a i * (a j)⁻¹) * (star (a i) * a j) := h1
          _ = a i * star (a i) := by
              field_simp [haj]
      have hsq : ‖a j‖ ^ 2 = ‖a i‖ ^ 2 := by
        have h1 : ((‖a j‖ ^ 2 : ℝ) : ℂ) = ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.mul_conj']
          simpa [RCLike.star_def] using hmul
        exact Complex.ofReal_injective h1
      nlinarith [norm_nonneg (a i), norm_nonneg (a j)]
    let r : ℝ := ‖a i₀‖
    have hr_pos : 0 < r := norm_pos_iff.mpr (ha_ne i₀)
    let v : ι → ℂ := fun i ↦ a i / (r : ℂ)
    refine ⟨v, fun i ↦ ?_, ?_⟩
    · dsimp only [v]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hnorm_eq i i₀,
        div_self hr_pos.ne']
    · ext i j
      rw [Matrix.vecMulVec_apply, hab, Matrix.vecMulVec_apply, hb_eq j, Pi.star_apply]
      dsimp only [v]
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
      have hr_sq : ((r : ℂ) * (r : ℂ)) = a j * star (a j) := by
        have h1 : r ^ 2 = ‖a j‖ ^ 2 := by rw [hnorm_eq j i₀]
        have h2 : ((r ^ 2 : ℝ) : ℂ) = ((‖a j‖ ^ 2 : ℝ) : ℂ) := congrArg _ h1
        rw [Complex.ofReal_pow, Complex.ofReal_pow, sq, ← Complex.mul_conj',
          ← RCLike.star_def] at h2
        exact h2
      have haj_ne : a j ≠ 0 := ha_ne j
      calc (a i / (r : ℂ)) * (star (a j) / (r : ℂ))
        _ = (a i * star (a j)) / ((r : ℂ) * (r : ℂ)) := by ring
        _ = (a i * star (a j)) / (a j * star (a j)) := by rw [hr_sq]
        _ = a i * (a j)⁻¹ := by
            have hsj : star (a j) ≠ 0 := star_ne_zero.mpr haj_ne
            field_simp [haj_ne, hsj]

/-- **Rank-1 Tightness Theorem**: if `Ψ` is feasible for `(P4-SDR)` and `Ψ.rank ≤ 1`, then
there exists a unit-modulus RIS reflection vector `φ` (`ReflectionFeasible φ`) such that
`φ φᴴ = Ψ` and `weightedCFRObj L h p φ τ = sdrObj (sdrSystemMatrix p L h τ) Ψ`
(`bare_jrnl_comsoc.tex` lines 194–196). -/
theorem rankOne_sdr_tight {K M N : ℕ} (L : Fin K → ℕ)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (p : Fin N → ℝ) (τ : Fin K → Fin M → ℕ)
    {Ψ : Matrix (Fin K × Fin M) (Fin K × Fin M) ℂ}
    (hΨ : SDRFeasible Ψ) (hrank : Ψ.rank ≤ 1) :
    ∃ φ : Fin K → Fin M → ℂ,
      ReflectionFeasible φ ∧
      Matrix.vecMulVec (reflectionVec φ) (star (reflectionVec φ)) = Ψ ∧
      weightedCFRObj L h p φ τ = sdrObj (sdrSystemMatrix p L h τ) Ψ := by
  obtain ⟨v, hv_norm, hv_outer⟩ := rankOne_posSemidef_unitDiag_exists_vecMulVec hΨ hrank
  refine ⟨unvecReflection v, fun k m ↦ hv_norm (k, m), hv_outer, ?_⟩
  rw [weightedCFRObj_eq_sdrObj_vecMulVec, reflectionVec_unvecReflection, hv_outer]

end MatrixSDRP4

/-! ### Section IV-B (Part 3): Gaussian Randomization Expected Value Identity -/

section GaussianRandomization

open MeasureTheory ProbabilityTheory

/-- Gaussian randomization candidate vector `v = U diag(Λ^{1/2}) δ` (`bare_jrnl_comsoc.tex`
line 196). -/
noncomputable def gaussianCandidate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (lam : ι → ℝ) (δ : ι → ℂ) : ι → ℂ :=
  (U * Matrix.diagonal (fun r : ι ↦ (Real.sqrt (lam r) : ℂ))) *ᵥ δ

theorem gaussianCandidate_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (lam : ι → ℝ) (δ : ι → ℂ) :
    gaussianCandidate U lam δ =
      (U * Matrix.diagonal (fun r : ι ↦ (Real.sqrt (lam r) : ℂ))) *ᵥ δ := by
  rfl

/-- Entrywise expansion of `v vᴴ` for `v = U diag(Λ^{1/2}) δ`. -/
theorem vecMulVec_gaussianCandidate_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (lam : ι → ℝ) (δ : ι → ℂ) (i j : ι) :
    Matrix.vecMulVec (gaussianCandidate U lam δ) (star (gaussianCandidate U lam δ)) i j =
      ∑ r : ι, ∑ s : ι,
        ((U * Matrix.diagonal (fun q : ι ↦ (Real.sqrt (lam q) : ℂ))) i r *
          star ((U * Matrix.diagonal (fun q : ι ↦ (Real.sqrt (lam q) : ℂ))) j s)) *
        (δ r * star (δ s)) := by
  rw [Matrix.vecMulVec_apply, gaussianCandidate_def]
  dsimp only [Matrix.mulVec, dotProduct, Pi.star_apply]
  rw [star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [star_mul]
  ring

/-- Factorization `Ψ = (U diag(Λ^{1/2})) (U diag(Λ^{1/2}))ᴴ` when `Ψ = U diag(Λ) Uᴴ` with
nonnegative eigenvalues `0 ≤ lam r`. -/
theorem evd_factorization_eq_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ψ U : Matrix ι ι ℂ} {lam : ι → ℝ} (hlam : ∀ r : ι, 0 ≤ lam r)
    (hevd : Ψ = U * Matrix.diagonal (fun r : ι ↦ (lam r : ℂ)) * Uᴴ) :
    Ψ = (U * Matrix.diagonal (fun r : ι ↦ (Real.sqrt (lam r) : ℂ))) *
      (U * Matrix.diagonal (fun r : ι ↦ (Real.sqrt (lam r) : ℂ)))ᴴ := by
  let D := Matrix.diagonal (fun r : ι ↦ (Real.sqrt (lam r) : ℂ))
  have hD_conj : Dᴴ = D := by
    ext a b
    simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := fun h ↦ hab h.symm
      simp [hab, hba]
  have hDD : D * D = Matrix.diagonal (fun r : ι ↦ (lam r : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun r ↦ ?_)
    have hsq : Real.sqrt (lam r) * Real.sqrt (lam r) = lam r := Real.mul_self_sqrt (hlam r)
    exact_mod_cast hsq
  calc Ψ
    _ = U * (Matrix.diagonal (fun r : ι ↦ (lam r : ℂ)) * Uᴴ) := by
        rw [hevd, Matrix.mul_assoc]
    _ = U * ((D * D) * Uᴴ) := by rw [hDD]
    _ = (U * D) * (U * D)ᴴ := by
        rw [Matrix.conjTranspose_mul, hD_conj]
        simp only [Matrix.mul_assoc]

private lemma integrable_mul_conj_of_hasLaw_standardComplexGaussian
    {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} {δ : Ω → ι → ℂ}
    (hδ : HasLaw δ
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)) P)
    (r s : ι) :
    Integrable (fun ω ↦ δ ω r * star (δ ω s)) P := by
  have hint : Integrable (fun z : ι → ℂ ↦ z r * star (z s))
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)) := by
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure
        (0 : ι → ℂ) (1 : Matrix ι ι ℂ) r s
  exact hδ.integrable_fun_comp hint

private lemma integral_mul_conj_of_hasLaw_standardComplexGaussian
    {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} {δ : Ω → ι → ℂ}
    (hδ : HasLaw δ
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)) P)
    (r s : ι) :
    ∫ ω, δ ω r * star (δ ω s) ∂P = if r = s then 1 else 0 := by
  have hcont : Continuous (fun z : ι → ℂ ↦ z r * star (z s)) :=
    (continuous_apply r).mul (continuous_star.comp (continuous_apply s))
  change P[(fun z : ι → ℂ ↦ z r * star (z s)) ∘ δ] = if r = s then 1 else 0
  rw [hδ.integral_comp hcont.aestronglyMeasurable]
  have hcov : ∫ z : ι → ℂ, z r * star (z s)
      ∂TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ) =
      (1 : Matrix ι ι ℂ) r s := by
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
        (0 : ι → ℂ) Matrix.PosSemidef.one r s
  rw [hcov]
  simp [Matrix.one_apply]

private lemma integrable_finset_sum_aux {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset κ) {f : κ → Ω → ℂ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset κ) {f : κ → Ω → ℂ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Integrability of each entry `(v vᴴ)_{i,j}` for `v = U diag(Λ^{1/2}) δ` when
`δ ~ 𝒞𝒩(0, I)`. -/
theorem integrable_vecMulVec_gaussianCandidate {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {δ : Ω → ι → ℂ}
    (hδ : HasLaw δ
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)) P)
    (U : Matrix ι ι ℂ) (lam : ι → ℝ) (i j : ι) :
    Integrable (fun ω ↦ Matrix.vecMulVec (gaussianCandidate U lam (δ ω))
      (star (gaussianCandidate U lam (δ ω))) i j) P := by
  let B := U * Matrix.diagonal (fun q : ι ↦ (Real.sqrt (lam q) : ℂ))
  have hfun : (fun ω ↦ Matrix.vecMulVec (gaussianCandidate U lam (δ ω))
      (star (gaussianCandidate U lam (δ ω))) i j) =
      fun ω ↦ ∑ r : ι, ∑ s : ι, (B i r * star (B j s)) * (δ ω r * star (δ ω s)) := by
    ext ω
    exact vecMulVec_gaussianCandidate_apply U lam (δ ω) i j
  rw [hfun]
  refine integrable_finset_sum_aux _ fun r _ ↦ integrable_finset_sum_aux _ fun s _ ↦ ?_
  exact (integrable_mul_conj_of_hasLaw_standardComplexGaussian hδ r s).const_mul _

/-- Integrability of the quadratic form `vᴴ R v` for `v = U diag(Λ^{1/2}) δ` when
`δ ~ 𝒞𝒩(0, I)`. -/
theorem integrable_quadForm_gaussianCandidate {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {δ : Ω → ι → ℂ}
    (hδ : HasLaw δ
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)) P)
    (R U : Matrix ι ι ℂ) (lam : ι → ℝ) :
    Integrable (fun ω ↦ star (gaussianCandidate U lam (δ ω)) ⬝ᵥ
      (R *ᵥ gaussianCandidate U lam (δ ω))) P := by
  have hfun : (fun ω ↦ star (gaussianCandidate U lam (δ ω)) ⬝ᵥ
      (R *ᵥ gaussianCandidate U lam (δ ω))) =
      fun ω ↦ ∑ i : ι, ∑ j : ι,
        R i j * Matrix.vecMulVec (gaussianCandidate U lam (δ ω))
          (star (gaussianCandidate U lam (δ ω))) j i := by
    ext ω
    rw [dotProduct_mulVec_eq_trace_mul_vecMulVec]
    change ∑ i : ι, (R * Matrix.vecMulVec (gaussianCandidate U lam (δ ω))
      (star (gaussianCandidate U lam (δ ω)))) i i = _
    simp only [Matrix.mul_apply]
  rw [hfun]
  refine integrable_finset_sum_aux _ fun i _ ↦ integrable_finset_sum_aux _ fun j _ ↦ ?_
  exact (integrable_vecMulVec_gaussianCandidate hδ U lam j i).const_mul _

/-- **Gaussian Randomization Covariance Identity**: when `δ ~ 𝒞𝒩(0, I)`
(`HasLaw δ (properComplexGaussianMeasure 0 1) P`) and `Ψ = U diag(Λ) Uᴴ` (`0 ≤ lam r`),
the Bochner expectation of `v vᴴ` for `v = U diag(Λ^{1/2}) δ` satisfies `𝔼[(v vᴴ)_{i,j}] = Ψ_{i,j}`
(`bare_jrnl_comsoc.tex` lines 196–198). -/
theorem gaussianRandomization_entrywise_expectation {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {δ : Ω → ι → ℂ}
    (hδ : HasLaw δ
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)) P)
    {Ψ U : Matrix ι ι ℂ} {lam : ι → ℝ} (hlam : ∀ r : ι, 0 ≤ lam r)
    (hevd : Ψ = U * Matrix.diagonal (fun r : ι ↦ (lam r : ℂ)) * Uᴴ)
    (i j : ι) :
    ∫ ω, Matrix.vecMulVec (gaussianCandidate U lam (δ ω))
      (star (gaussianCandidate U lam (δ ω))) i j ∂P = Ψ i j := by
  let B := U * Matrix.diagonal (fun q : ι ↦ (Real.sqrt (lam q) : ℂ))
  have hfun : (fun ω ↦ Matrix.vecMulVec (gaussianCandidate U lam (δ ω))
      (star (gaussianCandidate U lam (δ ω))) i j) =
      fun ω ↦ ∑ r : ι, ∑ s : ι, (B i r * star (B j s)) * (δ ω r * star (δ ω s)) := by
    ext ω
    exact vecMulVec_gaussianCandidate_apply U lam (δ ω) i j
  rw [hfun, integral_finset_sum_aux _ fun r _ ↦ integrable_finset_sum_aux _ fun s _ ↦
    (integrable_mul_conj_of_hasLaw_standardComplexGaussian hδ r s).const_mul _]
  have hrow : ∀ r : ι,
      (∫ ω, (∑ s : ι, (B i r * star (B j s)) * (δ ω r * star (δ ω s))) ∂P) =
      B i r * star (B j r) := by
    intro r
    rw [integral_finset_sum_aux _ fun s _ ↦
      (integrable_mul_conj_of_hasLaw_standardComplexGaussian hδ r s).const_mul _]
    have hinner : ∀ s : ι,
        (∫ ω, (B i r * star (B j s)) * (δ ω r * star (δ ω s)) ∂P) =
        if s = r then B i r * star (B j r) else 0 := by
      intro s
      rw [integral_const_mul, integral_mul_conj_of_hasLaw_standardComplexGaussian hδ r s]
      by_cases hrs : r = s
      · subst hrs; simp
      · simp [hrs, Ne.symm hrs]
    simp_rw [hinner]
    simp
  simp_rw [hrow]
  have hfact := congr_fun (congr_fun (evd_factorization_eq_mul_conjTranspose hlam hevd) i) j
  rw [hfact, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [B, Matrix.conjTranspose_apply]

/-- Canonical-measure specialization of `gaussianRandomization_entrywise_expectation` on
`properComplexGaussianMeasure 0 1`. -/
theorem gaussianRandomization_entrywise_expectation_measure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ψ U : Matrix ι ι ℂ} {lam : ι → ℝ} (hlam : ∀ r : ι, 0 ≤ lam r)
    (hevd : Ψ = U * Matrix.diagonal (fun r : ι ↦ (lam r : ℂ)) * Uᴴ)
    (i j : ι) :
    ∫ δ : ι → ℂ, Matrix.vecMulVec (gaussianCandidate U lam δ)
        (star (gaussianCandidate U lam δ)) i j
      ∂TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ) = Ψ i j :=
  gaussianRandomization_entrywise_expectation HasLaw.id hlam hevd i j

/-- **Gaussian Randomization Expected Value Identity**: when `δ ~ 𝒞𝒩(0, I)`
(`HasLaw δ (properComplexGaussianMeasure 0 1) P`) and `Ψ = U diag(Λ) Uᴴ` (`0 ≤ lam r`),
the Bochner expectation of the quadratic objective satisfies `𝔼[vᴴ R v] = tr(R Ψ)`
(`bare_jrnl_comsoc.tex` lines 196–198). -/
theorem gaussianRandomization_quadForm_expectation {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {δ : Ω → ι → ℂ}
    (hδ : HasLaw δ
      (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)) P)
    (R : Matrix ι ι ℂ) {Ψ U : Matrix ι ι ℂ} {lam : ι → ℝ} (hlam : ∀ r : ι, 0 ≤ lam r)
    (hevd : Ψ = U * Matrix.diagonal (fun r : ι ↦ (lam r : ℂ)) * Uᴴ) :
    ∫ ω, star (gaussianCandidate U lam (δ ω)) ⬝ᵥ
      (R *ᵥ gaussianCandidate U lam (δ ω)) ∂P = (R * Ψ).trace := by
  let f : ι → Ω → ℂ := fun i ω ↦ ∑ j : ι,
    R i j * Matrix.vecMulVec (gaussianCandidate U lam (δ ω))
      (star (gaussianCandidate U lam (δ ω))) j i
  have hfun : (fun ω ↦ star (gaussianCandidate U lam (δ ω)) ⬝ᵥ
      (R *ᵥ gaussianCandidate U lam (δ ω))) =
      fun ω ↦ ∑ i : ι, f i ω := by
    ext ω
    rw [dotProduct_mulVec_eq_trace_mul_vecMulVec]
    change ∑ i : ι, (R * Matrix.vecMulVec (gaussianCandidate U lam (δ ω))
      (star (gaussianCandidate U lam (δ ω)))) i i = _
    simp only [Matrix.mul_apply, f]
  have hf_int : ∀ i ∈ (Finset.univ : Finset ι), Integrable (f i) P := fun i _ ↦
    integrable_finset_sum_aux _ fun j _ ↦
      (integrable_vecMulVec_gaussianCandidate hδ U lam j i).const_mul _
  rw [hfun, integral_finset_sum_aux Finset.univ hf_int]
  have hinner : ∀ i : ι, (∫ ω, f i ω ∂P) = ∑ j : ι, R i j * Ψ j i := by
    intro i
    dsimp only [f]
    rw [integral_finset_sum_aux Finset.univ fun j _ ↦
      (integrable_vecMulVec_gaussianCandidate hδ U lam j i).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, gaussianRandomization_entrywise_expectation hδ hlam hevd j i]
  simp_rw [hinner]
  simp [Matrix.trace, Matrix.mul_apply]

/-- Canonical-measure specialization of `gaussianRandomization_quadForm_expectation` on
`properComplexGaussianMeasure 0 1`. -/
theorem gaussianRandomization_quadForm_expectation_measure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℂ) {Ψ U : Matrix ι ι ℂ} {lam : ι → ℝ} (hlam : ∀ r : ι, 0 ≤ lam r)
    (hevd : Ψ = U * Matrix.diagonal (fun r : ι ↦ (lam r : ℂ)) * Uᴴ) :
    ∫ δ : ι → ℂ, star (gaussianCandidate U lam δ) ⬝ᵥ (R *ᵥ gaussianCandidate U lam δ)
      ∂TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ) =
      (R * Ψ).trace :=
  gaussianRandomization_quadForm_expectation HasLaw.id R hlam hevd

/-- Coordinatewise unit-modulus projection `z ↦ z / |z|` (with `0 ↦ 1`) applied to Gaussian
randomization samples `φ_{q,i}` to enforce `(9d)` `|φ_{k,m}| = 1`. -/
noncomputable def unitModulusNormalize (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

theorem unitModulusNormalize_def (z : ℂ) :
    unitModulusNormalize z = if z = 0 then 1 else z / (‖z‖ : ℂ) := by
  rfl

/-- Every value of `unitModulusNormalize` has unit modulus `‖unitModulusNormalize z‖ = 1`. -/
@[simp, grind =]
theorem norm_unitModulusNormalize (z : ℂ) :
    ‖unitModulusNormalize z‖ = 1 := by
  dsimp only [unitModulusNormalize]
  split_ifs with hz
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]

end GaussianRandomization

/-! ### Section IV-B (Part 4): Finite Delay Search `(P5)` and Algorithm 1 -/

section DelaySearchP5AndAlgorithm1

/-- Discrete delay search space `𝒜 = [0, τ̄'_1]^M × ⋯ × [0, τ̄'_K]^M` in `(P5)` and Algorithm 1
(`bare_jrnl_comsoc.tex` eqs. `(18a)`–`(18b)` and line 207), where
`τ̄'_k = effectiveDelayBound τMax Ncp (L k) = min τMax (Ncp - L k)`. -/
def DelaySearchSpace {K M : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ) :
    Set (Fin K → Fin M → ℕ) :=
  {τ : Fin K → Fin M → ℕ |
    ∀ k : Fin K, ∀ m : Fin M, τ k m ≤ effectiveDelayBound τMax Ncp (L k)}

@[grind =]
theorem mem_delaySearchSpace_iff {K M : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ)
    (τ : Fin K → Fin M → ℕ) :
    τ ∈ DelaySearchSpace (M := M) τMax Ncp L ↔
      ∀ k : Fin K, ∀ m : Fin M, τ k m ≤ effectiveDelayBound τMax Ncp (L k) :=
  Iff.rfl

/-- Explicit finite-set realization of `DelaySearchSpace τMax Ncp L`. -/
def delaySearchFinset {K M : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ) :
    Finset (Fin K → Fin M → ℕ) :=
  Fintype.piFinset fun k : Fin K ↦
    Fintype.piFinset fun _ : Fin M ↦ Finset.Iic (effectiveDelayBound τMax Ncp (L k))

@[simp, grind =]
theorem mem_delaySearchFinset_iff {K M : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ)
    (τ : Fin K → Fin M → ℕ) :
    τ ∈ delaySearchFinset (M := M) τMax Ncp L ↔
      τ ∈ DelaySearchSpace (M := M) τMax Ncp L := by
  simp [delaySearchFinset, DelaySearchSpace, Fintype.mem_piFinset, Finset.mem_Iic]

/-- Coercion of `delaySearchFinset τMax Ncp L` equals `DelaySearchSpace τMax Ncp L`. -/
theorem coe_delaySearchFinset {K M : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ) :
    (delaySearchFinset (M := M) τMax Ncp L : Set (Fin K → Fin M → ℕ)) =
      DelaySearchSpace (M := M) τMax Ncp L := by
  ext τ
  simp

/-- Finiteness of the delay search space `DelaySearchSpace τMax Ncp L`. -/
theorem delaySearchSpace_finite {K M : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ) :
    (DelaySearchSpace (M := M) τMax Ncp L).Finite := by
  rw [← coe_delaySearchFinset]
  exact (delaySearchFinset (M := M) τMax Ncp L).finite_toSet

/-- Nonemptiness of `DelaySearchSpace τMax Ncp L` (inhabited by the all-zero delay assignment). -/
theorem delaySearchSpace_nonempty {K M : ℕ} (τMax Ncp : ℕ) (L : Fin K → ℕ) :
    (DelaySearchSpace (M := M) τMax Ncp L).Nonempty :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ Nat.zero_le _⟩

/-- When `L k ≤ Ncp` for all `k`, `DelaySearchSpace τMax Ncp L` coincides with
`{τ | DelayFeasible τMax Ncp L τ}` (`bare_jrnl_comsoc.tex` line 206). -/
theorem delaySearchSpace_eq_delayFeasible {K M : ℕ} (τMax Ncp : ℕ)
    {L : Fin K → ℕ} (hL : ∀ k : Fin K, L k ≤ Ncp) :
    DelaySearchSpace (M := M) τMax Ncp L = {τ | DelayFeasible τMax Ncp L τ} := by
  ext τ
  exact (delayFeasible_iff_le_effectiveDelayBound τMax Ncp hL τ).symm

/-- **Existence of Optimal Delay Solution `(P5)`**: for any per-delay reflection mapping
`φOf : (Fin K → Fin M → ℕ) → Fin K → Fin M → ℂ`, there exists a maximizer
`τ^o ∈ DelaySearchSpace τMax Ncp L` of `weightedCFRObj L h p (φOf τ) τ`
(`bare_jrnl_comsoc.tex` eqs. `(18a)`–`(18b)`). -/
theorem exists_isMaxOn_delaySearchSpace {K M N : ℕ} (τMax Ncp : ℕ)
    (L : Fin K → ℕ) (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    (p : Fin N → ℝ) (φOf : (Fin K → Fin M → ℕ) → Fin K → Fin M → ℂ) :
    ∃ τOpt ∈ DelaySearchSpace (M := M) τMax Ncp L,
      IsMaxOn (fun τ ↦ weightedCFRObj L h p (φOf τ) τ)
        (DelaySearchSpace (M := M) τMax Ncp L) τOpt := by
  have hne : (delaySearchFinset (M := M) τMax Ncp L).Nonempty := by
    obtain ⟨τ₀, hτ₀⟩ := delaySearchSpace_nonempty (M := M) τMax Ncp L
    exact ⟨τ₀, (mem_delaySearchFinset_iff _ _ _ _).mpr hτ₀⟩
  obtain ⟨τOpt, hτOpt_mem, hτOpt_max⟩ :=
    Finset.exists_max_image (delaySearchFinset (M := M) τMax Ncp L)
      (fun τ ↦ weightedCFRObj L h p (φOf τ) τ) hne
  refine ⟨τOpt, (mem_delaySearchFinset_iff _ _ _ _).mp hτOpt_mem, fun τ hτ ↦ ?_⟩
  exact hτOpt_max τ ((mem_delaySearchFinset_iff _ _ _ _).mpr hτ)

/-- Single alternating optimization (AO) iteration of Algorithm 1:
given a feasible triple `(p, φ, τ)` (`ProblemP1Feasible P τMax Ncp L p φ τ` with `L k ≤ Ncp`),
if `φOf` assigns feasible reflection coefficients on `DelaySearchSpace τMax Ncp L` with
`weightedCFRObj L h p φ τ ≤ weightedCFRObj L h p (φOf τ) τ`, `τOpt` maximizes
`weightedCFRObj L h p (φOf ·) ·` over `DelaySearchSpace τMax Ncp L`, and `pOpt` is the
water-filling power allocation for `(φOf τOpt, τOpt)`, then `(pOpt, φOf τOpt, τOpt)` is
`(P1)`-feasible, increases the Jensen rate upper bound (`jensenRateUpperBound`), and
non-decreases `achievableRate` relative to `(p, φOf τOpt, τOpt)`. -/
theorem ao_step_feasible_and_monotone {K M N : ℕ} (Ncp τMax : ℕ) {P Γ σSq c : ℝ}
    (hN : 1 ≤ N) (hΓ : 0 < Γ) (hσ : 0 < σSq) (hc : 0 < c)
    {L : Fin K → ℕ} (hL : ∀ k : Fin K, L k ≤ Ncp)
    (h : (k : Fin K) → Fin M → Fin (L k) → ℂ)
    {p : Fin N → ℝ} {φ : Fin K → Fin M → ℂ} {τ : Fin K → Fin M → ℕ}
    (hfeas : ProblemP1Feasible P τMax Ncp L p φ τ)
    {φOf : (Fin K → Fin M → ℕ) → Fin K → Fin M → ℂ}
    (hφOf_feas : ∀ τ' ∈ DelaySearchSpace (M := M) τMax Ncp L, ReflectionFeasible (φOf τ'))
    (hφOf_imp : weightedCFRObj L h p φ τ ≤ weightedCFRObj L h p (φOf τ) τ)
    {τOpt : Fin K → Fin M → ℕ}
    (hτOpt_mem : τOpt ∈ DelaySearchSpace (M := M) τMax Ncp L)
    (hτOpt_max : IsMaxOn (fun τ' ↦ weightedCFRObj L h p (φOf τ') τ')
      (DelaySearchSpace (M := M) τMax Ncp L) τOpt)
    (hd : ∀ n : Fin N, subcarrierCFR L h (φOf τOpt) τOpt n ≠ 0)
    (hsum : ∑ n : Fin N, subcarrierWaterfillingAlloc c Γ σSq L h (φOf τOpt) τOpt n = P) :
    let pOpt : Fin N → ℝ :=
      subcarrierWaterfillingAlloc (N := N) c Γ σSq L h (φOf τOpt) τOpt
    let φOpt : Fin K → Fin M → ℂ := φOf τOpt
    ProblemP1Feasible P τMax Ncp L pOpt φOpt τOpt ∧
      jensenRateUpperBound Ncp Γ σSq L h p φ τ ≤
        jensenRateUpperBound Ncp Γ σSq L h p φOpt τOpt ∧
      achievableRate Ncp Γ σSq L h p φOpt τOpt ≤
        achievableRate Ncp Γ σSq L h pOpt φOpt τOpt := by
  intro pOpt φOpt
  have hτ_mem : τ ∈ DelaySearchSpace (M := M) τMax Ncp L :=
    (delayFeasible_iff_le_effectiveDelayBound τMax Ncp hL τ).mp hfeas.2.2
  have hτOpt_df : DelayFeasible τMax Ncp L τOpt :=
    (delayFeasible_iff_le_effectiveDelayBound τMax Ncp hL τOpt).mpr hτOpt_mem
  have hpOpt_pf : PowerFeasible P pOpt :=
    subcarrierWaterfillingAlloc_powerFeasible c Γ σSq P L h φOpt τOpt hsum
  have hobj_le : weightedCFRObj L h p φ τ ≤ weightedCFRObj L h p φOpt τOpt :=
    hφOf_imp.trans (hτOpt_max hτ_mem)
  have hjb_le : jensenRateUpperBound Ncp Γ σSq L h p φ τ ≤
      jensenRateUpperBound Ncp Γ σSq L h p φOpt τOpt :=
    (jensenRateUpperBound_le_iff_weightedCFRObj_le hN Ncp hΓ hσ L h hfeas.1.1
      φ φOpt τ τOpt).mpr hobj_le
  have hrate_le : achievableRate Ncp Γ σSq L h p φOpt τOpt ≤
      achievableRate Ncp Γ σSq L h pOpt φOpt τOpt :=
    isMaxOn_achievableRate_waterfilling Ncp hc hΓ hσ L h φOpt τOpt hd hsum hfeas.1
  exact ⟨⟨hpOpt_pf, hφOf_feas τOpt hτOpt_mem, hτOpt_df⟩, hjb_le, hrate_le⟩

end DelaySearchP5AndAlgorithm1

end Papers.arxiv_2110_09291
