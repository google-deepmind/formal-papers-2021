module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai,
   "Pattern-Division Multiplexing for Multi-User Continuous-Aperture MIMO", arXiv:2111.08630
   (v1), https://arxiv.org/abs/2111.08630, DOI: https://doi.org/10.1109/JSAC.2023.3288244.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_08630.RadiatedPower
public import Papers.arxiv_2111_08630.FourierPDM
public import Papers.arxiv_2111_08630.SumRateWMMSE

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Real

/-!
# Source Discrepancy Counterexamples and Intended-Domain Non-Vacuity Witnesses

This module provides compiling genuine-carrier counterexamples for every mathematical statement
discrepancy in `arXiv:2111.08630v3`, together with a joint intended-domain non-vacuity theorem
establishing that all standing electromagnetic, Fourier-series, stochastic, power-feasibility,
sum-rate, and radiated-power assumptions hold simultaneously on a non-degenerate multi-user
three-dimensional CAP-MIMO system under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_08630.errata_double_normalization_counterexample`: on a rectangular
  aperture of volume `A_T = 1/4` (`L = (1/2, 1/2, 1)`), the duplicate `1 / √A_T` prefactor in
  `paperRawPatternCoeff` scales the reconstructed pattern by `2` and yields Parseval energy `1`
  instead of the true pattern power `1/4`.
* `Papers.arxiv_2111_08630.errata_nonperiodic_pointwise_counterexample`: on the unit-volume box
  `[0, 1]³` (where `paperRawPatternCoeff = patternCoeff`), the smooth non-periodic pattern
  `s ↦ (s_0, 0, 0)` cannot equal any series in `fourierBasisFun` everywhere on the closed box
  because every basis mode takes identical values at `0` and `(1, 0, 0)`.
* `Papers.arxiv_2111_08630.errata_nonbox_orthogonality_counterexample`: an L-shaped prism inside
  `[0, 1]³` has coordinate projections `[0, 1]` on all three axes (`L_x = L_y = L_z = 1`), yet
  distinct modes `n₁ = (1, 0, 0) ≠ 0` have nonzero inner product on `S_Lshape` both under the
  standing area normalization `A_T = |S_Lshape| = 3/4` (where the `n = 0` diagonal norm is `1`) and
  under `fourierBasisFun L`.
* `Papers.arxiv_2111_08630.errata_p3_max_vs_min_counterexample`: two power-feasible two-user
  patterns demonstrate that increasing the weighted pattern functional `∑_k ρ_k g_k(θ)` strictly
  decreases `wmmseObjective`.
* `Papers.arxiv_2111_08630.errata_qcqp_weight_index_counterexample`: on a two-user single-mode
  instance with unequal positive weights `ρ = (1, 4)`, replacing `ρ_j` by `ρ_k` inside the
  inverted Gram sum yields a distinct vector at `ζ = 1` and strictly worse objective and
  `wmmseObjective` values for every positive power-feasible multiplier `ζ_p > 0`.
* `Papers.arxiv_2111_08630.intended_domain_cap_mimo_nonvacuous`: simultaneous satisfiability of
  all multi-user 3D CAP-MIMO hypotheses with spatially varying smooth channels and patterns,
  strictly positive achievable sum-rate, and strictly positive far-field radiated power.

## Source correspondence

* `arXiv:2111.08630v3`, Section III-A, Lemma 2 (`\label{eqn:16}`,
  `CAP-MIMO-doublecluomn.tex:295-316`), Corollary 2, and Section III-B
  (`\label{eqn:Omega_n_w_n}`, `CAP-MIMO-doublecluomn.tex:440-443`).
* `arXiv:2111.08630v3`, Section IV-A, equations
  `\label{eqn:problem_p3}`, and `\label{eqn:zeta}`.
* `arXiv:2111.08630v3`, Sections II–IV,
  joint non-vacuity of standing system, Fourier, and WMMSE hypotheses.
-/

namespace Papers.arxiv_2111_08630

open MeasureTheory Complex Matrix
open scoped ComplexConjugate ENNReal ComplexOrder

public section

/-! ### Discrepancy 1: Duplicate `1 / √A_T` Prefactor in `paperRawPatternCoeff` -/

private lemma wavenumberBox_zero_eq :
    wavenumberBox (0 : Fin 3 → ℕ) = {(0 : Fin 3 → ℤ)} := by
  ext n
  simp only [mem_wavenumberBox_iff, Pi.zero_apply, CharP.cast_eq_zero, neg_zero,
    Finset.mem_singleton]
  constructor
  · intro h
    ext i
    have hi := h i
    simp only [Pi.zero_apply]
    omega
  · rintro rfl _
    exact ⟨le_rfl, le_rfl⟩

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2⟩

private lemma zero_mem_apertureBox {L : Space3} (hL : ∀ i : Fin 3, 0 < L i) :
    (0 : Space3) ∈ apertureBox 0 L := by
  rw [mem_apertureBox_iff]
  intro i
  simp only [PiLp.zero_apply, sub_zero, abs_zero]
  exact div_nonneg (hL i).le zero_le_two

private lemma norm_sq_fieldVecMk (x y z : ℂ) :
    ‖fieldVecMk x y z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp

/-- Counterexample on a rectangular aperture of volume `1/4` showing that `paperRawPatternCoeff`
scales the reconstructed continuous pattern by `2` and yields squared-norm series `1` instead of
the true pattern power `1/4`, despite satisfying continuity, integrability, square-integrability,
box-periodicity, and coefficient summability. -/
theorem errata_double_normalization_counterexample :
    let c : Space3 := 0
    let L : Space3 := space3Mk (1 / 2) (1 / 2) 1
    let θk : Space3 → FieldVec := fun _ ↦ fieldVecMk 1 0 0
    (∀ i : Fin 3, 0 < L i) ∧
      apertureVolume L = 1 / 4 ∧
      (0 : Space3) ∈ apertureBox c L ∧
      Continuous θk ∧
      Integrable θk (apertureMeasure c L) ∧
      MemLp θk 2 (apertureMeasure c L) ∧
      IsBoxPeriodic c L θk ∧
      Summable (fun n : Fin 3 → ℤ ↦ ‖patternCoeff c L θk n‖) ∧
      (∀ s ∈ apertureBox c L,
        (∑' n : Fin 3 → ℤ, fourierBasisFun L n s • paperRawPatternCoeff c L θk n) =
          (2 : ℂ) • θk s ∧
        (∑' n : Fin 3 → ℤ, fourierBasisFun L n s • paperRawPatternCoeff c L θk n) ≠ θk s) ∧
      (∑' n : Fin 3 → ℤ, ‖paperRawPatternCoeff c L θk n‖ ^ 2) = 1 ∧
      userPower (apertureMeasure c L) θk = 1 / 4 ∧
      (∑' n : Fin 3 → ℤ, ‖paperRawPatternCoeff c L θk n‖ ^ 2) ≠
        userPower (apertureMeasure c L) θk := by
  intro c L θk
  have hL : ∀ i : Fin 3, 0 < L i := fun i ↦ by fin_cases i <;> simp [L]
  have hvol : apertureVolume L = 1 / 4 := by
    rw [apertureVolume_def, Fin.prod_univ_three]; simp [L]; norm_num
  have hsqrt : Real.sqrt (apertureVolume L) = 1 / 2 := by
    rw [hvol, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbasis0 : ∀ s : Space3, fourierBasisFun L 0 s = 2 := fun s ↦ by
    rw [fourierBasisFun_def, hsqrt]; simp
  let wk : (Fin 3 → ℤ) → FieldVec := fun n ↦ if n = 0 then fieldVecMk (1 / 2) 0 0 else 0
  have hθ_eq : θk = reconstructPattern L 0 wk := by
    funext s
    rw [reconstructPattern_def, wavenumberBox_zero_eq, Finset.sum_singleton, hbasis0 s]
    ext i; fin_cases i <;> simp [θk, wk]
  have hcoeff : ∀ n : Fin 3 → ℤ, patternCoeff c L θk n = wk n := fun n ↦ by
    rw [hθ_eq, patternCoeff_reconstructPattern hL 0 wk n]
    by_cases hn : n = 0 <;> simp [wavenumberBox_zero_eq, wk, hn]
  have hraw : ∀ n : Fin 3 → ℤ,
      paperRawPatternCoeff c L θk n = if n = 0 then fieldVecMk 1 0 0 else 0 := fun n ↦ by
    rw [paperRawPatternCoeff_def, hsqrt, hcoeff n]
    by_cases hn : n = 0
    · subst hn; ext i; fin_cases i <;> simp [wk]
    · simp [wk, hn]
  have h0_mem : (0 : Space3) ∈ apertureBox c L := zero_mem_apertureBox hL
  have hmemLp : MemLp θk 2 (apertureMeasure c L) := hθ_eq ▸ memLp_reconstructPattern c L 0 wk
  have hper : IsBoxPeriodic c L θk :=
    (isBoxPeriodic_iff c L θk).mpr ⟨fun _ ↦ fieldVecMk 1 0 0, continuous_const, fun _ _ ↦ rfl⟩
  have hsum : Summable (fun n : Fin 3 → ℤ ↦ ‖patternCoeff c L θk n‖) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn; simp [hcoeff n, wk, hn]
  have htsum_pt : ∀ s ∈ apertureBox c L,
      (∑' n : Fin 3 → ℤ, fourierBasisFun L n s • paperRawPatternCoeff c L θk n) =
        (2 : ℂ) • θk s ∧
      (∑' n : Fin 3 → ℤ, fourierBasisFun L n s • paperRawPatternCoeff c L θk n) ≠ θk s := by
    intro s _
    have heq : (∑' n : Fin 3 → ℤ, fourierBasisFun L n s • paperRawPatternCoeff c L θk n) =
        (2 : ℂ) • θk s := by
      rw [tsum_eq_single 0 fun n hn ↦ by simp [hraw n, hn]]
      simp [hraw 0, hbasis0 s, θk]
    refine ⟨heq, ?_⟩
    rw [heq]; intro hcontra
    have h0 := congrArg (fun v : FieldVec ↦ v 0) hcontra
    simp [θk] at h0
  have hraw_sq : (∑' n : Fin 3 → ℤ, ‖paperRawPatternCoeff c L θk n‖ ^ 2) = 1 := by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [hraw n, hn]]
    simp [hraw 0, norm_sq_fieldVecMk]
  have hpow : userPower (apertureMeasure c L) θk = 1 / 4 := by
    rw [hθ_eq, userPower_reconstructPattern hL 0 wk, wavenumberBox_zero_eq, Finset.sum_singleton]
    simp [wk, norm_sq_fieldVecMk]; norm_num
  exact ⟨hL, hvol, h0_mem, continuous_const, hmemLp.integrable one_le_two, hmemLp, hper, hsum,
    htsum_pt, hraw_sq, hpow, by rw [hraw_sq, hpow]; norm_num⟩

/-! ### Discrepancy 2: Non-Periodic Boundary Mismatch and Non-Box Aperture Geometry -/

/-- On the unit-volume box `[0, 1]³` (where `paperRawPatternCoeff` and `patternCoeff` coincide),
the smooth linear pattern `s ↦ (s_0, 0, 0)` is continuous, integrable, and square-integrable, yet
no Fourier series in `fourierBasisFun` can converge to or sum to `θ_k(s)` at every point of the
closed aperture box because every basis mode is periodic across opposite boundary faces. -/
theorem errata_nonperiodic_pointwise_counterexample :
    let c : Space3 := space3Mk (1 / 2) (1 / 2) (1 / 2)
    let L : Space3 := space3Mk 1 1 1
    let θk : Space3 → FieldVec := fun s ↦ fieldVecMk (s 0) 0 0
    (∀ i : Fin 3, 0 < L i) ∧
      apertureVolume L = 1 ∧
      paperRawPatternCoeff c L θk = patternCoeff c L θk ∧
      Continuous θk ∧
      Integrable θk (apertureMeasure c L) ∧
      MemLp θk 2 (apertureMeasure c L) ∧
      (0 : Space3) ∈ apertureBox c L ∧
      space3Mk 1 0 0 ∈ apertureBox c L ∧
      (∀ n : Fin 3 → ℤ, fourierBasisFun L n 0 = fourierBasisFun L n (space3Mk 1 0 0)) ∧
      ¬ (∃ w : (Fin 3 → ℤ) → FieldVec,
          ∀ s ∈ apertureBox c L,
            HasSum (fun n : Fin 3 → ℤ ↦ fourierBasisFun L n s • w n) (θk s)) ∧
      ¬ (∃ w : (Fin 3 → ℤ) → FieldVec,
          ∀ s ∈ apertureBox c L,
            (∑' n : Fin 3 → ℤ, fourierBasisFun L n s • w n) = θk s) := by
  intro c L θk
  have hL : ∀ i : Fin 3, 0 < L i := fun i ↦ by fin_cases i <;> simp [L]
  have hvol : apertureVolume L = 1 := by
    rw [apertureVolume_def, Fin.prod_univ_three]; simp [L]
  have hraw_eq : paperRawPatternCoeff c L θk = patternCoeff c L θk := by
    funext n; rw [paperRawPatternCoeff_def, hvol, Real.sqrt_one, inv_one, one_smul]
  have hθ_smul : θk = fun s : Space3 ↦ ((s 0 : ℝ) : ℂ) • fieldVecMk 1 0 0 := by
    funext s; ext i; fin_cases i <;> simp [θk]
  have hcont : Continuous θk := by
    rw [hθ_smul]
    exact (Complex.continuous_ofReal.comp
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).smul continuous_const
  have hmemLp : MemLp θk 2 (apertureMeasure c L) := by
    refine MemLp.of_bound hcont.aestronglyMeasurable 1 ?_
    rw [apertureMeasure_def]
    filter_upwards [ae_restrict_mem (measurableSet_apertureBox c L)] with s hs
    have hs0 : |s 0 - 1 / 2| ≤ 1 / 2 := by simpa [c, L] using (mem_apertureBox_iff c L s).mp hs 0
    have hle : |s 0| ≤ 1 := by rw [abs_le] at hs0 ⊢; constructor <;> linarith
    have hnsq : ‖θk s‖ ^ 2 ≤ 1 ^ 2 := by
      dsimp [θk]; rw [norm_sq_fieldVecMk]; simp; nlinarith [abs_nonneg (s 0)]
    nlinarith [norm_nonneg (θk s)]
  have h0_mem : (0 : Space3) ∈ apertureBox c L := by
    rw [mem_apertureBox_iff]; intro i; fin_cases i <;> simp [c, L]
  have h1_mem : space3Mk 1 0 0 ∈ apertureBox c L := by
    rw [mem_apertureBox_iff, forall_fin_three]
    simp only [c, L, space3Mk_zero, space3Mk_one, space3Mk_two]
    norm_num
  have hper_basis :
      ∀ n : Fin 3 → ℤ, fourierBasisFun L n 0 = fourierBasisFun L n (space3Mk 1 0 0) := by
    intro n
    rw [fourierBasisFun_def, fourierBasisFun_def]
    congr 1
    simp only [Fin.sum_univ_three, L, space3Mk_zero, space3Mk_one, space3Mk_two,
      PiLp.zero_apply, Complex.ofReal_one, Complex.ofReal_zero, div_one]
    have hexp_split :
        2 * (Real.pi : ℂ) * Complex.I *
            ((n 0 : ℂ) * (1 - 1 / 2) + (n 1 : ℂ) * (0 - 1 / 2) + (n 2 : ℂ) * (0 - 1 / 2)) =
          2 * (Real.pi : ℂ) * Complex.I *
              ((n 0 : ℂ) * (0 - 1 / 2) + (n 1 : ℂ) * (0 - 1 / 2) + (n 2 : ℂ) * (0 - 1 / 2)) +
            (n 0 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [hexp_split, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hne_val : θk 0 ≠ θk (space3Mk 1 0 0) := fun heq ↦ by
    have hc0 := congrArg (fun v : FieldVec ↦ v 0) heq; simp [θk] at hc0
  have hno_tsum :
      ¬ (∃ w : (Fin 3 → ℤ) → FieldVec,
          ∀ s ∈ apertureBox c L,
            (∑' n : Fin 3 → ℤ, fourierBasisFun L n s • w n) = θk s) := by
    rintro ⟨w, hw⟩
    have ht0 := hw 0 h0_mem
    have ht1 := hw (space3Mk 1 0 0) h1_mem
    have hfun : (fun n : Fin 3 → ℤ ↦ fourierBasisFun L n 0 • w n) =
        fun n : Fin 3 → ℤ ↦ fourierBasisFun L n (space3Mk 1 0 0) • w n :=
      funext fun n ↦ by rw [hper_basis n]
    rw [hfun, ht1] at ht0
    exact hne_val ht0.symm
  have hno_hasSum :
      ¬ (∃ w : (Fin 3 → ℤ) → FieldVec,
          ∀ s ∈ apertureBox c L,
            HasSum (fun n : Fin 3 → ℤ ↦ fourierBasisFun L n s • w n) (θk s)) :=
    fun ⟨w, hw⟩ ↦ hno_tsum ⟨w, fun s hs ↦ (hw s hs).tsum_eq⟩
  exact ⟨hL, hvol, hraw_eq, hcont, hmemLp.integrable one_le_two, hmemLp, h0_mem, h1_mem,
    hper_basis, hno_hasSum, hno_tsum⟩

/-- Non-rectangular L-shaped prism inside `[0, 1]³` whose coordinate projections onto all three
axes equal `[0, 1]` (matching side-length parameters `L_x = L_y = L_z = 1`), yet for distinct modes
`n₁ = (1, 0, 0) ≠ 0` the basis inner product on `S_Lshape` is nonzero both under the standing
measure normalization `A_T = volume.real S_Lshape = 3/4` (for which the `n = 0` diagonal norm is
`1`) and under `fourierBasisFun L`. -/
theorem errata_nonbox_orthogonality_counterexample :
    let L : Space3 := space3Mk 1 1 1
    let S_Lshape : Set Space3 :=
      apertureBox (space3Mk (1 / 2) (1 / 4) (1 / 2)) (space3Mk 1 (1 / 2) 1) ∪
        apertureBox (space3Mk (1 / 4) (1 / 2) (1 / 2)) (space3Mk (1 / 2) 1 1)
    let ψ_paper : (Fin 3 → ℤ) → Space3 → ℂ := fun n s ↦
      ((Real.sqrt (volume.real S_Lshape) : ℝ) : ℂ)⁻¹ *
        Complex.exp
          (2 * Real.pi * Complex.I *
            ∑ i : Fin 3, ((n i : ℂ) / (L i : ℂ)) * ((s i : ℂ) - (L i : ℂ) / 2))
    let n₁ : Fin 3 → ℤ := ![1, 0, 0]
    (∀ i : Fin 3, 0 < L i) ∧
      MeasurableSet S_Lshape ∧
      volume.real S_Lshape = 3 / 4 ∧
      (∀ i : Fin 3, (fun s : Space3 ↦ s i) '' S_Lshape = Set.Icc 0 1) ∧
      n₁ ≠ 0 ∧
      (∫ s in S_Lshape, ψ_paper 0 s * conj (ψ_paper 0 s)) = 1 ∧
      (∫ s in S_Lshape, ψ_paper n₁ s * conj (ψ_paper 0 s)) ≠ 0 ∧
      (∫ s in S_Lshape, fourierBasisFun L n₁ s * conj (fourierBasisFun L 0 s)) ≠ 0 ∧
      (∫ s in S_Lshape, fourierBasisFun L 0 s * conj (fourierBasisFun L 0 s)) = 3 / 4 := by
  intro L S_Lshape ψ_paper n₁
  set BoxA : Set Space3 :=
    apertureBox (space3Mk (1 / 2) (1 / 4) (1 / 2)) (space3Mk 1 (1 / 2) 1) with hBoxA
  set BoxB : Set Space3 :=
    apertureBox (space3Mk (1 / 4) (1 / 2) (1 / 2)) (space3Mk (1 / 2) 1 1) with hBoxB
  set BoxI : Set Space3 :=
    apertureBox (space3Mk (1 / 4) (1 / 4) (1 / 2)) (space3Mk (1 / 2) (1 / 2) 1) with hBoxI
  set BoxT : Set Space3 :=
    apertureBox (space3Mk (1 / 4) (3 / 4) (1 / 2)) (space3Mk (1 / 2) (1 / 2) 1) with hBoxT
  have hL : ∀ i : Fin 3, 0 < L i := fun i ↦ by fin_cases i <;> simp [L]
  have hLA : ∀ i : Fin 3, 0 < space3Mk 1 (1 / 2) 1 i := fun i ↦ by fin_cases i <;> simp
  have hLB : ∀ i : Fin 3, 0 < space3Mk (1 / 2) 1 1 i := fun i ↦ by fin_cases i <;> simp
  have hLI : ∀ i : Fin 3, 0 < space3Mk (1 / 2) (1 / 2) 1 i := fun i ↦ by fin_cases i <;> simp
  have hvolL : apertureVolume L = 1 := by rw [apertureVolume_def, Fin.prod_univ_three]; simp [L]
  have hmeas : MeasurableSet S_Lshape :=
    (measurableSet_apertureBox _ _).union (measurableSet_apertureBox _ _)
  have hinter : BoxA ∩ BoxB = BoxI := by
    ext s; rw [hBoxA, hBoxB, hBoxI]
    simp only [Set.mem_inter_iff, mem_apertureBox_iff, forall_fin_three, space3Mk_zero,
      space3Mk_one, space3Mk_two, abs_le]
    exact ⟨fun ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩ ↦
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      fun ⟨i0, i1, i2⟩ ↦
      ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
       ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩⟩
  have hunionT : S_Lshape = BoxA ∪ BoxT := by
    ext s; change s ∈ BoxA ∪ BoxB ↔ s ∈ BoxA ∪ BoxT; rw [hBoxA, hBoxB, hBoxT]
    simp only [Set.mem_union, mem_apertureBox_iff, forall_fin_three, space3Mk_zero,
      space3Mk_one, space3Mk_two, abs_le]
    constructor
    · rintro (⟨a0, a1, a2⟩ | ⟨b0, b1, b2⟩)
      · exact Or.inl ⟨a0, a1, a2⟩
      · by_cases hs1 : s 1 ≤ 1 / 2
        · exact Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, b2⟩
        · exact Or.inr ⟨b0, ⟨by linarith, by linarith⟩, b2⟩
    · rintro (hA | ⟨t0, t1, t2⟩)
      · exact Or.inl hA
      · exact Or.inr ⟨t0, ⟨by linarith, by linarith⟩, t2⟩
  have hvA : volume.real BoxA = 1 / 2 := by
    rw [hBoxA, volume_apertureBox hLA, apertureVolume_def, Fin.prod_univ_three]; simp
  have hvB : volume.real BoxB = 1 / 2 := by
    rw [hBoxB, volume_apertureBox hLB, apertureVolume_def, Fin.prod_univ_three]; simp
  have hvI : volume.real BoxI = 1 / 4 := by
    rw [hBoxI, volume_apertureBox hLI, apertureVolume_def, Fin.prod_univ_three]; simp; norm_num
  have hfinA : volume BoxA ≠ ⊤ := by
    rw [hBoxA, volume_apertureBox_ennreal hLA]; exact ENNReal.ofReal_ne_top
  have hfinB : volume BoxB ≠ ⊤ := by
    rw [hBoxB, volume_apertureBox_ennreal hLB]; exact ENNReal.ofReal_ne_top
  have hfinT : volume BoxT ≠ ⊤ := by
    rw [hBoxT, volume_apertureBox_ennreal hLI]; exact ENNReal.ofReal_ne_top
  have hvol_S : volume.real S_Lshape = 3 / 4 := by
    have hu := measureReal_union_add_inter (μ := volume) (s := BoxA) (t := BoxB)
      (by rw [hBoxB]; exact measurableSet_apertureBox _ _) hfinA hfinB
    rw [hinter, hvA, hvB, hvI] at hu; change volume.real (BoxA ∪ BoxB) = 3 / 4; linarith
  have haedisjAT : AEDisjoint volume BoxA BoxT := by
    change volume (BoxA ∩ BoxT) = 0
    have hu := measureReal_union_add_inter (μ := volume) (s := BoxA) (t := BoxT)
      (by rw [hBoxT]; exact measurableSet_apertureBox _ _) hfinA hfinT
    have hvT : volume.real BoxT = 1 / 4 := by
      rw [hBoxT, volume_apertureBox hLI, apertureVolume_def, Fin.prod_univ_three]; simp; norm_num
    rw [← hunionT, hvol_S, hvA, hvT] at hu
    have hzero_real : volume.real (BoxA ∩ BoxT) = 0 := by linarith
    exact (measureReal_eq_zero_iff
      (ne_top_of_le_ne_top hfinA (measure_mono Set.inter_subset_left))).mp hzero_real
  have hproj : ∀ i : Fin 3, (fun s : Space3 ↦ s i) '' S_Lshape = Set.Icc 0 1 := by
    have hmemS : ∀ s ∈ S_Lshape, ∀ i : Fin 3, s i ∈ Set.Icc (0 : ℝ) 1 := by
      rintro s (hs | hs)
      · rw [mem_apertureBox_iff, forall_fin_three] at hs
        simp only [space3Mk_zero, space3Mk_one, space3Mk_two, abs_le] at hs
        exact forall_fin_three.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩⟩
      · rw [mem_apertureBox_iff, forall_fin_three] at hs
        simp only [space3Mk_zero, space3Mk_one, space3Mk_two, abs_le] at hs
        exact forall_fin_three.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩⟩
    rw [forall_fin_three]
    refine ⟨?_, ?_, ?_⟩
    · ext t; refine ⟨fun ⟨s, hs, hst⟩ ↦ hst ▸ hmemS s hs 0, fun ⟨ht0, ht1⟩ ↦ ?_⟩
      refine ⟨space3Mk t 0 0, Or.inl ?_, by simp⟩
      rw [mem_apertureBox_iff, forall_fin_three]
      simp only [space3Mk_zero, space3Mk_one, space3Mk_two, abs_le]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · ext t; refine ⟨fun ⟨s, hs, hst⟩ ↦ hst ▸ hmemS s hs 1, fun ⟨ht0, ht1⟩ ↦ ?_⟩
      refine ⟨space3Mk 0 t 0, Or.inr ?_, by simp⟩
      rw [mem_apertureBox_iff, forall_fin_three]
      simp only [space3Mk_zero, space3Mk_one, space3Mk_two, abs_le]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · ext t; refine ⟨fun ⟨s, hs, hst⟩ ↦ hst ▸ hmemS s hs 2, fun ⟨ht0, ht1⟩ ↦ ?_⟩
      refine ⟨space3Mk 0 0 t, Or.inl ?_, by simp⟩
      rw [mem_apertureBox_iff, forall_fin_three]
      simp only [space3Mk_zero, space3Mk_one, space3Mk_two, abs_le]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hn₁_ne : n₁ ≠ 0 := fun h ↦ by have := congrFun h 0; simp [n₁] at this
  have hbasis0 : ∀ s : Space3, fourierBasisFun L 0 s = 1 := fun s ↦ by
    rw [fourierBasisFun_def, hvolL]; simp
  have hbasis_n₁ : ∀ s : Space3,
      fourierBasisFun L n₁ s = Complex.exp (2 * Real.pi * Complex.I * ((s 0 : ℂ) - 1 / 2)) := by
    intro s; rw [fourierBasisFun_def, hvolL, Fin.sum_univ_three]; simp [n₁, L]
  have hint_diag_L :
      (∫ s in S_Lshape, fourierBasisFun L 0 s * conj (fourierBasisFun L 0 s)) = 3 / 4 := by
    have hpt : (fun s : Space3 ↦ fourierBasisFun L 0 s * conj (fourierBasisFun L 0 s)) =
        fun _ ↦ (1 : ℂ) := funext fun s ↦ by simp [hbasis0 s]
    rw [hpt, setIntegral_const, hvol_S, Complex.real_smul]; norm_num
  have hint_diag_paper : (∫ s in S_Lshape, ψ_paper 0 s * conj (ψ_paper 0 s)) = 1 := by
    have hpt : (fun s : Space3 ↦ ψ_paper 0 s * conj (ψ_paper 0 s)) = fun _ ↦ (4 / 3 : ℂ) := by
      funext s; simp only [ψ_paper, hvol_S, Fin.sum_univ_three, Pi.zero_apply, Int.cast_zero,
        zero_div, zero_mul, add_zero, mul_zero, Complex.exp_zero, mul_one, map_inv₀,
        Complex.conj_ofReal]
      have hsq : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
        rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [hsq]; push_cast; field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
      norm_cast; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    rw [hpt, setIntegral_const, hvol_S, Complex.real_smul]; norm_num
  have hn₁0 : n₁ 0 = 1 := rfl
  have hn₁1 : n₁ 1 = 0 := rfl
  have hn₁2 : n₁ 2 = 0 := rfl
  have hint_off_L :
      (∫ s in S_Lshape, fourierBasisFun L n₁ s * conj (fourierBasisFun L 0 s)) ≠ 0 := by
    have hBoxA_zero :
        (∫ s in BoxA, fourierBasisFun L n₁ s * conj (fourierBasisFun L 0 s)) = 0 := by
      set LA : Space3 := space3Mk 1 (1 / 2) 1
      have hLA' : ∀ i : Fin 3, 0 < LA i := hLA
      have hvolLA : apertureVolume LA = 1 / 2 := by
        rw [apertureVolume_def, Fin.prod_univ_three]; simp [LA]
      have hrel : ∀ s : Space3,
          fourierBasisFun LA n₁ s * conj (fourierBasisFun LA 0 s) =
            (2 : ℂ) * (fourierBasisFun L n₁ s * conj (fourierBasisFun L 0 s)) := by
        intro s
        rw [hbasis_n₁ s, hbasis0 s, fourierBasisFun_def LA n₁ s, fourierBasisFun_def LA 0 s,
          hvolLA]
        simp only [Fin.sum_univ_three, hn₁0, hn₁1, hn₁2, LA, space3Mk_zero, space3Mk_one,
          space3Mk_two, Pi.zero_apply, Int.cast_one, Int.cast_zero, Complex.ofReal_one, div_one,
          one_mul, zero_div, zero_mul, add_zero, mul_zero, Complex.exp_zero, mul_one, map_one,
          map_inv₀, Complex.conj_ofReal]
        have h2 : (((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ)⁻¹) *
            (((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ)⁻¹) = 2 := by
          have hs2 : Real.sqrt (1 / 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
          norm_cast; field_simp [hs2]; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
        linear_combination Complex.exp (2 * Real.pi * Complex.I * ((s 0 : ℂ) - 1 / 2)) * h2
      have horth := integral_fourierBasisFun_mul_conj
        (space3Mk (1 / 2) (1 / 4) (1 / 2)) hLA' n₁ 0
      rw [← hBoxA, ite_eq_right_iff.mpr fun h ↦ (hn₁_ne h.symm).elim] at horth
      simp_rw [hrel] at horth
      rw [integral_const_mul] at horth
      exact (mul_eq_zero.mp horth).resolve_left two_ne_zero
    let f : Space3 → ℂ := fun s ↦ fourierBasisFun L n₁ s * conj (fourierBasisFun L 0 s)
    have hf_cont : Continuous f := by
      have hf_eq : f = fun s ↦ Complex.exp (2 * Real.pi * Complex.I * ((s 0 : ℂ) - 1 / 2)) :=
        funext fun s ↦ by simp [f, hbasis_n₁ s, hbasis0 s]
      rw [hf_eq]
      exact Complex.continuous_exp.comp (continuous_const.mul
        ((Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).sub
          continuous_const))
    have hfinS : Fact (volume S_Lshape < ⊤) :=
      ⟨lt_of_le_of_lt (measure_union_le BoxA BoxB)
        (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hfinA, lt_top_iff_ne_top.mpr hfinB⟩)⟩
    have hf_intS : IntegrableOn f S_Lshape volume :=
      Integrable.of_bound hf_cont.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun s ↦ by
          have : f s = Complex.exp (((2 * Real.pi * (s 0 - 1 / 2) : ℝ) : ℂ) * Complex.I) := by
            simp [f, hbasis_n₁ s, hbasis0 s]; congr 1; ring
          rw [this, Complex.norm_exp_ofReal_mul_I])
    rw [hunionT] at hf_intS ⊢
    rw [setIntegral_union₀ haedisjAT
      (by rw [hBoxT]; exact (measurableSet_apertureBox _ _).nullMeasurableSet)
      (hf_intS.mono_set Set.subset_union_left) (hf_intS.mono_set Set.subset_union_right),
      hBoxA_zero, zero_add]
    intro hT_zero
    have him_zero : (∫ s in BoxT, (f s).im) = 0 := by
      have := congrArg Complex.im hT_zero
      rwa [← Complex.imCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm Complex.imCLM
          (hf_intS.mono_set Set.subset_union_right)] at this
    have him_eq : ∀ s : Space3, (f s).im = -Real.sin (2 * Real.pi * s 0) := fun s ↦ by
      have : f s = Complex.exp (((2 * Real.pi * s 0 - Real.pi : ℝ) : ℂ) * Complex.I) := by
        simp [f, hbasis_n₁ s, hbasis0 s]; congr 1; ring
      rw [this, Complex.exp_mul_I]
      have hc : (Complex.cos ((2 * Real.pi * s 0 - Real.pi : ℝ) : ℂ) +
          Complex.sin ((2 * Real.pi * s 0 - Real.pi : ℝ) : ℂ) * Complex.I).im =
          Real.sin (2 * Real.pi * s 0 - Real.pi) := by
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
      rw [hc, Real.sin_sub_pi]
    simp_rw [him_eq, integral_neg, neg_eq_zero] at him_zero
    set SubBox : Set Space3 :=
      apertureBox (space3Mk (1 / 4) (3 / 4) (1 / 2)) (space3Mk (1 / 4) (1 / 4) 1) with hSub
    have hLSub : ∀ i : Fin 3, 0 < space3Mk (1 / 4) (1 / 4) 1 i :=
      fun i ↦ by fin_cases i <;> simp
    have hSub_sub : SubBox ⊆ BoxT := by
      intro s hs; rw [hSub, mem_apertureBox_iff, forall_fin_three] at hs
      rw [hBoxT, mem_apertureBox_iff, forall_fin_three]
      simp only [space3Mk_zero, space3Mk_one, space3Mk_two, abs_le] at hs ⊢
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hs.2.2⟩
    have hfinTf : Fact (volume BoxT < ⊤) := ⟨lt_top_iff_ne_top.mpr hfinT⟩
    have hsin_intT : IntegrableOn (fun s : Space3 ↦ Real.sin (2 * Real.pi * s 0)) BoxT volume :=
      Integrable.of_bound (Real.continuous_sin.comp (continuous_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun s ↦ Real.abs_sin_le_one _)
    have hsin_nn : ∀ᵐ s ∂volume.restrict BoxT, 0 ≤ Real.sin (2 * Real.pi * s 0) := by
      filter_upwards [ae_restrict_mem (by rw [hBoxT]; exact measurableSet_apertureBox _ _)]
        with s hs
      have hs0 := (mem_apertureBox_iff _ _ s).mp hs 0
      simp only [space3Mk_zero, abs_le] at hs0
      exact Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [Real.pi_pos, hs0.1]) (by nlinarith [Real.pi_pos, hs0.2])
    have hmono1 :
        (∫ s in SubBox, Real.sin (2 * Real.pi * s 0)) ≤
          ∫ s in BoxT, Real.sin (2 * Real.pi * s 0) :=
      setIntegral_mono_set hsin_intT hsin_nn hSub_sub.eventuallySubset
    have hsin_ge : ∀ᵐ s ∂volume.restrict SubBox,
        Real.sin (Real.pi / 4) ≤ Real.sin (2 * Real.pi * s 0) := by
      filter_upwards [ae_restrict_mem (by rw [hSub]; exact measurableSet_apertureBox _ _)]
        with s hs
      have hs0 := (mem_apertureBox_iff _ _ s).mp hs 0
      simp only [space3Mk_zero, abs_le] at hs0
      by_cases hhalf : 2 * Real.pi * s 0 ≤ Real.pi / 2
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by nlinarith [Real.pi_pos]) hhalf (by nlinarith [Real.pi_pos, hs0.1])
      · rw [ ← Real.sin_pi_sub (2 * Real.pi * s 0)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by nlinarith [Real.pi_pos]) (by linarith) (by nlinarith [Real.pi_pos, hs0.2])
    have hfinSub : Fact (volume SubBox < ⊤) :=
      ⟨by rw [hSub, volume_apertureBox_ennreal hLSub]; exact ENNReal.ofReal_lt_top⟩
    have hmono2 :
        Real.sin (Real.pi / 4) * volume.real SubBox ≤
          ∫ s in SubBox, Real.sin (2 * Real.pi * s 0) := by
      have := integral_mono_ae (integrable_const (Real.sin (Real.pi / 4)))
        (hsin_intT.mono_set hSub_sub) hsin_ge
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
    have hvSub : volume.real SubBox = 1 / 16 := by
      rw [hSub, volume_apertureBox hLSub, apertureVolume_def, Fin.prod_univ_three]; simp; norm_num
    have hsin_pos : 0 < Real.sin (Real.pi / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    rw [him_zero] at hmono1; rw [hvSub] at hmono2
    nlinarith
  have hint_off_paper : (∫ s in S_Lshape, ψ_paper n₁ s * conj (ψ_paper 0 s)) ≠ 0 := by
    have hscale : ∀ s : Space3,
        ψ_paper n₁ s * conj (ψ_paper 0 s) =
          (((Real.sqrt (volume.real S_Lshape) : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt (volume.real S_Lshape) : ℝ) : ℂ)⁻¹) *
            (fourierBasisFun L n₁ s * conj (fourierBasisFun L 0 s)) := by
      intro s
      simp only [ψ_paper, hbasis_n₁ s, hbasis0 s, Fin.sum_univ_three, hn₁0, hn₁1, hn₁2, L,
        space3Mk_zero, space3Mk_one, space3Mk_two, Pi.zero_apply, Int.cast_one, Int.cast_zero,
        Complex.ofReal_one, div_one, one_mul, zero_mul, add_zero, mul_zero, Complex.exp_zero,
        mul_one, map_one, map_inv₀, Complex.conj_ofReal]
      ring
    simp_rw [hscale, integral_const_mul]
    have hc_ne : (((Real.sqrt (volume.real S_Lshape) : ℝ) : ℂ)⁻¹ *
        ((Real.sqrt (volume.real S_Lshape) : ℝ) : ℂ)⁻¹) ≠ 0 := by
      rw [hvol_S]
      exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_ne_zero'.mpr (by norm_num))))
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))))
    exact mul_ne_zero hc_ne hint_off_L
  exact ⟨hL, hmeas, hvol_S, hproj, hn₁_ne, hint_diag_paper, hint_off_paper, hint_off_L,
    hint_diag_L⟩

/-! ### Discrepancy 3: Subproblem Optimization Direction and Weight-Index Mismatch -/

/-- Two power-feasible two-user pattern profiles on the unit-volume aperture demonstrating that
maximizing the weighted pattern subproblem functional `∑_k ρ_k g_k(θ)` strictly decreases the
augmented WMMSE objective `wmmseObjective`. -/
theorem errata_p3_max_vs_min_counterexample :
    let c : Space3 := 0
    let L : Space3 := space3Mk 1 1 1
    let μ : Measure Space3 := apertureMeasure c L
    let σ : ℝ := 1
    let P_T : ℝ := 1
    let ρ : Fin 2 → ℝ := ![1, 1]
    let ψ : Fin 2 → FieldVec := fun _ ↦ fieldVecMk 1 0 0
    let G : Fin 2 → Space3 → ChannelMat := fun _ _ ↦ 1
    let θ_good : Fin 2 → Space3 → FieldVec :=
      ![fun _ ↦ fieldVecMk (1 / 2) 0 0, fun _ ↦ 0]
    let θ_bad : Fin 2 → Space3 → FieldVec :=
      ![fun _ ↦ fieldVecMk (-1 / 2) 0 0, fun _ ↦ 0]
    (∀ i : Fin 3, 0 < L i) ∧
      σ ≠ 0 ∧
      0 < P_T ∧
      (∀ k : Fin 2, 0 < ρ k) ∧
      IsPowerFeasible μ P_T θ_good ∧
      IsPowerFeasible μ P_T θ_bad ∧
      (∑ k : Fin 2, ρ k * patternSubproblemTerm μ G (ψ k) k θ_good) <
        (∑ k : Fin 2, ρ k * patternSubproblemTerm μ G (ψ k) k θ_bad) ∧
      wmmseObjective μ σ G ρ ψ θ_bad < wmmseObjective μ σ G ρ ψ θ_good := by
  intro c L μ σ P_T ρ ψ G θ_good θ_bad
  have hL : ∀ i : Fin 3, 0 < L i := fun i ↦ by fin_cases i <;> simp [L]
  have hμ_univ : μ.real Set.univ = 1 := by
    rw [show μ = volume.restrict (apertureBox c L) from apertureMeasure_def c L,
      measureReal_restrict_apply_univ, volume_apertureBox hL, apertureVolume_def,
      Fin.prod_univ_three]
    simp [L]
  have hρ : ∀ k : Fin 2, 0 < ρ k := fun k ↦ by fin_cases k <;> simp [ρ]
  have hfeas_const : ∀ a : ℂ, ‖a‖ ^ 2 ≤ 1 →
      IsPowerFeasible μ P_T ![fun _ : Space3 ↦ fieldVecMk a 0 0, fun _ ↦ 0] := by
    intro a ha
    rw [isPowerFeasible_iff]
    refine ⟨fun k ↦ by fin_cases k <;> exact memLp_const _, ?_⟩
    rw [transmitPower_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero, add_zero, integral_const, hμ_univ, one_smul,
      norm_sq_fieldVecMk]
    linarith
  have hfeas_good : IsPowerFeasible μ P_T θ_good := hfeas_const (1 / 2) (by norm_num)
  have hfeas_bad : IsPowerFeasible μ P_T θ_bad := hfeas_const (-1 / 2) (by norm_num)
  have heff_const : ∀ (a : ℂ) (k j : Fin 2),
      effectiveChannel μ G ![fun _ : Space3 ↦ fieldVecMk a 0 0, fun _ ↦ 0] k j =
        if j = 0 then fieldVecMk a 0 0 else 0 := by
    intro a k j; rw [effectiveChannel_def]; fin_cases j <;> simp [G, integral_const, hμ_univ]
  have hinner_e0 : ∀ a : ℂ, inner ℂ (fieldVecMk 1 0 0) (fieldVecMk a 0 0) = a := fun a ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp
  have hsum_good : (∑ k : Fin 2, ρ k * patternSubproblemTerm μ G (ψ k) k θ_good) = -1 / 2 := by
    rw [Fin.sum_univ_two]
    simp only [patternSubproblemTerm_def, desiredChannel_def, Fin.sum_univ_two, θ_good,
      heff_const (1 / 2), Fin.isValue, ↓reduceIte, one_ne_zero, ψ, hinner_e0, inner_zero_right,
      ρ, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hsum_bad : (∑ k : Fin 2, ρ k * patternSubproblemTerm μ G (ψ k) k θ_bad) = 3 / 2 := by
    rw [Fin.sum_univ_two]
    simp only [patternSubproblemTerm_def, desiredChannel_def, Fin.sum_univ_two, θ_bad,
      heff_const (-1 / 2), Fin.isValue, ↓reduceIte, one_ne_zero, ψ, hinner_e0, inner_zero_right,
      ρ, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hg_lt : (∑ k : Fin 2, ρ k * patternSubproblemTerm μ G (ψ k) k θ_good) <
      (∑ k : Fin 2, ρ k * patternSubproblemTerm μ G (ψ k) k θ_bad) := by linarith
  have hwmmse_lt : wmmseObjective μ σ G ρ ψ θ_bad < wmmseObjective μ σ G ρ ψ θ_good := by
    have hdiff := wmmseObjective_sub_eq_neg_sum_patternSubproblemTerm μ σ G ρ ψ θ_good θ_bad
    rw [hsum_good, hsum_bad] at hdiff
    have hdiff' : wmmseObjective μ σ G ρ ψ θ_good - wmmseObjective μ σ G ρ ψ θ_bad =
        2 / Real.log 2 := by rw [hdiff]; ring
    have hpos : 0 < 2 / Real.log 2 := div_pos zero_lt_two (Real.log_pos one_lt_two)
    linarith
  exact ⟨hL, one_ne_zero, zero_lt_one, hρ, hfeas_good, hfeas_bad, hg_lt, hwmmse_lt⟩

private lemma posDef_weighted_outerMat_add_smul_one {K : ℕ} {α : Fin K → ℝ}
    (hα : ∀ j : Fin K, 0 ≤ α j) (h : Fin K → FieldVec) {ζ : ℝ} (hζ : 0 < ζ) :
    ((∑ j : Fin K, (α j : ℂ) • outerMat (h j) (h j)) + (ζ : ℂ) • (1 : ChannelMat)).PosDef := by
  have hpsd : (∑ j : Fin K, (α j : ℂ) • outerMat (h j) (h j)).PosSemidef := by
    refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
    have heq : ((α j : ℂ) • outerMat (h j) (h j)) = (α j : ℝ) • outerMat (h j) (h j) := by
      ext p q; simp [Complex.real_smul]
    rw [heq]; exact (posSemidef_outerMat_self (h j)).smul (hα j)
  have hpd : ((ζ : ℂ) • (1 : ChannelMat)).PosDef := by
    have heq : ((ζ : ℂ) • (1 : ChannelMat)) = (ζ : ℝ) • (1 : ChannelMat) := by
      ext p q; simp [Complex.real_smul]
    rw [heq]; exact Matrix.PosDef.one.smul hζ
  rw [add_comm]
  exact hpd.add_posSemidef hpsd

private lemma matAct_inv_mul_of_posDef {M : ChannelMat} (hM : M.PosDef) (u : FieldVec) :
    matAct M⁻¹ (matAct M u) = u := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  rw [← matAct_mul, Matrix.nonsing_inv_mul _ hdet, matAct_one]

private lemma matAct_mul_inv_of_posDef {M : ChannelMat} (hM : M.PosDef) (u : FieldVec) :
    matAct M (matAct M⁻¹ u) = u := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  rw [← matAct_mul, Matrix.mul_nonsing_inv _ hdet, matAct_one]

/-- Two-user single-mode wavenumber subproblem counterexample with unequal weights `ρ = (1, 4)`:
pulling `ρ_k` outside the Gram sum instead of summing `ρ_j` inside the inverted matrix produces a
strictly different vector at `ζ = 1` and strictly worse subproblem and WMMSE objective values for
every positive multiplier `ζ_p > 0` satisfying the transmit power budget. -/
theorem errata_qcqp_weight_index_counterexample :
    let c : Space3 := 0
    let L : Space3 := space3Mk 1 1 1
    let μ : Measure Space3 := apertureMeasure c L
    let ρ : Fin 2 → ℝ := ![1, 4]
    let ψ : Fin 2 → FieldVec := fun _ ↦ fieldVecMk 1 0 0
    let h : Fin 2 → FieldVec := ![fieldVecMk 1 0 0, fieldVecMk 1 1 0]
    let G : Fin 2 → Space3 → ChannelMat := fun k _ ↦ outerMat (ψ k) (h k)
    let M_true : ChannelMat := (∑ j : Fin 2, (ρ j : ℂ) • outerMat (h j) (h j)) + 1
    let M_paper : ℝ → Fin 2 → ChannelMat := fun ζ_p k ↦
      ((ρ k : ℂ) • ∑ j : Fin 2, outerMat (h j) (h j)) + (ζ_p : ℂ) • 1
    let w_true : Fin 2 → FieldVec := fun k ↦ (ρ k : ℂ) • matAct M_true⁻¹ (h k)
    let w_paper : ℝ → Fin 2 → FieldVec := fun ζ_p k ↦
      (ρ k : ℂ) • matAct (M_paper ζ_p k)⁻¹ (h k)
    let P_T : ℝ := ∑ k : Fin 2, ‖w_true k‖ ^ 2
    let θ_of : (Fin 2 → FieldVec) → Fin 2 → Space3 → FieldVec := fun w k ↦
      reconstructPattern L 0 (fun n ↦ if n = 0 then w k else 0)
    let obj : (Fin 2 → FieldVec) → ℝ := fun w ↦
      ∑ k : Fin 2, ρ k *
        ((∑ j : Fin 2, ‖inner ℂ (h k) (w j)‖ ^ 2) - 2 * (inner ℂ (h k) (w k)).re)
    (∀ k : Fin 2, 0 < ρ k) ∧
      0 < P_T ∧
      M_true.PosDef ∧
      (∀ k : Fin 2, matAct (wavenumberChannel c L (G k) 0)ᴴ (ψ k) = h k) ∧
      (∀ w : Fin 2 → FieldVec,
        obj w = ∑ k : Fin 2, ρ k * patternSubproblemTerm μ G (ψ k) k (θ_of w)) ∧
      IsPowerFeasible μ P_T (θ_of w_true) ∧
      w_paper 1 ≠ w_true ∧
      (∀ ζ_p : ℝ, 0 < ζ_p → (∀ k : Fin 2, (M_paper ζ_p k).PosDef) ∧ w_paper ζ_p ≠ w_true) ∧
      (∀ ζ_p : ℝ, 0 < ζ_p → (∑ k : Fin 2, ‖w_paper ζ_p k‖ ^ 2) ≤ P_T →
        obj w_true < obj (w_paper ζ_p) ∧
          wmmseObjective μ 1 G ρ ψ (θ_of (w_paper ζ_p)) <
            wmmseObjective μ 1 G ρ ψ (θ_of w_true)) := by
  intro c L μ ρ ψ h G M_true M_paper w_true w_paper P_T θ_of obj
  have hL : ∀ i : Fin 3, 0 < L i := fun i ↦ by fin_cases i <;> simp [L]
  have hvolL : apertureVolume L = 1 := by rw [apertureVolume_def, Fin.prod_univ_three]; simp [L]
  have hbasis0 : ∀ s : Space3, fourierBasisFun L 0 s = 1 := fun s ↦ by
    rw [fourierBasisFun_def, hvolL]; simp
  have hμ_box : volume.real (apertureBox c L) = 1 := by rw [volume_apertureBox hL, hvolL]
  have hρ : ∀ k : Fin 2, 0 < ρ k := fun k ↦ by fin_cases k <;> simp [ρ]
  have hM_true_pd : M_true.PosDef := by
    have h1 : M_true =
        (∑ j : Fin 2, (ρ j : ℂ) • outerMat (h j) (h j)) + ((1 : ℝ) : ℂ) • (1 : ChannelMat) := by
      simp [M_true]
    rw [h1]; exact posDef_weighted_outerMat_add_smul_one (fun j ↦ (hρ j).le) h zero_lt_one
  have hM_paper_pd : ∀ ζ_p : ℝ, 0 < ζ_p → ∀ k : Fin 2, (M_paper ζ_p k).PosDef := by
    intro ζ_p hζ k
    have hsum : M_paper ζ_p k =
        (∑ j : Fin 2, (ρ k : ℂ) • outerMat (h j) (h j)) + (ζ_p : ℂ) • (1 : ChannelMat) := by
      dsimp [M_paper]; rw [Finset.smul_sum]
    rw [hsum]; exact posDef_weighted_outerMat_add_smul_one (fun _ ↦ (hρ k).le) h hζ
  let v₀ : FieldVec := fieldVecMk (5 / 14) (-4 / 14) 0
  have hMv₀ : matAct M_true v₀ = (ρ 0 : ℂ) • h 0 := by
    have hM_exp : M_true =
        (ρ 0 : ℂ) • outerMat (h 0) (h 0) + (ρ 1 : ℂ) • outerMat (h 1) (h 1) + 1 := by
      dsimp [M_true]; rw [Fin.sum_univ_two]
    rw [hM_exp]; ext i; fin_cases i <;>
      simp [v₀, ρ, h, matAct_outerMat, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three] <;> norm_num
  have hw_true_0 : w_true 0 = v₀ := by
    change (ρ 0 : ℂ) • matAct M_true⁻¹ (h 0) = v₀
    rw [← matAct_smul_right, ← hMv₀, matAct_inv_mul_of_posDef hM_true_pd]
  have hPT_pos : 0 < P_T := by
    dsimp [P_T]; rw [Fin.sum_univ_two, hw_true_0]
    have hv₀_pos : 0 < ‖v₀‖ ^ 2 := by rw [norm_sq_fieldVecMk]; norm_num
    linarith [sq_nonneg ‖w_true 1‖]
  have hΩ : ∀ k : Fin 2, wavenumberChannel c L (G k) 0 = outerMat (ψ k) (h k) := fun k ↦ by
    ext p q; rw [wavenumberChannel_apply]; simp [G, hbasis0, hμ_box]
  have hψ_inner : ∀ k : Fin 2, inner ℂ (ψ k) (ψ k) = 1 := fun k ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp [ψ]
  have hΩ_adj : ∀ k : Fin 2, matAct (wavenumberChannel c L (G k) 0)ᴴ (ψ k) = h k := fun k ↦ by
    rw [hΩ k, outerMat_conjTranspose, matAct_outerMat, hψ_inner k, one_smul]
  have hθ_eq_const : ∀ (w : Fin 2 → FieldVec) (k : Fin 2) (s : Space3),
      θ_of w k s = w k := fun w k s ↦ by
    simp [θ_of, reconstructPattern_def, wavenumberBox_zero_eq, hbasis0 s]
  have heff_θ : ∀ (w : Fin 2 → FieldVec) (k j : Fin 2),
      effectiveChannel μ G (θ_of w) k j = (inner ℂ (h k) (w j)) • ψ k := fun w k j ↦ by
    rw [effectiveChannel_def]
    have hpt : (fun s : Space3 ↦ matAct (G k s) (θ_of w j s)) =
        fun _ ↦ (inner ℂ (h k) (w j)) • ψ k := funext fun s ↦ by rw [hθ_eq_const, matAct_outerMat]
    rw [hpt, integral_const, show μ.real Set.univ = 1 by
      rw [show μ = volume.restrict (apertureBox c L) from apertureMeasure_def c L,
        measureReal_restrict_apply_univ, hμ_box], one_smul]
  have hobj_eq : ∀ w : Fin 2 → FieldVec,
      obj w = ∑ k : Fin 2, ρ k * patternSubproblemTerm μ G (ψ k) k (θ_of w) := fun w ↦ by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [patternSubproblemTerm_def, desiredChannel_def]
    simp_rw [heff_θ, inner_smul_right, hψ_inner k, mul_one]
  have hfeas_true : IsPowerFeasible μ P_T (θ_of w_true) := by
    rw [isPowerFeasible_iff]; refine ⟨fun k ↦ memLp_reconstructPattern c L 0 _, ?_⟩
    rw [transmitPower_def]
    have hp : (∑ k : Fin 2, ∫ s, ‖θ_of w_true k s‖ ^ 2 ∂μ) = P_T :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [← userPower_def, userPower_reconstructPattern hL 0 _, wavenumberBox_zero_eq,
          Finset.sum_singleton]; simp
    exact hp.le
  have hw_ne : ∀ ζ_p : ℝ, 0 < ζ_p → w_paper ζ_p ≠ w_true := by
    intro ζ_p hζ heq
    have heq0 : w_paper ζ_p 0 = v₀ := hw_true_0 ▸ congrFun heq 0
    have hact : matAct (M_paper ζ_p 0) v₀ = (ρ 0 : ℂ) • h 0 := by
      rw [← heq0]; change matAct (M_paper ζ_p 0) ((ρ 0 : ℂ) • matAct (M_paper ζ_p 0)⁻¹ (h 0)) = _
      rw [matAct_smul_right, matAct_mul_inv_of_posDef (hM_paper_pd ζ_p hζ 0)]
    have hMp_exp : M_paper ζ_p 0 =
        (ρ 0 : ℂ) • (outerMat (h 0) (h 0) + outerMat (h 1) (h 1)) + (ζ_p : ℂ) • 1 := by
      dsimp [M_paper]; rw [Fin.sum_univ_two]
    have hc0 : (matAct (M_paper ζ_p 0) v₀ 0).re = 1 := by
      simpa [ρ, h] using congrArg (fun u : FieldVec ↦ (u 0).re) hact
    have hc1 : (matAct (M_paper ζ_p 0) v₀ 1).re = 0 := by
      simpa [ρ, h] using congrArg (fun u : FieldVec ↦ (u 1).re) hact
    have heval0 : (matAct (M_paper ζ_p 0) v₀ 0).re = (6 + 5 * ζ_p) / 14 := by
      rw [hMp_exp]; simp only [matAct_add_left, matAct_smul_left, matAct_one, matAct_outerMat]
      simp [v₀, ρ, h, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring
    have heval1 : (matAct (M_paper ζ_p 0) v₀ 1).re = (1 - 4 * ζ_p) / 14 := by
      rw [hMp_exp]; simp only [matAct_add_left, matAct_smul_left, matAct_one, matAct_outerMat]
      simp [v₀, ρ, h, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring
    linarith
  have hquad_M : ∀ u : FieldVec,
      (inner ℂ u (matAct M_true u)).re =
        (∑ k : Fin 2, ρ k * ‖inner ℂ (h k) u‖ ^ 2) + ‖u‖ ^ 2 := fun u ↦ by
    have hM_exp : M_true =
        (ρ 0 : ℂ) • outerMat (h 0) (h 0) + (ρ 1 : ℂ) • outerMat (h 1) (h 1) + 1 := by
      dsimp [M_true]; rw [Fin.sum_univ_two]
    rw [hM_exp, Fin.sum_univ_two]
    simp only [matAct_add_left, matAct_smul_left, matAct_outerMat, matAct_one, inner_add_right,
      inner_smul_right, Complex.add_re]
    have hsq : ∀ k : Fin 2,
        ((ρ k : ℂ) * (inner ℂ (h k) u * inner ℂ u (h k))).re = ρ k * ‖inner ℂ (h k) u‖ ^ 2 :=
      fun k ↦ by rw [← inner_conj_symm (h k) u, mul_comm (conj _), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, RCLike.norm_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
    have huu : (inner ℂ u u).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
    rw [hsq 0, hsq 1, huu]
  have hstrict_min : ∀ w : Fin 2 → FieldVec,
      (∑ j : Fin 2, ‖w j‖ ^ 2) ≤ P_T → w ≠ w_true → obj w_true < obj w := by
    intro w hw_pow hw_diff
    have haug : ∀ u : Fin 2 → FieldVec,
        obj u + ∑ j : Fin 2, ‖u j‖ ^ 2 = ∑ j : Fin 2,
          ((inner ℂ (u j) (matAct M_true (u j))).re - 2 * ρ j * (inner ℂ (h j) (u j)).re) :=
      fun u ↦ by simp only [obj, Fin.sum_univ_two, hquad_M]; ring
    have hkkt : ∀ j : Fin 2, matAct M_true (w_true j) = (ρ j : ℂ) • h j := fun j ↦ by
      change matAct M_true ((ρ j : ℂ) • matAct M_true⁻¹ (h j)) = _
      rw [matAct_smul_right, matAct_mul_inv_of_posDef hM_true_pd]
    have hsq_j : ∀ j : Fin 2,
        ((inner ℂ (w j) (matAct M_true (w j))).re - 2 * ρ j * (inner ℂ (h j) (w j)).re) -
          ((inner ℂ (w_true j) (matAct M_true (w_true j))).re -
            2 * ρ j * (inner ℂ (h j) (w_true j)).re) =
          (inner ℂ (w j - w_true j) (matAct M_true (w j - w_true j))).re := fun j ↦ by
      have hsub : matAct M_true (w j - w_true j) =
          matAct M_true (w j) - matAct M_true (w_true j) := by
        simp_rw [matAct_def]; exact map_sub M_true.toEuclideanLin (w j) (w_true j)
      rw [hsub, inner_sub_left, inner_sub_right, inner_sub_right, hkkt j]
      simp only [Complex.sub_re, inner_smul_right]
      have hsymm : (inner ℂ (w_true j) (matAct M_true (w j))).re =
          ρ j * (inner ℂ (h j) (w j)).re := by
        rw [inner_matAct_adj, hM_true_pd.isHermitian.eq, hkkt j, inner_smul_left,
          Complex.conj_ofReal, Complex.re_ofReal_mul]
      have hre : ∀ v : FieldVec, ((ρ j : ℂ) * inner ℂ v (h j)).re =
          ρ j * (inner ℂ (h j) v).re := fun v ↦ by
        rw [Complex.re_ofReal_mul, ← inner_conj_symm (h j) v, Complex.conj_re]
      linarith [hre (w j), hre (w_true j)]
    have hdiff_aug : (obj w + ∑ j : Fin 2, ‖w j‖ ^ 2) - (obj w_true + P_T) =
        ∑ j : Fin 2, (inner ℂ (w j - w_true j) (matAct M_true (w j - w_true j))).re := by
      change (obj w + ∑ j : Fin 2, ‖w j‖ ^ 2) - (obj w_true + ∑ j : Fin 2, ‖w_true j‖ ^ 2) = _
      rw [haug w, haug w_true, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hsq_j j
    have hnonneg : ∀ j : Fin 2,
        0 ≤ (inner ℂ (w j - w_true j) (matAct M_true (w j - w_true j))).re := fun j ↦ by
      rw [inner_matAct_right]
      exact (Complex.nonneg_iff.mp
        (hM_true_pd.posSemidef.dotProduct_mulVec_nonneg (w j - w_true j).ofLp)).1
    have hpos_sum :
        0 < ∑ j : Fin 2, (inner ℂ (w j - w_true j) (matAct M_true (w j - w_true j))).re := by
      have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 2, w j₀ ≠ w_true j₀ := by
        by_contra hall; push Not at hall; exact hw_diff (funext hall)
      have hsub_ne : (w j₀ - w_true j₀).ofLp ≠ 0 := fun h0 ↦
        sub_ne_zero.mpr hj₀ ((WithLp.ofLp_eq_zero 2).mp h0)
      have hj₀_pos : 0 < (inner ℂ (w j₀ - w_true j₀) (matAct M_true (w j₀ - w_true j₀))).re := by
        rw [inner_matAct_right]
        exact (Complex.pos_iff.mp (hM_true_pd.dotProduct_mulVec_pos hsub_ne)).1
      rw [Fin.sum_univ_two]; fin_cases j₀ <;> (dsimp at hj₀_pos; linarith [hnonneg 0, hnonneg 1])
    linarith
  refine ⟨hρ, hPT_pos, hM_true_pd, hΩ_adj, hobj_eq, hfeas_true, hw_ne 1 zero_lt_one,
    fun ζ_p hζ ↦ ⟨hM_paper_pd ζ_p hζ, hw_ne ζ_p hζ⟩, fun ζ_p hζ hpow ↦ ?_⟩
  have hlt := hstrict_min (w_paper ζ_p) hpow (hw_ne ζ_p hζ)
  refine ⟨hlt, ?_⟩
  have hwmmse := wmmseObjective_sub_eq_neg_sum_patternSubproblemTerm μ 1 G ρ ψ
    (θ_of w_true) (θ_of (w_paper ζ_p))
  rw [← hobj_eq w_true, ← hobj_eq (w_paper ζ_p)] at hwmmse
  have hmul : 0 < (1 / Real.log 2) * (obj (w_paper ζ_p) - obj w_true) :=
    mul_pos (div_pos one_pos (Real.log_pos one_lt_two)) (sub_pos.mpr hlt)
  linarith

/-! ### Part B: Joint Intended-Domain Non-Vacuity of Multi-User 3D CAP-MIMO -/

private lemma bpsk_unit_covariance :
    let ℙ : Measure (Bool × Bool) := (4 : ℝ≥0∞)⁻¹ • Measure.count
    let bpsk : Bool → ℂ := fun b ↦ if b then 1 else -1
    let X : Bool × Bool → Fin 2 → ℂ := fun ω ↦ ![bpsk ω.1, bpsk ω.2]
    IsUnitCovarianceSymbols ℙ X := by
  intro ℙ bpsk X
  have huniv : ℙ Set.univ = 1 := by
    simp only [ℙ, smul_apply, smul_eq_mul, ← Finset.coe_univ, Measure.count_apply_finset,
      Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Nat.reduceMul, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hprob : IsProbabilityMeasure ℙ := ⟨huniv⟩
  have hreal_singleton : ∀ ω : Bool × Bool, ℙ.real {ω} = 1 / 4 := by
    intro ω
    have h1 : ℙ {ω} = (4 : ℝ≥0∞)⁻¹ := by
      simp only [ℙ, smul_apply, smul_eq_mul, ← Finset.coe_singleton,
        Measure.count_apply_finset, Finset.card_singleton, Nat.cast_one, mul_one]
    rw [Measure.real, h1, ENNReal.toReal_inv]
    norm_num
  rw [isUnitCovarianceSymbols_iff]
  refine ⟨hprob, fun k ↦ ?_, fun j j' ↦ ?_⟩
  · refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rcases ω with ⟨b1, b2⟩
    fin_cases k <;> cases b1 <;> cases b2 <;> simp [X, bpsk]
  · rw [integral_fintype Integrable.of_finite]
    simp_rw [hreal_singleton, Fintype.sum_prod_type, Fintype.sum_bool]
    fin_cases j <;> fin_cases j' <;> simp [X, bpsk, Complex.real_smul] <;> norm_num

private lemma continuous_finset_sum {X ι E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_fourierBasisFun_eq {L : Space3} (hL : ∀ i : Fin 3, 0 < L i)
    (n : Fin 3 → ℤ) (s : Space3) :
    ‖fourierBasisFun L n s‖ = (Real.sqrt (apertureVolume L))⁻¹ := by
  have hsqrt : 0 < Real.sqrt (apertureVolume L) := Real.sqrt_pos.mpr (apertureVolume_pos hL)
  rw [fourierBasisFun_def, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt.le]
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I *
          ∑ i : Fin 3, ((n i : ℂ) / (L i : ℂ)) * ((s i : ℂ) - (L i : ℂ) / 2) =
        ((2 * Real.pi * ∑ i : Fin 3, ((n i : ℝ) / L i) * (s i - L i / 2) : ℝ) : ℂ) *
          Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma continuous_fourierBasisFun_local (L : Space3) (n : Fin 3 → ℤ) :
    Continuous (fourierBasisFun L n) := by
  have hfun : fourierBasisFun L n = fun s ↦
      ((Real.sqrt (apertureVolume L) : ℝ) : ℂ)⁻¹ *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ∑ i : Fin 3, ((n i : ℂ) / (L i : ℂ)) * ((s i : ℂ) - (L i : ℂ) / 2)) := by
    funext s
    exact fourierBasisFun_def L n s
  rw [hfun]
  refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul ?_))
  refine continuous_finset_sum _ fun i _ ↦ continuous_const.mul ?_
  exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).sub
    continuous_const

private lemma continuous_space3_iff {X : Type*} [TopologicalSpace X] {f : X → Space3} :
    Continuous f ↔ ∀ i : Fin 3, Continuous fun x ↦ f x i := by
  constructor
  · exact fun hf i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hf
  · intro hf
    have heq : f = fun x ↦ WithLp.toLp 2 fun i ↦ f x i := by funext x; ext i; rfl
    rw [heq]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi hf)

private lemma continuous_fieldVec_iff {X : Type*} [TopologicalSpace X] {f : X → FieldVec} :
    Continuous f ↔ ∀ i : Fin 3, Continuous fun x ↦ f x i := by
  constructor
  · exact fun hf i ↦ (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hf
  · intro hf
    have heq : f = fun x ↦ WithLp.toLp 2 fun i ↦ f x i := by funext x; ext i; rfl
    rw [heq]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi hf)

private lemma continuous_matAct_right {X : Type*} [TopologicalSpace X] (M : ChannelMat)
    {f : X → FieldVec} (hf : Continuous f) :
    Continuous fun x ↦ matAct M (f x) := by
  rw [continuous_fieldVec_iff]
  intro i
  simp_rw [matAct_ofLp, Matrix.mulVec, dotProduct]
  exact continuous_finset_sum _ fun j _ ↦
    continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp hf)

/-- Joint non-vacuity witness for the multi-user 3D CAP-MIMO system model: on the aperture box of
side lengths `L = (1/2, 1/2, 1/2)` centered at `0` with `K = 2` users, `σ = 1`, `P_T = 1`,
`κ₀ = 2π`, and `Z₀ = 377`, there exist spatially varying continuous square-integrable channels `G`,
spatially varying continuous box-periodic patterns `θ` with summable Fourier coefficients, and
independent BPSK unit-covariance symbols `(ℙ, X)` satisfying `IsPowerFeasible`, strictly positive
`sumRate`, and strictly positive `radiatedPower`. -/
theorem intended_domain_cap_mimo_nonvacuous :
    let c : Space3 := 0
    let L : Space3 := space3Mk (1 / 2) (1 / 2) (1 / 2)
    let σ : ℝ := 1
    let P_T : ℝ := 1
    let κ₀ : ℝ := 2 * Real.pi
    let Z₀ : ℝ := 377
    (∀ i : Fin 3, 0 < L i) ∧
      σ ≠ 0 ∧
      0 < P_T ∧
      0 < κ₀ ∧
      0 < Z₀ ∧
      ∃ (G : Fin 2 → Space3 → ChannelMat) (θ : Fin 2 → Space3 → FieldVec)
        (ℙ : Measure (Bool × Bool)) (X : Bool × Bool → Fin 2 → ℂ),
        (∀ (k : Fin 2) (p q : Fin 3), Continuous fun s ↦ G k s p q) ∧
        (∀ (k : Fin 2) (p q : Fin 3),
          MemLp (fun s ↦ G k s p q) 2 (apertureMeasure c L)) ∧
        (∀ k : Fin 2, ∃ s₁ ∈ apertureBox c L, ∃ s₂ ∈ apertureBox c L, G k s₁ ≠ G k s₂) ∧
        (∀ k : Fin 2, Continuous (θ k)) ∧
        (∀ k : Fin 2, ∃ s₁ ∈ apertureBox c L, ∃ s₂ ∈ apertureBox c L, θ k s₁ ≠ θ k s₂) ∧
        IsPowerFeasible (apertureMeasure c L) P_T θ ∧
        (∀ k : Fin 2, IsBoxPeriodic c L (θ k)) ∧
        (∀ k : Fin 2, Summable fun n : Fin 3 → ℤ ↦ ‖patternCoeff c L (θ k) n‖) ∧
        IsUnitCovarianceSymbols ℙ X ∧
        0 < sumRate (apertureMeasure c L) σ G θ ∧
        0 < radiatedPower (apertureMeasure c L) κ₀ Z₀ θ := by
  intro c L σ P_T κ₀ Z₀
  have hL : ∀ i : Fin 3, 0 < L i := fun i ↦ by fin_cases i <;> simp [L]
  have hκ₀ : 0 < κ₀ := by positivity
  have hZ₀ : 0 < Z₀ := by norm_num
  let μ : Measure Space3 := apertureMeasure c L
  have hμ_univ : μ.real Set.univ = 1 / 8 := by
    rw [show μ = volume.restrict (apertureBox c L) from apertureMeasure_def c L,
      measureReal_restrict_apply_univ, volume_apertureBox hL, apertureVolume_def,
      Fin.prod_univ_three]
    simp [L]; norm_num
  let a : ℝ := Real.sqrt (apertureVolume L)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (apertureVolume_pos hL)
  let m0 : Fin 3 → ℤ := ![1, 0, 0]
  let m1 : Fin 3 → ℤ := ![0, 1, 0]
  let N1 : Fin 3 → ℕ := fun _ ↦ 1
  let wk_pair : (Fin 3 → ℤ) → FieldVec → (Fin 3 → ℤ) → FieldVec := fun m e n ↦
    if n = 0 then ((a / 2 : ℝ) : ℂ) • e
    else if n = m then ((a / 1024 : ℝ) : ℂ) • e
    else 0
  let θ : Fin 2 → Space3 → FieldVec :=
    ![reconstructPattern L N1 (wk_pair m0 (fieldVecMk 1 0 0)),
      reconstructPattern L N1 (wk_pair m1 (fieldVecMk 0 1 0))]
  let G : Fin 2 → Space3 → ChannelMat := fun k s ↦
    if k = 0 then
      ((1 + Real.cos (2 * Real.pi * s 0) : ℝ) : ℂ) •
        outerMat (fieldVecMk 1 0 0) (fieldVecMk 1 0 0)
    else
      ((1 + Real.cos (2 * Real.pi * s 1) : ℝ) : ℂ) •
        outerMat (fieldVecMk 0 1 0) (fieldVecMk 0 1 0)
  have hpair_eval : ∀ (m : Fin 3 → ℤ) (e : FieldVec), m ∈ wavenumberBox N1 → m ≠ 0 →
      ∀ s : Space3, reconstructPattern L N1 (wk_pair m e) s =
        ((1 / 2 : ℂ) + ((a / 1024 : ℝ) : ℂ) * fourierBasisFun L m s) • e := by
    intro m e hm hm0 s
    let S : Finset (Fin 3 → ℤ) := {0, m}
    have h0_mem : (0 : Fin 3 → ℤ) ∈ wavenumberBox N1 := by
      rw [mem_wavenumberBox_iff]; intro i; simp [N1]
    have hsub : S ⊆ wavenumberBox N1 := fun n hn ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl <;> assumption
    have hout : ∀ n ∈ wavenumberBox N1, n ∉ S → fourierBasisFun L n s • wk_pair m e n = 0 := by
      intro n _ hn; simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [wk_pair, hn.1, hn.2]
    rw [reconstructPattern_def, ← Finset.sum_subset hsub hout, Finset.sum_pair hm0.symm]
    have hb0 : fourierBasisFun L 0 s = (a : ℂ)⁻¹ := by rw [fourierBasisFun_def]; simp [a]
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    simp only [wk_pair, ↓reduceIte, hm0, hb0, smul_smul, ← add_smul]
    congr 1; push_cast; field_simp [haC]
  have hm0_box : m0 ∈ wavenumberBox N1 := by
    rw [mem_wavenumberBox_iff]; intro i; fin_cases i <;> simp [m0, N1]
  have hm1_box : m1 ∈ wavenumberBox N1 := by
    rw [mem_wavenumberBox_iff]; intro i; fin_cases i <;> simp [m1, N1]
  have hm0_ne : m0 ≠ 0 := fun h ↦ by have := congrFun h 0; simp [m0] at this
  have hm1_ne : m1 ≠ 0 := fun h ↦ by have := congrFun h 1; simp [m1] at this
  have hpert_norm : ∀ (m : Fin 3 → ℤ) (s : Space3),
      ‖((a / 1024 : ℝ) : ℂ) * fourierBasisFun L m s‖ = 1 / 1024 := fun m s ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_fourierBasisFun_eq hL]
    change (a / 1024) * a⁻¹ = 1 / 1024; field_simp [ha_pos.ne']
  have hG_cont : ∀ (k : Fin 2) (p q : Fin 3), Continuous fun s ↦ G k s p q := fun k p q ↦ by
    fin_cases k <;> (dsimp [G]; exact (Complex.continuous_ofReal.comp (continuous_const.add
      (Real.continuous_cos.comp (continuous_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) _).continuous)))).mul continuous_const)
  have hG_lp : ∀ (k : Fin 2) (p q : Fin 3), MemLp (fun s ↦ G k s p q) 2 μ := fun k p q ↦ by
    refine MemLp.of_bound (hG_cont k p q).aestronglyMeasurable 2 (Filter.Eventually.of_forall
      fun s ↦ ?_)
    have hc : ∀ i : Fin 3, ‖((1 + Real.cos (2 * Real.pi * s i) : ℝ) : ℂ)‖ ≤ 2 := fun i ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [Real.neg_one_le_cos (2 * Real.pi * s i)])]
      linarith [Real.cos_le_one (2 * Real.pi * s i)]
    fin_cases k <;> fin_cases p <;> fin_cases q <;>
      (dsimp [G]; simp only [outerMat_apply, fieldVecMk_zero, fieldVecMk_one, fieldVecMk_two,
        map_one, map_zero, mul_one, mul_zero, norm_zero];
        first | positivity | exact hc 0 | exact hc 1)
  have hs0_mem : (0 : Space3) ∈ apertureBox c L := zero_mem_apertureBox hL
  have hsx_mem : space3Mk (1 / 4) 0 0 ∈ apertureBox c L := by
    rw [mem_apertureBox_iff]; intro i; fin_cases i <;> (simp [c, L]; norm_num)
  have hsy_mem : space3Mk 0 (1 / 4) 0 ∈ apertureBox c L := by
    rw [mem_apertureBox_iff]; intro i; fin_cases i <;> (simp [c, L]; norm_num)
  have hG_var : ∀ k : Fin 2, ∃ s₁ ∈ apertureBox c L, ∃ s₂ ∈ apertureBox c L, G k s₁ ≠ G k s₂ := by
    intro k; have harg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    fin_cases k
    · refine ⟨0, hs0_mem, space3Mk (1 / 4) 0 0, hsx_mem, fun heq ↦ ?_⟩
      have h00 := congrArg (fun M : ChannelMat ↦ (M 0 0).re) heq; dsimp [G] at h00
      simp only [outerMat_apply, fieldVecMk_zero, map_one, mul_one, mul_zero, Real.cos_zero,
        space3Mk_zero, harg, Real.cos_pi_div_two, Complex.ofReal_re] at h00; linarith
    · refine ⟨0, hs0_mem, space3Mk 0 (1 / 4) 0, hsy_mem, fun heq ↦ ?_⟩
      have h11 := congrArg (fun M : ChannelMat ↦ (M 1 1).re) heq; dsimp [G] at h11
      simp only [outerMat_apply, fieldVecMk_one, map_one, mul_one, mul_zero, Real.cos_zero,
        space3Mk_one, harg, Real.cos_pi_div_two, Complex.ofReal_re] at h11; linarith
  have hθ_cont : ∀ k : Fin 2, Continuous (θ k) := by
    have hrec_c : ∀ wk : (Fin 3 → ℤ) → FieldVec, Continuous (reconstructPattern L N1 wk) :=
      fun wk ↦ by
        rw [show reconstructPattern L N1 wk = _ from funext (reconstructPattern_def L N1 wk)]
        exact continuous_finset_sum _ fun n _ ↦
          (continuous_fourierBasisFun_local L n).smul continuous_const
    intro k; fin_cases k <;> exact hrec_c _
  have hθ_var : ∀ k : Fin 2, ∃ s₁ ∈ apertureBox c L, ∃ s₂ ∈ apertureBox c L, θ k s₁ ≠ θ k s₂ := by
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have ha1024_ne : ((a / 1024 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hvar_aux : ∀ (m : Fin 3 → ℤ) (e : FieldVec) (sm : Space3) (idx : Fin 3),
        m ∈ wavenumberBox N1 → m ≠ 0 → sm ∈ apertureBox c L → e idx = 1 →
        (∑ i : Fin 3, ((m i : ℂ) / (L i : ℂ)) * ((0 : Space3) i - (L i : ℂ) / 2)) = -1 / 2 →
        (∑ i : Fin 3, ((m i : ℂ) / (L i : ℂ)) * ((sm i : ℂ) - (L i : ℂ) / 2)) = 0 →
        ∃ s₁ ∈ apertureBox c L, ∃ s₂ ∈ apertureBox c L,
          reconstructPattern L N1 (wk_pair m e) s₁ ≠
            reconstructPattern L N1 (wk_pair m e) s₂ := by
      intro m e sm idx hmb hmn hsm he hs_z hs_m
      refine ⟨0, hs0_mem, sm, hsm, fun heq ↦ ?_⟩
      have hc := congrArg (fun v : FieldVec ↦ v idx) heq
      rw [hpair_eval m e hmb hmn 0, hpair_eval m e hmb hmn sm] at hc
      simp only [PiLp.smul_apply, he, smul_eq_mul, mul_one, add_right_inj,
        mul_eq_mul_left_iff] at hc
      have h0 := hc.resolve_right ha1024_ne
      rw [fourierBasisFun_def, fourierBasisFun_def, hs_z, hs_m,
        show 2 * (Real.pi : ℂ) * Complex.I * (-1 / 2) = -((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, mul_zero, Complex.exp_zero, mul_one] at h0
      exact mul_ne_zero two_ne_zero (inv_ne_zero haC) (by linear_combination -h0)
    intro k; fin_cases k
    · exact hvar_aux m0 _ (space3Mk (1 / 4) 0 0) 0 hm0_box hm0_ne hsx_mem (by simp)
        (by rw [Fin.sum_univ_three]; simp [m0, L]; norm_num)
        (by rw [Fin.sum_univ_three]; simp [m0, L]; norm_num)
    · exact hvar_aux m1 _ (space3Mk 0 (1 / 4) 0) 1 hm1_box hm1_ne hsy_mem (by simp)
        (by rw [Fin.sum_univ_three]; simp [m1, L]; norm_num)
        (by rw [Fin.sum_univ_three]; simp [m1, L]; norm_num)
  have hθ_norm_le : ∀ (k : Fin 2) (s : Space3), ‖θ k s‖ ≤ 3 / 4 := by
    have hbd : ∀ (m : Fin 3 → ℤ) (e : FieldVec), m ∈ wavenumberBox N1 → m ≠ 0 → ‖e‖ ^ 2 = 1 →
        ∀ s : Space3, ‖reconstructPattern L N1 (wk_pair m e) s‖ ≤ 3 / 4 := by
      intro m e hm hm0 he s
      have he1 : ‖e‖ = 1 := by nlinarith [norm_nonneg e]
      rw [hpair_eval m e hm hm0 s, norm_smul, he1, mul_one]
      have htri := norm_add_le (1 / 2 : ℂ) (((a / 1024 : ℝ) : ℂ) * fourierBasisFun L m s)
      rw [hpert_norm] at htri; have hn2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      linarith
    intro k s; fin_cases k
    · exact hbd m0 _ hm0_box hm0_ne (by rw [norm_sq_fieldVecMk]; norm_num) s
    · exact hbd m1 _ hm1_box hm1_ne (by rw [norm_sq_fieldVecMk]; norm_num) s
  have hfeas : IsPowerFeasible μ P_T θ := by
    rw [isPowerFeasible_iff]
    refine ⟨fun k ↦ by fin_cases k <;> exact memLp_reconstructPattern c L N1 _, ?_⟩
    rw [transmitPower_def, Fin.sum_univ_two]
    have hup : ∀ k : Fin 2, ∫ s, ‖θ k s‖ ^ 2 ∂μ ≤ 1 / 8 := fun k ↦ by
      have hint_sq : Integrable (fun s ↦ ‖θ k s‖ ^ 2) μ := by
        fin_cases k <;> exact (memLp_reconstructPattern c L N1 _).norm.integrable_sq
      refine (integral_mono hint_sq (integrable_const (1 : ℝ)) fun s ↦ ?_).trans ?_
      · nlinarith [hθ_norm_le k s, norm_nonneg (θ k s)]
      · rw [integral_const, smul_eq_mul, mul_one, hμ_univ]
    linarith [hup 0, hup 1]
  have hper : ∀ k : Fin 2, IsBoxPeriodic c L (θ k) := by
    have hrec_per : ∀ wk : (Fin 3 → ℤ) → FieldVec,
        IsBoxPeriodic c L (reconstructPattern L N1 wk) := fun wk ↦ by
      rw [isBoxPeriodic_iff]
      let g : UnitAddTorus (Fin 3) → FieldVec := fun t ↦ ∑ n ∈ wavenumberBox N1,
        (((Real.sqrt (apertureVolume L) : ℝ) : ℂ)⁻¹ * UnitAddTorus.mFourier n t) • wk n
      refine ⟨g, continuous_finset_sum _ fun n _ ↦
        (continuous_const.mul (UnitAddTorus.mFourier n).continuous).smul continuous_const,
        fun s _ ↦ ?_⟩
      simp only [g, reconstructPattern_def]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      congr 1; rw [fourierBasisFun_def, UnitAddTorus.mFourier, ContinuousMap.coe_mk]; congr 1
      simp_rw [fourier_coe_apply]; rw [← Complex.exp_sum, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    intro k; fin_cases k <;> exact hrec_per _
  have hsumm : ∀ k : Fin 2, Summable fun n : Fin 3 → ℤ ↦ ‖patternCoeff c L (θ k) n‖ := by
    have hrec_sum : ∀ wk : (Fin 3 → ℤ) → FieldVec,
        Summable fun n : Fin 3 → ℤ ↦ ‖patternCoeff c L (reconstructPattern L N1 wk) n‖ :=
      fun wk ↦ summable_of_ne_finset_zero (s := wavenumberBox N1) fun n hn ↦ by
        rw [patternCoeff_reconstructPattern hL N1 wk n, ite_eq_right_iff.mpr fun h ↦ (hn h).elim,
          norm_zero]
    intro k; fin_cases k <;> exact hrec_sum _
  have hsumRate_pos : 0 < sumRate μ σ G θ := by
    rw [sumRate_def, Fin.sum_univ_two]
    have hur_nonneg : ∀ k : Fin 2, 0 ≤ userRate μ σ G θ k := fun k ↦ by
      rw [userRate_eq_logb_one_add_sinr μ one_ne_zero G θ k]
      have hJinv := (posDef_interferenceCovariance μ one_ne_zero G θ k).inv
      have hnn : 0 ≤ (inner ℂ (desiredChannel μ G θ k)
          (matAct (interferenceCovariance μ σ G θ k)⁻¹ (desiredChannel μ G θ k))).re := by
        rw [inner_matAct_right]; exact (Complex.nonneg_iff.mp
          (hJinv.posSemidef.dotProduct_mulVec_nonneg (desiredChannel μ G θ k).ofLp)).1
      exact Real.logb_nonneg one_lt_two (by linarith)
    have hα0_ne : desiredChannel μ G θ 0 ≠ 0 := by
      rw [desiredChannel_def, effectiveChannel_def]
      let cfun : Space3 → ℂ := fun s ↦ ((1 + Real.cos (2 * Real.pi * s 0) : ℝ) : ℂ) *
        ((1 / 2 : ℂ) + ((a / 1024 : ℝ) : ℂ) * fourierBasisFun L m0 s)
      have hpt : ∀ s : Space3, matAct (G 0 s) (θ 0 s) = cfun s • fieldVecMk 1 0 0 := fun s ↦ by
        change matAct (((1 + Real.cos (2 * Real.pi * s 0) : ℝ) : ℂ) •
          outerMat (fieldVecMk 1 0 0) (fieldVecMk 1 0 0))
          (reconstructPattern L N1 (wk_pair m0 (fieldVecMk 1 0 0)) s) = _
        rw [hpair_eval m0 _ hm0_box hm0_ne s, matAct_smul_left, matAct_smul_right, matAct_outerMat]
        have he0 : inner ℂ (fieldVecMk 1 0 0) (fieldVecMk 1 0 0) = 1 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp
        rw [he0, one_smul, smul_smul]
      simp_rw [hpt]
      have hcfun_cont : Continuous cfun :=
        (Complex.continuous_ofReal.comp (continuous_const.add
          (Real.continuous_cos.comp (continuous_const.mul
            (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)))).mul
          (continuous_const.add (continuous_const.mul (continuous_fourierBasisFun_local L m0)))
      have hcfun_int : Integrable cfun μ :=
        Integrable.of_bound hcfun_cont.aestronglyMeasurable 2 (Filter.Eventually.of_forall
          fun s ↦ by
            dsimp [cfun]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [Real.neg_one_le_cos (2 * Real.pi * s 0)])]
            have htri := norm_add_le (1 / 2 : ℂ) (((a / 1024 : ℝ) : ℂ) * fourierBasisFun L m0 s)
            rw [hpert_norm] at htri; have hn2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
            nlinarith [Real.cos_le_one (2 * Real.pi * s 0),
              Real.neg_one_le_cos (2 * Real.pi * s 0)])
      have hre_ge : ∀ᵐ s ∂μ, (1 / 4 : ℝ) ≤ (cfun s).re := by
        rw [show μ = volume.restrict (apertureBox c L) from apertureMeasure_def c L]
        filter_upwards [ae_restrict_mem (measurableSet_apertureBox c L)] with s hs
        have hs0 : |s 0| ≤ 1 / 4 := by
          have h := (mem_apertureBox_iff c L s).mp hs 0
          simp only [c, L, PiLp.zero_apply, sub_zero, space3Mk_zero] at h; linarith
        have hcos_nn : 0 ≤ Real.cos (2 * Real.pi * s 0) := by
          rw [abs_le] at hs0
          refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;> nlinarith [hs0.1, hs0.2, Real.pi_pos]
        dsimp [cfun]; rw [Complex.re_ofReal_mul, Complex.add_re]
        have hre_half : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
        have habs := Complex.abs_re_le_norm (((a / 1024 : ℝ) : ℂ) * fourierBasisFun L m0 s)
        rw [hpert_norm] at habs; nlinarith [abs_le.mp habs]
      have hcfun_re_int : Integrable (fun s ↦ (cfun s).re) μ :=
        Complex.reCLM.integrable_comp hcfun_int
      have hpos_int : 0 < ∫ s, (cfun s).re ∂μ := by
        have hle := integral_mono_ae (integrable_const (1 / 4 : ℝ)) hcfun_re_int hre_ge
        rw [integral_const, smul_eq_mul, hμ_univ] at hle; linarith
      intro hzero; rw [integral_smul_const] at hzero
      have hc0 := congrArg (fun v : FieldVec ↦ (v 0).re) hzero
      simp only [PiLp.smul_apply, fieldVecMk_zero, smul_eq_mul, mul_one, PiLp.zero_apply,
        Complex.zero_re] at hc0
      have hint_re : (∫ s, cfun s ∂μ).re = ∫ s, (cfun s).re ∂μ := (integral_re hcfun_int).symm
      rw [hint_re] at hc0; linarith
    have hur0_pos : 0 < userRate μ σ G θ 0 := by
      rw [userRate_eq_logb_one_add_sinr μ one_ne_zero G θ 0]
      have hJinv := (posDef_interferenceCovariance μ one_ne_zero G θ 0).inv
      have hne_lp : (desiredChannel μ G θ 0).ofLp ≠ 0 := fun h0 ↦
        hα0_ne ((WithLp.ofLp_eq_zero 2).mp h0)
      have hsinr_pos : 0 < (inner ℂ (desiredChannel μ G θ 0)
          (matAct (interferenceCovariance μ σ G θ 0)⁻¹ (desiredChannel μ G θ 0))).re := by
        rw [inner_matAct_right]; exact (Complex.pos_iff.mp (hJinv.dotProduct_mulVec_pos hne_lp)).1
      exact Real.logb_pos one_lt_two (by linarith)
    linarith [hur_nonneg 1]
  have hrad_pos : 0 < radiatedPower μ κ₀ Z₀ θ := by
    rw [radiatedPower_def]
    let Ker : ℝ × ℝ → Space3 → Fin 2 → FieldVec := fun p s k ↦
      Complex.exp (-Complex.I * (inner ℝ (planeWaveVector κ₀ p.1 p.2) s : ℂ)) •
        matAct (transverseProj (sphericalDir p.1 p.2)) (θ k s)
    let V : Fin 2 → ℝ × ℝ → FieldVec := fun k p ↦ ∫ s, Ker p s k ∂μ
    have hsphere_cont : Continuous fun p : ℝ × ℝ ↦ sphericalDir p.1 p.2 := by
      rw [continuous_space3_iff, forall_fin_three]; simp_rw [sphericalDir_def]
      refine ⟨?_, ?_, ?_⟩
      · simp only [space3Mk_zero]
        exact (Real.continuous_cos.comp continuous_snd).mul
          (Real.continuous_sin.comp continuous_fst)
      · simp only [space3Mk_one]
        exact (Real.continuous_sin.comp continuous_snd).mul
          (Real.continuous_sin.comp continuous_fst)
      · simp only [space3Mk_two]; exact Real.continuous_cos.comp continuous_fst
    have htrans_act_cont : ∀ v : FieldVec,
        Continuous fun p : ℝ × ℝ ↦ matAct (transverseProj (sphericalDir p.1 p.2)) v := fun v ↦ by
      rw [continuous_fieldVec_iff]; intro i
      have hform : (fun p : ℝ × ℝ ↦ matAct (transverseProj (sphericalDir p.1 p.2)) v i) =
          fun p ↦ v i - ∑ j : Fin 3,
            (sphericalDir p.1 p.2 i : ℂ) * (sphericalDir p.1 p.2 j : ℂ) * v j := funext fun p ↦ by
        rw [matAct_ofLp, transverseProj_of_ne_zero (sphericalDir_ne_zero p.1 p.2),
          norm_sphericalDir p.1 p.2]
        simp [Matrix.mulVec, dotProduct, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib,
          mul_assoc]
      rw [hform]; refine continuous_const.sub (continuous_finset_sum _ fun j _ ↦ ?_)
      exact ((Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hsphere_cont)).mul
        (Complex.continuous_ofReal.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hsphere_cont))).mul continuous_const
    have hker_le1 : ∀ (k : Fin 2) (p : ℝ × ℝ) (s : Space3), ‖Ker p s k‖ ≤ 1 := fun k p s ↦ by
      have hexp1 :
          ‖Complex.exp (-Complex.I * (inner ℝ (planeWaveVector κ₀ p.1 p.2) s : ℂ))‖ = 1 := by
        rw [show -Complex.I * (inner ℝ (planeWaveVector κ₀ p.1 p.2) s : ℂ) =
          ((-inner ℝ (planeWaveVector κ₀ p.1 p.2) s : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      dsimp [Ker]; rw [norm_smul, hexp1, one_mul]
      exact (norm_matAct_transverseProj_le _ _).trans ((hθ_norm_le k s).trans (by norm_num))
    have hker_s_cont : ∀ (k : Fin 2) (p : ℝ × ℝ), Continuous fun s : Space3 ↦ Ker p s k :=
      fun k p ↦ (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).smul
        (continuous_matAct_right (transverseProj (sphericalDir p.1 p.2)) (hθ_cont k))
    have hV_cont : ∀ k : Fin 2, Continuous (V k) := fun k ↦ by
      refine continuous_of_dominated (bound := fun _ : Space3 ↦ (1 : ℝ))
        (fun p ↦ (hker_s_cont k p).aestronglyMeasurable)
        (fun p ↦ Filter.Eventually.of_forall (hker_le1 k p)) (integrable_const 1)
        (Filter.Eventually.of_forall fun s ↦ ?_)
      have hpwv : Continuous fun p : ℝ × ℝ ↦ planeWaveVector κ₀ p.1 p.2 := by
        simp_rw [planeWaveVector_def]; exact (continuous_const (y := κ₀)).smul hsphere_cont
      exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (hpwv.inner continuous_const)))).smul (htrans_act_cont (θ k s))
    let F : ℝ × ℝ → ℝ := fun p ↦ (∑ k : Fin 2, ‖V k p‖ ^ 2) * Real.sin p.1
    have hF_cont : Continuous F :=
      (continuous_finset_sum _ fun k _ ↦ (hV_cont k).norm.pow 2).mul
        (Real.continuous_sin.comp continuous_fst)
    have hV_le : ∀ (k : Fin 2) (p : ℝ × ℝ), ‖V k p‖ ≤ 1 := fun k p ↦ by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint_ker : Integrable (fun s ↦ ‖Ker p s k‖) μ :=
        Integrable.of_bound (hker_s_cont k p).norm.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun s ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hker_le1 k p s)
      refine (integral_mono hint_ker (integrable_const (1 : ℝ)) (hker_le1 k p)).trans ?_
      rw [integral_const, smul_eq_mul, mul_one, hμ_univ]; norm_num
    let g : ℝ → ℝ := fun ϕ ↦ ∫ φ in Set.Ico (-Real.pi) Real.pi, F (ϕ, φ)
    have hg_cont : Continuous g := by
      have : Fact (volume (Set.Ico (-Real.pi) Real.pi) < ⊤) := ⟨measure_Ico_lt_top⟩
      refine continuous_of_dominated (bound := fun _ : ℝ ↦ (2 : ℝ))
        (fun ϕ ↦ (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun ϕ ↦ Filter.Eventually.of_forall fun φ ↦ ?_) (integrable_const 2)
        (Filter.Eventually.of_forall fun φ ↦ hF_cont.comp (continuous_id.prodMk continuous_const))
      dsimp [F]; rw [Fin.sum_univ_two, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ‖V 0 (ϕ, φ)‖ ^ 2 + ‖V 1 (ϕ, φ)‖ ^ 2)]
      nlinarith [hV_le 0 (ϕ, φ), hV_le 1 (ϕ, φ), Real.abs_sin_le_one ϕ,
        norm_nonneg (V 0 (ϕ, φ)), norm_nonneg (V 1 (ϕ, φ))]
    have hF_center_pos : 0 < F (Real.pi / 2, Real.pi / 2) := by
      have hsd : sphericalDir (Real.pi / 2) (Real.pi / 2) = space3Mk 0 1 0 := by
        ext i; fin_cases i <;> simp [sphericalDir_def]
      have hpw : planeWaveVector κ₀ (Real.pi / 2) (Real.pi / 2) = space3Mk 0 (2 * Real.pi) 0 := by
        rw [planeWaveVector_def, hsd]; ext i; fin_cases i <;> simp [κ₀]
      have hproj_e0 : matAct (transverseProj (space3Mk 0 1 0)) (fieldVecMk 1 0 0) =
          fieldVecMk 1 0 0 := by
        rw [transverseProj_of_ne_zero (hsd ▸ sphericalDir_ne_zero _ _),
          show ‖space3Mk 0 1 0‖ = 1 from hsd ▸ norm_sphericalDir _ _]
        ext i; fin_cases i <;> simp [matAct_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      let cfun : Space3 → ℂ := fun s ↦
        Complex.exp (((-2 * Real.pi * s 1 : ℝ) : ℂ) * Complex.I) *
          ((1 / 2 : ℂ) + ((a / 1024 : ℝ) : ℂ) * fourierBasisFun L m0 s)
      have hker0 : ∀ s : Space3, Ker (Real.pi / 2, Real.pi / 2) s 0 =
          cfun s • fieldVecMk 1 0 0 := fun s ↦ by
        dsimp [Ker, cfun, θ]
        rw [hsd, hpw, hpair_eval m0 _ hm0_box hm0_ne s, matAct_smul_right, hproj_e0, smul_smul]
        have hin : inner ℝ (space3Mk 0 (2 * Real.pi) 0) s = 2 * Real.pi * s 1 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp; ring
        congr 2; congr 1; rw [hin]; push_cast; ring
      have hcfun_cont : Continuous cfun :=
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul
          (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)).mul continuous_const)).mul
          (continuous_const.add (continuous_const.mul (continuous_fourierBasisFun_local L m0)))
      have hcfun_int : Integrable cfun μ :=
        Integrable.of_bound hcfun_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall
          fun s ↦ by
            dsimp [cfun]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
            have htri := norm_add_le (1 / 2 : ℂ) (((a / 1024 : ℝ) : ℂ) * fourierBasisFun L m0 s)
            rw [hpert_norm] at htri; have hn2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
            linarith)
      let rmain : Space3 → ℝ := fun s ↦ (1 / 2) * Real.cos (2 * Real.pi * s 1)
      have hrmain_int : Integrable rmain μ :=
        Integrable.of_bound (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul
          (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous))).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun s ↦ by
            dsimp [rmain]; rw [abs_mul]; nlinarith [Real.abs_cos_le_one (2 * Real.pi * s 1),
              abs_nonneg (Real.cos (2 * Real.pi * s 1))])
      set Bsmall : Set Space3 := apertureBox 0 (space3Mk (1 / 4) (1 / 4) (1 / 4)) with hBs_def
      have hBs_sub : Bsmall ⊆ apertureBox c L := fun s hs ↦ by
        rw [hBs_def, mem_apertureBox_iff, forall_fin_three] at hs
        rw [mem_apertureBox_iff, forall_fin_three]
        simp only [c, L, PiLp.zero_apply, sub_zero, space3Mk_zero, space3Mk_one,
          space3Mk_two] at hs ⊢
        exact ⟨by linarith, by linarith, by linarith⟩
      have hrmain_nn : ∀ᵐ s ∂μ, 0 ≤ rmain s := by
        rw [show μ = volume.restrict (apertureBox c L) from apertureMeasure_def c L]
        filter_upwards [ae_restrict_mem (measurableSet_apertureBox c L)] with s hs
        have hs1 : |s 1| ≤ 1 / 4 := by
          have h := (mem_apertureBox_iff c L s).mp hs 1
          simp only [c, L, PiLp.zero_apply, sub_zero, space3Mk_one] at h; linarith
        rw [abs_le] at hs1
        have hcos_nn : 0 ≤ Real.cos (2 * Real.pi * s 1) := by
          refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;> nlinarith [hs1.1, hs1.2, Real.pi_pos]
        dsimp [rmain]; linarith
      have hrmain_ge : (1 / 256 : ℝ) ≤ ∫ s, rmain s ∂μ := by
        have hsub_int : (∫ s in Bsmall, rmain s ∂μ) ≤ ∫ s, rmain s ∂μ := by
          simpa using setIntegral_le_integral hrmain_int hrmain_nn
        have hrestrict_eq : μ.restrict Bsmall = volume.restrict Bsmall := by
          rw [show μ = volume.restrict (apertureBox c L) from apertureMeasure_def c L,
            Measure.restrict_restrict (by rw [hBs_def]; exact measurableSet_apertureBox _ _),
            Set.inter_eq_left.mpr hBs_sub]
        have hBs_ge : ∀ᵐ s ∂(volume.restrict Bsmall), (1 / 4 : ℝ) ≤ rmain s := by
          filter_upwards [ae_restrict_mem
            (by rw [hBs_def]; exact measurableSet_apertureBox _ _)] with s hs
          have hs1 : |s 1| ≤ 1 / 8 := by
            rw [hBs_def] at hs; have := (mem_apertureBox_iff _ _ s).mp hs 1
            simp only [PiLp.zero_apply, sub_zero, space3Mk_one] at this; linarith
          have hle_pi3 : |2 * Real.pi * s 1| ≤ Real.pi / 3 := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]; nlinarith [Real.pi_pos]
          have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
            (by linarith [Real.pi_pos]) hle_pi3
          rw [Real.cos_pi_div_three, Real.cos_abs] at h1; dsimp [rmain]; linarith
        have hBs_L : ∀ i : Fin 3, 0 < space3Mk (1 / 4) (1 / 4) (1 / 4) i :=
          fun i ↦ by fin_cases i <;> simp
        have hBs_fin : Fact (volume Bsmall < ⊤) := ⟨by
          rw [hBs_def, volume_apertureBox_ennreal hBs_L]; exact ENNReal.ofReal_lt_top⟩
        have hlow : (∫ _s in Bsmall, (1 / 4 : ℝ)) ≤ ∫ s in Bsmall, rmain s ∂μ := by
          rw [hrestrict_eq]
          exact integral_mono_ae (integrable_const (1 / 4 : ℝ))
            (hrestrict_eq ▸ hrmain_int.restrict) hBs_ge
        rw [setIntegral_const, smul_eq_mul, hBs_def, volume_apertureBox hBs_L, apertureVolume_def,
          Fin.prod_univ_three] at hlow
        simp only [space3Mk_zero, space3Mk_one, space3Mk_two] at hlow; linarith
      have hre_lower : ∀ s : Space3, rmain s - 1 / 1024 ≤ (cfun s).re := fun s ↦ by
        dsimp [cfun, rmain]; rw [mul_add, Complex.add_re]
        have h1 : (Complex.exp (((-2 * Real.pi * s 1 : ℝ) : ℂ) * Complex.I) * (1 / 2 : ℂ)).re =
            (1 / 2) * Real.cos (2 * Real.pi * s 1) := by
          rw [Complex.exp_mul_I, add_mul, Complex.add_re, ← Complex.ofReal_cos,
            ← Complex.ofReal_sin, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm (_ * Complex.I), ← mul_assoc,
            ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero,
            show (-2 * Real.pi * s 1 : ℝ) = -(2 * Real.pi * s 1) by ring, Real.cos_neg]; ring
        have habs := Complex.abs_re_le_norm
          (Complex.exp (((-2 * Real.pi * s 1 : ℝ) : ℂ) * Complex.I) *
            (((a / 1024 : ℝ) : ℂ) * fourierBasisFun L m0 s))
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hpert_norm] at habs
        linarith [abs_le.mp habs]
      have hcfun_re_pos : 0 < ∫ s, (cfun s).re ∂μ := by
        have hsub_int : Integrable (fun s ↦ rmain s - 1 / 1024) μ :=
          hrmain_int.sub (integrable_const (1 / 1024 : ℝ))
        have hcfun_re_int : Integrable (fun s ↦ (cfun s).re) μ :=
          Complex.reCLM.integrable_comp hcfun_int
        have hmono := integral_mono hsub_int hcfun_re_int hre_lower
        rw [integral_sub hrmain_int (integrable_const (1 / 1024 : ℝ)), integral_const,
          smul_eq_mul, hμ_univ] at hmono; linarith
      have hV0_re : (V 0 (Real.pi / 2, Real.pi / 2) 0).re = ∫ s, (cfun s).re ∂μ := by
        have hV0_eq : V 0 (Real.pi / 2, Real.pi / 2) =
            (∫ s, cfun s ∂μ) • fieldVecMk 1 0 0 := by
          dsimp [V]; simp_rw [hker0]; exact integral_smul_const cfun (fieldVecMk 1 0 0)
        rw [hV0_eq]; simp only [PiLp.smul_apply, fieldVecMk_zero, smul_eq_mul, mul_one]
        exact (integral_re hcfun_int).symm
      have hV0_pos : 0 < ‖V 0 (Real.pi / 2, Real.pi / 2)‖ :=
        lt_of_lt_of_le hcfun_re_pos (hV0_re ▸ (Complex.re_le_norm _).trans
          (PiLp.norm_apply_le _ 0))
      dsimp [F]; rw [Fin.sum_univ_two, Real.sin_pi_div_two, mul_one]
      nlinarith [sq_pos_of_pos hV0_pos, sq_nonneg ‖V 1 (Real.pi / 2, Real.pi / 2)‖]
    have hg_pi2_pos : 0 < g (Real.pi / 2) := by
      dsimp [g]; rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      refine intervalIntegral.integral_pos (by linarith [Real.pi_pos])
        (hF_cont.comp (continuous_const.prodMk continuous_id)).continuousOn (fun φ _ ↦ ?_)
        ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hF_center_pos⟩
      dsimp [F]; rw [Real.sin_pi_div_two, mul_one]; exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have hg_nonneg : ∀ ϕ ∈ Set.Ioc 0 Real.pi, 0 ≤ g ϕ := fun ϕ hϕ ↦
      setIntegral_nonneg measurableSet_Ico fun φ _ ↦ mul_nonneg
        (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
        (Real.sin_nonneg_of_nonneg_of_le_pi hϕ.1.le hϕ.2)
    have houter_pos : 0 < ∫ ϕ in Set.Ico 0 Real.pi, g ϕ := by
      rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le Real.pi_pos.le]
      exact intervalIntegral.integral_pos Real.pi_pos hg_cont.continuousOn hg_nonneg
        ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hg_pi2_pos⟩
    exact mul_pos (by positivity : 0 < κ₀ ^ 2 * Z₀ / (32 * Real.pi ^ 2)) houter_pos
  exact ⟨hL, one_ne_zero, zero_lt_one, hκ₀, hZ₀, G, θ,
    (4 : ℝ≥0∞)⁻¹ • Measure.count,
    fun ω ↦ ![if ω.1 then 1 else -1, if ω.2 then 1 else -1],
    hG_cont, hG_lp, hG_var, hθ_cont, hθ_var, hfeas, hper, hsumm, bpsk_unit_covariance,
    hsumRate_pos, hrad_pos⟩

end

end Papers.arxiv_2111_08630
