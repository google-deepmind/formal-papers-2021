module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. R. Parthasarathy,
"A pedagogical note on the computation of relative entropy of two n-mode gaussian states",
arXiv:2102.06708 (v2), https://arxiv.org/abs/2102.06708. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06708.GaussianOperators

import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Thermal Operators, Glauber–Sudarshan P-Representation, and the Section 4 Structure Theorem

This module constructs the single-mode and $n$-mode thermal density operators `thermalOp` and
`prodThermalOp` on `BosonFockSpace`, computes the 1-mode coherent-state Fock expansion and the
Glauber–Sudarshan P-representation formula for `opCharFun (prodThermalOp s)`, and constructs the
canonical Fock-space Gaussian density operator `gaussianDensityOp ρ` satisfying
`opCharFun (gaussianDensityOp ρ) = charFun ρ`, proving the Section 4 structure theorem, uniqueness
of the inverse-temperature parameters, and Weyl/metaplectic covariance from K. R. Parthasarathy,
*"A pedagogical note on the computation of relative entropy of two $n$-mode gaussian states"*,
`arXiv:2102.06708v2`.

## Main declarations

* `Papers.«arxiv-2102.06708».thermalOp`, `Papers.«arxiv-2102.06708».prodThermalOp`,
  `Papers.«arxiv-2102.06708».isDensityOp_thermalOp`,
  `Papers.«arxiv-2102.06708».isDensityOp_prodThermalOp`,
  `Papers.«arxiv-2102.06708».tendsto_thermalOp_atTop`:
  single-mode and $n$-mode thermal density operators and zero-temperature convergence
  (Section 4, Eq. 4.1, lines 234–241, 248).
* `Papers.«arxiv-2102.06708».inner_fockBasis_coherentState_one`,
  `Papers.«arxiv-2102.06708».opCharFun_thermalOp`,
  `Papers.«arxiv-2102.06708».inner_fockBasis_weylUnitary_eq_prod`,
  `Papers.«arxiv-2102.06708».opCharFun_prodThermalOp`:
  coherent-state Fock coefficients, Glauber–Sudarshan P-representation, and characteristic function
  of product thermal states.
* `Papers.«arxiv-2102.06708».opCharFun_conjCLM_weylUnitary`,
  `Papers.«arxiv-2102.06708».opCharFun_conjCLM_metaplecticUnitary`,
  `Papers.«arxiv-2102.06708».gaussianDensityOp`,
  `Papers.«arxiv-2102.06708».opCharFun_gaussianDensityOp`,
  `Papers.«arxiv-2102.06708».eq_gaussianDensityOp_of_opCharFun_eq`,
  `Papers.«arxiv-2102.06708».gaussianDensityOp_injective`,
  `Papers.«arxiv-2102.06708».exists_gaussianDensityOp_standardForm`,
  `Papers.«arxiv-2102.06708».gaussianStructureParams_unique`:
  Fock-space Gaussian density operators, Section 4 structure theorem (Eq. 4.3–4.5), parameter
  uniqueness, and Weyl/metaplectic/disentangling conjugation identities (Eq. 2.17, 2.21, 5.11–5.14).

## Source correspondence

* Section 4, Eq. (4.1), (4.3)–(4.5), lines 234–262: all declarations above.
* Section 2, Eq. (2.17), (2.21) & Section 5, Lemma 4, Eq. (5.11)–(5.14):
  `gaussianDensityOp_vacuumGaussianState`, `gaussianDensityOp_coherentGaussianState`,
  `conjCLM_weylUnitary_gaussianDensityOp`, `conjCLM_metaplectic_symm_gaussianDensityOp`,
  `conjCLM_disentangle_gaussianDensityOp`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Complex MeasureTheory Filter Topology InnerProductSpace
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace MatrixOrder

namespace Papers.arxiv_2102_06708

variable {n : ℕ}

/-! ### 1. Single-mode and $n$-mode thermal density operators -/

/-- The single-mode thermal density operator $\rho(s) = (1 - e^{-s}) e^{-s a^\dagger a}$ for
$0 < s < \infty$, and the vacuum projector $\vert\Omega\rangle\langle\Omega\vert$ at $s = \infty$,
realized on `BosonFockSpace 1`. -/
def thermalOp (s : EReal) : BosonFockSpace 1 →L[ℂ] BosonFockSpace 1 :=
  fockDiagOp (fun m ↦ extendedThermalFockProb s (m 0))

theorem thermalOp_def (s : EReal) :
    thermalOp s = fockDiagOp (fun m ↦ extendedThermalFockProb s (m 0)) := by rfl

/-- The $n$-mode product thermal density operator
$\rho(s_1) \otimes \dots \otimes \rho(s_n)$ on `BosonFockSpace n` for $0 < s_k \le \infty$. -/
def prodThermalOp (s : Fin n → EReal) : BosonFockSpace n →L[ℂ] BosonFockSpace n :=
  fockDiagOp (prodThermalFockProb s)

theorem prodThermalOp_def (s : Fin n → EReal) :
    prodThermalOp s = fockDiagOp (prodThermalFockProb s) := by rfl

theorem thermalOp_eq_prodThermalOp (s : EReal) :
    thermalOp s = prodThermalOp (fun _ : Fin 1 ↦ s) := by
  rw [thermalOp_def, prodThermalOp_def]
  congr 1; ext m; simp [prodThermalFockProb_def]

/-- Absolute summability of the $n$-mode product thermal Fock distribution when $0 < s_k \le \infty$
for every mode $k$. -/
theorem summable_abs_prodThermalFockProb {s : Fin n → EReal}
    (hs : ∀ k : Fin n, (0 : EReal) < s k) :
    Summable (fun m : Fin n → ℕ ↦ |prodThermalFockProb s m|) :=
  (hasSum_prodThermalFockProb hs).summable.congr fun m ↦
    (abs_of_nonneg (prodThermalFockProb_nonneg hs m)).symm

/-- Absolute summability of the 1-mode extended thermal Fock distribution on `Fin 1 → ℕ` when
$0 < s \le \infty$. -/
theorem summable_abs_extendedThermalFockProb_one {s : EReal} (hs : (0 : EReal) < s) :
    Summable (fun m : Fin 1 → ℕ ↦ |extendedThermalFockProb s (m 0)|) :=
  (summable_abs_prodThermalFockProb (fun _ : Fin 1 ↦ hs)).congr fun m ↦ by
    simp [prodThermalFockProb_def]

@[simp]
theorem prodThermalOp_apply_fockBasis {s : Fin n → EReal}
    (hs : ∀ k : Fin n, (0 : EReal) < s k) (m : Fin n → ℕ) :
    prodThermalOp s (fockBasis n m) = (prodThermalFockProb s m : ℂ) • fockBasis n m := by
  rw [prodThermalOp_def, fockDiagOp_apply_fockBasis (summable_abs_prodThermalFockProb hs) m]

@[simp]
theorem thermalOp_apply_fockBasis {s : EReal} (hs : (0 : EReal) < s) (m : Fin 1 → ℕ) :
    thermalOp s (fockBasis 1 m) = (extendedThermalFockProb s (m 0) : ℂ) • fockBasis 1 m := by
  rw [thermalOp_def, fockDiagOp_apply_fockBasis (summable_abs_extendedThermalFockProb_one hs) m]

/-- `prodThermalOp s` belongs to the trace-class ideal on `BosonFockSpace n` when
$0 < s_k \le \infty$ for all $k$. -/
theorem prodThermalOp_mem_traceClass {s : Fin n → EReal}
    (hs : ∀ k : Fin n, (0 : EReal) < s k) :
    prodThermalOp s ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule := by
  rw [prodThermalOp_def]
  exact fockDiagOp_mem_traceClass (summable_abs_prodThermalFockProb hs)

/-- `thermalOp s` belongs to the trace-class ideal on `BosonFockSpace 1` when $0 < s \le \infty$. -/
theorem thermalOp_mem_traceClass {s : EReal} (hs : (0 : EReal) < s) :
    thermalOp s ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace 1) (BosonFockSpace 1)).finiteSubmodule := by
  rw [thermalOp_eq_prodThermalOp]
  exact prodThermalOp_mem_traceClass (fun _ ↦ hs)

@[simp]
theorem operatorTrace_prodThermalOp {s : Fin n → EReal}
    (hs : ∀ k : Fin n, (0 : EReal) < s k) :
    (prodThermalOp s).operatorTrace = 1 := by
  rw [prodThermalOp_def, operatorTrace_fockDiagOp (summable_abs_prodThermalFockProb hs)]
  simpa using ((hasSum_prodThermalFockProb hs).mapL Complex.ofRealCLM).tsum_eq

@[simp]
theorem operatorTrace_thermalOp {s : EReal} (hs : (0 : EReal) < s) :
    (thermalOp s).operatorTrace = 1 := by
  rw [thermalOp_eq_prodThermalOp]
  exact operatorTrace_prodThermalOp (fun _ ↦ hs)

/-- The $n$-mode product thermal operator `prodThermalOp s` is a density operator whenever
$0 < s_k \le \infty$ for every mode $k$. -/
theorem isDensityOp_prodThermalOp {s : Fin n → EReal}
    (hs : ∀ k : Fin n, (0 : EReal) < s k) :
    IsDensityOp (prodThermalOp s) := by
  rw [isDensityOp_def]
  refine ⟨?_, prodThermalOp_mem_traceClass hs, operatorTrace_prodThermalOp hs⟩
  rw [prodThermalOp_def]
  exact isPositive_fockDiagOp (summable_abs_prodThermalFockProb hs) (prodThermalFockProb_nonneg hs)

/-- The single-mode thermal operator `thermalOp s` is a density operator whenever
$0 < s \le \infty$. -/
theorem isDensityOp_thermalOp {s : EReal} (hs : (0 : EReal) < s) :
    IsDensityOp (thermalOp s) := by
  rw [thermalOp_eq_prodThermalOp]
  exact isDensityOp_prodThermalOp (fun _ ↦ hs)

/-- At zero temperature ($s_k = \infty$ for all $k$), `prodThermalOp` equals the pure vacuum
projection $\vert\Omega\rangle\langle\Omega\vert$. -/
theorem prodThermalOp_top_eq_rankOne_vacuumState :
    prodThermalOp (fun _ : Fin n ↦ (⊤ : EReal)) =
      rankOne ℂ (vacuumState n) (vacuumState n) := by
  have hs : ∀ _ : Fin n, (0 : EReal) < (⊤ : EReal) := fun _ ↦ EReal.zero_lt_top
  have hsum := hasSum_fockDiagOp (summable_abs_prodThermalFockProb hs)
  rw [← prodThermalOp_def] at hsum
  have hite :
      HasSum (fun m : Fin n → ℕ ↦
          if m = 0 then rankOne ℂ (fockBasis n 0) (fockBasis n 0) else 0)
        (rankOne ℂ (vacuumState n) (vacuumState n)) := by
    rw [vacuumState_def]
    exact hasSum_ite_eq 0 (rankOne ℂ (fockBasis n 0) (fockBasis n 0))
  refine hsum.unique (hite.congr_fun fun m ↦ ?_)
  by_cases hm : m = 0
  · subst hm; simp [prodThermalFockProb_def]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hm
    have hzero : prodThermalFockProb (fun _ : Fin n ↦ (⊤ : EReal)) m = 0 := by
      rw [prodThermalFockProb_def]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [vacuumFockProb_ne_zero hk])
    simp [hm, hzero]

/-- At zero temperature ($s = \infty$), `thermalOp ⊤` equals the 1-mode vacuum projection
$\vert\Omega\rangle\langle\Omega\vert$. -/
theorem thermalOp_top_eq_rankOne_vacuumState :
    thermalOp ⊤ = rankOne ℂ (vacuumState 1) (vacuumState 1) := by
  rw [thermalOp_eq_prodThermalOp]
  exact prodThermalOp_top_eq_rankOne_vacuumState

private theorem norm_rankOne_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : ‖rankOne ℂ x y‖ ≤ ‖x‖ * ‖y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg x) (norm_nonneg y))
    fun v ↦ ?_
  rw [InnerProductSpace.rankOne_apply, norm_smul]
  calc ‖⟪y, v⟫_ℂ‖ * ‖x‖
      ≤ (‖y‖ * ‖v‖) * ‖x‖ := mul_le_mul_of_nonneg_right (norm_inner_le_norm y v) (norm_nonneg x)
    _ = (‖x‖ * ‖y‖) * ‖v‖ := by ring

/-- Zero-temperature convergence $\lim_{s \to \infty} \rho(s) = \rho(\infty)$ in operator norm. -/
theorem tendsto_thermalOp_atTop :
    Tendsto (fun s : ℝ ↦ thermalOp (s : EReal)) atTop (𝓝 (thermalOp ⊤)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hexp : Tendsto (fun s : ℝ ↦ 2 * Real.exp (-s)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hsE : (0 : EReal) < (s : EReal) := EReal.coe_pos.mpr hs
  have hsum1 := hasSum_fockDiagOp (summable_abs_extendedThermalFockProb_one hsE)
  have hsum2 := hasSum_fockDiagOp (summable_abs_extendedThermalFockProb_one EReal.zero_lt_top)
  rw [← thermalOp_def] at hsum1 hsum2
  let d : (Fin 1 → ℕ) → ℝ := fun m ↦ thermalFockProb s (m 0) - vacuumFockProb (m 0)
  have hdiff' :
      HasSum (fun m : Fin 1 → ℕ ↦ (d m : ℂ) • rankOne ℂ (fockBasis 1 m) (fockBasis 1 m))
        (thermalOp (s : EReal) - thermalOp ⊤) :=
    (hsum1.sub hsum2).congr_fun fun m ↦ by
      simp [d, extendedThermalFockProb_coe, extendedThermalFockProb_top, sub_smul]
  have hd_norm (m : Fin 1 → ℕ) :
      ‖(d m : ℂ) • rankOne ℂ (fockBasis 1 m) (fockBasis 1 m)‖ ≤ |d m| := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hr1 : ‖rankOne ℂ (fockBasis 1 m) (fockBasis 1 m)‖ ≤ 1 := by
      have hle := norm_rankOne_le (fockBasis 1 m) (fockBasis 1 m)
      rwa [(fockBasis 1).orthonormal.1 m, mul_one] at hle
    exact mul_le_of_le_one_right (abs_nonneg _) hr1
  have hd_sum : Summable (fun m : Fin 1 → ℕ ↦ |d m|) :=
    .of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun m ↦ by simpa [d] using abs_sub (thermalFockProb s (m 0)) (vacuumFockProb (m 0)))
      ((summable_abs_extendedThermalFockProb_one hsE).add
        (summable_abs_extendedThermalFockProb_one EReal.zero_lt_top))
  have hnorm_sum :
      Summable (fun m : Fin 1 → ℕ ↦
        ‖(d m : ℂ) • rankOne ℂ (fockBasis 1 m) (fockBasis 1 m)‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hd_norm hd_sum
  have hle_tsum : ‖thermalOp (s : EReal) - thermalOp ⊤‖ ≤ ∑' m : Fin 1 → ℕ, |d m| := by
    calc ‖thermalOp (s : EReal) - thermalOp ⊤‖
        = ‖∑' m : Fin 1 → ℕ, (d m : ℂ) • rankOne ℂ (fockBasis 1 m) (fockBasis 1 m)‖ := by
          rw [hdiff'.tsum_eq]
      _ ≤ ∑' m : Fin 1 → ℕ, ‖(d m : ℂ) • rankOne ℂ (fockBasis 1 m) (fockBasis 1 m)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' m : Fin 1 → ℕ, |d m| := hnorm_sum.tsum_le_tsum hd_norm hd_sum
  let e : ℕ ≃ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm
  have htsum_nat :
      (∑' m : Fin 1 → ℕ, |d m|) = ∑' k : ℕ, |thermalFockProb s k - vacuumFockProb k| := by
    rw [← e.tsum_eq (fun m ↦ |d m|)]; rfl
  have hsucc :
      HasSum (fun k : ℕ ↦ |thermalFockProb s (k + 1) - vacuumFockProb (k + 1)|) (Real.exp (-s)) :=
    (hasSum_thermalFockProb_succ hs).congr_fun fun k ↦ by
      rw [vacuumFockProb_ne_zero (Nat.succ_ne_zero k), sub_zero,
        abs_of_nonneg (thermalFockProb_nonneg hs (k + 1))]
  have hnat :
      HasSum (fun k : ℕ ↦ |thermalFockProb s k - vacuumFockProb k|) (2 * Real.exp (-s)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [Finset.sum_range_one, abs_neg, abs_of_pos (Real.exp_pos (-s)), two_mul] using hsucc
  rwa [htsum_nat, hnat.tsum_eq] at hle_tsum

/-! ### 2. Coherent-state Fock expansion, Glauber–Sudarshan P-representation, and `opCharFun` -/

private def coherentWaveOne (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((Real.sqrt 2 * z.im * x - z.re * z.im : ℝ) : ℂ)) *
    (TauCeti.hermiteFunction 0 (x - Real.sqrt 2 * z.re) : ℂ)

private theorem inner_fockBasis_coherentState_one_eq_integral (m : ℕ) (z : ℂ) :
    ⟪fockBasis 1 (fun _ ↦ m), coherentState (fun _ : Fin 1 ↦ z)⟫_ℂ =
      ∫ x : ℝ, (TauCeti.hermiteFunction m x : ℂ) * coherentWaveOne z x := by
  let μ : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ)
  have hmp : MeasurePreserving (fun ξ : Fin 1 → ℝ ↦ fun k ↦ ξ k - Real.sqrt 2 * z.re) μ μ :=
    MeasureTheory.measurePreserving_pi (fun _ : Fin 1 ↦ (volume : Measure ℝ))
      (fun _ : Fin 1 ↦ (volume : Measure ℝ))
      (f := fun _ x ↦ x - Real.sqrt 2 * z.re)
      fun _ ↦ MeasureTheory.measurePreserving_sub_right volume (Real.sqrt 2 * z.re)
  have hT := hmp.quasiMeasurePreserving.tendsto_ae.eventually (coeFn_vacuumState 1)
  have hinner :
      ⟪fockBasis 1 (fun _ ↦ m), coherentState (fun _ : Fin 1 ↦ z)⟫_ℂ =
        ∫ ξ : Fin 1 → ℝ, (TauCeti.hermiteFunction m (ξ 0) : ℂ) * coherentWaveOne z (ξ 0) ∂μ := by
    rw [L2.inner_def, coherentState_def, fockBasis_def]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.coeFn_hermiteFunctionPiBasis ℂ (Fin 1) (fun _ ↦ m),
      coeFn_weylUnitary (fun _ : Fin 1 ↦ z) (vacuumState 1), hT] with ξ hm hw hvac
    rw [RCLike.inner_apply, starRingEnd_apply, star_def, hm, hw, weylOp_def, hvac]
    simp only [Complex.coe_algebraMap, Fin.prod_univ_one, Fin.sum_univ_one, Complex.conj_ofReal]
    rw [mul_comm _ ((TauCeti.hermiteFunction m (ξ 0) : ℝ) : ℂ)]
    simp only [coherentWaveOne, mul_assoc]
  rw [hinner]
  exact (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integral_comp
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    (fun x : ℝ ↦ (TauCeti.hermiteFunction m x : ℂ) * coherentWaveOne z x)

private theorem hasDerivAt_coherentWaveOne (z : ℂ) (x : ℝ) :
    HasDerivAt (coherentWaveOne z)
      ((((Real.sqrt 2 : ℝ) : ℂ) * z - (x : ℂ)) * coherentWaveOne z x) x := by
  let c₀ : ℂ := ((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ)⁻¹
  let φ : ℝ → ℂ := fun y ↦
    Complex.I * ((Real.sqrt 2 * z.im * y - z.re * z.im : ℝ) : ℂ) -
      (((y - Real.sqrt 2 * z.re) ^ 2 / 2 : ℝ) : ℂ)
  have hrewrite : coherentWaveOne z = fun y ↦ c₀ * Complex.exp (φ y) := by
    ext y
    simp only [coherentWaveOne, TauCeti.hermiteFunction_zero, div_eq_mul_inv, c₀, φ]
    push_cast
    calc _ = c₀ * (Complex.exp (Complex.I * (↑(Real.sqrt 2) * ↑z.im * ↑y - ↑z.re * ↑z.im)) *
            Complex.exp (-(((y : ℂ) - ↑(Real.sqrt 2) * ↑z.re) ^ 2 * 2⁻¹))) := by ring
      _ = _ := by rw [← Complex.exp_add]; congr 2
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.sqrt 2 * z.im * y - z.re * z.im)
      (Real.sqrt 2 * z.im) x := by
    simpa using ((hasDerivAt_id x).const_mul (Real.sqrt 2 * z.im)).sub_const (z.re * z.im)
  have h2 : HasDerivAt (fun y : ℝ ↦ (y - Real.sqrt 2 * z.re) ^ 2 / 2)
      (x - Real.sqrt 2 * z.re) x := by
    have hs := ((hasDerivAt_id x).sub_const (Real.sqrt 2 * z.re)).pow 2
    refine (hs.div_const (2 : ℝ)).congr_deriv ?_
    dsimp; ring
  have hφ : HasDerivAt φ
      (Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ) - ((x - Real.sqrt 2 * z.re : ℝ) : ℂ)) x :=
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h1).const_mul Complex.I).sub
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h2)
  have hval :
      c₀ * (Complex.exp (φ x) *
          (Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ) - ((x - Real.sqrt 2 * z.re : ℝ) : ℂ))) =
        ((((Real.sqrt 2 : ℝ) : ℂ) * z - (x : ℂ)) * (c₀ * Complex.exp (φ x))) := by
    conv_rhs => rw [← Complex.re_add_im z]
    push_cast; ring
  rw [hrewrite]
  exact hval ▸ (hφ.cexp.const_mul c₀)

private theorem integrable_hermite_mul_coherentWaveOne (k : ℕ) (z : ℂ) :
    Integrable (fun x : ℝ ↦ (TauCeti.hermiteFunction k x : ℂ) * coherentWaveOne z x)
      (volume : Measure ℝ) := by
  have hshift : MemLp (fun x : ℝ ↦ TauCeti.hermiteFunction 0 (x - Real.sqrt 2 * z.re)) 2
      (volume : Measure ℝ) :=
    (TauCeti.memLp_two_hermiteFunction 0).comp_measurePreserving
      (MeasureTheory.measurePreserving_sub_right volume (Real.sqrt 2 * z.re))
  have hcont : Continuous (coherentWaveOne z) :=
    (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * ((Real.sqrt 2 * z.im * x - z.re * z.im : ℝ) : ℂ))).mul
      (Complex.continuous_ofReal.comp
        ((TauCeti.continuous_hermiteFunction 0).comp (continuous_id.sub continuous_const)))
  have hw : MemLp (coherentWaveOne z) 2 (volume : Measure ℝ) := by
    refine hshift.of_le_mul (c := 1) hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    dsimp only [coherentWaveOne]
    rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      one_mul]
  exact (TauCeti.memLp_two_algebraMap_hermiteFunction (𝕜 := ℂ) k).integrable_mul hw

/-- Exact Fock-basis coefficients of a 1-mode coherent state:
$\langle m \vert W(z)\Omega \rangle = \frac{z^m}{\sqrt{m!}} e^{-|z|^2 / 2}$. -/
theorem inner_fockBasis_coherentState_one (m : ℕ) (z : ℂ) :
    ⟪fockBasis 1 (fun _ ↦ m), coherentState (fun _ : Fin 1 ↦ z)⟫_ℂ =
      z ^ m / ((Real.sqrt (Nat.factorial m) : ℝ) : ℂ) *
        Complex.exp (-(1 / 2 : ℂ) * ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ)) := by
  induction m with
  | zero =>
    have h0 : (fun _ : Fin 1 ↦ (0 : ℕ)) = (0 : Fin 1 → ℕ) := rfl
    rw [h0, ← vacuumState_def, coherentState_def, inner_vacuumState_weylUnitary_vacuumState]
    simp
  | succ m ih =>
    rw [inner_fockBasis_coherentState_one_eq_integral] at ih ⊢
    let F : ℝ → ℂ := fun x ↦ (TauCeti.hermiteFunction m x : ℂ) * coherentWaveOne z x
    let F' : ℝ → ℂ := fun x ↦
      (((Real.sqrt 2 : ℝ) : ℂ) * z) * ((TauCeti.hermiteFunction m x : ℂ) * coherentWaveOne z x) -
        ((Real.sqrt (2 * ((m : ℝ) + 1)) : ℝ) : ℂ) *
          ((TauCeti.hermiteFunction (m + 1) x : ℂ) * coherentWaveOne z x)
    have hderiv (x : ℝ) : HasDerivAt F (F' x) x := by
      have hm_deriv :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
          (TauCeti.hasDerivAt_hermiteFunction m x)).mul (hasDerivAt_coherentWaveOne z x)
      simp only [Function.comp_apply, Complex.ofRealCLM_apply] at hm_deriv
      rw [← TauCeti.deriv_hermiteFunction m x] at hm_deriv
      refine hm_deriv.congr_deriv ?_
      have hladC := congrArg (Complex.ofReal : ℝ → ℂ) (TauCeti.mul_sub_deriv_hermiteFunction m x)
      push_cast at hladC
      dsimp only [F']
      linear_combination -(coherentWaveOne z x) * hladC
    have hF'_int : Integrable F' (volume : Measure ℝ) :=
      ((integrable_hermite_mul_coherentWaveOne m z).const_mul _).sub
        ((integrable_hermite_mul_coherentWaveOne (m + 1) z).const_mul _)
    have hzero := MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv hF'_int
      (integrable_hermite_mul_coherentWaveOne m z)
    have hsub :
        (((Real.sqrt 2 : ℝ) : ℂ) * z) *
            (∫ x : ℝ, (TauCeti.hermiteFunction m x : ℂ) * coherentWaveOne z x) -
          ((Real.sqrt (2 * ((m : ℝ) + 1)) : ℝ) : ℂ) *
            (∫ x : ℝ, (TauCeti.hermiteFunction (m + 1) x : ℂ) * coherentWaveOne z x) = 0 := by
      dsimp only [F'] at hzero
      rwa [integral_sub ((integrable_hermite_mul_coherentWaveOne m z).const_mul _)
          ((integrable_hermite_mul_coherentWaveOne (m + 1) z).const_mul _),
        integral_const_mul, integral_const_mul] at hzero
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
    have hsm : ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hmul_eq :
        ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ) *
          (∫ x : ℝ, (TauCeti.hermiteFunction (m + 1) x : ℂ) * coherentWaveOne z x) =
        (((Real.sqrt 2 : ℝ) : ℂ) * z) *
          (∫ x : ℝ, (TauCeti.hermiteFunction m x : ℂ) * coherentWaveOne z x) := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]
      exact (sub_eq_zero.mp hsub).symm
    have hstep :
        ∫ x : ℝ, (TauCeti.hermiteFunction (m + 1) x : ℂ) * coherentWaveOne z x =
          (z / ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ)) *
            ∫ x : ℝ, (TauCeti.hermiteFunction m x : ℂ) * coherentWaveOne z x := by
      calc ∫ x : ℝ, (TauCeti.hermiteFunction (m + 1) x : ℂ) * coherentWaveOne z x
          = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ))⁻¹ *
              (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ) *
                ∫ x : ℝ, (TauCeti.hermiteFunction (m + 1) x : ℂ) * coherentWaveOne z x) := by
              field_simp [hs2, hsm]
        _ = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ))⁻¹ *
              ((((Real.sqrt 2 : ℝ) : ℂ) * z) *
                ∫ x : ℝ, (TauCeti.hermiteFunction m x : ℂ) * coherentWaveOne z x) := by
              rw [hmul_eq]
        _ = (z / ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ)) *
              ∫ x : ℝ, (TauCeti.hermiteFunction m x : ℂ) * coherentWaveOne z x := by
              field_simp [hs2, hsm]
    have hfact :
        ((Real.sqrt (Nat.factorial (m + 1)) : ℝ) : ℂ) =
          ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ) * ((Real.sqrt (Nat.factorial m) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity), Nat.factorial_succ]
      congr 2; push_cast; ring
    rw [hstep, ih, hfact, pow_succ]
    ring

private theorem norm_sum_range_fockBasis_le (z : ℂ) (M : ℕ) :
    ‖∑ m ∈ Finset.range M,
      ⟪fockBasis 1 (fun _ ↦ m), coherentState (fun _ : Fin 1 ↦ z)⟫_ℂ •
        fockBasis 1 (fun _ ↦ m)‖ ≤ 1 := by
  let c : ℕ → ℂ := fun m ↦ ⟪fockBasis 1 (fun _ ↦ m), coherentState (fun _ : Fin 1 ↦ z)⟫_ℂ
  let v := ∑ m ∈ Finset.range M, c m • fockBasis 1 (fun _ ↦ m)
  have horth : Orthonormal ℂ (fun m : ℕ ↦ fockBasis 1 (fun _ ↦ m)) :=
    (fockBasis 1).orthonormal.comp _ fun _ _ h ↦ congrFun h 0
  have hinner : ⟪v, v⟫_ℂ = ((∑ m ∈ Finset.range M, ‖c m‖ ^ 2 : ℝ) : ℂ) := by
    rw [horth.inner_sum]
    simp_rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_sum]
  have hv_sq : ‖v‖ ^ 2 = ∑ m ∈ Finset.range M, ‖c m‖ ^ 2 := by
    rw [← Complex.ofReal_inj]
    simpa [inner_self_eq_norm_sq_to_K] using hinner
  let e : ℕ ≃ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm
  have hparseval : HasSum (fun m : ℕ ↦ ‖c m‖ ^ 2) 1 := by
    have h := (fockBasis 1).hasSum_norm_sq_inner (coherentState (fun _ : Fin 1 ↦ z))
    rwa [norm_coherentState, one_pow, ← e.hasSum_iff] at h
  have hle_sq : ‖v‖ ^ 2 ≤ 1 := by
    rw [hv_sq, ← hparseval.tsum_eq]
    exact hparseval.summable.sum_le_tsum (Finset.range M) fun _ _ ↦ sq_nonneg _
  nlinarith [norm_nonneg v]

private theorem integral_star_coherentCoeff_mul_gaussianPlanarMeasure
    {r : ℝ} (hr : 0 < r) (m m' : ℕ) :
    (∫ z : ℂ,
      star ⟪fockBasis 1 (fun _ ↦ m), coherentState (fun _ : Fin 1 ↦ z)⟫_ℂ *
        ⟪fockBasis 1 (fun _ ↦ m'), coherentState (fun _ : Fin 1 ↦ z)⟫_ℂ
      ∂Complex.gaussianPlanarMeasure (Real.exp r - 1)) =
      if m = m' then ((thermalFockProb r m : ℝ) : ℂ) else 0 := by
  let γ : ℝ := Real.exp r - 1
  have hγ : 0 < γ := sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)
  have hexp_pos : 0 < Real.exp r := Real.exp_pos r
  have hdensity (z : ℂ) :
      ((γ / Real.pi) * Real.exp (-γ * ‖z‖ ^ 2)) •
        (star ⟪fockBasis 1 (fun _ ↦ m), coherentState (fun _ : Fin 1 ↦ z)⟫_ℂ *
          ⟪fockBasis 1 (fun _ ↦ m'), coherentState (fun _ : Fin 1 ↦ z)⟫_ℂ) =
      ((1 - Real.exp (-r)) / (Real.sqrt (Nat.factorial m) * Real.sqrt (Nat.factorial m')) : ℂ) *
        (((Real.exp r / Real.pi) * Real.exp (-Real.exp r * ‖z‖ ^ 2)) •
          (star z ^ m * z ^ m')) := by
    rw [inner_fockBasis_coherentState_one m z, inner_fockBasis_coherentState_one m' z]
    have hnorm : ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hnorm]
    have hstar :
        star (z ^ m / ((Real.sqrt (Nat.factorial m) : ℝ) : ℂ) *
            Complex.exp (-(1 / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ))) =
          (star z ^ m / ((Real.sqrt (Nat.factorial m) : ℝ) : ℂ)) *
            Complex.exp (-(1 / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
      simp [RCLike.star_def, ← Complex.exp_conj, map_ofNat]
    rw [hstar]
    have hexp_mul :
        Complex.exp (-(1 / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) *
            Complex.exp (-(1 / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) =
          ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.exp_add, Complex.ofReal_exp]
      congr 1; push_cast; ring
    have hexp_real :
        (γ / Real.pi) * Real.exp (-γ * ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2) =
          (1 - Real.exp (-r)) * ((Real.exp r / Real.pi) * Real.exp (-Real.exp r * ‖z‖ ^ 2)) := by
      rw [mul_assoc, ← Real.exp_add]
      have harg : -γ * ‖z‖ ^ 2 + -‖z‖ ^ 2 = -Real.exp r * ‖z‖ ^ 2 := by
        dsimp only [γ]; ring
      have hcoef : γ / Real.pi = (1 - Real.exp (-r)) * (Real.exp r / Real.pi) := by
        dsimp only [γ]; rw [Real.exp_neg]; field_simp [hexp_pos.ne']
      rw [harg, ← mul_assoc, ← hcoef]
    rw [Complex.real_smul, Complex.real_smul]
    calc
      (((γ / Real.pi * Real.exp (-γ * ‖z‖ ^ 2) : ℝ) : ℂ)) *
          ((star z ^ m / ((Real.sqrt (Nat.factorial m) : ℝ) : ℂ) *
              Complex.exp (-(1 / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ))) *
            (z ^ m' / ((Real.sqrt (Nat.factorial m') : ℝ) : ℂ) *
              Complex.exp (-(1 / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ))))
        = (((γ / Real.pi * Real.exp (-γ * ‖z‖ ^ 2) : ℝ) : ℂ) *
              (Complex.exp (-(1 / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) *
                Complex.exp (-(1 / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)))) *
            (star z ^ m * z ^ m') /
              (((Real.sqrt (Nat.factorial m) : ℝ) : ℂ) *
                ((Real.sqrt (Nat.factorial m') : ℝ) : ℂ)) := by ring
      _ = (((γ / Real.pi * Real.exp (-γ * ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ)) *
            (star z ^ m * z ^ m') /
              (((Real.sqrt (Nat.factorial m) : ℝ) : ℂ) *
                ((Real.sqrt (Nat.factorial m') : ℝ) : ℂ)) := by
            rw [hexp_mul]; push_cast; rfl
      _ = (((((1 - Real.exp (-r)) *
              ((Real.exp r / Real.pi) * Real.exp (-Real.exp r * ‖z‖ ^ 2))) : ℝ) : ℂ)) *
            (star z ^ m * z ^ m') /
              (((Real.sqrt (Nat.factorial m) : ℝ) : ℂ) *
                ((Real.sqrt (Nat.factorial m') : ℝ) : ℂ)) := by rw [hexp_real]
      _ = _ := by push_cast; ring
  rw [Complex.integral_gaussianPlanarMeasure hγ.le]
  simp_rw [hdensity]
  rw [integral_const_mul, ← Complex.integral_gaussianPlanarMeasure hexp_pos.le,
    RCLike.star_def, Complex.integral_conj_pow_mul_pow_gaussianPlanarMeasure hexp_pos m m']
  by_cases hmm : m = m'
  · subst hmm
    simp only [↓reduceIte, thermalFockProb_def, Real.exp_neg]
    have hfac : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hsqrt :
        ((Real.sqrt (Nat.factorial m) : ℝ) : ℂ) * ((Real.sqrt (Nat.factorial m) : ℝ) : ℂ) =
          (Nat.factorial m : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; norm_cast
    rw [hsqrt]
    push_cast
    rw [inv_pow]
    field_simp [hfac]
  · simp [hmm]

private theorem quadVar_extendedThermalDiag (s : Fin n → EReal) (u : Fin n → ℂ) :
    quadVar (extendedThermalDiag s) u =
      ∑ k : Fin n, extendedCothHalf (s k) * ((u k).re ^ 2 + (u k).im ^ 2) := by
  rw [quadVar_def, extendedThermalDiag_def, Matrix.williamsonDiag_eq_diagonal_sumElim]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, toRealPhase_inl, toRealPhase_inr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private theorem quadVar_half_one (u : Fin n → ℂ) :
    quadVar ((1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) u =
      ∑ k : Fin n, (1 / 2 : ℝ) * ((u k).re ^ 2 + (u k).im ^ 2) := by
  simp only [quadVar_def, dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec,
    Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul, toRealPhase_inl, toRealPhase_inr,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private theorem integral_gaussianPlanar_coherent_charFun {r : ℝ} (hr : 0 < r) (u : Fin 1 → ℂ) :
    (∫ z : ℂ, ⟪coherentState (fun _ : Fin 1 ↦ z),
        weylUnitary u (coherentState (fun _ : Fin 1 ↦ z))⟫_ℂ
      ∂Complex.gaussianPlanarMeasure (Real.exp r - 1)) =
      Complex.exp (-((extendedCothHalf (r : EReal) * ((u 0).re ^ 2 + (u 0).im ^ 2) : ℝ) : ℂ)) := by
  let γ : ℝ := Real.exp r - 1
  have hγ : 0 < γ := sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)
  have hf_eq (z : ℂ) :
      ⟪coherentState (fun _ : Fin 1 ↦ z), weylUnitary u (coherentState (fun _ : Fin 1 ↦ z))⟫_ℂ =
        Complex.exp (-(1 / 2 : ℂ) * (((u 0).re ^ 2 + (u 0).im ^ 2 : ℝ) : ℂ)) *
          Complex.exp (-2 * Complex.I * (((u 0).re * z.im - (u 0).im * z.re : ℝ) : ℂ)) := by
    rw [inner_coherentState_weylUnitary, charFun_def, charExponent_def,
      coherentGaussianState_mean, coherentGaussianState_cov, symplecticForm_eq_sum,
      Fin.sum_univ_one, quadVar_half_one, Fin.sum_univ_one, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hprod_int :
      (∫ z : ℂ,
        ((γ / Real.pi) * Real.exp (-γ * ‖z‖ ^ 2)) •
          Complex.exp (-2 * Complex.I * (((u 0).re * z.im - (u 0).im * z.re : ℝ) : ℂ))) =
        ((γ / Real.pi : ℝ) : ℂ) *
          ((∫ x : ℝ,
              Complex.exp ((-γ : ℂ) * (x : ℂ) ^ 2 +
                (2 * Complex.I * ((u 0).im : ℂ)) * (x : ℂ) + 0)) *
            (∫ y : ℝ,
              Complex.exp ((-γ : ℂ) * (y : ℂ) ^ 2 +
                (-2 * Complex.I * ((u 0).re : ℂ)) * (y : ℂ) + 0))) := by
    have heq1 (z : ℂ) :
        ((γ / Real.pi) * Real.exp (-γ * ‖z‖ ^ 2)) •
            Complex.exp (-2 * Complex.I * (((u 0).re * z.im - (u 0).im * z.re : ℝ) : ℂ)) =
          ((γ / Real.pi : ℝ) : ℂ) *
            (Complex.exp ((-γ : ℂ) * (z.re : ℂ) ^ 2 +
                (2 * Complex.I * ((u 0).im : ℂ)) * (z.re : ℂ) + 0) *
              Complex.exp ((-γ : ℂ) * (z.im : ℂ) ^ 2 +
                (-2 * Complex.I * ((u 0).re : ℂ)) * (z.im : ℂ) + 0)) := by
      rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 2
      have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hnorm]; push_cast; ring
    simp_rw [heq1, integral_const_mul]
    congr 1
    let G : ℝ × ℝ → ℂ := fun p ↦
      Complex.exp ((-γ : ℂ) * (p.1 : ℂ) ^ 2 +
          (2 * Complex.I * ((u 0).im : ℂ)) * (p.1 : ℂ) + 0) *
        Complex.exp ((-γ : ℂ) * (p.2 : ℂ) ^ 2 +
          (-2 * Complex.I * ((u 0).re : ℂ)) * (p.2 : ℂ) + 0)
    have heq_comp :
        (fun z : ℂ ↦
          Complex.exp ((-γ : ℂ) * (z.re : ℂ) ^ 2 +
              (2 * Complex.I * ((u 0).im : ℂ)) * (z.re : ℂ) + 0) *
            Complex.exp ((-γ : ℂ) * (z.im : ℂ) ^ 2 +
              (-2 * Complex.I * ((u 0).re : ℂ)) * (z.im : ℂ) + 0)) =
          fun z : ℂ ↦ G (Complex.measurableEquivRealProd z) := rfl
    rw [heq_comp, Complex.volume_preserving_equiv_real_prod.integral_comp' G,
      Measure.volume_eq_prod]
    exact MeasureTheory.integral_prod_mul
      (fun x : ℝ ↦ Complex.exp ((-γ : ℂ) * (x : ℂ) ^ 2 +
        (2 * Complex.I * ((u 0).im : ℂ)) * (x : ℂ) + 0))
      (fun y : ℝ ↦ Complex.exp ((-γ : ℂ) * (y : ℂ) ^ 2 +
        (-2 * Complex.I * ((u 0).re : ℂ)) * (y : ℂ) + 0))
  have hre_neg : (-γ : ℂ).re < 0 := by simp [hγ]
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hint1 :
      (∫ x : ℝ,
        Complex.exp ((-γ : ℂ) * (x : ℂ) ^ 2 +
          (2 * Complex.I * ((u 0).im : ℂ)) * (x : ℂ) + 0)) =
        ((Real.pi : ℂ) / -(-γ : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-(((u 0).im ^ 2 / γ : ℝ) : ℂ)) := by
    rw [integral_cexp_quadratic hre_neg]
    congr 2
    have hsq : (2 * Complex.I * ((u 0).im : ℂ)) ^ 2 = -4 * ((u 0).im : ℂ) ^ 2 := by
      calc (2 * Complex.I * ((u 0).im : ℂ)) ^ 2
          = 4 * Complex.I ^ 2 * ((u 0).im : ℂ) ^ 2 := by ring
        _ = -4 * ((u 0).im : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    rw [hsq]; push_cast; field_simp [hγC]; ring
  have hint2 :
      (∫ y : ℝ,
        Complex.exp ((-γ : ℂ) * (y : ℂ) ^ 2 +
          (-2 * Complex.I * ((u 0).re : ℂ)) * (y : ℂ) + 0)) =
        ((Real.pi : ℂ) / -(-γ : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-(((u 0).re ^ 2 / γ : ℝ) : ℂ)) := by
    rw [integral_cexp_quadratic hre_neg]
    congr 2
    have hsq : (-2 * Complex.I * ((u 0).re : ℂ)) ^ 2 = -4 * ((u 0).re : ℂ) ^ 2 := by
      calc (-2 * Complex.I * ((u 0).re : ℂ)) ^ 2
          = 4 * Complex.I ^ 2 * ((u 0).re : ℂ) ^ 2 := by ring
        _ = -4 * ((u 0).re : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    rw [hsq]; push_cast; field_simp [hγC]; ring
  have hsqrt_sq :
      ((Real.pi : ℂ) / -(-γ : ℂ)) ^ (1 / 2 : ℂ) *
          ((Real.pi : ℂ) / -(-γ : ℂ)) ^ (1 / 2 : ℂ) = ((Real.pi / γ : ℝ) : ℂ) := by
    have h1 : (Real.pi : ℂ) / -(-γ : ℂ) = ((Real.pi / γ : ℝ) : ℂ) := by
      rw [neg_neg, Complex.ofReal_div]
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, hhalf, ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hγ.le),
      ← Real.sqrt_eq_rpow, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (div_nonneg Real.pi_pos.le hγ.le)]
  have hcancel_pi : ((γ / Real.pi : ℝ) : ℂ) * ((Real.pi / γ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have hreal : (γ / Real.pi) * (Real.pi / γ) = 1 := by field_simp [hγ.ne', Real.pi_pos.ne']
    rw [hreal, Complex.ofReal_one]
  have hcoth : (1 / 2 : ℝ) + 1 / γ = extendedCothHalf (r : EReal) := by
    have hγ' : Real.exp r - 1 ≠ 0 := hγ.ne'
    rw [extendedCothHalf_coe, cothHalf_eq_one_add_exp_div r]
    dsimp only [γ]; field_simp [hγ']; ring
  simp_rw [hf_eq]
  rw [Complex.integral_gaussianPlanarMeasure hγ.le]
  have hpull (z : ℂ) :
      ((γ / Real.pi) * Real.exp (-γ * ‖z‖ ^ 2)) •
          (Complex.exp (-(1 / 2 : ℂ) * (((u 0).re ^ 2 + (u 0).im ^ 2 : ℝ) : ℂ)) *
            Complex.exp (-2 * Complex.I * (((u 0).re * z.im - (u 0).im * z.re : ℝ) : ℂ))) =
        Complex.exp (-(1 / 2 : ℂ) * (((u 0).re ^ 2 + (u 0).im ^ 2 : ℝ) : ℂ)) *
          (((γ / Real.pi) * Real.exp (-γ * ‖z‖ ^ 2)) •
            Complex.exp (-2 * Complex.I * (((u 0).re * z.im - (u 0).im * z.re : ℝ) : ℂ))) := by
    rw [Complex.real_smul, Complex.real_smul]; ring
  simp_rw [hpull]
  rw [integral_const_mul, hprod_int, hint1, hint2]
  calc
    Complex.exp (-(1 / 2 : ℂ) * (((u 0).re ^ 2 + (u 0).im ^ 2 : ℝ) : ℂ)) *
        (((γ / Real.pi : ℝ) : ℂ) *
          (((Real.pi : ℂ) / -(-γ : ℂ)) ^ (1 / 2 : ℂ) *
              Complex.exp (-(((u 0).im ^ 2 / γ : ℝ) : ℂ)) *
            (((Real.pi : ℂ) / -(-γ : ℂ)) ^ (1 / 2 : ℂ) *
              Complex.exp (-(((u 0).re ^ 2 / γ : ℝ) : ℂ)))))
      = Complex.exp (-(1 / 2 : ℂ) * (((u 0).re ^ 2 + (u 0).im ^ 2 : ℝ) : ℂ)) *
          ((((γ / Real.pi : ℝ) : ℂ) *
            (((Real.pi : ℂ) / -(-γ : ℂ)) ^ (1 / 2 : ℂ) *
              ((Real.pi : ℂ) / -(-γ : ℂ)) ^ (1 / 2 : ℂ))) *
            (Complex.exp (-(((u 0).im ^ 2 / γ : ℝ) : ℂ)) *
              Complex.exp (-(((u 0).re ^ 2 / γ : ℝ) : ℂ)))) := by ring
    _ = Complex.exp (-(1 / 2 : ℂ) * (((u 0).re ^ 2 + (u 0).im ^ 2 : ℝ) : ℂ)) *
          (Complex.exp (-(((u 0).im ^ 2 / γ : ℝ) : ℂ)) *
            Complex.exp (-(((u 0).re ^ 2 / γ : ℝ) : ℂ))) := by
          rw [hsqrt_sq, hcancel_pi, one_mul]
    _ = Complex.exp (-((extendedCothHalf (r : EReal) *
          ((u 0).re ^ 2 + (u 0).im ^ 2) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1; rw [← hcoth]; push_cast; ring

/-- Glauber–Sudarshan P-representation calculation of the characteristic function of a single-mode
thermal state: `opCharFun (thermalOp s) u` matches `charFun` of the corresponding 1-mode thermal
Gaussian state. -/
theorem opCharFun_thermalOp {s : EReal} (hs : (0 : EReal) < s) (u : Fin 1 → ℂ) :
    opCharFun (thermalOp s) u =
      charFun ⟨0, extendedThermalDiag (fun _ ↦ s),
        isGaussianCovariance_extendedThermalDiag (fun _ ↦ hs)⟩ u := by
  have hchar_eq :
      charFun ⟨0, extendedThermalDiag (fun _ ↦ s),
          isGaussianCovariance_extendedThermalDiag (fun _ ↦ hs)⟩ u =
        Complex.exp (-((extendedCothHalf s * ((u 0).re ^ 2 + (u 0).im ^ 2) : ℝ) : ℂ)) := by
    rw [charFun_def, charExponent_def, quadVar_extendedThermalDiag, Fin.sum_univ_one]
    simp [symplecticForm_def]
  by_cases htop : s = ⊤
  · subst htop
    rw [thermalOp_top_eq_rankOne_vacuumState, ← weylUnitary_zero (vacuumState 1),
      ← coherentState_def, opCharFun_coherentState, charFun_def, charExponent_def,
      coherentGaussianState_mean, coherentGaussianState_cov, quadVar_half_one, Fin.sum_univ_one,
      hchar_eq, extendedCothHalf_top]
    simp [symplecticForm_def]
  · set r : ℝ := s.toReal
    have hr : 0 < r := EReal.toReal_pos hs htop
    have hs_eq : s = (r : EReal) := (EReal.coe_toReal htop (ne_bot_of_gt hs)).symm
    let γ : ℝ := Real.exp r - 1
    have hγ : 0 < γ := sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)
    have : Fact (0 < γ) := ⟨hγ⟩
    let μ := Complex.gaussianPlanarMeasure γ
    let c : ℕ → ℂ → ℂ := fun m z ↦
      ⟪fockBasis 1 (fun _ ↦ m), coherentState (fun _ : Fin 1 ↦ z)⟫_ℂ
    let v : ℕ → ℂ → BosonFockSpace 1 := fun M z ↦
      ∑ m ∈ Finset.range M, c m z • fockBasis 1 (fun _ ↦ m)
    let F : ℕ → ℂ → ℂ := fun M z ↦ ⟪v M z, weylUnitary u (v M z)⟫_ℂ
    let f : ℂ → ℂ := fun z ↦
      ⟪coherentState (fun _ : Fin 1 ↦ z), weylUnitary u (coherentState (fun _ : Fin 1 ↦ z))⟫_ℂ
    have hcoh_cont : Continuous (fun z : ℂ ↦ coherentState (fun _ : Fin 1 ↦ z)) := by
      simp_rw [coherentState_def]
      exact (continuous_weylUnitary (vacuumState 1)).comp (continuous_pi fun _ ↦ continuous_id)
    have hc_cont (m : ℕ) : Continuous (c m) := continuous_const.inner hcoh_cont
    have hv_cont (M : ℕ) : Continuous (v M) :=
      continuous_finsetSum (Finset.range M) fun m _ ↦ (hc_cont m).smul continuous_const
    have hF_meas (M : ℕ) : AEStronglyMeasurable (F M) μ :=
      ((hv_cont M).inner ((weylUnitary u).continuous.comp (hv_cont M))).aestronglyMeasurable
    have hF_bound (M : ℕ) : ∀ᵐ z ∂μ, ‖F M z‖ ≤ 1 := by
      refine Eventually.of_forall fun z ↦ ?_
      have hv_le := norm_sum_range_fockBasis_le z M
      calc ‖⟪v M z, weylUnitary u (v M z)⟫_ℂ‖
          ≤ ‖v M z‖ * ‖weylUnitary u (v M z)‖ := norm_inner_le_norm _ _
        _ = ‖v M z‖ * ‖v M z‖ := by rw [(weylUnitary u).norm_map]
        _ ≤ 1 * 1 := mul_le_mul hv_le hv_le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hF_lim : ∀ᵐ z ∂μ, Tendsto (fun M ↦ F M z) atTop (𝓝 (f z)) := by
      refine Eventually.of_forall fun z ↦ ?_
      let e : ℕ ≃ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm
      have hrepr := (fockBasis 1).hasSum_repr (coherentState (fun _ : Fin 1 ↦ z))
      rw [← e.hasSum_iff] at hrepr
      have hv_lim : Tendsto (fun M ↦ v M z) atTop (𝓝 (coherentState (fun _ : Fin 1 ↦ z))) := by
        refine hrepr.tendsto_sum_nat.congr fun M ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        have he : e m = fun _ : Fin 1 ↦ m := funext fun i ↦ by fin_cases i; rfl
        simp [c, he, HilbertBasis.repr_apply_apply]
      exact hv_lim.inner ((weylUnitary u).continuous.continuousAt.tendsto.comp hv_lim)
    have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence (μ := μ)
      (fun _ : ℂ ↦ (1 : ℝ)) hF_meas (integrable_const (1 : ℝ)) hF_bound hF_lim
    have hc_int (m m' : ℕ) : Integrable (fun z : ℂ ↦ star (c m z) * c m' z) μ := by
      have hnorm :
          Integrable (fun z : ℂ ↦
            ((Real.sqrt (Nat.factorial m) * Real.sqrt (Nat.factorial m'))⁻¹ : ℝ) *
              ‖z‖ ^ (m + m')) μ :=
        (Complex.integrable_norm_pow_gaussianPlanarMeasure hγ (m + m')).const_mul _
      refine hnorm.mono' ((hc_cont m).star.mul (hc_cont m')).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      simp only [c, inner_fockBasis_coherentState_one]
      have hexp_le :
          ‖Complex.exp (-(1 / 2 : ℂ) * ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        have hre : (-(1 / 2 : ℂ) * ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ)).re =
            -(1 / 2) * (z.re ^ 2 + z.im ^ 2) := by
          rw [show -(1 / 2 : ℂ) * ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) =
            ((-(1 / 2 : ℝ) * (z.re ^ 2 + z.im ^ 2) : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_re]
        rw [hre]; nlinarith [sq_nonneg z.re, sq_nonneg z.im]
      rw [norm_mul, norm_star, norm_mul, norm_mul, norm_div, norm_div, norm_pow, norm_pow,
        Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc
        ‖z‖ ^ m / Real.sqrt (Nat.factorial m) *
            ‖Complex.exp (-(1 / 2 : ℂ) * ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ))‖ *
            (‖z‖ ^ m' / Real.sqrt (Nat.factorial m') *
              ‖Complex.exp (-(1 / 2 : ℂ) * ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ))‖)
          ≤ (‖z‖ ^ m / Real.sqrt (Nat.factorial m) * 1) *
              (‖z‖ ^ m' / Real.sqrt (Nat.factorial m') * 1) := by gcongr
        _ = (Real.sqrt (Nat.factorial m) * Real.sqrt (Nat.factorial m'))⁻¹ * ‖z‖ ^ (m + m') := by
            rw [pow_add]; ring
    have hLHS (M : ℕ) :
        (∫ z : ℂ, F M z ∂μ) =
          ∑ m ∈ Finset.range M,
            (thermalFockProb r m : ℂ) *
              ⟪fockBasis 1 (fun _ ↦ m), weylUnitary u (fockBasis 1 (fun _ ↦ m))⟫_ℂ := by
      have hF_exp (z : ℂ) :
          F M z =
            ∑ m ∈ Finset.range M, ∑ m' ∈ Finset.range M,
              (star (c m z) * c m' z) *
                ⟪fockBasis 1 (fun _ ↦ m), weylUnitary u (fockBasis 1 (fun _ ↦ m'))⟫_ℂ := by
        dsimp only [F, v]
        rw [sum_inner]
        simp_rw [map_sum, inner_sum, inner_smul_left, map_smul, inner_smul_right, RCLike.star_def]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
        ring
      simp_rw [hF_exp]
      rw [MeasureTheory.integral_finsetSum _ fun m _ ↦
          integrable_finsetSum _ fun m' _ ↦ (hc_int m m').mul_const _]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [MeasureTheory.integral_finsetSum _ fun m' _ ↦ (hc_int m m').mul_const _]
      have hterm (m' : ℕ) :
          (∫ z : ℂ,
            (star (c m z) * c m' z) *
              ⟪fockBasis 1 (fun _ ↦ m), weylUnitary u (fockBasis 1 (fun _ ↦ m'))⟫_ℂ ∂μ) =
            if m = m' then
              (thermalFockProb r m : ℂ) *
                ⟪fockBasis 1 (fun _ ↦ m), weylUnitary u (fockBasis 1 (fun _ ↦ m))⟫_ℂ
            else 0 := by
        rw [integral_mul_const, integral_star_coherentCoeff_mul_gaussianPlanarMeasure hr m m']
        split_ifs with h
        · subst h; rfl
        · simp
      simp_rw [hterm]
      rw [Finset.sum_ite_eq]
      simp [hm]
    have hLHS_lim :
        Tendsto (fun M ↦ ∫ z : ℂ, F M z ∂μ) atTop (𝓝 (opCharFun (thermalOp s) u)) := by
      have hhas := hasSum_operatorTrace_comp_fockDiagOp
        (summable_abs_extendedThermalFockProb_one hs)
        (weylUnitary u).toLinearIsometry.toContinuousLinearMap
      rw [← thermalOp_def, ← opCharFun_def] at hhas
      let e : ℕ ≃ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm
      rw [← e.hasSum_iff] at hhas
      have hhas' :
          HasSum (fun m : ℕ ↦
              (thermalFockProb r m : ℂ) *
                ⟪fockBasis 1 (fun _ ↦ m), weylUnitary u (fockBasis 1 (fun _ ↦ m))⟫_ℂ)
            (opCharFun (thermalOp s) u) :=
        hhas.congr_fun fun m ↦ by
          have he : e m = fun _ : Fin 1 ↦ m := funext fun i ↦ by fin_cases i; rfl
          simp [he, hs_eq]
      simpa only [hLHS] using hhas'.tendsto_sum_nat
    have hRHS := integral_gaussianPlanar_coherent_charFun hr u
    rw [hs_eq] at hLHS_lim
    rw [hchar_eq, hs_eq, ← hRHS]
    exact tendsto_nhds_unique hLHS_lim hdom

private theorem inner_fockBasis_weylUnitary_eq_prod_integral {n : ℕ}
    (v : Fin n → ℂ) (a : Fin n → ℕ) :
    ⟪fockBasis n a, weylUnitary v (fockBasis n a)⟫_ℂ =
      ∏ k : Fin n,
        ∫ x : ℝ, (TauCeti.hermiteFunction (a k) x : ℂ) *
          (Complex.exp (Complex.I *
              ((Real.sqrt 2 * (v k).im * x - (v k).re * (v k).im : ℝ) : ℂ)) *
            (TauCeti.hermiteFunction (a k) (x - Real.sqrt 2 * (v k).re) : ℂ)) := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)
  have hmp :
      MeasurePreserving (fun ξ : Fin n → ℝ ↦ fun k ↦ ξ k - Real.sqrt 2 * (v k).re) μ μ :=
    MeasureTheory.measurePreserving_pi (fun _ : Fin n ↦ (volume : Measure ℝ))
      (fun _ : Fin n ↦ (volume : Measure ℝ))
      (f := fun k x ↦ x - Real.sqrt 2 * (v k).re)
      fun k ↦ MeasureTheory.measurePreserving_sub_right volume (Real.sqrt 2 * (v k).re)
  have hT := hmp.quasiMeasurePreserving.tendsto_ae.eventually
    (TauCeti.coeFn_hermiteFunctionPiBasis ℂ (Fin n) a)
  have hinner :
      ⟪fockBasis n a, weylUnitary v (fockBasis n a)⟫_ℂ =
        ∫ ξ : Fin n → ℝ,
          ∏ k : Fin n,
            (TauCeti.hermiteFunction (a k) (ξ k) : ℂ) *
              (Complex.exp (Complex.I *
                ((Real.sqrt 2 * (v k).im * ξ k - (v k).re * (v k).im : ℝ) : ℂ)) *
                (TauCeti.hermiteFunction (a k) (ξ k - Real.sqrt 2 * (v k).re) : ℂ)) ∂μ := by
    rw [L2.inner_def, fockBasis_def]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.coeFn_hermiteFunctionPiBasis ℂ (Fin n) a,
      coeFn_weylUnitary v (TauCeti.hermiteFunctionPiBasis ℂ (Fin n) a), hT]
      with ξ ha hweyl hshift
    rw [hweyl, weylOp_def, ha, hshift, RCLike.inner_apply, starRingEnd_apply, star_def]
    simp only [Complex.coe_algebraMap, map_prod, Complex.conj_ofReal]
    have hexp :
        Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, (v k).im * ξ k -
          ∑ k : Fin n, (v k).re * (v k).im : ℝ) : ℂ)) =
        ∏ k : Fin n, Complex.exp (Complex.I * ((Real.sqrt 2 * (v k).im * ξ k -
          (v k).re * (v k).im : ℝ) : ℂ)) := by
      rw [← Complex.exp_sum, Finset.mul_sum]
      congr 1
      simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hprod_comm :
        (∏ k : Fin n, (TauCeti.hermiteFunction (a k) (ξ k) : ℂ)) *
          ((∏ k : Fin n, Complex.exp (Complex.I * ((Real.sqrt 2 * (v k).im * ξ k -
              (v k).re * (v k).im : ℝ) : ℂ))) *
            ∏ k : Fin n, (TauCeti.hermiteFunction (a k) (ξ k - Real.sqrt 2 * (v k).re) : ℂ)) =
        ∏ k : Fin n,
          (TauCeti.hermiteFunction (a k) (ξ k) : ℂ) *
            (Complex.exp (Complex.I * ((Real.sqrt 2 * (v k).im * ξ k -
              (v k).re * (v k).im : ℝ) : ℂ)) *
              (TauCeti.hermiteFunction (a k) (ξ k - Real.sqrt 2 * (v k).re) : ℂ)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rw [mul_comm _ (∏ k : Fin n, (TauCeti.hermiteFunction (a k) (ξ k) : ℂ)), ← mul_assoc, hexp,
      mul_assoc, hprod_comm]
  rw [hinner]
  exact MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun k (x : ℝ) ↦ (TauCeti.hermiteFunction (a k) x : ℂ) *
      (Complex.exp (Complex.I *
        ((Real.sqrt 2 * (v k).im * x - (v k).re * (v k).im : ℝ) : ℂ)) *
        (TauCeti.hermiteFunction (a k) (x - Real.sqrt 2 * (v k).re) : ℂ)))

/-- Factorization of Fock-basis Weyl matrix elements across modes:
$\langle \mathbf{m} \vert W(\mathbf{u}) \vert \mathbf{m} \rangle =
\prod_{k=1}^n \langle m_k \vert W(u_k) \vert m_k \rangle$. -/
theorem inner_fockBasis_weylUnitary_eq_prod (u : Fin n → ℂ) (m : Fin n → ℕ) :
    ⟪fockBasis n m, weylUnitary u (fockBasis n m)⟫_ℂ =
      ∏ k : Fin n,
        ⟪fockBasis 1 (fun _ ↦ m k), weylUnitary (fun _ ↦ u k) (fockBasis 1 (fun _ ↦ m k))⟫_ℂ := by
  rw [inner_fockBasis_weylUnitary_eq_prod_integral u m]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have h1 := inner_fockBasis_weylUnitary_eq_prod_integral (n := 1) (fun _ ↦ u k) (fun _ ↦ m k)
  rw [Fin.prod_univ_one] at h1
  exact h1.symm

private theorem charFun_extendedThermalDiag_eq_prod {n : ℕ} {s : Fin n → EReal}
    (hs : ∀ k : Fin n, (0 : EReal) < s k) (u : Fin n → ℂ) :
    charFun ⟨0, extendedThermalDiag s, isGaussianCovariance_extendedThermalDiag hs⟩ u =
      ∏ k : Fin n,
        charFun ⟨0, extendedThermalDiag (fun _ : Fin 1 ↦ s k),
          isGaussianCovariance_extendedThermalDiag (fun _ ↦ hs k)⟩ (fun _ ↦ u k) := by
  have hterm (k : Fin n) :
      charFun ⟨0, extendedThermalDiag (fun _ : Fin 1 ↦ s k),
          isGaussianCovariance_extendedThermalDiag (fun _ ↦ hs k)⟩ (fun _ ↦ u k) =
        Complex.exp (-((extendedCothHalf (s k) * ((u k).re ^ 2 + (u k).im ^ 2) : ℝ) : ℂ)) := by
    rw [charFun_def, charExponent_def, quadVar_extendedThermalDiag, Fin.sum_univ_one]
    simp [symplecticForm_def]
  simp_rw [hterm, ← Complex.exp_sum]
  rw [charFun_def, charExponent_def, quadVar_extendedThermalDiag]
  simp [symplecticForm_def, Finset.sum_neg_distrib]

private theorem norm_inner_fockBasis_weylUnitary_le {n : ℕ}
    (u : Fin n → ℂ) (m : Fin n → ℕ) :
    ‖⟪fockBasis n m, weylUnitary u (fockBasis n m)⟫_ℂ‖ ≤ 1 := by
  calc ‖⟪fockBasis n m, weylUnitary u (fockBasis n m)⟫_ℂ‖
      ≤ ‖fockBasis n m‖ * ‖weylUnitary u (fockBasis n m)‖ := norm_inner_le_norm _ _
    _ = 1 := by rw [(weylUnitary u).norm_map, (fockBasis n).orthonormal.1 m, mul_one]

private theorem hasSum_opCharFun_prodThermalOp :
    ∀ {n : ℕ} {s : Fin n → EReal} (hs : ∀ k : Fin n, (0 : EReal) < s k) (u : Fin n → ℂ),
      HasSum (fun m : Fin n → ℕ ↦
          (prodThermalFockProb s m : ℂ) * ⟪fockBasis n m, weylUnitary u (fockBasis n m)⟫_ℂ)
        (charFun ⟨0, extendedThermalDiag s, isGaussianCovariance_extendedThermalDiag hs⟩ u)
  | 0, s, hs, u => by
      have h0 :
          (∑ m : Fin 0 → ℕ, (prodThermalFockProb s m : ℂ) *
            ⟪fockBasis 0 m, weylUnitary u (fockBasis 0 m)⟫_ℂ) =
            charFun ⟨0, extendedThermalDiag s, isGaussianCovariance_extendedThermalDiag hs⟩ u := by
        rw [Fintype.sum_unique, inner_fockBasis_weylUnitary_eq_prod,
          charFun_extendedThermalDiag_eq_prod hs u]
        simp [prodThermalFockProb_def]
      exact h0 ▸ hasSum_fintype _
  | n + 1, s, hs, u => by
      have h1 :
          HasSum (fun m₀ : ℕ ↦
              (extendedThermalFockProb (s 0) m₀ : ℂ) *
                ⟪fockBasis 1 (fun _ ↦ m₀),
                  weylUnitary (fun _ ↦ u 0) (fockBasis 1 (fun _ ↦ m₀))⟫_ℂ)
            (charFun ⟨0, extendedThermalDiag (fun _ : Fin 1 ↦ s 0),
                isGaussianCovariance_extendedThermalDiag (fun _ ↦ hs 0)⟩
              (fun _ ↦ u 0)) := by
        have hhas := hasSum_operatorTrace_comp_fockDiagOp
          (summable_abs_extendedThermalFockProb_one (hs 0))
          (weylUnitary (fun _ : Fin 1 ↦ u 0)).toLinearIsometry.toContinuousLinearMap
        rw [← thermalOp_def, ← opCharFun_def, opCharFun_thermalOp (hs 0)] at hhas
        let e1 : ℕ ≃ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm
        rw [← e1.hasSum_iff] at hhas
        exact hhas.congr_fun fun m₀ ↦ by
          have heq : e1 m₀ = fun _ : Fin 1 ↦ m₀ := funext fun i ↦ by fin_cases i; rfl
          simp [heq]
      have hrest := hasSum_opCharFun_prodThermalOp (fun j : Fin n ↦ hs j.succ)
        (fun j : Fin n ↦ u j.succ)
      have hnorm1 :
          Summable (fun m₀ : ℕ ↦
            ‖(extendedThermalFockProb (s 0) m₀ : ℂ) *
              ⟪fockBasis 1 (fun _ ↦ m₀),
                weylUnitary (fun _ ↦ u 0) (fockBasis 1 (fun _ ↦ m₀))⟫_ℂ‖) := by
        refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m₀ ↦ ?_)
          (hasSum_extendedThermalFockProb (hs 0)).summable
        rw [norm_mul, Complex.norm_of_nonneg (extendedThermalFockProb_nonneg (hs 0) m₀)]
        exact mul_le_of_le_one_right (extendedThermalFockProb_nonneg (hs 0) m₀)
          (norm_inner_fockBasis_weylUnitary_le (fun _ ↦ u 0) (fun _ ↦ m₀))
      have hnorm2 :
          Summable (fun m' : Fin n → ℕ ↦
            ‖(prodThermalFockProb (fun j ↦ s j.succ) m' : ℂ) *
              ⟪fockBasis n m', weylUnitary (fun j ↦ u j.succ) (fockBasis n m')⟫_ℂ‖) := by
        refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m' ↦ ?_)
          (hasSum_prodThermalFockProb (fun j ↦ hs j.succ)).summable
        rw [norm_mul,
          Complex.norm_of_nonneg (prodThermalFockProb_nonneg (fun j ↦ hs j.succ) m')]
        exact mul_le_of_le_one_right (prodThermalFockProb_nonneg (fun j ↦ hs j.succ) m')
          (norm_inner_fockBasis_weylUnitary_le (fun j ↦ u j.succ) m')
      have hprod_sum := summable_mul_of_summable_norm hnorm1 hnorm2
      have hprod_val :
          (∑' p : ℕ × (Fin n → ℕ),
            ((extendedThermalFockProb (s 0) p.1 : ℂ) *
                ⟪fockBasis 1 (fun _ ↦ p.1),
                  weylUnitary (fun _ ↦ u 0) (fockBasis 1 (fun _ ↦ p.1))⟫_ℂ) *
              ((prodThermalFockProb (fun j ↦ s j.succ) p.2 : ℂ) *
                ⟪fockBasis n p.2, weylUnitary (fun j ↦ u j.succ) (fockBasis n p.2)⟫_ℂ)) =
          charFun ⟨0, extendedThermalDiag s, isGaussianCovariance_extendedThermalDiag hs⟩ u := by
        rw [← tsum_mul_tsum_of_summable_norm hnorm1 hnorm2, h1.tsum_eq, hrest.tsum_eq,
          charFun_extendedThermalDiag_eq_prod hs u,
          charFun_extendedThermalDiag_eq_prod (fun j ↦ hs j.succ) (fun j ↦ u j.succ),
          Fin.prod_univ_succ]
      have hprod_has := hprod_val ▸ hprod_sum.hasSum
      let e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) := Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ)
      rw [← e.hasSum_iff]
      refine hprod_has.congr_fun fun p ↦ ?_
      dsimp only [Function.comp_apply, e, Fin.consEquiv_apply]
      rw [prodThermalFockProb_def, Fin.prod_univ_succ,
        inner_fockBasis_weylUnitary_eq_prod, Fin.prod_univ_succ,
        inner_fockBasis_weylUnitary_eq_prod (fun j ↦ u j.succ) p.2, prodThermalFockProb_def]
      simp only [Fin.cons_zero, Fin.cons_succ, Complex.ofReal_mul, Complex.ofReal_prod]
      ring

/-- Quantum characteristic function of the $n$-mode product thermal density operator:
$\mathrm{Tr}(W(\mathbf{u}) \prod_{k=1}^n \rho(s_k)) = \widehat{\rho}(\mathbf{0}, D(\mathbf{s}))
(\mathbf{u})$. -/
theorem opCharFun_prodThermalOp {s : Fin n → EReal}
    (hs : ∀ k : Fin n, (0 : EReal) < s k) (u : Fin n → ℂ) :
    opCharFun (prodThermalOp s) u =
      charFun ⟨0, extendedThermalDiag s, isGaussianCovariance_extendedThermalDiag hs⟩ u := by
  have h1 := hasSum_operatorTrace_comp_fockDiagOp (summable_abs_prodThermalFockProb hs)
    (weylUnitary u).toLinearIsometry.toContinuousLinearMap
  rw [← prodThermalOp_def, ← opCharFun_def] at h1
  exact h1.unique (hasSum_opCharFun_prodThermalOp hs u)

/-! ### 3. Canonical Fock-space `gaussianDensityOp` and Section 4 structure theorem -/

private theorem opCharFun_conjCLM_of_symm_conj
    {T : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule)
    (U : BosonFockSpace n ≃ₗᵢ[ℂ] BosonFockSpace n) (c : ℂ) (u v : Fin n → ℂ)
    (hconj_apply : ∀ ψ : BosonFockSpace n, U.symm (weylUnitary u (U ψ)) = c • weylUnitary v ψ) :
    opCharFun (conjCLM U T) u = c * opCharFun T v := by
  let Wu := (weylUnitary u).toLinearIsometry.toContinuousLinearMap
  let Wv := (weylUnitary v).toLinearIsometry.toContinuousLinearMap
  let Uclm := U.toLinearIsometry.toContinuousLinearMap
  let Usymm := U.symm.toLinearIsometry.toContinuousLinearMap
  have hfin : T.nuclearENorm < ∞ :=
    TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
      (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr hT)
  have hleft : (Wu ∘L Uclm) ∘L T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule :=
    ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hfin _
  have hconj : Usymm ∘L (Wu ∘L Uclm) = c • Wv :=
    ContinuousLinearMap.ext fun ψ ↦ hconj_apply ψ
  calc opCharFun (conjCLM U T) u
      = (Wu ∘L (Uclm ∘L T ∘L Usymm)).operatorTrace := by rw [opCharFun_def, conjCLM_def]
    _ = (((Wu ∘L Uclm) ∘L T) ∘L Usymm).operatorTrace := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = (Usymm ∘L ((Wu ∘L Uclm) ∘L T)).operatorTrace :=
        (ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hleft Usymm).symm
    _ = ((Usymm ∘L (Wu ∘L Uclm)) ∘L T).operatorTrace := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = ((c • Wv) ∘L T).operatorTrace := by rw [hconj]
    _ = c * opCharFun T v := by
        rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.operatorTrace_smul, opCharFun_def]

/-- Weyl conjugation of a trace-class operator multiplies `opCharFun` by the symplectic phase
$e^{-2 i \omega(\mathbf{u}, \mathbf{z})}$. -/
theorem opCharFun_conjCLM_weylUnitary
    {T : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule)
    (z u : Fin n → ℂ) :
    opCharFun (conjCLM (weylUnitary z) T) u =
      Complex.exp (-2 * Complex.I * (symplecticForm u z : ℂ)) * opCharFun T u := by
  refine opCharFun_conjCLM_of_symm_conj hT (weylUnitary z) _ u u fun ψ ↦ ?_
  simp only [weylUnitary_symm, weylUnitary_comp, map_smul, smul_smul, ← Complex.exp_add]
  have hadd : -z + (u + z) = u := by abel
  have hω : symplecticForm u z + symplecticForm (-z) (u + z) = 2 * symplecticForm u z := by
    rw [symplecticForm_add_right]
    have hneg : (-z) = (-1 : ℝ) • z := by ext k; simp
    have hzz : symplecticForm (-z) z = 0 := by
      simpa using symplecticForm_smul_left (-1 : ℝ) z z
    rw [hzz, add_zero, hneg, symplecticForm_smul_left, symplecticForm_comm z u]
    ring
  rw [hadd]
  congr 2
  have hcast := congrArg (fun r : ℝ ↦ -Complex.I * (r : ℂ)) hω
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_add] at hcast
  rw [show -2 * Complex.I * (symplecticForm u z : ℂ) =
      -Complex.I * (2 * (symplecticForm u z : ℂ)) by ring, ← hcast]

/-- Metaplectic conjugation $\Gamma(L) T \Gamma(L)^{-1}$ of a trace-class operator acts on
`opCharFun` via `symplecticAction L⁻¹`. -/
theorem opCharFun_conjCLM_metaplecticUnitary
    {T : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule)
    {L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hL : L ∈ Matrix.symplecticGroup (Fin n) ℝ) (u : Fin n → ℂ) :
    opCharFun (conjCLM (metaplecticUnitary L) T) u =
      opCharFun T (symplecticAction L⁻¹ u) := by
  simpa using opCharFun_conjCLM_of_symm_conj hT (metaplecticUnitary L) 1 u
    (symplecticAction L⁻¹ u) fun ψ ↦ by
      simpa using metaplecticUnitary_symm_conj_weylUnitary hL u ψ

/-- Inverse metaplectic conjugation $\Gamma(L)^{-1} T \Gamma(L)$ of a trace-class operator acts on
`opCharFun` via `symplecticAction L`. -/
theorem opCharFun_conjCLM_metaplecticUnitary_symm
    {T : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule)
    {L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hL : L ∈ Matrix.symplecticGroup (Fin n) ℝ) (u : Fin n → ℂ) :
    opCharFun (conjCLM (metaplecticUnitary L).symm T) u =
      opCharFun T (symplecticAction L u) := by
  simpa using opCharFun_conjCLM_of_symm_conj hT (metaplecticUnitary L).symm 1 u
    (symplecticAction L u) fun ψ ↦ by
      simpa using metaplecticUnitary_conj_weylUnitary hL u ψ

/-- The canonical Fock-space density operator on `BosonFockSpace n` realizing an $n$-mode Gaussian
state `ρ : GaussianState n` via Williamson normal form, metaplectic/Weyl unitaries, and
`prodThermalOp`. -/
def gaussianDensityOp (ρ : GaussianState n) : BosonFockSpace n →L[ℂ] BosonFockSpace n :=
  let ν := (exists_williamsonNormalForm ρ.cov_isGaussian).choose
  let L₀ : Matrix.symplecticGroup (Fin n) ℝ :=
    ⟨(exists_williamsonNormalForm ρ.cov_isGaussian).choose_spec.choose,
      (exists_williamsonNormalForm ρ.cov_isGaussian).choose_spec.choose_spec.2.2.1⟩
  let s : Fin n → EReal := fun k ↦ symplecticEigenvalueToThermal (ν k)
  let L : Matrix.symplecticGroup (Fin n) ℝ := L₀⁻¹
  conjCLM ((metaplecticUnitary L.1).trans (weylUnitary ρ.mean)) (prodThermalOp s)

theorem gaussianDensityOp_def (ρ : GaussianState n) :
    gaussianDensityOp ρ =
      let ν := (exists_williamsonNormalForm ρ.cov_isGaussian).choose
      let L₀ : Matrix.symplecticGroup (Fin n) ℝ :=
        ⟨(exists_williamsonNormalForm ρ.cov_isGaussian).choose_spec.choose,
          (exists_williamsonNormalForm ρ.cov_isGaussian).choose_spec.choose_spec.2.2.1⟩
      let s : Fin n → EReal := fun k ↦ symplecticEigenvalueToThermal (ν k)
      let L : Matrix.symplecticGroup (Fin n) ℝ := L₀⁻¹
      conjCLM ((metaplecticUnitary L.1).trans (weylUnitary ρ.mean)) (prodThermalOp s) := by rfl

/-- `gaussianDensityOp ρ` is a quantum density operator on `BosonFockSpace n`. -/
theorem isDensityOp_gaussianDensityOp (ρ : GaussianState n) :
    IsDensityOp (gaussianDensityOp ρ) := by
  let ν := (exists_williamsonNormalForm ρ.cov_isGaussian).choose
  have hs : ∀ k : Fin n, (0 : EReal) < symplecticEigenvalueToThermal (ν k) :=
    fun k ↦ symplecticEigenvalueToThermal_pos (ν k)
  rw [gaussianDensityOp_def]
  exact (isDensityOp_prodThermalOp hs).conjCLM _

theorem gaussianDensityOp_mem_traceClass (ρ : GaussianState n) :
    gaussianDensityOp ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule :=
  (isDensityOp_gaussianDensityOp ρ).mem_traceClass

@[simp]
theorem operatorTrace_gaussianDensityOp (ρ : GaussianState n) :
    (gaussianDensityOp ρ).operatorTrace = 1 :=
  (isDensityOp_gaussianDensityOp ρ).operatorTrace

private theorem quadVar_transpose_mul
    (C M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (u : Fin n → ℂ) :
    quadVar (Mᵀ * C * M) u = quadVar C (symplecticAction M u) := by
  rw [quadVar_def, quadVar_def, toRealPhase_symplecticAction, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    ← Matrix.mulVec_mulVec]

private theorem opCharFun_conjCLM_metaplectic_trans_weyl_prodThermalOp
    (m : Fin n → ℂ) (L : Matrix.symplecticGroup (Fin n) ℝ) (s : Fin n → EReal)
    (hs : ∀ k : Fin n, (0 : EReal) < s k) (u : Fin n → ℂ) :
    opCharFun (conjCLM ((metaplecticUnitary L.1).trans (weylUnitary m)) (prodThermalOp s)) u =
      charFun (extendedStandardGaussianState m L s hs) u := by
  have htr :
      conjCLM (metaplecticUnitary L.1) (prodThermalOp s) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule :=
    conjCLM_mem_traceClass _ (prodThermalOp_mem_traceClass hs)
  rw [conjCLM_trans, opCharFun_conjCLM_weylUnitary htr,
    opCharFun_conjCLM_metaplecticUnitary (prodThermalOp_mem_traceClass hs) L.2,
    opCharFun_prodThermalOp hs, charFun_def, charFun_def, charExponent_def, charExponent_def,
    extendedStandardGaussianState_mean, extendedStandardGaussianState_cov,
    SymplecticGroup.coe_inv', quadVar_transpose_mul, ← Complex.exp_add]
  congr 1
  simp only [symplecticForm_def, toRealPhase_zero, Matrix.mulVec_zero, dotProduct_zero,
    Complex.ofReal_zero, mul_zero, zero_sub]
  ring

private def williamsonParams (ρ : GaussianState n) :
    (Fin n → EReal) × Matrix.symplecticGroup (Fin n) ℝ :=
  let hex := exists_williamsonNormalForm ρ.cov_isGaussian
  let ν := hex.choose
  let L₀ : Matrix.symplecticGroup (Fin n) ℝ :=
    ⟨hex.choose_spec.choose, hex.choose_spec.choose_spec.2.2.1⟩
  (fun k ↦ symplecticEigenvalueToThermal (ν k), L₀⁻¹)

private theorem gaussianDensityOp_eq_williamsonParams (ρ : GaussianState n) :
    gaussianDensityOp ρ =
      conjCLM ((metaplecticUnitary (williamsonParams ρ).2.1).trans (weylUnitary ρ.mean))
        (prodThermalOp (williamsonParams ρ).1) := rfl

private theorem williamsonParams_spec (ρ : GaussianState n) :
    ∃ (hs : ∀ k : Fin n, (0 : EReal) < (williamsonParams ρ).1 k),
      Monotone (williamsonParams ρ).1 ∧
      ρ = extendedStandardGaussianState ρ.mean (williamsonParams ρ).2
        (williamsonParams ρ).1 hs := by
  let hex := exists_williamsonNormalForm ρ.cov_isGaussian
  let ν := hex.choose
  let L₀ : Matrix.symplecticGroup (Fin n) ℝ :=
    ⟨hex.choose_spec.choose, hex.choose_spec.choose_spec.2.2.1⟩
  have hs : ∀ k : Fin n, (0 : EReal) < (williamsonParams ρ).1 k :=
    fun k ↦ symplecticEigenvalueToThermal_pos (ν k)
  have hmono : Monotone (williamsonParams ρ).1 := fun i j hij ↦
    symplecticEigenvalueToThermal_antitoneOn (hex.choose_spec.choose_spec.2.1 j)
      (hex.choose_spec.choose_spec.2.1 i) (hex.choose_spec.choose_spec.1 hij)
  have hcov :
      ρ.cov = (extendedStandardGaussianState ρ.mean (williamsonParams ρ).2
        (williamsonParams ρ).1 hs).cov := by
    rw [extendedStandardGaussianState_cov]
    have hL_inv : ((williamsonParams ρ).2⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1 = L₀.1 := by
      simp [williamsonParams, L₀]
    have hdiag_vec : (fun k ↦ extendedCothHalf ((williamsonParams ρ).1 k)) = ν := funext fun k ↦
      extendedCothHalf_symplecticEigenvalueToThermal (hex.choose_spec.choose_spec.2.1 k)
    have hdiag : extendedThermalDiag (williamsonParams ρ).1 =
        Matrix.fromBlocks (Matrix.diagonal ν) 0 0 (Matrix.diagonal ν) := by
      rw [extendedThermalDiag_def, Matrix.williamsonDiag_def, hdiag_vec]
    rw [hL_inv, hdiag]
    exact hex.choose_spec.choose_spec.2.2.2
  exact ⟨hs, hmono, GaussianState.ext (extendedStandardGaussianState_mean _ _ _ hs).symm hcov⟩

/-- The operator characteristic function of `gaussianDensityOp ρ` equals `charFun ρ`. -/
@[simp]
theorem opCharFun_gaussianDensityOp (ρ : GaussianState n) (u : Fin n → ℂ) :
    opCharFun (gaussianDensityOp ρ) u = charFun ρ u := by
  obtain ⟨hs, _, hρ⟩ := williamsonParams_spec ρ
  rw [gaussianDensityOp_eq_williamsonParams,
    opCharFun_conjCLM_metaplectic_trans_weyl_prodThermalOp _ _ _ hs, ← hρ]

/-- Uniqueness of the Fock-space Gaussian density operator from its characteristic function. -/
theorem eq_gaussianDensityOp_of_opCharFun_eq
    {T : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule)
    {ρ : GaussianState n} (h : ∀ u : Fin n → ℂ, opCharFun T u = charFun ρ u) :
    T = gaussianDensityOp ρ :=
  eq_of_opCharFun_eq_opCharFun_of_mem_traceClass hT (gaussianDensityOp_mem_traceClass ρ)
    fun u ↦ (h u).trans (opCharFun_gaussianDensityOp ρ u).symm

/-- `gaussianDensityOp` is injective on `GaussianState n`. -/
theorem gaussianDensityOp_injective : Function.Injective (@gaussianDensityOp n) := by
  intro ρ₁ ρ₂ h
  refine charFun_injective (funext fun u ↦ ?_)
  rw [← opCharFun_gaussianDensityOp ρ₁ u, ← opCharFun_gaussianDensityOp ρ₂ u, h]

/-- Evaluation of `gaussianDensityOp` on `extendedStandardGaussianState`. -/
theorem gaussianDensityOp_extendedStandardGaussianState (m : Fin n → ℂ)
    (L : Matrix.symplecticGroup (Fin n) ℝ) (s : Fin n → EReal)
    (hs : ∀ k : Fin n, (0 : EReal) < s k) :
    gaussianDensityOp (extendedStandardGaussianState m L s hs) =
      conjCLM ((metaplecticUnitary L.1).trans (weylUnitary m)) (prodThermalOp s) :=
  (eq_gaussianDensityOp_of_opCharFun_eq
    (conjCLM_mem_traceClass _ (prodThermalOp_mem_traceClass hs))
    (opCharFun_conjCLM_metaplectic_trans_weyl_prodThermalOp m L s hs)).symm

/-- Evaluation of `gaussianDensityOp` on `standardGaussianState`. -/
theorem gaussianDensityOp_standardGaussianState (m : Fin n → ℂ)
    (L : Matrix.symplecticGroup (Fin n) ℝ) (s : Fin n → ℝ) (hs : ∀ k : Fin n, 0 < s k) :
    gaussianDensityOp (standardGaussianState m L s hs) =
      conjCLM ((metaplecticUnitary L.1).trans (weylUnitary m))
        (prodThermalOp (fun k ↦ (s k : EReal))) := by
  have hsE : ∀ k : Fin n, (0 : EReal) < (s k : EReal) := fun k ↦ EReal.coe_pos.mpr (hs k)
  have hst : standardGaussianState m L s hs = extendedStandardGaussianState m L _ hsE := by
    ext <;> simp
  rw [hst]
  exact gaussianDensityOp_extendedStandardGaussianState m L _ hsE

/-- `gaussianDensityOp` of a centered extended thermal Gaussian state equals `prodThermalOp s`. -/
theorem gaussianDensityOp_extendedThermalDiag {s : Fin n → EReal}
    (hs : ∀ k : Fin n, (0 : EReal) < s k) :
    gaussianDensityOp ⟨0, extendedThermalDiag s, isGaussianCovariance_extendedThermalDiag hs⟩ =
      prodThermalOp s :=
  (eq_gaussianDensityOp_of_opCharFun_eq (prodThermalOp_mem_traceClass hs)
    (opCharFun_prodThermalOp hs)).symm

/-- `gaussianDensityOp` of a centered finite-temperature thermal Gaussian state equals
`prodThermalOp (fun k ↦ (s k : EReal))`. -/
theorem gaussianDensityOp_thermalDiag {s : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k) :
    gaussianDensityOp ⟨0, thermalDiag s, isGaussianCovariance_thermalDiag hs⟩ =
      prodThermalOp (fun k ↦ (s k : EReal)) := by
  have hsE : ∀ k : Fin n, (0 : EReal) < (s k : EReal) := fun k ↦ EReal.coe_pos.mpr (hs k)
  have hst : (⟨0, thermalDiag s, isGaussianCovariance_thermalDiag hs⟩ : GaussianState n) =
      ⟨0, extendedThermalDiag (fun k ↦ (s k : EReal)),
        isGaussianCovariance_extendedThermalDiag hsE⟩ := by
    ext <;> simp
  rw [hst]
  exact gaussianDensityOp_extendedThermalDiag hsE

/-- Existence part of the normal-form decomposition for $n$-mode Gaussian density operators: every
$n$-mode Gaussian state `ρ` and its Fock density operator `gaussianDensityOp ρ` decompose into a
nondecreasing tuple of inverse temperatures $0 < s_1 \le \dots \le s_n \le \infty$ and a symplectic
matrix $L \in \mathrm{Sp}(2n, \mathbb{R})$. -/
theorem exists_gaussianDensityOp_standardForm (ρ : GaussianState n) :
    ∃ (s : Fin n → EReal) (L : Matrix.symplecticGroup (Fin n) ℝ)
      (hs : ∀ k, (0 : EReal) < s k),
      Monotone s ∧
      ρ = extendedStandardGaussianState ρ.mean L s hs ∧
      gaussianDensityOp ρ =
        conjCLM ((metaplecticUnitary L.1).trans (weylUnitary ρ.mean)) (prodThermalOp s) := by
  obtain ⟨hs, hmono, hρ⟩ := williamsonParams_spec ρ
  refine ⟨_, _, hs, hmono, hρ, ?_⟩
  rw [gaussianDensityOp_eq_williamsonParams]

/-- Uniqueness of the nondecreasing extended inverse-temperature parameters $0 < s_1 \le \dots \le
s_n \le \infty$ from the covariance matrix factorization $C = (L^{-1})^T D(\mathbf{s}) L^{-1}$. -/
theorem extendedThermalDiag_symplectic_unique
    {L L' : Matrix.symplecticGroup (Fin n) ℝ} {s s' : Fin n → EReal}
    (hs : ∀ k, (0 : EReal) < s k) (hs' : ∀ k, (0 : EReal) < s' k)
    (hmono : Monotone s) (hmono' : Monotone s')
    (heq : (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1ᵀ * extendedThermalDiag s *
        (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1 =
      (L'⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1ᵀ * extendedThermalDiag s' *
        (L'⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1) :
    s = s' := by
  let ν : Fin n → ℝ := fun k ↦ extendedCothHalf (s k)
  let ν' : Fin n → ℝ := fun k ↦ extendedCothHalf (s' k)
  have hν_pos : ∀ k, 0 < ν k := fun k ↦ by linarith [one_half_le_extendedCothHalf (hs k)]
  have hν'_pos : ∀ k, 0 < ν' k := fun k ↦ by linarith [one_half_le_extendedCothHalf (hs' k)]
  have hanti : Antitone ν := fun i j hij ↦ by
    rcases eq_or_lt_of_le (hmono hij) with h | h
    · simp [ν, h]
    · exact (extendedCothHalf_strictAntiOn (hs i) (hs j) h).le
  have hanti' : Antitone ν' := fun i j hij ↦ by
    rcases eq_or_lt_of_le (hmono' hij) with h | h
    · simp [ν', h]
    · exact (extendedCothHalf_strictAntiOn (hs' i) (hs' j) h).le
  have h1 :
      ((L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1ᵀ * extendedThermalDiag s *
          (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1) =
        (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1ᵀ *
          Matrix.fromBlocks (Matrix.diagonal ν) 0 0 (Matrix.diagonal ν) *
          (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1 := by
    rw [extendedThermalDiag_def, Matrix.williamsonDiag_def]
  have h2 :
      ((L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1ᵀ * extendedThermalDiag s *
          (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1) =
        (L'⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1ᵀ *
          Matrix.fromBlocks (Matrix.diagonal ν') 0 0 (Matrix.diagonal ν') *
          (L'⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1 := by
    rw [heq, extendedThermalDiag_def, Matrix.williamsonDiag_def]
  have hν_eq : ν = ν' :=
    williamsonNormalForm_unique (L⁻¹).2 (L'⁻¹).2 hν_pos hν'_pos hanti hanti' h1 h2
  ext k
  exact extendedCothHalf_strictAntiOn.injOn (hs k) (hs' k) (congrFun hν_eq k)

/-- Uniqueness of the nondecreasing inverse-temperature sequence $\mathbf{s}$ and mean $\mathbf{m}$
in the standard operator decomposition. -/
theorem gaussianStructureParams_unique
    {m m' : Fin n → ℂ} {L L' : Matrix.symplecticGroup (Fin n) ℝ}
    {s s' : Fin n → EReal}
    (hs : ∀ k, (0 : EReal) < s k) (hs' : ∀ k, (0 : EReal) < s' k)
    (hmono : Monotone s) (hmono' : Monotone s')
    (heq : conjCLM ((metaplecticUnitary L.1).trans (weylUnitary m)) (prodThermalOp s) =
      conjCLM ((metaplecticUnitary L'.1).trans (weylUnitary m')) (prodThermalOp s')) :
    s = s' ∧ m = m' := by
  rw [← gaussianDensityOp_extendedStandardGaussianState m L s hs,
    ← gaussianDensityOp_extendedStandardGaussianState m' L' s' hs'] at heq
  have hstate := gaussianDensityOp_injective heq
  have hm : m = m' := by
    simpa [extendedStandardGaussianState_mean] using congrArg GaussianState.mean hstate
  have hcov :
      (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1ᵀ * extendedThermalDiag s *
          (L⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1 =
        (L'⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1ᵀ * extendedThermalDiag s' *
          (L'⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1 := by
    simpa [extendedStandardGaussianState_cov] using congrArg GaussianState.cov hstate
  exact ⟨extendedThermalDiag_symplectic_unique hs hs' hmono hmono' hcov, hm⟩

/-- The Fock density operator of a coherent Gaussian state is the coherent-state rank-one
projector $\vert W(\mathbf{m})\Omega\rangle\langle W(\mathbf{m})\Omega\vert$. -/
theorem gaussianDensityOp_coherentGaussianState (m : Fin n → ℂ) :
    gaussianDensityOp (coherentGaussianState m) = rankOne ℂ (coherentState m) (coherentState m) :=
  (eq_gaussianDensityOp_of_opCharFun_eq
    (ContinuousLinearMap.rankOne_mem_traceClass (coherentState m) (coherentState m))
    (opCharFun_coherentState m)).symm

/-- The Fock density operator of the vacuum Gaussian state is
$\vert\Omega\rangle\langle\Omega\vert$. -/
theorem gaussianDensityOp_vacuumGaussianState (n : ℕ) :
    gaussianDensityOp (vacuumGaussianState n) = rankOne ℂ (vacuumState n) (vacuumState n) := by
  have hvac : vacuumGaussianState n = coherentGaussianState 0 := by ext <;> simp
  rw [hvac, gaussianDensityOp_coherentGaussianState, coherentState_def, weylUnitary_zero]

/-- Weyl translation symmetry on Fock-space Gaussian density operators:
$W(\mathbf{z}) \hat{\rho} W(\mathbf{z})^\dagger = \widehat{\mathrm{weylShift}\,\mathbf{z}\,\rho}$.
-/
theorem conjCLM_weylUnitary_gaussianDensityOp (z : Fin n → ℂ) (ρ : GaussianState n) :
    conjCLM (weylUnitary z) (gaussianDensityOp ρ) = gaussianDensityOp (weylShift z ρ) := by
  refine eq_gaussianDensityOp_of_opCharFun_eq
    (conjCLM_mem_traceClass _ (gaussianDensityOp_mem_traceClass ρ)) fun u ↦ ?_
  rw [opCharFun_conjCLM_weylUnitary (gaussianDensityOp_mem_traceClass ρ) z u,
    opCharFun_gaussianDensityOp, charFun_weylShift]

private theorem charFun_symplecticConj (M : Matrix.symplecticGroup (Fin n) ℝ)
    (ρ : GaussianState n) (u : Fin n → ℂ) :
    charFun (symplecticConj M ρ) u = charFun ρ (symplecticAction M.1 u) := by
  have hω : symplecticForm u (symplecticConj M ρ).mean =
      symplecticForm (symplecticAction M.1 u) ρ.mean := by
    rw [symplecticConj_mean, ← symplecticForm_symplecticAction M.2 u, ← symplecticAction_mul]
    have hMM : M.1 * (M⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1 = 1 :=
      congrArg Subtype.val (mul_inv_cancel M)
    rw [hMM, symplecticAction_one]
  have hq : quadVar (symplecticConj M ρ).cov u = quadVar ρ.cov (symplecticAction M.1 u) := by
    rw [symplecticConj_cov, quadVar_transpose_mul]
  rw [charFun_def, charFun_def, charExponent_def, charExponent_def, hω, hq]

/-- Symplectic conjugation symmetry on Fock-space Gaussian density operators:
$\Gamma(M)^{-1} \hat{\rho} \Gamma(M) = \widehat{\mathrm{symplecticConj}\,M\,\rho}$. -/
theorem conjCLM_metaplectic_symm_gaussianDensityOp (M : Matrix.symplecticGroup (Fin n) ℝ)
    (ρ : GaussianState n) :
    conjCLM (metaplecticUnitary M.1).symm (gaussianDensityOp ρ) =
      gaussianDensityOp (symplecticConj M ρ) := by
  refine eq_gaussianDensityOp_of_opCharFun_eq
    (conjCLM_mem_traceClass _ (gaussianDensityOp_mem_traceClass ρ)) fun u ↦ ?_
  rw [opCharFun_conjCLM_metaplecticUnitary_symm (gaussianDensityOp_mem_traceClass ρ) M.2 u,
    opCharFun_gaussianDensityOp, ← charFun_symplecticConj]

/-- Disentangling Gaussian symmetry on Fock-space Gaussian density operators:
$(W(\pmb{\ell})\Gamma(L))^{-1} \hat{\rho} W(\pmb{\ell})\Gamma(L) =
\widehat{\mathrm{disentangleGaussian}\,\pmb{\ell}\,L\,\rho}$. -/
theorem conjCLM_disentangle_gaussianDensityOp (ℓ : Fin n → ℂ)
    (L : Matrix.symplecticGroup (Fin n) ℝ) (ρ : GaussianState n) :
    conjCLM ((metaplecticUnitary L.1).trans (weylUnitary ℓ)).symm (gaussianDensityOp ρ) =
      gaussianDensityOp (disentangleGaussian ℓ L ρ) := by
  have hsymm :
      ((metaplecticUnitary L.1).trans (weylUnitary ℓ)).symm =
        (weylUnitary (-ℓ)).trans (metaplecticUnitary L.1).symm := by
    ext ψ; simp [LinearIsometryEquiv.symm_trans]
  rw [hsymm, conjCLM_trans, conjCLM_weylUnitary_gaussianDensityOp,
    conjCLM_metaplectic_symm_gaussianDensityOp, disentangleGaussian_def]

end Papers.arxiv_2102_06708
