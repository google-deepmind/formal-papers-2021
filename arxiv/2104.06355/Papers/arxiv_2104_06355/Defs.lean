module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Burnashev, "On Minimax Detection of
   Gaussian Stochastic Sequences and Gaussian Stationary Signals", arXiv:2104.06355 (v1),
   https://arxiv.org/abs/2104.06355. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SimultaneousSymmDiag
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

import PaperLib.Probability.Distributions.GaussianSum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation

/-!
# Definitions, Models, Error Probabilities, and Likelihood Identities for `arXiv:2104.06355v1`

This module formalizes models (1) and (2), error probabilities, likelihood ratio detectors,
Kullback--Leibler divergence formulas, assumptions I--VI, compatibility functionals `f(M, V)`,
`t(S, V)`, `f(S, K)`, and Gaussian quadratic-form expectation identities (Eq. (73)--
Eq. (77)) from M. V. Burnashev, *"On Minimax Detection of Gaussian Stochastic Sequences
and Gaussian Stationary Signals"* (`arXiv:2104.06355v1`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2104_06355

/-! ### 1. Gaussian sequence models (1) and (2) and testing probabilities -/

/-- Null hypothesis law `P_{I_n} = N(0, I_n)` on `EuclideanSpace ℝ (Fin n)` (Eq. (1)). -/
def noiseLaw (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)

theorem noiseLaw_def (n : ℕ) :
    noiseLaw n = multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

instance instIsProbabilityMeasureNoiseLaw (n : ℕ) : IsProbabilityMeasure (noiseLaw n) := by
  rw [noiseLaw_def]; infer_instance

/-- Alternative hypothesis law `Q_{M_n} = N(0, M_n)` for model (1) (Eq. (1)). -/
def altLaw {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 M

theorem altLaw_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    altLaw M = multivariateGaussian 0 M := by rfl

instance instIsProbabilityMeasureAltLaw {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsProbabilityMeasure (altLaw M) := by
  rw [altLaw_def]; infer_instance

/-- Signal-plus-white-noise law `N(0, I_n + S_n)` for model (2) (Eq. (2)). -/
def signalNoiseLaw {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (1 + S)

theorem signalNoiseLaw_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    signalNoiseLaw S = multivariateGaussian 0 (1 + S) := by rfl

instance instIsProbabilityMeasureSignalNoiseLaw {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    IsProbabilityMeasure (signalNoiseLaw S) := by
  rw [signalNoiseLaw_def]; infer_instance

/-- Sum of independent `N(0, I_n)` noise and `N(0, S_n)` signal has law `N(0, I_n + S_n)`
(Eq. (2)). -/
theorem hasLaw_add_of_indepFun_noise_signal {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ s : Ω → EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hξ : HasLaw ξ (noiseLaw n) P) (hs : HasLaw s (altLaw S) P)
    (hind : IndepFun ξ s P) :
    HasLaw (fun ω ↦ ξ ω + s ω) (signalNoiseLaw S) P := by
  have hξ' : HasLaw ξ (multivariateGaussian 0 1) P := by simpa [noiseLaw_def] using hξ
  have hs' : HasLaw s (multivariateGaussian 0 S) P := by simpa [altLaw_def] using hs
  rw [signalNoiseLaw_def]
  exact hind.hasLaw_add_multivariateGaussian_zero hξ' hs' Matrix.PosDef.one.posSemidef hS

/-- First-kind error (false alarm) probability `α(D) = P_{I_n}(Dᶜ)` (Eq. (4)). -/
def falseAlarmProb {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (noiseLaw n).real Dᶜ

theorem falseAlarmProb_def {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) :
    falseAlarmProb D = (noiseLaw n).real Dᶜ := by rfl

/-- Second-kind error (miss) probability for a single covariance matrix `Q_{M_n}(D)`. -/
def missProbMatrix {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (altLaw M).real D

theorem missProbMatrix_def {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (M : Matrix (Fin n) (Fin n) ℝ) :
    missProbMatrix D M = (altLaw M).real D := by rfl

/-- Worst-case second-kind error probability `β(D, ℳ) = sup_{M ∈ ℳ} Q_M(D)`
(Eq. (5)). -/
def missProb {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (ℳ : Set (Matrix (Fin n) (Fin n) ℝ)) : ℝ :=
  sSup { missProbMatrix D M | M ∈ ℳ }

theorem missProb_def {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (ℳ : Set (Matrix (Fin n) (Fin n) ℝ)) :
    missProb D ℳ = sSup { missProbMatrix D M | M ∈ ℳ } := by rfl

/-- Minimax second-kind error probability `β(α, ℳ)` (Eq. (6)). -/
def minimaxMissProb {n : ℕ} (α : ℝ) (ℳ : Set (Matrix (Fin n) (Fin n) ℝ)) : ℝ :=
  sInf { missProb D ℳ | (D : Set (EuclideanSpace ℝ (Fin n))) (_ : MeasurableSet D)
    (_ : falseAlarmProb D ≤ α) }

theorem minimaxMissProb_def {n : ℕ} (α : ℝ) (ℳ : Set (Matrix (Fin n) (Fin n) ℝ)) :
    minimaxMissProb α ℳ =
      sInf { missProb D ℳ | (D : Set (EuclideanSpace ℝ (Fin n))) (_ : MeasurableSet D)
        (_ : falseAlarmProb D ≤ α) } := by rfl

/-- Minimum second-kind error probability `β(α, M_n)` for simple hypothesis testing against
`M_n`. -/
def simpleMissProb {n : ℕ} (α : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf { missProbMatrix D M | (D : Set (EuclideanSpace ℝ (Fin n))) (_ : MeasurableSet D)
    (_ : falseAlarmProb D ≤ α) }

theorem simpleMissProb_def {n : ℕ} (α : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    simpleMissProb α M =
      sInf { missProbMatrix D M | (D : Set (EuclideanSpace ℝ (Fin n))) (_ : MeasurableSet D)
        (_ : falseAlarmProb D ≤ α) } := by rfl

theorem falseAlarmProb_nonneg {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ falseAlarmProb D := measureReal_nonneg

theorem falseAlarmProb_le_one {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) :
    falseAlarmProb D ≤ 1 := measureReal_le_one

theorem missProbMatrix_nonneg {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ missProbMatrix D M := measureReal_nonneg

theorem missProbMatrix_le_one {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (M : Matrix (Fin n) (Fin n) ℝ) : missProbMatrix D M ≤ 1 := measureReal_le_one

theorem missProbMatrix_le_missProb {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {ℳ : Set (Matrix (Fin n) (Fin n) ℝ)} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ ℳ) :
    missProbMatrix D M ≤ missProb D ℳ := by
  rw [missProb_def]
  exact le_csSup ⟨1, by rintro _ ⟨V, _, rfl⟩; exact missProbMatrix_le_one D V⟩ ⟨M, hM, rfl⟩

theorem missProb_nonneg {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {ℳ : Set (Matrix (Fin n) (Fin n) ℝ)} (hℳ : ℳ.Nonempty) :
    0 ≤ missProb D ℳ := by
  obtain ⟨M, hM⟩ := hℳ
  exact (missProbMatrix_nonneg D M).trans (missProbMatrix_le_missProb hM)

theorem missProb_le_one {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (ℳ : Set (Matrix (Fin n) (Fin n) ℝ)) (hℳ : ℳ.Nonempty) :
    missProb D ℳ ≤ 1 := by
  rw [missProb_def]
  refine csSup_le ?_ ?_
  · obtain ⟨M, hM⟩ := hℳ; exact ⟨_, M, hM, rfl⟩
  · rintro _ ⟨M, _, rfl⟩; exact missProbMatrix_le_one D M

theorem simpleMissProb_nonneg {n : ℕ} (α : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ simpleMissProb α M := by
  rw [simpleMissProb_def]
  exact Real.sInf_nonneg (by rintro _ ⟨D, _, _, rfl⟩; exact missProbMatrix_nonneg D M)

theorem simpleMissProb_le_missProbMatrix {n : ℕ} {α : ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hDm : MeasurableSet D) (hDα : falseAlarmProb D ≤ α) :
    simpleMissProb α M ≤ missProbMatrix D M := by
  rw [simpleMissProb_def]
  exact csInf_le ⟨0, by rintro _ ⟨E, _, _, rfl⟩; exact missProbMatrix_nonneg E M⟩
    ⟨D, hDm, hDα, rfl⟩

theorem minimaxMissProb_nonneg {n : ℕ} (α : ℝ) {ℳ : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hℳ : ℳ.Nonempty) : 0 ≤ minimaxMissProb α ℳ := by
  rw [minimaxMissProb_def]
  exact Real.sInf_nonneg (by rintro _ ⟨D, _, _, rfl⟩; exact missProb_nonneg hℳ)

theorem minimaxMissProb_le_missProb {n : ℕ} {α : ℝ} {ℳ : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hℳ : ℳ.Nonempty) {D : Set (EuclideanSpace ℝ (Fin n))}
    (hDm : MeasurableSet D) (hDα : falseAlarmProb D ≤ α) :
    minimaxMissProb α ℳ ≤ missProb D ℳ := by
  rw [minimaxMissProb_def]
  exact csInf_le ⟨0, by rintro _ ⟨E, _, _, rfl⟩; exact missProb_nonneg hℳ⟩
    ⟨D, hDm, hDα, rfl⟩

theorem simpleMissProb_singleton {n : ℕ} (α : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    minimaxMissProb α {M} = simpleMissProb α M := by
  simp only [minimaxMissProb_def, simpleMissProb_def, missProb_def]
  congr 1; ext r; constructor <;>
  · rintro ⟨D, hDm, hDα, rfl⟩
    refine ⟨D, hDm, hDα, ?_⟩
    simp

/-- For `0 ≤ α` and `M ∈ ℳ`, `β(α, M) ≤ β(α, ℳ)`. -/
theorem simpleMissProb_le_minimaxMissProb {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {ℳ : Set (Matrix (Fin n) (Fin n) ℝ)} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ ℳ) :
    simpleMissProb α M ≤ minimaxMissProb α ℳ := by
  rw [minimaxMissProb_def]
  refine le_csInf ?_ ?_
  · refine ⟨missProb Set.univ ℳ, Set.univ, MeasurableSet.univ, ?_, rfl⟩
    simp [falseAlarmProb_def, hα]
  · rintro _ ⟨D, hDm, hDα, rfl⟩
    exact (simpleMissProb_le_missProbMatrix hDm hDα).trans (missProbMatrix_le_missProb hM)

/-- Minimax inequality Eq. (7) / Eq. (8):
`sup_{M ∈ ℳ} β(α, M) ≤ β(α, ℳ)`. -/
theorem sup_simpleMissProb_le_minimaxMissProb {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {ℳ : Set (Matrix (Fin n) (Fin n) ℝ)} (hℳ : ℳ.Nonempty) :
    sSup { simpleMissProb α M | M ∈ ℳ } ≤ minimaxMissProb α ℳ := by
  refine csSup_le ?_ ?_
  · obtain ⟨M, hM⟩ := hℳ; exact ⟨_, M, hM, rfl⟩
  · rintro _ ⟨M, hM, rfl⟩; exact simpleMissProb_le_minimaxMissProb hα hM

/-! ### 2. Log-likelihood ratios, LRT acceptance regions, and KL divergence -/

/-- Log-likelihood ratio `ln(p_{V_n}(y) / p_{M_n}(y))` for zero-mean Gaussian densities
(Eq. (11)). -/
def llrPair {n : ℕ} (V M : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  2⁻¹ * (Real.log (M.det / V.det) + ⟪y, (M⁻¹ - V⁻¹).toEuclideanLin y⟫)

theorem llrPair_def {n : ℕ} (V M : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    llrPair V M y = 2⁻¹ * (Real.log (M.det / V.det) + ⟪y, (M⁻¹ - V⁻¹).toEuclideanLin y⟫) := by rfl

/-- Log-likelihood ratio `f_{M_n}(y) = ln(p_{I_n}(y) / p_{M_n}(y))` (Eq. (12),
Eq. (13)). -/
def llrFun {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  2⁻¹ * (Real.log M.det + ⟪y, (M⁻¹ - 1).toEuclideanLin y⟫)

theorem llrFun_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    llrFun M y = 2⁻¹ * (Real.log M.det + ⟪y, (M⁻¹ - 1).toEuclideanLin y⟫) := by rfl

theorem llrFun_eq_llrPair {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : llrFun M y = llrPair 1 M y := by
  simp [llrFun_def, llrPair_def]

@[fun_prop]
theorem measurable_llrFun {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Measurable (llrFun M) := by
  unfold llrFun
  fun_prop

theorem llrPair_ae_eq_llr {n : ℕ} {V M : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) (hM : M.PosDef) :
    llr (altLaw V) (altLaw M) =ᵐ[altLaw V] llrPair V M := by
  rw [altLaw_def, altLaw_def]
  filter_upwards [llr_multivariateGaussian_ae 0 0 hV hM] with y hy
  rw [hy, llrPair_def]
  simp only [sub_zero, map_sub, LinearMap.sub_apply, inner_sub_right]
  ring

theorem llrFun_ae_eq_llr {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    llr (noiseLaw n) (altLaw M) =ᵐ[noiseLaw n] llrFun M := by
  have h := llrPair_ae_eq_llr Matrix.PosDef.one hM
  rw [altLaw_def, ← noiseLaw_def] at h
  refine h.mono fun y hy ↦ ?_
  rw [hy, llrFun_eq_llrPair]

theorem pdfRatio_eq_exp_llrPair {n : ℕ} {V M : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) (hM : M.PosDef) (y : EuclideanSpace ℝ (Fin n)) :
    multivariateGaussianPDFReal 0 V y / multivariateGaussianPDFReal 0 M y =
      Real.exp (llrPair V M y) := by
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def, llrPair_def]
  dsimp only
  simp only [sub_zero]
  have hVdet : 0 < V.det := hV.det_pos
  have hMdet : 0 < M.det := hM.det_pos
  have hc : (2 * Real.pi : ℝ) ^ (-(Fintype.card (Fin n) : ℝ) / 2) ≠ 0 := by positivity
  have hinner : 2⁻¹ * ⟪y, (M⁻¹ - V⁻¹).toEuclideanLin y⟫ =
      -⟪y, V⁻¹.toEuclideanLin y⟫ / 2 - (-⟪y, M⁻¹.toEuclideanLin y⟫ / 2) := by
    simp only [map_sub, LinearMap.sub_apply, inner_sub_right]
    ring
  have hdet : Real.exp (2⁻¹ * Real.log (M.det / V.det)) =
      V.det ^ (-(1 : ℝ) / 2) / M.det ^ (-(1 : ℝ) / 2) := by
    rw [show (2⁻¹ : ℝ) * Real.log (M.det / V.det) = Real.log (M.det / V.det) * (1 / 2 : ℝ) by ring,
      ← Real.rpow_def_of_pos (div_pos hMdet hVdet),
      Real.div_rpow hMdet.le hVdet.le]
    have hVpow : V.det ^ (-(1 : ℝ) / 2) = (V.det ^ (1 / 2 : ℝ))⁻¹ := by
      rw [show (-(1 : ℝ) / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hVdet.le]
    have hMpow : M.det ^ (-(1 : ℝ) / 2) = (M.det ^ (1 / 2 : ℝ))⁻¹ := by
      rw [show (-(1 : ℝ) / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hMdet.le]
    rw [hVpow, hMpow]; field_simp
  rw [mul_add, Real.exp_add, hdet, hinner, Real.exp_sub]
  have hVpow_ne : V.det ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hVdet _).ne'
  have hMpow_ne : M.det ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hMdet _).ne'
  have he1 : Real.exp (-⟪y, V⁻¹.toEuclideanLin y⟫ / 2) ≠ 0 := (Real.exp_pos _).ne'
  have he2 : Real.exp (-⟪y, M⁻¹.toEuclideanLin y⟫ / 2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hc, hVpow_ne, hMpow_ne, he1, he2]

/-- LRT decision region `{y | γ ≤ f_M(y)}` in favor of `H_0` (Eq. (14)). -/
def acceptRegion {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  { y | γ ≤ llrFun M y }

theorem acceptRegion_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    acceptRegion M γ = { y | γ ≤ llrFun M y } := by rfl

theorem measurableSet_acceptRegion {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    MeasurableSet (acceptRegion M γ) :=
  (measurable_llrFun M) measurableSet_Ici

/-- Scalar Gaussian KL kernel `g(x) = ln x + x⁻¹ - 1` (Eq. (19)). -/
def klScalarDiv (x : ℝ) : ℝ := Real.log x + x⁻¹ - 1

theorem klScalarDiv_def (x : ℝ) : klScalarDiv x = Real.log x + x⁻¹ - 1 := by rfl

theorem klScalarDiv_one : klScalarDiv 1 = 0 := by simp [klScalarDiv_def]

theorem klScalarDiv_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ klScalarDiv x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  linarith [klScalarDiv_def x]

theorem klScalarDiv_eq_zero_iff {x : ℝ} (hx : 0 < x) : klScalarDiv x = 0 ↔ x = 1 := by
  constructor
  · intro h
    by_contra hne
    have hxinv_ne : x⁻¹ ≠ 1 := fun hi ↦ hne (inv_eq_one.mp hi)
    have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr hx) hxinv_ne
    rw [Real.log_inv] at hlt
    linarith [klScalarDiv_def x]
  · rintro rfl; exact klScalarDiv_one

/-- Real-valued KL divergence `D(I_n || M_n) = D(P_{I_n} || Q_{M_n})` (Eq. (17)). -/
def klDivOne {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (klDiv (noiseLaw n) (altLaw M)).toReal

theorem klDivOne_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    klDivOne M = (klDiv (noiseLaw n) (altLaw M)).toReal := by rfl

theorem klDivOne_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ klDivOne M :=
  ENNReal.toReal_nonneg

/-- Closed-form KL divergence between `N(0, V)` and `N(0, M)` (Eq. (18)). -/
theorem toReal_klDiv_altLaw_eq {n : ℕ} {V M : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) (hM : M.PosDef) :
    (klDiv (altLaw V) (altLaw M)).toReal =
      2⁻¹ * (Real.log (M.det / V.det) + (V * M⁻¹).trace - (n : ℝ)) := by
  rw [altLaw_def, altLaw_def, toReal_klDiv_multivariateGaussian_same_mean 0 hV hM,
    Matrix.trace_mul_comm V M⁻¹]
  simp only [Fintype.card_fin]
  ring

/-- Closed-form KL divergence `D(I_n || M_n)` (Eq. (18) at `V = I_n`). -/
theorem klDivOne_eq_closed_form {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    klDivOne M = 2⁻¹ * (Real.log M.det + M⁻¹.trace - (n : ℝ)) := by
  rw [klDivOne_def, noiseLaw_def, ← altLaw_def,
    toReal_klDiv_altLaw_eq Matrix.PosDef.one hM]
  simp

private lemma trace_inv_eq_sum_inv_eigenvalues {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    M⁻¹.trace = ∑ i : Fin n, (hM.1.eigenvalues i)⁻¹ := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hM.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem hM.1.eigenvectorUnitary.prop
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hM.1.eigenvectorUnitary.prop
  have hM_eq : M = U * Matrix.diagonal hM.1.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
      hM.1.spectral_theorem
  have hD_inv : Matrix.diagonal hM.1.eigenvalues *
      Matrix.diagonal (fun i ↦ (hM.1.eigenvalues i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [(hM.eigenvalues_pos i).ne']
    · simp [hij]
  have hMinv_eq : M⁻¹ = U * Matrix.diagonal (fun i ↦ (hM.1.eigenvalues i)⁻¹) * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    calc M * (U * Matrix.diagonal (fun i ↦ (hM.1.eigenvalues i)⁻¹) * Uᴴ)
        = (U * Matrix.diagonal hM.1.eigenvalues * Uᴴ) *
            (U * Matrix.diagonal (fun i ↦ (hM.1.eigenvalues i)⁻¹) * Uᴴ) := by
          nth_rw 1 [hM_eq]
      _ = U * Matrix.diagonal hM.1.eigenvalues * (Uᴴ * U) *
            Matrix.diagonal (fun i ↦ (hM.1.eigenvalues i)⁻¹) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal hM.1.eigenvalues *
            Matrix.diagonal (fun i ↦ (hM.1.eigenvalues i)⁻¹)) * Uᴴ := by
          rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD_inv, Matrix.mul_one, hU_mul]
  rw [hMinv_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul', Matrix.one_mul,
    Matrix.trace_diagonal]

/-- Eigenvalue sum formula for `D(I_n || M_n)` (Eq. (19)). -/
theorem klDivOne_eq_sum_eigenvalues {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    klDivOne M = 2⁻¹ * ∑ i : Fin n, klScalarDiv (hM.1.eigenvalues i) := by
  have hdet : M.det = ∏ i : Fin n, hM.1.eigenvalues i := hM.1.det_eq_prod_eigenvalues
  have hlog : Real.log M.det = ∑ i : Fin n, Real.log (hM.1.eigenvalues i) := by
    rw [hdet, Real.log_prod fun i _ ↦ (hM.eigenvalues_pos i).ne']
  rw [klDivOne_eq_closed_form hM, hlog, trace_inv_eq_sum_inv_eigenvalues hM]
  simp only [klScalarDiv_def, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-! ### 3. Minimax classes, Assumptions I--VI, and compatibility functionals -/

/-- Asymptotic minimax rate equivalence for model (1) (Eqs. (9)–(10), Definition 1 at
`main.tex:181-187, 215-225` for a fixed false-alarm level `0 < α < 1`):
`M_n ∈ ℳ_n`, every matrix in `ℳ_n` is positive definite, and
`lim n⁻¹ ln β(α, ℳ_n) = lim n⁻¹ ln β(α, M_n)`. -/
def MinimaxRateClass (α : ℝ) (M : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (ℳ : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  (∀ n, M n ∈ ℳ n) ∧
  (∀ n, ∀ V ∈ ℳ n, V.PosDef) ∧
  ∃ d : ℝ,
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (simpleMissProb α (M n))) atTop (𝓝 d) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (minimaxMissProb α (ℳ n))) atTop (𝓝 d)

theorem minimaxRateClass_def (α : ℝ) (M : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (ℳ : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)) :
    MinimaxRateClass α M ℳ ↔
      (∀ n, M n ∈ ℳ n) ∧
      (∀ n, ∀ V ∈ ℳ n, V.PosDef) ∧
      ∃ d : ℝ,
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (simpleMissProb α (M n))) atTop (𝓝 d) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (minimaxMissProb α (ℳ n))) atTop (𝓝 d) :=
  Iff.rfl

/-- LRT rate preservation (Eq. (16), Definition 2 at `main.tex:308-320` for a fixed false-alarm
level `0 < α < 1`): a sequence of level-`α` decision regions `D_n` satisfies
`lim n⁻¹ ln β(D_n, ℳ_n) = lim n⁻¹ ln β(α, M_n)` (equivalent to `≤` since `M_n ∈ ℳ_n`). -/
def LRTRateClass (α : ℝ) (M : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (ℳ : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ))
    (D : ∀ n, Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ n, MeasurableSet (D n) ∧ falseAlarmProb (D n) ≤ α) ∧
  (∀ n, M n ∈ ℳ n) ∧
  (∀ n, ∀ V ∈ ℳ n, V.PosDef) ∧
  ∃ d : ℝ,
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (simpleMissProb α (M n))) atTop (𝓝 d) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (missProb (D n) (ℳ n))) atTop (𝓝 d)

theorem lrtRateClass_def (α : ℝ) (M : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (ℳ : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ))
    (D : ∀ n, Set (EuclideanSpace ℝ (Fin n))) :
    LRTRateClass α M ℳ D ↔
      (∀ n, MeasurableSet (D n) ∧ falseAlarmProb (D n) ≤ α) ∧
      (∀ n, M n ∈ ℳ n) ∧
      (∀ n, ∀ V ∈ ℳ n, V.PosDef) ∧
      ∃ d : ℝ,
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (simpleMissProb α (M n))) atTop (𝓝 d) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (missProb (D n) (ℳ n))) atTop (𝓝 d) :=
  Iff.rfl

/-- Helper sum `∑ i, |λ_i(M)⁻¹ - 1|^p` when `M.PosDef` (and `0` otherwise). -/
def eigInvSubOnePowerSum (p : ℝ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  by
    classical
    exact if h : M.PosDef then ∑ i : Fin n, |(h.1.eigenvalues i)⁻¹ - 1| ^ p else 0

theorem eigInvSubOnePowerSum_eq {p : ℝ} {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    eigInvSubOnePowerSum p M = ∑ i : Fin n, |(hM.1.eigenvalues i)⁻¹ - 1| ^ p := by
  classical
  simp [eigInvSubOnePowerSum, hM]

/-- Assumption I (Eq. (21) at `main.tex:406-416`): for a family `{M_n(θ)}_{θ ∈ Θ}` of
positive-definite covariance matrix sequences, there exist matrix-dependent positive limits
`L θ > 0` such that `n⁻¹ ∑ (ln λ_i(M_n(θ)) + λ_i(M_n(θ))⁻¹ - 1) = n⁻¹ · 2 D(I_n || M_n(θ))`
converges uniformly in `θ : Θ` to `L θ`. -/
def AssumptionI {Θ : Type*} (M : Θ → ∀ n, Matrix (Fin n) (Fin n) ℝ) (L : Θ → ℝ) : Prop :=
  (∀ θ, 0 < L θ) ∧
  (∀ θ n, (M θ n).PosDef) ∧
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ θ : Θ, |(n : ℝ)⁻¹ * (2 * klDivOne (M θ n)) - L θ| < ε

theorem assumptionI_iff {Θ : Type*} (M : Θ → ∀ n, Matrix (Fin n) (Fin n) ℝ) (L : Θ → ℝ) :
    AssumptionI M L ↔
      (∀ θ, 0 < L θ) ∧
      (∀ θ n, (M θ n).PosDef) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ θ : Θ, ∀ (hM : (M θ n).PosDef),
        |(n : ℝ)⁻¹ * ∑ i : Fin n, klScalarDiv (hM.1.eigenvalues i) - L θ| < ε := by
  constructor
  · rintro ⟨hL, hpos, hunif⟩
    refine ⟨hL, hpos, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hunif ε hε
    refine ⟨N, fun n hn θ hM ↦ ?_⟩
    have hkl : 2 * klDivOne (M θ n) = ∑ i : Fin n, klScalarDiv (hM.1.eigenvalues i) := by
      rw [klDivOne_eq_sum_eigenvalues hM]; ring
    rw [← hkl]
    exact hN n hn θ
  · rintro ⟨hL, hpos, hunif⟩
    refine ⟨hL, hpos, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hunif ε hε
    refine ⟨N, fun n hn θ ↦ ?_⟩
    have hM := hpos θ n
    have hkl : 2 * klDivOne (M θ n) = ∑ i : Fin n, klScalarDiv (hM.1.eigenvalues i) := by
      rw [klDivOne_eq_sum_eigenvalues hM]; ring
    rw [hkl]
    exact hN n hn θ hM

/-- Assumption II (Eq. (22) at `main.tex:418-425`): uniform `(1 + δ)`-moment bound on
`|λ_i(M)⁻¹ - 1|`. -/
def AssumptionII (ℳ : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  ∃ δ > 0, ∃ C ≥ 0, ∃ N : ℕ, ∀ n ≥ N, ∀ M ∈ ℳ n,
    (n : ℝ)⁻¹ * eigInvSubOnePowerSum (1 + δ) M ≤ C

theorem assumptionII_def (ℳ : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)) :
    AssumptionII ℳ ↔
      ∃ δ > 0, ∃ C ≥ 0, ∃ N : ℕ, ∀ n ≥ N, ∀ M ∈ ℳ n,
        (n : ℝ)⁻¹ * eigInvSubOnePowerSum (1 + δ) M ≤ C := Iff.rfl

/-- Assumption III (Eq. (84) at `main.tex:1280-1289`): Model (2) analog of Assumption I on
`I_n + S_n(θ)` with matrix-dependent positive limits `L θ > 0`. -/
def AssumptionIII {Θ : Type*} (S : Θ → ∀ n, Matrix (Fin n) (Fin n) ℝ) (L : Θ → ℝ) : Prop :=
  (∀ θ n, (S θ n).PosDef) ∧
  AssumptionI (fun θ n ↦ 1 + S θ n) L

theorem assumptionIII_def {Θ : Type*} (S : Θ → ∀ n, Matrix (Fin n) (Fin n) ℝ) (L : Θ → ℝ) :
    AssumptionIII S L ↔
      (∀ θ n, (S θ n).PosDef) ∧ AssumptionI (fun θ n ↦ 1 + S θ n) L := Iff.rfl

/-- Assumption IV (Eq. (85) at `main.tex:1291-1299`): Model (2) analog of Assumption II on
`I_n + S_n`. -/
def AssumptionIV (𝒮 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  (∀ n, ∀ S ∈ 𝒮 n, S.PosDef) ∧
  AssumptionII (fun n ↦ { 1 + S | S ∈ 𝒮 n })

theorem assumptionIV_def (𝒮 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)) :
    AssumptionIV 𝒮 ↔
      (∀ n, ∀ S ∈ 𝒮 n, S.PosDef) ∧ AssumptionII (fun n ↦ { 1 + S | S ∈ 𝒮 n }) := Iff.rfl

/-- Assumption V (Eq. (93) at `main.tex:1417-1426`): stationary spectral analog of Assumption I
for a family of power spectral density sequences `{f_n(θ)}_{θ ∈ Θ}` with density-dependent
positive limits `L θ > 0` (omitting the `(2π)⁻¹` normalization of Assumption III). -/
def AssumptionV {Θ : Type*} (f : Θ → ℕ → ℝ → ℝ) (L : Θ → ℝ) : Prop :=
  (∀ θ, 0 < L θ) ∧
  (∀ θ n,
    IntegrableOn (fun ω ↦ klScalarDiv (f θ n ω + 1)) (Set.Icc (-Real.pi) Real.pi) volume) ∧
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ θ : Θ,
    |(∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f θ n ω + 1)) - L θ| < ε

theorem assumptionV_def {Θ : Type*} (f : Θ → ℕ → ℝ → ℝ) (L : Θ → ℝ) :
    AssumptionV f L ↔
      (∀ θ, 0 < L θ) ∧
      (∀ θ n,
        IntegrableOn (fun ω ↦ klScalarDiv (f θ n ω + 1)) (Set.Icc (-Real.pi) Real.pi) volume) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ θ : Θ,
        |(∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f θ n ω + 1)) - L θ| < ε := Iff.rfl

/-- Assumption VI (Eq. (94)): Stationary spectral analog of Assumption II. -/
def AssumptionVI (𝒦 : ℕ → Set (ℝ → ℝ)) : Prop :=
  ∃ δ > (0 : ℝ), ∃ C ≥ 0, ∃ N : ℕ, ∀ n ≥ N, ∀ f ∈ 𝒦 n,
    IntegrableOn (fun ω ↦ |f ω / (f ω + 1)| ^ (1 + δ)) (Set.Icc (-Real.pi) Real.pi) volume ∧
    (∫ ω in Set.Icc (-Real.pi) Real.pi, |f ω / (f ω + 1)| ^ (1 + δ)) ≤ C

theorem assumptionVI_def (𝒦 : ℕ → Set (ℝ → ℝ)) :
    AssumptionVI 𝒦 ↔
      ∃ δ > (0 : ℝ), ∃ C ≥ 0, ∃ N : ℕ, ∀ n ≥ N, ∀ f ∈ 𝒦 n,
        IntegrableOn (fun ω ↦ |f ω / (f ω + 1)| ^ (1 + δ)) (Set.Icc (-Real.pi) Real.pi) volume ∧
        (∫ ω in Set.Icc (-Real.pi) Real.pi, |f ω / (f ω + 1)| ^ (1 + δ)) ≤ C := Iff.rfl

/-- Compatibility functional `f(M_n, V_n)` for model (1) (Eq. (23)). -/
def fFactor {n : ℕ} (M V : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  M.det ^ (1 / 2 : ℝ) / (1 + V * (1 - M⁻¹)).det ^ (1 / 2 : ℝ)

theorem fFactor_def {n : ℕ} (M V : Matrix (Fin n) (Fin n) ℝ) :
    fFactor M V = M.det ^ (1 / 2 : ℝ) / (1 + V * (1 - M⁻¹)).det ^ (1 / 2 : ℝ) := by rfl

/-- Algebraic identity Eq. (24):
`I_n + V_n (I_n - M_n⁻¹) = M_n + (V_n - M_n)(I_n - M_n⁻¹)`. -/
theorem one_add_mul_one_sub_inv_eq {n : ℕ} {M V : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    1 + V * (1 - M⁻¹) = M + (V - M) * (1 - M⁻¹) := by
  have hMinv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  calc 1 + V * (1 - M⁻¹)
      = M + V * (1 - M⁻¹) - (M - 1) := by abel
    _ = M + V * (1 - M⁻¹) - (M * 1 - M * M⁻¹) := by rw [Matrix.mul_one, hMinv]
    _ = M + (V - M) * (1 - M⁻¹) := by rw [← mul_sub, sub_mul]; abel

/-- Matrix identity `I_n + V_n (I_n - M_n⁻¹) = V_n (I_n + V_n⁻¹ - M_n⁻¹)`. -/
theorem one_add_mul_one_sub_inv_eq_mul {n : ℕ} {M V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef) :
    1 + V * (1 - M⁻¹) = V * (1 + V⁻¹ - M⁻¹) := by
  have hVinv : V * V⁻¹ = 1 :=
    Matrix.mul_nonsing_inv V (isUnit_iff_ne_zero.mpr hV.det_pos.ne')
  calc 1 + V * (1 - M⁻¹)
      = V * V⁻¹ + (V * 1 - V * M⁻¹) := by rw [hVinv, mul_sub, Matrix.mul_one]
    _ = V * (1 + V⁻¹ - M⁻¹) := by
        rw [mul_sub, mul_add, Matrix.mul_one]; abel

/-- Positivity of `det(I_n + V_n (I_n - M_n⁻¹))` when `V_n > 0` and
`I_n + V_n⁻¹ - M_n⁻¹ > 0`. -/
theorem det_one_add_mul_one_sub_inv_pos {n : ℕ} {M V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) (hcompat : (1 + V⁻¹ - M⁻¹).PosDef) :
    0 < (1 + V * (1 - M⁻¹)).det := by
  rw [one_add_mul_one_sub_inv_eq_mul hV, Matrix.det_mul]
  exact mul_pos hV.det_pos hcompat.det_pos

/-- Positivity of `fFactor M V` under `M > 0`, `V > 0`, `I_n + V⁻¹ - M⁻¹ > 0`. -/
theorem fFactor_pos {n : ℕ} {M V : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hV : V.PosDef) (hcompat : (1 + V⁻¹ - M⁻¹).PosDef) :
    0 < fFactor M V := by
  rw [fFactor_def]
  exact div_pos (Real.rpow_pos_of_pos hM.det_pos _)
    (Real.rpow_pos_of_pos (det_one_add_mul_one_sub_inv_pos hV hcompat) _)

private lemma inv_diagonal_eq {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j <;> simp [hij, hd, Matrix.one_apply]

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_a : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hf_s : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Real.mul_rpow hf_a hf_s,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.prod_insert ha]

private lemma orthogonalGroup_mul_transpose {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Q * Qᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.mul_star_self_of_mem hQ

private lemma orthogonalGroup_transpose_mul {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Qᵀ * Q = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.star_mul_self_of_mem hQ

private lemma orthogonalGroup_isUnit {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : IsUnit Q := by
  refine (Matrix.isUnit_iff_isUnit_det Q).mpr ?_
  have hdet_sq : Q.det * Q.det = 1 := by
    calc Q.det * Q.det = (Q * Qᵀ).det := by rw [Matrix.det_mul, Matrix.det_transpose]
      _ = 1 := by rw [orthogonalGroup_mul_transpose hQ, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hdet_sq)

/-- Simultaneous diagonalization formula Eq. (27) for `fFactor M V` given an orthogonal
basis diagonalizing both `M` and `V`. -/
theorem fFactor_of_orthogonal_diag {n : ℕ} {M V : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hV : V.PosDef) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) {lam nu : Fin n → ℝ}
    (hQM : Qᵀ * M * Q = Matrix.diagonal lam) (hQV : Qᵀ * V * Q = Matrix.diagonal nu) :
    ((1 + V⁻¹ - M⁻¹).PosDef ↔ ∀ i, 0 < lam i + nu i * (lam i - 1)) ∧
    ((∀ i, 0 < lam i + nu i * (lam i - 1)) →
      fFactor M V = ∏ i : Fin n, lam i / (lam i + nu i * (lam i - 1)) ^ (1 / 2 : ℝ)) := by
  have hQ_mul : Q * Qᵀ = 1 := orthogonalGroup_mul_transpose hQ
  have hQ_mul' : Qᵀ * Q = 1 := orthogonalGroup_transpose_mul hQ
  have hQ_unit : IsUnit Q := orthogonalGroup_isUnit hQ
  have hM_diag_pd : (Matrix.diagonal lam).PosDef := by
    rw [← hQM]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := M) hQ_unit).mpr hM
  have hV_diag_pd : (Matrix.diagonal nu).PosDef := by
    rw [← hQV]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := V) hQ_unit).mpr hV
  have hlam_pos : ∀ i, 0 < lam i := (Matrix.posDef_diagonal_iff).mp hM_diag_pd
  have hnu_pos : ∀ i, 0 < nu i := (Matrix.posDef_diagonal_iff).mp hV_diag_pd
  have hM_eq : M = Q * Matrix.diagonal lam * Qᵀ := by
    calc M = (Q * Qᵀ) * M * (Q * Qᵀ) := by rw [hQ_mul, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᵀ * M * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal lam * Qᵀ := by rw [hQM]
  have hMinv_diag : Qᵀ * M⁻¹ * Q = Matrix.diagonal (fun i ↦ (lam i)⁻¹) := by
    rw [← inv_diagonal_eq lam (fun i ↦ (hlam_pos i).ne'), ← hQM]
    have hQinv : Q⁻¹ = Qᵀ := Matrix.inv_eq_right_inv hQ_mul
    have hQTinv : (Qᵀ)⁻¹ = Q := Matrix.inv_eq_right_inv hQ_mul'
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hQinv, hQTinv]
    simp only [Matrix.mul_assoc]
  have hVinv_diag : Qᵀ * V⁻¹ * Q = Matrix.diagonal (fun i ↦ (nu i)⁻¹) := by
    rw [← inv_diagonal_eq nu (fun i ↦ (hnu_pos i).ne'), ← hQV]
    have hQinv : Q⁻¹ = Qᵀ := Matrix.inv_eq_right_inv hQ_mul
    have hQTinv : (Qᵀ)⁻¹ = Q := Matrix.inv_eq_right_inv hQ_mul'
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hQinv, hQTinv]
    simp only [Matrix.mul_assoc]
  have hconj_compat : Qᵀ * (1 + V⁻¹ - M⁻¹) * Q =
      Matrix.diagonal (fun i ↦ 1 + (nu i)⁻¹ - (lam i)⁻¹) := by
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.mul_one, hQ_mul', hVinv_diag, hMinv_diag]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hpos_iff_inv : (1 + V⁻¹ - M⁻¹).PosDef ↔ ∀ i, 0 < 1 + (nu i)⁻¹ - (lam i)⁻¹ := by
    have h1 := (Matrix.IsUnit.posDef_star_left_conjugate_iff
      (x := 1 + V⁻¹ - M⁻¹) hQ_unit)
    have hstar : star Q * (1 + V⁻¹ - M⁻¹) * Q =
        Matrix.diagonal (fun i ↦ 1 + (nu i)⁻¹ - (lam i)⁻¹) := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using hconj_compat
    rw [hstar, Matrix.posDef_diagonal_iff] at h1
    exact h1.symm
  have hpos_pt (i : Fin n) :
      0 < 1 + (nu i)⁻¹ - (lam i)⁻¹ ↔ 0 < lam i + nu i * (lam i - 1) := by
    have hl := hlam_pos i
    have hn := hnu_pos i
    have hid : 1 + (nu i)⁻¹ - (lam i)⁻¹ = (lam i + nu i * (lam i - 1)) / (lam i * nu i) := by
      field_simp [hl.ne', hn.ne']; ring
    rw [hid, div_pos_iff_of_pos_right (mul_pos hl hn)]
  constructor
  · exact hpos_iff_inv.trans (forall_congr' hpos_pt)
  · intro hall
    have hB_diag : Qᵀ * (1 + V * (1 - M⁻¹)) * Q =
        Matrix.diagonal (fun i ↦ (lam i + nu i * (lam i - 1)) / lam i) := by
      have h1 : Qᵀ * (V * (1 - M⁻¹)) * Q =
          (Qᵀ * V * Q) * (Qᵀ * (1 - M⁻¹) * Q) := by
        calc Qᵀ * (V * (1 - M⁻¹)) * Q
            = Qᵀ * V * (Q * Qᵀ) * (1 - M⁻¹) * Q := by
                rw [hQ_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (Qᵀ * V * Q) * (Qᵀ * (1 - M⁻¹) * Q) := by simp only [Matrix.mul_assoc]
      have h2 : Qᵀ * (1 - M⁻¹) * Q = Matrix.diagonal (fun i ↦ 1 - (lam i)⁻¹) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQ_mul', hMinv_diag]
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hQ_mul', h1, hQV, h2,
        Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
        field_simp [(hlam_pos i).ne']
      · simp [hij]
    have hM_det : M.det = ∏ i : Fin n, lam i := by
      have hQdet_sq : Q.det * Qᵀ.det = 1 := by
        rw [← Matrix.det_mul, hQ_mul, Matrix.det_one]
      calc M.det = Q.det * (Matrix.diagonal lam).det * Qᵀ.det := by
            rw [hM_eq, Matrix.det_mul, Matrix.det_mul]
        _ = (Q.det * Qᵀ.det) * (Matrix.diagonal lam).det := by ring
        _ = ∏ i : Fin n, lam i := by rw [hQdet_sq, one_mul, Matrix.det_diagonal]
    have hB_det : (1 + V * (1 - M⁻¹)).det =
        ∏ i : Fin n, (lam i + nu i * (lam i - 1)) / lam i := by
      have hQdet_sq : Qᵀ.det * Q.det = 1 := by
        rw [← Matrix.det_mul, hQ_mul', Matrix.det_one]
      calc (1 + V * (1 - M⁻¹)).det
          = (Qᵀ.det * Q.det) * (1 + V * (1 - M⁻¹)).det := by rw [hQdet_sq, one_mul]
        _ = (Qᵀ * (1 + V * (1 - M⁻¹)) * Q).det := by
            rw [Matrix.det_mul, Matrix.det_mul]; ring
        _ = ∏ i : Fin n, (lam i + nu i * (lam i - 1)) / lam i := by
            rw [hB_diag, Matrix.det_diagonal]
    rw [fFactor_def, hM_det, hB_det,
      finset_prod_rpow_nonneg _ _ (fun i _ ↦ (hlam_pos i).le),
      finset_prod_rpow_nonneg _ _ (fun i _ ↦ (div_pos (hall i) (hlam_pos i)).le),
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hl := hlam_pos i
    have hni := hall i
    rw [Real.div_rpow hni.le hl.le, div_div_eq_mul_div,
      ← Real.rpow_add hl, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]

/-- Commuting compatibility formula (Eq. (27)): when `M` and `V` commute, there exists
a shared orthogonal eigenbasis with eigenvalues `lam`, `nu` satisfying Eq. (27). -/
theorem exists_fFactor_comm_eq {n : ℕ} {M V : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hV : V.PosDef) (hcomm : Commute M V) :
    ∃ (lam nu : Fin n → ℝ),
      (∀ i, 0 < lam i) ∧ (∀ i, 0 < nu i) ∧
      ((1 + V⁻¹ - M⁻¹).PosDef ↔ ∀ i, 0 < lam i + nu i * (lam i - 1)) ∧
      ((∀ i, 0 < lam i + nu i * (lam i - 1)) →
        fFactor M V = ∏ i : Fin n, lam i / (lam i + nu i * (lam i - 1)) ^ (1 / 2 : ℝ)) := by
  obtain ⟨Q, hQ, lam, nu, hQM, hQV⟩ :=
    (Matrix.exists_mem_orthogonalGroup_diagonal_pair_iff_commute hM.1 hV.1).mpr hcomm
  have hQ_unit : IsUnit Q := orthogonalGroup_isUnit hQ
  have hlam : ∀ i, 0 < lam i := (Matrix.posDef_diagonal_iff).mp
    (by rw [← hQM]; exact (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := M) hQ_unit).mpr hM)
  have hnu : ∀ i, 0 < nu i := (Matrix.posDef_diagonal_iff).mp
    (by rw [← hQV]; exact (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := V) hQ_unit).mpr hV)
  obtain ⟨h1, h2⟩ := fFactor_of_orthogonal_diag hM hV hQ hQM hQV
  exact ⟨lam, nu, hlam, hnu, h1, h2⟩

/-- Compatibility functional `t(S_n, V_n)` for model (2) (Eq. (86)). -/
def tFactor {n : ℕ} (S V : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 + S + (V - S) * S * (1 + S)⁻¹).det / (1 + S).det

theorem tFactor_def {n : ℕ} (S V : Matrix (Fin n) (Fin n) ℝ) :
    tFactor S V = (1 + S + (V - S) * S * (1 + S)⁻¹).det / (1 + S).det := by rfl

theorem one_sub_one_add_inv {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS1 : (1 + S).PosDef) :
    1 - (1 + S)⁻¹ = S * (1 + S)⁻¹ := by
  have hmul : (1 + S) * (1 + S)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 + S) (isUnit_iff_ne_zero.mpr hS1.det_pos.ne')
  calc 1 - (1 + S)⁻¹ = (1 + S) * (1 + S)⁻¹ - (1 + S)⁻¹ := by rw [hmul]
    _ = ((1 + S) - 1) * (1 + S)⁻¹ := by rw [sub_mul, Matrix.one_mul]
    _ = S * (1 + S)⁻¹ := by simp

/-- Relation between `t(S, V)` and `f(I_n + S, I_n + V)`:
`t(S, V) = f(I_n + S, I_n + V)⁻²`. -/
theorem tFactor_eq_fFactor_inv_sq {n : ℕ} {S V : Matrix (Fin n) (Fin n) ℝ}
    (hS1 : (1 + S).PosDef) (hV1 : (1 + V).PosDef)
    (hcompat : (1 + (1 + V)⁻¹ - (1 + S)⁻¹).PosDef) :
    tFactor S V = (fFactor (1 + S) (1 + V))⁻¹ ^ 2 := by
  have hmat : 1 + S + (V - S) * S * (1 + S)⁻¹ = 1 + (1 + V) * (1 - (1 + S)⁻¹) := by
    rw [one_add_mul_one_sub_inv_eq hS1, one_sub_one_add_inv hS1, Matrix.mul_assoc]
    have hsub : (1 + V) - (1 + S) = V - S := by abel
    rw [hsub]
  have hdet_pos : 0 < (1 + (1 + V) * (1 - (1 + S)⁻¹)).det :=
    det_one_add_mul_one_sub_inv_pos hV1 hcompat
  rw [tFactor_def, fFactor_def, hmat, inv_div, div_pow,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul hdet_pos.le,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul hS1.det_pos.le]
  norm_num

/-- Simultaneous diagonalization formula Eq. (89) for `tFactor S V`. -/
theorem tFactor_of_orthogonal_diag {n : ℕ} {S V : Matrix (Fin n) (Fin n) ℝ}
    (hS1 : (1 + S).PosDef) (hV1 : (1 + V).PosDef) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) {mu nu : Fin n → ℝ}
    (hQS : Qᵀ * S * Q = Matrix.diagonal mu) (hQV : Qᵀ * V * Q = Matrix.diagonal nu)
    (hcompat : (1 + (1 + V)⁻¹ - (1 + S)⁻¹).PosDef) :
    tFactor S V = ∏ i : Fin n, (1 + (nu i - mu i) * mu i / (1 + mu i) ^ 2) := by
  have hQ_mul' : Qᵀ * Q = 1 := orthogonalGroup_transpose_mul hQ
  have hQ1 : Qᵀ * 1 * Q = Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ)) := by
    rw [Matrix.mul_one, hQ_mul']; ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have hQM : Qᵀ * (1 + S) * Q = Matrix.diagonal (fun i ↦ 1 + mu i) := by
    rw [Matrix.mul_add, Matrix.add_mul, hQ1, hQS]; ext i j
    by_cases hij : i = j <;> simp [hij]
  have hQVp : Qᵀ * (1 + V) * Q = Matrix.diagonal (fun i ↦ 1 + nu i) := by
    rw [Matrix.mul_add, Matrix.add_mul, hQ1, hQV]; ext i j
    by_cases hij : i = j <;> simp [hij]
  obtain ⟨hpos_iff, hf⟩ := fFactor_of_orthogonal_diag hS1 hV1 hQ hQM hQVp
  have hpos := hpos_iff.mp hcompat
  have hf_eq := hf hpos
  rw [tFactor_eq_fFactor_inv_sq hS1 hV1 hcompat, hf_eq,
    ← Finset.prod_inv_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi := hpos i
  have hQ_unit : IsUnit Q := orthogonalGroup_isUnit hQ
  have hmu1 : 0 < 1 + mu i := ((Matrix.posDef_diagonal_iff).mp (by
    rw [← hQM]; exact (Matrix.IsUnit.posDef_star_left_conjugate_iff
      (x := 1 + S) hQ_unit).mpr hS1)) i
  rw [inv_div, div_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hi.le,
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  field_simp [hmu1.ne']
  ring

/-- Stationary spectral functional `f(S_n, K_n)` (Eq. (96)). -/
def stationaryFFactor (fS fK : ℝ → ℝ) : ℝ :=
  ∫ ω in Set.Icc (-Real.pi) Real.pi,
    Real.log (1 + fS ω * (fK ω - fS ω) / (1 + fS ω) ^ 2)

theorem stationaryFFactor_def (fS fK : ℝ → ℝ) :
    stationaryFFactor fS fK =
      ∫ ω in Set.Icc (-Real.pi) Real.pi,
        Real.log (1 + fS ω * (fK ω - fS ω) / (1 + fS ω) ^ 2) := by rfl

/-! ### 4. Quadratic-form exponential expectations (Eq. (73)--Eq. (77)) -/

/-- Exact Gaussian quadratic-form MGF (Eq. (73)):
if `I_n + A_n > 0` for symmetric `A_n`, then
`E_{I_n}[exp(-(x, A_n x)/2)] = |I_n + A_n|^{-1/2}`. -/
theorem integral_exp_neg_half_inner_noiseLaw {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hpos : (1 + A).PosDef) :
    ∫ y : EuclideanSpace ℝ (Fin n),
        Real.exp (-⟪y, A.toEuclideanLin y⟫ / 2) ∂(noiseLaw n) =
      (1 + A).det ^ (-(1 : ℝ) / 2) := by
  have ht : (1 - (2 * (-2⁻¹ : ℝ)) • (CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ) * A *
      CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ))).PosDef := by
    simpa [CFC.sqrt_one, smul_neg, sub_neg_eq_add] using hpos
  have hmgf := mgf_inner_toEuclideanLin_multivariateGaussian
    (S := (1 : Matrix (Fin n) (Fin n) ℝ)) (Θ := A) (t := -2⁻¹)
    Matrix.PosDef.one.posSemidef hA ht
  have hlhs : ∫ y : EuclideanSpace ℝ (Fin n),
        Real.exp (-⟪y, A.toEuclideanLin y⟫ / 2) ∂(noiseLaw n) =
      mgf (fun y ↦ ⟪y, A.toEuclideanLin y⟫) (multivariateGaussian 0 1) (-2⁻¹) := by
    rw [noiseLaw_def, mgf]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    ring_nf
  have hrhs : (1 - (2 * (-2⁻¹ : ℝ)) • (A * 1)).det ^ (-1 / 2 : ℝ) =
      (1 + A).det ^ (-(1 : ℝ) / 2) := by
    have hmat : 1 - (2 * (-2⁻¹ : ℝ)) • (A * 1) = 1 + A := by
      simp [sub_neg_eq_add]
    rw [hmat]
  rw [hlhs, hmgf, hrhs]

/-- Divergence of quadratic-form exponential expectation (Eq. (74)):
if `I_n + A_n` is not positive definite, `exp(-(x, A_n x)/2)` is not integrable under `P_{I_n}`. -/
theorem not_integrable_exp_neg_half_inner_noiseLaw {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hnot : ¬ (1 + A).PosDef) :
    ¬ Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-⟪y, A.toEuclideanLin y⟫ / 2)) (noiseLaw n) := by
  intro hint
  have hmem : (-2⁻¹ : ℝ) ∈ integrableExpSet (fun y ↦ ⟪y, A.toEuclideanLin y⟫)
      (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    change Integrable (fun y ↦ Real.exp (-2⁻¹ * ⟪y, A.toEuclideanLin y⟫))
      (multivariateGaussian 0 1)
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-2⁻¹ * ⟪y, A.toEuclideanLin y⟫)) =
        fun y ↦ Real.exp (-⟪y, A.toEuclideanLin y⟫ / 2) := by
      ext y; ring_nf
    rw [heq, ← noiseLaw_def]
    exact hint
  rw [mem_integrableExpSet_inner_toEuclideanLin_multivariateGaussian_iff 1 hA (-2⁻¹)] at hmem
  have hpos : (1 + A).PosDef := by
    simpa [CFC.sqrt_one, smul_neg, sub_neg_eq_add] using hmem
  exact hnot hpos

/-- Exact likelihood-ratio expectation identity (Eq. (75)):
when `M, V, I_n + V⁻¹ - M⁻¹` are positive definite, `E_{I_n}[p_V / p_M] = f(M, V)`. -/
theorem integral_pdfRatio_noiseLaw_eq_fFactor {n : ℕ} {M V : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hV : V.PosDef) (hcompat : (1 + V⁻¹ - M⁻¹).PosDef) :
    ∫ y : EuclideanSpace ℝ (Fin n),
        multivariateGaussianPDFReal 0 V y / multivariateGaussianPDFReal 0 M y ∂(noiseLaw n) =
      fFactor M V := by
  have hA : (V⁻¹ - M⁻¹).IsHermitian := hV.inv.1.sub hM.inv.1
  have h1A : (1 + (V⁻¹ - M⁻¹)).PosDef := by simpa [add_sub_assoc] using hcompat
  have hint := integral_exp_neg_half_inner_noiseLaw hA h1A
  have hpt : (fun y : EuclideanSpace ℝ (Fin n) ↦
      multivariateGaussianPDFReal 0 V y / multivariateGaussianPDFReal 0 M y) =
      fun y ↦ (M.det / V.det) ^ (1 / 2 : ℝ) *
        Real.exp (-⟪y, (V⁻¹ - M⁻¹).toEuclideanLin y⟫ / 2) := by
    ext y
    rw [pdfRatio_eq_exp_llrPair hV hM y, llrPair_def, mul_add, Real.exp_add]
    have hlog : Real.exp (2⁻¹ * Real.log (M.det / V.det)) = (M.det / V.det) ^ (1 / 2 : ℝ) := by
      rw [show (2⁻¹ : ℝ) * Real.log (M.det / V.det) =
          Real.log (M.det / V.det) * (1 / 2 : ℝ) by ring,
        ← Real.rpow_def_of_pos (div_pos hM.det_pos hV.det_pos)]
    have hquad : 2⁻¹ * ⟪y, (M⁻¹ - V⁻¹).toEuclideanLin y⟫ =
        -⟪y, (V⁻¹ - M⁻¹).toEuclideanLin y⟫ / 2 := by
      simp only [map_sub, LinearMap.sub_apply, inner_sub_right]
      ring
    rw [hlog, hquad]
  rw [hpt, integral_const_mul, hint]
  have hdet_mul : (1 + V * (1 - M⁻¹)).det = V.det * (1 + (V⁻¹ - M⁻¹)).det := by
    rw [one_add_mul_one_sub_inv_eq_mul hV, Matrix.det_mul, add_sub_assoc]
  rw [fFactor_def, hdet_mul, Real.div_rpow hM.det_pos.le hV.det_pos.le,
    Real.mul_rpow hV.det_pos.le h1A.det_pos.le,
    show (-(1 : ℝ) / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg h1A.det_pos.le]
  field_simp [(Real.rpow_pos_of_pos hV.det_pos _).ne',
    (Real.rpow_pos_of_pos h1A.det_pos _).ne']

/-- Non-integrability of `p_V / p_M` under `P_{I_n}` when `I_n + V⁻¹ - M⁻¹` fails to be
positive definite (Eq. (77)). -/
theorem not_integrable_pdfRatio_noiseLaw_of_not_posDef {n : ℕ} {M V : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hV : V.PosDef) (hnot : ¬ (1 + V⁻¹ - M⁻¹).PosDef) :
    ¬ Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        multivariateGaussianPDFReal 0 V y / multivariateGaussianPDFReal 0 M y) (noiseLaw n) := by
  intro hint
  have hA : (V⁻¹ - M⁻¹).IsHermitian := hV.inv.1.sub hM.inv.1
  have h1A_not : ¬ (1 + (V⁻¹ - M⁻¹)).PosDef := by simpa [add_sub_assoc] using hnot
  have hpt : (fun y : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-⟪y, (V⁻¹ - M⁻¹).toEuclideanLin y⟫ / 2)) =
      fun y ↦ ((M.det / V.det) ^ (1 / 2 : ℝ))⁻¹ *
        (multivariateGaussianPDFReal 0 V y / multivariateGaussianPDFReal 0 M y) := by
    ext y
    rw [pdfRatio_eq_exp_llrPair hV hM y, llrPair_def, mul_add, Real.exp_add]
    have hlog : Real.exp (2⁻¹ * Real.log (M.det / V.det)) = (M.det / V.det) ^ (1 / 2 : ℝ) := by
      rw [show (2⁻¹ : ℝ) * Real.log (M.det / V.det) =
          Real.log (M.det / V.det) * (1 / 2 : ℝ) by ring,
        ← Real.rpow_def_of_pos (div_pos hM.det_pos hV.det_pos)]
    have hquad : 2⁻¹ * ⟪y, (M⁻¹ - V⁻¹).toEuclideanLin y⟫ =
        -⟪y, (V⁻¹ - M⁻¹).toEuclideanLin y⟫ / 2 := by
      simp only [map_sub, LinearMap.sub_apply, inner_sub_right]
      ring
    rw [hlog, hquad,
      inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (div_pos hM.det_pos hV.det_pos) _).ne']
  exact not_integrable_exp_neg_half_inner_noiseLaw hA h1A_not (hpt ▸ hint.const_mul _)

end Papers.arxiv_2104_06355

end
