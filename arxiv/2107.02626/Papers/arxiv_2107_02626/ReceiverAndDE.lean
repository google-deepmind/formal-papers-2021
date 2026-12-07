module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Cunhua Pan,
   Ahmet Elbir, Van Nguyen, Pandelis Kourtessis, Symeon Chatzinotas, "Asymptotic Analysis of
   Max-Min Weighted SINR for IRS-Assisted MISO Systems with Hardware Impairments",
   arXiv:2107.02626 (v1), https://arxiv.org/abs/2107.02626. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.DeterministicEquivalentPillar
public import Papers.arxiv_2107_02626.UplinkSINR

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# HIs-Aware LMMSE Receiver Design, Deterministic Equivalent SINR, and Saturation Analysis

This module formalizes Section IV (Proposition 1, Lemma 2, and Footnote 4) and the Section V
saturation ceiling from Papazafeiropoulos, Pan, Elbir, Nguyen, Kourtessis, and Chatzinotas,
*Asymptotic Analysis of Max-Min Weighted SINR for IRS-Assisted MISO Systems with Hardware
Impairments* (`arXiv:2107.02626v1`). All declarations and proofs—including
`lemma2_deSINR_ae_tendsto` via `PaperLib.ProbabilityTheory.hoydis_tenBrink_debbah_detEquiv_tendsto`
([Hoydis2013, Thm. 1])—use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations & source correspondence

- Section IV, Proposition 1: `totalReceiveMatrix`,
  `optimalLMMSEReceiver`, `sigmaMatrix`, `optimalSINR`, `normalizedLMMSEReceiver`,
  `optimalLMMSEReceiver_eq_smul_sigmaMatrix_mulVec`,
  `proposition1_instantaneousSINR_optimalLMMSEReceiver`,
  `proposition1_instantaneousSINR_le_optimalSINR`, `proposition1_normalizedLMMSEReceiver_optimal`.
- Section IV, Lemma 2 and
  Footnote 4: `sigmaKInvMatrix`, `sigmaKMatrix`, `deResolventInvMatrix`, `deResolventMatrix`,
  `deResolventTrueInvMatrix`, `deResolventTrueMatrix`, `detRxDistortionMatrix`,
  `sigmaKDetRxMatrix`, `deDeltaTrueFixedPoint`, `deDeltaTrueFixedPoint_eq`,
  `lemma2_optimalSINR_eq_sigmaK_ratio`, `footnote4_hadamard_one_entry_le`,
  `footnote4_rxDistortion_ae_tendsto`, `lemma2_deSINR_ae_tendsto`.
- Lemma 2 line 186 formalization notes (`arXiv:2107.02626v1`, `README.md` `## Formalization Notes`
  items 1–2): `literalLine186T`, `errata_lemma2_resolvent_parenthesis_counterexample` (misplaced
  parenthesis), `errata_lemma2_missing_power_factor_counterexample` (missing
  $p_i(1 + \kappa_{\mathrm{UE}})$ factor in $1 + \delta_i$, breaking scaling invariance and
  contradicting `marchenkoPastur`).
- Section V: `deSINR_nonneg`, `deSINR_strictMono_delta`,
  `deSINR_lt_inv_kappaUE`, `deSINR_tendsto_inv_kappaUE`, `deSINR_ideal_hardware_eq`,
  `deSINR_ideal_hardware_unbounded`.
-/

public section

namespace Papers.arxiv_2107_02626

open Matrix Complex BigOperators Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory
  TauCeti.Probability
open scoped ComplexOrder Topology MatrixOrder InnerProductSpace

/-! ## Section 1: LMMSE & Resolvent Core Operators and Positive Definiteness -/

private lemma posSemidef_erase_sum_outerSelf {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    {κUE : ℝ} (hκUE : 0 ≤ κUE) {p : k → ℝ} (hp : ∀ i, 0 ≤ p i) (h : k → m → ℂ) (j : k) :
    (∑ i ∈ Finset.univ.erase j,
      (((p i / (Fintype.card m : ℝ)) * (1 + κUE) : ℝ) : ℂ) • outerSelf (h i)).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ ↦ (outerSelf_posSemidef (h i)).smul
    (RCLike.ofReal_nonneg.mpr (mul_nonneg (div_nonneg (hp i) (Nat.cast_nonneg _)) (by linarith)))

private lemma posSemidef_hadamard_sum {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    {κBS : ℝ} (hκBS : 0 ≤ κBS) {p : k → ℝ} (hp : ∀ i, 0 ≤ p i)
    {R : k → Matrix m m ℂ} (hR : ∀ i, (R i).PosSemidef) :
    (∑ i : k,
      (((p i / (Fintype.card m : ℝ)) * κBS : ℝ) : ℂ) • Matrix.hadamard 1 (R i)).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ ↦ (Matrix.PosSemidef.one.hadamard (hR i)).smul
    (RCLike.ofReal_nonneg.mpr (mul_nonneg (div_nonneg (hp i) (Nat.cast_nonneg _)) hκBS))

section CoreOperators

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]

section ReceiveDefs
variable (κUE κBS σSq : ℝ) (p : k → ℝ) (h : k → m → ℂ)

/-- Total uplink receive covariance matrix in Proposition 1. -/
noncomputable def totalReceiveMatrix : Matrix m m ℂ :=
  (∑ i : k, ((p i / (Fintype.card m : ℝ) : ℝ) : ℂ) • outerSelf (h i)) +
    txDistortionMatrix κUE p h + rxDistortionMatrix κBS p h + (σSq : ℂ) • (1 : Matrix m m ℂ)

/-- Definitional unfolding of `totalReceiveMatrix`. -/
theorem totalReceiveMatrix_def :
    totalReceiveMatrix κUE κBS σSq p h =
      (∑ i : k, ((p i / (Fintype.card m : ℝ) : ℝ) : ℂ) • outerSelf (h i)) +
        txDistortionMatrix κUE p h + rxDistortionMatrix κBS p h + (σSq : ℂ) • 1 := by rfl

/-- HIs-aware LMMSE receive combiner $\mathbf{v}_j^{\star}$. -/
noncomputable def optimalLMMSEReceiver (j : k) : m → ℂ :=
  (totalReceiveMatrix κUE κBS σSq p h)⁻¹ *ᵥ h j

/-- Definitional unfolding of `optimalLMMSEReceiver`. -/
theorem optimalLMMSEReceiver_def (j : k) :
    optimalLMMSEReceiver κUE κBS σSq p h j = (totalReceiveMatrix κUE κBS σSq p h)⁻¹ *ᵥ h j := by
  rfl

end ReceiveDefs

section LeaveOneOutDefs
variable [DecidableEq k] (κUE κBS σSq : ℝ) (p : k → ℝ) (h : k → m → ℂ) (j : k)

/-- Rank-one decomposition $\mathbf{M} = \boldsymbol{\Sigma}^{-1} +
\frac{p_j}{M}\mathbf{h}_j\mathbf{h}_j^{\mathsf{H}}$ around user $j$. -/
theorem totalReceiveMatrix_eq_interferencePlusNoiseMatrix_add :
    totalReceiveMatrix κUE κBS σSq p h = interferencePlusNoiseMatrix κUE κBS σSq p h j +
      ((p j / (Fintype.card m : ℝ) : ℝ) : ℂ) • outerSelf (h j) := by
  rw [totalReceiveMatrix_def, interferencePlusNoiseMatrix_def, ← Finset.add_sum_erase Finset.univ
    (fun i ↦ ((p i / (Fintype.card m : ℝ) : ℝ) : ℂ) • outerSelf (h i)) (Finset.mem_univ j)]; abel

/-- Inverse interference-plus-noise matrix $\boldsymbol{\Sigma}$ for user $j$. -/
noncomputable def sigmaMatrix : Matrix m m ℂ := (interferencePlusNoiseMatrix κUE κBS σSq p h j)⁻¹

/-- Definitional unfolding of `sigmaMatrix`. -/
theorem sigmaMatrix_def :
    sigmaMatrix κUE κBS σSq p h j = (interferencePlusNoiseMatrix κUE κBS σSq p h j)⁻¹ := by rfl

/-- Optimal uplink SINR $\gamma_j = \frac{p_j}{M}\mathbf{h}_j^{\mathsf{H}}\boldsymbol{\Sigma}
\mathbf{h}_j$. -/
noncomputable def optimalSINR : ℝ :=
  (p j / (Fintype.card m : ℝ)) * quadFormReal (sigmaMatrix κUE κBS σSq p h j) (h j)

/-- Definitional unfolding of `optimalSINR`. -/
theorem optimalSINR_def :
    optimalSINR κUE κBS σSq p h j =
      (p j / (Fintype.card m : ℝ)) * quadFormReal (sigmaMatrix κUE κBS σSq p h j) (h j) := by rfl

/-- Leave-one-out inverse resolvent $\boldsymbol{\Sigma}_j^{-1}$ in the proof of Lemma 2. -/
noncomputable def sigmaKInvMatrix : Matrix m m ℂ :=
  (∑ i ∈ Finset.univ.erase j,
      (((p i / (Fintype.card m : ℝ)) * (1 + κUE) : ℝ) : ℂ) • outerSelf (h i)) +
    rxDistortionMatrix κBS p h + (σSq : ℂ) • (1 : Matrix m m ℂ)

/-- Definitional unfolding of `sigmaKInvMatrix`. -/
theorem sigmaKInvMatrix_def :
    sigmaKInvMatrix κUE κBS σSq p h j =
      (∑ i ∈ Finset.univ.erase j,
          (((p i / (Fintype.card m : ℝ)) * (1 + κUE) : ℝ) : ℂ) • outerSelf (h i)) +
        rxDistortionMatrix κBS p h + (σSq : ℂ) • 1 := by rfl

/-- Exact rank-one extraction of user $j$'s own transmit-distortion term:
$\boldsymbol{\Sigma}^{-1} = \boldsymbol{\Sigma}_j^{-1} +
\kappa_{\mathrm{UE}}\frac{p_j}{M}\mathbf{h}_j\mathbf{h}_j^{\mathsf{H}}$. -/
theorem interferencePlusNoiseMatrix_eq_sigmaKInvMatrix_add :
    interferencePlusNoiseMatrix κUE κBS σSq p h j = sigmaKInvMatrix κUE κBS σSq p h j +
      ((κUE * (p j / (Fintype.card m : ℝ)) : ℝ) : ℂ) • outerSelf (h j) := by
  rw [interferencePlusNoiseMatrix_def, sigmaKInvMatrix_def, txDistortionMatrix_def,
    ← Finset.add_sum_erase Finset.univ
      (fun i ↦ ((κUE * (p i / (Fintype.card m : ℝ)) : ℝ) : ℂ) • outerSelf (h i))
      (Finset.mem_univ j)]
  have hcomb : (∑ i ∈ Finset.univ.erase j, ((p i / (Fintype.card m : ℝ) : ℝ) : ℂ) • outerSelf (h i))
      + (∑ i ∈ Finset.univ.erase j,
        ((κUE * (p i / (Fintype.card m : ℝ)) : ℝ) : ℂ) • outerSelf (h i)) =
      ∑ i ∈ Finset.univ.erase j,
        (((p i / (Fintype.card m : ℝ)) * (1 + κUE) : ℝ) : ℂ) • outerSelf (h i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← add_smul]; congr 1; push_cast; ring
  rw [← hcomb]; abel

/-- Leave-one-out resolvent $\boldsymbol{\Sigma}_j = (\boldsymbol{\Sigma}_j^{-1})^{-1}$. -/
noncomputable def sigmaKMatrix : Matrix m m ℂ := (sigmaKInvMatrix κUE κBS σSq p h j)⁻¹

/-- Definitional unfolding of `sigmaKMatrix`. -/
theorem sigmaKMatrix_def :
    sigmaKMatrix κUE κBS σSq p h j = (sigmaKInvMatrix κUE κBS σSq p h j)⁻¹ := by rfl

end LeaveOneOutDefs

section DEResolventDefs
variable [DecidableEq k] (κUE κBS σSq : ℝ) (p δ : k → ℝ) (R : k → Matrix m m ℂ) (j : k)

/-- Paper's inverse DE resolvent $\mathbf{T}^{-1}$ (repaired parentheses, denominator
$1 + \delta_i$, matching Appendix A). -/
noncomputable def deResolventInvMatrix : Matrix m m ℂ :=
  (∑ i ∈ Finset.univ.erase j,
      (((p i * (1 + κUE)) / ((Fintype.card m : ℝ) * (1 + δ i)) : ℝ) : ℂ) • R i) +
    (∑ i : k, (((p i / (Fintype.card m : ℝ)) * κBS : ℝ) : ℂ) • Matrix.hadamard 1 (R i)) +
    (σSq : ℂ) • (1 : Matrix m m ℂ)

/-- Definitional unfolding of `deResolventInvMatrix`. -/
theorem deResolventInvMatrix_def :
    deResolventInvMatrix κUE κBS σSq p δ R j =
      (∑ i ∈ Finset.univ.erase j,
          (((p i * (1 + κUE)) / ((Fintype.card m : ℝ) * (1 + δ i)) : ℝ) : ℂ) • R i) +
        (∑ i : k, (((p i / (Fintype.card m : ℝ)) * κBS : ℝ) : ℂ) • Matrix.hadamard 1 (R i)) +
        (σSq : ℂ) • 1 := by rfl

/-- Paper's DE resolvent $\mathbf{T} = (\mathbf{T}^{-1})^{-1}$ with denominator $1 + \delta_i$. -/
noncomputable def deResolventMatrix : Matrix m m ℂ := (deResolventInvMatrix κUE κBS σSq p δ R j)⁻¹

/-- Definitional unfolding of `deResolventMatrix`. -/
theorem deResolventMatrix_def :
    deResolventMatrix κUE κBS σSq p δ R j = (deResolventInvMatrix κUE κBS σSq p δ R j)⁻¹ := by rfl

/-- Scaling-invariant [Hoydis2013, Thm. 1] inverse DE resolvent $\mathbf{T}_{\mathrm{true}}^{-1}$
with denominator $1 + p_i(1 + \kappa_{\mathrm{UE}})\delta_i$. -/
noncomputable def deResolventTrueInvMatrix : Matrix m m ℂ :=
  (∑ i ∈ Finset.univ.erase j,
      (((p i * (1 + κUE)) /
        ((Fintype.card m : ℝ) * (1 + p i * (1 + κUE) * δ i)) : ℝ) : ℂ) • R i) +
    (∑ i : k, (((p i / (Fintype.card m : ℝ)) * κBS : ℝ) : ℂ) • Matrix.hadamard 1 (R i)) +
    (σSq : ℂ) • (1 : Matrix m m ℂ)

/-- Definitional unfolding of `deResolventTrueInvMatrix`. -/
theorem deResolventTrueInvMatrix_def :
    deResolventTrueInvMatrix κUE κBS σSq p δ R j =
      (∑ i ∈ Finset.univ.erase j,
          (((p i * (1 + κUE)) /
            ((Fintype.card m : ℝ) * (1 + p i * (1 + κUE) * δ i)) : ℝ) : ℂ) • R i) +
        (∑ i : k, (((p i / (Fintype.card m : ℝ)) * κBS : ℝ) : ℂ) • Matrix.hadamard 1 (R i)) +
        (σSq : ℂ) • 1 := by rfl

/-- Scaling-invariant [Hoydis2013, Thm. 1] DE resolvent $\mathbf{T}_{\mathrm{true}}$. -/
noncomputable def deResolventTrueMatrix : Matrix m m ℂ :=
  (deResolventTrueInvMatrix κUE κBS σSq p δ R j)⁻¹

/-- Definitional unfolding of `deResolventTrueMatrix`. -/
theorem deResolventTrueMatrix_def :
    deResolventTrueMatrix κUE κBS σSq p δ R j =
      (deResolventTrueInvMatrix κUE κBS σSq p δ R j)⁻¹ := by rfl

/-- When $p_i(1 + \kappa_{\mathrm{UE}}) = 1$ for all $i \neq j$, `deResolventInvMatrix` and
`deResolventTrueInvMatrix` coincide identically. -/
theorem deResolventInvMatrix_eq_deResolventTrueInvMatrix_of_unit_eff_power
    (hunit : ∀ i, i ≠ j → p i * (1 + κUE) = 1) :
    deResolventInvMatrix κUE κBS σSq p δ R j = deResolventTrueInvMatrix κUE κBS σSq p δ R j := by
  rw [deResolventInvMatrix_def, deResolventTrueInvMatrix_def]; congr 2
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hunit i (Finset.ne_of_mem_erase hi), one_mul]

/-- Exact scaling homogeneity of `deResolventTrueInvMatrix` under
$(p, \sigma^2, \delta) \mapsto (c \cdot p, c \cdot \sigma^2, c^{-1} \cdot \delta)$ ($c \neq 0$). -/
theorem deResolventTrueInvMatrix_scale {c : ℝ} (hc : c ≠ 0) :
    deResolventTrueInvMatrix κUE κBS (c * σSq) (c • p) (c⁻¹ • δ) R j =
      (c : ℂ) • deResolventTrueInvMatrix κUE κBS σSq p δ R j := by
  rw [deResolventTrueInvMatrix_def, deResolventTrueInvMatrix_def, smul_add, smul_add,
    Finset.smul_sum, Finset.smul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    (Finset.sum_congr rfl fun i _ ↦ ?_)) (by rw [smul_smul, Complex.ofReal_mul])
  · rw [smul_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← Complex.ofReal_mul]
    congr 2
    rw [show c * p i * (1 + κUE) * (c⁻¹ * δ i) = (c * c⁻¹) * (p i * (1 + κUE) * δ i) by ring,
      mul_inv_cancel₀ hc, one_mul]; ring
  · rw [smul_smul, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul]; congr 2; ring

/-- Exact inverse scaling of `deResolventTrueMatrix` whenever `deResolventTrueInvMatrix` is
invertible. -/
theorem deResolventTrueMatrix_scale {c : ℝ} (hc : c ≠ 0)
    (hU : IsUnit (deResolventTrueInvMatrix κUE κBS σSq p δ R j)) :
    deResolventTrueMatrix κUE κBS (c * σSq) (c • p) (c⁻¹ • δ) R j =
      (c⁻¹ : ℂ) • deResolventTrueMatrix κUE κBS σSq p δ R j := by
  rw [deResolventTrueMatrix_def, deResolventTrueMatrix_def,
    deResolventTrueInvMatrix_scale κUE κBS σSq p δ R j hc]
  exact Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU),
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc), one_smul])

end DEResolventDefs

section PosDefLemmas

variable {κUE κBS σSq : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
  {p : k → ℝ} (hp : ∀ i, 0 ≤ p i)
include hκUE hκBS hσ hp

/-- The inverse interference-plus-noise matrix $\boldsymbol{\Sigma}$ is positive definite. -/
theorem sigmaMatrix_posDef [DecidableEq k] (h : k → m → ℂ) (j : k) :
    (sigmaMatrix κUE κBS σSq p h j).PosDef := by
  rw [sigmaMatrix_def]; exact (interferencePlusNoiseMatrix_posDef hκUE hκBS hσ hp h j).inv

/-- The total uplink receive covariance matrix is positive definite. -/
theorem totalReceiveMatrix_posDef (h : k → m → ℂ) :
    (totalReceiveMatrix κUE κBS σSq p h).PosDef := by
  rw [totalReceiveMatrix_def]
  exact (Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hσ)).posSemidef_add
    (((Matrix.posSemidef_sum _ fun i _ ↦ (outerSelf_posSemidef (h i)).smul
      (RCLike.ofReal_nonneg.mpr (div_nonneg (hp i) (Nat.cast_nonneg _)))).add
      (txDistortionMatrix_posSemidef hκUE hp h)).add (rxDistortionMatrix_posSemidef hκBS hp h))

/-- The leave-one-out pre-inverse matrix $\boldsymbol{\Sigma}_j^{-1}$ is positive definite. -/
theorem sigmaKInvMatrix_posDef [DecidableEq k] (h : k → m → ℂ) (j : k) :
    (sigmaKInvMatrix κUE κBS σSq p h j).PosDef := by
  rw [sigmaKInvMatrix_def]
  exact (Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hσ)).posSemidef_add
    ((posSemidef_erase_sum_outerSelf hκUE hp h j).add (rxDistortionMatrix_posSemidef hκBS hp h))

/-- The leave-one-out resolvent $\boldsymbol{\Sigma}_j$ is positive definite. -/
theorem sigmaKMatrix_posDef [DecidableEq k] (h : k → m → ℂ) (j : k) :
    (sigmaKMatrix κUE κBS σSq p h j).PosDef := by
  rw [sigmaKMatrix_def]; exact (sigmaKInvMatrix_posDef hκUE hκBS hσ hp h j).inv

/-- The paper's inverse DE resolvent $\mathbf{T}^{-1}$ is positive definite. -/
theorem deResolventInvMatrix_posDef [DecidableEq k] {δ : k → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    {R : k → Matrix m m ℂ} (hR : ∀ i, (R i).PosSemidef) (j : k) :
    (deResolventInvMatrix κUE κBS σSq p δ R j).PosDef := by
  rw [deResolventInvMatrix_def]
  exact (Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hσ)).posSemidef_add
    ((Matrix.posSemidef_sum _ fun i _ ↦ (hR i).smul (RCLike.ofReal_nonneg.mpr
      (div_nonneg (mul_nonneg (hp i) (by linarith))
        (mul_nonneg (Nat.cast_nonneg _) (by linarith [hδ i]))))).add
      (posSemidef_hadamard_sum hκBS hp hR))

/-- The paper's DE resolvent $\mathbf{T}$ is positive definite. -/
theorem deResolventMatrix_posDef [DecidableEq k] {δ : k → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    {R : k → Matrix m m ℂ} (hR : ∀ i, (R i).PosSemidef) (j : k) :
    (deResolventMatrix κUE κBS σSq p δ R j).PosDef := by
  rw [deResolventMatrix_def]; exact (deResolventInvMatrix_posDef hκUE hκBS hσ hp hδ hR j).inv

/-- The scaling-invariant inverse DE resolvent $\mathbf{T}_{\mathrm{true}}^{-1}$ is positive
definite. -/
theorem deResolventTrueInvMatrix_posDef [DecidableEq k] {δ : k → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    {R : k → Matrix m m ℂ} (hR : ∀ i, (R i).PosSemidef) (j : k) :
    (deResolventTrueInvMatrix κUE κBS σSq p δ R j).PosDef := by
  rw [deResolventTrueInvMatrix_def]
  exact (Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hσ)).posSemidef_add
    ((Matrix.posSemidef_sum _ fun i _ ↦ (hR i).smul (RCLike.ofReal_nonneg.mpr
      (by have := mul_nonneg (hp i) (show 0 ≤ 1 + κUE by linarith)
          exact div_nonneg this (mul_nonneg (Nat.cast_nonneg _) (by nlinarith [hδ i]))))).add
      (posSemidef_hadamard_sum hκBS hp hR))

/-- The scaling-invariant DE resolvent $\mathbf{T}_{\mathrm{true}}$ is positive definite. -/
theorem deResolventTrueMatrix_posDef [DecidableEq k] {δ : k → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    {R : k → Matrix m m ℂ} (hR : ∀ i, (R i).PosSemidef) (j : k) :
    (deResolventTrueMatrix κUE κBS σSq p δ R j).PosDef := by
  rw [deResolventTrueMatrix_def]
  exact (deResolventTrueInvMatrix_posDef hκUE hκBS hσ hp hδ hR j).inv

end PosDefLemmas

end CoreOperators

/-- The real part of the trace of a product of two PSD complex matrices is nonnegative. -/
theorem trace_mul_re_nonneg_of_posSemidef {m : Type*} [Fintype m] {A B : Matrix m m ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  classical
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [show (star X * X * B).trace = (X * B * Xᴴ).trace by
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]]
  exact (RCLike.nonneg_iff.mp (hB.mul_mul_conjTranspose_same X).trace_nonneg).1

/-- The real part of the trace of a product of two positive definite complex matrices over a
nonempty index type is strictly positive. -/
theorem trace_mul_re_pos_of_posDef {m : Type*} [Fintype m] [Nonempty m] {A B : Matrix m m ℂ}
    (hA : A.PosDef) (hB : B.PosDef) : 0 < (A * B).trace.re := by
  classical
  obtain ⟨X, hX, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hA.isStrictlyPositive
  rw [show (star X * X * B).trace = (X * B * Xᴴ).trace by
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]]
  exact (RCLike.pos_iff.mp
    (hB.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hX)).trace_pos).1

/-- Nonnegativity of $\delta_j = \frac{1}{M}\mathrm{Re}\,\mathrm{tr}(\mathbf{R}_j\mathbf{T})$. -/
theorem deDeltaParam_nonneg {m k : Type*} [Fintype m] {R : k → Matrix m m ℂ} {T : Matrix m m ℂ}
    (j : k) (hRj : (R j).PosSemidef) (hT : T.PosSemidef) : 0 ≤ deDeltaParam R T j := by
  rw [deDeltaParam_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
    (trace_mul_re_nonneg_of_posSemidef hRj hT)

/-- Strict positivity of $\delta_j$ when $m$ is nonempty and $\mathbf{R}_j, \mathbf{T} \succ 0$. -/
theorem deDeltaParam_pos {m k : Type*} [Fintype m] [Nonempty m] {R : k → Matrix m m ℂ}
    {T : Matrix m m ℂ} (j : k) (hRj : (R j).PosDef) (hT : T.PosDef) : 0 < deDeltaParam R T j := by
  rw [deDeltaParam_def]
  exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (trace_mul_re_pos_of_posDef hRj hT)

/-! ## Section 2: Proposition 1 — Optimal HIs-Aware LMMSE Receiver -/

section Proposition1

/-- Action of a rank-one outer product:
$(\mathbf{u}\mathbf{u}^{\mathsf{H}})\mathbf{w} = (\mathbf{u}^{\mathsf{H}}\mathbf{w})\mathbf{u}$. -/
theorem outerSelf_mulVec {m : Type*} [Fintype m] (u w : m → ℂ) :
    outerSelf u *ᵥ w = (star u ⬝ᵥ w) • u := by
  ext a; simp only [Matrix.mulVec, dotProduct, outerSelf_apply, Pi.smul_apply, smul_eq_mul,
    Pi.star_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- For Hermitian $\mathbf{B}$, $\mathbf{u}^{\mathsf{H}}\mathbf{B}\mathbf{u}$ is purely real. -/
theorem dotProduct_mulVec_eq_ofReal_quadFormReal {m : Type*} [Fintype m] {B : Matrix m m ℂ}
    (hB : B.IsHermitian) (u : m → ℂ) : star u ⬝ᵥ (B *ᵥ u) = (quadFormReal B u : ℂ) := by
  rw [quadFormReal_def]; exact (Complex.conj_eq_iff_re.mp (hB.star_dotProduct_mulVec_comm u u)).symm

private theorem star_mulVec_dotProduct_of_isHermitian {m : Type*} [Fintype m] {B : Matrix m m ℂ}
    (hB : B.IsHermitian) (u w : m → ℂ) : star (B *ᵥ u) ⬝ᵥ w = star u ⬝ᵥ (B *ᵥ w) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hB.eq]

/-- Sherman–Morrison rank-one inverse vector identity. -/
theorem inv_add_smul_outerSelf_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hA : A.PosDef) (hB : B.PosDef) {c : ℝ} (hc : 0 ≤ c) (u : m → ℂ)
    (hAB : B = A + (c : ℂ) • outerSelf u) :
    B⁻¹ *ᵥ u = ((1 / (1 + c * quadFormReal A⁻¹ u) : ℝ) : ℂ) • (A⁻¹ *ᵥ u) := by
  have hAinv := hA.inv
  have hB_mulVec : B *ᵥ (A⁻¹ *ᵥ u) = ((1 + c * quadFormReal A⁻¹ u : ℝ) : ℂ) • u := by
    rw [hAB, Matrix.add_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit), Matrix.one_mulVec,
      Matrix.smul_mulVec, outerSelf_mulVec,
      dotProduct_mulVec_eq_ofReal_quadFormReal hAinv.isHermitian, smul_smul]
    nth_rw 1 [← one_smul ℂ u]; rw [← add_smul]; congr 1; push_cast; ring
  have hdenom_pos : 0 < 1 + c * quadFormReal A⁻¹ u := by
    linarith [mul_nonneg hc (quadFormReal_nonneg_of_posSemidef hAinv.posSemidef u)]
  have happly : A⁻¹ *ᵥ u = ((1 + c * quadFormReal A⁻¹ u : ℝ) : ℂ) • (B⁻¹ *ᵥ u) := by
    rw [← Matrix.one_mulVec (A⁻¹ *ᵥ u),
      ← Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit),
      ← Matrix.mulVec_mulVec, hB_mulVec, Matrix.mulVec_smul]
  rw [happly, smul_smul, show ((1 / (1 + c * quadFormReal A⁻¹ u) : ℝ) : ℂ) *
      ((1 + c * quadFormReal A⁻¹ u : ℝ) : ℂ) = 1 by
    norm_cast; exact one_div_mul_cancel hdenom_pos.ne', one_smul]

/-- Quadratic homogeneity of `quadFormReal` under real scalar multiplication of the vector. -/
theorem quadFormReal_smul_vec_real {m : Type*} [Fintype m] (A : Matrix m m ℂ) (c : ℝ)
    (v : m → ℂ) : quadFormReal A ((c : ℂ) • v) = c ^ 2 * quadFormReal A v := by
  rw [quadFormReal_def, quadFormReal_def, Matrix.mulVec_smul, dotProduct_smul, star_smul,
    smul_dotProduct, Complex.star_def, Complex.conj_ofReal, smul_smul, ← Complex.ofReal_mul,
    ← sq, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Cauchy–Schwarz inequality for positive-definite Hermitian matrices. -/
theorem norm_dotProduct_sq_le_quadFormReal_mul_inv {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosDef) (u v : m → ℂ) :
    ‖star v ⬝ᵥ u‖ ^ 2 ≤ quadFormReal A v * quadFormReal A⁻¹ u := by
  by_cases hu : u = 0
  · subst hu; simp [quadFormReal_def]
  · have hAinv := hA.inv
    set q := quadFormReal A⁻¹ u; have hq_pos : 0 < q := quadFormReal_pos_of_posDef hAinv hu
    set z := star u ⬝ᵥ v; set α : ℂ := z / (q : ℂ); set w : m → ℂ := v - α • (A⁻¹ *ᵥ u)
    have hw_nn : 0 ≤ quadFormReal A w := quadFormReal_nonneg_of_posSemidef hA.posSemidef w
    have hAw : A *ᵥ w = A *ᵥ v - α • u := by
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit), Matrix.one_mulVec]
    have hdot1 : star (A⁻¹ *ᵥ u) ⬝ᵥ (A *ᵥ v) = z := by
      rw [star_mulVec_dotProduct_of_isHermitian hAinv.isHermitian, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit), Matrix.one_mulVec]
    have hdot2 : star (A⁻¹ *ᵥ u) ⬝ᵥ u = (q : ℂ) := by
      rw [star_mulVec_dotProduct_of_isHermitian hAinv.isHermitian,
        dotProduct_mulVec_eq_ofReal_quadFormReal hAinv.isHermitian]
    have hstar_z : star v ⬝ᵥ u = star z := by dsimp only [z]; rw [← star_dotProduct]
    have hzz' : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj']; norm_cast
    have hexpand : star w ⬝ᵥ (A *ᵥ w) = star v ⬝ᵥ (A *ᵥ v) - ((‖z‖ ^ 2 / q : ℝ) : ℂ) := by
      simp only [w, hAw, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, hdot1, hdot2, hstar_z, α, map_div₀, Complex.star_def,
        Complex.conj_ofReal]
      rw [← Complex.star_def, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hq_pos.ne'),
        sub_self, mul_zero, sub_zero, div_mul_eq_mul_div, hzz', Complex.ofReal_div]
    rw [quadFormReal_def, hexpand, Complex.sub_re, Complex.ofReal_re, ← quadFormReal_def] at hw_nn
    rw [hstar_z, norm_star]; exact (div_le_iff₀ hq_pos).mp (sub_nonneg.mp hw_nn)

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]

/-- Unit-norm normalized HIs-aware LMMSE receive combiner
$\mathbf{v}_j^{\star} / \|\mathbf{v}_j^{\star}\|_2$. -/
noncomputable def normalizedLMMSEReceiver (κUE κBS σSq : ℝ) (p : k → ℝ) (h : k → m → ℂ) (j : k) :
    m → ℂ :=
  ((1 / Real.sqrt (∑ a : m, ‖optimalLMMSEReceiver κUE κBS σSq p h j a‖ ^ 2) : ℝ) : ℂ) •
    optimalLMMSEReceiver κUE κBS σSq p h j

/-- Definitional unfolding of `normalizedLMMSEReceiver`. -/
theorem normalizedLMMSEReceiver_def (κUE κBS σSq : ℝ) (p : k → ℝ) (h : k → m → ℂ) (j : k) :
    normalizedLMMSEReceiver κUE κBS σSq p h j =
      ((1 / Real.sqrt (∑ a : m, ‖optimalLMMSEReceiver κUE κBS σSq p h j a‖ ^ 2) : ℝ) : ℂ) •
        optimalLMMSEReceiver κUE κBS σSq p h j := by rfl

variable [DecidableEq k]

/-- Scale invariance of `instantaneousSINR` under nonzero real scaling of $\mathbf{v}$. -/
theorem instantaneousSINR_smul_real (κUE κBS σSq : ℝ) (p : k → ℝ) (h : k → m → ℂ) (j : k)
    (v : m → ℂ) {c : ℝ} (hc : c ≠ 0) :
    instantaneousSINR κUE κBS σSq p h j ((c : ℂ) • v) = instantaneousSINR κUE κBS σSq p h j v := by
  rw [instantaneousSINR_def, instantaneousSINR_def, quadFormReal_smul_vec_real,
    quadFormReal_smul_vec_real, ← mul_assoc, mul_comm (p j / (Fintype.card m : ℝ)) (c ^ 2),
    mul_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

section Prop1Optimality

variable {κUE κBS σSq : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
  {p : k → ℝ} (hp : ∀ i, 0 ≤ p i)
include hκUE hκBS hσ hp

/-- Sherman–Morrison representation $\mathbf{v}_j^{\star} =
\frac{1}{1 + \gamma_j}\boldsymbol{\Sigma}\mathbf{h}_j$. -/
theorem optimalLMMSEReceiver_eq_smul_sigmaMatrix_mulVec (h : k → m → ℂ) (j : k) :
    optimalLMMSEReceiver κUE κBS σSq p h j =
      ((1 / (1 + optimalSINR κUE κBS σSq p h j) : ℝ) : ℂ) •
        (sigmaMatrix κUE κBS σSq p h j *ᵥ h j) := by
  rw [optimalLMMSEReceiver_def, optimalSINR_def, sigmaMatrix_def]
  exact inv_add_smul_outerSelf_mulVec (interferencePlusNoiseMatrix_posDef hκUE hκBS hσ hp h j)
    (totalReceiveMatrix_posDef hκUE hκBS hσ hp h) (div_nonneg (hp j) (Nat.cast_nonneg _)) (h j)
    (totalReceiveMatrix_eq_interferencePlusNoiseMatrix_add κUE κBS σSq p h j)

/-- Nonnegativity of `optimalSINR`. -/
theorem optimalSINR_nonneg (h : k → m → ℂ) (j : k) : 0 ≤ optimalSINR κUE κBS σSq p h j := by
  rw [optimalSINR_def]
  exact mul_nonneg (div_nonneg (hp j) (Nat.cast_nonneg _))
    (quadFormReal_nonneg_of_posSemidef (sigmaMatrix_posDef hκUE hκBS hσ hp h j).posSemidef (h j))

/-- Evaluating `instantaneousSINR` at $\boldsymbol{\Sigma}\mathbf{h}_j$ yields `optimalSINR`. -/
theorem instantaneousSINR_sigmaMatrix_mulVec (h : k → m → ℂ) (j : k) (hhj : h j ≠ 0) :
    instantaneousSINR κUE κBS σSq p h j (sigmaMatrix κUE κBS σSq p h j *ᵥ h j) =
      optimalSINR κUE κBS σSq p h j := by
  rw [instantaneousSINR_def, optimalSINR_def, quadFormReal_outerSelf]
  set S := sigmaMatrix κUE κBS σSq p h j
  have hS_pos : S.PosDef := sigmaMatrix_posDef hκUE hκBS hσ hp h j
  have hdot : star (S *ᵥ h j) ⬝ᵥ h j = (quadFormReal S (h j) : ℂ) := by
    rw [star_mulVec_dotProduct_of_isHermitian hS_pos.isHermitian,
      dotProduct_mulVec_eq_ofReal_quadFormReal hS_pos.isHermitian]
  have hdenom : quadFormReal (interferencePlusNoiseMatrix κUE κBS σSq p h j) (S *ᵥ h j) =
      quadFormReal S (h j) := by
    rw [quadFormReal_def, Matrix.mulVec_mulVec, show interferencePlusNoiseMatrix κUE κBS σSq p h j *
        S = 1 from Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
          (interferencePlusNoiseMatrix_posDef hκUE hκBS hσ hp h j).isUnit),
      Matrix.one_mulVec, hdot, Complex.ofReal_re]
  have hq_pos : 0 < quadFormReal S (h j) := quadFormReal_pos_of_posDef hS_pos hhj
  rw [hdenom, hdot, Complex.norm_of_nonneg hq_pos.le, sq, ← mul_assoc,
    mul_div_cancel_right₀ _ hq_pos.ne']

/-- Proposition 1 attainment: $\mathbf{v}_j^{\star}$ attains `optimalSINR` when
$\mathbf{h}_j \neq \mathbf{0}$. -/
theorem proposition1_instantaneousSINR_optimalLMMSEReceiver (h : k → m → ℂ) (j : k)
    (hhj : h j ≠ 0) :
    instantaneousSINR κUE κBS σSq p h j (optimalLMMSEReceiver κUE κBS σSq p h j) =
      optimalSINR κUE κBS σSq p h j := by
  rw [optimalLMMSEReceiver_eq_smul_sigmaMatrix_mulVec hκUE hκBS hσ hp h j,
    instantaneousSINR_smul_real κUE κBS σSq p h j _
      (one_div_ne_zero (by linarith [optimalSINR_nonneg hκUE hκBS hσ hp h j]))]
  exact instantaneousSINR_sigmaMatrix_mulVec hκUE hκBS hσ hp h j hhj

/-- Proposition 1 generalized Rayleigh quotient optimality: $\gamma_j(\mathbf{v}) \le
\gamma_j^{\star}$ for every combiner $\mathbf{v}$. -/
theorem proposition1_instantaneousSINR_le_optimalSINR (h : k → m → ℂ) (j : k) (v : m → ℂ) :
    instantaneousSINR κUE κBS σSq p h j v ≤ optimalSINR κUE κBS σSq p h j := by
  by_cases hv : v = 0
  · subst hv; rw [show instantaneousSINR κUE κBS σSq p h j 0 = 0 by
      simp [instantaneousSINR_def, quadFormReal_def]]
    exact optimalSINR_nonneg hκUE hκBS hσ hp h j
  · rw [instantaneousSINR_def, optimalSINR_def, sigmaMatrix_def, quadFormReal_outerSelf,
      mul_div_assoc]
    have hA := interferencePlusNoiseMatrix_posDef hκUE hκBS hσ hp h j
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (quadFormReal_pos_of_posDef hA hv)).mpr
        (mul_comm (quadFormReal _ v) _ ▸ norm_dotProduct_sq_le_quadFormReal_mul_inv hA (h j) v))
      (div_nonneg (hp j) (Nat.cast_nonneg _))

/-- When $\mathbf{h}_j \neq \mathbf{0}$, `normalizedLMMSEReceiver` has unit Euclidean norm and
attains `optimalSINR`. -/
theorem proposition1_normalizedLMMSEReceiver_optimal (h : k → m → ℂ) (j : k) (hhj : h j ≠ 0) :
    (∑ a : m, ‖normalizedLMMSEReceiver κUE κBS σSq p h j a‖ ^ 2 = 1) ∧
      instantaneousSINR κUE κBS σSq p h j (normalizedLMMSEReceiver κUE κBS σSq p h j) =
        optimalSINR κUE κBS σSq p h j := by
  set vstar := optimalLMMSEReceiver κUE κBS σSq p h j
  have hvstar_ne : vstar ≠ 0 := fun hzero ↦ by
    have hmul : totalReceiveMatrix κUE κBS σSq p h *ᵥ vstar = h j := by
      dsimp only [vstar]; rw [optimalLMMSEReceiver_def, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
          (totalReceiveMatrix_posDef hκUE hκBS hσ hp h).isUnit), Matrix.one_mulVec]
    rw [hzero, Matrix.mulVec_zero] at hmul; exact hhj hmul.symm
  obtain ⟨a₀, ha₀⟩ : ∃ a : m, vstar a ≠ 0 := Function.ne_iff.mp hvstar_ne
  have hsum_pos : 0 < ∑ a : m, ‖vstar a‖ ^ 2 :=
    Finset.sum_pos' (fun a _ ↦ sq_nonneg ‖vstar a‖)
      ⟨a₀, Finset.mem_univ a₀, sq_pos_of_pos (norm_pos_iff.mpr ha₀)⟩
  have hsqrt_pos : 0 < Real.sqrt (∑ a : m, ‖vstar a‖ ^ 2) := Real.sqrt_pos.mpr hsum_pos
  refine ⟨?_, ?_⟩
  · rw [normalizedLMMSEReceiver_def, Finset.sum_congr rfl fun a _ ↦ by
      rw [Pi.smul_apply, norm_smul, Complex.norm_of_nonneg (one_div_nonneg.mpr hsqrt_pos.le),
        mul_pow, div_pow, one_pow, Real.sq_sqrt hsum_pos.le], ← Finset.mul_sum]
    exact one_div_mul_cancel hsum_pos.ne'
  · rw [normalizedLMMSEReceiver_def,
      instantaneousSINR_smul_real κUE κBS σSq p h j vstar (one_div_ne_zero hsqrt_pos.ne')]
    exact proposition1_instantaneousSINR_optimalLMMSEReceiver hκUE hκBS hσ hp h j hhj

end Prop1Optimality

end Proposition1

/-! ## Section 3: Lemma 2 — Genuine Almost-Sure Deterministic Equivalent SINR -/

section Lemma2FiniteM

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]

/-- Deterministic BS receive-distortion diagonal matrix replacing
$\mathbf{C}_{\delta_{\mathrm{r}}}$ in Footnote 4 and Lemma 2. -/
noncomputable def detRxDistortionMatrix (κBS : ℝ) (p : k → ℝ) (R : k → Matrix m m ℂ) :
    Matrix m m ℂ :=
  ∑ i : k, (((p i / (Fintype.card m : ℝ)) * κBS : ℝ) : ℂ) • Matrix.hadamard 1 (R i)

/-- Definitional unfolding of `detRxDistortionMatrix`. -/
theorem detRxDistortionMatrix_def (κBS : ℝ) (p : k → ℝ) (R : k → Matrix m m ℂ) :
    detRxDistortionMatrix κBS p R =
      ∑ i : k, (((p i / (Fintype.card m : ℝ)) * κBS : ℝ) : ℂ) • Matrix.hadamard 1 (R i) := by rfl

/-- `detRxDistortionMatrix` is positive semidefinite. -/
theorem detRxDistortionMatrix_posSemidef {κBS : ℝ} (hκBS : 0 ≤ κBS) {p : k → ℝ}
    (hp : ∀ i, 0 ≤ p i) {R : k → Matrix m m ℂ} (hR : ∀ i, (R i).PosSemidef) :
    (detRxDistortionMatrix κBS p R).PosSemidef := by
  rw [detRxDistortionMatrix_def]; exact posSemidef_hadamard_sum hκBS hp hR

variable [DecidableEq k]

section TraceApproxDefs
variable (κUE κBS σSq : ℝ) (p : k → ℝ) (h : k → m → ℂ) (R : k → Matrix m m ℂ) (j : k)

/-- Intermediate trace-approximation quantity
$\tilde{\delta}_j = \frac{1}{M}\mathrm{Re}\,\mathrm{tr}(\boldsymbol{\Sigma}_j \mathbf{R}_j)$. -/
noncomputable def traceApproxDelta : ℝ :=
  (1 / (Fintype.card m : ℝ)) * (sigmaKMatrix κUE κBS σSq p h j * R j).trace.re

/-- Definitional unfolding of `traceApproxDelta`. -/
theorem traceApproxDelta_def :
    traceApproxDelta κUE κBS σSq p h R j =
      (1 / (Fintype.card m : ℝ)) * (sigmaKMatrix κUE κBS σSq p h j * R j).trace.re := by rfl

/-- By cyclicity of trace, `traceApproxDelta` equals `deDeltaParam` at $\boldsymbol{\Sigma}_j$. -/
theorem traceApproxDelta_eq_deDeltaParam :
    traceApproxDelta κUE κBS σSq p h R j = deDeltaParam R (sigmaKMatrix κUE κBS σSq p h j) j := by
  rw [traceApproxDelta_def, deDeltaParam_def, Matrix.trace_mul_comm]

/-- Intermediate trace-approximation SINR. -/
noncomputable def traceApproxSINR : ℝ := deSINR κUE p (traceApproxDelta κUE κBS σSq p h R) j

/-- Definitional unfolding of `traceApproxSINR`. -/
theorem traceApproxSINR_def :
    traceApproxSINR κUE κBS σSq p h R j =
      deSINR κUE p (traceApproxDelta κUE κBS σSq p h R) j := by rfl

/-- Leave-one-out pre-inverse matrix with deterministic BS receive distortion
$\overline{\mathbf{C}}_{\delta_{\mathrm{r}}}$, strictly independent of $\mathbf{h}_j$. -/
noncomputable def sigmaKDetRxInvMatrix : Matrix m m ℂ :=
  (∑ i ∈ Finset.univ.erase j,
      (((p i / (Fintype.card m : ℝ)) * (1 + κUE) : ℝ) : ℂ) • outerSelf (h i)) +
    detRxDistortionMatrix κBS p R + (σSq : ℂ) • (1 : Matrix m m ℂ)

/-- Definitional unfolding of `sigmaKDetRxInvMatrix`. -/
theorem sigmaKDetRxInvMatrix_def :
    sigmaKDetRxInvMatrix κUE κBS σSq p h R j =
      (∑ i ∈ Finset.univ.erase j,
          (((p i / (Fintype.card m : ℝ)) * (1 + κUE) : ℝ) : ℂ) • outerSelf (h i)) +
        detRxDistortionMatrix κBS p R + (σSq : ℂ) • 1 := by rfl

/-- Leave-one-out resolvent with deterministic BS receive distortion. -/
noncomputable def sigmaKDetRxMatrix : Matrix m m ℂ := (sigmaKDetRxInvMatrix κUE κBS σSq p h R j)⁻¹

/-- Definitional unfolding of `sigmaKDetRxMatrix`. -/
theorem sigmaKDetRxMatrix_def :
    sigmaKDetRxMatrix κUE κBS σSq p h R j = (sigmaKDetRxInvMatrix κUE κBS σSq p h R j)⁻¹ := by rfl

end TraceApproxDefs

section FiniteMProps
variable {κUE κBS σSq : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
  {p : k → ℝ} (hp : ∀ i, 0 ≤ p i)
include hκUE hκBS hσ hp

/-- Rank-one transmit-distortion extraction identity:
$\boldsymbol{\Sigma}\mathbf{h}_j =
\frac{1}{1 + \kappa_{\mathrm{UE}}\frac{p_j}{M}\mathbf{h}_j^{\mathsf{H}}\boldsymbol{\Sigma}_j
\mathbf{h}_j}\boldsymbol{\Sigma}_j\mathbf{h}_j$. -/
theorem sigmaMatrix_mulVec_self (h : k → m → ℂ) (j : k) :
    sigmaMatrix κUE κBS σSq p h j *ᵥ h j =
      ((1 / (1 + (κUE * (p j / (Fintype.card m : ℝ))) *
          quadFormReal (sigmaKMatrix κUE κBS σSq p h j) (h j)) : ℝ) : ℂ) •
        (sigmaKMatrix κUE κBS σSq p h j *ᵥ h j) := by
  rw [sigmaMatrix_def, sigmaKMatrix_def]
  exact inv_add_smul_outerSelf_mulVec (sigmaKInvMatrix_posDef hκUE hκBS hσ hp h j)
    (interferencePlusNoiseMatrix_posDef hκUE hκBS hσ hp h j)
    (mul_nonneg hκUE (div_nonneg (hp j) (Nat.cast_nonneg _))) (h j)
    (interferencePlusNoiseMatrix_eq_sigmaKInvMatrix_add κUE κBS σSq p h j)

/-- Exact finite-$M$ representation of `optimalSINR` in terms of
$q_j = \frac{1}{M}\mathbf{h}_j^{\mathsf{H}}\boldsymbol{\Sigma}_j\mathbf{h}_j$. -/
theorem lemma2_optimalSINR_eq_sigmaK_ratio (h : k → m → ℂ) (j : k) :
    optimalSINR κUE κBS σSq p h j =
      p j * (((1 / (Fintype.card m : ℝ)) *
          quadFormReal (sigmaKMatrix κUE κBS σSq p h j) (h j)) /
        (1 + κUE * p j * ((1 / (Fintype.card m : ℝ)) *
          quadFormReal (sigmaKMatrix κUE κBS σSq p h j) (h j)))) := by
  rw [optimalSINR_def, quadFormReal_def, sigmaMatrix_mulVec_self hκUE hκBS hσ hp h j,
    dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, ← quadFormReal_def]; ring

/-- `sigmaKDetRxInvMatrix` is positive definite. -/
theorem sigmaKDetRxInvMatrix_posDef (h : k → m → ℂ) {R : k → Matrix m m ℂ}
    (hR : ∀ i, (R i).PosSemidef) (j : k) :
    (sigmaKDetRxInvMatrix κUE κBS σSq p h R j).PosDef := by
  rw [sigmaKDetRxInvMatrix_def]
  exact (Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hσ)).posSemidef_add
    ((posSemidef_erase_sum_outerSelf hκUE hp h j).add (detRxDistortionMatrix_posSemidef hκBS hp hR))

/-- `sigmaKDetRxMatrix` is positive definite. -/
theorem sigmaKDetRxMatrix_posDef (h : k → m → ℂ) {R : k → Matrix m m ℂ}
    (hR : ∀ i, (R i).PosSemidef) (j : k) :
    (sigmaKDetRxMatrix κUE κBS σSq p h R j).PosDef := by
  rw [sigmaKDetRxMatrix_def]; exact (sigmaKDetRxInvMatrix_posDef hκUE hκBS hσ hp h hR j).inv

end FiniteMProps

end Lemma2FiniteM

section TrueDEFixedPoint

variable {M K : ℕ}

/-- Leave-one-out rescaled covariance family $\widetilde{\mathbf{R}}_i$: zero at $i = j$ and
$p_i (1 + \kappa_{\mathrm{UE}}) \mathbf{R}_i$ for $i \neq j$. -/
noncomputable def leaveOneOutRescaledCov (κUE : ℝ) (p : Fin K → ℝ)
    (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (j : Fin K) : Fin K → Matrix (Fin M) (Fin M) ℂ :=
  fun i ↦ if i = j then 0 else ((p i * (1 + κUE) : ℝ) : ℂ) • R i

/-- Definitional unfolding of `leaveOneOutRescaledCov`. -/
theorem leaveOneOutRescaledCov_def (κUE : ℝ) (p : Fin K → ℝ)
    (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (j i : Fin K) :
    leaveOneOutRescaledCov κUE p R j i =
      if i = j then 0 else ((p i * (1 + κUE) : ℝ) : ℂ) • R i := by rfl

private lemma leaveOneOutRescaledCov_posSemidef {κUE : ℝ} (hκUE : 0 ≤ κUE) {p : Fin K → ℝ}
    (hp : ∀ i, 0 ≤ p i) {R : Fin K → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ i, (R i).PosSemidef)
    (j i : Fin K) : (leaveOneOutRescaledCov κUE p R j i).PosSemidef := by
  rw [leaveOneOutRescaledCov_def]
  split_ifs
  · exact Matrix.PosSemidef.zero
  · exact (hR i).smul (RCLike.ofReal_nonneg.mpr (mul_nonneg (hp i) (by linarith)))

/-- Canonical unique scaling-invariant deterministic-equivalent trace parameter vector
$\boldsymbol{\delta}^{\mathrm{true}}$ for target user $j$. -/
noncomputable def deDeltaTrueFixedPoint (κUE κBS σSq : ℝ) (p : Fin K → ℝ)
    (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (j : Fin K) : Fin K → ℝ :=
  let Rtilde := leaveOneOutRescaledCov κUE p R j
  let S := detRxDistortionMatrix κBS p R
  fun i ↦ deDeltaParam R (detEquivResolvent Rtilde S σSq (detEquivFixedPoint Rtilde S σSq)) i

/-- Definitional unfolding of `deDeltaTrueFixedPoint`. -/
theorem deDeltaTrueFixedPoint_def (κUE κBS σSq : ℝ) (p : Fin K → ℝ)
    (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (j i : Fin K) :
    deDeltaTrueFixedPoint κUE κBS σSq p R j i =
      deDeltaParam R (detEquivResolvent (leaveOneOutRescaledCov κUE p R j)
        (detRxDistortionMatrix κBS p R) σSq
        (detEquivFixedPoint (leaveOneOutRescaledCov κUE p R j)
          (detRxDistortionMatrix κBS p R) σSq)) i := by rfl

section FixedPointProps

variable (hM : 1 ≤ M) {κUE κBS σSq : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
  {p : Fin K → ℝ} (hp : ∀ i, 0 ≤ p i) {R : Fin K → Matrix (Fin M) (Fin M) ℂ}
  (hR : ∀ i, (R i).PosSemidef)
include hM hκUE hκBS hσ hp hR

/-- Nonnegativity of `deDeltaTrueFixedPoint`. -/
theorem deDeltaTrueFixedPoint_nonneg (j i : Fin K) :
    0 ≤ deDeltaTrueFixedPoint κUE κBS σSq p R j i := by
  rw [deDeltaTrueFixedPoint_def]
  have hRt := leaveOneOutRescaledCov_posSemidef hκUE hp hR j
  have hS := detRxDistortionMatrix_posSemidef hκBS hp hR
  exact deDeltaParam_nonneg i (hR i)
    (detEquivResolvent_posDef hRt hS hσ (detEquivFixedPoint_nonneg hM hRt hS hσ)).posSemidef

/-- Evaluating `deResolventTrueInvMatrix` at `deDeltaTrueFixedPoint` recovers
`detEquivResolventInv` at `detEquivFixedPoint`. -/
theorem deResolventTrueInvMatrix_deDeltaTrueFixedPoint (j : Fin K) :
    deResolventTrueInvMatrix κUE κBS σSq p (deDeltaTrueFixedPoint κUE κBS σSq p R j) R j =
      detEquivResolventInv (leaveOneOutRescaledCov κUE p R j) (detRxDistortionMatrix κBS p R) σSq
        (detEquivFixedPoint (leaveOneOutRescaledCov κUE p R j)
          (detRxDistortionMatrix κBS p R) σSq) := by
  have hRt := leaveOneOutRescaledCov_posSemidef hκUE hp hR j
  have hS := detRxDistortionMatrix_posSemidef hκBS hp hR
  have he_rel : ∀ i ∈ Finset.univ.erase j,
      p i * (1 + κUE) * deDeltaTrueFixedPoint κUE κBS σSq p R j i =
        detEquivFixedPoint (leaveOneOutRescaledCov κUE p R j)
          (detRxDistortionMatrix κBS p R) σSq i := fun i hi ↦ by
    have hfp := detEquivFixedPoint_eq hM hRt hS hσ i
    rw [detEquivFixedPointMap_def] at hfp
    rw [hfp, show leaveOneOutRescaledCov κUE p R j i = ((p i * (1 + κUE) : ℝ) : ℂ) • R i by
      simp [leaveOneOutRescaledCov_def, Finset.ne_of_mem_erase hi], Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, deDeltaTrueFixedPoint_def,
      deDeltaParam_def, Fintype.card_fin]; ring
  rw [deResolventTrueInvMatrix_def, ← detRxDistortionMatrix_def, detEquivResolventInv_def,
    Finset.smul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [leaveOneOutRescaledCov_def, ↓reduceIte, smul_zero, zero_add]
  congr 2; refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [Finset.ne_of_mem_erase hi, ↓reduceIte]
  rw [← he_rel i hi, smul_smul, smul_smul, Fintype.card_fin, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  congr 2; rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-- Evaluating `deResolventTrueMatrix` at `deDeltaTrueFixedPoint` recovers `detEquivResolvent`. -/
theorem deResolventTrueMatrix_deDeltaTrueFixedPoint (j : Fin K) :
    deResolventTrueMatrix κUE κBS σSq p (deDeltaTrueFixedPoint κUE κBS σSq p R j) R j =
      detEquivResolvent (leaveOneOutRescaledCov κUE p R j) (detRxDistortionMatrix κBS p R) σSq
        (detEquivFixedPoint (leaveOneOutRescaledCov κUE p R j)
          (detRxDistortionMatrix κBS p R) σSq) := by
  rw [deResolventTrueMatrix_def, detEquivResolvent_def,
    deResolventTrueInvMatrix_deDeltaTrueFixedPoint hM hκUE hκBS hσ hp hR j]

/-- Exact repaired Lemma 2 fixed-point equation: `deDeltaTrueFixedPoint` satisfies
$\delta_i = \frac{1}{M}\mathrm{Re}\,\mathrm{tr}(\mathbf{R}_i
\mathbf{T}_{\mathrm{true},j}(\boldsymbol{\delta}))$ for every user $i$ (including $i = j$). -/
theorem deDeltaTrueFixedPoint_eq (j i : Fin K) :
    deDeltaTrueFixedPoint κUE κBS σSq p R j i =
      deDeltaParam R (deResolventTrueMatrix κUE κBS σSq p
        (deDeltaTrueFixedPoint κUE κBS σSq p R j) R j) i := by
  rw [deResolventTrueMatrix_deDeltaTrueFixedPoint hM hκUE hκBS hσ hp hR j,
    deDeltaTrueFixedPoint_def]

end FixedPointProps

end TrueDEFixedPoint

/-- Deterministic diagonal perturbation bound for Footnote 4. -/
theorem footnote4_hadamard_one_entry_le {m : Type*} [Fintype m] [DecidableEq m]
    (hi : m → ℂ) (Ri : Matrix m m ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hdiag : ∀ a : m, ‖outerSelf hi a a - Ri a a‖ ≤ ε) :
    (∀ a b : m, ‖(Matrix.hadamard 1 (outerSelf hi) - Matrix.hadamard 1 Ri) a b‖ ≤ ε) ∧
      (1 / (Fintype.card m : ℝ)) *
        ‖(Matrix.hadamard 1 (outerSelf hi)).trace - (Matrix.hadamard 1 Ri).trace‖ ≤ ε := by
  refine ⟨fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simpa [Matrix.hadamard_apply] using hdiag a
    · simp [Matrix.hadamard_apply, Matrix.one_apply_ne hab, hε], ?_⟩
  by_cases hM : Fintype.card m = 0
  · simp [hM, hε]
  · have hM_pos : (0 : ℝ) < (Fintype.card m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    rw [trace_hadamard_one, trace_hadamard_one, ← Matrix.trace_sub]
    have htr_le : ‖(outerSelf hi - Ri).trace‖ ≤ (Fintype.card m : ℝ) * ε :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ ↦ hdiag a).trans_eq (by simp))
    exact (mul_le_mul_of_nonneg_left htr_le (one_div_nonneg.mpr hM_pos.le)).trans_eq
      (by rw [← mul_assoc, one_div_mul_cancel hM_pos.ne', one_mul])

private lemma rxDistortionMatrix_sub_detRxDistortionMatrix_eq_diagonal {M K : ℕ}
    (κBS : ℝ) (p : Fin K → ℝ) (h : Fin K → Fin M → ℂ)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ i, (R i).PosSemidef) :
    rxDistortionMatrix κBS p h - detRxDistortionMatrix κBS p R =
      Matrix.diagonal fun a : Fin M ↦
        (((1 / (M : ℝ)) * ∑ i : Fin K, (κBS * p i) * (‖h i a‖ ^ 2 - (R i a a).re) : ℝ) : ℂ) := by
  ext a b; rw [Matrix.sub_apply, rxDistortionMatrix_def, detRxDistortionMatrix_def,
    Matrix.sum_apply, Matrix.sum_apply]
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.smul_apply, Matrix.hadamard_apply, Matrix.one_apply_eq, one_mul,
      smul_eq_mul, outerSelf_apply_same, Matrix.diagonal_apply_eq, Fintype.card_fin,
      ← Finset.sum_sub_distrib, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sub,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hRre : R i a a = ((R i a a).re : ℂ) :=
      Complex.ext rfl (by simp [(Complex.nonneg_iff.mp ((hR i).diag_nonneg (i := a))).2])
    rw [hRre]; simp only [Complex.ofReal_re]; push_cast; ring
  · simp [Matrix.smul_apply, Matrix.hadamard_apply, Matrix.one_apply_ne hab,
      Matrix.diagonal_apply_ne _ hab]

private lemma summable_inv_sq_of_strictMono {M : ℕ → ℕ} (hM_pos : ∀ n, 1 ≤ M n)
    (hM_mono : StrictMono M) : Summable (fun n ↦ ((M n : ℝ) ^ 2)⁻¹) := by
  have hle : ∀ n : ℕ, n + 1 ≤ M n := fun n ↦ by
    induction n with
    | zero => exact hM_pos 0
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hM_mono (Nat.lt_succ_self n)))
  have hsum : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    simpa [Function.comp_def] using
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
  refine hsum.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have h2 : (((n + 1 : ℕ) : ℝ) ^ 2) ≤ (M n : ℝ) ^ 2 := by
    gcongr; exact Nat.cast_le.mpr (hle n)
  exact inv_anti₀ h1 h2

/-- Footnote 4 almost-sure concentration of the BS receive-distortion matrix along any sequence
$n \mapsto (M_n, K_n)$ satisfying the Borel–Cantelli condition $\sum_n M_n^{-2} < \infty$:
$\|\mathbf{C}_{\delta_{\mathrm{r}}}^{(n)} -
\overline{\mathbf{C}}_{\delta_{\mathrm{r}}}^{(n)}\| \to 0$ almost surely. -/
theorem footnote4_rxDistortion_ae_tendsto_seq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M K : ℕ → ℕ) (hM_pos : ∀ n, 1 ≤ M n)
    (hM_sum : Summable (fun n ↦ ((M n : ℝ) ^ 2)⁻¹))
    {κBS C_ratio C_p C_R : ℝ} (hκBS : 0 ≤ κBS)
    (hRatio : ∀ n, (K n : ℝ) / (M n : ℝ) ≤ C_ratio)
    (p : ∀ n, Fin (K n) → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_le : ∀ n i, p n i ≤ C_p)
    (R : ∀ n, Fin (K n) → Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (hR_psd : ∀ n i, (R n i).PosSemidef)
    (hR_norm : ∀ n i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R n i)‖ ≤ C_R)
    (h : ∀ n, Fin (K n) → Ω → Fin (M n) → ℂ)
    (hLaw : ∀ n i, HasLaw (h n i) (properComplexGaussianMeasure 0 (R n i)) P)
    (hIndep : ∀ n, iIndepFun (fun i ω ↦ h n i ω) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      (rxDistortionMatrix κBS (p n) (fun i ↦ h n i ω) -
        detRxDistortionMatrix κBS (p n) (R n))‖) atTop (nhds 0) := by
  have hc_le : ∀ n i, |κBS * p n i| ≤ κBS * max C_p 0 := fun n i ↦ by
    rw [abs_of_nonneg (mul_nonneg hκBS (hp_nonneg n i))]
    exact mul_le_mul_of_nonneg_left ((hp_le n i).trans (le_max_left _ _)) hκBS
  filter_upwards [ae_tendsto_opNorm_diagonal_diagSum_properComplexGaussian M K hM_pos hM_sum hRatio
    (fun n i ↦ κBS * p n i) hc_le R hR_psd hR_norm h hLaw hIndep] with ω hω
  exact hω.congr fun n ↦ by
    rw [rxDistortionMatrix_sub_detRxDistortionMatrix_eq_diagonal κBS (p n) _ (hR_psd n)]

/-- Footnote 4 almost-sure concentration along any strictly increasing antenna-count sequence
$M : \mathbb{N} \to \mathbb{N}$ (for instance $M_n = M_0(n+1)$ with fixed $K_n / M_n$ ratio),
discharging the Borel–Cantelli summability condition automatically. -/
theorem footnote4_rxDistortion_ae_tendsto_of_strictMono {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (M K : ℕ → ℕ) (hM_pos : ∀ n, 1 ≤ M n)
    (hM_mono : StrictMono M) {κBS C_ratio C_p C_R : ℝ} (hκBS : 0 ≤ κBS)
    (hRatio : ∀ n, (K n : ℝ) / (M n : ℝ) ≤ C_ratio)
    (p : ∀ n, Fin (K n) → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_le : ∀ n i, p n i ≤ C_p)
    (R : ∀ n, Fin (K n) → Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (hR_psd : ∀ n i, (R n i).PosSemidef)
    (hR_norm : ∀ n i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R n i)‖ ≤ C_R)
    (h : ∀ n, Fin (K n) → Ω → Fin (M n) → ℂ)
    (hLaw : ∀ n i, HasLaw (h n i) (properComplexGaussianMeasure 0 (R n i)) P)
    (hIndep : ∀ n, iIndepFun (fun i ω ↦ h n i ω) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      (rxDistortionMatrix κBS (p n) (fun i ↦ h n i ω) -
        detRxDistortionMatrix κBS (p n) (R n))‖) atTop (nhds 0) :=
  footnote4_rxDistortion_ae_tendsto_seq M K hM_pos (summable_inv_sq_of_strictMono hM_pos hM_mono)
    hκBS hRatio p hp_nonneg hp_le R hR_psd hR_norm h hLaw hIndep

/-- Footnote 4 almost-sure concentration of the BS receive-distortion matrix under standard Lean
axioms as $M \to \infty$ (with bounded user-to-antenna ratio $K(M)/M \le C_{\mathrm{ratio}}$):
$\|\mathbf{C}_{\delta_{\mathrm{r}}}^{(M)} -
\overline{\mathbf{C}}_{\delta_{\mathrm{r}}}^{(M)}\| \xrightarrow[M \to \infty]{\text{a.s.}} 0$,
without any external Borel–Cantelli summability assumption. -/
theorem footnote4_rxDistortion_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (K : ℕ → ℕ)
    {κBS C_ratio C_p C_R : ℝ} (hκBS : 0 ≤ κBS)
    (hRatio : ∀ M, 1 ≤ M → (K M : ℝ) / (M : ℝ) ≤ C_ratio)
    (p : ∀ M, Fin (K M) → ℝ) (hp_nonneg : ∀ M i, 0 ≤ p M i) (hp_le : ∀ M i, p M i ≤ C_p)
    (R : ∀ M, Fin (K M) → Matrix (Fin M) (Fin M) ℂ)
    (hR_psd : ∀ M i, (R M i).PosSemidef)
    (hR_norm : ∀ M i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R M i)‖ ≤ C_R)
    (h : ∀ M, Fin (K M) → Ω → Fin M → ℂ)
    (hLaw : ∀ M i, HasLaw (h M i) (properComplexGaussianMeasure 0 (R M i)) P)
    (hIndep : ∀ M, iIndepFun (fun i ω ↦ h M i ω) P) :
    ∀ᵐ ω ∂P, Tendsto (fun M : ℕ ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      (rxDistortionMatrix κBS (p M) (fun i ↦ h M i ω) -
        detRxDistortionMatrix κBS (p M) (R M))‖) atTop (nhds 0) := by
  have hae := footnote4_rxDistortion_ae_tendsto_of_strictMono (fun n ↦ n + 1)
    (fun n ↦ K (n + 1)) (fun n ↦ by omega) (fun _ _ hlt ↦ Nat.add_lt_add_right hlt 1)
    hκBS (fun n ↦ hRatio (n + 1) (by omega)) (fun n ↦ p (n + 1)) (fun n i ↦ hp_nonneg (n + 1) i)
    (fun n i ↦ hp_le (n + 1) i) (fun n ↦ R (n + 1)) (fun n i ↦ hR_psd (n + 1) i)
    (fun n i ↦ hR_norm (n + 1) i) (fun n ↦ h (n + 1)) (fun n i ↦ hLaw (n + 1) i)
    (fun n ↦ hIndep (n + 1))
  filter_upwards [hae] with ω hω
  exact (tendsto_add_atTop_iff_nat 1).mp hω

/-! ### Auxiliary Measurability, Operator-Norm, and Lipschitz Helpers for Lemma 2 -/

private lemma measurable_matrix_inv {M : ℕ} :
    Measurable (Inv.inv : Matrix (Fin M) (Fin M) ℂ → Matrix (Fin M) (Fin M) ℂ) := by
  rw [show (Inv.inv : Matrix (Fin M) (Fin M) ℂ → Matrix (Fin M) (Fin M) ℂ) =
      fun A ↦ (A.det)⁻¹ • A.adjugate from
    funext fun A ↦ by simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact ((continuous_id.matrix_det.measurable).inv).smul continuous_id.matrix_adjugate.measurable

private noncomputable def sigmaKDetRxFromRest {M K : ℕ} (κUE κBS σSq : ℝ) (p : Fin K → ℝ)
    (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (j : Fin K)
    (hRest : {i : Fin K // i ∈ Finset.univ.erase j} → Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  ((∑ i : {i : Fin K // i ∈ Finset.univ.erase j},
      (((p i.1 / (M : ℝ)) * (1 + κUE) : ℝ) : ℂ) • outerSelf (hRest i)) +
    detRxDistortionMatrix κBS p R + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹

private lemma measurable_sigmaKDetRxFromRest {M K : ℕ} (κUE κBS σSq : ℝ) (p : Fin K → ℝ)
    (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (j : Fin K) :
    Measurable (sigmaKDetRxFromRest κUE κBS σSq p R j) := by
  have hcont : Continuous (fun hRest : {i : Fin K // i ∈ Finset.univ.erase j} → Fin M → ℂ ↦
      ((∑ i : {i : Fin K // i ∈ Finset.univ.erase j},
          (((p i.1 / (M : ℝ)) * (1 + κUE) : ℝ) : ℂ) • outerSelf (hRest i)) +
        detRxDistortionMatrix κBS p R + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) :
        Matrix (Fin M) (Fin M) ℂ)) := by
    refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, outerSelf_apply, smul_eq_mul]
    fun_prop
  exact measurable_matrix_inv.comp hcont.measurable

private lemma sigmaKDetRxFromRest_eq {M K : ℕ} (κUE κBS σSq : ℝ) (p : Fin K → ℝ)
    (h : Fin K → Fin M → ℂ) (R : Fin K → Matrix (Fin M) (Fin M) ℂ) (j : Fin K) :
    sigmaKDetRxFromRest κUE κBS σSq p R j
        (fun i : {i : Fin K // i ∈ Finset.univ.erase j} ↦ h i.1) =
      sigmaKDetRxMatrix κUE κBS σSq p h R j := by
  rw [sigmaKDetRxFromRest, sigmaKDetRxMatrix_def, sigmaKDetRxInvMatrix_def, Fintype.card_fin]
  congr 3; simpa using Finset.sum_coe_sort (Finset.univ.erase j)
    (fun i ↦ (((p i / (M : ℝ)) * (1 + κUE) : ℝ) : ℂ) • outerSelf (h i))

private lemma opNorm_inv_posSemidef_add_smul_one_le {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosSemidef) {σSq : ℝ} (hσ : 0 < σSq) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (A + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹‖ ≤ σSq⁻¹ := by
  set X : Matrix (Fin M) (Fin M) ℂ := A + (σSq : ℂ) • 1
  have hX_pd : X.PosDef := (Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hσ)).posSemidef_add hA
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ.le) fun w ↦ ?_
  set v : EuclideanSpace ℂ (Fin M) := Matrix.toEuclideanCLM (𝕜 := ℂ) X⁻¹ w
  have hXv : Matrix.toEuclideanCLM (𝕜 := ℂ) A v + (σSq : ℂ) • v = w := by
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) X v = w := by
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) X * Matrix.toEuclideanCLM (𝕜 := ℂ) X⁻¹) w = w
      rw [← map_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hX_pd.isUnit),
        map_one]; rfl
    simpa only [X, map_add, map_smul, map_one, add_apply, smul_apply, one_apply_eq_self] using h1
  have hAv_nn : 0 ≤ (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) A v⟫_ℂ).re := by
    rw [show ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) A v⟫_ℂ = star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]]
    exact (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 v.ofLp)).1
  have hsq : σSq * ‖v‖ ^ 2 ≤ ‖v‖ * ‖w‖ := by
    have hinner : (⟪v, w⟫_ℂ).re = (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) A v⟫_ℂ).re +
        σSq * ‖v‖ ^ 2 := by
      rw [← hXv, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
        inner_self_eq_norm_sq_to_K]; simp [sq]
    linarith [(Complex.re_le_norm _).trans (norm_inner_le_norm v w)]
  by_cases hv : ‖v‖ = 0
  · rw [hv]; exact mul_nonneg (inv_nonneg.mpr hσ.le) (norm_nonneg w)
  · exact (le_inv_mul_iff₀ hσ).mpr (by
      have := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv); nlinarith)

private lemma abs_quadFormReal_le_opNorm_mul_quadFormReal_one {M : ℕ}
    (D : Matrix (Fin M) (Fin M) ℂ) (v : Fin M → ℂ) :
    |quadFormReal D v| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) D‖ * quadFormReal 1 v := by
  set u : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 v
  rw [quadFormReal_def, show star v ⬝ᵥ (D *ᵥ v) = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) D u⟫_ℂ by
      simp [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm],
    ← show ‖u‖ ^ 2 = quadFormReal 1 v by rw [quadFormReal_one, PiLp.norm_sq_eq_of_L2]]
  exact ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
    ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans_eq
      (by ring))

private lemma abs_sinr_rational_sub_le {κUE pj x y : ℝ} (hκUE : 0 ≤ κUE) (hpj : 0 ≤ pj)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |pj * (x / (1 + κUE * pj * x)) - pj * (y / (1 + κUE * pj * y))| ≤ pj * |x - y| := by
  have hdx : 1 ≤ 1 + κUE * pj * x := by nlinarith [mul_nonneg hκUE hpj]
  have hdy : 1 ≤ 1 + κUE * pj * y := by nlinarith [mul_nonneg hκUE hpj]
  have hden : 1 ≤ (1 + κUE * pj * x) * (1 + κUE * pj * y) := by nlinarith
  rw [show pj * (x / (1 + κUE * pj * x)) - pj * (y / (1 + κUE * pj * y)) =
      (pj * (x - y)) / ((1 + κUE * pj * x) * (1 + κUE * pj * y)) by
    field_simp [(by linarith : 1 + κUE * pj * x ≠ 0), (by linarith : 1 + κUE * pj * y ≠ 0)]; ring,
    abs_div, abs_mul, abs_of_nonneg hpj,
    abs_of_nonneg (show 0 ≤ (1 + κUE * pj * x) * (1 + κUE * pj * y) by linarith)]
  exact div_le_self (mul_nonneg hpj (abs_nonneg _)) hden

private lemma hasLaw_leaveOneOut_scaled {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M K : ℕ} {κUE : ℝ} (hκUE : 0 ≤ κUE) {p : Fin K → ℝ}
    (hp : ∀ i, 0 ≤ p i) {R : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hR : ∀ i, (R i).PosSemidef) (j i : Fin K) {hi : Ω → Fin M → ℂ}
    (hLaw : HasLaw hi (properComplexGaussianMeasure 0 (R i)) P) :
    HasLaw (fun ω ↦ if i = j then 0
        else ((Real.sqrt (p i * (1 + κUE)) : ℝ) : ℂ) • hi ω)
      (properComplexGaussianMeasure 0 (leaveOneOutRescaledCov κUE p R j i)) P := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, leaveOneOutRescaledCov_def, properComplexGaussianMeasure_zero]
    exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩
  · simp only [hij, ↓reduceIte, leaveOneOutRescaledCov_def]
    set s : ℝ := Real.sqrt (p i * (1 + κUE))
    have hcov : ((s : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * R i *
        ((s : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))ᴴ = ((p i * (1 + κUE) : ℝ) : ℂ) • R i := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one, smul_smul, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg (hp i) (by linarith))]
    rw [show (fun ω ↦ (s : ℂ) • hi ω) =
        fun ω ↦ ((s : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ hi ω + 0 from
      funext fun ω ↦ by simp [Matrix.smul_mulVec]]
    simpa only [Matrix.mulVec_zero, add_zero, hcov] using
      hLaw.affine_properComplexGaussianMeasure (hR i) ((s : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) 0

/-- **Lemma 2 (arbitrary-sequence form)**: Almost-sure deterministic-equivalent convergence of
the optimal LMMSE uplink SINR along any sequence $n \mapsto (M_n, K_n)$ satisfying the
Borel–Cantelli condition $\sum_n M_n^{-2} < \infty$ on independent correlated proper complex
Gaussian channels $\mathbf{h}_{n,i} \sim \mathcal{CN}(\mathbf{0}, \mathbf{R}_{n,i})$:
$\gamma_{j_n}^{(n)} - \bar{\gamma}_{j_n}^{(n)} \xrightarrow[n \to \infty]{\text{a.s.}} 0$, where
$\bar{\gamma}_{j_n}^{(n)}$ uses the unique scaling-invariant fixed point `deDeltaTrueFixedPoint`. -/
theorem lemma2_deSINR_ae_tendsto_seq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M K : ℕ → ℕ) (hM_pos : ∀ n, 1 ≤ M n)
    (hM_sum : Summable (fun n ↦ ((M n : ℝ) ^ 2)⁻¹))
    {κUE κBS σSq C_ratio C_p C_R : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    (hRatio : ∀ n, (K n : ℝ) / (M n : ℝ) ≤ C_ratio)
    (j : ∀ n, Fin (K n)) (p : ∀ n, Fin (K n) → ℝ)
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_le : ∀ n i, p n i ≤ C_p)
    (R : ∀ n, Fin (K n) → Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (hR_psd : ∀ n i, (R n i).PosSemidef)
    (hR_norm : ∀ n i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R n i)‖ ≤ C_R)
    (h : ∀ n, Fin (K n) → Ω → Fin (M n) → ℂ)
    (hLaw : ∀ n i, HasLaw (h n i) (properComplexGaussianMeasure 0 (R n i)) P)
    (hIndep : ∀ n, iIndepFun (fun i ω ↦ h n i ω) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
        optimalSINR κUE κBS σSq (p n) (fun i ↦ h n i ω) (j n) -
          deSINR κUE (p n) (deDeltaTrueFixedPoint κUE κBS σSq (p n) (R n) (j n)) (j n))
      atTop (nhds 0) := by
  let h' : ∀ n, Fin (K n) → Ω → Fin (M n) → ℂ := fun n i ↦ (hLaw n i).aemeasurable.mk (h n i)
  have hh'_meas : ∀ n i, Measurable (h' n i) := fun n i ↦ (hLaw n i).aemeasurable.measurable_mk
  have hh'_ae : ∀ n i, h n i =ᵐ[P] h' n i := fun n i ↦ (hLaw n i).aemeasurable.ae_eq_mk
  have hh'_ae_all : ∀ᵐ ω ∂P, ∀ n, ∀ i : Fin (K n), h n i ω = h' n i ω := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; exact hh'_ae n
  have hLaw' : ∀ n i, HasLaw (h' n i) (properComplexGaussianMeasure 0 (R n i)) P :=
    fun n i ↦ (hLaw n i).congr (hh'_ae n i).symm
  have hIndep' : ∀ n, iIndepFun (fun i ω ↦ h' n i ω) P :=
    fun n ↦ (iIndepFun_congr (fun i ↦ hh'_ae n i)).mp (hIndep n)
  let A : ∀ n, Ω → Matrix (Fin (M n)) (Fin (M n)) ℂ :=
    fun n ω ↦ sigmaKDetRxMatrix κUE κBS σSq (p n) (fun i ↦ h' n i ω) (R n) (j n)
  have hA_eq : ∀ n, A n = (sigmaKDetRxFromRest κUE κBS σSq (p n) (R n) (j n)) ∘
      (fun ω (i : {i : Fin (K n) // i ∈ Finset.univ.erase (j n)}) ↦ h' n i.1 ω) := fun n ↦
    funext fun ω ↦ (sigmaKDetRxFromRest_eq κUE κBS σSq (p n) (fun i ↦ h' n i ω) (R n) (j n)).symm
  have hA_meas : ∀ n, Measurable (A n) := fun n ↦
    hA_eq n ▸ (measurable_sigmaKDetRxFromRest κUE κBS σSq (p n) (R n) (j n)).comp
      (Measurable.of_eval fun i ↦ hh'_meas n i.1)
  have hA_norm : ∀ n ω, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A n ω)‖ ≤ σSq⁻¹ := fun n ω ↦ by
    dsimp only [A]; rw [sigmaKDetRxMatrix_def, sigmaKDetRxInvMatrix_def]
    exact opNorm_inv_posSemidef_add_smul_one_le
      ((posSemidef_erase_sum_outerSelf hκUE (hp_nonneg n) _ (j n)).add
        (detRxDistortionMatrix_posSemidef hκBS (hp_nonneg n) (hR_psd n))) hσ
  have hA_indep : ∀ n, IndepFun (h' n (j n)) (A n) P := fun n ↦ hA_eq n ▸
    ((hIndep' n).indepFun_finset {j n} (Finset.univ.erase (j n))
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)) (hh'_meas n)).comp
      (measurable_pi_apply (⟨j n, Finset.mem_singleton_self (j n)⟩ : {i // i ∈ ({j n} : Finset _)}))
      (measurable_sigmaKDetRxFromRest κUE κBS σSq (p n) (R n) (j n))
  have hae_fn4 := footnote4_rxDistortion_ae_tendsto_seq M K hM_pos hM_sum hκBS hRatio p
    hp_nonneg hp_le R hR_psd hR_norm h' hLaw' hIndep'
  have hae_norm_h := ae_tendsto_quadForm_sub_trace_properComplexGaussian M hM_pos hM_sum
    (fun n ↦ R n (j n)) (fun n ↦ hR_psd n (j n)) (fun n ↦ hR_norm n (j n))
    (fun n _ ↦ (1 : Matrix (Fin (M n)) (Fin (M n)) ℂ)) (fun _ ↦ measurable_const)
    (fun n _ ↦ by
      rw [map_one]; exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp)
    (fun n ↦ h' n (j n)) (fun n ↦ hLaw' n (j n))
    (fun n ↦ indepFun_const_right (h' n (j n)) (1 : Matrix (Fin (M n)) (Fin (M n)) ℂ))
  have hae_trace := ae_tendsto_quadForm_sub_trace_properComplexGaussian M hM_pos hM_sum
    (fun n ↦ R n (j n)) (fun n ↦ hR_psd n (j n)) (fun n ↦ hR_norm n (j n))
    A hA_meas hA_norm (fun n ↦ h' n (j n)) (fun n ↦ hLaw' n (j n)) hA_indep
  let Rtilde : ∀ n, Fin (K n) → Matrix (Fin (M n)) (Fin (M n)) ℂ :=
    fun n ↦ leaveOneOutRescaledCov κUE (p n) (R n) (j n)
  let S : ∀ n, Matrix (Fin (M n)) (Fin (M n)) ℂ := fun n ↦ detRxDistortionMatrix κBS (p n) (R n)
  let htilde : ∀ n, Fin (K n) → Ω → Fin (M n) → ℂ := fun n i ω ↦
    if i = j n then 0 else ((Real.sqrt (p n i * (1 + κUE)) : ℝ) : ℂ) • h' n i ω
  have hRt_norm : ∀ n i,
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Rtilde n i)‖ ≤ max C_p 0 * (1 + κUE) * max C_R 0 := by
    intro n i; dsimp only [Rtilde]; rw [leaveOneOutRescaledCov_def]
    split_ifs
    · rw [map_zero, norm_zero]; positivity
    · rw [map_smul, norm_smul, Complex.norm_of_nonneg (mul_nonneg (hp_nonneg n i) (by linarith))]
      exact mul_le_mul (mul_le_mul_of_nonneg_right ((hp_le n i).trans (le_max_left _ _))
        (by linarith)) ((hR_norm n i).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  have hae_hoydis := hoydis_tenBrink_debbah_detEquiv_tendsto M K hM_pos hM_sum hσ hRatio
    Rtilde (fun n i ↦ leaveOneOutRescaledCov_posSemidef hκUE (hp_nonneg n) (hR_psd n) (j n) i)
    hRt_norm S (fun n ↦ detRxDistortionMatrix_posSemidef hκBS (hp_nonneg n) (hR_psd n))
    (fun n ↦ R n (j n)) (fun n ↦ hR_norm n (j n)) htilde
    (fun n i ↦ hasLaw_leaveOneOut_scaled hκUE (hp_nonneg n) (hR_psd n) (j n) i (hLaw' n i))
    (fun n ↦ (hIndep' n).comp (fun i (v : Fin (M n) → ℂ) ↦
        if i = j n then 0 else ((Real.sqrt (p n i * (1 + κUE)) : ℝ) : ℂ) • v)
      (fun i ↦ by split_ifs <;> fun_prop))
  filter_upwards [hh'_ae_all, hae_fn4, hae_norm_h, hae_trace, hae_hoydis] with
    ω hω_eq hω_fn4 hω_norm hω_tr hω_hoy
  let B : ∀ n, Matrix (Fin (M n)) (Fin (M n)) ℂ :=
    fun n ↦ sigmaKMatrix κUE κBS σSq (p n) (fun i ↦ h' n i ω) (j n)
  let Drx : ∀ n, Matrix (Fin (M n)) (Fin (M n)) ℂ :=
    fun n ↦ rxDistortionMatrix κBS (p n) (fun i ↦ h' n i ω) - detRxDistortionMatrix κBS (p n) (R n)
  let δtrue : ℕ → ℝ := fun n ↦ deDeltaTrueFixedPoint κUE κBS σSq (p n) (R n) (j n) (j n)
  have hterm_res : ∀ n, (((1 / (M n : ℝ) : ℝ) : ℂ) •
        ∑ i : Fin (K n), Matrix.vecMulVec (htilde n i ω) (star (htilde n i ω))) +
        S n + (σSq : ℂ) • 1 =
      sigmaKDetRxInvMatrix κUE κBS σSq (p n) (fun i ↦ h' n i ω) (R n) (j n) := fun n ↦ by
    rw [sigmaKDetRxInvMatrix_def, Fintype.card_fin, Finset.smul_sum,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (j n)),
      show (((1 / (M n : ℝ) : ℝ) : ℂ) •
        Matrix.vecMulVec (htilde n (j n) ω) (star (htilde n (j n) ω))) = 0 by
          ext a b; simp [htilde, Matrix.vecMulVec], zero_add]
    congr 2; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hvec : Matrix.vecMulVec (htilde n i ω) (star (htilde n i ω)) =
        ((p n i * (1 + κUE) : ℝ) : ℂ) • outerSelf (h' n i ω) := by
      ext a b
      simp only [htilde, Finset.ne_of_mem_erase hi, ↓reduceIte, Matrix.vecMulVec_apply,
        Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul', Matrix.smul_apply, outerSelf_apply,
        Complex.star_def, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (p n i * (1 + κUE)) : ℝ) : ℂ) *
          ((Real.sqrt (p n i * (1 + κUE)) : ℝ) : ℂ) = ((p n i * (1 + κUE) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg (hp_nonneg n i) (by linarith))]
      linear_combination (h' n i ω a * (starRingEnd ℂ) (h' n i ω b)) * hsq
    rw [hvec, smul_smul, ← Complex.ofReal_mul]; congr 2; ring
  have hω_hoy_re : Tendsto (fun n ↦
      (1 / (M n : ℝ)) * (A n ω * R n (j n)).trace.re - δtrue n) atTop (nhds 0) :=
    ((Complex.continuous_re.tendsto 0).comp hω_hoy).congr fun n ↦ by
      dsimp only [δtrue]
      simp only [Function.comp_def, Complex.sub_re, Complex.re_ofReal_mul, hterm_res n]
      rw [deDeltaTrueFixedPoint_def, deDeltaParam_def, Fintype.card_fin,
        Matrix.trace_mul_comm (R n (j n))]; rfl
  have hω_pert : Tendsto (fun n ↦ (1 / (M n : ℝ)) * quadFormReal (B n) (h' n (j n) ω) -
      (1 / (M n : ℝ)) * quadFormReal (A n ω) (h' n (j n) ω)) atTop (nhds 0) := by
    have hnorm_ev : ∀ᶠ n in atTop,
        (1 / (M n : ℝ)) * quadFormReal 1 (h' n (j n) ω) ≤ max C_R 0 + 1 := by
      filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hω_norm 1 zero_lt_one)]
        with n hn
      rw [Real.dist_eq, sub_zero] at hn
      have htr_le : (1 / (M n : ℝ)) * (R n (j n)).trace.re ≤ max C_R 0 := by
        open scoped Matrix.Norms.L2Operator in
        have hM_pos' : (0 : ℝ) < M n := Nat.cast_pos.mpr (by have := hM_pos n; omega)
        have h1 : (R n (j n)).trace.re ≤ (M n : ℝ) * ‖R n (j n)‖ :=
          (Complex.re_le_norm _).trans (by
            simpa [Fintype.card_fin] using Matrix.norm_trace_le_card_mul_l2_opNorm (R n (j n)))
        have h2 := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hM_pos'.le)
        rw [show (1 / (M n : ℝ)) * ((M n : ℝ) * ‖R n (j n)‖) = ‖R n (j n)‖ by field_simp] at h2
        exact h2.trans ((Matrix.l2_opNorm_toEuclideanCLM (R n (j n))).symm ▸
          (hR_norm n (j n)).trans (le_max_left _ _))
      have hlt := (abs_lt.mp hn).2; simp only [Matrix.one_mul, ← quadFormReal_def] at hlt; linarith
    have hbound_zero : Tendsto (fun n ↦ ((max C_R 0 + 1) * (σSq⁻¹) ^ 2) *
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Drx n)‖) atTop (nhds 0) := by
      simpa [Drx] using tendsto_const_nhds.mul hω_fn4
    refine squeeze_zero_norm' ?_ hbound_zero
    filter_upwards [hnorm_ev] with n hn
    rw [Real.norm_eq_abs, ← mul_sub, show quadFormReal (B n) (h' n (j n) ω) -
        quadFormReal (A n ω) (h' n (j n) ω) = quadFormReal (B n - A n ω) (h' n (j n) ω) by
        simp [quadFormReal_def, Matrix.sub_mulVec, dotProduct_sub],
      abs_mul, abs_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))]
    have hL1 := posSemidef_erase_sum_outerSelf hκUE (hp_nonneg n) (fun i ↦ h' n i ω) (j n)
    have hres_diff : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (B n - A n ω)‖ ≤
        (σSq⁻¹) ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Drx n)‖ := by
      dsimp only [B, A, Drx]
      rw [sigmaKMatrix_def, sigmaKInvMatrix_def, sigmaKDetRxMatrix_def, sigmaKDetRxInvMatrix_def]
      simpa [add_sub_add_left_eq_sub] using opNorm_resolvent_sub_resolvent_le
        (hL1.add (rxDistortionMatrix_posSemidef hκBS (hp_nonneg n) (fun i ↦ h' n i ω)))
        (hL1.add (detRxDistortionMatrix_posSemidef hκBS (hp_nonneg n) (hR_psd n))) hσ
    exact ((mul_le_mul_of_nonneg_left (abs_quadFormReal_le_opNorm_mul_quadFormReal_one _ _)
      (one_div_nonneg.mpr (Nat.cast_nonneg (M n)))).trans_eq (by ring)).trans
      ((mul_le_mul hn hres_diff (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hω_q : Tendsto (fun n ↦ (1 / (M n : ℝ)) * quadFormReal (B n) (h' n (j n) ω) - δtrue n)
      atTop (nhds 0) := by
    have hsum := (hω_pert.add hω_tr).add hω_hoy_re; simp only [add_zero] at hsum
    exact hsum.congr fun n ↦ by simp only [quadFormReal_def]; ring
  refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_)
    (by simpa using tendsto_const_nhds.mul hω_q.abs :
      Tendsto (fun n ↦ max C_p 0 * |(1 / (M n : ℝ)) *
        quadFormReal (B n) (h' n (j n) ω) - δtrue n|) atTop (nhds 0))
  rw [show (fun i ↦ h n i ω) = (fun i ↦ h' n i ω) from funext fun i ↦ hω_eq n i,
    lemma2_optimalSINR_eq_sigmaK_ratio hκUE hκBS hσ (hp_nonneg n) _ (j n), deSINR_def,
    Fintype.card_fin, Real.norm_eq_abs]
  have hq_nn : 0 ≤ (1 / (M n : ℝ)) * quadFormReal (B n) (h' n (j n) ω) :=
    mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) (quadFormReal_nonneg_of_posSemidef
      (sigmaKMatrix_posDef hκUE hκBS hσ (hp_nonneg n) _ (j n)).posSemidef _)
  have hδ_nn : 0 ≤ δtrue n :=
    deDeltaTrueFixedPoint_nonneg (hM_pos n) hκUE hκBS hσ (hp_nonneg n) (hR_psd n) (j n) (j n)
  exact (abs_sinr_rational_sub_le hκUE (hp_nonneg n (j n)) hq_nn hδ_nn).trans
    (mul_le_mul_of_nonneg_right ((hp_le n (j n)).trans (le_max_left _ _)) (abs_nonneg _))

/-- **Lemma 2 (`StrictMono` sequence form)**: Almost-sure deterministic-equivalent convergence of
the optimal LMMSE uplink SINR along any strictly increasing antenna-count sequence
$M : \mathbb{N} \to \mathbb{N}$ (for instance $M_n = M_0(n+1)$ with fixed $K_n / M_n$ ratio),
discharging the Borel–Cantelli condition $\sum_n M_n^{-2} < \infty$ automatically. -/
theorem lemma2_deSINR_ae_tendsto_of_strictMono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M K : ℕ → ℕ) (hM_pos : ∀ n, 1 ≤ M n) (hM_mono : StrictMono M)
    {κUE κBS σSq C_ratio C_p C_R : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    (hRatio : ∀ n, (K n : ℝ) / (M n : ℝ) ≤ C_ratio)
    (j : ∀ n, Fin (K n)) (p : ∀ n, Fin (K n) → ℝ)
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_le : ∀ n i, p n i ≤ C_p)
    (R : ∀ n, Fin (K n) → Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (hR_psd : ∀ n i, (R n i).PosSemidef)
    (hR_norm : ∀ n i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R n i)‖ ≤ C_R)
    (h : ∀ n, Fin (K n) → Ω → Fin (M n) → ℂ)
    (hLaw : ∀ n i, HasLaw (h n i) (properComplexGaussianMeasure 0 (R n i)) P)
    (hIndep : ∀ n, iIndepFun (fun i ω ↦ h n i ω) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
        optimalSINR κUE κBS σSq (p n) (fun i ↦ h n i ω) (j n) -
          deSINR κUE (p n) (deDeltaTrueFixedPoint κUE κBS σSq (p n) (R n) (j n)) (j n))
      atTop (nhds 0) :=
  lemma2_deSINR_ae_tendsto_seq M K hM_pos (summable_inv_sq_of_strictMono hM_pos hM_mono)
    hκUE hκBS hσ hRatio j p hp_nonneg hp_le R hR_psd hR_norm h hLaw hIndep

/-- **Lemma 2**: Almost-sure deterministic-equivalent convergence of the optimal LMMSE uplink SINR
as $M \to \infty$ (with bounded user-to-antenna ratio $K(M)/M \le C_{\mathrm{ratio}}$) on
independent correlated proper complex Gaussian channels
$\mathbf{h}_{M,i} \sim \mathcal{CN}(\mathbf{0}, \mathbf{R}_{M,i})$:
$\gamma_{j_M}^{(M)} - \bar{\gamma}_{j_M}^{(M)} \xrightarrow[M \to \infty]{\text{a.s.}} 0$, where
$\bar{\gamma}_{j_M}^{(M)}$ uses the unique scaling-invariant fixed point `deDeltaTrueFixedPoint`,
without any external Borel–Cantelli summability assumption. -/
theorem lemma2_deSINR_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (K : ℕ → ℕ)
    {κUE κBS σSq C_ratio C_p C_R : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    (hRatio : ∀ M, 1 ≤ M → (K M : ℝ) / (M : ℝ) ≤ C_ratio)
    (j : ∀ M, 1 ≤ M → Fin (K M)) (p : ∀ M, Fin (K M) → ℝ)
    (hp_nonneg : ∀ M i, 0 ≤ p M i) (hp_le : ∀ M i, p M i ≤ C_p)
    (R : ∀ M, Fin (K M) → Matrix (Fin M) (Fin M) ℂ)
    (hR_psd : ∀ M i, (R M i).PosSemidef)
    (hR_norm : ∀ M i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R M i)‖ ≤ C_R)
    (h : ∀ M, Fin (K M) → Ω → Fin M → ℂ)
    (hLaw : ∀ M i, HasLaw (h M i) (properComplexGaussianMeasure 0 (R M i)) P)
    (hIndep : ∀ M, iIndepFun (fun i ω ↦ h M i ω) P) :
    ∀ᵐ ω ∂P, Tendsto (fun M : ℕ ↦
        if hM : 1 ≤ M then
          optimalSINR κUE κBS σSq (p M) (fun i ↦ h M i ω) (j M hM) -
            deSINR κUE (p M)
              (deDeltaTrueFixedPoint κUE κBS σSq (p M) (R M) (j M hM)) (j M hM)
        else 0)
      atTop (nhds 0) := by
  have hae := lemma2_deSINR_ae_tendsto_of_strictMono (fun n ↦ n + 1) (fun n ↦ K (n + 1))
    (fun n ↦ by omega) (fun _ _ hlt ↦ Nat.add_lt_add_right hlt 1) hκUE hκBS hσ
    (fun n ↦ hRatio (n + 1) (by omega)) (fun n ↦ j (n + 1) (by omega))
    (fun n ↦ p (n + 1)) (fun n i ↦ hp_nonneg (n + 1) i) (fun n i ↦ hp_le (n + 1) i)
    (fun n ↦ R (n + 1)) (fun n i ↦ hR_psd (n + 1) i) (fun n i ↦ hR_norm (n + 1) i)
    (fun n ↦ h (n + 1)) (fun n i ↦ hLaw (n + 1) i) (fun n ↦ hIndep (n + 1))
  filter_upwards [hae] with ω hω
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hω.congr fun n ↦ ?_
  split_ifs with h1
  · rfl
  · omega

/-! ## Section 4: Source Discrepancy Counterexamples for Lemma 2 (Line 186) -/

/-- Literal display expression for $\mathbf{T}$ on line 186 with the opening parenthesis placed
after $\sum_{i \neq j} \frac{p_i}{M}$ rather than before the sum. -/
noncomputable def literalLine186T {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    [DecidableEq k] (κUE κBS σSq : ℝ) (p δ : k → ℝ) (R : k → Matrix m m ℂ) (j : k) :
    Matrix m m ℂ :=
  ∑ i ∈ Finset.univ.erase j, ((p i / (Fintype.card m : ℝ) : ℝ) : ℂ) •
    ((((1 + κUE) / (1 + δ i) : ℝ) : ℂ) • R i +
      (∑ l : k, (((p l / (Fintype.card m : ℝ)) * κBS : ℝ) : ℂ) • Matrix.hadamard 1 (R l)) +
      (σSq : ℂ) • (1 : Matrix m m ℂ))⁻¹

/-- Definitional unfolding of `literalLine186T`. -/
theorem literalLine186T_def {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (κUE κBS σSq : ℝ) (p δ : k → ℝ) (R : k → Matrix m m ℂ) (j : k) :
    literalLine186T κUE κBS σSq p δ R j =
      ∑ i ∈ Finset.univ.erase j, ((p i / (Fintype.card m : ℝ) : ℝ) : ℂ) •
        ((((1 + κUE) / (1 + δ i) : ℝ) : ℂ) • R i +
          (∑ l : k, (((p l / (Fintype.card m : ℝ)) * κBS : ℝ) : ℂ) • Matrix.hadamard 1 (R l)) +
          (σSq : ℂ) • 1)⁻¹ := by rfl

private theorem smul_one_inv {m : Type*} [Fintype m] [DecidableEq m] {c : ℂ} (hc : c ≠ 0) :
    (c • (1 : Matrix m m ℂ))⁻¹ = c⁻¹ • (1 : Matrix m m ℂ) :=
  Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hc, one_smul])

/-- **Source discrepancy 1 counterexample (line 186 parenthesis placement)**: on $M = 2$, $K = 2$
with $\mathbf{R}_i = \mathbf{I}_2$, $p_i = \delta_i = \sigma^2 = 1$, $\kappa_{\mathrm{UE}} =
\kappa_{\mathrm{BS}} = 0$, `literalLine186T` equals $\frac{1}{3}\mathbf{I}_2$ whereas
`deResolventMatrix` equals $\frac{4}{5}\mathbf{I}_2$. -/
theorem errata_lemma2_resolvent_parenthesis_counterexample :
    let R : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let p : Fin 2 → ℝ := fun _ ↦ 1
    let δ : Fin 2 → ℝ := fun _ ↦ 1
    (∀ i : Fin 2, (R i).PosDef ∧ (R i).trace = (Fintype.card (Fin 2) : ℂ)) ∧
      (∀ i : Fin 2, 0 < p i ∧ 0 < δ i) ∧
      literalLine186T 0 0 1 p δ R 0 = ((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      deResolventMatrix 0 0 1 p δ R 0 = ((4 / 5 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      literalLine186T 0 0 1 p δ R 0 ≠ deResolventMatrix 0 0 1 p δ R 0 ∧
      (literalLine186T 0 0 1 p δ R 0)⁻¹ ≠ deResolventInvMatrix 0 0 1 p δ R 0 := by
  intro R p δ
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  have hlit : literalLine186T 0 0 1 p δ R 0 = ((1 / 3 : ℝ) : ℂ) • 1 := by
    rw [literalLine186T_def, herase, Finset.sum_singleton, hcard, show
      ((((1 + (0 : ℝ)) / (1 + δ 1) : ℝ) : ℂ) • R 1 +
        (∑ l : Fin 2, (((p l / 2) * (0 : ℝ) : ℝ) : ℂ) • Matrix.hadamard 1 (R l)) +
        ((1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (3 / 2 : ℂ) • 1 by
      ext a b; simp [R, p, δ]; ring, smul_one_inv (by norm_num), smul_smul]
    congr 1; simp [p]; norm_num
  have hdeInv : deResolventInvMatrix 0 0 1 p δ R 0 = ((5 / 4 : ℝ) : ℂ) • 1 := by
    rw [deResolventInvMatrix_def, herase, Finset.sum_singleton, hcard]
    ext a b; simp [R, p, δ]; ring
  have hde : deResolventMatrix 0 0 1 p δ R 0 = ((4 / 5 : ℝ) : ℂ) • 1 := by
    rw [deResolventMatrix_def, hdeInv, smul_one_inv (by norm_num)]; congr 1; push_cast; norm_num
  refine ⟨fun _ ↦ ⟨Matrix.PosDef.one, by simp [R]⟩, fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩,
    hlit, hde, fun hEq ↦ ?_, fun hEq ↦ ?_⟩
  · have h00 := congr_fun (congr_fun hEq 0) 0; rw [hlit, hde] at h00
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00; norm_num at h00
  · have h00 := congr_fun (congr_fun hEq 0) 0; rw [hlit, smul_one_inv (by norm_num), hdeInv] at h00
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00; norm_num at h00

/-- **Source discrepancy 2 counterexample (missing $p_i(1 + \kappa_{\mathrm{UE}})$ factor
in line 186)**, under standard Lean axioms: (1) on $K = M \ge 1$, $\mathbf{R}_i = \mathbf{I}_M$,
$p_i = 2$, $\kappa_{\mathrm{UE}} = \kappa_{\mathrm{BS}} = 0$, $\sigma^2 = 1$,
$\delta_{\mathrm{true}} = \frac{1}{2} = \frac{1}{2}\mathrm{Re}(m_{\mathrm{MP}(1)}(-\frac{1}{2}))
\neq \sqrt{2} - 1$;
(2) on $M = K = 2$, scaling $(p, \sigma^2, \delta)$ by $(2, 2, \frac{1}{2})$ scales
`deResolventTrueMatrix` by $\frac{1}{2}$ and preserves `deSINR`, whereas `deResolventMatrix` yields
$\frac{3}{8}\mathbf{I}_2 \neq \frac{2}{5}\mathbf{I}_2$. -/
theorem errata_lemma2_missing_power_factor_counterexample {M : ℕ} (hM : 1 ≤ M) :
    let R_MP : Fin M → Matrix (Fin M) (Fin M) ℂ := fun _ ↦ (2 : ℂ) • 1
    let δ_true : ℝ :=
      (1 / (M : ℝ)) * (detEquivResolvent R_MP 0 1 (detEquivFixedPoint R_MP 0 1)).trace.re
    let R2 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let p1 : Fin 2 → ℝ := fun _ ↦ 1
    let δ1 : Fin 2 → ℝ := fun _ ↦ 1
    (δ_true = 1 / 2 ∧
      δ_true = (1 / 2) * (MeasureTheory.resolventTransform (marchenkoPastur 1) (-(1 / 2 : ℂ))).re ∧
      (∀ δ : ℝ, 0 ≤ δ → (δ = 1 / (1 + 2 / (1 + δ)) ↔ δ = Real.sqrt 2 - 1)) ∧
      Real.sqrt 2 - 1 ≠ δ_true) ∧
    (deResolventTrueMatrix 0 0 (2 * 1) ((2 : ℝ) • p1) ((2⁻¹ : ℝ) • δ1) R2 0 =
        ((2⁻¹ : ℝ) : ℂ) • deResolventTrueMatrix 0 0 1 p1 δ1 R2 0 ∧
      deSINR 0 ((2 : ℝ) • p1) ((2⁻¹ : ℝ) • δ1) 0 = deSINR 0 p1 δ1 0 ∧
      deResolventMatrix 0 0 (2 * 1) ((2 : ℝ) • p1) ((2⁻¹ : ℝ) • δ1) R2 0 =
        ((3 / 8 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ((2⁻¹ : ℝ) : ℂ) • deResolventMatrix 0 0 1 p1 δ1 R2 0 =
        ((2 / 5 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      deResolventMatrix 0 0 (2 * 1) ((2 : ℝ) • p1) ((2⁻¹ : ℝ) • δ1) R2 0 ≠
        ((2⁻¹ : ℝ) : ℂ) • deResolventMatrix 0 0 1 p1 δ1 R2 0) := by
  intro R_MP δ_true R2 p1 δ1
  obtain ⟨_, hres_MP, hmp_match⟩ := detEquivFixedPoint_marchenkoPastur_two_eq_one hM
  have hδ_val : δ_true = 1 / 2 := by
    dsimp only [δ_true, R_MP]
    rw [hres_MP, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      Complex.re_ofReal_mul, Complex.natCast_re]; field_simp
  have hpaper_sol : ∀ δ : ℝ, 0 ≤ δ → (δ = 1 / (1 + 2 / (1 + δ)) ↔ δ = Real.sqrt 2 - 1) := by
    intro δ hδ; have h1 : 0 < 1 + δ := by linarith
    have h2 : 0 < 1 + 2 / (1 + δ) := by positivity
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have hsq : (δ + 1) ^ 2 = 2 := by
        have hmul : δ * (1 + 2 / (1 + δ)) = 1 := by nth_rw 1 [heq]; exact one_div_mul_cancel h2.ne'
        field_simp [h1.ne'] at hmul; linarith
      have := Real.sqrt_sq (show 0 ≤ δ + 1 by linarith); rw [hsq] at this; linarith
    · subst heq; have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      field_simp [hpos2.ne']; nlinarith
  have hsqrt_ne : Real.sqrt 2 - 1 ≠ 1 / 2 := fun hEq ↦ by
    have h2 : Real.sqrt 2 ^ 2 = (3 / 2 : ℝ) ^ 2 := by rw [show Real.sqrt 2 = 3 / 2 by linarith]
    rw [Real.sq_sqrt (by norm_num)] at h2; norm_num at h2
  have htrue_scale := deResolventTrueMatrix_scale 0 0 1 p1 δ1 R2 0 (by norm_num : (2 : ℝ) ≠ 0)
    (deResolventTrueInvMatrix_posDef le_rfl le_rfl zero_lt_one (fun _ ↦ zero_le_one)
      (fun _ ↦ zero_le_one) (fun _ ↦ Matrix.PosSemidef.one) 0).isUnit
  have hpaper_scaled : deResolventMatrix 0 0 (2 * 1) ((2 : ℝ) • p1) ((2⁻¹ : ℝ) • δ1) R2 0 =
      ((3 / 8 : ℝ) : ℂ) • 1 := by
    have hinv : deResolventInvMatrix 0 0 (2 * 1) ((2 : ℝ) • p1) ((2⁻¹ : ℝ) • δ1) R2 0 =
        ((8 / 3 : ℝ) : ℂ) • 1 := by
      rw [deResolventInvMatrix_def, show (Finset.univ.erase (0 : Fin 2)) = {1} by decide,
        Finset.sum_singleton, show (Fintype.card (Fin 2) : ℝ) = 2 by norm_num]
      ext a b; simp [R2, p1, δ1]; ring
    rw [deResolventMatrix_def, hinv, smul_one_inv (by norm_num)]; congr 1; push_cast; norm_num
  have hpaper_half : ((2⁻¹ : ℝ) : ℂ) • deResolventMatrix 0 0 1 p1 δ1 R2 0 =
      ((2 / 5 : ℝ) : ℂ) • 1 := by
    rw [errata_lemma2_resolvent_parenthesis_counterexample.2.2.2.1, smul_smul]
    congr 1; push_cast; norm_num
  refine ⟨⟨hδ_val, hmp_match, hpaper_sol, by rwa [hδ_val]⟩,
    ⟨by simpa using htrue_scale, by simp [deSINR_def, p1, δ1], hpaper_scaled, hpaper_half, ?_⟩⟩
  intro hEq; have h00 := congr_fun (congr_fun hEq 0) 0; rw [hpaper_scaled, hpaper_half] at h00
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00; norm_num at h00

/-! ## Section 5: Asymptotic Saturation Ceiling under AT-HIs vs Ideal Hardware -/

/-- Nonnegativity of the deterministic-equivalent SINR $\bar{\gamma}_j$. -/
theorem deSINR_nonneg {k : Type*} {κUE : ℝ} (hκUE : 0 ≤ κUE) {p δ : k → ℝ} (j : k)
    (hp : 0 ≤ p j) (hδ : 0 ≤ δ j) : 0 ≤ deSINR κUE p δ j := by
  rw [deSINR_def]; exact mul_nonneg hp (div_nonneg hδ (by positivity))

/-- Strict monotonicity of $\bar{\gamma}_j$ in $\delta_j$ on $[0, \infty)$. -/
theorem deSINR_strictMono_delta {k : Type*} {κUE : ℝ} (hκUE : 0 ≤ κUE) {p δ₁ δ₂ : k → ℝ}
    (j : k) (hp : 0 < p j) (hδ₁ : 0 ≤ δ₁ j) (hlt : δ₁ j < δ₂ j) :
    deSINR κUE p δ₁ j < deSINR κUE p δ₂ j := by
  rw [deSINR_def, deSINR_def]
  have hδ₂ : 0 ≤ δ₂ j := le_trans hδ₁ hlt.le
  have hden₁ : 0 < 1 + κUE * p j * δ₁ j := by positivity
  have hden₂ : 0 < 1 + κUE * p j * δ₂ j := by positivity
  have hdiff : p j * (δ₂ j / (1 + κUE * p j * δ₂ j)) - p j * (δ₁ j / (1 + κUE * p j * δ₁ j)) =
      p j * (δ₂ j - δ₁ j) / ((1 + κUE * p j * δ₁ j) * (1 + κUE * p j * δ₂ j)) := by
    field_simp [hden₁.ne', hden₂.ne']; ring
  linarith [show 0 < p j * (δ₂ j - δ₁ j) / ((1 + κUE * p j * δ₁ j) * (1 + κUE * p j * δ₂ j)) by
    positivity]

/-- Hardware-impairment saturation ceiling (Section V): whenever $\kappa_{\mathrm{UE}} > 0$,
$\bar{\gamma}_j < 1 / \kappa_{\mathrm{UE}}$ for all $p_j \ge 0$ and $\delta_j \ge 0$. -/
theorem deSINR_lt_inv_kappaUE {k : Type*} {κUE : ℝ} (hκUE : 0 < κUE) {p δ : k → ℝ} (j : k)
    (hp : 0 ≤ p j) (hδ : 0 ≤ δ j) : deSINR κUE p δ j < 1 / κUE := by
  rw [deSINR_def]
  have hden : 0 < 1 + κUE * p j * δ j := by positivity
  have hdiff : 1 / κUE - p j * (δ j / (1 + κUE * p j * δ j)) =
      1 / (κUE * (1 + κUE * p j * δ j)) := by field_simp [hκUE.ne', hden.ne']; ring
  linarith [show 0 < 1 / (κUE * (1 + κUE * p j * δ j)) by positivity]

/-- Asymptotic saturation limit under AT-HIs: for $\kappa_{\mathrm{UE}} > 0$ and $p_j > 0$,
$p_j \frac{x}{1 + \kappa_{\mathrm{UE}} p_j x} \to 1 / \kappa_{\mathrm{UE}}$ as $x \to \infty$. -/
theorem deSINR_tendsto_inv_kappaUE {k : Type*} {κUE : ℝ} (hκUE : 0 < κUE) {p : k → ℝ} (j : k)
    (hp : 0 < p j) :
    Tendsto (fun x : ℝ ↦ p j * (x / (1 + κUE * p j * x))) atTop (nhds (1 / κUE)) := by
  have hlin : Tendsto (fun x : ℝ ↦ 1 + κUE * p j * x) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop (mul_pos hκUE hp) tendsto_id)
  have hsub : Tendsto (fun x : ℝ ↦ 1 / κUE - (1 / κUE) * (1 + κUE * p j * x)⁻¹) atTop
      (nhds (1 / κUE)) := by
    simpa using (tendsto_const_nhds (x := 1 / κUE)).sub
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlin))
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hden : 0 < 1 + κUE * p j * x := by positivity
  field_simp [hκUE.ne', hden.ne']; ring

/-- Under ideal UE hardware ($\kappa_{\mathrm{UE}} = 0$), $\bar{\gamma}_j = p_j \delta_j$. -/
@[simp, grind =]
theorem deSINR_ideal_hardware_eq {k : Type*} (p δ : k → ℝ) (j : k) :
    deSINR 0 p δ j = p j * δ j := by simp [deSINR_def]

/-- Unbounded growth under ideal UE hardware ($\kappa_{\mathrm{UE}} = 0$). -/
theorem deSINR_ideal_hardware_unbounded {k : Type*} {p : k → ℝ} (j : k) (hp : 0 < p j) (B : ℝ) :
    ∃ δ : k → ℝ, 0 < δ j ∧ B < deSINR 0 p δ j := by
  refine ⟨fun _ ↦ (max B 0 + 1) / p j, div_pos (by positivity) hp, ?_⟩
  rw [deSINR_ideal_hardware_eq, mul_div_cancel₀ _ hp.ne']
  exact lt_of_le_of_lt (le_max_left B 0) (lt_add_one _)

end Papers.arxiv_2107_02626
