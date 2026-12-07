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

public import Papers.arxiv_2102_06708.PetzRenyiExtended
public import Papers.arxiv_2102_06708.RelativeEntropy
public import Papers.arxiv_2102_06708.ThermalOperators

import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Operator Petz–Rényi Relative Entropy and Convergence for $n$-Mode Gaussian States

This module formalizes the Hilbert-space operator realization of Section 6 (*Petz-Rényi relative
entropy $S_\alpha(\rho \parallel \sigma)$, $0 < \alpha < 1$ of two gaussian states*) of
K. R. Parthasarathy, *"A pedagogical note on the computation of relative entropy of two $n$-mode
gaussian states"*, `arXiv:2102.06708v2`, on `BosonFockSpace n` and arbitrary complex Hilbert
spaces.

## Main declarations

All declarations below reside in `namespace Papers.«arxiv-2102.06708»`.

* `opPetzRenyiRelativeEntropy`, `opPetzRenyiRelativeEntropy_unitary_conj`:
  operator Petz–Rényi relative entropy $S_\alpha(\rho \parallel \sigma) = \frac{1}{\alpha - 1}
  \log \mathrm{Re}\,\mathrm{Tr}(\rho^\alpha \sigma^{1-\alpha})$ via continuous functional calculus
  and its unitary conjugation invariance (Section 6, Eq. 6.1, 6.4).
* `fockDiagOp_smul`, `isPositive_cfc_rpow_of_isPositive`,
  `isSelfAdjoint_cfc_rpow_of_isPositive`, `cfc_rpow_prodThermalOp_extended`,
  `cfc_rpow_prodThermalOp`, `cfc_rpow_thermalOp`, `cfc_rpow_thermalOp_top`,
  `cfc_rpow_gaussianDensityOp_standardForm`, `cfc_rpow_gaussianDensityOp_mem_traceClass`:
  fractional-power scaling laws $\rho(s)^r$ for thermal and $n$-mode Gaussian density operators in
  both finite-temperature and extended zero-temperature regimes (Eq. 6.9–6.10).
* `operatorTrace_cfc_rpow_gaussianDensityOp_eq_gaussianOverlapTrace`,
  `operatorTrace_cfc_rpow_gaussianDensityOp_eq_extendedGaussianOverlapTrace`,
  `opPetzRenyiRelativeEntropy_gaussianDensityOp_eq`,
  `opPetzRenyiRelativeEntropy_gaussianDensityOp_extended_eq`:
  Wigner–Moyal overlap trace evaluation $\mathrm{Tr}(\rho^\alpha \sigma^{1-\alpha})$ and reduction
  of $S_\alpha(\hat{\rho} \parallel \hat{\sigma})$ to the four-term formula in both finite and
  extended temperature regimes (Eq. 6.2–6.8, 6.11–6.16).
* `tendsto_opPetzRenyiRelativeEntropy_gaussianDensityOp_nhdsLT_one`,
  `tendsto_opPetzRenyiRelativeEntropy_gaussianDensityOp_atTop_of_exists_top`,
  `tendsto_opPetzRenyiRelativeEntropy_gaussianDensityOp_nhdsLT_one_ereal`,
  `tendsto_opPetzRenyiRelativeEntropy_gaussianDensityOp_eq_opRelativeEntropy`,
  `exists_twoMode_entangled_tendsto_opPetzRenyi_pos`:
  operator-level convergence $\lim_{\alpha \to 1^-} S_\alpha(\hat{\rho} \parallel \hat{\sigma}) =
  S(\hat{\rho} \parallel \hat{\sigma})$ (Section 6, lines 548, 578, 705–708), vacuum-mode
  divergence, and coupled 2-mode non-vacuity sanity check.
* `exists_opPetzRenyiRelativeEntropy_eq_6_1_printed_ne`,
  `exists_matrixPetzRenyiRelativeEntropy_eq_6_1_printed_ne`:
  counterexamples documenting the stray minus sign printed in Equation (6.1).

## Source correspondence

* Section 6, Eq. (6.1), (6.4): `opPetzRenyiRelativeEntropy`,
  `opPetzRenyiRelativeEntropy_unitary_conj`.
* Section 6, Eq. (6.9)–(6.10), line 548: `cfc_rpow_thermalOp`, `cfc_rpow_thermalOp_top`,
  `cfc_rpow_prodThermalOp`, `cfc_rpow_prodThermalOp_extended`,
  `cfc_rpow_gaussianDensityOp_extendedStandardForm`, `cfc_rpow_gaussianDensityOp_standardForm`,
  `cfc_rpow_gaussianDensityOp_mem_traceClass`.
* Section 6, Eq. (6.2)–(6.8), (6.11)–(6.16):
  `operatorTrace_cfc_rpow_gaussianDensityOp_eq_gaussianOverlapTrace`,
  `operatorTrace_cfc_rpow_gaussianDensityOp_eq_extendedGaussianOverlapTrace`,
  `opPetzRenyiRelativeEntropy_gaussianDensityOp_eq`,
  `opPetzRenyiRelativeEntropy_gaussianDensityOp_extended_eq`.
* Section 6, lines 548, 578, 705–708:
  `tendsto_opPetzRenyiRelativeEntropy_gaussianDensityOp_nhdsLT_one`,
  `tendsto_opPetzRenyiRelativeEntropy_gaussianDensityOp_atTop_of_exists_top`,
  `tendsto_opPetzRenyiRelativeEntropy_gaussianDensityOp_nhdsLT_one_ereal`,
  `tendsto_opPetzRenyiRelativeEntropy_gaussianDensityOp_eq_opRelativeEntropy`.

## Formalization notes

* **Equation (6.1) (line 505)**: In `arXiv:2102.06708v2`, Equation (6.1) is printed as
  $S_\alpha(\rho \parallel \sigma) = -\frac{1}{\alpha - 1}\log\mathrm{Tr}\,\rho^\alpha
  \sigma^{1-\alpha}$ with a stray leading minus sign. For $0 < \alpha < 1$, one has
  $-\frac{1}{\alpha - 1} = \frac{1}{1-\alpha} > 0$ while
  $\mathrm{Tr}(\rho^\alpha \sigma^{1-\alpha}) \le 1$, which makes the printed prefactor
  nonpositive (`exists_matrixPetzRenyiRelativeEntropy_eq_6_1_printed_ne`,
  `exists_opPetzRenyiRelativeEntropy_eq_6_1_printed_ne`). Equations (6.12)–(6.16) and lines
  705–708 in the same section compute
  $-\frac{1}{1-\alpha}\log\mathrm{Tr}(\rho^\alpha \sigma^{1-\alpha}) =
  \frac{1}{\alpha - 1}\log\mathrm{Tr}(\rho^\alpha \sigma^{1-\alpha}) \ge 0$, which is used in
  `opPetzRenyiRelativeEntropy`.
* **Equations (6.18)–(6.20), (6.27), and (6.37)**: See
  `Papers/arxiv_2102_06708/PetzRenyiLimit.lean` and `README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

open Matrix Complex MeasureTheory Filter Topology InnerProductSpace
open scoped BigOperators ComplexOrder ENNReal MatrixOrder

namespace Papers.arxiv_2102_06708

variable {n : ℕ}

private theorem finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (α : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ α = ∏ i ∈ s, f i ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i (Finset.mem_insert_self i s))
        (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

private theorem ereal_coe_mul_lt_top_iff {c : ℝ} (hc : 0 < c) {x : EReal}
    (hx : (0 : EReal) < x) : (c : EReal) * x < ⊤ ↔ x < ⊤ := by
  simp only [lt_top_iff_ne_top, ne_eq]
  refine not_congr ⟨fun htop ↦ ?_, fun htop ↦ ?_⟩
  · by_contra hne
    rw [← EReal.coe_toReal hne hx.ne_bot, ← EReal.coe_mul] at htop
    exact EReal.coe_ne_top _ htop
  · rw [htop, EReal.coe_mul_top_of_pos hc]

private theorem toReal_ereal_coe_mul {c : ℝ} {x : EReal} (hx : (0 : EReal) < x)
    (htop : x < ⊤) : ((c : EReal) * x).toReal = c * x.toReal := by
  conv_lhs => rw [← EReal.coe_toReal htop.ne_top hx.ne_bot, ← EReal.coe_mul, EReal.toReal_coe]

/-! ### 1. Operator Petz–Rényi relative entropy and unitary invariance (Eq. 6.1, 6.4) -/

/-- Basis-free operator Petz–Rényi relative entropy
$S_\alpha(\rho \parallel \sigma) = \frac{1}{\alpha - 1} \log \mathrm{Re}\,\mathrm{Tr}(\rho^\alpha
\sigma^{1-\alpha})$ on a complex Hilbert space `H` for $0 < \alpha < 1$, matching the prefactor
$-\frac{1}{1-\alpha} = \frac{1}{\alpha - 1}$ used in Equations (6.12)–(6.16) and lines
705–708. -/
def opPetzRenyiRelativeEntropy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (α : ℝ) (ρ σ : H →L[ℂ] H) : ℝ :=
  (1 / (α - 1)) *
    Real.log
      (RCLike.re
        (cfc (fun x : ℝ ↦ x ^ α) ρ ∘L cfc (fun x : ℝ ↦ x ^ (1 - α)) σ).operatorTrace)

theorem opPetzRenyiRelativeEntropy_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (α : ℝ) (ρ σ : H →L[ℂ] H) :
    opPetzRenyiRelativeEntropy α ρ σ =
      (1 / (α - 1)) *
        Real.log
          (RCLike.re
            (cfc (fun x : ℝ ↦ x ^ α) ρ ∘L
              cfc (fun x : ℝ ↦ x ^ (1 - α)) σ).operatorTrace) := by rfl

/-- **Equation (6.4) (line 521)**: Operator Petz–Rényi relative entropy is invariant under
simultaneous unitary conjugation $(\rho, \sigma) \mapsto (U \rho U^{-1}, U \sigma U^{-1})$ when
$\rho^\alpha \sigma^{1-\alpha}$ is trace-class. -/
theorem opPetzRenyiRelativeEntropy_unitary_conj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (α : ℝ) (U : H ≃ₗᵢ[ℂ] H)
    {ρ σ : H →L[ℂ] H}
    (h_tc : cfc (fun x : ℝ ↦ x ^ α) ρ ∘L cfc (fun x : ℝ ↦ x ^ (1 - α)) σ ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    opPetzRenyiRelativeEntropy α (conjCLM U ρ) (conjCLM U σ) =
      opPetzRenyiRelativeEntropy α ρ σ := by
  rw [opPetzRenyiRelativeEntropy_def, opPetzRenyiRelativeEntropy_def,
    cfc_conjCLM, cfc_conjCLM, ← conjCLM_comp, operatorTrace_conjCLM U h_tc]

/-! ### 2. Fractional powers of thermal and Gaussian density operators (Eq. 6.9–6.10) -/

/-- Scalar multiplication of a diagonal Fock-basis operator `fockDiagOp w` by a real scalar. -/
theorem fockDiagOp_smul (c : ℝ) {w : (Fin n → ℕ) → ℝ}
    (hw : Summable (fun m : Fin n → ℕ ↦ |w m|)) :
    (c : ℂ) • fockDiagOp w = fockDiagOp (fun m ↦ c * w m) := by
  have hcw : Summable (fun m : Fin n → ℕ ↦ |c * w m|) := by
    simpa [abs_mul] using hw.mul_left |c|
  have h1 := ((hasSum_fockDiagOp hw).const_smul (c : ℂ)).congr_fun fun m ↦ by
    rw [smul_smul, ← Complex.ofReal_mul]
  exact h1.unique (hasSum_fockDiagOp hcw)

/-- Fractional power `cfc (fun x ↦ x ^ r) T` preserves operator positivity. -/
theorem isPositive_cfc_rpow_of_isPositive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsPositive) (r : ℝ) :
    (cfc (fun x : ℝ ↦ x ^ r) T).IsPositive := by
  rw [← ContinuousLinearMap.nonneg_iff_isPositive]
  have h0 : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  have hspec : ∀ x ∈ spectrum ℝ T, 0 ≤ x :=
    (StarOrderedRing.nonneg_iff_spectrum_nonneg T hT.isSelfAdjoint).mp h0
  exact cfc_nonneg fun x hx ↦ Real.rpow_nonneg (hspec x hx) r

/-- Fractional power `cfc (fun x ↦ x ^ r) T` of a positive operator is self-adjoint. -/
theorem isSelfAdjoint_cfc_rpow_of_isPositive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsPositive) (r : ℝ) :
    IsSelfAdjoint (cfc (fun x : ℝ ↦ x ^ r) T) :=
  (isPositive_cfc_rpow_of_isPositive hT r).isSelfAdjoint

private theorem extendedThermalFockProb_rpow {s : EReal} (hs : (0 : EReal) < s)
    {r : ℝ} (hr : 0 < r) (m : ℕ) :
    (extendedThermalFockProb s m) ^ r =
      (if s < ⊤ then
          (1 - Real.exp (-s.toReal)) ^ r / (1 - Real.exp (-(r * s.toReal)))
        else 1) *
        extendedThermalFockProb ((r : EReal) * s) m := by
  by_cases htop : s = ⊤
  · subst htop
    rw [EReal.coe_mul_top_of_pos hr]
    simp only [lt_self_iff_false, ↓reduceIte, one_mul, extendedThermalFockProb_top]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp [vacuumFockProb_ne_zero hm, Real.zero_rpow hr.ne']
  · have hlt : s < ⊤ := lt_top_iff_ne_top.mpr htop
    have hbot : s ≠ ⊥ := ne_bot_of_gt hs
    have hx_pos : 0 < s.toReal := EReal.toReal_pos hs htop
    have hs_eq : s = (s.toReal : EReal) := (EReal.coe_toReal htop hbot).symm
    conv_lhs => rw [hs_eq]
    simp only [hlt, ↓reduceIte, extendedThermalFockProb_coe]
    have hmul : (r : EReal) * s = ((r * s.toReal : ℝ) : EReal) := by
      conv_lhs => rw [hs_eq]
      rw [← EReal.coe_mul]
    rw [hmul, extendedThermalFockProb_coe]
    exact thermalFockProb_rpow hx_pos hr m

/-- **Equations (6.9)–(6.10)** for extended $n$-mode product thermal states with
$0 < s_k \le \infty$: raising $\rho(s_1) \otimes \dots \otimes \rho(s_n)$ to the power $r > 0$
scales finite inverse-temperature parameters by $r$ and fixes vacuum modes ($s_k = \infty$). -/
theorem cfc_rpow_prodThermalOp_extended {s : Fin n → EReal}
    (hs : ∀ k : Fin n, (0 : EReal) < s k) {r : ℝ} (hr : 0 < r) :
    cfc (fun x : ℝ ↦ x ^ r) (prodThermalOp s) =
      ((∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ s k < ⊤),
          (1 - Real.exp (-(s k).toReal)) ^ r /
            (1 - Real.exp (-(r * (s k).toReal))) : ℝ) : ℂ) •
        prodThermalOp (fun k ↦ (r : EReal) * s k) := by
  classical
  let c : Fin n → ℝ := fun k ↦
    if s k < ⊤ then
      (1 - Real.exp (-(s k).toReal)) ^ r / (1 - Real.exp (-(r * (s k).toReal)))
    else 1
  have hc_nonneg (k : Fin n) : 0 ≤ c k := by
    dsimp only [c]
    split_ifs with hlt
    · have hk_pos : 0 < (s k).toReal := EReal.toReal_pos (hs k) (lt_top_iff_ne_top.mp hlt)
      exact div_nonneg (Real.rpow_nonneg (one_sub_exp_neg_pos hk_pos).le r)
        (one_sub_exp_neg_pos (mul_pos hr hk_pos)).le
    · exact zero_le_one
  have hc_prod_nonneg : 0 ≤ ∏ k : Fin n, c k := Finset.prod_nonneg fun k _ ↦ hc_nonneg k
  have hs' : ∀ k : Fin n, (0 : EReal) < (r : EReal) * s k :=
    fun k ↦ EReal.mul_pos (EReal.coe_pos.mpr hr) (hs k)
  have hrpow (m : Fin n → ℕ) :
      (prodThermalFockProb s m) ^ r =
        (∏ k : Fin n, c k) * prodThermalFockProb (fun k ↦ (r : EReal) * s k) m := by
    rw [prodThermalFockProb_def, prodThermalFockProb_def,
      finset_prod_rpow Finset.univ _ r (fun k _ ↦ extendedThermalFockProb_nonneg (hs k) (m k))]
    simp_rw [extendedThermalFockProb_rpow (hs _) hr (m _)]
    rw [Finset.prod_mul_distrib]
  have hsum_rpow : Summable (fun m : Fin n → ℕ ↦ |(prodThermalFockProb s m) ^ r|) := by
    have hsum := (summable_abs_prodThermalFockProb hs').mul_left (∏ k : Fin n, c k)
    refine hsum.congr fun m ↦ ?_
    rw [hrpow m, abs_mul, abs_of_nonneg hc_prod_nonneg]
  have hc_filter :
      (∏ k : Fin n, c k) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ s k < ⊤),
          (1 - Real.exp (-(s k).toReal)) ^ r / (1 - Real.exp (-(r * (s k).toReal))) := by
    rw [Finset.prod_filter]
  rw [prodThermalOp_def,
    cfc_fockDiagOp (summable_abs_prodThermalFockProb hs) hsum_rpow
      (Real.continuous_rpow_const hr.le).continuousOn]
  have hfn : (fun m : Fin n → ℕ ↦ (prodThermalFockProb s m) ^ r) =
      fun m ↦ (∏ k : Fin n, c k) * prodThermalFockProb (fun k ↦ (r : EReal) * s k) m :=
    funext hrpow
  rw [hfn, ← fockDiagOp_smul (∏ k : Fin n, c k) (summable_abs_prodThermalFockProb hs'),
    ← prodThermalOp_def, hc_filter]

/-- **Equations (6.9)–(6.10)** for finite-temperature $n$-mode product thermal states:
$(\rho(s_1) \otimes \dots \otimes \rho(s_n))^r =
\frac{p(\mathbf{s})^r}{p(r\mathbf{s})} \rho(r s_1) \otimes \dots \otimes \rho(r s_n)$. -/
theorem cfc_rpow_prodThermalOp {s : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k)
    {r : ℝ} (hr : 0 < r) :
    cfc (fun x : ℝ ↦ x ^ r) (prodThermalOp (fun k ↦ (s k : EReal))) =
      ((thermalNormProd s ^ r / thermalNormProd (fun k ↦ r * s k) : ℝ) : ℂ) •
        prodThermalOp (fun k ↦ ((r * s k : ℝ) : EReal)) := by
  have hsE : ∀ k : Fin n, (0 : EReal) < (s k : EReal) := fun k ↦ EReal.coe_pos.mpr (hs k)
  rw [cfc_rpow_prodThermalOp_extended hsE hr]
  have hfilt : Finset.univ.filter (fun k : Fin n ↦ (s k : EReal) < ⊤) = Finset.univ := by
    ext k; simp [EReal.coe_lt_top]
  have hcoef :
      (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ (s k : EReal) < ⊤),
          (1 - Real.exp (-((s k : EReal)).toReal)) ^ r /
            (1 - Real.exp (-(r * ((s k : EReal)).toReal)))) =
        thermalNormProd s ^ r / thermalNormProd (fun k ↦ r * s k) := by
    rw [hfilt]
    simp only [EReal.toReal_coe]
    rw [Finset.prod_div_distrib, thermalNormProd_def, thermalNormProd_def,
      ← finset_prod_rpow Finset.univ _ r (fun k _ ↦ (one_sub_exp_neg_pos (hs k)).le)]
  have harg :
      (fun k : Fin n ↦ (r : EReal) * (s k : EReal)) = fun k ↦ ((r * s k : ℝ) : EReal) := by
    ext k; exact (EReal.coe_mul r (s k)).symm
  rw [hcoef, harg]

/-- **Equations (6.9)–(6.10)** for a single-mode finite-temperature thermal state
($0 < s < \infty$): $\rho(s)^r = \frac{(1 - e^{-s})^r}{1 - e^{-r s}} \rho(r s)$. -/
theorem cfc_rpow_thermalOp {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    cfc (fun x : ℝ ↦ x ^ r) (thermalOp (s : EReal)) =
      (((1 - Real.exp (-s)) ^ r / (1 - Real.exp (-(r * s))) : ℝ) : ℂ) •
        thermalOp ((r * s : ℝ) : EReal) := by
  rw [thermalOp_eq_prodThermalOp, thermalOp_eq_prodThermalOp,
    cfc_rpow_prodThermalOp (fun _ : Fin 1 ↦ hs) hr]
  simp [thermalNormProd_def]

/-- **Equations (6.9)–(6.10)** at zero temperature ($s = \infty$): the vacuum projection satisfies
$\rho(\infty)^r = \rho(\infty)$ for every $r > 0$. -/
theorem cfc_rpow_thermalOp_top {r : ℝ} (hr : 0 < r) :
    cfc (fun x : ℝ ↦ x ^ r) (thermalOp ⊤) = thermalOp ⊤ := by
  rw [thermalOp_eq_prodThermalOp,
    cfc_rpow_prodThermalOp_extended (fun _ : Fin 1 ↦ EReal.zero_lt_top) hr]
  have hfilt : Finset.univ.filter (fun _ : Fin 1 ↦ (⊤ : EReal) < ⊤) = ∅ := by
    ext k; simp
  rw [hfilt, Finset.prod_empty, Complex.ofReal_one, one_smul]
  simp [EReal.coe_mul_top_of_pos hr]

/-- Fractional power `cfc (fun x ↦ x ^ r) (prodThermalOp s)` ($r > 0$) is trace-class. -/
theorem cfc_rpow_prodThermalOp_mem_traceClass {s : Fin n → EReal}
    (hs : ∀ k : Fin n, (0 : EReal) < s k) {r : ℝ} (hr : 0 < r) :
    cfc (fun x : ℝ ↦ x ^ r) (prodThermalOp s) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule := by
  rw [cfc_rpow_prodThermalOp_extended hs hr]
  exact Submodule.smul_mem _ _
    (prodThermalOp_mem_traceClass fun k ↦ EReal.mul_pos (EReal.coe_pos.mpr hr) (hs k))

/-- **Equations (6.9)–(6.10)** for extended standard-form Gaussian density operators
($0 < s_k \le \infty$). -/
theorem cfc_rpow_gaussianDensityOp_extendedStandardForm (m : Fin n → ℂ)
    (L : Matrix.symplecticGroup (Fin n) ℝ) {s : Fin n → EReal}
    (hs : ∀ k : Fin n, (0 : EReal) < s k) {r : ℝ} (hr : 0 < r) :
    cfc (fun x : ℝ ↦ x ^ r) (gaussianDensityOp (extendedStandardGaussianState m L s hs)) =
      ((∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ s k < ⊤),
          (1 - Real.exp (-(s k).toReal)) ^ r /
            (1 - Real.exp (-(r * (s k).toReal))) : ℝ) : ℂ) •
        gaussianDensityOp
          (extendedStandardGaussianState m L (fun k ↦ (r : EReal) * s k)
            (fun k ↦ EReal.mul_pos (EReal.coe_pos.mpr hr) (hs k))) := by
  rw [gaussianDensityOp_extendedStandardGaussianState]
  erw [cfc_conjCLM]
  erw [cfc_rpow_prodThermalOp_extended hs hr]
  rw [conjCLM_smul _ _ _ (map_smul _ _), ← gaussianDensityOp_extendedStandardGaussianState]

/-- **Equations (6.9)–(6.10)** for finite-temperature standard-form Gaussian density operators:
$\hat{\rho}(\mathbf{m}, (L^{-1})^T D(\mathbf{s}) L^{-1})^r =
\frac{p(\mathbf{s})^r}{p(r\mathbf{s})}
\hat{\rho}(\mathbf{m}, (L^{-1})^T D(r\mathbf{s}) L^{-1})$. -/
theorem cfc_rpow_gaussianDensityOp_standardForm (m : Fin n → ℂ)
    (L : Matrix.symplecticGroup (Fin n) ℝ) {s : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k)
    {r : ℝ} (hr : 0 < r) :
    cfc (fun x : ℝ ↦ x ^ r) (gaussianDensityOp (standardGaussianState m L s hs)) =
      ((thermalNormProd s ^ r / thermalNormProd (fun k ↦ r * s k) : ℝ) : ℂ) •
        gaussianDensityOp
          (standardGaussianState m L (fun k ↦ r * s k) (fun k ↦ mul_pos hr (hs k))) := by
  rw [gaussianDensityOp_standardGaussianState]
  erw [cfc_conjCLM]
  erw [cfc_rpow_prodThermalOp hs hr]
  rw [conjCLM_smul _ _ _ (map_smul _ _), ← gaussianDensityOp_standardGaussianState]

/-- For every $n$-mode Gaussian state $\rho$ and $r > 0$, `cfc (fun x ↦ x ^ r)
(gaussianDensityOp ρ)` belongs to the trace-class ideal on `BosonFockSpace n`. -/
theorem cfc_rpow_gaussianDensityOp_mem_traceClass (ρ : GaussianState n) {r : ℝ} (hr : 0 < r) :
    cfc (fun x : ℝ ↦ x ^ r) (gaussianDensityOp ρ) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule := by
  obtain ⟨s, L, hs, _, _, hρ⟩ := exists_gaussianDensityOp_standardForm ρ
  rw [hρ]
  erw [cfc_conjCLM]
  exact conjCLM_mem_traceClass _ (cfc_rpow_prodThermalOp_mem_traceClass hs hr)

/-! ### 3. Wigner–Moyal overlap trace and four-term Petz–Rényi evaluation (Eq. 6.2–6.16) -/

/-- **Equation (6.11) (lines 556–564)**: exact Wigner–Moyal evaluation of the operator overlap
trace $\mathrm{Tr}(\rho^\alpha \sigma^{1-\alpha})$ for $\rho = \rho(\mathbf{m}_\rho,
L_\rho^T D(\mathbf{s}) L_\rho)$ and $\sigma = \rho(\mathbf{0}, D(\mathbf{t}))$. -/
theorem operatorTrace_cfc_rpow_gaussianDensityOp_eq_gaussianOverlapTrace {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) {s t : Fin n → ℝ}
    (hs : ∀ k : Fin n, 0 < s k) (ht : ∀ k : Fin n, 0 < t k)
    (m_ρ : Fin n → ℂ) (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    (cfc (fun x : ℝ ↦ x ^ α) (gaussianDensityOp (standardGaussianState m_ρ L_ρ⁻¹ s hs)) ∘L
        cfc (fun x : ℝ ↦ x ^ (1 - α)) (prodThermalOp (fun k ↦ (t k : EReal)))).operatorTrace =
      ((gaussianOverlapTrace α s t m_ρ L_ρ : ℝ) : ℂ) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let ρ' : GaussianState n :=
    standardGaussianState m_ρ L_ρ⁻¹ (fun k ↦ α * s k) (fun k ↦ mul_pos hα (hs k))
  let σ' : GaussianState n :=
    ⟨0, thermalDiag (fun k ↦ (1 - α) * t k),
      isGaussianCovariance_thermalDiag (fun k ↦ mul_pos h1α (ht k))⟩
  let cs : ℝ := thermalNormProd s ^ α / thermalNormProd (fun k ↦ α * s k)
  let ct : ℝ := thermalNormProd t ^ (1 - α) / thermalNormProd (fun k ↦ (1 - α) * t k)
  have hρ' :
      cfc (fun x : ℝ ↦ x ^ α) (gaussianDensityOp (standardGaussianState m_ρ L_ρ⁻¹ s hs)) =
        (cs : ℂ) • gaussianDensityOp ρ' :=
    cfc_rpow_gaussianDensityOp_standardForm m_ρ L_ρ⁻¹ hs hα
  have hσ' :
      cfc (fun x : ℝ ↦ x ^ (1 - α)) (prodThermalOp (fun k ↦ (t k : EReal))) =
        (ct : ℂ) • gaussianDensityOp σ' := by
    rw [cfc_rpow_prodThermalOp ht h1α,
      ← gaussianDensityOp_thermalDiag (fun k ↦ mul_pos h1α (ht k))]
  have hadj : ContinuousLinearMap.adjoint (gaussianDensityOp ρ') = gaussianDensityOp ρ' := by
    rw [← ContinuousLinearMap.star_eq_adjoint,
      (isDensityOp_gaussianDensityOp ρ').isSelfAdjoint.star_eq]
  have htr :
      (gaussianDensityOp ρ' ∘L gaussianDensityOp σ').operatorTrace =
        ((Real.exp (-dotProduct (tildeMean m_ρ)
            ((petzRenyiCovSum α s t L_ρ)⁻¹.mulVec (tildeMean m_ρ))) /
          Real.sqrt (petzRenyiCovSum α s t L_ρ).det : ℝ) : ℂ) := by
    rw [← hadj, ← integral_star_opCharFun_mul_of_mem_traceClass
      (gaussianDensityOp_mem_traceClass ρ') (gaussianDensityOp_mem_traceClass σ')]
    simp_rw [opCharFun_gaussianDensityOp]
    rw [integral_mul_charFun_gaussian ρ' σ']
    have hmean : (Matrix.symplecticJ n).mulVec (toRealPhase (σ'.mean - ρ'.mean)) =
        tildeMean m_ρ := by
      dsimp only [ρ', σ']
      rw [standardGaussianState_mean, zero_sub, toRealPhase_neg, Matrix.mulVec_neg,
        tildeMean_eq_neg_symplecticJ_mulVec]
    have hcov : ρ'.cov + σ'.cov = petzRenyiCovSum α s t L_ρ := by
      dsimp only [ρ', σ']
      rw [standardGaussianState_cov, inv_inv, petzRenyiCovSum_def]
    rw [hmean, hcov]
  rw [hρ', hσ', ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
    ContinuousLinearMap.operatorTrace_smul, htr, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    gaussianOverlapTrace_def]

/-- **Equation (6.11) (lines 548–564)** in the extended temperature regime
$0 < s_k < \infty$, $0 < t_k \le \infty$: exact Wigner–Moyal evaluation of the operator overlap
trace $\mathrm{Tr}(\rho^\alpha \sigma^{1-\alpha})$ for $\rho = \rho(\mathbf{m}_\rho,
L_\rho^T D(\mathbf{s}) L_\rho)$ and $\sigma = \rho(\mathbf{0}, D(\mathbf{t}))$. -/
theorem operatorTrace_cfc_rpow_gaussianDensityOp_eq_extendedGaussianOverlapTrace {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) {s : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k)
    {t : Fin n → EReal} (ht : ∀ k : Fin n, (0 : EReal) < t k)
    (m_ρ : Fin n → ℂ) (L_ρ : Matrix.symplecticGroup (Fin n) ℝ) :
    (cfc (fun x : ℝ ↦ x ^ α) (gaussianDensityOp (standardGaussianState m_ρ L_ρ⁻¹ s hs)) ∘L
        cfc (fun x : ℝ ↦ x ^ (1 - α)) (prodThermalOp t)).operatorTrace =
      ((extendedGaussianOverlapTrace α s t m_ρ L_ρ : ℝ) : ℂ) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have ht' : ∀ k : Fin n, (0 : EReal) < ((1 - α : ℝ) : EReal) * t k :=
    fun k ↦ EReal.mul_pos (EReal.coe_pos.mpr h1α) (ht k)
  let ρ' : GaussianState n :=
    standardGaussianState m_ρ L_ρ⁻¹ (fun k ↦ α * s k) (fun k ↦ mul_pos hα (hs k))
  let σ' : GaussianState n :=
    ⟨0, extendedThermalDiag (fun k ↦ ((1 - α : ℝ) : EReal) * t k),
      isGaussianCovariance_extendedThermalDiag ht'⟩
  let cs : ℝ := thermalNormProd s ^ α / thermalNormProd (fun k ↦ α * s k)
  let ct : ℝ :=
    extendedThermalNormProd t ^ (1 - α) /
      extendedThermalNormProd (fun k ↦ ((1 - α : ℝ) : EReal) * t k)
  have hρ' :
      cfc (fun x : ℝ ↦ x ^ α) (gaussianDensityOp (standardGaussianState m_ρ L_ρ⁻¹ s hs)) =
        (cs : ℂ) • gaussianDensityOp ρ' :=
    cfc_rpow_gaussianDensityOp_standardForm m_ρ L_ρ⁻¹ hs hα
  have hct_eq :
      (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ t k < ⊤),
          (1 - Real.exp (-(t k).toReal)) ^ (1 - α) /
            (1 - Real.exp (-((1 - α) * (t k).toReal)))) = ct := by
    have hfilt :
        Finset.univ.filter (fun k : Fin n ↦ ((1 - α : ℝ) : EReal) * t k < ⊤) =
          Finset.univ.filter (fun k : Fin n ↦ t k < ⊤) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ereal_coe_mul_lt_top_iff h1α (ht k)
    have hnum :
        (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ t k < ⊤),
            (1 - Real.exp (-(t k).toReal)) ^ (1 - α)) =
          extendedThermalNormProd t ^ (1 - α) := by
      rw [extendedThermalNormProd_def, finset_prod_rpow _ _ (1 - α)]
      intro k hk
      rw [Finset.mem_filter] at hk
      exact (one_sub_exp_neg_pos (EReal.toReal_pos (ht k) hk.2.ne_top)).le
    have hden :
        (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ t k < ⊤),
            (1 - Real.exp (-((1 - α) * (t k).toReal)))) =
          extendedThermalNormProd (fun k ↦ ((1 - α : ℝ) : EReal) * t k) := by
      rw [extendedThermalNormProd_def, hfilt]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_filter] at hk
      rw [toReal_ereal_coe_mul (ht k) hk.2]
    rw [Finset.prod_div_distrib, hnum, hden]
  have hσ' :
      cfc (fun x : ℝ ↦ x ^ (1 - α)) (prodThermalOp t) = (ct : ℂ) • gaussianDensityOp σ' := by
    rw [cfc_rpow_prodThermalOp_extended ht h1α, hct_eq,
      ← gaussianDensityOp_extendedThermalDiag ht']
  have hadj : ContinuousLinearMap.adjoint (gaussianDensityOp ρ') = gaussianDensityOp ρ' := by
    rw [← ContinuousLinearMap.star_eq_adjoint,
      (isDensityOp_gaussianDensityOp ρ').isSelfAdjoint.star_eq]
  have htr :
      (gaussianDensityOp ρ' ∘L gaussianDensityOp σ').operatorTrace =
        ((Real.exp (-dotProduct (tildeMean m_ρ)
            ((extendedPetzRenyiCovSum α s t L_ρ)⁻¹.mulVec (tildeMean m_ρ))) /
          Real.sqrt (extendedPetzRenyiCovSum α s t L_ρ).det : ℝ) : ℂ) := by
    rw [← hadj, ← integral_star_opCharFun_mul_of_mem_traceClass
      (gaussianDensityOp_mem_traceClass ρ') (gaussianDensityOp_mem_traceClass σ')]
    simp_rw [opCharFun_gaussianDensityOp]
    rw [integral_mul_charFun_gaussian ρ' σ']
    have hmean : (Matrix.symplecticJ n).mulVec (toRealPhase (σ'.mean - ρ'.mean)) =
        tildeMean m_ρ := by
      dsimp only [ρ', σ']
      rw [standardGaussianState_mean, zero_sub, toRealPhase_neg, Matrix.mulVec_neg,
        tildeMean_eq_neg_symplecticJ_mulVec]
    have hcov : ρ'.cov + σ'.cov = extendedPetzRenyiCovSum α s t L_ρ := by
      dsimp only [ρ', σ']
      rw [standardGaussianState_cov, inv_inv, extendedPetzRenyiCovSum_def]
    rw [hmean, hcov]
  rw [hρ', hσ', ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
    ContinuousLinearMap.operatorTrace_smul, htr, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    extendedGaussianOverlapTrace_def]

/-- **Equations (6.1)–(6.8), (6.11)–(6.16)**: for any two finite-temperature $n$-mode Gaussian
states $\rho = \rho(\mathbf{m}_1, (L_1^{-1})^T D(\mathbf{s}) L_1^{-1})$ and
$\sigma = \rho(\mathbf{m}_2, (L_2^{-1})^T D(\mathbf{t}) L_2^{-1})$ and $0 < \alpha < 1$, the
operator Petz–Rényi relative entropy equals the four-term formula `gaussianPetzRenyi` with
$\mathbf{m}_\rho = L_2^{-1} \circ (\mathbf{m}_1 - \mathbf{m}_2)$ and $L_\rho = L_1^{-1} L_2$. -/
theorem opPetzRenyiRelativeEntropy_gaussianDensityOp_eq {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (m₁ m₂ : Fin n → ℂ) (L₁ L₂ : Matrix.symplecticGroup (Fin n) ℝ)
    {s t : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k) (ht : ∀ k : Fin n, 0 < t k) :
    opPetzRenyiRelativeEntropy α
        (gaussianDensityOp (standardGaussianState m₁ L₁ s hs))
        (gaussianDensityOp (standardGaussianState m₂ L₂ t ht)) =
      gaussianPetzRenyi α s t
        (symplecticAction ((L₂⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1) (m₁ - m₂))
        (L₁⁻¹ * L₂) := by
  let U : BosonFockSpace n ≃ₗᵢ[ℂ] BosonFockSpace n :=
    ((metaplecticUnitary L₂.1).trans (weylUnitary m₂)).symm
  let m_ρ : Fin n → ℂ := symplecticAction ((L₂⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1) (m₁ - m₂)
  let L_ρ : Matrix.symplecticGroup (Fin n) ℝ := L₁⁻¹ * L₂
  have h_tc :
      cfc (fun x : ℝ ↦ x ^ α) (gaussianDensityOp (standardGaussianState m₁ L₁ s hs)) ∘L
          cfc (fun x : ℝ ↦ x ^ (1 - α)) (gaussianDensityOp (standardGaussianState m₂ L₂ t ht)) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule := by
    have hfin :
        (cfc (fun x : ℝ ↦ x ^ α)
          (gaussianDensityOp (standardGaussianState m₁ L₁ s hs))).nuclearENorm < ∞ :=
      TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
        (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr
          (cfc_rpow_gaussianDensityOp_mem_traceClass _ hα))
    exact ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hfin _
  have hU := opPetzRenyiRelativeEntropy_unitary_conj α U h_tc
  have hdis_ρ :
      conjCLM U (gaussianDensityOp (standardGaussianState m₁ L₁ s hs)) =
        gaussianDensityOp (standardGaussianState m_ρ L_ρ⁻¹ s hs) := by
    have hinv : L₂⁻¹ * L₁ = L_ρ⁻¹ := by
      dsimp only [L_ρ]
      rw [_root_.mul_inv_rev, inv_inv]
    dsimp only [U, m_ρ]
    rw [conjCLM_disentangle_gaussianDensityOp, disentangleGaussian_standardForm_left, hinv]
  have hdis_σ :
      conjCLM U (gaussianDensityOp (standardGaussianState m₂ L₂ t ht)) =
        prodThermalOp (fun k ↦ (t k : EReal)) := by
    dsimp only [U]
    rw [conjCLM_disentangle_gaussianDensityOp, disentangleGaussian_standardForm,
      gaussianDensityOp_thermalDiag ht]
  rw [← hU, hdis_ρ, hdis_σ, opPetzRenyiRelativeEntropy_def]
  erw [operatorTrace_cfc_rpow_gaussianDensityOp_eq_gaussianOverlapTrace hα hα1 hs ht m_ρ L_ρ]
  rw [RCLike.re_to_complex, Complex.ofReal_re,
    gaussianPetzRenyi_eq_inv_sub_one_mul_log_overlap hα hα1 hs ht m_ρ L_ρ]

/-- **Equations (6.1)–(6.8), (6.11)–(6.16)** in the extended temperature regime
($0 < s_k < \infty$, $0 < t_k \le \infty$, line 548): for any two $n$-mode Gaussian states in
standard form and $0 < \alpha < 1$, the operator Petz–Rényi relative entropy equals
`extendedGaussianPetzRenyi` with $\mathbf{m}_\rho = L_2^{-1} \circ (\mathbf{m}_1 - \mathbf{m}_2)$
and $L_\rho = L_1^{-1} L_2$. -/
theorem opPetzRenyiRelativeEntropy_gaussianDensityOp_extended_eq {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (m₁ m₂ : Fin n → ℂ) (L₁ L₂ : Matrix.symplecticGroup (Fin n) ℝ)
    {s : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k)
    {t : Fin n → EReal} (ht : ∀ k : Fin n, (0 : EReal) < t k) :
    opPetzRenyiRelativeEntropy α
        (gaussianDensityOp (standardGaussianState m₁ L₁ s hs))
        (gaussianDensityOp (extendedStandardGaussianState m₂ L₂ t ht)) =
      extendedGaussianPetzRenyi α s t
        (symplecticAction ((L₂⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1) (m₁ - m₂))
        (L₁⁻¹ * L₂) := by
  let U : BosonFockSpace n ≃ₗᵢ[ℂ] BosonFockSpace n :=
    ((metaplecticUnitary L₂.1).trans (weylUnitary m₂)).symm
  let m_ρ : Fin n → ℂ := symplecticAction ((L₂⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1) (m₁ - m₂)
  let L_ρ : Matrix.symplecticGroup (Fin n) ℝ := L₁⁻¹ * L₂
  have h_tc :
      cfc (fun x : ℝ ↦ x ^ α) (gaussianDensityOp (standardGaussianState m₁ L₁ s hs)) ∘L
          cfc (fun x : ℝ ↦ x ^ (1 - α))
            (gaussianDensityOp (extendedStandardGaussianState m₂ L₂ t ht)) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule := by
    have hfin :
        (cfc (fun x : ℝ ↦ x ^ α)
          (gaussianDensityOp (standardGaussianState m₁ L₁ s hs))).nuclearENorm < ∞ :=
      TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
        (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr
          (cfc_rpow_gaussianDensityOp_mem_traceClass _ hα))
    exact ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hfin _
  have hU := opPetzRenyiRelativeEntropy_unitary_conj α U h_tc
  have hdis_ρ :
      conjCLM U (gaussianDensityOp (standardGaussianState m₁ L₁ s hs)) =
        gaussianDensityOp (standardGaussianState m_ρ L_ρ⁻¹ s hs) := by
    have hinv : L₂⁻¹ * L₁ = L_ρ⁻¹ := by
      dsimp only [L_ρ]
      rw [_root_.mul_inv_rev, inv_inv]
    dsimp only [U, m_ρ]
    rw [conjCLM_disentangle_gaussianDensityOp, disentangleGaussian_standardForm_left, hinv]
  have hdis_σ :
      conjCLM U (gaussianDensityOp (extendedStandardGaussianState m₂ L₂ t ht)) =
        prodThermalOp t := by
    dsimp only [U]
    rw [conjCLM_disentangle_gaussianDensityOp, disentangleGaussian_extendedStandardForm,
      gaussianDensityOp_extendedThermalDiag ht]
  rw [← hU, hdis_ρ, hdis_σ, opPetzRenyiRelativeEntropy_def]
  erw [operatorTrace_cfc_rpow_gaussianDensityOp_eq_extendedGaussianOverlapTrace
    hα hα1 hs ht m_ρ L_ρ]
  rw [RCLike.re_to_complex, Complex.ofReal_re,
    extendedGaussianPetzRenyi_eq_inv_sub_one_mul_log_overlap hα hα1 hs ht m_ρ L_ρ]

/-! ### 4. Main convergence theorem $\lim_{\alpha \to 1^-} S_\alpha = S$ (lines 578, 705–708) -/

private theorem eventually_Ioo_zero_one_nhdsLT_one :
    ∀ᶠ α : ℝ in 𝓝[<] 1, 0 < α ∧ α < 1 := by
  refine Filter.eventually_inf_principal.mpr ?_
  filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with α hα0 hα1
  exact ⟨hα0, hα1⟩

/-- **Main Operator Convergence Theorem of Section 6 (lines 578, 705–708)**: for any two $n$-mode
Gaussian states with finite inverse-temperature parameters $0 < s_k < \infty$ and
$0 < t_k < \infty$, the Fock-space operator Petz–Rényi relative entropy converges to the Umegaki
Gaussian relative entropy as $\alpha \to 1^-$. -/
theorem tendsto_opPetzRenyiRelativeEntropy_gaussianDensityOp_nhdsLT_one
    (m₁ m₂ : Fin n → ℂ) (L₁ L₂ : Matrix.symplecticGroup (Fin n) ℝ)
    {s t : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k) (ht : ∀ k : Fin n, 0 < t k) :
    Tendsto
      (fun α : ℝ ↦
        opPetzRenyiRelativeEntropy α
          (gaussianDensityOp (standardGaussianState m₁ L₁ s hs))
          (gaussianDensityOp (standardGaussianState m₂ L₂ t ht)))
      (𝓝[<] 1)
      (𝓝 (gaussianRelativeEntropy s t
        (symplecticAction ((L₂⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1) (m₁ - m₂))
        ((L₁⁻¹ * L₂).1ᵀ * thermalDiag s * (L₁⁻¹ * L₂).1))) := by
  refine (tendsto_gaussianPetzRenyi_nhdsLT_one hs ht _ _).congr' ?_
  filter_upwards [eventually_Ioo_zero_one_nhdsLT_one] with α ⟨hα0, hα1⟩
  exact (opPetzRenyiRelativeEntropy_gaussianDensityOp_eq hα0 hα1 m₁ m₂ L₁ L₂ hs ht).symm

/-- **Vacuum-mode operator divergence (Section 6, line 548)**: when $0 < s_k < \infty$,
$0 < t_k \le \infty$, and the reference Gaussian state $\sigma$ has at least one vacuum mode
($\exists k,\, t_k = \infty$), the Fock-space operator Petz–Rényi relative entropy diverges to
$+\infty$ as $\alpha \to 1^-$. -/
theorem tendsto_opPetzRenyiRelativeEntropy_gaussianDensityOp_atTop_of_exists_top
    (m₁ m₂ : Fin n → ℂ) (L₁ L₂ : Matrix.symplecticGroup (Fin n) ℝ)
    {s : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k)
    {t : Fin n → EReal} (ht : ∀ k : Fin n, (0 : EReal) < t k)
    (ht_top : ∃ k : Fin n, t k = ⊤) :
    Tendsto
      (fun α : ℝ ↦
        opPetzRenyiRelativeEntropy α
          (gaussianDensityOp (standardGaussianState m₁ L₁ s hs))
          (gaussianDensityOp (extendedStandardGaussianState m₂ L₂ t ht)))
      (𝓝[<] 1) atTop := by
  let m_ρ : Fin n → ℂ := symplecticAction ((L₂⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1) (m₁ - m₂)
  let L_ρ : Matrix.symplecticGroup (Fin n) ℝ := L₁⁻¹ * L₂
  refine (tendsto_extendedGaussianPetzRenyi_atTop_of_exists_top hs ht ht_top m_ρ L_ρ).congr' ?_
  filter_upwards [eventually_Ioo_zero_one_nhdsLT_one] with α ⟨hα0, hα1⟩
  exact (opPetzRenyiRelativeEntropy_gaussianDensityOp_extended_eq hα0 hα1 m₁ m₂ L₁ L₂ hs ht).symm

/-- **Unified operator convergence/divergence in `EReal` (Section 6, lines 548, 578, 705–708)**:
for all $0 < s_k < \infty$ and $0 < t_k \le \infty$, the Fock-space operator Petz–Rényi relative
entropy converges in $\mathrm{EReal}$ to `extendedGaussianRelativeEntropy` as $\alpha \to 1^-$. -/
theorem tendsto_opPetzRenyiRelativeEntropy_gaussianDensityOp_nhdsLT_one_ereal
    (m₁ m₂ : Fin n → ℂ) (L₁ L₂ : Matrix.symplecticGroup (Fin n) ℝ)
    {s : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k)
    {t : Fin n → EReal} (ht : ∀ k : Fin n, (0 : EReal) < t k) :
    Tendsto
      (fun α : ℝ ↦
        (opPetzRenyiRelativeEntropy α
          (gaussianDensityOp (standardGaussianState m₁ L₁ s hs))
          (gaussianDensityOp (extendedStandardGaussianState m₂ L₂ t ht)) : EReal))
      (𝓝[<] 1)
      (𝓝 (extendedGaussianRelativeEntropy (fun k ↦ (s k : EReal)) t
        (symplecticAction ((L₂⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1) (m₁ - m₂))
        ((L₁⁻¹ * L₂).1ᵀ * thermalDiag s * (L₁⁻¹ * L₂).1))) := by
  refine (tendsto_extendedGaussianPetzRenyi_nhdsLT_one hs ht _ _).congr' ?_
  filter_upwards [eventually_Ioo_zero_one_nhdsLT_one] with α ⟨hα0, hα1⟩
  exact congrArg (fun x : ℝ ↦ (x : EReal))
    (opPetzRenyiRelativeEntropy_gaussianDensityOp_extended_eq hα0 hα1 m₁ m₂ L₁ L₂ hs ht).symm

/-- **Direct Operator Limit Equivalence (Section 6, lines 548, 578, 705–708)**: for every
finite-temperature Gaussian state $\rho$ ($0 < s_k < \infty$) and extended Gaussian state $\sigma$
($0 < t_k \le \infty$), the Fock-space operator Petz–Rényi relative entropy converges in
$\mathrm{EReal}$ directly to the operator Umegaki relative entropy
`opRelativeEntropy (gaussianDensityOp ρ) (gaussianDensityOp σ)` as $\alpha \to 1^-$. -/
theorem tendsto_opPetzRenyiRelativeEntropy_gaussianDensityOp_eq_opRelativeEntropy
    (m₁ m₂ : Fin n → ℂ) (L₁ L₂ : Matrix.symplecticGroup (Fin n) ℝ)
    {s : Fin n → ℝ} (hs : ∀ k : Fin n, 0 < s k)
    {t : Fin n → EReal} (ht : ∀ k : Fin n, (0 : EReal) < t k) :
    Tendsto
      (fun α : ℝ ↦
        (opPetzRenyiRelativeEntropy α
          (gaussianDensityOp (standardGaussianState m₁ L₁ s hs))
          (gaussianDensityOp (extendedStandardGaussianState m₂ L₂ t ht)) : EReal))
      (𝓝[<] 1)
      (𝓝 (opRelativeEntropy
          (gaussianDensityOp (standardGaussianState m₁ L₁ s hs))
          (gaussianDensityOp (extendedStandardGaussianState m₂ L₂ t ht)))) := by
  have hsE : ∀ k : Fin n, (0 : EReal) < (s k : EReal) := fun k ↦ EReal.coe_pos.mpr (hs k)
  have hstd :
      standardGaussianState m₁ L₁ s hs =
        extendedStandardGaussianState m₁ L₁ (fun k ↦ (s k : EReal)) hsE := by
    refine GaussianState.ext (by simp) ?_
    simp [standardGaussianState_cov, extendedStandardGaussianState_cov]
  have hcov :
      (disentangleGaussian m₂ L₂
          (extendedStandardGaussianState m₁ L₁ (fun k ↦ (s k : EReal)) hsE)).cov =
        (L₁⁻¹ * L₂).1ᵀ * thermalDiag s * (L₁⁻¹ * L₂).1 := by
    have hmul : (L₁⁻¹ * L₂).1 = (L₁⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1 * L₂.1 := rfl
    rw [disentangleGaussian_cov, extendedStandardGaussianState_cov, extendedThermalDiag_coe,
      hmul, transpose_mul]
    simp [Matrix.mul_assoc]
  have hmean :
      (disentangleGaussian m₂ L₂
          (extendedStandardGaussianState m₁ L₁ (fun k ↦ (s k : EReal)) hsE)).mean =
        symplecticAction ((L₂⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1) (m₁ - m₂) := by
    simp [disentangleGaussian_mean, extendedStandardGaussianState_mean]
  have hrel :
      opRelativeEntropy
          (gaussianDensityOp (standardGaussianState m₁ L₁ s hs))
          (gaussianDensityOp (extendedStandardGaussianState m₂ L₂ t ht)) =
        extendedGaussianRelativeEntropy (fun k ↦ (s k : EReal)) t
          (symplecticAction ((L₂⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).1) (m₁ - m₂))
          ((L₁⁻¹ * L₂).1ᵀ * thermalDiag s * (L₁⁻¹ * L₂).1) := by
    rw [hstd, opRelativeEntropy_gaussianDensityOp_extendedStandardForm_eq m₁ m₂ L₁ L₂ hsE ht,
      hmean, hcov]
  rw [hrel]
  exact tendsto_opPetzRenyiRelativeEntropy_gaussianDensityOp_nhdsLT_one_ereal m₁ m₂ L₁ L₂ hs ht

/-! ### 5. Counterexamples to the printed sign in Equation (6.1) -/

/-- **Equation (6.1) sign discrepancy witness (line 505)**: for $\alpha = 1/2$ and two distinct
1-mode Gaussian density operators on `BosonFockSpace 1`, the printed Equation (6.1) formula
$-\frac{1}{\alpha - 1}\log\mathrm{Tr}(\rho^\alpha \sigma^{1-\alpha})$ is strictly negative,
whereas `opPetzRenyiRelativeEntropy α ρ σ` (matching Eq. 6.12–6.16 and lines 705–708) is
strictly positive. -/
theorem exists_opPetzRenyiRelativeEntropy_eq_6_1_printed_ne :
    ∃ (α : ℝ) (ρ σ : BosonFockSpace 1 →L[ℂ] BosonFockSpace 1),
      0 < α ∧ α < 1 ∧ IsDensityOp ρ ∧ IsDensityOp σ ∧
      -(1 / (α - 1)) *
          Real.log (RCLike.re (cfc (fun x : ℝ ↦ x ^ α) ρ ∘L
            cfc (fun x : ℝ ↦ x ^ (1 - α)) σ).operatorTrace) < 0 ∧
      0 < opPetzRenyiRelativeEntropy α ρ σ := by
  let s : Fin 1 → ℝ := fun _ ↦ 1
  have hs : ∀ k : Fin 1, 0 < s k := fun _ ↦ one_pos
  let m : Fin 1 → ℂ := fun _ ↦ 1
  let ρ0 : GaussianState 1 := standardGaussianState m 1 s hs
  let σ0 : GaussianState 1 := standardGaussianState 0 1 s hs
  refine ⟨1 / 2, gaussianDensityOp ρ0, gaussianDensityOp σ0, by norm_num, by norm_num,
    isDensityOp_gaussianDensityOp ρ0, isDensityOp_gaussianDensityOp σ0, ?_⟩
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hσ0_op : gaussianDensityOp σ0 = prodThermalOp (fun k ↦ (s k : EReal)) := by
    have hσ0_eq : σ0 = ⟨0, thermalDiag s, isGaussianCovariance_thermalDiag hs⟩ := by
      ext : 1 <;> simp [σ0, standardGaussianState_mean, standardGaussianState_cov]
    rw [hσ0_eq, gaussianDensityOp_thermalDiag hs]
  have hρ0_op : gaussianDensityOp ρ0 =
      gaussianDensityOp
        (standardGaussianState m (1 : Matrix.symplecticGroup (Fin 1) ℝ)⁻¹ s hs) := by
    dsimp only [ρ0]
    rw [inv_one]
  have htr_val :
      RCLike.re (cfc (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (gaussianDensityOp ρ0) ∘L
          cfc (fun x : ℝ ↦ x ^ (1 - (1 / 2 : ℝ))) (gaussianDensityOp σ0)).operatorTrace =
        gaussianOverlapTrace (1 / 2) s s m 1 := by
    rw [hρ0_op, hσ0_op,
      operatorTrace_cfc_rpow_gaussianDensityOp_eq_gaussianOverlapTrace hα hα1 hs hs m 1,
      RCLike.re_to_complex, Complex.ofReal_re]
  have h0_overlap : gaussianOverlapTrace (1 / 2) s s 0 1 = 1 := by
    have htr0 := operatorTrace_cfc_rpow_gaussianDensityOp_eq_gaussianOverlapTrace
      hα hα1 hs hs (0 : Fin 1 → ℂ) 1
    have h0_op : gaussianDensityOp (standardGaussianState (0 : Fin 1 → ℂ) 1⁻¹ s hs) =
        prodThermalOp (fun k ↦ (s k : EReal)) := by
      have h0_eq : standardGaussianState (0 : Fin 1 → ℂ) 1⁻¹ s hs =
          ⟨0, thermalDiag s, isGaussianCovariance_thermalDiag hs⟩ := by
        ext : 1 <;> simp [standardGaussianState_mean, standardGaussianState_cov]
      rw [h0_eq, gaussianDensityOp_thermalDiag hs]
    have hmul_cfc :
        cfc (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (prodThermalOp (fun k ↦ (s k : EReal))) ∘L
            cfc (fun x : ℝ ↦ x ^ (1 - (1 / 2 : ℝ))) (prodThermalOp (fun k ↦ (s k : EReal))) =
          prodThermalOp (fun k ↦ (s k : EReal)) := by
      let σop := prodThermalOp (fun k ↦ (s k : EReal))
      have hpos : σop.IsPositive :=
        (isDensityOp_prodThermalOp fun k ↦ EReal.coe_pos.mpr (hs k)).isPositive
      have h0 : 0 ≤ σop := ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos
      have hspec : ∀ x ∈ spectrum ℝ σop, 0 ≤ x :=
        (StarOrderedRing.nonneg_iff_spectrum_nonneg σop hpos.isSelfAdjoint).mp h0
      have hmul : cfc (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) σop ∘L
            cfc (fun x : ℝ ↦ x ^ (1 - (1 / 2 : ℝ))) σop =
          cfc (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * x ^ (1 - (1 / 2 : ℝ))) σop := by
        change cfc (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) σop *
            cfc (fun x : ℝ ↦ x ^ (1 - (1 / 2 : ℝ))) σop = _
        exact (cfc_mul (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (fun x : ℝ ↦ x ^ (1 - (1 / 2 : ℝ))) σop
          (Real.continuous_rpow_const (by norm_num)).continuousOn
          (Real.continuous_rpow_const (by norm_num)).continuousOn).symm
      rw [hmul]
      have hcongr : cfc (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * x ^ (1 - (1 / 2 : ℝ))) σop =
          cfc (fun x : ℝ ↦ x) σop := by
        refine cfc_congr fun x hx ↦ ?_
        rcases eq_or_lt_of_le (hspec x hx) with rfl | hx_pos
        · simp
        · rw [← Real.rpow_add hx_pos]
          norm_num
      rw [hcongr, cfc_id' ℝ σop hpos.isSelfAdjoint]
    rw [h0_op, hmul_cfc, operatorTrace_prodThermalOp fun k ↦ EReal.coe_pos.mpr (hs k)] at htr0
    exact Complex.ofReal_inj.mp htr0.symm
  have hlt1 : gaussianOverlapTrace (1 / 2) s s m 1 < 1 := by
    have hlt0 :
        gaussianOverlapTrace (1 / 2) s s m 1 < gaussianOverlapTrace (1 / 2) s s 0 1 := by
      have hpd : ((petzRenyiCovSum (1 / 2) s s 1)⁻¹).PosDef :=
        (posDef_petzRenyiCovSum hα hα1 hs hs 1).inv
      have hne : tildeMean m ≠ 0 := by
        intro h
        have := congrFun h (Sum.inr 0)
        simp [m] at this
      have hquad_pos : 0 < dotProduct (tildeMean m)
          ((petzRenyiCovSum (1 / 2) s s 1)⁻¹.mulVec (tildeMean m)) := by
        simpa using hpd.dotProduct_mulVec_pos hne
      have hexp_lt :
          Real.exp (-dotProduct (tildeMean m)
              ((petzRenyiCovSum (1 / 2) s s 1)⁻¹.mulVec (tildeMean m))) <
            Real.exp (-dotProduct (tildeMean (0 : Fin 1 → ℂ))
              ((petzRenyiCovSum (1 / 2) s s 1)⁻¹.mulVec (tildeMean (0 : Fin 1 → ℂ)))) := by
        have hz : tildeMean (0 : Fin 1 → ℂ) = 0 := by ext (k | k) <;> simp
        rw [hz, Matrix.mulVec_zero, dotProduct_zero, neg_zero, Real.exp_zero, Real.exp_lt_one_iff]
        linarith
      have hpref_pos :
          0 < (thermalNormProd s ^ (1 / 2 : ℝ) / thermalNormProd (fun k ↦ (1 / 2 : ℝ) * s k)) *
            (thermalNormProd s ^ (1 - (1 / 2 : ℝ)) /
              thermalNormProd (fun k ↦ (1 - (1 / 2 : ℝ)) * s k)) :=
        mul_pos
          (div_pos (Real.rpow_pos_of_pos (thermalNormProd_pos hs) _)
            (thermalNormProd_pos fun k ↦ mul_pos hα (hs k)))
          (div_pos (Real.rpow_pos_of_pos (thermalNormProd_pos hs) _)
            (thermalNormProd_pos fun k ↦ mul_pos (sub_pos.mpr hα1) (hs k)))
      have hsqrt_pos : 0 < Real.sqrt (petzRenyiCovSum (1 / 2) s s 1).det :=
        Real.sqrt_pos.mpr (det_petzRenyiCovSum_pos hα hα1 hs hs 1)
      rw [gaussianOverlapTrace_def, gaussianOverlapTrace_def]
      exact mul_lt_mul_of_pos_left ((div_lt_div_iff_of_pos_right hsqrt_pos).mpr hexp_lt) hpref_pos
    exact hlt0.trans_eq h0_overlap
  have hlog_neg : Real.log (gaussianOverlapTrace (1 / 2) s s m 1) < 0 :=
    Real.log_neg (gaussianOverlapTrace_pos hα hα1 hs hs m 1) hlt1
  constructor
  · rw [htr_val]
    nlinarith
  · rw [opPetzRenyiRelativeEntropy_def]
    erw [htr_val]
    nlinarith

/-- **Matrix-level witness for the Equation (6.1) stray minus sign (line 505)**: for
$\alpha = 1/2$ and two distinct $2 \times 2$ density matrices $\rho, \sigma$, the printed Equation
(6.1) formula $-\frac{1}{\alpha - 1}\log\mathrm{Tr}(\rho^\alpha \sigma^{1-\alpha})$ is strictly
negative, whereas `matrixPetzRenyiRelativeEntropy α ρ σ` (matching Eq. 6.12–6.16) is strictly
positive. -/
theorem exists_matrixPetzRenyiRelativeEntropy_eq_6_1_printed_ne :
    ∃ (α : ℝ) (ρ σ : Matrix (Fin 2) (Fin 2) ℂ),
      0 < α ∧ α < 1 ∧ ρ.PosSemidef ∧ σ.PosSemidef ∧ ρ.trace = 1 ∧ σ.trace = 1 ∧
      -(1 / (α - 1)) *
          Real.log (RCLike.re (cfc (fun x : ℝ ↦ x ^ α) ρ *
            cfc (fun x : ℝ ↦ x ^ (1 - α)) σ).trace) < 0 ∧
      0 < matrixPetzRenyiRelativeEntropy α ρ σ := by
  let d : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal d
  let σ : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hρ_psd : ρ.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by
    dsimp only [d]; split_ifs <;> norm_num
  have hσ_psd : σ.PosSemidef :=
    Matrix.PosSemidef.one.smul
      (by simp only [Complex.zero_le_real]; norm_num : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ))
  have hρ_tr : ρ.trace = 1 := by simp [ρ, d, Matrix.trace]
  have hσ_tr : σ.trace = 1 := by simp [σ, Matrix.trace]
  have hρ_idem : IsIdempotentElem ρ := by
    rw [IsIdempotentElem]
    change ρ * ρ = ρ
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; dsimp only [d]; split_ifs <;> simp
  have hcfc_ρ : cfc (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) ρ = ρ := by
    have hsub : spectrum ℝ ρ ⊆ ({0, 1} : Set ℝ) := IsIdempotentElem.spectrum_subset ℝ hρ_idem
    have hcongr : cfc (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) ρ = cfc (fun x : ℝ ↦ x) ρ := by
      refine cfc_congr fun x hx ↦ ?_
      rcases hsub hx with rfl | rfl
      · simp
      · simp
    exact hcongr.trans (cfc_id' ℝ ρ hρ_psd.isHermitian)
  have hcfc_σ : cfc (fun x : ℝ ↦ x ^ (1 - (1 / 2 : ℝ))) σ =
      (((1 / 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hσ_alg : σ = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (1 / 2) := by
      simp [σ, Algebra.algebraMap_eq_smul_one]
    rw [hσ_alg, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
    norm_num
  have htr_val :
      RCLike.re (cfc (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) ρ *
          cfc (fun x : ℝ ↦ x ^ (1 - (1 / 2 : ℝ))) σ).trace =
        (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hcfc_ρ, hcfc_σ, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hρ_tr,
      smul_eq_mul, mul_one, RCLike.re_to_complex, Complex.ofReal_re]
  have hpow_pos : 0 < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow_lt : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) < 1 := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hlog : Real.log ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) < 0 := Real.log_neg hpow_pos hpow_lt
  refine ⟨1 / 2, ρ, σ, by norm_num, by norm_num, hρ_psd, hσ_psd, hρ_tr, hσ_tr, ?_, ?_⟩
  · rw [htr_val]
    linarith
  · rw [matrixPetzRenyiRelativeEntropy_def, htr_val]
    linarith

/-- **Non-vacuity sanity check**: there exist two genuinely coupled, displaced, non-uniform 2-mode
quantum Gaussian states $\rho, \sigma$ ($\rho$'s cross-mode covariance is nonzero,
$\mathbf{m}_1 \ne \mathbf{m}_2$, and $s_0 \ne s_1$) such that the operator Petz–Rényi relative
entropy converges as $\alpha \to 1^-$ to a strictly positive finite limit $L > 0$. -/
theorem exists_twoMode_entangled_tendsto_opPetzRenyi_pos :
    ∃ (ρ σ : GaussianState 2) (L : ℝ),
      ρ.cov (Sum.inl 0) (Sum.inr 1) ≠ 0 ∧ ρ.mean ≠ σ.mean ∧ 0 < L ∧
        Tendsto (fun α : ℝ ↦ opPetzRenyiRelativeEntropy α
          (gaussianDensityOp ρ) (gaussianDensityOp σ)) (𝓝[<] 1) (𝓝 L) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hQ : Q.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  let L₁ : Matrix.symplecticGroup (Fin 2) ℝ :=
    ⟨Matrix.fromBlocks 1 0 Q 1, lowerShear_mem_symplecticGroup hQ⟩
  let s : Fin 2 → ℝ := ![1, 2]
  have hs : ∀ k : Fin 2, 0 < s k := fun k ↦ by fin_cases k <;> simp [s]
  let m₁ : Fin 2 → ℂ := ![1, Complex.I]
  let ρ : GaussianState 2 := standardGaussianState m₁ L₁ s hs
  let σ : GaussianState 2 := standardGaussianState 0 1 s hs
  have hL₁_inv : (L₁⁻¹ : Matrix.symplecticGroup (Fin 2) ℝ).1 =
      Matrix.fromBlocks 1 0 (-Q) 1 := by
    have hmul : (⟨Matrix.fromBlocks 1 0 (-Q) 1, lowerShear_mem_symplecticGroup hQ.neg⟩ :
        Matrix.symplecticGroup (Fin 2) ℝ) * L₁ = 1 := by
      ext (i | i) (j | j) <;> simp [L₁, Matrix.fromBlocks_multiply]
    have heq : (L₁⁻¹ : Matrix.symplecticGroup (Fin 2) ℝ) =
        ⟨Matrix.fromBlocks 1 0 (-Q) 1, lowerShear_mem_symplecticGroup hQ.neg⟩ := by
      apply mul_right_cancel (b := L₁); rw [inv_mul_cancel, hmul]
    exact congrArg Subtype.val heq
  have hL₁_inv_T : ((L₁⁻¹ : Matrix.symplecticGroup (Fin 2) ℝ).1)ᵀ =
      Matrix.fromBlocks 1 (-Q) 0 1 := by
    rw [hL₁_inv, Matrix.fromBlocks_transpose, transpose_one, transpose_zero, hQ.neg.eq]
  have hcov_mul : ρ.cov =
      Matrix.fromBlocks (thermalDiag0 s + (-Q) * thermalDiag0 s * (-Q)) ((-Q) * thermalDiag0 s)
        (thermalDiag0 s * (-Q)) (thermalDiag0 s) := by
    rw [standardGaussianState_cov, hL₁_inv_T, hL₁_inv, thermalDiag_def,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  have hc0 : 1 / 2 < cothHalf (s 0) := one_half_lt_cothHalf (hs 0)
  have hc1 : 1 / 2 < cothHalf (s 1) := one_half_lt_cothHalf (hs 1)
  have hcross : ρ.cov (Sum.inl 0) (Sum.inr 1) ≠ 0 := by
    rw [hcov_mul, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, Fin.sum_univ_two]
    simp [Q, thermalDiag0_def]; linarith
  have hmean : ρ.mean ≠ σ.mean := by
    intro h
    have h0 := congrFun h 0
    simp [ρ, σ, m₁] at h0
  let m_ρ : Fin 2 → ℂ := symplecticAction (((1 : Matrix.symplecticGroup (Fin 2) ℝ)⁻¹).1) (m₁ - 0)
  let C_ρ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    (L₁⁻¹ * 1).1ᵀ * thermalDiag s * (L₁⁻¹ * 1).1
  have hm_ρ : m_ρ = m₁ := by ext k; simp [m_ρ]
  have hC_ρ : C_ρ = ρ.cov := by simp [C_ρ, ρ, standardGaussianState_cov]
  have hcancel {r : ℝ} (hr : 0 < r) :
      -Real.binEntropy (Real.exp (-r)) / (1 - Real.exp (-r)) - Real.log (1 - Real.exp (-r)) +
        (r / 2) * (2 * cothHalf r - 1) = 0 := by
    have hne : 1 - Real.exp (-r) ≠ 0 := (one_sub_exp_neg_pos hr).ne'
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      cothHalf_def, Real.log_exp]
    field_simp [hne]; ring
  have htr0 : (marginalCov C_ρ 0).trace = 2 * cothHalf (s 0) + cothHalf (s 1) := by
    rw [hC_ρ, trace_marginalCov, hcov_mul]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]
    simp [Q, thermalDiag0_def]; ring
  have htr1 : (marginalCov C_ρ 1).trace = 2 * cothHalf (s 1) + cothHalf (s 0) := by
    rw [hC_ρ, trace_marginalCov, hcov_mul]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]
    simp [Q, thermalDiag0_def]; ring
  have hterm (k : Fin 2) :
      -Real.binEntropy (Real.exp (-s k)) / (1 - Real.exp (-s k)) -
          Real.log (1 - Real.exp (-s k)) +
          (s k / 2) * ((marginalCov C_ρ k).trace + 2 * Complex.normSq (m_ρ k) - 1) =
        (s k / 2) * ((marginalCov C_ρ k).trace - 2 * cothHalf (s k) +
          2 * Complex.normSq (m_ρ k)) := by
    have hc := hcancel (hs k)
    linarith
  have hm0 : Complex.normSq (m_ρ 0) = 1 := by simp [hm_ρ, m₁]
  have hm1 : Complex.normSq (m_ρ 1) = 1 := by simp [hm_ρ, m₁]
  have hL_pos : 0 < gaussianRelativeEntropy s s m_ρ C_ρ := by
    rw [gaussianRelativeEntropy_def, Fin.sum_univ_two, hterm 0, hterm 1, htr0, htr1, hm0, hm1]
    have h0 : 0 < s 0 := hs 0
    have h1 : 0 < s 1 := hs 1
    nlinarith
  refine ⟨ρ, σ, gaussianRelativeEntropy s s m_ρ C_ρ, hcross, hmean, hL_pos, ?_⟩
  exact tendsto_opPetzRenyiRelativeEntropy_gaussianDensityOp_nhdsLT_one m₁ 0 L₁ 1 hs hs

end Papers.arxiv_2102_06708
