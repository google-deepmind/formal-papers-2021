module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bartosz Regula, "Tight constraints on probabilistic convertibility of quantum states",
arXiv:2112.11321 (v4), https://arxiv.org/abs/2112.11321 (Quantum 6, 817 (2022),
DOI: 10.22331/q-2022-09-22-817). Original paper copyright (c) 2021 Bartosz Regula, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2112_11321.Channels
public import Papers.arxiv_2112_11321.Monotones
public import Papers.arxiv_2112_11321.Operations
public import Papers.arxiv_2112_11321.RobustnessDuality
public import Papers.arxiv_2112_11321.TradeoffProb
public import TauCeti.Analysis.Matrix.Order

import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Topology.Instances.Matrix

/-!
# Trade-offs in Approximate Probabilistic Resource Distillation (`arXiv:2112.11321v4`)

Formalization of Section 5.2 (Theorem 20 and Propositions 21–22) of Bartosz Regula,
*"Tight constraints on probabilistic convertibility of quantum states"* (`arXiv:2112.11321v4`,
<https://arxiv.org/abs/2112.11321>), proving general upper/lower bounds and golden-state equalities
for the trade-off between success probability `P(ρ → φ, ε)` and error `E(ρ → φ, p)` in approximate
probabilistic distillation under maximal resource-non-generating operations, under standard Lean
axioms.

## Main declarations (`namespace Papers.arxiv_2112_11321`)

- **Trade-off quantities**: `maxDistillProb`, `minDistillError`.
- **Conic optimization programs**: `approxProbProgram`, `approxProbProgramAff`,
  `approxProbProgramAffEq`, `fidelityProgram`, `fidelityProgramAff`, together with zero-error
  reductions `approxProbProgram_zero_eq_probProgram`, `approxProbProgramAff_zero_eq_probProgramAff`,
  and the relaxation equivalence `approxProbProgram_eq_sSup_ge`.
- **Upper bounds (Proposition 21)**: `maxDistillProb_le_approxProbProgram`,
  `maxDistillProb_le_approxProbProgramAff`, `one_sub_minDistillError_le_fidelityProgram`,
  `one_sub_minDistillError_le_fidelityProgramAff`.
- **Lower bounds (Proposition 22)**: `approxProbProgram_le_maxDistillProb`,
  `approxProbProgramAff_le_maxDistillProb`, `approxProbProgramAffEq_le_maxDistillProb`,
  `fidelityProgram_le_one_sub_minDistillError`, `fidelityProgramAff_le_one_sub_minDistillError`.
- **Main trade-off bounds & golden-state equalities (Theorem 20)**: `distill_tradeoff_bounds`,
  `distill_tradeoff_eq_of_isMax_stdRobustness`, `distill_tradeoff_eq_of_isMax_affineOverlap`.

## Source correspondence

- `probabilistic_long_quantum.tex`, Section 5.2 (lines 1525–1670):
  - Theorem 20 (`\label{thm:prob_ve_bounds}`, lines 1568–1588): `distill_tradeoff_bounds`,
    `distill_tradeoff_eq_of_isMax_stdRobustness`, `distill_tradeoff_eq_of_isMax_affineOverlap`.
  - Proposition 21 (unlabelled, lines 1614–1622): upper bounds via `approxProbProgram`,
    `approxProbProgramAff`, `fidelityProgram`, and `fidelityProgramAff`.
  - Proposition 22 (unlabelled, lines 1640–1648): lower bounds via the same four programs.

## Formalization Notes

See `README.md#formalization-notes` Items 1 and 3 (`robustness F_out φ < ⊤` on golden-state
equalities in Theorem 20, and the inequality constraint `(1 - ε) ⟨Z, ρ⟩ ≤ ⟨W, ρ⟩` in
`approxProbProgramAff` for Theorem 20 and Proposition 21).
-/

@[expose] public section

noncomputable section

open Filter Topology
open Matrix (hermTraceInner)
open scoped ComplexOrder CStarAlgebra ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2112_11321

/-! ### Private Helpers -/

section Helpers

private lemma trace_re_eq_one {m : Type*} [Fintype m] {ρ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) : ρ.trace.re = 1 := hρ.re_trace

private lemma hermTraceInner_one_left {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    hermTraceInner 1 X = X.trace.re := by rw [Matrix.hermTraceInner_def, Matrix.one_mul]

private lemma hermTraceInner_smul_one_eq {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (p : ℝ) :
    hermTraceInner (p • (1 : Matrix m m ℂ)) ρ = p := by
  rw [Matrix.hermTraceInner_smul_left, hermTraceInner_one_left, trace_re_eq_one hρ, mul_one]

private lemma hermTraceInner_le_of_le_left {m : Type*} [Fintype m] {A B X : Matrix m m ℂ}
    (hAB : A ≤ B) (hX : X.PosSemidef) : hermTraceInner A X ≤ hermTraceInner B X := by
  have h := (Matrix.le_iff.mp hAB).hermTraceInner_nonneg hX
  rw [Matrix.hermTraceInner_sub_left] at h; linarith

private lemma hermTraceInner_hsAdjoint_cp {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (Φ : Matrix m m ℂ →CP Matrix n n ℂ) (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    hermTraceInner (hsAdjoint Φ.toLinearMap Y) X = hermTraceInner Y (Φ X) := by
  rw [Matrix.hermTraceInner_def, trace_mul_hsAdjoint, Matrix.hermTraceInner_def]; rfl

private lemma continuous_hermTraceInner_left {m : Type*} [Fintype m] (B : Matrix m m ℂ) :
    Continuous (fun A : Matrix m m ℂ ↦ hermTraceInner A B) :=
  LinearMap.continuous_of_finiteDimensional
    ⟨⟨fun A ↦ hermTraceInner A B, fun A₁ A₂ ↦ Matrix.hermTraceInner_add_left A₁ A₂ B⟩,
      fun r A ↦ Matrix.hermTraceInner_smul_left r A B⟩

private def choiEval {m n : Type*} [Fintype m]
    (J : Matrix (m × n) (m × n) ℂ) (X : Matrix m m ℂ) : Matrix n n ℂ :=
  fun a b ↦ ∑ i : m, ∑ j : m, X i j * J (i, a) (j, b)

private lemma choiEval_choiMatrix {m n : Type*} [Fintype m] [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (X : Matrix m m ℂ) :
    choiEval (choiMatrix Φ) X = Φ X := by
  have hX : X = ∑ i : m, ∑ j : m, X i j • Matrix.single i j 1 := by
    ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  ext a b; conv_rhs => rw [hX]
  simp only [choiEval, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    choiMatrix_apply]

private lemma continuous_choiEval {m n : Type*} [Fintype m] (X : Matrix m m ℂ) :
    Continuous (fun J : Matrix (m × n) (m × n) ℂ ↦ choiEval J X) :=
  continuous_pi fun a ↦ continuous_pi fun b ↦ continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul ((continuous_apply (j, b)).comp (continuous_apply (i, a)))

private lemma exists_cp_add {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ₁ Φ₂ : Matrix m m ℂ →CP Matrix n n ℂ) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, ∀ X, Φ X = Φ₁ X + Φ₂ X := by
  refine ⟨⟨Φ₁.toLinearMap + Φ₂.toLinearMap, fun k M hM ↦ ?_⟩, fun _ ↦ rfl⟩
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro x
  have h (Ψ : Matrix m m ℂ →CP Matrix n n ℂ) := Matrix.nonneg_iff_posSemidef.mp
    (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (Ψ.map_cstarMatrix_nonneg' k M hM) x)
  rw [Matrix.nonneg_iff_posSemidef, show (∑ i, ∑ j, star (x i) *
        (M.map (Φ₁.toLinearMap + Φ₂.toLinearMap)) i j * x j) =
      (∑ i, ∑ j, star (x i) * (M.map Φ₁.toLinearMap) i j * x j) +
      (∑ i, ∑ j, star (x i) * (M.map Φ₂.toLinearMap) i j * x j) by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      change star (x i) * (Φ₁ (M i j) + Φ₂ (M i j)) * x j = _
      rw [Matrix.mul_add, Matrix.add_mul]; rfl]
  exact (h Φ₁).add (h Φ₂)

private lemma isFreeOp_of_mapsTo_freeCone {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : ∀ σ ∈ F_in, σ.IsDensityMatrix) (hF_out : ∀ σ ∈ F_out, σ.IsDensityMatrix)
    {Φ : Matrix m m ℂ →CP Matrix n n ℂ} (hCPTNI : IsCPTNI Φ)
    (hmaps : ∀ σ ∈ F_in, Φ σ ∈ freeCone F_out) : IsFreeOp F_in F_out Φ :=
  isFreeOp_iff.mpr ⟨hCPTNI, fun σ hσ ↦ by
    obtain ⟨c, hc, σ', hσ', heq⟩ := mem_freeCone_iff.mp (hmaps σ hσ)
    have htr : (Φ σ).trace.re = c := by
      rw [heq, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
        trace_re_eq_one (hF_out σ' hσ'), mul_one]
    have hle := hCPTNI.le_trace_of_posSemidef (hF_in σ hσ).posSemidef
    have htr1 := trace_re_eq_one (hF_in σ hσ)
    exact ⟨σ', hσ', c, hc, by linarith, heq⟩⟩

private lemma exists_freeOp_const {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out) {σ₀ : Matrix n n ℂ}
    (hσ₀ : σ₀ ∈ F_out) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧
      ∀ X : Matrix m m ℂ, X.IsDensityMatrix → Φ X = p • σ₀ := by
  have hσ₀_dm := hF_out.isDensityMatrix hσ₀
  let Φ := measurePrepareCP (p • (1 : Matrix m m ℂ)) σ₀ (Matrix.PosSemidef.one.smul hp0)
    hσ₀_dm.posSemidef
  have hΦ (X : Matrix m m ℂ) (hX : X.IsHermitian) : Φ X = (p * X.trace.re) • σ₀ := by
    rw [measurePrepareCP_hermitian_apply _ _ _ _ hX, Matrix.hermTraceInner_smul_left,
      hermTraceInner_one_left]
  refine ⟨Φ, isFreeOp_of_mapsTo_freeCone hF_in.1 hF_out.1 (isCPTNI_iff.mpr fun X hX ↦ ?_)
    fun σ hσ ↦ ?_, fun X hX ↦ by rw [hΦ X hX.isHermitian, trace_re_eq_one hX, mul_one]⟩
  · rw [hΦ X hX.isHermitian, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
      trace_re_eq_one hσ₀_dm, mul_one]
    have htr : 0 ≤ X.trace.re := by
      simpa [Matrix.hermTraceInner_def] using hX.hermTraceInner_nonneg Matrix.PosSemidef.one
    nlinarith
  · rw [hΦ σ (hF_in.isDensityMatrix hσ).isHermitian, trace_re_eq_one (hF_in.isDensityMatrix hσ),
      mul_one]; exact mem_freeCone_iff.mpr ⟨p, hp0, σ₀, hσ₀, rfl⟩

private lemma mem_of_robustness_eq_one {m : Type*} [Fintype m] {F : Set (Matrix m m ℂ)}
    (hF : IsResourceSet F) (hne : F.Nonempty) {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix)
    (hrob : robustness F ρ = 1) : ρ ∈ F := by
  obtain ⟨σ, hσ, heq⟩ := exists_robustness_eq hF.1 hF.2 hne ρ
  obtain ⟨c, hc_nn, hceq, hle⟩ :=
    exists_le_of_rMax_lt_top (by rw [← heq, hrob]; exact ENNReal.one_lt_top)
  rw [(ENNReal.ofReal_eq_ofReal_iff hc_nn zero_le_one).mp
    (by rw [hceq, ← heq, hrob, ENNReal.ofReal_one]), one_smul] at hle
  have hdiff0 : σ - ρ = 0 := by
    by_contra hne0; have hpos := (Matrix.le_iff.mp hle).re_trace_pos_of_ne_zero hne0
    rw [Matrix.trace_sub, map_sub, (hF.isDensityMatrix hσ).re_trace, hρ.re_trace, sub_self] at hpos
    exact lt_irrefl 0 hpos
  rwa [← sub_eq_zero.mp hdiff0]

private lemma toReal_gt_one_of_gt_one {x : ℝ≥0∞} (h1 : 1 < x) (htop : x < ⊤) :
    1 < x.toReal ∧ ENNReal.ofReal x.toReal = x := by
  have heq := ENNReal.ofReal_toReal htop.ne
  have hge1 : 1 ≤ x.toReal := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    (by rw [ENNReal.ofReal_one, heq]; exact h1.le)
  exact ⟨(ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans_le hge1)).mp
    (by rwa [ENNReal.ofReal_one, heq]), heq⟩

private lemma isDensityMatrix_scaled_diff {n : Type*} [Fintype n] {φ σ : Matrix n n ℂ}
    (hφ : φ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) {lam : ℝ} (hlam : 1 < lam)
    (hpsd : (lam • σ - φ).PosSemidef) : ((lam - 1)⁻¹ • (lam • σ - φ)).IsDensityMatrix := by
  have hlam1 : 0 < lam - 1 := sub_pos.mpr hlam
  refine Matrix.isDensityMatrix_iff.mpr ⟨hpsd.smul (inv_nonneg.mpr hlam1.le), ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, hσ.trace, hφ.trace,
    Complex.real_smul, Complex.real_smul, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hlam1.ne', Complex.ofReal_one]

private lemma smul_add_scaled_diff {n : Type*} {φ σ : Matrix n n ℂ} {lam a r : ℝ} (hlam : 1 < lam) :
    a • φ + ((lam - 1) * a + r) • ((lam - 1)⁻¹ • (lam • σ - φ)) =
      (a * lam) • σ + (r * (lam - 1)⁻¹) • (lam • σ - φ) := by
  have hne : lam - 1 ≠ 0 := (sub_pos.mpr hlam).ne'
  rw [add_smul, smul_smul, smul_smul, show (lam - 1) * a * (lam - 1)⁻¹ = a by field_simp [hne],
    smul_sub, smul_smul, ← add_assoc, add_sub_cancel, mul_comm a lam]

private lemma ofReal_le_inv_zero_mul {x y : ℝ} (h : x ≤ y) :
    ENNReal.ofReal x ≤ (0 : ℝ≥0∞)⁻¹ * ENNReal.ofReal y := by
  rw [ENNReal.inv_zero]; rcases eq_or_ne (ENNReal.ofReal y) 0 with h0 | hne
  · simp [nonpos_iff_eq_zero.mp ((ENNReal.ofReal_le_ofReal h).trans_eq h0)]
  · rw [ENNReal.top_mul hne]; exact le_top

private lemma inv_mul_ofReal_eq {t : ℝ≥0∞} (ht0 : t ≠ 0) (y : ℝ) :
    t⁻¹ * ENNReal.ofReal y = ENNReal.ofReal (t.toReal⁻¹ * y) := by
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg), ← ENNReal.toReal_inv,
    ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr ht0)]

private lemma smul_one_le_smul_one {m : Type*} [Finite m] [DecidableEq m] {a b : ℝ} (h : a ≤ b) :
    a • (1 : Matrix m m ℂ) ≤ b • (1 : Matrix m m ℂ) := by
  cases nonempty_fintype m; rw [Matrix.le_iff, ← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr h)

end Helpers

/-! ### 1. Approximate Distillation Probability and Error -/

section DistillQuantities
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Maximal success probability `P(ρ → φ, ε)` for approximate distillation of `φ` within error
`ε` under free operations `IsFreeOp F_in F_out`. -/
noncomputable def maxDistillProb (F_in : Set (Matrix m m ℂ)) (F_out : Set (Matrix n n ℂ))
    (ρ : Matrix m m ℂ) (φ : Matrix n n ℂ) (ε : ℝ) : ℝ :=
  sSup {p : ℝ | 0 ≤ p ∧ ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧
    ∃ τ : Matrix n n ℂ, τ.IsDensityMatrix ∧ Φ ρ = p • τ ∧ 1 - ε ≤ uhlmannFidelity τ φ}

/-- Definitional unfolding of `maxDistillProb`. -/
theorem maxDistillProb_def (F_in : Set (Matrix m m ℂ)) (F_out : Set (Matrix n n ℂ))
    (ρ : Matrix m m ℂ) (φ : Matrix n n ℂ) (ε : ℝ) :
    maxDistillProb F_in F_out ρ φ ε = sSup {p : ℝ | 0 ≤ p ∧ ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ,
      IsFreeOp F_in F_out Φ ∧ ∃ τ : Matrix n n ℂ, τ.IsDensityMatrix ∧
        Φ ρ = p • τ ∧ 1 - ε ≤ uhlmannFidelity τ φ} := rfl

/-- Minimal error `E(ρ → φ, p)` for approximate distillation of `φ` at success probability `p`
under free operations `IsFreeOp F_in F_out`. -/
noncomputable def minDistillError (F_in : Set (Matrix m m ℂ)) (F_out : Set (Matrix n n ℂ))
    (ρ : Matrix m m ℂ) (φ : Matrix n n ℂ) (p : ℝ) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ ε ≤ 1 ∧ ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧
    ∃ τ : Matrix n n ℂ, τ.IsDensityMatrix ∧ Φ ρ = p • τ ∧ 1 - ε ≤ uhlmannFidelity τ φ}

/-- Definitional unfolding of `minDistillError`. -/
theorem minDistillError_def (F_in : Set (Matrix m m ℂ)) (F_out : Set (Matrix n n ℂ))
    (ρ : Matrix m m ℂ) (φ : Matrix n n ℂ) (p : ℝ) :
    minDistillError F_in F_out ρ φ p = sInf {ε : ℝ | 0 ≤ ε ∧ ε ≤ 1 ∧
      ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧
        ∃ τ : Matrix n n ℂ, τ.IsDensityMatrix ∧ Φ ρ = p • τ ∧
          1 - ε ≤ uhlmannFidelity τ φ} := rfl

section
variable {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
variable {ρ : Matrix m m ℂ} {φ τ : Matrix n n ℂ} {ε p : ℝ}

private lemma prob_le_one_of_distill (hρ : ρ.IsDensityMatrix) (hτ : τ.IsDensityMatrix)
    {Φ : Matrix m m ℂ →CP Matrix n n ℂ} (hΦ : IsFreeOp F_in F_out Φ) (heq : Φ ρ = p • τ) :
    p ≤ 1 := by
  have hle := hΦ.isCPTNI.le_trace_of_posSemidef hρ.posSemidef
  rwa [heq, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, trace_re_eq_one hτ,
    mul_one, trace_re_eq_one hρ] at hle

/-- The maximal approximate distillation probability is always nonnegative. -/
theorem maxDistillProb_nonneg : 0 ≤ maxDistillProb F_in F_out ρ φ ε :=
  Real.sSup_nonneg fun _ hp ↦ hp.1

/-- For any input density matrix `ρ`, `maxDistillProb F_in F_out ρ φ ε ≤ 1`. -/
theorem maxDistillProb_le_one (hρ : ρ.IsDensityMatrix) : maxDistillProb F_in F_out ρ φ ε ≤ 1 :=
  Real.sSup_le (fun _ ⟨_, _, hΦ, _, hτ, heq, _⟩ ↦ prob_le_one_of_distill hρ hτ hΦ heq) zero_le_one

/-- Any free operation with `Φ(ρ) = p • τ` and `F(τ, φ) ≥ 1 - ε` lower-bounds `maxDistillProb`. -/
theorem le_maxDistillProb_of_isFreeOp (hρ : ρ.IsDensityMatrix) (hp : 0 ≤ p)
    {Φ : Matrix m m ℂ →CP Matrix n n ℂ} (hΦ : IsFreeOp F_in F_out Φ) (hτ : τ.IsDensityMatrix)
    (heq : Φ ρ = p • τ) (hfid : 1 - ε ≤ uhlmannFidelity τ φ) :
    p ≤ maxDistillProb F_in F_out ρ φ ε :=
  le_csSup ⟨1, fun _ ⟨_, _, hΨ, _, hτ', hΨeq, _⟩ ↦ prob_le_one_of_distill hρ hτ' hΨ hΨeq⟩
    ⟨hp, Φ, hΦ, τ, hτ, heq, hfid⟩

/-- Upper-bound characterization of `maxDistillProb` for nonnegative thresholds. -/
theorem maxDistillProb_le_iff (hρ : ρ.IsDensityMatrix) {a : ℝ} (ha : 0 ≤ a) :
    maxDistillProb F_in F_out ρ φ ε ≤ a ↔ ∀ p : ℝ, 0 ≤ p →
      (∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧
        ∃ τ : Matrix n n ℂ, τ.IsDensityMatrix ∧ Φ ρ = p • τ ∧
          1 - ε ≤ uhlmannFidelity τ φ) → p ≤ a :=
  ⟨fun h _ hp ⟨_, hΦ, _, hτ, heq, hfid⟩ ↦
    (le_maxDistillProb_of_isFreeOp hρ hp hΦ hτ heq hfid).trans h,
   fun h ↦ Real.sSup_le (fun p ⟨hp, hex⟩ ↦ h p hp hex) ha⟩

private lemma isCompact_choi_distill (hF_out : IsResourceSet F_out)
    {C₁ C₂ : (Matrix (m × n) (m × n) ℂ × Matrix n n ℂ) × ℝ → Prop}
    (h₁ : IsClosed {x | C₁ x}) (h₂ : IsClosed {x | C₂ x}) :
    IsCompact ((({J | ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧
      J = choiMatrix Φ.toLinearMap} ×ˢ {τ : Matrix n n ℂ | τ.IsDensityMatrix}) ×ˢ
        Set.Icc (0 : ℝ) 1) ∩ {x | C₁ x} ∩ {x | C₂ x}) :=
  ((((isCompact_choiMatrix_isFreeOp (F_in := F_in) hF_out).prod
    (isCompact_setOf_isDensityMatrix n)).prod isCompact_Icc).inter_right h₁).inter_right h₂

/-- Compactness attainment of `maxDistillProb F_in F_out ρ φ ε` for a pure target state `φ`. -/
theorem exists_maxDistillProb_eq (hF_out : IsResourceSet F_out) (hne : F_out.Nonempty)
    (hρ : ρ.IsDensityMatrix) (hφ : IsPureState φ) (hε0 : 0 ≤ ε) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧
      ∃ τ : Matrix n n ℂ, τ.IsDensityMatrix ∧
        Φ ρ = maxDistillProb F_in F_out ρ φ ε • τ ∧ 1 - ε ≤ uhlmannFidelity τ φ := by
  have hK := isCompact_choi_distill (F_in := F_in) hF_out
    (isClosed_eq ((continuous_choiEval ρ).comp (continuous_fst.comp continuous_fst))
      (continuous_snd.smul (continuous_snd.comp continuous_fst)))
    (isClosed_le (continuous_const (y := 1 - ε))
      ((continuous_hermTraceInner_left φ).comp (continuous_snd.comp continuous_fst)))
  obtain ⟨Φ₀, hΦ₀, hΦ₀_zero⟩ := IsFreeOp.zero (F_in := F_in) (F_out := F_out) hne
  obtain ⟨⟨⟨J₀, τ₀⟩, p₀⟩, ⟨⟨⟨⟨⟨Φ, hΦ, hJ₀⟩, hτ₀⟩, hp₀⟩, heval₀⟩, hfid₀⟩, hmax⟩ :=
    hK.exists_isMaxOn ⟨((choiMatrix Φ₀.toLinearMap, φ), 0),
      ⟨⟨⟨⟨Φ₀, hΦ₀, rfl⟩, hφ.isDensityMatrix⟩, ⟨le_rfl, zero_le_one⟩⟩, by
        change choiEval (choiMatrix Φ₀.toLinearMap) ρ = (0 : ℝ) • φ
        rw [choiEval_choiMatrix]; change Φ₀ ρ = (0 : ℝ) • φ; rw [hΦ₀_zero, zero_smul]⟩, by
        change 1 - ε ≤ hermTraceInner φ φ
        rw [← hφ.uhlmannFidelity_right hφ.posSemidef, uhlmannFidelity_self hφ.isDensityMatrix]
        linarith⟩ continuous_snd.continuousOn
  dsimp only at hJ₀ hτ₀ hp₀ heval₀ hfid₀
  have hΦρ : Φ ρ = p₀ • τ₀ := by
    change choiEval J₀ ρ = p₀ • τ₀ at heval₀; rwa [hJ₀, choiEval_choiMatrix] at heval₀
  have hfid : 1 - ε ≤ uhlmannFidelity τ₀ φ := by rwa [hφ.uhlmannFidelity_right hτ₀.posSemidef]
  have hp₀_eq : p₀ = maxDistillProb F_in F_out ρ φ ε := le_antisymm
    (le_maxDistillProb_of_isFreeOp hρ hp₀.1 hΦ hτ₀ hΦρ hfid)
    ((maxDistillProb_le_iff hρ hp₀.1).mpr fun p hp ⟨Ψ, hΨ, τ, hτ, hΨρ, hfid'⟩ ↦
      hmax (a := ((choiMatrix Ψ.toLinearMap, τ), p))
        ⟨⟨⟨⟨⟨Ψ, hΨ, rfl⟩, hτ⟩, ⟨hp, prob_le_one_of_distill hρ hτ hΨ hΨρ⟩⟩, by
          change choiEval (choiMatrix Ψ.toLinearMap) ρ = p • τ; rwa [choiEval_choiMatrix]⟩, by
          change 1 - ε ≤ hermTraceInner τ φ; rwa [← hφ.uhlmannFidelity_right hτ.posSemidef]⟩)
  exact ⟨Φ, hΦ, τ₀, hτ₀, hp₀_eq ▸ hΦρ, hfid⟩

/-- The minimal distillation error is always nonnegative. -/
theorem minDistillError_nonneg : 0 ≤ minDistillError F_in F_out ρ φ p :=
  Real.sInf_nonneg fun _ hε ↦ hε.1

/-- Any free operation with `Φ(ρ) = p • τ`, `1 - ε ≤ F(τ, φ)`, `ε ∈ [0, 1]` bounds
`minDistillError`. -/
theorem minDistillError_le_of_isFreeOp (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {Φ : Matrix m m ℂ →CP Matrix n n ℂ} (hΦ : IsFreeOp F_in F_out Φ) (hτ : τ.IsDensityMatrix)
    (heq : Φ ρ = p • τ) (hfid : 1 - ε ≤ uhlmannFidelity τ φ) :
    minDistillError F_in F_out ρ φ p ≤ ε :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hε0, hε1, Φ, hΦ, τ, hτ, heq, hfid⟩

/-- For `p ∈ [0, 1]` and nonempty resource set `F_out`, `minDistillError F_in F_out ρ φ p ≤ 1`. -/
theorem minDistillError_le_one (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out)
    (hne : F_out.Nonempty) (hρ : ρ.IsDensityMatrix) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    minDistillError F_in F_out ρ φ p ≤ 1 := by
  obtain ⟨σ₀, hσ₀⟩ := hne; obtain ⟨Φ, hΦ, hΦ_eq⟩ := exists_freeOp_const hF_in hF_out hσ₀ hp0 hp1
  exact minDistillError_le_of_isFreeOp zero_le_one le_rfl hΦ (hF_out.isDensityMatrix hσ₀)
    (hΦ_eq ρ hρ) (by rw [sub_self]; exact uhlmannFidelity_nonneg σ₀ φ)

/-- Lower-bound characterization of `minDistillError` for nonempty `F_out` and `p ∈ [0, 1]`. -/
theorem le_minDistillError_iff (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out)
    (hne : F_out.Nonempty) (hρ : ρ.IsDensityMatrix) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {a : ℝ} :
    a ≤ minDistillError F_in F_out ρ φ p ↔ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      (∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧
        ∃ τ : Matrix n n ℂ, τ.IsDensityMatrix ∧ Φ ρ = p • τ ∧
          1 - ε ≤ uhlmannFidelity τ φ) → a ≤ ε := by
  refine ⟨fun h ε h0 h1 ⟨_, hΦ, _, hτ, heq, hfid⟩ ↦
    h.trans (minDistillError_le_of_isFreeOp h0 h1 hΦ hτ heq hfid), fun h ↦ ?_⟩
  obtain ⟨σ₀, hσ₀⟩ := hne; obtain ⟨Φ₀, hΦ₀, hΦ₀_eq⟩ := exists_freeOp_const hF_in hF_out hσ₀ hp0 hp1
  exact le_csInf ⟨1, zero_le_one, le_rfl, Φ₀, hΦ₀, σ₀, hF_out.isDensityMatrix hσ₀, hΦ₀_eq ρ hρ,
    by rw [sub_self]; exact uhlmannFidelity_nonneg σ₀ φ⟩ fun _ ⟨h0, h1, hex⟩ ↦ h _ h0 h1 hex

/-- Compactness attainment of `minDistillError F_in F_out ρ φ p` for a pure target state `φ`. -/
theorem exists_minDistillError_eq (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out)
    (hne : F_out.Nonempty) (hρ : ρ.IsDensityMatrix) (hφ : IsPureState φ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧
      ∃ τ : Matrix n n ℂ, τ.IsDensityMatrix ∧
        Φ ρ = p • τ ∧ 1 - minDistillError F_in F_out ρ φ p ≤ uhlmannFidelity τ φ := by
  have hK := isCompact_choi_distill (F_in := F_in) hF_out
    (isClosed_eq ((continuous_choiEval ρ).comp (continuous_fst.comp continuous_fst))
      ((continuous_const (y := p)).smul (continuous_snd.comp continuous_fst)))
    (isClosed_le ((continuous_const (y := (1 : ℝ))).sub continuous_snd)
      ((continuous_hermTraceInner_left φ).comp (continuous_snd.comp continuous_fst)))
  obtain ⟨σ₀, hσ₀⟩ := hne; obtain ⟨Φ₀, hΦ₀, hΦ₀_eq⟩ := exists_freeOp_const hF_in hF_out hσ₀ hp0 hp1
  obtain ⟨⟨⟨J₀, τ₀⟩, ε₀⟩, ⟨⟨⟨⟨⟨Φ, hΦ, hJ₀⟩, hτ₀⟩, hε₀⟩, heval₀⟩, hfid₀⟩, hmin⟩ :=
    hK.exists_isMinOn ⟨((choiMatrix Φ₀.toLinearMap, σ₀), 1),
      ⟨⟨⟨⟨Φ₀, hΦ₀, rfl⟩, hF_out.isDensityMatrix hσ₀⟩, ⟨zero_le_one, le_rfl⟩⟩, by
        change choiEval (choiMatrix Φ₀.toLinearMap) ρ = p • σ₀
        rw [choiEval_choiMatrix]; exact hΦ₀_eq ρ hρ⟩, by
        change 1 - 1 ≤ hermTraceInner σ₀ φ; rw [sub_self]
        exact (hF_out.isDensityMatrix hσ₀).posSemidef.hermTraceInner_nonneg hφ.posSemidef⟩
      continuous_snd.continuousOn
  dsimp only at hJ₀ hτ₀ hε₀ heval₀ hfid₀
  have hΦρ : Φ ρ = p • τ₀ := by
    change choiEval J₀ ρ = p • τ₀ at heval₀; rwa [hJ₀, choiEval_choiMatrix] at heval₀
  have hfid : 1 - ε₀ ≤ uhlmannFidelity τ₀ φ := by rwa [hφ.uhlmannFidelity_right hτ₀.posSemidef]
  have hε₀_eq : ε₀ = minDistillError F_in F_out ρ φ p := le_antisymm
    ((le_minDistillError_iff hF_in hF_out ⟨σ₀, hσ₀⟩ hρ hp0 hp1).mpr
      fun ε h0 h1 ⟨Ψ, hΨ, τ, hτ, hΨρ, hfid'⟩ ↦ hmin (a := ((choiMatrix Ψ.toLinearMap, τ), ε))
        ⟨⟨⟨⟨⟨Ψ, hΨ, rfl⟩, hτ⟩, ⟨h0, h1⟩⟩, by
          change choiEval (choiMatrix Ψ.toLinearMap) ρ = p • τ; rwa [choiEval_choiMatrix]⟩, by
          change 1 - ε ≤ hermTraceInner τ φ; rwa [← hφ.uhlmannFidelity_right hτ.posSemidef]⟩)
    (minDistillError_le_of_isFreeOp hε₀.1 hε₀.2 hΦ hτ₀ hΦρ hfid)
  exact ⟨Φ, hΦ, τ₀, hτ₀, hΦρ, hε₀_eq ▸ hfid⟩

end
end DistillQuantities

/-! ### 2. Optimization Programs -/

section Programs

private lemma bddAbove_box {m : Type*} [Finite m] [DecidableEq m]
    {P : Matrix m m ℂ → Matrix m m ℂ → Prop} {f : Matrix m m ℂ × Matrix m m ℂ → ℝ}
    (hf : Continuous f) (h : ∀ W Z, P W Z → 0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1) :
    BddAbove {x : ℝ | ∃ W Z, P W Z ∧ x = f (W, Z)} := by
  cases nonempty_fintype m
  exact ((isCompact_Icc.prod isCompact_Icc).image hf).bddAbove.mono (by
    rintro _ ⟨W, Z, hp, rfl⟩; obtain ⟨h1, h2, h3⟩ := h W Z hp
    exact ⟨(W, Z), ⟨⟨h1, h2.trans h3⟩, ⟨h1.trans h2, h3⟩⟩, rfl⟩)

private lemma exists_sSup_box_eq {m : Type*} [Finite m] [DecidableEq m]
    {P : Matrix m m ℂ → Matrix m m ℂ → Prop} {f : Matrix m m ℂ × Matrix m m ℂ → ℝ}
    (hf : Continuous f) {W₀ Z₀ : Matrix m m ℂ} (h0 : P W₀ Z₀)
    (hsub : ∀ W Z, P W Z → 0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1)
    (hclosed : IsClosed {p : Matrix m m ℂ × Matrix m m ℂ | P p.1 p.2}) :
    ∃ W Z : Matrix m m ℂ, P W Z ∧ f (W, Z) = sSup {x | ∃ W' Z', P W' Z' ∧ x = f (W', Z')} := by
  cases nonempty_fintype m
  obtain ⟨⟨W, Z⟩, hWZ, hmax⟩ := ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed
    fun p hp ↦ let ⟨h1, h2, h3⟩ := hsub p.1 p.2 hp
      ⟨⟨h1, h2.trans h3⟩, ⟨h1.trans h2, h3⟩⟩).exists_isMaxOn ⟨(W₀, Z₀), h0⟩ hf.continuousOn
  exact ⟨W, Z, hWZ, le_antisymm (le_csSup (bddAbove_box hf hsub) ⟨W, Z, hWZ, rfl⟩)
    (csSup_le ⟨f (W, Z), W, Z, hWZ, rfl⟩ fun _ ⟨W', Z', h', hx⟩ ↦ hx ▸ hmax (a := (W', Z')) h')⟩

private lemma isClosed_box_base {m : Type*} [DecidableEq m]
    (C : Matrix m m ℂ → Matrix m m ℂ → Prop)
    (hC : IsClosed {p : Matrix m m ℂ × Matrix m m ℂ | C p.1 p.2}) :
    IsClosed {p : Matrix m m ℂ × Matrix m m ℂ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 ∧ C p.1 p.2} := by
  rw [show {p : Matrix m m ℂ × Matrix m m ℂ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 ∧ C p.1 p.2} =
    (({p | (0 : Matrix m m ℂ) ≤ p.1} ∩ {p | p.1 ≤ p.2}) ∩ {p | p.2 ≤ 1}) ∩
      {p | C p.1 p.2} by ext p; simp [and_assoc]]
  exact (((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_fst continuous_snd)).inter
    (isClosed_le continuous_snd continuous_const)).inter hC

private lemma le_sSup_box {m : Type*} [Finite m] [DecidableEq m]
    {P : Matrix m m ℂ → Matrix m m ℂ → Prop} {f : Matrix m m ℂ × Matrix m m ℂ → ℝ}
    (hf : Continuous f) {W Z : Matrix m m ℂ}
    (hsub : ∀ W Z, P W Z → 0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1) (h : P W Z) :
    f (W, Z) ≤ sSup {x : ℝ | ∃ W Z, P W Z ∧ x = f (W, Z)} :=
  le_csSup (bddAbove_box hf hsub) ⟨W, Z, h, rfl⟩

private lemma sSup_box_le_iff_of_zero {m : Type*} [Finite m] [DecidableEq m]
    {P : Matrix m m ℂ → Matrix m m ℂ → Prop} {f : Matrix m m ℂ × Matrix m m ℂ → ℝ}
    (hf : Continuous f) (h0 : P 0 0) (hsub : ∀ W Z, P W Z → 0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1) {a : ℝ} :
    sSup {x : ℝ | ∃ W Z, P W Z ∧ x = f (W, Z)} ≤ a ↔ ∀ W Z, P W Z → f (W, Z) ≤ a := by
  rw [csSup_le_iff (bddAbove_box hf hsub) ⟨f (0, 0), 0, 0, h0, rfl⟩]
  exact ⟨fun h W Z hp ↦ h _ ⟨W, Z, hp, rfl⟩, fun h _ ⟨W, Z, hp, hx⟩ ↦ hx ▸ h W Z hp⟩

private lemma sSup_box_le_iff_nonneg {m : Type*} [Finite m] [DecidableEq m]
    {P : Matrix m m ℂ → Matrix m m ℂ → Prop} {f : Matrix m m ℂ × Matrix m m ℂ → ℝ}
    (hf : Continuous f) (hsub : ∀ W Z, P W Z → 0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    sSup {x : ℝ | ∃ W Z, P W Z ∧ x = f (W, Z)} ≤ a ↔ ∀ W Z, P W Z → f (W, Z) ≤ a :=
  ⟨fun h _ _ hp ↦ (le_sSup_box hf hsub hp).trans h,
   fun h ↦ Real.sSup_le (fun _ ⟨_, _, hp, hx⟩ ↦ hx ▸ h _ _ hp) ha⟩

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma isClosed_box_rel (F : Set (Matrix m m ℂ)) (c : ℝ)
    (C : Matrix m m ℂ → Matrix m m ℂ → Prop)
    (hC : IsClosed {p : Matrix m m ℂ × Matrix m m ℂ | C p.1 p.2}) {R : ℝ≥0∞ → ℝ≥0∞ → Prop}
    (hR : ∀ {f g : Matrix m m ℂ × Matrix m m ℂ → ℝ≥0∞},
      Continuous f → Continuous g → IsClosed {p | R (f p) (g p)}) :
    IsClosed ({p : Matrix m m ℂ × Matrix m m ℂ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 ∧ C p.1 p.2} ∩
      ⋂ σ ∈ F, {p | R (ENNReal.ofReal (hermTraceInner p.1 σ))
        (ENNReal.ofReal (c * hermTraceInner p.2 σ))}) :=
  (isClosed_box_base C hC).inter (isClosed_biInter fun σ _ ↦ hR
    (ENNReal.continuous_ofReal.comp ((continuous_hermTraceInner_left σ).comp continuous_fst))
    (ENNReal.continuous_ofReal.comp
      (continuous_const.mul ((continuous_hermTraceInner_left σ).comp continuous_snd))))

private lemma isClosed_box_tLe (F : Set (Matrix m m ℂ)) (hF : ∀ σ ∈ F, σ.PosSemidef) (t : ℝ≥0∞)
    (C : Matrix m m ℂ → Matrix m m ℂ → Prop)
    (hC : IsClosed {p : Matrix m m ℂ × Matrix m m ℂ | C p.1 p.2}) :
    IsClosed {p : Matrix m m ℂ × Matrix m m ℂ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 ∧ C p.1 p.2 ∧
      ∀ σ ∈ F, ENNReal.ofReal (hermTraceInner p.1 σ) ≤
        t⁻¹ * ENNReal.ofReal (hermTraceInner p.2 σ)} := by
  rcases eq_or_ne t 0 with rfl | ht0
  · convert isClosed_box_base C hC using 1; ext ⟨W, Z⟩
    exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4,
      fun σ hσ ↦ ofReal_le_inv_zero_mul (hermTraceInner_le_of_le_left h2 (hF σ hσ))⟩⟩
  · convert isClosed_box_rel F t.toReal⁻¹ C hC (R := (· ≤ ·)) isClosed_le using 1
    ext ⟨W, Z⟩; simp [inv_mul_ofReal_eq ht0, and_assoc]

private lemma isClosed_box_tEq (F : Set (Matrix m m ℂ)) (t : ℝ≥0∞)
    (C : Matrix m m ℂ → Matrix m m ℂ → Prop)
    (hC : IsClosed {p : Matrix m m ℂ × Matrix m m ℂ | C p.1 p.2}) :
    IsClosed {p : Matrix m m ℂ × Matrix m m ℂ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 ∧ C p.1 p.2 ∧
      (t ≠ 0 → ∀ σ ∈ F, ENNReal.ofReal (hermTraceInner p.1 σ) =
        t⁻¹ * ENNReal.ofReal (hermTraceInner p.2 σ))} := by
  rcases eq_or_ne t 0 with rfl | ht0
  · convert isClosed_box_base C hC using 1; ext ⟨W, Z⟩; simp
  · convert isClosed_box_rel F t.toReal⁻¹ C hC (R := (· = ·)) isClosed_eq using 1
    ext ⟨W, Z⟩; simp [ht0, inv_mul_ofReal_eq ht0, and_assoc]

section Defs
variable (F : Set (Matrix m m ℂ)) (ρ : Matrix m m ℂ)

/-- Feasibility predicate for `approxProbProgram F ρ ε t`. -/
def IsApproxProbFeasible (ε : ℝ) (t : ℝ≥0∞) (W Z : Matrix m m ℂ) : Prop :=
  0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1 ∧ hermTraceInner W ρ = (1 - ε) * hermTraceInner Z ρ ∧
    ∀ σ ∈ F, ENNReal.ofReal (hermTraceInner W σ) ≤ t⁻¹ * ENNReal.ofReal (hermTraceInner Z σ)
/-- Approximate probability optimization program `ℋ_ε(ρ | t)`. -/
noncomputable def approxProbProgram (ε : ℝ) (t : ℝ≥0∞) : ℝ :=
  sSup {x : ℝ | ∃ W Z, IsApproxProbFeasible F ρ ε t W Z ∧ x = hermTraceInner Z ρ}
/-- Definitional unfolding of `approxProbProgram`. -/
theorem approxProbProgram_def (ε : ℝ) (t : ℝ≥0∞) : approxProbProgram F ρ ε t =
    sSup {x : ℝ | ∃ W Z, IsApproxProbFeasible F ρ ε t W Z ∧ x = hermTraceInner Z ρ} := rfl

/-- Feasibility predicate for `approxProbProgramAff F ρ ε t` with `(1 - ε) ⟨Z, ρ⟩ ≤ ⟨W, ρ⟩`. -/
def IsApproxProbAffFeasible (ε : ℝ) (t : ℝ≥0∞) (W Z : Matrix m m ℂ) : Prop :=
  0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1 ∧ (1 - ε) * hermTraceInner Z ρ ≤ hermTraceInner W ρ ∧
    (t ≠ 0 → ∀ σ ∈ F, ENNReal.ofReal (hermTraceInner W σ) =
      t⁻¹ * ENNReal.ofReal (hermTraceInner Z σ))
/-- Affine approximate probability optimization program `ℋ_ε^aff(ρ | t)`. -/
noncomputable def approxProbProgramAff (ε : ℝ) (t : ℝ≥0∞) : ℝ :=
  sSup {x : ℝ | ∃ W Z, IsApproxProbAffFeasible F ρ ε t W Z ∧ x = hermTraceInner Z ρ}
/-- Definitional unfolding of `approxProbProgramAff`. -/
theorem approxProbProgramAff_def (ε : ℝ) (t : ℝ≥0∞) : approxProbProgramAff F ρ ε t =
    sSup {x : ℝ | ∃ W Z, IsApproxProbAffFeasible F ρ ε t W Z ∧ x = hermTraceInner Z ρ} := rfl

/-- Literal-equality feasibility predicate enforcing `⟨W, ρ⟩ = (1 - ε) ⟨Z, ρ⟩`. -/
def IsApproxProbAffEqFeasible (ε : ℝ) (t : ℝ≥0∞) (W Z : Matrix m m ℂ) : Prop :=
  0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1 ∧ hermTraceInner W ρ = (1 - ε) * hermTraceInner Z ρ ∧
    (t ≠ 0 → ∀ σ ∈ F, ENNReal.ofReal (hermTraceInner W σ) =
      t⁻¹ * ENNReal.ofReal (hermTraceInner Z σ))
/-- Affine approximate probability program with the literal constraint `⟨W, ρ⟩ = (1 - ε) ⟨Z, ρ⟩`. -/
noncomputable def approxProbProgramAffEq (ε : ℝ) (t : ℝ≥0∞) : ℝ :=
  sSup {x : ℝ | ∃ W Z, IsApproxProbAffEqFeasible F ρ ε t W Z ∧ x = hermTraceInner Z ρ}
/-- Definitional unfolding of `approxProbProgramAffEq`. -/
theorem approxProbProgramAffEq_def (ε : ℝ) (t : ℝ≥0∞) : approxProbProgramAffEq F ρ ε t =
    sSup {x : ℝ | ∃ W Z, IsApproxProbAffEqFeasible F ρ ε t W Z ∧ x = hermTraceInner Z ρ} := rfl

/-- Feasibility predicate for `fidelityProgram F ρ p t`. -/
def IsFidelityProgramFeasible (p : ℝ) (t : ℝ≥0∞) (W Z : Matrix m m ℂ) : Prop :=
  0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1 ∧ hermTraceInner Z ρ = p ∧
    ∀ σ ∈ F, ENNReal.ofReal (hermTraceInner W σ) ≤ t⁻¹ * ENNReal.ofReal (hermTraceInner Z σ)
/-- Fixed-probability fidelity optimization program `Θ_p(ρ | t)`. -/
noncomputable def fidelityProgram (p : ℝ) (t : ℝ≥0∞) : ℝ :=
  sSup {x : ℝ | ∃ W Z, IsFidelityProgramFeasible F ρ p t W Z ∧ x = hermTraceInner W ρ / p}
/-- Definitional unfolding of `fidelityProgram`. -/
theorem fidelityProgram_def (p : ℝ) (t : ℝ≥0∞) : fidelityProgram F ρ p t =
    sSup {x : ℝ | ∃ W Z, IsFidelityProgramFeasible F ρ p t W Z ∧ x = hermTraceInner W ρ / p} := rfl

/-- Feasibility predicate for `fidelityProgramAff F ρ p t`. -/
def IsFidelityProgramAffFeasible (p : ℝ) (t : ℝ≥0∞) (W Z : Matrix m m ℂ) : Prop :=
  0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1 ∧ hermTraceInner Z ρ = p ∧
    (t ≠ 0 → ∀ σ ∈ F, ENNReal.ofReal (hermTraceInner W σ) =
      t⁻¹ * ENNReal.ofReal (hermTraceInner Z σ))
/-- Affine fixed-probability fidelity optimization program `Θ_p^aff(ρ | t)`. -/
noncomputable def fidelityProgramAff (p : ℝ) (t : ℝ≥0∞) : ℝ :=
  sSup {x : ℝ | ∃ W Z, IsFidelityProgramAffFeasible F ρ p t W Z ∧ x = hermTraceInner W ρ / p}
/-- Definitional unfolding of `fidelityProgramAff`. -/
theorem fidelityProgramAff_def (p : ℝ) (t : ℝ≥0∞) : fidelityProgramAff F ρ p t =
    sSup {x : ℝ | ∃ W Z, IsFidelityProgramAffFeasible F ρ p t W Z ∧
      x = hermTraceInner W ρ / p} := rfl
end Defs

section Props
variable {F : Set (Matrix m m ℂ)} {ρ W Z : Matrix m m ℂ} {ε p : ℝ} {t : ℝ≥0∞}

/-- Characterization of `IsApproxProbFeasible`. -/
theorem isApproxProbFeasible_iff : IsApproxProbFeasible F ρ ε t W Z ↔ 0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1 ∧
    hermTraceInner W ρ = (1 - ε) * hermTraceInner Z ρ ∧
    ∀ σ ∈ F, ENNReal.ofReal (hermTraceInner W σ) ≤ t⁻¹ * ENNReal.ofReal (hermTraceInner Z σ) :=
  Iff.rfl

/-- Any feasible pair `(W, Z)` lower-bounds `approxProbProgram`. -/
theorem le_approxProbProgram_of_feasible (h : IsApproxProbFeasible F ρ ε t W Z) :
    hermTraceInner Z ρ ≤ approxProbProgram F ρ ε t :=
  le_sSup_box ((continuous_hermTraceInner_left ρ).comp continuous_snd)
    (fun _ _ hf ↦ ⟨hf.1, hf.2.1, hf.2.2.1⟩) h

/-- Upper-bound characterization of `approxProbProgram`. -/
theorem approxProbProgram_le_iff {a : ℝ} : approxProbProgram F ρ ε t ≤ a ↔
    ∀ W Z, IsApproxProbFeasible F ρ ε t W Z → hermTraceInner Z ρ ≤ a :=
  sSup_box_le_iff_of_zero ((continuous_hermTraceInner_left ρ).comp continuous_snd)
    ⟨le_rfl, le_rfl, Matrix.PosSemidef.one.nonneg, by simp, fun _ _ ↦ by simp⟩
    fun _ _ hf ↦ ⟨hf.1, hf.2.1, hf.2.2.1⟩

/-- `approxProbProgram` is always nonnegative. -/
theorem approxProbProgram_nonneg : 0 ≤ approxProbProgram F ρ ε t := by
  simpa using le_approxProbProgram_of_feasible (F := F) (ρ := ρ) (ε := ε) (t := t) (W := 0) (Z := 0)
    ⟨le_rfl, le_rfl, Matrix.PosSemidef.one.nonneg, by simp, fun _ _ ↦ by simp⟩

/-- For a density matrix `ρ`, `approxProbProgram F ρ ε t ≤ 1`. -/
theorem approxProbProgram_le_one (hρ : ρ.IsDensityMatrix) : approxProbProgram F ρ ε t ≤ 1 :=
  approxProbProgram_le_iff.mpr fun _ _ hf ↦ (hermTraceInner_le_of_le_left hf.2.2.1
    hρ.posSemidef).trans_eq (by rw [hermTraceInner_one_left, trace_re_eq_one hρ])

/-- At parameter `t = 0` and `ε ∈ [0, 1]`, `approxProbProgram F ρ ε 0 = 1`. -/
theorem approxProbProgram_zero_eq_one (hρ : ρ.IsDensityMatrix) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    approxProbProgram F ρ ε 0 = 1 :=
  le_antisymm (approxProbProgram_le_one hρ) (by
    have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
    simpa [hermTraceInner_one_left, trace_re_eq_one hρ] using le_approxProbProgram_of_feasible
      (F := F) (ρ := ρ) (ε := ε) (t := 0) (W := (1 - ε) • (1 : Matrix m m ℂ)) (Z := 1)
      ⟨(Matrix.PosSemidef.one.smul h1ε).nonneg,
        by simpa using smul_one_le_smul_one (m := m) (a := 1 - ε) (b := 1) (by linarith), le_rfl,
        by rw [Matrix.hermTraceInner_smul_left], fun σ _ ↦ by
          rw [Matrix.hermTraceInner_smul_left, ENNReal.ofReal_mul h1ε, ENNReal.inv_zero]
          rcases eq_or_ne (ENNReal.ofReal (hermTraceInner 1 σ)) 0 with h0 | hne
          · simp [h0]
          · rw [ENNReal.top_mul hne]; exact le_top⟩)

private lemma le_approxProbProgram_of_ge (hρ : ρ.PosSemidef) (hε1 : ε ≤ 1) (hW : 0 ≤ W)
    (hWZ : W ≤ Z) (hZ1 : Z ≤ 1) (hge : (1 - ε) * hermTraceInner Z ρ ≤ hermTraceInner W ρ)
    (hF : ∀ σ ∈ F, ENNReal.ofReal (hermTraceInner W σ) ≤
      t⁻¹ * ENNReal.ofReal (hermTraceInner Z σ)) :
    hermTraceInner Z ρ ≤ approxProbProgram F ρ ε t := by
  have hW_psd := Matrix.nonneg_iff_posSemidef.mp hW
  have hZρ := (Matrix.nonneg_iff_posSemidef.mp (hW.trans hWZ)).hermTraceInner_nonneg hρ
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  rcases (hW_psd.hermTraceInner_nonneg hρ).eq_or_lt with hW0 | hWpos
  · exact le_approxProbProgram_of_feasible ⟨hW, hWZ, hZ1, by linarith [mul_nonneg h1ε hZρ], hF⟩
  · set c : ℝ := (1 - ε) * hermTraceInner Z ρ / hermTraceInner W ρ
    have hc0 : 0 ≤ c := div_nonneg (mul_nonneg h1ε hZρ) hWpos.le
    have hc1 : c ≤ 1 := div_le_one_of_le₀ hge hWpos.le
    refine le_approxProbProgram_of_feasible (W := c • W) (Z := Z)
      ⟨(hW_psd.smul hc0).nonneg, (Matrix.le_iff.mpr ?_).trans hWZ, hZ1,
        by rw [Matrix.hermTraceInner_smul_left]; exact div_mul_cancel₀ _ hWpos.ne', fun σ hσ ↦ ?_⟩
    · rw [show W - c • W = (1 - c) • W by rw [sub_smul, one_smul]]
      exact hW_psd.smul (sub_nonneg.mpr hc1)
    · rw [Matrix.hermTraceInner_smul_left, ENNReal.ofReal_mul hc0]
      exact (mul_le_mul' ((ENNReal.ofReal_le_ofReal hc1).trans_eq ENNReal.ofReal_one) le_rfl).trans
        (by rw [one_mul]; exact hF σ hσ)

/-- Relaxing `⟨W, ρ⟩ = (1 - ε) ⟨Z, ρ⟩` to `(1 - ε) ⟨Z, ρ⟩ ≤ ⟨W, ρ⟩` preserves
`approxProbProgram`. -/
theorem approxProbProgram_eq_sSup_ge (hρ : ρ.PosSemidef) (hε1 : ε ≤ 1) :
    approxProbProgram F ρ ε t = sSup {x : ℝ | ∃ W Z, 0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1 ∧
      (1 - ε) * hermTraceInner Z ρ ≤ hermTraceInner W ρ ∧
      (∀ σ ∈ F, ENNReal.ofReal (hermTraceInner W σ) ≤ t⁻¹ * ENNReal.ofReal (hermTraceInner Z σ)) ∧
      x = hermTraceInner Z ρ} :=
  le_antisymm
    (approxProbProgram_le_iff.mpr fun W Z h ↦ le_csSup
      (((isCompact_Icc.image (continuous_hermTraceInner_left ρ)).bddAbove).mono (by
        rintro _ ⟨_, Z', h1, h2, h3, _, _, rfl⟩; exact ⟨Z', ⟨h1.trans h2, h3⟩, rfl⟩))
      ⟨W, Z, h.1, h.2.1, h.2.2.1, le_of_eq h.2.2.2.1.symm, h.2.2.2.2, rfl⟩)
    (Real.sSup_le (fun _ ⟨_, _, h1, h2, h3, hge, hF, hx⟩ ↦
      hx ▸ le_approxProbProgram_of_ge hρ hε1 h1 h2 h3 hge hF) approxProbProgram_nonneg)

/-- Compactness attainment of `approxProbProgram` for positive semidefinite `F`. -/
theorem exists_approxProbProgram_eq (hF : ∀ σ ∈ F, σ.PosSemidef) :
    ∃ W Z, IsApproxProbFeasible F ρ ε t W Z ∧ hermTraceInner Z ρ = approxProbProgram F ρ ε t :=
  exists_sSup_box_eq (P := IsApproxProbFeasible F ρ ε t) (f := fun q ↦ hermTraceInner q.2 ρ)
    ((continuous_hermTraceInner_left ρ).comp continuous_snd)
    ⟨le_rfl, le_rfl, Matrix.PosSemidef.one.nonneg, by simp, fun _ _ ↦ by simp⟩
    (fun _ _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
    (isClosed_box_tLe F hF t (fun W Z ↦ hermTraceInner W ρ = (1 - ε) * hermTraceInner Z ρ)
      (isClosed_eq ((continuous_hermTraceInner_left ρ).comp continuous_fst)
        ((continuous_const (y := 1 - ε)).mul
          ((continuous_hermTraceInner_left ρ).comp continuous_snd))))

/-- At zero error `ε = 0`, `approxProbProgram` coincides with `probProgram`. -/
theorem approxProbProgram_zero_eq_probProgram :
    approxProbProgram F ρ 0 t = probProgram F ρ t := by
  rw [approxProbProgram_def, probProgram_def]; congr 1; ext x
  refine ⟨fun ⟨W, Z, h, hx⟩ ↦ ?_, fun ⟨W, Z, h, hx⟩ ↦ ?_⟩
  · have heq : hermTraceInner W ρ = hermTraceInner Z ρ := by simpa using h.2.2.2.1
    exact ⟨W, Z, isProbProgramFeasible_iff.mpr ⟨h.1, h.2.1, h.2.2.1, heq, h.2.2.2.2⟩,
      hx.trans heq.symm⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := isProbProgramFeasible_iff.mp h
    exact ⟨W, Z, ⟨h1, h2, h3, by simpa using h4, h5⟩, hx.trans h4⟩

/-- Characterization of `IsApproxProbAffFeasible`. -/
theorem isApproxProbAffFeasible_iff : IsApproxProbAffFeasible F ρ ε t W Z ↔
    0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1 ∧ (1 - ε) * hermTraceInner Z ρ ≤ hermTraceInner W ρ ∧
      (t ≠ 0 → ∀ σ ∈ F, ENNReal.ofReal (hermTraceInner W σ) =
        t⁻¹ * ENNReal.ofReal (hermTraceInner Z σ)) := Iff.rfl

/-- Any feasible pair `(W, Z)` lower-bounds `approxProbProgramAff`. -/
theorem le_approxProbProgramAff_of_feasible (h : IsApproxProbAffFeasible F ρ ε t W Z) :
    hermTraceInner Z ρ ≤ approxProbProgramAff F ρ ε t :=
  le_sSup_box ((continuous_hermTraceInner_left ρ).comp continuous_snd)
    (fun _ _ hf ↦ ⟨hf.1, hf.2.1, hf.2.2.1⟩) h

/-- Upper-bound characterization of `approxProbProgramAff`. -/
theorem approxProbProgramAff_le_iff {a : ℝ} : approxProbProgramAff F ρ ε t ≤ a ↔
    ∀ W Z, IsApproxProbAffFeasible F ρ ε t W Z → hermTraceInner Z ρ ≤ a :=
  sSup_box_le_iff_of_zero ((continuous_hermTraceInner_left ρ).comp continuous_snd)
    ⟨le_rfl, le_rfl, Matrix.PosSemidef.one.nonneg, by simp, fun _ _ _ ↦ by simp⟩
    fun _ _ hf ↦ ⟨hf.1, hf.2.1, hf.2.2.1⟩

/-- `approxProbProgramAff` is always nonnegative. -/
theorem approxProbProgramAff_nonneg : 0 ≤ approxProbProgramAff F ρ ε t := by
  simpa using le_approxProbProgramAff_of_feasible (F := F) (ρ := ρ) (ε := ε) (t := t)
    (W := 0) (Z := 0) ⟨le_rfl, le_rfl, Matrix.PosSemidef.one.nonneg, by simp, fun _ _ _ ↦ by simp⟩

/-- For a density matrix `ρ`, `approxProbProgramAff F ρ ε t ≤ 1`. -/
theorem approxProbProgramAff_le_one (hρ : ρ.IsDensityMatrix) : approxProbProgramAff F ρ ε t ≤ 1 :=
  approxProbProgramAff_le_iff.mpr fun _ _ hf ↦ (hermTraceInner_le_of_le_left hf.2.2.1
    hρ.posSemidef).trans_eq (by rw [hermTraceInner_one_left, trace_re_eq_one hρ])

/-- At parameter `t = 0` and `0 ≤ ε`, `approxProbProgramAff F ρ ε 0 = 1`. -/
theorem approxProbProgramAff_zero_eq_one (hρ : ρ.IsDensityMatrix) (hε0 : 0 ≤ ε) :
    approxProbProgramAff F ρ ε 0 = 1 :=
  le_antisymm (approxProbProgramAff_le_one hρ) (by
    simpa [hermTraceInner_one_left, trace_re_eq_one hρ] using
      le_approxProbProgramAff_of_feasible (F := F) (ρ := ρ) (ε := ε) (t := 0) (W := 1) (Z := 1)
        ⟨Matrix.PosSemidef.one.nonneg, le_rfl, le_rfl,
          by rw [hermTraceInner_one_left, trace_re_eq_one hρ]; linarith, fun h0 ↦ (h0 rfl).elim⟩)

/-- Compactness attainment of `approxProbProgramAff`. -/
theorem exists_approxProbProgramAff_eq : ∃ W Z, IsApproxProbAffFeasible F ρ ε t W Z ∧
    hermTraceInner Z ρ = approxProbProgramAff F ρ ε t :=
  exists_sSup_box_eq (P := IsApproxProbAffFeasible F ρ ε t) (f := fun q ↦ hermTraceInner q.2 ρ)
    ((continuous_hermTraceInner_left ρ).comp continuous_snd)
    ⟨le_rfl, le_rfl, Matrix.PosSemidef.one.nonneg, by simp, fun _ _ _ ↦ by simp⟩
    (fun _ _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
    (isClosed_box_tEq F t (fun W Z ↦ (1 - ε) * hermTraceInner Z ρ ≤ hermTraceInner W ρ)
      (isClosed_le ((continuous_const (y := 1 - ε)).mul
          ((continuous_hermTraceInner_left ρ).comp continuous_snd))
        ((continuous_hermTraceInner_left ρ).comp continuous_fst)))

/-- At zero error `ε = 0`, `approxProbProgramAff` coincides with `probProgramAff`. -/
theorem approxProbProgramAff_zero_eq_probProgramAff (hρ : ρ.PosSemidef) :
    approxProbProgramAff F ρ 0 t = probProgramAff F ρ t := by
  rw [approxProbProgramAff_def, probProgramAff_def]; congr 1; ext x
  refine ⟨fun ⟨W, Z, h, hx⟩ ↦ ?_, fun ⟨W, Z, h, hx⟩ ↦ ?_⟩
  · have heq : hermTraceInner W ρ = hermTraceInner Z ρ :=
      le_antisymm (hermTraceInner_le_of_le_left h.2.1 hρ) (by simpa using h.2.2.2.1)
    exact ⟨W, Z, isProbProgramAffFeasible_iff.mpr ⟨h.1, h.2.1, h.2.2.1, heq, h.2.2.2.2⟩,
      hx.trans heq.symm⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := isProbProgramAffFeasible_iff.mp h
    exact ⟨W, Z, ⟨h1, h2, h3, by simpa using le_of_eq h4.symm, h5⟩, hx.trans h4⟩

/-- Characterization of `IsApproxProbAffEqFeasible`. -/
theorem isApproxProbAffEqFeasible_iff : IsApproxProbAffEqFeasible F ρ ε t W Z ↔
    0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1 ∧ hermTraceInner W ρ = (1 - ε) * hermTraceInner Z ρ ∧
      (t ≠ 0 → ∀ σ ∈ F, ENNReal.ofReal (hermTraceInner W σ) =
        t⁻¹ * ENNReal.ofReal (hermTraceInner Z σ)) := Iff.rfl

/-- Any feasible pair `(W, Z)` lower-bounds `approxProbProgramAffEq`. -/
theorem le_approxProbProgramAffEq_of_feasible (h : IsApproxProbAffEqFeasible F ρ ε t W Z) :
    hermTraceInner Z ρ ≤ approxProbProgramAffEq F ρ ε t :=
  le_sSup_box ((continuous_hermTraceInner_left ρ).comp continuous_snd)
    (fun _ _ hf ↦ ⟨hf.1, hf.2.1, hf.2.2.1⟩) h

/-- Upper-bound characterization of `approxProbProgramAffEq`. -/
theorem approxProbProgramAffEq_le_iff {a : ℝ} : approxProbProgramAffEq F ρ ε t ≤ a ↔
    ∀ W Z, IsApproxProbAffEqFeasible F ρ ε t W Z → hermTraceInner Z ρ ≤ a :=
  sSup_box_le_iff_of_zero ((continuous_hermTraceInner_left ρ).comp continuous_snd)
    ⟨le_rfl, le_rfl, Matrix.PosSemidef.one.nonneg, by simp, fun _ _ _ ↦ by simp⟩
    fun _ _ hf ↦ ⟨hf.1, hf.2.1, hf.2.2.1⟩

/-- The literal-equality affine program is always bounded above by `approxProbProgramAff`. -/
theorem approxProbProgramAffEq_le_approxProbProgramAff :
    approxProbProgramAffEq F ρ ε t ≤ approxProbProgramAff F ρ ε t :=
  approxProbProgramAffEq_le_iff.mpr fun _ _ hf ↦ le_approxProbProgramAff_of_feasible
    ⟨hf.1, hf.2.1, hf.2.2.1, le_of_eq hf.2.2.2.1.symm, hf.2.2.2.2⟩

/-- Characterization of `IsFidelityProgramFeasible`. -/
theorem isFidelityProgramFeasible_iff : IsFidelityProgramFeasible F ρ p t W Z ↔
    0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1 ∧ hermTraceInner Z ρ = p ∧
      ∀ σ ∈ F, ENNReal.ofReal (hermTraceInner W σ) ≤ t⁻¹ * ENNReal.ofReal (hermTraceInner Z σ) :=
  Iff.rfl

/-- Any feasible pair `(W, Z)` lower-bounds `fidelityProgram`. -/
theorem le_fidelityProgram_of_feasible (h : IsFidelityProgramFeasible F ρ p t W Z) :
    hermTraceInner W ρ / p ≤ fidelityProgram F ρ p t :=
  le_sSup_box (((continuous_hermTraceInner_left ρ).comp continuous_fst).div_const p)
    (fun _ _ hf ↦ ⟨hf.1, hf.2.1, hf.2.2.1⟩) h

/-- Upper-bound characterization of `fidelityProgram` for nonnegative thresholds. -/
theorem fidelityProgram_le_iff {a : ℝ} (ha : 0 ≤ a) : fidelityProgram F ρ p t ≤ a ↔
    ∀ W Z, IsFidelityProgramFeasible F ρ p t W Z → hermTraceInner W ρ / p ≤ a :=
  sSup_box_le_iff_nonneg (((continuous_hermTraceInner_left ρ).comp continuous_fst).div_const p)
    (fun _ _ hf ↦ ⟨hf.1, hf.2.1, hf.2.2.1⟩) ha

/-- For positive semidefinite `ρ` and `0 ≤ p`, `fidelityProgram` is nonnegative. -/
theorem fidelityProgram_nonneg (hρ : ρ.PosSemidef) (hp0 : 0 ≤ p) : 0 ≤ fidelityProgram F ρ p t :=
  Real.sSup_nonneg fun _ ⟨_, _, hf, hx⟩ ↦
    hx ▸ div_nonneg ((Matrix.nonneg_iff_posSemidef.mp hf.1).hermTraceInner_nonneg hρ) hp0

/-- For positive semidefinite `ρ` and `0 < p`, `fidelityProgram F ρ p t ≤ 1`. -/
theorem fidelityProgram_le_one (hρ : ρ.PosSemidef) (hp0 : 0 < p) : fidelityProgram F ρ p t ≤ 1 :=
  (fidelityProgram_le_iff zero_le_one).mpr fun _ _ hf ↦
    (div_le_one hp0).mpr ((hermTraceInner_le_of_le_left hf.2.1 hρ).trans_eq hf.2.2.2.1)

/-- At parameter `t = 0` with `p ∈ (0, 1]`, `fidelityProgram F ρ p 0 = 1`. -/
theorem fidelityProgram_zero_eq_one (hρ : ρ.IsDensityMatrix) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    fidelityProgram F ρ p 0 = 1 :=
  le_antisymm (fidelityProgram_le_one hρ.posSemidef hp0) (by
    simpa [hermTraceInner_smul_one_eq hρ p, div_self hp0.ne'] using
      le_fidelityProgram_of_feasible (F := F) (ρ := ρ) (p := p) (t := 0) (W := p • 1) (Z := p • 1)
        ⟨(Matrix.PosSemidef.one.smul hp0.le).nonneg, le_rfl,
          by simpa using smul_one_le_smul_one (m := m) hp1, hermTraceInner_smul_one_eq hρ p,
          fun _ _ ↦ ofReal_le_inv_zero_mul le_rfl⟩)

/-- Compactness attainment of `fidelityProgram` for `p ∈ [0, 1]` and positive semidefinite `F`. -/
theorem exists_fidelityProgram_eq (hF : ∀ σ ∈ F, σ.PosSemidef) (hρ : ρ.IsDensityMatrix)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ∃ W Z, IsFidelityProgramFeasible F ρ p t W Z ∧
      hermTraceInner W ρ / p = fidelityProgram F ρ p t :=
  exists_sSup_box_eq (P := IsFidelityProgramFeasible F ρ p t)
    (f := fun q ↦ hermTraceInner q.1 ρ / p)
    (((continuous_hermTraceInner_left ρ).comp continuous_fst).div_const p)
    ⟨le_rfl, (Matrix.PosSemidef.one.smul hp0).nonneg,
      by simpa using smul_one_le_smul_one (m := m) hp1, hermTraceInner_smul_one_eq hρ p,
      fun _ _ ↦ by simp⟩ (fun _ _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
    (isClosed_box_tLe F hF t (fun _ Z ↦ hermTraceInner Z ρ = p)
      (isClosed_eq ((continuous_hermTraceInner_left ρ).comp continuous_snd) continuous_const))

/-- Characterization of `IsFidelityProgramAffFeasible`. -/
theorem isFidelityProgramAffFeasible_iff : IsFidelityProgramAffFeasible F ρ p t W Z ↔
    0 ≤ W ∧ W ≤ Z ∧ Z ≤ 1 ∧ hermTraceInner Z ρ = p ∧
      (t ≠ 0 → ∀ σ ∈ F, ENNReal.ofReal (hermTraceInner W σ) =
        t⁻¹ * ENNReal.ofReal (hermTraceInner Z σ)) := Iff.rfl

/-- Any feasible pair `(W, Z)` lower-bounds `fidelityProgramAff`. -/
theorem le_fidelityProgramAff_of_feasible (h : IsFidelityProgramAffFeasible F ρ p t W Z) :
    hermTraceInner W ρ / p ≤ fidelityProgramAff F ρ p t :=
  le_sSup_box (((continuous_hermTraceInner_left ρ).comp continuous_fst).div_const p)
    (fun _ _ hf ↦ ⟨hf.1, hf.2.1, hf.2.2.1⟩) h

/-- Upper-bound characterization of `fidelityProgramAff` for nonnegative thresholds. -/
theorem fidelityProgramAff_le_iff {a : ℝ} (ha : 0 ≤ a) : fidelityProgramAff F ρ p t ≤ a ↔
    ∀ W Z, IsFidelityProgramAffFeasible F ρ p t W Z → hermTraceInner W ρ / p ≤ a :=
  sSup_box_le_iff_nonneg (((continuous_hermTraceInner_left ρ).comp continuous_fst).div_const p)
    (fun _ _ hf ↦ ⟨hf.1, hf.2.1, hf.2.2.1⟩) ha

/-- For positive semidefinite `ρ` and `0 ≤ p`, `fidelityProgramAff` is nonnegative. -/
theorem fidelityProgramAff_nonneg (hρ : ρ.PosSemidef) (hp0 : 0 ≤ p) :
    0 ≤ fidelityProgramAff F ρ p t :=
  Real.sSup_nonneg fun _ ⟨_, _, hf, hx⟩ ↦
    hx ▸ div_nonneg ((Matrix.nonneg_iff_posSemidef.mp hf.1).hermTraceInner_nonneg hρ) hp0

/-- For positive semidefinite `ρ` and `0 < p`, `fidelityProgramAff F ρ p t ≤ 1`. -/
theorem fidelityProgramAff_le_one (hρ : ρ.PosSemidef) (hp0 : 0 < p) :
    fidelityProgramAff F ρ p t ≤ 1 :=
  (fidelityProgramAff_le_iff zero_le_one).mpr fun _ _ hf ↦
    (div_le_one hp0).mpr ((hermTraceInner_le_of_le_left hf.2.1 hρ).trans_eq hf.2.2.2.1)

/-- At parameter `t = 0` with `p ∈ (0, 1]`, `fidelityProgramAff F ρ p 0 = 1`. -/
theorem fidelityProgramAff_zero_eq_one (hρ : ρ.IsDensityMatrix) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    fidelityProgramAff F ρ p 0 = 1 :=
  le_antisymm (fidelityProgramAff_le_one hρ.posSemidef hp0) (by
    simpa [hermTraceInner_smul_one_eq hρ p, div_self hp0.ne'] using
      le_fidelityProgramAff_of_feasible (F := F) (ρ := ρ) (p := p) (t := 0) (W := p • 1)
        (Z := p • 1) ⟨(Matrix.PosSemidef.one.smul hp0.le).nonneg, le_rfl,
          by simpa using smul_one_le_smul_one (m := m) hp1, hermTraceInner_smul_one_eq hρ p,
          fun h0 ↦ (h0 rfl).elim⟩)

/-- Compactness attainment of `fidelityProgramAff` for `p ∈ [0, 1]` and `t = 0` or `1 ≤ t`. -/
theorem exists_fidelityProgramAff_eq (hρ : ρ.IsDensityMatrix) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : t = 0 ∨ 1 ≤ t) : ∃ W Z, IsFidelityProgramAffFeasible F ρ p t W Z ∧
      hermTraceInner W ρ / p = fidelityProgramAff F ρ p t := by
  have h0 : ∃ W₀ Z₀, IsFidelityProgramAffFeasible F ρ p t W₀ Z₀ := by
    rcases ht with rfl | ht1
    · exact ⟨p • 1, p • 1, (Matrix.PosSemidef.one.smul hp0).nonneg, le_rfl,
        by simpa using smul_one_le_smul_one (m := m) hp1, hermTraceInner_smul_one_eq hρ p,
        fun h ↦ (h rfl).elim⟩
    · have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht1).ne'
      have hc1 : t.toReal⁻¹ ≤ 1 := by
        rw [← ENNReal.toReal_inv]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ENNReal.inv_le_one.mpr ht1)
      exact ⟨(t.toReal⁻¹ * p) • 1, p • 1,
        (Matrix.PosSemidef.one.smul (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hp0)).nonneg,
        smul_one_le_smul_one (by nlinarith), by simpa using smul_one_le_smul_one (m := m) hp1,
        hermTraceInner_smul_one_eq hρ p, fun _ σ _ ↦ by
          rw [Matrix.hermTraceInner_smul_left, Matrix.hermTraceInner_smul_left,
            inv_mul_ofReal_eq ht0, mul_assoc]⟩
  obtain ⟨W₀, Z₀, hW₀⟩ := h0
  exact exists_sSup_box_eq (P := IsFidelityProgramAffFeasible F ρ p t)
    (f := fun q ↦ hermTraceInner q.1 ρ / p)
    (((continuous_hermTraceInner_left ρ).comp continuous_fst).div_const p) hW₀
    (fun _ _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
    (isClosed_box_tEq F t (fun _ Z ↦ hermTraceInner Z ρ = p)
      (isClosed_eq ((continuous_hermTraceInner_left ρ).comp continuous_snd) continuous_const))

end Props
end Programs

/-! ### 3. Upper Bounds (Proposition 21) -/

section UpperBounds
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
variable {ρ : Matrix m m ℂ} {φ τ : Matrix n n ℂ} {ε p : ℝ}

private lemma hsAdjoint_distill_base (hφ : IsPureState φ) (hτ : τ.IsDensityMatrix)
    {Φ : Matrix m m ℂ →CP Matrix n n ℂ} (hΦ : IsFreeOp F_in F_out Φ) (hΦρ : Φ ρ = p • τ) :
    0 ≤ hsAdjoint Φ.toLinearMap φ ∧ hsAdjoint Φ.toLinearMap φ ≤ hsAdjoint Φ.toLinearMap 1 ∧
      hsAdjoint Φ.toLinearMap 1 ≤ 1 ∧ hermTraceInner (hsAdjoint Φ.toLinearMap 1) ρ = p ∧
      hermTraceInner (hsAdjoint Φ.toLinearMap φ) ρ = p * uhlmannFidelity τ φ := by
  refine ⟨(hsAdjoint_posSemidef Φ hφ.posSemidef).nonneg, Matrix.le_iff.mpr ?_,
    hΦ.isCPTNI.hsAdjoint_one_le_one, ?_, ?_⟩
  · rw [← map_sub]
    exact hsAdjoint_posSemidef Φ (Matrix.le_iff.mp (isDensityMatrix_le_one hφ.isDensityMatrix))
  · rw [hermTraceInner_hsAdjoint_cp, hΦρ, Matrix.hermTraceInner_smul_right,
      hermTraceInner_one_left, trace_re_eq_one hτ, mul_one]
  · rw [hermTraceInner_hsAdjoint_cp, hΦρ, Matrix.hermTraceInner_smul_right,
      Matrix.hermTraceInner_comm, ← hφ.uhlmannFidelity_right hτ.posSemidef]

private lemma hsAdjoint_stateOverlap_bound (hF_out : IsResourceSet F_out) (hφ : IsPureState φ)
    {Φ : Matrix m m ℂ →CP Matrix n n ℂ} (hΦ : IsFreeOp F_in F_out Φ)
    {σ : Matrix m m ℂ} (hσ : σ ∈ F_in) :
    ENNReal.ofReal (hermTraceInner (hsAdjoint Φ.toLinearMap φ) σ) ≤ (stateOverlap F_out φ)⁻¹⁻¹ *
      ENNReal.ofReal (hermTraceInner (hsAdjoint Φ.toLinearMap 1) σ) := by
  obtain ⟨σ', hσ', q, hq_nn, _, hΦσ⟩ := hΦ.2 σ hσ
  have hφ_le : ENNReal.ofReal (hermTraceInner φ σ') ≤ stateOverlap F_out φ := by
    have h : ENNReal.ofReal (hermTraceInner (suppProj φ) σ') ≤ stateOverlap F_out φ := by
      rw [stateOverlap_def]; exact le_iSup_of_le σ' (le_iSup (fun _ : σ' ∈ F_out ↦ _) hσ')
    rwa [hφ.suppProj_eq] at h
  rw [inv_inv, hermTraceInner_hsAdjoint_cp, hermTraceInner_hsAdjoint_cp, hΦσ,
    Matrix.hermTraceInner_smul_right, Matrix.hermTraceInner_smul_right, hermTraceInner_one_left σ',
    trace_re_eq_one (hF_out.isDensityMatrix hσ'), mul_one, ENNReal.ofReal_mul hq_nn,
    mul_comm (stateOverlap F_out φ)]
  exact mul_le_mul' le_rfl hφ_le

private lemma hsAdjoint_affineOverlap_eq (hF_out : IsResourceSet F_out) (hφ : IsPureState φ)
    {c : ℝ} (hc : ∀ σ' ∈ F_out, hermTraceInner (suppProj φ) σ' = c)
    {Φ : Matrix m m ℂ →CP Matrix n n ℂ} (hΦ : IsFreeOp F_in F_out Φ)
    {σ : Matrix m m ℂ} (hσ : σ ∈ F_in) :
    ENNReal.ofReal (hermTraceInner (hsAdjoint Φ.toLinearMap φ) σ) = (affineOverlap F_out φ)⁻¹⁻¹ *
      ENNReal.ofReal (hermTraceInner (hsAdjoint Φ.toLinearMap 1) σ) := by
  obtain ⟨σ', hσ', q, hq_nn, _, hΦσ⟩ := hΦ.2 σ hσ
  have hc' : hermTraceInner φ σ' = c := by have h := hc σ' hσ'; rwa [hφ.suppProj_eq] at h
  rw [inv_inv, affineOverlap_eq_of_forall_eq ⟨σ', hσ'⟩ φ c hc, hermTraceInner_hsAdjoint_cp,
    hermTraceInner_hsAdjoint_cp, hΦσ, Matrix.hermTraceInner_smul_right,
    Matrix.hermTraceInner_smul_right, hc', hermTraceInner_one_left σ',
    trace_re_eq_one (hF_out.isDensityMatrix hσ'), mul_one, ENNReal.ofReal_mul hq_nn, mul_comm]

private lemma exists_const_of_affineOverlap_ne_top (h : affineOverlap F_out φ ≠ ⊤) :
    ∃ c : ℝ, ∀ σ' ∈ F_out, hermTraceInner (suppProj φ) σ' = c := by
  by_contra hnot; exact h (affineOverlap_eq_top_of_not_const F_out φ hnot)

private lemma one_sub_minDistillError_le_of_forall (hF_in : IsResourceSet F_in)
    (hF_out : IsResourceSet F_out) (hne_out : F_out.Nonempty) (hρ : ρ.IsDensityMatrix)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {b : ℝ}
    (hb : ∀ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ →
      ∀ τ : Matrix n n ℂ, τ.IsDensityMatrix → Φ ρ = p • τ → uhlmannFidelity τ φ ≤ b) :
    1 - minDistillError F_in F_out ρ φ p ≤ b := by
  suffices 1 - b ≤ minDistillError F_in F_out ρ φ p by linarith
  rw [le_minDistillError_iff hF_in hF_out hne_out hρ hp0 hp1]
  rintro ε _ _ ⟨Φ, hΦ, τ, hτ, hΦρ, hfid⟩; linarith [hb Φ hΦ τ hτ hΦρ]

/-- Upper bound on `maxDistillProb` via `approxProbProgram` at `(stateOverlap F_out φ)⁻¹`. -/
theorem maxDistillProb_le_approxProbProgram (hF_out : IsResourceSet F_out) (hρ : ρ.IsDensityMatrix)
    (hφ : IsPureState φ) (hε1 : ε ≤ 1) :
    maxDistillProb F_in F_out ρ φ ε ≤ approxProbProgram F_in ρ ε (stateOverlap F_out φ)⁻¹ := by
  rw [maxDistillProb_le_iff hρ approxProbProgram_nonneg]
  rintro p hp ⟨Φ, hΦ, τ, hτ, hΦρ, hfid⟩
  obtain ⟨h0, hWZ, hZ1, hZρ, hWρ⟩ := hsAdjoint_distill_base hφ hτ hΦ hΦρ
  exact hZρ ▸ le_approxProbProgram_of_ge hρ.posSemidef hε1 h0 hWZ hZ1 (by rw [hZρ, hWρ]; nlinarith)
    fun σ hσ ↦ hsAdjoint_stateOverlap_bound hF_out hφ hΦ hσ

/-- Affine upper bound on `maxDistillProb` via `approxProbProgramAff` at
`(affineOverlap F_out φ)⁻¹`. -/
theorem maxDistillProb_le_approxProbProgramAff (hF_out : IsResourceSet F_out)
    (hρ : ρ.IsDensityMatrix) (hφ : IsPureState φ) (hε0 : 0 ≤ ε) :
    maxDistillProb F_in F_out ρ φ ε ≤ approxProbProgramAff F_in ρ ε (affineOverlap F_out φ)⁻¹ := by
  rcases eq_or_ne (affineOverlap F_out φ) ⊤ with htop | hntop
  · rw [htop, ENNReal.inv_top, approxProbProgramAff_zero_eq_one hρ hε0]
    exact maxDistillProb_le_one hρ
  · obtain ⟨c, hc⟩ := exists_const_of_affineOverlap_ne_top hntop
    rw [maxDistillProb_le_iff hρ approxProbProgramAff_nonneg]
    rintro p hp ⟨Φ, hΦ, τ, hτ, hΦρ, hfid⟩
    obtain ⟨h0, hWZ, hZ1, hZρ, hWρ⟩ := hsAdjoint_distill_base hφ hτ hΦ hΦρ
    exact hZρ ▸ le_approxProbProgramAff_of_feasible ⟨h0, hWZ, hZ1, by rw [hZρ, hWρ]; nlinarith,
      fun _ σ hσ ↦ hsAdjoint_affineOverlap_eq hF_out hφ hc hΦ hσ⟩

/-- Upper bound on `1 - minDistillError` via `fidelityProgram` at `(stateOverlap F_out φ)⁻¹`. -/
theorem one_sub_minDistillError_le_fidelityProgram (hF_in : IsResourceSet F_in)
    (hF_out : IsResourceSet F_out) (hne_out : F_out.Nonempty) (hρ : ρ.IsDensityMatrix)
    (hφ : IsPureState φ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    1 - minDistillError F_in F_out ρ φ p ≤ fidelityProgram F_in ρ p (stateOverlap F_out φ)⁻¹ :=
  one_sub_minDistillError_le_of_forall hF_in hF_out hne_out hρ hp0.le hp1 fun Φ hΦ τ hτ hΦρ ↦ by
    obtain ⟨h0, hWZ, hZ1, hZρ, hWρ⟩ := hsAdjoint_distill_base hφ hτ hΦ hΦρ
    have hle := le_fidelityProgram_of_feasible (F := F_in) (ρ := ρ) (p := p)
      (t := (stateOverlap F_out φ)⁻¹) ⟨h0, hWZ, hZ1, hZρ,
        fun σ hσ ↦ hsAdjoint_stateOverlap_bound hF_out hφ hΦ hσ⟩
    rwa [hWρ, mul_div_cancel_left₀ _ hp0.ne'] at hle

/-- Affine upper bound on `1 - minDistillError` via `fidelityProgramAff` at
`(affineOverlap F_out φ)⁻¹`. -/
theorem one_sub_minDistillError_le_fidelityProgramAff (hF_in : IsResourceSet F_in)
    (hF_out : IsResourceSet F_out) (hne_out : F_out.Nonempty) (hρ : ρ.IsDensityMatrix)
    (hφ : IsPureState φ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    1 - minDistillError F_in F_out ρ φ p ≤
      fidelityProgramAff F_in ρ p (affineOverlap F_out φ)⁻¹ := by
  rcases eq_or_ne (affineOverlap F_out φ) ⊤ with htop | hntop
  · rw [htop, ENNReal.inv_top, fidelityProgramAff_zero_eq_one hρ hp0 hp1]
    linarith [minDistillError_nonneg (F_in := F_in) (F_out := F_out) (ρ := ρ) (φ := φ) (p := p)]
  · obtain ⟨c, hc⟩ := exists_const_of_affineOverlap_ne_top hntop
    exact one_sub_minDistillError_le_of_forall hF_in hF_out hne_out hρ hp0.le hp1
      fun Φ hΦ τ hτ hΦρ ↦ by
        obtain ⟨h0, hWZ, hZ1, hZρ, hWρ⟩ := hsAdjoint_distill_base hφ hτ hΦ hΦρ
        have hle := le_fidelityProgramAff_of_feasible (F := F_in) (ρ := ρ) (p := p)
          (t := (affineOverlap F_out φ)⁻¹) ⟨h0, hWZ, hZ1, hZρ,
            fun _ σ hσ ↦ hsAdjoint_affineOverlap_eq hF_out hφ hc hΦ hσ⟩
        rwa [hWρ, mul_div_cancel_left₀ _ hp0.ne'] at hle

end UpperBounds

/-! ### 4. Lower Bounds (Proposition 22) -/

section LowerBounds

private lemma mem_of_stdRobustness_eq_one {n : Type*} [Fintype n] {F : Set (Matrix n n ℂ)}
    (hF : IsResourceSet F) (hne : F.Nonempty) {φ : Matrix n n ℂ} (hφ : φ.IsDensityMatrix)
    (h1 : stdRobustness F φ = 1) : φ ∈ F :=
  mem_of_robustness_eq_one hF hne hφ (le_antisymm
    ((robustness_le_stdRobustness hF.1 φ).trans_eq h1) (one_le_robustness hF.1 hφ))

private lemma mul_le_of_ofReal_le_inv {t : ℝ≥0∞} {w z : ℝ} (ht0 : t ≠ 0) (hlt : t < ⊤)
    (hz : 0 ≤ z) (h : ENNReal.ofReal w ≤ t⁻¹ * ENNReal.ofReal z) : t.toReal * w ≤ z := by
  have hpos : 0 < t.toReal := ENNReal.toReal_pos ht0 hlt.ne
  rw [inv_mul_ofReal_eq ht0] at h
  have h' := mul_le_mul_of_nonneg_left
    ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_nonneg.mpr hpos.le) hz)).mp h) hpos.le
  rwa [mul_inv_cancel_left₀ hpos.ne'] at h'

private lemma mul_eq_of_ofReal_eq_inv {t : ℝ≥0∞} {w z : ℝ} (ht0 : t ≠ 0) (hlt : t < ⊤)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (h : ENNReal.ofReal w = t⁻¹ * ENNReal.ofReal z) :
    t.toReal * w = z := by
  have hpos : 0 < t.toReal := ENNReal.toReal_pos ht0 hlt.ne
  rw [inv_mul_ofReal_eq ht0] at h
  rw [(ENNReal.ofReal_eq_ofReal_iff hw (mul_nonneg (inv_nonneg.mpr hpos.le) hz)).mp h,
    mul_inv_cancel_left₀ hpos.ne']

private lemma exists_twoTerm_of_zero {m n : Type*} [Fintype m] [Fintype n]
    {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)} (hF_in : IsResourceSet F_in)
    (hF_out : IsResourceSet F_out) (hne_out : F_out.Nonempty) {φ : Matrix n n ℂ}
    {W Z : Matrix m m ℂ} (hW : 0 ≤ W) (hWZ : W ≤ Z)
    (h0 : ∀ σ ∈ F_in, hermTraceInner W σ = 0) :
    ∃ B₂ : Matrix n n ℂ, B₂.IsDensityMatrix ∧ ∀ σ ∈ F_in,
      hermTraceInner W σ • φ + hermTraceInner (Z - W) σ • B₂ ∈ freeCone F_out := by
  obtain ⟨σ₀, hσ₀⟩ := hne_out
  refine ⟨σ₀, hF_out.isDensityMatrix hσ₀, fun σ hσ ↦ ?_⟩
  rw [Matrix.hermTraceInner_sub_left, h0 σ hσ, zero_smul, zero_add, sub_zero]
  exact mem_freeCone_iff.mpr ⟨hermTraceInner Z σ, (Matrix.nonneg_iff_posSemidef.mp
    (hW.trans hWZ)).hermTraceInner_nonneg (hF_in.isDensityMatrix hσ).posSemidef, σ₀, hσ₀, rfl⟩

private lemma exists_twoTerm_of_scaled {m n : Type*} [Fintype m] [Fintype n]
    {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)} (hF_out : IsResourceSet F_out)
    {φ σ : Matrix n n ℂ} (hφ : IsPureState φ) (hσ : σ ∈ F_out) {lam : ℝ} (hlam : 1 < lam)
    (hpsd : (lam • σ - φ).PosSemidef) {W Z : Matrix m m ℂ}
    (hstep : ∀ σ_in ∈ F_in, (hermTraceInner W σ_in * lam) • σ +
      (((hermTraceInner Z σ_in - hermTraceInner W σ_in) -
        (lam - 1) * hermTraceInner W σ_in) * (lam - 1)⁻¹) • (lam • σ - φ) ∈ freeCone F_out) :
    ∃ B₂ : Matrix n n ℂ, B₂.IsDensityMatrix ∧ ∀ σ_in ∈ F_in,
      hermTraceInner W σ_in • φ + hermTraceInner (Z - W) σ_in • B₂ ∈ freeCone F_out :=
  ⟨(lam - 1)⁻¹ • (lam • σ - φ),
    isDensityMatrix_scaled_diff hφ.isDensityMatrix (hF_out.isDensityMatrix hσ) hlam hpsd,
    fun σ_in hσ_in ↦ by
      rw [Matrix.hermTraceInner_sub_left, show hermTraceInner Z σ_in - hermTraceInner W σ_in =
        (lam - 1) * hermTraceInner W σ_in + ((hermTraceInner Z σ_in - hermTraceInner W σ_in) -
          (lam - 1) * hermTraceInner W σ_in) by ring, smul_add_scaled_diff hlam]
      exact hstep σ_in hσ_in⟩

private lemma exists_stdRobustness_twoTerm {m n : Type*} [Fintype m] [Fintype n]
    {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)} (hF_in : IsResourceSet F_in)
    (hF_out : IsConvexResourceSet F_out) (hne_out : F_out.Nonempty) {φ : Matrix n n ℂ}
    (hφ : IsPureState φ) (hne1 : stdRobustness F_out φ ≠ 1) {W Z : Matrix m m ℂ} (hW : 0 ≤ W)
    (hWZ : W ≤ Z) (hσ_le : ∀ σ ∈ F_in, ENNReal.ofReal (hermTraceInner W σ) ≤
      (stdRobustness F_out φ)⁻¹ * ENNReal.ofReal (hermTraceInner Z σ)) :
    ∃ B₂ : Matrix n n ℂ, B₂.IsDensityMatrix ∧ ∀ σ ∈ F_in,
      hermTraceInner W σ • φ + hermTraceInner (Z - W) σ • B₂ ∈ freeCone F_out := by
  have hW_psd := Matrix.nonneg_iff_posSemidef.mp hW
  rcases eq_or_ne (stdRobustness F_out φ) ⊤ with htop | hntop
  · refine exists_twoTerm_of_zero hF_in hF_out.1 hne_out hW hWZ fun σ hσ ↦ ?_
    have hle := hσ_le σ hσ; rw [htop, ENNReal.inv_top, zero_mul] at hle
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hle))
      (hW_psd.hermTraceInner_nonneg (hF_in.isDensityMatrix hσ).posSemidef)
  · have hlt : stdRobustness F_out φ < ⊤ := lt_top_iff_ne_top.mpr hntop
    have hgt1 : 1 < stdRobustness F_out φ :=
      lt_of_le_of_ne (one_le_stdRobustness hF_out.1.1 hφ.isDensityMatrix) hne1.symm
    obtain ⟨hlam1, hlam_eq⟩ := toReal_gt_one_of_gt_one hgt1 hlt
    obtain ⟨σ, hσ, hstd_eq⟩ := exists_stdRobustness_eq hF_out.1.1 hF_out.1.2 hne_out φ
    obtain ⟨c, hc_nn, hc_eq, hdiff⟩ :=
      exists_mem_of_rMaxFree_lt_top hF_out.1.1 hF_out.1.2 (hstd_eq ▸ hlt)
    have hdiff_cone : (stdRobustness F_out φ).toReal • σ - φ ∈ freeCone F_out :=
      ((ENNReal.ofReal_eq_ofReal_iff hc_nn ENNReal.toReal_nonneg).mp
        (by rw [hc_eq, ← hstd_eq, hlam_eq])) ▸ hdiff
    refine exists_twoTerm_of_scaled hF_out.1 hφ hσ hlam1
      (freeCone_posSemidef hF_out.1.1 hdiff_cone) fun σ_in hσ_in ↦ ?_
    have hdm := (hF_in.isDensityMatrix hσ_in).posSemidef
    have hw := hW_psd.hermTraceInner_nonneg hdm
    have hz := (Matrix.nonneg_iff_posSemidef.mp (hW.trans hWZ)).hermTraceInner_nonneg hdm
    have hle := mul_le_of_ofReal_le_inv (zero_lt_one.trans hgt1).ne' hlt hz (hσ_le σ_in hσ_in)
    exact add_mem_freeCone hF_out.convex
      (mem_freeCone_iff.mpr ⟨_, mul_nonneg hw (zero_le_one.trans hlam1.le), σ, hσ, rfl⟩)
      (smul_mem_freeCone (mul_nonneg (by linarith) (inv_nonneg.mpr (sub_pos.mpr hlam1).le))
        hdiff_cone)

private lemma exists_robustness_twoTerm {m n : Type*} [Fintype m] [Fintype n]
    {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)} (hF_in : IsResourceSet F_in)
    (hF_out : IsResourceSet F_out) (hne_out : F_out.Nonempty) {φ : Matrix n n ℂ}
    (hφ : IsPureState φ) (hne1 : robustness F_out φ ≠ 1) {W Z : Matrix m m ℂ} (hW : 0 ≤ W)
    (hWZ : W ≤ Z) (hσ_eq : robustness F_out φ ≠ 0 → ∀ σ ∈ F_in,
      ENNReal.ofReal (hermTraceInner W σ) =
        (robustness F_out φ)⁻¹ * ENNReal.ofReal (hermTraceInner Z σ)) :
    ∃ B₂ : Matrix n n ℂ, B₂.IsDensityMatrix ∧ ∀ σ ∈ F_in,
      hermTraceInner W σ • φ + hermTraceInner (Z - W) σ • B₂ ∈ freeCone F_out := by
  have hW_psd := Matrix.nonneg_iff_posSemidef.mp hW
  rcases eq_or_ne (robustness F_out φ) ⊤ with htop | hntop
  · refine exists_twoTerm_of_zero hF_in hF_out hne_out hW hWZ fun σ hσ ↦ ?_
    have heq := hσ_eq (htop ▸ ENNReal.top_ne_zero) σ hσ; rw [htop, ENNReal.inv_top, zero_mul] at heq
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp heq)
      (hW_psd.hermTraceInner_nonneg (hF_in.isDensityMatrix hσ).posSemidef)
  · have hlt : robustness F_out φ < ⊤ := lt_top_iff_ne_top.mpr hntop
    have hgt1 : 1 < robustness F_out φ :=
      lt_of_le_of_ne (one_le_robustness hF_out.1 hφ.isDensityMatrix) hne1.symm
    obtain ⟨hlam1, hlam_eq⟩ := toReal_gt_one_of_gt_one hgt1 hlt
    obtain ⟨σ, hσ, hrob_eq⟩ := exists_robustness_eq hF_out.1 hF_out.2 hne_out φ
    obtain ⟨c, hc_nn, hc_eq, hle_σ⟩ := exists_le_of_rMax_lt_top (hrob_eq ▸ hlt)
    rw [(ENNReal.ofReal_eq_ofReal_iff hc_nn ENNReal.toReal_nonneg).mp
      (by rw [hc_eq, ← hrob_eq, hlam_eq])] at hle_σ
    refine exists_twoTerm_of_scaled hF_out hφ hσ hlam1 (Matrix.le_iff.mp hle_σ) fun σ_in hσ_in ↦ ?_
    have hdm := (hF_in.isDensityMatrix hσ_in).posSemidef
    have hw := hW_psd.hermTraceInner_nonneg hdm
    have hz := (Matrix.nonneg_iff_posSemidef.mp (hW.trans hWZ)).hermTraceInner_nonneg hdm
    have heq := mul_eq_of_ofReal_eq_inv (zero_lt_one.trans hgt1).ne' hlt hw hz
      (hσ_eq (zero_lt_one.trans hgt1).ne' σ_in hσ_in)
    rw [show hermTraceInner Z σ_in - hermTraceInner W σ_in -
      ((robustness F_out φ).toReal - 1) * hermTraceInner W σ_in = 0 by linarith,
      zero_mul, zero_smul, add_zero]
    exact mem_freeCone_iff.mpr ⟨_, mul_nonneg hw (zero_le_one.trans hlam1.le), σ, hσ, rfl⟩

section
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
variable {ρ : Matrix m m ℂ} {φ : Matrix n n ℂ} {ε p : ℝ}

private lemma exists_freeOp_twoTerm (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out)
    (hρ : ρ.IsDensityMatrix) (hφ : IsPureState φ) {W Z : Matrix m m ℂ} {B₂ : Matrix n n ℂ}
    (hW : 0 ≤ W) (hWZ : W ≤ Z) (hZ1 : Z ≤ 1) (hB₂ : B₂.IsDensityMatrix)
    (hmaps : ∀ σ ∈ F_in, hermTraceInner W σ • φ + hermTraceInner (Z - W) σ • B₂ ∈ freeCone F_out)
    (hZρ_pos : 0 < hermTraceInner Z ρ) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧
      ∃ τ : Matrix n n ℂ, τ.IsDensityMatrix ∧ Φ ρ = hermTraceInner Z ρ • τ ∧
        hermTraceInner W ρ / hermTraceInner Z ρ ≤ uhlmannFidelity τ φ := by
  have hW_psd := Matrix.nonneg_iff_posSemidef.mp hW; have hZW_psd := Matrix.le_iff.mp hWZ
  obtain ⟨Φ, hΦ_eq⟩ := exists_cp_add (measurePrepareCP W φ hW_psd hφ.posSemidef)
    (measurePrepareCP (Z - W) B₂ hZW_psd hB₂.posSemidef)
  have hΦ_h (X : Matrix m m ℂ) (hX : X.IsHermitian) :
      Φ X = hermTraceInner W X • φ + hermTraceInner (Z - W) X • B₂ := by
    rw [hΦ_eq, measurePrepareCP_hermitian_apply W φ hW_psd hφ.posSemidef hX,
      measurePrepareCP_hermitian_apply (Z - W) B₂ hZW_psd hB₂.posSemidef hX]
  have hCPTNI : IsCPTNI Φ := isCPTNI_iff.mpr fun X hX ↦ by
    rw [hΦ_h X hX.isHermitian, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, trace_re_eq_one hφ.isDensityMatrix, trace_re_eq_one hB₂, mul_one,
      mul_one, ← Matrix.hermTraceInner_add_left, add_sub_cancel, ← hermTraceInner_one_left X]
    exact hermTraceInner_le_of_le_left hZ1 hX
  set w := hermTraceInner W ρ; set q := hermTraceInner Z ρ
  have hw_nn := hW_psd.hermTraceInner_nonneg hρ.posSemidef
  have hqw_nn : 0 ≤ q - w := by
    rw [← Matrix.hermTraceInner_sub_left]; exact hZW_psd.hermTraceInner_nonneg hρ.posSemidef
  let τ : Matrix n n ℂ := (w / q) • φ + ((q - w) / q) • B₂
  have hτ_dm : τ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨(hφ.posSemidef.smul (div_nonneg hw_nn hZρ_pos.le)).add
      (hB₂.posSemidef.smul (div_nonneg hqw_nn hZρ_pos.le)), by
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hφ.trace, hB₂.trace,
        Complex.real_smul, Complex.real_smul, mul_one, mul_one, ← Complex.ofReal_add,
        ← add_div, add_sub_cancel, div_self hZρ_pos.ne', Complex.ofReal_one]⟩
  refine ⟨Φ, isFreeOp_of_mapsTo_freeCone hF_in.1 hF_out.1 hCPTNI fun σ hσ ↦ ?_, τ, hτ_dm, ?_, ?_⟩
  · rw [hΦ_h σ (hF_in.isDensityMatrix hσ).isHermitian]; exact hmaps σ hσ
  · rw [hΦ_h ρ hρ.isHermitian, Matrix.hermTraceInner_sub_left]
    simp only [τ, smul_add, smul_smul, mul_div_cancel₀ _ hZρ_pos.ne']; rfl
  · rw [hφ.uhlmannFidelity_right hτ_dm.posSemidef]
    simp only [τ, Matrix.hermTraceInner_add_left, Matrix.hermTraceInner_smul_left]
    have hφφ : hermTraceInner φ φ = 1 := by
      rw [← hφ.uhlmannFidelity_right hφ.posSemidef, uhlmannFidelity_self hφ.isDensityMatrix]
    rw [hφφ, mul_one]
    linarith [mul_nonneg (div_nonneg hqw_nn hZρ_pos.le)
      (hB₂.posSemidef.hermTraceInner_nonneg hφ.posSemidef)]

private lemma hermTraceInner_le_maxDistillProb_twoTerm (hF_in : IsResourceSet F_in)
    (hF_out : IsResourceSet F_out) (hρ : ρ.IsDensityMatrix) (hφ : IsPureState φ)
    {W Z : Matrix m m ℂ} (hW : 0 ≤ W) (hWZ : W ≤ Z) (hZ1 : Z ≤ 1)
    (hge : (1 - ε) * hermTraceInner Z ρ ≤ hermTraceInner W ρ)
    (hB : ∃ B₂ : Matrix n n ℂ, B₂.IsDensityMatrix ∧ ∀ σ ∈ F_in,
      hermTraceInner W σ • φ + hermTraceInner (Z - W) σ • B₂ ∈ freeCone F_out) :
    hermTraceInner Z ρ ≤ maxDistillProb F_in F_out ρ φ ε := by
  rcases ((Matrix.nonneg_iff_posSemidef.mp (hW.trans hWZ)).hermTraceInner_nonneg
      hρ.posSemidef).eq_or_lt with hZ0 | hZpos
  · exact hZ0.symm.trans_le maxDistillProb_nonneg
  · obtain ⟨B₂, hB₂, hmaps⟩ := hB
    obtain ⟨Φ, hΦ, τ, hτ, hΦρ, hfid⟩ :=
      exists_freeOp_twoTerm hF_in hF_out hρ hφ hW hWZ hZ1 hB₂ hmaps hZpos
    exact le_maxDistillProb_of_isFreeOp hρ hZpos.le hΦ hτ hΦρ
      (((le_div_iff₀ hZpos).mpr hge).trans hfid)

private lemma hermTraceInner_div_le_one_sub_minDistillError_twoTerm (hF_in : IsResourceSet F_in)
    (hF_out : IsResourceSet F_out) (hρ : ρ.IsDensityMatrix) (hφ : IsPureState φ) (hp0 : 0 < p)
    {W Z : Matrix m m ℂ} (hW : 0 ≤ W) (hWZ : W ≤ Z) (hZ1 : Z ≤ 1) (hZρ : hermTraceInner Z ρ = p)
    (hB : ∃ B₂ : Matrix n n ℂ, B₂.IsDensityMatrix ∧ ∀ σ ∈ F_in,
      hermTraceInner W σ • φ + hermTraceInner (Z - W) σ • B₂ ∈ freeCone F_out) :
    hermTraceInner W ρ / p ≤ 1 - minDistillError F_in F_out ρ φ p := by
  obtain ⟨B₂, hB₂, hmaps⟩ := hB
  obtain ⟨Φ, hΦ, τ, hτ, hΦρ, hfid⟩ :=
    exists_freeOp_twoTerm hF_in hF_out hρ hφ hW hWZ hZ1 hB₂ hmaps (hZρ.symm ▸ hp0)
  rw [hZρ] at hΦρ hfid
  linarith [minDistillError_le_of_isFreeOp
    (sub_nonneg.mpr (uhlmannFidelity_le_one hτ hφ.isDensityMatrix))
    (by linarith [uhlmannFidelity_nonneg τ φ]) hΦ hτ hΦρ (by linarith)]

private lemma one_le_maxDistillProb_of_mem (hF_in : IsResourceSet F_in)
    (hF_out : IsResourceSet F_out) (hρ : ρ.IsDensityMatrix) (hφ : IsPureState φ) (hε0 : 0 ≤ ε)
    (hmem : φ ∈ F_out) : 1 ≤ maxDistillProb F_in F_out ρ φ ε := by
  obtain ⟨Φ, hΦ, hΦ_eq⟩ := exists_freeOp_const hF_in hF_out hmem zero_le_one le_rfl
  exact le_maxDistillProb_of_isFreeOp hρ zero_le_one hΦ hφ.isDensityMatrix (hΦ_eq ρ hρ)
    (by rw [uhlmannFidelity_self hφ.isDensityMatrix]; linarith)

private lemma minDistillError_le_zero_of_mem (hF_in : IsResourceSet F_in)
    (hF_out : IsResourceSet F_out) (hρ : ρ.IsDensityMatrix) (hφ : IsPureState φ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hmem : φ ∈ F_out) : minDistillError F_in F_out ρ φ p ≤ 0 := by
  obtain ⟨Φ, hΦ, hΦ_eq⟩ := exists_freeOp_const hF_in hF_out hmem hp0 hp1
  exact minDistillError_le_of_isFreeOp le_rfl zero_le_one hΦ hφ.isDensityMatrix (hΦ_eq ρ hρ)
    (by rw [sub_zero, uhlmannFidelity_self hφ.isDensityMatrix])

/-- General lower bound on `maxDistillProb` via `approxProbProgram` at `stdRobustness F_out φ`. -/
theorem approxProbProgram_le_maxDistillProb (hF_in : IsResourceSet F_in)
    (hF_out : IsConvexResourceSet F_out) (hne_out : F_out.Nonempty) (hρ : ρ.IsDensityMatrix)
    (hφ : IsPureState φ) (hε0 : 0 ≤ ε) :
    approxProbProgram F_in ρ ε (stdRobustness F_out φ) ≤ maxDistillProb F_in F_out ρ φ ε := by
  rw [approxProbProgram_le_iff]; intro W Z hfeas
  rcases eq_or_ne (stdRobustness F_out φ) 1 with h1 | hne1
  · exact ((le_approxProbProgram_of_feasible hfeas).trans (approxProbProgram_le_one hρ)).trans
      (one_le_maxDistillProb_of_mem hF_in hF_out.1 hρ hφ hε0 <|
        mem_of_stdRobustness_eq_one hF_out.1 hne_out hφ.isDensityMatrix h1)
  · exact hermTraceInner_le_maxDistillProb_twoTerm hF_in hF_out.1 hρ hφ
      hfeas.1 hfeas.2.1 hfeas.2.2.1 (le_of_eq hfeas.2.2.2.1.symm)
      (exists_stdRobustness_twoTerm hF_in hF_out hne_out hφ hne1 hfeas.1 hfeas.2.1 hfeas.2.2.2.2)

/-- Affine lower bound on `maxDistillProb` via `approxProbProgramAff` at `robustness F_out φ`. -/
theorem approxProbProgramAff_le_maxDistillProb (hF_in : IsResourceSet F_in)
    (hF_out : IsResourceSet F_out) (hne_out : F_out.Nonempty) (hρ : ρ.IsDensityMatrix)
    (hφ : IsPureState φ) (hε0 : 0 ≤ ε) :
    approxProbProgramAff F_in ρ ε (robustness F_out φ) ≤ maxDistillProb F_in F_out ρ φ ε := by
  rw [approxProbProgramAff_le_iff]; intro W Z hfeas
  rcases eq_or_ne (robustness F_out φ) 1 with h1 | hne1
  · exact ((le_approxProbProgramAff_of_feasible hfeas).trans
      (approxProbProgramAff_le_one hρ)).trans (one_le_maxDistillProb_of_mem hF_in hF_out hρ hφ hε0
        <| mem_of_robustness_eq_one hF_out hne_out hφ.isDensityMatrix h1)
  · exact hermTraceInner_le_maxDistillProb_twoTerm hF_in hF_out hρ hφ
      hfeas.1 hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2.1
      (exists_robustness_twoTerm hF_in hF_out hne_out hφ hne1 hfeas.1 hfeas.2.1 hfeas.2.2.2.2)

/-- The lower bound also holds for the literal-equality affine program `approxProbProgramAffEq`. -/
theorem approxProbProgramAffEq_le_maxDistillProb (hF_in : IsResourceSet F_in)
    (hF_out : IsResourceSet F_out) (hne_out : F_out.Nonempty) (hρ : ρ.IsDensityMatrix)
    (hφ : IsPureState φ) (hε0 : 0 ≤ ε) :
    approxProbProgramAffEq F_in ρ ε (robustness F_out φ) ≤ maxDistillProb F_in F_out ρ φ ε :=
  approxProbProgramAffEq_le_approxProbProgramAff.trans
    (approxProbProgramAff_le_maxDistillProb hF_in hF_out hne_out hρ hφ hε0)

/-- General lower bound on `1 - minDistillError` via `fidelityProgram` at
`stdRobustness F_out φ`. -/
theorem fidelityProgram_le_one_sub_minDistillError (hF_in : IsResourceSet F_in)
    (hF_out : IsConvexResourceSet F_out) (hne_out : F_out.Nonempty) (hρ : ρ.IsDensityMatrix)
    (hφ : IsPureState φ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    fidelityProgram F_in ρ p (stdRobustness F_out φ) ≤ 1 - minDistillError F_in F_out ρ φ p := by
  rw [fidelityProgram_le_iff (sub_nonneg.mpr
    (minDistillError_le_one hF_in hF_out.1 hne_out hρ hp0.le hp1))]
  intro W Z hfeas
  rcases eq_or_ne (stdRobustness F_out φ) 1 with h1 | hne1
  · linarith [minDistillError_le_zero_of_mem hF_in hF_out.1 hρ hφ hp0.le hp1
        (mem_of_stdRobustness_eq_one hF_out.1 hne_out hφ.isDensityMatrix h1),
      (le_fidelityProgram_of_feasible hfeas).trans (fidelityProgram_le_one hρ.posSemidef hp0)]
  · exact hermTraceInner_div_le_one_sub_minDistillError_twoTerm hF_in hF_out.1
      hρ hφ hp0 hfeas.1 hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2.1
      (exists_stdRobustness_twoTerm hF_in hF_out hne_out hφ hne1 hfeas.1 hfeas.2.1 hfeas.2.2.2.2)

/-- Affine lower bound on `1 - minDistillError` via `fidelityProgramAff` at
`robustness F_out φ`. -/
theorem fidelityProgramAff_le_one_sub_minDistillError (hF_in : IsResourceSet F_in)
    (hF_out : IsResourceSet F_out) (hne_out : F_out.Nonempty) (hρ : ρ.IsDensityMatrix)
    (hφ : IsPureState φ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    fidelityProgramAff F_in ρ p (robustness F_out φ) ≤ 1 - minDistillError F_in F_out ρ φ p := by
  rw [fidelityProgramAff_le_iff (sub_nonneg.mpr
    (minDistillError_le_one hF_in hF_out hne_out hρ hp0.le hp1))]
  intro W Z hfeas
  rcases eq_or_ne (robustness F_out φ) 1 with h1 | hne1
  · linarith [minDistillError_le_zero_of_mem hF_in hF_out hρ hφ hp0.le hp1
        (mem_of_robustness_eq_one hF_out hne_out hφ.isDensityMatrix h1),
      (le_fidelityProgramAff_of_feasible hfeas).trans (fidelityProgramAff_le_one hρ.posSemidef hp0)]
  · exact hermTraceInner_div_le_one_sub_minDistillError_twoTerm hF_in hF_out hρ hφ hp0
      hfeas.1 hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2.1
      (exists_robustness_twoTerm hF_in hF_out hne_out hφ hne1 hfeas.1 hfeas.2.1 hfeas.2.2.2.2)

end
end LowerBounds

/-! ### 5. Main Trade-off Bounds and Golden-State Equalities (Theorem 20) -/

section MainTheorem
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
variable {ρ : Matrix m m ℂ} {φ : Matrix n n ℂ} {ε p : ℝ}

/-- Combined two-sided probability and fidelity trade-off bounds for approximate probabilistic
distillation into a pure target state `φ`. -/
theorem distill_tradeoff_bounds (hF_in : IsResourceSet F_in) (hF_out : IsConvexResourceSet F_out)
    (hne_out : F_out.Nonempty) (hρ : ρ.IsDensityMatrix) (hφ : IsPureState φ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (approxProbProgram F_in ρ ε (stdRobustness F_out φ) ≤ maxDistillProb F_in F_out ρ φ ε ∧
      maxDistillProb F_in F_out ρ φ ε ≤ approxProbProgram F_in ρ ε (stateOverlap F_out φ)⁻¹) ∧
    (approxProbProgramAff F_in ρ ε (robustness F_out φ) ≤ maxDistillProb F_in F_out ρ φ ε ∧
      maxDistillProb F_in F_out ρ φ ε ≤
        approxProbProgramAff F_in ρ ε (affineOverlap F_out φ)⁻¹) ∧
    (fidelityProgram F_in ρ p (stdRobustness F_out φ) ≤ 1 - minDistillError F_in F_out ρ φ p ∧
      1 - minDistillError F_in F_out ρ φ p ≤
        fidelityProgram F_in ρ p (stateOverlap F_out φ)⁻¹) ∧
    (fidelityProgramAff F_in ρ p (robustness F_out φ) ≤ 1 - minDistillError F_in F_out ρ φ p ∧
      1 - minDistillError F_in F_out ρ φ p ≤
        fidelityProgramAff F_in ρ p (affineOverlap F_out φ)⁻¹) :=
  ⟨⟨approxProbProgram_le_maxDistillProb hF_in hF_out hne_out hρ hφ hε0,
    maxDistillProb_le_approxProbProgram hF_out.1 hρ hφ hε1⟩,
   ⟨approxProbProgramAff_le_maxDistillProb hF_in hF_out.1 hne_out hρ hφ hε0,
    maxDistillProb_le_approxProbProgramAff hF_out.1 hρ hφ hε0⟩,
   ⟨fidelityProgram_le_one_sub_minDistillError hF_in hF_out hne_out hρ hφ hp0 hp1,
    one_sub_minDistillError_le_fidelityProgram hF_in hF_out.1 hne_out hρ hφ hp0 hp1⟩,
   ⟨fidelityProgramAff_le_one_sub_minDistillError hF_in hF_out.1 hne_out hρ hφ hp0 hp1,
    one_sub_minDistillError_le_fidelityProgramAff hF_in hF_out.1 hne_out hρ hφ hp0 hp1⟩⟩

/-- Golden-state equality for approximate probabilistic distillation when `φ` maximizes finite
generalised robustness and satisfies `robustness F_out φ = stdRobustness F_out φ`. -/
theorem distill_tradeoff_eq_of_isMax_stdRobustness (hF_in : IsResourceSet F_in)
    (hF_out : IsConvexResourceSet F_out) (hne_out : F_out.Nonempty) (hρ : ρ.IsDensityMatrix)
    (hφ : IsPureState φ) (hlt : robustness F_out φ < ⊤)
    (hmax : ∀ ω : Matrix n n ℂ, ω.IsDensityMatrix → robustness F_out ω ≤ robustness F_out φ)
    (heq : robustness F_out φ = stdRobustness F_out φ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hp0 : 0 < p)
    (hp1 : p ≤ 1) :
    maxDistillProb F_in F_out ρ φ ε = approxProbProgram F_in ρ ε (stateOverlap F_out φ)⁻¹ ∧
      maxDistillProb F_in F_out ρ φ ε = approxProbProgram F_in ρ ε (stdRobustness F_out φ) ∧
      1 - minDistillError F_in F_out ρ φ p = fidelityProgram F_in ρ p (stateOverlap F_out φ)⁻¹ ∧
      1 - minDistillError F_in F_out ρ φ p = fidelityProgram F_in ρ p (stdRobustness F_out φ) := by
  have hparam : stdRobustness F_out φ = (stateOverlap F_out φ)⁻¹ :=
    heq.symm.trans (robustness_eq_inv_stateOverlap_of_isMax hF_out hφ hlt hmax)
  have hP := le_antisymm (maxDistillProb_le_approxProbProgram hF_out.1 hρ hφ hε1)
    (hparam ▸ approxProbProgram_le_maxDistillProb hF_in hF_out hne_out hρ hφ hε0)
  have hE := le_antisymm
    (one_sub_minDistillError_le_fidelityProgram hF_in hF_out.1 hne_out hρ hφ hp0 hp1)
    (hparam ▸ fidelityProgram_le_one_sub_minDistillError hF_in hF_out hne_out hρ hφ hp0 hp1)
  exact ⟨hP, hparam.symm ▸ hP, hE, hparam.symm ▸ hE⟩

/-- Golden-state equality for approximate probabilistic distillation when `φ` maximizes finite
generalised robustness and satisfies `stateOverlap F_out φ = affineOverlap F_out φ`. -/
theorem distill_tradeoff_eq_of_isMax_affineOverlap (hF_in : IsResourceSet F_in)
    (hF_out : IsConvexResourceSet F_out) (hne_out : F_out.Nonempty) (hρ : ρ.IsDensityMatrix)
    (hφ : IsPureState φ) (hlt : robustness F_out φ < ⊤)
    (hmax : ∀ ω : Matrix n n ℂ, ω.IsDensityMatrix → robustness F_out ω ≤ robustness F_out φ)
    (heq : stateOverlap F_out φ = affineOverlap F_out φ) (hε0 : 0 ≤ ε) (hp0 : 0 < p)
    (hp1 : p ≤ 1) :
    maxDistillProb F_in F_out ρ φ ε = approxProbProgramAff F_in ρ ε (affineOverlap F_out φ)⁻¹ ∧
      maxDistillProb F_in F_out ρ φ ε = approxProbProgramAff F_in ρ ε (robustness F_out φ) ∧
      1 - minDistillError F_in F_out ρ φ p =
        fidelityProgramAff F_in ρ p (affineOverlap F_out φ)⁻¹ ∧
      1 - minDistillError F_in F_out ρ φ p =
        fidelityProgramAff F_in ρ p (robustness F_out φ) := by
  have hparam : robustness F_out φ = (affineOverlap F_out φ)⁻¹ :=
    (robustness_eq_inv_stateOverlap_of_isMax hF_out hφ hlt hmax).trans (congrArg Inv.inv heq)
  have hP := le_antisymm (maxDistillProb_le_approxProbProgramAff hF_out.1 hρ hφ hε0)
    (hparam ▸ approxProbProgramAff_le_maxDistillProb hF_in hF_out.1 hne_out hρ hφ hε0)
  have hE := le_antisymm
    (one_sub_minDistillError_le_fidelityProgramAff hF_in hF_out.1 hne_out hρ hφ hp0 hp1)
    (hparam ▸ fidelityProgramAff_le_one_sub_minDistillError hF_in hF_out.1 hne_out hρ hφ hp0 hp1)
  exact ⟨hP, hparam.symm ▸ hP, hE, hparam.symm ▸ hE⟩

end MainTheorem

end Papers.arxiv_2112_11321
