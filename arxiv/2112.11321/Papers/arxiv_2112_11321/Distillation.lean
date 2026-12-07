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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2112_11321.Channels
public import Papers.arxiv_2112_11321.Convertibility
public import Papers.arxiv_2112_11321.Monotones
public import Papers.arxiv_2112_11321.Operations
public import Papers.arxiv_2112_11321.ProjectiveProperties
public import Papers.arxiv_2112_11321.RobustnessDuality
public import TauCeti.Analysis.Matrix.Order

import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Probabilistic Resource Distillation (`arXiv:2112.11321v4`)

Formalization of Section 4 (Theorem 9, Eq. 40, dual witness remark, Corollary 10, Lemma 11, the
Fang–Liu full-rank counterexample remark, Theorem 12, Corollaries 13–15, and the isotropic noise
orthogonality remark) of Bartosz Regula, *"Tight constraints on probabilistic convertibility of
quantum states"* (`arXiv:2112.11321v4`, <https://arxiv.org/abs/2112.11321>), proved under standard
Lean axioms.

## Main declarations (`namespace Papers.arxiv_2112_11321`)

- **Error lower bound & overhead**: `distillErrorLowerBound` (`_def`, `_top`, `_of_lt_top`,
  `_of_pos`), `probDistill_projRobustness_lower_bound`, `probDistill_error_lower_bound`,
  `probDistill_error_dual_witness`, `distill_overhead_pow_bound`, `distill_overhead_log_bound`.
- **Eigenvalue bound & counterexample**: `probDistill_eigenvalue_bound`,
  `fang_liu_counterexample`.
- **Isotropic states & achievability**: `isotropicState` (`_def`, `_isDensityMatrix`),
  `exists_probDistill_of_convex`, `exists_probDistill_of_affine`.
- **Tight golden-state bounds & no-go**: `infDistillError` (`_def`),
  `distillErrorLowerBound_le_infDistillError`, `infDistillError_eq_of_isMax`,
  `inv_stateOverlap_le_of_probDistill`, `exists_probDistill_of_inv_stateOverlap_le`,
  `hermTraceInner_isotropicState_noise_eq_zero`, `uhlmannFidelity_isotropicState`,
  `isotropicState_not_probConvertsTo_higher_fidelity`.

See `README.md#formalization-notes` for the finiteness/non-free hypotheses on `φ` in
`infDistillError_eq_of_isMax` and the sharp noise regime `ε ≤ 1 - lam⁻¹` in
`isotropicState_not_probConvertsTo_higher_fidelity`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ComplexOrder CStarAlgebra ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2112_11321

/-! ### Private Matrix and `ℝ≥0∞` Helpers -/

private lemma toReal_lt_one_of_lt_one {a : ℝ≥0∞} (h : a < 1) : a.toReal < 1 := by
  simpa only [ENNReal.toReal_one] using
    (ENNReal.toReal_lt_toReal (h.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).mpr h

private lemma one_lt_toReal_of_one_lt {a : ℝ≥0∞} (h1 : 1 < a) (htop : a < ⊤) : 1 < a.toReal := by
  simpa only [ENNReal.toReal_one] using
    (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop.ne).mpr h1

private lemma hermTraceInner_one_density {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    Matrix.hermTraceInner (1 : Matrix m m ℂ) ρ = 1 := by
  have hre : ρ.trace.re = 1 := hρ.re_trace; rw [Matrix.hermTraceInner_def, Matrix.one_mul, hre]

private lemma hermTraceInner_pureState_self {m : Type*} [Fintype m]
    {φ : Matrix m m ℂ} (hφ : IsPureState φ) : Matrix.hermTraceInner φ φ = 1 := by
  have hre : φ.trace.re = 1 := hφ.isDensityMatrix.re_trace
  rw [Matrix.hermTraceInner_def, hφ.mul_self, hre]

private lemma hermTraceInner_le_stateOverlap_toReal {m : Type*} [Fintype m] [DecidableEq m]
    {F : Set (Matrix m m ℂ)} (hF : ∀ σ ∈ F, σ.IsDensityMatrix)
    {φ σ : Matrix m m ℂ} (hφ : IsPureState φ) (hσ : σ ∈ F) :
    Matrix.hermTraceInner φ σ ≤ (stateOverlap F φ).toReal := by
  have hle : ENNReal.ofReal (Matrix.hermTraceInner φ σ) ≤ stateOverlap F φ := by
    rw [stateOverlap_pureState F hφ]; exact le_iSup_of_le σ (le_iSup (fun _ : σ ∈ F ↦ _) hσ)
  rw [← ENNReal.ofReal_toReal ((stateOverlap_le_one hF φ).trans_lt ENNReal.one_lt_top).ne] at hle
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle

private lemma nonempty_of_biInf_lt_top {α : Type*} {F : Set α} {f : α → ℝ≥0∞}
    (hlt : (⨅ x ∈ F, f x) < ⊤) : F.Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [h] at hlt

private lemma isDensityMatrix_inv_re_trace_smul {m : Type*} [Fintype m]
    {X : Matrix m m ℂ} (hX : X.PosSemidef) (htr : 0 < X.trace.re) :
    ((X.trace.re)⁻¹ • X).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨hX.smul (inv_nonneg.mpr htr.le), ?_⟩
  have htr_eq : X.trace = (X.trace.re : ℂ) :=
    Complex.ext rfl (RCLike.nonneg_iff.mp hX.trace_nonneg).2
  rw [Matrix.trace_smul, Complex.real_smul]; nth_rw 2 [htr_eq]
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ htr.ne', Complex.ofReal_one]

private lemma probConvertsTo_of_mem_out {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out)
    {ρ : Matrix m m ℂ} {σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ ∈ F_out) :
    ProbConvertsTo F_in F_out ρ σ := by
  have hσ_dm := hF_out.isDensityMatrix hσ
  let Φ := measurePrepareCP (1 : Matrix m m ℂ) σ Matrix.PosSemidef.one hσ_dm.posSemidef
  have hΦ : IsFreeOp F_in F_out Φ :=
    ⟨(hsAdjoint_one_le_one_iff_trace_le Φ).mp
      (by rw [hsAdjoint_measurePrepareCP, Matrix.mul_one, hσ_dm.trace, one_smul]), fun π hπ ↦
      ⟨σ, hσ, 1, zero_le_one, le_rfl, by
        rw [measurePrepareCP_hermitian_apply _ _ _ _ (hF_in.isDensityMatrix hπ).isHermitian,
          hermTraceInner_one_density (hF_in.isDensityMatrix hπ)]⟩⟩
  exact probConvertsTo_of_exact hΦ zero_lt_one hσ_dm (by
    rw [measurePrepareCP_hermitian_apply _ _ _ _ hρ.isHermitian, hermTraceInner_one_density hρ])

private lemma ofReal_distill_ratio {Fφ : ℝ≥0∞} {ε : ℝ} (hF_lt1 : Fφ < 1) (hF_pos : 0 < Fφ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ENNReal.ofReal (((1 - ε) * (1 - Fφ.toReal)) / (ε * Fφ.toReal)) =
      ((1 - ENNReal.ofReal ε) * (1 - Fφ)) / (ENNReal.ofReal ε * Fφ) := by
  have hne : Fφ ≠ ⊤ := (hF_lt1.trans ENNReal.one_lt_top).ne
  have hf_pos : 0 < Fφ.toReal := ENNReal.toReal_pos hF_pos.ne' hne
  rw [ENNReal.ofReal_div_of_pos (mul_pos hε0 hf_pos), ENNReal.ofReal_mul (sub_nonneg.mpr hε1),
    ENNReal.ofReal_mul hε0.le, ENNReal.ofReal_sub 1 hε0.le, ENNReal.ofReal_sub 1 hf_pos.le,
    ENNReal.ofReal_one, ENNReal.ofReal_toReal hne]

private lemma ofReal_distill_lower {Ω Fφ : ℝ≥0∞} (hΩ_lt : Ω < ⊤) (hF_lt1 : Fφ < 1) :
    ENNReal.ofReal (((Fφ.toReal / (1 - Fφ.toReal)) * Ω.toReal + 1)⁻¹) =
      ((Fφ / (1 - Fφ)) * Ω + 1)⁻¹ := by
  have h1f : 0 < 1 - Fφ.toReal := sub_pos.mpr (toReal_lt_one_of_lt_one hF_lt1)
  have hden : 0 < (Fφ.toReal / (1 - Fφ.toReal)) * Ω.toReal + 1 := by
    positivity [ENNReal.toReal_nonneg (a := Fφ), ENNReal.toReal_nonneg (a := Ω)]
  rw [ENNReal.ofReal_inv_of_pos hden, ENNReal.ofReal_add (mul_nonneg
      (div_nonneg ENNReal.toReal_nonneg h1f.le) ENNReal.toReal_nonneg) zero_le_one,
    ENNReal.ofReal_mul (div_nonneg ENNReal.toReal_nonneg h1f.le), ENNReal.ofReal_div_of_pos h1f,
    ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal (hF_lt1.trans ENNReal.one_lt_top).ne, ENNReal.ofReal_toReal hΩ_lt.ne]

private lemma probDistill_real_prod_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out)
    {ρ : Matrix m m ℂ} {τ φ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hτ : τ.IsDensityMatrix)
    (hφ : IsPureState φ) (hnot : φ ∉ F_out) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hconv : ProbConvertsTo F_in F_out ρ τ) (hfid : 1 - ε ≤ uhlmannFidelity τ φ)
    (hΩ_lt : projRobustness F_in ρ < ⊤) :
    (1 - ε) * (1 - (stateOverlap F_out φ).toReal) ≤
      (projRobustness F_in ρ).toReal * (ε * (stateOverlap F_out φ).toReal) := by
  have hmono := projRobustness_mono_probConvertsTo hF_in hF_out hρ hconv
  have hτ_lt : projRobustness F_out τ < ⊤ := hmono.trans_lt hΩ_lt
  obtain ⟨σ, hσ, lam, mu, hlam, hmu, hΩ_τ, hτ_le, hσ_le⟩ :=
    exists_projRobustness_witness_of_lt_top hF_out.1 hF_out.2
      (nonempty_of_biInf_lt_top hτ_lt) hτ hτ_lt
  have hfid_eq : uhlmannFidelity τ φ = Matrix.hermTraceInner φ τ := by
    rw [hφ.uhlmannFidelity_right hτ.posSemidef, Matrix.hermTraceInner_comm]
  have hφσ_le := hermTraceInner_le_stateOverlap_toReal hF_out.1 hφ hσ
  have h1 : 1 - ε ≤ lam * (stateOverlap F_out φ).toReal := by
    have hnn := hφ.posSemidef.hermTraceInner_nonneg (Matrix.le_iff.mp hτ_le)
    rw [Matrix.hermTraceInner_sub_right, Matrix.hermTraceInner_smul_right] at hnn
    linarith [mul_le_mul_of_nonneg_left hφσ_le hlam, hfid_eq ▸ hfid]
  have h2 : 1 - (stateOverlap F_out φ).toReal ≤ mu * ε := by
    have h1φ : (1 - φ).PosSemidef := Matrix.le_iff.mp (isDensityMatrix_le_one hφ.isDensityMatrix)
    have hnn := h1φ.hermTraceInner_nonneg (Matrix.le_iff.mp hσ_le)
    rw [Matrix.hermTraceInner_sub_right, Matrix.hermTraceInner_smul_right,
      Matrix.hermTraceInner_sub_left, Matrix.hermTraceInner_sub_left,
      hermTraceInner_one_density hτ,
      hermTraceInner_one_density (hF_out.isDensityMatrix hσ)] at hnn
    linarith [mul_le_mul_of_nonneg_left
      (show 1 - Matrix.hermTraceInner φ τ ≤ ε by linarith [hfid_eq ▸ hfid]) hmu]
  have hf_lt1 := toReal_lt_one_of_lt_one
    (stateOverlap_lt_one_of_isPureState_of_notMem hF_out hφ hnot)
  have hlm_le : lam * mu ≤ (projRobustness F_in ρ).toReal :=
    (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      (by rw [hΩ_τ, ENNReal.ofReal_toReal hΩ_lt.ne]; exact hmono)
  have hmul := mul_le_mul h1 h2 (sub_nonneg.mpr hf_lt1.le) (mul_nonneg hlam ENNReal.toReal_nonneg)
  linarith [mul_le_mul_of_nonneg_right hlm_le
    (mul_nonneg hε0 (ENNReal.toReal_nonneg (a := stateOverlap F_out φ)))]

/-! ### 1. Lower Bound on Probabilistic Distillation Error -/

section ErrorLowerBound

/-- Lower bound on probabilistic distillation error in terms of projective robustness `Ω` and
target pure-state free overlap `Fφ`, honoring the `0 * ⊤ = ⊤` convention at `Ω = ⊤`. -/
def distillErrorLowerBound (Ω Fφ : ℝ≥0∞) : ℝ≥0∞ :=
  if Ω = ⊤ then 0 else ((Fφ / (1 - Fφ)) * Ω + 1)⁻¹

/-- Definitional unfolding of `distillErrorLowerBound`. -/
theorem distillErrorLowerBound_def (Ω Fφ : ℝ≥0∞) :
    distillErrorLowerBound Ω Fφ =
      if Ω = ⊤ then 0 else ((Fφ / (1 - Fφ)) * Ω + 1)⁻¹ := rfl

/-- At infinite projective robustness, the error lower bound vanishes. -/
@[simp, grind =]
theorem distillErrorLowerBound_top (Fφ : ℝ≥0∞) : distillErrorLowerBound ⊤ Fφ = 0 := by
  simp [distillErrorLowerBound_def]

/-- Explicit closed form of `distillErrorLowerBound` for finite projective robustness `Ω < ⊤`. -/
theorem distillErrorLowerBound_of_lt_top {Ω Fφ : ℝ≥0∞} (hΩ : Ω < ⊤) :
    distillErrorLowerBound Ω Fφ = ((Fφ / (1 - Fφ)) * Ω + 1)⁻¹ := by
  simp [distillErrorLowerBound_def, hΩ.ne]

/-- Explicit closed form of `distillErrorLowerBound` whenever `0 < Fφ`. -/
theorem distillErrorLowerBound_of_pos {Ω Fφ : ℝ≥0∞} (hpos : 0 < Fφ) :
    distillErrorLowerBound Ω Fφ = ((Fφ / (1 - Fφ)) * Ω + 1)⁻¹ := by
  rcases eq_or_lt_of_le (le_top (a := Ω)) with rfl | hΩ
  · rw [distillErrorLowerBound_top, ENNReal.mul_top (by
      rw [div_eq_mul_inv]; exact mul_ne_zero hpos.ne'
        (ENNReal.inv_ne_zero.mpr (tsub_le_self.trans_lt ENNReal.one_lt_top).ne)),
      top_add, ENNReal.inv_top]
  · exact distillErrorLowerBound_of_lt_top hΩ

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Projective robustness lower bound in terms of distillation error `ε > 0` and positive pure
state overlap `stateOverlap F_out φ > 0`. -/
theorem probDistill_projRobustness_lower_bound {F_in : Set (Matrix m m ℂ)}
    {F_out : Set (Matrix n n ℂ)} (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out)
    {ρ : Matrix m m ℂ} {τ φ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hτ : τ.IsDensityMatrix)
    (hφ : IsPureState φ) (hnot : φ ∉ F_out) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hFφ : 0 < stateOverlap F_out φ) (hconv : ProbConvertsTo F_in F_out ρ τ)
    (hfid : 1 - ε ≤ uhlmannFidelity τ φ) :
    ((1 - ENNReal.ofReal ε) * (1 - stateOverlap F_out φ)) /
        (ENNReal.ofReal ε * stateOverlap F_out φ) ≤ projRobustness F_in ρ := by
  rcases eq_or_lt_of_le (le_top (a := projRobustness F_in ρ)) with htop | hΩ_lt
  · rw [htop]; exact le_top
  have hF_lt1 := stateOverlap_lt_one_of_isPureState_of_notMem hF_out hφ hnot
  have hf_pos := ENNReal.toReal_pos hFφ.ne' (hF_lt1.trans ENNReal.one_lt_top).ne
  rw [← ofReal_distill_ratio hF_lt1 hFφ hε0 hε1, ← ENNReal.ofReal_toReal hΩ_lt.ne]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (mul_pos hε0 hf_pos)).mpr
    (probDistill_real_prod_le hF_in hF_out hρ hτ hφ hnot hε0.le hconv hfid hΩ_lt))

/-- Universal lower bound on probabilistic distillation error in terms of projective robustness
and target pure-state overlap. -/
theorem probDistill_error_lower_bound {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out)
    {ρ : Matrix m m ℂ} {τ φ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hτ : τ.IsDensityMatrix)
    (hφ : IsPureState φ) (hnot : φ ∉ F_out) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hconv : ProbConvertsTo F_in F_out ρ τ) (hfid : 1 - ε ≤ uhlmannFidelity τ φ) :
    distillErrorLowerBound (projRobustness F_in ρ) (stateOverlap F_out φ) ≤ ENNReal.ofReal ε := by
  rcases eq_or_lt_of_le (le_top (a := projRobustness F_in ρ)) with htop | hΩ_lt
  · rw [htop, distillErrorLowerBound_top]; exact bot_le
  have hF_lt1 := stateOverlap_lt_one_of_isPureState_of_notMem hF_out hφ hnot
  set f : ℝ := (stateOverlap F_out φ).toReal; set Ωr : ℝ := (projRobustness F_in ρ).toReal
  have h1f : 0 < 1 - f := sub_pos.mpr (toReal_lt_one_of_lt_one hF_lt1)
  have hden : 0 < (f / (1 - f)) * Ωr + 1 := by
    positivity [ENNReal.toReal_nonneg (a := stateOverlap F_out φ),
      ENNReal.toReal_nonneg (a := projRobustness F_in ρ)]
  rw [distillErrorLowerBound_of_lt_top hΩ_lt, ← ofReal_distill_lower hΩ_lt hF_lt1]
  refine ENNReal.ofReal_le_ofReal ((inv_le_iff_one_le_mul₀ hden).mpr ?_)
  have hdiv : 1 - ε ≤ (f / (1 - f)) * Ωr * ε := by
    rw [show (f / (1 - f)) * Ωr * ε = (Ωr * (ε * f)) / (1 - f) by ring, le_div_iff₀ h1f]
    exact probDistill_real_prod_le hF_in hF_out hρ hτ hφ hnot hε0 hconv hfid hΩ_lt
  linarith

/-- Explicit feasible dual witnesses `A` and `B` for projective robustness recovering the
distillation error lower bound. -/
theorem probDistill_error_dual_witness {F_out : Set (Matrix n n ℂ)} (hF_out : IsResourceSet F_out)
    {τ φ : Matrix n n ℂ} (hτ : τ.IsDensityMatrix) (hφ : IsPureState φ) (hnot : φ ∉ F_out)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hFφ : 0 < stateOverlap F_out φ)
    (hfid : 1 - ε ≤ uhlmannFidelity τ φ) :
    let Fφ : ℝ := (stateOverlap F_out φ).toReal
    let A : Matrix n n ℂ := ((1 - Fφ) / (ε * Fφ)) • φ
    let B : Matrix n n ℂ := ε⁻¹ • (1 - φ)
    A.PosSemidef ∧ B.PosSemidef ∧ B - A ∈ freeDualCone F_out ∧
      (0 < Matrix.hermTraceInner B τ →
        ((1 - ε) * (1 - Fφ)) / (ε * Fφ) ≤
          Matrix.hermTraceInner A τ / Matrix.hermTraceInner B τ) := by
  have hF_lt1 := stateOverlap_lt_one_of_isPureState_of_notMem hF_out hφ hnot
  let Fφ : ℝ := (stateOverlap F_out φ).toReal
  have hFφ_pos : 0 < Fφ := ENNReal.toReal_pos hFφ.ne' (hF_lt1.trans ENNReal.one_lt_top).ne
  have h1F_nn : 0 ≤ 1 - Fφ := sub_nonneg.mpr (toReal_lt_one_of_lt_one hF_lt1).le
  have hA : (((1 - Fφ) / (ε * Fφ)) • φ).PosSemidef :=
    hφ.posSemidef.smul (div_nonneg h1F_nn (mul_pos hε0 hFφ_pos).le)
  have hB : (ε⁻¹ • (1 - φ)).PosSemidef :=
    (Matrix.le_iff.mp (isDensityMatrix_le_one hφ.isDensityMatrix)).smul (inv_nonneg.mpr hε0.le)
  refine ⟨hA, hB, mem_freeDualCone_iff.mpr ⟨hB.isHermitian.sub hA.isHermitian, fun σ hσ ↦ ?_⟩,
    fun hBτ_pos ↦ ?_⟩
  · rw [Matrix.hermTraceInner_sub_left, Matrix.hermTraceInner_smul_left,
      Matrix.hermTraceInner_smul_left, Matrix.hermTraceInner_sub_left,
      hermTraceInner_one_density (hF_out.isDensityMatrix hσ),
      show ε⁻¹ * (1 - Matrix.hermTraceInner φ σ) -
        (1 - Fφ) / (ε * Fφ) * Matrix.hermTraceInner φ σ =
        (Fφ - Matrix.hermTraceInner φ σ) / (ε * Fφ) by field_simp [hε0.ne', hFφ_pos.ne']; ring]
    exact div_nonneg (sub_nonneg.mpr (hermTraceInner_le_stateOverlap_toReal hF_out.1 hφ hσ))
      (mul_pos hε0 hFφ_pos).le
  · have hfid_eq : Matrix.hermTraceInner φ τ = uhlmannFidelity τ φ := by
      rw [hφ.uhlmannFidelity_right hτ.posSemidef, Matrix.hermTraceInner_comm]
    have hBτ_le1 : Matrix.hermTraceInner (ε⁻¹ • (1 - φ)) τ ≤ 1 := by
      rw [Matrix.hermTraceInner_smul_left, Matrix.hermTraceInner_sub_left,
        hermTraceInner_one_density hτ, hfid_eq]
      exact (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hε0.le)).trans_eq
        (inv_mul_cancel₀ hε0.ne')
    rw [le_div_iff₀ hBτ_pos]
    refine (mul_le_mul_of_nonneg_left hBτ_le1
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hε1) h1F_nn) (mul_pos hε0 hFφ_pos).le)).trans ?_
    rw [mul_one, Matrix.hermTraceInner_smul_left, hfid_eq]
    linarith [mul_le_mul_of_nonneg_left hfid (div_nonneg h1F_nn (mul_pos hε0 hFφ_pos).le),
      show (1 - Fφ) / (ε * Fφ) * (1 - ε) = ((1 - ε) * (1 - Fφ)) / (ε * Fφ) by ring]

end ErrorLowerBound

/-! ### 2. Distillation Overhead Bounds -/

section Overhead

variable {m n_out : Type*} [Fintype m] [DecidableEq m] [Fintype n_out] [DecidableEq n_out]

/-- Many-copy distillation overhead bound in `ℝ≥0∞` via weak sub-multiplicativity of projective
robustness. -/
theorem distill_overhead_pow_bound {F_in : Set (Matrix m m ℂ)} {n : ℕ}
    {F_n : Set (Matrix (Fin n → m) (Fin n → m) ℂ)} {F_out : Set (Matrix n_out n_out ℂ)}
    (hF_in : IsResourceSet F_in) (hne_in : F_in.Nonempty) (hF_n : IsResourceSet F_n)
    (hF_out : IsResourceSet F_out) (hpow : ∀ σ ∈ F_in, tensorPow n σ ∈ F_n)
    {ρ : Matrix m m ℂ} {τ φ : Matrix n_out n_out ℂ} (hρ : ρ.IsDensityMatrix)
    (hτ : τ.IsDensityMatrix) (hφ : IsPureState φ) (hnot : φ ∉ F_out)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hFφ : 0 < stateOverlap F_out φ)
    (hconv : ProbConvertsTo F_n F_out (tensorPow n ρ) τ) (hfid : 1 - ε ≤ uhlmannFidelity τ φ) :
    ((1 - ENNReal.ofReal ε) * (1 - stateOverlap F_out φ)) /
        (ENNReal.ofReal ε * stateOverlap F_out φ) ≤ (projRobustness F_in ρ) ^ n :=
  (probDistill_projRobustness_lower_bound hF_n hF_out (isDensityMatrix_tensorPow n hρ) hτ hφ hnot
    hε0 hε1 hFφ hconv hfid).trans (projRobustness_tensorPow_le hF_in hne_in hpow hρ)

/-- Logarithmic many-copy distillation overhead bound for a resourceful input state with finite
projective robustness. -/
theorem distill_overhead_log_bound {F_in : Set (Matrix m m ℂ)} {n : ℕ}
    {F_n : Set (Matrix (Fin n → m) (Fin n → m) ℂ)} {F_out : Set (Matrix n_out n_out ℂ)}
    (hF_in : IsResourceSet F_in) (hF_n : IsResourceSet F_n) (hF_out : IsResourceSet F_out)
    (hpow : ∀ σ ∈ F_in, tensorPow n σ ∈ F_n) {ρ : Matrix m m ℂ} {τ φ : Matrix n_out n_out ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ_not : ρ ∉ F_in) (hΩ_lt : projRobustness F_in ρ < ⊤)
    (hτ : τ.IsDensityMatrix) (hφ : IsPureState φ) (hnot : φ ∉ F_out)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hFφ : 0 < stateOverlap F_out φ)
    (hconv : ProbConvertsTo F_n F_out (tensorPow n ρ) τ) (hfid : 1 - ε ≤ uhlmannFidelity τ φ) :
    Real.log (((1 - ε) * (1 - (stateOverlap F_out φ).toReal)) /
        (ε * (stateOverlap F_out φ).toReal)) /
      Real.log (projRobustness F_in ρ).toReal ≤ (n : ℝ) := by
  have hF_lt1 := stateOverlap_lt_one_of_isPureState_of_notMem hF_out hφ hnot
  have hΩ_gt1 := one_lt_toReal_of_one_lt (lt_of_le_of_ne (one_le_projRobustness hF_in.1 hρ)
    fun h1 ↦ hρ_not ((projRobustness_eq_one_iff hF_in hρ).mp h1.symm)) hΩ_lt
  rw [div_le_iff₀ (Real.log_pos hΩ_gt1), ← Real.log_pow]
  refine Real.log_le_log (div_pos (mul_pos (sub_pos.mpr hε1)
    (sub_pos.mpr (toReal_lt_one_of_lt_one hF_lt1)))
    (mul_pos hε0 (ENNReal.toReal_pos hFφ.ne' (hF_lt1.trans ENNReal.one_lt_top).ne))) ?_
  refine (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (by linarith) n)).mp ?_
  rw [ofReal_distill_ratio hF_lt1 hFφ hε0 hε1.le, ENNReal.ofReal_pow (by linarith),
    ENNReal.ofReal_toReal hΩ_lt.ne]
  exact distill_overhead_pow_bound hF_in (nonempty_of_biInf_lt_top hΩ_lt) hF_n hF_out
    hpow hρ hτ hφ hnot hε0 hε1.le hFφ hconv hfid

end Overhead

/-! ### 3. Comparison with the Eigenvalue Bound and Full-Rank Counterexample -/

/-- Comparison of the projective robustness distillation error bound with the eigenvalue bound,
showing that projective robustness is never weaker and the bound is independent of success
probability. -/
theorem probDistill_eigenvalue_bound {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out)
    {ρ : Matrix m m ℂ} {τ φ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hτ : τ.IsDensityMatrix)
    (hφ : IsPureState φ) (hnot : φ ∉ F_out) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hconv : ProbConvertsTo F_in F_out ρ τ) (hfid : 1 - ε ≤ uhlmannFidelity τ φ) :
    (ENNReal.ofReal (minEigenvalue ρ) * (1 - stateOverlap F_out φ)) / robustness F_in ρ ≤
        (1 - stateOverlap F_out φ) / projRobustness F_in ρ ∧
      (1 - stateOverlap F_out φ) / projRobustness F_in ρ ≤ ENNReal.ofReal ε := by
  set c : ℝ≥0∞ := 1 - stateOverlap F_out φ
  constructor
  · set lamMin : ℝ≥0∞ := ENNReal.ofReal (minEigenvalue ρ)
    rcases eq_or_ne lamMin 0 with h0 | hlam0; · simp [h0]
    rcases eq_or_ne (robustness F_in ρ) ⊤ with htop | hRtop; · simp [htop]
    have hR0 := (zero_lt_one.trans_le (one_le_robustness hF_in.1 hρ)).ne'
    calc (lamMin * c) / robustness F_in ρ
        = c * (robustness F_in ρ * lamMin⁻¹)⁻¹ := by
          rw [ENNReal.mul_inv (Or.inl hR0) (Or.inl hRtop), inv_inv, div_eq_mul_inv]; ring
      _ ≤ c * (projRobustness F_in ρ)⁻¹ := mul_le_mul' le_rfl
          (ENNReal.inv_le_inv.mpr (projRobustness_le_robustness_mul_inv_minEigenvalue hF_in hρ))
      _ = c / projRobustness F_in ρ := (div_eq_mul_inv c _).symm
  · rcases eq_or_lt_of_le (le_top (a := projRobustness F_in ρ)) with htop | hΩ_lt
    · rw [htop, ENNReal.div_top]; exact bot_le
    have hF_lt1 := stateOverlap_lt_one_of_isPureState_of_notMem hF_out hφ hnot
    have hΩ1 := one_le_projRobustness hF_in.1 hρ
    have hc0 : c ≠ 0 := (tsub_pos_of_lt hF_lt1).ne'
    set d : ℝ≥0∞ := (stateOverlap F_out φ / c) * projRobustness F_in ρ + 1
    have hcd_le : c * d ≤ projRobustness F_in ρ := calc
      c * d = stateOverlap F_out φ * projRobustness F_in ρ + c := by
            rw [mul_add, ← mul_assoc, mul_one,
              ENNReal.mul_div_cancel hc0 (tsub_le_self.trans_lt ENNReal.one_lt_top).ne]
        _ ≤ stateOverlap F_out φ * projRobustness F_in ρ + c * projRobustness F_in ρ :=
            add_le_add le_rfl (by simpa only [mul_one] using mul_le_mul' le_rfl hΩ1)
        _ = projRobustness F_in ρ := by
            rw [← add_mul, add_tsub_cancel_of_le hF_lt1.le, one_mul]
    refine (?_ : c / projRobustness F_in ρ ≤ d⁻¹).trans (by
      rw [← distillErrorLowerBound_of_lt_top hΩ_lt]
      exact probDistill_error_lower_bound hF_in hF_out hρ hτ hφ hnot hε0 hconv hfid)
    rw [ENNReal.div_le_iff (zero_lt_one.trans_le hΩ1).ne' hΩ_lt.ne, mul_comm, ← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (zero_lt_one.trans_le le_add_self).ne')
      (Or.inl (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top
        (ENNReal.div_lt_top (hF_lt1.trans ENNReal.one_lt_top).ne hc0) hΩ_lt,
        ENNReal.one_lt_top⟩).ne)).mpr hcd_le

/-- Single-qubit counterexample showing that a full-rank state can probabilistically convert into
a resourceful pure state when the input state has infinite generalised robustness. -/
theorem fang_liu_counterexample :
    let F : Set (Matrix (Fin 2) (Fin 2) ℂ) := {pureState (EuclideanSpace.single 0 1)}
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let φ : Matrix (Fin 2) (Fin 2) ℂ := pureState (EuclideanSpace.single 1 1)
    IsAffineResourceSet F ∧ ρ.IsDensityMatrix ∧ ρ.PosDef ∧ IsPureState φ ∧ φ ∉ F ∧
      (∃ Φ : Matrix (Fin 2) (Fin 2) ℂ →CP Matrix (Fin 2) (Fin 2) ℂ,
        IsFreeOp F F Φ ∧ Φ ρ = (1 / 2 : ℝ) • φ) ∧
      ProbConvertsTo F F ρ φ := by
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • 1; let φ := pureState e1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hφ : IsPureState φ := ⟨e1, by simp [e1], rfl⟩
  have hρ_dm : ρ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨Matrix.PosSemidef.one.smul (by norm_num), by simp [ρ, Complex.real_smul, Matrix.trace]⟩
  have hnot : φ ∉ ({pureState e0} : Set _) := fun hmem ↦ by
    have h11 := congrFun (congrFun (Set.mem_singleton_iff.mp hmem) 1) 1
    simp [φ, e0, e1, EuclideanSpace.single] at h11
  let Φ := measurePrepareCP φ φ hφ.posSemidef hφ.posSemidef
  have hΦ_free : IsFreeOp {pureState e0} {pureState e0} Φ :=
    ⟨(hsAdjoint_one_le_one_iff_trace_le Φ).mp (by
      rw [hsAdjoint_measurePrepareCP, Matrix.mul_one, hφ.trace, one_smul]
      exact isDensityMatrix_le_one hφ.isDensityMatrix), fun σ hσ ↦ by
      rcases Set.mem_singleton_iff.mp hσ with rfl
      have horth : Matrix.hermTraceInner φ (pureState e0) = 0 := by
        rw [Matrix.hermTraceInner_def, show φ * pureState e0 = 0 by
          ext i j; simp [φ, e0, e1, Matrix.mul_apply, EuclideanSpace.single],
          Matrix.trace_zero, Complex.zero_re]
      refine ⟨pureState e0, Set.mem_singleton _, 0, le_rfl, zero_le_one, ?_⟩
      rw [measurePrepareCP_hermitian_apply _ _ _ _ (isDensityMatrix_pureState he0).isHermitian,
        horth, zero_smul, zero_smul]⟩
  have hΦ_ρ : Φ ρ = (1 / 2 : ℝ) • φ := by
    rw [measurePrepareCP_hermitian_apply _ _ _ _ hρ_dm.isHermitian,
      Matrix.hermTraceInner_smul_right, Matrix.hermTraceInner_comm,
      hermTraceInner_one_density hφ.isDensityMatrix, mul_one]
  exact ⟨isAffineResourceSet_singleton (isDensityMatrix_pureState he0), hρ_dm,
    Matrix.PosDef.one.smul (by norm_num), hφ, hnot, ⟨Φ, hΦ_free, hΦ_ρ⟩,
    probConvertsTo_of_exact hΦ_free (by norm_num) hφ.isDensityMatrix hΦ_ρ⟩

/-! ### 4. Isotropic-Like States and Achievable Distillation Fidelity -/

section IsotropicAndAchievable

/-- Isotropic-like state `(1 - ε) • φ + ε • ((lam - 1)⁻¹ • (lam • σ - φ))` interpolating between
a target pure state `φ` and its complementary noise state `(lam - 1)⁻¹ • (lam • σ - φ)`. -/
def isotropicState {m : Type*} (φ σ : Matrix m m ℂ) (lam ε : ℝ) : Matrix m m ℂ :=
  (1 - ε) • φ + ε • ((lam - 1)⁻¹ • (lam • σ - φ))

/-- Definitional unfolding of `isotropicState`. -/
theorem isotropicState_def {m : Type*} (φ σ : Matrix m m ℂ) (lam ε : ℝ) :
    isotropicState φ σ lam ε = (1 - ε) • φ + ε • ((lam - 1)⁻¹ • (lam • σ - φ)) := rfl

/-- `isotropicState φ σ lam ε` is a valid density matrix whenever `1 < lam`, `φ ≤ lam • σ`, and
`0 ≤ ε ≤ 1`. -/
theorem isotropicState_isDensityMatrix {m : Type*} [Fintype m] {φ σ : Matrix m m ℂ}
    (hφ : φ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) {lam ε : ℝ} (hlam : 1 < lam)
    (hle : φ ≤ lam • σ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (isotropicState φ σ lam ε).IsDensityMatrix := by
  have hlam1 : 0 < lam - 1 := sub_pos.mpr hlam
  have hω_tr : ((lam - 1)⁻¹ • (lam • σ - φ)).trace = 1 := by
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, hσ.trace, hφ.trace,
      Complex.real_smul, Complex.real_smul, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hlam1.ne', Complex.ofReal_one]
  refine Matrix.isDensityMatrix_iff.mpr
    ⟨(hφ.posSemidef.smul (sub_nonneg.mpr hε1)).add
      (((Matrix.le_iff.mp hle).smul (inv_nonneg.mpr hlam1.le)).smul hε0), ?_⟩
  rw [isotropicState_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hφ.trace, hω_tr,
    Complex.real_smul, Complex.real_smul, mul_one, mul_one, ← Complex.ofReal_add,
    sub_add_cancel, Complex.ofReal_one]

private lemma isotropicState_sandwich {m : Type*} (φ σ : Matrix m m ℂ) {lam ε : ℝ}
    (hlam : 1 < lam) :
    ((1 - ε) * lam) • σ - isotropicState φ σ lam ε =
      ((1 - ε) - ε * (lam - 1)⁻¹) • (lam • σ - φ) := by
  have hlam1 : ((lam : ℂ) - 1) ≠ 0 := by exact_mod_cast (sub_pos.mpr hlam).ne'
  ext i j; simp only [isotropicState_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Complex.real_smul]; push_cast; field_simp [hlam1]; ring

private lemma alpha_nonneg_of_le {lam ε : ℝ} (hlam : 1 < lam) (hε_le : ε ≤ 1 - lam⁻¹) :
    0 ≤ (1 - ε) - ε * (lam - 1)⁻¹ := by
  have hlam_pos : 0 < lam := by linarith
  have h2 := mul_le_mul_of_nonneg_right hε_le hlam_pos.le
  rw [sub_mul, one_mul, inv_mul_cancel₀ hlam_pos.ne'] at h2
  rw [sub_nonneg, mul_inv_le_iff₀ (sub_pos.mpr hlam)]; linarith

private lemma one_sub_nonneg_of_le_sub_inv {lam ε : ℝ} (hlam : 1 < lam)
    (hε_le : ε ≤ 1 - lam⁻¹) : 0 ≤ 1 - ε :=
  sub_nonneg.mpr (hε_le.trans (by linarith [inv_pos.mpr (by linarith : 0 < lam)]))

private lemma rMax_sigma_isotropicState_le {m : Type*} {φ σ : Matrix m m ℂ}
    (hφ : φ.PosSemidef) {lam ε : ℝ} (hlam : 1 < lam) (hε0 : 0 < ε) (hε_le : ε ≤ 1 - lam⁻¹) :
    rMax σ (isotropicState φ σ lam ε) ≤ ENNReal.ofReal ((lam - 1) / (ε * lam)) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam; have hlam1 : 0 < lam - 1 := sub_pos.mpr hlam
  set β : ℝ := ε * lam * (lam - 1)⁻¹
  have hβ_pos : 0 < β := mul_pos (mul_pos hε0 hlam_pos) (inv_pos.mpr hlam1)
  have hβ_le : β • σ ≤ isotropicState φ σ lam ε := by
    rw [Matrix.le_iff, show isotropicState φ σ lam ε - β • σ =
      ((1 - ε) - ε * (lam - 1)⁻¹) • φ by
      ext i j; simp only [isotropicState_def, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Complex.real_smul, β]; push_cast; ring]
    exact hφ.smul (alpha_nonneg_of_le hlam hε_le)
  refine rMax_le_of_le (div_nonneg hlam1.le (mul_pos hε0 hlam_pos).le) ?_
  rw [show (lam - 1) / (ε * lam) = β⁻¹ by
      dsimp only [β]; field_simp [hlam1.ne', hε0.ne', hlam_pos.ne'], Matrix.le_iff]
  have hscaled := (Matrix.le_iff.mp hβ_le).smul (inv_nonneg.mpr hβ_pos.le)
  rwa [smul_sub, smul_smul, inv_mul_cancel₀ hβ_pos.ne', one_smul] at hscaled

private lemma isotropicState_mul_bound {lam ε : ℝ} (hlam : 1 < lam) (hε0 : 0 < ε)
    (hε_le : ε ≤ 1 - lam⁻¹) {a b : ℝ≥0∞}
    (ha : a ≤ ENNReal.ofReal ((1 - ε) * lam)) (hb : b ≤ ENNReal.ofReal ((lam - 1) / (ε * lam))) :
    a * b ≤ ENNReal.ofReal (((1 - ε) / ε) * (lam - 1)) := by
  have hlam_pos : 0 < lam := by linarith
  refine (mul_le_mul' ha hb).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (one_sub_nonneg_of_le_sub_inv hlam hε_le) hlam_pos.le)]
  congr 1; field_simp [hε0.ne', hlam_pos.ne']

private lemma projRobustness_isotropicState_le {m : Type*} {F : Set (Matrix m m ℂ)}
    {φ σ : Matrix m m ℂ} (hφ : φ.PosSemidef) (hσ : σ ∈ F) {lam ε : ℝ} (hlam : 1 < lam)
    (hle : φ ≤ lam • σ) (hε0 : 0 < ε) (hε_le : ε ≤ 1 - lam⁻¹) :
    projRobustness F (isotropicState φ σ lam ε) ≤ ENNReal.ofReal (((1 - ε) / ε) * (lam - 1)) :=
  (projRobustness_le_mul hσ).trans (isotropicState_mul_bound hlam hε0 hε_le
    (rMax_le_of_le (mul_nonneg (one_sub_nonneg_of_le_sub_inv hlam hε_le) (by linarith))
      (Matrix.le_iff.mpr (by rw [isotropicState_sandwich φ σ hlam]
                             exact (Matrix.le_iff.mp hle).smul (alpha_nonneg_of_le hlam hε_le))))
    (rMax_sigma_isotropicState_le hφ hlam hε0 hε_le))

private lemma error_to_real_omega_bound {Ω R : ℝ≥0∞} {ε : ℝ}
    (hΩ_lt : Ω < ⊤) (hR_gt1 : 1 < R) (hR_lt : R < ⊤) (hε0 : 0 ≤ ε)
    (hε : (Ω / (R - 1) + 1)⁻¹ ≤ ENNReal.ofReal ε) :
    0 < ε ∧ ((1 - ε) / ε) * (R.toReal - 1) ≤ Ω.toReal := by
  have hlam1 : 0 < R.toReal - 1 := sub_pos.mpr (one_lt_toReal_of_one_lt hR_gt1 hR_lt)
  have hden : 0 < Ω.toReal / (R.toReal - 1) + 1 := by
    positivity [ENNReal.toReal_nonneg (a := Ω)]
  have hreal : (Ω.toReal / (R.toReal - 1) + 1)⁻¹ ≤ ε :=
    (ENNReal.ofReal_le_ofReal_iff hε0).mp (by
      rwa [ENNReal.ofReal_inv_of_pos hden, ENNReal.ofReal_add (div_nonneg ENNReal.toReal_nonneg
        hlam1.le) zero_le_one, ENNReal.ofReal_div_of_pos hlam1, ENNReal.ofReal_sub R.toReal
        zero_le_one, ENNReal.ofReal_one, ENNReal.ofReal_toReal hΩ_lt.ne,
        ENNReal.ofReal_toReal hR_lt.ne])
  have hε_pos : 0 < ε := lt_of_lt_of_le (inv_pos.mpr hden) hreal
  refine ⟨hε_pos, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hε_pos]
  have h2 := mul_le_mul_of_nonneg_right
    (show 1 - ε ≤ (Ω.toReal / (R.toReal - 1)) * ε by
      linarith [(inv_le_iff_one_le_mul₀ hden).mp hreal]) hlam1.le
  rw [mul_assoc, mul_comm ε (R.toReal - 1), ← mul_assoc, div_mul_cancel₀ _ hlam1.ne'] at h2
  linarith

private lemma exists_probDistill_core {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out) (hne_out : F_out.Nonempty)
    {ρ : Matrix m m ℂ} {φ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hφ : IsPureState φ)
    {R : ℝ≥0∞} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hε : (projRobustness F_in ρ / (R - 1) + 1)⁻¹ ≤ ENNReal.ofReal ε) (hR_gt1 : 1 < R)
    (hinf : projRobustness F_in ρ = ⊤ → R < ⊤ → ProbConvertsTo F_in F_out ρ φ)
    (hfin : projRobustness F_in ρ < ⊤ → R < ⊤ → 0 < ε →
      ((1 - ε) / ε) * (R.toReal - 1) ≤ (projRobustness F_in ρ).toReal →
      ∃ σ ∈ F_out, φ ≤ R.toReal • σ ∧
        (ε ≤ 1 - R.toReal⁻¹ →
          ProbConvertsTo F_in F_out ρ (isotropicState φ σ R.toReal ε))) :
    ∃ τ : Matrix n n ℂ,
      τ.IsDensityMatrix ∧ ProbConvertsTo F_in F_out ρ τ ∧ 1 - ε ≤ uhlmannFidelity τ φ := by
  rcases eq_or_lt_of_le (le_top (a := R)) with rfl | hR_lt
  · have hε_ge1 : 1 ≤ ε := by simpa using hε
    obtain ⟨σ₀, hσ₀⟩ := hne_out
    exact ⟨σ₀, hF_out.isDensityMatrix hσ₀, probConvertsTo_of_mem_out hF_in hF_out hρ hσ₀, by
      rw [le_antisymm hε1 hε_ge1, sub_self]; exact uhlmannFidelity_nonneg _ _⟩
  rcases eq_or_lt_of_le (le_top (a := projRobustness F_in ρ)) with hΩ_top | hΩ_lt
  · exact ⟨φ, hφ.isDensityMatrix, hinf hΩ_top hR_lt,
      by rw [uhlmannFidelity_self hφ.isDensityMatrix]; linarith⟩
  obtain ⟨hε_pos, hΩ_ge⟩ := error_to_real_omega_bound hΩ_lt hR_gt1 hR_lt hε0 hε
  obtain ⟨σ, hσ, hle, hconv_iso⟩ := hfin hΩ_lt hR_lt hε_pos hΩ_ge
  have hlam_gt1 := one_lt_toReal_of_one_lt hR_gt1 hR_lt
  have hσ_dm := hF_out.isDensityMatrix hσ
  rcases le_or_gt ε (1 - R.toReal⁻¹) with hsmall | hlarge
  · have hτ := isotropicState_isDensityMatrix hφ.isDensityMatrix hσ_dm hlam_gt1 hle hε0 hε1
    refine ⟨isotropicState φ σ R.toReal ε, hτ, hconv_iso hsmall, ?_⟩
    rw [hφ.uhlmannFidelity_right hτ.posSemidef, isotropicState_def,
      Matrix.hermTraceInner_add_left, Matrix.hermTraceInner_smul_left,
      Matrix.hermTraceInner_smul_left, Matrix.hermTraceInner_smul_left,
      hermTraceInner_pureState_self hφ, mul_one]
    linarith [mul_nonneg hε0 (mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hlam_gt1).le)
      ((Matrix.le_iff.mp hle).hermTraceInner_nonneg hφ.posSemidef))]
  · refine ⟨σ, hσ_dm, probConvertsTo_of_mem_out hF_in hF_out hρ hσ, ?_⟩
    rw [hφ.uhlmannFidelity_right hσ_dm.posSemidef, Matrix.hermTraceInner_comm]
    have hnn := hφ.posSemidef.hermTraceInner_nonneg (Matrix.le_iff.mp hle)
    rw [Matrix.hermTraceInner_sub_right, Matrix.hermTraceInner_smul_right,
      hermTraceInner_pureState_self hφ] at hnn
    linarith [(inv_le_iff_one_le_mul₀ (show 0 < R.toReal by linarith)).mpr (by linarith)]

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Achievable probabilistic distillation fidelity in any convex resource theory via standard
robustness of the target pure state. -/
theorem exists_probDistill_of_convex {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsConvexResourceSet F_in) (hF_out : IsConvexResourceSet F_out)
    (hne_out : F_out.Nonempty) {ρ : Matrix m m ℂ} {φ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hφ : IsPureState φ) (hnot : φ ∉ F_out)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hε : (projRobustness F_in ρ / (stdRobustness F_out φ - 1) + 1)⁻¹ ≤ ENNReal.ofReal ε) :
    ∃ τ : Matrix n n ℂ,
      τ.IsDensityMatrix ∧ ProbConvertsTo F_in F_out ρ τ ∧ 1 - ε ≤ uhlmannFidelity τ φ := by
  have hF_out_res := hF_out.toIsResourceSet
  have hR_gt1 : 1 < stdRobustness F_out φ := lt_of_le_of_ne
    (one_le_stdRobustness hF_out_res.1 hφ.isDensityMatrix)
    (fun h1 ↦ hnot ((stdRobustness_eq_one_iff hF_out_res hφ.isDensityMatrix).mp h1.symm))
  refine exists_probDistill_core hF_in.toIsResourceSet hF_out_res hne_out hρ hφ hε0 hε1 hε hR_gt1
    (fun hΩ hR ↦ probConvertsTo_of_convex_of_projRobustness_eq_top hF_in hF_out hρ
      hφ.isDensityMatrix hΩ hR) fun hΩ_lt hR_lt hε_pos hΩ_ge ↦ ?_
  obtain ⟨σ, hσ, hR_eq⟩ := exists_stdRobustness_eq hF_out_res.1 hF_out_res.2 hne_out φ
  obtain ⟨lam, hlam_nn, hlam_eq, hcone⟩ :=
    exists_mem_of_rMaxFree_lt_top hF_out_res.1 hF_out_res.2 (hR_eq ▸ hR_lt)
  rw [show lam = (stdRobustness F_out φ).toReal by
    rw [hR_eq, ← hlam_eq, ENNReal.toReal_ofReal hlam_nn]] at hcone
  have hle : φ ≤ (stdRobustness F_out φ).toReal • σ :=
    Matrix.le_iff.mpr (freeCone_posSemidef hF_out_res.1 hcone)
  have hlam_gt1 := one_lt_toReal_of_one_lt hR_gt1 hR_lt
  refine ⟨σ, hσ, hle, fun hsmall ↦ probConvertsTo_of_convex_of_freeProjRobustness_le hF_in hF_out
    hρ (isotropicState_isDensityMatrix hφ.isDensityMatrix (hF_out_res.isDensityMatrix hσ)
      hlam_gt1 hle hε0 hε1) hΩ_lt ?_⟩
  refine ((freeProjRobustness_le_mul hσ).trans (isotropicState_mul_bound hlam_gt1 hε_pos hsmall
    (rMaxFree_le_of_mem (mul_nonneg (one_sub_nonneg_of_le_sub_inv hlam_gt1 hsmall) (by linarith))
      (by rw [isotropicState_sandwich φ σ hlam_gt1]
          exact smul_mem_freeCone (alpha_nonneg_of_le hlam_gt1 hsmall) hcone))
    (rMax_sigma_isotropicState_le hφ.posSemidef hlam_gt1 hε_pos hsmall))).trans ?_
  rw [← ENNReal.ofReal_toReal hΩ_lt.ne]; exact ENNReal.ofReal_le_ofReal hΩ_ge

/-- Achievable probabilistic distillation fidelity in an affine resource theory via generalised
robustness of the target pure state. -/
theorem exists_probDistill_of_affine {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsAffineResourceSet F_in) (hF_out : IsConvexResourceSet F_out)
    (hne_out : F_out.Nonempty) {ρ : Matrix m m ℂ} {φ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hφ : IsPureState φ) (hnot : φ ∉ F_out)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hε : (projRobustness F_in ρ / (robustness F_out φ - 1) + 1)⁻¹ ≤ ENNReal.ofReal ε) :
    ∃ τ : Matrix n n ℂ,
      τ.IsDensityMatrix ∧ ProbConvertsTo F_in F_out ρ τ ∧ 1 - ε ≤ uhlmannFidelity τ φ := by
  have hF_out_res := hF_out.toIsResourceSet
  have hR_gt1 : 1 < robustness F_out φ := lt_of_le_of_ne
    (one_le_robustness hF_out_res.1 hφ.isDensityMatrix)
    (fun h1 ↦ hnot ((robustness_eq_one_iff hF_out_res hφ.isDensityMatrix).mp h1.symm))
  refine exists_probDistill_core hF_in.toIsConvexResourceSet.toIsResourceSet hF_out_res hne_out hρ
    hφ hε0 hε1 hε hR_gt1 (fun hΩ hR ↦ probConvertsTo_of_affine_of_projRobustness_eq_top hF_in
      hF_out_res hρ hφ.isDensityMatrix hΩ hR) fun hΩ_lt hR_lt hε_pos hΩ_ge ↦ ?_
  obtain ⟨σ, hσ, hR_eq⟩ := exists_robustness_eq hF_out_res.1 hF_out_res.2 hne_out φ
  obtain ⟨lam, hlam_nn, hlam_eq, hle⟩ := exists_le_of_rMax_lt_top (hR_eq ▸ hR_lt)
  rw [show lam = (robustness F_out φ).toReal by
    rw [hR_eq, ← hlam_eq, ENNReal.toReal_ofReal hlam_nn]] at hle
  have hlam_gt1 := one_lt_toReal_of_one_lt hR_gt1 hR_lt
  refine ⟨σ, hσ, hle, fun hsmall ↦ probConvertsTo_of_affine_of_projRobustness_le hF_in hF_out_res
    hρ (isotropicState_isDensityMatrix hφ.isDensityMatrix (hF_out_res.isDensityMatrix hσ)
      hlam_gt1 hle hε0 hε1) hΩ_lt ?_⟩
  exact (projRobustness_isotropicState_le hφ.posSemidef hσ hlam_gt1 hle hε_pos hsmall).trans
    (by rw [← ENNReal.ofReal_toReal hΩ_lt.ne]; exact ENNReal.ofReal_le_ofReal hΩ_ge)

end IsotropicAndAchievable

/-! ### 5. Tight Golden-State Distillation Error and Resourcefulness Bounds -/

section TightErrorAndResourcefulness

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Infimum of distillation error `1 - F(Φ(ρ) / Tr Φ(ρ), φ)` over all free probabilistic
operations `Φ` succeeding with nonzero probability on `ρ`. -/
def infDistillError (F_in : Set (Matrix m m ℂ)) (F_out : Set (Matrix n n ℂ))
    (ρ : Matrix m m ℂ) (φ : Matrix n n ℂ) : ℝ≥0∞ :=
  ⨅ (Φ : Matrix m m ℂ →CP Matrix n n ℂ) (_ : IsFreeOp F_in F_out Φ)
    (_ : 0 < (Φ ρ).trace.re),
    ENNReal.ofReal (1 - uhlmannFidelity (((Φ ρ).trace.re)⁻¹ • Φ ρ) φ)

/-- Definitional unfolding of `infDistillError`. -/
theorem infDistillError_def (F_in : Set (Matrix m m ℂ)) (F_out : Set (Matrix n n ℂ))
    (ρ : Matrix m m ℂ) (φ : Matrix n n ℂ) :
    infDistillError F_in F_out ρ φ =
      ⨅ (Φ : Matrix m m ℂ →CP Matrix n n ℂ) (_ : IsFreeOp F_in F_out Φ)
        (_ : 0 < (Φ ρ).trace.re),
        ENNReal.ofReal (1 - uhlmannFidelity (((Φ ρ).trace.re)⁻¹ • Φ ρ) φ) := rfl

private lemma cpMap_posSemidef (Φ : Matrix m m ℂ →CP Matrix n n ℂ) {X : Matrix m m ℂ}
    (hX : X.PosSemidef) : (Φ X).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp
    (map_zero Φ ▸ OrderHomClass.mono Φ (Matrix.nonneg_iff_posSemidef.mpr hX))

private lemma infDistillError_le_of_probConvertsTo {F_in : Set (Matrix m m ℂ)}
    {F_out : Set (Matrix n n ℂ)} {ρ : Matrix m m ℂ} {τ φ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hτ : τ.IsDensityMatrix) (hφ : IsPureState φ)
    {ε : ℝ} (hconv : ProbConvertsTo F_in F_out ρ τ) (hfid : 1 - ε ≤ uhlmannFidelity τ φ) :
    infDistillError F_in F_out ρ φ ≤ ENNReal.ofReal ε := by
  obtain ⟨Φ, hΦ, htr, hlim⟩ := probConvertsTo_iff_seq.mp hconv
  have hcont : Continuous (fun X : Matrix n n ℂ ↦ Matrix.hermTraceInner X φ) := by
    change Continuous (Complex.reCLM.comp (((Matrix.traceLinearMap n ℂ ℂ).restrictScalars ℝ).comp
      (LinearMap.mulRight ℝ φ)).toContinuousLinearMap)
    exact ContinuousLinearMap.continuous _
  have hle_lim : infDistillError F_in F_out ρ φ ≤
      ENNReal.ofReal (1 - Matrix.hermTraceInner τ φ) :=
    ge_of_tendsto'
      ((ENNReal.continuous_ofReal.comp (continuous_const.sub hcont)).tendsto τ |>.comp hlim)
      fun k ↦ by
        change infDistillError F_in F_out ρ φ ≤
          ENNReal.ofReal (1 - Matrix.hermTraceInner (((Φ k ρ).trace.re)⁻¹ • Φ k ρ) φ)
        rw [← hφ.uhlmannFidelity_right ((cpMap_posSemidef (Φ k) hρ.posSemidef).smul
          (inv_nonneg.mpr (htr k).le)), infDistillError_def]
        exact iInf_le_of_le (Φ k) (iInf_le_of_le (hΦ k) (iInf_le _ (htr k)))
  rw [← hφ.uhlmannFidelity_right hτ.posSemidef] at hle_lim
  exact hle_lim.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- Universal lower bound on `infDistillError` by `distillErrorLowerBound`. -/
theorem distillErrorLowerBound_le_infDistillError {F_in : Set (Matrix m m ℂ)}
    {F_out : Set (Matrix n n ℂ)} (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out)
    {ρ : Matrix m m ℂ} {φ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (hφ : IsPureState φ) (hnot : φ ∉ F_out) :
    distillErrorLowerBound (projRobustness F_in ρ) (stateOverlap F_out φ) ≤
      infDistillError F_in F_out ρ φ := by
  rw [infDistillError_def]
  refine le_iInf fun Φ ↦ le_iInf fun hΦ ↦ le_iInf fun htr ↦ ?_
  have hτ := isDensityMatrix_inv_re_trace_smul (cpMap_posSemidef Φ hρ.posSemidef) htr
  exact probDistill_error_lower_bound hF_in hF_out hρ hτ hφ hnot
    (sub_nonneg.mpr (uhlmannFidelity_le_one hτ hφ.isDensityMatrix))
    (probConvertsTo_iff.mpr (subset_closure ⟨Φ, hΦ, htr, rfl⟩)) (by linarith)

private lemma distillErrorLowerBound_eq_inv_rob {Ω Fφ : ℝ≥0∞} (hpos : 0 < Fφ) (hlt : Fφ < 1) :
    distillErrorLowerBound Ω Fφ = (Ω / (Fφ⁻¹ - 1) + 1)⁻¹ := by
  rw [distillErrorLowerBound_of_pos hpos]
  have hF_ne : Fφ ≠ ⊤ := (hlt.trans ENNReal.one_lt_top).ne
  have hf_pos : 0 < Fφ.toReal := ENNReal.toReal_pos hpos.ne' hF_ne
  have hf_lt1 := toReal_lt_one_of_lt_one hlt
  have hcoeff : Fφ / (1 - Fφ) = (Fφ⁻¹ - 1)⁻¹ := by
    rw [← ENNReal.ofReal_toReal hF_ne, ← ENNReal.ofReal_inv_of_pos hf_pos, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 hf_pos.le, ← ENNReal.ofReal_div_of_pos (sub_pos.mpr hf_lt1),
      ← ENNReal.ofReal_sub Fφ.toReal⁻¹ zero_le_one,
      ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr ((one_lt_inv₀ hf_pos).mpr hf_lt1))]
    congr 1; field_simp [hf_pos.ne', (sub_pos.mpr hf_lt1).ne']
  rw [hcoeff, div_eq_mul_inv, mul_comm]

private lemma exists_probDistill_of_isMax {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsConvexResourceSet F_in) (hF_out : IsConvexResourceSet F_out)
    {ρ : Matrix m m ℂ} {φ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hφ : IsPureState φ)
    (hlt : robustness F_out φ < ⊤) (hnot : φ ∉ F_out)
    (hmax : ∀ ω : Matrix n n ℂ, ω.IsDensityMatrix → robustness F_out ω ≤ robustness F_out φ)
    (hcase : IsAffineResourceSet F_in ∨ robustness F_out φ = stdRobustness F_out φ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hε : distillErrorLowerBound (projRobustness F_in ρ) (stateOverlap F_out φ) ≤
      ENNReal.ofReal ε) :
    ∃ τ : Matrix n n ℂ,
      τ.IsDensityMatrix ∧ ProbConvertsTo F_in F_out ρ τ ∧ 1 - ε ≤ uhlmannFidelity τ φ := by
  have hne_out := nonempty_of_biInf_lt_top hlt
  have hε_rob : (projRobustness F_in ρ / (robustness F_out φ - 1) + 1)⁻¹ ≤ ENNReal.ofReal ε := by
    rwa [robustness_eq_inv_stateOverlap_of_isMax hF_out hφ hlt hmax,
      ← distillErrorLowerBound_eq_inv_rob (zero_lt_stateOverlap_of_isMax hF_out hφ hlt hmax)
        (stateOverlap_lt_one_of_isPureState_of_notMem hF_out.toIsResourceSet hφ hnot)]
  rcases hcase with haff | heq
  · exact exists_probDistill_of_affine haff hF_out hne_out hρ hφ hnot hε0 hε1 hε_rob
  · exact exists_probDistill_of_convex hF_in hF_out hne_out hρ hφ hnot hε0 hε1 (by rwa [← heq])

private lemma distillErrorLowerBound_le_iff_inv_le {Ω Fφ : ℝ≥0∞} {ε : ℝ}
    (hF_lt1 : Fφ < 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hndeg : Ω < ⊤ ∨ 0 < ε) :
    distillErrorLowerBound Ω Fφ ≤ ENNReal.ofReal ε ↔
      Fφ⁻¹ ≤ (ENNReal.ofReal ε / ENNReal.ofReal (1 - ε)) * Ω + 1 := by
  rcases eq_or_lt_of_le (le_top (a := Ω)) with rfl | hΩ_lt
  · rw [distillErrorLowerBound_top, ENNReal.mul_top (by
      rw [div_eq_mul_inv]
      exact mul_ne_zero (ENNReal.ofReal_pos.mpr (hndeg.resolve_left (by simp))).ne'
        (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)), top_add]
    exact ⟨fun _ ↦ le_top, fun _ ↦ bot_le⟩
  rw [distillErrorLowerBound_of_lt_top hΩ_lt]
  have hF_ne : Fφ ≠ ⊤ := (hF_lt1.trans ENNReal.one_lt_top).ne
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  rcases eq_or_ne Fφ 0 with rfl | hF0
  · rw [ENNReal.zero_div, zero_mul, zero_add, inv_one, ENNReal.inv_zero, top_le_iff]
    exact ⟨fun h ↦ absurd (ENNReal.one_le_ofReal.mp h) (not_le_of_gt hε1), fun h ↦ absurd h
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top
        (ENNReal.div_lt_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr h1ε).ne') hΩ_lt,
        ENNReal.one_lt_top⟩).ne⟩
  rcases eq_or_lt_of_le hε0 with rfl | hε_pos
  · rw [ENNReal.ofReal_zero, ENNReal.zero_div, zero_mul, zero_add, nonpos_iff_eq_zero,
      ENNReal.inv_eq_zero]
    exact ⟨fun h ↦ absurd h (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top
        (ENNReal.div_lt_top hF_ne (tsub_pos_of_lt hF_lt1).ne') hΩ_lt, ENNReal.one_lt_top⟩).ne,
      fun h ↦ absurd (ENNReal.inv_le_one.mp h) (not_le_of_gt hF_lt1)⟩
  set f : ℝ := Fφ.toReal; set Ωr : ℝ := Ω.toReal
  have hf_pos : 0 < f := ENNReal.toReal_pos hF0 hF_ne
  have h1f : 0 < 1 - f := sub_pos.mpr (toReal_lt_one_of_lt_one hF_lt1)
  have hΩ_nn : 0 ≤ Ωr := ENNReal.toReal_nonneg
  have hden : 0 < (f / (1 - f)) * Ωr + 1 := by positivity
  have hFinv : ENNReal.ofReal f⁻¹ = Fφ⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hf_pos, ENNReal.ofReal_toReal hF_ne]
  have hrhs : ENNReal.ofReal ((ε / (1 - ε)) * Ωr + 1) =
      (ENNReal.ofReal ε / ENNReal.ofReal (1 - ε)) * Ω + 1 := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_div_of_pos h1ε, ENNReal.ofReal_toReal hΩ_lt.ne, ENNReal.ofReal_one]
  rw [← ofReal_distill_lower hΩ_lt hF_lt1, ← hFinv, ← hrhs,
    ENNReal.ofReal_le_ofReal_iff hε0, ENNReal.ofReal_le_ofReal_iff (by positivity)]
  have h1 : ((f / (1 - f)) * Ωr + 1)⁻¹ ≤ ε ↔ (1 - ε) * (1 - f) ≤ f * Ωr * ε := by
    rw [inv_le_iff_one_le_mul₀ hden, mul_add, mul_one, ← sub_le_iff_le_add,
      show ε * ((f / (1 - f)) * Ωr) = (f * Ωr * ε) / (1 - f) by ring, le_div_iff₀ h1f]
  have h2 : f⁻¹ ≤ (ε / (1 - ε)) * Ωr + 1 ↔ (1 - ε) * (1 - f) ≤ f * Ωr * ε := by
    rw [← sub_le_iff_le_add, show f⁻¹ - 1 = (1 - f) / f by field_simp [hf_pos.ne'],
      show (ε / (1 - ε)) * Ωr = (ε * Ωr) / (1 - ε) by ring, div_le_div_iff₀ hf_pos h1ε,
      mul_comm (1 - f) (1 - ε), show ε * Ωr * f = f * Ωr * ε by ring]
  exact h1.trans h2.symm

/-- Tight characterization of the minimum probabilistic distillation error for maximally
resourceful (golden) pure target states of finite robustness. -/
theorem infDistillError_eq_of_isMax {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsConvexResourceSet F_in) (hF_out : IsConvexResourceSet F_out)
    {ρ : Matrix m m ℂ} {φ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hφ : IsPureState φ)
    (hlt : robustness F_out φ < ⊤) (hnot : φ ∉ F_out)
    (hmax : ∀ ω : Matrix n n ℂ, ω.IsDensityMatrix → robustness F_out ω ≤ robustness F_out φ)
    (hcase : IsAffineResourceSet F_in ∨ robustness F_out φ = stdRobustness F_out φ) :
    infDistillError F_in F_out ρ φ =
      distillErrorLowerBound (projRobustness F_in ρ) (stateOverlap F_out φ) := by
  refine le_antisymm ?_ (distillErrorLowerBound_le_infDistillError
    hF_in.toIsResourceSet hF_out.toIsResourceSet hρ hφ hnot)
  set ε_enn := distillErrorLowerBound (projRobustness F_in ρ) (stateOverlap F_out φ)
  have hε_le1 : ε_enn ≤ 1 := by
    dsimp only [ε_enn]; rw [distillErrorLowerBound_def]
    split_ifs <;> [exact zero_le_one; exact ENNReal.inv_le_one.mpr le_add_self]
  have hε_ne : ε_enn ≠ ⊤ := (hε_le1.trans_lt ENNReal.one_lt_top).ne
  have hε1 : ε_enn.toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_le_toReal hε_ne ENNReal.one_ne_top).mpr hε_le1
  have hε_ofReal : ENNReal.ofReal ε_enn.toReal = ε_enn := ENNReal.ofReal_toReal hε_ne
  obtain ⟨τ, hτ, hconv, hfid⟩ := exists_probDistill_of_isMax hF_in hF_out hρ hφ hlt hnot hmax
    hcase ENNReal.toReal_nonneg hε1 hε_ofReal.symm.le
  exact (infDistillError_le_of_probConvertsTo hρ hτ hφ hconv hfid).trans_eq hε_ofReal

/-- Upper bound on the reciprocal overlap `(stateOverlap F_out φ)⁻¹` of any resourceful pure
state distillable from `ρ` up to error `ε < 1`. -/
theorem inv_stateOverlap_le_of_probDistill {F_in : Set (Matrix m m ℂ)}
    {F_out : Set (Matrix n n ℂ)} (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out)
    {ρ : Matrix m m ℂ} {τ φ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hτ : τ.IsDensityMatrix)
    (hφ : IsPureState φ) (hnot : φ ∉ F_out) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hconv : ProbConvertsTo F_in F_out ρ τ) (hfid : 1 - ε ≤ uhlmannFidelity τ φ)
    (hndeg : projRobustness F_in ρ < ⊤ ∨ 0 < ε) :
    (stateOverlap F_out φ)⁻¹ ≤
      (ENNReal.ofReal ε / ENNReal.ofReal (1 - ε)) * projRobustness F_in ρ + 1 :=
  (distillErrorLowerBound_le_iff_inv_le
    (stateOverlap_lt_one_of_isPureState_of_notMem hF_out hφ hnot) hε0 hε1 hndeg).mp
    (probDistill_error_lower_bound hF_in hF_out hρ hτ hφ hnot hε0 hconv hfid)

/-- Converse resourcefulness bound for golden pure target states: any `0 < ε < 1` satisfying the
reciprocal overlap inequality is achievable by a free probabilistic distillation protocol. -/
theorem exists_probDistill_of_inv_stateOverlap_le {F_in : Set (Matrix m m ℂ)}
    {F_out : Set (Matrix n n ℂ)} (hF_in : IsConvexResourceSet F_in)
    (hF_out : IsConvexResourceSet F_out) {ρ : Matrix m m ℂ} {φ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hφ : IsPureState φ) (hlt : robustness F_out φ < ⊤)
    (hnot : φ ∉ F_out)
    (hmax : ∀ ω : Matrix n n ℂ, ω.IsDensityMatrix → robustness F_out ω ≤ robustness F_out φ)
    (hcase : IsAffineResourceSet F_in ∨ robustness F_out φ = stdRobustness F_out φ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hbound : (stateOverlap F_out φ)⁻¹ ≤
      (ENNReal.ofReal ε / ENNReal.ofReal (1 - ε)) * projRobustness F_in ρ + 1) :
    ∃ τ : Matrix n n ℂ,
      τ.IsDensityMatrix ∧ ProbConvertsTo F_in F_out ρ τ ∧ 1 - ε ≤ uhlmannFidelity τ φ :=
  exists_probDistill_of_isMax hF_in hF_out hρ hφ hlt hnot hmax hcase hε0.le hε1.le
    ((distillErrorLowerBound_le_iff_inv_le
      (stateOverlap_lt_one_of_isPureState_of_notMem hF_out.toIsResourceSet hφ hnot)
      hε0.le hε1 (Or.inr hε0)).mpr hbound)

end TightErrorAndResourcefulness

/-! ### 6. Isotropic State No-Go Theorem -/

section IsotropicNoGo

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Orthogonality of a pure state `φ` and its isotropic noise component
`(lam - 1)⁻¹ • (lam • σ - φ)` whenever `(stateOverlap F φ)⁻¹ = ENNReal.ofReal lam` and
`φ ≤ lam • σ` for `σ ∈ F`. -/
theorem hermTraceInner_isotropicState_noise_eq_zero {F : Set (Matrix m m ℂ)}
    (hF : ∀ τ ∈ F, τ.IsDensityMatrix) {φ σ : Matrix m m ℂ} (hφ : IsPureState φ)
    {lam : ℝ} (hlam : 1 < lam) (hov : (stateOverlap F φ)⁻¹ = ENNReal.ofReal lam)
    (hσ : σ ∈ F) (hle : φ ≤ lam • σ) :
    Matrix.hermTraceInner φ ((lam - 1)⁻¹ • (lam • σ - φ)) = 0 := by
  have hlam_pos : 0 < lam := by linarith
  have hupper : Matrix.hermTraceInner φ σ ≤ lam⁻¹ := by
    have hle_r := hermTraceInner_le_stateOverlap_toReal hF hφ hσ
    rwa [show stateOverlap F φ = ENNReal.ofReal lam⁻¹ by
      rw [← inv_inv (stateOverlap F φ), hov, ENNReal.ofReal_inv_of_pos hlam_pos],
      ENNReal.toReal_ofReal (inv_nonneg.mpr hlam_pos.le)] at hle_r
  have hlower : lam⁻¹ ≤ Matrix.hermTraceInner φ σ := by
    have hnn := hφ.posSemidef.hermTraceInner_nonneg (Matrix.le_iff.mp hle)
    rw [Matrix.hermTraceInner_sub_right, Matrix.hermTraceInner_smul_right,
      hermTraceInner_pureState_self hφ] at hnn
    exact (inv_le_iff_one_le_mul₀ hlam_pos).mpr (by linarith)
  rw [Matrix.hermTraceInner_smul_right, Matrix.hermTraceInner_sub_right,
    Matrix.hermTraceInner_smul_right, hermTraceInner_pureState_self hφ,
    le_antisymm hupper hlower, mul_inv_cancel₀ hlam_pos.ne', sub_self, mul_zero]

/-- Exact Uhlmann fidelity `F(ρ_ε, φ) = 1 - ε` of an isotropic-like state under the golden-state
overlap condition. -/
theorem uhlmannFidelity_isotropicState {F : Set (Matrix m m ℂ)} (hF : ∀ τ ∈ F, τ.IsDensityMatrix)
    {φ σ : Matrix m m ℂ} (hφ : IsPureState φ) {lam ε : ℝ} (hlam : 1 < lam)
    (hov : (stateOverlap F φ)⁻¹ = ENNReal.ofReal lam) (hσ : σ ∈ F) (hle : φ ≤ lam • σ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    uhlmannFidelity (isotropicState φ σ lam ε) φ = 1 - ε := by
  have hτ := isotropicState_isDensityMatrix hφ.isDensityMatrix (hF σ hσ) hlam hle hε0 hε1
  rw [hφ.uhlmannFidelity_right hτ.posSemidef, Matrix.hermTraceInner_comm, isotropicState_def,
    Matrix.hermTraceInner_add_right, Matrix.hermTraceInner_smul_right,
    Matrix.hermTraceInner_smul_right, hermTraceInner_pureState_self hφ,
    hermTraceInner_isotropicState_noise_eq_zero hF hφ hlam hov hσ hle,
    mul_one, mul_zero, add_zero]

/-- No-go theorem for isotropic-like states: for any noise parameter `0 < ε ≤ 1 - lam⁻¹`, no free
probabilistic protocol can strictly increase the fidelity of `isotropicState φ σ lam ε` with
`φ`. -/
theorem isotropicState_not_probConvertsTo_higher_fidelity {F : Set (Matrix m m ℂ)}
    (hF : IsResourceSet F) {φ σ : Matrix m m ℂ} (hφ : IsPureState φ) (hnot : φ ∉ F)
    {lam : ℝ} (hlam_gt : 1 < lam) (hrob : robustness F φ = ENNReal.ofReal lam)
    (hov : robustness F φ = (stateOverlap F φ)⁻¹) (hσ : σ ∈ F) (hle : φ ≤ lam • σ)
    {ε ε' : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 - lam⁻¹) (hε'0 : 0 ≤ ε') (hε' : ε' < ε) :
    ¬ ∃ τ : Matrix m m ℂ,
      τ.IsDensityMatrix ∧ ProbConvertsTo F F (isotropicState φ σ lam ε) τ ∧
        1 - ε' ≤ uhlmannFidelity τ φ := by
  rintro ⟨τ, hτ, hconv, hfid⟩
  have hlam1 : 0 < lam - 1 := sub_pos.mpr hlam_gt
  have h1ε : 0 ≤ 1 - ε := one_sub_nonneg_of_le_sub_inv hlam_gt hε_le
  have hF_inv : (stateOverlap F φ)⁻¹ = ENNReal.ofReal lam := hov.symm.trans hrob
  have hF_pos : 0 < stateOverlap F φ :=
    pos_iff_ne_zero.mpr fun h0 ↦ ENNReal.ofReal_ne_top (by rw [← hF_inv, h0, ENNReal.inv_zero])
  have hlow := probDistill_error_lower_bound hF hF (isotropicState_isDensityMatrix
    hφ.isDensityMatrix (hF.isDensityMatrix hσ) hlam_gt hle hε0.le (by linarith))
    hτ hφ hnot hε'0 hconv hfid
  rw [distillErrorLowerBound_eq_inv_rob hF_pos
    (stateOverlap_lt_one_of_isPureState_of_notMem hF hφ hnot), hF_inv] at hlow
  have hε_eq : ENNReal.ofReal ε =
      (ENNReal.ofReal (((1 - ε) / ε) * (lam - 1)) / (ENNReal.ofReal lam - 1) + 1)⁻¹ := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub lam zero_le_one,
      ← ENNReal.ofReal_div_of_pos hlam1, ← ENNReal.ofReal_add (by positivity) zero_le_one,
      ← ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1; field_simp [hlam1.ne', hε0.ne']; ring
  exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal_iff hε'0).mp
    ((hε_eq.trans_le (ENNReal.inv_le_inv.mpr (add_le_add (ENNReal.div_le_div_right
      (projRobustness_isotropicState_le hφ.posSemidef hσ hlam_gt hle hε0 hε_le) _)
      le_rfl))).trans hlow)) hε'

end IsotropicNoGo

end Papers.arxiv_2112_11321
