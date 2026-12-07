module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Blanes, F. Casas, A. Escorihuela-Tomàs,
   "Applying splitting methods with complex coefficients to the numerical integration of unitary
   problems", arXiv:2104.02412 (v2), https://arxiv.org/abs/2104.02412. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ComplexSplitting
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2104_02412.SU2Algebra
public import TauCeti.LinearAlgebra.Matrix.Pauli

import PaperLib.NumericalAnalysis.LinearAlgebra.ExpTail
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Conjugacy of Symmetric-Conjugate Splitting Methods in $\mathrm{SU}(2)$ to Unitary Maps

This module formalizes Section 2 (`Schro-RC-R1tex.tex:348-523`), including the $\mathrm{SU}(2)$
example (`H = σ₁ + σ₂`) and Proposition `propo.1`, using only standard Lean axioms:
1. Real-coefficient splitting methods preserve $\mathrm{SU}(2)$ (`su2_real_splitting_mem_su2`).
2. Second-order Taylor trace expansion of `S.eval (su2GenA a) (su2GenB b) h` for any consistent
   complex splitting scheme `S`, and the resulting trace bound `|(S.eval A B h).trace.re| < 2`
   for `0 < |h| < h₀` whenever `a ⨯₃ b ≠ 0`.
3. Proposition `propo.1`: for any symmetric-conjugate consistent splitting scheme `S` and any
   `a, b : Fin 3 → ℝ`, for sufficiently small `|h| < h₀`:
   - (a) all eigenvalues of `S.eval (su2GenA a) (su2GenB b) h` lie on the unit circle (`‖μ‖ = 1`);
   - (b) `S.eval (su2GenA a) (su2GenB b) h` is conjugate to a unitary (in fact special unitary)
     matrix via the explicit processor `P = exp (s (C · σ))` when `a ⨯₃ b ≠ 0` (and `P = 1` when
     `a ⨯₃ b = 0` or `c = 0`).
4. Concrete non-vacuity witness `su2Example_propo_1_witness` for `H = σ₁ + σ₂` (`a = ![1, 0, 0]`,
   `b = ![0, 1, 0]`) and the third-order complex symmetric-conjugate scheme `Ψ_{SC,c}^{[3]}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_02412

open Filter Asymptotics Matrix Complex
open scoped Topology Matrix.Norms.Operator

private lemma continuousStar_matrix_fin_two : ContinuousStar (Matrix (Fin 2) (Fin 2) ℂ) := by
  have hnorm : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, ‖Mᴴ‖ ≤ 2 * ‖M‖ := fun M ↦ by
    rw [Matrix.linfty_opNorm_def]
    exact_mod_cast Finset.sup_le fun i _ ↦ calc
      ∑ j : Fin 2, ‖Mᴴ i j‖₊ ≤ ∑ _j : Fin 2, ‖M‖₊ := Finset.sum_le_sum fun j _ ↦ by
        change ‖star (M j i)‖ ≤ ‖M‖; rw [norm_star]
        exact Matrix.norm_apply_le_linfty_opNorm M j i
      _ = 2 * ‖M‖₊ := by simp [two_mul]
  refine ⟨Metric.continuous_iff.mpr fun A ε hε ↦ ⟨ε / 2, half_pos hε, fun B hB ↦ ?_⟩⟩
  rw [dist_eq_norm] at hB ⊢; rw [show star B - star A = (B - A)ᴴ by ext i j; simp]
  calc ‖(B - A)ᴴ‖ ≤ 2 * ‖B - A‖ := hnorm (B - A)
    _ < 2 * (ε / 2) := by gcongr
    _ = ε := by ring

/-! ### 1. Real-Coefficient Splitting Schemes in $\mathrm{SU}(2)$ -/

/-- Any splitting scheme with real coefficients preserves $\mathrm{SU}(2)$ when applied to
`su2GenA a` and `su2GenB b` at real step size `h` (`Schro-RC-R1tex.tex:348-354`). -/
theorem su2_real_splitting_mem_su2 {s : ℕ} {S : NumericalAnalysis.ComplexSplittingScheme s}
    (hS : S.IsRealCoeffs) (a b : Fin 3 → ℝ) (h : ℝ) :
    S.eval (su2GenA a) (su2GenB b) (h : ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  have hcs := continuousStar_matrix_fin_two
  exact ⟨@NumericalAnalysis.ComplexSplittingScheme.eval_mem_unitary_of_isRealCoeffs
    s (Matrix (Fin 2) (Fin 2) ℂ) _ _ _ _ hcs _ S hS (su2GenA a) (su2GenB b)
    (star_su2GenA a) (star_su2GenB b) h, det_eval_su2Gen S a b (h : ℂ)⟩

/-! ### 2. Second-Order Taylor Trace Expansion and Trace Bound -/

private lemma expTail3_smul_isBigO {R : Type*} [NormedRing R] [NormedAlgebra ℚ R]
    [NormedAlgebra ℂ R] [CompleteSpace R] (X : R) :
    (fun h : ℂ ↦ NormedSpace.expTail 3 (h • X)) =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ 3 := by
  refine Asymptotics.isBigO_iff.mpr ⟨Real.exp ‖X‖ * (‖X‖ ^ 3 / ((3 : ℕ).factorial : ℝ)), ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one] with h hh
  have hle : ‖h‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
  have hexp : Real.exp ‖h • X‖ ≤ Real.exp ‖X‖ :=
    Real.exp_le_exp.mpr (by rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg X) hle)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg h) _)]
  calc ‖NormedSpace.expTail 3 (h • X)‖
      ≤ Real.exp ‖h • X‖ * (‖h • X‖ ^ 3 / ((3 : ℕ).factorial : ℝ)) :=
        NormedSpace.norm_expTail_succ_le 2 (h • X)
    _ ≤ Real.exp ‖X‖ * (‖h • X‖ ^ 3 / ((3 : ℕ).factorial : ℝ)) := by gcongr
    _ = Real.exp ‖X‖ * (‖X‖ ^ 3 / ((3 : ℕ).factorial : ℝ)) * ‖h‖ ^ 3 := by
        rw [norm_smul, mul_pow]; ring

private lemma pow_smul_isBigO_three {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    {k : ℕ} (hk : 3 ≤ k) (X : R) :
    (fun h : ℂ ↦ (h ^ k) • X) =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ 3 := by
  refine Asymptotics.isBigO_iff.mpr ⟨‖X‖, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one] with h hh
  have hle : ‖h‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
  rw [norm_smul, norm_pow, Real.norm_of_nonneg (pow_nonneg (norm_nonneg h) _), mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg h) hle hk) (norm_nonneg X)

private def HasOrder2Jet {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (A B : R) (f : ℂ → R) (α β κ : ℂ) : Prop :=
  (fun h : ℂ ↦ f h - (1 + h • (α • A + β • B) + ((2 : ℂ)⁻¹ * h ^ 2) • (α • A + β • B) ^ 2 +
      (κ * h ^ 2) • (A * B - B * A))) =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ 3

private lemma jet_isBigO_one {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (X Y : R) :
    (fun h : ℂ ↦ (1 : R) + h • X + (h ^ 2) • Y) =O[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℝ) :=
  ((continuous_const.add (continuous_id.smul continuous_const)).add
    ((continuous_pow 2).smul continuous_const)).continuousAt.norm.isBoundedUnder_le.isBigO_one ℝ

private lemma hasOrder2Jet_exp_smul {R : Type*} [NormedRing R] [NormedAlgebra ℚ R]
    [NormedAlgebra ℂ R] [CompleteSpace R] (A B X : R) (c α β : ℂ) (hX : X = α • A + β • B) :
    HasOrder2Jet A B (fun h : ℂ ↦ NormedSpace.exp ((c * h) • X)) (c * α) (c * β) 0 := by
  have hexp : (fun h : ℂ ↦ NormedSpace.exp ((c * h) • X) -
      (1 + h • ((c * α) • A + (c * β) • B) + ((2 : ℂ)⁻¹ * h ^ 2) • ((c * α) • A + (c * β) • B) ^ 2 +
        ((0 : ℂ) * h ^ 2) • (A * B - B * A))) =
      fun h : ℂ ↦ NormedSpace.expTail 3 (h • (c • X)) := by
    ext h
    rw [show (c * h) • X = h • (c • X) by rw [mul_comm, smul_smul],
      ← show c • X = (c * α) • A + (c * β) • B by rw [hX]; module]
    have htail := NormedSpace.expTail_eq_sub_sum ℂ 3 (h • (c • X))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, pow_zero, pow_one, one_smul,
      zero_add] at htail
    rw [htail]; simp only [smul_pow, mul_pow, smul_smul, zero_mul, zero_smul, add_zero, mul_assoc]
  rw [HasOrder2Jet, hexp]; exact expTail3_smul_isBigO (c • X)

private lemma hasOrder2Jet_mul {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    {A B : R} {f₁ f₂ : ℂ → R} {α₁ β₁ κ₁ α₂ β₂ κ₂ : ℂ}
    (hf₁ : HasOrder2Jet A B f₁ α₁ β₁ κ₁) (hf₂ : HasOrder2Jet A B f₂ α₂ β₂ κ₂) :
    HasOrder2Jet A B (fun h ↦ f₁ h * f₂ h)
      (α₁ + α₂) (β₁ + β₂) (κ₁ + κ₂ + (2 : ℂ)⁻¹ * (α₁ * β₂ - α₂ * β₁)) := by
  dsimp [HasOrder2Jet] at hf₁ hf₂ ⊢
  set X₁ := α₁ • A + β₁ • B; set X₂ := α₂ • A + β₂ • B
  set Y₁ := (2 : ℂ)⁻¹ • X₁ ^ 2 + κ₁ • (A * B - B * A)
  set Y₂ := (2 : ℂ)⁻¹ • X₂ ^ 2 + κ₂ • (A * B - B * A)
  set J₁ : ℂ → R := fun h ↦ 1 + h • X₁ + (h ^ 2) • Y₁
  set J₂ : ℂ → R := fun h ↦ 1 + h • X₂ + (h ^ 2) • Y₂
  set J₁₂ : ℂ → R := fun h ↦ 1 + h • ((α₁ + α₂) • A + (β₁ + β₂) • B) +
    ((2 : ℂ)⁻¹ * h ^ 2) • ((α₁ + α₂) • A + (β₁ + β₂) • B) ^ 2 +
    ((κ₁ + κ₂ + (2 : ℂ)⁻¹ * (α₁ * β₂ - α₂ * β₁)) * h ^ 2) • (A * B - B * A)
  have hf₁' : (fun h ↦ f₁ h - J₁ h) =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ 3 := by
    convert hf₁ using 2 with h; dsimp [J₁, Y₁]; simp only [smul_add, smul_smul, mul_comm (h ^ 2)]
    abel
  have hf₂' : (fun h ↦ f₂ h - J₂ h) =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ 3 := by
    convert hf₂ using 2 with h; dsimp [J₂, Y₂]; simp only [smul_add, smul_smul, mul_comm (h ^ 2)]
    abel
  have hY_sum : Y₁ + Y₂ + X₁ * X₂ = (2 : ℂ)⁻¹ • (X₁ + X₂) ^ 2 +
      (κ₁ + κ₂ + (2 : ℂ)⁻¹ * (α₁ * β₂ - α₂ * β₁)) • (A * B - B * A) := by
    have hsq : (X₁ + X₂) ^ 2 = X₁ ^ 2 + X₁ * X₂ + X₂ * X₁ + X₂ ^ 2 := by
      simp only [sq, add_mul, mul_add]; abel
    have hcomm : X₁ * X₂ - X₂ * X₁ = (α₁ * β₂ - α₂ * β₁) • (A * B - B * A) := by
      dsimp [X₁, X₂]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; module
    have hhalf : X₁ * X₂ = (2 : ℂ)⁻¹ • (X₁ * X₂ + X₂ * X₁) + (2 : ℂ)⁻¹ • (X₁ * X₂ - X₂ * X₁) := by
      module
    dsimp [Y₁, Y₂]; conv_lhs => rhs; rw [hhalf, hcomm]
    rw [hsq]; module
  have hpoly : (fun h ↦ J₁ h * J₂ h - J₁₂ h) =
      fun h : ℂ ↦ (h ^ 3) • (X₁ * Y₂ + Y₁ * X₂) + (h ^ 4) • (Y₁ * Y₂) := by
    ext h
    have hJ₁₂' : J₁₂ h = 1 + h • (X₁ + X₂) + (h ^ 2) • (Y₁ + Y₂ + X₁ * X₂) := by
      dsimp [J₁₂]
      rw [show (α₁ + α₂) • A + (β₁ + β₂) • B = X₁ + X₂ by dsimp [X₁, X₂]; module, hY_sum]
      simp only [smul_add, smul_smul, mul_comm (h ^ 2)]; abel
    rw [hJ₁₂']; dsimp [J₁, J₂]
    simp only [mul_add, add_mul, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm,
      smul_smul, pow_succ, pow_zero]; module
  have hO3 : (fun h : ℂ ↦ ‖h‖ ^ 3) =O[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℝ) := by
    simpa using (continuous_norm.pow 3).continuousAt.norm.isBoundedUnder_le.isBigO_one ℝ
  have hOf₂ : f₂ =O[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℝ) := by
    rw [show f₂ = fun h ↦ (f₂ h - J₂ h) + J₂ h by ext h; abel]
    exact (hf₂'.trans hO3).add (jet_isBigO_one X₂ Y₂)
  rw [show (fun h ↦ f₁ h * f₂ h - J₁₂ h) =
    fun h ↦ (f₁ h - J₁ h) * f₂ h + J₁ h * (f₂ h - J₂ h) + (J₁ h * J₂ h - J₁₂ h) by
      ext h; noncomm_ring]
  exact ((by simpa using hf₁'.mul hOf₂ :
      (fun h ↦ (f₁ h - J₁ h) * f₂ h) =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ 3).add
    (by simpa using (jet_isBigO_one X₁ Y₁).mul hf₂')).add
    (hpoly ▸ (pow_smul_isBigO_three le_rfl _).add (pow_smul_isBigO_three (by norm_num) _))

private lemma hasOrder2Jet_foldl {R : Type*} [NormedRing R] [NormedAlgebra ℚ R]
    [NormedAlgebra ℂ R] [CompleteSpace R] {s : ℕ} (S : NumericalAnalysis.ComplexSplittingScheme s)
    (A B : R) (l : List (Fin s)) (acc : ℂ → R) (α₀ β₀ κ₀ : ℂ)
    (hacc : HasOrder2Jet A B acc α₀ β₀ κ₀) :
    ∃ κ : ℂ, HasOrder2Jet A B
      (fun h ↦ l.foldl (fun acc j ↦
        NormedSpace.exp ((S.b j.succ * h) • B) * NormedSpace.exp ((S.a j * h) • A) * acc) (acc h))
      (α₀ + (l.map S.a).sum) (β₀ + (l.map (fun j ↦ S.b j.succ)).sum) κ := by
  induction l generalizing acc α₀ β₀ κ₀ with
  | nil => exact ⟨κ₀, by simpa using hacc⟩
  | cons j tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hstep := hasOrder2Jet_mul (hasOrder2Jet_mul
      (hasOrder2Jet_exp_smul A B B (S.b j.succ) 0 1 (by simp))
      (hasOrder2Jet_exp_smul A B A (S.a j) 1 0 (by simp))) hacc
    simp only [mul_one, mul_zero, zero_add, add_zero] at hstep
    obtain ⟨κ, hκ⟩ := ih _ _ _ _ hstep
    rw [show α₀ + (S.a j + (tl.map S.a).sum) = S.a j + α₀ + (tl.map S.a).sum by ring,
      show β₀ + (S.b j.succ + (tl.map (fun j ↦ S.b j.succ)).sum) =
        S.b j.succ + β₀ + (tl.map (fun j ↦ S.b j.succ)).sum by ring]
    exact ⟨κ, hκ⟩

private lemma exists_hasOrder2Jet_eval {R : Type*} [NormedRing R] [NormedAlgebra ℚ R]
    [NormedAlgebra ℂ R] [CompleteSpace R] {s : ℕ} (S : NumericalAnalysis.ComplexSplittingScheme s)
    (A B : R) :
    ∃ κ : ℂ, HasOrder2Jet A B (S.eval A B) (∑ j, S.a j) (∑ j, S.b j) κ := by
  have h0 := hasOrder2Jet_exp_smul A B B (S.b 0) 0 1 (by simp)
  simp only [mul_zero, mul_one] at h0
  obtain ⟨κ, hκ⟩ := hasOrder2Jet_foldl S A B (List.finRange s)
    (fun h ↦ NormedSpace.exp ((S.b 0 * h) • B)) 0 (S.b 0) 0 h0
  rw [show 0 + ((List.finRange s).map S.a).sum = ∑ j, S.a j by rw [zero_add, ← Fin.sum_univ_def],
    show S.b 0 + ((List.finRange s).map (fun j ↦ S.b j.succ)).sum = ∑ j, S.b j by
      rw [Fin.sum_univ_succ]; congr 1] at hκ
  have hev : S.eval A B = fun h ↦ (List.finRange s).foldl (fun acc j ↦
      NormedSpace.exp ((S.b j.succ * h) • B) * NormedSpace.exp ((S.a j * h) • A) * acc)
      (NormedSpace.exp ((S.b 0 * h) • B)) := by
    ext h; exact NumericalAnalysis.ComplexSplittingScheme.eval_def S A B h
  rw [hev]; exact ⟨κ, hκ⟩

private lemma trace_su2GenA_add_su2GenB_sq (a b : Fin 3 → ℝ) :
    ((su2GenA a + su2GenB b) ^ 2).trace = -2 * (((a + b) ⬝ᵥ (a + b) : ℝ) : ℂ) := by
  have hsum : su2GenA a + su2GenB b = -Complex.I • TauCeti.pauli (a + b) := by
    rw [su2GenA_apply, su2GenB_apply, TauCeti.pauli.map_add, smul_add]
  have hsq : (su2GenA a + su2GenB b) ^ 2 =
      (-(((a + b) ⬝ᵥ (a + b) : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [sq, hsum, smul_mul_assoc, mul_smul_comm, TauCeti.pauli_mul_self, smul_smul, smul_smul]
    congr 1; linear_combination (((a + b) ⬝ᵥ (a + b) : ℝ) : ℂ) * Complex.I_sq
  rw [hsq, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  simp only [smul_eq_mul, Nat.cast_ofNat]; ring

/-- Second-order Taylor trace expansion for any consistent splitting scheme in $\mathrm{SU}(2)$:
`tr (S.eval A B h) = 2 - h^2 ‖a + b‖^2 + O(|h|^3)` as `h → 0`. -/
theorem trace_eval_su2Gen_isBigO {s : ℕ} {S : NumericalAnalysis.ComplexSplittingScheme s}
    (hCons : S.IsConsistent) (a b : Fin 3 → ℝ) :
    (fun h : ℝ ↦ (S.eval (su2GenA a) (su2GenB b) (h : ℂ)).trace -
        (2 - ((h ^ 2 : ℝ) * ((a + b) ⬝ᵥ (a + b)) : ℂ))) =O[𝓝 (0 : ℝ)] fun h ↦ |h| ^ 3 := by
  set A := su2GenA a; set B := su2GenB b
  obtain ⟨κ, hκ⟩ := exists_hasOrder2Jet_eval S A B
  dsimp [HasOrder2Jet] at hκ; rw [hCons.1, hCons.2, one_smul, one_smul] at hκ
  set Rrem : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun h ↦ S.eval A B h -
    (1 + h • (A + B) + ((2 : ℂ)⁻¹ * h ^ 2) • (A + B) ^ 2 + (κ * h ^ 2) • (A * B - B * A))
  have htr : ∀ h : ℂ, (Rrem h).trace =
      (S.eval A B h).trace - (2 - h ^ 2 * (((a + b) ⬝ᵥ (a + b) : ℝ) : ℂ)) := fun h ↦ by
    dsimp [Rrem]
    rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_one,
      Fintype.card_fin, Matrix.trace_smul, Matrix.trace_add, trace_su2GenA, trace_su2GenB,
      add_zero, smul_zero, add_zero, Matrix.trace_smul, trace_su2GenA_add_su2GenB_sq,
      Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self, smul_zero, add_zero]
    simp only [smul_eq_mul, Nat.cast_ofNat]; ring
  have htr_le : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, ‖M.trace‖ ≤ 2 * ‖M‖ := fun M ↦ by
    rw [Matrix.trace_fin_two]
    calc ‖M 0 0 + M 1 1‖ ≤ ‖M 0 0‖ + ‖M 1 1‖ := norm_add_le _ _
      _ ≤ ‖M‖ + ‖M‖ := add_le_add (Matrix.norm_apply_le_linfty_opNorm M 0 0)
          (Matrix.norm_apply_le_linfty_opNorm M 1 1)
      _ = 2 * ‖M‖ := by ring
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hκ
  refine Asymptotics.isBigO_iff.mpr ⟨2 * C, ?_⟩
  filter_upwards [Complex.continuous_ofReal.continuousAt.tendsto.eventually hC] with h hh
  rw [show (S.eval A B (h : ℂ)).trace - (2 - ((h ^ 2 : ℝ) * ((a + b) ⬝ᵥ (a + b)) : ℂ)) =
    (Rrem (h : ℂ)).trace by rw [htr (h : ℂ)]; push_cast; ring]
  have hneq : ‖‖(h : ℂ)‖ ^ 3‖ = ‖|h| ^ 3‖ := by simp only [Complex.norm_real, Real.norm_eq_abs]
  calc ‖(Rrem (h : ℂ)).trace‖ ≤ 2 * ‖Rrem (h : ℂ)‖ := htr_le _
    _ ≤ 2 * (C * ‖‖(h : ℂ)‖ ^ 3‖) := by gcongr
    _ = 2 * C * ‖|h| ^ 3‖ := by rw [hneq]; ring

private lemma dot_self_pos {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hv))

/-- When `a ⨯₃ b ≠ 0`, `a + b ≠ 0` and `(a + b) ⬝ᵥ (a + b) > 0`. -/
theorem dot_add_self_pos_of_cross_ne_zero {a b : Fin 3 → ℝ} (hab : a ⨯₃ b ≠ 0) :
    0 < (a + b) ⬝ᵥ (a + b) :=
  dot_self_pos fun hsum ↦ hab <| by rw [eq_neg_of_add_eq_zero_right hsum, map_neg, cross_self,
    neg_zero]

/-- When `S.IsConsistent` and `a ⨯₃ b ≠ 0`, for sufficiently small `|h| < h₀` the real part of
the trace satisfies `|(S.eval A B h).trace.re| ≤ 2`, with strict inequality `< 2` for `h ≠ 0`. -/
theorem trace_re_abs_le_two_of_isConsistent {s : ℕ} {S : NumericalAnalysis.ComplexSplittingScheme s}
    (hCons : S.IsConsistent) {a b : Fin 3 → ℝ} (hab : a ⨯₃ b ≠ 0) :
    ∃ h₀ > 0, ∀ h : ℝ, |h| < h₀ →
      |(S.eval (su2GenA a) (su2GenB b) (h : ℂ)).trace.re| ≤ 2 ∧
      (h ≠ 0 → |(S.eval (su2GenA a) (su2GenB b) (h : ℂ)).trace.re| < 2) := by
  set c₂ := (a + b) ⬝ᵥ (a + b)
  have hc₂ : 0 < c₂ := dot_add_self_pos_of_cross_ne_zero hab
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (trace_eval_su2Gen_isBigO hCons a b)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.mp hC
  have hC_nn : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ₁)]
    exact half_lt_self hδ₁)))
      (by rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]; positivity)
  refine ⟨min δ₁ (min (c₂ / (2 * (C + 1))) (min (1 / (c₂ + C +
    1)) 1)), by positivity, fun h hh ↦ ?_⟩
  have hh_δ₁ : |h| < δ₁ := lt_of_lt_of_le hh (min_le_left _ _)
  have hh_c₂ : |h| < c₂ / (2 * (C + 1)) :=
    lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_left _ _))
  have hh_sum : |h| < 1 / (c₂ + C + 1) :=
    lt_of_lt_of_le hh ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh_one : |h| < 1 :=
    lt_of_lt_of_le hh ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  set T := (S.eval (su2GenA a) (su2GenB b) (h : ℂ)).trace.re
  have hbound : |T - (2 - c₂ * h ^ 2)| ≤ C * |h| ^ 3 := by
    have h1 : ‖(S.eval (su2GenA a) (su2GenB b) (h : ℂ)).trace -
        (2 - ((h ^ 2 : ℝ) * ((a + b) ⬝ᵥ (a + b)) : ℂ))‖ ≤ C * ‖|h| ^ 3‖ :=
      hball (by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs])
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg h) 3)] at h1
    have hsub : T - (2 - c₂ * h ^ 2) =
        ((S.eval (su2GenA a) (su2GenB b) (h : ℂ)).trace -
          (2 - ((h ^ 2 : ℝ) * ((a + b) ⬝ᵥ (a + b)) : ℂ))).re := by
      simp only [T, c₂, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.re_ofNat]; ring
    exact (hsub ▸ Complex.abs_re_le_norm _).trans h1
  have hT_le : T ≤ 2 - c₂ * h ^ 2 + C * |h| ^ 3 := by linarith [(abs_sub_le_iff.mp hbound).1]
  have hT_ge : 2 - c₂ * h ^ 2 - C * |h| ^ 3 ≤ T := by linarith [(abs_sub_le_iff.mp hbound).2]
  have hsq_le : h ^ 2 ≤ |h| := by rw [← sq_abs]; nlinarith [abs_nonneg h]
  have hcube_le : |h| ^ 3 ≤ |h| := by nlinarith [abs_nonneg h, sq_nonneg |h|]
  have hlow : 1 < T := by
    have h1 : c₂ * h ^ 2 + C * |h| ^ 3 ≤ (c₂ + C + 1) * |h| := by nlinarith [abs_nonneg h]
    have h2 : (c₂ + C + 1) * |h| < 1 := by rwa [← lt_div_iff₀' (by positivity : 0 < c₂ + C + 1)]
    linarith
  by_cases hz : h = 0
  · subst hz; simp [T]
  · have hCh : C * |h| < c₂ / 2 := by
      have h1 : C * |h| ≤ (C + 1) * |h| := by nlinarith [abs_nonneg h]
      have h2 : (C + 1) * |h| < c₂ / 2 := by
        rw [← lt_div_iff₀' (by positivity : 0 < C + 1), div_div]; exact hh_c₂
      linarith
    have hup : T < 2 := by
      have h4 : c₂ * h ^ 2 - C * |h| ^ 3 = h ^ 2 * (c₂ - C * |h|) := by
        rw [show |h| ^ 3 = h ^ 2 * |h| by rw [← sq_abs, pow_succ]]; ring
      have h5 : 0 < h ^ 2 * (c₂ - C * |h|) := mul_pos (sq_pos_of_ne_zero hz) (by linarith)
      linarith
    exact ⟨(abs_lt.mpr ⟨by linarith, hup⟩).le, fun _ ↦ abs_lt.mpr ⟨by linarith, hup⟩⟩

/-! ### 3. Proposition `propo.1`: Unitary Conjugacy and Unit-Circle Spectrum -/

private lemma eval_of_commute {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {s : ℕ} (S : NumericalAnalysis.ComplexSplittingScheme s) {A B : R} (hAB : Commute A B)
    (h : ℂ) :
    S.eval A B h =
      let : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
      NormedSpace.exp (((∑ j, S.a j) * h) • A + ((∑ j, S.b j) * h) • B) := by
  let : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  have hfold : ∀ (l : List (Fin s)) (α₀ β₀ : ℂ),
      l.foldl (fun acc j ↦
        NormedSpace.exp ((S.b j.succ * h) • B) * NormedSpace.exp ((S.a j * h) • A) * acc)
        (NormedSpace.exp ((α₀ * h) • A + (β₀ * h) • B)) =
      NormedSpace.exp (((α₀ + (l.map S.a).sum) * h) • A +
        ((β₀ + (l.map (fun j ↦ S.b j.succ)).sum) * h) • B) := fun l ↦ by
    induction l with
    | nil => intro α₀ β₀; simp
    | cons j tl ih =>
      intro α₀ β₀; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hc1 : Commute ((S.a j * h) • A) ((α₀ * h) • A + (β₀ * h) • B) :=
        (((Commute.refl A).smul_left _).smul_right _).add_right ((hAB.smul_left _).smul_right _)
      have hc2 : Commute ((S.b j.succ * h) • B) (((α₀ + S.a j) * h) • A + (β₀ * h) • B) :=
        ((hAB.symm.smul_left _).smul_right _).add_right
          (((Commute.refl B).smul_left _).smul_right _)
      rw [mul_assoc, ← NormedSpace.exp_add_of_commute hc1,
        show (S.a j * h) • A + ((α₀ * h) • A + (β₀ * h) • B) =
          ((α₀ + S.a j) * h) • A + (β₀ * h) • B by module,
        ← NormedSpace.exp_add_of_commute hc2,
        show (S.b j.succ * h) • B + (((α₀ + S.a j) * h) • A + (β₀ * h) • B) =
          ((α₀ + S.a j) * h) • A + ((β₀ + S.b j.succ) * h) • B by module,
        ih, add_assoc, add_assoc]
  rw [NumericalAnalysis.ComplexSplittingScheme.eval_def,
    show NormedSpace.exp ((S.b 0 * h) • B) =
      NormedSpace.exp (((0 : ℂ) * h) • A + (S.b 0 * h) • B) by simp, hfold]
  congr 2 <;> [rw [zero_add, ← Fin.sum_univ_def]; rw [Fin.sum_univ_succ, ← Fin.sum_univ_def]]

private lemma smul_one_sub_I_smul_pauli_mem_specialUnitaryGroup (τ₀ : ℝ) (D : Fin 3 → ℝ)
    (hnorm : τ₀ ^ 2 + D ⬝ᵥ D = 1) :
    ((τ₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.I • TauCeti.pauli D) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  set U := (τ₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.I • TauCeti.pauli D
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  have hUstar : star U =
    (τ₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • TauCeti.pauli D := by
    change Uᴴ = _; dsimp [U]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, (TauCeti.isHermitian_pauli D).eq]; simp [sub_eq_add_neg]
  have hunit : U * star U = 1 := by
    rw [hUstar]
    have h1 : ((τ₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.I • TauCeti.pauli D) *
        ((τ₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • TauCeti.pauli D) =
        ((τ₀ : ℂ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (Complex.I ^ 2) • (TauCeti.pauli D * TauCeti.pauli D) := by
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
        smul_smul, sq, mul_comm (τ₀ : ℂ) Complex.I]; abel
    change ((τ₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.I • TauCeti.pauli D) *
        ((τ₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • TauCeti.pauli D) = 1
    rw [h1, TauCeti.pauli_mul_self, Complex.I_sq, smul_smul, neg_one_mul, neg_smul,
      sub_neg_eq_add, ← add_smul,
      show ((τ₀ : ℂ) ^ 2 + ((D ⬝ᵥ D : ℝ) : ℂ)) = 1 by exact_mod_cast hnorm, one_smul]
  have hdet : U.det = 1 := by
    dsimp [U]
    simp only [TauCeti.pauli_apply, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, Complex.real_smul, Fin.isValue, Fin.reduceEq, ite_true,
      ite_false]
    simp only [dotProduct, Fin.sum_univ_three] at hnorm
    have hnormC : (τ₀ : ℂ) ^ 2 + (D 0 : ℂ) ^ 2 + (D 1 : ℂ) ^ 2 + (D 2 : ℂ) ^ 2 = 1 := by
      exact_mod_cast (show τ₀ ^ 2 + D 0 ^ 2 + D 1 ^ 2 + D 2 ^ 2 = 1 by
        linarith [sq (D 0), sq (D 1), sq (D 2)])
    have hI4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
    ring_nf; rw [Complex.I_sq, hI4]; linear_combination hnormC
  exact ⟨hunit, hdet⟩

private lemma propo_1_step_of_cross_ne_zero {s : ℕ}
    {S : NumericalAnalysis.ComplexSplittingScheme s} (hSym : S.IsSymmetricConjugate)
    {a b : Fin 3 → ℝ} (hab : a ⨯₃ b ≠ 0) (h : ℝ)
    (htr_lt : |(S.eval (su2GenA a) (su2GenB b) (h : ℂ)).trace.re| < 2) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℂ, IsUnit P ∧
      P * S.eval (su2GenA a) (su2GenB b) (h : ℂ) * P⁻¹ ∈
        Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  set M := S.eval (su2GenA a) (su2GenB b) (h : ℂ)
  have hdet : M.det = 1 := det_eval_su2Gen S a b (h : ℂ)
  have hcross_pos : 0 < (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) := dot_self_pos hab
  set rn := Real.sqrt ((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b)); set n : Fin 3 → ℝ := (1 / rn) • (a ⨯₃ b)
  have hn : n ⬝ᵥ n = 1 := by
    have hrn_sq : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) = rn * rn := (Real.mul_self_sqrt hcross_pos.le).symm
    have hrn_ne : rn ≠ 0 := Real.sqrt_ne_zero'.mpr hcross_pos
    dsimp [n]; rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    change (1 / rn) * ((1 / rn) * ((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b))) = 1; rw [hrn_sq]; field_simp
  have hna : n ⬝ᵥ a = 0 := by
    dsimp [n]; rw [smul_dotProduct, dotProduct_comm, dot_self_cross, smul_zero]
  have hnb : n ⬝ᵥ b = 0 := by
    dsimp [n]; rw [smul_dotProduct, dotProduct_comm, dot_cross_self, smul_zero]
  have hM_refl : Mᴴ = TauCeti.pauli n * M * TauCeti.pauli n := by
    have hcs := continuousStar_matrix_fin_two
    have hstar :=
      @NumericalAnalysis.ComplexSplittingScheme.star_eval_eq_eval_neg_of_isSymmetricConjugate
      s (Matrix (Fin 2) (Fin 2) ℂ) _ _ _ hcs _ S hSym (su2GenA a) (su2GenB b)
      (star_su2GenA a) (star_su2GenB b) h
    exact hstar.trans (reflection_eval_su2Gen S hn hna hnb h).symm
  obtain ⟨c, d, hcd, hnorm_cd, hM_eq⟩ :=
    exists_pauli_decomp_of_conjTranspose_eq_reflection hn hM_refl hdet
  have htr_im : (M.trace).im = 0 := trace_im_eq_zero_of_conjTranspose_eq_reflection hn hM_refl
  set τ₀ := M.trace.re / 2
  have hτ : M.trace / 2 = (τ₀ : ℂ) := by apply Complex.ext <;> simp [τ₀, htr_im]
  have hτ_abs : |τ₀| < 1 := by
    dsimp [τ₀]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hτ_sq : τ₀ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg τ₀]
  have hcc_nn : 0 ≤ c ⬝ᵥ c := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (c i)
  have hd_pos : 0 < d ⬝ᵥ d := by linarith
  have hd0 : d ≠ 0 := fun h0 ↦ by simp [h0] at hd_pos
  by_cases hc0 : c = 0
  · refine ⟨1, isUnit_one, ?_⟩
    rw [one_mul, inv_one, mul_one, hM_eq, hτ, hc0, map_zero, add_zero]
    have hcc0 : c ⬝ᵥ c = 0 := by simp [hc0]
    exact smul_one_sub_I_smul_pauli_mem_specialUnitaryGroup τ₀ d (by linarith)
  · have hc_pos : 0 < c ⬝ᵥ c := dot_self_pos hc0
    set rc := Real.sqrt (c ⬝ᵥ c); set rd := Real.sqrt (d ⬝ᵥ d)
    have hrc_pos : 0 < rc := Real.sqrt_pos.mpr hc_pos
    have hrd_pos : 0 < rd := Real.sqrt_pos.mpr hd_pos
    have hrc_lt_rd : rc < rd := Real.sqrt_lt_sqrt hc_pos.le (by linarith)
    set C := processorAxis c d; set s := (1 / 2) * Real.artanh (-(rc / rd))
    set P := NormedSpace.exp ((s : ℂ) • TauCeti.pauli C)
    set Pinv := NormedSpace.exp ((-s : ℂ) • TauCeti.pauli C)
    have hcomm : Commute ((s : ℂ) • TauCeti.pauli C) ((-s : ℂ) • TauCeti.pauli C) := by
      rw [neg_smul]; exact Commute.neg_right rfl
    have hPPinv : P * Pinv = 1 := by
      change NormedSpace.exp ((s : ℂ) • TauCeti.pauli C) *
        NormedSpace.exp ((-s : ℂ) • TauCeti.pauli C) = 1
      rw [← Matrix.exp_add_of_commute _ _ hcomm, neg_smul, add_neg_cancel,
        NormedSpace.exp_zero]
    have hPinvP : Pinv * P = 1 := by
      change NormedSpace.exp ((-s : ℂ) • TauCeti.pauli C) *
        NormedSpace.exp ((s : ℂ) • TauCeti.pauli C) = 1
      rw [← Matrix.exp_add_of_commute _ _ hcomm.symm, neg_smul, neg_add_cancel,
        NormedSpace.exp_zero]
    have htanh : Real.tanh (2 * s) = -(rc / rd) := by
      have hlt : |-(rc / rd)| < 1 := by
        rw [abs_neg, abs_of_pos (div_pos hrc_pos hrd_pos), div_lt_one hrd_pos]; exact hrc_lt_rd
      have hmem : -(rc / rd) ∈ Set.Ioo (-1 : ℝ) 1 := Set.mem_Ioo.mpr (abs_lt.mp hlt)
      have h2s : 2 * s = Real.artanh (-(rc / rd)) := by dsimp [s]; ring
      rw [h2s, Real.tanh_artanh hmem]
    have hsinh_eq : Real.sinh (2 * s) = -(rc / rd) * Real.cosh (2 * s) := by
      rw [← htanh, Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos (2 * s)).ne']
    have hconj_one : P * ((τ₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Pinv = (τ₀ : ℂ) • 1 := by
      rw [mul_smul_comm, smul_mul_assoc, mul_one, hPPinv]
    have hconj_c := exp_processorAxis_conj_pauli_left hcd hc0 hd0 s
    have hconj_d := exp_processorAxis_conj_pauli_right hcd hc0 hd0 s
    set α := Real.cosh (2 * s) + Real.sinh (2 * s) * (rc / rd)
    have hPM_expand : P * M * Pinv = (τ₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((Real.cosh (2 * s) : ℂ) -
          Complex.I * (Complex.I * (Real.sinh (2 * s) : ℂ) * ((rd / rc : ℝ) : ℂ))) •
          TauCeti.pauli c -
        (Complex.I * ((Real.sinh (2 * s) : ℂ) * ((rc / rd : ℝ) : ℂ) +
          (Real.cosh (2 * s) : ℂ))) • TauCeti.pauli d := by
      rw [hM_eq, hτ, mul_sub, sub_mul, mul_add, add_mul, hconj_one, hconj_c,
        mul_smul_comm, smul_mul_assoc, hconj_d]; module
    have hc_coeff : (Real.cosh (2 * s) : ℂ) -
        Complex.I * (Complex.I * (Real.sinh (2 * s) : ℂ) * ((rd / rc : ℝ) : ℂ)) = 0 := by
      have hC : ((Real.cosh (2 * s) + Real.sinh (2 * s) * (rd / rc) : ℝ) : ℂ) = 0 := by
        rw [show Real.cosh (2 * s) + Real.sinh (2 * s) * (rd / rc) = 0 by
          rw [hsinh_eq]; field_simp; ring, Complex.ofReal_zero]
      simp only [Complex.ofReal_add, Complex.ofReal_mul] at hC
      linear_combination hC - ((Real.sinh (2 * s) : ℂ) * ((rd / rc : ℝ) : ℂ)) * Complex.I_sq
    have hd_coeff : ((Real.sinh (2 * s) : ℂ) * ((rc / rd : ℝ) : ℂ) + (Real.cosh (2 * s) : ℂ)) •
        TauCeti.pauli d = TauCeti.pauli (α • d) := by
      rw [map_smul TauCeti.pauli]; ext i j
      simp only [α, Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_add,
        Complex.ofReal_mul]; ring
    have hPM : P * M * Pinv =
        (τ₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.I • TauCeti.pauli (α • d) := by
      rw [hPM_expand, hc_coeff, zero_smul, add_zero, ← smul_smul, hd_coeff]
    have hcosh_sq : Real.cosh (2 * s) ^ 2 * (1 - (rc / rd) ^ 2) = 1 := by
      have h1 := Real.cosh_sq_sub_sinh_sq (2 * s); rw [hsinh_eq] at h1; linear_combination h1
    have hD_dot : (α • d) ⬝ᵥ (α • d) = d ⬝ᵥ d - c ⬝ᵥ c := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        show α = Real.cosh (2 * s) * (1 - (rc / rd) ^ 2) by dsimp [α]; rw [hsinh_eq]; ring,
        ← show rd ^ 2 = d ⬝ᵥ d by rw [sq, Real.mul_self_sqrt hd_pos.le],
        ← show rc ^ 2 = c ⬝ᵥ c by rw [sq, Real.mul_self_sqrt hc_pos.le]]
      rw [show (Real.cosh (2 * s) * (1 - (rc / rd) ^ 2)) *
          ((Real.cosh (2 * s) * (1 - (rc / rd) ^ 2)) * rd ^ 2) =
        (Real.cosh (2 * s) ^ 2 * (1 - (rc / rd) ^ 2)) * ((1 - (rc / rd) ^ 2) * rd ^ 2) by ring,
        hcosh_sq, one_mul]
      field_simp
    refine ⟨P, ⟨⟨P, Pinv, hPPinv, hPinvP⟩, rfl⟩, ?_⟩
    rw [Matrix.inv_eq_right_inv hPPinv, hPM]
    exact smul_one_sub_I_smul_pauli_mem_specialUnitaryGroup τ₀ (α • d) (by linarith)

/-- Proposition `propo.1` (b) (`Schro-RC-R1tex.tex:420`), strong form in $\mathrm{SU}(2)$:
for any symmetric-conjugate consistent splitting scheme `S` and any `a, b : Fin 3 → ℝ`,
there exists `h₀ > 0` such that for all `|h| < h₀`, `S.eval (su2GenA a) (su2GenB b) h` is
conjugate to an element of `Matrix.specialUnitaryGroup (Fin 2) ℂ`. -/
theorem propo_1_conjugate_to_specialUnitary {s : ℕ}
    {S : NumericalAnalysis.ComplexSplittingScheme s}
    (hSym : S.IsSymmetricConjugate) (hCons : S.IsConsistent) (a b : Fin 3 → ℝ) :
    ∃ h₀ > 0, ∀ h : ℝ, |h| < h₀ →
      ∃ P : Matrix (Fin 2) (Fin 2) ℂ, IsUnit P ∧
        P * S.eval (su2GenA a) (su2GenB b) (h : ℂ) * P⁻¹ ∈
          Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  by_cases hab : a ⨯₃ b = 0
  · refine ⟨1, zero_lt_one, fun h _ ↦ ⟨1, isUnit_one, ?_⟩⟩
    rw [one_mul, inv_one, mul_one,
      eval_of_commute S (commute_su2GenA_su2GenB_of_cross_eq_zero hab) (h : ℂ),
      hCons.1, hCons.2,
      show (1 * (h : ℂ)) • su2GenA a + (1 * (h : ℂ)) • su2GenB b =
        (-Complex.I * (h : ℂ)) • su2Ham a b by
          rw [su2GenA_apply, su2GenB_apply, su2Ham_apply]; ext i j; simp; ring]
    have hexp_eq :
        (have : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) :=
          NormedAlgebra.restrictScalars ℚ ℂ (Matrix (Fin 2) (Fin 2) ℂ)
        NormedSpace.exp ((-Complex.I * (h : ℂ)) • su2Ham a b)) = su2Exact a b h := by
      rw [su2Exact_apply,
        NormedSpace.exp_eq_tsum ℚ (𝔸 := Matrix (Fin 2) (Fin 2) ℂ)]
    change (have : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) :=
      NormedAlgebra.restrictScalars ℚ ℂ (Matrix (Fin 2) (Fin 2) ℂ)
      NormedSpace.exp ((-Complex.I * (h : ℂ)) • su2Ham a b)) ∈
        Matrix.specialUnitaryGroup (Fin 2) ℂ
    rw [hexp_eq]
    exact su2Exact_mem_specialUnitaryGroup a b h
  · obtain ⟨h₀, hh₀, htr⟩ := trace_re_abs_le_two_of_isConsistent hCons hab
    refine ⟨h₀, hh₀, fun h hh ↦ ?_⟩
    by_cases hh0 : h = 0
    · subst hh0; exact ⟨1, isUnit_one, by simp⟩
    · exact propo_1_step_of_cross_ne_zero hSym hab h ((htr h hh).2 hh0)

private lemma unitary_eigenvalue_norm_eq_one {M P : Matrix (Fin 2) (Fin 2) ℂ} (hP : IsUnit P)
    (hU : P * M * P⁻¹ ∈ Matrix.unitaryGroup (Fin 2) ℂ) {μ : ℂ} (hμ : M.charpoly.IsRoot μ) :
    ‖μ‖ = 1 := by
  set U := P * M * P⁻¹
  have hPdet : IsUnit P.det := by
    obtain ⟨u, rfl⟩ := hP
    exact ⟨⟨u.1.det, (u⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ).1.det,
      by rw [← Matrix.det_mul, u.mul_inv, Matrix.det_one],
      by rw [← Matrix.det_mul, u.inv_mul, Matrix.det_one]⟩, rfl⟩
  have hchar : M.charpoly = U.charpoly := by
    dsimp [U]; rw [mul_assoc P M P⁻¹, Matrix.charpoly_mul_comm P (M * P⁻¹), mul_assoc M P⁻¹ P,
      Matrix.nonsing_inv_mul P hPdet, mul_one]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (show (Matrix.scalar (Fin 2) μ - U).det = 0 by rw [← Matrix.eval_charpoly, ← hchar]; exact hμ)
  have huv : U *ᵥ v = μ • v := by
    have h1 : Matrix.scalar (Fin 2) μ *ᵥ v - U *ᵥ v = 0 := by rwa [← Matrix.sub_mulVec]
    rw [show Matrix.scalar (Fin 2) μ *ᵥ v = μ • v by
      ext i; simp [Matrix.mulVec, Matrix.scalar_apply]] at h1
    exact (sub_eq_zero.mp h1).symm
  have hU_unit : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hnorm_uv : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU_unit,
      Matrix.vecMul_one]
  have hnorm_smul : star (μ • v) ⬝ᵥ (μ • v) = (star μ * μ) * (star v ⬝ᵥ v) := by
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hvv : star v ⬝ᵥ v ≠ 0 := fun hzero ↦ hv0 <| by
    ext i
    have hsum : ∑ j : Fin 2, ‖v j‖ ^ 2 = 0 := by
      have hre : (star v ⬝ᵥ v).re = 0 := by rw [hzero, Complex.zero_re]
      convert hre using 1
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun j _ ↦ sq_nonneg ‖v j‖).mp hsum i (Finset.mem_univ i)))
  have hmu_star : star μ * μ = 1 := mul_right_cancel₀ hvv
    (by calc (star μ * μ) * (star v ⬝ᵥ v) = star (μ • v) ⬝ᵥ (μ • v) := hnorm_smul.symm
      _ = star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) := by rw [huv]
      _ = 1 * (star v ⬝ᵥ v) := by rw [hnorm_uv, one_mul])
  have hmu_sq : ‖μ‖ ^ 2 = 1 := by
    have h1 := congrArg Complex.re hmu_star
    rwa [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.one_re] at h1
  nlinarith [norm_nonneg μ]

/-- Proposition 2.1 (`propo.1`, `Schro-RC-R1tex.tex:414-422`): for any symmetric-conjugate
consistent splitting scheme `S` (where consistency `S.IsConsistent` is implicitly assumed in
Eq. (1.3) at `Schro-RC-R1tex.tex:152-164, 431, 445`) and any `a, b : Fin 3 → ℝ`, there exists
`h₀ > 0` such that for all `|h| < h₀`, (a) all eigenvalues of `S.eval (su2GenA a) (su2GenB b) h`
lie on the unit circle, and (b) `S.eval (su2GenA a) (su2GenB b) h` is conjugate to a unitary
matrix. -/
theorem propo_1 {s : ℕ} {S : NumericalAnalysis.ComplexSplittingScheme s}
    (hSym : S.IsSymmetricConjugate) (hCons : S.IsConsistent) (a b : Fin 3 → ℝ) :
    ∃ h₀ > 0, ∀ h : ℝ, |h| < h₀ →
      (∀ μ : ℂ, (S.eval (su2GenA a) (su2GenB b) (h : ℂ)).charpoly.IsRoot μ → ‖μ‖ = 1) ∧
      (∃ P : Matrix (Fin 2) (Fin 2) ℂ, IsUnit P ∧
        P * S.eval (su2GenA a) (su2GenB b) (h : ℂ) * P⁻¹ ∈ Matrix.unitaryGroup (Fin 2) ℂ) := by
  obtain ⟨h₀, hh₀, hSU⟩ := propo_1_conjugate_to_specialUnitary hSym hCons a b
  refine ⟨h₀, hh₀, fun h hh ↦ ?_⟩
  obtain ⟨P, hP, hPSU⟩ := hSU h hh
  have hPU := Matrix.specialUnitaryGroup_le_unitaryGroup hPSU
  exact ⟨fun μ hμ ↦ unitary_eigenvalue_norm_eq_one hP hPU hμ, ⟨P, hP, hPU⟩⟩

/-- Proposition 2.1 (a) (`Schro-RC-R1tex.tex:418-419`): all eigenvalues of
`S.eval (su2GenA a) (su2GenB b) h` lie on the unit circle for sufficiently small `|h| < h₀`. -/
theorem propo_1_eigenvalues_unit_circle {s : ℕ} {S : NumericalAnalysis.ComplexSplittingScheme s}
    (hSym : S.IsSymmetricConjugate) (hCons : S.IsConsistent) (a b : Fin 3 → ℝ) :
    ∃ h₀ > 0, ∀ h : ℝ, |h| < h₀ →
      ∀ μ : ℂ, (S.eval (su2GenA a) (su2GenB b) (h : ℂ)).charpoly.IsRoot μ → ‖μ‖ = 1 :=
  let ⟨h₀, hh₀, hprop⟩ := propo_1 hSym hCons a b; ⟨h₀, hh₀, fun h hh ↦ (hprop h hh).1⟩

/-- Proposition 2.1 (b) (`Schro-RC-R1tex.tex:420-421`): `S.eval (su2GenA a) (su2GenB b) h`
is conjugate to a unitary matrix for sufficiently small `|h| < h₀`. -/
theorem propo_1_conjugate_to_unitary {s : ℕ} {S : NumericalAnalysis.ComplexSplittingScheme s}
    (hSym : S.IsSymmetricConjugate) (hCons : S.IsConsistent) (a b : Fin 3 → ℝ) :
    ∃ h₀ > 0, ∀ h : ℝ, |h| < h₀ →
      ∃ P : Matrix (Fin 2) (Fin 2) ℂ, IsUnit P ∧
        P * S.eval (su2GenA a) (su2GenB b) (h : ℂ) * P⁻¹ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  let ⟨h₀, hh₀, hprop⟩ := propo_1 hSym hCons a b; ⟨h₀, hh₀, fun h hh ↦ (hprop h hh).2⟩

/-! ### 4. Concrete Non-Vacuity Witness for `H = σ₁ + σ₂` and `Ψ_{SC,c}^{[3]}` -/

/-- Third-order complex symmetric-conjugate splitting scheme `Ψ_{SC,c}^{[3]}`
(`Schro-RC-R1tex.tex:280-291`). -/
@[expose, nolint defsWithUnderscore]
def psiSC3 : NumericalAnalysis.ComplexSplittingScheme 2 :=
  let α : ℂ := ⟨1 / 2, Real.sqrt 3 / 6⟩
  ⟨![α, star α], ![α / 2, (1 / 2 : ℂ), star α / 2]⟩

/-- Definitional unfolding of `psiSC3`. -/
theorem psiSC3_def :
    psiSC3 =
      let α : ℂ := ⟨1 / 2, Real.sqrt 3 / 6⟩
      ⟨![α, star α], ![α / 2, (1 / 2 : ℂ), star α / 2]⟩ := rfl

/-- `psiSC3` is symmetric-conjugate. -/
theorem psiSC3_isSymmetricConjugate : psiSC3.IsSymmetricConjugate := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> simp [psiSC3]

/-- `psiSC3` is consistent. -/
theorem psiSC3_isConsistent : psiSC3.IsConsistent := by
  refine ⟨?_, ?_⟩
  · simp only [Fin.sum_univ_two, psiSC3, Matrix.cons_val_zero, Matrix.cons_val_one]
    apply Complex.ext <;> simp; ring
  · rw [Fin.sum_univ_three]; simp only [psiSC3, Matrix.cons_val_zero]
    apply Complex.ext <;> simp <;> ring

/-- `psiSC3` has genuinely complex (non-real) coefficients. -/
theorem psiSC3_not_isRealCoeffs : ¬ psiSC3.IsRealCoeffs := by
  rintro ⟨ha, _⟩
  have h0 := ha 0; simp only [psiSC3, Matrix.cons_val_zero] at h0
  exact (by positivity : (0 : ℝ) < Real.sqrt 3 / 6).ne' h0

/-- Concrete non-vacuity witness for the $\mathrm{SU}(2)$ example `H = σ₁ + σ₂`
(`a = ![1, 0, 0]`, `b = ![0, 1, 0]`, `Schro-RC-R1tex.tex:358-422`) and `Ψ_{SC,c}^{[3]}`. -/
theorem su2Example_propo_1_witness :
    let a : Fin 3 → ℝ := ![1, 0, 0]
    let b : Fin 3 → ℝ := ![0, 1, 0]
    ¬ Commute (su2GenA a) (su2GenB b) ∧
    ¬ psiSC3.IsRealCoeffs ∧
    ∃ h₀ > 0, ∀ h : ℝ, |h| < h₀ →
      (∀ μ : ℂ,
        (psiSC3.eval (su2GenA a) (su2GenB b) (h : ℂ)).charpoly.IsRoot μ → ‖μ‖ = 1) ∧
      (∃ P : Matrix (Fin 2) (Fin 2) ℂ, IsUnit P ∧
        P * psiSC3.eval (su2GenA a) (su2GenB b) (h : ℂ) * P⁻¹ ∈
          Matrix.unitaryGroup (Fin 2) ℂ) := by
  intro a b
  have hcross : a ⨯₃ b ≠ 0 := fun h0 ↦ by
    have h2 := congrFun h0 2; simp [a, b, crossProduct] at h2
  have hncomm : ¬ Commute (su2GenA a) (su2GenB b) := by
    rw [commute_iff_eq, ← sub_eq_zero, su2GenA_comm_su2GenB]
    intro h0
    have hp := (smul_eq_zero.mp h0).resolve_left (by norm_num : (-2 * Complex.I : ℂ) ≠ 0)
    exact hcross (TauCeti.pauli_injective (hp.trans TauCeti.pauli.map_zero.symm))
  exact ⟨hncomm, psiSC3_not_isRealCoeffs,
    propo_1 psiSC3_isSymmetricConjugate psiSC3_isConsistent a b⟩

/-! ### 5. Counterexample Showing Necessity of Consistency in Proposition 2.1 -/

private def nonConsistentSC2 : NumericalAnalysis.ComplexSplittingScheme 2 :=
  ⟨![Complex.I, -Complex.I], ![1, -2, 1]⟩

private lemma nonConsistentSC2_isSymmetricConjugate : nonConsistentSC2.IsSymmetricConjugate := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> simp [nonConsistentSC2]

private lemma trace_nonConsistentSC2_eval (h : ℝ) :
    let a₀ : Fin 3 → ℝ := ![1, 0, 0]
    let b₀ : Fin 3 → ℝ := ![0, 1, 0]
    (nonConsistentSC2.eval (su2GenA a₀) (su2GenB b₀) (h : ℂ)).trace =
      ((2 + 2 * Real.sin (2 * h) ^ 2 * (Real.cosh (2 * h) - 1) : ℝ) : ℂ) := by
  intro a₀ b₀
  set A := su2GenA a₀; set B := su2GenB b₀
  have ha0 : a₀ ⬝ᵥ a₀ = 1 := by simp [a₀, dotProduct, Fin.sum_univ_three]
  have hb0 : b₀ ⬝ᵥ b₀ = 1 := by simp [b₀, dotProduct, Fin.sum_univ_three]
  have hpa : TauCeti.pauli a₀ = !![0, 1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply, a₀]
  have hpb : TauCeti.pauli b₀ = !![0, -Complex.I; Complex.I, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply, b₀]
  have heval : nonConsistentSC2.eval A B (h : ℂ) =
      NormedSpace.exp ((h : ℂ) • B) *
        NormedSpace.exp ((-Complex.I * (h : ℂ)) • A) *
        NormedSpace.exp ((-2 * (h : ℂ)) • B) *
        NormedSpace.exp ((Complex.I * (h : ℂ)) • A) *
        NormedSpace.exp ((h : ℂ) • B) := by
    rw [NumericalAnalysis.ComplexSplittingScheme.eval_def,
      show List.finRange 2 = [0, 1] by rfl]
    have hb2 : (![1, -2, 1] : Fin 3 → ℂ) (Fin.succ 1) = 1 := rfl
    simp only [nonConsistentSC2, List.foldl_cons, List.foldl_nil, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ_zero_eq_one, hb2,
      one_mul, mul_assoc]
    have hmul5 : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : Matrix (Fin 2) (Fin 2) ℂ,
        a₁ = a₂ → b₁ = b₂ → c₁ = c₂ → d₁ = d₂ → e₁ = e₂ →
        a₁ * (b₁ * (c₁ * (d₁ * e₁))) = a₂ * (b₂ * (c₂ * (d₂ * e₂))) := by
      rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl; rfl
    apply hmul5 <;>
      erw [NormedSpace.exp_eq_tsum ℚ (𝔸 := Matrix (Fin 2) (Fin 2) ℂ)]
  set E₁ := NormedSpace.exp ((h : ℂ) • B)
  set E_negA := NormedSpace.exp ((-Complex.I * (h : ℂ)) • A)
  set E_neg2B := NormedSpace.exp ((-2 * (h : ℂ)) • B)
  set E_posA := NormedSpace.exp ((Complex.I * (h : ℂ)) • A)
  have htr_cyc : (E₁ * E_negA * E_neg2B * E_posA * E₁).trace =
      (E_negA * E_neg2B * E_posA * (E₁ * E₁)).trace := by
    rw [show E₁ * E_negA * E_neg2B * E_posA * E₁ =
        E₁ * (E_negA * E_neg2B * E_posA * E₁) by noncomm_ring, Matrix.trace_mul_comm]
    noncomm_ring
  have hE1sq : E₁ * E₁ =
      NormedSpace.exp ((-Complex.I * ((2 * h : ℝ) : ℂ)) • TauCeti.pauli b₀) := by
    dsimp [E₁, B]
    rw [← Matrix.exp_add_of_commute _ _ rfl]
    congr 1; ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hEneg2B : E_neg2B =
      NormedSpace.exp ((-Complex.I * ((-2 * h : ℝ) : ℂ)) • TauCeti.pauli b₀) := by
    dsimp [E_neg2B, B]
    congr 1; ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat]
    ring
  have hEposA : E_posA = NormedSpace.exp ((h : ℂ) • TauCeti.pauli a₀) := by
    dsimp [E_posA, A]
    congr 1; ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    linear_combination -((h : ℂ) * (TauCeti.pauli a₀ i j)) * Complex.I_sq
  have hEnegA : E_negA = NormedSpace.exp (((-h : ℝ) : ℂ) • TauCeti.pauli a₀) := by
    dsimp [E_negA, A]
    congr 1; ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_neg]
    linear_combination ((h : ℂ) * (TauCeti.pauli a₀ i j)) * Complex.I_sq
  have mE1sq : E₁ * E₁ =
      !![(Real.cos (2 * h) : ℂ), -(Real.sin (2 * h) : ℂ);
        (Real.sin (2 * h) : ℂ), (Real.cos (2 * h) : ℂ)] := by
    rw [hE1sq, exp_negI_smul_pauli b₀ hb0 (2 * h), hpb]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [-Complex.ofReal_sin, -Complex.ofReal_cos] <;>
      simp [mul_right_comm, Complex.I_mul_I]
  have mEneg2B : E_neg2B =
      !![(Real.cos (2 * h) : ℂ), (Real.sin (2 * h) : ℂ);
        -(Real.sin (2 * h) : ℂ), (Real.cos (2 * h) : ℂ)] := by
    rw [hEneg2B, exp_negI_smul_pauli b₀ hb0 (-2 * h), hpb, neg_mul, Real.cos_neg, Real.sin_neg]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [-Complex.ofReal_sin, -Complex.ofReal_cos] <;>
      simp [mul_right_comm, Complex.I_mul_I]
  have mEposA : E_posA =
      !![(Real.cosh h : ℂ), (Real.sinh h : ℂ); (Real.sinh h : ℂ), (Real.cosh h : ℂ)] := by
    rw [hEposA, exp_real_smul_pauli a₀ ha0 h, hpa]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [-Complex.ofReal_cosh, -Complex.ofReal_sinh]
  have mEnegA : E_negA =
      !![(Real.cosh h : ℂ), -(Real.sinh h : ℂ); -(Real.sinh h : ℂ), (Real.cosh h : ℂ)] := by
    rw [hEnegA, exp_real_smul_pauli a₀ ha0 (-h), hpa, Real.cosh_neg, Real.sinh_neg]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [-Complex.ofReal_cosh, -Complex.ofReal_sinh]
  rw [heval, htr_cyc, mEnegA, mEneg2B, mEposA, mE1sq, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  norm_cast
  have htrig : Real.cos (h * 2) ^ 2 = 1 - Real.sin (h * 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (h * 2)]
  have hhyp : Real.sinh h ^ 2 = Real.cosh h ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq h]
  have hcosh2 : Real.cosh (h * 2) = 2 * Real.cosh h ^ 2 - 1 := by
    rw [mul_comm h 2]
    linarith [Real.cosh_two_mul h, Real.cosh_sq_sub_sinh_sq h]
  ring_nf
  rw [htrig, hhyp, hcosh2]
  ring

/-- Necessity of consistency in Proposition 2.1 (`Schro-RC-R1tex.tex:414-422`): without
`S.IsConsistent` (from Eq. (1.3) at `Schro-RC-R1tex.tex:152-164`), there exists a
symmetric-conjugate splitting scheme `S` such that on `a = ![1, 0, 0]`, `b = ![0, 1, 0]`,
both conclusions of Proposition 2.1 fail arbitrarily close to `h = 0`. -/
theorem propo_1_counterexample_without_isConsistent :
    ∃ (s : ℕ) (S : NumericalAnalysis.ComplexSplittingScheme s) (a b : Fin 3 → ℝ),
      S.IsSymmetricConjugate ∧ ¬ S.IsConsistent ∧
      ∀ h₀ > 0, ∃ h : ℝ, |h| < h₀ ∧
        (∃ μ : ℂ, (S.eval (su2GenA a) (su2GenB b) (h : ℂ)).charpoly.IsRoot μ ∧ ‖μ‖ ≠ 1) ∧
        ¬ (∃ P : Matrix (Fin 2) (Fin 2) ℂ, IsUnit P ∧
            P * S.eval (su2GenA a) (su2GenB b) (h : ℂ) * P⁻¹ ∈
              Matrix.unitaryGroup (Fin 2) ℂ) := by
  refine ⟨2, nonConsistentSC2, ![1, 0, 0], ![0, 1, 0],
    nonConsistentSC2_isSymmetricConjugate, ?_, ?_⟩
  · rintro ⟨ha, _⟩
    simp [nonConsistentSC2, Fin.sum_univ_two] at ha
  · intro h₀ hh₀
    set h : ℝ := min (h₀ / 2) (1 / 4)
    have hh_pos : 0 < h := lt_min (half_pos hh₀) (by norm_num)
    have hh_abs : |h| < h₀ := by
      rw [abs_of_pos hh_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hh₀)
    have hh_le : h ≤ 1 / 4 := min_le_right _ _
    set M := nonConsistentSC2.eval (su2GenA ![1, 0, 0]) (su2GenB ![0, 1, 0]) (h : ℂ)
    have hdet : M.det = 1 := det_eval_su2Gen nonConsistentSC2 ![1, 0, 0] ![0, 1, 0] (h : ℂ)
    set T : ℝ := 2 + 2 * Real.sin (2 * h) ^ 2 * (Real.cosh (2 * h) - 1)
    have htr : M.trace = (T : ℂ) := trace_nonConsistentSC2_eval h
    have hsin_pos : 0 < Real.sin (2 * h) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.two_le_pi])
    have hsinh_pos : 0 < Real.sinh (2 * h) := by
      rw [Real.sinh_eq]
      have hexp : Real.exp (-(2 * h)) < Real.exp (2 * h) := Real.exp_lt_exp.mpr (by linarith)
      linarith
    have hcosh_gt : 1 < Real.cosh (2 * h) := by
      have hsq : Real.cosh (2 * h) ^ 2 = 1 + Real.sinh (2 * h) ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq (2 * h)]
      have h1 : 1 < Real.cosh (2 * h) ^ 2 := by nlinarith [sq_pos_of_pos hsinh_pos]
      nlinarith [Real.cosh_pos (2 * h)]
    have hT_gt : 2 < T := by
      dsimp [T]
      nlinarith [sq_pos_of_pos hsin_pos]
    set d : ℝ := Real.sqrt (T ^ 2 - 4)
    have hd_sq : d ^ 2 = T ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr (by nlinarith)
    set r : ℝ := (T + d) / 2
    have hr_gt : 1 < r := by dsimp [r]; linarith
    have hr_eq : r ^ 2 - T * r + 1 = 0 := by
      dsimp [r]; linear_combination hd_sq / 4
    have hroot : M.charpoly.IsRoot (r : ℂ) := by
      rw [Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.det_fin_two]
      have hM00 : (Matrix.scalar (Fin 2) (r : ℂ) - M) 0 0 = (r : ℂ) - M 0 0 := by simp
      have hM11 : (Matrix.scalar (Fin 2) (r : ℂ) - M) 1 1 = (r : ℂ) - M 1 1 := by simp
      have hM01 : (Matrix.scalar (Fin 2) (r : ℂ) - M) 0 1 = -M 0 1 := by simp
      have hM10 : (Matrix.scalar (Fin 2) (r : ℂ) - M) 1 0 = -M 1 0 := by simp
      rw [hM00, hM11, hM01, hM10]
      have hchar_id : ((r : ℂ) - M 0 0) * ((r : ℂ) - M 1 1) - (-M 0 1) * (-M 1 0) =
          (r : ℂ) ^ 2 - M.trace * (r : ℂ) + M.det := by
        rw [Matrix.trace_fin_two, Matrix.det_fin_two]; ring
      rw [hchar_id, htr, hdet]
      exact_mod_cast hr_eq
    have hr_norm : ‖(r : ℂ)‖ ≠ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    refine ⟨h, hh_abs, ⟨(r : ℂ), hroot, hr_norm⟩, ?_⟩
    rintro ⟨P, hP, hU⟩
    exact hr_norm (unitary_eigenvalue_norm_eq_one hP hU hroot)

end Papers.arxiv_2104_02412
