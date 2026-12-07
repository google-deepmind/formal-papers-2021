module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Lal Bera, Sergi Julià-Farré, Maciej
   Lewenstein, Manabendra Nath Bera, "Quantum Heat Engines with Carnot Efficiency at Maximum
   Power", arXiv:2106.01193 (v3), https://arxiv.org/abs/2106.01193, DOI:
   https://doi.org/10.1103/PhysRevResearch.4.013157. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2106_01193.CarnotMaxPower
public import Papers.arxiv_2106_01193.CavityRamanReduction
public import Papers.arxiv_2106_01193.QuantumOpticsEngine
public import TauCeti.Analysis.Matrix.Entropy

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Counterexamples and Repairs for Source Discrepancies in `arXiv:2106.01193v3`

This module provides compiling counterexamples on genuine carriers under all standing assumptions
of `arXiv:2106.01193v3` for the seven discrepancies in `README.md#formalization-notes`, paired
with the corresponding repaired results proved across the paper modules, under standard Lean
axioms.

## Main declarations

- `erratum1_semiGibbs_denominator_mismatch`: Section II (line 161) literal semi-Gibbs ratio
  `exp(-β H_B) / Tr[exp(-β H_S)]` fails unit trace / density-matrix normalization when `H_B ≠ H_S`.
- `chordalHalfSqDist`, `erratum2_chordalHalfSq_counterexample`: Section III (lines 256–260)
  half-squared chordal metric `(1 - |⟨ψ|φ⟩|²) / 2` violates the triangle inequality, has zero
  speed at `t = 0` (`< g` everywhere), and maps orthogonal states to `1 / 2 ≠ π / 2`.
- `erratum3_compact_system_energy_changes`: Section III (line 200) compact system entropy stays `0`
  while its energy strictly increases by `a₁ - a₀ > 0` across `|0⟩⟨0|_S → |1⟩⟨1|_S`.
- `erratum4_appendixC_beta1_typo`: Appendix C (lines 385–387) second-bath `β₁` typo is false on a
  `HasExpDegeneracyScaling` model and forces `W_ext = 0` when literal (`β₁ > 0`).
- `erratum5_dipole_ordering_nonHermitian`: Section IV (lines 269–270) and Appendix E
  (lines 433–453) left-distributed dipole operators break Hermiticity for non-constant `θ`.
- `erratum6_stark_compensation_mismatch`: Section IV (line 276) and Appendix E (lines 462–477)
  spin-independent `f_k(N_k) = (g_k² / Δ) θ_k²(N_k)` and swapped `a₁† a₂ σ₂₁` fail to cancel the
  state-selective Stark shifts and mismatch `ramanEffRepaired`.
- `cavityEvolutionUnitaryLiteral`, `cavityAtomStateLiteral`,
  `erratum7_cavity_sigma_transposition_counterexample`: Section IV (line 280) transposed
  `σ₁₂`/`σ₂₁` violates bare energy conservation by `2 ħ ω₀ > 0` while repaired transitions
  conserve `cavityBathWeighted`, replaces `Z_{B₁}` by `Z_{B₂}` (coinciding only at
  `β₁ * ω₁ = β₂ * ω₂`), and breaks the `β₁ → 0⁺` excited-state limit.

## Source correspondence

`QuantSup_PowerEff_PRR_V22.tex` (`arXiv:2106.01193v3`), Sections II,
III, IV, and Appendices C and E (lines 161, 200, 256–260, 269–270, 276, 280, 299, 385–387,
433–453, 462–477).
-/

public section

namespace Papers.arxiv_2106_01193

noncomputable section

open Filter Topology
open scoped ENNReal InnerProductSpace ComplexOrder Matrix

/-! ### Erratum 1 (Section II, line 161): Semi-Gibbs Denominator Mismatch -/

private lemma exp_neg_two_lt_exp_neg_one : Real.exp (-2) < Real.exp (-1) :=
  Real.exp_lt_exp.mpr (by norm_num)

private lemma diag_zero_two_exp_trace (β c : ℝ) :
    (NormedSpace.exp (-(β • Matrix.diagonal fun i : Fin 2 ↦
      if i = 0 then (0 : ℂ) else (c : ℂ)))).trace =
      ((1 + Real.exp (-(β * c)) : ℝ) : ℂ) := by
  have hdiag : -(β • Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else (c : ℂ)) =
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else ((-(β * c) : ℝ) : ℂ) := by
    ext i j; by_cases hij : i = j
    · subst hij; fin_cases i <;> simp [Complex.real_smul]
    · simp [hij]
  rw [hdiag, Matrix.exp_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
  simp [← Complex.exp_eq_exp_ℂ]

/-- **Erratum 1 (Section II, line 161)**: literal `exp(-β₁ H_{B₁}) / Tr[exp(-β₁ H_{S₁})]` is not
trace-one (hence fails `IsDensityMatrix`) under Hermitian ground-energy-0 Hamiltonians with
`0 < β₁ < β₂`, whereas `thermalState` defines a valid density matrix fixed by `sltoSystemChannel`
(`sltoSystemChannel_semiGibbs_eq`). -/
theorem erratum1_semiGibbs_denominator_mismatch :
    ∃ (HS₁ HB₁ HS₂ HB₂ : Matrix (Fin 2) (Fin 2) ℂ) (β₁ β₂ : ℝ),
      0 < β₁ ∧ β₁ < β₂ ∧
      HS₁.IsHermitian ∧ HB₁.IsHermitian ∧ HS₂.IsHermitian ∧ HB₂.IsHermitian ∧
      HS₁ 0 0 = 0 ∧ HB₁ 0 0 = 0 ∧ HS₂ 0 0 = 0 ∧ HB₂ 0 0 = 0 ∧
      ((partitionFunction HS₁ β₁)⁻¹ • NormedSpace.exp (-(β₁ • HB₁))).trace ≠ 1 ∧
      ¬ ((partitionFunction HS₁ β₁)⁻¹ • NormedSpace.exp (-(β₁ • HB₁))).IsDensityMatrix ∧
      (thermalState HS₁ β₁).IsDensityMatrix ∧ (thermalState HS₂ β₂).IsDensityMatrix := by
  let HS : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 0 else 1
  let HB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 0 else 2
  have hHS : HS.IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr fun i ↦ by split_ifs <;> simp [IsSelfAdjoint]
  have hHB : HB.IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr fun i ↦ by split_ifs <;> simp [IsSelfAdjoint]
  have htrHS : (NormedSpace.exp (-((1 : ℝ) • HS))).trace = ((1 + Real.exp (-1) : ℝ) : ℂ) := by
    simpa [HS] using diag_zero_two_exp_trace 1 1
  have htrHB : (NormedSpace.exp (-((1 : ℝ) • HB))).trace = ((1 + Real.exp (-2) : ℝ) : ℂ) := by
    simpa [HB] using diag_zero_two_exp_trace 1 2
  have hZ : partitionFunction HS 1 = 1 + Real.exp (-1) := by
    rw [partitionFunction_def, htrHS, RCLike.re_eq_complex_re, Complex.ofReal_re]
  have hne : ((partitionFunction HS 1)⁻¹ • NormedSpace.exp (-((1 : ℝ) • HB))).trace ≠ 1 := by
    rw [Matrix.trace_smul, htrHB, hZ, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
    intro heq
    have hr := Complex.ofReal_injective heq
    have hpos : 0 < 1 + Real.exp (-1) := by linarith [Real.exp_pos (-1)]
    have hmul : 1 + Real.exp (-2) = 1 + Real.exp (-1) := by
      field_simp [hpos.ne'] at hr; linarith
    linarith [exp_neg_two_lt_exp_neg_one]
  refine ⟨HS, HB, HS, HB, 1, 2, by norm_num, by norm_num, hHS, hHB, hHS, hHB,
    by simp [HS], by simp [HB], by simp [HS], by simp [HB], hne,
    fun hdm ↦ hne hdm.trace, isDensityMatrix_thermalState hHS 1,
    isDensityMatrix_thermalState hHS 2⟩

/-! ### Erratum 2 (Section III, lines 256–260): Half-Squared Chordal Metric Discrepancies -/

/-- Literal half-squared chordal formula `s(ψ, φ) = (1 - ‖⟪ψ, φ⟫_ℂ‖²) / 2` from Section III
(lines 256–260). -/
def chordalHalfSqDist {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ψ φ : H) : ℝ :=
  (1 / 2 : ℝ) * (1 - ‖⟪ψ, φ⟫_ℂ‖ ^ 2)

theorem chordalHalfSqDist_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ φ : H) : chordalHalfSqDist ψ φ = (1 / 2 : ℝ) * (1 - ‖⟪ψ, φ⟫_ℂ‖ ^ 2) := by rfl

/-- **Erratum 2 (Section III, lines 256–260)**: `chordalHalfSqDist` violates the triangle
inequality (both abstractly and on the `drivingUnitary` trajectory), has derivative `0 ≠ g` at
`t = 0` and `< g` at all `t : ℝ` for `0 < g`, and maps orthogonal states to `1 / 2 ≠ π / 2`, whereas
`QuantumInformation.fubiniStudyAngle` achieves exact speed `g` and `engineCycleTime g = π / (2g)`.
-/
theorem erratum2_chordalHalfSq_counterexample :
    (∃ ψ φ χ : EuclideanSpace ℂ (Fin 2), ‖ψ‖ = 1 ∧ ‖φ‖ = 1 ∧ ‖χ‖ = 1 ∧
      QuantumInformation.fubiniStudyAngle ψ χ ≤
        QuantumInformation.fubiniStudyAngle ψ φ + QuantumInformation.fubiniStudyAngle φ χ ∧
      ¬ (chordalHalfSqDist ψ χ ≤ chordalHalfSqDist ψ φ + chordalHalfSqDist φ χ)) ∧
    ∀ {B₁ B₂ : Type*} [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
      {u v : Unit → (B₁ × B₂) × Fin 2 → ℂ}, IsOrthonormalBlockPairs Finset.univ u v →
      ∀ {ħ g : ℝ}, 0 < ħ → 0 < g →
        let H_in := drivingInteractionHamiltonian ħ g Finset.univ u v
        let ψ : ℝ → EuclideanSpace ℂ ((B₁ × B₂) × Fin 2) := fun t ↦
          Matrix.toEuclideanCLM (𝕜 := ℂ) (drivingUnitary H_in ħ t) (WithLp.toLp 2 (u ()))
        (¬ (chordalHalfSqDist (ψ 0) (ψ (Real.pi / (3 * g))) ≤
            chordalHalfSqDist (ψ 0) (ψ (Real.pi / (6 * g))) +
              chordalHalfSqDist (ψ (Real.pi / (6 * g))) (ψ (Real.pi / (3 * g))))) ∧
        (∀ t : ℝ, chordalHalfSqDist (ψ 0) (ψ t) = (1 / 2 : ℝ) * Real.sin (g * t) ^ 2) ∧
        (∀ t : ℝ, HasDerivAt (fun s ↦ chordalHalfSqDist (ψ 0) (ψ s))
            ((g / 2 : ℝ) * Real.sin (2 * g * t)) t ∧
          (g / 2 : ℝ) * Real.sin (2 * g * t) < g) ∧
        HasDerivAt (fun s ↦ chordalHalfSqDist (ψ 0) (ψ s)) 0 0 ∧
        (0 : ℝ) ≠ g ∧
        chordalHalfSqDist (ψ 0) (ψ (engineCycleTime g)) = 1 / 2 ∧
        (1 / 2 : ℝ) ≠ Real.pi / 2 := by
  refine ⟨QuantumInformation.exists_chordalHalfSq_not_triangle, ?_⟩
  intro B₁ B₂ _ _ _ _ u v horth ħ g hħ hg H_in ψ
  have hdot := (isOrthonormalBlockPairs_iff.mp horth).1
  have hdotv := (isOrthonormalBlockPairs_iff.mp horth).2.1
  let uLp : EuclideanSpace ℂ ((B₁ × B₂) × Fin 2) := WithLp.toLp 2 (u ())
  let vLp : EuclideanSpace ℂ ((B₁ × B₂) × Fin 2) := WithLp.toLp 2 (v ())
  have inner_eq : ∀ w z : (B₁ × B₂) × Fin 2 → ℂ,
      ⟪WithLp.toLp 2 w, WithLp.toLp 2 z⟫_ℂ = star w ⬝ᵥ z := fun w z ↦ by
    rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
  have norm_from_dot : ∀ w : (B₁ × B₂) × Fin 2 → ℂ, star w ⬝ᵥ w = 1 → ‖WithLp.toLp 2 w‖ = 1 :=
    fun w hw ↦ by
      have hsq : ‖WithLp.toLp 2 w‖ ^ 2 = 1 := by
        have h := inner_self_eq_norm_sq (𝕜 := ℂ) (WithLp.toLp 2 w)
        rw [inner_eq, hw, RCLike.one_re] at h; exact h.symm
      nlinarith [norm_nonneg (WithLp.toLp 2 w)]
  have hu1 : ‖uLp‖ = 1 :=
    norm_from_dot _ (by simpa using hdot () (Finset.mem_univ ()) () (Finset.mem_univ ()))
  have hv1 : ‖vLp‖ = 1 :=
    norm_from_dot _ (by simpa using hdotv () (Finset.mem_univ ()) () (Finset.mem_univ ()))
  have huv : ⟪uLp, vLp⟫_ℂ = 0 := by
    rw [inner_eq]; exact horth.dotProduct_u_v (Finset.mem_univ ()) (Finset.mem_univ ())
  have hψ_eq : ∀ s : ℝ, ψ s = QuantumInformation.rabiGeodesic uLp vLp g s := fun s ↦ by
    simpa [ψ, H_in, uLp, vLp] using
      drivingUnitary_toEuclideanCLM_eq_rabiGeodesic hħ.ne' g horth (Finset.mem_univ ()) s
  have hdist_ts : ∀ t s : ℝ,
      chordalHalfSqDist (ψ t) (ψ s) = (1 / 2 : ℝ) * Real.sin (g * (s - t)) ^ 2 := fun t s ↦ by
    rw [chordalHalfSqDist_def, hψ_eq t, hψ_eq s, QuantumInformation.inner_rabiGeodesic hu1 hv1 huv,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hcs := Real.sin_sq_add_cos_sq (g * (s - t))
    linarith
  have hformula : ∀ t : ℝ, chordalHalfSqDist (ψ 0) (ψ t) = (1 / 2 : ℝ) * Real.sin (g * t) ^ 2 :=
    fun t ↦ by simpa [sub_zero] using hdist_ts 0 t
  have hnot_tri : ¬ (chordalHalfSqDist (ψ 0) (ψ (Real.pi / (3 * g))) ≤
      chordalHalfSqDist (ψ 0) (ψ (Real.pi / (6 * g))) +
        chordalHalfSqDist (ψ (Real.pi / (6 * g))) (ψ (Real.pi / (3 * g)))) := by
    have h12 : chordalHalfSqDist (ψ 0) (ψ (Real.pi / (6 * g))) = 1 / 8 := by
      rw [hdist_ts, sub_zero, show g * (Real.pi / (6 * g)) = Real.pi / 6 by field_simp [hg.ne'],
        Real.sin_pi_div_six]; norm_num
    have h23 : chordalHalfSqDist (ψ (Real.pi / (6 * g))) (ψ (Real.pi / (3 * g))) = 1 / 8 := by
      rw [hdist_ts, show g * (Real.pi / (3 * g) - Real.pi / (6 * g)) = Real.pi / 6 by
        (field_simp [hg.ne']; ring), Real.sin_pi_div_six]; norm_num
    have h13 : chordalHalfSqDist (ψ 0) (ψ (Real.pi / (3 * g))) = 3 / 8 := by
      rw [hdist_ts, sub_zero, show g * (Real.pi / (3 * g)) = Real.pi / 3 by field_simp [hg.ne'],
        Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h12, h23, h13]; norm_num
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ chordalHalfSqDist (ψ 0) (ψ s)) ((g / 2 : ℝ) * Real.sin (2 * g * t)) t ∧
        (g / 2 : ℝ) * Real.sin (2 * g * t) < g := fun t ↦ by
    have hinner : HasDerivAt (fun s ↦ g * s) g t := by simpa using (hasDerivAt_id t).const_mul g
    have hsin : HasDerivAt (fun s ↦ Real.sin (g * s)) (Real.cos (g * t) * g) t :=
      (Real.hasDerivAt_sin (g * t)).comp t hinner
    have hsq : HasDerivAt (fun s ↦ Real.sin (g * s) ^ 2)
        ((2 : ℝ) * Real.sin (g * t) * (Real.cos (g * t) * g)) t := by
      convert hsin.pow 2 using 1; simp
    have hcomb : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Real.sin (g * s) ^ 2)
        ((1 / 2 : ℝ) * ((2 : ℝ) * Real.sin (g * t) * (Real.cos (g * t) * g))) t :=
      hsq.const_mul (1 / 2 : ℝ)
    have hfun : (fun s ↦ chordalHalfSqDist (ψ 0) (ψ s)) =
        fun s ↦ (1 / 2 : ℝ) * Real.sin (g * s) ^ 2 := funext hformula
    have hval : (1 / 2 : ℝ) * ((2 : ℝ) * Real.sin (g * t) * (Real.cos (g * t) * g)) =
        (g / 2 : ℝ) * Real.sin (2 * g * t) := by
      rw [show 2 * g * t = 2 * (g * t) by ring, Real.sin_two_mul]; ring
    rw [← hfun, hval] at hcomb
    have hle1 : Real.sin (2 * g * t) ≤ 1 := Real.sin_le_one _
    exact ⟨hcomb, by nlinarith⟩
  have hd0 : HasDerivAt (fun s ↦ chordalHalfSqDist (ψ 0) (ψ s)) 0 0 := by
    simpa using (hderiv 0).1
  have horth_d : chordalHalfSqDist (ψ 0) (ψ (engineCycleTime g)) = 1 / 2 := by
    rw [hformula, engineCycleTime_def, show g * (Real.pi / (2 * g)) = Real.pi / 2 by
      field_simp [hg.ne'], Real.sin_pi_div_two]; norm_num
  have hpi : (1 / 2 : ℝ) ≠ Real.pi / 2 := by linarith [Real.two_le_pi]
  exact ⟨hnot_tri, hformula, hderiv, hd0, hg.ne, horth_d, hpi⟩

/-! ### Erratum 3 (Section III, line 200): Compact Working System Energy Change -/

private lemma vonNeumannEntropy_qubitKetBra (i : Fin 2) :
    (qubitKetBra i).vonNeumannEntropy = 0 := by
  have h0 : cfc Real.negMulLog (qubitKetBra i) = 0 := by
    have hev : ∀ j : Fin 2,
        Matrix.toEuclideanLin (cfc Real.negMulLog (qubitKetBra i))
          (EuclideanSpace.single j (1 : ℂ)) = 0 := fun j ↦ by
      by_cases hji : j = i
      · have heig : Matrix.toEuclideanLin (qubitKetBra i) (EuclideanSpace.single j (1 : ℂ)) =
            ((1 : ℝ) : ℂ) • EuclideanSpace.single j (1 : ℂ) := by
          rw [← Matrix.toEuclideanCLM_apply]; ext k
          rw [Matrix.toEuclideanCLM_apply_apply]
          subst hji; fin_cases j <;> fin_cases k <;> simp [qubitKetBra_apply]
        rw [(isHermitian_qubitKetBra i).toEuclideanLin_cfc_apply_of_apply_eq_smul
          Real.negMulLog heig]
        change ((Real.negMulLog 1 : ℝ) : ℂ) • EuclideanSpace.single j (1 : ℂ) = 0
        rw [Real.negMulLog_one, Complex.ofReal_zero, zero_smul]
      · have heig : Matrix.toEuclideanLin (qubitKetBra i) (EuclideanSpace.single j (1 : ℂ)) =
            ((0 : ℝ) : ℂ) • EuclideanSpace.single j (1 : ℂ) := by
          rw [← Matrix.toEuclideanCLM_apply]; ext k
          rw [Matrix.toEuclideanCLM_apply_apply]
          fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [qubitKetBra_apply]
        rw [(isHermitian_qubitKetBra i).toEuclideanLin_cfc_apply_of_apply_eq_smul
          Real.negMulLog heig]
        change ((Real.negMulLog 0 : ℝ) : ℂ) • EuclideanSpace.single j (1 : ℂ) = 0
        rw [Real.negMulLog_zero, Complex.ofReal_zero, zero_smul]
    ext k j
    have hj := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v k) (hev j)
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply] at hj
    fin_cases j <;> fin_cases k <;> simp_all
  rw [Matrix.vonNeumannEntropy_def, h0, Matrix.trace_zero, map_zero]

/-- **Erratum 3 (Section III, line 200)**: across the compact one-step cycle `|0⟩⟨0|_S → |1⟩⟨1|_S`,
the von Neumann entropy of `S` remains constant at `0`, yet its energy strictly increases by
`a₁ - a₀ > 0` (`EW₁ + EW₂ > 0` in the four-qubit composite) whenever `a₀ < a₁`. -/
theorem erratum3_compact_system_energy_changes {a₀ a₁ : ℝ} (ha : a₀ < a₁) :
    (qubitKetBra 0).vonNeumannEntropy = 0 ∧ (qubitKetBra 1).vonNeumannEntropy = 0 ∧
      RCLike.re ((qubitKetBra 1) * compactSystemHamiltonian a₀ a₁).trace -
        RCLike.re ((qubitKetBra 0) * compactSystemHamiltonian a₀ a₁).trace = a₁ - a₀ ∧
      0 < RCLike.re ((qubitKetBra 1) * compactSystemHamiltonian a₀ a₁).trace -
        RCLike.re ((qubitKetBra 0) * compactSystemHamiltonian a₀ a₁).trace := by
  refine ⟨vonNeumannEntropy_qubitKetBra 0, vonNeumannEntropy_qubitKetBra 1, ?_, ?_⟩ <;>
    simp [trace_qubitKetBra_zero_mul_compactSystemHamiltonian,
      trace_qubitKetBra_one_mul_compactSystemHamiltonian, sub_pos.mpr ha]

/-! ### Erratum 4 (Appendix C, lines 385–387): Same-`β₁` Exponent Typo -/

/-- **Erratum 4 (Appendix C, lines 385–387)**: `exists_degeneracy_eq_not_same_beta_sum` exhibits a
`HasExpDegeneracyScaling` model with `0 < β₁ < β₂`, `gB (E₁, E₂) = gB (E₁', E₂')`, and positive
extracted work `-((E₁' - E₁) + (E₂' - E₂)) > 0` where `β₁ (E₁' - E₁) + β₁ (E₂' - E₂) ≠ 0`;
moreover, for `β₁ ≠ 0`, that literal identity forces extracted work to vanish, whereas the repaired
condition with `β₂` (`microcanonical_positive_work_compatible`) permits `W_ext > 0`. -/
theorem erratum4_appendixC_beta1_typo :
    (∃ (gB : ℝ × ℝ → ℝ) (β₁ β₂ E₁ E₂ E₁' E₂' : ℝ) (ℰ : Set (ℝ × ℝ)),
      0 < β₁ ∧ β₁ < β₂ ∧ HasExpDegeneracyScaling gB β₁ β₂ ℰ ∧
      (E₁, E₂) ∈ ℰ ∧ (E₁', E₂') ∈ ℰ ∧ gB (E₁, E₂) = gB (E₁', E₂') ∧
      0 < -((E₁' - E₁) + (E₂' - E₂)) ∧
      β₁ * (E₁' - E₁) + β₁ * (E₂' - E₂) ≠ 0) ∧
    (∀ {β₁ E₁ E₂ E₁' E₂' : ℝ}, β₁ ≠ 0 →
      β₁ * (E₁' - E₁) + β₁ * (E₂' - E₂) = 0 → -((E₁' - E₁) + (E₂' - E₂)) = 0) := by
  refine ⟨exists_degeneracy_eq_not_same_beta_sum, fun {β₁ E₁ E₂ E₁' E₂'} hβ hsum ↦ ?_⟩
  have hfac : β₁ * ((E₁' - E₁) + (E₂' - E₂)) = 0 := by linarith
  exact neg_eq_zero.mpr ((mul_eq_zero.mp hfac).resolve_left hβ)

/-! ### Erratum 5 (Section IV, lines 269–270 & Appendix E, lines 433–453): Dipole Non-Hermiticity -/

/-- **Erratum 5 (Section IV, lines 269–270 & Appendix E, lines 433–453)**: factoring `θ_k(N_k)`
outside `(a_k σ_{3k} + h.c.)` breaks Hermiticity for every finite truncation `K ≥ 2` and every
nonzero coupling `g₁ ≠ 0` on the infinite-dimensional three-level `Λ`-space under `susskindTheta`,
whereas the symmetric operator `jcResonantRWA_atomCavityCoupling` is Hermitian. -/
theorem erratum5_dipole_ordering_nonHermitian :
    (∀ K : ℕ, 2 ≤ K → ¬ (leftDistributedDipoleMat K susskindTheta).IsHermitian) ∧
    (∀ (Δ : ℝ) (f₁ f₂ : ℕ → ℝ) {g₁ : ℝ} (g₂ : ℝ), g₁ ≠ 0 →
      ∑' x : ℕ × ℕ × Fin 3, star (lambdaBasisKet 0 0 2 x) *
          lambdaInteractionHILiteral Δ f₁ f₂ susskindTheta susskindTheta g₁ g₂
            (lambdaBasisKet 1 0 0) x ≠
        ∑' x : ℕ × ℕ × Fin 3,
          star (lambdaInteractionHILiteral Δ f₁ f₂ susskindTheta susskindTheta g₁ g₂
            (lambdaBasisKet 0 0 2) x) * lambdaBasisKet 1 0 0 x) := by
  refine ⟨fun K hK hH ↦ ?_, fun Δ f₁ f₂ {g₁} g₂ hg₁ heq ↦ ?_⟩
  · let ns : Fin K × Fin 2 := (⟨1, by omega⟩, 0)
    let ms : Fin K × Fin 2 := (⟨0, by omega⟩, 1)
    have hentry := congrFun (congrFun hH.eq ns) ms
    rw [Matrix.conjTranspose_apply, leftDistributedDipoleMat_apply, leftDistributedDipoleMat_apply]
      at hentry
    have hleft : (susskindTheta 1 : ℂ) * QuantumInformation.bosonAnnihilate K ⟨1, by omega⟩
          ⟨0, by omega⟩ * atomRaise 0 1 +
        (susskindTheta 1 : ℂ) * QuantumInformation.bosonCreate K ⟨1, by omega⟩ ⟨0, by omega⟩ *
          atomLower 0 1 = (susskindTheta 1 : ℂ) := by
      simp [QuantumInformation.bosonAnnihilate_apply, QuantumInformation.bosonCreate_apply]
    have hright : star ((susskindTheta 0 : ℂ) * QuantumInformation.bosonAnnihilate K ⟨0, by omega⟩
          ⟨1, by omega⟩ * atomRaise 1 0 +
        (susskindTheta 0 : ℂ) * QuantumInformation.bosonCreate K ⟨0, by omega⟩ ⟨1, by omega⟩ *
          atomLower 1 0) = (susskindTheta 0 : ℂ) := by
      simp [QuantumInformation.bosonAnnihilate_apply, QuantumInformation.bosonCreate_apply,
        Complex.conj_ofReal]
    rw [hleft, hright] at hentry
    have hr := Complex.ofReal_injective hentry
    have h0 : susskindTheta 0 = 1 := by simp [susskindTheta_def]
    have h1 : susskindTheta 1 = (Real.sqrt 2)⁻¹ := by simp [susskindTheta_def]; norm_num
    rw [h0, h1] at hr
    have hsq : (1 : ℝ) = Real.sqrt 2 := by simpa using congrArg Inv.inv hr
    have := congrArg (fun r ↦ r ^ 2) hsq
    rw [one_pow, Real.sq_sqrt (by norm_num)] at this
    norm_num at this
  · have hlhs : ∑' x : ℕ × ℕ × Fin 3, star (lambdaBasisKet 0 0 2 x) *
        lambdaInteractionHILiteral Δ f₁ f₂ susskindTheta susskindTheta g₁ g₂
          (lambdaBasisKet 1 0 0) x = (g₁ : ℂ) := by
      rw [tsum_eq_single ((0, 0, 2) : ℕ × ℕ × Fin 3)]
      · simp [lambdaInteractionHILiteral_def, lambdaDipoleH1Literal_def,
          lambdaStateOfComponents_def, weightedAnnihilate1_apply, susskindTheta_def]
      · intro x hx; simp [lambdaBasisKet_apply, hx]
    have hrhs : ∑' x : ℕ × ℕ × Fin 3,
        star (lambdaInteractionHILiteral Δ f₁ f₂ susskindTheta susskindTheta g₁ g₂
          (lambdaBasisKet 0 0 2) x) * lambdaBasisKet 1 0 0 x =
        ((g₁ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [tsum_eq_single ((1, 0, 0) : ℕ × ℕ × Fin 3)]
      · simp [lambdaInteractionHILiteral_def, lambdaDipoleH1Literal_def,
          lambdaStateOfComponents_def, susskindTheta_def, Complex.conj_ofReal]
        norm_num
      · intro x hx; simp [lambdaBasisKet_apply, hx]
    rw [hlhs, hrhs] at heq
    have hr : g₁ = g₁ * (Real.sqrt 2)⁻¹ := Complex.ofReal_injective heq
    have hinv : (Real.sqrt 2)⁻¹ = 1 := by
      have : g₁ * 1 = g₁ * (Real.sqrt 2)⁻¹ := by simpa using hr
      exact (mul_left_cancel₀ hg₁ this).symm
    have hsq : (1 : ℝ) = Real.sqrt 2 := by simpa using congrArg Inv.inv hinv
    have h2 := congrArg (fun r ↦ r ^ 2) hsq
    rw [one_pow, Real.sq_sqrt (by norm_num)] at h2
    norm_num at h2

/-! ### Erratum 6 (Section IV, line 276 & Appendix E, lines 462–474): Stark Shift Mismatch -/

/-- **Erratum 6 (Section IV, line 276 & Appendix E, lines 462–474)**: for any `Δ ≠ 0` and
`g₁, g₂ ≠ 0`, (1) `(g₁² / Δ) θ_{SG}(n)²` disagrees with the true `starkCompPotential` at both
`n = 0` and `n = 1`, (2) no spin-independent `f₁(N₁) + f₂(N₂)` cancels the state-selective Stark
shifts of `ramanUncompEffRepaired` identically across `|1, 0, 0⟩` and `|1, 0, 1⟩`, and (3) the
literal swapped Hamiltonian `ramanEffLiteral` disagrees with `ramanEffRepaired`. -/
theorem erratum6_stark_compensation_mismatch {Δ g₁ g₂ : ℝ} (hΔ : Δ ≠ 0) (hg₁ : g₁ ≠ 0)
    (hg₂ : g₂ ≠ 0) :
    ((g₁ ^ 2 / Δ) * susskindTheta 0 ^ 2 ≠ starkCompPotential Δ g₁ susskindTheta 0) ∧
    ((g₁ ^ 2 / Δ) * susskindTheta 1 ^ 2 ≠ starkCompPotential Δ g₁ susskindTheta 1) ∧
    (∀ f₁ f₂ : ℕ → ℝ,
      ramanUncompEffRepaired Δ f₁ f₂ susskindTheta susskindTheta g₁ g₂ ≠
        ramanEffRepaired Δ susskindTheta susskindTheta g₁ g₂) ∧
    ramanEffLiteral Δ susskindTheta susskindTheta g₁ g₂ ≠
      ramanEffRepaired Δ susskindTheta susskindTheta g₁ g₂ := by
  have hg₁Δ : g₁ ^ 2 / Δ ≠ 0 := div_ne_zero (pow_ne_zero 2 hg₁) hΔ
  refine ⟨?_, ?_, fun f₁ f₂ hEq ↦ ?_, fun hLit ↦ ?_⟩
  · simp [susskindTheta_def, starkCompPotential_def, hg₁Δ]
  · simp only [starkCompPotential_susskindTheta, Nat.one_ne_zero, ↓reduceIte, ne_eq]
    rw [susskindTheta_def, inv_pow, Real.sq_sqrt (by norm_num)]
    intro h; apply hg₁Δ; linarith
  · let ψ₀ : ℕ × ℕ × Fin 2 → ℂ := fun x ↦ if x = (1, 0, 0) then 1 else 0
    let ψ₁ : ℕ × ℕ × Fin 2 → ℂ := fun x ↦ if x = (1, 0, 1) then 1 else 0
    have h0 := congrFun (LinearMap.congr_fun hEq ψ₀) (1, 0, 0)
    have h1 := congrFun (LinearMap.congr_fun hEq ψ₁) (1, 0, 1)
    rw [ramanUncompEffRepaired_def, ramanEffRepaired_def] at h0 h1
    simp only [twoLevelStateOfComponents_def, ↓reduceIte, one_ne_zero, Pi.sub_apply,
      Pi.add_apply, Pi.neg_apply, mode1Diag_apply, mode2Diag_apply, Pi.smul_apply,
      mul_apply_eq_comp, twoLevelComp_apply, smul_eq_mul,
      weightedCreate1_susskindTheta_apply, weightedAnnihilate2_susskindTheta_apply,
      weightedAnnihilate1_susskindTheta_apply, weightedCreate2_susskindTheta_apply, ψ₀, ψ₁]
      at h0 h1
    simp only [Nat.sub_self, Prod.mk.injEq, zero_ne_one, mul_one, mul_zero,
      sub_zero] at h0 h1
    have hdiff : ((g₁ ^ 2 / Δ : ℝ) : ℂ) = 0 := by linear_combination h1 - h0
    exact hg₁Δ (Complex.ofReal_injective hdiff)
  · let ψ₀ : ℕ × ℕ × Fin 2 → ℂ := fun x ↦ if x = (1, 0, 0) then 1 else 0
    have h := congrFun (LinearMap.congr_fun hLit ψ₀) (0, 1, 1)
    rw [ramanEffLiteral_def, ramanUncompEffLiteral_def, ramanEffRepaired_def] at h
    simp only [twoLevelStateOfComponents_def, one_ne_zero, ↓reduceIte, Pi.sub_apply,
      mode1Diag_apply, Pi.smul_apply, mul_apply_eq_comp, smul_eq_mul, mode1Create_apply,
      ψ₀] at h
    norm_num [sub_eq_add_neg] at h
    simp [hg₁, hg₂, hΔ] at h

/-! ### Erratum 7 (Section IV, lines 280, 299, 301): Transposed `σ₁₂`/`σ₂₁` in `H'_I` -/

/-- Unitary time evolution generated by the literal line-280 transposed interaction
`cavityInteractionHPrimeLiteral`. -/
def cavityEvolutionUnitaryLiteral (ħ g t : ℝ) : CavityTwoLevelSpace →L[ℂ] CavityTwoLevelSpace :=
  NormedSpace.exp (((-Complex.I * t / ħ) : ℂ) • cavityInteractionHPrimeLiteral ħ g)

theorem cavityEvolutionUnitaryLiteral_def (ħ g t : ℝ) :
    cavityEvolutionUnitaryLiteral ħ g t =
      NormedSpace.exp (((-Complex.I * t / ħ) : ℂ) • cavityInteractionHPrimeLiteral ħ g) := by rfl

/-- Reduced final thermal atomic state under the literal line-280 interaction `H'_{I,\mathrm{lit}}`.
-/
def cavityAtomStateLiteral (β₁ β₂ ħ ω₁ ω₂ g t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ ∑' nm : ℕ × ℕ,
    (cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂ nm : ℂ) *
      atomReducedMatrix (cavityEvolutionUnitaryLiteral ħ g t (fockAtomKet nm.1 nm.2 0)) i j

theorem cavityAtomStateLiteral_def (β₁ β₂ ħ ω₁ ω₂ g t : ℝ) :
    cavityAtomStateLiteral β₁ β₂ ħ ω₁ ω₂ g t =
      Matrix.of fun i j ↦ ∑' nm : ℕ × ℕ,
        (cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂ nm : ℂ) *
          atomReducedMatrix (cavityEvolutionUnitaryLiteral ħ g t (fockAtomKet nm.1 nm.2 0)) i j :=
  by rfl

private def ramanLitSwap : CavityTwoLevelSpace →L[ℂ] CavityTwoLevelSpace :=
  cavityInteractionHPrimeLiteral 1 1

private def ramanLitProj : CavityTwoLevelSpace →L[ℂ] CavityTwoLevelSpace :=
  ramanLitSwap * ramanLitSwap

private lemma ramanLitSwap_apply (ψ : CavityTwoLevelSpace) (idx : CavityTwoLevelIdx) :
    ramanLitSwap ψ idx =
      if idx.2.2 = 0 then (if 1 ≤ idx.2.1 then ψ (idx.1 + 1, idx.2.1 - 1, 1) else 0)
      else (if 1 ≤ idx.1 then ψ (idx.1 - 1, idx.2.1 + 1, 0) else 0) := by
  rw [ramanLitSwap, cavityInteractionHPrimeLiteral_apply, one_mul, one_smul]

private lemma cavityInteractionHPrimeLiteral_eq_smul (ħ g : ℝ) :
    cavityInteractionHPrimeLiteral ħ g = (ħ * g) • ramanLitSwap := by
  ext ψ idx; rw [cavityInteractionHPrimeLiteral_apply]; simp [ramanLitSwap_apply]

private lemma ramanLitProj_apply (ψ : CavityTwoLevelSpace) (idx : CavityTwoLevelIdx) :
    ramanLitProj ψ idx =
      if (idx.2.2 = 0 ∧ 1 ≤ idx.2.1) ∨ (idx.2.2 = 1 ∧ 1 ≤ idx.1) then ψ idx else 0 := by
  rcases idx with ⟨n, m, s⟩
  change ramanLitSwap (ramanLitSwap ψ) (n, m, s) = _
  fin_cases s <;> [cases m; cases n] <;> simp [ramanLitSwap_apply]

private lemma ramanLitSwap_mul_proj :
    ramanLitSwap * ramanLitProj = ramanLitSwap ∧
      ramanLitProj * ramanLitSwap = ramanLitSwap ∧
      ramanLitProj * ramanLitProj = ramanLitProj := by
  refine ⟨?_, ?_, ?_⟩ <;> ext ψ ⟨n, m, s⟩
  · fin_cases s <;> [cases m; cases n] <;>
      simp [mul_apply_eq_comp, ramanLitSwap_apply, ramanLitProj_apply]
  · fin_cases s <;> [cases m; cases n] <;>
      simp [mul_apply_eq_comp, ramanLitSwap_apply, ramanLitProj_apply]
  · simp only [mul_apply_eq_comp, ramanLitProj_apply]; split_ifs <;> rfl

private lemma ramanLitSwap_pow_even_succ (k : ℕ) :
    ramanLitSwap ^ (2 * (k + 1)) = ramanLitProj := by
  induction k with
  | zero => exact sq ramanLitSwap
  | succ k ih =>
    rw [show 2 * (k + 2) = 2 * (k + 1) + 2 by omega, pow_add, ih, sq, ← ramanLitProj,
      ramanLitSwap_mul_proj.2.2]

private lemma ramanLitSwap_pow_odd (k : ℕ) : ramanLitSwap ^ (2 * k + 1) = ramanLitSwap := by
  cases k with | zero => exact pow_one _ | succ k =>
    rw [pow_succ, ramanLitSwap_pow_even_succ k, ramanLitSwap_mul_proj.2.1]

private theorem exp_neg_I_smul_ramanLitSwap (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • ramanLitSwap) =
      (1 - ramanLitProj) + (Real.cos θ : ℂ) • ramanLitProj -
        (Complex.I * (Real.sin θ : ℂ)) • ramanLitSwap := by
  let A := CavityTwoLevelSpace →L[ℂ] CavityTwoLevelSpace
  let z : ℂ := -Complex.I * (θ : ℂ)
  let f : ℕ → A := fun n ↦ ((n.factorial : ℂ)⁻¹) • (z • ramanLitSwap) ^ n
  let cMap : ℝ →L[ℝ] A :=
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) ramanLitProj).comp Complex.ofRealCLM
  let sMap : ℝ →L[ℝ] A :=
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) ((-Complex.I) • ramanLitSwap)).comp
      Complex.ofRealCLM
  have heven : HasSum (fun k : ℕ ↦ f (2 * k))
      ((1 - ramanLitProj) + (Real.cos θ : ℂ) • ramanLitProj) := by
    refine ((hasSum_ite_eq (0 : ℕ) (1 - ramanLitProj)).add
      ((Real.hasSum_cos θ).mapL cMap)).congr_fun fun k ↦ ?_
    cases k with
    | zero => simp [f, cMap]
    | succ k =>
      have hI : (-Complex.I) ^ (2 * (k + 1)) = (-1 : ℂ) ^ (k + 1) := by
        rw [pow_mul]; simp [Complex.I_sq]
      change ((2 * (k + 1)).factorial : ℂ)⁻¹ • (z • ramanLitSwap) ^ (2 * (k + 1)) =
        0 + (((-1 : ℝ) ^ (k + 1) * θ ^ (2 * (k + 1)) / (2 * (k + 1)).factorial : ℝ) : ℂ) •
          ramanLitProj
      rw [zero_add, smul_pow, ramanLitSwap_pow_even_succ k, smul_smul]; congr 1
      simp only [z, mul_pow, hI]; push_cast; ring
  have hodd : HasSum (fun k : ℕ ↦ f (2 * k + 1))
      (-((Complex.I * (Real.sin θ : ℂ)) • ramanLitSwap)) := by
    have hs : sMap (Real.sin θ) = -((Complex.I * (Real.sin θ : ℂ)) • ramanLitSwap) := by
      ext ψ idx
      change (Real.sin θ : ℂ) • ((-Complex.I) • ramanLitSwap) ψ idx = _
      simp only [neg_apply, smul_apply, lp.coeFn_neg, lp.coeFn_smul, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    rw [← hs]; refine ((Real.hasSum_sin θ).mapL sMap).congr_fun fun k ↦ ?_
    have hI : (-Complex.I) ^ (2 * k + 1) = (-Complex.I) * (-1 : ℂ) ^ k := by
      rw [pow_succ, pow_mul]; simp [Complex.I_sq, mul_comm]
    change ((2 * k + 1).factorial : ℂ)⁻¹ • (z • ramanLitSwap) ^ (2 * k + 1) =
      (((-1 : ℝ) ^ k * θ ^ (2 * k + 1) / (2 * k + 1).factorial : ℝ) : ℂ) •
        ((-Complex.I) • ramanLitSwap)
    rw [smul_pow, ramanLitSwap_pow_odd k, smul_smul, smul_smul]; congr 1
    simp only [z, mul_pow, hI]; push_cast; ring
  exact ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • ramanLitSwap)).unique
    (heven.even_add_odd hodd)).trans (sub_eq_add_neg _ _).symm

private theorem cavityEvolutionUnitaryLiteral_decomp {ħ : ℝ} (hħ : ħ ≠ 0) (g t : ℝ) :
    cavityEvolutionUnitaryLiteral ħ g t =
      (1 - ramanLitProj) + (Real.cos (g * t) : ℂ) • ramanLitProj -
        (Complex.I * (Real.sin (g * t) : ℂ)) • ramanLitSwap := by
  have hscalar : ((-Complex.I * t / ħ : ℂ) • cavityInteractionHPrimeLiteral ħ g) =
      (-Complex.I * ((g * t : ℝ) : ℂ)) • ramanLitSwap := by
    rw [cavityInteractionHPrimeLiteral_eq_smul]
    have hreal : (ħ * g) • ramanLitSwap = ((ħ * g : ℝ) : ℂ) • ramanLitSwap := by
      ext ψ idx; rw [smul_apply, smul_apply, lp.coeFn_smul, lp.coeFn_smul]; simp [Complex.real_smul]
    rw [hreal, smul_smul]; congr 1
    have hħC : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
    push_cast; field_simp [hħC]
  rw [cavityEvolutionUnitaryLiteral_def, hscalar, exp_neg_I_smul_ramanLitSwap]

private lemma cavityEvolutionUnitaryLiteral_fockAtomKet_zero_zero {ħ : ℝ} (hħ : ħ ≠ 0) (g t : ℝ)
    (n : ℕ) : cavityEvolutionUnitaryLiteral ħ g t (fockAtomKet n 0 0) = fockAtomKet n 0 0 := by
  have hP : ramanLitProj (fockAtomKet n 0 0) = 0 := by
    ext ⟨r, c, s⟩; simp only [ramanLitProj_apply, fockAtomKet_apply, lp.coeFn_zero, Pi.zero_apply]
    split_ifs <;> simp_all
  have hJ : ramanLitSwap (fockAtomKet n 0 0) = 0 := by
    change cavityInteractionHPrimeLiteral 1 1 (fockAtomKet n 0 0) = 0; simp
  rw [cavityEvolutionUnitaryLiteral_decomp hħ g t]; simp [hP, hJ]

private lemma cavityEvolutionUnitaryLiteral_fockAtomKet_zero_succ {ħ : ℝ} (hħ : ħ ≠ 0) (g t : ℝ)
    (n k : ℕ) :
    cavityEvolutionUnitaryLiteral ħ g t (fockAtomKet n (k + 1) 0) =
      QuantumInformation.rabiGeodesic (fockAtomKet n (k + 1) 0)
        (fockAtomKet (n + 1) k 1) g t := by
  have hP : ramanLitProj (fockAtomKet n (k + 1) 0) = fockAtomKet n (k + 1) 0 := by
    ext ⟨r, c, s⟩; simp only [ramanLitProj_apply, fockAtomKet_apply]; split_ifs <;> simp_all
  have hJ : ramanLitSwap (fockAtomKet n (k + 1) 0) = fockAtomKet (n + 1) k 1 := by
    change cavityInteractionHPrimeLiteral 1 1 (fockAtomKet n (k + 1) 0) = _; simp
  rw [cavityEvolutionUnitaryLiteral_decomp hħ g t, QuantumInformation.rabiGeodesic_def]
  simp [hP, hJ]

private lemma cavityAtomStateLiteral_at_tau {β₁ β₂ ħ ω₁ ω₂ g : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hħ : 0 < ħ) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hg : g ≠ 0) :
    cavityAtomStateLiteral β₁ β₂ ħ ω₁ ω₂ g (Real.pi / (2 * g)) =
      (bosonicPartitionFunction β₂ ħ ω₂)⁻¹ • atomKetBra 0 +
        (1 - (bosonicPartitionFunction β₂ ħ ω₂)⁻¹) • atomKetBra 1 := by
  let τ := Real.pi / (2 * g)
  have hblock : ∀ nm : ℕ × ℕ,
      atomReducedMatrix (cavityEvolutionUnitaryLiteral ħ g τ (fockAtomKet nm.1 nm.2 0)) =
        if nm.2 = 0 then atomKetBra 0 else atomKetBra 1 := by
    rintro ⟨n, _ | k⟩
    · rw [cavityEvolutionUnitaryLiteral_fockAtomKet_zero_zero hħ.ne' g τ n,
        atomReducedMatrix_fockAtomKet]; rfl
    · rw [cavityEvolutionUnitaryLiteral_fockAtomKet_zero_succ hħ.ne' g τ n k,
        QuantumInformation.rabiGeodesic_at_pi_div_two_mul _ _ hg]
      have hphase : atomReducedMatrix ((-Complex.I) • fockAtomKet (n + 1) k 1) = atomKetBra 1 := by
        rw [← atomReducedMatrix_fockAtomKet (n + 1) k 1]; ext i j
        simp only [atomReducedMatrix_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, star_mul',
          star_neg, Complex.star_def, Complex.conj_I, neg_neg]
        refine tsum_congr fun nm ↦ ?_
        calc (-Complex.I * fockAtomKet (n + 1) k 1 (nm.1, nm.2, i)) *
              (Complex.I * (starRingEnd ℂ) (fockAtomKet (n + 1) k 1 (nm.1, nm.2, j)))
            = (-(Complex.I ^ 2)) * (fockAtomKet (n + 1) k 1 (nm.1, nm.2, i) *
                (starRingEnd ℂ) (fockAtomKet (n + 1) k 1 (nm.1, nm.2, j))) := by ring
          _ = fockAtomKet (n + 1) k 1 (nm.1, nm.2, i) *
                (starRingEnd ℂ) (fockAtomKet (n + 1) k 1 (nm.1, nm.2, j)) := by
              rw [Complex.I_sq]; ring
      simpa using hphase
  let Z₂ := bosonicPartitionFunction β₂ ħ ω₂
  have hZ₂ : 0 < Z₂ := bosonicPartitionFunction_pos hβ₂ hħ hω₂
  have hp_sum := summable_cavityBoltzmannProb hβ₁ hβ₂ hħ hω₁ hω₂
  let p := cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂
  have hp0 : Summable fun nm : ℕ × ℕ ↦ if nm.2 = 0 then p nm else 0 :=
    hp_sum.of_norm_bounded (g := p) fun nm ↦ by
      have hnn : 0 ≤ p nm := cavityBoltzmannProb_nonneg hβ₁ hβ₂ hħ hω₁ hω₂ nm
      by_cases hm : nm.2 = 0
      · simp [hm, Real.norm_eq_abs, abs_of_nonneg hnn]
      · simp [hm, hnn]
  have hp1 : Summable fun nm : ℕ × ℕ ↦ if nm.2 = 0 then 0 else p nm :=
    hp_sum.of_norm_bounded (g := p) fun nm ↦ by
      have hnn : 0 ≤ p nm := cavityBoltzmannProb_nonneg hβ₁ hβ₂ hħ hω₁ hω₂ nm
      by_cases hm : nm.2 = 0
      · simp [hm, hnn]
      · simp [hm, Real.norm_eq_abs, abs_of_nonneg hnn]
  have hp_eq : ∀ n m : ℕ, p (n, m) =
      (Real.exp (-(β₁ * ħ * ω₁ * n)) / bosonicPartitionFunction β₁ ħ ω₁) *
        (Real.exp (-(β₂ * ħ * ω₂ * m)) / Z₂) := fun n m ↦ by
    dsimp [p, Z₂]; rw [cavityBoltzmannProb_mk, sub_eq_add_neg, Real.exp_add, div_mul_div_comm]
  have hcol0 : ∑' n : ℕ, p (n, 0) = Z₂⁻¹ := by
    simp_rw [hp_eq _ 0, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, tsum_mul_right,
      tsum_div_const, ← bosonicPartitionFunction_def,
      div_self (bosonicPartitionFunction_pos hβ₁ hħ hω₁).ne', one_mul, one_div]
  have hemb : (∑' nm : ℕ × ℕ, if nm.2 = 0 then p nm else 0) = ∑' n : ℕ, p (n, 0) := by
    have hinj : Function.Injective (fun n : ℕ ↦ (n, (0 : ℕ))) := fun _ _ h ↦ (Prod.mk.inj h).1
    rw [← hinj.tsum_eq (f := fun nm ↦ if nm.2 = 0 then p nm else 0)]
    · exact tsum_congr fun n ↦ by simp
    · rintro ⟨n, m⟩ hm; rw [Function.mem_support] at hm
      by_cases hm0 : m = 0
      · exact ⟨n, Prod.ext rfl hm0.symm⟩
      · exact absurd (by simp [hm0]) hm
  have hcol1 : ∑' nm : ℕ × ℕ, (if nm.2 = 0 then 0 else p nm) = 1 - Z₂⁻¹ := by
    have hsplit := (hp0.tsum_add hp1).symm.trans (tsum_congr fun nm ↦ by split_ifs <;> ring)
    rw [tsum_cavityBoltzmannProb_eq_one hβ₁ hβ₂ hħ hω₁ hω₂] at hsplit
    linarith [hemb, hcol0]
  have hp0' : HasSum (fun nm : ℕ × ℕ ↦ if nm.2 = 0 then p nm else 0) Z₂⁻¹ := by
    rw [← hcol0, ← hemb]; exact hp0.hasSum
  have hp1' : HasSum (fun nm : ℕ × ℕ ↦ if nm.2 = 0 then 0 else p nm) (1 - Z₂⁻¹) := by
    rw [← hcol1]; exact hp1.hasSum
  rw [cavityAtomStateLiteral_def]
  ext i j; rw [Matrix.of_apply]
  have hterm : ∀ nm : ℕ × ℕ, (cavityBoltzmannProb β₁ β₂ ħ ω₁ ω₂ nm : ℂ) *
      atomReducedMatrix (cavityEvolutionUnitaryLiteral ħ g (Real.pi / (2 * g))
        (fockAtomKet nm.1 nm.2 0)) i j =
      ((if nm.2 = 0 then p nm else 0 : ℝ) : ℂ) * atomKetBra 0 i j +
        ((if nm.2 = 0 then 0 else p nm : ℝ) : ℂ) * atomKetBra 1 i j := fun nm ↦ by
    change (p nm : ℂ) * atomReducedMatrix (cavityEvolutionUnitaryLiteral ħ g τ
        (fockAtomKet nm.1 nm.2 0)) i j = _
    have hblk := congr_fun (congr_fun (hblock nm) i) j
    rw [hblk]
    by_cases hm : nm.2 = 0 <;> simp [hm]
  rw [tsum_congr hterm]
  have hs0 : HasSum (fun nm : ℕ × ℕ ↦
      ((if nm.2 = 0 then p nm else 0 : ℝ) : ℂ) * atomKetBra 0 i j)
      (((Z₂⁻¹ : ℝ) : ℂ) * atomKetBra 0 i j) :=
    (Complex.ofRealCLM.hasSum hp0').mul_right (atomKetBra 0 i j)
  have hs1 : HasSum (fun nm : ℕ × ℕ ↦
      ((if nm.2 = 0 then 0 else p nm : ℝ) : ℂ) * atomKetBra 1 i j)
      (((1 - Z₂⁻¹ : ℝ) : ℂ) * atomKetBra 1 i j) :=
    (Complex.ofRealCLM.hasSum hp1').mul_right (atomKetBra 1 i j)
  rw [(hs0.add hs1).tsum_eq]
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Z₂]

/-- **Erratum 7 (Section IV, lines 280, 299, 301)**: under all standing assumptions
`0 < β₁ < β₂`, `0 < ħ`, `0 < ω₁`, `0 < ω₂`, `0 < g`, `β₁ * ω₁ = β₂ * ω₂`, `ω₀ = ω₁ - ω₂`, the
literal transposed `σ₁₂`/`σ₂₁` Hamiltonian `cavityInteractionHPrimeLiteral`:
(1) maps `|0, 1, 0⟩ ↦ (ħ g) |1, 0, 1⟩`, changing `cavityBareEnergy` by `2 ħ ω₀ > 0` and failing to
commute with bounded strictly monotone functions of `cavityBareEnergy`, whereas the repaired
transitions strictly conserve `cavityBathWeighted β₁ β₂ ħ ω₁ ω₂`;
(2) evolves the thermal ensemble at `τ = π / (2 g)` to
`Z_{B₂}⁻¹ |1⟩⟨1|_S + (1 - Z_{B₂}⁻¹) |2⟩⟨2|_S`, which agrees with `cavityAtomState` only
accidentally when `β₁ * ω₁ = β₂ * ω₂`, differs for every `β₁' * ω₁ ≠ β₂ * ω₂`, and fails to
converge to `|2⟩⟨2|_S` as `β₁' → 0⁺`. -/
theorem erratum7_cavity_sigma_transposition_counterexample {β₁ β₂ ħ ω₁ ω₂ ω₀ g : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (hħ : 0 < ħ) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hg : 0 < g)
    (hβω : β₁ * ω₁ = β₂ * ω₂) (hres : ω₀ = ω₁ - ω₂) :
    let τ := Real.pi / (2 * g)
    cavityInteractionHPrimeLiteral ħ g (fockAtomKet 0 1 0) = (ħ * g) • fockAtomKet 1 0 1 ∧
      (∀ n : ℕ, cavityInteractionHPrimeLiteral ħ g (fockAtomKet n 0 0) = 0) ∧
      cavityBareEnergy ħ ω₁ ω₂ ω₀ (1, 0, 1) - cavityBareEnergy ħ ω₁ ω₂ ω₀ (0, 1, 0) =
        2 * ħ * ω₀ ∧
      0 < 2 * ħ * ω₀ ∧
      (∀ n m : ℕ, cavityBathWeighted β₁ β₂ ħ ω₁ ω₂ (n + 1, m, 0) =
        cavityBathWeighted β₁ β₂ ħ ω₁ ω₂ (n, m + 1, 1)) ∧
      (∃ (φ : ℝ → ℂ) (hφ : BddAbove (Set.range fun idx ↦ ‖φ (cavityBareEnergy ħ ω₁ ω₂ ω₀ idx)‖)),
        ¬ Commute (cavityInteractionHPrimeLiteral ħ g)
          (diagCLM (fun idx ↦ φ (cavityBareEnergy ħ ω₁ ω₂ ω₀ idx)) hφ)) ∧
      cavityAtomStateLiteral β₁ β₂ ħ ω₁ ω₂ g τ =
        (bosonicPartitionFunction β₂ ħ ω₂)⁻¹ • atomKetBra 0 +
          (1 - (bosonicPartitionFunction β₂ ħ ω₂)⁻¹) • atomKetBra 1 ∧
      cavityAtomStateLiteral β₁ β₂ ħ ω₁ ω₂ g τ = cavityAtomState β₁ β₂ ħ ω₁ ω₂ g τ ∧
      (∀ β₁' : ℝ, 0 < β₁' → β₁' * ω₁ ≠ β₂ * ω₂ →
        cavityAtomStateLiteral β₁' β₂ ħ ω₁ ω₂ g τ ≠
          cavityAtomState β₁' β₂ ħ ω₁ ω₂ g τ) ∧
      ¬ Tendsto (fun β₁' ↦ cavityAtomStateLiteral β₁' β₂ ħ ω₁ ω₂ g τ)
        (𝓝[>] 0) (𝓝 (atomKetBra 1)) := by
  intro τ
  have hβ₂ : 0 < β₂ := hβ₁.trans hβ
  have hω₀_pos : 0 < ω₀ := by nlinarith
  have hEdiff : cavityBareEnergy ħ ω₁ ω₂ ω₀ (1, 0, 1) -
      cavityBareEnergy ħ ω₁ ω₂ ω₀ (0, 1, 0) = 2 * ħ * ω₀ := by
    simp [cavityBareEnergy_mk, hres]; ring
  have hcomm_not : ∃ (φ : ℝ → ℂ)
      (hφ : BddAbove (Set.range fun idx ↦ ‖φ (cavityBareEnergy ħ ω₁ ω₂ ω₀ idx)‖)),
      ¬ Commute (cavityInteractionHPrimeLiteral ħ g)
        (diagCLM (fun idx ↦ φ (cavityBareEnergy ħ ω₁ ω₂ ω₀ idx)) hφ) := by
    let φ : ℝ → ℂ := fun r ↦ (Real.arctan r : ℂ)
    have hφ : BddAbove (Set.range fun idx ↦ ‖φ (cavityBareEnergy ħ ω₁ ω₂ ω₀ idx)‖) := by
      refine ⟨Real.pi / 2, ?_⟩
      rintro _ ⟨idx, rfl⟩
      have hmem := Real.arctan_mem_Ioo (cavityBareEnergy ħ ω₁ ω₂ ω₀ idx)
      dsimp [φ]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨hmem.1.le, hmem.2.le⟩
    refine ⟨φ, hφ, fun hcomm ↦ ?_⟩
    have hev := congrArg (fun T : CavityTwoLevelSpace →L[ℂ] CavityTwoLevelSpace ↦
      T (fockAtomKet 0 1 0) (1, 0, 1)) hcomm.eq
    simp only [mul_apply_eq_comp, diagCLM_apply,
      cavityInteractionHPrimeLiteral_fockAtomKet_zero_succ, cavityInteractionHPrimeLiteral_apply,
      fockAtomKet_apply, lp.coeFn_smul, Pi.smul_apply, Complex.real_smul] at hev
    have hneq : φ (cavityBareEnergy ħ ω₁ ω₂ ω₀ (1, 0, 1)) ≠
        φ (cavityBareEnergy ħ ω₁ ω₂ ω₀ (0, 1, 0)) := by
      intro hEq
      have hr : Real.arctan (cavityBareEnergy ħ ω₁ ω₂ ω₀ (1, 0, 1)) =
          Real.arctan (cavityBareEnergy ħ ω₁ ω₂ ω₀ (0, 1, 0)) := Complex.ofReal_injective hEq
      have hEeq := Real.arctan_injective hr
      linarith [hEdiff, mul_pos hħ hω₀_pos]
    have hħg : ((ħ * g : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hħ hg).ne'
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Nat.le_refl, Nat.sub_self, zero_add,
      mul_one] at hev
    have hmul : ((ħ * g : ℝ) : ℂ) * φ (cavityBareEnergy ħ ω₁ ω₂ ω₀ (1, 0, 1)) =
        ((ħ * g : ℝ) : ℂ) * φ (cavityBareEnergy ħ ω₁ ω₂ ω₀ (0, 1, 0)) := by
      linear_combination -hev
    exact hneq (mul_left_cancel₀ hħg hmul)
  have hst : cavityAtomStateLiteral β₁ β₂ ħ ω₁ ω₂ g τ =
      (bosonicPartitionFunction β₂ ħ ω₂)⁻¹ • atomKetBra 0 +
        (1 - (bosonicPartitionFunction β₂ ħ ω₂)⁻¹) • atomKetBra 1 :=
    cavityAtomStateLiteral_at_tau hβ₁ hβ₂ hħ hω₁ hω₂ hg.ne'
  have hcoinc : cavityAtomStateLiteral β₁ β₂ ħ ω₁ ω₂ g τ =
      cavityAtomState β₁ β₂ ħ ω₁ ω₂ g τ := by
    rw [hst, cavityAtomState_at_pi_div_two_mul hβ₁ hβ₂ hħ hω₁ hω₂ hg.ne']
    have hZ : bosonicPartitionFunction β₂ ħ ω₂ = bosonicPartitionFunction β₁ ħ ω₁ := by
      rw [bosonicPartitionFunction_eq hβ₂ hħ hω₂, bosonicPartitionFunction_eq hβ₁ hħ hω₁,
        show β₂ * ħ * ω₂ = β₁ * ħ * ω₁ by linear_combination -ħ * hβω]
    rw [hZ]
  have hneq_state : ∀ β₁' : ℝ, 0 < β₁' → β₁' * ω₁ ≠ β₂ * ω₂ →
      cavityAtomStateLiteral β₁' β₂ ħ ω₁ ω₂ g τ ≠ cavityAtomState β₁' β₂ ħ ω₁ ω₂ g τ := by
    intro β₁' hβ₁' hne hEq
    rw [cavityAtomStateLiteral_at_tau hβ₁' hβ₂ hħ hω₁ hω₂ hg.ne',
      cavityAtomState_at_pi_div_two_mul hβ₁' hβ₂ hħ hω₁ hω₂ hg.ne'] at hEq
    have h00 := congr_fun₂ hEq 0 0
    simp only [Matrix.add_apply, Matrix.smul_apply, atomKetBra_apply, Fin.isValue, and_self,
      ↓reduceIte, mul_one, one_ne_zero, mul_zero, add_zero, Complex.real_smul] at h00
    have hZeq := inv_injective (Complex.ofReal_injective h00)
    rw [bosonicPartitionFunction_eq hβ₂ hħ hω₂, bosonicPartitionFunction_eq hβ₁' hħ hω₁] at hZeq
    have hexp : Real.exp (-(β₂ * ħ * ω₂)) = Real.exp (-(β₁' * ħ * ω₁)) := by
      have := inv_injective hZeq; linarith
    have harg := Real.exp_injective hexp
    have : β₁' * ω₁ * ħ = β₂ * ω₂ * ħ := by linarith
    exact hne (mul_right_cancel₀ hħ.ne' this)
  have hnot_lim : ¬ Tendsto (fun β₁' ↦ cavityAtomStateLiteral β₁' β₂ ħ ω₁ ω₂ g τ)
      (𝓝[>] 0) (𝓝 (atomKetBra 1)) := by
    intro hlim
    have h00 : Tendsto (fun β₁' ↦ cavityAtomStateLiteral β₁' β₂ ħ ω₁ ω₂ g τ 0 0)
        (𝓝[>] 0) (𝓝 (atomKetBra 1 0 0)) :=
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim 0) 0
    have hev : (fun β₁' ↦ cavityAtomStateLiteral β₁' β₂ ħ ω₁ ω₂ g τ 0 0) =ᶠ[𝓝[>] 0]
        fun _ ↦ (((bosonicPartitionFunction β₂ ħ ω₂)⁻¹ : ℝ) : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with β₁' hβ₁'
      rw [cavityAtomStateLiteral_at_tau hβ₁' hβ₂ hħ hω₁ hω₂ hg.ne']
      simp [atomKetBra_apply, Complex.real_smul]
    have hconst := h00.congr' hev
    have heq_lim := tendsto_nhds_unique hconst tendsto_const_nhds
    have hZpos : 0 < bosonicPartitionFunction β₂ ħ ω₂ := bosonicPartitionFunction_pos hβ₂ hħ hω₂
    have hne0 : (bosonicPartitionFunction β₂ ħ ω₂)⁻¹ ≠ 0 := inv_ne_zero hZpos.ne'
    have h0 : (((bosonicPartitionFunction β₂ ħ ω₂)⁻¹ : ℝ) : ℂ) = 0 := by
      simpa [atomKetBra_apply] using heq_lim.symm
    exact hne0 (Complex.ofReal_injective h0)
  refine ⟨cavityInteractionHPrimeLiteral_fockAtomKet_zero_succ ħ g 0 0,
    fun n ↦ cavityInteractionHPrimeLiteral_fockAtomKet_zero_zero ħ g n, hEdiff, by positivity,
    fun n m ↦ cavityBathWeighted_active_eq hβω n m, hcomm_not, hst, hcoinc, hneq_state, hnot_lim⟩

end

end Papers.arxiv_2106_01193
