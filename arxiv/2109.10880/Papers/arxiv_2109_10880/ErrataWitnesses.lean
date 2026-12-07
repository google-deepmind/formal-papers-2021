module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "Generalized
   T-product Tensor Bernstein Bounds", arXiv:2109.10880, https://arxiv.org/abs/2109.10880.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10880.TensorBernsteinBounds

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Papers.arxiv_2109_10880.SubexpBernstein
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses

Standard-Lean-axioms-only counterexamples refuting literal misstatements in `arXiv:2109.10880v2`
(`TProd_Major_Ind_v3.tex`), together with nontrivial `m = 2, p = 2,
N = 2` joint non-vacuity witnesses on non-scalar tensors for the repaired theorems in §§4.1–4.3:

1. **Literal display & hypothesis-omission counterexamples**:
   - `refutes_tProd_literal_display` (§2.1, L215): `fold (bcirc C * unfold C)` fails when `D = 0`.
   - `refutes_weak_log_maj_without_monotone` (§3.2,
     L898–916): `f(x) = x⁻¹` violates `(1) ⟹ (2)` and `(1) ⟹ (3)` when `MonotoneOn` is omitted.
   - `refutes_eq2_kyFan_equality_of_pos`, `refutes_nonTPSD_kyFan_markov_step`,
     `refutes_thm_kyFan_prob_bound_literal`, `refutes_poly_bound_a_pow_ls` (§4.1, L1737–1772):
     refutes the `Pr(‖g(S)‖_{(k)} ≥ θ) = Pr(‖exp(t g(S))‖_{(k)} ≥ exp(θ t))` identity, the
     Markov step on non-TPSD `-tIdentity`, the missing `/ min k (p * m)` exponent denominator, and
     the `a_l^{l s}` exponent typo.
   - `not_integrableOn_literal_psi_integrand`, `psiTail_neg_lt_zero`,
     `refutes_gue_eigMin_negative_scale`, `refutes_prob_eigMax_eq_singMax_gue` (§4.2, L1817–1882):
     refutes integrability of the `+ c₂ m (y - 2)^{3/2}` integrand, shows negative-argument
     `psiTail` can be strictly negative, and refutes `Pr(λ_max ≥ θ₁) = Pr(σ_max ≥ θ₁)` for GUE.
   - `not_joint_hypotheses_generalized_tensor_bernstein` (§1 & §4.3, L148–172, 1983–2050): refutes
     simultaneous `IsGUETensorEnsemble` and almost-sure subexponential operator moment bounds.
2. **Standing-hypothesis joint non-vacuity witnesses (`m = 2, p = 2, N = 2`)**:
   - `exists_joint_witness_kyFan_and_subexp`: nonlinear (`s = 2`, `g(x) = x^2`) independent
     non-scalar `2 × 2 × 2` random tensors jointly satisfying all §4.1 and repaired §4.3 hypotheses.
   - `exists_joint_witness_gue_bernstein`: mutually independent (`iIndepFun`) `2 × 2 × 2` GUE
     tensor ensemble satisfying all §4.2 hypotheses.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_10880

open Complex Filter Finset Function MeasureTheory Matrix ProbabilityTheory Real Set
open scoped BigOperators ComplexOrder ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal

/-! ### 1. Shared Scalar & `tIdentity` Helpers -/

section Helpers

private lemma exp_one_gt_two : (2 : ℝ) < Real.exp 1 := by
  have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  linarith

private lemma exp_one_lt_four : Real.exp 1 < (4 : ℝ) := by
  have h : (1 / 2 : ℝ) < Real.exp (-1 / 2 : ℝ) := by
    have h0 := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
    linarith
  have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) h
    rw [← Real.exp_neg] at hinv
    norm_num at hinv
    exact hinv
  have hsq : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hsq]
  nlinarith [(Real.exp_pos (1 / 2 : ℝ)).le]

private lemma isHermitian_tIdentity_real {m p : ℕ} [NeZero p] :
    IsHermitian (tIdentity (α := Fin m) (p := p) (R := ℝ)) :=
  isHermitian_iff_bcirc.mpr (by rw [bcirc_tIdentity]; exact Matrix.isHermitian_one)

private lemma isTPSD_tIdentity_real {m p : ℕ} [NeZero p] :
    IsTPSD (tIdentity (α := Fin m) (p := p) (R := ℝ)) :=
  isTPSD_iff_bcirc_posSemidef.mpr (by rw [bcirc_tIdentity]; exact Matrix.PosSemidef.one)

private lemma isHermitian_smul_tIdentity_real {m p : ℕ} [NeZero p] (r : ℝ) :
    IsHermitian (r • (tIdentity (α := Fin m) (p := p) (R := ℝ))) :=
  isHermitian_tIdentity_real.smul_real r

private lemma isTPSD_smul_tIdentity_real {m p : ℕ} [NeZero p] {r : ℝ} (hr : 0 ≤ r) :
    IsTPSD (r • (tIdentity (α := Fin m) (p := p) (R := ℝ))) := by
  rw [isTPSD_iff_bcirc_posSemidef, bcirc_smul, bcirc_tIdentity]
  exact Matrix.PosSemidef.one.smul hr

private lemma tCfc_smul_tIdentity {m p : ℕ} [NeZero p] (f : ℝ → ℝ) (r : ℝ) :
    tCfc f (r • (tIdentity (α := Fin m) (p := p) (R := ℝ))) =
      f r • (tIdentity (α := Fin m) (p := p) (R := ℝ)) := by
  refine bcirc_injective ?_
  rw [bcirc_tCfc f (isHermitian_smul_tIdentity_real r), bcirc_smul, bcirc_tIdentity,
    bcirc_smul, bcirc_tIdentity]
  have h1 : r • (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ) =
      algebraMap ℝ (Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ) r := by
    rw [Algebra.algebraMap_eq_smul_one]
  rw [h1, cfc_algebraMap r f, Algebra.algebraMap_eq_smul_one]

private lemma tExp_smul_tIdentity {m p : ℕ} [NeZero p] (r : ℝ) :
    tExp (r • (tIdentity (α := Fin m) (p := p) (R := ℝ))) =
      Real.exp r • (tIdentity (α := Fin m) (p := p) (R := ℝ)) := by
  rw [tExp_eq_tCfc (isHermitian_smul_tIdentity_real r), tCfc_smul_tIdentity]

private lemma tKyFanNorm_real_smul_tIdentity {m p : ℕ} [NeZero p] (r : ℝ) (k : ℕ) :
    tKyFanNorm k (r • (tIdentity (α := Fin m) (p := p) (R := ℝ))) =
      |r| * (min k (p * m) : ℝ) := by
  simpa only [Real.norm_eq_abs] using
    tKyFanNorm_smul_tIdentity (m := m) (p := p) (𝕜 := ℝ) r k

private lemma iIndepFun_dirac_const {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (a : Ω) (c : ι → β) :
    ProbabilityTheory.iIndepFun (fun (j : ι) (_ : Ω) ↦ c j) (Measure.dirac a) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases h : ∀ j ∈ S, c j ∈ sets j
  · have hinter : (⋂ j ∈ S, (fun _ : Ω ↦ c j) ⁻¹' sets j) = Set.univ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
      exact h
    rw [hinter, measure_univ]
    symm
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hpre : (fun _ : Ω ↦ c j) ⁻¹' sets j = Set.univ := by
      ext ω; simp [h j hj]
    rw [hpre, measure_univ]
  · push Not at h
    rcases h with ⟨j₀, hj₀, hnot⟩
    have hpre0 : (fun _ : Ω ↦ c j₀) ⁻¹' sets j₀ = ∅ := by
      ext ω; simp [hnot]
    have hinter : (⋂ j ∈ S, (fun _ : Ω ↦ c j) ⁻¹' sets j) = ∅ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hall; exact hnot (hall j₀ hj₀)
    rw [hinter, measure_empty]
    symm
    refine Finset.prod_eq_zero hj₀ ?_
    rw [hpre0, measure_empty]

end Helpers

/-! ### 2. Refutation of §2.1 & §3.2 Source Discrepancies -/

section CoreAndMajorizationErrata

/-- Refutes the literal T-product display `fold (bcirc C * unfold C)` (`\label{eq:T prod def}`,
`arXiv:2109.10880v2`, line 215), which omits `unfold D`. -/
theorem refutes_tProd_literal_display :
    ∃ (C D : Tensor3D (Fin 2) (Fin 2) 2 ℝ),
      tProd C D ≠ fold (bcirc C * unfold C) := by
  refine ⟨tIdentity, 0, ?_⟩
  have h1 : tProd (tIdentity (α := Fin 2) (p := 2) (R := ℝ))
      (0 : Tensor3D (Fin 2) (Fin 2) 2 ℝ) = 0 := by
    ext k i j; simp [tProd_apply]
  have h2 : fold (bcirc (tIdentity (α := Fin 2) (p := 2) (R := ℝ)) *
      unfold (tIdentity (α := Fin 2) (p := 2) (R := ℝ))) = tIdentity := by
    rw [bcirc_tIdentity, Matrix.one_mul, fold_unfold]
  intro heq
  rw [h1, h2] at heq
  have h00 : (0 : Tensor3D (Fin 2) (Fin 2) 2 ℝ) 0 0 0 =
      (tIdentity (α := Fin 2) (p := 2) (R := ℝ)) 0 0 0 :=
    congr_fun (congr_fun (congr_fun heq 0) 0) 0
  simp [tIdentity_def] at h00

/-- Refutes the literal forward implications `(1) ⟹ (2)` and `(1) ⟹ (3)` of
`\label{thm:weak int average thm 7}` (`arXiv:2109.10880v2`, lines 898–916) when `MonotoneOn` on
`(0, ∞)` is omitted: `f(x) = x⁻¹` satisfies `ContinuousOn`, nonnegativity, `log`-`exp` convexity,
and `exp` convexity, yet violates both norm inequalities under weak log-majorization. -/
theorem refutes_weak_log_maj_without_monotone :
    ∃ (C : Tensor3D (Fin 2) (Fin 2) 1 ℝ) (D : Unit → Tensor3D (Fin 2) (Fin 2) 1 ℝ)
      (_ : IsTPSD C) (_ : ∀ τ, IsTPSD (D τ)) (f : ℝ → ℝ),
      ContinuousOn f (Set.Ioi 0) ∧ (∀ x > 0, 0 ≤ f x) ∧
      ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u))) ∧
      ConvexOn ℝ Set.univ (fun u ↦ f (Real.exp u)) ∧
      TauCeti.IsLogMajorizedBy (tSingVec C)
        (fun j ↦ expIntegralLog (Measure.dirac ()) fun τ ↦ tSingVec (D τ) j) ∧
      tKyFanNorm 2 (tCfc f C) >
        Real.exp (∫ τ, Real.log (tKyFanNorm 2 (tCfc f (D τ))) ∂Measure.dirac ()) ∧
      tKyFanNorm 2 (tCfc f C) > ∫ τ, tKyFanNorm 2 (tCfc f (D τ)) ∂Measure.dirac () := by
  let C : Tensor3D (Fin 2) (Fin 2) 1 ℝ := tIdentity
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
  let D₀ : Tensor3D (Fin 2) (Fin 2) 1 ℝ := fun _ ↦ Matrix.diagonal d
  let D : Unit → Tensor3D (Fin 2) (Fin 2) 1 ℝ := fun _ ↦ D₀
  let f : ℝ → ℝ := fun x ↦ x⁻¹
  have hC_tpsd : IsTPSD C := isTPSD_tIdentity_real
  have hD₀_herm : IsHermitian D₀ := isHermitian_iff_bcirc.mpr (by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i; fin_cases j; fin_cases a <;> fin_cases b <;> simp [D₀, bcirc_apply, d])
  have hD₀_tpsd : IsTPSD D₀ := by
    rw [isTPSD_iff_bcirc_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hD₀_herm.bcirc_isHermitian, fun x ↦ ?_⟩
    have hx : star x ⬝ᵥ (bcirc D₀ *ᵥ x) = 2 * x (0, 0) ^ 2 + x (0, 1) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_one,
        Fin.sum_univ_two, bcirc_apply, D₀, Matrix.diagonal_apply, d, Fin.isValue]
      norm_num; ring
    rw [hx]
    positivity
  have hD₀_sing : tSingVec D₀ = d := by
    have hd_anti : Antitone d := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢
    have hb_diag : bcirc D₀ = Matrix.diagonal (fun ij : Fin 1 × Fin 2 ↦ d ij.2) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      fin_cases i; fin_cases j; fin_cases a <;> fin_cases b <;>
        simp [D₀, bcirc_apply, d]
    let φ : Fin 2 ≃ Fin 1 × Fin 2 :=
      (Fin.castOrderIso (by simp : 1 * 2 = 2)).symm.toEquiv.trans finProdFinEquiv.symm
    have hφ0 : φ 0 = (0, 0) := by decide
    have hφ1 : φ 1 = (0, 1) := by decide
    have hre : Matrix.reindex φ.symm φ.symm (bcirc D₀) = Matrix.diagonal d := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [hb_diag, hφ0, hφ1, Matrix.reindex_apply, Matrix.submatrix_apply, d]
    ext idx
    rw [tSingVec_of_isTPSD hD₀_tpsd, IsHermitian.tEigVec_def]
    have hM := hD₀_herm.bcirc_isHermitian
    have heq := tHermitianEigenvalues₀Reindex hM φ.symm
      (Fin.cast (Fintype.card_fin (1 * 2)).symm idx)
    have hch : (Matrix.reindex φ.symm φ.symm (bcirc D₀)).charpoly =
        (Matrix.diagonal d).charpoly := by
      rw [hre]
    have heig := (hM.reindex φ.symm).eigenvalues₀_eq_of_charpoly_eq
      (tDiagonalOfRealIsHermitian d) hch
    have hdiag := tHermitianEigenvalues₀DiagonalOfAntitone (𝕜 := ℝ) hd_anti
      (Fin.cast (Fintype.card_fin 2).symm idx)
    have h1 : hM.eigenvalues₀ (Fin.cast (by simp) idx) =
        (hM.reindex φ.symm).eigenvalues₀ (Fin.cast (Fintype.card_fin (1 * 2)).symm idx) := by
      rw [heq]; congr 1
    dsimp only
    rw [h1, congr_fun heig _]
    simpa using hdiag
  have hexp_eval : ∀ j : Fin (1 * 2),
      expIntegralLog (Measure.dirac ()) (fun τ ↦ tSingVec (D τ) j) = d j := fun j ↦ by
    have hpos : 0 < d j := by fin_cases j <;> simp [d]
    rw [expIntegralLog_def]
    split_ifs with h
    · simp [D, hD₀_sing, Real.exp_log hpos]
    · exact absurd ⟨Eventually.of_forall (fun _ ↦ by
        simpa [D, hD₀_sing] using hpos), MeasureTheory.Integrable.of_finite⟩ h
  have hlog_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u))) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [f, Real.log_inv, Real.log_exp, smul_eq_mul]
    exact le_of_eq (by ring)
  have hexp_conv : ConvexOn ℝ Set.univ (fun u ↦ f (Real.exp u)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul]
    rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_neg,
      show -(a * x + b * y) = a * -x + b * -y by ring]
    simpa [smul_eq_mul] using
      convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
  have hwmaj : TauCeti.IsLogMajorizedBy (tSingVec C)
      (fun j ↦ expIntegralLog (Measure.dirac ()) fun τ ↦ tSingVec (D τ) j) := by
    refine TauCeti.isLogMajorizedBy_iff.mpr ⟨tSingVec_antitone C, ?_, tSingVec_nonneg C, ?_,
      fun k ↦ ?_⟩
    · intro i j hij
      dsimp only
      rw [hexp_eval i, hexp_eval j]
      fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢
    · intro j
      dsimp only
      rw [Pi.zero_apply, hexp_eval j]
      fin_cases j <;> simp [d]
    · have hC_sing : tSingVec C = fun _ ↦ 1 := tSingVec_tIdentity
      simp_rw [hC_sing, hexp_eval]
      have h1 : ∀ j : Fin (1 * 2), (1 : ℝ) ≤ d j := fun j ↦ by
        fin_cases j <;> simp [d]
      exact Finset.prod_le_prod₀ (fun j _ ↦ zero_le_one) fun j _ ↦ h1 j
  have hC_eval : tKyFanNorm 2 (tCfc f C) = 2 := by
    have heq : tCfc f C = (1 : ℝ) • (tIdentity (α := Fin 2) (p := 1) (R := ℝ)) := by
      have hC1 : C = (1 : ℝ) • (tIdentity (α := Fin 2) (p := 1) (R := ℝ)) :=
        (one_smul ℝ _).symm
      rw [hC1, tCfc_smul_tIdentity]
      simp [f]
    rw [heq, tKyFanNorm_real_smul_tIdentity 1 2]
    norm_num
  have hD₀_eval : tKyFanNorm 2 (tCfc f D₀) = 3 / 2 := by
    rw [tKyFanNorm_def, tUINorm_tCfc_of_isTPSD (isSymmetricGauge_kyFanGaugeSeminorm (1 * 2) 2)
      f hD₀_tpsd, kyFanGaugeSeminorm_apply]
    have hfilt : (Finset.univ.filter fun j : Fin (1 * 2) ↦ j.val < 2) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Nat.lt_of_lt_of_eq j.isLt (one_mul 2)
    rw [hfilt, TauCeti.sum_decSort, hD₀_sing, Fin.sum_univ_two]
    simp [f, d]; norm_num
  refine ⟨C, D, hC_tpsd, fun _ ↦ hD₀_tpsd, f, continuousOn_inv₀.mono fun x hx ↦
    (Set.mem_Ioi.mp hx).ne', fun x hx ↦ inv_nonneg.mpr hx.le, hlog_conv, hexp_conv, hwmaj,
    ?_, ?_⟩
  · rw [integral_dirac, Real.exp_log (by rw [hD₀_eval]; norm_num), hC_eval, hD₀_eval]
    norm_num
  · rw [integral_dirac, hC_eval, hD₀_eval]
    norm_num

end CoreAndMajorizationErrata

/-! ### 3. Refutation of §4.1 Ky Fan `k`-Norm Polynomial Tail Bound Discrepancies -/

section KyFanProbErrata

/-- Refutes the proof equality `Pr(‖g(S)‖_{(k)} ≥ θ) = Pr(‖exp(t g(S))‖_{(k)} ≥ exp(θ t))`
(`arXiv:2109.10880v2`,
line 1751) for `k = 2`, `g(x) = x`, `S = tIdentity`, `t = 1`, `θ = 2`. -/
theorem refutes_eq2_kyFan_equality_of_pos :
    let P : Measure Unit := Measure.dirac ()
    let S : Unit → Tensor3D (Fin 2) (Fin 2) 1 ℝ := fun _ ↦ tIdentity
    (P.real {ω | (2 : ℝ) ≤ tKyFanNorm 2 (S ω)} ≠
      P.real {ω | Real.exp ((2 : ℝ) * 1) ≤ tKyFanNorm 2 (tExp ((1 : ℝ) • S ω))}) ∧
      P.real {ω | (2 : ℝ) ≤ tKyFanNorm 2 (S ω)} >
        P.real {ω | Real.exp ((2 : ℝ) * 1) ≤ tKyFanNorm 2 (tExp ((1 : ℝ) • S ω))} := by
  intro P S
  have h1 : tKyFanNorm 2 (tIdentity (α := Fin 2) (p := 1) (R := ℝ)) = 2 := by
    rw [tKyFanNorm_tIdentity]; norm_num
  have h2 : tKyFanNorm 2 (tExp ((1 : ℝ) • (tIdentity (α := Fin 2) (p := 1) (R := ℝ)))) =
      2 * Real.exp 1 := by
    rw [tExp_smul_tIdentity, tKyFanNorm_real_smul_tIdentity, abs_of_pos (Real.exp_pos 1)]
    norm_num [mul_comm]
  have hlt : 2 * Real.exp 1 < Real.exp ((2 : ℝ) * 1) := by
    rw [mul_one, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have hgt2 : (1 + 1 : ℝ) < Real.exp 1 := by linarith [exp_one_gt_two]
    exact mul_lt_mul_of_pos_right hgt2 (Real.exp_pos 1)
  have hlhs : P.real {ω | (2 : ℝ) ≤ tKyFanNorm 2 (S ω)} = 1 := by
    have hset : {ω : Unit | (2 : ℝ) ≤ tKyFanNorm 2 (S ω)} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, S]; exact h1.ge
    rw [hset, probReal_univ]
  have hrhs : P.real {ω | Real.exp ((2 : ℝ) * 1) ≤ tKyFanNorm 2 (tExp ((1 : ℝ) • S ω))} = 0 := by
    have hset : {ω : Unit | Real.exp ((2 : ℝ) * 1) ≤ tKyFanNorm 2 (tExp ((1 : ℝ) • S ω))} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, S, h2]
      exact hlt
    rw [hset, measureReal_empty]
  rw [hlhs, hrhs]
  exact ⟨one_ne_zero, zero_lt_one⟩

/-- Refutes the Markov bound `Pr(‖g(S)‖_{(k)} ≥ θ) ≤ exp(-θ t / min k (pm)) E‖exp(t g(S))‖_{(k)}`
when `g(S)` is Hermitian (`IsSymmetric`) but fails `IsTPSD` (`-tIdentity`, `m = 1, p = 1, k = 1`).
-/
theorem refutes_nonTPSD_kyFan_markov_step :
    let P : Measure Unit := Measure.dirac ()
    let S : Unit → Tensor3D (Fin 1) (Fin 1) 1 ℝ := fun _ ↦ -tIdentity
    (∀ ω, IsHermitian (S ω)) ∧
      P.real {ω | (1 : ℝ) ≤ tKyFanNorm 1 (S ω)} >
        Real.exp (-1 * 1 / (min 1 (1 * 1) : ℝ)) *
          ∫ ω, tKyFanNorm 1 (tExp ((1 : ℝ) • S ω)) ∂P := by
  dsimp only
  have hS_eq : -(tIdentity (α := Fin 1) (p := 1) (R := ℝ)) = (-1 : ℝ) • tIdentity := by
    rw [neg_one_smul]
  have hnormS : tKyFanNorm 1 (-(tIdentity (α := Fin 1) (p := 1) (R := ℝ))) = 1 := by
    rw [hS_eq, tKyFanNorm_real_smul_tIdentity]; norm_num
  have hnormExp : tKyFanNorm 1 (tExp ((1 : ℝ) • -(tIdentity (α := Fin 1) (p := 1) (R := ℝ)))) =
      Real.exp (-1) := by
    rw [hS_eq, one_smul, tExp_smul_tIdentity, tKyFanNorm_real_smul_tIdentity,
      abs_of_pos (Real.exp_pos (-1))]
    norm_num
  refine ⟨fun _ ↦ hS_eq ▸ isHermitian_smul_tIdentity_real (-1), ?_⟩
  have hset : {ω : Unit | (1 : ℝ) ≤ tKyFanNorm 1 (-(tIdentity (α := Fin 1) (p := 1) (R := ℝ)))} =
      Set.univ := by ext; simp [hnormS]
  rw [hset, probReal_univ, integral_dirac, hnormExp]
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hmin1 : (min 1 (1 * 1) : ℝ) = 1 := by norm_num
  rw [hmin1]
  nlinarith [Real.exp_pos (-1 : ℝ)]

/-- Refutes the literal statement of `\label{thm:Ky Fan norm prob bound for fun of tensors sum}`
(`arXiv:2109.10880v2`, lines 1737–1742) with `exp(-θ t)` instead of `exp(-θ t / min k (p * m))`
even under all theorem hypotheses (`iIndepFun`, `IsHermitian`, `Measurable`, `IsTPSD`, `hcond`). -/
theorem refutes_thm_kyFan_prob_bound_literal :
    ∃ (m p N n k : ℕ) (_ : NeZero m) (_ : NeZero p) (_ : NeZero N)
      (P : Measure Unit) (_ : IsProbabilityMeasure P)
      (X : Fin N → Unit → Tensor3D (Fin m) (Fin m) p ℝ)
      (a₀ : ℝ) (a : Fin n → ℝ) (s t θ : ℝ) (q : Fin N → ℝ),
      ProbabilityTheory.iIndepFun X P ∧
      (∀ j ω, IsHermitian (X j ω)) ∧ (∀ j, Measurable (X j)) ∧
      0 ≤ a₀ ∧ (∀ l, 0 ≤ a l) ∧ 1 ≤ s ∧ 0 < t ∧ (∀ j, 0 < q j) ∧
      (∑ j : Fin N, (q j)⁻¹ = 1) ∧ 1 ≤ k ∧
      IsTPSD (tCfc (fun x ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (∑ j : Fin N, X j ())) ∧
      tLe (tExp (t • tCfc (fun x ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
          (∑ j : Fin N, X j ())))
        (tCfc (fun x ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
          (tExp (t • ∑ j : Fin N, X j ()))) ∧
      P.real {ω | θ ≤ tKyFanNorm k (tCfc
          (fun x ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω))} >
        (n + 1 : ℝ) ^ (s - 1) * Real.exp (-θ * t) * ((k : ℝ) * a₀ ^ s +
          ∑ l : Fin n, ∑ j : Fin N,
            a l ^ ((l.1 + 1 : ℝ) * s) *
              (∫ ω, tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω)) ∂P) / q j) := by
  let P : Measure Unit := Measure.dirac ()
  let X : Fin 2 → Unit → Tensor3D (Fin 2) (Fin 2) 1 ℝ :=
    fun _ _ ↦ (1 / 2 : ℝ) • (tIdentity (α := Fin 2) (p := 1) (R := ℝ))
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let q : Fin 2 → ℝ := fun _ ↦ 2
  have hsum : ∑ j : Fin 2, X j () = (tIdentity (α := Fin 2) (p := 1) (R := ℝ)) := by
    rw [Fin.sum_univ_two]; dsimp only [X]; rw [← add_smul]; norm_num
  have hId_g : ∀ {Y : Tensor3D (Fin 2) (Fin 2) 1 ℝ}, IsHermitian Y →
      tCfc (fun x ↦ (0 + ∑ l : Fin 1, a l * x ^ (l.1 + 1)) ^ (1 : ℝ)) Y = Y := fun hY ↦ by
    simpa [a] using tCfc_poly_id_eq hY
  have hsum_herm : IsHermitian (∑ j : Fin 2, X j ()) := hsum ▸ isHermitian_tIdentity_real
  have hTPSD : IsTPSD (tCfc (fun x ↦ (0 + ∑ l : Fin 1, a l * x ^ (l.1 + 1)) ^ (1 : ℝ))
      (∑ j : Fin 2, X j ())) := by
    rw [hId_g hsum_herm, hsum]
    exact isTPSD_tIdentity_real
  have hcond : tLe (tExp ((1 : ℝ) • tCfc (fun x ↦
        (0 + ∑ l : Fin 1, a l * x ^ (l.1 + 1)) ^ (1 : ℝ)) (∑ j : Fin 2, X j ())))
      (tCfc (fun x ↦ (0 + ∑ l : Fin 1, a l * x ^ (l.1 + 1)) ^ (1 : ℝ))
        (tExp ((1 : ℝ) • ∑ j : Fin 2, X j ()))) := by
    rw [hId_g hsum_herm, hId_g (isHermitian_tExp (hsum_herm.smul_real 1)),
      tLe_def, sub_self, isTPSD_iff_bcirc_posSemidef, bcirc_zero]
    exact Matrix.PosSemidef.zero
  have hlhs : P.real {ω : Unit | (2 : ℝ) ≤ tKyFanNorm 2 (tCfc
      (fun x ↦ (0 + ∑ l : Fin 1, a l * x ^ (l.1 + 1)) ^ (1 : ℝ)) (∑ j : Fin 2, X j ω))} = 1 := by
    have h2 : tKyFanNorm 2 (tCfc (fun x ↦ (0 + ∑ l : Fin 1, a l * x ^ (l.1 + 1)) ^ (1 : ℝ))
        (∑ j : Fin 2, X j ())) = 2 := by
      rw [hId_g hsum_herm, hsum, tKyFanNorm_tIdentity]; norm_num
    have hset : {ω : Unit | (2 : ℝ) ≤ tKyFanNorm 2 (tCfc
        (fun x ↦ (0 + ∑ l : Fin 1, a l * x ^ (l.1 + 1)) ^ (1 : ℝ)) (∑ j : Fin 2, X j ω))} =
        Set.univ := by
      ext; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact h2.ge
    rw [hset, probReal_univ]
  have hrhs : ((1 : ℕ) + 1 : ℝ) ^ ((1 : ℝ) - 1) * Real.exp (-(2 : ℝ) * 1) *
      (((2 : ℕ) : ℝ) * (0 : ℝ) ^ (1 : ℝ) + ∑ l : Fin 1, ∑ j : Fin 2,
        a l ^ ((l.1 + 1 : ℝ) * 1) *
          (∫ ω, tKyFanNorm 2 (tExp ((q j * (l.1 + 1 : ℝ) * 1 * 1) • X j ω)) ∂P) / q j) =
      2 * Real.exp (-1) := by
    have hexp_norm : ∀ j : Fin 2,
        tKyFanNorm 2 (tExp ((2 : ℝ) • X j ())) = 2 * Real.exp 1 := by
      intro j
      have harg : (2 : ℝ) • X j () =
          (1 : ℝ) • (tIdentity (α := Fin 2) (p := 1) (R := ℝ)) := by
        dsimp only [X]; rw [smul_smul]; norm_num
      rw [harg, tExp_smul_tIdentity, tKyFanNorm_real_smul_tIdentity,
        abs_of_pos (Real.exp_pos 1)]
      norm_num [mul_comm]
    dsimp only [P]
    rw [Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [Nat.cast_one, Nat.cast_ofNat, sub_self, Real.rpow_zero, one_mul, Real.rpow_one,
      mul_zero, zero_add, Fin.val_zero, Nat.cast_zero, a, q]
    norm_num
    simp only [hexp_norm]
    rw [show (2 * Real.exp 1 / 2 + 2 * Real.exp 1 / 2) = 2 * Real.exp 1 by ring,
      show Real.exp (-2) * (2 * Real.exp 1) = 2 * (Real.exp (-2) * Real.exp 1) by ring,
      ← Real.exp_add]
    norm_num
  refine ⟨2, 1, 2, 1, 2, inferInstance, inferInstance, inferInstance, P, inferInstance, X, 0, a,
    1, 1, 2, q, iIndepFun_dirac_const () _, fun _ _ ↦ isHermitian_smul_tIdentity_real _,
    fun _ ↦ measurable_const, le_rfl, fun _ ↦ zero_le_one, le_rfl, zero_lt_one,
    fun _ ↦ zero_lt_two, by simp [q], by decide, hTPSD, hcond, ?_⟩
  rw [hlhs, hrhs]
  have hgt : 2 * Real.exp (-1) < 1 := by
    have hmul := mul_lt_mul_of_pos_right exp_one_gt_two (Real.exp_pos (-1 : ℝ))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  exact hgt

/-- Refutes the `a_l^{l s}` coefficient exponent in `\label{thm:Ky Fan norm prob bound for fun
of tensors sum}` and `\label{thm:Generalized Tensor Bernstein Bound}` (`arXiv:2109.10880v2`,
lines 167, 1739, 1764, 1771, 2042) even with `k = 1` (`min k (p * m) = 1`) and `m = p = N = 2`.
-/
theorem refutes_poly_bound_a_pow_ls :
    ∃ (m p N n k : ℕ) (_ : NeZero m) (_ : NeZero p) (_ : NeZero N)
      (P : Measure Unit) (_ : IsProbabilityMeasure P)
      (X : Fin N → Unit → Tensor3D (Fin m) (Fin m) p ℝ)
      (a₀ : ℝ) (a : Fin n → ℝ) (s t θ : ℝ) (q : Fin N → ℝ),
      ProbabilityTheory.iIndepFun X P ∧
      (∀ j ω, IsHermitian (X j ω)) ∧ (∀ j, Measurable (X j)) ∧
      0 ≤ a₀ ∧ (∀ l, 0 ≤ a l) ∧ 1 ≤ s ∧ 0 < t ∧ (∀ j, 0 < q j) ∧
      (∑ j : Fin N, (q j)⁻¹ = 1) ∧ 1 ≤ k ∧
      IsTPSD (tCfc (fun x ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (∑ j : Fin N, X j ())) ∧
      tLe (tExp (t • tCfc (fun x ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
          (∑ j : Fin N, X j ())))
        (tCfc (fun x ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
          (tExp (t • ∑ j : Fin N, X j ()))) ∧
      P.real {ω | θ ≤ tKyFanNorm k (tCfc
          (fun x ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω))} >
        (n + 1 : ℝ) ^ (s - 1) * Real.exp (-θ * t / (min k (p * m) : ℝ)) * ((k : ℝ) * a₀ ^ s +
          ∑ l : Fin n, ∑ j : Fin N,
            a l ^ ((l.1 + 1 : ℝ) * s) *
              (∫ ω, tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω)) ∂P) / q j) := by
  let P : Measure Unit := Measure.dirac ()
  let X : Fin 2 → Unit → Tensor3D (Fin 2) (Fin 2) 2 ℝ :=
    fun _ _ ↦ tIdentity (α := Fin 2) (p := 2) (R := ℝ)
  let a : Fin 2 → ℝ := fun l ↦ if l = 0 then 0 else 1 / 2
  let q : Fin 2 → ℝ := fun _ ↦ 2
  let gPoly : ℝ → ℝ := fun x ↦ (0 + ∑ l : Fin 2, a l * x ^ (l.1 + 1)) ^ (1 : ℝ)
  have hg_eval : ∀ x : ℝ, gPoly x = (1 / 2 : ℝ) * x ^ 2 := fun x ↦ by
    simp [gPoly, Fin.sum_univ_two, a, Real.rpow_one]
  have hsum : ∑ j : Fin 2, X j () = (2 : ℝ) • (tIdentity (α := Fin 2) (p := 2) (R := ℝ)) := by
    rw [Fin.sum_univ_two]; dsimp only [X]; rw [two_smul]
  have hg_sum : tCfc gPoly (∑ j : Fin 2, X j ()) =
      (2 : ℝ) • (tIdentity (α := Fin 2) (p := 2) (R := ℝ)) := by
    rw [hsum, tCfc_smul_tIdentity, hg_eval]
    norm_num
  have hTPSD : IsTPSD (tCfc gPoly (∑ j : Fin 2, X j ())) := by
    rw [hg_sum]
    exact isTPSD_smul_tIdentity_real zero_le_two
  have hcond : tLe (tExp ((1 / 2 : ℝ) • tCfc gPoly (∑ j : Fin 2, X j ())))
      (tCfc gPoly (tExp ((1 / 2 : ℝ) • ∑ j : Fin 2, X j ()))) := by
    rw [hg_sum, hsum, smul_smul]
    norm_num only
    rw [tExp_smul_tIdentity, tCfc_smul_tIdentity, hg_eval]
    have hdiff : ((1 / 2 : ℝ) * Real.exp 1 ^ 2 - Real.exp 1) ≥ 0 := by
      have h2 := mul_lt_mul_of_pos_right exp_one_gt_two (Real.exp_pos 1)
      linarith
    rw [tLe_def, ← sub_smul]
    exact isTPSD_smul_tIdentity_real hdiff
  have hlhs : P.real {ω : Unit | (2 : ℝ) ≤ tKyFanNorm 1 (tCfc gPoly (∑ j : Fin 2, X j ω))} = 1 := by
    have hval : tKyFanNorm 1 (tCfc gPoly (∑ j : Fin 2, X j ())) = 2 := by
      rw [hg_sum, tKyFanNorm_real_smul_tIdentity]; norm_num
    have hset : {ω : Unit | (2 : ℝ) ≤ tKyFanNorm 1 (tCfc gPoly (∑ j : Fin 2, X j ω))} =
        Set.univ := by
      ext; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact hval.ge
    rw [hset, probReal_univ]
  have hrhs : ((2 : ℕ) + 1 : ℝ) ^ ((1 : ℝ) - 1) *
      Real.exp (-(2 : ℝ) * (1 / 2) / min ((1 : ℕ) : ℝ) (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))) *
      (((1 : ℕ) : ℝ) * (0 : ℝ) ^ (1 : ℝ) + ∑ l : Fin 2, ∑ j : Fin 2,
        a l ^ ((l.1 + 1 : ℝ) * 1) *
          (∫ ω, tKyFanNorm 1 (tExp ((q j * (l.1 + 1 : ℝ) * 1 * (1 / 2)) • X j ω)) ∂P) / q j) =
      (1 / 4 : ℝ) * Real.exp 1 := by
    have hexp1 : ∀ j : Fin 2,
        tKyFanNorm 1 (tExp ((2 : ℝ) • X j ())) = Real.exp 2 := by
      intro j
      have harg : (2 : ℝ) • X j () =
          (2 : ℝ) • (tIdentity (α := Fin 2) (p := 2) (R := ℝ)) := rfl
      rw [harg, tExp_smul_tIdentity, tKyFanNorm_real_smul_tIdentity,
        abs_of_pos (Real.exp_pos 2)]
      norm_num
    have hmin1 : min ((1 : ℕ) : ℝ) (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 1 := by norm_num
    have hl0 : (∑ j : Fin 2, a 0 ^ (((0 : Fin 2).1 + 1 : ℝ) * 1) *
        (∫ ω, tKyFanNorm 1 (tExp ((q j * ((0 : Fin 2).1 + 1 : ℝ) * 1 * (1 / 2)) • X j ω)) ∂P) /
          q j) = 0 := by
      simp [a]
    have hl1 : (∑ j : Fin 2, a 1 ^ (((1 : Fin 2).1 + 1 : ℝ) * 1) *
        (∫ ω, tKyFanNorm 1 (tExp ((q j * ((1 : Fin 2).1 + 1 : ℝ) * 1 * (1 / 2)) • X j ω)) ∂P) /
          q j) = (1 / 4 : ℝ) * Real.exp 2 := by
      dsimp only [P]
      rw [Fin.sum_univ_two]
      simp only [Fin.val_one, Nat.cast_one, mul_one, a, q, Fin.isValue]
      norm_num
      simp only [hexp1]
      ring
    rw [Fin.sum_univ_two, hl0, hl1, hmin1]
    simp only [Nat.cast_ofNat, Nat.cast_one, sub_self, Real.rpow_zero, one_mul, Real.rpow_one,
      mul_zero, zero_add, div_one]
    rw [show -(2 : ℝ) * (1 / 2) = -1 by norm_num]
    rw [show Real.exp (-1) * ((1 / 4 : ℝ) * Real.exp 2) =
        (1 / 4 : ℝ) * (Real.exp (-1) * Real.exp 2) by ring, ← Real.exp_add]
    norm_num
  refine ⟨2, 2, 2, 2, 1, inferInstance, inferInstance, inferInstance, P, inferInstance, X, 0, a,
    1, 1 / 2, 2, q, iIndepFun_dirac_const () _, fun _ _ ↦ isHermitian_tIdentity_real,
    fun _ ↦ measurable_const, le_rfl, fun l ↦ by fin_cases l <;> simp [a], le_rfl,
    by norm_num, fun _ ↦ zero_lt_two, by simp [q], le_rfl, hTPSD, hcond, ?_⟩
  rw [hlhs, hrhs]
  linarith [exp_one_lt_four]

end KyFanProbErrata

/-! ### 4. Refutation of §4.2 & §4.3 GUE and Subexponential Discrepancies -/

section GueAndSubexpErrata

/-- Refutes convergence/integrability of the literal `Ψ` integrand in
`\label{lma:exp of largest T eigen tensor exponential}` (`arXiv:2109.10880v2`, line 1817), which
prints `+ c₂ m (y - 2)^{3/2}` inside the exponential instead of `- c₂ m (y - 2)^{3/2}`. -/
theorem not_integrableOn_literal_psi_integrand {m : ℕ} (hm : 1 ≤ m) (γ : ℝ)
    {c₂ : ℝ} (hc₂ : 0 < c₂) :
    ¬ IntegrableOn (fun y : ℝ ↦ (y - 2) ^ ((1 : ℝ) / 2) *
      Real.exp (γ * y + c₂ * (m : ℝ) * (y - 2) ^ ((3 : ℝ) / 2))) (Set.Ioi (2 : ℝ)) := by
  intro hint
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcm_pos : 0 < c₂ * (m : ℝ) := mul_pos hc₂ hm_pos
  set y₀ : ℝ := max 3 (2 + ((3 * |γ|) / (c₂ * (m : ℝ)) + 1) ^ 2)
  have h3_le_y0 : (3 : ℝ) ≤ y₀ := le_max_left _ _
  have hy0_gt2 : (2 : ℝ) ≤ y₀ := by linarith
  have hint_sub : IntegrableOn (fun y : ℝ ↦ (y - 2) ^ ((1 : ℝ) / 2) *
      Real.exp (γ * y + c₂ * (m : ℝ) * (y - 2) ^ ((3 : ℝ) / 2))) (Set.Ioi y₀) :=
    hint.mono_set (Set.Ioi_subset_Ioi hy0_gt2)
  have hge1 : ∀ y ∈ Set.Ioi y₀, (1 : ℝ) ≤ (y - 2) ^ ((1 : ℝ) / 2) *
      Real.exp (γ * y + c₂ * (m : ℝ) * (y - 2) ^ ((3 : ℝ) / 2)) := fun y hy ↦ by
    have hy_gt : y₀ < y := Set.mem_Ioi.mp hy
    have hy3 : 3 ≤ y := le_trans (le_max_left _ _) hy_gt.le
    have hy2_ge1 : 1 ≤ y - 2 := by linarith
    have hy2_pos : 0 < y - 2 := by linarith
    have hrpow1 : 1 ≤ (y - 2) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow hy2_ge1 (by norm_num)
    have hK : (3 * |γ|) / (c₂ * (m : ℝ)) + 1 ≤ Real.sqrt (y - 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hmax := le_trans (le_max_right (3 : ℝ) _) hy_gt.le
      linarith
    have hrpow3 : (y - 2) ^ ((3 : ℝ) / 2) = (y - 2) * Real.sqrt (y - 2) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hy2_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hlin : (3 * |γ| + c₂ * (m : ℝ)) * (y - 2) ≤
        c₂ * (m : ℝ) * (y - 2) ^ ((3 : ℝ) / 2) := by
      have hK' : 3 * |γ| + c₂ * (m : ℝ) = c₂ * (m : ℝ) * ((3 * |γ|) / (c₂ * (m : ℝ)) + 1) := by
        field_simp [hcm_pos.ne']
      rw [hK', hrpow3, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hK hy2_pos.le).trans_eq (mul_comm _ _)) hcm_pos.le
    have hy_nn : 0 ≤ y := by linarith
    have hgam : -(|γ| * y) ≤ γ * y := by
      have := neg_abs_le γ
      nlinarith
    have hy_le : |γ| * y ≤ 3 * |γ| * (y - 2) := by
      have h3y : y ≤ 3 * (y - 2) := by linarith
      calc |γ| * y ≤ |γ| * (3 * (y - 2)) := mul_le_mul_of_nonneg_left h3y (abs_nonneg γ)
        _ = 3 * |γ| * (y - 2) := by ring
    have hcm_nn : 0 ≤ c₂ * (m : ℝ) * (y - 2) := mul_nonneg hcm_pos.le hy2_pos.le
    have hexp_nn : 0 ≤ γ * y + c₂ * (m : ℝ) * (y - 2) ^ ((3 : ℝ) / 2) := by
      linarith
    exact one_le_mul_of_one_le_of_one_le hrpow1 (Real.one_le_exp hexp_nn)
  have hlt_top : ∫⁻ _ in Set.Ioi y₀, (1 : ENNReal) < ⊤ := by
    calc ∫⁻ _ in Set.Ioi y₀, (1 : ENNReal)
        ≤ ∫⁻ y in Set.Ioi y₀, ‖(y - 2) ^ ((1 : ℝ) / 2) *
            Real.exp (γ * y + c₂ * (m : ℝ) * (y - 2) ^ ((3 : ℝ) / 2))‖ₑ := by
          refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun y hy ↦ ?_)
          have h1 := hge1 y hy
          rw [Real.eNorm_of_nonneg (zero_le_one.trans h1)]
          exact ENNReal.one_le_ofReal.mpr h1
      _ < ⊤ := hint_sub.2
  rw [setLIntegral_const, Real.volume_Ioi, one_mul] at hlt_top
  exact lt_irrefl ⊤ hlt_top

/-- Demonstrates that `psiTail` evaluates to strictly negative values at negative arguments
(`psiTail 1 1 (-10) gueTailC1 gueTailC2 < 0`), refuting `\label{eq2:thm:Generalized Tensor
Bernstein Bound}` (`arXiv:2109.10880v2`, line 1869) with `Ψ(m, -m t, c₁, c₂)`. -/
theorem psiTail_neg_lt_zero :
    psiTail 1 1 (-10) gueTailC1 gueTailC2 < 0 := by
  have hmp := measurePreserving_add_right (volume : Measure ℝ) 2
  have hemb := measurableEmbedding_addRight (2 : ℝ)
  have hpre : (fun s : ℝ ↦ s + 2) ⁻¹' Set.Ioi 2 = Set.Ioi 0 := by ext s; simp
  let F : ℝ → ℝ := fun y ↦ (-10 : ℝ) * (1 : ℕ) * gueTailC1 *
    Real.exp ((-10 : ℝ) * y - gueTailC2 * (1 : ℕ) * (y - 2) ^ ((3 : ℝ) / 2))
  have hshift : ∫ y in Set.Ioi (2 : ℝ), F y = ∫ s in Set.Ioi (0 : ℝ), F (s + 2) := by
    have h := hmp.setIntegral_preimage_emb hemb F (Set.Ioi 2)
    rw [hpre] at h
    exact h.symm
  let G : ℝ → ℝ := fun s ↦ 10 * gueTailC1 * Real.exp (-20 - 10 * s - gueTailC2 * s ^ ((3 : ℝ) / 2))
  have hFG : ∀ s : ℝ, F (s + 2) = -G s := fun s ↦ by
    simp only [F, G, Nat.cast_one, mul_one, add_sub_cancel_right]
    ring_nf
  have hG_int : IntegrableOn G (Set.Ioi (0 : ℝ)) := by
    have hF_int : IntegrableOn F (Set.Ioi (2 : ℝ)) :=
      integrableOn_psiTail_integrand 1 1 le_rfl (-10) gueTailC1 gueTailC2 gueTailC2_pos
    have hF_shift : IntegrableOn (fun s ↦ F (s + 2)) (Set.Ioi (0 : ℝ)) := by
      have h := (hmp.integrableOn_comp_preimage hemb (f := F) (s := Set.Ioi 2)).mpr hF_int
      rwa [hpre] at h
    have hG_eq : G = -fun s ↦ F (s + 2) := funext fun s ↦ by
      dsimp [Pi.neg_apply]; rw [hFG s, neg_neg]
    exact hG_eq ▸ hF_shift.neg
  have hG_nn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ G s := fun s _ ↦
    mul_nonneg (mul_nonneg (by norm_num) gueTailC1_pos.le) (Real.exp_pos _).le
  have hsub_int : Set.Ioc (0 : ℝ) (1 / 10) ⊆ Set.Ioi (0 : ℝ) := fun s hs ↦ hs.1
  have hlow : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 10),
      10 * Real.exp (-20) * Real.exp (1 / 6) ≤ G s := fun s hs ↦ by
    have hs0 : 0 < s := hs.1
    have hs1 : s ≤ 1 / 10 := hs.2
    have hs_pow : s ^ ((3 : ℝ) / 2) ≤ 1 / 8 := by
      have h4 : s ≤ (1 / 4 : ℝ) := by linarith
      calc s ^ ((3 : ℝ) / 2)
          ≤ (1 / 4 : ℝ) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow hs0.le h4 (by norm_num)
        _ = (1 / 4 : ℝ) * Real.sqrt (1 / 4 : ℝ) := by
            rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
              Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 4), Real.rpow_one, Real.sqrt_eq_rpow]
        _ = 1 / 8 := by
            rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            norm_num
    have hexp_lb : -20 + 1 / 6 ≤ 4 / 3 + (-20 - 10 * s - gueTailC2 * s ^ ((3 : ℝ) / 2)) := by
      rw [gueTailC2_def]; linarith
    dsimp only [G]
    rw [gueTailC1_def]
    calc 10 * Real.exp (-20) * Real.exp (1 / 6)
        = 10 * Real.exp (-20 + 1 / 6) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ 10 * Real.exp (4 / 3 + (-20 - 10 * s - gueTailC2 * s ^ ((3 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_lb) (by norm_num)
      _ = 10 * Real.exp (4 / 3) * Real.exp (-20 - 10 * s - gueTailC2 * s ^ ((3 : ℝ) / 2)) := by
          rw [Real.exp_add, mul_assoc]
  have hmono : ∫ s in Set.Ioc (0 : ℝ) (1 / 10), (10 * Real.exp (-20) * Real.exp (1 / 6) : ℝ) ≤
      ∫ s in Set.Ioi (0 : ℝ), G s := by
    have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hG_int.mono_set hsub_int) measurableSet_Ioc hlow
    have h2 := setIntegral_mono_set hG_int (Eventually.of_forall fun s ↦
      mul_nonneg (mul_nonneg (by norm_num) gueTailC1_pos.le) (Real.exp_pos _).le)
      (Eventually.of_forall hsub_int)
    exact h1.trans h2
  have hconst_eval :
      ∫ _ in Set.Ioc (0 : ℝ) (1 / 10), (10 * Real.exp (-20) * Real.exp (1 / 6) : ℝ) =
        Real.exp (-20) * Real.exp (1 / 6) := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    norm_num; ring
  have hgt_exp20 : Real.exp (-20) < ∫ s in Set.Ioi (0 : ℝ), G s := by
    have h16 : (1 : ℝ) < Real.exp (1 / 6 : ℝ) := by
      have h := Real.add_one_lt_exp (by norm_num : (1 / 6 : ℝ) ≠ 0)
      linarith
    have hmul := mul_lt_mul_of_pos_left h16 (Real.exp_pos (-20 : ℝ))
    rw [mul_one, ← hconst_eval] at hmul
    exact hmul.trans_le hmono
  rw [psiTail_def, hshift]
  have hneg_eq : ∫ s in Set.Ioi (0 : ℝ), F (s + 2) = -∫ s in Set.Ioi (0 : ℝ), G s := by
    simp_rw [hFG]; exact integral_neg G
  rw [hneg_eq, show (2 : ℝ) * (-10) = -20 by norm_num]
  linarith

/-- Corollary: the literal `θ₂ < 0` bound with `psiTail p m (-m * t)` in
`\label{eq2:thm:Generalized Tensor Bernstein Bound}` (`arXiv:2109.10880v2`, line 1869) is strictly
negative for `(m, p, θ₂, t) = (1, 1, -1, 10)`, so it cannot bound any probability `≥ 0`. -/
theorem refutes_gue_eigMin_negative_scale :
    ∃ (θ₂ t : ℝ), θ₂ < 0 ∧ 0 < t ∧
      (Real.exp (θ₂ * t) / (1 : ℝ)) * psiTail 1 1 (-(1 : ℕ) * t) gueTailC1 gueTailC2 < 0 := by
  refine ⟨-1, 10, by norm_num, by norm_num, ?_⟩
  rw [div_one, show -(1 : ℕ) * (10 : ℝ) = -10 by norm_num]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) psiTail_neg_lt_zero

/-- Refutes the proof step `Pr(λ_max(∑ X_j) ≥ θ₁) = Pr(σ_max(∑ X_j) ≥ θ₁)`
(`arXiv:2109.10880v2`, line 1882) for GUE T-product tensors (`m = 1, p = 1, N = 1, θ₁ = 1`). -/
theorem refutes_prob_eigMax_eq_singMax_gue :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Tensor3D (Fin 1) (Fin 1) 1 ℂ) (hX : IsGUETensorEnsemble P X),
      P.real {ω | (1 : ℝ) ≤ tEigMaxComplex (hX.isHermitian ω)} <
        P.real {ω | (1 : ℝ) ≤ tSingMax (X ω)} := by
  obtain ⟨Ω, mΩ, P, hP, X, hX⟩ := exists_gueTensorEnsemble 1 1
  let f : Ω → ℝ := fun ω ↦ (Matrix.blockCirculantFreq (X ω) 0 0 0).re
  have hf_meas : Measurable f :=
    Complex.measurable_re.comp
      (Matrix.measurable_iff.mp (hX.measurable_blockCirculantFreq 0) 0 0)
  have hf_eq : ∀ ω, tEigMaxComplex (hX.isHermitian ω) = f ω := fun ω ↦ by
    rw [tEigMaxComplex_eq_sup'_block]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 1 ↦
        (hX.isHermitian_blockCirculantFreq ω k).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact zero_lt_one⟩) =
        (hX.isHermitian_blockCirculantFreq ω 0).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact zero_lt_one⟩ :=
      le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by rw [Fin.eq_zero k])
        (Finset.le_sup' (fun k : Fin 1 ↦
          (hX.isHermitian_blockCirculantFreq ω k).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; exact zero_lt_one⟩) (Finset.mem_univ 0))
    rw [hsup]
    have hM := hX.isHermitian_blockCirculantFreq ω 0
    have htr := hM.trace_eq_sum_eigenvalues
    have htr_re := congrArg Complex.re htr
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_unique, Fin.default_eq_zero] at htr_re
    rw [← hM.eigenvalues_apply_equivOfCardEq, Fin.eq_zero ((Fintype.equivOfCardEq _) _)]
    exact htr_re.symm
  have hsing_eq : ∀ ω, tSingMax (X ω) = |f ω| := fun ω ↦ by
    rw [tSingMax_of_isHermitian_eq_sup'_abs_tEigVec (hX.isHermitian ω)]
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun idx : Fin (1 * 1) ↦ |(hX.isHermitian ω).tEigVec idx|) =
        |(hX.isHermitian ω).tEigVec ⟨0, Nat.one_pos⟩| :=
      le_antisymm (Finset.sup'_le _ _ fun idx _ ↦ by rw [Fin.eq_zero idx]; rfl)
        (Finset.le_sup' (fun idx : Fin (1 * 1) ↦ |(hX.isHermitian ω).tEigVec idx|)
          (Finset.mem_univ ⟨0, Nat.one_pos⟩))
    rw [hsup, ← tEigMaxComplex_def, hf_eq ω]
  have hneg_pos : 0 < P.real {ω | f ω ≤ -1} := by
    let v : ℝ≥0 := ⟨1 / ((1 : ℕ) : ℝ), by positivity⟩
    have hv : v ≠ 0 := by
      intro h
      have h1 : (1 / ((1 : ℕ) : ℝ) : ℝ) = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
      norm_num at h1
    have hmap : P.real {ω | f ω ≤ -1} = (gaussianReal 0 v).real (Set.Iic (-1)) := by
      simp only [Measure.real]
      rw [← hX.hasLaw_diag 0 0, Measure.map_apply hf_meas measurableSet_Iic]
      rfl
    rw [hmap, measureReal_def, gaussianReal_apply 0 hv (Set.Iic (-1))]
    let s : Set ℝ := Set.Icc (-2) (-1)
    have hs_sub : s ⊆ Set.Iic (-1) := fun x hx ↦ hx.2
    let c : ℝ := gaussianPDFReal 0 v (-2)
    have hc_pos : 0 < c := gaussianPDFReal_pos 0 v (-2) hv
    have hlow : ∀ x ∈ s, ENNReal.ofReal c ≤ gaussianPDF 0 v x := fun x hx ↦ by
      apply ENNReal.ofReal_le_ofReal
      have hsq : x ^ 2 ≤ (-2 : ℝ) ^ 2 := by nlinarith [hx.1, hx.2]
      dsimp only [c, gaussianPDFReal]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [sub_zero, sub_zero]
      exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
    have hvol : ENNReal.ofReal c ≤ ∫⁻ x in Set.Iic (-1), gaussianPDF 0 v x := by
      calc ENNReal.ofReal c
          = ENNReal.ofReal c * volume s := by
            rw [Real.volume_Icc, show (-1 : ℝ) - (-2) = 1 by norm_num, ENNReal.ofReal_one, mul_one]
        _ = ∫⁻ _ in s, ENNReal.ofReal c := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in s, gaussianPDF 0 v x := setLIntegral_mono_ae' measurableSet_Icc
            (Eventually.of_forall hlow)
        _ ≤ ∫⁻ x in Set.Iic (-1), gaussianPDF 0 v x := lintegral_mono_set hs_sub
    have hfin : (∫⁻ x in Set.Iic (-1), gaussianPDF 0 v x) ≠ ⊤ := by
      rw [← gaussianReal_apply 0 hv (Set.Iic (-1))]
      exact measure_ne_top _ _
    exact ENNReal.toReal_pos ((ENNReal.ofReal_pos.mpr hc_pos).trans_le hvol).ne' hfin
  have hsub : {ω | (1 : ℝ) ≤ f ω} ∪ {ω | f ω ≤ -1} ⊆ {ω | (1 : ℝ) ≤ |f ω|} := by
    intro ω hω
    rcases hω with h | h
    · exact (Set.mem_ofPred_eq.mp h).trans (le_abs_self _)
    · exact (by linarith [Set.mem_ofPred_eq.mp h] : (1 : ℝ) ≤ -f ω).trans (neg_le_abs _)
  have hdisj : Disjoint {ω | (1 : ℝ) ≤ f ω} {ω | f ω ≤ -1} :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      linarith [Set.mem_ofPred_eq.mp h1, Set.mem_ofPred_eq.mp h2]
  have hmeas1 : MeasurableSet {ω | (1 : ℝ) ≤ f ω} := measurableSet_Ici.preimage hf_meas
  have hmeas2 : MeasurableSet {ω | f ω ≤ -1} := measurableSet_Iic.preimage hf_meas
  have hunion : P.real {ω | (1 : ℝ) ≤ f ω} + P.real {ω | f ω ≤ -1} ≤
      P.real {ω | (1 : ℝ) ≤ |f ω|} := by
    rw [← measureReal_union hdisj hmeas2]
    exact measureReal_mono hsub
  refine ⟨Ω, mΩ, P, hP, X, hX, ?_⟩
  simp_rw [hf_eq, hsing_eq]
  linarith

/-- Refutes the simultaneous `IsGUETensorEnsemble` and almost-sure subexponential operator
moment hypotheses in `\label{lma:Ky Fan k norm bound for random tensors subexp}` and
`\label{thm:Generalized Tensor Bernstein Bound}` (`arXiv:2109.10880v2`, lines 148–172,
1983–2050). -/
theorem not_joint_hypotheses_generalized_tensor_bernstein {Ω : Type*} [MeasurableSpace Ω]
    {m p N : ℕ} [NeZero m] [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin N → Ω → Tensor3D (Fin m) (Fin m) p ℂ}
    (hX : ∀ j : Fin N, IsGUETensorEnsemble P (X j)) (j : Fin N)
    {A : Tensor3D (Fin m) (Fin m) p ℂ}
    (hsub : ∀ᵐ ω ∂P, ∀ q : ℕ, 2 ≤ q → tLe (tPow (X j ω) q) (((q.factorial : ℝ) / 2) • tPow A 2)) :
    False :=
  not_isGUETensorEnsemble_and_ae_tPow_tLe (hX j) hsub

end GueAndSubexpErrata

/-! ### 5. Standing-Hypothesis Joint Non-Vacuity Witnesses (`m = 2, p = 2, N = 2`) -/

section JointNonVacuityWitnesses

private def witnessTensorC : Tensor3D (Fin 2) (Fin 2) 2 ℝ := fun k ↦
  if k = 0 then Matrix.of fun i j : Fin 2 ↦ if i = j then (3 / 4 : ℝ) else 1 / 4
  else Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 4 : ℝ) else -(1 / 4 : ℝ)

private lemma isSymmetric_witnessTensorC : IsSymmetric witnessTensorC := by
  rw [isSymmetric_def]
  ext k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [witnessTensorC, tTranspose_apply]

private lemma isHermitian_witnessTensorC : IsHermitian witnessTensorC :=
  isHermitian_iff_isSymmetric.mpr isSymmetric_witnessTensorC

private lemma isTPSD_witnessTensorC : IsTPSD witnessTensorC := by
  rw [isTPSD_iff_bcirc_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_witnessTensorC.bcirc_isHermitian, fun x ↦ ?_⟩
  let a := x (0, 0); let b := x (0, 1); let c := x (1, 0); let d := x (1, 1)
  have hform : star x ⬝ᵥ (bcirc witnessTensorC *ᵥ x) =
      (1 / 2 : ℝ) * (a + c) ^ 2 + (1 / 2 : ℝ) * (b + d) ^ 2 +
        (1 / 4 : ℝ) * (a + b - c - d) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      bcirc_apply, witnessTensorC, Fin.isValue]
    dsimp only [a, b, c, d]
    norm_num; ring
  rw [hform]
  positivity

private lemma tLe_witnessTensorC_tIdentity :
    tLe witnessTensorC (tIdentity (α := Fin 2) (p := 2) (R := ℝ)) := by
  rw [tLe_def, isTPSD_iff_bcirc_posSemidef, bcirc_sub, bcirc_tIdentity,
    Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one.sub isHermitian_witnessTensorC.bcirc_isHermitian, fun x ↦ ?_⟩
  let a := x (0, 0); let b := x (0, 1); let c := x (1, 0); let d := x (1, 1)
  have h1m : (-1 : Fin 2) = 1 := by decide
  have hform : star x ⬝ᵥ ((1 - bcirc witnessTensorC) *ᵥ x) =
      (1 / 4 : ℝ) * (a - b - c + d) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.one_apply,
      Prod.mk.injEq, Fintype.sum_prod_type, Fin.sum_univ_two, bcirc_apply, witnessTensorC,
      Fin.isValue]
    simp only [sub_zero, zero_sub, sub_self, h1m]
    dsimp only [a, b, c, d]
    norm_num; ring
  rw [hform]
  positivity

private lemma isTPSD_smul_witnessTensorC {r : ℝ} (hr : 0 ≤ r) :
    IsTPSD (r • witnessTensorC) := by
  rw [isTPSD_iff_bcirc_posSemidef, bcirc_smul]
  exact (isTPSD_iff_bcirc_posSemidef.mp isTPSD_witnessTensorC).smul hr

private lemma tLe_half_witnessTensorC_tIdentity :
    tLe ((1 / 2 : ℝ) • witnessTensorC) (tIdentity (α := Fin 2) (p := 2) (R := ℝ)) := by
  have heq : (tIdentity (α := Fin 2) (p := 2) (R := ℝ)) - (1 / 2 : ℝ) • witnessTensorC =
      (1 / 2 : ℝ) • tIdentity + (1 / 2 : ℝ) • (tIdentity - witnessTensorC) := by
    rw [smul_sub, add_sub_assoc', ← add_smul]
    norm_num
  rw [tLe_def, heq, isTPSD_iff_bcirc_posSemidef, bcirc_add, bcirc_smul, bcirc_smul, bcirc_tIdentity]
  exact Matrix.PosSemidef.add (Matrix.PosSemidef.one.smul (by norm_num))
    ((isTPSD_iff_bcirc_posSemidef.mp ((tLe_def _ _).mp tLe_witnessTensorC_tIdentity)).smul
      (by norm_num))

private lemma spectrum_subset_Icc_of_tLe_smul {C : Tensor3D (Fin 2) (Fin 2) 2 ℝ}
    (hC0 : IsTPSD C) {R : ℝ} (hR : 0 ≤ R)
    (hCR : tLe C (R • (tIdentity (α := Fin 2) (p := 2) (R := ℝ)))) :
    ∀ x ∈ spectrum ℝ (bcirc C), x ∈ Set.Icc 0 R := fun x hx ↦ by
  have hM := isTPSD_iff_bcirc_posSemidef.mp hC0
  rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  rcases hx with ⟨i, rfl⟩
  refine ⟨hM.eigenvalues_nonneg i, ?_⟩
  have hle1 : hM.isHermitian.eigenvalues i ≤ ‖bcirc C‖ :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
      ((norm_le_pi_norm hM.isHermitian.eigenvalues i).trans
        (Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hM.isHermitian).symm.le))
  have hle2 : ‖bcirc C‖ ≤ tSingMax (R • (tIdentity (α := Fin 2) (p := 2) (R := ℝ))) := by
    rw [← tSingMax_eq_l2OpNorm, tSingMax_def, tSingMax_def]
    exact tSingVec_mono_of_tLe hC0 hCR ⟨0, by decide⟩
  have hle3 : tSingMax (R • (tIdentity (α := Fin 2) (p := 2) (R := ℝ))) = R := by
    rw [← tKyFanNorm_one_eq_tSingMax, tKyFanNorm_real_smul_tIdentity, abs_of_nonneg hR]
    norm_num
  exact hle1.trans (hle2.trans_eq hle3)

private lemma tPow_le_subexp_of_Icc01 {C : Tensor3D (Fin 2) (Fin 2) 2 ℝ} (hC0 : IsTPSD C)
    (hC1 : tLe C (tIdentity (α := Fin 2) (p := 2) (R := ℝ))) (q : ℕ) (hq : 2 ≤ q) :
    tLe (tPow C q)
      (((q.factorial : ℝ) / 2) • tPow (tIdentity (α := Fin 2) (p := 2) (R := ℝ)) 2) := by
  have hsp := spectrum_subset_Icc_of_tLe_smul hC0 zero_le_one (by simpa using hC1)
  have hC_herm : IsHermitian C := ((isTPSD_def C).mp hC0).1
  have hsa : IsSelfAdjoint (bcirc C) :=
    Matrix.isHermitian_iff_isSelfAdjoint.mp hC_herm.bcirc_isHermitian
  have hqfac : (1 : ℝ) ≤ (q.factorial : ℝ) / 2 := by
    have h2 : 2 ≤ q.factorial := by
      induction q, hq using Nat.le_induction with
      | base => decide
      | succ k _ ih =>
        rw [Nat.factorial_succ]
        exact ih.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
    have h2' : (2 : ℝ) ≤ (q.factorial : ℝ) := by exact_mod_cast h2
    linarith
  rw [tLe_def, isTPSD_iff_bcirc_posSemidef, bcirc_sub, bcirc_smul, bcirc_tPow, bcirc_tPow,
    bcirc_tIdentity, one_pow]
  have hcfc_pow : (bcirc C) ^ q = cfc (fun x : ℝ ↦ x ^ q) (bcirc C) :=
    (cfc_pow_id (R := ℝ) (bcirc C) q hsa).symm
  have hcfc_const : ((q.factorial : ℝ) / 2) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) =
      cfc (fun _ : ℝ ↦ (q.factorial : ℝ) / 2) (bcirc C) := by
    rw [← Algebra.algebraMap_eq_smul_one, cfc_const _ (bcirc C) hsa]
  rw [hcfc_pow, hcfc_const, ← cfc_sub _ _ (bcirc C)
    continuous_const.continuousOn (continuous_pow q).continuousOn]
  refine Matrix.posSemidef_cfc_of_nonneg fun x hx ↦ ?_
  have hxI := hsp x hx
  have hpow1 : x ^ q ≤ 1 := pow_le_one₀ hxI.1 hxI.2
  linarith

private lemma hcond_sq_of_tLe_two {S : Tensor3D (Fin 2) (Fin 2) 2 ℝ} (hS0 : IsTPSD S)
    (hS2 : tLe S ((2 : ℝ) • (tIdentity (α := Fin 2) (p := 2) (R := ℝ))))
    {t : ℝ} (ht : 0 ≤ t) :
    tLe (tExp (t • tCfc (fun x : ℝ ↦ (0 + ∑ l : Fin 1, (1 : ℝ) * x ^ (l.1 + 1)) ^ (2 : ℝ)) S))
      (tCfc (fun x : ℝ ↦ (0 + ∑ l : Fin 1, (1 : ℝ) * x ^ (l.1 + 1)) ^ (2 : ℝ))
        (tExp (t • S))) := by
  have hsp := spectrum_subset_Icc_of_tLe_smul hS0 zero_le_two hS2
  have hS_herm : IsHermitian S := ((isTPSD_def S).mp hS0).1
  have hM := hS_herm.bcirc_isHermitian
  have hsa : IsSelfAdjoint (bcirc S) := Matrix.isHermitian_iff_isSelfAdjoint.mp hM
  let gPoly : ℝ → ℝ := fun x ↦ (0 + ∑ l : Fin 1, (1 : ℝ) * x ^ (l.1 + 1)) ^ (2 : ℝ)
  have hg_eq : gPoly = fun x : ℝ ↦ x ^ (2 : ℝ) := by
    ext x; simp [gPoly]
  have hg_cont : Continuous gPoly := by
    rw [hg_eq]
    exact continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 2)
  have hg_sq : ∀ x : ℝ, 0 ≤ x → gPoly x = x ^ 2 := fun x _ ↦ by
    simp only [gPoly, zero_add, Fin.sum_univ_one, Fin.val_zero, one_mul, pow_one]
    exact Real.rpow_natCast x 2
  have hb1 : bcirc (tExp (t • tCfc gPoly S)) =
      cfc (fun x : ℝ ↦ Real.exp (t * gPoly x)) (bcirc S) := by
    have hG_herm : IsHermitian (tCfc gPoly S) := isHermitian_tCfc gPoly hS_herm
    rw [tExp_eq_tCfc (hG_herm.smul_real t), bcirc_tCfc Real.exp (hG_herm.smul_real t),
      bcirc_smul, bcirc_tCfc gPoly hS_herm]
    have hsm : t • cfc gPoly (bcirc S) = cfc (fun x ↦ t * gPoly x) (bcirc S) :=
      (cfc_smul (R := ℝ) t gPoly (bcirc S) hg_cont.continuousOn).symm
    rw [hsm]
    exact (cfc_comp Real.exp (fun x ↦ t * gPoly x) (bcirc S) hsa).symm
  have hb2 : bcirc (tCfc gPoly (tExp (t • S))) =
      cfc (fun x : ℝ ↦ gPoly (Real.exp (t * x))) (bcirc S) := by
    have hE_herm : IsHermitian (tExp (t • S)) := isHermitian_tExp (hS_herm.smul_real t)
    rw [bcirc_tCfc gPoly hE_herm, tExp_eq_tCfc (hS_herm.smul_real t),
      bcirc_tCfc Real.exp (hS_herm.smul_real t), bcirc_smul]
    have hsm : t • bcirc S = cfc (fun x ↦ t * x) (bcirc S) := by
      conv_lhs => rw [← cfc_id' ℝ (bcirc S) hsa]
      exact (cfc_smul (R := ℝ) t (fun x : ℝ ↦ x) (bcirc S) continuous_id.continuousOn).symm
    have hcomp1 : cfc Real.exp (t • bcirc S) = cfc (fun x ↦ Real.exp (t * x)) (bcirc S) := by
      rw [hsm]
      exact (cfc_comp Real.exp (fun x ↦ t * x) (bcirc S) hsa).symm
    rw [hcomp1]
    exact (cfc_comp gPoly (fun x ↦ Real.exp (t * x)) (bcirc S) hsa).symm
  have hsub_cfc :
      cfc (fun x : ℝ ↦ gPoly (Real.exp (t * x))) (bcirc S) -
          cfc (fun x : ℝ ↦ Real.exp (t * gPoly x)) (bcirc S) =
        cfc (fun x : ℝ ↦ gPoly (Real.exp (t * x)) - Real.exp (t * gPoly x)) (bcirc S) :=
    (cfc_sub _ _ (bcirc S)
      (hg_cont.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
      (Real.continuous_exp.comp (continuous_const.mul hg_cont)).continuousOn).symm
  rw [tLe_def, isTPSD_iff_bcirc_posSemidef, bcirc_sub, hb1, hb2, hsub_cfc]
  refine Matrix.posSemidef_cfc_of_nonneg fun x hx ↦ ?_
  have hxI := hsp x hx
  rw [sub_nonneg, hg_sq _ (Real.exp_pos _).le, hg_sq _ hxI.1, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2]
  rcases hxI with ⟨hx0, hx2⟩
  nlinarith [ht, hx0, hx2, mul_nonneg ht hx0]

/-- **Joint Non-Vacuity Witness for §4.1 and Repaired §4.3** (`m = 2, p = 2, N = 2`, nonlinear
`s = 2`, `g(x) = x^2`): constructs mutually independent non-scalar symmetric random T-product
tensors on `(Fin 2 → Bool)` whose frontal slices have nonzero off-diagonal and slice-1 entries,
jointly satisfying every hypothesis (including `hTPSD`, `hcond`, `hsub`, `htail`, and
`N * n * s * t < 1` on `T = Set.Ioo 0 (1 / 4)`) of `prob_tKyFanNorm_tCfc_poly_sum_le_sharp` and
`prob_tKyFanNorm_tCfc_poly_sum_subexp_unif_le_sInf`. -/
theorem exists_joint_witness_kyFan_and_subexp :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin 2 → Ω → Tensor3D (Fin 2) (Fin 2) 2 ℝ),
      ProbabilityTheory.iIndepFun X P ∧
      (∃ ω, X 0 ω 0 0 1 ≠ 0 ∧ X 0 ω 1 0 0 ≠ 0) ∧
      (∀ j ω, IsHermitian (X j ω)) ∧ (∀ j, Measurable (X j)) ∧
      (∀ j : Fin 2, ∀ᵐ ω ∂P, ∀ r : ℕ, 2 ≤ r →
        tLe (tPow (X j ω) r) (((r.factorial : ℝ) / 2) • tPow tIdentity 2)) ∧
      (∀ (j : Fin 2) (ε : ℝ), 0 < ε → P.real {ω | 2 + ε < tSingMax (X j ω)} ≤
        2 * (2 : ℝ) * 1 * Real.exp (-1 * (2 : ℝ) * ε ^ ((3 : ℝ) / 2))) ∧
      (∀ᵐ ω ∂P, IsTPSD (tCfc (fun x : ℝ ↦ (0 + ∑ l : Fin 1, (1 : ℝ) * x ^ (l.1 + 1)) ^ (2 : ℝ))
        (∑ j : Fin 2, X j ω))) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) (1 / 4), (2 : ℝ) * (1 : ℝ) * 2 * t < 1) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ᵐ ω ∂P, tLe
        (tExp (t • tCfc (fun x : ℝ ↦ (0 + ∑ l : Fin 1, (1 : ℝ) * x ^ (l.1 + 1)) ^ (2 : ℝ))
          (∑ j : Fin 2, X j ω)))
        (tCfc (fun x : ℝ ↦ (0 + ∑ l : Fin 1, (1 : ℝ) * x ^ (l.1 + 1)) ^ (2 : ℝ))
          (tExp (t • ∑ j : Fin 2, X j ω)))) ∧
      (P.real {ω | (1 : ℝ) ≤ tKyFanNorm 2 (tCfc
          (fun x : ℝ ↦ (0 + ∑ l : Fin 1, (1 : ℝ) * x ^ (l.1 + 1)) ^ (2 : ℝ))
          (∑ j : Fin 2, X j ω))} ≤
        ((1 : ℕ) + 1 : ℝ) ^ ((2 : ℝ) - 1) * Real.exp (-(1 : ℝ) * 1 / (min 2 (2 * 2) : ℝ)) *
          ((0 : ℝ) ^ (2 : ℝ) + ∑ l : Fin 1, (1 : ℝ) ^ (2 : ℝ) * ∑ j : Fin 2,
            (∫ ω, tKyFanNorm 2 (tExp ((2 * (l.1 + 1 : ℝ) * 2 * 1) • X j ω)) ∂P) /
              ((min 2 (2 * 2) : ℝ) * 2))) ∧
      (P.real {ω | (1 : ℝ) ≤ tKyFanNorm 2 (tCfc
          (fun x : ℝ ↦ (0 + ∑ l : Fin 1, (1 : ℝ) * x ^ (l.1 + 1)) ^ (2 : ℝ))
          (∑ j : Fin 2, X j ω))} ≤
        sInf ((fun t : ℝ ↦ ((1 : ℕ) + 1 : ℝ) ^ ((2 : ℝ) - 1) *
          Real.exp (-(1 : ℝ) * t / (min 2 (2 * 2) : ℝ)) *
          ((0 : ℝ) ^ (2 : ℝ) + ∑ l : Fin 1, (1 : ℝ) ^ (2 : ℝ) *
            (1 + ((2 : ℝ) * (l.1 + 1 : ℝ) * 2 * t) * phiTail 2 2 1 1 +
              (((2 : ℝ) * (l.1 + 1 : ℝ) * 2 * t) ^ 2 /
                (2 * (1 - (2 : ℝ) * (l.1 + 1 : ℝ) * 2 * t))) *
                  tSingMax (tPow (tIdentity (α := Fin 2) (p := 2) (R := ℝ)) 2)))) ''
            Set.Ioo (0 : ℝ) (1 / 4))) := by
  let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, smul_eq_mul, add_apply, measure_univ]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  let P : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ μ
  let f : Bool → Tensor3D (Fin 2) (Fin 2) 2 ℝ :=
    fun b ↦ if b then witnessTensorC else (1 / 2 : ℝ) • witnessTensorC
  let X : Fin 2 → (Fin 2 → Bool) → Tensor3D (Fin 2) (Fin 2) 2 ℝ := fun j ω ↦ f (ω j)
  have hf_meas : Measurable f := measurable_from_top
  have hX_meas : ∀ j, Measurable (X j) := fun j ↦ hf_meas.comp (measurable_pi_apply j)
  have hX_ind : ProbabilityTheory.iIndepFun X P :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ hf_meas.aemeasurable)
  have hX_herm : ∀ j ω, IsHermitian (X j ω) := fun j ω ↦ by
    dsimp only [X, f]; split_ifs
    · exact isHermitian_witnessTensorC
    · exact isHermitian_witnessTensorC.smul_real _
  have hX_tpsd : ∀ j ω, IsTPSD (X j ω) := fun j ω ↦ by
    dsimp only [X, f]; split_ifs
    · exact isTPSD_witnessTensorC
    · exact isTPSD_smul_witnessTensorC (by norm_num)
  have hX_le1 : ∀ j ω, tLe (X j ω) (tIdentity (α := Fin 2) (p := 2) (R := ℝ)) := fun j ω ↦ by
    dsimp only [X, f]; split_ifs
    · exact tLe_witnessTensorC_tIdentity
    · exact tLe_half_witnessTensorC_tIdentity
  have hS_tpsd : ∀ ω, IsTPSD (∑ j : Fin 2, X j ω) := fun ω ↦ by
    rw [Fin.sum_univ_two, isTPSD_iff_bcirc_posSemidef, bcirc_add]
    exact Matrix.PosSemidef.add
      (isTPSD_iff_bcirc_posSemidef.mp (hX_tpsd 0 ω))
      (isTPSD_iff_bcirc_posSemidef.mp (hX_tpsd 1 ω))
  have hS_le2 : ∀ ω, tLe (∑ j : Fin 2, X j ω)
      ((2 : ℝ) • (tIdentity (α := Fin 2) (p := 2) (R := ℝ))) := fun ω ↦ by
    rw [Fin.sum_univ_two, tLe_def, two_smul, add_sub_add_comm, isTPSD_iff_bcirc_posSemidef,
      bcirc_add]
    exact Matrix.PosSemidef.add
      (isTPSD_iff_bcirc_posSemidef.mp ((tLe_def _ _).mp (hX_le1 0 ω)))
      (isTPSD_iff_bcirc_posSemidef.mp ((tLe_def _ _).mp (hX_le1 1 ω)))
  have hsub : ∀ j : Fin 2, ∀ᵐ ω ∂P, ∀ r : ℕ, 2 ≤ r →
      tLe (tPow (X j ω) r) (((r.factorial : ℝ) / 2) • tPow tIdentity 2) := fun j ↦
    Eventually.of_forall fun ω r hr ↦ tPow_le_subexp_of_Icc01 (hX_tpsd j ω) (hX_le1 j ω) r hr
  have htail : ∀ (j : Fin 2) (ε : ℝ), 0 < ε → P.real {ω | 2 + ε < tSingMax (X j ω)} ≤
      2 * (2 : ℝ) * 1 * Real.exp (-1 * (2 : ℝ) * ε ^ ((3 : ℝ) / 2)) := fun j ε hε ↦ by
    have hsing_le : ∀ ω, tSingMax (X j ω) ≤ 1 := fun ω ↦ by
      rw [tSingMax_def]
      calc tSingVec (X j ω) ⟨0, by decide⟩
          ≤ tSingVec (tIdentity (α := Fin 2) (p := 2) (R := ℝ)) ⟨0, by decide⟩ :=
            tSingVec_mono_of_tLe (hX_tpsd j ω) (hX_le1 j ω) ⟨0, by decide⟩
        _ = 1 := by rw [tSingVec_tIdentity]
    have hset : {ω | 2 + ε < tSingMax (X j ω)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      linarith [hsing_le ω]
    rw [hset, measureReal_empty]
    positivity
  have hTPSD : ∀ᵐ ω ∂P, IsTPSD
      (tCfc (fun x : ℝ ↦ (0 + ∑ l : Fin 1, (1 : ℝ) * x ^ (l.1 + 1)) ^ (2 : ℝ))
        (∑ j : Fin 2, X j ω)) :=
    Eventually.of_forall fun ω ↦ isTPSD_tCfc_poly_of_isTPSD (hS_tpsd ω) le_rfl
      (fun _ ↦ zero_le_one) 2
  have hcond : ∀ t ∈ Set.Ici (0 : ℝ), ∀ᵐ ω ∂P, tLe
      (tExp (t • tCfc (fun x : ℝ ↦ (0 + ∑ l : Fin 1, (1 : ℝ) * x ^ (l.1 + 1)) ^ (2 : ℝ))
        (∑ j : Fin 2, X j ω)))
      (tCfc (fun x : ℝ ↦ (0 + ∑ l : Fin 1, (1 : ℝ) * x ^ (l.1 + 1)) ^ (2 : ℝ))
        (tExp (t • ∑ j : Fin 2, X j ω))) := fun t ht ↦
    Eventually.of_forall fun ω ↦ hcond_sq_of_tLe_two (hS_tpsd ω) (hS_le2 ω) ht
  have hInt : ∀ (l : Fin 1) (j : Fin 2), Integrable (fun ω ↦
      tKyFanNorm 2 (tExp (((2 : ℝ) * (l.1 + 1 : ℝ) * 2 * 1) • X j ω))) P := fun _ _ ↦
    MeasureTheory.Integrable.of_finite
  have hbound1 := prob_tKyFanNorm_tCfc_poly_sum_le_sharp X hX_herm hX_meas le_rfl
    (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (by norm_num : (1 : ℝ) ≤ 2)
    zero_lt_one (q := fun _ : Fin 2 ↦ (2 : ℝ)) (fun _ ↦ zero_lt_two)
    (by norm_num [Fin.sum_univ_two]) (by decide : 1 ≤ 2) hInt hTPSD
    (hcond 1 (by norm_num)) 1
  have hbound2 := prob_tKyFanNorm_tCfc_poly_sum_subexp_unif_le_sInf X hX_herm hX_meas
    (tIdentity (α := Fin 2) (p := 2) (R := ℝ)) isHermitian_tIdentity_real hsub
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1) htail le_rfl
    (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (by norm_num : (1 : ℝ) ≤ 2)
    (by decide : 1 ≤ 2) hTPSD (T := Set.Ioo (0 : ℝ) (1 / 4)) ⟨1 / 10, by norm_num⟩
    (fun t ht ↦ ht.1) (fun t ht ↦ by simp only [Nat.cast_ofNat, Nat.cast_one]; linarith [ht.2])
    (fun t ht ↦ hcond t ht.1.le) 1
  refine ⟨Fin 2 → Bool, inferInstance, P, inferInstance, X, hX_ind,
    ⟨fun _ ↦ true, by simp [X, f, witnessTensorC], by simp [X, f, witnessTensorC]⟩,
    hX_herm, hX_meas, hsub, htail, hTPSD, fun t ht ↦ by linarith [ht.2], hcond,
    by simpa using hbound1, by simpa using hbound2⟩

/-- **Joint Non-Vacuity Witness for §4.2** (`m = 2, p = 2, N = 2`): constructs a mutually
independent (`iIndepFun`) GUE T-product tensor ensemble on a canonical product probability space
jointly satisfying every hypothesis of `prob_tEigMaxComplex_sum_gue_le_sInf` and
`prob_tEigMinComplex_sum_gue_le_sInf`. -/
theorem exists_joint_witness_gue_bernstein :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin 2 → Ω → Tensor3D (Fin 2) (Fin 2) 2 ℂ)
      (hX : ∀ j : Fin 2, IsGUETensorEnsemble P (X j)),
      ProbabilityTheory.iIndepFun X P ∧
      P.real {ω | (1 : ℝ) ≤ tEigMaxComplex (isHermitian_sum fun j ↦ (hX j).isHermitian ω)} ≤
        sInf ((fun t : ℝ ↦ (Real.exp (-(1 : ℝ) * t) / (2 : ℝ)) *
          ∑ _ : Fin 2, psiTail 2 2 ((2 : ℝ) * t) gueTailC1 gueTailC2) '' Set.Ioi 0) ∧
      P.real {ω | tEigMinComplex (isHermitian_sum fun j ↦ (hX j).isHermitian ω) ≤ (-1 : ℝ)} ≤
        sInf ((fun t : ℝ ↦ (Real.exp ((-1 : ℝ) * t) / (2 : ℝ)) *
          ∑ _ : Fin 2, psiTail 2 2 ((2 : ℝ) * t) gueTailC1 gueTailC2) '' Set.Ioi 0) := by
  obtain ⟨Ω, mΩ, P, hP, X, hX, hind⟩ := exists_iIndepFun_gueTensorEnsemble (Fin 2) 2 2
  exact ⟨Ω, mΩ, P, hP, X, hX, hind,
    prob_tEigMaxComplex_sum_gue_le_sInf hX 1,
    prob_tEigMinComplex_sum_gue_le_sInf hX (-1)⟩

end JointNonVacuityWitnesses

end Papers.arxiv_2109_10880

