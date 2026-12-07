module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Breiten, Benjamin Unger, "Passivity
   preserving model reduction via spectral factorization", arXiv:2103.13194,
   https://arxiv.org/abs/2103.13194. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13194.BoundedRealKYP
public import Papers.arxiv_2103_13194.Defs
public import Papers.arxiv_2103_13194.H2Optimality
public import Papers.arxiv_2103_13194.HankelMinimality
public import Papers.arxiv_2103_13194.HardyErrorBound
public import Papers.arxiv_2103_13194.MimoKYP
public import Papers.arxiv_2103_13194.PassivityKYP
public import Papers.arxiv_2103_13194.RationalInterpolation
public import Papers.arxiv_2103_13194.SpectralFactorMOR
public import Papers.arxiv_2103_13194.WillemsSolutions

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Errata Counterexamples and Joint Intended-Domain Non-Vacuity Witnesses

This module provides:

1. **Compiling genuine-carrier counterexamples** on minimal, Hurwitz-stable, passive (or bounded
   real) two-dimensional systems for each mathematical discrepancy recorded in
   `Papers/arxiv_2103_13194/README.md` (`## Formalization Notes`) against
   `BreU21.tex` (`arXiv:2103.13194v3`):
   - Lur'e equation (2.10b) sign error (`BreU21.tex:372`) vs. eq. (2.11), dual Lur'e duality (line
     442), and Popov spectral factorization (line 588);
   - Singular perturbed ARE (`BreU21.tex:412`) with `(C - Bᵀ C)` instead of `(C - Bᵀ X_ε)`;
   - Dual positive real ARE (2.14b) (`BreU21.tex:447`) with `A Y + Yᵀ A` instead of `A Y + Y Aᵀ`;
   - Spectral-factor row-dimension bound `k ≤ n` (`BreU21.tex:579`) for general KYP solutions;
   - Theorem 3.1 proof intermediate identity (`BreU21.tex:624–625`) with `H̃(-·)` instead of
     `H̃(·)`;
   - Algorithm 4 Remark 3 state-space transformation (`BreU21.tex:667`) `T⁻¹ Ã Tᵀ`;
   - Remark 3.5 dual Popov factorization (`BreU21.tex:776–782`) missing `-s` on the left factor;
   - Contractivity-preserving MOR Möbius invertibility condition (`BreU21.tex:852–855`) writing
     `det(I_m + Ğ(s)) ≠ 0` instead of `det(I_m - Ğ(s)) ≠ 0`.
2. **Joint intended-domain non-vacuity witnesses** verifying that all headline theorem hypotheses
   in the formalization are jointly satisfiable on non-degenerate `Fin 2` and 3-block systems
   (covering both regular `D + Dᵀ > 0` and singular `D = 0` realizations).
-/

public section

namespace Papers.arxiv_2103_13194

open Complex Matrix
open scoped ComplexOrder MatrixOrder

/-! ### 1. Regular Minimal Strictly Positive Real System (`Fin 2`, non-symmetric `A`) -/

section WitnessSystem1

/-- Non-symmetric Hurwitz-stable state matrix `[[-2, 1], [-1, 0]]` (eigenvalues `-1, -1`). -/
def errA₁ : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1; -1, 0]

/-- Input matrix `[[0], [1]]`. -/
def errB₁ : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- Output matrix `[[4, 1]]`. -/
def errC₁ : Matrix (Fin 1) (Fin 2) ℝ := !![4, 1]

/-- Regular feedthrough matrix `[[2]]` (`D + Dᵀ = [[4]] > 0`). -/
def errD₁ : Matrix (Fin 1) (Fin 1) ℝ := !![2]

/-- Spectral-factor output matrix `L = [[2, 0]]` for `X = I₂`. -/
def errL₁ : Matrix (Fin 1) (Fin 2) ℝ := !![2, 0]

/-- Spectral-factor feedthrough matrix `M = [[2]]` for `X = I₂`. -/
def errM₁ : Matrix (Fin 1) (Fin 1) ℝ := !![2]

private lemma errA₁_def : errA₁ = !![-2, 1; -1, 0] := by rfl
private lemma errB₁_def : errB₁ = !![0; 1] := by rfl
private lemma errC₁_def : errC₁ = !![4, 1] := by rfl
private lemma errD₁_def : errD₁ = !![2] := by rfl
private lemma errL₁_def : errL₁ = !![2, 0] := by rfl
private lemma errM₁_def : errM₁ = !![2] := by rfl

/-- `errA₁` is Hurwitz stable (trace `-2 < 0`, determinant `1 > 0`). -/
theorem errA₁_isHurwitzStable : errA₁.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  simp only [errA₁_def, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- `(errA₁, errB₁, errC₁)` is controllable and observable, hence minimal. -/
theorem errSys₁_isMinimal : IsMinimal errA₁ errB₁ errC₁ := by
  rw [isMinimal_iff]
  constructor
  · rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, eq_top_iff]
    intro v _
    have hcomb : v = (errA₁ ^ 0 * errB₁) *ᵥ ![v 1] + (errA₁ ^ 1 * errB₁) *ᵥ ![v 0] := by
      ext i; fin_cases i <;> simp [errA₁_def, errB₁_def]
    rw [hcomb]
    exact Submodule.add_mem _
      (Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by decide) _)
      (Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by decide) _)
  · rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := congrFun (hx 0) 0
    have h1 := congrFun (hx 1) 0
    rw [pow_zero, Matrix.mul_one] at h0
    rw [pow_one] at h1
    simp only [errA₁_def, errC₁_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply, Pi.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    ext i; fin_cases i <;> (simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one]; linarith)

/-- `(I₂, errL₁, errM₁)` solves the repaired Lur'e equations `IsLureSolution`. -/
theorem errSys₁_isLureSolution : IsLureSolution errA₁ errB₁ errC₁ errD₁ 1 errL₁ errM₁ := by
  rw [isLureSolution_iff]
  refine ⟨Matrix.PosDef.one, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [errA₁_def, errL₁_def, Matrix.mul_apply]; norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [errB₁_def, errC₁_def, errL₁_def, errM₁_def, Matrix.mul_apply]; norm_num
  · ext i j; fin_cases i; fin_cases j
    simp [errD₁_def, errM₁_def, Matrix.mul_apply]; norm_num

/-- `(I₂, errL₁, errM₁)` is a spectral factor of `(errA₁, errB₁, errC₁, errD₁)`. -/
theorem errSys₁_isSpectralFactor : IsSpectralFactor errA₁ errB₁ errC₁ errD₁ 1 errL₁ errM₁ :=
  (isLureSolution_iff_isSpectralFactor Matrix.PosDef.one).mp errSys₁_isLureSolution

/-- `I₂` solves both the primal and the repaired dual positive real AREs for System 1. -/
theorem errSys₁_isPositiveRealARE_and_dual :
    IsPositiveRealARE errA₁ errB₁ errC₁ errD₁ 1 ∧
      IsDualPositiveRealARE errA₁ errB₁ errC₁ errD₁ 1 := by
  have hDinv : (errD₁ + errD₁ᵀ)⁻¹ = !![(1 / 4 : ℝ)] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [errD₁_def, Matrix.mul_apply, Matrix.vecHead, Matrix.vecTail, Function.swap]
    norm_num
  have hpr : IsPositiveRealARE errA₁ errB₁ errC₁ errD₁ 1 := by
    rw [isPositiveRealARE_iff]
    refine ⟨Matrix.isSymm_one, ?_⟩
    rw [hDinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [errA₁_def, errB₁_def, errC₁_def, Matrix.vecHead, Matrix.vecTail, Function.swap]
    norm_num
  have hinv1 : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  exact ⟨hpr, by
    have h := (isPositiveRealARE_iff_isDualPositiveRealARE_inv Matrix.PosDef.one).mp hpr
    rwa [hinv1] at h⟩

/-- System 1 is positive real, passive, and port-Hamiltonian. -/
theorem errSys₁_passive_properties :
    IsPositiveReal errA₁ errB₁ errC₁ errD₁ ∧
      IsPassive errA₁ errB₁ errC₁ errD₁ ∧
      IsPortHamiltonian errA₁ errB₁ errC₁ errD₁ := by
  have hkyp := kypMatrix_posSemidef_of_isLureSolution errSys₁_isLureSolution
  have htfae := tfae_positiveReal_passive_pH_kyp errA₁_isHurwitzStable errSys₁_isMinimal errD₁
  have h4 : ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
      X.PosDef ∧ (kypMatrix errA₁ errB₁ errC₁ errD₁ X).PosSemidef := ⟨1, Matrix.PosDef.one, hkyp⟩
  exact ⟨(htfae.out 1 4).mpr h4, (htfae.out 2 4).mpr h4, (htfae.out 3 4).mpr h4⟩

private lemma errSys₁_resolvent_eq (s : ℂ) (hs : s + 1 ≠ 0) :
    (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - errA₁.map Complex.ofReal)⁻¹ =
      ((s + 1) ^ 2)⁻¹ • !![s, 1; -1, s + 2] := by
  have hsq : (s + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hs
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [errA₁_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero,
      Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_zero];
     field_simp [hsq]; ring)

/-- Closed form `H₁(s) = [[2 + 2 / (s + 1)²]]` for the spectral factor of System 1. -/
theorem errSys₁_spectralFactor_eval (s : ℂ) (hs : s + 1 ≠ 0) :
    transferFun errA₁ errB₁ errL₁ errM₁ s = !![2 + 2 / (s + 1) ^ 2] := by
  rw [transferFun_eq, errSys₁_resolvent_eq s hs]
  ext i j; fin_cases i; fin_cases j
  simp [errB₁_def, errL₁_def, errM₁_def, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- System 1 is strictly positive real: `Φ₁(iω) = |2 + 2/(1+iω)²|² > 0` for all `ω : ℝ`. -/
theorem errSys₁_isStrictlyPositiveReal : IsStrictlyPositiveReal errA₁ errB₁ errC₁ errD₁ := by
  rw [isStrictlyPositiveReal_iff]
  intro ω
  set z : ℂ := I * (ω : ℂ)
  have hz_ne : z + 1 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp [z] at hre
  have hnz_ne : -z + 1 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp [z] at hre
  have hfac := spectralFactor_mul_eq_popovFun errSys₁_isSpectralFactor
    (isUnit_resolvent_of_isHurwitzStable errA₁_isHurwitzStable (s := z) (by simp [z]))
    (isUnit_resolvent_of_isHurwitzStable errA₁_isHurwitzStable (s := -z) (by simp [z]))
  rw [← hfac, errSys₁_spectralFactor_eval z hz_ne, errSys₁_spectralFactor_eval (-z) hnz_ne]
  set c : ℂ := (2 : ℂ) + 2 / (z + 1) ^ 2
  have hconj : (2 : ℂ) + 2 / (-z + 1) ^ 2 = star c := by
    simp [c, z, div_eq_mul_inv]
  have hne : c ≠ 0 := by
    intro h0
    have h1 : (2 : ℂ) * (z + 1) ^ 2 + 2 = 0 := by
      have hm := congrArg (· * (z + 1) ^ 2) h0
      dsimp only [c] at hm
      rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hz_ne), zero_mul] at hm
      exact hm
    have him := congrArg Complex.im h1
    have hre := congrArg Complex.re h1
    simp [z, sq] at him hre
    have hω0 : ω = 0 := by nlinarith
    subst hω0; norm_num at hre
  rw [hconj, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Matrix.IsHermitian]
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i; exact h0)
    have hval : star v ⬝ᵥ (((!![star c])ᵀ * !![c]) *ᵥ v) =
        star (c * v 0) * (c * v 0) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        Pi.star_apply, star_mul']
      ring
    rw [hval, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.lt_def]
    have hp : (0 : ℝ) < ‖c * v 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero hne hv0))
    exact ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; exact hp,
      by simp only [Complex.zero_im, Complex.ofReal_im]⟩

/-- **Erratum 1 (`BreU21.tex`, eq. (2.10b) line 372 vs. eq. (2.11) line 381, line 442, line 588)**:
With `L' = -errL₁`, `(I₂, L', errM₁)` satisfies the paper's printed Lur'e equations (2.10a)-(2.10c)
with `X B - Cᵀ = L'ᵀ M`, yet violates (i) the KYP factorization `W(X) = [L' M]ᵀ [L' M]`, (ii) the
dual Lur'e duality `(X⁻¹, X⁻¹ L'ᵀ, Mᵀ)` of line 442, and (iii) the Popov spectral factorization
`H'(-s)ᵀ H'(s) = Φ(s)` at `s = 0`. -/
theorem erratum_lure_2_8b_sign :
    let L' : Matrix (Fin 1) (Fin 2) ℝ := -errL₁
    (-errA₁ᵀ * 1 - 1 * errA₁ = L'ᵀ * L' ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * errB₁ - errC₁ᵀ = L'ᵀ * errM₁ ∧
      errD₁ + errD₁ᵀ = errM₁ᵀ * errM₁) ∧
    kypMatrix errA₁ errB₁ errC₁ errD₁ 1 ≠
      Matrix.fromBlocks (L'ᵀ * L') (L'ᵀ * errM₁) (errM₁ᵀ * L') (errM₁ᵀ * errM₁) ∧
    ¬ IsDualLureSolution errA₁ errB₁ errC₁ errD₁ (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
        ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * L'ᵀ) errM₁ᵀ ∧
    (transferFun errA₁ errB₁ L' errM₁ 0)ᵀ * transferFun errA₁ errB₁ L' errM₁ 0 ≠
      popovFun errA₁ errB₁ errC₁ errD₁ 0 := by
  intro L'
  have hinv1 : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [L', errA₁_def, errL₁_def, Matrix.mul_apply]; norm_num
  · rw [Matrix.one_mul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L', errB₁_def, errC₁_def, errL₁_def, errM₁_def, Matrix.mul_apply]; norm_num
  · ext i j; fin_cases i; fin_cases j
    simp [errD₁_def, errM₁_def, Matrix.mul_apply]; norm_num
  · intro heq
    have h00 := congrFun (congrFun heq (Sum.inl 0)) (Sum.inr 0)
    simp [L', errB₁_def, errC₁_def, errL₁_def, errM₁_def, Matrix.mul_apply] at h00
    norm_num at h00
  · rw [isDualLureSolution_iff, hinv1]
    rintro ⟨_, _, h2, _⟩
    have h00 := congrFun (congrFun h2 0) 0
    simp [L', errB₁_def, errC₁_def, errL₁_def, errM₁_def, Matrix.mul_apply] at h00
    norm_num at h00
  · have hres0 : ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - errA₁.map Complex.ofReal)⁻¹ =
        !![0, 1; -1, 2] := by
      simpa using errSys₁_resolvent_eq 0 (by norm_num)
    have hH'0 : transferFun errA₁ errB₁ L' errM₁ 0 = 0 := by
      rw [transferFun_eq, hres0]
      ext i j; fin_cases i; fin_cases j
      simp [L', errB₁_def, errL₁_def, errM₁_def, Matrix.mul_apply, Fin.sum_univ_two]
    have hpop0 : popovFun errA₁ errB₁ errC₁ errD₁ 0 = !![(16 : ℂ)] := by
      have hfac := spectralFactor_mul_eq_popovFun errSys₁_isSpectralFactor
        (isUnit_resolvent_of_isHurwitzStable errA₁_isHurwitzStable (s := 0) (by simp))
        (isUnit_resolvent_of_isHurwitzStable errA₁_isHurwitzStable (s := -0) (by simp))
      rw [← hfac, neg_zero, errSys₁_spectralFactor_eval 0 (by norm_num)]
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; norm_num
    intro heq
    rw [hH'0, hpop0] at heq
    have h00 := congrFun (congrFun heq 0) 0
    simp at h00

/-- **Erratum 3 (`BreU21.tex`, eq. (2.14b) line 447)**: On the minimal, Hurwitz-stable, strictly
positive real System 1 (`D + Dᵀ > 0`), no symmetric positive definite matrix `Y` satisfies the
paper's printed dual positive real ARE `A Y + Yᵀ A + (B - Y Cᵀ)(D + Dᵀ)⁻¹(Bᵀ - C Y) = 0`
(whereas `Y = I₂` solves the repaired equation `IsDualPositiveRealARE`). -/
theorem erratum_dual_are_2_12b_no_posDef_solution :
    ∀ Y : Matrix (Fin 2) (Fin 2) ℝ, Y.PosDef →
      errA₁ * Y + Yᵀ * errA₁ +
        (errB₁ - Y * errC₁ᵀ) * (errD₁ + errD₁ᵀ)⁻¹ * (errB₁ᵀ - errC₁ * Y) ≠ 0 := by
  intro Y hY hzero
  have hYsymm : Yᵀ = Y := hY.isHermitian.isSymm.eq
  have hDinv_symm : ((errD₁ + errD₁ᵀ)⁻¹)ᵀ = (errD₁ + errD₁ᵀ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  set Q := (errB₁ - Y * errC₁ᵀ) * (errD₁ + errD₁ᵀ)⁻¹ * (errB₁ᵀ - errC₁ * Y)
  have hQsymm : Qᵀ = Q := by
    simp only [Q, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_transpose,
      hYsymm, hDinv_symm, Matrix.mul_assoc]
  have h01 := congrFun (congrFun hzero 0) 1
  have h10 := congrFun (congrFun hzero 1) 0
  have hQeq : Q 0 1 = Q 1 0 := by
    have := congrFun (congrFun hQsymm 1) 0; simpa using this
  have hY01 : Y 1 0 = Y 0 1 := by
    have := congrFun (congrFun hYsymm 0) 1; simpa using this
  have hY00 : 0 < Y 0 0 := by
    have h := hY.dotProduct_mulVec_pos (x := ![1, 0]) (by
      intro h; have := congrFun h 0; simp at this)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  have hY11 : 0 < Y 1 1 := by
    have h := hY.dotProduct_mulVec_pos (x := ![0, 1]) (by
      intro h; have := congrFun h 1; simp at this)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  rw [hYsymm] at h01 h10
  simp only [errA₁_def, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.zero_apply] at h01 h10
  linarith

/-- **Erratum 5 (`BreU21.tex`, Theorem 3.1 proof lines 624–625)**: On the minimal, Hurwitz-stable,
strictly positive real System 1 (`Σ̃ = Σ₁`, `H̃ = H₁`), at `s = i` the true Popov difference is
`Φ₁(i) - Φ₁(i) = 0`, whereas both printed expressions `H₁(-i)ᵀ H₁(i) - H₁(-i)ᵀ H₁(-i)` and
`H₁(-i)ᵀ (H₁(i) - H₁(-i)) + (H₁(-i)ᵀ - H₁(-i)ᵀ) H₁(i)` equal `[[2 - 4i]] ≠ 0`. -/
theorem erratum_thm31_proof_sign :
    let H := transferFun errA₁ errB₁ errL₁ errM₁
    let Φ := popovFun errA₁ errB₁ errC₁ errD₁
    Φ I - Φ I ≠ (H (-I))ᵀ * H I - (H (-I))ᵀ * H (-I) ∧
      Φ I - Φ I ≠ (H (-I))ᵀ * (H I - H (-I)) + ((H (-I))ᵀ - (H (-I))ᵀ) * H I := by
  intro H Φ
  have hHI : H I = !![(2 : ℂ) - I] := by
    dsimp only [H]
    rw [errSys₁_spectralFactor_eval I (by intro h; have := congrArg Complex.re h; simp at this)]
    ext i j; fin_cases i; fin_cases j
    have hsq : (I + 1 : ℂ) ^ 2 = 2 * I := by ring_nf; rw [Complex.I_sq]; ring
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, hsq]
    have h2I : (2 : ℂ) * I ≠ 0 := by simp
    field_simp [h2I]; ring_nf; rw [Complex.I_sq]; ring
  have hHmI : H (-I) = !![(2 : ℂ) + I] := by
    dsimp only [H]
    rw [errSys₁_spectralFactor_eval (-I) (by intro h; have := congrArg Complex.re h; simp at this)]
    ext i j; fin_cases i; fin_cases j
    have hsq : (-I + 1 : ℂ) ^ 2 = -2 * I := by ring_nf; rw [Complex.I_sq]; ring
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, hsq]
    have h2I : (-2 : ℂ) * I ≠ 0 := by simp
    field_simp [h2I]; ring_nf; rw [Complex.I_sq]; ring
  have hneq : (0 : Matrix (Fin 1) (Fin 1) ℂ) ≠
      (!![(2 : ℂ) + I])ᵀ * !![(2 : ℂ) - I] - (!![(2 : ℂ) + I])ᵀ * !![(2 : ℂ) + I] := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [Matrix.zero_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one] at h00
    have hre := congrArg Complex.re h00
    simp at hre
    norm_num at hre
  refine ⟨?_, ?_⟩
  · simpa [sub_self, hHI, hHmI] using hneq
  · rw [sub_self, sub_self, Matrix.zero_mul, add_zero, hHI, hHmI, Matrix.mul_sub]
    exact hneq

end WitnessSystem1

/-! ### 2. Singular Minimal Passive System (`D = 0`, `m = n = 2`) -/

section WitnessSystem2

/-- Hurwitz-stable state matrix `[[-2, 1], [-1, -2]]`. -/
def errA₂ : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1; -1, -2]

/-- Input matrix `I₂`. -/
def errB₂ : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Output matrix `2 I₂`. -/
def errC₂ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1

/-- Singular feedthrough matrix `D = 0`. -/
def errD₂ : Matrix (Fin 2) (Fin 2) ℝ := 0

private lemma errA₂_def : errA₂ = !![-2, 1; -1, -2] := by rfl
private lemma errB₂_def : errB₂ = 1 := by rfl
private lemma errC₂_def : errC₂ = (2 : ℝ) • 1 := by rfl
private lemma errD₂_def : errD₂ = 0 := by rfl

/-- `errA₂` is Hurwitz stable (trace `-4 < 0`, determinant `5 > 0`). -/
theorem errA₂_isHurwitzStable : errA₂.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  simp only [errA₂_def, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- `(errA₂, errB₂, errC₂)` is minimal. -/
theorem errSys₂_isMinimal : IsMinimal errA₂ errB₂ errC₂ := by
  rw [isMinimal_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, eq_top_iff]
    intro v _
    have hv : v = (errA₂ ^ 0 * errB₂) *ᵥ v := by simp [errB₂_def]
    rw [hv]
    exact Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by decide) v
  · rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := hx 0
    simp only [pow_zero, Matrix.mul_one, errC₂_def, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
    ext i
    have hi := congrFun h0 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    simp only [Pi.zero_apply]
    linarith

/-- System 2 is passive (and positive real, with `X = 2 I₂` solving `W(X) ≥ 0`) and singular. -/
theorem errSys₂_passive_and_singular :
    errD₂ + errD₂ᵀ = 0 ∧
      (kypMatrix errA₂ errB₂ errC₂ errD₂ ((2 : ℝ) • 1)).PosSemidef ∧
      IsPositiveReal errA₂ errB₂ errC₂ errD₂ ∧
      IsPassive errA₂ errB₂ errC₂ errD₂ := by
  have hD0 : errD₂ + errD₂ᵀ = 0 := by simp [errD₂_def]
  have hkyp : (kypMatrix errA₂ errB₂ errC₂ errD₂ ((2 : ℝ) • 1)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hsymm : (kypMatrix errA₂ errB₂ errC₂ errD₂ ((2 : ℝ) • 1)).IsSymm :=
      kypMatrix_isSymm _ _ _ _ (Matrix.isSymm_one.smul (2 : ℝ))
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, fun v ↦ ?_⟩
    rw [star_trivial]
    have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (_ | _) <;> rfl
    rw [hv, dotProduct_kypMatrix_mulVec _ _ _ _ (Matrix.isSymm_one.smul (2 : ℝ))]
    simp [errA₂_def, errB₂_def, errC₂_def, errD₂_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inl 1))]
  have htfae := tfae_positiveReal_passive_pH_kyp errA₂_isHurwitzStable errSys₂_isMinimal errD₂
  have h4 : ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
      X.PosDef ∧ (kypMatrix errA₂ errB₂ errC₂ errD₂ X).PosSemidef :=
    ⟨(2 : ℝ) • 1, Matrix.PosDef.one.smul (by norm_num), hkyp⟩
  exact ⟨hD0, hkyp, (htfae.out 1 4).mpr h4, (htfae.out 2 4).mpr h4⟩

/-- **Erratum 2 (`BreU21.tex`, singular perturbed ARE line 412)**: For `ε = 1 / 4 > 0` on the
minimal, Hurwitz-stable, passive singular System 2 (`D = 0`, `m = n = 2`), (i) `X_ε = I₂ > 0`
solves the repaired perturbed ARE with `D_ε = (ε / 2) I₂`, whereas (ii) NO symmetric positive
definite matrix `X_ε` solves the paper's printed equation
`-Aᵀ X_ε - X_ε A - (Cᵀ - X_ε B)(D + Dᵀ + ε I₂)⁻¹(C - Bᵀ C) = 0`. -/
theorem erratum_singular_perturbed_are :
    IsPositiveRealARE errA₂ errB₂ errC₂ (errD₂ + ((1 / 4 : ℝ) / 2) • 1) 1 ∧
      ∀ Xε : Matrix (Fin 2) (Fin 2) ℝ, Xε.PosDef →
        -errA₂ᵀ * Xε - Xε * errA₂ -
          (errC₂ᵀ - Xε * errB₂) * (errD₂ + errD₂ᵀ + (1 / 4 : ℝ) • 1)⁻¹ *
            (errC₂ - errB₂ᵀ * errC₂) ≠ 0 := by
  constructor
  · have hDinv : ((errD₂ + ((1 / 4 : ℝ) / 2) • 1) + (errD₂ + ((1 / 4 : ℝ) / 2) • 1)ᵀ)⁻¹ =
        (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [errD₂_def, Matrix.mul_apply, Fin.sum_univ_two]
    rw [isPositiveRealARE_iff]
    refine ⟨Matrix.isSymm_one, ?_⟩
    rw [hDinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [errA₂_def, errB₂_def, errC₂_def, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.vecHead, Matrix.vecTail, Function.swap] <;> norm_num
  · intro Xε hXε hzero
    have hCB : errC₂ - errB₂ᵀ * errC₂ = 0 := by
      simp [errB₂_def, errC₂_def]
    rw [hCB, Matrix.mul_zero, sub_zero] at hzero
    have hX00 : 0 < Xε 0 0 := by
      have h := hXε.dotProduct_mulVec_pos (x := ![1, 0]) (by
        intro h; have := congrFun h 0; simp at this)
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
    have hX11 : 0 < Xε 1 1 := by
      have h := hXε.dotProduct_mulVec_pos (x := ![0, 1]) (by
        intro h; have := congrFun h 1; simp at this)
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
    have hXsymm : Xε 1 0 = Xε 0 1 := by
      have := congrFun (congrFun hXε.isHermitian.isSymm.eq 0) 1; simpa using this
    have h00 := congrFun (congrFun hzero 0) 0
    have h11 := congrFun (congrFun hzero 1) 1
    simp only [errA₂_def, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.zero_apply] at h00 h11
    linarith

end WitnessSystem2

/-! ### 3. Full-Rank KYP Solution Violating `k ≤ n` (`BreU21.tex:579`) -/

section WitnessSystem3

/-- Diagonal Hurwitz-stable state matrix `[[-1, 0], [0, -2]]`. -/
def errA₃ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -2]

/-- Input matrix `[[1], [1]]`. -/
def errB₃ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]

/-- Output matrix `[[1, 1]]`. -/
def errC₃ : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]

/-- Feedthrough matrix `[[1]]`. -/
def errD₃ : Matrix (Fin 1) (Fin 1) ℝ := !![1]

private lemma errA₃_def : errA₃ = !![-1, 0; 0, -2] := by rfl
private lemma errB₃_def : errB₃ = !![1; 1] := by rfl
private lemma errC₃_def : errC₃ = !![1, 1] := by rfl
private lemma errD₃_def : errD₃ = !![1] := by rfl

/-- `errA₃` is Hurwitz stable (eigenvalues `-1, -2`). -/
theorem errA₃_isHurwitzStable : errA₃.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  simp only [errA₃_def, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- `(errA₃, errB₃, errC₃)` is minimal. -/
theorem errSys₃_isMinimal : IsMinimal errA₃ errB₃ errC₃ := by
  rw [isMinimal_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, eq_top_iff]
    intro v _
    have hcomb : v = (errA₃ ^ 0 * errB₃) *ᵥ ![2 * v 0 - v 1] +
        (errA₃ ^ 1 * errB₃) *ᵥ ![v 0 - v 1] := by
      ext i; fin_cases i <;> simp [errA₃_def, errB₃_def] <;> ring
    rw [hcomb]
    exact Submodule.add_mem _
      (Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by decide) _)
      (Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by decide) _)
  · rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := congrFun (hx 0) 0
    have h1 := congrFun (hx 1) 0
    rw [pow_zero, Matrix.mul_one] at h0
    rw [pow_one] at h1
    simp only [errA₃_def, errC₃_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply, Pi.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    ext i; fin_cases i <;> (simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one]; linarith)

/-- `W(I₂)` for System 3 is diagonal `diag(2, 4, 2)` and strictly positive definite. -/
theorem errSys₃_kyp_posDef : (kypMatrix errA₃ errB₃ errC₃ errD₃ 1).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (kypMatrix_isSymm _ _ _ _ Matrix.isSymm_one),
    fun v hv ↦ ?_⟩
  rw [star_trivial]
  have hv_eq : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (_ | _) <;> rfl
  rw [hv_eq, dotProduct_kypMatrix_mulVec _ _ _ _ Matrix.isSymm_one]
  suffices h : 0 < 2 * v (Sum.inl 0) ^ 2 + 4 * v (Sum.inl 1) ^ 2 + 2 * v (Sum.inr 0) ^ 2 by
    convert h using 1
    simp [errA₃_def, errB₃_def, errC₃_def, errD₃_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  have hne : v (Sum.inl 0) ≠ 0 ∨ v (Sum.inl 1) ≠ 0 ∨ v (Sum.inr 0) ≠ 0 := by
    by_contra h
    push Not at h
    apply hv; ext x
    rcases x with i | j
    · fin_cases i
      · exact h.1
      · exact h.2.1
    · fin_cases j; exact h.2.2
  rcases hne with h0 | h1 | h2
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v (Sum.inl 1)), sq_nonneg (v (Sum.inr 0))]
  · nlinarith [sq_nonneg (v (Sum.inl 0)), sq_pos_of_ne_zero h1, sq_nonneg (v (Sum.inr 0))]
  · nlinarith [sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inl 1)), sq_pos_of_ne_zero h2]

/-- **Erratum 4 (`BreU21.tex`, Section 3 line 579)**: For the minimal, Hurwitz-stable, passive
System 3 (`n = 2`, `m = 1`), `X = I₂` solves `W(X) ≥ 0` with `rank(W(I₂)) = 3 > 2`, so no
spectral factorization `W(I₂) = [L M]ᵀ [L M]` exists with row dimension `k ≤ n = 2` (the sharp
upper bound is `k = rank(W(X)) ≤ n + m = 3`). -/
theorem erratum_spectral_factor_row_bound :
    (kypMatrix errA₃ errB₃ errC₃ errD₃ 1).PosDef ∧
      ∀ (k : ℕ), k ≤ 2 →
        ¬ ∃ (L : Matrix (Fin k) (Fin 2) ℝ) (M : Matrix (Fin k) (Fin 1) ℝ),
          IsSpectralFactor errA₃ errB₃ errC₃ errD₃ 1 L M := by
  refine ⟨errSys₃_kyp_posDef, fun k hk ⟨L, M, hSF⟩ ↦ ?_⟩
  have hW := (isSpectralFactor_iff.mp hSF).2
  have hfac : kypMatrix errA₃ errB₃ errC₃ errD₃ 1 =
      (Matrix.fromCols L M)ᵀ * Matrix.fromCols L M := by
    rw [hW, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols]
  have hinj : Function.Injective (Matrix.fromCols L M).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hpos := errSys₃_kyp_posDef.dotProduct_mulVec_pos hne
    have h0 : Matrix.fromCols L M *ᵥ v = 0 := hv
    rw [hfac, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Module.finrank_pi] at hle
  have hcard : Fintype.card (Fin 2 ⊕ Fin 1) = 3 := by decide
  rw [hcard, Fintype.card_fin] at hle
  omega

end WitnessSystem3

/-! ### 4. Remark 3 State-Space Transformation (`BreU21.tex:667`) -/

section WitnessSystem4

/-- Hurwitz-stable state matrix `[[-1, 0], [0, -2]]`. -/
def errA₄ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -2]

/-- Input matrix `[[1], [1]]`. -/
def errB₄ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]

/-- Output matrix `[[6, 4]]`. -/
def errC₄ : Matrix (Fin 1) (Fin 2) ℝ := !![6, 4]

/-- Feedthrough matrix `[[1]]`. -/
def errD₄ : Matrix (Fin 1) (Fin 1) ℝ := !![1]

/-- Upper-triangular Cholesky factor `T = [[2, 1], [0, 1]]` of `X̃ = Tᵀ T = [[4, 2], [2, 2]]`. -/
def errT₄ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 1]

private lemma errA₄_def : errA₄ = !![-1, 0; 0, -2] := by rfl
private lemma errB₄_def : errB₄ = !![1; 1] := by rfl
private lemma errC₄_def : errC₄ = !![6, 4] := by rfl
private lemma errD₄_def : errD₄ = !![1] := by rfl
private lemma errT₄_def : errT₄ = !![2, 1; 0, 1] := by rfl

/-- `errA₄` is Hurwitz stable (eigenvalues `-1, -2`). -/
theorem errA₄_isHurwitzStable : errA₄.IsHurwitzStable := errA₃_isHurwitzStable

/-- `(errA₄, errB₄, errC₄)` is minimal. -/
theorem errSys₄_isMinimal : IsMinimal errA₄ errB₄ errC₄ := by
  rw [isMinimal_iff]
  refine ⟨(isMinimal_iff.mp errSys₃_isMinimal).1, ?_⟩
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 := congrFun (hx 0) 0
  have h1 := congrFun (hx 1) 0
  rw [pow_zero, Matrix.mul_one] at h0
  rw [pow_one] at h1
  simp only [errA₄_def, errC₄_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.mul_apply, Pi.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  ext i; fin_cases i <;> (simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one]; linarith)

/-- `X̃ = Tᵀ T = [[4, 2], [2, 2]] > 0` solves the KYP inequality `W(X̃) ≥ 0` for System 4. -/
theorem errSys₄_kyp_posSemidef :
    (errT₄ᵀ * errT₄).PosDef ∧ (kypMatrix errA₄ errB₄ errC₄ errD₄ (errT₄ᵀ * errT₄)).PosSemidef := by
  have hX_eq : errT₄ᵀ * errT₄ = !![4, 2; 2, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [errT₄_def, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hX_pd : (errT₄ᵀ * errT₄).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec, hX_eq]
    refine ⟨by rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp,
      fun v hv ↦ ?_⟩
    rw [star_trivial]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv; ext i; fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 0 + v 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (2 * v 0 + v 1)]
  refine ⟨hX_pd, ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr
    (kypMatrix_isSymm _ _ _ _ hX_pd.isHermitian.isSymm), fun v ↦ ?_⟩
  rw [star_trivial]
  have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (_ | _) <;> rfl
  rw [hv, dotProduct_kypMatrix_mulVec _ _ _ _ hX_pd.isHermitian.isSymm, hX_eq]
  simp [errA₄_def, errB₄_def, errC₄_def, errD₄_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  nlinarith [sq_nonneg (2 * v (Sum.inl 0) + 3 / 2 * v (Sum.inl 1)),
    sq_nonneg (v (Sum.inl 1)), sq_nonneg (v (Sum.inr 0))]

/-- **Erratum 6 (`BreU21.tex`, Section 3 Remark 3 line 667)**: On the minimal, Hurwitz-stable,
passive System 4 with upper-triangular Cholesky factor `T = [[2, 1], [0, 1]]` of
`X̃ = Tᵀ T = [[4, 2], [2, 2]]`, the paper's printed transformation `Ã_T = T⁻¹ Ã Tᵀ`,
`B̃_T = T⁻¹ B̃`, `C̃_T = C̃ Tᵀ` fails BOTH transfer-function preservation
(`G̃_T(1) = [[5]] ≠ [[16/3]] = G̃(1)`) AND the identity KYP inequality
`¬ (W_T(I₂)).PosSemidef`. -/
theorem erratum_remark3_state_transform :
    let AT := errT₄⁻¹ * errA₄ * errT₄ᵀ
    let BT := errT₄⁻¹ * errB₄
    let CT := errC₄ * errT₄ᵀ
    transferFun AT BT CT errD₄ 1 ≠ transferFun errA₄ errB₄ errC₄ errD₄ 1 ∧
      ¬ (kypMatrix AT BT CT errD₄ 1).PosSemidef := by
  intro AT BT CT
  have hTinv : errT₄⁻¹ = !![(1 / 2 : ℝ), -(1 / 2); 0, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [errT₄_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hAT : AT = !![(0 : ℝ), 1; -2, -2] := by
    dsimp only [AT]; rw [hTinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [errA₄_def, errT₄_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hBT : BT = !![(0 : ℝ); 1] := by
    dsimp only [BT]; rw [hTinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [errB₄_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hCT : CT = !![(16 : ℝ), 4] := by
    dsimp only [CT]
    ext i j; fin_cases i; fin_cases j <;>
      simp [errC₄_def, errT₄_def, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  constructor
  · have hA4inv : ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - errA₄.map Complex.ofReal)⁻¹ =
        !![(1 / 2 : ℂ), 0; 0, 1 / 3] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [errA₄_def, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hATinv : ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - AT.map Complex.ofReal)⁻¹ =
        !![(3 / 5 : ℂ), 1 / 5; -2 / 5, 1 / 5] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hAT]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    rw [transferFun_eq, transferFun_eq, hA4inv, hATinv, hBT, hCT] at h00
    simp only [errB₄_def, errC₄_def, errD₄_def, Matrix.add_apply, Matrix.mul_apply,
      Matrix.map_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00
    have hre := congrArg Complex.re h00
    norm_num at hre
  · intro hpsd
    have hnn := hpsd.dotProduct_mulVec_nonneg (Sum.elim ![3, -1] ![0])
    rw [star_trivial, dotProduct_kypMatrix_mulVec _ _ _ _ Matrix.isSymm_one, hAT] at hnn
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hnn
    norm_num at hnn

end WitnessSystem4

/-! ### 5. Remark 3.5 Dual Popov Factorization Sign (`BreU21.tex:776–782`) -/

section WitnessSystem5

/-- State matrix `-errA₁ᵀ` of System 5 (whose dual is System 1). -/
def errA₅ : Matrix (Fin 2) (Fin 2) ℝ := -errA₁ᵀ
/-- Input matrix `errC₁ᵀ` of System 5. -/
def errB₅ : Matrix (Fin 2) (Fin 1) ℝ := errC₁ᵀ
/-- Output matrix `-errB₁ᵀ` of System 5. -/
def errC₅ : Matrix (Fin 1) (Fin 2) ℝ := -errB₁ᵀ
/-- Feedthrough matrix `errD₁ᵀ` of System 5. -/
def errD₅ : Matrix (Fin 1) (Fin 1) ℝ := errD₁ᵀ

private lemma errA₅_def : errA₅ = -errA₁ᵀ := by rfl
private lemma errB₅_def : errB₅ = errC₁ᵀ := by rfl
private lemma errC₅_def : errC₅ = -errB₁ᵀ := by rfl
private lemma errD₅_def : errD₅ = errD₁ᵀ := by rfl

/-- The dual of System 5 is literally System 1, so `W_d(I₂) ≥ 0` and the dual system is minimal,
Hurwitz stable, and passive. -/
theorem errSys₅_dual_is_errSys₁ :
    -errA₅ᵀ = errA₁ ∧ -errC₅ᵀ = errB₁ ∧ errB₅ᵀ = errC₁ ∧ errD₅ᵀ = errD₁ ∧
      (dualKypMatrix errA₅ errB₅ errC₅ errD₅ 1).PosSemidef := by
  have h1 : -errA₅ᵀ = errA₁ := by simp [errA₅_def]
  have h2 : -errC₅ᵀ = errB₁ := by simp [errC₅_def]
  have h3 : errB₅ᵀ = errC₁ := by simp [errB₅_def]
  have h4 : errD₅ᵀ = errD₁ := by simp [errD₅_def]
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [dualKypMatrix_eq_kypMatrix, h1, h2, h3, h4]
  exact kypMatrix_posSemidef_of_isLureSolution errSys₁_isLureSolution

/-- **Erratum 7 (`BreU21.tex`, Section 3 Remark 3.5 lines 776–782)**: On System 5 (whose dual is
the minimal, Hurwitz-stable, strictly positive real System 1, with `X_d = I₂ > 0` solving
`W_d(X_d) ≥ 0`), at `s = 2` (and at `s = i`) both `(±s) I₂ + A₅ᵀ` are invertible, yet the paper's
printed dual Popov factorization using `(s I₂ + A₅ᵀ)⁻¹ (-C₅ᵀ)` on both sides disagrees with
`Φ₅(s)` (whereas the repaired factorization `dual_popovFun_eq_dualKyp_quad` holds). -/
theorem erratum_remark36_dual_popov_sign :
    let F := fun s : ℂ ↦
      Matrix.fromRows
        ((s • (1 : Matrix (Fin 2) (Fin 2) ℂ) + errA₅ᵀ.map Complex.ofReal)⁻¹ *
          (-errC₅ᵀ).map Complex.ofReal)
        (1 : Matrix (Fin 1) (Fin 1) ℂ)
    popovFun errA₅ errB₅ errC₅ errD₅ 2 ≠
        (F 2)ᵀ * (dualKypMatrix errA₅ errB₅ errC₅ errD₅ 1).map Complex.ofReal * F 2 ∧
      popovFun errA₅ errB₅ errC₅ errD₅ I ≠
        (F I)ᵀ * (dualKypMatrix errA₅ errB₅ errC₅ errD₅ 1).map Complex.ofReal * F I := by
  intro F
  have hdual := errSys₅_dual_is_errSys₁
  have hWd : dualKypMatrix errA₅ errB₅ errC₅ errD₅ 1 =
      Matrix.fromBlocks (errL₁ᵀ * errL₁) (errL₁ᵀ * errM₁) (errM₁ᵀ * errL₁) (errM₁ᵀ * errM₁) := by
    rw [dualKypMatrix_eq_kypMatrix, hdual.1, hdual.2.1, hdual.2.2.1, hdual.2.2.2.1]
    exact (isSpectralFactor_iff.mp errSys₁_isSpectralFactor).2
  set LM : Matrix (Fin 1) (Fin 2 ⊕ Fin 1) ℂ :=
    Matrix.fromCols (errL₁.map Complex.ofReal) (errM₁.map Complex.ofReal)
  have hfac_eq : (dualKypMatrix errA₅ errB₅ errC₅ errD₅ 1).map Complex.ofReal = LMᵀ * LM := by
    rw [hWd, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols]
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply]
  have hprod : ∀ z : ℂ, LM * F z = transferFun errA₁ errB₁ errL₁ errM₁ z := fun z ↦ by
    have hsub : z • (1 : Matrix (Fin 2) (Fin 2) ℂ) + errA₅ᵀ.map Complex.ofReal =
        z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - errA₁.map Complex.ofReal := by
      have : errA₅ᵀ = -errA₁ := by simp [errA₅_def]
      rw [this]; ext i j; simp [sub_eq_add_neg]
    dsimp only [LM, F]
    rw [hsub, hdual.2.1, transferFun_eq, Matrix.fromCols_mul_fromRows, Matrix.mul_one,
      Matrix.mul_assoc]
  have hquad : ∀ s : ℂ,
      (F s)ᵀ * (dualKypMatrix errA₅ errB₅ errC₅ errD₅ 1).map Complex.ofReal * F s =
        (transferFun errA₁ errB₁ errL₁ errM₁ s)ᵀ * transferFun errA₁ errB₁ errL₁ errM₁ s := by
    intro s
    calc (F s)ᵀ * (dualKypMatrix errA₅ errB₅ errC₅ errD₅ 1).map Complex.ofReal * F s
        = ((F s)ᵀ * LMᵀ) * (LM * F s) := by rw [hfac_eq]; simp only [Matrix.mul_assoc]
      _ = (LM * F s)ᵀ * (LM * F s) := by rw [Matrix.transpose_mul]
      _ = (transferFun errA₁ errB₁ errL₁ errM₁ s)ᵀ * transferFun errA₁ errB₁ errL₁ errM₁ s := by
          rw [hprod s]
  have hpop_eq : ∀ s : ℂ, s + 1 ≠ 0 → -s + 1 ≠ 0 →
      popovFun errA₅ errB₅ errC₅ errD₅ s =
        (transferFun errA₁ errB₁ errL₁ errM₁ (-s))ᵀ *
          transferFun errA₁ errB₁ errL₁ errM₁ s := by
    intro s hs hns
    have hu : IsUnit (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) + errA₅ᵀ.map Complex.ofReal) := by
      have : errA₅ᵀ = -errA₁ := by simp [errA₅_def]
      rw [this]
      have h1 : s • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (-errA₁).map Complex.ofReal =
          s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - errA₁.map Complex.ofReal := by
        ext i j; simp [sub_eq_add_neg]
      rw [h1, Matrix.isUnit_iff_isUnit_det]
      have hdet : (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - errA₁.map Complex.ofReal).det =
          (s + 1) ^ 2 := by
        simp [errA₁_def, Matrix.det_fin_two]; ring
      rw [hdet]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hs)
    have hnu : IsUnit ((-s) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + errA₅ᵀ.map Complex.ofReal) := by
      have : errA₅ᵀ = -errA₁ := by simp [errA₅_def]
      rw [this]
      have h1 : (-s) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (-errA₁).map Complex.ofReal =
          (-s) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - errA₁.map Complex.ofReal := by
        ext i j; simp [sub_eq_add_neg]
      rw [h1, Matrix.isUnit_iff_isUnit_det]
      have hdet : ((-s) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - errA₁.map Complex.ofReal).det =
          (-s + 1) ^ 2 := by
        simp [errA₁_def, Matrix.det_fin_two]; ring
      rw [hdet]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hns)
    rw [dual_popovFun_eq_dualKyp_quad errA₅ errB₅ errC₅ errD₅ 1 hu hnu]
    change (F (-s))ᵀ * (dualKypMatrix errA₅ errB₅ errC₅ errD₅ 1).map Complex.ofReal * F s = _
    calc (F (-s))ᵀ * (dualKypMatrix errA₅ errB₅ errC₅ errD₅ 1).map Complex.ofReal * F s
        = ((F (-s))ᵀ * LMᵀ) * (LM * F s) := by rw [hfac_eq]; simp only [Matrix.mul_assoc]
      _ = (LM * F (-s))ᵀ * (LM * F s) := by rw [Matrix.transpose_mul]
      _ = (transferFun errA₁ errB₁ errL₁ errM₁ (-s))ᵀ * transferFun errA₁ errB₁ errL₁ errM₁ s := by
          rw [hprod (-s), hprod s]
  constructor
  · rw [hpop_eq 2 (by norm_num) (by norm_num), hquad 2,
      errSys₁_spectralFactor_eval 2 (by norm_num), errSys₁_spectralFactor_eval (-2) (by norm_num)]
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one] at h00
    have hre := congrArg Complex.re h00
    norm_num at hre
  · have hI1 : (I + 1 : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
    have hmI1 : (-I + 1 : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
    rw [hpop_eq I hI1 hmI1, hquad I, errSys₁_spectralFactor_eval I hI1,
      errSys₁_spectralFactor_eval (-I) hmI1]
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one] at h00
    have hsq1 : (I + 1 : ℂ) ^ 2 = 2 * I := by ring_nf; rw [Complex.I_sq]; ring
    have hsq2 : (-I + 1 : ℂ) ^ 2 = -2 * I := by ring_nf; rw [Complex.I_sq]; ring
    rw [hsq1, hsq2] at h00
    have hval1 : (2 : ℂ) + 2 / (2 * I) = 2 - I := by
      have h2I : (2 : ℂ) * I ≠ 0 := by simp
      field_simp [h2I]; ring_nf; rw [Complex.I_sq]; ring
    have hval2 : (2 : ℂ) + 2 / (-2 * I) = 2 + I := by
      have h2I : (-2 : ℂ) * I ≠ 0 := by simp
      field_simp [h2I]; ring_nf; rw [Complex.I_sq]; ring
    rw [hval1, hval2] at h00
    have him := congrArg Complex.im h00
    simp at him
    norm_num at him

end WitnessSystem5

/-! ### 6. Möbius Transform Invertibility Sign (`BreU21.tex:852–855`) -/

section WitnessSystem6

/-- State matrix `[[-1, 0], [0, -2]]` of the bounded-real System 6. -/
def errA₆ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -2]
/-- Input matrix `[[1], [1]]` of System 6. -/
def errB₆ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
/-- Output matrix `[[1/2, 1]]` of System 6 (`Ğ(s) = 1/(2(s+1)) + 1/(s+2)`). -/
noncomputable def errC₆ : Matrix (Fin 1) (Fin 2) ℝ := !![1 / 2, 1]
/-- Feedthrough matrix `[[0]]` of System 6. -/
def errD₆ : Matrix (Fin 1) (Fin 1) ℝ := !![0]

private lemma errA₆_def : errA₆ = !![-1, 0; 0, -2] := by rfl
private lemma errB₆_def : errB₆ = !![1; 1] := by rfl
private lemma errC₆_def : errC₆ = !![1 / 2, 1] := by rfl
private lemma errD₆_def : errD₆ = !![0] := by rfl

/-- `errA₆` is Hurwitz stable (eigenvalues `-1, -2`). -/
theorem errA₆_isHurwitzStable : errA₆.IsHurwitzStable := errA₃_isHurwitzStable

/-- `(errA₆, errB₆, errC₆)` is minimal. -/
theorem errSys₆_isMinimal : IsMinimal errA₆ errB₆ errC₆ := by
  rw [isMinimal_iff]
  refine ⟨(isMinimal_iff.mp errSys₃_isMinimal).1, ?_⟩
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 := congrFun (hx 0) 0
  have h1 := congrFun (hx 1) 0
  rw [pow_zero, Matrix.mul_one] at h0
  rw [pow_one] at h1
  simp only [errA₆_def, errC₆_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.mul_apply, Pi.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  ext i; fin_cases i <;> (simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one]; linarith)

private lemma errSys₆_transferFun_eval (s : ℂ) (hs1 : s + 1 ≠ 0) (hs2 : s + 2 ≠ 0) :
    transferFun errA₆ errB₆ errC₆ errD₆ s = !![(1 / 2 : ℂ) / (s + 1) + 1 / (s + 2)] := by
  have hres : (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - errA₆.map Complex.ofReal)⁻¹ =
      !![(s + 1)⁻¹, 0; 0, (s + 2)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j
    · suffices (s + 1) * (s + 1)⁻¹ = 1 by
        simpa [errA₆_def, Matrix.mul_apply, Fin.sum_univ_two]
      exact mul_inv_cancel₀ hs1
    · simp [errA₆_def, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [errA₆_def, Matrix.mul_apply, Fin.sum_univ_two]
    · suffices (s + 2) * (s + 2)⁻¹ = 1 by
        simpa [errA₆_def, Matrix.mul_apply, Fin.sum_univ_two]
      exact mul_inv_cancel₀ hs2
  rw [transferFun_eq, hres]
  ext i j; fin_cases i; fin_cases j
  simp only [errB₆_def, errC₆_def, errD₆_def, Matrix.add_apply, Matrix.mul_apply,
    Matrix.map_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_zero]
  ring

/-- System 6 is bounded real (`|Ğ(iω)| ≤ 1/2 + 1/2 = 1` for all `ω : ℝ`). -/
theorem errSys₆_isBoundedReal : IsBoundedReal errA₆ errB₆ errC₆ errD₆ := by
  rw [isBoundedReal_def]
  intro ω
  set z : ℂ := I * (ω : ℂ)
  have hz1 : z + 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [z] at this
  have hz2 : z + 2 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [z] at this
  have hnz1 : -z + 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [z] at this
  have hnz2 : -z + 2 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [z] at this
  rw [boundedRealFun_def, errSys₆_transferFun_eval z hz1 hz2,
    errSys₆_transferFun_eval (-z) hnz1 hnz2]
  set g : ℂ := (1 / 2 : ℂ) / (z + 1) + 1 / (z + 2)
  have hconj : (1 / 2 : ℂ) / (-z + 1) + 1 / (-z + 2) = star g := by
    simp [g, z, div_eq_mul_inv]
  have hnorm_le : ‖g‖ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ ‖z + 1‖ := by
      have hre : (z + 1).re = 1 := by simp [z]
      calc (1 : ℝ) = |(z + 1).re| := by rw [hre, abs_one]
        _ ≤ ‖z + 1‖ := Complex.abs_re_le_norm _
    have h2 : (2 : ℝ) ≤ ‖z + 2‖ := by
      have hre : (z + 2).re = 2 := by simp [z]
      calc (2 : ℝ) = |(z + 2).re| := by rw [hre]; norm_num
        _ ≤ ‖z + 2‖ := Complex.abs_re_le_norm _
    calc ‖g‖ ≤ ‖(1 / 2 : ℂ) / (z + 1)‖ + ‖(1 : ℂ) / (z + 2)‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) / ‖z + 1‖ + 1 / ‖z + 2‖ := by simp
      _ ≤ (1 / 2 : ℝ) / 1 + 1 / 2 := add_le_add
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1)
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2)
      _ = 1 := by norm_num
  have hnsq_le : Complex.normSq g ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg g]
  rw [hconj, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [Matrix.IsHermitian]
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  · have hval : star v ⬝ᵥ (((1 : Matrix (Fin 1) (Fin 1) ℂ) -
        (!![star g])ᵀ * !![g]) *ᵥ v) =
        ((1 - Complex.normSq g : ℝ) : ℂ) * (Complex.normSq (v 0) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one, Pi.star_apply, ↓reduceIte, Complex.ofReal_sub,
        Complex.ofReal_one]
      have hg : star g * g = (Complex.normSq g : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hv : star (v 0) * v 0 = (Complex.normSq (v 0) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      linear_combination -(Complex.normSq (v 0) : ℂ) * hg + (1 - star g * g) * hv
    rw [hval, ← Complex.ofReal_mul, Complex.le_def]
    refine ⟨?_, by simp⟩
    simpa only [Complex.zero_re, Complex.ofReal_re] using
      mul_nonneg (sub_nonneg.mpr hnsq_le) (Complex.normSq_nonneg (v 0))

/-- **Erratum 8 (`BreU21.tex`, Section 3 lines 852–855)**: On the minimal, Hurwitz-stable,
bounded-real System 6, `I₁ + D̆ = I₁` and `I₁ + Ğ(0) = [[2]]` are both invertible, yet
`I₁ - Ğ(0) = 0` is singular, so `M(Ğ)(s) = (I_m - Ğ(s))⁻¹ (I_m + Ğ(s))` requires
`det(I_m - Ğ(s)) ≠ 0` rather than `det(I_m + Ğ(s)) ≠ 0`. -/
theorem erratum_moebius_invertibility_sign :
    IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ) + errD₆) ∧
      IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℂ) + transferFun errA₆ errB₆ errC₆ errD₆ 0) ∧
      ¬ IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℂ) - transferFun errA₆ errB₆ errC₆ errD₆ 0) := by
  have hG0 : transferFun errA₆ errB₆ errC₆ errD₆ 0 = 1 := by
    rw [errSys₆_transferFun_eval 0 (by norm_num) (by norm_num)]
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  refine ⟨?_, ?_, ?_⟩
  · have h : (1 : Matrix (Fin 1) (Fin 1) ℝ) + errD₆ = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [errD₆_def]
    rw [h]; exact isUnit_one
  · rw [hG0, Matrix.isUnit_iff_isUnit_det]
    have hdet : ((1 : Matrix (Fin 1) (Fin 1) ℂ) + 1).det = 2 := by simp; norm_num
    rw [hdet]; norm_num
  · rw [hG0, sub_self, Matrix.isUnit_iff_isUnit_det, Matrix.det_zero]
    exact not_isUnit_zero

end WitnessSystem6

/-! ### 7. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Joint non-vacuity on regular minimal passive System 1 (`n = 2`, `m = 1`, `D + Dᵀ > 0`):
simultaneously instantiates Theorem 2.3 (`tfae_positiveReal_passive_pH_kyp`), Willems minimal and
maximal KYP solutions (`exists_isMinimalKYPSolution`, `exists_isMaximalKYPSolution`), end-to-end
Theorem 3.6 (`thm_HankelSingularValuesSpectralFactor_of_passive`), Algorithm 4 passivity
preservation (`theorem_alg4_preserves_passivity`), and Theorem 3.1 (`thm_H2errorSpectralFactor`)
against a strictly reduced 1D passive system with matching feedthrough. -/
theorem nonvacuous_regular_pipeline :
    (∃ Xmin Xmax : Matrix (Fin 2) (Fin 2) ℝ,
      Xmin.PosDef ∧ IsMinimalKYPSolution errA₁ errB₁ errC₁ errD₁ Xmin ∧
      Xmax.PosDef ∧ IsMaximalKYPSolution errA₁ errB₁ errC₁ errD₁ Xmax ∧
      (Xmax - Xmin).PosSemidef) ∧
    (∃ (Xmin : Matrix (Fin 2) (Fin 2) ℝ)
      (L : Matrix (Fin (kypMatrix errA₁ errB₁ errC₁ errD₁ Xmin).rank) (Fin 2) ℝ)
      (M : Matrix (Fin (kypMatrix errA₁ errB₁ errC₁ errD₁ Xmin).rank) (Fin 1) ℝ),
      IsSpectralFactor errA₁ errB₁ errC₁ errD₁ Xmin L M ∧
      ∀ k : Fin 2, hankelSingularValues errA₁ errB₁ L k ≤
        hankelSingularValues errA₁ errB₁ errL₁ k) ∧
    (let At : Matrix (Fin 1) (Fin 1) ℝ := !![-1]
     let Bt : Matrix (Fin 1) (Fin 1) ℝ := !![1]
     let Lt : Matrix (Fin 1) (Fin 1) ℝ := !![1]
     let Mt : Matrix (Fin 1) (Fin 1) ℝ := !![2]
     let Xt := alg4X At Lt
     let Ct := alg4C Bt Xt Mt Lt
     let Dt := alg4D errD₁ Mt
     IsPassive At Bt Ct Dt ∧
       h2RightNorm (fun s ↦ transferFun errA₁ errB₁ errC₁ errD₁ s -
         transferFun At Bt Ct Dt s) ≤
         (1 / Real.sqrt 2) *
           (lInfImagNorm (fun s ↦ (transferFun errA₁ errB₁ errL₁ errM₁ (-s))ᵀ) +
             lInfImagNorm (transferFun At Bt Lt Mt)) *
           h2RightNorm (fun s ↦ transferFun errA₁ errB₁ errL₁ errM₁ s -
             transferFun At Bt Lt Mt s)) := by
  have hpr := errSys₁_passive_properties.1
  have hpass := errSys₁_passive_properties.2.1
  obtain ⟨Xmin, hXmin_pd, hXmin⟩ :=
    exists_isMinimalKYPSolution errA₁_isHurwitzStable errSys₁_isMinimal hpr
  obtain ⟨Xmax, hXmax_pd, hXmax⟩ :=
    exists_isMaximalKYPSolution errA₁_isHurwitzStable errSys₁_isMinimal hpr
  have hdiff : (Xmax - Xmin).PosSemidef :=
    (isMinimalKYPSolution_iff.mp hXmin).2.2 Xmax hXmax_pd.posSemidef
      (isMaximalKYPSolution_iff.mp hXmax).2.1
  obtain ⟨Xmin', L', M', _, _, hSF', _, hHSV⟩ :=
    thm_HankelSingularValuesSpectralFactor_of_passive
      errA₁_isHurwitzStable errSys₁_isMinimal hpass
  refine ⟨⟨Xmin, Xmax, hXmin_pd, hXmin, hXmax_pd, hXmax, hdiff⟩,
    ⟨Xmin', L', M', hSF', fun k ↦ hHSV errSys₁_isSpectralFactor k⟩, ?_⟩
  let At : Matrix (Fin 1) (Fin 1) ℝ := !![-1]
  let Bt : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let Lt : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let Mt : Matrix (Fin 1) (Fin 1) ℝ := !![2]
  have hAt : At.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro μ v hv heig
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i; exact h0)
    have h0 := congrFun heig 0
    simp only [At, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, map_neg,
      map_one] at h0
    have hμ : μ = -1 := by
      have : (μ + 1) * v 0 = 0 := by linear_combination -h0
      have := (mul_eq_zero.mp this).resolve_right hv0
      linear_combination this
    rw [hμ]; norm_num
  have hmin_t : IsMinimal At Bt Lt := by
    rw [isMinimal_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, eq_top_iff]
      intro v _
      have hv : v = (At ^ 0 * Bt) *ᵥ v := by
        ext i; fin_cases i; simp [Bt, Matrix.mulVec, dotProduct]
      rw [hv]
      exact Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by decide) v
    · rw [Matrix.isObservable_iff_forall_eq_zero]
      intro x hx
      have h0 := congrFun (hx 0) 0
      simp only [pow_zero, Matrix.mul_one, Lt, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        Pi.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, one_mul] at h0
      ext i; fin_cases i; exact h0
  have halg4 := theorem_alg4_preserves_passivity Mt errD₁ hAt hmin_t
  have hDt_eq : alg4D errD₁ Mt = errD₁ := by
    rw [alg4D_def, skewPart_def]
    ext i j; fin_cases i; fin_cases j
    simp [errD₁_def, Mt, Matrix.mul_apply, Matrix.vecHead, Matrix.vecTail, Function.swap]
  have hMt_eq : Mt = errM₁ := rfl
  have hG_h2 : IsInH2Right (fun s ↦ transferFun errA₁ errB₁ errC₁ errD₁ s -
      transferFun At Bt (alg4C Bt (alg4X At Lt) Mt Lt) (alg4D errD₁ Mt) s) :=
    isInH2Right_sub_of_eq_feedthrough errA₁_isHurwitzStable hAt errB₁ errC₁ errD₁ Bt
      (alg4C Bt (alg4X At Lt) Mt Lt) (alg4D errD₁ Mt) hDt_eq.symm
  have hH_h2 : IsInH2Right (fun s ↦ transferFun errA₁ errB₁ errL₁ errM₁ s -
      transferFun At Bt Lt Mt s) :=
    isInH2Right_sub_of_eq_feedthrough errA₁_isHurwitzStable hAt errB₁ errL₁ errM₁ Bt Lt Mt
      hMt_eq.symm
  exact ⟨halg4.2.2.2.1, thm_H2errorSpectralFactor errA₁_isHurwitzStable hAt
    errSys₁_isSpectralFactor (alg4_isSpectralFactor hAt Bt errD₁ Lt Mt) hG_h2 hH_h2⟩

/-- Joint non-vacuity on the singular minimal passive System 2 (`D = 0`, `m = n = 2`):
instantiates Willems minimal and maximal KYP solutions in the singular regime. -/
theorem nonvacuous_singular_pipeline :
    ∃ Xmin Xmax : Matrix (Fin 2) (Fin 2) ℝ,
      Xmin.PosDef ∧ IsMinimalKYPSolution errA₂ errB₂ errC₂ errD₂ Xmin ∧
      Xmax.PosDef ∧ IsMaximalKYPSolution errA₂ errB₂ errC₂ errD₂ Xmax ∧
      (Xmax - Xmin).PosSemidef := by
  have hpr := errSys₂_passive_and_singular.2.2.1
  obtain ⟨Xmin, hXmin_pd, hXmin⟩ :=
    exists_isMinimalKYPSolution errA₂_isHurwitzStable errSys₂_isMinimal hpr
  obtain ⟨Xmax, hXmax_pd, hXmax⟩ :=
    exists_isMaximalKYPSolution errA₂_isHurwitzStable errSys₂_isMinimal hpr
  exact ⟨Xmin, Xmax, hXmin_pd, hXmin, hXmax_pd, hXmax,
    (isMinimalKYPSolution_iff.mp hXmin).2.2 Xmax hXmax_pd.posSemidef
      (isMaximalKYPSolution_iff.mp hXmax).2.1⟩

/-- Joint non-vacuity of pH-IRKA (`phIrka_isPortHamiltonian`) and `H₂`-optimality
(`thm_H2optimal`) on non-degenerate 2D systems with a distinct non-diagonal ROM realization
`(Atilde, Btilde, Ctilde)`. -/
theorem nonvacuous_mor_and_optimality :
    (let V : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
     let W := phIrkaW (errT₄ᵀ * errT₄) V
     IsPortHamiltonian (Wᵀ * errA₄ * V) (Wᵀ * errB₄) (errC₄ * V) errD₄) ∧
    (let Atilde : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -1; 0, -2]
     let Btilde : Matrix (Fin 2) (Fin 1) ℝ := !![2; 1]
     let Ctilde : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
     let Sc : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; -1, 1]
     let Tc : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
     let lam : Fin 2 → ℂ := ![(-1 : ℂ), (-2 : ℂ)]
     Atilde ≠ errA₃ ∧
     ∀ k : Fin 2,
      let l_k := (Ctilde.map Complex.ofReal * Tc).col k
      let r_k := fun j ↦ (Scᴴ * Btilde.map Complex.ofReal) k j
      transferFun errA₃ errB₃ errC₃ 0 (-lam k) *ᵥ r_k =
        transferFun Atilde Btilde Ctilde 0 (-lam k) *ᵥ r_k ∧
      l_k ᵥ* transferFun errA₃ errB₃ errC₃ 0 (-lam k) =
        l_k ᵥ* transferFun Atilde Btilde Ctilde 0 (-lam k) ∧
      l_k ⬝ᵥ (deriv (transferFun errA₃ errB₃ errC₃ 0) (-lam k) *ᵥ r_k) =
        l_k ⬝ᵥ (deriv (transferFun Atilde Btilde Ctilde 0) (-lam k) *ᵥ r_k)) := by
  constructor
  · let V : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    have hV : Function.Injective V.mulVec := by
      intro x y hxy
      have h0 := congrFun hxy 0
      simp only [V, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, one_mul] at h0
      ext i; fin_cases i; exact h0
    have hPH := isPHRepresentation_of_kypMatrix_posSemidef
      errSys₄_kyp_posSemidef.1 errSys₄_kyp_posSemidef.2
    exact phIrka_isPortHamiltonian hPH hV
  · let T : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let Tinv : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 1]
    let Atilde : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -1; 0, -2]
    let Btilde : Matrix (Fin 2) (Fin 1) ℝ := !![2; 1]
    let Ctilde : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let Sc : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; -1, 1]
    let Tc : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
    let lam : Fin 2 → ℂ := ![(-1 : ℂ), (-2 : ℂ)]
    have hne : Atilde ≠ errA₃ := by
      intro h
      have h01 : Atilde 0 1 = errA₃ 0 1 := congrFun (congrFun h 0) 1
      norm_num [Atilde, errA₃_def] at h01
    refine ⟨hne, fun k ↦ ?_⟩
    have hT_unit : IsUnit T := by
      refine ⟨⟨T, Tinv, ?_, ?_⟩, rfl⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [T, Tinv]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [T, Tinv]
    have hTinv_eq : T⁻¹ = Tinv := Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [T, Tinv])
    have hA_conj : Atilde = T * errA₃ * T⁻¹ := by
      rw [hTinv_eq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Atilde, T, Tinv, errA₃_def]; ring
    have hB_conj : Btilde = T * errB₃ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Btilde, T, errB₃_def]; ring
    have hC_conj : Ctilde = errC₃ * T⁻¹ := by
      rw [hTinv_eq]
      ext i j; fin_cases i; fin_cases j <;> simp [Ctilde, Tinv, errC₃_def]
    have hbio : Matrix.IsBiorthogonalPencil (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (Atilde.map Complex.ofReal) Sc Tc lam := by
      refine ⟨?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Sc, Tc, Matrix.mul_apply, Fin.sum_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Atilde, Sc, Tc, lam, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hlam : ∀ i : Fin 2, lam i ∈ Complex.openLeftHalfPlane := fun i ↦ by
      fin_cases i <;> simp [lam, Complex.mem_openLeftHalfPlane_iff]
    have hcc : IsConjugateClosed (Equiv.refl (Fin 2)) lam
        (fun i ↦ (Ctilde.map Complex.ofReal * Tc).col i)
        (fun i j ↦ (Scᴴ * Btilde.map Complex.ofReal) i j) := by
      rw [isConjugateClosed_iff]
      refine ⟨fun _ ↦ rfl, fun i ↦ by fin_cases i <;> simp [lam], ?_, ?_⟩
      · intro i
        ext a; fin_cases a; fin_cases i <;>
          simp [Ctilde, Tc, Matrix.mul_apply, Fin.sum_univ_two]
      · intro i
        ext a; fin_cases a; fin_cases i <;>
          simp [Btilde, Sc, Matrix.mul_apply, Fin.sum_univ_two]
    have hmin : ∀ (A' : Matrix (Fin 2) (Fin 2) ℝ) (B' : Matrix (Fin 2) (Fin 1) ℝ)
        (C' : Matrix (Fin 1) (Fin 2) ℝ), A'.IsHurwitzStable →
        h2RightNormSq (fun s ↦ transferFun errA₃ errB₃ errC₃ 0 s -
          transferFun Atilde Btilde Ctilde 0 s) ≤
        h2RightNormSq (fun s ↦ transferFun errA₃ errB₃ errC₃ 0 s -
          transferFun A' B' C' 0 s) := fun A' B' C' _ ↦ by
      have h0 : h2RightNormSq (fun s ↦ transferFun errA₃ errB₃ errC₃ 0 s -
          transferFun Atilde Btilde Ctilde 0 s) = 0 := by
        have h_eq : ∀ σ : ℝ, 0 < σ →
            ∫ ω : ℝ, frobNormSq (transferFun errA₃ errB₃ errC₃ 0 ((σ : ℂ) + I * (ω : ℂ)) -
              transferFun Atilde Btilde Ctilde 0 ((σ : ℂ) + I * (ω : ℂ))) = 0 := fun σ hσ ↦ by
          have hzero : (fun ω : ℝ ↦ frobNormSq
              (transferFun errA₃ errB₃ errC₃ 0 ((σ : ℂ) + I * (ω : ℂ)) -
                transferFun Atilde Btilde Ctilde 0 ((σ : ℂ) + I * (ω : ℂ)))) = 0 := by
            ext ω
            have hs : IsUnit (((σ : ℂ) + I * (ω : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
                errA₃.map Complex.ofReal) :=
              isUnit_resolvent_of_isHurwitzStable errA₃_isHurwitzStable (by simp [hσ.le])
            have htf : transferFun Atilde Btilde Ctilde 0 ((σ : ℂ) + I * (ω : ℂ)) =
                transferFun errA₃ errB₃ errC₃ 0 ((σ : ℂ) + I * (ω : ℂ)) := by
              rw [hA_conj, hB_conj, hC_conj]
              exact transferFun_conj_state errA₃ errB₃ errC₃ 0 hT_unit hs
            simp [htf]
          simp [hzero]
        rw [h2RightNormSq_def]
        have hset : {r : ℝ | ∃ σ : ℝ, 0 < σ ∧
            r = ∫ ω : ℝ, frobNormSq (transferFun errA₃ errB₃ errC₃ 0 ((σ : ℂ) + I * (ω : ℂ)) -
              transferFun Atilde Btilde Ctilde 0 ((σ : ℂ) + I * (ω : ℂ)))} = {0} := by
          ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨fun ⟨σ, hσ, hr⟩ ↦ hr.trans (h_eq σ hσ), fun hr ↦ ⟨1, zero_lt_one,
            hr.trans (h_eq 1 zero_lt_one).symm⟩⟩
        rw [hset, csSup_singleton]
      rw [h0]
      exact h2RightNormSq_nonneg _
    exact thm_H2optimal errA₃_isHurwitzStable errB₃ errC₃ Btilde Ctilde hbio hlam hcc hmin k

/-- Joint non-vacuity of the 3-block linear poroelasticity model (`nu = Fin 2`, `np = Fin 1`,
5 state variables) with positive physical parameters and artificial damping `η > 0`:
simultaneously verifies `poro_isPHRepresentation`, `poro_isPassive`, and `poro_isHurwitzStable`. -/
theorem nonvacuous_poroelasticity :
    let Mu : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Ku : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    let Mp : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Kp : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let Dcoup : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
    let Bf : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let Bg : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let E := poroE (1 / 1000) (1 / 7800) Mu Ku Mp
    let J := poroJ (79 / 100) Ku Dcoup
    let Rη := poroRDamped (Fin 2) (63333 / 100) 1 (1 / 1000) Kp
    let B := poroB Bf Bg
    IsPortHamiltonian ((J - Rη) * E⁻¹) B (Bᵀ * E⁻¹) 0 ∧
      IsPassive ((J - Rη) * E⁻¹) B (Bᵀ * E⁻¹) 0 ∧
      ((J - Rη) * E⁻¹).IsHurwitzStable := by
  have hKu : (Matrix.diagonal ![(2 : ℝ), 3]).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hKp : (!![(1 : ℝ)]).PosSemidef := by
    have : (!![(1 : ℝ)]) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [this]; exact Matrix.PosSemidef.one
  exact ⟨poro_isPortHamiltonian (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Matrix.PosDef.one hKu Matrix.PosDef.one hKp,
    poro_isPassive (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Matrix.PosDef.one hKu Matrix.PosDef.one hKp,
    poro_isHurwitzStable (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Matrix.PosDef.one hKu Matrix.PosDef.one hKp⟩

/-- Joint non-vacuity of the bounded-real KYP lemma, unconditional bounded-real spectral
factorization, and Duhamel trajectory contractivity on minimal, Hurwitz-stable, bounded-real
System 6 (`n = 2`, `m = 1`), plus Cayley transformation on its `1/2`-scaled strict contraction. -/
theorem nonvacuous_boundedReal_pipeline :
    (∃ (X : Matrix (Fin 2) (Fin 2) ℝ)
        (L : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ)
        (M : Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℝ),
      X.PosDef ∧ IsBoundedRealLureSolution errA₆ errB₆ errC₆ errD₆ X L M ∧
        ∀ s : ℂ, IsUnit (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - errA₆.map Complex.ofReal) →
          IsUnit ((-s) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - errA₆.map Complex.ofReal) →
          boundedRealFun errA₆ errB₆ errC₆ errD₆ s =
            (transferFun errA₆ errB₆ L M (-s))ᵀ * transferFun errA₆ errB₆ L M s) ∧
    (let u : ℝ → Fin 1 → ℝ := fun _ _ ↦ (1 : ℝ)
     let x := duhamelState errA₆ errB₆ 0 u
     let y := fun τ ↦ errC₆ *ᵥ x τ + errD₆ *ᵥ u τ
     x 0 = 0 ∧ IsLTITrajectory errA₆ errB₆ errC₆ errD₆ x u y ∧
       ∀ t : ℝ, 0 ≤ t → ∫ τ in (0 : ℝ)..t, y τ ⬝ᵥ y τ ≤ ∫ τ in (0 : ℝ)..t, u τ ⬝ᵥ u τ) ∧
    (let C' := (1 / 2 : ℝ) • errC₆
     let D' := (1 / 2 : ℝ) • errD₆
     let K := (1 : Matrix (Fin 1) (Fin 1) ℝ) - D'
     IsMinimal (errA₆ + errB₆ * K⁻¹ * C') (errB₆ * K⁻¹) ((2 : ℝ) • (K⁻¹ * C')) ∧
       (errA₆ + errB₆ * K⁻¹ * C').IsHurwitzStable ∧
       IsPositiveReal (errA₆ + errB₆ * K⁻¹ * C') (errB₆ * K⁻¹)
         ((2 : ℝ) • (K⁻¹ * C')) (K⁻¹ * (1 + D'))) := by
  refine ⟨exists_boundedReal_spectralFactor errA₆_isHurwitzStable errSys₆_isMinimal errD₆
      errSys₆_isBoundedReal,
    duhamelState_boundedReal_contractivity errA₆_isHurwitzStable errSys₆_isMinimal errD₆
      errSys₆_isBoundedReal continuous_const, ?_⟩
  let C' : Matrix (Fin 1) (Fin 2) ℝ := (1 / 2 : ℝ) • errC₆
  let D' : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • errD₆
  have hobs' : errA₆.IsObservable C' := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    refine Matrix.isObservable_iff_forall_eq_zero.mp (isMinimal_iff.mp errSys₆_isMinimal).2 x
      fun k ↦ ?_
    have hk := hx k
    simp only [C', Matrix.smul_mul, Matrix.smul_mulVec, smul_eq_zero] at hk
    exact hk.resolve_left (by norm_num)
  have himag : ∀ ω : ℝ, l2OpNorm (transferFun errA₆ errB₆ errC₆ errD₆ (I * (ω : ℂ))) ≤ 1 := by
    intro ω
    have hpsd := (isBoundedReal_def errA₆ errB₆ errC₆ errD₆ ▸ errSys₆_isBoundedReal) ω
    have hsym : (transferFun errA₆ errB₆ errC₆ errD₆ (-(I * (ω : ℂ))))ᵀ =
        (transferFun errA₆ errB₆ errC₆ errD₆ (I * (ω : ℂ)))ᴴ := by
      rw [transferFun_eq, transferFun_eq, Matrix.transpose_add, Matrix.conjTranspose_add,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.transpose_nonsing_inv, Matrix.conjTranspose_nonsing_inv,
        Matrix.transpose_sub, Matrix.conjTranspose_sub, Matrix.transpose_smul,
        Matrix.conjTranspose_smul, Matrix.transpose_one, Matrix.conjTranspose_one]
      have hstar_s : star (I * (ω : ℂ)) = -(I * (ω : ℂ)) := by simp [mul_comm]
      have hA : (errA₆.map Complex.ofReal)ᴴ = (errA₆.map Complex.ofReal)ᵀ := by ext i j; simp
      have hB : (errB₆.map Complex.ofReal)ᴴ = (errB₆.map Complex.ofReal)ᵀ := by ext i j; simp
      have hC : (errC₆.map Complex.ofReal)ᴴ = (errC₆.map Complex.ofReal)ᵀ := by ext i j; simp
      have hD : (errD₆.map Complex.ofReal)ᴴ = (errD₆.map Complex.ofReal)ᵀ := by ext i j; simp
      rw [hstar_s, hA, hB, hC, hD]
    rw [boundedRealFun_def, hsym] at hpsd
    exact l2OpNorm_le_one_of_one_sub_conjTranspose_mul_posSemidef hpsd
  have hrhp := l2OpNorm_transferFun_le_of_forall_imag_le errA₆_isHurwitzStable errB₆ errC₆ errD₆
    himag
  have hbd' : ∀ s : ℂ, 0 ≤ s.re → l2OpNorm (transferFun errA₆ errB₆ C' D' s) ≤ 1 / 2 := by
    intro s hs
    have htf : transferFun errA₆ errB₆ C' D' s =
        (1 / 2 : ℂ) • transferFun errA₆ errB₆ errC₆ errD₆ s := by
      rw [transferFun_eq, transferFun_eq,
        show C'.map Complex.ofReal = (1 / 2 : ℂ) • errC₆.map Complex.ofReal by ext i j; simp [C'],
        show D'.map Complex.ofReal = (1 / 2 : ℂ) • errD₆.map Complex.ofReal by ext i j; simp [D'],
        Matrix.smul_mul, Matrix.smul_mul, smul_add]
    open scoped Matrix.Norms.L2Operator in
    calc l2OpNorm (transferFun errA₆ errB₆ C' D' s)
        = ‖(1 / 2 : ℂ) • transferFun errA₆ errB₆ errC₆ errD₆ s‖ := by rw [l2OpNorm_def, htf]
      _ = (1 / 2 : ℝ) * l2OpNorm (transferFun errA₆ errB₆ errC₆ errD₆ s) := by
            rw [norm_smul, l2OpNorm_def]; norm_num
      _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left (hrhp s hs) (by norm_num)
      _ = 1 / 2 := mul_one _
  have hK : IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ) - D') := by
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) - D' = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [D', errD₆_def]
    rw [h1]; exact isUnit_one
  exact ⟨isMinimal_cayleyTransform (isMinimal_iff.mpr ⟨(isMinimal_iff.mp errSys₆_isMinimal).1,
      hobs'⟩) hK,
    isHurwitzStable_cayleyTransform errA₆_isHurwitzStable errB₆ C' D' (by norm_num) hbd',
    isPositiveReal_cayleyTransform errA₆_isHurwitzStable errB₆ C' D' (by norm_num) hbd'⟩

end NonVacuity

end Papers.arxiv_2103_13194
