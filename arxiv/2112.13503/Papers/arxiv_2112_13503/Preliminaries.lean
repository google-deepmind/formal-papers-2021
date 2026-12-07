module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Jun Liu, "Under-Approximate
   Reachability Analysis for a Class of Linear Systems with Inputs", arXiv:2112.13503 (v5),
   https://arxiv.org/abs/2112.13503. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.SubmultiplicativeRay
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import TauCeti.LinearAlgebra.Eigenspace.Matrix

import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Basic.Real.Pointwise
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Spectral Radius and Induced Matrix Norms

This module formalizes the spectral-radius, induced-matrix-norm, and inverse-perturbation
preliminaries from Section II of Mohamed Serry and Jun Liu, *"Under-Approximate Reachability
Analysis for a Class of Linear Systems with Inputs"* (`arXiv:2112.13503v5`), under standard Lean
axioms.

## Main declarations

- `realSpectralRadius_eq_gelfandRadius`, `norm_le_realSpectralRadius_of_mem_spectrum`,
  `exists_eigenvalue_norm_eq_realSpectralRadius`: spectral-radius identities on
  `Matrix.realSpectralRadius`.
- `inducedMatrixNorm`, `exists_inducedMatrixNorm_le_realSpectralRadius_add`: induced matrix norms
  and Lemma 1 (`lem:SpectralRadius`).
- `isUnit_of_inducedMatrixNorm_sub_mul_lt_one`, `isUnit_of_norm_sub_mul_lt_one`: Lemma 2
  (`Lem:ContinuityOfMatrixInverse`).
-/

public section

namespace Papers.arxiv_2112_13503

open scoped Matrix Pointwise ENNReal NNReal

noncomputable section

/-! ### Spectral radius -/

section SpectralRadius

open scoped Matrix.Norms.Operator

private theorem norm_map_ofRealHom {n m : Type*} [Fintype n] [Fintype m] (A : Matrix n m ℝ) :
    ‖A.map Complex.ofRealHom‖ = ‖A‖ := by
  simp only [Matrix.linfty_opNorm_def, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.nnNorm_real]

private theorem map_ofRealHom_pow {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (k : ℕ) : (A ^ k).map Complex.ofRealHom = (A.map Complex.ofRealHom) ^ k := by
  simpa only [RingHom.mapMatrix_apply] using (Complex.ofRealHom.mapMatrix).map_pow A k

/-- The spectral radius `A.realSpectralRadius` equals the Gelfand radius of `A` in the induced
maximum operator norm. -/
theorem realSpectralRadius_eq_gelfandRadius {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    A.realSpectralRadius = gelfandRadius A := by
  rw [Matrix.realSpectralRadius_def, spectrum.spectralRadius_eq_gelfandRadius,
    ENNReal.toReal_ofReal (gelfandRadius_nonneg _)]
  refine gelfandRadius_eq_of_norm_pow_eq fun k ↦ ?_
  rw [← map_ofRealHom_pow, norm_map_ofRealHom]

/-- Every complex eigenvalue $\lambda$ of $A$ satisfies $\|\lambda\| \le \rho(A)$. -/
theorem norm_le_realSpectralRadius_of_mem_spectrum {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofRealHom)) :
    ‖μ‖ ≤ A.realSpectralRadius := by
  rw [Matrix.realSpectralRadius_def, spectrum.spectralRadius_eq_gelfandRadius,
    ENNReal.toReal_ofReal (gelfandRadius_nonneg _)]
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (gelfandRadius (A.map Complex.ofRealHom)) := by
    rw [← spectrum.spectralRadius_eq_gelfandRadius, spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (A.map Complex.ofRealHom)) ↦
      (‖k‖₊ : ℝ≥0∞)) μ hμ
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (gelfandRadius_nonneg _))

/-- For a nonempty index type `n`, `A.realSpectralRadius` is attained as $\|\lambda\|$ for an
eigenvalue $\lambda$ of $A$ with nonzero eigenvector $v$. -/
theorem exists_eigenvalue_norm_eq_realSpectralRadius {n : Type*} [Fintype n]
    [Nonempty n] (A : Matrix n n ℝ) :
    ∃ μ : ℂ, (∃ v : n → ℂ, v ≠ 0 ∧ (A.map Complex.ofRealHom) *ᵥ v = μ • v) ∧
      ‖μ‖ = A.realSpectralRadius := by
  classical
  obtain ⟨μ, hμ, hnorm⟩ := spectrum.exists_nnNorm_eq_spectralRadius (A.map Complex.ofRealHom)
  refine ⟨μ, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ, ?_⟩
  rw [Matrix.realSpectralRadius_def, ← hnorm]
  simp

end SpectralRadius

/-! ### Finite-dimensional seminorm bounds -/

section SeminormHelpers

/-- Sum bound for a seminorm over a `Finset`. -/
theorem seminorm_sum_le {E ι : Type*} [AddCommGroup E] [Module ℝ E] (ν : Seminorm ℝ E)
    (s : Finset ι) (f : ι → E) : ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add ν _ _).trans (add_le_add le_rfl ih)

/-- Every real seminorm on `n → ℝ` (`Fintype n`) is bounded by a multiple of the sup norm. -/
theorem seminorm_le_const_mul_norm {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : n → ℝ, ν x ≤ C * ‖x‖ := by
  classical
  refine ⟨∑ i : n, ν (Pi.single i 1), Finset.sum_nonneg fun i _ ↦ apply_nonneg ν _, fun x ↦ ?_⟩
  have hx : x = ∑ i : n, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    ν x = ν (∑ i : n, x i • Pi.single i (1 : ℝ)) := by rw [← hx]
    _ ≤ ∑ i : n, ν (x i • Pi.single i (1 : ℝ)) := seminorm_sum_le ν _ _
    _ = ∑ i : n, |x i| * ν (Pi.single i 1) := by
      simp only [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i : n, ‖x‖ * ν (Pi.single i 1) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right
        ((Real.norm_eq_abs (x i)).symm.le.trans (norm_le_pi_norm x i)) (apply_nonneg ν _)
    _ = (∑ i : n, ν (Pi.single i 1)) * ‖x‖ := by rw [← Finset.mul_sum, mul_comm]

/-- Every real seminorm on `n → ℝ` (`Finite n`) is continuous. -/
theorem continuous_seminorm {n : Type*} [Finite n] (ν : Seminorm ℝ (n → ℝ)) : Continuous ν := by
  obtain ⟨_⟩ := nonempty_fintype n
  obtain ⟨C, hC, hbd⟩ := seminorm_le_const_mul_norm ν
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun {y} hy ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 : ν y - ν x ≤ ν (y - x) := sub_le_iff_le_add.mpr (by
    simpa [sub_add_cancel] using map_add_le_add ν (y - x) x)
  have h2 : ν x - ν y ≤ ν (x - y) := sub_le_iff_le_add.mpr (by
    simpa [sub_add_cancel] using map_add_le_add ν (x - y) y)
  have hd : ν (y - x) < ε := by
    calc ν (y - x) ≤ C * ‖y - x‖ := hbd _
      _ = C * dist y x := by rw [dist_eq_norm]
      _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hy.le hC
      _ = (C / (C + 1)) * ε := by ring
      _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (by linarith)) hε
      _ = ε := one_mul ε
  have hd' : ν (x - y) < ε := by
    rw [← neg_sub y x, map_neg_eq_map]
    exact hd
  exact ⟨by linarith, by linarith⟩

end SeminormHelpers

/-! ### Induced matrix norms and Lemma 1 (`lem:SpectralRadius`) -/

section InducedMatrixNorm

/-- The matrix norm $\|A\| = \sup_{\|x\| \le 1} \|A x\|$ induced by seminorms on domain
$\mathbb{R}^m$ and codomain $\mathbb{R}^n$. -/
def inducedMatrixNorm {n m : Type*} [Fintype m] (νn : Seminorm ℝ (n → ℝ))
    (νm : Seminorm ℝ (m → ℝ)) (A : Matrix n m ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : m → ℝ, νm x ≤ 1 ∧ r = νn (A *ᵥ x)}

/-- Definitional unfolding of `inducedMatrixNorm`. -/
theorem inducedMatrixNorm_def {n m : Type*} [Fintype m] (νn : Seminorm ℝ (n → ℝ))
    (νm : Seminorm ℝ (m → ℝ)) (A : Matrix n m ℝ) :
    inducedMatrixNorm νn νm A =
      sSup {r : ℝ | ∃ x : m → ℝ, νm x ≤ 1 ∧ r = νn (A *ᵥ x)} := by
  rfl

private lemma bddAbove_inducedMatrixNorm_set {n m : Type*} [Finite n] [Fintype m]
    (νn : Seminorm ℝ (n → ℝ)) {νm : Seminorm ℝ (m → ℝ)} (hνm : νm.IsDefinite)
    (A : Matrix n m ℝ) :
    BddAbove {r : ℝ | ∃ x : m → ℝ, νm x ≤ 1 ∧ r = νn (A *ᵥ x)} := by
  classical
  obtain ⟨_⟩ := nonempty_fintype n
  obtain ⟨cm, _, hcm, _, hm_le⟩ :=
    Seminorm.exists_pos_le_le (Seminorm.isDefinite_normSeminorm ℝ (m → ℝ)) hνm
  obtain ⟨Cn, hCn, hn_le⟩ := seminorm_le_const_mul_norm νn
  open scoped Matrix.Norms.Operator in
  refine ⟨Cn * ‖A‖ * cm⁻¹, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hnorm_x : ‖x‖ ≤ cm⁻¹ := by
    have hcx : cm * ‖x‖ ≤ 1 := (hm_le x).1.trans hx
    simpa using (le_mul_inv_iff₀' hcm).mpr hcx
  calc
    νn (A *ᵥ x) ≤ Cn * ‖A *ᵥ x‖ := hn_le _
    _ ≤ Cn * (‖A‖ * ‖x‖) := by gcongr; exact Matrix.linfty_opNorm_mulVec A x
    _ ≤ Cn * (‖A‖ * cm⁻¹) := by gcongr
    _ = Cn * ‖A‖ * cm⁻¹ := by ring

private lemma nonempty_inducedMatrixNorm_set {n m : Type*} [Fintype m] (νn : Seminorm ℝ (n → ℝ))
    (νm : Seminorm ℝ (m → ℝ)) (A : Matrix n m ℝ) :
    {r : ℝ | ∃ x : m → ℝ, νm x ≤ 1 ∧ r = νn (A *ᵥ x)}.Nonempty :=
  ⟨0, 0, by simp, by simp⟩

/-- Every induced matrix norm is nonnegative. -/
theorem inducedMatrixNorm_nonneg {n m : Type*} [Fintype m] (νn : Seminorm ℝ (n → ℝ))
    (νm : Seminorm ℝ (m → ℝ)) (A : Matrix n m ℝ) : 0 ≤ inducedMatrixNorm νn νm A := by
  by_cases hbdd : BddAbove {r : ℝ | ∃ x : m → ℝ, νm x ≤ 1 ∧ r = νn (A *ᵥ x)}
  · exact le_csSup hbdd ⟨0, by simp, by simp⟩
  · simp [inducedMatrixNorm, Real.sSup_of_not_bddAbove hbdd]

/-- Submultiplicativity of `inducedMatrixNorm` on vectors: $\|A x\| \le \|A\| \|x\|$. -/
theorem apply_mulVec_le_inducedMatrixNorm {n m : Type*} [Finite n] [Fintype m]
    (νn : Seminorm ℝ (n → ℝ)) {νm : Seminorm ℝ (m → ℝ)} (hνm : νm.IsDefinite)
    (A : Matrix n m ℝ) (x : m → ℝ) :
    νn (A *ᵥ x) ≤ inducedMatrixNorm νn νm A * νm x := by
  rcases eq_or_lt_of_le (apply_nonneg νm x) with hx0 | hxpos
  · have hxz : x = 0 := hνm.eq_zero_iff.mp hx0.symm
    simp [hxz]
  · have hmem : νn (A *ᵥ ((νm x)⁻¹ • x)) ∈
        {r : ℝ | ∃ y : m → ℝ, νm y ≤ 1 ∧ r = νn (A *ᵥ y)} := by
      refine ⟨(νm x)⁻¹ • x, ?_, rfl⟩
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
    have hle := le_csSup (bddAbove_inducedMatrixNorm_set νn hνm A) hmem
    rw [Matrix.mulVec_smul, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le),
      inv_mul_le_iff₀ hxpos, mul_comm] at hle
    exact hle

/-- Upper-bound characterization of `inducedMatrixNorm`. -/
theorem inducedMatrixNorm_le_of_mulVec_le {n m : Type*} [Fintype m] (νn : Seminorm ℝ (n → ℝ))
    (νm : Seminorm ℝ (m → ℝ)) (A : Matrix n m ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : m → ℝ, νn (A *ᵥ x) ≤ C * νm x) :
    inducedMatrixNorm νn νm A ≤ C := by
  refine csSup_le (nonempty_inducedMatrixNorm_set νn νm A) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (h x).trans (mul_le_of_le_one_right hC hx)

/-- Induced matrix norm of the zero matrix is zero. -/
@[simp]
theorem inducedMatrixNorm_zero {n m : Type*} [Fintype m] (νn : Seminorm ℝ (n → ℝ))
    (νm : Seminorm ℝ (m → ℝ)) :
    inducedMatrixNorm νn νm 0 = 0 := by
  refine le_antisymm ?_ (inducedMatrixNorm_nonneg νn νm 0)
  exact inducedMatrixNorm_le_of_mulVec_le νn νm 0 le_rfl (fun x ↦ by simp)

/-- Triangle inequality for `inducedMatrixNorm`. -/
theorem inducedMatrixNorm_add_le {n m : Type*} [Finite n] [Fintype m]
    (νn : Seminorm ℝ (n → ℝ)) {νm : Seminorm ℝ (m → ℝ)} (hνm : νm.IsDefinite)
    (A B : Matrix n m ℝ) :
    inducedMatrixNorm νn νm (A + B) ≤
      inducedMatrixNorm νn νm A + inducedMatrixNorm νn νm B := by
  refine inducedMatrixNorm_le_of_mulVec_le νn νm (A + B)
    (add_nonneg (inducedMatrixNorm_nonneg _ _ _) (inducedMatrixNorm_nonneg _ _ _)) fun x ↦ ?_
  calc νn ((A + B) *ᵥ x) = νn (A *ᵥ x + B *ᵥ x) := by rw [Matrix.add_mulVec]
    _ ≤ νn (A *ᵥ x) + νn (B *ᵥ x) := map_add_le_add νn _ _
    _ ≤ inducedMatrixNorm νn νm A * νm x + inducedMatrixNorm νn νm B * νm x :=
      add_le_add (apply_mulVec_le_inducedMatrixNorm νn hνm A x)
        (apply_mulVec_le_inducedMatrixNorm νn hνm B x)
    _ = (inducedMatrixNorm νn νm A + inducedMatrixNorm νn νm B) * νm x := by ring

/-- Homogeneity of `inducedMatrixNorm` under scalar multiplication. -/
theorem inducedMatrixNorm_smul {n m : Type*} [Fintype m] (νn : Seminorm ℝ (n → ℝ))
    (νm : Seminorm ℝ (m → ℝ)) (c : ℝ) (A : Matrix n m ℝ) :
    inducedMatrixNorm νn νm (c • A) = |c| * inducedMatrixNorm νn νm A := by
  have heq : {r : ℝ | ∃ x : m → ℝ, νm x ≤ 1 ∧ r = νn ((c • A) *ᵥ x)} =
      (|c| • {r : ℝ | ∃ x : m → ℝ, νm x ≤ 1 ∧ r = νn (A *ᵥ x)}) := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul, Matrix.smul_mulVec,
      map_smul_eq_mul, Real.norm_eq_abs]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨νn (A *ᵥ x), ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [inducedMatrixNorm_def, inducedMatrixNorm_def, heq, Real.sSup_smul_of_nonneg (abs_nonneg c)]
  rfl

/-- Induced matrix norm of `-A` equals that of `A`. -/
@[simp]
theorem inducedMatrixNorm_neg {n m : Type*} [Fintype m] (νn : Seminorm ℝ (n → ℝ))
    (νm : Seminorm ℝ (m → ℝ)) (A : Matrix n m ℝ) :
    inducedMatrixNorm νn νm (-A) = inducedMatrixNorm νn νm A := by
  simpa using inducedMatrixNorm_smul νn νm (-1) A

/-- Submultiplicativity of `inducedMatrixNorm` under matrix multiplication. -/
theorem inducedMatrixNorm_mul_le {n m p : Type*} [Finite n] [Fintype m] [Fintype p]
    (νn : Seminorm ℝ (n → ℝ)) {νm : Seminorm ℝ (m → ℝ)} {νp : Seminorm ℝ (p → ℝ)}
    (hνm : νm.IsDefinite) (hνp : νp.IsDefinite) (A : Matrix n m ℝ) (B : Matrix m p ℝ) :
    inducedMatrixNorm νn νp (A * B) ≤
      inducedMatrixNorm νn νm A * inducedMatrixNorm νm νp B := by
  refine inducedMatrixNorm_le_of_mulVec_le νn νp (A * B)
    (mul_nonneg (inducedMatrixNorm_nonneg _ _ _) (inducedMatrixNorm_nonneg _ _ _)) fun x ↦ ?_
  calc νn ((A * B) *ᵥ x) = νn (A *ᵥ (B *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
    _ ≤ inducedMatrixNorm νn νm A * νm (B *ᵥ x) := apply_mulVec_le_inducedMatrixNorm νn hνm A _
    _ ≤ inducedMatrixNorm νn νm A * (inducedMatrixNorm νm νp B * νp x) := by
      gcongr
      · exact inducedMatrixNorm_nonneg _ _ _
      · exact apply_mulVec_le_inducedMatrixNorm νm hνp B x
    _ = (inducedMatrixNorm νn νm A * inducedMatrixNorm νm νp B) * νp x := by ring

/-- Induced matrix norm of the identity matrix is at most `1`. -/
theorem inducedMatrixNorm_one_le {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) :
    inducedMatrixNorm ν ν (1 : Matrix n n ℝ) ≤ 1 :=
  inducedMatrixNorm_le_of_mulVec_le ν ν 1 zero_le_one fun x ↦ by simp

/-- Induced matrix norm of the identity matrix on a nonempty index type equals `1`. -/
theorem inducedMatrixNorm_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) :
    inducedMatrixNorm ν ν (1 : Matrix n n ℝ) = 1 := by
  refine le_antisymm (inducedMatrixNorm_one_le ν) ?_
  obtain ⟨i⟩ := ‹Nonempty n›
  let e : n → ℝ := Pi.single i 1
  have he_pos : 0 < ν e := hν.pos_of_ne_zero (by
    intro h
    have : (1 : ℝ) = 0 := by simpa [e] using congrFun h i
    norm_num at this)
  have hmem : (1 : ℝ) ∈ {r : ℝ | ∃ x : n → ℝ, ν x ≤ 1 ∧ r = ν ((1 : Matrix n n ℝ) *ᵥ x)} := by
    refine ⟨(ν e)⁻¹ • e, ?_, ?_⟩
    · rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr he_pos.le),
        inv_mul_cancel₀ he_pos.ne']
    · rw [Matrix.one_mulVec, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr he_pos.le),
        inv_mul_cancel₀ he_pos.ne']
  exact le_csSup (bddAbove_inducedMatrixNorm_set ν hν 1) hmem

/-- Power bound $\|A^k\| \le \|A\|^k$ for induced matrix norms. -/
theorem inducedMatrixNorm_pow_le {n : Type*} [Fintype n] [DecidableEq n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) (k : ℕ) :
    inducedMatrixNorm ν ν (A ^ k) ≤ inducedMatrixNorm ν ν A ^ k := by
  induction k with
  | zero => simpa using inducedMatrixNorm_one_le ν
  | succ k ih =>
    rw [pow_succ, pow_succ]
    calc inducedMatrixNorm ν ν (A ^ k * A)
        ≤ inducedMatrixNorm ν ν (A ^ k) * inducedMatrixNorm ν ν A :=
          inducedMatrixNorm_mul_le ν hν hν (A ^ k) A
      _ ≤ inducedMatrixNorm ν ν A ^ k * inducedMatrixNorm ν ν A := by
          gcongr
          exact inducedMatrixNorm_nonneg ν ν A

/-- Definiteness of `inducedMatrixNorm` when both vector seminorms are definite. -/
theorem inducedMatrixNorm_eq_zero_iff {n m : Type*} [Finite n] [Fintype m]
    {νn : Seminorm ℝ (n → ℝ)} {νm : Seminorm ℝ (m → ℝ)} (hνn : νn.IsDefinite)
    (hνm : νm.IsDefinite) (A : Matrix n m ℝ) :
    inducedMatrixNorm νn νm A = 0 ↔ A = 0 := by
  classical
  constructor
  · intro hA
    ext i j
    have hmul := apply_mulVec_le_inducedMatrixNorm νn hνm A (Pi.single j 1)
    rw [hA, zero_mul] at hmul
    have hz : A *ᵥ Pi.single j (1 : ℝ) = 0 :=
      hνn.eq_zero_iff.mp (le_antisymm hmul (apply_nonneg νn _))
    have hcol := congrFun hz i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hcol
  · rintro rfl
    exact inducedMatrixNorm_zero νn νm

/-- Positivity of `inducedMatrixNorm` for a nonzero matrix. -/
theorem inducedMatrixNorm_pos_of_ne_zero {n m : Type*} [Finite n] [Fintype m]
    {νn : Seminorm ℝ (n → ℝ)} {νm : Seminorm ℝ (m → ℝ)} (hνn : νn.IsDefinite)
    (hνm : νm.IsDefinite) {A : Matrix n m ℝ} (hA : A ≠ 0) :
    0 < inducedMatrixNorm νn νm A :=
  lt_of_le_of_ne (inducedMatrixNorm_nonneg νn νm A)
    (fun h ↦ hA ((inducedMatrixNorm_eq_zero_iff hνn hνm A).mp h.symm))

/-- For the maximum norm `normSeminorm ℝ`, `inducedMatrixNorm` agrees with the Mathlib
operator norm (`Matrix.Norms.Operator`). -/
theorem inducedMatrixNorm_normSeminorm_eq {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n m ℝ) :
    inducedMatrixNorm (normSeminorm ℝ (n → ℝ)) (normSeminorm ℝ (m → ℝ)) A =
      (open scoped Matrix.Norms.Operator in ‖A‖) := by
  open scoped Matrix.Norms.Operator in
  refine le_antisymm ?_ ?_
  · exact inducedMatrixNorm_le_of_mulVec_le _ _ A (norm_nonneg A)
      (fun x ↦ Matrix.linfty_opNorm_mulVec A x)
  · by_cases hn : IsEmpty n
    · simp only [Matrix.linfty_opNorm_def, Finset.univ_eq_empty, Finset.sup_empty, bot_eq_zero',
        NNReal.coe_zero]
      exact inducedMatrixNorm_nonneg _ _ A
    · rw [not_isEmpty_iff] at hn
      rw [Matrix.linfty_opNorm_def]
      have hsup : (Finset.univ : Finset n).sup (fun i : n ↦ ∑ j : m, ‖A i j‖₊) ≤
          (Real.toNNReal (inducedMatrixNorm (normSeminorm ℝ (n → ℝ))
            (normSeminorm ℝ (m → ℝ)) A)) := by
        refine Finset.sup_le fun i _ ↦ ?_
        let x : m → ℝ := fun j ↦ if 0 ≤ A i j then 1 else -1
        have hx : normSeminorm ℝ (m → ℝ) x ≤ 1 := by
          rw [coe_normSeminorm, pi_norm_le_iff_of_nonneg zero_le_one]
          intro j
          dsimp [x]
          split_ifs <;> simp
        have hval : ((∑ j : m, ‖A i j‖₊ : ℝ≥0) : ℝ) ≤
            inducedMatrixNorm (normSeminorm ℝ (n → ℝ)) (normSeminorm ℝ (m → ℝ)) A := by
          have hmem : normSeminorm ℝ (n → ℝ) (A *ᵥ x) ∈
              {r : ℝ | ∃ y : m → ℝ, normSeminorm ℝ (m → ℝ) y ≤ 1 ∧
                r = normSeminorm ℝ (n → ℝ) (A *ᵥ y)} := ⟨x, hx, rfl⟩
          have hle := le_csSup (bddAbove_inducedMatrixNorm_set _
            (Seminorm.isDefinite_normSeminorm ℝ (m → ℝ)) A) hmem
          have hsum : ((∑ j : m, ‖A i j‖₊ : ℝ≥0) : ℝ) = |(A *ᵥ x) i| := by
            have h1 : (A *ᵥ x) i = ∑ j : m, |A i j| := by
              simp only [Matrix.mulVec, dotProduct, x]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              split_ifs with hij
              · rw [mul_one, abs_of_nonneg hij]
              · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hij)]
            rw [h1, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)]
            simp
          calc ((∑ j : m, ‖A i j‖₊ : ℝ≥0) : ℝ) = ‖(A *ᵥ x) i‖ := by rw [hsum, Real.norm_eq_abs]
            _ ≤ ‖A *ᵥ x‖ := norm_le_pi_norm (A *ᵥ x) i
            _ = normSeminorm ℝ (n → ℝ) (A *ᵥ x) := by rw [coe_normSeminorm]
            _ ≤ _ := hle
        exact NNReal.coe_le_coe.mp (hval.trans (Real.le_coe_toNNReal _))
      exact (NNReal.coe_le_coe.mpr hsup).trans_eq
        (Real.coe_toNNReal _ (inducedMatrixNorm_nonneg _ _ A))

/-- **Lemma 1 (`lem:SpectralRadius`)**: for every $A \in \mathbb{R}^{n \times n}$ and
$\varepsilon > 0$, there exists an induced matrix norm $\|\cdot\|_\varepsilon$ (coming from a
definite seminorm on $\mathbb{R}^n$) with $\|A\|_\varepsilon \le \rho(A) + \varepsilon$. -/
theorem exists_inducedMatrixNorm_le_realSpectralRadius_add {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : Seminorm ℝ (n → ℝ), ν.IsDefinite ∧
      inducedMatrixNorm ν ν A ≤ A.realSpectralRadius + ε := by
  classical
  open scoped Matrix.Norms.Operator in
  let r : ℝ := A.realSpectralRadius + ε
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos A.realSpectralRadius_nonneg hε
  have hgr : gelfandRadius A < r := by
    rw [← realSpectralRadius_eq_gelfandRadius]
    linarith
  obtain ⟨C, hC, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A hgr
  have hbdd (x : n → ℝ) : BddAbove (Set.range fun k : ℕ ↦ ‖(A ^ k) *ᵥ x‖ / r ^ k) := by
    refine ⟨C * ‖x‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [div_le_iff₀ (pow_pos hr_pos k)]
    calc ‖(A ^ k) *ᵥ x‖ ≤ ‖A ^ k‖ * ‖x‖ := Matrix.linfty_opNorm_mulVec _ x
      _ ≤ (C * r ^ k) * ‖x‖ := by gcongr; exact hpow k
      _ = C * ‖x‖ * r ^ k := by ring
  let ν : Seminorm ℝ (n → ℝ) :=
    { toFun := fun x ↦ ⨆ k : ℕ, ‖(A ^ k) *ᵥ x‖ / r ^ k
      map_zero' := by
        simp only [Matrix.mulVec_zero, norm_zero, zero_div]
        exact ciSup_const
      add_le' := fun x y ↦ by
        refine ciSup_le fun k ↦ ?_
        have h1 : ‖(A ^ k) *ᵥ (x + y)‖ / r ^ k ≤
            ‖(A ^ k) *ᵥ x‖ / r ^ k + ‖(A ^ k) *ᵥ y‖ / r ^ k := by
          rw [Matrix.mulVec_add, ← add_div]
          gcongr
          exact norm_add_le _ _
        exact h1.trans (add_le_add (le_ciSup (hbdd x) k) (le_ciSup (hbdd y) k))
      neg' := fun x ↦ by
        simp [Matrix.mulVec_neg]
      smul' := fun c x ↦ by
        simp only [Matrix.mulVec_smul, norm_smul, Real.norm_eq_abs]
        have heq (k : ℕ) : |c| * ‖(A ^ k) *ᵥ x‖ / r ^ k = |c| * (‖(A ^ k) *ᵥ x‖ / r ^ k) := by
          ring
        simp_rw [heq]
        exact (Real.mul_iSup_of_nonneg (abs_nonneg c) (fun k ↦ ‖(A ^ k) *ᵥ x‖ / r ^ k)).symm }
  have hν_def : ν.IsDefinite := by
    rw [Seminorm.isDefinite_def]
    intro x hx
    have h0 : ‖x‖ ≤ ν x := by
      have hsup : ‖(A ^ 0) *ᵥ x‖ / r ^ 0 ≤ ⨆ k : ℕ, ‖(A ^ k) *ᵥ x‖ / r ^ k := le_ciSup (hbdd x) 0
      simp only [pow_zero, Matrix.one_mulVec, div_one] at hsup
      exact hsup
    rw [hx] at h0
    exact norm_le_zero_iff.mp h0
  refine ⟨ν, hν_def, ?_⟩
  refine inducedMatrixNorm_le_of_mulVec_le ν ν A hr_pos.le fun x ↦ ?_
  refine ciSup_le fun k ↦ ?_
  have hstep : ‖(A ^ k) *ᵥ (A *ᵥ x)‖ / r ^ k = r * (‖(A ^ (k + 1)) *ᵥ x‖ / r ^ (k + 1)) := by
    rw [Matrix.mulVec_mulVec, ← pow_succ, pow_succ r k]
    have hr0 : r ≠ 0 := hr_pos.ne'
    field_simp [hr0]
  rw [hstep]
  exact mul_le_mul_of_nonneg_left (le_ciSup (hbdd x) (k + 1)) hr_pos.le

end InducedMatrixNorm

/-! ### Continuity of matrix inverse (Lemma 2, `Lem:ContinuityOfMatrixInverse`) -/

section MatrixInversePerturbation

/-- **Lemma 2 (`Lem:ContinuityOfMatrixInverse`)**: if $P$ is invertible and
$\|P - \tilde{P}\| \|P^{-1}\| < 1$ in an induced matrix norm, then $\tilde{P}$ is invertible. -/
theorem isUnit_of_inducedMatrixNorm_sub_mul_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) {P Ptilde : Matrix n n ℝ}
    (hP : IsUnit P)
    (hlt : inducedMatrixNorm ν ν (P - Ptilde) * inducedMatrixNorm ν ν P⁻¹ < 1) :
    IsUnit Ptilde := by
  let M : Matrix n n ℝ := P⁻¹ * (P - Ptilde)
  have hM_norm : inducedMatrixNorm ν ν M < 1 := by
    calc inducedMatrixNorm ν ν M
        ≤ inducedMatrixNorm ν ν P⁻¹ * inducedMatrixNorm ν ν (P - Ptilde) :=
          inducedMatrixNorm_mul_le ν hν hν P⁻¹ (P - Ptilde)
      _ = inducedMatrixNorm ν ν (P - Ptilde) * inducedMatrixNorm ν ν P⁻¹ := mul_comm _ _
      _ < 1 := hlt
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hdecomp : P⁻¹ * Ptilde = 1 - M := by
    dsimp [M]
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hPdet, sub_sub_cancel]
  have h1M : IsUnit (1 - M) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hMv : M *ᵥ v = v := by
      have hsub : v - M *ᵥ v = 0 := by simpa [Matrix.sub_mulVec] using hv
      exact (sub_eq_zero.mp hsub).symm
    have hνv : 0 < ν v := hν.pos_of_ne_zero hv0
    have hcontr : ν v < ν v := by
      calc ν v = ν (M *ᵥ v) := by rw [hMv]
        _ ≤ inducedMatrixNorm ν ν M * ν v := apply_mulVec_le_inducedMatrixNorm ν hν M v
        _ < 1 * ν v := mul_lt_mul_of_pos_right hM_norm hνv
        _ = ν v := one_mul _
    exact lt_irrefl _ hcontr
  have hprod : IsUnit (P * (1 - M)) := hP.mul h1M
  have hEq : P * (1 - M) = Ptilde := by
    rw [← hdecomp, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPdet, Matrix.one_mul]
  rwa [hEq] at hprod

/-- Specialization of Lemma 2 (`Lem:ContinuityOfMatrixInverse`) to the induced $\ell^\infty$
matrix norm. -/
theorem isUnit_of_norm_sub_mul_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {P Ptilde : Matrix n n ℝ} (hP : IsUnit P)
    (hlt : (open scoped Matrix.Norms.Operator in ‖P - Ptilde‖ * ‖P⁻¹‖) < 1) :
    IsUnit Ptilde := by
  apply isUnit_of_inducedMatrixNorm_sub_mul_lt_one (Seminorm.isDefinite_normSeminorm ℝ _) hP
  simpa only [inducedMatrixNorm_normSeminorm_eq] using hlt

end MatrixInversePerturbation

end

end Papers.arxiv_2112_13503
