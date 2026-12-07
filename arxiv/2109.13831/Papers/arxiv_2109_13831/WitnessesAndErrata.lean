module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, "T-product Tensor Expander
   Chernoff Bound", arXiv:2109.13831 (v1), https://arxiv.org/abs/2109.13831. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralExpander
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2109_13831.ChernoffBound
public import Papers.arxiv_2109_13831.CompoundNorms
public import Papers.arxiv_2109_13831.ExpanderWalk
public import Papers.arxiv_2109_13831.MajorizationInequalities
public import Papers.arxiv_2109_13831.MajorizationLogIntegral
public import Papers.arxiv_2109_13831.TProduct
public import Papers.arxiv_2109_13831.WolkowiczStyan
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Joint Non-Vacuity Witness and Compiled Errata Counterexamples

This module provides:

1. **Joint non-vacuity witness (`joint_nonvacuity_witness`)**: instantiates Theorem 1
   (`tProduct_expander_chernoff_bound`) and both forms of Corollary 1
   (`tProduct_expander_chernoff_bound_id`, `tProduct_expander_chernoff_bound_id_exp`) on a single
   non-commuting, multi-slice real T-symmetric tensor family `witnessG : Fin 3 → Tensor3 2 2 2 ℝ`
   over the 3-vertex complete spectral expander `(⊤ : SimpleGraph (Fin 3))` (`d = 2, lam = 1 / 2`)
   with `k = 2, κ = 2, r = 1, t = 1 / 100`, and quadratic test function `polyPowFn a 1 2`.
2. **Compiling errata counterexamples**: explicit disproofs on genuine domain objects of eleven
   statement/proof discrepancies in `TProd_Major_Expander_v2.tex`
   (`arXiv:2109.13831v1`):
   - `erratum_eq437_tTrace_ne_sum_tEigenvalues` (Eq. 437: `tTrace` vs `bcircTrace`),
   - `erratum_thm4_real_freq_conjugate_symmetry` (Thm. 4: DFT conjugate symmetry on real
     subspaces),
   - `erratum_thm7_nonmonotone_counterexample` (Thm. 7: omitted monotonicity hypothesis),
   - `erratum_eq1524_kron_vec_trace_mismatch` (Eq. 1524: `IO_{p²} ⊗ Vec(I_m)` trace discrepancy),
   - `erratum_eq1799_norm_exp_ne_exp_norm` (Eq. 1799 / Thm. 1: missing `1 / k` Jensen factor),
   - `erratum_cond4_betaZero_not_gaussian_dominated` (Cond. 4 / Cor. 1: no Gaussian domination of
     `β₀(τ)`),
   - `erratum_eq1837_wolkowicz_styan_missing_k` (Eqs. 177, 1837: Wolkowicz–Styan missing factor
     `k`),
   - `erratum_eq1817_coeff_missing_rpow` (Eq. 1817: omitted `a_l ^ s` power),
   - `erratum_eq1842_sqrt_one_add_sq_neg` (Eqs. 1842, 1845: `√(1 + τ²) ≤ 1 + τ` fails for
     negative `τ`),
   - `erratum_eq178_one_sub_lam_numerator` (Eq. 178 / Lemma 9: misplaced `1 - λ` factor),
   - `erratum_cor1_eq1872_false` (Cor. 1 / Eq. 1872: literal Gaussian tail bound fails).

## Main declarations

- `Papers.arxiv_2109_13831.witnessG`
- `Papers.arxiv_2109_13831.witnessG_not_comm`
- `Papers.arxiv_2109_13831.joint_nonvacuity_witness`
- `Papers.arxiv_2109_13831.realFreqProjLin`
- `Papers.arxiv_2109_13831.erratum_eq437_tTrace_ne_sum_tEigenvalues`
- `Papers.arxiv_2109_13831.erratum_thm4_real_freq_conjugate_symmetry`
- `Papers.arxiv_2109_13831.erratum_thm7_nonmonotone_counterexample`
- `Papers.arxiv_2109_13831.erratum_eq1524_kron_vec_trace_mismatch`
- `Papers.arxiv_2109_13831.erratum_eq1799_norm_exp_ne_exp_norm`
- `Papers.arxiv_2109_13831.erratum_cond4_betaZero_not_gaussian_dominated`
- `Papers.arxiv_2109_13831.erratum_eq1837_wolkowicz_styan_missing_k`
- `Papers.arxiv_2109_13831.erratum_eq1817_coeff_missing_rpow`
- `Papers.arxiv_2109_13831.erratum_eq1842_sqrt_one_add_sq_neg`
- `Papers.arxiv_2109_13831.erratum_eq178_one_sub_lam_numerator`
- `Papers.arxiv_2109_13831.erratum_cor1_eq1872_false`
-/

public section

noncomputable section

open Finset Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Kronecker MatrixOrder ComplexOrder InnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2109_13831

/-! ### 1. Joint Non-Vacuity Witness for Theorem 1 and Corollary 1 -/

section NonVacuityWitness

private def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else b)
    else (if j = 0 then c else d)

/-- Non-commuting real T-symmetric tensor family `witnessG : Fin 3 → Tensor3 2 2 2 ℝ` with
two frontal slices and eigenvalues of `bcirc (witnessG v)` in `[3 / 8, 3 / 4]`. -/
def witnessG : Fin 3 → Tensor3 2 2 2 ℝ
  | 0 => fun s ↦ if s = 0 then mat2 (5 / 8) 0 0 (3 / 8) else mat2 (1 / 8) 0 0 0
  | 1 => fun s ↦ if s = 0 then mat2 (1 / 2) (1 / 8) (1 / 8) (1 / 2) else 0
  | 2 => fun s ↦ if s = 0 then mat2 (1 / 2) 0 0 (1 / 2) else mat2 0 (-(1 / 8)) (-(1 / 8)) 0

/-- The tensor family `witnessG` is genuinely non-commuting under the T-product `⋆ₜ`. -/
theorem witnessG_not_comm : witnessG 0 ⋆ₜ witnessG 1 ≠ witnessG 1 ⋆ₜ witnessG 0 := by
  intro h
  have hentry := congrArg (fun C : Tensor3 2 2 2 ℝ ↦ C 0 0 1) h
  simp only [tMul_eq_sum_slice, Fin.sum_univ_two, Matrix.sum_apply, Matrix.mul_apply,
    Fin.isValue] at hentry
  norm_num at hentry
  simp [witnessG, mat2] at hentry
  norm_num at hentry

private lemma witnessG_isTSymm (v : Fin 3) : IsTSymm (witnessG v) := by
  rw [isTSymm_iff_bcirc_isSymm]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.transpose_apply, bcirc_apply]
  fin_cases v <;> fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [witnessG, mat2]

private lemma witnessG_quad_bounds (v : Fin 3) (x : Fin 2 × Fin 2 → ℝ) :
    (3 / 8 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (bcirc (witnessG v) *ᵥ x) ∧
      x ⬝ᵥ (bcirc (witnessG v) *ᵥ x) ≤ (3 / 4 : ℝ) * (x ⬝ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, bcirc_apply,
    Fin.isValue]
  norm_num
  fin_cases v
  · dsimp only [witnessG, mat2, Matrix.of_apply]
    norm_num
    constructor <;> rw [← sub_nonneg]
    · calc (0 : ℝ) ≤ (1 / 8) * (x (0, 0) + x (1, 0)) ^ 2 + (1 / 8) * x (0, 0) ^ 2 +
          (1 / 8) * x (1, 0) ^ 2 := by positivity
        _ = _ := by ring
    · calc (0 : ℝ) ≤ (1 / 8) * (x (0, 0) - x (1, 0)) ^ 2 + (3 / 8) * x (0, 1) ^ 2 +
          (3 / 8) * x (1, 1) ^ 2 := by positivity
        _ = _ := by ring
  · dsimp only [witnessG, mat2, Matrix.of_apply]
    norm_num
    constructor <;> rw [← sub_nonneg]
    · calc (0 : ℝ) ≤ (1 / 8) * (x (0, 0) + x (0, 1)) ^ 2 +
          (1 / 8) * (x (1, 0) + x (1, 1)) ^ 2 := by positivity
        _ = _ := by ring
    · calc (0 : ℝ) ≤ (1 / 8) * (x (0, 0) - x (0, 1)) ^ 2 + (1 / 8) * x (0, 0) ^ 2 +
          (1 / 8) * x (0, 1) ^ 2 + (1 / 8) * (x (1, 0) - x (1, 1)) ^ 2 +
          (1 / 8) * x (1, 0) ^ 2 + (1 / 8) * x (1, 1) ^ 2 := by positivity
        _ = _ := by ring
  · dsimp only [witnessG, mat2, Matrix.of_apply]
    norm_num
    constructor <;> rw [← sub_nonneg]
    · calc (0 : ℝ) ≤ (1 / 8) * (x (0, 0) - x (1, 1)) ^ 2 +
          (1 / 8) * (x (0, 1) - x (1, 0)) ^ 2 := by positivity
        _ = _ := by ring
    · calc (0 : ℝ) ≤ (1 / 8) * (x (0, 0) + x (1, 1)) ^ 2 + (1 / 8) * x (0, 0) ^ 2 +
          (1 / 8) * x (1, 1) ^ 2 + (1 / 8) * (x (0, 1) + x (1, 0)) ^ 2 +
          (1 / 8) * x (0, 1) ^ 2 + (1 / 8) * x (1, 0) ^ 2 := by positivity
        _ = _ := by ring

private lemma spectrum_mem_Icc_of_dotProduct_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {a b : ℝ}
    (hlo : ∀ x : ι → ℝ, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x))
    (hhi : ∀ x : ι → ℝ, x ⬝ᵥ (M *ᵥ x) ≤ b * (x ⬝ᵥ x)) :
    ∀ μ ∈ spectrum ℝ M, a ≤ μ ∧ μ ≤ b := by
  intro μ hμ
  rw [hM.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨i, rfl⟩ := hμ
  let v : EuclideanSpace ℝ ι := hM.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hM.eigenvectorBasis.norm_eq_one i
  have hvv : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have h1 : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
    exact h1
  have heig : M *ᵥ v.ofLp = hM.eigenvalues i • v.ofLp := hM.mulVec_eigenvectorBasis i
  have hquad : v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = hM.eigenvalues i := by
    rw [heig, dotProduct_smul, smul_eq_mul, hvv, mul_one]
  exact ⟨by simpa [hvv, hquad] using hlo v.ofLp, by simpa [hvv, hquad] using hhi v.ofLp⟩

private lemma posDef_of_dotProduct_pos {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {a : ℝ} (ha : 0 < a)
    (hlo : ∀ x : ι → ℝ, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x)) : M.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hM, fun x hx ↦ ?_⟩
  have hxx : 0 < x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    change 0 < ∑ j, x j * x j
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  exact lt_of_lt_of_le (mul_pos ha hxx) (by simpa using hlo x)

private lemma witnessG_tOpNorm_le (v : Fin 3) : tOpNorm (witnessG v) ≤ 1 := by
  have hS : (bcirc (witnessG v)).IsSymm := (isTSymm_iff_bcirc_isSymm _).mp (witnessG_isTSymm v)
  have hH : (bcirc (witnessG v)).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS
  have hpd : (bcirc (witnessG v)).PosDef :=
    posDef_of_dotProduct_pos hH (by norm_num) fun x ↦ (witnessG_quad_bounds v x).1
  have hspec := spectrum_mem_Icc_of_dotProduct_bounds hH
    (fun x ↦ (witnessG_quad_bounds v x).1) (fun x ↦ (witnessG_quad_bounds v x).2)
  rw [tOpNorm_def, hpd.posSemidef.l2_opNorm_eq_eigenvalues₀_zero]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2 × Fin 2)))
  have hmem : hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ∈ spectrum ℝ (bcirc (witnessG v)) := by
    rw [hH.spectrum_real_eq_range_eigenvalues]
    exact ⟨e ⟨0, Fintype.card_pos⟩, hH.eigenvalues_apply_equivOfCardEq _⟩
  exact (hspec _ hmem).2.trans (by norm_num)

private lemma witnessG_sum_bounds (ω : ℕ → Fin 3) :
    let S : Tensor3 2 2 2 ℝ := ∑ j : Fin 2, witnessG (ω j.1)
    IsTSymm S ∧ IsTPD S ∧
      (∀ μ ∈ spectrum ℝ (bcirc S), (3 / 4 : ℝ) ≤ μ ∧ μ ≤ 3 / 2) := by
  intro S
  have hS_sym : IsTSymm S := by
    rw [isTSymm_iff_bcirc_isSymm]
    have hbc : bcirc S = bcirc (witnessG (ω 0)) + bcirc (witnessG (ω 1)) := by
      simp [S, Fin.sum_univ_two, bcirc_add]
    rw [hbc, Matrix.IsSymm, Matrix.transpose_add]
    exact congrArg₂ (· + ·)
      ((isTSymm_iff_bcirc_isSymm _).mp (witnessG_isTSymm (ω 0)))
      ((isTSymm_iff_bcirc_isSymm _).mp (witnessG_isTSymm (ω 1)))
  have hH : (bcirc S).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((isTSymm_iff_bcirc_isSymm _).mp hS_sym)
  have hlo : ∀ x : Fin 2 × Fin 2 → ℝ, (3 / 4 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (bcirc S *ᵥ x) := by
    intro x
    have hbc : bcirc S = bcirc (witnessG (ω 0)) + bcirc (witnessG (ω 1)) := by
      simp [S, Fin.sum_univ_two, bcirc_add]
    rw [hbc, Matrix.add_mulVec, dotProduct_add]
    have h0 := (witnessG_quad_bounds (ω 0) x).1
    have h1 := (witnessG_quad_bounds (ω 1) x).1
    linarith
  have hhi : ∀ x : Fin 2 × Fin 2 → ℝ, x ⬝ᵥ (bcirc S *ᵥ x) ≤ (3 / 2 : ℝ) * (x ⬝ᵥ x) := by
    intro x
    have hbc : bcirc S = bcirc (witnessG (ω 0)) + bcirc (witnessG (ω 1)) := by
      simp [S, Fin.sum_univ_two, bcirc_add]
    rw [hbc, Matrix.add_mulVec, dotProduct_add]
    have h0 := (witnessG_quad_bounds (ω 0) x).2
    have h1 := (witnessG_quad_bounds (ω 1) x).2
    linarith
  have hpd : IsTPD S := by
    rw [isTPD_iff_bcirc_posDef]
    exact posDef_of_dotProduct_pos hH (by norm_num) hlo
  exact ⟨hS_sym, hpd, spectrum_mem_Icc_of_dotProduct_bounds hH hlo hhi⟩

private lemma witnessG_conds (ω : ℕ → Fin 3) :
    let a : ℕ → ℝ := fun l ↦ if l = 1 then 1 else 0
    let S : Tensor3 2 2 2 ℝ := ∑ j : Fin 2, witnessG (ω j.1)
    let t : ℝ := 1 / 100
    tLe (tExp (t • tCfc (polyPowFn a 1 2) S)) (tCfc (polyPowFn a 1 2) (tExp (t • S))) ∧
      IsTPD (tCfc (polyPowFn a 1 2) S) := by
  intro a S t
  obtain ⟨hS_sym, hS_tpd, hspec⟩ := witnessG_sum_bounds ω
  have hB_pd : (bcirc S).PosDef := (isTPD_iff_bcirc_posDef S).mp hS_tpd
  have hB_herm : (bcirc S).IsHermitian := hB_pd.isHermitian
  have hB_sa : IsSelfAdjoint (bcirc S) := Matrix.isHermitian_iff_isSelfAdjoint.mp hB_herm
  have hf_val : ∀ μ ∈ spectrum ℝ (bcirc S), polyPowFn a 1 2 μ = μ ^ 2 := by
    intro μ _
    simp [polyPowFn_def, a]
  have hcfc_sq : cfc (polyPowFn a 1 2) (bcirc S) = bcirc S * bcirc S := by
    rw [cfc_congr hf_val, cfc_pow_id (bcirc S) 2 hB_sa, sq]
  have hTPD_sq : IsTPD (tCfc (polyPowFn a 1 2) S) := by
    rw [isTPD_iff_bcirc_posDef, bcirc_tCfc, hcfc_sq]
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
    · exact Matrix.isHermitian_iff_isSymm.mpr
        (by rw [Matrix.IsSymm, Matrix.transpose_mul, hB_herm.isSymm])
    · have hBx_ne : bcirc S *ᵥ x ≠ 0 := by
        intro h0
        have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hB_pd).2 hx
        rw [h0, dotProduct_zero] at hpos
        exact lt_irrefl _ hpos
      have hdot : star x ⬝ᵥ ((bcirc S * bcirc S) *ᵥ x) = (bcirc S *ᵥ x) ⬝ᵥ (bcirc S *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        simp only [star_trivial]
        have htr : x ᵥ* bcirc S = bcirc S *ᵥ x := by
          rw [← Matrix.mulVec_transpose, hB_herm.isSymm]
        rw [htr]
      rw [hdot]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hBx_ne
      change 0 < ∑ j, (bcirc S *ᵥ x) j * (bcirc S *ᵥ x) j
      exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _)
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  refine ⟨?_, hTPD_sq⟩
  let _ : NormedAlgebra ℝ (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :=
    Matrix.l2OpNormedAlgebraReal
  have hf_cont : Continuous (polyPowFn a 1 2) := by
    have hfn : polyPowFn a 1 2 = fun x : ℝ ↦ (a 0 * x ^ 0 + a 1 * x ^ 1) ^ (2 : ℝ) := by
      ext x; simp [polyPowFn_def, Finset.sum_range_succ]
    rw [hfn]
    exact (Real.continuous_rpow_const (by norm_num)).comp
      ((continuous_const.mul (continuous_pow 0)).add (continuous_const.mul (continuous_pow 1)))
  have hexp_lhs : NormedSpace.exp (t • cfc (polyPowFn a 1 2) (bcirc S)) =
      cfc (fun μ : ℝ ↦ Real.exp (t * polyPowFn a 1 2 μ)) (bcirc S) := by
    have hH1 : IsSelfAdjoint (t • cfc (polyPowFn a 1 2) (bcirc S)) :=
      (show IsSelfAdjoint t from star_trivial t).smul (isHermitian_cfc _ _).isSelfAdjoint
    rw [← CFC.real_exp_eq_normedSpace_exp hH1, ← cfc_const_mul t (polyPowFn a 1 2) (bcirc S)
        hf_cont.continuousOn,
      ← cfc_comp' Real.exp (fun μ ↦ t * polyPowFn a 1 2 μ) (bcirc S)
        Real.continuous_exp.continuousOn (continuous_const.mul hf_cont).continuousOn]
  have hexp_rhs : cfc (polyPowFn a 1 2) (NormedSpace.exp (t • bcirc S)) =
      cfc (fun μ : ℝ ↦ polyPowFn a 1 2 (Real.exp (t * μ))) (bcirc S) := by
    have hH2 : IsSelfAdjoint (t • bcirc S) :=
      (show IsSelfAdjoint t from star_trivial t).smul hB_sa
    rw [← CFC.real_exp_eq_normedSpace_exp hH2,
      ← cfc_comp_const_mul t Real.exp (bcirc S) Real.continuous_exp.continuousOn hB_sa,
      ← cfc_comp' (polyPowFn a 1 2) (fun μ ↦ Real.exp (t * μ)) (bcirc S)
        hf_cont.continuousOn
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn]
  have hsub_cfc : bcirc (tCfc (polyPowFn a 1 2) (tExp (t • S)) -
        tExp (t • tCfc (polyPowFn a 1 2) S)) =
      cfc (fun μ : ℝ ↦ polyPowFn a 1 2 (Real.exp (t * μ)) -
        Real.exp (t * polyPowFn a 1 2 μ)) (bcirc S) := by
    rw [bcirc_sub, bcirc_tCfc, bcirc_tExp, bcirc_smul, bcirc_tExp, bcirc_smul, bcirc_tCfc,
      hexp_lhs, hexp_rhs,
      cfc_sub (fun μ ↦ polyPowFn a 1 2 (Real.exp (t * μ)))
        (fun μ ↦ Real.exp (t * polyPowFn a 1 2 μ)) (bcirc S)]
  change IsTPSD (tCfc (polyPowFn a 1 2) (tExp (t • S)) - tExp (t • tCfc (polyPowFn a 1 2) S))
  rw [isTPSD_iff_bcirc_posSemidef, hsub_cfc, ← Matrix.nonneg_iff_posSemidef]
  refine cfc_nonneg fun μ hμ ↦ ?_
  rw [sub_nonneg, hf_val μ hμ]
  have hexp_sq : polyPowFn a 1 2 (Real.exp (t * μ)) = Real.exp (2 * t * μ) := by
    simp only [polyPowFn_def, a, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, pow_zero, mul_one, pow_one, ↓reduceIte]
    rw [show (if (0 : ℕ) = 1 then (1 : ℝ) else 0) = 0 from rfl, zero_add, one_mul,
      Real.rpow_two, sq, ← Real.exp_add]
    congr 1; ring
  rw [hexp_sq, Real.exp_le_exp]
  have hμ_lo : (3 / 4 : ℝ) ≤ μ := (hspec μ hμ).1
  have hμ_hi : μ ≤ 3 / 2 := (hspec μ hμ).2
  dsimp only [t]
  nlinarith

/-- Joint non-vacuity witness instantiating Theorem 1 (`tProduct_expander_chernoff_bound`) and
both forms of Corollary 1 (`tProduct_expander_chernoff_bound_id`,
`tProduct_expander_chernoff_bound_id_exp`) on the non-commuting tensor family `witnessG` over
`(⊤ : SimpleGraph (Fin 3))` (`d = 2, lam = 1 / 2, m = 2, p = 2, k = 2, κ = 2, r = 1, t = 1 / 100`).
-/
theorem joint_nonvacuity_witness (ϑ : ℝ) :
    let G : SimpleGraph (Fin 3) := ⊤
    let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander
      (show G.IsSpectralExpander 2 (2 * (1 / 2 : ℝ)) by
        simpa using SimpleGraph.isSpectralExpander_top_fin_three) (by norm_num)
    let a : ℕ → ℝ := fun l ↦ if l = 1 then 1 else 0
    (witnessG 0 ⋆ₜ witnessG 1 ≠ witnessG 1 ⋆ₜ witnessG 0) ∧
    ((stationaryWalkLaw G hdeg).real
        {ω | ϑ ≤ tKyFanNorm 2 (tCfc (polyPowFn a 1 2) (∑ j : Fin 2, witnessG (ω j.1)))} ≤
      (1 + 1 : ℝ) ^ ((2 : ℝ) - 1) * Real.exp (-(ϑ * (1 / 100 : ℝ) / 2)) *
        (a 0 ^ (2 : ℝ) + ((2 * 2 : ℝ) + Real.sqrt (((2 * 2 - 2 : ℕ) : ℝ) * 2 * 2 / 2)) *
          (2 * Real.pi /
            (Real.pi - 2 * 2 * 1 * 2 * 1 * (1 + 8 / (1 - (1 / 2 : ℝ))) * (1 / 100))) *
          ∑ l ∈ Finset.Icc 1 1, a l ^ (2 : ℝ) *
            Real.exp (4 * 2 / (1 - (1 / 2 : ℝ)) +
              2 * 2 * (l : ℝ) * 2 * 1 * (1 + 8 / (1 - (1 / 2 : ℝ))) * (1 / 100)))) ∧
    ((stationaryWalkLaw G hdeg).real {ω | ϑ ≤ tKyFanNorm 2 (∑ j : Fin 2, witnessG (ω j.1))} ≤
      ((2 * 2 : ℝ) + Real.sqrt (((2 * 2 - 2 : ℕ) : ℝ) * 2 * 2 / 2)) *
        (2 * Real.pi /
          (Real.pi - 2 * 2 * 1 * (1 + 8 / (1 - (1 / 2 : ℝ))) * (1 / 100))) *
        Real.exp (4 * 2 / (1 - (1 / 2 : ℝ)) +
          2 * 2 * 1 * (1 + 8 / (1 - (1 / 2 : ℝ))) * (1 / 100) - ϑ * (1 / 100 : ℝ) / 2)) ∧
    ((stationaryWalkLaw G hdeg).real {ω | ϑ ≤ tKyFanNorm 2 (∑ j : Fin 2, witnessG (ω j.1))} ≤
      4 * ((2 * 2 : ℝ) + Real.sqrt (((2 * 2 - 2 : ℕ) : ℝ) * 2 * 2 / 2)) *
        Real.exp (4 * 2 / (1 - (1 / 2 : ℝ)) + Real.pi / 2 -
          Real.pi * ϑ / (2 * 2 * (2 * 2 * 1 * (1 + 8 / (1 - (1 / 2 : ℝ))))))) := by
  dsimp only
  have hG : (⊤ : SimpleGraph (Fin 3)).IsSpectralExpander 2 (2 * (1 / 2 : ℝ)) := by
    simpa using SimpleGraph.isSpectralExpander_top_fin_three
  have hpd : let hdeg : ∀ v, 0 < (⊤ : SimpleGraph (Fin 3)).degree v :=
        degree_pos_of_isSpectralExpander hG (by norm_num)
      ∀ᵐ ω ∂(stationaryWalkLaw (⊤ : SimpleGraph (Fin 3)) hdeg),
        IsTPD (∑ j : Fin 2, witnessG (ω j.1)) :=
    ae_of_all _ fun ω ↦ (witnessG_sum_bounds ω).2.1
  have hcond1 : let hdeg : ∀ v, 0 < (⊤ : SimpleGraph (Fin 3)).degree v :=
        degree_pos_of_isSpectralExpander hG (by norm_num)
      ∀ᵐ ω ∂(stationaryWalkLaw (⊤ : SimpleGraph (Fin 3)) hdeg),
        tLe (tExp ((1 / 100 : ℝ) •
            tCfc (polyPowFn (fun l ↦ if l = 1 then (1 : ℝ) else 0) 1 2)
              (∑ j : Fin 2, witnessG (ω j.1))))
          (tCfc (polyPowFn (fun l ↦ if l = 1 then (1 : ℝ) else 0) 1 2)
            (tExp ((1 / 100 : ℝ) • ∑ j : Fin 2, witnessG (ω j.1)))) :=
    ae_of_all _ fun ω ↦ (witnessG_conds ω).1
  have hcond2 : let hdeg : ∀ v, 0 < (⊤ : SimpleGraph (Fin 3)).degree v :=
        degree_pos_of_isSpectralExpander hG (by norm_num)
      ∀ᵐ ω ∂(stationaryWalkLaw (⊤ : SimpleGraph (Fin 3)) hdeg),
        IsTPD (tCfc (polyPowFn (fun l ↦ if l = 1 then (1 : ℝ) else 0) 1 2)
          (∑ j : Fin 2, witnessG (ω j.1))) :=
    ae_of_all _ fun ω ↦ (witnessG_conds ω).2
  have ha : ∀ l ≤ 1, 0 ≤ (if l = 1 then (1 : ℝ) else 0) := fun l _ ↦ by
    split_ifs <;> norm_num
  have ht1 : 2 * (2 : ℝ) * 1 * 2 * 1 * (1 + 8 / (1 - (1 / 2 : ℝ))) * (1 / 100) < Real.pi := by
    linarith [Real.pi_gt_three]
  have ht2 : 2 * (2 : ℝ) * 1 * (1 + 8 / (1 - (1 / 2 : ℝ))) * (1 / 100) < Real.pi := by
    linarith [Real.pi_gt_three]
  refine ⟨witnessG_not_comm, ?_, ?_, ?_⟩
  · simpa using tProduct_expander_chernoff_bound (k := 2) (ϑ := ϑ) hG (by norm_num) (by norm_num)
      witnessG_isTSymm witnessG_tOpNorm_le ha (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by simpa using ht1) hcond1 hcond2
  · simpa using tProduct_expander_chernoff_bound_id (k := 2) (ϑ := ϑ) hG (by norm_num)
      (by norm_num) witnessG_isTSymm witnessG_tOpNorm_le (by norm_num) (by norm_num) (by norm_num)
      (by simpa using ht2) hpd
  · simpa using tProduct_expander_chernoff_bound_id_exp (k := 2) (ϑ := ϑ) hG (by norm_num)
      (by norm_num) witnessG_isTSymm witnessG_tOpNorm_le (by norm_num) (by norm_num) hpd

end NonVacuityWitness

/-! ### 2. Compiling Errata Counterexamples -/

section ErrataCounterexamples

private lemma tKyFanNorm_smul_eq {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) (c : 𝕜)
    (C : Tensor3 m n p 𝕜) : tKyFanNorm k (c • C) = ‖c‖ * tKyFanNorm k C := by
  rw [tKyFanNorm_eq_tUnitarilyInvariantNorm, tUnitarilyInvariantNorm_def, bcirc_smul, map_smul,
    TauCeti.UnitarilyInvariantSeminorm.kyFan_apply, LinearMap.kyFanSum_smul,
    ← TauCeti.UnitarilyInvariantSeminorm.kyFan_apply (𝕜 := 𝕜),
    ← tUnitarilyInvariantNorm_def, ← tKyFanNorm_eq_tUnitarilyInvariantNorm]

/-- **Erratum 1 (`TProd_Major_Expander_v2.tex:437`, Eq. 437)**:
`tTrace (tOne 1 2 ℝ) = 1 ≠ 2 = ∑ i, tEigenvalues _ i`; the sum of all T-eigenvalues equals
`bcircTrace`, not `tTrace` (`∑_k (C k).trace`). -/
theorem erratum_eq437_tTrace_ne_sum_tEigenvalues :
    ∃ (C : Tensor3 1 1 2 ℝ) (hC : IsTSymm C),
      tTrace C = 1 ∧ (∑ i, tEigenvalues hC i) = 2 ∧ tTrace C ≠ ∑ i, tEigenvalues hC i := by
  let C : Tensor3 1 1 2 ℝ := tOne 1 2 ℝ
  have hC : IsTSymm C := by
    rw [isTSymm_iff_bcirc_isSymm, bcirc_tOne]
    exact Matrix.isSymm_one
  have htr : tTrace C = 1 := by
    simp [C, tTrace_def, tOne_def, Fin.sum_univ_two]
  have heig : ∑ i, tEigenvalues hC i = 2 := by
    rw [← bcircTrace_eq_sum_tEigenvalues hC, bcircTrace_def, show C = tOne 1 2 ℝ from rfl,
      bcirc_tOne, Matrix.trace_one]
    simp [Fintype.card_prod]
  exact ⟨C, hC, htr, heig, by rw [htr, heig]; norm_num⟩

/-- Real-linear projection onto the `i`-th DFT frequency mode for `Tensor3 2 1 3 ℝ`. -/
noncomputable def realFreqProjLin (i : Fin 3) :
    Tensor3 2 1 3 ℝ →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun X := freqVec (tToComplex X) i
  map_add' X Y := by
    apply WithLp.ofLp_injective 2; ext a
    simp only [PiLp.add_apply, freqVec_apply, Matrix.mulVec, dotProduct]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by
      simp [Complex.ofReal_add, mul_add]
  map_smul' c X := by
    apply WithLp.ofLp_injective 2; ext a
    simp only [RingHom.id_apply, PiLp.smul_apply, freqVec_apply, Matrix.mulVec, dotProduct,
      Complex.real_smul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by
      simp only [tToComplex_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_mul]
      ring

private noncomputable def conjEuclideanEquiv :
    EuclideanSpace ℂ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun x := WithLp.toLp 2 fun a ↦ starRingEnd ℂ (x a)
  invFun x := WithLp.toLp 2 fun a ↦ starRingEnd ℂ (x a)
  left_inv x := by apply WithLp.ofLp_injective 2; ext a; simp
  right_inv x := by apply WithLp.ofLp_injective 2; ext a; simp
  map_add' x y := by apply WithLp.ofLp_injective 2; ext a; simp
  map_smul' c x := by apply WithLp.ofLp_injective 2; ext a; simp [Complex.real_smul]

private lemma realFreqProjLin_neg_eq (X : Tensor3 2 1 3 ℝ) :
    realFreqProjLin 2 X = conjEuclideanEquiv (realFreqProjLin 1 X) := by
  apply WithLp.ofLp_injective 2; ext a
  simp only [realFreqProjLin, conjEuclideanEquiv, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.coe_mk, WithLp.ofLp_toLp, freqVec_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type]
  simp_rw [map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [dftKron_def, Matrix.kroneckerMap_apply, Matrix.posDFTMatrix_apply, Matrix.one_apply,
    tToComplex_apply, map_mul, map_inv₀, Complex.conj_ofReal]
  have h1 : starRingEnd ℂ (if a = b then (1 : ℂ) else 0) = if a = b then 1 else 0 := by
    split_ifs <;> simp
  have hexp :
      Complex.exp (2 * Real.pi * Complex.I * (((2 : Fin 3) : ℕ) : ℂ) * (d : ℂ) / (3 : ℕ)) =
        starRingEnd ℂ
          (Complex.exp (2 * Real.pi * Complex.I * (((1 : Fin 3) : ℕ) : ℂ) * (d : ℂ) /
            (3 : ℕ))) := by
    rw [← Complex.exp_conj]
    have hconj : starRingEnd ℂ
        (2 * (Real.pi : ℂ) * Complex.I * (((1 : Fin 3) : ℕ) : ℂ) * (d : ℂ) / (3 : ℕ)) =
        -(2 * Real.pi * Complex.I * 1 * (d : ℂ) / 3) := by
      simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_natCast,
        neg_div]
    have hpow : Complex.exp (2 * Real.pi * Complex.I * (d : ℂ)) = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) =
          (d : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I d
    have heq : 2 * (Real.pi : ℂ) * Complex.I * (((2 : Fin 3) : ℕ) : ℂ) * (d : ℂ) / (3 : ℕ) =
        2 * Real.pi * Complex.I * (d : ℂ) +
          (-(2 * Real.pi * Complex.I * 1 * (d : ℂ) / 3)) := by
      simp only [Fin.val_two, Nat.cast_ofNat]
      ring
    rw [hconj, heq, Complex.exp_add, hpow, one_mul]
  rw [h1, hexp]

/-- **Erratum 2 (`TProd_Major_Expander_v2.tex:469–476`, Thm. 4)**:
Conjugate symmetry of the DFT forces every real subspace `V : Submodule ℝ (Tensor3 2 1 3 ℝ)`
to have identical real dimensions at conjugate frequencies `1` and `2 = -1 mod 3`, so real
subspaces cannot prescribe independent frequency-mode dimensions `k₁ ≠ k₂`. -/
theorem erratum_thm4_real_freq_conjugate_symmetry :
    (∀ V : Submodule ℝ (Tensor3 2 1 3 ℝ),
      Module.finrank ℝ (V.map (realFreqProjLin 1)) =
        Module.finrank ℝ (V.map (realFreqProjLin 2))) ∧
      ¬ ∃ V : Submodule ℝ (Tensor3 2 1 3 ℝ),
        Module.finrank ℝ (V.map (realFreqProjLin 1)) = 2 ∧
          Module.finrank ℝ (V.map (realFreqProjLin 2)) = 4 := by
  have hforall : ∀ V : Submodule ℝ (Tensor3 2 1 3 ℝ),
      Module.finrank ℝ (V.map (realFreqProjLin 1)) =
        Module.finrank ℝ (V.map (realFreqProjLin 2)) := fun V ↦ by
    have hcomp : realFreqProjLin 2 = conjEuclideanEquiv.toLinearMap.comp (realFreqProjLin 1) :=
      LinearMap.ext realFreqProjLin_neg_eq
    rw [hcomp, Submodule.map_comp]
    exact (conjEuclideanEquiv.finrank_map_eq _).symm
  exact ⟨hforall, fun ⟨V, h1, h2⟩ ↦ by have := hforall V; omega⟩

/-- **Erratum 3 (`TProd_Major_Expander_v2.tex:838–856`, Thm. 7)**:
Without non-decreasing (`MonotoneOn`) assumptions on `f` and `g`, weak log-majorization against the
logarithmic integral average fails to imply either the geometric-mean or arithmetic-mean norm
inequality (`not_weakLogMajorization_imp_nonmonotone`). -/
theorem erratum_thm7_nonmonotone_counterexample :
    ∃ (ν : Measure Unit) (_ : IsProbabilityMeasure ν)
      (C : Tensor3 1 1 1 ℝ) (hC : IsTPD C)
      (D : Unit → Tensor3 1 1 1 ℝ) (hD : ∀ τ, IsTPD (D τ))
      (N : TauCeti.UnitarilyInvariantSeminorm ℝ
        (EuclideanSpace ℝ (Fin 1 × Fin 1)) (EuclideanSpace ℝ (Fin 1 × Fin 1)))
      (f : ℝ → ℝ),
      AEMeasurable D ν ∧ (∀ τ i, (1 : ℝ) ≤ tEigenvalues (hD τ).1 i) ∧
      (∀ τ, tOpNorm (D τ) ≤ 2) ∧
      TauCeti.IsLogMajorizedBy (tEigenvalues hC.1)
        (fun i ↦ Real.exp (∫ τ, Real.log (tEigenvalues (hD τ).1 i) ∂ν)) ∧
      ContinuousOn f (Set.Ioi 0) ∧ (∀ x > 0, 0 < f x) ∧
      ConvexOn ℝ Set.univ (fun x ↦ Real.log (f (Real.exp x))) ∧
      ConvexOn ℝ Set.univ (fun x ↦ f (Real.exp x)) ∧
      ¬ (tUnitarilyInvariantNorm N (tCfc f C) ≤
          Real.exp (∫ τ, Real.log (tUnitarilyInvariantNorm N (tCfc f (D τ))) ∂ν)) ∧
      ¬ (tUnitarilyInvariantNorm N (tCfc f C) ≤
          ∫ τ, tUnitarilyInvariantNorm N (tCfc f (D τ)) ∂ν) :=
  not_weakLogMajorization_imp_nonmonotone

/-- **Erratum 4 (`TProd_Major_Expander_v2.tex:1495–1528`, Eq. 1524)**:
Using `IO_{p²} ⊗ Vec(I_m)` (with `IO_4` having four `1`s in column 0 per Eq. 1498) on
`B = C = tOne 1 2 ℝ` gives bilinear form `4`, which matches neither `tTrace (C ⋆ₜ Bᵀ) = 1` nor
`bcircTrace (C ⋆ₜ Bᵀ) = 2`. -/
theorem erratum_eq1524_kron_vec_trace_mismatch :
    let ioFour : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let vecOne : Matrix (Fin 1) (Fin 1) ℝ := 1
    let u : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ := ioFour ⊗ₖ vecOne
    let B : Tensor3 1 1 2 ℝ := tOne 1 2 ℝ
    (uᵀ * (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ) * u) (0, 0) (0, 0) = 4 ∧
      tTrace (B ⋆ₜ tTranspose B) = 1 ∧ bcircTrace (B ⋆ₜ tTranspose B) = 2 := by
  intro ioFour vecOne u B
  have h1 : (uᵀ * (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ) * u) (0, 0) (0, 0) = 4 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, u, ioFour, vecOne,
      kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, mul_one,
      Fintype.sum_prod_type, Fin.sum_univ_one]
    simp
  have hBB : B ⋆ₜ tTranspose B = B := by
    apply bcirc_injective
    rw [bcirc_tMul, bcirc_tTranspose, show bcirc B = 1 from bcirc_tOne,
      Matrix.transpose_one, Matrix.mul_one]
  refine ⟨h1, ?_, ?_⟩
  · rw [hBB]; simp [B, tTrace_def, tOne_def, Fin.sum_univ_two]
  · rw [hBB, bcircTrace_def, show B = tOne 1 2 ℝ from rfl, bcirc_tOne, Matrix.trace_one]
    simp [Fintype.card_prod]

/-- **Erratum 5 (`TProd_Major_Expander_v2.tex:177, 1799`, Eq. 1799)**:
`‖exp(t • Y)‖_{(k)} ≠ exp(t * ‖Y‖_{(k)})` for `k ≥ 2`: for `Y = tOne 1 2 ℝ`, `k = 2`, `t = 1`,
`‖exp(Y)‖_{(2)} = 2 * e < e^2 = exp(‖Y‖_{(2)})`, so the exponential event equality in Eq. 1799
fails (`1 ≠ 0` on `ϑ = 2`). -/
theorem erratum_eq1799_norm_exp_ne_exp_norm :
    let Y : Tensor3 1 1 2 ℝ := tOne 1 2 ℝ
    IsTPD Y ∧
      tKyFanNorm 2 (tExp ((1 : ℝ) • Y)) = 2 * Real.exp 1 ∧
      Real.exp (1 * tKyFanNorm 2 Y) = Real.exp 2 ∧
      tKyFanNorm 2 (tExp ((1 : ℝ) • Y)) < Real.exp (1 * tKyFanNorm 2 Y) := by
  intro Y
  have hY_tpd : IsTPD Y := by
    rw [isTPD_iff_bcirc_posDef, bcirc_tOne]; exact Matrix.PosDef.one
  have hk_Y : tKyFanNorm 2 Y = 2 := by
    simpa using tKyFanNorm_tOne_eq (m := 1) (p := 2) (k := 2) (𝕜 := ℝ) (by norm_num)
  have hexp_eq : tExp ((1 : ℝ) • Y) = Real.exp 1 • Y := by
    apply bcirc_injective
    rw [bcirc_tExp, bcirc_smul, bcirc_smul, bcirc_tOne, one_smul, smul_one_eq_diagonal]
    conv_lhs => rw [← Matrix.diagonal_one, Matrix.exp_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [hij, Real.exp_eq_exp_ℝ]
  have hk_exp : tKyFanNorm 2 (tExp ((1 : ℝ) • Y)) = 2 * Real.exp 1 := by
    rw [hexp_eq, tKyFanNorm_smul_eq, Real.norm_of_nonneg (Real.exp_pos 1).le, hk_Y, mul_comm]
  have hlt : 2 * Real.exp 1 < Real.exp 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    calc 2 * Real.exp 1 < Real.exp 1 * Real.exp 1 :=
          mul_lt_mul_of_pos_right h2 (Real.exp_pos 1)
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  exact ⟨hY_tpd, hk_exp, by rw [hk_Y]; norm_num, by rw [hk_exp, hk_Y]; norm_num; exact hlt⟩

/-- **Erratum 6 (`TProd_Major_Expander_v2.tex:170, 1854, 1872`, Condition 4 & Corollary 1)**:
`betaZero τ = π / (2 (cosh(π τ) + 1))` decays only singly-exponentially (`~ π e^{-π|τ|}`) and
cannot be bounded by any Gaussian `(C / (σ √(2π))) exp(-τ² / (2σ²))`. -/
theorem erratum_cond4_betaZero_not_gaussian_dominated :
    ¬ ∃ (C σ : ℝ), 0 < C ∧ 0 < σ ∧
      ∀ τ : ℝ, betaZero τ ≤
        (C / (σ * Real.sqrt (2 * Real.pi))) * Real.exp (-(τ ^ 2) / (2 * σ ^ 2)) := by
  rintro ⟨C, σ, hC, hσ, hbound⟩
  let A : ℝ := C / (σ * Real.sqrt (2 * Real.pi))
  have hA : 0 < A := by positivity
  let M : ℝ := |Real.log (4 * A / Real.pi)| + 1
  let τ : ℝ := max 1 (2 * σ ^ 2 * (Real.pi + M))
  have hτ1 : 1 ≤ τ := le_max_left _ _
  have hτ0 : 0 ≤ τ := by linarith
  have hτ_big : Real.pi + M ≤ τ / (2 * σ ^ 2) := by
    have h2σ : 0 < 2 * σ ^ 2 := by positivity
    rw [le_div_iff₀ h2σ, mul_comm]
    exact le_max_right 1 _
  have hquad : M ≤ τ ^ 2 / (2 * σ ^ 2) - Real.pi * τ := by
    have hmul : τ * M ≤ τ * (τ / (2 * σ ^ 2) - Real.pi) :=
      mul_le_mul_of_nonneg_left (by linarith) hτ0
    have hM1 : M ≤ τ * M := le_mul_of_one_le_left (by positivity) hτ1
    refine hM1.trans (hmul.trans_eq ?_)
    ring
  have hlog : Real.log (4 * A / Real.pi) < τ ^ 2 / (2 * σ ^ 2) - Real.pi * τ := by
    have := le_abs_self (Real.log (4 * A / Real.pi))
    dsimp only [M] at hquad
    linarith
  have hexp_gt : 4 * A / Real.pi < Real.exp (τ ^ 2 / (2 * σ ^ 2) - Real.pi * τ) := by
    rw [← Real.exp_log (by positivity : 0 < 4 * A / Real.pi)]
    exact Real.exp_lt_exp.mpr hlog
  have hcosh_le : Real.cosh (Real.pi * τ) ≤ Real.exp (Real.pi * τ) := by
    rw [Real.cosh_eq]
    have hneg : Real.exp (-(Real.pi * τ)) ≤ Real.exp (Real.pi * τ) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    linarith
  have h1_le : 1 ≤ Real.exp (Real.pi * τ) := Real.one_le_exp (mul_nonneg Real.pi_pos.le hτ0)
  have hden_le : 2 * (Real.cosh (Real.pi * τ) + 1) ≤ 4 * Real.exp (Real.pi * τ) := by linarith
  have hbeta_lo : (Real.pi / 4) * Real.exp (-(Real.pi * τ)) ≤ betaZero τ := by
    rw [betaZero_def, Real.exp_neg]
    calc (Real.pi / 4) * (Real.exp (Real.pi * τ))⁻¹
        = Real.pi / (4 * Real.exp (Real.pi * τ)) := by ring
      _ ≤ Real.pi / (2 * (Real.cosh (Real.pi * τ) + 1)) :=
          div_le_div_of_nonneg_left Real.pi_pos.le
            (by linarith [Real.cosh_pos (Real.pi * τ)]) hden_le
  have hcomb := hbeta_lo.trans (hbound τ)
  have hcomb2 : (Real.pi / 4) * Real.exp (τ ^ 2 / (2 * σ ^ 2) - Real.pi * τ) ≤ A := by
    have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (τ ^ 2 / (2 * σ ^ 2))).le
    have hl : (Real.pi / 4) * Real.exp (-(Real.pi * τ)) * Real.exp (τ ^ 2 / (2 * σ ^ 2)) =
        (Real.pi / 4) * Real.exp (τ ^ 2 / (2 * σ ^ 2) - Real.pi * τ) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hr : A * Real.exp (-(τ ^ 2) / (2 * σ ^ 2)) * Real.exp (τ ^ 2 / (2 * σ ^ 2)) = A := by
      rw [mul_assoc, ← Real.exp_add, show -(τ ^ 2) / (2 * σ ^ 2) + τ ^ 2 / (2 * σ ^ 2) = 0 by
        ring, Real.exp_zero, mul_one]
    rwa [hl, hr] at hmul
  have hcomb3 : Real.exp (τ ^ 2 / (2 * σ ^ 2) - Real.pi * τ) ≤ 4 * A / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith
  linarith

/-- **Erratum 7 (`TProd_Major_Expander_v2.tex:177, 1837`, Eqs. 177 and 1837)**:
Omitting the factor `k` from the Wolkowicz–Styan bound produces an upper bound strictly smaller than
`tKyFanNorm 2 (tOne 1 2 ℝ) = 2` under both `bcircTrace` and `tTrace`. -/
theorem erratum_eq1837_wolkowicz_styan_missing_k :
    let X : Tensor3 1 1 2 ℝ := tOne 1 2 ℝ
    IsTPD X ∧
      ((1 : ℝ) / (1 * 2 : ℕ)) * bcircTrace X +
          Real.sqrt (((1 * 2 - 2 : ℕ) : ℝ) / (2 * (1 * 2 : ℕ)) * bcircTrace (X ⋆ₜ X)) <
        tKyFanNorm 2 X ∧
      ((1 : ℝ) / (1 * 2 : ℕ)) * tTrace X +
          Real.sqrt (((1 * 2 - 2 : ℕ) : ℝ) / (2 * (1 * 2 : ℕ)) * tTrace (X ⋆ₜ X)) <
        tKyFanNorm 2 X := by
  intro X
  have hX_tpd : IsTPD X := by rw [isTPD_iff_bcirc_posDef, bcirc_tOne]; exact Matrix.PosDef.one
  have hk2 : tKyFanNorm 2 X = 2 := by
    simpa using tKyFanNorm_tOne_eq (m := 1) (p := 2) (k := 2) (𝕜 := ℝ) (by norm_num)
  have hXX : X ⋆ₜ X = X := by
    apply bcirc_injective; rw [bcirc_tMul, show bcirc X = 1 from bcirc_tOne, Matrix.mul_one]
  have hbc : bcircTrace X = 2 := by
    rw [bcircTrace_def, show X = tOne 1 2 ℝ from rfl, bcirc_tOne, Matrix.trace_one]
    simp [Fintype.card_prod]
  have htr : tTrace X = 1 := by simp [X, tTrace_def, tOne_def, Fin.sum_univ_two]
  refine ⟨hX_tpd, ?_, ?_⟩
  · rw [hXX, hk2, hbc]; norm_num
  · rw [hXX, hk2, htr]; norm_num

/-- **Erratum 8 (`TProd_Major_Expander_v2.tex:1817`, Eq. 1817)**:
Factoring `a_l` linearly instead of `a_l ^ s` fails for `n = 1, s = 2, k = 1, a 0 = 0, a 1 = 3`,
`P = tOne 1 1 ℂ` (`6 < 9`). -/
theorem erratum_eq1817_coeff_missing_rpow :
    let a : ℕ → ℝ := fun l ↦ if l = 1 then 3 else 0
    let P : Tensor3 1 1 1 ℂ := tOne 1 1 ℂ
    (∀ l ≤ 1, 0 ≤ a l) ∧
      (1 + 1 : ℝ) ^ ((2 : ℝ) - 1) *
          (a 0 * tKyFanNorm 1 (tRpow (tAbs P) ((0 : ℝ) * 2)) +
            a 1 * tKyFanNorm 1 (tRpow (tAbs P) ((1 : ℝ) * 2))) <
        tKyFanNorm 1 (tCfc (polyPowFn a 1 2) (tAbs P)) := by
  intro a P
  have ha : ∀ l ≤ 1, 0 ≤ a l := fun l _ ↦ by dsimp only [a]; split_ifs <;> norm_num
  have hPabs : tAbs P = P := by
    apply bcirc_injective; rw [bcirc_tAbs, show bcirc P = 1 from bcirc_tOne]; exact CFC.abs_one
  have hrpow0 : tRpow (tAbs P) ((0 : ℝ) * 2) = P := by
    apply bcirc_injective
    rw [hPabs, bcirc_tRpow, show bcirc P = 1 from bcirc_tOne, zero_mul, CFC.rpow_zero _ zero_le_one]
  have hrpow1 : tRpow (tAbs P) ((1 : ℝ) * 2) = P := by
    apply bcirc_injective; rw [hPabs, bcirc_tRpow, show bcirc P = 1 from bcirc_tOne, CFC.one_rpow]
  have hk1 : tKyFanNorm 1 P = 1 := by
    simpa using tKyFanNorm_tOne_eq (m := 1) (p := 1) (k := 1) (𝕜 := ℂ) (by norm_num)
  have hlhs_cfc : tCfc (polyPowFn a 1 2) (tAbs P) = (9 : ℂ) • P := by
    apply bcirc_injective
    rw [bcirc_tCfc, hPabs, show bcirc P = 1 from bcirc_tOne,
      cfc_apply_one (R := ℝ), bcirc_smul, bcirc_tOne]
    have hval : polyPowFn a 1 2 1 = 9 := by
      simp only [polyPowFn_def, a, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, one_pow, mul_one, ↓reduceIte]
      norm_num
    rw [hval, Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    norm_num
  have hlhs_norm : tKyFanNorm 1 (tCfc (polyPowFn a 1 2) (tAbs P)) = 9 := by
    rw [hlhs_cfc, tKyFanNorm_smul_eq, hk1]
    norm_num [Complex.norm_natCast]
  refine ⟨ha, ?_⟩
  rw [hrpow0, hrpow1, hk1, hlhs_norm]
  norm_num [a]

/-- **Erratum 9 (`TProd_Major_Expander_v2.tex:1842, 1845`, Eqs. 1842 and 1845)**:
`√(1 + τ²) ≤ 1 + τ` fails on `(-∞, 0)` (e.g. at `τ = -2`). -/
theorem erratum_eq1842_sqrt_one_add_sq_neg : ∃ τ : ℝ, 1 + τ < Real.sqrt (1 + τ ^ 2) :=
  ⟨-2, lt_of_lt_of_le (by norm_num) (Real.sqrt_nonneg _)⟩

/-- **Erratum 10 (`TProd_Major_Expander_v2.tex:178, 1640, 1840`, Eq. 178 & Lemma 9)**:
Theorem 1 places `1 - λ` in the numerator (`8 κ (1 - λ)`) rather than in the denominator
(`4 κ / (1 - λ)` / `8 κ / (1 - λ)`): at `lam = 1 / 2` and `κ = 1`, `8 * κ * (1 - lam) = 4 < 8`.
-/
theorem erratum_eq178_one_sub_lam_numerator :
    ∃ (lam : ℝ) (κ : ℕ), 0 < lam ∧ lam < 1 ∧ 0 < κ ∧
      8 * (κ : ℝ) * (1 - lam) < 4 * (κ : ℝ) / (1 - lam) :=
  ⟨1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Discrepancy 11 (`TProd_Major_Expander_v2.tex:1866–1875`, Corollary 1, Eq. 1872)**:
For every `C > 0` and `σ > 0`, Corollary 1's Gaussian tail formula fails on the 3-vertex
complete spectral expander `(⊤ : SimpleGraph (Fin 3))` (`d = 2`, `λ = 1 / 2`) with constant
identity-tensor mapping `g v = tOne 1 1 ℝ` (`m = p = k = r = 1`): at `ϑ = κ` for sufficiently
large `κ ≥ 1`, the stationary walk satisfies all standing hypotheses (`IsTSymm`, `tOpNorm ≤ 1`,
`IsTPD` of the walk sum) and attains probability `1`, whereas the Eq. (1872) bound decays to
`0` because its `-ϑ² / (8 σ² r²)` term lacks the `(κ + 8 (1 - λ))²` denominator. -/
theorem erratum_cor1_eq1872_false (C σ : ℝ) (hC : 0 < C) (hσ : 0 < σ) :
    let G : SimpleGraph (Fin 3) := ⊤
    let hG : G.IsSpectralExpander 2 (2 * (1 / 2 : ℝ)) := by
      simpa using SimpleGraph.isSpectralExpander_top_fin_three
    let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG (by norm_num)
    let g : Fin 3 → Tensor3 1 1 1 ℝ := fun _ ↦ tOne 1 1 ℝ
    (∀ v, IsTSymm (g v)) ∧ (∀ v, tOpNorm (g v) ≤ 1) ∧
    ∃ (κ : ℕ) (ϑ : ℝ), 1 ≤ κ ∧ 0 < ϑ ∧
      (∀ ω : ℕ → Fin 3, IsTPD (∑ j : Fin κ, g (ω j.1))) ∧
      C * ((1 * 1 : ℝ) + Real.sqrt (((1 * 1 - 1 : ℕ) : ℝ) * (1 * 1) / 1)) *
        Real.exp (-(ϑ ^ 2) / (8 * σ ^ 2 * 1 ^ 2) + ϑ / (2 * σ ^ 2 * 1 ^ 2) -
          1 / (2 * σ ^ 2) + 8 * (κ : ℝ) * (1 - (1 / 2 : ℝ))) <
        (stationaryWalkLaw G hdeg).real
          {ω | ϑ ≤ tKyFanNorm 1 (∑ j : Fin κ, g (ω j.1))} := by
  intro G hG hdeg g
  have hsym : ∀ v, IsTSymm (g v) := fun v ↦ by
    rw [isTSymm_iff_bcirc_isSymm, bcirc_tOne]
    exact Matrix.isSymm_one
  have hnorm : ∀ v, tOpNorm (g v) ≤ 1 := fun v ↦ by
    rw [tOpNorm_def, bcirc_tOne]
    exact norm_one.le
  let M : ℝ := max 0 (Real.log C) + 1
  let K : ℝ := 8 * σ ^ 2 * (1 / (2 * σ ^ 2) + 4 + M) + 1
  let κ : ℕ := Nat.ceil K
  have hM_pos : 0 < M := by positivity
  have hK_ge : 1 ≤ K := by
    have h0 : 0 ≤ 8 * σ ^ 2 * (1 / (2 * σ ^ 2) + 4 + M) := by positivity
    linarith
  have hκ_ge : 1 ≤ κ := Nat.one_le_ceil_iff.mpr (by linarith)
  have hκ_real : K ≤ (κ : ℝ) := Nat.le_ceil K
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hκ_ge
  have hκ_ge_one : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ_ge
  have hsum : ∀ ω : ℕ → Fin 3, (∑ j : Fin κ, g (ω j.1)) = (κ : ℝ) • tOne 1 1 ℝ := fun ω ↦ by
    ext s i j
    simp [g]
  refine ⟨hsym, hnorm, κ, (κ : ℝ), hκ_ge, hκ_pos, ?_, ?_⟩
  · intro ω
    rw [hsum ω, isTPD_iff_bcirc_posDef, bcirc_smul, bcirc_tOne]
    exact Matrix.PosDef.one.smul hκ_pos
  · have hky : ∀ ω : ℕ → Fin 3, tKyFanNorm 1 (∑ j : Fin κ, g (ω j.1)) = (κ : ℝ) := fun ω ↦ by
      rw [hsum ω, tKyFanNorm_smul_eq, Real.norm_of_nonneg hκ_pos.le,
        tKyFanNorm_tOne_eq (m := 1) (p := 1) (k := 1) (𝕜 := ℝ) (by norm_num)]
      norm_num
    have hset : {ω : ℕ → Fin 3 | (κ : ℝ) ≤ tKyFanNorm 1 (∑ j : Fin κ, g (ω j.1))} =
        Set.univ := by
      ext ω; simp [hky ω]
    have hprob : (stationaryWalkLaw G hdeg).real
        {ω | (κ : ℝ) ≤ tKyFanNorm 1 (∑ j : Fin κ, g (ω j.1))} = 1 := by
      simp [hset, Measure.real]
    have hpref : (1 * 1 : ℝ) + Real.sqrt (((1 * 1 - 1 : ℕ) : ℝ) * (1 * 1) / 1) = 1 := by
      norm_num
    have hexp_lt : -((κ : ℝ) ^ 2) / (8 * σ ^ 2 * 1 ^ 2) + (κ : ℝ) / (2 * σ ^ 2 * 1 ^ 2) -
        1 / (2 * σ ^ 2) + 8 * (κ : ℝ) * (1 - (1 / 2 : ℝ)) < -Real.log C := by
      have h8σ : 0 < 8 * σ ^ 2 := by positivity
      have hdiv : 1 / (2 * σ ^ 2) + 4 + M < (κ : ℝ) / (8 * σ ^ 2) := by
        rw [lt_div_iff₀ h8σ]
        dsimp only [K] at hκ_real
        linarith
      have hlin : -((κ : ℝ) / (8 * σ ^ 2)) + 1 / (2 * σ ^ 2) + 4 < -M := by linarith
      have hmul : (κ : ℝ) * (-((κ : ℝ) / (8 * σ ^ 2)) + 1 / (2 * σ ^ 2) + 4) ≤
          (κ : ℝ) * (-M) := by
        exact mul_le_mul_of_nonneg_left hlin.le hκ_pos.le
      have hκM : (κ : ℝ) * (-M) ≤ 1 * (-M) := by nlinarith
      have h1_pos : 0 < 1 / (2 * σ ^ 2) := by positivity
      have hlog_le : Real.log C ≤ max 0 (Real.log C) := le_max_right 0 (Real.log C)
      have heq : -((κ : ℝ) ^ 2) / (8 * σ ^ 2 * 1 ^ 2) + (κ : ℝ) / (2 * σ ^ 2 * 1 ^ 2) -
          1 / (2 * σ ^ 2) + 8 * (κ : ℝ) * (1 - (1 / 2 : ℝ)) =
          (κ : ℝ) * (-((κ : ℝ) / (8 * σ ^ 2)) + 1 / (2 * σ ^ 2) + 4) - 1 / (2 * σ ^ 2) := by
        ring
      rw [heq]
      dsimp only [M] at hκM
      linarith
    rw [hprob, hpref, mul_one]
    calc C * Real.exp (-((κ : ℝ) ^ 2) / (8 * σ ^ 2 * 1 ^ 2) +
            (κ : ℝ) / (2 * σ ^ 2 * 1 ^ 2) - 1 / (2 * σ ^ 2) +
            8 * (κ : ℝ) * (1 - (1 / 2 : ℝ)))
        < C * Real.exp (-Real.log C) := by
          exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hexp_lt) hC
      _ = 1 := by rw [Real.exp_neg, Real.exp_log hC, mul_inv_cancel₀ hC.ne']

end ErrataCounterexamples

end Papers.arxiv_2109_13831
