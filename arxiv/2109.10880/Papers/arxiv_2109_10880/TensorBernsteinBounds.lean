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

public import Papers.arxiv_2109_10880.GueMoments
public import Papers.arxiv_2109_10880.KyFanTailBounds

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2109_10880.SubexpBernstein

/-!
# Generalized T-Product Tensor Bernstein Tail Bounds

Formalizes Sections 1 and 4.2–4.3 of `arXiv:2109.10880v2`:

1. **GUE T-product tensor Bernstein bounds (§4.2, `\label{thm:Generalized Tensor Bernstein Bound}`
   lines 1856–1904)**: `tEigMinComplex`, `tEigMinComplex_eq_neg_tEigMaxComplex_neg`, fixed-`t`
   and `sInf`-minimized tail bounds `prob_tEigMaxComplex_sum_gue_le_of_pos`,
   `prob_tEigMaxComplex_sum_gue_le_sInf`, `prob_tEigMinComplex_sum_gue_le_of_pos`, and
   `prob_tEigMinComplex_sum_gue_le_sInf` for arbitrary `N ≥ 1` using `psiTail p m (N * t)`.
2. **Subexponential generalized T-product tensor Bernstein bounds (§1 & §4.3,
   `\label{thm:Generalized Tensor Bernstein Bound}` lines 148–172, 2032–2050)**: proved without the
   mutually inconsistent GUE + subexponential assumption
   (`not_isGUETensorEnsemble_and_ae_tPow_tLe`), for general measurable Hermitian random tensors
   satisfying `X_j^q ⪯ (q! / 2) • A_j^2` a.s. (`q ≥ 2`) and `(q j * (l.1 + 1) * s * t < 1)`:
   - `prob_tEigMax_tCfc_poly_sum_subexp_integral_le` (`k = 1`, no TPSD needed on `g(S)`),
   - `prob_tOpNorm_tCfc_poly_sum_subexp_integral_le` (`tOpNorm`, under TPSD `g(S)`),
   - `prob_tKyFanNorm_tCfc_poly_sum_subexp_integral_le` (sharp `exp(-θ * t / min k (p * m))` with
     `min k (p * m)` canceled),
   - `prob_tKyFanNorm_tCfc_poly_sum_subexp_le`, `prob_tKyFanNorm_tCfc_poly_sum_subexp_unif_le`,
     `prob_tKyFanNorm_tCfc_poly_sum_subexp_unif_k_le`, and
     `prob_tKyFanNorm_tCfc_poly_sum_subexp_unif_le_sInf` (with `phiTail p m d₁ d₂`).

## Formalization Notes

* §4.2 `\label{thm:Generalized Tensor Bernstein Bound}` (lines 1856–1904): conflates summand count
  `N` with slice dimension `m`; proof line 1882 asserts `Pr(λ_max ≥ θ₁) = Pr(σ_max ≥ θ₁)` (refuted
  in `ErrataWitnesses.lean`); line 1869 writes `Ψ(m, -m t, c₁, c₂)` (which can become negative for
  `-m t < 0`) rather than `ψ(p, m, N * t, c₁, c₂)` obtained from `-X_j` with positive scale `N * t`.
* §1 & §4.3 `\label{thm:Generalized Tensor Bernstein Bound}` (lines 148–172, 2032–2050): inherits
  the joint GUE + subexponential inconsistency (`not_isGUETensorEnsemble_and_ae_tPow_tLe`),
  omits `N * n * s * t < 1`, uses `exp(-θ t)` and `a_l^{l s}` instead of
  `exp(-θ t / min k (p * m))` and `a_l^s`, conflates `N` with `m`, and writes `Φ(m, d₁, d₂)`
  instead of `phiTail p m d₁ d₂`.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_10880

open Complex Filter Finset Function MeasureTheory Matrix ProbabilityTheory Real Set
open scoped BigOperators ComplexOrder ENNReal MatrixOrder

/-! ### 1. GUE T-Product Tensor Bernstein Bounds for Extreme T-Eigenvalues (§4.2) -/

section GueTensorBernstein

variable {p m : ℕ} [NeZero p] [NeZero m]

/-- Smallest T-eigenvalue `λ_min(C)` of a complex Hermitian tensor (`p, m ≠ 0`). -/
def tEigMinComplex {C : Tensor3D (Fin m) (Fin m) p ℂ} (hC : IsHermitian C) : ℝ :=
  hC.tEigVec ⟨p * m - 1, Nat.sub_lt (Nat.mul_pos (NeZero.pos p) (NeZero.pos m)) Nat.one_pos⟩

theorem tEigMinComplex_def {C : Tensor3D (Fin m) (Fin m) p ℂ} (hC : IsHermitian C) :
    tEigMinComplex hC = hC.tEigVec
      ⟨p * m - 1, Nat.sub_lt (Nat.mul_pos (NeZero.pos p) (NeZero.pos m)) Nat.one_pos⟩ := by
  rfl

/-- Every T-eigenvalue of a complex Hermitian tensor is bounded below by `tEigMinComplex hC`. -/
theorem tEigMinComplex_le_tEigVec {C : Tensor3D (Fin m) (Fin m) p ℂ} (hC : IsHermitian C)
    (idx : Fin (p * m)) : tEigMinComplex hC ≤ hC.tEigVec idx :=
  hC.tEigVec_antitone (Fin.le_def.mpr (Nat.le_sub_one_of_lt idx.isLt))

omit [NeZero p] [NeZero m] in
private lemma tEigVec_complex_neg' {C : Tensor3D (Fin m) (Fin m) p ℂ} (hC : IsHermitian C) :
    hC.neg.tEigVec = fun idx ↦ -hC.tEigVec (Fin.rev idx) := by
  have hM := hC.bcirc_isHermitian
  have hch := hC.neg.bcirc_isHermitian.eigenvalues₀_eq_of_charpoly_eq hM.neg (by rw [bcirc_neg])
  ext idx; simp only [IsHermitian.tEigVec_def]
  rw [congr_fun hch _, tHermitianEigenvalues₀Neg hM]; congr 2; ext; simp [Fin.rev]

/-- Largest T-eigenvalue of `-C` equals minus the smallest T-eigenvalue of `C`. -/
@[simp] theorem tEigMaxComplex_neg {C : Tensor3D (Fin m) (Fin m) p ℂ} (hC : IsHermitian C) :
    tEigMaxComplex hC.neg = -tEigMinComplex hC := by
  rw [tEigMaxComplex_def, tEigVec_complex_neg' hC, tEigMinComplex_def]
  exact congrArg Neg.neg (congrArg hC.tEigVec (by ext; simp [Fin.rev]))

/-- Smallest T-eigenvalue of `-C` equals minus the largest T-eigenvalue of `C`. -/
@[simp] theorem tEigMinComplex_neg {C : Tensor3D (Fin m) (Fin m) p ℂ} (hC : IsHermitian C) :
    tEigMinComplex hC.neg = -tEigMaxComplex hC := by
  rw [tEigMinComplex_def, tEigVec_complex_neg' hC, tEigMaxComplex_def]
  exact congrArg Neg.neg (congrArg hC.tEigVec (by ext; simp [Fin.rev]; omega))

/-- Smallest T-eigenvalue identity `λ_min(C) = -λ_max(-C)`. -/
theorem tEigMinComplex_eq_neg_tEigMaxComplex_neg {C : Tensor3D (Fin m) (Fin m) p ℂ}
    (hC : IsHermitian C) : tEigMinComplex hC = -tEigMaxComplex hC.neg := by
  rw [tEigMaxComplex_neg, neg_neg]

omit [NeZero m] in
private lemma tLe_self {𝕜 : Type*} [RCLike 𝕜] (C : Tensor3D (Fin m) (Fin m) p 𝕜) : tLe C C := by
  rw [tLe_def, sub_self, isTPSD_iff_bcirc_posSemidef, bcirc_zero]
  exact Matrix.PosSemidef.zero

private lemma tKyFanNorm_one_tExp_eq_tEigMaxComplex {C : Tensor3D (Fin m) (Fin m) p ℂ}
    (hC : IsHermitian C) :
    tKyFanNorm 1 (tExp C) = tEigMaxComplex (isHermitian_tExp hC) := by
  rw [tKyFanNorm_one_eq_tSingMax, tSingMax_def, tSingVec_of_isTPSD (isTPD_tExp hC).isTPSD,
    tEigMaxComplex_def]

private lemma tEigMaxComplex_congr_eq {C D : Tensor3D (Fin m) (Fin m) p ℂ}
    (hC : IsHermitian C) (hD : IsHermitian D) (h : C = D) :
    tEigMaxComplex hC = tEigMaxComplex hD := by
  subst h; rfl

private lemma tEigMinComplex_congr_eq {C D : Tensor3D (Fin m) (Fin m) p ℂ}
    (hC : IsHermitian C) (hD : IsHermitian D) (h : C = D) :
    tEigMinComplex hC = tEigMinComplex hD := by
  subst h; rfl

/-- **T-product tensor Bernstein bound for `λ_max(∑ X_j)`**, fixed `t > 0`
(`\label{eq1:thm:Generalized Tensor Bernstein Bound}`, lines 1860–1863): holds for any
`N ≥ 1` (`[NeZero N]`), arbitrary `θ₁ : ℝ`, and without requiring `iIndepFun`. -/
theorem prob_tEigMaxComplex_sum_gue_le_of_pos {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin N → Ω → Tensor3D (Fin m) (Fin m) p ℂ}
    (hX : ∀ j : Fin N, IsGUETensorEnsemble P (X j)) {t : ℝ} (ht : 0 < t) (θ₁ : ℝ) :
    P.real {ω | θ₁ ≤ tEigMaxComplex (isHermitian_sum fun j ↦ (hX j).isHermitian ω)} ≤
      (Real.exp (-θ₁ * t) / (N : ℝ)) *
        ∑ _ : Fin N, psiTail p m ((N : ℝ) * t) gueTailC1 gueTailC2 := by
  have hX_herm : ∀ j ω, IsHermitian (X j ω) := fun j ω ↦ (hX j).isHermitian ω
  have hX_meas : ∀ j, Measurable (X j) := fun j ↦ (hX j).measurable
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hq_pos : ∀ _ : Fin N, (0 : ℝ) < (N : ℝ) := fun _ ↦ hN_pos
  have hq_sum : ∑ _ : Fin N, ((N : ℝ))⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne']
  have hg_id : ∀ ω, tCfc (fun x : ℝ ↦ (0 + ∑ l : Fin 1, (1 : ℝ) * x ^ (l.1 + 1)) ^ (1 : ℝ))
      (∑ j : Fin N, X j ω) = ∑ j : Fin N, X j ω := fun ω ↦
    tCfc_poly_id_eq (isHermitian_sum fun j ↦ hX_herm j ω)
  have hInt : ∀ (l : Fin 1) (j : Fin N), Integrable (fun ω ↦
      tKyFanNorm 1 (tExp (((N : ℝ) * (l.1 + 1 : ℝ) * 1 * t) • X j ω))) P := fun l j ↦ by
    have hl0 : l.1 = 0 := congrArg Fin.val (Subsingleton.elim l 0)
    have hcongr : (fun ω ↦ tKyFanNorm 1 (tExp (((N : ℝ) * (l.1 + 1 : ℝ) * 1 * t) • X j ω))) =
        fun ω ↦ tEigMaxComplex
          (isHermitian_tExp ((hX_herm j ω).smul_real ((N : ℝ) * t))) := by
      ext ω
      have hsc : (N : ℝ) * (l.1 + 1 : ℝ) * 1 * t = (N : ℝ) * t := by
        rw [hl0, Nat.cast_zero, zero_add, mul_one, mul_one]
      rw [hsc]
      exact tKyFanNorm_one_tExp_eq_tEigMaxComplex ((hX_herm j ω).smul_real ((N : ℝ) * t))
    rw [hcongr]
    exact integrable_tEigMaxComplex_tExp (hX j) ((N : ℝ) * t)
  have hcond : ∀ᵐ ω ∂P, tLe (tExp (t • tCfc (fun x : ℝ ↦
        (0 + ∑ l : Fin 1, (1 : ℝ) * x ^ (l.1 + 1)) ^ (1 : ℝ)) (∑ j : Fin N, X j ω)))
      (tCfc (fun x : ℝ ↦ (0 + ∑ l : Fin 1, (1 : ℝ) * x ^ (l.1 + 1)) ^ (1 : ℝ))
        (tExp (t • ∑ j : Fin N, X j ω))) :=
    Eventually.of_forall fun ω ↦ by
      have hsum_herm := (isHermitian_sum fun j ↦ hX_herm j ω).smul_real t
      rw [hg_id ω, tCfc_poly_id_eq (isHermitian_tExp hsum_herm)]
      exact tLe_self _
  have hprob := prob_tEigMax_tCfc_poly_sum_le X hX_herm hX_meas le_rfl (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) le_rfl ht hq_pos hq_sum le_rfl hInt hcond θ₁
  have hlhs : {ω | θ₁ ≤ tEigMaxComplex (isHermitian_sum fun j ↦ hX_herm j ω)} =
      {ω | θ₁ ≤ (isHermitian_tCfc (fun x : ℝ ↦
        (0 + ∑ l : Fin 1, (1 : ℝ) * x ^ (l.1 + 1)) ^ (1 : ℝ))
        (isHermitian_sum fun j ↦ hX_herm j ω)).tEigVec
        ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩} := by
    ext ω; dsimp only [Set.mem_ofPred_eq]
    have heq := tEigMaxComplex_congr_eq
      (isHermitian_tCfc (fun x : ℝ ↦ (0 + ∑ l : Fin 1, (1 : ℝ) * x ^ (l.1 + 1)) ^ (1 : ℝ))
        (isHermitian_sum fun j ↦ hX_herm j ω))
      (isHermitian_sum fun j ↦ hX_herm j ω) (hg_id ω)
    rw [tEigMaxComplex_def] at heq; rw [heq]
  rw [hlhs]
  refine hprob.trans ?_
  simp only [Nat.cast_one, sub_self, Real.rpow_zero, one_mul, Real.rpow_one, zero_mul, zero_add,
    Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, mul_one]
  rw [← Finset.sum_div, div_eq_mul_inv, mul_left_comm, ← div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
    (div_nonneg (Real.exp_pos _).le hN_pos.le)
  have hcongr : (fun ω ↦ tKyFanNorm 1 (tExp (((N : ℝ) * t) • X j ω))) =
      fun ω ↦ tEigMaxComplex (isHermitian_tExp ((hX_herm j ω).smul_real ((N : ℝ) * t))) := by
    ext ω; exact tKyFanNorm_one_tExp_eq_tEigMaxComplex ((hX_herm j ω).smul_real ((N : ℝ) * t))
  rw [hcongr]
  exact integral_tEigMaxComplex_tExp_le_of_nonneg (hX j) (mul_nonneg hN_pos.le ht.le)

/-- **T-product tensor Bernstein bound for `λ_max(∑ X_j)`**, infimum over `t > 0`
(`\label{eq1:thm:Generalized Tensor Bernstein Bound}`, lines 1860–1863). -/
theorem prob_tEigMaxComplex_sum_gue_le_sInf {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin N → Ω → Tensor3D (Fin m) (Fin m) p ℂ}
    (hX : ∀ j : Fin N, IsGUETensorEnsemble P (X j)) (θ₁ : ℝ) :
    P.real {ω | θ₁ ≤ tEigMaxComplex (isHermitian_sum fun j ↦ (hX j).isHermitian ω)} ≤
      sInf ((fun t : ℝ ↦ (Real.exp (-θ₁ * t) / (N : ℝ)) *
        ∑ _ : Fin N, psiTail p m ((N : ℝ) * t) gueTailC1 gueTailC2) '' Set.Ioi 0) := by
  refine le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) fun b hb ↦ ?_
  rcases hb with ⟨t, ht, rfl⟩
  exact prob_tEigMaxComplex_sum_gue_le_of_pos hX ht θ₁

/-- **T-product tensor Bernstein bound for `λ_min(∑ X_j)`**, fixed `t > 0`
(`\label{eq2:thm:Generalized Tensor Bernstein Bound}`, lines 1867–1870): holds for any `N ≥ 1`
(`[NeZero N]`), arbitrary `θ₂ : ℝ`, with positive scale `(N : ℝ) * t` via `hX.neg`. -/
theorem prob_tEigMinComplex_sum_gue_le_of_pos {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin N → Ω → Tensor3D (Fin m) (Fin m) p ℂ}
    (hX : ∀ j : Fin N, IsGUETensorEnsemble P (X j)) {t : ℝ} (ht : 0 < t) (θ₂ : ℝ) :
    P.real {ω | tEigMinComplex (isHermitian_sum fun j ↦ (hX j).isHermitian ω) ≤ θ₂} ≤
      (Real.exp (θ₂ * t) / (N : ℝ)) *
        ∑ _ : Fin N, psiTail p m ((N : ℝ) * t) gueTailC1 gueTailC2 := by
  have hneg_sum : ∀ ω, (∑ j : Fin N, (-X j) ω) = -(∑ j : Fin N, X j ω) := fun ω ↦ by
    simp [Finset.sum_neg_distrib]
  have hset : {ω | tEigMinComplex (isHermitian_sum fun j ↦ (hX j).isHermitian ω) ≤ θ₂} =
      {ω | -θ₂ ≤ tEigMaxComplex (isHermitian_sum fun j ↦ (hX j).neg.isHermitian ω)} := by
    ext ω; dsimp only [Set.mem_ofPred_eq]
    rw [tEigMinComplex_eq_neg_tEigMaxComplex_neg, neg_le]
    rw [tEigMaxComplex_congr_eq (isHermitian_sum fun j ↦ (hX j).isHermitian ω).neg
      (isHermitian_sum fun j ↦ (hX j).neg.isHermitian ω) (hneg_sum ω).symm]
  rw [hset]
  simpa only [neg_neg] using prob_tEigMaxComplex_sum_gue_le_of_pos (fun j ↦ (hX j).neg) ht (-θ₂)

/-- **T-product tensor Bernstein bound for `λ_min(∑ X_j)`**, infimum over `t > 0`
(`\label{eq2:thm:Generalized Tensor Bernstein Bound}`, lines 1867–1870). -/
theorem prob_tEigMinComplex_sum_gue_le_sInf {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin N → Ω → Tensor3D (Fin m) (Fin m) p ℂ}
    (hX : ∀ j : Fin N, IsGUETensorEnsemble P (X j)) (θ₂ : ℝ) :
    P.real {ω | tEigMinComplex (isHermitian_sum fun j ↦ (hX j).isHermitian ω) ≤ θ₂} ≤
      sInf ((fun t : ℝ ↦ (Real.exp (θ₂ * t) / (N : ℝ)) *
        ∑ _ : Fin N, psiTail p m ((N : ℝ) * t) gueTailC1 gueTailC2) '' Set.Ioi 0) := by
  refine le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) fun b hb ↦ ?_
  rcases hb with ⟨t, ht, rfl⟩
  exact prob_tEigMinComplex_sum_gue_le_of_pos hX ht θ₂

end GueTensorBernstein

/-! ### 2. Subexponential Generalized T-Product Tensor Bernstein Bounds (§1 & §4.3) -/

section SubexpTensorBernstein

private lemma subexp_mgf_integrability {Ω : Type*} [MeasurableSpace Ω] {m p N n : ℕ}
    [NeZero m] [NeZero p] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Fin N → Ω → Tensor3D (Fin m) (Fin m) p 𝕜)
    (hX_herm : ∀ j ω, IsHermitian (X j ω)) (hX_meas : ∀ j, Measurable (X j))
    (A : Fin N → Tensor3D (Fin m) (Fin m) p 𝕜) (hA : ∀ j, IsHermitian (A j))
    {s t : ℝ} (hs : 1 ≤ s) (ht : 0 < t) {q : Fin N → ℝ} (hq_pos : ∀ j, 0 < q j)
    (hq_lt : ∀ (l : Fin n) (j : Fin N), q j * (l.1 + 1 : ℝ) * s * t < 1)
    (hsub : ∀ j : Fin N, ∀ᵐ ω ∂P, ∀ r : ℕ, 2 ≤ r →
      tLe (tPow (X j ω) r) (((r.factorial : ℝ) / 2) • tPow (A j) 2))
    (k : ℕ) :
    ∀ (l : Fin n) (j : Fin N),
      Integrable (fun ω ↦ tKyFanNorm k (tExp ((q j * (l.1 + 1 : ℝ) * s * t) • X j ω))) P :=
  fun l j ↦ integrable_tKyFanNorm_tExp_smul_of_subexp (hX_herm j) (hX_meas j) (hA j)
    (mul_nonneg (mul_nonneg (mul_nonneg (hq_pos j).le (by positivity)) (zero_le_one.trans hs))
      ht.le)
    (hq_lt l j) (hsub j) k

/-- **Subexponential largest-eigenvalue polynomial tail bound** (`k = 1`, no TPSD needed on
`g(∑ X_j)`), with exact `∫ ω, tSingMax (X j ω) ∂P` expectations and heterogeneous `(A j, q j)`.
-/
theorem prob_tEigMax_tCfc_poly_sum_subexp_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {m p N n : ℕ} [NeZero p] [NeZero m] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin N → Ω → Tensor3D (Fin m) (Fin m) p 𝕜)
    (hX_herm : ∀ j ω, IsHermitian (X j ω)) (hX_meas : ∀ j, Measurable (X j))
    (A : Fin N → Tensor3D (Fin m) (Fin m) p 𝕜) (hA : ∀ j, IsHermitian (A j))
    (hsub : ∀ j : Fin N, ∀ᵐ ω ∂P, ∀ r : ℕ, 2 ≤ r →
      tLe (tPow (X j ω) r) (((r.factorial : ℝ) / 2) • tPow (A j) 2))
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (a : Fin n → ℝ) (ha : ∀ l, 0 ≤ a l) {s : ℝ} (hs : 1 ≤ s)
    {t : ℝ} (ht : 0 < t) {q : Fin N → ℝ} (hq_pos : ∀ j, 0 < q j)
    (hq_sum : ∑ j : Fin N, (q j)⁻¹ = 1)
    (hq_lt : ∀ (l : Fin n) (j : Fin N), q j * (l.1 + 1 : ℝ) * s * t < 1)
    (hcond : ∀ᵐ ω ∂P, tLe
      (tExp (t • tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (∑ j : Fin N, X j ω)))
      (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (tExp (t • ∑ j : Fin N, X j ω))))
    (θ : ℝ) :
    P.real {ω | θ ≤ (isHermitian_tCfc
        (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (isHermitian_sum fun j ↦ hX_herm j ω)).tEigVec
        ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩} ≤
      (n + 1 : ℝ) ^ (s - 1) * Real.exp (-θ * t) * (a₀ ^ s +
        ∑ l : Fin n, a l ^ s * ∑ j : Fin N,
          (1 + (q j * (l.1 + 1 : ℝ) * s * t) * ∫ ω, tSingMax (X j ω) ∂P +
            ((q j * (l.1 + 1 : ℝ) * s * t) ^ 2 / (2 * (1 - q j * (l.1 + 1 : ℝ) * s * t))) *
              tSingMax (tPow (A j) 2)) / q j) := by
  have hInt := subexp_mgf_integrability X hX_herm hX_meas A hA hs ht hq_pos hq_lt hsub 1
  have hprob := prob_tEigMax_tCfc_poly_sum_le X hX_herm hX_meas ha₀ a ha hs ht hq_pos hq_sum
    le_rfl hInt hcond θ
  have hmin1 : (min (1 : ℕ) (p * m) : ℝ) = 1 := by
    have hpm : (1 : ℕ) ≤ p * m := Nat.mul_pos (NeZero.pos p) (NeZero.pos m)
    exact_mod_cast min_eq_left hpm
  refine hprob.trans ?_
  rw [hmin1, mul_one]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun l _ ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      div_le_div_of_nonneg_right ?_ (hq_pos j).le) (Real.rpow_nonneg (ha l) s))) (by positivity)
  have hθ0 : 0 ≤ q j * (l.1 + 1 : ℝ) * s * t :=
    mul_nonneg (mul_nonneg (mul_nonneg (hq_pos j).le (by positivity)) (zero_le_one.trans hs)) ht.le
  have hmom := integral_tKyFanNorm_tExp_smul_le_subexp_integral_min (hX_herm j) (hX_meas j) (hA j)
    hθ0 (hq_lt l j) (hsub j) 1
  rwa [hmin1, one_mul] at hmom

/-- **Subexponential tensor operator-norm (`tOpNorm`, `k = 1`) polynomial tail bound**, with exact
`∫ ω, tSingMax (X j ω) ∂P` expectations and heterogeneous `(A j, q j)`. -/
theorem prob_tOpNorm_tCfc_poly_sum_subexp_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {m p N n : ℕ} [NeZero p] [NeZero m] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin N → Ω → Tensor3D (Fin m) (Fin m) p 𝕜)
    (hX_herm : ∀ j ω, IsHermitian (X j ω)) (hX_meas : ∀ j, Measurable (X j))
    (A : Fin N → Tensor3D (Fin m) (Fin m) p 𝕜) (hA : ∀ j, IsHermitian (A j))
    (hsub : ∀ j : Fin N, ∀ᵐ ω ∂P, ∀ r : ℕ, 2 ≤ r →
      tLe (tPow (X j ω) r) (((r.factorial : ℝ) / 2) • tPow (A j) 2))
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (a : Fin n → ℝ) (ha : ∀ l, 0 ≤ a l) {s : ℝ} (hs : 1 ≤ s)
    {t : ℝ} (ht : 0 < t) {q : Fin N → ℝ} (hq_pos : ∀ j, 0 < q j)
    (hq_sum : ∑ j : Fin N, (q j)⁻¹ = 1)
    (hq_lt : ∀ (l : Fin n) (j : Fin N), q j * (l.1 + 1 : ℝ) * s * t < 1)
    (hTPSD : ∀ᵐ ω ∂P, IsTPSD
      (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω)))
    (hcond : ∀ᵐ ω ∂P, tLe
      (tExp (t • tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (∑ j : Fin N, X j ω)))
      (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (tExp (t • ∑ j : Fin N, X j ω))))
    (θ : ℝ) :
    P.real {ω | θ ≤ tOpNorm (tCfc
        (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω))} ≤
      (n + 1 : ℝ) ^ (s - 1) * Real.exp (-θ * t) * (a₀ ^ s +
        ∑ l : Fin n, a l ^ s * ∑ j : Fin N,
          (1 + (q j * (l.1 + 1 : ℝ) * s * t) * ∫ ω, tSingMax (X j ω) ∂P +
            ((q j * (l.1 + 1 : ℝ) * s * t) ^ 2 / (2 * (1 - q j * (l.1 + 1 : ℝ) * s * t))) *
              tSingMax (tPow (A j) 2)) / q j) := by
  have hInt := subexp_mgf_integrability X hX_herm hX_meas A hA hs ht hq_pos hq_lt hsub 1
  simp only [← tOpNorm_eq_tKyFanNorm_one] at hInt
  have hprob := prob_tOpNorm_tCfc_poly_sum_le X hX_herm hX_meas ha₀ a ha hs ht hq_pos hq_sum
    hInt hTPSD hcond θ
  refine hprob.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun l _ ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      div_le_div_of_nonneg_right ?_ (hq_pos j).le) (Real.rpow_nonneg (ha l) s))) (by positivity))
  have hθ0 : 0 ≤ q j * (l.1 + 1 : ℝ) * s * t :=
    mul_nonneg (mul_nonneg (mul_nonneg (hq_pos j).le (by positivity)) (zero_le_one.trans hs)) ht.le
  have hmin1 : (min (1 : ℕ) (p * m) : ℝ) = 1 := by
    have hpm : (1 : ℕ) ≤ p * m := Nat.mul_pos (NeZero.pos p) (NeZero.pos m)
    exact_mod_cast min_eq_left hpm
  have hmom := integral_tKyFanNorm_tExp_smul_le_subexp_integral_min (hX_herm j) (hX_meas j) (hA j)
    hθ0 (hq_lt l j) (hsub j) 1
  simpa only [← tOpNorm_eq_tKyFanNorm_one, hmin1, one_mul] using hmom

/-- **Sharp subexponential Ky Fan `k`-norm polynomial tail bound** (`1 ≤ k`, with `min k (p * m)`
canceled between `prob_tKyFanNorm_tCfc_poly_sum_le_sharp` and
`integral_tKyFanNorm_tExp_smul_le_subexp_integral_min`). -/
theorem prob_tKyFanNorm_tCfc_poly_sum_subexp_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {m p N n : ℕ} [NeZero p] [NeZero m] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin N → Ω → Tensor3D (Fin m) (Fin m) p 𝕜)
    (hX_herm : ∀ j ω, IsHermitian (X j ω)) (hX_meas : ∀ j, Measurable (X j))
    (A : Fin N → Tensor3D (Fin m) (Fin m) p 𝕜) (hA : ∀ j, IsHermitian (A j))
    (hsub : ∀ j : Fin N, ∀ᵐ ω ∂P, ∀ r : ℕ, 2 ≤ r →
      tLe (tPow (X j ω) r) (((r.factorial : ℝ) / 2) • tPow (A j) 2))
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (a : Fin n → ℝ) (ha : ∀ l, 0 ≤ a l) {s : ℝ} (hs : 1 ≤ s)
    {t : ℝ} (ht : 0 < t) {q : Fin N → ℝ} (hq_pos : ∀ j, 0 < q j)
    (hq_sum : ∑ j : Fin N, (q j)⁻¹ = 1)
    (hq_lt : ∀ (l : Fin n) (j : Fin N), q j * (l.1 + 1 : ℝ) * s * t < 1)
    {k : ℕ} (hk : 1 ≤ k)
    (hTPSD : ∀ᵐ ω ∂P, IsTPSD
      (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω)))
    (hcond : ∀ᵐ ω ∂P, tLe
      (tExp (t • tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (∑ j : Fin N, X j ω)))
      (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (tExp (t • ∑ j : Fin N, X j ω))))
    (θ : ℝ) :
    P.real {ω | θ ≤ tKyFanNorm k (tCfc
        (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω))} ≤
      (n + 1 : ℝ) ^ (s - 1) * Real.exp (-θ * t / (min k (p * m) : ℝ)) * (a₀ ^ s +
        ∑ l : Fin n, a l ^ s * ∑ j : Fin N,
          (1 + (q j * (l.1 + 1 : ℝ) * s * t) * ∫ ω, tSingMax (X j ω) ∂P +
            ((q j * (l.1 + 1 : ℝ) * s * t) ^ 2 / (2 * (1 - q j * (l.1 + 1 : ℝ) * s * t))) *
              tSingMax (tPow (A j) 2)) / q j) := by
  have hInt := subexp_mgf_integrability X hX_herm hX_meas A hA hs ht hq_pos hq_lt hsub k
  have hprob := prob_tKyFanNorm_tCfc_poly_sum_le_sharp X hX_herm hX_meas ha₀ a ha hs ht hq_pos
    hq_sum hk hInt hTPSD hcond θ
  have hmin_pos : (0 : ℝ) < (min k (p * m) : ℝ) :=
    lt_min (Nat.cast_pos.mpr hk)
      (mul_pos (Nat.cast_pos.mpr (NeZero.pos p)) (Nat.cast_pos.mpr (NeZero.pos m)))
  refine hprob.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun l _ ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
      (Real.rpow_nonneg (ha l) s))) (by positivity))
  have hθ0 : 0 ≤ q j * (l.1 + 1 : ℝ) * s * t :=
    mul_nonneg (mul_nonneg (mul_nonneg (hq_pos j).le (by positivity)) (zero_le_one.trans hs)) ht.le
  have hmom := integral_tKyFanNorm_tExp_smul_le_subexp_integral_min (hX_herm j) (hX_meas j) (hA j)
    hθ0 (hq_lt l j) (hsub j) k
  have hdiv := div_le_div_of_nonneg_right hmom (mul_pos hmin_pos (hq_pos j)).le
  refine hdiv.trans_eq ?_
  rw [mul_div_mul_left _ _ hmin_pos.ne']

/-- **Subexponential Ky Fan `k`-norm polynomial tail bound with `phiTail`** (`1 ≤ k`,
heterogeneous `(A j, q j)`). -/
theorem prob_tKyFanNorm_tCfc_poly_sum_subexp_le {Ω : Type*} [MeasurableSpace Ω]
    {m p N n : ℕ} [NeZero p] [NeZero m] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin N → Ω → Tensor3D (Fin m) (Fin m) p 𝕜)
    (hX_herm : ∀ j ω, IsHermitian (X j ω)) (hX_meas : ∀ j, Measurable (X j))
    (A : Fin N → Tensor3D (Fin m) (Fin m) p 𝕜) (hA : ∀ j, IsHermitian (A j))
    (hsub : ∀ j : Fin N, ∀ᵐ ω ∂P, ∀ r : ℕ, 2 ≤ r →
      tLe (tPow (X j ω) r) (((r.factorial : ℝ) / 2) • tPow (A j) 2))
    {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 < d₂)
    (htail : ∀ (j : Fin N) (ε : ℝ), 0 < ε → P.real {ω | 2 + ε < tSingMax (X j ω)} ≤
      2 * (p : ℝ) * d₁ * Real.exp (-d₂ * (m : ℝ) * ε ^ ((3 : ℝ) / 2)))
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (a : Fin n → ℝ) (ha : ∀ l, 0 ≤ a l) {s : ℝ} (hs : 1 ≤ s)
    {t : ℝ} (ht : 0 < t) {q : Fin N → ℝ} (hq_pos : ∀ j, 0 < q j)
    (hq_sum : ∑ j : Fin N, (q j)⁻¹ = 1)
    (hq_lt : ∀ (l : Fin n) (j : Fin N), q j * (l.1 + 1 : ℝ) * s * t < 1)
    {k : ℕ} (hk : 1 ≤ k)
    (hTPSD : ∀ᵐ ω ∂P, IsTPSD
      (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω)))
    (hcond : ∀ᵐ ω ∂P, tLe
      (tExp (t • tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (∑ j : Fin N, X j ω)))
      (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (tExp (t • ∑ j : Fin N, X j ω))))
    (θ : ℝ) :
    P.real {ω | θ ≤ tKyFanNorm k (tCfc
        (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω))} ≤
      (n + 1 : ℝ) ^ (s - 1) * Real.exp (-θ * t / (min k (p * m) : ℝ)) * (a₀ ^ s +
        ∑ l : Fin n, a l ^ s * ∑ j : Fin N,
          (1 + (q j * (l.1 + 1 : ℝ) * s * t) * phiTail p m d₁ d₂ +
            ((q j * (l.1 + 1 : ℝ) * s * t) ^ 2 / (2 * (1 - q j * (l.1 + 1 : ℝ) * s * t))) *
              tSingMax (tPow (A j) 2)) / q j) := by
  have h1 := prob_tKyFanNorm_tCfc_poly_sum_subexp_integral_le X hX_herm hX_meas A hA hsub
    ha₀ a ha hs ht hq_pos hq_sum hq_lt hk hTPSD hcond θ
  refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun l _ ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      div_le_div_of_nonneg_right ?_ (hq_pos j).le) (Real.rpow_nonneg (ha l) s))) (by positivity))
  have hθ0 : 0 ≤ q j * (l.1 + 1 : ℝ) * s * t :=
    mul_nonneg (mul_nonneg (mul_nonneg (hq_pos j).le (by positivity)) (zero_le_one.trans hs)) ht.le
  have hphi := (integral_tSingMax_le_phiTail_of_tail (hX_meas j) hd₁ hd₂ (htail j)).2
  gcongr

/-- **Uniform-parameter repaired Generalized T-product Tensor Bernstein Bound** (`A_j = A`,
`q_j = N`, lines 148–172, 2032–2050). -/
theorem prob_tKyFanNorm_tCfc_poly_sum_subexp_unif_le {Ω : Type*} [MeasurableSpace Ω]
    {m p N n : ℕ} [NeZero p] [NeZero m] [NeZero N] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin N → Ω → Tensor3D (Fin m) (Fin m) p 𝕜)
    (hX_herm : ∀ j ω, IsHermitian (X j ω)) (hX_meas : ∀ j, Measurable (X j))
    (A : Tensor3D (Fin m) (Fin m) p 𝕜) (hA : IsHermitian A)
    (hsub : ∀ j : Fin N, ∀ᵐ ω ∂P, ∀ r : ℕ, 2 ≤ r →
      tLe (tPow (X j ω) r) (((r.factorial : ℝ) / 2) • tPow A 2))
    {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 < d₂)
    (htail : ∀ (j : Fin N) (ε : ℝ), 0 < ε → P.real {ω | 2 + ε < tSingMax (X j ω)} ≤
      2 * (p : ℝ) * d₁ * Real.exp (-d₂ * (m : ℝ) * ε ^ ((3 : ℝ) / 2)))
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (a : Fin n → ℝ) (ha : ∀ l, 0 ≤ a l) {s : ℝ} (hs : 1 ≤ s)
    {t : ℝ} (ht : 0 < t) (ht_lt : (N : ℝ) * (n : ℝ) * s * t < 1) {k : ℕ} (hk : 1 ≤ k)
    (hTPSD : ∀ᵐ ω ∂P, IsTPSD
      (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω)))
    (hcond : ∀ᵐ ω ∂P, tLe
      (tExp (t • tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (∑ j : Fin N, X j ω)))
      (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (tExp (t • ∑ j : Fin N, X j ω))))
    (θ : ℝ) :
    P.real {ω | θ ≤ tKyFanNorm k (tCfc
        (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω))} ≤
      (n + 1 : ℝ) ^ (s - 1) * Real.exp (-θ * t / (min k (p * m) : ℝ)) * (a₀ ^ s +
        ∑ l : Fin n, a l ^ s *
          (1 + ((N : ℝ) * (l.1 + 1 : ℝ) * s * t) * phiTail p m d₁ d₂ +
            (((N : ℝ) * (l.1 + 1 : ℝ) * s * t) ^ 2 /
              (2 * (1 - (N : ℝ) * (l.1 + 1 : ℝ) * s * t))) * tSingMax (tPow A 2))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hq_pos : ∀ _ : Fin N, (0 : ℝ) < (N : ℝ) := fun _ ↦ hN_pos
  have hq_sum : ∑ _ : Fin N, ((N : ℝ))⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne']
  have hq_lt : ∀ (l : Fin n) (_ : Fin N), (N : ℝ) * (l.1 + 1 : ℝ) * s * t < 1 := fun l _ ↦ by
    have hl : (l.1 + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast l.isLt
    have hcoeff : 0 ≤ (N : ℝ) * s * t :=
      mul_nonneg (mul_nonneg hN_pos.le (zero_le_one.trans hs)) ht.le
    calc (N : ℝ) * (l.1 + 1 : ℝ) * s * t
        = (N : ℝ) * s * t * (l.1 + 1 : ℝ) := by ring
      _ ≤ (N : ℝ) * s * t * (n : ℝ) := mul_le_mul_of_nonneg_left hl hcoeff
      _ = (N : ℝ) * (n : ℝ) * s * t := by ring
      _ < 1 := ht_lt
  have hmain := prob_tKyFanNorm_tCfc_poly_sum_subexp_le X hX_herm hX_meas (fun _ ↦ A)
    (fun _ ↦ hA) hsub hd₁ hd₂ htail ha₀ a ha hs ht hq_pos hq_sum hq_lt hk hTPSD hcond θ
  refine hmain.trans_eq (congrArg _ (congrArg _ (Finset.sum_congr rfl fun l _ ↦ ?_)))
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hN_pos.ne']

/-- **Uniform-parameter subexponential bound with explicit `min k (p * m)` outer factor** (matching
the paper's `k { a₀^s + ∑ ... }` visual layout with `min k (p * m)` and `a l ^ s`). -/
theorem prob_tKyFanNorm_tCfc_poly_sum_subexp_unif_k_le {Ω : Type*} [MeasurableSpace Ω]
    {m p N n : ℕ} [NeZero p] [NeZero m] [NeZero N] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin N → Ω → Tensor3D (Fin m) (Fin m) p 𝕜)
    (hX_herm : ∀ j ω, IsHermitian (X j ω)) (hX_meas : ∀ j, Measurable (X j))
    (A : Tensor3D (Fin m) (Fin m) p 𝕜) (hA : IsHermitian A)
    (hsub : ∀ j : Fin N, ∀ᵐ ω ∂P, ∀ r : ℕ, 2 ≤ r →
      tLe (tPow (X j ω) r) (((r.factorial : ℝ) / 2) • tPow A 2))
    {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 < d₂)
    (htail : ∀ (j : Fin N) (ε : ℝ), 0 < ε → P.real {ω | 2 + ε < tSingMax (X j ω)} ≤
      2 * (p : ℝ) * d₁ * Real.exp (-d₂ * (m : ℝ) * ε ^ ((3 : ℝ) / 2)))
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (a : Fin n → ℝ) (ha : ∀ l, 0 ≤ a l) {s : ℝ} (hs : 1 ≤ s)
    {t : ℝ} (ht : 0 < t) (ht_lt : (N : ℝ) * (n : ℝ) * s * t < 1) {k : ℕ} (hk : 1 ≤ k)
    (hTPSD : ∀ᵐ ω ∂P, IsTPSD
      (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω)))
    (hcond : ∀ᵐ ω ∂P, tLe
      (tExp (t • tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (∑ j : Fin N, X j ω)))
      (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (tExp (t • ∑ j : Fin N, X j ω))))
    (θ : ℝ) :
    P.real {ω | θ ≤ tKyFanNorm k (tCfc
        (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω))} ≤
      (n + 1 : ℝ) ^ (s - 1) * Real.exp (-θ * t / (min k (p * m) : ℝ)) *
        (min k (p * m) : ℝ) * (a₀ ^ s + ∑ l : Fin n, a l ^ s *
          (1 + ((N : ℝ) * (l.1 + 1 : ℝ) * s * t) * phiTail p m d₁ d₂ +
            (((N : ℝ) * (l.1 + 1 : ℝ) * s * t) ^ 2 /
              (2 * (1 - (N : ℝ) * (l.1 + 1 : ℝ) * s * t))) * tSingMax (tPow A 2))) := by
  have h1 := prob_tKyFanNorm_tCfc_poly_sum_subexp_unif_le X hX_herm hX_meas A hA hsub hd₁ hd₂
    htail ha₀ a ha hs ht ht_lt hk hTPSD hcond θ
  have hmin1 : (1 : ℝ) ≤ (min k (p * m) : ℝ) :=
    le_min (by exact_mod_cast hk) (by
      have hpm : (1 : ℕ) ≤ p * m := Nat.mul_pos (NeZero.pos p) (NeZero.pos m)
      exact_mod_cast hpm)
  have hrhs_nn : 0 ≤ a₀ ^ s + ∑ l : Fin n, a l ^ s *
      (1 + ((N : ℝ) * (l.1 + 1 : ℝ) * s * t) * phiTail p m d₁ d₂ +
        (((N : ℝ) * (l.1 + 1 : ℝ) * s * t) ^ 2 /
          (2 * (1 - (N : ℝ) * (l.1 + 1 : ℝ) * s * t))) * tSingMax (tPow A 2)) := by
    refine add_nonneg (Real.rpow_nonneg ha₀ s) (Finset.sum_nonneg fun l _ ↦ mul_nonneg
      (Real.rpow_nonneg (ha l) s) (add_nonneg (add_nonneg zero_le_one (mul_nonneg (by positivity)
        (phiTail_nonneg p m hd₁ d₂))) ?_))
    have hl : (N : ℝ) * (l.1 + 1 : ℝ) * s * t < 1 := by
      have hl' : (l.1 + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast l.isLt
      have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hcoeff : 0 ≤ (N : ℝ) * s * t :=
        mul_nonneg (mul_nonneg hN (zero_le_one.trans hs)) ht.le
      calc (N : ℝ) * (l.1 + 1 : ℝ) * s * t = (N : ℝ) * s * t * (l.1 + 1 : ℝ) := by ring
        _ ≤ (N : ℝ) * s * t * (n : ℝ) := mul_le_mul_of_nonneg_left hl' hcoeff
        _ = (N : ℝ) * (n : ℝ) * s * t := by ring
        _ < 1 := ht_lt
    exact mul_nonneg (div_nonneg (sq_nonneg _) (by linarith)) (tSingMax_nonneg _)
  calc P.real _
      ≤ (n + 1 : ℝ) ^ (s - 1) * Real.exp (-θ * t / (min k (p * m) : ℝ)) * _ := h1
    _ ≤ (n + 1 : ℝ) ^ (s - 1) * Real.exp (-θ * t / (min k (p * m) : ℝ)) *
          ((min k (p * m) : ℝ) * _) := by
        gcongr; exact le_mul_of_one_le_left hrhs_nn hmin1
    _ = _ := by ring

/-- **`sInf` optimization corollary** over any nonempty feasible parameter set
`T ⊆ (0, 1 / (N n s))` satisfying `ht_lt` and the Loewner condition `hcond`. -/
theorem prob_tKyFanNorm_tCfc_poly_sum_subexp_unif_le_sInf {Ω : Type*} [MeasurableSpace Ω]
    {m p N n : ℕ} [NeZero p] [NeZero m] [NeZero N] {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin N → Ω → Tensor3D (Fin m) (Fin m) p 𝕜)
    (hX_herm : ∀ j ω, IsHermitian (X j ω)) (hX_meas : ∀ j, Measurable (X j))
    (A : Tensor3D (Fin m) (Fin m) p 𝕜) (hA : IsHermitian A)
    (hsub : ∀ j : Fin N, ∀ᵐ ω ∂P, ∀ r : ℕ, 2 ≤ r →
      tLe (tPow (X j ω) r) (((r.factorial : ℝ) / 2) • tPow A 2))
    {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 < d₂)
    (htail : ∀ (j : Fin N) (ε : ℝ), 0 < ε → P.real {ω | 2 + ε < tSingMax (X j ω)} ≤
      2 * (p : ℝ) * d₁ * Real.exp (-d₂ * (m : ℝ) * ε ^ ((3 : ℝ) / 2)))
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (a : Fin n → ℝ) (ha : ∀ l, 0 ≤ a l) {s : ℝ} (hs : 1 ≤ s)
    {k : ℕ} (hk : 1 ≤ k)
    (hTPSD : ∀ᵐ ω ∂P, IsTPSD
      (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω)))
    {T : Set ℝ} (hT_ne : T.Nonempty) (hT_pos : ∀ t ∈ T, 0 < t)
    (hT_lt : ∀ t ∈ T, (N : ℝ) * (n : ℝ) * s * t < 1)
    (hcond : ∀ t ∈ T, ∀ᵐ ω ∂P, tLe
      (tExp (t • tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (∑ j : Fin N, X j ω)))
      (tCfc (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s)
        (tExp (t • ∑ j : Fin N, X j ω))))
    (θ : ℝ) :
    P.real {ω | θ ≤ tKyFanNorm k (tCfc
        (fun x : ℝ ↦ (a₀ + ∑ l : Fin n, a l * x ^ (l.1 + 1)) ^ s) (∑ j : Fin N, X j ω))} ≤
      sInf ((fun t : ℝ ↦ (n + 1 : ℝ) ^ (s - 1) * Real.exp (-θ * t / (min k (p * m) : ℝ)) *
        (a₀ ^ s + ∑ l : Fin n, a l ^ s *
          (1 + ((N : ℝ) * (l.1 + 1 : ℝ) * s * t) * phiTail p m d₁ d₂ +
            (((N : ℝ) * (l.1 + 1 : ℝ) * s * t) ^ 2 /
              (2 * (1 - (N : ℝ) * (l.1 + 1 : ℝ) * s * t))) * tSingMax (tPow A 2)))) '' T) := by
  refine le_csInf (hT_ne.image _) fun b hb ↦ ?_
  rcases hb with ⟨t, ht, rfl⟩
  exact prob_tKyFanNorm_tCfc_poly_sum_subexp_unif_le X hX_herm hX_meas A hA hsub hd₁ hd₂
    htail ha₀ a ha hs (hT_pos t ht) (hT_lt t ht) hk hTPSD (hcond t ht) θ

end SubexpTensorBernstein

end Papers.arxiv_2109_10880
