module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Jarman, Nathan Mankovich, Jacob D.
   Moorman, "Randomized Extended Kaczmarz is a Limit Point of Sketch-and-Project",
   arXiv:2110.05605, https://arxiv.org/abs/2110.05605. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2110_05605.EmbeddingAndLimit
public import Papers.arxiv_2110_05605.SpectralWPrime

import Mathlib.Probability.Independence.InfinitePi

/-!
# Mean-Square Convergence, Loewner Dominance, and Benchmarks for SAP-REK($\epsilon$)

This module completes the convergence analysis of the $\epsilon$-regularized Sketch-and-Project
approximation $\mathrm{SAP\text{-}REK}(\epsilon)$ to Randomized Extended Kaczmarz (REK) from
Sections 3.2 and 4 of Jarman, Mankovich, and Moorman, *Randomized Extended Kaczmarz is a Limit
Point of Sketch-and-Project* (`arXiv:2110.05605v2`), proved under standard Lean axioms.

## Main declarations

- **Exact expected normalized projection & Loewner dominance (`sapRekW`)**:
  `sapRekW`, `sapRekW_def`, `posSemidef_sapRekW`, `isSymm_sapRekW`, `posSemidef_one_sub_sapRekW`,
  `sapRekW_eq_sum_sapRekPairPMF`, `sapRekSurrogateProj_eq_smul_sapRekNormalizedProj`,
  `posSemidef_sapRekNormalizedProj_sub_surrogate`, `sapRekWPrime_eq_sum_sapRekPairPMF`,
  `sapRekWPrime_eq_integral_sapRekPairPMF`, `posSemidef_sapRekW_sub_sapRekWPrime`,
  `integral_sapNormalizedProj_eq_sapRekW`, `posSemidef_integral_sapNormalizedProj_sub_sapRekWPrime`.
- **Nullspace geometry, positive-definite regime, and mean-square convergence**:
  `bNormSq_sapRekMetric_sub_opt_eq_norm_sq`, `bNormSq_sapRekIter_sub_opt_eq_norm_sq`,
  `sapRekIter_sqrt_sub_opt_orthog_ker_sapRekWPrime`, `ker_sapRekW_le_ker_sapRekWPrime`,
  `posDef_sapRekWPrime_of_injective`, `posDef_sapRekW_of_injective`,
  `posDef_expected_sapRekZ_of_injective`, `minEigenvalue_expected_sapRekZ_eq_minPosEigenvalue`,
  `minPosEigenvalue_sapRekWPrime_le_one`, `sapRekRateFormula_le_one`,
  `expected_error_sapRekIter_posDef_le`, `expected_error_sapRekIter_sapRekW_le`,
  `expected_error_sapRekIter_le`, `expected_error_sapRekIter_rateFormula_le`,
  `expected_error_sapRekIter_init_b_le`.
- **Compiled-statement discrepancy counterexample & intended-domain benchmark**:
  `counterexample_sapRek_rhs_missing_perp`, `tall_inconsistent_sapRek_benchmark`.

## Source correspondence

- `main.tex`, Section 3.2 (`\label{SAP-REKlimit}`, lines 755–759 of
  `arXiv:2110.05605v2`): `posDef_expected_sapRekZ_of_injective`,
  `expected_error_sapRekIter_posDef_le`, `expected_error_sapRekIter_sapRekW_le`.
- `main.tex`, Section 4 (`\label{SAP-REKanalysis}`, Theorem 4.1 and
  Eq. `\label{eq:convergence_result}`, lines 772–926 of `arXiv:2110.05605v2`): `sapRekW`,
  `posSemidef_sapRekNormalizedProj_sub_surrogate`, `posSemidef_sapRekW_sub_sapRekWPrime`,
  `sapRekIter_sqrt_sub_opt_orthog_ker_sapRekWPrime`, `expected_error_sapRekIter_le`,
  `expected_error_sapRekIter_rateFormula_le`, `expected_error_sapRekIter_init_b_le`,
  `counterexample_sapRek_rhs_missing_perp`, `tall_inconsistent_sapRek_benchmark`.

## Formalization notes

1. **Theorem 4.1 display (`main.tex`, line 777 of `arXiv:2110.05605v2`)**: the right-hand side
   prints $\|\mathbf{z}^0 - \mathbf{b}_{\mathrm{row}(\mathbf{A})}\|^2$ (omitting $\perp$), whereas
   the proof derivation at Eq. `\label{eq:convergence_result}` (line 925) writes the intended
   orthogonal residual $\|\mathbf{z}^0 - \mathbf{b}_{\mathrm{row}(\mathbf{A})^\perp}\|^2$. On any
   nonzero consistent system with $\mathbf{z}^0 = \mathbf{b}$ and $\mathbf{x}^0 = \mathbf{x}^\star$,
   the unprojected right-hand side vanishes identically while the left-hand side is strictly
   positive at $k = 0$ and $k = 1$; `counterexample_sapRek_rhs_missing_perp` witnesses this on a
   normalized $3 \times 2$ full-column-rank system, and `expected_error_sapRekIter_init_b_le` proves
   the corrected bound of Eq. `\label{eq:convergence_result}`.
2. **Section 3.2 display (`main.tex`, line 757 of `arXiv:2110.05605v2`)**: the right-hand side
   prints $\epsilon \|\mathbf{x}^k - \mathbf{x}^\star\|^2$ as a clerical slip for the initial error
   $\epsilon \|\mathbf{x}^0 - \mathbf{x}^\star\|^2$, and invokes $\lambda_{\min}$ (requiring
   $\ker(\mathbf{A}) = \{0\}$); `expected_error_sapRekIter_posDef_le` formalizes the
   full-column-rank statement with $\mathbf{x}^0$, and `expected_error_sapRekIter_sapRekW_le`
   extends it to arbitrary rectangular matrices via $\lambda_{\min}^+(\mathbf{W}_\epsilon)$ when
   $\mathbf{x}^0 \in \mathrm{range}(\mathbf{A}^T)$.
3. **Theorem 4.1 eigenvalue formula (`main.tex`, lines 780–783 and 897–914 of
   `arXiv:2110.05605v2`)**: $\lambda_{\min}^+(\mathbf{W}'_\epsilon)$ equals
   $\min(1 / (m + 1 / \epsilon), \lambda_-(\sigma_{\min}(\mathbf{A})))$ whenever
   $\mathrm{rank}(\mathbf{A}) < m$ (including all tall systems $n < m$), and is unconditionally at
   least that minimum for every $(m, n)$, so `expected_error_sapRekIter_rateFormula_le` and
   `expected_error_sapRekIter_init_b_le` hold unconditionally for all matrix shapes while recording
   exact rate equality when $\mathrm{rank}(\mathbf{A}) < m$ or $n < m$.
-/

@[expose] public section

namespace Papers.arxiv_2110_05605

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Topology

/-! ### 1. Exact Expected Normalized Projection `sapRekW` & Surrogate Loewner Dominance -/

section SurrogateDominance

variable {m n : ℕ}

private lemma conv_norm_toLp_sq_eq_dotProduct {d : ℕ} (u : Fin d → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

private lemma conv_vecMulVec_transpose {α β : Type*} (u : α → ℝ) (v : β → ℝ) :
    (Matrix.vecMulVec u v)ᵀ = Matrix.vecMulVec v u := by
  ext a b
  simp [Matrix.vecMulVec_apply, mul_comm]

private lemma conv_sum_elim_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (z u : α → ℝ) (x v : β → ℝ) :
    Sum.elim z x ⬝ᵥ Sum.elim u v = z ⬝ᵥ u + x ⬝ᵥ v := by
  simp [dotProduct]

private lemma conv_measurable_sapRekSketch :
    Measurable (fun p : Fin m × Fin n ↦ sapRekSketch n m p.1 p.2) :=
  Measurable.of_discrete

private lemma conv_integral_pmf_matrix {α κ : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype κ] [DecidableEq κ] (D : PMF α) (F : α → Matrix κ κ ℝ) :
    ∫ a, F a ∂D.toMeasure = ∑ a : α, (D a).toReal • F a := by
  have hfin : D.support.Finite := Set.toFinite _
  rw [D.integral_toMeasure_eq_sum_of_support_finite hfin F]
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
  have ha0 : D a = 0 := (D.apply_eq_zero_iff a).mpr fun hmem ↦ ha (hfin.mem_toFinset.mpr hmem)
  simp [ha0]

private lemma conv_integral_pmf_real {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (D : PMF α) (g : α → ℝ) :
    ∫ a, g a ∂D.toMeasure = ∑ a : α, (D a).toReal * g a := by
  have hfin : D.support.Finite := Set.toFinite _
  rw [D.integral_toMeasure_eq_sum_of_support_finite hfin g]
  simp_rw [smul_eq_mul]
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
  have ha0 : D a = 0 := (D.apply_eq_zero_iff a).mpr fun hmem ↦ ha (hfin.mem_toFinset.mpr hmem)
  simp [ha0]

private lemma conv_posSemidef_sum_smul {α κ : Type*} [Finite κ] (s : Finset α) (w : α → ℝ)
    (M : α → Matrix κ κ ℝ) (hw : ∀ a ∈ s, 0 ≤ w a) (hM : ∀ a ∈ s, (M a).PosSemidef) :
    (∑ a ∈ s, w a • M a).PosSemidef := by
  classical
  cases nonempty_fintype κ
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert b t hb ih =>
      rw [Finset.sum_insert hb]
      exact ((hM b (Finset.mem_insert_self b t)).smul (hw b (Finset.mem_insert_self b t))).add
        (ih (fun a ha ↦ hw a (Finset.mem_insert_of_mem ha))
          (fun a ha ↦ hM a (Finset.mem_insert_of_mem ha)))

/-- Exact expected normalized projection matrix $\mathbf{W}_\epsilon =
\mathbb{E}_{(i, j) \sim \mathrm{sapRekPairPMF}}[\mathbf{B}_\epsilon^{-1/2} \mathbf{Z}_\epsilon
\mathbf{B}_\epsilon^{-1/2}]$ of $\mathrm{SAP\text{-}REK}(\epsilon)$. -/
noncomputable def sapRekW (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (hA : A ≠ 0) (hε : 0 < ε) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  ∫ p, sapNormalizedProj (rekEmbedMatrix A) (sapRekMetric m n ε) (sapRekSketch n m p.1 p.2)
    ∂(sapRekPairPMF A ε hA hε).toMeasure

/-- Definitional integral formula for `sapRekW`. -/
theorem sapRekW_def (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (hA : A ≠ 0) (hε : 0 < ε) :
    sapRekW A ε hA hε =
      ∫ p, sapNormalizedProj (rekEmbedMatrix A) (sapRekMetric m n ε) (sapRekSketch n m p.1 p.2)
        ∂(sapRekPairPMF A ε hA hε).toMeasure := rfl

/-- Finite-sum expansion of `sapRekW` over `Fin m × Fin n` weighted by `sapRekPairPMF`. -/
theorem sapRekW_eq_sum_sapRekPairPMF (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (hA : A ≠ 0)
    (hε : 0 < ε) :
    sapRekW A ε hA hε = ∑ p : Fin m × Fin n, (sapRekPairPMF A ε hA hε p).toReal •
      sapNormalizedProj (rekEmbedMatrix A) (sapRekMetric m n ε) (sapRekSketch n m p.1 p.2) := by
  rw [sapRekW_def, conv_integral_pmf_matrix]

/-- Positive semidefiniteness of `sapRekW A ε hA hε`. -/
theorem posSemidef_sapRekW (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (hA : A ≠ 0) (hε : 0 < ε) :
    (sapRekW A ε hA hε).PosSemidef := by
  rw [sapRekW_def]
  exact posSemidef_integral_sapNormalizedProj (posDef_sapRekMetric hε) (rekEmbedMatrix A)
    conv_measurable_sapRekSketch

/-- Symmetry of `sapRekW A ε hA hε`. -/
theorem isSymm_sapRekW (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (hA : A ≠ 0) (hε : 0 < ε) :
    (sapRekW A ε hA hε).IsSymm :=
  (posSemidef_sapRekW A ε hA hε).isHermitian.isSymm

/-- Positive semidefiniteness of `1 - sapRekW A ε hA hε`. -/
theorem posSemidef_one_sub_sapRekW (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (hA : A ≠ 0)
    (hε : 0 < ε) : (1 - sapRekW A ε hA hε).PosSemidef := by
  rw [sapRekW_def]
  exact posSemidef_one_sub_integral_sapNormalizedProj (posDef_sapRekMetric hε) (rekEmbedMatrix A)
    conv_measurable_sapRekSketch

/-- When `colVec A j ≠ 0` and `0 < ε`, rescaling the exact normalized projection matrix by the
dropped-determinant ratio `sapRekGramDet A ε i j / (‖A_{:j}‖² * (1 + ε⁻¹ * ‖A_{i:}‖²))` yields
`sapRekSurrogateProj A ε i j`. -/
theorem sapRekSurrogateProj_eq_smul_sapRekNormalizedProj {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ}
    (i : Fin m) {j : Fin n} (hj : colVec A j ≠ 0) (hε : 0 < ε) :
    (sapRekGramDet A ε i j /
        ((colVec A j ⬝ᵥ colVec A j) * (1 + ε⁻¹ * (rowVec A i ⬝ᵥ rowVec A i)))) •
      sapNormalizedProj (rekEmbedMatrix A) (sapRekMetric m n ε) (sapRekSketch n m i j) =
      sapRekSurrogateProj A ε i j := by
  have hdet_ne : sapRekGramDet A ε i j ≠ 0 := (sapRekGramDet_pos i hj hε).ne'
  rw [sapRekNormalizedProj_eq_block i hj hε, sapRekSurrogateProj_def, smul_smul, div_eq_mul_inv,
    mul_right_comm, mul_inv_cancel₀ hdet_ne, one_mul]
  congr 1
  congr 1
  · simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_neg,
      conv_vecMulVec_transpose, neg_smul]
  · rw [smul_smul]

/-- Pointwise Loewner dominance of the exact normalized projection over `sapRekSurrogateProj` for
every row `i`, every column `j` (zero or nonzero), and every `0 < ε`. -/
theorem posSemidef_sapRekNormalizedProj_sub_surrogate (A : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ}
    (i : Fin m) (j : Fin n) (hε : 0 < ε) :
    (sapNormalizedProj (rekEmbedMatrix A) (sapRekMetric m n ε) (sapRekSketch n m i j) -
      sapRekSurrogateProj A ε i j).PosSemidef := by
  by_cases hj : colVec A j = 0
  · rw [sapRekSurrogateProj_of_colVec_eq_zero ε i hj, sub_zero]
    exact posSemidef_sapNormalizedProj (posDef_sapRekMetric hε) (rekEmbedMatrix A)
      (sapRekSketch n m i j)
  · rw [← sapRekSurrogateProj_eq_smul_sapRekNormalizedProj i hj hε]
    exact posSemidef_sapRekNormalizedProj_sub_droppedDet i hj hε

/-- Finite-sum representation of `sapRekWPrime A ε` with respect to `sapRekPairPMF A ε hA hε`. -/
theorem sapRekWPrime_eq_sum_sapRekPairPMF {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ} (hA : A ≠ 0)
    (hε : 0 < ε) :
    sapRekWPrime A ε = ∑ p : Fin m × Fin n,
      (sapRekPairPMF A ε hA hε p).toReal • sapRekSurrogateProj A ε p.1 p.2 := by
  rw [sapRekWPrime_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sapRekPairPMF_toReal, sapRekRowPMF_toReal, rekColPMF_toReal, sapRekRowWeight_def]

/-- Bochner expectation representation of `sapRekWPrime A ε` under `sapRekPairPMF A ε hA hε`. -/
theorem sapRekWPrime_eq_integral_sapRekPairPMF {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ} (hA : A ≠ 0)
    (hε : 0 < ε) :
    sapRekWPrime A ε =
      ∫ p, sapRekSurrogateProj A ε p.1 p.2 ∂(sapRekPairPMF A ε hA hε).toMeasure := by
  rw [conv_integral_pmf_matrix, sapRekWPrime_eq_sum_sapRekPairPMF hA hε]

/-- **Surrogate Loewner minorant theorem ($\mathbf{W}'_\epsilon \preceq \mathbf{W}_\epsilon$)**:
for any nonzero matrix `A` and `0 < ε`, `sapRekW A ε hA hε - sapRekWPrime A ε` is positive
semidefinite. -/
theorem posSemidef_sapRekW_sub_sapRekWPrime {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ} (hA : A ≠ 0)
    (hε : 0 < ε) : (sapRekW A ε hA hε - sapRekWPrime A ε).PosSemidef := by
  rw [sapRekW_eq_sum_sapRekPairPMF, sapRekWPrime_eq_sum_sapRekPairPMF hA hε,
    ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  exact conv_posSemidef_sum_smul Finset.univ _ _ (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun p _ ↦ posSemidef_sapRekNormalizedProj_sub_surrogate A p.1 p.2 hε)

/-- Pushforward identity equating the Bochner expectation of `sapNormalizedProj` along any random
index pair `ij₀ : Ω → Fin m × Fin n` with law `sapRekPairPMF A ε hA hε` to `sapRekW A ε hA hε`. -/
theorem integral_sapNormalizedProj_eq_sapRekW {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ} (hA : A ≠ 0) (hε : 0 < ε) {ij₀ : Ω → Fin m × Fin n}
    (hij₀ : AEMeasurable ij₀ P) (hlaw : P.map ij₀ = (sapRekPairPMF A ε hA hε).toMeasure) :
    (∫ ω, sapNormalizedProj (rekEmbedMatrix A) (sapRekMetric m n ε)
        (sapRekSketch n m (ij₀ ω).1 (ij₀ ω).2) ∂P) = sapRekW A ε hA hε := by
  let F : Fin m × Fin n → Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := fun p ↦
    sapNormalizedProj (rekEmbedMatrix A) (sapRekMetric m n ε) (sapRekSketch n m p.1 p.2)
  have hF : Measurable F := Measurable.of_discrete
  have hmap := MeasureTheory.integral_map hij₀ hF.aestronglyMeasurable
  rw [hlaw, ← sapRekW_def] at hmap
  exact hmap.symm

/-- On any measure space `(Ω, P)` where `ij₀` has pushforward law `sapRekPairPMF A ε hA hε`, the
expected normalized projection matrix dominates `sapRekWPrime A ε` in the Loewner order. -/
theorem posSemidef_integral_sapNormalizedProj_sub_sapRekWPrime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ} (hA : A ≠ 0) (hε : 0 < ε)
    {ij₀ : Ω → Fin m × Fin n} (hij₀ : AEMeasurable ij₀ P)
    (hlaw : P.map ij₀ = (sapRekPairPMF A ε hA hε).toMeasure) :
    ((∫ ω, sapNormalizedProj (rekEmbedMatrix A) (sapRekMetric m n ε)
        (sapRekSketch n m (ij₀ ω).1 (ij₀ ω).2) ∂P) - sapRekWPrime A ε).PosSemidef := by
  rw [integral_sapNormalizedProj_eq_sapRekW hA hε hij₀ hlaw]
  exact posSemidef_sapRekW_sub_sapRekWPrime hA hε

end SurrogateDominance

/-! ### 2. Nullspace Orthogonality, Positive-Definite Regime, and Mean-Square Convergence -/

section ConvergenceTheorems

variable {m n : ℕ}

private local instance conv_instNonUnitalCFC {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical infer_instance

private lemma conv_mulVec_eq_zero_of_dotProduct_eq_zero {κ : Type*} [Fintype κ]
    {M : Matrix κ κ ℝ} (hM : M.PosSemidef) {w : κ → ℝ} (hw : w ⬝ᵥ (M *ᵥ w) = 0) :
    M *ᵥ w = 0 := by
  classical
  let R : Matrix κ κ ℝ := CFC.sqrt M
  have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hRsymm : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hRw : (R *ᵥ w) ⬝ᵥ (R *ᵥ w) = 0 := by
    calc (R *ᵥ w) ⬝ᵥ (R *ᵥ w) = (R *ᵥ w) ⬝ᵥ (Rᵀ *ᵥ w) := by rw [hRsymm]
      _ = ((R *ᵥ w) ᵥ* Rᵀ) ⬝ᵥ w := by rw [Matrix.dotProduct_mulVec]
      _ = w ⬝ᵥ (M *ᵥ w) := by
            rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hRR, dotProduct_comm]
      _ = 0 := hw
  rw [← hRR, ← Matrix.mulVec_mulVec, dotProduct_self_eq_zero.mp hRw, Matrix.mulVec_zero]

private lemma conv_posDef_of_posSemidef_ker_trivial {κ : Type*} [Fintype κ]
    {M : Matrix κ κ ℝ} (hM : M.PosSemidef) (hker : ∀ w : κ → ℝ, M *ᵥ w = 0 → w = 0) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hM.isHermitian fun w hw ↦ ?_
  rw [star_trivial]
  have hnn : 0 ≤ w ⬝ᵥ (M *ᵥ w) := by simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg w
  exact lt_of_le_of_ne hnn fun h0 ↦
    hw (hker w (conv_mulVec_eq_zero_of_dotProduct_eq_zero hM h0.symm))

private lemma conv_sketch_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ} (hA : A ≠ 0) (hε : 0 < ε)
    {ij : ℕ → Ω → Fin m × Fin n} (hmeas : ∀ k, Measurable (ij k)) (hind : iIndepFun ij P)
    (hlaw : ∀ k, P.map (ij k) = (sapRekPairPMF A ε hA hε).toMeasure) :
    let S : ℕ → Ω → Matrix (Fin n ⊕ Fin m) (Fin 1 ⊕ Fin 1) ℝ :=
      fun k ω ↦ sapRekSketch n m (ij k ω).1 (ij k ω).2
    (∀ k, Measurable (S k)) ∧ iIndepFun S P ∧ (∀ k, IdentDistrib (S k) (S 0) P P) := by
  let φ : Fin m × Fin n → Matrix (Fin n ⊕ Fin m) (Fin 1 ⊕ Fin 1) ℝ :=
    fun p ↦ sapRekSketch n m p.1 p.2
  have hφ : Measurable φ := conv_measurable_sapRekSketch
  refine ⟨fun k ↦ hφ.comp (hmeas k), hind.comp (fun _ ↦ φ) (fun _ ↦ hφ), fun k ↦ ?_⟩
  have hid_ij : IdentDistrib (ij k) (ij 0) P P :=
    { aemeasurable_fst := (hmeas k).aemeasurable
      aemeasurable_snd := (hmeas 0).aemeasurable
      map_eq := (hlaw k).trans (hlaw 0).symm }
  exact hid_ij.comp hφ

/-- Euclidean $L^2$-norm decomposition of the $\mathbf{B}_\epsilon$-norm squared distance to the
saddle-point optimum `rekEmbedOpt A b`. -/
theorem bNormSq_sapRekMetric_sub_opt_eq_norm_sq (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (ε : ℝ) (z : Fin m → ℝ) (x : Fin n → ℝ) :
    bNormSq (sapRekMetric m n ε) (Sum.elim z x - rekEmbedOpt A b) =
      ‖WithLp.toLp 2 (z - orthResidual A b)‖ ^ 2 +
        ε * ‖WithLp.toLp 2 (x - leastSquaresSol A b)‖ ^ 2 := by
  rw [bNormSq_sapRekMetric_sub_opt, conv_norm_toLp_sq_eq_dotProduct,
    conv_norm_toLp_sq_eq_dotProduct]

/-- Euclidean $L^2$-norm decomposition of the $\mathbf{B}_\epsilon$-norm squared error along any
$\mathrm{SAP\text{-}REK}(\epsilon)$ iterate `sapRekIter A b ε ij y₀ k ω`. -/
theorem bNormSq_sapRekIter_sub_opt_eq_norm_sq {Ω : Type*} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (ε : ℝ) (ij : ℕ → Ω → Fin m × Fin n) (y₀ : Fin m ⊕ Fin n → ℝ) (k : ℕ)
    (ω : Ω) :
    bNormSq (sapRekMetric m n ε) (sapRekIter A b ε ij y₀ k ω - rekEmbedOpt A b) =
      ‖WithLp.toLp 2 (sapRekIter A b ε ij y₀ k ω ∘ Sum.inl - orthResidual A b)‖ ^ 2 +
        ε * ‖WithLp.toLp 2 (sapRekIter A b ε ij y₀ k ω ∘ Sum.inr - leastSquaresSol A b)‖ ^ 2 := by
  let y := sapRekIter A b ε ij y₀ k ω
  change bNormSq (sapRekMetric m n ε) (y - rekEmbedOpt A b) = _
  rw [← Sum.elim_comp_inl_inr y, bNormSq_sapRekMetric_sub_opt_eq_norm_sq]

/-- **Trajectory kernel-orthogonality invariant**: whenever `A ≠ 0`, `0 < ε`, and
`x₀ ∈ Set.range Aᵀ.mulVec`, the $\mathbf{B}_\epsilon^{1/2}$-scaled error of `sapRekIter` at every
step `k` and sample path `ω` is orthogonal to `ker (sapRekWPrime A ε)`. -/
theorem sapRekIter_sqrt_sub_opt_orthog_ker_sapRekWPrime {Ω : Type*}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (b : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ij : ℕ → Ω → Fin m × Fin n) (z₀ : Fin m → ℝ) {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ Set.range Aᵀ.mulVec) (k : ℕ) (ω : Ω) (w : Fin m ⊕ Fin n → ℝ)
    (hw : sapRekWPrime A ε *ᵥ w = 0) :
    w ⬝ᵥ ((CFC.sqrt (sapRekMetric m n ε)) *ᵥ
      (sapRekIter A b ε ij (Sum.elim z₀ x₀) k ω - rekEmbedOpt A b)) = 0 := by
  rw [← Sum.elim_comp_inl_inr w] at hw ⊢
  obtain ⟨hw_inl, hw_inr⟩ :=
    (sapRekWPrime_mulVec_eq_zero_iff hA hε (w ∘ Sum.inl) (w ∘ Sum.inr)).mp hw
  let y := sapRekIter A b ε ij (Sum.elim z₀ x₀) k ω
  have hsub : y - rekEmbedOpt A b =
      Sum.elim (y ∘ Sum.inl - orthResidual A b) (y ∘ Sum.inr - leastSquaresSol A b) := by
    ext (i | j) <;> simp [y]
  obtain ⟨v, hv⟩ := sapRekIter_inr_sub_leastSquaresSol_mem_range_transpose b ε ij z₀ hx₀ k ω
  change Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) ⬝ᵥ
      ((CFC.sqrt (sapRekMetric m n ε)) *ᵥ (y - rekEmbedOpt A b)) = 0
  rw [hw_inl, hsub, sqrt_sapRekMetric hε]
  have hc1 : Sum.elim (y ∘ Sum.inl - orthResidual A b) (y ∘ Sum.inr - leastSquaresSol A b) ∘
      Sum.inl = y ∘ Sum.inl - orthResidual A b := rfl
  have hc2 : Sum.elim (y ∘ Sum.inl - orthResidual A b) (y ∘ Sum.inr - leastSquaresSol A b) ∘
      Sum.inr = y ∘ Sum.inr - leastSquaresSol A b := rfl
  rw [Matrix.fromBlocks_mulVec, hc1, hc2, ← hv]
  simp only [Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, zero_add, Matrix.smul_mulVec]
  rw [conv_sum_elim_dotProduct, zero_dotProduct, zero_add, dotProduct_smul, smul_eq_mul,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hw_inr, zero_dotProduct, mul_zero]

/-- Nullspace inclusion `ker (sapRekW A ε hA hε) ⊆ ker (sapRekWPrime A ε)` induced by Loewner
dominance `sapRekWPrime A ε ≤ sapRekW A ε hA hε`. -/
theorem ker_sapRekW_le_ker_sapRekWPrime {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ} (hA : A ≠ 0)
    (hε : 0 < ε) {w : Fin m ⊕ Fin n → ℝ} (hw : sapRekW A ε hA hε *ᵥ w = 0) :
    sapRekWPrime A ε *ᵥ w = 0 := by
  have hle0 : w ⬝ᵥ (sapRekWPrime A ε *ᵥ w) ≤ 0 := by
    have h := (posSemidef_sapRekW_sub_sapRekWPrime hA hε).dotProduct_mulVec_nonneg w
    rwa [star_trivial, Matrix.sub_mulVec, hw, dotProduct_sub, dotProduct_zero, sub_nonneg] at h
  have hge0 : 0 ≤ w ⬝ᵥ (sapRekWPrime A ε *ᵥ w) := by
    simpa only [star_trivial] using (posSemidef_sapRekWPrime A hε.le).dotProduct_mulVec_nonneg w
  exact conv_mulVec_eq_zero_of_dotProduct_eq_zero (posSemidef_sapRekWPrime A hε.le)
    (le_antisymm hle0 hge0)

/-- When `A ≠ 0`, `0 < ε`, and `A.mulVec` is injective (full column rank), `sapRekWPrime A ε` is
strictly positive definite. -/
theorem posDef_sapRekWPrime_of_injective {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) {ε : ℝ}
    (hε : 0 < ε) (hinj : Function.Injective A.mulVec) : (sapRekWPrime A ε).PosDef := by
  refine conv_posDef_of_posSemidef_ker_trivial (posSemidef_sapRekWPrime A hε.le) fun w hw ↦ ?_
  rw [← Sum.elim_comp_inl_inr w] at hw ⊢
  obtain ⟨hz, hx⟩ := (sapRekWPrime_mulVec_eq_zero_iff hA hε (w ∘ Sum.inl) (w ∘ Sum.inr)).mp hw
  have hx0 : w ∘ Sum.inr = 0 := hinj (by simpa using hx)
  rw [hz, hx0]
  ext (i | j) <;> rfl

/-- When `A ≠ 0`, `0 < ε`, and `A.mulVec` is injective, the exact expected normalized projection
`sapRekW A ε hA hε` is strictly positive definite. -/
theorem posDef_sapRekW_of_injective {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) {ε : ℝ}
    (hε : 0 < ε) (hinj : Function.Injective A.mulVec) : (sapRekW A ε hA hε).PosDef := by
  refine conv_posDef_of_posSemidef_ker_trivial (posSemidef_sapRekW A ε hA hε) fun w hw ↦ ?_
  have hw' := ker_sapRekW_le_ker_sapRekWPrime hA hε hw
  rw [← Sum.elim_comp_inl_inr w] at hw' ⊢
  obtain ⟨hz, hx⟩ := (sapRekWPrime_mulVec_eq_zero_iff hA hε (w ∘ Sum.inl) (w ∘ Sum.inr)).mp hw'
  have hx0 : w ∘ Sum.inr = 0 := hinj (by simpa using hx)
  rw [hz, hx0]
  ext (i | j) <;> rfl

/-- When `A ≠ 0`, `0 < ε`, and `A.mulVec` is injective, the expected unnormalized update matrix
`∫ ω, sapZ (rekEmbedMatrix A) (sapRekMetric m n ε) (sapRekSketch n m (ij₀ ω).1 (ij₀ ω).2) ∂P` is
strictly positive definite on any probability space where `ij₀` has law `sapRekPairPMF A ε hA hε`.
-/
theorem posDef_expected_sapRekZ_of_injective {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hinj : Function.Injective A.mulVec) {ij₀ : Ω → Fin m × Fin n} (hij₀ : Measurable ij₀)
    (hlaw : P.map ij₀ = (sapRekPairPMF A ε hA hε).toMeasure) :
    (∫ ω, sapZ (rekEmbedMatrix A) (sapRekMetric m n ε)
      (sapRekSketch n m (ij₀ ω).1 (ij₀ ω).2) ∂P).PosDef := by
  let B := sapRekMetric m n ε
  have hB : B.PosDef := posDef_sapRekMetric hε
  let S₀ : Ω → Matrix (Fin n ⊕ Fin m) (Fin 1 ⊕ Fin 1) ℝ :=
    fun ω ↦ sapRekSketch n m (ij₀ ω).1 (ij₀ ω).2
  have hS₀ : Measurable S₀ := conv_measurable_sapRekSketch.comp hij₀
  have hnorm_eq : (CFC.sqrt B)⁻¹ * (∫ ω, sapZ (rekEmbedMatrix A) B (S₀ ω) ∂P) * (CFC.sqrt B)⁻¹ =
      sapRekW A ε hA hε := by
    rw [← integral_sapNormalizedProj_eq hB (rekEmbedMatrix A) hS₀,
      integral_sapNormalizedProj_eq_sapRekW hA hε hij₀.aemeasurable hlaw]
  have hmul_right : CFC.sqrt B * (CFC.sqrt B)⁻¹ = 1 := by
    rw [inv_sqrt_sapRekMetric hε, sqrt_sapRekMetric hε, Matrix.fromBlocks_multiply]
    simp [(Real.sqrt_pos.mpr hε).ne', Matrix.fromBlocks_one]
  have hmul_left : (CFC.sqrt B)⁻¹ * CFC.sqrt B = 1 := by
    rw [inv_sqrt_sapRekMetric hε, sqrt_sapRekMetric hε, Matrix.fromBlocks_multiply]
    simp [(Real.sqrt_pos.mpr hε).ne', Matrix.fromBlocks_one]
  have hunit : IsUnit (CFC.sqrt B) := isUnit_iff_exists_inv.mpr ⟨(CFC.sqrt B)⁻¹, hmul_right⟩
  have hSH : (CFC.sqrt B)ᴴ = CFC.sqrt B := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, sqrt_sapRekMetric hε,
      Matrix.fromBlocks_transpose]
    simp
  have hEZ_eq : (∫ ω, sapZ (rekEmbedMatrix A) B (S₀ ω) ∂P) =
      (CFC.sqrt B)ᴴ * sapRekW A ε hA hε * CFC.sqrt B := by
    rw [hSH, ← hnorm_eq]
    calc (∫ ω, sapZ (rekEmbedMatrix A) B (S₀ ω) ∂P)
        = (CFC.sqrt B * (CFC.sqrt B)⁻¹) * (∫ ω, sapZ (rekEmbedMatrix A) B (S₀ ω) ∂P) *
            ((CFC.sqrt B)⁻¹ * CFC.sqrt B) := by rw [hmul_right, hmul_left]; simp
      _ = CFC.sqrt B * ((CFC.sqrt B)⁻¹ * (∫ ω, sapZ (rekEmbedMatrix A) B (S₀ ω) ∂P) *
            (CFC.sqrt B)⁻¹) * CFC.sqrt B := by simp only [Matrix.mul_assoc]
  rw [hEZ_eq]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit).mpr
    (posDef_sapRekW_of_injective hA hε hinj)

/-- Identification of the positive-definite minimum eigenvalue
`λ_min(B_ε^{-1/2} E[Z] B_ε^{-1/2})` with `minPosEigenvalue (sapRekW A ε hA hε)` when `A.mulVec` is
injective. -/
theorem minEigenvalue_expected_sapRekZ_eq_minPosEigenvalue {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) {ε : ℝ}
    (hε : 0 < ε) (hinj : Function.Injective A.mulVec) {ij₀ : Ω → Fin m × Fin n}
    (hij₀ : Measurable ij₀) (hlaw : P.map ij₀ = (sapRekPairPMF A ε hA hε).toMeasure) :
    let _ : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl ⟨0, pos_rows_of_ne_zero hA⟩⟩
    (posDef_inv_sqrt_mul_sapZ (posDef_sapRekMetric (m := m) (n := n) hε)
      (posDef_expected_sapRekZ_of_injective hA hε hinj hij₀ hlaw)).isHermitian.minEigenvalue =
      minPosEigenvalue (sapRekW A ε hA hε) := by
  dsimp only
  let _ : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl ⟨0, pos_rows_of_ne_zero hA⟩⟩
  let hB := posDef_sapRekMetric (m := m) (n := n) hε
  let hEZ := posDef_expected_sapRekZ_of_injective hA hε hinj hij₀ hlaw
  have hS₀ : Measurable (fun ω ↦ sapRekSketch n m (ij₀ ω).1 (ij₀ ω).2) :=
    conv_measurable_sapRekSketch.comp hij₀
  rw [← minPosEigenvalue_eq_minEigenvalue_of_posDef (posDef_inv_sqrt_mul_sapZ hB hEZ),
    ← integral_sapNormalizedProj_eq hB (rekEmbedMatrix A) hS₀,
    integral_sapNormalizedProj_eq_sapRekW hA hε hij₀.aemeasurable hlaw]

/-- Upper bound `minPosEigenvalue (sapRekWPrime A ε) ≤ 1` for every `A ≠ 0` and `0 < ε`. -/
theorem minPosEigenvalue_sapRekWPrime_le_one {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) {ε : ℝ}
    (hε : 0 < ε) : minPosEigenvalue (sapRekWPrime A ε) ≤ 1 := by
  have h1 : (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) - sapRekWPrime A ε =
      (1 - sapRekW A ε hA hε) + (sapRekW A ε hA hε - sapRekWPrime A ε) := by abel
  exact minPosEigenvalue_le_one_of_one_sub_posSemidef (posSemidef_sapRekWPrime A hε.le)
    (h1 ▸ (posSemidef_one_sub_sapRekW A ε hA hε).add (posSemidef_sapRekW_sub_sapRekWPrime hA hε))

/-- Upper bound `sapRekRateFormula m ε A.minPosSingularValue ≤ 1` for every unit-Frobenius matrix
`frobNormSq A = 1` and `0 < ε`. -/
theorem sapRekRateFormula_le_one {A : Matrix (Fin m) (Fin n) ℝ} (hfrob : frobNormSq A = 1) {ε : ℝ}
    (hε : 0 < ε) : sapRekRateFormula m ε A.minPosSingularValue ≤ 1 := by
  have hA : A ≠ 0 := frobNormSq_pos_iff.mp (by rw [hfrob]; norm_num)
  exact (sapRekRateFormula_le_minPosEigenvalue_sapRekWPrime hfrob hε).trans
    (minPosEigenvalue_sapRekWPrime_le_one hA hε)

/-- **Full-column-rank positive-definite convergence of $\mathrm{SAP\text{-}REK}(\epsilon)$**:
when `A ≠ 0`, `0 < ε`, and `A.mulVec` is injective, for completely arbitrary initial iterates
`z₀ : Fin m → ℝ` and `x₀ : Fin n → ℝ`, the expected $\mathbf{B}_\epsilon$-weighted error contracts
at rate `(1 - λ_min(B_ε^{-1/2} E[Z] B_ε^{-1/2})) ^ k`. -/
theorem expected_error_sapRekIter_posDef_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (b : Fin m → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hinj : Function.Injective A.mulVec) (z₀ : Fin m → ℝ) (x₀ : Fin n → ℝ)
    {ij : ℕ → Ω → Fin m × Fin n} (hmeas : ∀ k, Measurable (ij k)) (hind : iIndepFun ij P)
    (hlaw : ∀ k, P.map (ij k) = (sapRekPairPMF A ε hA hε).toMeasure) (k : ℕ) :
    let _ : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl ⟨0, pos_rows_of_ne_zero hA⟩⟩
    let hB := posDef_sapRekMetric (m := m) (n := n) hε
    let hEZ := posDef_expected_sapRekZ_of_injective hA hε hinj (hmeas 0) (hlaw 0)
    ∫ ω, (‖WithLp.toLp 2
          (sapRekIter A b ε ij (Sum.elim z₀ x₀) k ω ∘ Sum.inl - orthResidual A b)‖ ^ 2 +
        ε * ‖WithLp.toLp 2
          (sapRekIter A b ε ij (Sum.elim z₀ x₀) k ω ∘ Sum.inr - leastSquaresSol A b)‖ ^ 2) ∂P ≤
      (1 - (posDef_inv_sqrt_mul_sapZ hB hEZ).isHermitian.minEigenvalue) ^ k *
        (‖WithLp.toLp 2 (z₀ - orthResidual A b)‖ ^ 2 +
          ε * ‖WithLp.toLp 2 (x₀ - leastSquaresSol A b)‖ ^ 2) := by
  dsimp only
  let _ : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl ⟨0, pos_rows_of_ne_zero hA⟩⟩
  let hB := posDef_sapRekMetric (m := m) (n := n) hε
  let hEZ := posDef_expected_sapRekZ_of_injective hA hε hinj (hmeas 0) (hlaw 0)
  obtain ⟨hS_meas, hS_indep, hS_id⟩ := conv_sketch_iid hA hε hmeas hind hlaw
  have hbound := expected_bNormSq_sapIter_sub_le_of_posDef P hB hS_meas hS_indep hS_id
    (Sum.elim z₀ x₀) (rekEmbedMatrix_mulVec_opt A b) hEZ k
  simp_rw [← sapRekIter_def, bNormSq_sapRekIter_sub_opt_eq_norm_sq,
    bNormSq_sapRekMetric_sub_opt_eq_norm_sq] at hbound
  exact hbound

/-- **Exact-expectation rectangular convergence of $\mathrm{SAP\text{-}REK}(\epsilon)$**: for any
`A ≠ 0`, `0 < ε`, arbitrary `z₀ : Fin m → ℝ`, and `x₀ ∈ Set.range Aᵀ.mulVec`, the expected
$\mathbf{B}_\epsilon$-weighted error contracts at rate
`(1 - minPosEigenvalue (sapRekW A ε hA hε)) ^ k`. -/
theorem expected_error_sapRekIter_sapRekW_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (b : Fin m → ℝ) {ε : ℝ}
    (hε : 0 < ε) (z₀ : Fin m → ℝ) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Set.range Aᵀ.mulVec)
    {ij : ℕ → Ω → Fin m × Fin n} (hmeas : ∀ k, Measurable (ij k)) (hind : iIndepFun ij P)
    (hlaw : ∀ k, P.map (ij k) = (sapRekPairPMF A ε hA hε).toMeasure) (k : ℕ) :
    ∫ ω, (‖WithLp.toLp 2
          (sapRekIter A b ε ij (Sum.elim z₀ x₀) k ω ∘ Sum.inl - orthResidual A b)‖ ^ 2 +
        ε * ‖WithLp.toLp 2
          (sapRekIter A b ε ij (Sum.elim z₀ x₀) k ω ∘ Sum.inr - leastSquaresSol A b)‖ ^ 2) ∂P ≤
      (1 - minPosEigenvalue (sapRekW A ε hA hε)) ^ k *
        (‖WithLp.toLp 2 (z₀ - orthResidual A b)‖ ^ 2 +
          ε * ‖WithLp.toLp 2 (x₀ - leastSquaresSol A b)‖ ^ 2) := by
  obtain ⟨hS_meas, hS_indep, hS_id⟩ := conv_sketch_iid hA hε hmeas hind hlaw
  have hle : ((∫ ω, sapNormalizedProj (rekEmbedMatrix A) (sapRekMetric m n ε)
      (sapRekSketch n m (ij 0 ω).1 (ij 0 ω).2) ∂P) - sapRekW A ε hA hε).PosSemidef := by
    rw [integral_sapNormalizedProj_eq_sapRekW hA hε (hmeas 0).aemeasurable (hlaw 0), sub_self]
    exact Matrix.PosSemidef.zero
  have hsub : ∀ (t : ℕ) (ω : Ω) (w : Fin m ⊕ Fin n → ℝ), sapRekW A ε hA hε *ᵥ w = 0 →
      w ⬝ᵥ ((CFC.sqrt (sapRekMetric m n ε)) *ᵥ
        (sapIter (rekEmbedMatrix A) (rekEmbedRhs b) (sapRekMetric m n ε)
          (fun j ω' ↦ sapRekSketch n m (ij j ω').1 (ij j ω').2)
          (Sum.elim z₀ x₀) t ω - rekEmbedOpt A b)) = 0 := fun t ω w hw ↦ by
    rw [← sapRekIter_def]
    exact sapRekIter_sqrt_sub_opt_orthog_ker_sapRekWPrime hA b hε ij z₀ hx₀ t ω w
      (ker_sapRekW_le_ker_sapRekWPrime hA hε hw)
  have hbound := expected_bNormSq_sapIter_sub_le_of_minorant P (posDef_sapRekMetric hε) hS_meas
    hS_indep hS_id (Sum.elim z₀ x₀) (rekEmbedMatrix_mulVec_opt A b)
    (posSemidef_sapRekW A ε hA hε) hle hsub k
  simp_rw [← sapRekIter_def, bNormSq_sapRekIter_sub_opt_eq_norm_sq,
    bNormSq_sapRekMetric_sub_opt_eq_norm_sq] at hbound
  exact hbound

/-- **General unnormalized surrogate mean-square convergence of
$\mathrm{SAP\text{-}REK}(\epsilon)$**: for any nonzero `A : Matrix (Fin m) (Fin n) ℝ`, `b`,
`0 < ε`, arbitrary `z₀ : Fin m → ℝ`, and `x₀ ∈ Set.range Aᵀ.mulVec`, the expected squared error
`‖z^k - orthResidual A b‖² + ε ‖x^k - leastSquaresSol A b‖²` contracts at rate
`(1 - minPosEigenvalue (sapRekWPrime A ε)) ^ k`. -/
theorem expected_error_sapRekIter_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (b : Fin m → ℝ) {ε : ℝ}
    (hε : 0 < ε) (z₀ : Fin m → ℝ) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Set.range Aᵀ.mulVec)
    {ij : ℕ → Ω → Fin m × Fin n} (hmeas : ∀ k, Measurable (ij k)) (hind : iIndepFun ij P)
    (hlaw : ∀ k, P.map (ij k) = (sapRekPairPMF A ε hA hε).toMeasure) (k : ℕ) :
    ∫ ω, (‖WithLp.toLp 2
          (sapRekIter A b ε ij (Sum.elim z₀ x₀) k ω ∘ Sum.inl - orthResidual A b)‖ ^ 2 +
        ε * ‖WithLp.toLp 2
          (sapRekIter A b ε ij (Sum.elim z₀ x₀) k ω ∘ Sum.inr - leastSquaresSol A b)‖ ^ 2) ∂P ≤
      (1 - minPosEigenvalue (sapRekWPrime A ε)) ^ k *
        (‖WithLp.toLp 2 (z₀ - orthResidual A b)‖ ^ 2 +
          ε * ‖WithLp.toLp 2 (x₀ - leastSquaresSol A b)‖ ^ 2) := by
  obtain ⟨hS_meas, hS_indep, hS_id⟩ := conv_sketch_iid hA hε hmeas hind hlaw
  have hle := posSemidef_integral_sapNormalizedProj_sub_sapRekWPrime hA hε (hmeas 0).aemeasurable
    (hlaw 0)
  have hsub : ∀ (t : ℕ) (ω : Ω) (w : Fin m ⊕ Fin n → ℝ), sapRekWPrime A ε *ᵥ w = 0 →
      w ⬝ᵥ ((CFC.sqrt (sapRekMetric m n ε)) *ᵥ
        (sapIter (rekEmbedMatrix A) (rekEmbedRhs b) (sapRekMetric m n ε)
          (fun j ω' ↦ sapRekSketch n m (ij j ω').1 (ij j ω').2)
          (Sum.elim z₀ x₀) t ω - rekEmbedOpt A b)) = 0 := fun t ω w hw ↦ by
    rw [← sapRekIter_def]
    exact sapRekIter_sqrt_sub_opt_orthog_ker_sapRekWPrime hA b hε ij z₀ hx₀ t ω w hw
  have hbound := expected_bNormSq_sapIter_sub_le_of_minorant P (posDef_sapRekMetric hε) hS_meas
    hS_indep hS_id (Sum.elim z₀ x₀) (rekEmbedMatrix_mulVec_opt A b)
    (posSemidef_sapRekWPrime A hε.le) hle hsub k
  simp_rw [← sapRekIter_def, bNormSq_sapRekIter_sub_opt_eq_norm_sq,
    bNormSq_sapRekMetric_sub_opt_eq_norm_sq] at hbound
  exact hbound

/-- **Explicit singular-value rate convergence of $\mathrm{SAP\text{-}REK}(\epsilon)$**: for any
unit-Frobenius matrix `frobNormSq A = 1` of arbitrary dimensions `(m, n)`, `0 < ε`, arbitrary `z₀`,
and `x₀ ∈ Set.range Aᵀ.mulVec`, the expected error contracts unconditionally at rate
`(1 - sapRekRateFormula m ε A.minPosSingularValue) ^ k`. -/
theorem expected_error_sapRekIter_rateFormula_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Matrix (Fin m) (Fin n) ℝ} {hA : A ≠ 0} (hfrob : frobNormSq A = 1)
    (b : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) (z₀ : Fin m → ℝ) {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ Set.range Aᵀ.mulVec) {ij : ℕ → Ω → Fin m × Fin n}
    (hmeas : ∀ k, Measurable (ij k)) (hind : iIndepFun ij P)
    (hlaw : ∀ k, P.map (ij k) = (sapRekPairPMF A ε hA hε).toMeasure) (k : ℕ) :
    ∫ ω, (‖WithLp.toLp 2
          (sapRekIter A b ε ij (Sum.elim z₀ x₀) k ω ∘ Sum.inl - orthResidual A b)‖ ^ 2 +
        ε * ‖WithLp.toLp 2
          (sapRekIter A b ε ij (Sum.elim z₀ x₀) k ω ∘ Sum.inr - leastSquaresSol A b)‖ ^ 2) ∂P ≤
      (1 - sapRekRateFormula m ε A.minPosSingularValue) ^ k *
        (‖WithLp.toLp 2 (z₀ - orthResidual A b)‖ ^ 2 +
          ε * ‖WithLp.toLp 2 (x₀ - leastSquaresSol A b)‖ ^ 2) := by
  refine (expected_error_sapRekIter_le hA b hε z₀ hx₀ hmeas hind hlaw k).trans ?_
  have hrho_nn : 0 ≤ 1 - minPosEigenvalue (sapRekWPrime A ε) :=
    sub_nonneg.mpr (minPosEigenvalue_sapRekWPrime_le_one hA hε)
  have hrho_le : 1 - minPosEigenvalue (sapRekWPrime A ε) ≤
      1 - sapRekRateFormula m ε A.minPosSingularValue :=
    sub_le_sub_left (sapRekRateFormula_le_minPosEigenvalue_sapRekWPrime hfrob hε) 1
  have hinit_nn : 0 ≤ ‖WithLp.toLp 2 (z₀ - orthResidual A b)‖ ^ 2 +
      ε * ‖WithLp.toLp 2 (x₀ - leastSquaresSol A b)‖ ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrho_nn hrho_le k) hinit_nn

/-- **Main $\mathrm{SAP\text{-}REK}(\epsilon)$ mean-square convergence theorem at initialization
`z₀ = b`**: for any unit-Frobenius matrix `frobNormSq A = 1`, right-hand side `b`, `0 < ε`, and
`x₀ ∈ Set.range Aᵀ.mulVec`, both the spectral rate `1 - minPosEigenvalue (sapRekWPrime A ε)` and
the closed-form singular-value rate `1 - sapRekRateFormula m ε A.minPosSingularValue` upper-bound
the expected error at every step `k`, with strict contraction `0 ≤ 1 - rate < 1` and exact equality
between the two rates whenever `A.rank < m` or `n < m`. -/
theorem expected_error_sapRekIter_init_b_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Matrix (Fin m) (Fin n) ℝ} {hA : A ≠ 0} (hfrob : frobNormSq A = 1)
    (b : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Set.range Aᵀ.mulVec)
    {ij : ℕ → Ω → Fin m × Fin n} (hmeas : ∀ k, Measurable (ij k)) (hind : iIndepFun ij P)
    (hlaw : ∀ k, P.map (ij k) = (sapRekPairPMF A ε hA hε).toMeasure) (k : ℕ) :
    (∫ ω, (‖WithLp.toLp 2
          (sapRekIter A b ε ij (Sum.elim b x₀) k ω ∘ Sum.inl - orthResidual A b)‖ ^ 2 +
        ε * ‖WithLp.toLp 2
          (sapRekIter A b ε ij (Sum.elim b x₀) k ω ∘ Sum.inr - leastSquaresSol A b)‖ ^ 2) ∂P ≤
      (1 - minPosEigenvalue (sapRekWPrime A ε)) ^ k *
        (‖WithLp.toLp 2 (b - orthResidual A b)‖ ^ 2 +
          ε * ‖WithLp.toLp 2 (x₀ - leastSquaresSol A b)‖ ^ 2)) ∧
    (∫ ω, (‖WithLp.toLp 2
          (sapRekIter A b ε ij (Sum.elim b x₀) k ω ∘ Sum.inl - orthResidual A b)‖ ^ 2 +
        ε * ‖WithLp.toLp 2
          (sapRekIter A b ε ij (Sum.elim b x₀) k ω ∘ Sum.inr - leastSquaresSol A b)‖ ^ 2) ∂P ≤
      (1 - sapRekRateFormula m ε A.minPosSingularValue) ^ k *
        (‖WithLp.toLp 2 (b - orthResidual A b)‖ ^ 2 +
          ε * ‖WithLp.toLp 2 (x₀ - leastSquaresSol A b)‖ ^ 2)) ∧
    (A.rank < m ∨ n < m →
      minPosEigenvalue (sapRekWPrime A ε) = sapRekRateFormula m ε A.minPosSingularValue) ∧
    (0 ≤ 1 - sapRekRateFormula m ε A.minPosSingularValue ∧
      1 - sapRekRateFormula m ε A.minPosSingularValue < 1) := by
  refine ⟨expected_error_sapRekIter_le hA b hε b hx₀ hmeas hind hlaw k,
    expected_error_sapRekIter_rateFormula_le hfrob b hε b hx₀ hmeas hind hlaw k, ?_,
    ⟨sub_nonneg.mpr (sapRekRateFormula_le_one hfrob hε),
      sub_lt_self 1 (sapRekRateFormula_pos hfrob hε)⟩⟩
  rintro (hrank | hnm)
  · exact minPosEigenvalue_sapRekWPrime_of_rank_lt hfrob hrank hε
  · exact minPosEigenvalue_sapRekWPrime_of_lt hfrob hnm hε

end ConvergenceTheorems

/-! ### 3. Concrete $3 \times 2$ Benchmark Infrastructure, Discrepancy Witness & Non-Vacuity -/

section ConcreteBenchmarks

private lemma conv_iid_infinitePi {α : Type*} [MeasurableSpace α] (D : PMF α) :
    IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ D.toMeasure) ∧
      (∀ k : ℕ, Measurable (fun ω : ℕ → α ↦ ω k)) ∧
      iIndepFun (fun (k : ℕ) (ω : ℕ → α) ↦ ω k)
        (Measure.infinitePi fun _ : ℕ ↦ D.toMeasure) ∧
      (∀ k : ℕ, (Measure.infinitePi fun _ : ℕ ↦ D.toMeasure).map (fun ω : ℕ → α ↦ ω k) =
        D.toMeasure) :=
  ⟨inferInstance, fun k ↦ measurable_pi_apply k,
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ D.toMeasure) (X := fun _ a ↦ a) (fun _ ↦ measurable_id),
    fun k ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ D.toMeasure) k⟩

private noncomputable def benchmarkMat : Matrix (Fin 3) (Fin 2) ℝ :=
  (1 / Real.sqrt 3) • Matrix.of ![![(1 : ℝ), 0], ![1, 0], ![0, 1]]

private lemma frobNormSq_benchmarkMat : frobNormSq benchmarkMat = 1 := by
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [frobNormSq_def, Fin.sum_univ_three]
  simp only [Fin.sum_univ_two, benchmarkMat, Matrix.smul_apply, Matrix.of_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
    smul_eq_mul, mul_one, mul_zero, zero_pow (by norm_num : 2 ≠ 0), div_pow, one_pow, hsq3]
  norm_num

private lemma benchmarkMat_ne_zero : benchmarkMat ≠ 0 :=
  frobNormSq_pos_iff.mp (by rw [frobNormSq_benchmarkMat]; norm_num)

private lemma rowVec_benchmarkMat_ne_zero (i : Fin 3) : rowVec benchmarkMat i ≠ 0 := by
  have hrt3 : (1 : ℝ) / Real.sqrt 3 ≠ 0 := by positivity
  fin_cases i
  · intro h; exact hrt3 (by simpa [benchmarkMat, rowVec_def] using congrFun h 0)
  · intro h; exact hrt3 (by simpa [benchmarkMat, rowVec_def] using congrFun h 0)
  · intro h; exact hrt3 (by simpa [benchmarkMat, rowVec_def] using congrFun h 1)

private lemma colVec_benchmarkMat_ne_zero (j : Fin 2) : colVec benchmarkMat j ≠ 0 := by
  have hrt3 : (1 : ℝ) / Real.sqrt 3 ≠ 0 := by positivity
  fin_cases j
  · intro h; exact hrt3 (by simpa [benchmarkMat, colVec_def] using congrFun h 0)
  · intro h; exact hrt3 (by simpa [benchmarkMat, colVec_def] using congrFun h 2)

private lemma injective_mulVec_benchmarkMat : Function.Injective benchmarkMat.mulVec := by
  intro u v huv
  ext j
  fin_cases j
  · simpa [benchmarkMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun huv 0
  · simpa [benchmarkMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun huv 2

private noncomputable def benchmarkThinSVD : Matrix.CompactSVD 3 2 (min 3 2) :=
  ⟨(Matrix.of ![![1 / Real.sqrt 2, 0], ![1 / Real.sqrt 2, 0], ![0, 1]] : Matrix (Fin 3) (Fin 2) ℝ),
   (![Real.sqrt (2 / 3), 1 / Real.sqrt 3] : Fin 2 → ℝ),
   (1 : Matrix (Fin 2) (Fin 2) ℝ)⟩

private lemma isOrderedThinSVD_benchmarkMat : benchmarkThinSVD.IsOrderedThinSVD benchmarkMat := by
  have hsq2_inv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hprod : (Real.sqrt 2)⁻¹ * (Real.sqrt 2 / Real.sqrt 3) = (Real.sqrt 3)⁻¹ := by
    field_simp [hrt2_ne, hrt3_ne]
  have hsum2 : ∀ f : Fin (min 3 2) → ℝ,
      (∑ x : Fin (min 3 2), f x) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := Fin.sum_univ_two
  rw [Matrix.CompactSVD.isOrderedThinSVD_iff, Matrix.CompactSVD.isCompactSVD_iff]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [benchmarkThinSVD, Matrix.mul_apply, Fin.sum_univ_three]
    linarith [hsq2_inv]
  · change (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1
    simp
  · intro i
    fin_cases i <;> dsimp [benchmarkThinSVD] <;> positivity
  · ext i j
    rw [Matrix.CompactSVD.eval_apply, hsum2]
    fin_cases i <;> fin_cases j <;> simp [benchmarkMat, benchmarkThinSVD, hprod]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · simp only [benchmarkThinSVD, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show (1 : ℝ) / Real.sqrt 3 = Real.sqrt (1 / 3) by
        rw [Real.sqrt_div zero_le_one 3, Real.sqrt_one]]
      exact Real.sqrt_le_sqrt (by norm_num)
    · exfalso; exact absurd hij (by decide)
    · exact le_rfl

private lemma rank_benchmarkMat : benchmarkMat.rank = 2 := by
  have hD := isOrderedThinSVD_benchmarkMat
  rw [← hD.card_pos_eq_rank]
  have hpos : ∀ i : Fin (min 3 2), 0 < benchmarkThinSVD.s i := fun i ↦ by
    fin_cases i <;> simp [benchmarkThinSVD]
  rw [Finset.filter_true_of_mem fun i _ ↦ hpos i, Finset.card_univ, Fintype.card_fin]
  decide

private lemma pinv_benchmarkMat :
    benchmarkMat.pinv =
      Real.sqrt 3 • Matrix.of ![![(1 / 2 : ℝ), 1 / 2, 0], ![0, 0, 1]] := by
  let G : Matrix (Fin 2) (Fin 3) ℝ :=
    Real.sqrt 3 • Matrix.of ![![(1 / 2 : ℝ), 1 / 2, 0], ![0, 0, 1]]
  have hrt3 : Real.sqrt 3 ≠ 0 := by positivity
  have hGA : G * benchmarkMat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, benchmarkMat, Matrix.mul_apply, Fin.sum_univ_three, hrt3]
    field_simp [hrt3]
    ring
  have hAG : benchmarkMat * G =
      Matrix.of ![![(1 / 2 : ℝ), 1 / 2, 0], ![1 / 2, 1 / 2, 0], ![0, 0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, benchmarkMat, Matrix.mul_apply, Fin.sum_univ_two, hrt3]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · change benchmarkMat * G * benchmarkMat = benchmarkMat
    rw [Matrix.mul_assoc, hGA, Matrix.mul_one]
  · change G * benchmarkMat * G = G
    rw [hGA, Matrix.one_mul]
  · change (benchmarkMat * G).IsHermitian
    rw [hAG]
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp
  · change (G * benchmarkMat).IsHermitian
    rw [hGA]
    exact Matrix.isHermitian_one

/-- **Counterexample to the unprojected column-space right-hand side**: on the normalized tall
full-column-rank matrix `A = (1 / √3) • Matrix.of ![![1, 0], ![1, 0], ![0, 1]]`, consistent nonzero
right-hand side `b = ![1, 1, 0]`, `z₀ = b`, `x₀ = leastSquaresSol A b`, and `ε = 1`, every standing
and local hypothesis holds (`frobNormSq A = 1`, `A.rank = 2`, all rows and columns nonzero,
`z₀ = b`, `x₀ ∈ Set.range Aᵀ.mulVec`, and i.i.d. `sapRekPairPMF` sampling), while replacing
`orthResidual A b` by the column-space projection `A *ᵥ leastSquaresSol A b` makes the right-hand
side `0` at both `k = 0` and `k = 1`, whereas the expected left-hand error equals `2` at `k = 0`
and is strictly positive (`≥ 2 / 9 > 0`) at `k = 1`. -/
theorem counterexample_sapRek_rhs_missing_perp :
    let A : Matrix (Fin 3) (Fin 2) ℝ :=
      (1 / Real.sqrt 3) • Matrix.of ![![(1 : ℝ), 0], ![1, 0], ![0, 1]]
    let b : Fin 3 → ℝ := ![1, 1, 0]
    let z₀ : Fin 3 → ℝ := b
    let x₀ : Fin 2 → ℝ := leastSquaresSol A b
    let ij : ℕ → (ℕ → Fin 3 × Fin 2) → Fin 3 × Fin 2 := fun k ω ↦ ω k
    ∃ hA : A ≠ 0,
      frobNormSq A = 1 ∧ A.rank = 2 ∧
      (∀ i : Fin 3, rowVec A i ≠ 0) ∧ (∀ j : Fin 2, colVec A j ≠ 0) ∧
      z₀ = b ∧ x₀ ∈ Set.range Aᵀ.mulVec ∧
      orthResidual A b = 0 ∧ A *ᵥ leastSquaresSol A b = b ∧ (A * A.pinv) *ᵥ b = b ∧
      (let P := Measure.infinitePi fun _ : ℕ ↦ (sapRekPairPMF A 1 hA (by norm_num)).toMeasure
       IsProbabilityMeasure P ∧ (∀ k, Measurable (ij k)) ∧ iIndepFun ij P ∧
       (∀ k, P.map (ij k) = (sapRekPairPMF A 1 hA (by norm_num)).toMeasure) ∧
       (∀ k : ℕ,
         (1 - minPosEigenvalue (sapRekWPrime A 1)) ^ k *
           (‖WithLp.toLp 2 (z₀ - A *ᵥ leastSquaresSol A b)‖ ^ 2 +
             1 * ‖WithLp.toLp 2 (x₀ - leastSquaresSol A b)‖ ^ 2) = 0) ∧
       ∫ ω, (‖WithLp.toLp 2
             (sapRekIter A b 1 ij (Sum.elim z₀ x₀) 0 ω ∘ Sum.inl - orthResidual A b)‖ ^ 2 +
           1 * ‖WithLp.toLp 2
             (sapRekIter A b 1 ij (Sum.elim z₀ x₀) 0 ω ∘ Sum.inr - leastSquaresSol A b)‖ ^ 2) ∂P =
         2 ∧
       0 < ∫ ω, (‖WithLp.toLp 2
             (sapRekIter A b 1 ij (Sum.elim z₀ x₀) 1 ω ∘ Sum.inl - orthResidual A b)‖ ^ 2 +
           1 * ‖WithLp.toLp 2
             (sapRekIter A b 1 ij (Sum.elim z₀ x₀) 1 ω ∘ Sum.inr - leastSquaresSol A b)‖ ^ 2) ∂P ∧
       (∀ k ∈ ({0, 1} : Set ℕ),
         ¬ (∫ ω, (‖WithLp.toLp 2
                 (sapRekIter A b 1 ij (Sum.elim z₀ x₀) k ω ∘ Sum.inl - orthResidual A b)‖ ^ 2 +
               1 * ‖WithLp.toLp 2
                 (sapRekIter A b 1 ij (Sum.elim z₀ x₀) k ω ∘ Sum.inr -
                   leastSquaresSol A b)‖ ^ 2) ∂P ≤
             (1 - minPosEigenvalue (sapRekWPrime A 1)) ^ k *
               (‖WithLp.toLp 2 (z₀ - A *ᵥ leastSquaresSol A b)‖ ^ 2 +
                 1 * ‖WithLp.toLp 2 (x₀ - leastSquaresSol A b)‖ ^ 2)))) := by
  intro A b z₀ x₀ ij
  have hAeq : A = benchmarkMat := rfl
  have hA : A ≠ 0 := hAeq ▸ benchmarkMat_ne_zero
  have hrt3 : Real.sqrt 3 ≠ 0 := by positivity
  have hx₀_val : x₀ = ![Real.sqrt 3, 0] := by
    change leastSquaresSol benchmarkMat b = ![Real.sqrt 3, 0]
    rw [leastSquaresSol_def, pinv_benchmarkMat]
    ext j
    fin_cases j
    · simp only [b, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.zero_eta, Fin.isValue,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
      ring
    · simp [b, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hAx₀ : A *ᵥ leastSquaresSol A b = b := by
    change A *ᵥ x₀ = b
    rw [hx₀_val]
    ext i; fin_cases i <;> simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrt3]
  have horth : orthResidual A b = 0 := by rw [orthResidual_eq_sub, hAx₀, sub_self]
  have hproj : (A * A.pinv) *ᵥ b = b := by
    rw [← Matrix.mulVec_mulVec, ← leastSquaresSol_def, hAx₀]
  refine ⟨hA, hAeq ▸ frobNormSq_benchmarkMat, hAeq ▸ rank_benchmarkMat,
    fun i ↦ hAeq ▸ rowVec_benchmarkMat_ne_zero i,
    fun j ↦ hAeq ▸ colVec_benchmarkMat_ne_zero j,
    rfl, leastSquaresSol_mem_range_transpose A b, horth, hAx₀, hproj, ?_⟩
  dsimp only
  let D := sapRekPairPMF A 1 hA (by norm_num)
  set P := Measure.infinitePi fun _ : ℕ ↦ D.toMeasure
  obtain ⟨hP, hmeas, hind, hlaw⟩ := conv_iid_infinitePi D
  have hrhs0 : ∀ k : ℕ,
      (1 - minPosEigenvalue (sapRekWPrime A 1)) ^ k *
        (‖WithLp.toLp 2 (z₀ - A *ᵥ leastSquaresSol A b)‖ ^ 2 +
          1 * ‖WithLp.toLp 2 (x₀ - leastSquaresSol A b)‖ ^ 2) = 0 := fun k ↦ by
    simp [z₀, x₀, hAx₀]
  have hb_norm : ‖WithLp.toLp 2 b‖ ^ 2 = 2 := by
    rw [conv_norm_toLp_sq_eq_dotProduct]
    simp [b, dotProduct, Fin.sum_univ_three]
    norm_num
  have hlhs0 : ∫ ω, (‖WithLp.toLp 2
        (sapRekIter A b 1 ij (Sum.elim z₀ x₀) 0 ω ∘ Sum.inl - orthResidual A b)‖ ^ 2 +
      1 * ‖WithLp.toLp 2
        (sapRekIter A b 1 ij (Sum.elim z₀ x₀) 0 ω ∘ Sum.inr - leastSquaresSol A b)‖ ^ 2) ∂P =
      2 := by
    have hconst : ∀ ω : ℕ → Fin 3 × Fin 2,
        ‖WithLp.toLp 2
          (sapRekIter A b 1 ij (Sum.elim z₀ x₀) 0 ω ∘ Sum.inl - orthResidual A b)‖ ^ 2 +
        1 * ‖WithLp.toLp 2
          (sapRekIter A b 1 ij (Sum.elim z₀ x₀) 0 ω ∘ Sum.inr - leastSquaresSol A b)‖ ^ 2 = 2 :=
      fun ω ↦ by
        have hc1 : Sum.elim z₀ x₀ ∘ Sum.inl = b := rfl
        have hc2 : Sum.elim z₀ x₀ ∘ Sum.inr = x₀ := rfl
        rw [sapRekIter_zero, hc1, hc2, horth, sub_zero, hb_norm]
        simp [x₀]
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
  have hlhs1 : 0 < ∫ ω, (‖WithLp.toLp 2
        (sapRekIter A b 1 ij (Sum.elim z₀ x₀) 1 ω ∘ Sum.inl - orthResidual A b)‖ ^ 2 +
      1 * ‖WithLp.toLp 2
        (sapRekIter A b 1 ij (Sum.elim z₀ x₀) 1 ω ∘ Sum.inr - leastSquaresSol A b)‖ ^ 2) ∂P := by
    let err : Fin 3 × Fin 2 → ℝ := fun p ↦
      ‖WithLp.toLp 2 (sapRekStep A b 1 p.1 p.2 (Sum.elim z₀ x₀) ∘ Sum.inl - orthResidual A b)‖ ^ 2 +
        1 * ‖WithLp.toLp 2
          (sapRekStep A b 1 p.1 p.2 (Sum.elim z₀ x₀) ∘ Sum.inr - leastSquaresSol A b)‖ ^ 2
    have hstep1 : (fun ω : ℕ → Fin 3 × Fin 2 ↦
        ‖WithLp.toLp 2
          (sapRekIter A b 1 ij (Sum.elim z₀ x₀) 1 ω ∘ Sum.inl - orthResidual A b)‖ ^ 2 +
        1 * ‖WithLp.toLp 2
          (sapRekIter A b 1 ij (Sum.elim z₀ x₀) 1 ω ∘ Sum.inr - leastSquaresSol A b)‖ ^ 2) =
        fun ω ↦ err (ij 0 ω) := by
      ext ω
      simp [err, sapRekIter_succ]
    rw [hstep1,
      ← MeasureTheory.integral_map (hmeas 0).aemeasurable
        (Measurable.of_discrete (f := err)).aestronglyMeasurable,
      hlaw 0, conv_integral_pmf_real]
    have hfix : sapRekStep A b 1 2 1 (Sum.elim z₀ x₀) = Sum.elim z₀ x₀ := by
      rw [sapRekStep_def]
      refine sapStep_of_sketched_mulVec_eq (sapRekMetric 3 2 1) ?_
      rw [← Matrix.mulVec_mulVec, rekEmbedMatrix_mulVec, hAx₀, sapRekSketch_def, rekEmbedRhs_def,
        Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
      have hc1 : Sum.elim (Aᵀ *ᵥ z₀) (z₀ + b) ∘ Sum.inl = Aᵀ *ᵥ z₀ := rfl
      have hc2 : Sum.elim (Aᵀ *ᵥ z₀) (z₀ + b) ∘ Sum.inr = z₀ + b := rfl
      have hr1 : Sum.elim (0 : Fin 2 → ℝ) b ∘ Sum.inl = 0 := rfl
      have hr2 : Sum.elim (0 : Fin 2 → ℝ) b ∘ Sum.inr = b := rfl
      rw [hc1, hc2, hr1, hr2]
      ext (c | c)
      · simp [Matrix.zero_mulVec, add_zero, A, b, z₀]
      · simp [Matrix.zero_mulVec, zero_add, transpose_rkSketchMatrix_mulVec, b, z₀]
    have herr21 : err (2, 1) = 2 := by
      dsimp only [err]
      rw [hfix, horth, sub_zero]
      have hc1 : Sum.elim z₀ x₀ ∘ Sum.inl = b := rfl
      have hc2 : Sum.elim z₀ x₀ ∘ Sum.inr = x₀ := rfl
      rw [hc1, hc2, hb_norm]
      simp [x₀]
    have hp21_pos : 0 < (D (2, 1)).toReal := by
      have hcol1_pos : 0 < colVec A 1 ⬝ᵥ colVec A 1 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
          (Ne.symm (Matrix.dotProduct_self_ne_zero_iff.mpr (hAeq ▸ colVec_benchmarkMat_ne_zero 1)))
      have hrow2_nn : 0 ≤ rowVec A 2 ⬝ᵥ rowVec A 2 :=
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have hfrob1 : frobNormSq A = 1 := hAeq ▸ frobNormSq_benchmarkMat
      rw [sapRekPairPMF_toReal, sapRekRowPMF_toReal, rekColPMF_toReal, hfrob1]
      positivity
    have hsingle := Finset.single_le_sum (f := fun p : Fin 3 × Fin 2 ↦ (D p).toReal * err p)
      (fun p _ ↦ mul_nonneg ENNReal.toReal_nonneg (by dsimp [err]; positivity))
      (Finset.mem_univ ((2 : Fin 3), (1 : Fin 2)))
    exact (mul_pos hp21_pos (herr21 ▸ zero_lt_two)).trans_le hsingle
  refine ⟨hP, hmeas, hind, hlaw, hrhs0, hlhs0, hlhs1, ?_⟩
  intro k hk
  rcases Set.mem_insert_iff.mp hk with rfl | hk1
  · rw [hlhs0, hrhs0 0]; norm_num
  · rw [Set.mem_singleton_iff.mp hk1, hrhs0 1]; linarith

/-- **Joint intended-domain non-vacuity benchmark on a tall inconsistent $3 \times 2$ system**:
for `A = (1 / √3) • Matrix.of ![![1, 0], ![1, 0], ![0, 1]]`, genuinely inconsistent right-hand
side `b = ![1, -1, 1]`, initial iterates `z₀ = b`, `x₀ = 0`, regularization `ε = 1 / 2`, and
canonical i.i.d. sampling `(Ω, P)` from `sapRekPairPMF A (1 / 2)`, all hypotheses and conclusions
of the convergence, spectral-rate, non-realizability, and zero-regularization limit theorems hold
simultaneously with nonzero orthogonal residual `orthResidual A b = ![1, -1, 0]` and nonzero
least-squares solution `leastSquaresSol A b = ![0, √3]`. -/
theorem tall_inconsistent_sapRek_benchmark :
    let A : Matrix (Fin 3) (Fin 2) ℝ :=
      (1 / Real.sqrt 3) • Matrix.of ![![(1 : ℝ), 0], ![1, 0], ![0, 1]]
    let b : Fin 3 → ℝ := ![1, -1, 1]
    let z₀ : Fin 3 → ℝ := b
    let x₀ : Fin 2 → ℝ := 0
    let ij : ℕ → (ℕ → Fin 3 × Fin 2) → Fin 3 × Fin 2 := fun k ω ↦ ω k
    ∃ hA : A ≠ 0,
      frobNormSq A = 1 ∧ A.rank = 2 ∧ A.rank < 3 ∧ Function.Injective A.mulVec ∧
      (∀ i : Fin 3, rowVec A i ≠ 0) ∧ (∀ j : Fin 2, colVec A j ≠ 0) ∧
      (¬ ∃ x : Fin 2 → ℝ, A *ᵥ x = b) ∧
      orthResidual A b = ![1, -1, 0] ∧ orthResidual A b ≠ 0 ∧
      leastSquaresSol A b = ![0, Real.sqrt 3] ∧ leastSquaresSol A b ≠ 0 ∧
      x₀ ∈ Set.range Aᵀ.mulVec ∧
      minPosEigenvalue (sapRekWPrime A (1 / 2)) =
        sapRekRateFormula 3 (1 / 2) A.minPosSingularValue ∧
      0 < sapRekRateFormula 3 (1 / 2) A.minPosSingularValue ∧
      1 - sapRekRateFormula 3 (1 / 2) A.minPosSingularValue < 1 ∧
      (let P := Measure.infinitePi fun _ : ℕ ↦ (sapRekPairPMF A (1 / 2) hA (by norm_num)).toMeasure
       IsProbabilityMeasure P ∧ (∀ k, Measurable (ij k)) ∧ iIndepFun ij P ∧
       (∀ k, P.map (ij k) = (sapRekPairPMF A (1 / 2) hA (by norm_num)).toMeasure) ∧
       (∀ k : ℕ,
         ∫ ω, (‖WithLp.toLp 2
               (sapRekIter A b (1 / 2) ij (Sum.elim z₀ x₀) k ω ∘ Sum.inl -
                 orthResidual A b)‖ ^ 2 +
             (1 / 2) * ‖WithLp.toLp 2
               (sapRekIter A b (1 / 2) ij (Sum.elim z₀ x₀) k ω ∘ Sum.inr -
                 leastSquaresSol A b)‖ ^ 2) ∂P ≤
           (1 - sapRekRateFormula 3 (1 / 2) A.minPosSingularValue) ^ k *
             (‖WithLp.toLp 2 (z₀ - orthResidual A b)‖ ^ 2 +
               (1 / 2) * ‖WithLp.toLp 2 (x₀ - leastSquaresSol A b)‖ ^ 2))) ∧
      (¬ ∃ (q : Type) (_ : Fintype q) (B₁ : Matrix (Fin 3) (Fin 3) ℝ)
          (B₂ : Matrix (Fin 2) (Fin 2) ℝ) (S : Matrix (Fin 2 ⊕ Fin 3) q ℝ),
          B₁.PosDef ∧ B₂.PosDef ∧
          ∀ y : Fin 3 ⊕ Fin 2 → ℝ, rekBlockStep A b 0 0 y =
            sapStep (rekEmbedMatrix A) (rekEmbedRhs b) (Matrix.fromBlocks B₁ 0 0 B₂) S y) ∧
      (∀ (i : Fin 3) (j : Fin 2) (y : Fin 3 ⊕ Fin 2 → ℝ),
        Tendsto (fun ε ↦ sapRekStep A b ε i j y)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (rekBlockStep A b i j y))) := by
  intro A b z₀ x₀ ij
  have hAeq : A = benchmarkMat := rfl
  have hA : A ≠ 0 := hAeq ▸ benchmarkMat_ne_zero
  have hfrob : frobNormSq A = 1 := hAeq ▸ frobNormSq_benchmarkMat
  have hrank : A.rank = 2 := hAeq ▸ rank_benchmarkMat
  have hrow : ∀ i : Fin 3, rowVec A i ≠ 0 := fun i ↦ hAeq ▸ rowVec_benchmarkMat_ne_zero i
  have hcol : ∀ j : Fin 2, colVec A j ≠ 0 := fun j ↦ hAeq ▸ colVec_benchmarkMat_ne_zero j
  have hrt3 : Real.sqrt 3 ≠ 0 := by positivity
  have hincons : ¬ ∃ x : Fin 2 → ℝ, A *ᵥ x = b := by
    rintro ⟨x, hx⟩
    have h0 : (A *ᵥ x) 0 = b 0 := congrFun hx 0
    have h1 : (A *ᵥ x) 1 = b 1 := congrFun hx 1
    simp only [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, mul_one, mul_zero] at h0 h1
    linarith
  have hls : leastSquaresSol A b = ![0, Real.sqrt 3] := by
    change leastSquaresSol benchmarkMat b = ![0, Real.sqrt 3]
    rw [leastSquaresSol_def, pinv_benchmarkMat]
    ext j; fin_cases j <;> simp [b, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hls_ne : leastSquaresSol A b ≠ 0 := fun h0 ↦ hrt3 (by simpa [hls] using congrFun h0 1)
  have horth : orthResidual A b = ![1, -1, 0] := by
    rw [orthResidual_eq_sub, hls]
    ext i; fin_cases i <;> simp [A, b, hrt3]
  have horth_ne : orthResidual A b ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0; simp [horth] at this
  have hx₀_mem : x₀ ∈ Set.range Aᵀ.mulVec := ⟨0, by simp [x₀]⟩
  have hrate_eq : minPosEigenvalue (sapRekWPrime A (1 / 2)) =
      sapRekRateFormula 3 (1 / 2) A.minPosSingularValue :=
    minPosEigenvalue_sapRekWPrime_of_rank_lt hfrob (by omega) (by norm_num)
  have hrate_pos : 0 < sapRekRateFormula 3 (1 / 2) A.minPosSingularValue :=
    sapRekRateFormula_pos hfrob (by norm_num)
  have hnot_sap := rekBlockStep_not_sapStep_fromBlocks_of_ne.{0} b (hrow 0)
    (by decide : (1 : Fin 3) ≠ 0) (show A 1 0 ≠ 0 by simp [A, hrt3])
  refine ⟨hA, hfrob, hrank, by omega, hAeq ▸ injective_mulVec_benchmarkMat, hrow, hcol,
    hincons, horth, horth_ne, hls, hls_ne, hx₀_mem, hrate_eq, hrate_pos,
    sub_lt_self 1 hrate_pos, ?_, hnot_sap,
    fun i j y ↦ tendsto_sapRekStep_nhdsWithin_zero b (hrow i) (hcol j) y⟩
  dsimp only
  let D := sapRekPairPMF A (1 / 2) hA (by norm_num)
  obtain ⟨hP, hmeas, hind, hlaw⟩ := conv_iid_infinitePi D
  exact ⟨hP, hmeas, hind, hlaw, fun k ↦
    (expected_error_sapRekIter_init_b_le hfrob b (by norm_num) hx₀_mem hmeas hind hlaw k).2.1⟩

end ConcreteBenchmarks

end Papers.arxiv_2110_05605
