module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wiebke Bartolomaeus, Youness Boutaib,
   Sandra Nestler, Holger Rauhut, "Path classification by stochastic linear recurrent neural
   networks", arXiv:2108.03090 (v2), https://arxiv.org/abs/2108.03090, DOI:
   https://doi.org/10.1186/s13662-022-03686-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03090.Generalization
public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

/-!
# Margin Interpretation via Whitened Coordinates

Formalization of whitened-coordinate distance change-of-variables `margin_change_of_variables`
using canonical `CFC.sqrt`, `Matrix.PosDef.invSqrt`, and `ShallowNetwork.hyperplaneDistance`,
together with margin-based empirical risk bounds (`margin_empiricalRisk_bound`,
`margin_empiricalRisk_bound_inf_sup`) from Section 4.1 of Bartolomaeus, Boutaib, Nestler, and
Rauhut, *Path classification by stochastic linear recurrent neural networks* (`arXiv:2108.03090v2`).

## Main declarations

* `Papers.arxiv_2108_03090.margin_change_of_variables`,
  `Papers.arxiv_2108_03090.margin_empiricalRisk_bound`,
  `Papers.arxiv_2108_03090.margin_empiricalRisk_bound_inf_sup` (Section 4.1).

## Source correspondence

* `arXiv:2108.03090`
  `Path-classification-by-stochastic-linear-recurrent-neural-networks.tex`
  (`arXiv:2108.03090v2`), Section 4.1.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix MatrixOrder RealInnerProductSpace BigOperators

namespace Papers.arxiv_2108_03090

/-! ### 1. Margin Interpretation via Whitened Coordinates (Section 4.1) -/

section Margins

private lemma isSymm_cfcSqrt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : (CFC.sqrt A).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq

private lemma cfcSqrt_mul_invSqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    CFC.sqrt A * hA.invSqrt = 1 :=
  hA.sqrt_mul_invSqrt

/-- Margin change-of-variables identity (Section 4.1): for `A` positive definite and `ω : ℝ^n`,
setting `α = (CFC.sqrt A) ω` gives `‖α‖ = √(ωᵀ A ω)` and
`((⟪ν, ω⟫ + b) / √(ωᵀ A ω)) = (⟪hA.invSqrt ν, α⟫ + b) / ‖α‖`. -/
theorem margin_change_of_variables {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (ω ν : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    let α : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (CFC.sqrt A *ᵥ ω.ofLp)
    ‖α‖ = Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) ∧
    (⟪ν, ω⟫ + b) / Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) =
      (⟪WithLp.toLp 2 (hA.invSqrt *ᵥ ν.ofLp), α⟫ + b) / ‖α‖ := by
  intro α
  have hsymm : (CFC.sqrt A).IsSymm := isSymm_cfcSqrt A
  have hnorm_sq : ‖α‖ ^ 2 = ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : (∑ i : Fin n, ‖α.ofLp i‖ ^ 2) = α.ofLp ⬝ᵥ α.ofLp := by
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [h1]
    calc (CFC.sqrt A *ᵥ ω.ofLp) ⬝ᵥ (CFC.sqrt A *ᵥ ω.ofLp)
        = (ω.ofLp ᵥ* (CFC.sqrt A)ᵀ) ⬝ᵥ (CFC.sqrt A *ᵥ ω.ofLp) := by
          rw [Matrix.vecMul_transpose]
      _ = ω.ofLp ⬝ᵥ (CFC.sqrt A *ᵥ (CFC.sqrt A *ᵥ ω.ofLp)) := by
          rw [← Matrix.dotProduct_mulVec, hsymm.eq]
      _ = ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp := by
          rw [Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  have hnorm : ‖α‖ = Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg α)]
  have hinner : ⟪WithLp.toLp 2 (hA.invSqrt *ᵥ ν.ofLp), α⟫ = ⟪ν, ω⟫ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    calc (CFC.sqrt A *ᵥ ω.ofLp) ⬝ᵥ (hA.invSqrt *ᵥ ν.ofLp)
        = (ω.ofLp ᵥ* (CFC.sqrt A)ᵀ) ⬝ᵥ (hA.invSqrt *ᵥ ν.ofLp) := by
          rw [Matrix.vecMul_transpose]
      _ = ω.ofLp ⬝ᵥ (CFC.sqrt A *ᵥ (hA.invSqrt *ᵥ ν.ofLp)) := by
          rw [← Matrix.dotProduct_mulVec, hsymm.eq]
      _ = ω.ofLp ⬝ᵥ ν.ofLp := by
          rw [Matrix.mulVec_mulVec, cfcSqrt_mul_invSqrt hA, Matrix.one_mulVec]
  exact ⟨hnorm, by rw [hinner, hnorm]⟩

/-- Margin upper bound on the empirical risk (Section 4.1): partitioning `Fin m` into the
correctly classified transformed means `I₀` (`|I₀| = m₀`, margin `≥ ρ₀`) and misclassified
transformed means `I₁` (`|I₁| = m - m₀`, margin `≤ ρ₁`),
$$\widehat{R}_{(X, V)}(H_{u, \omega, b}) \le
  \frac{m_0 \Phi(-\rho_0) + (m - m_0)\Phi(\rho_1)}{m}.$$ -/
theorem margin_empiricalRisk_bound {n r d m : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) (hA : (rnnCov W Sigma T).PosDef)
    {ω : EuclideanSpace ℝ (Fin n)} (hω : ω ≠ 0) (b : ℝ)
    (x : Fin m → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : Fin m → BinaryLabel)
    {ρ₀ ρ₁ : ℝ}
    (hρ₀ : ∀ i : Fin m,
      0 ≤ (v i).1 * (⟪WithLp.toLp 2 (hA.invSqrt *ᵥ (rnnMean W u T (x i)).ofLp),
        WithLp.toLp 2 (CFC.sqrt (rnnCov W Sigma T) *ᵥ ω.ofLp)⟫ + b) →
      ρ₀ ≤ ShallowNetwork.hyperplaneDistance
        (WithLp.toLp 2 (CFC.sqrt (rnnCov W Sigma T) *ᵥ ω.ofLp)) b
        (WithLp.toLp 2 (hA.invSqrt *ᵥ (rnnMean W u T (x i)).ofLp)))
    (hρ₁ : ∀ i : Fin m,
      ¬(0 ≤ (v i).1 * (⟪WithLp.toLp 2 (hA.invSqrt *ᵥ (rnnMean W u T (x i)).ofLp),
        WithLp.toLp 2 (CFC.sqrt (rnnCov W Sigma T) *ᵥ ω.ofLp)⟫ + b)) →
      ShallowNetwork.hyperplaneDistance
        (WithLp.toLp 2 (CFC.sqrt (rnnCov W Sigma T) *ᵥ ω.ofLp)) b
        (WithLp.toLp 2 (hA.invSqrt *ᵥ (rnnMean W u T (x i)).ofLp)) ≤ ρ₁) :
    let α : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (CFC.sqrt (rnnCov W Sigma T) *ᵥ ω.ofLp)
    let y : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦
      WithLp.toLp 2 (hA.invSqrt *ᵥ (rnnMean W u T (x i)).ofLp)
    let I₀ : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 ≤ (v i).1 * (⟪y i, α⟫ + b)
    empiricalRisk P x v (globalClassifier W u Sigma hB T hT ω b) ≤
      ((I₀.card : ℝ) * standardGaussianCDF (-ρ₀) +
        ((m - I₀.card : ℕ) : ℝ) * standardGaussianCDF ρ₁) / m := by
  intro α y I₀
  let A : Matrix (Fin n) (Fin n) ℝ := rnnCov W Sigma T
  have hker : A *ᵥ ω.ofLp ≠ 0 :=
    mt (ker_rnnCov_iff_quad_eq_zero W Sigma hT ω).mp
      (by simpa [A] using (hA.dotProduct_mulVec_pos fun h ↦ hω (WithLp.ofLp_injective 2 h)).ne')
  have hα_pos : 0 < ‖α‖ := by
    rw [(margin_change_of_variables A hA ω 0 b).1]
    exact Real.sqrt_pos.mpr
      (by simpa [A] using hA.dotProduct_mulVec_pos (fun h ↦ hω (WithLp.ofLp_injective 2 h)))
  rw [empiricalRisk_eq_sum]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let I₁ : Finset (Fin m) := Finset.univ.filter fun i ↦ ¬(0 ≤ (v i).1 * (⟪y i, α⟫ + b))
  have hdisj : Disjoint I₀ I₁ := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ h2 h1
  have hunion : I₀ ∪ I₁ = Finset.univ := Finset.filter_union_filter_not_eq _ _
  have hcard_eq : I₁.card = m - I₀.card := by
    have hsum : I₀.card + I₁.card = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    omega
  have hterm_le (i : Fin m) :
      stochasticLoss P (globalClassifier W u Sigma hB T hT ω b (x i)) (v i) =
        standardGaussianCDF (-(v i).1 * ((⟪y i, α⟫ + b) / ‖α‖)) := by
    rw [stochasticLoss_globalClassifier_eq W u Sigma hB hB_cont hT ω b (x i) (v i) hker]
    congr 2
    exact (margin_change_of_variables A hA ω (rnnMean W u T (x i)) b).2
  have hle_I₀ : ∀ i ∈ I₀,
      stochasticLoss P (globalClassifier W u Sigma hB T hT ω b (x i)) (v i) ≤
        standardGaussianCDF (-ρ₀) := by
    intro i hi
    have hcorr : 0 ≤ (v i).1 * (⟪y i, α⟫ + b) := (Finset.mem_filter.mp hi).2
    have hmarg : ρ₀ ≤ ShallowNetwork.hyperplaneDistance α b (y i) := hρ₀ i hcorr
    have hprod_eq : (v i).1 * (⟪y i, α⟫ + b) = |⟪α, y i⟫ + b| := by
      have hcomm : ⟪α, y i⟫ = ⟪y i, α⟫ := real_inner_comm _ _
      rw [hcomm]
      rcases (v i).2 with hv | hv
      · rw [hv, one_mul] at hcorr ⊢; exact (abs_of_nonneg hcorr).symm
      · rw [hv] at hcorr ⊢; rw [abs_of_nonpos (by linarith)]; ring
    rw [hterm_le i]
    exact strictMono_standardGaussianCDF.monotone (by
      have hdiv : (v i).1 * ((⟪y i, α⟫ + b) / ‖α‖) =
          ShallowNetwork.hyperplaneDistance α b (y i) := by
        rw [ShallowNetwork.hyperplaneDistance_def, ← hprod_eq]; ring
      linarith)
  have hle_I₁ : ∀ i ∈ I₁,
      stochasticLoss P (globalClassifier W u Sigma hB T hT ω b (x i)) (v i) ≤
        standardGaussianCDF ρ₁ := by
    intro i hi
    have hmis : ¬(0 ≤ (v i).1 * (⟪y i, α⟫ + b)) := (Finset.mem_filter.mp hi).2
    have hmarg : ShallowNetwork.hyperplaneDistance α b (y i) ≤ ρ₁ := hρ₁ i hmis
    have hprod_eq : (v i).1 * (⟪y i, α⟫ + b) = -|⟪α, y i⟫ + b| := by
      have hcomm : ⟪α, y i⟫ = ⟪y i, α⟫ := real_inner_comm _ _
      rw [hcomm]
      rcases (v i).2 with hv | hv
      · rw [hv, one_mul] at hmis ⊢; rw [abs_of_neg (lt_of_not_ge hmis)]; ring
      · rw [hv] at hmis ⊢; rw [abs_of_pos (by linarith)]; ring
    rw [hterm_le i]
    exact strictMono_standardGaussianCDF.monotone (by
      have hdiv : -(v i).1 * ((⟪y i, α⟫ + b) / ‖α‖) =
          ShallowNetwork.hyperplaneDistance α b (y i) := by
        rw [ShallowNetwork.hyperplaneDistance_def]
        calc -(v i).1 * ((⟪y i, α⟫ + b) / ‖α‖)
            = -((v i).1 * (⟪y i, α⟫ + b)) / ‖α‖ := by ring
          _ = -(-|⟪α, y i⟫ + b|) / ‖α‖ := by rw [hprod_eq]
          _ = |⟪α, y i⟫ + b| / ‖α‖ := by ring
      linarith)
  have hsum_le :
      (∑ i : Fin m, stochasticLoss P (globalClassifier W u Sigma hB T hT ω b (x i)) (v i)) ≤
        (I₀.card : ℝ) * standardGaussianCDF (-ρ₀) +
          ((m - I₀.card : ℕ) : ℝ) * standardGaussianCDF ρ₁ := by
    rw [← hunion, Finset.sum_union hdisj, ← hcard_eq]
    exact add_le_add
      ((Finset.sum_le_sum hle_I₀).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul, mul_sub]))
      ((Finset.sum_le_sum hle_I₁).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hm_pos.le)

/-- `Finset.inf'` / `Finset.sup'` instantiation of `margin_empiricalRisk_bound` (Section 4.1)
when both `I₀` (correctly classified means) and `I₁` (misclassified means) are nonempty. -/
theorem margin_empiricalRisk_bound_inf_sup {n r d m : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) (hA : (rnnCov W Sigma T).PosDef)
    {ω : EuclideanSpace ℝ (Fin n)} (hω : ω ≠ 0) (b : ℝ)
    (x : Fin m → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : Fin m → BinaryLabel)
    (hI₀ : (Finset.univ.filter fun i : Fin m ↦
      0 ≤ (v i).1 * (⟪WithLp.toLp 2 (hA.invSqrt *ᵥ (rnnMean W u T (x i)).ofLp),
        WithLp.toLp 2 (CFC.sqrt (rnnCov W Sigma T) *ᵥ ω.ofLp)⟫ + b)).Nonempty)
    (hI₁ : (Finset.univ.filter fun i : Fin m ↦
      ¬(0 ≤ (v i).1 * (⟪WithLp.toLp 2 (hA.invSqrt *ᵥ (rnnMean W u T (x i)).ofLp),
        WithLp.toLp 2 (CFC.sqrt (rnnCov W Sigma T) *ᵥ ω.ofLp)⟫ + b))).Nonempty) :
    let α : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (CFC.sqrt (rnnCov W Sigma T) *ᵥ ω.ofLp)
    let y : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦
      WithLp.toLp 2 (hA.invSqrt *ᵥ (rnnMean W u T (x i)).ofLp)
    let I₀ : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 ≤ (v i).1 * (⟪y i, α⟫ + b)
    let I₁ : Finset (Fin m) := Finset.univ.filter fun i ↦ ¬(0 ≤ (v i).1 * (⟪y i, α⟫ + b))
    let ρ₀ : ℝ := I₀.inf' hI₀ fun i ↦ ShallowNetwork.hyperplaneDistance α b (y i)
    let ρ₁ : ℝ := I₁.sup' hI₁ fun i ↦ ShallowNetwork.hyperplaneDistance α b (y i)
    empiricalRisk P x v (globalClassifier W u Sigma hB T hT ω b) ≤
      ((I₀.card : ℝ) * standardGaussianCDF (-ρ₀) +
        ((m - I₀.card : ℕ) : ℝ) * standardGaussianCDF ρ₁) / m := by
  intro α y I₀ I₁ ρ₀ ρ₁
  exact margin_empiricalRisk_bound W u Sigma hB hB_cont hT hA hω b x v
    (fun i hi ↦ Finset.inf'_le (fun j : Fin m ↦ ShallowNetwork.hyperplaneDistance α b (y j))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
    (fun i hi ↦ Finset.le_sup' (fun j : Fin m ↦ ShallowNetwork.hyperplaneDistance α b (y j))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))

end Margins

end Papers.arxiv_2108_03090

end
