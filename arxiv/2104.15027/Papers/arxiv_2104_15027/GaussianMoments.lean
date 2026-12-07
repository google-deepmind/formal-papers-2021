module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Miretti, Emil Björnson, David
   Gesbert, "Team MMSE Precoding with Applications to Cell-free Massive MIMO", arXiv:2104.15027
   (v2), https://arxiv.org/abs/2104.15027. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_15027.Defs
public import Papers.arxiv_2104_15027.LinearAlgebra
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Standard Rayleigh Fading Law and Exact Complex Wishart Projection Moments

Standard i.i.d. `CN(0, 1)` Rayleigh fading law (`HasStandardRayleighLaw`), independence and
moment consequences (`iIndepFun_of_hasStandardRayleighLaw`,
`hasFiniteGramSecondMoment_of_hasStandardRayleighLaw`), almost-sure Gram positive definiteness
for `N < K` (`ae_posDef_conjTranspose_mul_self_of_lt`), and exact expectations of the orthogonal
projection `H_l (H_lᴴ H_l)⁻¹ H_lᴴ` (`matrixExpectation_projMat_eq`) and inverse-squared Gram
projection `H_l (H_lᴴ H_l)⁻² H_lᴴ` (`matrixExpectation_gramInvSqProj_eq`) used in Appendix A-F
(`ms.tex:651`) of `arXiv:2104.15027v2`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_15027.HasStandardRayleighLaw`
* `Papers.arxiv_2104_15027.isProbabilityMeasure_of_hasStandardRayleighLaw`
* `Papers.arxiv_2104_15027.hasLaw_block_of_hasStandardRayleighLaw`
* `Papers.arxiv_2104_15027.iIndepFun_of_hasStandardRayleighLaw`
* `Papers.arxiv_2104_15027.hasFiniteFadingPower_of_hasStandardRayleighLaw`
* `Papers.arxiv_2104_15027.hasFiniteGramSecondMoment_of_hasStandardRayleighLaw`
* `Papers.arxiv_2104_15027.hasIndependentTxRxSubmatrices_of_hasStandardRayleighLaw`
* `Papers.arxiv_2104_15027.ae_posDef_conjTranspose_mul_self_of_lt`
* `Papers.arxiv_2104_15027.rayleighProjMat`, `Papers.arxiv_2104_15027.rayleighProjOrthoMat`
* `Papers.arxiv_2104_15027.matrixExpectation_projMat_eq`
* `Papers.arxiv_2104_15027.matrixExpectation_projOrthoMat_eq`
* `Papers.arxiv_2104_15027.rayleighGramInvSqProj`
* `Papers.arxiv_2104_15027.matrixExpectation_gramInvSqProj_eq`
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Filter Topology
open scoped BigOperators ComplexOrder ENNReal Matrix

namespace Papers.arxiv_2104_15027

/-! ### 1. Standard Rayleigh Fading Law and Independence / Moment Consequences -/

section StandardRayleighLaw

variable {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}

/-- Standard i.i.d. complex Gaussian (`CN(0, 1)`) Rayleigh fading law on the channel family
`H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ`. -/
def HasStandardRayleighLaw (μ : Measure Ω)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) : Prop :=
  (∀ l, Measurable (H l)) ∧
    HasLaw (fun ω (p : Fin L × Fin K × Fin N) ↦ H p.1 ω p.2.1 p.2.2)
      (properComplexGaussianMeasure 0 1) μ

theorem hasStandardRayleighLaw_def (μ : Measure Ω)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) :
    HasStandardRayleighLaw μ H =
      ((∀ l, Measurable (H l)) ∧
        HasLaw (fun ω (p : Fin L × Fin K × Fin N) ↦ H p.1 ω p.2.1 p.2.2)
          (properComplexGaussianMeasure 0 1) μ) := by rfl

private theorem isProbabilityMeasure_of_hasLaw_stdComplexGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : Measure Ω} {Z : Ω → ι → ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 1) μ) : IsProbabilityMeasure μ := by
  refine ⟨?_⟩
  have h1 := congrArg (fun ν ↦ ν Set.univ) hZ.map_eq
  rw [Measure.map_apply_of_aemeasurable hZ.aemeasurable MeasurableSet.univ,
    Set.preimage_univ] at h1
  exact h1.trans measure_univ

/-- Any measure supporting a `HasStandardRayleighLaw` channel is a probability measure. -/
theorem isProbabilityMeasure_of_hasStandardRayleighLaw {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : HasStandardRayleighLaw μ H) :
    IsProbabilityMeasure μ :=
  isProbabilityMeasure_of_hasLaw_stdComplexGaussian hH.2

/-- Each local channel block `H_l` has standard `CN(0, I)` law on `Fin K × Fin N → ℂ`. -/
theorem hasLaw_block_of_hasStandardRayleighLaw {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : HasStandardRayleighLaw μ H) (l : Fin L) :
    HasLaw (fun ω (p : Fin K × Fin N) ↦ H l ω p.1 p.2)
      (properComplexGaussianMeasure 0 1) μ := by
  let f : Fin K × Fin N → Fin L × Fin K × Fin N := fun p ↦ (l, p)
  have hsub : (1 : Matrix (Fin L × Fin K × Fin N) (Fin L × Fin K × Fin N) ℂ).submatrix f f = 1 := by
    ext p q; simp [f, Matrix.submatrix_apply, Matrix.one_apply, Prod.ext_iff]
  have h0 : (0 : Fin L × Fin K × Fin N → ℂ) ∘ f = 0 := rfl
  have hcomp := hH.2.comp_properComplexGaussianMeasure Matrix.PosSemidef.one f
  rwa [hsub, h0] at hcomp

/-- Helper: partition of a `properComplexGaussianMeasure 0 1` vector along `e : α × β ≃ ι`
produces mutually independent blocks. -/
private theorem iIndepFun_blocks_of_hasLaw_stdComplexGaussian {ι α β : Type*} [Fintype ι]
    [DecidableEq ι] [Finite α] [Finite β] {μ : Measure Ω} {Z : Ω → ι → ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 1) μ) (e : α × β ≃ ι) :
    iIndepFun (fun a ω (b : β) ↦ Z ω (e (a, b))) μ := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_hasLaw_stdComplexGaussian hZ
  let Y : Ω → EuclideanSpace ℝ (ι ⊕ ι) := fun ω ↦ complexToRealEuclidean ι (Z ω)
  have hY : HasLaw Y
      (multivariateGaussian (complexToRealEuclidean ι 0) (complexGaussianRealCovariance 1)) μ :=
    hZ.complexToRealEuclidean_properComplexGaussianMeasure
  have hYg : HasGaussianLaw Y μ :=
    { aemeasurable := hY.aemeasurable, isGaussian_map := hY.map_eq ▸ inferInstance }
  let φ : α × (β ⊕ β) ≃ ι ⊕ ι := (Equiv.prodSumDistrib α β β).trans (Equiv.sumCongr e e)
  let Lmap : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] (α → (β ⊕ β) → ℝ) :=
    { toFun := fun x a j ↦ x (φ (a, j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_pi fun a ↦ continuous_pi fun j ↦
        (EuclideanSpace.proj (φ (a, j))).continuous }
  have hXg : HasGaussianLaw (fun ω a j ↦ Y ω (φ (a, j))) μ := hYg.map_fun Lmap
  have hcov : ∀ a₁ a₂ : α, a₁ ≠ a₂ → ∀ j₁ j₂ : β ⊕ β,
      cov[fun ω ↦ Y ω (φ (a₁, j₁)), fun ω ↦ Y ω (φ (a₂, j₂)); μ] = 0 := by
    intro a₁ a₂ ha j₁ j₂
    have hm1 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x (φ (a₁, j₁)))
        (μ.map Y) := (EuclideanSpace.proj (φ (a₁, j₁))).continuous.aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x (φ (a₂, j₂)))
        (μ.map Y) := (EuclideanSpace.proj (φ (a₂, j₂))).continuous.aestronglyMeasurable
    have hmap : cov[fun ω ↦ Y ω (φ (a₁, j₁)), fun ω ↦ Y ω (φ (a₂, j₂)); μ] =
        cov[fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x (φ (a₁, j₁)),
          fun x ↦ x (φ (a₂, j₂));
          multivariateGaussian (complexToRealEuclidean ι 0) (complexGaussianRealCovariance 1)] := by
      rw [← hY.map_eq, covariance_map hm1 hm2 hY.aemeasurable]; rfl
    rw [hmap]
    have hcovM := congrFun (congrFun (covMatrix_multivariateGaussian (complexToRealEuclidean ι 0)
      ((posSemidef_complexGaussianRealCovariance_iff (1 : Matrix ι ι ℂ)).mpr
        Matrix.PosSemidef.one)) (φ (a₁, j₁))) (φ (a₂, j₂))
    have hcovEntry : cov[fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x (φ (a₁, j₁)),
        fun x ↦ x (φ (a₂, j₂));
        multivariateGaussian (complexToRealEuclidean ι 0) (complexGaussianRealCovariance 1)] =
        complexGaussianRealCovariance (1 : Matrix ι ι ℂ) (φ (a₁, j₁)) (φ (a₂, j₂)) := by
      simpa [covMatrix_apply] using hcovM
    rw [hcovEntry]
    cases j₁ with
    | inl b₁ => cases j₂ with
      | inl b₂ =>
        have hne : e (a₁, b₁) ≠ e (a₂, b₂) := fun h ↦ ha (congrArg Prod.fst (e.injective h))
        simp [φ, complexGaussianRealCovariance_inl_inl, hne]
      | inr b₂ =>
        have hne : e (a₁, b₁) ≠ e (a₂, b₂) := fun h ↦ ha (congrArg Prod.fst (e.injective h))
        simp [φ, complexGaussianRealCovariance_inl_inr, hne]
    | inr b₁ => cases j₂ with
      | inl b₂ =>
        have hne : e (a₁, b₁) ≠ e (a₂, b₂) := fun h ↦ ha (congrArg Prod.fst (e.injective h))
        simp [φ, complexGaussianRealCovariance_inr_inl, hne]
      | inr b₂ =>
        have hne : e (a₁, b₁) ≠ e (a₂, b₂) := fun h ↦ ha (congrArg Prod.fst (e.injective h))
        simp [φ, complexGaussianRealCovariance_inr_inr, hne]
  have hind := hXg.iIndepFun_of_covariance_eval hcov
  let g : ((β ⊕ β) → ℝ) → (β → ℂ) := fun v b ↦
    (v (Sum.inl b) : ℂ) + (v (Sum.inr b) : ℂ) * Complex.I
  have hg : Measurable g := Measurable.of_eval fun b ↦
    (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _)).add
      ((Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _)).mul_const _)
  have hcomp := hind.comp (fun _ ↦ g) (fun _ ↦ hg)
  have heq : (fun a ↦ g ∘ fun ω j ↦ Y ω (φ (a, j))) =
      fun a ω (b : β) ↦ Z ω (e (a, b)) := by
    funext a ω b
    simp only [Function.comp_apply, g, Y, φ, Equiv.trans_apply, Equiv.prodSumDistrib_apply_left,
      Equiv.prodSumDistrib_apply_right, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr]
    exact Complex.re_add_im (Z ω (e (a, b)))
  rwa [heq] at hcomp

/-- Under standard Rayleigh fading, the TX channel matrices `H_1, …, H_L` are mutually
independent. -/
theorem iIndepFun_of_hasStandardRayleighLaw {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : HasStandardRayleighLaw μ H) :
    iIndepFun H μ := by
  have hind := iIndepFun_blocks_of_hasLaw_stdComplexGaussian hH.2
    (Equiv.refl (Fin L × (Fin K × Fin N)))
  let g : (Fin K × Fin N → ℂ) → Matrix (Fin K) (Fin N) ℂ := fun v ↦ Matrix.of fun k n ↦ v (k, n)
  exact hind.comp (fun _ ↦ g)
    (fun _ ↦ Measurable.of_eval_matrix _ fun k n ↦ measurable_pi_apply (k, n))

/-- Under standard Rayleigh fading, the TX-RX submatrices are mutually independent. -/
theorem hasIndependentTxRxSubmatrices_of_hasStandardRayleighLaw {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : HasStandardRayleighLaw μ H) :
    HasIndependentTxRxSubmatrices μ H := by
  rw [hasIndependentTxRxSubmatrices_def]
  exact iIndepFun_blocks_of_hasLaw_stdComplexGaussian hH.2
    (Equiv.prodAssoc (Fin L) (Fin K) (Fin N))

/-- Entrywise `L^p` integrability (`p ≠ ∞`) of a standard Rayleigh channel. -/
private theorem memLp_entry_of_hasStandardRayleighLaw {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : HasStandardRayleighLaw μ H)
    (l : Fin L) (k : Fin K) (n : Fin N) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω ↦ H l ω k n) p μ := by
  have h1 := memLp_apply_properComplexGaussianMeasure
    (0 : Fin L × Fin K × Fin N → ℂ) 1 (l, k, n) p hp
  rw [← hH.2.map_eq] at h1
  exact (memLp_map_measure_iff h1.aestronglyMeasurable hH.2.aemeasurable).mp h1

/-- Standard Rayleigh fading has finite fading power. -/
theorem hasFiniteFadingPower_of_hasStandardRayleighLaw {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : HasStandardRayleighLaw μ H) :
    HasFiniteFadingPower μ H := by
  rw [hasFiniteFadingPower_def]
  exact ⟨hH.1, fun l k n ↦ memLp_entry_of_hasStandardRayleighLaw hH l k n 2 (by simp)⟩

/-- Standard Rayleigh fading has finite Gram second moment `𝔼[‖Q‖_F^2] < ∞` for all `P > 0`. -/
theorem hasFiniteGramSecondMoment_of_hasStandardRayleighLaw {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : HasStandardRayleighLaw μ H)
    {P : ℝ} (_hP : 0 < P) :
    HasFiniteGramSecondMoment μ H P := by
  have _ := isProbabilityMeasure_of_hasStandardRayleighLaw hH
  have _ : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 from by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  rw [hasFiniteGramSecondMoment_def]
  refine ⟨hH.1, ?_⟩
  have hEntryMeas : ∀ p q : Fin L × Fin N, Measurable (fun ω ↦ fullGramMatrix H P ω p q) := by
    intro p q
    have hsum : Measurable (fun ω ↦ ∑ k : Fin K, star (H p.1 ω k p.2) * H q.1 ω k q.2) :=
      Finset.measurable_sum _ fun k _ ↦
        (Complex.conjCLE.continuous.measurable.comp
          ((measurable_pi_apply p.2).comp ((measurable_pi_apply k).comp (hH.1 p.1)))).mul
          ((measurable_pi_apply q.2).comp ((measurable_pi_apply k).comp (hH.1 q.1)))
    by_cases hpq : p.1 = q.1
    · rw [show (fun ω ↦ fullGramMatrix H P ω p q) = fun ω ↦
        (∑ k : Fin K, star (H p.1 ω k p.2) * H q.1 ω k q.2) +
          ((P⁻¹ : ℝ) : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ) p.2 q.2 from by
        ext ω; simp [fullGramMatrix_apply, hpq, Matrix.mul_apply]]
      exact hsum.add measurable_const
    · rw [show (fun ω ↦ fullGramMatrix H P ω p q) = fun ω ↦
        ∑ k : Fin K, star (H p.1 ω k p.2) * H q.1 ω k q.2 from by
        ext ω; simp [fullGramMatrix_apply, gramBlock_def, hpq, Matrix.mul_apply]]
      exact hsum
  have hEntry : ∀ p q : Fin L × Fin N, MemLp (fun ω ↦ fullGramMatrix H P ω p q) 2 μ := by
    intro p q
    have hsum : MemLp (fun ω ↦ ∑ k : Fin K, star (H p.1 ω k p.2) * H q.1 ω k q.2) 2 μ :=
      memLp_finsetSum Finset.univ fun k _ ↦
        ((memLp_entry_of_hasStandardRayleighLaw hH p.1 k p.2 4 (by simp)).star).fun_mul
          (memLp_entry_of_hasStandardRayleighLaw hH q.1 k q.2 4 (by simp))
    by_cases hpq : p.1 = q.1
    · rw [show (fun ω ↦ fullGramMatrix H P ω p q) = fun ω ↦
        (∑ k : Fin K, star (H p.1 ω k p.2) * H q.1 ω k q.2) +
          ((P⁻¹ : ℝ) : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ) p.2 q.2 from by
        ext ω; simp [fullGramMatrix_apply, hpq, Matrix.mul_apply]]
      exact hsum.add (memLp_const _)
    · rw [show (fun ω ↦ fullGramMatrix H P ω p q) = fun ω ↦
        ∑ k : Fin K, star (H p.1 ω k p.2) * H q.1 ω k q.2 from by
        ext ω; simp [fullGramMatrix_apply, gramBlock_def, hpq, Matrix.mul_apply]]
      exact hsum
  have hlt : ∀ p q : Fin L × Fin N,
      ∫⁻ ω, ENNReal.ofReal (‖fullGramMatrix H P ω p q‖ ^ 2) ∂μ < ⊤ := by
    intro p q
    have h2 := (hEntry p q).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hEntry p q).aestronglyMeasurable] at h2
    have hfin : ∫⁻ ω, ‖fullGramMatrix H P ω p q‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
      by_contra htop; push Not at htop
      rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, top_le_iff.mp htop] at h2
      norm_num at h2
    refine lt_of_eq_of_lt (lintegral_congr fun ω ↦ ?_) hfin
    rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _), ENNReal.rpow_two, eNorm_eq_nnNorm,
      ← ENNReal.coe_pow]
    congr 1
  have hfrob : (fun ω ↦ ENNReal.ofReal (frobeniusNormSq (fullGramMatrix H P ω))) =
      fun ω ↦ ∑ p : Fin L × Fin N, ∑ q : Fin L × Fin N,
        ENNReal.ofReal (‖fullGramMatrix H P ω p q‖ ^ 2) := by
    ext ω
    rw [frobeniusNormSq_def, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun p _ ↦ ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)
  rw [hfrob, lintegral_finsetSum _ (fun p _ ↦
    Finset.measurable_sum _ fun q _ ↦ ((hEntryMeas p q).norm.pow_const 2).ennreal_ofReal)]
  refine ENNReal.sum_lt_top.mpr fun p _ ↦ ?_
  rw [lintegral_finsetSum _ (fun q _ ↦ ((hEntryMeas p q).norm.pow_const 2).ennreal_ofReal)]
  exact ENNReal.sum_lt_top.mpr fun q _ ↦ hlt p q

end StandardRayleighLaw

/-! ### 2. Almost-Sure Positive Definiteness of `H_lᴴ H_l` (`N < K`) -/

section AlmostSurePosDef

private def unflattenMat {K N : ℕ} (z : Fin K × Fin N → ℂ) : Matrix (Fin K) (Fin N) ℂ :=
  Matrix.of fun k n ↦ z (k, n)

private theorem measurable_unflattenMat {K N : ℕ} :
    Measurable (unflattenMat (K := K) (N := N)) :=
  Measurable.of_eval_matrix _ fun k n ↦ measurable_pi_apply (k, n)

private theorem continuous_unflattenMat {K N : ℕ} :
    Continuous (unflattenMat (K := K) (N := N)) :=
  continuous_pi fun k ↦ continuous_pi fun n ↦ continuous_apply (k, n)

private theorem continuous_conjTranspose_mat {K N : ℕ} :
    Continuous (fun A : Matrix (Fin K) (Fin N) ℂ ↦ Aᴴ) :=
  continuous_pi fun n ↦ continuous_pi fun k ↦
    Complex.conjCLE.continuous.comp ((continuous_apply n).comp (continuous_apply k))

private theorem measurable_conjTranspose_mat {K N : ℕ} :
    Measurable (fun A : Matrix (Fin K) (Fin N) ℂ ↦ Aᴴ) :=
  continuous_conjTranspose_mat.measurable

private theorem star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem star_dotProduct_conjTranspose_mul_self {K N : ℕ}
    (A : Matrix (Fin K) (Fin N) ℂ) (x : Fin N → ℂ) :
    star x ⬝ᵥ (Aᴴ * A) *ᵥ x = star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]

private theorem posDef_conjTranspose_mul_self_of_ker_eq_zero {K N : ℕ}
    {A : Matrix (Fin K) (Fin N) ℂ} (hker : ∀ x : Fin N → ℂ, x ≠ 0 → A *ᵥ x ≠ 0) :
    (Aᴴ * A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_conjTranspose_mul_self A, fun x hx ↦ ?_⟩
  have hdot : star x ⬝ᵥ (Aᴴ * A) *ᵥ x = ∑ k : Fin K, ((‖(A *ᵥ x) k‖ ^ 2 : ℝ) : ℂ) := by
    rw [star_dotProduct_conjTranspose_mul_self]
    simp only [dotProduct, _root_.Pi.star_apply]
    exact Finset.sum_congr rfl fun k _ ↦ star_mul_self_eq_norm_sq _
  rw [hdot, ← Complex.ofReal_sum]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp (hker x hx)
  have hpos : 0 < ∑ i : Fin K, ‖(A *ᵥ x) i‖ ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨k, Finset.mem_univ k, sq_pos_of_pos (norm_pos_iff.mpr hk)⟩
  exact Complex.pos_iff.mpr ⟨hpos, rfl⟩

/-- `Aᴴ * A` is positive definite iff `det (Aᴴ * A) ≠ 0`. -/
private theorem posDef_conjTranspose_mul_self_iff_det_ne_zero {K N : ℕ}
    (A : Matrix (Fin K) (Fin N) ℂ) : (Aᴴ * A).PosDef ↔ (Aᴴ * A).det ≠ 0 := by
  refine ⟨fun h ↦ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit).ne_zero, fun hdet ↦ ?_⟩
  refine posDef_conjTranspose_mul_self_of_ker_eq_zero fun x hx h0 ↦ hx ?_
  have h1 : (Aᴴ * A) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have h2 := congrArg (fun v ↦ (Aᴴ * A)⁻¹ *ᵥ v) h1
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec, Matrix.mulVec_zero] at h2

/-- Equivalence `{ j : Fin (M + 1) // j ≠ n } ≃ Fin M` inverse to `n.succAbove`. -/
private def finNeEquiv {M : ℕ} (n : Fin (M + 1)) :
    { j : Fin (M + 1) // j ≠ n } ≃ Fin M where
  toFun j :=
    if h : (j.1 : ℕ) < (n : ℕ) then ⟨j.1, by omega⟩
    else ⟨j.1 - 1, by
      have hne : (j.1 : ℕ) ≠ (n : ℕ) := fun heq ↦ j.2 (Fin.ext heq)
      omega⟩
  invFun m := ⟨n.succAbove m, Fin.succAbove_ne n m⟩
  left_inv j := by
    apply Subtype.ext; apply Fin.ext; dsimp only
    split_ifs with h
    · have hlt : (⟨(j.1 : ℕ), by omega⟩ : Fin M).castSucc < n := h
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
    · have hne : (j.1 : ℕ) ≠ (n : ℕ) := fun heq ↦ j.2 (Fin.ext heq)
      have hge : n ≤ (⟨(j.1 : ℕ) - 1, by omega⟩ : Fin M).castSucc := by
        change (n : ℕ) ≤ (j.1 : ℕ) - 1; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hge]
      change (j.1 : ℕ) - 1 + 1 = (j.1 : ℕ)
      omega
  right_inv m := by
    apply Fin.ext; dsimp only [Fin.succAbove]
    by_cases h : m.castSucc < n
    · have hval : (m : ℕ) < (n : ℕ) := h
      simp [h, hval]
    · have hval : ¬ (m : ℕ) + 1 < (n : ℕ) := by
        change ¬ (m : ℕ) < (n : ℕ) at h; omega
      simp [h, hval]

/-- Splitting `(Fin K × Fin (M + 1) → ℂ)` into the `M` columns `n.succAbove` and column `n`. -/
private noncomputable def splitColEquiv {K M : ℕ} (n : Fin (M + 1)) :
    (Fin K × Fin (M + 1) → ℂ) ≃ᵐ (Fin K × Fin M → ℂ) × (Fin K → ℂ) :=
  let p : Fin K × Fin (M + 1) → Prop := fun q ↦ q.2 ≠ n
  let e1 : { q : Fin K × Fin (M + 1) // p q } ≃ Fin K × Fin M :=
    { toFun := fun q ↦ (q.1.1, finNeEquiv n ⟨q.1.2, q.2⟩)
      invFun := fun r ↦ ⟨(r.1, n.succAbove r.2), Fin.succAbove_ne n r.2⟩
      left_inv := fun ⟨⟨k, j⟩, hj⟩ ↦ Subtype.ext
        (Prod.ext rfl (congrArg Subtype.val ((finNeEquiv n).left_inv ⟨j, hj⟩)))
      right_inv := fun ⟨k, m⟩ ↦ Prod.ext rfl ((finNeEquiv n).right_inv m) }
  let e2 : { q : Fin K × Fin (M + 1) // ¬ p q } ≃ Fin K :=
    { toFun := fun q ↦ q.1.1
      invFun := fun k ↦ ⟨(k, n), by simp [p]⟩
      left_inv := fun ⟨⟨k, j⟩, hj⟩ ↦ by obtain rfl : j = n := not_not.mp hj; rfl
      right_inv := fun _ ↦ rfl }
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℂ) p).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) e1)
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) e2))

private theorem splitColEquiv_apply_fst {K M : ℕ} (n : Fin (M + 1))
    (z : Fin K × Fin (M + 1) → ℂ) (k : Fin K) (m : Fin M) :
    (splitColEquiv n z).1 (k, m) = z (k, n.succAbove m) := by
  simp only [splitColEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.prodCongr,
    MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk, Equiv.prodCongr_apply, Prod.map_fst]
  exact Equiv.piCongrLeft_apply_eq_cast _ _

private theorem splitColEquiv_apply_snd {K M : ℕ} (n : Fin (M + 1))
    (z : Fin K × Fin (M + 1) → ℂ) (k : Fin K) :
    (splitColEquiv n z).2 k = z (k, n) := by
  simp only [splitColEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.prodCongr,
    MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk, Equiv.prodCongr_apply, Prod.map_snd]
  exact Equiv.piCongrLeft_apply_eq_cast _ _

private theorem splitColEquiv_symm_apply_succAbove {K M : ℕ} (n : Fin (M + 1))
    (B : Fin K × Fin M → ℂ) (h : Fin K → ℂ) (k : Fin K) (m : Fin M) :
    (splitColEquiv n).symm (B, h) (k, n.succAbove m) = B (k, m) := by
  rw [← splitColEquiv_apply_fst n ((splitColEquiv n).symm (B, h)) k m,
    MeasurableEquiv.apply_symm_apply]

private theorem splitColEquiv_symm_apply_self {K M : ℕ} (n : Fin (M + 1))
    (B : Fin K × Fin M → ℂ) (h : Fin K → ℂ) (k : Fin K) :
    (splitColEquiv n).symm (B, h) (k, n) = h k := by
  rw [← splitColEquiv_apply_snd n ((splitColEquiv n).symm (B, h)) k,
    MeasurableEquiv.apply_symm_apply]

private theorem continuous_splitColEquiv_symm {K M : ℕ} (n : Fin (M + 1)) :
    Continuous (splitColEquiv (K := K) n).symm := by
  refine continuous_pi fun ⟨k, j⟩ ↦ Fin.succAboveCases n ?_ (fun m ↦ ?_) j
  · rw [show (fun q : (Fin K × Fin M → ℂ) × (Fin K → ℂ) ↦
      (splitColEquiv n).symm q (k, n)) = fun q ↦ q.2 k from by
      ext ⟨B, h⟩; exact splitColEquiv_symm_apply_self n B h k]
    exact (continuous_apply k).comp continuous_snd
  · rw [show (fun q : (Fin K × Fin M → ℂ) × (Fin K → ℂ) ↦
      (splitColEquiv n).symm q (k, n.succAbove m)) = fun q ↦ q.1 (k, m) from by
      ext ⟨B, h⟩; exact splitColEquiv_symm_apply_succAbove n B h k m]
    exact (continuous_apply (k, m)).comp continuous_fst

private theorem volume_preserving_splitColEquiv {K M : ℕ} (n : Fin (M + 1)) :
    MeasurePreserving (splitColEquiv (K := K) n) volume (volume.prod volume) := by
  dsimp only [splitColEquiv]
  exact ((MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℂ) _).prod
    (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℂ) _)).comp
    (MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ ↦ ℂ) _)

/-- If `B` has `M < K` linearly independent columns, then for `volume`-a.e. `h : Fin K → ℂ`,
inserting `h` as column `n` produces a full-column-rank matrix `A` with `(Aᴴ * A).PosDef`. -/
private theorem ae_posDef_insertCol_volume {K M : ℕ} (hMK : M < K) (n : Fin (M + 1))
    {B : Fin K × Fin M → ℂ} (hB : ((unflattenMat B)ᴴ * unflattenMat B).PosDef) :
    ∀ᵐ h : Fin K → ℂ ∂volume,
      ((unflattenMat ((splitColEquiv n).symm (B, h)))ᴴ *
        unflattenMat ((splitColEquiv n).symm (B, h))).PosDef := by
  let cols : Fin M → (Fin K → ℂ) := fun m k ↦ B (k, m)
  let V : Submodule ℂ (Fin K → ℂ) := Submodule.span ℂ (Set.range cols)
  have hVne : V.restrictScalars ℝ ≠ ⊤ := by
    intro htop
    have hVtop : V = ⊤ := by
      ext x
      have hx : x ∈ (⊤ : Submodule ℝ (Fin K → ℂ)) := trivial
      rw [← htop] at hx; simpa using hx
    have hle : Module.finrank ℂ V ≤ M := by
      calc Module.finrank ℂ V
          ≤ (Set.range cols).toFinset.card := by
            simpa [V] using finrank_span_le_card (R := ℂ) (Set.range cols)
        _ ≤ Fintype.card (Fin M) := by
            simpa using Finset.card_image_le (f := cols) (s := Finset.univ)
        _ = M := Fintype.card_fin M
    rw [hVtop, finrank_top, Module.finrank_fin_fun] at hle; omega
  have hnotin : ∀ᵐ h : Fin K → ℂ ∂volume, h ∉ V := by
    rw [ae_iff]; simpa using Measure.addHaar_submodule volume (V.restrictScalars ℝ) hVne
  filter_upwards [hnotin] with h hh
  refine posDef_conjTranspose_mul_self_of_ker_eq_zero fun x hx h0 ↦ ?_
  by_cases hxn : x n = 0
  · let y : Fin M → ℂ := fun m ↦ x (n.succAbove m)
    have hy0 : y ≠ 0 := fun hy ↦ hx (funext fun j ↦
      Fin.succAboveCases n hxn (fun m ↦ congrFun hy m) j)
    have hBy : unflattenMat B *ᵥ y = 0 := by
      ext k
      have hk := congrFun h0 k
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove _ n] at hk
      simp only [hxn, mul_zero, zero_add] at hk
      have hm : ∀ m, unflattenMat ((splitColEquiv n).symm (B, h)) k (n.succAbove m) = B (k, m) :=
        fun m ↦ splitColEquiv_symm_apply_succAbove n B h k m
      simp_rw [hm] at hk
      simpa [Matrix.mulVec, dotProduct, unflattenMat, y] using hk
    have h1 := hB.dotProduct_mulVec_pos hy0
    rw [← Matrix.mulVec_mulVec, hBy, Matrix.mulVec_zero, dotProduct_zero] at h1
    exact lt_irrefl _ h1
  · apply hh
    have hcomb : h = ∑ m : Fin M, (-(x n)⁻¹ * x (n.succAbove m)) • cols m := by
      ext k
      have hk := congrFun h0 k
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove _ n] at hk
      have hn : unflattenMat ((splitColEquiv n).symm (B, h)) k n = h k :=
        splitColEquiv_symm_apply_self n B h k
      have hm : ∀ m, unflattenMat ((splitColEquiv n).symm (B, h)) k (n.succAbove m) = B (k, m) :=
        fun m ↦ splitColEquiv_symm_apply_succAbove n B h k m
      simp_rw [hn, hm] at hk
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cols]
      have hmul : h k * x n = - ∑ m : Fin M, B (k, m) * x (n.succAbove m) :=
        eq_neg_of_add_eq_zero_left hk
      calc h k = (h k * x n) * (x n)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hxn, mul_one]
        _ = (-(∑ m : Fin M, B (k, m) * x (n.succAbove m))) * (x n)⁻¹ := by rw [hmul]
        _ = ∑ m : Fin M, -(x n)⁻¹ * x (n.succAbove m) * B (k, m) := by
            rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hcomb]
    exact Submodule.sum_mem V fun m _ ↦ Submodule.smul_mem V _ (Submodule.subset_span ⟨m, rfl⟩)

/-- Under Lebesgue volume on `Fin K × Fin N → ℂ` with `N ≤ K`, `det (Aᴴ * A) ≠ 0` a.e. -/
private theorem ae_det_conjTranspose_mul_self_ne_zero_volume {K N : ℕ} (hNK : N ≤ K) :
    ∀ᵐ z : Fin K × Fin N → ℂ ∂volume, ((unflattenMat z)ᴴ * unflattenMat z).det ≠ 0 := by
  induction N with
  | zero => exact Filter.Eventually.of_forall fun z ↦ by simp
  | succ M ih =>
    have hMK : M < K := hNK
    let e := splitColEquiv (K := K) (Fin.last M)
    have hmp := volume_preserving_splitColEquiv (K := K) (Fin.last M)
    let T : Set ((Fin K × Fin M → ℂ) × (Fin K → ℂ)) :=
      { q | ((unflattenMat (e.symm q))ᴴ * unflattenMat (e.symm q)).det = 0 }
    have hTm : MeasurableSet T := by
      have hc := continuous_unflattenMat.comp (continuous_splitColEquiv_symm (K := K) (Fin.last M))
      have hmulc : Continuous fun q : (Fin K × Fin M → ℂ) × (Fin K → ℂ) ↦
          (unflattenMat (e.symm q))ᴴ * unflattenMat (e.symm q) :=
        continuous_pi fun i ↦ continuous_pi fun j ↦ by
          simp only [Matrix.mul_apply]
          have h1 : Continuous fun q : (Fin K × Fin M → ℂ) × (Fin K → ℂ) ↦
              (unflattenMat (e.symm q))ᴴ := continuous_conjTranspose_mat.comp hc
          fun_prop
      exact (isClosed_singleton.preimage hmulc.matrix_det).measurableSet
    have hTnull : (volume.prod volume) T = 0 := by
      rw [Measure.measure_prod_null hTm]
      filter_upwards [ih (Nat.le_of_lt hMK)] with B hB
      have hpd := ae_posDef_insertCol_volume hMK (Fin.last M)
        ((posDef_conjTranspose_mul_self_iff_det_ne_zero _).mpr hB)
      have hne : ∀ᵐ h : Fin K → ℂ ∂volume,
          ((unflattenMat (e.symm (B, h)))ᴴ * unflattenMat (e.symm (B, h))).det ≠ 0 := by
        filter_upwards [hpd] with h hh
        exact (posDef_conjTranspose_mul_self_iff_det_ne_zero _).mp hh
      have hsub : Prod.mk B ⁻¹' T ⊆ { h : Fin K → ℂ |
          ¬ ((unflattenMat (e.symm (B, h)))ᴴ * unflattenMat (e.symm (B, h))).det ≠ 0 } :=
        fun _ hh hdet ↦ hdet hh
      exact measure_mono_null hsub (ae_iff.mp hne)
    have hpre : volume (e ⁻¹' T) = 0 := by
      rw [hmp.measure_preimage hTm.nullMeasurableSet, hTnull]
    rw [ae_iff]
    exact measure_mono_null (fun z hz ↦ by simpa [T] using hz) hpre

/-- Almost surely under `properComplexGaussianMeasure 0 1` with `N ≤ K`, `Aᴴ A` is PosDef. -/
private theorem ae_posDef_unflattenMat {K N : ℕ} (hNK : N ≤ K) :
    ∀ᵐ z : Fin K × Fin N → ℂ ∂properComplexGaussianMeasure 0 1,
      ((unflattenMat z)ᴴ * unflattenMat z).PosDef := by
  have hvol := ae_det_conjTranspose_mul_self_ne_zero_volume (K := K) (N := N) hNK
  have hg : ∀ᵐ z : Fin K × Fin N → ℂ ∂properComplexGaussianMeasure 0 1,
      ((unflattenMat z)ᴴ * unflattenMat z).det ≠ 0 := by
    rw [properComplexGaussianMeasure_eq_withDensity 0 Matrix.PosDef.one]
    exact (withDensity_absolutelyContinuous volume _) hvol
  filter_upwards [hg] with z hz
  exact (posDef_conjTranspose_mul_self_iff_det_ne_zero _).mpr hz

/-- Almost surely under standard Rayleigh fading with `N < K`, each local Gram matrix
`H_lᴴ H_l` is positive definite. -/
theorem ae_posDef_conjTranspose_mul_self_of_lt {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
    {μ : Measure Ω} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (hH : HasStandardRayleighLaw μ H) (hNK : N < K) (l : Fin L) :
    ∀ᵐ ω ∂μ, ((H l ω)ᴴ * H l ω).PosDef := by
  have hblock := hasLaw_block_of_hasStandardRayleighLaw hH l
  have hgauss : ∀ᵐ z : Fin K × Fin N → ℂ ∂properComplexGaussianMeasure 0 1,
      ((unflattenMat z)ᴴ * unflattenMat z).det ≠ 0 := by
    filter_upwards [ae_posDef_unflattenMat (K := K) (N := N) (Nat.le_of_lt hNK)] with z hz
    exact (posDef_conjTranspose_mul_self_iff_det_ne_zero _).mp hz
  have hae : ∀ᵐ ω ∂μ, ((H l ω)ᴴ * H l ω).det ≠ 0 := by
    rw [← hblock.map_eq] at hgauss
    exact ae_of_ae_map hblock.aemeasurable hgauss
  filter_upwards [hae] with ω hω
  exact (posDef_conjTranspose_mul_self_iff_det_ne_zero (H l ω)).mpr hω

end AlmostSurePosDef

/-! ### 3. Orthogonal Projection and Inverse-Squared Gram Projection Moments -/

section ProjectionMoments

/-- Orthogonal projection matrix `P(A) := A (Aᴴ A)⁻¹ Aᴴ` onto the column space of `A`. -/
noncomputable def rayleighProjMat {K N : ℕ} (A : Matrix (Fin K) (Fin N) ℂ) :
    Matrix (Fin K) (Fin K) ℂ :=
  A * (Aᴴ * A)⁻¹ * Aᴴ

theorem rayleighProjMat_def {K N : ℕ} (A : Matrix (Fin K) (Fin N) ℂ) :
    rayleighProjMat A = A * (Aᴴ * A)⁻¹ * Aᴴ := by rfl

/-- Complementary orthogonal projection `P^⊥(A) := I - A (Aᴴ A)⁻¹ Aᴴ`. -/
noncomputable def rayleighProjOrthoMat {K N : ℕ} (A : Matrix (Fin K) (Fin N) ℂ) :
    Matrix (Fin K) (Fin K) ℂ :=
  1 - rayleighProjMat A

theorem rayleighProjOrthoMat_def {K N : ℕ} (A : Matrix (Fin K) (Fin N) ℂ) :
    rayleighProjOrthoMat A = 1 - rayleighProjMat A := by rfl

/-- Inverse-squared Gram projection `A (Aᴴ A)⁻² Aᴴ` for the sequential ZF power computation. -/
noncomputable def rayleighGramInvSqProj {K N : ℕ} (A : Matrix (Fin K) (Fin N) ℂ) :
    Matrix (Fin K) (Fin K) ℂ :=
  A * ((Aᴴ * A)⁻¹) ^ 2 * Aᴴ

theorem rayleighGramInvSqProj_def {K N : ℕ} (A : Matrix (Fin K) (Fin N) ℂ) :
    rayleighGramInvSqProj A = A * ((Aᴴ * A)⁻¹) ^ 2 * Aᴴ := by rfl

theorem rayleighProjMat_isHermitian {K N : ℕ} {A : Matrix (Fin K) (Fin N) ℂ}
    (hA : (Aᴴ * A).PosDef) : (rayleighProjMat A).IsHermitian := by
  rw [rayleighProjMat_def, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hA.inv.isHermitian.eq, Matrix.mul_assoc]

theorem rayleighProjMat_idempotent {K N : ℕ} {A : Matrix (Fin K) (Fin N) ℂ}
    (hA : (Aᴴ * A).PosDef) : rayleighProjMat A * rayleighProjMat A = rayleighProjMat A := by
  have hmul : (Aᴴ * A)⁻¹ * (Aᴴ * A) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  rw [rayleighProjMat_def]
  calc A * (Aᴴ * A)⁻¹ * Aᴴ * (A * (Aᴴ * A)⁻¹ * Aᴴ)
      = A * ((Aᴴ * A)⁻¹ * (Aᴴ * A)) * (Aᴴ * A)⁻¹ * Aᴴ := by simp only [Matrix.mul_assoc]
    _ = A * (Aᴴ * A)⁻¹ * Aᴴ := by rw [hmul, Matrix.mul_one]

theorem rayleighProjMat_posSemidef {K N : ℕ} {A : Matrix (Fin K) (Fin N) ℂ}
    (hA : (Aᴴ * A).PosDef) : (rayleighProjMat A).PosSemidef := by
  rw [rayleighProjMat_def]; exact hA.inv.posSemidef.mul_mul_conjTranspose_same A

theorem rayleighProjOrthoMat_isHermitian {K N : ℕ} {A : Matrix (Fin K) (Fin N) ℂ}
    (hA : (Aᴴ * A).PosDef) : (rayleighProjOrthoMat A).IsHermitian := by
  rw [rayleighProjOrthoMat_def]; exact Matrix.isHermitian_one.sub (rayleighProjMat_isHermitian hA)

theorem rayleighProjOrthoMat_idempotent {K N : ℕ} {A : Matrix (Fin K) (Fin N) ℂ}
    (hA : (Aᴴ * A).PosDef) :
    rayleighProjOrthoMat A * rayleighProjOrthoMat A = rayleighProjOrthoMat A := by
  rw [rayleighProjOrthoMat_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, rayleighProjMat_idempotent hA]
  abel

theorem rayleighProjOrthoMat_posSemidef {K N : ℕ} {A : Matrix (Fin K) (Fin N) ℂ}
    (hA : (Aᴴ * A).PosDef) : (rayleighProjOrthoMat A).PosSemidef := by
  rw [show rayleighProjOrthoMat A = (rayleighProjOrthoMat A)ᴴ * rayleighProjOrthoMat A from by
    rw [(rayleighProjOrthoMat_isHermitian hA).eq, rayleighProjOrthoMat_idempotent hA]]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem rayleighProjMat_mul_self {K N : ℕ} {A : Matrix (Fin K) (Fin N) ℂ}
    (hA : (Aᴴ * A).PosDef) : rayleighProjMat A * A = A := by
  have hmul : (Aᴴ * A)⁻¹ * (Aᴴ * A) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  rw [rayleighProjMat_def, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (Aᴴ * A)⁻¹,
    Matrix.mul_assoc (Aᴴ * A)⁻¹ Aᴴ A, hmul, Matrix.mul_one]

theorem rayleighProjOrthoMat_mul_self {K N : ℕ} {A : Matrix (Fin K) (Fin N) ℂ}
    (hA : (Aᴴ * A).PosDef) : rayleighProjOrthoMat A * A = 0 := by
  rw [rayleighProjOrthoMat_def, Matrix.sub_mul, Matrix.one_mul, rayleighProjMat_mul_self hA,
    sub_self]

theorem conjTranspose_mul_rayleighProjOrthoMat {K N : ℕ} {A : Matrix (Fin K) (Fin N) ℂ}
    (hA : (Aᴴ * A).PosDef) : Aᴴ * rayleighProjOrthoMat A = 0 := by
  have h := congrArg Matrix.conjTranspose (rayleighProjOrthoMat_mul_self hA)
  rwa [Matrix.conjTranspose_mul, (rayleighProjOrthoMat_isHermitian hA).eq,
    Matrix.conjTranspose_zero] at h

theorem rayleighProjMat_trace {K N : ℕ} {A : Matrix (Fin K) (Fin N) ℂ}
    (hA : (Aᴴ * A).PosDef) : (rayleighProjMat A).trace = (N : ℂ) := by
  have hmul : (Aᴴ * A) * (Aᴴ * A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  rw [rayleighProjMat_def, Matrix.trace_mul_cycle, hmul, Matrix.trace_one, Fintype.card_fin]

theorem rayleighProjOrthoMat_trace {K N : ℕ} {A : Matrix (Fin K) (Fin N) ℂ}
    (hA : (Aᴴ * A).PosDef) (hNK : N ≤ K) :
    (rayleighProjOrthoMat A).trace = ((K - N : ℕ) : ℂ) := by
  rw [rayleighProjOrthoMat_def, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
    rayleighProjMat_trace hA, Nat.cast_sub hNK]

/-- Unitary left-multiplication invariance on `properComplexGaussianMeasure 0 1`. -/
private theorem map_leftMul_properComplexGaussianMeasure {K N : ℕ}
    (U : Matrix (Fin K) (Fin K) ℂ) (hU : U * Uᴴ = 1) :
    (properComplexGaussianMeasure (ι := Fin K × Fin N) 0 1).map
      (fun z (p : Fin K × Fin N) ↦ ∑ k' : Fin K, U p.1 k' * z (k', p.2)) =
      properComplexGaussianMeasure 0 1 := by
  let L : Matrix (Fin K × Fin N) (Fin K × Fin N) ℂ :=
    Matrix.of fun p q ↦ if p.2 = q.2 then U p.1 q.1 else 0
  have hLmul : ∀ z : Fin K × Fin N → ℂ, L *ᵥ z = fun p ↦ ∑ k' : Fin K, U p.1 k' * z (k', p.2) := by
    intro z; ext p
    simp only [Matrix.mulVec, dotProduct, L, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single p.2 (fun n _ hn ↦ by simp [Ne.symm hn]) (by simp)]
    simp
  have hLL : L * 1 * Lᴴ = 1 := by
    rw [Matrix.mul_one]; ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, L, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.ext_iff]
    rw [Finset.sum_comm, Finset.sum_eq_single p.2 (fun n _ hn ↦ by simp [Ne.symm hn]) (by simp)]
    by_cases hpq : p.2 = q.2
    · have hUeq := congrFun (congrFun hU p.1) q.1
      simpa [hpq, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hUeq
    · simp [hpq, Ne.symm hpq]
  have hmap := map_affine_properComplexGaussianMeasure (0 : Fin K × Fin N → ℂ)
    Matrix.PosSemidef.one L 0
  rw [Matrix.mulVec_zero, add_zero, hLL] at hmap
  simpa [hLmul] using hmap

/-- Unitary equivariance of `F : Matrix (Fin K) (Fin N) ℂ → Matrix (Fin K) (Fin K) ℂ` forces
`𝔼[F(A)] = (𝔼[tr(F(A))] / K) • I`. -/
private theorem matrixExpectation_eq_trace_div_smul_one {K N : ℕ} (hK : 0 < K)
    (F : Matrix (Fin K) (Fin N) ℂ → Matrix (Fin K) (Fin K) ℂ)
    (hInt : ∀ i j, Integrable (fun z : Fin K × Fin N → ℂ ↦ F (unflattenMat z) i j)
      (properComplexGaussianMeasure 0 1))
    (hEquiv : ∀ (U : Matrix (Fin K) (Fin K) ℂ), U * Uᴴ = 1 → Uᴴ * U = 1 →
      ∀ A, F (U * A) = U * F A * Uᴴ) :
    matrixExpectation (properComplexGaussianMeasure (ι := Fin K × Fin N) 0 1)
      (fun z ↦ F (unflattenMat z)) =
      ((∫ z, (F (unflattenMat z)).trace ∂properComplexGaussianMeasure 0 1) / (K : ℂ)) •
        (1 : Matrix (Fin K) (Fin K) ℂ) := by
  let ν := properComplexGaussianMeasure (ι := Fin K × Fin N) 0 1
  have hUnitary_int : ∀ (U : Matrix (Fin K) (Fin K) ℂ), U * Uᴴ = 1 → Uᴴ * U = 1 →
      ∀ i j, ∫ z, (U * F (unflattenMat z) * Uᴴ) i j ∂ν = ∫ z, F (unflattenMat z) i j ∂ν := by
    intro U hUU hU'U i j
    let T : (Fin K × Fin N → ℂ) → (Fin K × Fin N → ℂ) :=
      fun z p ↦ ∑ k' : Fin K, U p.1 k' * z (k', p.2)
    have hTmeas : Measurable T := Measurable.of_eval fun p ↦
      Finset.measurable_sum _ fun k' _ ↦ measurable_const.mul (measurable_pi_apply (k', p.2))
    have hTmat : ∀ z, unflattenMat (T z) = U * unflattenMat z := fun z ↦ by
      ext k n; simp [unflattenMat, T, Matrix.mul_apply]
    have hmap : ν.map T = ν := map_leftMul_properComplexGaussianMeasure U hUU
    have hm : AEStronglyMeasurable (fun z ↦ F (unflattenMat z) i j) (ν.map T) := by
      rw [hmap]; exact (hInt i j).aestronglyMeasurable
    have h1 := integral_map hTmeas.aemeasurable hm
    rw [hmap] at h1
    rw [h1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦
      congrArg (fun M : Matrix (Fin K) (Fin K) ℂ ↦ M i j)
        (by rw [hTmat z, hEquiv U hUU hU'U]))
  have hoff : ∀ i j : Fin K, i ≠ j → ∫ z, F (unflattenMat z) i j ∂ν = 0 := by
    intro i j hij
    let D : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal fun r ↦ if r = i then (-1 : ℂ) else 1
    have hDh : Dᴴ = D := by
      rw [Matrix.diagonal_conjTranspose]; congr 1; ext r; by_cases hri : r = i <;> simp [hri]
    have hDmul : D * D = 1 := by
      ext r c; rw [Matrix.diagonal_mul_diagonal]
      by_cases hrc : r = c
      · subst hrc; by_cases hri : r = i <;> simp [hri]
      · simp [hrc]
    have hDentry : ∀ B : Matrix (Fin K) (Fin K) ℂ, (D * B * Dᴴ) i j = - B i j := fun B ↦ by
      rw [hDh]; simp [D, Matrix.mul_diagonal, Matrix.diagonal_mul, Ne.symm hij]
    have hEq := hUnitary_int D (by rw [hDh, hDmul]) (by rw [hDh, hDmul]) i j
    simp_rw [hDentry, integral_neg] at hEq
    have h2 : (2 : ℂ) * ∫ z, F (unflattenMat z) i j ∂ν = 0 := by linear_combination -hEq
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hdiag : ∀ i j : Fin K,
      ∫ z, F (unflattenMat z) i i ∂ν = ∫ z, F (unflattenMat z) j j ∂ν := by
    intro i j
    let σ := Equiv.swap i j
    let U : Matrix (Fin K) (Fin K) ℂ := Matrix.of fun r c ↦ if r = σ c then 1 else 0
    have hU1 : U * Uᴴ = 1 := by
      ext r c
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ.symm c)
        (fun k _ hk ↦ by simp [show c ≠ σ k from fun h ↦ hk (σ.injective (by simp [h]))])
        (by simp)]
      simp
    have hU2 : Uᴴ * U = 1 := by
      ext r c
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ c) (fun k _ hk ↦ by simp [hk]) (by simp)]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [hrc, Ne.symm hrc, σ.injective.eq_iff]
    have hUentry : ∀ B : Matrix (Fin K) (Fin K) ℂ, (U * B * Uᴴ) i i = B j j := fun B ↦ by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply]
      have hne : ∀ k, k ≠ j → i ≠ σ k := fun k hk h ↦ hk (σ.injective (by simpa [σ] using h.symm))
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hne k hk]) (by simp),
        Finset.sum_eq_single j (fun k _ hk ↦ by simp [hne k hk]) (by simp)]
      simp [σ]
    have hEq := hUnitary_int U hU1 hU2 i i
    simp_rw [hUentry] at hEq; exact hEq.symm
  let k0 : Fin K := ⟨0, hK⟩
  let c : ℂ := ∫ z, F (unflattenMat z) k0 k0 ∂ν
  have htr : ∫ z, (F (unflattenMat z)).trace ∂ν = (K : ℂ) * c := by
    change ∫ z, ∑ i : Fin K, F (unflattenMat z) i i ∂ν = (K : ℂ) * c
    rw [integral_finsetSum _ (fun i _ ↦ hInt i i), Finset.sum_congr rfl fun i _ ↦ hdiag i k0]
    simp [c]
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [matrixExpectation_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one]
    change ∫ z, F (unflattenMat z) i i ∂ν = (∫ z, (F (unflattenMat z)).trace ∂ν) / (K : ℂ)
    rw [htr, mul_div_cancel_left₀ c hK0]; exact hdiag i k0
  · simp only [matrixExpectation_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
      mul_zero]
    exact hoff i j hij

/-- Measurability of matrix inverse on `Matrix (Fin n) (Fin n) ℂ`. -/
private theorem measurable_matrix_inv {n : ℕ} :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M⁻¹) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  rw [show (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M⁻¹ i j) = fun M ↦ (M.det)⁻¹ * M.adjugate i j from by
    ext M; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]]
  have hdet : Measurable fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.det :=
    (continuous_id : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M)).matrix_det.measurable
  refine hdet.inv.mul ?_
  have hcont : Continuous fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.adjugate i j := by
    simp only [Matrix.adjugate_apply]
    refine Continuous.matrix_det (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
    by_cases h : r = j
    · subst h; simp only [Matrix.updateRow_self]; exact continuous_const
    · simp only [Matrix.updateRow_ne h]; exact (continuous_apply c).comp (continuous_apply r)
  exact hcont.measurable

private theorem measurable_matrix_mul {a b c : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → Matrix (Fin a) (Fin b) ℂ} {g : α → Matrix (Fin b) (Fin c) ℂ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ f x * g x) :=
  Measurable.of_eval_matrix _ fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ ↦
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hf)).mul
        ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hg))

private theorem measurable_rayleighProjMat {K N : ℕ} :
    Measurable (rayleighProjMat (K := K) (N := N)) :=
  measurable_matrix_mul (measurable_matrix_mul measurable_id
    (measurable_matrix_inv.comp (measurable_matrix_mul measurable_conjTranspose_mat measurable_id)))
    measurable_conjTranspose_mat

/-- Exact first projection moment `𝔼[H_l (H_lᴴ H_l)⁻¹ H_lᴴ] = (N / K) I_K`. -/
theorem matrixExpectation_projMat_eq {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
    {μ : Measure Ω} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (hH : HasStandardRayleighLaw μ H) (hNK : N < K) (l : Fin L) :
    matrixExpectation μ (fun ω ↦ rayleighProjMat (H l ω)) =
      ((N : ℂ) / (K : ℂ)) • (1 : Matrix (Fin K) (Fin K) ℂ) := by
  have hK : 0 < K := Nat.zero_lt_of_lt hNK
  let ν := properComplexGaussianMeasure (ι := Fin K × Fin N) 0 1
  have hblock := hasLaw_block_of_hasStandardRayleighLaw hH l
  have hae_pd := ae_posDef_unflattenMat (K := K) (N := N) (Nat.le_of_lt hNK)
  have hInt : ∀ i j, Integrable (fun z ↦ rayleighProjMat (unflattenMat z) i j) ν := fun i j ↦
    Integrable.of_bound
      ((measurable_pi_apply j |>.comp (measurable_pi_apply i |>.comp
        (measurable_rayleighProjMat.comp measurable_unflattenMat))).aestronglyMeasurable) 1
      (by filter_upwards [hae_pd] with z hz
          exact norm_apply_of_posSemidef_of_one_sub_posSemidef
            (rayleighProjMat_posSemidef hz) (rayleighProjOrthoMat_posSemidef hz) i j)
  have hEquiv : ∀ (U : Matrix (Fin K) (Fin K) ℂ), U * Uᴴ = 1 → Uᴴ * U = 1 →
      ∀ A : Matrix (Fin K) (Fin N) ℂ, rayleighProjMat (U * A) = U * rayleighProjMat A * Uᴴ := by
    intro U _ hU'U A
    rw [rayleighProjMat_def, rayleighProjMat_def, Matrix.conjTranspose_mul,
      show Aᴴ * Uᴴ * (U * A) = Aᴴ * A from by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul]]
    simp only [Matrix.mul_assoc]
  have hlaw_eq : matrixExpectation μ (fun ω ↦ rayleighProjMat (H l ω)) =
      matrixExpectation ν (fun z ↦ rayleighProjMat (unflattenMat z)) := by
    ext i j; simp only [matrixExpectation_apply]
    have hm : AEStronglyMeasurable (fun z ↦ rayleighProjMat (unflattenMat z) i j)
        (μ.map fun ω p ↦ H l ω p.1 p.2) := by
      rw [hblock.map_eq]; exact (hInt i j).aestronglyMeasurable
    have h1 := integral_map hblock.aemeasurable hm
    rw [hblock.map_eq] at h1; exact h1.symm
  rw [hlaw_eq, matrixExpectation_eq_trace_div_smul_one hK rayleighProjMat hInt hEquiv]
  have htr : ∫ z, (rayleighProjMat (unflattenMat z)).trace ∂ν = (N : ℂ) := by
    rw [integral_congr_ae (by filter_upwards [hae_pd] with z hz; exact rayleighProjMat_trace hz),
      integral_const, probReal_univ, one_smul]
  rw [htr]

/-- Complementary orthogonal projection moment `𝔼[I - H_l (H_lᴴ H_l)⁻¹ H_lᴴ] = (1 - N / K) I_K`. -/
theorem matrixExpectation_projOrthoMat_eq {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
    {μ : Measure Ω} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (hH : HasStandardRayleighLaw μ H) (hNK : N < K) (l : Fin L) :
    matrixExpectation μ (fun ω ↦ rayleighProjOrthoMat (H l ω)) =
      (1 - (N : ℂ) / (K : ℂ)) • (1 : Matrix (Fin K) (Fin K) ℂ) := by
  have _ := isProbabilityMeasure_of_hasStandardRayleighLaw hH
  have hproj := matrixExpectation_projMat_eq hH hNK l
  have hInt : ∀ i j, Integrable (fun ω ↦ rayleighProjMat (H l ω) i j) μ := fun i j ↦
    Integrable.of_bound
      (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        (measurable_rayleighProjMat.comp (hH.1 l)))).aestronglyMeasurable) 1
      (by filter_upwards [ae_posDef_conjTranspose_mul_self_of_lt hH hNK l] with ω hω
          exact norm_apply_of_posSemidef_of_one_sub_posSemidef
            (rayleighProjMat_posSemidef hω) (rayleighProjOrthoMat_posSemidef hω) i j)
  ext i j
  have hEntry := congrFun (congrFun hproj i) j
  simp only [matrixExpectation_apply, rayleighProjOrthoMat_def, Matrix.sub_apply] at hEntry ⊢
  rw [integral_sub (integrable_const _) (hInt i j), integral_const, probReal_univ, one_smul,
    hEntry]
  by_cases hij : i = j
  · subst hij; simp [Matrix.one_apply_eq]
  · simp [Matrix.one_apply_ne hij]

/-! ### 4. Inverse-Squared Gram Projection Moment (`ms.tex:651`) -/

/-- Step 1 (Schur complement): isolating column `n` from `A : Matrix (Fin K) (Fin (M + 1)) ℂ`
with `(Aᴴ * A).PosDef` yields `((Aᴴ * A)⁻¹ n n).re = (star h ⬝ᵥ P_perp *ᵥ h).re⁻¹`. -/
private theorem re_gramInv_diag_eq_inv_quad {K M : ℕ} {A : Matrix (Fin K) (Fin (M + 1)) ℂ}
    (hA : (Aᴴ * A).PosDef) (n : Fin (M + 1)) :
    let B : Matrix (Fin K) (Fin M) ℂ := A.submatrix id n.succAbove
    let h : Fin K → ℂ := fun k ↦ A k n
    ((Aᴴ * A)⁻¹ n n).re = (star h ⬝ᵥ (rayleighProjOrthoMat B *ᵥ h)).re⁻¹ := by
  intro B h
  have hB : (Bᴴ * B).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_conjTranspose_mul_self B, fun x hx ↦ ?_⟩
    let y : Fin (M + 1) → ℂ := Fin.insertNth n 0 x
    have hy0 : y ≠ 0 := fun hy ↦ hx (funext fun m ↦ by simpa [y] using congrFun hy (n.succAbove m))
    have hBy : B *ᵥ x = A *ᵥ y := by
      ext k; simp only [Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_succAbove _ n]; simp [y, B]
    rw [star_dotProduct_conjTranspose_mul_self, hBy, ← star_dotProduct_conjTranspose_mul_self]
    exact hA.dotProduct_mulVec_pos hy0
  let P_perp := rayleighProjOrthoMat B
  let d : ℂ := star h ⬝ᵥ (P_perp *ᵥ h)
  have hd_eq : d = ∑ k : Fin K, ((‖(P_perp *ᵥ h) k‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : P_perp = P_perpᴴ * P_perp := by
      rw [(rayleighProjOrthoMat_isHermitian hB).eq, rayleighProjOrthoMat_idempotent hB]
    have h2 : d = star (P_perp *ᵥ h) ⬝ᵥ (P_perp *ᵥ h) := by
      dsimp only [d]; conv_lhs => rw [h1]
      exact star_dotProduct_conjTranspose_mul_self P_perp h
    rw [h2]; simp only [dotProduct, _root_.Pi.star_apply]
    exact Finset.sum_congr rfl fun k _ ↦ star_mul_self_eq_norm_sq _
  have hP_mul : P_perp *ᵥ h = h - B *ᵥ ((Bᴴ * B)⁻¹ *ᵥ (Bᴴ *ᵥ h)) := by
    rw [show P_perp = 1 - B * (Bᴴ * B)⁻¹ * Bᴴ from rfl, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hPh_ne : P_perp *ᵥ h ≠ 0 := by
    intro h0
    let w : Fin M → ℂ := -((Bᴴ * B)⁻¹ *ᵥ (Bᴴ *ᵥ h))
    let y : Fin (M + 1) → ℂ := Fin.insertNth n 1 w
    have hy0 : y ≠ 0 := fun hy ↦ by have := congrFun hy n; simp [y] at this
    have hAy : A *ᵥ y = 0 := by
      ext k
      have hk := congrFun h0 k; rw [hP_mul, Pi.sub_apply] at hk
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [Fin.sum_univ_succAbove _ n]
      simp only [y, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_one]
      have hBterm : ∑ m : Fin M, A k (n.succAbove m) * w m =
          -(B *ᵥ ((Bᴴ * B)⁻¹ *ᵥ (Bᴴ *ᵥ h))) k := by
        simp only [w, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, Matrix.mulVec, dotProduct,
          B, Matrix.submatrix_apply, id_eq]
      rw [hBterm, ← sub_eq_add_neg]; exact hk
    have h1 := hA.dotProduct_mulVec_pos hy0
    rw [← Matrix.mulVec_mulVec, hAy, Matrix.mulVec_zero, dotProduct_zero] at h1
    exact lt_irrefl _ h1
  have hd_re_pos : 0 < d.re := by
    rw [hd_eq, ← Complex.ofReal_sum, Complex.ofReal_re]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hPh_ne
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨k, Finset.mem_univ k, sq_pos_of_pos (norm_pos_iff.mpr hk)⟩
  have hd_real : d = (d.re : ℂ) := by rw [hd_eq, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hd_ne : d ≠ 0 := by rw [hd_real]; exact Complex.ofReal_ne_zero.mpr hd_re_pos.ne'
  let w0 : Fin M → ℂ := (Bᴴ * B)⁻¹ *ᵥ (Bᴴ *ᵥ h)
  let u : Fin M → ℂ := -(d⁻¹ • w0)
  let v : Fin (M + 1) → ℂ := Fin.insertNth n d⁻¹ u
  have hAv : A *ᵥ v = d⁻¹ • (P_perp *ᵥ h) := by
    ext k
    rw [hP_mul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub]
    simp only [Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_succAbove _ n]
    simp only [v, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have hBterm : ∑ m : Fin M, A k (n.succAbove m) * u m = -(d⁻¹ * (B *ᵥ w0) k) := by
      simp only [u, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
      congr 1
      change ∑ m : Fin M, B k m * (d⁻¹ * w0 m) = d⁻¹ * ∑ m : Fin M, B k m * w0 m
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ mul_left_comm _ _ _
    rw [hBterm]
    change h k * d⁻¹ + -(d⁻¹ * (B *ᵥ w0) k) = d⁻¹ * h k - d⁻¹ * (B *ᵥ w0) k
    ring
  have hAAv : (Aᴴ * A) *ᵥ v = Pi.single n 1 := by
    rw [← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul]
    ext j
    refine Fin.succAboveCases n ?_ (fun m ↦ ?_) j
    · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
      rw [show (Aᴴ *ᵥ (P_perp *ᵥ h)) n = d from by simp [Matrix.mulVec, dotProduct, d, h],
        inv_mul_cancel₀ hd_ne]
    · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Fin.succAbove_ne n m)]
      rw [show (Aᴴ *ᵥ (P_perp *ᵥ h)) (n.succAbove m) = (Bᴴ *ᵥ (P_perp *ᵥ h)) m from by
          simp [Matrix.mulVec, dotProduct, B],
        Matrix.mulVec_mulVec, conjTranspose_mul_rayleighProjOrthoMat hB,
        Matrix.zero_mulVec, Pi.zero_apply, mul_zero]
  have hv_eq : v = (Aᴴ * A)⁻¹ *ᵥ Pi.single n 1 := by
    have h1 := congrArg (fun w ↦ (Aᴴ * A)⁻¹ *ᵥ w) hAAv
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit), Matrix.one_mulVec] at h1
  have hdiag : (Aᴴ * A)⁻¹ n n = d⁻¹ := by
    simpa [v, Matrix.mulVec_single] using (congrFun hv_eq n).symm
  rw [hdiag, hd_real, ← Complex.ofReal_inv, Complex.ofReal_re]

/-- Step 2a: Integral `∫⁻ s in Ioi 0, ENNReal.ofReal (((1 + s) ^ (m + 1))⁻¹) = ENNReal.ofReal (m⁻¹)`
for `1 ≤ m`. -/
private theorem setLIntegral_inv_one_add_pow {m : ℕ} (hm : 1 ≤ m) :
    ∫⁻ s : ℝ in Set.Ioi (0 : ℝ), ENNReal.ofReal (((1 + s) ^ (m + 1))⁻¹) =
      ENNReal.ofReal ((m : ℝ)⁻¹) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hUnion : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioc (0 : ℝ) (n : ℝ) := by
    ext x; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_ge x; ⟨n, hx, hn⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ Set.Ioc (0 : ℝ) (n : ℝ)) := fun a b ↦
    ⟨max a b, Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr (le_max_left a b)),
      Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr (le_max_right a b))⟩
  rw [hUnion, setLIntegral_iUnion_of_directed _ hdir]
  have hstep : ∀ n : ℕ,
      ∫⁻ s : ℝ in Set.Ioc (0 : ℝ) (n : ℝ), ENNReal.ofReal (((1 + s) ^ (m + 1))⁻¹) =
        ENNReal.ofReal ((m : ℝ)⁻¹ - ((m : ℝ) * (1 + (n : ℝ)) ^ m)⁻¹) := by
    intro n
    let f : ℝ → ℝ := fun s ↦ -((m : ℝ) * (1 + s) ^ m)⁻¹
    let f' : ℝ → ℝ := fun s ↦ ((1 + s) ^ (m + 1))⁻¹
    have hcont : ContinuousOn f' (Set.uIcc 0 (n : ℝ)) :=
      ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun s hs ↦ by
        rw [Set.uIcc_of_le (Nat.cast_nonneg n)] at hs
        exact pow_ne_zero _ (by linarith [hs.1] : (0 : ℝ) < 1 + s).ne'
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (n : ℝ), HasDerivAt f (f' s) s := by
      intro s hs
      rw [Set.uIcc_of_le (Nat.cast_nonneg n)] at hs
      have hs1 : 0 < 1 + s := by linarith [hs.1]
      have hlin := (hasDerivAt_id s).const_add (1 : ℝ)
      have hpow := (hasDerivAt_pow m (1 + s)).comp s hlin
      have hne1 : 1 + s ≠ 0 := hs1.ne'
      have hne2 : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hneg := ((hpow.const_mul (m : ℝ)).inv (mul_ne_zero hne2 (pow_ne_zero _ hne1))).neg
      convert hneg using 1
      · ext y; simp [f]
      · change ((1 + s) ^ (m + 1))⁻¹ =
          -(-((m : ℝ) * ((m : ℝ) * (1 + s) ^ (m - 1) * 1)) / ((m : ℝ) * (1 + s) ^ m) ^ 2)
        field_simp
        rw [← pow_add, ← pow_mul, show m + 1 + (m - 1) = m * 2 from by omega]
    have hint : IntervalIntegrable f' volume 0 (n : ℝ) := hcont.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg n)] at hftc
    have hnn : ∀ s ∈ Set.Ioc (0 : ℝ) (n : ℝ), 0 ≤ f' s := fun s hs ↦ by
      have : 0 < 1 + s := by linarith [hs.1]
      dsimp only [f']; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)).mp hint)
      (ae_restrict_of_forall_mem measurableSet_Ioc hnn), hftc]
    simp [f, add_comm, sub_eq_add_neg]
  simp_rw [hstep]
  apply le_antisymm
  · refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ ((m : ℝ) * (1 + (n : ℝ)) ^ m)⁻¹ := by positivity
    linarith
  · have htend : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((m : ℝ)⁻¹ - ((m : ℝ) * (1 + (n : ℝ)) ^ m)⁻¹))
        atTop (𝓝 (ENNReal.ofReal ((m : ℝ)⁻¹))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have htail : Tendsto (fun n : ℕ ↦ ((m : ℝ) * (1 + (n : ℝ)) ^ m)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop hm_pos
          ((tendsto_pow_atTop (by omega : m ≠ 0)).comp
            (tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop)))
      simpa using tendsto_const_nhds.sub htail
    exact le_of_tendsto htend (Filter.Eventually.of_forall fun n ↦
      le_iSup (fun i : ℕ ↦ ENNReal.ofReal ((m : ℝ)⁻¹ - ((m : ℝ) * (1 + (i : ℝ)) ^ m)⁻¹)) n)

/-- Step 2b: Laplace identity `∫⁻ w, ENNReal.ofReal (exp (-s * ∑ k ∈ S₁, ‖w k‖²)) ∂ν =
ENNReal.ofReal (((1 + s) ^ S₁.card)⁻¹)` for `s > 0`. -/
private theorem lintegral_exp_neg_mul_sum_norm_sq {K : ℕ} (S₁ : Finset (Fin K)) {s : ℝ}
    (hs : 0 < s) :
    ∫⁻ w : Fin K → ℂ, ENNReal.ofReal (Real.exp (-s * ∑ k ∈ S₁, ‖w k‖ ^ 2))
      ∂properComplexGaussianMeasure 0 1 = ENNReal.ofReal (((1 + s) ^ S₁.card)⁻¹) := by
  have hs1 : 0 < 1 + s := by linarith
  let d : Fin K → ℝ := fun k ↦ if k ∈ S₁ then (1 + s)⁻¹ else 1
  have hd_pos : ∀ k, 0 < d k := fun k ↦ by dsimp only [d]; split_ifs <;> positivity
  let D : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal fun k ↦ (d k : ℂ)
  have hDpd : D.PosDef := Matrix.posDef_diagonal_iff.mpr fun k ↦ Complex.pos_iff.mpr ⟨hd_pos k, rfl⟩
  have hDinv : D⁻¹ = Matrix.diagonal fun k ↦ ((d k)⁻¹ : ℂ) :=
    Matrix.inv_eq_right_inv (by
      ext i j; by_cases hij : i = j
      · subst hij; simp [D, Complex.ofReal_ne_zero.mpr (hd_pos i).ne']
      · simp [D, hij])
  have hDdet : D.det.re = ((1 + s) ^ S₁.card)⁻¹ := by
    rw [Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
    have hprod : ∏ k : Fin K, d k = ∏ k ∈ S₁, (1 + s)⁻¹ := by
      rw [← Finset.prod_subset (Finset.subset_univ S₁)]
      · exact Finset.prod_congr rfl fun k hk ↦ by simp [d, hk]
      · intro k _ hk; simp [d, hk]
    rw [hprod, Finset.prod_const, inv_pow]
  have hquad : ∀ w : Fin K → ℂ,
      (star w ⬝ᵥ D⁻¹ *ᵥ w).re = (∑ k : Fin K, ‖w k‖ ^ 2) + s * ∑ k ∈ S₁, ‖w k‖ ^ 2 := by
    intro w
    have h1 : star w ⬝ᵥ D⁻¹ *ᵥ w = ∑ k : Fin K, (((d k)⁻¹ * ‖w k‖ ^ 2 : ℝ) : ℂ) := by
      simp only [hDinv, dotProduct, Matrix.mulVec_diagonal, _root_.Pi.star_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_left_comm, star_mul_self_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_inv]
    rw [h1, ← Complex.ofReal_sum, Complex.ofReal_re]
    have hsplit : ∀ k : Fin K, (d k)⁻¹ * ‖w k‖ ^ 2 =
        ‖w k‖ ^ 2 + (if k ∈ S₁ then s * ‖w k‖ ^ 2 else 0) := fun k ↦ by
      by_cases hk : k ∈ S₁
      · simp [d, hk]; ring
      · simp [d, hk]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.mul_sum]
  rw [properComplexGaussianMeasure_eq_withDensity 0 Matrix.PosDef.one,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_properComplexGaussianPDF 0 1)
      ((Continuous.measurable (by fun_prop)).ennreal_ofReal)]
  have hpt : ∀ w : Fin K → ℂ,
      properComplexGaussianPDF 0 1 w *
          ENNReal.ofReal (Real.exp (-s * ∑ k ∈ S₁, ‖w k‖ ^ 2)) =
        ENNReal.ofReal (((1 + s) ^ S₁.card)⁻¹) * properComplexGaussianPDF 0 D w := by
    intro w
    rw [properComplexGaussianPDF_eq_ofReal, properComplexGaussianPDF_eq_ofReal]
    dsimp only
    rw [← ENNReal.ofReal_mul (properComplexGaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [properComplexGaussianPDFReal_of_posDef 0 w Matrix.PosDef.one,
      properComplexGaussianPDFReal_of_posDef 0 w hDpd, sub_zero, inv_one, Matrix.one_mulVec,
      Matrix.det_one, Complex.one_re, mul_one, hDdet, hquad w]
    have h1 : (star w ⬝ᵥ w).re = ∑ k : Fin K, ‖w k‖ ^ 2 := by
      have : star w ⬝ᵥ w = ∑ k : Fin K, ((‖w k‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, _root_.Pi.star_apply]
        exact Finset.sum_congr rfl fun k _ ↦ star_mul_self_eq_norm_sq _
      rw [this, ← Complex.ofReal_sum, Complex.ofReal_re]
    rw [h1, show -((∑ k : Fin K, ‖w k‖ ^ 2) + s * ∑ k ∈ S₁, ‖w k‖ ^ 2) =
      -(∑ k : Fin K, ‖w k‖ ^ 2) + -s * ∑ k ∈ S₁, ‖w k‖ ^ 2 from by ring, Real.exp_add]
    have hpi : (0 : ℝ) < Real.pi ^ Fintype.card (Fin K) := by positivity
    have hpow : (0 : ℝ) < (1 + s) ^ S₁.card := by positivity
    field_simp
  refine (lintegral_congr hpt).trans ?_
  rw [lintegral_const_mul _ (measurable_properComplexGaussianPDF 0 D),
    lintegral_properComplexGaussianPDF_eq_one 0 hDpd, mul_one]

/-- Step 2c: For any subset `S₁ ⊆ Fin K` of cardinality `r ≥ 2`,
`∫⁻ w, ENNReal.ofReal ((∑ k ∈ S₁, ‖w k‖²)⁻¹) ∂ν_K = ENNReal.ofReal ((r - 1)⁻¹)`. -/
private theorem lintegral_inv_sum_norm_sq {K : ℕ} (S₁ : Finset (Fin K)) (hS : 2 ≤ S₁.card) :
    ∫⁻ w : Fin K → ℂ, ENNReal.ofReal ((∑ k ∈ S₁, ‖w k‖ ^ 2)⁻¹)
      ∂properComplexGaussianMeasure 0 1 = ENNReal.ofReal (((S₁.card - 1 : ℕ) : ℝ)⁻¹) := by
  let ν := properComplexGaussianMeasure (ι := Fin K) 0 1
  obtain ⟨k0, hk0⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
  have hae_pos : ∀ᵐ w ∂ν, 0 < ∑ k ∈ S₁, ‖w k‖ ^ 2 := by
    let V : Submodule ℝ (Fin K → ℂ) :=
      { carrier := { w | w k0 = 0 }
        add_mem' := fun {a b} ha hb ↦ by
          change a k0 + b k0 = 0; rw [Set.mem_ofPred_eq.mp ha, Set.mem_ofPred_eq.mp hb, add_zero]
        zero_mem' := rfl
        smul_mem' := fun c {x} ha ↦ by
          change (c : ℂ) * x k0 = 0; rw [Set.mem_ofPred_eq.mp ha, mul_zero] }
    have hVne : V ≠ ⊤ := fun htop ↦ by
      have hmem : (Pi.single k0 (1 : ℂ)) ∈ V := by rw [htop]; trivial
      have h0 : (Pi.single k0 (1 : ℂ) : Fin K → ℂ) k0 = 0 := hmem
      rw [Pi.single_eq_same] at h0; exact one_ne_zero h0
    have hnu : ν (V : Set (Fin K → ℂ)) = 0 := by
      rw [show ν = volume.withDensity (properComplexGaussianPDF 0 1) from
        properComplexGaussianMeasure_eq_withDensity 0 Matrix.PosDef.one]
      exact (withDensity_absolutelyContinuous volume _) (Measure.addHaar_submodule volume V hVne)
    have hne0 : ∀ᵐ w ∂ν, w k0 ≠ 0 := by rw [ae_iff]; simpa [V] using hnu
    filter_upwards [hne0] with w hw
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨k0, hk0, sq_pos_of_pos (norm_pos_iff.mpr hw)⟩
  have hlaplace : ∀ᵐ w ∂ν,
      ENNReal.ofReal ((∑ k ∈ S₁, ‖w k‖ ^ 2)⁻¹) =
        ∫⁻ s : ℝ in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * ∑ k ∈ S₁, ‖w k‖ ^ 2)) := by
    filter_upwards [hae_pos] with w hw
    let a := ∑ k ∈ S₁, ‖w k‖ ^ 2
    have hval := integral_exp_mul_Ioi (neg_lt_zero.mpr hw) 0
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] at hval
    change ENNReal.ofReal a⁻¹ = ∫⁻ s : ℝ in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * a))
    simp_rw [show ∀ s : ℝ, -s * a = -a * s from fun s ↦ by ring]
    rw [← hval, ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw) 0)
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  rw [lintegral_congr_ae hlaplace,
    lintegral_lintegral_swap ((Continuous.measurable (by fun_prop)).ennreal_ofReal).aemeasurable]
  rw [lintegral_congr_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact lintegral_exp_neg_mul_sum_norm_sq S₁ hs)]
  conv_lhs => rw [(Nat.sub_add_cancel (by omega : 1 ≤ S₁.card)).symm]
  exact setLIntegral_inv_one_add_pow (by omega)

/-- Step 2d: For any orthogonal projection `P : Matrix (Fin K) (Fin K) ℂ` of rank `r ≥ 2`,
`∫⁻ h, ENNReal.ofReal ((star h ⬝ᵥ P *ᵥ h).re⁻¹) ∂ν_K = ENNReal.ofReal ((r - 1)⁻¹)`. -/
private theorem lintegral_inv_proj_quad {K r : ℕ} {P : Matrix (Fin K) (Fin K) ℂ}
    (hPh : P.IsHermitian) (hPid : P * P = P) (hPtr : P.trace = (r : ℂ)) (hr : 2 ≤ r) :
    ∫⁻ h : Fin K → ℂ, ENNReal.ofReal ((star h ⬝ᵥ (P *ᵥ h)).re⁻¹)
      ∂properComplexGaussianMeasure 0 1 = ENNReal.ofReal (((r - 1 : ℕ) : ℝ)⁻¹) := by
  let U : Matrix (Fin K) (Fin K) ℂ := (hPh.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℂ)
  have hU1 : Uᴴ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hPh.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose] at h
  have hU2 : U * Uᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hPh.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose] at h
  let ev : Fin K → ℝ := hPh.eigenvalues
  have hdiag : Uᴴ * P * U = Matrix.diagonal (fun k ↦ (ev k : ℂ)) := by
    have h1 : Uᴴ * (P * U) = Matrix.diagonal (Complex.ofReal ∘ ev) := by
      simpa [U, ev, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
        hPh.conjStarAlgAut_star_eigenvectorUnitary
    rw [Matrix.mul_assoc]; exact h1
  have hev01 : ∀ k : Fin K, ev k = 0 ∨ ev k = 1 := fun k ↦ by
    have hsq : Matrix.diagonal (fun i ↦ (ev i : ℂ)) * Matrix.diagonal (fun i ↦ (ev i : ℂ)) =
        Matrix.diagonal (fun i ↦ (ev i : ℂ)) := by
      rw [← hdiag]
      calc Uᴴ * P * U * (Uᴴ * P * U)
          = Uᴴ * P * (U * Uᴴ) * P * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (P * P) * U := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Uᴴ * P * U := by rw [hPid]
    have hkr : ev k * ev k = ev k := by
      have := congrArg Complex.re (congrFun (congrFun hsq k) k)
      simpa [Matrix.diagonal_mul_diagonal] using this
    rcases mul_eq_zero.mp (by linarith : ev k * (ev k - 1) = 0) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  let S₁ : Finset (Fin K) := Finset.univ.filter fun k ↦ ev k = 1
  have hcard : S₁.card = r := by
    have htr1 : P.trace = (Matrix.diagonal (fun k ↦ (ev k : ℂ))).trace := by
      rw [← hdiag, Matrix.trace_mul_cycle, hU2, Matrix.one_mul]
    rw [hPtr, Matrix.trace_diagonal, ← Complex.ofReal_sum] at htr1
    have htr_re : (r : ℝ) = ∑ k : Fin K, ev k := by simpa using congrArg Complex.re htr1
    have hsum : ∑ k : Fin K, ev k = (S₁.card : ℝ) := by
      have h1 : ∀ k, ev k = if k ∈ S₁ then (1 : ℝ) else 0 := fun k ↦ by
        rcases hev01 k with h0 | h1
        · simp [S₁, h0]
        · simp [S₁, h1]
      simp_rw [h1]; simp
    exact Nat.cast_injective (hsum.symm.trans htr_re.symm)
  have hquad : ∀ h : Fin K → ℂ, (star h ⬝ᵥ (P *ᵥ h)).re = ∑ k ∈ S₁, ‖(Uᴴ *ᵥ h) k‖ ^ 2 := by
    intro h; let w := Uᴴ *ᵥ h
    have hhw : h = U *ᵥ w := by simp [w, Matrix.mulVec_mulVec, hU2]
    have h1 : star h ⬝ᵥ (P *ᵥ h) = ∑ k : Fin K, ((ev k * ‖w k‖ ^ 2 : ℝ) : ℂ) := by
      rw [show star h = star w ᵥ* Uᴴ from by rw [hhw, Matrix.star_mulVec],
        Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hhw, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hdiag]
      simp only [dotProduct, Matrix.mulVec_diagonal, _root_.Pi.star_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_left_comm, star_mul_self_eq_norm_sq, Complex.ofReal_mul]
    rw [h1, ← Complex.ofReal_sum, Complex.ofReal_re]
    have h2 : ∀ k, ev k * ‖w k‖ ^ 2 = if k ∈ S₁ then ‖w k‖ ^ 2 else 0 := fun k ↦ by
      rcases hev01 k with h0 | h1
      · simp [S₁, h0]
      · simp [S₁, h1]
    simp_rw [h2]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hmap : (properComplexGaussianMeasure (ι := Fin K) 0 1).map (fun h ↦ Uᴴ *ᵥ h) =
      properComplexGaussianMeasure 0 1 := by
    simpa [Matrix.conjTranspose_conjTranspose, hU1] using
      map_affine_properComplexGaussianMeasure (0 : Fin K → ℂ) Matrix.PosSemidef.one Uᴴ 0
  have hmeas : Measurable fun w : Fin K → ℂ ↦ ENNReal.ofReal ((∑ k ∈ S₁, ‖w k‖ ^ 2)⁻¹) :=
    ((Continuous.measurable (by fun_prop)).inv).ennreal_ofReal
  have hUmeas : Measurable (fun h : Fin K → ℂ ↦ Uᴴ *ᵥ h) :=
    (continuous_pi fun i ↦ by simp only [Matrix.mulVec, dotProduct]; fun_prop).measurable
  calc ∫⁻ h, ENNReal.ofReal ((star h ⬝ᵥ (P *ᵥ h)).re⁻¹) ∂properComplexGaussianMeasure 0 1
      = ∫⁻ h, ENNReal.ofReal ((∑ k ∈ S₁, ‖(Uᴴ *ᵥ h) k‖ ^ 2)⁻¹)
          ∂properComplexGaussianMeasure 0 1 := by simp_rw [hquad]
    _ = ∫⁻ w, ENNReal.ofReal ((∑ k ∈ S₁, ‖w k‖ ^ 2)⁻¹)
          ∂((properComplexGaussianMeasure 0 1).map (fun h ↦ Uᴴ *ᵥ h)) :=
        (lintegral_map hmeas hUmeas).symm
    _ = ENNReal.ofReal (((r - 1 : ℕ) : ℝ)⁻¹) := by
        rw [hmap, lintegral_inv_sum_norm_sq S₁ (hcard ▸ hr), hcard]

/-- Step 3a: Splitting a standard complex Gaussian matrix into `M` columns and 1 column gives
the product of the corresponding standard complex Gaussian measures. -/
private theorem map_splitColEquiv_properComplexGaussianMeasure {K M : ℕ} (n : Fin (M + 1)) :
    (properComplexGaussianMeasure (ι := Fin K × Fin (M + 1)) 0 1).map (splitColEquiv n) =
      (properComplexGaussianMeasure (ι := Fin K × Fin M) 0 1).prod
        (properComplexGaussianMeasure (ι := Fin K) 0 1) := by
  let e := splitColEquiv (K := K) n
  have hmp := volume_preserving_splitColEquiv (K := K) n
  have hpdf : ∀ p : (Fin K × Fin M → ℂ) × (Fin K → ℂ),
      properComplexGaussianPDF 0 1 (e.symm p) =
        properComplexGaussianPDF 0 1 p.1 * properComplexGaussianPDF 0 1 p.2 := by
    intro ⟨B, h⟩
    rw [properComplexGaussianPDF_eq_ofReal, properComplexGaussianPDF_eq_ofReal,
      properComplexGaussianPDF_eq_ofReal]
    dsimp only
    rw [← ENNReal.ofReal_mul (properComplexGaussianPDFReal_nonneg _ _ _)]
    congr 1
    rw [properComplexGaussianPDFReal_of_posDef 0 _ Matrix.PosDef.one,
      properComplexGaussianPDFReal_of_posDef 0 _ Matrix.PosDef.one,
      properComplexGaussianPDFReal_of_posDef 0 _ Matrix.PosDef.one]
    simp only [sub_zero, inv_one, Matrix.one_mulVec, Matrix.det_one, Complex.one_re, mul_one,
      Fintype.card_prod, Fintype.card_fin]
    have hdot : ∀ {ι : Type} [Fintype ι] (z : ι → ℂ),
        (star z ⬝ᵥ z).re = ∑ i : ι, ‖z i‖ ^ 2 := fun z ↦ by
      have : star z ⬝ᵥ z = ∑ i, ((‖z i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, _root_.Pi.star_apply]
        exact Finset.sum_congr rfl fun i _ ↦ star_mul_self_eq_norm_sq _
      rw [this, ← Complex.ofReal_sum, Complex.ofReal_re]
    have hsum : (star (e.symm (B, h)) ⬝ᵥ e.symm (B, h)).re =
        (star B ⬝ᵥ B).re + (star h ⬝ᵥ h).re := by
      rw [hdot (e.symm (B, h)), hdot B, hdot h, Fintype.sum_prod_type, Fintype.sum_prod_type,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.sum_univ_succAbove _ n, add_comm]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun m _ ↦ by rw [splitColEquiv_symm_apply_succAbove])
        (by rw [splitColEquiv_symm_apply_self])
    rw [hsum, neg_add, Real.exp_add, mul_add, mul_one, pow_add]; ring
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply e.measurable hs,
    properComplexGaussianMeasure_eq_withDensity 0 Matrix.PosDef.one,
    withDensity_apply _ (e.measurable hs), ← lintegral_indicator (e.measurable hs)]
  have hind : (e ⁻¹' s).indicator (properComplexGaussianPDF 0 1) =
      fun z ↦ s.indicator (fun p ↦ properComplexGaussianPDF 0 1 (e.symm p)) (e z) := by
    ext z; by_cases hz : e z ∈ s <;> simp [Set.indicator, hz]
  rw [hind]
  have hmap_int : ∫⁻ z, s.indicator (fun p ↦ properComplexGaussianPDF 0 1 (e.symm p)) (e z)
      ∂volume = ∫⁻ p, s.indicator (fun p ↦ properComplexGaussianPDF 0 1 (e.symm p)) p
      ∂(volume.map e) :=
    (lintegral_map
      (((measurable_properComplexGaussianPDF 0 1).comp e.symm.measurable).indicator hs)
      e.measurable).symm
  rw [hmap_int, hmp.map_eq]
  have hmeas_ind : Measurable (s.indicator
      fun p : (Fin K × Fin M → ℂ) × (Fin K → ℂ) ↦
        properComplexGaussianPDF 0 1 p.1 * properComplexGaussianPDF 0 1 p.2) :=
    (((measurable_properComplexGaussianPDF 0 1).comp measurable_fst).mul
      ((measurable_properComplexGaussianPDF 0 1).comp measurable_snd)).indicator hs
  simp_rw [hpdf]
  rw [lintegral_prod _ hmeas_ind.aemeasurable, Measure.prod_apply hs,
    properComplexGaussianMeasure_eq_withDensity (ι := Fin K × Fin M) 0 Matrix.PosDef.one,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_properComplexGaussianPDF 0 1)
      (measurable_measure_prodMk_left hs)]
  refine lintegral_congr fun B ↦ ?_
  rw [Pi.mul_apply, properComplexGaussianMeasure_eq_withDensity (ι := Fin K) 0 Matrix.PosDef.one,
    withDensity_apply _ (hs.preimage measurable_prodMk_left),
    ← lintegral_indicator (hs.preimage measurable_prodMk_left),
    ← lintegral_const_mul _ ((measurable_properComplexGaussianPDF 0 1).indicator
      (hs.preimage measurable_prodMk_left))]
  exact lintegral_congr fun h ↦ by by_cases hBh : (B, h) ∈ s <;> simp [Set.indicator, hBh]

/-- Step 3b: Exact expectation of each diagonal entry `((Aᴴ * A)⁻¹ n n).re` equals `(K - N)⁻¹`
for `0 < N < K`. -/
private theorem lintegral_re_gramInv_diag {K N : ℕ} (hN : 0 < N) (hNK : N < K) (n : Fin N) :
    ∫⁻ z : Fin K × Fin N → ℂ,
      ENNReal.ofReal ((((unflattenMat z)ᴴ * unflattenMat z)⁻¹ n n).re)
      ∂properComplexGaussianMeasure 0 1 = ENNReal.ofReal (((K - N : ℕ) : ℝ)⁻¹) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let e := splitColEquiv (K := K) n
  let g : (Fin K × Fin (M + 1) → ℂ) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal ((((unflattenMat z)ᴴ * unflattenMat z)⁻¹ n n).re)
  have hg : Measurable g :=
    (Complex.continuous_re.measurable.comp ((measurable_pi_apply n).comp
      ((measurable_pi_apply n).comp (measurable_matrix_inv.comp
        (measurable_matrix_mul (measurable_conjTranspose_mat.comp measurable_unflattenMat)
          measurable_unflattenMat))))).ennreal_ofReal
  calc ∫⁻ z, g z ∂properComplexGaussianMeasure 0 1
      = ∫⁻ p, g (e.symm p) ∂((properComplexGaussianMeasure 0 1).map e) := by
        simpa using (lintegral_map (hg.comp e.symm.measurable) e.measurable
          (μ := properComplexGaussianMeasure 0 1)).symm
    _ = ∫⁻ B, (∫⁻ h, g (e.symm (B, h)) ∂properComplexGaussianMeasure 0 1)
          ∂properComplexGaussianMeasure 0 1 := by
        rw [map_splitColEquiv_properComplexGaussianMeasure (K := K) n]
        exact lintegral_prod _ (hg.comp e.symm.measurable).aemeasurable
    _ = ∫⁻ _B, ENNReal.ofReal (((K - (M + 1) : ℕ) : ℝ)⁻¹)
          ∂properComplexGaussianMeasure (ι := Fin K × Fin M) 0 1 := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_posDef_unflattenMat (K := K) (N := M) (by omega)] with B hB
        have haeh : ∀ᵐ h : Fin K → ℂ ∂properComplexGaussianMeasure 0 1,
            ((unflattenMat (e.symm (B, h)))ᴴ * unflattenMat (e.symm (B, h))).PosDef := by
          rw [properComplexGaussianMeasure_eq_withDensity 0 Matrix.PosDef.one]
          exact (withDensity_absolutelyContinuous volume _)
            (ae_posDef_insertCol_volume (by omega) n hB)
        have hinner_eq : (fun h : Fin K → ℂ ↦ g (e.symm (B, h))) =ᵐ[
            properComplexGaussianMeasure 0 1]
            fun h ↦ ENNReal.ofReal
              ((star h ⬝ᵥ (rayleighProjOrthoMat (unflattenMat B) *ᵥ h)).re⁻¹) := by
          filter_upwards [haeh] with h hh
          have hsub : (unflattenMat (e.symm (B, h))).submatrix id n.succAbove = unflattenMat B := by
            ext k m; exact splitColEquiv_symm_apply_succAbove n B h k m
          have hcol : (fun k ↦ unflattenMat (e.symm (B, h)) k n) = h := by
            ext k; exact splitColEquiv_symm_apply_self n B h k
          dsimp only [g]; rw [re_gramInv_diag_eq_inv_quad hh n, hsub, hcol]
        rw [lintegral_congr_ae hinner_eq]
        simpa [Nat.sub_sub] using lintegral_inv_proj_quad
          (rayleighProjOrthoMat_isHermitian hB) (rayleighProjOrthoMat_idempotent hB)
          (rayleighProjOrthoMat_trace hB (by omega)) (by omega)
    _ = ENNReal.ofReal (((K - (M + 1) : ℕ) : ℝ)⁻¹) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Exact inverse-squared Gram projection moment
`𝔼[H_l (H_lᴴ H_l)⁻² H_lᴴ] = (N / (K (K - N))) I_K` for `0 < N < K`. -/
theorem matrixExpectation_gramInvSqProj_eq {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
    {μ : Measure Ω} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (hH : HasStandardRayleighLaw μ H) (hN : 0 < N) (hNK : N < K) (l : Fin L) :
    matrixExpectation μ (fun ω ↦ rayleighGramInvSqProj (H l ω)) =
      ((N : ℂ) / ((K : ℂ) * ((K - N : ℕ) : ℂ))) • (1 : Matrix (Fin K) (Fin K) ℂ) := by
  have hK : 0 < K := Nat.zero_lt_of_lt hNK
  let ν := properComplexGaussianMeasure (ι := Fin K × Fin N) 0 1
  have hblock := hasLaw_block_of_hasStandardRayleighLaw hH l
  have hae_pd := ae_posDef_unflattenMat (K := K) (N := N) (Nat.le_of_lt hNK)
  have hdiag_nn : ∀ n : Fin N, ∀ᵐ z ∂ν,
      0 ≤ (((unflattenMat z)ᴴ * unflattenMat z)⁻¹ n n).re := fun n ↦ by
    filter_upwards [hae_pd] with z hz
    exact (Complex.nonneg_iff.mp (hz.inv.posSemidef.diag_nonneg (i := n))).1
  have hdiag_int : ∀ n : Fin N,
      Integrable (fun z : Fin K × Fin N → ℂ ↦
        (((unflattenMat z)ᴴ * unflattenMat z)⁻¹ n n).re) ν := fun n ↦ by
    have hmeas : Measurable fun z : Fin K × Fin N → ℂ ↦
        (((unflattenMat z)ᴴ * unflattenMat z)⁻¹ n n).re :=
      Complex.continuous_re.measurable.comp ((measurable_pi_apply n).comp
        ((measurable_pi_apply n).comp (measurable_matrix_inv.comp
          (measurable_matrix_mul (measurable_conjTranspose_mat.comp measurable_unflattenMat)
            measurable_unflattenMat))))
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral,
      lintegral_congr_ae (by filter_upwards [hdiag_nn n] with z hz; exact Real.eNorm_eq_ofReal hz),
      lintegral_re_gramInv_diag hN hNK n]
    exact ENNReal.ofReal_lt_top
  have hdiag_val : ∀ n : Fin N,
      ∫ z : Fin K × Fin N → ℂ, (((unflattenMat z)ᴴ * unflattenMat z)⁻¹ n n).re ∂ν =
        ((K - N : ℕ) : ℝ)⁻¹ := fun n ↦ by
    have h1 := ofReal_integral_eq_lintegral_ofReal (hdiag_int n) (hdiag_nn n)
    rw [lintegral_re_gramInv_diag hN hNK n] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae (hdiag_nn n)) (by positivity)).mp h1
  have hFmeas : Measurable (rayleighGramInvSqProj (K := K) (N := N)) := by
    have hmInv : Measurable (fun A : Matrix (Fin K) (Fin N) ℂ ↦ (Aᴴ * A)⁻¹) :=
      measurable_matrix_inv.comp (measurable_matrix_mul measurable_conjTranspose_mat measurable_id)
    exact measurable_matrix_mul (measurable_matrix_mul measurable_id
      (by simpa [sq] using measurable_matrix_mul hmInv hmInv)) measurable_conjTranspose_mat
  have hInt : ∀ i j, Integrable (fun z ↦ rayleighGramInvSqProj (unflattenMat z) i j) ν := by
    intro i j
    refine Integrable.mono' (integrable_finsetSum Finset.univ fun n _ ↦ hdiag_int n)
      ((measurable_pi_apply j |>.comp (measurable_pi_apply i |>.comp
        (hFmeas.comp measurable_unflattenMat))).aestronglyMeasurable) ?_
    filter_upwards [hae_pd] with z hz
    let A := unflattenMat z
    let B : Matrix (Fin K) (Fin N) ℂ := A * (Aᴴ * A)⁻¹
    have hAi : ((Aᴴ * A)⁻¹)ᴴ = (Aᴴ * A)⁻¹ := hz.inv.isHermitian.eq
    have hQeq : rayleighGramInvSqProj A = B * Bᴴ := by
      simp only [B, rayleighGramInvSqProj_def, sq, Matrix.conjTranspose_mul, hAi, Matrix.mul_assoc]
    have hdiag : ∀ k : Fin K, ((B * Bᴴ) k k).re = ∑ n : Fin N, ‖B k n‖ ^ 2 := fun k ↦ by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have htr_re : ((B * Bᴴ).trace).re = ∑ n : Fin N, (((Aᴴ * A)⁻¹) n n).re := by
      have hmul : (Aᴴ * A) * (Aᴴ * A)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hz.isUnit)
      have htr : (B * Bᴴ).trace = ((Aᴴ * A)⁻¹).trace := by
        rw [← hQeq, rayleighGramInvSqProj_def, sq, Matrix.trace_mul_cycle,
          ← Matrix.mul_assoc (Aᴴ * A), hmul, Matrix.one_mul]
      rw [htr, Matrix.trace, Complex.re_sum]; rfl
    have hle : ∀ k : Fin K, ∑ n : Fin N, ‖B k n‖ ^ 2 ≤ ((B * Bᴴ).trace).re := fun k ↦ by
      rw [← hdiag k, Matrix.trace, Complex.re_sum]
      change ((B * Bᴴ) k k).re ≤ ∑ r : Fin K, ((B * Bᴴ) r r).re
      exact Finset.single_le_sum (f := fun r : Fin K ↦ ((B * Bᴴ) r r).re)
        (fun r _ ↦ by rw [hdiag r]; positivity) (Finset.mem_univ k)
    change ‖rayleighGramInvSqProj A i j‖ ≤ _
    rw [hQeq, ← htr_re]
    calc ‖(B * Bᴴ) i j‖
        = ‖∑ n : Fin N, B i n * star (B j n)‖ := by
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ ≤ ∑ n : Fin N, ‖B i n * star (B j n)‖ := norm_sum_le _ _
      _ ≤ ∑ n : Fin N, (‖B i n‖ ^ 2 + ‖B j n‖ ^ 2) / 2 := Finset.sum_le_sum fun n _ ↦ by
            rw [norm_mul, norm_star]; nlinarith [sq_nonneg (‖B i n‖ - ‖B j n‖)]
      _ = ((∑ n : Fin N, ‖B i n‖ ^ 2) + (∑ n : Fin N, ‖B j n‖ ^ 2)) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ ((B * Bᴴ).trace).re := by linarith [hle i, hle j]
  have hEquiv : ∀ (U : Matrix (Fin K) (Fin K) ℂ), U * Uᴴ = 1 → Uᴴ * U = 1 →
      ∀ A : Matrix (Fin K) (Fin N) ℂ,
        rayleighGramInvSqProj (U * A) = U * rayleighGramInvSqProj A * Uᴴ := fun U _ hU'U A ↦ by
    rw [rayleighGramInvSqProj_def, rayleighGramInvSqProj_def, Matrix.conjTranspose_mul,
      show Aᴴ * Uᴴ * (U * A) = Aᴴ * A from by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul]]
    simp only [Matrix.mul_assoc]
  have hlaw_eq : matrixExpectation μ (fun ω ↦ rayleighGramInvSqProj (H l ω)) =
      matrixExpectation ν (fun z ↦ rayleighGramInvSqProj (unflattenMat z)) := by
    ext i j; simp only [matrixExpectation_apply]
    have hm : AEStronglyMeasurable (fun z ↦ rayleighGramInvSqProj (unflattenMat z) i j)
        (μ.map fun ω p ↦ H l ω p.1 p.2) := by
      rw [hblock.map_eq]; exact (hInt i j).aestronglyMeasurable
    have h1 := integral_map hblock.aemeasurable hm
    rw [hblock.map_eq] at h1; exact h1.symm
  rw [hlaw_eq, matrixExpectation_eq_trace_div_smul_one hK rayleighGramInvSqProj hInt hEquiv]
  have htr : ∫ z, (rayleighGramInvSqProj (unflattenMat z)).trace ∂ν =
      (N : ℂ) / ((K - N : ℕ) : ℂ) := by
    have hae_tr : (fun z ↦ (rayleighGramInvSqProj (unflattenMat z)).trace) =ᵐ[ν]
        fun z ↦ ∑ n : Fin N, ((((unflattenMat z)ᴴ * unflattenMat z)⁻¹ n n).re : ℂ) := by
      filter_upwards [hae_pd] with z hz
      let A := unflattenMat z
      have hmul : (Aᴴ * A) * (Aᴴ * A)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hz.isUnit)
      have htrA : (rayleighGramInvSqProj A).trace = ((Aᴴ * A)⁻¹).trace := by
        rw [rayleighGramInvSqProj_def, sq, Matrix.trace_mul_cycle, ← Matrix.mul_assoc (Aᴴ * A),
          hmul, Matrix.one_mul]
      rw [htrA, Matrix.trace]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      exact Complex.ext rfl (Complex.nonneg_iff.mp (hz.inv.posSemidef.diag_nonneg (i := n))).2.symm
    have hsum_val : ∀ n : Fin N,
        ∫ z, ((((unflattenMat z)ᴴ * unflattenMat z)⁻¹ n n).re : ℂ) ∂ν =
          (((K - N : ℕ) : ℝ)⁻¹ : ℂ) := fun n ↦
      ((integral_ofReal (μ := ν)
        (f := fun z ↦ (((unflattenMat z)ᴴ * unflattenMat z)⁻¹ n n).re)).trans
        (congrArg Complex.ofReal (hdiag_val n))).trans (Complex.ofReal_inv _)
    rw [integral_congr_ae hae_tr, integral_finsetSum Finset.univ (fun n _ ↦ (hdiag_int n).ofReal),
      Finset.sum_congr rfl fun n _ ↦ hsum_val n]
    simp [div_eq_mul_inv]
  rw [htr, div_div, mul_comm ((K - N : ℕ) : ℂ) (K : ℂ)]

end ProjectionMoments

end Papers.arxiv_2104_15027
