module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Royee Yosibash and Ram Zamir,
"Frame Codes For Distributed Coded Computation", arXiv:2102.03759 (v2),
https://arxiv.org/abs/2102.03759. Original paper copyright (c) 2021 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.Analysis.InnerProductSpace.GrassmannianFrame.Defs
public import PaperLib.Analysis.InnerProductSpace.GrassmannianFrame.Welch
public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform

/-!
# Finite Frames, Equiangular Tight Frames, and Spectral Densities

This module formalizes Sections V-A, V-B, and V-C of Royee Yosibash and Ram Zamir,
"Frame Codes For Distributed Coded Computation" (`arXiv:2102.03759v2`), working over canonical
upstream finite-frame, Gaussian product-measure, and Marchenko–Pastur carriers under standard Lean
axioms.

It defines the frame and subframe aspect ratios (`frameAspectRatio`, `subframeAspectRatio`) and
column normalization (`normalizeFrameColumns`) over any `[RCLike 𝕜]` (covering both $\mathbb{R}$
and $\mathbb{C}$), proves the unit-norm tight frame bound $a = n / m = \gamma^{-1}$, bridges
`Matrix.IsETF` to `FiniteFrame.IsETF` and the Welch bound, computes the exact Marchenko–Pastur
inverse first moment and repaired asymptotic noise amplification $\beta / (1 - \beta)$ together
with probabilistic and spectral counterexamples to the two Section V-B source typos, and
establishes well-posedness, positivity, scale invariance, and $\gamma \to 0$ convergence to the
Marchenko–Pastur distribution for the MANOVA spectral edges, density, and asymptotic condition
number.

## Main declarations

* `Papers.arxiv_2102_03759.frameAspectRatio`,
  `Papers.arxiv_2102_03759.subframeAspectRatio`: frame aspect ratio $\gamma = m / n$ and
  subframe aspect ratio $\beta = m / k$, with scale-invariance lemmas.
* `Papers.arxiv_2102_03759.normalizeFrameColumns`,
  `Papers.arxiv_2102_03759.isUnitNorm_frameCol_normalizeFrameColumns`: column normalization
  into a `FiniteFrame.IsUnitNorm` family.
* `Papers.arxiv_2102_03759.isTight_frameCol_iff_isTightFrameMatrix`,
  `Papers.arxiv_2102_03759.tight_frame_bound_eq_div`,
  `Papers.arxiv_2102_03759.tight_frame_bound_eq_inv_frameAspectRatio`,
  `Papers.arxiv_2102_03759.tight_frame_bound_eq_div_of_isTight`,
  `Papers.arxiv_2102_03759.tight_frame_bound_eq_inv_frameAspectRatio_of_isTight`: unit-norm
  tight frame bound $a = n / m = \gamma^{-1}$ for both `Matrix.IsTightFrameMatrix` and
  `FiniteFrame.IsTight`.
* `Papers.arxiv_2102_03759.finiteFrame_isETF_of_matrix_isETF`,
  `Papers.arxiv_2102_03759.matrix_isETF_welchBound_of_isETF`: bridges from `Matrix.IsETF` to
  `FiniteFrame.IsETF` and `FiniteFrame.welchBound`.
* `Papers.arxiv_2102_03759.integral_inv_marchenkoPasturMeasure`,
  `Papers.arxiv_2102_03759.mpAsymptoticNoiseAmp`,
  `Papers.arxiv_2102_03759.mpAsymptoticNoiseAmp_eq_mul_integral_inv`,
  `Papers.arxiv_2102_03759.mpAsymptoticNoiseAmp_eq_inv_inv_sub_one`,
  `Papers.arxiv_2102_03759.mpAsymptoticNoiseAmp_pos`: exact Marchenko–Pastur inverse first
  moment $(1 - \beta)^{-1}$ and repaired asymptotic noise amplification $\beta / (1 - \beta)$.
* `Papers.arxiv_2102_03759.gaussianColMeasure`,
  `Papers.arxiv_2102_03759.isProbabilityMeasure_gaussianColMeasure`,
  `Papers.arxiv_2102_03759.integral_norm_sq_gaussianColMeasure`,
  `Papers.arxiv_2102_03759.integral_norm_sq_gaussianColMeasure_literal`,
  `Papers.arxiv_2102_03759.tendsto_integral_norm_sq_gaussianColMeasure_literal_atTop`,
  `Papers.arxiv_2102_03759.not_tendsto_integral_norm_sq_gaussianColMeasure_literal_one`,
  `Papers.arxiv_2102_03759.integral_norm_sq_gaussianColMeasure_repaired`,
  `Papers.arxiv_2102_03759.tendsto_integral_norm_sq_gaussianColMeasure_repaired_one`,
  `Papers.arxiv_2102_03759.literalMpNoiseAmp_neg`,
  `Papers.arxiv_2102_03759.literalMpNoiseAmp_counterexample`,
  `Papers.arxiv_2102_03759.gaussian_col_expected_norm_sq_counterexample`: genuine probabilistic
  and spectral counterexamples to the literal Section V-B expressions $1 / (\beta - 1)$ and entry
  variance $1 / \sqrt{m}$.
* `Papers.arxiv_2102_03759.manovaEdgeMinus`,
  `Papers.arxiv_2102_03759.manovaEdgePlus`,
  `Papers.arxiv_2102_03759.manovaDensity`,
  `Papers.arxiv_2102_03759.manovaConditionNumber`,
  `Papers.arxiv_2102_03759.tendsto_manovaDensity_zero`,
  `Papers.arxiv_2102_03759.tendsto_manovaDensity_zero_of_lt_one`: MANOVA spectral edges,
  density, and asymptotic condition number, with positivity, denominator guard $1 - \gamma x > 0$,
  convergence to `ProbabilityTheory.marchenkoPastur*` as $\gamma \to 0$, and scale invariance.

## Source correspondence

* Section V-A (``, eq. ``, lines 240–256):
  `frameAspectRatio`, `subframeAspectRatio`, `normalizeFrameColumns`,
  `isUnitNorm_frameCol_normalizeFrameColumns`, `isTight_frameCol_iff_isTightFrameMatrix`,
  `tight_frame_bound_eq_div`, `tight_frame_bound_eq_inv_frameAspectRatio`,
  `tight_frame_bound_eq_div_of_isTight`,
  `tight_frame_bound_eq_inv_frameAspectRatio_of_isTight`,
  `finiteFrame_isETF_of_matrix_isETF`, `matrix_isETF_welchBound_of_isETF`.
* Section V-B (``, eqs. ``–``, lines 278–288):
  `integral_inv_marchenkoPasturMeasure`, `mpAsymptoticNoiseAmp`,
  `mpAsymptoticNoiseAmp_eq_mul_integral_inv`, `mpAsymptoticNoiseAmp_eq_inv_inv_sub_one`,
  `mpAsymptoticNoiseAmp_pos`, `literalMpNoiseAmp_neg`, `literalMpNoiseAmp_counterexample`,
  `gaussianColMeasure`, `isProbabilityMeasure_gaussianColMeasure`,
  `integral_norm_sq_gaussianColMeasure`,
  `integral_norm_sq_gaussianColMeasure_literal`,
  `tendsto_integral_norm_sq_gaussianColMeasure_literal_atTop`,
  `not_tendsto_integral_norm_sq_gaussianColMeasure_literal_one`,
  `integral_norm_sq_gaussianColMeasure_repaired`,
  `tendsto_integral_norm_sq_gaussianColMeasure_repaired_one`,
  `gaussian_col_expected_norm_sq_counterexample`.
* Section V-C (``, eqs. ``–``, lines 290–301):
  `manovaEdgeMinus`, `manovaEdgePlus`, `manovaDensity`, `manovaConditionNumber`,
  `manovaEdgeMinus_nonneg`, `manovaEdgeMinus_pos`, `manovaEdgeMinus_lt_manovaEdgePlus`,
  `mul_manovaEdgePlus_le_one`, `one_sub_mul_pos_of_mem_Ioo_manova`, `manovaDensity_nonneg`,
  `one_lt_manovaConditionNumber`, `manovaEdgeMinus_zero`, `manovaEdgePlus_zero`,
  `manovaDensity_zero`, `tendsto_manovaEdgeMinus_zero`, `tendsto_manovaEdgePlus_zero`,
  `tendsto_manovaDensity_zero`, `tendsto_manovaDensity_zero_of_lt_one`,
  `manovaConditionNumber_scale_invariant`.

## Formalization notes

* `main.tex:279` (`arXiv:2102.03759v2`): states entry variance $1 / \sqrt{m}$ instead of $1 / m$
  for asymptotically unit-norm columns of an $m \times n$ i.i.d. Gaussian frame (witnessed on
  `MeasureTheory.Measure.pi` of `ProbabilityTheory.gaussianReal 0 v` by
  `tendsto_integral_norm_sq_gaussianColMeasure_literal_atTop`,
  `not_tendsto_integral_norm_sq_gaussianColMeasure_literal_one`, and
  `gaussian_col_expected_norm_sq_counterexample`).
* `main.tex:288` (`arXiv:2102.03759v2`): states the asymptotic noise amplification as
  $1 / (\beta - 1)$ instead of $\beta / (1 - \beta) = 1 / (\beta^{-1} - 1)$ under the paper's
  convention $\beta = m / k \in (0, 1)$ (witnessed by `literalMpNoiseAmp_neg` and
  `literalMpNoiseAmp_counterexample`, and repaired by `mpAsymptoticNoiseAmp`).
-/

public section

namespace Papers.arxiv_2102_03759

open PaperLib
open scoped InnerProductSpace

/-! ### Section V-A: Aspect Ratios, Column Normalization, Tight Frames, and ETFs -/

/-- The frame aspect ratio (redundancy ratio) $\gamma = m / n$ of an $m \times n$ frame. -/
noncomputable def frameAspectRatio (m n : ℕ) : ℝ :=
  (m : ℝ) / (n : ℝ)

/-- Definitional equation for `frameAspectRatio`. -/
theorem frameAspectRatio_def (m n : ℕ) :
    frameAspectRatio m n = (m : ℝ) / (n : ℝ) := by rfl

/-- Scaling both dimensions $m$ and $n$ by a common positive factor $c > 0$ preserves the frame
aspect ratio $\gamma = m / n$. -/
theorem frameAspectRatio_mul_left {c : ℕ} (hc : 0 < c) (m n : ℕ) :
    frameAspectRatio (c * m) (c * n) = frameAspectRatio m n := by
  rw [frameAspectRatio_def, frameAspectRatio_def, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_left (m : ℝ) (n : ℝ) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc))

/-- The subframe aspect ratio $\beta = m / k$ of an $m \times k$ subframe. -/
noncomputable def subframeAspectRatio (m k : ℕ) : ℝ :=
  (m : ℝ) / (k : ℝ)

/-- Definitional equation for `subframeAspectRatio`. -/
theorem subframeAspectRatio_def (m k : ℕ) :
    subframeAspectRatio m k = (m : ℝ) / (k : ℝ) := by rfl

/-- Scaling both dimensions $m$ and $k$ by a common positive factor $c > 0$ preserves the subframe
aspect ratio $\beta = m / k$. -/
theorem subframeAspectRatio_mul_left {c : ℕ} (hc : 0 < c) (m k : ℕ) :
    subframeAspectRatio (c * m) (c * k) = subframeAspectRatio m k := by
  rw [subframeAspectRatio_def, subframeAspectRatio_def, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_left (m : ℝ) (k : ℝ) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc))

/-- Normalizes each column $f_i$ of an $m \times n$ frame matrix $F$ over `𝕜` by dividing by its
Euclidean norm $\|f_i\|$. -/
noncomputable def normalizeFrameColumns {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (F : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  Matrix.of fun r i ↦ F r i / (‖Matrix.frameCol F i‖ : 𝕜)

/-- Definitional equation for `normalizeFrameColumns`. -/
theorem normalizeFrameColumns_def {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (F : Matrix (Fin m) (Fin n) 𝕜) :
    normalizeFrameColumns F =
      Matrix.of fun r i ↦ F r i / (‖Matrix.frameCol F i‖ : 𝕜) := by rfl

/-- Entrywise evaluation of `normalizeFrameColumns`. -/
@[simp]
theorem normalizeFrameColumns_apply {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (F : Matrix (Fin m) (Fin n) 𝕜) (r : Fin m) (i : Fin n) :
    normalizeFrameColumns F r i = F r i / (‖Matrix.frameCol F i‖ : 𝕜) := by rfl

/-- Dividing each column of a frame matrix $F$ with nonvanishing columns by its Euclidean norm
produces a unit-norm family of columns. -/
theorem isUnitNorm_frameCol_normalizeFrameColumns {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (F : Matrix (Fin m) (Fin n) 𝕜) (hF : ∀ i : Fin n, Matrix.frameCol F i ≠ 0) :
    FiniteFrame.IsUnitNorm (Matrix.frameCol (normalizeFrameColumns F)) := by
  rw [FiniteFrame.isUnitNorm_iff]
  intro i
  have hcol :
      Matrix.frameCol (normalizeFrameColumns F) i =
        ((‖Matrix.frameCol F i‖ : 𝕜)⁻¹) • Matrix.frameCol F i := by
    ext r
    simp [Matrix.frameCol_apply, normalizeFrameColumns_apply, div_eq_inv_mul]
  have hnorm_ne : ‖Matrix.frameCol F i‖ ≠ 0 := norm_ne_zero_iff.mpr (hF i)
  rw [hcol, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ hnorm_ne]

/-- Equivalence between `FiniteFrame.IsTight` for the column family `Matrix.frameCol F` and the
matrix tight-frame condition `Matrix.IsTightFrameMatrix F a`. -/
theorem isTight_frameCol_iff_isTightFrameMatrix {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {F : Matrix (Fin m) (Fin n) 𝕜} {a : ℝ} :
    FiniteFrame.IsTight 𝕜 a (Matrix.frameCol F) ↔ Matrix.IsTightFrameMatrix F a :=
  FiniteFrame.isTight_iff_isTightFrame.trans Matrix.isTightFrame_frameCol_iff_isTightFrameMatrix

/-- For a unit-norm tight frame family `Matrix.frameCol F` of size $m \times n$ with $m > 0$ and
tight frame bound $a$, the frame bound satisfies $a = n / m$. -/
theorem tight_frame_bound_eq_div_of_isTight {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {F : Matrix (Fin m) (Fin n) 𝕜} {a : ℝ} (hm : 0 < m)
    (hTF : FiniteFrame.IsTight 𝕜 a (Matrix.frameCol F))
    (hUnit : FiniteFrame.IsUnitNorm (Matrix.frameCol F)) :
    a = (n : ℝ) / (m : ℝ) := by
  have hUNT : FiniteFrame.IsUnitNormTight 𝕜 (Matrix.frameCol F) :=
    FiniteFrame.isUnitNormTight_iff.mpr ⟨⟨a, hTF⟩, hUnit⟩
  have hd : 0 < Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin m)) := by
    simpa [finrank_euclideanSpace_fin] using hm
  have h := hUNT.tight_eq_card_div_finrank hd hTF
  simpa [finrank_euclideanSpace_fin] using h

/-- For a unit-norm tight frame family `Matrix.frameCol F` of size $m \times n$ with $m > 0$ and
tight frame bound $a$, the frame bound equals the inverse frame aspect ratio $\gamma^{-1}$. -/
theorem tight_frame_bound_eq_inv_frameAspectRatio_of_isTight {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {F : Matrix (Fin m) (Fin n) 𝕜} {a : ℝ} (hm : 0 < m)
    (hTF : FiniteFrame.IsTight 𝕜 a (Matrix.frameCol F))
    (hUnit : FiniteFrame.IsUnitNorm (Matrix.frameCol F)) :
    a = (frameAspectRatio m n)⁻¹ := by
  rw [tight_frame_bound_eq_div_of_isTight hm hTF hUnit, frameAspectRatio_def, inv_div]

/-- For a unit-norm tight frame matrix $F$ of size $m \times n$ with $m > 0$ and frame bound $a$,
the frame bound satisfies $a = n / m$. -/
theorem tight_frame_bound_eq_div {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {F : Matrix (Fin m) (Fin n) 𝕜} {a : ℝ} (hm : 0 < m)
    (hTF : Matrix.IsTightFrameMatrix F a)
    (hUnit : FiniteFrame.IsUnitNorm (Matrix.frameCol F)) :
    a = (n : ℝ) / (m : ℝ) :=
  tight_frame_bound_eq_div_of_isTight hm (isTight_frameCol_iff_isTightFrameMatrix.mpr hTF) hUnit

/-- For a unit-norm tight frame matrix $F$ of size $m \times n$ with $m > 0$ and frame bound $a$,
the frame bound equals the inverse frame aspect ratio $\gamma^{-1}$. -/
theorem tight_frame_bound_eq_inv_frameAspectRatio {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {F : Matrix (Fin m) (Fin n) 𝕜} {a : ℝ} (hm : 0 < m)
    (hTF : Matrix.IsTightFrameMatrix F a)
    (hUnit : FiniteFrame.IsUnitNorm (Matrix.frameCol F)) :
    a = (frameAspectRatio m n)⁻¹ := by
  rw [tight_frame_bound_eq_div hm hTF hUnit, frameAspectRatio_def, inv_div]

/-- Every unit-norm matrix equiangular tight frame `Matrix.IsETF F A 1 c` yields a canonical
`FiniteFrame.IsETF` column family. -/
theorem finiteFrame_isETF_of_matrix_isETF {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {F : Matrix (Fin m) (Fin n) 𝕜} {A c : ℝ} (hETF : Matrix.IsETF F A 1 c) :
    FiniteFrame.IsETF 𝕜 (Matrix.frameCol F) := by
  have hUnit : FiniteFrame.IsUnitNorm (Matrix.frameCol F) := by
    rw [FiniteFrame.isUnitNorm_iff]
    intro i
    have hsq : ‖Matrix.frameCol F i‖ ^ 2 = 1 := hETF.isEquiangular.norm_frameCol_sq i
    have hnn : 0 ≤ ‖Matrix.frameCol F i‖ := norm_nonneg _
    nlinarith
  rw [FiniteFrame.isETF_iff]
  refine ⟨FiniteFrame.isUnitNormTight_iff.mpr
    ⟨⟨A, isTight_frameCol_iff_isTightFrameMatrix.mpr hETF.isTightFrameMatrix⟩, hUnit⟩, ?_⟩
  rw [FiniteFrame.isEquiangular_iff]
  exact ⟨hUnit, c, hETF.isEquiangular.coherence_nonneg,
    fun i j hij ↦ hETF.isEquiangular.norm_inner_frameCol_of_ne hij⟩

/-- For a unit-norm matrix equiangular tight frame `Matrix.IsETF F A 1 c` with $m > 0$ and $n > 1$,
the off-diagonal cross-correlation constant $c$ attains the Welch bound
`FiniteFrame.welchBound n m`. -/
theorem matrix_isETF_welchBound_of_isETF {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {F : Matrix (Fin m) (Fin n) 𝕜} {A c : ℝ} (hm : 0 < m) (hn : 1 < n)
    (hETF : Matrix.IsETF F A 1 c) :
    c = FiniteFrame.welchBound n m := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hsq : c ^ 2 = ((n : ℝ) - (m : ℝ)) / ((m : ℝ) * ((n : ℝ) - 1)) := by
    have h := hETF.coherence_sq_eq (by simpa using hn)
    simpa using h
  rw [FiniteFrame.welchBound_eq_sqrt hm hn, ← hsq,
    Real.sqrt_sq hETF.isEquiangular.coherence_nonneg]

/-! ### Section V-B: Marchenko–Pastur Inverse First Moment and Noise Amplification -/

/-- Exact inverse first moment of the Marchenko–Pastur probability measure: for $0 \le \beta < 1$,
$\int x^{-1}\,d\mu_{\mathrm{MP},\beta}(x) = (1 - \beta)^{-1}$. -/
theorem integral_inv_marchenkoPasturMeasure {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∫ x, x⁻¹ ∂ProbabilityTheory.marchenkoPasturMeasure β = (1 - β)⁻¹ := by
  rw [ProbabilityTheory.marchenkoPasturMeasure_eq_marchenkoPastur hβ0]
  have hy : (⟨β, hβ0⟩ : NNReal) < 1 := by exact_mod_cast hβ1
  exact TauCeti.Probability.integral_inv_marchenkoPastur hy

/-- The repaired asymptotic noise amplification $\beta / (1 - \beta)$ of an i.i.d. Gaussian random
frame with subframe aspect ratio $\beta \in (0, 1)$. -/
noncomputable def mpAsymptoticNoiseAmp (β : ℝ) : ℝ :=
  β / (1 - β)

/-- Definitional equation for `mpAsymptoticNoiseAmp`. -/
theorem mpAsymptoticNoiseAmp_def (β : ℝ) :
    mpAsymptoticNoiseAmp β = β / (1 - β) := by rfl

/-- For $0 \le \beta < 1$, the asymptotic noise amplification equals $\beta$ times the inverse
first moment of the Marchenko–Pastur measure. -/
theorem mpAsymptoticNoiseAmp_eq_mul_integral_inv {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    mpAsymptoticNoiseAmp β = β * ∫ x, x⁻¹ ∂ProbabilityTheory.marchenkoPasturMeasure β := by
  rw [mpAsymptoticNoiseAmp_def, integral_inv_marchenkoPasturMeasure hβ0 hβ1, div_eq_mul_inv]

/-- Under the inverse redundancy ratio $\beta^{-1} = k / m > 1$, the repaired asymptotic noise
amplification $\beta / (1 - \beta)$ coincides with $1 / (\beta^{-1} - 1)$. -/
theorem mpAsymptoticNoiseAmp_eq_inv_inv_sub_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    mpAsymptoticNoiseAmp β = 1 / (β⁻¹ - 1) := by
  rw [mpAsymptoticNoiseAmp_def]
  have hβ_ne : β ≠ 0 := ne_of_gt hβ0
  have h1β_ne : 1 - β ≠ 0 := sub_ne_zero.mpr (ne_of_gt hβ1)
  have hinv_ne : β⁻¹ - 1 ≠ 0 := by
    intro h
    have h1 : β⁻¹ = 1 := sub_eq_zero.mp h
    have h2 : β = 1 := by simpa using congrArg Inv.inv h1
    exact (ne_of_lt hβ1) h2
  field_simp [hβ_ne, h1β_ne, hinv_ne]

/-- For $0 < \beta < 1$, the repaired asymptotic noise amplification is strictly positive. -/
theorem mpAsymptoticNoiseAmp_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < mpAsymptoticNoiseAmp β := by
  rw [mpAsymptoticNoiseAmp_def]
  exact div_pos hβ0 (sub_pos.mpr hβ1)

/-- For $\beta < 1$, the literal expression $1 / (\beta - 1)$ is strictly negative and therefore
cannot represent the positive noise amplification. -/
theorem literalMpNoiseAmp_neg {β : ℝ} (hβ1 : β < 1) :
    1 / (β - 1) < 0 :=
  div_neg_of_pos_of_neg zero_lt_one (sub_neg.mpr hβ1)

/-- Concrete witness at $\beta = 1 / 2$ showing that $1 / (\beta - 1) = -2 < 0$, whereas the
repaired asymptotic noise amplification is $1$ and the Marchenko–Pastur inverse first moment
is $2$. -/
theorem literalMpNoiseAmp_counterexample :
    let β := subframeAspectRatio 1 2
    0 < β ∧ β < 1 ∧ 1 / (β - 1) = -2 ∧ 1 / (β - 1) < 0 ∧
      mpAsymptoticNoiseAmp β = 1 ∧
      (∫ x, x⁻¹ ∂ProbabilityTheory.marchenkoPasturMeasure β) = 2 := by
  have hβ : subframeAspectRatio 1 2 = (1 : ℝ) / 2 := by
    rw [subframeAspectRatio_def]
    norm_num
  have h0 : (0 : ℝ) < subframeAspectRatio 1 2 := by rw [hβ]; norm_num
  have h1 : subframeAspectRatio 1 2 < 1 := by rw [hβ]; norm_num
  refine ⟨h0, h1, ?_, ?_, ?_, ?_⟩
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · rw [mpAsymptoticNoiseAmp_def, hβ]; norm_num
  · rw [integral_inv_marchenkoPasturMeasure h0.le h1, hβ]; norm_num

/-- The i.i.d. centered Gaussian product measure on $\mathbb{R}^m$ with entry variance `v`,
representing a single column of an $m \times n$ i.i.d. Gaussian random frame. -/
noncomputable def gaussianColMeasure (m : ℕ) (v : NNReal) : MeasureTheory.Measure (Fin m → ℝ) :=
  MeasureTheory.Measure.pi fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 v

/-- Definitional equation for `gaussianColMeasure`. -/
theorem gaussianColMeasure_def (m : ℕ) (v : NNReal) :
    gaussianColMeasure m v =
      MeasureTheory.Measure.pi fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 v := by rfl

/-- The i.i.d. centered Gaussian column distribution `gaussianColMeasure m v` is a probability
measure on `Fin m → ℝ`. -/
theorem isProbabilityMeasure_gaussianColMeasure (m : ℕ) (v : NNReal) :
    MeasureTheory.IsProbabilityMeasure (gaussianColMeasure m v) := by
  rw [gaussianColMeasure_def]
  infer_instance

/-- Exact expected squared Euclidean norm of a column distributed according to
`gaussianColMeasure m v`: $\mathbb{E}[\|x\|_2^2] = m v$. -/
theorem integral_norm_sq_gaussianColMeasure (m : ℕ) (v : NNReal) :
    (∫ x : Fin m → ℝ, ∑ i : Fin m, (x i) ^ 2 ∂gaussianColMeasure m v) = (m : ℝ) * (v : ℝ) := by
  rw [gaussianColMeasure_def]
  let μ := MeasureTheory.Measure.pi fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 v
  have hmp : ∀ i : Fin m,
      MeasureTheory.MeasurePreserving (Function.eval i) μ (ProbabilityTheory.gaussianReal 0 v) :=
    fun i ↦ MeasureTheory.measurePreserving_eval _ i
  have hint : ∀ i : Fin m, MeasureTheory.Integrable (fun x : Fin m → ℝ ↦ (x i) ^ 2) μ := fun i ↦
    (hmp i).integrable_comp_of_integrable (TauCeti.integrable_pow_gaussianReal 0 v 2)
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
  have hterm : ∀ i : Fin m, (∫ x : Fin m → ℝ, (x i) ^ 2 ∂μ) = (v : ℝ) := by
    intro i
    have hmap : ∫ y : ℝ, y ^ 2 ∂ProbabilityTheory.gaussianReal 0 v =
        ∫ x : Fin m → ℝ, (x i) ^ 2 ∂μ := by
      rw [← (hmp i).map_eq]
      exact MeasureTheory.integral_map (hmp i).measurable.aemeasurable
        (by fun_prop : Continuous (fun y : ℝ ↦ y ^ 2)).aestronglyMeasurable
    rw [← hmap, TauCeti.Probability.integral_sq_gaussianReal]
    simp
  simp [hterm]

/-- Under the literal entry variance $1 / \sqrt{m}$, the expected squared column norm equals
$\sqrt{m}$ rather than $1$. -/
theorem integral_norm_sq_gaussianColMeasure_literal (m : ℕ) :
    (∫ x : Fin m → ℝ, ∑ i : Fin m, (x i) ^ 2
        ∂gaussianColMeasure m ⟨1 / Real.sqrt (m : ℝ), by positivity⟩) =
      Real.sqrt (m : ℝ) := by
  refine (integral_norm_sq_gaussianColMeasure m ⟨1 / Real.sqrt (m : ℝ), by positivity⟩).trans ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm0.le
    change (m : ℝ) * (1 / Real.sqrt (m : ℝ)) = Real.sqrt (m : ℝ)
    field_simp [ne_of_gt hsqrt_pos]
    linarith

/-- Under the literal entry variance $1 / \sqrt{m}$, the expected squared column norm diverges to
$+\infty$ as $m \to \infty$. -/
theorem tendsto_integral_norm_sq_gaussianColMeasure_literal_atTop :
    Filter.Tendsto
      (fun m : ℕ ↦ ∫ x : Fin m → ℝ, ∑ i : Fin m, (x i) ^ 2
          ∂gaussianColMeasure m ⟨1 / Real.sqrt (m : ℝ), by positivity⟩)
      Filter.atTop Filter.atTop := by
  simp_rw [integral_norm_sq_gaussianColMeasure_literal]
  exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- Under the literal entry variance $1 / \sqrt{m}$, the expected squared column norm does not
converge to $1$ as $m \to \infty$. -/
theorem not_tendsto_integral_norm_sq_gaussianColMeasure_literal_one :
    ¬ Filter.Tendsto
      (fun m : ℕ ↦ ∫ x : Fin m → ℝ, ∑ i : Fin m, (x i) ^ 2
          ∂gaussianColMeasure m ⟨1 / Real.sqrt (m : ℝ), by positivity⟩)
      Filter.atTop (nhds 1) :=
  not_tendsto_nhds_of_tendsto_atTop tendsto_integral_norm_sq_gaussianColMeasure_literal_atTop 1

/-- Under the repaired entry variance $1 / m$ with $m > 0$, the expected squared column norm
equals $1$ identically. -/
theorem integral_norm_sq_gaussianColMeasure_repaired {m : ℕ} (hm : 0 < m) :
    (∫ x : Fin m → ℝ, ∑ i : Fin m, (x i) ^ 2
        ∂gaussianColMeasure m ⟨1 / (m : ℝ), by positivity⟩) = 1 := by
  refine (integral_norm_sq_gaussianColMeasure m ⟨1 / (m : ℝ), by positivity⟩).trans ?_
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))

/-- Under the repaired entry variance $1 / m$, the expected squared column norm converges to $1$
as $m \to \infty$. -/
theorem tendsto_integral_norm_sq_gaussianColMeasure_repaired_one :
    Filter.Tendsto
      (fun m : ℕ ↦ ∫ x : Fin m → ℝ, ∑ i : Fin m, (x i) ^ 2
          ∂gaussianColMeasure m ⟨1 / (m : ℝ), by positivity⟩)
      Filter.atTop (nhds 1) := by
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with m hm
  exact (integral_norm_sq_gaussianColMeasure_repaired hm).symm

/-- Concrete witness for the entry-variance discrepancy: summing $m > 1$ i.i.d. entries of
variance $1 / \sqrt{m}$ yields expected squared column norm $\sqrt{m} \ne 1$, whereas variance
$1 / m$ yields $1$. -/
theorem gaussian_col_expected_norm_sq_counterexample {m : ℕ} (hm : 1 < m) :
    (m : ℝ) * (1 / Real.sqrt (m : ℝ)) ≠ 1 ∧ (m : ℝ) * (1 / (m : ℝ)) = 1 := by
  have hm1 : (1 : ℝ) < (m : ℝ) := Nat.one_lt_cast.mpr hm
  have hm0 : (0 : ℝ) < (m : ℝ) := lt_trans zero_lt_one hm1
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
  have hsqrt_gt : 1 < Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hm1
  refine ⟨?_, ?_⟩
  · have hmul : (m : ℝ) * (1 / Real.sqrt (m : ℝ)) = Real.sqrt (m : ℝ) := by
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
        Real.mul_self_sqrt hm0.le
      field_simp [ne_of_gt hsqrt_pos]
      linarith
    rw [hmul]
    exact ne_of_gt hsqrt_gt
  · exact mul_one_div_cancel (ne_of_gt hm0)

/-! ### Section V-C: MANOVA Spectral Distribution and Convergence to Marchenko–Pastur -/

/-- The lower spectral edge $r_{-} = (\sqrt{1 - \gamma\beta} - \sqrt{(1 - \gamma)\beta})^2$ of
the MANOVA distribution. -/
noncomputable def manovaEdgeMinus (γ β : ℝ) : ℝ :=
  (Real.sqrt (1 - γ * β) - Real.sqrt ((1 - γ) * β)) ^ 2

/-- Definitional equation for `manovaEdgeMinus`. -/
theorem manovaEdgeMinus_def (γ β : ℝ) :
    manovaEdgeMinus γ β = (Real.sqrt (1 - γ * β) - Real.sqrt ((1 - γ) * β)) ^ 2 := by rfl

/-- The upper spectral edge $r_{+} = (\sqrt{1 - \gamma\beta} + \sqrt{(1 - \gamma)\beta})^2$ of
the MANOVA distribution. -/
noncomputable def manovaEdgePlus (γ β : ℝ) : ℝ :=
  (Real.sqrt (1 - γ * β) + Real.sqrt ((1 - γ) * β)) ^ 2

/-- Definitional equation for `manovaEdgePlus`. -/
theorem manovaEdgePlus_def (γ β : ℝ) :
    manovaEdgePlus γ β = (Real.sqrt (1 - γ * β) + Real.sqrt ((1 - γ) * β)) ^ 2 := by rfl

/-- The MANOVA probability density function
$f_{\mathrm{MANOVA}}(x) = \frac{\sqrt{(x - r_{-})(r_{+} - x)}}{2\pi\beta x (1 - \gamma x)}
\mathbf{1}_{(r_{-}, r_{+})}(x)$. -/
noncomputable def manovaDensity (γ β x : ℝ) : ℝ :=
  if x ∈ Set.Ioo (manovaEdgeMinus γ β) (manovaEdgePlus γ β) then
    Real.sqrt ((x - manovaEdgeMinus γ β) * (manovaEdgePlus γ β - x)) /
      (2 * Real.pi * β * x * (1 - γ * x))
  else 0

/-- Definitional equation for `manovaDensity`. -/
theorem manovaDensity_def (γ β x : ℝ) :
    manovaDensity γ β x =
      if x ∈ Set.Ioo (manovaEdgeMinus γ β) (manovaEdgePlus γ β) then
        Real.sqrt ((x - manovaEdgeMinus γ β) * (manovaEdgePlus γ β - x)) /
          (2 * Real.pi * β * x * (1 - γ * x))
      else 0 := by rfl

/-- The asymptotic condition number $\kappa = r_{+} / r_{-}$ of a subframe following the MANOVA
distribution. -/
noncomputable def manovaConditionNumber (γ β : ℝ) : ℝ :=
  manovaEdgePlus γ β / manovaEdgeMinus γ β

/-- Definitional equation for `manovaConditionNumber`. -/
theorem manovaConditionNumber_def (γ β : ℝ) :
    manovaConditionNumber γ β = manovaEdgePlus γ β / manovaEdgeMinus γ β := by rfl

/-- The lower MANOVA spectral edge is always nonnegative. -/
theorem manovaEdgeMinus_nonneg (γ β : ℝ) : 0 ≤ manovaEdgeMinus γ β := by
  rw [manovaEdgeMinus_def]
  exact sq_nonneg _

/-- For $\gamma < 1$ and $0 < \beta < 1$, the lower MANOVA spectral edge is strictly positive. -/
theorem manovaEdgeMinus_pos {γ β : ℝ} (hγ1 : γ < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) : 0 < manovaEdgeMinus γ β := by
  rw [manovaEdgeMinus_def]
  have hB : 0 ≤ (1 - γ) * β := mul_nonneg (sub_nonneg.mpr hγ1.le) hβ0.le
  have hBA : (1 - γ) * β < 1 - γ * β := by linarith
  have hlt : Real.sqrt ((1 - γ) * β) < Real.sqrt (1 - γ * β) := Real.sqrt_lt_sqrt hB hBA
  exact sq_pos_of_pos (sub_pos.mpr hlt)

/-- For $0 \le \gamma < 1$ and $0 < \beta \le 1$, the lower MANOVA edge is strictly less than the
upper MANOVA edge. -/
theorem manovaEdgeMinus_lt_manovaEdgePlus {γ β : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) : manovaEdgeMinus γ β < manovaEdgePlus γ β := by
  rw [manovaEdgeMinus_def, manovaEdgePlus_def]
  have hA : 0 < 1 - γ * β := by nlinarith
  have hB : 0 < (1 - γ) * β := mul_pos (sub_pos.mpr hγ1) hβ0
  have hsA : 0 < Real.sqrt (1 - γ * β) := Real.sqrt_pos.mpr hA
  have hsB : 0 < Real.sqrt ((1 - γ) * β) := Real.sqrt_pos.mpr hB
  nlinarith

/-- For $\gamma, \beta \in [0, 1]$, the upper MANOVA spectral edge satisfies
$\gamma r_{+} \le 1$. -/
theorem mul_manovaEdgePlus_le_one {γ β : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : γ * manovaEdgePlus γ β ≤ 1 := by
  rw [manovaEdgePlus_def]
  set A : ℝ := 1 - γ * β
  set B : ℝ := (1 - γ) * β
  have hA : 0 ≤ A := by nlinarith
  have hB : 0 ≤ B := mul_nonneg (sub_nonneg.mpr hγ1) hβ0
  have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
  have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
  have hlhs_nonneg : 0 ≤ 2 * γ * Real.sqrt A * Real.sqrt B := by positivity
  have hrhs_nonneg : 0 ≤ 1 - γ * (A + B) := by
    have hdecomp : 1 - γ * (A + B) = (1 - γ) * (1 - γ * β) + γ ^ 2 * β := by
      dsimp only [A, B]
      ring
    rw [hdecomp]
    have h1 : 0 ≤ (1 - γ) * (1 - γ * β) := mul_nonneg (sub_nonneg.mpr hγ1) hA
    have h2 : 0 ≤ γ ^ 2 * β := by positivity
    linarith
  have hsq_le : (2 * γ * Real.sqrt A * Real.sqrt B) ^ 2 ≤ (1 - γ * (A + B)) ^ 2 := by
    have h1 : (2 * γ * Real.sqrt A * Real.sqrt B) ^ 2 = 4 * γ ^ 2 * A * B := by
      calc
        (2 * γ * Real.sqrt A * Real.sqrt B) ^ 2 =
            4 * γ ^ 2 * (Real.sqrt A ^ 2) * (Real.sqrt B ^ 2) := by ring
        _ = 4 * γ ^ 2 * A * B := by rw [hsqA, hsqB]
    have h2 : (1 - γ * (A + B)) ^ 2 - 4 * γ ^ 2 * A * B = (1 - γ - γ * β) ^ 2 := by
      dsimp only [A, B]
      ring
    nlinarith [sq_nonneg (1 - γ - γ * β)]
  have hlin : 2 * γ * Real.sqrt A * Real.sqrt B ≤ 1 - γ * (A + B) := by nlinarith
  have hexpand : γ * (Real.sqrt A + Real.sqrt B) ^ 2 =
      γ * (A + B) + 2 * γ * Real.sqrt A * Real.sqrt B := by
    calc
      γ * (Real.sqrt A + Real.sqrt B) ^ 2 =
          γ * (Real.sqrt A ^ 2 + Real.sqrt B ^ 2) + 2 * γ * Real.sqrt A * Real.sqrt B := by ring
      _ = γ * (A + B) + 2 * γ * Real.sqrt A * Real.sqrt B := by rw [hsqA, hsqB]
  linarith

/-- Denominator guard for the MANOVA density: for $\gamma, \beta \in [0, 1]$ and
$x \in (r_{-}, r_{+})$, we have $1 - \gamma x > 0$. -/
theorem one_sub_mul_pos_of_mem_Ioo_manova {γ β x : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hx : x ∈ Set.Ioo (manovaEdgeMinus γ β) (manovaEdgePlus γ β)) :
    0 < 1 - γ * x := by
  rcases hγ0.eq_or_lt with rfl | hγ_pos
  · norm_num
  · have hmul_lt : γ * x < γ * manovaEdgePlus γ β := mul_lt_mul_of_pos_left hx.2 hγ_pos
    have hmul_le : γ * manovaEdgePlus γ β ≤ 1 := mul_manovaEdgePlus_le_one hγ0 hγ1 hβ0 hβ1
    linarith

/-- For $\gamma \in [0, 1]$ and $\beta \in (0, 1]$, the MANOVA density is nonnegative everywhere
on $\mathbb{R}$. -/
theorem manovaDensity_nonneg {γ β : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (x : ℝ) : 0 ≤ manovaDensity γ β x := by
  rw [manovaDensity_def]
  split_ifs with hx
  · have hx_pos : 0 < x := lt_of_le_of_lt (manovaEdgeMinus_nonneg γ β) hx.1
    have h1gx : 0 < 1 - γ * x := one_sub_mul_pos_of_mem_Ioo_manova hγ0 hγ1 hβ0.le hβ1 hx
    have hden : 0 < 2 * Real.pi * β * x * (1 - γ * x) := by positivity
    exact div_nonneg (Real.sqrt_nonneg _) hden.le
  · exact le_rfl

/-- For $0 \le \gamma < 1$ and $0 < \beta < 1$, the asymptotic MANOVA condition number is
strictly greater than $1$. -/
theorem one_lt_manovaConditionNumber {γ β : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) : 1 < manovaConditionNumber γ β := by
  rw [manovaConditionNumber_def, one_lt_div (manovaEdgeMinus_pos hγ1 hβ0 hβ1)]
  exact manovaEdgeMinus_lt_manovaEdgePlus hγ0 hγ1 hβ0 hβ1.le

/-- At $\gamma = 0$, the lower MANOVA spectral edge reduces to the canonical lower
Marchenko–Pastur edge. -/
@[simp]
theorem manovaEdgeMinus_zero (β : ℝ) :
    manovaEdgeMinus 0 β = ProbabilityTheory.marchenkoPasturLowerEdge β := by
  simp [manovaEdgeMinus_def, ProbabilityTheory.marchenkoPasturLowerEdge_def]

/-- At $\gamma = 0$, the upper MANOVA spectral edge reduces to the canonical upper
Marchenko–Pastur edge. -/
@[simp]
theorem manovaEdgePlus_zero (β : ℝ) :
    manovaEdgePlus 0 β = ProbabilityTheory.marchenkoPasturUpperEdge β := by
  simp [manovaEdgePlus_def, ProbabilityTheory.marchenkoPasturUpperEdge_def]

/-- At $\gamma = 0$ with $\beta > 0$, the MANOVA spectral density reduces to the canonical
Marchenko–Pastur density. -/
theorem manovaDensity_zero {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    manovaDensity 0 β x = ProbabilityTheory.marchenkoPasturDensity β x := by
  simp [manovaDensity_def, ProbabilityTheory.marchenkoPasturDensity_def, hβ]

private lemma continuous_manovaEdgeMinus (β : ℝ) :
    Continuous (fun γ ↦ manovaEdgeMinus γ β) := by
  simp_rw [manovaEdgeMinus_def]
  fun_prop

private lemma continuous_manovaEdgePlus (β : ℝ) :
    Continuous (fun γ ↦ manovaEdgePlus γ β) := by
  simp_rw [manovaEdgePlus_def]
  fun_prop

/-- As the frame aspect ratio $\gamma \to 0$, the lower MANOVA edge converges to the canonical
lower Marchenko–Pastur edge. -/
theorem tendsto_manovaEdgeMinus_zero (β : ℝ) :
    Filter.Tendsto (fun γ ↦ manovaEdgeMinus γ β) (nhds 0)
      (nhds (ProbabilityTheory.marchenkoPasturLowerEdge β)) := by
  rw [← manovaEdgeMinus_zero β]
  exact (continuous_manovaEdgeMinus β).tendsto 0

/-- As the frame aspect ratio $\gamma \to 0$, the upper MANOVA edge converges to the canonical
upper Marchenko–Pastur edge. -/
theorem tendsto_manovaEdgePlus_zero (β : ℝ) :
    Filter.Tendsto (fun γ ↦ manovaEdgePlus γ β) (nhds 0)
      (nhds (ProbabilityTheory.marchenkoPasturUpperEdge β)) := by
  rw [← manovaEdgePlus_zero β]
  exact (continuous_manovaEdgePlus β).tendsto 0

/-- As the frame aspect ratio $\gamma \to 0$, the MANOVA density for $\beta > 0$ at any point
$x$ distinct from the Marchenko–Pastur spectral edges converges to the canonical
Marchenko–Pastur density at $x$. -/
theorem tendsto_manovaDensity_zero {β x : ℝ} (hβ : 0 < β)
    (hx_minus : x ≠ ProbabilityTheory.marchenkoPasturLowerEdge β)
    (hx_plus : x ≠ ProbabilityTheory.marchenkoPasturUpperEdge β) :
    Filter.Tendsto (fun γ ↦ manovaDensity γ β x) (nhds 0)
      (nhds (ProbabilityTheory.marchenkoPasturDensity β x)) := by
  by_cases hx :
      x ∈ Set.Ioo (ProbabilityTheory.marchenkoPasturLowerEdge β)
        (ProbabilityTheory.marchenkoPasturUpperEdge β)
  · have h_ev_mem :
        ∀ᶠ γ in nhds (0 : ℝ), x ∈ Set.Ioo (manovaEdgeMinus γ β) (manovaEdgePlus γ β) := by
      have h1 : ∀ᶠ γ in nhds (0 : ℝ), manovaEdgeMinus γ β < x :=
        (tendsto_manovaEdgeMinus_zero β).eventually (gt_mem_nhds hx.1)
      have h2 : ∀ᶠ γ in nhds (0 : ℝ), x < manovaEdgePlus γ β :=
        (tendsto_manovaEdgePlus_zero β).eventually (lt_mem_nhds hx.2)
      exact h1.and h2
    have h_ev_eq :
        (fun γ ↦ manovaDensity γ β x) =ᶠ[nhds 0]
          fun γ ↦ Real.sqrt ((x - manovaEdgeMinus γ β) * (manovaEdgePlus γ β - x)) /
            (2 * Real.pi * β * x * (1 - γ * x)) := by
      filter_upwards [h_ev_mem] with γ hγ
      simp only [manovaDensity_def, hγ, ↓reduceIte]
    rw [Filter.tendsto_congr' h_ev_eq,
      ProbabilityTheory.marchenkoPasturDensity_of_mem_Ioo hβ hx]
    have hx_pos : 0 < x :=
      lt_of_le_of_lt (ProbabilityTheory.marchenkoPasturLowerEdge_nonneg β) hx.1
    have hdenom : 2 * Real.pi * β * x ≠ 0 := by positivity
    have h_num :
        Filter.Tendsto
          (fun γ ↦ Real.sqrt ((x - manovaEdgeMinus γ β) * (manovaEdgePlus γ β - x)))
          (nhds 0)
          (nhds (Real.sqrt
            ((x - ProbabilityTheory.marchenkoPasturLowerEdge β) *
              (ProbabilityTheory.marchenkoPasturUpperEdge β - x)))) := by
      have h_cont :
          Continuous
            (fun γ ↦ Real.sqrt ((x - manovaEdgeMinus γ β) * (manovaEdgePlus γ β - x))) := by
        have := continuous_manovaEdgeMinus β
        have := continuous_manovaEdgePlus β
        fun_prop
      simpa using h_cont.tendsto 0
    have h_den :
        Filter.Tendsto
          (fun γ ↦ 2 * Real.pi * β * x * (1 - γ * x))
          (nhds 0)
          (nhds (2 * Real.pi * β * x)) := by
      have h_cont : Continuous (fun γ ↦ 2 * Real.pi * β * x * (1 - γ * x)) := by fun_prop
      simpa using h_cont.tendsto 0
    exact h_num.div h_den hdenom
  · have h_out :
        x < ProbabilityTheory.marchenkoPasturLowerEdge β ∨
          ProbabilityTheory.marchenkoPasturUpperEdge β < x := by
      rw [Set.mem_Ioo, not_and_or] at hx
      rcases hx with h1 | h2
      · exact Or.inl (lt_of_le_of_ne (not_lt.mp h1) hx_minus)
      · exact Or.inr (lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hx_plus))
    have h_ev_not_mem :
        ∀ᶠ γ in nhds (0 : ℝ), x ∉ Set.Ioo (manovaEdgeMinus γ β) (manovaEdgePlus γ β) := by
      rcases h_out with hlt | hgt
      · filter_upwards
          [(tendsto_manovaEdgeMinus_zero β).eventually (lt_mem_nhds hlt)] with γ hγ
        exact fun hmem ↦ not_lt_of_gt hγ hmem.1
      · filter_upwards
          [(tendsto_manovaEdgePlus_zero β).eventually (gt_mem_nhds hgt)] with γ hγ
        exact fun hmem ↦ not_lt_of_gt hγ hmem.2
    have h_ev_zero : (fun γ ↦ manovaDensity γ β x) =ᶠ[nhds 0] fun _ ↦ (0 : ℝ) := by
      filter_upwards [h_ev_not_mem] with γ hγ
      simp only [manovaDensity_def, hγ, ↓reduceIte]
    rw [Filter.tendsto_congr' h_ev_zero,
      ProbabilityTheory.marchenkoPasturDensity_of_notMem_Ioo hx]
    exact tendsto_const_nhds

/-- As the frame aspect ratio $\gamma \to 0$, the MANOVA density for $0 < \beta < 1$ converges
pointwise everywhere on $\mathbb{R}$ (including at the Marchenko–Pastur spectral edges) to the
canonical Marchenko–Pastur density. -/
theorem tendsto_manovaDensity_zero_of_lt_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (x : ℝ) :
    Filter.Tendsto (fun γ ↦ manovaDensity γ β x) (nhds 0)
      (nhds (ProbabilityTheory.marchenkoPasturDensity β x)) := by
  let l := ProbabilityTheory.marchenkoPasturLowerEdge β
  let u := ProbabilityTheory.marchenkoPasturUpperEdge β
  by_cases h_ne : x ≠ l ∧ x ≠ u
  · exact tendsto_manovaDensity_zero hβ0 h_ne.1 h_ne.2
  · have h_edge : x = l ∨ x = u := by tauto
    have hlow_pos : 0 < l := by simpa [l] using manovaEdgeMinus_pos zero_lt_one hβ0 hβ1
    have hlow_lt_up : l < u := by
      simpa [l, u] using manovaEdgeMinus_lt_manovaEdgePlus le_rfl zero_lt_one hβ0 hβ1.le
    have hx_pos : 0 < x := by rcases h_edge with rfl | rfl <;> linarith
    have hx_not_mem : x ∉ Set.Ioo l u := by rcases h_edge with rfl | rfl <;> simp
    have hprod_zero : (x - l) * (u - x) = 0 := by rcases h_edge with rfl | rfl <;> simp
    rw [ProbabilityTheory.marchenkoPasturDensity_of_notMem_Ioo hx_not_mem]
    have h1gx : ∀ᶠ γ in nhds (0 : ℝ), 0 < 1 - γ * x := by
      have ht : Filter.Tendsto (fun γ : ℝ ↦ 1 - γ * x) (nhds 0) (nhds 1) := by
        simpa using (by fun_prop : Continuous fun γ : ℝ ↦ 1 - γ * x).tendsto 0
      exact ht.eventually (lt_mem_nhds zero_lt_one)
    refine squeeze_zero' ?_ ?_ (g := fun γ ↦
        Real.sqrt ((x - manovaEdgeMinus γ β) * (manovaEdgePlus γ β - x)) /
          (2 * Real.pi * β * x * (1 - γ * x))) ?_
    · filter_upwards [h1gx] with γ hγ
      rw [manovaDensity_def]; split_ifs
      · exact div_nonneg (Real.sqrt_nonneg _) (by positivity)
      · exact le_rfl
    · filter_upwards [h1gx] with γ hγ
      rw [manovaDensity_def]; split_ifs
      · exact le_rfl
      · exact div_nonneg (Real.sqrt_nonneg _) (by positivity)
    · have h_num :
          Filter.Tendsto
            (fun γ ↦ Real.sqrt ((x - manovaEdgeMinus γ β) * (manovaEdgePlus γ β - x)))
            (nhds 0) (nhds 0) := by
        have := continuous_manovaEdgeMinus β
        have := continuous_manovaEdgePlus β
        simpa [l, u, hprod_zero] using
          (by fun_prop : Continuous fun γ ↦
            Real.sqrt ((x - manovaEdgeMinus γ β) * (manovaEdgePlus γ β - x))).tendsto 0
      have h_den :
          Filter.Tendsto (fun γ ↦ 2 * Real.pi * β * x * (1 - γ * x)) (nhds 0)
            (nhds (2 * Real.pi * β * x)) := by
        simpa using (by fun_prop : Continuous fun γ ↦ 2 * Real.pi * β * x * (1 - γ * x)).tendsto 0
      have hdiv :
          Filter.Tendsto
            (fun γ ↦ Real.sqrt ((x - manovaEdgeMinus γ β) * (manovaEdgePlus γ β - x)) /
              (2 * Real.pi * β * x * (1 - γ * x)))
            (nhds 0) (nhds (0 / (2 * Real.pi * β * x))) := h_num.div h_den (by positivity)
      rwa [zero_div] at hdiv

/-- The asymptotic MANOVA condition number $\kappa = r_{+} / r_{-}$ is invariant under scaling
the frame and subframe dimensions $(m, n, k)$ by a common positive integer $c > 0$. -/
theorem manovaConditionNumber_scale_invariant {c : ℕ} (hc : 0 < c) (m n k : ℕ) :
    manovaConditionNumber
        (frameAspectRatio (c * m) (c * n))
        (subframeAspectRatio (c * m) (c * k)) =
      manovaConditionNumber (frameAspectRatio m n) (subframeAspectRatio m k) := by
  rw [frameAspectRatio_mul_left hc, subframeAspectRatio_mul_left hc]

end Papers.arxiv_2102_03759
