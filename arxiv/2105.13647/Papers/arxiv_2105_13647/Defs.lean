module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Hyuck Hong, Jaeyong Park, Sung-Jin
   Kim, Junil Choi, "Hybrid Beamforming for Intelligent Reflecting Surface Aided Millimeter Wave
   MIMO Systems", arXiv:2105.13647 (v5), https://arxiv.org/abs/2105.13647, DOI:
   https://doi.org/10.1109/TWC.2022.3157880. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PaperLib.Analysis.Matrix.HermitianRayleigh

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Core Definitions for IRS-Aided mmWave MIMO Hybrid Beamforming

This module defines the uniform planar array (UPA) response vectors, Saleh-Valenzuela narrowband
and MIMO-OFDM channel models, intelligent reflecting surface (IRS) reflection matrices, hybrid
beamforming constraints, achievable spectral efficiency, and waterfilling capacity for
`arXiv:2105.13647v5` (Sections II–IV), together with the fundamental UPA asymptotic orthogonality
estimates.

## Main declarations

- `upaVec`, `upaResponse`: normalized `N_h × N_v` UPA array response vectors (Eqs. (4), (17)).
- `norm_star_dotProduct_upaVec_le_horiz`, `norm_star_dotProduct_upaVec_le_vert`,
  `norm_star_dotProduct_upaVec_le_inv_sqrt`: explicit Dirichlet-kernel asymptotic orthogonality
  bounds for UPA array response vectors.
- `ChannelPathData`, `rxArrayMatrix`, `txArrayMatrix`, `gainMatrix`, `svChannel`,
  `ofdmGainMatrix`, `ofdmChannel`: Saleh-Valenzuela narrowband (Eqs. (3), (8)–(9)) and broadband
  MIMO-OFDM (Eqs. (37), (41)) mmWave channel models.
- `IsUnitModulusDiag`, `HasConstantModulus`, `IsSemiUnitary`, `irsReflectionMatrix`,
  `totalChannel`, `effectiveChannel`, `irsSteeringVec`, `proposedIrsMatrix`, `qVec`:
  IRS reflection matrix and combined/effective channel constructions (Section II, Section III.B).
- `frobeniusNormSq`, `spectralEfficiency`, `hybridSpectralEfficiency`, `singularValueOf`,
  `waterfillingRate`, `maxSpectralEfficiency`: Frobenius norm squared, MIMO spectral efficiency
  (Eq. (2)), and maximum supportable spectral efficiency `R_max(H)` (Eq. (7)).
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2105_13647

/-! ### Uniform Planar Array (UPA) Response Vectors and Asymptotic Orthogonality -/

/-- Normalized UPA array response vector `a(f, g) ∈ ℂ^(nH × nV)` (Eq. (17)) with element-spacing
to wavelength ratio `ρ = d / λ` and horizontal/vertical spatial frequencies `(f, g)`. -/
def upaVec (nH nV : ℕ) (ρ f g : ℝ) : Fin nH × Fin nV → ℂ :=
  fun p ↦ ((Real.sqrt ((nH * nV : ℕ) : ℝ) : ℂ)⁻¹) *
    Complex.exp (Complex.I * ((2 * Real.pi * ρ *
      ((p.1 : ℕ) * f + (p.2 : ℕ) * g) : ℝ) : ℂ))

theorem upaVec_def (nH nV : ℕ) (ρ f g : ℝ) :
    upaVec nH nV ρ f g = fun p ↦ ((Real.sqrt ((nH * nV : ℕ) : ℝ) : ℂ)⁻¹) *
      Complex.exp (Complex.I * ((2 * Real.pi * ρ *
        ((p.1 : ℕ) * f + (p.2 : ℕ) * g) : ℝ) : ℂ)) := by rfl

@[simp]
theorem upaVec_apply (nH nV : ℕ) (ρ f g : ℝ) (ih : Fin nH) (iv : Fin nV) :
    upaVec nH nV ρ f g (ih, iv) = ((Real.sqrt ((nH * nV : ℕ) : ℝ) : ℂ)⁻¹) *
      Complex.exp (Complex.I * ((2 * Real.pi * ρ *
        ((ih : ℕ) * f + (iv : ℕ) * g) : ℝ) : ℂ)) := by rfl

/-- UPA array response vector `a(φ, θ)` parameterized by azimuth `φ` and elevation `θ` (Eq. (4)). -/
def upaResponse (nH nV : ℕ) (ρ φ θ : ℝ) : Fin nH × Fin nV → ℂ :=
  upaVec nH nV ρ (Real.sin φ * Real.sin θ) (Real.cos θ)

theorem upaResponse_def (nH nV : ℕ) (ρ φ θ : ℝ) :
    upaResponse nH nV ρ φ θ =
      upaVec nH nV ρ (Real.sin φ * Real.sin θ) (Real.cos θ) := by rfl

@[simp]
theorem upaResponse_apply (nH nV : ℕ) (ρ φ θ : ℝ) (p : Fin nH × Fin nV) :
    upaResponse nH nV ρ φ θ p =
      upaVec nH nV ρ (Real.sin φ * Real.sin θ) (Real.cos θ) p := by rfl

/-- Every entry of `upaVec nH nV ρ f g` has constant modulus `(√(nH * nV))⁻¹`. -/
theorem norm_upaVec_apply (nH nV : ℕ) (ρ f g : ℝ) (p : Fin nH × Fin nV) :
    ‖upaVec nH nV ρ f g p‖ = (Real.sqrt ((nH * nV : ℕ) : ℝ))⁻¹ := by
  rw [upaVec_def, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Every entry of `upaResponse nH nV ρ φ θ` has constant modulus `(√(nH * nV))⁻¹`. -/
theorem norm_upaResponse_apply (nH nV : ℕ) (ρ φ θ : ℝ) (p : Fin nH × Fin nV) :
    ‖upaResponse nH nV ρ φ θ p‖ = (Real.sqrt ((nH * nV : ℕ) : ℝ))⁻¹ :=
  norm_upaVec_apply nH nV ρ _ _ p

/-- Every UPA array response vector on a nonempty array (`0 < nH`, `0 < nV`) has unit `ℓ₂`-norm. -/
theorem sum_norm_sq_upaVec {nH nV : ℕ} (hnH : 0 < nH) (hnV : 0 < nV) (ρ f g : ℝ) :
    ∑ p : Fin nH × Fin nV, ‖upaVec nH nV ρ f g p‖ ^ 2 = 1 := by
  have hpos : (0 : ℝ) < ((nH * nV : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hnH hnV
  simp only [norm_upaVec_apply, inv_pow, Real.sq_sqrt hpos.le, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ hpos.ne'

/-- Every angle-parameterized UPA array response vector has unit `ℓ₂`-norm. -/
theorem sum_norm_sq_upaResponse {nH nV : ℕ} (hnH : 0 < nH) (hnV : 0 < nV) (ρ φ θ : ℝ) :
    ∑ p : Fin nH × Fin nV, ‖upaResponse nH nV ρ φ θ p‖ ^ 2 = 1 :=
  sum_norm_sq_upaVec hnH hnV ρ _ _

/-- Self-inner product `a(f, g)ᴴ a(f, g) = 1` for a nonempty UPA. -/
theorem star_dotProduct_upaVec_self {nH nV : ℕ} (hnH : 0 < nH) (hnV : 0 < nV) (ρ f g : ℝ) :
    star (upaVec nH nV ρ f g) ⬝ᵥ upaVec nH nV ρ f g = 1 := by
  have h : star (upaVec nH nV ρ f g) ⬝ᵥ upaVec nH nV ρ f g =
      ((∑ p : Fin nH × Fin nV, ‖upaVec nH nV ρ f g p‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
      Complex.ofReal_sum, Complex.ofReal_pow]
  rw [h, sum_norm_sq_upaVec hnH hnV ρ f g, Complex.ofReal_one]

/-- Self-inner product `a(φ, θ)ᴴ a(φ, θ) = 1` for a nonempty UPA. -/
theorem star_dotProduct_upaResponse_self {nH nV : ℕ} (hnH : 0 < nH) (hnV : 0 < nV)
    (ρ φ θ : ℝ) :
    star (upaResponse nH nV ρ φ θ) ⬝ᵥ upaResponse nH nV ρ φ θ = 1 :=
  star_dotProduct_upaVec_self hnH hnV ρ _ _

/-- One-dimensional normalized exponential sum `N⁻¹ ∑_{k=0}^{N-1} exp(i ω k)`. -/
def dirichletAvg (N : ℕ) (ω : ℝ) : ℂ :=
  ((N : ℝ) : ℂ)⁻¹ * ∑ k : Fin N, Complex.exp (Complex.I * (((k : ℕ) * ω : ℝ) : ℂ))

theorem dirichletAvg_def (N : ℕ) (ω : ℝ) :
    dirichletAvg N ω =
      ((N : ℝ) : ℂ)⁻¹ * ∑ k : Fin N, Complex.exp (Complex.I * (((k : ℕ) * ω : ℝ) : ℂ)) := by rfl

/-- The 1D normalized exponential sum is bounded in modulus by `1`. -/
theorem norm_dirichletAvg_le_one (N : ℕ) (ω : ℝ) : ‖dirichletAvg N ω‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [dirichletAvg_def]
  · rw [dirichletAvg_def, norm_mul, norm_inv, Complex.norm_real, Real.norm_natCast]
    have hsum : ‖∑ k : Fin N, Complex.exp (Complex.I * (((k : ℕ) * ω : ℝ) : ℂ))‖ ≤ (N : ℝ) := by
      calc ‖∑ k : Fin N, Complex.exp (Complex.I * (((k : ℕ) * ω : ℝ) : ℂ))‖
          ≤ ∑ k : Fin N, ‖Complex.exp (Complex.I * (((k : ℕ) * ω : ℝ) : ℂ))‖ :=
            norm_sum_le _ _
        _ = ∑ _k : Fin N, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        _ = (N : ℝ) := by simp
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, Complex.exp (Complex.I * (((k : ℕ) * ω : ℝ) : ℂ))‖
        ≤ (N : ℝ)⁻¹ * (N : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
      _ = 1 := inv_mul_cancel₀ hNpos.ne'

/-- Explicit Dirichlet-kernel decay bound `‖dirichletAvg N ω‖ ≤ 2 / (N * ‖e^{iω} - 1‖)` whenever
`e^{iω} ≠ 1`. -/
theorem norm_dirichletAvg_le {N : ℕ} (hN : 0 < N) {ω : ℝ}
    (hω : Complex.exp (Complex.I * (ω : ℂ)) ≠ 1) :
    ‖dirichletAvg N ω‖ ≤ 2 / ((N : ℝ) * ‖Complex.exp (Complex.I * (ω : ℂ)) - 1‖) := by
  set z : ℂ := Complex.exp (Complex.I * (ω : ℂ))
  have hz_norm : ‖z‖ = 1 := by
    change ‖Complex.exp (Complex.I * (ω : ℂ))‖ = 1
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hgeom : ∑ k : Fin N, Complex.exp (Complex.I * (((k : ℕ) * ω : ℝ) : ℂ)) =
      ∑ k ∈ Finset.range N, z ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Complex.exp (Complex.I * ((k * ω : ℝ) : ℂ)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hsum_eq : ∑ k ∈ Finset.range N, z ^ k = (z ^ N - 1) / (z - 1) :=
    geom_sum_eq hω N
  have hnum : ‖z ^ N - 1‖ ≤ 2 := by
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, hz_norm, one_pow, norm_one]
      _ = 2 := by norm_num
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hden_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hω)
  rw [dirichletAvg_def, hgeom, hsum_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_natCast,
    norm_div, inv_mul_eq_div, div_div, mul_comm ‖z - 1‖]
  exact div_le_div_of_nonneg_right hnum (mul_pos hNpos hden_pos).le

/-- Product factorization of the inner product of two UPA array response vectors into horizontal
and vertical 1D Dirichlet averages. -/
theorem star_dotProduct_upaVec_eq_mul_dirichletAvg {nH nV : ℕ} (hnH : 0 < nH) (hnV : 0 < nV)
    (ρ f₁ g₁ f₂ g₂ : ℝ) :
    star (upaVec nH nV ρ f₁ g₁) ⬝ᵥ upaVec nH nV ρ f₂ g₂ =
      dirichletAvg nH (2 * Real.pi * ρ * (f₂ - f₁)) *
        dirichletAvg nV (2 * Real.pi * ρ * (g₂ - g₁)) := by
  have hpos : (0 : ℝ) < ((nH * nV : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hnH hnV
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, dirichletAvg_def]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (ih : Fin nH) (iv : Fin nV),
      conj (upaVec nH nV ρ f₁ g₁ (ih, iv)) * upaVec nH nV ρ f₂ g₂ (ih, iv) =
      (((nH : ℝ) : ℂ)⁻¹ *
        Complex.exp (Complex.I * (((ih : ℕ) * (2 * Real.pi * ρ * (f₂ - f₁)) : ℝ) : ℂ))) *
      (((nV : ℝ) : ℂ)⁻¹ *
        Complex.exp (Complex.I * (((iv : ℕ) * (2 * Real.pi * ρ * (g₂ - g₁)) : ℝ) : ℂ))) := by
    intro ih iv
    rw [upaVec_apply, upaVec_apply, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj_arg :
        conj (Complex.I * ((2 * Real.pi * ρ * ((ih : ℕ) * f₁ + (iv : ℕ) * g₁) : ℝ) : ℂ)) =
        -(Complex.I * ((2 * Real.pi * ρ * ((ih : ℕ) * f₁ + (iv : ℕ) * g₁) : ℝ) : ℂ)) := by
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [hconj_arg]
    have hsqrt_sq : ((Real.sqrt ((nH * nV : ℕ) : ℝ) : ℂ)⁻¹) *
        ((Real.sqrt ((nH * nV : ℕ) : ℝ) : ℂ)⁻¹) =
        ((nH : ℝ) : ℂ)⁻¹ * ((nV : ℝ) : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le,
        Nat.cast_mul, Complex.ofReal_mul, mul_inv]
    have hexp : Complex.exp
        (-(Complex.I * ((2 * Real.pi * ρ * ((ih : ℕ) * f₁ + (iv : ℕ) * g₁) : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((2 * Real.pi * ρ * ((ih : ℕ) * f₂ + (iv : ℕ) * g₂) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (((ih : ℕ) * (2 * Real.pi * ρ * (f₂ - f₁)) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((iv : ℕ) * (2 * Real.pi * ρ * (g₂ - g₁)) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc ((Real.sqrt ((nH * nV : ℕ) : ℝ) : ℂ)⁻¹) *
          Complex.exp (-(Complex.I *
            ((2 * Real.pi * ρ * ((ih : ℕ) * f₁ + (iv : ℕ) * g₁) : ℝ) : ℂ))) *
          (((Real.sqrt ((nH * nV : ℕ) : ℝ) : ℂ)⁻¹) *
          Complex.exp (Complex.I *
            ((2 * Real.pi * ρ * ((ih : ℕ) * f₂ + (iv : ℕ) * g₂) : ℝ) : ℂ)))
        = (((Real.sqrt ((nH * nV : ℕ) : ℝ) : ℂ)⁻¹) *
            ((Real.sqrt ((nH * nV : ℕ) : ℝ) : ℂ)⁻¹)) *
          (Complex.exp (-(Complex.I *
            ((2 * Real.pi * ρ * ((ih : ℕ) * f₁ + (iv : ℕ) * g₁) : ℝ) : ℂ))) *
          Complex.exp (Complex.I *
            ((2 * Real.pi * ρ * ((ih : ℕ) * f₂ + (iv : ℕ) * g₂) : ℝ) : ℂ))) := by
            ring
      _ = (((nH : ℝ) : ℂ)⁻¹ * ((nV : ℝ) : ℂ)⁻¹) *
          (Complex.exp (Complex.I * (((ih : ℕ) * (2 * Real.pi * ρ * (f₂ - f₁)) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (((iv : ℕ) * (2 * Real.pi * ρ * (g₂ - g₁)) : ℝ) : ℂ))) := by
            rw [hsqrt_sq, hexp]
      _ = _ := by ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, Finset.mul_sum]

/-- Horizontal decay bound for the inner product of two UPA array response vectors. -/
theorem norm_star_dotProduct_upaVec_le_horiz {nH nV : ℕ} (hnH : 0 < nH) (hnV : 0 < nV)
    {ρ f₁ g₁ f₂ g₂ : ℝ}
    (hf : Complex.exp (Complex.I * ((2 * Real.pi * ρ * (f₂ - f₁) : ℝ) : ℂ)) ≠ 1) :
    ‖star (upaVec nH nV ρ f₁ g₁) ⬝ᵥ upaVec nH nV ρ f₂ g₂‖ ≤
      2 / ((nH : ℝ) * ‖Complex.exp (Complex.I * ((2 * Real.pi * ρ * (f₂ - f₁) : ℝ) : ℂ)) - 1‖) := by
  rw [star_dotProduct_upaVec_eq_mul_dirichletAvg hnH hnV, norm_mul]
  calc ‖dirichletAvg nH _‖ * ‖dirichletAvg nV _‖
      ≤ ‖dirichletAvg nH _‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_dirichletAvg_le_one nV _) (norm_nonneg _)
    _ = ‖dirichletAvg nH _‖ := mul_one _
    _ ≤ _ := norm_dirichletAvg_le hnH hf

/-- Vertical decay bound for the inner product of two UPA array response vectors. -/
theorem norm_star_dotProduct_upaVec_le_vert {nH nV : ℕ} (hnH : 0 < nH) (hnV : 0 < nV)
    {ρ f₁ g₁ f₂ g₂ : ℝ}
    (hg : Complex.exp (Complex.I * ((2 * Real.pi * ρ * (g₂ - g₁) : ℝ) : ℂ)) ≠ 1) :
    ‖star (upaVec nH nV ρ f₁ g₁) ⬝ᵥ upaVec nH nV ρ f₂ g₂‖ ≤
      2 / ((nV : ℝ) * ‖Complex.exp (Complex.I * ((2 * Real.pi * ρ * (g₂ - g₁) : ℝ) : ℂ)) - 1‖) := by
  rw [star_dotProduct_upaVec_eq_mul_dirichletAvg hnH hnV, norm_mul]
  calc ‖dirichletAvg nH _‖ * ‖dirichletAvg nV _‖
      ≤ 1 * ‖dirichletAvg nV _‖ :=
        mul_le_mul_of_nonneg_right (norm_dirichletAvg_le_one nH _) (norm_nonneg _)
    _ = ‖dirichletAvg nV _‖ := one_mul _
    _ ≤ _ := norm_dirichletAvg_le hnV hg

/-- Non-aliasing predicate for two UPA spatial frequency pairs `(f₁, g₁)` and `(f₂, g₂)` with
spacing ratio `ρ = d / λ`: both horizontal and vertical phase increments are non-trivial modulo
`2π`. For continuous independent angles this holds with probability one, guaranteeing `O(1 / √N)`
asymptotic orthogonality as the total array size `N = nH * nV → ∞`. -/
def SpatialFreqNonAliased (ρ f₁ g₁ f₂ g₂ : ℝ) : Prop :=
  Complex.exp (Complex.I * ((2 * Real.pi * ρ * (f₂ - f₁) : ℝ) : ℂ)) ≠ 1 ∧
  Complex.exp (Complex.I * ((2 * Real.pi * ρ * (g₂ - g₁) : ℝ) : ℂ)) ≠ 1

theorem spatialFreqNonAliased_iff (ρ f₁ g₁ f₂ g₂ : ℝ) :
    SpatialFreqNonAliased ρ f₁ g₁ f₂ g₂ ↔
      Complex.exp (Complex.I * ((2 * Real.pi * ρ * (f₂ - f₁) : ℝ) : ℂ)) ≠ 1 ∧
      Complex.exp (Complex.I * ((2 * Real.pi * ρ * (g₂ - g₁) : ℝ) : ℂ)) ≠ 1 := by rfl

theorem SpatialFreqNonAliased.symm {ρ f₁ g₁ f₂ g₂ : ℝ}
    (h : SpatialFreqNonAliased ρ f₁ g₁ f₂ g₂) :
    SpatialFreqNonAliased ρ f₂ g₂ f₁ g₁ := by
  have hneg : ∀ x : ℝ, Complex.exp (Complex.I * ((2 * Real.pi * ρ * x : ℝ) : ℂ)) ≠ 1 →
      Complex.exp (Complex.I * ((2 * Real.pi * ρ * (-x) : ℝ) : ℂ)) ≠ 1 := by
    intro x hx h0
    apply hx
    have : Complex.exp (Complex.I * ((2 * Real.pi * ρ * (-x) : ℝ) : ℂ)) =
        (Complex.exp (Complex.I * ((2 * Real.pi * ρ * x : ℝ) : ℂ)))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; push_cast; ring
    rw [this, inv_eq_one] at h0
    exact h0
  refine ⟨?_, ?_⟩
  · simpa [neg_sub] using hneg (f₂ - f₁) h.1
  · simpa [neg_sub] using hneg (g₂ - g₁) h.2

/-- Non-aliasing predicate for two angle pairs `(φ₁, θ₁)` and `(φ₂, θ₂)`. -/
def AnglePairNonAliased (ρ φ₁ θ₁ φ₂ θ₂ : ℝ) : Prop :=
  SpatialFreqNonAliased ρ (Real.sin φ₁ * Real.sin θ₁) (Real.cos θ₁)
    (Real.sin φ₂ * Real.sin θ₂) (Real.cos θ₂)

theorem anglePairNonAliased_iff (ρ φ₁ θ₁ φ₂ θ₂ : ℝ) :
    AnglePairNonAliased ρ φ₁ θ₁ φ₂ θ₂ ↔
      SpatialFreqNonAliased ρ (Real.sin φ₁ * Real.sin θ₁) (Real.cos θ₁)
        (Real.sin φ₂ * Real.sin θ₂) (Real.cos θ₂) := by rfl

theorem AnglePairNonAliased.symm {ρ φ₁ θ₁ φ₂ θ₂ : ℝ}
    (h : AnglePairNonAliased ρ φ₁ θ₁ φ₂ θ₂) :
    AnglePairNonAliased ρ φ₂ θ₂ φ₁ θ₁ :=
  SpatialFreqNonAliased.symm h

/-- Quantitative `O(1 / √(nH * nV))` asymptotic orthogonality bound: under `SpatialFreqNonAliased`,
the inner product of two UPA array response vectors decays at rate `O(1 / √N)` in total array size
`N = nH * nV`, independently of the aspect ratio `(nH, nV)`. -/
theorem norm_star_dotProduct_upaVec_le_inv_sqrt {nH nV : ℕ} (hnH : 0 < nH) (hnV : 0 < nV)
    {ρ f₁ g₁ f₂ g₂ : ℝ} (h : SpatialFreqNonAliased ρ f₁ g₁ f₂ g₂) :
    ‖star (upaVec nH nV ρ f₁ g₁) ⬝ᵥ upaVec nH nV ρ f₂ g₂‖ ≤
      2 / (Real.sqrt ((nH * nV : ℕ) : ℝ) *
        min ‖Complex.exp (Complex.I * ((2 * Real.pi * ρ * (f₂ - f₁) : ℝ) : ℂ)) - 1‖
            ‖Complex.exp (Complex.I * ((2 * Real.pi * ρ * (g₂ - g₁) : ℝ) : ℂ)) - 1‖) := by
  set cH := ‖Complex.exp (Complex.I * ((2 * Real.pi * ρ * (f₂ - f₁) : ℝ) : ℂ)) - 1‖
  set cV := ‖Complex.exp (Complex.I * ((2 * Real.pi * ρ * (g₂ - g₁) : ℝ) : ℂ)) - 1‖
  set c := min cH cV
  have hcH : 0 < cH := norm_pos_iff.mpr (sub_ne_zero.mpr h.1)
  have hcV : 0 < cV := norm_pos_iff.mpr (sub_ne_zero.mpr h.2)
  have hc : 0 < c := lt_min hcH hcV
  have hsqrt_le_max : Real.sqrt ((nH * nV : ℕ) : ℝ) ≤ max (nH : ℝ) (nV : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨le_max_of_le_left (Nat.cast_nonneg nH), ?_⟩
    rw [Nat.cast_mul, sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (Nat.cast_nonneg _)
      (le_max_of_le_left (Nat.cast_nonneg _))
  have hsqrt_pos : 0 < Real.sqrt ((nH * nV : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos hnH hnV)
  rcases le_total (nH : ℝ) (nV : ℝ) with hle | hle
  · have hsqrt_le : Real.sqrt ((nH * nV : ℕ) : ℝ) ≤ (nV : ℝ) := by
      simpa [max_eq_right hle] using hsqrt_le_max
    calc ‖star (upaVec nH nV ρ f₁ g₁) ⬝ᵥ upaVec nH nV ρ f₂ g₂‖
        ≤ 2 / ((nV : ℝ) * cV) := norm_star_dotProduct_upaVec_le_vert hnH hnV h.2
      _ ≤ 2 / (Real.sqrt ((nH * nV : ℕ) : ℝ) * c) :=
          div_le_div_of_nonneg_left (by norm_num) (mul_pos hsqrt_pos hc)
            (mul_le_mul hsqrt_le (min_le_right _ _) hc.le (Nat.cast_nonneg _))
  · have hsqrt_le : Real.sqrt ((nH * nV : ℕ) : ℝ) ≤ (nH : ℝ) := by
      simpa [max_eq_left hle] using hsqrt_le_max
    calc ‖star (upaVec nH nV ρ f₁ g₁) ⬝ᵥ upaVec nH nV ρ f₂ g₂‖
        ≤ 2 / ((nH : ℝ) * cH) := norm_star_dotProduct_upaVec_le_horiz hnH hnV h.1
      _ ≤ 2 / (Real.sqrt ((nH * nV : ℕ) : ℝ) * c) :=
          div_le_div_of_nonneg_left (by norm_num) (mul_pos hsqrt_pos hc)
            (mul_le_mul hsqrt_le (min_le_left _ _) hc.le (Nat.cast_nonneg _))

/-- Asymptotic orthogonality of UPA array response vectors: for any sequence of UPA shapes
`(nH k, nV k)` with `0 < nH k`, `0 < nV k` and total array size `nH k * nV k → ∞`, non-aliased
UPA vectors satisfy `a(f₁, g₁)ᴴ a(f₂, g₂) → 0`. -/
theorem tendsto_star_dotProduct_upaVec_zero {ι : Type*} {l : Filter ι}
    {nH nV : ι → ℕ} (hpos : ∀ᶠ k in l, 0 < nH k ∧ 0 < nV k)
    (htop : Filter.Tendsto (fun k ↦ nH k * nV k) l Filter.atTop)
    {ρ f₁ g₁ f₂ g₂ : ℝ} (h : SpatialFreqNonAliased ρ f₁ g₁ f₂ g₂) :
    Filter.Tendsto
      (fun k ↦ star (upaVec (nH k) (nV k) ρ f₁ g₁) ⬝ᵥ upaVec (nH k) (nV k) ρ f₂ g₂)
      l (nhds 0) := by
  set c := min ‖Complex.exp (Complex.I * ((2 * Real.pi * ρ * (f₂ - f₁) : ℝ) : ℂ)) - 1‖
      ‖Complex.exp (Complex.I * ((2 * Real.pi * ρ * (g₂ - g₁) : ℝ) : ℂ)) - 1‖
  have hc : 0 < c := lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr h.1))
    (norm_pos_iff.mpr (sub_ne_zero.mpr h.2))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hpos.mono fun k hk ↦ norm_star_dotProduct_upaVec_le_inv_sqrt hk.1 hk.2 h) ?_
  have hsqrt : Filter.Tendsto (fun k ↦ Real.sqrt ((nH k * nV k : ℕ) : ℝ)) l Filter.atTop :=
    Filter.Tendsto.comp Real.tendsto_sqrt_atTop (tendsto_natCast_atTop_atTop.comp htop)
  have hmul : Filter.Tendsto (fun k ↦ Real.sqrt ((nH k * nV k : ℕ) : ℝ) * c) l Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hc hsqrt
  exact tendsto_const_nhds.div_atTop hmul

/-! ### Saleh-Valenzuela mmWave Channel Models (Narrowband & MIMO-OFDM) -/

/-- Path parameters for a Saleh-Valenzuela mmWave channel with `nPath` propagation paths:
complex path gains `gain` and azimuth/elevation AoAs `(azR, elR)` and AoDs `(azT, elT)`. -/
structure ChannelPathData (nPath : ℕ) where
  /-- Complex path gain `α_{i, q}` for each propagation path `q`. -/
  gain : Fin nPath → ℂ
  /-- Receive azimuth angle of arrival `φ^r_{i, q}`. -/
  azR : Fin nPath → ℝ
  /-- Receive elevation angle of arrival `θ^r_{i, q}`. -/
  elR : Fin nPath → ℝ
  /-- Transmit azimuth angle of departure `φ^t_{i, q}`. -/
  azT : Fin nPath → ℝ
  /-- Transmit elevation angle of departure `θ^t_{i, q}`. -/
  elT : Fin nPath → ℝ

/-- Ordering condition `|α_{i, 0}| ≥ |α_{i, 1}| ≥ ⋯` imposed without loss of generality in
Section III.B (Eq. (9)) and Section IV.B (Eq. (41)). -/
def ChannelPathData.IsGainOrdered {nPath : ℕ} (P : ChannelPathData nPath) : Prop :=
  Antitone (fun q : Fin nPath ↦ ‖P.gain q‖)

theorem ChannelPathData.isGainOrdered_iff {nPath : ℕ} (P : ChannelPathData nPath) :
    P.IsGainOrdered ↔ Antitone (fun q : Fin nPath ↦ ‖P.gain q‖) := by rfl

/-- Receive array response matrix `A_r^i ∈ ℂ^(N_r × N_path^i)` (Eq. (8)). -/
def rxArrayMatrix {nPath : ℕ} (nH nV : ℕ) (ρ : ℝ) (P : ChannelPathData nPath) :
    Matrix (Fin nH × Fin nV) (Fin nPath) ℂ :=
  Matrix.of fun p q ↦ upaResponse nH nV ρ (P.azR q) (P.elR q) p

theorem rxArrayMatrix_def {nPath : ℕ} (nH nV : ℕ) (ρ : ℝ) (P : ChannelPathData nPath) :
    rxArrayMatrix nH nV ρ P =
      Matrix.of fun p q ↦ upaResponse nH nV ρ (P.azR q) (P.elR q) p := by rfl

@[simp]
theorem rxArrayMatrix_apply {nPath : ℕ} (nH nV : ℕ) (ρ : ℝ) (P : ChannelPathData nPath)
    (p : Fin nH × Fin nV) (q : Fin nPath) :
    rxArrayMatrix nH nV ρ P p q = upaResponse nH nV ρ (P.azR q) (P.elR q) p := by rfl

/-- Transmit array response matrix `A_t^i ∈ ℂ^(N_t × N_path^i)` (Eq. (8)). -/
def txArrayMatrix {nPath : ℕ} (nH nV : ℕ) (ρ : ℝ) (P : ChannelPathData nPath) :
    Matrix (Fin nH × Fin nV) (Fin nPath) ℂ :=
  Matrix.of fun p q ↦ upaResponse nH nV ρ (P.azT q) (P.elT q) p

theorem txArrayMatrix_def {nPath : ℕ} (nH nV : ℕ) (ρ : ℝ) (P : ChannelPathData nPath) :
    txArrayMatrix nH nV ρ P =
      Matrix.of fun p q ↦ upaResponse nH nV ρ (P.azT q) (P.elT q) p := by rfl

@[simp]
theorem txArrayMatrix_apply {nPath : ℕ} (nH nV : ℕ) (ρ : ℝ) (P : ChannelPathData nPath)
    (p : Fin nH × Fin nV) (q : Fin nPath) :
    txArrayMatrix nH nV ρ P p q = upaResponse nH nV ρ (P.azT q) (P.elT q) p := by rfl

/-- Diagonal complex gain matrix `G_i = diag(α_{i,0}, ..., α_{i,N_path^i - 1})` (Eq. (8)). -/
def gainMatrix {nPath : ℕ} (P : ChannelPathData nPath) : Matrix (Fin nPath) (Fin nPath) ℂ :=
  Matrix.diagonal P.gain

theorem gainMatrix_def {nPath : ℕ} (P : ChannelPathData nPath) :
    gainMatrix P = Matrix.diagonal P.gain := by rfl

@[simp]
theorem gainMatrix_apply {nPath : ℕ} (P : ChannelPathData nPath) (q₁ q₂ : Fin nPath) :
    gainMatrix P q₁ q₂ = if q₁ = q₂ then P.gain q₁ else 0 :=
  Matrix.diagonal_apply P.gain q₁ q₂

/-- Narrowband Saleh-Valenzuela mmWave channel matrix `H_i` (Eq. (3)). -/
def svChannel {nPath : ℕ} (rH rV tH tV : ℕ) (ρ : ℝ) (P : ChannelPathData nPath) :
    Matrix (Fin rH × Fin rV) (Fin tH × Fin tV) ℂ :=
  ∑ q : Fin nPath, P.gain q • Matrix.vecMulVec
    (upaResponse rH rV ρ (P.azR q) (P.elR q))
    (star (upaResponse tH tV ρ (P.azT q) (P.elT q)))

theorem svChannel_def {nPath : ℕ} (rH rV tH tV : ℕ) (ρ : ℝ) (P : ChannelPathData nPath) :
    svChannel rH rV tH tV ρ P =
      ∑ q : Fin nPath, P.gain q • Matrix.vecMulVec
        (upaResponse rH rV ρ (P.azR q) (P.elR q))
        (star (upaResponse tH tV ρ (P.azT q) (P.elT q))) := by rfl

/-- Channel decomposition `H_i = A_r^i G_i (A_t^i)ᴴ` (Eq. (9)). -/
theorem svChannel_eq_mul_gain_mul_conjTranspose {nPath : ℕ} (rH rV tH tV : ℕ) (ρ : ℝ)
    (P : ChannelPathData nPath) :
    svChannel rH rV tH tV ρ P =
      rxArrayMatrix rH rV ρ P * gainMatrix P * (txArrayMatrix tH tV ρ P)ᴴ := by
  ext i j
  rw [gainMatrix_def, Matrix.mul_apply]
  simp only [svChannel_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, Matrix.mul_diagonal, rxArrayMatrix_apply,
    Matrix.conjTranspose_apply, txArrayMatrix_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- Subcarrier phase-shifted path data for MIMO-OFDM subcarrier `k` of `K` subcarriers (Eq. (37)):
replaces `α_{i, q}` by `α_{i, q} * exp(-i 2π q k / K)`. -/
def ofdmPathData {nPath : ℕ} (K : ℕ) (k : Fin K) (P : ChannelPathData nPath) :
    ChannelPathData nPath where
  gain := fun q ↦ P.gain q *
    Complex.exp (-(Complex.I * ((2 * Real.pi * ((q : ℕ) * (k : ℕ) : ℝ) / (K : ℝ) : ℝ) : ℂ)))
  azR := P.azR
  elR := P.elR
  azT := P.azT
  elT := P.elT

@[simp]
theorem ofdmPathData_azR {nPath : ℕ} (K : ℕ) (k : Fin K) (P : ChannelPathData nPath) :
    (ofdmPathData K k P).azR = P.azR := by rfl

@[simp]
theorem ofdmPathData_elR {nPath : ℕ} (K : ℕ) (k : Fin K) (P : ChannelPathData nPath) :
    (ofdmPathData K k P).elR = P.elR := by rfl

@[simp]
theorem ofdmPathData_azT {nPath : ℕ} (K : ℕ) (k : Fin K) (P : ChannelPathData nPath) :
    (ofdmPathData K k P).azT = P.azT := by rfl

@[simp]
theorem ofdmPathData_elT {nPath : ℕ} (K : ℕ) (k : Fin K) (P : ChannelPathData nPath) :
    (ofdmPathData K k P).elT = P.elT := by rfl

@[simp]
theorem norm_ofdmPathData_gain {nPath : ℕ} (K : ℕ) (k : Fin K) (P : ChannelPathData nPath)
    (q : Fin nPath) :
    ‖(ofdmPathData K k P).gain q‖ = ‖P.gain q‖ := by
  change ‖P.gain q * Complex.exp _‖ = ‖P.gain q‖
  rw [norm_mul, show -(Complex.I * ((2 * Real.pi * ((q : ℕ) * (k : ℕ) : ℝ) / (K : ℝ) : ℝ) : ℂ)) =
    ((-(2 * Real.pi * ((q : ℕ) * (k : ℕ) : ℝ) / (K : ℝ)) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Frequency-domain OFDM channel matrix `H_i[k]` at subcarrier `k` (Eq. (37)). -/
def ofdmChannel {nPath : ℕ} (K : ℕ) (k : Fin K) (rH rV tH tV : ℕ) (ρ : ℝ)
    (P : ChannelPathData nPath) : Matrix (Fin rH × Fin rV) (Fin tH × Fin tV) ℂ :=
  svChannel rH rV tH tV ρ (ofdmPathData K k P)

theorem ofdmChannel_def {nPath : ℕ} (K : ℕ) (k : Fin K) (rH rV tH tV : ℕ) (ρ : ℝ)
    (P : ChannelPathData nPath) :
    ofdmChannel K k rH rV tH tV ρ P = svChannel rH rV tH tV ρ (ofdmPathData K k P) := by rfl

/-- Complex gain matrix `G_i[k]` at subcarrier `k` (Eq. (41)). -/
def ofdmGainMatrix {nPath : ℕ} (K : ℕ) (k : Fin K) (P : ChannelPathData nPath) :
    Matrix (Fin nPath) (Fin nPath) ℂ :=
  gainMatrix (ofdmPathData K k P)

theorem ofdmGainMatrix_def {nPath : ℕ} (K : ℕ) (k : Fin K) (P : ChannelPathData nPath) :
    ofdmGainMatrix K k P = gainMatrix (ofdmPathData K k P) := by rfl

/-- Decomposition `H_i[k] = A_r^i G_i[k] (A_t^i)ᴴ` sharing the frequency-independent array response
matrices `A_r^i` and `A_t^i` (Section IV.B). -/
theorem ofdmChannel_eq_mul_gain_mul_conjTranspose {nPath : ℕ} (K : ℕ) (k : Fin K)
    (rH rV tH tV : ℕ) (ρ : ℝ) (P : ChannelPathData nPath) :
    ofdmChannel K k rH rV tH tV ρ P =
      rxArrayMatrix rH rV ρ P * ofdmGainMatrix K k P * (txArrayMatrix tH tV ρ P)ᴴ := by
  simpa [ofdmChannel_def, ofdmGainMatrix_def, rxArrayMatrix_def, txArrayMatrix_def] using
    svChannel_eq_mul_gain_mul_conjTranspose rH rV tH tV ρ (ofdmPathData K k P)

/-! ### IRS Reflection Matrix, Constraints, and Effective Channel -/

/-- IRS phase-shift reflection matrix `Φ = diag(e^{i θ_1}, ..., e^{i θ_M})` (Section II). -/
def irsReflectionMatrix {ι : Type*} [DecidableEq ι] (θ : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun m ↦ Complex.exp (Complex.I * (θ m : ℂ))

theorem irsReflectionMatrix_def {ι : Type*} [DecidableEq ι] (θ : ι → ℝ) :
    irsReflectionMatrix θ =
      Matrix.diagonal fun m ↦ Complex.exp (Complex.I * (θ m : ℂ)) := by rfl

/-- Unit-modulus diagonal constraint for the passive IRS reflection matrix `Φ` (Eq. (5b)). -/
def IsUnitModulusDiag {ι : Type*} [DecidableEq ι] (Φ : Matrix ι ι ℂ) : Prop :=
  ∃ v : ι → ℂ, Φ = Matrix.diagonal v ∧ ∀ m, ‖v m‖ = 1

theorem isUnitModulusDiag_iff {ι : Type*} [DecidableEq ι] (Φ : Matrix ι ι ℂ) :
    IsUnitModulusDiag Φ ↔ ∃ v : ι → ℂ, Φ = Matrix.diagonal v ∧ ∀ m, ‖v m‖ = 1 := by rfl

theorem isUnitModulusDiag_irsReflectionMatrix {ι : Type*} [DecidableEq ι] (θ : ι → ℝ) :
    IsUnitModulusDiag (irsReflectionMatrix θ) := by
  refine ⟨fun m ↦ Complex.exp (Complex.I * (θ m : ℂ)), rfl, fun m ↦ ?_⟩
  dsimp only
  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

/-- Every unit-modulus diagonal matrix is unitary: `Φᴴ Φ = I`. -/
theorem IsUnitModulusDiag.conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Matrix ι ι ℂ} (hΦ : IsUnitModulusDiag Φ) : Φᴴ * Φ = 1 := by
  rcases hΦ with ⟨v, rfl, hv⟩
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, RCLike.star_def]
  split_ifs with h
  · rw [Complex.conj_mul', hv i]; norm_num
  · rfl

/-- Constant-modulus constraint `|[A]_{m, n}| = c` for analog precoders/combiners
(Eqs. (5d)-(5e)). -/
def HasConstantModulus {m n : Type*} (c : ℝ) (A : Matrix m n ℂ) : Prop :=
  ∀ i j, ‖A i j‖ = c

theorem hasConstantModulus_iff {m n : Type*} (c : ℝ) (A : Matrix m n ℂ) :
    HasConstantModulus c A ↔ ∀ i j, ‖A i j‖ = c := by rfl

/-- Semi-unitary (orthonormal columns) constraint `Aᴴ A = I` (Eqs. (8e), (27d), (28b)). -/
def IsSemiUnitary {m n : Type*} [Fintype m] [DecidableEq n] (A : Matrix m n ℂ) : Prop :=
  Aᴴ * A = 1

theorem isSemiUnitary_iff {m n : Type*} [Fintype m] [DecidableEq n] (A : Matrix m n ℂ) :
    IsSemiUnitary A ↔ Aᴴ * A = 1 := by rfl

/-- Total combined channel `H_tot = H_TR + H_IR Φ H_TI` (Section II). -/
def totalChannel {r m t : Type*} [Fintype m]
    (H_TR : Matrix r t ℂ) (H_IR : Matrix r m ℂ) (Φ : Matrix m m ℂ) (H_TI : Matrix m t ℂ) :
    Matrix r t ℂ :=
  H_TR + H_IR * Φ * H_TI

theorem totalChannel_def {r m t : Type*} [Fintype m]
    (H_TR : Matrix r t ℂ) (H_IR : Matrix r m ℂ) (Φ : Matrix m m ℂ) (H_TI : Matrix m t ℂ) :
    totalChannel H_TR H_IR Φ H_TI = H_TR + H_IR * Φ * H_TI := by rfl

/-- Effective channel `H_eff = W_RFᴴ H_tot F_RF` after analog combining and precoding
(Section III.A). -/
def effectiveChannel {r t rRF tRF : Type*} [Fintype r] [Fintype t]
    (W_RF : Matrix r rRF ℂ) (H_tot : Matrix r t ℂ) (F_RF : Matrix t tRF ℂ) :
    Matrix rRF tRF ℂ :=
  W_RFᴴ * H_tot * F_RF

theorem effectiveChannel_def {r t rRF tRF : Type*} [Fintype r] [Fintype t]
    (W_RF : Matrix r rRF ℂ) (H_tot : Matrix r t ℂ) (F_RF : Matrix t tRF ℂ) :
    effectiveChannel W_RF H_tot F_RF = W_RFᴴ * H_tot * F_RF := by rfl

/-- Closed-form IRS steering vector `v = M diag(a_r(φ^r_{TI,j}, θ^r_{TI,j})ᴴ) a_t(φ^t_{IR,0},
θ^t_{IR,0})` from Proposition 1 / Eq. (23). -/
def irsSteeringVec (mH mV : ℕ) (ρ φTI θTI φIR θIR : ℝ) : Fin mH × Fin mV → ℂ :=
  fun p ↦ ((mH * mV : ℕ) : ℂ) *
    (conj (upaResponse mH mV ρ φTI θTI p) * upaResponse mH mV ρ φIR θIR p)

theorem irsSteeringVec_def (mH mV : ℕ) (ρ φTI θTI φIR θIR : ℝ) :
    irsSteeringVec mH mV ρ φTI θTI φIR θIR = fun p ↦
      ((mH * mV : ℕ) : ℂ) *
        (conj (upaResponse mH mV ρ φTI θTI p) * upaResponse mH mV ρ φIR θIR p) := by rfl

@[simp]
theorem irsSteeringVec_apply (mH mV : ℕ) (ρ φTI θTI φIR θIR : ℝ) (p : Fin mH × Fin mV) :
    irsSteeringVec mH mV ρ φTI θTI φIR θIR p =
      ((mH * mV : ℕ) : ℂ) *
        (conj (upaResponse mH mV ρ φTI θTI p) * upaResponse mH mV ρ φIR θIR p) := by rfl

/-- Proposed IRS reflection matrix `Φ = diag(v)` from Proposition 1 and Eq. (23). -/
def proposedIrsMatrix (mH mV : ℕ) (ρ φTI θTI φIR θIR : ℝ) :
    Matrix (Fin mH × Fin mV) (Fin mH × Fin mV) ℂ :=
  Matrix.diagonal (irsSteeringVec mH mV ρ φTI θTI φIR θIR)

theorem proposedIrsMatrix_def (mH mV : ℕ) (ρ φTI θTI φIR θIR : ℝ) :
    proposedIrsMatrix mH mV ρ φTI θTI φIR θIR =
      Matrix.diagonal (irsSteeringVec mH mV ρ φTI θTI φIR θIR) := by rfl

/-- Vector `q_j = H_IR Φ a_r(φ^r_{TI,j}, θ^r_{TI,j})` defined below Eq. (11). -/
def qVec {r m : Type*} [Fintype m]
    (H_IR : Matrix r m ℂ) (Φ : Matrix m m ℂ) (a_r : m → ℂ) : r → ℂ :=
  (H_IR * Φ) *ᵥ a_r

theorem qVec_def {r m : Type*} [Fintype m]
    (H_IR : Matrix r m ℂ) (Φ : Matrix m m ℂ) (a_r : m → ℂ) :
    qVec H_IR Φ a_r = (H_IR * Φ) *ᵥ a_r := by rfl

/-! ### Frobenius Norm, Spectral Efficiency, and Waterfilling Capacity -/

/-- Squared Frobenius norm `‖A‖_F^2 = ∑_{i, j} |A_{i, j}|^2`. -/
def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2

theorem frobeniusNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNormSq A = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by rfl

theorem frobeniusNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem frobeniusNormSq_eq_trace_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    ((frobeniusNormSq A : ℝ) : ℂ) = (Aᴴ * A).trace := by
  simp only [frobeniusNormSq_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, RCLike.star_def, Complex.ofReal_sum, Complex.ofReal_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  exact (Complex.conj_mul' (A i j)).symm

theorem frobeniusNormSq_eq_trace_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    ((frobeniusNormSq A : ℝ) : ℂ) = (A * Aᴴ).trace := by
  rw [frobeniusNormSq_eq_trace_conjTranspose_mul, Matrix.trace_mul_comm]

theorem frobeniusNormSq_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℂ) (A : Matrix m n ℂ) :
    frobeniusNormSq (c • A) = ‖c‖ ^ 2 * frobeniusNormSq A := by
  simp only [frobeniusNormSq_def, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    ← Finset.mul_sum]

theorem frobeniusNormSq_vecMulVec {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℂ) (v : n → ℂ) :
    frobeniusNormSq (Matrix.vecMulVec u v) = (∑ i : m, ‖u i‖ ^ 2) * (∑ j : n, ‖v j‖ ^ 2) := by
  simp only [frobeniusNormSq_def, Matrix.vecMulVec_apply, norm_mul, mul_pow,
    ← Finset.mul_sum, ← Finset.sum_mul]

/-- Squared Euclidean `ℓ₂`-norm `‖x‖_2^2 = ∑_i |x_i|^2` of a coordinate vector. -/
def vecNormSq {n : Type*} [Fintype n] (x : n → ℂ) : ℝ :=
  ∑ i : n, ‖x i‖ ^ 2

theorem vecNormSq_def {n : Type*} [Fintype n] (x : n → ℂ) :
    vecNormSq x = ∑ i : n, ‖x i‖ ^ 2 := by rfl

theorem vecNormSq_nonneg {n : Type*} [Fintype n] (x : n → ℂ) : 0 ≤ vecNormSq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem vecNormSq_eq_re_star_dotProduct {n : Type*} [Fintype n] (x : n → ℂ) :
    vecNormSq x = (star x ⬝ᵥ x).re := by
  simp only [vecNormSq_def, dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Achievable spectral efficiency `R` (Eq. (2) / Eq. (6)) for a channel `H`, combiner `W`,
precoder `F`, and noise variance `σSq = σ_n^2`. -/
def spectralEfficiency {m n s : Type*} [Fintype m] [Fintype n] [Fintype s] [DecidableEq s]
    (σSq : ℝ) (H : Matrix m n ℂ) (W : Matrix m s ℂ) (F : Matrix n s ℂ) : ℝ :=
  Real.logb 2 ((1 + ((σSq : ℂ) • (Wᴴ * W))⁻¹ * (Wᴴ * H * F * (Wᴴ * H * F)ᴴ)).det).re

theorem spectralEfficiency_def {m n s : Type*} [Fintype m] [Fintype n] [Fintype s] [DecidableEq s]
    (σSq : ℝ) (H : Matrix m n ℂ) (W : Matrix m s ℂ) (F : Matrix n s ℂ) :
    spectralEfficiency σSq H W F =
      Real.logb 2 ((1 + ((σSq : ℂ) • (Wᴴ * W))⁻¹ *
        (Wᴴ * H * F * (Wᴴ * H * F)ᴴ)).det).re := by rfl

/-- Hybrid beamforming spectral efficiency (Eq. (2)) for analog/baseband combiners
`(W_RF, W_BB)` and precoders `(F_RF, F_BB)` under total combined channel `H_tot`. -/
def hybridSpectralEfficiency {r t rRF tRF s : Type*}
    [Fintype r] [Fintype t] [Fintype rRF] [Fintype tRF] [Fintype s] [DecidableEq s]
    (σSq : ℝ) (H_tot : Matrix r t ℂ)
    (W_RF : Matrix r rRF ℂ) (W_BB : Matrix rRF s ℂ)
    (F_RF : Matrix t tRF ℂ) (F_BB : Matrix tRF s ℂ) : ℝ :=
  spectralEfficiency σSq H_tot (W_RF * W_BB) (F_RF * F_BB)

theorem hybridSpectralEfficiency_def {r t rRF tRF s : Type*}
    [Fintype r] [Fintype t] [Fintype rRF] [Fintype tRF] [Fintype s] [DecidableEq s]
    (σSq : ℝ) (H_tot : Matrix r t ℂ)
    (W_RF : Matrix r rRF ℂ) (W_BB : Matrix rRF s ℂ)
    (F_RF : Matrix t tRF ℂ) (F_BB : Matrix tRF s ℂ) :
    hybridSpectralEfficiency σSq H_tot W_RF W_BB F_RF F_BB =
      spectralEfficiency σSq H_tot (W_RF * W_BB) (F_RF * F_BB) := by rfl

/-- The `ℓ`-th singular value `σ_ℓ(H)` (0-indexed, descending) of a complex matrix `H`. -/
def singularValueOf {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (H : Matrix m n ℂ) (ℓ : ℕ) : ℝ :=
  (Matrix.toEuclideanLin H).singularValues ℓ

theorem singularValueOf_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (H : Matrix m n ℂ) (ℓ : ℕ) :
    singularValueOf H ℓ = (Matrix.toEuclideanLin H).singularValues ℓ := by rfl

theorem singularValueOf_nonneg {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (H : Matrix m n ℂ) (ℓ : ℕ) :
    0 ≤ singularValueOf H ℓ :=
  LinearMap.singularValues_nonneg _ ℓ

theorem singularValueOf_antitone {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (H : Matrix m n ℂ) :
    Antitone (singularValueOf H) :=
  LinearMap.singularValues_antitone _

/-- Parallel-stream spectral efficiency `∑_{ℓ=0}^{Ns-1} log₂(1 + (p_ℓ / σ_n²) σ_ℓ(H)²)` for a
power allocation `p : Fin Ns → ℝ` (Eq. (7)). -/
def waterfillingRate {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (σSq : ℝ) (Ns : ℕ) (H : Matrix m n ℂ) (p : Fin Ns → ℝ) : ℝ :=
  ∑ ℓ : Fin Ns, Real.logb 2 (1 + p ℓ / σSq * (singularValueOf H ℓ) ^ 2)

theorem waterfillingRate_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (σSq : ℝ) (Ns : ℕ) (H : Matrix m n ℂ) (p : Fin Ns → ℝ) :
    waterfillingRate σSq Ns H p =
      ∑ ℓ : Fin Ns, Real.logb 2 (1 + p ℓ / σSq * (singularValueOf H ℓ) ^ 2) := by rfl

/-- Maximum supportable spectral efficiency `R_max(H)` over `Ns` data streams under transmit power
constraint `Ptx` and noise power `σSq` (Footnote 1 and Eq. (7)). -/
def maxSpectralEfficiency {m n : Type*} [Fintype m] [Fintype n]
    (σSq Ptx : ℝ) (Ns : ℕ) (H : Matrix m n ℂ) : ℝ :=
  sSup { r : ℝ | ∃ (W : Matrix m (Fin Ns) ℂ) (F : Matrix n (Fin Ns) ℂ),
    (Wᴴ * W).PosDef ∧ frobeniusNormSq F ≤ Ptx ∧ r = spectralEfficiency σSq H W F }

theorem maxSpectralEfficiency_def {m n : Type*} [Fintype m] [Fintype n]
    (σSq Ptx : ℝ) (Ns : ℕ) (H : Matrix m n ℂ) :
    maxSpectralEfficiency σSq Ptx Ns H =
      sSup { r : ℝ | ∃ (W : Matrix m (Fin Ns) ℂ) (F : Matrix n (Fin Ns) ℂ),
        (Wᴴ * W).PosDef ∧ frobeniusNormSq F ≤ Ptx ∧ r = spectralEfficiency σSq H W F } := by rfl

/-- Waterfilling power allocation formula `P_ℓ = (η⁻¹ - σ_n² / σ_ℓ²)⁺` (with `P_ℓ = 0` when
`σ_ℓ = 0`), corresponding to Section III.A and Section III.D. -/
def waterfillingPower (σSq η : ℝ) (s : ℝ) : ℝ :=
  if s = 0 then 0 else max (η⁻¹ - σSq / s ^ 2) 0

theorem waterfillingPower_def (σSq η s : ℝ) :
    waterfillingPower σSq η s = if s = 0 then 0 else max (η⁻¹ - σSq / s ^ 2) 0 := by rfl

theorem waterfillingPower_nonneg (σSq η s : ℝ) : 0 ≤ waterfillingPower σSq η s := by
  rw [waterfillingPower_def]
  split_ifs
  · exact le_refl 0
  · exact le_max_right _ _

end Papers.arxiv_2105_13647

end
