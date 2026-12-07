module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mateljević, N. Mutavdžić, "The Boundary
   Schwarz lemma for harmonic and pluriharmonic mappings and some generalisations",
   arXiv:2111.02384, https://arxiv.org/abs/2111.02384. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.PDE.GreenFunction.Ball
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Probability.Distributions.Beta.Symmetric

/-!
# Definitions and Basic API for `arxiv-2111.02384`

Core definitions and foundational properties for M. Mateljević and N. Mutavdžić, *"The Boundary
Schwarz lemma for harmonic and pluriharmonic mappings and some generalisations"*
(`arXiv:2111.02384v5`, source `SchNM_MM_Malay.tex`):

1. Real inner-product adjoint `realAdjoint` on real-linear operators between complex Hilbert spaces
   without registering a global `InnerProductSpace ℝ` instance, avoiding `PiLp` diamonds.
2. Open half-spaces `halfSpace` and `realHalfSpace`, and Hilbert and Banach pluriharmonicity
   (`IsHilbertPluriharmonicOn`, `IsBanachPluriharmonicOn`, Definitions 2.1–2.2 and Section 3).
3. Planar sharp Schwarz lower-bound function `sMinus`, normalized sphere-ratio constant
   `sphereSurfaceConstant` (`σ_*(n)`), and spherical cap polar angle `realSphericalCapAngle`
   (`α(c)`).
4. Hyperbolic Laplace–Beltrami operator `hyperbolicLaplacian`, `IsHyperbolicHarmonicOn`,
   `hyperbolicPoissonKernel`, `hyperbolicPoissonIntegral`, harmonic and hyperbolic-harmonic extremal
   functions `harmonicExtremalUpper`, `harmonicExtremalLower`, `hyperbolicExtremalUpper`,
   `hyperbolicExtremalLower`, Kalaj's constant `kalajConstant` (`C_m`), and Burgeth's constant
   `burgethConstant` (`D_n(a)`).

## Main declarations

* `Papers.«arxiv-2111.02384».realAdjoint`: real adjoint of an `ℝ`-linear bounded operator between
  complex Hilbert spaces.
* `Papers.«arxiv-2111.02384».halfSpace`, `Papers.«arxiv-2111.02384».realHalfSpace`: open
  half-spaces `H(a, v)`.
* `Papers.«arxiv-2111.02384».IsHilbertPluriharmonicOn`,
  `Papers.«arxiv-2111.02384».IsBanachPluriharmonicOn`: pluriharmonic mappings on domains in
  complex Hilbert and Banach spaces.
* `Papers.«arxiv-2111.02384».sMinus`: `s⁻(x) = (2 / π) cot((π / 4)(1 + x))` with monotonicity and
  linear lower bounds.
* `Papers.«arxiv-2111.02384».sphereSurfaceConstant`,
  `Papers.«arxiv-2111.02384».realSphericalCapAngle`: `σ_*(n)` and `α(c)` on `S^{n-1} ⊂ ℝⁿ`.
* `Papers.«arxiv-2111.02384».hyperbolicLaplacian`,
  `Papers.«arxiv-2111.02384».IsHyperbolicHarmonicOn`,
  `Papers.«arxiv-2111.02384».hyperbolicPoissonKernel`,
  `Papers.«arxiv-2111.02384».hyperbolicPoissonIntegral`: hyperbolic-harmonic PDE and Poisson kernel.
* `Papers.«arxiv-2111.02384».harmonicExtremalUpper`, `Papers.«arxiv-2111.02384».kalajConstant`,
  `Papers.«arxiv-2111.02384».burgethConstant`: Burgeth and Kalaj extremal profiles and constants.

## Source correspondence

* `SchNM_MM_Malay.tex:333-404`: real inner-product adjoint, `T_{z_0}(∂𝔹)`, half-space `H(a, v)`.
* `SchNM_MM_Malay.tex:342-360` (Definitions 2.1–2.2), `L889-900`: differentiability, `C¹`,
  holomorphicity, Hilbert and Banach pluriharmonicity.
* `SchNM_MM_Malay.tex:460-487`: `s⁻(x) = (2/π) cot((π/4)(1 + x)) ≥ (1 - x)/2`.
* `SchNM_MM_Malay.tex:689-691`, `L718-724`: harmonicity in `ℝⁿ → H` (`HarmonicOnNhd`) and `C_m`.
* `SchNM_MM_Malay.tex:931-981`, `L1091`: `Δ₀`, `P_hyp`, `σ_*(n)`, `α(c)`, `M_c^n`, `m_c^n`,
  `D_n(a)`.

## Formalization notes

None in the definitions (see `HilbertHalfSpace.lean` and `README.md#formalization-notes` for Lemma
2.7
`\label{LemHil}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2111_02384

open InnerProductSpace Laplacian MeasureTheory Metric Set Real
open scoped ComplexConjugate ContDiff Gradient RealInnerProductSpace

/-! ### 1. Real Inner-Product Adjoint and Half-Spaces -/

section RealAdjoint

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]

/-- The real inner-product adjoint `L* : H₂ →L[ℝ] H₁` of a bounded `ℝ`-linear operator
`L : H₁ →L[ℝ] H₂` between complex Hilbert spaces, satisfying
`Re ⟪L* w, z⟫_ℂ = Re ⟪w, L z⟫_ℂ` for all `z ∈ H₁, w ∈ H₂`. -/
def realAdjoint (L : H₁ →L[ℝ] H₂) : H₂ →L[ℝ] H₁ :=
  let : InnerProductSpace ℝ H₁ := InnerProductSpace.complexToReal
  let : InnerProductSpace ℝ H₂ := InnerProductSpace.complexToReal
  ContinuousLinearMap.adjoint L

theorem realAdjoint_def (L : H₁ →L[ℝ] H₂) :
    realAdjoint L =
      let : InnerProductSpace ℝ H₁ := InnerProductSpace.complexToReal
      let : InnerProductSpace ℝ H₂ := InnerProductSpace.complexToReal
      ContinuousLinearMap.adjoint L := by
  rfl

@[simp]
theorem realAdjoint_inner_left (L : H₁ →L[ℝ] H₂) (w : H₂) (z : H₁) :
    (inner ℂ (realAdjoint L w) z).re = (inner ℂ w (L z)).re := by
  let : InnerProductSpace ℝ H₁ := InnerProductSpace.complexToReal
  let : InnerProductSpace ℝ H₂ := InnerProductSpace.complexToReal
  rw [realAdjoint_def]
  dsimp only
  have hadj := ContinuousLinearMap.adjoint_inner_left L z w
  simpa only [real_inner_eq_re_inner, RCLike.re_to_complex] using hadj

@[simp]
theorem realAdjoint_inner_right (L : H₁ →L[ℝ] H₂) (z : H₁) (w : H₂) :
    (inner ℂ z (realAdjoint L w)).re = (inner ℂ (L z) w).re := by
  rw [← inner_conj_symm z (realAdjoint L w), Complex.conj_re, realAdjoint_inner_left,
    ← inner_conj_symm (L z) w, Complex.conj_re]

@[simp]
theorem norm_realAdjoint (L : H₁ →L[ℝ] H₂) : ‖realAdjoint L‖ = ‖L‖ := by
  let : InnerProductSpace ℝ H₁ := InnerProductSpace.complexToReal
  let : InnerProductSpace ℝ H₂ := InnerProductSpace.complexToReal
  exact LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint L

@[simp]
theorem realAdjoint_id :
    realAdjoint (ContinuousLinearMap.id ℝ H₁) = ContinuousLinearMap.id ℝ H₁ := by
  let : InnerProductSpace ℝ H₁ := InnerProductSpace.complexToReal
  exact ContinuousLinearMap.adjoint_id

@[simp]
theorem realAdjoint_comp (L₂ : H₂ →L[ℝ] H₃) (L₁ : H₁ →L[ℝ] H₂) :
    realAdjoint (L₂.comp L₁) = (realAdjoint L₁).comp (realAdjoint L₂) := by
  let : InnerProductSpace ℝ H₁ := InnerProductSpace.complexToReal
  let : InnerProductSpace ℝ H₂ := InnerProductSpace.complexToReal
  let : InnerProductSpace ℝ H₃ := InnerProductSpace.complexToReal
  exact ContinuousLinearMap.adjoint_comp L₂ L₁

@[simp]
theorem realAdjoint_realAdjoint (L : H₁ →L[ℝ] H₂) : realAdjoint (realAdjoint L) = L := by
  let : InnerProductSpace ℝ H₁ := InnerProductSpace.complexToReal
  let : InnerProductSpace ℝ H₂ := InnerProductSpace.complexToReal
  exact ContinuousLinearMap.adjoint_adjoint L

theorem realAdjoint_eq_iff (L : H₁ →L[ℝ] H₂) (T : H₂ →L[ℝ] H₁) :
    realAdjoint L = T ↔ ∀ z w, (inner ℂ (T w) z).re = (inner ℂ w (L z)).re := by
  constructor
  · rintro rfl z w; exact realAdjoint_inner_left L w z
  · intro h
    ext w
    let : InnerProductSpace ℝ H₁ := InnerProductSpace.complexToReal
    apply ext_inner_right ℝ
    intro z
    rw [real_inner_eq_re_inner, real_inner_eq_re_inner]
    simpa only [RCLike.re_to_complex] using (realAdjoint_inner_left L w z).trans (h z w).symm

end RealAdjoint

section HalfSpaces

/-- Open half-space `H(a, v) = {y ∈ H | Re ⟪y - a, v⟫ < 0}` in a complex inner product space. -/
def halfSpace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (a v : H) : Set H :=
  {y | (inner ℂ v (y - a)).re < 0}

theorem halfSpace_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (a v : H) :
    halfSpace a v = {y | (inner ℂ v (y - a)).re < 0} := by
  rfl

@[simp]
theorem mem_halfSpace_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a v y : H} : y ∈ halfSpace a v ↔ (inner ℂ v (y - a)).re < 0 :=
  Iff.rfl

theorem mem_halfSpace_iff_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a v y : H} : y ∈ halfSpace a v ↔ (inner ℂ (y - a) v).re < 0 := by
  rw [mem_halfSpace_iff, ← inner_conj_symm (y - a) v, Complex.conj_re]

/-- Open half-space `H(a, v) = {y ∈ E | ⟪y - a, v⟫_ℝ < 0}` in a real inner product space. -/
def realHalfSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a v : E) : Set E :=
  {y | inner ℝ (y - a) v < 0}

theorem realHalfSpace_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a v : E) :
    realHalfSpace a v = {y | inner ℝ (y - a) v < 0} := by
  rfl

@[simp]
theorem mem_realHalfSpace_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a v y : E} : y ∈ realHalfSpace a v ↔ inner ℝ (y - a) v < 0 :=
  Iff.rfl

theorem ball_subset_halfSpace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : H} (ha : ‖a‖ = 1) : Metric.ball (0 : H) 1 ⊆ halfSpace a a := by
  intro y hy
  rw [mem_ball_zero_iff] at hy
  rw [mem_halfSpace_iff, inner_sub_right, inner_self_eq_norm_sq_to_K, ha, Complex.sub_re]
  norm_num [Complex.ofReal_one]
  have hre : (inner ℂ a y).re ≤ ‖a‖ * ‖y‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm a y)
  rw [ha, one_mul] at hre
  linarith

theorem ball_subset_realHalfSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : E} (ha : ‖a‖ = 1) : Metric.ball (0 : E) 1 ⊆ realHalfSpace a a := by
  intro y hy
  rw [mem_ball_zero_iff] at hy
  rw [mem_realHalfSpace_iff, inner_sub_left, real_inner_self_eq_norm_sq, ha, one_pow]
  have hre : inner ℝ y a ≤ ‖y‖ * ‖a‖ := real_inner_le_norm y a
  rw [ha, mul_one] at hre
  linarith

end HalfSpaces

/-! ### 2. Pluriharmonicity in Complex Hilbert and Banach Spaces (Def 2.2 & Section 3) -/

section Pluriharmonic

/-- **Hilbert-space pluriharmonicity** (Definition 2.2): a `C²` mapping `f : H₁ → H₂` is
pluriharmonic on `Ω` if for every `w ∈ H₂` and every complex line `t ↦ z₀ + t • v`, the
restriction `t ↦ ⟪w, f (z₀ + t • v)⟫_ℂ` is harmonic on `{t : ℂ | z₀ + t • v ∈ Ω}`. -/
def IsHilbertPluriharmonicOn {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (f : H₁ → H₂) (Ω : Set H₁) : Prop :=
  ContDiffOn ℝ 2 f Ω ∧
    ∀ z₀ v : H₁, ∀ w : H₂,
      HarmonicOnNhd (fun t : ℂ ↦ inner ℂ w (f (z₀ + t • v))) {t : ℂ | z₀ + t • v ∈ Ω}

theorem isHilbertPluriharmonicOn_def {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (f : H₁ → H₂) (Ω : Set H₁) :
    IsHilbertPluriharmonicOn f Ω =
      (ContDiffOn ℝ 2 f Ω ∧
        ∀ z₀ v : H₁, ∀ w : H₂,
          HarmonicOnNhd (fun t : ℂ ↦ inner ℂ w (f (z₀ + t • v))) {t : ℂ | z₀ + t • v ∈ Ω}) := by
  rfl

/-- Real-part harmonicity along radial complex slices `t ↦ t • z₀` of the unit ball. -/
theorem IsHilbertPluriharmonicOn.harmonicOnNhd_re_slice {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {f : H₁ → H₂} (hf : IsHilbertPluriharmonicOn f (Metric.ball 0 1))
    {z₀ : H₁} (hz₀ : ‖z₀‖ = 1) (w : H₂) :
    HarmonicOnNhd (fun t : ℂ ↦ (inner ℂ w (f (t • z₀))).re) (Metric.ball 0 1) := by
  have hline := hf.2 0 z₀ w
  have hset : {t : ℂ | (0 : H₁) + t • z₀ ∈ Metric.ball (0 : H₁) 1} = Metric.ball (0 : ℂ) 1 := by
    ext t
    simp [norm_smul, hz₀]
  rw [hset] at hline
  have hre : HarmonicOnNhd (Complex.reCLM ∘ fun t : ℂ ↦ inner ℂ w (f ((0 : H₁) + t • z₀)))
      (Metric.ball 0 1) := fun t ht ↦ (hline t ht).comp_CLM Complex.reCLM
  have hcomp :
      (Complex.reCLM ∘ fun t : ℂ ↦ inner ℂ w (f ((0 : H₁) + t • z₀))) =
        fun t : ℂ ↦ (inner ℂ w (f (t • z₀))).re := by
    ext t
    simp
  exact hcomp ▸ hre

/-- **Banach-space pluriharmonicity** (Section 3): `f : X → Y` (with `X` complex Banach and
`Y` a `𝕜`-Banach space for `𝕜 = ℝ` or `ℂ`) is pluriharmonic on `Ω` if for every holomorphic curve
`γ : U → Ω` (`U ⊆ ℂ` open) and every `l ∈ Y*`, `l ∘ f ∘ γ` is harmonic on `U`. -/
def IsBanachPluriharmonicOn (𝕜 : Type*) [RCLike 𝕜] {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (f : X → Y) (Ω : Set X) : Prop :=
  ∀ (U : Set ℂ) (γ : ℂ → X), IsOpen U → DifferentiableOn ℂ γ U → MapsTo γ U Ω →
    ∀ l : StrongDual 𝕜 Y, HarmonicOnNhd (fun t : ℂ ↦ l (f (γ t))) U

theorem isBanachPluriharmonicOn_def (𝕜 : Type*) [RCLike 𝕜] {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (f : X → Y) (Ω : Set X) :
    IsBanachPluriharmonicOn 𝕜 f Ω =
      (∀ (U : Set ℂ) (γ : ℂ → X), IsOpen U → DifferentiableOn ℂ γ U → MapsTo γ U Ω →
        ∀ l : StrongDual 𝕜 Y, HarmonicOnNhd (fun t : ℂ ↦ l (f (γ t))) U) := by
  rfl

theorem IsBanachPluriharmonicOn.harmonicOnNhd_re_slice {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {f : X → Y} (hf : IsBanachPluriharmonicOn 𝕜 f (Metric.ball 0 1))
    {b : X} (hb : ‖b‖ = 1) (l : StrongDual 𝕜 Y) :
    HarmonicOnNhd (fun t : ℂ ↦ RCLike.re (l (f (t • b)))) (Metric.ball 0 1) := by
  let γ : ℂ → X := fun t ↦ t • b
  have hγ_diff : DifferentiableOn ℂ γ (Metric.ball (0 : ℂ) 1) :=
    (ContinuousLinearMap.id ℂ ℂ |>.smulRight b).differentiable.differentiableOn
  have hγ_maps : MapsTo γ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : X) 1) := by
    intro t ht
    rw [mem_ball_zero_iff] at ht ⊢
    simpa [γ, norm_smul, hb] using ht
  have hharm := hf (Metric.ball 0 1) γ isOpen_ball hγ_diff hγ_maps l
  have hre : HarmonicOnNhd (RCLike.reCLM (K := 𝕜) ∘ fun t : ℂ ↦ l (f (γ t)))
      (Metric.ball 0 1) := fun t ht ↦ (hharm t ht).comp_CLM (RCLike.reCLM (K := 𝕜))
  have hcomp :
      (RCLike.reCLM (K := 𝕜) ∘ fun t : ℂ ↦ l (f (γ t))) =
        fun t : ℂ ↦ RCLike.re (l (f (t • b))) := by
    ext t
    simp [γ]
  exact hcomp ▸ hre

end Pluriharmonic

/-! ### 3. The Sharp Planar Function `s⁻(x)` -/

section SMinus

/-- The sharp planar Schwarz boundary derivative bound
`s⁻(x) = (2 / π) cot((π / 4)(1 + x))` on `(-1, 1)`. -/
def sMinus (x : ℝ) : ℝ :=
  (2 / Real.pi) * Real.cot ((Real.pi / 4) * (1 + x))

theorem sMinus_def (x : ℝ) :
    sMinus x = (2 / Real.pi) * Real.cot ((Real.pi / 4) * (1 + x)) := by
  rfl

@[simp]
theorem sMinus_zero : sMinus 0 = 2 / Real.pi := by
  rw [sMinus_def, add_zero, mul_one, Real.cot_eq_cos_div_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hsq2]

@[simp]
theorem sMinus_one : sMinus 1 = 0 := by
  rw [sMinus_def, show (Real.pi / 4) * (1 + (1 : ℝ)) = Real.pi / 2 by ring,
    Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, mul_zero]

theorem sMinus_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < sMinus x := by
  rw [sMinus_def, Real.cot_eq_cos_div_sin]
  have h1 : 0 < (Real.pi / 4) * (1 + x) := by nlinarith [Real.pi_pos, hx.1]
  have h2 : (Real.pi / 4) * (1 + x) < Real.pi / 2 := by nlinarith [Real.pi_pos, hx.2]
  have hcos : 0 < Real.cos ((Real.pi / 4) * (1 + x)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  have hsin : 0 < Real.sin ((Real.pi / 4) * (1 + x)) :=
    Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])
  positivity

theorem sMinus_eq_two_div_pi_mul_tan {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    sMinus x = (2 / Real.pi) * ((1 - Real.tan (x * Real.pi / 4)) /
      (1 + Real.tan (x * Real.pi / 4))) := by
  rw [sMinus_def]
  congr 1
  set θ := x * Real.pi / 4
  have hθ : (Real.pi / 4) * (1 + x) = θ + Real.pi / 4 := by dsimp [θ]; ring
  have hθ_lo : -(Real.pi / 2) < θ := by dsimp [θ]; nlinarith [Real.pi_pos, hx.1]
  have hθ_hi : θ < Real.pi / 2 := by dsimp [θ]; nlinarith [Real.pi_pos, hx.2]
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ_lo, hθ_hi⟩
  have hsin_add : Real.sin (θ + Real.pi / 4) =
      (Real.sin θ + Real.cos θ) * (Real.sqrt 2 / 2) := by
    rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
    ring
  have hcos_add : Real.cos (θ + Real.pi / 4) =
      (Real.cos θ - Real.sin θ) * (Real.sqrt 2 / 2) := by
    rw [Real.cos_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
    ring
  have hden : Real.cos θ + Real.sin θ ≠ 0 := by
    have hlt : θ + Real.pi / 4 < Real.pi := by nlinarith [Real.pi_pos, hx.2]
    have hgt : 0 < θ + Real.pi / 4 := by nlinarith [Real.pi_pos, hx.1]
    have hsp := Real.sin_pos_of_pos_of_lt_pi hgt hlt
    rw [hsin_add] at hsp
    intro h0
    rw [add_comm, h0, zero_mul] at hsp
    exact lt_irrefl 0 hsp
  rw [hθ, Real.cot_eq_cos_div_sin, hcos_add, hsin_add, Real.tan_eq_sin_div_cos]
  have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hden2 : 1 + Real.sin θ / Real.cos θ ≠ 0 := by
    rw [one_add_div hcosθ.ne']
    exact div_ne_zero hden hcosθ.ne'
  field_simp [hcosθ.ne', hden, hsq2]
  rw [add_comm (Real.sin θ) (Real.cos θ), mul_div_cancel_right₀ _ hden]

theorem sMinus_strictAntiOn : StrictAntiOn sMinus (Ioc (-1 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [sMinus_def, sMinus_def]
  refine mul_lt_mul_of_pos_left ?_ (div_pos two_pos Real.pi_pos)
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  set α := (Real.pi / 4) * (1 + x)
  set β := (Real.pi / 4) * (1 + y)
  have hαβ : α < β := by dsimp [α, β]; nlinarith [Real.pi_pos]
  have hα0 : 0 < α := by dsimp [α]; nlinarith [Real.pi_pos, hx.1]
  have hβ1 : β ≤ Real.pi / 2 := by dsimp [β]; nlinarith [Real.pi_pos, hy.2]
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hsinβ : 0 < Real.sin β :=
    Real.sin_pos_of_pos_of_lt_pi (hα0.trans hαβ) (by linarith [Real.pi_pos])
  rw [div_lt_div_iff₀ hsinβ hsinα]
  have hdiff : 0 < Real.sin (β - α) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hαβ) (by linarith [Real.pi_pos])
  rw [Real.sin_sub] at hdiff
  linarith

theorem sMinus_eq_two_div_pi_mul_tan_sub {x : ℝ} :
    sMinus x = (2 / Real.pi) * Real.tan ((Real.pi / 4) * (1 - x)) := by
  rw [sMinus_def, show (Real.pi / 4) * (1 + x) = Real.pi / 2 - (Real.pi / 4) * (1 - x) by ring,
    Real.cot_eq_cos_div_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    ← Real.tan_eq_sin_div_cos]

theorem sMinus_ge_one_sub_div_two {x : ℝ} (hx : x ∈ Ioc (-1 : ℝ) 1) :
    (1 - x) / 2 ≤ sMinus x := by
  rw [sMinus_eq_two_div_pi_mul_tan_sub]
  set t := (Real.pi / 4) * (1 - x)
  have ht0 : 0 ≤ t := by dsimp [t]; nlinarith [Real.pi_pos, hx.2]
  have ht1 : t < Real.pi / 2 := by dsimp [t]; nlinarith [Real.pi_pos, hx.1]
  have htan : t ≤ Real.tan t := by
    let g : ℝ → ℝ := fun u ↦ Real.tan u - u
    have hg0 : g 0 = 0 := by simp [g]
    have hg_cont : ContinuousOn g (Icc 0 t) := by
      refine ContinuousOn.sub ?_ continuousOn_id
      have hdiv : ContinuousOn (fun u : ℝ ↦ Real.sin u / Real.cos u) (Icc 0 t) := by
        refine ContinuousOn.div Real.continuous_sin.continuousOn Real.continuous_cos.continuousOn ?_
        intro u hu
        exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hu.1],
          lt_of_le_of_lt hu.2 ht1⟩).ne'
      exact hdiv.congr fun u _ ↦ Real.tan_eq_sin_div_cos u
    have hg_deriv : ∀ u ∈ Ioo 0 t, HasDerivAt g (Real.tan u ^ 2) u := by
      intro u hu
      have hcos : Real.cos u ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hu.1],
          lt_trans hu.2 ht1⟩).ne'
      have h := (Real.hasDerivAt_tan hcos).sub (hasDerivAt_id u)
      refine h.congr_deriv ?_
      rw [Real.tan_eq_sin_div_cos, div_pow, one_div]
      have hsq : Real.cos u ^ 2 + Real.sin u ^ 2 = 1 := Real.cos_sq_add_sin_sq u
      field_simp [hcos]
      linarith
    have hge : g 0 ≤ g t := by
      rcases eq_or_lt_of_le ht0 with ht0' | htp
      · rw [← ht0']
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun u ↦ Real.tan u ^ 2) htp
          hg_cont (fun u hu ↦ hg_deriv u hu)
        have hnonneg : 0 ≤ (g t - g 0) / (t - 0) := hslope ▸ sq_nonneg (Real.tan c)
        have hmul := mul_nonneg hnonneg (sub_pos.mpr htp).le
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr htp.ne')] at hmul
        linarith
    dsimp [g] at hge
    linarith
  have hpi : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  calc (1 - x) / 2 = (2 / Real.pi) * t := by
        dsimp [t]; field_simp [Real.pi_ne_zero]; ring
    _ ≤ (2 / Real.pi) * Real.tan t := mul_le_mul_of_nonneg_left htan hpi.le

theorem sMinus_ge_two_div_pi_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    2 / Real.pi - r ≤ sMinus r := by
  let g : ℝ → ℝ := fun u ↦ sMinus u - (2 / Real.pi - u)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_cont : ContinuousOn g (Icc 0 r) := by
    refine ContinuousOn.sub ?_ (continuousOn_const.sub continuousOn_id)
    refine ContinuousOn.const_mul ?_ _
    have hdiv : ContinuousOn
        (fun u : ℝ ↦ Real.cos ((Real.pi / 4) * (1 + u)) / Real.sin ((Real.pi / 4) * (1 + u)))
        (Icc 0 r) := by
      refine ContinuousOn.div ?_ ?_ ?_
      · exact (Real.continuous_cos.comp
          (continuous_const.mul (continuous_const.add continuous_id))).continuousOn
      · exact (Real.continuous_sin.comp
          (continuous_const.mul (continuous_const.add continuous_id))).continuousOn
      · intro u hu
        have h1 : 0 < (Real.pi / 4) * (1 + u) := by nlinarith [Real.pi_pos, hu.1]
        have h2 : (Real.pi / 4) * (1 + u) < Real.pi := by nlinarith [Real.pi_pos, hu.2, hr1]
        exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
    exact hdiv.congr fun u _ ↦ Real.cot_eq_cos_div_sin ((Real.pi / 4) * (1 + u))
  have hg_deriv : ∀ u ∈ Ioo 0 r,
      HasDerivAt g (1 - (2 * Real.sin ((Real.pi / 4) * (1 + u)) ^ 2)⁻¹) u := by
    intro u hu
    have h1 : 0 < (Real.pi / 4) * (1 + u) := by nlinarith [Real.pi_pos, hu.1]
    have h2 : (Real.pi / 4) * (1 + u) < Real.pi := by nlinarith [Real.pi_pos, hu.2, hr1]
    have hsin : Real.sin ((Real.pi / 4) * (1 + u)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
    have harg : HasDerivAt (fun t : ℝ ↦ (Real.pi / 4) * (1 + t)) (Real.pi / 4) u := by
      simpa using ((hasDerivAt_id u).const_add 1).const_mul (Real.pi / 4)
    have hcot : HasDerivAt (fun t : ℝ ↦ Real.cot ((Real.pi / 4) * (1 + t)))
        (-(Real.sin ((Real.pi / 4) * (1 + u)) ^ 2)⁻¹ * (Real.pi / 4)) u := by
      have hcos_sin := (Real.hasDerivAt_cos ((Real.pi / 4) * (1 + u))).div
        (Real.hasDerivAt_sin ((Real.pi / 4) * (1 + u))) hsin
      have hcot0 : HasDerivAt Real.cot (-(Real.sin ((Real.pi / 4) * (1 + u)) ^ 2)⁻¹)
          ((Real.pi / 4) * (1 + u)) := by
        refine (hcos_sin.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ Real.cot_eq_cos_div_sin y)).congr_deriv ?_
        have hsq : Real.sin ((Real.pi / 4) * (1 + u)) ^ 2 +
            Real.cos ((Real.pi / 4) * (1 + u)) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
        rw [show (-Real.sin ((Real.pi / 4) * (1 + u)) * Real.sin ((Real.pi / 4) * (1 + u)) -
            Real.cos ((Real.pi / 4) * (1 + u)) * Real.cos ((Real.pi / 4) * (1 + u))) /
            Real.sin ((Real.pi / 4) * (1 + u)) ^ 2 =
            -(Real.sin ((Real.pi / 4) * (1 + u)) ^ 2)⁻¹ by
          rw [show -Real.sin ((Real.pi / 4) * (1 + u)) * Real.sin ((Real.pi / 4) * (1 + u)) -
              Real.cos ((Real.pi / 4) * (1 + u)) * Real.cos ((Real.pi / 4) * (1 + u)) = -1 by
            linarith, neg_div, one_div]]
      exact hcot0.comp u harg
    have hs : HasDerivAt sMinus
        ((2 / Real.pi) * (-(Real.sin ((Real.pi / 4) * (1 + u)) ^ 2)⁻¹ * (Real.pi / 4))) u :=
      hcot.const_mul (2 / Real.pi)
    have hrhs : HasDerivAt (fun t : ℝ ↦ 2 / Real.pi - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (2 / Real.pi)
    refine (hs.sub hrhs).congr_deriv ?_
    field_simp [Real.pi_ne_zero, hsin]
    ring
  have hderiv_nonneg : ∀ u ∈ Ioo 0 r,
      0 ≤ 1 - (2 * Real.sin ((Real.pi / 4) * (1 + u)) ^ 2)⁻¹ := by
    intro u hu
    have hlo : Real.pi / 4 ≤ (Real.pi / 4) * (1 + u) := by nlinarith [Real.pi_pos, hu.1]
    have hhi : (Real.pi / 4) * (1 + u) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, hu.2, hr1]
    have hsin_le : Real.sin (Real.pi / 4) ≤ Real.sin ((Real.pi / 4) * (1 + u)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhi hlo
    rw [Real.sin_pi_div_four] at hsin_le
    have hsq : 1 / 2 ≤ Real.sin ((Real.pi / 4) * (1 + u)) ^ 2 := by
      have hpow := sq_le_sq' (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]) hsin_le
      rw [div_pow, Real.sq_sqrt (by norm_num)] at hpow
      linarith
    have hden : 1 ≤ 2 * Real.sin ((Real.pi / 4) * (1 + u)) ^ 2 := by linarith
    have hinv : (2 * Real.sin ((Real.pi / 4) * (1 + u)) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hden
    linarith
  have hge : g 0 ≤ g r := by
    rcases eq_or_lt_of_le hr0 with hr0' | hrp
    · rw [← hr0']
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun u ↦ 1 - (2 * Real.sin ((Real.pi / 4) * (1 + u)) ^ 2)⁻¹) hrp hg_cont
        (fun u hu ↦ hg_deriv u hu)
      have hnonneg : 0 ≤ (g r - g 0) / (r - 0) := hslope ▸ hderiv_nonneg c hc
      have hmul := mul_nonneg hnonneg (sub_pos.mpr hrp).le
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hrp.ne')] at hmul
      linarith
  dsimp [g] at hge
  linarith

end SMinus

/-! ### 4. Spherical Constants, Cap Angle, Hyperbolic Laplacian, and Extremals -/

section ConstantsAndExtremals

/-- Normalized spherical ratio constant `σ_*(n) = σ_{n-2}/σ_{n-1} = Γ(n/2) / (√π Γ((n-1)/2))`
(`SchNM_MM_Malay.tex:974`). -/
def sphereSurfaceConstant (n : ℕ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * (Real.Gamma ((n : ℝ) / 2) / Real.Gamma (((n : ℝ) - 1) / 2))

theorem sphereSurfaceConstant_def (n : ℕ) :
    sphereSurfaceConstant n =
      (Real.sqrt Real.pi)⁻¹ * (Real.Gamma ((n : ℝ) / 2) / Real.Gamma (((n : ℝ) - 1) / 2)) := by
  rfl

theorem sphereSurfaceConstant_pos {n : ℕ} (hn : 2 ≤ n) : 0 < sphereSurfaceConstant n := by
  rw [sphereSurfaceConstant_def]
  have hn' : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hG1 : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (((n : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

theorem sphereSurfaceConstant_eq_roundSphereVolume_div {n : ℕ} (hn : 2 ≤ n) :
    sphereSurfaceConstant n =
      TauCeti.roundSphereVolume (n - 2) / TauCeti.roundSphereVolume (n - 1) := by
  rw [sphereSurfaceConstant_def, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have hn' : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  rw [Nat.cast_sub hn, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_ofNat, Nat.cast_one]
  rw [show ((n : ℝ) - 2 + 1) / 2 = ((n : ℝ) - 1) / 2 by ring,
    show ((n : ℝ) - 1 + 1) / 2 = (n : ℝ) / 2 by ring]
  have hG1 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (((n : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi_sq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpow : Real.pi ^ (((n : ℝ) - 1) / 2) * Real.sqrt Real.pi = Real.pi ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    congr 1; ring
  have hpow_ne : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  field_simp [hG1, hG2, hpi_sq, hpow_ne]
  nlinarith [hpow]

/-- Polar angle `α(c) ∈ [0, π]` of the spherical cap on `S^{n-1} ⊂ ℝⁿ` of normalized uniform
sphere measure `c ∈ (0, 1)`. -/
def realSphericalCapAngle (n : ℕ) (c : ℝ) : ℝ :=
  Real.arccos (-1 + 2 * TauCeti.inverseRegularizedIncompleteBeta
    (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) (1 - c))

theorem realSphericalCapAngle_def (n : ℕ) (c : ℝ) :
    realSphericalCapAngle n c =
      Real.arccos (-1 + 2 * TauCeti.inverseRegularizedIncompleteBeta
        (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) (1 - c)) := by
  rfl

theorem realSphericalCapAngle_mem_Icc (n : ℕ) (c : ℝ) :
    realSphericalCapAngle n c ∈ Set.Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem realSphericalCapAngle_mem_Ioo {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Set.Ioo 0 1) :
    realSphericalCapAngle n c ∈ Set.Ioo 0 Real.pi := by
  have hn' : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have ha : 0 < ((n : ℝ) - 1) / 2 := by linarith
  have hi := TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo ha ha
    (by linarith [hc.2] : 0 < 1 - c) (by linarith [hc.1] : 1 - c < 1)
  rw [realSphericalCapAngle_def]
  exact ⟨Real.arccos_pos.mpr (by linarith [hi.2]), Real.arccos_lt_pi.mpr (by linarith [hi.1])⟩

theorem cos_realSphericalCapAngle {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Set.Ioo 0 1) :
    Real.cos (realSphericalCapAngle n c) =
      -1 + 2 * TauCeti.inverseRegularizedIncompleteBeta
        (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) (1 - c) := by
  have hn' : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have ha : 0 < ((n : ℝ) - 1) / 2 := by linarith
  have hi := TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo ha ha
    (by linarith [hc.2] : 0 < 1 - c) (by linarith [hc.1] : 1 - c < 1)
  rw [realSphericalCapAngle_def, Real.cos_arccos (by linarith [hi.1]) (by linarith [hi.2])]

@[simp]
theorem realSphericalCapAngle_inv_two {n : ℕ} (hn : 2 ≤ n) :
    realSphericalCapAngle n 2⁻¹ = Real.pi / 2 := by
  have hn' : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have ha : 0 < ((n : ℝ) - 1) / 2 := by linarith
  have hsym := TauCeti.regularizedIncompleteBeta_symm ha ha (1 / 2)
  have hhalf : TauCeti.regularizedIncompleteBeta (((n : ℝ) - 1) / 2)
      (((n : ℝ) - 1) / 2) (1 / 2) = 1 / 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsym
    linarith
  have hinv : TauCeti.inverseRegularizedIncompleteBeta (((n : ℝ) - 1) / 2)
      (((n : ℝ) - 1) / 2) (1 / 2) = 1 / 2 := by
    conv_lhs => rw [← hhalf]
    exact TauCeti.inverseRegularizedIncompleteBeta_regularizedIncompleteBeta ha ha
      (by norm_num) (by norm_num)
  rw [realSphericalCapAngle_def, show (1 : ℝ) - 2⁻¹ = 1 / 2 by norm_num, hinv]
  norm_num

theorem realSphericalCapAngle_half {n : ℕ} (hn : 2 ≤ n) :
    realSphericalCapAngle n (1 / 2) = Real.pi / 2 := by
  simpa only [one_div] using realSphericalCapAngle_inv_two hn

/-- Hyperbolic Laplace–Beltrami operator `Δ₀ u(x) = ((1 - ‖x‖²) / 4)(Δ u(x) +
(2(n - 2)/(1 - ‖x‖²)) ⟪x, ∇ u(x)⟫)` on `ℝⁿ`. -/
def hyperbolicLaplacian (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((1 - ‖x‖ ^ 2) / 4) *
    (Δ u x + (2 * ((n : ℝ) - 2) / (1 - ‖x‖ ^ 2)) * inner ℝ x (∇ u x))

theorem hyperbolicLaplacian_def (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicLaplacian n u x =
      ((1 - ‖x‖ ^ 2) / 4) *
        (Δ u x + (2 * ((n : ℝ) - 2) / (1 - ‖x‖ ^ 2)) * inner ℝ x (∇ u x)) := by
  rfl

/-- Hyperbolic-harmonicity on `Ω ⊆ ℝⁿ`: `u` is `C²` on `Ω` and `Δ₀ u = 0` on `Ω`. -/
def IsHyperbolicHarmonicOn (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, hyperbolicLaplacian n u x = 0

theorem isHyperbolicHarmonicOn_def (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsHyperbolicHarmonicOn n u Ω =
      (ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, hyperbolicLaplacian n u x = 0) := by
  rfl

/-- Hyperbolic Poisson kernel on the unit ball of `ℝⁿ` (`SchNM_MM_Malay.tex:940`):
`P_hyp(x, η) = (1 - ‖x‖²)^{n-1} / (σ(S^{n-1}) ‖x - η‖^{2(n-1)})`. -/
def hyperbolicPoissonKernel (n : ℕ) (x η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 - ‖x‖ ^ 2) ^ (n - 1) / (TauCeti.roundSphereVolume (n - 1) * ‖x - η‖ ^ (2 * (n - 1)))

theorem hyperbolicPoissonKernel_def (n : ℕ) (x η : EuclideanSpace ℝ (Fin n)) :
    hyperbolicPoissonKernel n x η =
      (1 - ‖x‖ ^ 2) ^ (n - 1) /
        (TauCeti.roundSphereVolume (n - 1) * ‖x - η‖ ^ (2 * (n - 1))) := by
  rfl

/-- Hyperbolic Poisson integral `P_hyp[g](x) = ∫_{S^{n-1}} P_hyp(x, η) g(η) dσ(η)`. -/
def hyperbolicPoissonIntegral {n : ℕ} (g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    hyperbolicPoissonKernel n x η * g η ∂volume.toSphere

theorem hyperbolicPoissonIntegral_def {n : ℕ}
    (g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicPoissonIntegral g x =
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        hyperbolicPoissonKernel n x η * g η ∂volume.toSphere := by
  rfl

/-- Burgeth extremal upper bound `M_c^n(r)` (`SchNM_MM_Malay.tex:978`, harmonic parameters
`(ν, μ) = (1, n / 2)`). -/
def harmonicExtremalUpper (n : ℕ) (c r : ℝ) : ℝ :=
  2 * sphereSurfaceConstant n * (1 - r ^ 2) *
    (∫ t in (0 : ℝ)..realSphericalCapAngle n c,
      Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((n : ℝ) / 2)) - 1

theorem harmonicExtremalUpper_def (n : ℕ) (c r : ℝ) :
    harmonicExtremalUpper n c r =
      2 * sphereSurfaceConstant n * (1 - r ^ 2) *
        (∫ t in (0 : ℝ)..realSphericalCapAngle n c,
          Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((n : ℝ) / 2)) - 1 := by
  rfl

/-- Burgeth extremal lower bound `m_c^n(r)` (`SchNM_MM_Malay.tex:979`, harmonic parameters
`(ν, μ) = (1, n / 2)`). -/
def harmonicExtremalLower (n : ℕ) (c r : ℝ) : ℝ :=
  2 * sphereSurfaceConstant n * (1 - r ^ 2) *
    (∫ t in (Real.pi - realSphericalCapAngle n c)..Real.pi,
      Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((n : ℝ) / 2)) - 1

theorem harmonicExtremalLower_def (n : ℕ) (c r : ℝ) :
    harmonicExtremalLower n c r =
      2 * sphereSurfaceConstant n * (1 - r ^ 2) *
        (∫ t in (Real.pi - realSphericalCapAngle n c)..Real.pi,
          Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((n : ℝ) / 2)) - 1 := by
  rfl

/-- Burgeth extremal upper bound `M_c^n(r)` (`SchNM_MM_Malay.tex:978`, hyperbolic-harmonic
parameters `(ν, μ) = (n - 1, n - 1)`). -/
def hyperbolicExtremalUpper (n : ℕ) (c r : ℝ) : ℝ :=
  2 * sphereSurfaceConstant n * (1 - r ^ 2) ^ (n - 1) *
    (∫ t in (0 : ℝ)..realSphericalCapAngle n c,
      Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1)) - 1

theorem hyperbolicExtremalUpper_def (n : ℕ) (c r : ℝ) :
    hyperbolicExtremalUpper n c r =
      2 * sphereSurfaceConstant n * (1 - r ^ 2) ^ (n - 1) *
        (∫ t in (0 : ℝ)..realSphericalCapAngle n c,
          Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1)) - 1 := by
  rfl

/-- Burgeth extremal lower bound `m_c^n(r)` (`SchNM_MM_Malay.tex:979`, hyperbolic-harmonic
parameters `(ν, μ) = (n - 1, n - 1)`). -/
def hyperbolicExtremalLower (n : ℕ) (c r : ℝ) : ℝ :=
  2 * sphereSurfaceConstant n * (1 - r ^ 2) ^ (n - 1) *
    (∫ t in (Real.pi - realSphericalCapAngle n c)..Real.pi,
      Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1)) - 1

theorem hyperbolicExtremalLower_def (n : ℕ) (c r : ℝ) :
    hyperbolicExtremalLower n c r =
      2 * sphereSurfaceConstant n * (1 - r ^ 2) ^ (n - 1) *
        (∫ t in (Real.pi - realSphericalCapAngle n c)..Real.pi,
          Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1)) - 1 := by
  rfl

/-- Kalaj's sharp harmonic boundary Schwarz constant `C_m` (`SchNM_MM_Malay.tex:722`). -/
def kalajConstant (m : ℕ) : ℝ :=
  (m.factorial : ℝ) *
    (1 + (m : ℝ) - ((m : ℝ) - 2) *
      ordinaryHypergeometric ((1 / 2 : ℝ)) (1 : ℝ) ((3 + (m : ℝ)) / 2) (-1 : ℝ)) /
    ((2 : ℝ) ^ (3 * (m : ℝ) / 2) *
      Real.Gamma ((1 + (m : ℝ)) / 2) * Real.Gamma ((3 + (m : ℝ)) / 2))

theorem kalajConstant_def (m : ℕ) :
    kalajConstant m =
      (m.factorial : ℝ) *
        (1 + (m : ℝ) - ((m : ℝ) - 2) *
          ordinaryHypergeometric ((1 / 2 : ℝ)) (1 : ℝ) ((3 + (m : ℝ)) / 2) (-1 : ℝ)) /
        ((2 : ℝ) ^ (3 * (m : ℝ) / 2) *
          Real.Gamma ((1 + (m : ℝ)) / 2) * Real.Gamma ((3 + (m : ℝ)) / 2)) := by
  rfl

@[simp]
theorem kalajConstant_two : kalajConstant 2 = 2 / Real.pi := by
  rw [kalajConstant_def]
  norm_num
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    show (5 / 2 : ℝ) = (1 / 2 + 1) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 / 2 + 1 : ℝ) ≠ 0),
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Real.Gamma_one_half_eq]
  have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  field_simp [Real.pi_ne_zero]
  nlinarith [hpi]

/-- Burgeth's general boundary Schwarz constant `D_n(a)` (`SchNM_MM_Malay.tex:1091`), where
`c = (a + 1) / 2`. -/
def burgethConstant (n : ℕ) (a : ℝ) : ℝ :=
  (2 : ℝ) ^ ((2 : ℝ) - (n : ℝ)) * sphereSurfaceConstant n *
    ∫ t in realSphericalCapAngle n ((a + 1) / 2)..Real.pi,
      Real.sin t ^ (n - 2) / Real.sin (t / 2) ^ n

theorem burgethConstant_def (n : ℕ) (a : ℝ) :
    burgethConstant n a =
      (2 : ℝ) ^ ((2 : ℝ) - (n : ℝ)) * sphereSurfaceConstant n *
        ∫ t in realSphericalCapAngle n ((a + 1) / 2)..Real.pi,
          Real.sin t ^ (n - 2) / Real.sin (t / 2) ^ n := by
  rfl

end ConstantsAndExtremals

end Papers.arxiv_2111_02384
end
