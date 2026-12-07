module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuebin Zheng, Bingxin Zhou, Junbin Gao, Yu
   Guang Wang, Pietro Lio, Ming Li, Guido Montufar, "How Framelets Enhance Graph Neural
   Networks", arXiv:2102.06986 (v3), https://arxiv.org/abs/2102.06986. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Undecimated Graph Framelet Definitions and Filter-Bank Preliminaries

This module formalizes the foundational objects from Section 3 (``), Appendix A
(``), and Appendix C (``, ``)
of Xuebin Zheng, Bingxin Zhou, Junbin Gao, Yu Guang Wang, Pietro Liò, Ming Li, and Guido Montúfar,
*How Framelets Enhance Graph Neural Networks* (`arXiv:2102.06986v3`).

## Main declarations

* `Papers.arxiv_2102_06986.graphInner`: complex inner product
  `⟨f, g⟩ = ∑ v, f v * conj (g v)` on `EuclideanSpace ℂ V`, bridged to Mathlib's `⟪g, f⟫_ℂ`.
* `Papers.arxiv_2102_06986.isHermitian_complexLaplacianMatrix` and
  `Papers.arxiv_2102_06986.laplacianMatrix_simpleGraph_one`: complex Hermiticity and
  `SimpleGraph.lapMatrix` bridge for canonical `ElectricalNetwork.ResistorNetwork.laplacianMatrix`.
* `Papers.arxiv_2102_06986.maskFourierSeries`: `1`-periodic Fourier series
  `∑' k : ℤ, h k * exp (-2π i k ξ)` of a complex filter sequence `h : ℤ → ℂ`.
* `Papers.arxiv_2102_06986.SatisfiesRefinement` and
  `Papers.arxiv_2102_06986.SatisfiesL1Refinement`: two-scale refinement equations for spectral
  symbols and for `L¹(ℝ)` scaling functions paired with `ℓ₁(ℤ)` filter banks.
* `Papers.arxiv_2102_06986.haarLowFilterSymbol`,
  `Papers.arxiv_2102_06986.haarHighFilterSymbol`, and
  `Papers.arxiv_2102_06986.haarFilterSymbol_partition_of_unity`: Haar-type low-pass and
  high-pass filter symbols `cos (x / 2)` and `sin (x / 2)`.
* `Papers.arxiv_2102_06986.lowPassFramelet`, `Papers.arxiv_2102_06986.highPassFramelet`,
  `Papers.arxiv_2102_06986.undecimatedFrameletSystem`,
  `Papers.arxiv_2102_06986.lowPassProj`, and `Papers.arxiv_2102_06986.highPassProj`:
  undecimated graph framelets, multi-scale framelet systems, and scale-space frame operators.
* `Papers.arxiv_2102_06986.eigenvectorMatrix`,
  `Papers.arxiv_2102_06986.filterBankLowPassOp`,
  `Papers.arxiv_2102_06986.filterBankHighPassOp`,
  `Papers.arxiv_2102_06986.polyLowPassOp`,
  `Papers.arxiv_2102_06986.polyHighPassOp`, and
  `Papers.arxiv_2102_06986.stackedAnalysisMatrix`: spectral eigenvector matrix, recursive
  filter-bank operators `𝒲^\flat`, polynomial-approximated Laplacian framelet operators `𝒲`,
  and stacked multi-channel matrix `𝒲^\natural`.

## Source correspondence

* `camera_ready.tex:184-213` (``, ``) and `camera_ready.tex:512-555`
  (``, ``, ``, ``):
  graph Hilbert space, filter Fourier series, refinement equations, undecimated framelets,
  undecimated framelet system, and Haar-type filter symbols.
* `camera_ready.tex:616-619` (``): low-pass and high-pass scale operators.
* `camera_ready.tex:688-715` (``) and `camera_ready.tex:753-784`:
  eigenvector matrix `U`, recursive filter-bank operators `𝒲^\flat`, polynomial Laplacian
  operators `𝒲`, and stacked transform matrix `𝒲^\natural`.

## Formalization Notes

In `camera_ready.tex:210, 712, 746, 760`, the multi-scale filter-bank and polynomial products at
scale `j ≥ 2` omit the leading minus sign on `K` (`2^{K+j-1}` in place of `2^{-K+j-1}`
descending to `2^{-K}`); `lowPassScaleProd`, `highPassScaleSymbol`, `polyLowPassChain`, and
`polyHighPassOp` use the dyadic scales `2^{-K+m}` (`0 ≤ m < j`) with integer `K : ℤ` (required
for integer dyadic shifts `K - J` and `K - j` in `README.md#formalization-notes`;
`camera_ready.tex:716` writes real
`K`), while `camera_ready.tex:208, 212, 781` also exhibit minor subscript typos (`2^{-J}` for
`2^{-K}` in `\mathcal{W}_{r,1}`, `{v_{J,p}}` for `{v_{0,p}}`, and repeated `J` in
`\mathcal{W}^\natural`). All literal printed discrepancies are analyzed in
`Papers/arxiv_2102_06986/Errata.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2102_06986

open MeasureTheory Matrix Finset
open scoped FourierTransform InnerProductSpace BigOperators ComplexConjugate

/-! ### 1. Graph `ℓ₂` Space and Weighted Graph Laplacian -/

section GraphHilbertSpace

variable {V : Type*} [Fintype V]

/-- The paper's `ℓ₂(𝒢)` inner product `⟨f, g⟩ := ∑ v, f v * conj (g v)` on `EuclideanSpace ℂ V`,
linear in the first argument and conjugate-linear in the second. -/
noncomputable def graphInner (f g : EuclideanSpace ℂ V) : ℂ :=
  ∑ v : V, f v * conj (g v)

theorem graphInner_def (f g : EuclideanSpace ℂ V) :
    graphInner f g = ∑ v : V, f v * conj (g v) := by rfl

@[simp]
theorem graphInner_eq_inner (f g : EuclideanSpace ℂ V) :
    graphInner f g = ⟪g, f⟫_ℂ := by
  rw [graphInner_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [RCLike.inner_apply]

theorem graphInner_self_eq_norm_sq (f : EuclideanSpace ℂ V) :
    graphInner f f = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
  rw [graphInner_eq_inner, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Fourier coefficient `f̂_ℓ = ⟨f, u_ℓ⟩` of a graph signal `f` with respect to an orthonormal
basis `u` of `EuclideanSpace ℂ V`. -/
noncomputable def graphFourierCoeff {ι : Type*} [Fintype ι]
    (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) (f : EuclideanSpace ℂ V) (ℓ : ι) : ℂ :=
  graphInner f (u ℓ)

theorem graphFourierCoeff_def {ι : Type*} [Fintype ι]
    (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) (f : EuclideanSpace ℂ V) (ℓ : ι) :
    graphFourierCoeff u f ℓ = graphInner f (u ℓ) := by rfl

@[simp]
theorem graphFourierCoeff_eq_inner {ι : Type*} [Fintype ι]
    (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) (f : EuclideanSpace ℂ V) (ℓ : ι) :
    graphFourierCoeff u f ℓ = ⟪u ℓ, f⟫_ℂ := by
  rw [graphFourierCoeff_def, graphInner_eq_inner]

/-- Complexifying `G.laplacianMatrix` yields a Hermitian matrix on `ℂ`, hence admits a complete
orthonormal eigenbasis via `Matrix.IsHermitian.eigenvectorBasis`. -/
theorem isHermitian_complexLaplacianMatrix [DecidableEq V]
    (G : ElectricalNetwork.ResistorNetwork V) :
    (G.laplacianMatrix.map Complex.ofReal).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (congrFun (congrFun G.laplacianMatrix_transpose u) v)

/-- On an unweighted `SimpleGraph V` equipped with unit edge conductances, canonical
`ElectricalNetwork.ResistorNetwork.laplacianMatrix` coincides with `SimpleGraph.lapMatrix ℝ`. -/
theorem laplacianMatrix_simpleGraph_one [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    (H.resistorNetwork 1).laplacianMatrix = H.lapMatrix ℝ := by
  ext u v
  by_cases huv : u = v
  · subst huv
    have hirr : ¬ H.Adj u u := H.loopless.irrefl u
    rw [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply_diag, SimpleGraph.lapMatrix,
      Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply_eq,
      SimpleGraph.adjMatrix_apply]
    simp only [hirr, ↓reduceIte, sub_zero]
    have hcond :
        ∀ w : V, (H.resistorNetwork 1).conductance u w = if H.Adj u w then (1 : ℝ) else 0 := by
      intro w
      by_cases huw : H.Adj u w
      · simp [huw]
      · simp [huw]
    simp_rw [hcond]
    rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 2
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  · rw [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply_ne _ huv, SimpleGraph.lapMatrix,
      Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ huv, zero_sub,
      SimpleGraph.adjMatrix_apply]
    by_cases hadj : H.Adj u v
    · simp [hadj]
    · simp [hadj]

end GraphHilbertSpace

/-! ### 2. Filter Masks, Fourier Series, Scaling Functions, and Refinement Equations -/

section FilterBank

/-- The `1`-periodic Fourier series `ĥ(ξ) := ∑' k : ℤ, h k * exp (-2π i k ξ)` associated with a
complex filter mask `h : ℤ → ℂ`. -/
noncomputable def maskFourierSeries (h : ℤ → ℂ) (ξ : ℝ) : ℂ :=
  ∑' k : ℤ, h k * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ξ : ℂ))

theorem maskFourierSeries_def (h : ℤ → ℂ) (ξ : ℝ) :
    maskFourierSeries h ξ =
      ∑' k : ℤ, h k * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ξ : ℂ)) := by rfl

@[simp]
theorem maskFourierSeries_zero_arg (h : ℤ → ℂ) :
    maskFourierSeries h 0 = ∑' k : ℤ, h k := by
  simp [maskFourierSeries_def]

/-- `maskFourierSeries h` is `1`-periodic on `ℝ`. -/
theorem maskFourierSeries_periodic (h : ℤ → ℂ) :
    Function.Periodic (maskFourierSeries h) 1 := by
  intro ξ
  simp only [maskFourierSeries_def, Complex.ofReal_add, Complex.ofReal_one]
  refine tsum_congr fun k ↦ ?_
  congr 1
  have hexp :
      -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((ξ : ℂ) + 1) =
        -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ξ : ℂ) +
          (-k : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Finite-sum evaluation of `maskFourierSeries` for masks supported in a finite set `S ⊆ ℤ`. -/
theorem maskFourierSeries_eq_sum {h : ℤ → ℂ} (S : Finset ℤ) (hS : ∀ k ∉ S, h k = 0) (ξ : ℝ) :
    maskFourierSeries h ξ =
      ∑ k ∈ S, h k * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ξ : ℂ)) := by
  rw [maskFourierSeries_def]
  exact tsum_eq_sum fun k hk ↦ by simp [hS k hk]

/-- Two-scale refinement relation in the Fourier domain:
`α̂(2ξ) = â(ξ) α̂(ξ)` and `β̂^{(r)}(2ξ) = b̂^{(r)}(ξ) α̂(ξ)` for all `r` and `ξ ∈ ℝ`. -/
def SatisfiesRefinement {n : ℕ} (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ)
    (aHat : ℝ → ℂ) (bHat : Fin n → ℝ → ℂ) : Prop :=
  (∀ ξ : ℝ, αHat (2 * ξ) = aHat ξ * αHat ξ) ∧
    ∀ (r : Fin n) (ξ : ℝ), βHat r (2 * ξ) = bHat r ξ * αHat ξ

theorem satisfiesRefinement_def {n : ℕ} (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ)
    (aHat : ℝ → ℂ) (bHat : Fin n → ℝ → ℂ) :
    SatisfiesRefinement αHat βHat aHat bHat =
      ((∀ ξ : ℝ, αHat (2 * ξ) = aHat ξ * αHat ξ) ∧
        ∀ (r : Fin n) (ξ : ℝ), βHat r (2 * ξ) = bHat r ξ * αHat ξ) := by rfl

@[simp]
theorem satisfiesRefinement_iff {n : ℕ} {αHat : ℝ → ℂ} {βHat : Fin n → ℝ → ℂ}
    {aHat : ℝ → ℂ} {bHat : Fin n → ℝ → ℂ} :
    SatisfiesRefinement αHat βHat aHat bHat ↔
      (∀ ξ : ℝ, αHat (2 * ξ) = aHat ξ * αHat ξ) ∧
        ∀ (r : Fin n) (ξ : ℝ), βHat r (2 * ξ) = bHat r ξ * αHat ξ := by
  rw [satisfiesRefinement_def]

/-- Time-domain `L¹(ℝ)` scaling family `Ψ = {α; β^{(1)}, ..., β^{(n)}}` paired with an `ℓ₁(ℤ)`
filter bank `η = {a; b^{(1)}, ..., b^{(n)}}` satisfying the Fourier refinement equations via
Mathlib's Fourier integral `𝓕` and `maskFourierSeries`. -/
structure SatisfiesL1Refinement {n : ℕ} (α : ℝ → ℂ) (β : Fin n → ℝ → ℂ)
    (a : ℤ → ℂ) (b : Fin n → ℤ → ℂ) : Prop where
  /-- Integrability of the low-pass scaling generator `α ∈ L¹(ℝ)`. -/
  integrable_α : Integrable α volume
  /-- Integrability of each high-pass generator `β^{(r)} ∈ L¹(ℝ)`. -/
  integrable_β : ∀ r : Fin n, Integrable (β r) volume
  /-- Summability of the low-pass mask `a : ℤ → ℂ`. -/
  summable_a : Summable a
  /-- Summability of each high-pass mask `b^{(r)} : ℤ → ℂ`. -/
  summable_b : ∀ r : Fin n, Summable (b r)
  /-- Refinement equations for `(𝓕 α, 𝓕 ∘ β)` and `(maskFourierSeries a, maskFourierSeries ∘ b)`. -/
  refinement : SatisfiesRefinement (𝓕 α) (fun r ↦ 𝓕 (β r))
    (maskFourierSeries a) (fun r ↦ maskFourierSeries (b r))

/-- The Haar-type low-pass filter symbol `â(x) = cos(x / 2)` used in the paper's experiments. -/
noncomputable def haarLowFilterSymbol (x : ℝ) : ℝ := Real.cos (x / 2)

theorem haarLowFilterSymbol_def (x : ℝ) : haarLowFilterSymbol x = Real.cos (x / 2) := by rfl

@[simp]
theorem haarLowFilterSymbol_zero : haarLowFilterSymbol 0 = 1 := by
  simp [haarLowFilterSymbol_def]

/-- The Haar-type single high-pass filter symbol `b̂^{(1)}(x) = sin(x / 2)` used in the paper's
experiments. -/
noncomputable def haarHighFilterSymbol (x : ℝ) : ℝ := Real.sin (x / 2)

theorem haarHighFilterSymbol_def (x : ℝ) : haarHighFilterSymbol x = Real.sin (x / 2) := by rfl

@[simp]
theorem haarHighFilterSymbol_zero : haarHighFilterSymbol 0 = 0 := by
  simp [haarHighFilterSymbol_def]

/-- The Haar-type filter bank `(cos(x / 2), sin(x / 2))` satisfies the partition-of-unity
identity `|â(x)|² + |b̂^{(1)}(x)|² = 1` for every `x ∈ ℝ`. -/
theorem haarFilterSymbol_partition_of_unity (x : ℝ) :
    haarLowFilterSymbol x ^ 2 + haarHighFilterSymbol x ^ 2 = 1 := by
  rw [haarLowFilterSymbol_def, haarHighFilterSymbol_def]
  exact Real.cos_sq_add_sin_sq (x / 2)

end FilterBank

/-! ### 3. Undecimated Graph Framelets, Framelet System, and Scale Projections -/

section UndecimatedFramelets

variable {V ι : Type*} [Fintype V] [Fintype ι]

/-- Undecimated low-pass graph framelet `φ_{j, p}` at integer scale `j ∈ ℤ` centered at vertex
`p ∈ V`, defined by `φ_{j, p}(v) = ∑ ℓ, α̂(λ_ℓ / 2^j) * conj (u_ℓ(p)) * u_ℓ(v)`. -/
noncomputable def lowPassFramelet (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))
    (lam : ι → ℝ) (αHat : ℝ → ℂ) (j : ℤ) (p : V) : EuclideanSpace ℂ V :=
  WithLp.toLp 2 fun v ↦
    ∑ ℓ : ι, αHat (lam ℓ / (2 : ℝ) ^ j) * conj (u ℓ p) * u ℓ v

theorem lowPassFramelet_def (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))
    (lam : ι → ℝ) (αHat : ℝ → ℂ) (j : ℤ) (p : V) :
    lowPassFramelet u lam αHat j p =
      WithLp.toLp 2 fun v ↦
        ∑ ℓ : ι, αHat (lam ℓ / (2 : ℝ) ^ j) * conj (u ℓ p) * u ℓ v := by rfl

@[simp]
theorem lowPassFramelet_apply (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))
    (lam : ι → ℝ) (αHat : ℝ → ℂ) (j : ℤ) (p v : V) :
    lowPassFramelet u lam αHat j p v =
      ∑ ℓ : ι, αHat (lam ℓ / (2 : ℝ) ^ j) * conj (u ℓ p) * u ℓ v := by rfl

theorem lowPassFramelet_eq_sum_smul (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))
    (lam : ι → ℝ) (αHat : ℝ → ℂ) (j : ℤ) (p : V) :
    lowPassFramelet u lam αHat j p =
      ∑ ℓ : ι, (αHat (lam ℓ / (2 : ℝ) ^ j) * conj (u ℓ p)) • u ℓ := by
  ext v
  simp [Finset.sum_apply, smul_eq_mul, mul_assoc]

/-- Undecimated high-pass graph framelet `ψ_{j, p}^r` for high-pass channel `r : Fin n`, scale
`j ∈ ℤ`, and vertex `p ∈ V`. -/
noncomputable def highPassFramelet (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))
    (lam : ι → ℝ) {n : ℕ} (βHat : Fin n → ℝ → ℂ) (r : Fin n) (j : ℤ) (p : V) :
    EuclideanSpace ℂ V :=
  WithLp.toLp 2 fun v ↦
    ∑ ℓ : ι, βHat r (lam ℓ / (2 : ℝ) ^ j) * conj (u ℓ p) * u ℓ v

theorem highPassFramelet_def (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))
    (lam : ι → ℝ) {n : ℕ} (βHat : Fin n → ℝ → ℂ) (r : Fin n) (j : ℤ) (p : V) :
    highPassFramelet u lam βHat r j p =
      WithLp.toLp 2 fun v ↦
        ∑ ℓ : ι, βHat r (lam ℓ / (2 : ℝ) ^ j) * conj (u ℓ p) * u ℓ v := by rfl

@[simp]
theorem highPassFramelet_apply (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))
    (lam : ι → ℝ) {n : ℕ} (βHat : Fin n → ℝ → ℂ) (r : Fin n) (j : ℤ) (p v : V) :
    highPassFramelet u lam βHat r j p v =
      ∑ ℓ : ι, βHat r (lam ℓ / (2 : ℝ) ^ j) * conj (u ℓ p) * u ℓ v := by rfl

theorem highPassFramelet_eq_sum_smul (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))
    (lam : ι → ℝ) {n : ℕ} (βHat : Fin n → ℝ → ℂ) (r : Fin n) (j : ℤ) (p : V) :
    highPassFramelet u lam βHat r j p =
      ∑ ℓ : ι, (βHat r (lam ℓ / (2 : ℝ) ^ j) * conj (u ℓ p)) • u ℓ := by
  ext v
  simp [Finset.sum_apply, smul_eq_mul, mul_assoc]

/-- Index type for the undecimated graph framelet system `UFS_{J₁}^J(Ψ, η; 𝒢)` across low-pass
centers `p ∈ V` at coarse scale `J₁` and high-pass centers `(j, r, p)` for `j ∈ [J₁, J]`,
`r : Fin n`, and `p ∈ V`. -/
abbrev UFSIndex (J₁ J : ℤ) (n : ℕ) (V : Type*) :=
  V ⊕ ( ↑(Finset.Icc J₁ J) × Fin n × V )

/-- The undecimated graph framelet system `UFS_{J₁}^J(Ψ, η; 𝒢)` indexed by `UFSIndex J₁ J n V`,
enabling direct use with `FiniteFrame.IsParseval ℂ`. -/
noncomputable def undecimatedFrameletSystem (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))
    (lam : ι → ℝ) {n : ℕ} (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ) (J₁ J : ℤ) :
    UFSIndex J₁ J n V → EuclideanSpace ℂ V
  | Sum.inl p => lowPassFramelet u lam αHat J₁ p
  | Sum.inr ⟨j, r, p⟩ => highPassFramelet u lam βHat r j.1 p

@[simp]
theorem undecimatedFrameletSystem_inl (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))
    (lam : ι → ℝ) {n : ℕ} (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ) (J₁ J : ℤ) (p : V) :
    undecimatedFrameletSystem u lam αHat βHat J₁ J (Sum.inl p) =
      lowPassFramelet u lam αHat J₁ p := by rfl

@[simp]
theorem undecimatedFrameletSystem_inr (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))
    (lam : ι → ℝ) {n : ℕ} (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ) (J₁ J : ℤ)
    (j : ↑(Finset.Icc J₁ J)) (r : Fin n) (p : V) :
    undecimatedFrameletSystem u lam αHat βHat J₁ J (Sum.inr ⟨j, r, p⟩) =
      highPassFramelet u lam βHat r j.1 p := by rfl

/-- Expanding the squared frame-analysis sum of `undecimatedFrameletSystem` into its low-pass
sum at scale `J₁` plus its multi-scale high-pass sums across `j ∈ Finset.Icc J₁ J`. -/
theorem sum_undecimatedFrameletSystem_norm_sq (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))
    (lam : ι → ℝ) {n : ℕ} (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ) (J₁ J : ℤ)
    (f : EuclideanSpace ℂ V) :
    (∑ idx : UFSIndex J₁ J n V,
        ‖⟪undecimatedFrameletSystem u lam αHat βHat J₁ J idx, f⟫_ℂ‖ ^ 2) =
      (∑ p : V, ‖graphInner f (lowPassFramelet u lam αHat J₁ p)‖ ^ 2) +
        ∑ j ∈ Finset.Icc J₁ J, ∑ r : Fin n, ∑ p : V,
          ‖graphInner f (highPassFramelet u lam βHat r j p)‖ ^ 2 := by
  rw [Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp
  · rw [Fintype.sum_prod_type]
    have hcoe :
        (∑ j : ↑(Finset.Icc J₁ J), ∑ rp : Fin n × V,
            ‖⟪undecimatedFrameletSystem u lam αHat βHat J₁ J (Sum.inr (j, rp)), f⟫_ℂ‖ ^ 2) =
          ∑ j ∈ Finset.Icc J₁ J, ∑ rp : Fin n × V,
            ‖⟪highPassFramelet u lam βHat rp.1 j rp.2, f⟫_ℂ‖ ^ 2 := by
      rw [← Finset.sum_coe_sort (Finset.Icc J₁ J)]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ⟨r, p⟩ _ ↦ ?_
      simp
    rw [hcoe]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    simp

/-- Low-pass scale operator `P_{Φ_j}(f) := ∑_{p ∈ V} ⟨f, φ_{j, p}⟩ φ_{j, p}` at scale `j ∈ ℤ`. -/
noncomputable def lowPassProj (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))
    (lam : ι → ℝ) (αHat : ℝ → ℂ) (j : ℤ) (f : EuclideanSpace ℂ V) : EuclideanSpace ℂ V :=
  ∑ p : V, graphInner f (lowPassFramelet u lam αHat j p) • lowPassFramelet u lam αHat j p

theorem lowPassProj_def (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))
    (lam : ι → ℝ) (αHat : ℝ → ℂ) (j : ℤ) (f : EuclideanSpace ℂ V) :
    lowPassProj u lam αHat j f =
      ∑ p : V, graphInner f (lowPassFramelet u lam αHat j p) • lowPassFramelet u lam αHat j p := by
  rfl

theorem lowPassProj_eq_frameOp (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))
    (lam : ι → ℝ) (αHat : ℝ → ℂ) (j : ℤ) (f : EuclideanSpace ℂ V) :
    lowPassProj u lam αHat j f = FiniteFrame.frameOp ℂ (lowPassFramelet u lam αHat j) f := by
  rw [lowPassProj_def, FiniteFrame.frameOp_apply]
  simp

/-- High-pass scale operator `P_{Ψ_j^r}(f) := ∑_{p ∈ V} ⟨f, ψ_{j, p}^r⟩ ψ_{j, p}^r` for channel
`r : Fin n` and scale `j ∈ ℤ`. -/
noncomputable def highPassProj (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))
    (lam : ι → ℝ) {n : ℕ} (βHat : Fin n → ℝ → ℂ) (r : Fin n) (j : ℤ)
    (f : EuclideanSpace ℂ V) : EuclideanSpace ℂ V :=
  ∑ p : V, graphInner f (highPassFramelet u lam βHat r j p) • highPassFramelet u lam βHat r j p

theorem highPassProj_def (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))
    (lam : ι → ℝ) {n : ℕ} (βHat : Fin n → ℝ → ℂ) (r : Fin n) (j : ℤ)
    (f : EuclideanSpace ℂ V) :
    highPassProj u lam βHat r j f =
      ∑ p : V, graphInner f (highPassFramelet u lam βHat r j p) •
        highPassFramelet u lam βHat r j p := by
  rfl

theorem highPassProj_eq_frameOp (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))
    (lam : ι → ℝ) {n : ℕ} (βHat : Fin n → ℝ → ℂ) (r : Fin n) (j : ℤ)
    (f : EuclideanSpace ℂ V) :
    highPassProj u lam βHat r j f =
      FiniteFrame.frameOp ℂ (highPassFramelet u lam βHat r j) f := by
  rw [highPassProj_def, FiniteFrame.frameOp_apply]
  simp

end UndecimatedFramelets

/-! ### 4. Spectral, Recursive Filter-Bank, and Polynomial Framelet Transform Matrices -/

section TransformMatrices

variable {V ι : Type*} [Fintype V] [Fintype ι]

/-- Eigenvector matrix `U := [u₁, ..., u_N]` (`U v ℓ = u ℓ v`) associated with an orthonormal
basis `u` of `EuclideanSpace ℂ V`. -/
noncomputable def eigenvectorMatrix (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) :
    Matrix V ι ℂ :=
  Matrix.of fun v ℓ ↦ u ℓ v

theorem eigenvectorMatrix_def (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) :
    eigenvectorMatrix u = Matrix.of fun v ℓ ↦ u ℓ v := by rfl

@[simp]
theorem eigenvectorMatrix_apply (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) (v : V) (ℓ : ι) :
    eigenvectorMatrix u v ℓ = u ℓ v := by rfl

/-- The columns of `eigenvectorMatrix u` are orthonormal: `Uᴴ * U = 1`. -/
theorem conjTranspose_eigenvectorMatrix_mul_self [DecidableEq ι]
    (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) :
    (eigenvectorMatrix u)ᴴ * eigenvectorMatrix u = 1 := by
  ext ℓ ℓ'
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner :
      (∑ v : V, ((eigenvectorMatrix u)ᴴ ℓ v) * eigenvectorMatrix u v ℓ') = ⟪u ℓ, u ℓ'⟫_ℂ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [Matrix.conjTranspose_apply, RCLike.inner_apply, mul_comm]
  rw [hinner]
  by_cases h : ℓ = ℓ'
  · subst h
    simp [inner_self_eq_norm_sq_to_K, u.orthonormal.1 ℓ]
  · simp [h, u.orthonormal.2 h]

/-- Completeness of the orthonormal basis `u` in matrix form: `U * Uᴴ = 1`. -/
theorem eigenvectorMatrix_mul_conjTranspose_self [DecidableEq V]
    (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) :
    eigenvectorMatrix u * (eigenvectorMatrix u)ᴴ = 1 := by
  ext v w
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :=
    u.sum_inner_mul_inner (EuclideanSpace.single v (1 : ℂ)) (EuclideanSpace.single w (1 : ℂ))
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    map_one, one_mul, EuclideanSpace.single, PiLp.single_apply] at hsum
  calc
    (∑ ℓ : ι, eigenvectorMatrix u v ℓ * (eigenvectorMatrix u)ᴴ ℓ w)
      = ∑ ℓ : ι, (u ℓ).ofLp v * conj ((u ℓ).ofLp w) := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          simp [Matrix.conjTranspose_apply]
    _ = if v = w then 1 else 0 := by simpa [eq_comm] using hsum

/-- Multi-scale low-pass filter product
`â(2^{-K+m-1} ξ) ⋯ â(2^{-K} ξ)` across `m` dyadic scales starting from `2^{-K}`. -/
noncomputable def lowPassScaleProd (aHat : ℝ → ℂ) (K : ℤ) : ℕ → ℝ → ℂ
  | 0, _ => 1
  | m + 1, ξ => aHat ((2 : ℝ) ^ (-K + (m : ℤ)) * ξ) * lowPassScaleProd aHat K m ξ

@[simp]
theorem lowPassScaleProd_zero (aHat : ℝ → ℂ) (K : ℤ) (ξ : ℝ) :
    lowPassScaleProd aHat K 0 ξ = 1 := by rfl

@[simp]
theorem lowPassScaleProd_succ (aHat : ℝ → ℂ) (K : ℤ) (m : ℕ) (ξ : ℝ) :
    lowPassScaleProd aHat K (m + 1) ξ =
      aHat ((2 : ℝ) ^ (-K + (m : ℤ)) * ξ) * lowPassScaleProd aHat K m ξ := by rfl

/-- Multi-scale high-pass filter symbol
`b̂^{(r)}(2^{-K+m} ξ) â(2^{-K+m-1} ξ) ⋯ â(2^{-K} ξ)` at scale index `j = m + 1`. -/
noncomputable def highPassScaleSymbol {n : ℕ} (aHat : ℝ → ℂ) (bHat : Fin n → ℝ → ℂ) (K : ℤ)
    (r : Fin n) (m : ℕ) (ξ : ℝ) : ℂ :=
  bHat r ((2 : ℝ) ^ (-K + (m : ℤ)) * ξ) * lowPassScaleProd aHat K m ξ

theorem highPassScaleSymbol_def {n : ℕ} (aHat : ℝ → ℂ) (bHat : Fin n → ℝ → ℂ) (K : ℤ)
    (r : Fin n) (m : ℕ) (ξ : ℝ) :
    highPassScaleSymbol aHat bHat K r m ξ =
      bHat r ((2 : ℝ) ^ (-K + (m : ℤ)) * ξ) * lowPassScaleProd aHat K m ξ := by rfl

@[simp]
theorem highPassScaleSymbol_zero {n : ℕ} (aHat : ℝ → ℂ) (bHat : Fin n → ℝ → ℂ) (K : ℤ)
    (r : Fin n) (ξ : ℝ) :
    highPassScaleSymbol aHat bHat K r 0 ξ = bHat r ((2 : ℝ) ^ (-K) * ξ) := by
  simp [highPassScaleSymbol_def]

/-- Recursive spectral filter-bank low-pass operator `𝒲_{0, J}^\flat` on `V → ℂ`. -/
noncomputable def filterBankLowPassOp [DecidableEq ι]
    (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) (lam : ι → ℝ)
    (aHat : ℝ → ℂ) (K : ℤ) (J : ℕ) : Matrix V V ℂ :=
  eigenvectorMatrix u *
    Matrix.diagonal (fun ℓ ↦ lowPassScaleProd aHat K J (lam ℓ)) *
    (eigenvectorMatrix u)ᴴ

theorem filterBankLowPassOp_def [DecidableEq ι]
    (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) (lam : ι → ℝ)
    (aHat : ℝ → ℂ) (K : ℤ) (J : ℕ) :
    filterBankLowPassOp u lam aHat K J =
      eigenvectorMatrix u *
        Matrix.diagonal (fun ℓ ↦ lowPassScaleProd aHat K J (lam ℓ)) *
        (eigenvectorMatrix u)ᴴ := by rfl

/-- Recursive spectral filter-bank high-pass operator `𝒲_{r, m+1}^\flat` on `V → ℂ` for channel
`r : Fin n` and scale `j = m + 1` (`m : Fin J`). -/
noncomputable def filterBankHighPassOp [DecidableEq ι]
    (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) (lam : ι → ℝ)
    {n : ℕ} (aHat : ℝ → ℂ) (bHat : Fin n → ℝ → ℂ) (K : ℤ) {J : ℕ}
    (r : Fin n) (m : Fin J) : Matrix V V ℂ :=
  eigenvectorMatrix u *
    Matrix.diagonal (fun ℓ ↦ highPassScaleSymbol aHat bHat K r m.1 (lam ℓ)) *
    (eigenvectorMatrix u)ᴴ

theorem filterBankHighPassOp_def [DecidableEq ι]
    (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) (lam : ι → ℝ)
    {n : ℕ} (aHat : ℝ → ℂ) (bHat : Fin n → ℝ → ℂ) (K : ℤ) {J : ℕ}
    (r : Fin n) (m : Fin J) :
    filterBankHighPassOp u lam aHat bHat K r m =
      eigenvectorMatrix u *
        Matrix.diagonal (fun ℓ ↦ highPassScaleSymbol aHat bHat K r m.1 (lam ℓ)) *
        (eigenvectorMatrix u)ᴴ := by rfl

/-- Iterated matrix-polynomial low-pass product
`𝒯₀(2^{-K+m-1} ℒ) ⋯ 𝒯₀(2^{-K} ℒ)` evaluated directly on a real Laplacian matrix `ℒ`. -/
noncomputable def polyLowPassChain [DecidableEq V] (L : Matrix V V ℝ) (T₀ : Polynomial ℝ)
    (K : ℤ) : ℕ → Matrix V V ℝ
  | 0 => 1
  | m + 1 => Polynomial.aeval ((2 : ℝ) ^ (-K + (m : ℤ)) • L) T₀ * polyLowPassChain L T₀ K m

@[simp]
theorem polyLowPassChain_zero [DecidableEq V] (L : Matrix V V ℝ) (T₀ : Polynomial ℝ) (K : ℤ) :
    polyLowPassChain L T₀ K 0 = 1 := by rfl

@[simp]
theorem polyLowPassChain_succ [DecidableEq V] (L : Matrix V V ℝ) (T₀ : Polynomial ℝ) (K : ℤ)
    (m : ℕ) :
    polyLowPassChain L T₀ K (m + 1) =
      Polynomial.aeval ((2 : ℝ) ^ (-K + (m : ℤ)) • L) T₀ * polyLowPassChain L T₀ K m := by rfl

/-- Polynomial-approximated low-pass graph framelet operator `𝒲_{0, J}` at scale level `J`. -/
noncomputable def polyLowPassOp [DecidableEq V] (L : Matrix V V ℝ) (T₀ : Polynomial ℝ)
    (K : ℤ) (J : ℕ) : Matrix V V ℝ :=
  polyLowPassChain L T₀ K J

theorem polyLowPassOp_def [DecidableEq V] (L : Matrix V V ℝ) (T₀ : Polynomial ℝ)
    (K : ℤ) (J : ℕ) :
    polyLowPassOp L T₀ K J = polyLowPassChain L T₀ K J := by rfl

/-- Polynomial-approximated high-pass graph framelet operator `𝒲_{r, m+1}` for high-pass channel
`r : Fin n` and scale `j = m + 1` (`m : Fin J`). -/
noncomputable def polyHighPassOp [DecidableEq V] (L : Matrix V V ℝ) (T₀ : Polynomial ℝ)
    {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ) {J : ℕ} (r : Fin n) (m : Fin J) :
    Matrix V V ℝ :=
  Polynomial.aeval ((2 : ℝ) ^ (-K + (m.1 : ℤ)) • L) (T r) * polyLowPassChain L T₀ K m.1

theorem polyHighPassOp_def [DecidableEq V] (L : Matrix V V ℝ) (T₀ : Polynomial ℝ)
    {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ) {J : ℕ} (r : Fin n) (m : Fin J) :
    polyHighPassOp L T₀ T K r m =
      Polynomial.aeval ((2 : ℝ) ^ (-K + (m.1 : ℤ)) • L) (T r) * polyLowPassChain L T₀ K m.1 := by
  rfl

@[simp]
theorem polyHighPassOp_zero [DecidableEq V] (L : Matrix V V ℝ) (T₀ : Polynomial ℝ)
    {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ) {J : ℕ} (r : Fin n) (hJ : 0 < J) :
    polyHighPassOp L T₀ T K r ⟨0, hJ⟩ = Polynomial.aeval ((2 : ℝ) ^ (-K) • L) (T r) := by
  simp [polyHighPassOp_def]

/-- Multi-scale channel index `Unit ⊕ (Fin J × Fin n)` indexing the single coarse low-pass
channel `(0, J)` together with the `J * n` high-pass channels `(m, r)` (`1 ≤ m + 1 ≤ J`,
`1 ≤ r + 1 ≤ n`), for a total of `n * J + 1` channels. -/
abbrev FrameletChannel (J n : ℕ) := Unit ⊕ (Fin J × Fin n)

/-- Channel-indexed polynomial framelet transform matrix `𝒲_ch : Matrix V V ℝ`. -/
noncomputable def polyChannelOp [DecidableEq V] (L : Matrix V V ℝ) (T₀ : Polynomial ℝ)
    {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ) (J : ℕ) :
    FrameletChannel J n → Matrix V V ℝ
  | Sum.inl () => polyLowPassOp L T₀ K J
  | Sum.inr ⟨m, r⟩ => polyHighPassOp L T₀ T K r m

@[simp]
theorem polyChannelOp_inl [DecidableEq V] (L : Matrix V V ℝ) (T₀ : Polynomial ℝ)
    {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ) (J : ℕ) :
    polyChannelOp L T₀ T K J (Sum.inl ()) = polyLowPassOp L T₀ K J := by rfl

@[simp]
theorem polyChannelOp_inr [DecidableEq V] (L : Matrix V V ℝ) (T₀ : Polynomial ℝ)
    {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ) (J : ℕ) (m : Fin J) (r : Fin n) :
    polyChannelOp L T₀ T K J (Sum.inr ⟨m, r⟩) = polyHighPassOp L T₀ T K r m := by rfl

/-- Vertically stacked `(n * J + 1) * |V| × |V|` tensor-based framelet analysis matrix
`𝒲^\natural` stacking `[𝒲_{0, J}; 𝒲_{1, 1}; ...; 𝒲_{n, J}]` row-blockwise. -/
noncomputable def stackedAnalysisMatrix [DecidableEq V] (L : Matrix V V ℝ) (T₀ : Polynomial ℝ)
    {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ) (J : ℕ) :
    Matrix (FrameletChannel J n × V) V ℝ :=
  Matrix.of fun ⟨ch, p⟩ v ↦ polyChannelOp L T₀ T K J ch p v

theorem stackedAnalysisMatrix_def [DecidableEq V] (L : Matrix V V ℝ) (T₀ : Polynomial ℝ)
    {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ) (J : ℕ) :
    stackedAnalysisMatrix L T₀ T K J =
      Matrix.of fun ⟨ch, p⟩ v ↦ polyChannelOp L T₀ T K J ch p v := by rfl

@[simp]
theorem stackedAnalysisMatrix_apply [DecidableEq V] (L : Matrix V V ℝ) (T₀ : Polynomial ℝ)
    {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ) (J : ℕ)
    (ch : FrameletChannel J n) (p v : V) :
    stackedAnalysisMatrix L T₀ T K J (ch, p) v = polyChannelOp L T₀ T K J ch p v := by rfl

end TransformMatrices

end Papers.arxiv_2102_06986
