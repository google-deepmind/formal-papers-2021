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

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Papers.arxiv_2102_06986.ConvolutionPooling
public import Papers.arxiv_2102_06986.FrameletTransforms
public import Papers.arxiv_2102_06986.TightnessEquivalence

import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Joint Non-Vacuity Witnesses: Meyer `L¹(ℝ)` Tight Framelets and Connected `P₃` Graph

Concrete domain witnesses demonstrating joint satisfiability of all hypotheses across the main
theorems of Zheng, Zhou, Gao, Wang, Liò, Li, and Montúfar, *How Framelets Enhance Graph Neural
Networks* (`arXiv:2102.06986v3`): connected 3-vertex path `path3Network` with orthonormal
eigenbasis `path3Eigenbasis` (`path3Eigenvalues = ![0, 1, 3]`), smooth Schwartz/Meyer `L¹(ℝ)`
system (`meyerScaling`, `meyerWavelet`) with `ℓ₁(ℤ)` masks (`meyerLowMask`, `meyerHighMask`)
satisfying `SatisfiesL1Refinement` and global partition of unity via Poisson summation, joint
Theorem 1 (`ufs_tightness_l1_tfae`), Theorem 3 filter-bank synthesis, Section 7 spectral pooling
conservation, and tight polynomial `UFGConv-S` partial shrinkage compression (`0 < ratio < 1`).

## Main declarations

* `path3Graph`, `path3Network`, `path3Eigenvalues`, `path3Eigenbasis`,
  `complexLaplacianMatrix_path3Network_eq_spectral`.
* `meyerBump`, `meyerLowHat0`, `meyerLowHatSchwartz`, `meyerScaling`, `meyerLowMask`,
  `meyerHighMask`, `meyerHighHatSchwartz`, `meyerWavelet`, `meyerMask_partition_of_unity`,
  `meyer_satisfiesL1Refinement`.
* `path3_meyer_all_five_tightness_conditions`, `path3_meyer_lowPassFramelet_ne_zero`,
  `path3_meyer_highPassFramelet_ne_zero`, `path3_meyer_activeEigenSet_nonempty`,
  `path3_meyer_filterBank_decomp_reconstruct`, `path3_meyer_spectralPoolSpectrum_energy`.
* `path3LowPoly`, `path3HighPoly`, `path3_stackedAnalysisMatrix_tight`,
  `path3_shrinkage_partial_compression_witness`, `path3_partial_compression_exists`,
  `path3_centered_lasso_intercept_witness`.

## Source correspondence & errata

* `camera_ready.tex:184-337, 512-819` (Theorem 1, Theorem 3, Sections 4–5, Section 7, Appendix D).
* Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2102_06986

open PaperLib MeasureTheory Matrix Finset
open scoped FourierTransform SchwartzMap InnerProductSpace BigOperators ComplexConjugate ContDiff

/-! ### 1. Connected 3-Vertex Path Graph `path3Graph` and Spectral Decomposition -/

/-- The 3-vertex undirected path graph `0 - 1 - 2` on `Fin 3`. -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩
@[simp] theorem path3Graph_adj (i j : Fin 3) :
    path3Graph.Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Iff.rfl

/-- `path3Graph` is connected. -/
theorem path3Graph_connected : path3Graph.Connected where
  preconnected u v := by
    have h1 : ∀ w : Fin 3, path3Graph.Reachable 1 w := fun w ↦ by
      fin_cases w
      · exact SimpleGraph.Adj.reachable (Or.inr rfl)
      · exact SimpleGraph.Reachable.refl 1
      · exact SimpleGraph.Adj.reachable (Or.inl rfl)
    exact (h1 u).symm.trans (h1 v)

/-- Unit-conductance resistor network on `path3Graph`. -/
noncomputable def path3Network : ElectricalNetwork.ResistorNetwork (Fin 3) :=
  path3Graph.resistorNetwork 1
theorem path3Network_def : path3Network = path3Graph.resistorNetwork 1 := by rfl

/-- `path3Network` is a connected resistor network. -/
theorem path3Network_connected : path3Network.Connected := by
  rw [path3Network_def, SimpleGraph.resistorNetwork_connected_iff_of_pos path3Graph one_pos]
  exact path3Graph_connected

/-- The three distinct Laplacian eigenvalues `(0, 1, 3)` of `path3Network`. -/
def path3Eigenvalues : Fin 3 → ℝ := ![0, 1, 3]
@[simp] theorem path3Eigenvalues_zero : path3Eigenvalues 0 = 0 := by rfl
@[simp] theorem path3Eigenvalues_one : path3Eigenvalues 1 = 1 := by rfl
@[simp] theorem path3Eigenvalues_two : path3Eigenvalues 2 = 3 := by rfl

/-- All three eigenvalues of `path3Network` are pairwise distinct. -/
theorem path3Eigenvalues_injective : Function.Injective path3Eigenvalues := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp [path3Eigenvalues] at hij ⊢

/-- Real coordinate columns of the explicit orthonormal eigenbasis of `path3Network`. -/
noncomputable def path3BasisRaw : Fin 3 → Fin 3 → ℝ
  | 0 => ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]
  | 1 => ![1 / Real.sqrt 2, 0, -1 / Real.sqrt 2]
  | 2 => ![1 / Real.sqrt 6, -2 / Real.sqrt 6, 1 / Real.sqrt 6]

/-- Complex Euclidean lifts of the three real eigenvectors in `path3BasisRaw`. -/
noncomputable def path3BasisVec (ℓ : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun v ↦ (path3BasisRaw ℓ v : ℂ)

private lemma orthonormal_path3BasisVec : Orthonormal ℂ path3BasisVec := by
  rw [orthonormal_iff_ite]; intro ℓ ℓ'; rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [path3BasisVec, WithLp.ofLp_toLp, RCLike.inner_apply, Complex.conj_ofReal]
  fin_cases ℓ <;> fin_cases ℓ'
  · simp only [↓reduceIte, path3BasisRaw, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_cast
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hne]; rw [Real.sq_sqrt (by positivity)]; norm_num
  · simp [path3BasisRaw]; ring
  · simp [path3BasisRaw]; ring
  · simp [path3BasisRaw]; ring
  · simp only [Fin.isValue, ↓reduceIte, path3BasisRaw, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_cast
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]; rw [Real.sq_sqrt (by positivity)]; norm_num
  · simp [path3BasisRaw]; ring
  · simp [path3BasisRaw]; ring
  · simp [path3BasisRaw]; ring
  · simp only [Fin.isValue, ↓reduceIte, path3BasisRaw, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_cast
    have hne : Real.sqrt 6 ≠ 0 := by positivity
    field_simp [hne]; rw [Real.sq_sqrt (by positivity)]; norm_num

/-- Explicit real orthonormal Laplacian eigenbasis of `path3Network` in `EuclideanSpace ℂ (Fin 3)`
corresponding to `path3Eigenvalues = ![0, 1, 3]`. -/
noncomputable def path3Eigenbasis : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
  (basisOfOrthonormalOfCardEqFinrank orthonormal_path3BasisVec
    (by rw [finrank_euclideanSpace, Fintype.card_fin])).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact orthonormal_path3BasisVec)

private lemma path3Eigenbasis_eq_raw (ℓ v : Fin 3) :
    path3Eigenbasis ℓ v = (path3BasisRaw ℓ v : ℂ) := by
  rw [path3Eigenbasis, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  rfl

/-- Every eigenvector in `path3Eigenbasis` has real coordinates. -/
theorem conj_path3Eigenbasis_apply (ℓ v : Fin 3) :
    conj (path3Eigenbasis ℓ v) = path3Eigenbasis ℓ v := by
  rw [path3Eigenbasis_eq_raw, Complex.conj_ofReal]

private lemma laplacianMatrix_path3Network_apply (u v : Fin 3) :
    path3Network.laplacianMatrix u v =
      (if u = v then (if u = 1 then (2 : ℝ) else 1)
       else if u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 then -1 else 0) := by
  have hcond : ∀ x y : Fin 3,
      path3Network.conductance x y = if x.1 + 1 = y.1 ∨ y.1 + 1 = x.1 then (1 : ℝ) else 0 := by
    intro x y; rw [path3Network_def]
    by_cases h : path3Graph.Adj x y
    · rw [SimpleGraph.resistorNetwork_conductance_of_adj one_pos h, inv_one]
      rw [path3Graph_adj] at h; simp [h]
    · rw [SimpleGraph.resistorNetwork_conductance_of_not_adj 1 h]
      rw [path3Graph_adj] at h; simp [h]
  by_cases huv : u = v
  · subst huv
    rw [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply_diag, Fin.sum_univ_three,
      hcond, hcond, hcond]
    fin_cases u <;> norm_num
  · rw [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply_ne _ huv, hcond]
    simp only [huv, ↓reduceIte]; split_ifs <;> norm_num

/-- Explicit spectral decomposition `ℒ = U * diag(0, 1, 3) * Uᴴ` of `path3Network`. -/
theorem complexLaplacianMatrix_path3Network_eq_spectral :
    path3Network.laplacianMatrix.map Complex.ofReal =
      eigenvectorMatrix path3Eigenbasis *
        Matrix.diagonal (fun ℓ ↦ (path3Eigenvalues ℓ : ℂ)) *
        (eigenvectorMatrix path3Eigenbasis)ᴴ := by
  have hAU : path3Network.laplacianMatrix.map Complex.ofReal *
      eigenvectorMatrix path3Eigenbasis = eigenvectorMatrix path3Eigenbasis *
        Matrix.diagonal (fun ℓ ↦ (path3Eigenvalues ℓ : ℂ)) := by
    ext u ℓ; rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_diagonal]
    simp only [Matrix.map_apply, eigenvectorMatrix_apply, path3Eigenbasis_eq_raw,
      laplacianMatrix_path3Network_apply]
    fin_cases u <;> fin_cases ℓ <;> simp [path3BasisRaw, path3Eigenvalues] <;> ring
  rw [← hAU, Matrix.mul_assoc, eigenvectorMatrix_mul_conjTranspose_self, Matrix.mul_one]

/-! ### 2. Smooth Meyer-Bump `L¹(ℝ)` Scaling/Wavelet System and `ℓ₁(ℤ)` Filter Bank -/

/-- Smooth `C^∞` bump at `0` equal to `1` on `[-1/4, 1/4]` and supported in `(-1/2, 1/2)`. -/
noncomputable def meyerBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma meyerBump_one_of_abs_le {ξ : ℝ} (hξ : |ξ| ≤ 1 / 4) : meyerBump ξ = 1 :=
  meyerBump.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hξ)
private lemma meyerBump_zero_of_le_abs {ξ : ℝ} (hξ : 1 / 2 ≤ |ξ|) : meyerBump ξ = 0 :=
  meyerBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hξ)
private lemma hasCompactSupport_of_zero_outside {f : ℝ → ℂ} {R : ℝ}
    (h : ∀ ξ : ℝ, R ≤ |ξ| → f ξ = 0) : HasCompactSupport f := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℝ) R) (isClosed_tsupport f)
    (closure_minimal (fun ξ hξ ↦ ?_) Metric.isClosed_closedBall)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  by_contra hlt; exact hξ (h ξ (le_of_lt (not_le.mp hlt)))
private lemma contDiff_ofReal_comp {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun ξ : ℝ ↦ (g ξ : ℂ)) := Complex.ofRealCLM.contDiff.comp hg

/-- Smooth compactly supported Meyer-bump low-pass Fourier symbol
`α̂(ξ) = sin((π / 2) * meyerBump ξ)`, equal to `1` on `[-1/4, 1/4]` and `0` outside `(-1/2, 1/2)`.
-/
noncomputable def meyerLowHat0 (ξ : ℝ) : ℂ :=
  Complex.ofReal (Real.sin ((Real.pi / 2) * meyerBump ξ))
theorem meyerLowHat0_def (ξ : ℝ) :
    meyerLowHat0 ξ = Complex.ofReal (Real.sin ((Real.pi / 2) * meyerBump ξ)) := by rfl
theorem meyerLowHat0_of_abs_le {ξ : ℝ} (hξ : |ξ| ≤ 1 / 4) : meyerLowHat0 ξ = 1 := by
  rw [meyerLowHat0_def, meyerBump_one_of_abs_le hξ, mul_one, Real.sin_pi_div_two,
    Complex.ofReal_one]
theorem meyerLowHat0_of_le_abs {ξ : ℝ} (hξ : 1 / 2 ≤ |ξ|) : meyerLowHat0 ξ = 0 := by
  rw [meyerLowHat0_def, meyerBump_zero_of_le_abs hξ, mul_zero, Real.sin_zero, Complex.ofReal_zero]
private lemma contDiff_meyerLowHat0 : ContDiff ℝ ∞ meyerLowHat0 :=
  contDiff_ofReal_comp ((contDiff_const.mul meyerBump.contDiff).sin)
private lemma hasCompactSupport_meyerLowHat0 : HasCompactSupport meyerLowHat0 :=
  hasCompactSupport_of_zero_outside fun _ hξ ↦ meyerLowHat0_of_le_abs hξ

/-- Schwartz-space lift of `meyerLowHat0`. -/
noncomputable def meyerLowHatSchwartz : 𝓢(ℝ, ℂ) :=
  hasCompactSupport_meyerLowHat0.toSchwartzMap contDiff_meyerLowHat0
@[simp] theorem meyerLowHatSchwartz_apply (ξ : ℝ) : meyerLowHatSchwartz ξ = meyerLowHat0 ξ := by rfl

/-- Smooth Meyer-type low-pass scaling function `α = 𝓕⁻ meyerLowHatSchwartz` in `L¹(ℝ)`. -/
noncomputable def meyerScaling (x : ℝ) : ℂ := (𝓕⁻ meyerLowHatSchwartz) x
theorem meyerScaling_def (x : ℝ) : meyerScaling x = (𝓕⁻ meyerLowHatSchwartz) x := by rfl

/-- `meyerScaling` is Lebesgue integrable on `ℝ`. -/
theorem integrable_meyerScaling : Integrable meyerScaling volume :=
  (𝓕⁻ meyerLowHatSchwartz).integrable

/-- Fourier inversion identifies `𝓕 meyerScaling` with `meyerLowHat0`. -/
theorem fourier_meyerScaling : 𝓕 meyerScaling = meyerLowHat0 := by
  have hinv : 𝓕 (𝓕⁻ meyerLowHatSchwartz) = meyerLowHatSchwartz :=
    FourierInvPair.fourier_fourierInv_eq meyerLowHatSchwartz
  ext ξ; change 𝓕 ((𝓕⁻ meyerLowHatSchwartz : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ = meyerLowHat0 ξ
  rw [← SchwartzMap.fourier_coe, hinv, meyerLowHatSchwartz_apply]

/-- Smooth compactly supported fundamental low-pass periodizer `sin((π / 2) * meyerBump(2ξ))`. -/
noncomputable def meyerPsiA (ξ : ℝ) : ℂ :=
  Complex.ofReal (Real.sin ((Real.pi / 2) * meyerBump (2 * ξ)))

/-- Smooth compactly supported fundamental high-pass complement `1 - cos((π / 2) * meyerBump(2ξ))`.
-/
noncomputable def meyerPsiH (ξ : ℝ) : ℂ :=
  Complex.ofReal (1 - Real.cos ((Real.pi / 2) * meyerBump (2 * ξ)))

private lemma meyerPsiA_of_le_abs {ξ : ℝ} (hξ : 1 / 4 ≤ |ξ|) : meyerPsiA ξ = 0 := by
  have h2 : 1 / 2 ≤ |2 * ξ| := by rw [abs_mul, abs_of_pos (a := (2 : ℝ)) zero_lt_two]; linarith
  simp [meyerPsiA, meyerBump_zero_of_le_abs h2]
private lemma meyerPsiH_of_le_abs {ξ : ℝ} (hξ : 1 / 4 ≤ |ξ|) : meyerPsiH ξ = 0 := by
  have h2 : 1 / 2 ≤ |2 * ξ| := by rw [abs_mul, abs_of_pos (a := (2 : ℝ)) zero_lt_two]; linarith
  simp [meyerPsiH, meyerBump_zero_of_le_abs h2]

/-- Schwartz-space lift of `meyerPsiA`. -/
noncomputable def meyerPsiASchwartz : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_of_zero_outside fun _ h ↦ meyerPsiA_of_le_abs h).toSchwartzMap <|
    contDiff_ofReal_comp
      ((contDiff_const.mul (meyerBump.contDiff.comp (contDiff_const.mul contDiff_id))).sin)

/-- Schwartz-space lift of `meyerPsiH`. -/
noncomputable def meyerPsiHSchwartz : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_of_zero_outside fun _ h ↦ meyerPsiH_of_le_abs h).toSchwartzMap <|
    contDiff_ofReal_comp <| contDiff_const.sub
      ((contDiff_const.mul (meyerBump.contDiff.comp (contDiff_const.mul contDiff_id))).cos)

private lemma summable_schwartz_fourier_neg (f : 𝓢(ℝ, ℂ)) :
    Summable (fun k : ℤ ↦ 𝓕 (f : ℝ → ℂ) (-(k : ℝ))) := by
  have hpos : Summable (fun n : ℤ ↦ (𝓕 f : 𝓢(ℝ, ℂ)) (n : ℝ)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (((𝓕 f).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  rw [← (Equiv.neg ℤ).summable_iff]; exact hpos.congr fun k ↦ by simp [SchwartzMap.fourier_coe]
private lemma summable_mul_fourier_exp {h : ℤ → ℂ} (hh : Summable h) (ξ : ℝ) :
    Summable (fun k : ℤ ↦ h k * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ξ : ℂ))) :=
  Summable.of_norm <| hh.norm.congr fun k ↦ by
    rw [norm_mul, show -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ξ : ℂ) =
      ((-2 * Real.pi * (k : ℝ) * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
private lemma maskFourierSeries_schwartz_eq_tsum (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    maskFourierSeries (fun k : ℤ ↦ 𝓕 (f : ℝ → ℂ) (-(k : ℝ))) ξ = ∑' n : ℤ, f (ξ + (n : ℝ)) := by
  rw [maskFourierSeries_def, SchwartzMap.tsum_eq_tsum_fourier f ξ, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply, Int.cast_neg, SchwartzMap.fourier_coe, fourier_coe_apply,
    Complex.ofReal_one, div_one]
  congr 2
  · simp [neg_neg]
  · ring

/-- Low-pass `ℓ₁(ℤ)` filter mask `a_k = 𝓕 ψ_A(-k)` of the smooth Meyer-bump framelet system. -/
noncomputable def meyerLowMask (k : ℤ) : ℂ := 𝓕 (meyerPsiASchwartz : ℝ → ℂ) (-(k : ℝ))
theorem meyerLowMask_def (k : ℤ) :
    meyerLowMask k = 𝓕 (meyerPsiASchwartz : ℝ → ℂ) (-(k : ℝ)) := by rfl

/-- `meyerLowMask` belongs to `ℓ₁(ℤ)`. -/
theorem summable_meyerLowMask : Summable meyerLowMask :=
  summable_schwartz_fourier_neg meyerPsiASchwartz

/-- High-pass `ℓ₁(ℤ)` filter mask `b_k^{(1)} = δ_{k, 0} - 𝓕 ψ_H(-k)` of the Meyer-bump system. -/
noncomputable def meyerHighMask : Fin 1 → ℤ → ℂ :=
  fun _ k ↦ (if k = 0 then 1 else 0) - 𝓕 (meyerPsiHSchwartz : ℝ → ℂ) (-(k : ℝ))
theorem meyerHighMask_def (r : Fin 1) (k : ℤ) :
    meyerHighMask r k = (if k = 0 then 1 else 0) - 𝓕 (meyerPsiHSchwartz : ℝ → ℂ) (-(k : ℝ)) := by
  rfl
private lemma summable_kroneckerZero : Summable (fun k : ℤ ↦ if k = 0 then (1 : ℂ) else 0) :=
  summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [Finset.notMem_singleton.mp hk]

/-- `meyerHighMask r` belongs to `ℓ₁(ℤ)`. -/
theorem summable_meyerHighMask (r : Fin 1) : Summable (meyerHighMask r) :=
  summable_kroneckerZero.sub (summable_schwartz_fourier_neg meyerPsiHSchwartz)

private lemma maskFourierSeries_meyerLowMask (ξ : ℝ) :
    maskFourierSeries meyerLowMask ξ = ∑' n : ℤ, meyerPsiA (ξ + (n : ℝ)) :=
  maskFourierSeries_schwartz_eq_tsum meyerPsiASchwartz ξ
private lemma maskFourierSeries_meyerHighMask (r : Fin 1) (ξ : ℝ) :
    maskFourierSeries (meyerHighMask r) ξ = 1 - ∑' n : ℤ, meyerPsiH (ξ + (n : ℝ)) := by
  have hd := summable_mul_fourier_exp summable_kroneckerZero ξ
  have hs := summable_mul_fourier_exp (summable_schwartz_fourier_neg meyerPsiHSchwartz) ξ
  rw [maskFourierSeries_def]; simp_rw [meyerHighMask_def, sub_mul]
  rw [hd.tsum_sub hs, ← maskFourierSeries_def, ← maskFourierSeries_def,
    maskFourierSeries_schwartz_eq_tsum meyerPsiHSchwartz ξ]
  congr 1; rw [maskFourierSeries_def, tsum_eq_single 0 (fun k hk ↦ by simp [hk])]; simp
private lemma shift_abs_ge_quarter_of_ne {ξ : ℝ} {n₀ n : ℤ} (h₀ : |ξ + (n₀ : ℝ)| < 1 / 4)
    (hne : n ≠ n₀) : 1 / 4 ≤ |ξ + (n : ℝ)| := by
  have hdiff : (1 : ℝ) ≤ |(n : ℝ) - (n₀ : ℝ)| := by
    rw [← Int.cast_sub, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  have htri := abs_add_le (ξ + (n : ℝ)) (-(ξ + (n₀ : ℝ)))
  rw [abs_neg, show ξ + (n : ℝ) + -(ξ + (n₀ : ℝ)) = (n : ℝ) - (n₀ : ℝ) by ring] at htri
  linarith

/-- Global filter-bank partition of unity `|â(ξ)|² + |b̂^{(1)}(ξ)|² = 1` for all `ξ ∈ ℝ`. -/
theorem meyerMask_partition_of_unity (ξ : ℝ) :
    ‖maskFourierSeries meyerLowMask ξ‖ ^ 2 +
      ∑ r : Fin 1, ‖maskFourierSeries (meyerHighMask r) ξ‖ ^ 2 = 1 := by
  rw [Fin.sum_univ_one, maskFourierSeries_meyerLowMask, maskFourierSeries_meyerHighMask]
  by_cases hex : ∃ n₀ : ℤ, |ξ + (n₀ : ℝ)| < 1 / 4
  · obtain ⟨n₀, hn₀⟩ := hex
    rw [tsum_eq_single n₀ fun n hn ↦ meyerPsiA_of_le_abs (shift_abs_ge_quarter_of_ne hn₀ hn),
      tsum_eq_single n₀ fun n hn ↦ meyerPsiH_of_le_abs (shift_abs_ge_quarter_of_ne hn₀ hn)]
    set θ : ℝ := (Real.pi / 2) * meyerBump (2 * (ξ + (n₀ : ℝ)))
    have hsub : (1 : ℂ) - meyerPsiH (ξ + (n₀ : ℝ)) = Complex.ofReal (Real.cos θ) := by
      rw [meyerPsiH, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [hsub, meyerPsiA]; simp only [θ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.sin_sq_add_cos_sq θ
  · push Not at hex
    have hA : (∑' n : ℤ, meyerPsiA (ξ + (n : ℝ))) = 0 := by
      simp [fun n ↦ meyerPsiA_of_le_abs (hex n)]
    have hH : (∑' n : ℤ, meyerPsiH (ξ + (n : ℝ))) = 0 := by
      simp [fun n ↦ meyerPsiH_of_le_abs (hex n)]
    rw [hA, hH, sub_zero, norm_zero, norm_one]; norm_num

/-- Both Meyer filter Fourier series take real values at every frequency `ξ ∈ ℝ`. -/
theorem conj_maskFourierSeries_meyerMasks (ξ : ℝ) :
    conj (maskFourierSeries meyerLowMask ξ) = maskFourierSeries meyerLowMask ξ ∧
      ∀ r : Fin 1,
        conj (maskFourierSeries (meyerHighMask r) ξ) = maskFourierSeries (meyerHighMask r) ξ := by
  rw [maskFourierSeries_meyerLowMask]
  by_cases hex : ∃ n₀ : ℤ, |ξ + (n₀ : ℝ)| < 1 / 4
  · obtain ⟨n₀, hn₀⟩ := hex; refine ⟨?_, fun r ↦ ?_⟩
    · rw [tsum_eq_single n₀ fun n hn ↦ meyerPsiA_of_le_abs (shift_abs_ge_quarter_of_ne hn₀ hn),
        meyerPsiA, Complex.conj_ofReal]
    · rw [maskFourierSeries_meyerHighMask,
        tsum_eq_single n₀ fun n hn ↦ meyerPsiH_of_le_abs (shift_abs_ge_quarter_of_ne hn₀ hn),
        meyerPsiH, map_sub, map_one, Complex.conj_ofReal]
  · push Not at hex; refine ⟨?_, fun r ↦ ?_⟩
    · simp [fun n ↦ meyerPsiA_of_le_abs (hex n)]
    · rw [maskFourierSeries_meyerHighMask]; simp [fun n ↦ meyerPsiH_of_le_abs (hex n)]

/-- Smooth compactly supported high-pass wavelet Fourier symbol
`β̂^{(1)}(ξ) = b̂^{(1)}(ξ / 2) * α̂(ξ / 2)`. -/
noncomputable def meyerHighHat0 (ξ : ℝ) : ℂ :=
  maskFourierSeries (meyerHighMask 0) (ξ / 2) * meyerLowHat0 (ξ / 2)
private lemma meyerHighHat0_eq_cos_mul (ξ : ℝ) :
    meyerHighHat0 ξ =
      Complex.ofReal (Real.cos ((Real.pi / 2) * meyerBump ξ)) * meyerLowHat0 (ξ / 2) := by
  dsimp only [meyerHighHat0]
  rcases le_or_gt 1 |ξ| with hξ | hξ
  · have hhalf : 1 / 2 ≤ |ξ / 2| := by
      rw [abs_div, abs_of_pos (a := (2 : ℝ)) zero_lt_two]; linarith
    rw [meyerLowHat0_of_le_abs hhalf, mul_zero, mul_zero]
  · have hhalf : |ξ / 2| < 1 / 2 := by
      rw [abs_div, abs_of_pos (a := (2 : ℝ)) zero_lt_two]; linarith
    rw [maskFourierSeries_meyerHighMask, tsum_eq_single 0 fun n hn ↦ meyerPsiH_of_le_abs ?_]
    · rw [Int.cast_zero, add_zero, meyerPsiH, show 2 * (ξ / 2) = ξ by ring,
        Complex.ofReal_sub, Complex.ofReal_one]; ring
    · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
      have htri := abs_add_le (ξ / 2 + (n : ℝ)) (-(ξ / 2))
      rw [abs_neg, show ξ / 2 + (n : ℝ) + -(ξ / 2) = (n : ℝ) by ring] at htri; linarith

/-- Smooth compactly supported Schwartz Fourier symbol of the Meyer-bump high-pass wavelet. -/
noncomputable def meyerHighHatSchwartz : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_of_zero_outside (f := meyerHighHat0) (R := 1) fun ξ hξ ↦ by
    have hhalf : 1 / 2 ≤ |ξ / 2| := by
      rw [abs_div, abs_of_pos (a := (2 : ℝ)) zero_lt_two]; linarith
    rw [meyerHighHat0, meyerLowHat0_of_le_abs hhalf, mul_zero]).toSchwartzMap
    (by
      rw [funext meyerHighHat0_eq_cos_mul]
      exact (contDiff_ofReal_comp ((contDiff_const.mul meyerBump.contDiff).cos)).mul
        (contDiff_meyerLowHat0.comp (contDiff_id.div_const 2)))
@[simp] theorem meyerHighHatSchwartz_apply (ξ : ℝ) :
    meyerHighHatSchwartz ξ =
      maskFourierSeries (meyerHighMask 0) (ξ / 2) * meyerLowHat0 (ξ / 2) := by rfl

/-- Smooth Meyer-bump high-pass wavelet generator `β^{(1)} = 𝓕⁻ meyerHighHatSchwartz` in `L¹(ℝ)`.
-/
noncomputable def meyerWavelet : Fin 1 → ℝ → ℂ := fun _ x ↦ (𝓕⁻ meyerHighHatSchwartz) x
theorem meyerWavelet_def (r : Fin 1) (x : ℝ) :
    meyerWavelet r x = (𝓕⁻ meyerHighHatSchwartz) x := by rfl

/-- `meyerWavelet r` is Lebesgue integrable on `ℝ`. -/
theorem integrable_meyerWavelet (r : Fin 1) : Integrable (meyerWavelet r) volume :=
  (𝓕⁻ meyerHighHatSchwartz).integrable

/-- Fourier inversion on `meyerWavelet r` recovers `meyerHighHatSchwartz`. -/
theorem fourier_meyerWavelet (r : Fin 1) (ξ : ℝ) :
    𝓕 (meyerWavelet r) ξ = maskFourierSeries (meyerHighMask 0) (ξ / 2) * meyerLowHat0 (ξ / 2) := by
  have hinv : 𝓕 (𝓕⁻ meyerHighHatSchwartz) = meyerHighHatSchwartz :=
    FourierInvPair.fourier_fourierInv_eq meyerHighHatSchwartz
  change 𝓕 ((𝓕⁻ meyerHighHatSchwartz : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ξ = _
  rw [← SchwartzMap.fourier_coe, hinv, meyerHighHatSchwartz_apply]

/-- The Meyer-bump pair `(meyerScaling, meyerWavelet)` and `(meyerLowMask, meyerHighMask)` jointly
satisfies `SatisfiesL1Refinement` (`L¹(ℝ)` + `ℓ₁(ℤ)` two-scale refinement). -/
theorem meyer_satisfiesL1Refinement :
    SatisfiesL1Refinement meyerScaling meyerWavelet meyerLowMask meyerHighMask where
  integrable_α := integrable_meyerScaling
  integrable_β := integrable_meyerWavelet
  summable_a := summable_meyerLowMask
  summable_b := summable_meyerHighMask
  refinement := by
    rw [satisfiesRefinement_iff, fourier_meyerScaling]; refine ⟨fun ξ ↦ ?_, fun r ξ ↦ ?_⟩
    · rcases le_or_gt (1 / 2) |ξ| with h12 | h12
      · have h2 : 1 / 2 ≤ |2 * ξ| := by
          rw [abs_mul, abs_of_pos (a := (2 : ℝ)) zero_lt_two]; linarith
        rw [meyerLowHat0_of_le_abs h2, meyerLowHat0_of_le_abs h12, mul_zero]
      · rcases le_or_gt (1 / 4) |ξ| with h14 | h14
        · have h2 : 1 / 2 ≤ |2 * ξ| := by
            rw [abs_mul, abs_of_pos (a := (2 : ℝ)) zero_lt_two]; linarith
          have hall : ∀ n : ℤ, 1 / 4 ≤ |ξ + (n : ℝ)| := fun n ↦ by
            by_cases hn : n = 0
            · simpa [hn] using h14
            · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
                rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
              have htri := abs_add_le (ξ + (n : ℝ)) (-ξ)
              rw [abs_neg, show ξ + (n : ℝ) + -ξ = (n : ℝ) by ring] at htri; linarith
          rw [meyerLowHat0_of_le_abs h2, maskFourierSeries_meyerLowMask]
          simp [fun n ↦ meyerPsiA_of_le_abs (hall n)]
        · rw [meyerLowHat0_of_abs_le h14.le, mul_one, maskFourierSeries_meyerLowMask,
            tsum_eq_single 0 fun n hn ↦
              meyerPsiA_of_le_abs (shift_abs_ge_quarter_of_ne (by simpa using h14) hn)]
          simp [meyerLowHat0_def, meyerPsiA]
    · rw [Subsingleton.elim r 0, fourier_meyerWavelet, show 2 * ξ / 2 = ξ by ring]

/-! ### 3. Joint Multi-Scale Witness on `path3Network` (Theorems 1, 3, and Section 7) -/

/-- At coarse dyadic scale `2⁻⁴` (and `2⁻⁵`), `𝓕 meyerScaling` equals `1` on every eigenvalue of
`path3Network`. -/
theorem fourier_meyerScaling_path3Eigenvalues_dyadic (ℓ : Fin 3) :
    𝓕 meyerScaling (path3Eigenvalues ℓ / (2 : ℝ) ^ ((4 : ℕ) + 1 : ℤ)) = 1 ∧
      𝓕 meyerScaling ((2 : ℝ) ^ (-(4 : ℤ)) * path3Eigenvalues ℓ) = 1 := by
  rw [fourier_meyerScaling]
  refine ⟨meyerLowHat0_of_abs_le ?_, meyerLowHat0_of_abs_le ?_⟩ <;>
    (fin_cases ℓ <;> norm_num [path3Eigenvalues])

/-- Joint satisfaction of all five conditions (i)–(v) of **Theorem 1** (`ufs_tightness_l1_tfae`) on
the connected graph `path3Network` at multi-scale depth `J = 4` (`1 < J`). -/
theorem path3_meyer_all_five_tightness_conditions :
    [UFSTightAllScales path3Eigenbasis path3Eigenvalues
       (𝓕 meyerScaling) (fun r ↦ 𝓕 (meyerWavelet r)) 4,
     UFSScaleReconstruct path3Eigenbasis path3Eigenvalues
       (𝓕 meyerScaling) (fun r ↦ 𝓕 (meyerWavelet r)) 4,
     UFSScaleEnergy path3Eigenbasis path3Eigenvalues
       (𝓕 meyerScaling) (fun r ↦ 𝓕 (meyerWavelet r)) 4,
     UFSSymbolPartition path3Eigenvalues (𝓕 meyerScaling) (fun r ↦ 𝓕 (meyerWavelet r)) 4,
     UFSFilterBankPartition path3Eigenvalues (𝓕 meyerScaling) (fun r ↦ 𝓕 (meyerWavelet r))
       (maskFourierSeries meyerLowMask) (fun r ↦ maskFourierSeries (meyerHighMask r)) 4].TFAE ∧
    UFSTightAllScales path3Eigenbasis path3Eigenvalues
      (𝓕 meyerScaling) (fun r ↦ 𝓕 (meyerWavelet r)) 4 ∧
    UFSScaleReconstruct path3Eigenbasis path3Eigenvalues
      (𝓕 meyerScaling) (fun r ↦ 𝓕 (meyerWavelet r)) 4 ∧
    UFSScaleEnergy path3Eigenbasis path3Eigenvalues
      (𝓕 meyerScaling) (fun r ↦ 𝓕 (meyerWavelet r)) 4 ∧
    UFSSymbolPartition path3Eigenvalues (𝓕 meyerScaling) (fun r ↦ 𝓕 (meyerWavelet r)) 4 ∧
    UFSFilterBankPartition path3Eigenvalues (𝓕 meyerScaling) (fun r ↦ 𝓕 (meyerWavelet r))
      (maskFourierSeries meyerLowMask) (fun r ↦ maskFourierSeries (meyerHighMask r)) 4 :=
  ⟨ufs_tightness_l1_tfae path3Eigenbasis path3Eigenvalues (by decide : 1 ≤ 4)
    meyer_satisfiesL1Refinement,
   ufsTightAllScales_of_global_partition_of_unity path3Eigenbasis path3Eigenvalues
     (by decide : 1 ≤ 4) meyer_satisfiesL1Refinement.refinement meyerMask_partition_of_unity
     fun ℓ ↦ by rw [(fourier_meyerScaling_path3Eigenvalues_dyadic ℓ).1, norm_one]⟩

/-- Coarse low-pass framelet `φ_{1, 0}` on `path3Network` is non-zero. -/
theorem path3_meyer_lowPassFramelet_ne_zero :
    lowPassFramelet path3Eigenbasis path3Eigenvalues (𝓕 meyerScaling) 1 0 ≠ 0 := by
  intro hzero
  have hin := graphInner_lowPassFramelet path3Eigenbasis path3Eigenvalues (𝓕 meyerScaling) 1
    (path3Eigenbasis 0) 0
  rw [hzero, graphInner_eq_inner, inner_zero_left] at hin
  have hfc : ∀ ℓ : Fin 3,
      graphFourierCoeff path3Eigenbasis (path3Eigenbasis 0) ℓ = if ℓ = 0 then 1 else 0 := fun ℓ ↦ by
    rw [graphFourierCoeff_eq_inner, orthonormal_iff_ite.mp path3Eigenbasis.orthonormal]
  simp only [hfc, Fin.sum_univ_three, ↓reduceIte, Fin.isValue, one_ne_zero,
    (by decide : (2 : Fin 3) ≠ 0), mul_zero, zero_mul, add_zero, mul_one] at hin
  rw [fourier_meyerScaling, path3Eigenvalues_zero, zero_div,
    meyerLowHat0_of_abs_le (by norm_num), map_one, one_mul, path3Eigenbasis_eq_raw] at hin
  exact (by positivity : (0 : ℝ) < 1 / Real.sqrt 3).ne' (Complex.ofReal_eq_zero.mp hin.symm)

/-- High-pass framelet `ψ_{1, 0}^0` at scale `j = 1` on `path3Network` is non-zero. -/
theorem path3_meyer_highPassFramelet_ne_zero :
    highPassFramelet path3Eigenbasis path3Eigenvalues (fun r ↦ 𝓕 (meyerWavelet r)) 0 1 0 ≠ 0 := by
  intro hzero
  have hin := graphInner_highPassFramelet path3Eigenbasis path3Eigenvalues
    (fun r ↦ 𝓕 (meyerWavelet r)) 0 1 (path3Eigenbasis 1) 0
  rw [hzero, graphInner_eq_inner, inner_zero_left] at hin
  have hfc : ∀ ℓ : Fin 3,
      graphFourierCoeff path3Eigenbasis (path3Eigenbasis 1) ℓ = if ℓ = 1 then 1 else 0 := fun ℓ ↦ by
    rw [graphFourierCoeff_eq_inner, orthonormal_iff_ite.mp path3Eigenbasis.orthonormal]
  simp only [hfc, Fin.sum_univ_three, ↓reduceIte, Fin.isValue, zero_ne_one,
    (by decide : (2 : Fin 3) ≠ 1), mul_zero, zero_mul, zero_add, add_zero, mul_one] at hin
  have hval : 𝓕 (meyerWavelet 0) (path3Eigenvalues 1 / (2 : ℝ) ^ (1 : ℤ)) = 1 := by
    rw [path3Eigenvalues_one, zpow_one, fourier_meyerWavelet]
    change meyerHighHat0 (1 / 2) = 1
    rw [meyerHighHat0_eq_cos_mul, meyerBump_zero_of_le_abs (by norm_num : (1 / 2 : ℝ) ≤ |1 / 2|),
      mul_zero, Real.cos_zero, Complex.ofReal_one, one_mul,
      show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, meyerLowHat0_of_abs_le (by norm_num)]
  rw [hval, map_one, one_mul, path3Eigenbasis_eq_raw] at hin
  exact (by positivity : (0 : ℝ) < 1 / Real.sqrt 2).ne' (Complex.ofReal_eq_zero.mp hin.symm)

/-- Every active eigenvalue set `σ_α^{(j)}` for `j ∈ [2, 4]` on `path3Network` is nonempty and
contains the positive eigenvalue index `1` (`λ₁ = 1`). -/
theorem path3_meyer_activeEigenSet_nonempty :
    ∀ j ∈ Finset.Icc (2 : ℤ) 4,
      (1 : Fin 3) ∈ activeEigenSet path3Eigenvalues (𝓕 meyerScaling) j ∧
        (activeEigenSet path3Eigenvalues (𝓕 meyerScaling) j).Nonempty := by
  intro j hj
  have hmem : (1 : Fin 3) ∈ activeEigenSet path3Eigenvalues (𝓕 meyerScaling) j := by
    rw [mem_activeEigenSet_iff, fourier_meyerScaling, path3Eigenvalues_one, meyerLowHat0_of_abs_le]
    · exact one_ne_zero
    · rw [Finset.mem_Icc] at hj
      have hj2 : (4 : ℝ) ≤ (2 : ℝ) ^ j :=
        (show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num).trans_le
          (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj.1)
      rw [abs_of_pos (div_pos one_pos (by linarith))]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hj2
  refine ⟨hmem, ⟨1, hmem⟩⟩

/-- Exact multi-scale **Theorem 3** recursive filter-bank decomposition and synthesis on
`path3Network` at `(K, J) = (4, 3)`. -/
theorem path3_meyer_filterBank_decomp_reconstruct (f : EuclideanSpace ℂ (Fin 3)) :
    filterBankLowPassOp path3Eigenbasis path3Eigenvalues
        (maskFourierSeries meyerLowMask) 4 3 *ᵥ (fun v ↦ f v) =
      lowPassCoeffVec path3Eigenbasis path3Eigenvalues (𝓕 meyerScaling) 1 f ∧
    (∀ (r : Fin 1) (m : Fin 3),
      filterBankHighPassOp path3Eigenbasis path3Eigenvalues (maskFourierSeries meyerLowMask)
          (fun r ↦ maskFourierSeries (meyerHighMask r)) 4 r m *ᵥ (fun v ↦ f v) =
        highPassCoeffVec path3Eigenbasis path3Eigenvalues (fun r ↦ 𝓕 (meyerWavelet r)) r
          ((4 : ℤ) - (m.1 : ℤ) - 1) f) ∧
    filterBankReconstruct path3Eigenbasis path3Eigenvalues (maskFourierSeries meyerLowMask)
        (fun r ↦ maskFourierSeries (meyerHighMask r)) 4 3
        (filterBankLowPassOp path3Eigenbasis path3Eigenvalues
          (maskFourierSeries meyerLowMask) 4 3 *ᵥ fun v ↦ f v)
        (fun m r ↦ filterBankHighPassOp path3Eigenbasis path3Eigenvalues
          (maskFourierSeries meyerLowMask) (fun r ↦ maskFourierSeries (meyerHighMask r)) 4 r m *ᵥ
            fun v ↦ f v) = fun v ↦ f v := by
  refine ⟨?_, fun r m ↦ ?_, ?_⟩
  · have hlow := filterBankLowPassOp_mulVec_eq_lowPassCoeffVec path3Eigenbasis path3Eigenvalues
      (K := 4) (J := 3) f meyer_satisfiesL1Refinement.refinement
      (fun ℓ ↦ (fourier_meyerScaling_path3Eigenvalues_dyadic ℓ).2)
      (fun _ _ _ ↦ (conj_maskFourierSeries_meyerMasks _).1)
    rwa [show (4 : ℤ) - ((3 : ℕ) : ℤ) = 1 by norm_num] at hlow
  · exact filterBankHighPassOp_mulVec_eq_highPassCoeffVec path3Eigenbasis path3Eigenvalues r m f
      meyer_satisfiesL1Refinement.refinement
      (fun ℓ ↦ (fourier_meyerScaling_path3Eigenvalues_dyadic ℓ).2)
      (fun _ _ _ ↦ (conj_maskFourierSeries_meyerMasks _).1)
      (fun _ ↦ (conj_maskFourierSeries_meyerMasks _).2 r)
  · exact filterBankReconstruct_decomp_eq_self path3Eigenbasis path3Eigenvalues _ _ 4 3
      (fun v ↦ f v) (fun _ _ _ ↦ meyerMask_partition_of_unity _)

/-- Multi-scale spectral pooling energy conservation (**Section 7**) on `path3Network` across
scales `[1, 4]`. -/
theorem path3_meyer_spectralPoolSpectrum_energy {Feat : Type*} [Fintype Feat]
    (X : Matrix (Fin 3) Feat ℂ) :
    (∑ ch : SpectralPoolChannel 1 4 1, ∑ i : Feat,
        spectralPoolSpectrum path3Eigenbasis path3Eigenvalues
          (𝓕 meyerScaling) (fun r ↦ 𝓕 (meyerWavelet r)) 1 4 X ch i) =
      ∑ i : Feat, ‖featureCol X i‖ ^ 2 := by
  have htight := path3_meyer_all_five_tightness_conditions.2.1
  rw [ufsTightAllScales_iff] at htight
  exact sum_spectralPoolSpectrum_eq_frobenius_sq path3Eigenbasis path3Eigenvalues
    (𝓕 meyerScaling) (fun r ↦ 𝓕 (meyerWavelet r)) 1 4 (htight 1 (by simp)) X

/-! ### 4. Tight Polynomial Framelets, `UFGConv-S`, and Partial Compression on `path3Network` -/

/-- Degree-2 low-pass polynomial `𝒯₀(x) = (x² - 13x + 30) / 30` interpolating `(1, 3/5, 0)` on
`path3Eigenvalues = ![0, 1, 3]`. -/
noncomputable def path3LowPoly : Polynomial ℝ :=
  Polynomial.C (1 / 30) * (Polynomial.X ^ 2 - Polynomial.C 13 * Polynomial.X + Polynomial.C 30)

/-- Degree-2 high-pass polynomial `𝒯₁(x) = (-7x² + 31x) / 30` interpolating `(0, 4/5, 1)` on
`path3Eigenvalues = ![0, 1, 3]`. -/
noncomputable def path3HighPoly : Fin 1 → Polynomial ℝ := fun _ ↦
  Polynomial.C (1 / 30) * (-Polynomial.C 7 * Polynomial.X ^ 2 + Polynomial.C 31 * Polynomial.X)

private lemma path3Poly_pythagorean (ℓ : Fin 3) :
    path3LowPoly.eval (path3Eigenvalues ℓ) ^ 2 +
      (path3HighPoly 0).eval (path3Eigenvalues ℓ) ^ 2 = 1 := by
  fin_cases ℓ <;> simp [path3LowPoly, path3HighPoly, path3Eigenvalues] <;> norm_num

/-- Exact tight polynomial framelet identity `(𝒲^\natural)ᵀ * 𝒲^\natural = 1` on `path3Network`. -/
theorem path3_stackedAnalysisMatrix_tight :
    (stackedAnalysisMatrix path3Network.laplacianMatrix path3LowPoly path3HighPoly 0 1)ᵀ *
      stackedAnalysisMatrix path3Network.laplacianMatrix path3LowPoly path3HighPoly 0 1 = 1 := by
  let L := path3Network.laplacianMatrix
  let W0 := polyLowPassOp L path3LowPoly 0 1
  let W1 := polyHighPassOp L path3LowPoly path3HighPoly 0 0 (0 : Fin 1)
  have hsum : (stackedAnalysisMatrix L path3LowPoly path3HighPoly 0 1)ᵀ *
      stackedAnalysisMatrix L path3LowPoly path3HighPoly 0 1 = W0ᵀ * W0 + W1ᵀ * W1 := by
    ext u v; rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_unique,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one, Matrix.add_apply,
      Matrix.mul_apply, Matrix.mul_apply]; simp [W0, W1, Matrix.transpose_apply]
  rw [hsum]
  let φ : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ := Complex.ofRealHom.mapMatrix
  suffices hφ : φ (W0ᵀ * W0 + W1ᵀ * W1) = φ 1 by
    ext i j
    exact Complex.ofReal_injective (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M i j) hφ)
  have htr : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, φ Aᵀ = (φ A)ᴴ := fun A ↦ by
    ext i j; simp [φ, Matrix.conjTranspose_apply]
  have hmap : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, φ A = A.map Complex.ofReal := fun A ↦ by
    ext i j; simp [φ]
  have hW0 : φ W0 = eigenvectorMatrix path3Eigenbasis *
      Matrix.diagonal (fun ℓ ↦ Complex.ofReal (path3LowPoly.eval (path3Eigenvalues ℓ))) *
        (eigenvectorMatrix path3Eigenbasis)ᴴ := by
    rw [hmap]
    have h := map_ofReal_polyLowPassOp path3Eigenbasis path3Eigenvalues L
      complexLaplacianMatrix_path3Network_eq_spectral path3LowPoly 0 1
    simpa only [lowPassPolySymbol_succ, lowPassPolySymbol_zero, neg_zero, Nat.cast_zero, add_zero,
      zpow_zero, one_mul, mul_one] using h
  have hW1 : φ W1 = eigenvectorMatrix path3Eigenbasis *
      Matrix.diagonal (fun ℓ ↦ Complex.ofReal ((path3HighPoly 0).eval (path3Eigenvalues ℓ))) *
        (eigenvectorMatrix path3Eigenbasis)ᴴ := by
    rw [hmap]
    have h := map_ofReal_polyHighPassOp path3Eigenbasis path3Eigenvalues L
      complexLaplacianMatrix_path3Network_eq_spectral path3LowPoly path3HighPoly 0 0
      (0 : Fin 1)
    simpa only [Fin.val_zero, highPassPolySymbol_zero, neg_zero, zpow_zero, one_mul] using h
  have hprod : ∀ d : Fin 3 → ℝ,
      (eigenvectorMatrix path3Eigenbasis * Matrix.diagonal (fun ℓ ↦ Complex.ofReal (d ℓ)) *
          (eigenvectorMatrix path3Eigenbasis)ᴴ)ᴴ *
        (eigenvectorMatrix path3Eigenbasis * Matrix.diagonal (fun ℓ ↦ Complex.ofReal (d ℓ)) *
          (eigenvectorMatrix path3Eigenbasis)ᴴ) =
      eigenvectorMatrix path3Eigenbasis * Matrix.diagonal (fun ℓ ↦ Complex.ofReal (d ℓ ^ 2)) *
        (eigenvectorMatrix path3Eigenbasis)ᴴ := fun d ↦ by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose,
      show star (fun ℓ ↦ Complex.ofReal (d ℓ)) = fun ℓ ↦ Complex.ofReal (d ℓ) by ext ℓ; simp]
    calc _ = eigenvectorMatrix path3Eigenbasis * Matrix.diagonal (fun ℓ ↦ Complex.ofReal (d ℓ)) *
          ((eigenvectorMatrix path3Eigenbasis)ᴴ * eigenvectorMatrix path3Eigenbasis) *
          (Matrix.diagonal (fun ℓ ↦ Complex.ofReal (d ℓ)) * (eigenvectorMatrix path3Eigenbasis)ᴴ) :=
            by simp only [Matrix.mul_assoc]
      _ = eigenvectorMatrix path3Eigenbasis * (Matrix.diagonal (fun ℓ ↦ Complex.ofReal (d ℓ)) *
          Matrix.diagonal (fun ℓ ↦ Complex.ofReal (d ℓ))) * (eigenvectorMatrix path3Eigenbasis)ᴴ :=
            by rw [conjTranspose_eigenvectorMatrix_mul_self, Matrix.mul_one]
               simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.diagonal_mul_diagonal]; congr 2; ext ℓ; simp [sq]
  change φ (W0ᵀ * W0 + W1ᵀ * W1) = φ 1
  rw [map_add, map_mul, map_mul, map_one, htr, htr, hW0, hW1, hprod, hprod, ← Matrix.add_mul,
    ← Matrix.mul_add]
  have hdiag_add :
      Matrix.diagonal (fun ℓ : Fin 3 ↦
        Complex.ofReal (path3LowPoly.eval (path3Eigenvalues ℓ) ^ 2)) +
      Matrix.diagonal (fun ℓ : Fin 3 ↦
        Complex.ofReal ((path3HighPoly 0).eval (path3Eigenvalues ℓ) ^ 2)) = 1 := by
    rw [Matrix.diagonal_add]; convert Matrix.diagonal_one using 2; ext ℓ
    exact_mod_cast path3Poly_pythagorean ℓ
  rw [hdiag_add, Matrix.mul_one, eigenvectorMatrix_mul_conjTranspose_self]

/-- Concrete partial-compression and `UFGConv-S` witness on `path3Network`: with signal
`X = (2, 0, 1)ᵀ` and positive threshold `lam = 1 / 2`, `frameletShrinkage` achieves strictly
partial compression `0 < compressionRatio < 1`, while `ufgConvShrinkage` reconstructs `X` at
`lam = 0` and non-trivially denoises `X` at `lam = 1 / 2`. -/
theorem path3_shrinkage_partial_compression_witness :
    let L := path3Network.laplacianMatrix
    let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun v _ ↦ ![2, 0, 1] v
    let lam : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
    let Y := stackedAnalysisMatrix L path3LowPoly path3HighPoly 0 1 * X
    (∀ m r, 0 < lam m r) ∧
      0 < compressionRatio (matrixEntries Y) (matrixEntries (frameletShrinkage lam Y)) ∧
      compressionRatio (matrixEntries Y) (matrixEntries (frameletShrinkage lam Y)) < 1 ∧
      ufgConvShrinkage L path3LowPoly path3HighPoly 0 1 0 1 X 1 = X ∧
      ufgConvShrinkage L path3LowPoly path3HighPoly 0 1 lam 1 X (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠
        X := by
  classical
  dsimp only
  set L := path3Network.laplacianMatrix
  set X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun v _ ↦ ![2, 0, 1] v
  set lam : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
  set Y := stackedAnalysisMatrix L path3LowPoly path3HighPoly 0 1 * X
  let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hL_mul : ∀ x : Fin 3 → ℝ, L *ᵥ x = ![x 0 - x 1, -x 0 + 2 * x 1 - x 2, -x 1 + x 2] := by
    intro x; ext v; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [L, laplacianMatrix_path3Network_apply]; fin_cases v <;> norm_num <;> ring
  have hW1_eq : polyHighPassOp L path3LowPoly path3HighPoly 0 0 (0 : Fin 1) =
      (1 / 30 : ℝ) • ((-7 : ℝ) • L ^ 2 + (31 : ℝ) • L) := by
    rw [show (0 : Fin 1) = ⟨0, zero_lt_one⟩ from rfl, polyHighPassOp_zero, neg_zero, zpow_zero,
      one_smul]; simp [path3HighPoly, Algebra.smul_def]
  have hW1_mul : ∀ x : Fin 3 → ℝ,
      polyHighPassOp L path3LowPoly path3HighPoly 0 0 (0 : Fin 1) *ᵥ x =
        (1 / 30 : ℝ) • ((-7 : ℝ) • (L *ᵥ (L *ᵥ x)) + (31 : ℝ) • (L *ᵥ x)) := fun x ↦ by
    rw [hW1_eq, sq, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_mulVec]
  have hY_high : ∀ p : Fin 3, Y (Sum.inr (0, 0), p) 0 = ![(9 / 10 : ℝ), -1, 1 / 10] p := fun p ↦ by
    have hcol : Y (Sum.inr (0, 0), p) 0 =
        (polyHighPassOp L path3LowPoly path3HighPoly 0 0 (0 : Fin 1) *ᵥ ![2, 0, 1]) p := by
      simp [Y, X, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hcol, hW1_mul, hL_mul, hL_mul]; fin_cases p <;> simp <;> norm_num
  let idx₁ : (FrameletChannel 1 1 × Fin 3) × Fin 1 := ((Sum.inr (0, 0), 1), 0)
  let idx₂ : (FrameletChannel 1 1 × Fin 3) × Fin 1 := ((Sum.inr (0, 0), 2), 0)
  have hshr₀ : frameletShrinkage lam Y (Sum.inr (0, 0), 0) 0 = 2 / 5 := by
    rw [frameletShrinkage_inr, hY_high 0]; simp only [lam, Matrix.cons_val_zero]
    rw [Real.softThreshold_of_ge (by norm_num) (by norm_num)]; norm_num
  have hshr₁_val : frameletShrinkage lam Y (Sum.inr (0, 0), 1) 0 = -1 / 2 := by
    rw [frameletShrinkage_inr, hY_high 1]
    simp only [lam, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Real.softThreshold_of_le_neg (by norm_num) (by norm_num)]; norm_num
  have hshr₂ : frameletShrinkage lam Y (Sum.inr (0, 0), 2) 0 = 0 := by
    rw [frameletShrinkage_inr, hY_high 2]; exact Real.softThreshold_of_abs_le (by norm_num [lam])
  have hpos_shr : 0 < nonzeroCount (matrixEntries (frameletShrinkage lam Y)) := by
    rw [nonzeroCount_eq_card_filter, Finset.card_pos]
    exact ⟨idx₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [idx₁, hshr₁_val]⟩⟩
  have hlt_cnt :
      nonzeroCount (matrixEntries (frameletShrinkage lam Y)) < nonzeroCount (matrixEntries Y) := by
    rw [nonzeroCount_eq_card_filter, nonzeroCount_eq_card_filter]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun x hx ↦ ?_) |>.mpr ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact support_frameletShrinkage_subset (fun _ _ ↦ by norm_num [lam]) Y hx
    · exact ⟨idx₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [idx₂, hY_high 2]⟩,
        fun hmem ↦ (Finset.mem_filter.mp hmem).2 (by simp [idx₂, hshr₂])⟩
  have hpos_Y : (0 : ℝ) < (nonzeroCount (matrixEntries Y) : ℝ) := by
    exact_mod_cast lt_trans hpos_shr hlt_cnt
  have hrec0 := ufgConvShrinkage_zero_unit_eq L path3LowPoly path3HighPoly 0 1
    path3_stackedAnalysisMatrix_tight X
  refine ⟨fun _ _ ↦ by norm_num [lam], ?_, ?_, hrec0, ?_⟩
  · rw [compressionRatio_def]; exact div_pos (by exact_mod_cast hpos_shr) hpos_Y
  · rw [compressionRatio_def, div_lt_one hpos_Y]; exact_mod_cast hlt_cnt
  · intro heq
    have hdiff0 : (ufgConvShrinkage L path3LowPoly path3HighPoly 0 1 0 1 X I₁ -
        ufgConvShrinkage L path3LowPoly path3HighPoly 0 1 lam 1 X I₁) 0 0 = 0 := by
      rw [hrec0, heq, sub_self, Matrix.zero_apply]
    have hdiag1 : Matrix.diagonal (1 : FrameletChannel 1 1 × Fin 3 → ℝ) = 1 := Matrix.diagonal_one
    rw [ufgConvShrinkage_def, ufgConvShrinkage_def, Matrix.mul_one, hdiag1, Matrix.one_mul,
      frameletShrinkage_zero] at hdiff0
    change (stackedSynthesisMatrix L path3LowPoly path3HighPoly 0 1 * Y -
        stackedSynthesisMatrix L path3LowPoly path3HighPoly 0 1 * frameletShrinkage lam Y) 0 0 = 0
      at hdiff0
    rw [← Matrix.mul_sub, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
      Fintype.sum_unique, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one] at hdiff0
    simp only [stackedSynthesisMatrix_apply, polyChannelOp_inr] at hdiff0
    have hlow0 : (∑ x : Fin 3, polyChannelOp L path3LowPoly path3HighPoly 0 1 (Sum.inl default)
        x 0 * (Y - frameletShrinkage lam Y) (Sum.inl default, x) 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [show (default : Unit) = () from rfl, Matrix.sub_apply, frameletShrinkage_inl,
          sub_self, mul_zero]
    rw [hlow0, zero_add] at hdiff0
    have hsymm := isSymm_polyHighPassOp path3Network.laplacianMatrix_transpose
      path3LowPoly path3HighPoly 0 0 (0 : Fin 1)
    have h10 := hsymm.apply 0 1; have h20 := hsymm.apply 0 2
    have hw_eval : (∑ x : Fin 3, polyHighPassOp L path3LowPoly path3HighPoly 0 0 (0 : Fin 1) x 0 *
        (Y - frameletShrinkage lam Y) (Sum.inr ((0 : Fin 1), (0 : Fin 1)), x) 0) =
        (polyHighPassOp L path3LowPoly path3HighPoly 0 0 (0 : Fin 1) *ᵥ
          ![(1 / 2 : ℝ), -1 / 2, 1 / 10]) 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
      rw [show polyHighPassOp L path3LowPoly path3HighPoly 0 0 (0 : Fin 1) 1 0 =
        polyHighPassOp L path3LowPoly path3HighPoly 0 0 (0 : Fin 1) 0 1 from h10,
        show polyHighPassOp L path3LowPoly path3HighPoly 0 0 (0 : Fin 1) 2 0 =
        polyHighPassOp L path3LowPoly path3HighPoly 0 0 (0 : Fin 1) 0 2 from h20]
      simp only [Matrix.sub_apply, hY_high 0, hY_high 1, hY_high 2, hshr₀, hshr₁_val, hshr₂,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [hw_eval, hW1_mul, hL_mul, hL_mul] at hdiff0; norm_num at hdiff0

/-- Existential summary of strict partial compression (`0 < compressionRatio < 1`) on
`path3Network`. -/
theorem path3_partial_compression_exists :
    ∃ (T₀ : Polynomial ℝ) (T : Fin 1 → Polynomial ℝ) (lam : Fin 1 → Fin 1 → ℝ)
      (X : Matrix (Fin 3) (Fin 1) ℝ),
      let Y := stackedAnalysisMatrix path3Network.laplacianMatrix T₀ T 0 1 * X
      (∀ m r, 0 < lam m r) ∧
        0 < compressionRatio (matrixEntries Y) (matrixEntries (frameletShrinkage lam Y)) ∧
        compressionRatio (matrixEntries Y) (matrixEntries (frameletShrinkage lam Y)) < 1 := by
  obtain ⟨hlam, hpos, hlt, _, _⟩ := path3_shrinkage_partial_compression_witness
  exact ⟨path3LowPoly, path3HighPoly, fun _ _ ↦ 1 / 2, Matrix.of fun v _ ↦ ![2, 0, 1] v,
    hlam, hpos, hlt⟩

/-- Joint non-vacuity witness for the centered orthonormal intercept-included LASSO optimality
theorems (`orthonormal_centered_lasso_intercept_residual_le_iff_eq` and
`orthonormal_centered_lasso_intercept_of_l1_bound`) using the two centered orthonormal Laplacian
eigenvectors `path3BasisRaw 1, path3BasisRaw 2` of `path3Network`. -/
theorem path3_centered_lasso_intercept_witness :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun v j ↦ path3BasisRaw j.succ v
    let y : Fin 3 → ℝ := ![1 + Real.sqrt 2, 1, 1 - Real.sqrt 2]
    let βHat := Optimization.vecSoftThreshold (fun _ ↦ (1 / 2 : ℝ)) (Aᵀ *ᵥ y)
    let yMean : ℝ := (∑ i : Fin 3, y i) / (Fintype.card (Fin 3) : ℝ)
    Aᵀ * A = 1 ∧ Aᵀ *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = 0 ∧ yMean = 1 ∧ βHat = ![3 / 2, 0] ∧
      Matrix.vecL2NormSq (fun i ↦ y i - yMean - (A *ᵥ βHat) i) <
        Matrix.vecL2NormSq (fun i ↦ y i - 0 - (A *ᵥ ![0, (3 / 2 : ℝ)]) i) := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun v j ↦ path3BasisRaw j.succ v
  let y : Fin 3 → ℝ := ![1 + Real.sqrt 2, 1, 1 - Real.sqrt 2]
  let βHat := Optimization.vecSoftThreshold (fun _ ↦ (1 / 2 : ℝ)) (Aᵀ *ᵥ y)
  let yMean : ℝ := (∑ i : Fin 3, y i) / (Fintype.card (Fin 3) : ℝ)
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs6 : Real.sqrt 6 ≠ 0 := by positivity
  have hA : Aᵀ * A = 1 := by
    ext j k; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases j <;> fin_cases k <;> simp [A, path3BasisRaw]
    · field_simp [hs2]; rw [Real.sq_sqrt (by positivity)]; norm_num
    · ring
    · ring
    · field_simp [hs6]; rw [Real.sq_sqrt (by positivity)]; norm_num
  have hcenter : Aᵀ *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = 0 := by
    ext j; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases j <;> simp [A, path3BasisRaw] <;> ring
  have hyMean : yMean = 1 := by
    simp [yMean, Fin.sum_univ_three, y]; ring
  have hATy : Aᵀ *ᵥ y = ![2, 0] := by
    ext j; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases j <;> simp [A, y, path3BasisRaw]
    · field_simp [hs2]; ring
    · ring
  have hβHat : βHat = ![3 / 2, 0] := by
    ext j; simp only [βHat, Optimization.vecSoftThreshold_apply, hATy]
    fin_cases j <;> dsimp
    · rw [Real.softThreshold_of_ge (by norm_num) (by norm_num)]; norm_num
    · rw [Real.softThreshold_of_abs_le (by norm_num)]
  have hball : Matrix.vecL1Norm (![0, (3 / 2 : ℝ)] : Fin 2 → ℝ) ≤ Matrix.vecL1Norm βHat := by
    rw [Matrix.vecL1Norm_def, Matrix.vecL1Norm_def, hβHat, Fin.sum_univ_two, Fin.sum_univ_two]
    simp
  have hopt := orthonormal_centered_lasso_intercept_residual_le_iff_eq hA hcenter
    (by norm_num : (0 : ℝ) ≤ 1 / 2) y 0 hball
  have hne : ¬((0 : ℝ) = yMean ∧ (![0, (3 / 2 : ℝ)] : Fin 2 → ℝ) = βHat) := by
    intro ⟨h0, _⟩; linarith [hyMean, h0]
  refine ⟨hA, hcenter, hyMean, hβHat,
    lt_of_le_of_ne hopt.1 (fun heq ↦ hne (hopt.2.mp heq.symm.le))⟩

end Papers.arxiv_2102_06986
