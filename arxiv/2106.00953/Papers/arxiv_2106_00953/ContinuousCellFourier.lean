module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2106_00953.ContinuousCellIBP

import PaperLib.Analysis.Fourier.TorusMultiplier
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Fourier Multipliers and Parabolic Symbols for `arxiv-2106.00953`

Develops the $L^2(\mathbb{T}^{d+1})$ Fourier isomorphism, compact multiplier operators, parabolic
symbol bounds, mean-zero orthogonal decomposition, and the compact advection perturbation
$(\mathbf{v} \cdot \nabla_{\mathbf{x}}) \mathcal{L}_0^{-1}$ (`arXiv:2106.00953v1`).

## Main declarations

* `Papers.«arxiv-2106.00953».L2ST`, `Papers.«arxiv-2106.00953».norm_mFourierCoeff_L2_le`,
  `Papers.«arxiv-2106.00953».mFourierCoeff_toLp_vol`,
  `Papers.«arxiv-2106.00953».mFourierLpVol`,
  `Papers.«arxiv-2106.00953».mFourierCoeff_L2_finsetSum`,
  `Papers.«arxiv-2106.00953».hasSum_mFourier_series_L2_vol`,
  `Papers.«arxiv-2106.00953».hasSum_prod_mFourierCoeff_vol`,
  `Papers.«arxiv-2106.00953».hasSum_sq_mFourierCoeff_vol`
* `Papers.«arxiv-2106.00953».mulContCLM`, `Papers.«arxiv-2106.00953».mulContCLM_ae`,
  `Papers.«arxiv-2106.00953».mFourierCoeff_mulContCLM`,
  `Papers.«arxiv-2106.00953».meanCLM`, `Papers.«arxiv-2106.00953».meanCLM_apply`,
  `Papers.«arxiv-2106.00953».L2Zero`, `Papers.«arxiv-2106.00953».mem_L2Zero_iff`,
  `Papers.«arxiv-2106.00953».projZeroCLM`, `Papers.«arxiv-2106.00953».coe_projZeroCLM_apply`
* `Papers.«arxiv-2106.00953».paraWeight`, `Papers.«arxiv-2106.00953».paraWeight_def`,
  `Papers.«arxiv-2106.00953».paraWeight_apply`, `Papers.«arxiv-2106.00953».one_le_paraWeight`,
  `Papers.«arxiv-2106.00953».paraWeight_add_le`,
  `Papers.«arxiv-2106.00953».paraWeight_le_mul_one_add_norm_sq`,
  `Papers.«arxiv-2106.00953».norm_le_paraWeight`,
  `Papers.«arxiv-2106.00953».lamSym`, `Papers.«arxiv-2106.00953».lamSym_def`,
  `Papers.«arxiv-2106.00953».lamSym_apply`, `Papers.«arxiv-2106.00953».lamSym_ne_zero`,
  `Papers.«arxiv-2106.00953».lamInvSym`, `Papers.«arxiv-2106.00953».lamInvSym_def`,
  `Papers.«arxiv-2106.00953».lamInvSym_zero`, `Papers.«arxiv-2106.00953».lamInvSym_of_ne_zero`,
  `Papers.«arxiv-2106.00953».lamInvSym_mul_lamSym`,
  `Papers.«arxiv-2106.00953».paraWeight_le_norm_lamSym`,
  `Papers.«arxiv-2106.00953».paraWeight_mul_norm_lamInvSym_le`,
  `Papers.«arxiv-2106.00953».muSym`, `Papers.«arxiv-2106.00953».muSym_def`,
  `Papers.«arxiv-2106.00953».muSym_apply`
* `Papers.«arxiv-2106.00953».cellL0Inv`, `Papers.«arxiv-2106.00953».mFourierCoeff_cellL0Inv`,
  `Papers.«arxiv-2106.00953».cellDSpaceL0Inv`,
  `Papers.«arxiv-2106.00953».mFourierCoeff_cellDSpaceL0Inv`,
  `Papers.«arxiv-2106.00953».velContinuous`, `Papers.«arxiv-2106.00953».velContinuous_apply`,
  `Papers.«arxiv-2106.00953».cellAdvL0Inv`, `Papers.«arxiv-2106.00953».cellAdvL0Inv_apply`,
  `Papers.«arxiv-2106.00953».isCompactOperator_cellAdvL0Inv`,
  `Papers.«arxiv-2106.00953».mFourierCoeff_cellAdvL0Inv`,
  `Papers.«arxiv-2106.00953».meanCLM_cellAdvL0Inv`
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set
open scoped ComplexConjugate ENNReal InnerProductSpace Real Topology lp

namespace Papers.arxiv_2106_00953

section L2FourierAndOperators

/-- Complex $L^2$ space on the unified space-time torus `UnitAddTorus (Fin (d + 1))`. -/
abbrev L2ST (d : ℕ) := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin (d + 1))))

private def lpCastMeasure {α : Type*} [MeasurableSpace α] {μ₁ μ₂ : Measure α} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastMeasure {n : ℕ}
    {μ₁ μ₂ : Measure (UnitAddTorus (Fin n))} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) (k : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (lpCastMeasure h f) k = UnitAddTorus.mFourierCoeff f k := by
  subst h; rfl

private theorem integral_conj_mul_lpCastMeasure {n : ℕ}
    {μ₁ μ₂ : Measure (UnitAddTorus (Fin n))} (h : μ₁ = μ₂) (f g : Lp ℂ 2 μ₁) :
    ∫ t, conj ((lpCastMeasure h f) t) * (lpCastMeasure h g) t ∂μ₂ =
      ∫ t, conj (f t) * g t ∂μ₁ := by subst h; rfl

private def mFourierReprVol (d : ℕ) : L2ST d ≃ₗᵢ[ℂ] lp (fun _ : Fin (d + 1) → ℤ ↦ ℂ) 2 :=
  (lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin (d + 1)))).trans
    UnitAddTorus.mFourierBasis.repr

private theorem mFourierReprVol_apply_aux {d : ℕ} (f : L2ST d) (k : Fin (d + 1) → ℤ) :
    mFourierReprVol d f k = UnitAddTorus.mFourierCoeff f k :=
  (UnitAddTorus.mFourierBasis_repr _ k).trans (mFourierCoeff_lpCastMeasure _ f k)

/-- Fourier coefficients of an $L^2$ function are bounded by its $L^2$ norm. -/
theorem norm_mFourierCoeff_L2_le {d : ℕ} (f : L2ST d) (k : Fin (d + 1) → ℤ) :
    ‖UnitAddTorus.mFourierCoeff f k‖ ≤ ‖f‖ := by
  rw [← mFourierReprVol_apply_aux, ← (mFourierReprVol d).norm_map f]
  exact lp.norm_apply_le_norm (by norm_num) (mFourierReprVol d f) k

/-- Fourier coefficients of `ContinuousMap.toLp 2 volume ℂ f` equal those of `f`. -/
theorem mFourierCoeff_toLp_vol {n : ℕ} (f : C(UnitAddTorus (Fin n), ℂ)) (k : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (ContinuousMap.toLp 2 volume ℂ f) k =
      UnitAddTorus.mFourierCoeff f k := by
  have hcoe : (ContinuousMap.toLp 2 volume ℂ f : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume] f :=
    ContinuousMap.coeFn_toLp volume f
  have hlhs : UnitAddTorus.mFourierCoeff (ContinuousMap.toLp 2 volume ℂ f) k =
      ∫ z : UnitAddTorus (Fin n),
        UnitAddTorus.mFourier (-k) z •
          (ContinuousMap.toLp 2 volume ℂ f : UnitAddTorus (Fin n) → ℂ) z :=
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume _ k
  have hrhs : UnitAddTorus.mFourierCoeff f k =
      ∫ z : UnitAddTorus (Fin n), UnitAddTorus.mFourier (-k) z • f z :=
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume f k
  rw [hlhs, hrhs]
  refine integral_congr_ae (hcoe.mono fun z hz ↦ ?_)
  dsimp only at hz ⊢
  rw [hz]

/-- Fourier basis monomial `mFourier k` embedded into `L2ST d`. -/
def mFourierLpVol (d : ℕ) (k : Fin (d + 1) → ℤ) : L2ST d :=
  ContinuousMap.toLp 2 volume ℂ (UnitAddTorus.mFourier k)

private theorem mFourierReprVol_mFourierLpVol (d : ℕ) (k : Fin (d + 1) → ℤ) :
    mFourierReprVol d (mFourierLpVol d k) = lp.single 2 k 1 := by
  ext n; rw [mFourierReprVol_apply_aux, mFourierLpVol, mFourierCoeff_toLp_vol,
    TauCeti.UnitAddTorus.mFourierCoeff_mFourier, lp.single_apply, Pi.single_apply]

/-- Fourier coefficients of a finite linear combination of `mFourierLpVol`. -/
theorem mFourierCoeff_L2_finsetSum {d : ℕ} (S : Finset (Fin (d + 1) → ℤ))
    (c : (Fin (d + 1) → ℤ) → ℂ) (w : L2ST d) (hw : w = ∑ k ∈ S, c k • mFourierLpVol d k)
    (n : Fin (d + 1) → ℤ) :
    UnitAddTorus.mFourierCoeff w n =
      ∑ k ∈ S, c k * (Pi.single k 1 : (Fin (d + 1) → ℤ) → ℂ) n := by
  rw [hw, ← mFourierReprVol_apply_aux, map_sum]
  simp_rw [map_smul, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mFourierReprVol_mFourierLpVol, lp.single_apply]

/-- $L^2$ Fourier series convergence on `UnitAddTorus (Fin (d + 1))`. -/
theorem hasSum_mFourier_series_L2_vol {d : ℕ} (w : L2ST d) :
    HasSum (fun k ↦ UnitAddTorus.mFourierCoeff w k • mFourierLpVol d k) w := by
  have h := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (mFourierReprVol d w)
  unfold HasSum at h ⊢
  have hsym := (mFourierReprVol d).symm.continuous.continuousAt.tendsto.comp h
  rw [LinearIsometryEquiv.symm_apply_apply] at hsym
  refine hsym.congr fun s ↦ ?_
  simp only [Function.comp_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine (mFourierReprVol d).injective ?_
  rw [(mFourierReprVol d).apply_symm_apply, map_smul, mFourierReprVol_mFourierLpVol,
    mFourierReprVol_apply_aux, ← lp.single_smul, smul_eq_mul, mul_one]

/-- Parseval pairing identity on `L2ST d`. -/
theorem hasSum_prod_mFourierCoeff_vol {d : ℕ} (f g : L2ST d) :
    HasSum (fun k ↦ conj (UnitAddTorus.mFourierCoeff f k) * UnitAddTorus.mFourierCoeff g k)
      (∫ z, conj (f z) * g z) := by
  let e := lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin (d + 1)))
  have hL : (fun k ↦ conj (UnitAddTorus.mFourierCoeff (e f) k) *
      UnitAddTorus.mFourierCoeff (e g) k) =
      fun k ↦ conj (UnitAddTorus.mFourierCoeff f k) * UnitAddTorus.mFourierCoeff g k :=
    funext fun k ↦ by rw [mFourierCoeff_lpCastMeasure, mFourierCoeff_lpCastMeasure]
  have hR := integral_conj_mul_lpCastMeasure
    (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin (d + 1))) f g
  exact hL ▸ hR ▸ UnitAddTorus.hasSum_prod_mFourierCoeff (e f) (e g)

/-- Plancherel $L^2$ norm identity on `L2ST d`. -/
theorem hasSum_sq_mFourierCoeff_vol {d : ℕ} (f : L2ST d) :
    HasSum (fun k ↦ ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2) (‖f‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (hasSum_prod_mFourierCoeff_vol f f)
  have hL : (fun k ↦ Complex.reCLM (conj (UnitAddTorus.mFourierCoeff f k) *
      UnitAddTorus.mFourierCoeff f k)) = fun k ↦ ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 :=
    funext fun k ↦ by rw [Complex.reCLM_apply, Complex.conj_mul', ← ofReal_pow, ofReal_re]
  have hR : Complex.reCLM (∫ z, conj (f z) * f z) = ‖f‖ ^ 2 := by
    have hi : (∫ z, conj (f z) * f z) = ⟪f, f⟫_ℂ := by
      rw [L2.inner_def]; exact integral_congr_ae (Eventually.of_forall fun z ↦ by
        dsimp only; rw [RCLike.inner_apply, mul_comm])
    rw [hi, Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  rwa [hL, hR] at h

private def toLinf {ι : Type*} (m : ι → ℂ) (hm : ∃ C, ∀ k, ‖m k‖ ≤ C) : ℓ^∞(ι, ℂ) :=
  ⟨m, memℓp_infty (by obtain ⟨C, hC⟩ := hm; exact ⟨C, by rintro _ ⟨k, rfl⟩; exact hC k⟩)⟩

private theorem isCompactOperator_scalarMultiplierCLM {d : ℕ}
    (m : (Fin (d + 1) → ℤ) → ℂ) (hm : ∃ C, ∀ k, ‖m k‖ ≤ C)
    (h0 : Tendsto (fun k ↦ ‖m k‖) cofinite (𝓝 0)) :
    IsCompactOperator (UnitAddTorus.scalarMultiplierCLM m hm) := by
  let diag := (mFourierReprVol d).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((lp.diagonalCLM (p := 2) (toLinf m hm)).comp
      (mFourierReprVol d).toLinearIsometry.toContinuousLinearMap)
  have heq : UnitAddTorus.scalarMultiplierCLM m hm = diag := by
    ext w : 1; refine UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ ?_
    rw [UnitAddTorus.mFourierCoeff_scalarMultiplierCLM, ← mFourierReprVol_apply_aux (diag w) k]
    dsimp only [diag, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rw [LinearIsometryEquiv.apply_symm_apply, lp.diagonalCLM_apply, mFourierReprVol_apply_aux]
    rfl
  rw [heq, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact ((lp.isCompactOperator_diagonalCLM (p := 2) (toLinf m hm) h0).comp_clm _).clm_comp _

private lemma mulContMem {d : ℕ} (φ : C(UnitAddTorus (Fin (d + 1)), ℂ)) (w : L2ST d) :
    MemLp (fun z ↦ φ z * w z) 2 volume :=
  (Lp.memLp w).of_le_mul (φ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable w))
    (Eventually.of_forall fun z ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm z) (norm_nonneg _))

/-- Pointwise multiplication by a continuous function on `L2ST d`. -/
def mulContCLM {d : ℕ} (φ : C(UnitAddTorus (Fin (d + 1)), ℂ)) : L2ST d →L[ℂ] L2ST d :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (mulContMem φ w).toLp (fun z ↦ φ z * w z)
      map_add' := fun u w ↦ by
        ext1
        filter_upwards [(mulContMem φ (u + w)).coeFn_toLp, (mulContMem φ u).coeFn_toLp,
          (mulContMem φ w).coeFn_toLp, Lp.coeFn_add u w,
          Lp.coeFn_add ((mulContMem φ u).toLp _) ((mulContMem φ w).toLp _)]
          with z h1 h2 h3 ha hb
        simp only [Pi.add_apply] at ha hb ⊢; rw [h1, hb, h2, h3, ha, mul_add]
      map_smul' := fun c w ↦ by
        ext1
        filter_upwards [(mulContMem φ (c • w)).coeFn_toLp, (mulContMem φ w).coeFn_toLp,
          Lp.coeFn_smul c w, Lp.coeFn_smul c ((mulContMem φ w).toLp _)] with z h1 h2 hs1 hs2
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hs1 hs2 ⊢
        rw [h1, hs2, h2, hs1]; ring }
    ‖φ‖ fun w ↦ Lp.norm_le_mul_norm_of_ae_le_mul ((mulContMem φ w).coeFn_toLp.mono fun z hz ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at hz ⊢; rw [hz, norm_mul]
      exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm z) (norm_nonneg _))

/-- Almost-everywhere representative of `mulContCLM φ w`. -/
theorem mulContCLM_ae {d : ℕ} (φ : C(UnitAddTorus (Fin (d + 1)), ℂ)) (w : L2ST d) :
    (mulContCLM φ w : UnitAddTorus (Fin (d + 1)) → ℂ) =ᵐ[volume] fun z ↦ φ z * w z :=
  (mulContMem φ w).coeFn_toLp

/-- Convolution formula for Fourier coefficients of `mulContCLM φ w`. -/
theorem mFourierCoeff_mulContCLM {d : ℕ} (φ : C(UnitAddTorus (Fin (d + 1)), ℂ))
    (hφ : (φ : UnitAddTorus (Fin (d + 1)) → ℂ) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1)))
    (w : L2ST d) (k : Fin (d + 1) → ℤ) :
    UnitAddTorus.mFourierCoeff (mulContCLM φ w) k =
      ∑' m, UnitAddTorus.mFourierCoeff (φ : _ → ℂ) (k - m) * UnitAddTorus.mFourierCoeff w m := by
  have hsum : Summable fun m ↦ ‖UnitAddTorus.mFourierCoeff (φ : _ → ℂ) m‖ := by
    simpa using TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow hφ zero_le_one 0
  have hpt (z : UnitAddTorus (Fin (d + 1))) :
      HasSum (fun m ↦ UnitAddTorus.mFourierCoeff (φ : _ → ℂ) m * UnitAddTorus.mFourier m z) (φ z) :=
    Pi.hasSum.1 (TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier hφ) z
  let F (m : Fin (d + 1) → ℤ) (z : UnitAddTorus (Fin (d + 1))) : ℂ :=
    UnitAddTorus.mFourier (-k) z *
      (UnitAddTorus.mFourierCoeff (φ : _ → ℂ) m * UnitAddTorus.mFourier m z * w z)
  have hint (m : Fin (d + 1) → ℤ) : Integrable (F m) := by
    have hsm : (fun z ↦ (UnitAddTorus.mFourier (-k) z *
        (UnitAddTorus.mFourierCoeff (φ : _ → ℂ) m * UnitAddTorus.mFourier m z)) • w z) = F m :=
      funext fun z ↦ by dsimp only [F]; rw [smul_eq_mul]; ring
    rw [← hsm]
    refine ((Lp.memLp w).integrable one_le_two).bdd_smul
      ‖UnitAddTorus.mFourierCoeff (φ : _ → ℂ) m‖
      (((UnitAddTorus.mFourier (-k)).continuous.mul
        (continuous_const.mul (UnitAddTorus.mFourier m).continuous)).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    simp [UnitAddTorus.norm_mFourier_apply]
  have hnorm (m : Fin (d + 1) → ℤ) :
      ∫ z, ‖F m z‖ = ‖UnitAddTorus.mFourierCoeff (φ : _ → ℂ) m‖ * ∫ z, ‖w z‖ := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp [F, UnitAddTorus.norm_mFourier_apply]
  have hint_ae : (∫ z, UnitAddTorus.mFourier (-k) z * (mulContCLM φ w) z) =
      ∫ z, UnitAddTorus.mFourier (-k) z * (φ z * w z) :=
    integral_congr_ae ((mulContCLM_ae φ w).mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz])
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp_rw [smul_eq_mul]
  rw [hint_ae]
  have hlhs : (∫ z, UnitAddTorus.mFourier (-k) z * (φ z * w z)) = ∫ z, ∑' m, F m z := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hsm := (((hpt z).mul_right (w z)).mul_left (UnitAddTorus.mFourier (-k) z)).tsum_eq
    simpa [F, mul_assoc] using hsm.symm
  rw [hlhs, ← MeasureTheory.integral_tsum_of_summable_integral_norm hint
    (by simpa only [hnorm] using hsum.mul_right _)]
  have heq : (∑' m, ∫ z, F m z) = ∑' m, UnitAddTorus.mFourierCoeff (φ : _ → ℂ) m *
      UnitAddTorus.mFourierCoeff w (k - m) := by
    refine tsum_congr fun m ↦ ?_
    rw [mul_comm (UnitAddTorus.mFourierCoeff (φ : _ → ℂ) m),
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hm : UnitAddTorus.mFourier (-k) z * UnitAddTorus.mFourier m z =
        UnitAddTorus.mFourier (-(k - m)) z := by
      rw [← UnitAddTorus.mFourier_add]; congr 2; abel
    dsimp only; rw [smul_eq_mul, ← hm]; dsimp only [F]; ring
  rw [heq]; exact ((Equiv.subLeft k).tsum_eq fun m ↦ UnitAddTorus.mFourierCoeff (φ : _ → ℂ) m *
    UnitAddTorus.mFourierCoeff w (k - m)).symm.trans (tsum_congr fun m ↦ by simp)

/-- Space-time average continuous linear functional on `L2ST d`. -/
def meanCLM (d : ℕ) : L2ST d →L[ℂ] ℂ := innerSL ℂ (mFourierLpVol d 0)

/-- `meanCLM d w` equals the zeroth Fourier coefficient of `w`. -/
theorem meanCLM_apply {d : ℕ} (w : L2ST d) :
    meanCLM d w = UnitAddTorus.mFourierCoeff w 0 := by
  change ⟪mFourierLpVol d 0, w⟫_ℂ = _
  have h1 : (mFourierLpVol d 0 : UnitAddTorus (Fin (d + 1)) → ℂ) =ᵐ[volume] fun _ ↦ (1 : ℂ) := by
    have hae : (ContinuousMap.toLp 2 volume ℂ
        (UnitAddTorus.mFourier (d := Fin (d + 1)) 0) :
        UnitAddTorus (Fin (d + 1)) → ℂ) =ᵐ[volume]
        UnitAddTorus.mFourier (d := Fin (d + 1)) 0 :=
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume _
    refine hae.mono fun z hz ↦ ?_
    change (ContinuousMap.toLp 2 volume ℂ (UnitAddTorus.mFourier (d := Fin (d + 1)) 0)) z = _
    rw [hz, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply]
  rw [L2.inner_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine integral_congr_ae (h1.mono fun z hz ↦ ?_)
  dsimp only at hz ⊢
  rw [RCLike.inner_apply, smul_eq_mul, hz, neg_zero, UnitAddTorus.mFourier_zero,
    ContinuousMap.one_apply, map_one, one_mul, mul_one]

/-- Closed subspace of mean-zero functions in `L2ST d`. -/
def L2Zero (d : ℕ) : Submodule ℂ (L2ST d) := LinearMap.ker (meanCLM d).toLinearMap

/-- Membership characterization for `L2Zero d`. -/
@[simp] theorem mem_L2Zero_iff {d : ℕ} {w : L2ST d} : w ∈ L2Zero d ↔ meanCLM d w = 0 := by
  rw [L2Zero, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

/-- Completeness of `L2Zero d` as a closed subspace of `L2ST d`. -/
instance instCompleteSpaceL2Zero (d : ℕ) : CompleteSpace (L2Zero d) :=
  (isClosed_singleton.preimage (meanCLM d).continuous).completeSpace_coe

/-- Orthogonal projection from `L2ST d` onto `L2Zero d`. -/
def projZeroCLM (d : ℕ) : L2ST d →L[ℂ] L2Zero d :=
  (ContinuousLinearMap.id ℂ (L2ST d) - (meanCLM d).smulRight (mFourierLpVol d 0)).codRestrict
    (L2Zero d) fun w ↦ by
      rw [mem_L2Zero_iff, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, map_sub, map_smul, smul_eq_mul, meanCLM_apply,
        meanCLM_apply, mFourierLpVol, mFourierCoeff_toLp_vol,
        TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
      simp

/-- Evaluation of `projZeroCLM` in the ambient space `L2ST d`. -/
theorem coe_projZeroCLM_apply {d : ℕ} (w : L2ST d) :
    (projZeroCLM d w : L2ST d) = w - meanCLM d w • mFourierLpVol d 0 := by
  rfl

end L2FourierAndOperators

section ParabolicSymbols

/-- Anisotropic parabolic weight $1 + |k_0| + \sum_{i=1}^d k_i^2$. -/
def paraWeight {d : ℕ} (k : Fin (d + 1) → ℤ) : ℝ :=
  1 + |(k 0 : ℝ)| + ∑ i : Fin d, (k i.succ : ℝ) ^ 2

/-- Definitional unfolding of `paraWeight`. -/
theorem paraWeight_def {d : ℕ} :
    (paraWeight (d := d) : (Fin (d + 1) → ℤ) → ℝ) =
      fun k ↦ 1 + |(k 0 : ℝ)| + ∑ i : Fin d, (k i.succ : ℝ) ^ 2 := by
  rfl

/-- Pointwise evaluation of `paraWeight`. -/
theorem paraWeight_apply {d : ℕ} (k : Fin (d + 1) → ℤ) :
    paraWeight k = 1 + |(k 0 : ℝ)| + ∑ i : Fin d, (k i.succ : ℝ) ^ 2 := by
  rfl

/-- Fourier symbol of $\mathcal{L}_0 = \partial_\tau + \frac{\sigma^2}{2} \Delta_{\mathbf{x}}$. -/
def lamSym {d : ℕ} (σ : ℝ) (k : Fin (d + 1) → ℤ) : ℂ :=
  ((-2 * π ^ 2 * σ ^ 2 * ∑ i : Fin d, (k i.succ : ℝ) ^ 2 : ℝ) : ℂ) +
    ((2 * π * (k 0 : ℝ) : ℝ) : ℂ) * I

/-- Definitional unfolding of `lamSym`. -/
theorem lamSym_def {d : ℕ} (σ : ℝ) :
    (lamSym (d := d) σ : (Fin (d + 1) → ℤ) → ℂ) = fun k ↦
      ((-2 * π ^ 2 * σ ^ 2 * ∑ i : Fin d, (k i.succ : ℝ) ^ 2 : ℝ) : ℂ) +
        ((2 * π * (k 0 : ℝ) : ℝ) : ℂ) * I := by
  rfl

/-- Pointwise evaluation of `lamSym`. -/
theorem lamSym_apply {d : ℕ} (σ : ℝ) (k : Fin (d + 1) → ℤ) :
    lamSym σ k = ((-2 * π ^ 2 * σ ^ 2 * ∑ i : Fin d, (k i.succ : ℝ) ^ 2 : ℝ) : ℂ) +
      ((2 * π * (k 0 : ℝ) : ℝ) : ℂ) * I := by
  rfl

/-- Inverse symbol of $\mathcal{L}_0$, vanishing at $k = 0$. -/
def lamInvSym {d : ℕ} (σ : ℝ) (k : Fin (d + 1) → ℤ) : ℂ :=
  if k = 0 then 0 else (lamSym σ k)⁻¹

/-- Definitional unfolding of `lamInvSym`. -/
theorem lamInvSym_def {d : ℕ} (σ : ℝ) :
    (lamInvSym (d := d) σ : (Fin (d + 1) → ℤ) → ℂ) =
      fun k ↦ if k = 0 then 0 else (lamSym σ k)⁻¹ := by
  rfl

/-- Value of `lamInvSym` at frequency zero. -/
@[simp] theorem lamInvSym_zero {d : ℕ} (σ : ℝ) : lamInvSym (d := d) σ 0 = 0 := by
  rw [lamInvSym_def]; simp

/-- Value of `lamInvSym` at a nonzero frequency. -/
theorem lamInvSym_of_ne_zero {d : ℕ} (σ : ℝ) {k : Fin (d + 1) → ℤ} (hk : k ≠ 0) :
    lamInvSym σ k = (lamSym σ k)⁻¹ := by
  rw [lamInvSym_def]; simp [hk]

/-- Fourier symbol of $\partial_{x_i} \mathcal{L}_0^{-1}$. -/
def muSym {d : ℕ} (σ : ℝ) (i : Fin d) (k : Fin (d + 1) → ℤ) : ℂ :=
  (2 * π * I * (k i.succ : ℂ)) * lamInvSym σ k

/-- Definitional unfolding of `muSym`. -/
theorem muSym_def {d : ℕ} (σ : ℝ) (i : Fin d) :
    (muSym (d := d) σ i : (Fin (d + 1) → ℤ) → ℂ) =
      fun k ↦ (2 * π * I * (k i.succ : ℂ)) * lamInvSym σ k := by
  rfl

/-- Pointwise evaluation of `muSym`. -/
theorem muSym_apply {d : ℕ} (σ : ℝ) (i : Fin d) (k : Fin (d + 1) → ℤ) :
    muSym σ i k = (2 * π * I * (k i.succ : ℂ)) * lamInvSym σ k := by
  rfl

/-- Lower bound `1 ≤ paraWeight k`. -/
theorem one_le_paraWeight {d : ℕ} (k : Fin (d + 1) → ℤ) : 1 ≤ paraWeight k := by
  have h2 : (0 : ℝ) ≤ ∑ i : Fin d, (k i.succ : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [paraWeight_apply]; linarith [abs_nonneg (k 0 : ℝ)]

/-- Elliptic-parabolic lower bound on `‖lamSym σ k‖` and decay of `lamInvSym σ k`. -/
theorem paraWeight_le_norm_lamSym {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) {k : Fin (d + 1) → ℤ}
    (hk : k ≠ 0) :
    min (2 * π) (2 * π ^ 2 * σ ^ 2) ≤ ‖lamSym σ k‖ ∧
      paraWeight k * ‖lamInvSym σ k‖ ≤ 3 * (min (2 * π) (2 * π ^ 2 * σ ^ 2))⁻¹ := by
  set c := min (2 * π) (2 * π ^ 2 * σ ^ 2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hre : (lamSym σ k).re = -2 * π ^ 2 * σ ^ 2 * ∑ i : Fin d, (k i.succ : ℝ) ^ 2 := by
    rw [lamSym_apply, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
  have him : (lamSym σ k).im = 2 * π * (k 0 : ℝ) := by
    rw [lamSym_apply, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
  have hre_abs : |(lamSym σ k).re| = 2 * π ^ 2 * σ ^ 2 * ∑ i : Fin d, (k i.succ : ℝ) ^ 2 := by
    rw [hre, show -2 * π ^ 2 * σ ^ 2 * ∑ i : Fin d, (k i.succ : ℝ) ^ 2 =
      -(2 * π ^ 2 * σ ^ 2 * ∑ i : Fin d, (k i.succ : ℝ) ^ 2) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  have hlow : c ≤ ‖lamSym σ k‖ := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hk
    refine Fin.cases (fun ha0 ↦ ?_) (fun i hai ↦ ?_) a ha
    · have h1 : (1 : ℝ) ≤ |(k 0 : ℝ)| := by exact_mod_cast Int.one_le_abs ha0
      calc c ≤ 2 * π := min_le_left _ _
        _ ≤ 2 * π * |(k 0 : ℝ)| := le_mul_of_one_le_right (by positivity) h1
        _ = |(lamSym σ k).im| := by
            rw [him, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
        _ ≤ ‖lamSym σ k‖ := Complex.abs_im_le_norm _
    · have h1 : (1 : ℝ) ≤ (k i.succ : ℝ) ^ 2 := by
        have h1a : (1 : ℝ) ≤ |(k i.succ : ℝ)| := by exact_mod_cast Int.one_le_abs hai
        nlinarith [sq_abs (k i.succ : ℝ)]
      have hs : (1 : ℝ) ≤ ∑ j : Fin d, (k j.succ : ℝ) ^ 2 :=
        h1.trans (Finset.single_le_sum (f := fun j : Fin d ↦ (k j.succ : ℝ) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
      calc c ≤ 2 * π ^ 2 * σ ^ 2 := min_le_right _ _
        _ ≤ 2 * π ^ 2 * σ ^ 2 * ∑ j : Fin d, (k j.succ : ℝ) ^ 2 :=
          le_mul_of_one_le_right (by positivity) hs
        _ = |(lamSym σ k).re| := hre_abs.symm
        _ ≤ ‖lamSym σ k‖ := Complex.abs_re_le_norm _
  refine ⟨hlow, ?_⟩
  rw [lamInvSym_of_ne_zero σ hk, norm_inv]
  have h0 : |(k 0 : ℝ)| ≤ c⁻¹ * ‖lamSym σ k‖ := calc
    |(k 0 : ℝ)| = (2 * π)⁻¹ * |(lamSym σ k).im| := by
        rw [him, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
        have hpi : (2 * π) ≠ 0 := by positivity
        field_simp
    _ ≤ c⁻¹ * ‖lamSym σ k‖ := mul_le_mul ((inv_le_inv₀ (by positivity) hc).2 (min_le_left _ _))
        (Complex.abs_im_le_norm _) (abs_nonneg _) (inv_nonneg.2 hc.le)
  have hS : ∑ i : Fin d, (k i.succ : ℝ) ^ 2 ≤ c⁻¹ * ‖lamSym σ k‖ := calc
    ∑ i : Fin d, (k i.succ : ℝ) ^ 2 = (2 * π ^ 2 * σ ^ 2)⁻¹ * |(lamSym σ k).re| := by
        rw [hre_abs]; field_simp
    _ ≤ c⁻¹ * ‖lamSym σ k‖ := mul_le_mul ((inv_le_inv₀ (by positivity) hc).2 (min_le_right _ _))
        (Complex.abs_re_le_norm _) (abs_nonneg _) (inv_nonneg.2 hc.le)
  have h1 : 1 ≤ c⁻¹ * ‖lamSym σ k‖ := (le_inv_mul_iff₀ hc).2 (by simpa using hlow)
  have hpw : paraWeight k ≤ 3 * (c⁻¹ * ‖lamSym σ k‖) := by rw [paraWeight_apply]; linarith
  calc paraWeight k * ‖lamSym σ k‖⁻¹ ≤ 3 * (c⁻¹ * ‖lamSym σ k‖) * ‖lamSym σ k‖⁻¹ := by gcongr
    _ = 3 * c⁻¹ := by have : ‖lamSym σ k‖ ≠ 0 := (hc.trans_le hlow).ne'; field_simp

/-- Nonzero-ness of `lamSym σ k` for `σ ≠ 0` and `k ≠ 0`. -/
theorem lamSym_ne_zero {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) {k : Fin (d + 1) → ℤ} (hk : k ≠ 0) :
    lamSym σ k ≠ 0 := fun h0 ↦ by
  have := (paraWeight_le_norm_lamSym hσ hk).1
  rw [h0, norm_zero] at this
  linarith [lt_min (by positivity : 0 < 2 * π) (by positivity : 0 < 2 * π ^ 2 * σ ^ 2)]

/-- Cancellation `lamInvSym σ k * lamSym σ k = 1` for `σ ≠ 0` and `k ≠ 0`. -/
theorem lamInvSym_mul_lamSym {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) {k : Fin (d + 1) → ℤ} (hk : k ≠ 0) :
    lamInvSym σ k * lamSym σ k = 1 := by
  rw [lamInvSym_of_ne_zero σ hk, inv_mul_cancel₀ (lamSym_ne_zero hσ hk)]

/-- Universal upper bound on `paraWeight k * ‖lamInvSym σ k‖`. -/
theorem paraWeight_mul_norm_lamInvSym_le {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (k : Fin (d + 1) → ℤ) :
    paraWeight k * ‖lamInvSym σ k‖ ≤ 3 * (min (2 * π) (2 * π ^ 2 * σ ^ 2))⁻¹ := by
  have hc : 0 < min (2 * π) (2 * π ^ 2 * σ ^ 2) := lt_min (by positivity) (by positivity)
  by_cases hk : k = 0
  · subst hk; rw [lamInvSym_zero, norm_zero, mul_zero]; positivity
  · exact (paraWeight_le_norm_lamSym hσ hk).2

private theorem paraWeight_mul_norm_sq_muSym_le {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (i : Fin d)
    (k : Fin (d + 1) → ℤ) :
    paraWeight k * ‖muSym σ i k‖ ^ 2 ≤ 6 * (min (2 * π) (2 * π ^ 2 * σ ^ 2))⁻¹ / σ ^ 2 := by
  set c := min (2 * π) (2 * π ^ 2 * σ ^ 2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  by_cases hk : k = 0
  · subst hk; rw [muSym_apply, lamInvSym_zero, mul_zero, norm_zero, sq, mul_zero, mul_zero]
    positivity
  · obtain ⟨hlow, hpw⟩ := paraWeight_le_norm_lamSym hσ hk
    have hlamPos : 0 < ‖lamSym σ k‖ := hc.trans_le hlow
    have hre : |(lamSym σ k).re| = 2 * π ^ 2 * σ ^ 2 * ∑ j : Fin d, (k j.succ : ℝ) ^ 2 := by
      rw [lamSym_apply, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
        show -2 * π ^ 2 * σ ^ 2 * ∑ j : Fin d, (k j.succ : ℝ) ^ 2 =
          -(2 * π ^ 2 * σ ^ 2 * ∑ j : Fin d, (k j.succ : ℝ) ^ 2) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
    have hnum : ‖(2 * π * I * (k i.succ : ℂ))‖ ^ 2 ≤ (2 / σ ^ 2) * ‖lamSym σ k‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, norm_I, mul_one, Complex.norm_intCast, mul_pow, sq_abs]
      have hsq : (k i.succ : ℝ) ^ 2 ≤ ∑ j : Fin d, (k j.succ : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin d ↦ (k j.succ : ℝ) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      calc (2 * π) ^ 2 * (k i.succ : ℝ) ^ 2 ≤ (2 / σ ^ 2) * |(lamSym σ k).re| := by
            rw [hre]; field_simp; nlinarith [sq_nonneg π]
        _ ≤ (2 / σ ^ 2) * ‖lamSym σ k‖ := by gcongr; exact Complex.abs_re_le_norm _
    rw [muSym_apply, norm_mul, lamInvSym_of_ne_zero σ hk, norm_inv, mul_pow, inv_pow]
    rw [lamInvSym_of_ne_zero σ hk, norm_inv] at hpw
    calc paraWeight k * (‖2 * π * I * (k i.succ : ℂ)‖ ^ 2 * (‖lamSym σ k‖ ^ 2)⁻¹)
        = (paraWeight k * ‖lamSym σ k‖⁻¹) *
            (‖2 * π * I * (k i.succ : ℂ)‖ ^ 2 * ‖lamSym σ k‖⁻¹) := by ring
      _ ≤ (3 * c⁻¹) * ((2 / σ ^ 2) * ‖lamSym σ k‖ * ‖lamSym σ k‖⁻¹) :=
          mul_le_mul hpw (mul_le_mul_of_nonneg_right hnum (by positivity))
            (by positivity) (by positivity)
      _ = 6 * c⁻¹ / σ ^ 2 := by have := hlamPos.ne'; field_simp; norm_num

/-- Submultiplicative Peetre inequality for `paraWeight`. -/
theorem paraWeight_add_le {d : ℕ} (a b : Fin (d + 1) → ℤ) :
    paraWeight (a + b) ≤ 2 * paraWeight a * paraWeight b := by
  have h0 : |(a 0 + b 0 : ℝ)| ≤ |(a 0 : ℝ)| + |(b 0 : ℝ)| := abs_add_le _ _
  let Sa := ∑ i : Fin d, (a i.succ : ℝ) ^ 2
  let Sb := ∑ i : Fin d, (b i.succ : ℝ) ^ 2
  have hs : ∑ i : Fin d, ((a + b) i.succ : ℝ) ^ 2 ≤ 2 * Sa + 2 * Sb := by
    simp only [Sa, Sb, Pi.add_apply, Int.cast_add]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun (i : Fin d) _ ↦ by
      nlinarith [sq_nonneg ((a i.succ : ℝ) - b i.succ)]
  have ha1 : 0 ≤ Sa := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb1 : 0 ≤ Sb := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [paraWeight_apply, paraWeight_apply, paraWeight_apply]
  simp only [Pi.add_apply, Int.cast_add] at h0 hs ⊢
  dsimp only [Sa, Sb] at hs ha1 hb1
  nlinarith [abs_nonneg (a 0 : ℝ), abs_nonneg (b 0 : ℝ)]

/-- Upper bound `paraWeight k ≤ (d + 1) * (1 + ‖k‖)^2`. -/
theorem paraWeight_le_mul_one_add_norm_sq {d : ℕ} (k : Fin (d + 1) → ℤ) :
    paraWeight k ≤ (d + 1 : ℝ) * (1 + ‖k‖) ^ 2 := by
  have h0 : |(k 0 : ℝ)| ≤ ‖k‖ := by simpa [Int.norm_eq_abs] using norm_le_pi_norm k 0
  have hs : ∑ i : Fin d, (k i.succ : ℝ) ^ 2 ≤ d * ‖k‖ ^ 2 := calc
    ∑ i : Fin d, (k i.succ : ℝ) ^ 2 ≤ ∑ _i : Fin d, ‖k‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
      have := norm_le_pi_norm k i.succ; rw [Int.norm_eq_abs] at this
      exact sq_le_sq.2 (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using this)
    _ = d * ‖k‖ ^ 2 := by simp
  rw [paraWeight_apply]; nlinarith [norm_nonneg k]

/-- Lower bound `‖k‖ ≤ paraWeight k`. -/
theorem norm_le_paraWeight {d : ℕ} (k : Fin (d + 1) → ℤ) : ‖k‖ ≤ paraWeight k := by
  rw [pi_norm_le_iff_of_nonneg (by linarith [one_le_paraWeight k])]
  intro a; rw [Int.norm_eq_abs]
  refine Fin.cases ?_ (fun j ↦ ?_) a
  · rw [paraWeight_apply]
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin d)))
      fun l _ ↦ sq_nonneg (k l.succ : ℝ)]
  · have hsq : |(k j.succ : ℝ)| ≤ (k j.succ : ℝ) ^ 2 := by
      by_cases h0 : k j.succ = 0
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ |(k j.succ : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        nlinarith [sq_abs (k j.succ : ℝ)]
    have hle : (k j.succ : ℝ) ^ 2 ≤ paraWeight k := by
      rw [paraWeight_apply]; linarith [abs_nonneg (k 0 : ℝ),
        Finset.single_le_sum (f := fun l : Fin d ↦ (k l.succ : ℝ) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)]
    exact hsq.trans hle

private theorem tendsto_muSym_cofinite {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (i : Fin d) :
    Tendsto (fun k : Fin (d + 1) → ℤ ↦ ‖muSym σ i k‖) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε; rw [eventually_cofinite]
  set M := 6 * (min (2 * π) (2 * π ^ 2 * σ ^ 2))⁻¹ / σ ^ 2
  set N : ℤ := ⌈M / ε ^ 2⌉ + 1
  refine (Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.Icc (-N) N).finite_toSet.subset ?_
  intro k hk
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_norm, not_lt] at hk
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  have hle : paraWeight k ≤ M / ε ^ 2 := (le_div_iff₀ (sq_pos_of_pos hε)).2 <|
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hk 2)
      (by linarith [one_le_paraWeight k])).trans (paraWeight_mul_norm_sq_muSym_le hσ i k)
  intro a
  have ha_le : |(k a : ℝ)| ≤ ‖k‖ := by simpa [Int.norm_eq_abs] using norm_le_pi_norm k a
  have habs : |(k a : ℝ)| ≤ M / ε ^ 2 := (ha_le.trans (norm_le_paraWeight k)).trans hle
  have hlt : |(k a : ℝ)| < (N : ℝ) := calc
    |(k a : ℝ)| ≤ M / ε ^ 2 := habs
    _ < (⌈M / ε ^ 2⌉ : ℝ) + 1 := lt_of_le_of_lt (Int.le_ceil _) (by linarith)
    _ = (N : ℝ) := by simp [N]
  rw [abs_lt] at hlt; exact ⟨by exact_mod_cast hlt.1.le, by exact_mod_cast hlt.2.le⟩

end ParabolicSymbols

section CompactAdvectionOperators

/-- Pseudoinverse $\mathcal{L}_0^{-1}$ as a bounded $L^2$ Fourier multiplier. -/
def cellL0Inv {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) : L2ST d →L[ℂ] L2ST d :=
  UnitAddTorus.scalarMultiplierCLM (lamInvSym σ) ⟨(min (2 * π) (2 * π ^ 2 * σ ^ 2))⁻¹, fun k ↦ by
    have hc : 0 < min (2 * π) (2 * π ^ 2 * σ ^ 2) := lt_min (by positivity) (by positivity)
    by_cases hk : k = 0
    · subst hk; rw [lamInvSym_zero, norm_zero]; positivity
    · rw [lamInvSym_of_ne_zero σ hk, norm_inv]
      exact (inv_le_inv₀ (hc.trans_le (paraWeight_le_norm_lamSym hσ hk).1) hc).2
        (paraWeight_le_norm_lamSym hσ hk).1⟩

/-- Fourier coefficients of `cellL0Inv hσ w`. -/
theorem mFourierCoeff_cellL0Inv {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (w : L2ST d)
    (k : Fin (d + 1) → ℤ) :
    UnitAddTorus.mFourierCoeff (cellL0Inv hσ w) k =
      lamInvSym σ k * UnitAddTorus.mFourierCoeff w k := by
  rw [cellL0Inv, UnitAddTorus.mFourierCoeff_scalarMultiplierCLM]

/-- Compact operator $\partial_{x_i} \mathcal{L}_0^{-1}$ on `L2ST d`. -/
def cellDSpaceL0Inv {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (i : Fin d) : L2ST d →L[ℂ] L2ST d :=
  UnitAddTorus.scalarMultiplierCLM (muSym σ i)
    ⟨Real.sqrt (max (6 * (min (2 * π) (2 * π ^ 2 * σ ^ 2))⁻¹ / σ ^ 2) 0), fun k ↦
      Real.le_sqrt_of_sq_le <| (le_mul_of_one_le_left (sq_nonneg _)
        (one_le_paraWeight k)).trans
          ((paraWeight_mul_norm_sq_muSym_le hσ i k).trans (le_max_left _ _))⟩

/-- Fourier coefficients of `cellDSpaceL0Inv hσ i w`. -/
theorem mFourierCoeff_cellDSpaceL0Inv {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (i : Fin d) (w : L2ST d)
    (k : Fin (d + 1) → ℤ) :
    UnitAddTorus.mFourierCoeff (cellDSpaceL0Inv hσ i w) k =
      (2 * π * I * (k i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (cellL0Inv hσ w) k := by
  rw [cellDSpaceL0Inv, UnitAddTorus.mFourierCoeff_scalarMultiplierCLM, muSym_apply,
    mFourierCoeff_cellL0Inv, mul_assoc]

/-- Velocity component `v.val i` lifted to `C(UnitAddTorus (Fin (d + 1)), ℂ)`. -/
def velContinuous {d : ℕ} (v : GeneralVelocityField d) (i : Fin d) :
    C(UnitAddTorus (Fin (d + 1)), ℂ) :=
  ⟨liftToTorus (v.val i),
    TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
      (liftToTorus_mem_smoothFunctions (v.smooth i))⟩

/-- Pointwise evaluation of `velContinuous`. -/
@[simp] theorem velContinuous_apply {d : ℕ} (v : GeneralVelocityField d) (i : Fin d)
    (z : UnitAddTorus (Fin (d + 1))) :
    velContinuous v i z = liftToTorus (v.val i) z := by rfl

/-- Compact advection perturbation $(\mathbf{v} \cdot \nabla_{\mathbf{x}}) \mathcal{L}_0^{-1}$. -/
def cellAdvL0Inv {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ} (hσ : σ ≠ 0) :
    L2ST d →L[ℂ] L2ST d :=
  ∑ i : Fin d, (mulContCLM (velContinuous v i)).comp (cellDSpaceL0Inv hσ i)

/-- Pointwise application of `cellAdvL0Inv`. -/
theorem cellAdvL0Inv_apply {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ} (hσ : σ ≠ 0)
    (w : L2ST d) :
    cellAdvL0Inv v hσ w =
      ∑ i : Fin d, mulContCLM (velContinuous v i) (cellDSpaceL0Inv hσ i w) := by
  rw [show cellAdvL0Inv v hσ = ∑ i : Fin d, (mulContCLM (velContinuous v i)).comp
    (cellDSpaceL0Inv hσ i) from rfl, FunLike.coe_sum, Finset.sum_apply]
  rfl

/-- Compactness of `cellAdvL0Inv v hσ` on `L2ST d`. -/
theorem isCompactOperator_cellAdvL0Inv {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ} (hσ : σ ≠ 0) :
    IsCompactOperator (cellAdvL0Inv v hσ) := by
  have hsum : IsCompactOperator
      (∑ i : Fin d, (mulContCLM (velContinuous v i)).comp (cellDSpaceL0Inv hσ i) :
        L2ST d →L[ℂ] L2ST d) := by
    refine Finset.sum_induction (fun i : Fin d ↦
        (mulContCLM (velContinuous v i)).comp (cellDSpaceL0Inv hσ i))
      (fun T : L2ST d →L[ℂ] L2ST d ↦ IsCompactOperator (T : L2ST d → L2ST d))
      (fun _ _ ha hb ↦ ha.add hb) isCompactOperator_zero fun i _ ↦ ?_
    rw [ContinuousLinearMap.coe_comp]
    exact (isCompactOperator_scalarMultiplierCLM (muSym σ i) _
      (tendsto_muSym_cofinite hσ i)).clm_comp _
  exact hsum

/-- Fourier coefficients of `cellAdvL0Inv v hσ w`. -/
theorem mFourierCoeff_cellAdvL0Inv {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ}
    (hσ : σ ≠ 0) (w : L2ST d) (k : Fin (d + 1) → ℤ) :
    UnitAddTorus.mFourierCoeff (cellAdvL0Inv v hσ w) k = ∑ i : Fin d, ∑' r,
      UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
        ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (cellL0Inv hσ w) r) := by
  rw [cellAdvL0Inv_apply, ← mFourierReprVol_apply_aux, map_sum, lp.coeFn_sum, Finset.sum_apply]
  simp_rw [mFourierReprVol_apply_aux]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mFourierCoeff_mulContCLM _ (liftToTorus_mem_smoothFunctions (v.smooth i))]
  refine tsum_congr fun r ↦ ?_
  have hcoe : (velContinuous v i : UnitAddTorus (Fin (d + 1)) → ℂ) = liftToTorus (v.val i) := rfl
  rw [hcoe, mFourierCoeff_cellDSpaceL0Inv]

/-- For divergence-free $\mathbf{v}$, `cellAdvL0Inv v hσ w` has total mean zero. -/
theorem meanCLM_cellAdvL0Inv {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ} (hσ : σ ≠ 0)
    (w : L2ST d) : meanCLM d (cellAdvL0Inv v hσ w) = 0 := by
  rw [meanCLM_apply, mFourierCoeff_cellAdvL0Inv]
  have hsum (i : Fin d) : Summable fun r : Fin (d + 1) → ℤ ↦
      UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (0 - r) *
        ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (cellL0Inv hσ w) r) := by
    have hbase : Summable fun m : Fin (d + 1) → ℤ ↦
        ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) m‖ := by
      simpa using TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow
        (liftToTorus_mem_smoothFunctions (v.smooth i)) zero_le_one 0
    have hv : Summable fun r : Fin (d + 1) → ℤ ↦
        ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (0 - r)‖ :=
      (Equiv.subLeft (0 : Fin (d + 1) → ℤ)).summable_iff.2 hbase
    refine Summable.of_norm_bounded (hv.mul_right ‖cellDSpaceL0Inv hσ i w‖) fun r ↦ ?_
    rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hle := norm_mFourierCoeff_L2_le (cellDSpaceL0Inv hσ i w) r
    rwa [mFourierCoeff_cellDSpaceL0Inv] at hle
  rw [← Summable.tsum_finsetSum fun i _ ↦ hsum i]
  have hterm0 (r : Fin (d + 1) → ℤ) :
      (∑ i : Fin d, UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (0 - r) *
        ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (cellL0Inv hσ w) r)) = 0 := by
    have hdiv0 : (∑ i : Fin d,
        UnitAddTorus.lineDeriv (liftToTorus (v.val i)) (Pi.single i.succ 1)) = 0 := by
      ext z; obtain ⟨p, rfl⟩ := (spaceTimeEquiv d).surjective z
      simp only [Finset.sum_apply, Pi.zero_apply, lineDeriv_liftToTorus_succ _ (v.smooth _)]
      norm_cast; exact v.divZero p
    have hdivr : ∑ i : Fin d, UnitAddTorus.mFourierCoeff
        (UnitAddTorus.lineDeriv (liftToTorus (v.val i)) (Pi.single i.succ 1)) (-r) = 0 := by
      let F : TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1)) := ∑ i : Fin d,
        ⟨UnitAddTorus.lineDeriv (liftToTorus (v.val i)) (Pi.single i.succ 1),
          UnitAddTorus.lineDeriv_mem_smoothFunctions (liftToTorus_mem_smoothFunctions (v.smooth i))
            _⟩
      have hF0 : (F : UnitAddTorus (Fin (d + 1)) → ℂ) = 0 := by
        simpa [F, Submodule.coe_sum] using hdiv0
      simpa [F, map_sum, map_zero] using congrArg (TauCeti.UnitAddTorus.mFourierCoeffₗ (-r))
        (Subtype.ext hF0 : F = 0)
    simp_rw [mFourierCoeff_lineDeriv_single (liftToTorus_mem_smoothFunctions (v.smooth _)) _ (-r),
      Pi.neg_apply, Int.cast_neg] at hdivr
    have hfact : (∑ i : Fin d, UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (0 - r) *
        ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (cellL0Inv hσ w) r)) =
        -(∑ i : Fin d, (2 * π * I * (-↑(r i.succ))) *
          UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (-r)) *
          UnitAddTorus.mFourierCoeff (cellL0Inv hσ w) r := by
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [zero_sub]; ring
    rw [hfact, hdivr, neg_zero, zero_mul]
  simp only [hterm0, tsum_zero]

end CompactAdvectionOperators

end Papers.arxiv_2106_00953
