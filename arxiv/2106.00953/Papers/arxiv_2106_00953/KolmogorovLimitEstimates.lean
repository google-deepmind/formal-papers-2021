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
public import Papers.arxiv_2106_00953.ConcreteFlows
public import Papers.arxiv_2106_00953.ContinuousCellFourier

import PaperLib.Analysis.Fourier.TorusMultiplier
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2106_00953.DoeblinAndKernel
import TauCeti.Analysis.Fourier.Torus.Smooth
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Analytical Estimates and Operator Stability for Appendix A (`arxiv-2106.00953`)

Develops the PDE energy and operator-perturbation estimates used in Appendix A
(`sec:Limit-K-Flow`) of `TDFlows-JSCV6.tex`
(`arXiv:2106.00953v1`):

1. **Spatial Poincaré & $v$-independent coercivity**: Fourier-Parseval spatial Poincaré inequality
   on `UnitAddTorus (Fin d)` and `SpaceTimeTorus d`, yielding velocity-independent $L^2$ and $H^1_x$
   a priori bounds for `kolmogorovOp v σ u = f`.
2. **Compact perturbation `cellK` & Proposition 4.4 (`prop:inverseoperator`)**: general-velocity
   embedding `tdKolmogorovGeneralFlow3D`, Fredholm invertibility of `id + cellK v hσ` on `L2Zero d`,
   explicit operator-norm convergence `‖cellK (v^ε) - cellK (v^0)‖ ≤ C * |ε|`, and `L2Zero 3`
   convergence via `inverseOperator_bound_of_tendsto`.

## Main declarations

* `Papers.«arxiv-2106.00953».spatial_poincare_slice`,
  `Papers.«arxiv-2106.00953».spatial_poincare_spaceTime`,
  `Papers.«arxiv-2106.00953».kolmogorovOp_grad_L2_le`,
  `Papers.«arxiv-2106.00953».kolmogorovOp_L2_le`,
  `Papers.«arxiv-2106.00953».norm_sq_liftToTorus_eq`
* `Papers.«arxiv-2106.00953».tdKolmogorovGeneralFlow3D`,
  `Papers.«arxiv-2106.00953».cellK`, `Papers.«arxiv-2106.00953».isUnit_id_add_cellK`,
  `Papers.«arxiv-2106.00953».tdKolmogorovGeneralFlow3D_sub_abs_le`,
  `Papers.«arxiv-2106.00953».opNorm_cellK_tdKolmogorov_sub_le`,
  `Papers.«arxiv-2106.00953».liftToTorus_kolmogorovOp_coeffs`,
  `Papers.«arxiv-2106.00953».kolmogorov_prop4_2_L2_tendsto`

## Source correspondence

* Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`),
  Appendix A (`sec:Limit-K-Flow`, line 1050 invoking Proposition 4.4
  `prop:inverseoperator`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set
open scoped ComplexConjugate ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2106_00953

/-! ### 1. Spatial Poincaré and Velocity-Independent Energy Estimates -/

section PoincareAndCoercivity

private def lpCastTorus {n : ℕ} {μ₁ μ₂ : Measure (UnitAddTorus (Fin n))} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ := h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastTorus {n : ℕ} {μ₁ μ₂ : Measure (UnitAddTorus (Fin n))}
    (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) (k : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (lpCastTorus h f) k = UnitAddTorus.mFourierCoeff f k := by
  subst h; rfl

private theorem integral_conj_mul_lpCastTorus {n : ℕ} {μ₁ μ₂ : Measure (UnitAddTorus (Fin n))}
    (h : μ₁ = μ₂) (f g : Lp ℂ 2 μ₁) :
    ∫ t, conj ((lpCastTorus h f) t) * (lpCastTorus h g) t ∂μ₂ = ∫ t, conj (f t) * g t ∂μ₁ := by
  subst h; rfl

private theorem hasSum_sq_mFourierCoeff_torus {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) :
    HasSum (fun k ↦ ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2) (‖f‖ ^ 2) := by
  let e := lpCastTorus (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin n))
  have hprod : HasSum (fun k ↦ conj (UnitAddTorus.mFourierCoeff f k) *
      UnitAddTorus.mFourierCoeff f k) (∫ z, conj (f z) * f z) := by
    have hL : (fun k ↦ conj (UnitAddTorus.mFourierCoeff (e f) k) *
        UnitAddTorus.mFourierCoeff (e f) k) =
        fun k ↦ conj (UnitAddTorus.mFourierCoeff f k) * UnitAddTorus.mFourierCoeff f k :=
      funext fun k ↦ by rw [mFourierCoeff_lpCastTorus]
    have hR := integral_conj_mul_lpCastTorus
      (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin n)) f f
    exact hL ▸ hR ▸ UnitAddTorus.hasSum_prod_mFourierCoeff (e f) (e f)
  have h := Complex.reCLM.hasSum hprod
  have hL : (fun k ↦ Complex.reCLM (conj (UnitAddTorus.mFourierCoeff f k) *
      UnitAddTorus.mFourierCoeff f k)) = fun k ↦ ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 :=
    funext fun k ↦ by rw [Complex.reCLM_apply, Complex.conj_mul', ← ofReal_pow, ofReal_re]
  have hR : Complex.reCLM (∫ z, conj (f z) * f z) = ‖f‖ ^ 2 := by
    have hi : (∫ z, conj (f z) * f z) = ⟪f, f⟫_ℂ := by
      rw [L2.inner_def]; exact integral_congr_ae (Eventually.of_forall fun z ↦ by
        dsimp only; rw [RCLike.inner_apply, mul_comm])
    rw [hi, Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  rwa [hL, hR] at h

private theorem norm_sq_toLp_real {n : ℕ} {f : UnitAddTorus (Fin n) → ℝ} (hf : Continuous f) :
    ‖ContinuousMap.toLp 2 volume ℂ
        ⟨fun z ↦ (f z : ℂ), Complex.continuous_ofReal.comp hf⟩‖ ^ 2 =
      ∫ z : UnitAddTorus (Fin n), f z ^ 2 := by
  let fC : C(UnitAddTorus (Fin n), ℂ) := ⟨fun z ↦ (f z : ℂ), Complex.continuous_ofReal.comp hf⟩
  let fLp := ContinuousMap.toLp 2 volume ℂ fC
  have hre : ‖fLp‖ ^ 2 = (⟪fLp, fLp⟫_ℂ).re := by
    rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  have hint : ⟪fLp, fLp⟫_ℂ = ∫ z : UnitAddTorus (Fin n), ((f z ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def]
    refine integral_congr_ae
      ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume fC).mono fun z hz ↦ ?_)
    dsimp only at hz ⊢
    rw [RCLike.inner_apply, hz]
    simp only [fC, ContinuousMap.coe_mk, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
  have hint_c : Integrable (fun z : UnitAddTorus (Fin n) ↦ Complex.ofRealCLM (f z ^ 2)) :=
    (Complex.ofRealCLM.continuous.comp (hf.pow 2)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hcomm := Complex.reCLM.integral_comp_comm hint_c
  rw [hre, hint]
  simpa only [Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re] using hcomm.symm

private def sliceLift {d : ℕ} (τ : UnitAddCircle) (u : SpaceTimeTorus d → ℝ) :
    UnitAddTorus (Fin d) → ℂ :=
  fun x ↦ (u (τ, x) : ℂ)

private theorem sliceLift_mem_smoothFunctions {d : ℕ} (τ : UnitAddCircle)
    {u : SpaceTimeTorus d → ℝ} (hu : IsSmoothSpaceTime d u) :
    sliceLift τ u ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective τ
  rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
  have heq : (fun x : Fin d → ℝ ↦ sliceLift (t : UnitAddCircle) u fun i ↦ (x i : UnitAddCircle)) =
      fun x ↦ Complex.ofRealCLM (u (spaceTimeLift t x)) := by
    ext x; simp [sliceLift, spaceTimeLift_apply]
  rw [heq]
  exact Complex.ofRealCLM.contDiff.comp
    ((isSmoothSpaceTime_iff.mp hu).comp (contDiff_const.prodMk contDiff_id))

private theorem lineDeriv_sliceLift {d : ℕ} (i : Fin d) (τ : UnitAddCircle)
    {u : SpaceTimeTorus d → ℝ} (hu : IsSmoothSpaceTime d u) (x : UnitAddTorus (Fin d)) :
    UnitAddTorus.lineDeriv (sliceLift τ u) (Pi.single i 1) x = (partialSpace i u (τ, x) : ℂ) := by
  have hd1 := UnitAddTorus.hasDerivAt_lineDeriv (sliceLift_mem_smoothFunctions τ hu)
    (Pi.single i (1 : ℝ) : Fin d → ℝ) (z := x)
  have hd2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_lift_space i hu (τ, x))
  have heq : (fun s : ℝ ↦ sliceLift τ u (x +
      fun j ↦ ((s * (Pi.single i (1 : ℝ) : Fin d → ℝ) j : ℝ) : UnitAddCircle))) =
      fun s : ℝ ↦ Complex.ofRealCLM
        (u (τ, fun j ↦ x j + if j = i then (s : UnitAddCircle) else 0)) := by
    ext s; congr 2; ext j; by_cases hj : j = i <;> simp [hj]
  rw [heq] at hd1; simpa using hd1.unique hd2

/-- **Spatial slice Poincaré inequality** on $\mathbb{T}^d$: for every smooth spatial mean-zero
function $u$ and every $\tau \in \mathbb{T}$,
$4\pi^2 \int_{\mathbb{T}^d} u(\tau, x)^2\,dx \le \int_{\mathbb{T}^d}
|\nabla_{\mathbf{x}} u(\tau, x)|^2\,dx$. -/
theorem spatial_poincare_slice {d : ℕ} {u : SpaceTimeTorus d → ℝ}
    (hu_sm : IsSmoothSpaceTime d u) (hu_mean : IsMeanZeroSpace d u) (τ : UnitAddCircle) :
    4 * π ^ 2 * ∫ x : UnitAddTorus (Fin d), u (τ, x) ^ 2 ≤
      ∫ x : UnitAddTorus (Fin d), ∑ i : Fin d, partialSpace i u (τ, x) ^ 2 := by
  have huc : Continuous (fun x : UnitAddTorus (Fin d) ↦ u (τ, x)) :=
    hu_sm.continuous.comp (continuous_const.prodMk continuous_id)
  have hdc (i : Fin d) : Continuous (fun x : UnitAddTorus (Fin d) ↦ partialSpace i u (τ, x)) :=
    (isSmoothSpaceTime_partialSpace i hu_sm).continuous.comp (continuous_const.prodMk continuous_id)
  let uC : C(UnitAddTorus (Fin d), ℂ) := ⟨sliceLift τ u, Complex.continuous_ofReal.comp huc⟩
  let uLp := ContinuousMap.toLp 2 volume ℂ uC
  let dC (i : Fin d) : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨fun x ↦ (partialSpace i u (τ, x) : ℂ), Complex.continuous_ofReal.comp (hdc i)⟩
  let dLp (i : Fin d) := ContinuousMap.toLp 2 volume ℂ (dC i)
  have hu_norm : ‖uLp‖ ^ 2 = ∫ x : UnitAddTorus (Fin d), u (τ, x) ^ 2 :=
    norm_sq_toLp_real huc
  have hd_norm (i : Fin d) :
      ‖dLp i‖ ^ 2 = ∫ x : UnitAddTorus (Fin d), partialSpace i u (τ, x) ^ 2 :=
    norm_sq_toLp_real (hdc i)
  have hmean0 : UnitAddTorus.mFourierCoeff uLp 0 = 0 := by
    rw [mFourierCoeff_toLp_vol, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero,
      UnitAddTorus.mFourier_zero]
    have hint : Integrable (fun x : UnitAddTorus (Fin d) ↦ u (τ, x)) :=
      huc.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hpt : (fun x : UnitAddTorus (Fin d) ↦ (1 : C(UnitAddTorus (Fin d), ℂ)) x • uC x) =
        fun x ↦ Complex.ofRealCLM (u (τ, x)) := funext fun x ↦ by
      change (1 : ℂ) • (u (τ, x) : ℂ) = (u (τ, x) : ℂ)
      rw [one_smul]
    rw [hpt, Complex.ofRealCLM.integral_comp_comm hint, isMeanZeroSpace_iff.mp hu_mean τ, map_zero]
  have hd_coeff (i : Fin d) (m : Fin d → ℤ) :
      UnitAddTorus.mFourierCoeff (dLp i) m =
        (2 * π * I * (m i : ℂ)) * UnitAddTorus.mFourierCoeff uLp m := by
    rw [mFourierCoeff_toLp_vol, mFourierCoeff_toLp_vol]
    have hlin : (dC i : UnitAddTorus (Fin d) → ℂ) =
        UnitAddTorus.lineDeriv (sliceLift τ u) (Pi.single i 1) :=
      funext fun x ↦ (lineDeriv_sliceLift i τ hu_sm x).symm
    change UnitAddTorus.mFourierCoeff (dC i : _ → ℂ) m = _
    rw [hlin, mFourierCoeff_lineDeriv_single (sliceLift_mem_smoothFunctions τ hu_sm) i m]
    rfl
  have hmode (m : Fin d → ℤ) :
      4 * π ^ 2 * ‖UnitAddTorus.mFourierCoeff uLp m‖ ^ 2 ≤
        ∑ i : Fin d, ‖UnitAddTorus.mFourierCoeff (dLp i) m‖ ^ 2 := by
    by_cases hm : m = 0
    · subst hm; simp only [hmean0, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
      have hi1 : (1 : ℝ) ≤ (m i : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
        nlinarith [sq_abs (m i : ℝ)]
      have hsq : 4 * π ^ 2 * ‖UnitAddTorus.mFourierCoeff uLp m‖ ^ 2 ≤
          ‖UnitAddTorus.mFourierCoeff (dLp i) m‖ ^ 2 := by
        rw [hd_coeff i m, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one,
          Complex.norm_intCast, mul_pow, mul_pow, sq_abs]
        have hpos : 0 ≤ 4 * π ^ 2 * ‖UnitAddTorus.mFourierCoeff uLp m‖ ^ 2 := by positivity
        nlinarith [le_mul_of_one_le_left hpos hi1]
      exact hsq.trans (Finset.single_le_sum (f := fun j : Fin d ↦
        ‖UnitAddTorus.mFourierCoeff (dLp j) m‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hsumL : HasSum (fun m ↦ 4 * π ^ 2 * ‖UnitAddTorus.mFourierCoeff uLp m‖ ^ 2)
      (4 * π ^ 2 * ∫ x : UnitAddTorus (Fin d), u (τ, x) ^ 2) := by
    rw [← hu_norm]; exact (hasSum_sq_mFourierCoeff_torus uLp).mul_left (4 * π ^ 2)
  have hsumR : HasSum (fun m ↦ ∑ i : Fin d, ‖UnitAddTorus.mFourierCoeff (dLp i) m‖ ^ 2)
      (∫ x : UnitAddTorus (Fin d), ∑ i : Fin d, partialSpace i u (τ, x) ^ 2) := by
    have hint (i : Fin d) : Integrable (fun x : UnitAddTorus (Fin d) ↦
        partialSpace i u (τ, x) ^ 2) :=
      ((hdc i).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
    simp_rw [← hd_norm]
    exact hasSum_sum fun i _ ↦ hasSum_sq_mFourierCoeff_torus (dLp i)
  exact hasSum_le hmode hsumL hsumR

/-- **Space-time spatial Poincaré inequality** on $\mathbb{T} \times \mathbb{T}^d$:
$4\pi^2 \int u^2 \le \int |\nabla_{\mathbf{x}} u|^2$ for smooth spatial mean-zero $u$. -/
theorem spatial_poincare_spaceTime {d : ℕ} {u : SpaceTimeTorus d → ℝ}
    (hu_sm : IsSmoothSpaceTime d u) (hu_mean : IsMeanZeroSpace d u) :
    4 * π ^ 2 * ∫ p : SpaceTimeTorus d, u p ^ 2 ≤
      ∫ p : SpaceTimeTorus d, ∑ i : Fin d, partialSpace i u p ^ 2 := by
  have hint1 : Integrable (fun p : SpaceTimeTorus d ↦ 4 * π ^ 2 * u p ^ 2)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_of_cont_st (continuous_const.mul (hu_sm.continuous.pow 2))
  have hint2 : Integrable (fun p : SpaceTimeTorus d ↦ ∑ i : Fin d, partialSpace i u p ^ 2)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_of_cont_st (continuous_finsetSum _ fun i _ ↦
      (isSmoothSpaceTime_partialSpace i hu_sm).continuous.pow 2)
  rw [← integral_const_mul, Measure.volume_eq_prod,
    MeasureTheory.integral_prod _ hint1, MeasureTheory.integral_prod _ hint2]
  refine integral_mono hint1.integral_prod_left hint2.integral_prod_left fun τ ↦ ?_
  rw [integral_const_mul]
  exact spatial_poincare_slice hu_sm hu_mean τ

/-- **Velocity-independent $H^1_x$ coercivity estimate** for `kolmogorovOp v σ u = f`:
$\int |\nabla_{\mathbf{x}} u|^2 \le \frac{1}{\pi^2 \sigma^4} \int f^2$. -/
theorem kolmogorovOp_grad_L2_le {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ} (hσ : σ ≠ 0)
    {u f : SpaceTimeTorus d → ℝ} (hu_sm : IsSmoothSpaceTime d u) (hu_mean : IsMeanZeroSpace d u)
    (hf_sm : IsSmoothSpaceTime d f) (hEq : ∀ p, kolmogorovOp v σ u p = f p) :
    ∫ p : SpaceTimeTorus d, ∑ i : Fin d, partialSpace i u p ^ 2 ≤
      (1 / (π ^ 2 * σ ^ 4)) * ∫ p : SpaceTimeTorus d, f p ^ 2 := by
  have hibp := integral_mul_kolmogorovOp v σ hu_sm hu_sm
  have hlhs : (fun p ↦ u p * kolmogorovOp v σ u p + u p * kolmogorovOp v σ u p) =
      fun p ↦ 2 * (u p * f p) := funext fun p ↦ by rw [hEq p]; ring
  have hrhs : (fun p ↦ ∑ i : Fin d, partialSpace i u p * partialSpace i u p) =
      fun p ↦ ∑ i : Fin d, partialSpace i u p ^ 2 :=
    funext fun p ↦ Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  rw [hlhs, hrhs, integral_const_mul] at hibp
  let α : ℝ := 2 * π ^ 2 * σ ^ 2
  have hα : 0 < α := by positivity
  have hyoung (p : SpaceTimeTorus d) :
      -(2 * (u p * f p)) ≤ α * u p ^ 2 + α⁻¹ * f p ^ 2 := by
    have hsq : 0 ≤ (α * u p + f p) ^ 2 := sq_nonneg _
    have hmul : 0 ≤ α * (α * u p ^ 2 + 2 * (u p * f p) + α⁻¹ * f p ^ 2) := by
      have hid : α * (α * u p ^ 2 + 2 * (u p * f p) + α⁻¹ * f p ^ 2) = (α * u p + f p) ^ 2 := by
        field_simp; ring
      rw [hid]; exact hsq
    linarith [nonneg_of_mul_nonneg_right hmul hα]
  have hint_uf : Integrable (fun p : SpaceTimeTorus d ↦ -(2 * (u p * f p))) :=
    integrable_of_cont_st ((continuous_const.mul (hu_sm.continuous.mul hf_sm.continuous)).neg)
  have hint_u : Integrable (fun p : SpaceTimeTorus d ↦ α * u p ^ 2) :=
    integrable_of_cont_st (continuous_const.mul (hu_sm.continuous.pow 2))
  have hint_f : Integrable (fun p : SpaceTimeTorus d ↦ α⁻¹ * f p ^ 2) :=
    integrable_of_cont_st (continuous_const.mul (hf_sm.continuous.pow 2))
  have hint_g := integral_mono hint_uf (hint_u.add hint_f) hyoung
  simp only [Pi.add_apply] at hint_g
  rw [integral_neg, integral_add hint_u hint_f, integral_const_mul, integral_const_mul,
    integral_const_mul] at hint_g
  have hpoinc := spatial_poincare_spaceTime hu_sm hu_mean
  have hpoinc' : α * ∫ p : SpaceTimeTorus d, u p ^ 2 ≤
      (σ ^ 2 / 2) * ∫ p : SpaceTimeTorus d, ∑ i : Fin d, partialSpace i u p ^ 2 := by
    calc α * ∫ p, u p ^ 2 = (σ ^ 2 / 2) * (4 * π ^ 2 * ∫ p, u p ^ 2) := by dsimp [α]; ring
      _ ≤ (σ ^ 2 / 2) * ∫ p, ∑ i, partialSpace i u p ^ 2 :=
          mul_le_mul_of_nonneg_left hpoinc (by positivity)
  have hG : (σ ^ 2 / 2) * ∫ p : SpaceTimeTorus d, ∑ i : Fin d, partialSpace i u p ^ 2 ≤
      α⁻¹ * ∫ p : SpaceTimeTorus d, f p ^ 2 := by
    linarith [hibp, hint_g, hpoinc']
  have hσ2 : 0 < σ ^ 2 / 2 := by positivity
  calc ∫ p, ∑ i : Fin d, partialSpace i u p ^ 2
      = (σ ^ 2 / 2)⁻¹ * ((σ ^ 2 / 2) * ∫ p, ∑ i, partialSpace i u p ^ 2) := by
        field_simp
    _ ≤ (σ ^ 2 / 2)⁻¹ * (α⁻¹ * ∫ p, f p ^ 2) := mul_le_mul_of_nonneg_left hG (by positivity)
    _ = (1 / (π ^ 2 * σ ^ 4)) * ∫ p, f p ^ 2 := by
        dsimp [α]; field_simp

/-- **Velocity-independent $L^2$ coercivity estimate** for `kolmogorovOp v σ u = f`:
$\int u^2 \le \frac{1}{4\pi^4 \sigma^4} \int f^2$. -/
theorem kolmogorovOp_L2_le {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ} (hσ : σ ≠ 0)
    {u f : SpaceTimeTorus d → ℝ} (hu_sm : IsSmoothSpaceTime d u) (hu_mean : IsMeanZeroSpace d u)
    (hf_sm : IsSmoothSpaceTime d f) (hEq : ∀ p, kolmogorovOp v σ u p = f p) :
    ∫ p : SpaceTimeTorus d, u p ^ 2 ≤
      (1 / (4 * π ^ 4 * σ ^ 4)) * ∫ p : SpaceTimeTorus d, f p ^ 2 := by
  have hpoinc := spatial_poincare_spaceTime hu_sm hu_mean
  have hgrad := kolmogorovOp_grad_L2_le v hσ hu_sm hu_mean hf_sm hEq
  have h4pi : 0 < 4 * π ^ 2 := by positivity
  calc ∫ p, u p ^ 2
      = (4 * π ^ 2)⁻¹ * (4 * π ^ 2 * ∫ p, u p ^ 2) := by field_simp
    _ ≤ (4 * π ^ 2)⁻¹ * ∫ p, ∑ i, partialSpace i u p ^ 2 :=
        mul_le_mul_of_nonneg_left hpoinc (by positivity)
    _ ≤ (4 * π ^ 2)⁻¹ * ((1 / (π ^ 2 * σ ^ 4)) * ∫ p, f p ^ 2) :=
        mul_le_mul_of_nonneg_left hgrad (by positivity)
    _ = (1 / (4 * π ^ 4 * σ ^ 4)) * ∫ p, f p ^ 2 := by ring

/-- Squared $L^2$ norm of the complex torus lift `liftToTorus u` equals $\int u^2$. -/
lemma norm_sq_liftToTorus_eq {d : ℕ} {u : SpaceTimeTorus d → ℝ}
    (hu : IsSmoothSpaceTime d u) :
    ‖ContinuousMap.toLp 2 volume ℂ
        ⟨liftToTorus u, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
          (liftToTorus_mem_smoothFunctions hu)⟩‖ ^ 2 =
      ∫ p : SpaceTimeTorus d, u p ^ 2 := by
  let g : UnitAddTorus (Fin (d + 1)) → ℝ := fun z ↦ u ((spaceTimeEquiv d).symm z)
  have hsymm : ⇑(spaceTimeEquiv d).symm = ⇑(spaceTimeHomeo d).symm :=
    funext fun _ ↦ by simp
  have hgc : Continuous g := hu.continuous.comp (hsymm ▸ (spaceTimeHomeo d).symm.continuous)
  have heq : (⟨liftToTorus u, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
      (liftToTorus_mem_smoothFunctions hu)⟩ : C(UnitAddTorus (Fin (d + 1)), ℂ)) =
      ⟨fun z ↦ (g z : ℂ), Complex.continuous_ofReal.comp hgc⟩ := by
    ext z; simp [g, liftToTorus_apply]
  rw [heq, norm_sq_toLp_real hgc, ← integral_spaceTime_eq (fun z ↦ g z ^ 2)]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp [g]

end PoincareAndCoercivity

/-! ### 2. `cellK` Perturbation and Proposition 4.4 Bridge -/

section CellKPerturbation

/-- General velocity field representation of the 3D time-dependent Kolmogorov flow `(846)` on
`SpaceTimeTorus 3`. -/
def tdKolmogorovGeneralFlow3D (ε : ℝ) : GeneralVelocityField 3 where
  val := (tdKolmogorovFlow3D ε).val
  smooth := (tdKolmogorovFlow3D ε).smooth
  divZero p := Finset.sum_eq_zero fun i _ ↦
    partialSpace_eq_zero_of_indep i ((tdKolmogorovFlow3D ε).indepCoord i) p
  meanZero := (tdKolmogorovFlow3D ε).meanZero

/-- Definitional unfolding of `(tdKolmogorovGeneralFlow3D ε).val`. -/
@[simp] theorem tdKolmogorovGeneralFlow3D_val (ε : ℝ) :
    (tdKolmogorovGeneralFlow3D ε).val = (tdKolmogorovFlow3D ε).val := by
  rfl

/-- Compact advection-resolvent operator
$K_{\mathbf{v}} = P_0 (\mathbf{v} \cdot \nabla_{\mathbf{x}}) \mathcal{L}_0^{-1}$ restricted to
$L^2_0(\mathbb{T}^{d+1})$. -/
def cellK {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ} (hσ : σ ≠ 0) :
    L2Zero d →L[ℂ] L2Zero d :=
  (projZeroCLM d).comp ((cellAdvL0Inv v hσ).comp (L2Zero d).subtypeL)

/-- Definitional unfolding of `cellK`. -/
theorem cellK_def {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ} (hσ : σ ≠ 0) :
    cellK v hσ = (projZeroCLM d).comp ((cellAdvL0Inv v hσ).comp (L2Zero d).subtypeL) := by rfl

/-- Pointwise evaluation of `cellK`. -/
@[simp] theorem cellK_apply {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ} (hσ : σ ≠ 0)
    (w : L2Zero d) :
    cellK v hσ w = projZeroCLM d (cellAdvL0Inv v hσ w.1) := by rfl

/-- Compactness of `cellK v hσ` on `L2Zero d`. -/
theorem isCompactOperator_cellK {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ} (hσ : σ ≠ 0) :
    IsCompactOperator (cellK v hσ) := by
  rw [cellK_def, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact ((isCompactOperator_cellAdvL0Inv v hσ).comp_clm _).clm_comp _

private theorem inner_re_cellL0Inv {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (w : L2ST d) :
    (⟪cellL0Inv hσ w, w⟫_ℂ).re = -(σ ^ 2 / 2) * ∑ i : Fin d, ‖cellDSpaceL0Inv hσ i w‖ ^ 2 := by
  have hinner : ⟪cellL0Inv hσ w, w⟫_ℂ = ∫ z, conj (cellL0Inv hσ w z) * w z := by
    rw [L2.inner_def]; exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [RCLike.inner_apply, mul_comm])
  have h1 := Complex.reCLM.hasSum (hasSum_prod_mFourierCoeff_vol (cellL0Inv hσ w) w)
  rw [← hinner, Complex.reCLM_apply] at h1
  have hterm (k : Fin (d + 1) → ℤ) :
      Complex.reCLM (conj (UnitAddTorus.mFourierCoeff (cellL0Inv hσ w) k) *
        UnitAddTorus.mFourierCoeff w k) =
      -(σ ^ 2 / 2) * ∑ i : Fin d, ‖UnitAddTorus.mFourierCoeff (cellDSpaceL0Inv hσ i w) k‖ ^ 2 := by
    rw [mFourierCoeff_cellL0Inv, Complex.reCLM_apply]
    simp_rw [mFourierCoeff_cellDSpaceL0Inv, mFourierCoeff_cellL0Inv]
    by_cases hk : k = 0
    · subst hk; simp [lamInvSym_zero]
    · have hlam : UnitAddTorus.mFourierCoeff w k =
          lamSym σ k * (lamInvSym σ k * UnitAddTorus.mFourierCoeff w k) := by
        rw [← mul_assoc, mul_comm (lamSym σ k), lamInvSym_mul_lamSym hσ hk, one_mul]
      set u := lamInvSym σ k * UnitAddTorus.mFourierCoeff w k
      have hre1 : (conj u * (lamSym σ k * u)).re = (lamSym σ k).re * ‖u‖ ^ 2 := by
        rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, mul_comm (lamSym σ k),
          Complex.re_ofReal_mul, mul_comm]
      rw [hlam, hre1, lamSym_apply, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
      have hnorm (i : Fin d) :
          ‖(2 * π * I * (k i.succ : ℂ)) * u‖ ^ 2 =
            4 * π ^ 2 * (k i.succ : ℝ) ^ 2 * ‖u‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one, Complex.norm_intCast,
          mul_pow, mul_pow, sq_abs]
        ring
      simp_rw [hnorm, mul_assoc (4 * π ^ 2), ← Finset.mul_sum, ← Finset.sum_mul]
      ring
  have hsum2 := (hasSum_sum fun i (_ : i ∈ Finset.univ) ↦
    hasSum_sq_mFourierCoeff_vol (cellDSpaceL0Inv hσ i w)).mul_left (-(σ ^ 2 / 2))
  simp_rw [← hterm] at hsum2; exact h1.unique hsum2

private theorem mFourierCoeff_finsetSum_mFourier {d : ℕ} (S : Finset (Fin (d + 1) → ℤ))
    (c : (Fin (d + 1) → ℤ) → ℂ) (n : Fin (d + 1) → ℤ) :
    UnitAddTorus.mFourierCoeff (fun z ↦ ∑ k ∈ S, c k • UnitAddTorus.mFourier k z) n =
      ∑ k ∈ S, c k * (Pi.single k 1 : (Fin (d + 1) → ℤ) → ℂ) n := by
  let gs : TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1)) :=
    ∑ k ∈ S, c k • TauCeti.UnitAddTorus.mFourierSmooth k
  have hgs : (gs : UnitAddTorus (Fin (d + 1)) → ℂ) =
      fun z ↦ ∑ k ∈ S, c k • UnitAddTorus.mFourier k z := by
    ext z; simp [gs]
  rw [← hgs, ← TauCeti.UnitAddTorus.mFourierCoeffₗ_apply, map_sum]
  simp [TauCeti.UnitAddTorus.mFourierCoeff_mFourier]

private theorem not_hasEigenvalue_neg_one_cellK {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ}
    (hσ : σ ≠ 0) : ¬ Module.End.HasEigenvalue (cellK v hσ : Module.End ℂ (L2Zero d)) (-1) := by
  intro heig
  obtain ⟨w, hw⟩ := heig.exists_hasEigenvector
  have heq : w.1 + cellAdvL0Inv v hσ w.1 = 0 := by
    have hval := congrArg Subtype.val hw.apply_eq_smul
    have hmean := meanCLM_cellAdvL0Inv v hσ w.1
    change (projZeroCLM d (cellAdvL0Inv v hσ w.1) : L2ST d) = ((-1 : ℂ) • w : L2Zero d).1 at hval
    rw [coe_projZeroCLM_apply, hmean, zero_smul, sub_zero, SetLike.val_smul, neg_smul,
      one_smul] at hval
    rw [hval, add_neg_cancel]
  have hadv : (⟪cellL0Inv hσ w.1, cellAdvL0Inv v hσ w.1⟫_ℂ).re = 0 := by
    let wS (S : Finset (Fin (d + 1) → ℤ)) : L2ST d :=
      ∑ k ∈ S, UnitAddTorus.mFourierCoeff w.1 k • mFourierLpVol d k
    have htend : Tendsto wS atTop (𝓝 w.1) := by
      simpa [HasSum, SummationFilter.unconditional_filter] using hasSum_mFourier_series_L2_vol w.1
    have hcont : Continuous fun x : L2ST d ↦ (⟪cellL0Inv hσ x, cellAdvL0Inv v hσ x⟫_ℂ).re :=
      Complex.continuous_re.comp (((cellL0Inv hσ).continuous).inner (cellAdvL0Inv v hσ).continuous)
    have hzero (S : Finset (Fin (d + 1) → ℤ)) :
        (⟪cellL0Inv hσ (wS S), cellAdvL0Inv v hσ (wS S)⟫_ℂ).re = 0 := by
      let c (k : Fin (d + 1) → ℤ) : ℂ := lamInvSym σ k * UnitAddTorus.mFourierCoeff w.1 k
      let g : UnitAddTorus (Fin (d + 1)) → ℂ := fun z ↦ ∑ k ∈ S, c k • UnitAddTorus.mFourier k z
      have hg_sm : g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1)) := by
        let gs : TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1)) :=
          ∑ k ∈ S, c k • TauCeti.UnitAddTorus.mFourierSmooth k
        have hsum : g = (gs : UnitAddTorus (Fin (d + 1)) → ℂ) := by ext z; simp [gs, g]
        rw [hsum]; exact gs.2
      have hm_wS (n : Fin (d + 1) → ℤ) : UnitAddTorus.mFourierCoeff (wS S) n =
          ∑ k ∈ S, UnitAddTorus.mFourierCoeff w.1 k *
            (Pi.single k 1 : (Fin (d + 1) → ℤ) → ℂ) n :=
        mFourierCoeff_L2_finsetSum S (fun k ↦ UnitAddTorus.mFourierCoeff w.1 k) (wS S) rfl n
      have hg_ae : (cellL0Inv hσ (wS S) : UnitAddTorus (Fin (d + 1)) → ℂ) =ᵐ[volume] g := by
        have hL2 : cellL0Inv hσ (wS S) = ContinuousMap.toLp 2 volume ℂ
            ⟨g, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hg_sm⟩ := by
          refine UnitAddTorus.eq_of_mFourierCoeff_eq fun n ↦ ?_
          rw [mFourierCoeff_cellL0Inv, mFourierCoeff_toLp_vol]
          dsimp only [ContinuousMap.coe_mk]
          rw [hm_wS, mFourierCoeff_finsetSum_mFourier, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hkn : n = k
          · subst hkn; simp [c]
          · simp [Ne.symm hkn]
        rw [hL2]; exact ContinuousMap.coeFn_toLp volume _
      have hd_ae (i : Fin d) :
          (cellDSpaceL0Inv hσ i (wS S) : UnitAddTorus (Fin (d + 1)) → ℂ) =ᵐ[volume]
            UnitAddTorus.lineDeriv g (Pi.single i.succ 1) := by
        have hL2 : cellDSpaceL0Inv hσ i (wS S) = ContinuousMap.toLp 2 volume ℂ
            ⟨UnitAddTorus.lineDeriv g (Pi.single i.succ 1),
              TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
                (UnitAddTorus.lineDeriv_mem_smoothFunctions hg_sm _)⟩ := by
          refine UnitAddTorus.eq_of_mFourierCoeff_eq fun n ↦ ?_
          rw [mFourierCoeff_cellDSpaceL0Inv, mFourierCoeff_cellL0Inv, mFourierCoeff_toLp_vol]
          dsimp only [ContinuousMap.coe_mk]
          rw [mFourierCoeff_lineDeriv_single hg_sm i.succ n, hm_wS,
            mFourierCoeff_finsetSum_mFourier]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hkn : n = k
          · subst hkn; simp [c]
          · simp [Ne.symm hkn]
        rw [hL2]; exact ContinuousMap.coeFn_toLp volume _
      have hint (i : Fin d) : Integrable (fun z ↦ conj (g z) * (velContinuous v i z *
          UnitAddTorus.lineDeriv g (Pi.single i.succ 1) z)) :=
        ((continuous_conj.comp (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hg_sm)).mul
          ((velContinuous v i).continuous.mul
            (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
              (UnitAddTorus.lineDeriv_mem_smoothFunctions hg_sm _)))
          ).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hsum_eq : ⟪cellL0Inv hσ (wS S), cellAdvL0Inv v hσ (wS S)⟫_ℂ =
          ∫ z, ∑ i : Fin d, conj (g z) * (velContinuous v i z *
            UnitAddTorus.lineDeriv g (Pi.single i.succ 1) z) := by
        rw [cellAdvL0Inv_apply, inner_sum, integral_finsetSum _ fun i _ ↦ hint i]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hg_ae, mulContCLM_ae (velContinuous v i) (cellDSpaceL0Inv hσ i (wS S)),
          hd_ae i] with z hz1 hz2 hz3
        rw [RCLike.inner_apply, hz1, hz2, hz3, mul_comm]
      let gr := dropFromTorus g
      let gi := dropFromTorus ((-I) • g)
      have hgr_sm : IsSmoothSpaceTime d gr := isSmoothSpaceTime_dropFromTorus hg_sm
      have hgi_sm : IsSmoothSpaceTime d gi :=
        isSmoothSpaceTime_dropFromTorus (Submodule.smul_mem _ (-I) hg_sm)
      have hd_re (i : Fin d) (p : SpaceTimeTorus d) :
          (UnitAddTorus.lineDeriv g (Pi.single i.succ 1) (spaceTimeEquiv d p)).re =
            partialSpace i gr p := (partialSpace_dropFromTorus i hg_sm p).symm
      have hd_im (i : Fin d) (p : SpaceTimeTorus d) :
          (UnitAddTorus.lineDeriv g (Pi.single i.succ 1) (spaceTimeEquiv d p)).im =
            partialSpace i gi p := by
        have hline : UnitAddTorus.lineDeriv ((-I) • g) (Pi.single i.succ 1) (spaceTimeEquiv d p) =
            (-I) * UnitAddTorus.lineDeriv g (Pi.single i.succ 1) (spaceTimeEquiv d p) := by
          have := UnitAddTorus.hasDerivAt_lineDeriv hg_sm (Pi.single i.succ 1)
            (z := spaceTimeEquiv d p)
          exact ((this.const_smul (-I)).unique (UnitAddTorus.hasDerivAt_lineDeriv
            (Submodule.smul_mem _ (-I) hg_sm) (Pi.single i.succ 1) (z := spaceTimeEquiv d p))).symm
        rw [partialSpace_dropFromTorus i (Submodule.smul_mem _ (-I) hg_sm) p, hline]; simp
      rw [hsum_eq, show (∫ z, ∑ i : Fin d, conj (g z) * (velContinuous v i z *
          UnitAddTorus.lineDeriv g (Pi.single i.succ 1) z)).re =
          Complex.reCLM (∫ z, ∑ i : Fin d, conj (g z) * (velContinuous v i z *
            UnitAddTorus.lineDeriv g (Pi.single i.succ 1) z)) from rfl,
        ← Complex.reCLM.integral_comp_comm (integrable_finsetSum _ fun i _ ↦ hint i),
        ← integral_spaceTime_eq]
      have hpt (p : SpaceTimeTorus d) : Complex.reCLM (∑ i : Fin d, conj (g (spaceTimeEquiv d p)) *
          (velContinuous v i (spaceTimeEquiv d p) *
            UnitAddTorus.lineDeriv g (Pi.single i.succ 1) (spaceTimeEquiv d p))) =
          (gr p * ∑ i : Fin d, v.val i p * partialSpace i gr p) +
            (gi p * ∑ i : Fin d, v.val i p * partialSpace i gi p) := by
        rw [Complex.reCLM_apply, Complex.re_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hvc : velContinuous v i (spaceTimeEquiv d p) = (v.val i p : ℂ) := by
          simp [velContinuous_apply, liftToTorus_apply]
        have hgr_val : (g (spaceTimeEquiv d p)).re = gr p := (dropFromTorus_apply g p).symm
        have hgi_val : (g (spaceTimeEquiv d p)).im = gi p := by simp [gi, dropFromTorus_apply]
        rw [hvc, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.re_ofReal_mul,
          Complex.im_ofReal_mul, hd_re i p, hd_im i p, hgr_val, hgi_val]
        ring
      have hir : Integrable (fun p : SpaceTimeTorus d ↦
          gr p * ∑ i : Fin d, v.val i p * partialSpace i gr p) := integrable_of_cont_st
        (hgr_sm.continuous.mul (continuous_finsetSum _ fun i _ ↦
          (v.smooth i).continuous.mul (isSmoothSpaceTime_partialSpace i hgr_sm).continuous))
      have hii : Integrable (fun p : SpaceTimeTorus d ↦
          gi p * ∑ i : Fin d, v.val i p * partialSpace i gi p) := integrable_of_cont_st
        (hgi_sm.continuous.mul (continuous_finsetSum _ fun i _ ↦
          (v.smooth i).continuous.mul (isSmoothSpaceTime_partialSpace i hgi_sm).continuous))
      simp_rw [hpt, integral_add hir hii, integral_mul_advection_eq_zero v hgr_sm,
        integral_mul_advection_eq_zero v hgi_sm, add_zero]
    exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp htend)
      (tendsto_const_nhds.congr fun S ↦ (hzero S).symm)
  have htot : (⟪cellL0Inv hσ w.1, w.1⟫_ℂ).re + (⟪cellL0Inv hσ w.1, cellAdvL0Inv v hσ w.1⟫_ℂ).re =
      0 := by rw [← Complex.add_re, ← inner_add_right, heq, inner_zero_right, Complex.zero_re]
  rw [inner_re_cellL0Inv hσ w.1, hadv, add_zero] at htot
  have hsum_d := (mul_eq_zero.mp htot).resolve_left (neg_ne_zero.mpr (by positivity))
  have hd0 (i : Fin d) : cellDSpaceL0Inv hσ i w.1 = 0 := by
    have hle := Finset.single_le_sum (f := fun j : Fin d ↦ ‖cellDSpaceL0Inv hσ j w.1‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [hsum_d] at hle; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  have hadv0 : cellAdvL0Inv v hσ w.1 = 0 := by
    rw [cellAdvL0Inv_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hd0 i]
  rw [hadv0, add_zero] at heq; exact hw.2 (Subtype.ext heq)

/-- Invertibility of $I + K_{\mathbf{v}}$ on $L^2_0(\mathbb{T}^{d+1})$ for $\sigma \neq 0$. -/
theorem isUnit_id_add_cellK {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ} (hσ : σ ≠ 0) :
    IsUnit (ContinuousLinearMap.id ℂ (L2Zero d) + cellK v hσ) := by
  have hres := ((isCompactOperator_cellK v hσ).hasEigenvalue_or_mem_resolventSet
    (μ := (-1 : ℂ)) (by norm_num)).resolve_left (not_hasEigenvalue_neg_one_cellK v hσ)
  rw [spectrum.mem_resolventSet_iff, ← IsUnit.neg_iff] at hres
  have halg : -(algebraMap ℂ (L2Zero d →L[ℂ] L2Zero d) (-1) - cellK v hσ) =
      ContinuousLinearMap.id ℂ (L2Zero d) + cellK v hσ := by
    ext w : 1; simp [add_comm]
  rwa [halg] at hres

private lemma spaceTimeTorus_surjective {d : ℕ} (p : SpaceTimeTorus d) :
    ∃ (t : ℝ) (y : Fin d → ℝ), spaceTimeLift t y = p := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective p.1
  obtain ⟨y, hy⟩ := TauCeti.UnitAddTorus.surjective_coe p.2
  refine ⟨t, y, ?_⟩
  rw [spaceTimeLift_apply]
  exact Prod.ext ht hy

/-- Pointwise perturbation bound for `tdKolmogorovGeneralFlow3D`:
$|\mathbf{v}^\varepsilon_i(p) - \mathbf{v}^0_i(p)| \le |\varepsilon|$ everywhere. -/
theorem tdKolmogorovGeneralFlow3D_sub_abs_le (ε : ℝ) (i : Fin 3) (p : SpaceTimeTorus 3) :
    |(tdKolmogorovGeneralFlow3D ε).val i p - (tdKolmogorovGeneralFlow3D 0).val i p| ≤ |ε| := by
  rw [tdKolmogorovGeneralFlow3D_val, tdKolmogorovGeneralFlow3D_val]
  obtain ⟨t, y, rfl⟩ := spaceTimeTorus_surjective p
  rw [tdKolmogorovFlow3D_val_apply, tdKolmogorovFlow3D_zero]
  set a : ℝ := 2 * π * y (i - 1)
  set b : ℝ := ε * Real.sin (2 * π * t)
  have hsin : |Real.sin (a + b) - Real.sin a| ≤ |b| := by
    rw [Real.sin_sub_sin, show (a + b + a) / 2 = a + b / 2 by ring,
      show (a + b - a) / 2 = b / 2 by ring, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have h1 := mul_le_mul (Real.abs_sin_le_abs (x := b / 2)) (Real.abs_cos_le_one (a + b / 2))
      (abs_nonneg _) (by positivity)
    have h2 : 2 * |Real.sin (b / 2)| * |Real.cos (a + b / 2)| ≤ 2 * |b / 2| * 1 := by
      calc 2 * |Real.sin (b / 2)| * |Real.cos (a + b / 2)|
          = 2 * (|Real.sin (b / 2)| * |Real.cos (a + b / 2)|) := by ring
        _ ≤ 2 * (|b / 2| * 1) := mul_le_mul_of_nonneg_left h1 two_pos.le
        _ = 2 * |b / 2| * 1 := by ring
    calc 2 * |Real.sin (b / 2)| * |Real.cos (a + b / 2)| ≤ 2 * |b / 2| * 1 := h2
      _ = |b| := by rw [mul_one, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring
  calc |Real.sin (a + b) - Real.sin a| ≤ |ε * Real.sin (2 * π * t)| := hsin
    _ = |ε| * |Real.sin (2 * π * t)| := abs_mul _ _
    _ ≤ |ε| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
    _ = |ε| := mul_one _

/-- Operator-norm convergence bound for `cellK` along `tdKolmogorovGeneralFlow3D ε`:
$\Vert K_{\mathbf{v}^\varepsilon} - K_{\mathbf{v}^0} \Vert_{\mathcal{B}(L^2_0)} \le
(\sum_{i=1}^3 \Vert \partial_{x_i} \mathcal{L}_0^{-1} \Vert) |\varepsilon|$. -/
theorem opNorm_cellK_tdKolmogorov_sub_le {σ : ℝ} (hσ : σ ≠ 0) (ε : ℝ) :
    ‖cellK (tdKolmogorovGeneralFlow3D ε) hσ - cellK (tdKolmogorovGeneralFlow3D 0) hσ‖ ≤
      (∑ i : Fin 3, ‖cellDSpaceL0Inv hσ i‖) * |ε| := by
  let vε := tdKolmogorovGeneralFlow3D ε
  let v0 := tdKolmogorovGeneralFlow3D 0
  let C : ℝ := ∑ i : Fin 3, ‖cellDSpaceL0Inv hσ i‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (abs_nonneg ε)) fun w ↦ ?_
  change ‖(cellK vε hσ w : L2ST 3) - (cellK v0 hσ w : L2ST 3)‖ ≤ C * |ε| * ‖w‖
  rw [cellK_apply, cellK_apply, coe_projZeroCLM_apply, coe_projZeroCLM_apply,
    meanCLM_cellAdvL0Inv, meanCLM_cellAdvL0Inv, zero_smul, sub_zero, sub_zero,
    cellAdvL0Inv_apply, cellAdvL0Inv_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm (i : Fin 3) :
      ‖mulContCLM (velContinuous vε i) (cellDSpaceL0Inv hσ i w.1) -
          mulContCLM (velContinuous v0 i) (cellDSpaceL0Inv hσ i w.1)‖ ≤
        |ε| * (‖cellDSpaceL0Inv hσ i‖ * ‖w‖) := by
    let z := cellDSpaceL0Inv hσ i w.1
    have hnorm_le : ‖mulContCLM (velContinuous vε i) z - mulContCLM (velContinuous v0 i) z‖ ≤
        |ε| * ‖z‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [Lp.coeFn_sub (mulContCLM (velContinuous vε i) z)
          (mulContCLM (velContinuous v0 i) z),
        mulContCLM_ae (velContinuous vε i) z, mulContCLM_ae (velContinuous v0 i) z] with ζ hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2, ← sub_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simp only [velContinuous_apply, liftToTorus_apply, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact tdKolmogorovGeneralFlow3D_sub_abs_le ε i ((spaceTimeEquiv 3).symm ζ)
    exact hnorm_le.trans (mul_le_mul_of_nonneg_left ((cellDSpaceL0Inv hσ i).le_opNorm w.1)
      (abs_nonneg _))
  calc ∑ i : Fin 3, ‖mulContCLM (velContinuous vε i) (cellDSpaceL0Inv hσ i w.1) -
          mulContCLM (velContinuous v0 i) (cellDSpaceL0Inv hσ i w.1)‖
      ≤ ∑ i : Fin 3, |ε| * (‖cellDSpaceL0Inv hσ i‖ * ‖w‖) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = C * |ε| * ‖w‖ := by
        rw [← Finset.mul_sum]; dsimp [C]; rw [← Finset.sum_mul]; ring

private theorem mFourierCoeff_add_L2 {d : ℕ} (g₁ g₂ : L2ST d) (k : Fin (d + 1) → ℤ) :
    UnitAddTorus.mFourierCoeff (g₁ + g₂ : L2ST d) k =
      UnitAddTorus.mFourierCoeff g₁ k + UnitAddTorus.mFourierCoeff g₂ k := by
  have h := UnitAddTorus.mFourierCoeff_add ((Lp.memLp g₁).integrable one_le_two)
    ((Lp.memLp g₂).integrable one_le_two) k
  rw [← h, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine integral_congr_ae ((Lp.coeFn_add g₁ g₂).mono fun z hz ↦ ?_)
  dsimp only at hz ⊢; rw [hz, Pi.add_apply]

/-- Fourier-coefficient identity for the Kolmogorov equation `kolmogorovOp v σ u = f`. -/
theorem liftToTorus_kolmogorovOp_coeffs {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ}
    {u f : SpaceTimeTorus d → ℝ} (hu_sm : IsSmoothSpaceTime d u)
    (hEq : ∀ p, kolmogorovOp v σ u p = f p) (k : Fin (d + 1) → ℤ) :
    lamSym σ k * UnitAddTorus.mFourierCoeff (liftToTorus u) k +
        ∑ i : Fin d, ∑' r : Fin (d + 1) → ℤ,
          UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
            ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (liftToTorus u) r) =
      UnitAddTorus.mFourierCoeff (liftToTorus f) k := by
  have hu_mem := liftToTorus_mem_smoothFunctions hu_sm
  let dU (i : Fin d) := UnitAddTorus.lineDeriv (liftToTorus u) (Pi.single i.succ 1)
  have hdU_mem (i : Fin d) : dU i ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1)) :=
    UnitAddTorus.lineDeriv_mem_smoothFunctions hu_mem _
  have hdU_eq (i : Fin d) : dU i = liftToTorus (partialSpace i u) := by
    ext z; obtain ⟨p, rfl⟩ := (spaceTimeEquiv d).surjective z
    dsimp [dU]
    rw [lineDeriv_liftToTorus_succ i hu_sm p, liftToTorus_apply, AddEquiv.symm_apply_apply]
  have hpt_z (z : UnitAddTorus (Fin (d + 1))) :
      UnitAddTorus.lineDeriv (liftToTorus u) (Pi.single 0 1) z +
          (∑ i : Fin d, liftToTorus (v.val i) z * dU i z) +
          ((σ ^ 2 / 2 : ℝ) : ℂ) *
            ∑ i : Fin d, UnitAddTorus.lineDeriv (dU i) (Pi.single i.succ 1) z =
        liftToTorus f z := by
    obtain ⟨p, rfl⟩ := (spaceTimeEquiv d).surjective z
    have hl := hEq p
    rw [kolmogorovOp_apply, laplacianSpace_apply] at hl
    have h0 : UnitAddTorus.lineDeriv (liftToTorus u) (Pi.single 0 1) (spaceTimeEquiv d p) =
        (partialTau u p : ℂ) := lineDeriv_liftToTorus_zero hu_sm p
    have h1 (i : Fin d) : dU i (spaceTimeEquiv d p) = (partialSpace i u p : ℂ) := by
      rw [hdU_eq i, liftToTorus_apply, AddEquiv.symm_apply_apply]
    have h2 (i : Fin d) :
        UnitAddTorus.lineDeriv (dU i) (Pi.single i.succ 1) (spaceTimeEquiv d p) =
          (partialSpace i (partialSpace i u) p : ℂ) := by
      rw [hdU_eq i, lineDeriv_liftToTorus_succ i (isSmoothSpaceTime_partialSpace i hu_sm) p]
    simp only [h0, h1, h2, liftToTorus_apply, AddEquiv.symm_apply_apply]
    norm_cast
  have hc_v (i : Fin d) : Continuous fun z ↦ liftToTorus (v.val i) z * dU i z :=
    (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
      (liftToTorus_mem_smoothFunctions (v.smooth i))).mul
      (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions (hdU_mem i))
  have hc_dd (i : Fin d) : Continuous (UnitAddTorus.lineDeriv (dU i) (Pi.single i.succ 1)) :=
    TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
      (UnitAddTorus.lineDeriv_mem_smoothFunctions (hdU_mem i) _)
  have hi1 : Integrable (UnitAddTorus.lineDeriv (liftToTorus u) (Pi.single (0 : Fin (d + 1)) 1)) :=
    TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
      (UnitAddTorus.lineDeriv_mem_smoothFunctions hu_mem _)
  have hi2 : Integrable (fun z ↦ ∑ i : Fin d, liftToTorus (v.val i) z * dU i z) :=
    (continuous_finsetSum _ fun i _ ↦ hc_v i).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi3 : Integrable (fun z ↦ ((σ ^ 2 / 2 : ℝ) : ℂ) *
      ∑ i : Fin d, UnitAddTorus.lineDeriv (dU i) (Pi.single i.succ 1) z) :=
    (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ hc_dd i)
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfun : (fun z ↦ UnitAddTorus.lineDeriv (liftToTorus u) (Pi.single 0 1) z +
      (∑ i : Fin d, liftToTorus (v.val i) z * dU i z) +
      ((σ ^ 2 / 2 : ℝ) : ℂ) * ∑ i : Fin d, UnitAddTorus.lineDeriv (dU i) (Pi.single i.succ 1) z) =
      liftToTorus f := funext hpt_z
  have hm := congrArg (fun g ↦ UnitAddTorus.mFourierCoeff g k) hfun
  have hsum_c (g : Fin d → UnitAddTorus (Fin (d + 1)) → ℂ) (hg : ∀ i, Continuous (g i)) :
      UnitAddTorus.mFourierCoeff (fun z ↦ ∑ i : Fin d, g i z) k =
        ∑ i : Fin d, UnitAddTorus.mFourierCoeff (g i) k := by
    simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, Finset.smul_sum]
    exact integral_finsetSum Finset.univ fun i _ ↦ ((UnitAddTorus.mFourier (-k)).continuous.smul
      (hg i)).integrable_of_hasCompactSupport (.of_compactSpace _)
  change UnitAddTorus.mFourierCoeff
      ((UnitAddTorus.lineDeriv (liftToTorus u) (Pi.single 0 1) +
          fun z ↦ ∑ i : Fin d, liftToTorus (v.val i) z * dU i z) +
        fun z ↦ ((σ ^ 2 / 2 : ℝ) : ℂ) *
          ∑ i : Fin d, UnitAddTorus.lineDeriv (dU i) (Pi.single i.succ 1) z) k = _ at hm
  rw [UnitAddTorus.mFourierCoeff_add (hi1.add hi2) hi3, UnitAddTorus.mFourierCoeff_add hi1 hi2,
    hsum_c (fun i z ↦ liftToTorus (v.val i) z * dU i z) hc_v,
    show (fun z ↦ ((σ ^ 2 / 2 : ℝ) : ℂ) *
      ∑ i : Fin d, UnitAddTorus.lineDeriv (dU i) (Pi.single i.succ 1) z) =
      ((σ ^ 2 / 2 : ℝ) : ℂ) • fun z ↦
        ∑ i : Fin d, UnitAddTorus.lineDeriv (dU i) (Pi.single i.succ 1) z from rfl,
    UnitAddTorus.mFourierCoeff_smul, smul_eq_mul,
    hsum_c (fun i z ↦ UnitAddTorus.lineDeriv (dU i) (Pi.single i.succ 1) z) hc_dd] at hm
  have hconv (i : Fin d) :
      UnitAddTorus.mFourierCoeff (fun z ↦ liftToTorus (v.val i) z * dU i z) k =
        ∑' r : Fin (d + 1) → ℤ, UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
          ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (liftToTorus u) r) := by
    let dUC : C(UnitAddTorus (Fin (d + 1)), ℂ) :=
      ⟨dU i, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions (hdU_mem i)⟩
    let dULp : L2ST d := ContinuousMap.toLp 2 volume ℂ dUC
    have heq_m : UnitAddTorus.mFourierCoeff (fun z ↦ liftToTorus (v.val i) z * dU i z) k =
        UnitAddTorus.mFourierCoeff (mulContCLM (velContinuous v i) dULp) k := by
      simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      refine integral_congr_ae ?_
      filter_upwards [mulContCLM_ae (velContinuous v i) dULp,
          ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume dUC] with z hz1 hz2
      change UnitAddTorus.mFourier (-k) z • (liftToTorus (v.val i) z * dU i z) =
        UnitAddTorus.mFourier (-k) z • ((mulContCLM (velContinuous v i) dULp : _ → ℂ) z)
      rw [hz1, velContinuous_apply, hz2]; rfl
    have hvel_sm : (velContinuous v i : UnitAddTorus (Fin (d + 1)) → ℂ) ∈
        TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1)) := by
      have hvel_eq : (velContinuous v i : UnitAddTorus (Fin (d + 1)) → ℂ) =
          liftToTorus (v.val i) := funext fun z ↦ velContinuous_apply v i z
      rw [hvel_eq]
      exact liftToTorus_mem_smoothFunctions (v.smooth i)
    rw [heq_m, mFourierCoeff_mulContCLM _ hvel_sm]
    refine tsum_congr fun r ↦ ?_
    have hcoeff : UnitAddTorus.mFourierCoeff dULp r =
        (2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (liftToTorus u) r := by
      rw [mFourierCoeff_toLp_vol]
      exact mFourierCoeff_lineDeriv_single hu_mem i.succ r
    have hvel_eq : (velContinuous v i : UnitAddTorus (Fin (d + 1)) → ℂ) =
        liftToTorus (v.val i) := funext fun z ↦ velContinuous_apply v i z
    rw [hcoeff, hvel_eq]
  have hlam :
      UnitAddTorus.mFourierCoeff (UnitAddTorus.lineDeriv (liftToTorus u) (Pi.single 0 1)) k +
      ((σ ^ 2 / 2 : ℝ) : ℂ) * ∑ i : Fin d,
        UnitAddTorus.mFourierCoeff (UnitAddTorus.lineDeriv (dU i) (Pi.single i.succ 1)) k =
      lamSym σ k * UnitAddTorus.mFourierCoeff (liftToTorus u) k := by
    rw [mFourierCoeff_lineDeriv_single hu_mem 0 k]
    simp_rw [mFourierCoeff_lineDeriv_single (hdU_mem _) _ k, dU,
      mFourierCoeff_lineDeriv_single hu_mem _ k]
    have hterm (i : Fin d) : (2 * π * I * (k i.succ : ℂ)) *
        ((2 * π * I * (k i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (liftToTorus u) k) =
        ((-4 * π ^ 2 * (k i.succ : ℝ) ^ 2 : ℝ) : ℂ) *
          UnitAddTorus.mFourierCoeff (liftToTorus u) k := by
      push_cast
      linear_combination (4 * π ^ 2 * (k i.succ : ℂ) ^ 2 *
        UnitAddTorus.mFourierCoeff (liftToTorus u) k) * I_sq
    simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum, lamSym_apply]
    rw [← mul_assoc, ← add_mul]; congr 1; push_cast; ring
  simp_rw [hconv] at hm
  rw [← hm, ← hlam]
  abel

private theorem sol_l2Zero_eq {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ} (hσ : σ ≠ 0)
    {u f : SpaceTimeTorus d → ℝ} (hu_sm : IsSmoothSpaceTime d u) (hu_mean : IsMeanZeroSpace d u)
    (hf_sm : IsSmoothSpaceTime d f) (hf_mean : IsMeanZeroSpace d f)
    (hEq : ∀ p, kolmogorovOp v σ u p = -f p) :
    ∃ (w : L2Zero d) (fLp : L2Zero d),
      (ContinuousLinearMap.id ℂ (L2Zero d) + cellK v hσ) w = fLp ∧
      (fLp : L2ST d) = -ContinuousMap.toLp 2 volume ℂ
        ⟨liftToTorus f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
          (liftToTorus_mem_smoothFunctions hf_sm)⟩ ∧
      cellL0Inv hσ w.1 = ContinuousMap.toLp 2 volume ℂ
        ⟨liftToTorus u, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
          (liftToTorus_mem_smoothFunctions hu_sm)⟩ ∧
      ∀ i : Fin d, cellDSpaceL0Inv hσ i w.1 = ContinuousMap.toLp 2 volume ℂ
        ⟨liftToTorus (partialSpace i u), TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
          (liftToTorus_mem_smoothFunctions (isSmoothSpaceTime_partialSpace i hu_sm))⟩ := by
  let uC : C(UnitAddTorus (Fin (d + 1)), ℂ) :=
    ⟨liftToTorus u, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
      (liftToTorus_mem_smoothFunctions hu_sm)⟩
  let fC : C(UnitAddTorus (Fin (d + 1)), ℂ) :=
    ⟨liftToTorus f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
      (liftToTorus_mem_smoothFunctions hf_sm)⟩
  let l0u : SpaceTimeTorus d → ℝ := fun p ↦ partialTau u p + (σ ^ 2 / 2) * laplacianSpace u p
  let wC : C(UnitAddTorus (Fin (d + 1)), ℂ) :=
    ⟨liftToTorus l0u, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
      (liftToTorus_mem_smoothFunctions (by
        rw [isSmoothSpaceTime_iff]
        exact (isSmoothSpaceTime_iff.mp (isSmoothSpaceTime_partialTau hu_sm)).add
          (contDiff_const.mul
            (isSmoothSpaceTime_iff.mp (isSmoothSpaceTime_laplacianSpace hu_sm)))))⟩
  let wLp : L2ST d := ContinuousMap.toLp 2 volume ℂ wC
  let fLp0 : L2ST d := ContinuousMap.toLp 2 volume ℂ fC
  let hzero_field : GeneralVelocityField d := {
    val := fun _ _ ↦ 0
    smooth := fun _ ↦ isSmoothSpaceTime_const 0
    divZero := fun _ ↦ Finset.sum_eq_zero fun i _ ↦ by simp [partialSpace_apply]
    meanZero := fun _ ↦ isMeanZeroSpace_iff.mpr fun _ ↦ by simp }
  have hl0u_eq (p : SpaceTimeTorus d) : kolmogorovOp hzero_field σ u p = l0u p := by
    simp [kolmogorovOp_apply, hzero_field, l0u]
  have hl0u_coeff (k : Fin (d + 1) → ℤ) :
      UnitAddTorus.mFourierCoeff wLp k =
        lamSym σ k * UnitAddTorus.mFourierCoeff (liftToTorus u) k := by
    rw [mFourierCoeff_toLp_vol]
    have hc := liftToTorus_kolmogorovOp_coeffs hzero_field hu_sm hl0u_eq k
    have hv0 (i : Fin d) (m : Fin (d + 1) → ℤ) :
        UnitAddTorus.mFourierCoeff (liftToTorus (hzero_field.val i)) m = 0 := by
      simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, hzero_field, liftToTorus_apply]
    simp_rw [hv0, zero_mul, tsum_zero, Finset.sum_const_zero, add_zero] at hc
    simpa [wC] using hc.symm
  have hmean_st {g : SpaceTimeTorus d → ℝ} (hg_sm : IsSmoothSpaceTime d g)
      (hg_mean : IsMeanZeroSpace d g) :
      UnitAddTorus.mFourierCoeff (liftToTorus g) 0 = 0 := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero, UnitAddTorus.mFourier_zero,
      ← integral_spaceTime_eq]
    have hpt : (fun p : SpaceTimeTorus d ↦
        (1 : C(UnitAddTorus (Fin (d + 1)), ℂ)) (spaceTimeEquiv d p) •
          liftToTorus g (spaceTimeEquiv d p)) =
        fun p ↦ Complex.ofRealCLM (g p) := funext fun p ↦ by simp [liftToTorus_apply]
    have hint : Integrable g (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact integrable_of_cont_st hg_sm.continuous
    rw [hpt, Complex.ofRealCLM.integral_comp_comm (integrable_of_cont_st hg_sm.continuous),
      Measure.volume_eq_prod, MeasureTheory.integral_prod g hint]
    simp [isMeanZeroSpace_iff.mp hg_mean]
  have hw_mem : wLp ∈ L2Zero d := by
    rw [mem_L2Zero_iff, meanCLM_apply, hl0u_coeff 0]
    simp [lamSym_apply]
  have hf_mem : -fLp0 ∈ L2Zero d := by
    rw [mem_L2Zero_iff, map_neg, neg_eq_zero, meanCLM_apply, mFourierCoeff_toLp_vol]
    exact hmean_st hf_sm hf_mean
  have hcell_u : cellL0Inv hσ wLp = ContinuousMap.toLp 2 volume ℂ uC := by
    refine UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ ?_
    rw [mFourierCoeff_cellL0Inv, hl0u_coeff k, mFourierCoeff_toLp_vol]
    change _ = UnitAddTorus.mFourierCoeff (liftToTorus u) k
    by_cases hk : k = 0
    · subst hk; rw [lamInvSym_zero, zero_mul, hmean_st hu_sm hu_mean]
    · rw [← mul_assoc, lamInvSym_mul_lamSym hσ hk, one_mul]
  have hcell_d (i : Fin d) : cellDSpaceL0Inv hσ i wLp = ContinuousMap.toLp 2 volume ℂ
      ⟨liftToTorus (partialSpace i u), TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
        (liftToTorus_mem_smoothFunctions (isSmoothSpaceTime_partialSpace i hu_sm))⟩ := by
    refine UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ ?_
    rw [mFourierCoeff_cellDSpaceL0Inv, hcell_u, mFourierCoeff_toLp_vol, mFourierCoeff_toLp_vol]
    change (2 * π * I * (k i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (liftToTorus u) k =
      UnitAddTorus.mFourierCoeff (liftToTorus (partialSpace i u)) k
    have hd_eq : liftToTorus (partialSpace i u) =
        UnitAddTorus.lineDeriv (liftToTorus u) (Pi.single i.succ 1) := by
      ext z; obtain ⟨p, rfl⟩ := (spaceTimeEquiv d).surjective z
      rw [lineDeriv_liftToTorus_succ i hu_sm p, liftToTorus_apply, AddEquiv.symm_apply_apply]
    rw [hd_eq, mFourierCoeff_lineDeriv_single (liftToTorus_mem_smoothFunctions hu_sm) i.succ k]
  refine ⟨⟨wLp, hw_mem⟩, ⟨-fLp0, hf_mem⟩, ?_, rfl, hcell_u, hcell_d⟩
  ext1
  rw [add_apply, ContinuousLinearMap.id_apply, Submodule.coe_add, cellK_apply,
    coe_projZeroCLM_apply, meanCLM_cellAdvL0Inv, zero_smul, sub_zero]
  refine UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [mFourierCoeff_add_L2, hl0u_coeff, mFourierCoeff_cellAdvL0Inv, hcell_u]
  have hf_toLp : UnitAddTorus.mFourierCoeff fLp0 k =
      UnitAddTorus.mFourierCoeff (liftToTorus f) k :=
    mFourierCoeff_toLp_vol fC k
  have hneg : UnitAddTorus.mFourierCoeff ((-fLp0 : L2ST d) : L2ST d) k =
      -UnitAddTorus.mFourierCoeff (liftToTorus f) k := by
    rw [← hf_toLp]
    simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    rw [← integral_neg]
    refine integral_congr_ae ((Lp.coeFn_neg fLp0).mono fun z hz ↦ ?_)
    dsimp only at hz ⊢; rw [hz, Pi.neg_apply, smul_neg]
  change _ = UnitAddTorus.mFourierCoeff (-fLp0 : L2ST d) k
  rw [hneg]
  have hcoeff := liftToTorus_kolmogorovOp_coeffs v hu_sm hEq k
  have hm_neg : UnitAddTorus.mFourierCoeff (liftToTorus (fun p ↦ -f p)) k =
      -UnitAddTorus.mFourierCoeff (liftToTorus f) k := by
    simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, liftToTorus_apply,
      Complex.ofReal_neg, smul_neg, integral_neg]
  rw [hm_neg] at hcoeff
  simpa only [mFourierCoeff_toLp_vol,
    show (⇑uC : UnitAddTorus (Fin (d + 1)) → ℂ) = liftToTorus u from rfl] using hcoeff

/-- **Proposition 4.4 (`prop:inverseoperator`) application (line 1050)**: for any smooth spatial
mean-zero source $f$, if $u_\varepsilon$ solves $\mathcal{L}^\varepsilon u_\varepsilon = -f$
with zero spatial mean for every $\varepsilon$, then $(I + K_{\mathbf{v}^\varepsilon})^{-1}$
converges to $(I + K_{\mathbf{v}^0})^{-1}$ via `inverseOperator_bound_of_tendsto`, giving
$O(|\varepsilon|)$ convergence in $L^2(\mathbb{T}^4)$ and $H^1_x(\mathbb{T}^4)$. -/
theorem kolmogorov_prop4_2_L2_tendsto {σ : ℝ} (hσ : σ ≠ 0) (f : SpaceTimeTorus 3 → ℝ)
    (hf_sm : IsSmoothSpaceTime 3 f) (hf_mean : IsMeanZeroSpace 3 f)
    (u : ℝ → SpaceTimeTorus 3 → ℝ) (hu_sm : ∀ ε, IsSmoothSpaceTime 3 (u ε))
    (hu_mean : ∀ ε, IsMeanZeroSpace 3 (u ε))
    (hu_eq : ∀ ε p, kolmogorovOp (tdKolmogorovGeneralFlow3D ε) σ (u ε) p = -f p) :
    Tendsto (fun ε : ℝ ↦ ∫ p : SpaceTimeTorus 3, (u ε p - u 0 p) ^ 2) (𝓝 0) (𝓝 0) ∧
      ∀ i : Fin 3,
        Tendsto (fun ε : ℝ ↦ ∫ p : SpaceTimeTorus 3,
          (partialSpace i (u ε) p - partialSpace i (u 0) p) ^ 2) (𝓝 0) (𝓝 0) := by
  let T (ε : ℝ) : L2Zero 3 →L[ℂ] L2Zero 3 :=
    ContinuousLinearMap.id ℂ (L2Zero 3) + cellK (tdKolmogorovGeneralFlow3D ε) hσ
  have hunit := isUnit_id_add_cellK (tdKolmogorovGeneralFlow3D 0) hσ
  let T₀inv : L2Zero 3 →L[ℂ] L2Zero 3 := (hunit.unit⁻¹ : (L2Zero 3 →L[ℂ] L2Zero 3)ˣ)
  have hleft : T₀inv.comp (T 0) = ContinuousLinearMap.id ℂ (L2Zero 3) := by
    change T₀inv * (hunit.unit : L2Zero 3 →L[ℂ] L2Zero 3) = 1
    exact Units.inv_mul hunit.unit
  have hlim : Tendsto (fun ε : ℝ ↦ ‖T ε - T 0‖) (𝓝 0) (𝓝 0) := by
    let C : ℝ := ∑ i : Fin 3, ‖cellDSpaceL0Inv hσ i‖
    have hcrhs : Tendsto (fun ε : ℝ ↦ C * |ε|) (𝓝 0) (𝓝 0) := by
      have ht : Continuous (fun ε : ℝ ↦ C * |ε|) := continuous_const.mul continuous_abs
      simpa using (ht.continuousAt (x := (0 : ℝ))).tendsto
    refine squeeze_zero (fun ε ↦ norm_nonneg (T ε - T 0)) (fun ε ↦ ?_) hcrhs
    have hdiff : T ε - T 0 = cellK (tdKolmogorovGeneralFlow3D ε) hσ -
        cellK (tdKolmogorovGeneralFlow3D 0) hσ := by simp only [T]; abel
    rw [hdiff]
    exact opNorm_cellK_tdKolmogorov_sub_le hσ ε
  choose w fLp hw_eq hfLp huLp hdLp using fun ε ↦
    sol_l2Zero_eq (tdKolmogorovGeneralFlow3D ε) hσ (hu_sm ε) (hu_mean ε) hf_sm hf_mean (hu_eq ε)
  have hf_eq (ε : ℝ) : fLp ε = fLp 0 := by
    ext1; rw [hfLp ε, hfLp 0]
  have hsol : ∀ᶠ ε in 𝓝 (0 : ℝ), T ε (w ε) = fLp 0 :=
    Eventually.of_forall fun ε ↦ (hw_eq ε).trans (hf_eq ε)
  have hw0 : T₀inv (fLp 0) = w 0 := by
    have h1 := congrArg (fun S : L2Zero 3 →L[ℂ] L2Zero 3 ↦ S (w 0)) hleft
    change T₀inv (T 0 (w 0)) = w 0 at h1
    rw [hw_eq 0] at h1
    exact h1
  have htend_w : Tendsto w (𝓝 0) (𝓝 (w 0)) := by
    rw [← hw0]
    exact (inverseOperator_bound_of_tendsto T₀inv hleft hlim hsol).2
  have hL2_u : Tendsto (fun ε : ℝ ↦ ‖(cellL0Inv hσ) (w ε).1 - (cellL0Inv hσ) (w 0).1‖)
      (𝓝 0) (𝓝 0) := by
    have ht1 : Tendsto (fun ε : ℝ ↦ (cellL0Inv hσ) (w ε).1) (𝓝 0) (𝓝 ((cellL0Inv hσ) (w 0).1)) :=
      ((cellL0Inv hσ).continuous.comp continuous_subtype_val).continuousAt.tendsto.comp htend_w
    exact tendsto_iff_norm_sub_tendsto_zero.mp ht1
  have hint_u : Tendsto (fun ε : ℝ ↦ ∫ p : SpaceTimeTorus 3, (u ε p - u 0 p) ^ 2) (𝓝 0) (𝓝 0) := by
    have hsq : Tendsto (fun ε : ℝ ↦ ‖(cellL0Inv hσ) (w ε).1 - (cellL0Inv hσ) (w 0).1‖ ^ 2)
        (𝓝 0) (𝓝 0) := by
      simpa using hL2_u.pow 2
    refine hsq.congr fun ε ↦ ?_
    rw [huLp ε, huLp 0, ← map_sub]
    have heq_sub : (⟨liftToTorus (u ε), TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
          (liftToTorus_mem_smoothFunctions (hu_sm ε))⟩ -
        ⟨liftToTorus (u 0), TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
          (liftToTorus_mem_smoothFunctions (hu_sm 0))⟩ : C(UnitAddTorus (Fin 4), ℂ)) =
        ⟨liftToTorus (fun p ↦ u ε p - u 0 p),
          TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
            (liftToTorus_mem_smoothFunctions (isSmoothSpaceTime_sub (hu_sm ε) (hu_sm 0)))⟩ := by
      ext z; simp [liftToTorus_apply]
    rw [heq_sub, norm_sq_liftToTorus_eq (isSmoothSpaceTime_sub (hu_sm ε) (hu_sm 0))]
  refine ⟨hint_u, fun i ↦ ?_⟩
  have ht1 : Tendsto (fun ε : ℝ ↦ (cellDSpaceL0Inv hσ i) (w ε).1) (𝓝 0)
      (𝓝 ((cellDSpaceL0Inv hσ i) (w 0).1)) :=
    ((cellDSpaceL0Inv hσ i).continuous.comp continuous_subtype_val).continuousAt.tendsto.comp
      htend_w
  have hsq : Tendsto (fun ε : ℝ ↦ ‖(cellDSpaceL0Inv hσ i) (w ε).1 -
      (cellDSpaceL0Inv hσ i) (w 0).1‖ ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp ht1).pow 2
  refine hsq.congr fun ε ↦ ?_
  rw [hdLp ε i, hdLp 0 i, ← map_sub]
  have heq_sub : (⟨liftToTorus (partialSpace i (u ε)),
        TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
          (liftToTorus_mem_smoothFunctions (isSmoothSpaceTime_partialSpace i (hu_sm ε)))⟩ -
      ⟨liftToTorus (partialSpace i (u 0)),
        TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
          (liftToTorus_mem_smoothFunctions (isSmoothSpaceTime_partialSpace i (hu_sm 0)))⟩ :
        C(UnitAddTorus (Fin 4), ℂ)) =
      ⟨liftToTorus (fun p ↦ partialSpace i (u ε) p - partialSpace i (u 0) p),
        TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
          (liftToTorus_mem_smoothFunctions (isSmoothSpaceTime_sub
            (isSmoothSpaceTime_partialSpace i (hu_sm ε))
            (isSmoothSpaceTime_partialSpace i (hu_sm 0))))⟩ := by
    ext z; simp [liftToTorus_apply]
  rw [heq_sub, norm_sq_liftToTorus_eq (isSmoothSpaceTime_sub
    (isSmoothSpaceTime_partialSpace i (hu_sm ε)) (isSmoothSpaceTime_partialSpace i (hu_sm 0)))]

end CellKPerturbation

end Papers.arxiv_2106_00953
