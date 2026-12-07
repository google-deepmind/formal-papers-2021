module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, "T-product Tensor Expander
   Chernoff Bound", arXiv:2109.13831 (v1), https://arxiv.org/abs/2109.13831. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Papers.arxiv_2109_13831.CompoundNorms
public import Papers.arxiv_2109_13831.HirschmanStrip
public import Papers.arxiv_2109_13831.LieTrotter
public import Papers.arxiv_2109_13831.TProduct
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic

import PaperLib.Analysis.Interpolation.StripPoisson
import PaperLib.Analysis.Matrix.LogMajorization
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2109_13831.MajorizationIntegral
import Papers.arxiv_2109_13831.MajorizationLogIntegral
import Papers.arxiv_2109_13831.MajorizationLogStrong
import TauCeti.Analysis.Convex.Majorization
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Gauge
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Density

/-!
# Multivariate T-Product Tensor Norm Inequalities (Section 3.4, Theorem 9)

Formalizes the limit strip Poisson kernel `betaZero` and Theorem 9 of *T-product Tensor Expander
Chernoff Bound*
(`arXiv:2109.13831v1`):

- `betaZero`, `betaZero_pos`, `betaZero_neg`, `continuous_betaZero`, `integrable_betaZero`,
  `integral_betaZero`: the probability density `β₀(τ) = π / (2 (cosh(π τ) + 1))`.
- `matrix_tMultivariate_norm_ineq_geom`, `matrix_tMultivariate_norm_ineq_arith`: multivariate
  geometric-mean and arithmetic-mean unitarily invariant norm inequalities at `bcirc`.
- `tMultivariate_norm_ineq_geom`, `tMultivariate_norm_ineq_arith`,
  `tMultivariate_kyFan_ineq_geom`, `tMultivariate_kyFan_ineq_arith`: Theorem 9 for general
  unitarily invariant norms and Ky Fan `k`-norms of T-product tensors.
-/

public section

noncomputable section

open Finset Filter Matrix MeasureTheory Set Topology
open scoped BigOperators ComplexOrder MatrixOrder NNReal Real
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2109_13831

/-! ### 1. Limit Strip Poisson Kernel `betaZero` -/

section BetaZeroKernel

private lemma one_le_cosh (y : ℝ) : 1 ≤ Real.cosh y := by
  rw [Real.cosh_eq]
  have hexp := Real.exp_pos y
  have hp : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [mul_nonneg (sq_nonneg (Real.exp y - 1)) (inv_pos.mpr hexp).le,
    mul_inv_cancel₀ hexp.ne']

/-- Limit strip Poisson kernel `β₀(τ) = π / (2 (cosh(π τ) + 1))` (Eq. 1354). -/
def betaZero (τ : ℝ) : ℝ :=
  Real.pi / (2 * (Real.cosh (Real.pi * τ) + 1))

theorem betaZero_def (τ : ℝ) :
    betaZero τ = Real.pi / (2 * (Real.cosh (Real.pi * τ) + 1)) := by rfl

theorem betaZero_pos (τ : ℝ) : 0 < betaZero τ := by
  have h1 : 1 ≤ Real.cosh (Real.pi * τ) := one_le_cosh _
  rw [betaZero_def]; exact div_pos Real.pi_pos (by linarith)

@[simp, grind =]
theorem betaZero_neg (τ : ℝ) : betaZero (-τ) = betaZero τ := by
  rw [betaZero_def, betaZero_def, mul_neg, Real.cosh_neg]

@[continuity, fun_prop]
theorem continuous_betaZero : Continuous betaZero := by
  refine continuous_const.div
    (continuous_const.mul ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).add
      continuous_const)) fun τ ↦ by linarith [one_le_cosh (Real.pi * τ)]

private lemma exp_pi_abs_le_two_cosh (τ : ℝ) :
    Real.exp (Real.pi * |τ|) ≤ 2 * Real.cosh (Real.pi * τ) := by
  have h : 2 * Real.cosh (Real.pi * τ) =
      Real.exp (Real.pi * |τ|) + Real.exp (-(Real.pi * |τ|)) := by
    rcases le_total 0 τ with hτ | hτ
    · rw [abs_of_nonneg hτ, Real.cosh_eq]; ring
    · rw [abs_of_nonpos hτ, mul_neg, neg_neg, Real.cosh_eq]; ring
  linarith [Real.exp_pos (-(Real.pi * |τ|))]

theorem betaZero_le_pi_mul_exp_neg_pi_abs (τ : ℝ) :
    betaZero τ ≤ Real.pi * Real.exp (-(Real.pi * |τ|)) := by
  rw [betaZero_def, Real.exp_neg, ← div_eq_mul_inv]
  refine div_le_div_of_nonneg_left Real.pi_pos.le (Real.exp_pos _) ?_
  linarith [exp_pi_abs_le_two_cosh τ]

theorem integrable_betaZero : Integrable betaZero := by
  refine ((TauCeti.integrable_exp_neg_mul_abs Real.pi_pos).const_mul Real.pi).mono'
    continuous_betaZero.aestronglyMeasurable (ae_of_all volume fun τ ↦ ?_)
  rw [Real.norm_of_nonneg (betaZero_pos τ).le]
  exact betaZero_le_pi_mul_exp_neg_pi_abs τ

private lemma stripPoissonKernel₁_div_le {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 (1 / 2)) (τ : ℝ) :
    Complex.stripPoissonKernel₁ θ τ / θ ≤ Real.pi * Real.exp (-(Real.pi * |τ|)) := by
  have hcos : 0 ≤ Real.cos (Real.pi * θ) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos, hθ.1], by nlinarith [Real.pi_pos, hθ.2]⟩
  have hsin : Real.sin (Real.pi * θ) / θ ≤ Real.pi := by
    rw [div_le_iff₀ hθ.1]; exact Real.sin_le (mul_pos Real.pi_pos hθ.1).le
  have hden : Real.exp (Real.pi * |τ|) ≤
      2 * (Real.cosh (Real.pi * τ) + Real.cos (Real.pi * θ)) := by
    linarith [exp_pi_abs_le_two_cosh τ]
  have hden_pos : 0 < 2 * (Real.cosh (Real.pi * τ) + Real.cos (Real.pi * θ)) :=
    lt_of_lt_of_le (Real.exp_pos _) hden
  rw [Complex.stripPoissonKernel₁_def, div_right_comm, Real.exp_neg, ← div_eq_mul_inv]
  calc Real.sin (Real.pi * θ) / θ / (2 * (Real.cosh (Real.pi * τ) + Real.cos (Real.pi * θ)))
      ≤ Real.pi / (2 * (Real.cosh (Real.pi * τ) + Real.cos (Real.pi * θ))) :=
        div_le_div_of_nonneg_right hsin hden_pos.le
    _ ≤ Real.pi / Real.exp (Real.pi * |τ|) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (Real.exp_pos _) hden

private lemma tendsto_stripPoissonKernel₁_div (τ : ℝ) :
    Tendsto (fun θ : ℝ ↦ Complex.stripPoissonKernel₁ θ τ / θ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (betaZero τ)) := by
  have hd : HasDerivAt (fun θ : ℝ ↦ Real.sin (Real.pi * θ)) Real.pi 0 := by
    simpa using ((hasDerivAt_id 0).const_mul Real.pi).sin
  have hnum : Tendsto (fun θ : ℝ ↦ Real.sin (Real.pi * θ) / θ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 Real.pi) := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hx ↦ ne_of_gt hx
    have h0 := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono 0 hsub)
    refine h0.congr fun θ ↦ ?_
    simp [slope, div_eq_inv_mul]
  have hden : Tendsto (fun θ : ℝ ↦ 2 * (Real.cosh (Real.pi * τ) + Real.cos (Real.pi * θ)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (2 * (Real.cosh (Real.pi * τ) + 1))) := by
    have hcont : Continuous fun θ : ℝ ↦ 2 * (Real.cosh (Real.pi * τ) + Real.cos (Real.pi * θ)) :=
      by fun_prop
    simpa only [mul_zero, Real.cos_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hden_ne : 2 * (Real.cosh (Real.pi * τ) + 1) ≠ 0 := by
    linarith [one_le_cosh (Real.pi * τ)]
  refine (hnum.div hden hden_ne).congr fun θ ↦ ?_
  rw [Complex.stripPoissonKernel₁_def, div_right_comm]
  rfl

private lemma thetaSeq_props :
    let θSeq : ℕ → ℝ := fun k ↦ (k + 3 : ℝ)⁻¹
    (∀ k : ℕ, θSeq k ∈ Set.Ioc 0 (1 / 2)) ∧
      (∀ k : ℕ, θSeq k ∈ Set.Ioo 0 1) ∧
      Tendsto θSeq atTop (nhdsWithin 0 (Set.Ioi 0)) := by
  let θSeq : ℕ → ℝ := fun k ↦ (k + 3 : ℝ)⁻¹
  have hθ_mem : ∀ k : ℕ, θSeq k ∈ Set.Ioc 0 (1 / 2) := fun k ↦
    ⟨inv_pos.mpr (by positivity), inv_le_of_inv_le₀ (by norm_num) (by linarith)⟩
  have hθ_01 : ∀ k : ℕ, θSeq k ∈ Set.Ioo 0 1 := fun k ↦
    ⟨(hθ_mem k).1, (hθ_mem k).2.trans_lt (by norm_num)⟩
  have hθ_lim : Tendsto θSeq atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Eventually.of_forall fun k ↦ (hθ_mem k).1⟩
  exact ⟨hθ_mem, hθ_01, hθ_lim⟩

/-- The limit strip Poisson kernel `betaZero` is a probability density: `∫ τ, betaZero τ = 1`. -/
theorem integral_betaZero : ∫ τ : ℝ, betaZero τ = 1 := by
  let θSeq : ℕ → ℝ := fun k ↦ (k + 3 : ℝ)⁻¹
  obtain ⟨hθ_mem, hθ_01, hθ_lim⟩ := thetaSeq_props
  have hlim : Tendsto (fun k : ℕ ↦ ∫ τ : ℝ, Complex.stripPoissonKernel₁ (θSeq k) τ / θSeq k)
      atTop (𝓝 (∫ τ : ℝ, betaZero τ)) := by
    refine tendsto_integral_of_dominated_convergence (fun τ ↦ Real.pi * Real.exp (-(Real.pi * |τ|)))
      (fun k ↦
        ((Complex.continuous_stripPoissonKernel₁ (hθ_01 k)).div_const _).aestronglyMeasurable)
      ((TauCeti.integrable_exp_neg_mul_abs Real.pi_pos).const_mul Real.pi)
      (fun k ↦ ae_of_all volume fun τ ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (Complex.stripPoissonKernel₁_pos (hθ_01 k) τ).le
          (hθ_mem k).1.le)]
        exact stripPoissonKernel₁_div_le (hθ_mem k) τ)
      (ae_of_all volume fun τ ↦ (tendsto_stripPoissonKernel₁_div τ).comp hθ_lim)
  have hconst : (fun k : ℕ ↦ ∫ τ : ℝ, Complex.stripPoissonKernel₁ (θSeq k) τ / θSeq k) =
      fun _ ↦ 1 := funext fun k ↦ by
    rw [integral_div, Complex.integral_stripPoissonKernel₁ (hθ_01 k), div_self (hθ_mem k).1.ne']
  rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end BetaZeroKernel

/-! ### 2. Convergence of Functional Calculus Norms and Multivariate Theorem 9 -/

section MultivariateInequalities

private lemma continuous_bcirc_tensor {m n p : ℕ} {𝕜 : Type*} [TopologicalSpace 𝕜] :
    Continuous (bcirc : Tensor3 m n p 𝕜 → Matrix (Fin p × Fin m) (Fin p × Fin n) 𝕜) :=
  continuous_matrix fun ⟨k, i⟩ ⟨l, j⟩ ↦
    ((continuous_apply j).comp ((continuous_apply i).comp (continuous_apply (k - l))) :
      Continuous fun C : Tensor3 m n p 𝕜 ↦ C (k - l) i j)

private lemma prod_eigenvalues₀_ofReal_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : M.IsHermitian) :
    ((∏ i, hM.eigenvalues₀ i : ℝ) : ℂ) = M.det := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [Complex.ofReal_prod, Fintype.prod_equiv e _
    (fun q ↦ (hM.eigenvalues₀ (e.symm q) : ℂ)) fun _ ↦ by simp]
  have heig : ∀ q, (hM.eigenvalues q : ℂ) = (hM.eigenvalues₀ (e.symm q) : ℂ) := fun q ↦ by
    have h := hM.eigenvalues_apply_equivOfCardEq (e.symm q)
    change hM.eigenvalues (e (e.symm q)) = _ at h
    rw [Equiv.apply_symm_apply] at h; exact congrArg Complex.ofReal h
  simp_rw [← heig]
  exact hM.det_eq_prod_eigenvalues.symm

private lemma tendsto_unitarilyInvariantSeminorm_cfc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι))
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ioi 0)) (hφ_nn : ∀ x > 0, 0 ≤ φ x)
    {A : ℕ → Matrix ι ι ℂ} (hA : ∀ k, (A k).PosDef)
    {A₀ : Matrix ι ι ℂ} (hA₀ : A₀.PosDef) (hlim : Tendsto A atTop (𝓝 A₀)) :
    Tendsto (fun k ↦ N (cfc φ (A k)).toEuclideanLin) atTop
      (𝓝 (N (cfc φ A₀).toEuclideanLin)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [show ∀ M : Matrix ι ι ℂ, M = 0 from fun _ ↦ Subsingleton.elim _ _]
  obtain ⟨gN, hgN, hNgN⟩ := exists_isSymmetricGauge_card_forall_map_eq N
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let last : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have hlast_pos : 0 < hA₀.isHermitian.eigenvalues₀ last := by
    rw [← hA₀.isHermitian.eigenvalues_apply_equivOfCardEq]; exact hA₀.eigenvalues_pos _
  let δ : ℝ := hA₀.isHermitian.eigenvalues₀ last / 2
  have hδ : 0 < δ := half_pos hlast_pos
  let ψ : ℝ → ℝ := fun x ↦ φ (max x δ)
  have hψ_cont : Continuous ψ :=
    hφ_cont.comp_continuous (continuous_id.max continuous_const) fun x ↦
      lt_of_lt_of_le hδ (le_max_right x δ)
  have hψ_nn : ∀ x : ℝ, 0 ≤ ψ x := fun x ↦ hφ_nn _ (lt_of_lt_of_le hδ (le_max_right x δ))
  have hcfc_cont : Continuous fun M : {M : Matrix ι ι ℂ // M.IsHermitian} ↦ cfc ψ M.1 :=
    (TauCeti.continuousOn_matrix_cfc hψ_cont).comp_continuous continuous_subtype_val fun M ↦ M.2
  have hcfc_sub : Continuous fun M : {M : Matrix ι ι ℂ // M.IsHermitian} ↦
      (⟨cfc ψ M.1, isHermitian_cfc ψ M.1⟩ : {A : Matrix ι ι ℂ // A.IsHermitian}) :=
    hcfc_cont.subtype_mk fun M ↦ isHermitian_cfc ψ M.1
  have heig_cont : Continuous fun M : {M : Matrix ι ι ℂ // M.IsHermitian} ↦
      N (cfc ψ M.1).toEuclideanLin := by
    have hfn : (fun M : {M : Matrix ι ι ℂ // M.IsHermitian} ↦ N (cfc ψ M.1).toEuclideanLin) =
        fun M ↦ gN (isHermitian_cfc ψ M.1).eigenvalues₀ := by
      ext M
      have hpsd : (cfc ψ M.1).PosSemidef := Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ hψ_nn t
      rw [hNgN]
      congr 1; ext i
      exact Matrix.singularValues_toEuclideanLin_of_posSemidef hpsd i
    rw [hfn]
    exact (seminorm_fin_continuous gN).comp (Matrix.continuous_eigenvalues₀.comp hcfc_sub)
  have hlim_herm : Tendsto (fun k ↦ (⟨A k, (hA k).isHermitian⟩ : {M // M.IsHermitian}))
      atTop (𝓝 ⟨A₀, hA₀.isHermitian⟩) :=
    tendsto_subtype_rng.mpr hlim
  have hlim_ψ := (heig_cont.tendsto ⟨A₀, hA₀.isHermitian⟩).comp hlim_herm
  have heq₀ : cfc ψ A₀ = cfc φ A₀ := cfc_congr fun t ht ↦ by
    rw [hA₀.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
    rcases ht with ⟨q, rfl⟩
    have hq_eq : hA₀.isHermitian.eigenvalues q =
        hA₀.isHermitian.eigenvalues₀ (e.symm q) := by
      have h := hA₀.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm q)
      change hA₀.isHermitian.eigenvalues (e (e.symm q)) = _ at h
      rwa [Equiv.apply_symm_apply] at h
    rw [hq_eq]
    have hle : δ ≤ hA₀.isHermitian.eigenvalues₀ (e.symm q) :=
      (half_le_self hlast_pos.le).trans
        (hA₀.isHermitian.eigenvalues₀_antitone
          (Fin.le_def.mpr (Nat.le_sub_one_of_lt (e.symm q).isLt)))
    simp [ψ, max_eq_left hle]
  have hev : ∀ᶠ k in atTop, N (cfc ψ (A k)).toEuclideanLin = N (cfc φ (A k)).toEuclideanLin := by
    let hcont_last : {M : Matrix ι ι ℂ // M.IsHermitian} → ℝ :=
      fun M ↦ M.2.eigenvalues₀ last
    have hcont_last_c : Continuous hcont_last :=
      (continuous_apply last).comp Matrix.continuous_eigenvalues₀
    have heig_lim := (hcont_last_c.tendsto ⟨A₀, hA₀.isHermitian⟩).comp hlim_herm
    dsimp only [Function.comp_def, hcont_last] at heig_lim
    have hge := (tendsto_order.mp heig_lim).1 δ (half_lt_self hlast_pos)
    refine hge.mono fun k hk ↦ ?_
    congr 2
    exact cfc_congr fun t ht ↦ by
      rw [(hA k).isHermitian.spectrum_real_eq_range_eigenvalues] at ht
      rcases ht with ⟨q, rfl⟩
      have hq_eq : (hA k).isHermitian.eigenvalues q =
          (hA k).isHermitian.eigenvalues₀ (e.symm q) := by
        have h := (hA k).isHermitian.eigenvalues_apply_equivOfCardEq (e.symm q)
        change (hA k).isHermitian.eigenvalues (e (e.symm q)) = _ at h
        rwa [Equiv.apply_symm_apply] at h
      rw [hq_eq]
      have hle : δ ≤ (hA k).isHermitian.eigenvalues₀ (e.symm q) :=
        hk.le.trans ((hA k).isHermitian.eigenvalues₀_antitone
          (Fin.le_def.mpr (Nat.le_sub_one_of_lt (e.symm q).isLt)))
      simp [ψ, max_eq_left hle]
  rw [← heq₀]
  exact hlim_ψ.congr' hev

private lemma isProbabilityMeasure_withDensity_stripPoisson {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    IsProbabilityMeasure
      (volume.withDensity fun τ ↦ ENNReal.ofReal (Complex.stripPoissonKernel₁ θ τ / θ)) := by
  let pθ : ℝ → ℝ := fun τ ↦ Complex.stripPoissonKernel₁ θ τ / θ
  have hpθ_nn : ∀ τ, 0 ≤ pθ τ := fun τ ↦
    div_nonneg (Complex.stripPoissonKernel₁_pos hθ τ).le hθ.1.le
  have hpθ_int : Integrable pθ := (Complex.integrable_stripPoissonKernel₁ hθ).div_const θ
  have hpθ_mass : ∫ τ, pθ τ = 1 := by
    dsimp only [pθ]; rw [integral_div, Complex.integral_stripPoissonKernel₁ hθ, div_self hθ.1.ne']
  refine isProbabilityMeasure_iff.mpr ?_
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hpθ_int (ae_of_all volume hpθ_nn),
    hpθ_mass, ENNReal.ofReal_one]

private lemma strip_logMaj_step_geom {m p : ℕ} [NeZero p] {n : ℕ}
    {C : Fin n → Tensor3 m m p ℝ} (hC : ∀ i, IsTPD (C i))
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ
      (EuclideanSpace ℂ (Fin p × Fin m)) (EuclideanSpace ℂ (Fin p × Fin m)))
    {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun x ↦ Real.log (f (Real.exp x))))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    let H : ℂ → Tensor3 m m p ℂ := fun z ↦ tFinProd fun i ↦ tCpow (C i) z
    let Cθ : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := (CFC.abs (bcirc (H (θ : ℂ)))) ^ θ⁻¹
    let D : ℝ → Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := fun τ ↦
      CFC.abs (bcirc (H (1 + (τ : ℂ) * Complex.I)))
    N (cfc f Cθ).toEuclideanLin ≤
      Real.exp (∫ τ : ℝ, Real.log (N (cfc f (D τ)).toEuclideanLin) *
        (Complex.stripPoissonKernel₁ θ τ / θ)) := by
  intro H Cθ D
  obtain ⟨hCθ_all, hD_pd, hD_cont, ε, B, hε, hD_lo, hD_bdd⟩ :=
    strip_tFinProd_tCpow_abs_props C
  have hCθ_pd : Cθ.PosDef := hCθ_all θ
  let pθ : ℝ → ℝ := fun τ ↦ Complex.stripPoissonKernel₁ θ τ / θ
  let ν : Measure ℝ := volume.withDensity fun τ ↦ ENNReal.ofReal (pθ τ)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_withDensity_stripPoisson hθ
  have hpθ_nn : 0 ≤ᵐ[volume] pθ := ae_of_all volume fun τ ↦
    div_nonneg (Complex.stripPoissonKernel₁_pos hθ τ).le hθ.1.le
  have hpθ_meas : AEMeasurable pθ volume :=
    ((Complex.continuous_stripPoissonKernel₁ hθ).div_const θ).measurable.aemeasurable
  have hm := isLogMajorizedBy_abs_tFinProd_tCpow_strip hC hθ
  dsimp only at hm
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p × Fin m)))
  let y : Fin (Fintype.card (Fin p × Fin m)) → ℝ := fun i ↦
    Real.exp (∫ τ, Real.log ((hD_pd τ).isHermitian.eigenvalues₀ i) ∂ν)
  have hy_eq : y = fun i ↦
      Real.exp (∫ τ : ℝ, Real.log ((hD_pd τ).isHermitian.eigenvalues₀ i) * pθ τ) := by
    ext i; dsimp only [y]; congr 1
    refine (TauCeti.Probability.integral_withDensity_ofReal hpθ_meas hpθ_nn
      (fun τ ↦ Real.log ((hD_pd τ).isHermitian.eigenvalues₀ i))).trans ?_
    refine integral_congr_ae (ae_of_all volume fun τ ↦ ?_)
    dsimp only; rw [smul_eq_mul, mul_comm]
  let Bdiag : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ :=
    Matrix.diagonal fun q ↦ (y (e.symm q) : ℂ)
  have hBdiag_eq : Bdiag = Matrix.diagonal fun q ↦
      (Real.exp (∫ τ : ℝ, Real.log ((Matrix.isHermitian_abs (bcirc (H (1 +
        (τ : ℂ) * Complex.I)))).eigenvalues₀ (e.symm q)) * pθ τ) : ℂ) := by
    dsimp only [Bdiag]; rw [hy_eq]
  rw [← hBdiag_eq] at hm
  obtain ⟨_, hB_pd, hmaj, hdet_eq⟩ := Matrix.isLogMajorizedBy_iff.mp hm
  have hy_anti : Antitone y := by
    rw [hy_eq]
    intro i j hij
    have hint : ∀ k, Integrable (fun τ : ℝ ↦
        Real.log ((hD_pd τ).isHermitian.eigenvalues₀ k) * pθ τ) := fun k ↦ by
      have hpθ_int : Integrable pθ := (Complex.integrable_stripPoissonKernel₁ hθ).div_const θ
      have hpos : ∀ τ, 0 < (hD_pd τ).isHermitian.eigenvalues₀ k := fun τ ↦
        lt_of_lt_of_le hε (hD_lo τ k)
      have hhi : ∀ τ, (hD_pd τ).isHermitian.eigenvalues₀ k ≤ max B ε := fun τ ↦
        (((le_abs_self _).trans (abs_eigenvalues₀_le_norm (hD_pd τ).isHermitian k)).trans
          (hD_bdd τ)).trans (le_max_left B ε)
      let Mbd := max |Real.log ε| |Real.log (max B ε)|
      have hD_sub : Continuous fun τ : ℝ ↦ (⟨D τ, (hD_pd τ).isHermitian⟩ :
          {A : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ // A.IsHermitian}) :=
        hD_cont.subtype_mk fun τ ↦ (hD_pd τ).isHermitian
      refine (hpθ_int.const_mul Mbd).mono'
        (((continuous_apply k).comp (Matrix.continuous_eigenvalues₀.comp hD_sub)).log
          (fun τ ↦ (hpos τ).ne') |>.mul
          ((Complex.continuous_stripPoissonKernel₁ hθ).div_const θ)).aestronglyMeasurable
        (ae_of_all volume fun τ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (Complex.stripPoissonKernel₁_pos hθ τ).le hθ.1.le)]
      refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩)
        (div_nonneg (Complex.stripPoissonKernel₁_pos hθ τ).le hθ.1.le)
      · linarith [Real.log_le_log hε (hD_lo τ k), neg_abs_le (Real.log ε),
          le_max_left |Real.log ε| |Real.log (max B ε)|]
      · linarith [Real.log_le_log (hpos τ) (hhi τ), le_abs_self (Real.log (max B ε)),
          le_max_right |Real.log ε| |Real.log (max B ε)|]
    refine Real.exp_le_exp.mpr (integral_mono (hint j) (hint i) fun τ ↦ ?_)
    exact mul_le_mul_of_nonneg_right
      (Real.log_le_log (lt_of_lt_of_le hε (hD_lo τ j))
        ((hD_pd τ).isHermitian.eigenvalues₀_antitone hij))
      (div_nonneg (Complex.stripPoissonKernel₁_pos hθ τ).le hθ.1.le)
  have hB_eig := eigenvalues₀_diagonal_complex_antitone y hy_anti hB_pd.isHermitian
  rw [hB_eig] at hmaj
  have hprod_eq : ∏ i, hCθ_pd.isHermitian.eigenvalues₀ i = ∏ i, y i := by
    apply Complex.ofReal_injective
    rw [prod_eigenvalues₀_ofReal_eq_det Cθ hCθ_pd.isHermitian, hdet_eq,
      ← prod_eigenvalues₀_ofReal_eq_det Bdiag hB_pd.isHermitian, hB_eig]
  have hstep := logMajorization_integral_posDef_imp_geom hCθ_pd hD_pd
    hD_cont.measurable.aemeasurable hε hD_lo hD_bdd ⟨hmaj, hprod_eq⟩ N hf_pos hf_conv
  dsimp only [ν] at hstep
  rw [TauCeti.Probability.integral_withDensity_ofReal hpθ_meas hpθ_nn] at hstep
  refine hstep.trans_eq ?_
  congr 1; refine integral_congr_ae (ae_of_all volume fun τ ↦ ?_)
  dsimp only [pθ, D, H]; rw [smul_eq_mul, mul_comm]

private lemma strip_logMaj_step_arith {m p : ℕ} [NeZero p] {n : ℕ}
    {C : Fin n → Tensor3 m m p ℝ} (hC : ∀ i, IsTPD (C i))
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ
      (EuclideanSpace ℂ (Fin p × Fin m)) (EuclideanSpace ℂ (Fin p × Fin m)))
    {g : ℝ → ℝ} (hg_nn : ∀ x > 0, 0 ≤ g x)
    (hg_conv : ConvexOn ℝ Set.univ (fun x ↦ g (Real.exp x)))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    let H : ℂ → Tensor3 m m p ℂ := fun z ↦ tFinProd fun i ↦ tCpow (C i) z
    let Cθ : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := (CFC.abs (bcirc (H (θ : ℂ)))) ^ θ⁻¹
    let D : ℝ → Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := fun τ ↦
      CFC.abs (bcirc (H (1 + (τ : ℂ) * Complex.I)))
    N (cfc g Cθ).toEuclideanLin ≤
      ∫ τ : ℝ, N (cfc g (D τ)).toEuclideanLin * (Complex.stripPoissonKernel₁ θ τ / θ) := by
  intro H Cθ D
  obtain ⟨hCθ_all, hD_pd, hD_cont, ε, B, hε, hD_lo, hD_bdd⟩ :=
    strip_tFinProd_tCpow_abs_props C
  have hCθ_pd : Cθ.PosDef := hCθ_all θ
  let pθ : ℝ → ℝ := fun τ ↦ Complex.stripPoissonKernel₁ θ τ / θ
  let ν : Measure ℝ := volume.withDensity fun τ ↦ ENNReal.ofReal (pθ τ)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_withDensity_stripPoisson hθ
  have hpθ_nn : 0 ≤ᵐ[volume] pθ := ae_of_all volume fun τ ↦
    div_nonneg (Complex.stripPoissonKernel₁_pos hθ τ).le hθ.1.le
  have hpθ_meas : AEMeasurable pθ volume :=
    ((Complex.continuous_stripPoissonKernel₁ hθ).div_const θ).measurable.aemeasurable
  have hm := isLogMajorizedBy_abs_tFinProd_tCpow_strip hC hθ
  dsimp only at hm
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p × Fin m)))
  let y : Fin (Fintype.card (Fin p × Fin m)) → ℝ := fun i ↦
    Real.exp (∫ τ, Real.log ((hD_pd τ).isHermitian.eigenvalues₀ i) ∂ν)
  have hy_eq : y = fun i ↦
      Real.exp (∫ τ : ℝ, Real.log ((hD_pd τ).isHermitian.eigenvalues₀ i) * pθ τ) := by
    ext i; dsimp only [y]; congr 1
    refine (TauCeti.Probability.integral_withDensity_ofReal hpθ_meas hpθ_nn
      (fun τ ↦ Real.log ((hD_pd τ).isHermitian.eigenvalues₀ i))).trans ?_
    refine integral_congr_ae (ae_of_all volume fun τ ↦ ?_)
    dsimp only; rw [smul_eq_mul, mul_comm]
  let Bdiag : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ :=
    Matrix.diagonal fun q ↦ (y (e.symm q) : ℂ)
  have hBdiag_eq : Bdiag = Matrix.diagonal fun q ↦
      (Real.exp (∫ τ : ℝ, Real.log ((Matrix.isHermitian_abs (bcirc (H (1 +
        (τ : ℂ) * Complex.I)))).eigenvalues₀ (e.symm q)) * pθ τ) : ℂ) := by
    dsimp only [Bdiag]; rw [hy_eq]
  rw [← hBdiag_eq] at hm
  obtain ⟨_, hB_pd, hmaj, hdet_eq⟩ := Matrix.isLogMajorizedBy_iff.mp hm
  have hy_anti : Antitone y := by
    rw [hy_eq]
    intro i j hij
    have hint : ∀ k, Integrable (fun τ : ℝ ↦
        Real.log ((hD_pd τ).isHermitian.eigenvalues₀ k) * pθ τ) := fun k ↦ by
      have hpθ_int : Integrable pθ := (Complex.integrable_stripPoissonKernel₁ hθ).div_const θ
      have hpos : ∀ τ, 0 < (hD_pd τ).isHermitian.eigenvalues₀ k := fun τ ↦
        lt_of_lt_of_le hε (hD_lo τ k)
      have hhi : ∀ τ, (hD_pd τ).isHermitian.eigenvalues₀ k ≤ max B ε := fun τ ↦
        (((le_abs_self _).trans (abs_eigenvalues₀_le_norm (hD_pd τ).isHermitian k)).trans
          (hD_bdd τ)).trans (le_max_left B ε)
      let Mbd := max |Real.log ε| |Real.log (max B ε)|
      have hD_sub : Continuous fun τ : ℝ ↦ (⟨D τ, (hD_pd τ).isHermitian⟩ :
          {A : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ // A.IsHermitian}) :=
        hD_cont.subtype_mk fun τ ↦ (hD_pd τ).isHermitian
      refine (hpθ_int.const_mul Mbd).mono'
        (((continuous_apply k).comp (Matrix.continuous_eigenvalues₀.comp hD_sub)).log
          (fun τ ↦ (hpos τ).ne') |>.mul
          ((Complex.continuous_stripPoissonKernel₁ hθ).div_const θ)).aestronglyMeasurable
        (ae_of_all volume fun τ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (Complex.stripPoissonKernel₁_pos hθ τ).le hθ.1.le)]
      refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩)
        (div_nonneg (Complex.stripPoissonKernel₁_pos hθ τ).le hθ.1.le)
      · linarith [Real.log_le_log hε (hD_lo τ k), neg_abs_le (Real.log ε),
          le_max_left |Real.log ε| |Real.log (max B ε)|]
      · linarith [Real.log_le_log (hpos τ) (hhi τ), le_abs_self (Real.log (max B ε)),
          le_max_right |Real.log ε| |Real.log (max B ε)|]
    refine Real.exp_le_exp.mpr (integral_mono (hint j) (hint i) fun τ ↦ ?_)
    exact mul_le_mul_of_nonneg_right
      (Real.log_le_log (lt_of_lt_of_le hε (hD_lo τ j))
        ((hD_pd τ).isHermitian.eigenvalues₀_antitone hij))
      (div_nonneg (Complex.stripPoissonKernel₁_pos hθ τ).le hθ.1.le)
  have hB_eig := eigenvalues₀_diagonal_complex_antitone y hy_anti hB_pd.isHermitian
  rw [hB_eig] at hmaj
  have hprod_eq : ∏ i, hCθ_pd.isHermitian.eigenvalues₀ i = ∏ i, y i := by
    apply Complex.ofReal_injective
    rw [prod_eigenvalues₀_ofReal_eq_det Cθ hCθ_pd.isHermitian, hdet_eq,
      ← prod_eigenvalues₀_ofReal_eq_det Bdiag hB_pd.isHermitian, hB_eig]
  have hstep := logMajorization_integral_posDef_imp_arith hCθ_pd hD_pd
    hD_cont.measurable.aemeasurable hε hD_lo hD_bdd ⟨hmaj, hprod_eq⟩ N hg_nn hg_conv
  dsimp only [ν] at hstep
  rw [TauCeti.Probability.integral_withDensity_ofReal hpθ_meas hpθ_nn] at hstep
  refine hstep.trans_eq ?_
  refine integral_congr_ae (ae_of_all volume fun τ ↦ ?_)
  dsimp only [pθ, D, H]; rw [smul_eq_mul, mul_comm]

private lemma isTSymm_sum {ι : Type*} {m p : ℕ} [NeZero p] {s : Finset ι}
    {f : ι → Tensor3 m m p ℝ} (hf : ∀ i ∈ s, IsTSymm (f i)) :
    IsTSymm (∑ i ∈ s, f i) := by
  rw [isTSymm_iff_bcirc_isSymm]
  have hbc : bcirc (∑ i ∈ s, f i) = ∑ i ∈ s, bcirc (f i) := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [bcirc_apply, Matrix.sum_apply, Finset.sum_apply]
  rw [hbc, Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (isTSymm_iff_bcirc_isSymm _).mp (hf i hi)

/-- Matrix-level geometric-mean part of **Theorem 9** (`\label{thm:Multivaraite Tensor Norm
Inequalities}`, Eq. 1351) via `bcirc`. -/
theorem matrix_tMultivariate_norm_ineq_geom {m p : ℕ} [NeZero p] {n : ℕ}
    {C : Fin n → Tensor3 m m p ℝ} (hC : ∀ i, IsTPD (C i))
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ
      (EuclideanSpace ℂ (Fin p × Fin m)) (EuclideanSpace ℂ (Fin p × Fin m)))
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_pos : ∀ x > 0, 0 < f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun x ↦ Real.log (f (Real.exp x)))) :
    let H : ℂ → Tensor3 m m p ℂ := fun z ↦ tFinProd fun i ↦ tCpow (C i) z
    let C₀ : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ :=
      bcirc (tToComplex (tExp (∑ i, tLog (C i))))
    let D : ℝ → Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := fun τ ↦
      CFC.abs (bcirc (H (1 + (τ : ℂ) * Complex.I)))
    N (cfc f C₀).toEuclideanLin ≤
      Real.exp (∫ τ : ℝ, Real.log (N (cfc f (D τ)).toEuclideanLin) * betaZero τ) := by
  intro H C₀ D
  by_cases hN_nz : ∃ A : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ, N A.toEuclideanLin ≠ 0
  · obtain ⟨hCθ_all, hD_pd, hD_cont, ε, B, hε, hD_lo, hD_bdd⟩ :=
      strip_tFinProd_tCpow_abs_props C
    obtain ⟨gN, hgN, hNgN⟩ := exists_isSymmetricGauge_card_forall_map_eq N
    have hgnz : ∃ j₀ : Fin (Fintype.card (Fin p × Fin m)), gN (Pi.single j₀ 1) ≠ 0 := by
      by_contra h0; push Not at h0; obtain ⟨A, hA⟩ := hN_nz; rw [hNgN A] at hA
      exact hA (g_eq_zero gN h0 _)
    obtain ⟨j₀, hj₀⟩ := hgnz
    have hm_ne : Nonempty (Fin p × Fin m) :=
      Fintype.card_pos_iff.mp (Fin.pos j₀)
    have hcard_pos : 0 < Fintype.card (Fin p × Fin m) := Fintype.card_pos
    let c₀ : ℝ := gN (Pi.single ⟨0, hcard_pos⟩ 1)
    have hc₀ : 0 < c₀ := g_single_pos gN hgN hj₀ ⟨0, hcard_pos⟩
    let B' : ℝ := max B ε
    have hεB : ε ≤ B' := le_max_right B ε
    have hIcc_pos : ∀ x ∈ Set.Icc ε B', 0 < x := fun x hx ↦ lt_of_lt_of_le hε hx.1
    have hIcc_ne : (Set.Icc ε B').Nonempty := ⟨ε, le_rfl, hεB⟩
    obtain ⟨x_min, hx_min, hf_min⟩ :=
      isCompact_Icc.exists_isMinOn hIcc_ne (hf_cont.mono fun x hx ↦ hIcc_pos x hx)
    obtain ⟨x_max, hx_max, hf_max⟩ :=
      isCompact_Icc.exists_isMaxOn hIcc_ne (hf_cont.mono fun x hx ↦ hIcc_pos x hx)
    have hf_min_pos : 0 < f x_min := hf_pos x_min (hIcc_pos x_min hx_min)
    let Cg : ℝ := ∑ i : Fin (Fintype.card (Fin p × Fin m)), gN (Pi.single i 1)
    have hD_eval : ∀ τ, N (cfc f (D τ)).toEuclideanLin =
        gN (fun i ↦ f ((hD_pd τ).isHermitian.eigenvalues₀ i)) := fun τ ↦
      unitarilyInvariantSeminorm_cfc_eq_gauge N hgN hNgN (hD_pd τ).isHermitian
        (fun t ht ↦ (hf_pos t (spec_pos (hD_pd τ) ht)).le)
    have hD_eig_mem : ∀ τ i, (hD_pd τ).isHermitian.eigenvalues₀ i ∈ Set.Icc ε B' := fun τ i ↦
      ⟨hD_lo τ i,
       (((le_abs_self _).trans (abs_eigenvalues₀_le_norm (hD_pd τ).isHermitian i)).trans
         (hD_bdd τ)).trans (le_max_left B ε)⟩
    have hN_lo : ∀ τ, f x_min * c₀ ≤ N (cfc f (D τ)).toEuclideanLin := fun τ ↦ by
      rw [hD_eval τ]
      have h1 := g_coord_le gN hgN (fun i ↦ f ((hD_pd τ).isHermitian.eigenvalues₀ i)) ⟨0, hcard_pos⟩
      have hf_ge : f x_min ≤ |f ((hD_pd τ).isHermitian.eigenvalues₀ ⟨0, hcard_pos⟩)| := by
        rw [abs_of_pos (hf_pos _ (hIcc_pos _ (hD_eig_mem τ ⟨0, hcard_pos⟩)))]
        exact hf_min (hD_eig_mem τ ⟨0, hcard_pos⟩)
      exact (mul_le_mul_of_nonneg_right hf_ge hc₀.le).trans h1
    have hN_hi : ∀ τ, N (cfc f (D τ)).toEuclideanLin ≤ f x_max * Cg := fun τ ↦ by
      rw [hD_eval τ]
      have hvec : (fun i ↦ f ((hD_pd τ).isHermitian.eigenvalues₀ i)) =
          ∑ i : Fin (Fintype.card (Fin p × Fin m)),
            f ((hD_pd τ).isHermitian.eigenvalues₀ i) • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have htri : gN (∑ i : Fin (Fintype.card (Fin p × Fin m)),
            f ((hD_pd τ).isHermitian.eigenvalues₀ i) • Pi.single i (1 : ℝ)) ≤
          ∑ i : Fin (Fintype.card (Fin p × Fin m)),
            gN (f ((hD_pd τ).isHermitian.eigenvalues₀ i) • Pi.single i (1 : ℝ)) := by
        classical
        induction Finset.univ (α := Fin (Fintype.card (Fin p × Fin m))) using
            Finset.induction_on with
        | empty => simp [map_zero]
        | @insert i S hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi]
            exact (map_add_le_add gN _ _).trans (add_le_add le_rfl ih)
      calc gN (fun i ↦ f ((hD_pd τ).isHermitian.eigenvalues₀ i))
          = gN (∑ i, f ((hD_pd τ).isHermitian.eigenvalues₀ i) • Pi.single i (1 : ℝ)) :=
              congrArg gN hvec
        _ ≤ ∑ i, gN (f ((hD_pd τ).isHermitian.eigenvalues₀ i) • Pi.single i (1 : ℝ)) := htri
        _ = ∑ i, f ((hD_pd τ).isHermitian.eigenvalues₀ i) * gN (Pi.single i 1) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul_eq_mul, Real.norm_of_nonneg
                (hf_pos _ (hIcc_pos _ (hD_eig_mem τ i))).le]
        _ ≤ ∑ i, f x_max * gN (Pi.single i 1) :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_right (hf_max (hD_eig_mem τ i)) (apply_nonneg gN _)
        _ = f x_max * Cg := by simp only [Cg, ← Finset.mul_sum]
    have hD_sub : Continuous fun τ : ℝ ↦ (⟨D τ, (hD_pd τ).isHermitian⟩ :
        {A : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ // A.IsHermitian}) :=
      hD_cont.subtype_mk fun τ ↦ (hD_pd τ).isHermitian
    have hN_cont : Continuous fun τ : ℝ ↦ N (cfc f (D τ)).toEuclideanLin := by
      have hfn : (fun τ : ℝ ↦ N (cfc f (D τ)).toEuclideanLin) =
          fun τ ↦ gN (fun i ↦ f ((hD_pd τ).isHermitian.eigenvalues₀ i)) := funext hD_eval
      rw [hfn]
      refine (seminorm_fin_continuous gN).comp (continuous_pi fun i ↦ ?_)
      exact hf_cont.comp_continuous ((continuous_apply i).comp
        (Matrix.continuous_eigenvalues₀.comp hD_sub))
        fun τ ↦ hIcc_pos _ (hD_eig_mem τ i)
    have hlog_cont : Continuous fun τ : ℝ ↦ Real.log (N (cfc f (D τ)).toEuclideanLin) :=
      hN_cont.log fun τ ↦ (lt_of_lt_of_le (mul_pos hf_min_pos hc₀) (hN_lo τ)).ne'
    let Mlog : ℝ := max |Real.log (f x_min * c₀)| |Real.log (f x_max * Cg)|
    have hlog_bd : ∀ τ, |Real.log (N (cfc f (D τ)).toEuclideanLin)| ≤ Mlog := fun τ ↦ by
      have hpos_lo := mul_pos hf_min_pos hc₀
      have h1 : Real.log (f x_min * c₀) ≤ Real.log (N (cfc f (D τ)).toEuclideanLin) :=
        Real.log_le_log hpos_lo (hN_lo τ)
      have h2 : Real.log (N (cfc f (D τ)).toEuclideanLin) ≤ Real.log (f x_max * Cg) :=
        Real.log_le_log (lt_of_lt_of_le hpos_lo (hN_lo τ)) (hN_hi τ)
      exact abs_le.mpr
        ⟨by linarith [neg_abs_le (Real.log (f x_min * c₀)),
            le_max_left |Real.log (f x_min * c₀)| |Real.log (f x_max * Cg)|],
         by linarith [le_abs_self (Real.log (f x_max * Cg)),
            le_max_right |Real.log (f x_min * c₀)| |Real.log (f x_max * Cg)|]⟩
    let θSeq : ℕ → ℝ := fun k ↦ (k + 3 : ℝ)⁻¹
    obtain ⟨hθ_mem, hθ_01, hθ_lim⟩ := thetaSeq_props
    let CSeq : ℕ → Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := fun k ↦
      (CFC.abs (bcirc (H (θSeq k : ℂ)))) ^ (θSeq k)⁻¹
    have hC₀_pd : C₀.PosDef := by
      have hsym : IsTSymm (∑ i, tLog (C i)) := isTSymm_sum fun i _ ↦ by
        rw [isTSymm_iff_bcirc_isSymm, bcirc_tLog]
        exact (isHermitian_cfc Real.log (bcirc (C i))).isSymm
      have hexp_tpd : IsTPD (tExp (∑ i, tLog (C i))) := by
        rw [isTPD_iff_bcirc_posDef, bcirc_tExp]
        exact Matrix.IsHermitian.posDef_exp
          (Matrix.isHermitian_iff_isSymm.mpr ((isTSymm_iff_bcirc_isSymm _).mp hsym))
      exact (isTPD_iff_bcirc_toComplex_posDef _).mp hexp_tpd
    have hCSeq_lim : Tendsto CSeq atTop (𝓝 C₀) := by
      have ht := tendsto_tRpow_tAbs_tFinProd_tCpow hC
      have hb : Tendsto
          (fun θ : ℝ ↦ bcirc (tRpow (tAbs (tFinProd fun i ↦ tCpow (C i) (θ : ℂ))) θ⁻¹))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 C₀) :=
        ((continuous_bcirc_tensor (m := m) (n := m) (p := p) (𝕜 := ℂ)).tendsto _).comp ht
      refine (hb.comp hθ_lim).congr fun k ↦ ?_
      dsimp only [Function.comp_def, CSeq, H, θSeq]
      rw [bcirc_tRpow, bcirc_tAbs]
    have hLHS_lim : Tendsto (fun k ↦ N (cfc f (CSeq k)).toEuclideanLin) atTop
        (𝓝 (N (cfc f C₀).toEuclideanLin)) :=
      tendsto_unitarilyInvariantSeminorm_cfc N hf_cont (fun x hx ↦ (hf_pos x hx).le)
        (fun k ↦ hCθ_all (θSeq k)) hC₀_pd hCSeq_lim
    have hRHS_int_lim : Tendsto
        (fun k ↦ ∫ τ : ℝ, Real.log (N (cfc f (D τ)).toEuclideanLin) *
          (Complex.stripPoissonKernel₁ (θSeq k) τ / θSeq k))
        atTop (𝓝 (∫ τ : ℝ, Real.log (N (cfc f (D τ)).toEuclideanLin) * betaZero τ)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun τ ↦ Mlog * (Real.pi * Real.exp (-(Real.pi * |τ|))))
        (fun k ↦ (hlog_cont.mul ((Complex.continuous_stripPoissonKernel₁ (hθ_01 k)).div_const
          _)).aestronglyMeasurable)
        (((TauCeti.integrable_exp_neg_mul_abs Real.pi_pos).const_mul Real.pi).const_mul Mlog)
        (fun k ↦ ae_of_all volume fun τ ↦ ?_)
        (ae_of_all volume fun τ ↦
          tendsto_const_nhds.mul ((tendsto_stripPoissonKernel₁_div τ).comp hθ_lim))
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (Complex.stripPoissonKernel₁_pos (hθ_01 k) τ).le
          (hθ_mem k).1.le)]
      exact mul_le_mul (hlog_bd τ) (stripPoissonKernel₁_div_le (hθ_mem k) τ)
        (div_nonneg (Complex.stripPoissonKernel₁_pos (hθ_01 k) τ).le (hθ_mem k).1.le)
        (le_trans (abs_nonneg _) (hlog_bd τ))
    have hRHS_lim : Tendsto
        (fun k ↦ Real.exp (∫ τ : ℝ, Real.log (N (cfc f (D τ)).toEuclideanLin) *
          (Complex.stripPoissonKernel₁ (θSeq k) τ / θSeq k)))
        atTop (𝓝 (Real.exp (∫ τ : ℝ, Real.log (N (cfc f (D τ)).toEuclideanLin) * betaZero τ))) :=
      (Real.continuous_exp.tendsto _).comp hRHS_int_lim
    exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim
      (Eventually.of_forall fun k ↦ strip_logMaj_step_geom hC N hf_pos hf_conv (hθ_01 k))
  · push Not at hN_nz
    rw [hN_nz (cfc f C₀)]
    exact (Real.exp_pos _).le

/-- Matrix-level arithmetic-mean part of **Theorem 9** (`\label{thm:Multivaraite Tensor Norm
Inequalities}`, Eq. 1359) via `bcirc`. -/
theorem matrix_tMultivariate_norm_ineq_arith {m p : ℕ} [NeZero p] {n : ℕ}
    {C : Fin n → Tensor3 m m p ℝ} (hC : ∀ i, IsTPD (C i))
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ
      (EuclideanSpace ℂ (Fin p × Fin m)) (EuclideanSpace ℂ (Fin p × Fin m)))
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ioi 0)) (hg_nn : ∀ x > 0, 0 ≤ g x)
    (hg_conv : ConvexOn ℝ Set.univ (fun x ↦ g (Real.exp x))) :
    let H : ℂ → Tensor3 m m p ℂ := fun z ↦ tFinProd fun i ↦ tCpow (C i) z
    let C₀ : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ :=
      bcirc (tToComplex (tExp (∑ i, tLog (C i))))
    let D : ℝ → Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := fun τ ↦
      CFC.abs (bcirc (H (1 + (τ : ℂ) * Complex.I)))
    N (cfc g C₀).toEuclideanLin ≤
      ∫ τ : ℝ, N (cfc g (D τ)).toEuclideanLin * betaZero τ := by
  intro H C₀ D
  by_cases hN_nz : ∃ A : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ, N A.toEuclideanLin ≠ 0
  · obtain ⟨hCθ_all, hD_pd, hD_cont, ε, B, hε, hD_lo, hD_bdd⟩ :=
      strip_tFinProd_tCpow_abs_props C
    obtain ⟨gN, hgN, hNgN⟩ := exists_isSymmetricGauge_card_forall_map_eq N
    let B' : ℝ := max B ε
    have hIcc_pos : ∀ x ∈ Set.Icc ε B', 0 < x := fun x hx ↦ lt_of_lt_of_le hε hx.1
    obtain ⟨x_max, hx_max, hg_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨ε, le_rfl, le_max_right B ε⟩
        (hg_cont.mono fun x hx ↦ hIcc_pos x hx)
    let Cg : ℝ := ∑ i : Fin (Fintype.card (Fin p × Fin m)), gN (Pi.single i 1)
    have hD_eval : ∀ τ, N (cfc g (D τ)).toEuclideanLin =
        gN (fun i ↦ g ((hD_pd τ).isHermitian.eigenvalues₀ i)) := fun τ ↦
      unitarilyInvariantSeminorm_cfc_eq_gauge N hgN hNgN (hD_pd τ).isHermitian
        (fun t ht ↦ hg_nn t (spec_pos (hD_pd τ) ht))
    have hD_eig_mem : ∀ τ i, (hD_pd τ).isHermitian.eigenvalues₀ i ∈ Set.Icc ε B' := fun τ i ↦
      ⟨hD_lo τ i,
       (((le_abs_self _).trans (abs_eigenvalues₀_le_norm (hD_pd τ).isHermitian i)).trans
         (hD_bdd τ)).trans (le_max_left B ε)⟩
    have hN_hi : ∀ τ, N (cfc g (D τ)).toEuclideanLin ≤ g x_max * Cg := fun τ ↦ by
      rw [hD_eval τ]
      have hvec : (fun i ↦ g ((hD_pd τ).isHermitian.eigenvalues₀ i)) =
          ∑ i : Fin (Fintype.card (Fin p × Fin m)),
            g ((hD_pd τ).isHermitian.eigenvalues₀ i) • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have htri : gN (∑ i : Fin (Fintype.card (Fin p × Fin m)),
            g ((hD_pd τ).isHermitian.eigenvalues₀ i) • Pi.single i (1 : ℝ)) ≤
          ∑ i : Fin (Fintype.card (Fin p × Fin m)),
            gN (g ((hD_pd τ).isHermitian.eigenvalues₀ i) • Pi.single i (1 : ℝ)) := by
        classical
        induction Finset.univ (α := Fin (Fintype.card (Fin p × Fin m))) using
            Finset.induction_on with
        | empty => simp [map_zero]
        | @insert i S hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi]
            exact (map_add_le_add gN _ _).trans (add_le_add le_rfl ih)
      calc gN (fun i ↦ g ((hD_pd τ).isHermitian.eigenvalues₀ i))
          = gN (∑ i, g ((hD_pd τ).isHermitian.eigenvalues₀ i) • Pi.single i (1 : ℝ)) :=
              congrArg gN hvec
        _ ≤ ∑ i, gN (g ((hD_pd τ).isHermitian.eigenvalues₀ i) • Pi.single i (1 : ℝ)) := htri
        _ = ∑ i, g ((hD_pd τ).isHermitian.eigenvalues₀ i) * gN (Pi.single i 1) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul_eq_mul, Real.norm_of_nonneg (hg_nn _ (hIcc_pos _ (hD_eig_mem τ i)))]
        _ ≤ ∑ i, g x_max * gN (Pi.single i 1) :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_right (hg_max (hD_eig_mem τ i)) (apply_nonneg gN _)
        _ = g x_max * Cg := by simp only [Cg, ← Finset.mul_sum]
    have hD_sub : Continuous fun τ : ℝ ↦ (⟨D τ, (hD_pd τ).isHermitian⟩ :
        {A : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ // A.IsHermitian}) :=
      hD_cont.subtype_mk fun τ ↦ (hD_pd τ).isHermitian
    have hN_cont : Continuous fun τ : ℝ ↦ N (cfc g (D τ)).toEuclideanLin := by
      have hfn : (fun τ : ℝ ↦ N (cfc g (D τ)).toEuclideanLin) =
          fun τ ↦ gN (fun i ↦ g ((hD_pd τ).isHermitian.eigenvalues₀ i)) := funext hD_eval
      rw [hfn]
      refine (seminorm_fin_continuous gN).comp (continuous_pi fun i ↦ ?_)
      exact hg_cont.comp_continuous ((continuous_apply i).comp
        (Matrix.continuous_eigenvalues₀.comp hD_sub))
        fun τ ↦ hIcc_pos _ (hD_eig_mem τ i)
    let Mg : ℝ := g x_max * Cg
    have hMg_nn : 0 ≤ Mg :=
      mul_nonneg (hg_nn x_max (hIcc_pos x_max hx_max))
        (Finset.sum_nonneg fun i _ ↦ apply_nonneg gN _)
    let θSeq : ℕ → ℝ := fun k ↦ (k + 3 : ℝ)⁻¹
    obtain ⟨hθ_mem, hθ_01, hθ_lim⟩ := thetaSeq_props
    let CSeq : ℕ → Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := fun k ↦
      (CFC.abs (bcirc (H (θSeq k : ℂ)))) ^ (θSeq k)⁻¹
    have hC₀_pd : C₀.PosDef := by
      have hsym : IsTSymm (∑ i, tLog (C i)) := isTSymm_sum fun i _ ↦ by
        rw [isTSymm_iff_bcirc_isSymm, bcirc_tLog]
        exact (isHermitian_cfc Real.log (bcirc (C i))).isSymm
      have hexp_tpd : IsTPD (tExp (∑ i, tLog (C i))) := by
        rw [isTPD_iff_bcirc_posDef, bcirc_tExp]
        exact Matrix.IsHermitian.posDef_exp
          (Matrix.isHermitian_iff_isSymm.mpr ((isTSymm_iff_bcirc_isSymm _).mp hsym))
      exact (isTPD_iff_bcirc_toComplex_posDef _).mp hexp_tpd
    have hCSeq_lim : Tendsto CSeq atTop (𝓝 C₀) := by
      have ht := tendsto_tRpow_tAbs_tFinProd_tCpow hC
      have hb : Tendsto
          (fun θ : ℝ ↦ bcirc (tRpow (tAbs (tFinProd fun i ↦ tCpow (C i) (θ : ℂ))) θ⁻¹))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 C₀) :=
        ((continuous_bcirc_tensor (m := m) (n := m) (p := p) (𝕜 := ℂ)).tendsto _).comp ht
      refine (hb.comp hθ_lim).congr fun k ↦ ?_
      dsimp only [Function.comp_def, CSeq, H, θSeq]
      rw [bcirc_tRpow, bcirc_tAbs]
    have hLHS_lim : Tendsto (fun k ↦ N (cfc g (CSeq k)).toEuclideanLin) atTop
        (𝓝 (N (cfc g C₀).toEuclideanLin)) :=
      tendsto_unitarilyInvariantSeminorm_cfc N hg_cont hg_nn (fun k ↦ hCθ_all (θSeq k)) hC₀_pd
        hCSeq_lim
    have hRHS_lim : Tendsto
        (fun k ↦ ∫ τ : ℝ, N (cfc g (D τ)).toEuclideanLin *
          (Complex.stripPoissonKernel₁ (θSeq k) τ / θSeq k))
        atTop (𝓝 (∫ τ : ℝ, N (cfc g (D τ)).toEuclideanLin * betaZero τ)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun τ ↦ Mg * (Real.pi * Real.exp (-(Real.pi * |τ|))))
        (fun k ↦ (hN_cont.mul ((Complex.continuous_stripPoissonKernel₁ (hθ_01 k)).div_const
          _)).aestronglyMeasurable)
        (((TauCeti.integrable_exp_neg_mul_abs Real.pi_pos).const_mul Real.pi).const_mul Mg)
        (fun k ↦ ae_of_all volume fun τ ↦ ?_)
        (ae_of_all volume fun τ ↦
          tendsto_const_nhds.mul ((tendsto_stripPoissonKernel₁_div τ).comp hθ_lim))
      have hp_nn : 0 ≤ Complex.stripPoissonKernel₁ (θSeq k) τ / θSeq k :=
        div_nonneg (Complex.stripPoissonKernel₁_pos (hθ_01 k) τ).le (hθ_mem k).1.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (apply_nonneg N _), abs_of_nonneg hp_nn]
      exact mul_le_mul (hN_hi τ) (stripPoissonKernel₁_div_le (hθ_mem k) τ) hp_nn hMg_nn
    exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim
      (Eventually.of_forall fun k ↦ strip_logMaj_step_arith hC N hg_nn hg_conv (hθ_01 k))
  · push Not at hN_nz
    rw [hN_nz (cfc g C₀)]
    exact integral_nonneg fun τ ↦ mul_nonneg (apply_nonneg N _) (betaZero_pos τ).le

/-- **Theorem 9** (`\label{thm:Multivaraite Tensor Norm Inequalities}`, Eq. 1351) for unitarily
invariant norms on `Tensor3 m m p ℂ` (evaluating real LHS via `tToComplex`). -/
theorem tMultivariate_norm_ineq_geom {m p : ℕ} [NeZero p] {n : ℕ}
    {C : Fin n → Tensor3 m m p ℝ} (hC : ∀ i, IsTPD (C i))
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ
      (EuclideanSpace ℂ (Fin p × Fin m)) (EuclideanSpace ℂ (Fin p × Fin m)))
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_pos : ∀ x > 0, 0 < f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun x ↦ Real.log (f (Real.exp x)))) :
    tUnitarilyInvariantNorm N (tToComplex (tCfc f (tExp (∑ i, tLog (C i))))) ≤
      Real.exp (∫ τ : ℝ, Real.log (tUnitarilyInvariantNorm N
        (tCfc f (tAbs (tFinProd fun i ↦
          tCpow (C i) (1 + (τ : ℂ) * Complex.I))))) * betaZero τ) := by
  have hsym : IsTSymm (tExp (∑ i, tLog (C i))) := by
    rw [isTSymm_iff_bcirc_isSymm, bcirc_tExp]
    have hs : IsTSymm (∑ i, tLog (C i)) := isTSymm_sum fun i _ ↦ by
      rw [isTSymm_iff_bcirc_isSymm, bcirc_tLog]
      exact (isHermitian_cfc Real.log (bcirc (C i))).isSymm
    exact (Matrix.IsHermitian.posDef_exp
      (Matrix.isHermitian_iff_isSymm.mpr ((isTSymm_iff_bcirc_isSymm _).mp hs))).isHermitian.isSymm
  have hlhs : tUnitarilyInvariantNorm N (tToComplex (tCfc f (tExp (∑ i, tLog (C i))))) =
      N (cfc f (bcirc (tToComplex (tExp (∑ i, tLog (C i)))))).toEuclideanLin := by
    rw [← tCfc_tToComplex f hsym, tUnitarilyInvariantNorm_def, bcirc_tCfc]
  have hrhs : ∀ τ : ℝ,
      tUnitarilyInvariantNorm N
        (tCfc f (tAbs (tFinProd fun i ↦ tCpow (C i) (1 + (τ : ℂ) * Complex.I)))) =
      N (cfc f (CFC.abs (bcirc (tFinProd fun i ↦
        tCpow (C i) (1 + (τ : ℂ) * Complex.I))))).toEuclideanLin :=
    fun τ ↦ by simp only [tUnitarilyInvariantNorm_def, bcirc_tCfc, bcirc_tAbs]
  rw [hlhs]
  simp_rw [hrhs]
  exact matrix_tMultivariate_norm_ineq_geom hC N hf_cont hf_pos hf_conv

/-- **Theorem 9** (`\label{thm:Multivaraite Tensor Norm Inequalities}`, Eq. 1359) for unitarily
invariant norms on `Tensor3 m m p ℂ` (evaluating real LHS via `tToComplex`). -/
theorem tMultivariate_norm_ineq_arith {m p : ℕ} [NeZero p] {n : ℕ}
    {C : Fin n → Tensor3 m m p ℝ} (hC : ∀ i, IsTPD (C i))
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ
      (EuclideanSpace ℂ (Fin p × Fin m)) (EuclideanSpace ℂ (Fin p × Fin m)))
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ioi 0)) (hg_nn : ∀ x > 0, 0 ≤ g x)
    (hg_conv : ConvexOn ℝ Set.univ (fun x ↦ g (Real.exp x))) :
    tUnitarilyInvariantNorm N (tToComplex (tCfc g (tExp (∑ i, tLog (C i))))) ≤
      ∫ τ : ℝ, tUnitarilyInvariantNorm N
        (tCfc g (tAbs (tFinProd fun i ↦ tCpow (C i) (1 + (τ : ℂ) * Complex.I)))) * betaZero τ := by
  have hsym : IsTSymm (tExp (∑ i, tLog (C i))) := by
    rw [isTSymm_iff_bcirc_isSymm, bcirc_tExp]
    have hs : IsTSymm (∑ i, tLog (C i)) := isTSymm_sum fun i _ ↦ by
      rw [isTSymm_iff_bcirc_isSymm, bcirc_tLog]
      exact (isHermitian_cfc Real.log (bcirc (C i))).isSymm
    exact (Matrix.IsHermitian.posDef_exp
      (Matrix.isHermitian_iff_isSymm.mpr ((isTSymm_iff_bcirc_isSymm _).mp hs))).isHermitian.isSymm
  have hlhs : tUnitarilyInvariantNorm N (tToComplex (tCfc g (tExp (∑ i, tLog (C i))))) =
      N (cfc g (bcirc (tToComplex (tExp (∑ i, tLog (C i)))))).toEuclideanLin := by
    rw [← tCfc_tToComplex g hsym, tUnitarilyInvariantNorm_def, bcirc_tCfc]
  have hrhs : ∀ τ : ℝ,
      tUnitarilyInvariantNorm N
        (tCfc g (tAbs (tFinProd fun i ↦ tCpow (C i) (1 + (τ : ℂ) * Complex.I)))) =
      N (cfc g (CFC.abs (bcirc (tFinProd fun i ↦
        tCpow (C i) (1 + (τ : ℂ) * Complex.I))))).toEuclideanLin :=
    fun τ ↦ by simp only [tUnitarilyInvariantNorm_def, bcirc_tCfc, bcirc_tAbs]
  rw [hlhs]
  simp_rw [hrhs]
  exact matrix_tMultivariate_norm_ineq_arith hC N hg_cont hg_nn hg_conv

/-- **Theorem 9** (`\label{thm:Multivaraite Tensor Norm Inequalities}`, Eq. 1351) specialized to
the Ky Fan `k`-norm `tKyFanNorm k`. -/
theorem tMultivariate_kyFan_ineq_geom {m p : ℕ} [NeZero p] {n : ℕ}
    {C : Fin n → Tensor3 m m p ℝ} (hC : ∀ i, IsTPD (C i)) (k : ℕ)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_pos : ∀ x > 0, 0 < f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun x ↦ Real.log (f (Real.exp x)))) :
    tKyFanNorm k (tCfc f (tExp (∑ i, tLog (C i)))) ≤
      Real.exp (∫ τ : ℝ, Real.log (tKyFanNorm k
        (tCfc f (tAbs (tFinProd fun i ↦
          tCpow (C i) (1 + (τ : ℂ) * Complex.I))))) * betaZero τ) := by
  let N := TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ
    (EuclideanSpace ℂ (Fin p × Fin m)) (EuclideanSpace ℂ (Fin p × Fin m)) k
  have h := tMultivariate_norm_ineq_geom hC N hf_cont hf_pos hf_conv
  simpa only [N, ← tKyFanNorm_eq_tUnitarilyInvariantNorm, tKyFanNorm_tToComplex] using h

/-- **Theorem 9** (`\label{thm:Multivaraite Tensor Norm Inequalities}`, Eq. 1359) specialized to
the Ky Fan `k`-norm `tKyFanNorm k`. -/
theorem tMultivariate_kyFan_ineq_arith {m p : ℕ} [NeZero p] {n : ℕ}
    {C : Fin n → Tensor3 m m p ℝ} (hC : ∀ i, IsTPD (C i)) (k : ℕ)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ioi 0)) (hg_nn : ∀ x > 0, 0 ≤ g x)
    (hg_conv : ConvexOn ℝ Set.univ (fun x ↦ g (Real.exp x))) :
    tKyFanNorm k (tCfc g (tExp (∑ i, tLog (C i)))) ≤
      ∫ τ : ℝ, tKyFanNorm k
        (tCfc g (tAbs (tFinProd fun i ↦ tCpow (C i) (1 + (τ : ℂ) * Complex.I)))) * betaZero τ := by
  let N := TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ
    (EuclideanSpace ℂ (Fin p × Fin m)) (EuclideanSpace ℂ (Fin p × Fin m)) k
  have h := tMultivariate_norm_ineq_arith hC N hg_cont hg_nn hg_conv
  simpa only [N, ← tKyFanNorm_eq_tUnitarilyInvariantNorm, tKyFanNorm_tToComplex] using h

end MultivariateInequalities

end Papers.arxiv_2109_13831
end
