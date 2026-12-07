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

public import PaperLib.Analysis.Interpolation.StripPoisson
public import PaperLib.Analysis.Matrix.LogMajorization
public import Papers.arxiv_2109_13831.CompoundNorms
public import Papers.arxiv_2109_13831.LieTrotter
public import Papers.arxiv_2109_13831.TProduct

import PaperLib.Analysis.Interpolation.StripLogPoisson
import PaperLib.Analysis.Matrix.SchattenNorm
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Papers.arxiv_2109_13831.MajorizationIntegral
import TauCeti.Analysis.Convex.Majorization
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Hirschman Strip Interpolation and Strip Log-Majorization (Section 3.4)

Formalizes the Hirschman three-lines / log-Poisson strip interpolation and strip log-majorization
machinery for Section 3.4 of *T-product Tensor Expander Chernoff Bound* (`arXiv:2109.13831v1`):

- `tCompound_l2_opNorm_tCpow_strip_le` (Eq. 109)
- `det_tAbs_tFinProd_tCpow` (Eq. 113)
- `isLogMajorizedBy_abs_tFinProd_tCpow_strip` (Eq. 112–113)
- `strip_tFinProd_tCpow_abs_props` (uniform positivity, continuity, and upper/lower spectral
  bounds along the vertical boundary `1 + i τ`)
-/

public section

noncomputable section

open Finset Filter Matrix MeasureTheory Set Topology
open scoped BigOperators ComplexOrder MatrixOrder NNReal Real
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2109_13831

section HirschmanStrip

private lemma exp_i_real_smul_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {K : Matrix α α ℂ} (hK : K.IsHermitian) (y : ℝ) :
    NormedSpace.exp (((y : ℂ) * Complex.I) • K) ∈ Matrix.unitaryGroup α ℂ := by
  let A : Matrix α α ℂ := ((y : ℂ) * Complex.I) • K
  have hA : Aᴴ = -A := by
    simp only [A, Matrix.conjTranspose_smul, RCLike.star_def, map_mul, Complex.conj_ofReal,
      Complex.conj_I, hK.eq, mul_neg, neg_smul]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    hA, Matrix.exp_mul_exp_neg]

private lemma norm_exp_complex_smul_le {α : Type*} [Fintype α] [DecidableEq α]
    {K : Matrix α α ℂ} (hK : K.IsHermitian) (z : ℂ) :
    ‖NormedSpace.exp (z • K)‖ ≤ Real.exp (|z.re| * ‖K‖) := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hsplit : NormedSpace.exp (z • K) =
      NormedSpace.exp ((z.re : ℂ) • K) *
        NormedSpace.exp (((z.im : ℂ) * Complex.I) • K) := by
    conv_lhs => rw [hz]
    exact NormedSpace.exp_add_smul K (z.re : ℂ) ((z.im : ℂ) * Complex.I)
  let U : Matrix.unitaryGroup α ℂ :=
    ⟨NormedSpace.exp (((z.im : ℂ) * Complex.I) • K),
      exp_i_real_smul_mem_unitaryGroup hK z.im⟩
  rw [hsplit, show NormedSpace.exp (((z.im : ℂ) * Complex.I) • K) = (U : Matrix α α ℂ) from rfl,
    CStarRing.norm_mul_coe_unitary]
  refine (TauCeti.norm_exp_smul_le Matrix.l2_opNorm_one_le K (z.re : ℂ)).trans_eq ?_
  rw [Complex.norm_real, Real.norm_eq_abs, mul_comm]

private lemma tCompound_tFinProd_tCpow_inv {m p : ℕ} [NeZero p] {n : ℕ}
    (C : Fin n → Tensor3 m m p ℝ) (k : ℕ) [DecidableEq (Fin k ↪o Fin (p * m))] (z : ℂ) :
    tCompound k (tFinProd fun i ↦ tCpow (C i) z) *
      tCompound k (tFinProd fun i ↦ tCpow (C (Fin.rev i)) (-z)) = 1 := by
  simp only [tCompound_tFinProd]
  refine matFinProd_mul_matFinProd_rev (fun i ↦ tCompound k (tCpow (C i) z))
    (fun i ↦ tCompound k (tCpow (C i) (-z))) fun i ↦ ?_
  rw [← tCompound_tMul]
  have h1 : tCpow (C i) z ⋆ₜ tCpow (C i) (-z) = tOne m p ℂ := by
    apply bcirc_injective
    simp only [bcirc_tMul, bcirc_tCpow, bcirc_tOne, neg_smul]
    exact Matrix.exp_mul_exp_neg _
  rw [h1, tCompound_tOne]

private lemma continuous_cfc_abs_fin (m p : ℕ) :
    Continuous (CFC.abs :
      Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ → Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) := by
  have heq : (CFC.abs :
      Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ → Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) =
      fun A ↦ cfc Real.sqrt (Aᴴ * A) := by
    ext A; rw [CFC.abs, Matrix.star_eq_conjTranspose,
      CFC.sqrt_eq_real_sqrt _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg, cfcₙ_eq_cfc]
  rw [heq]
  exact (TauCeti.continuousOn_matrix_cfc Real.continuous_sqrt).comp_continuous
    ((continuous_id.matrix_conjTranspose).mul continuous_id)
    fun A ↦ Matrix.isHermitian_conjTranspose_mul_self A

private lemma posDef_abs_matFinProd_exp_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (L : Fin n → Matrix ι ι ℂ) (z : ℂ) :
    (CFC.abs (matFinProd fun i ↦ NormedSpace.exp (z • L i))).PosDef := by
  let M := matFinProd fun i ↦ NormedSpace.exp (z • L i)
  have hMu : IsUnit M := isUnit_matFinProd fun i ↦ Matrix.isUnit_exp _
  have hG : (Mᴴ * M).PosDef :=
    Matrix.PosDef.conjTranspose_mul_self M (Matrix.mulVec_injective_of_isUnit hMu)
  have h1 : CFC.abs M = (Mᴴ * M) ^ ((1 : ℝ) / 2) := by
    rw [CFC.abs, Matrix.star_eq_conjTranspose, CFC.sqrt_eq_rpow]
  rw [h1]
  exact hG.rpow_posDef ((1 : ℝ) / 2)

/-- Sorted eigenvalues of an antitone real diagonal complex matrix equal the diagonal entries. -/
theorem eigenvalues₀_diagonal_complex_antitone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : Fin (Fintype.card ι) → ℝ) (hd : Antitone d) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    let B : Matrix ι ι ℂ := Matrix.diagonal fun q ↦ (d (e.symm q) : ℂ)
    ∀ hB : B.IsHermitian, hB.eigenvalues₀ = d := by
  intro e B hB
  let w := (EuclideanSpace.basisFun ι ℂ).reindex e.symm
  have hw : ∀ a : Fin (Fintype.card ι),
      B.toEuclideanLin (w a) = (d a : ℂ) • w a := fun a ↦ by
    apply WithLp.ofLp_injective 2
    ext b
    simp only [w, OrthonormalBasis.reindex_apply, Equiv.symm_symm,
      EuclideanSpace.basisFun_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, B, Matrix.diagonal_apply, WithLp.ofLp_smul, Pi.smul_apply,
      PiLp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (e a)]
    · by_cases hb : b = e a
      · subst hb; simp
      · simp [hb]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace w hd fun a ↦ hw a

/-- Determinant identity for `tAbs (∏ i, tCpow (C i) z)`:
`(CFC.abs (bcirc (∏ i, C i ^ z))).det = (∏ i, tDet (C i)) ^ z.re`. -/
theorem det_tAbs_tFinProd_tCpow {m p : ℕ} [NeZero p] {n : ℕ}
    {C : Fin n → Tensor3 m m p ℝ} (hC : ∀ i, IsTPD (C i)) (z : ℂ) :
    (CFC.abs (bcirc (tFinProd fun i ↦ tCpow (C i) z))).det =
      (((∏ i : Fin n, tDet (C i)) ^ z.re : ℝ) : ℂ) := by
  let L : Fin n → Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ :=
    fun i ↦ cfc Real.log (bcirc (tToComplex (C i)))
  have hL : ∀ i, (L i).IsHermitian := fun i ↦ isHermitian_cfc _ _
  let M : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ :=
    matFinProd fun i ↦ NormedSpace.exp (z • L i)
  have hMb : bcirc (tFinProd fun i ↦ tCpow (C i) z) = M := by
    simp only [M, bcirc_tFinProd, bcirc_tCpow, L]
  rw [hMb]
  have hdetM : M.det = Complex.exp (z * ∑ i, (L i).trace) := by
    simp only [M, det_matFinProd, Matrix.det_exp, Matrix.trace_smul, smul_eq_mul,
      ← Complex.exp_eq_exp_ℂ]
    rw [← Complex.exp_sum, Finset.mul_sum]
  have htr_re : ∀ i, (L i).trace = (Real.log (tDet (C i)) : ℂ) := fun i ↦ by
    have hCi_pd : (bcirc (tToComplex (C i))).PosDef :=
      (isTPD_iff_bcirc_toComplex_posDef (C i)).mp (hC i)
    have hCi_det : (bcirc (tToComplex (C i))).det = ((tDet (C i) : ℝ) : ℂ) := by
      rw [bcirc_tToComplex, tDet_def]
      exact (RingHom.map_det Complex.ofRealHom (bcirc (C i))).symm
    have hre : (RCLike.re (L i).trace : ℂ) = (L i).trace :=
      RCLike.conj_eq_iff_re.mp (by rw [← RCLike.star_def, ← Matrix.trace_conjTranspose, (hL i).eq])
    have hexp : Real.exp (RCLike.re (L i).trace) = tDet (C i) := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_exp, hre, Complex.exp_eq_exp_ℂ, ← Matrix.det_exp, hCi_pd.exp_cfc_log,
        hCi_det]
    rw [← hre, ← hexp, Real.log_exp]
  have hsum_tr : (∑ i, (L i).trace) = (Real.log (∏ i, tDet (C i)) : ℂ) := by
    simp_rw [htr_re]; rw [← Complex.ofReal_sum]
    have hpos : ∀ i, tDet (C i) ≠ 0 := fun i ↦
      (((isTPD_iff_bcirc_posDef (C i)).mp (hC i)).det_pos).ne'
    rw [Real.log_prod fun i _ ↦ hpos i]
  have hprod_pos : 0 < ∏ i, tDet (C i) := prod_pos fun i _ ↦
    ((isTPD_iff_bcirc_posDef (C i)).mp (hC i)).det_pos
  have hdet_sq : (CFC.abs M).det ^ 2 =
      (((∏ i : Fin n, tDet (C i)) ^ z.re : ℝ) ^ 2 : ℂ) := by
    rw [sq, ← Matrix.det_mul, Matrix.abs_mul_self, Matrix.det_mul, Matrix.det_conjTranspose,
      hdetM, hsum_tr, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have hre_add : starRingEnd ℂ (z * (Real.log (∏ i, tDet (C i)) : ℂ)) +
        z * (Real.log (∏ i, tDet (C i)) : ℂ) =
        ((2 * (z.re * Real.log (∏ i, tDet (C i))) : ℝ) : ℂ) := by
      simp only [map_mul, Complex.conj_ofReal, ← add_mul, add_comm (starRingEnd ℂ z) z,
        Complex.add_conj, Complex.ofReal_mul]
      push_cast; ring
    rw [hre_add, ← Complex.ofReal_exp, ← Complex.ofReal_pow, Real.rpow_def_of_pos hprod_pos,
      ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hnn1 : 0 ≤ RCLike.re (CFC.abs M).det :=
    (RCLike.nonneg_iff.mp (Matrix.posSemidef_abs M).det_nonneg).1
  have hdet_abs_real : (CFC.abs M).det = (RCLike.re (CFC.abs M).det : ℂ) :=
    (RCLike.conj_eq_iff_re.mp (by
      rw [← RCLike.star_def, ← Matrix.det_conjTranspose (CFC.abs M),
        (Matrix.isHermitian_abs M).eq])).symm
  have hnn2 : 0 ≤ (∏ i, tDet (C i)) ^ z.re := Real.rpow_nonneg hprod_pos.le _
  rw [hdet_abs_real] at hdet_sq
  simp_rw [← Complex.ofReal_pow] at hdet_sq
  have hre_eq := (sq_eq_sq₀ hnn1 hnn2).mp (Complex.ofReal_injective hdet_sq)
  rw [hdet_abs_real, hre_eq]

/-- Hirschman strip log-Poisson operator-norm estimate (Eq. 109) for exterior compounds
`tCompound k` (`k ≤ p * m`) of `∏ i, C i ^ z`. -/
theorem tCompound_l2_opNorm_tCpow_strip_le {m p : ℕ} [NeZero p] {n : ℕ}
    {C : Fin n → Tensor3 m m p ℝ} (hC : ∀ i, IsTPD (C i))
    {k : ℕ} (hk : k ≤ p * m) [DecidableEq (Fin k ↪o Fin (p * m))]
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    θ⁻¹ * Real.log ‖tCompound k (tFinProd fun i ↦ tCpow (C i) (θ : ℂ))‖ ≤
      ∫ t : ℝ,
        Real.log ‖tCompound k (tFinProd fun i ↦ tCpow (C i) (1 + (t : ℂ) * Complex.I))‖ *
          (Complex.stripPoissonKernel₁ θ t / θ) := by
  let L : Fin n → Matrix (Fin k ↪o Fin (p * m)) (Fin k ↪o Fin (p * m)) ℂ :=
    fun i ↦ cfc Real.log (tCompound k (tToComplex (C i)))
  have hL : ∀ i, (L i).IsHermitian := fun i ↦ isHermitian_cfc _ _
  let G : ℂ → Matrix (Fin k ↪o Fin (p * m)) (Fin k ↪o Fin (p * m)) ℂ :=
    fun z ↦ tCompound k (tFinProd fun i ↦ tCpow (C i) z)
  have hG_eq : ∀ z, G z = matFinProd fun i ↦ NormedSpace.exp (z • L i) := fun z ↦ by
    dsimp only [G, L]; rw [tCompound_tFinProd]
    congr 1; funext i; exact (hC i).tCompound_tCpow k z
  have hG_diff : Differentiable ℂ G := by
    have h : Differentiable ℂ fun z : ℂ ↦ matFinProd fun i ↦ NormedSpace.exp (z • L i) :=
      differentiable_matFinProd fun i ↦
        ((NormedSpace.contDiff_exp (𝕂 := ℂ) (k := 1)).differentiable one_ne_zero).comp
          (differentiable_id.smul_const (L i))
    rw [show G = fun z : ℂ ↦ matFinProd fun i ↦ NormedSpace.exp (z • L i) from funext hG_eq]
    exact h
  let M₀ : ℝ := ∑ i, ‖L i‖
  have hM₀ : 0 ≤ M₀ := sum_nonneg fun i _ ↦ norm_nonneg _
  have hG_bdd : ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      ‖G z‖ ≤ Real.exp M₀ := fun z hz ↦ by
    rw [hG_eq z]
    refine (norm_matFinProd_le _).trans ?_
    have hzre : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
    have hi : ∀ i, ‖NormedSpace.exp (z • L i)‖ ≤ Real.exp ‖L i‖ := fun i ↦
      (norm_exp_complex_smul_le (hL i) z).trans
        (Real.exp_le_exp.mpr (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hzre (norm_nonneg (L i))))
    exact (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hi i).trans_eq
      (Real.exp_sum _ _).symm
  have hG_left : ∀ t : ℝ, ‖G ((t : ℂ) * Complex.I)‖ ≤ 1 := fun t ↦ by
    rw [hG_eq]
    have hU := matFinProd_unitary fun i ↦ exp_i_real_smul_mem_unitaryGroup (hL i) t
    let U : Matrix.unitaryGroup (Fin k ↪o Fin (p * m)) ℂ := ⟨_, hU⟩
    let Id : Matrix (Fin k ↪o Fin (p * m)) (Fin k ↪o Fin (p * m)) ℂ := 1
    calc ‖(U : Matrix (Fin k ↪o Fin (p * m)) (Fin k ↪o Fin (p * m)) ℂ)‖
        = ‖(U : Matrix (Fin k ↪o Fin (p * m)) (Fin k ↪o Fin (p * m)) ℂ) * Id‖ := by
            rw [Matrix.mul_one]
      _ = ‖Id‖ := CStarRing.norm_coe_unitary_mul U Id
      _ ≤ 1 := Matrix.l2_opNorm_one_le
  have hG_lo : ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      Real.exp (-M₀) ≤ ‖G z‖ := fun z hz ↦ by
    let Ginv : Matrix (Fin k ↪o Fin (p * m)) (Fin k ↪o Fin (p * m)) ℂ :=
      tCompound k (tFinProd fun i ↦ tCpow (C (Fin.rev i)) (-z))
    have hinv_eq : Ginv = matFinProd fun i ↦ NormedSpace.exp ((-z) • L (Fin.rev i)) := by
      dsimp only [Ginv, L]; rw [tCompound_tFinProd]
      congr 1; funext i; exact (hC (Fin.rev i)).tCompound_tCpow k (-z)
    have hGinv_bd : ‖Ginv‖ ≤ Real.exp M₀ := by
      rw [hinv_eq]
      refine (norm_matFinProd_le _).trans ?_
      have hzre : |(-z).re| ≤ 1 := by simpa using abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
      have hi : ∀ i, ‖NormedSpace.exp ((-z) • L (Fin.rev i))‖ ≤ Real.exp ‖L (Fin.rev i)‖ :=
        fun i ↦ (norm_exp_complex_smul_le (hL (Fin.rev i)) (-z)).trans
          (Real.exp_le_exp.mpr (by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hzre (norm_nonneg _)))
      refine (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hi i).trans_eq ?_
      rw [← Real.exp_sum]
      exact congrArg Real.exp (Equiv.sum_comp Fin.revPerm fun i ↦ ‖L i‖)
    let hI0 : Fin k ↪o Fin (p * m) := Fin.castLEOrderEmb hk
    let Id : Matrix (Fin k ↪o Fin (p * m)) (Fin k ↪o Fin (p * m)) ℂ := 1
    have h1_le : (1 : ℝ) ≤ ‖Id‖ := by
      have h := Matrix.norm_apply_le_l2_opNorm Id hI0 hI0
      simpa only [Id, Matrix.one_apply_eq, norm_one] using h
    have hprod1 : (1 : ℝ) ≤ ‖G z‖ * Real.exp M₀ := by
      calc (1 : ℝ) ≤ ‖Id‖ := h1_le
        _ = ‖G z * Ginv‖ := by
            dsimp only [Id, G, Ginv]
            rw [tCompound_tFinProd_tCpow_inv C k z]
        _ ≤ ‖G z‖ * ‖Ginv‖ := norm_mul_le _ _
        _ ≤ ‖G z‖ * Real.exp M₀ := mul_le_mul_of_nonneg_left hGinv_bd (norm_nonneg _)
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos M₀)).mpr hprod1
  obtain ⟨ℓ, hℓ_norm, hℓ_eq⟩ := exists_dual_vector'' (𝕜 := ℂ) (G (θ : ℂ))
  let g : ℂ → ℂ := fun z ↦ ℓ (G z)
  let h₁ : ℝ → ℝ := fun t ↦ Real.log ‖G (1 + (t : ℂ) * Complex.I)‖
  have hG1_cont : Continuous fun t : ℝ ↦ G (1 + (t : ℂ) * Complex.I) :=
    hG_diff.continuous.comp (by fun_prop)
  have hh₁_cont : Continuous h₁ :=
    hG1_cont.norm.log fun t ↦
      (lt_of_lt_of_le (Real.exp_pos _) (hG_lo _ ⟨by simp, by simp⟩)).ne'
  have hh₁_bd : ∀ t : ℝ, |h₁ t| ≤ M₀ := fun t ↦ by
    have hmem : (1 + (t : ℂ) * Complex.I) ∈
        Complex.HadamardThreeLines.verticalClosedStrip 0 1 := ⟨by simp, by simp⟩
    exact abs_le.mpr
      ⟨by linarith [Real.log_exp (-M₀),
          Real.log_le_log (Real.exp_pos (-M₀)) (hG_lo _ hmem)],
       by linarith [Real.log_exp M₀,
          Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) (hG_lo _ hmem)) (hG_bdd _ hmem)]⟩
  have hg_bdd : Bornology.IsBounded (g '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.exp M₀, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (ℓ.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hℓ_norm (norm_nonneg _)).trans
        (by simpa using hG_bdd z hz))
  have hstrip := Complex.strip_log_poisson_le (g := g) (h₀ := fun _ ↦ 0) (h₁ := h₁)
    hθ (hg := ℓ.differentiable.comp_diffContOnCl hG_diff.diffContOnCl)
    (hB := hg_bdd)
    (hh₀_cont := continuous_const) (hh₁_cont := hh₁_cont)
    (C := M₀) (hh₀_bd := fun _ ↦ by simpa using hM₀) (hh₁_bd := hh₁_bd)
    (hb₀ := fun t ↦ by
      rw [Real.exp_zero]
      exact (ℓ.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right hℓ_norm (norm_nonneg _)).trans
          (by simpa using hG_left t)))
    (hb₁ := fun t ↦ by
      have hpos : 0 < ‖G (1 + (t : ℂ) * Complex.I)‖ :=
        lt_of_lt_of_le (Real.exp_pos _) (hG_lo _ ⟨by simp, by simp⟩)
      rw [show Real.exp (h₁ t) = ‖G (1 + (t : ℂ) * Complex.I)‖ from Real.exp_log hpos]
      exact (ℓ.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right hℓ_norm (norm_nonneg _)).trans (by simp)))
  have hgθ : ‖g (θ : ℂ)‖ = ‖G (θ : ℂ)‖ := by dsimp only [g]; rw [hℓ_eq]; simp
  simp_rw [zero_mul] at hstrip
  rw [hgθ, integral_zero, zero_add] at hstrip
  have hGθ_pos : 0 < ‖G (θ : ℂ)‖ :=
    lt_of_lt_of_le (Real.exp_pos _) (hG_lo _ ⟨hθ.1.le, hθ.2.le⟩)
  have hlog := Real.log_le_log hGθ_pos hstrip
  rw [Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_pos.mpr hθ.1).le
  refine hmul.trans_eq ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all volume fun t ↦ ?_)
  dsimp only [h₁, G]; ring

/-- **Strip log-majorization** (Eq. 112–113): for TPD tensors `C i` and `θ ∈ (0, 1)`,
`|∏ i, C i ^ θ| ^ θ⁻¹` is matrix-log-majorized by
`diag(exp ∫ log λ_j(|∏ i, C i ^ (1 + i τ)|) (P₁(θ, τ) / θ) dτ)`. -/
theorem isLogMajorizedBy_abs_tFinProd_tCpow_strip {m p : ℕ} [NeZero p] {n : ℕ}
    {C : Fin n → Tensor3 m m p ℝ} (hC : ∀ i, IsTPD (C i))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    let H : ℂ → Tensor3 m m p ℂ := fun z ↦ tFinProd fun i ↦ tCpow (C i) z
    let Cθ : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := (CFC.abs (bcirc (H (θ : ℂ)))) ^ θ⁻¹
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p × Fin m)))
    Matrix.IsLogMajorizedBy Cθ
      (Matrix.diagonal fun q ↦ (Real.exp (∫ τ : ℝ,
        Real.log ((Matrix.isHermitian_abs (bcirc (H (1 + (τ : ℂ) * Complex.I)))).eigenvalues₀
          (e.symm q)) * (Complex.stripPoissonKernel₁ θ τ / θ)) : ℂ)) := by
  intro H Cθ e
  let D : ℝ → Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := fun τ ↦
    CFC.abs (bcirc (H (1 + (τ : ℂ) * Complex.I)))
  let L : Fin n → Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ :=
    fun i ↦ cfc Real.log (bcirc (tToComplex (C i)))
  have hL : ∀ i, (L i).IsHermitian := fun i ↦ isHermitian_cfc _ _
  have hMθ_abs_pd : (CFC.abs (bcirc (H (θ : ℂ)))).PosDef := by
    simpa only [H, bcirc_tFinProd, bcirc_tCpow] using posDef_abs_matFinProd_exp_smul L (θ : ℂ)
  have hCθ_pd : Cθ.PosDef := hMθ_abs_pd.rpow_posDef θ⁻¹
  have hD_pd : ∀ τ : ℝ, (D τ).PosDef := fun τ ↦ by
    simpa only [D, H, bcirc_tFinProd, bcirc_tCpow] using
      posDef_abs_matFinProd_exp_smul L (1 + (τ : ℂ) * Complex.I)
  let M₀ : ℝ := ∑ i, ‖L i‖
  have hM₀ : 0 ≤ M₀ := sum_nonneg fun i _ ↦ norm_nonneg _
  have hD_bdd : ∀ τ : ℝ, ‖D τ‖ ≤ Real.exp M₀ := fun τ ↦ by
    dsimp only [D, H]
    rw [Matrix.norm_abs, bcirc_tFinProd]
    refine (norm_matFinProd_le _).trans ?_
    have hi : ∀ i, ‖bcirc (tCpow (C i) (1 + (τ : ℂ) * Complex.I))‖ ≤ Real.exp ‖L i‖ := fun i ↦ by
      rw [bcirc_tCpow]
      exact (norm_exp_complex_smul_le (hL i) (1 + (τ : ℂ) * Complex.I)).trans_eq (by simp [L])
    exact (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hi i).trans_eq
      (Real.exp_sum _ _).symm
  have hD_lo : ∀ (τ : ℝ) (j : Fin (Fintype.card (Fin p × Fin m))),
      Real.exp (-M₀) ≤ (hD_pd τ).isHermitian.eigenvalues₀ j := fun τ j ↦ by
    have hM_inv : ‖(bcirc (H (1 + (τ : ℂ) * Complex.I)))⁻¹‖ ≤ Real.exp M₀ := by
      have hprod : bcirc (H (1 + (τ : ℂ) * Complex.I)) *
          matFinProd (fun i ↦ NormedSpace.exp ((-(1 + (τ : ℂ) * Complex.I)) • L (Fin.rev i))) =
          1 := by
        simp only [H, bcirc_tFinProd, bcirc_tCpow]
        refine matFinProd_mul_matFinProd_rev
          (fun i ↦ NormedSpace.exp ((1 + (τ : ℂ) * Complex.I) • L i))
          (fun i ↦ NormedSpace.exp ((-(1 + (τ : ℂ) * Complex.I)) • L i)) fun i ↦ ?_
        rw [neg_smul]; exact Matrix.exp_mul_exp_neg _
      have hinv_eq : (bcirc (H (1 + (τ : ℂ) * Complex.I)))⁻¹ =
          matFinProd (fun i ↦ NormedSpace.exp ((-(1 + (τ : ℂ) * Complex.I)) • L (Fin.rev i))) :=
        Matrix.inv_eq_right_inv hprod
      rw [hinv_eq]
      refine (norm_matFinProd_le _).trans ?_
      have hi : ∀ i, ‖NormedSpace.exp ((-(1 + (τ : ℂ) * Complex.I)) • L (Fin.rev i))‖ ≤
          Real.exp ‖L (Fin.rev i)‖ := fun i ↦
        (norm_exp_complex_smul_le (hL (Fin.rev i)) _).trans_eq (by simp)
      refine (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hi i).trans_eq ?_
      rw [← Real.exp_sum]
      exact congrArg Real.exp (Equiv.sum_comp Fin.revPerm fun i ↦ ‖L i‖)
    have hD_inv_norm : ‖(D τ)⁻¹‖ = ‖(bcirc (H (1 + (τ : ℂ) * Complex.I)))⁻¹‖ := by
      let M := bcirc (H (1 + (τ : ℂ) * Complex.I))
      have hsq : (D τ)⁻¹ * (D τ)⁻¹ = M⁻¹ * (M⁻¹)ᴴ := by
        have h1 : (D τ * D τ)⁻¹ = (Mᴴ * M)⁻¹ := by
          change (CFC.abs M * CFC.abs M)⁻¹ = _; rw [Matrix.abs_mul_self]
        rw [← Matrix.mul_inv_rev, h1, Matrix.mul_inv_rev, Matrix.conjTranspose_nonsing_inv]
      have h2 : ‖(D τ)⁻¹‖ ^ 2 = ‖M⁻¹‖ ^ 2 := by
        rw [sq, sq, ← Matrix.l2_opNorm_conjTranspose_mul_self (D τ)⁻¹,
          (hD_pd τ).inv.isHermitian.eq, hsq,
          show M⁻¹ * (M⁻¹)ᴴ = ((M⁻¹)ᴴ)ᴴ * (M⁻¹)ᴴ by rw [Matrix.conjTranspose_conjTranspose],
          Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.l2_opNorm_conjTranspose]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2
    have heig_inv : ((hD_pd τ).isHermitian.eigenvalues₀ j)⁻¹ ≤ ‖(D τ)⁻¹‖ := by
      have h1 := abs_eigenvalues₀_le_norm (hD_pd τ).inv.isHermitian (Fin.rev j)
      have h2 := congrFun (hD_pd τ).eigenvalues₀_inv (Fin.rev j)
      rw [Fin.rev_rev] at h2
      rw [← h2]
      exact (le_abs_self _).trans h1
    have hpos_eig : 0 < (hD_pd τ).isHermitian.eigenvalues₀ j := by
      have h := (hD_pd τ).eigenvalues_pos (e j)
      rwa [(hD_pd τ).isHermitian.eigenvalues_apply_equivOfCardEq] at h
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hpos_eig]
    exact heig_inv.trans (hD_inv_norm ▸ hM_inv)
  have hD_cont : Continuous D := by
    refine (continuous_cfc_abs_fin m p).comp ?_
    simp only [H, bcirc_tFinProd, bcirc_tCpow]
    refine continuous_matFinProd fun i ↦ ?_
    exact ((NormedSpace.contDiff_exp (𝕂 := ℂ) (k := ⊤)).continuous).comp
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).smul
        continuous_const)
  let pθ : ℝ → ℝ := fun τ ↦ Complex.stripPoissonKernel₁ θ τ / θ
  have hpθ_nn : ∀ τ, 0 ≤ pθ τ := fun τ ↦
    div_nonneg (Complex.stripPoissonKernel₁_pos hθ τ).le hθ.1.le
  have hpθ_int : Integrable pθ := (Complex.integrable_stripPoissonKernel₁ hθ).div_const θ
  have hpθ_mass : ∫ τ, pθ τ = 1 := by
    dsimp only [pθ]; rw [integral_div, Complex.integral_stripPoissonKernel₁ hθ, div_self hθ.1.ne']
  let y : Fin (Fintype.card (Fin p × Fin m)) → ℝ := fun j ↦
    Real.exp (∫ τ : ℝ, Real.log ((hD_pd τ).isHermitian.eigenvalues₀ j) * pθ τ)
  have hy_pos : ∀ j, 0 < y j := fun j ↦ Real.exp_pos _
  have hpos_eig : ∀ (τ : ℝ) j, 0 < (hD_pd τ).isHermitian.eigenvalues₀ j := fun τ j ↦
    lt_of_lt_of_le (Real.exp_pos _) (hD_lo τ j)
  have heig_cont : ∀ j, Continuous fun τ : ℝ ↦ (hD_pd τ).isHermitian.eigenvalues₀ j := fun j ↦
    (continuous_apply j).comp
      (Matrix.continuous_eigenvalues₀.comp (hD_cont.subtype_mk fun τ ↦ (hD_pd τ).isHermitian))
  have hlog_bd : ∀ (τ : ℝ) j, |Real.log ((hD_pd τ).isHermitian.eigenvalues₀ j)| ≤ M₀ := fun τ j ↦ by
    have hhi : (hD_pd τ).isHermitian.eigenvalues₀ j ≤ Real.exp M₀ :=
      (le_abs_self _).trans ((abs_eigenvalues₀_le_norm (hD_pd τ).isHermitian j).trans (hD_bdd τ))
    exact abs_le.mpr
      ⟨by linarith [Real.log_exp (-M₀), Real.log_le_log (Real.exp_pos (-M₀)) (hD_lo τ j)],
       by linarith [Real.log_exp M₀, Real.log_le_log (hpos_eig τ j) hhi]⟩
  have hlog_int : ∀ j, Integrable (fun τ : ℝ ↦
      Real.log ((hD_pd τ).isHermitian.eigenvalues₀ j) * pθ τ) := fun j ↦ by
    refine (hpθ_int.const_mul M₀).mono'
      (((heig_cont j).log fun τ ↦ (hpos_eig τ j).ne').mul
        ((Complex.continuous_stripPoissonKernel₁ hθ).div_const θ)).aestronglyMeasurable
      (ae_of_all volume fun τ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpθ_nn τ)]
    exact mul_le_mul_of_nonneg_right (hlog_bd τ j) (hpθ_nn τ)
  have hy_anti : Antitone y := fun i j hij ↦ by
    refine Real.exp_le_exp.mpr (integral_mono (hlog_int j) (hlog_int i) fun τ ↦ ?_)
    exact mul_le_mul_of_nonneg_right
      (Real.log_le_log (hpos_eig τ j) ((hD_pd τ).isHermitian.eigenvalues₀_antitone hij))
      (hpθ_nn τ)
  let Bdiag : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := Matrix.diagonal fun q ↦ (y (e.symm q) : ℂ)
  have hB_pd : Bdiag.PosDef :=
    Matrix.PosDef.diagonal fun q ↦ RCLike.ofReal_pos.mpr (hy_pos (e.symm q))
  have hB_eig : hB_pd.isHermitian.eigenvalues₀ = y :=
    eigenvalues₀_diagonal_complex_antitone y hy_anti hB_pd.isHermitian
  have hdet_eq : Cθ.det = Bdiag.det := by
    let P₀ : ℝ := ∏ i : Fin n, tDet (C i)
    have hP₀ : 0 < P₀ := prod_pos fun i _ ↦ ((isTPD_iff_bcirc_posDef (C i)).mp (hC i)).det_pos
    have hCθ_det : Cθ.det = (P₀ : ℂ) := by
      rw [Matrix.PosSemidef.det_rpow hMθ_abs_pd.posSemidef θ⁻¹, det_tAbs_tFinProd_tCpow hC (θ : ℂ)]
      simp only [RCLike.re_to_complex, Complex.ofReal_re, P₀]
      rw [← Real.rpow_mul hP₀.le, mul_inv_cancel₀ hθ.1.ne', Real.rpow_one]
      rfl
    have hB_det : Bdiag.det = (P₀ : ℂ) := by
      have hB1 : Bdiag.det = ((∏ j, y j : ℝ) : ℂ) := by
        rw [Matrix.det_diagonal, Fintype.prod_equiv e.symm _ (fun j ↦ (y j : ℂ)) fun _ ↦ rfl,
          ← Complex.ofReal_prod]
      have hprod_y : (∏ j, y j) = P₀ := by
        calc ∏ j, y j
            = Real.exp (∑ j, ∫ τ : ℝ, Real.log ((hD_pd τ).isHermitian.eigenvalues₀ j) * pθ τ) :=
                (Real.exp_sum _ _).symm
          _ = Real.exp (∫ τ : ℝ,
                ∑ j, Real.log ((hD_pd τ).isHermitian.eigenvalues₀ j) * pθ τ) := by
                rw [integral_finsetSum univ fun j _ ↦ hlog_int j]
          _ = Real.exp (∫ τ : ℝ, Real.log P₀ * pθ τ) := by
                congr 1; refine integral_congr_ae (ae_of_all volume fun τ ↦ ?_)
                dsimp only
                rw [← Finset.sum_mul, ← Real.log_prod fun j _ ↦ (hpos_eig τ j).ne']
                have hdetτ : (∏ j, (hD_pd τ).isHermitian.eigenvalues₀ j) = P₀ := by
                  apply Complex.ofReal_injective
                  rw [Complex.ofReal_prod,
                    Fintype.prod_equiv e _
                      (fun q ↦ ((hD_pd τ).isHermitian.eigenvalues₀ (e.symm q) : ℂ))
                      fun j ↦ by simp]
                  have heig_e : ∀ q, ((hD_pd τ).isHermitian.eigenvalues q : ℂ) =
                      ((hD_pd τ).isHermitian.eigenvalues₀ (e.symm q) : ℂ) := fun q ↦ by
                    have h := (hD_pd τ).isHermitian.eigenvalues_apply_equivOfCardEq (e.symm q)
                    change (hD_pd τ).isHermitian.eigenvalues (e (e.symm q)) = _ at h
                    rw [Equiv.apply_symm_apply] at h
                    exact congrArg Complex.ofReal h
                  simp_rw [← heig_e]
                  trans (D τ).det
                  · exact ((hD_pd τ).isHermitian.det_eq_prod_eigenvalues).symm
                  · exact (det_tAbs_tFinProd_tCpow hC (1 + (τ : ℂ) * Complex.I)).trans
                      (by simp [P₀])
                rw [hdetτ]
          _ = Real.exp (Real.log P₀ * ∫ τ : ℝ, pθ τ) := by rw [integral_const_mul]
          _ = P₀ := by rw [hpθ_mass, mul_one, Real.exp_log hP₀]
      rw [hB1, hprod_y]
    exact hCθ_det.trans hB_det.symm
  refine Matrix.isLogMajorizedBy_iff.mpr ⟨hCθ_pd.posSemidef, hB_pd.posSemidef, ?_, hdet_eq⟩
  refine TauCeti.isLogMajorizedBy_iff.mpr ⟨hCθ_pd.isHermitian.eigenvalues₀_antitone,
    hB_pd.isHermitian.eigenvalues₀_antitone,
    fun j ↦ (hCθ_pd.isHermitian.eigenvalues_apply_equivOfCardEq j ▸ hCθ_pd.eigenvalues_pos _).le,
    fun j ↦ hB_eig ▸ (hy_pos j).le, fun k ↦ ?_⟩
  rw [hB_eig]
  rcases le_or_gt k (p * m) with hk | hk
  · have hk' : k ≤ Fintype.card (Fin p × Fin m) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; exact hk
    let : DecidableEq (Fin k ↪o Fin (p * m)) := Classical.decEq _
    have hfilt : ∀ w : Fin (Fintype.card (Fin p × Fin m)) → ℝ,
        (∏ j with j.val < k, w j) = ∏ i : Fin k, w (Fin.castLE hk' i) := fun w ↦ by
      have hmap := Finset.prod_map Finset.univ (Fin.castLEEmb hk') w
      simp only [Fin.castLEEmb_apply] at hmap; rw [← hmap]; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
    have hCθ_eig : ∀ j, hCθ_pd.isHermitian.eigenvalues₀ j =
        ((bcirc (H (θ : ℂ))).toEuclideanLin.singularValues j) ^ θ⁻¹ := fun j ↦ by
      have h1 := (Matrix.posSemidef_abs (bcirc (H (θ : ℂ)))).eigenvalues₀_rpow
        (inv_pos.mpr hθ.1) hCθ_pd.isHermitian
      rw [congrFun h1 j, Matrix.singularValues_toEuclideanLin_eq_eigenvalues₀_abs]
    rw [hfilt, hfilt]
    have hprod_lhs : (∏ i : Fin k, hCθ_pd.isHermitian.eigenvalues₀ (Fin.castLE hk' i)) =
        ‖tCompound k (H (θ : ℂ))‖ ^ θ⁻¹ := by
      simp_rw [hCθ_eig, Fin.val_castLE]
      calc ∏ x : Fin k, (bcirc (H (θ : ℂ))).toEuclideanLin.singularValues x ^ θ⁻¹
          = (∏ x : Fin k, (bcirc (H (θ : ℂ))).toEuclideanLin.singularValues x) ^ θ⁻¹ :=
              Real.finsetProd_rpow Finset.univ _
                (fun i _ ↦ LinearMap.singularValues_nonneg _ _) θ⁻¹
        _ = ‖tCompound k (H (θ : ℂ))‖ ^ θ⁻¹ := by
              rw [tCompound_l2_opNorm k hk (H (θ : ℂ))]
    have hGθ_pos : 0 < ‖tCompound k (H (θ : ℂ))‖ := by
      rw [tCompound_l2_opNorm k hk]
      refine Finset.prod_pos fun i _ ↦ ?_
      let j : Fin (Fintype.card (Fin p × Fin m)) := ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩
      rw [show (i : ℕ) = (j : ℕ) from rfl, Matrix.singularValues_toEuclideanLin_eq_eigenvalues₀_abs]
      have h := hMθ_abs_pd.eigenvalues_pos (e j)
      rwa [hMθ_abs_pd.isHermitian.eigenvalues_apply_equivOfCardEq] at h
    have hprod_rhs : (∏ i : Fin k, y (Fin.castLE hk' i)) =
        Real.exp (∫ τ : ℝ, Real.log ‖tCompound k (H (1 + (τ : ℂ) * Complex.I))‖ * pθ τ) := by
      calc ∏ i : Fin k, y (Fin.castLE hk' i)
          = Real.exp (∑ i : Fin k, ∫ τ : ℝ,
              Real.log ((hD_pd τ).isHermitian.eigenvalues₀ (Fin.castLE hk' i)) * pθ τ) :=
              (Real.exp_sum _ _).symm
        _ = Real.exp (∫ τ : ℝ, ∑ i : Fin k,
              Real.log ((hD_pd τ).isHermitian.eigenvalues₀ (Fin.castLE hk' i)) * pθ τ) := by
              rw [integral_finsetSum univ fun i _ ↦ hlog_int _]
        _ = Real.exp (∫ τ : ℝ,
              Real.log ‖tCompound k (H (1 + (τ : ℂ) * Complex.I))‖ * pθ τ) := by
              congr 1; refine integral_congr_ae (ae_of_all volume fun τ ↦ ?_)
              dsimp only
              rw [← Finset.sum_mul, ← Real.log_prod fun i _ ↦ (hpos_eig τ _).ne']
              congr 2
              rw [tCompound_l2_opNorm k hk]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              let j : Fin (Fintype.card (Fin p × Fin m)) := ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩
              exact (Matrix.singularValues_toEuclideanLin_eq_eigenvalues₀_abs _ j).symm
    rw [hprod_lhs, Real.rpow_def_of_pos hGθ_pos, mul_comm _ θ⁻¹, hprod_rhs]
    exact Real.exp_le_exp.mpr (tCompound_l2_opNorm_tCpow_strip_le hC hk hθ)
  · have hfilt_univ : (Finset.univ.filter fun j : Fin (Fintype.card (Fin p × Fin m)) ↦
        j.val < k) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ ↦ by
        have := j.isLt; simp only [Fintype.card_prod, Fintype.card_fin] at this; omega
    rw [hfilt_univ]
    have hLdet : (∏ j, hCθ_pd.isHermitian.eigenvalues₀ j) = RCLike.re Cθ.det := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_prod,
        Fintype.prod_equiv e _ (fun q ↦ (hCθ_pd.isHermitian.eigenvalues₀ (e.symm q) : ℂ))
          fun _ ↦ by simp]
      have heig : ∀ q, (hCθ_pd.isHermitian.eigenvalues q : ℂ) =
          (hCθ_pd.isHermitian.eigenvalues₀ (e.symm q) : ℂ) := fun q ↦ by
        have h := hCθ_pd.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm q)
        change hCθ_pd.isHermitian.eigenvalues (e (e.symm q)) = _ at h
        rw [Equiv.apply_symm_apply] at h
        exact congrArg Complex.ofReal h
      simp_rw [← heig]
      trans Cθ.det
      · exact (hCθ_pd.isHermitian.det_eq_prod_eigenvalues).symm
      · exact (RCLike.conj_eq_iff_re.mp (by
          rw [← RCLike.star_def, ← Matrix.det_conjTranspose Cθ, hCθ_pd.isHermitian.eq])).symm
    have hRdet : (∏ j, y j) = RCLike.re Bdiag.det := by
      rw [← hB_eig]
      apply Complex.ofReal_injective
      rw [Complex.ofReal_prod,
        Fintype.prod_equiv e _ (fun q ↦ (hB_pd.isHermitian.eigenvalues₀ (e.symm q) : ℂ))
          fun _ ↦ by simp]
      have heig : ∀ q, (hB_pd.isHermitian.eigenvalues q : ℂ) =
          (hB_pd.isHermitian.eigenvalues₀ (e.symm q) : ℂ) := fun q ↦ by
        have h := hB_pd.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm q)
        change hB_pd.isHermitian.eigenvalues (e (e.symm q)) = _ at h
        rw [Equiv.apply_symm_apply] at h
        exact congrArg Complex.ofReal h
      simp_rw [← heig]
      trans Bdiag.det
      · exact (hB_pd.isHermitian.det_eq_prod_eigenvalues).symm
      · exact (RCLike.conj_eq_iff_re.mp (by
          rw [← RCLike.star_def, ← Matrix.det_conjTranspose Bdiag, hB_pd.isHermitian.eq])).symm
    rw [hLdet, hRdet, hdet_eq]


/-- Uniform positivity, continuity, and eigenvalue bounds for the boundary family
`D τ = |∏ i, C i ^ (1 + i τ)|` along `τ : ℝ`, together with positivity of `|∏ i, C i ^ θ| ^ θ⁻¹`
for `θ > 0`. -/
theorem strip_tFinProd_tCpow_abs_props {m p : ℕ} [NeZero p] {n : ℕ}
    (C : Fin n → Tensor3 m m p ℝ) :
    let H : ℂ → Tensor3 m m p ℂ := fun z ↦ tFinProd fun i ↦ tCpow (C i) z
    let D : ℝ → Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := fun τ ↦
      CFC.abs (bcirc (H (1 + (τ : ℂ) * Complex.I)))
    (∀ θ : ℝ, ((CFC.abs (bcirc (H (θ : ℂ)))) ^ θ⁻¹).PosDef) ∧
    (∀ τ : ℝ, (D τ).PosDef) ∧
    Continuous D ∧
    (∃ ε B : ℝ, 0 < ε ∧
      (∀ τ j, ε ≤ (Matrix.PosDef.isHermitian (M := D τ) (by
        simpa only [D, H, bcirc_tFinProd, bcirc_tCpow] using
          posDef_abs_matFinProd_exp_smul
            (fun i ↦ cfc Real.log (bcirc (tToComplex (C i))))
            (1 + (τ : ℂ) * Complex.I))).eigenvalues₀ j) ∧
      ∀ τ, ‖D τ‖ ≤ B) := by
  intro H D
  let L : Fin n → Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ :=
    fun i ↦ cfc Real.log (bcirc (tToComplex (C i)))
  have hL : ∀ i, (L i).IsHermitian := fun i ↦ isHermitian_cfc _ _
  have hCθ_pd : ∀ θ : ℝ, ((CFC.abs (bcirc (H (θ : ℂ)))) ^ θ⁻¹).PosDef := fun θ ↦ by
    have hM := posDef_abs_matFinProd_exp_smul L (θ : ℂ)
    simpa only [H, bcirc_tFinProd, bcirc_tCpow] using hM.rpow_posDef θ⁻¹
  have hD_pd : ∀ τ : ℝ, (D τ).PosDef := fun τ ↦ by
    simpa only [D, H, bcirc_tFinProd, bcirc_tCpow] using
      posDef_abs_matFinProd_exp_smul L (1 + (τ : ℂ) * Complex.I)
  let M₀ : ℝ := ∑ i, ‖L i‖
  have hD_bdd : ∀ τ : ℝ, ‖D τ‖ ≤ Real.exp M₀ := fun τ ↦ by
    dsimp only [D, H]
    rw [Matrix.norm_abs, bcirc_tFinProd]
    refine (norm_matFinProd_le _).trans ?_
    have hi : ∀ i, ‖bcirc (tCpow (C i) (1 + (τ : ℂ) * Complex.I))‖ ≤ Real.exp ‖L i‖ := fun i ↦ by
      rw [bcirc_tCpow]
      exact (norm_exp_complex_smul_le (hL i) (1 + (τ : ℂ) * Complex.I)).trans_eq (by simp [L])
    exact (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hi i).trans_eq
      (Real.exp_sum _ _).symm
  have hD_lo : ∀ (τ : ℝ) (j : Fin (Fintype.card (Fin p × Fin m))),
      Real.exp (-M₀) ≤ (hD_pd τ).isHermitian.eigenvalues₀ j := fun τ j ↦ by
    have hM_inv : ‖(bcirc (H (1 + (τ : ℂ) * Complex.I)))⁻¹‖ ≤ Real.exp M₀ := by
      have hprod : bcirc (H (1 + (τ : ℂ) * Complex.I)) *
          matFinProd (fun i ↦ NormedSpace.exp ((-(1 + (τ : ℂ) * Complex.I)) • L (Fin.rev i))) =
          1 := by
        simp only [H, bcirc_tFinProd, bcirc_tCpow]
        refine matFinProd_mul_matFinProd_rev
          (fun i ↦ NormedSpace.exp ((1 + (τ : ℂ) * Complex.I) • L i))
          (fun i ↦ NormedSpace.exp ((-(1 + (τ : ℂ) * Complex.I)) • L i)) fun i ↦ ?_
        rw [neg_smul]; exact Matrix.exp_mul_exp_neg _
      have hinv_eq : (bcirc (H (1 + (τ : ℂ) * Complex.I)))⁻¹ =
          matFinProd (fun i ↦ NormedSpace.exp ((-(1 + (τ : ℂ) * Complex.I)) • L (Fin.rev i))) :=
        Matrix.inv_eq_right_inv hprod
      rw [hinv_eq]
      refine (norm_matFinProd_le _).trans ?_
      have hi : ∀ i, ‖NormedSpace.exp ((-(1 + (τ : ℂ) * Complex.I)) • L (Fin.rev i))‖ ≤
          Real.exp ‖L (Fin.rev i)‖ := fun i ↦
        (norm_exp_complex_smul_le (hL (Fin.rev i)) _).trans_eq (by simp)
      refine (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hi i).trans_eq ?_
      rw [← Real.exp_sum]
      exact congrArg Real.exp (Equiv.sum_comp Fin.revPerm fun i ↦ ‖L i‖)
    have hD_inv_norm : ‖(D τ)⁻¹‖ = ‖(bcirc (H (1 + (τ : ℂ) * Complex.I)))⁻¹‖ := by
      let M := bcirc (H (1 + (τ : ℂ) * Complex.I))
      have hsq : (D τ)⁻¹ * (D τ)⁻¹ = M⁻¹ * (M⁻¹)ᴴ := by
        have h1 : (D τ * D τ)⁻¹ = (Mᴴ * M)⁻¹ := by
          change (CFC.abs M * CFC.abs M)⁻¹ = _; rw [Matrix.abs_mul_self]
        rw [← Matrix.mul_inv_rev, h1, Matrix.mul_inv_rev, Matrix.conjTranspose_nonsing_inv]
      have h2 : ‖(D τ)⁻¹‖ ^ 2 = ‖M⁻¹‖ ^ 2 := by
        rw [sq, sq, ← Matrix.l2_opNorm_conjTranspose_mul_self (D τ)⁻¹,
          (hD_pd τ).inv.isHermitian.eq, hsq,
          show M⁻¹ * (M⁻¹)ᴴ = ((M⁻¹)ᴴ)ᴴ * (M⁻¹)ᴴ by rw [Matrix.conjTranspose_conjTranspose],
          Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.l2_opNorm_conjTranspose]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2
    have heig_inv : ((hD_pd τ).isHermitian.eigenvalues₀ j)⁻¹ ≤ ‖(D τ)⁻¹‖ := by
      have h1 := abs_eigenvalues₀_le_norm (hD_pd τ).inv.isHermitian (Fin.rev j)
      have h2 := congrFun (hD_pd τ).eigenvalues₀_inv (Fin.rev j)
      rw [Fin.rev_rev] at h2; rw [← h2]; exact (le_abs_self _).trans h1
    have hpos_eig : 0 < (hD_pd τ).isHermitian.eigenvalues₀ j := by
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p × Fin m)))
      have h := (hD_pd τ).eigenvalues_pos (e j)
      rwa [(hD_pd τ).isHermitian.eigenvalues_apply_equivOfCardEq] at h
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hpos_eig]
    exact heig_inv.trans (hD_inv_norm ▸ hM_inv)
  have hD_cont : Continuous D := by
    refine (continuous_cfc_abs_fin m p).comp ?_
    simp only [H, bcirc_tFinProd, bcirc_tCpow]
    refine continuous_matFinProd fun i ↦ ?_
    exact ((NormedSpace.contDiff_exp (𝕂 := ℂ) (k := ⊤)).continuous).comp
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).smul
        continuous_const)
  exact ⟨hCθ_pd, hD_pd, hD_cont, Real.exp (-M₀), Real.exp M₀, Real.exp_pos _, hD_lo, hD_bdd⟩

end HirschmanStrip


end Papers.arxiv_2109_13831
end
