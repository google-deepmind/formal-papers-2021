module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "Generalized
   T-product Tensor Bernstein Bounds", arXiv:2109.10880, https://arxiv.org/abs/2109.10880.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10880.HirschmanCompound

import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Multivariate T-Product Tensor Norm Inequalities

Formalizes §§3–4 of `\label{thm:Multivaraite Tensor Norm Inequalities}` (`arXiv:2109.10880v2`,
lines 1406–1500):

1. **Complex `θ → 0⁺` product-power limit**:
   `tendsto_l2_opNorm_bcirc_tRpow_tAbs_prod_tRpow_complex`,
   `tendsto_tSingVec_tRpow_tAbs_prod_tRpow_complex`.
2. **Clopen dichotomy and main multivariate tensor norm inequalities**: proved over `ℂ`, any
`[RCLike 𝕜]`, and
   `ℝ` (`tCpowReal`), including `expIntegralLog` and explicit `Real.exp (∫ ...)` formulations, plus
   `log_convexOn_exp_pos_or_eq_zero`.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_10880

open Asymptotics Complex Filter Finset Function MeasureTheory Matrix Topology
open scoped BigOperators ComplexOrder ENNReal MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Complex `θ → 0⁺` Product-Power Limit -/

section ComplexProductLimit

private lemma isHermitian_sum_tLog_rclike {p m n : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p 𝕜) (hC : ∀ i, IsTPD (C i)) :
    IsHermitian (∑ i : Fin n, tLog (C i)) := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => rw [Finset.sum_empty, isHermitian_def]; ext k a b; simp [tConjTranspose_apply]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (isHermitian_tLog ((isTPD_def _).mp (hC i)).1).add ih

private lemma isBigO_exp_smul_sub_one_add_complex {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A : 𝔸) :
    (fun θ : ℝ ↦ NormedSpace.exp (θ • A) - (1 + θ • A)) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hquad : (fun θ : ℝ ↦ NormedSpace.exp (θ • A) -
      (1 + θ • A + (2⁻¹ : ℝ) • (θ • A) ^ 2)) =O[𝓝 (0 : ℝ)] fun θ ↦ ‖θ • A‖ ^ 3 := by
    have ht : Tendsto (fun θ : ℝ ↦ θ • A) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous fun θ : ℝ ↦ θ • A := continuous_id.smul continuous_const
      simpa using hc.tendsto 0
    exact (NormedSpace.isBigO_exp_sub_quadratic (𝕂 := ℝ) (A := 𝔸)).comp_tendsto ht
  have h3 : (fun θ : ℝ ↦ ‖θ • A‖ ^ 3) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
    refine IsBigO.of_bound (‖A‖ ^ 3) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with θ hθ
    have hθ1 : |θ| ≤ 1 := (by simpa [Metric.mem_ball, Real.dist_eq] using hθ : |θ| < 1).le
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3), Real.norm_of_nonneg (sq_nonneg θ),
      norm_smul, Real.norm_eq_abs, mul_pow, pow_succ |θ| 2, sq_abs]
    calc θ ^ 2 * |θ| * ‖A‖ ^ 3 ≤ θ ^ 2 * 1 * ‖A‖ ^ 3 := by gcongr
      _ = ‖A‖ ^ 3 * θ ^ 2 := by ring
  have h2 : (fun θ : ℝ ↦ (2⁻¹ : ℝ) • (θ • A) ^ 2) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
    refine IsBigO.of_bound (2⁻¹ * ‖A‖ ^ 2) (Eventually.of_forall fun θ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (sq_nonneg θ),
      smul_pow, norm_smul, Real.norm_of_nonneg (sq_nonneg θ)]
    have hpow := norm_pow_le' A (by decide : 0 < 2)
    calc 2⁻¹ * (θ ^ 2 * ‖A ^ 2‖) ≤ 2⁻¹ * (θ ^ 2 * ‖A‖ ^ 2) := by gcongr
      _ = 2⁻¹ * ‖A‖ ^ 2 * θ ^ 2 := by ring
  refine ((hquad.trans h3).add h2).congr' (Eventually.of_forall fun θ ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; abel_nf

private lemma isBigO_mul_sub_one_add_complex {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {P Q : ℝ → 𝔸} {A B : 𝔸}
    (hP : (fun θ : ℝ ↦ P θ - (1 + θ • A)) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2)
    (hQ : (fun θ : ℝ ↦ Q θ - (1 + θ • B)) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2) :
    (fun θ : ℝ ↦ P θ * Q θ - (1 + θ • (A + B))) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
  have h1A : (fun θ : ℝ ↦ (1 : 𝔸) + θ • A) =O[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto 0).isBigO_one ℝ
  have h1B : (fun θ : ℝ ↦ (1 : 𝔸) + θ • B) =O[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto 0).isBigO_one ℝ
  have hcross : (fun θ : ℝ ↦ θ ^ 2 • (A * B)) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 :=
    IsBigO.of_bound ‖A * B‖ (Eventually.of_forall fun θ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg θ), mul_comm])
  have hsq1 : (fun θ : ℝ ↦ θ ^ 2 * θ ^ 2) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
    have hbd : (fun θ : ℝ ↦ θ ^ 2) =O[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
      ((continuous_pow 2).tendsto 0).isBigO_one ℝ
    simpa only [one_mul] using hbd.mul (isBigO_refl _ _)
  have hm1 : (fun θ : ℝ ↦ (1 + θ • A) * (Q θ - (1 + θ • B))) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
    simpa only [one_mul] using h1A.mul hQ
  have hm2 : (fun θ : ℝ ↦ (P θ - (1 + θ • A)) * (1 + θ • B)) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
    simpa only [mul_one] using hP.mul h1B
  refine (((hcross.add hm1).add hm2).add ((hP.mul hQ).trans hsq1)).congr'
    (Eventually.of_forall fun θ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  simp only [mul_sub, sub_mul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm, smul_smul, sq, smul_add]
  abel

private lemma isBigO_prod_exp_smul_sub_one_add_complex {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] : ∀ {n : ℕ} (A : Fin n → 𝔸),
      (fun θ : ℝ ↦ (List.ofFn fun i : Fin n ↦ NormedSpace.exp (θ • A i)).prod -
        (1 + θ • ∑ i : Fin n, A i)) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2
  | 0, _ => by simpa using isBigO_zero (fun θ : ℝ ↦ θ ^ 2) (𝓝 (0 : ℝ))
  | n + 1, A => by
    have hmul := isBigO_mul_sub_one_add_complex (isBigO_exp_smul_sub_one_add_complex (A 0))
      (isBigO_prod_exp_smul_sub_one_add_complex (fun i : Fin n ↦ A i.succ))
    refine hmul.congr' (Eventually.of_forall fun θ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only; rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]

private lemma cfc_real_log_eq_normedSpace_log_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hball : ‖M - 1‖ < 1) :
    cfc Real.log M = NormedSpace.log M := by
  let +nondep : ContinuousStar (Matrix ι ι ℂ) :=
    ⟨(Isometry.of_dist_eq fun A B ↦ by
      simp only [dist_eq_norm, Matrix.star_eq_conjTranspose, ← Matrix.conjTranspose_sub,
        Matrix.l2_opNorm_conjTranspose]).continuous⟩
  have hlog_herm : (NormedSpace.log M).IsHermitian := by
    change star (NormedSpace.log M) = NormedSpace.log M
    rw [NormedSpace.star_log M, Matrix.star_eq_conjTranspose, hM.eq]
  have hexp_log : NormedSpace.exp (NormedSpace.log M) = M := by
    let +nondep : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℝ _
    exact NormedSpace.exp_log_of_mem_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hball)
  conv_lhs => rw [← hexp_log]
  exact Matrix.IsHermitian.cfc_log_exp hlog_herm

private lemma bcirc_prod_tRpow_complex {p m n : ℕ} [NeZero p]
    {C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ} (hC : ∀ i, IsTPD (C i)) (θ : ℝ) :
    bcirc ((List.ofFn fun i : Fin n ↦ tRpow (C i) θ).foldl tProd tIdentity) =
      (List.ofFn fun i : Fin n ↦ NormedSpace.exp (θ • cfc Real.log (bcirc (C i)))).prod := by
  let : NormedAlgebra ℝ (Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) :=
    Matrix.l2OpNormedAlgebraReal
  rw [bcirc_foldl_tProd, bcirc_tIdentity, Matrix.one_mul, List.map_ofFn]
  congr 1; refine congrArg List.ofFn (funext fun i ↦ ?_)
  simp only [Function.comp_apply, bcirc_tRpow (hC i).isTPSD]
  exact Matrix.PosDef.rpow_eq_exp_smul_cfc_log (isTPD_iff_bcirc_posDef.mp (hC i)) θ

private lemma isUnit_bcirc_prod_tRpow_complex {p m n : ℕ} [NeZero p]
    {C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ} (hC : ∀ i, IsTPD (C i)) (θ : ℝ) :
    IsUnit (bcirc ((List.ofFn fun i : Fin n ↦ tRpow (C i) θ).foldl tProd tIdentity)) := by
  let : NormedAlgebra ℝ (Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) :=
    Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) :=
    .restrictScalars ℚ ℝ _
  rw [bcirc_prod_tRpow_complex hC]
  have hmem : ∀ A ∈ List.ofFn (fun i : Fin n ↦
      NormedSpace.exp (θ • cfc Real.log (bcirc (C i)))), IsUnit A := fun A hA ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA; exact NormedSpace.isUnit_exp _
  clear * - hmem
  generalize List.ofFn (fun i : Fin n ↦
    NormedSpace.exp (θ • cfc Real.log (bcirc (C i)))) = l at hmem ⊢
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons]
    exact (hmem a (List.mem_cons_self ..)).mul
      (ih fun x hx ↦ hmem x (List.mem_cons_of_mem a hx))

private lemma bcirc_tRpow_tAbs_eq_exp_complex {p m n : ℕ} [NeZero p]
    {C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ} (hC : ∀ i, IsTPD (C i)) (θ : ℝ) :
    let P := (List.ofFn fun i : Fin n ↦ tRpow (C i) θ).foldl tProd tIdentity
    bcirc (tRpow (tAbs P) (1 / θ)) =
      NormedSpace.exp ((1 / (2 * θ)) • cfc Real.log ((bcirc P)ᴴ * bcirc P)) := by
  intro P
  let : NormedAlgebra ℝ (Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) :=
    Matrix.l2OpNormedAlgebraReal
  have hM_pd : ((bcirc P)ᴴ * bcirc P).PosDef := Matrix.PosDef.conjTranspose_mul_self (bcirc P)
    (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_bcirc_prod_tRpow_complex hC θ))
  rw [bcirc_tRpow (isTPSD_tAbs P) (1 / θ), tAbs_eq_tRpow_half P, bcirc_tRpow
    (by rw [isTPSD_iff_bcirc_posSemidef, bcirc_tProd, bcirc_tConjTranspose]
        exact Matrix.posSemidef_conjTranspose_mul_self (bcirc P)) (1 / 2 : ℝ),
    bcirc_tProd, bcirc_tConjTranspose,
    CFC.rpow_rpow _ (1 / 2 : ℝ) (1 / θ) (Matrix.isStrictlyPositive_iff_posDef.mpr hM_pd),
    Matrix.PosDef.rpow_eq_exp_smul_cfc_log hM_pd (1 / 2 * (1 / θ))]
  congr 2; ring

/-- Complex `θ → 0⁺` product-power limit in `L2Operator` norm. -/
theorem tendsto_l2_opNorm_bcirc_tRpow_tAbs_prod_tRpow_complex {p m n : ℕ} [NeZero p]
    {C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ} (hC : ∀ i, IsTPD (C i)) :
    Tendsto (fun θ : ℝ ↦
        ‖bcirc (tRpow (tAbs ((List.ofFn fun i : Fin n ↦ tRpow (C i) θ).foldl
          tProd tIdentity)) (1 / θ) - tExp (∑ i : Fin n, tLog (C i)))‖)
      (𝓝[>] 0) (𝓝 0) := by
  let : NormedAlgebra ℝ (Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) :=
    Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) :=
    .restrictScalars ℚ ℝ _
  let L : Fin n → Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := fun i ↦ cfc Real.log (bcirc (C i))
  let S : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := ∑ i : Fin n, L i
  let P : ℝ → Tensor3D (Fin m) (Fin m) p ℂ :=
    fun θ ↦ (List.ofFn fun i : Fin n ↦ tRpow (C i) θ).foldl tProd tIdentity
  let M : ℝ → Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := fun θ ↦ (bcirc (P θ))ᴴ * bcirc (P θ)
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc).eq
  have hP_bigO : (fun θ : ℝ ↦ bcirc (P θ) - (1 + θ • S)) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
    refine (isBigO_prod_exp_smul_sub_one_add_complex L).congr'
      (Eventually.of_forall fun θ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only [P, S, L]; rw [bcirc_prod_tRpow_complex hC]
  have hPH_bigO : (fun θ : ℝ ↦ (bcirc (P θ))ᴴ - (1 + θ • S)) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
    refine (hP_bigO.norm_left.congr' (Eventually.of_forall fun θ ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)).of_norm_left
    have heq : (bcirc (P θ))ᴴ - (1 + θ • S) = (bcirc (P θ) - (1 + θ • S))ᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        Matrix.conjTranspose_smul, star_trivial, hS_herm.eq]
    dsimp only; rw [heq, Matrix.l2_opNorm_conjTranspose]
  have hM_bigO : (fun θ : ℝ ↦ M θ - (1 + (2 * θ) • S)) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
    refine (isBigO_mul_sub_one_add_complex hPH_bigO hP_bigO).congr'
      (Eventually.of_forall fun θ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only [M]; rw [two_mul, add_smul, smul_add]
  have hH_bigO : (fun θ : ℝ ↦ M θ - 1) =O[𝓝 (0 : ℝ)] id := by
    have h2S : (fun θ : ℝ ↦ (2 * θ) • S) =O[𝓝 (0 : ℝ)] id :=
      IsBigO.of_bound (2 * ‖S‖) (Eventually.of_forall fun θ ↦ by
        rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_two, id_eq]; ring_nf; rfl)
    have hpow2 : (fun θ : ℝ ↦ θ ^ 2) =O[𝓝 (0 : ℝ)] id := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with θ hθ
      have hθ1 : |θ| ≤ 1 := (by simpa [Metric.mem_ball, Real.dist_eq] using hθ : |θ| < 1).le
      rw [Real.norm_of_nonneg (sq_nonneg θ), Real.norm_eq_abs, id_eq, one_mul, ← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg θ) hθ1
    refine (h2S.add (hM_bigO.trans hpow2)).congr' (Eventually.of_forall fun θ ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only; abel
  have hH_tend : Tendsto (fun θ : ℝ ↦ M θ - 1) (𝓝 (0 : ℝ)) (𝓝 0) :=
    hH_bigO.trans_tendsto tendsto_id
  have hev_ball : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ‖M θ - 1‖ < 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((tendsto_norm_zero.comp hH_tend).eventually (gt_mem_nhds zero_lt_one))
  have hlog_rem : (fun θ : ℝ ↦ NormedSpace.log (M θ) - (M θ - 1)) =O[𝓝 (0 : ℝ)]
      fun θ ↦ θ ^ 2 := by
    have hquad : (fun θ : ℝ ↦ NormedSpace.log (M θ) -
        (M θ - 1 - (2⁻¹ : ℝ) • (M θ - 1) ^ 2)) =O[𝓝 (0 : ℝ)] fun θ ↦ ‖M θ - 1‖ ^ 3 :=
      ((NormedSpace.isBigO_log_one_add_sub_quadratic (𝕂 := ℝ)
        (A := Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ)).comp_tendsto hH_tend).congr'
        (Eventually.of_forall fun θ ↦ by
          dsimp only [Function.comp_apply]
          rw [add_comm (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ), sub_add_cancel])
        (Eventually.of_forall fun _ ↦ rfl)
    have hH2 : (fun θ : ℝ ↦ (2⁻¹ : ℝ) • (M θ - 1) ^ 2) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 :=
      ((hH_bigO.mul hH_bigO).congr' (Eventually.of_forall fun _ ↦ (sq _).symm)
        (Eventually.of_forall fun _ ↦ (sq _).symm)).const_smul_left (2⁻¹ : ℝ)
    have hθ3 : (fun θ : ℝ ↦ θ ^ 3) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with θ hθ
      have hθ1 : |θ| ≤ 1 := (by simpa [Metric.mem_ball, Real.dist_eq] using hθ : |θ| < 1).le
      rw [Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (sq_nonneg θ), one_mul, pow_succ, sq_abs]
      exact mul_le_of_le_one_right (sq_nonneg θ) hθ1
    have hH3 : (fun θ : ℝ ↦ ‖M θ - 1‖ ^ 3) =O[𝓝 (0 : ℝ)] fun θ ↦ θ ^ 2 := by
      have h := hH_bigO.norm_left.mul (hH_bigO.norm_left.mul hH_bigO.norm_left)
      refine (h.congr' (Eventually.of_forall fun _ ↦ by ring)
        (Eventually.of_forall fun _ ↦ by simp [pow_succ, mul_assoc])).trans hθ3
    refine ((hquad.trans hH3).sub hH2).congr' (Eventually.of_forall fun θ ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only; abel
  have hlog_bigO : (fun θ : ℝ ↦ cfc Real.log (M θ) - (2 * θ) • S) =O[𝓝[>] (0 : ℝ)]
      fun θ ↦ θ ^ 2 := by
    have hcfc_ev : (fun θ : ℝ ↦ cfc Real.log (M θ)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun θ ↦ NormedSpace.log (M θ) := by
      filter_upwards [hev_ball] with θ hball
      have hM_pd : (M θ).PosDef := Matrix.PosDef.conjTranspose_mul_self (bcirc (P θ))
        (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_bcirc_prod_tRpow_complex hC θ))
      exact cfc_real_log_eq_normedSpace_log_complex hM_pd.isHermitian hball
    exact ((hlog_rem.mono nhdsWithin_le_nhds).add (hM_bigO.mono nhdsWithin_le_nhds)).congr'
      (hcfc_ev.mono fun θ hθ ↦ by dsimp only at hθ ⊢; rw [hθ]; abel)
      (Eventually.of_forall fun _ ↦ rfl)
  have harg_tend : Tendsto (fun θ : ℝ ↦ (1 / (2 * θ)) • cfc Real.log (M θ)) (𝓝[>] 0) (𝓝 S) := by
    have hinv : (fun θ : ℝ ↦ (1 / (2 * θ) : ℝ)) =O[𝓝[>] (0 : ℝ)] fun θ ↦ θ⁻¹ :=
      IsBigO.of_bound (1 / 2) (Eventually.of_forall fun θ ↦ by
        simp only [Real.norm_eq_abs, one_div, _root_.mul_inv_rev, abs_mul, abs_inv, abs_two]
        ring_nf; rfl)
    have hscaled : (fun θ : ℝ ↦ (1 / (2 * θ)) • (cfc Real.log (M θ) - (2 * θ) • S)) =O[𝓝[>] 0]
        fun θ ↦ θ := (hinv.smul hlog_bigO).congr' (Eventually.of_forall fun _ ↦ rfl)
      (by filter_upwards [eventually_mem_nhdsWithin] with θ (hθ : 0 < θ)
          simp only [smul_eq_mul, sq]; field_simp [hθ.ne'])
    have hdiff0 : Tendsto (fun θ : ℝ ↦ (1 / (2 * θ)) • cfc Real.log (M θ) - S) (𝓝[>] 0) (𝓝 0) :=
      (hscaled.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)).congr' (by
        filter_upwards [eventually_mem_nhdsWithin] with θ (hθ : 0 < θ)
        rw [smul_sub, smul_smul, one_div_mul_cancel (by positivity), one_smul])
    simpa only [sub_add_cancel, zero_add] using hdiff0.add_const S
  have hexp_tend : Tendsto (fun θ : ℝ ↦ NormedSpace.exp ((1 / (2 * θ)) • cfc Real.log (M θ)))
      (𝓝[>] 0) (𝓝 (NormedSpace.exp S)) :=
    (NormedSpace.exp_continuous.tendsto S).comp harg_tend
  rw [tendsto_iff_norm_sub_tendsto_zero] at hexp_tend
  refine hexp_tend.congr fun θ ↦ ?_
  rw [bcirc_sub, bcirc_tRpow_tAbs_eq_exp_complex hC θ, bcirc_tExp, bcirc_sum]
  dsimp only [M, P, S, L]
  simp_rw [bcirc_tLog ((isTPD_def _).mp (hC _)).1]

/-- Complex `θ → 0⁺` singular-value vector convergence. -/
theorem tendsto_tSingVec_tRpow_tAbs_prod_tRpow_complex {p m n : ℕ} [NeZero p]
    {C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ} (hC : ∀ i, IsTPD (C i)) :
    Tendsto (fun θ : ℝ ↦
        tSingVec (tRpow (tAbs ((List.ofFn fun i : Fin n ↦ tRpow (C i) θ).foldl
          tProd tIdentity)) (1 / θ)))
      (𝓝[>] 0) (𝓝 (tSingVec (tExp (∑ i : Fin n, tLog (C i))))) := by
  have hop := tendsto_l2_opNorm_bcirc_tRpow_tAbs_prod_tRpow_complex hC
  rw [tendsto_pi_nhds]; intro idx
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun θ ↦ ?_) hop
  simpa only [Real.norm_eq_abs] using abs_tSingVec_sub_le_l2OpNorm
    (tRpow (tAbs ((List.ofFn fun i : Fin n ↦ tRpow (C i) θ).foldl tProd tIdentity)) (1 / θ))
    (tExp (∑ i : Fin n, tLog (C i))) idx

private lemma tendsto_tUINorm_tCfc_tRpow_tAbs_prod_complex {p m n : ℕ} [NeZero p]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ioi 0)) :
    Tendsto (fun θ : ℝ ↦ tUINorm ρ (tCfc φ (tRpow (tAbs ((List.ofFn fun i : Fin n ↦
        tRpow (C i) θ).foldl tProd tIdentity)) (1 / θ))))
      (𝓝[>] 0) (𝓝 (tUINorm ρ (tCfc φ (tExp (∑ i : Fin n, tLog (C i)))))) := by
  have hE_tpd : IsTPD (tExp (∑ i : Fin n, tLog (C i))) :=
    isTPD_tExp (isHermitian_sum_tLog_rclike C hC)
  have hE_pos : ∀ j : Fin (p * m), 0 < tSingVec (tExp (∑ i : Fin n, tLog (C i))) j :=
    (isTPD_iff_tSingVec_pos hE_tpd.isTPSD).mp hE_tpd
  have hsing := tendsto_tSingVec_tRpow_tAbs_prod_tRpow_complex hC
  have hev_eq : (fun θ : ℝ ↦ tUINorm ρ (tCfc φ (tRpow (tAbs ((List.ofFn fun i : Fin n ↦
        tRpow (C i) θ).foldl tProd tIdentity)) (1 / θ)))) =
      fun θ : ℝ ↦ ρ (fun j ↦ φ (tSingVec (tRpow (tAbs ((List.ofFn fun i : Fin n ↦
        tRpow (C i) θ).foldl tProd tIdentity)) (1 / θ)) j)) :=
    funext fun θ ↦ tUINorm_tCfc_of_isTPSD hρ φ (isTPSD_tRpow (isTPSD_tAbs _) (1 / θ))
  rw [hev_eq, tUINorm_tCfc_of_isTPSD hρ φ hE_tpd.isTPSD]
  refine (continuous_seminorm_fin ρ).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun j ↦ ?_)
  exact (hφ_cont.continuousAt (Ioi_mem_nhds (hE_pos j))).tendsto.comp
    (tendsto_pi_nhds.mp hsing j)

end ComplexProductLimit

/-! ### 2. Clopen Zero-or-Positive Dichotomy and Main Multivariate Tensor Norm Inequalities
(`\label{thm:Multivaraite Tensor Norm Inequalities}`, Eqs. 1411 & 1419) -/

section MainMultivariateNormInequalities

/-- Dichotomy for continuous nonnegative functions `f : (0, ∞) → [0, ∞)` whose `log ∘ f ∘ exp`
is convex on `ℝ`: either strictly positive everywhere on `(0, ∞)` or identically zero on
`(0, ∞)`. -/
theorem log_convexOn_exp_pos_or_eq_zero {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u)))) :
    (∀ x > 0, 0 < f x) ∨ (∀ x > 0, f x = 0) := by
  let H : ℝ → ℝ := fun u ↦ Real.exp (Real.log (f (Real.exp u))) - f (Real.exp u)
  have hH_cont : Continuous H :=
    (Real.continuous_exp.comp (continuousOn_univ.mp (hf_conv.continuousOn isOpen_univ))).sub
      (hf_cont.comp_continuous Real.continuous_exp fun u ↦ Real.exp_pos u)
  have hH_val : ∀ u : ℝ, H u = 0 ∨ H u = 1 := fun u ↦ by
    rcases (hf_nn _ (Real.exp_pos u)).eq_or_lt with h0 | hpos
    · right; simp [H, ← h0]
    · left; simp [H, Real.exp_log hpos]
  let U : Set ℝ := H ⁻¹' Metric.ball 0 (1 / 2)
  let V : Set ℝ := H ⁻¹' Metric.ball 1 (1 / 2)
  have hU_open : IsOpen U := Metric.isOpen_ball.preimage hH_cont
  have hV_open : IsOpen V := Metric.isOpen_ball.preimage hH_cont
  have huniv : Set.univ ⊆ U ∪ V := fun u _ ↦ by
    rcases hH_val u with h0 | h1
    · left; simp [U, h0]
    · right; simp [V, h1]
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro u hu hv
    rcases hH_val u with h0 | h1
    · simp only [V, Set.mem_preimage, Metric.mem_ball, Real.dist_eq, h0, zero_sub,
        abs_neg, abs_one] at hv; linarith
    · simp only [U, Set.mem_preimage, Metric.mem_ball, Real.dist_eq, h1, sub_zero,
        abs_one] at hu; linarith
  rcases isPreconnected_univ.subset_or_subset hU_open hV_open hdisj huniv with hpos | hzero
  · left; intro x hx
    have hmem := hpos (Set.mem_univ (Real.log x))
    rcases (hf_nn x hx).eq_or_lt with h0 | hlt
    · exfalso
      simp only [U, Set.mem_preimage, Metric.mem_ball, Real.dist_eq, H, Real.exp_log hx, ← h0,
        Real.log_zero, Real.exp_zero, sub_zero, abs_one] at hmem
      linarith
    · exact hlt
  · right; intro x hx
    have hmem := hzero (Set.mem_univ (Real.log x))
    rcases (hf_nn x hx).eq_or_lt with h0 | hlt
    · exact h0.symm
    · exfalso
      simp only [V, Set.mem_preimage, Metric.mem_ball, Real.dist_eq, H, Real.exp_log hx,
        Real.exp_log hlt, sub_self, zero_sub, abs_neg, abs_one] at hmem
      linarith

private lemma tCfc_eq_zero_of_eq_zero_on_Ioi {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPD C) {f : ℝ → ℝ} (hf : ∀ x > 0, f x = 0) :
    tCfc f C = 0 := by
  refine bcirc_injective ?_
  rw [bcirc_tCfc f ((isTPD_def C).mp hC).1, bcirc_zero]
  have hpd := isTPD_iff_bcirc_posDef.mp hC
  have h0 : cfc f (bcirc C) = cfc (fun _ : ℝ ↦ (0 : ℝ)) (bcirc C) := by
    refine cfc_congr fun x hx ↦ ?_
    rw [hpd.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    rcases hx with ⟨i, rfl⟩
    exact hf _ (hpd.eigenvalues_pos i)
  rw [h0, cfc_const 0 (bcirc C) (Matrix.isHermitian_iff_isSelfAdjoint.mp hpd.isHermitian),
    Algebra.algebraMap_eq_smul_one, zero_smul]

private lemma symmetricGauge_bounds_on_prod_tCpow {p m n : ℕ} [NeZero p] [NeZero m]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    (hρ_ne : ¬ ∀ v, ρ v = 0)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ioi 0)) (hφ_nn : ∀ x > 0, 0 ≤ φ x)
    (hφ_pos : ∀ x > 0, 0 < φ x) :
    ∃ a b : ℝ, 0 < a ∧ ∀ t : ℝ,
      let P₁ := (List.ofFn fun i : Fin n ↦
        tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
      a ≤ tUINorm ρ (tCfc φ (tAbs P₁)) ∧ tUINorm ρ (tCfc φ (tAbs P₁)) ≤ b := by
  obtain ⟨δ, M, hδ_pos, hbdd⟩ := uniform_bounds_tAbs_prod_tCpow C hC
  have hδM : δ ≤ M := (hbdd 0 ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩).1.trans
    (hbdd 0 ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩).2
  have hsub : Set.Icc δ M ⊆ Set.Ioi 0 := fun x hx ↦ hδ_pos.trans_le hx.1
  have hne : (Set.Icc δ M).Nonempty := ⟨δ, Set.left_mem_Icc.mpr hδM⟩
  obtain ⟨xMin, hxMin, hmin⟩ := isCompact_Icc.exists_isMinOn hne (hφ_cont.mono hsub)
  obtain ⟨xMax, hxMax, hmax⟩ := isCompact_Icc.exists_isMaxOn hne (hφ_cont.mono hsub)
  let c₀ : ℝ := φ xMin
  let K : ℝ := φ xMax
  have hc₀_pos : 0 < c₀ := hφ_pos xMin (hsub hxMin)
  have hK_nn : 0 ≤ K := hφ_nn xMax (hsub hxMax)
  let e : Fin (p * m) → ℝ := fun _ ↦ 1
  have hρ_pos : 0 < ρ e := by
    rcases symmetricGauge_eq_zero_or_pos hρ with h0 | hp
    · exact absurd h0 hρ_ne
    · refine hp e fun he ↦ one_ne_zero (congr_fun he ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩)
  refine ⟨c₀ * ρ e, K * ρ e, mul_pos hc₀_pos hρ_pos, fun t ↦ ?_⟩
  dsimp only
  let P₁ := (List.ofFn fun i : Fin n ↦
    tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
  rw [tUINorm_tCfc_of_isTPSD hρ φ (isTPSD_tAbs P₁)]
  have hlo : |c₀ • e| ≤ |fun j ↦ φ (tSingVec (tAbs P₁) j)| := fun j ↦ by
    have hj_mem : tSingVec (tAbs P₁) j ∈ Set.Icc δ M := hbdd t j
    have hle := hmin hj_mem
    simp only [Pi.abs_apply, Pi.smul_apply, smul_eq_mul, e, mul_one,
      abs_of_nonneg hc₀_pos.le, abs_of_nonneg (hc₀_pos.le.trans hle)]
    exact hle
  have hhi : |fun j ↦ φ (tSingVec (tAbs P₁) j)| ≤ |K • e| := fun j ↦ by
    have hj_mem : tSingVec (tAbs P₁) j ∈ Set.Icc δ M := hbdd t j
    have hle := hmax hj_mem
    simp only [Pi.abs_apply, Pi.smul_apply, smul_eq_mul, e, mul_one,
      abs_of_nonneg (hφ_nn _ (hsub hj_mem)), abs_of_nonneg hK_nn]
    exact hle
  have h1 := hρ.apply_le_of_abs_le hlo
  have h2 := hρ.apply_le_of_abs_le hhi
  rw [map_smul_eq_mul ρ, Real.norm_eq_abs, abs_of_pos hc₀_pos] at h1
  rw [map_smul_eq_mul ρ, Real.norm_eq_abs, abs_of_nonneg hK_nn] at h2
  exact ⟨h1, h2⟩

private lemma symmetricGauge_upper_on_prod_tCpow {p m n : ℕ} [NeZero p] [NeZero m]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ioi 0)) (hφ_nn : ∀ x > 0, 0 ≤ φ x) :
    ∃ b : ℝ, ∀ t : ℝ,
      let P₁ := (List.ofFn fun i : Fin n ↦
        tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
      tUINorm ρ (tCfc φ (tAbs P₁)) ≤ b := by
  obtain ⟨δ, M, hδ_pos, hbdd⟩ := uniform_bounds_tAbs_prod_tCpow C hC
  have hδM : δ ≤ M := (hbdd 0 ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩).1.trans
    (hbdd 0 ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩).2
  have hsub : Set.Icc δ M ⊆ Set.Ioi 0 := fun x hx ↦ hδ_pos.trans_le hx.1
  have hne : (Set.Icc δ M).Nonempty := ⟨δ, Set.left_mem_Icc.mpr hδM⟩
  obtain ⟨xMax, hxMax, hmax⟩ := isCompact_Icc.exists_isMaxOn hne (hφ_cont.mono hsub)
  let K : ℝ := φ xMax
  have hK_nn : 0 ≤ K := hφ_nn xMax (hsub hxMax)
  let e : Fin (p * m) → ℝ := fun _ ↦ 1
  refine ⟨K * ρ e, fun t ↦ ?_⟩
  dsimp only
  let P₁ := (List.ofFn fun i : Fin n ↦
    tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
  rw [tUINorm_tCfc_of_isTPSD hρ φ (isTPSD_tAbs P₁)]
  have hhi : |fun j ↦ φ (tSingVec (tAbs P₁) j)| ≤ |K • e| := fun j ↦ by
    have hj_mem : tSingVec (tAbs P₁) j ∈ Set.Icc δ M := hbdd t j
    have hle := hmax hj_mem
    simp only [Pi.abs_apply, Pi.smul_apply, smul_eq_mul, e, mul_one,
      abs_of_nonneg (hφ_nn _ (hsub hj_mem)), abs_of_nonneg hK_nn]
    exact hle
  have h2 := hρ.apply_le_of_abs_le hhi
  rwa [map_smul_eq_mul ρ, Real.norm_eq_abs, abs_of_nonneg hK_nn] at h2

private lemma continuous_tUINorm_tCfc_prod_tCpow {p m n : ℕ} [NeZero p]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ioi 0)) :
    Continuous (fun t : ℝ ↦ tUINorm ρ (tCfc φ (tAbs ((List.ofFn fun i : Fin n ↦
      tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity)))) := by
  have heq : (fun t : ℝ ↦ tUINorm ρ (tCfc φ (tAbs ((List.ofFn fun i : Fin n ↦
        tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity)))) =
      fun t : ℝ ↦ ρ (fun j ↦ φ (tSingVec (tAbs ((List.ofFn fun i : Fin n ↦
        tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity)) j)) :=
    funext fun t ↦ tUINorm_tCfc_of_isTPSD hρ φ (isTPSD_tAbs _)
  rw [heq]
  refine (continuous_seminorm_fin ρ).comp (continuous_pi fun j ↦ ?_)
  refine hφ_cont.comp_continuous ((continuous_apply j).comp (continuous_tSingVec_prod_tCpow C hC))
    fun t ↦ ?_
  exact (isTPD_iff_tSingVec_pos (isTPD_tAbs_prod_tCpow C hC _).isTPSD).mp
    (isTPD_tAbs_prod_tCpow C hC _) j

/-- **Multivariate Tensor Norm Inequality I**, `expIntegralLog hirschmanMeasureZero` form over
`ℂ`: for complex TPD tensors
`C_i`, symmetric gauge `ρ`, and continuous `f : (0, ∞) → [0, ∞)` with `log ∘ f ∘ exp` convex,
`‖f (exp (∑ log C_i))‖_ρ ≤ expIntegralLog hirschmanMeasureZero (fun t ↦ ‖f(|∏ C_i^{1 + i t}|)‖_ρ)`.
-/
theorem multivariate_tUINorm_exp_sum_tLog_le_hirschmanMeasureZero_complex {p m n : ℕ} [NeZero p]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u)))) :
    tUINorm ρ (tCfc f (tExp (∑ i : Fin n, tLog (C i)))) ≤
      expIntegralLog hirschmanMeasureZero (fun t : ℝ ↦
        tUINorm ρ (tCfc f (tAbs ((List.ofFn fun i : Fin n ↦
          tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity)))) := by
  let P₁ := fun t : ℝ ↦ (List.ofFn fun i : Fin n ↦
    tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : ∀ v : Fin (p * 0) → ℝ, ρ v = 0 := fun v ↦ by
      rw [show v = 0 from funext fun i ↦ Fin.elim0 (Fin.cast (mul_zero p) i), map_zero]
    rw [tUINorm_def, h0]; exact expIntegralLog_nonneg _ _
  · have : NeZero m := ⟨hm.ne'⟩
    rcases symmetricGauge_eq_zero_or_pos hρ with hρ0 | hρ_pos
    · rw [tUINorm_def, hρ0]; exact expIntegralLog_nonneg _ _
    · rcases log_convexOn_exp_pos_or_eq_zero hf_cont hf_nn hf_conv with hf_pos | hf_zero
      · have hρ_ne : ¬ ∀ v, ρ v = 0 := fun h0 ↦ by
          have he := h0 (fun _ ↦ 1)
          have h1 := hρ_pos (fun _ ↦ 1) fun h ↦
            one_ne_zero (congr_fun h ⟨0, Nat.mul_pos (NeZero.pos p) hm⟩)
          linarith
        obtain ⟨a, b, ha_pos, hab⟩ :=
          symmetricGauge_bounds_on_prod_tCpow C hC hρ hρ_ne hf_cont hf_nn hf_pos
        let φ : ℝ → ℝ := fun t ↦ Real.log (tUINorm ρ (tCfc f (tAbs (P₁ t))))
        have hφ_cont : Continuous φ :=
          (continuous_tUINorm_tCfc_prod_tCpow C hC hρ hf_cont).log fun t ↦
            (ha_pos.trans_le (hab t).1).ne'
        have hφ_bdd : ∃ K : ℝ, ∀ t : ℝ, |φ t| ≤ K := by
          refine ⟨max |Real.log a| |Real.log b|, fun t ↦ abs_le.mpr ⟨?_, ?_⟩⟩
          · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans
              (Real.log_le_log ha_pos (hab t).1))
          · exact (Real.log_le_log (ha_pos.trans_le (hab t).1) (hab t).2).trans
              ((le_abs_self _).trans (le_max_right _ _))
        have hint0 : Integrable (fun t : ℝ ↦ φ t * hirschmanBetaZero t) volume :=
          integrable_mul_hirschmanBetaZero hφ_bdd hφ_cont
        have hrhs_eq : expIntegralLog hirschmanMeasureZero
            (fun t : ℝ ↦ tUINorm ρ (tCfc f (tAbs (P₁ t)))) =
            Real.exp (∫ t : ℝ, φ t * hirschmanBetaZero t) :=
          expIntegralLog_hirschmanMeasureZero_eq (fun t ↦ ha_pos.trans_le (hab t).1) hint0
        rw [hrhs_eq]
        have hrhs_tend : Tendsto (fun θ : ℝ ↦ Real.exp (∫ t : ℝ, φ t * hirschmanBeta θ t))
            (𝓝[>] 0) (𝓝 (Real.exp (∫ t : ℝ, φ t * hirschmanBetaZero t))) :=
          Real.continuous_exp.continuousAt.tendsto.comp
            (tendsto_integral_mul_hirschmanBeta_zero hφ_bdd hφ_cont)
        have hlhs_tend := tendsto_tUINorm_tCfc_tRpow_tAbs_prod_complex C hC hρ hf_cont
        refine le_of_tendsto_of_tendsto hlhs_tend hrhs_tend ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
        have h114 := tUINorm_tCfc_tRpow_tAbs_prod_le_hirschman C hC hθ hρ hf_pos hf_conv
        have heq_θ : expIntegralLog (hirschmanMeasure θ)
            (fun t : ℝ ↦ tUINorm ρ (tCfc f (tAbs (P₁ t)))) =
            Real.exp (∫ t : ℝ, φ t * hirschmanBeta θ t) :=
          expIntegralLog_hirschmanMeasure_eq hθ (fun t ↦ ha_pos.trans_le (hab t).1) h114.1
        exact heq_θ ▸ h114.2
      · rw [tCfc_eq_zero_of_eq_zero_on_Ioi (isTPD_tExp (isHermitian_sum_tLog_rclike C hC)) hf_zero,
          tUINorm_zero]
        exact expIntegralLog_nonneg _ _

/-- **Multivariate Tensor Norm Inequality I**, explicit `Real.exp (∫ ...)` form over `ℂ`
(including integrability). -/
theorem multivariate_tUINorm_exp_sum_tLog_le_complex {p m n : ℕ} [NeZero p]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u)))) :
    let P₁ := fun t : ℝ ↦ (List.ofFn fun i : Fin n ↦
      tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
    Integrable (fun t : ℝ ↦
        Real.log (tUINorm ρ (tCfc f (tAbs (P₁ t)))) * hirschmanBetaZero t) volume ∧
      tUINorm ρ (tCfc f (tExp (∑ i : Fin n, tLog (C i)))) ≤
        Real.exp (∫ t : ℝ, Real.log (tUINorm ρ (tCfc f (tAbs (P₁ t)))) * hirschmanBetaZero t) := by
  intro P₁
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : ∀ v : Fin (p * 0) → ℝ, ρ v = 0 := fun v ↦ by
      rw [show v = 0 from funext fun i ↦ Fin.elim0 (Fin.cast (mul_zero p) i), map_zero]
    simp [tUINorm_def, h0]
  · have : NeZero m := ⟨hm.ne'⟩
    rcases symmetricGauge_eq_zero_or_pos hρ with hρ0 | hρ_pos
    · simp [tUINorm_def, hρ0]
    · rcases log_convexOn_exp_pos_or_eq_zero hf_cont hf_nn hf_conv with hf_pos | hf_zero
      · have hρ_ne : ¬ ∀ v, ρ v = 0 := fun h0 ↦ by
          have he := h0 (fun _ ↦ 1)
          have h1 := hρ_pos (fun _ ↦ 1) fun h ↦
            one_ne_zero (congr_fun h ⟨0, Nat.mul_pos (NeZero.pos p) hm⟩)
          linarith
        obtain ⟨a, b, ha_pos, hab⟩ :=
          symmetricGauge_bounds_on_prod_tCpow C hC hρ hρ_ne hf_cont hf_nn hf_pos
        let φ : ℝ → ℝ := fun t ↦ Real.log (tUINorm ρ (tCfc f (tAbs (P₁ t))))
        have hφ_cont : Continuous φ :=
          (continuous_tUINorm_tCfc_prod_tCpow C hC hρ hf_cont).log fun t ↦
            (ha_pos.trans_le (hab t).1).ne'
        have hφ_bdd : ∃ K : ℝ, ∀ t : ℝ, |φ t| ≤ K := by
          refine ⟨max |Real.log a| |Real.log b|, fun t ↦ abs_le.mpr ⟨?_, ?_⟩⟩
          · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans
              (Real.log_le_log ha_pos (hab t).1))
          · exact (Real.log_le_log (ha_pos.trans_le (hab t).1) (hab t).2).trans
              ((le_abs_self _).trans (le_max_right _ _))
        have hint0 : Integrable (fun t : ℝ ↦ φ t * hirschmanBetaZero t) volume :=
          integrable_mul_hirschmanBetaZero hφ_bdd hφ_cont
        refine ⟨hint0, ?_⟩
        have hmain := multivariate_tUINorm_exp_sum_tLog_le_hirschmanMeasureZero_complex
          C hC hρ hf_cont hf_nn hf_conv
        rwa [expIntegralLog_hirschmanMeasureZero_eq (fun t ↦ ha_pos.trans_le (hab t).1) hint0]
          at hmain
      · have hint_zero : Integrable (fun t : ℝ ↦
            Real.log (tUINorm ρ (tCfc f (tAbs (P₁ t)))) * hirschmanBetaZero t) volume := by
          have hzero : ∀ t : ℝ, tCfc f (tAbs (P₁ t)) = 0 := fun t ↦
            tCfc_eq_zero_of_eq_zero_on_Ioi (isTPD_tAbs_prod_tCpow C hC _) hf_zero
          simp_rw [hzero, tUINorm_zero, Real.log_zero, zero_mul]
          exact integrable_zero _ _ _
        refine ⟨hint_zero, ?_⟩
        rw [tCfc_eq_zero_of_eq_zero_on_Ioi (isTPD_tExp (isHermitian_sum_tLog_rclike C hC)) hf_zero,
          tUINorm_zero]
        exact (Real.exp_pos _).le

/-- **Multivariate Tensor Norm Inequality II**, explicit `hirschmanBetaZero` form over `ℂ`
(including integrability). -/
theorem multivariate_tUINorm_exp_sum_tLog_add_le_complex {p m n : ℕ} [NeZero p]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {g : ℝ → ℝ} (hg_nn : ∀ x > 0, 0 ≤ g x)
    (hg_conv : ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u))) :
    let P₁ := fun t : ℝ ↦ (List.ofFn fun i : Fin n ↦
      tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
    Integrable (fun t : ℝ ↦ tUINorm ρ (tCfc g (tAbs (P₁ t))) * hirschmanBetaZero t) volume ∧
      tUINorm ρ (tCfc g (tExp (∑ i : Fin n, tLog (C i)))) ≤
        ∫ t : ℝ, tUINorm ρ (tCfc g (tAbs (P₁ t))) * hirschmanBetaZero t := by
  intro P₁
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : ∀ v : Fin (p * 0) → ℝ, ρ v = 0 := fun v ↦ by
      rw [show v = 0 from funext fun i ↦ Fin.elim0 (Fin.cast (mul_zero p) i), map_zero]
    simp [tUINorm_def, h0]
  · have : NeZero m := ⟨hm.ne'⟩
    have hg_cont : ContinuousOn g (Set.Ioi 0) := continuousOn_Ioi_of_convexOn_exp hg_conv
    obtain ⟨b, hb⟩ := symmetricGauge_upper_on_prod_tCpow C hC hρ hg_cont hg_nn
    let ψ : ℝ → ℝ := fun t ↦ tUINorm ρ (tCfc g (tAbs (P₁ t)))
    have hψ_cont : Continuous ψ := continuous_tUINorm_tCfc_prod_tCpow C hC hρ hg_cont
    have hψ_bdd : ∃ K : ℝ, ∀ t : ℝ, |ψ t| ≤ K :=
      ⟨b, fun t ↦ by rw [abs_of_nonneg (tUINorm_nonneg ρ _)]; exact hb t⟩
    have hint0 : Integrable (fun t : ℝ ↦ ψ t * hirschmanBetaZero t) volume :=
      integrable_mul_hirschmanBetaZero hψ_bdd hψ_cont
    refine ⟨hint0, ?_⟩
    have hrhs_tend : Tendsto (fun θ : ℝ ↦ ∫ t : ℝ, ψ t * hirschmanBeta θ t)
        (𝓝[>] 0) (𝓝 (∫ t : ℝ, ψ t * hirschmanBetaZero t)) :=
      tendsto_integral_mul_hirschmanBeta_zero hψ_bdd hψ_cont
    have hlhs_tend := tendsto_tUINorm_tCfc_tRpow_tAbs_prod_complex C hC hρ hg_cont
    refine le_of_tendsto_of_tendsto hlhs_tend hrhs_tend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
    exact (tUINorm_tCfc_tRpow_tAbs_prod_add_le_hirschman C hC hθ hρ hg_nn hg_conv).2

/-- **Multivariate Tensor Norm Inequality II**, `hirschmanMeasureZero` integral form over `ℂ`. -/
theorem multivariate_tUINorm_exp_sum_tLog_add_le_hirschmanMeasureZero_complex {p m n : ℕ} [NeZero p]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {g : ℝ → ℝ} (hg_nn : ∀ x > 0, 0 ≤ g x)
    (hg_conv : ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u))) :
    let P₁ := fun t : ℝ ↦ (List.ofFn fun i : Fin n ↦
      tCpow (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
    Integrable (fun t : ℝ ↦ tUINorm ρ (tCfc g (tAbs (P₁ t)))) hirschmanMeasureZero ∧
      tUINorm ρ (tCfc g (tExp (∑ i : Fin n, tLog (C i)))) ≤
        ∫ t : ℝ, tUINorm ρ (tCfc g (tAbs (P₁ t))) ∂hirschmanMeasureZero := by
  intro P₁
  obtain ⟨hint, hle⟩ := multivariate_tUINorm_exp_sum_tLog_add_le_complex C hC hρ hg_nn hg_conv
  have hint_m : Integrable (fun t : ℝ ↦ tUINorm ρ (tCfc g (tAbs (P₁ t)))) hirschmanMeasureZero :=
    integrable_hirschmanMeasureZero_iff.mpr (by
      dsimp only [P₁] at hint ⊢
      simpa only [smul_eq_mul, mul_comm (hirschmanBetaZero _)] using hint)
  have heq : ∫ t : ℝ, tUINorm ρ (tCfc g (tAbs (P₁ t))) ∂hirschmanMeasureZero =
      ∫ t : ℝ, tUINorm ρ (tCfc g (tAbs (P₁ t))) * hirschmanBetaZero t := by
    rw [integral_hirschmanMeasureZero]; simp only [smul_eq_mul, mul_comm (hirschmanBetaZero _)]
  exact ⟨hint_m, heq ▸ hle⟩

private lemma tToComplex_exp_sum_tLog {p m n : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p 𝕜) (hC : ∀ i, IsTPD (C i)) :
    tToComplex (tExp (∑ i : Fin n, tLog (C i))) =
      tExp (∑ i : Fin n, tLog (tToComplex (C i))) := by
  rw [tToComplex_tExp, tToComplex_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ tToComplex_tLog ((isTPD_def _).mp (hC i)).1

/-- **Multivariate Tensor Norm Inequality I**, `expIntegralLog hirschmanMeasureZero` form over
any `[RCLike 𝕜]`. -/
theorem multivariate_tUINorm_exp_sum_tLog_le_hirschmanMeasureZero {p m n : ℕ} [NeZero p]
    {𝕜 : Type*} [RCLike 𝕜] (C : Fin n → Tensor3D (Fin m) (Fin m) p 𝕜) (hC : ∀ i, IsTPD (C i))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u)))) :
    tUINorm ρ (tCfc f (tExp (∑ i : Fin n, tLog (C i)))) ≤
      expIntegralLog hirschmanMeasureZero (fun t : ℝ ↦
        tUINorm ρ (tCfc f (tAbs ((List.ofFn fun i : Fin n ↦
          tCpow (tToComplex (C i)) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity)))) := by
  have hS := isHermitian_sum_tLog_rclike C hC
  rw [← tUINorm_tToComplex, tToComplex_tCfc f (isHermitian_tExp hS), tToComplex_exp_sum_tLog C hC]
  exact multivariate_tUINorm_exp_sum_tLog_le_hirschmanMeasureZero_complex
    (fun i ↦ tToComplex (C i)) (fun i ↦ isTPD_tToComplex_iff.mpr (hC i)) hρ hf_cont hf_nn hf_conv

/-- **Multivariate Tensor Norm Inequality I**, explicit `Real.exp (∫ ...)` form over any
`[RCLike 𝕜]`. -/
theorem multivariate_tUINorm_exp_sum_tLog_le {p m n : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p 𝕜) (hC : ∀ i, IsTPD (C i))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u)))) :
    let P₁ := fun t : ℝ ↦ (List.ofFn fun i : Fin n ↦
      tCpow (tToComplex (C i)) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
    Integrable (fun t : ℝ ↦
        Real.log (tUINorm ρ (tCfc f (tAbs (P₁ t)))) * hirschmanBetaZero t) volume ∧
      tUINorm ρ (tCfc f (tExp (∑ i : Fin n, tLog (C i)))) ≤
        Real.exp (∫ t : ℝ, Real.log (tUINorm ρ (tCfc f (tAbs (P₁ t)))) * hirschmanBetaZero t) := by
  have hS := isHermitian_sum_tLog_rclike C hC
  have hmain := multivariate_tUINorm_exp_sum_tLog_le_complex
    (fun i ↦ tToComplex (C i)) (fun i ↦ isTPD_tToComplex_iff.mpr (hC i)) hρ hf_cont hf_nn hf_conv
  rwa [← tToComplex_exp_sum_tLog C hC, ← tToComplex_tCfc f (isHermitian_tExp hS),
    tUINorm_tToComplex] at hmain

/-- **Multivariate Tensor Norm Inequality II**, explicit `hirschmanBetaZero` form over any
`[RCLike 𝕜]`. -/
theorem multivariate_tUINorm_exp_sum_tLog_add_le {p m n : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p 𝕜) (hC : ∀ i, IsTPD (C i))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {g : ℝ → ℝ} (hg_nn : ∀ x > 0, 0 ≤ g x)
    (hg_conv : ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u))) :
    let P₁ := fun t : ℝ ↦ (List.ofFn fun i : Fin n ↦
      tCpow (tToComplex (C i)) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
    Integrable (fun t : ℝ ↦ tUINorm ρ (tCfc g (tAbs (P₁ t))) * hirschmanBetaZero t) volume ∧
      tUINorm ρ (tCfc g (tExp (∑ i : Fin n, tLog (C i)))) ≤
        ∫ t : ℝ, tUINorm ρ (tCfc g (tAbs (P₁ t))) * hirschmanBetaZero t := by
  have hS := isHermitian_sum_tLog_rclike C hC
  have hmain := multivariate_tUINorm_exp_sum_tLog_add_le_complex
    (fun i ↦ tToComplex (C i)) (fun i ↦ isTPD_tToComplex_iff.mpr (hC i)) hρ hg_nn hg_conv
  rwa [← tToComplex_exp_sum_tLog C hC, ← tToComplex_tCfc g (isHermitian_tExp hS),
    tUINorm_tToComplex] at hmain

/-- **Multivariate Tensor Norm Inequality II**, `hirschmanMeasureZero` integral form over any
`[RCLike 𝕜]`. -/
theorem multivariate_tUINorm_exp_sum_tLog_add_le_hirschmanMeasureZero {p m n : ℕ} [NeZero p]
    {𝕜 : Type*} [RCLike 𝕜] (C : Fin n → Tensor3D (Fin m) (Fin m) p 𝕜) (hC : ∀ i, IsTPD (C i))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {g : ℝ → ℝ} (hg_nn : ∀ x > 0, 0 ≤ g x)
    (hg_conv : ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u))) :
    let P₁ := fun t : ℝ ↦ (List.ofFn fun i : Fin n ↦
      tCpow (tToComplex (C i)) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
    Integrable (fun t : ℝ ↦ tUINorm ρ (tCfc g (tAbs (P₁ t)))) hirschmanMeasureZero ∧
      tUINorm ρ (tCfc g (tExp (∑ i : Fin n, tLog (C i)))) ≤
        ∫ t : ℝ, tUINorm ρ (tCfc g (tAbs (P₁ t))) ∂hirschmanMeasureZero := by
  have hS := isHermitian_sum_tLog_rclike C hC
  have hmain := multivariate_tUINorm_exp_sum_tLog_add_le_hirschmanMeasureZero_complex
    (fun i ↦ tToComplex (C i)) (fun i ↦ isTPD_tToComplex_iff.mpr (hC i)) hρ hg_nn hg_conv
  rwa [← tToComplex_exp_sum_tLog C hC, ← tToComplex_tCfc g (isHermitian_tExp hS),
    tUINorm_tToComplex] at hmain

/-- **Multivariate Tensor Norm Inequality I** for real TPD tensors using `tCpowReal`. -/
theorem multivariate_tUINorm_exp_sum_tLog_le_real {p m n : ℕ} [NeZero p]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℝ) (hC : ∀ i, IsTPD (C i))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u)))) :
    let P₁ := fun t : ℝ ↦ (List.ofFn fun i : Fin n ↦
      tCpowReal (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
    Integrable (fun t : ℝ ↦
        Real.log (tUINorm ρ (tCfc f (tAbs (P₁ t)))) * hirschmanBetaZero t) volume ∧
      tUINorm ρ (tCfc f (tExp (∑ i : Fin n, tLog (C i)))) ≤
        Real.exp (∫ t : ℝ, Real.log (tUINorm ρ (tCfc f (tAbs (P₁ t)))) * hirschmanBetaZero t) := by
  simpa only [tCpowReal_def, ← tToComplex_real] using
    multivariate_tUINorm_exp_sum_tLog_le C hC hρ hf_cont hf_nn hf_conv

/-- **Multivariate Tensor Norm Inequality II** for real TPD tensors using `tCpowReal`. -/
theorem multivariate_tUINorm_exp_sum_tLog_add_le_real {p m n : ℕ} [NeZero p]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℝ) (hC : ∀ i, IsTPD (C i))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {g : ℝ → ℝ} (hg_nn : ∀ x > 0, 0 ≤ g x)
    (hg_conv : ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u))) :
    let P₁ := fun t : ℝ ↦ (List.ofFn fun i : Fin n ↦
      tCpowReal (C i) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
    Integrable (fun t : ℝ ↦ tUINorm ρ (tCfc g (tAbs (P₁ t))) * hirschmanBetaZero t) volume ∧
      tUINorm ρ (tCfc g (tExp (∑ i : Fin n, tLog (C i)))) ≤
        ∫ t : ℝ, tUINorm ρ (tCfc g (tAbs (P₁ t))) * hirschmanBetaZero t := by
  simpa only [tCpowReal_def, ← tToComplex_real] using
    multivariate_tUINorm_exp_sum_tLog_add_le C hC hρ hg_nn hg_conv

end MainMultivariateNormInequalities

end Papers.arxiv_2109_10880
